import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2574725 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279011) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 598025) (lf 59380809351210)) (node (node (lf 918828891648401546) (lf 1876163) (lf 918828891648401546) (lf 918828891648401546)) (lf 26391433494542) (lf 63228026183699) (lf 112434676557187076642734132)) (node (node (lf 3691175943) (lf 138555109113976) (lf 3691175943) (lf 3691175943)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3178801)) (node (lf 8117288054694580748428) (lf 33539064504349) (lf 14967062742) (lf 128652524994576))) (node (node (node (lf 2617434119) (lf 102266795671606) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 99740291233316286277107722) (lf 1071985919098699946)) (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 62125695688749) (lf 6241820755) (lf 66527500640313)) (node (lf 48932092846103) (lf 30239992635415) (lf 51133398212635) (lf 3227973)) (node (lf 105563922071704) (lf 4362567736) (lf 1876195) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 13087752250) (lf 92919001325703) (lf 92919001325703)) (lf 96218878664843) (lf 15906480331) (lf 1135037413527748780)) (node (node (lf 1204243) (lf 15435874400) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 1761367) (lf 139104664527069)) (node (lf 1946378259) (lf 66524816023607) (lf 999920078253801626) (lf 3178857)) (node (lf 434221) (lf 1859779) (lf 131407143526567) (lf 10469769244))) (node (node (node (lf 13624254603) (lf 12885688384) (lf 13624254603) (lf 13624254603)) (lf 4094042157) (lf 925713) (lf 63228495937586)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 92484965266054652776169490) (lf 122609976533143) (lf 3350935)) (node (lf 120407060603019) (lf 32439015923739) (lf 68725718556701) (lf 3219847)) (node (lf 56628003282983) (lf 56629748359175) (lf 108807456308923179341512744) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 8486322021408760414342) (lf 13490512009) (lf 131407546245323)) (node (node (lf 1140973575) (lf 917571) (lf 1140973575) (lf 1140973575)) (lf 131403519221931) (lf 120410953392339) (lf 139104664576213)) (node (lf 84023517546404981246148614) (lf 4094107701) (lf 66526963769369) (lf 3309875)) (node (lf 990879889489035404) (lf 68723570860061) (lf 63229100089443) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 117659958689846) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 129207314768011) (lf 68726792478765)) (node (node (lf 95667109314694) (lf 138552827412566) (lf 95667109314694) (lf 95667109314694)) (lf 62126769446959) (lf 7852499029) (lf 66527433523256)) (node (lf 84122774184073) (lf 30790016876566) (lf 50033282596890) (lf 3162443)) (node (lf 319523) (lf 1581232) (lf 1892455) (lf 10201464856))) (node (node (node (lf 110511187435657) (lf 12483076154) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 15906480269) (lf 131407344877742)) (node (node (lf 5570224147) (lf 16643981408) (lf 5570224147) (lf 5570224147)) (lf 864788446912544936) (lf 48384350765126) (lf 16980476124)) (node (lf 50031738724379) (lf 66524816023605) (lf 53332555817045) (lf 3178861)) (node (lf 1384611) (lf 1745091) (lf 1071984270166999206) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 128655746220096) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 7584096329) (lf 133605898215603)) (node (node (lf 117108525703317) (lf 133056342933606) (lf 117108525703317) (lf 117108525703317)) (lf 100617462112403) (lf 999917878962077846) (lf 3178789)) (node (lf 837755303000948874) (lf 32438948806682) (lf 121510733455517) (lf 10939924496)) (node (lf 56628540137479) (lf 98531217821732469624815622) (lf 136904835915945) (lf 14630469667)))) (node (node (node (node (lf 1335443) (lf 117659421818926) (lf 1335443) (lf 1335443)) (lf 7046766631) (lf 1044953874296258696) (lf 130307900137643)) (node (node (lf 3154239499) (lf 16643981379) (lf 3154239499) (lf 3154239499)) (lf 131403384971431) (lf 120410953375891) (lf 139104933028021)) (node (lf 118207768879239) (lf 12148170901) (lf 119311441666201) (lf 3309881)) (node (lf 213006) (lf 68723839311917) (lf 133606435250403) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 1679437) (lf 110016824868412175078228012)) (node (node (lf 88520417992841) (lf 126458467762266) (lf 88520417992841) (lf 88520417992841)) (lf 35737416572945) (lf 14295916693) (lf 16712106200)) (node (lf 119307280490633) (lf 12282380454) (lf 121510733439131) (lf 3277139)) (node (lf 1368227) (lf 1597507) (lf 57181517430822) (lf 10469269532))) (node (node (node (lf 1812045835) (lf 12483166266) (lf 1812045835) (lf 1812045835)) (lf 129205167022219) (lf 5033746447) (lf 7584161841)) (node (node (lf 10403094675) (lf 15704342629) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 122610110882003) (lf 3162371)) (node (lf 6107127819) (lf 66524279021593) (lf 68725718605909) (lf 3342701)) (node (lf 1482921) (lf 1745101) (lf 1908841) (lf 138548935098396))) (node (node (node (lf 86321394720907) (lf 138551351017536) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 1728595) (lf 133605831098546)) (node (node (lf 1677910035) (lf 133056611369066) (lf 1677910035) (lf 1677910035)) (lf 133602810945683) (lf 66526426882133) (lf 3309861)) (node (lf 981886983751221386) (lf 12550815898) (lf 139103053717661) (lf 105562780467216)) (node (lf 96218610196615) (lf 963880284776317062) (lf 1117020816129425576) (lf 827427)))) (node (node (node (node (lf 1006706695) (lf 11677859886) (lf 1006706695) (lf 1006706695)) (lf 7046897705) (lf 7181393995) (lf 1071986469458690250)) (node (node (lf 122887) (lf 119861129461846) (lf 122887) (lf 122887)) (lf 1071953480082833550) (lf 8929188018558074372242) (lf 9298276040562678857908)) (node (lf 819738705199775878) (lf 1499191) (lf 977398781112287384) (lf 3309885)) (node (lf 106113677893785) (lf 95509714830349899516968988) (lf 827491) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 90067113590792198824411146) (lf 761933) (lf 130307900154029)) (node (node (lf 792713258540826760) (lf 136354072559706) (lf 792713258540826760) (lf 792713258540826760)) (lf 91882494649641645356941328) (lf 16443482325) (lf 68727262249052)) (node (lf 972861642219094152) (lf 35737953558581) (lf 122610245001371) (lf 3318163)) (node (lf 335907) (lf 811075) (lf 131407277777095) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 12885450816) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 794697) (lf 64329148424243)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 32439284424723) (lf 119311441649815) (lf 3260675)) (node (lf 85232590957988797898440714) (lf 1531963) (lf 53332555767837) (lf 3309941)) (node (lf 1876149) (lf 1630279) (lf 66527500755017) (lf 12482723875))) (node (node (node (lf 95118293082253) (lf 14631329882) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 63227623530515) (lf 66528306159669)) (node (node (lf 47832447000599) (lf 16643981424) (lf 47832447000599) (lf 47832447000599)) (lf 133603213598867) (lf 53332287348761) (lf 3326247)) (node (lf 86322065875085) (lf 35738222026805) (lf 1135028616763703452) (lf 9664462864)) (node (lf 127004935774343) (lf 5973286983) (lf 59930565173323) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16241680498) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 7047159881) (lf 59380809154602)) (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 25841342136334) (lf 102157552558725185994768402) (lf 139104933028083)) (node (lf 5838659591) (lf 1482805) (lf 53332287332377) (lf 3211569)) (node (lf 990879889489084564) (lf 68723570860085) (lf 6510321753) (lf 9664593936))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 129207314784459) (lf 1941613)) (node (node (lf 79174434898054) (lf 128657222615126) (lf 79174434898054) (lf 79174434898054)) (lf 35737416622121) (lf 7852433491) (lf 66528238960728)) (node (lf 396347555212083220) (lf 252231819058266134) (lf 50583642456138) (lf 3293509)) (node (lf 105563922071696) (lf 4362567728) (lf 1908965) (lf 15369175064))) (node (node (node (lf 110511187370119) (lf 117660227125306) (lf 110511187370119) (lf 110511187370119)) (lf 129204361732267) (lf 13758980237) (lf 16040943847)) (node (node (lf 1812111379) (lf 15704342624) (lf 1812111379) (lf 1812111379)) (lf 106114751783057) (lf 48934106587159) (lf 139104597410012)) (node (lf 1946378251) (lf 66524279136297) (lf 990912328639266970) (lf 3211625)) (node (lf 827437) (lf 11953940565911115726914) (lf 127008828350631) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 12885729344) (lf 10403045515) (lf 10403045515)) (lf 7315267629) (lf 7584096333) (lf 134706483716307)) (node (node (lf 7748434236364146507923) (lf 16913309820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031301390908245950482) (lf 999917878962176198) (lf 3293449)) (node (lf 120409073885339) (lf 32989308665898) (lf 105180088500219139439820828) (lf 83572547584016)) (node (lf 56628540153895) (lf 6912925767) (lf 108807751456828358694338600) (lf 1335363)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 15638143177) (lf 131407546245291)) (node (node (lf 3154255887) (lf 1597552) (lf 3154255887) (lf 3154255887)) (lf 97318524477583) (lf 133605092925651) (lf 139104664576181)) (node (lf 100615582834835) (lf 7852204085) (lf 136903762043093) (lf 3178809)) (node (lf 1812127759) (lf 35738221977629) (lf 106993846205060452603936802) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 119858981978166) (lf 11208302727) (lf 11208302727)) (lf 32438747504683) (lf 981896882577490058) (lf 68727060930637)) (node (node (lf 1187857) (lf 14630518874) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 14564368595) (lf 136905641238745)) (node (lf 119307280507029) (lf 30239925518358) (lf 122610379350227) (lf 3244363)) (node (lf 352291) (lf 1581216) (lf 56631493189671) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 15369453626) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 1062970472097464460) (lf 7584194665)) (node (node (lf 3422773267) (lf 16912449632) (lf 3422773267) (lf 3422773267)) (lf 797232803100295312) (lf 48384350765078) (lf 139104597410012)) (node (lf 3959644179) (lf 35737953443865) (lf 53332555817037) (lf 3195245)) (node (lf 1417379) (lf 1679561) (lf 1044962122311188646) (lf 10469900316))) (node (node (node (lf 13624369291) (lf 12885819456) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 6510157841) (lf 134156727894226)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945179827) (lf 999917328870719638) (lf 3195173)) (node (lf 981870491076804746) (lf 102816351084699) (lf 139103053766861) (lf 95667175669776)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 128108608430249) (lf 14631067738)))) (node (node (node (node (lf 1597587) (lf 119858445107246) (lf 1597587) (lf 1597587)) (lf 3825606697) (lf 1663051) (lf 131407411962059)) (node (node (lf 122891) (lf 16644595832) (lf 122891) (lf 122891)) (lf 792729753094504590) (lf 133605092909203) (lf 136905641074869)) (node (lf 118209782161559) (lf 16443154611) (lf 136903762043033) (lf 3326265)) (node (lf 180238) (lf 68723839311901) (lf 8634112179769926238370) (lf 102264782405656))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 58827831894059) (lf 630859) (lf 110016824881924623227781164)) (node (node (lf 97317584773257) (lf 128657491050586) (lf 97317584773257) (lf 97317584773257)) (lf 62126769446953) (lf 14832836821) (lf 136905574121688)) (node (lf 720660063086346376) (lf 12282380438) (lf 121510733373595) (lf 3342675)) (node (lf 1400995) (lf 581699) (lf 56631426072614) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 133053390143546) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 4966629390) (lf 62129655578672)) (node (node (lf 12013707411) (lf 15705350250) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 119311441748119) (lf 3187075)) (node (lf 6107389979) (lf 94298575369917379513745432) (lf 68725718605901) (lf 3285391)) (node (lf 1876137) (lf 1876173) (lf 66528037642343) (lf 11678277678))) (node (node (node (lf 95117487743115) (lf 14362001475) (lf 95117487743115) (lf 95117487743115)) (lf 1062946280693907596) (lf 50033618231379) (lf 2007157)) (node (node (lf 1677910023) (lf 136355146301546) (lf 1677910023) (lf 1677910023)) (lf 102816619585683) (lf 48934106603545) (lf 3326245)) (node (lf 1286173) (lf 12550750362) (lf 139103053652125) (lf 13087408144)) (node (lf 127005338443943) (lf 1035937878814244998) (lf 1049465172316979368) (lf 1335397)))) (node (node (node (node (lf 1543626759) (lf 133052584837166) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 6107521035) (lf 1071986469458690218)) (node (node (lf 3154239495) (lf 14362083414) (lf 3154239495) (lf 3154239495)) (lf 1071952929991475342) (lf 8929206032956583854226) (lf 2039929)) (node (lf 963853893275631750) (lf 31339772796967) (lf 1117012018828214424) (lf 3326269)) (node (lf 106113677893777) (lf 1581121) (lf 860261) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 138550679928886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 90068884478223274941366282) (lf 893005) (lf 139104127393965)) (node (node (lf 792721505079378060) (lf 138553095848026) (lf 792721505079378060) (lf 792721505079378060)) (lf 106114751783085) (lf 14832803989) (lf 68727262249020)) (node (lf 972865490711134344) (lf 66524279136309) (lf 999920078253867210) (lf 3162467)) (node (lf 368675) (lf 1630403) (lf 131407277777063) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 13087801408) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 925769) (lf 63779392733266)) (node (node (lf 14161207443) (lf 16242221170) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 122609976631495) (lf 3285391)) (node (lf 102814874558611) (lf 33539064487979) (lf 68725987057741) (lf 3342709)) (node (lf 1026919682631073954) (lf 5839069255) (lf 66527500754985) (lf 12483584058))) (node (node (node (lf 112710479126669) (lf 786499) (lf 112710479126669) (lf 112710479126669)) (lf 216198623455920142) (lf 63228026216531) (lf 68727597867061)) (node (node (lf 3691175955) (lf 16912449648) (lf 3691175955) (lf 3691175955)) (lf 6863008549520194945170) (lf 66526426882121) (lf 3162411)) (node (lf 88521223348365) (lf 35738222026797) (lf 1135028616763637916) (lf 9664503824)) (node (lf 100617059360903) (lf 7047028807) (lf 59930565173291) (lf 15704809578))))) (node (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 8486322024707362447522) (lf 14564270279) (lf 58830449360938)) (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 102158438002440724053245970) (lf 136905641320661)) (node (lf 5838921751) (lf 3825639475) (lf 66526963769417) (lf 3162419)) (node (lf 990879889489084556) (lf 33539064438813) (lf 6510313560) (lf 133050571571216))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 120410282221707) (lf 68727060930667)) (node (node (lf 95667176464522) (lf 14362214486) (lf 95667176464522) (lf 95667176464522)) (lf 62125695688745) (lf 6241853525) (lf 66528238960696)) (node (lf 396347555212083208) (lf 30790016974886) (lf 50583642456090) (lf 3342661)) (node (lf 105563922038928) (lf 4362534960) (lf 1941733) (lf 126454038577176))) (node (node (node (lf 110512261111943) (lf 119859250413626) (lf 110512261111943) (lf 110512261111943)) (lf 102815948431499) (lf 15906611405) (lf 16040943791)) (node (node (lf 1812127763) (lf 917600) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 48934106488855) (lf 16980541676)) (node (lf 3959660571) (lf 66524279136281) (lf 999919527894007962) (lf 3309929)) (node (lf 827445) (lf 1646787) (lf 131407143297191) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 15369502784) (lf 11476787339) (lf 11476787339)) (lf 7315365933) (lf 6510190609) (lf 134706483716275)) (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 92487031319405306755432466) (lf 999917878962176150) (lf 3211543)) (node (lf 120409073868947) (lf 32989308665882) (lf 105181121517887267174711324) (lf 85771570872336)) (node (lf 30239724199943) (lf 5839052807) (lf 108807751488355205353373736) (lf 1597603)))) (node (node (node (node (lf 1335435) (lf 105564793733166) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 14564270217) (lf 130307900334283)) (node (node (lf 139279) (lf 16241279043) (lf 139279) (lf 139279)) (lf 131403519221927) (lf 133605361361107) (lf 134706483601589)) (node (lf 118207768879251) (lf 4094074901) (lf 119311441764505) (lf 3211577)) (node (lf 1745010702) (lf 68723839311925) (lf 106994141352965631956762658) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 12214599734) (lf 13355786375) (lf 13355786375)) (lf 58827026571307) (lf 1053954476615417994) (lf 68727060930605)) (node (node (lf 3288473615) (lf 14630559834) (lf 3288473615) (lf 3288473615)) (lf 35737416605713) (lf 14832804051) (lf 136905574121688)) (node (lf 119307817394327) (lf 100617327796375) (lf 122610379350219) (lf 3342667)) (node (lf 417827) (lf 12953452704) (lf 57181517660230) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 126456320278586) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167055019) (lf 614415) (lf 62129722695729)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 864788446778294416) (lf 48384350666774) (lf 1958111)) (node (lf 6107127827) (lf 66524816023593) (lf 68725987057755) (lf 3244397)) (node (lf 1482915) (lf 1745097) (lf 1071984270166769830) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 133053792796736) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 7583899665) (lf 134156727894194)) (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816485367955) (lf 1777753) (lf 3227941)) (node (lf 981886983818403986) (lf 102816283967642) (lf 121510733389981) (lf 100065222246416)) (node (lf 88859811120682653817520134) (lf 118210990497927) (lf 136904835670185) (lf 786467)))) (node (node (node (node (lf 873787397950750854) (lf 11677728814) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288670217) (lf 6107537483) (lf 131407411962027)) (node (node (lf 3154239499) (lf 16912449603) (lf 3154239499) (lf 3154239499)) (lf 1071953480082866342) (lf 133605361344659) (lf 9150688575524852891828)) (node (lf 118209782145171) (lf 16443154581) (lf 136903762026649) (lf 3178813)) (node (lf 1745010702) (lf 95507501207548606221221916) (lf 8929260084949279064226) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 128655075131446) (lf 11208417415) (lf 11208417415)) (lf 58827026554891) (lf 6241755211) (lf 139104127639757)) (node (node (lf 6493974569610265067656) (lf 14630649946) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 16443449557) (lf 16712007896)) (node (lf 7969714099905612644488) (lf 12282282134) (lf 122610245066955) (lf 3244381)) (node (lf 1466531) (lf 614467) (lf 131407277777123) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 136351925076026) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 794701) (lf 1990771)) (node (node (lf 14161191059) (lf 917605) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 122610110881991) (lf 3195139)) (node (lf 50031738707987) (lf 94300641405253634983526424) (lf 68725718605853) (lf 3178869)) (node (lf 1482925) (lf 1876181) (lf 62129454243913) (lf 12214255651))) (node (node (node (lf 95118293049483) (lf 14362894422) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 63227757764691) (lf 68727597867123)) (node (node (lf 3691192343) (lf 138554169589866) (lf 3691192343) (lf 3691192343)) (lf 133603213631667) (lf 53332287348809) (lf 3162407)) (node (lf 88521223397525) (lf 102816283967642) (lf 1135028616763703500) (lf 117657408552976)) (node (lf 100616656707719) (lf 1646665) (lf 1117020815994978472) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 136351119769646) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 7181262859) (lf 1071986469458493610)) (node (node (lf 385039) (lf 14362124374) (lf 385039) (lf 385039)) (lf 1450033) (lf 1744981) (lf 66528306077785)) (node (lf 963870385950048390) (lf 31339772796951) (lf 1794139) (lf 3350935)) (node (lf 106113677861009) (lf 35738222010417) (lf 893029) (lf 119856968712216))) (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884532266470469812234) (lf 7315628109) (lf 1135037413930598572)) (node (node (lf 792721505079378056) (lf 827488) (lf 792721505079378056) (lf 792721505079378056)) (lf 97318524526737) (lf 16443416725) (lf 68727262117948)) (node (lf 972865490711117960) (lf 35737953558569) (lf 8191345281055680184474) (lf 3309923)) (node (lf 434211) (lf 1663171) (lf 128108608413863) (lf 13087506460))) (node (node (node (lf 10403029131) (lf 117660629778496) (lf 10403029131) (lf 10403029131)) (lf 4094009387) (lf 925793) (lf 63779392733234)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 63225610002451) (lf 122609976631447) (lf 3293443)) (node (lf 120407060603027) (lf 33539064487963) (lf 53332555702301) (lf 3252619)) (node (lf 1368103) (lf 6912811079) (lf 66528037642313) (lf 12885426211))) (node (node (node (lf 112711552966797) (lf 1597536) (lf 112711552966797) (lf 112711552966797)) (lf 26391433527334) (lf 50033618214931) (lf 112434528969722038816768052)) (node (node (lf 5838659603) (lf 136355683172466) (lf 5838659603) (lf 5838659603)) (lf 8929061901273753084066) (lf 48934106505241) (lf 3244331)) (node (lf 121506840682645) (lf 35738222026781) (lf 1135028616360984732) (lf 15369109520)) (node (lf 127005875364007) (lf 729161) (lf 58830516477995) (lf 917539))))) (node (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 15638012103) (lf 131407546245347)) (node (node (lf 1140973579) (lf 15705071722) (lf 1140973579) (lf 1140973579)) (lf 97318524510351) (lf 102158438020455122562727954) (lf 136905641320629)) (node (lf 47832446984199) (lf 4094074931) (lf 53332287234073) (lf 3277107)) (node (lf 990878240020267148) (lf 68723570860077) (lf 1859683) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957384) (lf 129206375243915) (lf 62129722712109)) (node (node (lf 95667176464518) (lf 136353804124246) (lf 95667176464518) (lf 95667176464518)) (lf 35737416622097) (lf 7852466261) (lf 66528238829624)) (node (lf 88520954929301) (lf 30790016974870) (lf 50583642390554) (lf 3211591)) (node (lf 1335331) (lf 12953452704) (lf 2007269) (lf 128653061865496))) (node (node (node (lf 92919001391241) (lf 12483035194) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 14832738445) (lf 16040911023)) (node (node (lf 3422740499) (lf 16241279072) (lf 3422740499) (lf 3422740499)) (lf 106114751733905) (lf 47834326425623) (lf 16980541660)) (node (lf 6107144219) (lf 35737953542169) (lf 1810525) (lf 3342697)) (node (lf 10773348927599370633250) (lf 1679555) (lf 1071984270166999238) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 126456722931776) (lf 13624270987) (lf 13624270987)) (lf 11879686315) (lf 7583932433) (lf 134706483585203)) (node (node (lf 99516339658901) (lf 15435956326) (lf 99516339658901) (lf 99516339658901)) (lf 102816619602099) (lf 972895731106496662) (lf 3244315)) (node (lf 120409073868939) (lf 32989308600346) (lf 139103053766869) (lf 9663963152)) (node (lf 56628540203047) (lf 6912794631) (lf 136904835915977) (lf 14362632278)))) (node (node (node (node (lf 1597579) (lf 13087653934) (lf 1597579) (lf 1597579)) (lf 3825541159) (lf 15638012041) (lf 130307900334251)) (node (node (lf 3154255887) (lf 16241942642) (lf 3154255887) (lf 3154255887)) (lf 96218744414351) (lf 133605361377491) (lf 139104933028053)) (node (lf 100615582834823) (lf 7852236853) (lf 136903762043081) (lf 3277113)) (node (lf 213014) (lf 35738221912093) (lf 106994141370980030466244642) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 1053962173196812426) (lf 110016382146554406048989228)) (node (node (lf 216182128902242312) (lf 15369715802) (lf 216182128902242312) (lf 216182128902242312)) (lf 62126769446957) (lf 16443416787) (lf 16712106216)) (node (lf 119307817394325) (lf 100617260679318) (lf 122610379350171) (lf 3162451)) (node (lf 811043) (lf 12953452704) (lf 57181517660198) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 128655343566906) (lf 1138699) (lf 1138699)) (lf 129204361715851) (lf 581647) (lf 7584194609)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 47834259308566) (lf 1949918)) (node (lf 3959644171) (lf 66524816023577) (lf 53332555816989) (lf 3309933)) (node (lf 1417385) (lf 1876169) (lf 1071983720075411622) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 136352327729216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 7584096273) (lf 134156727763122)) (node (node (lf 1237015) (lf 15704391786) (lf 1237015) (lf 1237015)) (lf 133603213615283) (lf 53332287348821) (lf 3260709)) (node (lf 981886983818403978) (lf 12550815914) (lf 139103053766813) (lf 102264245534736)) (node (lf 100617059377319) (lf 127008023044231) (lf 1117020816129425608) (lf 1335392)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 7181279307) (lf 131407411765419)) (node (node (lf 3154239495) (lf 16913031292) (lf 3154239495) (lf 3154239495)) (lf 1071953480082866318) (lf 8043744303020015894674) (lf 9298262528114529304756)) (node (lf 118209782145159) (lf 134152566751380) (lf 136903761928345) (lf 3277117)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 8929278099347788546210) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 12214730806) (lf 13355901063) (lf 13355901063)) (lf 58827831861259) (lf 7315497035) (lf 139104127639725)) (node (node (lf 720655664502898824) (lf 133055537627226) (lf 720655664502898824) (lf 720655664502898824)) (lf 91882494582086001678942224) (lf 14564368533) (lf 2072701)) (node (lf 972865490711134356) (lf 100617260679318) (lf 122610245066907) (lf 3342685)) (node (lf 1859747) (lf 680003) (lf 128108608643271) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 138550948364346) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 925773) (lf 64329148555315)) (node (node (lf 10403111059) (lf 1876080) (lf 10403111059) (lf 10403111059)) (lf 63225475784723) (lf 122610110881943) (lf 3227907)) (node (lf 50031738707979) (lf 94300641436780481642561560) (lf 68725987057749) (lf 3277173)) (node (lf 1876141) (lf 1026937276964864194) (lf 62129454243881) (lf 12215148598))) (node (node (node (lf 112710479093899) (lf 14630469699) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349391) (lf 63228026200147) (lf 66528306159701)) (node (node (lf 5838675991) (lf 16241279088) (lf 5838675991) (lf 5838675991)) (lf 133602945163411) (lf 66526963769431) (lf 3211559)) (node (lf 121506840682651) (lf 102816283967642) (lf 995415378645057692) (lf 119856431841296)) (node (lf 127005875314855) (lf 598087) (lf 1925227) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 138550143057966) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 58829979607051) (lf 1062978719843958954)) (node (node (lf 96216999387275) (lf 15369683030) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622125) (lf 5973385299) (lf 66528305946681)) (node (lf 1253401) (lf 31339772698647) (lf 51133398278171) (lf 3178821)) (node (lf 88521156264080) (lf 35738154893360) (lf 958565) (lf 10201333784))) (node (node (node (lf 84122371432583) (lf 12482797626) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 14832738507) (lf 1067481769849749676)) (node (node (lf 792721505079361672) (lf 1876064) (lf 792721505079361672) (lf 792721505079361672)) (lf 106114751783081) (lf 9003002018649834406036) (lf 68726725247036)) (node (lf 1269787) (lf 35737953558553) (lf 999920078253867162) (lf 3342691)) (node (lf 827433) (lf 1728707) (lf 131407143526599) (lf 119857237147676))) (node (node (node (lf 11476770955) (lf 119859653066816) (lf 11476770955) (lf 11476770955)) (lf 7315234859) (lf 794641) (lf 63779392602162)) (node (node (lf 14161240211) (lf 16644874360) (lf 14161240211) (lf 14161240211)) (lf 63225878437907) (lf 118211661586583) (lf 3326211)) (node (lf 102814874558603) (lf 33539064422427) (lf 68725987057693) (lf 3187075)) (node (lf 30239724216359) (lf 56630687899719) (lf 66528037642281) (lf 12886237248))) (node (node (node (lf 774704907479523466) (lf 1597541) (lf 774704907479523466) (lf 774704907479523466)) (lf 26391433527310) (lf 63227757748243) (lf 112434676543674628493180980)) (node (node (lf 47832446984211) (lf 138554706460786) (lf 47832446984211) (lf 47832446984211)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3309867)) (node (lf 720662262378037388) (lf 68723839311931) (lf 14967070935) (lf 126453501706256)) (node (lf 127005338427527) (lf 860233) (lf 59380809351242) (lf 1335408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2052481c48f09c5 0x18c2482c7790556 0xad440646318b3a 0xaa43b8480d8556) (w 0x2322406c80d0ed6 0x242647c890788ba 0x242e1d983b90b59 0x24360d481af0b5d)) (q (w 0x243e46085d31191 0x174c488c5090f49 0x231428487a89227 0x54c0c7491591f2) (w 0x246645c8855122f 0x244647589111181 0x211a48dc13f06e1 0x16442e3491d82a6))) (q (q (w 0x248628883d6923f 0x2132491c5d30d45 0x1dfa492c8b102a6 0x1bc2493c8e708de) (w 0xf0c0e387230e72 0x24ae126836e9253 0xf5a496c21f0be9 0x93414d492f8896)) (q (w 0x24ce0f3827c9263 0x9fc09f822906e5 0x11bc3c349358322 0x24e647c89379192) (w 0x43c49dc1fb0669 0x24fe23788b4927b 0xe924a0c2f506dd 0x153c3e549438552)))) (q (q (q (w 0xdf43e54945916a 0x25260858332928f 0x252e2d981dd066d 0x6424a6c11109d1) (w 0x7dc41b494f82a6 0x8cc13f495191ce 0x6d417c801492a7 0x1ba43af870492ab)) (q (w 0xc92382c1c705c6 0xdfc1cf49578682 0x19ec1c186ba92b3 0xa942ef865292b7) (w 0xe41f5820692bb 0x258648d819092bf 0x1b124b1c0f50325 0xdfc1d0496584d6))) (q (q (w 0x25a60cc886092cf 0xf0c39a875d0e41 0x7f42e4496b8ac6 0x25be28986b492db) (w 0x524b8c6830cdd 0xcaa43ac8750fce 0x1fac00a497386c2 0x225c00a47eb90f2)) (q (w 0x1f7c00a49759016 0x21f400a47df90b6 0x1f6c00a47ef8fde 0x143449047db9082) (w 0x16942d386c49243 0x5bc005816c92ef 0x3c009816882db 0xef41df853a82df))))) (q (q (q (q (w 0x25ee167836492f3 0x25f62d285a70d85 0x524bfc0d70239 0xa5a3ebc8270fae) (w 0x7f419b49818482 0x26162b583d69307 0x20b441484f71071 0x262628986b0930f)) (q (w 0x23224c5c21f03b5 0x263641688610682 0x71c38687610dd5 0x207c15d81da8e1b) (w 0x1c1a4c7c8e31016 0x1b6e37782e50db6 0x207e4c782bf103d 0x1f9e44f87e703b5))) (q (q (w 0x76a4c7c71f0785 0x1bca405c8e31016 0xa6a370c1c70dc2 0x1a0c35846f380c6) (w 0xea4133836e9323 0x169c343898a9327 0x262e0d886b10d6a 0xdc44cac06906dd)) (q (w 0x205412587ee932f 0x6c40da83369333 0x267612682949337 0x267e1dd83bf09d5) (w 0x19b24d0c24d0c39 0x164430d49a38d06 0x269e34186ac934b 0x26a60fe86470b99)))) (q (q (q (w 0x1f424d5c1fd0535 0xe8a4d6c37f06fa 0xdf43e349af8726 0xf042e749b1909a) (w 0x174c2d849b38776 0x23743868354936b 0x92c37983728e1b 0x203c00a46f38d9a)) (q (w 0x266c00a47d38fa6 0x1624461480f933e 0x26de18880ec9337 0x26e63e081471155) (w 0x26ee2d085a70cd5 0x81a4dec24b052d 0xafc14c42078362 0x5143e349bf83de))) (q (q (w 0xb9c1b749c1909a 0x168c2d386ae9387 0x42c1798332938b 0x204427b881c938f) (w 0x232c2aa88aa903b 0xa9c1d249c98f82 0x17c03280b49397 0x20ac0f388b0939b)) (q (w 0x274623788a4939f 0x1ba44e9c75f0da1 0x8d44eac1c70002 0x19dc35349d7845a) (w 0x276e28486a693b3 0x21a24eec2330505 0xcba4efc8f30682 0x1b4400049e1859e)))))) (q (q (q (q (q (w 0x19d432f46d18da6 0x278e13382568da7 0x279619f83410f59 0x1af2102c1b10409) (w 0xd144ed49e78cea 0x27ae0f385b293d3 0x16560db85a10b29 0x27b6034806b0c41)) (q (w 0x18824f7c4611189 0xe924f8c06500ce 0x174c35449f38682 0x27de33986c693eb) (w 0x224a3bac9d10ee9 0x261242dc85b0682 0x261629d85678ace 0x27460b284910a89))) (q (q (w 0x1b1a4fcc4b50d29 0x22c3bc49fb8626 0x27fe2a389f693fb 0xd92500c1650a7d) (w 0x12bc24c4a0385b6 0x281e1608298940b 0x1512504c1e70649 0x1cba505c3bd077e)) (q (w 0x283638f872f8ebe 0x1ca2507c5d10b59 0xa9c3c147298ebe 0x9d41548a119032) (w 0x28464068a109427 0x21ba50ac6250d7d 0x123c2a24a17868a 0x286e1c487b89433)))) (q (q (q (w 0x287601a803909d5 0x1dc250fc4b307ad 0x288e4358a2188c2 0x2896433858910d1) (w 0x1e3e3cc878f0029 0x1c7a3ccc29d075d 0x1c7e1e1800113a6 0x274e32386450b25)) (q (w 0x289e16882d913a9 0x19b20e4c1c90029 0xbd419b4a298b0e 0x28b617a83769457) (w 0xfc22c9c5a10b25 0xf442bd4a2f880a 0xbd41b845798af2 0x28c624784e48af7))) (q (q (w 0x28ce2b584230a81 0x19aa4a6c9211299 0x123429f8a358972 0x13ac20284e4946f) (w 0x1b6e36d81c69473 0x269251dc4470171 0x10fc29f49a58c86 0x3dc0c74a3d8a8a)) (q (w 0x290617a8670947f 0x1a9a521c2e90665 0x15342914a458cea 0x105420d871e948f) (w 0x292e2c8866a9493 0x14fc29d806b0859 0x293e1c983a0949b 0x294618986670d29))))) (q (q (q (q (w 0x294e30283610cc1 0x13252ac6250bfd 0xeaa52bc02d0812 0x54c2934a598332) (w 0x11f4239871e94b7 0x10640a3852688e7 0x297620c860488fb 0x63a52fc31306dd)) (q (w 0x12242154a61828a 0x132531c3bd07ae 0x9e05f80bb004e 0x642532c54d0a4d) (w 0x18d430c4a67813a 0x29ae17a866c94d3 0x29b640c845d1029 0x63a537c08d0325))) (q (q (w 0x1c40374a71820a 0x29ce1288a2c80df 0x29d639284590785 0x160253bc5090b09) (w 0x151c2c24a798a86 0x29f610d820694f7 0x133253fc0850325 0x157c2c24a8187c6)) (q (w 0x2a160fa83349507 0x1332392c7250785 0x9444aa4a87820a 0x2a2e1a283269513) (w 0xdc2724a8d81f2 0xfcc2714a8f89c6 0xd41034a91951e 0x2a5619883331527)))) (q (q (q (w 0xcc419981d11525 0x1dae230876a9527 0xcca54bc5d30b59 0x190c3674a9981b6) (w 0x2a762f486b49537 0x2a7e34382eb0cd9 0xc9a390c7210785 0xe41f84aa1820a)) (q (w 0x173a551c5c70b92 0x1b0a496c5c7125a 0x54c1b44aa58d06 0x2aa61ec84e6954f) (w 0x17ca555c03f016d 0x19cc35e4aad843e 0x1a1c175866e955f 0x13ac089851a9563))) (q (q (w 0x1c8c1e14ab389c6 0x2ad6211853a8e47 0x1a6255bc5870cd5 0x2ae633586710626) (w 0x16b42d982110bc9 0x2aee34186c48423 0xf0a55ec54d0b09 0x145435843c3941a)) (q (w 0x2afe2768584941b 0x10aa25fc0e9097d 0x2b0630d861900da 0xf64561c0ef09cd) (w 0x2b1e0a48524958b 0xe92564c08d0321 0xd41984acb867e 0xf042ca4acd8666))))))) (q (q (q (q (q (q (w 0x26de06989b68b2b 0xc022c9c1b70b25 0x6c41014301836a 0x125e1df84968407) (w 0x1a5a34ac5a70d29 0x6dc2cb46978b4e 0xfc61dd83f08b2f 0x126a17fc1b505fd)) (q (w 0x6cc129449b877e 0x95e0d9825684a7 0x10aa12ac1b304a9 0xefc24c442b877a) (w 0x8260d882088933 0xbf21f9c3bb07e5 0x6d417d42fd836a 0x1a662d3869885f7))) (q (q (w 0x10b231fc5a50c7d 0xef4217442d877a 0x17c62d185f0885f 0x17ca2f7c5a30bdd) (w 0x168c2fa45f38b46 0x19062d286408beb 0x286231ec5a50c79 0xe6c5084a198afe)) (q (w 0x28161df8a049423 0x278a4fcc5a713f1 0x6dc4e949e38366 0x28be1dd8a2e93a7) (w 0x8ea528c5a714a1 0x6c44af423b8356 0x17862cd85e092bf 0xfa233fc59f0cfd)))) (q (q (q (w 0xed421043e98766 0x8f60d5823c8843 0x17922f1c59b0bc5 0x167c34045e58b36) (w 0x19f62cf867c8d03 0xb8a172c1ad05c9 0x6b417042e3835a 0x18ce2ce863285c3)) (q (w 0x121a317c59d0c5d 0xedc2414487876e 0x12161db84848907 0x7b211cc1ab0471) (w 0x6a40f541ed8352 0x16360d7858c83d7 0x163a2c5c1af0b15 0x43c542458f835e))) (q (q (w 0x1c160d68704950b 0x275a386c8050e19 0xed452449d78356 0x11ce1db84729493) (w 0x236ec6dd0001 0x1b5400046df8dbe 0x1b5e36b80008dab 0x71a000c6d90001)) (q (w 0x1bac0e346d98dd2 0x1bae37681c68dd3 0x71a376c6ef038d 0x1d7c39d41c78de2) (w 0x1bc63af86f48ddf 0x1d2a37ac75f0df5 0x1d8436a46fb8ec2 0x1ba63b086e88dab))))) (q (q (q (q (w 0x1baa36bc75d0dad 0x1d7439046eb8eba 0x63a980008e43 0x1b8a376c7530dd9) (w 0x1ce436e46e38e72 0x1c8e39c87228dbb 0x1c4a37cc71d0df1 0x1c7438d47138e3a)) (q (w 0x1b7e38e86de8e37 0x520d8c1b10029 0x6dc00a41cd839a 0x69e0d38014836f) (w 0x520d9c1b30029 0x72c00a41b5836a 0x1c763f180148397 0x5239cc7f30029))) (q (q (w 0x200c00a473b8fee 0x1d4e3ff80148e97 0x523aec7b30029 0x1fec00a475f900e) (w 0x563b480148ec3 0x76a003c00703b5 0x440ed400d801a 0x76e3f281da8023)) (q (w 0x162a2c6c3b90b19 0xee42c7458b8772 0x16362cc858c8b1f 0x163a2c5c5990b15) (w 0xf042c9458f8b32 0x165e2d085968b27 0x29423b4c5a113a5 0xf040db47b3895e)))) (q (q (q (w 0x69e3f081a6836f 0x1ce238ec3b10e39 0x22040ed473990fe 0x1cee441873a83b7) (w 0x1d4a3a5c88f0e95 0x1ef43ae47539116 0x1d7e449875e8ebb 0x523b0c8870ec1)) (q (w 0x13c439140158ee6 0x62c229477389f6 0x1a923dec529099e 0x194c35d87e3873a) (w 0x3400381b48fcb 0x1fde07a83268fe7 0x106429447fb868a 0xe82401c1530fff))) (q (q (w 0x1064291480786fa 0x125c070866c9103 0x221e1fe89289107 0x223e2ec85db1251) (w 0x5aa4e9c06904a9 0x37c1b84a5180d2 0x2b4648d8524959f 0xd92569c6dd0e11)) (q (w 0x2b5e1be8ad5828a 0x71a56cc3e30991 0x12b451a4adb8ee6 0x19b42578670946b) (w 0x138c2df86ce95bb 0x40c07e86de95bf 0xe443704ae18326 0xe242aa86be95c7)))))) (q (q (q (q (q (w 0xf941ed871e95cb 0x2ba62aa847c95cf 0x125a55bc471156d 0x1b7c3994aeb81b6) (w 0x2bbe238866e95db 0x642578c3450d4d 0x8bc4944af3810a 0x28a61678a2895eb)) (q (w 0x1f4a57bc2cf0665 0xcc257cc115022e 0x11c429f4afb8436 0x28fc2658afd827e) (w 0xfbc2754aff81ee 0x2c0e2408a489603 0x1af2582c0f5031d 0x9ac32046598cb2))) (q (q (w 0x13a2584c621160f 0xc40d84b0b81de 0x2c3e339865a961b 0x2c4637487430bc1) (w 0x2c4e316862b1251 0x29c258ac68f0d8d 0x11c42724b17827e 0x2c6e33986b09633)) (q (w 0xdc254cc0e11531 0x2c7e09f8b1d859e 0xfa2590c03309d5 0x97c31943e98e4e) (w 0xf0c24247278bfe 0x15c42b983d68787 0x1a2424584be9647 0x2c963708750897f)))) (q (q (q (w 0x24b2593c1530a51 0x189435c4b2989b6 0x2cb623884e29657 0x1ae435e82650c5d) (w 0x2cc63a6862e965f 0xdc2599c0990dbd 0xfac2e34b358626 0x247e321891e966f)) (q (w 0x114a59cc5911571 0x2cee1f284cd0036 0x190c59ec5910c31 0x1aa4185867e967f) (w 0x1a24245866a9683 0x2d065a086a29687 0x19b25a2c9f70d4d 0x7dc19a4b478d16))) (q (q (w 0x133406484869693 0x11042164b4b8992 0x2d3e0cd83ac969b 0x159639087350ac9) (w 0x64239ac443016d 0x45c5804b51889a 0x2d4e1ec84e89603 0x10d621e84350bfd)) (q (w 0x1b3a5aac6e10e8d 0x1d3c5974b578afe 0x19d4595474f8e46 0x2d6e0b08a1896b3) (w 0x4e25aec0930dbd 0x19cc3364b5f936e 0x173c20385c896c3 0x1b1c333837096c7))))) (q (q (q (q (w 0x2d9e22784cc96cb 0xdc2549ca930d31 0x10fc5604b6982c6 0x1b12560c591167a) (w 0xfbc2744b6b8cca 0x2dbe1f683d696db 0xdca5b8c2cf064d 0x2dd61288b7382be)) (q (w 0x12625bbc0e501c5 0xe8a5bcc54101be 0x11c42644b7b86fe 0x2dfe34f86bc96fb) (w 0x1902567c0e1159d 0x2e063108619048e 0x2c625c1c24706e5 0x11c432f4b8581de))) (q (q (w 0x15025c4c2cf170f 0x10b42a04b8b8826 0x2e3e17a8330971b 0x20625b0c58716c1) (w 0x15a41eb476b8ed6 0x111458348198ada 0x8ea583c6190c42 0x13a25c8c6eb0dfa)) (q (w 0x143c2744b9387da 0x13b43584b9587d6 0x133a5ccc585172f 0xf5a5cdc47f01fa) (w 0x2cda5cec50f0a16 0x10145514b378bce 0x14541eb4b9f8b8e 0xc4c34b4ba18a2e)))) (q (q (q (w 0x2de65bc853a9747 0x14fa5d2c6370d91 0x1a443574ba782ba 0x29a62118a689753) (w 0x2e25d5c6910d8d 0x18d43644bad8106 0xdcc06e82fe975f 0x16525d9c36f1763)) (q (w 0x1bd411c4bb58c86 0x16f42734bb78db2 0x1ad43588335095e 0xb9c1b84bb98226) (w 0x2ef609f818e9777 0x28ba581c4771605 0x13542e34bbf806e 0x2f0e34386b09783))) (q (q (w 0x2a925e2c4950ce1 0x188c3624bc78ace 0x1114220853a9793 0x2a962b58aa49797) (w 0x123c2bf8bcb1739 0x2df65be866a9797 0x2f3634382ef0cdd 0x2a965ce8bcb1549)) (q (w 0x2d25e5c38d0741 0x220c3354bcf80f2 0x2f462c3861e9107 0x1b3a5e9c2f51529) (w 0x88c2f94bd58c92 0x2f6633986ae97af 0x94a5edc13f0321 0x1ba43814bdd84d6)))))))) (q (q (q (q (q (q (q (w 0x1a3c35846e9856e 0x2f7e34783d68e07 0x2b8258acb1507ad 0x15025f0c1910286) (w 0x10ec3a74be39032 0x1ecc365474f8d72 0x2f9e23884ea97cb 0x1b825f4c3cd0aed)) (q (w 0x16ba5f5c2af0566 0x64a5f6c5db03c6 0xc143824bef820a 0x2fce0cd83aa97e3) (w 0x2fd639187590cf9 0x13925fbc30f094e 0x19aa5fcc493022a 0x2ff62458bfb8d0a))) (q (q (w 0x2fde35f8bf70d71 0xdda5ffc105122d 0xbc43374c0185f2 0xb8638382e09807) (w 0x1812602c7230eb1 0x3bc0c74c07846e 0x2e9e24a8ba69813 0x24b2605c4ab0935)) (q (w 0x80a606c5c70816 0xf4431f4c0f8436 0x1aa432883a49823 0x304e23d84ca8ca3) (w 0xdc260ac47b0991 0xb3c1984c1792aa 0x306e34886b09833 0x1b1260ec68b0d8d)))) (q (q (q (w 0x9bc3624c1f8d16 0x308e14e83a89843 0x1abc612c4b50d2d 0x102c11185f4984f) (w 0x30ae22180809853 0x1a92616c5911259 0x36c0d84c2f931a 0x1bd411e40db806a)) (q (w 0x92c1b94c318db2 0x20dc22e882c9867 0x30de22e8836986b 0x20e261cc45f0ed9) (w 0x9341bb4c3b869e 0x30fe2c88620987b 0x20e2620c3890d7d 0x177c5894c438a12))) (q (q (w 0xd3c1d04c458bba 0x52c0a786de988f 0x2f2e1a48bca9893 0xe341d0830b0d79) (w 0xa7c15186d89897 0x5340a886dc989b 0x314621d8632989f 0x314e1bc83470741)) (q (w 0x315614f82a3038d 0x20c4008800d0fad 0x31660b1837298af 0xa2e018828b181d) (w 0x19aa607c00718ad 0xa6262bc4b50956 0x9341b94c5b8142 0x317e2c88c5698bb))))) (q (q (q (q (w 0x278e14c89e30535 0x2baa630c1f30b91 0x11042154aeb8956 0x2d02631c6210c36) (w 0x20c46074b41980a 0x301616383ae9063 0xdc2607c2c50759 0x3440c44c6585f2)) (q (w 0x9bc36440d1830a 0x2cf42c88b0898cf 0xbbc343866c9613 0x2ade55b8a54967b) (w 0xdba634c1f30529 0x642635c37301ba 0x144c3cf4c6d828e 0x14fa637c33f131a))) (q (q (w 0x7741404c718ace 0x1ace33986b298e7 0x13a263ac31305fd 0x232a63bc4e301b6) (w 0x12cc29f4c7994aa 0x3640da4c7b87ae 0x19ac18982fa98fb 0x18a435d4c7f8ce2)) (q (w 0x139420283f29903 0x32162488c8389d6 0x19c2643c4610ef1 0xc4c3384c89891e) (w 0x2752645c48f0cd6 0xbec3384c8d84ba 0x31ea647c48f1916 0x7f419a4c7b947a)))) (q (q (q (w 0x6cc0d8829a9923 0x173c10f82029927 0x31bc41642038b8e 0x3256222864098df) (w 0x2f763108bdd0c31 0x1cea64bc3eb07ad 0xc041994c9983ce 0x326e19a820703a2)) (q (w 0x1b1c36284450aed 0x327e4e288de993b 0x2b2a650c2db0649 0x16644ea4ca38552) (w 0x101c27443b98772 0x23c1404ca58816 0x2c6e58d86bc811f 0xdc430587b30d89))) (q (q (w 0xcc2e7460b86e6 0x19d43524ca78062 0x13941f58c7a9953 0x9fa63dc99f09d6) (w 0xdc2e74cab8552 0x180432b86ba995b 0xd8c0ee8c18995f 0x12b424c4c1984fa)) (q (w 0x32ce0f388c09963 0xe0e168838306c5 0x278265ac63b0d91 0x16f41034cb783ba) (w 0x32ee2c4865c9973 0x1b1a65ec6350d89 0x102c3574cbf8a56 0x19ac65e83bf07ae)))))) (q (q (q (q (q (w 0x2aea65ecc570d06 0x1a0c3588cbd0b4a 0x186c2208620997b 0x330e230876e9983) (w 0x32ac662c45d10c1 0x331e0f382829957 0x1e0a664c83711ce 0x33364628ccb88be)) (q (w 0x3334655c09d1955 0x20b44b1879e999f 0x334e22e8c8699a3 0x2746648cab14d9) (w 0x8a412683a914da 0x17cc0e882fb0446 0x19b433580e10816 0x22d455e88c49957))) (q (q (w 0x2740c94cc991f6 0x1e7c66bc0f519ab 0x336e22e8cd9905a 0x79c1404cc99992) (w 0x337e22e886a99bb 0xbea659ccb31059 0x3842f981d106e6 0x3386335840b0cda)) (q (w 0x144c2768cc914d9 0x332662b8cbd1106 0xe4c671c2a90745 0x231446587c110c2) (w 0x23ec54187ca99cb 0x132a672cce508ba 0x33945364ce7820a 0x13b465e8cc902c6)))) (q (q (q (w 0x19ac07081d105f6 0x332666086450cda 0x3322672c45d1999 0x88c6558ce10752) (w 0xefc62b83d70be6 0x32ae20585a30cd6 0x22fa664ccc510d5 0xf5c670c8d708ba)) (q (w 0x229422e889a99d3 0x33b65048a6c99d7 0x1aba677c45d11cd 0x28bc1014cab9956) (w 0x1f2a678c2530006 0x1f02679c851028a 0x33cc22e8847028a 0x33de543889a99eb))) (q (q (w 0x33dc22e8ce71149 0x7fc2e783d9186a 0xbbc678824f036a 0x169431c85e90fe6) (w 0x2cfc5848621173e 0x190c26888830a6a 0x11c41df8cbd1536 0x13b4336866b01c2)) (q (w 0x114a655ccab18ae 0x33de4738cf187c6 0x1ac267cc45d1149 0xdfc1b14cab9956) (w 0x8e436e86fe99f7 0x34003874a8473 0xaec0034cfd91b6 0xaec3f94cff857e))))) (q (q (q (q (w 0x1c3ed4d01857e 0x822681c84b001a 0x341614b82930c8e 0x1c0d981b10529) (w 0x1d4a683c1db001a 0x18c5864d0988ba 0x1dba586c297052a 0x446814d0b88be)) (q (w 0x34366358b0c9a07 0xdca683c0111a0d 0x343e11f8d0d9a1a 0x344629884ad0935) (w 0x344e36284b90d29 0x443ef4d158d92 0x21964328007001a 0x345e0fd810f066d))) (q (q (w 0xfc268cc45f0ee1 0x16442e74d1b96c6 0x347e34182fe9a3b 0x344e31b8d131749) (w 0x18fa690c4ad092d 0x348e36386c5088a 0x90c4f14d2592ca 0x18dc30d4d278536)) (q (w 0x34ae32282431a53 0x1d92696c23f06e5 0x1f423b2c7cb08de 0x19b2697c54d0a9e) (w 0x117445a4d318ed2 0x1f3c284878a9a67 0x22e4284879c9a6b 0x211c2a787b69a6f)))) (q (q (q (w 0x34ee3238c829a73 0x34f6370873f0b19 0x1e0a69fc4931905 0xf642294d4188ba) (w 0x151451e842c9a87 0x351e0fd83369a8b 0x17326a4c64518c5 0x117c3bb4d4b8c86)) (q (w 0x1efc2af88ba9a9b 0x19d44784d2f9a5e 0x1e2433a87849a9f 0x354e2c488329aa3) (w 0x28626aac26706e5 0xbbc4954d5780ce 0x356615f81da9257 0x24c26a4c24d1a91))) (q (q (w 0x93431049318c8a 0x2bbe3398aee9ab7 0x1de26aecc871189 0x33946ae4d5f9a82) (w 0x272669789c89ac3 0x34be63280df0cdd 0x358e2728a8f0231 0xa4a6b2c1f118b5)) (q (w 0xd414c4d678142 0x35ae3668d69805e 0x35b619a833118fa 0x1abc358840b1559) (w 0xf3455686b49adf 0x35c66b78697096a 0x84c1848439110d 0x194c35d86b904c2))))))) (q (q (q (q (q (q (w 0x10a40b08540910f 0x297c03483709ae7 0x9bc14a4d758626 0x95a6bbc6cd04d6) (w 0x194a6bcc29900ca 0x12409a4d7b8ba6 0x35fe03581689afb 0x5aa6c0c6910d89)) (q (w 0xdbc1b880691a5e 0x360e20c85269a5f 0x18026c2c1630a7d 0x101448f4d878466) (w 0x17a42e44d898816 0x31ee2bf8c7a9b17 0x5c26c6c5e70d69 0x16242d94d8f80d6))) (q (q (w 0x207640e88149b23 0x364e27b84ff0f3d 0x364c3d684f91191 0x226c284879a9b2b) (w 0x366607083009b2f 0x19c26cdc3130cce 0x365c4534d9d88e2 0xc4c1984d9f9b2a)) (q (w 0x26ae32389aa9b43 0x2a426d1c28d0d9d 0x1ea26d2c4e3080e 0x1dd444d4da788ba) (w 0x36a615d83a88eeb 0xc026d5c0650529 0x36b619a833101b2 0x1b3a6d7cda30661)))) (q (q (q (w 0x44409d4db18c8a 0x36ac14c4db38082 0x17422480809b57 0x36d60c181890d92) (w 0x36de111821f0531 0x36e627184070d69 0x36ee27686b51b3d 0xdc41b9824b18f9)) (q (w 0x36fe32386ce9b7b 0x4f2349c69307ad 0x24436f4dc181ce 0x2e846e04dc38e4a) (w 0x165e1e085969b8b 0x36a3b4c3c10ed1 0x134c57540db877e 0x2bae06f8d1089a7))) (q (q (w 0x2ab2615c0611855 0x15fc4814aad8b46 0x268632289a09207 0x365a602c19d1809) (w 0x443f94d119b26 0x31a63238c688fe7 0x12fa6a3c1171a8d 0xe6c63744bf8a1a)) (q (w 0xee60d783b898df 0x344a69dc6cd1a75 0x143c6dc4d1383aa 0x2536004894c9b27) (w 0x2ae2526c9791499 0xedc1e14ab99376 0x2fd62cf8bf48787 0x35ba11cc1ab0471))))) (q (q (q (q (w 0x7646e24d6f938a 0x2ee62858bb89b2f 0x3112589c59d1625 0x166c4474c458b36) (w 0x29400180a6911f 0x186c036842a814b 0x76c3f940a78c32 0x12fe2b884be8fe7)) (q (w 0x2c226dcc56b175d 0x190c5604b098c86 0x30b63218c2c9583 0x340a6e2c37d0745) (w 0x1a64336484b9096 0xbc5904d0395ba 0xc00281689643 0x371e2a3853e82d3))) (q (q (w 0x1e226e4c5890b5d 0x9ac12b4dcb88be 0x1f7a6e6c2951b56 0x16c26e7c00f0026) (w 0x16940534dd187c6 0x16846eac3d31ba7 0x37662388c829baf 0x376e1808005040d)) (q (w 0xcd26eec3f309d1 0x7f46b74ddf805e 0x219412081ca9bc3 0x373e6e782eb05ee) (w 0x2c326f1cde10669 0x2d8c2fa4de580d2 0x9a405d4de78b92 0x174c4804de9852e)))) (q (q (q (w 0x2d542f14deb91da 0x2d5607381888bc7 0x37b635783130665 0x37be30d8cc10c81) (w 0x37c647485d311f9 0x37ce47285d311e5 0x346fac0111925 0xaec15f81db19fe)) (q (w 0x34008873a9bef 0x37e615f82bb19fe 0x1c00680110ebd 0x346c2e74dfb91be) (w 0x37f6207804c9a37 0x38a6ffc4490105 0x35c1b84e0188e2 0x274e4e983709c07))) (q (q (w 0xcca702c1d51386 0x11ec32d4e078226 0x382e135836e9c13 0x38365e9821b171d) (w 0x6da236c46d0e45 0x1684003800d0022 0x384617387f29c1f 0x1a5a709c0110361)) (q (w 0x11843c44e15895e 0x23ec33a88f69c2f 0x1f3c2aa88b89c33 0x387614283a89c37) (w 0x1c5a5dbc25d176d 0xafc1d447178dda 0xdcc035816a9c3f 0x162454b4e2198d6)))))) (q (q (q (q (q (w 0x38962e986a49c47 0x389e12686451a19 0xf041de83c71701 0x38a606f86709703) (w 0x2a3a715c48f0cd5 0x50436f4e2d891e 0x3cc36f4e2f8286 0x38ce0b185409c63)) (q (w 0x187a71ac19d0755 0x38425dac61d176a 0xdda71bc2c5058e 0xd41994e3981ae) (w 0xcca71dc2f5171e 0xd40fa8e3d9c22 0x39065f587249c7f 0x13ac4cf8405143d))) (q (q (w 0x115c3924e4389ca 0x345460886949c8b 0xfbc2e64c119a46 0x3882723c5930ed2) (w 0x12cc3584e498a66 0x43c09c4e4b8d1e 0x377e0188dde9c9b 0x393e17a82e70d2d)) (q (w 0xdba728c1fb0535 0x19143104e5385e6 0x24c432289f09cab 0x30441378d149caf) (w 0x37bc137861a9cb3 0x397620985449cb7 0xcc272fc1150665 0x11c46e34e6183fa)))) (q (q (q (w 0xcd40fb8e109b8f 0x2bbc35e4e638666 0x309c35a4aef8a4a 0x39960b28b0c984f) (w 0x2c4c62284fb0d45 0x39a616d83269ccf 0x309434b84af151d 0x1a40368a188d2f)) (q (w 0x34008878e9cd7 0x1e8e3d180070f46 0x4400680070ec1 0x7bc19a48d391a6) (w 0x39be11f8c6a9cdb 0x39c600880070365 0x1efa739ce0f1a05 0x39d60c8894f028a))) (q (q (w 0x22c273bc6830d5d 0x10644554e798b12 0x39f620c8a5a9cf7 0x1e6e08280f50f35) (w 0x39fe41082331069 0x3400880070fdd 0x3a0e0a387b69d03 0x1e6c3c880f71051)) (q (w 0x79c07a87a48f37 0x3a1600680149053 0x1cea740c8bf1d01 0x233c0068011000e) (w 0x33f60088cfc9d0f 0x2134744c08b19b9 0x104c3014e8b8ede 0x79c4754e8d8c46))))) (q (q (q (q (w 0x390c29f4e8f9072 0x3a462bf848f147a 0x114a749c4390e3d 0x3a5e1f18e95813a) (w 0x323274cc1050651 0x3a6e140827d00aa 0xa6a74ec1451609 0x19cc5144e9f8436)) (q (w 0x28a635289570b5e 0x34a2750c2ef168d 0xcfc1d04d29848e 0x3a9616c832a9d47) (w 0xd8c1b280590475 0x3aa622486409d4f 0x3aae08681110365 0x3ab6465868b118d))) (q (q (w 0xd46ba8e030361 0x3abe18983310666 0xa02758c687118d 0x3ad614e8eb3813a) (w 0xccc75bc0ef19a9 0x3aee40a83131d73 0x3af6416898d064d 0x1f0452c80f50f3d)) (q (w 0x211c04e81450326 0xc4c533813f06e2 0x3afe75d882d102a 0x2312760c2db1d61) (w 0x205413f8ec38552 0x2632762cebf10c2 0x20b4194832b1d82 0x3af432e8eb09d83)))) (q (q (q (w 0x1b7439f82d90b16 0x8cc11581c70dc2 0x1fb445e887b0462 0x7940ef86730606) (w 0x3ac64168ec103ce 0x232c46382db19f5 0x3ab275ec6910d0e 0x3af44c68e6912b2)) (q (w 0x3b047588ec504f2 0x218475d882d102a 0x9e41d24ead9d7e 0x20544c68ec50652) (w 0x3afc4308ebb105a 0x3ab44238a5f0452 0x3af604886dc9d63 0x9e41cf8391038e))) (q (q (w 0xca416e81df03ca 0x1fb445e887b064e 0x1b8431686529d83 0x172439f88c50ba2) (w 0x230432e85870b16 0x9f40ee81e70636 0xc0c36687ed117a 0x18ba763c82d102a)) (q (w 0x1aec3a8862f887a 0xaa41ce86e10d7a 0x3b0419e8ec7053e 0x1a1c46588c71d8a) (w 0x9542fb8eb10d22 0x211c6ba8a5f0452 0x7543f688bd1d5a 0x20b440a86730606))))))))) (q (q (q (q (q (q (q (q (w 0x35d675f88611d76 0x3ab62bf81051135 0x211a758ca4f0f81 0x8a41b78ebf929e) (w 0x2054189809d1d8a 0x20b46ba8ead1156 0x19cc5cb48159d76 0x157c5cbc6bd0b0a)) (q (w 0x169c2d186ac9aeb 0x284c406886a9d77 0x284e3128d86901b 0xb22760c00b05f5) (w 0xb2605d80b70442 0x2ae2762c2c30759 0x3b1e1e083bf0792 0x19ba764c2451281))) (q (q (w 0x3642724ecb85ea 0x3b3e0f882989d9b 0x2b8a768c5570e45 0x2844aa4ae3871a) (w 0x1d6a769cdab0532 0x193c35d4ed597d6 0x156c2ab87249daf 0xc2c76a867c9db3)) (q (w 0x3b6e21486209dab 0xcd2768c55b1da1 0x36b276ec201021e 0xbb41b84edf8caa) (w 0x3b8e01081ea9dc3 0x3b961a1833b0dc1 0xf5a773c24b06dd 0xd345894ee996c6)))) (q (q (q (w 0x280624a8a009dd7 0x26f2776c24f052d 0x329c68d49bd813e 0x2dfe5bf85849ddf) (w 0xe8422c86e11db2 0x2dfc1d04ef19796 0x3bce0a786d096ff 0x2cc26c5c1f31b15)) (q (w 0x3bc0c94b318dd6 0x3bde31286009deb 0x3be61b2831d031d 0x82277dc15306c9) (w 0x21414c4efd8436 0x3c0662487249dff 0x2b52781c1010da1 0xb0c5a74ad58712))) (q (q (w 0x3c1e15a83a29e0b 0x3c260c7835d064d 0x1a02785c54f158d 0x1bc436c46818946) (w 0x3c3e13586c89e1b 0x2e1a788c6830d8d 0xa741d14b878ce6 0x3c5608081929e27)) (q (w 0x52c0a786d1012e 0xe841d18ef9189a 0x3c5c19c83a09e2f 0x3c661548b7a9e2f) (w 0x16bc2d983fb0bc9 0x3c6e18f81928bcb 0x3c76141818b0655 0x2d866c38b610d75))))) (q (q (q (q (w 0x1b64779c14b1de5 0xe1c0f281df1e3f 0xda41b183831e3a 0x3c0e07d8f029e43) (w 0x8c40f281df144d 0x153435e4f238456 0x3c9e11983629e4b 0x1982794c1df13a9)) (q (w 0x162c340c65d0d02 0x1b6437086ef0eb6 0x32f62c88cbc9e57 0x71c2c586790cb9) (w 0x159c3634f2d8e7a 0x3af604b8ebc9e5f 0xbea798c22b04f9 0x3af439e4f3381c2))) (q (q (w 0x1a24774473d8b1a 0x2bba774c6430b22 0x346a79ac54d02a6 0x25ec79a4f378b22) (w 0x9bc30e4f3582a6 0x32c5f84f3984ce 0x245a5f8c36706c6 0x35a463e4f3b81de)) (q (w 0x7f464883311b56 0x3cf62c48ef69ad3 0x3cfe6b783131ae1 0x18026b6cdab1ad9) (w 0x21d2628c35b18a2 0x19cc4914f418216 0x39dc2058bd69e87 0x102c5914bd79322)))) (q (q (q (w 0x3d164c88e771e22 0x1a442f9840b0d61 0x1a446914f479752 0xbac5a34f4983aa) (w 0x3d2e0ee85b0968f 0x19fa774c6351dd1 0x19fe35286a9094e 0x1ad2592cb250c65)) (q (w 0x18127a6c5e70a2e 0x847794f4f8b12 0x27414181910326 0x3d4e3a385e49ea3) (w 0x54c5334f558dc2 0x3d6675e8c549eaf 0x1f8e2e987e31af5 0xcd27adc1ef1b59))) (q (q (w 0x2de27aec1dd01de 0x3ce27afc68f0c12 0xd043da4f6180ce 0xb9656982e49ec7) (w 0x2b4e480854d1171 0xcaa7b2c02b0271 0x16027b3c1dd059e 0x58c2c04f698982)) (q (w 0x3db662781c69ed7 0xcd411481dd04f5 0x64c09f80ef06e6 0x3dbe153827b8322) (w 0x3dc600481fb1ad9 0x3dba7b9c24b16e5 0x2c7c1934f6f8116 0x2c7e1a0810514e2)))))) (q (q (q (q (q (w 0xdc27bac7710eda 0x3dd43c34f779c22 0x9a40c34f7588be 0x2a0c3da4f7986e6) (w 0x3df627b83411ef7 0x4147bfcb1d064d 0x2c5c27b8f7b1f03 0x13dc7be8a830f6a)) (q (w 0xb3c48d818e9ef7 0x2c7c41d4f7d864e 0x2a0c4804b1f9ef6 0x3d9c53f82989ef7) (w 0x37ea7b3c2c106e2 0x117447c4f839a5a 0x33940cb8b1f1f0b 0x1ee427b8a829f0f))) (q (q (w 0x20da7c4c87110de 0x1b9c0ac4f8b8552 0x2745f741598dae 0x65c7c38f888dcf) (w 0x59c3df4f8799ca 0xaf47088377157a 0x27c14d829703de 0x2a0c3e2875d0496)) (q (w 0xdba7c6c93d138e 0x7bc15e8f8f9c22 0x92c04f829b052e 0x13dc7c688e312ea) (w 0xa5a7c6c93d138e 0xe4c125809f1e26 0x3e3448087cf0ebe 0x2e27c6c9c7127a)))) (q (q (q (w 0x1d741b9805f00ca 0xa0a032c047150a 0xddc7c8c1dd0452 0xd347784f938662) (w 0xe7413d4ef18742 0x1f3412c8ef1148a 0x2747c982f51c22 0x1eec53689c700ca)) (q (w 0x1963e287b10f86 0x9ea778c13f14cd 0x19414e8f95813a 0x13dc7c68a6d1de2) (w 0x3e5e36e8c5480cb 0x19627b8a8300c9 0x1c927ccc26b06e5 0x157404e845917c2))) (q (q (w 0x3e3453685850ab2 0x2024470889509ee 0x1f3a032c0650fa2 0x1c325f0c9011506) (w 0xe84151829f1896 0x29b418c811f135e 0x1f3c1c9855f1f1a 0x3e240cb80651202)) (q (w 0x33940cb8f870e1b 0x3e3622e88fa9f0f 0x20b44c68f6b1f01 0x100401e4f6b8982) (w 0x3f436e8051015e 0x1b8c0c881930206 0x14649e8998807b 0x71c01e808b14da))))) (q (q (q (q (w 0xf61c8839d06e6 0x1fb445e811f13ce 0xbd446382f310f6 0x2be1a6834906e2) (w 0x1aec1d1864d1189 0x22f408f803d10c2 0x19d4179887b0fda 0x1de41b882f5118e)) (q (w 0x2324430834d0692 0x231c33a86a70d46 0xf6464837105ea 0xe8c21e826315b5) (w 0x1dca200cbcb0d76 0x10041c881c70872 0x1fb445e834d015e 0x231c33a8bcb10f6))) (q (q (w 0xdca057c37105ea 0x2bc4e58a6d00a2 0x232401e837105e6 0x197a01ec8610ef2) (w 0xb3c463867508f6 0x22ac08783331c76 0x57c0ad81630fde 0x232c4648f6b007a)) (q (w 0x263452740519f0e 0x14602881a2815f 0x232c43080af0f81 0x100604e8f92815f) (w 0xddc199810f1332 0x399c462443d938e 0x1af435d834d0ac2 0x231c33a8a4f1796)))) (q (q (q (w 0x1fb421e856185ea 0x21843e0839310f6 0x3024199443d9196 0x1fb42b0813f0dc7) (w 0x232c3e0839310f6 0x1440cb80af087a 0x1467c388611192 0x15861d983b7099d)) (q (w 0x77413c829914d9 0xb9213cc29d010a 0x29e23b9c1ad0196 0x1ac461585150932) (w 0xbbc18982ed030e 0x150c6a6451581ce 0x4bc33381871856 0x36dc35786b5184a))) (q (q (w 0x2fbc042809d14da 0x29e64e287f3032e 0x36dc49381e714d9 0x13b419586b5153a) (w 0x29e45f78085157a 0x1444e281970fe6 0x130428a8105059e 0x29b228ac19700a2)) (q (w 0x2b6e11f8a7999aa 0xdcc1b881050a2a 0xe9415a88368a2b 0x82c376870f06aa) (w 0x1f54417869b023e 0xd56153827e856b 0x14560cb85151871 0x30e2387c2b10749))))))) (q (q (q (q (q (q (w 0x14560cb8515162e 0xc1c1cbc717072d 0x14540cb8dca8e2f 0xcd46488f3e8a2b) (w 0x63c04580ef14da 0xbd409f89c50322 0x65c09f86e31a82 0x87c7bc8e108dc7)) (q (w 0x1abc096812f066a 0x1a612c9c50d62 0x61a615ca851ef2 0x30ac0da837300be) (w 0x309472783c901d2 0xdc44e389c505ce 0x145628a80510dc6 0x3302371c47b0a49))) (q (q (w 0x4143da4c258b22 0x23da615c18f0abe 0x12405c4f8188ba 0x3e4e5338a6c9f0f) (w 0x1ed47cdc393172d 0x23ba615cc2b14e2 0x8fc7c94f9d88ba 0x14409f8c2a9f3f)) (q (w 0x2c5c41d4c2b8a2a 0x3e7c1b74c2b9856 0x3e86125875c9f3f 0x1b4475e801714da) (w 0x1f0c3dd86d9038e 0xe441c68fa38f62 0x1fcc5cb820b17de 0xce47d14fa5938a)))) (q (q (q (w 0x9641938193067a 0xbbc17c83731f4a 0x2e627d1c105059e 0x5347d14fa58d0e) (w 0x3e8e1b887bf02a2 0x3e8a7d3c3390db1 0x3e8e53889c91f36 0x1ac43398b1d0cbd)) (q (w 0x1efc23d8c1309da 0x9e41954b1d8f9a 0x3eae1898b989f53 0x3e8c0828f9b1639) (w 0xb047674b1d9392 0x34b412587f30eba 0x2fbc042809d14da 0x3eb64e28fa386e6))) (q (q (w 0x3eb27d7cd2d14d9 0x93453c4fad9f36 0xbe47d64fb186e6 0x3e967d283711f5b) (w 0x3ece049809902b1 0xdc417f80c10326 0x1ec43dd810506b2 0x3ed47d583709f6b)) (q (w 0x3e947cdcf9b14e2 0xbe47d14fa58a3a 0x13b42654fa386e2 0x1a1c5e686b108e2) (w 0x3e8e08289c51f46 0x161c0ee85cf0f8d 0x198419583d907c6 0x3ecc06682dd1736))))) (q (q (q (q (w 0x3e8c3e6818f0326 0x1eec28e810506b2 0x2c747d2855f0f62 0x14428a81a31856) (w 0xe8c6258c54963b 0x35d61c98d749f47 0x14458e8fa58f6a 0x17b435a4b1d8a2a)) (q (w 0x18127dac3d71f57 0x26419e88f50772 0x3ec40a18141089a 0xe3c0c78193064e) (w 0xb3c1b982290716 0xe8a7d8c10506e2 0xb3c7dbc1931f52 0x1f440828fb106e2))) (q (q (w 0x3ee61608d649f63 0x2c747d8cfb11075 0x3cfa58ec5151856 0x3e4a615c9c503fa) (w 0x35d44e3875d127a 0x4fc260858102ce 0x271c49e8fa09aeb 0x6d401f8e4c9f43)) (q (w 0x1ac472783c9097a 0x3d741414e4d938e 0x29b47aec09d0326 0xe4c1b982291f42) (w 0x92c615829a9f43 0x24f43ae8c2b813e 0x1641414fbb938e 0x3f419a815903ba)))) (q (q (q (w 0x64c0c880ef0206 0x1ec47dd8a6d013a 0x14745cb855f0f76 0x13047d081a30b02) (w 0x35d41b8857b06b2 0x14428a8b1d1f1a 0x2c7604581928a2b 0x68c6bac1971a31)) (q (w 0x1154277871e9f43 0x50c0a080991f77 0x11640c781930b0a 0x157c42c87dd10c6) (w 0x3ef608288710f72 0x35d628a88231aea 0x393268cc5151a31 0x11647dd4fbf957e))) (q (q (w 0x161408180fd1f77 0x3efc0278c2b14f2 0x21643ee886305ea 0x21c40cb87b90abe) (w 0x43c4ca87de9f7f 0x271c7df833306e2 0x14428a8d751a32 0x346653787788a2b)) (q (w 0x1de4416810514dd 0x3eda7dfc5151aeb 0x232c3e08393020a 0x230c3148cae9f6f) (w 0x8a412681c70ee6 0xa5c36e833d0672 0x2640498141149e 0x64c0c7829d010a)))))) (q (q (q (q (q (w 0x1b9c5368fb70746 0x21ec3f688bd06b2 0x41446587c10726 0x20b47df8197195f) (w 0x2dca7dbc51510c2 0x29b449e87ef1332 0x271c28a88611ede 0x14543bc81a31f6e)) (q (w 0x1aec2fd865c9f7f 0x1bfc62a823d0616 0x7740a182830dba 0xa7c19a8a4f0322) (w 0xe8c077810301fa 0x22f41ac809d19aa 0xb3c1c9887b0fda 0x1fba0a1c2f5118e))) (q (q (w 0x50c536893d1856 0x50e4e388cb05ea 0xdc42fdc0ef1779 0x65c3e081430666) (w 0x14547df814390c2 0x30e2028cfb700a2 0x145604e8193020a 0x387c3f94c2b94da)) (q (w 0x161427686b10626 0x3342654fb7938a 0x1ac438584ed0da2 0x37dc181831306ae) (w 0x6a4107801d0532 0x1584042805303ba 0x2fbc538832b064e 0x1a6c167839b020a)))) (q (q (q (w 0x157c7db4561938a 0x36a42b087b51076 0x6740cc811f1856 0x161427b87868ac3) (w 0x157c6e5470b88be 0x664385c70b0eca 0x29c22b0c561033a 0x15840ce8c391236)) (q (w 0x30ae6aa83a88ac3 0x14461cc19d19c9 0x26fc6fb8d069f6f 0x2140458a6d1b52) (w 0x3efe0a3818e937f 0x161423784f711f1 0x6747db8d749f83 0x4fc5644fc380a2))) (q (q (w 0xea27e3cc2b1f8b 0x3f1c7088fc98436 0x26fc0c980ef066a 0x1fba4dfc2e7117e) (w 0x271c199810f132e 0x3edc3bc8fc3137e 0xd52028c051033a 0x8fc53683558116)) (q (w 0x8a41aa4fb78452 0x36dc55f86b486ab 0xad27e3c0851f87 0x2e5c5f78391071a) (w 0x3f2e2f485cc856b 0xd545368fc70569 0x3edc4e282ef0fe6 0x1ac425c8ba2856b))))) (q (q (q (q (w 0xad62a382b5157e 0x3f0c1aac09d14d9 0xbbc3f98bef010a 0x1db40828adb138a) (w 0x304c40c87769747 0x5427685170012 0x271418982ed0d62 0x1fcc6db8c269f6f)) (q (w 0x1e144e2824b1f6e 0x2e8c66a8a6d14fe 0x151c3b6810515b6 0xdcc7d08dcb056a) (w 0xad602881a302ee 0x2b6e0828341064d 0x2e8e438883b1202 0x3eb215ac2b51ee9))) (q (q (w 0x65c7de8f9b05de 0x3dd47d288229eeb 0x14bc28e8547032e 0x14415a81970af2) (w 0x3dd47d888709eeb 0xad40cb85790a5e 0x3c4c6b54f7580a2 0x30cc3af803f0272)) (q (w 0x13b47c1831105da 0x1f3c7b383931ef6 0x3e242bc852f163e 0x3dd45d182b5032e) (w 0x29e40828051059e 0x2c7c7c44ba3820a 0x2c7c5d18838963f 0xad615a81971eea)))) (q (q (q (w 0xdc258fc17706e1 0x2c7c2bc8ba38a5e 0xad602882b51ad7 0x2e627b3c4b91c9d) (w 0x14415a8f670a8e 0x3dee0cb8ce49eeb 0x3dec0d1870d0569 0xad60288d6b1eea)) (q (w 0x145c19a8e631559 0x1ac435789c5025a 0x30ac0ce8f670e16 0x1440cc85790a5e) (w 0x14bc1b882b50ac2 0x14415a81990af2 0x4140cb8d18856b 0x32bc4304561856a))) (q (q (w 0x26622b0c561056a 0xcd41b98a6d03f6 0x1de409681771ede 0x3d9c0a186b10346) (w 0x21842b0882d05e6 0x2ba096c051056a 0xf2057c2b51ed6 0x10f201ec19702ee)) (q (w 0x2bc01e85790a5e 0xad4465812d1192 0xf60288d6b00a2 0xdc43bc89bf1ae9) (w 0x6640ce85790a5e 0xf602882b5007a 0x1abc259840b0a31 0xaf414b40518d62)))))))) (q (q (q (q (q (q (q (w 0x9fa096c23f015f 0xad614e8143813a 0x1e4221ec09f052d 0x1e5228cc9e51876) (w 0x197a2b0c9e5142e 0xa8c0f6470d8986 0x16474b827f0506 0x1c940ac86f900b6)) (q (w 0x155c2ad84590322 0x27408180fd0b0a 0x3dc66a46f999aa 0xb040f78298937f) (w 0x76c0068e7093cb 0x61c31a8080942f 0x9ac00580e504aa 0x20678886c905fe))) (q (q (w 0xbfc4db80d90271 0x11c35889910d1e 0x3aec60d87f31836 0x32be02381389877) (w 0x5aa6b5c4c30a49 0x263a6bac011001a 0x25c6e14e719e06 0x31b4240849f0866)) (q (w 0x16141fe85250a4e 0x1b926e1c1470a9e 0x1a7b5c1090daa 0x27dc32f4f6f950a) (w 0x16146b5818e9eeb 0x63c28f84ca9ad7 0x2041b8451f8b0a 0x31642b781631756)))) (q (q (q (w 0x14bc1b940818346 0x20da7bdc26b0d8e 0x19ac238845d19ce 0x13b435785e90b26) (w 0xbbc7bd8c3b0fe6 0x339e2d281970d06 0x2ec60ea826b1761 0x3dee005825518d5)) (q (w 0x2ec4691869105fe 0x3e0e1f18d909763 0x1b3401e8ce71761 0x3c0098d089763) (w 0x30ec5d08ce78012 0x16945d886370c6a 0xf42608581032e 0x9a47c34bb18d9a))) (q (q (w 0x1b241b9856704ce 0x108c7bd4f8783ae 0x27145d085670a86 0x2a47c38c3b0a2e) (w 0x4c005816501c2 0x360455d82ff000a 0x160404081971762 0x2ec6366803d0982)) (q (w 0x20da4e9c9d306dd 0x382c4e94c3b8dce 0xbc11180b89ef7 0x11c65786b512fe) (w 0x2453887d692ff 0x1a3c076897f1742 0x37fc5d586c7142e 0x265c09f852f02ca))))) (q (q (q (q (w 0x13042c0836f06e2 0x3dec31a8e0b0b4a 0x13042c08081032e 0x2065d886cd007a) (w 0x33f24bfcba30d91 0x2044bf4ba391b6 0xf426085811762 0x1b9c41140818d9a)) (q (w 0x32be7568cd49763 0x13042c08081105a 0x184412a408194da 0x1ecc7cc854300da) (w 0x58c36383710d92 0x20da3d9cc590ade 0x33f609f845d14e2 0xdc41678adb186d))) (q (q (w 0x161256dcf8519fa 0x2ec24ffc6a713fe 0x20b256dca6d15b6 0x20456d8bb18dce) (w 0x18445a6408194da 0x28142a1861180da 0x58c3638f110d92 0x3e6256dcc590ade)) (q (w 0x3dbc3a94b4d9de2 0x14bc0b38bab08ba 0x150a67ec9c7138a 0x18fc691856b140a) (w 0x11743a9825100da 0xbd417387f3150a 0x271467e837306e2 0x29b42608b4d138e)))) (q (q (q (w 0x43c1228c7c969b 0x1242f681391c22 0x27145d083d70d6a 0x3354386858499fb) (w 0x33f4004800f0e96 0x19cc167837301da 0x151c297856b0972 0x1b243628abb12fe)) (q (w 0x360426089c715b6 0x25fe214861c8e1b 0x3467ec1b10661 0x2d343864dff800e) (w 0xaa413d470d94da 0x1c34430809d118a 0x2044e38adb0346 0xf453684c10b02))) (q (q (w 0x944684427b8d9a 0x3e6468a4b4d9822 0x25dc1b887f305ea 0xfc6ef80b89edf) (w 0x250434a83c9036a 0x9ac705827104de 0x1b2436389c703aa 0x1a541e481c89ef7)) (q (w 0xbd417387f31c7e 0x3dec6048333066a 0x4fc29781670d8e 0x2d3234ac977138e) (w 0x34547b78f99150a 0xdcc1b882f505ce 0x1d8234ac9c70d2a 0x1cee3a5873b1f06)))))) (q (q (q (q (q (w 0x68c36686950079 0x1b3401e827b0f66 0x3dea34ac0811ed2 0x73c7b7852f02ce) (w 0x944608474b83aa 0x265c0b382f506e6 0x3dee7408a850fde 0x20541998127062d)) (q (w 0x271c3a58f7b05ce 0x1ecc0d180810d2a 0x3da4366803d04f6 0x2060e78f6e807b) (w 0x49e3c4854d0eed 0x22d43e5809d18d9 0x12f44db427b88ba 0x1a5615488a4862f))) (q (q (w 0x23ea3a5c45f024d 0x22d240ac7cb0726 0x1d227b4c7cb028e 0x285c1bb4f6f8da2) (w 0x285c1b74f7b8fe6 0x3c6c1404f838fe6 0x20b43bc82a71396 0x29b404e8ce510c2)) (q (w 0x3c6e1f984e69397 0x299a6bacd751ef5 0x153c23e4f7b9372 0x9ee2bf827a9f0f) (w 0x1ff446a8dc311ed 0x370e3e58889116a 0x1c927c4c9b90321 0x139a2aec55d0ab2)))) (q (q (q (w 0x22044424f999a86 0xa0a7cdc3b710ee 0x15727d0c1ab0352 0x9ec5364fa588b2) (w 0x3eb61a083a084f7 0x33ac2bf827b1ef5 0xf453689cb032e 0x3a47b2820684f7)) (q (w 0xcd410f85131772 0x17ca4e5c96f0226 0x126c273895f0b7a 0xbd419a821f1396) (w 0x144c089896f0346 0xf43ba857f1c0e 0x33aa4afc27b138e 0x126c273403d807a))) (q (q (w 0x81c5dc89cb8b7a 0x87c18b8139007e 0x25bc17a86b1066a 0x15fc70385130226) (w 0x271c4af8197007a 0x31cc19a495f84f6 0x31ce22a87229773 0x3e927b2ceb70669)) (q (w 0xe3c1d2834d0dc2 0x3e527bdc3a30716 0x288c13d8a6d1422 0x3ede15488b49f63) (w 0x841414fbd9f2a 0xdcc36f8fc38452 0x1c9409f80c502a2 0x140428284550322))))) (q (q (q (q (w 0x1f0c3d885850326 0x274636809d0f76 0x3edc7bd4fbd9f7a 0x22b43f488770f7e) (w 0x114a7bdc57f1f7a 0x148439286df0046 0x64422c80c502a2 0x1eec3e187b10326)) (q (w 0x3dec2a7854b0a92 0x3e242bf809d1f7a 0x29b42bf809d1212 0x65c13d803d12be) (w 0x35aa01eccc91f62 0x14545d8427b82a6 0x2142290ca6d19d6 0x5140c8495f88ba))) (q (q (w 0x1ed47bdc09d1ad7 0x1b9e536895f0dce 0x14845368bb1032e 0xe82290c03d19d6) (w 0x41453c4f099e12 0x64c0778bb89f13 0x3ef615488509f63 0x40c22c8f010321)) (q (w 0x2e5c0c985570ab6 0x2747d84f0186fe 0x14845368a111f8f 0x3f3e67981909f9b) (w 0x3f467e382a9013a 0xf45368fcd032e 0x35ac3e045218a42 0x3f4e0fb8dac9f9b)))) (q (q (q (w 0x253a7eac23306cd 0xdfc5bd836704ee 0x3bcc6264fd782a6 0x40c1a48fd98322) (w 0x9fa7edccd50742 0x3f7e0c88fdd86be 0x1a8a7f0c3a3013a 0x71a7f1c59f0b36)) (q (w 0x1c8c1a4834d06f6 0x65c6b587b89fcb 0x20f4536809d1446 0x1dda290c03d0a42) (w 0x342c2bf845f1eae 0x342e290803d14da 0x32f41bc8f2b118d 0x77c79188c106ca))) (q (q (w 0x1fb445e882d03ce 0x232c11588c310f6 0x44c19a4f238d36 0x22aa791c1dd1e46) (w 0x3fa64238fe79eae 0x15fc01e8a6d1a16 0x27473a4d0b8a42 0xe827f6c57f1fd7)) (q (w 0x257a7f7c34906f2 0x148401e8a6d1fda 0x29b47f48d0b032e 0xf6290857f007a) (w 0x148644c81051055 0xdca44cc14d0e3d 0x342e09f83351f22 0x171a7c8c19101de))))))) (q (q (q (q (q (q (w 0x1ac27f6c3c10776 0x10cc2934b35966a 0x313c0c84ff18a96 0x2dfc4f9838d18aa) (w 0x9141b94ff38a9a 0x3fde03c81849feb 0x3fe6001800502d5 0x4ec09984b7136d)) (q (w 0x1e413380b49ff7 0x2a146ef800706e6 0x5fa7fecbbb007e 0x239a7ffc37304d2) (w 0x7740f382270bd2 0xdcc114827ea003 0x2745f78f8b2007 0x1a54801500582c6))) (q (q (w 0x58c536809d200a 0x28440a146958b02 0x2a409880b49423 0x3ffc7fa82671c9a) (w 0x3ff41b98e1100f2 0x1d4a726c69b193e 0x3e5414e82a9139a 0x393402389c706e6)) (q (w 0x100456d8ce51ffa 0x29b434d8c9f138e 0xa9c6a04adb82c6 0xa9e536809d1f62) (w 0x1a526a0cae31db1 0x3fd40e542a7854e 0x237c4498dfb1ffa 0x1be2726c9c71776)))) (q (q (q (w 0x3ff438e81a70e72 0x5cc1ac81d71fea 0x38427cac9c70632 0x3f1c1548f9511ae) (w 0x393672684f70802 0x202c7fe8ff512e9 0x39344e38bbb11c6 0x29b428e81630f66)) (q (w 0x1ce427b86f89c9b 0x27343af871d034e 0xc641ac8fc7053a 0x273414e8fb0834f) (w 0x2741b981a712ea 0x11c54289c702e6 0x58c28e8a6d1c9a 0x27341b941a78f66))) (q (q (w 0x340238fb1053a 0x271c7fe88751fea 0x69c44f8bbb013a 0x58c34a8adb054e) (w 0x69e2c08a6d007a 0xa9e00380111d09 0x30ea34acef114d9 0x1be667c8a6d08ba)) (q (w 0x3fea38ec3130fe5 0x43c56683350056 0x8a45088a6c8e73 0x29b404e8bdb06e6) (w 0xf1c2be854290eb 0x227e1df83c9077a 0x2734508c223184d 0x2714122800d008e))))) (q (q (q (q (w 0x271c44f81b506e6 0x2f6c20082e705ea 0x1c3404e85810e72 0x1604536803d10ea) (w 0x3e8a386c6f9034e 0xe4c27a84ef18e6 0x1f3c4808be10abe 0x19444888dd100a)) (q (w 0x1c3453686cd0e16 0xdca032c1a70df2 0xbd439c89c7169a 0x29b420082e70102) (w 0xf4386869500ca 0x19667c86f9034e 0x206001800502e1 0x2e8402486930d61))) (q (q (w 0x54c41041a79b2e 0x2c8c5d08d7c8803 0x75c07280d10ae6 0x15cc363469380f2) (w 0x472385c691034e 0x1242f6813b000e 0x1ad4358868f07ae 0x2224780411d9742)) (q (w 0x23ec42888d50ffa 0x1c36536809d08ba 0x80c3eb8c990e75 0x4c1de8bdd18fe) (w 0x241df83bb001e 0x1ce653686cd0782 0x1c36032870d19d5 0x1c2c08e807b0309)))) (q (q (q (w 0x16042b78ff712fa 0x1ec5d0813c823b 0x3940088181008e 0x3fdc4be870b023a) (w 0x145434a85810ade 0x29b401e87390e1a 0x252208ec06519d6 0x1fcc54a451581ba)) (q (w 0x17b64e28f4d0bda 0xf5c07484b90305 0x2e8435a86b10bda 0x6020d3c9c5034e) (w 0x4ca074c56901d2 0xcb409d470d81ce 0xf5c7a6840f152a 0x2e8435a86b10d1e))) (q (q (w 0x15cc65a4739938a 0x1ac42f68bde8e77 0x27145d08c1b0d6a 0x264410f8dac8bdb) (w 0x39c6da48758d6a 0x3400381b0913f 0x27144c888751b5a 0x27363f98dfe92fb)) (q (w 0xcd4180821f1ced 0x1dc0c0812b0666 0x25f44e68a850392 0x4ca03bc573138a) (w 0x42c0088335043a 0x36b203bc07701ca 0x73c39d87391e8a 0x4ea095c9c503aa)))))) (q (q (q (q (q (w 0x2e841eb80491dea 0x1ce6536809d138a 0x1ce44bec56d0309 0x29b404e8bdb01d2) (w 0x3c044ba40e980f2 0xec43f0887f0fb6 0x274004800f0026 0x3a467243b194da)) (q (w 0xac38640e98762 0x43c5428335000e 0x1ce60da8cfc8e1b 0x25f256dc16102ba) (w 0x2b6c67281a700f6 0x27141d880e90e1a 0x1de4e2807681d3 0x2b6c03b870b113d))) (q (q (w 0x271409585ed0e1a 0x2f6c2a140778ade 0x15bc03b83bf077a 0x47404e858101d2) (w 0x1946758a6d007a 0x1943738cea81d3 0x29b40748fd101d2 0x9dc1b340e980ca)) (q (w 0x4ae7de8fc6823b 0x23e20d3cfe114d9 0x69c53682778552 0x15921d8ca6d0256) (w 0x161435384550952 0x2254470845909ee 0xdf41bf839d13fe 0x114a2f6c4f70a3a)))) (q (q (q (w 0x6ac7ed83b3076a 0xccc7f182cf06c6 0x27427b8cd501de 0x4ac1d881a70bda) (w 0x33ac07486f90b02 0x24d2032ca6d00ca 0x4ae53680e9813a 0x69e032857f1169)) (q (w 0xaa446a88891f2d 0x8a414181a90042 0x4fc0a8814d06e6 0x64c5cb838d0322) (w 0x347a1d8c09d0a9a 0x26cc50b89650d26 0x239c7b48c1b153a 0x3aec366880d11f6))) (q (q (w 0x79c4128f6a876b 0x7740d48021076a 0xdcc1b882290506 0x144c2bf84c1023e) (w 0x5440a6813f01de 0xaa404e81930322 0xaa40d383b114da 0x29b401e80650256)) (q (w 0x12f44e58206834f 0x4dc10f802b05ea 0x271c4b786b10276 0x69c08983350666) (w 0x1942bf803d0a26 0x29b413b80e8834f 0x3edc4f941a7834e 0x69c536857f1056))))) (q (q (q (q (w 0xedc7f9427780ca 0xc3c5248397148e 0x1aa435285010b3e 0x222478143b1813a) (w 0x79c1d885e10e82 0xdcc11482831f42 0x64422c813f02a2 0x335407d810118da)) (q (w 0x352a1d8c09d06b2 0xe741d843b587de 0x4ac154829f0546 0x3e2c0d38a6d04ee) (w 0x422095ca6d0256 0x15345bf41098dca 0x313c7e183728763 0x31540c88193027e))) (q (q (w 0x20bc1d0809d0692 0x3eb43ea88250746 0x29b40d382770256 0x27468581908257) (w 0x1940958a6d0226 0x3f7c0808fd88257 0x29b41bc809d19aa 0x21dc3f488ad108a)) (q (w 0x21145368f170afe 0x15fc43b87e9115a 0x139a0d3c57f1056 0x366c10f802b1972) (w 0x381c35883350276 0x144c0d3811312de 0x257a0d3c57f1172 0x4ac0d382779eae)))) (q (q (q (w 0x69e536803d00ca 0x3d422f6c2eb1c0d 0x3f7c626819106be 0x1fa44568379013a) (w 0x10821afc57f10ee 0x8cc01184530866 0x1ca47a88ef3029e 0xe8c1a48c4d0322)) (q (w 0x8e04e83a119aa 0x8a349c4591db1 0x22b43f4887706be 0x69c13b857f108a) (w 0x8e53680650256 0x20b404e8f910325 0x16040118a6d195e 0x4ae1ff8bf480cb))) (q (q (w 0x6ca0d3c2a913e5 0x9de1b78997159a 0x312c35d8f270c5d 0x1d2436c830b060a) (w 0x40c1d081911de6 0xdfc78c829f0546 0x22f44658fc719aa 0xd7e04e887b0fda)) (q (w 0x6447798fef0db1 0x335414f82a30206 0x1fb445e88c91f8e 0x2312317c09d10f6) (w 0x1dc3e0837d19c6 0x2ec443e835f0c5e 0x226c03288470b02 0xf601e8a6d0046)))))))))) (q (q (q (q (q (q (w 0x29b476180e9108d 0x393c35840658046 0x18dc215861c80ef 0x15fc366873b048e) (w 0x1947eb88ca81d3 0x29b401e857f1156 0x254c461435f8046 0x8c4794462f997a)) (q (w 0x3ec080837b06f2 0x6541cf827f0502 0x21ec3f688bd131a 0x3c8c14046e5905a) (w 0x231c16d83690466 0x337446086e50c5e 0x15fc4558153013a 0x29b47e3882d0d6e))) (q (q (w 0xd7c011803d00ca 0x8e53680231d86 0x318a01ec6cd1ddd 0x111c05b40658d9a) (w 0x149c581852486bf 0x1b960f38dd08c5f 0x1ad2373c3e30b65 0x15436e46f9941e)) (q (w 0x1c367b187ce8e17 0x1f2a394c3411f09 0x443ae482588ba 0x1b2244fc00d000e) (w 0x443a949358ade 0x19824b2c00d000e 0x24a24bec2db08f6 0x272e3fe88d51112)))) (q (q (q (w 0x283e3358f330cd9 0xdba0abc1570db9 0x5540ab4b0396d6 0x55e3668d2882ab) (w 0x33225a6c7031f69 0x2a2466040238046 0x2e5e23a871e96d7 0x2a9a5d8c52d0d91)) (q (w 0x3bc53c4aa78466 0x54420f852897bb 0x2f7e1338a16883f 0x17444b74be18446) (w 0x318e5ed83729877 0x372261ccc390755 0x30e40114c7383ce 0x326604e8cdc9873))) (q (q (w 0x30e41d5819d1ab9 0x389447940238046 0x215261cc8e511de 0x32be42688511c4a) (w 0x4da65cc1d51a45 0x372a65ec4dd09a2 0x11746794cfd833a 0x214411988ee9a17)) (q (w 0x34a64a788569a3f 0x1f9a6a5c7f31ce5 0x139a6becd750afe 0x444e64d9789da) (w 0x2d7c70349cd83b6 0x3ec45364b5f8226 0x7440ea82ca9b37 0x29b404e8d9a8597))))) (q (q (q (q (w 0x37fe0898cf89b37 0x1b340328dd5142d 0x2b243bc4dd59c1e 0x393e6028ce49c9b) (w 0xcc4566810b0361 0x1a2c6914e738666 0x265c0b54e8583aa 0x3bc5304eef86e2)) (q (w 0x1b345e08a9c9e03 0x13e407b851e9783 0x3400387ea8a3f 0x39dc6d64f178022) (w 0x2592791c1f70bd2 0xf8c473496591ae 0x3d4622e89149e53 0x33927b1c45d12c9))) (q (q (w 0x66c6074f6b8336 0x3e2e7ab88b4981f 0x54c42a4f9190a2 0x22bc78b4f959172) (w 0x3c5e2848854915f 0x117c3c385090ec5 0xa747e34f978b0a 0x3ed666f8fa38752)) (q (w 0x2cfa153c77d054d 0x240259fcc3f04d6 0x16127dbc7af0a12 0x3c5c3c94fbd9392) (w 0x367c2bf8d369e2f 0x23ec2af87ca9f87 0x3f4616289648abf 0x3f5e6d384f919f1)))) (q (q (q (w 0x3aa7a8cf510b09 0x3f660bf81850976 0x49a7edcc9f0fe5 0x35c2bd493f927e) (w 0x12a45a04fdf8236 0x174c49184690872 0x38dc54a4b418b0a 0x3fbe06b85449fc3)) (q (w 0xcd427580391905 0x3fee1cd8fb49fe7 0x61a7fecc571571 0xea27ffc3a904da) (w 0x15344405003858a 0x1d2e3a58f96a00b 0x22ea694cd291175 0x34d27cbc85702a6))) (q (q (w 0x2ea803cf1714c2 0xbd4199500980e2 0x45408b81b6a017 0x240456a87cea01b) (w 0x291447b500f90aa 0x11644c7501191f6 0x7447e950138da2 0x38161738e049fa7)) (q (w 0x23e280ac5a30b8d 0x35444915011a022 0x35463c389270f06 0x405e0bb85311ff1) (w 0x340ed80071c25 0x16fc5a1851a9c27 0x406627284eb080a 0x146a610cc211a45)))))) (q (q (q (q (w 0x406e27284eb080a 0x2a5280ec6831add 0xea280fc3311f92 0x34e442250219842) (w 0x2a6471d81b29a73 0x192430a8a41077e 0x250417a837100d2 0xeb480b81b2a047)) (q (w 0x39641d450178d92 0x3f861638fe0a04b 0xccc19a821b1c21 0x405a813c9770752) (w 0xdc4133826b01be 0xbd476489411482 0xdc26c8a2e9d93 0x1df6237877c89b3))) (q (q (w 0x28be79382cf16c1 0x36b2521c10b1485 0x326a5b0c9c51ae2 0x139419a803901c2) (w 0x326e0898e0709d2 0x376e54a8ddb1b59 0x1e0c80bc6251af5 0x32ea814c7890f02)) (q (w 0x40ae47b88ef1c32 0x1efa6a7c6251a9d 0x2c72816ca61122e 0x17046814b1d81de) (w 0xbd45c786cf1c0a 0x88c2e445c19536 0x1f1444f502f83ee 0x3544237855e8f8b)))) (q (w 0x13dc3ba489f8b0a 0x227e34d889f0eeb 0x1ce21d3c199074d 0x13e4452503184a2) (w 0x10338f52 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,14966702233),(19,60452784991338113027678348),(30,8523413698179507732623),(40,1121530462466654360),(50,8670987650769452613770),(55,61057026490673648194666635),(59,76171514087164425658622131),(64,119859250946183),(71,26391433494545),(82,11678122127),(83,8781713157805590659276),(87,8781438404139701903502),(104,990879889489027212),(109,116009685147786),(116,626468692498521012173263839370),(132,118477903405421912725274630),(142,2213875028164350263311),(147,9298140877039728304144),(149,297140974715045566830390820916),(150,8781492448434943303822),(161,3221610538),(170,122407096840672632358789126),(171,9335110971469245931693),(172,1825580289944514897476308764278790),(180,102265051635847),(182,119859250954395),(183,107214867234971),(211,544997681681326127),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,107214464712872),(245,10847144907794660253702),(246,10847144912192706764806),(257,71939609680754869359984774),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981128999046),(264,891353100192596835057327996998),(284,163425616307353245215308726278),(285,10994736874783114616842),(286,10994736881380184383498),(297,837765199746654346),(298,1053937981860438154),(299,1053944578930204810),(315,873801144329453714),(316,130845172359183),(317,436899747497435195),(325,100067437764751),(339,810742502202146832),(346,11878653994),(356,58034859583146957879754892),(357,99517682008208),(368,14757656497436332810258),(369,11289920813158069854226),(370,2312358120432819174024336059219974),(381,837769598330101906),(382,1089973376620331187),(383,1089971177462849682),(384,1089973376486105234),(395,134702188167317),(426,1425423),(431,8154384206473894936712),(449,562982392705753130),(459,2515266397298923014271456770277404),(467,106114684526745),(472,4612231007314721120316),(474,8671014676765061988487),(476,29922832695026112912244742),(481,282280555275775397087943393298),(500,14462706768234112671750),(504,117661167575174),(505,126457260597382),(512,837769592356388891),(527,58829979664395),(528,12175328519691929477130),(533,119860459298954),(534,128656552321162),(535,128657491845258),(538,58830449516621),(542,8781442908838840901771),(566,122407908650548009623896081),(569,2028466291749516060052333485178886),(574,58830046847005),(577,12470404365078758055954),(578,12470512451469814947858),(579,12470512453668838203410),(587,981902380739747986),(588,1089988771796639890),(589,1089990970819895442),(607,9335146994218279608473),(617,119861331779735),(620,14564253847),(650,100615717068947),(652,1116992773347090489),(655,53332421566489),(656,981902378725490711),(686,123314123386407213708361757),(687,1134992875521319005),(688,1116998270905163831),(690,2515266406971510306941989988876316),(691,9335079443522806939842),(700,138553297944732),(701,133603213631642),(709,194620672491619),(710,194621209362531),(711,194621209395299),(713,15705358563),(714,16242229475),(715,16242262243),(736,623996742166805838953096601774),(752,13282160193960348811304),(753,2434149150677748454006948261855266),(754,108807751488354105707266086),(758,1094492919233421465),(759,136355080093896),(760,136355080093864),(761,128108541313192),(762,136355079848104),(765,1269911),(773,76473708752175372957081754),(776,15906463915),(791,284756435575738605669514952710),(792,13429788191944845393964),(793,13429788193594314162220),(798,138554371817644),(799,130307833036972),(800,138554371571884),(808,544997683224911928),(812,4612203982967640916019),(830,13724918087124272185396),(831,112434676561689027270869044),(832,112434676557185976996626482),(841,15053106169082507141186),(842,1425563),(843,76171366630310925731004551),(844,1135043461982617780),(857,136904768684149),(872,14351864145614343323654),(873,563016481592983602),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442300355490579888528234397714),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,517964540790104090),(882,468430991934283823),(883,56631426211878),(884,2271877479334687806636249575604240),(885,14647165183078376472610),(886,14794739135668052885538),(887,3187043),(888,3186983),(889,1004405532986228875),(890,3186987),(892,1121515061384069190),(893,3219821),(897,139104932790485),(898,282280554095039643588122443794),(901,122406174399872410482499590),(902,9150404801458388541468),(903,35737886334993),(905,3350841),(907,2515266397298923009767857142906908),(909,3350845),(910,1103507265045233832),(911,2028448957264014187361744988487686),(912,14647165200672710262850),(913,14942313105852063088706),(914,15052993570294320398402),(915,901257829432717505183217172523),(916,1116946038264373303),(919,3187027),(922,7564079388915934544008),(924,873798942822842502),(925,139101979648157),(926,282281160218219465731658104847),(933,9298276025714171052129),(935,2535588436399407120580972233949250),(937,80273610948720),(942,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(946,85771571437596),(948,16040878255),(949,11678122030),(953,282270278373146871828672757766),(954,963849493215453273),(958,125903745982561),(967,684627416971264024),(972,12953321521),(973,117659959230487),(977,810742502202212376),(985,9335169514413695025309),(990,409875400350056518),(994,810742502202245148),(1001,783706608773414958),(1003,819735405792378934),(1005,837749804301860922),(1007,864771402066083904),(1009,36574286196933771584348221),(1010,37783396497502685851615297),(1011,963869287847886934),(1013,981864992377716826),(1015,80273610948704),(1017,1026919683100868776),(1019,30790016974873),(1021,66524144877593),(1023,58829979664410),(1025,58829979664443),(1027,35738087784477),(1029,1135006073687965820),(1030,864786795630829615),(1031,67103315912804819283296390),(1034,1134992875521056829),(1036,8412710713539151020189),(1038,1117010367009726510),(1039,9298028306845622304814),(1042,10469777436),(1044,8486186851289478258711),(1048,819754099772031030),(1061,837768498281513018),(1069,1116999922856960055),(1074,864790096045736000),(1082,76473745542053789032677545),(1088,58830046847058),(1089,9003105606939157643476),(1091,170160459558587824708729868625326983553058),(1095,2454431560583041301546289728946210),(1100,16617195854582279560451134473835200518),(1103,623994928298384473612450996321),(1111,981883686357368922),(1129,1053941280395296874),(1153,1094495120471548102),(1154,783705507583754289),(1155,16643981425),(1156,2031736),(1157,6980165699),(1158,6980165667),(1159,1117019159009239136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,136349643309145),(1163,6107389974),(1164,1117012566838542358),(1165,12550815771),(1166,102261024579611),(1167,1094503917638443206),(1168,8412692696941886718105),(1169,544999334170386520),(1170,1035947773545725979),(1171,126453501706337),(1172,2028448957264014187371642338213922),(1173,1094503914618134703),(1174,74962182506742967994745030),(1175,584376615431939790232647909516),(1176,1058448728514674830),(1177,463901001410535466),(1178,139104060399773),(1179,136349106503793),(1180,16644178040),(1181,100617059221639),(1182,100617059246215),(1183,9298140877039728304218),(1184,133603213631658),(1185,62126769504303),(1186,981870488190722141),(1187,702623118883528763),(1188,100617260572819),(1189,6752310054181652938822),(1190,68916963040788673358667911),(1191,6107389966),(1192,761200153763561526),(1193,481917598943272974),(1194,8965991420966902775942),(1195,544971292731129894),(1196,562985691509096496),(1197,563016481123033141),(1198,544997684566941737),(1199,12483043386),(1200,12550815758),(1201,3691192334),(1202,98967590600816),(1203,68723839295544),(1204,725165861937872960),(1205,2028478672963555933725056765018140),(1206,8781695141208057634991),(1207,136904768675993),(1208,1139547611231568050),(1209,2176963522319282823190),(1210,1134987379708313724),(1211,2072805),(1212,122060556427459),(1213,98410317701146),(1214,4243192539750297198647),(1215,8781713157805120503947),(1216,8781442908839042203787),(1217,1040432131183337622),(1218,626466576841461225469628711106),(1219,1117010367546597430),(1220,136905573982361),(1221,1121529912374952103),(1222,1116998272918749241),(1223,14315123807345938333762),(1224,139104933011672),(1225,106115422896301),(1226,102816283844747),(1227,12550815883),(1228,6899852479376994861102),(1229,1053905541636317280),(1230,8781708627814328426662),(1231,122060220686486),(1232,1062978718233223343),(1233,1139547611231699122),(1234,1094504467595583658),(1235,1139547611231748312),(1236,1044962120432017583),(1237,1040432130981970062),(1238,1134992872366907451),(1239,68723839205405),(1240,8486340029205837258813),(1241,130857387450534),(1242,544997684231585830),(1243,116560246309013),(1244,119857237196827),(1245,16309330130),(1246,8781492448984833335435),(1247,5838856217),(1248,1035930179346415643),(1249,102816619602090),(1250,2040037),(1251,102816619372691),(1252,138553096110173),(1253,33853022344527157685223464),(1254,1026921332435419304),(1255,8486484158686758821927),(1256,8191340775256492564627),(1257,1053945129088696492),(1258,2028404384168011861222355525255174),(1259,2170465435547780508135207559380998),(1260,544998782736703544),(1261,544999333096259609),(1262,481917598876090382),(1263,9150639008432972570679),(1264,100616455241779),(1265,71939720181062681064751242),(1266,8781474434036165386382),(1267,563016481593065532),(1268,544999333096251417),(1269,463924642386993199),(1270,1071985919098314891),(1271,786449),(1272,1071985919098216587),(1273,66524816007216),(1274,544997684231733304),(1275,16980344949),(1276,1117027414004408500),(1277,139102986346675),(1278,79171280035855),(1279,1139477232688496696),(1280,8966117539901095764115),(1281,517946946456313882),(1282,1103514963975757970),(1283,8781438401940410212494),(1284,463901551636135983),(1285,122060489121946),(1286,136905573965977),(1287,9003105606937009897652),(1288,9298280542509817274537),(1289,4612194984015730008111),(1290,563012083009683516),(1291,1026919682631098536),(1292,1094495120404332698),(1293,7084252354570109820987),(1294,999917328870465671),(1295,8412710712439907877058),(1296,105562780868672),(1297,12886081600),(1298,8634112159971199967296),(1299,16616688732438838669006218255830958086),(1300,601675432936124829964601581606),(1301,1094477526070509718),(1302,1094477526070542490),(1303,73446855714054737406418991),(1304,8966117539351138853014),(1305,9335110969269954388122),(1306,133605831188693),(1307,8966135555399117086874),(1308,999917328870744214),(1309,8154384215269987958920),(1310,999919527894032538),(1311,5838684185),(1312,1094498968359362743),(1313,100617461899411),(1314,563016481593032760),(1315,563003285842837578),(1316,247615514018863101733507317766),(1317,1099011915513651410),(1318,8634076146574324023500),(1319,68723839270941),(1320,981878737481195666),(1321,34760565358550211042435099),(1322,563012083009732682),(1323,109412682498185),(1324,12953297049),(1325,50583642390587),(1326,58830449500202),(1327,134702725243050),(1328,3959660566),(1329,68916704768357243251392650),(1330,563003285842771994),(1331,385050),(1332,9335124487216131956941),(1333,1099011914909311159),(1334,1425454),(1335,180241),(1336,5838921754),(1337,8966176068551893532811),(1338,15052993577441682882626),(1339,66526963793945),(1340,1425430),(1341,14831853656),(1342,1035925232752582790),(1343,1171478),(1344,56630755123222),(1345,68725987016733),(1346,100616656593031),(1347,48384350666807),(1348,73450914385104509913620614),(1349,544965794837241878),(1350,544983387359035417),(1351,999917878962176135),(1352,69521425955105635693035714),(1353,623996742240588306150480822446),(1354,1035928531555958952),(1355,544997684231815238),(1356,14161469587),(1357,15772475614),(1358,136904701575337),(1359,1121529913046130869),(1360,47832514355250),(1361,71939646596776410226426050),(1362,626472924476817990714052501698),(1363,481935191867539503),(1364,972895731106103367),(1365,5903647234054167822471),(1366,128108541313191),(1367,134698563764284),(1368,1121529911972389045),(1369,614085362801592058547415859383),(1370,8670969634721743126733),(1371,73753440677124285508771914),(1372,9298276039463033012434),(1373,139104933011692),(1374,68725987041368),(1375,14563418204),(1376,73450951463264434129682626),(1377,972895731106496535),(1378,972895731105456151),(1379,414381199000559645),(1380,213009),(1381,35737819283481),(1382,12282380423),(1383,14161502355),(1384,842270993027915858),(1385,9298276025712023183453),(1386,68723436568605),(1387,35738087735325),(1388,56630755123282),(1389,8080547703228344787078),(1390,133605831123122),(1391,8523418201229513908434),(1392,15089828501748159987722),(1393,123617277192009961460531234),(1394,563009333156601885),(1395,2028456387322249135360833805762570),(1396,68726658129949),(1397,133055739748507),(1398,12507189738243388162054),(1399,73448811145479500027363354),(1400,544999332492271641),(1401,1171482),(1402,145657470096019569166547312004427082432546),(1403,12282150963),(1404,7932924206094562181166),(1405,100617260769449),(1406,999920078252826651),(1407,8191345281047491960857),(1408,8523395679382683443335),(1409,9335147005764091469994),(1410,3691200537),(1411,9298230999068712870090),(1412,9298253517067185127626),(1413,999917878962077719),(1414,71938244396500788295458962),(1415,134697892724818),(1416,2271889873848535090615370251567138),(1417,2535581007851665260734022372622370),(1418,76473745596115677668245698),(1419,10402586679),(1420,999917878961684563),(1421,1121515062860415036),(1422,10133823505),(1423,995398333932773533),(1424,999917328870269063),(1425,9335079443521531822237),(1426,2515296122368525333366585419956258),(1427,50033282596923),(1428,5030626910988192922128342459244744),(1429,563013732679901276),(1430,999917878962077779),(1431,110016861793428818826592332),(1432,2271899778577775211286597128749090),(1433,15089733908562725429258),(1434,1121515067021893786),(1435,9187550532427432255689),(1436,623996742166823858302160109778),(1437,48384350699527),(1438,1121529913046163637),(1439,8966189605742276329645),(1440,2515318406800869481699318296150082),(1441,1139544311555875029),(1442,1139531660124684344),(1443,1139544311555612853),(1444,127005875314838),(1445,102158438020457321854566470),(1446,76473745596113478644940969),(1447,106114684526737),(1448,614426),(1449,999917878961684551),(1450,8117382631936224338060),(1451,15973703895),(1452,4612231017211802509404),(1453,8966104026352293486731),(1454,15089733908562725429254),(1455,65289927314005407328051336),(1456,76171514204267911507796148),(1457,1071983720075436198),(1458,9335146996966924705946),(1459,48384350273551),(1460,120409074057373),(1461,4929214864178786508055403566620806),(1462,8523395679932774531207),(1463,68916704772860842610278535),(1464,98410049232918),(1465,102815746990219),(1466,129205166907531),(1467,63475173277808086433841299),(1468,73148203431966121018425546),(1469,68723839295536),(1470,9003105606930432450630),(1471,4612231007314788229180),(1472,1135037963753251003),(1473,129205167038618),(1474,999917878961135639),(1475,134704335314994),(1476,116010490167411),(1477,999920078253408331),(1478,70730351792736861997449354),(1479,133603213631654),(1480,2150183021712667094620374800023562),(1481,8191327264457543041159),(1482,9187519002281500024982),(1483,156546505898354161178027518096747805097990),(1484,136905573015644),(1485,63227757641747),(1486,9187505488733838868674),(1487,71939646596776410427867330),(1488,9187505488733100589209),(1489,1089970077414260850),(1490,139103993299117),(1491,8966117539901095518355),(1492,139104932921525),(1493,139104932823221),(1494,505132735110880798464608911496),(1495,139103993299149),(1496,1139540463063883979),(1497,1089973926376145066),(1498,1090000867967975594),(1499,2028392006581302911773276692037642),(1500,824241198402494478),(1501,102816619602074),(1502,1269782),(1503,119311374540951),(1504,75264192600716641060970665),(1505,136905506881717),(1506,1094498968963268755),(1507,626472924476854024459007885506),(1508,16980541549),(1509,68727597441077),(1510,1121529911972421813),(1511,53199119357155448965939336),(1512,1062978718233084003),(1513,8966153550553756844200),(1514,128658297307310),(1515,1139547611231731889),(1516,16712007797),(1517,1269774),(1518,1425559),(1519,1026919682966642856),(1520,1049464069583937707),(1521,564567761377705758646892470426),(1522,9335169523761758757043),(1523,999917328065019987),(1524,995415378108162204),(1525,123616834470152191827386402),(1526,544992186337779753),(1527,5838921742),(1528,2312442300960211771139970346336296),(1529,12953297041),(1530,297140974714950986839901093940),(1531,20771621605574722358532351492748804162),(1532,8966117537701804040339),(1533,1121529913046376658),(1534,1121529913046393045),(1535,50033618018359),(1536,1094477525197996179),(1537,1099011913835520147),(1538,106114214731921),(1539,481939041164943371),(1540,1237018),(1541,1089990971155439762),(1542,74962182506742967994884294),(1543,106114483200145),(1544,9335169527061232910508),(1545,517963990832963606),(1546,517963990832963654),(1547,8965991420965225054342),(1548,6751778579394152751146),(1549,139104932790453),(1550,139104530170037),(1551,139104530301109),(1552,139104597393585),(1553,1581105),(1554,8966189605742276354218),(1555,1135044011537268916),(1556,136355079987377),(1557,106115422855322),(1558,74962366992199753001402566),(1559,74960485185552973719994464),(1560,2150183023526277184971203076702218),(1561,102816082509963),(1562,1490998),(1563,12214607926),(1564,9150639029324364988472),(1565,136903627317353),(1566,1058448728716075162),(1567,8966189605742276329642),(1568,563009333223710749),(1569,9150404769024406110233),(1570,2535600816102142132265419658395682),(1571,66524816048153),(1572,15089733922307694616582),(1573,68725651284021),(1574,117269494144196338226946082),(1575,14942272563556993163270),(1576,7383104138712821802452667733532716),(1577,35738087759897),(1578,122105197422654854925770786),(1579,133605831155925),(1580,120409073991837),(1581,8781442908838572466311),(1582,129205167055002),(1583,1094503917571219669),(1584,8781695141208057569449),(1585,12550750222),(1586,133603213394067),(1587,139102986313901),(1588,1040428282691272873),(1589,12550750355),(1590,6107144206),(1591,8006855301971831169081),(1592,626466576841461225469494444186),(1593,4243233079294842822703),(1594,1103514961828012178),(1595,67103352950434546278785162),(1596,9297667978737956421706),(1597,69823878784448976383066262),(1598,873796744135131270),(1599,8966135548799832473746),(1600,563013732276863021),(1601,8486502191235264069766),(1602,69521425968616430548181126),(1603,9664602208),(1604,1094498968963571890),(1605,1094498968963571893),(1606,16616688737389691836617105506075492358),(1607,73450582456316567458594962),(1608,127005875363990),(1609,71938244391981243870298246),(1610,138554371711148),(1611,69823878766432928203858114),(1612,56628540211247),(1613,4908912643605128467949636879237273),(1614,1139544860774793372),(1615,1876088),(1616,517946396499173414),(1617,508942495712141337),(1618,1049460773398061206),(1619,1071983720074961031),(1620,563016481593163832),(1621,9187577560622870315190),(1622,8781690634855624401031),(1623,9150620990736599302200),(1624,1089992620221554834),(1625,1035927976296177703),(1626,139102986543277),(1627,100615380688935),(1628,139104597393589),(1629,522480785875066930),(1630,8228216246803560079508),(1631,1139544861110395091),(1632,1071985919098724522),(1633,102264245985338),(1634,12885827648),(1635,463901001343385614),(1636,1572928),(1637,9664594017),(1638,1179760),(1639,105562780327978),(1640,100065759461390),(1641,1179761),(1642,385046),(1643,3691372569),(1644,100065759461423),(1645,100065759600687),(1646,463901001410535438),(1647,12885696576),(1648,229),(1649,62126769537071),(1650,1179745),(1651,1597537),(1652,116561924391106),(1653,1753174),(1654,783682963769843762),(1655,15435874401),(1656,56630687907854),(1657,102265051283483),(1658,12483526683),(1659,1035889492785446926),(1660,14362091606),(1661,562985691509047338),(1662,9298028296398651228257),(1663,8412584591307564245127),(1664,564559297937638673671957897362),(1665,9298276039463032750258),(1666,55012618834602977764950150),(1667,71939498793112749145948328),(1668,80273610948705),(1669,102265051160603),(1670,8781523980229606236330),(1671,8781523980229606236333),(1672,117657945710681),(1673,1139547061408850093),(1674,1139547061408858292),(1675,824256600088977543),(1676,9664462870),(1677,8781690634858845749382),(1678,8966189605742276296870),(1679,1053944574902657067),(1680,995415378779332754),(1681,139104597393580),(1682,139104597393579),(1683,71937949244090909535092874),(1684,1135026965348057102),(1685,1139539913509036205),(1686,102816082665626),(1687,9003105602539030462620),(1688,9003105614084372316335),(1689,14630527066),(1690,9150287705671201398812),(1691,9150566928848098377817),(1692,981886983817895994),(1693,8818512056613516525702),(1694,282281160255261575416230772770),(1695,73450730043779953600913542),(1696,20771215915288153484462613428554760226),(1697,13355270158),(1698,8634076146023963771018),(1699,968374537145409671),(1700,8670987648018593210506),(1701,76171477315282263801692328),(1702,119856431898714),(1703,73148645725928042867335277),(1704,623996742129907804319056068624),(1705,8486321992267675230262),(1706,102816216883354),(1707,8966104026349072146571),(1708,7195099482442733838508),(1709,8781708649256550097071),(1710,1179744),(1711,1179664),(1712,144),(1713,67103352950441142543122578),(1714,8781442908838773792903),(1715,6494042137350181625991),(1716,8781690617264579412143),(1717,3959660558),(1718,71939314388726255191449766),(1719,136905574105255),(1720,76171514204267914326343847),(1721,8670969634721742692491),(1722,68916815340722098231640220),(1723,1067475718978773158),(1724,589330187723269991831885406374),(1725,544997684567400496),(1726,564568062428469947000065065046),(1727,914332989407846546),(1728,139104932954293),(1729,58830046847002),(1730,8191345281055680061597),(1731,486447590205251631),(1732,1094503917571219657),(1733,9187550532427431927977),(1734,136904701575369),(1735,981896331680506002),(1736,517972787932479526),(1737,1121518367436062921),(1738,136349643120727),(1739,968389381894357081),(1740,1089987120784113843),(1741,12282347568),(1742,133605830836307),(1743,136353804386393),(1744,134702456807590),(1745,122057670385831),(1746,70428415494743934782554306),(1747,10201341976),(1748,12953444525),(1749,1071953480082833547),(1750,1089973376687440038),(1751,999899734537019567),(1752,15772401839),(1753,7969961806681882173575),(1754,76472675432724834878128272),(1755,1071984816164249742),(1756,139103993290957),(1757,127557711364185),(1758,7158178969947227742342),(1759,15503966383),(1760,7969808679346547925128),(1761,8929206002163613704239),(1762,35738087718941),(1763,999919524135018579),(1764,517972787999858726),(1765,138548129792097),(1766,71939831077705953421156518),(1767,4929100957977402469016370397888576),(1768,57181517570086),(1769,8781708650907428405452),(1770,71032620132100024831377546),(1771,130857656164570),(1772,8486502191231237406803),(1773,73148498426729119549341864),(1774,69521425955105635021537414),(1775,12282093703),(1776,1121530459916198055),(1777,1121530459916198038),(1778,71938244396500787288752267),(1779,9150657044280012767398),(1780,71937580309209434941431950),(1781,9298276032309361516649),(1782,1121523862846480534),(1783,9298230999068712468650),(1784,9150675058121249792105),(1785,9150639029324163661929),(1786,39549157744366023161490262293113553030),(1787,71939498851661743459262606),(1788,69521647212432485109850214),(1789,1116991675178483832),(1790,1049431082355728518),(1791,824242854582558806),(1792,6567734527056520831059),(1793,102816283811987),(1794,1053945129424298158),(1795,118209782366361),(1796,522480785270988887),(1797,130304678707373),(1798,8966153550553756868782),(1799,124806650757288),(1800,8412557571359201657000),(1801,1026919682631073959),(1802,1135041812513841332),(1803,138548129792113),(1804,1135040155125457008),(1805,9150566931049000927325),(1806,106114617532583),(1807,12953444521),(1808,981896331747737756),(1809,4464630041924447559750),(1810,544999334170386488),(1811,1058452577610760367),(1812,1094498966211616915),(1813,1099011914909573335),(1814,8966117539351138852999),(1815,15089733908563463725062),(1816,123615100178949695544115210),(1817,8191345281055143190685),(1818,12953264273),(1819,68915893003520062491336849),(1820,842270998262898835),(1821,133603213631623),(1822,8412557571358731862166),(1823,8412557571358731853959),(1824,18777373889419200718953653516160606242),(1825,68916963067816319242567830),(1826,15053052125886106107970),(1827,70730720759141332610760839),(1828,8154375214119725007003),(1829,139104932831445),(1830,9664462874),(1831,106114214731873),(1832,8781474434036232470663),(1833,102816619511955),(1834,1058470170803429546),(1835,8670987630975357599883),(1836,9335169527061232910513),(1837,9298230999068712509610),(1838,999919527893614667),(1839,118209782366355),(1840,127005875388591),(1841,8523422685585472848022),(1842,589325654546643882297691291803),(1843,170161290386944800003175935223805742743586),(1844,517946396499173398),(1845,1094495120404078731),(1846,100617059377302),(1847,102816082665619),(1848,2028448957264014187373290934427658),(1849,873798944970449034),(1850,119857236893710),(1851,139104933011688),(1852,8486484121854260568154),(1853,119853948862539),(1854,58830046847035),(1855,8633913996085943459883),(1856,98967590600800),(1857,837755298705260571),(1858,139104530284725),(1859,1035926881885814886),(1860,463901001410535441),(1861,69520097465186833368743983),(1862,130305751867434),(1863,9150620988537844391975),(1864,8966144560948835467414),(1865,2028471242602572963435951522136070),(1866,4966629423),(1867,56630687907887),(1868,47832514355238),(1869,136123914136696357036982884273683326713862),(1870,32439284244505),(1871,8781447412438468468878),(1872,1139544311555645621),(1873,35738154885145),(1874,265742617134940179),(1875,90068884541281916531621932),(1876,138554371309709),(1877,7932973744041330139274),(1878,1004423119869763607),(1879,1103488573884522677),(1880,702630267789516856),(1881,3221610534),(1882,11878653990),(1883,1237039),(1884,12282380335),(1885,16711983320),(1886,14942159963120948363279),(1887,102261024579598),(1888,837769598330101899),(1889,52780920610863),(1890,106114617442449),(1891,138555110088899),(1892,626471110460746133581170401453),(1893,1099011913835569335),(1894,8191327264458147258515),(1895,8781442908838773768327),(1896,122408351372412926619615298),(1897,4929214851785857893864218459160721),(1898,19940793260981850140194676532354359330),(1899,563013732679516209),(1900,123315045737123898500644930),(1901,8781708649257690808459),(1902,127005875183751),(1903,837770148085809267),(1904,102816485163155),(1905,10847144907794660253719),(1906,123617129618052973334986786),(1907,102816284008587),(1908,5132056293794110810345937164583078),(1909,170161290326087660115566784930778454589474),(1910,8781708621766947094667),(1911,981887535050621074),(1912,1269807),(1913,14351864159359312551942),(1914,1237006),(1915,563012083009732650),(1916,270248417060904986),(1917,50031806079026),(1918,1035927981732978822),(1919,1071953480082833423),(1920,10133921821),(1921,14351864157160289263626),(1922,106114617417873),(1923,62126769537041),(1924,292766415130648598),(1925,436899197137412125),(1926,10884029392041627942946),(1927,139102986281131),(1928,139104933011676),(1929,11878801468),(1930,3691102215),(1931,9150422813660022513722),(1932,563012080190840879),(1933,69521204589670402100478086),(1934,2029367053930761338907),(1935,2028404386283927211470834052063238),(1936,2535548808413768866215935795871778),(1937,76473745609607783443234985),(1938,563013731606028348),(1939,481918149437308975),(1940,126451354099783),(1941,168799994745461830155495944966730982686754),(1942,67128468243458542767206983551720685602),(1943,9335151504965135564994),(1944,265738769448411174),(1945,950361788171845811),(1946,8965680623108684742715),(1947,73451025250240728497700998),(1948,1071985917487882413),(1949,10134183995),(1950,4612203994514123972650),(1951,76171514204267914326335655),(1952,64684283546847403920375894),(1953,1103448436743397464),(1954,9335174031210213556381),(1955,1139547610358915240),(1956,139104932937909),(1957,91816201084998),(1958,136904701452441),(1959,517972787932512298),(1960,136349643186268),(1961,123314861323729655803740198),(1962,19940691821695221934719340174572306466),(1963,6107389999),(1964,2028404388097315963414624241598479),(1965,8929061901823508865193),(1966,12281307178),(1967,344407132515148118647215148768832901570774),(1968,8781708622316568699019),(1969,98967590600801),(1970,12282282031),(1971,9298262516566905512115),(1972,119857237327899),(1973,106113677893729),(1974,2028466285401511664810180064010246),(1975,13466420430076284846086),(1976,8781654582419776725127),(1977,102816082534539),(1978,1139531659721982002),(1979,8412557571358731862170),(1980,8117409660680814149780),(1981,3959808029),(1982,102808095744022),(1983,842257796472168470),(1984,16241279073),(1985,1026923531458674856),(1986,16643981409),(1987,58830382391325),(1988,11677655095),(1989,119854284103727),(1990,16912449633),(1991,8412557571358731878568),(1992,119859250593839),(1993,1425434),(1994,1117012566838542363),(1995,1135026965348057115),(1996,7969961829221198807054),(1997,128657490935875),(1998,15704342625),(1999,102816283992090),(2000,3154403342),(2001,12953509935),(2002,15052993577442286780445),(2003,960671696029278924051612762146),(2004,8780897904556331155471),(2005,136903694819497),(2006,66524816048183),(2007,102815948292142),(2008,100608535552014),(2009,222849156487367541195838472207),(2010,100611824025647),(2011,9298275989428407902297),(2012,1071952929924194439),(2013,2028481147634597923318648470061062),(2014,1135026963334570072),(2015,6107144214),(2016,1116946040076558353),(2017,9150589446846235230297),(2018,1269777),(2019,12281315375),(2020,12953395367),(2021,9187550532425552830630),(2022,85768349900814),(2023,102265051283470),(2024,7121253957702868148336),(2025,1089998115900416169),(2026,481918149437284378),(2027,117657945514073),(2028,54407565547911714012545164),(2029,810746350761476216),(2030,2250768515762013560846),(2031,73450139590326015885500550),(2032,569521333964278446515954237585),(2033,8121000024),(2034,164713282643592123120496317047152742703138),(2035,119853210361903),(2036,119859250462767),(2037,119857236893743),(2038,130857454854339),(2039,8191340772507713200275),(2040,53332421484570),(2041,8486502191235264340118),(2042,102815948292235),(2043,8117346603139205382289),(2044,119857237680263),(2045,106115153797167),(2046,9298276039463033053394),(2047,8117436682278578372756),(2048,616547338535794468622944296999),(2049,12953428113),(2050,563008783803703378),(2051,74960263707547540048781334),(2052,6493974576207536177291),(2053,133603213631638),(2054,1022435325195247754),(2055,9298276008122253246514),(2056,9298276038905625772088),(2057,2028481146123034820430740391542790),(2058,1071983720276967622),(2059,4612231016111888195632),(2060,42041866005990771028660504276531085462),(2061,74961592138866218084008086),(2062,1139547611231731879),(2063,1035934029449674926),(2064,139104597393601),(2065,8966194106590171685038),(2066,9335169527061233017012),(2067,9334921798841735151766),(2068,76170960360533007784083472),(2069,76171255913762154204684338),(2070,119857236893718),(2071,8781690634856765464745),(2072,71031550081333810429051014),(2073,963853890657984601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574725,get4 s2574725 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574725 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37f281ac6751245 0x9c47544dfd844a 0x38b62bf8e2c9d53 0x30fa406c2751019) (w 0x57c7fa4c3f8c86 0x2cfe3218b3e9feb 0x37e27e8c2c71fa1 0x191c4b64df9919e)) (q (w 0x3dc63668f7092db 0x380a5e0c5e91781 0x191c6b4503781b2 0x35b63668d6c9ad3) (w 0x178a074cff501d1 0x6ac5db45e38b36 0x2cc62ce8b30976f 0x2c92774c5a71dd1))) (q (q (w 0x282c5f14b258b3a 0x289e0d68a2697c7 0x35c2724ce4906e5 0x271479f4d71938a) (w 0x21d60e888749e7f 0x1fca791c1d11e45 0x270c30d836f0b4a 0x40c65c09030a073)) (q (w 0x40ae47c902b11cd 0x2e326a8c46f1aa1 0x351424c84ad07a2 0x194c3128780971b) (w 0x9ac50b503b88de 0x40fe16583a8a07b 0x390a820c26704a9 0x36647f9504395d6)))) (q (q (q (w 0x18944614d998666 0xe243128a2e9fe7 0x24140458fb0945f 0x67413a8fb18ef2) (w 0x41144df879ea08b 0x3fec44d88c51ff6 0x1e7c4b487c0937f 0x211a822c0f7028a)) (q (w 0xccc0c882f5028a 0x642823c19301de 0x2302822c193208a 0x35fa824c8c31536) (w 0x19c429f853b05ee 0x413607b8a60a097 0x37aa827c3bf0cd5 0x31b2828c6a9148a))) (q (q (w 0x11c46c2408b8116 0x26fe4df83aa9b0b 0x34f2508c1d11421 0x284c4ae895b0b32) (w 0x1704706495b8c4a 0x344448786a892bb 0x34f613a86489a23 0x414e1d482bf14d9)) (q (w 0x191c5365055937e 0x19144ce50578d9e 0xbcc0da505983de 0x23145ac88c2a0b7) (w 0x24e444f88cb118e 0x230282ec2c31392 0x232c46288c3202e 0x372c55e893ea0bf))))) (q (q (q (q (w 0x367c14e905f0b0a 0xb0c82e81991272 0x24fe4df8a6d0752 0x35444528aff0f51) (w 0x367c82f85850a8e 0x417a57fc2c3053a 0x24fc57f8a59113e 0x29b41d482c3053a)) (q (w 0xea41618939137e 0x379a44fc9bf14da 0x227c49fc1fd0c8e 0x26fc53690550b2e) (w 0x19141269038913f 0x231481a88c095ff 0x211a6a8c8cb118e 0x3432421c84309ee))) (q (q (w 0x40e6322824d1702 0x26fc5368db1113d 0xb8600082e0913f 0x414635490511be1) (w 0x22943d48cf3147d 0x215482687cea0ab 0x1a9282ec8a70f5a 0x3d8c740505f910e)) (q (w 0x41860ce8d609ec7 0x35a2831cce51d01 0x41960fe86471366 0x186a44fc89f0755) (w 0x26fc53650678c8a 0x41468289010a0d3 0x418a6d7c2eb1b5d 0x36bc16182bb057e)))) (q (q (q (w 0x227e4df889f14da 0x2a0c493819b0f8d 0x1e9482687c6924f 0xea24dfc8a1109a) (w 0x1174423489f913e 0x2302826c8511b5f 0x22a2493c8ed124e 0x230a454c8cb09ee)) (q (w 0x230446488cb202e 0xa745368ffb118a 0x19d448786a4a0d7 0x484352506d9196) (w 0x19d44878cd51246 0x230446488cb0f3e 0x41be7fd88c7118a 0x231c462906d1191))) (q (q (w 0x41be8378a6ca0db 0x2576837895d0751 0x2ace1dd83c91565 0x37e4469901712c9) (w 0xdb280bc2bf053a 0xcc40778285177a 0x405c173836d8666 0x29fc149506f9b52)) (q (w 0x41be83783a8a0e3 0x45c0da824b20e1 0xbcc1738d0101de 0x16bc0ee8331066a) (w 0x23d44768deb0b12 0x23fc471889711f6 0x237c15f8f8e91c7 0x189430082290752)))))) (q (q (q (q (q (w 0x23e447588f30b12 0x36a4471906f11fa 0x405a46fc95d113e 0x270c68148e38576) (w 0x1b3c17a8b8f0522 0x25746d8859311be 0x23f683583a891bf 0x233c4aec5d31b91)) (q (w 0x234c5d189651c22 0x23f46d481ef1bf6 0x44c19a81dd05ce 0x227c46f8e0705ea) (w 0x366e14e8d9a919f 0x3fec7c7cfb11189 0x366c1d7819d14da 0x233e46f88cf1b62))) (q (q (w 0x207e13a88e3103d 0x3fca46fc911124d 0x237c2e98d7b2076 0x238e8158e1711bf) (w 0x23d44768deb1b91 0xb3c471492791fe 0x1e0a471c2c3053a 0x237c4934d9b94de)) (q (w 0xcc407781dd1b36 0x23f416188e30666 0xb0c49c83ab053a 0x368c19a48df91fa) (w 0xea447e88df0226 0x308c6bd48df913e 0x3fec46148e38c4a 0x23f67fd88cb11c6)))) (q (q (q (w 0x322c1998f3b1175 0x215c2c9881f05d6 0x3cec45949278752 0x207c1758c8b0666) (w 0x238c1d4884f0b26 0x227c47e8a6d124e 0x3062471c8df119e 0x23f6119895b070e)) (q (w 0x322c1998f3b1161 0x23f45368df905d6 0xea43fa8655053a 0x238c476884d11ca) (w 0x237c4678593113e 0x23f63398e2a91c7 0x322c1998f3b1169 0x21442c9881f05d6))) (q (q (w 0x29b47fd88c4903f 0x227c47183a9103e 0x11b240fc8df119e 0x232a233c1c708ce) (w 0x23f470d446d9f6e 0x1f3c1c48c410d76 0xeac0cd893891c7 0x189442a889f11c6)) (q (w 0x207c48088f911e6 0x207e467859311be 0x326c3cf812119a9 0x3fec6a8906d09da) (w 0x36c4467889f14da 0x274823489f903e 0x36c45368ffb0f82 0x29b244fc81f113e))))) (q (q (q (q (w 0x90c14b48cf9b62 0x238e0e88f5a91bf 0x3e3a47ecb13110d 0x29b41d58ffb0336) (w 0x207c6d8889f124f 0x29b47fd88c8913f 0x207e40f889f1b62 0x35a244fcfa314d9)) (q (w 0x24fc32389b3205e 0x2a6c2cb889f03fa 0x191c2e04939903e 0x28bc46145c18d9e) (w 0x3fec54d87c1108e 0x123c29d495b94da 0x24e42e0895a945f 0x29b47fd88c5103e))) (q (q (w 0x36fc5368ffb1196 0x35722e0c927103e 0x54c56449278336 0x256e6d5900c9273) (w 0x170640f8dbf0b81 0x1dba40fc4ed1631 0x22e42287b70116 0x1daa58cce052049)) (q (w 0x409c0778fe119aa 0x170458c8d1312ee 0x408c3674c198752 0xa244e14c199832) (w 0x11743f749c39cb2 0x41626a8c7531883 0x2bfe6898aff057e 0x2bfc36789c30751)))) (q (q (q (w 0x270e2e08c190b2a 0xbd44a082910661 0x270e60c89c30d9e 0x2304461890f1b91) (w 0x2a5257fc8c5118e 0x2f246bd4afb95f6 0x1df63be8e809793 0x348a60ccd790529)) (q (w 0x119a689c28d1b42 0xd4433b84678c4e 0x34443bc89231af6 0x21ec3f688c30f3e) (w 0x231c46088c9117a 0xa746668d9f19ca 0x238c7b183030752 0xd464e1889f1b52))) (q (q (w 0xd44688c2c30751 0x1c4c2ae4351913e 0x16bc107835308d2 0x27d42c286791216) (w 0x16247f189230ba6 0x25946fd8e871d02 0xd4e3e28ba311a6 0x35ec33b820f08cd)) (q (w 0x2324460892313ea 0x23143f6887b117a 0x231c4618aff0ef2 0xc0c1d4829d19ca) (w 0x238c1cd831906a6 0xd4e4e1889f1b52 0x1f9c6fd84f71d01 0x157404386de88cf))))))) (q (q (q (q (q (q (w 0x3f040c8810301fa 0x1e1c27a814514c2 0x224446e88550f9e 0x1c4e3ba88a7100a) (w 0x162453084c50b59 0x230446187c1121e 0x211c44d88c5118e 0x6740cc83530e26)) (q (w 0xd464e18351023e 0xd421a9c45d0f3d 0x23121a8c89f1b62 0x1c4e47c88a509ee) (w 0x248c1f1867316f9 0x37e23bad05d137e 0x36a41d48d231e86 0x164c3ba819b126e))) (q (q (w 0x1de404690448eeb 0x1dd40ce8cc319ca 0x2d0444d47758736 0x21cc44e88a71142) (w 0x2d1c32a86b70eea 0x67482a47758b26 0x1dd44628ce50336 0x1f1642188548eeb)) (q (w 0x1dd46d48e1f08cd 0xd446d88593168e 0xeac44f89c30b82 0x11746d48e8086a3) (w 0xea468986ce88cf 0x270c471846703aa 0x33923bac5c1113e 0x1dd446283a90586)))) (q (q (q (w 0x119a3bac89f1b62 0x1dd42c98b471c3e 0x119e2e0889f1b62 0x66c4a2848f2095) (w 0x23142c2854719ca 0x164c4e1877508ce 0xeac44f83511b62 0x198465b85b28eeb)) (q (w 0x1394274847107b2 0x25945a388f68fcf 0xf640ee81ef1b22 0x44c2748da9066a) (w 0x164c47388ef122a 0x36c43ba846709da 0xd462e0889f06a2 0xd442e08a9b1631))) (q (q (w 0x403433184ea88cf 0x3fec43e8ec90b7e 0x954692906914da 0xbd44a0837100d2) (w 0xd4454d86cf08ce 0x8cc7ae42558b82 0x41245368ffb108e 0x16a412a8a6d1ff6)) (q (w 0x9561a88dbf06a2 0x36f21a8c2f31cbd 0x119e08d801301ae 0x16fe1e283bf1565) (w 0x40a22e0ce1106d9 0x16243f3477588de 0x213481a88529087 0x397a429c85710a2))))) (q (q (q (q (w 0x2c346ab487385ee 0x3bb244fce6b052e 0x174c65448a7813e 0x24447db89150f56) (w 0x37ba49bd0510a12 0x12d480d49bf8366 0x2fe417b81150cde 0xd3c4a149c38926)) (q (w 0x1f7e3ef87530f1e 0x2f405c80710341 0x21c481a886c9567 0x1eaa57fc86710d6) (w 0x1ea43d787a5206a 0x2d1e57f8b19869e 0x2bfc6cf8b19126d 0x297a58cc2551b3e))) (q (q (w 0x34c46818b8f0522 0x2df676382f50ed2 0x29cc2c98bbb1a05 0x3f7c8054a7385ea) (w 0x10a43244b199632 0x32de1bf8c469747 0x21ac47d88510f52 0x95458c8cc388ba)) (q (w 0x2d1e5a389369633 0x24dc3f283091dd5 0x1eac3ca867519c6 0x2454489878d0f2e) (w 0x142428085051f6e 0x344e12a8a6d168e 0x1e843d38625110d 0x3edc48a890b121a)))) (q (q (q (w 0x1a7c28485011222 0x221e49b8b470d42 0x9544438db11a25 0x1f7c5de8a72910f) (w 0x270c19980ef14da 0x221c36782f516fa 0x330a3efcb1904aa 0x1b3a3efc7df04aa)) (q (w 0x151c0af85411746 0x2af42c287cb116a 0x11743a988fb1506 0xe8a443c7df138e) (w 0x3b44571891198aa 0x176449bc5851db2 0x361432d4b198d46 0x16242a387cb116a))) (q (q (w 0x23bc2c28a83157a 0x386447b8db111ce 0x221e443845d11f6 0x44c2728b890665) (w 0x1fe44428b12968f 0x23dc5a38712910b 0x13b43ef845d1c32 0x189482f4887910e)) (q (w 0x21b443485d30cea 0x218c3ee886710e2 0x39046bd4b1390b2 0x118c400888d11d2) (w 0x14042cf86751a9e 0x18943f248018a0a 0x228445185d3111b 0x37c444688f09147)))))) (q (q (q (q (q (w 0x197c1678e06911b 0x44c2728471111a 0x13b45e588011146 0x44c421480189ee) (w 0x23b447f88a911ea 0x9546d88b131002 0x1ce2400c50109da 0x59c7de488d9d8e)) (q (w 0x13dc4468a7302be 0x221c80589c71bfe 0x19dc39148878fbe 0x11a41bd81c71246) (w 0x225447688ff08c6 0x223678c8ce31012 0x23ec4738e191631 0xd2444687fd1112))) (q (q (w 0x2bfc8288fe3069a 0x221c12a8a6d10a6 0x13dc64d8cea911b 0x221c3ef888d09da) (w 0x44c2668cea911b 0x19d476b48a381de 0x23b4474837f16f6 0x2fac1bd83a291d3)) (q (w 0x12a43918725038e 0x174c485890d1246 0x118c2348fe311d2 0x41442c2834d0692) (w 0x9544438aff10a6 0x223c13183a291d3 0x156c2ab86a30d76 0x1ff482889e70692)))) (q (q (q (w 0x23dc70c88e71112 0x95457f88fb06fe 0x214e443885311d2 0x223442988010fbd) (w 0x36446d888ee9003 0x77440088e711ee 0x44c27483d9066a 0x214c27684f719d6)) (q (w 0x2f8a400c7df111a 0xfd468f842902c2 0x2e9c49b8bf10ea6 0x1f2c45a82a3053e) (w 0x2dec5e583a10a8e 0x19542c28a83157a 0x235c46a88890ffa 0xc64536885106fe))) (q (q (w 0x65c04f900890a7 0xa745d3875319ca 0x2dec2a387cb116a 0x214c2c28a83157a) (w 0x117443588fb10a2 0x200444387df04aa 0x10dc0f089ca90a7 0x1afc2d8895904c6)) (q (w 0x3c9434e869f0cf6 0x14142808a6d148e 0x1534428837f11ce 0x1afc2fc85ac83c3) (w 0x23bc5238f250d3a 0xdfc2a681e11b62 0x23ec4738851116a 0x123c1ec845d10d6))))) (q (q (q (q (w 0x44c27284e908e2 0x214c27684f719d6 0x9543ef88871002 0x17e6125894083c3) (w 0x1f7e1b982451eed 0x94412282e71821 0x6ca400c37306e2 0x214e1b9837105e6)) (q (w 0x2002443c1131e81 0x20060f08bdd2016 0x22363a9801310a5 0x3efa400c45d1002) (w 0x22d46e1900b01de 0x29b40af81670f96 0x56c8058dc291d3 0x23a43a980d702ca))) (q (q (w 0x200622e8a6d1002 0x23a607281970265 0x13b427b84e519d5 0x23fe7c88a6c91e3) (w 0x27414185ab08a5 0x10a44778d1f0c0a 0x4746e245ab8826 0x4763e5819106fa)) (q (w 0x16ac2a0856f19e6 0x9544358a6d11fe 0x239c40081e110a2 0x58408e45ab88ba) (w 0x21444358a6d11fe 0x117412a85ab027e 0x11c4478411d9002 0x1f2c4a28f0b0b0a)))) (q (q (q (w 0x124474b8cea8b57 0x151c2a0853f0826 0x124447848ff8b0a 0x13dc48a8713110e) (w 0x3bc43a98f9111fe 0x239c4008a6d023a 0x44c803411d88ba 0x1624529480181de)) (q (w 0x11c424787a70f56 0x150429f84130852 0x200478b856f031e 0x3b6a3d5c0ef0226) (w 0x19ba400c645049e 0xaf467248ff8916 0x24361a786a69217 0x1ce249bc19702fd))) (q (q (w 0x15bc29f45bf8b7e 0x2bfe389858494e7 0x1ea2589c0851de9 0x159445184a9121a) (w 0x21ac2c28439089e 0x228e22c88d51112 0x228c28487ab0e25 0x29840c98917116a)) (q (w 0x214435b825501de 0x22d42d588508f57 0x6c07e90128b57 0x1aa41bd888e9147) (w 0x2c661a78c4718a6 0x11ac1d18fe50749 0xb044b240ad815a 0x6047fb80bb01ce)))))))) (q (q (q (q (q (q (q (w 0x2b43c18071032e 0x151c2a48b190f52 0x235444487fd0b0a 0x17f42d64b47810a) (w 0xdec1bc823b111e 0x31c1ec836506d2 0x1bfc36f84e90a52 0x23c4391872508e2)) (q (w 0x13b428085050e26 0x6c2d58b470477 0x245c0a9894f1fe2 0x22243fe8275116a) (w 0x30cc428804f11aa 0x1b422d5c25510d6 0xd944c7801b018e 0xdf453085590322))) (q (q (w 0x22243fe87cb19e6 0x2da2acc85111aa 0xd3c3d481970092 0x127425483d70d4e) (w 0x11642ac81730aca 0x19c030842519ca 0x16142a384390a82 0x3c46b88d51112)) (q (w 0x23ba24ec51d009e 0x23dc3f385891002 0x13b43898e910b2a 0x30cc3d585ab093a) (w 0x235c12a886b0d6e 0x1174446449d91ce 0x3940cb81828ab3 0x2c6405687a90f06)))) (q (q (q (w 0x22d44a2894f0a92 0x151c46a88890ffa 0x22922d5c5850872 0x14fc238849115b2) (w 0x16ae2c285470b56 0x253c294801b1491 0x124445a891702a6 0x1c4c44388f108e2)) (q (w 0x13dc2808505122a 0x1ff412a886b0b56 0x21443a980c111aa 0x4740f0849d0ab2) (w 0x210a0f0c45d11ce 0x161447780ef09da 0x23dc57f8e55031e 0x59c2fc89450b2a))) (q (q (w 0x1174473811d02be 0x784034806b027e 0xaf45aa800c893b 0x65c05b80bb008e) (w 0x2c6405687a90f06 0x1ff42c285470a92 0x8ec46b88d51112 0x3fc4077894f0036)) (q (w 0x9544358275031e 0x13c46a88890ffa 0x4fc45a816d10a2 0x2752056c06300ba) (w 0xd241a680c704b6 0x37141d0836506ce 0x2b40b087cb06fa 0x21440c781910036))))) (q (q (q (q (w 0x21ac08e804f093a 0x235444487fd04aa 0x78409f845d11ce 0x13b42728712815b) (w 0x5944a28584823b 0x24c451423b82b6 0x235444487fd114a 0x64445a8ff1031e)) (q (w 0x22d42c285491906 0x35c06f811d027e 0x11740f080ad0ea6 0x71c00d870a893b) (w 0xd3412d81910ab3 0x37141d083670692 0x5743e5837d031e 0x47411d8851093a))) (q (q (w 0x1d4c06080d701be 0x1ff412a886b015a 0x4fc22e88d51112 0x2ea056cf8503c2) (w 0xbdc5e2411d8342 0x8ee32288a683c3 0x126c1e684ab1bb9 0x6b40d78660893b)) (q (w 0x17e60d181348b57 0x21a22fec2f306e1 0x1c2e433886d1b22 0x1c3a24ec49d1905) (w 0x31541d2470f869a 0x10cc3a787230d3e 0x14042a68bcb148e 0x3d5c53647ab8a0a)))) (q (q (q (w 0x210e61988528fcf 0x101620284090271 0x2502204c25b0e09 0x374714488d80d2) (w 0x229e2c48a5c9147 0x2e5a478ca350ae9 0xb3c6ce447f88fe 0x2d1e1bf8f349633)) (q (w 0x1eda5aac1151d21 0x18e45da4b7d8726 0x92c1bb4b89848e 0x1a2634488fe972f) (w 0xbdc47fc4930ce1 0x2f1608a8c849747 0x36aa642c4250a75 0xeec2714c9b83ba))) (q (q (w 0x11045bc4cc3877e 0x101c1f9444187a2 0x303680a8c0c96f3 0x344e1e283bb1259) (w 0x1862642cc851499 0x255a692c43f088a 0x18944424d3183ce 0xf442468a4c910b)) (q (w 0x20dc69888e6949b 0x6dc0e589be9a63 0x240c6618c96937f 0xefc0098c7e9207) (w 0x3540754c978782 0x355e12881b29a9f 0x360a6bcc5611045 0x1ee44348d858292)))))) (q (q (q (q (q (w 0x13a26cdc83d10be 0x2b926cec033005e 0x217c43488710c4a 0x1dda572c86b0f72) (w 0x368e48b8193011a 0x29ba6dec1530a49 0x32644724dc381ea 0x33944614dc5906a)) (q (w 0x37ae7c688ca9bbb 0x245a6f8c1490a4d 0x39f445a4df981ea 0x385e4bd8aee9bff) (w 0x15d26e9c5a11ba5 0x6ca70dc3cb079a 0x23c2714c0a105ee 0x23c65608591088a))) (q (q (w 0x39064a7844d14b5 0x360c4614e598a8e 0x1406c8f1a9cfb 0x3b2618186989d2f) (w 0x385a76bcd331155 0x230a0a4c3890292 0x78c19443899f3a 0x16dc3354e178686)) (q (w 0x396476b4edb8d5a 0x3bae22e88ca9cb3 0x321a776cff31189 0x23ba79dc3ab0336) (w 0x106452a4dff9bfe 0x25361f6894c9e83 0x230c4798a770f4d 0x34dc2c24a779102)))) (q (q (q (w 0x3643384f439156 0x11746ff4f5b98fe 0x26ec26d85c69ebb 0x3d8e36685a10b46) (w 0x3dde072810d0269 0x16442228b430aed 0xf2c5f44ac19582 0x3e3e1a486d897d3)) (q (w 0x139a5c9c1171725 0xd41014f919db6 0x16441f58b6309d2 0x370417d4fa38c86) (w 0x3ec649c87789b83 0xe924a3c94710d5 0x25dc5914fbd8a32 0xf1c1e485749f83))) (q (q (w 0x29ac17a8a929fbf 0x22043398ab69fc3 0x2c1255bc4191656 0x1f3c41c8fe5828e) (w 0x2ba44774ff38f5a 0x401e04e8cc69fef 0x2744338cc71045 0x20dc8008282a013)) (q (w 0xbbc11f87f2a003 0x5dc58f83732027 0x3b367668d62a02b 0x360a80bcf73182d) (w 0x1154811c3c3029a 0x2af444085010a0a 0x11c40778f98a04b 0x1064046888114de))))) (q (q (q (q (w 0x40927ccc8c30ef2 0x117c3c087870ef6 0x19ec7b68d82a04b 0x1a9c15682b10202) (w 0x3e644f98a6f09da 0x230c3bc882d131a 0x232445e887b0fda 0x19ee2608a23204a)) (q (w 0x288e1b9901306e1 0x288a7b6c1fd171d 0x316a7ccd0171aca 0x19ec6e54c5b83fe) (w 0x114c2388aa89b97 0xf0a554c4191102 0x23cc3d590138a02 0x53455487f911a2))) (q (q (w 0xff422a80ef0322 0x161466a8f9b09da 0x1eae04e86550982 0x2aa610081171455) (w 0x15ec034815b0365 0x22044614f9b9282 0x40a6440884ea04b 0x32664608c991059)) (q (w 0x1de2269c4d30665 0x40be416879f1b86 0x17d280ad0150759 0x139c723802f1b6e) (w 0x40d632383ef03fe 0x405c81dc15b036d 0x29746ee50459ee6 0x36dc1b780a10452)))) (q (q (q (w 0x40d472386690bea 0x161c323904503fe 0x372c46545f5a09a 0x30a462d467b8cf6) (w 0x411432381ff1c8e 0x41347b6867b0bea 0x2ae22fac5470caa 0x3d8c2fa8a351652)) (q (w 0x23122fac6471b7e 0x2ca646588c3156e 0x21c44348ab710d5 0x11743d588fa9853) (w 0x1eae5368b291852 0x1eaa594c4dd1455 0x15e470d85f50a8e 0x22047ce45f59cb2))) (q (q (w 0x372e20c8f9c9853 0x17a414d823f1c1d 0x7fc27385cd005e 0x2f34822864707de) (w 0x8a452e83889bbb 0x3774334858706de 0x4fc579829a9bbb 0x17a47078a23047e)) (q (w 0x191c82281ff1c8e 0x7cc7e54f6d8b42 0x2f347b64fcb8c8e 0x41346df8ddd09a2) (w 0xfbc0ff85ce9bbb 0x6cc1b74f6d8c8e 0x405c81ac95502b6 0x191c6c550459ee6))))))) (q (q (q (q (q (q (w 0x37747b690449b17 0x15e42fa8e59209a 0x230c7a088c49bbb 0x41262c290479196) (w 0x40ea825c4ed0b0e 0x372c229503b82be 0x2b7c2a3904a9b97 0x151c09f852495bf)) (q (w 0x232a82ac37120a3 0x19a482a4eed9dda 0x39648268adf08e2 0x19948258f9095bf) (w 0x31941b881190cd2 0x333a7c8cf9b2076 0xdbc22380b70452 0x12e43328575163e))) (q (q (w 0x139c014802f0d62 0x29b472c904d07de 0x2de33186b08053 0x360c7ce40298052) (w 0xa42769048a097 0x413456f80231f22 0x15e42fa8ddd0b0e 0x40d2014c5471cb2)) (q (w 0x199c3584adf82be 0x91454e8a169f23 0x2b7c1b8837312aa 0x9168268b3d07a6) (w 0x11c48288f9106e1 0x9168268245151e 0x305a7facff50019 0x199c82a503595be)))) (q (q (q (w 0x1ac401a84e708e2 0x40d482683ef0b9e 0x9143668bc11fea 0x9168268b3d07a6) (w 0x412641b8cd70f51 0x161466c505188ba 0x13b482eca6d20b3 0x417282fc5131f36)) (q (w 0x13b42a3905f1552 0x134c520505d8a26 0x4174122505f85ea 0xa451a8575209a) (w 0x15e472c85f51bba 0x5dc1d540299dae 0x36fc70f8f631446 0x3f640cd8d60848b))) (q (q (w 0x31941b8805f05de 0x296456f903506e6 0x249e49383aa8beb 0x412c09f904106e5) (w 0xc4938f6b075a 0x9141d6c5470bea 0x39640148ed7209a 0x151c81440298af2)) (q (w 0x371415488ee848b 0x65c0508aaa8beb 0x195471d8a770cf6 0x11c41228547208a) (w 0x111c72c85791572 0xa42c98a350aea 0x29da223c5470f56 0xdc41778d01074e))))) (q (q (q (q (w 0x20d21d3c525027e 0x220404e88e5198e 0x149409f83730452 0x111c1d38fe114da) (w 0x151c122857507a6 0x124c23885791cb2 0xa42c98a351572 0x17d443442459dae)) (q (w 0x111e12581b2874f 0x23122facf911521 0x13b455b867b8b0a 0x249e2c288c28f57) (w 0x13b449387ab1bd5 0x11c461490248f57 0xa470d87ab1522 0xb047cc47ab8a8e))) (q (q (w 0x117c09f87831446 0x106455b88c514ca 0x1eac3668deb0712 0x164c51a857507a6) (w 0x15e40148e59209a 0x2adc82447ab8a8e 0x2f540118deb074e 0xa42a387ab14da)) (q (w 0x29042389054874f 0x396482683a705ea 0x40521d3c0290b26 0xeb48228e1f19fe) (w 0x2cf42ba83d3074e 0x28d42bc8e59209a 0x3b5c12280290b26 0x91672c904c8053)))) (q (q (q (w 0x34321d3c9630f25 0x1eae4f983ad853a 0x249e222843f1341 0x23e443587ab106d) (w 0x2a5c56283269447 0x1174460882d131a 0x3432511ca23120e 0xbbc17c8a231a02)) (q (w 0x3b2c3378587059e 0x12b425c8a350966 0x23c449385751ba6 0x914014824d0c8a) (w 0x28a61a08a289447 0x29de25684b31521 0x20a619388290649 0x20b43c88c430b09))) (q (q (w 0x2822414c5191052 0x20a443388231af2 0x11c430a8ab89053 0xdc409f852506de) (w 0x5f409c4aab8a8e 0x285c75580411b66 0x187c12882471512 0x5f61778a910cd2)) (q (w 0x33b4747865111cd 0x2ade2768a6d064a 0x5f455b872918dd 0x151c53682cf1052) (w 0x29dc61a86cf1556 0x8a45e885ae82fb 0x208c80485d303ce 0x5f4435886710de)))))) (q (q (q (q (q (w 0x15d4222843f14da 0x386c122857914ee 0x5f6511802911e2 0xedc067841b05c9) (w 0x2b7c2928527002e 0x19541c68371027e 0x14641d082cf035a 0x8c4148deb1992)) (q (w 0x39642a38a6d02fa 0x23c451182450af2 0x241464c40cf8052 0xeac0cd90491ea2) (w 0x23c42a38a5914da 0x288c2bc80cf0052 0x5f658f83aa819f 0xb961e983d50ae9))) (q (q (w 0x1874128900d2015 0x15e630a894087a7 0x3f84222843f07a6 0x23c470d8a770aea) (w 0x12e476547298052 0x13748054aab895a 0x2a4c7658729156f 0xbd401488f11556)) (q (w 0x91451182e5019e 0x17d42388ad0819f 0x79c41b45f59522 0x144c82c472991ce) (w 0x29b42a385f509da 0x2de05b8a908beb 0x91449385f5019d 0x386c4788a770aea)))) (q (q (q (w 0x401c41b45f58052 0x12e43584a2391ce 0x2b46177891a958b 0xb942ba8b9d1589) (w 0x8a466d8a2285cb 0x249c30e802314da 0x41341728445087e 0xa447880cf1cb2)) (q (w 0x187a172c5f50d9a 0x2dc5fc81171aae 0x15e482f40b7a016 0x111470d86cf016e) (w 0xb945558575087e 0x2de01480cf11e2 0x187471d83512061 0x111421f80b70d9a))) (q (q (w 0xa41228aab0aea 0x93c806402985ca 0xa60148ed6816f 0x3e8a067c5d31451) (w 0x3bc5b842e59b12 0x22042388e430ce2 0x3ec36f45758a8e 0x15e639280930132)) (q (w 0x29722facdab12a9 0x19ac2c387ab0452 0x230a478c88108e2 0x1f2a493c7c108fa) (w 0x249c7ce845d08fa 0xa2514c5471dae 0x79c0674ac19582 0xb46ce8a3a819f))))) (q (q (q (q (w 0x3bc55f84e907e6 0x27cc14e880d0652 0x239c462834103ce 0x241a51dc54711f2) (w 0x2fa451d8adf834e 0x36c42bb8a6d186a 0x2fa45148ac114ee 0xeb61d683a49477)) (q (w 0x1b34484824d0f55 0x1f2c7f287a88f57 0x29b40118adf116a 0x91451d8c350f56) (w 0x23123d5ccc91452 0x2cb251dc8c9034e 0x22d44778881157e 0xfac2a38a3b08ba))) (q (q (w 0xa43d589771646 0x2b7e61a8dbf14da 0x3d4445585751185 0x15862c985470ac2) (w 0x69c45a857511dd 0x28ec7c285930682 0x15844a6904514da 0x9144bb8b230ae6)) (q (w 0x158656f80290f56 0x161422a85012045 0x20bc41688351102 0x13042b0882b1072) (w 0x2c8c1fa86550a8e 0x158601487ab12ee 0x57c1ba82cf1a61 0x124c4a6875304a2)))) (q (q (q (w 0x3bc07a8e430f52 0x242461a81a719aa 0x15846d88a6d05ca 0x9144bb8b230ae6) (w 0x2312172c0290f56 0x3322067c8c1019e 0x35dc58142e585ca 0x17ac7428007047e)) (q (w 0x41140ff8f6d1c8e 0x3d4451d456192ee 0x15845368023186a 0x23c433986a48ac3) (w 0x23244c688c5121e 0x30a22bac8ab1186 0x144408884e708e2 0x15d469983ed1ea2))) (q (q (w 0x25dc5918561208a 0x1eac01482e50d9a 0x1e422bac547048a 0x13b428484e70222) (w 0x20d4440858508e2 0x15d44158839105a 0x25dc591904507da 0x151c01482450f56)) (q (w 0x23c666b87a68aeb 0x20a64408b191051 0x23c44148cd70f39 0x20a441a48f18b26) (w 0x29b401188f11056 0x151c2b085930aea 0x91417289771646 0x3ef22b0c0290f56))))))))) (q (q (q (q (q (q (q (q (w 0x88c11084110a22 0xfb414e82ef0fe6 0x9348228d0d06de 0x3a842f58dd48aeb) (w 0x17ae1f58591123e 0x30d44848f51019d 0x15d453680230bd6 0x151c2b08b7501d2)) (q (w 0xb944bb8b230d9a 0x332401487ab048a 0xb9649388aa819f 0x158630a86071605) (w 0xad611482b50751 0x15dc222843f0c3e 0x36c453685611686 0x33c12286cf1452))) (q (q (w 0x28742e545618052 0x406476681190816 0x31941b886650cce 0x1b3c81083ab02ee) (w 0x25dc5918a5907d6 0x192414483a88aeb 0x1b3c1d5817706e6 0xa406785610aea)) (q (w 0x3adc7214289848a 0x29b41d581770c16 0x15842b982891b62 0x91406789770d9e) (w 0x3d4417242898052 0xafc6be42e58a8e 0x3a141d485618576 0x25dc26082e50046)))) (q (q (q (w 0xa240148245019e 0x66c672902e85cb 0x296406782e50756 0x1582172c0cf05ca) (w 0x9341b78d0d05de 0x3c6a2b0c6cd12ee 0x146c7fc8493206e 0x15d634483711dde)) (q (w 0xb1616382c51ae9 0x17ae332860f0d89 0x181e5a18d250aed 0xeac0cf82c50751) (w 0x2fa44bb857505de 0x130456085610046 0xa240148245019e 0xafc3f942c585ca))) (q (q (w 0x9341b78d0d05de 0x87c01d456192ee 0x19ac26884dd0822 0x2942f580a70d82) (w 0x1140bb819b06e6 0x25543f983ab07da 0x2c8c2b9817d05de 0x3a42b08b7512ee)) (q (w 0xa2436682e5058a 0x1160148245019e 0x1a0c64e84b31589 0x3d12052c029008a) (w 0xa402280a512ee 0x15ec5288940808b 0x22342bd40a59746 0x402c08a816a819f))))) (q (q (q (q (w 0x3a655480cf182e 0x91407485930149 0x38ec7cd40a5808a 0x11412280a501d3) (w 0x45c06785be814b 0xbd470389c32016 0xf4a0bbc045048a 0x181c2bb8445087e)) (q (w 0x1b3401480451556 0x294122817701d2 0x146c27340a5808a 0x3b2c269899081d3) (w 0x294122868305ea 0x365a014c029008a 0x11619386a701de 0x29043eb83bb10b6))) (q (q (w 0xb3c004800f0026 0xefc33586730ce2 0x52052c8930782 0x21f42bb845f17e6) (w 0x3f7c3358683014a 0x3c00983c71082 0xf0400483bf0792 0x6ca014ce590052)) (q (w 0x29619b8d47022a 0xa6a0bbce6d1c79 0xbcc19681b5005e 0x9160178e5082fb) (w 0x413a144c29714d9 0xbac7ed42c58782 0xf1e745882085cb 0x1dca1e9c5551be1)))) (q (q (q (w 0xf8c26744458132 0x213c23e87b68967 0x5bc505447d908a 0x134e018820882df) (w 0x15860c789171d05 0x15d61268e211ca9 0x15de28185070e49 0x338c14e8d6914d9)) (q (w 0x368435845bf8746 0x2e403c81a08bd7 0x182e65285f28c0f 0x2f1230ac271030d) (w 0x33438f46c58afe 0x83c13e47ab8942 0x841078c8c9053 0xa0413f80c500b2))) (q (q (w 0x223618481930322 0x178a303c6070179 0x22341d145e38432 0x30c0c7488d874a) (w 0xcd2061c0f10246 0x13a435a8407155a 0x3792449c0230a26 0x4c405f48f18016)) (q (w 0x4bc07541318302 0x61c0c284b70622 0x2c1b9837100be 0x1cdc2b1405f82be) (w 0x12de1198368825f 0x7bc198817d0669 0x3ce20bec645049a 0x249e36686371762)))))) (q (q (q (q (q (w 0x4b24e1ce491769 0xbcc71c4a29813e 0xa547b0829a9477 0x1914125832d1c22) (w 0x2aae6f0829294a3 0x6c2560c6470b9d 0xcd419981fb05e6 0x2b7e0fe85ce958b)) (q (w 0x1602581cfb510c1 0x5145384b1982ca 0x2c8e23d8528963f 0x10aa596cf6f0c65) (w 0x1c6fa443f887e 0xb6c4284b71801a 0x8dc1178b2c978b 0x2f464f98786965b))) (q (q (w 0x2f56132825f06cd 0xcaa28cc5191af1 0x3fb45514be985b6 0x14ec20984529547) (w 0x30a640387c0982f 0x2112621c861108e 0x35b22b0d02d0ac2 0x88c2f84c8d83de)) (q (w 0x5262aa81488be3 0xa62057c243015d 0x309264cc6cd1bee 0x107c44c4c258d9a) (w 0xf6c2a985510a52 0x10643de888107ca 0x387c2e083a887b7 0x17060ec841f9b52)))) (q (q (q (w 0x22662cf85990cb5 0x336e0d581af0c09 0x1ef444c83b307b5 0xece20c8cdb08f6) (w 0xf6e19a8bbf0d69 0x2266050803f0179 0x1ab25dfcd3908f9 0xaec68645b78b6e)) (q (w 0x189435d4cdb847e 0x26445d0805099db 0x55c137903899ff 0x34963398d2282af) (w 0x134e14b84d30529 0xbfa698cba11321 0x31c36d4d3981c2 0xe841928329071a))) (q (q (w 0x351e1d282b3055e 0xeb236dc3070db5 0x26821d6c24d0c8a 0x3b124d0c6350846) (w 0x188c3f14d57833a 0x85c58847e38ce6 0x179618d85e49623 0x180a5d9c1d51765)) (q (w 0x40471746038832 0x125a6b4c1910326 0x125e256853101be 0x32424f80570e3d) (w 0x6c7f88ac714b6 0xff40a2818f0322 0x8bc4ea44ad8b0a 0x6441b380550036))))) (q (q (q (q (w 0x13d43924531831e 0x116c722471f89de 0x98418689d4958f 0x30c09182150032) (w 0x660c98125074a 0x1ae2061c37f0d7d 0xac47c741238cea 0x4961d183a1055a)) (q (w 0x856232846b131d 0x14fa156c59100c9 0x272a158c53b1afe 0x1a9c10b8403094a) (w 0x18c149430d8d4a 0x1196087832d18fa 0x30844528d3b1a19 0x1984339847108f6))) (q (q (w 0x22d447785890cba 0x16540b3806b1caa 0x25043a982cf11ee 0x7f44738c6b06de) (w 0x11ae0fd888b1086 0x235c235823f1c79 0x222c421446b83de 0x2f9c452453b83f6)) (q (w 0x3644371852507b2 0x15d43e588ef0aaa 0x1d4c0b3815f116a 0x23ec47381dd01ba) (w 0x23dc0fd853b027e 0x11ac4a081fd0b2a 0x56c0af875293ab 0x21ac14e89ae82bf)))) (q (q (q (w 0x2754366841f1a1a 0x8fc3e588d71116 0x23ec0fd853b02be 0x11ae11f836f08d6) (w 0x11ac70889951589 0x14ec0f788d71116 0x14ee70e8e5288d7 0xe82235c46b0669)) (q (w 0x64c0c780530032 0x21ac46a87fd1112 0xa6c04f82cc8033 0x2ef41b949959b56) (w 0x275623580ef135f 0x7f406d85931481 0x2b16125824d171e 0x1d4c052810b08cd))) (q (q (w 0x92c147802f18fa 0x62147c46b1116 0x229427f886b069e 0x43c08b80198f52) (w 0xbcc1738c7d1a02 0x3bc46b82990662 0x11ac445824b11f2 0x62147c9d5051e)) (q (w 0x1d4c085853b06a2 0x23e4077828f03f6 0x664ea846b0496 0x2294147c3b31169) (w 0x304408b8b8d11f6 0xbcc1738c7d06d6 0x6436682910662 0x92c4778ac511ee))))))) (q (q (q (q (q (q (w 0x222c4ea824d047e 0x13b437c401988d6 0xa461f185891502 0xbd45c780db0ce1) (w 0x1da4473829111ee 0x6423580ef0c8e 0x2b1451d875281b7 0x346a1d9c46b1c76)) (q (w 0xa4447381fd195a 0x130400c846b01de 0x36c1d988f70b2e 0x45c3a940db91de) (w 0x36c45243b3822a 0x1d4a06dc46b0766 0x19141268a3b048a 0x26ba06dc0db08d6))) (q (q (w 0x36c23580ef0496 0x21541a0883c81b7 0x22d40a9885088cf 0x13fe16d836888d7) (w 0xa9a29dc2a904f9 0xa9e2e08da91c3e 0x1b346d58f710029 0x235e0f786f28df3)) (q (w 0xd3c32e8bd90f0d 0x1e043bf8589074a 0xdc0be87631352 0x235c00a8009127a) (w 0x1e1437c829d0446 0x2e3c19a82cf05e6 0xa9c0f787710662 0x1aec254867c802b)))) (q (q (q (w 0x71a0bec37f0186 0x1b741b282a786f2 0x3ec0808093144e 0x64237cc18f0322) (w 0xce419e837b1e3e 0x64c1d283a30202 0xd941bc86d88f03 0x3e9a3c2c18b1e06)) (q (w 0x1e140c783271de6 0x24c04c8785944e 0xe943c0837b067a 0x98429847818746) (w 0x3ec3c086f90382 0xd6c1d041c1831e 0x1be61068213064a 0x2c0b28acf1a89))) (q (q (w 0x10e021813891af 0x191414b821b1261 0x43c44348f7849a 0x4dc2068a1e910f) (w 0x2c409b49a98266 0x102c03b49af8272 0xbd461385f3079a 0x19146ad407785ce)) (q (w 0x287e1798d5093ab 0x279400a846101b5 0xb9c7b8824517be 0x27143668a1f1bbe) (w 0x3fec4fe8192802b 0x5600a8bdc848b 0x23024fecff71169 0x147c3d2499b9336))))) (q (q (q (q (w 0x147e45888a11182 0x1ac2450cf6700a1 0x12ae70a84990956 0xb9c25585fb0a7d) (w 0x45c45082f505e6 0x12ae00a8a1f021e 0x1b0a2fdc4f90ec5 0x14fc2a08a050c12)) (q (w 0xdcc30b85448c13 0x12663048e4b0932 0x14436085331769 0x1b247af86c680a3) (w 0x14624c836b00a2 0x159c58a84410d91 0x34f42cb85cb0bce 0x271436784ab00a2))) (q (q (w 0x2419682f305ea 0x5401b8117021e 0x371c2654051943e 0x2ef45c644418b0a) (w 0x45c07782f305ea 0x1445368931002a 0x14650f8ddf065a 0x231c44d82911185)) (q (w 0x191c06d851f08ba 0x3adc53689310d9e 0x43c6ef832d01de 0x14400a8a1f022e) (w 0x34041d4401585ea 0x22dc65d88b280a3 0x1f3465d87c8821f 0x22c2087c10f028e)))) (q (q (q (w 0x63c08787c7028e 0xa4681988c4821f 0x3c00181671085 0x19cc0874499802a) (w 0x12ae11186af021f 0x1dc087c10f1841 0x26ac1498f730956 0x92c19680ef059e)) (q (w 0x29fc17a8499002a 0x3f2c2ca449981de 0x36c45288e5709c2 0x271400a832d05ea) (w 0x54001811b0932 0x12bc24d411b85e6 0x46e08d8a6c8933 0x59c2328647021d))) (q (q (w 0xbd416788430d9e 0x46c007800301de 0xcb43798db10496 0x1da087ca6d002a) (w 0x2c4c4d582930446 0xcb417382f5184e 0x43a08dc0150496 0x29b408d80151ee6)) (q (w 0x61c01180ea802b 0x46e12889c2821f 0x173a00aceb70029 0x11963668d1b09c2) (w 0x12ae43588150745 0x126660584990d61 0x944257c9ed06e5 0x1cc05d451f8d9a)))))) (q (q (q (q (q (w 0xcd47318f3e8c13 0x226a30bc01505ea 0x1b0646388ab0dc6 0x38dc09f8ffb1c99) (w 0x75c1d48c2b14da 0x207460946e39b52 0x206c57c88131022 0x30443d98b75048a)) (q (w 0x38dc0778015033e 0x8c1d583a9204e 0xbd44bb87f31c3e 0xcd2122c6e305ce) (w 0x38dc10d8779163a 0xb9c7fd88bf1d02 0x623b1c3a90dc6 0x107c16182bf0efa))) (q (q (w 0x1b8c173876314da 0x93483340198752 0x1a6c64f8616857f 0x6637182450032) (w 0x9162e081ef1399 0x107e3f78ffb0fa5 0x2b341998997206e 0xcc44c982450032)) (q (w 0xdb41d442458032 0x91445f8ffb102e 0x2d5c01440198032 0x14ac44142458d9a) (w 0xcca1b6ca350cd6 0x117438945c185d6 0x186420983d28c2f 0x34446ae43d38d9a)))) (q (q (q (w 0xea4371c2c319ca 0x1df64e289cc8ec7 0x1ece10d8bd71b59 0x1f2604e8fcd108d) (w 0x29b43e48c0f190d 0x3bc4bd83328f93 0xb1e16383a88f9b 0x3fec46287c91d02)) (q (w 0x321c00c876314da 0x1d8c5368ffb118a 0x230c6c287c08f93 0x1f4e4e488471156) (w 0xcc41d481dd1d69 0x1f243b18a6d0626 0x23ec4fe87ca9023 0x205e2a6827a9027))) (q (q (w 0x4b240dc2bd14d9 0x234536876d0c8e 0x178a40ec085013a 0x329c693488387fe) (w 0x7f43238d1b0006 0x341c0f78c189143 0x1f363e6818e916f 0x22fe1d5819b207d)) (q (w 0x647028a9b15f5 0x1da4bbc3a905ce 0xea480f8e0d1422 0xcc400a833492f7) (w 0xe401b8a2a9387 0x6dc1df8a40806f 0x250481b89fd8366 0x219c65d886c940b))))) (q (q (q (q (w 0x68405f486d90d2 0xf343478f2e9423 0x287e27b85848d1f 0x28ee1e6848918e1) (w 0x2e4a528c56b2085 0x270a53fc3d7173a 0xfc0d04ac583ea 0x40f2566c0bb0172)) (q (w 0x2741414acf8b4a 0x2bee730802295f3 0x28ba58ec2a91a3d 0x1a0c3354a2f8afe) (w 0xdb6122836c96af 0x316a362c0050d89 0x3c4784bd98c8e 0x28160678a0491e3))) (q (q (w 0x3182347c3d50d1d 0x330c63b4be78c8e 0x15562aa8d84981f 0xafa4a6c3cb1299) (w 0xf5451d415782ae 0x28ee6618a90857f 0x3692548cfed173d 0x144c5af4b9f9986)) (q (w 0x29de1e68a7696bf 0x2e420edc1db16e1 0x38474b4b718356 0x2c462cd8b109723) (w 0x1eaa44fc00f113d 0xedc23f47ab876e 0x11fe2978a50876f 0x46a297c1ab1659)))) (q (q (q (w 0x136435a411b96ea 0x17a40fb83350b96 0x934322829689b3 0x29461e4868e8b97) (w 0x2532596c69b0159 0x15fc15f494d879e 0x29de1e48a76857f 0x240a44fc00b113d)) (q (w 0xaf46f449038afe 0x224e089889296eb 0x281a610c5131c59 0x59c5cb4a07810a) (w 0x309e0d1813c972f 0x1dca259c1050965 0x2a841c58053003a 0xe845f78a711d32))) (q (q (w 0x316e14e8efe9857 0x62416080e717bd 0x4d205ac197016a 0x5e4630c07b1242) (w 0xfc1b78371016a 0x2743bb8a6d032e 0x21e40c88ac9010a 0xe1c64040b58222)) (q (w 0x22fc7bd87c082f3 0x29b47fd88470f92 0x95612a80190ec6 0x21404e88df14d9) (w 0x236c01486c28f93 0x322d2c5a70b4a 0x1b0e3668dd51bae 0x321a45fc1dd1385)))))))) (q (q (q (q (q (q (q (w 0x1ecc12a48dba006 0x7bc53647b383a2 0x31de791825491bf 0x1eca3bec77d04a9) (w 0x3cec3e047b398ee 0x1df46d48dda98ef 0x9545eb87b31e8e 0x1de4482808e97af)) (q (w 0x179c7978fe6811f 0x1a6c64f86911752 0x21f41d48bd704aa 0x1d8c5368ffb108e) (w 0x1a4446d877c8d23 0x1d8c5368ffb118a 0x1b02348c3a90f66 0x151c09f89411ff6))) (q (q (w 0x59c3be826f0d92 0xa344bb8bdf06e6 0x1a6c64f80190d9e 0xea412a89c30436) (w 0x13ac801876b0d22 0x9bc3648aeb0b8a 0x544a083730efa 0xa344bb8bdf06de)) (q (w 0x1a6c64f80190d9e 0x9541d489c30436 0x31ac100841f0d22 0x1b3c146897717be) (w 0x86c34d8c9f0032 0x1a441d482551386 0x46c299843e883f 0x1b2420f8649176a)))) (q (q (q (w 0x1df41b9894104de 0x1b3c146897717be 0x1a444e180190436 0x95434d8c9f0752) (w 0x1f045f9808e8033 0x35c45e988470292 0x232c46281d5039e 0x77400c8a6d1ff6)) (q (w 0xb9479f411b84aa 0x6412a869b152a 0x3fba08dc11b1f92 0x1b3c19985930c26) (w 0x1fbc17b8a9903c2 0x20440e881f51ae2 0x7d612a8d6f0032 0x23c0cd8ad50f81))) (q (q (w 0x1dc047c8470756 0x22ac0fa8a95059e 0x231412a81dd0236 0x645368ffb1196) (w 0x31da03bca6d1eca 0x270c167884715aa 0x232c46282550662 0x46e00c8a6d1ff6)) (q (w 0x231416782f3011d 0x645368ffb1196 0x8043f78eb903ba 0x29b47fd80770236) (w 0xaec6ac40778ec6 0x95400c897a811f 0x1f0200ccd611a22 0xeac077819b14c2))))) (q (q (q (q (w 0xea20fac847066a 0x29b47fd81f514fa 0xc6b080190ec6 0x1b8c832401980ee) (w 0x3aca03bc0190236 0xa740fe8a6d03ba 0x6600c80770752 0x204a03bc6851db5)) (q (w 0x32d43e9811b88ba 0x15fc73a8bbe83eb 0xa364f888f684ab 0x9bc72d89fb0fe5) (w 0x93c4f889a51a0a 0x2b040da81fd03e6 0x124c26d866d1eda 0x375c1228a4b0b22))) (q (q (w 0xaee16286cd0afe 0x37ba146c28d1a91 0x3b1c24981cd049e 0x754346868b1672) (w 0x3db4366857f1bae 0x3b0468142e58b22 0x90c0ab8d2b055a 0x107e2c886c3127e)) (q (w 0x29a299c51f1a91 0x396c14b45c58c82 0x2052324c9f10c27 0xe8c73a868d9b5e) (w 0x295c303880d013a 0x8c53680191606 0x147c20f818705f6 0x9bc00589f113da)))) (q (q (q (w 0x1904754842b039e 0xf34122892d1612 0x2d0c5fe8add07aa 0x29c245866b097a) (w 0x107e36683d10afe 0xfcc14b8bdd09cd 0x9ac032800313e2 0x122c5a1864104de)) (q (w 0x1b341e8857f014e 0x107e62b83cd083e 0x10ae3ce80f51055 0x12be36684af00c9) (w 0x24043d789e91075 0x27a441546419196 0x1a462a6879d1172 0x1b063cf87fb1191))) (q (q (w 0x1a4634886e3905a 0x444273802d0271 0x1bcc77e8d0c8ed7 0x6d43bec24b0d9a) (w 0x1dae5c880230ed6 0x1b8a320c6910c81 0x31fc3b586411ea2 0x19cc5fe82cf0792)) (q (w 0x15fc245866b097a 0xf3456e8b911686 0xdfc77d469198ae 0x232c455884710c2) (w 0x3f0c486885e8ed7 0x243443847b38f3a 0x1ecc2a687af1f6e 0x278a3d9cf5115a6)))))) (q (q (q (q (q (w 0xfcc01980390006 0x1ecc011811309ce 0x1a4400c82f50ed6 0x2ff462b83cd0d9a) (w 0x19ac3398add059e 0x2d0c2bf841f0916 0x7f45a48de68d23 0x8c5fe86cd0226)) (q (w 0x26bc05147b38d22 0x12b43e847d393c6 0x225440488e110ae 0x26b45be47fb9176) (w 0x366c408c7fb16fe 0x65c4e4900f11b7 0x7cc09c81370096 0x31fc00580d90fa6))) (q (q (w 0x1b340118f6d0f66 0x2b741678c57079a 0x122c33584bd17fa 0x1a445a1857f083e) (w 0x19063208f508f67 0x2ff456e87d3859e 0x15fc245866b0ce6 0x62247bc7b31686)) (q (w 0x5b60b8816d00ba 0x29b4482c09d04a9 0x7f42328c90921b 0x3d5c42b44659eda) (w 0x3d5c7e149779176 0x119453685851e2e 0x23dc3d9869117fa 0x1e7465b884492f7)))) (q (q (q (w 0x25de58189770a9a 0x2b4c4bb846514d9 0x15fc3d988f712f6 0x11963488bfd1686) (w 0x19ac3398bfd0fa5 0x119400c8b430afe 0x12a3d9c48b15ba 0x1f4e09c8137033a)) (q (w 0x1ecc0118d5719c9 0x6640c1446588ca 0x228c36081490f82 0x211c00c8c7f105a) (w 0x21841bf83648333 0x22ac42381530332 0xb3c12284651196 0x19ac25e8bfd15ba))) (q (q (w 0x6665a1857f0916 0x3db457490450f81 0x22ac41686c10046 0xb3c1e488cb1186) (w 0x1a442bf841f17fa 0x2d0c56e819905ea 0x352c0968ce4883f 0x1bcc68681f30516)) (q (w 0x255412582f50d9a 0x2ff41e483d51eda 0x2d0c56e81990d22 0x8c320428b883e) (w 0x66417a841f0516 0x2ff433582cf0ce6 0x15fc2458b4315ba 0xa2e4e48f508333))))) (q (q (q (q (w 0x173c10181f31fea 0x3b1c55c895509b6 0x3d8c0cc857f0d9a 0x26cc2fa43c985ea) (w 0xf560f98be70446 0x139a20fc6cd16d5 0xf5c33383eb181a 0x3d8c12286cd0d8e)) (q (w 0x14245788c3688cb 0x17d466b88388beb 0x153c82287ce8c83 0x190453685f51172) (w 0x136c33586731b4e 0x1b3423283cb125a 0xbd408c8f630afe 0x3d441e4819905f2))) (q (q (w 0xefc1dd80e88793 0x4640cc83c9078a 0x139a074c2f905ea 0x3fb416283c98d56) (w 0x17d636683bf0776 0x3e421e4c3c90cd5 0x1b342e383c909a2 0x1a4617c82f50232)) (q (w 0x1a4426d8b570235 0x25541eb8ff5083e 0x3a45e08b370bea 0x6642bf86cd0232) (w 0x3a617c82f51ec6 0x309a20fc04b0bf1 0x3fd451483170096 0x1fcc0118da90d9a)))) (q (q (q (w 0x2cdc17c866b1a12 0x3d8c5e085130d9a 0x26dc20f45f581d2 0x255466d8ff51452) (w 0x1fcc2fa83bf09ba 0x1b345e08b370a26 0x3a40118f630332 0x1b241378d0e883f)) (q (w 0x26dc0d18cbd1572 0x3c7fa8a2919b6 0x8c0cc82450d9a 0x344c4aa45f58fe6) (w 0x3a47b186cd0bea 0x3a401183d5083e 0x88c63440e98d9a 0x28a46ae43d597ce))) (q (q (w 0x8c12583d50fe6 0x3a43f78f630d9a 0x26e40c7441f85f2 0x1fbc7b1857f1fea) (w 0x107c3cf80f505f2 0x17d607482f5105a 0x17d45e08a8b1191 0x20b420f879f01ea)) (q (w 0x3a617a82cf01d2 0x6443da813f1ef1 0x335c415881d18da 0x107e17a82450afe) (w 0x61a2fac26918c5 0x1e2a2fac5f517b6 0x1e7404e85f518da 0x6640758245083e))))))) (q (w 0x3d8c0fc87f305f2 0x29b436683ef0b9e 0x15fc0748f6d0046 0xdc409f87fe81d3) (w 0x1b220fccf9d1a66 0x11c40fc441f9c16 0xfcc6710afe 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1121499123834839191),(12,1581239),(17,14966702233),(19,60452784991338113027678348),(20,133605495619799),(27,1094484123408851079),(30,8523413698179507732623),(33,7969898747490334834823),(34,532377692803698938757622718514),(40,68915929924028158407205010),(47,990911227583766667),(50,8670987650769452613770),(55,61057026490673648194666635),(59,75264598429080764441837767),(64,119859250946183),(69,8043618171439626534959),(71,878308042290372783),(82,532372856547274895651708911754),(83,8781713157805590659276),(86,9150621010532305518689),(87,8781708621217057087630),(90,310374076823877628201909177634055437107226),(91,71032767692543465094471831),(97,563009333223759931),(103,133603213631627),(104,990879889489027212),(109,102816619552880),(116,601708682897710300679485423795),(132,118477903405421912725274630),(135,4523522099311318123015731510657164),(141,1135035763588825185),(142,58034933298061260633522316),(145,563016481593196636),(146,117270269065080568549752849),(147,9298140877039728304144),(149,297140974715045566830390820916),(150,8781492448434943303822),(151,123313975794438577060413468),(152,4462667431979057076604786407776396),(161,3221610538),(164,1094443435035156509),(170,122407096840672632358789126),(171,8670987650767372279981),(172,1825580289944514897476308764278790),(175,842259452384034928),(180,102265051635847),(182,66498963696978243997565074),(183,999919526887243932),(187,8412557571358933221526),(188,563013732276854829),(190,921065172587917929112461074484),(204,8966135555948604465332),(211,544997681681326127),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(224,2170465435548260177530916606066714),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,873797843311214726),(237,71939498793112199188775054),(240,1094498968963309715),(245,10847144907794660253702),(246,10847144912192706764806),(250,70730277996745670115303580),(252,601709589592075011651366436961),(257,71939609680754869359984774),(258,1035927981531660455),(259,1035923583082487942),(260,1035927981128999046),(264,891353100192596835057327996998),(266,14315123814493300736017),(284,163425616307353245215308726278),(285,1058442681200550027),(286,10994736881380184383498),(290,133605629862103),(297,837765199746654346),(298,8634080647422957289486),(299,1053944578930204810),(315,873801144329453714),(316,130845172359183),(317,436899747497435195),(324,1071953479747092526),(325,9298276025714439553121),(326,71939757254718454488228009),(327,8043343429320221483095),(328,117657945636953),(339,1000285777286429109445917474850),(342,73450914551757489952866442),(344,67103500542408130997485714),(346,12953411631),(349,73753441172585123491274927),(351,9335038907827223019674),(354,16376553667),(355,12953395345),(356,58034859583146957879754892),(357,99517682008208),(368,1338782651207984607975840436797446),(369,11289920813158069854226),(370,5030644245775778653231108641431727),(381,837769598330101906),(382,1089973376620331187),(383,1089971177462849682),(384,1089973376486105234),(390,2454458797984320715433082366599212),(395,134702188167317),(424,118210050842771),(425,10201473048),(426,1425423),(431,8154384206473894936712),(438,1099011914909606109),(449,562982392705753130),(452,1917034),(459,2515266397298923014271456770277404),(467,837753097467387918),(470,8670843515787280916536),(472,4612231007314721120316),(473,968374535333167216),(474,8671014676765061988487),(475,2332724718724998253256490438705158),(476,29922832695026112912244742),(481,282280555275775397087943393298),(483,69520097636370898410143791),(484,616567590404861635698158518422),(489,584378731273534541975605698589),(490,1040455770481967273),(493,9187523501482006995110),(500,14462706768234112671750),(504,117661167575174),(505,126457260597382),(512,837769592356388891),(514,905332936777318548),(516,2312442299146564760276648040136722),(527,1139531664554606765),(528,12175328519691929477130),(533,981884784526180375),(534,128656552321162),(535,128657491845258),(538,58830449516621),(542,8781442908838840901771),(543,121510666264714),(544,67103463356123878815096854),(546,282270278373146871828672798730),(547,7158178969948368552070),(562,2821381868102095566561590508911888125845201046),(563,9150449853946866901047),(565,119859250593819),(566,1135043455740772441),(569,2028466291749516060052333485178886),(574,8634058113479888044090),(575,626470808303199817704183914646),(577,12470404365078758055954),(578,12470512451469814947858),(579,12470512453668838203410),(587,121510397894811),(588,1121529362753675410),(589,1089990970819895442),(590,599232500440088165882096926854),(597,1135012669683531824),(598,247617327702812483153803100189),(599,8670987650769452753066),(601,56630687973431),(603,481917599077490714),(607,9335146994218279608473),(617,71939572589096243238879400),(620,1121523315976364201),(639,517946396431958042),(650,100615717068947),(652,1116998272919207993),(655,1058470172212813963),(656,981902378725490711),(663,20605305834445075151186452002658992134),(664,17780452848009836217045239751548026898),(665,8670987650769452753071),(669,508942495175229478),(682,563008783400787997),(684,16616688715104353277841031299877453839),(686,123314123386407213708361757),(687,1134992875521319005),(688,119859250954262),(690,2515266406971510306941989988876316),(691,9335079443522806939842),(698,8670987648018593210524),(699,123314123386405014953541657),(700,2028448957264014187373290934427663),(701,133603213631642),(709,194620672491619),(710,194621209362531),(711,194621209395299),(713,15705358563),(714,16242229475),(715,16242262243),(722,1139536614437609586),(725,7718191139),(731,9187577554025263595719),(735,8523269560994420498492),(736,133602945179798),(738,76171108344370895630467244),(741,1058448728581857422),(752,13282160193960348811304),(753,297137347494716231541116469282),(754,7301964596777753263759890567290920),(757,1121515066753458342),(758,1094492919233421465),(759,136355080093896),(760,136355080093873),(761,128108541313192),(765,5608458770086332391440),(766,102816619380883),(769,59380809293866),(771,58034933374622454298820744),(772,6494033124651959435403),(773,8597218688323166732438),(776,15906463915),(777,76171108344370892744507534),(778,8744747577974642131092),(779,136353803935833),(791,284756435575738605669514952710),(792,13429788191944845393964),(793,13429788193594314162220),(798,138554371817644),(799,130307833036972),(800,9150404779470303387673),(804,76171108344370892744507531),(808,544997683224911928),(812,4612203982967640916019),(829,7516946520),(830,13724918087124272185396),(831,112434676561689027270869044),(832,112434676557185976996626482),(836,1139544310817661106),(838,9297996768446574469178),(839,1139547609620979906),(841,15053106169082507141186),(842,1425563),(843,76171366630310925731004551),(844,1135043461982617780),(857,136904768684149),(865,8670974137219241312424),(866,1035948325248360595),(872,14351864145614343323654),(873,563016481592983602),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,2312442301262406305528384630046738),(878,14942159955973048975366),(879,15089733908562725388294),(880,15089887040847405711394),(881,1116992773347344434),(882,468430991934283823),(883,56631426211878),(884,2271877479334687806636249575604240),(885,14647165183078376472610),(886,14794739135668052885538),(887,3187043),(888,3186983),(890,3186987),(892,2398342472200115019817),(893,3219821),(897,139104932790485),(898,282280554095039643588122443794),(901,73148646198845033249505318),(902,9150404801458388541468),(903,66524815892497),(905,136353804058713),(907,2515266397298923009767857142906908),(909,3350845),(910,1103507265045233832),(911,123314123386405015691821122),(912,14647165200672710262850),(913,14942313105852063088706),(914,15052993570294320398402),(915,901257829432717505183217172523),(916,1035927977369919527),(919,3187027),(922,7564079388915934544008),(924,873798942822842502),(925,139101979648157),(926,282281160218219465731658104847),(933,9298276025714171052129),(935,2535588436399407120580972233949250),(937,80273610948720),(942,702641815480746012),(943,1116972981198831736),(944,1053922586415644778),(945,1581231),(946,85771571437596),(948,16040878255),(949,9298140903433980084274),(953,282270278373146871828672757766),(954,623992507273486405268461592624),(958,569519822843897415827014639750),(960,30225580753349874091950114),(962,136123914217843328727649065152279419633670),(967,684627416971264024),(972,12953321521),(973,117659959230487),(977,810742502202212376),(981,2028471242300489109506482273075206),(990,409875400350056518),(994,1117010367815032890),(996,1071985915743019023),(998,100609340956698),(1001,534850550383464911527149207686),(1003,819735405792378934),(1005,837749804301860922),(1007,8412557571358463312011),(1009,74055450753084659509764157),(1010,37783396497502685851615297),(1011,11677687867),(1013,981864992377716826),(1015,80273610948704),(1017,1026919683100868776),(1019,30790016974873),(1021,76170370253893076291166300),(1023,58829979664410),(1024,1058470171944280203),(1025,58829979664443),(1027,35738087784477),(1029,1135006073687965820),(1030,105562780344367),(1031,67103315912804819283296390),(1032,623987673119892079327966888001),(1033,1135035763588825200),(1034,1134992875521056829),(1035,563003285842878523),(1036,8412710713539151020189),(1037,97318390079534),(1039,999917324843294803),(1042,10469777436),(1044,256731570193645609),(1048,819754099772031030),(1057,7158178974346683564166),(1061,837768498281513018),(1065,7158178974345274146950),(1069,1116999922856960055),(1074,864790096045736000),(1078,73148646198845036336513074),(1081,133605092679827),(1082,9335174016363987919017),(1088,58830046847058),(1089,36271648864092855810228258),(1090,579393721486876025016562384936),(1091,824242854582894678),(1094,30225580753343826241011726),(1095,2454431560583041301546289728946210),(1097,9187514494831434252441),(1100,6494042131851751071879),(1103,73451025178174335816687755),(1104,69823804974938738677637293),(1105,133605830647955),(1107,517972787932651562),(1108,1135024762164027481),(1111,981883686357368922),(1115,4827792910523117849955081175556268),(1119,136901748514855),(1127,15772401710),(1129,1053941280395296874),(1131,1053964373293752467),(1133,5111746641952148061280255322366044),(1135,100616656707630),(1137,1089973376687399081),(1140,5792966772361025167496),(1144,1071953480082743435),(1150,11419275138694105665279225301307527153371190722594),(1151,1094498968694833299),(1153,601708682971479263127449272524),(1154,8634080647422957289519),(1155,16643981425),(1156,2031736),(1157,97318524526689),(1158,8634080647422957437084),(1159,1117019159009239136),(1160,122105197422659253173608482),(1161,69518842983037269615321177),(1162,136349643309145),(1163,6107389974),(1164,1117012566838542358),(1165,12550815771),(1166,102261024579611),(1167,1094503917638443206),(1168,8412692696941886718105),(1169,544999334170386520),(1170,1035947773545725979),(1171,9335110969819709972653),(1172,2028448957264014187371642338213922),(1173,1094503914618134703),(1175,584376615431939790232647909516),(1176,1058448728514674830),(1177,463901001410535466),(1178,139104060399773),(1179,5792971277609987088524),(1180,6107389969),(1181,100617059221639),(1182,100617059246215),(1183,9150625516330956480680),(1184,133603213631658),(1185,62126769504303),(1186,981870488190722141),(1187,864776897878794299),(1188,100617260572819),(1189,6752310054181652938822),(1190,999917328266371207),(1191,6107389966),(1192,761200153763561526),(1193,481917598943272974),(1194,8965991420966902775942),(1195,544971292731129894),(1196,562985691509096496),(1197,589328073173028348253332357271),(1198,4464630041924447559718),(1199,12483043386),(1200,12550815758),(1201,3691192334),(1202,98967590600816),(1203,68723839295544),(1204,725165861937872960),(1205,2028478672963555933725056765018140),(1206,1044962122311065775),(1207,136904768675993),(1208,1139547611231568050),(1209,2176963522319282823190),(1210,1134987379708313724),(1212,122060556427459),(1214,4243192539750297198647),(1215,8781713157805120503947),(1216,8781442908839042203787),(1217,1040432131183337622),(1218,626466576841461225469628711106),(1219,1117010367546597430),(1220,136905573982361),(1221,1121529912374952103),(1222,1116998272918749241),(1223,14315123807345938333762),(1224,139104933011672),(1225,106115422896301),(1226,589317493596317651456383828107),(1227,12550815883),(1228,6899852479376994861102),(1229,1053968764360220768),(1230,8781708627814328426662),(1231,122060220686486),(1232,9335110967619747274927),(1233,1139547611231699122),(1234,1094504467595583658),(1235,1139547611231748312),(1236,564567458592812481988309205140),(1237,1040432130981970062),(1238,1134992872366907451),(1239,7969682573058819367055),(1240,8486340029205837258813),(1241,130857387450534),(1242,544997684231585830),(1243,116560246309013),(1244,119857237196827),(1245,16309330130),(1246,8781492448984833335435),(1247,76171108344353298612043910),(1248,1035930179346415643),(1249,136901748514982),(1250,2040037),(1251,102816619372691),(1252,138553096110173),(1253,33853022344527157685223464),(1254,1026921332435419304),(1255,8486484158686758821927),(1256,8191340775256492564627),(1257,1053945129088696492),(1258,1058470170803527855),(1259,2170465435547780508135207559380998),(1260,544998782736703544),(1261,544999333096259609),(1262,481917598876090382),(1263,9150639008432972570679),(1264,100616455241779),(1265,71939720181062681064751242),(1266,8781474434036165386382),(1267,563016481593065532),(1268,544999333096251417),(1269,463924642386993199),(1270,1071985919098314891),(1271,786449),(1272,1071985919098216587),(1273,66524816007216),(1274,544997684231733304),(1275,16980344949),(1276,1117027414004408500),(1277,139102986346675),(1278,73449143448125039587704966),(1279,1139477232688496696),(1280,8966117539901095764115),(1281,517946946456313882),(1282,1094477526070386822),(1283,8781438401940410212367),(1284,463901551636135983),(1285,122060489121946),(1286,136905573965977),(1287,9003105606937009897652),(1288,58034933298061260633505928),(1289,4612194984015730008111),(1290,563012083009683516),(1291,1026919682631098536),(1292,1094495120404332698),(1293,7084252354570109820987),(1294,999917328870465671),(1295,66526963794007),(1296,105562780868672),(1297,1035927977369919530),(1298,8634112159971199967296),(1299,2028404386284037923462673126735878),(1300,8781492448434943303819),(1301,1094477526070509718),(1302,1094477526070542490),(1303,1094495670428688586),(1304,8966117539351138853014),(1305,9335110969269954388122),(1306,133605831188693),(1307,8966135555399117086874),(1308,999917328870744214),(1309,8486502191785355919560),(1310,999919527894032538),(1311,5838684185),(1312,1094498968359362743),(1313,100617461899411),(1314,563016481593032760),(1315,563003285842837578),(1316,247615514018863101733507317766),(1318,8966171584196203208917),(1319,68723839270941),(1320,139104932815061),(1321,34760565358550211042435099),(1322,563012083009732682),(1324,12953297049),(1325,50583642390587),(1326,58830449500202),(1327,134702725243050),(1328,3959660566),(1329,68916704768357243251392650),(1330,563003285842771994),(1331,385050),(1332,9335124487216131956941),(1333,1099011914909311159),(1334,1425454),(1335,180241),(1336,5838921754),(1337,9335052420824926757018),(1338,15052993577441682882626),(1339,1035949974918717653),(1340,1425430),(1341,14831853656),(1343,5050884559070496112407118083448967),(1344,56630755123222),(1345,68725987016733),(1346,100616656593031),(1347,48384350666807),(1348,73450914385104509913620614),(1350,544983387359035417),(1351,999917878962176135),(1352,8781695141208057913558),(1353,623996742240588306150480822446),(1355,544997684231815238),(1356,14161469587),(1357,15772475614),(1358,136904701575337),(1359,1121529913046130869),(1360,47832514355250),(1361,8781695141208057888968),(1362,626472924476817990714052501698),(1363,481935191867539503),(1364,8966158069546815512711),(1365,75264635106374136964137102),(1366,128108541313191),(1367,134698563764284),(1368,1121529911972389045),(1369,58034933280043013631991944),(1370,8670969634721743126733),(1371,8966122040751407194295),(1372,9298276039463033012434),(1373,139104933011692),(1374,68725987041368),(1375,14563418204),(1377,972895731106496535),(1378,1121499123834757255),(1379,1837530777085706306),(1380,213009),(1381,35737819283481),(1382,58034933298057412141482119),(1383,130304208887976),(1384,133603213615131),(1386,68723436568605),(1387,35738087735325),(1388,56630755123282),(1389,8080547703228344787078),(1391,8781690634857772146863),(1392,15089828501748159987722),(1393,123617277192009961460531234),(1394,76170960693838416429187131),(1395,2028456387322249135360833805762570),(1396,68726658129949),(1398,12507189738243388162054),(1399,73448811145479500027363354),(1400,544999332492271641),(1401,1171482),(1402,145657470096019569166547312004427082432546),(1403,12282150963),(1404,3154460710),(1405,1040454121751462041),(1406,999920078252826651),(1407,1117010362849042524),(1408,8523395679382683443335),(1409,105565397712943),(1410,3691200537),(1411,9298230999068712870090),(1413,999917878962077719),(1414,71938244396500788295458962),(1415,134697892724818),(1416,277330306866150144393750085666),(1417,1237135),(1418,76473745596115677668245698),(1419,10402586679),(1420,1004420377198420115),(1421,1121515062860415036),(1422,8633913931764177690667),(1423,47832715681821),(1424,999917328870269063),(1425,517963990765748250),(1426,307042983687456028022492430370),(1427,50033282596923),(1428,73450471757835527735664806),(1429,563013732679901276),(1430,8486502173637977514081),(1431,110016861793428818826592332),(1432,277331515939561726010775109666),(1433,15089733908562725429258),(1434,1121515067021893786),(1435,9187550532427432255689),(1437,48384350699527),(1438,1121529913046163637),(1439,1094503917571096749),(1440,2515318406800869481699318296150082),(1442,1139531660124684344),(1443,8965680623108684783675),(1444,127005875314838),(1445,102158438020457321854566470),(1446,76473745596113478644940969),(1447,106114684526737),(1448,614426),(1449,999917878961684551),(1450,73450656243292862095245459),(1451,1139547611231699154),(1452,4612231017211802509404),(1453,8966104026352293486731),(1454,15089733908562725429254),(1455,75263565325826098019377288),(1456,76171514204267911507796148),(1457,1071983720075436198),(1458,9335146996966924705946),(1459,48384350273551),(1460,120409074057373),(1462,8523395679932774531207),(1463,68916704772860842610278535),(1464,262473513392659557448776220682),(1465,102815746990219),(1466,8781438404139030814862),(1467,63475173277808086433841299),(1468,128108541304966),(1469,68723839295536),(1471,4612231007314788229180),(1472,1135037963753251003),(1473,129205167038618),(1474,999917878961135639),(1475,134704335314994),(1476,8929282590301354418349),(1477,999920078253408331),(1478,599233709365912283561411625098),(1479,133603213631654),(1480,8486475169636828995731),(1481,8191327264457543311495),(1482,9187519002281500024982),(1483,986391134678147211),(1484,136905573015644),(1485,63227757641747),(1486,9187505488733838868674),(1487,8597218688323234226386),(1488,9187505488733100589209),(1489,1094498968694874259),(1490,139103993299117),(1491,8966117539901095518355),(1492,139104932921525),(1493,139104932823221),(1494,505132735110880798464608911496),(1495,139103993299149),(1496,1139540463063883979),(1497,1089973926376087722),(1498,1090000867967975594),(1499,247606446115881703097323814922),(1500,824241198402494478),(1501,102816619602074),(1502,1269782),(1503,1053962172055650362),(1504,9187519004481060266153),(1505,136905506881717),(1506,837732760126152755),(1507,626472924476854024459007885506),(1508,9335151446134149144624),(1509,68727597441077),(1510,1121529911972421813),(1511,53199119357155448965939336),(1512,9150233614644098236432),(1514,59927343505434),(1516,1040428282691068039),(1517,1269774),(1518,1425559),(1519,1026919682966642856),(1520,1049464069583937707),(1521,68916963058801972490772634),(1522,9335169523761758757043),(1524,517946396431925270),(1525,123616834470152191827386402),(1526,544992186337779753),(1527,5838921742),(1528,2312442300960211771139970346336296),(1529,12953297041),(1530,297140974714950986839901093940),(1531,20771621605574722358532351492748804162),(1532,8966117537701804040339),(1533,1121529913046376658),(1535,50033618018359),(1536,1094477525197996179),(1537,1099011913835520147),(1538,106114214731921),(1539,481939041164943371),(1540,1237018),(1541,1089990971155439762),(1543,8191327264457341853834),(1544,9335169527061232910508),(1545,517963990832963606),(1546,517963990832963654),(1547,8191345281055679102990),(1548,71939720181063231424790694),(1549,139104932790453),(1550,139104530170037),(1551,139104530301109),(1552,9187573043827760636039),(1553,1581105),(1554,8966176092743834116266),(1556,702614322790490168),(1557,282276625528906304456585830429),(1558,74962366992199753001402566),(1559,74960485185552973719994464),(1560,2150183023526277184971203076702218),(1561,102816082509963),(1562,1490998),(1563,12214607926),(1564,9150639029324364988472),(1565,136903627317353),(1566,1058448728716075162),(1567,1094503917571096746),(1568,80273610948721),(1569,864793393506287672),(1570,2535600816102142132265419658395682),(1571,66524816048153),(1572,15089733922307694616582),(1573,68725651284021),(1574,117269494144196338226946082),(1575,14942272563556993163270),(1576,7383104138712821802452667733532716),(1577,35738087759897),(1578,122105197422654854925770786),(1580,120409073991837),(1581,1071952929722081295),(1582,129205167055002),(1583,1094503917571219669),(1584,310373245569466249669661114908320040329352),(1585,12550750222),(1586,133603213394067),(1587,139102986313901),(1589,12550750355),(1590,6107144206),(1591,8006855301971831169081),(1592,626466576841461225469494444186),(1593,4243233079294842822703),(1594,1103514961828012178),(1596,9297667978737956421706),(1597,69823878784448976383066262),(1598,873796744135131270),(1599,8966135548799832473746),(1601,8486502191235264069766),(1602,8634076146574324023435),(1604,1094498968963571890),(1605,1094498968963571893),(1606,8228121655819296432297),(1607,73450582456316567458594962),(1608,127005875363990),(1609,71938244391981243870298246),(1610,138554371711148),(1611,133603750527158),(1612,68916999835184433292689550),(1613,1071953480082612263),(1614,1139544860774793372),(1616,517946396499173414),(1617,508942495712141337),(1618,1049460773398061206),(1620,563016481593163832),(1621,9187577560622870315190),(1623,9150620990736599302200),(1624,1089992620221554834),(1625,1035927976296177703),(1626,139102986543277),(1627,563016478237351961),(1628,139104597393589),(1629,522480785875066930),(1631,1139544861110395091),(1632,1071985919098724522),(1634,12885827648),(1635,463901001343385614),(1636,1572928),(1637,9664594017),(1638,1179760),(1639,105562780327978),(1640,100065759461390),(1641,1179761),(1642,385046),(1643,3691372569),(1644,100065759461423),(1646,463901001410535438),(1647,12885696576),(1648,229),(1649,62126769537071),(1650,1179745),(1651,1597537),(1652,116561924391106),(1653,1753174),(1654,563013732679901244),(1655,15435874401),(1656,56630687907854),(1657,102265051283483),(1658,12483526683),(1659,1035889492785446926),(1660,14362091606),(1661,562985691509047338),(1662,9298028296398651228257),(1663,5132066197616877877689982276698306),(1664,564559297937638673671957897362),(1665,9298276039463032750258),(1667,71939498793112749145948328),(1669,102265051160603),(1671,8781523980229606236333),(1672,12953444497),(1673,9150657044280147460291),(1674,1139547061408858292),(1675,824256600088977543),(1676,9664462870),(1677,8781690634858845749382),(1678,8966189605742276296870),(1679,1053944574902657067),(1680,995415378779332754),(1681,139104597393580),(1682,139103925796981),(1683,71937949244090909535092874),(1684,1135026965348057102),(1685,1139539913509036205),(1686,102816082665626),(1687,9003105602539030462620),(1688,76473745663674070125265049),(1689,14630527066),(1690,9150287705671201398812),(1691,9150566928848098377817),(1692,1089987120515678387),(1694,131407344877615),(1695,73450730043779953600913542),(1696,20771215915288153484462613428554760226),(1697,13355270158),(1698,8634076146023963771018),(1699,20771499908638801226874592310742794274),(1700,8670987648018593210506),(1702,119856431898714),(1703,954879131560116373),(1704,9799024774),(1705,8486321992267675230262),(1706,102816216883354),(1707,106114617385105),(1710,1179744),(1711,1179664),(1712,144),(1713,67103352950441142543122578),(1714,8781442908838773792903),(1715,6494042137350181625991),(1716,15089733920108671377422),(1717,3959660558),(1718,8228121655819296432294),(1721,8670969634721742692491),(1723,1067475718978773158),(1725,544997684567400496),(1728,139104932954293),(1729,58830046847002),(1731,486447590205251631),(1732,1094503917571219657),(1733,1121523315976298665),(1734,136904701575369),(1735,981896331680506002),(1736,517972787932479526),(1737,1121518367436062921),(1738,136349643120727),(1740,599232500440074639142511083670),(1741,70730204092665337591070784),(1742,999917878961627271),(1743,136353804386393),(1745,119856431587350),(1747,10201341976),(1748,12953444525),(1749,1071953480082833547),(1751,12483174458),(1752,15772401839),(1753,7969961806681882173575),(1754,76472675432724834878128272),(1755,1071984816164249742),(1756,139103993290957),(1757,127557711364185),(1758,50583642456123),(1759,15503966383),(1760,4381461043096104420541146531512456),(1761,3691192337),(1764,517972787999858726),(1765,1053895645226123278),(1766,71939831077705953421156518),(1767,4929100957977402469016370397888576),(1768,57181517570086),(1771,130857656164570),(1772,8486502191231237406803),(1777,1121530459916198038),(1779,9150657044280012767398),(1781,2064508),(1782,1121523862846480534),(1783,9298230999068712468650),(1785,9150639029324163661929),(1787,71939498851661743459262606),(1788,50031738937369),(1789,1116991675178483832),(1790,128103306305670),(1791,1053962167089070139),(1792,6567734527056520831059),(1793,102816283811987),(1795,118209782366361),(1796,522480785270988887),(1799,124806650757288),(1800,8412557571359201657000),(1801,1026919682631073959),(1803,544992183451983894),(1804,1135040155125457008),(1807,12953444521),(1809,4464630041924447559750),(1810,544999334170386488),(1811,1058452577610760367),(1812,4929105909737559610537468450955402),(1813,1099011914909573335),(1814,1094495120471548039),(1815,15089733908563463725062),(1816,123615100178949695544115210),(1817,8191345281055143190685),(1818,12953264273),(1821,133603213631623),(1822,8412557571358731862166),(1823,8412557571358731853959),(1824,6174761019),(1825,68916963067816319242567830),(1831,106114214731873),(1837,9298230999068712509610),(1838,999919527893614667),(1839,118209782366355),(1842,589325654546643882297691291803),(1843,170161290386944800003175935223805742743586),(1844,517946396499173398),(1845,1094495120404078731),(1846,100617059377302),(1847,102816082665619),(1848,2028448957264014187373290934427658),(1849,873798944970449034),(1850,119857236893710),(1851,139104933011688),(1852,8486484121854260568154),(1853,119853948862539),(1854,1053895095537590298),(1855,8633913996085943459883),(1856,98967590600800),(1858,139104530284725),(1859,1035926881885814886),(1860,463901001410535441),(1862,130305751867434),(1864,8966144560948835467414),(1865,2028471242602572963435951522136070),(1866,4966629423),(1868,47832514355238),(1869,136123914136696357036982884273683326713862),(1870,32439284244505),(1871,8781447412438468468878),(1873,35738154885145),(1874,265742617134940179),(1875,90068884541281916531621932),(1876,16913375373),(1877,7932973744041330139274),(1878,1004423119869763607),(1879,1103488573884522677),(1880,702630267789516856),(1882,11878653990),(1883,1237039),(1885,16711983320),(1886,14942159963120948363279),(1887,102261024579598),(1889,52780920610863),(1890,106114617442449),(1891,138555110088899),(1892,1135043461982617653),(1895,8781442908838773768327),(1896,122408351372412926619615298),(1897,4929214851785857893864218459160721),(1898,19940793260981850140194676532354359330),(1899,1785946),(1900,123315045737123898500644930),(1902,127005875183751),(1903,837770148085809267),(1904,102816485163155),(1905,10847144907794660253719),(1906,123617129618052973334986786),(1907,102816284008587),(1908,626471715551038917278556504230),(1909,16912449649),(1910,138554169466976),(1911,981887535050621074),(1912,1269807),(1913,14351864159359312551942),(1914,1237006),(1915,563012083009732650),(1916,270248417060904986),(1920,10133921821),(1921,14351864157160289263626),(1922,106114617417873),(1923,62126769537041),(1924,292766415130648598),(1925,436899197137412125),(1926,10884029392041627942946),(1927,139102986281131),(1928,139104933011676),(1929,11878801468),(1930,3691102215),(1932,563012080190840879),(1933,69521204589670402100478086),(1934,2029367053930761338907),(1935,2028404386283927211470834052063238),(1936,2535548808413768866215935795871778),(1938,563013731606028348),(1939,481918149437308975),(1940,126451354099783),(1941,168799994745461830155495944966730982686754),(1942,67128468243458542767206983551720685602),(1943,9335151504965135564994),(1944,265738769448411174),(1945,950361788171845811),(1946,8965680623108684742715),(1947,73451025250240728497700998),(1948,1071985917487882413),(1950,4612203994514123972650),(1952,563012083009732699),(1953,1117012564556611674),(1954,9335174031210213556381),(1955,1139547610358915240),(1956,139104932937909),(1957,91816201084998),(1958,136904701452441),(1959,517972787932512298),(1960,136349643186268),(1961,123314861323729655803740198),(1962,19940691821695221934719340174572306466),(1963,6107389999),(1964,2028404388097315963414624241598479),(1965,8966135548799832473751),(1966,1053962166082437179),(1969,1094501718413795543),(1972,119857237327899),(1974,1040455773166362759),(1977,102816082534539),(1978,1139531659721982002),(1979,65289927079803932852248712),(1982,102808095744022),(1983,842257796472168470),(1984,16241279073),(1985,1026923531458674856),(1986,16643981409),(1987,58830382391325),(1988,11677655095),(1989,119854284103727),(1990,16912449633),(1991,960678044181140015910979174434),(1993,1425434),(1994,1117012566838542363),(1995,1135026965348057115),(1997,8965991420967171367046),(1998,15704342625),(1999,102816283992090),(2000,3154403342),(2002,15052993577442286780445),(2004,8780897904556331155471),(2005,136903694819497),(2006,66524816048183),(2007,102815948292142),(2008,79171280396347),(2009,222849156487367541195838472207),(2011,9298275989428407902297),(2012,1071952929924194439),(2013,2028481147634597923318648470061062),(2014,1116992773347090480),(2015,6107144214),(2016,1139532215182966941),(2018,1269777),(2019,12281315375),(2021,1121523314097250473),(2023,102265051283470),(2024,869293696008462448),(2025,1089998115900416169),(2026,481918149437284378),(2027,117657945514073),(2030,2250768515762013560846),(2033,8121000024),(2034,50031470288921),(2035,119853210361903),(2036,119859250462767),(2037,119857236893743),(2040,53332421484570),(2041,9150404801464227528795),(2042,8412557569709195894923),(2044,119857237680263),(2046,9298276039463033053394),(2047,8117436682278578372756),(2048,5050770654682537489074651494957070),(2050,563008783803703378),(2051,56628540203050),(2052,8486367065094702358570),(2054,1022435325195247754),(2055,9298276008122253246514),(2056,9298276038905625772088),(2057,20106885878558996460207921833785753618),(2059,73449401720558669792493702),(2061,74961592138866218084008086),(2062,1139547611231731879),(2069,76171477310781966064156722),(2073,963853890657984601),(2076,1135036311264428207),(2077,1022419930287661190),(2080,1053939631262097546),(2082,8965991420966634496134),(2083,1135035755535269979),(2084,100065759592495),(2086,1523770),(2088,100065759469615),(2089,12953395246),(2091,15503966254),(2093,7158178974346951868550),(2096,12953329817),(2097,98967590600848),(2098,127005875372207),(2099,1062978719843737770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574725 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b344f682470559 0x22ac3ff88c28beb 0xdc409f85f503f2 0x171c2e7821f1c26) (w 0x3a4338847109b6 0x3a67b1857f0d9a 0x174586826f0895 0x363c0b882030482)) (q (w 0x15346f5405d8102 0x268c699852503f3 0x112e22e846a8407 0x3a433884710406) (w 0x43c3e042038afe 0x18e41e984430486 0x14a2087cb3f184a 0x43c46183d39cf6))) (q (q (w 0x22ac42388cb02a6 0xf5c199805d0406 0x9142bf8b371346 0x11c41df80e90332) (w 0x87c709849309ba 0x136c2e78f630b8e 0xf4a02ec6cd0ce2 0x22ac42388c302a6)) (q (w 0x3e744018d32821f 0x15fc238810f12be 0x384c02e8d03174a 0x136c2e385cf043e) (w 0x3d8c12286cd0ce2 0x3fac045405d81d2 0x269413781870172 0x27b44f8824900c2)))) (q (q (q (w 0x2e40d2408b967e 0x24340c3818900c6 0x8c122826f04e2 0x3ad4139410f8032) (w 0x914087818700d2 0x774486807514da 0x6640758dfd0116 0x1fcc1df82010e72)) (q (w 0x8c5368f6303ee 0x124c17d85cf03fa 0x3a402e84db0b8e 0x22e366857f048a) (w 0x379c1968d1308c9 0x73c7b186cd0c76 0x43e12286830d92 0x80e2e784e10669))) (q (q (w 0x16f435a42738d9a 0xf242e342fb89aa 0x1b34139832d05f6 0x1fcc0fb820284e7) (w 0x1b341398699021e 0x19ac02e8f630332 0x19046d3410f8116 0x95c1ea8a6d0dc6)) (q (w 0x80c77486c88407 0xb3c3f982250272 0x17243418c970ce6 0x325c5b183d7196a) (w 0x91436685cf09aa 0x34c0058f630332 0x3a40878c7f01b2 0x95e045866b00ba))))) (q (q (q (q (w 0x8c12982ad0405 0x1192101c1cf03e6 0x95c10187f3196a 0x664122857f0d06) (w 0x19ac33982cf1ec6 0x31fc06c800b192e 0x174074808b021e 0x1f603e81868407)) (q (w 0x7d212bc2430559 0x91403e82450afe 0x1343038cce80fb 0x8c53680a90752) (w 0xab412b822904ce 0x2cdc3f983d700fa 0x34c1018ab91782 0x31fc002800b1146))) (q (q (w 0x174045810f192e 0x15fc3668f6301d2 0x39d41e3404d8332 0x3ac0c3880d013a) (w 0x147c4f689f11566 0x9c41d480650016 0x103c053826f159e 0x1b340e785f30796)) (q (w 0x20b202eca6d0046 0x400203ec8c1200e 0x29a045c07d08ba 0x22a054c07b1d52) (w 0x8a41128223013a 0x29b402e8def0d86 0x664122857f0d9a 0x37e43d4405d809a)))) (q (q (q (w 0x20dc045c8b510a2 0x43e6fc884681d3 0x7d6455882d0f3e 0x7d4101c45d01d1) (w 0x134a139c57f04af 0xf1e36182fb8486 0xf262bf853304e5 0xf4e3668be11cb5)) (q (w 0x3b21e3c6cd078d 0x3c1a1eac31711fe 0x211c3bc846586fe 0x65c46588c512d2) (w 0x22d44a788508b8f 0x171e67285c68beb 0x4e409d83d5032e 0x32ac0cc83c91d56))) (q (q (w 0x36ac2bf8533192e 0x73c10f82251bde 0x1aac02e83d3078e 0x1b342bf8dd7009a) (w 0x110c30c405d9956 0x7d210fc6cd0892 0x25bc139422599ca 0x288a1e4c57f0a66)) (q (w 0x37bc114807d08ba 0x29b402686cd039e 0x15fc10143d38792 0x91c03e80230893) (w 0x1b0c536804d0452 0x11740fa45f98afe 0x19428f82568c0f 0xf2401183d30bf2)))))) (q (q (q (q (q (w 0xa2a02ec57f00ba 0x1f42e2821f030e 0x8a4123836b01d6 0x14cc032802314da) (w 0x2ae450784930a3e 0x1b3402e8d030d32 0x1340cc82450afe 0x91c5628a1680bb)) (q (w 0x29ac03281b31526 0x375c28f8b8105ea 0xb2466743c98d9a 0x27b44f881870342) (w 0x1b342e28253043e 0x3ac00c8a6d048a 0x1745d183c90046 0x8a42bf8199009a))) (q (q (w 0xf2c0138cce843f 0x5c40c380a70342 0x99c124826904d6 0x1b34114821f039e) (w 0x3ac00c8a6d048a 0x1745d183c90046 0x9e2bf8199009a 0x64410fc44b1371)) (q (w 0x1840c3809d0493 0x9c032862113da 0x8c53680eb0792 0x664122857f0d9a) (w 0x9e02e8ba3009a 0x39b436182430c25 0x158412480ef010a 0x9c299805d0d9a)))) (q (q (q (w 0x27b40b842538afe 0x694054818684cf 0x91407582530306 0x1b345d182670332) (w 0x64013857f0a66 0x192403240a980ba 0x44c73686c30486 0x1b3402e80270152)) (q (w 0xbe433840278afe 0x86c19a405d8926 0x27422e85f480cb 0xcd445b8bdc8153) (w 0x74c0e786cd171e 0xaa41404253804e 0x2c0c2bf809d0bea 0x2902133c01914da))) (q (q (w 0x7740f78267156e 0xb265948a4084cf 0x2ae435a822304a5 0x99c0cc84d709ba) (w 0x24ba129c267066a 0x2dec43242678822 0x5c21e4c80b1096 0x33943b543d380c6)) (q (w 0xf4c14d8a788823 0x1b340c3817100d2 0x6940b8818280d3 0x1a403ac07900ea) (w 0xb2400c857f048a 0x1fcc5d180eb01de 0x137433882531376 0x1a619a81130332))))) (q (q (q (q (w 0x147e4f182410535 0x1a44868255010a 0x13744dd86710fe6 0x9c36682c9066a) (w 0x1374338406984a6 0x1a419982c9865a 0x17165ba8ce4865b 0x234c4059005115d)) (q (w 0x11c43b5890d0b8a 0x640d0857f0d9a 0x17161678255010a 0xa7457289ad0745) (w 0x1f6a23ec29708fa 0x25d43f587610aaa 0x7ec23e82410eba 0x26ec3f9890d0032))) (q (q (w 0x954042832d0b8a 0x94c5d180270d9a 0x9562bf89c900d2 0x25bc20786671e35) (w 0x1a645af8e070a26 0x7ec164804d0332 0x22ba196c0690046 0x10f412088d31102)) (q (w 0x4dc09c81a30166 0x19ac0d8847109a2 0x8c0fd832d058a 0x1b344e480ed04aa) (w 0x6401381990afe 0x1a416482531746 0x202c67d884a81db 0x6411482411b9e)))) (q (q (q (w 0x242c1e44255859e 0x1dac3668297053a 0x40146a6432d859e 0x22cc4a7884e8793) (w 0x21404f8d290792 0x11c43b58255065a 0x19b433581b1059e 0x2e8c2bf8027058a)) (q (w 0x8c0fd82530032 0x2de4273425580d2 0x381c289896f0cce 0x8c0fd82550d32) (w 0x1a4164804d0332 0x61c120817084ab 0x253c3ed4171852e 0x906042809f0fd6))) (q (q (w 0x5c603a82bd02e1 0xcb675d84d11375 0x6240d2824102e1 0x5c600c807503f6) (w 0x5c41038081030d 0xcb4709807580ea 0x134122857f0d9a 0x3b403482530032)) (q (w 0x2e8c0cc825501d6 0x64366807482e3 0x219465b8dfa80eb 0x1d440587a31096) (w 0x3b412a80eb02e2 0x15fc0268199048a 0x1a412980191746 0x8a457c8a6c80eb))))))) (q (q (q (q (q (q (w 0x3fd40d8894103f6 0x3b9c10340ed83ba 0xefc076816b1ff2 0xbd4520857b0b4e) (w 0x94c034807514d6 0x1a6026857f1746 0x1d6366812d1ac1 0x75c136826f04cd)) (q (w 0x9ac134826681db 0x91436680ed09a6 0x892076c1d7039e 0x1b3426982690172) (w 0xc4102857f00ea 0x13403482090056 0x171c1ea4171839e 0x5c40ebc0430276))) (q (q (w 0x1b3426982690172 0x31fc26880ed155a 0xd403a8a0f000a 0xe42bf8003085e) (w 0x824004802b0062 0x9c03481cf040a 0x75a05cc199009a 0x283c0028c7f09a2)) (q (w 0xaf4112819900d2 0x13440768aad0172 0x10bc03a800518fe 0xd401580390006) (w 0x6642bf80270012 0x1a410282090062 0x147a018c1cf009a 0x27453680758d9a)))) (q (q (q (w 0x228c1e940b9810a 0x15fc05c824881db 0x8a05cc031004e 0x5c603482731b52) (w 0x28e002800b0145 0x75e0d2818301d6 0x124c0c380d30ce1 0x91403c80a10482)) (q (w 0x612102c57f01da 0x75c13682258b8e 0x1d42bf80ed040a 0x2e40b880270062) (w 0x892129c2450332 0x75c129829504d2 0x1b3403a80ed040a 0xc401382450afe))) (q (q (w 0x2e60b880b90332 0x3ae07580d311fd 0x1a405c802304e5 0x204c22e807c8173) (w 0x8fc1348a6d030e 0x13412283730452 0x2e4034857f004e 0x1e7a03ec19901d6)) (q (w 0x5c641680ed960a 0x274536823f0535 0x2c1441b41d7810a 0x75c0c842058f52) (w 0xc403e813f0d9a 0xaf46b040318172 0x8c11f84d300fb 0x1b340e780b90062))))) (q (q (q (q (w 0x1fa018c069009a 0x99c6d9813902f6 0x37ea03fc00303a6 0x3a1c74089650eea) (w 0xc217807e8173 0x5d480b407f8442 0x4e403f813b136e 0x137426d80b90442)) (q (w 0x2ae476385f109a2 0x1340cc82451a06 0x9c31e80230afe 0x418a03fc29d0062) (w 0xc403f896f0446 0x230c776860280ff 0x8a467280b99156 0x9c366807f052a))) (q (q (w 0x266203fc0230afe 0xb0414c82950142 0x2b0a0bac2751d02 0xeec76381930a26) (w 0x21405081c9077e 0x1b3416082991b56 0x1fcc338417b8046 0x106452384711376)) (q (w 0x5ec469880b115e 0x1b34011807f02ea 0x174018857f004e 0x2144dd81da80ff) (w 0x291c0c98a6d08e2 0x1e8c07a841919aa 0x20c4469880b115e 0x1e3c4b187d682f7)))) (q (q (q (w 0xa646d580850142 0xc143b941d38582 0x74c8288a6c83af 0xc403f817b00ba) (w 0x1b342bf802700d2 0x5d4536417b99ca 0x3d45378cd50ef2 0x1fc0bd882d0f3e)) (q (w 0x17401880690d9a 0x2634637898a80ff 0x77432a88611a8e 0xea441687ed117a) (w 0x3a04465821b118a 0x127c1e1417586b2 0x291c29383fd019a 0x106422a854d157a))) (q (q (w 0x23bc47d88d5116a 0x1fc0ba865508ba 0x1a4013857f0982 0x1064532407f8062) (w 0x23ec45a817582a6 0x15fc22e885111de 0x29b470f886082f7 0x180c676823306fe)) (q (w 0x230c4238eed118a 0x5ec4558e811196 0x1fc50786730afe 0x9e01380690062) (w 0x1b1a018c4591ce1 0x1fe0138069848a 0x338c47c8c470f51 0x217a0bdc0191606)))))) (q (q (q (q (q (w 0x3bc1d1883d122e 0x29b445b829d00ca 0x73c00c86cd02f6 0x8c0898e6c82f7) (w 0x88604e8bb883a7 0xe741548f8b195d 0x22dc5368b030442 0x73c00c86cd00ca)) (q (w 0x6946da85608443 0x335453688b70582 0x19cc0bd822101de 0x13412286cd00fe) (w 0x15fc32a80270b4a 0x74c07581cf0032 0x134443a417b8332 0x5ee013817b16ae))) (q (q (w 0x24120d2c94f1dad 0x81c0758081030e 0x1b3414b802314da 0x9c4567804d0332) (w 0x9144e686c904de 0x195401385a502f6 0x15fc0d240818afe 0xcd2075c085209a)) (q (w 0x29e2040c0eb0102 0x20407782c91b9a 0x5ec4e686c904de 0x9c2d282450d9a) (w 0x3d6a040c57f0caa 0x244c35240eb89ba 0x243c617417b8d4e 0x2082103c8c51192)))) (q (q (q (w 0xd0447c422188ce 0x1174112c83710d6 0x1a942ed81c084a7 0x222443588f908d6) (w 0x239c41b88d50ffa 0x94c61c845d195e 0x1a0c0268673040e 0x15fc0138081141e)) (q (w 0x230471288c884ab 0x3c14011426788ba 0x11ac4a2820519ca 0x32bc13388c51bfe) (w 0x9a652c87a884cf 0x23e46ff89e9128a 0x9b64628851106e 0x296418b84051721))) (q (q (w 0x1e7c3388c7f09ce 0x248c1a2847109da 0x230c41688471006 0x3ac22e88ab1182) (w 0x19cc341826704da 0x95413689070afe 0x283c3398683009a 0x2062bf80270102)) (q (w 0x1b0a075c54f0959 0x80c0118d2b1c9e 0x80e2bf80270102 0x14142808ff10af1) (w 0x11ac4a789170d4e 0x1ff445a888911f2 0x1174428883711aa 0x80c507867304a6))))) (q (q (q (q (w 0x30143bc42038afe 0x8c69586c31592 0x389410383450f3e 0x211c46288c902a6) (w 0x80c45588c1105a 0x13404080270afe 0x39b2101ca0f0ce6 0x3d5c48b8a6d01de)) (q (w 0x956455884704a7 0x954699825312bd 0x15fc05386370d86 0x9141018baf0d9a) (w 0x91478880270102 0x9147884081804e 0x1eb2101c027014f 0x20e447c886f1946))) (q (q (w 0x18c74f8b0c84a7 0x68a031c37702d6 0x10401d81350142 0x18c12581c903e2) (w 0x6642bf86cd07aa 0x13741df808100ba 0x8c03f866709b6 0x4fc579803a80c7)) (q (w 0x41141b881f10082 0x136c26e83bf00c6 0x1fc33380810046 0x18c52c8eee80c7) (w 0x199c040805d0afe 0x15fc777406380fe 0x81209ac08100ba 0x99e28c8cc91286)))) (q (q (q (w 0x5ec21587ff11e5 0xa340b8818f040a 0x4fc28c826714da 0x33940b8417b86e2) (w 0x4fc0bd83ab0336 0x1b34031813506e2 0x80c040857f009a 0x1fc333867308e2)) (q (w 0x137403f86670666 0x1fe3668ed280c7 0xf2c31f8251095d 0xea209ac00307e6) (w 0x1f5c022885b011e 0x80c02e89550ebe 0x19c416780811482 0x1df2022c66b0ce6))) (q (q (w 0x444022808f801e 0x18c520804d0046 0x23120bdc4e10102 0x1fdc3d442679286) (w 0x3324133845d106e 0xea414c851914da 0x80c33882cf0d9a 0x5ec08c802f006a)) (q (w 0x20402e80631482 0x9b61d28cc884cf 0xa745ee8c990a32 0x46401a802f04ce) (w 0x195401385a502f6 0x18c520805d0afe 0x9b2017c2030102 0x25540198ecf053a)))))))) (q (q (q (q (q (q (q (w 0x1b341dd81cf026a 0xeec02885190d92 0x195401385a5048a 0x2904338805d0afe) (w 0x139c02682030102 0x1e420bdc063005e 0x20e2133c7a51412 0x146413387f713b6)) (q (w 0x2dbc54442678dc6 0x16940cc84af0c6a 0xeec040857f0caa 0x9b612280270d92) (w 0x4d404e904118c5 0x1b2413682670752 0x9142bf817b14da 0x19c416781cf004e))) (q (q (w 0x204520866b0ce6 0xbc273804d0406 0x3394103417b80c6 0xe401982990582) (w 0x914364813512aa 0x1345208673039e 0x5ec01180510d9a 0x19ac01784e70776)) (q (w 0x17410180630ce2 0x195401385a50102 0x3fe4047402f8afe 0x1354022403382d6) (w 0x68c099404589a2 0x1040f8803b0142 0xf5426a84d7008a 0xdcc12581990cd6)))) (q (q (q (w 0xbc2688a410066 0x2042bf804d00ba 0x2141438c628067 0x7c401d85ef044e) (w 0xcc7b980450082 0x80c02685111c3e 0x20401784d509ae 0x146c1e5863e8067)) (q (w 0x15fc366828d0066 0x73c10180810332 0x91401386c9005e 0x146435382528067) (w 0x13b41d48a6d0046 0x204520866b0ce6 0xbc101803309a2 0xec042827e8083))) (q (q (w 0x18fc25782291512 0x86c14e8a6d039e 0xf141e5840d0082 0x1b2401980230a36) (w 0x134426b84d50ce2 0x9c0cc8245005e 0xbe10180810afe 0x1fca019cbdf06dd)) (q (w 0x99a019c03318ce 0x29b41d486c70ce6 0x20c201dc2cf05ea 0x37ec4e687a313d2) (w 0x19b420f86731d02 0xce01180330076 0xbd4364826f09a5 0xcc7c1841f047e))))) (q (q (q (q (w 0x16940408203005e 0x1b3432a804d004e 0xdca013c2450afe 0x1f4687402f8d2a) (w 0x383c1e086cd005e 0x414466c402f804e 0x8fc019c02314da 0x9c17a8e0f005e)) (q (w 0xdc409f8f9e805f 0xbe0138e0f005e 0xee0138da91c1d 0x3352020c591078d) (w 0xe9c41040458856 0x11400c804d929e 0x29b42bf8019013a 0xee017803b0046))) (q (q (w 0xa5c2e18b1309cd 0x2b3c6bb86631242 0x1b3436486c70c76 0x164c01185a10782) (w 0x319c12280271c1e 0x1460138e0f048a 0x22aa031cfad1171 0x23c40db4081a08e)) (q (w 0x65c03c80d1030a 0x23bc57487ca811f 0x46c040413588ba 0x161c6b08bd9011e) (w 0x259a047c07d0b26 0x5ee45c811b8682 0x14412286cd011d 0x15fc0138e0f0046)))) (q (q (q (w 0x23e66985f480a3 0xaf4047808d1abd 0x15fc01180510082 0x14601780271c1e) (w 0x161c2fa845d0101 0x383c15e8041005e 0x23e2bf80271ac2 0x66645d8a5d11e9)) (q (w 0x214445a817511dd 0x8a4040819908ba 0x1b340478085052e 0xaf4020802f0b0e) (w 0x9c2bf8d611c1e 0x27402680448083 0x15fc0208a6d008b 0x164a020c051005e))) (q (q (w 0x2d12040c245174a 0x37e441c408f8a12 0x23e04788551172 0x54c0e086f90c09) (w 0x1e4c3d6841913e6 0x1e743c8878d0f2e 0x23c3d387a10f2a 0x14642c380810b22)) (q (w 0x1040138e0f1e22 0x914017803b00a2 0x15fc02881f50afe 0x419453c4041805e) (w 0x1b2431b826f0b26 0x1b1c332833301de 0xa743e44051848a 0x1e4c3d7894f16f6)))))) (q (q (q (q (q (w 0x3e32040c7950f3a 0x232a047c29d16f6 0x23e14e808f16f6 0x2c0c430890b14d9) (w 0x206c3bb408f811e 0x644564809d0f92 0x1c241718ea682eb 0x1b4436e8c4d0dfe)) (q (w 0xa743e4819301e6 0x53c2fb82590d9a 0x2dec1bf8c530296 0x22ec422885f02ea) (w 0x1b343f48877115a 0x253c04787c882eb 0x5d40ccd04d0d9a 0xc6436686550102))) (q (q (w 0x1462c9857f00a2 0x2060fe807d1ad9 0x2040bac0a914d9 0x256a040c3c10afe) (w 0x29b464881fd00fa 0x1b3402880811fd2 0x324401140518afe 0xbdc703407d8226)) (q (w 0xbc01d804100a2 0x1042040c0271c1e 0x2041208e07059e 0x1b3414a829703f6) (w 0x8c03e85930486 0x383c01d804100a2 0x23c017857f004e 0x9c707803b0082)))) (q (q (q (w 0x2040cc88448103 0x1442bf807d0b26 0x104707802f0076 0xaf411d4081804e) (w 0x164c5d28080811f 0xec020805100fa 0x9c1228e0f005e 0xcdc7148294805f)) (q (w 0x1b340f789e5201a 0xbc16080270782 0xb043668d648077 0xa5430786c88083) (w 0xb0401382450d9a 0x4344744051805e 0xa5a0ccc2490103 0x66404286c90c1e))) (q (q (w 0x9142bf86cd04ae 0x8741e080410392 0x8ec01d802700a2 0xf04713802f0582) (w 0x14601782c1004e 0x30020ccd0390491 0x22aa0d1c24d2076 0x1ec49041f19d7e)) (q (w 0x11c0cb80d11eee 0x6640d181f10892 0xec2d082450afe 0x9c1e080410392) (w 0x14401782c10476 0x15fc040860681a3 0x1daa040c02f043a 0x19bc27682cf0b0a))))) (q (q (q (q (w 0xf441f9869909ce 0x2eb42bf89c90796 0x2f40d0810d12de 0x172c14c821d0102) (w 0x1b3406880851b6e 0x124c01d8591039e 0x9c1e080410392 0x14401782c10476)) (q (w 0x40e479a88508103 0x34643588fb102a 0x3a402381971eed 0x161427680d10346) (w 0x231447d88b50a9a 0x72401d857f0102 0x8ec01383c10082 0xee028802f0582))) (q (q (w 0x217c3b889391079 0xee01d8d60808f 0xec5ee40338066 0x952028c0330666) (w 0xcc02882f50152 0xbc2bf803b14da 0x29b40548fe88067 0x19451588b70077)) (q (w 0x73c2d0857f0d9a 0x9c019859303ee 0x2e3c01d4051805e 0x40342e682231b56) (w 0x1b340fb805109c2 0xcc2c9802f0afe 0x135435a403b804e 0x702028c5e91f96)))) (q (q (q (w 0x1e343cb87a702a6 0x1963c987a10f3a 0x19422e810f1155 0x22d46fc88508103) (w 0x332461a80650102 0xcc017857f0416 0x2f443b640658076 0x23414c829d0582)) (q (w 0x6948264081810a 0x281c02340818102 0x20442f883d129e 0x19401181f300a2) (w 0x164c017857f0d9a 0x11e01d80270066 0x1fc14c808512c1 0x7cc02386cd0582))) (q (q (w 0xf0401780330b26 0x3342013cd61004e 0x8c536904908ba 0x29b404e803b004e) (w 0xb1c6b04027804e 0x64a013c02f004e 0x2fcc43089f304f2 0x3f941948d190f82)) (q (w 0xbe3cf834501ea 0x8a4423824d0171 0x21413c829b12b2 0xca40c981dd1196) (w 0x3ac4430403390c2 0x64456888468077 0xfc630404792ce 0x76412290450312))))))) (q (q (q (q (q (q (w 0x65c01380e70046 0x19cc52a830c80a3 0x19c433784190b0e 0x154c15684931186) (w 0x2bbc5ec809f0482 0x96c16784d3052e 0xd9c14e83650452 0x211c4ac837f02a6)) (q (w 0x21f418181d100a2 0x8c01980ef10c2 0x1b34013882d005e 0x232c2bf88ab0076) (w 0x1de404680468067 0x9c430898d0066 0x211a019c8cb1192 0x360c0a488c31256))) (q (q (w 0x29644e487c11372 0x20b401780230066 0x232c46480270d9a 0x292017c57f1156) (w 0x33c7cd8a6d03f6 0x11c423809d1282 0xbac43e803b12ce 0xd3c013801910c2)) (q (w 0x642f688610f3e 0x232401388cb005e 0xbe0138245183a 0xc9c0c981510889) (w 0xce07a8df9031e 0x19bc01dc4d10d61 0x11e01780270d0e 0xbbc175898903e9)))) (q (q (q (w 0x15fc0178687008e 0x1b1c480402f804e 0x1a1c3458900808f 0x1e240cd87d080cb) (w 0xeac07a845f1f7e 0x22ec41d85130f5e 0x9c2bf80a71786 0xd14019407f805e)) (q (w 0x225445d83030caa 0x117c6ab87888067 0x20ec01987af0046 0x15fc03f80470d8e) (w 0xce0178027048a 0x33f43d78fb715e1 0x1a2c032883b0756 0x9c01986730d0e))) (q (q (w 0x1adc3a54033805e 0xeac0cd828a808f 0x418434386b7008e 0xeac019802f0afe) (w 0x2af46994047804e 0x1967c28da70a12 0x21144e4819b1b45 0xeac55e85850856)) (q (w 0x2f0c27684d1179a 0xbc013857f00ca 0xba032c0330d6e 0x34ba03fc57f1a66) (w 0x1134532408185de 0x2962b082490316 0x204017807f80fe 0xcc2bf802714b2))))) (q (q (q (q (w 0x34ca019c04700ca 0x3bba023c7fb014a 0x15fc177866f0926 0x137409c4065804e) (w 0x1fc3fd408189a2 0x9142bf86c71392 0x12aa032c065005e 0x9c032868b08ba)) (q (w 0x19614e8033005e 0x34ca03fc10d01c5 0xa5c12587fb026a 0x164c5ec81cd013e) (w 0x93402340cf9392 0x74436682bb09a6 0x194011802f004e 0x11e2bf80691392))) (q (q (w 0x34601384931805 0x15fc3668047019d 0x194011802f004e 0x34403482c51ac2) (w 0x73411d88da808f 0xc448078081007e 0x19b433582cf05de 0xcc0178027008e)) (q (w 0xb146b080650046 0x3442bf80691392 0x29445c40479312 0x1a66cd87fb1022) (w 0x139c4d785c30531 0x124c02e810d0b26 0x19436680691dde 0x13b418a83131ac2)))) (q (q (q (w 0x8c34389c90b0a 0x9c023868b0afe 0xa62034c02f0066 0x4e44d7803f0412) (w 0xb9411d84d31d56 0x27242c284ed00d2 0x1a1c18a868b1d8e 0x8c0328d61008e)) (q (w 0x9c0e8857f0d9a 0x14243ca4047805e 0x3edc69a8a4f1fe6 0xbc7a185190b0a) (w 0x15fc4e480470066 0x11e0138245183a 0x9c3438b99005d 0x15fc02380a71392))) (q (q (w 0x1964d6868c808f 0xbbc13a80230089 0xc8a022c57f004e 0x217c3ce842b067e) (w 0x262403140699056 0x22ec422806906fe 0x1a62bf882b10be 0x20641d8b471041)) (q (w 0x153472040a592ae 0x2152053c871107a 0x29c0528901168e 0x3e5c58287ae814b) (w 0x1ac42768abd1076 0x15fc03480a51312 0x91460e8033005e 0x9c1778313059e)))))) (q (q (q (q (q (w 0x13413c8fbc80d3 0x27cc5bd8854809b 0x3aac4d7876e814b 0xa546d58299129e) (w 0x134052829d04f2 0x2af422f84ed0d62 0xc4c16283110d9a 0x1a40ee804514da)) (q (w 0x9c60e82ef014e 0x1160178033048a 0x215c69482790f01 0x1b34022889511c2) (w 0xbbc05380690352 0xbc1228027183a 0x29c04080330afe 0x9140138c1d05de))) (q (q (w 0x20aa022c02f0066 0x3a8c3ce404d80c6 0x21141bf804d1312 0x114415885f1176) (w 0x91460e80330afe 0x11601382ef0626 0x10aa031c16d0305 0x6442268a65016a)) (q (w 0x1a429388ba80d3 0x1a60c8818f089a 0x49c02881f90855 0x1a40c780ef1592) (w 0x56c4cb8ec7039a 0x7640228371027e 0x9140138047183a 0x2f32023c57f005e)))) (q (q (q (w 0x9c02386870076 0x63c04980308077 0x20244708f971a52 0x15242a5883b112a) (w 0x9c60e803b0a9a 0xc62bf802f048a 0x3a8c34389890f39 0x22ec422837f009a)) (q (w 0x91460e882b10be 0xec2bf80270066 0x11c42258524808f 0x223c588404d8cde) (w 0x29428086a504c6 0x215422a845d0d72 0x208441f88570442 0x1a1c720883d0fb2))) (q (q (w 0x16141fe83030ce6 0x1140238031009a 0xbc0198245183a 0xc601d857f004e) (w 0x9c17584dd0665 0x2ef40c340338062 0x40343a5856100e2 0x21cc199827701de)) (q (w 0x19c418a868b1d8e 0x17b4019866f1562 0x9c017803105d6 0x1512013c57f048a) (w 0x1882017c5411962 0x260a018c619159e 0x161c2ca8661059e 0x24f439c40338caa))))) (q (q (q (q (w 0x414419403b9486 0x11e2148b5a808b 0x32aa026c51309c9 0x3d2a028c687153e) (w 0xf8c02240698ba2 0x2652040c4cb0992 0x1a4c2c240a5849e 0x312c13186d8814f)) (q (w 0xe8c1d082130d7e 0x33e12d8b70816b 0x3461b2836300b2 0x13b427b8e2d19d5) (w 0x28401f8bce81c7 0x43e1f18e2281d3 0x1b34042809d0511 0x52604c8472826b))) (q (q (w 0x56e3ce833f10bd 0xc0406e80d30301 0x606200882a82db 0x33540428db714d9) (w 0x22320ccc6cd0326 0x1ff446a8889101a 0xaa40a141a390d6 0xe8467182248287)) (q (w 0x1ed400c87b8834b 0x34fa0e0c345069e 0x1e2a0e6c005004e 0xef431041c18382) (w 0x19141d6824d0782 0x313479886d883b3 0x331a0f8c339067a 0x3a920fac231012a)))) (q (q (q (w 0x10ec2ff40ff81fe 0x143427242038866 0x2d8a105c0270916 0x9c1f58d89181e) (w 0x1b3a10dc6430b22 0x1624426421d804e 0x354c41a4227909e 0x90611989328463)) (q (w 0x8f2122c6431a39 0x123c59042538dfe 0x15ec41142558afe 0x33fa133cbef04af) (w 0x36241eb426d8d06 0x11ec593427398be 0x230c4cd8c7884ef 0x382444e4287918a))) (q (q (w 0x167c2cc88ad11b2 0x231478c88ca8513 0x193c061428b908e 0x1a7c792428d96f6) (w 0x2a3a156c3a10b0a 0x1a8447e42bb9ffa 0x48a163c349069a 0x38d43dc42c98c96)) (q (w 0x1d9432586bb15c6 0x3b6410c87b10f86 0x1eec3e186a30bba 0x1ed20e0c1c10cea) (w 0x702172c0191dca 0xb943dc41c18b06 0x1f0c3db8065070e 0x1f3a172c6b70f62))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c0e08583148a 0xc1c79641c18f82 0x1a9471285df188a 0xe52186c62d0cea) (w 0xb1c18482e506b2 0x1c94391871b061a 0x279c091862d0c56 0x2cac3dd87b10f86)) (q (w 0x1f3c28085050cea 0x1a8a091c1c10f82 0x19d40e081230592 0x24cc39e41238f9e) (w 0x16320e0c23312a6 0x71c3778ebd198e 0x70415082a50db2 0xda20e0c2331426))) (q (q (w 0x122c51d42c78452 0xb2601383cd0a16 0x2b7a172c5b709c5 0x29743fc430d8c8e) (w 0x5f218bc1ab035e 0x2fac32b817d8eb6 0x18941c1860119f6 0x5f2191c37f19da)) (q (w 0xce44b3417d97d6 0x2b540a98562865b 0x1c9416d8a0308d2 0xdfc5f5817d0e6e) (w 0xdde19680c30872 0xc8c32b812b0ca5 0x12a41c1860119f6 0x30c21c837f19da)))) (q (q (q (w 0xffc57a412b8c4a 0x194c19e84390256 0xdfc67684a912b2 0x20141bb86250186) (w 0x33b425488dd1122 0x23cc31280c306fe 0x4ae42a832d10aa 0x64c0c780891de5)) (q (w 0xc8e6298f1e8113 0x9343228e5b2071 0xdde7c088c6865b 0x61a1c3c56f1c65) (w 0x152453a407180e2 0xe5622a85770b0a 0xe9e151834b0749 0x5340c780c90a51))) (q (q (w 0x4c60cb8130875b 0xf0e1f184f70999 0x297a1e2c6110d91 0x12f430a43c7849a) (w 0x140418789288793 0x1aa4352826107fa 0x7f459643d38742 0x6466443d583f6)) (q (w 0xff63218f3687af 0x1504200c41314a5 0x103e539856f08e2 0x1c8416b84790cc1) (w 0x2c943a4874d0da2 0x98c10b864d0c66 0x9f41fd8057003e 0x181421b8dc90506))))) (q (q (q (q (w 0x19d467642d78b12 0x10461ce8bc887f7 0x3d0220fc37f1635 0x643cd442f8b12) (w 0x9161228376887b 0x11162a4854b131d 0x702224c2331e41 0x112416d82d105b2)) (q (w 0x15a45ce89028383 0x32241bb44678ada 0x13fc57e865e88f3 0x2343b6447d85b6) (w 0x1ea407c8836895b 0x12f63b18a78895f 0x6461a443d887a 0x134e83083aa89a3))) (q (q (w 0x169c38e443d887a 0x136e338837689ab 0x132a26eca2706c5 0x25c41bb44e188e2) (w 0x27145ce8b4c89c7 0x142e5ce8c1a8a13 0x1e1a286cd0306ed 0x115c0a445118586)) (q (w 0x7341bb414988b6 0x21a41fd886a839b 0x251c1d1445b90e2 0x149228dc85110d6) (w 0x149a28fc3650cb2 0x2d740c84527889a 0x115438f810301fa 0x21643ee8585031e)))) (q (q (q (w 0x264717454590c6 0x161422a871f04ce 0x151409f8145107a 0x99e43188590fba) (w 0x151604c8e2f1f49 0x152e366812d1c79 0x151453883d71045 0x217443188590fba)) (q (w 0x4fc12b883c8a8b 0x15140c88d6b17de 0x21743dc826710ba 0x1ad212bc861004e) (w 0x2145f742679b6e 0x1b346fb83ae8a8b 0x7744b9818c875f 0x8a414b8295010a))) (q (q (w 0xaf40ed418d8d9a 0x23ea2a9c6cd0582 0x2cc2147c8ef051e 0x37cc477455584c6) (w 0xb6c19c80d08ac7 0x27c03745798426 0x1462c8805080df 0xc02247c48f06ed)) (q (w 0xbac1bb43018caa 0xbbe177837685d7 0xdda178c2f106ed 0x1a2c1bb458d8d0e) (w 0x169e33583768b4b 0xdda2dbc66f06ed 0x25541bb45918b22 0x165e32a85968b87)))))) (q (q (q (q (q (w 0xdda2e2c66506ed 0x198c1bb45c78cd2 0xbfe32a82fe8bbb 0xdda24dc6550935) (w 0x122c1bb45df8d06 0x123624683768917 0xdda24ac49506ed 0x199c1bb44938926)) (q (w 0xbd617a83768bdb 0xdda17ec65505f9 0xbe41bb45ef8d0a 0xbde17b837685f3) (w 0x16522f8ca1906ed 0x19544fc45958caa 0x17e652083768beb 0xdda303ca3706ed))) (q (q (w 0x247c1bb46139572 0x12fe25f83768c2b 0xdda30cca3506ed 0x2fe41bb462b954a) (w 0x18ce5e183768c5b 0xdda31ccb6506ed 0x2e9c1bb463b985a 0x18fe64783768c7b)) (q (w 0xdda320cc8b06ed 0x2cf41bb46499956 0x195e63283768c97 0xdda32cc9a306ed) (w 0x38ac1bb46639c5a 0x199e32a8e188ccb 0xdda334ce3b06ed 0x3b1c1bb466b9576)))) (q (q (q (w 0x19be32a86968cdb 0x3042338c6551a29 0x39dc1bb46838caa 0x1a1e73583768d0b) (w 0xdda345cbc706ed 0x19545da468d9d22 0x1a4e78883768d23 0xdda34ac99106ed)) (q (w 0x2a7c1bb46979e8a 0x1a8661f83768d3f 0xdda35cca0106ed 0x3a141bb46bf941e) (w 0x1b0e32a90108d83 0x3662377c65516c1 0x195481546f38caa 0x1c6e80e83768dff))) (q (q (w 0x1c2a38ec65511c5 0x7841bb470b8caa 0x1a26344837683c3 0xdda24ec6550939) (w 0x2d541bb4721913e 0x1cf632a8fd28e6f 0xdda3aec6551711 0xa41bb47619146)) (q (w 0x1d9655483768053 0xdda3b5d04506ed 0x28bc1bb476d949a 0x1dd67cd83768ee3) (w 0xdda3bec90306ed 0x28b41bb4787992e 0x1e3632a8b8c8f17 0xdda3c7cb5706ed))))) (q (q (q (q (w 0x269c1bb42c5858a 0x1e5e32a8c748f23 0xdda3d0cd3106ed 0xdb41bb457b8af6) (w 0x126632a849886db 0xdda3d1c65510d9 0x28141bb47b393fa 0x1f5e32a8c0a8f77)) (q (w 0x11fa3edcc2106ed 0xdc1bb447f8caa 0x1de03b8376806f 0xdda3f5c6551765) (w 0x195401747f797f6 0x1fee60e8376805f 0xdda013c02706ed 0x11c1bb40e381c6))) (q (q (w 0x5b632a816c808f 0xdda02ec05d06ed 0x86c1bb421d843a 0x9b613683768437) (w 0xa22139c27306ed 0x28c41bb42898caa 0x82e10583768fff 0xdda32ac6551a71)) (q (w 0xb241bb42bb8576 0x95612a83768593 0xdda1fec3fd06ed 0x307c1bb446788ce) (w 0x17062e083769017 0xdda12bc25706ed 0x168c2e4405180a2 0xdde36687f31c1e)))) (q (q (q (w 0x21822e4c94710a1 0x2a9c43448118516 0x217a40dc85f107a 0xdca40ec867114e) (w 0x351241fc657088e 0xaf4006484b891e 0xd4c3d4400d8582 0x21662c4860086a7)) (q (w 0x216e3018e790c01 0x21764648f0b0f9d 0x3d1a432c8830ca5 0x31cc410486d83a2) (w 0x208a439c84f109a 0x1d5c340487598e6 0x219c43a886890ef 0x20dc19f8e6890eb))) (q (q (w 0x12da441c86b0f52 0x15c591489185b6 0x111436881510322 0x3f4081858507ee) (w 0xb3c2db48959826 0x227e2c8836c913b 0x1dc2451c4710b4d 0x12b40c948af8846)) (q (w 0x217642e88b8916f 0x1d5c3a385e50d01 0xce419e86ed0dc2 0x1d5e1518f548bcb) (w 0x1a92463c98d1885 0x3b8c19248d38682 0x253c41548d9864e 0xbc42db48db9042))))))) (q (q (q (q (q (q (w 0x23a62f3879091c7 0x11e43b080d90d19 0x19cc44e463f8c7e 0x1174281874e8ec3) (w 0x12a432d489d8b0a 0x36dc0ed447588ea 0xf3c2d18aa291e3 0xf41218596879f)) (q (w 0x341c3668299052a 0x93c2cb403d83fa 0x168e4d98c931a36 0x1de21e7c5a1079d) (w 0xf22d0c4610bf6 0x21c201ec6cd079e 0x1f321e7c0651436 0x13dc32845fb827e))) (q (q (w 0x45c49d48f78682 0xaae1558e8891fb 0x23fe42889431079 0x20f2454c8a91201) (w 0x1dda032c3cf00ca 0x21521e7c76f1b7a 0x8cc663485d90ba 0x1a646e085b69207)) (q (w 0x5fc25d812901ce 0x126c0144129830a 0xc52c811882ff 0x338449041198032) (w 0x159e67085668977 0x42482cce114c5 0x3384003401199c2 0x24366708b9c800f)))) (q (q (q (w 0x18aa489cce11629 0x338440c462b99c2 0x247e6708ba09033 0x1fca31dcce10c75) (w 0x33844c247f399c2 0x24a66708c709243 0x3402495cce118f5 0x3384708492d99c2)) (q (w 0x24e66708e3e925f 0x1a2a4a0cce11c85 0x3384346468b99c2 0x1a5e67086968d1b) (w 0x27324a3cce1142d 0x33845f1495599c2 0x1f7e67087de92b3 0x3fd239bcce10e6d))) (q (q (w 0x33843be495b99c2 0x25866708f2e8efb 0x76a0bbcce102ed 0x33843d041db99c2) (w 0x25a66708bde8f43 0x384a4b8cce11351 0x338423f497399c2 0x25de6708a7e88ff)) (q (w 0x9ca136cce104d9 0x3384233427399c2 0x154e670855288cf 0xeba2a5cce10a95) (w 0x338428543af99c2 0x36670800c8a17 0x23c231fcce10c7d 0x5140b848f199c2))))) (q (q (q (q (w 0x640cd819d0f82 0x334576848682e3 0xf8c54084cf093e 0x64c0c780530132) (w 0xe8c2548ed4819b 0x25ee6768a150742 0x270a4c1c15d0305 0x26160ea89399272)) (q (w 0x2a824c5c31f0749 0xcfc7518a3f06ba 0x260e40c89829323 0xdfc4b3857916f5) (w 0x265e12e8c30932b 0x21ee444845d10f5 0xcca2eec5dd0d59 0x241429f488989aa))) (q (q (w 0x316c0c949058846 0x2b144a34999874a 0x5440c849a3930a 0x3c471849a58126) (w 0x53459949a790f6 0x26944d3818f0326 0x1f744318795072a 0x1a4a4d4c87b10c2)) (q (w 0x7e469949ad8052 0x1b2a0fcc0b90b0a 0x160225ac4b50ae2 0xaf46b34571804e) (w 0x1a9c33c8b108d97 0xa8c37049af8d52 0x29dc29f49bb853e 0x122467449c58912)))) (q (q (q (w 0xbee0e782fa939b 0x75a265c7ab0995 0x2fbc1958e9900a6 0x26720ebc87b14e2) (w 0x119442347ab8d9a 0x21843bc88cb118a 0x26765b3819288cb 0x1b340fb83db0b99)) (q (w 0xcfc4b341f78bd2 0xacc19e83a487b7 0x276e4f9883a8b9b 0x80431d86ab0c91) (w 0xfbc10d8615048a 0x1644013800316da 0x16142a78d328437 0x876321821c8c2b))) (q (q (w 0x20dc47c811b10a1 0x223231dc8fb10d6 0xa040d4898b105e 0x192643d8cd5013a) (w 0x25436846ab8552 0x3c0a04ac87b0136 0xa0c43d8a6700b2 0x31c1838c4d012a)) (q (w 0x894194832513e6 0x1ff441b872911f2 0xe6c0d286ab11aa 0x26e34b88fa812b) (w 0x34b42238ee10fe5 0x1a8a0d2c37106e6 0xfe62ec85ad07f2 0x3a4a2ecc5830a45)))))) (q (q (q (q (q (w 0x114c291852900a6 0x11ec27d84f11492 0x242c17d44fb90f6 0x10c4674490b8d9a) (w 0x65c0158bce93d3 0x154c03a89c10412 0x21409f877f1a5a 0x64c0c780cd14de)) (q (w 0x18cc0118ceb020a 0x21ec01381cf09da 0x6bc37387f48057 0xac61b46e78352) (w 0x242c0138ceb0dce 0x23c435a402b8046 0x18cc3668bef010a 0x9c0118ceb186e))) (q (q (w 0x33a2015c4ed0056 0x5143e6490b9b1a 0x4d46b549f186fa 0xe8c1b3829d0452) (w 0x11124fcc37d028a 0x11644fec9a51e06 0x263a500c87b0b0a 0x160c4408459093e)) (q (w 0x280422a89a51e06 0x1654460853311ca 0x15fc01380231162 0x1fd4419804519d6) (w 0x251a502c87b119a 0x29b41b9812d13ca 0x281e3668085013a 0x114c36a845907d1)))) (q (q (q (w 0xfa643d81930202 0x3172504c87b15cd 0x912507ca71027e 0x86e10d803507de) (w 0x1b3c323904914d9 0x1d960888765004e 0x23ec294813f0c71 0x1d942758471148e)) (q (w 0x22d420c83ef004e 0x2314014821b11de 0x27450081928437 0x20dc27688d50ffa) (w 0x1d9653688c5116a 0x944350806b06e5 0x5940b3875280d7 0x21ac2e483a08d43))) (q (q (w 0x37406b83329427 0x84c2ac8d6a81bb 0x284c28d82d504b6 0x1ff40c7836506ce) (w 0x17243e5885111aa 0x13447c455990f6 0x1b640f18ca10686 0x15445286d10afe)) (q (w 0x63c6b58a710202 0xe141c08b050f52 0x30416d836509fe 0x35c09f88d50ffa) (w 0x1f2c0b2885101be 0x37441b88e702ba 0x35c0e6404d90f6 0x37e53888a481af))))) (q (q (q (q (w 0x37441b813f01ae 0x27482b404d809a 0x1f2c0b288511ad6 0xd92026c04d02ba) (w 0x21440c78a13063a 0xf5c41b40dd8b92 0x22940c789f9020a 0x21443e5804d0afe)) (q (w 0x13609f816502ba 0xe8c1d0821317e1 0x23e448a86a68703 0xe163d488f9068a) (w 0x138c47d889d1189 0xfd46a285f7070a 0x16dc33984b919d2 0x1a3408680d90f52))) (q (q (w 0x28f446a800b0026 0x1254026853f0a8e 0x40cc220438590f6 0xe14452804d095e) (w 0x22410a43d7906e 0x12409e408990f6 0x3940448783032e 0x63c2778cf31032)) (q (w 0x151c46a87fd0b0a 0x414009891f10a2 0x14fc51e88c507ae 0xe144528495009a) (w 0x1342204089906e 0x1c4c46288a5020a 0xdfc557413d870a 0x6417b886b0b6e)))) (q (q (q (w 0x4f210ac8fb092a 0x2142044c8370112 0x2bfc462413d842a 0x14fc2a3813d09c6) (w 0x22417b804d0e6e 0x170c1b84089892a 0x2240098005042b 0x195a044c00b009a)) (q (w 0x15fc57f4385809a 0x2fba1ebc547118a 0x138c09e8837089a 0x104c2a1854707ae) (w 0x229402682290c0a 0x136c2c383850afe 0x4f64778089092a 0xdfc0118d5710d5))) (q (q (w 0x161435e87830522 0x12be462857f08be 0x25946b082bd0269 0x29b45048fcb08a6) (w 0xf2c68f823707e2 0x150c209842d0c0a 0x12bc2a3855b0aae 0x142c684e311f6)) (q (w 0x23543fe80c10016 0x23142bf88a5009a 0x19cc2c3838510a2 0x136c2c988ef0b6e) (w 0x4f609e84950112 0x1b4435b8ec90db1 0x10c411b822f0a5e 0x18142ff8b3b07a2)))))))) (q (q (q (q (q (q (w 0x3040058413085a 0xf5c2a143d190f6 0x1a8c353821907a2 0x23bc09e88f90e26) (w 0x229402688d50ffa 0x161c1c288510afe 0x125426d85b70ce6 0xcbc41b413d8112)) (q (w 0x1c4c1e18a8701de 0x86646288a511f2 0x1d1437d8ed1165d 0x115422c82110e86) (w 0x86434d84e311f6 0x239c79485b303ba 0x19cc09e85f70b22 0x235426d85b70b0e))) (q (q (w 0x23142bf88a5092a 0x239a09ec87b0112 0xcac0ee8d1b019a 0x21ec45281050ffa) (w 0x61c13890668433 0x8620c3c2430a5a 0x15fc366851d0b8a 0x20dc00282cf0112)) (q (w 0x64a10cc13d05ee 0x181443582370f0a 0x104c47782591ffe 0x150c2c885e906ee) (w 0x2a1c40c88e707ca 0x83c276840b1502 0x1ac435787cb03ba 0x161c1938a610656)))) (q (q (q (w 0x1ff400982190b4e 0x214424a804d11aa 0x34c17882cf070a 0x4f417b8837020a) (w 0x21ec044857f114a 0x298452c87ca841f 0x2a3419387a9044a 0x15fc4528837020a)) (q (w 0xb3c17b820f11f2 0xe144288089027a 0x4f63b180228113 0xc6411283450f52) (w 0x414167832711f2 0x2292107c57f114a 0x1e0a10cc57f1542 0x29e40828a6f1a22))) (q (q (w 0x4b2138c8a5020a 0x35842f489650a8a 0x4141768a8111ce 0xcfc3d48023114a) (w 0x1b342bf827110d6 0xbc6167820f0432 0x2b543e5807b126d 0x21444b08d6111f6)) (q (w 0xcfc3d4891f05e2 0x13b4205827110d6 0x83c10c86b10d5e 0x34c167804d0026) (w 0x378c01142198afe 0x64c1488b6684e3 0xbc645287a901ee 0x7f415e80a31a4d))))) (q (q (q (q (w 0xf6366800b007a 0x151c03c819702d9 0x27c42c287cb1ac2 0x39b413889650e26) (w 0x21ac42882f10046 0x20dc00c905b05d2 0x2242bf88c50432 0x14005801318fa)) (q (w 0x2fc02488188147 0x17246798364817f 0x25c20b6c01910a2 0x34c0cb81830ada) (w 0x14005801318fa 0xb3c0b68d61009a 0xba653087ca8433 0x260c174432f832e))) (q (q (w 0x34c19781330092 0x14005801318fa 0x20dc4288ccd020a 0x1612099c8a50432) (w 0x14fc2a388c50522 0x4ce09980e1009a 0x24ac36242198146 0x14005801318fa)) (q (w 0x1b0a148c04d01c2 0x24ac64142e9844a 0x8640268005065f 0x14005801318fa) (w 0x14fa10cc0a301c2 0x4c63e8a3d1282 0x13405180050016 0x33cc2ac437781c2)))) (q (q (q (w 0x2540ec8a6c870b 0xbcc7c4883683b3 0x35146d882f3914a 0x28c02680e10016) (w 0x9f2051c3770432 0xdde43d89dd1eb2 0x22410c831305f9 0x31f42bf832e85fb)) (q (w 0x384002800b0026 0x362c65d88e6865f 0x165c6a284d5041e 0xbcc62e8e6f11de) (w 0x3840518673065e 0x214c41b8089059e 0x1402680130016 0xc2051c04d06e2))) (q (q (w 0x19742c488ef030e 0x135401e88e70b2a 0xbc40118e6d02da 0xb3c044804d0d9a) (w 0x2c0098c7d01a6 0x8643398313000a 0x4cc05182fd0522 0xf605182fd0522)) (q (w 0x3802070c58911dd 0x3041c2865f01ca 0xf404480a3009a 0x2647dd8b668267) (w 0x21ec0c78193029e 0x61e22a83b682db 0x23543fe80c102d9 0x4140518851118a)))))) (q (q (q (q (q (w 0x252441b420f914a 0x83e01e82f1041e 0x866107803d1cbd 0x66c8248ec514d9) (w 0x29bc44187cb0f06 0x20dc3d480f51d3a 0x1e0c6ab8a6c8523 0x33cc1c28ac914ce)) (q (w 0x864148807f01ca 0x28c428804d0182 0x83c248803d0112 0x1361bf809a807b) (w 0x141bf877510a1 0x1fe00c886b0026 0x2972044cf69031d 0xcca04dc4190e4e))) (q (q (w 0x2052107c10b05ee 0x6443588fb00fe 0x138c55e88fa80ff 0x231417b803d116a) (w 0x9c31684ed0926 0x23ec03f83b08433 0x86447c901b0d12 0x22d40138493022a)) (q (w 0x6443582f7007a 0x229203fc20f118a 0x83c3d4807f147e 0x1fc06f883680ff) (w 0x83e43d89fc81bf 0x1ff410783ff0d51 0x23e40c788b511aa 0x1fc41b803d118a)))) (q (q (q (w 0x8941a282688433 0xf433d89450432 0x1fc47c8837118a 0x9a608684e48433) (w 0x9c10c84ed122a 0x9a210cc0df0926 0x86458287a90a26 0x20dc06f80270926)) (q (w 0x21ec4eb407f80fe 0x86643d86d681bf 0x1b72000c87b0001 0x21ec36f426990f6) (w 0xbce43d8ae08523 0x1c8a17ec87b0ac9 0x21ec4c7432f90f6 0xec643d8724870b))) (q (q (w 0x1b521e1c87b0da1 0x21ec5fb43d190f6 0xf9643d8bf487af 0x313a1f8c87b12d5) (w 0x21ec62443ff90f6 0x8e643d82388817 0x399a216c87b111d 0x21ec74d443190f6)) (q (w 0x12be43d8ed88923 0x3c0a25cc87b1d79 0x21ec51344e390f6 0x151643d8ef28a5f) (w 0x5622acc87b0ab9 0x21ec3a7415990f6 0x159643d87728abb 0x5522d3c87b1f65))))) (q (q (q (q (w 0x21ec5a0415590f6 0x195e43d888c8c5b 0x14c22bbc87b0aed 0x21ec3c2453190f6) (w 0x1a8e43d8d688d13 0x1c7a361c87b0f01 0x21ec56346d190f6 0x3ae43d80ea8dab)) (q (w 0x29a36bc87b1855 0x21ec1ca40a790f6 0xc8e43d8322872b 0x702170c87b05c1) (w 0x21ec1e941c190f6 0xb5e43d82d687a7 0x137236ec87b1a81 0x21ec22244dd90f6))) (q (q (w 0x112643d8448888b 0x33236fc87b1129 0x29ec34940cd90f6 0x332a37dcabd11f6) (w 0x3f440cf83ab033a 0x1bec27683ab0c66 0x9c6b1419f8752 0x17b40cf8a592066)) (q (w 0x25944b4899318d6 0x18cc35886b50446 0x641d486fb09da 0x29b43948328833f) (w 0x24b414a4713906e 0x77453c8647088e 0x6441b888b0656 0x1a8434680ef059e)))) (q (w 0x1c7e17c83ef05de 0x1e0c323892d1379 0x114c74a808d14da 0xbbc38f88b50832) (w 0xbe41f781b507b2 0x6d403588ef1116 0xbbe17c888b07de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,810745251450986635),(8,98967590600851),(10,1121499123834839191),(12,1581239),(17,14966702233),(19,14967038066),(20,121510666362994),(21,5050889511131666957961147594784857),(23,67103463626397585247453299),(24,8781708649256550039720),(25,8375646064413279936594),(27,896319142465953906),(29,7158160958848662446218),(30,14698045552),(32,1004398935513636999),(33,7969898747490334834823),(34,1035927976699158551),(35,8670956121169920614514),(38,616552778259161797494070288443),(40,1121525515335147634),(46,1017931725836279922),(47,990911227583766667),(49,66498963696978244131782802),(50,1135012671697158205),(52,128104312660038),(53,1058472918575571058),(55,61057211016662830317445259),(56,8117274542246028517515),(58,70730388533078430749868174),(59,75264155639667351533183090),(62,1040454123898986649),(63,80821755969562),(64,1035927975759634514),(68,119857237327894),(69,981886983549616183),(71,1058442131310518411),(74,1117019163639423023),(77,110016824881923523582058572),(81,120409073803376),(82,589330490176081319124530413707),(83,1837537374155579480),(84,119859250470959),(86,9150621010532305518689),(87,8781708621217057087630),(90,117270416639048001968898082),(91,71032767692543465094471831),(92,1135035763588333610),(95,4482954798783622386138471396941964),(97,563009333223759931),(102,4206321569051258929174),(103,262473513392673069347169959946),(104,2150183024130998385228195511517224),(107,1035946122198278258),(109,102816619552880),(110,7084387479604582342682),(111,264949393471234821048244518918),(112,1053905542240329827),(113,8080281956762583310425),(116,435807790716356108556700885127),(117,3689785713937504026653),(118,83569326612506),(127,391845606865551379),(132,118477903405421912725274630),(135,4464630041924447559767),(140,869281049879920779),(141,563016478237351991),(142,58034933298061260633522316),(145,9150287690829002579996),(146,117270269065080568549752849),(147,9298140877039728304144),(148,188591442939127396651307973301886851889700617858416754),(149,614088988508747883508341940279),(150,8781492448434943303822),(151,123313975794438577060413468),(152,544759208005242478348265988236),(153,542275771291717369927320862770),(154,122607359049743),(158,14966857881),(161,62126769430570),(164,279804675381685588071303733258),(170,14942272559708702466054),(171,8670987650767372279981),(172,222846737750257574251306500102),(173,8043645190834743615543),(175,842259452384034928),(180,102265051635847),(182,30226724550561634476802066),(183,999919526887243932),(184,869283248500113467),(186,119859251101793),(187,842273747377684630),(188,563013732276854829),(189,74961444159522582003408951),(190,170161124192880507379636556270046649131042),(191,8154442783510117376146),(192,981886985562406939),(195,2332724721747460407770850443476998),(198,67404108485591896326234134),(204,128108071297046),(207,75262753556458928010436699),(209,864770300808912910),(210,7158178969948167291014),(211,544997681681326127),(216,873790146729820294),(217,873792345753075846),(218,873796743799586950),(219,124804368777350),(224,309519165923802806174831992866),(227,14905419600110310195234),(228,873791246241448070),(229,873793445264703622),(230,1035946121862733938),(233,1004420926685913241),(235,34457595853724774448676870),(236,74962071821752383167799352),(237,8781460923237484789902),(240,1017933924591100018),(245,10847144907794660253702),(246,10847144912192706764806),(248,7869822533871926741820353624195106),(250,463903200903553035),(251,9187519002831188582569),(252,1135035763588268074),(257,7181451341),(258,100065759592474),(259,9150620994039563845728),(260,1035927981128999046),(261,968391028141899890),(263,247617327739705974599488651287),(264,891353100192596835057327996998),(266,7158178958401281769586),(268,1787947744971800582),(269,69823509831537705486270576),(270,129208120172658),(271,119859250954267),(272,9150449853955188408377),(274,1116998272918880313),(275,8634112156672665083962),(280,8634112154473641828406),(284,17531121683048928624328710),(285,1058442681200550027),(286,10994736881380184383498),(288,3948067134974747607087),(290,1058472919313989746),(292,119859250954254),(297,14905446625006609326090),(298,986406525491798130),(299,1004408280489803840),(307,9187550524177672118414),(308,1823976541990764550),(310,76473745564587181741719666),(312,9187577549624263778454),(313,8671010165468115255410),(315,517963990765748283),(316,130845172359183),(317,436899747497435195),(323,9298212981913974210634),(324,119861129666661),(325,1135009367121731631),(326,563012082002829371),(327,9298212975316904575063),(328,1841990940500246534),(339,1000285777286429109445917474850),(341,508963386433069073),(342,37783396411922746918314044),(344,67103500542408130997485714),(346,12953411631),(349,623996741539576004203577925746),(351,9335038907827223019674),(354,16376160370),(355,94012204007450),(356,1121522765482598514),(357,99517682008208),(363,168799163856272483143475468774585410043938),(368,143617366974359995321851920390),(369,11289920813158069854226),(370,616567892562534070508934848722),(372,76171477085573389675790424),(373,100617462112370),(375,571993285255323412202370515056),(376,14362542192),(377,1842020078632157194),(378,102816619585650),(379,100617327632498),(380,102816350888050),(381,71939757272713061050212525),(382,307039356319764441765379637276),(383,819754100241612915),(384,837768498751094899),(390,1040455772025577647),(395,15704219683),(401,2028401910403553474787407386845190),(406,1135036313881764015),(407,1824012830304206920),(424,118210050842771),(425,1245208),(426,1425423),(431,8154384206473894936712),(438,1099002568859426930),(443,17780452845533653648742641614165655570),(448,282280554500904046405469175850),(449,562982392705753130),(450,1747451636638908488),(451,9335052420824390131869),(452,1917034),(458,1837523630058856473),(459,2515266397298923014271456770277404),(467,35737282355225),(470,6107512851),(471,8228117150570334388366),(472,1837523629186318408),(473,968374535333167216),(474,8671014676765061988487),(475,2332724718724998253256490438705158),(476,29922832695026112912244742),(481,1751918947952836614),(482,139102986526891),(483,1103511113872875695),(484,74055451198996002899206298),(487,8043618164839067303952),(488,1769933346462318598),(489,20106683054462959463793746007430594594),(490,8191178623677325320289),(491,2535598340524258100406781188079688),(493,562985691509088281),(498,36272091640008665385730100),(500,2069045965934727234570058742218762),(504,247617025508246573941046968348),(505,126457260597382),(508,544999333499256905),(509,4612231017211802509372),(510,8671010163816297185394),(511,1824007879146037254),(512,61357228578518425515024411),(514,905332936777318548),(516,2312442299146564760276648040136722),(517,1842004685469474822),(519,42041338603895168378948596662213763099),(520,626471408818019940703429697593),(527,9187451394952520015931),(528,12175328519691929477130),(533,981884784526180375),(534,299613227610234533879222730786),(535,4612203994514123972699),(536,20771641892937597656637687404310102050),(538,58830449516621),(542,1753281),(543,121510666264714),(544,67103463356123878815096854),(546,14315123814493904920648),(547,7158178969948368552070),(548,309517352276634317415055220770),(549,119859250470939),(557,76170960576705790703304764),(562,1135012671697059936),(563,616563963184649408843139489906),(565,119859250593819),(566,1135043455740772441),(569,2028466291749516060052333485178886),(570,517967839459205205),(572,1017933926738837618),(574,549711876442984031727257051178),(575,76472712537912401219207283),(577,12470404365078758055954),(578,12470512451469814947858),(579,12470512453668838203410),(581,118211795902578),(582,120410819158130),(583,120410953375858),(584,16616587303057544092882480982233595910),(585,118211661160562),(586,120410684416114),(587,121510397894811),(588,1121516168143847539),(589,981901281160478835),(590,569519521498012310903213572211),(597,1135012669683531824),(598,100065222246415),(599,15053106169082507141192),(601,56630687973431),(602,1139540462661181597),(603,481917599077490714),(604,1823983689890152463),(605,977399330331181209),(606,1581078),(607,9335020892325443477618),(613,136128400828893854692802060166774313271302),(616,1581110),(617,1581209),(618,134702188298408),(620,1121523315976364201),(621,124258908258418),(622,2028389531003566467373077434023942),(624,116004383023126),(625,1751930493898776586),(637,20106906160966786723153420287257755654),(639,517946396431958042),(644,9335174015815440154793),(645,9335174015815440154805),(646,9298276030114096889970),(648,9150454352606544199696),(650,100615717068947),(652,1116998272919207993),(653,864793393506418736),(655,37783175028475312430604314),(656,981902378725490711),(659,50583641997327),(663,247605841542286926641138581510),(664,2170465433734650055646644197867538),(665,8670987650769452753071),(669,508942495175229478),(674,1751932692922064902),(677,552177781555643139800456896654),(681,8228058602125911007374),(682,277331515939561726011110653986),(684,15052993577442286829597),(686,309520072802662002024044462152),(687,1134992875521319005),(688,119859250954262),(689,1117021365884239977),(690,34456525915544701768908806),(691,1139532216458084546),(696,14967062642),(698,8670987648018593210524),(699,15052993577442018426905),(700,19109802622433807865576990167013924910),(701,102816619380850),(709,194620672491619),(710,136905640812658),(711,194621209395299),(712,129208120270962),(713,15705358563),(714,15436898419),(715,15705333875),(720,684626315781546071),(721,39549218641110924383041240562295423091),(722,139104664068210),(723,27202970916779489044348943),(725,7718191139),(731,134154512908402),(735,8523269560994420498492),(736,100617461874802),(737,7158178972145177116786),(738,134705409581170),(739,124808731189362),(740,864793393506418749),(741,1058448728581857422),(742,62126769496105),(748,436899197607362634),(750,9187523508629973655666),(751,139104933027954),(752,13282160193960348811304),(753,297137347494716231541116469282),(754,1382809556954945009567326466928780366997454882),(757,1121515066753458342),(758,134704335839346),(759,136905641074802),(760,986406529451376754),(761,128108541313192),(762,1117027412326383731),(764,1017928977057505394),(765,100615716307003),(766,102816619380883),(769,59380809293866),(771,8338928240844812271730),(772,6494033124651959435403),(773,8597218688323166732438),(776,15906463915),(777,9298276030116244635762),(778,119853277708317),(779,136353803935833),(780,124259646742642),(789,76473745555581632492617842),(790,307045703955184262902748815448),(791,284756435575738605669514952710),(792,13429788191944845393964),(793,136903694655602),(796,9335043409226081976434),(797,9298276011422801903728),(798,8191345281052122964082),(799,8338914727845095194738),(800,1017933926738862194),(804,100059920597039),(805,1121520564580032626),(808,544997683224911928),(810,950359589014364275),(811,3689641575109122867214),(812,1139547610090455154),(817,986407080079450226),(818,1099002568590942322),(819,1134973634403524720),(820,102816619225202),(821,139104932954226),(822,138555109695602),(823,76171366540235082543718515),(824,1139547061005746291),(829,7516946520),(830,13724918087124272185396),(831,112434676561689027270869044),(832,112434676557185976996626482),(833,9335169522659562455155),(834,139104932921458),(835,986406527370879090),(836,16616668450029234759063359578326515718),(837,76473745632143924662911090),(838,986406526230118514),(839,1139547609620979906),(840,1062978718233084019),(841,139104932823154),(842,139104932790386),(843,1139547607942799474),(844,1135043461982617780),(847,1121520564311597170),(848,986391133134307440),(849,1842002486446235662),(853,100063141961775),(857,136904768684149),(860,8191345281054136230002),(863,9003029023752843591794),(864,139103925870706),(865,3689641581156973805602),(866,1035948325248360595),(869,6457139642003507781767),(872,15052993577442018517068),(873,563016481592983602),(874,224307956187220),(875,34457595885251622315941917),(876,14315123789751604543522),(877,2312442301262406305528384630046738),(878,2535548817784198423395765091368994),(879,284756435760206055206260629538),(880,15089887040847405711394),(881,1116992773347344434),(882,468430991934283823),(883,15435751459),(884,2271877479334687806636249575604240),(885,14647165183078376472610),(886,14794739135668052885538),(887,76171514150200526522187891),(888,3186983),(889,569519521387201260215986208883),(890,3186987),(892,2398342472200115019817),(893,9186992020644038402136),(895,76171477274750962304417842),(897,139104932790485),(898,282280554095039643588122443794),(901,70730646814484068185931814),(902,9150404801458388541468),(903,66524815892497),(905,8486322024703603441686),(907,2515266397298923009767857142906908),(909,1139547610358800498),(910,837770147750289523),(912,71939166909345409331716210),(916,1035927977369919527),(919,3187027),(922,7564079388915934544008),(923,8080642278820318175346),(924,873798942822842502),(925,139101979648157),(926,1040433780786274419),(933,9298276025714171052129),(937,80273610948720),(939,1338197175528056898270826382047299242083794978),(942,8670893063630325391475),(943,1116972981198831736),(944,115456573587507),(945,1581231),(946,981904027993620592),(948,16040878255),(949,7158178969947428929650),(950,8634076146574324047986),(952,990912328974811250),(958,69823546729544850863652978),(963,107214867447922),(965,842273747041992818),(966,579423041849184339849221587059),(967,1139547610090717298),(968,1139547610493419634),(971,1103481976277581939),(972,12953321521),(973,117659959230487),(976,9335174009767454777458),(977,70730646814484620961644594),(981,8670974120176542671014),(985,56524034345510701504708722),(989,842273745766760562),(990,409875400350056518),(994,1117010367815032890),(996,1071985915743019023),(998,100609340956698),(1001,534850550383464911527149207686),(1003,981904029939548275),(1005,9187464955233519591538),(1007,842273746907775115),(1009,74055450753084659509764157),(1010,37783396497502685851615297),(1011,11677687867),(1013,842273197487636595),(1015,80273610948704),(1017,98968060395688),(1019,1121520566325100658),(1021,139102986346610),(1023,8191340775807120490610),(1024,1058470171944280203),(1025,58829979664443),(1027,35738087784477),(1029,139104060088434),(1030,105562780344367),(1031,67103315912804819283296390),(1032,1135012671696666671),(1033,1135035763588825200),(1034,1134992875521056829),(1035,563003285842878523),(1036,995415927595483293),(1037,70730204092665331416711215),(1038,69521278273011672465014826),(1039,999917324843294803),(1042,10469777436),(1044,256731570193645609),(1048,819754099772031030),(1055,7158178969947227603058),(1057,7158178974346683564166),(1061,70730351788231059991249010),(1068,517973337956999210),(1069,8486484121854327742506),(1070,9150566947543755718738),(1074,2434168959531839468935591106019362),(1078,139104932905141),(1081,579425458483194323611368767535),(1082,579425458704555252495883436079),(1083,120897157294488381219569714),(1088,58830046847058),(1090,579393721486876025016562384936),(1091,824242854582894678),(1092,1103482525563814038),(1096,4243233054552609906714),(1097,9187514494831434252441),(1100,6494042131851751071879),(1103,9003069580891253350514),(1104,69823804974938738677637293),(1105,134155586125907),(1107,517972787932651562),(1108,1135043459901522009),(1111,8670960626972464095346),(1115,100065222246422),(1119,136901748514855),(1123,9150449853955189211232),(1127,15772401710),(1129,544999333566095415),(1131,1053964373293752467),(1132,88859811129698100147765288),(1133,981886985562406926),(1135,100616656707630),(1137,1098993769947226226),(1140,9335174024612338540658),(1144,8781699616766715854990),(1147,4464621025927757307959),(1150,118209782341767),(1151,864793386929291311),(1153,3948067134974747598862),(1154,4766915968734585979564082393727114),(1155,16643981425),(1156,2031736),(1157,9187518998982763839682),(1158,1121515618656944322),(1159,1117019159009239136),(1160,122105197422659253173608482),(1161,9335174018564219273410),(1163,6107389974),(1164,1117012566838542358),(1165,12550815771),(1166,102261024579611),(1167,1121515617918664857),(1168,76472749431397803013767362),(1169,544999334170386520),(1170,1035947773545725979),(1171,9335110969819709972653),(1172,76472749431397802879500442),(1175,842273747646120104),(1176,1058448728514674830),(1177,463901001410535466),(1178,139104060399773),(1180,1121499123834781831),(1181,100617059221639),(1182,100617059246215),(1183,9150625516330956480680),(1185,62126769504303),(1186,981870488190722141),(1187,98967590625448),(1189,6752310054181652938822),(1190,999917328266371207),(1191,6107389966),(1192,761200153763561526),(1193,481917598943272974),(1194,100617394946216),(1195,544971292731129894),(1196,8191340768109532520602),(1197,842272097640358027),(1198,4464630041924447559718),(1199,12483043386),(1200,1139544860841803970),(1201,3691192334),(1202,98967590600816),(1203,68723839295544),(1204,98967926169768),(1206,1044962122311065775),(1207,136904768675993),(1209,98967590600871),(1210,1134987379708313724),(1211,616561242880162815798276448391),(1212,122060556427459),(1213,2535598340524442599377112110956578),(1214,4243192539750297198647),(1215,8781713157805120503947),(1216,8781442908839042203787),(1218,1121499123834855559),(1219,1117010367546597430),(1220,136905573982361),(1221,292764215570391063),(1222,1116998272918749241),(1224,391848905669009433),(1226,309519770349819128640803627054),(1227,2150183024433192946639856491315210),(1228,8781438400284364046358),(1229,1053968764360220768),(1230,5906292758),(1231,122060220686486),(1232,9335110967619747274927),(1233,9187320822454533054599),(1234,745483),(1235,1841990940970115082),(1236,105563317559360),(1237,1040432130981970062),(1238,1139547609553887346),(1239,20106906190680672175045437277662969890),(1240,8486340029205837258813),(1241,130857387450534),(1242,544997684231585830),(1243,116560246309013),(1244,119857237196827),(1245,123616354697173141394153506),(1247,76171108344353298612043910),(1248,1035930179346415643),(1249,136901748514982),(1250,8486502193434623385754),(1251,102816619372691),(1252,138553096110173),(1253,33853022344527157685223464),(1254,8080642294216836841666),(1255,8486484158686758821927),(1256,8191340775256492564627),(1257,1053945129088696492),(1258,1058470170803527855),(1260,544998782736703544),(1261,9297978736459637071920),(1262,481917598876090382),(1263,9150639008432972570679),(1264,100616455241779),(1265,71939720181062681064751242),(1266,8781474434036165386382),(1267,563016481593065532),(1268,116561655906381),(1269,463924642386993199),(1270,1071985919098314891),(1271,786449),(1272,100609676501021),(1273,66524816007216),(1274,544997684231733304),(1275,16980344949),(1276,122599909056541),(1277,139102986346675),(1279,1139477232688496696),(1280,30226724568591977314271255),(1281,517946946456313882),(1282,69521462717971248150528023),(1283,67404514350056842053427215),(1285,122060489121946),(1286,136905573965977),(1287,1058448728514027575),(1288,58034933298061260633505928),(1290,563012083009683516),(1294,999917328870465671),(1295,66526963794007),(1296,105562780868672),(1298,8634112159971199967296),(1300,8781492448434943303819),(1305,9335110969269954388122),(1308,999917328870744214),(1309,8486502191785355919560),(1310,999919527894032538),(1313,100617461899411),(1314,563016481593032760),(1315,563003285842837578),(1319,68723839270941),(1320,139104932815061),(1322,563012083009732682),(1324,12953297049),(1325,50583642390587),(1326,58830449500202),(1328,3959660566),(1331,385050),(1332,9335124487216131956941),(1334,1425454),(1335,180241),(1336,5838921754),(1337,9335052420824926757018),(1340,1425430),(1341,14831853656),(1344,56630755123222),(1345,68725987016733),(1346,100616656593031),(1347,48384350666807),(1352,8781695141208057913558),(1355,544997684231815238),(1356,14161469587),(1357,15772475614),(1358,136904701575337),(1360,47832514355250),(1363,481935191867539503),(1365,75264635106374136964137102),(1370,8670969634721743126733),(1374,68725987041368),(1375,14563418204),(1378,1121499123834757255),(1380,213009),(1381,35737819283481),(1382,58034933298057412141482119),(1383,130304208887976),(1386,68723436568605),(1387,35738087735325),(1388,56630755123282),(1389,8080547703228344787078),(1393,123617277192009961460531234),(1403,12282150963),(1405,1040454121751462041),(1408,8523395679382683443335),(1409,105565397712943),(1410,3691200537),(1411,9298230999068712870090),(1413,999917878962077719),(1415,134697892724818),(1416,277330306866150144393750085666),(1419,10402586679),(1420,1004420377198420115),(1422,8633913931764177690667),(1423,47832715681821),(1425,517963990765748250),(1426,307042983687456028022492430370),(1429,563013732679901276),(1430,8486502173637977514081),(1434,1121515067021893786),(1435,9187550532427432255689),(1442,1139531660124684344),(1444,127005875314838),(1445,102158438020457321854566470),(1447,106114684526737),(1448,614426),(1449,999917878961684551),(1452,4612231017211802509404),(1457,1071983720075436198),(1460,120409074057373),(1462,8523395679932774531207),(1464,262473513392659557448776220682),(1465,102815746990219),(1467,63475173277808086433841299),(1468,128108541304966),(1469,68723839295536),(1471,4612231007314788229180),(1473,129205167038618),(1474,999917878961135639),(1475,134704335314994),(1477,999920078253408331),(1481,8191327264457543311495),(1482,9187519002281500024982),(1483,986391134678147211),(1485,63227757641747),(1487,8597218688323234226386),(1490,139103993299117),(1492,139104932921525),(1493,139104932823221),(1496,1139540463063883979),(1499,247606446115881703097323814922),(1501,102816619602074),(1503,1053962172055650362),(1506,837732760126152755),(1509,68727597441077),(1514,59927343505434),(1516,1040428282691068039),(1517,1269774),(1522,9335169523761758757043),(1524,517946396431925270),(1525,123616834470152191827386402),(1526,544992186337779753),(1527,5838921742),(1529,12953297041),(1535,50033618018359),(1539,481939041164943371),(1540,1237018),(1545,517963990832963606),(1546,517963990832963654),(1547,8191345281055679102990),(1548,71939720181063231424790694),(1549,139104932790453),(1553,1581105),(1556,702614322790490168),(1561,102816082509963),(1562,1490998),(1563,12214607926),(1565,136903627317353),(1566,1058448728716075162),(1568,80273610948721),(1571,66524816048153),(1573,68725651284021),(1574,117269494144196338226946082),(1576,7383104138712821802452667733532716),(1577,35738087759897),(1578,122105197422654854925770786),(1580,120409073991837),(1589,12550750355),(1590,6107144206),(1591,8006855301971831169081),(1593,4243233079294842822703),(1601,8486502191235264069766),(1602,8634076146574324023435),(1606,8228121655819296432297),(1608,127005875363990),(1610,138554371711148),(1613,1071953480082612263),(1614,1139544860774793372),(1616,517946396499173414),(1617,508942495712141337),(1618,1049460773398061206),(1620,563016481593163832),(1625,1035927976296177703),(1626,139102986543277),(1628,139104597393589),(1631,1139544861110395091),(1632,1071985919098724522),(1634,12885827648),(1635,463901001343385614),(1636,1572928),(1642,385046),(1643,3691372569),(1646,463901001410535438),(1647,12885696576),(1649,62126769537071),(1650,1179745),(1651,1597537),(1652,116561924391106),(1653,1753174),(1655,15435874401),(1656,56630687907854),(1657,102265051283483),(1658,12483526683),(1659,1035889492785446926),(1660,14362091606),(1661,562985691509047338),(1669,102265051160603),(1671,8781523980229606236333),(1672,12953444497),(1675,824256600088977543),(1676,9664462870),(1677,8781690634858845749382),(1679,1053944574902657067),(1680,995415378779332754),(1681,139104597393580),(1682,139103925796981),(1685,1139539913509036205),(1686,102816082665626),(1689,14630527066),(1691,9150566928848098377817),(1694,131407344877615),(1697,13355270158),(1698,8634076146023963771018),(1700,8670987648018593210506),(1703,954879131560116373),(1704,9799024774),(1706,102816216883354),(1707,106114617385105),(1710,1179744),(1712,144),(1717,3959660558),(1718,8228121655819296432294),(1721,8670969634721742692491),(1723,1067475718978773158),(1725,544997684567400496),(1728,139104932954293),(1729,58830046847002),(1731,486447590205251631),(1734,136904701575369),(1736,517972787932479526),(1737,1121518367436062921),(1738,136349643120727),(1742,999917878961627271),(1743,136353804386393),(1745,119856431587350),(1747,10201341976),(1751,12483174458),(1752,15772401839),(1755,1071984816164249742),(1756,139103993290957),(1757,127557711364185),(1759,15503966383),(1761,3691192337),(1764,517972787999858726),(1765,1053895645226123278),(1768,57181517570086),(1772,8486502191231237406803),(1777,1121530459916198038),(1781,2064508),(1782,1121523862846480534),(1793,102816283811987),(1795,118209782366361),(1799,124806650757288),(1803,544992183451983894),(1818,12953264273),(1838,999919527893614667),(1842,589325654546643882297691291803),(1844,517946396499173398),(1846,100617059377302),(1849,873798944970449034),(1853,119853948862539),(1854,1053895095537590298),(1855,8633913996085943459883),(1856,98967590600800),(1862,130305751867434),(1866,4966629423),(1868,47832514355238),(1875,90068884541281916531621932),(1878,1004423119869763607),(1879,1103488573884522677),(1883,1237039),(1889,52780920610863),(1899,1785946),(1902,127005875183751),(1903,837770148085809267),(1904,102816485163155),(1909,16912449649),(1910,138554169466976),(1912,1269807),(1914,1237006),(1915,563012083009732650),(1916,270248417060904986),(1920,10133921821),(1922,106114617417873),(1924,292766415130648598),(1925,436899197137412125),(1926,10884029392041627942946),(1927,139102986281131),(1929,11878801468),(1930,3691102215),(1932,563012080190840879),(1934,2029367053930761338907),(1938,563013731606028348),(1939,481918149437308975),(1940,126451354099783),(1941,168799994745461830155495944966730982686754),(1945,950361788171845811),(1948,1071985917487882413),(1950,4612203994514123972650),(1956,139104932937909),(1958,136904701452441),(1959,517972787932512298),(1960,136349643186268),(1961,123314861323729655803740198),(1962,19940691821695221934719340174572306466),(1963,6107389999),(1966,1053962166082437179),(1972,119857237327899),(1974,1040455773166362759),(1977,102816082534539),(1978,1139531659721982002),(1982,102808095744022),(1983,842257796472168470),(1986,16643981409),(1987,58830382391325),(1990,16912449633),(1991,960678044181140015910979174434),(1993,1425434),(1994,1117012566838542363),(1995,1135026965348057115),(1998,15704342625),(2000,3154403342),(2004,8780897904556331155471),(2005,136903694819497),(2006,66524816048183),(2007,102815948292142),(2008,79171280396347),(2012,1071952929924194439),(2016,1139532215182966941),(2018,1269777),(2019,12281315375),(2023,102265051283470),(2026,481918149437284378),(2027,117657945514073),(2030,2250768515762013560846),(2033,8121000024),(2034,50031470288921),(2035,119853210361903),(2036,119859250462767),(2040,53332421484570),(2052,8486367065094702358570),(2057,20106885878558996460207921833785753618),(2086,1523770),(2089,12953395246),(2091,15503966254),(2093,7158178974346951868550),(2098,127005875372207),(2099,1062978719843737770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574725 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222c3a985c31c05 0x2c08c80888e3f 0xdca044c0ef0e3e 0x1c7c04486a10d0e) (w 0x466350868c8113 0x22d47b489450a49 0x1a1c40f85848d0f 0x231452c8687928a)) (q (w 0x1c7e0448119004e 0xb3c53687290655 0x1ea407a8371107e 0x6441b888b0e3e) (w 0x57c34388c48e3f 0x22408c80270e3e 0x170c48d807e8d0f 0x5fa03fc88b0ea6))) (q (q (w 0x13a4275805f0916 0x2c013837105de 0x22408c807f0d0e 0xa436388128017) (w 0x13ac2f6800b00d6 0x46403f868705de 0x2e1b880270112 0x81202fcb050f51)) (q (w 0x2c09f84d30032 0x1cd41af87708017 0x231422f8783033a 0x198c12a888b0976) (w 0x9c24784eb005a 0x2c00c883700be 0x14001816b1812 0x17a016c13f0016)))) (q (q (q (w 0x6441b802d14b2 0x3d47bf402d827e 0x22d40cf88f9068a 0x231400c88370f52) (w 0x19ea02fc4d3005a 0x198c29f84ed0a8e 0x2c016805f091e 0x29ec29f400b804e)) (q (w 0x198c276848f004e 0xbd408b8336805b 0xb04320896480bf 0x2b342c98a6d057a) (w 0x305c2218423013a 0x117c2b589210f06 0x2a0c1ec83ef11f6 0x253408884bb09d6))) (q (q (w 0x58c3e58b050f52 0x2c445802d027e 0x198c2768255118a 0x123c50e805f106e) (w 0x20fc536402d804e 0x1a8408c80ef19aa 0xd52016c88b005a 0x22044a28dcb0ed6)) (q (w 0x222c1f9821d11de 0xf64462802d116a 0x9c27284e908e2 0x3dcc4a2888080bf) (w 0x2540ec8a6d11de 0x22d443580ad044a 0x188c2ee861e80d7 0x105447783d704a2))))) (q (q (q (q (w 0x235452388810826 0x23ec2a6869b08e2 0x101c03586fb0d26 0x1d4c02f83f507d6) (w 0xa400588c5116a 0x13a427284710926 0x335202fc02d004e 0x29b466e8c4d09c6)) (q (w 0x23bc625844d1262 0x23ec20d84190a9a 0x235437d86950bb2 0x231445a886b0ffa) (w 0x1ae01688e70016 0x8a42ec8b4503f1 0xa7447782930832 0x2544f981d914da))) (q (q (w 0x20dc03588f9044a 0x86c6ce80370072 0x1394238802900be 0x22d4435802709d2) (w 0x9e00588c5005a 0xf0c0a68b510759 0x161422c8445134a 0x13b43fe88d5002e)) (q (w 0x231401688b5004e 0x1dac2bd8764806f 0x222c30a87cb02be 0x9c27688c5005a) (w 0x1d841934027806e 0x3bc7be402d8d4e 0x4fc41f4037804e 0x444077888b031e)))) (q (q (q (w 0xcfc3d44039804e 0x2c43580370072 0x3adc013400b906e 0x29e2005c00b14da) (w 0x9c077800b01b6 0x9e00c8b028017 0x2ba01bc57f0ffd 0x15fc4e840398c8a)) (q (w 0x1ae32282fa80bf 0x271203fc57f1095 0x191405240898afe 0x2be04b8290814b) (w 0xe8a08cc2010669 0x5ae0c8815f9fba 0x21a4427811b11e5 0xbaa0bfc8f5106a))) (q (q (w 0x2bec08589690b46 0x7dc76e8c9120ca 0x15fc36689ab03fa 0x52c0b6419f8046) (w 0x13541b841d9831e 0xc3c1308b1083ef 0x1aa41d083a508b2 0xd0440481f98d4e)) (q (w 0x123c29f42059076 0x9561e183848437 0x8e202ec05d0c7d 0x106452e85ff04be) (w 0x19a43dd833284bf 0x13b44ce42ef85ea 0xcde4f0836485f7 0x78417b85871295)))))) (q (q (q (q (q (w 0x2b6433988a286bf 0x107460343f59246 0x105627186d8880f 0x1ff446a885106f2) (w 0xd8c02c83648837 0x39401f875286c7 0xfe0cb81370276 0xb3209dc57f1ae5)) (q (w 0x1be1278f3900de 0xe942c4837b0bc9 0x23bc4f98b7b0746 0x2142221c7fd11aa) (w 0x1e0a245c46b1406 0x144c0278087007e 0x63c67580ef09c6 0x11ac3fe819114e2))) (q (q (w 0x172446a87fd0db2 0x24c1e1408b8116 0xf0c36c4493888a 0x177670780308bb3) (w 0x6ce0d98ce70fdd 0xa4216bc2d710b1 0x115412a45ed82a2 0x36422ffc4ef09ea)) (q (w 0x15bc0b7461583ba 0x93c4bf416f92f2 0x187e5e28836849f 0x142e5d585730a15) (w 0x9522b9c1fd1dbd 0x10cc02b84770a0a 0x64452d8f0b0b0a 0xa441ca42558a9e)))) (q (q (q (w 0x3c43ea882f0a9f 0x269466a8cd701e6 0x2640a682908cc7 0xe544d38193031e) (w 0x19a64d287d5105e 0x19ee3bd87670a9d 0x2644d4814d1e0a 0x370c4b1833f031e)) (q (w 0x198c536866901ea 0x1dda343c11f134a 0x56c53686a19e0a 0x10ac4158cd514de) (w 0x1dda343c11f0d0e 0x29bc0ad8a6d1a22 0x47c215882b19aa 0x1ec40a6854e82b7))) (q (q (w 0x3f940c780990f86 0x269433480f512c6 0x26a20adc68702b6 0xa644cc867b0586) (w 0x21404c81dd05ba 0x370c4b18329064e 0x198c3348a6d01ea 0x217a2a7c11f134a)) (q (w 0x77414c89990586 0xca453680850eee 0x20ac66a819314de 0x1b340ad854f0856) (w 0x135c2f5415b823e 0x15fc69944d79dbe 0x2640a683c28a9f 0x26944d38193031e))))) (q (q (q (q (w 0x6f422e89ca8cc7 0xe1433181bb0372 0x141c2818455072a 0x245c04c82e08373) (w 0xada0ddc9a50326 0x1c040a98f571592 0x4841e182e1074a 0x196c24081bb01e6)) (q (w 0x7143f8845d0cba 0x167c2cc81c3037e 0x4864d283190372 0xe541c287fd0cc5) (w 0x11742a4845911aa 0x11544d481210b0a 0x15c40ad80190a9e 0x18ba090c11f0afe))) (q (q (w 0x51c636815b8132 0x56e0ad8190828f 0x7f464889c309ad 0x23520dcc57f0ae2) (w 0x6e401141bb88ba 0x12620dec1211b4e 0x144c5bc84e71532 0x8c089893d12de)) (q (w 0x15fc2b881bd1b4e 0xb1c11341bd8242 0x152c14b823b043e 0x12c05880b3032e) (w 0xf3425881370272 0x2a64330849b0e72 0x24f436683bf08e2 0x1ce44ad83008097)))) (q (q (q (w 0x101406989b70622 0x139c1dd83f3079a 0x381c49e82cf0096 0x44c011857f0ae2) (w 0x372c699404b83a6 0x217c0a9883c8163 0x12e03e804a8167 0x226404f85150ea5)) (q (w 0x1e415e80bb0262 0x1b1c4e48127032e 0xcd203ec5470046 0x1f62fa807d12e6) (w 0x2724093819700c5 0xccc173831113f6 0x117c2a3807d1486 0x12c276845d0b0a))) (q (q (w 0x15fc2b8811303a6 0x12e0908da7037a 0x18e0c7820f02b5 0x1b0a03ec3c30889) (w 0x7da069c2db1f52 0x4b44b789891b6e 0x4c63668023010a 0x306c09b81971391)) (q (w 0x25bc4c488f1062a 0x4de011857f0d9a 0x264084c3d10211 0x4e64d2894f122e) (w 0x12e22e804b106d 0x16120adc13f1dc1 0x6fe1c281bd8a02 0x23543e58945028d))))))) (q (q (q (q (q (q (w 0x14041c241478ffa 0x70e4d284e31402 0xa4424981bd0761 0x64c0c78099029a) (w 0x23e446a87fd0386 0x269422a845908ba 0x116403141bd8096 0x64c077803e80c7)) (q (w 0x4fc2358c330262 0x23543fe814700c6 0x8c0de85131ac2 0x116422e81211b4e) (w 0x12e2bf85710096 0x64427f82290269 0xdec10686e88243 0x3eb44f9895706f2))) (q (q (w 0x15fc0258d328263 0x1de416188608097 0xa74011808d0d86 0x1fb409080ed129e) (w 0x2322090c153117a 0x142c46084d50822 0x1f044658c910666 0x1f345bd83a501de)) (q (w 0x54c43e891713f2 0x484416801910c2 0x3a042bf85711156 0x1c7415e88c50096) (w 0x211c090882d053a 0x12c2bf85711156 0x8a457b8368828f 0x253c48b813501de)))) (q (q (q (w 0x22ac090882d02a6 0x486025857f0ae2 0x211c09081471f61 0x3e4c025857f1156) (w 0x12c455884702a6 0x3b0c43041218afe 0x3a020a3c04b0032 0x51c5368c8d1a1e)) (q (w 0x12c5dd887d0d9a 0x51e0908191027e 0x173a0decd2d1d01 0x195a0e2c20107de) (w 0x6443088bd0fda 0xd3c1d241d38096 0x32340de41f79192 0x4fc5dd81d314da))) (q (q (w 0x51c025812110fa 0x266c30241478322 0xa6446181fd0832 0x4d45368229049a) (w 0x1b340a38085013a 0x15fc02588ab0ae2 0x1b2405c41478242 0x180c3118e7d0a8e)) (q (w 0x56c45582291186 0x2f640f987ef1d02 0x230c20c86051336 0x1de4114823f0496) (w 0x23409a82990b96 0x56e45586cd010a 0x6960f981ff0349 0x230c2e784191a85))))) (q (q (q (q (w 0x1b340d287ab0b2e 0x266c12f41a590fa 0x6942ca85331186 0x64408080fb027e) (w 0xd64536815b0326 0x56e455882d134a 0x9d466b80230f3d 0x15c40a3882d02b6)) (q (w 0x51e090804b0afe 0x335c4168657004d 0x29b4011809d0f3e 0xa7402588bd0fda) (w 0x229c4614027828e 0xe8c5b98bb70aea 0x23040fd82850fde 0xd440dc89c30b2a))) (q (q (w 0x22f42b8834b068e 0x51c14e812106b2 0x64430802704ea 0x15fc02588ab134a) (w 0x21840a3829d074a 0xa740fb804b0032 0x12c00c8861028e 0x35547e2877882b7)) (q (w 0x1e7c0898177057a 0x51c090804b02b6 0xf1c73e415b804e 0x232463781371312) (w 0x154c43089f3074a 0x3bc3bc82c3057a 0x6440c78ac9010a 0x51c14e81211156)))) (q (q (q (w 0x12c0ad882d004e 0xc4c4b441378afe 0xdcc1b889890446 0x21844f988c912de) (w 0x4dc09f89b914b2 0x20b40a3829d0242 0x4862bf804b02b6 0x34641618acb10c1)) (q (w 0x20b4090879f01ea 0x51c14e802702b6 0x32cc19540278096 0x1f4409187ca8097) (w 0x48e1f58ce88243 0x2562093c127079d 0x109c79c4137884a 0x56e40c88ae828f))) (q (q (w 0x5de0db81b50a19 0x33a20d2c5930c25 0x6e6013899f1472 0x1b3a0dec2b30db1) (w 0x1b841d841d3804e 0x25bc6d38c6e83ef 0x129c1f241ff8d6a 0x147c1568c4b08b2)) (q (w 0xdfc2a68abd1e4a 0xaa432b420f9fe2 0x63c5c285248447 0x1cac2104285804e) (w 0x1e6466e42ad8432 0x245c22a81c2858f 0x1b441fb84cc85c3 0x1102173c55b095e)))))) (q (q (q (q (q (w 0x264205434b827e 0xf1e0778036877f 0x36421e7c14d031d 0x1812202c01d003e) (w 0x211a208c05900b6 0x109e430882d1e12 0x3f5a240c2131051 0x126e3cf8493804e)) (q (w 0x12c601381991b75 0x13564d08fab19d1 0x1ac226bc0270b01 0x8fc53644e79d5e) (w 0x141e0138cea8a07 0x4d2285c1670fbd 0x15bc74085531e1e 0x107a09ac0851836))) (q (q (w 0xec409a8deb0872 0x2645368d190522 0x33543e0814f0296 0x211c4fc818f0326) (w 0x22f43f68d9f09da 0x6443084f309fa 0x9c44d849b01ee 0x168409f8a06826b)) (q (w 0x3dc462818f0326 0x226c09a84e70936 0x9c6cf887d09ae 0x2182273c49309da) (w 0x34c68c87c117e6 0x211c0768193028a 0x3e445e87ed0d9a 0x3a02279c0271136)))) (q (q (q (w 0x4fc69684fd966a 0x13cc66a80ed14da 0x13b4273882d01f2 0x124c44d849b1b3e) (w 0x3dc25840f9804e 0x9c249889b01f2 0x139e2b880f98936 0x1a4c3c885e70acd)) (q (w 0x124c09a84e689e7 0x18cc0cd83ae826b 0x1f043bc899110c2 0x514042808d14da) (w 0x3dc076819319aa 0xebe42380271136 0xebc41684b10269 0x3dc07c8d9f09da))) (q (q (w 0x9c249889b0936 0x335409f8fae826b 0x126c07b8e81031e 0x4d431984931136) (w 0x13b40138d9f01f2 0x226c24d80f70962 0x22c207cc0270926 0x267209ac7e9019a)) (q (w 0x33447540f781ee 0x124e2b787c0875f 0x29b2197c455065d 0x1384016449b941e) (w 0x12c655e87ae805b 0x3a62270c6df1829 0x10e426544e784f2 0x16141fb801f00a6))))) (q (q (q (q (w 0x22ac266818f0326 0x132e60987e9115a 0x3de07c80f70a0d 0x17a42c88a911539) (w 0x242a07cc0270d9a 0x108c29a82730fee 0x3e42c88031077a 0x1a46f640f98d9a)) (q (w 0x2d2c3978384899b 0x161421c855708b2 0x3de07b83528a1b 0x24c0c8805b19e1) (w 0x10e422c8ad9076e 0xede54085850206 0x3b74648810b0b45 0x1b340c980851356))) (q (q (w 0x14560fe80f7004e 0x130c5a48033127d 0x3dc011851501de 0x147e01386168067) (w 0x263443084e70749 0x147c273cbef0d9a 0x9c2838033130e 0x14960778c908067)) (q (w 0x145607b80230a2a 0x2674299c1051869 0x139c416454b8a2a 0x141c019854a89cf) (w 0x76c49387c88067 0x141e04286cd1836 0x20dc2a284570709 0x152e41787d51042)))) (q (q (q (w 0x21040cb88190305 0xb341d18b7b00ca 0x117430f42cd853a 0xa640ee854f8656) (w 0x1ac418a854b059a 0x4fc07b86cd03b6 0x64c04c8085031e 0xe467242cd9bd6)) (q (w 0x2142838d8d059a 0xc5666f8a9d0326 0xb6c16e88490bb1 0xcac19c833d035a) (w 0x1d40ee8c371d32 0x1b3460d81db04b2 0x2640c78053010a 0x9660138ceb0326))) (q (q (w 0x1d40ee854f0a95 0x2a7412c8d8d059a 0x26418a8085031e 0x76a03accdf0326) (w 0x1d412ccb351a5a 0x63c0c9813f010a 0x30da03aca9d0d9a 0x13bc27a8075020a)) (q (w 0x1d6276802719d6 0x1de4423812d09f9 0x29bc04280d3027e 0x20b40828bef14e2) (w 0x1d443087ed117a 0x33ac01186cd0b02 0x13b454e80270a2a 0x962019c0f70066)))))))) (q (q (q (q (q (q (q (w 0x247445540758d9a 0x9c4ce8cea84b3 0x145467585330066 0xe742bc4033804e) (w 0x65218ace69059b 0x1bdc1e88093029e 0x39a4195834303d6 0x1cf449f419585b6)) (q (w 0xef40d9862083d7 0x13dc4ce44fd8026 0x14560828be88a0f 0x11742a5c03d0ea5) (w 0x419a2a7c0270b02 0x7740088d770486 0xf8c08589b51cda 0x21f446087ef0076))) (q (q (w 0x24f42a5854f1192 0x8c2ca85811002 0xeda008c02701ee 0x117430b88e711aa) (w 0x44273854f8dce 0x46013803319d6 0x13f6366800909f9 0x1c743778d2b0fe5)) (q (w 0x165407b803b1ce6 0x25947dc87528aa7 0x1b0a2b8c6cd007a 0x187c41b8aa1059a) (w 0x1b9c22e886b11aa 0x33ac07b802304ea 0x17dc82680270066 0x200400884fd0aa6)))) (q (q (q (w 0xcc2ca80270b02 0x1b0a166c0f70046 0x211c4168105062a 0xb3443087ed117a) (w 0x17dc13a8ceb0aa6 0x8c40084fd0022 0x1654013858101ee 0x13543f942cd8066)) (q (w 0x2eac48f8c3d0e06 0xcb466085390a5a 0xb34126815713aa 0x1604400801109fa) (w 0x3dc01180270d9a 0xcd2008c0330b2a 0x1a42f541578c2a 0x133419a40698d6a))) (q (q (w 0x1a4276899d01de 0x64a166c3e300d3 0x22ac75680d381a6 0x21403a44cd92fa) (w 0x1d60c78193027e 0x20bc08287d5076d 0x9c67c44d5820a 0x76c16686168aa7)) (q (w 0x8c3668193010a 0x23ca166c02701ee 0x1a44aa415782ae 0xb3407784c502ae) (w 0x442a984f719de 0x3dc011871d0066 0x3f8c37383b680d3 0x2224138415799de))))) (q (q (q (q (w 0x267407781571212 0x1c74019855300d2 0x3742034c0f70046 0x1ad476f85d103ba) (w 0xcc2768cef0c2e 0x4ca166c1d5004e 0x19cc167830108ba 0x55c4848de30666)) (q (w 0x154c166899d01de 0x8c01380330b02 0x1a603481d501ee 0x8c034845d01b5) (w 0x138445a406981ee 0xc4c76f41338ffa 0x7742e883310d5e 0x43c6c885ad1192))) (q (q (w 0x55e013889b07c6 0x43c6c888bf1191 0x23144cd815707c6 0x1a444d88c31182) (w 0x1a600880270066 0x34a0abc4d51339 0x23544288837020a 0x33ac366886b0ffa)) (q (w 0x34e034845d004e 0x20b44cd84cd108d 0x34c43087ed117a 0x33ac00880330d9a) (w 0x1ad2069c02700d2 0x281447580750332 0xf0c3a0419981ee 0x2fbc10881e90126)))) (q (q (q (w 0x235441b85891b22 0xf8c22e8b9b11de 0x13b427b84f50332 0x1b9c06980f70046) (w 0x9c0348ceb0022 0x135467741998066 0x33ac0198199133a 0x99a0ccc02700d2)) (q (w 0x4145f78075010a 0x2a1c27680758d9a 0x8c08783e31192 0x34c0138ceb01ee) (w 0xcc46080111186 0x1a40cc882d118a 0x68c32b8a208023 0x1a65368033901a))) (q (q (w 0x215a069c26918a9 0x66645d883b17fe 0x4407b8d571ac1 0x1c4b98d1a8023) (w 0x8a003c0270d9a 0xcc2008c0f70022 0x68e00881fd05d6 0x18b2108c98d1851)) (q (w 0xd04784426789ee 0x169444f86c0859b 0x20e2198c0110ff6 0x1316419882f0c5a) (w 0x1cec7e0891f11d1 0x133600880f70d26 0x230c26ac37f12f5 0x23142bac8cb0aa7)))))) (q (q (q (q (q (w 0x1b1a2bcc7ed117a 0xdb600885a506da 0x68c61a8cf514e1 0x3dc0138ceb0046) (w 0x383c15e8d6c8aff 0x1b340fe89b3127e 0x1e70780068b03 0x9c6758d0b14e1)) (q (w 0x1c15e9065186e 0x3dc6b080230afe 0x1041fe8c188aff 0x1b340e781f30582) (w 0x3dc0118011004e 0x444fc8256839f 0x73c2bf87c1108e 0x15bc3fd41f39ac2))) (q (q (w 0xcc422e863a87fb 0x15fe07b80230346 0x35840cb807b0311 0x18cc28b891f1032) (w 0x7cc07384d70afe 0x3dc01181a30f0e 0x263421340e78022 0x68c073882d020a)) (q (w 0x9c67580f70046 0x37ac0be86528313 0xcc44628eed0ba2 0x1a6c028858d0d5e) (w 0x1fb445e88470312 0x4418180e710c2 0x14b41e4869880a3 0x1afc695861b0a72)))) (q (q (q (w 0x164401882431142 0x8c00880270d9a 0x39e26b800701ee 0x3dc01185811ac1) (w 0x2fbc61a418980a2 0xa5c042802719d6 0x15bc3648acf04de 0x135c07b80230d9a)) (q (w 0x337c47b812a8347 0x68c6f58c350c76 0x1c0138ceb0312 0x39e0f9805101ce) (w 0x33ac073818909cd 0x19c2a140e7804e 0xbdc0da85c715b6 0x67c57d89b31032))) (q (q (w 0x3b740fe8f4d1142 0x8c00880270d9a 0x20da033c4d701ee 0x1f54410883509aa) (w 0x2fa095c823105e 0x4fc0c240bf832e 0xaf409580bf14e2 0x33ac6b0819700f2)) (q (w 0x8c07c869b004e 0x1e1c2668deb01ee 0x1c0f9801100ce 0x1e26b80e700a2) (w 0x1e00381cf1ac1 0xbac2d28cbf0b6d 0x136a028c4d70022 0x383c3f985dd0a6a))))) (q (q (q (q (w 0x1872033c0110d9a 0x19c12186371762 0x3dc01186cd00a2 0x6cc14a405189ae) (w 0x8c36682c10476 0x7bc0858d6101ee 0x14403cce6d150a 0x8ea028c0f70046)) (q (w 0x44336803b1e26 0x39ca05fc0f70046 0x2840bb80e785ee 0x2fc0338039011e) (w 0x8c6b0825700ca 0x14433684d701ee 0x1bc11d40398022 0xec49e8adb0852))) (q (q (w 0x135c07b80230d9a 0x42c0ae8b768077 0x3a40bb849505ee 0xec03382bd011e) (w 0x8c01c8d61032e 0x14433684d701ee 0x3dc01180790022 0x6dc24a88e28073)) (q (w 0x7542d2836d014a 0x135c07b80230022 0x8c493806a8077 0xea028c4d701ee) (w 0x135c02880670412 0xd455f80428077 0x202c188860f0536 0x151c29585670b6e)))) (q (q (q (w 0x19c1b685a50d9a 0x8c01d80a100a2 0xe43c38d6101ee 0xd626b80070022) (w 0x14403380110ff5 0x2c7c416403b89ae 0xec01a88470f82 0x1c01c802719d6)) (q (w 0x135c008806707fa 0xd6003803900a2 0xb0411d845d0ae1 0x135c07b80231ac2) (w 0xe4028803503a2 0x844423403b800e 0xe400882570076 0x57407281828077))) (q (q (w 0x72401d856f032e 0xd416080410476 0x135c07b80231ac2 0xd600880390f0e) (w 0x141c01dc805075d 0x33ac28e80110083 0x33ac29984d7004e 0xe4021c007004e)) (q (w 0xd9c0f4840a80a3 0x121c0c683290e66 0x133c16c829d09e2 0xf8c193839f005a) (w 0x20b44c6837f0a66 0x1fb442388c11192 0xd46f5805110c2 0x3dc01180110072))))))) (q (q (q (q (q (q (w 0x9c67584d70a3a 0x18d4345402d800e 0x1a541628517123e 0xd600880f70bbe) (w 0x117c3bf87670199 0x33ac26b851d0022 0x1aba01cc007004e 0x18cc2c685170be6)) (q (w 0x14607b801103a2 0x4404780e70395 0x3232032c0f7127a 0x14403280670582) (w 0x14607b84d70046 0x1961e0800f09f9 0x6c413885c51001 0x44199833505ee))) (q (q (w 0x8c49e84d700ca 0xe4232406781ee 0xd4028806701de 0x135c032802d000e) (w 0xe6015899c806b 0x1c016851d01ee 0x9c67580350a66 0x332016c01109ae)) (q (w 0xb43f688c10a66 0x135c28e8011006a 0xb6003802719d6 0xbf201ac00719dd) (w 0x2144250850d13e2 0x3f8c22c845519be 0x24242c2845d15b2 0x33ac28e83e30a3e)))) (q (q (q (w 0x4401a802709ae 0x72c64d89b480a3 0x65c15e80e9118a 0x170474089ef0ef2) (w 0x3343e080ef1cda 0x230446489f107c6 0x21843f6887d108e 0x3dc01186cd00a2)) (q (w 0x7840138ceb0a3a 0x44003802d0b26 0x139c021805189ae 0x10e028802719d6) (w 0x344f2898103b5 0x1432028c6cd013e 0x17446f586b509da 0x16cc2d885990e36))) (q (q (w 0x334077833503ba 0x1474373803507c6 0x135c008802719d6 0x357201ac043000e) (w 0x24f401a87ef00a2 0x8c008869f03c2 0x135c016859301ee 0x143201ac043000e)) (q (w 0x26742638a87105e 0x204238878f1bd6 0x147400880f70056 0x9c01a859319d6) (w 0x10c00384d7005a 0x20b475680cc8057 0xac016c7ed1182 0x33ac28e8011006a))))) (q (q (q (q (w 0x1e00384d7004e 0x1ecc2fc85370f15 0x15ea015c011036e 0x2e5c68b802b1632) (w 0x8c008802705ea 0x3e12015c4d701ee 0x9c675899d09ee 0xac0138ceb0a66)) (q (w 0x3c3446c4035800e 0x33ac01a84e68087 0xd601380070056 0x33ac07b80750045) (w 0x22dc028c2fb004e 0x1c013802b19d6 0x399410a4065806a 0x28a409682bd0142))) (q (q (w 0x8c00886cd047e 0x20c2011c4d701ee 0x13b40088633153a 0x33ac4138023133a) (w 0x19402880270056 0xd4003802719d6 0x9c0158ceb0a66 0xac61a4023800e)) (q (w 0x41401c4051800e 0x147400880f700a2 0x9c0118ceb09ae 0xb401a80070056) (w 0x135c28e80110046 0x9c003802b19d6 0x1c09e80f6800f 0x4614f8380800f)))) (q (q (q (w 0x8e2c782910e7d 0xa02013c2910da9 0x2372015c283163a 0x3ac415402d9fc6) (w 0x20bc3ea88210f6a 0x14940c74035905a 0x208422c81c28073 0x14622a884910aa)) (q (w 0x237441c85831401 0x166404d88d080cb 0x46c46540678e92 0x117c098406b905a) (w 0x19dc46981ec80df 0x1d1c1d886f70bc2 0xa8c010829107a2 0x1d60038db08043))) (q (q (w 0x211a03cc21d19d5 0xeb41e1405180a2 0x20bc41a83850832 0x138c033409b934a) (w 0x152422c809b05c2 0xc5c22a852700ca 0x64404c818f134a 0x1164809888080cb)) (q (w 0x212442a884f143e 0x3e5c22a854d157a 0x19e12c8153029a 0x1e204dc82f019d) (w 0x1c54d4079820a 0x1c3c1bd82a68143 0x2961e18269024a 0x31c17184b90e11)))))) (q (q (q (q (q (w 0x1f1455e40bf860e 0x205c41640cf908e 0x324405b89aa81cb 0x299c01c8a6c816f) (w 0x1052073c1530073 0xdec1bc80550566 0xda4361894f122e 0x20e447c82db06ca)) (q (w 0x3a60a988dd100a 0x3ae17085051401 0xe441b80f7922e 0x23543fe8851118a) (w 0x3e623588f9116a 0x36ba085c0071b7d 0x6f2073ced701ce 0xe94271837b06f2))) (q (q (w 0x22f44c6882d0742 0x245c049845d0fda 0x3e40738daf129e 0x167432940e79dae) (w 0x39c66440f98b36 0x4962bb80a681cf 0x4ae22a83470dc2 0x9a44b383471221)) (q (w 0x276a096c37f01e6 0x27cc42a413d96f6 0x35cc482895882bb 0x299c4674183800e) (w 0x62600386ce830b 0xdec1bc82b30085 0x7e42a28f8e8087 0xa8c14f802d1f42)))) (q (q (q (w 0x2674533816b0206 0x63622e84f7013a 0xacc04980990d11 0x67e3618193055e) (w 0xb320d1c07514d9 0x4140ec41bd820a 0x237440288391192 0x70c50f806a8387)) (q (w 0x70e50f8f8480d7 0x58429f81371399 0x137c19a41c9800e 0x26ac03689e28397) (w 0x73e36880a680db 0xb6c56b41d185e6 0x76e42a88390f9e 0x2354477802113b9))) (q (q (w 0x11540a7814b0552 0x335422c816b1f42 0x862d4809d0072 0x23140f6c09d0445) (w 0x840f9c7ed117a 0x7ac5368909209a 0x2362010c0a10b2e 0x1b64378854514ce)) (q (w 0xdec1bc8101041a 0x27cc7d68f091942 0x235441b82250c3e 0x16a422e81eb8ffa) (w 0x10e0218fac83f3 0x26340d389f305b6 0x7e43f688bd105a 0x84484904d03d6))))) (q (q (q (q (w 0x3c0464840218b52 0xec428080a683d7 0x33220fcc45508b2 0x112453640218042) (w 0xdf477c88068413 0x10ec1f24211828a 0x8561bf80c30d7a 0xb9c1f281790dc1)) (q (w 0x13d427782150ab6 0x4fc19e83390882 0x1c082818f1e12 0x32140db8612842b) (w 0x876003876d0c7a 0x27422e8d6b0f95 0x6d40db84788477 0x123c2b7863d190a))) (q (q (w 0x2c0411d81b5800e 0x8fe003816f091e 0x29b411f818d19d5 0x28407385a90216) (w 0x28e40898f50847f 0x8ec10e85471032 0x634675848f1602 0x8fc336810b14da)) (q (w 0x8407380a10b52 0x636003904d1212 0x87645e87ed03d9 0x87411dc10b14d9) (w 0x1aa20c6c18d118a 0x202422c84ed1622 0x3bc1bf8379006e 0x4f478483a104c2)))) (q (q (q (w 0x14c211fcc350682 0x12bc3ea834d0816 0x40c1bf89671796 0x81422c810501fa) (w 0x1ac0bf802d133a 0x33ac27b818d0b52 0x33aa035c0a11212 0x6d406e42058d1a)) (q (w 0x13b409f83ef0ca2 0x3bc01b868d09d6 0x1c1a0848f1e12 0x30d206ec787186a) (w 0x257c06e8ceb037a 0x634484802101ce 0x13b41e340dd8142 0x8fc1a086511e12))) (q (q (w 0x23dc61a41b5986a 0x257c0da8ceb00d6 0x8407385a901ba 0x101a035c18d1212) (w 0x71c31f82690b0e 0x40407d8ceb06f2 0x6f41d082af0566 0x263446286c3033e)) (q (w 0x211c3f688bd105a 0x284073806b1186 0x860c689090042 0x1ae003834b031d) (w 0x3760d4853b0ff9 0x39e003816f0cd9 0x63a010c0211991 0x23e20c6c193077e))))))))) (q (q (q (q (q (q (q (q (w 0x6d646e880503da 0x21243ec81ed10a1 0x3e842a28c4c837b 0x420afc19102be) (w 0x23ec68f8b7b06fe 0x22aa008c85111aa 0x39ec591423f9cfa 0x23f459642439156)) (q (w 0xfdc2d5807c84af 0x253c60a847b0122 0x1f0c07b407d8b0a 0x13fc10881ab0f7e) (w 0x87c5df88c703b6 0x96c38b40f78632 0x3eb44538bed064e 0x2134113805113e6))) (q (q (w 0x1f6442a884f0442 0x8418c88451092 0x19207bc0f702e6 0x1bc45c406582a6) (w 0xc6403287e9115a 0x274481406f85b6 0x19403788b11166 0x2b2409840658632)) (q (w 0x1fb445e88c91fce 0x3dc16d806504b2 0xcbc0e340658042 0x11c47ba406f8716) (w 0x76e114829281ef 0x1f0210fc4710801 0x1c09f8145081e 0x3bc49d80ac84df)))) (q (q (q (w 0x6d448c883914da 0x117409941b5800e 0x4ce675828909ee 0x30d412bc00704ad) (w 0x6d40548a6d0266 0x3a445c40a98042 0x13fc04281da81d3 0xa740ee844b0322)) (q (w 0x29b407489f312ae 0x2a418c82db012a 0x2a6424e40a98042 0x3a600388fd1906) (w 0x11ec56c83e309f5 0x1be45b841db81fa 0x13fc4f9867904b6 0x33ac074882d040e))) (q (q (w 0x29b404c80ef03b6 0x3f9c4a78917134a 0x1fb445e88c91182 0x8405488ab04b2) (w 0x151445686d88153 0x17dc05440e982a6 0x153c67540a9a09a 0x52c629810883b7)) (q (w 0x274533815f029e 0x5c12b8a6d19aa 0x23543fe8319165a 0x106a138c0070982) (w 0xdec0f18ac9029e 0x3eb47848ca10262 0x25441b82250c3e 0x235447381db04e2))))) (q (q (q (q (w 0x242422e80210ffa 0x23f43f7413192be 0x62c67841db8d8a 0x15042388413099e) (w 0x5143e0856f14e6 0x9c600383e3027e 0xdec3a484570c61 0x9e419b83c31af6)) (q (w 0x64407781030126 0x26d40ee8271031e 0x76c67583e31736 0x1adc2ca86451002) (w 0x211c46087ed0bee 0x19dc5f586d484f3 0x20b410389f30cf2 0x1fb410e8a6d04f2))) (q (q (w 0x23140548909117a 0x5d2054c0210262 0xc640da813304ae 0x19441b41338042) (w 0x4cc22e80a90d6e 0xf0c23b838480cb 0x200c1ee8435075a 0x22ac11f8e7b080e)) (q (w 0x9445e87ed1186 0x23044628a9712ba 0x96446188471192 0x8405480651336) (w 0xd040d3804280cb 0x1fd441982db13e6 0x642021c8e7119a 0x23141378a97089e)))) (q (q (q (w 0x230c42388c91182 0x2a403281311336 0x14042ae40658042 0x2a62a68abd08b2) (w 0x33aa099c5550d75 0x10c43cf82cf1c0e 0x12941a4834f01a2 0x279c1d0882d0566)) (q (w 0xdfc3f288d316f6 0xa2c33a89230ba6 0x232446088c51196 0x4c442387ed117a) (w 0x5d603280210bee 0xe4428082030859 0x18a430041b58d4a 0xd340994203845e))) (q (q (w 0x2dfc1d0855b0692 0x7da099c37f16f6 0x5e410984350942 0xe844f38bcb07f2) (w 0x19d41bf8b7b0cb6 0x22f446488c11196 0x266c46188470fda 0x8403281750262)) (q (w 0x1d6c628868080cb 0xde41bd86e10ea2 0x8bc13186008263 0x85c1068dc882eb) (w 0x16241d083a50262 0x6c02b82688263 0xd6c0c781910c0a 0x1d6c34082df06ba)))))) (q (q (q (q (q (w 0xde41bd86e1038e 0x4fc2a080b282f3 0x19466441f7800e 0x29cc10f81f680cb) (w 0x2cc0a287b90ade 0x7de003883d027e 0x1b1a106c44b108d 0x255a10fc6c90fc6)) (q (w 0xd7408080e903c6 0x3eb4784826106f2 0x54c3f489f30682 0x82c4a689e883c7) (w 0x34dc6758887070a 0x18b427b85010a0a 0xc00b8545116a 0x22b43f48879165a))) (q (q (w 0x22e445881e30302 0x83412c800702a6 0x1f020f1c0650042 0x3c22106c00714e6) (w 0x8be4c6882d020a 0x1c2478a731049 0x1c1ea8334847f 0x95c262822484af)) (q (w 0x1a9c1a4815f14da 0x13241fb82fd0952 0x414081853f08e2 0x151c21c80ef0316) (w 0x13dc50f802d0882 0x51428e823f19d6 0x78c09f904d1212 0xb6003802100ca)))) (q (q (q (w 0x33ac01082711181 0x5141068065091e 0x78c826802d027e 0x65c0308128805b) (w 0x17c408680ad12ea 0x38c3c4848f0d1a 0x11bc27688a908da 0x23ec47088ed0c5a)) (q (w 0x62c0664061800e 0x18446540e399e2 0x514484802d0fa2 0x19401081e3209a) (w 0x45c596402d827e 0x812030c68d000e 0x1a22094c0ef020a 0x1b0c04982b3055e))) (q (q (w 0x21e04380a482bf 0x22ac238844d0a51 0x1c47e80ad1906 0x644077809d14da) (w 0x2960168021031e 0xfd20f1c0070309 0x230445588030986 0x95c2c988c3118a)) (q (w 0x3bc0f18a6714da 0x840528ceb031e 0xb4826890900ca 0x22d40758836814b) (w 0x63c22e87fd11aa 0x231410f88c081d7 0x816014882d1f5a 0x8146758a711059))))) (q (q (q (q (w 0x19401080a501d6 0x3ae016904d1212 0x81624282910e65 0x2f403d804919d1) (w 0x1e2410581970176 0x33ac3e880870f5e 0x84407d80f5053a 0x29441d813d0332)) (q (w 0x63c042801b01de 0x202444b88bb129e 0x19448480eb11c2 0xd52024d04d005a) (w 0x320c0c8807b91fa 0x1c0c780ef091e 0xa4427886d4810f 0x95c1aa40a587ea))) (q (q (w 0x1fb404980a48177 0x2ec45e88c51182 0x3bc0f185931212 0x33ac07e81910036) (w 0x194010818f010e 0x27d2043c049005a 0xdc42880a589da 0x2084110810519d6)) (q (w 0x1940108855109a 0x108c2c940bb81de 0x123c31f87710372 0x33ac3d6856f097e) (w 0x84408280f50f9e 0x6e205ec0ef1072 0xac4211860d096a 0x35c2c985671242)))) (q (q (q (w 0x18fc34680371472 0x35e003816f091e 0x20bc41b82671059 0x35c6758a71008a) (w 0x19402480bb017a 0x84043818f01de 0x56c25d4045805a 0x18fc01b8a390b26)) (q (w 0x1f4467587af091e 0x20ec108810501ea 0x3bc0228857112e 0x1940108087031e) (w 0xb60038049005a 0x233a022c4231241 0x1c42a88b91eae 0x20e477c83a08093))) (q (q (w 0x7e400b8290810f 0x96405dc007165a 0x21140a8814d017b 0x2f206bc8490fb2) (w 0x53c0a587e9115a 0x78c06b80bd82a6 0x35e010802d0092 0x115470b869d07a5)) (q (w 0x1446d78abd0152 0x21241a089f304b2 0x60408d88450fb2 0x60408d884d0bee) (w 0x1f6402888448153 0xd9c1a6809a81d7 0xdfc09e89670236 0x17dc533809301d6))))))) (q (q (q (q (q (q (w 0x2a40c8818f1796 0x1adc01080d70092 0x33c4224049805a 0x5440f485648137) (w 0x8845388e991542 0x8442688451042 0x1adc03340a980ca 0x15441024067908a)) (q (w 0x10646c183ad0a52 0x63c0c8801b0126 0x1f64422884f00ce 0x13040328049005a) (w 0x5c0698a6c8093 0x44c12c8b2d04ae 0xe841a4834f0f3a 0x22e43f488ad16f6))) (q (q (w 0xdfc0a9814f0296 0x1241bf87cd000e 0x22e2033c02d0042 0xdfc3e68153017a) (w 0xb401080670136 0x2af4276828480cf 0x54c0bd409b8a9a 0x4e441540bd8302)) (q (w 0xd9477c81ad018e 0x146408f80bd031e 0x1304024837f12ce 0x2a2024c067005a) (w 0x20aa054c8551796 0x2a405e8a7101ca 0xb4033804919d6 0x215403088468093)))) (q (q (q (w 0x151c1c980b480cf 0x40c2a083c302b2 0x334209805b018a 0x1c09f851d01c6) (w 0x4fc0338ceb0153 0x21240328049005a 0x19e010884d0fb2 0x28e4275807b07e5)) (q (w 0x2ea03dc007091e 0x211c3ec88490126 0x3bc03d8ceb01fa 0xb4033818f0322) (w 0x8442a804900ca 0x10cc02d82ac80cf 0x10a40d2407b88a6 0x2d63e7875f0ad2))) (q (q (w 0x2d40308c470f3d 0x17c410d8113022e 0x4fc24787370d1a 0x40c03d4061800e) (w 0x201402083e30316 0x14742fb88c911d6 0xbcc368407b8296 0x10422a8ad90316)) (q (w 0x2324475880511ba 0x164c303861308e2 0x53c09f851d00f6 0xdfc0a2806119d6) (w 0x230203dc0070d6e 0x10637380cd0082 0x167c45e8f190265 0x33ec12d81c71d4e))))) (q (q (q (q (w 0x9a437e870705c6 0x10408182190002 0xd245bd82130dce 0x2d618c837f0742) (w 0x29b40e382571179 0xb8c67d8f2704b6 0x40c00082690e0e 0xc64373804101de)) (q (w 0xe841a48b7b0426 0x53c28e80b506fe 0x18403d8ceb0296 0x1061bf86b7028a) (w 0x1862cf859d0d75 0x12403280210081 0x29b2020c02d00ce 0x1dc447e84131d2a))) (q (q (w 0x13ac0b4881907b2 0x3bc3468c831472 0x1c24780e7031e 0x96c030870480f7) (w 0xd9c10980fd060a 0x2dec1d0818f06ca 0xdfc020807b19d6 0x194010831900ce)) (q (w 0x169a020c049005a 0x19e19381930196 0x1f6435b857d02e6 0x28f404480ef1042) (w 0x84247868d0436 0x194024851d005a 0x1c09f80410442 0x32c70b86da80f7)))) (q (q (q (w 0x4141d083270722 0x194016807b19d6 0x213442a87d91092 0x10411088210042) (w 0x1eda044c18f00f7 0x108c54187710ada 0x1e4c27684bb108e 0x22407780f5006e)) (q (w 0x194010863f0b26 0x20844208049005a 0x29c467540898082 0x208403d8089016b) (w 0x4343af407b8082 0x4fc023868d0222 0x46c77c85930e1a 0xe8461a863f0422))) (q (q (w 0x414066408986fe 0x201447588390177 0x14640448ceb0a3a 0x10403d837f0742) (w 0x1940248021005a 0x12bc1fb84c8817b 0x62c29f82f308e2 0x261c50f84410a8e)) (q (w 0x2f408d87d5045e 0x33ac030813f029e 0xdfc1d085190112 0xb4024804100f6) (w 0x126003802100ca 0x63c1a480c70811 0x21c77c836506ce 0xe8410980610092)))))) (q (q (q (q (q (w 0x10403d837f16f6 0x1fca016c065005a 0xccc19a82eb03de 0x126293894e8083) (w 0x3b2016c02d1991 0x3e8432b406584b2 0x1ff446a806280f7 0x18e22e8d3308d6)) (q (w 0x21e22e846b0071 0x29b2044c063186e 0x211c60d85731fce 0x253c00d815e817b) (w 0x2f4065c82d033e 0x1fb445e88ab118a 0x2260168089108e 0x3fa205ec063186d))) (q (q (w 0x33e0858a6d010e 0x33c61a806300c9 0x18e044802d0a26 0x6f40f9807d1a65) (w 0xa2461a8c9114da 0x3bc082810301fa 0x13b40318ceb0996 0x32c46240638112)) (q (w 0x211c3f688bd1156 0x16fa03ec0bd00cb 0x232c462808986fe 0x21e043884710fa) (w 0x1a4a031c06300fa 0x26b4675827b0a8e 0x29b47f48d3312be 0x18c043807d8216)))) (q (q (q (w 0x83c47d4087805a 0x34cc4af815308ba 0x32e04c8f14817b 0xb4031807d0179) (w 0x245c03c8552817b 0x22ac46588c5105a 0x2f442387ed117a 0x1a6c031807d010e)) (q (w 0x37646754063805a 0x4540e6407d9276 0x257c7ab81a2810f 0x200c4688394817b) (w 0x30423881390522 0x24c18b849d1906 0x245c4a780ef0036 0x257c18c80070982))) (q (q (w 0x2f44af87e711fa 0xf7c60a40c180c6 0xa441d886d119de 0x152402b801b01fa) (w 0x9dc48b894f1fe2 0x16ac4af815304f6 0x304675847b0512 0x3e3202bcd3300c6)) (q (w 0x15347ae40c1902e 0xa44af86931f1a 0x151c34980c0819f 0x257c0678ceb04f6) (w 0x34cc02b802d017a 0x15c12c818480af 0x1f440140bd800e 0x299c0778a6d0486))))) (q (q (q (q (w 0x9644558847031e 0x81203ec0071186 0x269404c88030192 0x28542a88917129e) (w 0x1fb434988cb06fe 0x30645580290982 0x33c43de80930291 0x23140608ceb07c6)) (q (w 0x2f44618e7b00fa 0x23043f688bd1156 0x18c0168057108e 0xdec37c808a80af) (w 0x122c36184ff06f2 0xb43fe88d5106e 0x4134699815308ba 0x20240af406380ae))) (q (q (w 0x6c41d88fb11c2 0x54c48b894f041e 0x245a03ec0290d26 0x257c03e8ceb0a66) (w 0x15c01680631a66 0xed202bc05700ca 0x3bd419a40638402 0x29b404e81890b76)) (q (w 0x3f3a032c0071b7e 0x32d4489407d8ade 0x2f628786b48117 0x159c22e808b12c9) (w 0x13640328ba9017a 0x15c0b780a10b2e 0x3f3a032c007005a 0x2f6c0c1408b9032)))) (q (q (q (w 0x3062f3808b1f9e 0x21404e80b714d9 0x2c1c2a040c18182 0x7144df842913da) (w 0x1c321803d0182 0x2da060c02d08ba 0x23f44b68753013e 0x206475b8b94813f)) (q (w 0x2747e7813b000e 0xf43a9809f14da 0x3040318d6108ba 0x18e02b8065005a) (w 0xf041de8b0712f1 0x19402b864300c6 0x2140364063800e 0x58440c81930a7a))) (q (q (w 0xcd40f580ef0f96 0x191c2f3803d0ea6 0x72c22e800703fa 0x165c0fe88fd061a) (w 0xecc08c406d805a 0x3c4096409f8a96 0x3f3c0e4809e816f 0x27401685e70116)) (q (w 0x257c031806d14da 0x3352036c45d00ae 0x27c3d4804f016e 0x11743fe88d511f6) (w 0x165c4b68a6d12de 0x22c673806c8117 0x15c016806500c6 0xfc034406392be)))))))) (q (q (q (q (q (w 0x3bc0c5891f1922 0xbc0ec84230852 0x1ff446a82f119e6 0xe409f8a0b007a) (w 0x1174003802d19d6 0xfe031895f00ae 0x3d342b784251225 0xbc4679802f0f1a)) (q (w 0x1174003813f007a 0x102c0e740658072 0x23ec0ec84550206 0x1174034c7fd11aa) (w 0x33ac01c806500db 0xc340f68a6c80cb 0xeec3f0887f1116 0x18c01f859700ca))) (q (q (w 0xfe4af8057005a 0x1c0b7862b09e5 0xf34287877c80c7 0x123403b40658796) (w 0x8041228b6319d2 0x10a413984f3137e 0x78434f80310846 0xc6321859109b2)) (q (w 0x274363845d00f9 0xb42ef810b14da 0x1c0b0813680ef 0x11740088a6c8117) (w 0x1dc01883190216 0x339c02b803f005a 0xc64e081908023 0x15bc2c287c30da1)))) (q (q (q (w 0x107c470403f8a8e 0x1de2c284ed0da2 0x27e46681cf11d9 0x33c205bc6d1076d) (w 0x27c2a380c19716 0x15bc018407780ee 0x1c60b080708063 0x27e2448d4f0342)) (q (w 0x1c0c980ef0de5 0x259414e8608819f 0x146c0d087830a96 0x1c2069c56f08ba) (w 0x27c64240719a9e 0x152c4b2800d0c12 0x34c22e80070f06 0xc0470380cf010a))) (q (q (w 0x117c362886d00ea 0x1c7447e80570022 0x2d4c6c8409f805a 0x11742c288ef09da) (w 0xc2c4e540cf800e 0x80c32d83dd042e 0x37245bd89670aae 0x23bc47d85891b22)) (q (w 0x11c40ee80cf08ba 0x203c64183351002 0x165422a819301de 0x33e00388fd0d8a) (w 0x84c15b85450e01 0x2dec4b382030f9a 0x23bc47d858906fe 0x34e22f845d0ffa))))) (q (q (q (w 0x34c4008645137d 0x23f404f80cf0132 0x33bc362859504ea 0x27e02b801112be) (w 0x23543d480f30645 0x5ac15482a3053e 0x2745338cd51f42 0xb404f8a6d1126)) (q (w 0x2da04fc01112be 0x1174081840b11aa 0x33e22a81930322 0x117446a8455016d) (w 0x33c04c80930522 0x33bc067c3e31736 0x257c04f8ceb0dce 0x2bdc330409f8022))) (q (q (w 0x64c0778c8308e2 0x339c04f40d3800e 0x1e3c03a8592813f 0x15f46c9881881af) (w 0x35c164853f147a 0xdfc2fd8007091e 0x35c22e885111f6 0x15c04f8011091e)) (w 0x1f42a040d7805a 0x33dc09f80690826 0x1a6003845d0322 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1805962143481282566),(3,223),(5,118210050277488),(6,810745251450986635),(8,8523260555449131081793),(10,1121499123834839191),(12,1581239),(16,136354945564858),(17,34458297014635613919461382),(19,34155844131249077700608006),(20,121510666362994),(21,8633913931764043399182),(22,16644571322),(23,67103463626397585247453299),(24,76473044588315128349114382),(25,7084198297629544955918),(26,981886985563242550),(27,986407080079573106),(28,15503646746),(29,74961886858875548713279510),(30,14698045552),(31,1010235544769408151843154526236),(32,824254950620184690),(33,69519949787682791498457147),(34,626468692461645551070885773506),(35,8670956121169920614514),(36,50583642267674),(37,69519949675059811975553046),(38,616552778259161797494070288443),(40,74960263824607592638070807),(43,119859653853249),(46,8338914727844826472562),(47,986406529451647123),(48,8389435452),(49,76473745609625927532626034),(50,9187519000632232583282),(51,222846738562035914533427699734),(52,69521315139468325173026830),(53,986341650614378518),(54,1134960438250266651),(55,16617317549038692286377133996528386077),(56,4462672394621428266137507580747915),(58,1925295),(59,37271101984792496534080518970735610194972098650126),(60,1058472913675935767),(61,450395700086562830),(62,9335047917223688405006),(63,8634062633022300176498),(64,1035927975759634514),(67,1035946124077326450),(68,69822624243672893014679611),(69,986401031759044747),(71,1058442131310518411),(74,1117019163639423023),(77,968342645871697946),(79,7084387494448190988353),(80,1925351),(81,120409073803376),(82,977347647177023544),(83,1837537374155579480),(84,36390151968093990966207154707346243611),(86,9150621010532305518689),(87,15089648340169805389834),(88,1053962166082256910),(89,981890284365807643),(90,14361747482),(91,1010193832474663917385515892770),(92,1135035763588333610),(93,4206321569051259101218),(94,136904768676041),(95,282268767068293895154347204623),(96,67103500542377339101306894),(97,563009333223759931),(101,450567),(102,4206321569051258929174),(103,4243215061046968934434),(104,2150183024130998385228195511517224),(105,69521167552025279458983950),(107,532372856879352322173814186049),(109,102816619552880),(110,35737282363427),(111,264949393471234821048244518918),(112,1053905542240329827),(116,539759690702924679678257225734),(117,9150566947545500041239),(118,83569326612506),(123,1139531666164703282),(124,7584129072),(127,391845606865551379),(132,212942008510136900825406062598),(133,1892527),(135,4464630041924447559767),(142,58034933298061260633522316),(144,1135043456009134108),(145,8523364152535621886146),(146,15053106169082507001881),(147,76170370253886477409337360),(148,986372988440338455),(149,2535548817783165338162096664494105),(151,123313975794438577060413468),(152,168799994745476686947235540693787955626018),(154,8486484121303363805206),(161,62126769430570),(163,8781708637710000169099),(170,14942272559708702466054),(171,6715132813418783506519),(172,222846737750257574251306500102),(174,9150422765828649181232),(175,279804674422328780055677886470),(182,30226724550561634476802066),(183,1139532766213857466),(184,869283248500113467),(186,481939040158228525),(187,623996740358795194363834056818),(188,168799994745464305431037877496514831777826),(190,170161124192880507379636556270046649131042),(191,76171477274730076348792938),(192,981886985562406939),(195,2332724721747460407770850443476998),(196,238),(198,224854087581718),(202,20106906165908874219174759964470296582),(207,34155844045694431159140374),(209,1925166),(211,544997681681326127),(216,873790146729820294),(217,94018043199622),(218,11419330894640988916256275706914289652544324403234),(219,124804368777350),(221,827489),(223,117270269065098162883625032),(224,309519165923802806174831992866),(225,136345952157783),(227,14905419600110310195234),(228,66499000721092773460287627),(232,309515236545895639705106628618),(233,1949911),(235,34457595853724774448676870),(236,3689785711738480771094),(237,69521315270119999272992864),(240,1017933924591100018),(246,508961737836716066),(248,7869822533871926741820353624195106),(250,463903200903553035),(251,626455695180450689506892840987),(252,1837537375564890209),(255,75264192528634847162736664),(259,9150620994039563845728),(260,430840916551228917002470309922),(264,35738087776285),(266,2442101760363296099647842353766091122964619298),(270,62128849952815),(273,4169414556358378012686),(274,1116998272918880313),(275,8634112156672665083962),(280,8634112154473641828406),(284,17531121683048928624328710),(285,1892398),(286,10994736881380184383498),(288,3948067134974747607087),(292,119859250954254),(295,8781713157805120544907),(297,14905446625006609326090),(298,164715775270654772719973973563366348832774),(300,119859250462747),(303,264948790447220592726694248454),(308,1823976541990764550),(310,76473745564587181741719666),(311,626463852810259396042110230555),(312,76472638228453124100022299),(323,9298212981913974210634),(326,563012082002829371),(327,9298212975316904575063),(328,1841990940500246534),(341,508963386433069073),(344,67103500542408130997485714),(346,12953411631),(349,623996741539576004203577925746),(351,9335038907827223019674),(355,7121163845020806406158),(356,1121522765482598514),(357,99517682008208),(363,20605366676720917908702815054700265506),(370,616567892562534070508934848722),(372,76171477085573389675790424),(375,12550856818),(376,14362542192),(377,1842020078632157194),(378,102816619585650),(380,102816350888050),(383,819754100241612915),(384,837768498751094899),(394,2332739577933814432210141994926102),(406,1135036313881764015),(424,118210050842771),(425,1245208),(431,66195440807852690872524870),(433,32989308665867),(443,17780452845533653648742641614165655570),(449,562982392705753130),(450,1747451636638908488),(451,9335052420824390131869),(452,1917034),(458,1837523630058856473),(459,2515266397298923014271456770277404),(467,35737282355225),(470,6107512851),(471,614087777147908495059185844246),(476,29922832695026112912244742),(481,1751918947952836614),(482,139102986526891),(487,6107086867),(491,2535598340524258100406781188079688),(493,562985691509088281),(500,2069045965934727234570058742218762),(504,247617025508246573941046968348),(509,4612231017211802509372),(511,1824007879146037254),(514,517972787932028935),(517,1842004685469474822),(520,58830448975883),(528,12175328519691929477130),(533,981884784526180375),(535,4612203994514123972699),(542,1753281),(543,121510666264714),(544,67103463356123878815096854),(545,579390699135406468252209438768),(546,14315123814493904920648),(547,7158178969948368552070),(548,309517352276634317415055220770),(557,76170960576705790703304764),(563,616563963184649408843139489906),(565,119859250593819),(569,2028466291749516060052333485178886),(570,517967839459205205),(572,1017933926738837618),(574,549711876442984031727257051178),(575,76472712537912401219207283),(576,31339235852329),(577,12470404365078758055954),(583,120410953375858),(584,16616587303057544092882480982233595910),(585,1139532216457232412),(587,121510397894811),(588,1121516168143847539),(589,1058448722608185390),(590,569519521498012310903213572211),(597,1135012669683531824),(598,100065222246415),(600,9297843613625395904536),(601,56630687973431),(603,481917599077490714),(604,1823983689890152463),(605,977399330331181209),(606,1581078),(616,1581110),(617,1581209),(618,2535598340524442599377112110948386),(620,1121523315976364201),(621,124258908258418),(622,2028389531003566467373077434023942),(624,34760307099634528223420450),(625,1751930493898776586),(633,76473745609625927599800434),(639,517946396431958042),(641,102815948431406),(644,9335174015815440154793),(645,986391135013634187),(648,9150454352606544199696),(650,517961789863288870),(656,981902378725490711),(663,247605841542286926641138581510),(669,508942495175229478),(674,1751932692922064902),(677,120405785362544),(684,15052993577442286829597),(687,1134992875521319005),(688,119859250954262),(689,1117021365884239977),(691,1139532216458084546),(698,41875428248212172471113982364917129250),(699,15052993577442018426905),(700,76170960252442767966871611),(701,102816619380850),(709,194620672491619),(711,194621209395299),(713,15705358563),(714,15436898419),(715,15705333875),(725,7718191139),(737,7158178972145177116786),(740,864793393506418749),(742,62126769496105),(748,247603725516224686323537100806),(751,139104933027954),(752,13282160193960348811304),(753,297137347494716231541116469282),(754,1382809556954945009567326466928780366997454882),(758,15089846498554013696006),(759,136905641074802),(764,1017928977057505394),(766,102816619380883),(767,247617327592113986718098604038),(769,59380809293866),(773,8597218688323166732438),(776,15906463915),(780,124259646742642),(783,837769593967476787),(789,76473745555581632492617842),(792,13429788191944845393964),(796,9335043409226081976434),(799,8338914727845095194738),(800,1017933926738862194),(804,100059920597039),(805,1121520564580032626),(810,950359589014364275),(811,3689641575109122867214),(812,1139547610090455154),(818,1099002568590942322),(819,1134973634403524720),(821,139104932954226),(823,76171366540235082543718515),(824,1139547061005746291),(830,13724918087124272185396),(831,112434676561689027270869044),(832,112434676557185976996626482),(833,9335169522659562455155),(834,139104932921458),(836,16616668450029234759063359578326515718),(838,986406526230118514),(839,1139547609620979906),(840,1062978718233084019),(841,139104932823154),(843,1139547607942799474),(844,1135043461982617780),(848,8043649707083251269648),(849,1842002486446235662),(853,100063141961775),(857,136904768684149),(860,8191345281054136230002),(865,3689641581156973805602),(866,1035948325248360595),(869,6457139642003507781767),(873,563016481592983602),(875,34457595885251622315941917),(876,14315123789751604543522),(878,2535548817784198423395765091368994),(880,15089887040847405711394),(881,1116992773347344434),(882,468430991934283823),(883,15435751459),(884,2271877479334687806636249575604240),(885,14647165183078376472610),(886,14794739135668052885538),(890,3186987),(895,76171477274750962304417842),(897,139104932790485),(901,70730646814484068185931814),(905,8486322024703603441686),(909,1139547610358800498),(910,837770147750289523),(912,71939166909345409331716210),(916,1035927977369919527),(919,3187027),(933,9298276025714171052129),(937,80273610948720),(939,1338197175528056898270826382047299242083794978),(942,8670893063630325391475),(945,1581231),(948,16040878255),(963,107214867447922),(966,579423041849184339849221587059),(967,1139547610090717298),(971,1103481976277581939),(973,117659959230487),(976,9335174009767454777458),(977,70730646814484620961644594),(998,100609340956698),(1001,534850550383464911527149207686),(1003,981904029939548275),(1005,9187464955233519591538),(1007,842273746907775115),(1013,842273197487636595),(1015,80273610948704),(1024,1058470171944280203),(1025,58829979664443),(1032,1135012671696666671),(1034,1134992875521056829),(1036,995415927595483293),(1037,70730204092665331416711215),(1038,69521278273011672465014826),(1057,7158178974346683564166),(1068,517973337956999210),(1069,8486484121854327742506),(1070,9150566947543755718738),(1074,2434168959531839468935591106019362),(1078,139104932905141),(1081,579425458483194323611368767535),(1082,579425458704555252495883436079),(1083,120897157294488381219569714),(1088,58830046847058),(1090,579393721486876025016562384936),(1096,4243233054552609906714),(1097,9187514494831434252441),(1107,517972787932651562),(1131,1053964373293752467),(1133,981886985562406926),(1135,100616656707630),(1150,118209782341767),(1151,864793386929291311),(1155,16643981425),(1156,2031736),(1158,1121515618656944322),(1159,1117019159009239136),(1161,9335174018564219273410),(1163,6107389974),(1170,1035947773545725979),(1172,76472749431397802879500442),(1175,842273747646120104),(1176,1058448728514674830),(1177,463901001410535466),(1178,139104060399773),(1180,1121499123834781831),(1185,62126769504303),(1187,98967590625448),(1190,999917328266371207),(1191,6107389966),(1192,761200153763561526),(1193,481917598943272974),(1198,4464630041924447559718),(1199,12483043386),(1200,1139544860841803970),(1201,3691192334),(1202,98967590600816),(1203,68723839295544),(1207,136904768675993),(1211,616561242880162815798276448391),(1213,2535598340524442599377112110956578),(1218,1121499123834855559),(1219,1117010367546597430),(1220,136905573982361),(1221,292764215570391063),(1222,1116998272918749241),(1226,309519770349819128640803627054),(1227,2150183024433192946639856491315210),(1229,1053968764360220768),(1230,5906292758),(1233,9187320822454533054599),(1234,745483),(1235,1841990940970115082),(1239,20106906190680672175045437277662969890),(1240,8486340029205837258813),(1242,544997684231585830),(1245,123616354697173141394153506),(1249,136901748514982),(1251,102816619372691),(1255,8486484158686758821927),(1257,1053945129088696492),(1260,544998782736703544),(1262,481917598876090382),(1263,9150639008432972570679),(1269,463924642386993199),(1270,1071985919098314891),(1273,66524816007216),(1275,16980344949),(1277,139102986346675),(1279,1139477232688496696),(1280,30226724568591977314271255),(1281,517946946456313882),(1286,136905573965977),(1288,58034933298061260633505928),(1290,563012083009683516),(1298,8634112159971199967296),(1305,9335110969269954388122),(1308,999917328870744214),(1309,8486502191785355919560),(1310,999919527894032538),(1314,563016481593032760),(1319,68723839270941),(1320,139104932815061),(1322,563012083009732682),(1324,12953297049),(1328,3959660566),(1331,385050),(1332,9335124487216131956941),(1334,1425454),(1335,180241),(1336,5838921754),(1337,9335052420824926757018),(1340,1425430),(1345,68725987016733),(1355,544997684231815238),(1358,136904701575337),(1360,47832514355250),(1363,481935191867539503),(1365,75264635106374136964137102),(1370,8670969634721743126733),(1378,1121499123834757255),(1381,35737819283481),(1386,68723436568605),(1388,56630755123282),(1393,123617277192009961460531234),(1410,3691200537),(1413,999917878962077719),(1415,134697892724818),(1419,10402586679),(1426,307042983687456028022492430370),(1429,563013732679901276),(1435,9187550532427432255689),(1447,106114684526737),(1448,614426),(1452,4612231017211802509404),(1460,120409074057373),(1462,8523395679932774531207),(1464,262473513392659557448776220682),(1469,68723839295536),(1473,129205167038618),(1475,134704335314994),(1477,999920078253408331),(1481,8191327264457543311495),(1482,9187519002281500024982),(1483,986391134678147211),(1487,8597218688323234226386),(1490,139103993299117),(1499,247606446115881703097323814922),(1509,68727597441077),(1514,59927343505434),(1517,1269774),(1522,9335169523761758757043),(1526,544992186337779753),(1527,5838921742),(1553,1581105),(1561,102816082509963),(1562,1490998),(1563,12214607926),(1565,136903627317353),(1568,80273610948721),(1573,68725651284021),(1574,117269494144196338226946082),(1580,120409073991837),(1589,12550750355),(1593,4243233079294842822703),(1601,8486502191235264069766),(1602,8634076146574324023435),(1610,138554371711148),(1614,1139544860774793372),(1616,517946396499173414),(1617,508942495712141337),(1618,1049460773398061206),(1620,563016481593163832),(1625,1035927976296177703),(1626,139102986543277),(1628,139104597393589),(1634,12885827648),(1635,463901001343385614),(1636,1572928),(1642,385046),(1646,463901001410535438),(1649,62126769537071),(1651,1597537),(1652,116561924391106),(1653,1753174),(1655,15435874401),(1657,102265051283483),(1659,1035889492785446926),(1661,562985691509047338),(1675,824256600088977543),(1679,1053944574902657067),(1680,995415378779332754),(1681,139104597393580),(1682,139103925796981),(1689,14630527066),(1694,131407344877615),(1698,8634076146023963771018),(1700,8670987648018593210506),(1704,9799024774),(1707,106114617385105),(1712,144),(1717,3959660558),(1728,139104932954293),(1731,486447590205251631),(1736,517972787932479526),(1738,136349643120727),(1745,119856431587350),(1756,139103993290957),(1759,15503966383),(1764,517972787999858726),(1781,2064508),(1795,118209782366361),(1818,12953264273),(1838,999919527893614667),(1853,119853948862539),(1855,8633913996085943459883),(1856,98967590600800),(1862,130305751867434),(1866,4966629423),(1883,1237039),(1899,1785946),(1902,127005875183751),(1909,16912449649),(1910,138554169466976),(1912,1269807),(1915,563012083009732650),(1916,270248417060904986),(1922,106114617417873),(1932,563012080190840879),(1934,2029367053930761338907),(1939,481918149437308975),(1940,126451354099783),(1941,168799994745461830155495944966730982686754),(1945,950361788171845811),(1950,4612203994514123972650),(1956,139104932937909),(1959,517972787932512298),(1961,123314861323729655803740198),(1962,19940691821695221934719340174572306466),(1963,6107389999),(1974,1040455773166362759),(1987,58830382391325),(1990,16912449633),(1993,1425434),(1994,1117012566838542363),(1995,1135026965348057115),(1998,15704342625),(2000,3154403342),(2006,66524816048183),(2016,1139532215182966941),(2019,12281315375),(2026,481918149437284378),(2035,119853210361903),(2052,8486367065094702358570),(2086,1523770),(2089,12953395246),(2091,15503966254),(2093,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574725 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c3e6804d0b91 0xb437388e7019a 0x33ac4af806908ba 0x27c008851d01ae) (w 0x1a32026cce700ae 0x1a604e8bdb1d6e 0xc62ef80310d8d 0x1154018803f0181)) (q (w 0x1b9c2058077000e 0x115409f81450206 0x1a46758a6719aa 0x29b4003809d12be) (w 0x27c008802d009a 0x2e7c356401180ae 0x1c24785df0c56 0x23140f690568063))) (q (q (w 0x1c00888bd0fda 0x29442498070807f 0x3bc1be811d1906 0x63c3e680731c0e) (w 0x9bc7408301001a 0x230c38e86c510da 0x34c0468779010a 0x16540ed88011336)) (q (w 0x23140f68a6d11fa 0x211c3f688bd00ae 0x1c008802d007e 0x8a43398aaa801b) (w 0x2dec79e86bb053a 0x344658eed06fe 0x230c4cd80d3010a 0x29b40ed88fd1002)))) (q (q (q (w 0x1fb402b88c503da 0x23044238595117a 0x360168011007e 0x1f342d685d702f1) (w 0x1d413888c31336 0x29b41f1869b0d6e 0x1fb446088bd03da 0x11d42ea83f0809b)) (q (w 0xa1c50a85ad082e 0x51403a88c31336 0x134465837f0f9a 0xf8c46281ed14da) (w 0xfc460800d19d6 0x211c01680570a3a 0x3600888bd0fda 0x177c34285e712c1))) (q (q (w 0x224465403f90fa 0x21f442388c5007e 0x15f40a38c94807f 0x11c390824f0562) (w 0x123c47e86450fde 0x19cc35d4047800e 0x11c2c98eed0cca 0x232c1bf82c9010e)) (q (w 0x11e423887d0062 0xdfc0238ce314d9 0x21f442380311196 0x15d2023c8c5007e) (w 0x7ec38d81b1011e 0x1de41af83350082 0x7b40778a6d08c2 0x11c67583e3019a))))) (q (q (q (q (w 0x3401f88c1118a 0x211c43e87ed117a 0x1474016869b0022 0x19c0c7400d80ae) (w 0x4c40ba85e48023 0x24c0c3403f8b12 0x2fbc06584f5099e 0x20840ab83e3020a)) (q (w 0x10642487d9109a 0x1d6c0b685990d01 0x2a840c6814b0672 0x11e16d810514e2) (w 0x136468899511e9 0x762033ccfb11d9 0x414023837f00c2 0x1a65288ce8808f))) (q (q (w 0x2432038c00705c9 0x11c4038850f008a 0x165c32e86610ce6 0x1b0a022c0070b0e) (w 0x22c3a940718376 0x642039c03d0f96 0x1de065815f0816 0x159c489845d00e5)) (q (w 0x8443238f6d166e 0xfa2022c2db008a 0x52c03e8fa11716 0x274154813f029e) (w 0x114536864914ce 0x1c26085a902de 0x25c1bd8688808b 0x22441118ce3029e)))) (q (q (q (w 0x11461b40738b9a 0xb402b800d209a 0x14540d48046808b 0x33ac61a904d008f) (w 0x34016869b008a 0x1ac42388b0e808b 0x2c2a03ec0071476 0x1b0c3a9831507da)) (q (w 0x117400388d5007a 0xcfc2e881fe810f 0x6bc3fa8ca10b5e 0x21c03440898352) (w 0x19144008a69121a 0x17dc016816f04ea 0x7c46504069800e 0xaa42a288d50e52))) (q (q (w 0x21e065864914ce 0x2354477803f0885 0x29b4034845d11ce 0x165435b869b010e) (w 0x27dc32e403f805a 0x4134044803e80d3 0x1140068057186a 0x1f54067403f805a)) (q (w 0x33ac02080471066 0xb434d8045007e 0x3461b403f801a 0x96c0a585d88083) (w 0x280c1b1833d0672 0x1c41bf896719f6 0x32c3fe88d511f6 0x3bdc404404585b6)))))) (q (q (q (q (q (w 0x11e0d581af0ff2 0x116826845d0089 0x30d2020c03f0082 0x1f6c0db4045808a) (w 0xf6c23381c90f52 0x19401e88fb0f96 0x257c031821108ba 0x15c3c38c350c7e)) (q (w 0xf60168041001a 0x4140c7806d12bd 0x41403584ed09e6 0x1e1c01e8ceb186a) (w 0xb4020800d00ae 0x1c66a9056807b 0x245c350856080c7 0x368c66a80ab14da))) (q (q (w 0x117c71a812680cb 0x11c440188ab0856 0x1c077801909ca 0x10ac258879e80db) (w 0xe2403684ed0a26 0x4134032807901ea 0x1b600c80290d26 0x267406583cf0bfd)) (q (w 0x14c42487d9108a 0x64c0c7806504b2 0x1960368ceb020a 0x3f9c036c76314d9) (w 0x1ddc14e8b4e80e3 0x2747ab89530492 0x3e7422f8dbf14da 0x18c003807900e2)))) (q (q (q (w 0x19400c806301d6 0x604533905680cb 0x196003801900ca 0x3b5c038cf5700d9) (w 0xe546ab879280f3 0x29bc53682910ede 0x1f644248cd5079e 0x35424c4087934a)) (q (w 0x2a742728b6d0fa6 0x33ac3c984ed172a 0x3bc08280f51402 0x211c42280cb010e) (w 0x19403c88490fb2 0x740ca4079800e 0xcac7ca814b0fd2 0x64c0c7891719aa))) (q (q (w 0x38d43bb401d85b6 0x1c4455842b08be 0x1942d48019003a 0x11140df401d80f2) (w 0x269402883cf0786 0x211422c84550196 0x21243ec8855108e 0x7600c8079003a)) (q (w 0x12b4028cf0514d9 0x20ac01a894f14ce 0x7400c88210302 0x1960038ab4803b) (w 0x1943b182091185 0x139451c88190976 0x1b4c56a84710f82 0xb6c45e87ed10fa))))) (q (q (q (q (w 0x3dc5394065800e 0x35ac09f87c10926 0x36fc536809d14ce 0x41467580651196) (w 0x1c42382db01de 0x33540a5819480cb 0x1b8c0658065031e 0x232442387ed05b6)) (q (w 0x19600e85a90032 0x77c130845d0571 0x108479389dd12a6 0x53c396870107d2) (w 0x299c22a840b0a8a 0x1c611d809d1f42 0x16a41cd82db08be 0x40407d81050a3a))) (q (q (w 0x3a542b38b8a80f3 0x21e00383d907d6 0x7403280792099 0x13a4244812280cb) (w 0x654288407989ca 0x191c0ee81a90532 0x2640a58a6d0656 0x63c66a8085011a)) (q (w 0x22e2d482db0326 0xca41a28e350f25 0x191c161829903ba 0x2140468a6d0ede) (w 0x1e2046c19319aa 0x23442a4079800e 0x3e4a032c0650116 0x74346813f0216)))) (q (q (q (w 0x3bc0828ceb00ca 0x13dc035406380c6 0x26245c384e480cb 0x211c3cf82db0a26) (w 0xb6c038406b800e 0x32c28e85a90736 0x33ac035895f08be 0x3bc08280fb01ea)) (q (w 0x1ae25e8063003a 0x33ac01b851306a5 0x74077810501ea 0x2740c9806b00c6) (w 0x30d40038dbf14da 0x17bc506401d8032 0x18e25d8078806f 0x20dc73f8ef71075))) (q (q (w 0x23b2035c231106a 0x6a40f388cd0892 0x1ac16d88911e3a 0x24d43da406b8466) (w 0x27442c8d6b0c46 0x1c611980191066 0x3c7465981e719dd 0x8cc03882db1122)) (q (w 0x6400e838900d6 0xe64134871880e3 0x25c04880c705aa 0x245c5538fd517aa) (w 0x60446d885902e6 0x20cc3ea80351056 0x7400c82330736 0x2a9c4e78f1c806b))))))) (q (q (q (q (q (q (w 0x1c401a82db1122 0x7400c806b0d6e 0x23b201ac3890466 0x2382035c8cd0382) (w 0xcac1ae852f00c2 0x9040f382a50542 0x1c60a7804700d6 0xe0c38884f906ad)) (q (w 0x12e422080650902 0x1ff4462871311f6 0x8cc00c839b00e2 0x52c09f81050712) (w 0x29b45f7809714e2 0x3a342a04071800e 0x1e6003856f126a 0x22e15282a10a5d))) (q (q (w 0x9040f3832b19e6 0x1c403c87c70f86 0x298409f814f012e 0x13440828a7117de) (w 0x18fc67583890466 0x642c98a6d006a 0x2fc7ea4071803a 0x1f5446d8917096e)) (q (w 0xe2400c81811056 0x1e60388a6d006a 0x3e5c3f488ad0381 0x16ba046c15308d6) (w 0x1ac045859b0b32 0x1ae119827d035a 0x231447d809b1169 0x404190809100d6)))) (q (q (q (w 0x63c25b819119d6 0x22a035c08d14e2 0x331c4568f1d012e 0x53c235824103ce) (w 0x236119892502a6 0x19fc2cd82170a5d 0x9841cc817310ba 0x9f438c875908e2)) (q (w 0x24425c865909b6 0xb3c1688321063a 0x64407d8101035a 0x2340c784b71faa) (w 0xe6c03c806b0d6e 0xe24119801d0b26 0xd60388a6d006a 0x198432e84a30905))) (q (q (w 0xd63b1803480d7 0x1a041cc825500d5 0xc3c38a87550e62 0x197427180010b3e) (w 0x162412e81ab046e 0x29c450182db09fe 0x60c7810101f6 0xd2038c4131e9d)) (q (w 0x7c4da407580ea 0x7e08081e90326 0xf643d4851309d1 0x1cb42108e9508ba) (w 0x3d47d084550816 0x53c077818b0202 0xcec4844079800e 0x328411582130772))))) (q (q (q (q (w 0x162c0f38cc719ba 0x1e439f873300d6 0x52c0c58fa10816 0x40428e85f7029e) (w 0xd466a810519d6 0x299c03a8a6d05b6 0xb1a03cc07514da 0x1ddc0c5842b033a)) (q (w 0x11ac4e782ab0656 0x29b400c8153124a 0x1e453382db003a 0x24ca03cc07514da) (w 0x3352045c3610116 0x299c046c13f0252 0x16bc61d8f94811f 0xc94074858f0676))) (q (q (w 0xd8411582a50e7e 0x10ac6638cdd0816 0x24940c581010a42 0x1fa400c801d139e) (w 0x25c045409382a6 0x22b404981930656 0x53c492846b139e 0x22e00e801902a6)) (q (w 0x299a011c1af0045 0x17dc03c808f0116 0x1e603a8a6d006a 0x1de40b8818b058d) (w 0x12c46088c50556 0x7400c8a6d05b6 0x1d4536807914ce 0x17dc046808a803b)))) (q (q (q (w 0x29b401a801d14ce 0x6461b401d80ea 0x7600c801d105a 0x120c24f84a10b09) (w 0x84c0e3830b0cbe 0x331c66e8ca10456 0x1ac2cc858b03ce 0x102c134873f0e66)) (q (w 0xb6c080818b1f42 0x4140a5814f02a6 0xd653685f714f2 0x4132025c2f3016d) (w 0xb4c06f401d803a 0x64c195809705ba 0x96c134825280eb 0x62c6638cdd00b2))) (q (q (w 0x1bfa02cc0fb0202 0x3ccc3c7407988ba 0x18fc675408b8cb2 0x11c472e8604811b) (w 0x13a2049c0070cc2 0x1c2754097800e 0x2ae00384e4813f 0x28ca05bc0071479)) (q (w 0x1c49440bf800e 0x3360038ca48183 0x2e7a067c0071905 0x1c6a240d3800e) (w 0x35e003866e81ab 0x2b2071c0070d71 0x1c24e40ad800e 0x39e0038a7281cb)))))) (q (q (q (q (q (w 0x2e4a074c0071909 0x1c4a640eb800e 0x3f6003878c81ef 0x235a081c0070c15) (w 0x1c4bb410b800e 0xbe003802e821b 0x11f2088c0070575 0x1c1c34115800e)) (q (w 0x4663228a6c800f 0x29b208dc24d14d9 0x92c536411d83f6 0x48e3b48a6c823f) (w 0x29b2093cc3314d9 0x345c53641299a92 0x4c64988a6c825b 0x29b2099c2750595))) (q (q (w 0x9d444941379086 0x4ee13a89d28273 0x29b206dc0db14d9 0xcb4536413d972e) (w 0x5262238a6c828f 0x1c4a0a5c6cb14d9 0x9d401a415384ea 0xb600e802c806b)) (q (w 0x34a0abc01d1991 0x34e35a86b1170e 0xa634980310051 0x3fc0d581070921) (w 0x56e0f389330656 0x33744998055132d 0x3caa0afc7d9109a 0xb6c1bd815b0fea)))) (q (q (q (w 0x17344a1830902be 0x1a4a0adc2a919c6 0x166432e416184da 0x22437541698b3e) (w 0x10ec318815f0e9a 0x1744329859d04ca 0xaa435b831903fe 0x1b9446640898612)) (q (w 0x224675815b0b36 0x328c67185cd1286 0x2260ab86b70d36 0xf0a069c51301a5) (w 0x34c67580ff020e 0x7c40fa833f0f52 0x1ca430f8ca10656 0x1ff446a88e710a2))) (q (q (w 0x22618c81570112 0xa40b086350cd5 0x17dc18c80890f0e 0x57a014c02d0346) (w 0xaa467185cd0672 0x212441e885111fe 0x17443594089803a 0xf6423885b10cbe)) (q (w 0xcac07780970156 0x20f4020884681a7 0x10446540ff803a 0x740b48157132a) (w 0x3fc16d80290bee 0x204401a8a66820f 0x41c0448029003a 0x144c06940358bee))))) (q (q (q (q (w 0x1ebc044c1e719d6 0x3c6465188ed02b6 0x34e16d81690d36 0x41e1bf8061033d) (w 0x32c0c680231ea5 0x3be40a7810711ce 0xb6418e831b035a 0x2dec109833901a2)) (q (w 0x37ac1bf806112ce 0xb4014869b0bee 0x8e8268157006a 0x8c0ab808f00ad) (w 0x122011c035003a 0x217c05988710a9a 0x23b2014c01d10c2 0x8a01ac6e70176))) (q (q (w 0xaa432940238142 0x28940fb80008093 0x74433886110d2 0x1a2000c6b70046) (w 0x10410884931336 0x3fc16d801d0002 0x128409740418046 0x30c03b8661082e)) (q (w 0x232c462899b050e 0x11410887ed1dda 0xb6c0b4851d0632 0x3fc0208cc90046) (w 0x104664804d003a 0x106011801d01fe 0x3fc00e80570001 0x402b80288003)))) (q (q (q (w 0x600e804101fe 0x239a014c38d176d 0x10bc434404181c2 0x219c438886b10be) (w 0x1bb416e8876808b 0x14ec12e840501be 0x175c67183390056 0x214447f81e70ba6)) (q (w 0x89c439884f107a 0x743ec8849109a 0x13600080230632 0x21d4120864d1b0d) (w 0x219c4358869144a 0x56c04440698632 0x5a447788e50f4e 0x4026806905b6))) (q (q (w 0x23cc34d801d0046 0x1a447781a71946 0x740118001009a 0x9041ce8ca080ef) (w 0x22616d8f2703ce 0x188c0aa8935139d 0x14ec43281c703ca 0x26c415489430b9a)) (q (w 0xdec04488e70086 0x224479380dd06f2 0x5a403480770466 0xc6400e804d05b6) (w 0x10e35b80010046 0x8c00e80691079 0x1144015404d8002 0x215c0f389eb14aa)))))))) (q (q (q (q (q (q (q (w 0x2134113884f10a2 0x10c02680010046 0x23bc069817e8057 0x40118319003a) (w 0x1a60158043009a 0xb6c119808900cd 0x134021802b00d2 0x7401040018002)) (q (w 0xae11d80008043 0x15bc36386730229 0x51440d88710f72 0xb6c0e082331122) (w 0x1f74431886b10d2 0x8c015801d107a 0x7401f821c8087 0x2312026c02b0086))) (q (q (w 0x10c00e804d007e 0xe4423485e2807f 0x250c67180490672 0x213c42888570c4a) (w 0x1a6c02185a90fb2 0x204401180010042 0x600e802b007e 0x11c78c807311e9)) (q (w 0x23ba010c2db02d2 0x843fe88fb0892 0xfc00082db02d2 0x602180230056) (w 0x2192010c1ab01b9 0x22a015c6250722 0x401183191e92 0xfc0918188807f)))) (q (q (q (w 0x129c33e4043805a 0x1b72024cb2b0b0a 0x2b8c3ad804908d2 0xb434d897b071a) (w 0x20f442487d9108e 0x17344278001003a 0x214400e883d0046 0x572021c04310ae)) (q (w 0x20f442880430552 0x15ac64e4049803a 0x1a5c3d08693006e 0xaa44208acb0f26) (w 0x1242ef801d107a 0xde02188510002 0xcf436e83d70b09 0x250c671846908c6))) (q (q (w 0xdc42b8625034e 0x21243ec8001108e 0x7441e8023109e 0xf201bc04310a2) (w 0x16d4342403d803a 0xfc2c980010312 0x33aa01fc023005a 0x15c28e863f006a)) (q (w 0xfc0008319003a 0xd6011859302ae 0x23940f483e10b61 0x2dc426e88850c9a) (w 0xabc0be84d50aae 0x1845bd8047051a 0x259c19e833906fe 0x11ac10a808c8087))))) (q (q (q (q (w 0x53c02187fd11de 0xdfc4b380611df2 0xdc0008319006a 0x164c0ab802d0d36) (w 0x55c01e8023007e 0xfc01b80010af2 0x55c016869b0046 0xb6418d83768003)) (q (w 0x1ff467d83a105a2 0x23bc68f837f11aa 0xfc01b845d11f6 0x2044011800102ae) (w 0x601f801d0002 0x98415182d3072d 0x8e1d083a5064a 0xb6116829f1265))) (q (q (w 0xe841d2838d0ead 0xde19e8f54806b 0x1a4a015c3090055 0x461a403d9a42) (w 0x400681568003 0x179c05e4001803a 0x763708558801b 0x348a01fc3590001)) (q (w 0x27ec34140438f2e 0x11e0008b690ade 0x181421b838b1649 0x2fb442c8fad071e) (w 0x23e43e588ef0082 0x117441b87fd11ce 0x11e35b8229008e 0x11c024cd25040d)))) (q (q (q (w 0x18445f240479992 0x1c5b4856f01ce 0x11a026c00102c6 0x428181a300da) (w 0xe3c280806e808f 0x3eb45f6845913fe 0x23e43e582250082 0x20dc3fe88d511ce)) (q (w 0x33243f5804908ba 0x1b4023800118b2 0x3cf448040478346 0x277c654404991d6) (w 0x20d447988f50ac6 0x181422686a280af 0x235447d804103f2 0x18622e88370ffa))) (q (q (w 0x24a024c04911f1 0x16244ae80110642 0x20ec43888ed0682 0x1b72008c03f0a3a) (w 0x20cc43388cd0b9a 0x4479e8b5907f6 0x199c32d401188d2 0x11c42d580110082)) (q (w 0x184090816301aa 0x4600080570092 0x19e4608eed10b1 0x47c03680570022) (w 0x2008c0010452 0x3eb441d406998b2 0x3baa037c3fb08b6 0x58c0908cc90726)))))) (q (q (q (q (q (w 0x15c008806f06e6 0x2052039c9070002 0x23e47d6837302c6 0x1b4039883710d6) (w 0x40d180470022 0x11e1b980008023 0x28c4738071005d 0x19c461402f8002)) (q (w 0x1c6176800080cf 0x2039c2470001 0x46c000407784a2 0x22e2e180008113) (w 0x2046c1670001 0x58c000408f82ca 0x2ce1b580008147 0x205dc36f0001))) (q (q (w 0xdc400040bd86ea 0x34601f823c8187 0x2069c2f50001 0x47c00040e18a06) (w 0x3fe17c800081cf 0x2083c9c70001 0x2e0c00041158bf2 0x47e31c80008237)) (q (w 0x2091cc6b0001 0x49c000412f8c96 0x51601f8238824f 0x2094c1290001) (w 0x24bc00041318262 0x38e0718000829f 0x5620aac03f072d 0xd440004157807e)))) (q (q (q (w 0x56e3ef800082b3 0x209bc1370001 0x17f4000415d8eba 0x4ee09d800082bf) (w 0x206dc0db0001 0x4f4000410b8216 0x5865628000827b 0x20b1c03f0dad)) (q (w 0x5400041659386 0x59e2bd8000802b 0x20b5c7eb0001 0x5240004147828e) (w 0x5b64c280008293 0x20b7d05b0001 0x24e400041719346 0x17e02f800082eb))) (q (q (w 0x75a003c0070001 0x126c0004179807e 0x5f6177800082f7 0x97a005c00b0001) (w 0x142c000417f807e 0x2a601f80a88003 0xa202cc03f00b1 0xfc0114029807e)) (q (w 0xfe0d183888047 0x1e003856f0789 0x63c36480ef08fd 0x17c17f80c3027e) (w 0x2c5c017405f9b02 0x188c209805f19d6 0x239c02088590c0a 0x352017c229106e))))) (q (q (q (q (w 0xf8c09f84cf08e2 0x17c6758a71020a 0x216430286230826 0x117441688c11336) (w 0x8a400881a3005e 0x2d42017c03f01ce 0x28c04982dd02ae 0x1074065851d02e6)) (q (w 0xcf4374405f8c0a 0x12ac5278c4b08be 0x18a402f87cb0abe 0x239c47d804110b2) (w 0x20dc3fe88d510d6 0xfc017806708ba 0xbe114806d0346 0x31c06482310cc1))) (q (q (w 0x3dc03e403f81f6 0x29c4675805f8a26 0x20b44cd87ef01da 0x33ac02f87a880fb) (w 0x1043a98a7101ea 0x63c03e845d106e 0x11c047808d027e 0x460d18011005e)) (q (w 0x19cc0b1866519d5 0x21844c682070f82 0x2cc03f402f905a 0x19401d405f88f2) (w 0x147461a8105005e 0x13421e802f99d6 0x164c00880e700be 0x6a41d7403b8346)))) (q (q (q (w 0x1474082817900ca 0x151c07181b3002e 0x2a453840658386 0x22f443087ed1196) (w 0x194036807d9182 0x39c02f8ceb186a 0x68c008803b0b26 0x1962ef8d228077)) (q (w 0x3840979053128d 0x1174794407f8b26 0x4fc06a8471099e 0x24e61a810514e2) (w 0x1fc049807d1059 0x194073805f19d6 0x68c01d859301c2 0x4440bb403b8022))) (q (q (w 0x176247805d0c82 0x19cc22e806d040d 0x164c00586650062 0x1a4c24b80468063) (w 0xc421e802f0f1e 0x1a400881a30b26 0x1864074402f8076 0x1994247805d0d32)) (q (w 0x117407640318c82 0x4fc046808b0fb6 0x30d423c8031008e 0x440d185930016) (w 0x11a008c02f0076 0x446758c35162e 0x117406d40118076 0x25c1a780a4805f))))))) (q (q (q (q (q (q (w 0x31420880ef0212 0xf6422781910326 0x43c54b80251136 0x230c430899b12ba) (w 0xbc46488c10fda 0x9606d80190632 0x226c56c812d1b29 0x11c401788c10fde)) (q (w 0x78408a813d08f2 0x442c9802501a6 0x237c0b240258346 0x52404781368063) (w 0x4401280e102e2 0x4740a58d608077 0x17e01d80ba80bb 0x11c046805d02dd))) (q (q (w 0xc402f814f0076 0x2182008c011004a 0x96036898d0742 0x261c27b84b311d5) (w 0x1a0a018cceb0102 0x30c070814900e2 0x4409385950252 0xec00280428077)) (q (w 0x165409480c301c2 0xee0238011024e 0x1760378fad106d 0x10447d82d30369) (w 0x199c11286ff05d2 0x1743fe88e7106e 0x3cf441d405f80ae 0x1443a540659066)))) (q (q (q (w 0x51c030812114b2 0x19c1c480490b2a 0x552028c595028e 0x1894313883b0b9a) (w 0x17c03c8307035a 0x124022806100ba 0x12602b885b0b3a 0x51c114806700a2)) (q (w 0x11c00885950076 0x14622e800a8077 0x116467584730061 0x2c4d284550196) (w 0x1ff446a88b5106e 0xc601d801108ba 0xeb42e6830f0771 0x20b4012801f134a))) (q (q (w 0x1b443088c11192 0x18143138207004b 0x230c4558e7b0c06 0x224018806d118a) (w 0xc602380110452 0xee41b800b0169 0x17641988a71055 0x17e47388a71169)) (q (w 0x22e2030c64f13e5 0x17c03088eb114e 0xe2442d881d00ba 0x44114808900da) (w 0x4644f6812880bb 0x48c02180ba80bf 0x165402f805d02d6 0xe8a021c0110062))))) (q (q (q (q (w 0xfc0a2825b04ba 0x63c0c8810100aa 0x10c61b8049008a 0x442ca805f00da) (w 0xea021c031027e 0xc409f804308ba 0xabc012817e8077 0xeb41d289a5040e)) (q (w 0x39ec00f898d10c2 0x231441688c300da 0x7e45588c11192 0x16bc04281dd0261) (w 0x7c02f85870322 0x231448788c1027e 0x7e00880310076 0x23bc0bf80cb106d))) (q (q (w 0x5340a8845d0082 0x23ba012c1a31a66 0x11744d2804102fe 0x64401f801b1a66) (w 0x6e0d18025031e 0x1e3c07f80510079 0x68c2c9801b0cb2 0x5fa00dc011003e)) (q (w 0x117402088ef0196 0x51c04d814d02a2 0x113429140258b2a 0x94675847b17de) (w 0x30dc7c68d330a9a 0x4400d8051004b 0xc40bd8cea8063 0x11cc4404031986e)))) (q (q (q (w 0x23bc06584550a9a 0x11743fe88d511f6 0x267402984f5026a 0x33ac538810517de) (w 0x940188c3700a2 0x47a00dc0110036 0x14a4440813f0a8e 0x96455878f08e2)) (q (w 0x232c05c802912f5 0xeb40bf899b004a 0x173473d89a50196 0x164c461806d10c2) (w 0x20b400f869b0346 0x22ac3f688bd118a 0x138200dc0110036 0xbc00d401f89ee))) (q (q (w 0x2641f38452804b 0x39ec1d689a502fe 0x230445588c31336 0x4600881a3004a) (w 0x540c7813f0179 0x440be401581de 0x1c03440118036 0x20d40328836800f)) (q (w 0x9611480468037 0x33a008c23b0021 0xbfc32a80d9000a 0x42002c0c3087a) (w 0xa600880952012 0xbe338826b0d05 0xa2018c0952011 0x642014c229000a)))))) (q (q (q (q (q (w 0x27401dc19300b2 0xa60148046807b 0x1f74021c5f70079 0x14411804590ce) (w 0x144c04b40498022 0x3d4082879519d6 0xf6416b807501de 0x21a443a870b0bae)) (q (w 0x1f7443181e70092 0xa400288671046 0x42024c0110d6e 0x12602480250286) (w 0xf202ac0251265 0x4447388370ffa 0x37a01ec5f70092 0xa8c01f81010716))) (q (q (w 0x8c1d281530742 0x364416b802d0bca 0x21ac01e804111de 0x235441b88e70e52) (w 0x4435b80490ffa 0x8e014869b000a 0xf602280250285 0x20bc024c1ed1045)) (q (w 0xf601e80598faa 0x1aa02ec6f501a1 0xa4421782d30e66 0xfc080810501be) (w 0x3cf42eb823500ea 0x21a443a8a2503ce 0x219c3ee886310e2 0x239401588ec80bf)))) (q (q (q (w 0x250c01080550057 0x16402f82a919c6 0xc9201ec69b007a 0x10a02cc2d30672) (w 0xdc01a40438ffa 0xb602088ef005a 0x1ca443580590086 0x235441b88e711f6)) (q (w 0x44011803d0ffa 0x16014869b000a 0x37c16986790f45 0xb5c03a803f0202) (w 0x21d40f385db1b22 0x208c3ee886310d2 0x37a011c86710de 0x4041518dc90b36))) (q (q (w 0x64c66e803b007e 0xea014c1ab00b2 0xcec19240359f42 0x166c0e3403785a6) (w 0x1624639826917da 0xfc0808235045a 0x64c7d08cc7006a 0xd604e81e7006e)) (q (w 0x1d1439783ff0905 0x127c20185e10e82 0xc8452286a50cbe 0x40433a81df063e) (w 0xd0c10b86a48077 0xdc140828301be 0xad402340378076 0x11201ec0110077))))) (q (q (q (q (w 0x10c473403f8286 0x440238229007e 0x17436c403d807a 0x20dc01d8048807f) (w 0x4401e87d5105e 0x4ec1898cb88077 0xa7402a403d83aa 0x2bc2bb40438752)) (q (w 0x118c4b180530282 0x23043e38b051506 0x233447388ed0f4a 0x6740cd80430fea) (w 0xf41d583a90266 0x3d2404a80228087 0x7b402f40238d6e 0x116639859b0356))) (q (q (w 0xc4022803511f1 0x24401f403180ae 0xa407c825d008a 0x250c010833d0a76) (w 0x79c02f82a919c6 0x23ec016886a8043 0x1a6c01087fd11aa 0xc0c0f380230062)) (q (w 0xac7a488ea8043 0xaa467189430682 0x843fa88e710ce 0x9400d40218086) (w 0x4401d8021007a 0x160088ef1000a 0x6e0d580dd0fb9 0x2c2010c09d0021)))) (q (q (q (w 0x8e00883d9010e 0x144c2158a010f3d 0x5a405580c109da 0xbc1678655001a) (w 0x4fc01e80470186 0x4147d0819119d6 0x440c980ef01ea 0xa64c58280804b)) (q (w 0x30d400280210049 0x12010c0050142 0x16e40e940258142 0x1ebc28986b5012e) (w 0x313419c8a4e8057 0x107420c84e302ae 0x144c04b83d91d2a 0xaa446a88ef0f52))) (q (q (w 0x3ec0778fa10052 0x9fa014c10101ea 0x332402382291846 0xac0c8813f0052) (w 0x3bc07a8bef19d6 0x1401080250326 0xa6008809d0022 0xa0c19086d31191)) (q (w 0x11c05b822908e2 0x1e7c077801100c6 0x1544013402b81ea 0x22f44558b59046a) (w 0xac1c488c90172 0x40407d8fa108ba 0x440c8813f0326 0x23e43338036804f))))))))) (q (q (q (q (q (q (w 0x37ac01388d511de 0x40407d8fa10b52 0x6445f78ceb0326 0x14014809d0022) (w 0x30d401280110042 0x860268068800b 0x960468077008d 0x43462085090001)) (q (w 0x5646dc890d0e06 0x18dc21f8690804f 0x31040ba8073174a 0x54072402982b2) (w 0x9c014800300ee 0x33435a402782b2 0x36e415f890d19d2 0x22d42f683948053))) (q (q (w 0x3c4079813f0052 0x1ea40c98a6701de 0x23543fe809d118a 0x140508139004e) (w 0x108c0ae40278022 0x35c08186ad121a 0x5840b68175022e 0x960ac80251882)) (q (w 0x45c06b81030d5d 0x52014c16102da 0xa40728c4100ee 0x2840138159004a) (w 0x2b8c0924015800a 0xe9c14f812b0742 0x23143d484551f8e 0x5446a87fd11f6)))) (q (q (q (w 0x6409c80271992 0x5600280110142 0x3324012c2a91f8d 0x14013c0110032) (w 0x103407b8a108053 0x2fc674808301d6 0xc00c8021057e 0xa441ca81088007)) (q (w 0xa010c0c502a2 0x5c01088b50236 0xcc056829d027e 0x23140c9865714ce) (w 0x23543fe809d10d6 0x1400c83190052 0x28400a84c10022 0x2f2c4dd81f88007))) (q (q (w 0x2314010c8f90cae 0x9c46a809d11f6 0x540018cc90036 0xe00280110032) (w 0x11540c8805b0095 0x231445288e719ee 0x332401288d5013a 0x1400880190036)) (q (w 0x432001c0030142 0x1a3c2b3854b196a 0x567a489650002 0x4fc364826b008d) (w 0x3e1c3e581911f82 0x23bc0068015116a 0x34f426c8f4912ca 0x362cb80110312))))) (q (q (q (q (w 0x3b74083815b0ea5 0x3401c82f1027e 0x140c48d3d09b2 0x4404e80030b2e) (w 0x1f2a006c029118a 0x26bc0038349003a 0x27c27687d70b0a 0xa8c14f8023012e)) (q (w 0x3bc3fe88d50cae 0x1164533813f0326 0x2003c5a90022 0x22d407e833512a2) (w 0x16a400388a5003e 0x21ac3fe88d50632 0x3bc47c88c50032 0x299c09f815f0326))) (q (q (w 0x14044ec40018022 0xf0c36c83850692 0x1040568411002e 0xa8c06284590002) (w 0x11540c98a67053e 0x23bc00688f90cae 0x1ff404e886b118a 0x1400c802911aa)) (q (w 0x592000c0030022 0x1ea404b896f0b7a 0x2354053857709da 0x44c3d44007918a) (w 0x23540538577000e 0xe8457188c508aa 0xa8c47d87fd11aa 0x1e008801910d6)))) (q (q (q (w 0x25bc08985bd012d 0x4ac3d4400d8a26 0xa8c0038165001a 0x1ff446a8011053e) (w 0x231400c886b11f6 0x21ac46a801100f6 0x13c0e840078032 0x299c085813f01fa)) (q (w 0x2354452828f08aa 0x3647d809d0ffa 0x1ea420889a70249 0x4e422a819314ce) (w 0x235400880070082 0x23bc46288fb0ffa 0x21ac462800d0042 0x23543fe809d11f6))) (q (q (w 0x1400c80010052 0x59a000c0030022 0x2740008191027e 0x335400840038022) (w 0x4662800a800b 0x4355800a800f 0x12003c0070022 0x1e00180070f36)) (q (w 0x30d41a980f50009 0x12003c0070032 0x1661a8ceb020a 0x2182006c00100a1) (w 0x4005800d043a 0x600180050022 0x600084d3000d 0x3c00040038012)))))) (w 0x35440098000800b 0x3000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h64 h79 h92 h94 h95 h103 h112 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u104 := (R u40 Z2011 40)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2574725 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4011,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,(R u40 (R u34 Z1812 34) 40),(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z296 u66 66),Z4090,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2083,Z2991⟩,⟨⟨(R u15 Z529 15),Z4167,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1286,Z2235,Z3545⟩,⟨Z719,Z1506,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3913⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),Z1877,(R Z2752 u125 125)⟩,⟨⟨Z332,Z4118,Z332,Z332⟩,Z1186,(R u34 Z2122 34),Z3091⟩,⟨Z575,Z1355,Z2285,Z3635⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u98 (R u82 Z2577 82) 98),Z3932⟩⟩,⟨⟨⟨Z175,Z4052,Z175,Z175⟩,Z1052,(R u98 Z1937 98),(R Z2805 u120 120)⟩,⟨⟨Z406,(R Z4135 u112 112),Z406,Z406⟩,Z1214,Z2170,Z3220⟩,⟨(R u15 Z619 15),Z1401,(R Z2326 u125 125),Z3793⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1695 65) 98),Z2633,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4070 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1087 18),(R u40 (R u39 Z2021 39) 40),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1256,Z2214,Z3328⟩,⟨Z653,Z1464,Z2348,Z3868⟩,⟨Z924,Z1756,Z2670,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,Z967,(R u98 Z1829 98),Z2729⟩,⟨⟨(R u15 Z305 15),(R Z4095 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1159,Z2091,Z2997⟩,⟨Z536,(R u18 Z1299 18),Z2242,Z3560⟩,⟨(R Z723 u94 94),Z1510,Z2499,Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1898,Z2762⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4123,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1191,(R u34 Z2134 34),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z593,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2594,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,Z1059,(R u98 Z1950 98),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u1 Z421 1),(R Z4139 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1230 u120 120),(R (R (R Z2191 u47 47) u59 59) u171 171),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z628,Z1407,Z2330,Z3810⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R Z2642 u123 123),Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4074,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R u40 Z2028 40),Z2958⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1264,(R Z2221 u123 123),Z3488⟩,⟨(R Z665 u79 79),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2362,Z3899⟩,⟨Z937,Z1770,Z2682,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z974 18),(R Z1850 u104 104),Z2736⟩,⟨⟨(R u15 Z314 15),Z4099,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1168,Z2103,Z3004⟩,⟨Z547,(R u82 Z1322 82),Z2258,Z3586⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1515,Z2525,Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,Z1905,Z2778⟩,⟨⟨Z384,Z4127,Z384,Z384⟩,Z1199,(R u98 Z2152 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z606,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2309,Z3703⟩,⟨(R u82 (R u65 Z859 65) 82),Z1659,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4061 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1069,(R u39 Z1971 39),(R u40 Z2878 40)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,Z2197,Z3317⟩,⟨(R u15 Z633 15),Z1414,Z2335,Z3817⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),Z2647,Z3960⟩⟩,⟨⟨⟨Z275,Z4078,Z275,Z275⟩,(R u82 Z1121 82),Z2064,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u15 Z513 15),Z4159,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1271,Z2226,Z3495⟩,⟨(R Z670 u79 79),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2374,Z3903⟩,⟨Z949,(R Z1794 u103 103),(R Z2695 u120 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4030 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z985 18),(R u39 Z1866 39),(R Z2747 u125 125)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4114,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R Z1180 u95 95),Z2114,Z3017⟩,⟨(R Z559 u79 79),Z1341,(R Z2271 u112 112),Z3603⟩,⟨Z815,Z1526,(R u34 (R u18 Z2551 18) 34),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1044,(R u40 (R u34 Z1916 34) 40),Z2789⟩,⟨⟨(R Z402 u104 104),Z4131,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1208,(R u98 Z2160 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z615 u92 92),Z1395,Z2317,Z3756⟩,⟨(R u18 Z885 18),(R u34 (R u1 Z1669 1) 34),Z2626,Z3946⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4065,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R u40 (R u39 Z2016 39) 40),Z2922⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1247,Z2205,Z3323⟩,⟨Z643,Z1447,Z2342,Z3848⟩,⟨(R u82 Z914 82),Z1746,Z2655,Z3985⟩⟩,⟨⟨⟨Z287,Z4084,Z287,Z287⟩,Z1135,Z2074,Z2969⟩,⟨⟨Z522,(R Z4163 u120 120),Z522,Z522⟩,Z1280,Z2230,Z3506⟩,⟨Z702,Z1501,(R Z2378 u112 112),(R Z3909 u112 112)⟩,⟨Z953,(R u34 Z1801 34),Z2706,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4012,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,(R u34 Z1813 34),(R (R (R Z2724 u55 55) u61 61) u181 181)⟩,⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2086,Z2992⟩,⟨(R u15 Z530 15),Z1288,Z2236,Z3546⟩,⟨(R Z720 u94 94),Z1507,(R u40 Z2446 40),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z1886,Z2753⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4119,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1187,(R u34 Z2125 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1362 u31 31) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3639⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u98 (R u82 Z2583 82) 98),Z3933⟩⟩,⟨⟨⟨Z176,Z4054,Z176,Z176⟩,Z1053,(R u98 Z1938 98),(R u127 Z2843 127)⟩,⟨⟨(R u1 Z411 1),(R Z4136 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1216,Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z620 15),Z1403,(R Z2327 u125 125),Z3794⟩,⟨(R u18 Z896 18),(R u34 (R Z1729 u2 2) 34),Z2636,Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4071,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1089 18),(R u40 Z2025 40),Z2946⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1259,(R Z2217 u123 123),Z3357⟩,⟨Z654,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2351,Z3895⟩,⟨Z926,(R u39 Z1763 39),Z2671,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u98 Z1839 98),Z2730⟩,⟨⟨(R u15 Z308 15),(R Z4096 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1161,Z2093,Z2998⟩,⟨Z541,(R u18 Z1303 18),Z2252,Z3581⟩,⟨(R u15 Z735 15),Z1512,Z2511,Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R Z1900 u103 103),Z2767⟩,⟨⟨Z353,(R Z4124 u112 112),Z353,Z353⟩,Z1192,(R u98 Z2145 98),Z3111⟩,⟨Z595,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2303,Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2610,Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R Z1955 u104 104),(R u40 Z2871 40)⟩,⟨⟨(R u1 Z423 1),(R Z4140 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1231 u120 120),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R Z3228 u94 94) u125 125)⟩,⟨(R u15 Z630 15),Z1411,Z2331,Z3811⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),(R Z2644 u123 123),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4075 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R u40 Z2029 40),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1265,(R Z2222 u123 123),Z3489⟩,⟨(R Z666 u79 79),Z1490,Z2363,Z3900⟩,⟨Z940,Z1780,Z2683,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z981 18),Z1852,Z2738⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4100,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R Z1176 u95 95),Z2106,Z3007⟩,⟨Z548,(R u82 Z1323 82),Z2259,Z3587⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1516,Z2537,Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R u40 (R u34 Z1906 34) 40),Z2779⟩,⟨⟨Z396,Z4128,Z396,Z396⟩,Z1200,(R u98 Z2154 98),(R (R Z3121 u92 92) u123 123)⟩,⟨(R Z612 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2311,Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4062,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,Z2200,Z3318⟩,⟨(R u15 Z634 15),Z1415,Z2337,Z3823⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),Z2652,Z3982⟩⟩,⟨⟨⟨Z276,Z4081,Z276,Z276⟩,(R Z1126 u94 94),Z2065,Z2965⟩,⟨⟨(R u15 Z517 15),Z4160,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1273,Z2227,Z3496⟩,⟨Z671,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2375,Z3905⟩,⟨Z950,(R Z1795 u103 103),(R Z2696 u120 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R u39 Z1867 39),(R Z2748 u125 125)⟩,⟨⟨(R u39 Z319 39),(R Z4115 u112 112),(R u39 Z319 39),(R u39 Z319 39)⟩,(R Z1181 u95 95),Z2115,Z3071⟩,⟨(R Z560 u79 79),Z1343,(R Z2275 u112 112),Z3604⟩,⟨Z817,Z1606,(R u34 (R u18 Z2557 18) 34),Z3929⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,Z1046,(R u40 (R u34 Z1917 34) 40),Z2799⟩,⟨⟨(R Z403 u104 104),Z4132,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1210,(R u98 Z2161 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z616 u92 92),Z1398,(R Z2323 u125 125),Z3765⟩,⟨(R u18 Z886 18),(R u98 (R u65 Z1689 65) 98),Z2627,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4066,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),(R u40 (R u39 Z2017 39) 40),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,Z2207,Z3324⟩,⟨Z650,Z1452,Z2343,Z3849⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1751 39),Z2656,Z3986⟩⟩,⟨⟨⟨Z288,(R Z4085 u112 112),Z288,Z288⟩,(R (R Z1150 u31 31) u151 151),Z2076,Z2978⟩,⟨⟨(R u15 Z524 15),(R Z4164 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1282,Z2231,Z3517⟩,⟨Z708,Z1502,(R Z2379 u112 112),Z3910⟩,⟨Z960,(R u34 Z1802 34),Z2707,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,Z965,(R u98 Z1827 98),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨Z300,Z4093,Z300,Z300⟩,Z1156,Z2088,Z2994⟩,⟨(R u15 Z531 15),(R u18 Z1290 18),Z2240,Z3553⟩,⟨(R Z721 u94 94),Z1508,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z1887,Z2755⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4120 u120 120),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1189,(R u34 Z2128 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3641⟩,⟨(R (R Z828 u79 79) u112 112),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R u98 (R u82 Z2586 82) 98),Z3934⟩⟩,⟨⟨⟨Z177,Z4055,Z177,Z177⟩,Z1057,(R u98 Z1948 98),(R u127 Z2847 127)⟩,⟨⟨(R u1 Z417 1),(R (R Z4137 u112 112) u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2179,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z621 15),Z1404,(R Z2328 u125 125),Z3799⟩,⟨(R u18 Z898 18),(R u98 Z1730 98),Z2639,Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1094 18),(R u40 Z2026 40),Z2947⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,Z1260,(R Z2219 u123 123),Z3424⟩,⟨Z663,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2354,Z3896⟩,⟨Z934,(R u39 Z1764 39),Z2673,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4019,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R u98 Z1840 98),Z2732⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4097,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1162,Z2096,Z3001⟩,⟨Z542,(R u18 Z1305 18),Z2253,Z3582⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1513,Z2512,Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4041 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R Z1901 u103 103),Z2768⟩,⟨⟨(R u40 Z363 40),Z4125,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1196,(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z598,Z1381,Z2304,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4059,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1064,(R u40 (R u39 Z1962 39) 40),Z2872⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1234 u120 120),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨(R u15 Z631 15),Z1412,Z2332,Z3813⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),(R Z2645 u123 123),Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4076,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u40 Z2030 40),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4157,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1267,Z2223,Z3491⟩,⟨(R Z667 u79 79),(R (R Z1494 u94 94) u95 95),Z2364,Z3901⟩,⟨Z941,Z1781,Z2693,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4025 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z982 18),(R u39 Z1854 39),Z2739⟩,⟨⟨(R u39 Z316 39),Z4101,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1177 u95 95),Z2109,Z3015⟩,⟨Z554,(R u82 Z1334 82),Z2265,Z3598⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1521,Z2538,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,(R u34 Z1910 34),Z2787⟩,⟨⟨Z400,(R Z4129 u120 120),Z400,Z400⟩,Z1202,(R u98 Z2157 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z613,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2313,Z3745⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2621,Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,(R u40 (R u39 Z2013 39) 40),Z2912⟩,⟨⟨(R u65 Z441 65),(R Z4145 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,Z2201,Z3319⟩,⟨Z637,Z1418,Z2339,Z3842⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),Z2653,Z3983⟩⟩,⟨⟨⟨Z281,Z4082,Z281,Z281⟩,Z1129,Z2067,Z2966⟩,⟨⟨(R u15 Z518 15),Z4161,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1274,Z2228,Z3498⟩,⟨Z698,(R (R Z1498 u94 94) u125 125),(R Z2376 u112 112),Z3907⟩,⟨Z951,Z1799,(R Z2699 u120 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u39 Z1868 39),(R Z2750 u125 125)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4116,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1182,Z2117,Z3085⟩,⟨(R Z564 u79 79),Z1344,Z2276,Z3613⟩,⟨Z820,Z1617,(R u34 (R u18 Z2560 18) 34),Z3930⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4050,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1048,(R u34 Z1922 34),(R Z2801 u120 120)⟩,⟨⟨(R Z404 u104 104),(R Z4133 u112 112),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1211,(R u98 Z2163 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R Z617 u92 92),Z1399,Z2324,Z3773⟩,⟨(R u18 Z887 18),(R u98 (R u65 Z1692 65) 98),Z2630,Z3948⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4068,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1081 18),(R u40 (R u39 Z2019 39) 40),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1251,Z2209,Z3325⟩,⟨Z651,Z1453,Z2344,Z3854⟩,⟨Z917,(R u39 Z1752 39),Z2664,Z3987⟩⟩,⟨⟨⟨Z293,(R Z4086 u112 112),Z293,Z293⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2077,Z2989⟩,⟨⟨(R u15 Z525 15),Z4165,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1283,Z2232,Z3521⟩,⟨Z710,Z1503,(R Z2381 u112 112),Z3911⟩,⟨Z961,(R u40 (R u34 Z1810 34) 40),Z2719,(R Z4009 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u98 Z1828 98),Z2727⟩,⟨⟨(R u15 Z302 15),Z4094,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1158,Z2089,Z2995⟩,⟨Z532,(R u18 Z1293 18),Z2241,Z3559⟩,⟨(R Z722 u94 94),Z1509,Z2488,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1021 u92 92),Z1888,Z2757⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4122,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1190,(R u34 Z2131 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z592,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3644⟩,⟨Z830,(R (R (R Z1653 u92 92) u94 94) u95 95),(R u98 (R u82 Z2587 82) 98),Z3935⟩⟩,⟨⟨⟨Z184,(R Z4056 u112 112),Z184,Z184⟩,Z1058,(R u98 Z1949 98),(R u127 Z2850 127)⟩,⟨⟨(R u1 Z420 1),(R Z4138 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1225,Z2185,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z622 15),Z1406,Z2329,Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),(R Z2641 u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4073,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1103 82),(R u40 Z2027 40),Z2948⟩,⟨⟨Z497,(R Z4154 u120 120),Z497,Z497⟩,Z1262,(R Z2220 u123 123),Z3445⟩,⟨Z664,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2361,Z3898⟩,⟨Z935,(R u39 Z1765 39),Z2681,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4021,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2733⟩,⟨⟨(R u39 Z310 39),Z4098,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1167,Z2102,Z3003⟩,⟨Z546,(R u18 Z1306 18),Z2257,Z3585⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1514,Z2513,Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,(R Z1904 u103 103),Z2776⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4126,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1197,(R u98 Z2151 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z604,(R (R Z1388 u92 92) u95 95),Z2306,Z3697⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨Z194,Z4060,Z194,Z194⟩,Z1065,(R u40 (R u39 Z1965 39) 40),(R u40 Z2875 40)⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u15 Z632 15),Z1413,Z2333,Z3816⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),(R Z2646 u123 123),Z3959⟩⟩,⟨⟨⟨Z244,Z4077,Z244,Z244⟩,(R u82 Z1115 82),(R u40 Z2031 40),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z512,(R Z4158 u120 120),Z512,Z512⟩,Z1268,Z2224,Z3493⟩,⟨(R Z668 u79 79),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2365,Z3902⟩,⟨Z948,Z1792,(R Z2694 u120 120),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u18 Z983 18),(R u39 Z1855 39),Z2742⟩,⟨⟨(R u15 Z317 15),Z4102,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1179 u95 95),Z2112,Z3016⟩,⟨Z558,(R (R Z1337 u92 92) u94 94),Z2269,Z3602⟩,⟨Z814,Z1525,Z2539,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4046 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1043,(R u34 Z1911 34),Z2788⟩,⟨⟨(R Z401 u104 104),Z4130,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1205,(R u98 Z2158 98),Z3177⟩,⟨(R Z614 u92 92),(R (R Z1393 u95 95) u123 123),Z2315,Z3749⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2623,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4064,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,(R u40 (R u39 Z2014 39) 40),Z2921⟩,⟨⟨(R u65 Z443 65),(R Z4146 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1245,Z2203,Z3321⟩,⟨Z638,Z1420,Z2341,Z3847⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),Z2654,Z3984⟩⟩,⟨⟨⟨Z282,Z4083,Z282,Z282⟩,Z1132,Z2070,Z2968⟩,⟨⟨(R u15 Z519 15),(R Z4162 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1277,Z2229,Z3500⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3908⟩,⟨Z952,(R u40 (R u34 Z1800 34) 40),Z2700,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4033,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),Z1872,(R Z2751 u125 125)⟩,⟨⟨Z329,Z4117,Z329,Z329⟩,Z1184,(R u34 Z2119 34),Z3087⟩,⟨Z565,Z1349,Z2283,Z3632⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1628 u31 31) u64 64) u160 160),(R u34 (R u18 Z2561 18) 34),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z172,Z4051,Z172,Z172⟩,Z1051,(R u98 Z1936 98),(R Z2802 u120 120)⟩,⟨⟨(R Z405 u104 104),(R Z4134 u112 112),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1213,Z2166,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z618,Z1400,(R Z2325 u125 125),Z3774⟩,⟨(R u18 Z893 18),(R u98 (R u65 Z1694 65) 98),Z2632,Z3951⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4069,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1083 18),(R u40 (R u39 Z2020 39) 40),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1254,Z2211,Z3327⟩,⟨Z652,Z1455,Z2345,Z3866⟩,⟨Z922,Z1754,Z2665,Z3988⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4089,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2080,Z2990⟩,⟨⟨Z528,Z4166,Z528,Z528⟩,Z1285,Z2233,Z3524⟩,⟨(R Z718 u94 94),Z1504,(R u127 Z2420 127),Z3912⟩,⟨Z962,(R u40 (R u34 Z1811 34) 40),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4010 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
