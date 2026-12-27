import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s1112348 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1071978770998018190) (lf 3539315) (lf 141838208024582)) (node (lf 119309428007049) (lf 1859683) (lf 119309428007049) (lf 119309428007049)) (node (lf 1433647) (lf 16040714415) (lf 1433647) (lf 1433647)) (node (lf 1414163272302936090) (lf 3383707) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 84122371432583) (lf 16443449557) (lf 3383707) (lf 84122371432583)) (node (lf 837755303000948874) (lf 1071984270166769830) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 62126769446929) (lf 68727597867123) (lf 62126769446929) (lf 62126769446929)) (node (lf 12953559197) (lf 3359031) (lf 12953559197) (lf 12953559197))) (node (node (lf 3154239495) (lf 999920078253867162) (lf 1785946) (lf 3154239495)) (node (lf 1288081172219478030) (lf 1630362445917470794) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 102266796662930) (lf 136905573990584) (lf 102266796662930) (lf 102266796662930)) (node (lf 127007486189767) (lf 3522881) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 12013723795) (lf 16980353229) (lf 12013723795) (lf 12013723795)) (node (lf 126456052375686) (lf 132507057873101) (lf 126456052375686) (lf 126456052375686)) (node (lf 66524279136309) (lf 8658067569) (lf 66524279136309) (lf 66524279136309)) (node (lf 129207314800843) (lf 3424615) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 9799024774) (lf 133605361361107) (lf 3408249) (lf 9799024774)) (node (lf 972878684850651272) (lf 194621209395299) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1360113478899417102) (lf 132507124990184) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 103366643761306) (lf 3178789) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 2885902347) (lf 1777753) (lf 3506559) (lf 2885902347)) (node (lf 121506572230805) (lf 66527500755017) (lf 121506572230805) (lf 121506572230805)) (node (lf 132503030849681) (lf 13724936101522781667380) (lf 132503030849681) (lf 132503030849681)) (node (lf 8657575993) (lf 3506487) (lf 8657575993) (lf 8657575993))) (node (node (lf 96216999387271) (lf 68725718605909) (lf 1982578) (lf 96216999387271)) (node (lf 204817) (lf 131407546245323) (lf 204817) (lf 204817)) (node (lf 31339772796951) (lf 14020102025498824900668) (lf 31339772796951) (lf 31339772796951)) (node (lf 598087) (lf 3342661) (lf 598087) (lf 598087))) (node (node (lf 14161436819) (lf 6376087631) (lf 14161436819) (lf 14161436819)) (node (lf 58827831894059) (lf 139104396091597) (lf 58827831894059) (lf 58827831894059)) (node (lf 31339772715033) (lf 8657969217) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315497035) (lf 3441003) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 2617434119) (lf 6241820755) (lf 3539321) (lf 2617434119)) (node (lf 32437539397643) (lf 1892455) (lf 32437539397643) (lf 32437539397643)) (node (lf 1071953480082866318) (lf 1990771) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 35738222026781) (lf 3244331) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 13624270987) (lf 14564270233) (lf 1277980) (lf 13624270987)) (node (lf 846763051944411276) (lf 136905372803303) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 132504104607889) (lf 136355885498580) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953551032) (lf 3440955) (lf 12953551032) (lf 12953551032))) (node (node (lf 113811198697607) (lf 14832853197) (lf 113811198697607) (lf 113811198697607)) (node (lf 1368103) (lf 1062978719843958954) (lf 1368103) (lf 1368103)) (node (lf 1396146674501730326) (lf 139104597409980) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 15638012103) (lf 3391835) (lf 15638012103) (lf 15638012103))) (node (node (lf 3691192343) (lf 1827023) (lf 3691192343) (lf 3691192343)) (node (lf 1450155) (lf 16175194343) (lf 1450155) (lf 1450155)) (node (lf 106115288719513) (lf 3293443) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906480331) (lf 3375473) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 13355835527) (lf 14832804051) (lf 3416479) (lf 13355835527)) (node (lf 50031738707979) (lf 1612345848116068390) (lf 50031738707979) (lf 50031738707979)) (node (lf 62125695688745) (lf 134156727894194) (lf 62125695688745) (lf 62125695688745)) (node (lf 12953559227) (lf 3440943) (lf 12953559227) (lf 12953559227))) (node (node (lf 1171471) (lf 12765570287405265141786) (lf 1490998) (lf 1171471)) (node (lf 188431) (lf 131957033582792) (lf 188431) (lf 188431)) (node (lf 63225878470707) (lf 13872528070710125199416) (lf 63225878470707) (lf 63225878470707)) (node (lf 1679561) (lf 3375425) (lf 1679561) (lf 1679561))) (node (node (lf 96766755192968) (lf 139103053766861) (lf 96766755192968) (lf 96766755192968)) (node (lf 56628540203047) (lf 68727060930637) (lf 56628540203047) (lf 56628540203047)) (node (lf 101167352037526) (lf 25636634718) (lf 101167352037526) (lf 101167352037526)) (node (lf 50033081278475) (lf 3162467) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 83573018345606) (lf 14899970264) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548465) (lf 16040943823) (lf 1548465) (lf 1548465)) (node (lf 33539064487963) (lf 3449251) (lf 33539064487963) (lf 33539064487963)) (node (lf 1071978770998051014) (lf 3359091) (lf 1071978770998051014) (lf 1071978770998051014))))) (node (node (node (node (lf 1138823) (lf 7583948817) (lf 3342709) (lf 1138823)) (node (lf 972861642219094152) (lf 63229100089443) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 26941189349415) (lf 62129722695729) (lf 26941189349415) (lf 26941189349415)) (node (lf 1414162721943142426) (lf 3408159) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 110511187435657) (lf 16443482325) (lf 3408255) (lf 110511187435657)) (node (lf 981870491076804746) (lf 1071983720075411622) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953460911) (lf 66528306159669) (lf 12953460911) (lf 12953460911)) (node (lf 16980123837) (lf 3408183) (lf 16980123837) (lf 16980123837))) (node (node (lf 43433863536647) (lf 999920078253801626) (lf 1884262) (lf 43433863536647)) (node (lf 237593) (lf 1630362445917470762) (lf 237593) (lf 237593)) (node (lf 133053390676114) (lf 136904768684216) (lf 133053390676114) (lf 133053390676114)) (node (lf 127007486173319) (lf 3547567) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 14161207443) (lf 14832738461) (lf 14161207443) (lf 14161207443)) (node (lf 7046832169) (lf 16175177963) (lf 7046832169) (lf 7046832169)) (node (lf 35737953558569) (lf 8658067521) (lf 35737953558569) (lf 35737953558569)) (node (lf 120410416439435) (lf 3457383) (lf 120410416439435) (lf 120410416439435)))) (node (node (node (lf 1105927) (lf 133605361344659) (lf 3424633) (lf 1105927)) (node (lf 1269787) (lf 133606435250403) (lf 1269787) (lf 1269787)) (node (lf 1360113478899384334) (lf 1085498367919587504) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 102816283967642) (lf 3227941) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 5033385995) (lf 16711885013) (lf 3539327) (lf 5033385995)) (node (lf 121506572230797) (lf 66527500754985) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953460881) (lf 139104933028083) (lf 12953460881) (lf 12953460881)) (node (lf 11806492703664571351088) (lf 3522871) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 113809185431687) (lf 68725718605901) (lf 2031736) (lf 113809185431687)) (node (lf 532505) (lf 1071986469458690250) (lf 532505) (lf 532505)) (node (lf 30239992635415) (lf 14020102025498824769596) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286983) (lf 3457359) (lf 5973286983) (lf 5973286983))) (node (node (lf 86321931657363) (lf 778331) (lf 86321931657363) (lf 86321931657363)) (node (lf 1342130966160039946) (lf 16980517101) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 66524279136297) (lf 3162371) (lf 66524279136297) (lf 66524279136297)) (node (lf 761933) (lf 3457387) (lf 761933) (lf 761933)))) (node (node (node (lf 4764917767) (lf 6241853525) (lf 3187075) (lf 4764917767)) (node (lf 3959644179) (lf 57731273482279) (lf 3959644179) (lf 3959644179)) (node (lf 1071953480082833550) (lf 1666395641519816754) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68723839311931) (lf 3309867) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 13624369291) (lf 16711884953) (lf 131951865233436) (lf 13624369291)) (node (lf 990878240020267148) (lf 132506789404873) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466419) (lf 138554908754132) (lf 1466419) (lf 1466419)) (node (lf 12953551024) (lf 3473723) (lf 12953551024) (lf 12953551024))) (node (node (lf 927837190347636870) (lf 16980353243) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 30239724216359) (lf 1071985919098699946) (lf 30239724216359) (lf 30239724216359)) (node (lf 1396146124410372118) (lf 139104597278908) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638143177) (lf 3490139) (lf 15638143177) (lf 15638143177))) (node (node (lf 3691175955) (lf 14967070927) (lf 3691175955) (lf 3691175955)) (node (lf 1548459) (lf 16175194319) (lf 1548459) (lf 1548459)) (node (lf 136901614297241) (lf 3326211) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906611405) (lf 3408241) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 11208417415) (lf 16443416787) (lf 3441021) (lf 11208417415)) (node (lf 102814874558611) (lf 1612345298024710182) (lf 102814874558611) (lf 102814874558611)) (node (lf 62126769446959) (lf 134156727763122) (lf 62126769446959) (lf 62126769446959)) (node (lf 139101174472891) (lf 3457327) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 3154255887) (lf 122610245066955) (lf 1523770) (lf 3154255887)) (node (lf 1812127759) (lf 136355080093896) (lf 1812127759) (lf 1812127759)) (node (lf 102816619585683) (lf 13872528070710125068344) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745097) (lf 3408193) (lf 1745097) (lf 1745097))) (node (node (lf 96766755176584) (lf 139103053766813) (lf 96766755176584) (lf 96766755176584)) (node (lf 127005875364007) (lf 1639371844329750604) (lf 127005875364007) (lf 127005875364007)) (node (lf 100617260679318) (lf 1958111) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410416455883) (lf 3309923) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 119307280507017) (lf 1818844) (lf 119307280507017) (lf 119307280507017)) (node (lf 1941681) (lf 16040943791) (lf 1941681) (lf 1941681)) (node (lf 32439015923739) (lf 3482023) (lf 32439015923739) (lf 32439015923739)) (node (lf 999912930287337614) (lf 3391859) (lf 999912930287337614) (lf 999912930287337614))))) (node (node (node (node (lf 1204359) (lf 1728595) (lf 3252619) (lf 1204359)) (node (lf 972878684850667668) (lf 194620672491619) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 25841409253391) (lf 13577380161132188991536) (lf 25841409253391) (lf 25841409253391)) (node (lf 103366643826858) (lf 3440927) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1812062219) (lf 14832803989) (lf 3441023) (lf 1812062219)) (node (lf 1286173) (lf 1908841) (lf 1286173) (lf 1286173)) (node (lf 11879702673) (lf 68727597867093) (lf 11879702673) (lf 11879702673)) (node (lf 139101174472861) (lf 3424567) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 5301985295) (lf 999919527894007962) (lf 1917034) (lf 5301985295)) (node (lf 237585) (lf 1630362445917274154) (lf 237585) (lf 237585)) (node (lf 4094107701) (lf 2072701) (lf 4094107701) (lf 4094107701)) (node (lf 126457260597382) (lf 3178821) (lf 126457260597382) (lf 126457260597382))) (node (node (lf 12013756563) (lf 16980353181) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 139104127639757) (lf 1400875) (lf 1400875)) (node (lf 35737953558553) (lf 8658034801) (lf 35737953558553) (lf 35737953558553)) (node (lf 129206509461643) (lf 3359083) (lf 129206509461643) (lf 129206509461643)))) (node (node (node (lf 1543626759) (lf 119860996235410) (lf 3449251) (lf 1543626759)) (node (lf 3959660571) (lf 15705358563) (lf 3959660571) (lf 3959660571)) (node (lf 1360112928808026126) (lf 132507124990128) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1548349) (lf 3309861) (lf 1548349) (lf 1548349))) (node (node (lf 10403045515) (lf 14564368537) (lf 1179664) (lf 10403045515)) (node (lf 121506572181645) (lf 66528037642313) (lf 121506572181645) (lf 121506572181645)) (node (lf 16174817457) (lf 136905641320661) (lf 16174817457) (lf 16174817457)) (node (lf 106115490054320) (lf 3359035) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 113811198713999) (lf 68725718605853) (lf 2064508) (lf 113811198713999)) (node (lf 532497) (lf 1071986469458690218) (lf 532497) (lf 532497)) (node (lf 1396146674501828646) (lf 14020102025498287898684) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 7047159881) (lf 3490127) (lf 7047159881) (lf 7047159881))) (node (node (lf 116558702747794) (lf 778319) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550758539) (lf 16980484301) (lf 12550758539) (lf 12550758539)) (node (lf 66524279136281) (lf 3187075) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315628109) (lf 3309933) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 10134610055) (lf 7852466261) (lf 3375485) (lf 10134610055)) (node (lf 3959644171) (lf 1612345848116297798) (lf 3959644171) (lf 3959644171)) (node (lf 1450033) (lf 1666395641519685682) (lf 1450033) (lf 1450033)) (node (lf 68723570860085) (lf 3359023) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10537279629) (lf 12765570287955625000986) (lf 136349911810076) (lf 10537279629)) (node (lf 990895282651824268) (lf 136904835915977) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 32439284441139) (lf 138555110105300) (lf 32439284441139) (lf 32439284441139)) (node (lf 12953518256) (lf 3522875) (lf 12953518256) (lf 12953518256))) (node (node (lf 79724123619464) (lf 14832853149) (lf 79724123619464) (lf 79724123619464)) (node (lf 56628540153895) (lf 1941613) (lf 56628540153895) (lf 56628540153895)) (node (lf 101167352135846) (lf 139104060407996) (lf 101167352135846) (lf 101167352135846)) (node (lf 1663051) (lf 3318163) (lf 1663051) (lf 1663051))) (node (node (lf 3691175943) (lf 14967087321) (lf 3691175943) (lf 3691175943)) (node (lf 1400973) (lf 16175194287) (lf 1400973) (lf 1400973)) (node (lf 136902151184537) (lf 3350935) (lf 136902151184537) (lf 136902151184537)) (node (lf 15906480269) (lf 3457393) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 13355901063) (lf 14295916693) (lf 3539325) (lf 13355901063)) (node (lf 102814874558603) (lf 1071984270166999238) (lf 102814874558603) (lf 102814874558603)) (node (lf 62125695688721) (lf 133605831098546) (lf 62125695688721) (lf 62125695688721)) (node (lf 12685107357) (lf 3506479) (lf 12685107357) (lf 12685107357))) (node (node (lf 3154239499) (lf 120410684874907) (lf 1572928) (lf 3154239499)) (node (lf 6375563279) (lf 136355549880520) (lf 6375563279) (lf 6375563279)) (node (lf 133603213631667) (lf 13872528070709319761976) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745101) (lf 3440961) (lf 1745101) (lf 1745101))) (node (node (lf 1812127763) (lf 16980353237) (lf 1812127763) (lf 1812127763)) (node (lf 100067236438150) (lf 1639378441600868428) (lf 100067236438150) (lf 100067236438150)) (node (lf 1515577) (lf 1949918) (lf 1515577) (lf 1515577)) (node (lf 129206509478091) (lf 3342691) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 119307280490633) (lf 1818840) (lf 119307280490633) (lf 119307280490633)) (node (lf 1941693) (lf 16040911055) (lf 1941693) (lf 1941693)) (node (lf 1414163272303001642) (lf 3514795) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1071970524325265550) (lf 3424627) (lf 1071970524325265550) (lf 1071970524325265550))))) (node (node (node (node (lf 1204363) (lf 1522279351851835410) (lf 3375481) (lf 1204363)) (node (lf 972878684850667656) (lf 194621209362531) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1360113478899417126) (lf 132507057856689) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103366643826842) (lf 3490079) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 5033287691) (lf 16443416725) (lf 3473791) (lf 5033287691)) (node (lf 86322065875085) (lf 66528037642343) (lf 86322065875085) (lf 86322065875085)) (node (lf 16174686383) (lf 68727597867061) (lf 16174686383) (lf 16174686383)) (node (lf 16980091037) (lf 3473719) (lf 16980091037) (lf 16980091037))) (node (node (lf 96216999387275) (lf 1810525) (lf 1966192) (lf 96216999387275)) (node (lf 532509) (lf 1630361895557480490) (lf 532509) (lf 532509)) (node (lf 31339772796967) (lf 14020102025498824900700) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646665) (lf 3293509) (lf 1646665) (lf 1646665))) (node (node (lf 14161240211) (lf 1826911) (lf 14161240211) (lf 14161240211)) (node (lf 32438747488267) (lf 16980484331) (lf 32438747488267) (lf 32438747488267)) (node (lf 66524816023607) (lf 8658034753) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241755211) (lf 3391851) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 4764852231) (lf 133055135768722) (lf 3473785) (lf 4764852231)) (node (lf 6107144219) (lf 16242229475) (lf 6107144219) (lf 6107144219)) (node (lf 1071953480082866342) (lf 132507124957360) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 35738222026805) (lf 3326245) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 11476787339) (lf 16711885001) (lf 1245208) (lf 11476787339)) (node (lf 121508719730837) (lf 66528037642281) (lf 121508719730837) (lf 121508719730837)) (node (lf 16174686353) (lf 139104664576213) (lf 16174686353) (lf 16174686353)) (node (lf 106115490054320) (lf 3391803) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 113811198697611) (lf 14832853205) (lf 113811198697611) (lf 113811198697611)) (node (lf 19596214312) (lf 1071986469458493610) (lf 19596214312) (lf 19596214312)) (node (lf 1396146674501828630) (lf 139104597410012) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 14564270279) (lf 3162451) (lf 14564270279) (lf 14564270279))) (node (node (lf 1237015) (lf 1827035) (lf 1237015) (lf 1237015)) (node (lf 15772115115) (lf 16175194347) (lf 15772115115) (lf 15772115115)) (node (lf 66524816023593) (lf 3227907) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832738507) (lf 3342701) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 11208351879) (lf 14564368595) (lf 3391869) (lf 11208351879)) (node (lf 6107389979) (lf 1612345848116297766) (lf 6107389979) (lf 6107389979)) (node (lf 35737416622121) (lf 134156727894226) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723570860061) (lf 3408175) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 12765570287955624935450) (lf 1425454) (lf 112710479126669)) (node (lf 221207) (lf 136905372803273) (lf 221207) (lf 221207)) (node (lf 32439284424723) (lf 13872528070710125199448) (lf 32439284424723) (lf 32439284424723)) (node (lf 178126521466952) (lf 3350935) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 96766755192972) (lf 139103053766869) (lf 96766755192972) (lf 96766755192972)) (node (lf 30239724199943) (lf 68727060930667) (lf 30239724199943) (lf 30239724199943)) (node (lf 101167352135830) (lf 1056863) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979639883) (lf 3514795) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 100615582834823) (lf 14899970264) (lf 100615582834823) (lf 100615582834823)) (node (lf 1941675) (lf 16040943847) (lf 1941675) (lf 1941675)) (node (lf 33539064487979) (lf 3416479) (lf 33539064487979) (lf 33539064487979)) (node (lf 12322848423038629232654) (lf 3482023) (lf 12322848423038629232654) (lf 12322848423038629232654)))) (node (node (node (lf 13356032135) (lf 14832836821) (lf 3359103) (lf 13356032135)) (node (lf 120409073868939) (lf 1071984270166999206) (lf 120409073868939) (lf 120409073868939)) (node (lf 62126769446953) (lf 2007157) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980091067) (lf 3522863) (lf 16980091067) (lf 16980091067))) (node (node (lf 43433863536651) (lf 999920078253867210) (lf 1687630) (lf 43433863536651)) (node (lf 6375530511) (lf 1925227) (lf 6375530511) (lf 6375530511)) (node (lf 133602945163411) (lf 136905574121688) (lf 133602945163411) (lf 133602945163411)) (node (lf 14228750536) (lf 3473729) (lf 14228750536) (lf 14228750536))) (node (node (lf 10403111059) (lf 14832803997) (lf 10403111059) (lf 10403111059)) (node (lf 126455515504774) (lf 139104396091627) (lf 126455515504774) (lf 126455515504774)) (node (lf 35737953558581) (lf 8658067577) (lf 35737953558581) (lf 35737953558581)) (node (lf 129207314784459) (lf 3359079) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 119309428007061) (lf 1802456) (lf 119309428007061) (lf 119309428007061)) (node (lf 1941645) (lf 16040911023) (lf 1941645) (lf 1941645)) (node (lf 1414163272303001626) (lf 3547567) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1071978770998050958) (lf 3473779) (lf 1071978770998050958) (lf 1071978770998050958))))))
set_option maxRecDepth 65536 in
private def p1112348 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe621efc42107bd 0x10841dc444f881a 0x114e02681fe88a3 0x102a1e0c37f0781) (w 0x11561de840b881a 0xe5222bc28b0539 0xa9c19b44598842 0xe0420f835888b7)) (q (w 0x117e01c81fe88bb 0xeb220fc421083d 0xf541c644618842 0x118e0db80cf078e) (w 0x101a232c37b07c5 0x119e1ac841f883e 0x8fa1cac4510729 0x7740ff445183c2))) (q (q (w 0x61609e818488d3 0xdf4214c42906b1 0x3a4084446b870e 0x11be0b3814c88db) (w 0xd22238c1930355 0x11ce1af8327032a 0x9f223ac26f04f5 0xe0420a44778466)) (q (w 0xf2e1fb83ca88f3 0xe921e6c3d70799 0x10641dd437986f2 0x10641d7447b882e) (w 0x6d223fc38308fb 0xd62240c1b101f2 0x98413d4425884a 0x9f4118822d037e)))) (q (q (q (w 0x9740df448384e2 0x9a4220426184c2 0x121e241843e890b 0x42c244c37b0735) (w 0x9b421f448b877e 0x123621083a084db 0xe6c247c3f7084d 0xe7a1cdc10b06b2)) (q (w 0x59c225439f86fe 0x6fa0b3c43d0872 0x106420b425984b2 0xdf61be83868923) (w 0xdd60678375071d 0xe1e119832b0681 0xe8a1c7c30106b9 0x12560bf849388fa))) (q (q (w 0xb3224bc32b0631 0x9c41ae44998516 0xf4620c83d08937 0x9ea24ec3670895) (w 0xac4221449f84c2 0x113c1d244a1888e 0x113e1598260874b 0x68c251c12d0365)) (q (w 0x894057806c894b 0x2be135844080db 0xfd2112c1d3061d 0x10841f243f586f6) (w 0x802253c40707cb 0x3a40c041c38386 0x10341fe44a9832e 0xfe2255c3b107fb))))) (q (q (q (q (w 0xb5418544218842 0xfec20c83a2895b 0xfe623c83f8895f 0xb5416b830d088d) (w 0x12c6248840888f3 0x41c4841306d5 0xa9419c44b3819e 0xfee20c83fa896b)) (q (w 0x12be18984af029d 0xdae1b6836b0001 0x4cc1c083a1029d 0x12441f9436d880e) (w 0xfce18f83488743 0xebc25bc419072d 0x12ee09c81828973 0xed225ec0d90219))) (q (q (w 0xc841a5437f86fe 0x12fe2308414876b 0xb32260c2a70679 0xc7c18944c385be) (w 0x131e18f834e898b 0x962264c4930299 0x884198425784ae 0xcc616a84c684b3)) (q (w 0xfaa263c49302f9 0x132e1d983f787ee 0x133607980f90221 0x602267c13902fd) (w 0xf9a265c2c50996 0x134e1d184d18832 0x5f226ac2d506a9 0x12dc1f344d786fe)))) (q (q (q (w 0xf1420983ce87cf 0xf3e1ab84c0878b 0xf8225bc2d70699 0x9440df43e1881a) (w 0x130610f81be881b 0x136600b801f03f5 0xd7226dc2bb0611 0xe9408344dd85e6)) (q (w 0x137e11781be874b 0xb0a270c26704f5 0xfac18281070526 0xddc1bd83f1072e) (w 0xeb41d783b30702 0xd5c0cb82d70302 0x99c13e437781d2 0xe06249814e86f7))) (q (q (w 0xcfa1d6c48d07e1 0x37c0ad42b98572 0x12ec09c8380875f 0xfae20a834c8703) (w 0x12ee17f82fb0519 0x138e09a81370965 0x10fa272c13d02b5 0x4f40c54485890a)) (q (w 0x80e10184468317 0x7e2111c223062d 0xd4a273c2f903c2 0xbdc24c44e984a6) (w 0x13ae09e831c8933 0x107e1ac841f0675 0x6fa276c2d70581 0x137a116c231045a)))))) (q (q (q (q (q (w 0x23c11b422b8456 0x3ec184408f83ae 0xb9416544df861e 0x13c60d281b089df) (w 0x9fa0fec35b03f9 0x108c1ac44f38452 0x105e20b84190847 0x3dc16944198692)) (q (w 0xf261e481b689eb 0xf8a27bc2f906b9 0xd321f1c359091e 0xdfc215447b88f6) (w 0x13e61ac8183091f 0x10ac1d5c3c30755 0x7e21e1c359029e 0xbe427dc1ff0032))) (q (q (w 0x13fe114827689fb 0x13ee0fc84fb0389 0x5540ab801b01bd 0x109e21383588a03) (w 0x60214ac2a70529 0xac419f4503812e 0x141e195834e8a0b 0x6fc17c81dd09f5)) (q (w 0x1426123827a83bb 0x9fa11bc097046d 0xf1c0db450b848e 0xcde2338336878f) (w 0xf4a0dbc3c5036d 0x27c12243c587ae 0x5fc247835887a7 0x9ec10f827c87af)))) (q (q (q (w 0xd3e130834e88cf 0x114222dc36508b5 0x9c413e445184e6 0xdc61b88000891f) (w 0x21b9c3730001 0xe24067400186de 0xe261c580ce86df 0xd62067c38d019d)) (q (w 0x104c1ec43598856 0x620280008717 0xdc21c4c4050711 0xf541e3437187aa) (w 0xdce1db8372871b 0xc3a1dbc36308e1 0x9ea1e3c0fb0576 0x1a418c43d584c6))) (q (q (w 0x118a106c317041a 0xeba154c2a90556 0x61a1ecc00500c6 0x11741dc418781e6) (w 0x104e0ed84fa880b 0xc72111c2190445 0xd7210dc3190436 0xbf41ae442b85e2)) (q (w 0x14360d081b288e3 0xab615782ad08c5 0xd22047c24d011d 0x81418d424d8742) (w 0x143e12884748743 0x61e09e81870315 0x9fa0c5c22d04fd 0x5740d845118466))))) (q (q (q (q (w 0x1456171830c8a27 0xfb228bc4f50595 0x13b216dc2db071a 0xc84141845b094e) (w 0xfb616b8418871b 0x6c216cc2d908c5 0x9c427b4419831a 0x118e0f0851688b7)) (q (w 0x6ca1ecc06907b1 0x6dc10344a7822a 0x81e04b8238836f 0xb2a22bc2f708ad) (w 0xacc26f42cb8516 0x79c160451985e2 0x13d416541e783da 0x74414f42cb8516))) (q (q (w 0x19c10744f58546 0x75c10340678486 0x146e0e984de840f 0x6ca28ec3030671) (w 0x47c0d5451f81e2 0xc9c19282d902de 0xc520b7c34d0696 0x3aa16cc241040a)) (q (w 0x7c06e45218722 0x56a00fc29f053a 0xb8418441438286 0x149615a829c8a47) (w 0x8fa293c1750369 0x5d40d8406780ce 0x8fe0ba83428363 0xa3a0efc1df09dd)))) (q (q (q (w 0x143c11544ef85ee 0x4ee09d815a8a1f 0xb9c294c1a706a9 0x14b6178830e8a57) (w 0x9f2297c3fd0849 0x85c0334531845e 0x73c27d453388a2 0x76c03344fb83f2)) (q (w 0x47e08f837480cf 0x35615580d5052d 0x7fa0f7c1ef0981 0xadc26f41e583ca) (w 0x136a155c2f3037e 0xc7c18d43c7878e 0x600085208983 0x149215ac2b5067d))) (q (q (w 0x9ea290c2fd0382 0x8bc24f452584e2 0xdfc0c0422f84fa 0xaf60e982bc893f) (w 0xeda29ac28b05a5 0x45c1b74405880a 0x98c12f81be8a6f 0x14ee08b80ce8a73)) (q (w 0x85e1108217062d 0x143210fc21f0819 0xf5411642218256 0x14f60c68180881b) (w 0x65c25484bf096d 0x12fe13384dc8953 0xc4a26ec26706b9 0x49c186453f8272))))))) (q (q (q (q (q (q (w 0xa5c08182c2824f 0xfd423283f7060a 0x18400443f786ae 0x150606d815880c3) (w 0x60206ec0dd0545 0xbf40e142a38972 0x1326264817e8387 0x12e608484b902f9)) (q (w 0xa821f3c3e70589 0x37c0a1454383a6 0x14f629e83548287 0xc120f2c2f903c9) (w 0xd04152831f049a 0x4e40a6424d8686 0xe561ca81068a8b 0x151e1dc848d0299))) (q (q (w 0x83e10782190485 0x12c41a4421987a6 0x137c0e8820087a7 0x6540be44b185e6) (w 0x7042a144df826a 0x73c0e2454385fa 0x15261418312838b 0xd72184c2b70611)) (q (w 0xd4211dc2c90476 0x1a40a082e7033e 0x67e1958319062e 0x7c616681f105a5) (w 0x9b2164c0d90735 0x8321cdc26709ee 0x28a10bc2170a1e 0xb4c0c48033016a)))) (q (q (q (w 0x88c16680ff01fa 0x7c40df821d0412 0xc64034814101de 0x8ec1064033862e) (w 0xb3401981bb062e 0x1a40a080ef05a6 0x9f2019c319062e 0xce019835b042e)) (q (w 0x64c034c4d706b1 0x3be1e983388147 0x3fe18c821b0669 0xc620a0c2f5021d) (w 0xb7c18542098976 0x8761ee8286842f 0xe82111c32b06a1 0x151c0d5423b863e))) (q (q (w 0x5400d8112862f 0xe8615383048037 0xbc418543d38236 0x940c042b18562) (w 0x3a422c84610212 0xc2e07482c2804b 0x115e0e981cf08ad 0xace17082b3037d)) (q (w 0x114a194c4030651 0x7f40fd440384e2 0x7f61fc834883f7 0xd72017c02f021d) (w 0xbc08943f985f6 0x44e116827c805f 0x11d2229c2ff06b9 0xc0420144d784aa))))) (q (q (q (q (w 0x8de13582368807 0xed2135c27309ed 0xd8425b43b586be 0x85e1778216896f) (w 0xf4a047c269011d 0xd84254426986ca 0x77613881dc87a7 0x148a0dcc1b90825)) (q (w 0xbe4231441385de 0x12a617a835c88c7 0x139a126c3610499 0x9cc0dc44e784e6) (w 0x28e1b180a28373 0xe00180050141 0x562050c3dd0511 0x7bc13d4159802a))) (q (q (w 0x9ce138838e83df 0x113227bc0f10931 0xc32190c4490642 0x9bc121450f85d6) (w 0x148e177830c8487 0x9da2a3c13d01fd 0xb420edc1db0456 0x562168c2cf09de)) (q (w 0x105c1da4159802e 0x8ec1a5441786be 0x11741e28415046a 0xbf424d42358852) (w 0x126e09c814e8477 0x5ba0fec1fd0625 0x108c22e84910772 0x122c0d544ef86be)))) (q (q (q (w 0x3a41f3846c8917 0x132e07484ca87cf 0x7a15bc2b7069d 0x1c4217401f85e2) (w 0xbc414f40718872 0xcd41328276869f 0xd8421341bb8376 0xe561ca81aa866b)) (q (w 0x152e02e813702a5 0x5f40bf802901d5 0x153601e837081d7 0xeac19c82930a89) (w 0xa4e22e8359080e 0x1104218825b06a5 0xd8c23d454f889a 0xd8c202447b876e))) (q (q (w 0x10c4131822c880b 0x4ae09581b28aa3 0x6aa2a9c1e1087d 0x118c136445588aa) (w 0x4e40754555815e 0x5841ba455788c2 0xc94156455982d6 0x79c1a48473060a)) (q (w 0xefc1f2849107ea 0xedc23d83b90776 0x220f3c2d70326 0x13d40df409b8136) (w 0x1124190853e855b 0x12e02581c28777 0x11020e1c3e3052d 0x25c22043e383ae)))))) (q (q (q (q (q (w 0x5bc0f583c888e7 0xc9c19281cb023e 0x102c14a8339067a 0x109423283c10922) (w 0x64c19a83590846 0x134136416f854e 0x14402780088397 0x110423e8502809f)) (q (w 0x137414ac26f0846 0x64c1b1820906ba 0x82621d80e5087a 0xd02192c1ff04d9) (w 0x154404243278466 0xd72052c0a50166 0x2ce0c98363052a 0x111417d80e5087a))) (q (q (w 0xa5417d84dc852b 0x3940594295888a 0xcd604684308167 0xa4422384a1061d) (w 0xf2624f8358867b 0x10c219ec0f10679 0xd1407f447b818e 0x2cc1338452893f)) (q (w 0x10f424f84bb051a 0x127e21d8295057e 0x9b405781b90555 0x137422e40b38166) (w 0xaae16b8349082a 0x64c1b180b3088e 0x111c13683ec8167 0xd8c05982f50602)))) (q (q (q (w 0xaac19e40b38326 0x127c19680b305fe 0xa5421e819306c6 0x2ce104831f0876) (w 0x394051827304d9 0x10e405984490272 0x12a2051c43b087a 0x4541db40b384e2)) (q (w 0xd2420e83c1061e 0xc6410d831f0566 0xd8c24c828b05aa 0xaa414b42098326) (w 0x34409a824b0492 0x25c0a083d7046a 0x10142208465022a 0xfe4133826f084e))) (q (q (w 0x110c22583190502 0xd8c0c982fb0412 0xd2415284ac8283 0x101c20a81150672) (w 0xfe4133845d080a 0x64c1b18141063e 0x10120a0c44b05f6 0x220b7c36302de)) (q (w 0x13c192405180a2 0x78413382fb0416 0x1304027c26d015e 0x78416782d501de) (w 0xa9c0b7826d015e 0x3fc140828b0886 0x112c0b38141088e 0x64c1b183450872))))) (q (q (q (q (w 0x1452077c2fb087a 0x8ac13e4141822a 0x49a104c27102df 0x16a093c2fb05c6) (w 0xae40118235806a 0x10bc06382330862 0x45409080cb085a 0x111c18d804f080a)) (q (w 0x9c429881dc809f 0x10bc1238510852b 0x117420a80cb0696 0xc7c196829504da) (w 0x13e0c98363009e 0xe4414b814701d5 0xb5416683890502 0x10541bf84650692))) (q (q (w 0xd8c22e8359084e 0xa560af81630326 0x2bc0ee81d109cd 0xcb4152829504da) (w 0x8cc1a08343063e 0x13c0ae8165085e 0xbec0808443024e 0x9b422e404f888a)) (q (w 0x6fc1a48521082a 0xcc0f8821b063e 0x13c24c828b05aa 0x64c1b1843901de) (w 0x13e22282fb087a 0xa41b883930aad 0x5f40bf801100e6 0x1234230814d0936)))) (q (q (q (w 0x78405740118272 0xc0c16d402984da 0xd2410981cd03da 0xc8419d8339076a) (w 0x64c1b183450896 0x3be21e83b70892 0x49e1eb80b70785 0x3bc119848f04da)) (q (w 0x101c20a80cb085e 0x64c1b180110772 0x10e42248139087a 0xc4c14085548023) (w 0x3aa077c42108ba 0xa041c883130956 0xd2416a82cd0712 0xd0418f80ef082a))) (q (q (w 0x57c0b2842f0466 0x440ae816702c6 0x111421e819306c6 0x13c21c84490272) (w 0x46080844505f6 0x13ec10081e300a1 0xc040dc81bf039e 0xc7410d820b04fa)) (q (w 0xa34133826d015e 0x1034247404f857e 0x8a4285405184e2 0xc6418f841f0696) (w 0x44a075c45d082a 0x81410340ef87aa 0x3bc137831d0882 0x31c2188051087e)))))))) (q (q (q (q (q (q (q (w 0x108c1e880cb085e 0xafc1468363009e 0x7240db404f887a 0x8e40fb80730227) (w 0x8dc125824902a2 0x34401c809703ae 0x10fc08781110882 0x10c4077805104de)) (q (w 0x454065842f018e 0x10141d583cb07a2 0xd8c1ac84270846 0x12c0f1800880a3) (w 0x79c090842d0806 0xc6418d82810416 0x8a4247404b86c6 0xd2420d840b0676))) (q (q (w 0xb5c1b1804b063e 0x12e0c980b3088e 0x2ce0658477085d 0x9b4057804b0896) (w 0xbfc188805104ce 0x14607784308097 0xf8a025c04b0871 0x9f421f84ed04de)) (q (w 0xf741f2848f050e 0x9341a4811f082a 0xd0c18f84a105ae 0x59421782330682) (w 0x12c0ae816702be 0x10e4188804f0522 0x4421e819306c6 0x9bc23983d68023)))) (q (q (q (w 0x31c21880ef04ce 0xd8c025c0cb085e 0x10f422481390326 0x10ec05180110872) (w 0x10bc06380508023 0x25c1eb404f8196 0x1172028c441015e 0x135c21840a3890a)) (q (w 0x344087411f811a 0x6de12a84e08243 0x19a0dcc4cd0365 0x19e13781bd04a2) (w 0x5740a680f30241 0x9ea0dec1b3036a 0x11fc06041c984aa 0x23424a41cd8302))) (q (q (w 0x63421d8431037a 0x23c22041bd8366 0x114c1e2844504de 0x384214843f0932) (w 0x43c0e5804d0092 0x3f407984310372 0x112c1af81b30a1a 0x12ec07f404d8a4e)) (q (w 0x10b42938345009a 0x48c2868431018a 0x47c220404d8022 0x684218408f812e) (w 0x6cc026842f0186 0xf5a026c0110246 0x234180835f04da 0x149c21881bd0896))))) (q (q (q (q (w 0x6cc0c6843b0a1a 0x30c286843081c3 0x4e4070c0e1085e 0x10e4091804d0892) (w 0x10ba008c0110876 0x1d41b5404d8196 0x44099804a81e7 0x10ec21e819306c6)) (q (w 0x43e26b80ae8097 0x3820d0c071029d 0x4409984390246 0xc7c25a40118096) (w 0x113417a850e8097 0x13cc20f40e18022 0xcac225848304da 0x442268353063e))) (q (q (w 0x11341a9832b02ce 0x10f422383690022 0xce419883048373 0x99413d41bd854e) (w 0x74627f833a8397 0x7761b385110895 0xb620f3c48304d9 0x108c1eb83fb0116)) (q (w 0xbac283408b80a2 0x94c05741ed8896 0x75c0ec800083e3 0x8440f581128003) (w 0x411b823903ee 0xf341e2837f0302 0x1d405c842906b2 0x609b8139012e)))) (q (q (q (w 0xe408880e50791 0x99c08080010182 0x25c138843f06b6 0x494027826f0882) (w 0x6066842d0872 0x2e60ae838702cd 0x99c214837d0001 0x7b42234001809e)) (q (w 0x1124000836706d2 0x99421c843b0272 0x4422680c70862 0x49c21c4001887a) (w 0x10f4027800104ce 0x14440b340018876 0x49407081b88203 0x4040ee8001031a))) (q (q (w 0x10b4063843104ca 0x10f4065842f019a 0x10b2000c011089a 0x1512070c0cd024a) (w 0x13e41d580e50242 0x112409c80e106b2 0x25c08081dd0002 0xd6c13782650882)) (q (w 0x13c217843104ce 0x10e421d80cb018e 0x621e8011089a 0x2070c32b06a5) (w 0x68c22641018246 0x4040d980010022 0x30c21740018002 0x111c250852c8023)))))) (q (q (q (q (q (w 0x39c1b541018886 0x44e133804e8223 0x1441be81490181 0x64c1b184050852) (w 0x132a090c441012e 0x6ce16b812383ae 0x6e604b826f0881 0x126401982d507e5)) (q (w 0x14dc03a81108067 0x4d409b80c10302 0x144090837d06fe 0x64c1b1842906b2) (w 0x10fc0228441012e 0x10e4027826f04e2 0x10ec21b844d087a 0x44621e81130002))) (q (q (w 0xeac09b854b07ad 0xa2406a412186b2 0xdac1b8836f07b6 0x8940f981be83b3) (w 0xa2c01941dd861a 0x7ae263814c8067 0xa2c27b8307003d 0x7b60b584b2803f)) (q (w 0x5ec060807503b1 0x5840f6417b826a 0x5ec0a9814d00ea 0x10a41be80d90242) (w 0x10941f083590756 0x129c083417b81ce 0x5ac069814c83b3 0x63407481d883db)))) (q (q (q (w 0x24c09b84f883b3 0x76606981d88127 0x7ce08680bb02a5 0x7cc06b80d30965) (w 0x137c04984f9012a 0xd641bf83ab073e 0x22c1ad82cc812b 0x105c1a4824705aa)) (q (w 0x12ca045c45d082a 0x5ac0f9c07300ea 0xeac06c829302a6 0x15120fbc13906b2) (w 0xf742ac837501a6 0x22c0ca81f7050a 0xa041ac83ab057e 0x4e404a80e701ca))) (q (q (w 0x7de07484448117 0xdbc14480e3052d 0x1041b9836b07ba 0x364083810d007a) (w 0x4340a580c08403 0x12f41658442840f 0xecc24484370872 0x108c13682f90052)) (q (w 0x1134225835f08fa 0xa417c845f0002 0x11f4211826d04ce 0x82e226844b06be) (w 0xbf423c85090699 0x12f40848443022a 0x10541d9848906be 0x846133818108c2))))) (q (q (q (q (w 0x87c25b84b1088d 0xe4247827b048e 0x2bc10584450422 0x1054211826704da) (w 0x10e40c0846108fa 0x10ec0478001086e 0x82e226844b06be 0x804221828b01fd)) (q (w 0x6541888437057e 0xe7c21c80930416 0x4cc21283e106b2 0x1134225835f09f2) (w 0x24e21d808f0002 0xf402081d909c5 0xe7c0498445040e 0x10a41ac84f906fa))) (q (q (w 0x23c00084370872 0x1134105844b06be 0x10c408781110876 0x113421d820b032e) (w 0x52414580ea807b 0xc440bd80c10886 0x10a41be80e9088a 0x24e1af83d70266)) (q (w 0x11a40a8822d00e1 0x5ac13882f9091e 0x11408284e3087e 0xf5c04980390082) (w 0x1114073808f0872 0xd7c1ac83ab01d2 0x3ae03980f28127 0x3ac060810502a5)))) (q (q (q (w 0x6540bb81ed06de 0xd641be83ab0126 0xd7c04784390852 0x13ec13e409381ce) (w 0x9b401482f90a6a 0x3a4222809304ce 0x10dc225803d01ca 0xf621d8001089a)) (q (w 0x43408a80d90201 0x77413d40938212 0x123c09880eb88ce 0x10fc216827105e6) (w 0x111c04980450076 0x11f4244842306c2 0xe7c10340f38766 0x3fe214835906fa))) (q (q (w 0x1c40ba812d0359 0x24c1ce837d0182 0x10e407f8361088e 0x123c1ea822a81ff) (w 0x3fc022843f04e2 0x6040c681970862 0x23c21c80f30306 0x1384128822a81e7)) (q (w 0x3fe13680af091e 0xa2414b40f381e6 0xdc4152810587b6 0x52c2218233047e) (w 0x304019807100ea 0x10941be841507c2 0xc4421c842908ba 0x34c2714033888a))))))) (q (q (q (q (q (q (w 0x42a087c0e701ae 0x111c177810f0282 0x10e409b803306c2 0x111407380e5011e) (w 0x4b428a414181d2 0xf5c1b0844705de 0x4142504149811e 0x8cc11f8371054a)) (q (w 0xdf4060807100ea 0xe641ce836107c2 0x4dc08781410066 0x23c18884390292) (w 0x3a422280e701ca 0x4160d880708067 0x111c221801f0201 0x10a40a9836101b2))) (q (q (w 0x3041c2837d06f2 0xcc0c68177020a 0x3a4222808f0872 0x1134088803d01e6) (w 0x7e00084370876 0x9c417c84690411 0xce01c8045087e 0x1114019839b003d)) (q (w 0x10dc01e80f301d2 0x10ec0008111089a 0x114423c8444803f 0x110c102824705fa) (w 0x12f418a83b50692 0x118424483fd082a 0x5f408a83b30762 0xf61af81390972)))) (q (q (q (w 0xf40cb81c90861 0x944116403d84ce 0x5b4247842f04f6 0xf405f80bd0702) (w 0x254133826d015e 0x4e4226835f0642 0x1224049403d8892 0x7fa049c4390766)) (q (w 0xbcc258848f03de 0xe4022843f04e2 0x111c04781830126 0x252049c4390272) (w 0x112c049836101fe 0x112409c844d007a 0xff41dd403d8872 0xd7c22484250116))) (q (q (w 0x9e2045c321089a 0x65c21882550a66 0xb4c16a828103fa 0x2bc01482f905a2) (w 0xc84045826704da 0x112409c844d06be 0x24e04783d68117 0x21419382270665)) (q (w 0x1bc038823302ea 0x144c24d406f8182 0x63421c8105010b 0xe1423e837902fe) (w 0x4e4047806f0706 0x22c22580330892 0x3a4222843901ca 0x112c07f8437007a))))) (q (q (q (q (w 0x39407484450116 0x10e421d801f007a 0x7e0888001086e 0x35201ec0e900d1) (w 0x4dc27183730142 0x1be16f852280d3 0x22e08a811b088e 0x125c22281330079)) (q (w 0x85c2234095833e 0x46c15884468143 0xb0c08382d5022a 0xa04145844501d2) (w 0xd64268839f012a 0xa7a04ac4430846 0xbdc14583190096 0x9a41d6846e8097))) (q (q (w 0xe9423740d581b2 0xb1412d84d481e7 0x26604c802b0882 0x5740d781a50669) (w 0x43408a80bb02a2 0x36407fc181020e 0xa9415380a08203 0x4c0858299022a)) (q (w 0x45410b4013801a 0xa9c00784470216 0xa2414b829b054a 0x4c0a8855907ba) (w 0x111408080e700d2 0x3a407f400f81b2 0x58400984b28143 0x7b40a6815301ce)))) (q (q (q (w 0x3a07fc0d902fa 0x28422280ff0272 0x11f41cf83ab07c2 0x108c1ac84250242) (w 0x26427140a181b2 0x6042228335034a 0x4cc0a3810f0096 0x34c06b80d10886)) (q (w 0xa94182844681ff 0x126414f84c305aa 0x41617b81018516 0x33c14283230625) (w 0x4b410b410b87b6 0x44615282a7088e 0x10fa090c00d09c5 0x2c02180dd0382))) (q (q (w 0x154c28b400b886e 0x43400584e3007e 0x421b84390876 0x77c099821b037e) (w 0x2e145801f05ee 0x8e201fc0410a99 0x2c2718441004e 0xc7c102833901c6)) (q (w 0xf141458319063a 0x4cc212840b0852 0xeac0a8800d020e 0x421b810d0872) (w 0x2e21d8359073e 0xb74236831f0a39 0xb540f4802706a2 0xfbc143830b058e)))))) (q (q (q (q (q (w 0x138c1b783750716 0x5dc0a3804b088a 0x6341a28133026a 0x34c06b80d10886) (w 0xcbc1a9400d8622 0x11040ef8257037e 0xbdc14584f5012e 0xce418182dc8083)) (q (w 0xd441b9831f07de 0xb1c16a81e90056 0x10c2015c3450616 0xaa021c0910132) (w 0x1742368373043a 0x634021814f0176 0xac0ae84188057 0x63427c8041088a))) (q (q (w 0xe7c21184d10886 0x109420583590756 0x414222402b8622 0xac07280e90206) (w 0x108c2688443001a 0x10942058359073e 0x35c068845d07e2 0x1a40098150801b)) (q (w 0x39c22c848d07be 0x22c0d583950772 0x4e06c8367088a 0xde40c080b702a1) (w 0x12f41cb839908fa 0x3a41ca853b007e 0xd9c09a81370026 0x22c0fb401381b2)))) (q (q (q (w 0x4a015c31703d6 0x3641b3802b0272 0x11641f882688027 0x22c16f8107088e) (w 0x45c090404185aa 0x41c0868151004e 0x13441cf83ab058a 0x1384013c42306b2)) (q (w 0xb5402084450087 0x3641b3817706aa 0x6442188265031a 0x35422340418026) (w 0x1a61aa82d505be 0x3a40c180bd0979 0x11f41ac8069088a 0xe9c1d183ab0912))) (q (q (w 0x10c4132804108de 0x364009818d0322 0xabc090401386ce 0x130c19c8151088e) (w 0x39c18f848d0816 0xc641dc83bd01ca 0xa2c0d5848b072a 0x4cc1b3808b05ee)) (q (w 0x9a020c1390892 0xbc418682d509ba 0xe5408a811b088e 0xd9c020844501d2) (w 0x10f40b380130886 0x421b801f0896 0x12a013c43b0872 0x1061b3808b08aa))))) (q (q (q (q (w 0x6ac1dc802509c5 0x111c178850e804b 0x111401281150236 0x34406b80d30082) (w 0x4cc09c8449004e 0x59c009844306ce 0x10dc00f844b087a 0x9621d84390002)) (q (w 0xdc408581010891 0x5f402e80e501ce 0x10841fa814f02fe 0xee41df848d08c2) (w 0x111404582f70356 0x35c06880130886 0x9e1b3802b01a6 0xbc4187844f04f5))) (q (q (w 0x6ac08a811b088e 0x5f413384610772 0x9401380e9007a 0x59c009844306ce) (w 0x10dc00f844b087a 0x9621d84390002 0x3440dd82670015 0xb940df845709ea)) (q (w 0x5e41b382f70516 0x59c009844302ee 0xd5400084370896 0x10c41328353065e) (w 0x940c6843d0322 0x10ec21c81390892 0xd9c021400b803e 0xcec13384fe804f)))) (q (q (q (w 0xfa4268840b0846 0xdbc1c582870616 0x2c222802701a6 0xd541a982d5063e) (w 0x4c1b3813902ee 0x421b844b02ce 0x9940c7818d0872 0x10ec01281910862)) (q (w 0xab2005c01f087a 0x9e17b828b065e 0xe7c25780bf0211 0x112418984010a5e) (w 0xdbc1c58285004e 0xd9c07980d101a6 0x9e18f84450886 0xae1d584e106b1))) (q (q (w 0xac0f681f3029d 0xd4c172802701ce 0xd9c222808b06aa 0x11ba009c2650026) (w 0xdc2013c3670056 0x13e4268805d0132 0x72a015c4230786 0x34c067802b04ce)) (q (w 0x4c074802701ae 0x63c21882650016 0xd9c012818d0322 0x10e421d843d02ce) (w 0x112c00f8001086e 0x11f404781808017 0x2ec0a84013872e 0xd6423e83ab0302))))))))) (q (q (q (q (q (q (q (w 0xfc06740258846 0x45403784470232 0x4d4009810d020e 0x77c0574027826e) (w 0x86c20381bf08ba 0xbdc145804b09ea 0x112406880d90886 0x110c17384988057)) (q (w 0xf621c84490142 0x6f201fc12d00dd 0x3a020c3f1080e 0x1164246846107be) (w 0x7c4020400f8272 0x111401f8447001e 0xbdc01485348083 0xca2014c4490886))) (q (q (w 0xf3c19c8375042a 0x3c02084070232 0xfc22380290222 0xac01380e5007a) (w 0x4d40998345088a 0x542007c4390272 0x2f405f81810926 0x3a4009810d004a)) (q (w 0x134420580fe804b 0x1124211842508fa 0x9ea013c0d90272 0x9c015c26703e2) (w 0x3e21c800f004a 0x9c417980eb091d 0x41c08a8045087e 0x4e0748013021a)))) (q (q (q (w 0x10fc04780450399 0x52c221842b04e2 0x1114074801301b2 0xd5c1b28447007e) (w 0x1c2007c439001e 0x1c2009c26d0906 0x4340a88045090e 0x9621c839f0756)) (q (w 0x7c4274831f03a1 0x9e1ac8267015e 0x32012c0250822 0x112401280d90056) (w 0x4e40078177031a 0x63425140258872 0x3c0128365088e 0x68c289400f8896))) (q (q (w 0x9b423580c0804b 0x10ec012800e807b 0x2c00f8001086e 0xd942528446801f) (w 0x53c00984230083 0x5f41d8847d06f2 0x36426440438872 0xc44049808f0052)) (q (w 0x111401f844706ca 0x10e402180e501d2 0x101c0134025804a 0x32013c48d0756) (w 0x5340a780d90026 0x63401380250872 0x128c223400d804a 0x940c6800d06ca))))) (q (q (q (q (w 0x10ec012818d0a26 0x112c00f8001086e 0x682006c00f0016 0x9b41d8848306f2) (w 0x14408f83d7099e 0x36408540138872 0x39c0f6814d06e2 0xeac03a807301d2)) (q (w 0xd641e184f907f6 0x23c01580410846 0x9622584390892 0x10da013c2810989) (w 0x39c0f94025804a 0x11413684f9007a 0x23c0208029887e 0x10bc241816b02c2))) (q (q (w 0x34012844b02da 0x10e421d800b001e 0x2e00f8001086e 0x25c21881a70a9d) (w 0x361958345011a 0x123c13681c30129 0xcac119833f054a 0x994218400f809a)) (q (w 0x960c6819101c2 0x8ec23e826d0845 0x36408784430302 0x940068439001e) (w 0x3e09984970502 0x8cc19f82eb056d 0x111c026803d8656 0x10ba007c00f06d2)))) (q (q (q (w 0x10f421c81650172 0x10bc01e8446807f 0x1060d580cb0236 0x53c223803d00e1) (w 0xde41dc804106d2 0x3c0bf83b108c2 0x10e40068025007e 0x99c059400d887a)) (q (w 0xa2007c139024e 0x11042a2809701a6 0x9e41ac826f0756 0x4e411981e70906) (w 0x63c218804d04ca 0x3e21c800f0322 0x10c4220826508e9 0x1412012c08d012e))) (q (q (w 0x110c250834f004e 0xec406880d907fa 0x8cc01284cf0992 0x9fa013c4470272) (w 0x9c0c8843104ca 0x3c1b4804d0466 0x120c014400f8872 0x9421c84490272)) (q (w 0x57c0b2842f0352 0x34224800f02c6 0x421b84390876 0x3621e800b003e) (w 0x83411582b50519 0xb9c176826104ba 0x68c11180e109d2 0x34005801f0656)))))) (q (q (q (q (q (w 0x1c401583c2801f 0x4e4009818d0362 0x94c27040138872 0x10e409c805107ae) (w 0x9c41174025811e 0x6c421781690052 0x4c012818d028a 0x4e04784390272)) (q (w 0x1c4012c1a30361 0x133c1d883790936 0x10c2013c439011e 0x9421780c309e2) (w 0x7da012c02702ba 0x11f406081830066 0x2141d483a306fa 0x940c681b100e2))) (q (q (w 0x4e4047801306ae 0x3400784490872 0x421b843b0016 0x3ec1674001803e) (w 0x6c030400b81e2 0x36c2a08155005e 0x3e19a843a801b 0x4e23381dd04f9)) (q (w 0x6e274825904ed 0x7e21e8271009d 0xaea012c04f0879 0xc3c02d8081001a) (w 0xc8419b400d8252 0x136c18682a509ee 0x9e22582e10826 0xa607482a308d9)))) (q (q (q (w 0x10dc0228027088a 0x8b41188037001a 0xd8c00082290466 0x7c21f844d0326) (w 0x31c218843b0372 0x33421680cb085e 0x28c1f54027887a 0x4bc015c30d05aa)) (q (w 0x10b4013827f048e 0x64c1b18025019a 0x7c21e843b089a 0x9e137804e803f) (w 0x4e08a801304f5 0x342228123086d 0x894116803705c2 0x1104000843b0466))) (q (q (w 0xc3416a843d004e 0x9fc123802a801b 0x10c4216842f001a 0x10fc06380cd0196) (w 0x45400982710372 0x11341b18193003e 0x3621e80270876 0x9fc11682e90a51)) (q (w 0x32c218842f04ca 0x3621e800d018e 0x55c05280650011 0x8403d807d008e) (w 0x49402d80570102 0x4e13f822d006e 0x10b406384310002 0x10f4065842f019a))))) (q (q (q (q (w 0x1fc07c80b4803f 0x2e018800a804f 0x2d2015c15900a6 0xac02a80f900fa) (w 0xb40524027804e 0x8403d807d00a6 0x9c02d80570102 0x111413f822d006e)) (q (w 0x400f84370366 0x10ec0dc844d0326 0x9c421f826f0882 0x31c218800d088e) (w 0x32c21780cd085a 0x112a00fc43d004a 0x9e226819309de 0x2402d800b00a9))) (q (q (w 0x1ac0568077088a 0x934044808705ae 0x11340c9802702e6 0x91c00684470876) (w 0x97c0df8023038e 0x9d4066842d04c6 0x10c4065842f003e 0x421e8025018e)) (q (w 0x2c08a82348017 0x97c13181bf0046 0x10c4216842f003e 0x10f406380cd0196) (w 0x11f416a853c8017 0x11b40eb839707ce 0x114295844501d2 0x10fc0008013086e)))) (q (q (q (w 0x10b406384310876 0x10f4065842f019a 0x10bc00984370236 0x3340658431085a) (w 0x9c40dc8441018e 0x421d827b04de 0x2c0068447087a 0x34132847a801b)) (q (w 0x10f4089843d0016 0x2c1ad804e8017 0x36110800b887a 0x4e00581a30255) (w 0x7e07e80f70311 0x26a012c0ed0311 0x3d40584027813a 0x92015c19d0312))) (q (q (w 0x3e42874025833a 0xc60cc812a805f 0xce0cd851f0309 0xe82012c09d0049) (w 0x474236403d86ca 0x6a01fc445088e 0x120200dc19b04a6 0xa342a3404182e2)) (q (w 0x11606f84e48087 0xc72023c0df0275 0x9b2025c13f07b2 0x13f2026c26708e2) (w 0x8f426c405183c2 0xa34133831d02b6 0xa029c04d04d6 0x740fd4003836e))))))) (q (q (q (q (q (q (w 0x13ac029823d002a 0x9b422d828d027a 0xdea001c04d0006 0x136033801d8456) (w 0xe057826d0006 0x14e13381db0485 0x10ec22383d30861 0x954007c44d001e)) (q (w 0x14c02ec24704a6 0xd74179844504da 0xe3c21b800304d6 0x132029c26704da) (w 0xc029826d030e 0x135401e4003815e 0x63422683f103e2 0xfc014837708b2))) (q (q (w 0x111c222803b023a 0x91c0074029811a 0xa421685250026 0x6dc221843b0862) (w 0x112c13384bf08e2 0x9ac22284370006 0x9b4133838f04da 0x4e133801a801f)) (q (w 0x11c400180330085 0x6e007826704da 0x15240ae81330a01 0xfdc20783ff0672) (w 0x111c16b82a70506 0x113419084430892 0x11c421b801b0026 0x112c1ab8267071e)))) (q (q (q (w 0x3c25f84450006 0x44c21e400384da 0x99c13680510006 0x87c2704003815e) (w 0xc03c837b0462 0x3e14682730096 0xb40fd81c504ed 0x1740f182670486)) (q (w 0x10dc022804b0012 0xa3422282730006 0x9b422d826d001e 0xe34224400f815e) (w 0x94c2268443088e 0x18c122824103aa 0x8ac03c844b00be 0x19c1338229045a))) (q (q (w 0x4e1bd80af04da 0x6e001800f088a 0x11c032805d0481 0x99c21b83af07b2) (w 0x9cc22280af0006 0xc004801b04da 0x2bc007828f08c6 0x27c10c401b84da)) (q (w 0x4c0a14029800e 0xa4003800304e6 0x2bc00d826d03c6 0x912001c267001e) (w 0x1112009c267041e 0x4c01681e50006 0x9b400d800703c6 0x12fc0078267015e))))) (q (q (q (q (w 0xbcc28d83c68007 0xe001826c800f 0x9b400182fd09b9 0xb02007c4390007) (w 0x344140815109a6 0x74c0e78543053a 0xb5c25f84468027 0xcec2048491068e)) (q (w 0x10bc273816d088a 0xd5c114822d039e 0x94c226800f048e 0x93c12881bf04da) (w 0xc841bd801b89c2 0x112a014c4e104a6 0x944133802902de 0x8b4217402989c2))) (q (q (w 0x1384128816d06f6 0x1464003402d801e 0x7e40ea8012800f 0x4e0e7826705fa) (w 0xa341e7836d0631 0x111c16b80130886 0x139c18f8445000e 0x8b40e7801b00e2)) (q (w 0x113400780030452 0x9440df826d04a6 0xb401484e1049e 0x94400e837b0896) (w 0xe16480af09c2 0x1e21e83630899 0x9fa007c0c9085d 0xbac22340138a72)))) (q (q (q (w 0x9941aa843d06d2 0x31c21a401b834e 0xd6c017401d86ce 0xd5418482608053) (w 0xa400e82eb06b6 0x10ca00ec01b087a 0xda400d801d018e 0x6e1178007087a)) (q (w 0x1a00ec49d0879 0x4a003c01d0036 0xd402d80230102 0x6d40b880108027) (w 0x400681310862 0x6e01880118016 0x7600d80cb0879 0x11ec00e8013085d))) (q (q (w 0x10f2009c01b087a 0xb600d8029818e 0x7d401185390315 0x7a011c05700b2) (w 0x7d4116401f804e 0x8400a805b010e 0xd6c1868023003e 0x4c0168431009e)) (q (w 0x10f4008801d085e 0x10ba008c12f0036 0x10c400080c30082 0xa4000c031001a) (w 0x24035802a801b 0x3421880cb085e 0x26000800b087a 0x2c00680250861)))))) (q (q (q (q (w 0x110a004c0090002 0x56415084390006 0x8cc03f8003857a 0xd6c003801104fe) (w 0x5c00c8039009e 0x12421b805b022a 0x32c217802100aa 0x4e0048001087a)) (q (w 0x4c03680f10311 0x84002800b00b6 0x10f4065842f0012 0x2b40c540058002) (w 0x342188005006e 0x421e80cb085e 0x10c4000800b0056 0x67405a4005801a))) (q (q (w 0x32c217818b006e 0x2c0068431087a 0x5402a40098002 0x242a880ab0106) (w 0x10f4065842f0042 0x342188005004e 0x10da004c0010016 0x454119807f0006)) (q (w 0xe40248019002e 0x2a402a805b04fe 0x10bc0108009014e 0x9c02780cb06b6) (w 0x2c0038011000a 0x342188001087a 0x143409682028003 0x9c421f80cd087a)))) (w 0xe000842d01de 0x10b400180c50861 0x4216800f0002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1112348 : (runProg 5 (evenMask 217) (s1112348,get4 s1112348 0) p1112348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  intro h15 h16 h31 h40 h43 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have good : Claims4 f s1112348 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z2009 u104 104),Z3841,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z611,Z2488,Z611,Z611⟩,⟨Z1129,(R u127 Z2852 127),Z1129,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),Z3341,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z172,(R u98 Z2157 98),Z3881,Z172⟩,⟨(R Z665 u79 79),(R Z2645 u123 123),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1202,Z2966,Z1202,Z1202⟩,⟨(R u86 Z1540 86),Z3572,(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u15 Z317 15),(R Z2325 u125 125),(R (R Z4114 u43 43) u107 107),(R u15 Z317 15)⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z2721 u55 55) u61 61),(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z3120 u123 123) u128 128),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z1778,Z3619,Z1778,Z1778⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2369 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z2782,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1398,(R u63 Z3266 63),Z1398,Z1398⟩,⟨Z1892,Z3787,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z2096,Z3859,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z617 u80 80),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2906 u104 104) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3488,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z211 1),Z2223,Z3885,(R u1 Z211 1)⟩,⟨Z704,Z2655,Z704,Z704⟩,⟨Z1218,(R Z2990 u50 50),Z1218,Z1218⟩,⟨(R u16 Z1625 16),Z3578,(R u16 Z1625 16),(R u16 Z1625 16)⟩⟩,⟨⟨Z332,Z2335,(R (R Z4121 u43 43) u107 107),Z332⟩,⟨(R u16 (R u15 Z782 15) 16),Z2729,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨Z1344,(R Z3199 u61 61),Z1344,Z1344⟩,⟨(R u40 (R u34 Z1800 34) 40),Z3641,(R u40 (R u34 Z1800 34) 40),(R u40 (R u34 Z1800 34) 40)⟩⟩,⟨⟨(R u65 Z452 65),(R u63 Z2396 63),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1038,Z2793,Z1038,Z1038⟩,⟨Z1402,(R u63 Z3273 63),Z1402,Z1402⟩,⟨(R u34 Z1911 34),Z3805,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z2122 34),Z3864,(R u1 Z102 1)⟩,⟨Z626,Z2594,Z626,Z626⟩,⟨(R Z1179 u95 95),Z2912,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1503,Z3521,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z233 65),(R u112 Z2267 112),(R (R Z3950 u43 43) u107 107),(R u65 Z233 65)⟩,⟨(R Z718 u80 80),Z2678,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1228,(R (R Z3015 u90 90) u114 114),Z1228,Z1228⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3593,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨Z345,(R u112 Z2357 112),Z345,Z345⟩,⟨Z917,(R Z2751 u125 125),Z917,Z917⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3225 u125 125) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3735,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u15 Z518 15),(R u127 (R u112 Z2416 112) 127),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u127 Z2837 127),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1426,Z3325,Z1426,Z1426⟩,⟨(R u98 Z1937 98),Z3826,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2148 98),Z3875,(R u65 Z127 65)⟩,⟨Z638,(R (R Z2619 u55 55) u59 59),Z638,Z638⟩,⟨Z1189,(R (R Z2960 u123 123) u125 125),Z1189,Z1189⟩,⟨(R u86 Z1528 86),Z3539,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z300,(R Z2302 u61 61),(R (R Z4039 u43 43) u107 107),Z300⟩,⟨(R u16 (R u15 Z729 15) 16),(R (R Z2696 u84 84) u114 114),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1248,(R Z3093 u59 59),Z1248,Z1248⟩,⟨(R u98 Z1735 98),Z3614,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z2363,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z935,Z2767,Z935,Z935⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1867,Z3765,Z1867,Z1867⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R (R u112 (R Z2484 u80 80) 112) u128 128),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u127 Z2846 127),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1453,Z3333,Z1453,Z1453⟩,⟨(R Z2005 u104 104),Z3833,(R Z2005 u104 104),(R Z2005 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u40 Z2021 40),Z3849,(R u65 Z24 65)⟩,⟨(R Z613 u80 80),Z2499,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1130,Z2872,Z1130,Z1130⟩,⟨(R (R Z1473 u31 31) u61 61),Z3462,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z185,(R u98 Z2160 98),Z3882,Z185⟩,⟨(R Z666 u79 79),(R Z2646 u123 123),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u86 Z1210 86),Z2969,(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u86 Z1541 86),Z3574,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨Z319,(R Z2326 u125 125),(R (R Z4118 u43 43) u107 107),Z319⟩,⟨(R u16 (R u15 Z778 15) 16),(R (R Z2722 u55 55) u61 61),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z3122 u123 123) u128 128),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1791,Z3620,Z1791,Z1791⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2370 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z983 18),(R u86 Z2783 86),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1399,(R u63 Z3268 63),Z1399,Z1399⟩,⟨Z1893,Z3789,Z1893,Z1893⟩⟩⟩,⟨⟨⟨Z88,Z2109,Z3860,Z88⟩,⟨Z618,Z2525,Z618,Z618⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2907 u128 128),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3491,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z212 1),(R u112 Z2261 112),Z3886,(R u1 Z212 1)⟩,⟨Z706,Z2656,Z706,Z706⟩,⟨(R u86 Z1222 86),Z2992,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z1628 u31 31),Z3579,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨Z333,Z2337,(R (R Z4122 u43 43) u107 107),Z333⟩,⟨(R u16 (R u15 Z783 15) 16),(R Z2747 u125 125),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1355,(R Z3200 u61 61),Z1355,Z1355⟩,⟨(R u34 Z1801 34),Z3684,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨Z486,(R u63 (R u15 Z2398 15) 63),Z486,Z486⟩,⟨(R (R Z1046 u17 17) u22 22),(R u86 Z2794 86),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1403,Z3317,Z1403,Z1403⟩,⟨(R u40 (R u34 Z1916 34) 40),Z3806,(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u34 Z2128 34),Z3866,(R u1 Z103 1)⟩,⟨(R u15 Z630 15),Z2598,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1180 u95 95),(R (R Z2934 u59 59) u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1504,Z3524,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z238 65),(R u112 Z2268 112),Z3957,(R u65 Z238 65)⟩,⟨(R Z719 u80 80),Z2679,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1235,(R (R Z3016 u90 90) u114 114),Z1235,Z1235⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3594,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R Z352 u79 79),(R u112 Z2358 112),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z922,(R Z2752 u125 125),Z922,Z922⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z3226 u125 125) u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),Z3739,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u15 Z524 15),(R u127 Z2422 127),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u127 Z2840 127),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1430,Z3327,Z1430,Z1430⟩,⟨(R u98 Z1948 98),Z3827,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2151 98),Z3876,(R u65 Z128 65)⟩,⟨Z650,(R (R Z2620 u55 55) u59 59),Z650,Z650⟩,⟨Z1191,(R (R Z2961 u123 123) u125 125),Z1191,Z1191⟩,⟨Z1530,Z3540,Z1530,Z1530⟩⟩,⟨⟨(R u15 Z308 15),Z2313,(R (R Z4054 u43 43) u107 107),(R u15 Z308 15)⟩,⟨(R u15 Z735 15),(R (R Z2697 u84 84) u114 114),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1273,(R Z3094 u59 59),Z1273,Z1273⟩,⟨(R u98 Z1736 98),Z3615,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z2365,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z961,(R (R Z2776 u22 22) u50 50),Z961,Z961⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z3260 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1880,Z3773,Z1880,Z1880⟩⟩,⟨⟨Z600,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z600,Z600⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u127 Z2847 127),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1464,Z3335,Z1464,Z1464⟩,⟨(R Z2006 u104 104),Z3835,(R Z2006 u104 104),(R Z2006 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2064,Z3854,(R u65 Z25 65)⟩,⟨(R Z614 u80 80),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1141,(R Z2881 u55 55),Z1141,Z1141⟩,⟨(R (R Z1495 u95 95) u125 125),Z3463,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z2161 98),Z3883,(R u1 Z205 1)⟩,⟨Z671,Z2647,Z671,Z671⟩,⟨(R u86 Z1211 86),Z2977,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1542,Z3575,Z1542,Z1542⟩⟩,⟨⟨(R u15 Z320 15),(R Z2328 u125 125),(R (R Z4119 u43 43) u107 107),(R u15 Z320 15)⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R Z2724 u55 55) u61 61),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u18 Z1299 18),Z3177,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1796 u97 97) u107 107),Z3632,(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩,⟨⟨(R u65 Z449 65),(R u112 Z2371 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1023,Z2787,Z1023,Z1023⟩,⟨Z1400,(R u63 Z3269 63),Z1400,Z1400⟩,⟨Z1894,Z3801,Z1894,Z1894⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2112 u97 97) u107 107),Z3861,(R u1 Z99 1)⟩,⟨(R u15 Z621 15),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2909 u104 104) u128 128),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1500,Z3495,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z231 65),(R u112 Z2262 112),(R (R Z3907 u43 43) u107 107),(R u65 Z231 65)⟩,⟨Z715,Z2664,Z715,Z715⟩,⟨(R u86 Z1223 86),Z2994,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R (R Z1653 u80 80) u95 95),Z3589,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩⟩,⟨⟨Z336,Z2339,(R (R Z4123 u43 43) u107 107),Z336⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z2748 u125 125),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z3201 u61 61),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u34 Z1813 34),Z3686,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u63 (R u15 Z2402 15) 63),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u86 Z1057 86),(R u86 Z2799 86),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1404,Z3318,Z1404,Z1404⟩,⟨(R u34 Z1922 34),Z3816,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z2131 34),Z3873,(R u65 Z125 65)⟩,⟨(R u15 Z632 15),(R (R Z2615 u55 55) u59 59),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1182,(R (R Z2935 u59 59) u61 61),Z1182,Z1182⟩,⟨Z1507,Z3536,Z1507,Z1507⟩⟩,⟨⟨(R u86 Z287 86),(R Z2299 u61 61),Z3959,(R u86 Z287 86)⟩,⟨(R Z723 u80 80),Z2681,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1236,(R (R Z3017 u90 90) u114 114),Z1236,Z1236⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3596,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u112 Z2359 112),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z926,Z2753,Z926,Z926⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3227 u125 125) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1852,Z3756,Z1852,Z1852⟩⟩,⟨⟨(R u15 Z529 15),(R u112 Z2462 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u127 Z2841 127),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1439,Z3328,Z1439,Z1439⟩,⟨(R u98 Z1950 98),Z3829,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2152 98),Z3879,(R u65 Z129 65)⟩,⟨Z652,(R Z2641 u123 123),Z652,Z652⟩,⟨Z1192,(R (R Z2964 u123 123) u125 125),Z1192,Z1192⟩,⟨(R u86 Z1534 86),Z3542,(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨(R u15 Z314 15),Z2320,(R (R Z4068 u43 43) u107 107),(R u15 Z314 15)⟩,⟨(R u15 Z739 15),(R (R Z2699 u84 84) u114 114),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1274,(R Z3096 u59 59),Z1274,Z1274⟩,⟨(R u98 Z1739 98),Z3616,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z417 1),(R u112 Z2367 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2779 u22 22) u50 50),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1394,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1394,Z1394⟩,⟨Z1881,Z3774,Z1881,Z1881⟩⟩,⟨⟨Z606,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z606,Z606⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u127 Z2849 127),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3337,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R Z2007 u104 104),Z3837,(R Z2007 u104 104),(R Z2007 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2088 u33 33) u43 43),Z3858,(R u65 Z28 65)⟩,⟨(R Z616 u80 80),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2898,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3465,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z2163 98),Z3884,(R u1 Z207 1)⟩,⟨Z702,Z2652,Z702,Z702⟩,⟨(R u86 Z1212 86),Z2978,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u86 Z1546 86),Z3577,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨Z329,Z2329,(R (R Z4120 u43 43) u107 107),Z329⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z2726 u55 55) u61 61),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1343,(R Z3198 u61 61),Z1343,Z1343⟩,⟨Z1799,Z3639,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z450 65),Z2382,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1037,(R u86 Z2788 86),Z1037,Z1037⟩,⟨Z1401,(R u63 Z3271 63),Z1401,Z1401⟩,⟨(R u34 Z1910 34),Z3803,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z2114 u97 97) u107 107),Z3862,(R u1 Z101 1)⟩,⟨(R u15 Z622 15),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1177 u95 95),(R (R Z2910 u104 104) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1501,Z3496,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z232 65),(R u112 Z2266 112),(R (R Z3929 u43 43) u107 107),(R u65 Z232 65)⟩,⟨Z716,Z2665,Z716,Z716⟩,⟨(R u86 Z1224 86),Z2997,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3591,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z342,(R u112 Z2356 112),Z342,Z342⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R Z2750 u125 125),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3224 u125 125) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3697,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z512,(R u127 (R u112 Z2411 112) 127),Z512,Z512⟩,⟨(R u86 Z1058 86),(R u127 Z2834 127),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1412,Z3321,Z1412,Z1412⟩,⟨(R u98 Z1936 98),Z3817,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2145 98),Z3874,(R u65 Z126 65)⟩,⟨(R u15 Z634 15),(R (R Z2616 u55 55) u59 59),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1187,(R (R Z2959 u123 123) u125 125),Z1187,Z1187⟩,⟨Z1510,Z3538,Z1510,Z1510⟩⟩,⟨⟨Z288,(R Z2300 u61 61),(R (R Z4023 u43 43) u107 107),Z288⟩,⟨(R u16 (R u15 Z725 15) 16),Z2690,(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,⟨Z1247,(R Z3092 u59 59),Z1247,Z1247⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3613,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z2361,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z934,Z2755,Z934,Z934⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3235 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1866,Z3763,Z1866,Z1866⟩⟩,⟨⟨Z546,(R (R u112 (R Z2482 u104 104) 112) u128 128),Z546,Z546⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u127 Z2843 127),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1452,Z3331,Z1452,Z1452⟩,⟨(R Z1984 u55 55),Z3830,(R Z1984 u55 55),(R Z1984 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2154 98),Z3880,(R u65 Z130 65)⟩,⟨Z664,(R Z2642 u123 123),Z664,Z664⟩,⟨Z1200,Z2965,Z1200,Z1200⟩,⟨(R u86 Z1535 86),Z3543,(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨Z316,(R Z2323 u125 125),(R (R Z4103 u43 43) u107 107),Z316⟩,⟨(R u15 Z742 15),Z2700,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨Z1277,(R (R Z3118 u123 123) u128 128),Z1277,Z1277⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3617,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z443 65),(R u112 Z2368 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z2781,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1395,(R u63 Z3265 63),Z1395,Z1395⟩,⟨Z1886,Z3784,Z1886,Z1886⟩⟩,⟨⟨Z607,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z607,Z607⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u127 Z2850 127),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3339,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R Z2008 u104 104),Z3839,(R Z2008 u104 104),(R Z2008 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1112348 ok1112348)
