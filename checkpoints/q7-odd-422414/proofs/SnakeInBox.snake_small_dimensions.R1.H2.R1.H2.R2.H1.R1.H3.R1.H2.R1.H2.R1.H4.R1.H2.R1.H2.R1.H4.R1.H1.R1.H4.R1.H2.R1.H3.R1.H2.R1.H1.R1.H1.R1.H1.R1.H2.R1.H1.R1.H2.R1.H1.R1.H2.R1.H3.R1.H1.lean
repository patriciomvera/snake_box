import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981379) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751766673) (lf 48934106488855) (lf 3162407)) (node (lf 82209907429036952849072140) (lf 35737953542169) (lf 123709890978005) (lf 3359067)) (node (lf 35736342700049) (lf 614467) (lf 108807751456828358694338600) (lf 9663873040)) (node (lf 15637749897) (lf 5436432455) (lf 136905641320629) (lf 15033172003))) (node (node (node (lf 10134560903) (lf 15033213024) (lf 10134560903) (lf 10134560903)) (lf 133602945179827) (lf 66526426882133) (lf 3391797)) (node (lf 1466515) (lf 864792845495992488) (lf 12986944728738600452128) (lf 3359079)) (node (lf 10773348927599370633250) (lf 5839052807) (lf 1941613) (lf 133050571571216)) (node (lf 102816082649227) (lf 6510223377) (lf 136905574121656) (lf 117659421818926))) (node (node (node (lf 110512261177481) (lf 136354877866086) (lf 110512261177481) (lf 110512261177481)) (lf 12416622771) (lf 136903762043093) (lf 3522875)) (node (lf 118209782145171) (lf 35738222026797) (lf 1876069) (lf 3506545)) (node (lf 56628540203047) (lf 15638077641) (lf 202317387923504) (lf 15704342552)) (node (lf 1433647) (lf 63228026216531) (lf 3260675) (lf 15369420854))) (node (node (lf 1171471) (lf 101717107957911) (lf 14698569931) (lf 3244363)) (node (lf 1794187) (lf 103916332548268) (lf 1612345298024710182) (lf 3539321)) (node (lf 3288670247) (lf 1679437) (lf 134156727894194) (lf 15704342556)) (node (lf 3288719405) (lf 1089988771796639890) (lf 3490065) (lf 117660629778496)))) (node (node (node (node (lf 1204363) (lf 15369683030) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 12617996333166656798742) (lf 3522857)) (node (lf 936828446616682632) (lf 66524816023593) (lf 121510666338508) (lf 3318163)) (node (lf 10625756967207516176400) (lf 1679561) (lf 1925227) (lf 95667175669776)) (node (lf 58827026571307) (lf 6376005647) (lf 2039929) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 133055940280416) (lf 11208351879) (lf 11208351879)) (lf 133602945163411) (lf 53332287348761) (lf 3424567)) (node (lf 29139004497941) (lf 33539064487979) (lf 15101296856) (lf 3309929)) (node (lf 1417385) (lf 127008023044231) (lf 892973) (lf 1335320)) (node (lf 8633913990596238000266) (lf 6510223433) (lf 7852630109) (lf 15369355310))) (node (node (lf 5033517067) (lf 16443187381) (lf 136904298930377) (lf 3408193)) (node (lf 118209782145159) (lf 4094124085) (lf 958565) (lf 3424627)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 64329148555315) (lf 1335324)) (node (lf 1360113478899417126) (lf 102157552558725185994768402) (lf 3350935) (lf 136351656640566))) (node (node (lf 3154255887) (lf 101167352037526) (lf 6510321755) (lf 3440975)) (node (lf 51131384602653) (lf 35737953509409) (lf 15638257831) (lf 3391869)) (node (lf 7046832169) (lf 6241787981) (lf 133605831098546) (lf 11678277678)) (node (lf 35737416622097) (lf 6241820755) (lf 3490073) (lf 15369502784)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 63225878454323) (lf 119311441649815) (lf 3408175)) (node (lf 1204243) (lf 94300641405253634983526424) (lf 6376087639) (lf 3490145)) (node (lf 417827) (lf 1876173) (lf 1630362445917470762) (lf 9664225296)) (node (lf 58827026554891) (lf 1504246260973486094) (lf 66527500640313) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 8929061900174174208146) (lf 66526963769429) (lf 3211577)) (node (lf 1237015) (lf 172627285393450) (lf 63229100089443) (lf 3457387)) (node (lf 1876141) (lf 5973352521) (lf 1892527) (lf 12885426200)) (node (lf 7315365933) (lf 123709085524113) (lf 208914994790460) (lf 136351119769646))) (node (node (lf 1400971) (lf 31339772796951) (lf 1794139) (lf 3522881)) (node (lf 48930482233367) (lf 4362575925) (lf 2007269) (lf 3342709)) (node (lf 127005875314855) (lf 6107521035) (lf 1666395641519816754) (lf 12885426204)) (node (lf 97318524510375) (lf 133605092925651) (lf 3514795) (lf 119859250413626))) (node (node (lf 9731956871) (lf 31339772813337) (lf 51133398229021) (lf 3277139)) (node (lf 1237135) (lf 1441187618644951072) (lf 15503777959) (lf 3539325)) (node (lf 12416524455) (lf 14832738507) (lf 66528306159669) (lf 12483584058)) (node (lf 3288702993) (lf 7852499029) (lf 3522845) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 92487031301390908245950482) (lf 118761685827734) (lf 3522863)) (node (lf 5570453523) (lf 136902151184567) (lf 53332555800657) (lf 3228003)) (node (lf 1466531) (lf 5839069255) (lf 15906726091) (lf 9664503824)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 1693419987324829752) (lf 100067235512366))) (node (node (node (lf 22541666230281) (lf 16643981413) (lf 22541666230281) (lf 22541666230281)) (lf 7852171315) (lf 53332287234073) (lf 3391803)) (node (lf 47832446984211) (lf 12550824107) (lf 133606435250403) (lf 3408241)) (node (lf 30239724216359) (lf 14564270279) (lf 7315529777) (lf 15033171992)) (node (lf 11879686285) (lf 1728595) (lf 3162371) (lf 117659958689846))) (node (node (lf 9887797121270329483274) (lf 1396146674501828630) (lf 1558297154291458122) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 4094009373) (lf 57731273252903) (lf 3424633)) (node (lf 8486322024707362447522) (lf 120410282221707) (lf 134706483716275) (lf 15033171996)) (node (lf 11745419407) (lf 120410953375891) (lf 3227913) (lf 126456320278586))) (node (node (lf 11745222791) (lf 66524816023607) (lf 53332555702301) (lf 3424599)) (node (lf 53328528777241) (lf 12953551032) (lf 7047274569) (lf 3441023)) (node (lf 11879653513) (lf 14027432077) (lf 8121131061) (lf 14362001443)) (node (lf 97318524526737) (lf 14832836821) (lf 3227941) (lf 1876035))))) (node (node (node (node (node (lf 1138823) (lf 119861129461846) (lf 1138823) (lf 1138823)) (lf 106114751733905) (lf 47834326425623) (lf 3227943)) (node (lf 82209907429036952849072136) (lf 66524816023605) (lf 123709890977997) (lf 3391835)) (node (lf 53328528744465) (lf 680003) (lf 136904835915945) (lf 9663905808)) (node (lf 1400875) (lf 5436432399) (lf 136905641074869) (lf 15033720928))) (node (node (node (lf 11208302727) (lf 15369764960) (lf 11208302727) (lf 11208302727)) (lf 133603213615283) (lf 48934106603545) (lf 3424565)) (node (lf 1728659) (lf 1116994424628740264) (lf 12986944728738332016672) (lf 3424615)) (node (lf 1384611) (lf 6912794631) (lf 893035) (lf 136349106503696)) (node (lf 129205167022219) (lf 663569) (lf 136905573990584) (lf 119858445107246))) (node (node (node (lf 109962438189190) (lf 133056611369066) (lf 109962438189190) (lf 109962438189190)) (lf 12685058227) (lf 123709622509769) (lf 3326269)) (node (lf 12282159239) (lf 35738222026781) (lf 827491) (lf 3539313)) (node (lf 56628003266567) (lf 14027399305) (lf 202317119488048) (lf 16241279000)) (node (lf 26941189349415) (lf 50033618214931) (lf 3285391) (lf 126456051843126))) (node (node (lf 1140973579) (lf 100617327796375) (lf 120960977617098) (lf 3342667)) (node (lf 1794235) (lf 105565801316524) (lf 15638257891) (lf 3187075)) (node (lf 3825541159) (lf 5436448843) (lf 134156727763122) (lf 16241279004)) (node (lf 35737416622121) (lf 1089990970819895442) (lf 3178773) (lf 119859653066816)))) (node (node (node (node (lf 1335435) (lf 126458199326806) (lf 1335435) (lf 1335435)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3162411)) (node (lf 936845489248256140) (lf 66524816023577) (lf 6510338139) (lf 3375457)) (node (lf 1335331) (lf 1745097) (lf 59930565173323) (lf 100065222246416)) (node (lf 58827831877675) (lf 5033746447) (lf 66528306077785) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 133603213598867) (lf 66526426882121) (lf 3473719)) (node (lf 46731190542357) (lf 1414163272303001642) (lf 15101296848) (lf 3342697)) (node (lf 1482921) (lf 117661167575174) (lf 130307430383788) (lf 11677319192)) (node (lf 1417261) (lf 5436416017) (lf 7852630077) (lf 126455514972206))) (node (node (lf 9597722763) (lf 16443220149) (lf 1008925627905638600) (lf 3440961)) (node (lf 963870385950048390) (lf 33539064438813) (lf 1876195) (lf 3178869)) (node (lf 100617059377319) (lf 1663051) (lf 64329148424243) (lf 11677319196)) (node (lf 1360113478899417102) (lf 102158438002440724053245970) (lf 3416479) (lf 105565599039546))) (node (node (lf 3154239499) (lf 100617260679318) (lf 53332555816989) (lf 3457359)) (node (lf 33537050976269) (lf 1441187618913452080) (lf 15504007367) (lf 3416479)) (node (lf 7046897705) (lf 7315628109) (lf 2007157) (lf 12214255651)) (node (lf 4362477615) (lf 7852433491) (lf 3522841) (lf 126456722931776)))) (node (node (node (node (lf 2617319431) (lf 123159932829786) (lf 2617319431) (lf 2617319431)) (lf 32439284424723) (lf 118761685926086) (lf 3440943)) (node (lf 3422724115) (lf 106115288719541) (lf 778331) (lf 3514795)) (node (lf 811043) (lf 1876181) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 58827831861259) (lf 1504253957957566478) (lf 1693419988130267224) (lf 16241680498))) (node (node (node (lf 7305658333200028598407) (lf 15705350250) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1482805) (lf 53332287332377) (lf 3309881)) (node (lf 30238247673875) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3506539)) (node (lf 1876149) (lf 7047094345) (lf 15705358510) (lf 548888)) (node (lf 11879686315) (lf 123159329734856) (lf 208914994659388) (lf 102266795671606))) (node (node (lf 1663115) (lf 31339772698647) (lf 51133398278219) (lf 3547567)) (node (lf 48929945346057) (lf 4362575917) (lf 1892455) (lf 3252619)) (node (lf 100617059360903) (lf 7181262859) (lf 1666395641519685682) (lf 548892)) (node (lf 11879702695) (lf 118211795902611) (lf 3547567) (lf 123157785346106))) (node (node (lf 96216999387271) (lf 66524279136309) (lf 6241869853) (lf 3342675)) (node (lf 1228942) (lf 106115557171377) (lf 1044962122311188646) (lf 3359103)) (node (lf 11342766217) (lf 15906480331) (lf 7852679253) (lf 12885426211)) (node (lf 4362477609) (lf 14564368595) (lf 3211553) (lf 14362001475)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3277107)) (node (lf 1237139) (lf 136901614297257) (lf 53332555800609) (lf 3260771)) (node (lf 1859747) (lf 6912811079) (lf 15772442827) (lf 15369109520)) (node (lf 102816082665643) (lf 663629) (lf 136905641107641) (lf 102266258800686))) (node (node (node (lf 40133852274697) (lf 16644874360) (lf 40133852274697) (lf 40133852274697)) (lf 4094107701) (lf 66526963769369) (lf 3440955)) (node (lf 47832446984199) (lf 103366643826858) (lf 1053968771944571042) (lf 3441009)) (node (lf 56628003282983) (lf 15638012103) (lf 7047094321) (lf 827416)) (node (lf 15906250925) (lf 50033618231379) (lf 3187075) (lf 119858981978166))) (node (node (lf 95117487743115) (lf 1396146674501730326) (lf 1558297154224275530) (lf 3293509)) (node (lf 1532051) (lf 95507501207548606221221916) (lf 1612345848116297798) (lf 3449251)) (node (lf 8486285992611741450374) (lf 129207314768011) (lf 134706483585203) (lf 827420)) (node (lf 792729753094504590) (lf 133605092909203) (lf 3178765) (lf 128655343566906))) (node (node (lf 783705509597364358) (lf 31339772715033) (lf 6510321693) (lf 3473751)) (node (lf 35736342732817) (lf 12953551024) (lf 7047274537) (lf 3473791)) (node (lf 15637815465) (lf 15906611405) (lf 7852433461) (lf 14362632278)) (node (lf 106114751783081) (lf 16443449557) (lf 3260709) (lf 15435874371))))) (node (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 864788446912544936) (lf 12617996333166656897094) (lf 3309863)) (node (lf 114910844559503) (lf 66524279119897) (lf 123160135155924) (lf 3440987)) (node (lf 53330676293657) (lf 811075) (lf 1049465172316979368) (lf 9663963152)) (node (lf 32438747504683) (lf 6376005703) (lf 1103514964915290292) (lf 1876003))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 102816619585683) (lf 53332287348809) (lf 3359031)) (node (lf 14161436819) (lf 1116998273120764072) (lf 123709890961617) (lf 3457383)) (node (lf 1417379) (lf 127008023060679) (lf 7315742765) (lf 229400)) (node (lf 6862972516324592599178) (lf 6510223437) (lf 1121530463204868280) (lf 123156980039726))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 136904298930391) (lf 3350935)) (node (lf 14429642887) (lf 4362575931) (lf 860261) (lf 3359091)) (node (lf 56628540137479) (lf 15638143177) (lf 1990771) (lf 16643981336)) (node (lf 26941189316623) (lf 63227757748243) (lf 3293443) (lf 128655075131446))) (node (node (lf 25839664226311) (lf 101167352135846) (lf 1810525) (lf 3359055)) (node (lf 14698373259) (lf 1581121) (lf 128108608643271) (lf 3219847)) (node (lf 2751782921) (lf 6241755211) (lf 1099011914909499570) (lf 16643981340)) (node (lf 26941189333009) (lf 1744981) (lf 3375385) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 128657222615126) (lf 1335443) (lf 1335443)) (lf 63225610018867) (lf 119311441748167) (lf 3309867)) (node (lf 936845489248256136) (lf 66524279021593) (lf 6510338135) (lf 3408225)) (node (lf 319523) (lf 1876169) (lf 59930564976683) (lf 102264245534736)) (node (lf 32438747488267) (lf 6375923727) (lf 66528306077753) (lf 15704342563))) (node (node (node (lf 11208417415) (lf 15435874405) (lf 11208417415) (lf 11208417415)) (lf 6863008549520194945170) (lf 48934106505241) (lf 3506487)) (node (lf 46732801155093) (lf 172627352576050) (lf 15101264080) (lf 3359083)) (node (lf 1876137) (lf 126457260597382) (lf 1925351) (lf 12214255640)) (node (lf 4094009387) (lf 6510223377) (lf 7315628093) (lf 128654538260526))) (node (node (lf 1155211) (lf 1499191) (lf 1117012018962530504) (lf 3473729)) (node (lf 31337759301653) (lf 4094124077) (lf 1908965) (lf 3277173)) (node (lf 96218610196615) (lf 6107537483) (lf 63228563054643) (lf 12214255644)) (node (lf 1360113478899384334) (lf 102158438020455122562727954) (lf 3449251) (lf 12482797626))) (node (node (lf 3154239495) (lf 1515577) (lf 6241869909) (lf 3490127)) (node (lf 10478164998020239958036) (lf 1441187618913452064) (lf 15504007335) (lf 3441021)) (node (lf 89464347826477860678582280) (lf 7315496973) (lf 8121131123) (lf 12215148598)) (node (lf 3288719377) (lf 6241853525) (lf 3375389) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 14630559834) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 972895731106496662) (lf 3457327)) (node (lf 3422740499) (lf 136901614297269) (lf 778327) (lf 3539297)) (node (lf 1368227) (lf 125358554317000) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 90067113590792198824411146) (lf 1504253957957533710) (lf 1693419988130267192) (lf 16643981347))) (node (node (node (lf 13745036271623) (lf 16241279077) (lf 13745036271623) (lf 13745036271623)) (lf 3825639475) (lf 66526426865689) (lf 3326265)) (node (lf 47830433718279) (lf 12685107379) (lf 106994141352965631956762658) (lf 3285391)) (node (lf 1026919682631073954) (lf 7047159881) (lf 7315726417) (lf 14362001432)) (node (lf 12684992683) (lf 114912656949392) (lf 208914457788476) (lf 105565330604086))) (node (node (lf 15944059559947) (lf 30239992635415) (lf 12765570287955625001034) (lf 3178821)) (node (lf 48932092846089) (lf 4362575901) (lf 57731273482311) (lf 3375481)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 14362001436)) (node (lf 11879702671) (lf 133605361361107) (lf 3383707) (lf 12483076154))) (node (node (lf 11745239183) (lf 35737953558569) (lf 6510321749) (lf 3359063)) (node (lf 18143888220177) (lf 106115490054320) (lf 1908841) (lf 3383707)) (node (lf 15637749927) (lf 14832771277) (lf 7852679221) (lf 12886237248)) (node (lf 4362477585) (lf 14832804051) (lf 3178789) (lf 14630469699)))) (node (node (node (node (lf 79187223900077411688054791) (lf 133055537627226) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 102816619602099) (lf 1777753) (lf 3309875)) (node (lf 12013723795) (lf 136902151184565) (lf 12986944728738600517712) (lf 3309923)) (node (lf 368681) (lf 4899528711) (lf 15772442795) (lf 126453501706256)) (node (lf 102815948431499) (lf 663625) (lf 136904835801273) (lf 105564793733166))) (node (node (node (lf 9740205152083657170950) (lf 128658296356966) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7852204085) (lf 66526426767385) (lf 3473723)) (node (lf 12282159251) (lf 1548349) (lf 1089997568963535010) (lf 3457393)) (node (lf 56628540153895) (lf 13490512009) (lf 202317388120144) (lf 1875992)) (node (lf 12684992653) (lf 63227757764691) (lf 3195139) (lf 123157516910646))) (node (node (lf 112709673787531) (lf 1396146124410372118) (lf 14832853203) (lf 3342661)) (node (lf 1794195) (lf 106115557187765) (lf 1612345848116297766) (lf 3473785)) (node (lf 8486322021408760414342) (lf 119860459298954) (lf 133605898215603) (lf 1875996)) (node (lf 1450033) (lf 133605361344659) (lf 3375377) (lf 133053390143546))) (node (node (lf 1187857) (lf 66524279136297) (lf 6241820701) (lf 3490135)) (node (lf 53328528777233) (lf 12953518256) (lf 8121032777) (lf 3506559)) (node (lf 12416524425) (lf 14832738445) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 97318524493969) (lf 16443482325) (lf 3309861) (lf 15704342595))))) (node (node (node (node (node (lf 1335431) (lf 14362124374) (lf 1335431) (lf 1335431)) (lf 797232803100295312) (lf 12617996333166656897046) (lf 3326247)) (node (lf 792713258540826760) (lf 35737953443865) (lf 123160135155916) (lf 3490139)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 1117020815994978472) (lf 10939924496)) (node (lf 25841543503883) (lf 5436399631) (lf 1117027413064843444) (lf 1876131))) (node (node (node (lf 10134610055) (lf 128657893703776) (lf 10134610055) (lf 10134610055)) (lf 133603213631667) (lf 66526963769431) (lf 3408183)) (node (lf 15944596496403) (lf 1531963) (lf 123709823844560) (lf 3506535)) (node (lf 1482915) (lf 118210990497927) (lf 893005) (lf 286744)) (node (lf 8633859947400709554314) (lf 5436448785) (lf 136904768684216) (lf 11677769774))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 12685090997) (lf 136904298930389) (lf 3375425)) (node (lf 14429905047) (lf 33539064504349) (lf 893029) (lf 3391859)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 64329148555347) (lf 286748)) (node (lf 25841409253391) (lf 63228026183699) (lf 3326211) (lf 133053121708086))) (node (node (lf 1140973575) (lf 101167352135830) (lf 53332555817037) (lf 3408207)) (node (lf 119859250872458) (lf 35738221944865) (lf 15638257863) (lf 3375485)) (node (lf 3825606697) (lf 7315497035) (lf 1099011914909499570) (lf 11677319203)) (node (lf 3288719401) (lf 5973385299) (lf 3424537) (lf 12885729344)))) (node (node (node (node (lf 89070240874630) (lf 133055269191766) (lf 89070240874630) (lf 89070240874630)) (lf 32439150206995) (lf 119311441748119) (lf 3359023)) (node (lf 936845489248239752) (lf 94298575369917379513745432) (lf 794719) (lf 3440993)) (node (lf 352291) (lf 1745101) (lf 1630362445917470794) (lf 105562780467216)) (node (lf 58827831894059) (lf 1504253957957566534) (lf 66528305946681) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 15436914790) (lf 13355901063) (lf 13355901063)) (lf 8929043885775664726162) (lf 66526426882073) (lf 3522871)) (node (lf 10182981059645553156114) (lf 172627352576042) (lf 1859683) (lf 3391851)) (node (lf 1482925) (lf 1646665) (lf 1925295) (lf 12482723864)) (node (lf 4094042157) (lf 123709085556881) (lf 208914994790492) (lf 133052584837166))) (node (node (lf 1171595) (lf 31339772796967) (lf 1117015867454554312) (lf 3506497)) (node (lf 31338296188951) (lf 4094124061) (lf 1941733) (lf 3309941)) (node (lf 100616656707719) (lf 7181393995) (lf 1666395641519816786) (lf 12482723868)) (node (lf 1360112928808026126) (lf 120410953392339) (lf 3482023) (lf 117660227125306))) (node (node (lf 9731956875) (lf 35737953558581) (lf 6241869901) (lf 3162451)) (node (lf 10478164998020239958028) (lf 1441187618913386528) (lf 127008828350631) (lf 3506557)) (node (lf 11879653543) (lf 14027432139) (lf 66528306159701) (lf 12482723875)) (node (lf 4362477613) (lf 7852466261) (lf 3490077) (lf 133053792796736)))) (node (node (node (node (lf 2617368583) (lf 15369715802) (lf 2617368583) (lf 2617368583)) (lf 63225610002451) (lf 118761685926038) (lf 3506479)) (node (lf 5570224147) (lf 106115288719529) (lf 1843297) (lf 3162467)) (node (lf 1400995) (lf 1630279) (lf 15906726115) (lf 123154966773776)) (node (lf 90068884478223274941366282) (lf 1504253957554880526) (lf 1693419988130136120) (lf 16644333688))) (node (node (node (lf 40133852209159) (lf 16242221170) (lf 40133852209159) (lf 40133852209159)) (lf 4094074931) (lf 66526963769417) (lf 3359035)) (node (lf 47832447000599) (lf 12685107371) (lf 106994141370980030466244642) (lf 3375473)) (node (lf 1368103) (lf 14027399367) (lf 7315726385) (lf 14630469656)) (node (lf 12685025453) (lf 123159329702032) (lf 3129438) (lf 12214362166))) (node (node (lf 24740957921293) (lf 1396146674501828646) (lf 1558297154291458130) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 4094074909) (lf 57731273482279) (lf 3408249)) (node (lf 127005875298439) (lf 129207314784459) (lf 134706483716307) (lf 14630469660)) (node (lf 11745452199) (lf 133605361377491) (lf 3424519) (lf 15369453626))) (node (node (lf 11745222795) (lf 35737953558553) (lf 6510321741) (lf 3408215)) (node (lf 35736342732825) (lf 106115490054320) (lf 8121032807) (lf 3408255)) (node (lf 12416589993) (lf 15906513101) (lf 8121131093) (lf 1335363)) (node (lf 106114751783085) (lf 16443416787) (lf 3195173) (lf 15033172035)))) (node (node (node (node (lf 9597689991) (lf 136354072559706) (lf 9597689991) (lf 9597689991)) (lf 100617462112403) (lf 53332287348821) (lf 3326259)) (node (lf 14161207443) (lf 136902151184553) (lf 12986944728738600517664) (lf 3342691)) (node (lf 434221) (lf 6912925767) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 129205167038635) (lf 794705) (lf 136905574121688) (lf 11677491246))) (node (node (node (lf 92918464454791) (lf 133056342933606) (lf 92918464454791) (lf 92918464454791)) (lf 93091568025198314593337364) (lf 123709622509781) (lf 3506491)) (node (lf 14429642899) (lf 35738222026805) (lf 1089999767986790562) (lf 3482023)) (node (lf 30239724199943) (lf 14564335817) (lf 202317388120112) (lf 15435874328)) (node (lf 15906349229) (lf 63228026200147) (lf 3227907) (lf 12214640694))) (node (node (lf 112161729912970) (lf 101717107957927) (lf 14832853195) (lf 3162443)) (node (lf 1532043) (lf 106115557187757) (lf 1612345848116068390) (lf 3506553)) (node (lf 1384489) (lf 128656552321162) (lf 134156727894226) (lf 15435874332)) (node (lf 35737416622125) (lf 981902380739747986) (lf 3457297) (lf 136351925076026))) (node (node (lf 26940249612303) (lf 66524279136281) (lf 6241755165) (lf 3539287)) (node (lf 53330676293661) (lf 581699) (lf 8121032745) (lf 3539327)) (node (lf 15637881001) (lf 15906480269) (lf 136905641320661) (lf 14631067738)) (node (lf 106114751783057) (lf 1761367) (lf 3326245) (lf 16241279043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e92424c3d70825 0x1e72425c71703da 0x1c3a426c1ed03ea 0x2136426870903d6) (w 0x213e1cf848f071d 0x214617f830509b5 0x214e086811309b9 0x150a42ac33f0629)) (q (w 0x1bd43504857909a 0x184e36d861290b3 0x216e41284f71055 0x13dc42ec43b0e7d) (w 0x218637a864690bf 0x2092328c5d30ca1 0x1b6242ec84110ba 0x219632588638db6))) (q (q (w 0x219e36c86db0d75 0x183a434c1f505e1 0x1b6c347486b8dea 0x164a347c4a30db2) (w 0x1bcc2db46d989ee 0x1bd436a486d8baa 0x21c637a86f290df 0x128c439c5b70d16)) (q (w 0x21de42c86d490eb 0x1c7243cc6f50c6d 0x173c352487b875a 0x99a43fc4e110fb) (w 0x21c436a488182e2 0x1b64441c5b710e3 0x221e430860e910b 0x1cd2444c86f0c49)))) (q (q (q (w 0x9b4133488b8876 0x21561b78854911b 0x1bcc447c6f50d6d 0x224e2db85431123) (w 0x7222f0c6930bc1 0xa2c39f48958282 0x226643586b6912f 0xaea44dc42f0e71)) (q (w 0x7ac178489d844e 0x228637e85b6913f 0x128a451c0b104cd 0x215a452c3ad0206) (w 0x63c0e5485789ee 0x22a62c88542914f 0x8ae08c822b001d 0xbaa455c27904ad))) (q (q (w 0x9242c348ad858a 0x15e416485b0915f 0x79c27f853e9163 0x22d601180429167) (w 0x22de19b833f0831 0x13dc2cc88670a7d 0x13c420c48b98a46 0x22f6120822c9177)) (q (w 0x3a45fc8790c8d 0x175437348c18ef6 0x231634986909187 0x232625088c78c9e) (w 0x1bec465c6bf0cd5 0x19b2466c5b7072a 0x185e30b866d8d26 0x96c467c5cd0c51))))) (q (q (q (q (w 0x1ba4375864891a3 0x235637a868091a7 0x18e22e8c5d10c7d 0x1744343463f8dd6) (w 0x1dfe3bf800e8ba3 0x3a46bc8d50dcd 0x1e0c00748d98eea 0x1dc63b8800e8f07)) (q (w 0xbf446dc1b705c1 0x172432e48dd85f2 0x23862ff830711bf 0xbea471c6f90b6d) (w 0x125440148e58376 0x173c30a48e78926 0x23ae32681cd11d3 0x23b624784951009))) (q (q (w 0x732477c86b0dcd 0x96a478c5d50c1e 0x1e1c00748f384da 0x3a47bc31511eb) (w 0x200c47cc0dd01c2 0x23ee24984950ef6 0x165a312c6f50c49 0x189432348fd90ca)) (q (w 0x82415648ff84b6 0x240e36d86789203 0x1b54482c6f50ce9 0x150c2e986c2920f) (w 0x242e2e9867e9213 0x1bea3b6c76d001d 0x16dc30a890d8d7e 0x1862487c1cd0c2b)))) (q (q (q (w 0x244e0e689118ba6 0x1f843dc82791021 0x245e37586e8922b 0x48431886e50bed) (w 0xb740fd81348bef 0x1f3c404877b0f42 0x7dc09a4631836e 0x86c2e1861a9233)) (q (w 0x1dec09a45c38bf6 0x195418345fb9012 0x4842e485fe9237 0x17fe0fd89188b93) (w 0x246626584d10ac1 0x9aa463c8c705dd 0x1dfa48ec1150232 0x247e07180df01b6))) (q (q (w 0x248606f80db001d 0x99c02780a1001d 0x189a491c0c701e6 0x249e15689258c7e) (w 0x230c332492984ba 0x24ae37a86649187 0x24be1ca892d8d16 0x137a498c6eb0d05)) (q (w 0x1022499c5cd0d46 0x18a2485c62f1216 0x9b42d146138c26 0x24d61e088188c53) (w 0x21843794937907e 0xb54430c5b705de 0x1f64161875e9273 0x1d8c16187dc9277)))))) (q (q (q (q (q (w 0x1f8c1e087ee927b 0x250616a874a927f 0x137a4a1c2d50ec1 0x17dc148494589ee) (w 0x1da400745f79072 0x252648e800e928f 0x157a4a5c4b1104d 0x105a4a6c4cb09a2)) (q (w 0x4540ad43d387a6 0x254634986fc929f 0x254e16e821d0575 0x255626684d10b41) (w 0x1ec24abc5cf0d79 0x204a4acc7a1084e 0x14aa4adc75908e6 0x1ab24aec4cf06ee))) (q (q (w 0x219c2cc46ad8dea 0x63c15748678a7a 0xa8a4b0c2cf12bf 0xbc24b1c129025e) (w 0x1b6c364496583d2 0x259e37a86c48d93 0x5c40ac49698c8e 0x25ae46982ec82b3)) (q (w 0x50440c496d8b66 0x91c170496f8f76 0x25ce36a859892e3 0x25d606280bf001d) (w 0x219e29184f710cd 0x204a4bbc1050e69 0x1b8c2dc49798926 0x48400085f512f7)))) (q (q (q (w 0x25fe0c4819112fb 0x1c522b7c56f0b2d 0x2606071891f00e2 0x1cd2363c6eb0d8d) (w 0x16e4000498384ee 0x245c35c45b98b76 0x26162b685528b77 0x3743c14987842a)) (q (w 0x96c44485989313 0x262e14587349113 0x263613b82790e89 0xbb445fc8bf055d) (w 0xb8417b498f858a 0x1f7c0c787b09323 0x265624788289327 0x25e24cbc48f0f79))) (q (q (w 0x8541584979891e 0x174e2e986409333 0x1cda4cdc56d0b65 0x504270499d84fe) (w 0x46c26584bc933f 0x268643c86e6897b 0x173c31549a3855a 0x25ce27b89728c57)) (q (w 0x26961d681ed0a85 0x15424d3c4f70b31 0x223c33249a98ad6 0x1af42e7864c911f) (w 0x1af610a85548b9f 0x18f4358c6bf0d61 0x18ae31586a49357 0xaba4d6c2150559))))) (q (q (q (q (w 0x26be0c785131356 0x1e0a357c6eb0d5d 0x26ac28849b1891e 0x262c17649ab855e) (w 0x26ce2e982aa9317 0x95a44cc8990395 0x123c41249b58282 0x19be371866e936f)) (q (w 0x23a32fc6e30cbd 0x7742a049b9868e 0x26f629185b49377 0x118c05180e111b1) (w 0x270624a87e0937f 0x150c3f884f50b3d 0x9fc3f849c390ae 0x271e19c832c938b))) (q (q (w 0x1f8a4e4c41b082e 0x12aa4e5c49311f2 0xa407949cd90aa 0x148c2a049cf805a) (w 0x273c3ba89ca93a3 0x273e36d86a29397 0xc52440c881129d 0x120c23149d38906)) (q (w 0x275e167875093ab 0x276601680310835 0x22dc20b83f90629 0x124c3f149db86ea) (w 0x277e3ba88f893bb 0x175436a856d0b2d 0x278e24787e493c3 0x15ac2b6859f0fe1)))) (q (q (q (w 0x21be437866493cb 0xd7a4f3c3fb0951 0x110c18a49e980a6 0x1f8420b89eb887e) (w 0x123c24a84610fca 0x118602987e906ba 0x9b413f82690f69 0x123c25587e493db)) (q (w 0x1186230836f06e2 0x10524f7c4490629 0x4a415249f193d6 0x1fa44f584a893e7) (w 0x147c29684bc93eb 0x60c0c787ed13ef 0x72c4f0860e93f3 0x1f2c3ce884d13f2))) (q (q (w 0x26fc071807913da 0x1843f784611396 0x3cc2558377075e 0x1fc4398841d07ae) (w 0x118c4fa8419088a 0x26fe4f189c108c2 0x27724f0c9eb0831 0xfd418a49bf937e)) (q (w 0x1f8c24189e093eb 0x1fa424784930fca 0x16124dfc9c1137e 0x27862cf85a70492) (w 0x26fc19c84171381 0x1204241831508ba 0x27e625587e30fd2 0x274a4fdc46108c5))))))) (q (q (q (q (q (q (w 0x244c37049fd8902 0x27fe05184169227 0x165a4fcc49313f1 0x280e2b68a01885e) (w 0x27924e1c84d1385 0x1b1426d854f09ea 0x150435b85d50d42 0x26ac0c181db03ba)) (q (w 0x12c44e582cf0a46 0x1d443e587ed0a66 0x1adc4e146a18fd6 0x72c30785850baa) (w 0x60c0d28069025e 0x14bc28f879d109a 0xddc1d7870f0d42 0xf3c3f784bd062a))) (q (q (w 0x27ec1dc83d7081a 0x38c01583290fd6 0x1dd43f480e111f2 0xcdc1cc831708c2) (w 0x124c3f189bf13f2 0x2772230c4950fc2 0x11841ba83150902 0x26fc3f489f9066e)) (q (w 0x12c43f6446193c6 0x249412c46a18fd6 0x1dd407089748d8b 0x18ac12d446188c2) (w 0x13d42d3462b89be 0x1412492c26d0eeb 0x25d62cf85a302fe 0x27724d5c17b0b4d)))) (q (q (q (w 0x144a230c9c108c2 0x135c29f49bf8d62 0x270644c854089af 0x148c0e588ef0b69) (w 0x6fc47248ef831e 0x244c4d348e592ba 0x242430c49138282 0x2426440826a8c33)) (q (w 0x3a4e1c0bd0142 0x77417e47298e52 0x2776249877e9397 0x124c40b49e3817e) (w 0x35c07582ae93cb 0x17742f286390102 0x183c30885d50b96 0x14b440d818f0396))) (q (q (w 0x1a40f689131032 0x3ae13f80f50926 0x14bc40c88671035 0x3ac2f2c7a30a62) (w 0x1d5c38a881f04fe 0x124c3dd87370fa2 0x85436240eb8732 0x91c17d46c59332)) (q (w 0x4bc103886785fa 0x248407549f98256 0x1b9c2da40eb8016 0xebc07549fb8baa) (w 0x111420e80c70162 0x278c21f89e5062a 0x14b440d40eb8886 0x7b448988ef1032))))) (q (q (q (q (w 0xe8c2f2849300d2 0x10c04445e58926 0x23be037808b0406 0x1792309c61304b5) (w 0x25ec32a45e5859e 0xd432ac3070002 0x36405580a70076 0x247c3e8403b81ae)) (q (w 0x207c13f87150bca 0x124c3dd87370eae 0xee07a803a8157 0x11941be88ef0155) (w 0x110c18a80eb0956 0x31c20e8445087e 0x1b12055c9e313ca 0x20743e8827f031e))) (q (q (w 0x1cdc40f881b0f46 0x167c49084930f76 0x13ac27383fd0abe 0xcb418a852d0a62) (w 0x12a4209833706ea 0x31c05880ab095a 0x2ae4f189e50016 0x22f4116824305f1)) (q (w 0x14c429784ba81d7 0x82c109897c8bcb 0x25ee12585868d8b 0x258c12481770269) (w 0x278e4bd82fb05f2 0x1582502c493103d 0x81c1208a078bca 0xbe40bb89630546)))) (q (q (q (w 0x90c5034a0985f6 0x3ac2b04a0793f2 0x1222490c5e51242 0x12b425483f506ea) (w 0x12a2055c0ab081e 0xc5420b8a0b87ea 0x48c0074a0d93d6 0x91c15180a3141f)) (q (w 0xcb417e82fb0836 0xebc03d853103aa 0x13c45b89e5141a 0xf8c0918920941b) (w 0x91c15188af0146 0xcb417e82fb0836 0xaaa091c53103aa 0x63c16785b31342))) (q (q (w 0x206c3ab856d042a 0x1eec40e87a30fa2 0x158c196852d0926 0x36c05089e30836) (w 0x48c4ee800d0146 0x119402789e5140a 0x12b422184ab07f2 0x48e05580f3141a)) (q (w 0x9ac27881d9129d 0x28c05082970836 0x13c4a4891d1246 0x28c4ee491d81e6) (w 0x24740918445082e 0x2ae05580f3009e 0x1ec17081d505f5 0x27ac20783af01e6)))))) (q (q (q (q (q (w 0x49c3c384ab0952 0x38c47c845d024a 0x5dc151412381c2 0x248617d82f9123b) (w 0xb844b181b705f9 0x13444f04a0d9242 0x48c0554a118b3e 0x284e07088f68247)) (q (w 0x12b420980bf066e 0x28562418481082e 0x28544f5878711f1 0x1e1e05581230906) (w 0x37419f843f11ed 0x12ac254836f00a6 0x2ac091878708c6 0x2834118826a8157))) (q (q (w 0x38c1eb844513f2 0x1e1e24987ba8247 0x158250ac4930e6d 0x2cc4bf4a17895e) (w 0x16c40c885790076 0x183c37485e70396 0x1aec2ea85cb0b9a 0x148c2a086b70d72)) (q (w 0x2064296881b0eae 0x1e8c38a81ed1226 0x9fc3fa88150efa 0x57c24987150746) (w 0x282415e82df026a 0x285450289e513f2 0x279412689e3049a 0x2ce113826a8077)))) (q (q (q (w 0xd84073803b0f0e 0x48c4f283e313d6 0x106420e83f3088a 0xa4038802b0836) (w 0x314079806100f2 0xc00280070022 0xdd4254403b8156 0x48e22680ab895a)) (q (w 0x3ca0c8c309061e 0xec47345cd8136 0x244e24a88088bcf 0x12a24bfc0dd0bcd) (w 0x2302504c4ab10aa 0xa5c17c4a19892a 0xa4c0ad82649437 0x2384090415b8256))) (q (q (w 0xbf40db82f891c3 0x287e296880a943b 0x63c0f683a31381 0x14b440689c18a46) (w 0x82413587b89443 0x18dc0e682ad0282 0x150c35b85d50c1e 0x18de0f683a309ee)) (q (w 0x1ee4373814111e1 0x169c2b582990b66 0x12a41a084650b3e 0x18dc4088449095a) (w 0x1c4c510880b03da 0xa403882cf0f42 0x23043aa87cf00f2 0x384030897f0076))))) (q (q (q (q (w 0x12542f380e301e2 0x12ac19f84a891e3 0x147c50e81a49447 0x81a512c5570b36) (w 0x1684513ca1d02f6 0xe43624a2985fa 0x20404182ad00aa 0x17542e585dd0c72)) (q (w 0x5040e6860f0c22 0xa6409a87b90356 0x3d45128a29053e 0x204423183e10e6a) (w 0x7b431b830f06de 0x23944fc83b50a66 0x244c25583990952 0x1de43f9877b100e))) (q (q (w 0x1d5416788c10022 0x1e843898a211016 0x1e401480710f9e 0x3c4030897f1182) (w 0xec47880e101c6 0x23c44fe84950bce 0x172e2f3803b1226 0x1c4a2eec4951019)) (q (w 0x9b43094637892a 0x28940a08a29039a 0x1ee450685331016 0x1dec3e780c31442) (w 0x7b424a88fb00d2 0x184e4fc86370162 0x184a478c4950f41 0x17fc17e46138382)))) (q (q (q (w 0x6442b085810b36 0x1dec06185e501d6 0x38c079849511f6 0xc544bf83e10b96) (w 0x12a419f85e707e6 0x17fe01d89130956 0xf842ff861311e1 0xebc1bb836f08c6)) (q (w 0x12a4071897f061e 0x3cc2f380e10956 0x24a22ffc03b0b96 0xb3c3dc82150282) (w 0x1f3c405880f0186 0x2c424a88fb0eaa 0x146c478855f0c27 0x118c1af852d0a5e))) (q (q (w 0x17fc18a83f307f6 0x3cc25584a9067e 0x179c2e580e301c2 0x12b21afc03b1226) (w 0x13cc1a285ff8682 0xbc2968315097e 0x23ec309877b005a 0x172c07180f3092a)) (q (w 0x120c240803b1226 0x202a309c5e706be 0x1a451081cd0282 0xec4307863703da) (w 0x112437384ad0baa 0x158c2b589e30b66 0xc5416787b901d6 0x1dec3aa87cf0186)))))))) (q (q (q (q (q (q (q (w 0x3cc4bf849511f6 0x119401d891301c6 0xd7c22e84830902 0x175630985cb0bce) (w 0x30c2f280eb0ad1 0x244c24a88fb0ef6 0x16d410a89a28c1f 0x30c16785230f72)) (q (w 0x23ec3aa87cf101e 0x14bc2ee860f092a 0x119422e85d511e2 0x172c07980e306be) (w 0xee01d85e712fe 0xd7e3d084910f45 0xc5225dc4cb0975 0x1e92020c12d0082))) (q (q (w 0xce419545cb891e 0x1756463849e8657 0x1216242830f090d 0x1b02243c3ad0945) (w 0xf5c20b45e78d26 0x184e1fe855e8c1f 0x2840278029128d 0xce420b477b81e6)) (q (w 0x170c09048c78836 0x24a611385688b87 0x165a4bfc3af0955 0x15b4438c5b710e2) (w 0x278e439849e9347 0x1154510c9310ded 0xa3406c4a258b6e 0xd4432a40398072)))) (q (q (q (w 0x111420b4a29869a 0x27a64f484629457 0xbb2516c2d505d9 0x27ec34048fd91fa) (w 0x148c287468188aa 0x9419e804293f7 0x195219ec17d004b 0x51a517c3c30776)) (q (w 0x28c627084db09f6 0xaea4f7c44713dd 0x1662519c2450496 0x1a3e27b843b0d1e) (w 0x23c045801f0085 0x179e2f38690803f 0x14f251ac2270ac1 0xe3a51bc4f90752))) (q (q (w 0x1caa496c4a3125a 0xe7c29e4a39816e 0x1cac07c874a9477 0x28fe10182fc947b) (w 0x136a520c16f129d 0x19f2521c69d096e 0x16da4a8c5b712a2 0x11ec4f14a458dee)) (q (w 0x292623489e2948f 0x1bda525c43b0e55 0x16dc526c6e90dd6 0xc1a528c5af149f) (w 0x33c395465d8cba 0x19dc2cb849f0812 0x1ba437586d70d1a 0x19de2b584690b5e))))) (q (q (q (q (w 0x1caa51cca390811 0x24343524a53885e 0x243627b84db0b6e 0x166252ac399094d) (w 0x1eac27b84db10ee 0x296628b855e94af 0x29762098a5b87f6 0x296252fc4290e55)) (q (w 0x1a4c33e4a618afe 0x16dc52685b48cfb 0xc7c33b8a58949b 0x8aa531c5210926) (w 0x25645314a658346 0x12a2533c7b10f42 0x2964534c3fb07fa 0x29745308a670f4a))) (q (q (w 0x29763d587a3065a 0x16dc15885d30dfd 0x1da447c8a5c94c3 0x29763288a2c91f3) (w 0x1bfc317c6530c5d 0x9fc533c5b704b2 0xb3c3a54a6b816e 0x29be1678a4c94db)) (q (w 0x29c6209802f082d 0x298c3d84a5b94b6 0x29a43d24a638afe 0x1e8452c87ab14c6) (w 0x298e3d188f914b6 0x29642bf8a530f61 0x23e452d87a114c6 0x296e16782ac91f3)))) (q (q (q (w 0x23e423183fd14b1 0x179c24e45198a32 0x1bec2db48f98a7a 0x16d2531c6bf14b3) (w 0x1bbe34886930dde 0x97228cc52d0a31 0xcb42094a698c5e 0x127420e8a7394e2)) (q (w 0x22c3844a75873e 0x1fe030807f03ba 0xe7c1ca84a10a82 0x1ae453a87a1063e) (w 0x1ba4375868d0cce 0x1eac2af856b0b5e 0xc401782688d1b 0x148428b868c8dd3))) (q (q (w 0x11a4245837f06ee 0x1a363d48519062a 0x107453ac8730939 0x25d253bc7a912ea) (w 0x11142534a79888a 0x1a3425587a494f7 0x1ea418a837b06ee 0xb44a7468d8a32)) (q (w 0x1e8a53ec26504ce 0xdec1b9868d08c6 0x14b43d48519062a 0x14662ad8a7686e7) (w 0x2942346c6eb1489 0x14642b04a778ad6 0x14841cf8a770a2e 0x145e245846906e6)))))) (q (q (q (q (q (w 0x122c1cf8a4b11f1 0x13dc29084690f62 0x1eac3d285170f62 0x150403f83948a2f) (w 0x1a2c35b86690946 0x19d433c86f50db6 0x297c1cf848d080a 0xdcc1dc8521063e)) (q (w 0x1e941bb837f0f56 0x1e843d483d5062a 0xdcc28b87a307ae 0xdec1bb84aa80ff) (w 0x145e44885b686ff 0x1fa28cc28b0e55 0xfcc505437f86fe 0x1ea41bf83151123))) (q (q (w 0x101203fc07f06e6 0x13dc26d437394a6 0x282e14b826486ff 0x1fa53bc09f04cd) (w 0x195c183407f8a5a 0x18e634686388caf 0x11a453a468d855e 0xe7c539841d0916)) (q (w 0x125c2e585b694ff 0x127434886930dfa 0x172c539839f083a 0x1e8c1ab846308ca) (w 0x1ea418a849714fe 0x29fe2228a728dfb 0x102a37ec6fd0f4a 0x5145178a290172)))) (q (q (q (w 0x1a2434e84b709c2 0x107c1a883070cb6 0x19ac24e884f084a 0x1afc34586790d46) (w 0x1be437d86f50db6 0xe7c18f848d0de6 0x1e9c3b3879f0b6e 0x1ea418a83610a12)) (q (w 0x1e8424687990f56 0x297c24e4a8188d2 0x123437986f50d16 0x118c232839f0b6e) (w 0x123454087a306ae 0x2a063d087a9062a 0x2aa541c4650951 0xc7c51c8a85883a))) (q (q (w 0x16dc37c86db0cf2 0x1e843d483150f56 0x2a043d288f10f32 0x275251cc6fd0a8a) (w 0x2a063d189d586ae 0x12dc518801709c1 0x196c344869d0c0a 0xe54212841f060e)) (q (w 0x1a2c351866b093a 0x1bec37a86db0d7e 0x1d9c3cf86f30df2 0xe7c18f848d0f4e) (w 0x13e43448a429463 0x540008a2f0b8a 0x101420483510786 0x199433a884f072a))))) (q (q (q (q (w 0x1a2c34986f50d4e 0xc7c246849d0d22 0x5d42824675873e 0x1e7c52f86749487) (w 0x14242a287a70ece 0x11a43d087ab06c2 0x1e8424685b694bf 0xd5c23184651462)) (q (w 0x14242a28a5f0f46 0x1e843d4831506c2 0x28e412687ab0dfa 0x2d45148458891b) (w 0x102439583c30776 0xe74256841d080a 0x1e9c3b3879f0732 0x19e437b86eb0d06))) (q (q (w 0x3ca05ac6f90db6 0x19e420486838162 0xe5403086f90db6 0xc7c37d86bf0cd6) (w 0x16dc18f80b5150a 0xe6425540b58f56 0x28c620e84a88def 0x1bdc1c78453080a)) (q (w 0x19e433580b508ca 0x1be437d86db0d7e 0xc543d5831f0b6e 0x1ea424687a511e2) (w 0x1e9454086fd0f42 0x2d63d48315091a 0xc6c229c65b060d 0x12bc2fe84db0d12)))) (q (q (q (w 0x15e40b3855f0242 0x16642a1856b0aee 0x1b7c35386c10db2 0x127429486910d26) (w 0x12361cf84f711f2 0x1e8c33cc35708c5 0x1074246846508d2 0x1e7c3d285cb14e6)) (q (w 0xd843d587a70ece 0x2d43d887a9062a 0x1a9e257855e8d23 0x157c2b482450b0d) (w 0x31c4ec82688dbf 0x9b413f87991246 0x12bc3d8876914ae 0x181a37dc7a90dbe))) (q (q (w 0x166237ec30711be 0x248e13f88df9106 0xc5c20d80c70f32 0x1ec427b84930df6) (w 0x10743958a810f56 0x1ea418a869114e6 0x11a42464691816a 0x1e9c3b3879f12b2)) (q (w 0x12443d587b106c2 0x48c3d246fb8f42 0x1ea405a83150df6 0x256424641238d22) (w 0x119424187a511e2 0x48c3d1835708c6 0x1e9c3b3879f0d22 0x1ea418a83610f56))))))) (q (q (q (q (q (q (w 0xbb205ac0b50f62 0x29ca091c28b01ee 0x199442746918882 0x19d4345834d0dea) (w 0xe7c20e8469093a 0x1d9c3cf8975063e 0x14242a287a90f4e 0x1a1a332c57f0f56)) (q (w 0xd7c33246878d26 0xd7e3d287a108a2 0x1a441af89ef12e9 0x2d42bf830f0f52) (w 0x25d41fc846286bf 0x1ea41af87a30a36 0xd7e05a857f0abe 0x19dc23485270ce9))) (q (q (w 0x29cc3d08959063e 0x15143d387670f3e 0x1eac1af87b10a12 0x1eaa332c0b507f6) (w 0x22143d54675921a 0x213c43786d88cef 0x29cc3d08959063e 0x19943d184630696)) (q (w 0x15ac3d5835f0f62 0x199605a83fd07f6 0x1e92348ca530ced 0xff41fd86650952) (w 0x29cc4784665816a 0x199605a83fb0cca 0x11a4246852711f1 0x118c1cf84f70f46)))) (q (q (q (w 0x1e9c3b3879f0a36 0xd7c3d8843f0f4a 0xfe420e855f0f56 0x9a2246c665016a) (w 0x1e6420480b10ef6 0x1cac35f827f0cf6 0x295c26d826d0d4a 0x158c3d5831f09ee)) (q (w 0x1e8420e855f095e 0x19941af87b1091a 0x1e8418f890c891b 0x157c25787b10f56) (w 0x1234332835f14e6 0x123621f8a7286bf 0xd7c28dc5cb11e2 0x14643ce40b5816a))) (q (q (w 0x172e31c82ac86bf 0x128231cc37f0f55 0xaf417b466590e6 0x19ae531866a8df7) (w 0x1dee2db8a2108ad 0x21be25583f90959 0xe3a439c31f0ce9 0xc7c42748f9863e)) (q (w 0x2d629680b4921b 0x28c1ef48919122 0x11941dc877a92b3 0xc5424187a30926) (w 0x288605a87a91122 0x103c51cc04f01e5 0x9fc302814694af 0x166426e8689051a))))) (q (q (q (q (w 0xc1c36a86a30cb6 0x1be42bb86f50db6 0x16dc33b831b0de6 0x12a420e872b0cea) (w 0x1d9c3cf800f0022 0x1eac27b87a70ed2 0x124c510831506c2 0x22443d1895907b6)) (q (w 0xc6e05a84af0f52 0x12a232dc2670f31 0x2d44ac831b14ae 0xdca18dca211122) (w 0x18e435286bf0cf6 0xf5c3d088f1063e 0x12bc3d583b90636 0x2544202431b816a))) (q (q (w 0x1e84478831f06e7 0x1ec44ba8a79083a 0xee43d485570636 0x282218dc7ab016a) (w 0xdd4256463986e2 0x2d444889588ceb 0x1a8e48384048cf7 0xc6c03f86390a3d)) (q (w 0x2d433d83d1062a 0xae4073407f8f52 0xf6c33a840f1472 0x18e63d483d1062a) (w 0xf4433ac0ab0629 0x1a9605a867b0f52 0x107422286770f61 0x15842b586a50df3)))) (q (q (q (w 0x1e8c249831b0c72 0x18e603f80b50cf6 0xe8c15585ab0a79 0x25fc11387090f36) (w 0x19042cc827f0f32 0x1bd432986b70daa 0x16dc33b86f30dfe 0x13dc055841d0e56)) (q (w 0x8242ad8a790f62 0xc543d184930f56 0x16ae0c187a907a2 0x12a2320c27705e1) (w 0x16ac2b0856b0df2 0x124c33d807f0c72 0x1fe18d80b50f46 0xc7c055841d06e5))) (q (q (w 0xf543d088f1062a 0xee43d4807f07ae 0x168a03fc7ab016a 0x5cc45a431b8532) (w 0x12ee08d84ba86e7 0x1612118c1190461 0x46c25f458589a2 0x8be08c822e897f)) (q (w 0x6a20d2c1170349 0x45c0d341a9822e 0x57608a815c834f 0x22ba116c1190459) (w 0x13442c345ab89a2 0x141626685048b0f 0x14aa283c4cd0a0d 0x46445e44cf899e)))))) (q (q (q (q (q (w 0x18e6172884c8a57 0x17920acc11502b1 0xff44bd45e58236 0x65e08781968cf7) (w 0x6621aac30106a9 0x13142804199821e 0x15f6264857c8a03 0x86210dc1110435)) (q (w 0x4340a342198222 0xf3618183cc828f 0xf2a1e4c3030791 0x43c0ca43cb8606) (w 0x5260868148832b 0x12ca25ac1130969 0x44c25b44b38226 0x3ae08c80ea896f))) (q (q (w 0x27b22fbc7950bed 0x49c0ad46a58516 0x1bce1808a2882b7 0x292237ac48f1259) (w 0xc0c51746f98916 0x22460938a068ed3 0x22e2c5c50001 0x16f400045c78b8e)) (q (w 0x16fe2df80008b7b 0x72000c5c10001 0x17d4090401d8bae 0x175e2fc81208b83) (w 0x5b2090c5fd0241 0x188411f416d8c12 0x8fe311823e8beb 0x16da183c659060d)))) (q (q (q (w 0x1bac2fa45b78dfe 0x7636d801c8beb 0x177a11fc6db047d 0x1a4c2f445df8d7e) (w 0x17be34985ee8bd3 0x17c22f5c6530bd5 0x194c0b645f18ca6 0x17e6371869682db)) (q (w 0x182a2fec6e30c01 0x1b942de46018dc6 0x182636986988b7b 0x180a2ecc6d30bb1) (w 0x1b4c2df46038da6 0x175e36985d68b7f 0x1a6a305c6d30cad 0x1ad400046218d6a))) (q (q (w 0xc1e35a83068003 0x114a2e2c6890b89 0x191430344538d12 0x187e322861e8c0f) (w 0x190a311c6450c69 0x19142e346358c8a 0x45608a800e8b8f 0x3a093c127001d)) (q (w 0x42c007411b8236 0x45e08b800e8217 0x3a08cc119001d 0x1ddc0074125824a) (w 0x19163c5800e8c87 0x3a329c793001d 0x1e5c00746578e92 0x1a263c7800e8cb3))))) (q (q (q (q (w 0x4d2007c707001d 0x2c09a4007800e 0x3600681348017 0x12ca09ac3050969) (w 0xc1425b44b3860a 0x4d62618134896b 0x12d2259c4c30965 0x132c25f44b58986)) (q (w 0x12fe26585e4896f 0x22422f2c4d10cf5 0x1084229467b8496 0xebc42b46938856) (w 0x1a8c36c46978732 0x1fe296807e8d33 0x12a234dc34f11f1 0x24c433346a387e6))) (q (q (w 0x1afe14c87988d6b 0x253a369c2610a55 0x2942b040238046 0x1b8e014826a8db7) (w 0x462372c07f0a65 0xf7a375c00b000e 0x12aa36dc55f0db6 0x21b44b946ff88ca)) (q (w 0x1d2624987a28e0f 0x29123bbc2c305d9 0xd3c512478b9262 0x1e4e19888e08f1f) (w 0x99c13280c31481 0x224602881a68f2f 0x2422457c2bb025e 0x191a45ac005013e)))) (q (q (q (w 0x24c422d48bd90da 0xdbc25548f9948a 0xc7c5298698925b 0x184e1fa86128d33) (w 0x25ce2b083f70ad1 0x27ec359868708b1 0x1e8c23287ad069e 0x184c3d18493095e)) (q (w 0x1ac44fd46b38902 0xd3c257897b94b2 0x1acc3d689e90f46 0x27b603f87a9062a) (w 0x279a4bdc97b0f59 0xc544f6855f0d66 0x1acc351807f0f52 0x1a8e03f87a9062a))) (q (q (w 0x124c1e889e90f45 0x1fc35986a311e2 0x1722351c7a9062a 0x250417742d385a6) (w 0x11624f3c84d0d67 0xb3c23985b511ae 0x30c05e811a93db 0xb142e782ee940f)) (q (w 0x288628b853c9413 0xbc2353c3b90d4d 0x27c1ef4a25917a 0x19ae33583929453) (w 0x245c17c82bd0b69 0x2dc5338a4504da 0x28be10482270f32 0x11cc524c78b08b1))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c03f87ad069e 0xbc4432859894af 0x34003894690cb 0xee42b14a5f8016) (w 0x2a0613f887094c7 0x1ec542c00501cd 0x3ca543c0f31472 0x62c4704a8980c2)) (q (w 0x285e1048a169517 0x1eb4526c5231499 0x2a3e05e8266951b 0x8244464a918452) (w 0x16c413686fa911b 0x1974349857710e2 0x5a427e85c90242 0x150429e81dd03e2))) (q (q (w 0x291448b85231162 0x38c3cd886d0d6e 0x1eb43b3879f0f4e 0x295c3d1836100fe) (w 0x1adc4e841698d46 0x5a442686fb90da 0x1e84384807f0f5a 0xebc1b7846307ae)) (q (w 0x295c3d184830732 0x12aa0b4c7b10d46 0x295c3d18a938906 0xbf20b4c1690d46) (w 0x101c39580b70d7e 0x15040ee80ab083a 0x21b445086b70cfa 0xdbc23183b90a46)))) (q (q (q (w 0x12ac24187ad0732 0x40435946bf8906 0x150436186510e56 0xebc38486390a46) (w 0x1e7454987ad0732 0xdbc23146b38d7e 0x120c53d83d70d7f 0x2a4c35987a09527)) (q (w 0x1fc52b87a302d2 0xca420d407f8d46 0x3744a380c502d3 0x23c41eb846306b2) (w 0x1a8c03f87490906 0x1a643d5407f8dca 0x1e821acc56d0782 0xfd41fc835914e6))) (q (q (w 0x1ea418a84810f46 0xfd428d807f0f5e 0xbea1acc7a9062a 0xe5228dc1dd057a) (w 0x1bca34cc0670646 0xd643d843c7878e 0x1a8e46b845686b3 0xd3c2d788d708a9)) (q (w 0x1ace29687ad0a46 0xd3c2d788c3071d 0x14b43d648c38a46 0x1e8420983171186) (w 0xe6423286b30782 0x230e52785b28d67 0x1e8c1fa83f90d65 0x1ebc3d8856d0902))))) (q (q (q (q (w 0xd643d4831500fe 0x1ace058840a86b3 0xc541fc83590959 0xc5424087490f52) (w 0x36c11743598f52 0xfe44ba4a578576 0xd643d4831507fa 0x115434386c0952b)) (q (w 0x1eb4291834f0a7a 0xf041cc84650a5a 0x148c1a786808d83 0x1e8427384128d03) (w 0x167c25684f50d82 0xff41fa83f9152a 0x1ea418a84810f46 0x1d241ac807f0f5e))) (q (q (w 0xd663d483150902 0x16ca273c8bd05d9 0x230a351c2cf0d46 0x142c2d746c1859e) (w 0x230e48b84550a9e 0x16cc52d854b08ad 0x2a5e080872a952b 0x228a54cc3590951)) (q (w 0x1e642a984070412 0x2a04363867d04da 0x15b452288a11346 0xa2c4d148a3883a) (w 0x228c3954a818f3a 0xc5421f87a10782 0x1ec403f87af0f52 0xc6437948a39532)))) (q (q (q (w 0x2a762b5854e9537 0x1eaa354c4530d51 0x1c40794a9f8a5a 0x29c404d89469543) (w 0x14b433b4947882e 0x2a8e4f486778ada 0x2a641f98aa5883a 0x1ea418a88a30f46)) (q (w 0x1fc3d787b106b2 0x12a421f88f09147 0xd643d483151146 0x1a8e23986a286b3) (w 0x2382451c2bd0b65 0x150a478c5290a4e 0x9b42c682fd03ba 0xbe40db8206954f))) (q (q (w 0x2a9c2cc4aa985fa 0x1b542c986b70daa 0x2aae15e82f8954f 0xc7c4664aad8b62) (w 0x2abe291853c919b 0xc541ac84471531 0x15ac2d143598f52 0x218254cc5b304da)) (q (w 0x11cc54a4ab1858a 0xbc42e78542952b 0x2ad605583589567 0x106a45ac0a51169) (w 0xac20d4ab7862e 0x1eb42918aac9573 0x1cac5408aad8cee 0x29144d1891704da)))))) (q (q (q (q (q (w 0x1fc3d7856d083a 0x104a540cab50f62 0x297a55dc3170772 0xe7c53a4a5f8f52) (w 0x150c0b3859494eb 0x148c2d74abd89fe 0x104c04f83e2957f 0xee422b4ac18832)) (q (w 0x102400a83969587 0xd941c74ac58642 0x542e34ac786d2 0x2b261ca838f008e) (w 0x101420480970799 0xf3456486729597 0x19ce2028409012e 0x19c405a832f060d))) (q (q (w 0x1e9c2028acb0772 0x196a05ac7af0f3e 0x2c42a9820904a2 0x2641e4425184da) (w 0xd5232dc5510a9e 0x2b2e1ca838f008e 0x5a2566c47b0e95 0xce422741698192)) (q (w 0x113e18b84188673 0x2b3e1b583650a1d 0x1aaa128c251080d 0x2b3453a4ad18b92) (w 0x2b562b68abe95a7 0x292e3d88a4b15a5 0x161a569c15704d5 0xca420c4ad78496)))) (q (q (q (w 0x2b6e121822e95b3 0xbc256ec3270629 0x28c1f04adf8c8e 0x2b8618789d507c3) (w 0x1e845298aa30f61 0x1b043a54aa38f62 0x1b063d8856d08ca 0x1b24529825110e1)) (q (w 0x2a8c1dc88e31206 0x292c3d28ae10d82 0x1ec43d7856d0f42 0x292c54087a48d83) (w 0x292c3d28a2314a7 0x2a8e232877a9503 0x1b043d183c11502 0x16c2360c7af0f42))) (q (q (w 0x1ebc2b6852314da 0x1eb452289170f62 0x23e61a788f894db 0xbea360c6c114d9) (w 0x1b043cd49bb9376 0x29b648085628d83 0x1e94540ca2300fd 0x21cc3d54ae39496)) (q (w 0x1a7425a852d10e7 0x16cc293857708a6 0x142452289170b6a 0x11943a582cf151a) (w 0x1ec43cf87a715c6 0xcbc2a2879b0f42 0x292c3d286c100fe 0x2b8e1a784588d83))))) (q (q (q (q (w 0x21c2572c4651445 0x12b417c841d04da 0x2ba618f840495cf 0xd64187844d1569) (w 0x2a9255aca4b0f4a 0x10744d182510772 0x238c3648903094e 0x19da552c3090ada)) (q (w 0x2b543d6872b085e 0x291448b8aa508ca 0x2a961f089e88cef 0x15b43d086910a5a) (w 0x1a4618583090f5e 0x1a4c1de82510add 0xb5c293812111e2 0x16cc2d7874b0362))) (q (q (w 0xe6455e869108ca 0x1d9c3cf87a70cee 0x218c36489030f42 0x255c522891711c6) (w 0xcbc3d7856d14b2 0x288c232845684a3 0x2ad412887a30782 0x24c43d08a4b0f4a)) (q (w 0x9463d887af148a 0x146620e85191345 0x9422b7c9e70f39 0x19de52587a51502) (w 0x48e3a589410245 0x291448b88a315cd 0xbec0d988908d23 0x148c15e8a2f0576)))) (q (q (q (w 0x19ca451c7ad151a 0x1eac18f80b50736 0x1a442bb88a30a5a 0x107439581230f3a) (w 0x1ec43b3879f095a 0x16dc32886c10f42 0x228433688e31206 0x114423282510a8a)) (q (w 0x2d652587a50cee 0x1d2c3ce80fb0add 0xaf44dd456f8e12 0x255c3d68a8d0a46) (w 0xd9c349469194b2 0xe3c29e8aa70d3a 0x21cc18f84f7096a 0x1a44284852d0f56))) (q (q (w 0x2d41cc83b10ade 0x1e843d8879f0f4e 0x19b42db865110da 0x151452c89571142) (w 0x19dc232825100fe 0x1caa05aca4b0f4a 0x148c3d641238246 0x21343d585410a5a)) (q (w 0xd9e1cc83b110ae 0xc2418584890ced 0x292c3d2825100fe 0xd9c03f40b5816a) (w 0xa240f982ea84a3 0x16cc2bc857711e2 0x149c29e43678b6a 0x12a233bc39b0adf))))))) (q (q (q (q (q (q (w 0x1e7452587a50a32 0x48a28cc7b10f5e 0x25042d986f10ca2 0x15b43ce851908ca) (w 0x2b02091c7b10f5e 0xbc228cc30b066e 0x21341af8651152e 0x9441d886c30e12)) (q (w 0x1ec4256807f0f3a 0x2d4091807f0886 0x154a091ca4b0f4a 0x9b455642518772) (w 0x15b4254841d1346 0x292c3d28a45122e 0xd7e3d787b10246 0xf9c34f84b30a9d))) (q (q (w 0x268c47885c909ee 0x7741368abd0a86 0x12b417d82f90732 0x238c43186c90ada) (w 0xb5c2948a5912ae 0x1d9c3cf87a70e96 0x294c221832f0246 0x16bc52587a5016a)) (q (w 0x11942d982bd15aa 0x15b4522891706be 0x1e8a091c7af0f62 0x104c1dc83d71546) (w 0x110c25484ad066e 0x1e9405a812300fe 0x89c13240b59496 0xd7e2e486d08247)))) (q (q (q (w 0x1282348c0c515b1 0xe7c45088c5159a 0x1b061cf86648d27 0x197e565865f1235) (w 0xbda354c6a90a01 0xe7c25047b18532 0xb3c37784a090af 0x1a4c3d246ef88f6)) (q (w 0x8c2349c7a5147a 0x21ce13582690482 0x168a451c0c302ae 0x2b624a0c26d083a) (w 0xff44f049bb8192 0x28be2c285a293cf 0xbb21f0c3e108c5 0xb141774a4b858a))) (q (q (w 0x51c2e2860494a7 0xc2c1a089e08c0b 0x2a3625486929503 0xd643d48a810959) (w 0x1a4c3d18a8d0906 0x18040ca4a8d816a 0x1b242a741958b82 0x27341f04a9791c6)) (q (w 0x1ea44f78483088e 0x2d454684450f46 0x28f425049cd8d26 0x11a4436868b073e) (w 0x161251ec7a5139a 0xc3c1ac4a8d8496 0x2545644aa38616 0x1a7c22983190816))))) (q (q (q (q (w 0xd443024aad8d3a 0x2540b0801b04aa 0xc7c20584df071e 0x153c2a98aad0966) (w 0x29542a1853d0b52 0x1e7c3d3846508da 0x115c33b83c10ece 0x19f434389cf0d92)) (q (w 0x228447186b70cda 0x1ea44f084f510da 0x28f455180b50a12 0x6e4e687af0782) (w 0x16120b0ca090a85 0x29e4302c5050256 0x2784560833b0a5a 0x11443d4801b0f42))) (q (q (w 0x28f455180b5139a 0x28261a5851e8037 0x16ba52ac46514a9 0x14f452a878f0a8e) (w 0x21b44bd86b70dce 0x28f44e6834f0f5e 0x13d400d87ad0a46 0x2a8c05a87a913c2)) (q (w 0xefc1e3401b947a 0x25441e08ae8877f 0x11143d08a9f078f 0x273400d841d147a) (w 0x1eb22a3c0b50f5e 0x1e841e0854711f2 0x273400d8a3d088a 0xaea00dc0b50f5e)))) (q (q (q (w 0x15a22a3c227033e 0x11942da47a987ba 0x25461cf8aae91f3 0x17fa4bdc31f153d) (w 0x6c349807f0892 0xb7c17b45ff816a 0x28f61138a7c939b 0x1fc2248ac30825)) (q (w 0x228434387a3016a 0x12b254fc6930036 0x1fc2248a9f066e 0x2a7e05a86930036) (w 0x1a6407987690d65 0x1e9c25683b10e12 0xd4403f832f0ece 0x25ec1ca8061071e))) (q (q (w 0x14b43d58a9f0f42 0x16bc29385230f5a 0x2284373866d0cfa 0x167c2b587a310da) (w 0x1a4c03f84490bfe 0x1e6a34cc0b50036 0x251c072874b059e 0x2e453340e587ae)) (q (w 0x175c0a385c7046e 0x136c27084fb002e 0x182430187ab096a 0x11c33086630a5a) (w 0x25ec1c783951596 0x148c3d680e50f42 0x16bc2d985270a52 0x238c373866d139e)))))) (q (q (q (q (q (w 0x1a64228886d1142 0x15143b3879f0f4e 0x169c136859f0ad6 0x1a4c03f84490bfe) (w 0x12b2072c0b50036 0x6c349807f0892 0x2a0c0728399016a 0x1a4c00d807f0892)) (q (w 0x17e42e0401b816a 0xb3c54a40b5896a 0x160e2c185a281cb 0x16922ffc3410b3d) (w 0x1722301c56b04da 0xbe2304c1ef03e6 0x1b3c2be46638532 0xd7c2be469388a6))) (q (q (w 0xf6c060841686bf 0x1ace1ed84168d33 0xf8a367c4270945 0x1b542c9470987e6) (w 0x51e27d81468e97 0xeb424385e70a85 0x179e1e08406890f 0xaba3b3c56d11f9)) (q (w 0x82413245d18ba2 0x1e8e1fe83148f37 0x169a3d3c4810951 0xff454647ab853e) (w 0xbda3d6c5a305f2 0xfec2c2494783ba 0x1682541c5a112f7 0x2f41184a8d8496)))) (q (q (q (w 0x23c254ac26504d2 0x45254fc5790aee 0x662551c02d013e 0x1cb2556c5c10c02) (w 0x1cb255ac7c90876 0x1f2255ec7c9085e 0x24bc24e4ac18516 0x2b2e4958394925f)) (q (w 0x232623488c914a5 0x1cb2566c0f90e59 0x22f44564ad581ee 0x2ba616785b495cf) (w 0x2bae27e84ff11e1 0x2bb623f85270b69 0xbb2577c5cf13a1 0x16ca578c28305a2))) (q (q (w 0x2bce16882ed047a 0x78e0ef81e30b81 0x2bd616288bf14a5 0x2bde15f828105d9) (w 0x1f04006800b0ed9 0x2bee16a874c95f3 0x157a57cc00715f1 0x274a57ec3fb07e6)) (q (w 0xfcc51449d387f2 0x2bfe11182ba9453 0x2c0606f80db0ed9 0x9257cc7c115f1) (w 0x96044808b02f2 0x21960f584f710c9 0x21de2cc887709bd 0x2c0e11185810ac1))))) (q (q (q (q (w 0x2c16079802b0831 0x32a353c6a713f5 0x26844de4b078012 0x167a4d0c2cf12c2) (w 0x18144ba49e793ce 0x15ac2d2460593c2 0x278629085408b4b 0x2a8e2098aa30831)) (q (w 0x732584c9110395 0x63c44c46198c32 0x23fc178489993a2 0x2c2e384841891ff) (w 0x462586c0c50f05 0x9141164b0f813a 0x16c2588c5690abe 0x3844d84b138a4a))) (q (q (w 0x25e406e80f3018a 0x3744d84b1591da 0x2c5403b80791363 0xf644e44b1792f2) (w 0x2c6e1eb85689633 0xf5c2af82450ad1 0x2c7e0d6897c963b 0xf5c58e822d0ad1)) (q (w 0x25e407089b09643 0x7d45778a529363 0x23fe13b88fe9647 0xbba592c0c501e5) (w 0x21a2593c2c301f6 0x3844c448698202 0x2ca613589969313 0x21e41568209042a)))) (q (q (q (w 0xf5c59389950c8e 0xb0c38b841b03d2 0x1d6403880290056 0x38c4d880f10fa6) (w 0x2c544768b170f4a 0xdec2674b2792f2 0x1c458b884a9657 0x2ca2596cb151362)) (q (w 0x18fc15889990412 0x63c59681cb0c22 0x1f4c0308b170f4a 0xf5c4ca802901c6) (w 0x3c44d8802b0836 0xac64768979162a 0x9ac13482930461 0x2ca60a081cc9333))) (q (q (w 0x1e9429689b71096 0xab431e88e9162e 0x26644cb8215059e 0xf5c4ca82b1104e) (w 0x1c4014802b0836 0x26c407887d30eb2 0x2c5403080e301ba 0x2c9c3f2897911da)) (q (w 0x2fc39442b1891e 0x14142d048ed8e6a 0x265618b84e092f3 0x5c44cbc23104cd) (w 0x2666439894f0256 0x154a4d8c1ed0e19 0x255441d49b7842a 0x2c5e20e859e962b)))))))) (q (q (q (q (q (q (q (w 0x722593c6c70aa5 0x85412b4b2d9222 0x19060f58640965f 0x25f2443c8870391) (w 0x1062598c3050986 0x95a599c3450676 0x73259ac6470c4a 0xac4e34b3780d2)) (q (w 0x21ca4e3c41b082e 0x113a59cc9990052 0x15b42ca444f883a 0x30c05e88c09677) (w 0x2c1e0018b06967b 0x72415581370f35 0x2c3a3cdc9110ba6 0x2cfe13482650186))) (q (q (w 0x26425a0c1411049 0x4ac4c8c12902de 0x99c13280c3129e 0x82c16482aa9687) (w 0xee01d82b0968b 0x2d1e05e80a104cd 0x2d260c784b10a21 0x16c25a5c56d1039)) (q (w 0x15c4be4b4d8a46 0x3e443a405580aa 0x1f943988751073e 0x2d3e18f839480af) (w 0x150a5a8c39f0a85 0x18540e74b538746 0x243e0a0890e96ab 0x1c5a5a0cb410f79)))) (q (q (q (w 0x12ac2254b578746 0xb543ac4b5988ba 0x2d76234845696b7 0x7340a08819104a) (w 0x1b0c35b891111aa 0x2d445ab85428d87 0x1eec5ae87bc96a3 0x2d4435b86c311aa)) (q (w 0x107403880570c72 0x3cc027811900c2 0xee436d8445081e 0x15842af80a515fa) (w 0xf5c5ac40578036 0xad417b84f500ae 0x1584052812b045a 0x14bc2ce850502f6))) (q (q (w 0x15e2af8afd068a 0x1114361c0e30db5 0x8b402b8b518562 0x2941a285050256) (w 0x15e57e85610abe 0x9725a8cafd16a1 0x50418f80b71216 0x1f04417873d1012)) (q (w 0x1684071852a9217 0x157c2b080a500ae 0x26d64da801a96b3 0x1cdc452898101e5) (w 0x22961cf849d08d2 0x26064da88cf11c5 0x229434588d508ad 0x1eec3de88a588d2))))) (q (q (q (q (w 0x229441248d58a56 0x14bc46a89811032 0x2d6436d8445081e 0x1684136852b16a2) (w 0x2941dc820900ae 0x2bf420e85610abe 0x229623d849e80af 0x692225c33f0895)) (q (w 0x14415c822d025e 0x244c48548d58a3e 0x21541bb88d49217 0x112c372890b13de) (w 0x157c052820907ae 0xcfc57e841d0ac2 0x112e29680570a5e 0x564019c0710065))) (q (q (w 0x1684521803282b3 0x67c375803f02b2 0x15840528b0314ca 0x157c206840f0a5e) (w 0xdbc28f8311076e 0x1b6c22283b306ee 0x15c19f8afd0896 0x4ac4bc40338a5a)) (q (w 0xcfc019822d0a56 0x157c052852d00ae 0x31408c40338ac2 0x25d4599852b01be) (w 0x157c05285a30a5a 0xcc2cf84cd0ac2 0x15e1cf8392807f 0x25d4185803f0d85)))) (q (q (q (w 0x167c29584cd0a5a 0x157c05280330b46 0x26cc2db40338ac2 0x194a0acc2c5007f) (w 0xede41b800b000e 0x10360fd81f7000d 0x112e0fd81f70dd5 0x1f5c00580070ee1)) (q (w 0x1b9603c80f28d87 0x5760ed853102b9 0xf8a361c00d0d85 0x236246ac45d07ea) (w 0x1fa4003800b001a 0x15844b985aa8fd3 0x1dc03c88d89217 0x36c06f88d892f3))) (q (q (w 0x1fac18f87e09303 0x26d61e086a29367 0x9aa532c2470575 0x9045324b518142) (w 0x5dc0b881da94cb 0x37c06d878282e3 0x271a5aec7d316b3 0x1f5c0064b5f82d2)) (q (w 0xf5c0734b6181b6 0x2d9625f856096c7 0x1c925b3c34f13d9 0x157a5b4c7650876) (w 0x1d3a5b5c4170b36 0x4d25b6c7d308d6 0xe3a5b7c5c90d3e 0x1440d44b71869e)))))) (q (q (q (q (q (w 0xf6c4e44b7382e2 0x5760b8815c96eb 0x1e403a8077001d 0x2de60a9826a96ef) (w 0x2dee14e829f000d 0x31c03780711291 0xac5858b5e96fb 0x2dfe06f80e31292)) (q (w 0x154a5c0c0c701e5 0x11ec3ab455392ce 0x15b4421496788d2 0x2e162b687209707) (w 0x12a45c3c0ab0911 0x104c2758a729713 0x2e3625887c29717 0x21c046837900bd))) (q (q (w 0x2e3e097820686f3 0x1c2a5c8c0f50e15 0xb7417c4b9380d2 0xd441a68768972b) (w 0x2e6620e84ac972f 0x1222531c56b14c5 0x256a5cdc3090616 0x2e6c511495b92ce)) (q (w 0x2e7e14f82fc973b 0x2e625d0c4651461 0x1cc0ed4ba38732 0x5360fe814d00e7) (w 0xc5259acb3505d5 0x290a5d2c3af0762 0x2e9e2d085a3068a 0xfec1858a430b4d)))) (q (q (q (w 0x1e4a2c2cba70b0a 0x6bc0b3823b06d2 0x14fc2d885af0a7a 0x1e4e1cc84ac82cf) (w 0x19aa5d4c4f70a7d 0x1552335c493069e 0x22445324bab8d92 0x28862918a20975b)) (q (w 0x16740bf83450a0d 0x63c45f82ea82ff 0x16760c785108a0f 0x99245fc6170399) (w 0x9dc5124baf8532 0x21fc52c4bb1820a 0x10bc397487f8962 0x10bc32c4bb38fbe))) (q (q (w 0xa642d34bb58e52 0x2ee608a8b3e976f 0x20aa44dc4271135 0x2eee44d87450852) (w 0xbf2445c88b1009 0x2f45a84bbd852e 0x12a41a087a296a3 0x8c23d1c4ad0156)) (q (w 0x156e122855b014a 0x2efe185830f0769 0x2f0606e80e10229 0x2f0e5dd888b1021) (w 0x29ca5e2c1d305ed 0x1d0219dc4130676 0x9a25e3c8270852 0x92c5e241d983b2))))) (q (q (q (q (w 0x2f260e98264978b 0x31c06f80db1291 0xbfc18c86a89797 0x80c57c46a9898a) (w 0x27ac2564bcd8402 0x2f465d28206979f 0x1ee45e9c44313a5 0xac43e084950f0e)) (q (w 0x28a62078a2897ab 0x290a46ac0a311a9 0x31c59e4a43899a 0x222e44d888a967b) (w 0x179a375c00d0dd5 0x3245bc45e78922 0x1a6e249869a9137 0x6a28cc33f0a31))) (q (q (w 0x44c5984b798562 0x1b7e4a686de9663 0x1a4a451c0051145 0x124c1e346938992) (w 0x1e8e26687a2878f 0x2d7a5d3c955174d 0x14bc4f44b5f804e 0x1aa618f86a897af)) (q (w 0x23ba33dc1330cf5 0x125456248ef8006 0x23c626388f0958b 0x2baa464c48b1191) (w 0x131c54f4aeb898a 0x15e2478056953f 0x29d242bc48f10ad 0x124c3c7448f891e)))) (q (q (q (w 0x29d616188608f1f 0x1b0a5ecc2dd0b0d 0x161c2b046c38fae 0x9c55c4bdb92e6) (w 0x2f760a988729573 0x1e625efc2d512d9 0x12c426e4be18a5e 0x2a160018a8497c7)) (q (w 0xc6a5f2c3a10e05 0xc7c26f4be793de 0x2fae1b7835c97d3 0x2fb63aa86ef1009) (w 0x297e14b829314bd 0x253a5f7c0a10461 0x99a5f8c231000a 0xcb420c4bf38486))) (q (q (w 0x2fd60138268865b 0x2fba5fbc155174d 0x1d425f7c267048a 0x142c1bf4bf981f2) (w 0x2fee23286f68a17 0xc3c1fa83b5094d 0x9b45554bfd8616 0x19e033808297ff)) (q (w 0x1582568cad10a01 0x5bc54a4c0189da 0x1406189969807 0x265e54a816f129e) (w 0x301659f81530229 0x266a603c07501e5 0x8845e44c09859e 0x20fc27b88469793))))))) (q (q (q (q (q (q (w 0x20f427b88449817 0x2c0068644981b 0x10360fd81f7081a 0x303e41787eb0526) (w 0x1c005800d0cb1 0xa4c14c8c119076 0x116a609c17703ee 0x2a7c2da4c15869e)) (q (w 0x203a60cc5b3182f 0xd240214c1b8ada 0x97e12f82ba8693 0x2246097889112a5) (w 0x242a60ec28d11c1 0x54425d4c1f844e 0xf042a74c2197b6 0x308e27b8b528a9f))) (q (q (w 0x482612c3ab11e1 0x5bc0914c2785b2 0x15b441b4a3d947a 0x15b41db4c299076) (w 0x1c005800d0cb2 0x97c0ed4c2b9852 0x2c006811a84bf 0x1baa616c4cb000e)) (q (w 0x3408a4c2f843a 0x27360fb89cc9863 0x207a619c3a30e41 0x207261ac76508e6) (w 0xbda61bc76308e6 0x74616e895303a2 0x1f224a9c1ad0329 0x2af43dc4c398ada)))) (q (q (q (w 0x30ee258837e957b 0x165261ec3fd0c09 0x2a402a4c3f89ee 0x15607780ed014e) (w 0x29c2053c3d70abd 0x15ac0534c4187ae 0x26f42dd89d09887 0x48c01682668b77)) (q (w 0x30bc1334c45844e 0x1972623c02d029e 0xe8c4e84c498c12 0x313621785e69897) (w 0x169a5fac02917e9 0x16ea627c341067e 0x5446174c518746 0x266a617c26704d2))) (q (q (w 0x298c2d9499b949e 0x1a1c3738a6388ae 0x2eda629c8a110da 0xc7c3394a839506) (w 0x2ede3738c188ce7 0x140c2d0897b0b4d 0x10ac2c9497b853e 0x222262ac8f115d6)) (q (w 0x222613f842f016e 0xac262bc21504b1 0x11142564c59895a 0x31407088ec98b7) (w 0x117439a873d13e2 0x120c2408315066e 0x125450a82b10e7a 0x285424189eb18b2))))) (q (q (q (q (w 0x125439a82b10e7a 0xffc06288ec93e3 0x2f4061872891db 0x317e47582ea98bb) (w 0x1cf4005800d0e51 0x1a22630c73d000e 0x20cc006800b000e 0x34003811698c7)) (q (w 0xa5c6168bda98cb 0xd3c4094c678532 0x27d64fa8a7098d3 0x1dfa315c1410c55) (w 0x31ae32b878308d6 0x2c00680070f05 0x3f407c870098db 0x31be005800e81fb))) (q (q (w 0x1912636c82318d9 0x20bc005800d000e 0x211413f874098e3 0xede00683b698e7) (w 0x185e0e586170725 0x2102596cb2d0b6d 0x212263ac7c90282 0x2c7a63bc337067e)) (q (w 0x2c7e0e681c9008a 0x22ac26e856b142d 0x218c46789cf0b2a 0x16ae1fd85aa9157) (w 0x97250bc1eb05dd 0x140c3d54c798426 0x26de1e089b68f57 0x8642be861f0da1)))) (q (q (q (w 0x13342cf42198472 0xd3c41e461f89a2 0x31ee1ca8393063e 0x1f1463ec1411079) (w 0x1fb263fc1cd114e 0x148c2ce4c81915a 0x289613c8a249907 0x2272642c1ff05f5)) (q (w 0x158a0cec2df033a 0x80417d4c87844e 0x27ce09789f29913 0x1162645c3a30df5) (w 0x220c2ca45d18ba2 0x15b42bc80b49107 0x323623a8452816b 0x2d2169c2d105a5))) (q (q (w 0x255c36c853f0a52 0x13dc325864d10c6 0x15be1d2856e816b 0x1972647c6090da1) (w 0x15f2648c47708ea 0x3232647c23d191e 0x151454a4c8d88ee 0x15b42bc8b6e9927)) (q (w 0x325e27e865c992b 0x7240e580170291 0x9f413985c89933 0x14fc2c685b09937) (w 0x13dc0a084dc8b1b 0x327e27b880a993b 0x1442650ca9f0a79 0x11a42504ca38d62)))))) (q (q (q (q (q (w 0x26f423d8754994b 0xa40594ca7857a 0x148c6518a589953 0x32b61f9844c9957) (w 0x1cd2657c1f516a5 0x32c603a87130202 0x245c659c56b1699 0xb14176864916ca)) (q (w 0x14bc40687cf0fc2 0x32de07b8734996b 0x1f8465a8cb98eaa 0x32d63f087b91306) (w 0x32ee2b4897307bd 0xbb432388790559 0x203c10a82c5197b 0xe843324cbf8f72))) (q (q (w 0x1d54661c47b1983 0x1f844c18cbe998b 0x315a65fc7cf0f72 0x18ec467873504ee) (w 0x32c407980b1055a 0x8543f082c5197e 0x32d43e787b9101e 0x16d42868458996b)) (q (w 0x32fe37b89d08a1b 0x298e48b893114c5 0x14bc5b28cb31019 0x32ce65a803b149e) (w 0x1d52663c51716a5 0x1f3c6598cc9859e 0x160414e85a29967 0x32961d68ca49997)))) (q (q (q (w 0x330e1588cc31009 0xb3c666c2150b95 0x203c65a803b0eaa 0x32ce3e787b91966) (w 0x203c10a803b0b95 0x333e5d284ac996b 0x1ee439a82771979 0x1f841628cb30412)) (q (w 0x9dc12c4cbd8f9e 0xab431d88cf0e6a 0x32f465880f30162 0xb1465982090f72) (w 0x17ea31dc7cf0fc2 0xbe40fd81f70482 0x2841164cb185f6 0x18ec6598cb10486))) (q (q (w 0x32c623584568c77 0x1992128c56b04a1 0xa7417c4cb388d6 0x33460f58ab0997b) (w 0x22b2669c2130b95 0x221c4564cd583d6 0x335e1628506910f 0x1a7425a838d09c1)) (q (w 0x216412d80150b8a 0x63410a82130c4a 0x221c59a8c5f0c8e 0x5041628ae7115a) (w 0x14243bc87f31306 0xe363dc8a1f03d6 0x20340f5898319ad 0x1e843dc87e1071a))))) (q (q (q (q (w 0x1c4a1c6c7cf0c76 0x120c4f741e583ca 0x221e25a84dc8c4b 0x4e43624a1f8d3a) (w 0x2cd60c2818d027e 0x291431f8cc9055d 0x1c40f286c498bf 0x13c06e88c10022)) (q (w 0x1de440387f301e6 0x335e11c85b283cb 0x314a01fc18f007d 0x172c104875508e6) (w 0x12d42704cd98f9e 0x326c362869f0032 0x3cc058825b04fa 0x2c40f24cdb80c2))) (q (q (w 0x3364136880304b6 0x336c0e681dd05fa 0x2cd4406852d1016 0xabc0c7818d030a) (w 0x18fc488862f139e 0x29142db88e30b96 0x15143bc88070fe6 0x18ec3d0838d1022)) (q (w 0x7320f2c7cf0f72 0x79c54f4cd980c2 0x33764b1897099b7 0x3cc17e80b111e5) (w 0x73c0e4806103ba 0xe3401d81e491e7 0x1b14023851483cb 0x2c42fc8259026a)))) (q (q (q (w 0x4fc09c80f30b82 0x229c0e480610282 0x16dc35789110c5e 0x79266fc18f148a) (w 0x287a0f2c7cf1992 0x287e36285c509f6 0x7341ca853b09bd 0x172c50f806d0646)) (q (w 0x18bc479818d030a 0x334c47488cb10fa 0x142401d8a590b6e 0x15143bc88070fe6) (w 0x18fc15743238282 0x189e0c788f30c4e 0x2034313803b0c29 0x317a191c1410646))) (q (q (w 0x202c296880d031e 0x27bc25643238646 0xc8e01d83228c2b 0x14b44058141166d) (w 0x296466f88e9101a 0x15143bc88070fe6 0x17ec10087130076 0x774136829d053e)) (w 0xb3416482fb05f2 0x1ee40f28323057a 0xe343e7863b0f42 0x3cb)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,11677712430),(14,127242025229758921382625287),(15,7674746351356946292876),(17,1035923583082487945),(18,936858133631975564),(25,9187577560622870315190),(28,693282995252667918627511648273),(29,1581151),(31,3948026603128125538351),(32,954875282531164297),(42,3166841946425577600608726120165309177506439174),(43,183624952004622),(51,82209907429036952849022983),(57,6494042137350181625991),(63,1094498417932353582),(83,1099011914909573335),(85,15101264077),(89,1094477526070509718),(90,53337727764906213110536970377770631202),(114,940939013525358918276846411805),(117,869296994879168658),(126,79171347030045),(133,80273610948643),(138,91819019944070),(139,94018043199622),(140,98416089710726),(141,124804368777350),(144,14905419600110310195234),(145,1094477526137757862),(146,95117554827398),(147,99515601338502),(154,194621209362531),(163,88859922021831174867181574),(164,10847144912192706764806),(166,788223404620783751),(172,423374103060561962),(173,69520355895311878990446726),(174,55919534564749182701256838),(176,3837283091039864094752),(179,517290344560659511102323449399971143950370),(180,1040449725516931207),(182,130870057148278909912268808),(184,833262149740863630),(191,15638143161),(200,136354543091917),(202,2028384577127457100133599765872650),(203,10994736874783114616842),(204,10994736881380184383498),(206,8965986917367544127627),(210,837765199746654346),(211,1053937981860438154),(212,1053944578930204810),(232,58337570707452373950128295),(236,828762948495392911),(241,117269494144196338226946082),(242,1094492369678942294),(268,36272091640008663909163026),(269,11289920815357093109778),(277,1094477525801844870),(278,837769598330101906),(279,1089971177462849682),(280,1089973376486105234),(287,127243722429311588778786836),(296,1666466566462398514),(303,465521978879489530049099808910),(344,1835103),(361,15089887047995372142626),(387,14794739153262386675778),(397,1121530462130938039),(405,119311374540934),(406,8486475169636828758150),(412,1117015867454554311),(413,1049465171511795922),(414,13356179593),(420,128104380047494),(426,12175328519691929477130),(428,1013422079767593006),(431,2434178864865468816020628893401122),(435,63144820470468388544544095762658066466),(441,13423141001),(444,6494028612805793497224),(447,1612355193965133894),(454,963875885857292374),(475,8929251051358054056050),(479,284756435538809090376894529542),(483,517970588104065111),(484,12470404365078758055954),(485,12470512451469814947858),(486,12470512453668838203410),(489,972895731307430035),(496,8929215044004330766538),(518,69521647212432485109850214),(549,68915892971992665942253714),(551,118207567044679),(553,14942313105852063088706),(560,12885680192),(578,15034196186),(579,31435650401717404901310481),(582,8486515702034347999432),(583,6510313560),(601,194620672491619),(602,194621209395299),(603,16242262243),(605,15705358563),(606,16242229475),(607,1859759),(615,15906472108),(619,13577290083641479004199),(627,423374103127719968),(640,13282196222757367775272),(642,128108541313192),(643,32341164021669329658839087),(645,108203325458526339015991366),(646,940939005888312295069405642795),(651,3022942),(652,1089990971021205705),(653,12952510513),(661,837771247731761298),(675,8966176069101918019757),(679,13651113095330339184727),(681,1860050425496617010),(685,134704335896755),(695,202317119627341),(702,13724918087124272185396),(705,1121515068766748853),(706,75264561531095612518727847),(707,136355885252788),(710,114861530212022954393804848),(718,13355929156955920621615),(722,1121523865061097589),(725,136355885293753),(731,3539038),(732,14351864145614343323654),(733,481935743032721456),(734,14499438098204019736582),(735,14647012050793696149510),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,51681073520690),(742,1204366),(743,3023169),(744,28413151371721600211050538),(745,3547451),(746,240188780772721979183956623392),(747,14647165183078376472610),(748,3252489),(750,128657222615135),(751,3481873),(752,3514641),(754,136355885326525),(755,12618090910408166268950),(756,3514649),(757,3547417),(759,3514653),(760,3547421),(762,126034796609696959604080660),(763,614054529363309102598229131288),(764,3187043),(765,963869287847886934),(766,3186983),(767,1121530462131069129),(768,3186987),(769,1121523865060548665),(770,75264561531095614666473672),(771,3350823),(772,15089887047994768236578),(773,14647165200672710262850),(775,1094495120471548054),(777,133605831188693),(778,1121521666642018508),(779,28412708573288342992797710),(780,3837283081693209870350),(783,16711983320),(784,3285347),(785,3350841),(786,9187505493132288155865),(788,136905573990457),(789,31435871654542306642878486),(791,3547447),(792,64684652643872754857623598),(794,3350845),(795,117657408626704),(796,95667175825457),(799,3416379),(800,11806208971389616259097),(801,80273610948675),(802,1035908187906162790),(808,3547457),(809,1089951383434608754),(810,2028448957264014187361744988487686),(811,80273610948636),(812,1116972981198831736),(813,916177787583101432530488442964),(814,15052993570294320398402),(815,454634856505791657618867499522093308493890),(817,136902151209143),(818,436900847076114464),(821,58829979648014),(822,3514703),(823,3187027),(825,3813882065134531191873953667642952998516703266),(826,1026944424595849416),(827,24696913997),(828,1058466873409683661),(829,1094480825008169104),(830,3514711),(832,3948026620722459328572),(833,1163287),(835,3514715),(836,1053922586415644778),(838,51681073520682),(839,299612622926008835875686055961),(840,127008090284167),(841,297140974714950986839901093940),(843,911191878703055571515830378599),(844,1094493471136735379),(845,12322906983029065572432),(848,8634112159971199967296),(849,4280068013498871275549),(850,7084297404314104045593),(851,13356541721272637874250),(852,36271648796553706417479720),(854,3383659),(855,3416427),(856,3481963),(857,1094493471136465043),(858,2842959),(862,13651108582383788974135),(863,990912328639324365),(864,53332622934048),(865,837768498281513018),(866,16616688732438838669006218255830958086),(867,3416435),(868,3449203),(871,106389936675054051826204704),(873,837771247530205330),(876,1693419988130259032),(877,9003105606939157643476),(879,1117026313418997970),(881,824256598411174023),(882,11745280135),(884,109413756493959),(885,1026919683100868776),(887,32644576221327636767703069),(889,247615514018863101733507317766),(890,3579064711052293357600),(891,15101296721),(892,53332421574688),(893,58830180974640),(894,10884029409635961733186),(895,15101198429),(899,544992186069614648),(900,1089990971155439762),(916,80273610948632),(932,119858445148206),(933,1855549574715605080),(947,36574249190831991095230496),(948,2028466291749516060052333485178886),(950,819735405792378934),(952,837749804301860922),(954,136903694680169),(955,11806208973589243494429),(957,51683221266514),(959,981864992377716826),(961,1008886590141939808),(963,119858982019126),(965,2842718),(967,58830046847058),(969,15101263953),(971,8486331036855090684078),(973,1072111691360620170398830813226),(977,134705812611288),(979,123709756735701),(980,1094498968963268755),(981,1121523315305357481),(982,9187568541327712329912),(984,1121502422705299632),(1012,864790096045736000),(1060,1094495120471548102),(1061,1008901983707070513),(1062,105564794388529),(1063,183624952004678),(1064,196819561537603),(1065,196819561537571),(1066,1026940026280878283),(1067,193520556802080),(1068,3383655),(1069,1117019166458323040),(1070,1117019166458298457),(1071,1035894441795919961),(1072,423374103127654432),(1073,3449209),(1074,36573806468974221797482528),(1075,12953493680),(1076,1441187618644762641),(1077,3383599),(1078,3383390),(1079,15101239504),(1080,544999332895195192),(1081,8929061901822569136274),(1082,436900846807679008),(1083,36573843430029008950460454),(1084,3383611),(1085,1035907085978312785),(1086,3481959),(1087,4243233078744483151910),(1088,69519986937908557633470598),(1089,544999333566332984),(1090,544999333499224152),(1091,108211921663782136115421222),(1092,4464580488031405129753),(1093,123159664599129),(1094,100615380738099),(1095,3023183),(1096,8633945524040772264110),(1097,57180913532976),(1098,11142297321521979711530),(1099,1035894441594331193),(1100,3947963552182848315406),(1101,968374537145409671),(1102,1094478076094898346),(1103,1441187618644942880),(1104,3506270),(1105,1089998115900416135),(1106,12986944728738331623453),(1107,11142315338119512449038),(1108,13577348622738778431536),(1109,8539496118570289373311757392994342),(1110,1441187618846343216),(1111,8633923006042501169326),(1112,1711434386102509621),(1113,1657391190573965353),(1114,1035943925054292115),(1115,118211527385238),(1116,4464594007628595003440),(1117,1040450275608158358),(1118,2629726),(1119,1508732266602610702),(1120,963850593868234838),(1121,69293514628531661270652851772896010322),(1122,3514721),(1123,118211594494102),(1124,29319808793399880902377504),(1125,3481935),(1126,463922444504793102),(1127,3449143),(1128,1896046233139855382),(1129,3121473),(1130,16242155731),(1131,3121499),(1132,864771402066083904),(1133,103916332548273),(1134,106115355836596),(1135,544992735825428536),(1136,2028448957264014187371642338213922),(1137,3440734),(1138,15906513089),(1139,14631485535),(1140,3481903),(1141,1445681871819423758),(1142,118207634554904),(1143,7674746360701251584139),(1144,32946327961798488759795746),(1146,125903880405126),(1147,7822338331537795268742),(1148,208922041221180),(1149,14362394719),(1150,36574286084320138514333728),(1151,19647073926779507122053142),(1152,172635338539067),(1153,3449175),(1154,3383639),(1155,3088727),(1156,8486326530506415587462),(1157,1117026313418776754),(1158,1504258906900848714),(1159,3800452647788931833870),(1160,3547439),(1161,15369683039),(1162,9150548936445525671993),(1163,3416445),(1164,16309330098),(1165,14315123807345938333762),(1166,1116994424628740273),(1167,12550455386),(1168,1116998823077920948),(1169,4464580491881910558745),(1170,136903694032953),(1171,170978085134386),(1172,1094498968359362743),(1173,3383631),(1174,123709823754443),(1175,29319919527920164481318926),(1176,3416411),(1177,1896072624640409638),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,423374102322216989),(1181,1035930175722233917),(1182,1089973372055986237),(1183,8929206021953145167936),(1184,136905572950073),(1185,128649974521917),(1186,1612355193964904486),(1187,106115490054193),(1188,824241204979908742),(1189,8634085096041432768608),(1190,16309330130),(1191,1035923583082487942),(1192,202317321011297),(1193,2028392006581302911773276692037642),(1194,16711983288),(1195,3481969),(1196,119861130461395),(1197,15034171485),(1198,15906513068),(1199,1414189110893436975),(1200,1414189110826229789),(1201,136351858475181),(1202,11806208971939372072977),(1203,14630527069),(1204,3039553),(1205,1715907196183052320),(1206,4280058992004488953888),(1207,8486484158686758821927),(1208,103916332589228),(1209,133605831123122),(1210,9187577553475574890696),(1211,963823652343128097),(1212,864787345521631296),(1213,9187568546823726858409),(1214,2028404384168011861222355525255174),(1215,123709823754385),(1216,105565666721856),(1217,963817603619823671),(1218,1666398390298755122),(1219,13651135613327402033207),(1220,123160000249952),(1221,96721961320616719938977824),(1222,136343804387383),(1223,292766415130542112),(1224,7121280983149728571559),(1225,9150422825756194070571),(1226,1612398074918617126),(1227,599232499111769452597506089134),(1228,599232499111764944048062873734),(1229,544998783139414076),(1230,981851245260513335),(1231,13208332681418425950255),(1232,481935741623328797),(1233,544998783139381304),(1234,1657381843986931729),(1235,1693419987257720888),(1236,1666466560019808306),(1237,1121515066820534441),(1238,1414193508939948087),(1239,3984978645767349035055),(1240,837748699420827695),(1241,1035945574924869696),(1242,35063091943349597854195741),(1243,111829918476942290041921591),(1244,8006823787225169404044),(1245,1040450275608289415),(1246,208914390679612),(1247,1914089222441615402),(1248,481917598875918350),(1249,1035928531287302278),(1250,9150449786876590481433),(1251,1035946125889290383),(1252,1035946125889290374),(1253,12953518129),(1254,869297544769167533),(1255,3449191),(1256,202317320814640),(1257,8412728729038447386824),(1258,1058469622188753101),(1259,105557411733563),(1260,118211594215559),(1261,8412710711340798976150),(1262,981864992377716831),(1263,120409409241152),(1264,202326044966960),(1265,436900847076180000),(1266,15369715807),(1267,9187568547375831818456),(1268,1053963273782313164),(1269,1026944424662982860),(1270,3984920108318981578781),(1271,1121521666642092236),(1272,14831837208),(1273,136352328261805),(1274,68916926151810173283926151),(1275,1090000867967975594),(1276,106115020210320),(1277,199018786078794),(1278,1026944424931451080),(1279,118761685434515),(1280,13872496542762007986201),(1281,13872496542212252172313),(1282,136354072559711),(1283,124806851911818),(1284,1062978719843696715),(1285,869295345343209638),(1286,1116998822943703220),(1287,92918531571846),(1288,1121529363693240532),(1289,8080628779569395155078),(1290,14630510616),(1291,1441187618913378336),(1292,963850593868234847),(1293,106115490046121),(1294,12953518253),(1296,58830852178000),(1297,15101296841),(1298,4464535439940503601184),(1299,8597052034243683008656),(1300,119861331779735),(1301,1121520016703504534),(1302,1441187618644819997),(1303,9187568538578664751284),(1304,15101296729),(1305,134702725243050),(1306,1099011914909311159),(1307,1657384043413250121),(1308,1228939),(1309,202317388120161),(1310,73450729886136926427553966),(1311,106115221495953),(1312,1035925232752582790),(1313,128108541313191),(1314,3407966),(1315,436900846807285789),(1316,51683221266506),(1317,1441187618846343200),(1318,58830181072956),(1319,3121246),(1320,63778922938460),(1321,1441187618846277664),(1322,123709554401361),(1323,8929070911221921120426),(1324,3473502),(1325,172627285393437),(1326,1950094376537686045),(1327,7121276478999942758446),(1328,51681006338090),(1329,126039482614137331198419004),(1330,102816753819818),(1331,423369154989801494),(1332,1950088878576943126),(1333,4464535452035131523097),(1334,11585654290203432943675),(1335,486440442977017885),(1336,118761685926023),(1337,1035946675981140168),(1338,3468280652271989293085),(1339,950360688727310483),(1340,75264635318071910108684488),(1341,1121520017039089872),(1342,8486331036855090659496),(1343,9187514500331140169928),(1344,9187568545176003158217),(1345,75264561540083570320007348),(1346,14631256199),(1347,981886985026322576),(1348,1228815),(1349,145657470096019569166547312004427082432546),(1350,1121523863249158325),(1351,101167352135827),(1352,133603012305043),(1353,9187573047126564462797),(1354,8929061902373466046630),(1355,522480785271013458),(1356,14020647011079904788537),(1357,2028466291749552949036331521163270),(1358,1666466560019808338),(1359,36574323072387726801436706),(1360,10067517575),(1361,972895730300936330),(1362,73148646153823890047664332),(1363,15200986377992186560592),(1364,869295894830579856),(1365,12953518141),(1366,2150183023526277184971203076702218),(1367,202317321011280),(1368,423374103060545568),(1369,3837283091039662768160),(1370,1116992769656299574),(1371,118211594076231),(1372,118211594018951),(1373,118761684885575),(1374,1117010367546597430),(1375,208914994782300),(1376,9150404751430072582169),(1377,1558361475855908955),(1378,12619077197077225750535),(1379,1504253958830006342),(1380,8296332500252484392701897606357010),(1381,1860038328519802894),(1382,819708462119526429),(1383,1630361895557636173),(1384,2434149150677748454006948261855266),(1385,1040432131183132807),(1386,819690869933482013),(1387,136355885252797),(1388,1040450275608019079),(1389,1089975025887764626),(1390,8412683688093364576391),(1391,1855518784363036704),(1392,8929282601297611768013),(1393,1558304301251264603),(1394,15101141085),(1395,423374103060611120),(1396,1711427238203187229),(1397,36574027906474746008993826),(1398,208912377151517),(1399,176478797561904),(1400,1441218405574549536),(1401,14020966698481915174944),(1402,292766414593671200),(1403,11806208973589042167833),(1404,819754099772031030),(1405,100059920703542),(1406,133605831155925),(1407,1094478076094881962),(1408,102816552108086),(1409,1121529913046163637),(1410,118761685434503),(1411,117659959222411),(1412,1950085030084952078),(1413,73148055835491134084399250),(1414,8265109701964690702432),(1415,98416425255046),(1416,8966135548799832473746),(1417,1711431637256339501),(1418,15369437304),(1419,136905574121561),(1420,8486488680432355401862),(1421,1094498968963571890),(1422,1094498968963571893),(1423,3367548648892260790728930442054176270729756678),(1424,73450582456316567458594962),(1425,3947963555482121273361),(1426,14429569159),(1427,1878064824006098994),(1428,11142297321521979711502),(1429,15906611372),(1430,423364756406353958),(1431,11437499272096421175334),(1432,29922832695026112912244742),(1433,128107534688406),(1434,2028404386284037923464322595741730),(1435,1360113478899384337),(1436,599232499111764944048062873743),(1437,1693419988063158328),(1438,100615448510550),(1439,101167352037514),(1440,8486511180284925698087),(1441,69520355908824327475577006),(1442,1414162722278776874),(1443,12349530259),(1444,109412029912708484048576559),(1445,1089990964712218714),(1446,208914994782268),(1447,12322888963682485272590),(1448,12282282131),(1449,202317119225873),(1450,423364206314962958),(1451,123154966773841),(1452,123157852766304),(1453,123151745294397),(1454,123154295685178),(1455,968389380887666823),(1456,810742502202171450),(1457,8966086009753686917258),(1458,134156727500975),(1459,3984978656764545687581),(1460,136345952133148),(1461,75264598406562216347639958),(1462,1008908577354244154),(1463,282281160255261575416230772770),(1464,12322906978081263190086),(1465,70729023469513376548593806),(1466,8966153565944704819334),(1467,96217066496016),(1468,15033810990),(1469,9187505475537685807239),(1470,968374534997680271),(1471,73147945028910505876668559),(1472,14429905038),(1473,1089999760805240938),(1474,1089950282781990928),(1475,1013431426824732884),(1476,123709689626836),(1477,1022435877099028680),(1478,8486321992267675230262),(1479,815248851011436688),(1480,6715263390865646919705),(1481,819734300642893839),(1482,106115422945461),(1483,247615514129579596624601300998),(1484,15101198425),(1485,14832845001),(1486,15101280457),(1487,136902151110825),(1488,15100256345),(1489,15100223569),(1490,1026944424327389329),(1491,1121530463070388391),(1492,1657391190574424112),(1493,1896078671618916402),(1494,8633918501343362138284),(1495,1121502422369714342),(1496,3579091724402445123609),(1497,1116994968142667834),(1498,9150242661980829327447),(1499,1020099165771721894073051971618),(1500,828762946549137542),(1501,136354474958935),(1502,106115154444457),(1503,14295900304),(1504,14698209414),(1505,136354475982937),(1506,9039773892012980691111),(1507,1053965465221275735),(1508,8965946382771740352687),(1509,118210050842758),(1510,7121262966551994310710),(1511,1026944424528707788),(1512,564568667813847565138505597096),(1513,8412728729038447386839),(1514,995414826875084854),(1515,990912328639283375),(1516,9150688559029829476539),(1517,1117026313418735794),(1518,73146875099735434166681735),(1519,4280058992004220321821),(1520,129204830519342),(1521,13208386729564038815782),(1522,79171347423260),(1523,75264635309063060177035447),(1524,1612345848116207654),(1525,119860794843274),(1526,554661819116119851386259595296),(1527,9039994569494434865302),(1528,599232499111751435999570624679),(1529,851281496925184150),(1530,101167351849095),(1531,9187577528183787217063),(1532,864744459064320025),(1533,15100256337),(1534,1013428677710078096),(1535,12952510521),(1536,1099011915244781735),(1537,73146875104243433854083241),(1538,828762948495360138),(1539,11745280145),(1540,14020070494802264154141),(1541,1117025763930816617),(1542,1117021365884239977),(1543,69520060747404500412448832),(1544,1116991675178483832),(1545,7121276479000144109688),(1546,1558304301251256402),(1547,7707615266241616572059408075653154),(1548,940871003257457556479508021282),(1549,1089988765688963158),(1550,164713282643592123120496281013406914592793),(1551,9150679559526753444023),(1552,614091710362990689268201234599),(1553,1657391190238429201),(1554,269896318995094613247018680337),(1555,122105197404640455812202525),(1556,136355684065397),(1557,9150675030637351862389),(1558,124806650757288),(1559,69823878640316744065187990),(1560,68915413320611904489603206),(1561,133050571571281),(1562,136354072559709),(1563,133055537627229),(1564,1116992770998689846),(1565,13208413755560050876486),(1566,616568195199830857885591208136),(1567,1693419988130259000),(1568,1094495120471548039),(1569,1094498968963571829),(1570,1094477526137757831),(1571,68915671629080378624761991),(1572,2028448957264014187378789700739106),(1573,202317320552465),(1574,103367622207080622914215958),(1575,136903225057464),(1576,481935741690445841),(1577,8965919312239735300156),(1578,62476170260688123431504759353724174370),(1579,11437499272096421175318),(1580,14497218655),(1581,136904298914000),(1582,100615448510488),(1584,98967590600728),(1585,1053941280395296874),(1586,8412526040113959207050),(1587,73449364818067722708861100),(1588,1008926170479853643),(1589,8265123210014256840797),(1590,1008905284121591904),(1591,564555065922452710034360025104),(1592,1035926881885814886),(1593,1117021357562339383),(1594,9150620988537844391975),(1595,1094495120404390089),(1596,11437247068317056942099),(1597,827014676889007141744320053262),(1598,8634112112688173015079),(1599,747786514375139103323181146126),(1600,96722699510146236577939504),(1601,1630361895557357615),(1602,106115489980561),(1603,1099011913835569335),(1604,106115489964177),(1605,58830180712465),(1606,14942313113000029519938),(1607,2434178864865468816027776591470626),(1608,15052993577442286829634),(1609,6863017558368784269427),(1610,299616854350871959857212489762),(1611,123314898185690955624579138),(1612,747804643539490373091471999016),(1613,123617129618052973334986786),(1614,13208413748962376736815),(1615,1035945570160418902),(1616,7464226350998239284861906045960226),(1617,1914089222441812010),(1618,12986944728738532950033),(1619,14020489370250546782294),(1620,8965959893568541810823),(1621,58830449524778),(1622,1117012018962522312),(1623,202317119365137),(1624,12765583799854018740253),(1625,3579091738697773875229),(1626,73147908162390623867330615),(1627,963817603619627037),(1628,117653516066849),(1629,8966135553199758000274),(1630,136902151209141),(1631,1657448372695294000),(1632,436900847075721233),(1633,8265105162623284125713),(1634,7895643364394361159697),(1635,57180913270801),(1636,117653516034107),(1637,1121529912375124149),(1638,517965638221127735),(1639,1026944424595849361),(1640,423374103060537376),(1642,1441187618846343215),(1643,1711418439962632243),(1644,1360165705768886310),(1645,299616854609000257957973581858),(1646,1116996623920472246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c0f28cb50f71 0x7963e78cc9071a 0x722164c1eb05d5 0x15c42a8432383d6) (w 0xe3634e81210966 0xbea2b8c1850391 0xccc280462783ba 0x14b425b84f28a03)) (q (w 0x23ce27a8b168c77 0x29f250fc18f0555 0x33443d04b178442 0xe7c2918bec98bf) (w 0x2014158852f101a 0x1f3c1588c5f0f9e 0x32aa4bbc80512ee 0x25dc3f04bed8962))) (q (q (w 0x2e9c122858492ef 0x32d62588554848b 0x224a664c1eb10c1 0x191c4c5489389ee) (w 0x1f843e782c510da 0x90c12382649317 0x337e0a58a9499a7 0x20422e7c5cf1751)) (q (w 0x173c529498b9316 0x301c06188fa8b9f 0x148c2e781f50e26 0x14c4297880b101a) (w 0x173e3e787e103ca 0xdfc09d8b990169 0xe641c48385039a 0x14b440584f702c2)))) (q (q (q (w 0x191c406886b10b2 0x7ac57a8a53031e 0x20444c585cf0f42 0x25dc3e78779100e) (w 0x27b43aa40b58fc2 0x14bc406834f0a46 0xebc4f784a882c3 0x200c0b08c5e870b)) (q (w 0x12b20b0c7e10f9e 0x1e9a1c4c4ab0c4a 0xe241d78ba513de 0x2ac43f045cf8e26) (w 0xebc4f746258f9e 0xe161c284aa8f4f 0x189447dc1f50b9d 0x25dc3f0880902c2))) (q (q (w 0xe641c44161816a 0x2024297880d13a2 0x2b4107823e8713 0x16fc01e82810af6) (w 0x19842ec85d70c16 0x13641b6839106aa 0x150427c84fb0286 0x32bc0e680830102)) (q (w 0x192c16280690746 0x255c323892b10d6 0x173c529864d0bbe 0x202c57a818d030a) (w 0x201c3f9880d0a5a 0x1e8422887791012 0x294c32689570712 0x63c57a403d91ce))))) (q (q (q (q (w 0x255c1c487a1007a 0x23ec4738a530c9a 0x202405a816111ce 0xf64bb87e10f9e) (w 0xf601e8cb90fc1 0x1282040c56d0ec5 0xc0c20540ad8742 0xc7c4cf40b585fe)) (q (w 0x127c21387228287 0x2f9436740ad815a 0x2b6056847b0eca 0x1cb20b0c4290e61) (w 0x1cc211fc98d1582 0x31921aac98d138a 0x253441b436d8016 0xe4641b83b68713))) (q (q (w 0x1c521dbc0690e1d 0x7ac2dd457b88d2 0x1fd43c787fc8b7f 0x22fc5a745cf8606) (w 0x8242e545d78282 0x177e0a88a948bb3 0x182e26484c50b25 0xbc409b826d04d1)) (q (w 0xd8c22c4625839a 0x119c52286651262 0x1986235876288cf 0x31ba367c2d31921) (w 0x1d9245fc007001a 0x264c42248fb85aa 0x25de19986929257 0x150a4c5c1eb1449)))) (q (q (q (w 0x55c08d498d95d6 0xefc22b49938976 0x5045f443bf88b2 0x2b0618f84e0938b) (w 0x2bd657c82791821 0x2c003800d0cad 0x8541e0855497d3 0x317e07f8a748aab)) (q (w 0x20543be87f511c1 0x8e0b980228efb 0x157c2b080a50a55 0x16062c085a082e7) (w 0xdb232ac3bd0ca9 0x5045f14c658366 0x32e6662871298df 0x1d92662c6eb1975))) (q (q (w 0x33863ef884512c2 0x1c5c5ab80691131 0x2e3e0958b8e99c7 0x2332672c47b10ad) (w 0x2336402882516ae 0x3312673c2df1911 0x1dfa662c00d185a 0x33a6006800b000e)) (q (w 0x33a2675c39f10e9 0x10ec3ef4ce9902e 0x1c8c21d870099db 0xe8624f84a10742) (w 0x1c0a45fc71b117d 0x3f607e87250206 0x33be63080f917d1 0x1d92676cced0e5d)))))) (q (q (q (q (q (w 0x33943924cf188f6 0x33ce1018b9e99cb 0x5bc0bd81231505 0x1cfa67ac2970256) (w 0x1a438a4cf78852 0x33e40f681cc99f3 0x11a42474cfb8e2a 0x40c234873699fb)) (q (w 0x268c1c8457b8af6 0x318407c875c99ff 0x334c54a4cef99de 0x204460d85b29a03) (w 0x341658a86ea9a07 0x164a17ac20105e9 0x238c4318a510a6a 0x342616f85469a0f))) (q (q (w 0x2722685c0270165 0x3436134841b0062 0x33aa278c4f10835 0x1bac6334d0f9786) (w 0xfec2b24d118526 0x5d42ad85a087f7 0x5d613382691a1a 0x10c19e83470831)) (q (w 0x4ac6108a0a867b 0x30861498c668ab7 0xa6460f84ed0975 0x319e11382670166) (w 0x2fb267fccff1821 0x211c42088451256 0x21cc01889989257 0x4ac2ef4bed916a)))) (q (q (q (w 0x1c342918b488bbf 0x28ba5a4c71f0e42 0x2a0c282830b068a 0x87614c8a7d043a) (w 0x1c8c43d8b850db1 0x2c0038c3090f7 0x105c19c841a945f 0x30c645d82688673)) (q (w 0x12725b6cb6d0fa1 0x341e45088c51a0e 0x344e2a384bb183d 0x13cc01784110655) (w 0x9a45d785a10ab2 0xcae0a887ab0a06 0xe320ddc1bb040d 0x47c45882110a46))) (q (q (w 0x13fc6468633051e 0x1b9c363859309fa 0x21b45228d070daa 0x1d0c3a2856d1346) (w 0x1cec39387330e5e 0x8464c68540823f 0xa3e5c7824b0f61 0x10466788cc10e45)) (q (w 0x2a522acc1ed198d 0x29f2319c9550b0a 0x13dc4d247b18486 0x80c58b82e0931b) (w 0x269617c82fd143a 0x2c5e53e8bf11529 0x2fc6386803f0e3d 0x1adc15e89471751))))) (q (q (q (q (w 0x20bc291886d007e 0x34143758c630d86 0x70453e82090442 0x1f7c01f8844928f) (w 0x2e0e2918b829983 0x20fc41e856d1699 0x121e0f68486969b 0x2942663c20317d1)) (q (w 0x13b45ed4d078a46 0x14b411381231122 0x1a2c0568cb89a2b 0x1d745f440ad90da) (w 0x21d41d6887a97d3 0x1d521d6c86d0daa 0x109c43dc7131986 0x330e2c48497075a))) (q (q (w 0x331a17ac2df05e9 0xbe417e82dd05be 0xc0734cc78eba 0x343413483d7129e) (w 0x200a68bca91018e 0x1f3c407875501ca 0x2f9623d8be49a33 0x2da268dc9e310ea)) (q (w 0x3f468d83a108f6 0x2aa21d0c86d0d16 0x26f2195c1c10656 0x2f1c4064d1d859e) (w 0x2f0c0638c30978f 0xcac68d8c31883a 0x33aa195c0fd092e 0x5d468b4d1f81fa)))) (q (q (q (w 0x10a46724175818e 0x3f44368cb90d16 0x1cbc21487ce9973 0x5d465c8d1e99cb) (w 0x9a20bac1c10656 0x8840638d171322 0x5d41d0432b9686 0x26460e0853282eb)) (q (w 0x32e639284290ea9 0x692056c0fd0159 0x10a439b41a580a2 0x2e3c12182f69a2f) (w 0x1c02690c6331686 0x21744ab843b131a 0x34841d68a590822 0x5d424b81c10a5a))) (q (q (w 0xa3c2d0441181fa 0x121c3814d239506 0x13a454a4487948e 0x121c20e85a3051e) (w 0x3f40e08d2309ea 0x30c468f428f82ea 0x2d22147c497051e 0x21744ab86b1131a)) (q (w 0x34841d6892b14b2 0x5d407e8411051e 0x123a0bac4970382 0xeb624b828f92b6) (w 0x334c1258c011685 0xbf410082e10442 0x10460ba81c105f2 0x121e5dc8157167d))))))) (q (q (q (q (q (q (w 0x22125a4c0c31541 0x13a42d04c318ada 0x90c669824b1686 0x198c17e820105c2) (w 0x196423d899a89d3 0x1d92690c6530cae 0x278c07c87631336 0x125c4ad8bc3023e)) (q (w 0x31c2698d2101c2 0xb841218bf31686 0xbe417e82bd0402 0x13a45a38b49049a) (w 0x70417281750822 0x195c1678d20823f 0x2df45c041758ee2 0x13a65e18d1e8823))) (q (q (w 0x47c5a1c2990159 0xce427783fa97e7 0x157427943398836 0x1ee027807a87f7) (w 0x1ec0028b6302d1 0x2fcc06380f3009e 0x253c5a84bf38382 0x13c073494f800a)) (q (w 0x2ae2690c0f31a3f 0x13c073894907ae 0x253c05680c701e6 0xa5c14c81c117e6) (w 0x4946884bf3823e 0x374692c8f5052e 0xeb2693cb4901c2 0x34ae24b8d299786)))) (q (q (q (w 0x47c14c8bf31a4e 0x22c1a180429a5b 0xce45a84343810e 0x104411483db0d32) (w 0xa6424b8d2d018e 0x196219ccbf3023e 0x33a2696c6450e0e 0xd0c1008cef0df2)) (q (w 0x2f0c696806f009a 0x349c19c894f0822 0x125c0e08bf31692 0xa5c14c829304da) (w 0x268c32c4339823e 0x1ec07946f98ca6 0x228c2748bf3818e 0x47c14c84970382))) (q (q (w 0x2ce407944e98672 0x34be063894f1673 0xa640e084e9015a 0x13a619c811f052e) (w 0x125c5e180dd0759 0x33fa1d6c11f0532 0x1bc02683430402 0x2d245e183ad02ea)) (q (w 0x125c149829709d2 0x47c13682990672 0x10741cf892e823f 0x28c20d8417062e) (w 0x3cc06e806112b6 0x13a408f80c70822 0x1a4391411f892e 0xce6034872082eb))))) (q (q (q (q (w 0x21320c0c1810691 0x20bc20643498382 0x103624a8b4e875b 0x32c2274c49316e1) (w 0x4ac4bd492f8916 0x122e2458ca492f7 0x2b42540c30d1501 0xfcc5fe4ad1898a)) (q (w 0x6560878194969f 0x32524a9c10f12a5 0x44459a4b718226 0x12462488c7a966b) (w 0x2a0a362c1110d89 0x4a45b94a838532 0x16164aa858496e7 0x152122c9550489))) (q (q (w 0x12e42af405581ea 0x2b8e2498ae297fb 0x2dc219fc33f1501 0xa4c0e84a818992) (w 0xefe24983be83a3 0x2292339c4950ce5 0x3ca452cbe919de 0xbf25b8c0db16fe)) (q (w 0x7040568d23144e 0x148c2b68a50815b 0x36c32c86890ca6 0x38c4ad8b4901be) (w 0x2c2434a27892e 0xbf416e8cf5043a 0x289c4aa8663168e 0x47c0e080ad05ea)))) (q (q (q (w 0x230421389e2944f 0x2d2406f80db0cb2 0x218c36c864496ff 0x115c62e8685185e) (w 0x109c2b683c101f2 0x2304329865711ea 0x37c06d891f0cb2 0x2d2424b895b16fe)) (q (w 0xbf467a821c8d0b 0x2b417a86850a5a 0x47c0e08a2701c6 0x311406f8bb8815b) (w 0x47c056821d9522 0x195c07c8728815b 0x289e5a180ac8d0b 0x33bc06f80db0249))) (q (q (w 0xa5c24b895b16fe 0x38c05682990526 0x2b65138b49023e 0x289e55c802b1615) (w 0x2b40638b71023d 0x55c06d8d249617 0xa6416f819d1a26 0x89c05982671842)) (q (w 0x47c05680c71616 0x47e5c78c02815b 0x69a585c4971a1d 0x80c5de4b438366) (w 0x2dfe54289c896e3 0x25225dec5d30559 0x3cc0278b4717ea 0x148c4134c03818e)))))) (q (q (q (q (q (w 0x164c57585b0985f 0xa14431891708fa 0x268c4718a451336 0x2d4a622c56d059e) (w 0x216c2c986dd12ae 0x322c38b4c5d9056 0x14b441381c11096 0x704425871718ba)) (q (w 0x309262ec82b0ada 0x150c2bc8577051a 0xa362c985990a7e 0x1b1e49886c71185) (w 0x1032461c069114d 0x26d439b488f911e 0x30962178700936b 0x2332447c88f16a5))) (q (q (w 0x233638b852d00d2 0x31ee0c781ed0e3d 0x325629185171751 0x121a62ec0ad18b9) (w 0x2f0c62e4ca5968e 0x2aa262ec0ad1052 0x1a8c3ac45df8bbe 0x2d744c488130782)) (q (w 0x20a42b68c5d1692 0x1a8e056882b100a 0x3184608842f1345 0x21bc2264c5d85be) (w 0x33fe1da8cb1895a 0x343e0c880e3173a 0x32543444d138d46 0x64467f4d238c8a)))) (q (q (q (w 0x202c64a880c99ff 0xbf408f8aa8992b 0x268a08fc1c11a26 0x34c623284a9083a) (w 0x266a699cb9d19fd 0x77417d82bd1a62 0x34d61ae89f69a63 0x274269bcd330d45)) (q (w 0x107421787410f26 0x15b452c887112ae 0x7044958d31192a 0x6cc22f89f69257) (w 0x1f3a0ddc2070376 0x117c28f4c959766 0xbec4b881b5037e 0x24ac67f8a230376))) (q (q (w 0x344c0e086a31a6e 0x47c14b826d097a 0x10bc60588de8377 0x6ec3a1880f108e) (w 0x1be208fc11f04da 0x228c07081bb976a 0x6fe0e085df04da 0x3740df80e11181)) (q (w 0x1c920dfcd331146 0x117e2178bb3136a 0x207c61a83c10ef5 0x268c2b6845e8bbf) (w 0x1be6239899a88bf 0x1d5222fc45f0bbd 0xaf440888030df2 0x344c0df811e9257))))) (q (q (q (q (w 0x1be4674411f8d46 0xb7466383911822 0x6fe17a82f9057a 0x20bc005800d1a45) (w 0x17ec631842f1172 0x32240ee8c611822 0x31742fd42f585f6 0x36c08b46f985be)) (q (w 0xbd426780df1a6a 0x32fa17ac6f91912 0x1b1c4ab81dd08ca 0x1b5c36e8c6305f6) (w 0x28041e0852d0df2 0x304467485fb05ea 0xa4c1c88c611856 0x2d240c881bf04da))) (q (q (w 0x47c67380e316e2 0x90c0ad41bf8d46 0x2dc45a481c1162e 0x56e08f82f9037e) (w 0xbd63e884730e9d 0x1bec4ab87fd0421 0x1a3408784cf94b2 0x2112363c99b05ea)) (q (w 0x14b43638c350b76 0x255c10846c7857a 0x1e444238a590df3 0xc541f286c70ffe) (w 0x8cc5ce8cb10732 0x6440ad82e10266 0xbf40db81dd037e 0x195a0adc6a305f2)))) (q (q (q (w 0x2ed40858643188a 0x230439486590ee2 0x56c07080dd0ca6 0x42e08f81bf1692) (w 0x30442fd842f10e1 0x34b20adcc611856 0x32240ad4643976a 0x1b1c22f892a8d8f)) (q (w 0x2dc4085826d0526 0xd0a22fc11f037e 0x6ec46046c7837a 0x6ee5a480e101ba) (w 0x1b9c2bc8aeb15d1 0xf94436887111be 0x1d8c18a842f08e6 0x203c42387dd103a))) (q (q (w 0x117c3ff87910e86 0x56c09881bb173a 0x6fc085826d0526 0x1a8c08f8b710322) (w 0x30c5fa80f28217 0xb7c16e8c10823f 0xb7c16e83908377 0x3408a8bae837f)) (q (w 0x33d468280070016 0xa644aa858905ba 0x5ec541445f836e 0xe1c2a1417b8256) (w 0x23a468c81cd0812 0x1b9c481863f1262 0x238c5228a590d6e 0x4dc0ee8bc110da)))))))) (q (q (q (q (q (q (q (w 0x13d413380b102ae 0x168466985a3083a 0xb841218a7d0496 0x5ec33181b708be) (w 0x42c0e0829905fa 0x179c18f88188217 0x6cc610417b8812 0x209a351c227113a)) (q (w 0x804466892b99c6 0x26d60ee8c6d0fa6 0x32641b183050df9 0x63c4e88c830a26) (w 0x20bc68843638a46 0x15dc1b18c630a5a 0x131427f84f709fa 0x21c44ab88e90d62))) (q (q (w 0x1b0c2178a5911be 0x93460885fb18c2 0x1bf6149826d0216 0x13fc27e83a711c1) (w 0xa3437d85790aee 0x2ecc38687db1402 0x1f7c3ea87cd0ede 0x1b5435b87cf0e5e)) (q (w 0x15dc1b1428d90da 0x182c27f84f709fa 0x1b5435b88df10e2 0x23a452286af10da) (w 0xe6437d4a8394b2 0x2f06541841d095a 0x210429184d71905 0x1adc0c78b2d1782)))) (q (q (q (w 0x135e52286af10da 0x1d0441e842f0e0d 0x2ea226bc4d7108a 0x202c4068bc18a46) (w 0x21b435b84d71022 0x22c42618b6e89af 0x2dbe2918c831166 0x1abc43686e70d6e)) (q (w 0x2cb408684d3148a 0x23a44538175031e 0xe9c2294c5d94b2 0x13fc27e81210422) (w 0x280446f85790aee 0x1ff43a08831085e 0x2114406871f0f1a 0x1adc12684d718ba))) (q (q (w 0xa36146886d0daa 0x1c743c483a30421 0x13dc2bc85770ff6 0x21b435b88df10e2) (w 0x1c04611873e98bb 0x1c4c611880a9933 0x1adc64c8c5d085e 0xe8c2064c5d90da)) (q (w 0x1c8c42081751933 0x317465fc81102eb 0x14b462eca591196 0x1bf40d58201051a) (w 0x1a8c4da81dd0a8a 0xbec17c826d0526 0x26d6056810b1436 0x28f250dcb6f104d))))) (q (q (q (q (w 0xfc3e94a3d9a2a 0x31443ed4cc7904e 0x1e343fe8bb698a3 0x1194628803f10da) (w 0x77467f832f1446 0x2dc45f88cc102be 0x5bc5058209198e 0x70408582f3147a)) (q (w 0x282e05689b5057a 0x2e742dd83991961 0x300453e4bb785ea 0x1b0c110824b19a6) (w 0x26d41798a3d036e 0x334a5f8c1c10216 0x3306110824b1802 0x251c3cd818f18c6))) (q (q (w 0x77415e8bf10b6e 0x7041798a3d1416 0x251e08589b5036e 0x13dc03483a3111d) (w 0x1f3c3ef870d0fb2 0x2d605a87f2911f 0xcbc51184651831 0x2d467f8cbf1417)) (q (w 0x1b9c481879b021e 0x21b447185b71196 0x2dc40af852d14b2 0x2c405688cd057a) (w 0x2dc4447816f04d2 0xbcc51e89470a5a 0x7740e0810b136a 0x2d44d28aa8816b)))) (q (q (q (w 0xbcc51e89470a5a 0x2d64da810b0382 0x223e11382df1841 0x1c3467f8ae518a1) (w 0x1f4c15e8bb71a4e 0xbf444787db015a 0x233608589b5016a 0x349c48b82f51379)) (q (w 0xbd613685990dae 0x26f40908acf08a5 0x1abc2bc85771502 0x21b452288710dce) (w 0x79c17a84f709fa 0x2ecc0d588cd1362 0x1f343b786c30fb6 0xaf43e787df0faa))) (q (q (w 0x223c14b826d10ce 0x42c4da80b505fa 0x209c4458a8285eb 0xa36126828d1056) (w 0x20ac413888b1171 0x286a26bc4d7104a 0x2dba466c82b0f02 0x7a088c03f0222)) (q (w 0x133c27f83991416 0x10bc2bc857711be 0x1e343fe87411402 0x1b5435b8111101a) (w 0x2914357886d0dce 0x1adc26b84d3119a 0x2914357886d0dce 0x2b4126828d19c2)))))) (q (q (q (q (q (w 0x6f40d5826d0a8a 0x291431f82970dfa 0xbf4085888f05ea 0x4464da82bd016a) (w 0x2bac229847f15d1 0x15dc46f812109fa 0x1d04500842f0af2 0x1e343fe88310ec2)) (q (w 0x1b9c36a895f101a 0xa36522863f10da 0x784146888f19c1 0x18fc13682bd03ce) (w 0x42c4da82fd148a 0x44605a82f50222 0xe6436f8afd0959 0xdfc2a183b9095e))) (q (q (w 0x241442c8957080a 0xc7c2cc86d50dba 0x1f7c5d987d909ee 0x237a146c7cf0fa6) (w 0x280217ac88b10b6 0x1cfc3fd8789153e 0x150c27f84f709fa 0x26e400f44cf8a82)) (q (w 0x133c64f401f895a 0xbd400f83990a86 0x296443689570daa 0x296c10786f2899f) (w 0x13e4036865f11e2 0x10341c7852709f6 0x15041f2863f0a86 0x2e9452289571196)))) (q (q (q (w 0x7c52c831f0732 0x1e5441c87651082 0x133c41588011022 0x4c40de828d18ba) (w 0xa5c13680ad0dfa 0x26d405a82fd111e 0x42c088852d0a12 0x1b540e28aca841f)) (q (w 0x7c2cc88770732 0x26c40de84f7063e 0x1f7c3618bb30fb2 0x33fa0e2c7cf0fa6) (w 0xa3638887051416 0x34442178707105d 0x133e14b826d18c2 0x135e090847f08a5))) (q (q (w 0x1d7c45886fd95d2 0x13f429b87fb0f12 0x23c243bc4c509ee 0x10bc2bc87330e4e) (w 0x16642ca853d0856 0xe645d283e510ee 0x133c09881bd003e 0xbf414b826d10ce)) (q (w 0x1b9c36a8a5912ae 0x10f465044cf90da 0x32c42cc85950732 0x1fcc4058a0b09ee) (w 0xa3426787350ef2 0xbd44ab86d50dce 0x9b415e8a5910da 0x2d241a1428d85fa))))) (q (q (q (q (w 0x7c1cc839500c2 0x29640de831f1196 0x204460888410e46 0x7840e2828d1056) (w 0x2b410781ed03ce 0x223c14b826d10ce 0x14b44da80b505fa 0x1d0205ac10b0222)) (q (w 0x190a085c80d085e 0x17ec003800b001a 0x71611281188223 0x83e4148c311049) (w 0xa363e784270fa5 0x302a1d6cbc10759 0x1cfa267c8df1346 0x2d3243bc80b085e))) (q (q (w 0x30243a148b1859e 0xb3c68148cd8e4a 0x1194466842f0eaa 0x1b9c2a18399094e) (w 0x107427b886d0d6e 0x1a2c6788856920b 0x1b64638494790da 0x10bc2d886ed10c6)) (q (w 0x17ec6158c610a46 0xaf416e82df18c6 0x257e21e88f08ddb 0x10bc4dac2cf0e49) (w 0xb3c3e749b99766 0x2023e7c9b90eaa 0x2d2c2da85b108e6 0x1bb40dd40818b62)))) (q (q (q (w 0xa4c0ad41bb8a5e 0x56e0fb81fb04da 0x83e10780fd1985 0x83c41580fd128d) (w 0x83e2988bc303fe 0x20ac4228cf11379 0x14bc43686e7099e 0x9b42988bc3057a)) (q (w 0x2de410782fb05fa 0x38c5ce420f816a 0x64405a835986b2 0x10bc45c4947841e) (w 0x303c6318c610bf6 0x14bc13682931826 0x7ec0ee82e505f2 0x251c0fd81bb03ee))) (q (q (w 0x6ec29883588377 0x6ee10780b50322 0x3044298852f0dd9 0xbf416f829714be) (w 0x2d40dd886705f6 0x2e1435b8c228377 0x7740ff886d110a 0x1f621acc0b50036)) (q (w 0x20fc39f875f188a 0x14c41ac87890ff6 0xd660dd80b50036 0x11944828bb31a05) (w 0x21dc527841d0952 0xaf40ee820f06b2 0x6c298815b05f2 0x19621acc0b50376))))))) (q (q (q (q (q (q (w 0x177c06e811f01c2 0x56c1ac88471022 0x233208fc0b50036 0x293c6818bb3085e) (w 0x133c20e84a908ca 0xfcc5eb415b857a 0x6442548a23089a 0x14bc42289bd08ca)) (q (w 0x20442ef886d0dce 0x6c107815b108e 0xbec15e80b50376 0x14c408f82fd04da) (w 0xbea08fc0b50036 0x8720adc2f90d46 0x48a0adc15b111e 0x31b20ddcbdb03a2))) (q (q (w 0x7dc0ff81fb1a36 0x2f0c00d8bc90036 0x26f20e8c0b5023e 0x10743e78a2114aa) (w 0x83e38384f70216 0x14f21acc3ab08a5 0x255c15e89bd17f6 0x1b5c36e82fb122e)) (q (w 0x148c45c859903ba 0x74417e43ab89ee 0xbd4523875e83a3 0x2f0c0e8826d0e0e) (w 0x20ac67889e283a3 0x22920e8cbc303a2 0x1d45a488670d8e 0x3f40ff8b7105f6)))) (q (q (q (w 0x20ac13682f48bbf 0x148c29f81dd05fa 0x21b435b882710b6 0x1a2c05a801b0bbe) (w 0x6c2978bc310da 0xb820e8c1d1016a 0xbe40ff81f70cf6 0x2d40ad801b05fa)) (q (w 0x6ac26b42f5823e 0x1d7c54f811115d2 0x1e243fd882f0fb2 0x13fc27e85790aee) (w 0xa5c2cc85970e0e 0x182c17a826d0526 0x56c43686e70daa 0x32b45364111823e))) (q (q (w 0x11942b584a91446 0x148c1678ae90b62 0x135e3ef88450eca 0x444136820f10ed) (w 0x1b9c29784d705ea 0x6c522863f10da 0x74408f80b502b6 0x47e1d68c628223)) (q (w 0x2d400d85310221 0x1c8a088cc03016b 0x216c441415b9916 0x746414882b0ada) (w 0x271c0718b4f07c5 0x74407980db16fa 0x83e13680b5018e 0x300a17ac0ad0222))))) (q (q (q (q (w 0xbd45bc8497041e 0x22445ed42f5816a 0x1c721d6c2270976 0x308410e44d783da) (w 0xbd411383ad1a12 0x10441d0820e843b 0x83e05a8c0301b6 0x7dc0fd81dd023d)) (q (w 0x307c11381ba823f 0x87429784bb041e 0x265c09587b08377 0x47a107c2fd05f2) (w 0x22c43af411f8a2e 0x74c439421d8fb2 0x47c05a821f018e 0x31c13342f58376))) (q (q (w 0x2d410782f50743 0x56c42242f58376 0x83c0ee81ff05ea 0x2adc26f415b8376) (w 0x8c409b8263014a 0x13dc1d08243152a 0x1b9c5a688e3139e 0x2382107c2bd10da)) (q (w 0x4dc26e84fb09f2 0x15cc567818b1a02 0x16c42da85110aea 0x12c4373887d0d62) (w 0x21144368a590a46 0x200441c88410fbe 0xaf410788470f2a 0x56c05a81bb05ee)))) (q (q (q (w 0xe6425681d082b7 0x2e0c3a1853d0876 0x133c20e86b70ada 0x13dc43686d50b2a) (w 0x8720e8c15b04da 0x6ec0e8886d0dce 0xfc42ba88e083a3 0xb3c57485b1159e)) (q (w 0x13ec27c8765041f 0x148c41c88010f2a 0x21b437381ab0962 0x136a10eca590d62) (w 0x143c10e8a210702 0x148c258887d0d62 0x1f7c4228c1114b2 0xa5c0e888471082))) (q (q (w 0x56e0dd815b0526 0x11cc2d88c431031 0x1e6a0e8c2cf15d2 0x12b4617421d831e) (w 0x2ea42a1841d0732 0x21b435b84f70e0e 0x10d408e83628463 0x1cfc5418b6f087a)) (q (w 0x1e2441687d9107a 0x1adc37386af0462 0x16dc4368a451222 0x93408f801b015a) (w 0x9b40ad85450376 0x47608881dd0526 0x47e2bb847d0b5d 0x8c609083a706b1)))))) (q (q (q (q (q (w 0x26f2131cb690eb1 0xbec25682bd12b6 0xe642ca856b014e 0x288436a86e7083a) (w 0x12ec05a886d0e0e 0x474088826d02b6 0x8242b2411d89ee 0x12243b083d114b6)) (q (w 0x15ac05380ab0952 0x107421d8595104e 0x21b438385d30daa 0x4743ed87410b6e) (w 0x56c0dd84bb016a 0x44627b811104da 0x21b437381d10ebd 0x4443ec883d0a46))) (q (q (w 0x56c0dd84bb016a 0x16c46218c348223 0x1b9c3b282cf15d2 0x148c3ef80b510da) (w 0x12ec0ad8111108a 0x14bc53e41118376 0x6dc0b782e10486 0x44417c82fd1a02)) (q (w 0x27e4170411d8376 0x14bc17c89a5143a 0x474297832a82b7 0x47608881bb016a) (w 0x16542a18cdb0a79 0x5be27b885110a6 0x6ec05a852f1a5d 0x74608e82970222)))) (q (q (q (w 0x172434e813b110d 0x4ee2bc865d08a6 0xbd6256839902dd 0x10f435b86d5139e) (w 0x1c1c43688e3083a 0x1f6439787d30657 0x4ec2ca435984da 0x255c43e86d50cee)) (q (w 0x2964436843d086a 0x1fdc3c087070356 0x2084636873910b6 0xf4418a413b904a) (w 0xe640b7832f14e6 0x107439e84ad0156 0x21b436a87070656 0x15e454f86fc82df))) (q (q (w 0x21c427f84fd0aee 0xcae43686e711be 0x15e454f81e70421 0xe6423285b315d2) (w 0x10f421a84ad0952 0xb3c0d5832b083a 0x20b43af8c710e7e 0x1b9c0b787890ff6)) (q (w 0x2964436895710fa 0xcae1e88a7282df 0x110c5ce8c770959 0x27544f58a7286c7) (w 0x5bc09d438187ae 0xa4c136850906b2 0x2d408e8545052e 0x744297801b015a))))) (q (q (q (q (w 0x337a08ec1bb0222 0x23c40b3413b8256 0x31c4a78d2082df 0x56c1b182970702) (w 0x2b441580b51076 0x4440e8852f0036 0x3492088c11d0376 0x3045ed8c2d033a)) (q (w 0x156c4488d150192 0x14b4113853118ce 0x56e1eb8462823b 0x1ec5af870915b1) (w 0x36c079841101c6 0x1ee05a8111018e 0x10445a880a309e1 0x67645180c717e6))) (q (q (w 0x1ee03d80b50222 0xbf40db8cc105c1 0x2d8c55c41bb85f2 0x15920e8c04f000a) (w 0x8a420d84ef0b56 0x25241ed8b510d32 0x31c079804f03a2 0x1ec08e81bb03a3)) (q (w 0x4442988111016a 0x5fc1fd826a80f7 0x44649587d2816b 0x1b7a08ec1d11805) (w 0x109c63641bb8c26 0x1f7a0e8c5fb1822 0x11ac40f428d851a 0xd661368c02852f)))) (q (q (q (w 0x1b543a184f71675 0x133c436843b10ba 0xe9e1cf840c8743 0x1ca21d6c28b10c9) (w 0x1fba1fdc8d90516 0x40c38744ef9862 0x13be27787ea8207 0xa2c39f8c310e85)) (q (w 0x41c5bb44ef89de 0x41439444f192f2 0x145e06d80df1302 0x156e3e581050e5d) (w 0x2f6c09181d71465 0x89c25f8b65183e 0x89c44080b28247 0xfee1fd864283af))) (q (q (w 0xfea2b2c0e11a55 0x145c01e85651386 0x3f22b9c07b1616 0xfec05e80f300ea) (w 0x145c01e85730aca 0xe821fdc07b1616 0x2422277c49709de 0x59a112c2250182)) (q (w 0x214c39d87410a46 0x10ec218885d10a2 0x1b9c4e785910b1e 0x238c1d084ef0d6e) (w 0x25220b3c49710da 0x13be06383a19472 0x1ec0b3852f044a 0x31c484416787f6))))))))) (q (q (q (q (q (q (q (q (w 0xfec0b382270246 0xfec4e184ee8247 0x13c405189c682cf 0x59c67580c701e6) (w 0x18220b3c3fb00f6 0x197424d8ab115e2 0x191c373856f06ce 0x2964162886d12ae)) (q (w 0x1cec39387330e62 0x10c421b8ced10be 0x1ec09181670876 0x9ac05288728247) (w 0x89606d865682cf 0x2522081c1030e61 0xa921fdc0dd167a 0x10c65dc8a0f024e))) (q (q (w 0x10ee3f68c150fc5 0xea41f382351891 0xbb44f184670b96 0x11ac62f8cb3125e) (w 0x1a1c43686470586 0x8a43d442359142 0x207c11a876487cf 0x1f7c41c88010f2a)) (q (w 0x1fc406f80e1046b 0x1962233c12300f6 0x126e091846701b6 0x126c03d82350fe1) (w 0x119c32c80dd0246 0x37c32c42358246 0x3fc3b2446781b6 0x1ec09187f1046a)))) (q (q (q (w 0x8d645e89648247 0xf8c18583f30659 0x126e1e08cb4865b 0x1fac3f7887f0fd9) (w 0x102418f883e89df 0xcb44e444f18bce 0x2960528a76865b 0xfea28bc47b0ea1)) (q (w 0x15a21fdc3ff01c2 0x1c022b2c0a10146 0x1952083c107020a 0x11144dd43c5878a) (w 0x15ce473856f8562 0xa642bac4950079 0x15bc2b980e3090e 0x15d22b7c0050006))) (q (q (w 0x15d607185738076 0xf3c193861f0c09 0x111420b8c410832 0x15bc15885750192) (w 0x1114582456f91ce 0x15be158856f0192 0x2c74053843f0b0d 0x15d42b782b11882)) (q (w 0x10641e78adc8b0f 0x163e15889eb14e2 0x140a980e310e5 0x15d429985ab8192) (w 0x9a22c3c4bb0b0e 0xf5c25b84f302fe 0x55c0b489bb0652 0x12de2ba80c90b0e))))) (q (q (q (q (w 0xf5c4ea894d0b1d 0x38c59c45878562 0x12dc2c380050b56 0x12dc29685750192) (w 0x2b722c3c8e7096f 0x27ac538841907a2 0x324079458f8562 0x124c40c45ab8b0e)) (q (w 0x190e0028a268bbf 0x195608080f70e05 0x106450a841d10ca 0x16ac5fa802b04da) (w 0x281418482b100fe 0xec2308b490ade 0x12dc2c380c90b1e 0x15bc03c85aa8adf))) (q (q (w 0x12dc4f284b70bbe 0x15bc32180f28adf 0x15be2c380c9096e 0x2d2a2c7c4930e29) (w 0x25a44c245ab8926 0xc05a84868cef 0xf8c19481570192 0x12dc15889bb087e)) (q (w 0x161c2b78169000a 0x12de5ef874e816b 0x15be07084951679 0xf9c2c3c0e11431) (w 0x242233dc0b50976 0x161c05a82290a5e 0x8a605a867b0ade 0xf5c05a80c71391)))) (q (q (q (w 0x12dc162896c8adf 0x8a62b78228896f 0x111421f8a290dbd 0x13dc1458ab28adf) (w 0x8a406388e68cf7 0x1a8e2bf8a788d33 0x239c4e483db0741 0x8a611480b50d32)) (q (w 0x12da1d0c4450c3d 0x125440844b78516 0x2d406e85868d33 0x1b1e05a83fb0b0f) (w 0x1812376c33f0769 0x28c196460587ee 0x1b1c47380c71392 0xac2114c0b50452))) (q (q (w 0x30458c46c78956 0x1e6e05a83fa8dfb 0x23aa3d4c4930fa1 0x239a3d8c89f03d6) (w 0x161c47345758aea 0x114c0c481208b0f 0x36c0aa819c8f9f 0x3cc027894916a2)) (q (w 0x8a42ba80c7016a 0x252406d811c833b 0x12b40798445009e 0x31c05a82b1033a) (w 0x27720cec2290aea 0x15d607980a3009e 0x2772428c4930ead 0x2fcc027815516a2)))))) (q (q (q (q (q (w 0xac421f8ba501e6 0x8a4063819d016a 0x2d42ba419d93ca 0x1e6c063819d082e) (w 0x10445f940b58b0e 0x8a64b585b0833b 0x275436a83b90aa5 0xac420e89eb0b2e)) (q (w 0x15d635f89e88aa7 0x22b22c3c18313ed 0x7d413c82150cee 0x110c41d83148cef) (w 0x30f44ba46bf888a 0x214e03489c08f37 0x2a8242ec0fb0e01 0x14b42ef485f818a))) (q (q (w 0x28b43258863134e 0x285413f841d01ee 0x219650280b50f0e 0x23f2440c0b517a9) (w 0x30a43ae82d501ee 0xac420e89d31107 0xf5c4a689d2911f 0x229601d84609123)) (q (w 0x27c413f8891111e 0xac421f84830d7e 0x2246249881a911f 0x26f43c648b18a46) (w 0x15e42bb85cf15d6 0x192448b85b511fa 0x218c2cc82d508ca 0x214407b8a2d0c96)))) (q (q (q (w 0x9fc20e803b08c2 0x22044f8888f140a 0xec23088650d8e 0x1b1c440888f10a2) (w 0x1b1e05a823e8b9f 0x7d443483a315dd 0x1c0c392876110cb 0x223e07b873c9103)) (q (w 0x23d22e7c5cf18b1 0x3dc50a48b981ba 0x26f43788651145a 0xf544f446f185aa) (w 0x27f425543d5861e 0x239c15888cd9226 0x49c5ed45cf8b9e 0x2fc35948e18232))) (q (q (w 0x238608d88e08d67 0x1c0a42ec85d0e49 0x2382475cb8517be 0x124c40e46b38d66) (w 0x16ee0fa85ba8927 0x19ea470c8eb0e45 0x12543aa467b83ea 0x6e60dc805e91d7)) (q (w 0x202a47ec089011a 0x269c2ee852d092a 0x192c48b8863137a 0x3dc16a8a2d0c92) (w 0x11944f8869911d6 0x12b4511841d0886 0xac401d8461047e 0x26f22e7c5cf016a))))) (q (q (q (q (w 0x125439a45dd85aa 0x4b415089548c97 0x25843d942a18266 0x1c7a34cc7c50e9a) (w 0x12540f24905995e 0x1d3c2ee87da892b 0x1d542ee880c9257 0x12b422288e6925f)) (q (w 0x23324a3c5cf0562 0x173c2568449088a 0x1d222e7c9470562 0xb5453985310b7e) (w 0xe6418a885107ea 0x129423289e511ce 0x11842e783750562 0x2bbc43445bf8076))) (q (q (w 0xec42c781f5142a 0xec23082790b7e 0x2d43c388910732 0x16fe50285cf0562) (w 0x19ee2e783990cf5 0x245c68e80df0f51 0x2774458853d0d72 0x276c2cf80bf09ea)) (q (w 0x27d442883f507fa 0x27944488399062a 0xdd415884a508ca 0x1ae647385bf0b9e) (w 0x11842d788d310d1 0x15ac50a803b1162 0x313c2c7859f04da 0x16fc35c83b10682)))) (q (q (q (w 0x173c1588465094a 0x7bc27e877c8b5f 0x255c4e8853d03e6 0x11cc23f847d0af2) (w 0x28b437882290c9a 0x173c1cc80f705aa 0x214405a878704fe 0x22444588a05114a)) (q (w 0x12a41584229942a 0x2fc06289dc8b7f 0x111425446b991ce 0x239c15882290de3) (w 0x32c07942298b5e 0x27f42ba45af8b9a 0x173c1588c7707ae 0x38c3eb48698452))) (q (q (w 0x22c619b84129123 0x1c8442188650e85 0xb140fa870c919b 0x245c4ab85b113a2) (w 0x15b42cb86d70dba 0x1b5e29185cf0732 0x2f7c432856d1089 0x195444088cd11c2)) (q (w 0x12045d289f1047e 0x173c05a82b108ca 0x2332432c8690452 0x2d43e3884704f2) (w 0xac451886d69103 0x1c7c33b87da8daf 0x1b1c36b80b50f8a 0x1d9407d8b228cef))))))) (q (q (q (q (q (q (w 0x19dc42287230fbe 0xf3c5d2888101c6 0xac443285750772 0x21a411485cf0732) (w 0x337417d43cf914a 0x217c45c457585fa 0xc3418883b501c2 0xf3e11485cf079e)) (q (w 0x173c4fe8c77067d 0x19de15884450c3e 0xac41e784450952 0xb542dd43cf8452) (w 0x2d41e784948b77 0xf3c0718228879f 0xff45fe8a728453 0x8a45ce848907ea))) (q (q (w 0x173c1ba82b1094a 0x19ec2ef43cf91ce 0x177e2c7852d0202 0x16ac4b680f710a1) (w 0x1ea423282c5079e 0x229405a878704fe 0x31dc24a467b940a 0xac42e780b513fa)) (q (w 0x134405389128d8f 0x104a363c6c70996 0x27f419b84a508ba 0x12da19bc2b10b9e) (w 0x20ec614875d01ee 0x11943638573066e 0xcde45289f10cf6 0x276c058892704b1)))) (q (q (q (w 0x18a442883f5059e 0x146410a87a3062a 0x1ea41e7849313ce 0x2d447389e50f0e) (w 0x173c1ba82b1094a 0x9b42b58bde8927 0xec627859f08c2 0x18dc07a85cf0682)) (q (w 0x244c47589fd174a 0xcdc24984810cee 0xac423284a513e2 0x2e942ef43378b9e) (w 0x8a42e782b1087e 0x239c01d846113ca 0x281401dc2b10952 0x17d21a0c337142a))) (q (q (w 0xd02054c0a90416 0xcdc15888e70de2 0x27ac62086b28683 0xf5c1ab835b129a) (w 0x125411482b102b6 0xd5e05a83370682 0x1d3c3ee82d50ecd 0x19540c1898f0fbe)) (q (w 0x21545d2837713ee 0x12a420e843f13d6 0xcdc11485cf0562 0x2d411f83570ae6) (w 0x12a420e888288c3 0xac411f84611076 0x229419b8357016a 0x8fc2a984a888c3))))) (q (q (q (q (w 0x15b439e82290562 0x2d439682150e8a 0x192c3978743114a 0xcdc1a0835708c2) (w 0x125437882b08683 0xcde1a08337016a 0x133448986bf0b3d 0x162426883110626)) (q (w 0xf3c01d43418562 0xcdc0718a15140a 0x14b41fa8a728077 0x239c1148519062a) (w 0xdd415884a513ca 0x1ae454443578b9e 0x68c48881ed0396 0x1b842c787490306))) (q (q (w 0x2e941bb852f13ee 0x10fc4f588550b2e 0x8a42e782b1083a 0x16fc2d589e511ce) (w 0x1e1c502827f06ae 0xec19b80b5142a 0x12a201dc33701c6 0xec4738445079e)) (q (w 0x2d619b80e30562 0xcfc4ba860514fd 0xd042e788e7088a 0x38c11482b10a5a) (w 0xee19b803b016a 0x1d3a05ac65510b9 0x21b20d1c72f01ee 0xd543da42298076)))) (q (q (q (w 0x1f144d0874c8563 0xd063c58ae2866f 0x115c1aac9bd1035 0xd5e01d89171262) (w 0xf3e01580270831 0x1f8c3f6852316cd 0x26f2230c03b0ea2 0xec55844938a36)) (q (w 0x12de45e8a4a892b 0x14663a080f70ec1 0x2b8c2a9c03b0f15 0x1cdc07b87568ae7) (w 0xec16785d08b1f 0x1c94491874c8b57 0x16aa2dfc03b0eca 0x148c53745cf869e))) (q (q (w 0xd522e8c03b0eae 0x278a2efc7e3058a 0x124c4e845f58076 0xec2ec8c528927) (w 0x18160c785ce8bb3 0x1c5a314c90114c5 0x41e08387390202 0x18de01d814116a9)) (q (w 0x191c32488790c51 0xec1a088268c53 0x19562b987608c97 0x176233bc03b0d01) (w 0x195632a85d9859e 0x11942e8467b88ca 0x12b233dc67b1036 0xec31446818762)))))) (q (q (q (q (q (w 0x29cc1fa8b868c53 0x19ee33d8b9b0a5a 0x1ace13e813d04b5 0x69204ec09d0da5) (w 0x187c4ba46b9836a 0x26f446b8ae28d8f 0x167c272855e8da7 0xa7c4d58b9e8daf)) (q (w 0xff436b84128de3 0xec33246d787ea 0x19ee33d84848ccb 0x19d653983f50ce9) (w 0x7ac11f862905d5 0x6c230811d058a 0x14b422284650a62 0x47601d82a70cf6))) (q (q (w 0x28b432489170bbd 0x1f8c3ab828b01ee 0x14b408e881f0e6e 0x47633d844508ca) (w 0x1b7c2efc3db1a41 0x111415384bb0ade 0x8fc0f58ae68c53 0x2dfc29780c70036)) (q (w 0x177a324c03b054e 0x177e15386491452 0x18a2324c5d90ea1 0x177e22286490bbe) (w 0x1d5c14580f7096d 0x177c40f87370fc6 0x19ec22283f908ca 0x206a08ec03b023a)))) (q (q (q (w 0x119429686550ba2 0x1d7c27b85be896f 0xec03d85d90eca 0x1eec13f87068b7f) (w 0x207c39b881900f6 0x111408e84b70b7e 0xec33d841d08ca 0x12de0fd8b9e823b)) (q (w 0x115c34483b91571 0x12122dfc03b15c6 0xd3c4fd411d823a 0x177e27b8cae8ba3) (w 0x18a61048bbd0d29 0x40e08381030fc9 0x174224fc03b093d 0xee435686df095e))) (q (q (w 0xb5449586770dce 0x19263ed874f0f96 0x139e01d823f09cd 0xec2738a4d0fd9) (w 0x2bec4c588fa8cab 0xd043f646778076 0x119432a86770683 0x31c56946558076)) (q (w 0x195411380db033a 0x474324853100fe 0x6762428b9b08ca 0x195607b80df0e51) (w 0x195632a80df0cad 0x31407980710169 0xd0432ac0db0caa 0x474324819d0076))))) (q (q (q (q (w 0x24c42df419d88ca 0x15bc52280df01e6 0xec36f83db1712 0x12140ce84bb0683) (w 0x676232811d0c92 0x1e3c357856b0d4d 0x15be1a78a451a0e 0xfd4309843f1715)) (q (w 0x6762428b9b033a 0x1ecc2db827914b9 0x347a2dfc03b0f96 0x31c0798b7f07b6) (w 0x1f2c0d1874f0b7e 0xfd424643db823a 0x4741ed87de891b 0xbb21edc19d0a5a))) (q (q (w 0x1c1a2dfc677047e 0x1fc43f586138562 0xec2db86510b7e 0x3cc65484308b7f) (w 0x10742df80c701be 0x14bc03f80db1712 0x12341ed8b9b090a 0x2e6c242819d0a5a)) (q (w 0x1c3c20886128b7f 0x1cc43a887eb01ea 0x2e2420e86550fe2 0xf6c2df803b01b6) (w 0x2e6c0ce852d091a 0x3dc39b419d890a 0x1194527835487b7 0x6743f1875705aa)))) (q (q (q (w 0xf6c66445bf8076 0xb542df852f00fe 0x2e6c0ce87570fc6 0x15ba0cec03b090a) (w 0x11943e887db0076 0xec3bd43db823a 0x104c27581ba8adf 0x31406f811a8377)) (q (w 0x36c36f84eb0836 0x13ac1dc856e89d7 0x10fc0dd44eb88ca 0x121427581bb87ea) (w 0x12ec246834089d7 0xf6c5cd846509d6 0xe745104341890a 0xd5416c877d09fa))) (q (q (w 0x1b9c2bc85771166 0x21b468383610d6e 0x6ec03f84890a46 0x1d5c5cd84650a62) (w 0xec242881f1036 0x10744ce83aa8377 0x123440c84890156 0x206c03d87bb0376)) (q (w 0x6745cd8341103e 0x1cba0ddc03b090a 0x2ac20e870704fe 0x1f7c3ec87b30076) (w 0x16d21a0c03b00f6 0x15dc54f8453184e 0x1d7c27e84ff0af2 0x237c43887fb0f12)))))))) (q (q (q (q (q (q (q (w 0x1b5430586e70e0e 0x1cfa1d5c03b10da 0x224a1edc27f193a 0x80c3e1870b0746) (w 0x273c2578c2d07b6 0xf6e01d81dd11c6 0xf6c28f82b30ac1 0xbe450e85e505ba)) (q (w 0x11941d5826d05fa 0xeae06284668567 0xc5c1d58ac30835 0xeae01d84af09c2) (w 0xf6e01d8ac30dbd 0xeae63a83ab1081 0xf6c1d5841d0565 0x29144718931139e))) (q (q (w 0x14bc03f836108ca 0x2e6c244837106f6 0x2e2401d848500f6 0x122408e819d0682) (w 0x12140dd852d091a 0x2a843bf42b39736 0x33ec12d88ef0162 0x166437089110c5e)) (q (w 0x2e2420e873704fe 0x20640a084f701b6 0x207c3dd852f00fe 0xdd41be82b30fa2) (w 0x14b4246848900f6 0x2e6c08e819d0376 0x16ea08ec03b090a 0xb5450b419d8746)))) (q (q (q (w 0xace4698a168377 0x111430f86d70d45 0x4742228b9b1712 0x504385411d890a) (w 0x32405943418e3a 0x156c3e9437b82ae 0xace15989bc8757 0x45a1edc8c510ad)) (q (w 0xfe453941a18342 0x9e4455448587ea 0xbe44fc891c891b 0xff436344e185f6) (w 0x156e01d88e289d7 0x262a2ddc03b1449 0x1a430c45bf8076 0x1c3c1a4860b8746))) (q (q (w 0x1866447875c8c27 0x1a2a324c03b0d81 0x17c402a46778452 0x17c6028889c80ab) (w 0x128a202c03b0809 0xec22c44a38076 0x115e01d845688b3 0x128222ac03b08a9)) (q (w 0xec24e44a18076 0x102601d8408893b 0x101a205c03b0815 0xec22d44078076) (w 0xe4e01d839288b7 0xe3a1cac03b0729 0xec1cb438f8076 0x19ee01d8938872f))))) (q (q (q (q (w 0x268a2eac03b0ba9 0xec34746958076 0x1a9e01d8a668d1f 0x21c2356c03b14d5) (w 0xec2db46c18076 0x1b5e01d8a448b6f 0x2962370c03b1141 0xec56447498076)) (q (w 0x1dee01d8a608ecf 0x27b2072c03b01c9 0xec563477d8076 0x1bbe01d86ee8f0f) (w 0x6a32fc03b0cbd 0xec43a401b8076 0x56601d81588f17 0x28823d1c03b1491))) (q (q (w 0xec43f47a98076 0x217601d8a9690a3 0x29d2432c03b1761 0xec44248698076) (w 0x185e01d861690db 0x266a438c03b14a1 0xec2e548758076 0x21e601d8c528b97)) (q (w 0x32aa43fc03b1915 0xec28648818076 0xfe01d803e8a1b 0x334237dc03b0df5) (w 0xec43048838076 0x221601d8a6290c3 0x243a447c03b1659 0xec2eb489d8076)))) (q (q (q (w 0x1a3601d868c8baf 0x3332450c03b1991 0xec05648a58076 0x133e01d84ce815b) (w 0x341a383c03b0e0d 0xec2ac48ab8076 0x5ee01d817a8ab3 0x291a45cc03b11bd)) (q (w 0xec03d48bd8076 0x48e01d812280f7 0x13ba11ac03b0469 0xec21d44ef8076) (w 0x13c601d84f08877 0x224a466c03b19d5 0xa742c1403b8076 0x224e33e84088b07))) (q (q (w 0x16aa469c2211a09 0xb3c50f45ab88e6 0x235e3f687510f96 0x237e3af82cf0fb1) (w 0x12461a784911019 0x238640c840d1005 0x2b42471c34f0f89 0x239e2a185410362)) (q (w 0xe52475c0270c85 0x2fc07948fb862e 0x243e298801a9203 0x185e1a7818f0c2d) (w 0x198c17e81b70721 0x23ba489c29916e2 0x24765ce8be7075e 0x1502491c0c107a5)))))) (q (q (q (q (q (w 0x1a2c35b84a106d6 0x1dd429f436b874a 0x128623289bc874b 0x14123bac2d50ec5) (w 0x22d44e449279666 0x5ac56848b5800a 0x194448886249257 0x109c33b849c8c4b)) (q (w 0x1d8c07c87428cef 0x251e5cb84589273 0x190e07886430ca5 0x722c3c34b0b0d) (w 0x4fc0368037063a 0x16e40cb83cb0176 0xd4436586010cde 0x149c294857d0d26))) (q (q (w 0x116434680990472 0x115c52d8ae90b66 0x14b4363401d859e 0x1b9c2498843006f) (w 0xec41cc82290d6e 0x2e9425483fd08ca 0x1d0c3b180f50e42 0x65e49c8829106e)) (q (w 0x34421e86b3153d 0x302c26785950a7a 0x9fc3c887ff107e 0x1adc2db862f108e) (w 0x210c29682290daa 0x8a435b86e70926 0x11940cb807b0f8e 0x20a43a183990952)))) (q (q (q (w 0x38c04041979272 0x77417d8575057a 0x13f42bc88f10a82 0x1b0435b86e709fe) (w 0x1e443ff82291172 0x1d0c03d87c704fe 0x65c20e8447108e 0x20dc1cc8ba507ca)) (q (w 0x3d439089391052 0x1502040c7430ec6 0x4840ee84530736 0x16d415e82d905f6) (w 0x13f42bc857711e2 0x1b0435b86e709fe 0x1f1c13f82291172 0x1ffc41a884700f6))) (q (q (w 0x7410c41978f22 0x1b9c1dd80990b66 0x172c2b786870ba6 0x1b842db82290ab6) (w 0xaf416e87dd0ae6 0x1e443ff829d05f2 0xc844a3401d8b12 0x1a1c20484070632)) (q (w 0x1f1c05b86e10cfa 0x120c40e801d1226 0x65c22289ef101e 0x12b4255841d08ca) (w 0x1e4441a88370102 0x3d439089391052 0x12aa00ec7430ec6 0x8a41cc86e711f2))))) (q (q (q (q (w 0x27da040c6fb0a46 0x1b9c1b3409986ee 0xb142db82290ca2 0x86648b86d6832f) (w 0x1d8a16cc6510b6d 0x743f7874301ee 0xc760c7877a803b 0xbaa1a8c8fb0829)) (q (w 0x1b8c484436785b2 0x1b8e5a4870e8c03 0xe4a47ccc990fd5 0x241c50046b58d6a) (w 0x1faa47dcc4d0ada 0xf042b749078a5a 0x244e1e0845a9213 0x24e60db81bd011d))) (q (q (w 0xd720c9c1930ed1 0x73400d435d86e2 0x1da65328a5686e3 0x251e39880b70f69) (w 0x115211fc23f0561 0x2e9425542b188ca 0x253e297801a88ab 0x2b7a4b2c33b0b3d)) (q (w 0x22743d949698452 0x115a4b5cc7f0fb2 0xf04205496d8782 0x262e16c82ec92eb) (w 0x263e00280c310e5 0x1ada4cbc6c90ab5 0x26762a1899b8452 0x22a24d0c1eb1565)))) (q (q (q (w 0x22a63a4896912ae 0x22122ecc4730bb1 0x19f4205488588e6 0x269610c85b09347) (w 0xe4a4d5c1eb12d1 0x2c9c36b44918922 0xefe21e83be9373 0x26f24ddc8cb0e91)) (q (w 0x77437d49c18432 0x1d5407c873493a7 0x134070891c93b7 0x2d1c46e88c10496) (w 0x1ec5a486630532 0x20240f289db100a 0xe641f286f8923b 0x2e7465883150e92))) (q (q (w 0x204440487f30ef2 0x219c0ee82330322 0xb7407182f9053a 0x3e43aa46f9923a) (w 0x1be639a86f9100a 0x17c4608071010d 0x20140c880df01b6 0x5f43aa873501f2)) (q (w 0x17ec1018b9f05fa 0x1be648e8ce70df2 0x1be637c8cb70fc1 0x1d5248ec9bf0e91) (w 0x3d43aa46f98df2 0x1be637c87130e6a 0x1cd24dfc2471519 0x4bc10249db8c82))))))) (q (q (q (w 0xa742c042058256 0x277618b84f28b03 0x278e16e82df0bf5 0x69a4f2c6b10e91) (w 0x4bc15d80510a62 0x79458184b90446 0x88c27189be8447 0xd7a111c1e51606)) (q (w 0x24bc2d8826f08fa 0x194437381f3145a 0x1d542db822910c2 0x201c2fd85230356) (w 0x16242a286f90ef2 0xb7c3f0880d057a 0x22843f044e38252 0x269629189a4925f))) (q (w 0xa7c2d089e78ad6 0x17ec281892f057a 0x1e84296880d09c6 0x1ee437c82bd0a62) (w 0x25a2271c22303ca 0x243c37c81eb1306 0x281c7b90fc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,1425454),(14,16241279009),(15,8301971678660090011788),(17,126455515504777),(18,936858133631975564),(25,9187577560622870315190),(27,1121530463406194888),(28,693282995252667918627511648273),(29,66527366348848),(30,117660630597718),(31,481918149437308975),(32,954875282531164297),(42,589385676723157839923478653743176161042438),(43,183624952004622),(51,82209907429036952849022983),(57,6494042137350181625991),(61,16644579511),(63,1094498417932353582),(64,123702239264816),(76,8929282592500579123370),(78,102266997989527),(82,116010826260627),(83,1099011914909573335),(84,8458052024947925037261734990290969),(85,15101264077),(86,106115153797167),(89,1094477526070509718),(90,9664208929),(114,114860719424482289627127837),(117,869296994879168658),(126,9664471073),(129,123158188392481),(131,123154966519841),(133,1053959968669909081),(136,70730425426549530570391599),(138,91819019944070),(139,94018043199622),(140,98416089710726),(141,124804368777350),(142,133605495619799),(143,1711434386102722589),(144,14905419600110310195234),(145,1117019163707097185),(146,95117554827398),(147,99515601338502),(154,194621209362531),(157,8929061902373466005673),(161,13208332681419566800943),(163,88859922021831174867181574),(164,10847144912192706764806),(166,788223404620783751),(172,35738087735338),(173,1094495670428688586),(174,55919534564749182701256838),(176,864744460742484032),(179,8929174493463661822102),(180,1040449725516931207),(182,130870057148278909912268808),(183,34714767381633774185717547384786136761868587696162),(184,833262149740863630),(185,9003105606937009922230),(186,100954456558789183211757615),(189,103371644061172647422779414),(191,15638143161),(192,15637487750),(200,136354543091917),(201,145657470238023674397888280710453490106374),(202,247605539200129040543652315146),(203,299611716047077597278930165794),(204,10994736881380184383498),(206,481935742025834513),(208,842269349062525062),(209,102258943934497),(210,102266259734699),(211,1053937981860438154),(212,1053944578930204810),(220,112162065457290),(221,1441187618040840221),(223,8929093430319905046642),(226,842273747645841542),(232,74961665921321318558793817),(235,73450729886136376067539078),(236,828762948495392911),(241,117269494144196338226946082),(242,117660227911766),(258,105565264421038),(263,284382826316084952122706882718765975769634922863804445),(264,911160442019496553499058372642),(268,381),(269,11289920815357093109778),(270,1072111691360831840131811246127),(273,75264598429079662849597526),(274,102813599318044),(276,413),(277,1094477525801844870),(278,837769598330101906),(279,1089971177462849682),(280,2028448958774950037906251193794577),(282,292764765259038737),(287,136352328237113),(290,9187568546273367056551),(296,1666466566462398514),(303,465521978879489530049099808910),(305,136354474958876),(326,9150593984536695742522),(327,123159932837976),(331,9150566911255912357917),(336,136904567161014),(344,1558366973212639306),(345,3948017598677716951072),(356,1441187618913452079),(361,15089887047995372142626),(364,321),(378,62481180615058268016418976167618871343),(387,14794739153262386675778),(397,1121530462130938039),(398,58827831918639),(401,1360122824748253222),(405,8966153566498823250120),(406,73148498570861897797746822),(411,8633895932209746329647),(412,1089950282311655439),(413,1049465171511795922),(414,7932933209995214921862),(415,136905439715529),(416,8486322008206566809616),(417,6494010598407284031622),(420,105562780344367),(424,100953275899650757286821902),(426,14020579458185006104636),(427,15385638519639512858684),(428,14429904953),(430,121510666264714),(431,2434178864865468816020628893401122),(433,133605764030665),(435,35738154893360),(437,1855536377958367264),(438,1026919682631098536),(440,1360182748199043086),(441,13423141001),(444,6494028612805793497224),(445,8966158069546815512711),(447,1612355193965133894),(448,601709891971126391396179304648),(450,1121521666642116753),(452,15369650290),(454,549957784193497929607120731413282958934050),(455,183623811153990),(456,1089970077414260850),(457,183623811153934),(458,183623811121166),(459,183623408467982),(464,136904567431383),(466,13577925153317049958448),(467,1504258906900848654),(469,1008911882129981473),(470,36573806468974221193379865),(475,864770297587687439),(479,57491565274016088930949567989894291462),(482,19109680895795185690677187267669344262),(483,517970588104065111),(484,12470404365078758055954),(485,12470512451469814947858),(486,12470512453668838203410),(487,118761685377159),(489,972895731307430035),(490,1094503367077224661),(493,235851754471456),(496,8929215044004330766538),(499,1094498968963309715),(509,120410953146502),(514,1540279456911474758),(515,1540279456911474710),(516,1540279456911376406),(517,1540278906820018198),(518,1504258906229702670),(520,118209782104209),(536,9150449852303505703046),(541,12766200861179467415616),(549,68915892971992665942253714),(551,118207567044679),(553,14942313105852063088706),(554,1026944424864284817),(555,190221686366290),(556,190221686366282),(557,190221619183690),(559,9187347847351838892209),(560,1053962172457549883),(563,136351992299640),(578,1035949424760234184),(579,1040432681274458250),(581,1585320401255530513),(582,1042418959786412277015595376678),(583,6510313560),(584,100953940049993600305070094),(585,14021182926792185053264),(586,35738087718944),(589,111829881547431942942285874),(590,1585320401323098192),(591,1585320401323098144),(592,208922041212988),(593,1585320401054597152),(601,194620672491619),(602,194621209395299),(603,136902151102633),(605,15705358563),(606,16242229475),(607,1859759),(615,9150675058121719349304),(619,1035907085977919535),(624,9150454358654328357008),(625,75264598429079663319367766),(627,1116992767508578336),(628,1504261105521393734),(629,9187514498132184047816),(631,73148646198845033249505318),(632,103372086837060417840930838),(640,13282196222757367849000),(641,1040449174553149526),(642,128108541313192),(643,32341164021669329658839087),(645,108203325458526339015991366),(646,114860718492224522377723947),(651,105559626588224),(652,128649974521889),(653,12952510513),(661,837771247731761298),(675,8966176069101918019757),(679,13651113095330339184727),(681,347),(682,111829881506892948957519927),(684,6979706897),(685,420),(690,16309305491),(695,6174761042),(696,11142099159290017587238),(697,7181402203),(698,1116998822943703216),(701,981863890114289697),(702,13724918087124272185396),(704,1121529913448865973),(705,1121515068766822581),(706,9187568546273367064743),(707,1090000867966935083),(710,114861530212022954393804848),(711,119852807757857),(718,13355929156955920621615),(722,1121523865061097589),(725,409868251980709917),(727,117659959148678),(731,432),(732,14351864145614343323654),(733,544971292731113504),(734,14499438098204019736582),(735,544971292731105312),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,4027015218),(742,1204366),(743,3948017612971300962333),(744,199018786078811),(745,3547451),(746,29319845722916825407553568),(747,31133049948863736691679246),(748,133596770164765),(750,1711426688447422493),(751,1657391190238568465),(752,3514641),(754,136355885326525),(755,12618090910408166268950),(756,3514649),(757,3547417),(759,3514653),(760,1094478076094898315),(762,53332488683552),(763,614054529363309102598229131288),(764,3187043),(765,963869287847886934),(766,3186983),(767,1121530462131069129),(768,8486326530506415587471),(769,1121523865060548665),(770,3948017612971301003293),(771,3350823),(772,15089887047994768236578),(773,468400752680026129),(775,1094495120471548054),(777,7084198299829709168678),(778,1121521666642018508),(779,32342123342433154566053902),(780,15368462369),(783,16711983320),(784,3285347),(785,3350841),(786,1072111387911702669827462397966),(787,12953550897),(788,194075815280699),(789,31435871654542306642878486),(791,3547447),(792,64684652643872754857623598),(793,75264561531072522774569140),(794,3350845),(795,463901001343385614),(796,95667175825457),(797,1089998668676251814),(799,3416379),(800,11806208971389616259097),(801,73148055835455396265410674),(802,1035908187906162790),(804,6510313504),(805,1053965464550211675),(808,3547457),(809,1089951383434608754),(810,118210049876001),(811,80273610948636),(812,1116972981198831736),(813,916177787583101432530488442964),(814,15052993570294320398402),(815,55497419007053436558229601451265015874),(816,1089933788496765019),(817,136902151209143),(818,53332488618016),(821,58829979648014),(822,3514703),(823,3187027),(825,465561775529117575924051373723523234676770),(826,69521647356570215791648968),(827,544988887400505424),(828,1058466873409683661),(829,35737349390365),(830,3514711),(832,123709555286161),(833,1163287),(834,657601420891791393),(835,3514715),(836,1053922586415644778),(838,4027015210),(839,36573806509514864780902425),(840,127008090284167),(841,297140974714950986839901093940),(842,66528171720760),(843,911191878703055571515830378599),(844,11585609222869198749743),(845,12322906983029065572432),(848,8634112159971199967296),(849,616567590294190183953049755848),(850,7084297404314104045593),(851,30790016974870),(852,36271648796553706417479720),(854,544983387359035417),(855,3416427),(856,3481963),(857,11437526317883373985814),(858,190770636734478),(860,103916332499115),(862,13651108582383788974135),(863,8302012232500166361208),(864,66528238829624),(865,837768498281513018),(866,2028404386284037923462673126735878),(867,1121530463070650568),(868,3449203),(871,2028481148842970340628111674376226),(873,58830046847036),(875,416),(876,1693419988130259032),(877,9003105606939157643476),(879,1117026313418997970),(880,428),(881,864791742829297680),(882,11745280135),(884,109413756493959),(885,1026919683100868776),(886,1121529362149638288),(887,3984933613069542883357),(888,136903694753961),(889,247615514018863101733507317766),(890,3579064711052293357600),(891,15101296721),(892,14362001441),(893,7181303856),(894,8486488680434569994374),(895,15101198429),(899,66527366414392),(900,1089990971155439762),(916,80273610948632),(932,424),(933,1855549574715605080),(947,1012735900393173226457181380626),(948,8929070911222122463402),(950,819735405792378934),(952,837749804301860922),(954,133048557903933),(955,11806208973589243494429),(957,3959832618),(958,486438792501616669),(959,981864992377716826),(961,1008886590141939808),(963,183624683593798),(965,53332220182560),(967,58830046847058),(969,15101263953),(971,8486331036855090684078),(973,75264561531095615002050760),(977,6174761034),(979,9187505493132019638417),(980,7181500496),(981,1121523315305357481),(982,9187568541327712329912),(984,2398328957002448109582),(999,145657470096019569166547280476480911769634),(1012,864790096045736000),(1060,1094495120471548102),(1061,1008901983707070513),(1062,105564794388529),(1063,183624952004678),(1064,517972787932479526),(1065,58827831894033),(1066,1026940026280878283),(1067,193520556802080),(1068,3383655),(1069,1117019166458323040),(1070,63779392733266),(1071,14429593735),(1072,35738154827808),(1073,3449209),(1074,436884901674221593),(1075,12953493680),(1076,292766414593589277),(1077,3383599),(1078,66528238952536),(1079,15101239504),(1080,7785513052),(1081,8929061901822569136274),(1082,66528171753532),(1083,1035945570160394329),(1084,1094472572160663612),(1085,1008923973939544096),(1086,3481959),(1087,7181041681),(1088,7181451306),(1089,35738087710752),(1090,15385679030045859348509),(1091,108211921663782136115421222),(1092,4464580488031405129753),(1093,123159664599129),(1094,100615380738099),(1095,26391433527334),(1096,15369723962),(1097,1932092624492609558),(1098,11142297321521979711530),(1099,1035894441594331193),(1100,3947963552182848315406),(1101,968374537145409671),(1102,463901001410535438),(1103,1441187618644942880),(1104,35738154819616),(1105,1089998115900416135),(1106,63225945612343),(1107,11142315338119512449038),(1108,4464512930189375045664),(1109,7785504860),(1110,1441187618846343216),(1111,8633923006042501169326),(1112,972895731106586825),(1113,1657391190573965353),(1114,8486470648443270512787),(1115,118211527385238),(1116,66527433523256),(1117,1040450275608158358),(1118,53332219789341),(1119,810742502202146832),(1120,963850593868234838),(1121,11142315338119512449041),(1122,3514721),(1123,118211594494102),(1124,29319808793399880902377504),(1125,3481935),(1126,6510280736),(1127,3449143),(1128,1896046233139855382),(1129,73449032767664997121982584),(1130,16242155731),(1131,94909310780768273616486447),(1132,864771402066083904),(1133,103916332548273),(1134,106115355836596),(1135,126456320278589),(1136,100953792421997815033102350),(1137,1053942374470344758),(1138,15906513089),(1139,61146921947822517541241761887934545954),(1140,3481903),(1141,1089990971020664967),(1142,118207634554904),(1143,7674746360701251584139),(1144,32946327961798488759795746),(1145,136905573081177),(1146,125903880405126),(1147,7822338331537795268742),(1148,100953792304834403987759118),(1149,36574249204354884336558102),(1150,7674764348711280656520),(1151,19647073926779507122053142),(1152,14429610126),(1153,3449175),(1154,13577857559734986276929),(1155,129205502001216),(1156,63228093358167),(1157,1117026313418776754),(1158,1504258906900848714),(1159,1892398),(1160,3547439),(1161,1558308699096408138),(1162,9150548936445525671993),(1163,3416445),(1164,16309330098),(1165,14315123807345938333762),(1166,59380809154602),(1167,12550455386),(1168,1116998823077920948),(1169,972895731307700371),(1170,136903694032953),(1171,1049465171444301974),(1172,1094498968359362743),(1173,297137347494716231541116469282),(1174,123709823754443),(1176,3416411),(1177,1896072624640409638),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,936852637952909448),(1181,1035930175722233917),(1182,1089973372055986237),(1183,8929206021953145167936),(1184,136905572950073),(1185,128649974521917),(1186,1612355193964904486),(1187,864791189852258327),(1188,824241204979908742),(1189,8634085096041432768608),(1190,16309330130),(1191,1925166),(1192,202317321011297),(1193,247606446115881703097323814922),(1194,16711983288),(1195,3481969),(1196,119861130461395),(1197,15034171485),(1198,15906513068),(1199,2454441459872115170893593149980697),(1200,1414189110826229789),(1201,136351858475181),(1202,9187577553474769576146),(1203,14630527069),(1204,35737886392352),(1205,747786514375157185341655736334),(1206,1558308699163549783),(1207,8486484158686758821927),(1208,103916332589228),(1209,133605831123122),(1210,12618090910408099020822),(1211,2434178864865653283477311055216692),(1212,864787345521631296),(1213,1121529363625943209),(1214,2028404384168011861222355525255174),(1215,123709823754385),(1216,105565666721856),(1217,963817603619823671),(1218,1666398390298755122),(1219,13651135613327402033207),(1220,123160000249952),(1221,35738154893344),(1222,13577348630436500594705),(1223,1089973376687325319),(1224,15705358383),(1225,8634098644228005576842),(1226,1612398074918617126),(1227,371),(1228,599232499111764944048062873734),(1229,369),(1230,6979977264),(1231,13208332681418425950255),(1232,3837283091039662759968),(1233,1932092074401251350),(1234,7785504828),(1235,1693419987257720888),(1236,1666466560019808306),(1237,35737886384160),(1238,1414193508939948087),(1239,3984978645767349035055),(1240,837748699420827695),(1241,1035945574924869696),(1242,4094124056),(1243,111829918476942290041921591),(1244,63779392602162),(1245,335),(1246,208914390679612),(1247,136904768463029),(1248,7181402172),(1249,1035928531287302278),(1250,13208337187767973240879),(1251,1035946125889290383),(1252,1035946125889290374),(1253,12953518129),(1254,869297544769167533),(1255,3449191),(1256,202317320814640),(1257,11879145552),(1258,1058469622188753101),(1259,105557411733563),(1260,118211594215559),(1261,96721961162979187437723680),(1262,1044962122310926407),(1263,120409409241152),(1264,202326044966960),(1265,7896075762192170156118),(1266,363),(1267,16442548284),(1269,1026944424662982860),(1271,1121521666642092236),(1273,136352328261805),(1276,106115020210320),(1277,199018786078794),(1278,1026944424931451080),(1279,118761685434515),(1280,13872496542762007986201),(1281,13872496542212252172313),(1283,124806851911818),(1284,1062978719843696715),(1286,1116998822943703220),(1287,92918531571846),(1288,1121529363693240532),(1289,8080628779569395155078),(1291,1441187618913378336),(1294,12953518253),(1297,15101296841),(1300,119861331779735),(1301,1121520016703504534),(1302,1441187618644819997),(1303,1026919682631073959),(1304,15101296729),(1306,1099011914909311159),(1307,1657384043413250121),(1308,1228939),(1309,202317388120161),(1311,106115221495953),(1312,1035925232752582790),(1313,128108541313191),(1317,1441187618846343200),(1321,1441187618846277664),(1323,8929070911221921120426),(1325,172627285393437),(1332,1950088878576943126),(1334,11585654290203432943675),(1336,118761685926023),(1337,1035946675981140168),(1340,75264635318071910108684488),(1341,1121520017039089872),(1342,8486331036855090659496),(1343,9187514500331140169928),(1344,4464639043075850993704),(1346,14631256199),(1347,981886985026322576),(1348,1228815),(1349,145657470096019569166547312004427082432546),(1351,101167352135827),(1352,133603012305043),(1353,9187573047126564462797),(1356,14020647011079904788537),(1357,2028466291749552949036331521163270),(1358,1666466560019808338),(1359,36574323072387726801436706),(1361,972895730300936330),(1362,73148646153823890047664332),(1363,15200986377992186560592),(1364,869295894830579856),(1365,12953518141),(1366,2150183023526277184971203076702218),(1367,202317321011280),(1370,1116992769656299574),(1372,118211594018951),(1373,118761684885575),(1374,1117010367546597430),(1375,208914994782300),(1376,1612345298024849446),(1378,12619077197077225750535),(1382,819708462119526429),(1383,1630361895557636173),(1386,819690869933482013),(1387,136355885252797),(1389,1089975025887764626),(1392,8929282601297611768013),(1393,190222693007451),(1396,1711427238203187229),(1397,36574027906474746008993826),(1398,208912377151517),(1401,14020966698481915174944),(1402,74960116241692341310070841),(1403,11806208973589042167833),(1404,819754099772031030),(1407,1094478076094881962),(1408,102816552108086),(1409,1121529913046163637),(1411,117659959222411),(1412,1950085030084952078),(1414,8265109701964690702432),(1415,98416425255046),(1416,8966135548799832473746),(1417,1711431637256339501),(1418,15369437304),(1419,599232499111769452597506064552),(1421,1094498968963571890),(1423,3367548648892260790728930442054176270729756678),(1424,73450582456316567458594962),(1426,14429569159),(1428,11142297321521979711502),(1429,15906611372),(1431,11437499272096421175334),(1432,29922832695026112912244742),(1434,247607957310063223079140941863),(1435,1360113478899384337),(1438,100615448510550),(1439,101167352037514),(1440,8486511180284925698087),(1441,1053939631262097546),(1442,1414162722278776874),(1443,12349530259),(1444,12282110087),(1447,123709354041488),(1449,202317119225873),(1451,123154966773841),(1452,123157852766304),(1453,123151745294397),(1454,123154295685178),(1455,968389380887666823),(1456,810742502202171450),(1458,134156727500975),(1460,136345952133148),(1461,75264598406562216347639958),(1462,1008926175781429306),(1463,517290349550164463064228655564797193322530),(1465,8633913997743332073614),(1466,8966153565944704819334),(1468,15033810990),(1469,9187505475537685807239),(1472,14429905038),(1476,123709689626836),(1478,8486321992267675230262),(1479,99517682008208),(1480,6715263390865646919705),(1481,819734300642893839),(1482,106115422945461),(1483,247615514129579596624601300998),(1484,15101198425),(1485,14832845001),(1486,15101280457),(1487,136902151110825),(1488,15100256345),(1489,15100223569),(1490,1026944424327389329),(1491,1121530463070388391),(1492,1657391190574424112),(1493,1896078671618916402),(1494,8633918501343362138284),(1495,1121502422369714342),(1498,9150242661980829327447),(1500,828762946549137542),(1501,136354474958935),(1503,14295900304),(1504,1657391190507315248),(1505,136354475982937),(1506,9039773892012980691111),(1507,1053965472469172313),(1509,118210050842758),(1510,7121262966551994310710),(1511,1026944424528707788),(1512,564568667813847565138505597096),(1513,8412728729038447386839),(1516,9150688559029829476539),(1517,1117026313418735794),(1518,73146875099735434166681735),(1520,129204830519342),(1521,13208386729564038815782),(1522,79171347521617),(1524,98967590600732),(1525,119860794843274),(1526,599232500034174211926862971030),(1527,9039994569494434865302),(1530,101167351849095),(1531,9187577528183787217063),(1532,864744459064320025),(1533,15100256337),(1535,12952510521),(1536,1099011915244781735),(1537,14429913271),(1538,828762948495360138),(1539,11745280145),(1541,1117025763930816617),(1542,1117021365884239977),(1547,7707615266241616572059408075653154),(1549,1089988765688963158),(1550,164713282643592123120496281013406914592793),(1554,648584872768233488),(1555,122105197404640455812202525),(1557,9150675030637351862389),(1558,124806650757288),(1559,128657893728352),(1561,133050571571281),(1563,133055537627229),(1564,1116992770998689846),(1565,13208413755560050876486),(1567,1693419988130259000),(1568,1094495120471548039),(1571,68915671629080378624761991),(1573,202317320552465),(1578,62476170260688123431504759353724174370),(1579,11437499272096421175318),(1581,136904298914000),(1584,98967590600728),(1585,1053941280395296874),(1586,1026919682966642856),(1588,1008926170479853643),(1589,8265123210014256840797),(1591,108203104088588605979025455),(1592,1035926881885814886),(1593,1117021357562339383),(1594,9150620988537844391975),(1595,1094495120404390089),(1596,11437247068317056942099),(1597,8633724777281293246507),(1598,8634112112688173015079),(1600,96722699510146236577939504),(1601,1630361895557357615),(1602,106115489980561),(1603,1099011913835569335),(1604,106115489964177),(1606,14942313113000029519938),(1607,2434178864865468816027776591470626),(1608,15052993577442286829634),(1609,6863017558368784269427),(1610,1117010367815032890),(1611,123314898185690955624579138),(1612,1504258906229186574),(1613,123617129618052973334986786),(1617,1914089222441812010),(1618,127005942538378),(1619,14020489370250546782294),(1623,202317119365137),(1624,1117016417009008840),(1628,117654254460956),(1629,8966135553199758000274),(1630,136902151209141),(1634,73450656238788712510881960),(1637,1121529912375124149),(1639,1026944424595849361),(1641,103916131229862),(1642,1441187618846343215),(1643,1711418439962632243),(1644,1360165705768886310),(1650,963872581348958266),(1651,106115422855313),(1652,981883686357368922),(1654,1116994968679555130),(1655,810742502201761825),(1657,136902151053457),(1659,1035883995898519639),(1660,981863889644150799),(1661,11142815284410213326886),(1662,6510305368),(1663,1117016417008943248),(1664,8929075414271926919334),(1665,114857103538439095277240380),(1666,6789212565475876470904),(1669,8965959893569615552647),(1670,8486470663287348846742),(1671,1117016417008836752),(1675,981838051121242199),(1684,1117015867521679457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80c406887f0e25 0xa7c17b852d03ba 0x1c4a17bc4e30a06 0x189c281c87f19ce) (w 0x17ec271880d03ca 0x138e296822305ee 0x172429f86ab0a01 0x25a4168895704ea)) (q (w 0x7ac37d88a10e92 0x1f84296880d0a46 0x1de440387a109c6 0x162426987b90df2) (w 0x88c17b85fb0356 0xe7c37d42238a62 0x80c5d685fa85ef 0x140c64282fb05f2))) (q (q (w 0x1bfc4de44e3901a 0x21fc38984e3057a 0x1f841cc82f7100a 0x1b9c37c85bb0df6) (w 0x1c4a271c80d0452 0x14c43d081ed08aa 0x1d54239880307aa 0xaf44de84651012)) (q (w 0x138c40682290dce 0x7943dc82231022 0x1f840f5890e8a03 0x77428085bb85f6) (w 0x1ee4111881109c6 0x7742dd450183ca 0x138c2808805194e 0x7943dc82290dce)))) (q (q (q (w 0x14b440682231022 0x28fc4f182f88447 0x1cd434188fe89c7 0x18bc2db45018df2) (w 0x11cc02a85b68b77 0xaf40af88030e6a 0xbe455480e30eaa 0x201c271871300ca)) (q (w 0x1563d087f30ef2 0x1543f081eb0a01 0x1ee40a081e500c2 0x260c3d840558f42) (w 0x1ee40a086f90fc2 0x1540f284e30f42 0x1c4c0f6889c80cb 0x1e843dc805500ca))) (q (q (w 0x24545558d0280ab 0x8a437388110d2a 0x138c5544065901e 0x1d540dd87e112f6) (w 0x12b4232841d00ca 0x1e8437c81e50956 0x2032032c5b70ca2 0x72c1c985210b0e)) (q (w 0x7b403485410df6 0x232c4ab85b71222 0x276c3f045018e92 0xe64280871309c6) (w 0x1ee437c81e500ca 0x202c11185b70ca2 0x1cd202ac7a100aa 0x1963d081eb10ca))))) (q (q (q (q (w 0x21ea280c46910ad 0x201403287e109c6 0x1ee437c81e500aa 0x19613689aa80ab) (w 0x223a271c5bb04ad 0x8422c3c7a10c4e 0x24840ee82330f26 0x1074445843505f6)) (q (w 0x1fcc3bc85890d2a 0x203c39a805504da 0x202c111874912ae 0x67c281880c8d07) (w 0x204414f829d06da 0x88c31387690d06 0x20243dc81411016 0x67e0f280550f42))) (q (q (w 0x82427145038b0e 0x15413687b90576 0x140c0c1819f03ca 0x138e2dd825a833f) (w 0x1074445843d05e9 0x156c4e788630e0e 0x257a17ac74912ae 0x1a5410685b107da)) (q (w 0x88c4078c1b1a06 0x1b9c12b82f51016 0x1de42db82290c5e 0x9b43d087b90fe6) (w 0x2e7c408815f057a 0x67c39a82f313c6 0x222a106c05503ca 0x1a54232841d0952)))) (q (q (q (w 0x202c111880f10ea 0x2e7c408820d0282 0x67c15e82f313c6 0x9b43d087b903ca) (w 0x26ac3f0419f80aa 0x1e8402a826d033e 0xe7c25140558df2 0x8360588c06833f)) (q (w 0x25fc1ea8a230629 0xf56297805485eb 0xbec38981dd10fd 0x1541ea880d190a) (w 0x7043188b9e8a07 0x140c4f182a700aa 0x7c4118405583ca 0x1c4c27b8ba90f52))) (q (q (w 0x200c11182f51016 0x11942398c1b0af2 0x26f42d8811f100a 0x8a44ab86e7194e) (w 0x148c02a88110e92 0xaf44f1875502be 0x201c1ea880d0a06 0x79440487f30ef2)) (q (w 0x9dc516875480ab 0x1f843dc86f90e6a 0x156114864700aa 0x1b5208fc27f0d81) (w 0xd3c48e41e58452 0xfd422e895883e3 0x8c623486648447 0x10ea1eac0691139)))))) (q (q (q (q (q (w 0xd3c22d43f5927e 0x140e3dd87c50782 0x26c210cc2190b69 0x73e0e681cf18f6) (w 0x161e20f84250cb9 0x16ee3e489a70f85 0x3192313c9bb0d35 0x18c617d82f902ee)) (q (w 0x21a2341c47b0cc9 0x224c370469b81f6 0x12523b4c31f0d57 0x1e4592477983ea) (w 0x86616282188f27 0x1d823d0c56d10e1 0x279428a47b988e6 0x219653485b68a2b))) (q (q (w 0x10044a2487b8282 0x1dee10a877a9117 0xa64331845f05f9 0x58c0b280d888bf) (w 0x143c3fe41498292 0x15f20b1c301060a 0xb1410c85b107e2 0x17a0b2c2290dce)) (q (w 0x12e046808f0096 0x18c202fc52d1085 0x1a3a046c2f90482 0x13dc315408f873e) (w 0x1a3e4a588248c57 0x25d2449c1eb13a1 0xdbc04c48ff863e 0x245606181c48133)))) (q (q (q (w 0x245248ec41d0ed1 0x2641d9491581be 0x24be5ad87e48767 0xd0a49fc39f16ad) (w 0x1d6202dc00300b6 0x1f4c40988270c0a 0x187c667460592b6 0x25661d183949297)) (q (w 0x10224afc1ff05f9 0x260e2148975816e 0x34024d3c9ef0b4d 0x80c100866311a6) (w 0x2ebc14c858905fa 0x2ebc1a28a4293b7 0x8861108ccb0b02 0xa4e1498cd305f1))) (q (q (w 0x2ebc134c91504d1 0xbc05949158532 0xa4685402f8062 0x12fc27681d68063) (w 0x1404d826b0aca 0x9a413241d7844e 0x278e0a7829b04d3 0x1d024f2c2770e81)) (q (w 0x10fc35f49e981f2 0x89606f82248d7f 0x2f2a37ec0050df9 0x11cc2e749ed8006) (w 0x16e094805a8b9f 0xcf24edc45f13b5 0xc2c351417d82fa 0x1a8e00289c2867b))))) (q (q (q (q (w 0x1212054c2c70151 0xc0c1e242c78616 0x121630f879a878b 0x2a219ec3130679) (w 0x30445a40a984e2 0x133e2c484ce8183 0x106c06e83290235 0x2c4a3cdc3d701c2)) (q (w 0x124447048b5859a 0x1ad635a84588923 0x184449886ff15c5 0x1bfe30b88a70732) (w 0x992470c13704d1 0x162458a8d05145e 0x23ba4e1c07b0532 0x32945e889ef06fa))) (q (q (w 0xd142c48b1508aa 0x92c18d8447137e 0xa6417e81b71386 0x2fdc554807b0cc6) (w 0x270c149824b174e 0x198c14c82fd036e 0x4ac46e431b80f6 0x1ec22f831b0532)) (q (w 0xd1622f807a8637 0x27c638b884b166d 0x162453e88d30489 0x1e0a469c07b0532) (w 0x4ac0a785851522 0x53e18d807b0532 0xa640a78a1d11a5 0xc6c5bc80ad00f6)))) (q (q (q (w 0x53e03d8299167e 0x234e03d8299167d 0x2c5410f8a1d0019 0x2a3c03d82990b12) (w 0x234c0a881570f06 0xa645bc80ad029e 0x1bba0a7c31b00f6 0x23720a8c39f0a46)) (q (w 0xa6411089c3139a 0x14c4469814b00f6 0x2f145d3414b829e 0x53c298814b0b0a) (w 0x52e03d829911a6 0x1f4c40985d90eb1 0x1e2c3418cb8829f 0x87e4dd8c9882af))) (q (q (w 0x74e00181d31481 0x6dc0e9829305c1 0xa6422f866305fa 0x1ea0a5c14b00f6) (w 0x14b408841d393b6 0x2de405681d31096 0x1ec48a814b0636 0x52a088c14b0a62)) (q (w 0x18fc4b041d38a5a 0x18444e581c88443 0x74c413818f0442 0x1ec14c87d30eb2) (w 0x5545bc80ad026e 0xd1418d814b0222 0x1e2c5f285f480f7 0x1cbc14587de815b))))))) (q (q (q (q (q (q (w 0x52e13c8a4a8223 0x15e1c9805716ad 0x1d3a047c27f011d 0x10120e9c2c505aa) (w 0x8ec6134221863e 0x10f41428c1c8527 0x2dc39f4299886a 0xf403d80548637)) (q (w 0x101c18d87c2807b 0xfe4275431b8442 0x26c08d8568868b 0x29c41ad8417161e) (w 0x197a1adc15b07ae 0xe3c1b2c3650602 0x101631c886087f3 0x1ec22fcabd0b75))) (q (q (w 0x7b42eb44eb84da 0x232c1cb458580d2 0xd3c1c943978e92 0x175e18f8c3a8b77) (w 0x184622c8319172d 0x10610180410095 0x1a32025c55307e9 0x2f3438543f5831e)) (q (w 0x198e38387ea8aa7 0x1bbe39b82770fc5 0x1502425c5d70c89 0x175c40c48d383d6) (w 0x245640f881b1006 0xa2c3a6807b0ea1 0xd2462549c384fe 0x145ba49cd8e1e)))) (q (q (q (w 0x27d605b876893b7 0x2e524e1c9c30e49 0x15c42e049f7853a 0x78e137827503c6) (w 0x15c60c6806b0c6d 0x22b231bc0b918f1 0xfc4478647049e 0x2816162818f0452)) (q (w 0x1cc20b9c1730b45 0x3fe392873901fe 0x1f62505c0f70eb1 0x1f1250ac7db0962) (w 0x109c3c54a19971a 0x28760c788949437 0x1f8250fc07113bd 0x1844838a21843e))) (q (q (w 0x277a483ca1f0e1e 0x241e48383d71572 0x1fac03083491139 0x1c403c801b0a5a) (w 0x111467e87e4943f 0x10743f186630fe2 0x287c3da8b3f04da 0x14b401380030832)) (q (w 0x288448380290056 0x1fac03080710e1e 0x100412d46638a5a 0x12d434f8c9b1172) (w 0x18bc3a4887d09ba 0xb7457f49078b6e 0x172c59a868c943f 0x289607b873e9443))))) (q (q (q (q (w 0x23624dbc56d136d 0x153c4034a279692 0x13242618815106a 0x211c5e088428a9f) (w 0x18e44b44807907e 0x205644187d28c73 0x2f72517c67d080d 0x7d434d4a33800a)) (q (w 0x24a40518cba947b 0x14e410c4929844e 0x195a29cc4950cca 0x22a43c54a3f81c2) (w 0x16440b748a983d6 0x1e822c8c2830512 0x8a4345849d0a6a 0x1ec64d874c9483))) (q (q (w 0x1d3c0e982cd0ea2 0x1d92521c7470eb6 0x25c1e44a458d2a 0x8dc3a6898504b2) (w 0x6bc3a885c900f6 0x12cc4d286fb05a6 0x156c31786c90cb6 0x165461f84ff0b6e)) (q (w 0x1a7433782290daa 0x12646488c8d1236 0x270c5228427086e 0x1d6c234847508ee) (w 0x1d942b687530e8e 0x8dc1c640978eb2 0x165461f84ff15d6 0xb6a0d7c5290ada)))) (q (q (q (w 0x164411d8a43054e 0x19742298635035e 0x1b9c36485290a4e 0x156c43a87a10d6e) (w 0x1d4c3a3875b0452 0x1d2a0d7c56d1156 0x25c13182291482 0x25e3b2856d0eb2)) (q (w 0x7942b689c30b2d 0x10f439241e58eca 0x6bc21a8724846f 0x79411486d5046e) (w 0x28c434a41af8eca 0x119404b87651386 0x280c3924097835e 0x222c45c41af9386))) (q (q (w 0x13dc13e86b3027a 0x19620f2c5b70c5e 0x2c8211bc0c5017e 0x9663cd80dd01c6) (w 0x98e1cc8a7b127d 0x9f638f81f50fd9 0xb6e18584410655 0x1c7a195c8b114e5)) (q (w 0x38408d438d80d2 0x96612c80c5017e 0x209202dc06f00b5 0x1ec06543c999ee) (w 0x19a065c5cd01e6 0x22244154035806a 0x592033c7bd0e72 0x18242a481658da2)))))) (q (q (q (q (q (w 0x148c5a2851102b2 0x16dc2e987490d62 0x59221bc2c5134a 0x25dc29f41658c12) (w 0x14440ac84370a92 0x1d243588957168a 0x26941f885b70ba6 0x148c10c8369058a)) (q (w 0x5641998a8a82b3 0x1bec29f827506d2 0x19443a48957115a 0xb144d283f10b6e) (w 0x5920acc5230432 0x20043ca8159135a 0xb142db85d31072 0x8663ef88450a46))) (q (q (w 0xb1410c820b0b95 0x37c32942198fbe 0x190a199c0f3018a 0x36c19980e301be) (w 0x207461b85728667 0x10de4cd821086d3 0x1e3a1b4c45106d1 0xbe2220c46d0776)) (q (w 0x1ec56d822f0482 0x61c000422f81b6 0x86c0f0861b0396 0x96c04980130b86) (w 0x8e427f80d701b2 0x22e448885eb0c5e 0x10bc2db86ad023e 0x1ffc3c88333101e)))) (q (q (q (w 0x9fc3d782a7106a 0x1d0c03d87c7108e 0x38c330881c8003 0x17c41f40138c92) (w 0x12b41cc840d0926 0xe142328333101e 0xda4421405f906e 0x120c40e84f10a5a)) (q (w 0x245c02f841d13de 0x1b5c481866d12ae 0x203c2ad86e10e92 0x17e41b83850666) (w 0x1eac0c181bf0575 0x2274488883f0396 0x8bc03d87c70b6e 0x5fc55440938f5e))) (q (q (w 0x73409b863b12f6 0x1aac488883f062e 0x1ec3e385b7113a 0x10743d7872103da) (w 0x17c39081ed0126 0x4c4148333101e 0x203a000c7af0002 0x1f1c00080b70666)) (q (w 0x18c2000c74300f6 0x740004013997a 0x86c16b8cd68003 0xa4c2be85b280bf) (w 0x1a9c356827104f6 0x1714365861d00be 0xeec1e180470b72 0x1a1c48b845708b2))))) (q (q (q (q (w 0x1ffc3c886e10dae 0x20740088c37106a 0x194c0588763101e 0x3cc19980e301be) (w 0xa9c03d87c70b9a 0x600080610e86 0x2884023cbff0d4d 0x24440e581cd166a)) (q (w 0x288412d405f8b6e 0xbec17e82bd04da 0x18bc02f81dd0127 0x2c4543405f8b6e) (w 0x20d43ff833900be 0x43ee807b0f8e 0x8cc4be40d98f5e 0x6340c2813f0272))) (q (q (w 0x8040e581cd0722 0x1ffc3c881dd0406 0x5fe03d87c7106a 0x19bc2dc80bb0795) (w 0xfac1a680590bb6 0x15bc3d180ef0b66 0x1a340c68185186e 0x2440bf82fb057a)) (q (w 0x3cc02780e700c2 0x1f1c3ff87910162 0x1b842f7807d00f6 0x1b5c48b85b71222) (w 0x7440e87dd0ec6 0x16dc317809280b3 0x96c13d874280fb 0x172c51081850d8a)))) (q (q (q (w 0x1f1c2db862f0d1a 0xb3c3ff883500f6 0x16402f806d00d6 0x1ec3e388350ffe) (w 0x1ebc06c87dd0ec6 0x1a0c3b140598002 0x15d2049c39f003a 0x15e42bb843703ba)) (q (w 0x12a41cc841d023e 0x211c3ff87910956 0x20a43a1807b0f8e 0x96a06cc0010126) (w 0x4e445c816d01a6 0x15e42bb8a9f15d6 0xb3c57481dd0b66 0x27f419787630aea))) (q (q (w 0x1ffc3c880d908ca 0x1b5c48b85b70c5e 0x211c13f88370fba 0x20a43a1807b0f8e) (w 0x1ebc00080590126 0x27bc19f84ac81a7 0x36641b848313fa 0x1c8457088531085)) (q (w 0x12a41c2844513de 0x1f7441b80d301b2 0x402c80931052 0x26ac3d740018f5e) (w 0x1f7447081c880b3 0x1fbc3d782c1035a 0x1ebc0ef88610002 0x43a488e90fde)))))))) (q (q (q (q (q (q (q (w 0x411a87ee81a7 0x10340a440d98f5e 0x31c2fe80d5101e 0xd404181cd0162) (w 0x19b447486250b82 0x16dc06985e10bd2 0xa043e386e10e92 0x3641368277050e)) (q (w 0x7a441a87910672 0x1d0c39081010f5e 0xd661980010fde 0x43f7801d00b1) (w 0x37c49e88a080b3 0x1f1c5a38b490ca6 0xd402c826d04ee 0x1fbc3a1801d0f5e))) (q (q (w 0xd629780018002 0x202cc27f04b5 0xe7c34140838a62 0x356217897481a7) (w 0x262a06cc52f1085 0x182416989a5047a 0xe644e9884281df 0x1d0c4fa880e8293)) (q (w 0x10742678847088a 0xbf41368083107e 0x12a20b6c0931052 0x8a4373816d0942) (w 0x24c41482fb057a 0xd7a0a4c1491086 0xf94292827904ea 0x2bcc2d985b51316)))) (q (q (q (w 0x2ac2328775062a 0x20dc41a87910952 0x210c0498829003a 0x8a437386470fde) (w 0x302c3d3872082db 0x20dc37d8aaf03ea 0xe6404180931052 0x1fbc421816d02ff)) (q (w 0x5260a482290d6e 0x5b604984ad1051 0x1fbc6428c330925 0x1b9c4de85dd057a) (w 0x11943b182290d6e 0x20a425588430002 0x1c1a0a4c1490126 0x24c414827f1732))) (q (q (w 0x1d0c4238083107e 0x61c4f7816c830f 0x24c41481490612 0xcfc605416d906e) (w 0x20c0b683990f52 0xd601a81491086 0x52604984ab1051 0x1b9c3ba89bd01b1)) (q (w 0x40a484650452 0xd43e3807b0fde 0x1adc0bf80d88293 0x1ec3f780010452) (w 0x3660a480350f8e 0x210c40385230749 0x44b4826d0a5e 0x1adc06c87ef003a))))) (q (q (q (q (w 0x1f1c03d80830452 0x11fc2ee40d9806a 0xf9427c87630cba 0x5241cc8ba50f52) (w 0x14bc390884301de 0x1b9c06c81f503e6 0x1f1c03d87ef0452 0x20a4041883f006a)) (q (w 0x20dc000801d0126 0x63c887ff106a 0x1e7200ec07b1301 0x1aaa01ac07b0a62) (w 0x14dc4474083885e 0x24e3a4887d17c6 0x123435d86970955 0x1d1427b872d0282))) (q (q (w 0x255c34b40d98e62 0x13dc2cc86dd0956 0x14bc00d80d906b2 0x1d1439e89eb083a) (w 0x182a06cc11d088a 0x1fc380814103da 0x1ec297897f0e5a 0x110c1c0811d01b2)) (q (w 0x1d1427b873d13d6 0x21b203fc73f088a 0x1d1400080d98ada 0x111439f841d00fe) (w 0x326c64b407f8a5a 0x22ac360859308da 0x17440f881891502 0x1adc29188b30daa)))) (q (q (q (w 0x5263a486b10452 0x25fc38081ed10fd 0x1c9c0a4873713fa 0xd8439e873b0e66) (w 0x1cac3a0807b0e5a 0xe743e7416d8e8a 0x7c4141828908da 0x7ac34a87a10df6)) (q (w 0x103c059417f8a46 0x17c456b8c871802 0xdec11381d70e52 0x524396817f0002) (w 0x5b439880e30e6e 0x1ccc39385310e56 0x10fc221841d0e76 0x27ac1b084450e8a))) (q (q (w 0x134c03f87410e7a 0x41eb8a6c8293 0x1d144d2856b0ada 0x16dc2e9872f088a) (w 0x26d403f87410292 0x21d20b6c1490e5e 0x214c487417f859e 0x148c3be8724830f)) (q (w 0x1cbc0b68737069e 0x52603f87410292 0x25fa0b6c56d1349 0x15ac38080a7023a) (w 0x10743d4886d0746 0x12ec3a0873d13d6 0x11143a284f700fe 0x36203fc1490e7e)))))) (q (q (q (q (q (w 0x42228745083a 0x1fe0a4873f00fe 0x23b206cc9bb09d1 0x3620a4cc0701be) (w 0x14bc18b87410746 0x23b407187370832 0x1fc0a4870101be 0x1cc40f583d48293)) (q (w 0x1fc348873f0e5a 0x6fc0328c02837f 0x1cc432a81490e56 0x1ca20a4c0db0e52) (w 0x524380885f01b6 0x6fe29687408293 0x27f20a4c0df0291 0x47425441df98ee))) (q (q (w 0xb0c452800100fe 0x1cc439680e10e4a 0x13c5c081490e5e 0x86e4ff87288293) (w 0x8be0a488ed01e5 0x23b411783cf0435 0x292a0a4c07f0292 0x174210dc2c51532)) (q (w 0x14b439f422f8962 0x1bec2a1874109ee 0x435b88750a36 0x11941cc811d0452) (w 0x1a0425484ad13fa 0x8f60a4807f0e7a 0x14bc39581ed0075 0x22ac3a0852d0e7e)))) (q (q (q (w 0x47201dc0010ada 0x1cf401d81df83be 0x12b41cc84a908ca 0x1fc3a2823d0e02) (w 0xa746738c608077 0x1bc40ef87ad0dda 0x1fc39e84ad0156 0x1fc254803b0292)) (q (w 0x1cf40ef84a88077 0xdd4376423d80fe 0x1c9416788a484e3 0x1ec396823d0002) (w 0x12b401d872f0292 0xb9c447403b80fe 0xb9407f407f8d1a 0x2cbc0e182aa847b))) (q (q (w 0x2c6c00041c3842a 0x217c06e872884f7 0xa0639c80fd01c2 0x21c1cc81dd1339) (w 0xa0e27a81810112 0xe641d980d90e81 0x18ec18b8325004a 0x1a1c57181be850f)) (q (w 0xa1c09b825d0c5a 0x410a873908d6 0x1caa0dfc07b0e5a 0x1ec396852f10f6) (w 0xa1c2b98740850f 0x1ec396821508d6 0x2c402881bf0e7e 0xa0c06f872f01e6))))) (q (q (q (q (w 0x217c037804d0002 0x176439741bf8e72 0x1cdc0df872901be 0xd420dfc85f0e52) (w 0x1b84247866d083a 0x3cc03080a3073e 0x1c9423581bf017e 0x1cdc39c823d0e62)) (q (w 0x161438b41bf8502 0x24fc3d288250f7a 0xa0603d84e0847b 0x2d0441284f700cd) (w 0x10bc40f40679056 0x102420583c10e6e 0x2e245df84ac8507 0x1ec050852a850f))) (q (q (w 0xa265d2801e8143 0x15d2149c90b0001 0x15a400042ab80f6 0xee4257854d05a7) (w 0xcce2e680e6864b 0x15219cc3b9145d 0xd4620e84450bce 0x51609e81450d89)) (q (w 0x318a0b9c1730001 0xaf416e852f0102 0x2060fb81fb03ba 0x22fc297887f18c5) (w 0xd7c14e8d0e86bf 0x7dc0ff808105f2 0x22ba040c1dd03f6 0x25ba0fdc24105ba)))) (q (q (q (w 0x44478c7511f6 0x1474136852d1216 0x7ec15d818300aa 0x32c404280f30162) (w 0xa7412080e3173a 0x7745c782dd05f2 0x7ee03d80810036 0x31c4019891d1421)) (q (w 0x132c2688313099a 0x2d0c00981b30a5a 0x1540588b070576 0x1ec0bb82a305e6) (w 0x23d403882068067 0x36c15d80130366 0x20401980f301be 0x5dc0fd82a305e6))) (q (q (w 0x2dc353403380f6 0x1ad429688e282ef 0x6ce1d1821f0f86 0x5dc3dd84730aa6) (w 0x2e4a179c07b04da 0x1a9c1afc07b179a 0xbcc03080f30162 0x9b4040801b00aa)) (q (w 0x7ec019820900f6 0x1684226403381c6 0x134418984cd1712 0x221440c42f3973a) (w 0x22140004369926e 0x1ec02a85e706eb 0x80c43f871486f7 0x14b41bd8ce91036))))))) (q (q (q (q (q (q (w 0x19f4203876906d2 0x1540ee86e10dae 0xe8c2c2436980f6 0x15405b836886f7) (w 0x11cc0d9436980f6 0x1eec5e6870b06be 0x1545c4841d06d2 0x38c15a82bd0036)) (q (w 0x2040fd82f905be 0x16ba040c07b0066 0x2efc0428203000e 0x38c179808110de) (w 0x1ec01982f905be 0x16a442e403383f6 0x1d24358850f0f1e 0x276c0004081869e))) (q (q (w 0x7ee17b87da8367 0x21c2179c4610f95 0x1bca1b4c46f0a4e 0x33e21c8c789105a) (w 0x1a9a1d2cce90402 0x82407983b38162 0xbe413680610576 0x113623987a28797)) (q (w 0xf2e1af8c650795 0xd3c098844d17d1 0xf2c41980e3074a 0x113623986d28797) (w 0x318c1e582bd17d2 0x115e10183a50402 0x115c361818f03e1 0x80c6318523074a)))) (q (q (q (w 0xe0c4e844578402 0xb3c31e89af12ae 0x2fa407186c312c2 0x774631852308ae) (w 0x234222bc2010406 0x9b4638855b0282 0x2c417082f90a5a 0xd7c03080f301c6)) (q (w 0xb8622b82030402 0x1dec10a81c710c9 0x147c15a808c88d3 0x15042908569129a) (w 0xee422c834b0706 0x1b842b786b70d0e 0x147a046cc2d0452 0x45c1a5838313c2))) (q (q (w 0x1adc34380c508b2 0x242411486e100aa 0x37c239808d0002 0xe940798be901b6) (w 0x1a445f845705c2 0x1840ee807b185a 0x23416f83ca811b 0xb860348340811b)) (q (w 0x23609781290119 0x223c09c86c50639 0x1c7c046870d031e 0x1ac03687190e22) (w 0x8040d581dd00d2 0x138a046c12f06be 0x3cc17c80b104da 0x6dc030852d05c2))))) (q (q (q (q (w 0x804097835f011a 0x2c4234408d80f6 0x123a094c06101e6 0x252a0dbc7bd08f6) (w 0x21afc4450b06 0x1584000438387ae 0xf2e2af8000874b 0x21ebc5630001)) (q (w 0x12e400044598ace 0x8ae115800088d3 0x223ac55d0001 0x15141f144778aae) (w 0xf461e8800087c7 0x21eec3dd0001 0x15fc0004227844e 0x12662a284bc891b))) (q (q (w 0x2250c5451421 0x2cc00044b38dbe 0x12e654980008167 0x225eca910001) (w 0x212400044e192e6 0x13c62a28aa489c7 0xf82287c5451145 0x151419f43e18a8a)) (q (w 0x146e36d8000867f 0x228ec54515c1 0x15144cc45279642 0x15262a288728a57) (w 0x22a6cb030001 0x151446a455396d6 0x15765b280008aaf 0x22afcbdb0001)))) (q (q (q (w 0x29c00045619882 0x158e2a28c2a814f 0x2fba2b3ca350001 0x15144bd45698a8a) (w 0x161658880008aff 0x22cbc8790001 0x32ec00045478a8e 0x9162a282448b53)) (q (w 0x133a2e4c54514ad 0x151431944cf8a8a 0x176e2a28b168b9b 0x22f0c54517d9) (w 0xd8c00043818702 0x4ee2a2813a86c7 0x2277c54509dd 0xf9c000433d867a))) (q (q (w 0x17ae2a288ea87cf 0xcb20b3c54502cd 0x1594000432d8a8a 0x47608e80008acb) (w 0x20adc15b0001 0x151424245d98bb2 0x17be2a2898e890b 0x22f8c5450c75)) (q (w 0xbd400045fd998a 0x16062c0800085eb 0x1c2204cc5450131 0x53c000460b8a8a) (w 0x75e0eb8000829f 0x2018c0310001 0xbc000461b9232 0x12e2a2804a805f)))))) (q (q (q (q (q (w 0x21adc35b0001 0x198c000461d943e 0x153e2a2854e8c4b 0x2316c5451465) (w 0xb6c000460f8c1e 0x96612c800085b7 0x2319c9290001 0x1514138400183be)) (q (w 0x9c6426837083bf 0x7621b8c8150fc9 0x1e403b8783017a 0x151605e80f283b3) (w 0x1f9431ac1f512d1 0x764083826d0e2e 0x1ec3f2854500ea 0x7665a783e2820f))) (q (q (w 0x15ca14bc2971055 0x247c11283e388e6 0x1e4c06f852f0d12 0x9dc4c5454581b6) (w 0xb3c28682ae8c77 0x7e400542af88e6 0x9dc397400b83fa 0x14361cf899c83fb)) (q (w 0x18f63a484b11945 0x1d420f8c1f10fa1 0x1f622e7c7ed0b9e 0x1eca321c7db10a2) (w 0x194e3ed87d918de 0x1fac3f68c6f0f69 0x198e1cf86f48cc3 0xc72341c8cd0fa5)))) (q (q (q (w 0x15ac360431d842a 0x3e445e469787ae 0x1ef420e874d0e5a 0x1ace20e88cc8d57) (w 0x1ad606285eb01e5 0x228235dcb0101c6 0xa1457546c58586 0x1a542d8859308fa)) (q (w 0x1dac1678c3902fe 0x1f243a6841d0f6e 0x1ecc11486e70daa 0x1aec222803b0d97) (w 0x1ef407c86b28d77 0x1aee396874d0d76 0x1cb2368c2bd10c1 0x2b543da46db9722))) (q (q (w 0x118c1f983e08dbb 0x27bc241892d07c3 0x19f42f387bb0f82 0x1aec02a841d0dc2) (w 0x6de3a6841d036e 0x1db41f9c0790035 0x38c02780dd0d32 0x16dc2e9851d01e6)) (q (w 0x1eec239890888c7 0x2c435589ef08c6 0x1543a687c1036e 0x11f462a41b78d76) (w 0xbe415e80ed0b62 0x8fc0678285019a 0x1f243db876b0e5a 0x1b9c2f6874d04da))))) (q (q (q (q (w 0x8a436a859302d6 0x1a5435d80551872 0x33620e81b70f92 0x1eec07186cb0e59) (w 0x19f406681b70bce 0x1aec02a841d0dc2 0x3b6481855a819b 0x13d42f841b78bce)) (q (w 0x11662578458850b 0x16d2231cacd0f79 0x22e42bc86e715d6 0x1eec23986c10452) (w 0xbec13680e3057a 0x1edc3b582fd0aea 0x11543e4841d07ca 0x1ef43e083850952))) (q (q (w 0x11f63a6872d01f2 0x7745e68233086d 0xf941cc87c908fa 0x1ef422a84ab070a) (w 0x1edc3b5872d01f2 0x1d3436d874d0f82 0x118e231874c88fb 0x1ecc282852d066d)) (q (w 0x7fc01985810f32 0x1cb42328203179a 0x33408e81910612 0x118c23e84830156) (w 0x2e7c14440338e9a 0x33408e81910066 0xc3c241837d0156 0xce231847d0f82)))) (q (q (q (w 0x1eec36980370f89 0xec45d289fd07fa 0x11943e0861513de 0xaf4019846308fa) (w 0x13f460b403785f6 0x8a455386c10dce 0xe6443a8001157a 0x1edc3b5848910de)) (q (w 0x118c23e84650f82 0xbec15e826d0066 0xdc151815f0f92 0x102144c2fd10ce) (w 0xa244fe84810762 0x219c01b89630546 0x118c23e87c105fa 0xe6421b40378066))) (q (q (w 0x1dac24483e510de 0xcc231847d0f6e 0xdc5e6823303ba 0x3743b640418f92) (w 0xd1c04480710513 0x38434083b10372 0x11f43e0804113fa 0x10601b803308c6)) (q (w 0x16bc4fe80030665 0xd7c4fb83b1010a 0xdc5e680410c2a 0x118c23e87c10066) (w 0x1d3436e874d0db6 0xde10483d68067 0xf5a020c3b90795 0x5ac36741b98772))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c5b686648613 0xcde1cc849c861f 0x1d921afc10501fd 0x199450d8297852e) (w 0x11f64c587ca88c7 0x170a0b9c41d02e5 0x95c12d80950472 0x941a384128473)) (q (w 0x2fc58640258112 0x70e17381c28903 0x1f92173c1051415 0x3fe07f82e717f2) (w 0x1c543ab80f50e6d 0xbe413686a685cf 0x147642f8988893b 0x123a2bac52d1391))) (q (q (w 0x3ec5f445939786 0x1faa07dc7e9117e 0x9c44ac84d90be2 0x2674488866d09ea) (w 0x1e741a485b70dc2 0x184059870f0746 0x25e4014802b004e 0x19ac3f1402780e2)) (q (w 0x18431287ed01c6 0x16be038870f0746 0x1fac2d782851339 0xac03087b5113a) (w 0x25e43ce83490052 0x9c038870f0746 0x159429340279302 0x1ef2293c0e3050b)))) (q (q (q (w 0xca425d83810cc6 0xcc20d8317064e 0xd2c29383830f82 0x3142b0841d02b6) (w 0xa260ad80530512 0x192201bc56b006d 0x2f4c3de84650066 0x1db2144c7c10512)) (q (w 0x1584307809b01c2 0xfc442e42898512 0x13d42864327877a 0x219c17c81dd137e) (w 0x23343de429d853a 0x9fc34a434b8066 0x1f4c6728682877b 0x8d614582348a1b))) (q (q (w 0x1b82176c27905d9 0x3843b845279346 0x92c46e456181ba 0x74c4eb424b85f2) (w 0x16be239896c8acb 0x1084215827302dd 0x1e14260886d187e 0x245c43184f70ff2)) (q (w 0x7943a489570dae 0x2a9a0b7c55b139e 0x164461f41e58732 0x18f2139c4210856) (w 0x41439e44218a46 0x202215c7e9020b 0x17ec63884b10782 0x14bc2a285311066))))) (q (q (q (q (w 0x205c098812d0266 0x20626584d10ace 0x1e3c23286f71125 0x6c3f482290d6e) (w 0x17ec40b83c10102 0x159c09681330262 0x9ca040c4cb09a2 0x1074250883b0ac6)) (q (w 0xf1c431891712ae 0x31c42ad86d70e92 0xc4c04088330a5a 0x1fe43c284cd0982) (w 0x4c42fd88170fd2 0x13442b3812d0266 0xd6416440818996 0x20ec35f84a084e7))) (q (q (w 0x21d426683130622 0x2043ae847305aa 0x4c4099812d0fd2 0x132c2688567102e) (w 0x1fa430c898a8103 0x9b40988133025a 0x2043eb82c512aa 0x4b409981310fd2)) (q (w 0x1344265851a86b3 0xb140b645918626 0x4b409885910fd2 0x1f5c1ac883b0266) (w 0x9b416443598102 0x8a400d85db0c8e 0x4b43f4852f0a5a 0xd6441981310266)))) (q (q (q (w 0x1f5c2c887e9058a 0x4b409981310102 0x9ce16c827286b3 0x1c6c0fa869b0eb9) (w 0xb14139801b180e 0x4c4099812d0fd2 0xd64139c7d7018e 0x5b441940818102)) (q (w 0x9b44aa8af486b3 0x1646098812d0266 0x28b22e1c2c51149 0x4cc09687e90b22) (w 0x2042db86510262 0x4c43f486190eba 0xd62040c133025a 0x21840f5801b0a5e))) (q (q (w 0x29c1d0883b0fd2 0x4cc265808109a2 0x1d721acc131025a 0x1fa41ac85db85aa) (w 0xd660988133025a 0x4c4096898b0fd1 0x9342c885db0266 0x4b409981310fd2)) (q (w 0x179e07180808bb7 0x4dc58a831f1289 0x156c13689cf1926 0x1f042988c711316) (w 0x1fa43eb82c50bb6 0x4cc09883590bf6 0x6a1acc5e7025a 0x1f5c16283591142)))))) (q (q (q (q (q (w 0x4cc09687e90bce 0x8242e543598262 0x1f5c16283590c36 0x4cc09687e90bce) (w 0xb142e543598262 0x159c30d87d70412 0x4b43f484d10996 0x1d722edc1330262)) (q (w 0x176c27884650bba 0xc4c188852f1066 0x4b436b89170fd2 0x13c604081330262) (w 0x8b20b7c56d02dd 0x186c1c483dd01c6 0x20ec0b7822d8266 0x20427887c10542))) (q (q (w 0x4b409981310bf6 0xa86298882e82df 0x30fc150416f82de 0x156c43187e90b22) (w 0x132c26880a70ac6 0x4b404081310266 0x29e0b783a11076 0x5bc053854504e5)) (q (w 0xd9c1628890814f 0x6c0f580810b22 0x4cc09687e9014e 0x2d2450940a78262) (w 0xc3409980fb01ba 0xc4c1888131025a 0x20605383590102 0x4b43f4810510c1)))) (q (q (q (w 0x20441181310266 0x326064862c814f 0x29e00d81eb014d 0x4c4099812d0855) (w 0x324207dc0811046 0x130429180ef146e 0x20441187f90f0a 0x4cc09687e903e6)) (q (w 0x14bc419416f8262 0x220c529801b02de 0x20441187e90a72 0x4cc098812d0fae) (w 0x8a432386b7020a 0x1fa4040882318e2 0x14c40998131025a 0x4b43f482c5014e))) (q (q (w 0x15143eb81310266 0x20442b8822814f 0x5be114868b01f6 0x234c29f83a90611) (w 0x1fe43c284c10b5a 0x22840f580811046 0x4cc09687e91356 0x8a435b80fb0262)) (q (w 0x29e0b780a70036 0x208c07dc47b0eb9 0x187c0e8416f8102 0x4c40968133083a) (w 0x208c2fa80a70102 0x1fa4082816f0102 0x208c0988133025a 0x4cc67740818102))))) (q (q (q (q (w 0x1922053c131025a 0x17ea053c0a701f6 0xa8c12d83a1016e 0x4c4096813304da) (w 0x1ec05388230f82 0x227207dc73d0102 0x13dc4a2899d070e 0x273c0a08b151396)) (q (w 0x1ec00d87c10ab6 0x16dc31780fb0102 0x1ec00d87c10282 0x277420441058102) (w 0x17ec20e80b7026e 0xe8430f873d01f6 0x132c099883b162a 0x1f042668131025a))) (q (q (w 0x204053882300f6 0x8242b1861a81f7 0x4c409681330d4e 0x5be040807b0f82) (w 0x28e401f8b6111ed 0xc3409980b104aa 0xc4c1888131025a 0x746040807b0f82)) (q (w 0xca40e8816f1349 0x9fc15e80d51012 0x1f04099873d1242 0x156c48180fb0b12) (w 0x20403d85b70c5e 0x133409b84f3062e 0x115c0e6416f8996 0x5bc4e58aa905fa)))) (q (q (q (w 0x240c07d85890546 0x16dc2ad89110c5e 0x14b4419801b0266 0x20403d8105105e) (w 0xa8c4af40fb825a 0x5be29880fa820b 0x12b420e8229154d 0xc3438d83b50746)) (q (w 0xe8441d80810622 0x13dc08280a71046 0x20ec04080fb00f6 0x31c405388230742) (w 0x4cc096813102de 0x10741068408820b 0x3ec64c88bf095a 0xe6418f855b1206))) (q (q (w 0x17ec0b78c71081a 0x232c09681330262 0x41405388230e92 0x132c116851a83a3) (w 0x20403d831309a2 0x2c448e420d820a 0xc341da80f3095a 0x17ec05388230622)) (q (w 0x4c40b78c71020a 0x7440308133025a 0x1f5c0718816814f 0x301c05888a511fe) (w 0x156c48185fb0f82 0x5bc638807b020a 0x834099812d0262 0x3ec0538c85057a))))))) (q (q (q (q (q (q (w 0x3b420340818102 0x3ee4d587ca814f 0x4162b281d30f95 0x12c42ad82151755) (w 0x4b634486450ee2 0x20e39880830fe1 0xf7c18583f70d8d 0x2ee204fc09f1452)) (q (w 0xb84584406580ca 0xc52098c88f0b6e 0x20442a41338102 0x74604089ea82df) (w 0x27ba0e9c08114f1 0x204006420d8102 0x1e0408006801b 0x112a116c0810dd5))) (q (q (w 0x2045d242558102 0xa860408b7a84e7 0xdb2184c081188d 0x2041c0430b8102) (w 0xc4604089fc861b 0x1152189c0810bf9 0x20433a43158102 0xdb60408bce86b3)) (q (w 0x18c217ac08105e9 0x2044d343818102 0x4e04080128713 0x18521c2c0810709) (w 0x20400043a18102 0x2e040800a8003 0x162040c08117a5 0xaf41fa4059816e)))) (q (q (q (w 0x1e0c06e8c688753 0x1dc03c807500ae 0x209c370866d00c2 0x315c4f3855c80af) (w 0xbec058809d057a 0x1ec3de80f305fa 0x209c3e9855b119e 0x7fc43f8716813b)) (q (w 0x276413809d03ba 0x38c409895b0c95 0xf7402b809c87bb 0x77415e858c80af) (w 0x27613682fd05f2 0x7740ff893f0df5 0x209c02b826d05fa 0x21841f88c8e80af))) (q (q (w 0xf764d289c11316 0x4bc14a830904d1 0x6c0c785148613 0xf7e3e683050602) (w 0x26b21fbc0b70e65 0xc1435e440d858a 0x149a215c9970606 0x112e3f9830305fe)) (q (w 0x115618282ff133d 0x1fea22bc1ad1559 0x27ec3fe852d08aa 0x199c33486af139e) (w 0x1fd2260c3050602 0x12ac07184650ade 0x213c1c787f70732 0xc0c18082ff0982))))) (q (q (q (q (w 0x1a1c22d44c18f3e 0xc0c18087f50dc2 0x115443e87488997 0x132c14284690ff6) (w 0xf7c3fe879f049a 0x13043e6842b0982 0xbfc1fb852687bf 0xc0e1ef87f30606)) (q (w 0xe3c29a852f02c5 0x273c46586b109b6 0xc0417f855b0e92 0x14c43fd8303060a) (w 0xbfc1cb41638606 0x31c22542ff8602 0xbfc03080f30162 0xc2a0b1c1630f6e))) (q (q (w 0x250217fc30913c6 0x26e435381b70ad6 0xc0e1398a7a8603 0xc16284818f0b9d) (w 0x1f821cbc9e3000d 0x7e403943df8096 0x7e61a388fc80e7 0x7420bbc1770e71)) (q (w 0x27540e8434792fe 0x1dda1fbc38306b6 0x8fc4d5442b81ee 0x1ac2dc42e585ca) (w 0xe5a035c16300da 0x15ac1d243098612 0x1bcc22d43978412 0x44c56087888897)))) (q (q (q (w 0xf244054455821a 0x128e21484a288d3 0x172a0e1c2e90385 0x9dc21544c1911a) (w 0x13360a080588997 0x171a268c1630b89 0x58c18344f182c6 0x114e0b18452860f)) (q (w 0x1972279c1631235 0x58c2dc451582c6 0x14d60b185bc8a37 0x1a4a29cc1630ecd) (w 0x58c32f456382c6 0x16460b188f08b1b 0x2a7a2d6c16315d5 0x58c64645b982c6))) (q (q (w 0x17160b18b1e8b7b 0x32422e3c1630ce5 0x58c59a45cf82c6 0x83e0b1820e8bb7) (w 0x65a108c1630421 0x58c2c3419782c6 0xa660b182988b0f 0x288203ec16300f9)) (q (w 0x58c0ac45dd82c6 0x10de0b1843682b3 0x51202fc16300bd 0x824353414582c6) (w 0x1b0401b86a682c7 0x2c420e840f006f 0x179e03d8bcc881f 0x1592075c07b01d5)))))) (q (q (q (q (q (w 0x1ec2184565854e 0x17b603d8a0c8863 0x17ee3e588a50f69 0x1fb43ed814b1089) (w 0x113c4a2414b8f8a 0x11d40b4444f8e0e 0x1e1c2c345fd8976 0x100605c84010a72)) (q (w 0x1adc0b582bf11cd 0x8a44ce896910c2 0x1b842a58a2e857f 0x9fc05b811f0d4e) (w 0x185606f81048a73 0x1b64110856b0081 0x8ec19a892a8083 0x1a2c17782f1033e))) (q (q (w 0x182428a42218c8e 0x15040d88220866b 0x2da414741b18a86 0x28fa110c0f9092e) (w 0x88406e80fd10be 0x37451f422181f2 0x33c12e428f90be 0x6a067c215165e)) (q (w 0x11c452451592be 0x27dc6774047842a 0x3e4679874f19ce 0xcdc49c46198442) (w 0x2fc02f817d01a2 0x18403a86570036 0xbf41a1805b12b6 0x2fa464481bd0402)))) (q (q (q (w 0xcc114829d0d16 0x33cc42f849700f6 0xa3c3ad82210c32 0x33a068c0fd01f2) (w 0xf5a0bec62f0282 0x3f20dec2490482 0x3460688497037e 0x2d620dfc03b0e71)) (q (w 0x22942cb422190be 0x204c3ac82cf08e6 0x34403d80330fa6 0x24110851d01d6) (w 0x6fc3ac80f50e2e 0x14b4302424981a2 0x15d441341b38366 0x28c00d81b3063a))) (q (q (w 0x12043c180f300ea 0x147411087d30492 0x1d6407a871710be 0x3440df807b0066) (w 0x146c26485c08367 0x8540c2818d0aa2 0xef43ef4249821e 0x6345988248851f)) (q (w 0x4fc09c828f030a 0x244436481cb039a 0x156c119811d083a 0x3425584ad0b6e) (w 0x7741018201010a 0x2440518a2b0556 0xccc073806101e2 0x19140be85b6801b))))) (q (q (q (q (w 0xa1418e86890a5a 0xcc06e85610236 0x6fc03d8033001a 0x3642f81b301a2) (w 0x1a241dc852d14fd 0x21d41f1856f0cb2 0xe142af408588e6 0xaf416e8085023a)) (q (w 0x1dfc08d8b9d0576 0x89406d811701c6 0x904116408590be 0xad417d82f90406) (w 0x6cc0068ce7010a 0x1f7c03683be801b 0xc5c2cf8395051e 0x147c20982c709ca))) (q (q (w 0x19b434384930fb6 0x1f543b786b70dce 0x11c11486e10fa2 0x119408e855707fa) (w 0x239413981d10952 0x2c44778399075e 0x37c028804d173a 0x14c03780e101e6)) (q (w 0x6fc03d8033001a 0x1d3a006c1b301a2 0x17a042c70d01ea 0x9fc383409180d2) (w 0x1d7c296876081e3 0x1a40f6889d10a6 0x21403d80330e06 0x4e606881bf001a)))) (q (q (q (w 0x40ef817f0e45 0x5f625484ad08ca 0xa041558b8f11b5 0x3d40be8445045b) (w 0x2140d981c10272 0x4e606881bf001a 0x162443a8473012d 0x47c2bc843682fb)) (q (w 0x1d1c381841d03da 0x119423684730952 0x1c0c0f682108483 0xd0411c42498e8e) (w 0x22fc38f815f0a5a 0x15dc12480f50e0a 0x16cc26385290af2 0x9fc12085b51382))) (q (q (w 0x18bc11486e70d6e 0x5f403d80330b6e 0x90608e84aa8473 0xb9c0be82390732) (w 0xb7416f82bd054e 0x7042c481b30502 0x3440df800d0272 0x1c8a11cc13901c6)) (q (w 0xa1a124c76501ea 0x3440df8249088a 0x6cc09c80e3001a 0x5fc04b400d8472) (w 0x21400081df0492 0x6fc006801b0a8a 0x12a423284ad01a2 0x11c20741398366)))))))) (q (q (q (q (q (q (w 0x151404280f30162 0x6fc222824904fe 0x6c03d803301a2 0x2160d98139001a) (w 0x111404281d50555 0x6c2a281b30272 0x6d40ae4085801a 0x32140ff807512e2)) (q (w 0x1514042885f12be 0x3603d800d0036 0xe14340853106b1 0x2160ff82ab088a) (w 0x346254868106b1 0x48209cc3470951 0x25bc67d41218b7a 0x6ce35c838082bb))) (q (q (w 0x8e620c860b0835 0x22e43f881010e45 0xec22284f5047e 0x1c401481030be2) (w 0x1a4420e800d01e6 0x143a124c0c50652 0x1411c824901c6 0x9a124c329018a)) (q (w 0x1400680f30caa 0xe8c30b4287818a 0x1f2c38787e30fda 0x1c7a147c34900c2) (w 0x40438687150dfe 0xec00d8349051e 0x3cc081806100f2 0xa1c062800d10be)))) (q (q (q (w 0x106c1c1852d051f 0x92612480c50652 0x31420a85570951 0x74424185ea853b) (w 0x60c04c84aa858f 0x244416383490396 0x40c0e880610b6e 0x59c5af4099801a)) (q (w 0xa403080c512d6 0xd2407180790036 0x6c04c85b71222 0x40c015829d00f2) (w 0x17ac124800d00e2 0x1c3c07a87508057 0xac0794079816a 0xaa4386402b818a))) (q (q (w 0x40413b82eb04ae 0x1faa04cc3b7038e 0x73444e83410202 0x191c01981310132) (w 0x16dc31789110452 0xa3c0c1851e8133 0x18455c81cb08ea 0x244404c80f30c02)) (q (w 0xa1c1bb82490b6e 0x22dc1da836f02b6 0x400d83490076 0x34081802b018a) (w 0x1a94383400190be 0x1894080871d0e46 0xf3c53d841d051e 0x924079811d0052))))) (q (q (q (q (w 0x1b94000802b0076 0x3442f8103018a 0x10fc25d84b28003 0xe0c04083f7088a) (w 0x217c08180010c1e 0x3406282490056 0x195c07b81488003 0x400680e113be)) (q (w 0x3dc630402981ba 0xae0938125141e 0x343c1835f11b1 0x38401480dd0002) (w 0x26618287ec8053 0x3fa07ac1051149 0x5e40214101801a 0x4ca045c0890116))) (q (q (w 0x1e401d4131918e 0x1fc20adc101001a 0x5e63e5875102fe 0x5e407b88750ec9) (w 0x342558465020a 0xec2568241088a 0x283c07b8be882f3 0x3446c8127024a)) (q (w 0xf4a0e3c9010002 0x147c6314241817e 0x283c0f5895d1132 0x45c3b88127024a) (w 0x6c12088d90236 0x9cc0e3806100ea 0xec1cc8001001a 0x5e41d78beb03a2)))) (q (q (q (w 0x46e0ad81010052 0xec429883590951 0x28120bcc3af03a2 0x3dc0d1876103d6) (w 0x7ac1b341c785e6 0x14b4539424984ee 0x71c12485fb07a2 0x9cc1d880330052)) (q (w 0x2420881050076 0x6c1d781d1001a 0x4040ad811b02f2 0x74402e808a8013) (w 0x1bc00084ad0886 0x4040ad811b0012 0xa60ed801a8013 0x37c004405d83ba))) (q (q (w 0x36c32a88d88203 0x404000800d0012 0x26012808a8003 0x3609582050685) (w 0x9648389330ab5 0x482080c9e90ec1 0x11e42c6411b8af2 0x31420c8761062e)) (q (w 0x105a090c4511062 0x48434483d9017e 0x1994370866d01c2 0x10cc20e839f0202) (w 0x1d0424b8bc70872 0x48408088cc8243 0x4041cf82308243 0x2142090c1211036)))))) (q (q (q (q (q (w 0x6a00bc0170032 0xb1431d412b8336 0x974104832482b7 0x1f0a0bcc1410286) (w 0xda0cdc7bb078e 0x1faa0e3c6e10672 0x256c2fa41db8ed2 0x2dc481817a840b)) (q (w 0x22920cdc19b0ab6 0x10941b24249857a 0xc7c42b839f083e 0x1f643ea8683121a) (w 0xa3e1468682850f 0xf7214ec3c50a4d 0xe7c31342c7858a 0xb7640f8841108a))) (q (q (w 0x1ecc3a681510f89 0x1ecc16387c482a3 0xb9e3da87bf0ed6 0x1a7a192c16502b1) (w 0x73219bc4b509e2 0xa2c215433983d6 0xd6655d84e8868f 0xd9626284c70a7d)) (q (w 0x18321b7c0d50e61 0xb0c273437789a2 0x131c51d43818e9a 0x12bc1d243af898a) (w 0x22d4292856b0a22 0x43419143bd8316 0xf1613c8218877f 0x113a1e8c64b1025)))) (q (q (q (w 0x59c052813704da 0xf4e06489c9065a 0x62e0c585250a21 0xd6a1eccc0d0a85) (w 0x67c42b841d08ca 0x132426385b086b7 0xe0c463830c87ef 0x210447f881e87fb)) (q (w 0x9d40f982f0881f 0x292c27a860284eb 0x104e16287a9134a 0x136a09dc29b0275) (w 0x6c4430441b924a 0x2a720d8c2290d6e 0x10ce53986c70772 0x43c08988810f19))) (q (q (w 0x12a43408310886f 0x110e02b801a8873 0x11b62a8856d103d 0xc4223ac5390e5d) (w 0x112621c83850892 0x11e62558a230769 0x209a080c101104d 0x44c19b41218242)) (q (w 0xcde0a089948227 0x120620e84390e19 0x12ce3ec88ff0fa1 0xdec38640ed81da) (w 0x7fc15544c78fb2 0x7e418844c98892 0x3c43ef41f98906 0xa8a078c7d90e5e))))) (q (q (q (q (w 0x122c1a04247848e 0x9b412482f88547 0xea417d4249965e 0xd060c7888f03ba) (w 0x8de11b86e50cb1 0x215c18f83af07f1 0xea6212841f073e 0x1dc41fcc1410491)) (q (w 0x10741e7441f8c8a 0x31442f80f3015a 0x16dc31780dd083e 0x2b6297801b01c2) (w 0x5041e7c4691199 0x2b401e82870492 0x1144284852f0036 0x18bc37088c50cda))) (q (q (w 0x109c46640ad8b6e 0x9245a0894e850f 0x1f4c2db862f00f6 0x2722056c0ad084f) (w 0x1ad420f80bf0146 0x69220fc5b70c5e 0x1a0a097c1b3025e 0x107c00d41a599da)) (q (w 0x107e1cf84628367 0x1ec3e8896f0491 0x231428085b70c5e 0x109c056894f0dc2) (w 0x215c1438296815b 0x8542aa846c852f 0x2b629680ac884f 0x1e4c322808f0e51)))) (q (q (q (w 0xc7400d80e1046e 0x118e0568121034a 0x2c417d81d501e5 0x14cc4528047057a) (w 0x2b406e8463051e 0x196404788ec83ab 0x27fa047c32d0c8a 0x233420e808f017e)) (q (w 0x2c4023408f8f26 0xc7400d808f1472 0xb72047c121034a 0x754047803d050e) (w 0xc7400d408f815a 0x167c27a87a8817f 0x21741ac865a834b 0x13cc33781a50ad6))) (q (q (w 0xfb45678433065e 0x1a0c1cf8857083a 0x231433687d5142a 0x1abc2ad86c90dc2) (w 0x25920d2c3ff0dae 0x19141dc84b11352 0x1e4c06e80e1025a 0x233442b841d12ce)) (w 0x156c36486e1118a 0x69410a831d0036 0x23e0568121011e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761313),(3,98967590600839),(4,64987511373625722768818310),(5,810745251450986635),(6,58035117846562942529667206),(7,657604719695413264),(9,136902151209131),(11,517972787932028935),(13,1425454),(14,102816619216960),(15,8301971678660090011788),(17,126455515504777),(18,164715609238867092016240209018022726516770),(19,864793942591397952),(20,792727004046802990),(21,5387070839943407607837),(23,896319142465953906),(24,842273745229897842),(25,12214255649),(26,127005874454574),(27,63473070155292609173970966),(28,693282995252667918627511648273),(29,15101255704),(30,14362820694),(31,481918149437308975),(32,931034281038656337069283672151),(35,869257953960976406),(37,8634058116775671423040),(42,14362787926),(43,1053965471060451424),(44,11437526309087280939033),(45,96768634265739),(46,765703205647949870),(47,58334360410963217328816142),(50,55313743318209228150530080),(51,74961887327287293757808687),(53,1751926095852224527),(57,6457139642003507781767),(60,105562780213273),(61,1581239),(62,58337164500712205463183382),(63,2398342467801598705697),(64,1013431426891849943),(65,9150449799521846689814),(66,8302003213204538646673),(69,7674746334312771190918),(70,869292046471782415),(71,4665508870964368133102551750336544),(72,58334360410963217328816145),(73,34760639186070445586989094),(75,16643940380),(76,8633940967656599805999),(78,14021182926793124708409),(79,9187514496482782371991),(80,106115355844787),(82,116010826260627),(83,48384350765078),(84,126034796605192810220724249),(85,15101264077),(86,71032656913001476274970656),(89,842273746773524594),(90,9664208929),(95,783689564262195255),(96,1035946124077547667),(100,7932937721842857205875),(101,117660697346182),(102,119309226369078),(103,93695994037013331371630617),(104,1035951623850614929),(105,6509821981),(106,12618117929805699014681),(108,58829979648070),(114,114860719424482289627127837),(117,106115355795602),(118,69521278245990073358565398),(119,1012667294590757331856315924512),(120,9150620990734720254007),(122,864793390754521143),(125,7084387425724754419744),(126,9664471073),(127,15033958433),(128,128657893703713),(129,123158188392481),(130,12886425661),(131,1008906933590188128),(133,1053959968669909081),(136,1116994966531817529),(137,4206335084793312657414),(138,91819019944070),(139,94018043199622),(140,98416089710726),(141,2454461270237769477872323538518050),(142,121510666362994),(143,544999332492271641),(144,15705309290),(145,1117019163707097185),(146,95117554827398),(147,99515601338502),(148,517946396431998991),(149,102815948431406),(151,106115355754667),(152,968390482211733654),(153,14228750536),(154,194621209362531),(156,123709823836305),(157,9187316318855106994291),(161,13208332681419566800943),(162,255045873415242229076319330314),(163,88859922021831174867181574),(164,123709488103448),(165,792356587177400502835592642592),(166,788223404620783751),(167,1008926175781601376),(168,8633913996088829198368),(171,117654254387232),(172,2434154101832151355090428250947618),(173,292766415063351321),(174,91282385865063193073369135),(176,864744460742484032),(177,98410049232918),(178,2434171435411844288752491644198946),(179,7785363769252576936051),(180,1040449725516931207),(182,66528171876412),(183,119311240405195),(184,833262149740863630),(185,75264635300034418968510553),(186,100954456558789183211757615),(187,8264573738418621046834),(188,886458763679773548573985464342),(189,103371644061172647422779414),(190,66528171745340),(191,544998783004925981),(192,15637487750),(195,127000774139921),(197,1630361895557357613),(200,136354543091917),(201,145657470238023674397888280710453490106374),(202,247605539200129040543652315146),(203,36573695806528026944430114),(204,10994736881380184383498),(205,69521278227975674916429849),(206,481935742025834513),(207,193520556769312),(208,842269349062525062),(209,102258943934497),(211,1053937981860438154),(212,1053944578930204810),(215,1693419988063019036),(216,297136440615920113026936881184),(217,4665494015683896708571691305820215),(219,517963990832963606),(220,134152364900435),(221,1441187618040840221),(222,115461137539186),(223,14429192216),(225,6369444173129997105282663248683041),(226,842273747645841542),(227,36574212297355938035589142),(231,91282533294879697443012622),(232,123709622509772),(233,9187577553475373555912),(235,102816619323506),(236,8302016733896340799603),(237,8486367013419199496214),(239,1121517817277055091),(241,64473683330876377718920003313610309666),(242,15201058475169784070232),(248,8043618145048864440362),(252,557139818910606131729372659850),(253,1053944573896114224),(254,837705268711596087),(258,1008926169808699424),(262,136904298930380),(263,34714700478037713882166367519380580743122765758493),(264,111225639894958074438746146),(268,9150639005135377276983),(269,940931153109909556066077073440),(270,1072111691360831840131811246127),(271,56630687440910),(272,1008924526581522528),(273,14832812243),(274,12550455324),(275,102816619585650),(276,413),(277,842271545871089778),(278,1116998822943637648),(279,1630366294208208987),(280,53332421509152),(282,4464404825654161514513),(283,9150553430696888713336),(284,8043748798918967836787),(286,69521499588936998782238807),(287,136352328237113),(288,118761685950611),(290,9187514477788735529075),(291,1116996623853338792),(292,11437850583653882978342),(293,134703127937208),(296,1666466566462398514),(298,7121253958802984001682),(300,8523418199580179087474),(303,465521978879489530049099808910),(305,1121517267923894353),(308,102816686727334),(312,11142698207316199915534),(313,123709286916241),(314,1441187618577784864),(317,1017933926738837618),(318,1053947875585507377),(320,1116998823077855376),(321,103372308143959300899389462),(322,8338914727845095194738),(324,986406528108871734),(326,9150593984536695742522),(329,1117016964818419826),(331,106394622720074097120436256),(332,299611715936415142285970522137),(334,19109680895793069922909884284691103750),(336,1121502422503882887),(337,7139977687914897155813936638255136),(341,136352395378864),(343,114860719424477891580616733),(344,1558366973212639306),(345,3948017598677716951072),(351,2434141716387387684655361838825504),(355,297140067762403910381937639456),(356,1441187618913452079),(361,124258908258418),(364,321),(365,1121522765482598514),(368,8486322008206566809615),(370,1116992767508471840),(371,579413973687907987383659184160),(374,11806461178467179749408),(377,1053962172458549312),(378,8634089657373205602418),(379,7181443120),(383,9187320822454533054599),(384,616528899539132577154924429334),(385,9187491979584224264337),(386,7084031659496670978095),(387,1805998431794724936),(388,1121499123834781831),(389,98967590625448),(390,71032878418063697519378546),(391,8265123232000596459552),(392,123709890977992),(393,8043744285425212391538),(394,123709823811729),(397,12618608874393092939858),(398,517972784979566639),(401,1360122824748253222),(402,19940732398895945324943847756459835426),(403,517967839459205205),(405,1035946675981140177),(406,69521278376613707965841523),(409,119859250839690),(410,247613398103517356307134160930),(411,13208765029733311635503),(412,1360122824748220430),(413,1049465171511795922),(414,9187514500331140194418),(415,136903225057395),(416,869253555914399782),(417,6494010598407284031622),(418,1121522765885251784),(419,11806461178467112427545),(420,105562780344367),(421,123157516845110),(424,846826250805483333048840445974),(426,14020579458185006104636),(427,15385638519639512858684),(429,106394143082208534408732704),(430,121510666264714),(431,1008911876157349921),(433,123709488177266),(434,24696889392),(435,35738154893360),(436,7785373773),(437,1855536377958367264),(438,123709488234700),(439,103370241671758487270981687),(440,8265006138411358478368),(441,13423141001),(442,15385386260885708177437),(443,1346594981489491974),(444,6494028612805793497224),(445,463918594066341905),(447,1612355193965133894),(448,9150404751430206799904),(449,120410953375858),(450,136904298954897),(452,1121523865665241272),(454,1053921484755820559),(455,183623811153990),(456,569483249037360864517907693574),(457,183623811153934),(458,183623811121166),(459,124252666609715),(464,136904298856652),(466,134155586650226),(467,1504258906900848654),(468,61151628041262602118884343343112445984),(469,1008911882129981473),(470,36573806468974221193379865),(471,24696889441),(473,83016886444082),(475,864770297587687439),(478,114861309107802550328320045),(479,1360122824748253219),(482,9150639005131686223927),(483,517970588104065111),(484,1035951066443358295),(485,134155586912370),(486,12470512453668838203410),(487,8486511197877514805280),(488,1053965472737525852),(489,487322569157760360045658196857623145242727),(490,463901001410535441),(491,134154512908402),(492,111230326043575207766655024),(493,235851754471456),(494,297140067762403910382004748320),(495,8634058128875466940480),(496,8117553800061971415155),(497,7181393949),(499,1017933924591100018),(505,9597673518),(506,58827899101231),(507,25502195772),(508,93698871981316798882963503),(509,120410953146502),(510,71032878418063697518968946),(512,55497297305169081291358455222612803607),(514,783705504362233888),(515,1540279456911474710),(516,1540279456911376406),(517,1540278906820018198),(518,1414193509275492407),(519,846825948758500339643409162262),(520,118209782104209),(521,792356888744389755589047574560),(525,108208048306892169431007289),(527,9150593986729746292768),(528,63229100089386),(531,916150590515295894410604535863),(533,11806208973589243469849),(536,1116993322700849286),(537,916150893189927583728305856610),(539,1916963),(540,123709756735633),(541,12766200861179467415616),(544,58829979705429),(545,1053965471059804206),(548,136904298946705),(549,7017961338377496861312679843872774),(550,58829979484189),(551,108206793631067477715124262),(553,1824012830304206920),(554,196828017123363),(555,2150183024433192946639856491315210),(556,1098993769745629283),(557,190221619183690),(559,113648177664781276613640246),(560,1053962172457549883),(563,136351992299640),(570,56219515242108435833503799),(571,134705409843314),(572,123709823746192),(574,7084387426824400338976),(576,8302021223748246913040),(578,9187514498132183941235),(579,1040432681274458250),(582,136905641074802),(583,6510313560),(584,100953940049995807582715918),(585,14021182926792185053264),(586,35738087718944),(588,15436898419),(589,111829881547431942942285874),(590,869298085866913814),(591,1585320401323098144),(592,1121523865061326963),(593,12986944724889504055321),(601,846820508149446098104359534614),(602,194621209395299),(603,136902151102633),(604,9187491979034468393074),(605,15705358563),(606,101167351881842),(607,1859759),(608,824241199207899193),(611,69520097465202776488730671),(612,8302021227603048128657),(613,11806208973589176360985),(614,93696215596118192817561625),(615,1035894442466934840),(619,1035907085977919535),(624,124259109585010),(625,986407080079966322),(629,113648177664781277352894518),(631,70730646814484068185931814),(641,104580717454776701725368374),(642,128108541313192),(643,32341164021669329658839087),(645,108203325458526339015991366),(646,1008923976757887008),(650,106115221299246),(651,105559626588224),(652,128649974521889),(653,1751918947952836614),(654,1008926727483826272),(659,47834259308566),(661,569508639874179046496250413171),(666,1769933346462318598),(668,4464630028179209642009),(674,14429937839),(675,8670816494190054449266),(676,6863013045421294633075),(678,1121520564580032626),(679,1666451723256750181),(681,75263971167721363864731762),(683,14832787571),(684,6979706897),(685,420),(686,134152365400178),(688,120409006587962),(689,36272091640008665385730100),(690,12885401659),(691,1099002566443196530),(692,9039742366815723110515),(696,463903200903553035),(697,7181402203),(701,981863890114289697),(702,13724918087124272185396),(703,1121523313761656947),(704,1121523863517569138),(705,1121515068766822581),(706,8338874179505261527154),(707,15052993577442018517068),(710,6774587281134452704862011895906374),(711,119852807757857),(712,4021768550023289962530),(713,1117015867252285532),(715,801703412009492540),(718,13355929156955920621615),(722,1121523865061097589),(724,8338910223695174844530),(725,409868251980709917),(726,4464603015927092903970),(727,1558308699096408093),(731,432),(732,4464639046922329718818),(733,1504261105521393678),(735,544971292731105312),(737,63226281156663),(738,411077715827796721407849408258558233034758),(739,56831271426894235342291427456484769826),(740,6936818044912748806259),(741,4027015218),(742,75264118611055270562267251),(743,1837523630058872904),(744,199018786078811),(745,3547451),(746,29319845722916825407553568),(747,13208413755560050876503),(748,62678270173213),(749,30225322453892447301099559),(750,3689619063158836944935),(751,1657391190238568465),(752,569516196250901509626647462003),(754,136355885326525),(755,869293696008462390),(756,3514649),(758,136352395378868),(759,837770147146031219),(763,614054529363309102598229131288),(764,3187043),(766,70730536237639808068935794),(767,1121530462131069129),(768,8486326530506415587471),(770,8634085152671851610159),(771,3350823),(772,15089887047994768236578),(775,986407080079573106),(776,7017961338679986593157417005236230),(777,7084198299829709168678),(778,12886040637),(782,869297544567799922),(784,3285347),(785,3350841),(787,481941791085092944),(788,194075815280699),(789,36573806387904480635379734),(791,3547447),(793,8338910223695779127410),(794,35737886261265),(795,11437373171306787553299),(796,783705504362201120),(797,292766964819165209),(799,3416379),(800,11806208971389616259097),(801,70730646787462470421659686),(802,1035908187906162790),(804,6510313504),(808,3547457),(809,7261682063565781206096727329161263),(816,7261682063566002567025611843829807),(818,53332488618016),(822,3514703),(827,544988887400505424),(828,1058466873409683661),(829,35737349390365),(830,3514711),(833,1008908577018429472),(834,657601420891791393),(835,3514715),(836,1053922586415644778),(838,4027015210),(839,8634112177563386011744),(840,127008090284167),(842,66528171720760),(843,7748434218219788238904),(848,8634112159971199967296),(849,126456119541907),(851,30790016974870),(852,36271648796553706417479720),(854,544983387359035417),(855,3416427),(856,3481963),(857,14563418144),(858,119861196939379),(864,66528238829624),(865,837768498281513018),(866,292766414526480413),(867,1121530463070650568),(868,3449203),(872,103908211294240),(875,416),(876,1693419988130259032),(880,428),(881,864791742829297680),(882,11745280135),(884,109413756493959),(887,981890277923299383),(892,14362001441),(893,7181303856),(894,1035948325248360595),(899,66527366414392),(916,80273610948632),(932,424),(948,56630755123222),(952,837749804301860922),(955,11806208973589243494429),(956,35738087587857),(958,486438792501616669),(959,981864992377716826),(963,183624683593798),(965,53332220182560),(967,58830046847058),(969,14429839495),(971,8486331036855090684078),(976,66528171884636),(980,7181500496),(984,2398328957002448109582),(988,128649974751323),(1061,7261672134656253607546756510081111),(1064,517972787932479526),(1065,58827831894033),(1067,193520556802080),(1068,3383655),(1069,1117019166458323040),(1070,63779392733266),(1071,14429593735),(1072,35738154827808),(1073,3449209),(1076,292766414593589277),(1077,3383599),(1078,66528238952536),(1083,1035945570160394329),(1086,3481959),(1087,7181041681),(1089,35738087710752),(1091,108211921663782136115421222),(1092,4464580488031405129753),(1095,26391433527334),(1098,11142297321521979711530),(1099,1035894441594331193),(1101,968374537145409671),(1102,463901001410535438),(1103,1441187618644942880),(1104,35738154819616),(1106,63225945612343),(1107,11142315338119512449038),(1108,4464548958986394001440),(1109,7785504860),(1110,1441187618846343216),(1113,1657391190573965353),(1116,66527433523256),(1117,1040450275608158358),(1120,963850593868234838),(1121,11142315338119512449041),(1122,3514721),(1124,29319808793399880902377504),(1125,3481935),(1126,6510280736),(1127,3449143),(1131,94909310780768273616486447),(1132,864771402066083904),(1134,106115355836596),(1135,126456320278589),(1138,15906513089),(1140,3481903),(1145,136905573081177),(1148,100953792304834403987759118),(1149,36574249204354884336558102),(1151,12618090917005437362198),(1153,3449175),(1154,13577857559734986276929),(1156,63228093358167),(1158,1504258906900848714),(1159,1892398),(1160,3547439),(1161,1558308699096408138),(1162,886440030163260558108099764314),(1163,3416445),(1167,12550455386),(1169,972895731307700371),(1170,136903694032953),(1171,1049465171444301974),(1175,123158187999293),(1176,3416411),(1178,8486484121853924925523),(1180,936852637952909448),(1181,1035930175722233917),(1183,15033565265),(1185,128649974521917),(1186,1612355193964904486),(1187,864791189852258327),(1188,824241204979908742),(1189,1121520016770629777),(1191,1925166),(1192,202317321011297),(1193,247606446115881703097323814922),(1195,3481969),(1196,183623139598350),(1197,15034171485),(1199,106115221545105),(1200,1414189110826229789),(1203,14630527069),(1204,35737886392352),(1206,1558308699163549783),(1207,8486484158686758821927),(1208,103916332589228),(1216,105565666721856),(1217,12618009843414642122777),(1218,1666398390298755122),(1219,13651135613327402033207),(1221,35738154893344),(1222,13577348630436500594705),(1224,15705358383),(1225,8634098644228005576842),(1230,6979977264),(1231,13208332681418425950255),(1232,3837283091039662759968),(1234,7785504828),(1237,35737886384160),(1240,837748699420827695),(1241,1035945574924869696),(1243,111830102944383027137437751),(1244,63779392602162),(1246,208914390679612),(1248,7181402172),(1250,13208337187767973240879),(1251,1035946125889290383),(1252,1035946125889290374),(1254,13577668408550703497263),(1255,3449191),(1256,202317320814640),(1258,1058469622188753101),(1260,118211594215559),(1263,120409409241152),(1266,1053900591283511351),(1270,118210050842763),(1272,91282164305955031011942438),(1273,136352328261805),(1274,463919145969704985),(1275,136902151200949),(1276,106115020210320),(1277,199018786078794),(1280,13872496542762007986201),(1282,3947895998188907528239),(1283,124806851911818),(1284,1062978719843696715),(1290,8634112156672665083962),(1291,1441187618913378336),(1292,8634112154473641828406),(1293,544988887064903712),(1294,91277847448039477437923375),(1298,1035883993750577181),(1299,7084373963310357364800),(1302,1441187618644819997),(1308,1228939),(1310,35738087563281),(1317,1441187618846343200),(1325,172627285393437),(1336,118761685926023),(1341,1121520017039089872),(1344,4464639043075850993704),(1346,14631256199),(1348,1228815),(1357,2028466291749552949036331521163270),(1361,972895730300936330),(1363,15200986377992186560592),(1367,202317321011280),(1370,1116992769656299574),(1374,1117010367546597430),(1375,208914994782300),(1378,12619077197077225750535),(1383,1630361895557636173),(1387,136355885252797),(1393,190222693007451),(1396,1711427238203187229),(1398,208912377151517),(1403,11806208973589042167833),(1404,819754099772031030),(1408,102816552108086),(1411,117659959222411),(1428,11142297321521979711502),(1429,15906611372),(1431,11437499272096421175334),(1438,100615448510550),(1440,8486511180284925698087),(1443,12349530259),(1444,12282110087),(1449,202317119225873),(1454,123154295685178),(1463,517290349550164463064228655564797193322530),(1465,8633913997743332073614),(1485,14832845001),(1486,15101280457),(1487,136902151110825),(1488,15100256345),(1489,15100223569),(1498,9150242661980829327447),(1500,828762946549137542),(1501,136354474958935),(1505,136354475982937),(1516,9150688559029829476539),(1520,129204830519342),(1525,119860794843274),(1530,101167351849095),(1533,15100256337),(1537,14429913271),(1538,828762948495360138),(1539,11745280145),(1554,648584872768233488),(1559,128657893728352),(1567,1693419988130259000),(1581,136904298914000),(1585,1053941280395296874),(1589,8265123210014256840797),(1592,1035926881885814886),(1593,1117021357562339383),(1594,9150620988537844391975),(1598,8634112112688173015079),(1600,96722699510146236577939504),(1601,1630361895557357615),(1602,106115489980561),(1604,106115489964177),(1610,1117010367815032890),(1612,1504258906229186574),(1618,127005942538378),(1623,202317119365137),(1624,1117016417009008840),(1642,1441187618846343215),(1644,1360165705768886310),(1651,106115422855313),(1652,981883686357368922),(1655,810742502201761825),(1657,136902151053457),(1662,6510305368),(1663,1117016417008943248),(1670,8486470663287348846742),(1675,981838051121242199),(1684,1117015867521679457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c1a980170539 0xe9c42b84250802 0x1a0c1cf831f121a 0x231433687d50fb2) (w 0x156c4e784550dc2 0x215c2008046825b 0x19b4466839f075e 0x8a435b86e1118a)) (q (w 0x23c01e8455025a 0x2b42ad89cf0242 0x63c049859c808f 0x2094347801b1682) (w 0x48403d87d300ae 0x2b402386d70d5e 0x23e18e890e808f 0x14343488561061d))) (q (q (w 0x24e341839f083a 0x2b4049808f0241 0x15c05f4047808e 0x2b409080470fa6) (w 0x23e3c98560808f 0x24e37088c506b5 0x1332056c0d50e71 0x233205fc67f0c5e)) (q (w 0x1b84462866d0752 0xf41e782290d6e 0x11c28484510126 0x23144ad88568127) (w 0x5e4293412d8dc2 0x15c431b81130176 0x14240a0831f0286 0x156c4e785b70c5e)))) (q (q (q (w 0x24e049812c834b 0x27c401e851d029d 0x1f4c4128b41034a 0x14bc488801b0126) (w 0x14b4023807b0b6e 0xc7c33e80ac8127 0x2f0c466414f8dc2 0xa1412c84ba83ab)) (q (w 0xe7c0ab425980f6 0x11e049804704b2 0x1b84462896710ad 0x16e100805a82af) (w 0x2582023c04702ad 0x1f4c2db87590ba6 0x11c02b801b02af 0xd02023c0930242))) (q (q (w 0x1d3202bc01b0282 0x1ec049c7bd01a6 0x2ad41a54047808e 0xa1e429870a84b3) (w 0xa3e291847b15d1 0x1d7c03481ed1651 0x2dc203429d8e06 0x6bc3b242dd8772)) (q (w 0x1c0c1578714835f 0xd2e2178538861f 0x17a1a9c4f71111 0x2dc089806d80da) (w 0x1f7c3a285710c6e 0x27140a184c5128a 0xc7c297801b0282 0x16dc2ad862f139e))))) (q (q (q (q (w 0x9221acc03d0a12 0x16dc317831d18fa 0x1f7c27b8652879f 0x273c03d83cf0fb2) (w 0xe8c31343ed8ab6 0xd041c681ce87ff 0x3c20e7c5b71222 0x3543a040f1992a)) (q (w 0x2dc259438d908a 0xd8c18644018e5e 0x156424086d8861b 0x1f7c00d84f70ada) (w 0xdb2047c08f0fb2 0xee44ea81d10656 0x14bc00d8c75130a 0x1ec04782150492))) (q (q (w 0x8a436a85b70c5e 0x2712047c55b0d92 0x1f643ef81d189ee 0x31d4356873e86c7) (w 0xd8c10a82490282 0x23c01e852f0036 0x273c2db862f00f6 0x354380408f8ab6)) (q (w 0xdb618f84f716a6 0x16cc57683ef0b19 0x2dc16783a30ed2 0x1d1441c87650e46) (w 0x77418f846506da 0x33fc1558479065e 0x114428484c90322 0x1b8433e866d007a)))) (q (q (q (w 0x3c411486e70d6e 0x7421f7c08f061a 0x1c8a0e8c55b139e 0x44a231c1d106f6) (w 0x15c40a187690176 0x18dc2318439083a 0x14241f7801b0282 0x273c2db862f007a)) (q (w 0x23c18680f10ab6 0x150401c85b887df 0xcbc0ee80b7023e 0xaac39f88770746) (w 0xf4264871d19fe 0x1b842f4808f061a 0x21043c482290d6e 0x84201cc04707de))) (q (q (w 0x176c2bb81cb070e 0x35402c811f0416 0x1cfc43b81dd0d5a 0x210401c801b0556) (w 0x3c41f78789105a 0x19f4488862f0d6e 0xf437085b70452 0xe6023808f061a)) (q (w 0x9fc2a18ba31171 0xe1e11486b709ee 0x118e3ef80e5103d 0x13400488e50a3d) (w 0x4e403780530aae 0x9fc3ef40098006 0x1f62029c24904b6 0xaf40298141114a)))))) (q (q (q (q (q (w 0x2c40df80090502 0x6c0d9812f1472 0x16dc31784970a5e 0x24d44c340098932) (w 0xd8a029c7d91082 0x14c297801b07f2 0x16dc3178009007a 0x262ad86c9139e)) (q (w 0x47429781390459 0x1ac02f41b38012 0xe442d580af0bc6 0x176c06b813f0632) (w 0x3541e183bb0af2 0x2dc356827f00b2 0x21dc39f831b023e 0xd6441688411032))) (q (q (w 0x14bc00d836308aa 0x273c00481b3007a 0x156c2f4867d0c5e 0x11c03d86e10b6e) (w 0xe1c3a040398072 0x1660a08341108a 0x73a035c3a30f51 0x1ac34440af8282)) (q (w 0x8dc3c984f7001e 0xfb400d80e1010a 0x1ec25d828501ba 0xdb443f872281af) (w 0x6ce0ff801a827f 0xaac0ee813f00b2 0xf4078831f071a 0x1adc370867d01ae)))) (q (q (q (w 0x237c0b640598452 0x1a5c1dc831a81af 0x37401e887701d6 0x1cfc13f80d7050a) (w 0x12ec02c8841107a 0x16603d86e10cfa 0x1f6c42289b71035 0x175c21387de81af)) (q (w 0x35e01e80d70962 0x12b2035c06b0e19 0x1074055c0ab076a 0x25c231827f099e) (w 0x125c0df8085173a 0x16dc2e986e10d0e 0x14a0b6c2290dce 0x6c0b6803d01ae))) (q (q (w 0x156c36489cf07da 0x27441ec40d780b2 0x8a435b82ab03ba 0x35c08e84ab0732) (w 0x2dcc123416d80b2 0x1ec4af8c8500ea 0x1794050855c837f 0x4fc0ee82fb05fa)) (q (w 0x35c35b81bf08f2 0x8a418f838d0322 0x1b8433e816d007a 0x19f418f838d00ae) (w 0x5b401e80f10dc2 0x2b1418c819280af 0x35418d846f0a26 0x21dc2b9834f0a46))))) (q (q (q (q (w 0x210440c883d0e7e 0x3c422a8057105a 0x19b402c816d007a 0x156c4e786e10cfa) (w 0x15e03d86d70d5e 0xf5201cc0470072 0x92402cc70d1362 0x18bc297801b0282)) (q (w 0x131a050c4490b6e 0x14bc01e801b034a 0x28622480a1061a 0x15041c985211411) (w 0x6c09784d70252 0x1b8433684990a5e 0xe8c3ec82290d6e 0x35e05084490e3a))) (q (q (w 0x4a600d80b70121 0x35c186852f007a 0x1f64416873f0e3a 0xcca050c4490142) (w 0x77c25440d780ea 0x342097c44518b6 0x19f4200803d088a 0x131c01e40d18dc2)) (q (w 0x50412480d1025e 0x16dc317852f0036 0x80400f413f8142 0x12242c0837d0626) (w 0x4741a2850504e6 0x7e1c28cf3173a 0x5b6222811d0951 0x1640b681a50079)))) (q (q (q (w 0x4fc297801b003e 0x3943af40598142 0x16dc2e986e10d0e 0x20643ec82290dce) (w 0x1c7209fc0590142 0x14bc39f803d0252 0x20b409f816d003e 0x16605080590fb2)) (q (w 0x12ac223816f07c1 0xcfc1d040a18952 0x4bc05083110906 0x88c25440a18892) (w 0x16141d2824b0b36 0x1ec14280dd01d6 0x16405081298976 0xe6c16b85628143))) (q (q (w 0x124c4e083eb073a 0x3443a788ab0f1e 0x1adc2c487d10fb6 0x16405082290dce) (w 0x2c1a068c38508ca 0x1ec06b8c07010a 0x80405b807c810b 0x20c43a08c63007a)) (q (w 0xf3c1a0816d0b02 0x344042801b0282 0x1646798b9d0a0a 0xe8c1c7407d8142) (w 0x1c341a785d109aa 0x1ae3e887db00d6 0x83a068ca5b0ec1 0x136c3ab852309f2))))))) (q (q (q (q (q (q (w 0x344258849b0316 0x153c086813d063e 0x4bc10a8249007a 0x1b9c2db85d30c5e) (w 0x156c36489cf0452 0x1abc050807d00d6 0x164370866d0dae 0x6ac0a2825a81af)) (q (w 0x318c10f8063016e 0x20c438f874101a2 0x4f654280ca80c7 0xc3c09e80611931) (w 0x160446e826d00c6 0x6c25b8b9d0a0a 0x35c0b6803d015e 0x1a1c336807d00d6))) (q (q (w 0x16dc2e9862f0dc2 0x1b5c35782290dce 0x1d7a031c0a100b2 0x1f6440c883d055e) (w 0x1b8434380a100c6 0x8a437385b70ba6 0x11c01c806380b2 0x325423a87de8073)) (q (w 0x54c00d406b807a 0x2860e081a680fb 0x6a057c1550035 0x1d400d407780ee) (w 0x35e0fb801a80eb 0x27e209fc1c1040d 0x12fc00d41458382 0x5560e0852a82a7)))) (q (q (q (w 0x6a0b7c2550035 0x5c400d414d829a 0x62e44d801a82e3 0x6a0c9cc050035) (w 0x7042f041a7980e 0x6fe12f801a8357 0x1a8a0fbc1c10f2d 0x70401141ff8382)) (q (w 0x806642801a8047 0x302103c1c10c01 0x7044f840c18382 0x8b60e084048447) (w 0xa0211bc1c10c71 0x70411e42478382 0x9560e08270847b 0x6a0d0c1a10035))) (q (q (w 0x41c00d400b8016 0x97e2a2801a820f 0x6a039c0730035 0x70400642718dca) (w 0x4ee09d801a801b 0x6a0e0c3d30035 0x21400d40c98192 0x6e25b801a810b)) (q (w 0x14a140c0010df1 0x1b2029c2490282 0x50c26181130176 0x18dc2ad89cf0ae2) (w 0x1b62db862f0282 0x1b242db862f00a6 0x3e439f40538ab6 0x1cba089c8250ebe))))) (q (q (q (q (w 0x50e3e9831f1306 0x18bc0a1824900d9 0xa042ad89030b6e 0x44c2848141008e) (w 0xc02036c047129e 0xb403941138782 0x3cc4b88685036a 0x1d4100851501ba)) (q (w 0x11c22180fd01c2 0x2c1c073414380da 0x1ec03a80f30136 0x15ec24941b58002) (w 0x110c09081b5127e 0x50c11486e70d6e 0x1aa0a1c04700da 0x26440a1406b863a))) (q (q (w 0x50e296806d80da 0xfa0dac90f00d9 0xfe16683bd0412 0x50c090800100d5) (w 0x229a035c047036a 0x46c360408d811a 0x7840f384fd013a 0x7ec33b8aa70a46)) (q (w 0xa343e987df073e 0x1adc000876f0faa 0x50c09082290dce 0x46e0238281036a) (w 0x48415581dd05ed 0xfc5b741e78286 0x4340f3882b007f 0x1ac269811b0682)))) (q (q (q (w 0x8a437386b700da 0x50c09086d70d5e 0x11ec249406b836a 0x1b63e9839f0e9e) (w 0xaf417c8c890541 0x3f4070868507ea 0x48403680dd02ae 0x1ac11486e70d6e)) (q (w 0x1ae02381b50286 0x18144ad839f0925 0x8a435b86e700d6 0x1ae0da81430242) (w 0x1ec0358033008d 0xe400080f0808f 0x2ba423f830680d7 0x13fc1e685910ce2))) (q (q (w 0x82c45c83eb0632 0x9fc08f80d50426 0x21dc39f831b0d5a 0x1e2441688410ebe) (w 0x114404783ef01e2 0xa04000804700f6 0x19f411486e70072 0xee401b406d8dc2)) (q (w 0x1cfc18d827f016e 0x253c029884110ee 0x19f4036800900d6 0x11c284807b0dc2) (w 0x14b401c82810002 0xde02c80468013 0x904361805b0ee1 0x4bc42f894b0b06)))))) (q (q (q (q (q (w 0xac201cc047088a 0x108c10b84a91536 0x101c08983510642 0x1541e080b70a4e) (w 0x1f543e8872f0072 0x19f4023807b0ede 0xda01cc6e10d0e 0x17a004c0090a5a)) (q (w 0x2402b403780c2 0x15e4878053808e 0x1663d08ba10d29 0x16e38689b110fd) (w 0x1cbc34b82dd00a9 0x10e417a841d0102 0x243c06e80eb00b6 0x27402c86e10cfa))) (q (q (w 0x1ec11486b70dce 0x14c3ef87db0a46 0x114a02fc0470012 0x47c1b48435087a) (w 0x15c45981891502 0x174409a869d0e5e 0x16402f87d103e2 0x1f6c3ef8523013a)) (q (w 0x8a437386b70faa 0x14c26986d70d5e 0x16b202fc0470012 0x1641f485950152) (w 0x25c3a08c7302fe 0x43411486d50dae 0x156c3648215130a 0x243c18e88450ada)))) (q (q (q (w 0x14c2db862f0492 0x16602f80470012 0x20c4035c5dd039d 0x1b60048761059e) (w 0x2ba419784ff0b71 0x119418888b90d82 0x10e417a841d18e6 0x1e34422876100da)) (q (w 0x2402f82290dce 0x1640238053121e 0x18425281f880db 0x72c21c82f501c2) (w 0xaac2f681dd028a 0x2444487806d031e 0x11c00480530b6e 0x101a029c05900be))) (q (q (w 0x2dc104856b0372 0x15408586ad1402 0x1b8433e82290daa 0x16e4574406d8e82) (w 0x13f427f87610f72 0x12a420e88b9023e 0x1d04639806d023a 0x1b9c3c688451036)) (q (w 0x24023807b0452 0x1b6029805900be 0x4f4187811d0271 0x774453806100d2) (w 0x14c02b806d0556 0x8a4373805f00b2 0x174c48886e10d0e 0x243a029c0470b6e))))) (q (q (q (q (w 0x18c224805780b6 0x243ed804700a6 0x18c2bf803880b3 0xe602c804700a6) (w 0x270455f82d70af9 0x11c1c284650e9e 0x188436680570b12 0x1b9c35785d1026a)) (q (w 0x15422082290dae 0x1643e8803902da 0x134c03d80090fb6 0xe6023805300c6) (w 0x1d84167806b121d 0xe403180091062 0x15e02380530892 0x77402cc08d027d))) (q (q (w 0x16dc15e891105f6 0x63c46e829f0d1a 0x112402b890f028a 0xe4023805300c6) (w 0x16dc2e980d080af 0x16e0048039042a 0xe404280370279 0x243a080b71062)) (q (w 0x14c02d816d00aa 0xde03d804700ae 0xdc38f8091121d 0x5b43a08055016e) (w 0x1ec004883100b6 0xe4023805300c6 0xe64249400980ae 0xbec17e89711272)))) (q (q (q (w 0x1b9c48888a703ba 0x8a42db80430d6e 0x5b409e806100e2 0x33cc2328b9b063a) (w 0x14c0318385121e 0x2402b8039008e 0x77414f8058806f 0x1a3415e82fb05f2)) (q (w 0x16dc488890f031e 0x18c01c8009006e 0x5fa004c053008e 0x1d3406684a908ca) (w 0x90c22c403780f6 0xbe4125837f0772 0x13ac18f831b0bce 0x10e402a841d0556))) (q (q (w 0x19f43a4887d061a 0x1c2c11486d50dc2 0x1ecc01b894f0ab2 0x1f0c3e484f7008e) (w 0x1eea01cc07b0012 0xdc01c80438bb2 0x1f24023874d0f66 0x26f201cc07b0012)) (q (w 0x13dc16787a917f6 0x1f0c023874d0f66 0x8a437387c50f92 0xe6004807b0072) (w 0x154029c069043d 0x11240ef40578e16 0x1a1c2e980e50f76 0x12b437085b70dce)))))))) (q (q (q (q (q (q (q (w 0x1ecc06682290952 0x2401c80470e9a 0xc3402b405980f6 0x10c03d87c30892) (w 0x1d343d98059129e 0xe4023807b0012 0x12a423289c08087 0x1eea02bc07b019a)) (q (w 0x15c0948059889a 0x1f143a687b3059e 0xe403d80090086 0x10e2968039808e) (w 0x2704385846505e9 0x1d3416787c5030e 0xdc167805900f6 0xe4023874d0f66))) (q (q (w 0x2402187c50f92 0xa1c487403780f6 0x1df202bc07b0892 0x148c02b87bb069e) (w 0xe401b80430f8a 0x11c00487b30e9a 0x7840e4400980f6 0x16dc0128911030a)) (q (w 0x95a012c14109ee 0x1b5461f8b2f072e 0x12bc2db862f0452 0x273c27b814109ba) (w 0xde3f5823f0ab6 0x1f8201cc9b306dd 0x2c4201841d082a 0x261412e886d0772)))) (q (q (q (w 0x16dc31782150ada 0x273c4a283170d92 0xdc3e540438ab6 0x253c12680090b7e) (w 0x11e4a38054806f 0x1fac01281410085 0x243e587730fce 0x1fc15482c8804b)) (q (w 0x191c0a0825706c6 0x273c2db862f0452 0x142401282790ab6 0x10e01b8281129e) (w 0x9e40218cd50fb1 0x14241148647004a 0x964a780370502 0x9744cf82150969))) (q (q (w 0x17e428d80bb0032 0x63414081e30c6e 0xc8c44182c9039a 0xb144a78c7503d6) (w 0x191c488862f139e 0x93411485b70ab6 0x243f887df0a12 0x9442088390f2a)) (q (w 0x168c128833a8033 0x11422b40258b4e 0x1dbc3ec889d112a 0x1f2c0d287ea806f) (w 0x2541bb40438012 0x5408781ad0332 0x2cbc12b825b008a 0xb240a0889d112a))))) (q (q (q (q (w 0x9bc01b401583d6 0x3ec0f588a104ea 0x191c00487d50f96 0xde2db89110452) (w 0x9b402384450049 0x1fac0a08b2f04ba 0x26e427a85a4804b 0x105c18b83b909be)) (q (w 0x18bc12e80b10832 0x1542ad89cf0b6e 0x2cbc20e83a904da 0xe7c0a088cd0462) (w 0x1a2c10a824d0fd6 0x16dc31782290d6e 0xdc44186e10cda 0x1424004894f06e2))) (q (q (w 0x241d540458032 0x19f44c18730808f 0x243f289b30dc2 0xa0400080470b86) (w 0xcfc2424045808a 0x11e2228c5b0952 0x8540128883006d 0x14241268009006e)) (q (w 0x1b242db862f008a 0x9600c894f0ab6 0x1f643e581fd0029 0x244411486470012) (w 0x17ca00ac5b70c5e 0xdec05d81090a6a 0x33c31b825d0ae2 0x243b987eb0282)))) (q (q (q (w 0xa042db862f092e 0x253c0128015042a 0x542e18509008a 0x15200ac509129e) (w 0x54126804306b6 0x8a4345800906e2 0x253c01b8883129e 0x8c43f140258a12)) (q (w 0x944418045873e 0x244a78371006e 0x12bc19b40258a12 0x154222828509c6) (w 0x93400487eb0086 0x228400c855b139e 0x944a78009020a 0x5b402a4057802a))) (q (q (w 0x944a780570086 0x220c00c8015049a 0x66284894f006e 0xa0400a8043129d) (w 0x640d180258032 0x10e0d28280806f 0x253c0218a250ebd 0x6400a8025006e)) (q (w 0x1143f240158a5a 0x1f2c0fe89aa8033 0x2407a40258012 0x10e1688952806f) (w 0x218413781ef0329 0x27ec024804308fa 0x1f6c3e582750842 0x243ea87d9142a)))))) (q (q (q (q (q (w 0x1b5c35782290c8e 0x132c3b04043802a 0x1de438e40458e82 0x10e01b80428093) (w 0x15e00481a30f95 0x167201bc0370086 0x1a843308a1d0a6e 0x1f2c12687eb0fda)) (q (w 0x273c2db89110012 0x5436b86af0ab6 0xe2c19c4043806e 0x1f6c0a0899f13f6) (w 0x16dc48887d9142a 0x1b5c357855b139e 0x10340218037002a 0x243c2db85d30086))) (q (q (w 0x10e08783be806f 0x1fb2012c025006d 0xdc0048059863a 0x942e18025002a) (w 0x2402c87ca804b 0x9202cc015006e 0x320202dc0590346 0x8a4323800913ca)) (q (w 0xc7402d8059002a 0x16c0e1803700b6 0x18bc2e9802500b2 0xbb2012c0370b6e) (w 0x8a432387df020a 0xf7201bc0090f96 0x9401b8589020a 0x243e587d50ede)))) (q (q (q (w 0xde02b80150fb6 0x292a02bc1ed1185 0x541148647078a 0x13dc4a84059806e) (w 0x1643f587e50fe2 0x8a432386b70296 0x16e0048015049a 0xfc3f8405f921e)) (q (w 0xfc1e289aa807f 0x52c21b805b09a6 0x191c35b86e70d5e 0x93402f82290dae) (w 0x2400a8037004a 0x1d4201fc00901fe 0xdc11486e7051e 0x243f280150fda))) (q (q (w 0x20f4127888680b7 0xb1c15685370d3e 0x174c21b81650c12 0x12542ad89cf0b6e) (w 0x9bc37382c507ee 0x9411486471496 0xfc2c48015006e 0xda02fc90f00b6)) (q (w 0x16c031c1eb092a 0x82c0bb405f80be 0x2084617832504de 0xa04080835f0f02) (w 0xdc01f858900b6 0x17c00a8009004a 0x1f8c1578750807f 0x1c1c2178055050a))))) (q (q (q (q (w 0x12ec3f58731047e 0x1fc43f68037004a 0x16dc2e982290dce 0x5412686e10d0e) (w 0x5ca02dc90f0012 0x26944a384090ad6 0xa1408280551366 0x93425d84610012)) (q (w 0x16c01287ed006e 0x2400a86e10cfa 0x16602c805f921e 0xfdc3a08727058d) (w 0x8a437382c502b6 0x162400a805f006e 0x269202cc02500b2 0x12bc08288d7072e))) (q (q (w 0xdc00487ed1906 0x1abc2db85d3004a 0x5402c806b8dae 0x1b4031805880db) (w 0x18e3dc881a80b3 0xb4c2d4845d0629 0x1a9c104815309c2 0x940d380b10136)) (q (w 0x9602c8001007e 0x11e41978465032d 0xb141fb819119fe 0xf14000803f004a) (w 0x16c10c8037086e 0x5402c82290dce 0x11439d8158807f 0x94174826f04ee)))) (q (q (q (w 0x191c02f803f0b12 0xdc00a84370452 0x16402f80b500b2 0xfe00a806b004b) (w 0x8a43238cd5006d 0x1d02022c03f004a 0x7ac0228277140a 0xfc0128015006e)) (q (w 0x1252012cbe1002b 0x44431a403784fa 0x243e5803f8e1a 0x26343718122808b) (w 0x243f587f10fca 0x1ecc362874c80b3 0x16e00a80090f6a 0x27241dc89df0875))) (q (q (w 0x1b8434380c9018e 0x2400a87b5006a 0x181c00b814680bf 0x161c1d384ef09b6) (w 0x2b3c02f803d1366 0x1abc4a787ed0d42 0x2334332866d139e 0x1fac370855b0dae)) (q (w 0x1f9c3da839f006a 0x96200bc0150012 0x30c2a4405f802a 0x243c091800500fa) (w 0x540a8405f80be 0x8a4323841280d7 0x3341cf80250f8a 0x17c00b80150f66))))))) (q (q (q (q (q (q (w 0x8c41d483c8804b 0x8a435b868b0f16 0xcb202fc6e10cda 0x3244e483fb0146) (w 0x964878025018e 0xbdc2e781f301dd 0x215c1d7842500be 0x273c1cf8455119a)) (q (w 0x8a42ad868b0d6e 0x5c012803d121e 0x2bc1fd832c802f 0x9606480c70a92) (w 0x1b600a87bd020e 0x2eec39c828b0b31 0x1f94487882b10b6 0xf411486d50012))) (q (q (w 0x104a03fc01700da 0x1da420e84950a76 0x136c09b85490162 0x209418f868f10a2) (w 0x191c00487e50fa6 0x1ef42ad89cf0452 0x253c4878827002a 0x1b401e807f020e)) (q (w 0x5e00a80170f7a 0x7ac4d589251339 0xe7c45487c9019a 0x5400487b5002e) (w 0x1fe359841880db 0x105c0b388bb0355 0x31c466841d0832 0x193a036c01700da)))) (q (q (q (w 0x256c0828a1707b6 0x58446640818012 0x1b4042c03d0012 0x10a416085f6811b) (w 0x26740b5823b051a 0x26ac45088cd1152 0x23e01e8015073e 0x5c04681eb00da)) (q (w 0x13ec31182908123 0x267425181b10b0e 0x8ec1b5839f119a 0x1adc1b289ab1142) (w 0x244402181eb0452 0x10e37085b7118a 0xf404680910b12 0xdc400b801500da))) (q (q (w 0x199200bc009002e 0x24036c39f0a2e 0x545f0806a811b 0xa940d481708123) (w 0x1acc307409593e6 0x4b400b8091018e 0x253c2fe818a8123 0xe0c68689c90aa6)) (q (w 0x1efc3b582c68137 0xe7c5f087c51436 0x23400b80150f66 0x262a04ec091007a) (w 0x140c9826d020a 0x23400481230006 0x1cba001c90f013a 0x17c251841d0826))))) (q (q (q (q (w 0xe7c323868b0f16 0xc01e808d0452 0x1eea001c90f0122 0xe7c14481eb1192) (w 0x5400487b50f66 0x8a435b8058800b 0x9b4374807e80b3 0x16400180c71356)) (q (w 0xc00b80050246 0x9ac314819e80b3 0x27244ec841d0aca 0x1f2c06383830c1e) (w 0x1400480190012 0x175202fc0170006 0x12ec33c810508ca 0x34342a98131083a))) (q (q (w 0x31c00483830c1e 0x1402c808105b6 0xc02f81eb002e 0x21202cc1d5000b) (w 0x54021405f800a 0x1642c4805f0087 0x160018005007a 0x1661c1816907f5)) (q (w 0x16402fc3050fc5 0x1f2c3da852d0fda 0x1aa03fc0150012 0x202035c0050a5a) (w 0xc03f806b00b2 0x23c002c017000a 0x166001808d03d6 0x23402c85890085)))) (q (q (q (w 0xe0018005007a 0x19443ac83470e71 0x1f943e9882b0b6e 0x253c41340058012) (w 0x1e0441087d3058e 0x142c480090fca 0xdc200bc003002e 0xe00b80030012)) (q (w 0x543da83810f65 0x1bf401240178012 0x1664a787ec8087 0x1fc43a4887d0bae) (w 0x1ae01e80090fd6 0x1c8c3b281f510d1 0x1d2443e85d680ff 0x253c024803700fe))) (q (q (w 0xf4004806b007e 0x1da2024c0170086 0x2f40708645176a 0x1240d380b10186) (w 0x12600b8043007a 0x243f581c10fe1 0x10ac0fa87028103 0x524022808112d2)) (q (w 0x69c19680a504da 0x2406480c71392 0x1d2443e80170006 0x11602485b70ca2) (w 0x1f7c3ec85df0e19 0x253c2eb89048103 0x1d2443e895709ee 0x1c8c544821e810b)))))) (q (q (q (q (q (w 0x25a2042c1a7010a 0x210438e81f5112e 0x5ea042c1a7010a 0xa0c18f840f10ee) (w 0xf403580850162 0x124370867d008a 0x10cc19f84a6808b 0x1262ad86c9088a)) (q (w 0x191c37384650435 0x1ecc50c82290092 0x1114021894f0f6a 0xc02280150012) (w 0x4dc2f785608087 0x1ecc18f894f0c86 0x286420d4049802a 0x1d3418f894f0eee))) (q (q (w 0x5400487b5019a 0x16dc328874910fa 0x4dc2f789de810b 0x23600489b309de) (w 0x172c4d2854b0a4d 0x3843448105063e 0x69c05880c3017a 0x14dc107408f8012)) (q (w 0x136c38c870309f2 0x12c40f981ef03ea 0xc7c082803710c2 0x253c046808f08aa) (w 0xf40048049010a 0x1b9c3a486b110fa 0x10e02280430452 0x30c05e80e10c89)))) (q (q (q (w 0x24ec4304049834e 0x23638e808583ea 0x10c3e187eb0092 0x1d32021c0150012) (w 0x543d987bb01ca 0x16dc2e982290dce 0x1f8a024c6e10d0e 0x1dfa047c00911fe)) (q (w 0x77424a409191fe 0x23c048804d0686 0x2f4063803d01da 0x69c03a80b10186) (w 0x11409d86e10cfa 0x248c49384a0811f 0x4ec2228025018e 0x10744928968804b))) (q (q (w 0x1c341e381f5195e 0x1adc00487cb0fa2 0x189c02c409d8452 0x243f1870f0746) (w 0xb0c260877680b3 0x15a42d040a38e06 0x32bc4b484f504da 0x1adc32380a303ea)) (q (w 0x1c52052c09d0452 0x2c447f8757147a 0xf404e8059014a 0x19f4024808f004a) (w 0x10c00180450dc2 0x69c04280a2804b 0x1fac00a87c3018e 0x16dc32887d90012))))) (q (q (q (q (w 0x21841a683348093 0x116c57b8423085a 0x2c439f893b080e 0x1f6400487eb034e) (w 0x16dc328882d0f12 0x16637086870cfa 0xafc41e831901b1 0x1c740fa83a3129e)) (q (w 0x12401e893500b2 0x1f6400487eb0b12 0x10c01288190f12 0x9841c44025808a) (w 0xe0c25c827b0676 0x10e0a984450136 0x11619e811d0605 0xff407081bd0129))) (q (q (w 0xe0c0638d0d138e 0x12600a80090512 0x1660d380c313bd 0x21f429e850b071d) (w 0x1fb43a489571196 0x16438783a3129e 0x1fac3f889b309ee 0x10c2042c0490012)) (q (w 0x23e0d380c301c2 0xf9c047803f0109 0x9400b894f0976 0x32bc612403f8006) (w 0x19f403f84f70082 0x8a437089570daa 0xf401f84bb0e92 0x12ec1f3808f010a)))) (q (q (q (w 0x940248017129e 0x214047808d0006 0x5c4a784bb07ce 0xb9a01fc0250006) (w 0x1062c480150012 0xfc455788f30b8d 0x26944e083a30ad6 0x1fac02c87ed0e1e)) (q (w 0xf44a784510ee6 0x10e00481050086 0x262c13680e10325 0xf9c00481050086) (w 0x1d24465895702a6 0x253c02086e10cfa 0xfe0128003007e 0x21b461f82cb0531))) (q (q (w 0xf2c104856b0b96 0x1cc41dc847105a6 0x1fb43a8843b15c6 0x1f9c3f587f10fc6) (w 0x12ec00487cb0ee6 0x1b8434382290daa 0x12606182708087 0x31c64a81110b31)) (q (w 0x1f6404084f7034e 0x8242d440598fbe 0x31c08285cb00ff 0x23600481a7017a) (w 0xdc17781f5061d 0x174c3288009020a 0x1a1c11486e70b6e 0x12ec04680378dc2))))))))) (q (q (q (q (q (q (q (q (w 0x8a436a804300b2 0x944a7874912ae 0x10200bc017007e 0x5c012801517c2) (w 0x21c1b98028802f 0x1dc0268051173a 0x7d401b870c8053 0x9b425e81930052)) (q (w 0x414430898b03ba 0xc4a7800905e6 0xe00b803f004a 0x13644ac401780b6) (w 0x384513402584aa 0x2d24218402981ba 0x156201bc0dd01c2 0xa438783b7004a))) (q (q (w 0x192012c0090fd6 0xfe06e80e11692 0x9401f81050459 0x243a488e91196) (w 0x1f2a00bc0170006 0x20a012c00901ca 0x26cc03780f30162 0x7fc20888d9007a)) (q (w 0x13dc2ac870f1692 0xf600487eb0fe2 0x1f8c3a880250bb1 0x1b8434380090f96) (w 0x9636b89170c7e 0xfe00481051141 0xe00b8003004a 0x7d443f4017921e)))) (q (q (q (w 0x5a020c70d0fb6 0x14b404c405180b6 0x1f8a02dc0370fc6 0x1f2c014875101ca) (w 0xa402f40658012 0x14b43f680570e1e 0x23a400180090f96 0xfc02880170e92)) (q (w 0x48c0024003802e 0x2408140059692 0x5401980050006 0x403540058006) (w 0x25c072858e802f 0x18fc48b801700b2 0x1b5c4ab868710c6 0xdc3a486e10ab6))) (q (q (w 0x5e00a80030066 0x18fc082807f0559 0x5c02186d70346 0x2f44a784bb006e) (w 0xcc0008009034e 0xca00bc0150006 0xde0018015007a 0x7dc1328023010d)) (q (w 0xb242e5826d0412 0x68c11486470c2a 0x7fc218806f009a 0xc0198b490012) (w 0x5e00b8037002a 0x21143a0828b1901 0x405a806a8047 0x214021403d8006))))) (q (q (q (q (w 0x2d400180150066 0x14001894f007a 0x13dc2ac4005802e 0x22b4145873f0e02) (w 0x232c323808102ea 0xa043a4822912ae 0x2400b83490006 0x14b4002c005006e)) (q (w 0x2402d87ca802f 0x8740114037921e 0x16dc1b3864704da 0x68c08280238452) (w 0x243c00b803703d6 0xc01980050012 0x2d401a4017802a 0xde03c8730806b))) (q (q (w 0x8a01ec0030012 0x14b40048041058a 0x5c01a8349007a 0xc0198009000a) (w 0x2407f4005802a 0x253c00685cc802f 0x2ee4026806f0012 0xcc0028b471692)) (q (w 0x2422006c003002a 0x163c011c1b71742 0x3cc058800d0096 0x245a38bb900de) (w 0x2d2400b84490502 0xc00a8033000a 0x163c47f893a801b 0x55401282c90162)))) (q (q (q (w 0x540198b4903fe 0x8a432386e10cfa 0x2c1a140258502 0x1d405e80e7009a) (w 0xa6c14a8025034e 0x5c224800d04da 0x5401980051692 0x9cc044400b8006)) (q (w 0x16842d18181088e 0x9cc5ce808a801b 0x1bc026800d091a 0x2d242248b471772) (w 0x12342cd894a801b 0x27c13083d6804b 0x13c0ff80e6806b 0x9401a81a701e6))) (q (q (w 0x1124000800b001a 0x1400b80150066 0x2c4011400b8006 0x9b4652806f01e6) (w 0x191c03282c90b1e 0x8a4343863f122e 0x112414086e10dae 0x41400a8033121e)) (q (w 0x1462011c009002e 0x9b40d181eb0a0e 0x8c296800d05e6 0x1124005890f020a) (w 0x5c00a80330012 0xda002c003000a 0x24002800b816a 0x23fc39f40038006)))))) (q (q (q (q (q (w 0x19f40bd40058e6e 0x47425340098dc2 0x561538002801b 0xa00bc22b0005) (w 0x37c001402381c6 0xd615c8002804b 0xa01bc2b50005 0xaec001403d81b6)) (q (w 0x1061138002807f 0xa021c12b0005 0xadc001404b85be 0x13e48f8002809b) (w 0xa028c0b30005 0x153400140579602 0x5600a8b5c80b3 0xa02dc9810005))) (q (q (w 0x159c001405f97b2 0x1ae2a3800280cb 0xa037c1bf0005 0x119c001407799ce) (w 0x206112800280f3 0xa041c5c90005 0x75c001408584d2 0xc60188002810f)) (q (w 0xa017c02f0005 0x18cc00140898c3a 0x2364f680028117 0xa00ec01d0005) (w 0x684001408f93ee 0x26612f8002812b 0xa013c0270005 0xbfc001409b838a)))) (q (q (q (w 0x27e1848002813b 0x212001c2210005 0xaf401f4085848a 0x10c04e80948147) (w 0x1a2c14b80548087 0x240c05640958452 0x1ef404c80550ab6 0x276412831f1056)) (q (w 0x252052c46b15c5 0x15404e80990046 0xf8c02740958132 0x2642c9409d8102) (w 0x20aa054c02312b6 0xcc0548825029e 0x25604c8055012a 0x203440180a50ea9))) (q (q (w 0x1b84343841f014b 0x2172054c099129e 0xf041e384db0b16 0x1d2404584b110fa) (w 0xc7c40984bb104e 0x20ac4a78805104a 0x25404c80230152 0x25604a807b01fe)) (q (w 0x1912054c4290335 0x2a400240918122 0x13c635896c800b 0x12056c03d004a) (w 0x8c09640058162 0xcc4193844a815f 0x1e3c34380bb0172 0x1b84347852701b2))))) (q (q (q (q (w 0x253c1e083c7104e 0x204c3c088210f7a 0xf42059c825063e 0x8c057895b129e) (w 0x2b40028270815f 0x2cc370867d0d0e 0x33ba002c09900aa 0x5c0a6802d00e6)) (q (w 0x12ec02c85a9006a 0x3f403a80f3129e 0x2bc01180050132 0x1601e8025012a) (w 0x204c4a783e30201 0x2bc01180050eb2 0x2be01e8192800b 0x1bc1f980ad1181))) (q (q (w 0x25a434382bd03ba 0x253c1ef86e11316 0xf4012807b0132 0x54c045406f84da) (w 0xf4057804300de 0x140118099004a 0x1403d80ff012a 0x1d3416a82ee800b)) (q (w 0x2b5c1d2406f8f6a 0x2b616c806e812b 0xbea04ac095007d 0x74a059c03702de) (w 0x123436340bd8bfe 0xe32064c2730762 0xe64248838b069e 0x24244898465094e)))) (q (q (q (w 0x19b402a80050a06 0x245437086870cfa 0x8c4a7874910fa 0x212c34440cf8132) (w 0x33c20e831a81a3 0x19f443e89150782 0x253c02a86e10e92 0x32a067c0990046)) (q (w 0x1dc0d983790042 0x2e7467f8075034e 0x27d432240758132 0xeca065c729176a) (w 0x8fc22f827100fe 0x32c04c82290daa 0x1b5403a823f08be 0x26402a80050452))) (q (q (w 0x253c25d8023019e 0x1fc203ac03d004a 0xffc38740398072 0x1fe3f587ed0fc6) (w 0x1cfc38083ff0e81 0x1fc1d986ef04ee 0x31c41178c6280ff 0x35c17d40cf99d2)) (q (w 0x16a2067c0cf0096 0x1d2435880cf0166 0xf404c808f0036 0x1d44a784bb0046) (w 0x244c1a787b88037 0x1bbc51640b39212 0x1a1c05980cf8eae 0xf7c2db86510dc2))))))) (q (q (q (q (q (q (w 0x1a1c00d80550a06 0x2644a780230dc2 0x1f8c1f1875081ab 0x1fc13840d78fda) (w 0x6c02a8313029a 0x5c01a820900b2 0x12ec03a80990b52 0x35401e8023129e)) (q (w 0x1cc03f40d9804a 0x250c31d402d805a 0xffc38140738e82 0x69c03983e30ebe) (w 0x15406780d9005a 0xd410485b70ca2 0x9401e85a9002e 0x12ec00d80d501ae))) (q (q (w 0x1ce04c894f0046 0x1eec3e283e30e99 0x1ce4a7802300e6 0x119405883510951) (w 0x163c05a8909034e 0x1fe04c805507be 0x534138802d000d 0x82401a8017016a)) (q (w 0x1fc02c85a901ae 0x14012803d0036 0x19f4039803300aa 0x1d425d80230dc2) (w 0x1c72002c099129e 0x45200bc723089e 0x138404a401b80fa 0xd6061826a805b)))) (q (q (q (w 0x9403c80d11181 0x1d2443e8049007a 0x10c2024c099129e 0x6c0248041006a) (w 0xd60028025007a 0x2c406180911679 0x25a41f9805c8093 0x69c13580b50136)) (q (w 0x9b4370867d0092 0xf7c05780430036 0x12ec0458025007a 0x26401a8023129e) (w 0x16487800500f6 0x6e4b782a31681 0x1d7a01ac26d02c5 0x223a021c0050282))) (q (q (w 0x5e420540498282 0x43c1df877280b3 0x7ac1b285c480bb 0x1adc32388a104ea) (w 0x1ce2db89110452 0x1d63f8834b0e61 0x8e203ec0130105 0x1904394407f8652)) (q (w 0xf4012805700b6 0x25616a82b28123 0x5600a80d30101 0x23144508857125d) (w 0x664ad80190dc2 0x227c13b81bb0e49 0x26e17280048133 0x1e402b85bf00b5))))) (q (q (q (q (w 0x8c00c800480af 0x7a4368401981fe 0x16618f8058815f 0x31401e802300fd) (w 0x2944848d1680ff 0x231434383d1093e 0x6c11140a58dc2 0x1b84462895b0cca)) (q (w 0x6e49f85b71222 0x1ec03f8023000a 0x5600c801510be 0x242440980a90e6d) (w 0x2a429680a48153 0x8c00a805512b6 0x1cda00ac01900f6 0xa04484875701f2))) (q (q (w 0x2944848812814b 0x54011895b0502 0x1c3c1db88f8802b 0x1f8c47d87f0814b) (w 0x2a611f8731128e 0x8da04ac4730129 0x26403740cf84da 0x8d439a406f8692)) (q (w 0x1c8a068c8110e26 0x19ec0f487010516 0x8a436a81af046e 0x1d603a87b481a7) (w 0x207a068c0d10fc1 0x3563dd87370696 0x45c09382e3007d 0xf40128119024a)))) (q (q (q (w 0x107424284a881b3 0x3cc02a80b10012 0x3645a4807110be 0x54011852d173a) (w 0x1421880568013 0x2a202bc03d004a 0x217c11f80551356 0x8c00280571692)) (q (w 0xac02d40578012 0xae01e80250102 0x7ac32880e905d5 0xa0404b85b71212) (w 0x2d2411f80a90b1e 0x2402b82810056 0xfa004c023000a 0x46408b800f015e))) (q (q (w 0xf4012800500b6 0x1bc052805480af 0x19b4328800b008e 0x5429686e10b6e) (w 0x2fd2023c009000a 0x30c0798027019e 0x2c02b803d008e 0x1c3a023c0050012)) (q (w 0x2963da87eb06f6 0x1faa042c08504cd 0xedc44e805500fe 0xd244b487b500ea) (w 0x3ca03ac23f0016 0xd2404b867b004e 0x1d4061800b007a 0x240058057008e)))))) (q (q (q (q (q (w 0x140c02a4009800a 0x1944048809910be 0x35c37085b70d0e 0x2cc2c740278046) (w 0x1b8434380270502 0x1a22013c02301ae 0x9c5a48047813a 0x2401e8025000a)) (q (w 0xf7c2228a70804f 0x236421d83b900af 0x16dc343865100de 0xf401280150dc2) (w 0x2c00280090046 0x11cc0ce406f804e 0x20402d8689001e 0x3e01e8025009e))) (q (q (w 0xf401284870109 0x3c0618057019e 0x14011803d03b2 0x94023400f802a) (w 0x3c0374047807a 0x3e00480270016 0x2c11f823701ad 0x300c06980d080af)) (q (w 0x2c06b823704da 0x3c013802300ae 0x147a004c0050012 0xe14185835d1656) (w 0x8c012807719e6 0x14b424c8015011e 0x16bc39b400f8012 0x1074066819b053a)))) (q (q (q (w 0x1ec09780ab00aa 0x24443708687173a 0x14b400780278b6e 0x540048023000a) (w 0x1dc6798006801f 0x12c03e4057811e 0x14013857f000e 0x3c0238057011e)) (q (w 0x2400a802300f6 0x20c15e817c801f 0x13c08b812700f2 0x3c03d803d004a) (w 0x1a1c2d740278012 0x15404b86e101aa 0x2403d802710be 0x33fa004c00f0046))) (q (q (w 0x2401380230d6a 0x3c0118015173a 0x3e02680128013 0x1413b80590e7d) (w 0x4e4e78903119e 0x9dc009803b0e69 0x1fac05f80388027 0x60c01640158e62)) (q (w 0x148c2e88513095e 0x40364027869e 0x10a43c5402d8fca 0x3fc1cf87310fca) (w 0xb63f2802d00aa 0x1141a483b71139 0x1fac00480050046 0x32425640398a5a))))) (q (q (q (q (w 0x251c05281db083a 0x14296803900aa 0xe601687b50012 0x144c8869100b5) (w 0x112406b403b888a 0x1411486b7139a 0xb601680390fda 0x184c01cc85f00b5)) (q (w 0x14b43f5814109ee 0x14b400a404d800a 0x1ed4002804d00aa 0x273200ac02d0fe2) (w 0x1411486b70072 0x10bc0e340398fda 0x2401c8055128e 0x1fc411f87b50e62))) (q (q (w 0x3ca00ac015005a 0x54063801d0062 0x33f43f1401d8012 0x1f8439884290046) (w 0x165a00ec7e5003a 0x1d440358473057a 0x8c46c87e3013e 0x240438041004a)) (q (w 0x16a018c03b005b 0x22c27680510186 0x2400289910046 0x184a016c031005a) (w 0x3040288411026e 0x1fac27b8005018e 0xb43f880090a5a 0x281c10380f28063)))) (q (q (q (w 0x14b401880398116 0x10400280250046 0xa43f140318012 0x1fb402089cd004e) (w 0x1b5c35782290d6e 0x74018802d0012 0x1c0200ac005002a 0x7605b873f06f6)) (q (w 0x60c19182e10395 0x942908beb0a3e 0x21ac4ab84770a82 0x191c32680bd0656) (w 0x19040f58a7b04c6 0x5242228045023a 0x1400c852d002a 0x1ca013c0230012))) (q (q (w 0x17405c80bb04a6 0x26ac488801304de 0x9c02a85b70ab6 0x1400c852d002a) (w 0x3dc021825a804f 0x16dc3178281016e 0xb2416a87248053 0x8a432380050052)) (q (w 0x94c66c80f28053 0xa417480130162 0x9c2db855b1222 0x1400c852d002a) (w 0xcc0f580ac8027 0x4e00a80050026 0x4c013c09b0029 0x1d7c18f862a8053)))))))) (q (q (q (q (q (w 0x31d414080f7016e 0x2dc2db862f04b6 0x1cfa016c0050502 0x54016874503a2) (w 0x14b40028281047e 0x32014c0130052 0x268420e8abd0732 0x2400284f7075a)) (q (w 0x8c3e4872d0066 0x8fc014852d0f86 0x3600c80150026 0x262009c00902d9) (w 0x1400a82290c8e 0xb657189428053 0xd9c13b89bd0e81 0x7ac1c28465005a))) (q (q (w 0x8a437380150b1e 0x8c00c86e10d0e 0x2c002800d0052 0x2543dd400b8052) (w 0x2c01987c50e9a 0x8c002800d002a 0x1bea013c0270017 0x2e744a18cb10732)) (q (w 0x191c00081eb0592 0x5401380050452 0x8fc011800d0032 0x166c551400b8016) (w 0x264c01780650526 0x144133803d022a 0x24020808d018e 0x111442c8016801b)))) (q (q (q (w 0x1ec4551864700d2 0x4dc136802f05e2 0x99c4a481eb0822 0x1406380c100a2) (w 0x8c01c80090082 0x1402080250a5a 0x264c02840178012 0x22c012803d140e)) (q (w 0x2400b800d0046 0x3600c800b002a 0x340158b490169 0xd4a005c0150016) (w 0x112400f400d8282 0x5e011816c802b 0x6c34588570005 0x8c4ad807b0452))) (q (q (w 0xe005852d000a 0x1dc0478cf30625 0xc011801b0033 0x2403d80050a5a) (w 0x34415401b8016 0x812006c739104a 0x2f0c296800d0046 0x1400d800300aa)) (q (w 0xf42001c00b00f6 0xc011895b0c92 0x3605185968007 0x3410480370939) (w 0x3c14e815d08e6 0x1d2400e88e90046 0x14b400b8055002a 0x24005807b000a))))) (q (q (q (w 0x5e0048016802b 0x1a44ac8611014d 0x206c38f80b70f72 0x24c43a0878d1062) (w 0x6e3a488cb0dae 0xfa00ec6a90a85 0x7200fc2f9006a 0x1c0af8b9f03ba)) (q (w 0x29c1f4801f0096 0x1adc04785890812 0x762ad89030452 0x9e39283e30e6d) (w 0x119425583990039 0x740068354803b 0x2dc00f82bd006e 0x8341b0801b004e))) (q (q (w 0x4402b80ab083a 0x8c5ce8047001e 0x5c02a82290dce 0x24005807b000a) (w 0x7b437d400d802a 0xd5c03185bb0e2a 0xf5c07983b900c2 0x17c0238037018a)) (q (w 0x10fc1238399057a 0x47425481390956 0x1b5c002852d0046 0x2c00487491196) (w 0xf801a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761313),(1,15032836128),(2,46),(3,98967590600839),(4,115),(5,192),(6,16711950391),(7,127008694263863),(9,136904298938583),(12,9187460451086820843634),(17,219),(18,139),(19,14630608920),(25,12214255649),(27,1548467),(30,147),(35,1917062),(36,463901001410535466),(41,56630687686673),(42,14362787926),(51,74961887327287293757808687),(59,12953428113),(61,1581239),(68,106115020177522),(71,16711688373),(73,123157516566560),(80,1053936882281431087),(101,74961886975982336117235767),(126,9664471073),(142,121510666362994),(144,15705309290),(153,14228750536),(156,123709823836305),(174,91282385865063193073369135),(200,136354543091917),(242,15201058475169784070232),(264,111225639894958074438746146),(276,413),(286,69521499588920502886522927),(291,1116998823077609519),(320,704545),(324,986406528108871734),(334,11142869327603392962588),(393,8043744285425212391538),(442,15385386260885708177437),(444,6494028612805793497224),(458,183623811121166),(488,1053965472737525852),(497,7181393949),(554,196828017123363),(583,6510313560),(685,420),(875,416),(932,424),(948,56630755123222),(1125,3481935),(1140,3481903),(1197,15034171485),(1255,3449191),(1348,1228815),(1374,1117010367546597430),(1404,819754099772031030),(1486,15101280457),(1624,1117016417009008840),(1657,136902151053457),(1663,1117016417008943248),(1684,1117015867521679457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546962 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x57415e803706e9 0x47409c8247053a 0x1b5c03d80050046 0x2c004874911d2) (w 0xde2007c00f001a 0x22401083130406 0x1dc03880a101e6 0x8c0238b9d19fe)) (q (w 0x24002852d004a 0x84442040118016 0x8cc04481830092 0xde40ee8203000e) (w 0x1c422a80f30042 0x1540048cff00ee 0xf94658839900f6 0x1adc00581910266))) (q (q (w 0x142ad89cf0452 0x32c006800f0022 0x1ec02a8025007a 0x3c0118b9d0022) (w 0xc003c00b001a 0x1dc6798af88007 0xc049400d80f6 0x1eea007c00b00f6)) (q (w 0x14b43e2802307c6 0x2c03d80030e9a 0x13dc20e81e48023 0x47425484ab0452) (w 0xa2400987c90f86 0x4400780090006 0x1c2a009c00b00f6 0x14047800d00a6)))) (q (q (q (w 0x4c02a80110f86 0x36001800b00f6 0x232c0588a890729 0x32c43a487690732) (w 0x2af402a831f173a 0x3c006802300f6 0x1ec00980030f86 0x8f2001c0110016)) (q (w 0x4002801901fa 0x1ec00180230502 0x2629680090016 0x1403380011a51) (w 0x1ec00180230502 0x1c004852d0016 0x2c03d80030066 0x9c214848e8003))) (q (w 0x8c4ad812107a2 0x1c00182810002 0x2c03d80030066 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h62 h76 h77 h78 h79 h80 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4099,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1222,Z2179,Z3498⟩,⟨Z377,Z1406,Z2356,Z3733⟩,⟨Z794,(R u34 (R u1 Z1666 1) 34),Z2671,(R Z3895 u76 76)⟩,⟨(R u82 Z1012 82),(R u39 Z1959 39),Z2995,Z3999⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4133,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1265,Z2226,Z3564⟩,⟨(R u77 (R u65 Z449 65) 77),(R Z1441 u76 76),(R Z2459 u64 64),Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1764 39),Z2753,Z3915⟩,⟨Z1063,(R u39 Z2020 39),(R (R Z3119 u123 123) u128 128),Z4023⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,(R u82 Z1316 82),Z2252,Z3596⟩,⟨Z554,Z1502,Z2541,Z3831⟩,⟨Z935,(R u98 Z1837 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3935 u76 76)⟩,⟨Z1129,Z2076,Z3323,Z4043⟩⟩,⟨⟨Z300,Z1370,(R u77 Z2320 77),Z3665⟩,⟨(R u79 (R u77 Z659 77) 79),(R (R Z1551 u78 78) u126 126),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u18 Z971 18),Z1905,(R (R Z2960 u123 123) u125 125),(R Z3956 u78 78)⟩,⟨(R u56 Z1186 56),(R Z2114 u97 97),Z3397,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4117,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R Z2195 u59 59),Z3515⟩,⟨(R Z401 u80 80),Z1412,(R (R Z2380 u78 78) u126 126),Z3756⟩,⟨(R Z802 u15 15),(R u98 Z1735 98),Z2700,Z3900⟩,⟨Z1027,(R u39 Z1967 39),Z3071,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4138,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1277,Z2230,Z3575⟩,⟨Z471,Z1452,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799⟩,⟨(R u82 Z906 82),Z1792,(R u62 (R u56 Z2768 56) 62),(R Z3921 u76 76)⟩,⟨Z1074,(R u56 Z2028 56),(R u62 Z3194 62),Z4027⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),Z2266,Z3615⟩,⟨Z558,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z941,(R u98 Z1841 98),Z2921,(R Z3942 u78 78)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2086,Z3328,Z4048⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1392 u95 95) u123 123),(R u62 Z2332 62),Z3683⟩,⟨Z687,Z1623,(R u119 Z2627 119),Z3874⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),Z3982⟩,⟨Z1190,(R u34 Z2122 34),Z3437,Z4072⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1242,Z2205,Z3538⟩,⟨Z406,Z1418,(R u63 Z2394 63),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨Z1039,(R (R u39 Z1981 39) u55 55),Z3091,Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1286,Z2235,Z3582⟩,⟨Z512,(R (R (R Z1473 u13 13) u31 31) u61 61),Z2499,Z3806⟩,⟨(R u82 Z912 82),(R u34 Z1810 34),(R u127 (R u119 Z2850 119) 127),(R Z3925 u76 76)⟩,⟨(R u18 Z1094 18),Z2055,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4032⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1344,Z2276,Z3619⟩,⟨Z572,(R u62 Z1513 62),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z952,(R u39 Z1867 39),(R (R Z2934 u59 59) u61 61),(R Z3946 u78 78)⟩,⟨Z1156,Z2093,Z3337,Z4055⟩⟩,⟨⟨(R u79 Z331 79),Z1397,Z2338,Z3703⟩,⟨(R u79 (R u77 Z761 77) 79),(R (R Z1631 u31 31) u64 64),(R u119 Z2639 119),Z3879⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),Z2969,Z3986⟩,⟨(R u56 Z1198 56),(R u34 Z2134 34),Z3458,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1259,(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨(R u1 Z426 1),Z1427,Z2446,Z3769⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1751 39),(R u119 Z2729 119),Z3910⟩,⟨Z1048,Z2011,(R (R Z3096 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R u18 Z1297 18),Z2241,Z3591⟩,⟨Z528,(R u77 Z1490 77),Z2525,Z3827⟩,⟨Z922,(R u98 Z1827 98),(R u56 Z2875 56),(R Z3931 u76 76)⟩,⟨(R u82 Z1114 82),Z2064,Z3317,Z4039⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1364 u31 31) u59 59),(R (R Z2300 u13 13) u61 61),Z3637⟩,⟨Z590,(R u62 Z1520 62),Z2604,Z3860⟩,⟨Z965,Z1887,Z2947,(R Z3952 u78 78)⟩,⟨(R u119 Z1174 119),Z2103,Z3353,Z4059⟩⟩,⟨⟨(R u79 Z343 79),Z1401,Z2344,Z3719⟩,⟨Z790,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u56 Z2653 56),Z3883⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R u62 Z2978 62),Z3995⟩,⟨Z1211,(R u98 Z2154 98),Z3491,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1225,Z2185,Z3501⟩,⟨Z378,Z1407,Z2357,Z3735⟩,⟨Z795,(R u34 (R u1 Z1668 1) 34),Z2682,(R Z3896 u78 78)⟩,⟨Z1023,(R u39 Z1962 39),Z3007,Z4000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1268,Z2227,Z3566⟩,⟨(R u77 (R u65 Z450 65) 77),(R Z1444 u76 76),(R Z2460 u64 64),Z3787⟩,⟨(R u82 Z901 82),(R u39 Z1765 39),(R u62 (R u56 Z2755 56) 62),Z3916⟩,⟨Z1069,(R u56 (R u39 Z2021 39) 56),(R (R Z3120 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4159,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z1319 82),Z2254,Z3604⟩,⟨(R u79 Z555 79),Z1503,(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨Z936,(R u98 Z1838 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3937 u76 76)⟩,⟨Z1130,Z2077,Z3324,Z4044⟩⟩,⟨⟨(R u39 Z304 39),Z1381,(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R Z1552 u78 78) u126 126),(R u119 Z2621 119),Z3866⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),(R Z3958 u78 78)⟩,⟨Z1187,(R Z2115 u97 97),Z3412,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4118,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1236,(R Z2196 u59 59),Z3517⟩,⟨(R Z403 u80 80),Z1413,(R u63 Z2385 63),Z3758⟩,⟨Z830,(R u98 Z1736 98),Z2706,Z3901⟩,⟨Z1032,(R u39 Z1971 39),Z3085,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1280,Z2231,Z3577⟩,⟨Z472,(R (R Z1469 u31 31) u61 61),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3800⟩,⟨(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),(R (R Z2805 u120 120) u126 126),(R Z3922 u76 76)⟩,⟨Z1076,(R u56 Z2030 56),(R u62 Z3195 62),Z4028⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),(R Z2271 u76 76),Z3616⟩,⟨(R Z562 u76 76),Z1508,(R u98 (R u82 Z2577 82) 98),Z3842⟩,⟨Z948,Z1852,Z2922,(R Z3943 u78 78)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2088,Z3331,Z4050⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1393 u95 95) u123 123),Z2333,Z3684⟩,⟨Z688,(R (R Z1628 u31 31) u64 64),(R u119 Z2632 119),Z3875⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),Z2965,Z3983⟩,⟨(R u56 Z1191 56),(R u34 Z2125 34),Z3439,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1247,(R (R Z2217 u111 111) u123 123),Z3539⟩,⟨(R u1 Z414 1),Z1421,(R u63 (R u39 Z2396 39) 63),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨Z1043,(R (R u39 Z1982 39) u55 55),(R (R Z3092 u59 59) u64 64),Z4012⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,Z1288,Z2236,Z3586⟩,⟨Z515,Z1478,Z2511,Z3808⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R (R u119 (R Z2855 u103 103) 119) u120 120),(R Z3926 u76 76)⟩,⟨(R u82 Z1103 82),(R (R Z2058 u103 103) u120 120),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4034⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z1349,Z2281,Z3620⟩,⟨Z574,(R u62 Z1515 62),Z2594,Z3854⟩,⟨Z960,(R u39 Z1868 39),(R (R Z2935 u59 59) u61 61),(R Z3947 u78 78)⟩,⟨(R u119 Z1162 119),Z2094,Z3339,Z4056⟩⟩,⟨⟨Z332,Z1398,(R u62 Z2339 62),Z3706⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1643,(R Z2644 u123 123),Z3880⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R u62 Z2971 62),Z3987⟩,⟨(R u56 Z1200 56),(R u98 Z2145 98),Z3470,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1260,(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨(R u77 (R u65 Z443 65) 77),Z1429,Z2448,Z3771⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1752 39),(R u119 Z2738 119),Z3911⟩,⟨Z1051,(R u56 (R u39 Z2014 39) 56),Z3113,Z4018⟩⟩,⟨⟨⟨Z159,Z4150,Z159,Z159⟩,(R u18 Z1299 18),Z2242,Z3593⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R Z2537 u97 97),Z3828⟩,⟨Z924,(R u98 Z1828 98),(R u56 Z2878 56),(R Z3932 u76 76)⟩,⟨(R u82 Z1115 82),Z2065,Z3318,Z4040⟩⟩,⟨⟨Z276,(R (R Z1366 u31 31) u59 59),(R (R Z2302 u13 13) u61 61),Z3639⟩,⟨(R u79 (R u77 Z656 77) 79),Z1521,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨Z966,Z1898,Z2948,(R Z3953 u78 78)⟩,⟨(R Z1176 u95 95),Z2106,Z3372,Z4060⟩⟩,⟨⟨(R Z349 u103 103),Z1402,(R u62 Z2345 62),Z3721⟩,⟨Z791,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u56 Z2654 56),Z3884⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R u62 Z2984 62),Z3996⟩,⟨Z1213,(R u98 Z2157 98),Z3493,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4115,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1230 u120 120),(R Z2191 u59 59),Z3505⟩,⟨Z389,Z1410,(R (R Z2378 u78 78) u126 126),Z3737⟩,⟨Z796,(R u34 (R u1 Z1669 1) 34),(R Z2696 u120 120),Z3898⟩,⟨Z1025,(R u39 Z1963 39),(R Z3016 u126 126),Z4002⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1273,Z2228,Z3572⟩,⟨(R u65 Z452 65),(R Z1446 u76 76),Z2472,Z3789⟩,⟨(R u82 Z902 82),Z1780,(R u62 Z2762 62),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1070,(R u56 Z2025 56),(R Z3121 u123 123),Z4025⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),Z2255,Z3613⟩,⟨(R u79 Z556 79),(R u62 Z1504 62),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z937,(R u98 Z1839 98),Z2912,(R Z3938 u76 76)⟩,⟨Z1135,Z2080,Z3325,Z4045⟩⟩,⟨⟨Z306,(R (R Z1389 u95 95) u123 123),Z2329,Z3680⟩,⟨(R u77 Z664 77),Z1606,Z2623,Z3868⟩,⟨(R u18 Z973 18),(R u34 Z1910 34),(R Z2962 u123 123),(R Z3959 u78 78)⟩,⟨Z1188,Z2117,Z3432,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1239,Z2198,Z3524⟩,⟨(R Z404 u80 80),Z1414,(R u63 Z2388 63),Z3759⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1737 98),Z2710,Z3902⟩,⟨Z1037,(R u39 Z1976 39),Z3086,Z4007⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1282,Z2232,Z3578⟩,⟨Z475,(R (R (R Z1470 u13 13) u31 31) u61 61),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3801⟩,⟨(R u82 Z909 82),(R (R Z1795 u97 97) u103 103),(R u127 (R u119 Z2843 119) 127),(R Z3923 u76 76)⟩,⟨(R u18 Z1081 18),(R u56 Z2031 56),(R u62 Z3197 62),Z4029⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z1341,(R Z2273 u76 76),Z3617⟩,⟨Z568,(R u62 Z1509 62),(R u98 (R u82 Z2583 82) 98),Z3847⟩,⟨Z949,(R u39 Z1854 39),Z2932,(R Z3944 u78 78)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2089,Z3333,Z4051⟩⟩,⟨⟨(R u39 Z319 39),Z1394,(R u62 Z2335 62),Z3686⟩,⟨(R Z694 u13 13),(R (R Z1629 u31 31) u64 64),(R u119 Z2633 119),Z3876⟩,⟨Z995,(R u34 Z1924 34),(R u62 Z2966 62),Z3984⟩,⟨(R u56 Z1192 56),(R u34 Z2128 34),Z3451,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,(R Z2218 u111 111),Z3540⟩,⟨(R u1 Z420 1),Z1424,(R u63 (R u39 Z2399 39) 63),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1044,(R (R u39 Z1983 39) u55 55),(R (R Z3093 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨Z146,Z4147,Z146,Z146⟩,(R u18 Z1290 18),Z2239,Z3587⟩,⟨Z521,(R u77 Z1479 77),Z2512,Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1813 34),(R u56 Z2871 56),(R Z3929 u76 76)⟩,⟨(R u82 Z1107 82),(R (R Z2060 u103 103) u120 120),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4035⟩⟩,⟨⟨Z249,Z1355,(R Z2297 u61 61),Z3632⟩,⟨Z585,(R u62 Z1516 62),Z2597,Z3858⟩,⟨Z961,Z1877,(R (R Z2938 u59 59) u61 61),(R Z3950 u78 78)⟩,⟨(R u119 Z1165 119),Z2096,Z3341,Z4057⟩⟩,⟨⟨(R u79 Z334 79),Z1399,(R u62 Z2341 62),Z3716⟩,⟨Z788,(R (R Z1653 u80 80) u95 95),Z2647,Z3881⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R u62 Z2972 62),Z3988⟩,⟨(R u56 Z1202 56),(R u98 Z2148 98),Z3488,Z4083⟩⟩⟩,⟨⟨⟨⟨Z113,Z4130,Z113,Z113⟩,Z1262,Z2223,Z3560⟩,⟨(R u65 Z446 65),Z1433,(R Z2456 u64 64),Z3773⟩,⟨(R u18 Z890 18),(R u39 Z1753 39),(R u119 Z2739 119),Z3912⟩,⟨Z1057,(R u56 (R u39 Z2017 39) 56),Z3117,Z4019⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4153,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1303 18),Z2243,Z3594⟩,⟨(R u79 Z550 79),Z1500,(R Z2538 u97 97),Z3829⟩,⟨Z926,(R u98 Z1829 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3933 u76 76)⟩,⟨(R u82 Z1119 82),Z2067,Z3319,Z4041⟩⟩,⟨⟨Z277,(R (R Z1367 u31 31) u59 59),(R u77 Z2309 77),Z3641⟩,⟨(R u79 (R u77 Z657 77) 79),Z1527,(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨Z967,(R (R Z1900 u97 97) u103 103),Z2958,(R Z3954 u78 78)⟩,⟨Z1182,Z2109,Z3392,Z4062⟩⟩,⟨⟨Z353,Z1403,(R u62 Z2348 62),Z3722⟩,⟨Z792,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u56 Z2664 56),Z3885⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z2989,Z3997⟩,⟨Z1214,(R u98 Z2160 98),Z3495,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1231 u120 120),(R Z2193 u59 59),Z3506⟩,⟨(R Z400 u80 80),Z1411,(R (R Z2379 u78 78) u126 126),Z3739⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R Z2699 u120 120),Z3899⟩,⟨Z1026,(R u39 Z1965 39),(R Z3017 u126 126),Z4004⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1274,Z2229,Z3574⟩,⟨Z460,Z1447,(R (R Z2482 u111 111) u128 128),Z3791⟩,⟨(R u82 Z903 82),Z1781,(R u62 (R u56 Z2767 56) 62),(R Z3920 u76 76)⟩,⟨Z1072,(R u56 Z2027 56),(R (R Z3122 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1325 82),Z2261,Z3614⟩,⟨(R u79 Z557 79),Z1506,(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z938,(R u98 Z1840 98),Z2920,(R Z3941 u78 78)⟩,⟨Z1141,Z2083,Z3327,Z4047⟩⟩,⟨⟨(R u39 Z307 39),(R (R Z1390 u95 95) u123 123),Z2331,Z3682⟩,⟨(R (R u77 Z669 77) u78 78),Z1620,(R u119 Z2626 119),Z3873⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R Z2963 u125 125),Z3981⟩,⟨(R u56 Z1189 56),(R u34 Z2119 34),Z3434,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4121,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1241,Z2200,Z3536⟩,⟨(R Z405 u80 80),Z1415,(R u63 (R u39 Z2390 39) 63),Z3760⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3903⟩,⟨Z1038,(R (R u39 Z1979 39) u55 55),Z3087,Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1285,Z2233,Z3579⟩,⟨(R Z484 u2 2),(R (R (R Z1471 u13 13) u31 31) u61 61),Z2488,Z3803⟩,⟨(R u82 Z910 82),Z1799,(R u127 (R u119 Z2847 119) 127),(R Z3924 u76 76)⟩,⟨(R u18 Z1087 18),Z2052,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4031⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1343,(R Z2275 u76 76),Z3618⟩,⟨Z571,(R u62 Z1510 62),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z951,(R u39 Z1866 39),(R (R Z2933 u59 59) u61 61),(R Z3945 u78 78)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2091,Z3335,Z4054⟩⟩,⟨⟨(R u79 Z328 79),Z1395,(R u62 Z2337 62),Z3697⟩,⟨(R Z695 u13 13),(R (R Z1630 u31 31) u64 64),Z2636,Z3878⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),Z2968,Z3985⟩,⟨(R u56 Z1197 56),(R u34 Z2131 34),Z3456,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3542⟩,⟨(R u1 Z421 1),Z1425,Z2435,Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),Z1746,(R u119 Z2727 119),Z3909⟩,⟨Z1046,(R (R u39 Z1984 39) u55 55),(R (R Z3094 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨Z150,Z4148,Z150,Z150⟩,(R u18 Z1293 18),Z2240,Z3589⟩,⟨Z522,(R u77 Z1481 77),Z2513,Z3826⟩,⟨Z917,(R u98 Z1826 98),(R u56 Z2872 56),(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),(R (R Z2062 u103 103) u120 120),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4036⟩⟩,⟨⟨Z261,(R (R Z1363 u31 31) u59 59),(R (R Z2299 u13 13) u61 61),Z3635⟩,⟨Z588,(R u62 Z1519 62),Z2598,Z3859⟩,⟨Z963,Z1886,Z2946,(R Z3951 u78 78)⟩,⟨(R u119 Z1168 119),Z2102,Z3343,Z4058⟩⟩,⟨⟨(R u79 Z340 79),Z1400,(R u62 Z2343 62),Z3718⟩,⟨Z789,(R (R Z1654 u95 95) u128 128),(R u56 Z2652 56),Z3882⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R u62 Z2977 62),Z3991⟩,⟨Z1210,(R u98 Z2151 98),Z3489,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1264,Z2224,Z3561⟩,⟨(R u65 Z447 65),Z1438,(R Z2458 u64 64),Z3774⟩,⟨(R u18 Z894 18),(R u39 Z1763 39),(R Z2751 u125 125),Z3913⟩,⟨Z1058,(R u56 (R u39 Z2019 39) 56),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z173,Z4155,Z173,Z173⟩,Z1311,Z2250,Z3595⟩,⟨(R u79 Z551 79),Z1501,(R Z2539 u97 97),Z3830⟩,⟨Z934,(R u98 Z1836 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3934 u76 76)⟩,⟨(R u82 Z1120 82),Z2070,Z3321,Z4042⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1369,(R u77 Z2311 77),Z3661⟩,⟨(R u79 (R u77 Z658 77) 79),Z1528,(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨Z970,(R (R Z1901 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),(R Z3955 u78 78)⟩,⟨Z1184,(R Z2112 u97 97),Z3395,Z4063⟩⟩,⟨⟨Z361,Z1404,(R u62 Z2349 62),Z3724⟩,⟨Z793,(R u34 (R u1 Z1663 1) 34),(R u56 Z2665 56),Z3886⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),Z2994,Z3998⟩,⟨Z1216,Z2170,Z3496,Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
