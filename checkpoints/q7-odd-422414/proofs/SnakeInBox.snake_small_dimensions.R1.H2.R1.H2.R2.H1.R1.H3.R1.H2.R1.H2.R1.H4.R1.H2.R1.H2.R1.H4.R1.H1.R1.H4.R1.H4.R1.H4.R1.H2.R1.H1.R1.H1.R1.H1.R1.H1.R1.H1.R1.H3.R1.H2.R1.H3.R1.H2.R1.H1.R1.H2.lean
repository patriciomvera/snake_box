import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2553309 : Store4 := (node (node (node (node (node (lf 155655) (lf 8929061901273685835922) (lf 59380809351242) (lf 16912449603)) (node (lf 5570453523) (lf 103366643826842) (lf 139104933028083) (lf 5570453523)) (node (lf 10805780625) (lf 6241755211) (lf 3277117) (lf 10805780625)) (node (lf 129205167055019) (lf 1810645) (lf 10469810204) (lf 129205167055019))) (node (node (lf 10134560903) (lf 31339772796951) (lf 68727060930605) (lf 16242221170)) (node (lf 3691192343) (lf 95509714816837451367415836) (lf 66527433523256) (lf 3691192343)) (node (lf 1876149) (lf 63227757764691) (lf 3178857) (lf 1876149)) (node (lf 26941189349415) (lf 1769632) (lf 15436374118) (lf 26941189349415))) (node (node (lf 5033385995) (lf 66524279136309) (lf 1892527) (lf 138554572243056)) (node (lf 396347555212083208) (lf 614467) (lf 139104597278908) (lf 396347555212083208)) (node (lf 100617059360903) (lf 14832804051) (lf 9663963152) (lf 100617059360903)) (node (lf 3288702993) (lf 1908965) (lf 126455514972206) (lf 3288702993))) (node (node (lf 3154239499) (lf 136901614280857) (lf 63228495937586) (lf 3154239499)) (node (lf 837755303000948874) (lf 5839052807) (lf 3195173) (lf 837755303000948874)) (node (lf 8560118009301034123400) (lf 14564368537) (lf 100065759117336) (lf 8560118009301034123400)) (node (lf 63225878437907) (lf 66527500754985) (lf 138550679928886) (lf 63225878437907)))) (node (node (node (lf 1335431) (lf 4094107701) (lf 15906726091) (lf 15704342614)) (node (lf 10403111059) (lf 4094124085) (lf 139104933028053) (lf 10403111059)) (node (lf 417827) (lf 7315628109) (lf 3293509) (lf 417827)) (node (lf 4094009387) (lf 14832803997) (lf 131951865233436) (lf 4094009387))) (node (node (lf 13355901063) (lf 30790016974870) (lf 139104127639757) (lf 16913309820)) (node (lf 5838659603) (lf 139100906021037) (lf 136905573990584) (lf 5838659603)) (node (lf 56628003282983) (lf 12470512450370236071954) (lf 3244397) (lf 56628003282983)) (node (lf 26391433527334) (lf 106993846205060452603936802) (lf 16241279011) (lf 26391433527334))) (node (node (lf 13624500363) (lf 66524279136297) (lf 7584194609) (lf 13624500363)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 3187075) (lf 7969822190145161576584)) (node (lf 1384489) (lf 16443482325) (lf 9664380944) (lf 1384489)) (node (lf 7583703057) (lf 57731273482279) (lf 136351119769646) (lf 7583703057))) (node (node (lf 385039) (lf 33539064487963) (lf 134156727894194) (lf 385039)) (node (lf 121508719763613) (lf 729161) (lf 3326245) (lf 121508719763613)) (node (lf 58827831877675) (lf 16711884953) (lf 126454038577176) (lf 58827831877675)) (node (lf 102816619602099) (lf 108807751456828358694338600) (lf 126456320278586) (lf 102816619602099)))) (node (node (node (lf 89070240874630) (lf 12685058227) (lf 1062978719843958954) (lf 16912449622)) (node (lf 14161240211) (lf 33539064504349) (lf 9298262528114529304756) (lf 14161240211)) (node (lf 1466531) (lf 15906480269) (lf 3277139) (lf 1466531)) (node (lf 12684992683) (lf 16980353237) (lf 11677319203) (lf 12684992683))) (node (node (lf 92919001391241) (lf 100617327796375) (lf 139104127393965) (lf 136354877866086)) (node (lf 5838921751) (lf 1135011022429913260) (lf 68727262249052) (lf 5838921751)) (node (lf 56628003266567) (lf 133055135768722) (lf 3277173) (lf 56628003266567)) (node (lf 11879702699) (lf 1053968771944571042) (lf 16912449571) (lf 11879702699))) (node (node (lf 1171471) (lf 8120639529) (lf 1990771) (lf 1171471)) (node (lf 3959660571) (lf 1745101) (lf 3285391) (lf 3959660571)) (node (lf 3825606697) (lf 48384350666774) (lf 128652524994576) (lf 3825606697)) (node (lf 1466419) (lf 56631426072614) (lf 12214517814) (lf 1466419))) (node (node (lf 792713258540826760) (lf 32989308665898) (lf 68727597867123) (lf 792713258540826760)) (node (lf 1812127759) (lf 14564270217) (lf 3162411) (lf 1812127759)) (node (lf 58827831861259) (lf 14832787611) (lf 136349643374616) (lf 58827831861259)) (node (lf 102816619585683) (lf 136904835915945) (lf 136351925076026) (lf 102816619585683)))) (node (node (node (lf 4764852231) (lf 12685058197) (lf 62129722712109) (lf 15705350250)) (node (lf 954862087519248530) (lf 8389107765) (lf 66527500640313) (lf 954862087519248530)) (node (lf 1482921) (lf 925773) (lf 3318163) (lf 1482921)) (node (lf 12684992653) (lf 16980353181) (lf 704547) (lf 12684992653))) (node (node (lf 1812062219) (lf 101167352037526) (lf 1974503) (lf 136355146301546)) (node (lf 100615582834823) (lf 491576) (lf 139104664527037) (lf 100615582834823)) (node (lf 88859811120682653817520134) (lf 6241853525) (lf 3187075) (lf 88859811120682653817520134)) (node (lf 3288719405) (lf 860261) (lf 11677491246) (lf 3288719405))) (node (node (lf 139279) (lf 136901614297269) (lf 63228563054643) (lf 139279)) (node (lf 10537361555) (lf 1630279) (lf 3211543) (lf 10537361555)) (node (lf 12416524455) (lf 66526426882121) (lf 138548129792016) (lf 12416524455)) (node (lf 63225475784723) (lf 66528037642343) (lf 128655075131446) (lf 63225475784723))) (node (node (lf 3422740499) (lf 103916399648939) (lf 68727329415221) (lf 3422740499)) (node (lf 1745010702) (lf 13758980235) (lf 3162419) (lf 1745010702)) (node (lf 102816082665643) (lf 120960373571738) (lf 100066027552796) (lf 102816082665643)) (node (lf 6863008549520194945170) (lf 8855486620552901755048) (lf 15704342595) (lf 6863008549520194945170))))) (node (node (node (node (lf 9518817198302440800262) (lf 1482805) (lf 59380809351210) (lf 827478)) (node (lf 10134659219) (lf 103366643761306) (lf 136905641320661) (lf 10134659219)) (node (lf 88521156264080) (lf 7315497035) (lf 3350935) (lf 88521156264080)) (node (lf 8633859947400709554314) (lf 1810637) (lf 15369207836) (lf 8633859947400709554314))) (node (node (lf 10134610055) (lf 31339772698647) (lf 110016382146554406048989228) (lf 16643981413)) (node (lf 5838675991) (lf 103916399665309) (lf 136905641238745) (lf 5838675991)) (node (lf 1026919682631073954) (lf 63227623530515) (lf 3309929) (lf 1026919682631073954)) (node (lf 26941189349391) (lf 14765719712) (lf 15704342563) (lf 26941189349391))) (node (node (lf 5033517067) (lf 3825655849) (lf 131957100691630) (lf 136355683172466)) (node (lf 6789122479188201341064) (lf 680003) (lf 139104060407996) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 16443416787) (lf 95667175669776) (lf 127005875364007)) (node (lf 7583703085) (lf 1941733) (lf 128654538260526) (lf 7583703085))) (node (node (lf 3154239495) (lf 136901614182553) (lf 134706483716275) (lf 3154239495)) (node (lf 1286173) (lf 6912794631) (lf 3227941) (lf 1286173)) (node (lf 1400875) (lf 136903762026649) (lf 102264782405656) (lf 1400875)) (node (lf 92484965266054652776169490) (lf 66528037642313) (lf 12482953274) (lf 92484965266054652776169490)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 15906726059) (lf 16107044950)) (node (lf 12013723795) (lf 4094124077) (lf 139104933028021) (lf 12013723795)) (node (lf 811043) (lf 14832738507) (lf 3342661) (lf 811043)) (node (lf 4094042157) (lf 16980353229) (lf 133051376877596) (lf 4094042157))) (node (node (lf 92918464454791) (lf 30790016876566) (lf 139104127639725) (lf 128658296356966)) (node (lf 47832446984211) (lf 139100905971869) (lf 136904768684216) (lf 47832446984211)) (node (lf 56628540153895) (lf 16309199059) (lf 3342701) (lf 56628540153895)) (node (lf 26391433527310) (lf 106994141352965631956762658) (lf 16241680498) (lf 26391433527310))) (node (node (lf 112710479126669) (lf 3825639449) (lf 62129655578672) (lf 112710479126669)) (node (lf 7969822190145161560200) (lf 1679561) (lf 3195139) (lf 7969822190145161560200)) (node (lf 3288670247) (lf 48934106587159) (lf 9664503824) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 57181517660230) (lf 138550143057966) (lf 91882494582086001678942224))) (node (node (lf 96216999387275) (lf 33539064422427) (lf 134156727763122) (lf 96216999387275)) (node (lf 8117288054694580748428) (lf 860233) (lf 3162407) (lf 8117288054694580748428)) (node (lf 32438747488267) (lf 136903761928345) (lf 128653061865496) (lf 32438747488267)) (node (lf 100617462112403) (lf 108807751488355205353373736) (lf 128655343566906) (lf 100617462112403)))) (node (node (node (lf 1006706695) (lf 16443154611) (lf 1941613) (lf 15435874405)) (node (lf 14161436819) (lf 68723570860085) (lf 9298276040562678857908) (lf 14161436819)) (node (lf 1859747) (lf 614471) (lf 3293523) (lf 1859747)) (node (lf 15906218155) (lf 14832803997) (lf 12214255651) (lf 15906218155))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 8855504637150434525356) (lf 138553901154406)) (node (lf 47832446984199) (lf 1135011022027194524) (lf 68727262249020) (lf 47832446984199)) (node (lf 56628540137479) (lf 5973385299) (lf 3309941) (lf 56628540137479)) (node (lf 11745452175) (lf 1089999767986790562) (lf 16912769148) (lf 11745452175))) (node (node (lf 1140973579) (lf 8120639513) (lf 64329148555347) (lf 1140973579)) (node (lf 3959644179) (lf 1876173) (lf 3293443) (lf 3959644179)) (node (lf 3288670217) (lf 47834259308566) (lf 131951059927056) (lf 3288670217)) (node (lf 32439284441139) (lf 15638257831) (lf 12214640694) (lf 32439284441139))) (node (node (lf 1204243) (lf 32989308665882) (lf 66528306159701) (lf 1204243)) (node (lf 213014) (lf 1663051) (lf 3244331) (lf 213014)) (node (lf 90067113590792198824411146) (lf 14765670602) (lf 138548666662936) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 136905372803273) (lf 138550948364346) (lf 133603213631667)))) (node (node (node (lf 2617434119) (lf 16443220149) (lf 68726792478797) (lf 16107044965)) (node (lf 1237015) (lf 4094009373) (lf 66528238960728) (lf 1237015)) (node (lf 1876137) (lf 925769) (lf 3162467) (lf 1876137)) (node (lf 15906349229) (lf 1802456) (lf 1335382) (lf 15906349229))) (node (node (lf 2885804043) (lf 100617260679318) (lf 1974447) (lf 138554169589866)) (node (lf 83573018345606) (lf 491568) (lf 139104127525053) (lf 83573018345606)) (node (lf 100617059377319) (lf 7852466261) (lf 3219847) (lf 100617059377319)) (node (lf 3288719401) (lf 893029) (lf 11677646894) (lf 3288719401))) (node (node (lf 3154255887) (lf 101717107875993) (lf 63779392733266) (lf 3154255887)) (node (lf 12550643867) (lf 5839069255) (lf 3244315) (lf 12550643867)) (node (lf 15637749927) (lf 48934106505241) (lf 85772107743256) (lf 15637749927)) (node (lf 32439284424723) (lf 62129454243913) (lf 131953610063926) (lf 32439284424723))) (node (node (lf 5570224147) (lf 103916399648923) (lf 68727597867093) (lf 5570224147)) (node (lf 88521223381137) (lf 128656552321162) (lf 3277107) (lf 88521223381137)) (node (lf 102815948431499) (lf 14094516378) (lf 102265050841116) (lf 102815948431499)) (node (lf 8929061901273753084066) (lf 1925227) (lf 16107044931) (lf 8929061901273753084066))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 59380809154602) (lf 1876054)) (node (lf 12013707411) (lf 102816283967642) (lf 136905641320629) (lf 12013707411)) (node (lf 319523) (lf 761933) (lf 3178821) (lf 319523)) (node (lf 1417261) (lf 2072797) (lf 126454307012636) (lf 1417261))) (node (node (lf 11208351879) (lf 30239992635415) (lf 110016824868412175078228012) (lf 16644874360)) (node (lf 47832447000599) (lf 139100906021045) (lf 136905574121688) (lf 47832447000599)) (node (lf 1368103) (lf 63227757748243) (lf 3342697) (lf 1368103)) (node (lf 26941189316623) (lf 1859683) (lf 16107044899) (lf 26941189316623))) (node (node (lf 11476885643) (lf 3825655833) (lf 1974385) (lf 138554706460786)) (node (lf 7969714099905612644488) (lf 811075) (lf 1139544861982818492) (lf 7969714099905612644488)) (node (lf 8486285992611741450374) (lf 14832836821) (lf 100065222246416) (lf 8486285992611741450374)) (node (lf 3288670225) (lf 2007269) (lf 131953073193006) (lf 3288670225))) (node (node (lf 122887) (lf 1531963) (lf 134706483585203) (lf 122887)) (node (lf 103914654638235) (lf 5973286983) (lf 3260709) (lf 103914654638235)) (node (lf 32438747504683) (lf 16711885001) (lf 10201251864) (lf 32438747504683)) (node (lf 92487031301390908245950482) (lf 66528037642281) (lf 12483076154) (lf 92487031301390908245950482)))) (node (node (node (lf 1335435) (lf 4094074901) (lf 130307900137643) (lf 16241279062)) (node (lf 14161207443) (lf 4094124061) (lf 9298276040563618513076) (lf 14161207443)) (node (lf 1368227) (lf 15906480331) (lf 3244363) (lf 1368227)) (node (lf 7315267629) (lf 14832738461) (lf 136349911810076) (lf 7315267629))) (node (node (lf 110510650499207) (lf 30239925518358) (lf 139104396091597) (lf 131956831289446)) (node (lf 3691175943) (lf 139100905906333) (lf 2072701) (lf 3691175943)) (node (lf 30239724199943) (lf 14295916691) (lf 3285391) (lf 30239724199943)) (node (lf 26391433494542) (lf 106994141370980030466244642) (lf 16643981347) (lf 26391433494542))) (node (node (lf 918828891648401546) (lf 8120639541) (lf 16175177905) (lf 918828891648401546)) (node (lf 1269787) (lf 1745097) (lf 3227907) (lf 1269787)) (node (lf 3825541159) (lf 48384350765126) (lf 15369109520) (lf 3825541159)) (node (lf 132503030833297) (lf 57181517660198) (lf 102266795671606) (lf 132503030833297))) (node (node (lf 96216999387271) (lf 32439015923739) (lf 133605831098546) (lf 96216999387271)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 3211559) (lf 8117414157133615939732)) (node (lf 58827831894059) (lf 1117012018828214424) (lf 131951596797976) (lf 58827831894059)) (node (lf 133602945179827) (lf 136905372803303) (lf 131953878499386) (lf 133602945179827)))) (node (node (node (lf 1543626759) (lf 12685090997) (lf 68727060930667) (lf 15436914790)) (node (lf 7748434236364146507923) (lf 68723570860077) (lf 2039929) (lf 7748434236364146507923)) (node (lf 10773348927599370633250) (lf 614415) (lf 3342675) (lf 10773348927599370633250)) (node (lf 12685025453) (lf 16980353229) (lf 12215148598) (lf 12685025453))) (node (node (lf 900812294115631238) (lf 101167352135846) (lf 9298226494919463764140) (lf 131957099724906)) (node (lf 84023517546404981246148614) (lf 4094107697) (lf 68727262117948) (lf 84023517546404981246148614)) (node (lf 88858040197222780681601030) (lf 6241820755) (lf 3342709) (lf 88858040197222780681601030)) (node (lf 792729753094504590) (lf 1876069) (lf 100067235512366) (lf 792729753094504590))) (node (node (lf 1140973575) (lf 94300641405253634983526424) (lf 64329148555315) (lf 1140973575)) (node (lf 3959644171) (lf 1876181) (lf 3326211) (lf 3959644171)) (node (lf 7046832169) (lf 1777753) (lf 133050571571216) (lf 7046832169)) (node (lf 63225610018867) (lf 1044962122311188646) (lf 15369420854) (lf 63225610018867))) (node (node (lf 1812111379) (lf 32989308600346) (lf 66528306159669) (lf 1812111379)) (node (lf 213006) (lf 12175328511995280900106) (lf 3309867) (lf 213006)) (node (lf 90068884478223274941366282) (lf 14765670554) (lf 10469269532) (lf 90068884478223274941366282)) (node (lf 133602945163411) (lf 136905372803241) (lf 704579) (lf 133602945163411)))) (node (node (node (lf 4764917767) (lf 1499191) (lf 68726792478765) (lf 16108003440)) (node (lf 1677910035) (lf 8389107757) (lf 66528238960696) (lf 1677910035)) (node (lf 1482925) (lf 925713) (lf 3309923) (lf 1482925)) (node (lf 15906218125) (lf 14765719712) (lf 1876003) (lf 15906218125))) (node (node (lf 5033287691) (lf 1515577) (lf 1925351) (lf 133057014022256)) (node (lf 1253401) (lf 458800) (lf 139104597410012) (lf 1253401)) (node (lf 100616656707719) (lf 7852499029) (lf 83572547584016) (lf 100616656707719)) (node (lf 3288719377) (lf 958565) (lf 11677769774) (lf 3288719377))) (node (node (lf 3154239499) (lf 136901614297257) (lf 63779392733234) (lf 3154239499)) (node (lf 12550627475) (lf 6912811079) (lf 3293467) (lf 12550627475)) (node (lf 15637815465) (lf 66526426882073) (lf 10200834072) (lf 15637815465)) (node (lf 63225878470707) (lf 62129454243881) (lf 133053121708086) (lf 63225878470707))) (node (node (lf 3422773267) (lf 102816351084699) (lf 112434528969722038816768052) (lf 3422773267)) (node (lf 10805813401) (lf 1679437) (lf 3309875) (lf 10805813401)) (node (lf 129205167038635) (lf 1810525) (lf 10469531676) (lf 129205167038635)) (node (lf 8929043885775664726162) (lf 59930565173291) (lf 16241279043) (lf 8929043885775664726162))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 58830449360938) (lf 15435874390)) (node (lf 14161191059) (lf 1548349) (lf 139104664576181) (lf 14161191059)) (node (lf 352291) (lf 893005) (lf 3227973) (lf 352291)) (node (lf 3288703019) (lf 1810589) (lf 128653330300956) (lf 3288703019))) (node (node (lf 11208417415) (lf 30790016974886) (lf 110016824881924623227781164) (lf 16912449637)) (node (lf 3691175955) (lf 103916399599773) (lf 136905574121656) (lf 3691175955)) (node (lf 30239724216359) (lf 12470386349580669698066) (lf 3178861) (lf 30239724216359)) (node (lf 25841409253391) (lf 63229100089443) (lf 16107462768) (lf 25841409253391))) (node (node (lf 13624369291) (lf 8120639543) (lf 62129722695729) (lf 138555109113976)) (node (lf 7969822190145161576596) (lf 696397) (lf 3162371) (lf 7969822190145161576596)) (node (lf 8486322021408760414342) (lf 16443449557) (lf 102264245534736) (lf 8486322021408760414342)) (node (lf 7583703081) (lf 1892455) (lf 133052584837166) (lf 7583703081))) (node (node (lf 3154239495) (lf 33539064487979) (lf 134156727894226) (lf 3154239495)) (node (lf 121506840682651) (lf 7047028807) (lf 3309861) (lf 121506840682651)) (node (lf 58827026571307) (lf 14564270233) (lf 10201374744) (lf 58827026571307)) (node (lf 92487031319405306755432466) (lf 108807456308923179341512744) (lf 15369453626) (lf 92487031319405306755432466)))) (node (node (node (lf 1335443) (lf 12416622771) (lf 129207851638955) (lf 16643981398)) (node (lf 12013756563) (lf 8389107771) (lf 9150688575524852891828) (lf 12013756563)) (node (lf 1400995) (lf 15906611405) (lf 3162451) (lf 1400995)) (node (lf 7315365933) (lf 16980353181) (lf 138548935098396) (lf 7315365933))) (node (node (lf 110512261111943) (lf 101717107957911) (lf 139104396091565) (lf 133056342933606)) (node (lf 5838659591) (lf 851282596235411612) (lf 68727329366077) (lf 5838659591)) (node (lf 56628540203047) (lf 16309182611) (lf 3178869) (lf 56628540203047)) (node (lf 25841342136334) (lf 133606435250403) (lf 16644333688) (lf 25841342136334))) (node (node (lf 918828892453707914) (lf 3825541145) (lf 132506990739632) (lf 918828892453707914)) (node (lf 1946378259) (lf 1876169) (lf 3260675) (lf 1946378259)) (node (lf 7046766631) (lf 48384350765078) (lf 126453501706256) (lf 7046766631)) (node (lf 132503030800529) (lf 57181517430822) (lf 12214362166) (lf 132503030800529))) (node (node (lf 3288473615) (lf 270248416591036442) (lf 2007157) (lf 3288473615)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 3309863) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 14832787659) (lf 133051108442136) (lf 58827026554891)) (node (lf 133603213615283) (lf 136904835915977) (lf 133053390143546) (lf 133603213615283)))) (node (node (node (lf 2617368583) (lf 16443187381) (lf 62129722712141) (lf 15704342629)) (node (lf 86321931657363) (lf 4094074909) (lf 66528305946681) (lf 86321931657363)) (node (lf 1417385) (lf 4966629390) (lf 3342685) (lf 1417385)) (node (lf 15906250925) (lf 14832738461) (lf 12482723875) (lf 15906250925))) (node (node (lf 1138699) (lf 101167352135830) (lf 1974507) (lf 133056611369066)) (node (lf 100615582834835) (lf 4026990640) (lf 68726725247036) (lf 100615582834835)) (node (lf 88859811084653856798556166) (lf 7852433491) (lf 3252619) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 827491) (lf 102266258800686) (lf 1450033))) (node (node (lf 3154255887) (lf 101717107974297) (lf 64329148424243) (lf 3154255887)) (node (lf 10404224881745549475850) (lf 125358554317000) (lf 3350935) (lf 10404224881745549475850)) (node (lf 7046897705) (lf 66526426882133) (lf 136349106503696) (lf 7046897705)) (node (lf 63225878454323) (lf 1908841) (lf 126456051843126) (lf 63225878454323))) (node (node (lf 1812127763) (lf 32438948806682) (lf 68727329415253) (lf 1812127763)) (node (lf 180238) (lf 15772262603) (lf 3211569) (lf 180238)) (node (lf 90068884532266470469812234) (lf 14765605018) (lf 95667980976156) (lf 90068884532266470469812234)) (node (lf 133603213598867) (lf 136904835670185) (lf 15435874371) (lf 133603213598867)))) (node (node (node (lf 4765048839) (lf 31339772796967) (lf 68727060930637) (lf 16241279077)) (node (lf 1677910023) (lf 8389107741) (lf 66528238829624) (lf 1677910023)) (node (lf 1876141) (lf 1728595) (lf 3342691) (lf 1876141)) (node (lf 1433647) (lf 1802400) (lf 15435874339) (lf 1433647))) (node (node (lf 2885902347) (lf 3825655861) (lf 1925295) (lf 136355548954736)) (node (lf 396347555212083220) (lf 581699) (lf 139104597409980) (lf 396347555212083220)) (node (lf 127005875314855) (lf 14564368595) (lf 85771570872336) (lf 127005875314855)) (node (lf 7583703087) (lf 1876195) (lf 15369355310) (lf 7583703087))) (node (node (lf 122891) (lf 136901614297241) (lf 63779392602162) (lf 122891)) (node (lf 12550627467) (lf 6912925767) (lf 3178789) (lf 12550627467)) (node (lf 15637881001) (lf 16711885013) (lf 95667712540696) (lf 15637881001)) (node (lf 63225610002451) (lf 66527500755017) (lf 136351656640566) (lf 63225610002451))) (node (node (lf 5570256915) (lf 103366643826858) (lf 112434676557187076642734132) (lf 5570256915)) (node (lf 10805813393) (lf 630859) (lf 3211577) (lf 10805813393)) (node (lf 102816082649227) (lf 1567303803253391388) (lf 10469687324) (lf 102816082649227)) (node (lf 8929061900174174208146) (lf 58830516477995) (lf 16643981379) (lf 8929061900174174208146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19260e481bf0a85 0x192e082810b0799 0x139a326c3d90935 0xb2408a85090a32) (w 0x138c29b85288c9f 0x4bc0d44425884a 0x194e06682828ca3 0xaf232ac1f304fd)) (q (w 0xa342c44657837e 0x196e04d82368cb3 0x4232ec16d0355 0x13e232fc11103ee) (w 0x79426f84f98a72 0x91c11341e5822a 0x198e14782b68cc3 0x7e2332c2170925))) (q (q (w 0x64c25f4667841e 0x120423546698322 0x19b61b383a08cd7 0xe461ca839105ad) (w 0x12f2337c385073d 0x42338c3c3078a 0x91c30745958b2a 0x14ec27046738ba2)) (q (w 0x13ea27fc11509fe 0x134627281e709a2 0x166e302859b0245 0x16ce31485b30245) (w 0x135e08a84d709d1 0x11a2274c4810951 0x19de1df8675878a 0x45233cc04504fd)))) (q (q (q (w 0x12042344425884a 0xfcc1c8839a8cf7 0x1204252467d8956 0x182c1f686068cff) (w 0xa3c146858e8d03 0x1a1614f82ba8d07 0x1a1e2f4828d0b09 0x1a262c5828d0bdd)) (q (w 0x1a2e2bb829f0b95 0x952346c3d9079d 0x51212ac62309fe 0x3442c24145821a) (w 0xf1425344ff8bd2 0x5b413a468f8782 0x1a4e0de82bc8d23 0xa0234ac3c30869))) (q (q (w 0x131a34bc20f042a 0xc26f86998a72 0x59c0b7869b822a 0x1a7e0b681ae8d3b) (w 0x18e201ac2f10069 0x131c00146a1848e 0x11bc25944c78992 0x1a8e238845e8993)) (q (w 0x15c2352c2870571 0x1722353c245048e 0x6ba354c5f102da 0x11c425a46ab825e) (w 0x1abe12382bc8d5b 0x1302358c3d90941 0x123a359c46f050e 0xdc414146b5868e))))) (q (q (q (q (w 0x1ae606e83748d6f 0xcc235dc1dd04e5 0x104c26146bd8686 0x1b061a484c28d7f) (w 0xf2a287c5390a1d 0xe141cd46c387ae 0x17140de85528d8b 0x1b260cf81bf0d8f)) (q (w 0x12da363c6490d8d 0xcfc1cd46cb882a 0xcfc1a0839a8d9b 0x1b461c1839a8d9f) (w 0xdca369c38305ad 0xd1416b46d58706 0x1b661b282d68daf 0x129425582170921))) (q (q (w 0x1b4e1c086d28db7 0xfe236ec35d093d 0x1b7e25284a902be 0xb2400186990a09) (w 0x110421f83b08a0b 0x74c0ed869a8d33 0x12941e286da8dc3 0x1b960f9823a8dc7)) (q (w 0x113a373c1f30509 0xd1c25e46e9836e 0xec61df83b08dd7 0x12a2376c3850981) (w 0x4520afc4a502be 0xc2c1ba44d189a2 0x28c07946ef86f6 0x1bce238849e8de3)))) (q (q (q (w 0xdd41b9804705f5 0x1bde14f82b88deb 0x1be61098465091d 0x118221ac30f0869) (w 0xa12136c40704da 0x1054200440f881e 0xd9c1b082d68df7 0x1b661af86d88dfb)) (q (w 0x1bfe109821b04fd 0x3d2380c0d101e5 0x7cc234470380d2 0x1c1e02c80f68e0b) (w 0xd42384c3550745 0x142c164470b85be 0x1c361ec83ca8a17 0xd241cd470f8b8a))) (q (q (w 0x4041d04711868e 0xae01580708e27 0x51238ac3550735 0x51611a8237004e) (w 0x1c5e187830d06e5 0xe6a38cc0b101e5 0xd541a6471b861e 0x1c7e18e85428e3b)) (q (w 0xd32390c1010abd 0x23411b472385be 0x141e28382c88e4b 0x12f2393c0b10451) (w 0x1a2c25a47298902 0x1b5617b86d48e57 0xb5a0adc15b07f1 0xb22396c5bf0daa)))))) (q (q (q (q (q (w 0x84c24942c98a12 0xf2a284c46708da 0x94c15c472f85be 0x1cce1aa849a8e63) (w 0xf2c1e8814f07d5 0x12941eb872e829f 0xe9416885bf0db2 0x16ec396848308ce)) (q (w 0x1c4439644838b82 0x16ec16f870e8e5b 0x119c1d285c90b82 0x10f43968483086e) (w 0x1c3e11b85b48907 0x3d2396c7150941 0x91415e472f80b2 0xb7c38e86d08e6b))) (q (q (w 0xcac2dd82d70da3 0x1704241831f0b7e 0xec608983b08907 0x123a0ffc11103fd) (w 0xf14248448f878a 0xece08983b28923 0x60a0fec11103f9 0x4340a34183821e)) (q (w 0x8060888200828f 0x7ea246c3c50919 0x4440fc41fb8222 0x19961e2866483f3) (w 0x10ca249c3c50925 0xf041fc44338786 0x199e088866687f3 0x1a6235ac3c50d69)))) (q (q (q (w 0xf1437c46998226 0x5d608381748df3 0xbd21f3c3b907cd 0x41c0bb42f58582) (w 0xfa61dc83e882ef 0x11fa1f5c3b907d5 0xef423e447f877a 0x79e08481e688fb)) (q (w 0x4d20f1c10903c5 0xeec2134135820a 0x108e1dd8422884f 0xc9a194c2c30651) (w 0x41c0b943278586 0x4e6082813882e7 0xeaa09bc105026d 0x42c1d443ab8216))) (q (q (w 0xeb608583ac8753 0x9520f2c10903c9 0xe4c1cd42558b5a 0x1a76083869c8727) (w 0xa33ec68f0cf9 0x135400144d389a6 0x132e265800289ab 0xa266c4cd0005)) (q (w 0x137c08a4003899e 0x137e2708114899f 0x452270c4e30229 0x139c08a44e389ca) (w 0x139629c851a822b 0x13c2273c53909d5 0x14ec26544eb8a72 0x137e29d84de8997))))) (q (q (q (q (w 0x1382266c5370999 0x14dc28344e18a6e 0xe296800289e3 0x1372271c52d09c5) (w 0x146428944dd8a32 0x134e28c84d28a0f 0x1352164c5190591 0x43400844d58a06)) (q (w 0x44e0898010821b 0x42087c10f0021 0x168400841118222 0x144e2d580108a07) (w 0x4228cc5a70021 0x2409140118b5e 0x3600681228013 0xeaa007c00f0245))) (q (q (w 0xb141d44123858a 0xeae16283ac8753 0xea2091c3b70245 0xedc1d543a9876e) (w 0xeb61df83b28757 0x1be21d9c3bf0d31 0xd5c164451b8686 0x10f4241452d86b2)) (q (w 0x120c1d884668907 0x14de2df82d70e22 0x112c25982b50939 0xb5c36785368a73) (w 0x2408845378b7e 0xdf41cf453b801a 0x169e05082288b43 0x193a2d5c28d0571)))) (q (q (q (w 0x6dc15d45af85d2 0xf7c1f0864e8d33 0x11602281828d9f 0xa1414081910305) (w 0x1c4600580910df3 0x38238ec4d309f9 0x1424261827b01ca 0x396236808f0b7e)) (q (w 0xda42dd86f10abd 0xc341cf839b01ca 0x1bbc1b980cd05f2 0x3961c182d10762) (w 0xa3439bc0d104e5 0xe6c1aa87228e73 0x16ec18f86d08e77 0x120c29b80e50b82))) (q (q (w 0x14de051834e81cb 0x1b46234834308d9 0x16fc16b83810de9 0x66c21944838906) (w 0x1b34241473d8982 0x120e2df82d70702 0xaea39fc29d09ad 0x1c7a324c6490d16)) (q (w 0x3fc1cf471f81fe 0xaf23a1c3970e83 0x135428a4745836e 0xa6c128869a8a2b) (w 0x5402980a9052e 0x3d407982bb057a 0x14407a47478d8e 0x1d2e0b4864e8e93))))))) (q (q (q (q (q (q (w 0xaea3a6c23d0d49 0x1a2c21c86c78d8e 0xddc18684c28e9f 0x1d1c36380cd050e) (w 0x150c3a784390706 0xdb407e81010aee 0x16442dc85bd0b76 0xe7c2e482d101ca)) (q (w 0x39624183830736 0xdd2189c3130801 0xd3c06685b9863e 0xe6c1aa80a30de2) (w 0x1b1e1b4855f0706 0x3942dd83830736 0xe0416b40e58906 0x1d1e1cd84838b7e))) (q (q (w 0x130232dc1d10cb5 0xd7429b474f8d4a 0x1d3e3a785ca8a6f 0x1d3c3a8c2530de5) (w 0x1054259474f84a6 0xdd406686f08ea7 0xd842dd855f0eab 0x16fc16b8747067e)) (q (w 0x107c32744838906 0x8f437b47478842 0x1d6606680f28eaf 0x122439ec73d0979) (w 0x1d7624484bc8eb7 0xa023afc21b091d 0x1d8e066876183a2 0x130a3a8c7510abd)))) (q (q (q (w 0x14aa3afc4bd0ebe 0xd14375476589ae 0x105425843458ebe 0x108e29484228dd7) (w 0xbea243c48708d1 0x8840f14767861a 0x744110870e8ed3 0x1c3e11e809b08be)) (q (w 0xc0618483010801 0x1492387c70f069d 0x86c249476b89ae 0xa0c10881fc8edb) (w 0x244198476f850a 0xbdc36a877186ee 0x1d4236ac2d10706 0x17241cd835506ce))) (q (q (w 0x1dce14782ba8ea3 0x6dc2598413089d 0xf5c2bb8685056a 0xdb424d849f01fa) (w 0x11c41cf839b06aa 0xe0c24182d10b92 0x171a3bac5c70906 0xe1c39547518ea2)) (q (w 0x1d443bbc37d0e57 0x1dd42e485c708e2 0x1c8c2e047518b96 0x10dc37a8439063e) (w 0x394165839b06aa 0x1bdc24b84b48eeb 0x142418f834d0d16 0x10e42e083b105be))))) (q (q (q (q (w 0xdf41c38577086e 0x172c2e485bf0eea 0x1d4407282cd0b76 0xdb407e868a892f) (w 0x1054259839f0736 0x11c41c186d50b86 0xb442e485cb0b8e 0x142624b85c50906)) (q (w 0x157c387831f0ea9 0xe6c1aa83670de6 0x172c238877708e2 0xcc404987108b87) (w 0x171c2e185ba8dab 0x15da284c5c90a12 0x172412986f70e3e 0xe7c1cd83670abe))) (q (q (w 0x39424b85c50b96 0x1a2c39845c38a12 0xe841b3855f0d17 0xe1c28480e50b92) (w 0x1a2c39045098b86 0x17241c385090c92 0x125e2e184970b8a 0xdca284c2f306ed)) (q (w 0x192618685c38ee2 0x1a2e16884970ebe 0x120a387c42d0ebd 0xbec1bb468b8d16) (w 0xcc400580910e23 0xa1c37640918dea 0x11bc24f471f88de 0xd9c2af874f04a6)))) (q (q (q (w 0x171c2e4839b06aa 0x1a2e24b83850d16 0x262390c1f30469 0x20e06480cb0106) (w 0x26624f86b30571 0xd5424b85c904a6 0x3941cd83670abe 0x32624b83850d16)) (q (w 0xb5a065c23d0571 0x5d21c4c38d0712 0x7fa24bc4e109e6 0x13ce11d8239041e) (w 0x172619280a906a5 0xd8e1b5836305ad 0xdae16683f30db5 0x53a345c28f0571))) (q (q (w 0x23c0fe414f8a46 0x12da291c27f0506 0x171414f86850892 0x15dc1be85cb06d6) (w 0xe6c1c18483070e 0x5ca1b5c5bf0192 0xdaa0b9c4cf09d6 0x1b1c36c436b8d8a)) (q (w 0x3241b585bb0b7e 0x11261be839a86d7 0x11b2065c0cb046d 0x66c2604483865e) (w 0x1ace05080f28b7f 0xae2363c1f30501 0x10bc25f46db8532 0x1d3e37b85768e63)))))) (q (q (q (q (q (w 0xc742a183a101fe 0x172c1b284a9047a 0x150e064836b01ca 0x150c237872b0735) (w 0xdac07285cb06ca 0x169c2da45438192 0x16dc14081d103e6 0x3a42af84b5051e)) (q (w 0x1d3c1b580fd01ce 0x11bc11e839b0742 0x17141f984a50956 0xdac07283650a86) (w 0xd9422485cb0192 0x39e064836b01ca 0x52c1d584e5099d 0xf3c1e5829b052e))) (q (q (w 0x16ec16f82b9057a 0xf5c22885910b7a 0xfbc2e084a9047a 0x12941cd83990aee) (w 0xdac07283650902 0x110c1fd80e70192 0x120425283ef07e6 0xdac072836501ce)) (q (w 0x137c27b40c98192 0x122436f40e58396 0x1d6c16b40e7859a 0xe443ae82d681d3) (w 0xb5c214875e8397 0x70c0e384d68537 0xf8409583cc86d7 0xeae05880f68257)))) (q (q (q (w 0x11f21e7c20503c9 0xa12224c2c90a66 0x13ec0f144f783ee 0x150e04d80f28a67) (w 0x10ca2afc2d10e1d 0xe4414d457785a2 0x164624584a88537 0x4322d3c3470921)) (q (w 0x5da2dac027011a 0xa0a2dbc4cf09d6 0xc742ed45bd82fe 0x171618e85448b83) (w 0xa122e5c2530bbd 0xf943a346df8302 0x35426a43e387c6 0x93436d470f81a6))) (q (q (w 0xae410584b48e57 0x6ec267474f8532 0xe241cd47518372 0x1d6e18384268eab) (w 0x1d76144824b0571 0x1dc60dc81bb0229 0x1dd614182110509 0x1754007800d0b29)) (q (w 0xcfc23345958012 0x8442604777868e 0x16562ea85948ef3 0x11a20fbc1f70501) (w 0x9fa242c1ef090a 0x176a3bdc283011e 0xe441ba45c58b8a 0x1dfe10981fc8efb))))) (q (q (q (q (w 0xaca3c0c2450571 0x1e160ca87838422 0x4423c3c2310509 0x84c0fc47898116) (w 0x1a6a3c5c46d08ce 0x5fc3b7478d8312 0x4c4094869a8f1f 0x12ac1eb844a8253)) (q (w 0x1e4e34786248f23 0x1a6a3cac1dd044d 0x9c23cbc2c5076e 0x130a149c1d30526) (w 0xe9c22e47998862 0x1e7624087048f37 0x844208827903f1 0x10a425e84bf0616))) (q (q (w 0xdbc13c84108617 0x1ada1b7c4bd097e 0x9ec1bb44118976 0x102420584110982) (w 0xbbc253866706de 0x119c049830b05ae 0xb5e3bb848108d2 0x4841e1836f03f1)) (q (w 0x11a4233809305ae 0xaa425f42d78902 0x83c1e0853b0856 0x12a40af84a50cce) (w 0x11a4233809305ae 0xc742a342d78902 0xdbe03480f68617 0x1622205c12f0359)))) (q (q (q (w 0xc5a208c5ed01a2 0xa3c138442b85be 0x3400485128977 0x11040a346678c42) (w 0xd242474147836a 0x8ea1a4c4c3097e 0x199235bc1410172 0x148a332c4690da2)) (q (w 0x1b0424747778552 0xc3c21d84328d83 0x19a426084bf0306 0x16fe2df84bc8307) (w 0x11a2246c6c10919 0x1bbc17d46698766 0x10e41d846c186f6 0x120425f479f886e))) (q (q (w 0x1e8e1d385d68f43 0x12fc260830f0865 0x56a3d2c2170867 0x1e9e25384a905de) (w 0xd1c166815b0955 0x16ba0adc7a70922 0x62c0a88209060a 0xd1e22584b30962)) (q (w 0x1da22d7c3d90895 0x113a3b4c20500f2 0x11c07047a987e6 0x3860b68402808f) (w 0xf423d5c0db06e9 0x24c0ff47ad874e 0x7fa232c21308ca 0x22e11c82350116)))))))) (q (q (q (q (q (q (q (w 0xe82026c3110099 0xe1c1cf41ff8dfa 0x1ebe1cb81fe8623 0x14ea21ac3c30869) (w 0x42c3cb453b801e 0x39e16a80e68f2f 0x1e9a224c3bd0891 0xeec3a347a78d1e)) (q (w 0xf8e1dc83e28e8f 0x1b3a094c1050251 0x2c3c746cf8772 0x1b4424984688f1f) (w 0x1b461d383cc8927 0x18ca3d8c211046d 0x8c11c47b385be 0x8e40a187a68047))) (q (q (w 0x1ede18e854e8f6b 0x191a3dcc31d0aad 0x4d23ddc63307b2 0x1dac1f447bd89da) (w 0x1dae1cc84c087d3 0x1efe2538213046d 0x1f0631783d90c85 0x1f0e31583d90c71)) (q (w 0x24006800f0021 0x11c430840118c4a 0x11414046258c1a 0x19960f98664808b) (w 0x1cc23e2c42f0985 0x130a246c42f091a 0xc742aa4731870a 0x44a3e4c63d0f8f)))) (q (q (q (w 0xefc004800d001e 0x1f2e0f4853a8227 0x18f21a1c3430921 0x5ca3e6c64108e2) (w 0x138c28047cf8312 0x1f4636c839a8a03 0x12723e9c4710bbd 0xa9c3e547d587b2)) (q (w 0x8da3ebc2850506 0x1f660f98721004e 0x9c09e87cb046d 0x1e9608e87a4804f) (w 0x123a3edc3190a15 0x123e21983490aee 0x1242011c0250045 0xd22012c1f303d2))) (q (q (w 0x1ef20cbc48f032e 0x4fc3e5449189be 0x12d22bbc2370472 0x169c25547dd88de) (w 0xd6424d45a7894e 0x8a21acc74707c6 0xa9414047df83ba 0x1f8e09d82388fc3)) (q (w 0x1f960078009021d 0x15923f3c481094d 0x178a3f4c0b10142 0x17423f5c5630146) (w 0x1fb63f485610146 0x3400780090a05 0x3c33345038c2a 0x177c09786308ccf))))) (q (q (q (q (w 0x1fc603483168fdf 0x2c411547f385be 0x6a401d878c8feb 0x7bc24347f7835a) (w 0x1fee0df82ba8ff3 0x4523fec1db0459 0x1ffe1de814d0416 0x134a400c09b06dd)) (q (w 0x1dac2bf480380ba 0xf04252476b8c22 0xa6439f4805878a 0x11f41b585348e7f) (w 0x114404548078416 0x202e33982b89013 0x166a406c01b026d 0x354263480f8276))) (q (q (w 0x204e1b484a89023 0x3da211c4e10845 0x10fc30444e18136 0x205e147880a902b) (w 0xe7a40cc4150805 0x1d4c305481b81fa 0xda41d1481d8876 0x7fe3a181fe903f)) (q (w 0x2072410c43b0c15 0xa3c1d8846908de 0x1d4c340481d87f6 0xda425484ab08de) (w 0x8f433982450aca 0x174440e83c70d16 0xc9a40ec815051e 0x118427184770a22)))) (q (q (q (w 0x9cc0b480d308ba 0x3da288c28f0976 0x1e5c056822d002e 0x14440b8816901a6) (w 0x166430184bb04e6 0x90c11f81dd051e 0x205440e860d0d16 0x3ca0b8c5e30ba2)) (q (w 0x1522288c2730442 0x4940da481d863a 0x209611680511047 0x1744413c7810ac9) (w 0x20ae14782729053 0x20a2416c0ad098d 0x344415482f851e 0x20bc07e857f1057))) (q (q (w 0x20be2f1817103a2 0xc44418c7370afd 0x178c147817103a2 0xab42cd4171905e) (w 0x1ca440542ad8556 0x19a2417c1710c22 0x1844143882f0972 0x5c4308839902e2)) (q (w 0x183c384849e8973 0x1844260846f0902 0x1304240867302e2 0x12e41cc81710c22) (w 0x12e60b8861101fa 0x5c430884811015 0x19a42f1857f051a 0x72415d44b98972)))))) (q (q (q (q (q (w 0x3cc1348228905f 0x174412288291067 0x12e4414c5650fda 0xe6440d44b98bc6) (w 0x20d606683769037 0x11fa214c4290761 0x139c2674337866e 0x4cc056822c88ff)) (q (w 0x11042678607098e 0x34c06a8271030e 0xaec15c8273047e 0x7742cc86030bea) (w 0x130241bc1490c1a 0x117a41bc837055a 0x77413980cd0b72 0x20dc23785d10c1a))) (q (q (w 0x178c2e881710c22 0xe9c22086068b73 0x1304237845d102a 0xa1c2e8860d03ba) (w 0x16e42f181710c22 0x1ce42bf48378972 0x12e430681dd106e 0x10a241bc5e30ba2)) (q (w 0x1f9c1b1846707e2 0x7e4131815f0126 0x1ca426082ab055a 0x18142dc880b0902) (w 0x20c40b888370c22 0xaae2f1883703a2 0x3bc26280fb0099 0x21408e821301da)))) (q (q (q (w 0x8040fd800b011e 0x3ec0ce804c8403 0x23c04280ed01de 0x118c232878b0016) (w 0x15fc10084c10986 0x20dc1558287051a 0x1360b886110bc6 0x7440ee84b90c19)) (q (w 0x20a2077c5d10bc6 0x20c2026c5e3009a 0xe642bf419d8732 0x1340ce828d0403) (w 0x5c430885e301de 0x3be24084c0809b 0x6aa0b8c0ad01ed 0x6fc3b9419d80d2))) (q (q (w 0xda438985488557 0xd8e3b98829037a 0x205a214c4130991 0x178c2dd861106c6) (w 0xb9c1f54363809a 0x8b2231c3cd07a2 0x1e5a232c1af01e2 0x204225cc12d024e)) (q (w 0x16e626784c981a6 0x119414a812d024e 0xa5613b82710526 0x1b823c5c0a71059) (w 0x5940b5812d024e 0x20460b682708f2f 0xe0c40bc6d90741 0xe5c40b4829873e))))) (q (q (q (q (w 0x10dc3054817873e 0x2042418c1bf105b 0xb5c33d860903a2 0x6fc21c860a85af) (w 0xebc304816d0352 0x118216bc60705ae 0xea419bc45d066e 0x133c26b84e50a6a)) (q (w 0x20de1c786be875f 0x117241cc041080a 0x147408a83a908ea 0x20ee00a86e08a3b) (w 0x6a2401c0631005 0x24c0fc483d82ca 0x182441882b683f3 0x16642fa8802907f))) (q (q (w 0x5b415b87710d56 0x180c0e981db107e 0x74e09782270b32 0x20ea0edc8310351) (w 0x6bc115803d0376 0x182415bc4050352 0x99c261841303b6 0x4bc2cc86030bea)) (q (w 0x15fc1cc828b050e 0x4bc33081d3051a 0x76e21e860683a7 0x16ec307867303a6) (w 0xd8c2f185d1009a 0x180c2fa82b69077 0x48c07042b78b32 0xadc09384cf09ca)))) (q (q (q (w 0x130c209883b0c12 0x166430181dd04ce 0x16ec307867303a6 0xa2c14385d1009a) (w 0xa342bf83990512 0xade1b185e31016 0x133a0edc1db0c11 0x74c0ed44e58f16)) (q (w 0x1dc41c84d283a7 0x16642fa822904ee 0x19840968127022a 0x15fc15b81d302da) (w 0xa1c145828d0512 0x166430186731016 0x1342dd85d10bc6 0x6ba096c60f06c6))) (q (q (w 0x59427241d380d2 0x17d413b80f902d6 0x3e603485990c06 0x20d40af830d0db1) (w 0x1dac1cc82ad0e52 0x12b430280d10afe 0xf3416b41658902 0x12041b484a507ae)) (q (w 0x3ba0edc5d1104e 0x806143828d0402 0x17d40ed879704e9 0x5942e885990c06) (w 0x74433d83a50402 0x5960b2820104e6 0xe641b480fd0739 0xab63f6822883b7))))))) (q (q (q (q (q (q (w 0xae4146857f03b6 0x15fa0edc5d103ba 0x3e215bc0d11036 0xadc2e8860d03ba) (w 0x90c11f82450aca 0x178c0b2860d03b6 0xd8c02685bb0ba2 0xeb41ea404d825a)) (q (w 0x9742cd40f9887a 0x10a4227412d84b2 0x7342cd4165894e 0x1f41e741cd839e) (w 0x20620e7c27504e2 0x84c0ad41db874e 0x203c045415b8f4e 0x99c3ad84028117))) (q (q (w 0xb5e237864c856f 0x47424582110865 0xe960f6848686c7 0x15220e7c1cf0571) (w 0x1d94213405780ae 0xc0c2958426875b 0xf3e070840709ae 0x101a1eac48b0865)) (q (w 0x1a432e4429874e 0x1322272c5e3090f 0x6bc07a80f70036 0x118a32ec75100d2) (w 0x1d9626b875b8a4a 0x159216ec2dd0795 0xa34129857f1036 0x1dae41882bb057a)))) (q (q (q (w 0x19f23cbc8030ee1 0x10b421786d9025a 0x4b4045442d8c0a 0x1ad41cd408b809a) (w 0x74404d80ca825b 0xdf428440cb81e6 0x9d435680cd0852 0x5b40dd81b9039e)) (q (w 0x16ec30386090ee6 0x180c21d8439086e 0x178c147804d043a 0x4042d041cf8c1e) (w 0x18242b286cb0853 0x152415c843f04a6 0x1dcc15581c90b76 0x178c14781cf0c16))) (q (q (w 0xe720e7c6110c1e 0xaac2dd45098db2 0x1e9e04d82388d6b 0xfd40a281d104e1) (w 0x6dc15c823d02ca 0x16ec304816d033a 0x13421d8439086e 0x178c30881cf051e)) (q (w 0x59621f86b4828b 0x1ad630887730bc5 0x145c380831906fd 0x82c3da836b0136) (w 0x1b2c259833d08de 0xae411e8415051e 0xa3c02685990c06 0x18442f181650c12))))) (q (q (q (q (w 0x1ad40e781bf0b76 0x18220a2c1450c16 0x1dac307416589ca 0xa1c35f85ae839f) (w 0x110430586070576 0x16ea18cc60f0876 0x10120e7c319039e 0x73c0b24315862a)) (q (w 0xe142f183190b76 0x4041cf4165828a 0xae438f849c839f 0x15240e7856504a6) (w 0x182c30381c907b2 0x183c1c2843b0882 0x15943ae865c8633 0x18242a4816d039e))) (q (q (w 0xc642dd8831037a 0x166430185f502ca 0x5960a283850bc6 0x122c04884310115) (w 0x80437684c30912 0x178c21f82bb050e 0x22e0a28165070a 0x130c24484090b85)) (q (w 0xe1414382010dda 0x5140b285e30576 0x80424386088403 0x22e2f1808b0b76) (w 0x113c25e84a30735 0x32c39b4201885a 0x178c068828d009a 0x152441480ff0afe)))) (q (q (q (w 0x6dc100860b0392 0x18141c281650116 0x15e2045c145009a 0x1c740f340cb848e) (w 0x59602c83aa828b 0x8ea100c1bd0d5d 0x3c004800d021a 0x1d8c11443198f96)) (q (w 0xa140c882b2880b 0x136c06b44098502 0x1a41d5442d899a 0x16541fa85da8863) (w 0xafc1618352890f 0x42403e814489b7 0x13961b780c8828b 0x90c2f1c1c50579))) (q (q (w 0xa8628082a08cbb 0x10b2280c23f099d 0x12aa35ac05f00ca 0x172c2b046bf87ee) (w 0x28c1b745cb8d4e 0x1c7600687e48d4f 0x122e24582610951 0xc6238fc3ab0bb5)) (q (w 0xc6611b825b04ae 0x199a022c04504fd 0xaa43e246678c42 0x155c12385448e6f) (w 0x12420687668ec7 0x103608682348093 0x1d9e2c4829f0c81 0xae218cc7cb0631)))))) (q (q (q (q (q (w 0x744139476b9066 0x1f1606880f48f6b 0x1f961de83b90935 0x202e092823d0471) (w 0xaf2135c26b0355 0x1d9a405c1ad1016 0x1f823b3c2b90cae 0x3aa3f0c00d0f96)) (q (w 0x444206404b8096 0x1aa63548638881b 0x2d2407c07d1005 0x4140d740b589b2) (w 0xbac22444d9820e 0x209e0df86ae8893 0x20a63a884e70271 0xf42012c0250951))) (q (q (w 0x1b0c255483185be 0x20d601d84d28d87 0x42065c0cb0b19 0x1462008c595048e) (w 0x360068009001e 0x169430d85fb0c9d 0xac40cc80ea801f 0xac61fa87e681d7)) (q (w 0xde6179837d06f1 0x1b421fac3210a09 0x1a43e24595825e 0x17b43ea85f08c9f) (w 0x86c23447e78bd2 0x17b40b686348437 0x151c068853e9073 0x3630e800c9077)))) (q (q (q (w 0x12d241fc2df0c59 0x12d6308860f0c4a 0x18f2312c53b0cf5 0x18ea420c6410de6) (w 0x1c0a421c5f302da 0x210431f4845819a 0x18d43e6879a9083 0x4143ff47cd8c7a)) (q (w 0x1e9610a87a48fff 0x1ec23dfc2590f7d 0xee41f447b1842a 0x123608e848c87d3) (w 0x1f3a0b9c10702e5 0xeec21147cf820e 0x7fe07d81fe8847 0x1b821d6c3bb0759))) (q (q (w 0x1a3c0ad46e18212 0x18fc3e6862c82b7 0xd0416887108f9b 0x15b21a0c6c10662) (w 0x1c02388c53d063a 0x1bcc3dd48478146 0x10542d747bb8942 0x136e26d85f49093)) (q (w 0x19c2425c19f0885 0x7c40884671870a 0x14ce0018532909b 0x128625087bb0f81) (w 0x182c2b684110de1 0x1eee21d80c88de3 0x1612250c4a11081 0x181c2f48569108e))))) (q (q (q (q (w 0x211e03581b49083 0x322427c0590ab1 0x1d1c1a34851887e 0x1d1e066872e868f) (w 0x214e11d809309e5 0x215614182a90fc1 0x5ee42a817b0fc1 0xa0c14081f1021d)) (q (w 0x6040f882848fc3 0x215e1c7837490ab 0xd606380350185 0x20d2270c05109c1) (w 0x163241ac115002a 0x7d4241438f871e 0x42408584608907 0x178e12885e28213))) (q (q (w 0x1c922dec5bd0fc1 0x84c3bc47258126 0x1f860c381e48ef3 0x1f621fac32507e9) (w 0xb4432446658cca 0xbe406f83768c93 0x1f663f6822a85f3 0x1b2a42cc12f0cc1)) (q (w 0x1f74252485b853e 0x182c42d8610894b 0x1c1a42ec57f0c12 0x3fc2b185470142) (w 0x3fc1d0485f81fa 0x218e12684ce90c3 0xae2432c5cb0579 0x1a435548678b96)))) (q (q (q (w 0x7bc0bc853a90d3 0x43a435c2830502 0x4bc2ed410f82fe 0x44c312486d8c5a) (w 0x21be16f83528c4b 0x5fc06f87870369 0x21c61be86ca8f0f 0x1f5a439c1c90aa9)) (q (w 0x1fc28247d781b6 0x5343c64505866a 0x6ac03b803f0036 0x82407b80f5035a) (w 0x21d612e86668f1b 0xaea1f4c15707d1 0x3ca3c6c2bd0f1a 0x1d604e80bf00ea))) (q (q (w 0x9da3d7c7af073d 0xa7c3fd427782da 0x37404686c090ef 0x215606e885510f3) (w 0x432438c28710e1 0x8e411b814103e2 0x1e1408b8146821b 0xe9c31c41478f06)) (q (w 0x98c130871c8f07 0x98e293842684c3 0x157a43dc3850121 0x5bc0e9455f872a) (w 0x74e22081250192 0x21f61cc80ff0739 0x20a43fc1dd0459 0x3d2041c3910066))))))))) (q (q (q (q (q (q (q (q (w 0xaa43cc488180a6 0x12e1cb804a8f33 0x15941cbc60503fd 0x22161b485649107) (w 0x221e11e82450956 0xaf42bf82451105 0x7f2441c5d10d0a 0x180c3c641fd8126)) (q (w 0x16ec0df85f50b32 0x1c4a444c5bb00d2 0x73c1c8871386ce 0x22363f6836e9117) (w 0x89a02bc0570815 0x1e4268488f83a2 0xae4113822b040e 0x134615e81c70386))) (q (q (w 0x12a42448083103d 0x2172041c1010916 0xda404184298852 0x1524041c3970c0a) (w 0x19cc12281c90aca 0xa1c15c82bb047a 0x12261fd84450ba2 0x35a1eac11d07a9)) (q (w 0x8a4079807d0072 0x45426e87ed01ee 0x91415c86f70532 0x17442cc86030aca) (w 0x70c0e3804d04ca 0x11141cb842881af 0x159406b87348853 0x18441fd85d10852)))) (q (q (q (w 0x20c2b240d7903a 0x174411e8673048a 0x18144454083888a 0x1fb420286b28853) (w 0x10a42b2804d0ba2 0x35c18e85490106 0x222440a83fb0912 0xa9437f84be8107)) (q (w 0x101638a809881af 0x118a214c0fd0f5d 0x20c410421f843e 0x15e44180568913) (w 0x1822245c05b0f19 0x192225fc60d0b2a 0x148a21ac695086a 0x58c21a811d0336))) (q (q (w 0xe9c02684130806 0x183421c86070c12 0x10d6041860b086e 0x10d422781b700ad) (w 0x181c25f83d70c22 0x10dc2e885bb0872 0x10d624480830c16 0x58c2a480d70399)) (q (w 0x113420581a900b6 0x10e4303812f036e 0x113c209831280b7 0xe9c026843500b6) (w 0x183409786090f5a 0x10e430384bf07ae 0x182c21b85d10b76 0x19ca02dc4890106))))) (q (q (q (q (w 0x20c305823d0562 0x223c02240d780b6 0x35c352804d0ba2 0x181c3fc812f0b36) (w 0x16ec21c84370f3e 0x20c30585d10912 0x11b206bc04d00b6 0x4bc447828106e2)) (q (w 0x19cc21c879f0c0e 0x10ec3d084c30b76 0x174406b82a9085e 0x13402d80830c16) (w 0x73637b861081af 0x19cc12288850951 0xac6113823d0ba2 0x12cc1e683fd10d1))) (q (q (w 0x10dc3038609025e 0x35c0e643138872 0xe5c1008548839b 0x7362e881cd0afe) (w 0x3cc07b880f0451 0x1fb439588650ee2 0x17442fa85990c06 0x19cc30780d70c22)) (q (w 0xe5c37b857e87fb 0x35c30886930a92 0x183c0e683fc872f 0x20c30587bb0ce6) (w 0xff61cb87d8839b 0xac221ac0831059 0x16c2e8846903a2 0x15c15a83128563)))) (q (q (q (w 0x35c30885d107ae 0xff404186810c16 0x10d41d882b108de 0x182c1f685d1025e) (w 0x1eec04181cd0d02 0x183a02bc0830c16 0x15c3308227110e 0x7360e885d1025e)) (q (w 0x124c44383971119 0x15c2e881cd0f3e 0x20c305805b01ae 0x1e7c10d804480af) (w 0x15c0f7811d086e 0x13402d80830c16 0x10e43034045833e 0x116041860b008a))) (q (q (w 0x182c022843b0b75 0x5a434d40458106 0x3d413a803b002a 0xc6c3ed404d81e6) (w 0x62c106869a80af 0x1d405f81530026 0x16e07b80c1057a 0x12c203ac28f096d)) (q (w 0x714431408388e2 0x35e15d82b90382 0x11e1b9804706e9 0x1dec0a9c0df0a31) (w 0xc620e6c1410b7a 0x4ec30e81cd02f2 0x94c36e860a83df 0x10cc1ea846f0c7e)))))) (q (q (q (q (q (w 0x6040bc871d0ada 0x4ec30e81cd03de 0xa94154800c839b 0x73609d81cd03df) (w 0x1f2c0068215046d 0x8da10dc13b0c3a 0x734320827b0eae 0xac610d82a70b12)) (q (w 0x8dc0e8815b0f99 0x10fc14382b9047a 0x86c0c882b10dce 0x16f20a1c1cd0286) (w 0x54a0e6c1430282 0x9fc0a081cd011e 0x14620a9c14302f2 0x54c3e5867901ba))) (q (q (w 0x7340a1813b0c3a 0x54e11c81438282 0x37c2de41cd8e9a 0x7360e6821b800a) (w 0xeb20cbc1970f99 0x1a9424742b18606 0x1f340a9823d03d2 0x50c372843f0882)) (q (w 0x1d240da431383a2 0xaa41418197019a 0x10fc3e6831302f2 0x7440a186e50882) (w 0x1d1c2a9419783d2 0x6d4143806d0506 0x8f415e81b70572 0x65c12e800d02f2)))) (q (q (q (w 0x7c428c81e902a6 0x320a9c143039a 0x123a0cbc25704b6 0x54c11d41cd8f4a) (w 0x16c15c41438286 0x3dc079805b8072 0x54e30d85a50bf6 0x26c0a9835d0c15)) (q (w 0x15b431f8143047a 0x9740064257832e 0x9fa12bc25704b2 0x8bc12b81790e9a) (w 0x1d6414242578286 0x1e1a12dc1430136 0x3dc36081b700a2 0x26c230831f0576))) (q (q (w 0x18b41d382870286 0x110431e843f0c6a 0x96c0f9827b03a2 0xc663ac82828627) (w 0xc4e0a1809b0626 0x54a18dc05101ed 0x15b4305835d04a6 0x8d43c480b902a7)) (q (w 0x95c0bf863f0136 0x54a1b9c3130286 0xdcc0a08519016e 0x50c0bf863f0136) (w 0xd5436140b78626 0x54e16f83a70e16 0x7cc39085b508d9 0xecc31681530c7a))))) (q (q (q (q (w 0x95c0a1809b0882 0x10fc3058635016e 0x10fc3cd863482a7 0x8d40e8863d0c5a) (w 0xc4e12b872108de 0x57418dc31b0369 0x26c2208313094e 0x2dc0a9817f0286)) (q (w 0x65418d40b784ae 0x26c30e80b70f96 0x8d40a9817f0286 0x5fc18c40b784ae) (w 0x54c0a1809b016e 0x54c0bf825a816f 0x2de05b81430462 0x17720a1c2470be1))) (q (q (w 0x6fc0d441538756 0xb1420085f884af 0xcf423e425b8582 0xa3c03a84b30627) (w 0xc6e14481148633 0x90c14585b901e9 0xaf415d80ad047e 0xa24267437381ee)) (q (w 0xe5e078878b04e6 0x3cc11484c90a01 0x1941cbc6e1072e 0xdcc145824300be) (w 0x1b5a1b9c2bb057a 0x31e06180c705e2 0xa6e1b083670535 0xfe416682ef0049)))) (q (q (q (w 0x960f481f30b4e 0xd0c198833f0951 0x1d0c07f8508859b 0x33436042ef8712) (w 0x7c4166809b01e6 0xb360f4822f03e6 0x241c8879901d1 0x2607c83f107de)) (q (w 0x194a074c3950f31 0x128c0b080f30362 0xe5421984c30e36 0x1a640da416181d2) (w 0x14ec0b0828704f2 0x39c43d416181d2 0x2422181610db2 0x26c0f481f3059a))) (q (q (w 0xa401080230462 0x26426822f0d1e 0x26c004843f09c9 0x26c21d84e48013) (w 0x2ea004c0090043 0x8e0f88009000a 0xa6064821b0011 0x11040da815d0049)) (q (w 0x7a40f985a709c2 0x5fc0108231045e 0xfdc3be40218012 0x1a3c004827b02f6) (w 0x204c35e80c90042 0xda425581f303e2 0x86014822f0046 0x82011c1bf0c81))))))) (q (q (q (q (q (q (w 0x3342a140219002 0x26c3da8236804b 0x2ee17583e88053 0x39e0ac86970e39) (w 0x3ca0aec2f30df5 0x8411c40298052 0x39c08986748043 0x5640f986e70322)) (q (w 0x8dc11d86c7042a 0x4743bb40e783e6 0x8601082348227 0x4f609e815984ba) (w 0x119a0b0c1bf1071 0x3fc025417b8902 0x64618786488097 0x125a0f9c00b10f1))) (q (q (w 0x2c42a421b820e 0xa6e1b4829a845f 0xfd2166c2c30a09 0x125425042f18586) (w 0xd0e07e8310861f 0xd8621680390755 0x5121b3c0b110dd 0x3221cac039002e)) (q (w 0x3ac07643e98276 0x158c12985f081d7 0xfc6102814487db 0x18fa0a1c1430b99) (w 0x1ca21fac5db048e 0x1a2a0cdc0ef0336 0xa7c2f943f9848e 0x175a1fec6830af6)))) (q (q (q (w 0xd3c1a682df0162 0x1d3c0c684ce869b 0xaec15c8151096e 0xfc0c3821a886b) (w 0xe42221c27304e2 0xe42226c3990b06 0x12040af43ef87de 0xa611e802882bf)) (q (w 0x3cc058872f0a89 0x11f61ae809888d3 0x186c2fd86c90f19 0x6fc0ce44898b4a) (w 0xae43fd83f4833b 0x125e12387268927 0x4b4074811f0fa1 0x3a61c285bf023a))) (q (q (w 0x3a432a81930e61 0x94c2ad40e98552 0x1d4441e84ce825b 0x1aaa0c9c23f0486) (w 0x1ff20b5c16b00c2 0xc1c20040ab8156 0x5341e6440185fe 0x85431244a182ae)) (q (w 0x3bc274815f100a 0x3bc3ce82ae82bf 0x17a210ac3a50336 0x1762157c5eb074e) (w 0x5b432843a58f46 0xfae29283ea894f 0x57a254c4f502ed 0x21dc319415f8336))))) (q (q (q (q (w 0x12c61c383850b0a 0x12c431683f30949 0x18cc2c286d9053e 0xe141c383830da6) (w 0x10a2252c37d0c2a 0x122a258c53d0a9a 0x94c358448b837a 0x19144248636896f)) (q (w 0x32225fc62f0c86 0x12641a3406d80da 0x14721a3c24d04a2 0x1f541f283e3040e) (w 0xd1c2108471093a 0x1ab4041841f0592 0x1bac2be85750b02 0xc842bf42c988e2))) (q (q (w 0x135c28f83a908b6 0x20c104842107c6 0x15f42ba85810d5a 0x126c0ab84710dd6) (w 0x1634238864d093e 0xb241ab857e82af 0x55e2c6815705d2 0x404164c31d0a7d)) (q (w 0x15fa0abc1570b42 0x4b4379855b06ba 0x15420abc58d02ae 0x14d418c42e98392) (w 0x12ec1b584550633 0x1d4c20a82930806 0xdac18c4321851e 0xd1e11f868a8633)))) (q (q (q (w 0x145c0ee882b06fd 0x1d4182836b0632 0x11242254319868e 0x100c25d832108aa) (w 0xa3c3a9833d0526 0xa4e20a8075060a 0xc1414982eb0e95 0xcf4331844b0486)) (q (w 0x105403a828f0ea6 0x188c2ff85ad0632 0x1d41478753067a 0xd1c2f88639082a) (w 0x15426440758be2 0xe7a149c0f701e6 0x188440b42eb8732 0xc8607f88728633))) (q (q (w 0x1c2a1a3c75d0b71 0x1b4c1cf43578146 0x93c15e43a98cda 0x1a9c30643e38376) (w 0xea21f2c5c70ade 0x6f42aa83a98202 0xf961f285c70c42 0x16a41f280690f19)) (q (w 0xf962e3861f0bfa 0x83400982690289 0x2fc06082290072 0x2c42fe81530e32) (w 0xf92009c35d0bba 0xc1c21240bf887e 0x54e05088328183 0xaec0db88470f91)))))) (q (q (q (q (q (w 0xa141418231050e 0xf940bf843b0f1e 0x2fc0f94025804a 0x3ca012c0250a26) (w 0x8362fe80f7072a 0x1dfc1098009091d 0xa0414181790306 0x4f432141838876)) (q (w 0x1e0433382530bba 0xa1c15282a90572 0x1554445856f0306 0x141f286210e0e) (w 0x26c07980cd000e 0x15ba0c1c0bf004a 0x91c12985dd0172 0x84e07e83188173))) (q (q (w 0x18dc32284150629 0x1dbc00482848463 0x1c002823102c6 0x26c07980cd01ee) (w 0x18f40c180bf004a 0x15a004c3e50876 0xc3c29c836b0676 0x12fc3e0872b0172)) (q (w 0x18f420a80090c86 0x60c322843b0882 0x16a405f8637004a 0x261f2861f0bfa) (w 0x44a012c32105d5 0x56205cc17901d2 0x1bfc3e5848f0276 0xf92089c43304fe)))) (q (q (q (w 0x21d4247410d821a 0x44c0bf810d042e 0x111421983e50c42 0x2841068228821b) (w 0x2e408685dd09a2 0x1a2414682970012 0x222c012856f0b16 0x2fc15e81c90aaa)) (q (w 0xf94310861f0b52 0x82c15c4025850e 0x4361b5873f0ea6 0x199a089c43b07c9) (w 0x566255859107ee 0x15ba0c1c44107c9 0x1abc122864306d2 0x216c322420d857a))) (q (q (w 0xdf41c882178b16 0x18dc310839b0eaa 0x85a118c1130c7a 0x18841be83910712) (w 0x85e089863d0c6e 0x1acc07b824500b5 0x1554080856f0142 0x85c1cf820d0392)) (q (w 0x17f42d4823106aa 0x16e089863d0c3e 0xc6430680130c85 0x191437b858b01fe) (w 0x15bc12282b9004a 0x4e02d821d0e26 0x9614f82130b15 0x206c34480b902b1))))) (q (q (q (q (w 0x190c2b780250c8a 0x1abc106823d048a 0x15540e482bb057a 0x4e02d83e50026) (w 0x2fc00981130c79 0x190c25b856e8027 0x18bc31086d90dfa 0x11f2012c3550306)) (q (w 0xd5c306405b84a6 0x18843e3888b0ade 0x1b141aa81830c5e 0x2e421d863c8173) (w 0x73c2b740b987ca 0xc3c0e482530aaa 0xd5405c8643097e 0x1d4a0acc1830c7a))) (q (q (w 0xad429a86cb0626 0x191430f85a9021a 0x1efc2d3420d8172 0x112c2f783d70012) (w 0x92c127820d0ee6 0x105400985dd047a 0x2624a80b90c8a 0xaf437b83210b15)) (q (w 0x5641b4856f0012 0x191431e80bf0c6e 0x261cf81130172 0x44c31e83830049) (w 0x10543c840098012 0x8f421f8637097e 0x2e432283e5057a 0x60c089863d0012)))) (q (q (q (w 0x3fc42d858a8027 0x19141cd83a106fa 0x7242aa80090172 0x18dc089863d0026) (w 0xa0a004c3e5087e 0xbcc0b1837710e2 0x4e20a86fb0806 0x13c40ec832308c1)) (q (w 0xeb42938529098e 0x6340aa8447084e 0x6a4173803d0032 0x101c18186d1035e) (w 0xd840794025874e 0x2fe23887528173 0x19fa089c1bd0a79 0xe720acc15f07de))) (q (q (w 0x68413841838732 0xa520ecc1dd0f2a 0x1642a2420d82da 0x16602c85568427) (w 0x85e15f82c10fe1 0x22118c38506e9 0x75c139424f88da 0x2c402242918522)) (q (w 0xa963358008852b 0x183a183c82501ed 0xaec0db83070162 0xa140e885df050e) (w 0x1bea183c6e70506 0x18fa189c6cb06f2 0x8c432383130876 0x18e41d38461063e)))))))) (q (q (q (q (q (q (q (w 0x7441418287087e 0xa1418380090c62 0xdf414f8434860f 0xc5627b80088627) (w 0xc662f686590575 0x18d2014c0290571 0x1c342f443218f86 0x8fc22143238bda)) (q (w 0x221abc15103ba 0x119c00441ed83da 0xde6235800886c3 0x221c8c65f0011) (w 0xcac00443958902 0xcc622883308657 0x7ea197c32f0011 0x7d400441fb88a2))) (q (q (w 0xe7622886e283eb 0x1d7a1f2c7290011 0x114404843ef88a2 0xfde22885c28123) (w 0x13ca1a2c4510689 0x1214004442588a2 0x10ce228878e884f 0x220fbc1f70011)) (q (w 0x19a400444498cf6 0x119e228848c88ab 0x22235c7050011 0x11441a4446d8f42) (w 0x3be07780088693 0x12d20adc45102b5 0x1144187447d88a2 0x12062418008861f)))) (q (q (q (w 0x157a0c8c4510321 0x1144429448388a2 0x12363328008890b 0x1b52247c86b0011) (w 0x114407c44b588a2 0x12de373800881f3 0x21ea1a0c4510681 0x5ec00444bf88a2)) (q (w 0x137622885a682f7 0x1dba073c0e70011 0x114414d44e188a2 0x139633b80088537) (w 0x220cdc19b0011 0x11440fe415f82be 0x85610a800883fb 0x732004c1590011))) (q (q (w 0x61c15d415988a2 0x884267828b04de 0x17b20e6c243047e 0x43c141426f8cb2) (w 0x11c424e41f783ee 0x13a61d3840288a3 0x112a278c3d90da1 0x16542e640bb8176)) (q (w 0xcda279c5eb0bd2 0x77413b44f78a62 0x14062e5809884ef 0xb4417b838b07ed) (w 0x151424185c085a3 0x17541b486fd1116 0x1bf42b042f78fda 0x177c1a2805b0322))))) (q (q (q (q (w 0xfde1c280450baa 0xbc2282c3690fd9 0xb6c1a780f903a6 0xd442eb82d905c2) (w 0x12f42ec870b0946 0x1b6417e819105a2 0x174c1c282f707ee 0x1141aa85d50b26)) (q (w 0xc7c3ac837481f3 0x175436c8383069e 0x14140c8c04506aa 0x104c22785da83a7) (w 0x1a1425981b7088e 0x126c2bc83d7053e 0x17840e985df0fa6 0x10a207cc35501f2))) (q (q (w 0x1bcc2e580f90baa 0x15120e9c355092a 0xda43f682ef0e0e 0x17540e985df06ca) (w 0x1fb40c841d381f2 0xe641aa85008323 0x74c2f081910bbe 0x74c2f0881b01f2)) (q (w 0x12c37e40f981f2 0x64618f83608097 0x1e320e9c3691119 0x3fc18842d18ba6) (w 0xb6e21487ec85b3 0xb861c380f90735 0x3da16cc2d90425 0xb662ea82d905b6)))) (q (q (q (w 0x173c2c985d30915 0x91c24f42db8a8a 0x64c03384c685df 0x1a7c0b580ab0572) (w 0x18e431887ef0be2 0x8742ff86230b5a 0x5ac38a82ee82d7 0x87421d80c9008a)) (q (w 0x16fc2378287086e 0x10bc1c284c30e6e 0x1ea40e5416b8872 0x66c236838b032a) (w 0x5ae217811f02d6 0x117c066831f0ef9 0x32427981dd0d76 0x8741eb83f30876))) (q (q (w 0x10e421b846f023e 0x10bc26182870b7e 0x113c0b583850e6e 0x10bc1c284c3032a) (w 0x66e0a182b8832b 0x204435488590c55 0x3240cd81dd04e2 0xa1c10e843b086e)) (q (w 0x5ac0ca84670552 0x1134262416b8872 0x149410f8336832b 0x90c27184d70a62) (w 0x6ec3b2419b847e 0x87e12382b88397 0xaa6114880d044d 0x202a108c21103f5)))))) (q (q (q (q (q (w 0x65431442ef8136 0xb3c143828f051a 0x1ba20cac3c3078a 0x1874167c3c30782) (w 0x4217ec1bf05ef 0x46c090823d0d1e 0x65415c4011823e 0xd4610e80110bce)) (q (w 0x36c05887610451 0xae4143829f0b06 0x441a886710b66 0x48408f859b043a) (w 0x36c00940118236 0xa7c16785830c3a 0x18641d382b9057a 0x16cc220843f0a06))) (q (q (w 0xefc1e2846b0ce2 0x46c09080110baa 0xbf415e4013823e 0xcc2009c0130192) (w 0x1eaa06dc2d50e4a 0x1c0c4284331870e 0xdd4066809106a3 0x11ac06d82d505a6)) (q (w 0x1a12169c3bf078a 0x46c33885b305fa 0xcc42c18121023e 0x11ac009823d01b6) (w 0x442ea83bf078a 0x1b2c17b82ba85ab 0xb54064843f0c32 0x160c14f82d306fa)))) (q (q (q (w 0x4c11e80db0662 0xefc23586710b66 0x46c090811f078a 0x1a32009c0110baa) (w 0x1874092879305be 0xaec11e82cf1012 0x175422085030572 0x166c2f381950022)) (q (w 0x4c08d8121023e 0x32417e82ba8023 0x4c2f381950022 0x179c0ca82ba8023) (w 0x11ec1bf40db8026 0x1b2c3a98517060a 0x93430c882b06d6 0xae411e8793087e))) (q (q (w 0xbf416780c90c3a 0x13942d981d101b6 0x179c0ca80110ce2 0x46c2ce83b50026) (w 0xe8a008c11f0242 0x444454013870e 0x46e32b85ec81b7 0x1b6208fc19900e1)) (q (w 0x4437e41218022 0x6660088388832b 0x1f2a167c0110a75 0x4401342d38022) (w 0xb560088576804f 0x7fa17bc011102d 0x4438e41ff8022 0xcc6008848e85fb))))) (q (q (q (q (w 0x9821b0c0110da5 0x443eb42618022 0x31e00880c686cb 0x2214dc0110535) (w 0x441d440098022 0x46008804a86ff 0xccc03f85150651 0x19416f870b06a6)) (q (w 0x12e07b80f30072 0xae415d833d100d 0xa92194c7530d96 0x8a40e8834f063e) (w 0x9c01040a5814a 0xaf2013c11d04b2 0x2c426d411d8446 0x85c06442a58bea))) (q (q (w 0x66406c80ec842f 0x1a2c1ab877281db 0x6242db4199851e 0xd3e2208216867b) (w 0x17ec16282bf0e19 0x104c12d43898876 0x1bec300838507ca 0x17fc2fc82c50582)) (q (w 0x17dc21d85fb0712 0x85e10b843f069e 0x118212dc3d90e59 0x85e10b82c3058a) (w 0x49411d809b09b5 0x17dc10b81d107a2 0x173c16282bf069e 0x4f417e4217854a)))) (q (q (q (w 0x72415e4027804e 0x1fd401c83f0827b 0x85c38c83ab045a 0xafe122868a854b) (w 0xb060e382430579 0x6340df81bb0759 0x18fc1fc85ec8587 0xb42162c6410bb6)) (q (w 0x1a40d68105023a 0x6fc08ec21706de 0x19c03084c685a3 0xfc3c54061842e) (w 0x1840d782170e06 0x1abc03c82070ea2 0x18fc1fa822b044e 0x186c2d285db10da))) (q (q (w 0xa92030c49305a2 0x3dc15e8063034a 0xb9424d40678162 0x167a152c3df0796) (w 0xb46082810b1062 0xae2014c0d10051 0x68c3e2434f84de 0x17b418c82750713)) (q (w 0x16aa1c5c26f0b12 0x23c0448237047a 0x3642c480dd0bda 0x54441a87c48113) (w 0xd3c18c81d7030e 0x1694079827304ea 0x9bc2c485ed0c36 0x1c643054319842e))))))) (q (q (q (q (q (q (w 0x22604485db019a 0x1c021a7c0b70df1 0xdd41c385890162 0x182c2f6832f0112) (w 0xa3c3ee43a38bb6 0x190419781f506f2 0xdd41be83850bda 0x7d619783a30112)) (q (w 0x1c1c8840f049d 0x224197837b03ea 0x110437c43798016 0xe441bc824f0762) (w 0x22419781f5000e 0x104413941f58016 0x3aa1bcc5ed04de 0x7ac04280fb070e))) (q (q (w 0xdee049808910ae 0xae411e80fd0069 0x2c3c48085022e 0x65c3f143a3800e) (w 0xa3c1bd83a3001a 0x2241bc88570c82 0x1c005878903a2 0x65e0f585ed0126)) (q (w 0x31c356825f0c7d 0x3ac147837d071a 0x162442b80fb0c82 0x32403484890e72) (w 0x2140e88089032e 0x24c003800b0f12 0x31e0f581f50bda 0x162441582310c81)))) (q (q (q (w 0x1c01a80fd0bda 0x1c042c440358112 0x3aa0cbc0fb01d7 0x65c061803301da) (w 0x1c0058789010a 0x2140e880350162 0x24c003800b0f12 0x46410885db0bda)) (q (w 0x31c0fa81fb041e 0xe1c37840338c16 0x24c044803586ea 0x4cc26940338066) (w 0x2c4393822d0ffe 0x104418c4085842e 0x176c21880c88187 0x1b0421f860b03e2))) (q (q (w 0xcc04480930016 0x2c0f8834e8067 0x1a7c3cb81a8818f 0xcc14040eb842e) (w 0xe1435c40ed8112 0x1a9c2b680970812 0x26c04a82190c16 0x25604480ed06de)) (q (w 0x25406486df0d81 0x312005c0890016 0x22415980fb0022 0x36c01881170232) (w 0x15b42448087011a 0x32407680690d4e 0x224005860b0dbe 0x3b43d8871e8023))))) (q (q (q (q (w 0x1a4005860b011a 0x5f414240318192 0x1b7c0088031001a 0x110406440118112) (w 0xd4c41f84310063 0x4406385db0162 0x224005860b063e 0xe9c31a400b8066)) (q (w 0x117c18f80348023 0xd6269814e8067 0xd7406a806508b2 0x3cc07b835306b6) (w 0x1694316883f0e16 0x21e10b80a30c36 0x35403284530069 0xd4c019835b06ba))) (q (q (w 0x21c38580f301ee 0x1694039862d107e 0x2c2f680890c36 0x15b430580a303ea) (w 0xdbc0648441042e 0xce305856d0146 0x7d403983430185 0x1a72005c0330016)) (q (w 0x85c2964033842e 0x21e10b84cc806b 0x134a001c2170005 0x85c26a4089842e) (w 0x25610b850a811b 0x132a04bc217098d 0x85c38740c5842e 0x3b610b8128818f)))) (q (q (q (w 0xd6207dc2170d9d 0x85c3fb4117842e 0x4a610b88028233 0x13220a7c2170f15) (w 0x85c216417d842e 0x51610b8144832f 0x1e320d4c2170d69 0x85c02641eb842e)) (q (w 0x7c610b8396809b 0x15a0fac21706e5 0x85c2454057842e 0x83e10b834683f7) (w 0xa4a108c2170a65 0x85c0124219842e 0x2e610b80b8804b 0x12a106c2170419))) (q (q (w 0x21b4115404b842e 0x7ea10bc5db0192 0xa4e29f85810aea 0x3d4135c26b0575) (w 0xd1e06882748633 0xaec15c81c90ec5 0x17ac1fc8638869f 0x18e21acc63b0bb2)) (q (w 0x77c116435d8d5a 0x189c026863a86e7 0x1a40f543798b62 0x944267437b837e) (w 0x1cac15d82bd053a 0xe5e3538562871b 0x6a21d1c68b0ab1 0xe2a1d4c2df0b92)))))) (q (q (q (q (q (w 0x11bc0c8438b8822 0x133a0c8c64d0e46 0xfc13943ad829e 0xec10d43b584e2) (w 0x9601284e88437 0x92c1dfc2070571 0x31405a43c183c6 0x163c0ab8588816b)) (q (w 0x1d603a8646818b 0x46a0abc1b50191 0xf0e122878102a6 0xbd21e2c1bf03d5) (w 0x31a043c0870a1a 0x643d640c780ca 0x1042034019802e 0x5e406442f5807e))) (q (q (w 0xf7e17a80f482f3 0x13ba052c2450149 0xd5a1f2c1370112 0x21fa1abc7df056a) (w 0x5942a743f18162 0x25c29041658bae 0xfd636481ea87e7 0xca21fbc2470ed5)) (q (w 0x11fc154440f851e 0x6bc0b081ac8853 0x10b63f2862282c3 0x151a217c0db0fd1) (w 0xa2c18d443181b6 0x25c04480d70bc6 0x154103814481af 0x3dc079822900a6)))) (q (q (q (w 0x3fc17540558572 0xc6e2ab858d05d7 0x112a21fc0b10115 0x13d2226c3b90776) (w 0x10a20bac1750112 0x114e1458289038e 0x71c02f806503e1 0x17e0fa80f70386)) (q (w 0x2bc0be824d0ea1 0xdbc38183190572 0x6541cd445980d2 0xae40e785ca832b) (w 0x15e42ed828d069e 0xd3e0ef81a8839f 0xc621fbc0b107ed 0x77439c446780d2))) (q (q (w 0x11ae2f885df0b1a 0x9c2229c453043d 0x13bc09c427182d2 0xaec03181290232) (w 0x20a4075446d8632 0x5b4128824d08da 0xa3428885aa88db 0x19c045447b81a2)) (q (w 0x1692033c5cd0286 0x3ca23fc10504ae 0x18fa063c0f7018e 0x122e31185ad06f6) (w 0x17942cb837b0bd9 0x13640be8750891f 0x2bc03480f504d6 0x10b404c824d06de))))) (q (q (q (q (w 0x122c1c2808b0e2a 0x10e422080c9091e 0x11b400d869e885b 0x8c30d86350d16) (w 0x9ac26c80d3037e 0x10b41b7806901ea 0x1104064848b091e 0x10f410e83c70872)) (q (w 0xdfc23d82128047 0x50c2e580cb0f8a 0xd3a135c0230572 0x8a407b80f30b2e) (w 0x1fa41a7c0e30fbe 0x50c20244418b96 0x10161c2802308d6 0x160402f842f0a7d))) (q (q (w 0xa340e7831d0aea 0x10e4135826f080a 0x11020e7c3850046 0x19bc0e782e101fa) (w 0x2fc2f041cf8046 0x9ae1fe846b043e 0x1d4123843f069d 0xb141ac826b05c2)) (q (w 0x8c21e8439039e 0x4dc00081e6839f 0x133c27384f90552 0x1344395829d038e) (w 0x19c2f986af043e 0x165c2f885cd0286 0xb140e783c70bca 0x621680230872)))) (q (q (q (w 0x164c10280790099 0x11ec39c87010ba6 0xaec065815101a2 0x22a033c3fd0572) (w 0x19c16c807507ee 0x10b416283590002 0x6011843d0872 0x147c1bb812302b9)) (q (w 0x8e07980c7019a 0xdda03ac28d068d 0x31e06680d1071e 0x15a09bc8230191) (w 0x15e23a847306d6 0x1abc123882708a5 0x184c2cf85d703ba 0x5f426741438c5a))) (q (q (w 0x5a420e840282bb 0x75c07680ea839f 0x1a4440880d501a6 0x16b431180c90d52) (w 0xadc19b40eb8c72 0xa2c26b852b0a6a 0x33411841e78512 0xc7c0f081d7009a)) (q (w 0x16b4311845b08ba 0x5a40c6840284d7 0x5a421d80ea82d3 0x188c25081e70576) (w 0x18e41d384450b5a 0xaa62f884370c62 0x79c0aa814b0da1 0xaa41d382b9057a)))))))))) (q (q (w 0x188c22284370c72 0x17c400086310b5a 0x22c05182188553 0x133c07f85710aae) (w 0x112c1ee839f1036 0x16341cc84c30826 0xa34144828b056a 0x17c42d68623050e)) (w 0x56f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644890810),(1,1805962143481282566),(4,1139547610426310770),(5,16107331696),(6,1080962878159519856),(7,594245071879327059109264850984),(8,8855491060922825105507),(9,14496825501),(12,517972787932028935),(16,1121499123901980838),(17,4462439632271744143455949083131926),(18,20605366676720917908702815054700265506),(19,9187320822454533054599),(20,100609340956701),(21,6494015102006911402119),(24,1892398),(25,264949393471234821048244518918),(26,14942407690241203429452),(34,1491030),(35,990907379225952402),(36,15906463915),(37,513466988207816726),(38,2170465433734650055646644197867538),(42,4206118888374182002705),(43,36574323099431866835804194),(44,136349106503695),(45,1139531660124676121),(47,4169414553060380000278),(48,1117024664419745839),(51,76171477058551794662989883),(54,79724190687278),(58,3959767069),(65,563016481593196636),(66,2373296965571504171608923126775818),(67,32039338462675541940060166),(68,1823976541990764550),(69,1523798),(70,1841990940500246534),(72,1053963273312501875),(74,1837523629186318408),(75,1751918947952836614),(76,1139531660124684344),(82,76473745082632744527650841),(85,391845606865551379),(90,212942008510136900825406062598),(91,1080966727188471920),(92,215419098289335565845501460486),(93,2434168959531839468935591106019362),(95,4612231017211802509372),(96,307042076882518938999410982946),(97,8855274910680901091346),(98,9298276037809067155484),(99,9335169505063348953115),(100,1425454),(101,1116992773615460380),(107,299611714829421325236758986758),(109,16979796113),(112,486447590205251631),(114,2271877479334687806636249575604240),(115,842273745968218226),(116,139100771770541),(117,41210814413745933865948469433381380140),(118,255045873156951779398740230154),(119,1139547609687883890),(124,119309226369078),(125,299613227610234533879222730786),(132,7718191139),(134,1012672735236750122826550542370),(135,842269349062525062),(136,98416089710726),(137,684626311486234648),(138,14905419600110310195234),(139,20771641892937597656637687404310102050),(140,16616587303057544092882480982233595910),(141,1080966169043075119),(142,12214206511),(143,6973661988514115469448),(144,16711885004),(145,194621209362531),(148,1823983689890152463),(149,544992186337779753),(150,702645112874147868),(154,10846928735012546469894),(155,792727002435403815),(156,10847144912192706764806),(158,7583760401),(161,72544035498873317229379643),(162,34456525915544701768908806),(163,5111635216467800335646038409986182),(167,1751930493898776586),(169,274752016621166617),(171,792727004046802990),(172,626472622134709627167687671923),(173,623997044287575753677247668339),(174,247605841431574934802063908870),(175,1139547609688113266),(176,8855491099951125282830),(178,1035927979517853783),(180,481939040158228525),(181,139104395567159),(184,3691102215),(185,247605539200129040543652315146),(186,262457192598933338477446643718),(187,10994736881380184383498),(188,102815948431406),(189,1139547610090717298),(190,1751932692922064902),(193,139102717739165),(200,68308773433764872922529879),(201,960671695807917995167299452962),(202,14765621401),(203,17530678889124769464139782),(204,37783175091530654948974638),(205,168799994745476685738199031603118953824290),(206,7583686698),(212,2139975450332613459983),(229,163354147403327258089220857231943164805154),(230,960671695807917995166426939415),(231,563008783870550061),(233,136903761772591),(236,34758831188952601950822447),(237,4612203994514123972650),(241,11289668611578937106450),(242,282280554095039643588122443794),(243,168799994745476686947124851219947420188706),(245,450386354170511374),(246,100617462112370),(247,9335133469124001595504),(248,2028387053914156230609478617219078),(249,128655411044499),(250,450392402021449762),(251,6936818041062712983666),(252,950361788171845811),(253,54978735783953),(254,950359589014364275),(255,10537345169),(256,66524144853009),(262,309517352276634317415055220770),(263,247605841136409011925196939270),(264,143617366974359995321851920390),(265,100065222246415),(266,76473745587108477003858034),(267,72544035498902454085812246),(268,1751932692922023953),(269,262473513392659557448776220687),(271,8120664119),(279,842273747377512595),(280,16980263066),(295,124258908258418),(298,614054529363309102598229131288),(299,62125561430054),(301,990858446059135032),(304,1121498023584948377),(305,14315231909132372639788),(309,42041865701420342615341203414963413032),(310,34760565358550211042435099),(311,1080966175620202557),(312,481918149437308973),(315,4243233054552609906714),(328,517946396297633818),(329,85771571027996),(330,12214263831),(333,1139539912904876147),(336,2515266397298923014271456770277404),(338,544999333499256905),(340,9150670530333037756531),(341,68727060521007),(342,819738698823688242),(343,8634112156672665083962),(344,307042983687451524422865059874),(347,626472620141947815612345983033),(351,68723436609561),(352,7583752233),(353,37480722140563735369343010),(356,85771571568668),(358,2028471242300489109506482273075206),(359,98968060395688),(360,15435751459),(361,842273747646120104),(362,8523238036351483216022),(363,1103448436743397464),(364,12215099446),(365,100065222246447),(366,57181517660233),(372,1053921485226065969),(373,16979828881),(375,824185123242172430),(376,2332724718724998253256490438705158),(378,58830448975883),(379,16711418013),(380,120960037904523),(382,98967590625448),(384,58830449516621),(387,74961887160650264221007992),(389,102264245985338),(391,76171182108771461058199608),(392,1310877),(393,14315668765442448834589),(394,842266599142613106),(396,32438814629902),(397,1139547053219872784),(400,9150666053128802877545),(401,72544035516887714597748794),(403,1522263958689046546),(404,309521281802300121994276339746),(405,14295916658),(407,14161174642),(408,6936818041063652671602),(411,112434676557185976996626482),(414,2150183024433192946639856491315210),(416,1053926984999059571),(417,1286297),(418,9335169523761758806131),(420,9335169523759611019379),(422,1035927975759634514),(424,1925146),(427,284758249259471808259711942678),(428,9298276034512546087018),(430,74962034455346687356141628),(432,1810632),(433,9335174029561348661427),(434,842273747042107549),(435,56630687973431),(437,15089945614031377539106),(439,385046),(441,517944196267687955),(444,5111746613537520787886677678047250),(445,62129118240802),(447,1253521),(452,265739319204208669),(453,1080966175620202543),(454,14315236417679198126114),(456,842271545871089778),(457,14497259677),(458,139104933027954),(459,837753099413569583),(462,9298280537014675341427),(465,1134986274894446608),(466,8634112154473641828406),(468,284757342085487236225473667087),(469,5838921742),(470,247604632505755320172889169930),(471,168799994745461830155495944966730982686754),(472,15705358563),(473,1859759),(474,32989308665867),(479,3758530611),(480,11289668611578869784594),(481,1080966168841674777),(482,508961736628649998),(487,1382798666589732142444542366306068702817484834),(490,9335174029561348718773),(495,58830448869387),(497,3154452505),(498,252553672137058329290067755014),(499,13282160193960348811304),(500,100616656707630),(501,15053083657681976754216),(502,1116994972370288697),(503,9335169523761758765171),(504,517961789863288870),(505,1625818158386462726),(506,8855085728705661911054),(508,68727597391927),(510,138550948626493),(512,7181451341),(516,9298001285247925452954),(517,463901001410535438),(518,828762946549137542),(519,309521281802300121994276331554),(520,1080966175620202523),(529,277331515939561726010775109666),(530,6863013045421294633075),(531,1121520564580032626),(532,16949685325883951595234815622439567394),(533,56630687907854),(536,1139512970574250000),(537,6899902034917157068915),(538,14315236406133789261858),(543,12482699287),(545,2150183024130998385228195511517224),(548,1139547610090455154),(550,7584129072),(552,563016481593163832),(554,134152365400178),(556,36573695784003431335059490),(561,108807751488354105707266086),(562,2029367053930761338907),(563,3959816239),(564,100065222516762),(573,3959873565),(574,9298275969085295214652),(575,131944549793827),(576,124257096065138),(577,1139547061341495411),(578,7785363769252576936051),(579,75264229273503114548084790),(580,1080943082922696718),(582,76171477238698530349047922),(583,131953878057007),(584,2028374673607142817089751238328326),(587,66526292402226),(592,56631425966121),(594,1121522765884342319),(595,3948067134974747607087),(596,14905446625006609326090),(600,86321326653456),(602,8634031105628100214899),(603,842273747041992818),(604,245128752427198072621331791882),(605,68723436568618),(607,1139539362813935731),(615,14315123789751604543522),(619,15089887040847405711394),(620,3154403342),(622,9298280537012527595635),(623,14499591230488700059682),(624,6899902032168378056819),(625,14794739135668052885538),(627,3186983),(628,517973337956999210),(629,3186987),(632,4464630041924447559718),(633,579425458483194323611368767535),(635,120897157294488381219569714),(636,3186995),(639,1035930179346415643),(641,1035926881885814886),(643,3318099),(647,3187027),(648,270248417060904986),(653,136355885244595),(667,66526292623385),(668,4612231017761558331496),(714,4243233079294842822703),(725,3959881757),(727,544997684567400496),(734,6936818045462168944774),(738,131953610326070),(740,63227757641747),(741,136351656902713),(805,6980165667),(806,544999334170386520),(807,3959808029),(808,463901001410535466),(811,7583760431),(813,101167351095319),(814,3691323409),(816,66524144877606),(817,68723436617776),(823,2072736),(830,1139547611097399480),(834,8389001245),(835,1035930179346415677),(837,8389091384),(840,481918149437284378),(841,3758481425),(848,1117021357562339383),(849,563016481592983602),(850,1548344),(851,5838856217),(853,463901001343385614),(854,563016481593065532),(855,8120623152),(859,824256600088977543),(861,517946946456313882),(863,1121515067961442473),(864,128656954572938),(868,131951059410991),(869,563012083009683516),(870,14765695187),(872,517972787999858726),(877,8389066805),(886,16980541628),(887,14094540954),(889,563016481593032760),(890,128657626120396),(893,563012083009732682),(896,3959660566),(897,385050),(899,180241),(900,14765260889),(901,56630755123222),(902,544997684231815238),(904,131951597060120),(907,15906521293),(908,5838921754),(909,15906570445),(915,47832514355250),(917,8389599285),(919,213009),(921,119305132736616),(924,3959832605),(925,120953191981138),(926,9335151511563212128460),(927,15089999657227509891106),(928,14765236369),(929,13758603409),(930,1450040),(932,1171482),(936,14315123789751940145186),(937,563013732679901244),(941,123314861323729655803740198),(946,19940691821695221934719340174572306466),(947,1135039057962139695),(948,1378133375638200343),(949,32439351566358),(950,1135043461982617789),(952,14905419600110645796898),(953,8389091376),(954,102816485294234),(956,139102986346675),(960,4026982425),(961,9150638968851158327395),(962,1135011021960126620),(970,517946396499173414),(979,101167352037399),(982,517972787932479526),(985,1135033558256771143),(987,126453501796454),(988,136349106503793),(989,1974318),(990,14462490573459618586630),(994,3959660558),(999,247606446115881703097323814922),(1001,9150404784419448447030),(1002,544999334170386488),(1006,134698563764284),(1007,517946396499173398),(1008,2312442299146564760276648040136722),(1011,74962256289192566078259256),(1012,10200997911),(1013,102264782405655),(1014,12215058455),(1015,9150620988537844391975),(1016,4966629423),(1017,56630687907887),(1021,7583793199),(1032,481918149437308975),(1033,136905573728409),(1036,563012083009732650),(1037,16979828889),(1043,66528037232687),(1047,7583793169),(1051,139100838666349),(1052,8855491099955487432747),(1053,837755302261776400),(1055,1080990361923018823),(1056,1035930179346825318),(1057,9298212957725321977899),(1058,1269807),(1061,131957100691503),(1062,842273747645841542),(1063,138548129792015),(1064,1925166),(1067,139102315061402),(1069,563012083009683485),(1071,837758051913515063),(1072,14496800913),(1075,136351656902716),(1076,56628540203050),(1078,8855473083357954695207),(1086,139102717714577),(1088,1744969739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2553309,get4 s2553309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2553309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade15b87fb10a1 0xadc09e85ab0635 0xf404442b78be2 0x3cc07a8407002a) (w 0xcdc0f0826904ce 0xa2c26b81150a6a 0xbcc063403d8512 0x78422b804d04da)) (q (w 0x82c1b58535066e 0x128401e82bb04d6 0xe9c32385ad0c46 0xaf40e3803c8417) (w 0x18e41d3820b0572 0x191c154863f056e 0x188c2d686310be2 0xd0c2b4420b8002))) (q (q (w 0x220404442698b0a 0x86404f809d041e 0x27608a84cf01ca 0x27e2ac835510c1) (w 0x652072c7e90fbd 0x22a0cac483070a 0x65421d80c9072e 0x126400d870a841f)) (q (w 0xb7c3d683cb026a 0x137c04584ed074e 0x9a42b585670aba 0x6560008195033e) (w 0x32210cc0db0a7d 0x94415a819508ce 0xa24146824704a6 0x5b41e741958516)))) (q (q (q (w 0x15d42c0826b874e 0x9aa136c5870b0a 0x15442a785410a96 0x6ec13683990e82) (w 0xaf421d80c9037a 0xa34144828b032a 0x421b84450416 0xe2403a4195841e)) (q (w 0x10ec06481b904da 0x94412682bb088a 0x6f4258426b8572 0xe643a0843b0192) (w 0xae415d825304d6 0x82c000820f032a 0xc7c1184195886e 0x3841588406841f))) (q (q (w 0x15cc064884307c6 0xa2414583430876 0x16c42f9844507fa 0x7841bc40e18c76) (w 0xd0c2c780d10e72 0x93412982510ae6 0x18ec1d380e10572 0x10dc0ca85f30c66)) (q (w 0x302070c20b0002 0x94415a85af031e 0x15c3f340c1849a 0x165c2f280c1057a) (w 0x17a410580e10bda 0x10c202bc3fb0002 0xae415d83ed0392 0x10640fd8490831f))))) (q (q (q (q (w 0xad406d85af0a8e 0xfb4123824d04a2 0x6560c785970bca 0x6543f3846f0dd9) (w 0xabc2788323003e 0x63c14380570bd6 0x38410585e90bda 0x3042b440578002)) (q (w 0x94c2b685670aba 0xa6c07e8182831f 0x3020cac5850307 0x60c13785750b02) (w 0x63e1fd818f032a 0x15a41cc805b0115 0x195c428405b8b0a 0x1b2404e419584de))) (q (q (w 0x169430d856d07c2 0xd543ea849d10fa 0xe64260809908de 0xa34143805b032a) (w 0x16e15e828b0512 0x656137813d0431 0xe6407e87090131 0xa340c7805b032a)) (q (w 0x1d410d87c480b7 0x264175812c8133 0x7240df81c30a7a 0x94c126856d0ace) (w 0x72410c418f84a2 0x7840ba42198b12 0x68c0c3803b002a 0x1c043e28739020e)))) (q (q (q (w 0x60c10c417580ea 0xae415d818f02ea 0x38410583fb00b6 0xb5a02dc0570002) (w 0x104c20b84c5006a 0x16bc04581150732 0x159c2ae8569025a 0x4d2096c56b0ada)) (q (w 0x7c29f84ed03f6 0x13c406d84df0e1a 0x161c2ba8581074e 0x4b4123826f0d0e) (w 0xa1c1298251056a 0x94415a812d1036 0xa24146828704a6 0x7c3de412d8516))) (q (q (w 0xe9c26f83cb0307 0xf6432b81c709e2 0x1a1c2c385750b02 0x71404e418f84de) (w 0x15b417586c90aa6 0x153a0e2c5a50c36 0x71409e825b05d6 0xa34072818f0732)) (q (w 0x4b415e828b0512 0x39440d819481cb 0x1c32072c28d025a 0x5a40df84df0306) (w 0x15742b483a709e2 0x4b62b5856d0ace 0x13409284f10c25 0x78406481b50186)))))) (q (q (q (q (q (w 0x1a44083816300a2 0x1d43e2873902ea 0x944126821901a2 0x206c15d81b70572) (w 0x9341298251025a 0x39415c82bb043e 0x384105805700b6 0x4f404f40578002)) (q (w 0x18cc1fe80c1061e 0xfec32085b10c4e 0x15640ff80c480b7 0x94c0e481750ae6) (w 0xfec02d82b90576 0x19042f980010416 0x4d202dc0e100ae 0x133c276817d0e06))) (q (q (w 0x189c123825109be 0xa2c144801f0b62 0xb9404a409f8be6 0xc3c3ea836b0676) (w 0x17cc144809f057a 0x1c3427885b10c4e 0x1904319863b074e 0x9440e18490813f)) (q (w 0xaec10f87fb049a 0x7c200809f0572 0x18ec1d384f10e1a 0x189c2d8864100b6) (w 0x82c00080570c66 0x92c04e401f81c2 0xa4412a405782a2 0x19c2c6821d01a2)))) (q (q (q (w 0x67c02b85710686 0xae40a8816901d6 0x18e41478773074e 0x188c2d686310be2) (w 0x111400f84ad0002 0x10742714057886e 0x78c1fe84fb0966 0xfb412382510686)) (q (w 0x16e2cb85e5095a 0x3ec20d83010105 0x1bcc24e829d0666 0x1174040805b0572) (w 0x17ac157845b0e56 0x16e23885970bd2 0x113c1cd83d70e65 0x6dc1be84b30826))) (q (q (w 0xa3c23887730d5a 0x421b805700b6 0xaac4284057803e 0xb7202dc63f0be2) (w 0xc0423b809507b6 0xe9c3658753021a 0xae40a8805b0c72 0x17c431f828f0ee6)) (q (w 0x16e31185ad0c62 0x45401ac0350115 0x1cac128841f0842 0x19341ec849d0a72) (w 0x17942cb85e90bda 0xd424d406788e2 0x18b42cf8447022a 0x108a01ac18d0776))))) (q (q (q (q (w 0x45c04540958b4a 0xf64326864b0672 0x9340a88035012a 0x63435683090572) (w 0x16c238828f0966 0xcd400740358ee6 0x18b41d3845b054a 0xc240c68035082a)) (q (w 0x1ab40a8824d0966 0xa3c23887730572 0x402b805b00ce 0x75c026400f803e) (w 0x7e079827300f2 0xe1418f873b0115 0x17cc00085e90462 0x1eec3f98630806b))) (q (q (w 0x18fc17587b8809b 0x1634179808b009a 0x1360688647018e 0x1daa02bc7f304d1) (w 0x16e06585790162 0xddc17980570f75 0xc7c0458537070a 0x34406680010462)) (q (w 0xc7c29b808a80af 0xd0c1c3857306ea 0x13406880570b1e 0x15e00080cd006a) (w 0x16242ad80db0591 0x3f4388406781a2 0x14dc033831105d6 0x334118831f0116)))) (q (q (q (w 0x40668035009a 0x3c4025404d80ae 0xbcc04580578856 0x16c42c7838706ee) (w 0xd4068804d0c66 0xd6066800f0002 0x1eea026c30d0e79 0x36c02c40678e06)) (q (w 0x53c0e640958ae2 0x276079813d00a6 0x27e2b480db0a9d 0x27a060c05301ad) (w 0x167c2eb80a1013a 0x27607a80f30c26 0x31e397873b013d 0x11c0c887430aa5))) (q (q (w 0x27c18f834b0dea 0xec4051872f018e 0xec42408095070a 0x22c05180f506a2) (w 0x15ca023c0f300ce 0x213c04580a306fe 0x402380f301ea 0x1732023c035001e)) (q (w 0x10fc2ef4067887e 0x30406d8544812b 0x1c6405485d30b26 0x19c04a808b0fda) (w 0x11c07980f5002a 0x10fc2f04067806a 0xd402380f300ce 0x177c28882b8806b))))))) (q (q (q (q (q (q (w 0x25c1898196808f 0x10403b80af06ee 0x33402b804b05e6 0x179400780350116) (w 0x19e00085e90b2e 0x4a404b87710719 0x151a02ec72b00ba 0x16bc037809586fe)) (q (w 0x32421d85ed082a 0x2a41a885eb00ba 0x3d400a808b0fd6 0x179401a806701e6) (w 0x42f485f10b2e 0xbfc0208086802b 0x15a033c0af062e 0x16341c3837705e6))) (q (q (w 0x22c06685ad0c62 0x12c134405781a2 0x12ca043c2d100df 0x110a060c3bd0776) (w 0x8f40a880870cb6 0xe1c01140878572 0xb4402584ff0c5a 0x133c0c282ce8047)) (q (w 0x8dc0be813b03da 0x8c04d80af0472 0x1164064843b010e 0x1dcc0a880d105a2) (w 0xae4129824d047a 0x22c02b828f0182 0xd400a800f0002 0x61c06081e48047)))) (q (q (q (w 0x9d40a880a9040a 0x1dcc15c80f304e6 0x5414780230116 0x8e01a800f043a) (w 0x177c02bc0b10095 0x8c04585ad0c62 0xb62043c00f0002 0x34402d808707f2)) (q (w 0xd401180150116 0x93403c87e080b7 0x1444139827501e6 0x544060805b008e) (w 0x5414787730572 0x3e00780350046 0x17ca00ac37d0fb9 0x8e2a3856301b6))) (q (q (w 0x5c201ac4d903d5 0x66431d404780ca 0x12ec319405b8c2e 0x18c14581f0810f) (w 0x9dc1e287fb01aa 0x1c5c25e40a98582 0x1184237831f0e7a 0x20642d840c788ba)) (q (w 0x32e083810b0b46 0x90c11f818702b9 0xa3c34584bb0d76 0x169430d864103ea) (w 0xf9206bc1dd008e 0x15e206dc14d020a 0x36c11640e18c9e 0x36e0ee87df01a6))))) (q (q (q (q (w 0x8b411582050289 0x39601c812f00c6 0xfc0c380890951 0x2b407886ab0816) (w 0x39407b40eb814e 0x1c1c41d40e581e6 0x7e40bd40f181e6 0x60406440fb8892)) (q (w 0x45e0a080c8821b 0x322096c17f0191 0x1ac06441358366 0x4ee0d880c880d7) (w 0x32209ec3b30191 0x1adc06441418866 0x53622a80c8828b 0x3220b4c5bd0191))) (q (q (w 0x67c25a41718662 0x51e0a380c882eb 0x3220bfc22f0191 0xc1c06440b7816e) (w 0x43e08780c88303 0x85a064c1f70191 0x2cc08c4183833e 0x194411680ab020e)) (q (w 0x63e133818d825e 0x102c328803b0679 0xeba01dc5970bd2 0x774145818d0b3e) (w 0xb0432b82090076 0x117201dc1bf0ff6 0x83a0c6c3bd076e 0x2c438c8353019a)))) (q (q (q (w 0x5720c8c5e905be 0xfc438c8017020a 0x7ec011415d8756 0x8e2cb85e50786) (w 0xaac01dc03b0089 0x7740c68495043a 0x65e07f82f6832b 0x158c0e481010a8d)) (q (w 0x217c1fe87810576 0xe7c1be84348203 0xea40678097053e 0x1141d587190072) (w 0x17cc2f680470202 0x8742cb85e50bd2 0x33e10e8294808f 0x63a080c85106de))) (q (q (w 0xaf432882090486 0x54c3c0418f8576 0x1ba0a9c573048a 0x10a2037c2d108f6) (w 0xa2c144814b020a 0x63415c82bd0f2a 0x764331414b83ba 0x73c19b4199851e)) (q (w 0x8fc29781f1074e 0x1c9c0be80d501b6 0x63405883ab0e32 0x644022417d83ba) (w 0xa643e74191843a 0x8fc0e18172833f 0x10c0cf82b90576 0x6442f981db0df6)))))) (q (q (q (q (q (w 0xabc2f585ed0582 0x10e08085e50bd2 0x161c17481ff0fd1 0x17e23d81f500be) (w 0x13fc12280fd0ad1 0x17c1d3814b013a 0x42c0ee818d043a 0x44316405f8202)) (q (w 0xe14063805f0023 0x10c0ee81010cde 0xfc400b817c80bf 0x32c16080450756) (w 0x35c24a805b043a 0x17c0218101001e 0x138c0ef84f68087 0x95c0c480190066))) (q (q (w 0xf743fd823f02c2 0x17b408d812f07b2 0x17a415784f30bd6 0x40410e85970bca) (w 0xec31a405b8086 0x16c0ee818d043a 0x10c31a88270086 0xad43ca403b8202)) (q (w 0x774408812f094e 0x195c41b80ba80bf 0x18b40a18687037e 0xa1c144828b00be) (w 0xec0b6881108fe 0x10c10e805b03ba 0x11e023803b895a 0x87431a819506b1)))) (q (q (q (w 0x11c01d80430202 0x5b402f808680b7 0x11c02d808783ba 0x36a01dc0430076) (w 0xeac38c80d5002e 0xea00bc3f10162 0x2a431d40438062 0x7740c680cb0556)) (q (w 0x19041068634808f 0x8e011804280b7 0xeba04ec10708fd 0x1fec11f828b0152) (w 0x12b424a82c10cae 0x31a054c1dd031a 0x34c144828b0972 0x20441cc846501aa))) (q (q (w 0x18d41c5883904ee 0x12b401181dd0152 0x27401d8001078e 0x10a000c0430202) (w 0x11c02d4023891e 0x401181dd031a 0x60808043013a 0x874224836301f5)) (q (w 0x4f4011c0010202 0x2942b1403b801e 0x241aa8369008a 0x112021c0230762) (w 0x165c10e85e900ae 0x1040cf40478002 0x11437d84030e32 0x105402383c70246))))) (q (q (q (q (w 0xca439f851f043a 0x17ac000800f092a 0x40416085970bca 0x10601d85f30bda) (w 0x90c03180a70231 0xf1409780e5047e 0x165c2f486570ff6 0x2ea023c1bf0bca)) (q (w 0x195c3fd823f053a 0x15e1e38827037e 0x87441380430be1 0x1042f681010002) (w 0x105402b80468087 0x402080430be6 0x17b408085eb0b2e 0x16042ba840e8083))) (q (q (w 0xd0c2c785870b12 0x1254020800108f6 0x10e080803b001e 0x15ac2b6855d081d) (w 0x54c14782bf0182 0x3c24a8043008f 0x40400080410076 0xec40e980088077)) (q (w 0x404000821d0046 0x163a004c00f0076 0x161c2c48581081e 0x8c1a180468047) (w 0x4004809d08f6 0x1254080803b0082 0x7541504001801e 0xaf4113818b0376)))) (q (q (q (w 0x6e432840098572 0x9c40cd403b82ce 0x10e3dd80008083 0x6341d381e70081) (w 0xed2020c24303ba 0x2ac0c78097056a 0x168c0c980450166 0x874097805f045a)) (q (w 0x1a1a023c1dd031a 0x4bc15c854f05d6 0x6443ca80430d26 0xa2c1ab82ba80af) (w 0x5c0ae81050082 0x7740c683f10162 0x8740228243047e 0x64402b8001088a))) (q (q (w 0x5e256800f092a 0x18ac134828d1021 0x15c1228017008e 0x5e080819103ba) (w 0xe14224877901f5 0x40410e83b1002e 0x5e0008439001e 0x8a2020c05307bd)) (q (w 0x4cc044814f03be 0x454267852508c6 0xae414c829d0e7e 0x2140e0868480a7) (w 0xeac19280190172 0x117423080450162 0x72a00cc041043a 0x15e15c82bd0532)))))))) (q (q (q (q (q (q (q (w 0x66202dc2430ec9 0x14a023c62b008e 0x3fc2a3865d0082 0x111415c83fd05ee) (w 0x17ac2f285970002 0x125400b85f30202 0x88400c4041801e 0xd0c1bf854701e2)) (q (w 0x165c02082450ac6 0x17a408082af0bd6 0x18ea00cc0170be6 0x5c00c8087008e) (w 0x151a00cc0430202 0xd0c07f87e900aa 0x6415c83fd05ee 0xe6a020c00f002e))) (q (q (w 0xda440983fd002a 0x8f412285630686 0x5c2f9800f0082 0x54c1a1858e802b) (w 0x33c03780448083 0x5415f8019043a 0x5400b847b0082 0x5421c8000802b)) (q (w 0x56250801e8003 0x61c0e382050131 0x1d415d82730572 0x156a00bc0d1051a) (w 0xe9c00a40198f8a 0x5c06885ab051a 0x174c16c85d70af2 0x5600085cd0b26)))) (q (q (q (w 0x5e30b80170b0d 0xc141fe84350be5 0xbc407180970462 0xe4032835b063e) (w 0x1c2c1a980cd0752 0x1fac2b180f301ee 0xb7c2a385c906fe 0x22c2cb85e5063a)) (q (w 0xae411883fc803f 0x121411d823d011e 0xf201cc4250472 0x12ac11e82b90d16) (w 0xe404d870b06aa 0x4941dc83d707ba 0xb4416f87ad0796 0x12540cb8017074e))) (q (q (w 0xe8a00bc01510a2 0x121406c823d10ae 0x1eb409284250472 0xf616f831d0aa2) (w 0x3341c982310739 0xd4c0798355063e 0xf5c01e809b0e16 0xc742a883a70796)) (q (w 0x26c078403d85be 0x1eb4092803d0072 0x5c16f831d0aa2 0x54428808b003e) (w 0xdfc4204015801e 0x5400bc7b7032e 0x26c3834015801e 0x4940cb84250aa6))))) (q (q (q (q (w 0x20fc2e487ad0186 0x2c42886350116 0x5400085db0c5a 0xdfc3f64015801e) (w 0x3440258469003f 0x164c16c85790116 0x12a01cc0010b9a 0x85201ec08b0fd6)) (q (w 0xa40114041870a 0xf4020802387fa 0xe40cb837f05a2 0x57a014c08b092a) (w 0x28c2ac853d06d2 0x152c2a8804b081e 0x8a01ec31d092a 0xb4401e8387070a))) (q (q (w 0x125401c80290616 0x3c428813d0116 0x5c0074023802a 0xe608b8234802f) (w 0x4a00bc023002d 0x15b4208836901fa 0xa405185530e5e 0x214409e808b0096)) (q (w 0x5c2d2862d001e 0xc642474013802a 0x4c0cb86c900d2 0x11341bd4015801e) (w 0x8e04e8017837e 0xc400980150716 0x122200ac0230027 0x54034838b032e)))) (q (q (q (w 0x62009c013001e 0x4a00ac6a700d2 0x3842e640198f76 0xa4a000c3430002) (w 0x25403487c506fe 0x19f41fe82bb037a 0xd0c1b4800104be 0x6009800f0032)) (q (w 0x1a9c18c81970225 0x3c1cb8069002a 0x600080190116 0x1eb2007c24d0585) (w 0x4e319863b0f66 0x191a00ac2650001 0x114200cc63103b6 0x18e431d83210d42))) (q (q (w 0x6431f40238bb2 0x5040fe86c08033 0xa60008775050a 0x201ec1e90001) (w 0x43400040418546 0x11e1c880008087 0x2025c0df0001 0x9f4000405381ba)) (q (w 0x17e13d800080ab 0x2032c27f0001 0xa04000406f8506 0x216142800080eb) (w 0x78a043c01502ed 0x5e4000408b802a 0x2560968000811f 0x204cc2790001)))))) (q (q (q (q (q (w 0xc5400040a3854e 0x2a62138000814b 0x1da2055c1410001 0xb4c00040b3802a) (w 0x2ee16a80008173 0x2060c0150351 0x5a400040c3891a 0x32e17c8000818f)) (q (w 0x2067c1710001 0x5d400040d18812 0x35625b800081a7 0x206bc1f30001) (w 0x5fc00040d986ca 0x2de05b800081b7 0x2010c0210001 0x138400040dd81ce))) (q (q (w 0x386074800081bf 0x2071c0150421 0x43c00040e58302 0x326064800081cf) (w 0x2074c84d0001 0x7bc0004027804e 0x3c600a83c08003 0x22075c01501d5)) (q (w 0x20bc2a24009802a 0xe9423040158bb6 0x3ee053807900f6 0x39c023832f049d) (w 0x16602c83aa81ff 0x17e02f837101dd 0xeac1168051026d 0x1d140ab40ef8162)))) (q (q (q (w 0xfa401041018e92 0x56c010410584ba 0x17843e9845a8217 0x1e0c318410d874a) (w 0x175c0ed85e0821f 0x2643b6814c8227 0x3dc05880148233 0x23c01380e68237)) (q (w 0x10405182fc804f 0x1c6c1f7404181b2 0x62051c385097e 0x4343dd8023043e) (w 0x1d41aa82870146 0xc7c049832d069a 0x58c02180e70d82 0xa200cc0450156))) (q (q (w 0xd0200cc01910a2 0x6400380df0086 0xcac1ba40198156 0x25407f40238702) (w 0x146c3dd873c8087 0x24e1c282310196 0xc4407e85cb0559 0x24c0e8814705b2)) (q (w 0x10c04280a50222 0x6406488510762 0x144035811a8127 0xa1c02287bb0126) (w 0x21405281110192 0x6442883b10086 0xe6c1aa834c80a3 0x24e360831f070a))))) (q (q (q (q (w 0x84a051c3ab0b89 0x28e02280a3092e 0x11405180590bbd 0x13c017807100b3) (w 0xe6c1c3838306c2 0xc7c022834d06aa 0x1d40e880050d82 0x46409a813b019e)) (q (w 0x8c04780930f76 0x21440288005008a 0x1341bb40058032 0x661c287bb097a) (w 0x1eec02c837f10cd 0x21403781d1050e 0xa1c0374005800a 0x176408985da8047))) (q (q (w 0x11a400f80f2805f 0x1400fc045019a 0x112402f817a800b 0x1141b38164809b) (w 0xdfc1cd8385005e 0x2ac360831f06d2 0x146428802902c6 0x1661aa834d0089)) (q (w 0xb7c060885b0c55 0xd4c039800b0f66 0x3cc07b80450682 0xdf408480510fd2) (w 0xa40b18385005e 0x1b0418f80590736 0x1eec00288510156 0x13400c400b803e)))) (q (q (q (w 0xa609e8851072a 0x4ec17e804f0055 0x4f404780950086 0x1e14016811e8057) (w 0xac03781470566 0x1b4023402b81a2 0xae068802b00d6 0x23c13086bf05f9)) (q (w 0x7440778014805b 0xb40378785050e 0xd84068802b0206 0xe6c1d083870706) (w 0x11401480a90f76 0x2e002800b027a 0x484377831f00b1 0x1600f80050016))) (q (q (w 0x212005c16300dd 0x5141b640158172 0xd1416580990086 0x12417d833f0986) (w 0x141c283770736 0x7e04a86c10762 0x9542ac80bf0aa1 0xe6a014c0bd06fe)) (q (w 0xd72015c36106da 0xdf423e801310b6 0xa401582cb0122 0x10417e80c50406) (w 0x724119812507d2 0xaec11e81510386 0x23c05b821d0572 0x39c19680d701d2))))))) (q (q (q (q (q (q (w 0x31c14380950d82 0xec4021801f000a 0xd04061402b90a2 0x25400f802b000e) (w 0x1e42883b1000a 0x66118851b0031 0xa42b980bf0ad5 0x94c12681c30392)) (q (w 0x6415c82bb04a2 0x3940378085050e 0x214410e800701aa 0xae2003c005016e) (w 0x36c11b40198046 0x9c17e80b904b2 0x7e0028105011e 0x6200ac0e10029))) (q (q (w 0x54042810b047a 0x1c082801f01aa 0x8ea003c7bb000a 0x39c08b80f30136) (w 0x1c02a80cd00a6 0xe42064015800a 0x19414382b9047a 0x12c0298005002a)) (q (w 0x1e9c0794019800e 0x7e08b8101047a 0x33400f804b01d1 0x1400c8007002a) (w 0x1e03080058062 0x5607b80eb01e9 0x7e1fd801980d2 0xa1c005819d0009)))) (q (q (q (w 0x8e002800b8ff6 0x18b42ed85a50031 0x661fd8023000a 0x3ec05682970065) (w 0xaf40c182b90376 0x9401d819b0012 0x6400886350f5a 0x186c2ed862d10da)) (q (w 0x1425680230b4a 0x89a004c007092a 0x7a00cc1d5047e 0x16c02b401f8b4a) (w 0x7c00886350076 0x18b4320886d0032 0x2c2d2861b0bb6 0x1c24a80050012))) (q (q (w 0x27a004c437000f 0x1abc0d280f70142 0x143f7812f0402 0x1b441dc80328017) (w 0x5407d80ad0376 0x41c00c80f70816 0x188c087819a8023 0xaf415d86af0312)) (q (w 0x21a408380110346 0x4a40d74011888a 0x77c3b880ad0066 0x198435781490456) (w 0x18c43158503048e 0x64008859f0c26 0x14256816b0016 0xaec00782b88017))))) (q (q (q (q (w 0x104c1818349050e 0x3e25684e9080e 0x660d381a10069 0x11d427d80f108b9) (w 0x7e0198003016a 0x3dc07d801d05be 0x17640b785930346 0x641e683e107a2)) (q (w 0x4742eb83a50ba6 0xe942ef85d9001e 0x1400585930bae 0xdba005c0070012) (w 0x25c131400f852a 0x13a420381310606 0xb8c1f94019835e 0x640d087ad08c6))) (q (q (w 0x1dc17a81bb0372 0x1c0c1b78069023a 0x164c2eb83a50bb2 0x12542568445001e) (w 0x1c002800b086e 0x5626c80148017 0x8e0ea8241044d 0x22409583b90229)) (q (w 0x5bc0b383a70b2a 0x1aac00a80fb015a 0x4bc01180f709b2 0x1d6a013c00500d2) (w 0x2b40aa816f011a 0x3dc20586ab01f6 0x1a4014c12f079a 0x9c2d6810f0c72)))) (q (q (q (w 0xc9a013c005088a 0xbb41f385210a1e 0x1bcc24e845f0666 0x11c40938223044a) (w 0x9240aa849c8057 0x8c0d681af0066 0xeac07d80ad0056 0x11c4315861301ee)) (q (w 0x9c318863300d2 0xb32011c445000a 0x81c35684b30612 0x1eb2013c08101c6) (w 0xbd40138131003a 0xa9422e80f701ea 0x1f4c2ec8069004f 0x4342f083a50bbe))) (q (q (w 0x8c2c985d30bae 0x2c00380050012 0xb61d580448057 0xa2007c00f0009) (w 0x1a426c8015074e 0x1400ac495088a 0x117405983be8053 0x174c0c280ed08f2)) (q (w 0x164c098800309f6 0x55404683ea8007 0x1b440d6801d05ce 0x1b6c3b8402f8f5a) (w 0x121c255823d006a 0xbc09880030112 0x3dc07a80fb05ea 0x174c2c98495088a)))))) (q (q (q (q (q (w 0xe942eb80f90bc2 0x3c21b80690bb2 0x1c002800b0056 0x2e05383728007) (w 0x59c0b781270759 0x1a40d581ad01ee 0x184c2cf8203000a 0x69400581288057)) (q (w 0x80c0158771005a 0x184c2cf80050006 0x8a005c0090c56 0x2c0048007002a) (w 0xa40084015800a 0x2c0978015095a 0x2e0028009000e 0x5bc0b380fb01d9))) (q (q (w 0x460d581ad01ee 0x125401781b901d9 0x174c2c984450406 0x4343e98026802b) (w 0x3ec17a80150bbe 0x1a407b80f50022 0x174c2c982030bc2 0x562ec83a50bae)) (q (w 0x174c10180690021 0xf42008c5d90bae 0xbd404480ed003a 0x8e07b80f501f6) (w 0x6940d1802507a1 0x440dc87710046 0xe942ec8015095a 0x2c2c985d30bae)))) (q (q (q (w 0x80c00280070012 0xe00288450006 0x142e985930789 0xcc0d740078bb6) (w 0x1a421c80068013 0xe0078003000a 0x1e12e813f0041 0x2e03482ef06dd)) (q (w 0x20fc033400f837e 0x1c0c03b80170c16 0x1404e806906de 0xa008c43d07f6) (w 0x32007c005001e 0x6070800107aa 0x8dc1e9803d09b9 0x65c3b3823d0042))) (q (q (w 0x1407b83f50136 0x1c00085a50c36 0x8f435281588003 0x222003c0e10176) (w 0x182c05786c1006e 0x13e404586a3063e 0x190439587710ea2 0x26c0668077000e)) (q (w 0x18fc0f580f70e06 0x186c002821d0002 0x9c22d40018b4a 0x1a4000884a800f) (w 0x440028003001e 0xba006c4390003 0xe9c17a80190342 0x22007c4d900ee))))) (q (q (q (q (w 0x6ec3a884e70272 0xdd41af80d28013 0x1421b84a50736 0x182416f80668023) (w 0x13641b7870300ee 0x13a200ac00500d2 0x11740d082b9095e 0x8411d823d03a2)) (q (w 0x3c17a802f024a 0x13640088015074e 0x26c06680770372 0x12541b787030016) (w 0x14222843700d2 0x2e0008003001a 0x1fc40d783ff08b9 0x13e400e801b0116))) (q (q (w 0x6ba004c7510012 0x13640044011810e 0x1f4351400980d2 0x3dc031805d00fe) (w 0x1ec22f401581e6 0x10dc000401780f2 0x7ac0dc800e8037 0xdbc31186390c62)) (q (w 0x3e03484d90e06 0x8c41c286cd097d 0x1438180cd0906 0x4c171801e803b) (w 0xbd400c81a10f5a 0x7ac1d381b90376 0x7431986270c76 0x1c0c26c8077001e)))) (q (q (q (w 0x111410e806906de 0x4001801b000a 0x20a007c00b001a 0xc9c16383350846) (w 0x141c27c808b0d46 0x6e40dd87710ea2 0x4e39584d903d6 0x1d4407684eb0021)) (q (w 0x4626c81eb0372 0x11741a583c90935 0x4c0d7808b0d46 0x443a8803f09f2) (w 0x5c39580f503d6 0x2cc15c4011802a 0x11e414c84fd08ba 0xbc09880ed0112))) (q (q (w 0x43c0f582f50372 0x136431186390c62 0xdbc381807700d2 0x18ac00481ea8027) (w 0x1dc03484d90c26 0x1a004c36f0e06 0x11c426c8011074e 0xbd409880e2800f)) (q (w 0xedc30b818d0da2 0x1cac00480070772 0x136403b801308e2 0x10dc034836f0e06) (w 0x14005800d001e 0x42228003043a 0x26c06680dc8003 0x4002836f01ea))))))))) (q (w 0x12000c00500d2 0x43f6800386de 0xb6c0588002800f 0x114003837f000a) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h64 h79 h95 h96 h97 h103 h107 h109 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u109 Z2411 109) 112) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2553309 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1287,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4101⟩,⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),Z2992,(R u1 Z426 1)⟩,⟨(R u112 Z821 112),(R u34 Z1910 34),Z3602,(R u112 Z821 112)⟩,⟨Z1064,(R u112 (R u109 Z2356 109) 112),Z3953,Z1064⟩⟩,⟨⟨(R u65 Z116 65),Z1344,Z2768,Z4148⟩,⟨(R u15 Z518 15),Z1525,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z518 15)⟩,⟨(R u82 Z914 82),Z2067,Z3793,(R u82 Z914 82)⟩,⟨Z1130,(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z4006,Z1130⟩⟩,⟨⟨(R u1 Z212 1),Z1398,(R u127 (R u119 Z2850 119) 127),Z4164⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),(R (R Z590 u16 16) u140 140)⟩,⟨Z960,(R u98 Z2148 98),Z3898,Z960⟩,⟨(R u32 Z1196 32),(R u98 (R u82 Z2583 82) 98),Z4028,(R u32 Z1196 32)⟩⟩,⟨⟨(R u39 Z316 39),Z1436,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u39 Z316 39)⟩,⟨(R Z665 u79 79),(R u39 Z1764 39),Z3489,(R Z665 u79 79)⟩,⟨Z1021,(R u112 Z2262 112),Z3923,Z1021⟩,⟨Z1254,Z2656,Z4049,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1299 18),(R u119 Z2729 119),(R Z4119 u107 107)⟩,⟨(R u65 Z443 65),(R u32 Z1501 32),Z3003,(R u65 Z443 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3639,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),(R u109 Z2362 109),Z3957,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2787,Z4152⟩,⟨(R u15 Z525 15),Z1535,(R (R Z3120 u123 123) u128 128),(R u15 Z525 15)⟩,⟨Z924,(R Z2089 u45 45),Z3813,Z924⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2511,Z4011,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1403,(R u40 Z2875 40),(R u65 Z239 65)⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z3318,Z616⟩,⟨Z970,(R u98 Z2160 98),(R Z3907 u107 107),Z970⟩,⟨(R u32 Z1202 32),Z2598,Z4032,(R u32 Z1202 32)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1453,(R (R Z2960 u123 123) u125 125),(R u39 (R u15 Z320 15) 39)⟩,⟨Z713,(R u40 (R u34 Z1810 34) 40),Z3496,Z713⟩,⟨Z1032,(R u112 Z2268 112),Z3934,Z1032⟩,⟨Z1262,Z2671,Z4059,Z1262⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1319 82),(R Z2751 u125 125),(R Z4123 u107 107)⟩,⟨(R u65 Z450 65),Z1506,Z3016,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z3703,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),(R u112 Z2367 112),Z3981,(R u82 Z1107 82)⟩⟩,⟨⟨Z184,Z1381,Z2799,Z4156⟩,⟨(R u15 Z531 15),(R Z1548 u96 96),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u15 Z531 15)⟩,⟨Z936,(R (R Z2114 u97 97) u107 107),Z3847,Z936⟩,⟨(R u119 Z1159 119),(R Z2537 u97 97),Z4015,(R u119 Z1159 119)⟩⟩,⟨⟨Z300,(R u32 Z1412 32),Z2912,Z300⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),Z3324,(R u15 Z621 15)⟩,⟨(R u18 Z981 18),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3913,(R u18 Z981 18)⟩,⟨Z1235,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4039 u107 107),Z1235⟩⟩,⟨⟨(R Z402 u104 104),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2966,(R Z402 u104 104)⟩,⟨(R u15 Z735 15),(R u98 Z1840 98),Z3517,(R u15 Z735 15)⟩,⟨Z1043,(R u109 Z2309 109),Z3938,Z1043⟩,⟨Z1273,Z2682,Z4063,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1331 82),Z2757,Z4144⟩,⟨(R Z510 u66 66),(R u32 Z1513 32),Z3091,(R Z510 u66 66)⟩,⟨(R u82 Z907 82),(R u40 (R u39 Z2014 39) 40),Z3756,(R u82 Z907 82)⟩,⟨(R u82 Z1119 82),(R u112 Z2371 112),(R Z3995 u107 107),(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2837 119) 127),Z4160⟩,⟨Z546,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z3221,Z546⟩,⟨Z941,(R u34 Z2128 34),Z3866,Z941⟩,⟨(R u32 Z1184 32),(R u34 (R u18 Z2557 18) 34),Z4020,(R u32 Z1184 32)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1424,Z2932,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u109 Z651 109),Z1746,Z3424,(R u109 Z651 109)⟩,⟨(R u82 Z998 82),Z2231,Z3917,(R u82 Z998 82)⟩,⟨Z1245,Z2652,Z4045,Z1245⟩⟩,⟨⟨(R u1 Z420 1),Z1478,Z2972,(R u1 Z420 1)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u109 Z1887 109),Z3553,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1051,(R (R u109 Z2327 109) u125 125),Z3944,Z1051⟩,⟨Z1282,Z2696,Z4093,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1288,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4116 u107 107)⟩,⟨(R u65 Z434 65),(R (R Z1497 u95 95) u125 125),Z2994,(R u65 Z434 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1911 34),Z3613,(R (R Z824 u79 79) u96 96)⟩,⟨Z1072,(R u112 (R u109 Z2357 109) 112),Z3954,Z1072⟩⟩,⟨⟨(R u65 Z125 65),Z1349,Z2776,Z4149⟩,⟨(R u15 Z519 15),Z1532,Z3111,(R u15 Z519 15)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2074,Z3799,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1132,(R (R u112 (R Z2487 u104 104) 112) u128 128),Z4007,Z1132⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1399 32),(R u119 (R Z2855 u103 103) 119),Z4165⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),Z612⟩,⟨Z961,(R u98 Z2151 98),Z3900,Z961⟩,⟨(R u32 Z1197 32),(R u98 (R u82 Z2586 82) 98),Z4029,(R u32 Z1197 32)⟩⟩,⟨⟨(R u15 Z317 15),Z1440,Z2947,(R u15 Z317 15)⟩,⟨Z671,(R u39 Z1765 39),Z3491,Z671⟩,⟨Z1023,Z2265,Z3924,Z1023⟩,⟨Z1256,Z2664,(R Z4054 u107 107),Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),(R u119 Z2730 119),(R Z4120 u107 107)⟩,⟨(R u65 Z446 65),(R u32 Z1502 32),Z3004,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z3641,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1087 18),(R u109 Z2363 109),Z3958,(R u18 Z1087 18)⟩⟩,⟨⟨Z173,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2788,Z4153⟩,⟨Z528,Z1545,(R (R Z3122 u123 123) u128 128),Z528⟩,⟨Z926,(R u109 Z2096 109),Z3817,Z926⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2512,Z4012,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z288,(R u32 Z1406 32),(R (R (R Z2881 u55 55) u64 64) u184 184),Z288⟩,⟨Z617,(R u98 Z1735 98),Z3319,Z617⟩,⟨(R u18 Z971 18),Z2174,Z3910,(R u18 Z971 18)⟩,⟨Z1205,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4033,Z1205⟩⟩,⟨⟨Z329,Z1455,(R (R Z2961 u123 123) u125 125),Z329⟩,⟨Z719,(R u40 (R u34 Z1811 34) 40),Z3498,Z719⟩,⟨Z1037,Z2269,Z3935,Z1037⟩,⟨Z1264,Z2673,Z4060,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1323 82),Z2753,Z4141⟩,⟨(R u65 Z452 65),Z1507,Z3017,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u39 Z1959 39) 40),Z3704,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1109 82),(R u112 Z2368 112),Z3983,(R u82 Z1109 82)⟩⟩,⟨⟨Z185,(R Z1388 u95 95),Z2802,Z4157⟩,⟨Z532,(R Z1552 u96 96),(R (R (R Z3199 u61 61) u64 64) u190 190),Z532⟩,⟨Z937,(R u34 Z2119 34),Z3848,Z937⟩,⟨(R u119 Z1171 119),(R Z2539 u97 97),Z4016,(R u119 Z1171 119)⟩⟩,⟨⟨(R u15 Z302 15),(R u32 Z1413 32),Z2920,(R u15 Z302 15)⟩,⟨(R u15 Z630 15),(R u98 Z1740 98),Z3325,(R u15 Z630 15)⟩,⟨(R u18 Z982 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3914,(R u18 Z982 18)⟩,⟨Z1236,(R u119 Z2627 119),Z4042,Z1236⟩⟩,⟨⟨Z406,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2968,Z406⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1852,Z3521,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1044,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3939,Z1044⟩,⟨Z1274,Z2690,Z4064,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1332 82),Z2761,Z4145⟩,⟨Z512,(R u32 Z1514 32),(R (R (R Z3092 u59 59) u64 64) u188 188),Z512⟩,⟨(R u82 Z909 82),(R u40 (R u39 Z2017 39) 40),Z3765,(R u82 Z909 82)⟩,⟨(R u82 Z1120 82),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),(R Z3996 u107 107),(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2841 119) 127),Z4161⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z3223,(R (R Z560 u79 79) u107 107)⟩,⟨Z948,(R u34 Z2131 34),Z3868,Z948⟩,⟨(R u32 Z1187 32),(R u34 (R u18 Z2560 18) 34),(R Z4023 u107 107),(R u32 Z1187 32)⟩⟩,⟨⟨(R u39 Z310 39),Z1428,(R (R (R Z2933 u59 59) u61 61) u185 185),(R u39 Z310 39)⟩,⟨(R u109 Z654 109),(R u39 Z1751 39),Z3445,(R u109 Z654 109)⟩,⟨(R u82 Z1000 82),Z2232,Z3918,(R u82 Z1000 82)⟩,⟨Z1247,Z2653,Z4046,Z1247⟩⟩,⟨⟨(R u1 Z421 1),Z1479,Z2977,(R u1 Z421 1)⟩,⟨Z814,(R (R Z1901 u97 97) u103 103),Z3559,Z814⟩,⟨Z1057,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3945,Z1057⟩,⟨Z1283,Z2700,Z4095,Z1283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4117 u107 107)⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),Z2995,(R u65 Z440 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u34 Z1916 34) 40),Z3632,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,(R u112 (R u109 Z2358 109) 112),Z3955,Z1076⟩⟩,⟨⟨(R u65 Z126 65),Z1355,Z2778,Z4150⟩,⟨Z522,Z1533,(R (R Z3118 u123 123) u128 128),Z522⟩,⟨Z917,Z2080,Z3800,Z917⟩,⟨Z1135,Z2488,Z4009,Z1135⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1400 32),Z2859,Z4166⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R Z3229 u128 128),Z613⟩,⟨Z966,(R u98 Z2154 98),Z3901,Z966⟩,⟨(R u32 Z1199 32),(R u98 (R u82 Z2587 82) 98),Z4030,(R u32 Z1199 32)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1447,Z2948,(R u39 (R u15 Z318 15) 39)⟩,⟨Z700,(R u34 Z1801 34),Z3493,Z700⟩,⟨Z1025,(R u112 Z2266 112),(R Z3929 u107 107),Z1025⟩,⟨Z1259,Z2665,Z4057,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1305 18),Z2736,(R Z4121 u107 107)⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),Z3013,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z3665,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1089 18),(R u109 Z2364 109),Z3959,(R u18 Z1089 18)⟩⟩,⟨⟨Z174,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2793,Z4154⟩,⟨(R u15 Z529 15),Z1546,Z3177,(R u15 Z529 15)⟩,⟨Z934,(R u109 Z2097 109),Z3823,Z934⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2513,Z4013,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1407 32),(R u119 Z2889 119),(R Z296 u66 66)⟩,⟨Z618,(R u98 Z1736 98),Z3321,Z618⟩,⟨(R u18 Z972 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3911,(R u18 Z972 18)⟩,⟨Z1224,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4034,Z1224⟩⟩,⟨⟨Z332,Z1464,(R (R Z2964 u123 123) u125 125),Z332⟩,⟨Z720,(R u34 Z1813 34),Z3500,Z720⟩,⟨Z1038,(R Z2273 u107 107),Z3936,Z1038⟩,⟨Z1265,Z2678,Z4061,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1325 82),Z2755,Z4142⟩,⟨Z455,Z1509,Z3071,Z455⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u39 Z1962 39) 40),Z3706,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1113 82),(R u112 Z2369 112),Z3984,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1389 u95 95) u123 123),Z2804,Z4158⟩,⟨Z536,(R u32 Z1617 32),(R (R (R Z3200 u61 61) u64 64) u190 190),Z536⟩,⟨Z938,(R u34 Z2122 34),Z3849,Z938⟩,⟨(R Z1176 u95 95),Z2541,Z4017,(R Z1176 u95 95)⟩⟩,⟨⟨(R u15 Z305 15),Z1418,Z2921,(R u15 Z305 15)⟩,⟨(R u15 Z632 15),(R u98 Z1742 98),Z3327,(R u15 Z632 15)⟩,⟨(R u18 Z983 18),Z2223,Z3915,(R u18 Z983 18)⟩,⟨Z1239,(R Z2644 u123 123),Z4043,Z1239⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2969,(R u1 Z411 1)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R Z1877 u45 45),Z3524,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1046,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3941,Z1046⟩,⟨Z1277,Z2691,(R Z4081 u107 107),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1341,Z2762,Z4146⟩,⟨(R u15 Z513 15),(R u32 Z1515 32),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u15 Z513 15)⟩,⟨(R u82 Z910 82),(R u40 (R u39 Z2021 39) 40),Z3773,(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z4002,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1394,(R u127 (R u119 Z2843 119) 127),Z4162⟩,⟨Z565,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z3224 u125 125) u128 128),Z565⟩,⟨Z951,(R u34 Z2134 34),Z3895,Z951⟩,⟨(R u32 Z1190 32),(R u34 (R u18 Z2561 18) 34),Z4026,(R u32 Z1190 32)⟩⟩,⟨⟨(R u15 Z314 15),Z1429,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u15 Z314 15)⟩,⟨(R u109 Z663 109),(R u39 Z1752 39),Z3447,(R u109 Z663 109)⟩,⟨(R u82 Z1009 82),Z2233,Z3920,(R u82 Z1009 82)⟩,⟨Z1248,Z2654,Z4047,Z1248⟩⟩,⟨⟨(R u1 Z423 1),Z1490,Z2989,(R u1 Z423 1)⟩,⟨(R u112 Z816 112),Z1905,Z3560,(R u112 Z816 112)⟩,⟨Z1058,Z2329,Z3947,Z1058⟩,⟨Z1285,Z2707,Z4097,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4118 u107 107)⟩,⟨(R u65 Z441 65),Z1500,Z2998,(R u65 Z441 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1917 34) 40),Z3635,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),(R u112 (R u109 Z2359 109) 112),Z3956,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2779,Z4151⟩,⟨(R u15 Z524 15),Z1534,(R (R Z3119 u123 123) u128 128),(R u15 Z524 15)⟩,⟨Z922,(R Z2086 u45 45),Z3810,Z922⟩,⟨Z1141,Z2499,Z4010,Z1141⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1401 32),Z2872,Z4167⟩,⟨Z614,(R u34 Z1723 34),Z3317,Z614⟩,⟨Z967,(R u98 Z2157 98),Z3902,Z967⟩,⟨(R u32 Z1200 32),Z2594,Z4031,(R u32 Z1200 32)⟩⟩,⟨⟨(R u39 Z319 39),Z1452,(R (R Z2959 u123 123) u125 125),(R u39 Z319 39)⟩,⟨Z701,(R u34 Z1802 34),Z3495,Z701⟩,⟨Z1027,(R u112 Z2267 112),Z3932,Z1027⟩,⟨Z1260,Z2670,Z4058,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1316 82),Z2745,(R Z4122 u107 107)⟩,⟨(R u65 Z449 65),(R u32 Z1504 32),Z3015,(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z3697,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1094 18),(R u109 Z2365 109),Z3960,(R u18 Z1094 18)⟩⟩,⟨⟨Z177,Z1370,Z2794,Z4155⟩,⟨(R u15 Z530 15),(R Z1547 u96 96),Z3195,(R u15 Z530 15)⟩,⟨Z935,(R u109 Z2109 109),Z3842,Z935⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2525,Z4014,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1411 32),(R (R Z2911 u104 104) u128 128),(R Z298 u66 66)⟩,⟨(R u15 Z619 15),(R u98 Z1737 98),Z3323,(R u15 Z619 15)⟩,⟨(R u18 Z974 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3912,(R u18 Z974 18)⟩,⟨Z1227,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4036,Z1227⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z1468 u31 31) u157 157),Z2965,(R u40 Z363 40)⟩,⟨Z722,(R u98 Z1839 98),Z3505,Z722⟩,⟨Z1039,(R u109 Z2307 109),Z3937,Z1039⟩,⟨Z1268,Z2681,Z4062,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1329 82),Z2756,Z4143⟩,⟨Z486,(R u32 Z1512 32),Z3087,Z486⟩,⟨(R u82 Z906 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3749,(R u82 Z906 82)⟩,⟨(R u82 Z1115 82),(R u112 Z2370 112),Z3985,(R u82 Z1115 82)⟩⟩,⟨⟨Z194,(R (R Z1390 u95 95) u123 123),(R u127 (R u119 Z2834 119) 127),Z4159⟩,⟨Z541,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z3201 u61 61) u64 64) u190 190),Z541⟩,⟨Z940,(R u34 Z2125 34),Z3854,Z940⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),Z4018,Z1182⟩⟩,⟨⟨(R u15 Z308 15),Z1423,Z2922,(R u15 Z308 15)⟩,⟨(R Z643 u45 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3328,(R Z643 u45 45)⟩,⟨(R u18 Z985 18),Z2226,Z3916,(R u18 Z985 18)⟩,⟨Z1242,Z2647,Z4044,Z1242⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2971,(R u1 Z417 1)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u109 Z1886 109),Z3546,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1048,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3943,Z1048⟩,⟨Z1280,Z2693,Z4091,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1343,Z2767,Z4147⟩,⟨(R u15 Z517 15),(R u32 Z1516 32),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u15 Z517 15)⟩,⟨(R u82 Z912 82),Z2064,Z3774,(R u82 Z912 82)⟩,⟨Z1129,(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z4005,Z1129⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1395 32),(R u127 (R u119 Z2847 119) 127),Z4163⟩,⟨(R (R Z588 u16 16) u140 140),(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),(R (R Z588 u16 16) u140 140)⟩,⟨Z952,(R u98 Z2145 98),Z3896,Z952⟩,⟨(R u32 Z1191 32),(R u98 (R u82 Z2577 82) 98),Z4027,(R u32 Z1191 32)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1430,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u109 Z664 109),(R u39 Z1763 39),Z3488,(R u109 Z664 109)⟩,⟨(R u82 Z1011 82),(R u112 Z2261 112),Z3922,(R u82 Z1011 82)⟩,⟨Z1251,Z2655,Z4048,Z1251⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2991,(R u1 Z424 1)⟩,⟨(R u112 Z818 112),(R u40 (R u34 Z1906 34) 40),Z3582,(R u112 Z818 112)⟩,⟨Z1063,(R (R Z2351 u45 45) u48 48),(R Z3950 u107 107),Z1063⟩,⟨Z1286,Z2719,Z4099,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
