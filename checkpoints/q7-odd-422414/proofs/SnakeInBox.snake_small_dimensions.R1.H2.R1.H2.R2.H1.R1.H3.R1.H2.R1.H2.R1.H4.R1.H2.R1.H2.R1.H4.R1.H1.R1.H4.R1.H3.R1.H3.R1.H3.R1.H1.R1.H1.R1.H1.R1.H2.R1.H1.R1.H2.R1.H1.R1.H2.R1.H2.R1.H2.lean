import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2520326 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32438747488267) (lf 43985767317518) (lf 16712007896)) (node (lf 112711552868493) (lf 3288702993) (lf 136904298930377) (lf 3293509)) (node (lf 12282175639) (lf 991287) (lf 860261) (lf 126454307012636)) (node (lf 6509830173) (lf 1876169) (lf 110016824881924623630630956) (lf 827459))) (node (node (lf 9597689991) (lf 6862972516324592599178) (lf 62128917192721) (lf 139104664527069)) (node (lf 11745222791) (lf 1080961228892078224) (lf 1810525) (lf 3342701)) (node (lf 118757524684948) (lf 32438948806682) (lf 1044962122311188646) (lf 1876003)) (node (lf 1384611) (lf 5973286983) (lf 9298240007367613317292) (lf 15369764960))) (node (node (lf 110511187435657) (lf 11611234445) (lf 7852499029) (lf 3326211)) (node (lf 936845489248239752) (lf 837768498751226002) (lf 139103322218709) (lf 15369109520)) (node (lf 837755303000948874) (lf 8389107771) (lf 132506789404841) (lf 11677581358)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 1085497268139327664) (lf 128658296356966))) (node (node (lf 10403045515) (lf 25841342136334) (lf 5973385241) (lf 3326245)) (node (lf 117108525703317) (lf 1499191) (lf 53332488683600) (lf 15369175064)) (node (lf 8117414155484147122316) (lf 1135011022429913244) (lf 58830449360938) (lf 128655075131446)) (node (lf 335911) (lf 3984911095072614334476) (lf 139104933028021) (lf 335911)))) (node (node (node (lf 1204363) (lf 90067113590792198824411146) (lf 53331750412365) (lf 16846250171)) (node (lf 1171471) (lf 7583703057) (lf 1117015867454554312) (lf 3162443)) (node (lf 819738705199775878) (lf 335897) (lf 1908965) (lf 138548935098396)) (node (lf 6509830161) (lf 125358554317000) (lf 139104396091627) (lf 16107044931))) (node (node (lf 11208351879) (lf 8633913991695749628042) (lf 132506252353737) (lf 1139548161054703804)) (node (lf 1771031555610981269512) (lf 3959857203) (lf 6510321693) (lf 3252619)) (node (lf 1946378259) (lf 103916399583387) (lf 1908841) (lf 15436374118)) (node (lf 1482921) (lf 7047159881) (lf 62129454063665) (lf 136354475212896))) (node (node (lf 1138699) (lf 15906250925) (lf 14564368533) (lf 3326223)) (node (lf 3422773267) (lf 7852171315) (lf 139103322218653) (lf 136349106503696)) (node (lf 2213753419977885646860) (lf 4094009373) (lf 136905372803241) (lf 126455514972206)) (node (lf 127005338443943) (lf 7181262859) (lf 950322) (lf 131957099724906))) (node (node (lf 13624369291) (lf 96218744414351) (lf 8120901705) (lf 3162411)) (node (lf 954862087519248530) (lf 30239992635415) (lf 123710025212113) (lf 136349643374616)) (node (lf 14966513807) (lf 499745) (lf 138004481728683) (lf 12482797626)) (node (lf 860201) (lf 13758980237) (lf 1117027413064843444) (lf 860201)))) (node (node (node (lf 1105927) (lf 96218878664843) (lf 44535523123217) (lf 68727329235005)) (node (lf 43433863536647) (lf 132503030849705) (lf 1117015867454455960) (lf 3309923)) (node (lf 1677910025) (lf 1531963) (lf 57731273252903) (lf 12215148598)) (node (lf 417827) (lf 6912860231) (lf 139104127639725) (lf 827470))) (node (node (lf 13356032135) (lf 3020251149) (lf 1080987069898653896) (lf 1139544861982818492)) (node (lf 114908697059465) (lf 3959840787) (lf 6241755165) (lf 85771570872336)) (node (lf 10404224881745549475850) (lf 1126003273486450858) (lf 66527500755017) (lf 16107462768)) (node (lf 1876149) (lf 15638012103) (lf 62129386946608) (lf 15704342629))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 5973270551) (lf 3326231)) (node (lf 10403111059) (lf 7852236853) (lf 1008927826794610844) (lf 10939990040)) (node (lf 103914386186389) (lf 139100906021045) (lf 9150666052578913616040) (lf 138550143057966)) (node (lf 127005875364007) (lf 1679437) (lf 8121131093) (lf 138554572243056))) (node (node (lf 24740957921293) (lf 96218677297294) (lf 53332287332377) (lf 3211577)) (node (lf 1677910023) (lf 12282380454) (lf 123709958062288) (lf 95667980976156)) (node (lf 14899429518) (lf 581699) (lf 1126029664986939562) (lf 15369453626)) (node (lf 11879653513) (lf 15906611405) (lf 8121131113) (lf 11879653513)))) (node (node (node (lf 4764852231) (lf 102816082649227) (lf 62128917192781) (lf 68727262117948)) (node (lf 9731956871) (lf 797232803100295312) (lf 6174621722) (lf 3309929)) (node (lf 119307280507029) (lf 32439015923739) (lf 56631426072614) (lf 639011)) (node (lf 1466531) (lf 98531217785703672605851654) (lf 139104127393965) (lf 16107044942))) (node (node (lf 92918464454791) (lf 7315267629) (lf 1744981) (lf 3187075)) (node (lf 936828446616682632) (lf 102816485367955) (lf 68725987057741) (lf 102264245534736)) (node (lf 102814874558611) (lf 1548349) (lf 108807751456828358694338600) (lf 16912769148)) (node (lf 56628003282983) (lf 14027399305) (lf 132506990739664) (lf 16643981413))) (node (node (lf 9597722763) (lf 25841409253391) (lf 573462) (lf 3195173)) (node (lf 86321931657363) (lf 12685058197) (lf 53332555800657) (lf 10201096216)) (node (lf 846763051944411276) (lf 139100905971869) (lf 58830516477995) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 68727597867093) (lf 8486285992611741450374))) (node (node (lf 95118293049483) (lf 62125695688745) (lf 103972048137830297449857048) (lf 3178821)) (node (lf 10256632912558071889926) (lf 100617260679318) (lf 106993846205060452603936802) (lf 10469621788)) (node (lf 2214830105) (lf 630857) (lf 62129722712141) (lf 136351925076026)) (node (lf 1400875) (lf 44535523139599) (lf 136905641238745) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 58827831894059) (lf 43985767284750) (lf 136905574121688)) (node (lf 112711552966797) (lf 7583703085) (lf 123709622395033) (lf 3342661)) (node (lf 100615582834823) (lf 8120623129) (lf 893029) (lf 128653330300956)) (node (lf 2214797329) (lf 1745101) (lf 110016382146554406048989228) (lf 1876035))) (node (node (lf 11208302727) (lf 8633913991695816810658) (lf 132506252353741) (lf 139104664527037)) (node (lf 783705509597364358) (lf 1466419) (lf 6510321749) (lf 3285391)) (node (lf 118757524684936) (lf 103916399648939) (lf 1044962122311188646) (lf 1335397)) (node (lf 1417379) (lf 7047028807) (lf 1974385) (lf 126458870415456))) (node (node (lf 110512261243017) (lf 15906218155) (lf 14564368595) (lf 3350935)) (node (lf 1204243) (lf 1482805) (lf 123709890928797) (lf 126453501706256)) (node (lf 1286173) (lf 33539064504349) (lf 136904835915977) (lf 123156980039726)) (node (lf 88859811120682653817520134) (lf 5302231115) (lf 7852548147) (lf 131956831289446))) (node (node (lf 11476787339) (lf 97318524510375) (lf 6510288969) (lf 3162407)) (node (lf 117110136316053) (lf 3691405351) (lf 53332488683552) (lf 126454038577176)) (node (lf 990895282651824268) (lf 1135011022429847708) (lf 138004616012003) (lf 131953610063926)) (node (lf 7046766631) (lf 14027432139) (lf 136905641074869) (lf 7046766631)))) (node (node (node (lf 1335435) (lf 90068884478223274941366282) (lf 62127843434573) (lf 138555311341754)) (node (lf 43431850270727) (lf 97318524526737) (lf 1008925627771322520) (lf 3178841)) (node (lf 1253401) (lf 991273) (lf 1941733) (lf 11677319203)) (node (lf 1335331) (lf 1630279) (lf 132507057873101) (lf 16643981379))) (node (node (lf 13355835527) (lf 1417261) (lf 123709085524113) (lf 1139548161054572732)) (node (lf 2951695242168969052172) (lf 32439284424723) (lf 8389369941) (lf 3187075)) (node (lf 3959660571) (lf 102816351084699) (lf 66528037642343) (lf 15704342563)) (node (lf 1876137) (lf 5973286921) (lf 62129655578704) (lf 138553498501216))) (node (node (lf 1812045835) (lf 12684992653) (lf 16443482325) (lf 3162391)) (node (lf 10134659219) (lf 499765) (lf 139103053717661) (lf 138548129792016)) (node (lf 3394471143134332141588) (lf 8389107757) (lf 136904835670185) (lf 128654538260526)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 802866) (lf 136355146301546))) (node (node (lf 13624500363) (lf 96768768688294) (lf 5973286937) (lf 3244331)) (node (lf 954862087519273109) (lf 30239925518358) (lf 1013431976714764496) (lf 138548666662936)) (node (lf 10335993998) (lf 4094042145) (lf 1126029664987136202) (lf 12482887738)) (node (lf 11879653543) (lf 14832771277) (lf 1135041811574325428) (lf 11879653543)))) (node (node (node (lf 2617319431) (lf 129204361732267) (lf 62128917192783) (lf 68726792364093)) (node (lf 9961448974183116652550) (lf 132503030849681) (lf 9150593986187708924056) (lf 3342691)) (node (lf 5972893719) (lf 33539064487979) (lf 57181517660230) (lf 12482723875)) (node (lf 811043) (lf 5302181895) (lf 139104396091597) (lf 1876046))) (node (node (lf 7305658333200028598407) (lf 7315234859) (lf 1008921229187940496) (lf 2056415)) (node (lf 97316510998665) (lf 92484965266054652776169490) (lf 8389369885) (lf 10939924496)) (node (lf 10537361555) (lf 1126003273486450842) (lf 66527500754985) (lf 16643981347)) (node (lf 1026919682631073954) (lf 13490512009) (lf 132507057856721) (lf 15705350250))) (node (node (lf 2885902347) (lf 1433647) (lf 720966) (lf 3244315)) (node (lf 12013723795) (lf 12685058227) (lf 1135028616360984732) (lf 95667712540696)) (node (lf 121506572230805) (lf 103916399599773) (lf 1925227) (lf 102266795671606)) (node (lf 127005338427527) (lf 5436448843) (lf 8121131061) (lf 138555109113976))) (node (node (lf 9887652997286160605194) (lf 1450033) (lf 66526963769417) (lf 3309881)) (node (lf 3691192343) (lf 12282380438) (lf 123709823844560) (lf 100066027552796)) (node (lf 14899396750) (lf 614467) (lf 1126029114627145898) (lf 126456320278586)) (node (lf 15637815465) (lf 14832738445) (lf 8121131097) (lf 15637815465)))) (node (node (node (lf 2617434119) (lf 129205167055019) (lf 53331750395921) (lf 68726725247036)) (node (lf 96216999387271) (lf 1080961229026328744) (lf 753690) (lf 3342697)) (node (lf 119307280490633) (lf 32989308665898) (lf 128108608643239) (lf 1335374)) (node (lf 1859747) (lf 13423403142) (lf 9298240007368016167084) (lf 16643981390))) (node (node (lf 92919001325703) (lf 7315365933) (lf 6241853525) (lf 3195139)) (node (lf 7674638247921714299016) (lf 102816619585683) (lf 53332555702301) (lf 9664225296)) (node (lf 102814874558603) (lf 4094124085) (lf 108807751488355205353373736) (lf 100067235512366)) (node (lf 30239724199943) (lf 15638143177) (lf 132506990739632) (lf 16644874360))) (node (node (lf 10403029131) (lf 26391433527334) (lf 1777753) (lf 3227941)) (node (lf 99516071190675) (lf 16443220149) (lf 53332555800609) (lf 10201186328)) (node (lf 990878240020267148) (lf 139100905906333) (lf 59380809351242) (lf 12214640694)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 68727597867061) (lf 8486322021408760414342))) (node (node (lf 112710479093899) (lf 3288719377) (lf 136904298930389) (lf 3195205)) (node (lf 10268893331) (lf 450613) (lf 126459139874978) (lf 123155772080156)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 62129722712109) (lf 138550948364346)) (node (lf 32438747504683) (lf 44535523106831) (lf 136905574121688) (lf 32438747504683))))) (node (node (node (node (lf 1204359) (lf 58827026554891) (lf 43435675926542) (lf 16980599019)) (node (lf 918828891648401546) (lf 3288670225) (lf 136904298930329) (lf 3162439)) (node (lf 12282159251) (lf 434201) (lf 958565) (lf 131951865233436)) (node (lf 53328528744465) (lf 1876173) (lf 110016824868412175078228012) (lf 15435874371))) (node (node (lf 13355786375) (lf 8633859947400709554314) (lf 123709085556881) (lf 139104664395965)) (node (lf 1187857) (lf 32439284441139) (lf 6510321741) (lf 3277173)) (node (lf 118757524668552) (lf 103916399648923) (lf 127558852591782) (lf 1876131)) (node (lf 1482915) (lf 5973352521) (lf 62129722695761) (lf 128657893703776))) (node (node (lf 900812294115631238) (lf 12685025453) (lf 14832836821) (lf 3293449)) (node (lf 1812127763) (lf 434227) (lf 139103322218701) (lf 128652524994576)) (node (lf 33537319477275) (lf 68723570860061) (lf 136904835915945) (lf 11677769774)) (node (lf 100617059377319) (lf 7181295691) (lf 950370) (lf 136354877866086))) (node (node (lf 13624270987) (lf 97318524510351) (lf 8120967257) (lf 3211559)) (node (lf 117110136348821) (lf 3691405335) (lf 53332488618016) (lf 128653061865496)) (node (lf 14966546583) (lf 1135011022027194524) (lf 130307900334251) (lf 136351656640566)) (node (lf 401449) (lf 14832738507) (lf 139104664330421) (lf 401449)))) (node (node (node (lf 1335443) (lf 90068884532266470469812234) (lf 53331750412361) (lf 2072701)) (node (lf 43433863553039) (lf 132503030849709) (lf 1117015867454554264) (lf 3318163)) (node (lf 1677910037) (lf 991257) (lf 2007269) (lf 11678277678)) (node (lf 319523) (lf 5302198343) (lf 132507057873069) (lf 16912449603))) (node (node (lf 11208417415) (lf 3288703019) (lf 132505178546321) (lf 1139548160517701820)) (node (lf 2951695242168969052168) (lf 3959873587) (lf 6241820701) (lf 3219847)) (node (lf 3959644179) (lf 138001260044443) (lf 62129454243913) (lf 15704809578)) (node (lf 1482925) (lf 14027399367) (lf 62129655578672) (lf 15435874405))) (node (node (lf 1812062219) (lf 15906349229) (lf 14832803989) (lf 3211543)) (node (lf 10403094675) (lf 434197) (lf 139103053652125) (lf 85772107743256)) (node (lf 3394471143134332141580) (lf 8389107741) (lf 8855486620552901755048) (lf 131953073193006)) (node (lf 127005875314855) (lf 15705145547) (lf 2007157) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 96768768688270) (lf 8120901657) (lf 3326251)) (node (lf 1237015) (lf 100617327796375) (lf 123709958095064) (lf 10469269532)) (node (lf 122056126677134) (lf 401441) (lf 1126029664987136170) (lf 123157785346106)) (node (lf 11342766217) (lf 15906513101) (lf 2039929) (lf 11342766217)))) (node (node (node (lf 1543626759) (lf 102815948431499) (lf 53331750412305) (lf 68727262249052)) (node (lf 9731956875) (lf 132503030833297) (lf 6241738779) (lf 3211625)) (node (lf 5972959257) (lf 33539064487963) (lf 57181517660198) (lf 12483584058)) (node (lf 1368227) (lf 56630151012359) (lf 139104396091565) (lf 15435874382))) (node (node (lf 9740205152083657170950) (lf 4094042157) (lf 1080978823225868432) (lf 2048222)) (node (lf 114910844559501) (lf 102816619602099) (lf 68725987057749) (lf 95667175669776)) (node (lf 10537361547) (lf 1126003273486385306) (lf 66528037642313) (lf 16644333688)) (node (lf 1368103) (lf 14564335817) (lf 132507057856689) (lf 16107044965))) (node (node (lf 5033385995) (lf 26941189349391) (lf 720918) (lf 3326235)) (node (lf 12013756563) (lf 12148170901) (lf 1843423) (lf 100065759117336)) (node (lf 121506572230797) (lf 139100906021037) (lf 59930565173323) (lf 12214362166)) (node (lf 127005875298439) (lf 6241755211) (lf 8389566549) (lf 127005875298439))) (node (node (lf 86321394720907) (lf 3288719405) (lf 53332287234073) (lf 3326265)) (node (lf 3691175955) (lf 100617260679318) (lf 1859683) (lf 102265050841116)) (node (lf 122056126677134) (lf 811075) (lf 1941613) (lf 128655343566906)) (node (lf 15637749897) (lf 15906480269) (lf 8121032793) (lf 15637749897)))) (node (node (node (lf 4764917767) (lf 129204361715851) (lf 62128917192777) (lf 139105067245789)) (node (lf 11745239183) (lf 1080961229026328720) (lf 6174621722) (lf 3244397)) (node (lf 84122707067016) (lf 32989308665882) (lf 127558852821190) (lf 15033172003)) (node (lf 368681) (lf 1646665) (lf 8855504637150434525356) (lf 16912449614))) (node (node (lf 110511187370119) (lf 11879686315) (lf 7852466261) (lf 3227907)) (node (lf 936845489248256140) (lf 837769598330101922) (lf 68725987057693) (lf 9664315408)) (node (lf 12550627475) (lf 4094124077) (lf 136905372803303) (lf 102266258800686)) (node (lf 56628540203047) (lf 14564270217) (lf 132506990543024) (lf 16912449637))) (node (node (lf 11476770955) (lf 26391433527310) (lf 6510288981) (lf 3260709)) (node (lf 99516339626131) (lf 16443154581) (lf 53332555735073) (lf 123155503644696)) (node (lf 990895282651873428) (lf 851282596235411612) (lf 59380809351210) (lf 15369420854)) (node (lf 8486322024707295297670) (lf 5436448781) (lf 112434676557187076642734132) (lf 8486322024707295297670))) (node (node (lf 95118293082253) (lf 7583703087) (lf 123709622493337) (lf 3227973)) (node (lf 100615582834835) (lf 450601) (lf 128658163130530) (lf 10469810204)) (node (lf 2214830097) (lf 1679561) (lf 68727060930637) (lf 639043)) (node (lf 58827026571307) (lf 43435743043599) (lf 16712106216) (lf 58827026571307))))) (node (node (node (node (lf 1335431) (lf 58827831861259) (lf 1712209) (lf 16980598971)) (node (lf 918828892453707914) (lf 7583703081) (lf 136903761928345) (lf 3211591)) (node (lf 12282159239) (lf 991285) (lf 1876195) (lf 136349911810076)) (node (lf 6509830169) (lf 1876181) (lf 110016824881924623227781164) (lf 15704342595))) (node (node (lf 10134610055) (lf 8633913990596238000266) (lf 132505178579089) (lf 1139548161054703836)) (node (lf 44533509398541) (lf 3691421747) (lf 8389402717) (lf 3309941)) (node (lf 1269787) (lf 138001394393267) (lf 127008761233574) (lf 15435874339)) (node (lf 1417385) (lf 7047094345) (lf 62129722499121) (lf 131956428636256))) (node (node (lf 900812294652502150) (lf 11879686285) (lf 16443449557) (lf 3244301)) (node (lf 3422740499) (lf 4094074931) (lf 123709890863261) (lf 131951059927056)) (node (lf 51129505521691) (lf 8389107765) (lf 136905372803273) (lf 15369355310)) (node (lf 96218610196615) (lf 5302214667) (lf 7785431090) (lf 138553901154406))) (node (node (lf 11476885643) (lf 97318524477583) (lf 6510288921) (lf 3326247)) (node (lf 954862087250813074) (lf 3691307031) (lf 53332220182560) (lf 131951596797976)) (node (lf 14966546575) (lf 499761) (lf 138004616011947) (lf 138550679928886)) (node (lf 7046832169) (lf 15906480331) (lf 1135043461982748852) (lf 7046832169)))) (node (node (node (lf 89070240874630) (lf 102816082665643) (lf 62127843434569) (lf 68727329366109)) (node (lf 43433863536651) (lf 97318524493969) (lf 1117012018828214424) (lf 3162467)) (node (lf 2214797335) (lf 11511308763640348606488) (lf 1892455) (lf 12214255651)) (node (lf 352291) (lf 6912811079) (lf 139104127639757) (lf 15033172046))) (node (node (lf 13355901063) (lf 4094009387) (lf 132506252353681) (lf 9335178535360133824700)) (node (lf 114908697059469) (lf 3691405331) (lf 8389369933) (lf 83572547584016)) (node (lf 3959644171) (lf 846779546229620890) (lf 62129454243881) (lf 16107044899)) (node (lf 1876141) (lf 14564270279) (lf 62129655382064) (lf 15436914790))) (node (node (lf 2885804043) (lf 15906218125) (lf 16443416725) (lf 3277079)) (node (lf 12013707411) (lf 958517) (lf 1135030266232471756) (lf 10200834072)) (node (lf 86322065875085) (lf 103916399665309) (lf 9150634525732254580904) (lf 136351119769646)) (node (lf 100617059360903) (lf 13691871370) (lf 8389599349) (lf 136355548954736))) (node (node (lf 15944059559947) (lf 96768768655502) (lf 66526963769429) (lf 3326259)) (node (lf 1677910035) (lf 100617260679318) (lf 123709958095056) (lf 10940022812)) (node (lf 14899429526) (lf 4026925088) (lf 1062978719843958954) (lf 12483076154)) (node (lf 15637749927) (lf 14027432077) (lf 66528306077785) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 129205167038635) (lf 62127843434513) (lf 68727262249020)) (node (lf 96216999387275) (lf 132503030800529) (lf 753738) (lf 3228009)) (node (lf 84122774184073) (lf 33539064422427) (lf 57181517430822) (lf 548899)) (node (lf 1400995) (lf 6912794631) (lf 132507057627309) (lf 15704342606))) (node (node (lf 84122371432583) (lf 3288702989) (lf 1736915) (lf 3162371)) (node (lf 792713258540826760) (lf 100617462112403) (lf 53332555767837) (lf 100065222246416)) (node (lf 12550643867) (lf 1126002723126591642) (lf 66528037642281) (lf 16912449571)) (node (lf 30239724216359) (lf 15638077641) (lf 132506789224625) (lf 16108003440))) (node (node (lf 5033517067) (lf 26941189316623) (lf 5906153494) (lf 3178789)) (node (lf 7748434236364146507923) (lf 16443154611) (lf 1843297) (lf 102264782405656)) (node (lf 121508719730837) (lf 139100906021021) (lf 59930564976683) (lf 12214452278)) (node (lf 6715398561535624495238) (lf 7315497035) (lf 8389566517) (lf 6715398561535624495238))) (node (node (lf 95117487743115) (lf 3288719401) (lf 66526963769369) (lf 3350935)) (node (lf 3691175943) (lf 12282282134) (lf 7181492323) (lf 10469531676)) (node (lf 18143888220177) (lf 696387) (lf 68727060930667) (lf 131953878499386)) (node (lf 1044931881915957384) (lf 44535523139655) (lf 66528238960728) (lf 1044931881915957384)))) (node (node (node (lf 4765048839) (lf 129205167022219) (lf 53331750363153) (lf 139105067180253)) (node (lf 11745222795) (lf 1080961229026295952) (lf 606234) (lf 3309933)) (node (lf 972861642219094152) (lf 32989308600346) (lf 127558852821158) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 9298226494919463764140) (lf 15033213024))) (node (node (lf 92919001391241) (lf 12684992683) (lf 5973385237) (lf 3293443)) (node (lf 936845489248256136) (lf 819754100241744018) (lf 68725718491165) (lf 123154966773776)) (node (lf 12550627467) (lf 4094124061) (lf 132506789404873) (lf 11677491246)) (node (lf 56628003266567) (lf 15638012041) (lf 132506722107568) (lf 16913309820))) (node (node (lf 13624254603) (lf 26391433494542) (lf 8120901717) (lf 3309861)) (node (lf 99516339658901) (lf 1098981675319574676) (lf 53332287299617) (lf 10201374744)) (node (lf 990895282651873420) (lf 1135011022429913260) (lf 59380809154602) (lf 126456051843126)) (node (lf 1384489) (lf 7315628109) (lf 139104933028053) (lf 1384489))) (node (node (lf 112710479126669) (lf 62125695688721) (lf 136903762026649) (lf 3260741)) (node (lf 10268893319) (lf 450585) (lf 827491) (lf 15369207836)) (node (lf 53328528777233) (lf 1745097) (lf 68727060930605) (lf 15033172035)) (node (lf 58827831877675) (lf 43985767317574) (lf 16712106200) (lf 58827831877675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5635f827f0e85 0x1ad23ebc5030b09 0xffa3ecc28904fa 0xdd428947db8826) (w 0x64c28a47dd86e2 0xed41c447df831a 0x1f8e3ec85b08fc3 0x1f963d1852b0f51)) (q (w 0x1b9a3f3c4770dc5 0x1fa63e787a708ee 0x1f9e3e287e70f45 0x17da3f5c1270665) (w 0x7bc2a847ed8a56 0x1fc6354869c8fdf 0x19f23f9c5850cb6 0x16161bd85850fe2))) (q (q (w 0x96a33ec21b04e1 0x7e419a47f1837a 0x1fde25487048feb 0x1f8a3fcc33f0e09) (w 0x80c12e47e38a56 0x139c2fa85b08ff7 0x16fc1f685ba8ffb 0x9e429b85ac8fff)) (q (w 0x2006011804684f3 0x200e13680650ae1 0x5ca3f5c3390fd5 0x16242dc480589aa) (w 0x20260e8851e900f 0x13c2405c5890ad5 0x10a4278480d8906 0x204639c800e901f)))) (q (q (q (w 0x3a38fc71f001d 0x4cc09a87158e2a 0xdec32186829027 0x13041c448158cc2) (w 0x1c940074817898a 0x143431347258712 0x1c4400748198a16 0x206e0e882f88e23)) (q (w 0x1d9240ec2ad05d5 0x1ea240fc75908ca 0x1962410c7590602 0x19c60cf86710d5a) (w 0x18a2411c67906f5 0x6ca412c50b0a1a 0x18d239cc7bf0e72 0x190c330482789aa))) (q (q (w 0xb343418643833e 0x181c31a42cd86f6 0x20a604f81708cc3 0x4f4415c0fb02dd) (w 0xccc0338330905b 0x1d0c10c871e905f 0x6540cc82f89063 0x20d604f81749067)) (q (w 0x1fcc0cf4837827e 0x20e6156831c8fe7 0x13aa41dc429102d 0x151c40b83890846) (w 0x20f62ff86010bbe 0x20fe3e3853d0fa1 0x1d743b3883b0ec5 0x21062c985bc9077))))) (q (q (q (q (w 0x9c2421c1d10a49 0xcfc384484583a2 0xd341b748478682 0x1dcc19f87009093) (w 0x1bc41a687509097 0x1c0c1a687cc909b 0x21462958516909f 0x19c63dc8671061d)) (q (w 0x3a386c70d001d 0x54c07448339066 0x3a429c0cd089a 0x13dc3d2471b8e36) (w 0x215e16a80e890ab 0x58242cc21904d9 0x76242dc4cd06b6 0x7bc2df41d9832a))) (q (q (w 0x16ec1db854e90bb 0xb5c160485f8b7a 0x142428685fc90c3 0x219615d82f290c7) (w 0xeec2df486781fa 0x11943a74869876a 0x1bec25987aa90d7 0x8fc126857090db)) (q (w 0x142c1f685a090df 0x17403180b690e3 0x21d62e7861890e7 0x167a43bc0050281) (w 0x1aac31b48798a16 0x67c000865710f7 0x8160fe820510fb 0x3a243fc20304c1)))) (q (q (q (w 0xef402248818892 0x221618087ca9107 0x6d4443c2a305dd 0x18e431b80009113) (w 0x18e62e785c88c6f 0x9c4137823d044d 0x6540cb82709117 0xc04374488b9116)) (q (w 0x80c3a7488d85fe 0xc0439d488f8ef2 0x224e0de85189123 0x13ee0cd850709f5) (w 0x1a603380690ae5 0x16ec2de83b70865 0x18c0328572912b 0x22662c4856c912f))) (q (q (w 0x18aa44dc21b04d9 0x189a44ec5cd0672 0x22412e489f8b12 0x228e15685ca9143) (w 0x18aa452c4470bd1 0x22a625088a78b9a 0x22ae31682db0c4d 0x22b611f824504d9)) (q (w 0x9c2457c1eb04d9 0x157a458c88b00ce 0x15d431648b38406 0x22de29f85b8916b) (w 0x18b245cc5750b71 0x1aac34448bb8896 0x1d3413d86c68d13 0x22fe129827d117b)))))) (q (q (q (q (q (w 0x186a45ec7d91179 0x15dc2d748c18aee 0x231603381709187 0xa82463c4450711) (w 0x111c1c448c9835a 0x233624083889197 0xa7614f81a70539 0x180214fc2a3066d)) (q (w 0x87413848cf8a52 0x234e06a82f291a3 0x3a46ac10502de 0x21ec33c46d18da2) (w 0x21f243dc37b0002 0x3a152c2a50556 0x10a41c441a18342 0x236604a817091af))) (q (q (w 0x236e27883eb09d9 0x23761be8383091e 0x67a46fc5290bf9 0xed42764815902a) (w 0x111c31348e189de 0x23961d7839a91c7 0x20b2473c42109cd 0xadc17948e989aa)) (q (w 0x23b621284ee91d7 0x21ea477c4a7092d 0x1492478c3c3078e 0x167a479c3b7075a) (w 0xc642e5459f87e2 0x23de2bb855a91eb 0x23e601283b3008d 0xe2247dc53d0b7d)))) (q (q (q (w 0x16fa47ec48308fa 0x11ec46648ff8a52 0x235e21188d6919b 0x16fc2dc82490b3d) (w 0x3c10881b28b3f 0xe22480c1d30392 0x240e43485bb0b2e 0x241616b82db0661)) (q (w 0x9c2483c4a70939 0xdac30d48af915e 0x242e04a816a9213 0x147a486c4130b55) (w 0x139a487c1cd0a82 0x12f42714911881a 0x1d441ab86f09227 0x48248ac4a70952))) (q (q (w 0xbda48bc6d301da 0x129c27149198396 0x1a0e341837a9237 0x61c271491d8812) (w 0x24861a2831c923f 0x16ba491c3310e79 0xb40ec49258826 0x248a493c2f105e6)) (q (w 0x13aa491c3390682 0x19e2494c3f107da 0x19e61bd868f0d56 0x1802495c52b0a25) (w 0x73428f492d8a8a 0xc41cd492f8a8a 0x14a4498c51d0a3e 0x14743f785269267))))) (q (q (q (q (w 0x24d629e85fa8fdf 0x186249bc1ef0a99 0x13d428949398b9a 0x24f620384f29277) (w 0x1612340c68106f5 0x109c2de493f8472 0x14640f1853a9283 0x1fb43a641e38a26)) (q (w 0x1ac1e749438e92 0x1d424a2c56d0ad6 0x128425389478c4e 0x13d41e0856a9293) (w 0x2536093849a9297 0x253e277844509e1 0x1f6a4a8c39107fd 0x14f42dc49538722))) (q (q (w 0xbcc01682f092ab 0x20060f6880092af 0xb0242bc0cf10ad 0x6540eb42c18332) (w 0x7760ca81dc83af 0x17aa2f4c50d0bd1 0x66c27e45eb8a1a 0xafe0cc82be89fb)) (q (w 0x88a110c1970441 0x65c1134223832e 0x8960cb8224844f 0x179a0edc19503b5) (w 0x66415e45e78a1a 0x8a60cb8228857b 0x15322cec50b0b39 0x14242a8454d8a12)))) (q (q (q (w 0x168628585a08aa3 0x153a2cdc50b0b35 0x664430454f8a12 0x229628688a490c3) (w 0x82a4acc4d511b5 0xdcc1e5420b831e 0x8360c7820c8797 0x14ea29cc5010a71)) (q (w 0x14142ee453b8a02 0xace0c882b28bbb 0x16020e0c18d0381 0x140c2c345818a06) (w 0x160e28185828b0f 0x70a104c18f0411 0xdc41cc41c3831a 0x13e60c984f88733))) (q (q (w 0x236242dc08310b5 0x27c468495b89aa 0x2466081891891a3 0x2402338c7330ce1) (w 0x63c1024901832e 0x23c61b988f0840b 0x241ec8631079 0x1904000463f8c7e)) (q (w 0x18ee31d80008c83 0x67a000c63d0001 0x19640cf463d8cae 0x196632d819e8caf) (w 0x67a32dc65d033d 0x19ec1bd419f8cbe 0xdee33f837a8cbb 0x1a1232fc6ab0d1d))))))) (q (q (q (q (q (q (w 0x1aac325467b8d56 0x198e35586628c97 0x18ea334c6ab0cd1 0x1ab432b463b8d5a) (w 0x1976356865c8caf 0x233fc6a90d2d 0x1aa432c40018d52 0x196e351865a8cb3)) (q (w 0x19121bdc6a306f5 0x1a3431f46458d1a 0x1a0634686808c7f 0x1942324c6770c91) (w 0x19dc32a46518cee 0x199e33b86668cab 0x19ba336c6770cd9 0x19dc33a466f8cee))) (q (q (w 0x190633b86408ceb 0x3a0cac195001d 0x66c00741a5834a 0x62e0c5800e8337) (w 0x3a0cbc197001d 0x68c00741998332 0x19de391800e8347 0x3a342c729001d)) (q (w 0x1bbc007468d8e62 0x1a5e39a800e8d1f 0x3a351c72d001d 0x1c0d9400f8d66) (w 0x2e00581b2800f 0x13e2006c00d0365 0x13f20d9c4ff06ea 0x117c34044f98a0e)))) (q (q (q (w 0xbd439d44fd88d2 0x101c21287e285eb 0x1aae1e289508d53 0x185a356c12b1241) (w 0x662359c5ad06ce 0x16f2377c00b000e 0xe9440a472387e2 0x1cb621189428e53)) (q (w 0x14c629885331029 0x892299c0270211 0x8fc112473180ce 0x126a39ac3370666) (w 0x21e23f1c6190fd6 0x1fae2dc85bf0492 0x24863a588f70e99 0x250e315824d0b39))) (q (q (w 0x16ba4a8c1370665 0xd2c321495d8fb2 0xe4c1c6887a92bf 0x5c402c815a92c3) (w 0x4140cd4963826a 0x13d44994965820e 0x32c16c80e69267 0x259e0b7815b02be)) (q (w 0x1c32476c4c711d9 0x1c36005800d000e 0xbca4b4c1ff1029 0xe54201496b8546) (w 0x213430c43958116 0x25b626a84f0909b 0x173c26184a11099 0xe2426087510e9e))))) (q (q (q (q (w 0x4f415f484d8e8e 0x18d24b7c3350662 0xe24222896d09d2 0xe4428944e98e8e) (w 0x25ce2ba85bc92e3 0x18524bac3450c31 0x155624b85c50aaa 0x1cf44bbc12b0935)) (q (w 0x15dc20385aa92f3 0x25e4304874b09e2 0x1bc43a884a10e9a 0x25c43a0497b8c66) (w 0x25e4304874b09ee 0x12844bd89350e92 0x14a426186f10982 0x13a4225884d0bf6))) (q (q (w 0x13a63a38389088a 0x1f8c426c2a30b91 0x25e626a84ec8fc7 0x168412189230c2d) (w 0xa8c27a89450aea 0x248e3a885c90b8a 0x25e24bdc7ef0e91 0x3cc22a44e989d2)) (q (w 0x25fe014819492fb 0x2606200804d093d 0xe4c4c1c38d11e1 0x261e2e685c4930b) (w 0x1a0434c498989ea 0x171449985f69317 0x26362c489449267 0x1a7e2c186810d3d)))) (q (q (q (w 0x2640b9498f8476 0xe2c1c8897a9323 0x12cc4ba497b8e8e 0x264e093849e92eb) (w 0x3b407788f102de 0x114c22a8393071a 0x1d04319870b0e8a 0x11f4369845b0872)) (q (w 0x1d1c1c484e9104e 0x15fc2be881489d3 0x49c076816e932b 0x16aa4ccc455132f) (w 0x250c313499b8aee 0x16342dd49438bbe 0x267e2e685fe933b 0xd041b749a18c32))) (q (q (w 0x269625989769347 0x251e2e685cf128d 0x18b24d3c95909d1 0xb6c2f449a985b6) (w 0x26b626a84ea9357 0x49c4d7c2a30665 0x57c06680e69363 0xf1424b49b382c6)) (q (w 0x18244dbc74b136b 0x173c3a089750e7a 0x26ee29485b89373 0x1cb24dec30d0da5) (w 0x1cb6274845b1266 0x162c2dc85290bed 0xb942e449338b9e 0x131c4dc86f0937f)))))) (q (q (q (q (q (w 0x13a439684ef0942 0x1d3c41386330b9e 0x13e44bd84528e5b 0x25ee274858f0b26) (w 0x26ae31389ab0c59 0xe2c3f786a90e91 0x108c1e2874d07fe 0x13bc3a584f9080e)) (q (w 0x25ec4d586330c0a 0x13143a783830e8e 0x1d04396875109d2 0x15aa396c9a708b6) (w 0x1d1c386497b87ca 0x26e60c084e28e1b 0x245625089150c59 0x172415182f31121))) (q (q (w 0x224622a80ed128e 0x14c4a3c0c50c81 0x27061e2855f093e 0x31c47889810c81) (w 0x15d44e081b30b96 0x1a0434186911122 0xe4c25084a50946 0x11542708391071a)) (q (w 0x1d143a6841308a6 0x22463a0870b0e7e 0xe4c25289c10d05 0x114c22a8497071a) (w 0xe243a58439078a 0x1d1c2ba85930b12 0x2606385873f0e8a 0x113c186891708a9)))) (q (q (q (w 0x260425089491356 0x245e3a187410e9e 0x252624b83f709c1 0x224448b89c388a6) (w 0x245e3a787410e86 0x1d424e2c41309c1 0x13341c44917922e 0x272631689c78996)) (q (w 0x245e3a1886b122d 0x22424e5c6430d41 0x22463a7874308b6 0x27363a88589136d) (w 0x173437883590c51 0x14a438685f70302 0x16f42dc8297052a 0x138420384150d6a))) (q (q (w 0x238a35ac75109c6 0x273435a48e3888a 0x1d0422d874f0e86 0x26aa4e6c9171122) (w 0x116c4c089cf91c6 0x245c44889cd0942 0x22463a887410e86 0xf144358999093d)) (q (w 0x224431986050e96 0x22463a087430ea2 0x245e29b81e50b61 0x1a0448b82cb033d) (w 0x185430c857f0afa 0x173c4e2847308de 0x15dc30a49178826 0x245e25389169303))))) (q (q (q (q (w 0xa0c3408307033d 0x16ac2d785370a6a 0x266625184a50826 0x1d3c48b84d71121) (w 0x27363a2873f0e16 0x26624e8c86b1389 0x27341bf89ab0aea 0x1d2c30289d10942)) (q (w 0x1c2c3a789170ea2 0x251a48bc7450e7e 0x6422a849f009a 0x245c1e287db0802) (w 0x1294251868310d6 0x104c4e6839d13a2 0x245e385873f0e8a 0x14724a3c69d0b05))) (q (q (w 0x162435a49998a7e 0x22e235ac7510c0a 0x173c2fb86150a52 0x26dc27084070d6a) (w 0x245c3a6874f10d6 0x22e616b83328d6b 0x18d24e6c4f50b8d 0x6cc2e349d18c12)) (q (w 0x16244e0874a93a7 0x2706385873f0aea 0x26ac30284f90a39 0x2704448837f0a7e) (w 0xe2c1c687490d06 0x115422983910726 0x128426b873f0e8a 0x129c3a884a3094a)))) (q (q (q (w 0x21ac48b874d0d6a 0xec41d685b88d6b 0x16f41db85ba90d7 0x115c00a84049123) (w 0xf541ff49178726 0x5432049c187b2 0x275620183ff00a2 0x6ca4ebc30b033d)) (q (w 0xf7c49f49d98d22 0x14ac49fc5ab0b62 0xf7c1ea855a93b7 0x19fe33f869c93bb) (w 0x26024efc6430d35 0xec428f49e18b9e 0xd5411243b18a4e 0x26ec28949e3866e))) (q (q (w 0x279620385b89377 0x279e19a82d3057d 0xeec40349e9866e 0x4ec19a49eb876a) (w 0x116c49949ed843e 0x13a43a78423134e 0x1d0a499c6b50e86 0x13ba4f7c6b50e5a)) (q (w 0x23844f749f191ae 0x1d0c26a86b50e86 0xc5430c49f38d6a 0x27cc25085c90936) (w 0x1cf43a787510b9e 0x27ce3a389f0862b 0x26d24fac4e90706 0x1d2c4fa89f78942)))))))) (q (q (q (q (q (q (q (w 0x24ce35a87431266 0x1ad43a1837f13e5 0x27cc25087e293e7 0x24cc3a785cf0c12) (w 0x27c24f9c751062a 0x27cc3a589b50942 0x1d0c3a3893306fe 0x1d0c26a87510d6a)) (q (w 0xe4422949338d6a 0x27d62f9861893e7 0xce409386090665 0x278430c849b0e96) (w 0x172415188e10942 0xc5435a874313de 0x1d442e789330e9a 0x120c4de49e18e9e))) (q (q (w 0x15dc215895c937b 0x248c279874b080e 0x1d343a885cf137a 0x18cc499874f06fa) (w 0x1ad43a189e10e5a 0x12842e787e289e7 0xc543a8874f09e6 0xcd218ac9e10c66)) (q (w 0x14fc3f544f3842e 0x238439647e386fa 0x1fae1c988f08e5b 0x3b422a845908be) (w 0x125c093812902de 0x1d3c38587450936 0x205c26486f1073a 0xc543a3872d0942)))) (q (q (q (w 0x1d0c26a86b50e86 0x32c07441298d6a 0x14e218ac123024a 0x101c27241e783ce) (w 0x1964335820a8d6b 0x19ae4c585388417 0x75a396c08902e1 0x164c31349238062)) (q (w 0x147c491851c9267 0x25760ea82f69247 0x116c2ff498b820e 0xe224f0c4e3137b) (w 0x117427049ef8a8e 0xebc49849f9896a 0x11fc1c449fb8a3a 0x14f430049fd890e))) (q (q (w 0x11141f587e093ff 0x28062a386008fc3 0x1802501c58b0b71 0x21bc3164a058a86) (w 0x233c49f4a078b22 0x1394273843b08c6 0x2826306873f0e8a 0x18b2505c5e10bf9)) (q (w 0x18aa506c59106aa 0xafa507c5e106a2 0x822508c33501aa 0x1472104c63d0cd2) (w 0xaec17c4a138a52 0x104c4ea8458942b 0x24d4478874d0726 0x17142e585cd0192))))) (q (q (q (q (w 0x1a0c385850f0366 0x1d141e186810d22 0x14a428b4a178e7e 0x23c42e6801b0bf6) (w 0x11642ba80c50c2a 0x1d2427d83910ad6 0x23bc1e0849b142e 0x1d144e1846308ba)) (q (w 0x129c2a981290e16 0xcca50cc7430ea2 0x17aa50dc34f056a 0x285c24d4a1d85b6) (w 0x270c231845d11de 0x1d4425385530252 0x265c22c4a1f8e86 0x129c3a483910936))) (q (q (w 0x28643198a1f0ea2 0xd6c31649978e86 0x261a50cc6050b22 0x14a434885fb0366) (w 0x114c1c6893f0d02 0x12942518a0909b6 0x18342a9873f0e8a 0x27fc3a684130a1e)) (q (w 0x118c22e8a16927f 0x24fc4e1849b092e 0x265c3a185530252 0x28263028634927f) (w 0x31c50bc99f0b91 0x1364231868313aa 0x1d141c8845308b2 0x128c252870b0e7e)))) (q (q (q (w 0x28862a48600943f 0x1d0a511c03f0245 0x24fc3a48129143e 0x1d342948806943f) (w 0x6c20384130a2e 0xf0c34188f113aa 0x1164231845d018a 0xe444e1849b092e)) (q (w 0x287c385873f0e8a 0x1d0c4cb893f0e92 0xdfc1c184e8927f 0x4a450289a689d3) (w 0x6a42f5493f927e 0x13d42b649978a9a 0x28162f085fe934f 0x172415182e905e9))) (q (q (w 0x17fc0da80ed0b9a 0x116430085290a2e 0x4a449f87490722 0x24fe46b880685eb) (w 0x4a24dbc4a7136d 0x26dc3a84a1f8c02 0x24524dbc2f50e86 0x4b432049158c0e)) (q (w 0xe3424f8683009a 0xd6c3864a258032 0x289439e4a2786b2 0x1cfc3a284a3122a) (w 0x15d42bc89b50e16 0x104c3ed85ab0802 0xf14094853d0e9a 0x1d2c29489b70e86)))))) (q (q (q (q (q (w 0x13dc4b8457985ea 0xbd43a585790e92 0x24f22bcca1f0a52 0x15e42d589b50942) (w 0xbd43a5874d0aee 0x4a430085290a7a 0xe444dd473d8ea2 0x248446b855b0aea)) (q (w 0x1d4439e874909ee 0xbd43a583c50e8e 0x25e2274c57909d2 0x15e43a384e9102e) (w 0x4a430081290a86 0x78c33f85868af3 0xe9c1ed85a50466 0xffc289855b0ac2))) (q (q (w 0x15e43a484f70722 0x1d2c1e284e90c1a 0x4a42f6874505ea 0x78c22d89c283c7) (w 0x146c17b42f5894e 0x12a450c86f089d3 0x289c31845798942 0x128425485750de2)) (q (w 0x1d3420989c50b56 0x14a42fc853d0a8a 0xbd43a881e308b6 0x201c3a6467f8252) (w 0x5ba378c4070826 0xbc472473d824e 0x73429282f70e9b 0x116c4e185790e1a)))) (q (q (q (w 0x1d4433f8a0b03c6 0x27ea2bcc12905ea 0x78c2bc870d89f2 0x49c0b545798cfe) (w 0x224490c0ed122b 0x24f62008455093e 0xe4c1c680f511e1 0x128c49e845308aa)) (q (w 0x1c2c3a286f11386 0xbd43a881e308b6 0x1c342bc873b0cfe 0xbd63a181e30cfe) (w 0x116c17a89f30e91 0x175433c42f583c6 0xa8c2e585c90366 0x3cc1c6873b05e6))) (q (q (w 0x27cc22a845301da 0xf4422d873f0e8a 0x12143698747119a 0x15e60f1812905ea) (w 0x1cf233cc8d71405 0x154c2bc467f89aa 0x27ec27a85c48af3 0x205c31385cd0bf2)) (q (w 0x15e43a886050b1e 0x1d243a388cd0902 0x78c22d82f513e6 0x3b433f41298252) (w 0x1d2c1e28455093e 0x78c22d82f50252 0x78e20385bc8253 0x170217ac92d1245))))) (q (q (q (q (w 0x9343154579852a 0x1bc6209899a8cff 0x18a2385c07d016d 0x162c1c4470d8b2a) (w 0x152429e81d88e8b 0x172c16485dc8e8f 0x177c1c442c98b8a 0x1d2e14a85bc8e93)) (q (w 0xe223a8c46712f9 0x34c199493d9286 0x26de0f880449287 0x1154229801d0731) (w 0xe242c789aa8733 0x181444f49bb8c0a 0x27ac47184889387 0x19743434a038b12))) (q (q (w 0x1a1e1bf84d08cbb 0x287e14182870c85 0x18da512c3e5118d 0x238c1c44a278192) (w 0x1222514c58913d6 0x172a515c37d0706 0x4a43a04a2d8546 0x1d0623284e68253)) (q (w 0x1fba513c04d144d 0x26aa517c51d0776 0x75a4d5c3830b26 0xc1c3214a3183d6) (w 0x28d61c1859c9467 0x13ba51bc10502dd 0x26ea51cc481102e 0x19bc34149bb902e)))) (q (q (q (w 0x178431542b38566 0x28ee22583888cdf 0x28f631387e10bf5 0x13b251cca3909e1) (w 0xfc42dc4a3f902e 0xac431b4a418712 0x29162fc85b89487 0x17aa523c5930c4e)) (q (w 0x4141604a49888e 0x25ba525c2f105ee 0x4040b94a4d842e 0x294627a8514949f) (w 0x19a631e86690419 0x12a43b383570de5 0x10fc1664a53894e 0x52c0f2823707ba))) (q (q (w 0x4cc388414b829a 0xb361868764846f 0x65a1eec21b066d 0xd343b3443f80ce) (w 0x14d429b899494ab 0x8de09a823694af 0x1d9252cc21f066d 0x9dc31e4a5b8b9e)) (q (w 0x130c1c44a5d84ea 0x109c4204a5f898e 0x9d413b819e9083 0x298e169833694c3) (w 0xcfc1b74a65866a 0x34005871094cf 0x29543794a698eba 0x1ada52ac4c7098a))))))) (q (q (q (q (q (q (w 0x99c5184a6b882a 0x12a424d4a318052 0x29a60038a6894db 0x9b2537c09b04dd) (w 0x86c19a4a718526 0x173c2fb4a738c12 0x146c2db826e94eb 0x29e6146826c94ef)) (q (w 0x29ee45781db04e1 0x18b253ec2d30c55 0x19e44664a7f8c0e 0x1814316467988f6) (w 0x2a0e149826e9503 0x18d2542c1c90a3d 0x5c2543c5bd0ace 0x1c42544c4d5026e))) (q (q (w 0xf3a545c13f027a 0x2a362b9856d07ce 0x1236246837f0921 0x572248c75d14d1) (w 0x7c447c4a698272 0x29a247cc0b9017a 0x3340b14a6981ba 0x7bc0ed4a8f82be)) (q (w 0x2a4e0e4826a9523 0x2a5619a80d50661 0x29aa54bc2450b79 0x29ae39d8757013a) (w 0x17fa54cc4130ead 0xafa4cbc601132e 0x15d42d74a9b85ae 0x9c0cc4a9d8ae2)))) (q (q (q (w 0xa3442f4a9f81a6 0x23dc3d54aa1834e 0x2a9616983649547 0x34c0cc4aa7848a) (w 0x2aae117887c9553 0xbda556c21913d1 0x6541384aaf83a2 0x7bc0eb4ab1832e)) (q (w 0x1582559c51d0a4e 0xcdc3b54ab589ea 0x149255bc2a3055a 0xb041794ab98776) (w 0xbdc0ec81a91577 0x6fc0dc887c957b 0x18a41f884d0957f 0xab42e44ac18c56))) (q (q (w 0xa7e0fc829e9587 0x15ba562c8630f75 0x13fc43e4ac789f6 0x23412f4ac986ea) (w 0x18963128a1c9597 0x2b3655e802905ed 0x2b3e014802b0a4d 0xcca568c27b1345)) (q (w 0x2408449e393c6 0x22d42af4ad38006 0x2b5e0fc88a095ab 0xbdc17881071551) (w 0x2b6e0de87a295b3 0x23fa56ec53d0a3d 0x3340b748ff880e 0x16662cc862c95bf))))) (q (q (q (q (w 0x1d12570c4f91245 0x4d40b8474590d2 0x1bc038887c95c7 0x1c627b85c680df) (w 0x15ca43ec5470b71 0x100a1f3c56d07ce 0x105c2d84ae58722 0x2b6e56d875895cf)) (q (w 0x5ba574c34d0df5 0x16342b64aeb826e 0x2bbe209840095db 0xc6a578c27d0b59) (w 0x65c1354af38682 0x1c0ca800b000e 0x1c38a4af58016 0x5ca57bc7710016))) (q (q (w 0x2bee07f8af98142 0x9b257ec5bd0ec5 0x25fa57fc219013e 0x25fe136826b00c2) (w 0xcba57bc00d15ed 0x18cc54a4b01857e 0x8640cb4b03905a 0x2c1e09f8334960b)) (q (w 0x2bd2584ca9512fd 0x2c2419a4af5801a 0x17a2585c20f1613 0x18b4586c6290896) (w 0x16fc1f68878961f 0x4f40ba4b118b76 0x18cc1994b1381f6 0x2840d24b1582ea)))) (q (q (q (w 0x2840cb4b17813e 0xa34135826f0422 0xcdc11f83329633 0x2c76080816e9637) (w 0xcc258fc3b10735 0x2832590c56d049a 0xd542c88605161a 0x2c8e1c58526961b)) (q (w 0x17a2592c35512dd 0x9a40b548bb9176 0x2ca62ca8aa0964f 0x181410985910ad9) (w 0x2cb604f816a9657 0x2cbe10788ad0669 0x1e622f3c8bb0bcd 0x1c2245dc4150842))) (q (q (w 0x1c7a598c4a70952 0x2cce3b6813f027a 0x2cd638384770d99 0x147a59bc1cf05ed) (w 0x12a437a4b3989f2 0x12a43794b3b8eda 0x2cfe2c485ba967b 0x58a5a0c3c507fd)) (q (w 0x2d0e26384ef07de 0x28404e809f001d 0x2d1e1a9800c968b 0x2a325a4c0a102e9) (w 0x4fc0b74b4b8c12 0x2d3e2e786ca969b 0x4fc0b880630669 0x13b446d84d296a3)))))) (q (q (q (q (q (w 0x2d56304822496a7 0x2a7e0b88a9f0665 0x2d5e19780d31601 0x21a5acc4f70ebd) (w 0x2d6e05b80bf07de 0x47254fcb51153d 0x3fc01d81231102 0x2d461f8859c9103)) (q (w 0xcc25aeca2b0241 0x7c408e4b5f86a2 0x4f407d816a83e3 0x2d8e1f9808496c3) (w 0x2d2a5b2c15902ba 0x86c2b94b4b8436 0xe04284893096cf 0x134a5b5c50716d3))) (q (q (w 0x21b25b6c37d06fe 0x2db4470486d9662 0x2d465a8862a96df 0x74c1374b718c52) (w 0x71c5374b73959e 0x2ce63048b38838f 0x2dd6212842b0711 0xfb41db85b30861)) (q (w 0x9c016826e8b67 0x13425bccaa916ef 0x112c4e383eb102e 0x2df61098aec96f7) (w 0x17f42ff83bb126d 0xdfc49b860096ff 0x24de5bf85eb088e 0x79416583d90e51)))) (q (q (q (w 0x185c30a85ab046a 0x4c01a42358b5a 0x19140cf40138756 0x2ac05682310026) (w 0xd61c184328027 0xb6c48280670665 0x9aa055c63305ae 0x1392056c2430492)) (q (w 0x18c11342318826 0x14ac2d643ab84de 0x47a394c27d0c8b 0x235c3f14b818082) (w 0x26a444f4b8386fe 0x2dec316489f8b12 0x14f42dd49a98c52 0x2e161e2840096f7))) (q (q (w 0x181c2f083510c51 0x13ae46b84ea970f 0x12725c4c5890c51 0x10b41c44b8b878a) (w 0x2e3e1dd8550971b 0x147a5c8c2030ab9 0x12843164b938a8a 0xd840d68362972b)) (q (w 0x271c1ad863086c3 0x2e5e27b851886c7 0x2e663b2846d0da9 0x15425cdc09d0869) (w 0x11b434b4b9d876e 0x65456c4b9f8da2 0x119423686dc9743 0x1ba423387a89747))))) (q (q (q (q (w 0xedc51d4ba59746 0x135427888db09da 0x15342db826c91b7 0x7145254a3b876e) (w 0xe0c21a4ba78352 0xf143e64ba986fe 0x2eb623386da9757 0x21825d7c2d705e1)) (q (w 0x1b92430c2f301aa 0x9aa5d8c7a508ce 0x16743184bb380c6 0x1125dac3830982) (w 0x8744014bb78772 0x2ece5d9826e9007 0x2ee61be88fd101d 0x2c442fe84470e89))) (q (q (w 0x7bc13747458c02 0x4f44194bbb83e6 0x2efe2a48b10977b 0x2c52432c10510c9) (w 0x2e9258ac13d0572 0x5aa5e0c45b0c02 0x4f40ca4bc3827e 0x2aa25e1cbc302d6)) (q (w 0x2f1619983350432 0x14041b8838d0cd5 0x246c1b486188cd7 0x22d42d74bc7894e) (w 0x2f2620989c50942 0x1d8a5e5c58f0c59 0x17c0434a999532 0x2f362f1838880bf)))) (q (q (q (w 0xe225e7c0df0249 0x6041b74bd18bca 0x2f3a5eac33f17a7 0x3fc3884bd793fa) (w 0xd743164bd981f6 0x18925edc3f500fe 0x181c50746258896 0x2f660808bd8941f)) (q (w 0x28324f6c60913d9 0xd3c5344a0d8c0a 0x1bbe00686ee94d3 0x2ca25eec0ff1321) (w 0x84c53c4b29835e 0x227e302889e97bf 0x2b22503c605140d 0x6b45864ac98326))) (q (q (w 0x280e3028a02961b 0x236a514c6051451 0x218c5bf48db8a12 0xd8e0d7836296ff) (w 0x2efa440c1a91101 0xe443354bbf834e 0x2f5e0d88bd68cd7 0x2652481c1af1205)) (q (w 0x140452b49958a06 0x2afe0c68abe94af 0x2f6a298c5010a61 0x6bc55040818102) (w 0x2ab60048aac9543 0x202440c0051101 0x234201408187e6 0x2bda5edc391082a))))))))) (q (q (q (q (q (q (q (q (w 0x16243b14af78ee2 0x2f8e11d881497c3 0x21da5f2c4f70a29 0x105436548778006) (w 0x105437c4be78f3a 0xdf443c4be98d62 0x89c02e80bc97d7 0x2fbe46684f097db)) (q (w 0x23aa5f8c3910a2d 0xf8c1e74bf3820a 0x2fde16982f297eb 0x2fe61c2850b1289) (w 0x140ec4bfb8a0e 0x142c2dd4bfd8582 0xe443e34bff8a12 0x71442f4c018f3a))) (q (q (w 0x2fac2a74c0383a2 0x2fae0998a368a9f 0x25fa430c86102e9 0x15a427c4c0580ce) (w 0x147c1d88550980f 0x302608281968aa3 0x1f4a605cbf30019 0x2b8a606c7c70a56)) (q (w 0x19c0b54c0f813e 0x2012608c09f04da 0x7345254c13813a 0x15ac0358220982b) (w 0x277c29c42218ada 0x2b640e7819493bf 0x306604e8172982f 0x306e08281071561)))) (q (q (q (w 0x1e3a60ec2db0bf9 0xbba60fc6bf082e 0x37c0b14c218582 0x17f416b82f29847) (w 0x309e1a28874984b 0x30a62b683e70b41 0x30ae3e0852b0f95 0x1a5a616c00d1561)) (q (w 0x30be003800b001a 0x41c17b4c318f76 0x2c7e58f85269867 0x158261ac10511a5) (w 0x18cc0b84c37878a 0x30ee076816a9873 0x11a61ec21304d5 0xfd40434c3f877e))) (q (q (w 0x310e2238a1c9883 0x3441978b550665 0x15942dd4b558012 0x311e27d8944988b) (w 0x18b2587c607161d 0x179c3864c498b2a 0x90c1984c4b8b2a 0x1eec2e787be989b)) (q (w 0x1a5c2e78810989f 0x313c003800b001a 0x2c006819a989f 0x1bba628c507000e) (w 0x340ca4c53856a 0x315e2e787d098ab 0x24aa62cc4b30e0d 0x86c5844c5b89ee))))) (q (q (q (q (w 0xad41974b098c12 0x26c1384c5d869e 0x318662982f298bf 0x13ea631c02d0396) (w 0x287c3414c6583a2 0x31a6303862898cf 0x18242b64c6b8b9a 0x31be2f38c6898db)) (q (w 0x31a2638c46d08a9 0x17a25a8c60716a2 0x2d443038c6f146a 0x177c22285fe946b) (w 0xa401382f696a3 0xedc1da860098e7 0x31d615a85ea876b 0x19f262ec13b18b9))) (q (q (w 0x9242b64c77912e 0x153c5884c799852 0xbdc0e68c528a9f 0xad451a4c7b85e6) (w 0x31f65248600946b 0x265452b84690bed 0x262c0e88b1e98ff 0xcca641c4f91903)) (q (w 0x1b42642c60706a2 0x1b42643c105020e 0x1c370800b001a 0x1c3514c898dc2) (w 0x322e3d9800d0016 0x65a646c1c505ed 0x1c6a647c00d000e 0x1e4c006800b000e)))) (q (q (q (w 0x1e540de87569923 0x17f431185ba9927 0xade15b82f0992b 0x248a44cc6051131) (w 0x27cc3b94c978a7a 0x326e4fe86029933 0x2eca64ec3c50f1d 0x1d8264fc1a303b6)) (q (w 0x1c7a650c7530406 0x1c7a651c68f0952 0x3296005800d000e 0x329e347817f001d) (w 0x32a60bf817b0d5d 0x3292655c00b001d 0x1c3424ca58f42 0x1ebe3d7800b001a))) (q (q (w 0x32b63b281bd0f89 0x97c12d804f1555 0x32be13e836e9557 0x1682658c2ab05d5) (w 0xb3c0cf4cb387ea 0x65265ac50503c2 0xb6c0d680ab16aa 0xb5c17882f3005a)) (q (w 0x32de5d2845496ab 0xbcc65cc0ed0202 0xfcc0ae4cbb85ae 0x150c37d838902b2) (w 0x59422a8bc112ea 0x17842f187ab0202 0x3b45aa876d1976 0x6a43d082f3124e)))))) (q (q (q (q (q (w 0xb7416d82d70b9a 0x12840ae886c96ab 0x32ee3d583410c32 0x59465d85e11041) (w 0x2d5416e82db0b9a 0x1db40b283329977 0xb6c16b86331976 0x56403f84ce9977)) (q (w 0x14f43a24cbd82ba 0x1e8c41085e116f6 0x9cc13e81bd0f4e 0x6b43d0825d04c2) (w 0x32fe5aa87590e86 0x274a660c81d0eb1 0x190c31f86930556 0x80410181fb033e))) (q (q (w 0xb0c38e879f0efe 0x6f40dd81b70b9a 0x2bca155c7591982 0x17844e9c7ab055a) (w 0x1d643a182ab1042 0x2d5441042ab96aa 0x190c2bf85ac9983 0x147c34987a70a52)) (q (w 0x171c27a81b3192e 0x6d40de82e30f46 0x6a438e879f04b6 0x330e3ac87430586) (w 0x185c35083df0b05 0x9f41b386430c32 0x1eac17e8cc304ea 0x8942a98cc10bc2)))) (q (q (q (w 0x1db4055890503f2 0x18cc38e879f0556 0x1d0c2e682c3035a 0x1afa055cb550eb2) (w 0x32fc08e8037011a 0x241419981f91666 0x1b742e482ad0eda 0x32ec055878f01e6)) (q (w 0x18cc3a18b550eb2 0xb7416d82d70b9a 0x17fc46d86008157 0x17344de42ab890a) (w 0xee405880448b07 0x5bc066811f0163 0x236e31980fb02e6 0x2d5628685090bf5))) (q (q (w 0x10041c883c50f81 0x6f43e04cbb8806 0x32fe12f87fb0ec2 0x219657f8865182d) (w 0x29c2660cbb315b1 0x92405e4a71813a 0x13540b84cc3849e 0x331e07f816a998b)) (q (w 0x257a664c4b50d01 0x173c3f6495f868e 0x2a7e54f816e9997 0x13c1064ccd826e) (w 0x268c26e88c0841b 0x1a0a667c8c30682 0x97a668c4b9096a 0x2442106c25b041a))))) (q (q (q (q (w 0x12e46644cd388e6 0x75408182f69993 0x335e1d385f699ab 0x96c12e80170385) (w 0x336e15c833299b3 0x337628f8bbb0aa1 0x20aa66fc34b13bd 0x198c66c4ce18266)) (q (w 0x49c48346638c7a 0x336604e8170920f 0x9b22c2c3df0b09 0x339644b8ce3843a) (w 0x216215bc2b71495 0x2b3c58f4859812e 0x27d64fa84e299cf 0xc1c669864319a2))) (q (q (w 0x33ae09a88d899d3 0x17fa676c53d0bf9 0x7245c94cef890a 0x251e32c894699e3) (w 0x33ce5bd82431621 0x33d627684c316e9 0x23b447e8cf789e2 0x33ee1448ae699f3)) (q (w 0x33f607d813302d5 0x155e30d85570939 0x271a67fc541167d 0x34062ca862d1122) (w 0x340e1df83b90b7d 0x220a633c41918cd 0xb64090811d0046 0x341e0148a909a0b)))) (q (q (q (w 0x1802684c4a912ed 0x164c685c54913fa 0x27c423d84ec9a1b 0x344622481629a1f) (w 0x13b4277847d16e9 0x205c240880e9a27 0x224431085fa9a2b 0x139268bc54710d2)) (q (w 0x9f44d14d198952 0x3476206853a9a37 0x145428c83a30a75 0x162c21389549a3f) (w 0x348e171825a9a43 0xfc41c44d2595e6 0x1382693c5bd10d2 0x2240b54d2988e6))) (q (q (w 0x34b625386189a57 0x30ea697c2030635 0x30ee12f82eb0112 0x13bc27884c71199) (w 0x197c0d985ca898f 0x4b431f4d318c7a 0x23cc45b4d33825e 0x34d60fd825a91e7)) (q (w 0x13ba69bc5890b79 0x11146934d39885e 0x8f412485709a4f 0x16fc2cb89ee9a77) (w 0x109c5c649ef8b7a 0x27824f7c9ef171b 0x1f405e49399272 0x2ecc5bc4d3d8516))))))) (q (q (q (q (q (q (w 0x2de60e88aaf05e2 0x24da69fc4a71271 0x24526a0cb7f05ae 0x13dc2e549158112) (w 0x351644889a89a87 0x271c2684d478b7a 0x352e25084e49a93 0x17fa6a6c4f919cd)) (q (w 0x282c2f0854d0776 0xbc1cd4d4f8352 0x22de21688b69aa3 0x161a4e5c9cb0b0d) (w 0x10b42df458787ae 0x6d45254d538a7e 0x355e29585b09aab 0x5ac09388870641))) (q (q (w 0x1fec12d8089036a 0x22dc4e448878406 0x150c2438600916f 0x356627b85609393) (w 0x116c6adc8cf0b61 0x357e2098bc91abb 0x22ca6b0c2d305e1 0x233467a48b3878a)) (q (w 0x13b267ac8ed098e 0x10962778425119a 0x131a6b1c42b102d 0x20326b2c4c311ae) (w 0x1d142dd4d678856 0x35a62e787088e8b 0x1d9a6b5c08d04b9 0xc043794d6d8602)))) (q (q (q (w 0x35c625387d29adf 0xbe26b9c38b0a49 0x34003800b032a 0x10543cd4d7598a6) (w 0x35de27184e508ca 0x1f3a6bcc4651235 0x18fc530497392e6 0x35f612183349af7)) (q (w 0x15243b14d7f849a 0xdc422c4d818922 0x361613781289b07 0x9cc04481b504ae) (w 0x31f663e85fc9b0f 0x2efa6c4c4a70935 0xd4c1994d8b84e6 0x363e1a686f89b1b))) (q (q (w 0x1d126c8c3911125 0x18026c9c2970a92 0x138c118845b107e 0x365e16d89e09b2b) (w 0x17fa62fc21b18bd 0x9145bd4d9993fa 0x12f449c4d9b849a 0x367e02982609b3b)) (q (w 0x368622a85830b91 0x1b226d1c46509c5 0x35de6bb84e308ca 0x36963838be90e81) (w 0x12f43e98be70e81 0x1d8a6bbcd771b4a 0x1126d2c75f0a7a 0x104c3634da7877e))))) (q (q (q (q (w 0x1b0a6d4c8bb0d7a 0x18cc4174dab882a 0x36b62a28524905f 0x17f422283bb0915) (w 0xbfc3574daf8bfe 0xa2c1364db18d6e 0xb3436a4db3841e 0x111c63a42cd911a)) (q (w 0x31d629e8ced0c02 0x36d614781c504dd 0xafa647c00b191d 0x142c6344db7941e) (w 0x7e412e4db98a1a 0x36f62c789fc9b77 0x36fe1aa83511949 0x248a6e0c1bd04bd))) (q (q (w 0x36ec19a4dc383d6 0x2e562c48b949b77 0x371663482d718dd 0x371e3e785890f95) (w 0x372625088a70b91 0x313631983551899 0x18cc0d682431421 0x241128a949423)) (q (w 0x28445b885e1057e 0xe445cb4dcb8c66 0x8926e7c1bd1b9b 0x20be3198331105e) (w 0x15246e8c2970b75 0x3144647856c9ba7 0xd542794dd58c66 0x104c27344f38c66)))) (q (q (q (w 0x18cc1aa8d7c9baf 0x27f450282be9afb 0x372c11285930012 0x35f42858633066a) (w 0x18b44fb87a49b97 0x18cc1aa84f31afa 0x37661aa8c4889e7 0x34346e94ddb8c66)) (q (w 0x31be6be8c6e9bbb 0x35f631981ad06aa 0x377e36483010d6d 0x24926f0c36f04f6) (w 0x654178492584fa 0x1bba6f1c0070016 0x18cc6dc833318de 0xe1c268881898df))) (q (q (w 0x31ba6f2c633070a 0x37343514c6f86aa 0x69c6374de78d0a 0x37a6319896e98df) (w 0x3a6066844f01d1 0x215a6f5c4a70d95 0x18cc6bf4ded889e 0x37be1f584329aff)) (q (w 0x22e6319834f1171 0x37c63778c8f066d 0x32926f9c68114c1 0x37d63d08d0d0b2a) (w 0x37de2de842709a1 0x12de25d84b70d05 0x16546ed844b1bed 0x12ee14a86330e1a)))))) (q (q (q (q (q (w 0x37ca386c9b50f0d 0xfe424b4ddb860e 0xa5c42e82f69bef 0x974009825e90bb) (w 0xdbc273833b05fa 0x367437c4df984f6 0x24726cec8470f3a 0x6d45f8491d88ba)) (q (w 0x14a429e8a4b0ee6 0x2cfa6fdc601140a 0xd6c6244dfd8e8e 0x37fe09586f89893) (w 0x27f2700c9fd1409 0x128c40a4e03884e 0x1c1469b87029c0b 0x141428085f69c0f))) (q (q (w 0xc2c19e819e9c13 0x107c1b78681060e 0x103451984b69c17 0x329225bc4e709c6) (w 0xbda3a5cdf50e96 0x1a02519c25f036a 0x1a12706c4a50946 0x982707c7c113da)) (q (w 0x2e542714e1183f2 0x2e5640f87630ec2 0x185430c83db131d 0xcc46268c8e931f) (w 0x28443774e138c66 0x3752709cdb91c26 0x38562c48d37052a 0x18cc7098a4d1ba9)))) (q (q (q (w 0x116c26c8d5a949b 0x384e709862c9c2f 0x36e44968a051499 0x386e03f80b89c33) (w 0x129427283d30939 0x387610a833487a7 0x57a50dc6331435 0x85c2b64e1f80fa)) (q (w 0x215a710c6331afe 0x388e091811d0892 0x38960058c531909 0x387631983531c39) (w 0x7dc2a285490f85 0x68a0fbc1b5037a 0x18cc7094e2781b2 0x346554e13941e))) (q (q (w 0xd546f84cab800e 0x1bba6f8c63306a2 0x8c7114e2985ae 0x255e081895705ee) (w 0x31440058c970d09 0x2f5a715c007001a 0x386e0d280371c36 0x27f40208bcd0bfd)) (q (w 0xa544ce4bcd97ae 0x2f5e0708388933b 0x37c0ac807f1799 0x271c4fe8b809c5b) (w 0x6bc06c8a8f099a 0x387a717c07d06b6 0x28041c44e1f86b6 0x27f40924e3193fa))))) (q (q (q (q (w 0x340ad803f00fe 0x1bbc4934e3381b2 0x152e43189c90a96 0x48a71ac0df0239) (w 0x27241df892705da 0x18042ff85df0712 0x16621dfc86313fa 0x27261ad8633099a)) (q (w 0x69c4e483bf1495 0x152c3a443bf835a 0x27f450286010bfe 0x7bc525454b90c6) (w 0x1c0ca47498c02 0x218c3a48a4b0016 0x378e3778de29c6f 0x1ec0ad81191575))) (q (q (w 0x38dc6f189190342 0x47203dc4cd10c6 0x3417b8abb83da 0x1ee03d80d901fa) (w 0x38e606f835902b9 0xbdc00380231c69 0xbda71dc1031232 0x218c03d4e3d83da)) (q (w 0x18043a38a4a80f7 0x218c0d689ef08fe 0x390625288149c7f 0x1f2a721c075016d) (w 0x7ec18d488f911e 0xc2c17982a3033e 0x1e246bd4e45860e 0x27926bdc27d0f6a)))) (q (q (q (w 0x340425d49e58a52 0x129c4fa44bb8c66 0x30bc06f812093eb 0x3292680c7bb1446) (w 0x2ac2f34e478156 0x22a424d45e78c52 0x972454c6330b92 0x38fc3a24e4983f6)) (q (w 0x391a71fccd50a7a 0x14f44968935133a 0x391e2c68250933b 0x28146df84bb1949) (w 0xe22725c7a11bba 0x35143a54e4d9392 0x18cc5028ddd1bea 0x3d4102474b8f42))) (q (q (w 0x230a6a2c2fd05f6 0x27ec4ff4df58826 0x6044244e4f8a7a 0xbac07b8d449ca3) (w 0x96c0fc83310546 0xd1c66f4d458c66 0x15dc460841d0b5a 0x3fc38d43479186)) (q (w 0x2d8409b89ed02d6 0x5ac09b86f899bf 0xe6c27280ff0302 0x15d44aa886b080e) (w 0x147c29284f50aba 0x1e541a387990a7a 0x6d412c81bd036e 0x1df42f680891a8a)))))))) (q (q (q (q (q (q (q (w 0x1e5a1a3c7910e32 0x2241a386f919be 0x194c09843479ca2 0x38b415f40018002) (w 0x1c0c3d981370666 0x26d45b086330d8a 0xf3a329ce51094e 0x15cc1f38cdf827e)) (q (w 0x14640fc84f5066a 0x18cc0de839104b6 0x4dc6638e0e8ae7 0x2c7a707cb610e02) (w 0x3fc61d819b036a 0x27b4199816b0546 0x394e5b08633026e 0x5ac10f80ff0d1d))) (q (q (w 0x394c6c48127066a 0x194c2a985731c1e 0x18cc7288347011a 0xd1e253808916c2) (w 0x20fa329c4a71369 0x149c28f838b0fb6 0x6f42b087c709ea 0xf146a281b504b2)) (q (w 0x365272ac78d0f7a 0x394c59887090302 0x39543e685730f8e 0xd1e04483470f3a) (w 0x36563b386530ead 0x4dc4f68bd902d5 0x395472886f29cab 0xd1c3b38d950ec2)))) (q (q (q (w 0xfac05c43478112 0x57c0708117099e 0x3fc38a807502b2 0x362467e812702d6) (w 0x23472886b90dea 0x4a41a3876b0ef6 0xc043cd43478112 0xc0432987ca9b2b)) (q (w 0x35a45e34e579b2a 0x383c729870708ca 0x365472b85530ae6 0x1d822b9c0891ca2) (w 0x1d5c3798e550ca6 0x15ce2b98e510112 0x15cc707cd6d0fa5 0x394e18087788ae7))) (q (q (w 0xd1c2b98e578ea6 0x3fc40843478252 0x4dc4f6816b0ae7 0xfe424c4e5996c2) (w 0x87c2b943f989ca 0x2d84319833502d6 0x7e44a683348933 0x15ce253863304ba)) (q (w 0x1bca6ddc1671b75 0x15cc0944e559caa 0x20fc6b94573868e 0x6d43e38aef080a) (w 0x1ef41e28d451b82 0x2cc44a64d738f1a 0x35cc3e68e590932 0x18cc6dd87670f3a))))) (q (q (q (q (w 0x35ce18087d28933 0x4a42b987670932 0x36843bc4499868e 0x3d4064845508ca) (w 0x6ec6c480530002 0x1dec728825d04be 0x126438987690ea6 0x2a321a3c129068e)) (q (w 0xfec27044998c66 0x28122b9c4a108ae 0x323a546cb871b7a 0x6243584dbb9102) (w 0x49c4544dbd8302 0x11640b582e91cb3 0x149c58f838b005e 0x35140da81bd0f2a))) (q (q (w 0x13e43be87910f2e 0x60425483f89a8b 0xf1424f43f98e06 0x49c09b83f91cb7) (w 0x372c5c382be87f3 0x2d846a283f90666 0x13426a2c6330112 0x281450783f108fe)) (q (w 0xcd46f48137170e 0x351412e4dcb8c66 0x2a346dd81969a8b 0x36ee10b821f026e) (w 0x36ec1998a8d057d 0x36ee5b08db90c66 0x5ac64781371101 0x220610b80ff151a)))) (q (q (q (w 0x18cc4fe89c71795 0x22846dd4bcb890e 0x4a46e581f91a8a 0x12a418087069a8b) (w 0x22146ca83c5093a 0x2c7a6ddc127026e 0x1f2c3e283c5156a 0x6d40de83010f36)) (q (w 0x2240b580ff04b6 0x2f6c3e24ab583f2 0x7e455a825c9cbb 0x2ad63198dbb066a) (w 0xfc4222803d0711 0x18ac090811d0336 0xb54482849918d2 0x2a546f48165027e))) (q (q (w 0x36e43198331066a 0xc045368706807b 0x6926ddc127026e 0x5ac15f8de981fe) (w 0x18cc5b08dbb0666 0x36ee55a803d043e 0x36ea6e2c6331b89 0x2ad401e81f91142)) (q (w 0x36da450c1291a8a 0xfe44da83330942 0xfe63ab86330ec2 0xfe410f88810e21) (w 0x7e412e808916c2 0x4a44508db91b96 0x4dc59e849c87f3 0x3b42b94881824e)))))) (q (q (q (q (q (w 0x2242ba816b0c5a 0xcd40fc825d0abe 0x1d5c31983c51102 0x6040448e548ae7) (w 0x7e45e48b9504ba 0x207c2b98761007a 0x18cc450875707f2 0x34342ce403d8252)) (q (w 0x178412783f515ee 0x49c315862d02be 0x26d424f84a11676 0x1dc43198775078a) (w 0x1624492877687eb 0x252c24b43f98aea 0x18b42e684a10b8a 0x18cc1fa83f90c52))) (q (q (w 0x1d4c3b58e530ae7 0xf60948347007a 0xd1e4ab819b0931 0x18cc19a8ad702d5) (w 0x4dc598849a8b3b 0x4042ce4881824e 0x25ac45448819102 0x252e0da825a9143)) (q (w 0x167455ac1271141 0x167609481011102 0x4dc09f832b068d 0xd1e08082f310ce) (w 0x1dec3ba86530ed5 0x1c52440c03d0b3a 0x4cc09a85951c76 0x12742508b3b0c5a)))) (q (q (q (w 0xf143b88633024e 0x28ca59ec76b0eea 0x2cf40b58b958112 0x1de42328bc90eee) (w 0x404319888107ea 0x4a401e859d0ed6 0x2cf60938d889103 0x343612f808902d6)) (q (w 0x1dec08082f7036a 0x15c42438a249a8b 0x7e41fc8dfb0c5a 0x18cc6af825b0eee) (w 0x121e17b81b50ee2 0x97c16b88531a55 0x6d4314862d0242 0xbcc17b83f91406))) (q (q (w 0x4043198bc90eee 0x121c3bc84650ed6 0x22046a2876b0202 0xf6094803d0b3a) (w 0x96c28a81f9134d 0x34a21fcc633037a 0x162c4a04487881a 0x214e32987988b3b)) (q (w 0x220613e87d10f92 0x13dc09389af0b95 0x13e464b87950936 0x18cc3ce8797094e) (w 0x242427249a7977e 0x16fc2dd84070aea 0x6f45f8490984e6 0x26bc47f86aa935f))))) (q (q (q (q (w 0x90c508833091ff 0x284631985bb1622 0x1f044da84a70f8d 0x325c5088529135e) (w 0x9cc4d38bbf09f2 0x289632987669423 0x9cc4d38a110ec2 0x128456a48819102)) (q (w 0x1e644d3c3c5136a 0x38c2508c6330f92 0x37744208e1316a2 0x322a56acdb90d7a) (w 0x377425d88411c02 0x269a5a8cdb90d8a 0x284456a8b510c66 0x9cc4408dcb03f2))) (q (q (w 0x2206094827b04fa 0x23fc4d3c53d0ee5 0x15cc3bd84a71212 0x1d4c3bb876b0eea) (w 0xf413e82731102 0x36543ab45738252 0xc0432987d29103 0x246a47fc881110a)) (q (w 0x28463b3881f06da 0xc043e748ff91fe 0x113408f4ad58ec6 0x1fd42af411f888a) (w 0x37144548575024e 0xf1425d882f0546 0xc043cd87cb0d92 0x298225dcdb90c66)))) (q (q (q (w 0xc1c2718cd31c1a 0x207c3b287f586da 0x1d6c38787550eae 0x9cc56a84bb105f) (w 0x4a447f827b04fa 0x12ee01e85731cae 0xbd22b9c3910a31 0x3d46bd42f593f6)) (q (w 0x17246d085d701ee 0xf1c09383330546 0x1cbc25388ef0936 0x18cc3b187d10f32) (w 0x267c30a45d784fa 0x145427a89450aea 0x14a429e8795037a 0x129c2ce890913fa))) (q (q (w 0x9ec319879d0d7a 0x2b1a47fc27317fe 0x85c2c6833519be 0x38ac2ce8cdf8c66) (w 0x2ffc29e85490d86 0x34ae5ff87449a53 0x34aa6a2c4a71211 0x14a4695c5bb0b1a)) (q (w 0x23fe47f8273135e 0x197c19981b31459 0xb0c24d8a5d024e 0x34a43d68727094e) (w 0x9cc319853d107e 0x34ac2a9827b04fa 0x23fe2eb827311fe 0x1024206845d0d01))))))) (q (q (q (q (q (q (w 0xb0c5728a6113e6 0x337c28b849104ae 0x369429e85490722 0x1d9c2ce8d450a52) (w 0x1c3c3aa86b70eae 0x9f413988ff0eb6 0x2b5212bc5d704f6 0xc043e245d784fa)) (q (w 0x119422948ff935e 0x14a46a287d31802 0x197c52e4cdf91fe 0x323c2e582c30366) (w 0xccc19a82a3042e 0x1ccc253849b024e 0x150418087d30f72 0x9cc5ff85530c66))) (q (q (w 0x35146b94d298a1e 0x22045088cdf1a52 0x4a401e82570bae 0x116c46742578976) (w 0x34ae4f989af1a53 0x36e42a28a8d1499 0x159463585c49abf 0xe2c6af851d09ea)) (q (w 0x1f0c70c845b08a6 0x31ae3b187991a56 0x16242a48b87191d 0x372c10b8c6b167e) (w 0x2640b54c6b9b72 0x2b526afc0ff1a57 0x31ae139827d18d6 0x34dc2c483b71351)))) (q (q (q (w 0x36e46358d7b967e 0x9cc094863304ae 0x1de212bc4bb007a 0x14a418089af134e) (w 0x269e13e87771a8a 0x1dac4d38d7b0ef5 0x95c3b887530eee 0x9f413986330976)) (q (w 0x33a212bc129007a 0x65a25dc36d06ce 0x242c0b582bb0132 0x126c0938333066a) (w 0x1ddc45e87d1094e 0x31ae080827d0c66 0x255c639813702d5 0xbcc17b8c7503b2))) (q (q (w 0x29d2674c101177e 0x1f2a53ac79b08ca 0x26d43d8872b0976 0x129c2948a750e1a) (w 0x1f46ba470d9a8a 0x1f1c0af8a1b121e 0x27cc250886d024e 0xf1423289b5093e)) (q (w 0x1b2c3ce87cd0fa6 0x13e41398bff0e1a 0x1c36080827319d2 0x31cc011870b1c75) (w 0x38fc17b81d912ae 0x1de24abcbff177e 0x1dec4ab8a1b8976 0x1da43b786b90ed6))))) (q (q (q (q (w 0x9d4139870d0e26 0x31ac080827704f6 0x1c36094803d04ae 0x7e44abc08904c1) (w 0xbdc19a816b036a 0x29d60808633068e 0x38c42ff844f0241 0x167450d8d8993fa)) (q (w 0x1dbc35c876b0ef6 0x1c3453a87130ed2 0x9cc0808c6b17fe 0xf413b827b04ea) (w 0x1a32386c2570252 0x5ac48582bb0132 0x22f445081270666 0x40413e86330eee))) (q (q (w 0x1af46e489b49437 0x21046c44a758c66 0xbcc1518a7518d7 0x22825a8cbff16a2) (w 0x18cc3628a751362 0xad462582249363 0x49c19983351216 0x18cc5a889b11142)) (q (w 0x2286080827b04e6 0xfd43bc84650fe9 0x1c4c3b4876f0ed6 0x95c3868a1b1142) (w 0x2ffc6bd8129007a 0x18cc12b870d1436 0xf601e82730252 0x95e3cb85770f31)))) (q (q (q (w 0x95c20986530f91 0x17342ff845b09c2 0xfd62538d2d0c36 0xd4c1a785451ba9) (w 0x1fd637c87950e1b 0x2714382870d0f85 0x14a422d83f90fea 0x17342ba85fd0bfe)) (q (w 0x6042538d2d0c36 0x1c3619c886306de 0x294c69685831389 0xfd438687630eae) (w 0xa7c61d43f58672 0x115a14fc63304b6 0x128c335829f05ce 0x180422d84e1094a))) (q (q (w 0x104c09b85b10a52 0x1f443ce870905fa 0xdbc0c083f50ece 0x12621fac5ed0672) (w 0x6241b7458398a2 0x1f8471981a08e1b 0x2dc06080950132 0x1fd64fe807f007e)) (q (w 0x17fa1fac3f50251 0x214c3e48dd50fea 0x15d409b8353069e 0x17340c0861b0e0a) (w 0x1f442538d2d1272 0x9cc13e88bd0f6e 0xfd619c812907ea 0x7de01f829703ed)))))) (q (q (q (q (q (w 0x214e37c834f1921 0x228624889af1c55 0x1bcc4d8c9af0e01 0x214c450834f1437) (w 0x138420385bd048a 0x17fc294854908b6 0x17342ba8ced0bfa 0x218c2538d2d0c36)) (q (w 0x1ce253ac3391ca2 0xd4c1a7829f03ee 0x62438486cb026e 0x29d43b3836f0302) (w 0x160a0fbc5a30672 0x4a22c1cc8f0016 0x26c437c41f783ee 0x24e429481810de6))) (q (q (w 0x93459885bb16f6 0x214a53ac33906a6 0x351429485491142 0x29d45ff8143069e) (w 0x286c42948a184e6 0x6a40c085290a7a 0x2cc41b289391212 0x9cc19c8a751142)) (q (w 0x16f40c086b490a7 0x93459887091143 0x1fd45104a1b86a6 0x2ffc09b834f0e72) (w 0xd940c08d968feb 0x286c3fa8b310e12 0x9ec13988530d96 0x7de1fa812903ee)))) (q (q (q (w 0x30c21facd6f0e0d 0x16c23fac4910602 0x15fc209846313be 0x1ccc3e781bd138a) (w 0x2712429c301053e 0xb3c4298763103e 0x129c696861b0a0a 0xdbc0c083f5026e)) (q (w 0x1fd40ef8e0f1102 0x6041fa8353069e 0x214e2eb833906de 0x374250dce5107e9) (w 0xc0465686c90a82 0x78c2704a75853e 0x29d435b881f052e 0x1fd4253861b0aea))) (q (q (w 0xd4c1a7836f0312 0x383c19c8a1b026e 0x286e232870683c7 0x101c272818109c2) (w 0x29d61a9824d0b7a 0xc0466f8541185d 0x286c1a7827317fe 0x101c27284e10302)) (q (w 0x29d46a285750b7a 0x129c50888810c36 0x78c70782730672 0xf409481f710a6) (w 0x1ddc676877283c7 0x116c29489c507f2 0x15d43bc85ff0bfa 0x17343ba861b0602))))) (q (q (q (q (w 0x269c69684a70ca6 0x78c3a9876b0ef6 0x78e01e83390252 0x173422d89bf08a9) (w 0x16c429485fd0c02 0x60438286f90826 0x60465741f786de 0x7dc19c87630de6)) (q (w 0xfd21fcc3570672 0xce41fc865397a6 0x6f46f343f986ae 0x2c003800d0a1e) (w 0x1ac2429ce2b0b06 0x17f43118dd30e1a 0x1bcc37c88530a92 0xd541ab83510672))) (q (q (w 0x12444298c90934f 0x12a4271845b1442 0xd541a889a70302 0x194a4d3c3571bca) (w 0xfe44d383570672 0xbec32143f98252 0x117427284090d06 0x1ed4397876308c6)) (q (w 0x138c38281810f12 0x1e643fb87050302 0x269e13b827504fa 0x286e6488ddd0d79) (w 0x3252429c8530921 0x286c4298b518a92 0x286e1398bff04f6 0x2c003800d0d1d)))) (q (q (q (w 0x2fc02c8c409877 0x23fa620c5bd0182 0x325659f8cff0a52 0x1b2401f86b51881) (w 0x1f2a35ac465185e 0x138a617c301192a 0xfd40c084a90d6a 0x9cc13d8bff06aa)) (q (w 0x269c50d835106ae 0xd441ab835507f2 0x35744e243f98252 0x19ac22946b58826) (w 0x128c26d85b10cd7 0x17b465786b5094a 0x2bdc72981df0826 0x1d4c19c835b06b2))) (q (q (w 0x269c0fb8652934f 0x1dac3a983390eee 0xd6c5e986f48ca7 0x2cec4dc49a78672) (w 0xd6422d89b98dea 0x1dc46ee8853140a 0x1ae472989a70ed6 0x1d4c19c86530e1a)) (q (w 0x1bd459d88a08ca7 0x281457b835b049a 0x394c3b88b5113fa 0x9ec3bb86b91082) (w 0x1d4c329827304fa 0x78c01e812907f2 0x22f4485868c83c7 0x13ec44b81a087f3)))))))))) (q (q (q (q (w 0xfe46748c7503b2 0x31cc12f827304fa 0xc940da816b0112 0x219c08082f305ee) (w 0x78c01e81290c66 0x1ce46278d2c8ca7 0x228619c8353069e 0x6d40b5808904bd)) (q (w 0xc9617982f7064a 0x12ec3cc4a1b8202 0x1f443e787b50f12 0x9dc13a827d0e5e) (w 0x2ffc53a8c608977 0x4044508b310976 0x225c24c44bb84e6 0x5ac1fc8b111143))) (q (q (w 0x4dc19181ef09f6 0xbcc43382f718f6 0x69c0d5891906ca 0x9cc13e84bb0352) (w 0x18cc32981011436 0x12ee0f1803d0252 0xbcc17b81ed1c45 0xd540808de51aea)) (q (w 0xf425d835106ae 0x9cc4f744bb83c6 0x271468686ef0eee 0x6d40f782d30d72) (w 0xbcc0c4845b08fe 0x24e42fe85ff05ee 0x173425381010ee2 0x194e3b583391a5a)))) (q (q (q (w 0x97468682331969 0x16f434082731bee 0x13843bb84070812 0x11942ec8487138a) (w 0x186c2ba86530ef2 0x1c4c19c84a71a5a 0x1dac080876f0ed2 0x1ec0b380b68ca7)) (q (w 0x152c0f5803f0102 0x1ae44d3835d0dde 0x1dc419c86330e1a 0xbdc09486530ef6) (w 0x12ec08082f305a6 0x1ae203dc03d03c6 0x9f413d877718d6 0x4043b8807b04e6))) (q (q (w 0xf40f186530ef6 0x2bda03dc4bb0252 0x682040c35b06b2 0x47406781511216) (w 0x20448c803f05e6 0xce438686b91372 0x2044dc454b8202 0x4744348bd69233)) (q (w 0x69c01f8a2306ba 0x1ae442089190352 0x9cc13e827b0eee 0x1ec3bc84650a96) (w 0x1dc408086530ef6 0x78c01e81290976 0x7b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,9135377725378476221837874714749569226125850320910),(26,1008923428546740368),(30,8265145743406562811962),(47,918845935957803149),(52,1126029114626760843),(55,16616688715103144019930474951534026758),(56,63778855903282),(64,9334903783892463099962),(85,9039913525041905909856),(86,130303873360038),(88,941344690694856838),(116,1103480875222524053),(143,995412625906122888),(148,1425454),(165,1115162498626862568999740453795531126563119130),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,98416089710726),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194620672491619),(224,10846928735012546469894),(225,10847144912192706764806),(227,792729753027223687),(235,819750800968704134),(236,1035923583082487942),(237,1035927981128999046),(238,1035927981531652230),(243,13282196222757367775281),(248,797230053046010004),(251,75264487410780918920962096),(258,2170465435547780508135207559380998),(260,2028384577127457100133599765872650),(261,2150183021712667094620374800023562),(262,90068884532268669761585190),(272,75566571647587284057178284),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(280,508960090381475872),(282,20771540473460427820889876541177610274),(283,819741454247182390),(299,1080992561818869838),(316,544997684566941737),(334,131953275027600),(335,67404514219383726268604454),(338,16616688732438838669006218255830958086),(341,16711950489),(345,16617053857906804222975521130776256530),(347,102266863665299),(350,102266796671155),(351,100067639189650),(352,102266662445202),(356,1675407239156613204),(358,16644489368),(378,9187523510829667762350),(394,7969948301930045579400),(402,6973711533607909457967),(419,8670974120177012269209),(432,138551150198940),(433,9335151509361906786461),(445,14794739153262386675778),(458,463914747386011655),(460,1468229559522017352),(469,70729023428980979902275750),(472,127008761258150),(474,16711819465),(479,5132066191267914193200951713833113),(485,12175328513094859710474),(489,53331481591834),(494,9224430485583491883162),(499,1126029114627170474),(506,136351656935452),(508,594263812812408563240669151281),(530,9187505493132355272849),(543,94018647244934),(579,544988887400439881),(582,136354476007576),(584,819754099772031030),(588,1058470172212674698),(603,164713282907293160644530971423526919340061),(611,9187505493132355174557),(628,1049465722005545110),(629,72846193360510996046348500),(633,626465367952390963455610060879),(636,1917155),(637,1884387),(638,14942407690241203339330),(664,2454431560583041301546289728946210),(665,819738705199775887),(668,13282196222757367775272),(669,13282196226605859799080),(678,1080992019110232232),(679,5111781311226231937892171847663784),(680,9150666051479267508390),(682,68727262240860),(683,4612167954169078308890),(697,56631426146342),(700,8892393620597372199057),(704,13429788193594314407980),(705,8670996657966157234344),(706,2515288693821595332952751874785324),(707,13429788193594314154028),(716,9335178522163913654445),(717,1135039063399415980),(718,1085496716571312273),(719,76171219020335037466517712),(720,1135039063399170220),(729,130307766091985),(747,1117024661197430831),(750,13724936103172250435636),(755,5132068674705623995634828572999776),(756,136355885252788),(757,138554908508340),(786,16443482301),(795,14351864145614343323654),(796,8389599282),(797,14499438098204019736582),(798,14315123789751604543522),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,544997684567400496),(804,3350799),(805,3186967),(808,3350807),(810,3350811),(811,14499591230488700059682),(812,14647165183078376472610),(813,14794739135668052885538),(814,12064621030353373036610),(815,3187043),(816,16980361403),(817,16949685320931284596141119062757670946),(819,3350823),(820,2150183023526277184971203076702218),(821,36271648801057306246217768),(822,3350827),(823,9335178538107838890165),(824,74957828277907669257617432),(826,3350841),(827,80273610948709),(828,75264524660127665212891353),(829,3187015),(830,1058448728514674830),(831,9335178535360200933549),(832,14942313105852063088706),(833,15052993570294320398402),(834,1035908187906162790),(835,1008927826257715356),(836,3187019),(838,1080944184179867760),(839,702641815480746012),(843,1116972981198831736),(847,2271899778577775247328590166507564),(849,1053922586415644778),(852,68009789015679290913464423),(853,58830784954447),(854,68723436568605),(857,563013732679909480),(858,9186987508797738180656),(872,684627416971264024),(887,1026919683100868776),(888,4612194984016132972623),(901,6494033123002691993736),(902,53330340872209),(904,819735405792378934),(906,837749804301860922),(909,80273610948686),(911,1008886590141939808),(913,1085489020191482032),(914,7822338331537795268742),(916,544997684567400495),(918,14899429391),(920,1053937981860438171),(922,75566497644411818020651146),(924,1135006073687965820),(926,14899396635),(928,66526963695648),(930,76171514199765414210568364),(931,9187564044322335940742),(932,9187451428493732511913),(933,344407132433973909554715939979059277209696),(934,14564253847),(936,6510010393),(983,1035926881885814886),(1002,8264925050529462878257),(1003,13429788191944845393964),(1004,95667176218673),(1005,508960089509019718),(1006,6980165699),(1007,6980165667),(1008,125359158403281),(1009,9298244509318174605513),(1010,9150621011627119288416),(1011,9150621011629736509529),(1012,9150666047626010296409),(1013,247613398214211335397839224850),(1014,544999334170386520),(1015,74962256293719262832951494),(1016,463901001410535466),(1017,2515288693821595256373964144181282),(1018,1116992775227015336),(1019,1080949679992873053),(1020,1080949679992578107),(1021,481917598943272974),(1022,4464621025927287406624),(1023,132506722082992),(1024,109962371203209),(1025,9224435015571264102539),(1026,15100723342),(1027,1139543212648366288),(1028,1044962122311065775),(1029,9335178533710799323338),(1030,1013431975909335193),(1031,1085491220154351817),(1032,1134987379708313724),(1033,837755852756664378),(1034,2028448957264014187371642338213922),(1035,1139536065151606984),(1036,139105000005852),(1037,1040432131183337622),(1038,32439284318230),(1039,1117015865104736310),(1040,136354475720800),(1041,14315123807345938333762),(1042,139105000005820),(1043,2048225),(1044,122057535996043),(1045,122056126701715),(1046,122058341294227),(1047,74961665777160492830564399),(1048,67706745750898610778406958),(1049,824241204979908742),(1050,999895334879674507),(1051,999901933358727307),(1052,32989308706842),(1053,68010231755555856700014646),(1054,9335174030110500831448),(1055,9298280537558256320614),(1056,1139543210634641553),(1057,1044962120432017583),(1058,1040432130981970062),(1059,138548934582331),(1060,68722698223645),(1061,1035930179346415677),(1062,1466484),(1063,1135035759427665981),(1064,544997684231585830),(1065,338961285071569296103060876505377711710255),(1066,1053965465020031072),(1067,116560246309013),(1068,842269899086766219),(1069,9334975834338937225364),(1070,8892267492867153510545),(1071,74962293209726508034556072),(1072,9039904497501820076174),(1073,2040037),(1074,102816619561135),(1075,102816619372691),(1076,132505715417264),(1077,132506990485703),(1078,138553498763357),(1079,1126029113016426669),(1080,1135039063399211180),(1081,792727552393306248),(1082,68727597662268),(1083,102265051635847),(1084,1135037413930401964),(1085,2028448957264014187361744988487686),(1086,1121528814205796553),(1087,481917598876090382),(1088,16644489294),(1089,977373487780929670),(1090,136355146186807),(1091,6752183929749633368111),(1092,100615380688935),(1093,8633913992245169733770),(1094,16644243511),(1095,9150639005139001606187),(1096,132506990485680),(1097,463924642386993199),(1098,8892393616199057277072),(1099,1126029114626662539),(1100,1139543212648317098),(1101,1058448728581857422),(1102,1139548159443116093),(1103,1139543212648267957),(1104,9224430507026988482703),(1105,6577152055),(1106,136355885293748),(1107,1139548159443697781),(1108,1139533313888108570),(1109,1139548160517701813),(1110,103915594293390),(1111,96218677321870),(1112,8633913992245169840270),(1113,486447588930183215),(1114,1139548159443697773),(1115,5132068672590003842837173687787665),(1116,9039909001651069100186),(1117,131947905556497),(1118,131953073455153),(1119,131951059410991),(1120,563012083009683516),(1121,563012083009585200),(1122,122057267462283),(1123,1026942225639637192),(1124,1080963428250878096),(1125,1103507267595632840),(1126,1121521666642092236),(1127,16711876713),(1128,129204361674891),(1129,100615717044371),(1130,14899667091),(1131,1085492869623087313),(1132,122056126636171),(1133,75868065115602514605138054),(1134,1117016417545855128),(1135,16712106089),(1136,123709958095049),(1137,1139548160517677269),(1138,14564253830),(1139,508960090112655377),(1140,123707608735891),(1141,100617461874835),(1142,1013431975707648145),(1143,8389402698),(1144,247613398214211335395356065798),(1145,1085497268072161446),(1146,53880029536283),(1147,563012083009732682),(1148,7674741834561635860620),(1149,1121528813870252208),(1150,1026944424662892697),(1151,9150620945654139510831),(1152,69823878608786598065922194),(1153,8892375597952793968813),(1154,1126034609567867050),(1155,85220540555338),(1156,8892375547367540883505),(1157,84672462856331),(1158,508966138500882511),(1159,1085494518957400233),(1160,436897547668758560),(1161,563003285641101341),(1162,10066550799),(1163,48383813828615),(1165,68725987016736),(1166,1010189298781429885249065123906),(1167,53332488683545),(1168,9529679895),(1169,8560329705972183711912),(1170,508966138030972975),(1171,1035928531555958952),(1172,1067476821644869837),(1173,544997684231815238),(1174,136904701575337),(1175,1121523315976364201),(1176,127558852821192),(1177,9335178535360469369037),(1178,1121530463808970968),(1179,76171514195260715071602855),(1180,9187041551993266470944),(1181,124801549918278),(1182,5132068675008003069529822743593160),(1183,76473450479742294387597524),(1184,1085497266327126161),(1185,9224218816399394660499),(1186,1126029664987136204),(1187,2271899778577775211286597128749090),(1188,436899747296043079),(1189,91812442529834),(1190,1269852),(1191,123709958037712),(1192,1126003273486450845),(1193,508963389251903562),(1194,1121528814205984976),(1195,78618235846694),(1196,15101264077),(1197,123705394077835),(1198,127005875159175),(1199,15089999657227509891106),(1200,2028448958170856148560897942634506),(1201,999920074092609675),(1202,124806851911818),(1203,67103500510853794400239756),(1204,145657470096019569166547312004427082432546),(1205,12282150963),(1206,15101264080),(1207,9224218816401273946282),(1208,57181517660239),(1209,9150521906047507890285),(1210,68727261847581),(1211,6174498845),(1212,15101296856),(1213,9224435015574619922637),(1214,5906030617),(1215,792729753094414482),(1216,563013732679901276),(1217,247613398214211334845600251910),(1218,30226244899195719585644562),(1219,2007138),(1220,2007267),(1221,15503646855),(1222,9335178533710799323340),(1223,20771540470983943131799324541116284994),(1224,122055858200711),(1225,1269834),(1226,2535581007851665260734022372622370),(1227,76171514195260714266558664),(1228,1085494518957547718),(1229,563012083009781840),(1230,41377110011421628792060406573929996384),(1231,16711876725),(1232,1121515062860415036),(1233,68723436552224),(1234,8389091357),(1236,76473782525637020488368316),(1237,9335178537559492624589),(1238,123709823844560),(1239,468430991397412911),(1240,69518990480409970572910620),(1241,66498742345067553988214924),(1242,7181402191),(1243,900817241917956230),(1245,76473708734157127096631496),(1246,16712106073),(1247,7785078807),(1248,51132592922694),(1249,1139544862318485724),(1250,508960090381549647),(1251,1139536064882999453),(1252,1139533315029967005),(1253,2515296122368525333366585419956258),(1254,15234662450),(1255,9335178537559157080281),(1256,15772401851),(1257,9298167872246663012394),(1258,1012659133566734209357168435218),(1259,14905514202091300945954),(1260,222108463186019),(1261,168800160858396484364908356664655144878146),(1262,58830449516621),(1263,2434149150677748454006948261855266),(1264,1121530454144155680),(1265,626473226376046830916977508490),(1266,132506989699153),(1267,75564763627951440673325202),(1268,9224214310052061986962),(1269,1139543212648243401),(1270,1058449279075721355),(1271,75264524628591469214933137),(1272,8892357587953002447060),(1273,6912933967),(1274,563016480384843808),(1275,14831935567),(1276,68725986992208),(1277,127558852821209),(1278,1121521666105114777),(1279,136905372786904),(1280,136905372664009),(1281,9335169526511544565977),(1282,139104932790453),(1283,1139539913106604205),(1284,16980467934),(1285,139104932921525),(1286,1139539913106481325),(1287,1139547609687875765),(1288,76171477229688576543211569),(1289,127008761233513),(1290,842273746773524627),(1291,16711876658),(1292,1139539913106366621),(1294,138554908508349),(1295,15089945614031377539106),(1296,136905372663977),(1297,972870438513459345),(1298,9297978727112177737782),(1299,117570471157442691406618630),(1300,9335137998015148269772),(1301,136354476007629),(1302,1466466),(1303,74962256293719262833090758),(1304,100067437764751),(1305,824241198402494478),(1306,5132063720527541265758797658742956),(1307,122058072866963),(1308,9335174022963675250896),(1309,70428415436174596618125454),(1310,626473226929705890196754301137),(1311,9335079445722031653064),(1312,72846340947973834312122568),(1313,117570471193480834744139782),(1314,9187582063123053093072),(1315,626473226929692370600772370637),(1316,138554908549300),(1317,102266863780006),(1318,5132031530459336558658141080158376),(1319,122058072858766),(1320,124801549918246),(1321,6973711533054597242934),(1322,8302030241399103266870),(1323,2535600816102142132265419658395682),(1324,9224430485583491711115),(1325,1116992771535577142),(1326,14315123789751940145186),(1327,1026944424931295389),(1328,14905419600110645796898),(1329,9224223320000834125978),(1330,1126002723327918234),(1331,32438814507037),(1332,990894734506696851),(1333,6715258910908740976686),(1334,6509797402),(1335,792729752825897095),(1336,132502896590993),(1337,1058449279075868826),(1339,72846377854976078946623630),(1340,1085463729074946190),(1341,8486322025257252274310),(1342,9335178535359059763379),(1343,1139540462862303419),(1344,1139540463869198524),(1345,1085463728604979342),(1346,1044962122311000233),(1347,8892389111500186714283),(1348,123707608768654),(1349,842273196279382070),(1350,76473745627645271965343897),(1351,990895282651816076),(1352,1049465169229701254),(1353,1040428282691272873),(1354,1126003273486385299),(1355,1085497266528559277),(1356,1080963972637270070),(1357,134702389682322),(1358,75566534605449557709553712),(1359,1126021965251305626),(1360,9150670557827942441133),(1361,76170591286032248228020298),(1362,1135011021960085660),(1363,1135011021960126620),(1364,98416425255046),(1365,136123914136696357036982884273683326713862),(1366,9224214310052397531275),(1367,127005875363990),(1368,788210208669253766),(1369,8523413684433464967302),(1370,9335056907380311941270),(1371,9224137733459059073075),(1372,1040450824424702118),(1373,761200156515418260),(1374,69520097640890996886749318),(1375,2089335797133173826439968242941962),(1376,76473782561663618685304988),(1377,7785111607),(1378,1876088),(1379,1062978720112394410),(1380,29922832695026112912244742),(1381,355810761995763729),(1382,69520097640890996886749327),(1383,127008760782983),(1384,562982392168710161),(1385,100065759912075),(1386,136355549462640),(1387,94017841135663),(1388,12282282122),(1389,8486511180284925698087),(1390,1121528813870399654),(1391,122055858233491),(1392,8634121188615428358312),(1393,122056327938187),(1394,56630218186766),(1395,508963937799503889),(1396,1008892086827352125),(1397,122058341326998),(1398,9224457533572756381866),(1399,508960089509019662),(1400,62129655578671),(1401,68723436568618),(1402,8412526042313250930856),(1403,837768498281513018),(1404,122057535963271),(1405,122057535987847),(1406,8707800051580771631158),(1407,102816149790859),(1408,56826413423925238221193362),(1409,846779545692610707),(1410,842269349062525062),(1411,1126003273486385291),(1412,1058449279075877039),(1413,9224218816400871252141),(1414,1139547060938694829),(1415,9335169523759611076788),(1416,9298244509318241452204),(1417,999901931882307726),(1418,6936818044360979538062),(1419,99517547561103),(1420,1085463729074913426),(1421,1126002723126616218),(1422,122058072866969),(1423,127008760971398),(1424,75566534713545298978119850),(1425,127008760971335),(1426,76473782304935348033396906),(1427,788223954242453654),(1428,9335169526511208620205),(1429,1139539913509036205),(1430,96217603424395),(1431,9224214306203972616334),(1432,138548934877277),(1433,1008891537675518010),(1434,9150287705671201398812),(1435,100617059221639),(1436,1130531065322496166),(1437,1008908581582118970),(1438,10402898017),(1439,1139543212648366256),(1440,58829241442374),(1441,8302034744999134077076),(1442,96217066496016),(1443,68915745429565822809120915),(1444,999895334879674503),(1445,1058470169796796554),(1446,122058341269643),(1447,1134986279055695888),(1449,9298172445126060310684),(1450,16711983320),(1451,56826413423925238221193367),(1452,1035927977034801206),(1453,53199082445646305766228104),(1454,9150593979586679324820),(1455,9335178504020361101482),(1456,102814606057614),(1457,995390085313699978),(1458,56825859908998741122744458),(1459,9224430507025579335855),(1460,15504023778),(1461,1892581),(1462,138553297805468),(1463,1135030816055304348),(1464,76473782561672416254722220),(1465,1040455770549117063),(1466,1026944424327389329),(1467,96768768532615),(1468,127005875372207),(1469,1121528814205984944),(1470,9224457533572756398253),(1471,1121530463741853863),(1472,7969898747490334834833),(1473,76171219020334487710736585),(1474,58829241442318),(1475,1139547610761617589),(1476,9335178535360469491900),(1477,58830046748698),(1478,1085492868750647441),(1479,1117024664621359272),(1480,486447590205251631),(1481,1121523315976249510),(1482,824241204777844783),(1483,58830784872486),(1484,1116992773347287094),(1485,8855378519866314449039),(1486,1117024664621293736),(1487,9150269687976908865625),(1488,100615112966278),(1489,123155503849561),(1490,136354475475033),(1491,102266863739049),(1492,131955691233424),(1493,1135035757279961163),(1494,83569393999950),(1495,134702456807590),(1496,1053965468308422745),(1497,96768768655499),(1498,626471413208890032881357258924),(1499,941344690761965702),(1500,8892357587953002291353),(1501,128104850071694),(1502,6899906527521399718022),(1503,9298280541963685331113),(1504,127558382452825),(1505,842264949606695046),(1506,75564800543955386132258950),(1507,68727262158936),(1508,626473224678613065227280441392),(1509,5132066194896241358714656441737369),(1510,75264044905142118004236433),(1511,972877035851686024),(1512,9335156008563756302517),(1514,53330273763357),(1516,84122774093878),(1517,463924093235093521),(1518,122056059527303),(1519,1085496714558021774),(1520,9335119983613550919734),(1521,18112759891526742782501747786997104674),(1522,58830852251686),(1523,1134986279256858705),(1524,702640713217220636),(1525,122058072891539),(1526,579418809391159452893722058894),(1527,9187505493132355174604),(1528,57181517504550),(1529,12282405011),(1530,14027415690),(1531,103916131229846),(1532,137454725931234),(1533,16779141349),(1534,69520097627382948394500263),(1535,16175112368),(1536,138553901154375),(1537,614091105974070521880817033383),(1538,792729752087707787),(1539,16846184619),(1540,824252750187544710),(1541,1026921331898515603),(1542,9298276032309361516649),(1543,122057536020619),(1544,96768768524427),(1545,123706803404945),(1546,1040433780786364585),(1547,100617059188874),(1548,122057535963281),(1549,824254949210833034),(1550,136904768463029),(1551,1008885488952279121),(1552,6863013053118949802130),(1553,8117414168678488023180),(1554,1121523862846480534),(1555,563016480049291293),(1556,76171551088751611135492266),(1557,9150639029324163661929),(1558,564555066033151200969620537478),(1559,5132063720827632812736974523129903),(1560,1116991675178483832),(1561,12282282119),(1562,12282192019),(1563,58830449401898),(1564,16845586574),(1565,8412526040113757782044),(1566,1058442681200779430),(1567,1049431082355728518),(1569,138554908549309),(1570,8892389116999019921579),(1571,1126029664987168972),(1572,9335178533709792256157),(1573,76473782579687361432944813),(1574,9335119977016817238189),(1575,9298276004824792498293),(1576,124806650757288),(1577,8412557571359201657000),(1578,68915413320611904489603206),(1579,1135039055613829232),(1580,1116978477884440669),(1581,544997684500291654),(1582,6899906541816393212043),(1583,8670811983992216232071),(1584,8412557571358731862166),(1585,8412557571358731853959),(1586,124806852108455),(1587,18777373921608059924081185396179214370),(1588,1139544861982556347),(1589,626472924403030990775418798225),(1590,1062978719843836074),(1591,76473708680091388559597722),(1592,8120377366),(1593,12282093703),(1595,75566534713545298776735883),(1596,76171551088751611135533226),(1597,8523422685585472848022),(1598,138555177107636),(1599,20771641892937597656624166709823340578),(1600,127008761110703),(1601,128658364096687),(1602,1139513522210095258),(1603,824242304827080728),(1604,810742502202212376),(1605,1053941280395296874),(1606,100617059377302),(1607,1026919682631098536),(1608,98967590600782),(1609,1035927975088218151),(1611,75264524642109965081100456),(1612,1035930174782824506),(1613,9187577554575086420121),(1614,123152483745867),(1615,569507430690109531080629567622),(1616,8633913996085943459883),(1617,8264843986837359870045),(1618,1008905284121591904),(1619,47153494062834282639663137),(1620,684626314707345437),(1621,8412526040113757683728),(1622,9150620988537844391975),(1623,62126433886240),(1624,265742617134940179),(1625,1135039063398908045),(1627,136354475474966),(1628,136354475729047),(1629,1053968762011246606),(1630,623989487467996328087736451217),(1631,70730646769417284110114830),(1632,100617126535334),(1633,1067467472507117710),(1634,15100756110),(1635,84672664158343),(1636,122408351372412926619615298),(1637,563016481458937944),(1638,1126021965251305629),(1639,4612194984015662899248),(1640,123315045737123898500644930),(1641,544988886527975456),(1642,127005875183751),(1643,544999332492484681),(1644,122057535996049),(1645,9224218816401206624403),(1646,74962256293718159898493070),(1648,122056328028307),(1649,1058442681200525451),(1650,9224430507023834407051),(1651,127008760971407),(1653,122056327962763),(1654,136905574195431),(1655,136905574064281),(1656,1121523315976298665),(1657,623997044324487282614945054891),(1658,9187505493132354756753),(1659,8412728729588001382545),(1660,8412728729584041926801),(1661,62129386938385),(1662,86321931640974),(1663,9335137998015349260457),(1664,614083547826194916945689714808),(1665,132504641470601),(1666,57128423454842468250599568),(1667,1049465169229701263),(1668,6510043165),(1669,9187564041575570153625),(1671,9187564041576979874012),(1672,8117544790661948219532),(1673,8412728729588269785233),(1674,76473745654666872280039645),(1675,9335174030110232223920),(1676,53331682918429),(1677,563012079788089376),(1678,891353100192605840606174502952),(1679,108807751488354105707266086),(1680,9187564045425673085073),(1681,247726020273496106),(1682,4611951761045194137642),(1683,8892357585753643548848),(1684,16710967385),(1685,84672462856327),(1686,68727262158908),(1687,481918149437308975),(1688,262474119626483820735846744098),(1689,14942159969718018203654),(1690,265738769448411174),(1691,1139543212648169648),(1692,1085491220154384529),(1693,1126029113016328365),(1694,7674633759716256391310),(1695,1121465033202040864),(1696,76171514195260715071594663),(1697,7181492274),(1698,1085495061934514225),(1699,76473782548159417946702000),(1700,76472970814850733650313416),(1701,121502545084448),(1702,128658363957391),(1703,1139547611030405301),(1704,13423403159),(1705,1085494517279621265),(1706,102266863779879),(1707,544997684231667760),(1708,58830784905258),(1709,1121515062055010352),(1711,84672664182919),(1712,103916131229862),(1713,9335079445721964486801),(1714,75264524628598619127914653),(1715,1013431975439179921),(1716,1134992876125462556),(1717,355810761995796497),(1718,138550679928953),(1720,1135043453593067613),(1721,138555109113911),(1723,9298275991628773335072),(1724,68727597703200),(1725,76473782548158868190888112),(1726,9335169516612718272666),(1727,1067475719784079514),(1728,75264229273503114548084790),(1729,548886),(1730,96768164479022),(1731,3288653839),(1732,9187564041575570022550),(1733,9298280541963685273649),(1734,9224214307853240082586),(1735,85770296213565),(1736,463924642990972975),(1737,76171514199763211429159057),(1740,1121530462936334489),(1741,1121528813870096557),(1742,76171513816885218781913120),(1743,211690075019395083),(1744,16710516758),(1745,66526963793952),(1746,9187527987483609186358),(1747,1049431081818857606),(1748,131951059804241),(1749,8486150848334338334799),(1750,1121523314097201318),(1751,1121530462668038296),(1752,100065759854608),(1753,842269349196734606),(1754,824254950418817166),(1756,139103590383803),(1758,85771571437601),(1759,9335061411529963667552),(1760,463901001410535438),(1761,70126220951324129169359015),(1763,9335169524304802873450),(1766,58830784946214),(1767,481941790279524399),(1769,1121528814205477009),(1771,508960090113040416),(1772,9335178533709792370861),(1773,2454419175439955638654474094239778),(1774,76473745654666868521377937),(1775,136351656837136),(1776,9150404794860983148576),(1777,8412539555310954938514),(1780,815235655328219274),(1781,1134986277444886544),(1782,134702188167317),(1783,1008927826593251472),(1784,76472970810329540158881946),(1785,2028448957264014187371642673815586),(1786,4612194984015663063088),(1787,50582971342863),(1788,136129065280563139331542277205592360755214),(1790,626472924403062515974219817094),(1791,85767141941275),(1793,75264524628594220208431249),(1794,16617317571322822177610533002272899106),(1795,76472232728879262314872860),(1796,8121000024),(1797,1349331213576464447316366394652709739617845265),(1799,138555109589116),(1800,94011398602766),(1802,5132046387855612792625309716643985),(1803,9186987508797805371440),(1805,5050835029075294958089355629019274),(1806,8228090125123071459467),(1807,9335043388333347782801),(1808,8670987650767372263578),(1810,626466575550026989830371754123),(1811,6383280598767641903238),(1812,1103507265045233832),(1814,616563055272628420332066381969),(1815,626472921893954028532791402641),(1816,9187564041576107311257),(1818,815237854485725320),(1819,75263602102220656737616018),(1820,9335043392731394293913),(1821,8412539550911901671559),(1822,100616656568457),(1824,16617317571325240029249762260622311458),(1825,6493961058811382947976),(1826,8194546611268836098462686407680034),(1827,72846451448269549845430412),(1828,265738769448411150),(1829,344407132433973909554715935475459649839200),(1830,76472970810342185415057565),(1831,136905372786914),(1832,68725986689053),(1833,136351924568119),(1835,136351925583930),(1836,1139533313888968754),(1837,7181295642),(1838,74961886858866202125918225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520326,get4 s2520326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48203dc1351215 0x139a0f1c47f01c2 0x1e7420984e51c2e 0xf2c47744bb9a36) (w 0x186c34482010afa 0x129c31e8ccf1a4a 0xf2e38c87910f3a 0x2b0a2a5c203186d)) (q (w 0x7ec69246538b9a 0x17aa1e5c79d0796 0x27f403f816301be 0x14a42fe8601088e) (w 0x1ad42d884a11bd6 0xbec43183cb0826 0x12ec0c4836905fa 0x1ad20b1c129007a))) (q (q (w 0x58c3ab8767094e 0xa5423f89ee82c7 0x6242e686bd0bfe 0x1e641a089a31a5a) (w 0x27f225dc8630f3a 0x1a262ff894707a2 0x129c48cc5cd0c36 0x269e43187b51a5a)) (q (w 0x26e603e82951c8d 0x34b425385051231 0x34940c782031233 0x218c17d82fd0682) (w 0x2346fc4a1b8456 0x1ef439b86cb17ce 0x78c0b2815894eb 0xa545a8c9ef01c2)))) (q (q (q (w 0x29d25e9c86300fa 0x2f4c53ac6cb0312 0x42c25d8a1b0fa2 0x7ec2e686888977) (w 0x186430d86898406 0x1e7425383411a4a 0xbec17e87190f22 0x4cc70d4a1b90c6)) (q (w 0x38b42138167026a 0x31064318bd7979a 0x63c10181fb1231 0xf409483411a4a) (w 0x218c6c9491990c6 0x31d45eb873898eb 0x24643e88a7517af 0xbec43184bb1436))) (q (q (w 0x4a401e810b05fa 0x2f4c5eb44bb82c6 0x31046c049198f7e 0x173435b8bd30bfa) (w 0x129c1a086190e1a 0x58c25d87670ec6 0x34fc3ce4163807a 0x244623189108977)) (q (w 0x34fc3e8891914e9 0x42c1b3836d0976 0x59c65e4a7584fa 0x101c06080bd0236) (w 0x11fc4fe84e100fe 0x34b42e685ff08b6 0x30643186c7094e 0x14a429e89af0d85))))) (q (q (q (q (w 0x1a3208dc27b1a8a 0x11fe0058007001a 0x2d465ff807d16a1 0x4a40b18a750079) (w 0x15d44a08bcc94eb 0xd045a8861b1b02 0x1d8c35b84a71a8a 0x9ec53a875d0ece)) (q (w 0x4a40b1827304fa 0x60437c4163807a 0xbec35a86889283 0x349430c861b05fa) (w 0x1bcc37e86ed0df2 0xdbc0c087090dfe 0x6046ce4689908e 0x14a44d84a758df2))) (q (q (w 0x1bcc382890916f6 0x186c49c85750302 0x1c22484c27d04e6 0x1a2453a890912ee) (w 0x4a40b188471662 0xf044774163807a 0x7e410187cb0ae2 0x1a263198d250602)) (q (w 0x1a0c6fb8e490c85 0x121c18585d90812 0x1d5440f876509c2 0xb3c2ba86890e1e) (w 0x129c696861b0a0a 0x129470246898682 0x24264e285370a6a 0x383a4d8c4f51145)))) (q (q (q (w 0x58c44086898d12 0x23ba53ac129007a 0x26d45a8c69f0786 0x101c4fc84e108c6) (w 0x14142ba878b0b7a 0x129c696861b0602 0x28446b982730682 0x175e13e82750bae)) (q (w 0xf40b1888114ea 0x194c31541638252 0x17fa53ac6331423 0x2f4e4fe8bcd8ca6) (w 0x1be453a8793099a 0x24725ebcbd50eae 0x190c27184e51222 0x1e2448ec2fd06d2))) (q (q (w 0x310635a872f0f6a 0xf8424e804b00e5 0x26d434185810786 0x12e26f846308ba) (w 0x1ce19d833d1881 0x214c2ef89c91c61 0x116c5028a210bfe 0xf861b4886309c6)) (q (w 0x12c1b8837307fd 0xf84039404b89be 0xf862508a1080e7 0x2b22039c63300e6) (w 0x4bc09681fb01ee 0x22a418d8da10b96 0xbf42c0c2fb055a 0x2472039c0731423)))))) (q (q (q (q (q (w 0x1284508833b067a 0x1bf437686f714ea 0x1d82039cbd500e6 0x15d4459892517c2) (w 0x1ad471887629423 0x18b42ef84a1099a 0x1d743798a110c52 0x18cc5ea8bd700e6)) (q (w 0x2782039c129007a 0x134437c85df0302 0x345c42084a1138e 0x1d5c3cc86bd14ea) (w 0x1e2440a49e18f26 0x214a40ac72f0f6a 0x205451085bd0b2a 0x101c2048b55140a))) (q (q (w 0x1394488845b08ba 0x9cc19d836b09c6 0x214e13b827504fa 0x278442982770b01) (w 0xf84139827d04f6 0x351c3b143e18c66 0x27841f08a110eba 0x1cc139827d04f6)) (q (w 0x58c01e81290c66 0x15d4329862880e7 0x24721f0c633124a 0xc043c587b90e66) (w 0x371a2c0c33b067a 0x18b42ba88b30602 0x1fec6e348538c66 0x138447f8df7116e)))) (q (q (q (w 0x1a7434a804b0a76 0x196432b86430c8e 0xbf41b78bd50c66 0x1f3c39987b905f6) (w 0x271c1ce870d0d92 0x12842c08301158a 0xc6a025c60d10a6 0x7ec12d853b85c6)) (q (w 0x12842c083f50096 0x2f5444083e110a6 0x17dc4f284e08097 0x18b43b185cd0942) (w 0x1d945088bc90c52 0x2204319804b103e 0x1ee43998df28097 0xf8622e84090f16))) (q (q (w 0x138c272891108ca 0xf822c0c33b06d6 0xbec27184e51222 0x214c250836d0602) (w 0x2204025882f04fa 0xf4094816300e6 0x1ce04480bc8097 0x15d42ff8e030b79)) (q (w 0x218c30c861b0b9a 0x66466a84fa82c7 0x211c3e681350932 0x49c61a831d0682) (w 0x97c0fc808902d6 0xbdc0da888704b6 0xf8608082f30546 0x211c3e889190d95))))) (q (q (q (q (w 0x30438246478682 0x1d12060c7d10d5a 0x1d1c1c186011206 0xa443180c11b12) (w 0xa8c18e812702d6 0x191c08082f705e6 0xf84139827d04f6 0x306025803d0252)) (q (w 0x138430d8409128d 0x104c48485b087c3 0x6644dc8e3a8c8f 0x5ac67e86cb026a) (w 0x97c0fc8089011a 0xbdc17981b504b6 0x1f443ce87bf0202 0x1f343e984650c8e))) (q (q (w 0x1cdc3de878d0f3a 0xcf419d8341108e 0xc7232cc101110e 0x6d4151825f122a) (w 0x196434ec2f705e6 0x128c34146598202 0x190c2c08911094a 0x1cdc3de878d0f3a)) (q (w 0x9d419d836b0682 0xdb44fa458184ee 0x5623a2c79b0f3a 0x38403e83c3120e) (w 0x26d43838d010d3e 0xe240c0845b08c6 0x109c4fc84e509c2 0x1f3c2de8891080e)))) (q (q (q (w 0x129c3c587bb0d92 0x16f440a40e18aea 0x176427084070812 0x38423284870bb6) (w 0x34b430d85050aea 0x138a070c273094e 0x2444340448786da 0x1294251836d1c8a)) (q (w 0x1f4c2ecc465090e 0x1a7e39b87bd0f1a 0x9dc2c0874501c2 0x196413e827504f6) (w 0xf409480c10202 0x281471b40c18096 0x2241df8bcb19fa 0x221c12f86f90f2e))) (q (q (w 0x17b4562831117aa 0x38608082f7036a 0x9ec3cc8c6b0d79 0x404070827304fa) (w 0x5aa070c5ed158a 0x6d412f80891cb2 0x40417982a305ee 0xc5c4ab816a8b03)) (q (w 0x3232cc8a9024e 0x13ec5f98e2f039a 0x1c1401484990d1a 0x4ac0fc816b1216) (w 0xc7418d87c9024e 0x2b1445e86591a5e 0xa8c17b81b50bda 0x196613e810105e6))))))) (q (q (q (q (q (q (w 0x17b45628c6b0d89 0x18b42038d4a8f1b 0x205631985891a6e 0x4bc09680911591) (w 0xf1419082610ac2 0xdac40a878d0406 0xa8c17b81b50676 0x9ec13a827305e6)) (q (w 0xa43a3481584ee 0x1e340938b3f02d6 0x196440a8d2f063a 0x3842c0827304f6) (w 0x40417982a305ee 0x96c18b88a881c3 0xbdc17981b50546 0x1606080869d0202))) (q (q (w 0x139c34085cd19ad 0xd9c1b68e450c56 0x121c25084a50946 0x1c643c8879b08ca) (w 0x34ba32cc6330efa 0x2aec006481592d6 0x12640cd8bf301b2 0x5ac48587050052)) (q (w 0xc6c093812b03f2 0xbdc17982a3063a 0x121a417c7b70202 0x20bc2c8862d0942) (w 0x11941b388150f92 0x40431988bd0f9e 0x1cac2ec448784fa 0xd9c3e587870f62)))) (q (q (q (w 0x2ffc1b388151af6 0x16041398659090e 0x30407081010c66 0x12e01e81290096) (w 0x1d5c17e82fb0795 0x129c3e640c18f32 0x17f4621860081c3 0xf2e20985b10a52)) (q (w 0x1f443e482031a49 0x2bba1e5c3cb0ec6 0x21bc1e083e300e6 0x27f41af8083048a) (w 0x14a42fe860105b6 0x104c35a85b11bd6 0x1ce43183610c66 0xbf417d81fb134d))) (q (q (w 0x1d8c3e8872f1a4a 0x3041e5855300e6 0xce41b781890622 0x30650d875680e7) (w 0x7ec2e689bd07c1 0x349417e82fb1a5a 0x1f343d8872b01c2 0x18fc33943cb8ec2)) (q (w 0xb8c0f0830f0eaa 0x2440c882c50192 0x34bc18f825b011e 0x251a162c2030ff6) (w 0x63c0fd861b0a0a 0xbf469284a71a5a 0x26bc41f448785f6 0x1b2c21385b90a52))))) (q (q (q (q (w 0x168c1b78189090e 0x13d44b8448787a2 0x16e411085291b4a 0x1adc2ce8427048a) (w 0xc44319858b090e 0x168c1e5836f0312 0x92c0ad43cb8672 0x113c225816506be)) (q (w 0x38c42ff81e30bc6 0x30416283cb13fa 0x42c43180730b46 0x17b418883610672) (w 0x3061568d2e80e7 0x1f44253836d1271 0xdb425d43cb84fa 0x12ee4d787c0890f))) (q (q (w 0x1f346a285290a7a 0xab451245818ec2 0x160624385811a5e 0xce408d84a702c5) (w 0x16745e9411b84e6 0x2ffc13d811b0d96 0x24ec4a2411b84e6 0x14a46d285750722)) (q (w 0x129c6a2859d0c36 0x160408d87670d6e 0x9f413d83cb090e 0xce4319807304e6) (w 0xf940ad40738252 0x242c43780d9079e 0x2dec45e87c907f2 0x92c0b5802903b2)))) (q (q (q (w 0xd7c09381a7049a 0x9f415182d3063a 0x205417b82f304e6 0x18cc03981010d3a) (w 0x4a418883610672 0x22042eb868880e7 0x129c2ed83e08237 0x1cbc3da8465178e)) (q (w 0x2d420b1c7cf0fa2 0x27e423284630f16 0x15d42de840709c2 0x129c696861b0a0a) (w 0x9dc3a281630d3e 0x2054139827d04ea 0x1cc08d81010d3a 0x12c19c803d0252))) (q (q (w 0x80c6918d2e80e7 0x58e0c084b68237 0x218c311858f1b31 0xd7c4d8822086bf) (w 0x1be408d835b0f2e 0xce418886330eae 0x128c252866a8797 0x104c35a85b11c2e)) (q (w 0x322c6ee87c907c3 0x1c0c17e835b06b2 0x6242f687610d8a 0x121e19c886306de) (w 0xf8225bc8a30d6d 0x228c3b143e18bda 0x88427a83e10b03 0xf860ef83110c66)))))) (q (q (q (q (q (w 0x13d41f08dd3096d 0xd6c1ac82210b06 0xc441af88630c66 0x366c27d8aec87c3) (w 0x1c0225bc633047e 0x178427a8ced1b22 0x7dc25b835d0442 0x121c1af83e10de6)) (q (w 0xdbc0c483cb058a 0x4a4085863317aa 0x7de2f683390622 0x7dc162c1010d39) (w 0x32420fbc3390252 0xc7c5028dff06b6 0x21046ee820313fa 0x1e4c35e87990f2e))) (q (q (w 0x22cc3e443cb8672 0xf842c98d9887c3 0xf8628585750c46 0x3063e480c10ec5) (w 0x1d7a243c4bb0ec1 0x22cc3558503054a 0x5ac0768d83090e 0xc7c18d81270322)) (q (w 0x22412a808f0122 0x2dec29484071976 0xf8406085bb0b7a 0x30613983390796) (w 0x18cc361859d188d 0x16241398b7b04f6 0x2b946c38516854b 0x14a420382a50722)))) (q (q (q (w 0xf2e1398b3f1a6e 0x18cc2b6823f0441 0x160427a835f07c3 0xd7e13e83110796) (w 0x6f44a2852914a1 0xa942ce8589167e 0xd7c3ab86bd0f32 0x9f413986330182)) (q (w 0x30613b827b04ea 0x1c12152c78d0f91 0x22f4417812b077e 0x5ac01482a51bfa) (w 0xc4440a831d024e 0xbdc13d827d04e6 0x30408082f30546 0x7de094833903ee))) (q (q (w 0xa963e583010ec1 0xe4c09782a91591 0x2d0418f80c90ac2 0xa941018d2f078a) (w 0x9d413985bd080e 0x22cc442435f84ee 0xce41af85751422 0xd7e13e8ad51102)) (q (w 0x207c1e5c36d09cd 0x34dc1f084071362 0x2b5413983110b12 0x12221afc27d06be) (w 0x288c08e842d0892 0xd64645803f10ba 0x11940b1870306b6 0x1e1c3d8872b0d8a))))) (q (q (q (q (w 0xbe2243c7cb0f2e 0x288c42f851b145a 0x12de27a8bff0d92 0x101c25b84650795) (w 0x2cfc69b8a0307c2 0xf2e13984870b12 0x11940b1835b0e09 0x1cbc3da8789105e)) (q (w 0x22f43e787990f92 0xd7c08088150796 0x9d413e83390622 0x7dc094827704f6) (w 0x58e01e804b00e6 0x23fc1afc6ab0ebd 0x14a42a08407054a 0x30ba1e5c5bb0b7a))) (q (q (w 0xf2c2ba8a111166 0xf2c14b8dde8797 0xfd41ad83590fea 0x25c43af43cb9102) (w 0x2cfc6178cff0a52 0x13d41f044878aa6 0xf2c14b8589090e 0xd643fa88810622)) (q (w 0xf2e6ef83f506b6 0x46e180811b0f95 0xc1c323857b1249 0x207c3b287630ec2) (w 0x46c3ad870f0eaa 0x15d44d883e08237 0xc4418087cf124a 0x4bc048887a890f)))) (q (q (q (w 0xc7c12e8535025a 0x128c25281fb0b62 0x271418386470826 0x1d5440f87650ec6) (w 0x46c243875b0e1e 0x62416288810796 0x58c19c8bd506de 0x4a4025807303ee)) (q (w 0x112c6a4403d807a 0x18cc314862d1122 0x1ce06c81588097 0x1e844fe80c10e95) (w 0x1afc13e87a71082 0x2084139874304f6 0x22cc3d240c1807a 0xf8208dc5750b12))) (q (q (w 0x288c3d2885f09d2 0xe2419c88e3102a 0x46c2dd88910096 0x210406081011b12) (w 0x9f413d87a70d7e 0x1e3c3d0863304e6 0x12e01e83110e86 0xce41f08d2f0f49)) (q (w 0xc443a186330c52 0x163c2948c9a8183 0x22cc3d387a50b5a 0x13d406085750236) (w 0x2b0c45182ad0b9a 0x1d643c787430f42 0x306025803d1042 0x2f2c50287491949)))))))) (q (q (q (q (q (q (q (w 0x179a0b1c7a1077e 0x17442e241f78c66 0x102c32f86810366 0x16bc0cf863d081e) (w 0x46c3d382790e52 0x1c743cf81f70aea 0x58c3d487430efe 0xcf419d87a50df6)) (q (w 0x1a744438339067e 0x40418887430f1e 0x58e72787a28237 0x3020fbcc0b1bc5) (w 0x12e01e804b0236 0x7e43d288a102d5 0x34bc27a812701da 0x228c41c8da115e6))) (q (q (w 0x1d0c1a08633055a 0x12c3d588210eb2 0xaa44a340c1807a 0x21d430b84af0b92) (w 0x16746c487a90b9e 0x9dc3d287a70d7e 0x9cc13e827504f6 0x30408082c5102a)) (q (w 0x1d0c3d0871d0f3e 0xf402587ab0682 0x21044fe8e4a8097 0x9f413d87a70d7e) (w 0x1262060c7a104e6 0x1e9408dc1f9027e 0x6f46e7825b053e 0x9e63c787a309f6)))) (q (q (q (w 0xa7c65281b51725 0x12840938a0f09e6 0x13e464e89b5093e 0xb1613c878f0f4a) (w 0x46e12d811b053d 0xa7e17182e71b41 0xefe3d08dbf1499 0x15144fd89890bf9)) (q (w 0xb1454683bf125a 0x3043ac87a104f2 0x13e46e781628183 0x58e3c787430f4a) (w 0x26743d188cf135d 0x1afc0b1859d13fa 0x9cc13e827b0f4e 0x1d643a1878f0f42))) (q (q (w 0x16b429482f4858b 0x13e40b187a70aee 0x46a0b1c7590f4a 0xbf44ca411b853e) (w 0x237c2d685b1081e 0x17342ea8ced0f4e 0x13d42e585c5054e 0x1c7413c81630236)) (q (w 0x3043d582c50efe 0x1db43ac87430f1e 0xf4410803d0096 0x85419283348183) (w 0x1e9c599883304fa 0x1e8c63d8e4f19aa 0x18cc3d284f91a86 0xa8c43387430f42))))) (q (q (q (q (w 0x46e3b6810105e6 0x15c427d8d7f18f5 0x20cc10f889700ca 0x46c1a3816b18e6) (w 0x1db43d0863310ce 0x264c0b5411b8202 0x1e8c1c884050112 0xd5455a8c6e82c7)) (q (w 0x363213cc1ad0202 0x172443681270546 0x18cc2e789b5093e 0x58c63d82790f56) (w 0x1e3c3d087a5193a 0x46c3d481010eda 0x58e01e804b0182 0x318422d8e3d0245))) (q (q (w 0x9e63d08b0d13e6 0x173c14fc96b0b91 0x9e43d587a90202 0x9e6080878f0f46) (w 0x171415184f51641 0x2c343d585cf0b92 0x58c13c8c7b042e 0x304080811b0f52)) (q (w 0xf43d0804b0eda 0x284c486403d8c66 0x6d4591404b8716 0x46e2c989548183) (w 0x7cc0b1c23d191d 0xb160de8be484f3 0x1f2a17ac4f7186d 0x1f22192c7790406)))) (q (q (q (w 0x2fe21a3c7770406 0x18aa1dfc58318a2 0x61c37343cb9b5e 0x11fe3db847e87c3) (w 0x1e6a243c3910f85 0x1de225bc6db08ee 0x11dc35744bb88ee 0x139425b84150d92)) (q (w 0x1b0465544b789c6 0x1b340c286b089e7 0x11dc3e945819952 0x12ec36b45838dd6) (w 0x138c2538be68977 0x129c2c1459189ce 0x119c37544b7896e 0x12de25b85908b3b))) (q (q (w 0x1b8a2ebcc7b1a81 0x95c3ce45d988ce 0x1b6c0bd86f88bb7 0x1b9c0bd87048bcf) (w 0xcd22f3c5e7138a 0x39743644623826e 0x1e7412b861a8c8f 0x57c22680e684af)) (q (w 0x16942fb40e782b2 0x162411045a58c2a 0x124e1c184928cb3 0x19ae6b487ed0e01) (w 0x1472339c1a91829 0x1c62a46898a12 0x12a437c469d8016 0x1ad62a08b108d3f)))))) (q (q (q (q (q (w 0x1b6a2d2c5a509c1 0x252c17847438826 0x173c25385a48e8b 0x1d2637586e90dce) (w 0x2b9a07ec0fd11d5 0x24dc525474b84fe 0x2ff4525478d90c6 0x10844614815924e)) (q (w 0x214e37f8c3a905f 0x1b5a42ec4670dcd 0x119c36648a188ce 0x2e840ea8ad89153) (w 0x22de08389909167 0x11a2f3c5e709c5 0x233e05b80bd0772 0x23ae364808d0f35))) (q (q (w 0x2c247fc1f5187d 0x93c65940b18042 0x3a616e80e8920f 0x3872484c101190d) (w 0xd5c040413b8276 0x24561c08b828103 0x31da406c4d51019 0x135469c49198c12)) (q (w 0x24e60d48d04923b 0x217a32cc6050cb1 0x181c4f1485f97fe 0x252e28089de9277) (w 0x8224abc1ad1895 0x1446d4209831e 0x251e281894691b7 0x272a2c2c5030b09)))) (q (q (q (w 0x6bc4f749718a06 0x24de43189369313 0x35024c8c1a7193d 0x63c009499390c6) (w 0x26761c08bb88027 0x26224d3cbff1a4d 0x191c3cd4989852a 0x26e620a84008c8f)) (q (w 0xd24dec41515c9 0x41c604403586fe 0x277e1b884529397 0x323a4f0c199066d) (w 0x16542de49e38486 0x49c39687fa93cb 0x1f0c5ed87988e5b 0x27d6095870293df))) (q (q (w 0x1e92419cc731065 0x23544594a038aee 0x13c44a7848e9423 0x286e46e84351427) (w 0x13b2511c4b30de9 0x21d2512c4c31a22 0x28b63d487ab10da 0x13b4526c47d13e1)) (q (w 0x29d62038ae494a3 0x2b92546c0891009 0x23ac3cd8ab5882e 0x30a255dc6c90f8a) (w 0x65458f4aed849a 0x2c860958700961b 0x1542591c2bb0331 0x11943b64b5183a2))))) (q (q (q (q (w 0x2e4e23686e29707 0x1122a7c54f10bd 0x2edc0924bb99a06 0x2cd437d4bb789e2) (w 0x2f1e4ca8234966b 0x9aa5e4c4b3184d 0x119465243ab8756 0x11943d34bcb9862)) (q (w 0x2e0c3bc4bd38f9e 0x1ddc665877297af 0x25c6714be18ef6 0x9b412088ce97f3) (w 0x30262098ae497fb 0x1b423a4c30d0e91 0x4fc0b84c15861a 0x6245a24c2f813e))) (q (q (w 0x30ee0c386d6986b 0x1b7c37285770469 0x160c3f487dd0fbe 0x17cc23b846f0fce) (w 0x274426b87490bea 0xd042e78d2c846b 0x8d43a484bb0b06 0x40461a8172846b)) (q (w 0x1a1466588108b07 0x4044338b4d0be7 0x33ac3634749846a 0x246c0c081890e0a) (w 0x219c3a4868d0fa2 0x17ca3a4c465046a 0x2fac0b7817300c2 0x9f45ea866b0202)))) (q (q (q (w 0xc7c0938b1c8be7 0x12d429881fb0fcf 0xd0430c85f70972 0x1e243e887c318ae) (w 0x2f8418385f30e5e 0x11943a48129046a 0x173c2d386168be7 0x1fa63e383411346)) (q (w 0x287c433c33d06dd 0x11043408683033e 0x14ac3ee87df0fda 0x106420e8e090fd2) (w 0x139c271830b060e 0x2d365f585828fd3 0x2f843f481810cd6 0x17ce11a87490be6))) (q (q (w 0x185c29882330fcd 0xc1c25c84b50bee 0x1f0c3c4872f10ea 0x17cc3e8834118ae) (w 0x119411a874917c2 0x12d6675868c846b 0x181c19a83551c49 0x17ce04a81748a63)) (q (w 0x14c629882151c49 0xce439485750c5d 0x138c1b785cd0942 0x18be303827d0fda) (w 0x4a4317830d0dc5 0x18be26b8ba5046a 0x61c36683571999 0x8d4303862f0302))))))) (q (q (q (q (q (q (w 0x87c10a8a348c5f 0x19ae30383350666 0xcd419982bb032d 0x1f9e58e862e8e93) (w 0x4045de47e9827e 0x18be31787e70fd2 0x4fc09e81370d1d 0x5bc0768c708fcf)) (q (w 0x1c323f4c62f0dce 0xfe4363866b0672 0x8d431780091216 0x1b9a11ac7e90202) (w 0x8d4346830d105a 0x4f434642358c5e 0x18bc11a83f9827e 0x3b426b8cb6846b))) (q (q (w 0x1f643fe462f8202 0x19ae0ba80951b52 0xc2c183850317c5 0x1ca420c87dd0fbe) (w 0x14ac13e8caf0ffa 0x18be317866a8e53 0x61c58e88d90d5d 0x1fb2317c62f0312)) (q (w 0x1074394846f0ba2 0x4a42e8c27d1aae 0x19ac51b86848cd7 0x2c74368466b8c5e) (w 0x19ac0c38a370e53 0x1a044eb462f8c5e 0xcf419d84a3083a 0x32bc27184e707a6)))) (q (q (q (w 0x1eb43c28727024e 0x4a431785d10ee6 0x1b321e9c465046a 0x5cc2e8c1350202) (w 0xf4c335c1870302 0x1b423f4c62f00c2 0xc724ebc0d10202 0x104c3b5825f1112)) (q (w 0x22413e8d5706d2 0x1a1409987009113 0x60409381731112 0x4a43f4818713ae) (w 0xf4e11a862f07a6 0x33ac36388bf1c15 0x138c1ec87f70946 0x1ed43c4872f09ce))) (q (q (w 0x8d43bb812908ca 0x28dc346423587a6 0x138c09987f68c5f 0x1a3431787e988ca) (w 0x12d211ac3d3046a 0x62438286c717d6 0x8d61e982350302 0xf4e04f8cb902e9)) (q (w 0x12d66eb869f09c5 0x190c1b7823b0c89 0xc1c2208683143e 0x1f743ef87ed0616) (w 0x106420e8e090a56 0x18be23284e709c6 0x18bc2328dd70f29 0x86c15d83368c5f))))) (q (q (q (q (w 0x1ca60c387288d3f 0xd5c3a447dd9052 0x28dc3ee48898c0e 0x1b323eec62f046a) (w 0x160c09a8181030e 0x160c60a49d78012 0x220c08e4583846a 0x2742c088838242)) (q (w 0x2fac1778173038a 0x160c06a80d1019a 0x8d431787dd13ae 0x115c1c887988b03) (w 0x27c0ba80ed17a6 0x139a2c1c7c309ae 0x5d404e8da917a6 0x135c2c1868d020a))) (q (q (w 0x5322c1c581046a 0xcfc5ea8d19014e 0x1b9c0808c190d8e 0x1ddc38287f7061a) (w 0x29e093813f026a 0x160c05387e90d19 0x1c12053c581046a 0x29c1f08181169a)) (q (w 0x1e6a053c2350b02 0x1c1c4f687cb1bea 0x1f4c6578e510672 0x1f2a0a6c7cf04fa) (w 0xa8c10f82359a86 0x32bc19c8333066a 0x1d3c3e2814d0c0e 0x7e43a2414d8f9e)))) (q (q (q (w 0xaec6578339065e 0x1d3c13e814d0d2e 0x14b4720414d8f9e 0x16c4272843b0a5e) (w 0x1b222c0c42111ce 0x1e2c399858111b2 0x32bc19d833d0f72 0x1d3c3e7827d0ef2)) (q (w 0x536053814d0f8a 0x29c0a68a370d2d 0xcf4321414d9052 0x23c400a84588b03) (w 0xe44572895308ba 0x1e6c2098dd71222 0x1a5c06187b90e66 0x29c3e787c5029a))) (q (q (w 0x1c1a2c1c13f029b 0x160c3bc8d09026a 0x1a5a2c1c0a7029a 0x5340538583027a) (w 0x342409987068c5f 0x5342c186970ef2 0x1a5a0a6c0a70c5e 0x1a5a2c1c13d027e)) (q (w 0x1c1c3648beb19d6 0x29c0a681810312 0x5364f986f8814f 0x18be254870108ca) (w 0x113c0b047459b46 0xccc16b85e900ba 0x181c1ab862b066a 0x33ac27185910942)))))) (q (q (q (q (q (w 0x135c3a28b1d174a 0x6440c985ca82c3 0x135c4368da28b23 0x135c6518da28bd3) (w 0xaec49d85e88e8b 0x174c15945e98e8a 0x30c2e285cb073e 0x1f1c40884f708a6)) (q (w 0x382425184a501c2 0x138c273891b13be 0x222417082b388ca 0x174e0b083110bd2) (w 0xce41cf8ddb06dd 0x129439b874908a6 0x246c4ef8e090946 0x4a423284e309ce))) (q (q (w 0xdbc1398e068bd3 0x138c27384a9080e 0x1d144168ba48e8b 0x65c44487490672) (w 0x154c30485e91132 0x13ec05385a30ba6 0x27822e9c4d702c2 0x17a6304869f0436)) (q (w 0x12a40a6c14d0e01 0x17a4159888909c6 0x174c170831102c2 0x3b455e416188ca) (w 0x584232800908aa 0xace076883482c3 0x5860b0846508aa 0x208c325830d01f1)))) (q (q (q (w 0x1154229801d073e 0x2e822e9c9df1c12 0x255a0b0c161146e 0x181432c8899047e) (w 0x226411f86588bd3 0x6660cc893a8d3f 0x29f22e0c4070b81 0x18bc271474585ae)) (q (w 0x1d264f9871a8c5f 0x58431781351741 0x128c2e9416188ca 0xb8427184e707b2) (w 0x5860b084650186 0x174e0c481870d5d 0x5bc394810111b2 0x19aa317c161146e))) (q (q (w 0x1d24342466b80c2 0x532335c66b08ca 0x19ac23281330302 0x1a3a0a6c62f02c2) (w 0x191c3a741618302 0x53434b88d9029a 0x53426b869707a6 0x25ac18e43d3946e)) (q (w 0x191e15d893a8c5f 0x19ae284850b0b71 0x1dea344c689145d 0x5f43574729855a) (w 0x1d3e23686da8e93 0x1f760bc81830d61 0x1b9a3a4c7490d99 0x21a3f4c6c70306))))) (q (q (q (q (w 0x244605c80bf048e 0x1b124ebc34d1181 0x33ec3b149e199f6 0x27ea4f6c7570d6e) (w 0x7ac5df4a2f8a7a 0x325c29e851f146b 0x2d3652f84ec94fb 0x1d225dec89702e1)) (q (w 0x5e437a47498fba 0x2e2c3ce47dd8dae 0x62435e4bbf8f9a 0x6243624be18f1e) (w 0x30fe0c386e497c7 0xdfe1be837f099d 0x1afa5f1cbe30f49 0x174e2e986dd0306))) (q (q (w 0x982620c1870e3d 0xfac3914c43837a 0x311e1f28d3b0e47 0x23da501ca030f4d) (w 0x14ac67d4c4b878a 0x10ae21584f098ab 0x127261fcc3f0f49 0x1e9437d8c9d0256)) (q (w 0x315e1498d52893b 0x1a1a635c5891121 0xc1c31e468786fa 0x27140c0870498df) (w 0x1e7263ac4e31282 0xbfc3b14c779b1e 0x6f435b4c878dce 0x69c35a4c958d86)))) (q (q (q (w 0x29be0e98a6e8d6b 0x314264dc4130f91 0x7246d64c9f86a6 0x100c1e28c9a9953) (w 0x280c3d54c9b880a 0x1f0c0de87629407 0x112e22585fe9957 0x16e24a0c9410f1d)) (q (w 0x32346304cb38a92 0x32d6136812898c3 0x1eba665c089011a 0x16dc2784ccd8722) (w 0x9b401481da8b6f 0x333e0448ae483b7 0x33561358d0704d9 0x16c42d7823b1295))) (q (q (w 0x2c963038b2499af 0x11c623884750d05 0x14f43048a351671 0x28d6211811a88eb) (w 0x9cc59ccb790251 0x338e1b78caf19bf 0x32a42408d51155d 0x269c2784ce9925a)) (q (w 0x13941ef85ae934f 0x12942724cff8832 0x2ebc6764d018812 0x340e0f0825a975f) (w 0x23ea54bc595152d 0x2dea682c9550492 0x268c3eb4d078b1a 0x7a44a547d78406))))))))) (q (q (q (q (q (q (q (q (w 0x340e68186629a1b 0x80431f82fb033d 0x9740db81bb03f6 0x11942704d1184be) (w 0x5560aa80b89a2f 0x2962691c09f14f1 0x15c252cc13f0c12 0x246024d2587da)) (q (w 0x1d409a815a980b 0x11e1de80469a4f 0x32ba696c2030641 0xaec0ca4d39869a) (w 0x34fe17b82f3039e 0x2a1eec60907b9 0x350610c8b2f115e 0x35a6a2c4d509dd))) (q (q (w 0x1162075c43701d6 0x1e8a060c2eb0182 0x351e1c583910a4a 0xf3a6a4cded0241) (w 0x97c09443e587ca 0x2c0038c2c9a97 0x9aa5efcbdf185b 0x16d430041db83b6)) (q (w 0x354e1aa83349aa3 0x127a6aec2ad0eed 0x34bc4fa4d698782 0x26aa6b7c31d13eb) (w 0x9ec3644d75898a 0x36065ba84ee9af7 0x28fa6c3c4c909d9 0x203c51f4d898856)))) (q (q (q (w 0x28fe0268636901f 0x26226c6c3551029 0x16541b18d8f8bbe 0x364e09f853086c7) (w 0x32fc3b98dc10ea5 0x36562c489a8997f 0x365e2b583e31289 0x18b2585c28d1615)) (q (w 0x165444c8c47047e 0x13dc6aa8514988f 0x249c15185c69aab 0x13dc6aa83551616) (w 0x151c1c48c470f2e 0x1e543c986010a52 0x17345108a051922 0x27fc2ff84fb0bbe))) (q (q (w 0x1e5c27b85c49617 0x17fc2e68b0b0c0a 0x350a585c9ff0f2a 0x1dac3cb8d55855a) (w 0x36663ca86070c0a 0x1e5427b89870bfd 0xf944e14d9d93fe 0x36642c4856b00d6)) (q (w 0x22644ff8b0b0eae 0xdba4e1cd9d0f2e 0x24fc5c6827317c2 0x32442a48cb3167e) (w 0xf943168339047e 0x1ac4e185e10bbe 0x36643c988990ad6 0x16244ff8b0b0eae))))) (q (q (q (q (w 0x27fc27d8d9d0f2e 0x270e26a8d88927f 0x1b6a659c1c51981 0xeb428e4d89861a) (w 0xa242d74d999262 0x339c5dd851e9b3b 0xd542cc45518aa2 0x2c6e3198b1a8b33)) (q (w 0x369604d8037017d 0x10bc26a89a71239 0x267452f8a509b5b 0x36de22d84e694a3) (w 0x56a6ddc5410b7d 0xac1cd4dc581b2 0x37262bb86169b8f 0x372e12682491611))) (q (q (w 0x8c26e8c4d50079 0x359c40b4dd3894e 0x14a467d4dd59a26 0x377626a8dd49bb7) (w 0x6b46f1c5e116e1 0x379e04e816a9bcb 0x20ba6f6c0ed026e 0x274137482f8512)) (q (w 0x37de19c836e9be7 0x9bc29083ad1b8d 0x371e2a081c91b76 0x347a4bfc13d12fd) (w 0x1f844964df985c6 0x1624304862d161e 0x13ec2a088070352 0x29244ff4dfb89f2)))) (q (q (q (w 0xf142af4dfd99da 0xccc39883309c03 0x1d6440f89128663 0x2bd2398c6f30ece) (w 0x1d82701c353069e 0x1a0a702c7571cb6 0x1a0a703c45d08c6 0x139a705c40f0816)) (q (w 0x12f42724e0d88ce 0x4ac19f831e9c1f 0x385e144836e9c27 0x115a533c17d14cd) (w 0xa244d144578722 0x386e11b816e9c33 0x138a70ecbd902dd 0xd0430d4e238952))) (q (q (w 0x38ae2e786149c4b 0xdbc140828518dd 0x31be3198cf8850b 0x2ecc13880970541) (w 0x1f342598702812f 0x38be1ef89469c5b 0x279e52c821f13cd 0x38c60d3859510bd)) (q (w 0x96a719c2ad0641 0xa445494e3784fa 0x1db470686d69c77 0xdd42ad87869c7b) (w 0xeec2a64e3f86e6 0x250e06889429c83 0x391669b81f3100d 0x19f2723c27d0b61)))))) (q (q (q (q (q (w 0x392610d826d03d6 0x231a311c3570c45 0x231e08e8121077a 0x26ee23e84831375) (w 0x2c1a4a8c35712a1 0x2bbc3ce4b07843e 0x21c46cb4e4b8f56 0x350c3ca48718c66)) (q (w 0x21543d14e518f2e 0x395623386ae90ab 0x116272cc27d1185 0xfa402f4e5d8722) (w 0x1314303859880bf 0x16661f18d2487d3 0x1152038c0710e05 0x397e22d8d2581da))) (q (q (w 0x1152730c4570d85 0x17342e44e6388b6 0xa8c72f8a169ccb 0x1e9c5018af0942f) (w 0x1e9a734c59d1ccf 0x2f0422a4e6b90ba 0x39a43788e669cdb 0xdba378ce6b1762)) (q (w 0x61c3a14e69917a 0x45608a84548e87 0x16c4737c5291781 0x39ac22a4e7188aa) (w 0x36a460f87a69ce7 0xbdc6fe81d8983f 0x37f62a48c7c9b53 0x35fc2b8806502d5)))) (q (q (q (w 0x35fe319813f042a 0x95c37884e30f4d 0x32bc63e8da90a52 0x233a378c339034e) (w 0x36a600185d3012a 0x4a46d48d7f0de1 0x92c55388651ba2 0x85409d833510da)) (q (w 0x18cc50b82b5034e 0x4ee26a813f0006 0x1bbc6fe85d705ed 0x218c09d8a17056a) (w 0x764639816a8277 0xbdc09d81a71a7e 0xaec09d88b3142e 0x1bc64da8c3e8baf))) (q (q (w 0x138a432cb8b187d 0x21945c587a51762 0x21961298dd11ca2 0x4a41388a791325) (w 0xa8c27d849910ca 0x21b40b381270276 0xaec45985d7026e 0x26d45d645d78276)) (q (w 0x1e92432c4e31762 0x21943c78aa7936a 0x2502432cdd110da 0x374443688650de2) (w 0x90410b8dd101ce 0x175c191832b041e 0x31b215ac2b50576 0x104c5d643238436))))) (q (q (q (q (w 0x105c201432b9cd6 0x1bc61d38d0c8baf 0x111c43488d70915 0x2ffc67689ff11f6) (w 0x31b6466860090cb 0x1f0a6bfca1705ed 0xafa6fec7c91a86 0x6b45924e758e8a)) (q (w 0x39de23287ec964b 0x16fa73cc1d30761 0x35fc1784e7b8526 0x39f62a485be9aff) (w 0x278a73fc94302e9 0x9f41a349e38a16 0x188e3038622868f 0x25425c4c6051711))) (q (q (w 0x182458349518c0e 0x2d9e3048b66960f 0x10aa2e8c5d11211 0x1324277442b89aa) (w 0x348e1088d229213 0x342a740c4d511c1 0x181c23a4d0b8356 0x191e004864688eb)) (q (w 0x167a191cdcb0645 0x20944d4459f8cd6 0x26a67228e148cd7 0x36024c6c6051319) (w 0x63c1054d8189aa 0x26ee24289ba8417 0x371a6a0c13f1a81 0x244f34dc78522)))) (q (q (q (w 0x372e2838dfa93cf 0x1f5a5fec1a717f9 0x146c2b747d78466 0x29e40328ac70b76) (w 0xa34109826b0b1a 0x15be26a8d8680cb 0x532484c4d51211 0x1814623414d8bda)) (q (w 0x311e3028d94958f 0x350267bc4d519ed 0x18244f34d41813e 0x2ff61458bfc93cf) (w 0x14525a4c0ff1691 0x4ac37d4d958a02 0x12c425686809bf7 0xefe31983be895b))) (q (q (w 0x1b1a073c05901cd 0x375c38244b1811a 0x264c17b4e158df6 0x1f54565499385e6) (w 0x6a449b47d58d7e 0x2b2e72085fc926f 0x1afa1e6c3e30799 0x6b440a43e384f6)) (q (w 0x1452720cd9b034e 0xad2741c7a310aa 0x39041938635104e 0x36346cd81a7124e) (w 0xad66cd81a7035a 0x209e3428ae50e35 0x9ac0e781051741 0xad4122823f1a46))))))) (q (q (q (q (q (q (w 0x18d409d8d3e9b1b 0xd546c682f3064e 0x2c8418e4d8d856a 0xd845858ae50ee6) (w 0x474391848b02b6 0x235426a80350866 0x92c6cd833914e2 0x29e405880891122)) (q (w 0x16f420381a7047e 0xa8c1268245056a 0x6b416080cf01aa 0x209a06ac2f31b1a) (w 0x73c044809f020a 0x29e42de80d5080e 0xad41358d9b049a 0x167206ac245047e))) (q (q (w 0xad627384e5094e 0x39221b0cc3b0ed9 0x1d143774723912e 0x1c8e3918b4a8ddf) (w 0xa342de8bf50ae1 0x1962c6821300ca 0x9b22d0c5a11289 0x16e2413c89718f2)) (q (w 0x162c6cb85bd04f2 0xc343bc427987ce 0x7ac35a4b0b8dae 0x313453f46b583ae) (w 0x19fc3134c4d86aa 0x18cc41384988cff 0x1e945018e00904f 0x2eac7254a038f1e)))) (q (q (q (w 0x26326c6c79d0fa2 0x375c3e7427984f2 0x71e14781c69b2f 0x1b6c720c30d0f35) (w 0x3a16253879c9c97 0x3a1e011802104dd 0x211c37a834d0ef5 0x16b420985da908f)) (q (w 0xa8c40d4e898b62 0x206e27a84fb0b96 0x2902243c4870f31 0x1b8a520c4450fc2) (w 0x27cc22a875f01e6 0x1bec0be86be9d17 0x11142254e8d9b7a 0x112e2098776888b))) (q (q (w 0xca73ec2911cf9 0x1d92019c0ff0142 0x3a3e3b1875f0c8a 0x334204bc21d012d) (w 0x334627184e7081a 0xc6c029822d0415 0xe940a54e91863a 0x32ce1488cb28297)) (q (w 0x3722749c44d0249 0xdc3854e958b9e 0x2384465409b8136 0x167a465c4c91b0e) (w 0x11622cfc5b90c3e 0x1c0a30fc4530226 0xe4462d4e97867e 0x132437f881698b7))))) (q (q (q (q (w 0x3a6e19f86f89d33 0x299a74ec2030f2d 0x80c18f4e9f84f6 0x20e444e8ac29d43) (w 0x3a8e0d985c4913b 0x1b8a752cc5b0d09 0x105c6ce4ea793e6 0x3aae13e85ae9d53)) (q (w 0x13c2756c4d50cc1 0x149a5c7cb8f173a 0x365c3d44eaf980e 0x37543d44d978f36) (w 0x5f40c086e90d92 0x2c726eac7bb02f2 0x6243644eb19ba2 0x135404e8eb38f52))) (q (q (w 0x2fa275ac16f02d6 0x3ade27184e70952 0x18f275cc30d0d99 0xbec17e8a5d1a6a) (w 0x32c607a8cb094bb 0x34d60f481e10a29 0x3aee5bd83ed11f5 0x3af636681810db9)) (q (w 0x3af40c381790df5 0x1dd427b87729d7f 0x2d665ac87609d83 0x1fc2761c1db0079) (w 0x297c2774ec58406 0x2bec07d843e9d8f 0x10fe60c8cd914e2 0x101462185591b21)))) (q (q (q (w 0x25ec4c64d918722 0x325a4bdc6050b12 0x3b2656e8b7b03d6 0x201a0fac1f51b4d) (w 0x300c1374da7988e 0x26407f816c9807 0x10540c284e69d97 0x1e9442a8aa2830b)) (q (w 0xd343804aa38f4e 0x20643774ecd8f8e 0x141427f85c49d9f 0x1b2431c86ca9da3) (w 0x1b0c6a186c49da7 0x3b5e4e884f89dab 0x1eaa05ac0b502b1 0x3b663b687a71a36))) (q (q (w 0x13c468983f311f9 0x31fe1858c7e87e7 0x268c27285a71c49 0xf745528a728b4f) (w 0x23260d488c8954b 0x15c23fec27d0ff9 0xcd442345718b1a 0x74c66e458d8672)) (q (w 0x17d45e34cdd959e 0x1a3a2fac3070616 0x2cda5e3c105020e 0x183459841038206) (w 0x1bf42fa4edb8df6 0x17d62e786f70dda 0x1bec383846f08e6 0x173c37d8edb0b4a)))))) (q (q (q (q (q (w 0x1a4c75145a58e0e 0x38ac165857f0c86 0x260437686fd10ea 0x1fb42fb81e90b9e) (w 0x16c24c0c7070b9e 0x38ae29a83a506ce 0x21d4715845f0be9 0x1a0a2fac7071302)) (q (w 0x14dc4af84ab095e 0x1bf430986b30a6a 0x295a29bc6f70dda 0x116c2fb83070956) (w 0x14dc30b84d509da 0x17d425086f70dda 0x14de38385cf0b4a 0x15b22d2c4f91011))) (q (q (w 0x4ac24f45f595da 0x4d42f94613878a 0x4d409986968be7 0x350410c8a6292bf) (w 0x2345c24981978a 0x1a746288adc94af 0x2c7c01782f694c7 0x3a8a576cc071d5e)) (q (w 0x18fc47886910baa 0x1e8a603c3c7078a 0xbc58f45d98bb2 0x1d343004e2b8a4e) (w 0x13545f54ea38a3a 0x237e46f85169d5f 0x28407f887702d5 0x8fc6cd8cd49db7)))) (q (q (q (w 0x64c61b872a9dbb 0x170c5794c37831e 0xd046e485770aba 0x3b7c1d389689dbf) (w 0x230c2d682fd07b2 0x38941a08dc90882 0xffc3cd43a78aee 0x1a0c1d185cb0ab2)) (q (w 0x372422087b90f16 0x1de42bb8e250682 0x277427b894a8747 0x38942d483a306f2) (w 0xa0c3bc8577143e 0xa0e3dc82870e66 0xa0c4cd8e0b0f35 0xe9c76f8a1f055a))) (q (q (w 0x11043dc878b0e66 0x15dc71283411b92 0xa0e17d87790f96 0x6d40e88dcd0f89) (w 0x9cc3cd87cb04d6 0x18fa143c88f03f2 0x1ccc17d819f01ee 0x3143b287b90f16)) (q (w 0x9ac0da82eb03ca 0x1c1a1bcc76504e6 0xbac3b243a38256 0x104c35587c503a2) (w 0x3b413887a9036a 0x33640b5879b09aa 0x1b24538809d0f9e 0xc6409381f90f96))))) (q (q (q (q (w 0x1ea21d3c88f0ef2 0x15661b78189198a 0x3ad40c180fb0dd1 0x28404f869706de) (w 0xa1c1bc45598ab2 0x81c0fc83a70ab2 0x49c3e581ff111e 0x81e3bc83170632)) (q (w 0x232c512807d1769 0x135427788ed16ea 0x31e458442878992 0xc5e304821b0bea) (w 0x139c251840d0d05 0xc66680847109c6 0x383a1bcc9a709dd 0xe9e25e89130296))) (q (q (w 0x2c4225ec3db0fe5 0x24142fe455984c6 0x383a2d4c6330436 0x31ac62345f58826) (w 0x69c0f783aa8fe7 0x1bbe37782f28757 0x3112447c6330cdd 0x15066e38e3b0a82)) (q (w 0x232e682853d1b31 0x2aba2a0c2910a81 0x60468c48ed8202 0x252e24a8aee920b) (w 0x5324b4c53d19e5 0x34da4cdc1cf03a2 0x4dc53947f38fe6 0x74c62f49a7869e)))) (q (q (q (w 0x39e073817093bb 0x5160a3814510e9 0x105c3f7838b1681 0x20e23f7c4f90b46) (w 0xa243574aef867e 0x26861a089a0976b 0x22d2623c4f71895 0x238c24748b586ae)) (q (w 0x238e302858913d6 0xa5c265889f1911 0x201c59f8b8d052a 0x29dc4a244cb8dc2) (w 0x311449845b38b66 0x200405f85b38b66 0x89c1a78bc49263 0x3224099816b0b66))) (q (q (w 0x18cc53781c90da2 0x2004439870b084e 0xa4c04e8a83085a 0x1aac372442794e2) (w 0x27ae2538e248b67 0x132c2dd86eb0aea 0x86c1b085170a52 0x109c37183910b66)) (q (w 0x29c436d8ebd080e 0x27454181b50526 0x23fa213c5d30dba 0x109c2df80bf0046) (w 0x174c04e82931506 0x1b54300888c884f 0x23fc099816b020a 0x8c03a86d1008e)))))))) (q (q (q (q (q (q (q (w 0x9bc05f80bd03da 0x11e2e9809d1d7a 0x56c05fc35906fd 0x7b609980dd02b2) (w 0x2b4c42289530dc5 0x4d4036816b0782 0x8c40081ed0da2 0x27436d86dd0166)) (q (w 0x98c145828f1912 0xd8440e86d48047 0x5ac53280ed020a 0x18cc75e86d10266) (w 0xa2c1478c89013a 0x7b613181b50ba6 0x1b8c3558a9d0dc9 0x1d41e781ed03a6))) (q (q (w 0x98c01180b900fe 0x27436d86331d7a 0x109c37387430ba6 0x8e02382730dba) (w 0xd841bfce330da9 0x3af40938137182e 0x274011827103f2 0x132e00280030ba6)) (q (w 0x14942d9ce5d0dc5 0xbc47fc5b10a52 0x1b6c265816b01da 0x1b9c3a185d3013a) (w 0x11c13986dd084e 0xd3c4a144cb8046 0x3b473849438c66 0x29de36e82730e86)))) (q (q (q (w 0x2a7609a8133032d 0x132c54e8a7702d5 0x3af4023802304e2 0x109c37385d3013a) (w 0xfac5b884ce8047 0x2d40af80e505ba 0x1d431988d11ac2 0x1b8c5e08456808f)) (q (w 0x98c0e88a3b016b 0x36d44678c89008e 0x3af4368810900ea 0x2ff401184270db6) (w 0x59407685d3013a 0x10c41db8e6c808f 0x109c75e88cf00fe 0x240f680ed0046))) (q (q (w 0x8e2e9809d008e 0x8c5dd81c90169 0x3b42e9809d0db6 0x8c53b826e8047) (w 0x174c04e84270dce 0x4d409986d08047 0x27475e802302d6 0x305c1bf40238ba6)) (q (w 0x1404e827103f2 0x381c22940478006 0x254c02883c30c82 0x1b8c1c88cb115ca) (w 0x6d40e781d30daa 0x49c09b8361008e 0x1b7c36c86cf02d6 0x174c04e86db1d7a))))) (q (q (q (q (w 0x1b7421386e70e86 0x23fa023c0230022 0x2ddc016802f04e6 0x1d0c011804701da) (w 0x1b7436d84270dce 0xabc47884968047 0x172c231845d09b6 0x1b8c29384f508aa)) (q (w 0x1b6c36f86cf1cba 0xbc01680ed0022 0x391a008c1070daa 0x1ba429e86e70e86) (w 0x11e29285290602 0x3a9a008c0110db9 0x6f428b85291782 0x1b6c02386e30722))) (q (q (w 0x2d636e80230da6 0x4405a82f70da9 0x39626d849a816b 0x7b60b5812708a6) (w 0x7b21bfc0e51d4d 0x26400880b50716 0xdfa05ac6dd0ba6 0xda441c41ed8a1e)) (q (w 0x1b8c0ea86d506ff 0x4dc1b080b503da 0x264008816b024e 0x1b7436d85d31d7a) (w 0x7e46b4806c8023 0x734467827304b6 0x25403a816b0212 0x2d60da86d1026a)))) (q (q (q (w 0x7b618f836b04b5 0x136c45180f908a9 0x1264326849b09ea 0x80c10086e50c76) (w 0x2406181ed03f2 0x6d436c86cf016a 0xff47088622816b 0x136c25384530dd6)) (q (w 0x2d461d849f0936 0x2d636986db036a 0x129c15189510dd5 0x114a0f6c49b0b96) (w 0x136c25182b11306 0xd8424f849b0b96 0x2d458f84f503da 0x4436d86df0d9e))) (q (q (w 0x1b742e98ebd0046 0x100c26e849a816b 0x1b6c05a80910726 0x2d601186d30dba) (w 0x5ac00080891b3d 0x11541c980ed018a 0x172a0f6c12708a6 0x197c09881b30192)) (q (w 0xf1c70388230caa 0x136c4da84970786 0x4c60c0846308ba 0x25436a8a150da1) (w 0x3b40da816b008e 0x114c22a81ed0716 0x1b6436783110262 0x1b6c2e981810dbe)))))) (q (q (q (q (q (w 0x1b7400880230da6 0x11e37180b5024e 0x228c15182f10da9 0x6d458f84f50b96) (w 0x2441c9840283db 0x117426d849711e2 0x3e2178c46309be 0x18dc31d864d14ba)) (q (w 0xbc422984550726 0x1b7c36c86cf03da 0x7b6097812d0db6 0xfae25184a51045) (w 0x2d402381ed06c1 0x4401186d30dc6 0x31407240118dba 0xe444f982f108b2))) (q (q (w 0x1b6c01186d30022 0x4636e86df0d9e 0x4bc688836b063d 0x1382011c08f0402) (w 0x2a7a023c4a50812 0x2d609b83570c0e 0x1b4406182f108a9 0x5bc0b880ed0132)) (q (w 0x336436986df0d9e 0x18dc1f5894881cb 0x1154229801d071a 0x392011c02305e2) (w 0x34940b940e599d6 0x1b4404c849b09b6 0x39409381350266 0x174c36e8ebd0022)))) (q (q (q (w 0x8c096849a8023 0x4600886da81cb 0x1d8a0f6c20f1649 0x1b72178c6e701e6) (w 0x205c526436b92fa 0x38a2213c99d101e 0x101c6a244cb8a1a 0x16f4448866a899f)) (q (w 0x188e6dc877089bb 0x109231dcdc30a3d 0x109626a8a391ac6 0xd0e1a182a90639) (w 0x26d2326cb850f95 0x156c15185c70c1e 0x1f1232ac4f7078a 0x2d2c3e582a31a86))) (q (q (w 0x182411a465f89f6 0x1c8c5ef83168da7 0x1f4c32a87cb112e 0xa8c369879b0f76) (w 0x71448c8234862f 0x13ec3dd83170a62 0xa8c3698aad14ca 0x17120e2c65f0f8a)) (q (w 0xf142ad89b50c1e 0x181c27b87d3046b 0x7141ee83370f96 0x30c20e2c79b0f8a) (w 0x181c532833506aa 0xd4c62c8618862f 0x299419a8c310672 0x1a02298c3170fa6))))) (q (q (q (q (w 0x101420083d1073e 0x200c1e083cf0baa 0x183e126824510de 0x67c30789b50f95) (w 0x1e2c29882cf05fa 0x8ac3cd87330f72 0xd4c62c8b2f0112 0x91413581d10eca)) (q (w 0x2cbc61842cf866a 0x86c3048a651c92 0x30c416787d28a63 0x86c53281c5062e) (w 0x3ad41b742cf8c12 0xce419b80a11552 0x9cc2988609066a 0x86c16781c51526))) (q (q (w 0x160a167c531013e 0xb3e16785318142 0x3804203841712e5 0x7e43cd87cb0c9a) (w 0x1b24167808904ca 0x3b1c62c4583813a 0x135418b87d30fc6 0x10543e787a91c76)) (q (w 0x19344da8407082e 0x1eec0448583038a 0xb3c3cd85310f96 0x29a20e2c09d0d92) (w 0xd3c06e815916c6 0x366206ec1ad0272 0x168466181a7173a 0xdb42d842cf928a)))) (q (q (q (w 0x84e1098826862f 0x1dda298c0f30021 0x1dec3ba876b1bea 0xa3c1458c2c8b07) (w 0x195661587c88c1f 0x185232fc5cf0b89 0x1002369c4af0afa 0x1eb44784723930a)) (q (w 0xbec74847438e4e 0x30f23f1c1e5055a 0x116c6eb4803851a 0x32540468c92904f) (w 0x12c6258879891ff 0x24666e880f30db5 0x352a4a4c60515c1 0x8cc3f847d98fb2))) (q (q (w 0x1a0434c819f0a72 0x3aac2d883df0752 0x9f43dc878b0e66 0x1fe63fc877692e7) (w 0xb0406980cf0241 0x1f9467d4985940a 0x28e608282f6942b 0x28ee3d18bf10f1d)) (q (w 0x293651c81b503a2 0x1804534c45b13e5 0x1e8c52685290f1e 0x1db2526ca3903a2) (w 0x1ea253bc7ab134a 0x32745514a9f8952 0x2b8625384e49547 0x1b42572c4b31715))))))) (q (q (q (q (w 0x26e43d54b6385fe 0x26e63ce8bab0d96 0xc7a5b8c91b0dd5 0x4ac25983450aae) (w 0xa3c145800a868b 0x2e7620a84e48aaf 0xc04f821d14f5 0x20d609a8834978b)) (q (w 0x23425efc4130b61 0x320a615c4f90a36 0x30c604f8845043a 0x18b4315859317a1) (w 0x7445764bd18362 0x1e5c27b855c95db 0x15d47004c3b8f2a 0x7e42b38c3b03f2))) (q (q (w 0x267c3e54c3d8aea 0x1e9407084650c2a 0x1f344f9845b1252 0x90c319860710f2) (w 0x1f042ba81f91876 0x3972070c567187a 0x19c11186330566 0x3842b38243044e)) (q (w 0x15d461d8c3d0f82 0x25a2070c56703f2 0x147a159cadd04c6 0x16d428f45598ab2) (w 0x18c0338c388c2b 0x2c4c1348b1e90f3 0x2bb41598633059a 0x15642da8b73032e)))) (q (q (q (w 0x166c07084f9044a 0x159c43c82270c0e 0x342438340e18486 0x1bea159c7790f52) (w 0x1c022acc76d1c26 0x1dca2b3c703172e 0x2f922cdc775172e 0x1bc42d645b58a56)) (q (w 0x7cc1d546f18b5e 0xeae3f0863083e7 0x13e4293838b08a5 0x153243cc45b0c0a) (w 0x181430383bb03e6 0x24a676085c483e7 0x17142e482ad16b1 0x17342f089291496))) (q (q (w 0x375a494c6050c0e 0x3a2c24288550046 0x3d40c98ed113be 0x39445ac845b08aa) (w 0x18145ac82ad1bfa 0x15ec1e48abe8047 0xaa45f28b911ab2 0x1d8c3af8ca10562)) (w 0x8c45185cb0ec2 0x1814768845b13be 0x238c0e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,123155503128600),(9,1115158413742489773173568690765327174625009678),(17,42041926868075164649635218779755995183),(25,7305698874393506152583),(26,123159598211216),(30,123160269013145),(35,53332220174413),(37,69823804520032289587585095),(47,111611974221965),(50,1126032413765787821),(52,1126029114626760843),(55,16616688715103144019930474951534026758),(56,8633778851816526987292),(57,6936682921528952774796),(61,86321730297995),(64,1139514620849135674),(75,72544219934816898037104779),(77,53199193202678539496857735),(83,74962256289212361784475745),(85,9039913525041905909856),(86,130303873360038),(88,114910240563337),(90,139103120613533),(95,8265136751053131653277),(96,1040455762427920406),(106,1121528811051475117),(110,6899897521421455327370),(112,16846266539),(114,16617317568847848572012030991918186529),(115,549702203597765745975955177611),(116,134700644655253),(117,524940984886627431325157736595),(126,100617461899411),(129,100617059246215),(138,2214797334),(141,9335174030110903369933),(143,995412625906122888),(148,1425454),(152,2069053396900062461218135581401115),(157,76171514118675878886400139),(162,563016476089622555),(165,136128234695661932878740989715041646518298),(166,8486502173637977514081),(170,66800826086393288456257672),(176,5756041752418271895585),(177,1026919682966642856),(194,436897547668365329),(197,80273610948643),(202,91819019944070),(203,94018043199622),(204,626468388938715869480406302854),(205,124804368777350),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(217,194620672491619),(224,10846928735012546469894),(225,10847144912192706764806),(226,1116995523670302840),(227,96218610016391),(235,819750800968704134),(236,1035923583082487942),(237,8486322025807343861928),(238,1035927981531652230),(241,1121513415740956822),(243,13282196222757367775281),(246,1139513522277179565),(248,797230053046010004),(249,76473819437142316605448367),(250,128102769434758),(251,1026921332435419304),(258,2170465435547780508135207559380998),(259,9150639005135377096731),(260,247605539200129040543652315146),(261,262473513392659557448776220682),(262,90068884532268669761585190),(265,76171182131347190803980461),(272,75566571647587284057178284),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1053944579064422538),(280,508960090381475872),(282,68726658187343),(283,819741454247182390),(299,9298240005709218037820),(316,76473782548158868191199412),(321,74962034730071763123576887),(322,117270269065077818025836561),(323,626470204061682467768225734801),(334,131953275027600),(335,12282151028),(338,136355146809450),(341,16711950489),(345,1117015865373720696),(346,1134990675491291168),(347,102266863665299),(350,102266796671155),(351,100067639189650),(352,102266662445202),(354,481942341645951023),(356,1675407239156613204),(358,16644489368),(359,41875753083716566619811573728017522830),(376,1080963976328511511),(378,58830784946218),(394,7969948301930045579400),(395,62129386946593),(396,123314123386399516724035609),(401,1058470169796796589),(402,9150639005135377129515),(405,8855446045266509766737),(408,75566497648920365718945964),(417,32439150026778),(418,68726657867805),(419,8855491099951259574315),(431,8486321987867816615990),(432,1008908581313396769),(433,76473745654651475627057297),(437,1008889885857873975),(444,1085491220154286256),(445,14794739153262386675778),(447,32439284277274),(458,463914747386011655),(460,1468229559522017352),(465,1116978477548396571),(467,20771215915279992792381778674554478618),(469,76473561164708136510693564),(472,127008761258150),(474,16711819465),(479,1058468520059568296),(485,76473782584192612743741592),(486,15705186507),(489,74961887318280648151580769),(494,1058448728716075162),(496,1080947480969617441),(497,1008885487811043375),(498,14832722058),(499,1126029114627170474),(500,1139534414541709485),(501,14315123814493904764994),(505,68917073752780509010862221),(506,136351656935452),(508,1080966725309087856),(530,1139547610225057937),(531,9335137994166656286873),(533,123709555286161),(543,1085489567732277393),(546,16711917781),(549,8855274878243026100282),(555,56630755057686),(568,123314123386405014953541657),(570,9261387053816064991401),(575,1080962878159519856),(579,131956831289415),(582,136354476007576),(584,819754099772031030),(585,9150593986187239162008),(588,1058470172212674698),(590,8634085118580951318587),(598,14942313110799596929053),(600,1080943082922696719),(602,702623670787047456),(603,9298275989429750079520),(605,9150422813660022513722),(606,2515288693821595278891962281033762),(611,9187505493132355174557),(613,134702188298408),(615,15101296721),(622,9335178533710866120880),(628,1049465722005545110),(629,72846193360510996046348500),(633,810742502202146832),(636,1917155),(637,1884387),(638,14942407690241203339330),(664,1008889883105959959),(665,819738705199775887),(667,1116978477884383260),(668,13282196222757367775272),(669,270248416926580775),(672,1085496718316134569),(677,481939041500487727),(678,1080992019110232232),(679,623996742093032377854448730280),(680,9150666051479267565734),(682,68727262240860),(683,8412526042863006523531),(684,1008908581582143530),(691,8634112140176970268700),(695,139103322177693),(696,9224457533571145769130),(697,56631426146342),(700,8892393620597372199057),(704,123616354679162591376637986),(705,76171182126821592487378992),(706,307042076882487431396084695084),(707,13429788193594314154028),(710,9298285006525415243837),(712,35),(716,1126029113486319786),(717,8634112156669644849190),(718,1134990677303369817),(719,9261351021170822717648),(720,76171551088751611135754412),(722,1053969871657164975),(723,4612194978517769216032),(724,75264303285683031262011567),(729,1035911482480721942),(730,544997684500291622),(731,8892380105951139266737),(736,1085497268139065425),(744,824243954093621272),(745,123155504037921),(747,508950193299922958),(748,1035951069798907993),(749,1135039063197065294),(750,13724936103172250435636),(755,8855139800491848597592),(756,76473708761182573218447534),(757,138554908508340),(761,999885439006548107),(762,4612194978516896579613),(775,8412526042863006523534),(777,58829174169629),(778,8892398123648451748006),(783,573465),(785,139103590383674),(786,16443482301),(791,824241199207899162),(795,14351864145614343323654),(796,8389599282),(797,8560329705972183736494),(798,14315123789751604543522),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,544997684567400496),(803,76473192009125538680750227),(804,3350799),(805,3186967),(806,9150638968848809320462),(808,3350807),(809,16442155063),(810,9150666053128802877545),(811,14499591230488700059682),(812,76473450479738993033724076),(813,14794739135668052885538),(814,12064621030353373036610),(815,8389599330),(816,16980361403),(817,16949685320931284596141119062757670946),(819,3350823),(820,2150183023526277184971203076702218),(821,9335178530960275210428),(822,3350827),(823,9335178538107838890165),(824,74957828277907669257617432),(825,127006076756137),(826,3350841),(827,80273610948709),(828,75264524660127665212891353),(829,3187015),(830,1058448728514674830),(831,1139548161054572717),(832,14942313105852063088706),(833,15052993570294320398402),(834,1035908187906162790),(835,123160135016604),(836,9150666051479267909830),(838,1080944184179867760),(839,702641815480746012),(843,1116972981198831736),(846,1026919682631073959),(847,76473450479738993235148974),(849,1053922586415644778),(852,68009789015679290913464423),(853,58830784954447),(854,68723436568605),(857,563013732679909480),(858,623994626214580098034163835014),(872,684627416971264024),(873,68727262289997),(887,626473226154834523568811081878),(888,297139765567851494923754111010),(901,6494033123002691993736),(902,53330340872209),(904,819735405792378934),(906,837749804301860922),(909,80273610948686),(911,1008886590141939808),(913,247613398251122837391528837134),(914,7822338331537795268742),(916,1135009369000697907),(918,8190836286325984190491),(920,76171477229688580502634528),(922,75566497644411818020651146),(924,1135006073687965820),(926,14899396635),(928,66526963695648),(929,569483248779083929487837118470),(930,1139548159443640499),(931,9187564044322335940742),(932,85772108693537),(933,508963937799495697),(934,14564253847),(935,83571004612686),(936,6510010393),(966,76171514195260712253055156),(983,1035926881885814886),(1002,554649731186174852292011221030),(1003,901253294632512176744873418784),(1004,783705507583279118),(1005,508960089509019718),(1006,837755302798901281),(1007,6980165667),(1008,125359158403281),(1009,32040223838850831966674990),(1010,9150621011627119288416),(1011,102814740168732),(1012,1080947483117223969),(1013,247613398214211335397839224850),(1014,544999334170386520),(1015,5030617007467878521932072566251537),(1016,463901001410535466),(1017,9335137998015148032176),(1018,1116992775227015336),(1019,1080949679992873053),(1020,1080966175620202557),(1021,481917598943272974),(1022,4464621025927287398432),(1023,132506722082992),(1024,109962371203209),(1025,1085496714558021798),(1026,15100723342),(1027,1139543212648366288),(1028,1044962122311065775),(1029,9335178533710799323338),(1030,123709018415257),(1031,9335137994166656286936),(1032,1134987379708313724),(1033,837755852756664378),(1034,8486340044054479618216),(1035,1139536065151606984),(1036,139105000005852),(1037,124806852108438),(1038,32439284318230),(1039,1117015865104736310),(1040,136354475720800),(1041,14315123807345938333762),(1042,139105000005820),(1043,977343248056573984),(1044,122057535996043),(1045,122056126701715),(1046,122058341294227),(1047,563012083009724433),(1048,67706745750898610778406958),(1049,824241204979949706),(1050,999895335081001099),(1051,999901933358727307),(1052,32989308706842),(1053,68010231755555856700014646),(1054,9335174030110500831448),(1055,9298280537558256320614),(1056,1139543210634641553),(1057,1044962120432017583),(1058,1040432130981970062),(1059,138550948626493),(1060,68722698223645),(1061,1035930179346415677),(1062,1466484),(1063,1135035759427665981),(1064,544997684231585830),(1065,810742502202245148),(1066,1053968771675086944),(1067,116560246309013),(1068,842269899086766219),(1069,9334975834338937225364),(1070,1080947480969617497),(1071,9150670557827942449320),(1072,9039904497501820076174),(1073,2040037),(1074,1121528813869990040),(1075,32438814613536),(1076,132505715417264),(1077,132506990485703),(1078,138553498763357),(1079,1126029113016426669),(1080,76171182131347190804258988),(1081,792727552393306248),(1082,68727597662268),(1083,102265051635847),(1084,1139548709937946790),(1085,2028448957264014187361744988487686),(1086,1121528814205796553),(1087,481917598876090382),(1088,16644489294),(1089,6198795141982702403718),(1090,136355146186807),(1091,6752183929749633368111),(1092,76471457997153916479946886),(1093,8633913992245169733770),(1094,16644243511),(1095,9335174020214560358581),(1096,132506990485680),(1097,463924642386993199),(1098,8892393616199057277072),(1099,1126029114626662539),(1100,1139543212648317098),(1101,1058448728581857422),(1102,9335178522154114670618),(1103,1139543212648267957),(1104,837753100084912186),(1105,6577152055),(1106,136355885293748),(1107,1139548159443697781),(1108,702645111263797276),(1109,1139548160517701813),(1110,103915594293390),(1111,96218677321870),(1112,8633913992245169840270),(1113,127005875126410),(1114,9335178522162705440877),(1115,122058072793223),(1116,9039909001651069100186),(1117,131947905556497),(1118,131953073455153),(1119,131951059410991),(1120,563012083009683516),(1121,563012083009585200),(1122,122057267462283),(1123,8412710705289659334804),(1124,131953543487632),(1125,1121528813870399661),(1126,1121521666642092236),(1127,53198934853679317580349574),(1128,129204361674891),(1129,100615717044371),(1130,14899667091),(1131,1085492869623087313),(1132,122056126636171),(1133,9261238417431947583635),(1134,1117016417545855128),(1135,1121530454546628646),(1136,123709958095049),(1137,9335169526511544508568),(1138,14564253830),(1139,508960090112655377),(1140,123707608735891),(1141,1116971880478531599),(1142,127005875363993),(1143,8389402698),(1144,247613398214211335395356065798),(1145,1085497268072161446),(1146,53880029536283),(1147,563012083009732682),(1148,7674741834561635860620),(1149,1121528813870252208),(1150,1026944424662892697),(1151,8486322008206566809615),(1152,69823878608786598065922194),(1153,8892375597952793968813),(1154,6510215197),(1155,138554573168781),(1156,139103322112157),(1157,84672462856331),(1158,508966138500882511),(1159,1085494518957400233),(1160,62871669594184056575180936),(1161,563003285641101341),(1162,9298244509318174744777),(1163,48383813828615),(1164,1004398379650179095),(1165,68725987016736),(1166,132506252443793),(1167,53332488683545),(1168,9529679895),(1169,8560329705972183711912),(1170,508966138030972975),(1171,1035928531555958952),(1172,9335183041709144326310),(1173,544997684231815238),(1174,136904701575337),(1175,1121523315976364201),(1176,187094226067419889212182256627168360121262088259772558),(1177,9335178535360469369037),(1178,1121530463808970968),(1179,9298280541413661024423),(1180,6973684503214254375056),(1181,76473192009122789901680778),(1182,5132068675008003069529822743593160),(1183,1139547611097399374),(1184,123155771932705),(1185,8228090129521117946003),(1186,1126029664987136204),(1187,277331515939561726010775109666),(1188,76473819401112416853278888),(1189,4169401060954806116366),(1190,1269852),(1191,123709958037712),(1192,139100771729565),(1193,508963389251903562),(1194,1121528814205984976),(1195,9335178537559492362413),(1196,15101264077),(1197,123705394077835),(1198,127005875159175),(1199,1116979029653635192),(1200,2028448958170856148560897942634506),(1201,999920074092609675),(1202,124806851911818),(1203,67103500510853794400239756),(1205,12282150963),(1206,15101264080),(1207,9224218816401273946282),(1208,307042983687456028022492430370),(1209,337580048697650298455405906063481494691880),(1210,68727261847581),(1211,6174498845),(1212,15101296856),(1213,1139543212648317149),(1214,5906030617),(1215,842269899086971035),(1216,619038935314278669487212421254),(1217,247613398214211334845600251910),(1218,9335174016363987886233),(1219,2007138),(1220,1121528812594897041),(1221,15503646855),(1222,1139543212648317132),(1223,20771540470983943131799324541116284994),(1224,69519950035413761118060678),(1225,9298280541413661139094),(1226,2535581007851665260734022372622370),(1227,76171514195260714266558664),(1228,1085494518957547718),(1229,8191178623677325320289),(1230,1085491220154228889),(1232,1121515062860415035),(1233,68723436552224),(1234,8389091357),(1235,1058448728917401757),(1236,626470506330030858474769252497),(1237,9335178537559492624589),(1238,123709823844560),(1239,468430991397412911),(1240,15234195511),(1241,66498742345067553988214924),(1242,7181402191),(1243,900817241917956230),(1244,9298212978617385713678),(1245,9335110972568892022937),(1246,463924093234847758),(1247,7785078807),(1248,51132592922694),(1249,1139536065151565969),(1250,508960090381549647),(1251,1139536064882999453),(1252,1139533315029967005),(1253,100616790794378),(1254,15234662450),(1255,9335178537559157080281),(1256,15772401851),(1257,9298167872246663012394),(1258,1012659133566734209357168435218),(1259,563012083009683485),(1260,222108463186019),(1261,168800160858396484364908356664655144878146),(1262,8671010148973494280327),(1263,720963),(1264,8633724806971932868687),(1265,130304208887976),(1266,1139543210835968173),(1267,1058448728984338571),(1268,9224214310052061986962),(1269,68726725287995),(1270,1080963975791575094),(1271,8855473044874041090065),(1272,8892357587953002447060),(1273,6912933967),(1274,70727916101855220691492891),(1275,14831935567),(1276,68725986992208),(1277,127558852821209),(1278,1121521666105114777),(1279,136905372786904),(1280,136905372664009),(1281,9298240005718076555306),(1282,139104932790453),(1283,1139539913106604205),(1284,16980467934),(1285,139104932921525),(1286,1139539913106481325),(1287,1139547609687875765),(1288,127008492675210),(1289,9150598492535846928536),(1290,74961887327249360606584849),(1291,16711573655),(1292,1139539913106366621),(1293,74962256266694364788621456),(1294,138554908508349),(1295,15089945614031377539106),(1296,136905372663977),(1297,837755300987248698),(1298,8302034749397180588172),(1299,117570471157442691406618630),(1300,9335137998015148269772),(1301,136354476007629),(1302,9298276029012973977660),(1303,1121528813870399705),(1304,100067437764751),(1305,824241198402494478),(1306,9335174030110903509197),(1307,122058072866963),(1308,12282282131),(1309,1035951066577633318),(1310,626473226929705890196754301137),(1311,117570471080877648846643206),(1312,8892375604000712237256),(1313,117570471193480834744139782),(1314,9187582063123053093072),(1315,626473226929692370600772370637),(1316,138554908549300),(1317,102266863780006),(1318,9187487455640946892896),(1319,122058072858766),(1320,8892357587953001930905),(1321,6973711533054597242934),(1322,8302030241399103266870),(1323,481929145895739409),(1324,129205167079563),(1325,1116992771535577142),(1326,117269494117176389595873314),(1327,1026944424931295389),(1328,14905419600110645796898),(1329,75264524642111064458494120),(1330,1126002723327918234),(1331,32438814482449),(1332,14563467343),(1333,6715258910908740976686),(1334,6509797402),(1335,1040428282691068039),(1336,132502896590993),(1337,1058449279075868826),(1338,114905877962766),(1339,1135030263882711069),(1340,1085463729074946190),(1341,8486322025257252274310),(1342,623997044324487282064853745838),(1343,1139540462862303419),(1344,1139540463869198524),(1345,1085463728604979342),(1346,1044962122311000233),(1347,8892389111500186714283),(1348,123707608768654),(1349,842273196279382070),(1350,15100723215),(1351,990895282651816076),(1352,1049465169229701254),(1353,1040428282691272873),(1354,1126003273486385299),(1355,1139543210836074669),(1356,1080963972637270070),(1357,134702389682322),(1358,94018781536390),(1359,1117015860944019485),(1360,9150670557827942441133),(1361,76171182126845790266417248),(1362,76170997447705630625464474),(1363,1053965464550211663),(1364,98416425255046),(1365,136123914136696357036982884273683326713862),(1366,9224214310052397531275),(1367,127005875363990),(1368,788210208669253766),(1369,8523413684433464967302),(1370,508963388043436046),(1371,9224137733459059073075),(1372,1040450824424702118),(1373,9150620967647124004911),(1374,69520097640890996886749318),(1376,76473782561663618685304988),(1377,7785111607),(1378,1876088),(1379,9335137998015013953709),(1380,29922832695026112912244742),(1381,9187577558973267255464),(1382,69520097640890996886749327),(1383,127008760782983),(1384,562982392168710161),(1385,100065759912075),(1386,136355549462640),(1387,94017841135663),(1388,12282282122),(1389,8486511180284925698087),(1390,1121528813870399654),(1391,122055858233491),(1392,68725986951200),(1393,122056327938187),(1394,563008782595235866),(1395,508963937799503889),(1396,1008892086827352125),(1397,122058341326998),(1399,32439284244506),(1400,62129655578671),(1401,68723436568618),(1402,8412526042313250930856),(1403,837768498281513018),(1404,122057535963271),(1405,122057535987847),(1406,8707800051580771631158),(1407,102816149790859),(1408,56826413423925238221193362),(1409,846779545692610707),(1410,842269349062525062),(1411,129205234262155),(1412,1058449279075877039),(1413,136351925338170),(1414,1040455768535548038),(1415,9335169523759611076788),(1416,9298244509318241452204),(1417,999901931882307726),(1418,6936818044360979538062),(1419,99517547561103),(1420,1085463729074913426),(1421,1004405533187612826),(1422,122058072866969),(1423,127008760971398),(1424,1035913683047768091),(1425,842273747645841542),(1426,1139513522277163178),(1427,788223954242453654),(1428,9335169526511208620205),(1429,1139539913509036205),(1430,96217603424395),(1431,9224214306203972616334),(1432,138548934877277),(1433,1008891537675518010),(1434,9150593952648576835612),(1435,100617059221639),(1436,127005875372078),(1437,1008908581582118970),(1438,10402898017),(1439,1139543212648366256),(1440,58829241442374),(1441,8302034744999134077076),(1442,96217066496016),(1443,68915745429565822809120915),(1444,999895334879699079),(1445,1058470169796796554),(1446,8412728729588001734813),(1447,1134986279055695888),(1448,74962256293718160435437736),(1449,9298172445126060310684),(1450,16711983320),(1451,56826413423925238221193367),(1452,1053968768856514614),(1453,53199082445646305766228104),(1454,9150593979586679324820),(1455,9335178504020361101482),(1456,102814606057614),(1457,684627416971264055),(1458,56825859908998741122744458),(1459,1058470170803527855),(1460,15504023778),(1461,1892581),(1462,138553297805468),(1463,1135030816055304348),(1464,9297843613625194119192),(1465,1040455770549117063),(1466,1026944424327389329),(1467,96768768532615),(1468,127005875372207),(1469,1121528814205984944),(1470,9224457533572756398253),(1471,1121530463741853863),(1472,7969898747490334834833),(1473,1008908579233275962),(1474,58829241442318),(1475,1139547610761617589),(1476,1139544862318485692),(1477,58830046748698),(1478,1085492868750647441),(1479,9150666052578712469672),(1480,486447590205251631),(1481,1035911485299933273),(1482,824241204777844783),(1483,58830784872486),(1484,1116992773347287094),(1485,8855378519866314449039),(1486,436899746691678225),(1487,9150269687976908865625),(1488,100615112966278),(1489,123155503849561),(1490,136354475475033),(1491,102266863739049),(1492,131955691233424),(1493,1135035757279961163),(1494,83569393999950),(1495,9187564043223428407462),(1496,1053965468308422745),(1497,96768768655499),(1498,684626315781218328),(1499,557140121031159864326299451526),(1500,8892123369431062618246),(1501,128104850071694),(1502,9224430507026921242763),(1503,1135035757280067610),(1504,127558382452825),(1505,842264949606695046),(1506,1058472368484507787),(1507,824244503850336284),(1508,68727597391901),(1509,9150593965844059193433),(1510,136903693656119),(1511,972877035851686024),(1512,76473782548150619974631605),(1513,1117024664016519257),(1514,53330273763357),(1515,1117015865373171770),(1516,84122774093878),(1517,463924093235093521),(1518,122056059527303),(1519,508963939007717424),(1520,123154966626337),(1521,1053965467771551777),(1522,58830852251686),(1523,1134986279256858705),(1524,702640713217220636),(1525,122058072891539),(1526,579418809391159452893722058894),(1527,9187505493132355174604),(1528,57181517504550),(1529,12282405011),(1530,14027415690),(1531,103916131229846),(1532,1058442681200550027),(1533,16779141349),(1534,6457139632106493821062),(1535,16175112368),(1536,138553901154375),(1537,614091105974070521880817033358),(1538,96768768565387),(1539,20771256487530769893854578358305832966),(1540,508963389251903502),(1541,1026921331898515603),(1542,9298276032309361516649),(1543,122057536020619),(1544,96768768524427),(1545,123706803404945),(1546,684627416971264121),(1547,100617059188874),(1548,122057535963281),(1549,824254949210833034),(1550,136904768463029),(1551,131956428898385),(1552,6863013053118949802130),(1553,8117414168678488023180),(1554,1121523862846480534),(1555,563016480049291293),(1556,76171551088751611135492266),(1557,1049465722005479563),(1558,8412526041763293757582),(1559,122058341474443),(1560,127005875363979),(1561,12282282119),(1562,788210208736026657),(1563,15704121379),(1565,1053968763890286634),(1567,1053965468308422689),(1568,8264798946442770391065),(1569,463901001343385614),(1571,563012083009773647),(1572,9335178533709792256157),(1574,9335056924972766609581),(1575,9298276004824792498293),(1576,124806650757288),(1577,8412557571359201657000),(1578,544997684231659537),(1579,1085494517279613073),(1581,544997684500291663),(1582,6899906541816393212043),(1584,8412557571358933221526),(1585,8412557571358731853959),(1586,124806852108455),(1587,18777373921608059924081185396179214370),(1588,1139544861982556347),(1590,1121523865866739916),(1591,9261292469422830854289),(1592,8120377366),(1593,12282093703),(1594,1080949678986199128),(1595,138548934721597),(1596,76171551088751611135533226),(1597,8523422685585472848022),(1598,138555177107636),(1599,2535600817008984088943379725320226),(1600,127008761110703),(1601,128658364096687),(1602,1139513522210095258),(1603,131953610391664),(1604,810742502202212376),(1605,1053941280395296874),(1606,100617059377302),(1607,1026919682631098536),(1608,98967590600782),(1611,75264524642109965081100456),(1612,1035930174782824506),(1613,8855491051025005592590),(1614,123152483745867),(1615,8375673092610127626397),(1616,8633913996085943459883),(1617,8264843986837359870045),(1618,1008905284121591904),(1619,47153494062834282639663137),(1620,1121523314097250473),(1621,8855473083357954695207),(1622,9150620988537844391975),(1623,62126433886240),(1624,32439284318227),(1625,132503433502889),(1626,96768432914478),(1627,136354475474966),(1628,136354475729047),(1629,1053968762011246606),(1630,623989487467996328087736451217),(1631,70730646787499302584705038),(1632,100617126535334),(1634,15100756110),(1635,84672664158343),(1636,122408351372412926619615298),(1637,792726998207307791),(1638,8486313016408595357767),(1639,78621994254415),(1640,1010196854678518973768973959200),(1641,544988886527975456),(1642,8597218666330316988586),(1643,19940712101622899919530775388484861986),(1644,122057535996049),(1645,9224218816401206624403),(1646,9150666051479267565703),(1647,127005874331694),(1648,122056328028307),(1649,1040432126820319264),(1650,9224430507023834407051),(1651,127008760971407),(1652,9187519003928619770025),(1653,122056327962763),(1654,136905574195431),(1655,136905574064281),(1656,1121523315976298665),(1658,9187505493132354756753),(1659,1026944424595398801),(1660,8412728729584041926801),(1661,62129386938385),(1662,86321931640974),(1663,508960089374588960),(1664,53331616178208),(1665,2069053383902744701677382698090530),(1666,1121528813870252205),(1667,9187564045425672847533),(1668,6510043165),(1669,1121528812057993369),(1670,36271648864101102147436578),(1671,9187564041576979874012),(1672,2028404386284037909953523109478414),(1673,8412728729588269785233),(1674,76473745654666872280039645),(1675,66526963794000),(1677,563012079788089376),(1678,891353100192605840606174502952),(1679,108807751488354105707266086),(1680,9187564045425673085073),(1681,132502896615563),(1682,1237080),(1683,990878239617589387),(1684,16710967385),(1685,84672462856327),(1686,481917599077490714),(1687,481918149437308975),(1688,262474119626483820735846744098),(1689,14942159969718018203654),(1690,6913015849),(1692,563012078982660125),(1693,1126029113016328365),(1694,7674633759716256391310),(1695,842273747377504394),(1696,9224398960386234507403),(1697,7181492274),(1698,15101296848),(1699,8560298147783671144519),(1700,9039877472053953241238),(1702,128658363957391),(1703,1139547611030405301),(1704,1121528814272970929),(1705,9335178504019824165018),(1706,58830784782391),(1707,544997684231667760),(1708,58830784905258),(1709,1121515062055010352),(1710,1080966172666945587),(1711,84672664182919),(1714,75264524628598619127914653),(1715,1013431975439179921),(1717,355810761995796497),(1718,138550679928953),(1719,8633778821027248619567),(1720,1135043453593067613),(1721,138555109113911),(1722,9335178537559492665549),(1723,9298275991628773335072),(1724,68727597703200),(1725,1116971880478548015),(1726,9335169516612718272666),(1727,16711606438),(1728,1026944424864284817),(1729,548886),(1730,96768164479022),(1731,1139534415682797725),(1732,10201538638),(1733,9298280541963685273649),(1734,9298240005718076784654),(1735,9335174032310597427345),(1736,3948067145969863876622),(1737,9335079424828693086347),(1738,56631627628582),(1739,9150666047623862616096),(1740,127558852821201),(1741,1121528813870096557),(1742,62129655382033),(1744,16710516758),(1745,66526963793952),(1746,7674638264415126954119),(1747,76473450479742294387392700),(1748,67706339909021489224048673),(1749,8486150848334338334799),(1750,132506252083345),(1751,1121530462668038296),(1752,100065759854608),(1753,842269349196734606),(1755,119303521828896),(1757,1085494517749383337),(1758,85771571437601),(1759,9335061411529963667552),(1760,463901001410535438),(1762,8117274542246364078220),(1763,1085494518957334697),(1764,563013732679901244),(1765,9335137993614417158313),(1767,481941790279524399),(1768,14966702233),(1769,563012082338488352),(1770,9335169516058465017885),(1771,508960090113040416),(1772,9335178533709792370861),(1773,128100688584721),(1774,1139536065151049873),(1775,136351656837136),(1776,9150404794860983148576),(1777,626473226929687874695780016300),(1778,76473782584190414391574709),(1779,96217603424401),(1780,815235655328219274),(1781,1134986277444886544),(1782,842269348122992663),(1783,1008927826593251472),(1784,76472970810329540158881946),(1785,96768768655505),(1787,12683968544),(1788,891353100192596833954930516008),(1789,1008892084880891931),(1790,1080992568865325106),(1791,85767141941275),(1792,59380809195562),(1793,68915745429563624255717533),(1794,128655074705434),(1795,15052993577442018426946),(1796,8121000024),(1797,123314603015258981840576578),(1798,53331682918425),(1801,3959767069),(1802,72543814020832698044776476),(1803,62126433763345),(1804,563012079787966481),(1805,8191174110180952555574),(1806,999883789940375606),(1807,9335043388333347782801),(1808,8670987650767372263578),(1809,53332219789341),(1810,68726725247035),(1811,6383280598767641903238),(1813,127008760971415),(1814,1135035759427666013),(1815,277331515939638287204440408098),(1816,9335169526511208628397),(1817,32439284351002),(1818,815237854485725320),(1819,62125561430054),(1820,9335043392731394293913),(1821,1085494515534741673),(1822,8264979098120822931488),(1823,15704358979),(1824,16643637273),(1825,6493961058811382947976),(1826,1139543212648169641),(1827,62129386946607),(1828,1058448728514699406),(1829,16644243534),(1830,76472970810342185415057565),(1831,136905372786914),(1832,128658296127538),(1833,136351924568119),(1834,684626314707804176),(1835,136351925583930),(1836,563012083009585199),(1837,7181295642),(1838,6912860182),(1839,1777815),(1840,8486150840636548497424),(1841,1777686),(1842,2007090),(1843,76171182126842483678380079),(1844,1080959577744703520),(1845,1080987066072694873),(1846,127558382452758),(1847,123155503718489),(1849,1080987066072694806),(1850,9335178522162370076818),(1851,544999334170386529),(1852,1040455772226838663),(1853,1085495067505189009),(1854,1121528812326477993),(1855,75566054927062595078873230),(1856,15101296841),(1857,8634112177562647789606),(1858,138544975421518),(1859,96768768417927),(1860,76171182126781460783046704),(1861,1035927980054609999),(1862,123155772473377),(1863,74962256289190366518100016),(1864,2150183024130998385228195511517224),(1865,995414279200120968),(1866,563016481458970684),(1867,1053928081825701947),(1868,1139534415615557660),(1869,85767141957691),(1870,1053885197717987371),(1871,32438747373585),(1872,481918149437284378),(1873,1121523866068074647),(1874,569496548955595773640415469647),(1876,62129655373841),(1877,62129655382063),(1878,16980385979),(1879,123707340333203),(1880,100616992145561),(1881,1117015862554853409),(1883,702640713217277984),(1884,85772108505116),(1885,1121528813870227632),(1887,123155772538913),(1888,1053968769124950074),(1889,569520126145240954462455267481),(1890,3948067134974747607087),(1891,8412728729587464863901),(1892,75264524664630714949877934),(1893,999883789940433031),(1894,1135033560404377661),(1895,9335178522162168692904),(1896,101),(1897,1135043455203295248),(1898,1053968766305976336),(1899,15235530939),(1900,76171182081785596146475040),(1901,837765748428578951),(1902,616566985941785177053134708909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd43b982c50ea5 0x6a452580230793 0xeec0f9854d0252 0x21e449485fd0a52) (w 0x1daa011c6070c0a 0xeee3b981f393e6 0x15363af89f30ead 0x4243cc41d18cd)) (q (w 0x2cec2714929830e 0x375c3b549698eda 0x34b24cfc7770eda 0x2f6470d4abf855a) (w 0x60422d8e2295db 0x6044894c398de6 0x124e1be84929227 0x1ada61ecdd70ec5))) (q (q (w 0x5f436a8c459bba 0x290a625c75d02f2 0xa1418e849f00ae 0x15e19f812b1c26) (w 0x1d8c2ba8ea90ead 0x1d4c3038d75139e 0x1d9440b86b700ae 0x121424188fd1bba)) (q (w 0x1d743aa870f0eb6 0x114c22a801d1896 0x1bcc61c875908b6 0x24cc5ac898680af) (w 0x131451a84231c8a 0x1bc46ac8760850b 0x15d42c781f900a2 0x2a4316896f0c7e)))) (q (q (q (w 0xce41a4806f033e 0xa241b783050222 0x12440ef82850ec6 0x233426283e9141e) (w 0x1d6c30382cd0bda 0x312c3ae87550e1e 0x30e43ac8453003a 0x15c36a80ef0de6)) (q (w 0x522028c45b08aa 0xc14184810d00de 0x1443a9833f0256 0x312c3aa870f0eb6) (w 0x30e43ac8453003a 0x15c36a80ef0de6 0x1d8a028c45b08aa 0xcfc2508caf123a))) (q (q (w 0x264545405792ee 0x15c3a9817302de 0x14435b8c130252 0x115462580ed09aa) (w 0x1bcc61c875908b6 0x116c489875880a3 0x126a02bc7670de6 0x1354259806f8e7a)) (q (w 0x1bcc73180ed00ae 0xd7a02bc0510ece 0x12144dd87610fde 0x33e435b8a510ec6) (w 0x120c3ab8ec7080e 0x2a602b84d50eba 0x193c24b84ab06f5 0x7406380f9180e))))) (q (q (q (q (w 0x1d6c22a84530c72 0xf4408587550e1e 0x14d43f6875711fa 0x2a43b38a5b0bee) (w 0x15c528876308b6 0x12143b2875d09aa 0xe241f789668153 0x1640578084821b)) (q (w 0x56c0ae816d0496 0x127c4c18756810b 0x3b40778085024e 0x11242298455003a) (w 0x1c3c3ad83830872 0x13bc05486d508b6 0x1492042c4d500ae 0x27cc2d8875f0a52))) (q (q (w 0xa4015812904fe 0x1adc20388050142 0x1d5c4f887631b02 0x349426a84ef010a) (w 0x116c02b875d046e 0x3a042778085021a 0x2a402b84d50eba 0x1f8426382cc8057)) (q (w 0x13543ae80a90056 0x16041b7402b80ae 0x21620e88790d06 0x2bf2054ca450c61) (w 0x1d6427384071bae 0x37ca088c45b0056 0x1d620a4c1c9051e 0x271c40b86f302f6)))) (q (q (q (w 0x14421541df8eba 0x132437981770d6e 0x1b540ef81870eb2 0x5f4622875882ef) (w 0x5dc0efc75d0302 0x13240c487588497 0x1c4213fc24b0de6 0xa162f98b8101b2)) (q (w 0x271c1428ceb17b1 0x54c5c042858eba 0x271c1428ecb01fe 0x2640aa42858eba) (w 0x1d45ec43e99d96 0x5b60b680b90847 0x8dc0b680951c39 0x10414287e107d2))) (q (q (w 0x5aa142c75d138e 0x5560aa80b90846 0x183c68b8a050ec9 0x5ac5ec8075016e) (w 0x2e0205bc09d0eba 0x1f8405b815302ca 0xf404e8155080e 0x13243ac84a1050a)) (q (w 0x1adc3ae89c70082 0x5dc12586f304fe 0x8dc6e28710816f 0x5c405780950132) (w 0x5565ee8236815f 0x2f6408e40af815e 0x5b403a814f02ef 0x2bb2057c0af0172)))))) (q (q (q (q (q (w 0x2be05780950132 0x8dc70f8e390921 0x2f620a7c037007e 0x38e40b5860f1c86) (w 0x1c2c248416d813a 0x71c71a875d0c1e 0x2740b6823702ca 0x2dc0a780af007a)) (q (w 0x1bca0b6c75d1bba 0x270a0b6c16d03be 0x1bcc0bd875900a2 0x5ee0b686d50eba) (w 0x1d6426a802b1b0d 0x5b436a818703bf 0x6240ef416d82f6 0x25e20bdc16d0d6e))) (q (q (w 0x1bcc0bf875900a2 0x2dc0b686b702f6 0x2c44a6817080a3 0x135468984a1129e) (w 0xfc3ae81810eb2 0x5e436a817d0d6e 0xac5a940b18de6 0x6043ac84d50162)) (q (w 0x472058c0510de6 0x2645ec871115be 0x1adc0bc86d5012a 0x6043ac84d502fa) (w 0x2dd205bc0b10de6 0x2e20b6c7e11d26 0x2c405b816d07e6 0x1b5435b84d51a26)))) (q (q (q (w 0x6040bc817d0eb2 0x5c2058c75d0de6 0x1c4205bc0b102aa 0x3640aac0950132) (w 0x2dc04a817682db 0x5b605880b702da 0x2c40aa82371055 0x2de05b816d006e)) (q (w 0x6243ac802b12f1 0x5b605b86b702ab 0x120c40683b90249 0x1d740c4875914be) (w 0x5b405b86b70162 0x5bc0a9815482db 0x5b405b86b717b2 0xaac3b241538162))) (q (q (w 0x2c043a9834110ea 0x1d644bc84a102ae 0x37c02887670312 0x46405b86b701b2) (w 0x5c4031816d02de 0x2de0a980b1026a 0x307408cc65f0ec9 0xa4c63c851b09ea)) (q (w 0x2fe4468821d178a 0x1d40ac89b50ec2 0x1d5c31982370e22 0x33f40288767094e) (w 0x1d640c486b7013a 0x2c406f80b7007a 0x3fc4a6816a82a7 0x1443b384a702a6))))) (q (q (q (q (w 0x1d640c486b7013a 0x26420a9c0b7007a 0x26c137826d1202 0x54c04dcc2d0c1e) (w 0x1adc04e8cfd0eba 0x2dc01e87590312 0x21cc38841538162 0xfc0e388af051e)) (q (w 0x1adc04e8cfd02a6 0x2c43ac803d0312 0x2de05b84d5016e 0x54e26a83b51699) (w 0x1d7467b81830d6d 0xac05b86d50162 0x5565cc84548163 0x1b5405881870eb1))) (q (q (w 0xac67b40b1816e 0x3b40aa40b78eba 0x55626a808902e6 0x2ad422a80ef180d) (w 0x1c3c3ad8b990726 0x100c20086d50eaa 0xe7420380b70d6e 0x235c3b1856f0ece)) (q (w 0x13b452f87570986 0x55426a84f10eba 0x303c67e871082ab 0x224046873b15f6) (w 0x18e40648c0682af 0x100c55a83930936 0x1d5c0aa81570802 0x101c46b839d0ec6)))) (q (q (q (w 0x1d9c2508a5f0986 0x1d6c2b784ed09e2 0x13543ae87550e1e 0xac3b280b70d6e) (w 0x131c0158152816f 0x2de3ae84d5016e 0x326294853d13d9 0x1d9c3b085770b59)) (q (w 0x556103831a82a7 0x37020abc59510f9 0x9cc1468129011a 0x5de216857882db) (w 0x37620bdca711d19 0x375438341c78c0e 0x6b41aa8b0e83bf 0x9fe26283888497))) (q (q (w 0x3aca142ce990c61 0x68c18081df0be6 0xfa618081de851f 0x1fcc114825100fa) (w 0x16540d78295087e 0x1f6446882d0012 0x4cc42d88c702b9 0x6bc03e8e8d01b2)) (q (w 0x6246ef407d911a 0xa3c5ee82e11042 0x94203ec88d00fa 0xa5404a8077118a) (w 0x119422a40778b2a 0x3ec0d180771d66 0x223403e80ed01fe 0x255a03ec2e11042))))))) (q (q (q (q (q (q (w 0x109c03e42298c66 0x1f60d7888d0452 0x8a603e835b07d1 0x8a426a817b0079) (w 0x1f41ad823f111a 0x13547618ebe80fb 0x9141ad8d9b034e 0x6043b6417b847e)) (q (w 0x1bdc07242298dea 0x3960c086ed0dfa 0xab441c869f13e9 0x29c4094822909f6) (w 0xd6c6cd83391d1a 0x94603e8355047e 0x944147cd151a1d 0x1f40d782e102f6))) (q (q (w 0x20b45ee81a282f7 0x1284072849c84a3 0x363c31840e59282 0x4a4128822901ca) (w 0x1fcc75f843f00ee 0x5ec0d78e8d052a 0x5da03bc59500fa 0x3962ca83630a8e)) (q (w 0x34b40d18afb0251 0x2a3c0af8127026a 0x91c041889482bf 0x165450c8be302be) (w 0x39942fd408381ca 0x13344e389fd0a8e 0x1ae4041c2ad0106 0x6bc0c481870022)))) (q (q (q (w 0x1dc0bd80e5016a 0x20c2e9415f80fa 0x39405a815f0eda 0x1f40bd81af00ee) (w 0xe241da887c80ef 0x18a42ef81af1392 0x2102041c5950c66 0x20c74684d1052a)) (q (w 0x18cc31686290bbe 0x5ec03e859500ee 0x1dc26a828e80ef 0x13aa03bc1af00fa) (w 0x18c42ef88d70152 0x16540d784d50992 0x3b143d1407d86b6 0x2524273876d0f4a))) (q (q (w 0x101c139828d0252 0x116c2fc80a91206 0x177c03b81a705c2 0x20e2ca81c70c62) (w 0xab43ba86ab0ee5 0x325a072c4070b92 0x57e0d38b7b051a 0x14a40948ac30791)) (q (w 0x3942de85b9051a 0x13e4041893f02be 0x18c46248a190b9a 0xd6c2ca82e1038e) (w 0x55c4e3408380fa 0x1e8a072c083035e 0x25ec27287a50d56 0x55e49f84a109f6))))) (q (q (q (q (w 0x34ec0eb800317e9 0xa3430e84f911e6 0x2dec49a815f138e 0xb84072840702ae) (w 0x165403b81af034e 0xdaa072c08300fa 0x39422d89fd09c6 0x1f404184a1099a)) (q (w 0x266203ec077035e 0x6bc4e3408390d6 0x255c30284f90106 0x20e2ca807d06b6) (w 0x92c1708ac31cad 0x20c318807d0b9a 0x1f12041c59506b6 0xa9418087791d8a))) (q (q (w 0x2ca4718812904e6 0x92c4ab86050106 0x1f41ad859505c2 0x1de45c1896880fb) (w 0x1d0454f87068107 0xc0c3bc40e589ca 0x181c72941578dae 0x109c48287a882ef)) (q (w 0x6bc170830107ea 0x5ee446863300fa 0xa34094872d157d 0x101c0bd425184e6) (w 0x16540bb82510b7a 0x5de30288850c66 0x1dd40bdc12b15dd 0x1814303807d0e06)))) (q (q (q (w 0x38cc17a8b2084a3 0x24fc2fc83aa851f 0x76c76e81f9051e 0x57c03e81af034e) (w 0xb8430284f902ee 0x16542dd85bd04a2 0x2afc1628b20851f 0x16ec294828f0252)) (q (w 0x13e40bb815f00fa 0x94417085950c0a 0x80c3f88b20851f 0x9cc1468129157e) (w 0x5dc0af807d051e 0xb842ca860509f2 0x37e42e5425184a2 0xbec17e86430d36))) (q (q (w 0x1dcc152cec1051f 0x57c128876f0e26 0x181427c81770bda 0x8ac17085a30c0e) (w 0x1c4c14741778b2a 0x94611585a30ede 0xb160d3820f03b5 0x64414782e31b29)) (q (w 0xd5463485cd0b8e 0x165411585a304a2 0x946563898c8323 0x13744c4816d0d89) (w 0x177c3cb81770b2a 0x13dc760835518d2 0x9442f685950322 0x92c72b416d89f6)))))) (q (q (q (q (q (w 0x26d43ca41918b2a 0x1f041aa8a7f0942 0x644128816d0ee6 0x5b627d859505c2) (w 0x6465908aef0e01 0x1c0a0bdc17b02d9 0x94403842e389ee 0x1c62ca86290b9a)) (q (w 0x226418082e3051d 0x1bb437e8071047e 0x5b4156819102f6 0x1f411585a309f6) (w 0x9cc5bd407182ee 0x17344e6815e82db 0x5ee2ca862912ae 0x130425084e51041))) (q (q (w 0x16642e683890c4e 0x101c27a84f90b8e 0x226418082068323 0x20e418d88910322) (w 0x366c122823f152e 0xc44156817b0672 0x1dc2ca81af05c2 0x1a1a03bc07102ee)) (q (w 0x13e46d3862d0852 0x57c29e89551b36 0x395a0afc595035e 0x1c40af824b00ee) (w 0x5dc03e859505c2 0x1de226812080e3 0x1e3a03ec3af1571 0x126c24b812d0fd6)))) (q (q (q (w 0x11843cf871d08b2 0x1284008846708d6 0xd8408784550992 0x142087c4c90022) (w 0x26404a888905fe 0x2a9a0afc5d3026e 0x32da0bbcaa9160e 0x5dc0838a9b1b5e)) (q (w 0x57c0b580ed01a6 0x4dc4a889290f1e 0x1324008810f06ae 0x5e437f410f8942) (w 0x2fbc166415f8dc2 0xb840af8ebf09aa 0x2545e3806e82ef 0x2e402d817080df))) (q (q (w 0x253451b417b9222 0x25403781790da2 0x5dc05888b702f6 0x270c1de8b7509aa) (w 0x205c3a48ebf02be 0x3afc26084c502be 0x1ae2037c10f0942 0x214a087c6f502fe)) (q (w 0xc520bbc4f302fa 0x6ac13f84830086 0x3a34260806f02ee 0x6a416e8bb68087) (w 0x4041f4805082f7 0x120c40683b90246 0x10c26081b104fe 0x180c0378e8d09aa))))) (q (q (q (q (w 0xee409180ff02f6 0x120c40683b709aa 0x10c26081b104fe 0xc52021c06f1d1a) (w 0x9fc241880d0772 0x1bc02181ad035e 0x1c1a021ce8d0982 0x482028c6c902fa)) (q (w 0x2c448d417b81d2 0xac3ac845b02ff 0x28bc4f9875e8323 0x104c3b18a2909f2) (w 0x1d74015875908b6 0x11042e242078ece 0x6441038756847f 0x1d6422d80b109ce))) (q (q (w 0x1d1445242078056 0x294c30389510c56 0x1284015875900ae 0xac409683208497) (w 0x192c0cf80f903fe 0xe7c3b083eb0d02 0x11542298a29003a 0xc2c18380850ec6)) (q (w 0x1d54387875b061a 0x129425184e70eba 0x1d9c12587530eca 0x1d6427182071236) (w 0x216058845b0056 0x172418e82d10bb9 0x2ba096c2b1025a 0x124c02b84cd029e)))) (q (q (q (w 0x1d5a057c0850056 0xf405786b7082a 0x2c422d849309ce 0x2be042802b0eb2) (w 0x1d5c0a7c41509cd 0xa5c08842078162 0x164c05483590922 0x2c4209876306c6)) (q (w 0x13341be802b0eb2 0x1d5c203808500ae 0x2bc22d82070d6e 0x139c01587590ece) (w 0xac3ac80b108b6 0x5fc3ac40a98322 0x8dc0ba40af8ece 0x303c57d8a6b17b2))) (q (q (w 0x2c422d848b09ce 0xdf4015875900ae 0x2a412980850706 0x101c523876680af) (w 0x139c48d87630942 0x18cc3ab8dd709c6 0x1d640428a2b00ae 0xae22d80b10056)) (q (w 0x369405e80750329 0x1daa02bc2931506 0x1d615182ad12a2 0x10da042c12f1c65) (w 0x30d438f40a98886 0x32f2088c09f0142 0x178c16d812102ca 0x17fc26a80df140a)))))))) (q (q (q (q (q (q (q (w 0x2745dd8cfd0136 0x26e26a803d0c02 0x10c41c1866b0bd5 0x17fc26a863313fe) (w 0x4046a482f282ff 0x5ee0bd816a8323 0x113c08b82dd0629 0x2a440bf80bc822f)) (q (w 0x9b4137824113c6 0x218c616860f115a 0x3fc0c886011776 0x5ec08b81250082) (w 0x17fc26a803d013a 0x2c4561822882ff 0x101c4388a0309ca 0x89a103c4d510da))) (q (q (w 0x17c02e89070ad6 0x7e41318207017a 0x1c1202fc09d0c66 0x81e2c18e8917aa) (w 0x81c120ca770df5 0x17c1368c2904e6 0x18cc54889ff0a36 0x1804294809d09aa)) (q (w 0x66a02fc5ff0b9a 0x2a0c4cb8b1f1856 0x178c16d833300be 0x5fc0d682d7140a) (w 0x3fc08b81250082 0x6440bd80fb02ca 0x27431986010bfe 0x652020c4d5007a)))) (q (q (q (w 0x31d4501405f96c2 0x243423f411790da 0x15142ba8c91194a 0x17f4313867f0a52) (w 0xdac3ac41259b5e 0x138a0bfceb702f7 0x17d20c8c4e50656 0x1bd43b58777021e)) (q (w 0x30f43ac410f8ef6 0x26fa103c0b10eae 0x1bac37484550b9e 0x25f4057424b8daa) (w 0x1b5a057cba50496 0x92e36686dd1a12 0x271457081310935 0x23c2098c4a70826))) (q (q (w 0x81a128c0f501ee 0x2fd42b8427f903e 0x366c27c8b07042e 0xb8e3198d051196) (w 0x150c50689c91279 0x2e945e084a10d9a 0x375c27289050dd6 0xc44319850f0262)) (q (w 0x104c36f86d90dc2 0x138a18ac6dd0dce 0xd541a983219662 0xd544ab8b7086ab) (w 0x18cc18a82e3174a 0x1b6c26a86dd0022 0x116c4ff8ba4862b 0x4c4373891b06ab))))) (q (q (q (q (w 0x1b6436e850f0dd6 0x151464441318dbe 0x116c5e08363940a 0xd8e1b186008757) (w 0x27ec6e58dd70dcd 0xf2c2f085f91912 0x4431983ab06c6 0xb321b1c6db0dba)) (q (w 0x1b8422a80ed18f6 0xc541b183af974a 0xc4400886db0262 0xeac271436389aa) (w 0xd5c36684a9075e 0x1b6c18a813106c6 0xc4426a80110dba 0x20fc73d87d08263))) (q (q (w 0x307a18ac40717ce 0x27ec08d8c510292 0x135401e860113fa 0x11fa08dc40710c6) (w 0x283c08d853d0a8a 0x129c6eb84e7062a 0xf428784e30942 0x246c3e8411b89aa)) (q (w 0xb8c59283159bae 0xf4476811b041e 0x15041df411b89aa 0x14f451784f90b52) (w 0x1e9a1b1c2e313fe 0x135401e83630236 0x74c01b8032875f 0xf404e816b1666)))) (q (q (q (w 0xbec66b403389aa 0x1afc14482fd06de 0xe2c1c68033183e 0x1d6422a80ed08a6) (w 0xc44287811b0e3a 0xf41b185ed11da 0x102019c3af09aa 0x16c2020c8630136)) (q (w 0x7b423f409b8512 0x2b8441f411b8bc2 0x313457a411b8236 0x9cc25082a30bc2) (w 0x16c427285c91bd6 0x307c2e6811b0136 0x1e9a08dc52909aa 0x307c08d86bf0136))) (q (q (w 0x180449685290082 0x143c019845b0bfe 0xf41b1886311da 0x7b4648403389aa) (w 0x284724409b8bc2 0x32a467888e509f2 0x46e26a803d125a 0x22ec570809b0f39)) (q (w 0x26c6db85fe8137 0x246c3ce409b9176 0x2e1c2c78de283db 0x27f464881ed06a2) (w 0x2740208db308b6 0x1e3c08d809b0d7a 0x18cc43183630066 0xce26a803d11da)))))) (q (q (q (q (q (w 0x26e2a084f91b8d 0x47409083bd0911 0xb742f28c8502ca 0xd8e0d684d50996) (w 0x254416f844d1581 0xd44319862b09aa 0x1c7c6bc8810875f 0x4fc55643b78d2e)) (q (w 0x48c07184888773 0x39e42938025023a 0xf427c80ff03a6 0x2c9c53243bd89aa) (w 0x2c7c1db813d01f6 0xcc31983b9077a 0x13e426a803d11da 0x74c30a8b72876f))) (q (q (w 0x31a41d782b9034a 0xee41db835106c6 0x26c019863311da 0xd8e27c84d5007a) (w 0x1400381d31631 0x27a4067811c875f 0x2ee40b381691636 0x83c1468a7114f2)) (q (w 0xd8c1d78b1f0d3a 0x23b431984f916d2 0xd8e26a803d0136 0x4f455881d30cf9) (w 0x86c1df8a6502ce 0xee404d836300ca 0x18cc26a803d11da 0xede33e84f886c7)))) (q (q (q (w 0xef60508cdd03a6 0x27412281f10541 0xf410d867d04d6 0x2d741e741f189aa) (w 0x7c40e4869d10de 0x2a545328337019e 0x2d2c0cd813d01f6 0xf43198bfb0436)) (q (w 0x37c451640cf89aa 0x2c0c70187410672 0x9a40e28a31183e 0x135409e803d013a) (w 0x7240ca80fb1786 0x33c27c8b690aa2 0xee40198363077a 0x18cc26a803d11da))) (q (q (w 0xf41dc805e8067 0x2a5202fc63309aa 0x28c40888e8d1c06 0x74c02f809d04d2) (w 0x135401e86330392 0x45a02fc4f916d2 0x3a4071845b1582 0x47409181370652)) (q (w 0x940b581f902c6 0x2c7c13782710236 0x339c2a885271c56 0x18cc27c8b6900be) (w 0xcc26a803d11da 0x29cc08d8c9e804b 0x59c0678e8d1192 0x19f413580a1013a))))) (q (q (q (q (w 0x945a5821b0066 0x135401e88ed0772 0x37c4524405f8c66 0x2c0c2fe86010b52) (w 0x74c0ca80cf027a 0x2d2c02f81c90a36 0xee40128bfb0436 0x18cc26a803d11da)) (q (w 0x29c44d38e8c804b 0x18cc032821b077e 0x2d1c19a405f89aa 0x3a3409b89e914ca) (w 0x37a40b5406594e2 0xd3c16f82b90222 0xf409b88b901be 0x58441840cf89aa))) (q (q (w 0x2741498b6116e6 0x83c64780cf1d1a 0x17c27c8b6900ca 0xee401980250136) (w 0x4c401e825311da 0x1c7a012c4d50c66 0x38ca019c00f0312 0x6d40fc82eb1242)) (q (w 0x2741568a8314e2 0x19619e8d3080bf 0xbf466b89ff0fed 0x39422d846305f6) (w 0x3adc180836f09ca 0x1bcc5f4809b8a1e 0x2b9a067c2730dda 0x33b42fe87a70a52)))) (q (q (q (w 0x1e3c13985c90b9a 0x1d6415688210d7e 0x42c012876d11da 0xbaa071c4d5007a) (w 0x45e0b580e981da 0x6d40e98195026a 0x135401e827119fa 0xb5c67688c88237)) (q (w 0x78c21b4161857a 0x78e07d80d901ae 0x27c133819b163d 0x6d407441f18142) (w 0x78c0f8827102d6 0x135401e88ed02c2 0x46a074c10b004a 0x33a074c0e902ce))) (q (q (w 0x38c01e88ed1a12 0x26da067c4d51d1a 0x364090811d00fa 0x2840b4826703e2) (w 0x53a03ec4d5007a 0x3c38d84650312 0x74c08b813512be 0x1f41388cfd036a)) (q (w 0xf415680cf01d2 0x139a067c0e309aa 0x1802074c0b1103e 0x105401580e90192) (w 0xf447686b70eae 0x33e06780e309aa 0x1d4c38982730135 0x1ae40c4876b082a))))))) (q (q (q (q (q (q (w 0x6245ce876a8137 0x92434e41178d72 0x1dec0408e390c5a 0x4d408b84a1094e) (w 0x22bc67e81d3032a 0x1dc404d807d04e2 0x23b431980e3019e 0x42c01284d5007a)) (q (w 0x2c7c10e84f880fb 0xec08e40819562 0x22ac316816302a2 0x151415040cf8c66) (w 0x15942c4851f0aa2 0x1284253877b019e 0xc113877104c6 0x5ac093849b047a))) (q (q (w 0x26c67e808101fe 0x42c01288ed0eda 0xf403e826504c6 0xec0b1409b89aa) (w 0xee090812301be 0x202067ce330055 0x48406681410076 0x19c1138bfb019e)) (q (w 0x23b4319816b024e 0x98c0fc810b004a 0x8f426a803d04ca 0x3ec07f80808077) (w 0x98c132809b0076 0xee26a803d00fa 0x5640ad80bf0089 0x84400580df179e)))) (q (q (q (w 0x59407d819500ba 0x5a413781c901fe 0x17626a803d0076 0x1564684881d0de5) (w 0x101c02b407d83f2 0x1d6440f80e9040e 0x1f402e8041103a 0x940768b6b1cc6)) (q (w 0x2040da810b11da 0xf407d816901fe 0x28143bd405789aa 0xf1422d8bd711de) (w 0x240410e877508aa 0x15c3b5876d0e2a 0x3ec0b480ff0102 0x135401e8b6b01da))) (q (q (w 0x7d202bc10b004a 0x180401d81231d0e 0x135401e88ed0082 0x1f623282b280bb) (w 0x30440cb80d90ab2 0x135401e803b0242 0x1740fc810b004a 0xdc091409b80ae)) (q (w 0x2840e9826f0076 0x156205fc4d5007a 0x364067ce8d1d6e 0x26c0908c11032e) (w 0x9426a803d0076 0x15c05f81f90216 0x19c06681968137 0x26c04e816b0242))))) (q (q (q (q (w 0x15c26a803d017e 0x2fe71987148137 0x4cc7198b3b0935 0x7e40938067017e) (w 0x4740fa852481c7 0x33f406c809d04d2 0x25a206cc4d5007a 0x7e406740e98452)) (q (w 0x116c01580e31bce 0x42c01288ed0136 0x33e26a803d00ae 0x33c60880d90335) (w 0xec0b5826919ce 0x9447280e31bce 0x23b404d802b00ae 0x26e08584d5007a))) (q (q (w 0x183c01b8e351db5 0x2840e9826f0076 0xf45b580570136 0xde085802509aa) (w 0x15e05081d304e1 0x26e67e81350329 0x12a4598889d0de5 0x33e24d84a11676)) (q (w 0x1db43ac8aef0df5 0x49c04d80cf01b3 0x2adc175409b82d6 0x4ac1fa40e38eae) (w 0x8c208bce630082 0x45c3bb82291676 0x33e26a8633019e 0x1db408bcdfb01b1)))) (q (q (q (w 0x135431980e3019e 0xf042508496819f 0x2cc558806d02b6 0xf41368e63179e) (w 0x59406780df09aa 0xa4c04d80ed01f6 0x9b40da803b0c1e 0x23b45b5863304e2)) (q (w 0xdc02b810b004a 0x2d9204dc4d5007a 0x2ce0d6893901be 0x27c0598e2715e9) (w 0x5a4441826b02ce 0x2ce26a803d013a 0x33e0958d0901b1 0x33e0678e150df1))) (q (q (w 0x3662448ebb0711 0x112407480cf10d2 0x33a071cb6b08b6 0x281c120810f08ca) (w 0x147406d800d09f2 0xecc0ca82b3079e 0x2ee4022837d0d0e 0x38c02e812303ea)) (q (w 0x9ac44180b31d1a 0x2740b4803b1526 0xdc02b809b013e 0x42c01e802511da) (w 0x64201bcb6b09aa 0x33c08b88a90952 0x1db4450899e8077 0x383201dc03b00bb)))))) (q (q (q (q (q (w 0x5ec68486cd17d2 0x105471e409b8ba6 0x26c3b5876d0d72 0x26e2e9803b06aa) (w 0x1d62059c5d302fd 0x2cc23380cf85fe 0x135401b809b0262 0xb2c1a48d0c8137)) (q (w 0x1e3a059c5b106de 0x39bc67d40db975a 0x3a672a86be81c7 0x27fc73580db01c6) (w 0x3b465b410f974a 0x135401b82f7022f 0x2dac08b8c7a8237 0x2c6a08bc4d5006e))) (q (q (w 0x126a090c2f302ca 0x49c09f814f9946 0x1634516415189aa 0x5ac05180631d6e) (w 0xaec17681511afa 0x46c0ea81170242 0x135401b85d30c66 0x3a7c3b6411796f2)) (q (w 0x45c75b86bf0df6 0x43c2e98b790252 0x26e26a80370136 0xa24059838d0c3d) (w 0x1b7435f86fb0f4e 0x3adc60f871d0f1e 0x43c04d85ed13fe 0x135401b85d30a1e)))) (q (q (q (w 0x2ce18687a88137 0x12dc6dd8c4903ed 0x138c2038c1f0942 0x45e2e9863309ce) (w 0x45c059c0b30db9 0x3b40468a32822f 0x139c22a878f0d7e 0x46e1298c1f117a)) (q (w 0x16fc1ac853f17a1 0x138c20384a1096e 0x27fc08b80b309ce 0x174c5b586330236) (w 0x135401b8b39021e 0x307c273409b8136 0xdc2e986010a7a 0x38c42e411789aa))) (q (q (w 0x4861aa80db01d2 0xdc09081170599 0x39aa08bc09b09aa 0x1afc0bd835501c6) (w 0x135401b81170f1e 0x33c36e409b8136 0x1abc18686c8819f 0x1b6c17f875681c7)) (q (w 0x101c47d8c1e822f 0x174c273817a8243 0x26c246812108b6 0x362090c4d5006e) (w 0x36643488fb006a 0x3645bc811b0251 0x116c2e9812116d6 0x135401b809b091a))))) (q (q (q (q (w 0x11540768a328137 0x1e3c35f817b011a 0x3b4432e839881b3 0x107c20d84a313be) (w 0x46e27384e3082a 0x1af422983fb1465 0x139c22a811b01da 0x48606c85d30a1e)) (q (w 0x46c35787510d6d 0x174c28780d90242 0xdc129829d06aa 0x36604d827309aa) (w 0xdc26a845b021d 0x7446a3861e821f 0x16c436e817b0a52 0x1b9a08dc5d31bae))) (q (q (w 0x1e3a090c7a71c1a 0x307c090811b09ce 0x9cc26a80370ba6 0x43c06c81290136) (w 0x178417f8b708237 0x27fc676802b14c6 0x174c5b5817b059a 0x7446188ad88243)) (q (w 0x43c26a80370242 0x4a408d828d0522 0x2d2a04dc09b01b2 0x69206cc9dd0336) (w 0x36427c8de519ba 0x18cc1dc8351162a 0xa4c04e8b6b0c1e 0x3afc01d40d98136)))) (q (q (q (w 0x43e01b82cc8077 0x46e0cd856500ad 0x126413183b1138d 0x178444786290236) (w 0x4d4099810f1bca 0x3640b5803b06b2 0x183c01b84d50c66 0x26c149809d16d6)) (q (w 0x1fc47c852681b3 0x31e443885a104c6 0x46e14582930c66 0x268a02ec36100b9) (w 0x7e471987670162 0x1c42090c19b00ae 0x46c44581d316c6 0x4d4099805d0242))) (q (q (w 0x13540b58127026e 0xa4c139809d006e 0x1bea090c0d90136 0x21b40c887ab1092) (w 0xa4c06c81211d7e 0x26c01b84d504e6 0x21b40c88a0281b3 0xd4458a81a48243)) (q (w 0x36cc44d8c8f0242 0x135475f803b10b2 0x48604e826d03f2 0x4dc09980bf046d) (w 0x7e40b58c11024e 0x43a05fc09d04da 0x29bc05f812110ca 0x52401b8b6b01b2))))))))) (q (q (q (q (q (q (q (q (w 0xdf440040bf8136 0x2ff44678b5b010e 0x38aa06cca6f04de 0x98c10d810f89f2) (w 0x183c149803b14ca 0x2dac26a863301b2 0x59404d8149013a 0xee01b80bf15a6)) (q (w 0x81a06cc9a7021d 0x228c087c6d508ce 0x4844e987588243 0x13d47318cb7140a) (w 0x48626a805d03f2 0xec41ac89c70cdd 0x89c09085510236 0x3b4319827101b2))) (q (q (w 0xec01b80bf15a6 0xa4c04e8b6b0c1e 0x180206cc09b0516 0x271c2a181519cc6) (w 0x18cc1ac85e10c56 0x146c0a8415b96d6 0x321c40e815282a3 0x54408d8ea30a52)) (q (w 0x183c13980ed02b6 0xb340da829316d6 0x3641318a6500ba 0x1354319860f0526) (w 0x59404d809d16d6 0x36601d8037017e 0xd640ae862105bd 0x18cc09082cf0ad6)))) (q (q (q (w 0x34c065816501da 0x89c467807f079e 0x2dac0a48c8f1286 0x29bc5fe81090076) (w 0x26c04e80d904da 0x32e01b80bf15a6 0x9bc1368c571261 0x150c4e3888e8237)) (q (w 0x32c2d08ea306b2 0x250c113811b0242 0x2ff44678c8f00fe 0x364537826d0212) (w 0x2fc0768ad30076 0x1354319809d0292 0xee04d803716d6 0x3b6205fc10f0eb1))) (q (q (w 0x14c448c82f1104e 0x173406083cb0bfe 0x18cc4518ac309ea 0x17405f82ad0252) (w 0x32e26a80370076 0x3042988caf05e1 0x32c451833909ea 0x2fc094805d055a)) (q (w 0xee26a80370076 0x2fc01d82ff0261 0x39b201dc03709aa 0x33b202ec53d01e6) (w 0x9436b80bf8ca6 0xec01b84d500ba 0x174015860080bb 0xdc166803b0a7a))))) (q (q (q (q (w 0x1765308a328077 0x3b41c683fb0d02 0x247c27380470946 0x1e2c22a8453030e) (w 0xc3418287a90e66 0x11e5d28ed11c82 0xcaa060cd710f51 0x1f42065c45b13fe)) (q (w 0x17246eb85cd024a 0xbcc33d82a30732 0x128c1cf80ed1046 0x114c22a89df094a) (w 0x61c27184e71236 0x4ea06cc50f08ce 0xaec19a871f1b7e 0x2ccc71b8b1b03f2))) (q (q (w 0x69c26a86330f4e 0x75476880d90622 0x11c1718d7f036a 0x18cc26a80370076) (w 0xa54432410f835a 0x127c27a88f48237 0x34ec12483c10ada 0x1e46d4412183f2)) (q (w 0x19fc24c82411db2 0x172c2e684f51b5e 0x69c26a86330b92 0x338c076811480f3) (w 0x1e4151831305e6 0x7e410187a50242 0x3643d3876d1c6e 0x292c0da811b1da2)))) (q (q (q (w 0x26c02381ad021e 0x135401d8633006e 0xa6c0f58d7e80f3 0x329405585fc81b3) (w 0xb7465e8320821f 0x27fc6768165088e 0x61c5058c25183a 0xa5c0878a6308ce)) (q (w 0x94c5b580d90a7a 0xdc04d803b008e 0x17fa06cc07909aa 0x2ae22d84670156) (w 0x349c733886d0bcd 0x122c1c188b30b42 0xb546d785ff0796 0x2fdc29485430996))) (q (q (w 0x11540768c2505e6 0x24bc60581f70156 0x364432825316d6 0xdc04d804700f2) (w 0x36601d863309aa 0x115407684e91849 0x7346bf40ab8156 0x13e405583bf021f)) (q (w 0x94c023807901b2 0x11e26a803b006e 0x28e460b80030101 0x27401d81d104e2) (w 0x312437740798136 0x128437586e701da 0x138c48d8dd708aa 0x177c72683aa8103)))))) (q (q (q (q (q (w 0x2f042ff82b50a86 0x20422d8ba50196 0x1b7436d86730496 0x4a402380250022) (w 0xdc5b584d50c66 0x18d4012c0790076 0x39fa01dc607006f 0x11e09e8a9504d2)) (q (w 0x127c35183c50e35 0x2c7a03cc127027a 0x20605080251dae 0x1e419782b90329) (w 0x9a404f80a11612 0x349406b409b84ce 0x17fc22d80a9032a 0xb6c16982d900f2))) (q (q (w 0x2ae4bf8aa48153 0x21b425988e91d71 0x1c42065cd6d10ea 0x2a40e280cb0602) (w 0x26c19c8e030156 0x9a41338b6b0d3a 0x27c04081c903a2 0x692040c03b0142)) (q (w 0x2ac204dc2cd1626 0x4f409f832900ae 0x2ae01281710153 0x65203cc07902e1) (w 0x19f4583804700ae 0x26a023c6090436 0x9461781d3004a 0x32dc5898de88137)))) (q (q (q (w 0x32e1388219004a 0xe2c29085b7171d 0x9422a845b08b2 0x9402384f90196) (w 0x5cc076826f0352 0x2a1204dc09b004a 0x13e404d87f51776 0x9404080ab008e)) (q (w 0xa840178c188137 0x9bc56e8b1f0a4e 0x2ae27c8cf1004a 0x2ac0e98c2f00f1) (w 0x2a45324079804a 0x19f472480470d3a 0x1e401286090436 0x11e040809b16d6))) (q (q (w 0x11c0e883b71901 0x126a023c1290102 0x20cc52740798966 0x20608586330ba2) (w 0x20e424d86110b91 0x1aac3d940a9855a 0xe142838793128a 0x33ac39240ab8a16)) (q (w 0x13dc11a87928197 0x6c40d787390f5e 0x12844bc40d78356 0x2d54627855501b3) (w 0x14741c5845308b6 0x6ac39c85090a0e 0x35e06b81b1035e 0x135406b89d10f65))))) (q (q (q (q (w 0x45626a8aea81af 0x13ca06bcead01ad 0x57c0c18beb0196 0x6bc0d583810362) (w 0x32e3708387070a 0xd0419f82850f7d 0x142c28683810672 0x4866668b408237)) (q (w 0x123c58e81350101 0xe040a18beb0ade 0x18c2040c4d5070e 0x1bfc1ae89770942) (w 0x143431a860b0102 0x6c40d784d50a16 0x154c06b877110c6 0xaa463f86168103))) (q (q (w 0x1c8443a85c90956 0x303c60b41258f06 0x16e45ff842f0532 0x1bfc5f581250f6e) (w 0x181439c8c4f1792 0x142404087b30c6a 0x1eec08d84d50a16 0x6bc06b877110c6)) (q (w 0x1fd2040c1ab0362 0x6bc0d581b110c6 0x362040c08101af 0xda4272411b88b6) (w 0x16e4562840710ea 0x2043d0850b0a12 0x1ce404087a1094e 0x4960d881af0356)))) (q (q (q (w 0x61c3ae8eb10dc1 0x3a841b782ad024e 0x4a404087a11a5e 0x19643d98bff04e6) (w 0xc4409281af0a0e 0xa4c38686c08277 0x1e8409d8bff04e6 0x236c392413b8102)) (q (w 0x13cc6758bdd08b6 0x13940c4806f09c2 0x1284319859f080e 0x18c44128b890dfe) (w 0xe0409d8339067e 0x14241c383850a1a 0x6bc0d881ab0a16 0x4ee09280810f42))) (q (q (w 0xdbc27282730b81 0x128419c850b0a12 0x1bfc0c086071032 0x4ec3b8862306ae) (w 0x49604087a1024a 0x1ebc3c984130155 0x6bc0d581b1004a 0x4943db80810f42)) (q (w 0x104c09040ab8c6a 0x6ac0d8879316d6 0x1edc04087a1035e 0x2ac30287b3024a) (w 0x2b146278e768157 0x2043d087af10c6 0x6ac05581250f6e 0x2c72090c1af0362))))))) (q (q (q (q (q (q (w 0x346c31980cb167a 0x142c09489230442 0x4943db80810f42 0x6c40d580ab0e72) (w 0x147c0188771035e 0x48428385090a3a 0xc440480d68063 0xc609085090a0e)) (q (w 0xc43d984a71181 0x4943db87710682 0x2ac39c80810f42 0xc60d881af0356) (w 0xc601886071031 0x1ce2055c4211b39 0x1e842508031094e 0x6ac0d881af0102))) (q (q (w 0x116c5aa8bca8063 0x2043d08793138a 0x6c40d781250f6e 0x304a018c0310356) (w 0xc46ee408181da 0x1afc6f584e48197 0x217c2c5854e81af 0x972090c85f0b2e)) (q (w 0xe22092c25b11fe 0xc440b413b8062 0x54601888d68293 0x23f20a9c0311199) (w 0xc4006415b8062 0x2e018800a801b 0x28a2003c031000d 0xc44f8415d8062)))) (q (q (q (w 0x5860188a3c82bf 0x19e20b1c03113f9 0xc462941658062 0x5ee0188c0a82d3) (w 0x344a0bfc03118c5 0xc426341918062 0x6be0188cf88357 0x7da0d8c0311351)) (q (w 0xc452f41c98062 0x78e0188b8c839b 0x270a0f5c0311859 0xc467b41f18062) (w 0x7de0188d4083eb 0x364a110c031101d 0xc470142418062 0x9260188a50848b))) (q (q (w 0x1a72131c03118dd 0xc44dd42678062 0x9be0188c6084d7 0x31b2142c0311481) (w 0xc467a428b8062 0x9e601882788537 0x298a14ec0311b4d 0xc460142a98062)) (q (w 0xaf601889808567 0x343a143c031050d 0xc421242cf8062 0xb6e01887f285b3) (w 0x155a16fc0311ac9 0xc408642e38062 0xc601883ae821b 0x35fa190c7230805))))) (q (q (q (q (w 0x25543c5417f82fe 0x38fc20385750602 0x154c1b9837107fe 0xd56180878a86a3) (w 0x268a1a8c3510ef9 0x228a1abc3410fc6 0x182401b435986ea 0xd443c383590ed2)) (q (w 0xd661ac876886a3 0xdc428c82e71b05 0xd461a8878506ea 0xd761ba83711125) (w 0xb2435282fd0cb5 0xddc38b87810bda 0xd541ba85cb054e 0xdcc2b081fd11ee))) (q (q (w 0xb261a8878906ea 0x18241ae80370f09 0xb2639f82c90f0e 0xd621aac22f0cd1) (w 0x2046c142c98592 0x1dfc20b86bb0592 0xdc43be87db07fe 0x2061a8878906e6)) (q (w 0x172a164c45b1341 0x40417982a306ea 0x1d544ef84670db2 0xbca040c77f0102) (w 0xdc420243518996 0x3b46c1435986e6 0xd6404484d502e6 0x336a040c77d0102)))) (q (q (q (w 0x182427c4359869e 0xd8e2f1813a86bb 0x39245978a6503d5 0x9dc4b841eb8436) (w 0x2b5210dc23904fa 0x295409d4371995e 0x2b6c1b9cd670322 0x382c20989ed0872)) (q (w 0x1d7c3218d570a56 0x32b411783010eb6 0x97c12e818d03c2 0x9f46e883710596) (w 0x20412982cd1102 0x1d6421c837283c3 0x102c209840f0d02 0x8ec1858d57033e))) (q (q (w 0x1d6c74787650ebe 0x3744165827d0e1e 0xdce0408253059a 0x34e43bc8a8907e9) (w 0xb3406587d31a36 0x8c421d897286eb 0xdd44108d970826 0x377c1b9830105fa)) (q (w 0xb2c0f08089011a 0x18da0f0c88106e2 0x2460408091011e 0x1f0a0f0c1e115a9) (w 0xdc63cc802513e6 0x20418c83090c85 0xf84373872f0f6a 0x199c0e143738f4e)))))) (q (q (q (q (q (w 0xc6417f825b01e2 0x67413a822f08aa 0x217428786e70f6a 0xb442e4419d8102) (w 0x135c0ce8373058e 0x70e4bd889e833b 0x354a10fc21f1131 0x289c1f542c78c0e)) (q (w 0x1f1424f8b851b42 0xe4c22887ad0e4e 0xf1426c8b410d56 0x2042318465136a) (w 0x2d2c5e6877285a3 0x13ec3e087c5178a 0x13641ff4319804a 0x16444784373892e))) (q (q (w 0x3d407b8ed106e6 0x116c18c839108b2 0xb4422e846308ca 0x31c07c4319804a) (w 0x19442e48415072a 0x10434185cd0d6e 0xe4422c8d010bfe 0x2c440f86d50ebe)) (q (w 0x116c01283190eb6 0x1174233846309aa 0x270443d40418102 0x101424b849f009a) (w 0x204234845f11e2 0x127c51f868a8633 0x2044788479080a 0xea4173851686eb)))) (q (q (q (w 0xb9e3d1839108b2 0x1e9415183dd0ed9 0x26d42e48ac3024e 0xdd421d843d0936) (w 0x3d407b831905ce 0x1e8c1c8845901e6 0x1d6438e879f004a 0x33a020c4d50082)) (q (w 0x33e0208dd109aa 0x1762173c27d17bd 0xb9c42e853d135e 0x1b5426a8ba50a52) (w 0x2e94067860108ce 0x116c02081291ba2 0xee45a5404189aa 0x13dc3b58797019f))) (q (q (w 0x1e542e485c5055a 0x1d5c319802509f6 0x11943cd85ff0b9a 0x10406d878f007a) (w 0x1c9a020c4d508b6 0x64e0c681930ae6 0x18cc5be8c651005 0xdde3a0879a85cf)) (q (w 0x3802067c633019d 0x4bc0298c99116a 0xfac3e387010c6e 0x1c9c31988ef0952) (w 0x127c4da84a10f5a 0x114c1c683c5122e 0xdca1bec0810f82 0x127c062837d08a2))))) (q (q (q (q (w 0x1f0426a87a3078a 0xdcc168845486e7 0x1f043ca84d50f46 0x18040f78d7e85a3) (w 0x33f46638ab086e7 0x12a401e8701178a 0x127c24b86e3024e 0x135c3af82d10ea2)) (q (w 0x118c22e874286fb 0x116422980f701ea 0x2243af837d07fa 0x70e0e1827886fb) (w 0x33c2ba8e250ee5 0x1b8c1e0803d0ad6 0x135c253875111de 0x13ec31981c30f8e))) (q (q (w 0x13543d142798ebe 0x2044b0427984f2 0x1c0b48b5e8703 0x2e5c1748458800f) (w 0xe163fd87c88707 0x1b9c3d38e6b0309 0x1e645c287c8870f 0x3ec469882a8713)) (q (w 0x1d8c3fc8838872b 0xfe40998777072a 0xe56002882b024e 0x4cc1d5c7f70935) (w 0xe5426a87a7024e 0x22c47883fe875f 0x118c22e84870642 0x1ed43978371004a)))) (q (q (q (w 0x307c3cc84d50f4e 0x37441d78de70d8e 0x30c07d839509aa 0xe56095862e8117) (w 0xebe18887050ff2 0xec617082f11ce5 0xec414d8c710f9d 0xb8404582f10dce)) (q (w 0x135473583708763 0xec604583b10767 0x1f3c19084070355 0x22422a846d08c2) (w 0x1b1c1c384d5198a 0x1cbc06182f10762 0x1e6404586e70f6a 0x5ba1c3c2e10266))) (q (q (w 0x414099808b0766 0xeba1c3c3870ec6 0x1b9a1c3c387020a 0xe1c3b1808b05fe) (w 0x1f444a887f6870f 0xaec1f0891b09c6 0x39ac3d383870eee 0xbc422a42bb8116)) (q (w 0xaee0458e6b0576 0x1b9c17f8a370ec5 0xe1c3bb813d0116 0x812045c2bb09aa) (w 0x20427e42058102 0xbc604086408577 0xdea1c3c08113b5 0x204340437b8102)))))))) (q (q (q (q (q (q (w 0xec60408682875f 0x27521d9c0810c6d 0x2044ca43b78102 0xf3e0408cc8877b) (w 0x16121f0c0811555 0x2044c743e98102 0xff60408d3287e7 0x11c2000c0810001)) (q (w 0x204688440b8102 0x106e0408e06881f 0x52a20fc0810959 0x204668414b8102) (w 0xe9e04083a68843 0xaf2040c08107d5 0x135458e42bd827e 0x108e26a8cd887d7))) (q (q (w 0x7aa212c4d71251 0x135411041eb8c12 0x37600480dc8443 0xb3a213c6051015) (w 0x181c00342df85be 0x10a626a883c800f 0x70a0eec6b503b9 0xc15e41c38c0a)) (q (w 0x39e00480e6857b 0x10ae1b782891bbd 0x846108824700d9 0x20443b38a590e51) (w 0x1bac07d810101fe 0x91e151870902f2 0x2eba216c27b1ad5 0x3544136443183a2)))) (q (q (q (w 0x27cc44b856d08b6 0x1f1c319821d0f3a 0xb9c0e4843109f6 0xb9c0bd8c171966) (w 0x6043d541c99966 0x2eaa173c17309aa 0xffc09483c116ce 0x143c20a84fb17b6)) (q (w 0x1a9409644378722 0x118c22e83b706f6 0xf0c3a084e70836 0x1ef421b877b07fe) (w 0x11641c884150e6e 0x270420d412d8722 0xdee07a8451076e 0xdbc0f4833b19ad))) (q (q (w 0x4d442343b78b62 0x6d45cb43ff827e 0x21143e687c71802 0x27c1388067013e) (w 0x91c173406780ce 0x9cc033836f063a 0x49c04f83ff180a 0x4d4384813f0ef6)) (q (w 0x49c1ff883880cf 0x19c3b3813f0ef6 0x91e050880480cf 0xb9e375830d0fa5) (w 0x195a123c107048d 0x7060e08665060e 0x10de18d80530639 0xdbc27b833d051d))))) (q (q (q (q (w 0x1cbc3da87c90602 0x1e6c18186da8883 0x110e1d9863c8607 0x1af2223c4d70021) (w 0xda418d444d813a 0x3b472e444f855a 0x117e22e88f088a3 0xe9e1a683a706dd)) (q (w 0x1d8a202c3910809 0x2abc09444699aba 0xb2c1d48d0c88db 0x3392238c36f1bae) (w 0x2cac10944798c66 0x11fe50f83b08427 0x102420083d509c9 0x100614b8dba87ab))) (q (q (w 0x16c42d7823b08e1 0x122618285dc8907 0x4a2246c9ff0ec5 0x12cc29b448f9086) (w 0xbaa248c5ed10ea 0x14dc382449395b6 0x1fec3b6449d8e12 0x6243d544ad8f4a)) (q (w 0x6243d144c18d96 0x222c09444c38d86 0x131e0998dc4898b 0x22fa268c71506c2) (w 0x1ae226ec2730b7a 0x29c409444e98306 0xa0e14187d289d7 0x185a276c08b0d19)))) (q (q (q (w 0xec2278c5cf0682 0xa4c09444f38c86 0x37c1a7815889eb 0xfc1e680b881bf) (w 0x18cc15e8dd0807f 0x2e609b8ceb1216 0x2d84416809d1ba1 0x4dc6af80b90d46)) (q (w 0x5bc6f38dd08173 0x115c01287c082b3 0x4043518ceb0082 0x1e5c0ac80ed01f6) (w 0x4d409986a2857b 0x27cc3e042bd857a 0x2cdc020888b03a6 0x2f7404c87971ba2))) (q (q (w 0x2e415e800301fe 0x29740fd853a8173 0xda420780910c7a 0x2461b682fd05f6) (w 0x2f8c0c080b90e05 0x2e5a05cc4d7187e 0x158200cc0170032 0x1b72029c05300aa)) (q (w 0x1b7202ac5a30656 0x128403781d389ca 0x79c2d542bd80aa 0x15d42e284f70b5e) (w 0xd6c34c8bb10c5a 0x129436683af1432 0x2e8c31981d30952 0x1b74231845d0dbe)))))) (w 0xaf400885cd00aa 0x2ac6dd0b3a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17530678889124769464139782),(3,76471457997162163891142791),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,123155503128600),(9,1115158413742489773173568690765327174625009678),(12,58830784421895),(17,9335183041708808675494),(18,1892575),(21,14564114486),(24,8892371074009718390919),(25,8264798949741574537249),(26,123159598211216),(27,2048231),(29,16980435131),(30,123160269013145),(31,70729650586742192195354764),(32,14966767705),(33,1139532212229767201),(35,127006143774766),(37,69823804520032289587585095),(40,1116978479159509025),(41,58830448975883),(42,4969745017436256805810632032722968),(43,127005338452103),(46,1000310865633308242069294432270),(47,1085463727194988599),(50,2150187987980487541398178663563298),(51,1135003323767808124),(52,1126029114626760843),(55,139103053217825),(56,139104395567159),(57,6936682921528952774796),(58,1139497022622457907),(59,995414279200120982),(60,8388845594),(61,86321730297995),(62,9150593969141519753305),(64,1747451637511462984),(65,9150593969141519433760),(66,32439284350987),(69,16107331696),(72,247611886318976968424062984210),(75,72544219934816898037104779),(77,9150625494890412630188),(83,74962256289212361784475745),(84,68723436609562),(85,62129655521297),(86,130303873360038),(87,1135043460573085848),(88,12214255649),(89,136354475475040),(90,139103120613533),(91,123707273224246),(92,128649974784033),(95,1121528813869031479),(96,1135043460572577885),(100,9187528014426342031414),(101,139103321661585),(103,8670987650767372337327),(106,1121528811051475117),(107,9298167898636351176720),(108,15101263965),(109,123155503587406),(110,842272646657892496),(111,6899897521421925163148),(112,16846266539),(113,136349643571216),(114,9150593952644885774368),(115,67102319775117888913080459),(116,1008889889079107600),(117,524940984886627431325157736595),(126,100617461899411),(129,100617059246215),(134,549711876185148496196490444952),(135,136904701305001),(136,1008902533597487137),(138,123707608768662),(139,12215058510),(140,1116992771535421494),(141,15100256345),(143,995412625906122888),(144,76171477306276165736333480),(146,8486322008206633984042),(148,1425454),(150,76166901892176011210260497),(152,1040454122019684376),(157,14228750536),(162,563016476089622555),(164,139103322218696),(165,16617216149372794319451460494187274266),(166,8486502173637977514081),(167,8264843986837359869978),(168,132506252378321),(169,136904298930380),(170,614088988508725332521232252955),(171,1116994972370288695),(172,84672664223889),(173,123709622419609),(174,1139543212648243404),(175,1085491220154384596),(176,76473782584192613549408465),(177,136903761952921),(178,9187564045425740357849),(180,842273747646120104),(182,1121528814205984817),(187,6641602578040793202721),(189,100616858042515),(191,1121499123834781831),(194,436897547668365329),(197,80273610948643),(200,1013431976714248337),(201,15435685923),(202,91819019944070),(203,94018043199622),(204,626468388938715869480406302854),(205,124804368777350),(206,4868350279117864400355361940693024),(207,14905419600110310195234),(208,92918531571846),(209,95117554827398),(210,99515601338502),(213,1121520017173250205),(215,1013431972486389905),(216,76473450479737345242726545),(217,194620672491619),(224,2454419166371905060785248822116358),(225,139104396075234),(226,1116995523670302840),(227,1139543211641364653),(228,623997044324491781263548866684),(230,123709890822301),(233,8264825942748143288344),(235,819750800968704134),(236,1035923583082487942),(237,8486322025807343861928),(238,76171219020307546051502214),(239,9335169516060881649697),(240,9150666050926557913120),(241,132505379938449),(245,1058448728514576526),(246,1134960438317531168),(248,139103322177681),(249,102261494317114),(250,123709554925713),(251,1126002723260850315),(258,264949393471234821048244518918),(259,1080987068085764150),(260,247605539200129040543652315146),(261,262473513392659557448776220682),(262,90068884532268669761585190),(264,61057284826165919385501835),(265,8855495625552797491373),(269,37480722140563735369343010),(271,9335137998015013806219),(272,139104395993304),(273,1053944579064430763),(274,1053937981860438154),(275,1053944578930204810),(276,1008908581581832225),(280,508960090381475872),(282,68726658187343),(283,819741454247182390),(287,6577430613),(288,1139513522344231051),(290,6973711529761297465501),(291,123707340480647),(292,1085491220153868441),(293,1008908581582602264),(296,247613398214211335396765483031),(299,9298240005709218037820),(305,1130527212065464465),(307,98967590600871),(309,1139539913442271385),(311,842273747377684630),(316,8892389115899239907430),(319,1117024664017092662),(321,76171477274726773384159287),(322,1085495068377948360),(323,76473413581746696365514897),(325,136904768757964),(327,297139463151920168619347378210),(333,1121520017172832401),(334,9335137998015416565948),(335,12282151028),(338,318542514515702543875427236009935959851042),(340,9187564043223227007144),(341,16711950489),(345,74962293209700666021634190),(346,1134990675491291168),(347,102266863665299),(349,1824024376250146892),(351,100067639189650),(352,102266662445202),(354,8486344547104082747565),(355,1139513521673158810),(356,1121465032866734139),(358,16644489368),(359,1121528813467713756),(360,128658297315430),(364,139104932864145),(365,1139543212648005808),(367,1121528813467713693),(369,810745251450986635),(371,138555109343356),(376,1841990940500246534),(378,58830784946218),(385,136349643030583),(394,9298239930392403107872),(395,62129386946593),(396,299611715936428660231006994438),(400,30226244903701515753111566),(401,1058470169796796589),(402,9150639005135377129515),(405,8855446045266509766737),(408,75566497648920365718945964),(417,32439150026778),(418,68726657867805),(419,8855491099951259574315),(424,1103482525563814038),(426,2150183024433192946639856491315210),(427,37782843023093190155943968),(428,9224214309501433757843),(430,16846184635),(431,8486321987867816615990),(432,1008908581313396769),(433,1121531011081502901),(437,1008889885857873975),(440,131956361527384),(441,136903694672041),(442,1338180840811147055749049461242982817025114118),(443,1116946039271178272),(444,1085491220154286256),(445,2028481148843597592984708761010199),(446,69521462695409265790279695),(447,32439284277274),(448,247613398214215838445227622410),(449,481941789675544627),(450,72544182757539843632652302),(451,20605488386034727095325727131915911240),(452,1080992560946216974),(458,824241199207899165),(460,1468229559522017352),(465,1116978477548396571),(467,37782621648639761320222746),(469,1080949679992872986),(471,1824012830304206920),(472,1837523629186318408),(473,1751918947952836614),(474,16711819465),(475,2434168957717639150332246824861728),(476,1126002723395068043),(477,126456320163898),(478,309519165997517732022256468002),(479,1058468520059568296),(484,70730646787499306342891567),(485,76473782584192612743741592),(487,14942425704640249831496),(489,74961887318280648151580769),(490,436892599731879950),(494,1058448728716075162),(496,16616587303057544092882480982233595910),(497,1008885487811043375),(498,14832722058),(499,1126029114627170474),(500,37480722275694266527842348),(501,123707340308633),(505,2535588436399407120580972234022984),(506,136351656935452),(508,1080966725309087856),(510,1823990286959992838),(511,138548868112445),(512,1085494517749325969),(514,56630151036942),(517,15052993577442018426905),(525,1837523630058840140),(527,1824012830908153885),(528,123315045737123898165157920),(529,123706803437713),(530,10201341985),(531,1139543212648317130),(532,1139547611097473240),(533,9150404794864540024864),(534,43433863757841),(536,9187564043223428407471),(539,32989308665867),(543,1085489567732277393),(544,594281945149964563470143062048),(545,247603725516224686323537100806),(546,16711917781),(547,83569393541144),(549,8855274878243026100282),(550,96216864636944),(551,32439284351009),(552,10134282319),(555,56630755057686),(559,2028481147634302815966757558304774),(564,1080966177365033011),(566,127005875159086),(568,19940712109057190169669203777819000864),(570,9261387053816064991401),(572,8670987650766634082443),(575,279804675123381625397363220514),(577,19940712101628038149493112482925133856),(579,131956831289415),(580,13724936103172250435609),(582,9187518998980749819958),(583,1044962120432017454),(584,702630269467631676),(585,569520124632220564321810636822),(588,1058470172212674698),(590,1135043461646614556),(598,70730425426523139070091278),(600,1080943082922696719),(602,702623670787047456),(603,9298275989429750079520),(605,9150422813660022513722),(606,2515288693821595278891962281033762),(608,1135030261064368161),(609,1035951069262037025),(610,8633913987295756763182),(611,990878239953150092),(613,134702188298408),(615,15101296721),(616,4543804501056103262584364453019681),(622,1062963870932803631),(628,837748699420696601),(629,132502560841774),(630,131950657454192),(632,68727597793339),(633,247613398103517349159771635746),(634,132503030603822),(636,1917155),(637,1884387),(665,819738705199775887),(668,13282196222757367775272),(677,481939041500487727),(678,126456051728438),(691,8634112140176970268700),(695,139103322177693),(705,76171182126821592487378992),(707,13429788193594314154028),(712,35),(717,8634112156669644849190),(718,1134990677303369817),(722,1053969871657164975),(723,4612194978517769216032),(729,1035911482480721942),(730,544997684500291622),(745,123155504037921),(747,508950193299922958),(748,1035951069798907993),(749,1135039063197065294),(756,76473708761182573218447534),(757,138554908508340),(777,58829174169629),(783,573465),(786,16443482301),(791,824241199207899162),(797,8560329705972183736494),(798,14315123789751604543522),(801,15089887040847405711394),(802,544997684567400496),(803,76473192009125538680750227),(804,3350799),(805,3186967),(806,9150638968848809320462),(810,9150666053128802877545),(811,14499591230488700059682),(812,76473450479738993033724076),(815,8389599330),(816,16980361403),(817,16949685320931284596141119062757670946),(822,3350827),(824,74957828277907669257617432),(825,127006076756137),(826,3350841),(827,80273610948709),(829,3187015),(834,1035908187906162790),(836,9150666051479267909830),(838,1080944184179867760),(839,702641815480746012),(843,1116972981198831736),(847,76473450479738993235148974),(849,1053922586415644778),(852,68009789015679290913464423),(853,58830784954447),(854,68723436568605),(857,563013732679909480),(872,684627416971264024),(873,68727262289997),(888,297139765567851494923754111010),(904,819735405792378934),(906,837749804301860922),(909,80273610948686),(911,1008886590141939808),(920,76171477229688580502634528),(922,75566497644411818020651146),(928,66526963695648),(930,1139548159443640499),(931,9187564044322335940742),(932,85772108693537),(933,508963937799495697),(934,14564253847),(935,83571004612686),(936,6510010393),(966,76171514195260712253055156),(1002,554649731186174852292011221030),(1003,901253294632512176744873418784),(1004,783705507583279118),(1006,837755302798901281),(1007,6980165667),(1009,32040223838850831966674990),(1010,9150621011627119288416),(1011,102814740168732),(1012,1080947483117223969),(1014,544999334170386520),(1016,463901001410535466),(1018,1116992775227015336),(1020,1080966175620202557),(1021,481917598943272974),(1022,4464621025927287398432),(1023,132506722082992),(1025,1085496714558021798),(1026,15100723342),(1027,1139543212648366288),(1028,1044962122311065775),(1032,1134987379708313724),(1033,837755852756664378),(1034,8486340044054479618216),(1037,124806852108438),(1038,32439284318230),(1039,1117015865104736310),(1040,136354475720800),(1044,122057535996043),(1046,122058341294227),(1047,563012083009724433),(1050,999895335081001099),(1051,999901933358727307),(1052,32989308706842),(1053,68010231755555856700014646),(1058,1040432130981970062),(1059,138550948626493),(1060,68722698223645),(1061,1035930179346415677),(1062,1466484),(1063,1135035759427665981),(1064,544997684231585830),(1066,1053968771675086944),(1067,116560246309013),(1072,9039904497501820076174),(1074,1121528813869990040),(1075,32438814613536),(1078,138553498763357),(1082,68727597662268),(1083,102265051635847),(1087,481917598876090382),(1088,16644489294),(1089,6198795141982702403718),(1090,136355146186807),(1091,6752183929749633368111),(1093,8633913992245169733770),(1094,16644243511),(1100,1139543212648317098),(1104,837753100084912186),(1105,6577152055),(1107,1139548159443697781),(1110,103915594293390),(1112,8633913992245169840270),(1113,127005875126410),(1115,122058072793223),(1119,131951059410991),(1121,563012083009585200),(1124,131953543487632),(1125,1121528813870399661),(1127,53198934853679317580349574),(1128,129204361674891),(1130,14899667091),(1132,122056126636171),(1134,1117016417545855128),(1135,1121530454546628646),(1136,123709958095049),(1137,9335169526511544508568),(1138,14564253830),(1139,508960090112655377),(1140,123707608735891),(1141,1116971880478531599),(1142,127005875363993),(1143,8389402698),(1154,6510215197),(1156,139103322112157),(1157,84672462856331),(1158,508966138500882511),(1159,1085494518957400233),(1162,9298244509318174744777),(1163,48383813828615),(1165,68725987016736),(1166,132506252443793),(1169,8560329705972183711912),(1170,508966138030972975),(1171,1035928531555958952),(1173,544997684231815238),(1174,136904701575337),(1178,1121530463808970968),(1179,9298280541413661024423),(1181,76473192009122789901680778),(1183,1139547611097399374),(1184,123155771932705),(1187,277331515939561726010775109666),(1189,4169401060954806116366),(1190,1269852),(1191,123709958037712),(1193,508963389251903562),(1194,1121528814205984976),(1196,15101264077),(1197,123705394077835),(1198,127005875159175),(1199,1116979029653635192),(1201,999920074092609675),(1202,124806851911818),(1203,67103500510853794400239756),(1204,8264979100320383057952),(1205,12282150963),(1206,15101264080),(1210,68727261847581),(1212,15101296856),(1214,5906030617),(1217,247613398214211334845600251910),(1218,9335174016363987886233),(1220,1121528812594897041),(1221,15503646855),(1225,9298280541413661139094),(1229,8191178623677325320289),(1230,1085491220154228889),(1231,8855446063957603205152),(1232,1121515062860415035),(1233,68723436552224),(1234,8389091357),(1237,9335178537559492624589),(1238,123709823844560),(1239,468430991397412911),(1240,15234195511),(1241,66498742345067553988214924),(1242,7181402191),(1244,9298212978617385713678),(1246,463924093234847758),(1248,51132592922694),(1250,508960090381549647),(1253,100616790794378),(1255,9335178537559157080281),(1256,15772401851),(1259,563012083009683485),(1260,222108463186019),(1264,8633724806971932868687),(1266,1139543210835968173),(1267,1058448728984338571),(1268,9224214310052061986962),(1269,68726725287995),(1270,1080963975791575094),(1271,8855473044874041090065),(1273,6912933967),(1275,14831935567),(1276,68725986992208),(1277,127558852821209),(1279,136905372786904),(1280,136905372664009),(1282,139104932790453),(1284,16980467934),(1285,139104932921525),(1288,127008492675210),(1289,9150598492535846928536),(1290,74961887327249360606584849),(1291,16711573655),(1293,74962256266694364788621456),(1294,138554908508349),(1295,15089945614031377539106),(1296,136905372663977),(1297,837755300987248698),(1298,8302034749397180588172),(1302,9298276029012973977660),(1305,824241198402494478),(1306,9335174030110903509197),(1307,122058072866963),(1308,12282282131),(1309,1035951066577633318),(1317,102266863780006),(1318,9187487455640946892896),(1319,122058072858766),(1323,481929145895739409),(1326,117269494117176389595873314),(1328,14905419600110645796898),(1331,32438814482449),(1332,14563467343),(1334,6509797402),(1335,1040428282691068039),(1336,132502896590993),(1338,114905877962766),(1340,1085463729074946190),(1341,8486322025257252274310),(1342,623997044324487282064853745838),(1344,1139540463869198524),(1345,1085463728604979342),(1346,1044962122311000233),(1347,8892389111500186714283),(1348,123707608768654),(1350,15100723215),(1356,1080963972637270070),(1357,134702389682322),(1358,94018781536390),(1360,9150670557827942441133),(1361,76171182126845790266417248),(1364,98416425255046),(1366,9224214310052397531275),(1368,788210208669253766),(1369,8523413684433464967302),(1370,508963388043436046),(1373,9150620967647124004911),(1374,69520097640890996886749318),(1375,481917599413035034),(1377,7785111607),(1380,29922832695026112912244742),(1381,9187577558973267255464),(1382,69520097640890996886749327),(1383,127008760782983),(1384,562982392168710161),(1385,100065759912075),(1386,136355549462640),(1387,94017841135663),(1389,8486511180284925698087),(1390,1121528813870399654),(1392,68725986951200),(1393,122056327938187),(1394,563008782595235866),(1395,508963937799503889),(1396,1008892086827352125),(1399,32439284244506),(1400,62129655578671),(1401,68723436568618),(1403,837768498281513018),(1404,122057535963271),(1405,122057535987847),(1407,102816149790859),(1408,56826413423925238221193362),(1410,842269349062525062),(1411,129205234262155),(1413,136351925338170),(1414,1040455768535548038),(1416,9298244509318241452204),(1419,99517547561103),(1422,122058072866969),(1423,127008760971398),(1424,1035913683047768091),(1425,842273747645841542),(1426,1139513522277163178),(1428,9335169526511208620205),(1430,96217603424395),(1432,138548934877277),(1433,1008891537675518010),(1434,9150593952648576835612),(1435,100617059221639),(1439,1139543212648366256),(1440,58829241442374),(1441,8302034744999134077076),(1442,96217066496016),(1444,999895334879699079),(1445,1058470169796796554),(1447,1134986279055695888),(1448,74962256293718160435437736),(1449,9298172445126060310684),(1451,56826413423925238221193367),(1452,1053968768856514614),(1456,102814606057614),(1459,1058470170803527855),(1462,138553297805468),(1463,1135030816055304348),(1467,96768768532615),(1469,1121528814205984944),(1470,9224457533572756398253),(1471,1121530463741853863),(1474,58829241442318),(1477,58830046748698),(1479,9150666052578712469672),(1480,486447590205251631),(1481,1035911485299933273),(1482,824241204777844783),(1483,58830784872486),(1485,8855378519866314449039),(1487,9150269687976908865625),(1488,100615112966278),(1490,136354475475033),(1491,102266863739049),(1492,131955691233424),(1494,83569393999950),(1496,1053965468308422745),(1497,96768768655499),(1498,684626315781218328),(1499,557140121031159864326299451526),(1502,9224430507026921242763),(1503,1135035757280067610),(1506,1058472368484507787),(1508,68727597391901),(1513,1117024664016519257),(1514,53330273763357),(1515,1117015865373171770),(1516,84122774093878),(1517,463924093235093521),(1518,122056059527303),(1520,123154966626337),(1522,58830852251686),(1524,702640713217220636),(1525,122058072891539),(1526,579418809391159452893722058894),(1528,57181517504550),(1529,12282405011),(1532,1058442681200550027),(1536,138553901154375),(1538,96768768565387),(1540,508963389251903502),(1542,9298276032309361516649),(1543,122057536020619),(1545,123706803404945),(1546,684627416971264121),(1547,100617059188874),(1548,122057535963281),(1549,824254949210833034),(1550,136904768463029),(1551,131956428898385),(1552,6863013053118949802130),(1553,8117414168678488023180),(1554,1121523862846480534),(1555,563016480049291293),(1561,12282282119),(1563,15704121379),(1565,1053968763890286634),(1568,8264798946442770391065),(1569,463901001343385614),(1571,563012083009773647),(1576,124806650757288),(1578,544997684231659537),(1581,544997684500291663),(1582,6899906541816393212043),(1592,8120377366),(1593,12282093703),(1595,138548934721597),(1598,138555177107636),(1600,127008761110703),(1601,128658364096687),(1604,810742502202212376),(1605,1053941280395296874),(1606,100617059377302),(1608,98967590600782),(1613,8855491051025005592590),(1614,123152483745867),(1616,8633913996085943459883),(1617,8264843986837359870045),(1619,47153494062834282639663137),(1621,8855473083357954695207),(1622,9150620988537844391975),(1623,62126433886240),(1624,32439284318227),(1626,96768432914478),(1628,136354475729047),(1629,1053968762011246606),(1631,70730646787499302584705038),(1632,100617126535334),(1635,84672664158343),(1637,792726998207307791),(1639,78621994254415),(1641,544988886527975456),(1642,8597218666330316988586),(1644,122057535996049),(1647,127005874331694),(1648,122056328028307),(1649,1040432126820319264),(1651,127008760971407),(1652,9187519003928619770025),(1653,122056327962763),(1654,136905574195431),(1655,136905574064281),(1656,1121523315976298665),(1661,62129386938385),(1662,86321931640974),(1663,508960089374588960),(1664,53331616178208),(1665,2069053383902744701677382698090530),(1666,1121528813870252205),(1667,9187564045425672847533),(1668,6510043165),(1669,1121528812057993369),(1677,563012079788089376),(1678,891353100192605840606174502952),(1679,108807751488354105707266086),(1680,9187564045425673085073),(1681,132502896615563),(1682,1237080),(1683,990878239617589387),(1684,16710967385),(1685,84672462856327),(1686,481917599077490714),(1687,481918149437308975),(1688,262474119626483820735846744098),(1690,6913015849),(1694,7674633759716256391310),(1695,842273747377504394),(1697,7181492274),(1698,15101296848),(1702,128658363957391),(1703,1139547611030405301),(1706,58830784782391),(1707,544997684231667760),(1709,1121515062055010352),(1711,84672664182919),(1719,8633778821027248619567),(1721,138555109113911),(1722,9335178537559492665549),(1723,9298275991628773335072),(1725,1116971880478548015),(1727,16711606438),(1730,96768164479022),(1731,1139534415682797725),(1732,10201538638),(1733,9298280541963685273649),(1734,9298240005718076784654),(1736,3948067145969863876622),(1740,127558852821201),(1744,16710516758),(1745,66526963793952),(1746,7674638264415126954119),(1749,8486150848334338334799),(1750,132506252083345),(1751,1121530462668038296),(1752,100065759854608),(1753,842269349196734606),(1758,85771571437601),(1760,463901001410535438),(1764,563013732679901244),(1767,481941790279524399),(1769,563012082338488352),(1771,508960090113040416),(1773,128100688584721),(1776,9150404794860983148576),(1781,1134986277444886544),(1782,842269348122992663),(1783,1008927826593251472),(1787,12683968544),(1789,1008892084880891931),(1790,1080992568865325106),(1791,85767141941275),(1792,59380809195562),(1794,128655074705434),(1796,8121000024),(1798,53331682918425),(1801,3959767069),(1803,62126433763345),(1804,563012079787966481),(1807,9335043388333347782801),(1808,8670987650767372263578),(1809,53332219789341),(1810,68726725247035),(1814,1135035759427666013),(1815,277331515939638287204440408098),(1817,32439284351002),(1818,815237854485725320),(1819,62125561430054),(1820,9335043392731394293913),(1821,1085494515534741673),(1824,16643637273),(1827,62129386946607),(1829,16644243534),(1831,136905372786914),(1832,128658296127538),(1833,136351924568119),(1835,136351925583930),(1836,563012083009585199),(1837,7181295642),(1838,6912860182),(1839,1777815),(1840,8486150840636548497424),(1841,1777686),(1843,76171182126842483678380079),(1844,1080959577744703520),(1845,1080987066072694873),(1846,127558382452758),(1850,9335178522162370076818),(1854,1121528812326477993),(1855,75566054927062595078873230),(1856,15101296841),(1857,8634112177562647789606),(1858,138544975421518),(1860,76171182126781460783046704),(1861,1035927980054609999),(1862,123155772473377),(1864,2150183024130998385228195511517224),(1866,563016481458970684),(1867,1053928081825701947),(1869,85767141957691),(1870,1053885197717987371),(1871,32438747373585),(1872,481918149437284378),(1874,569496548955595773640415469647),(1877,62129655382063),(1878,16980385979),(1879,123707340333203),(1880,100616992145561),(1881,1117015862554853409),(1883,702640713217277984),(1884,85772108505116),(1887,123155772538913),(1888,1053968769124950074),(1889,569520126145240954462455267481),(1890,3948067134974747607087),(1892,75264524664630714949877934),(1894,1135033560404377661),(1895,9335178522162168692904),(1896,101),(1897,1135043455203295248),(1898,1053968766305976336),(1900,76171182081785596146475040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105400884a103a5 0x24fc2ef898901d2 0x74e36e845b174a 0x1b540e980d50c59) (w 0x15473580710b2a 0x1b742ce8ba50c66 0x2e941b9804080ab 0x178402a8c8908b6)) (q (w 0x17fc36e859d174a 0x249a02ac45b174a 0x2ec47108b6702d2 0xcac27d89b51442) (w 0x268445081310db6 0x2e9422d801115c2 0x126c09388ef0782 0x35602a86dd094e))) (q (q (w 0x1b6c2ec82511cb9 0x117436786df004a 0x35436a86dd08c6 0x15602a86dd11de) (w 0x15206ac20f0251 0xe4430f413188ce 0x1543c780250bb2 0x1f1202ac4d50262)) (q (w 0x1e8a098c9f3061a 0x79e3c781d393e6 0x94602a8025030e 0x15401281311c81) (w 0xaf619e8d028263 0x1b8a0f5c1eb0251 0x1b6c02a89f3004a 0x338a098c13106b7)))) (q (q (q (w 0x38ec15443738682 0xe6433d80808783 0x138c2738453073e 0x4a4047805c8733) (w 0xebc1d88c1705e2 0x21b4204840d1a4e 0x61427184e71bd6 0x122c21c8a3b09aa)) (q (w 0x17fc6d783cb0a8e 0x132c16982d516fe 0x309417981b50a52 0x3b407780f105ee) (w 0x6a431984550326 0x135476882c3035a 0x17602a813117e6 0x1e74250874505e5))) (q (q (w 0x115448d84e301da 0x135402e86330f1e 0x153202ec055004a 0x15402e808f92fa) (w 0x6c4600405d804a 0x246c361840706e2 0xb440c284e71bae 0x135422989f30f46)) (q (w 0xbcc2a640ef80aa 0x12242e482a30ea2 0x128c25283af0d4e 0x138c48d80ed071e) (w 0x1e3c3ca845508a6 0x15426a8ed101de 0x17401281310bda 0x4a202ac4d504a2))))) (q (q (q (q (w 0x39f4094405d94f2 0x15602a835a81df 0x2d42078c3670fc5 0x1941b741318ce6) (w 0x4e609c83588363 0x17fc50083631921 0x94602a8d0b02c6 0x18cc04f806902d5)) (q (w 0xbdc0ca8055007a 0x40464683bf01fa 0x18cc01284fb16fa 0xb0e02a803d0206) (w 0x2204169c9f304f1 0xb0e01282c30082 0x94438d821d07cd 0x74a128c63316fa))) (q (q (w 0x17fc22d82511236 0xbcc1df817b05ae 0x40c08081c9174e 0x18cc02a803d16fa) (w 0x7b20bdc4fb0386 0x79c27d81c305a6 0xb0c012817b0082 0x726080826e82f7)) (q (w 0x7b602a803d019e 0xf43198b7d02f6 0x5ee01284fb00aa 0x11e4034890b0541) (w 0x1540808c8d0c66 0x9440cb849884a3 0x40464683bf01fa 0x13ec109810300aa)))) (q (q (q (w 0x84e02a803d004a 0x172425088a71d09 0x79c3198dd709c6 0xab40fc831b0672) (w 0x267c2a683710932 0xf41098041178a 0x940bd84fb00aa 0x5ec19181ec82f7)) (q (w 0x9427d8055007a 0xbcc1518d4282f7 0xbca0f3c4650f96 0x27cc2508e851d9e) (w 0x17fa0f6c63309c6 0x7b422d81e706a2 0x154080803d174e 0x59c0398d7683cf))) (q (q (w 0x9340ca8a7914e2 0x2a840568243049e 0x15401e8d231652 0xe442e688de80e7) (w 0xa8c0da8e510b92 0x6b403982f31496 0x40c168810103ce 0x940bd8055007a)) (q (w 0x15408082f680e7 0xe44056cb97036a 0x1cc3c787a50f46 0xf2039c17b004a) (w 0x34fa0b3c0550392 0xa341368101013e 0x15401e8167041e 0x726080805482cf)))))) (q (q (q (q (q (w 0x3a12039c16700e5 0x27cc03ace5100ea 0x2fb20b3c4e31d6e 0x59c04e8a710526) (w 0x1042a684e7080e 0x9402a803d05a2 0x139a0f6c07302f6 0x90c2de84070082)) (q (w 0x7b40d3828d1d86 0x1cc0128055007a 0x1d6442a88a283db 0x5ec01281ed0eda) (w 0xa3416241ed80e6 0x36945b08196841f 0x101c04e8a710526 0xb442a684e702ce))) (q (q (w 0x5ec31980410772 0x7b40398055007a 0x1044f94167804a 0x1cc121c78f03db) (w 0x1ce01281670f46 0x59e3ca8dd70f85 0x1e6c3e583c512a5 0x1e32126c46517a6)) (q (w 0x116c12682f3130a 0x34f2126c2d100aa 0x101c60f86f9089a 0x388c2738dd711ce) (w 0x79c0d6824d06e2 0xb4402a8101007a 0x15469f803c83cf 0x6b40fb8d3e849b)))) (q (q (q (w 0x18cc08081e704de 0x940398055007a 0x72417c41e782f6 0x3a0c5bf87e48393) (w 0xa8c2e681c9036a 0x1e9c42a8d430b8a 0x1cc0f387a50f46 0x37f20e4c17b004a)) (q (w 0x1d437c41e788d2 0xdc471184e31bae 0x9403980410a9a 0x1e8a039c1c902f6) (w 0x724039802503da 0x2e82039c0730f1e 0x3f4088816b00d2 0x84c0818b7d077e))) (q (q (w 0x1cc01284fb0c66 0x15401e8101191a 0x9405682d080eb 0x2a0a056c0730172) (w 0x113403d8cfd032a 0xe440c4894117c2 0xb440808073015a 0x15401e8103004a)) (q (w 0x6d4458816a815b 0xe4464d8b970112 0x27467e871a81fb 0x3f44a08be100f6) (w 0x2e401e8103015a 0xb4402a810100e6 0x93203dc075004a 0x1ec13781ad03ee))))) (q (q (q (q (w 0x15401e86330202 0x17bc1d4837480f7 0x171400d80c70876 0x26d46a18b970a26) (w 0x1e3c1c88e5d13e6 0x1e7c38e80550216 0x1d442a87a50f46 0x2f8203ac07b004a)) (q (w 0x17c0f9407b93e6 0x1cc058827900f6 0x9427d80cf0082 0x17e03a8055007a) (w 0xdf44e2894b1c65 0x562056c7950ee6 0x1dac076837f024e 0x1cc05889f308aa))) (q (q (w 0x31e02a80750082 0x17c1b880ad00f6 0x2f14067849903f2 0x13ec02a803d0082) (w 0x1cc03a80b1004a 0x31c6f6845480bf 0xb4403d89f31282 0x9402a803d0082)) (q (w 0xf6039805f00ea 0xf43d180750485 0x346c1ab4025804a 0x63c0c68260807b) (w 0x1560a280788083 0x1e6a012c4d50049 0x368c3cd405f936a 0xd1c12f40738462)))) (q (q (q (w 0x2a43e9407584c2 0x57411040798eca 0x282203dc6051aea 0x2f5c48d40ad804a) (w 0x11c42d840c78eda 0x140c2d640cf8826 0x80c68140fd8a02 0x102425c84e4828b)) (q (w 0x190c205842082b3 0xd5a0aec159060a 0x1f4c0b5c7b90aa6 0x2e8408186da82f7) (w 0x25a081c30d056e 0x40c5258ba7035a 0x4a204bc79b03a2 0x219c06741038262))) (q (q (w 0x10ac0c882cc819f 0x943798763067e 0x1cc3e74131816e 0x1ac44541919b46) (w 0x12c4e0406b908a 0x140c486404b87be 0x7fc18d41c98a02 0x74415b8ba083db)) (q (w 0x63471b872e83e7 0x7de1598128831b 0x3a52109cd1b0f39 0x1dd43bb877b06d2) (w 0xc0414142438ef2 0x327424f424d95aa 0x94659b8128849f 0x1e6a130ce011875))))))) (q (q (q (q (q (q (w 0xf4c0a681271cb6 0x93c3d2426d804a 0x334c237838684df 0x7242098dd70462) (w 0x1eb439381448393 0xc043af41458f82 0xa0e09686ca84f3 0x246c237847307e5)) (q (w 0x1582146c4a715c2 0x172c189855d0b0e 0xcec19e86430d42 0x7fc11c855c8527) (w 0x1c0412486e283ff 0x8ec25e4239804a 0xc2c1b386450b62 0x1b8c159c52b060e))) (q (q (w 0xc3437386df0d9e 0xb0e1358d86856f 0xaca162c0250e02 0xb463fc86ed0dfa) (w 0x154c15b82c50586 0x16c43e442b7804a 0xe841d842c38caa 0xb4e0128248858b)) (q (w 0x15f42bf82bb033d 0x14ac35983070616 0x1c4c3b987770fda 0x32ba178c5cf0ede) (w 0x140c30b42f98566 0x39743e243238a0a 0xd461e28404868f 0x92601282490dd5)))) (q (q (q (w 0x1ae436b80cb0ef5 0x13bc203831686b3 0xc5e012852b0992 0xdbc19c83b50539) (w 0xa764038b3f04e6 0x201c0b085df03c5 0xaa20b0c5890c0a 0x14f468284011416)) (q (w 0x4ea0f1c53d1b32 0x744525435b8bbe 0x28242d24363940a 0x2b843bd4371804a) (w 0xe1e225876a86fb 0x393a1c7c0e10b79 0xa7629e829d09f2 0xb6a1cfc0250c69))) (q (q (w 0x1a7c44c8659047a 0x58427c81e285b7 0xac4ff41618a7a 0x13dc0ff828e83c7) (w 0x1ec41ab87cc83ff 0xea6241836e8743 0x1c0a0ffc1ff0881 0x1d3c3cd43b18406)) (q (w 0x13bc47084348773 0x2e43d243bf804a 0x1dcc72e876a8173 0x17342ba86308797) (w 0x128424a85c90abe 0xa362e7828c879b 0xf7e45183fd13b1 0x2ef2063c0c70ef5))))) (q (q (q (q (w 0xdf21f3c02500d2 0x3d422f43f3870e 0x103448d88ef01ee 0x1dac1be877b0796) (w 0x2bec34b44018b22 0x3042328314880b 0x1162060c1911d0a 0xe1c1c8823106f6)) (q (w 0x1dbc3b98777133e 0x2f1420243158326 0x3a146d1437b804a 0xd1438244058f36) (w 0x139411883870fa2 0x2b843b343459662 0x102e4d286cc8813 0x1c1a207c7510dd5))) (q (q (w 0x12ec0c244219d72 0x10e636b86b90ed6 0x5d20b9c02502e5 0x940b74175804a) (w 0x5c6012817082df 0x2372220c0251059 0x94330444b804a 0x11a60128966889b)) (q (w 0x57a237c02512c5 0x9451b415f804a 0x11ce0128a8688e3 0x2bea23cc02513a1) (w 0x945ee4483804a 0x12560128b528913 0x2d0a24cc02516dd 0x9446a44a5804a)))) (q (q (q (w 0x12ee012899c8973 0x2faa25ec025129d 0x940d544cb804a 0x6be01281ae8357) (w 0x286a26ac0251425 0x9450844ef804a 0x141e0128bb689fb 0x33aa284c0251449)) (q (w 0x9445b450b804a 0x536012814c8a1b 0x20a2053c025014d 0x941e9451b804a) (w 0x147601288d887a7 0x20da28fc0251639 0x945714521804a 0x14d60128cd88a63))) (q (q (w 0x39fa29bc02519c1 0x9460c453b804a 0x15060128b488a7f 0xa6a2a3c025171d) (w 0x9421f429b804a 0x153e0128c0e887f 0xb3a2a8c025149d 0x9407342cf804a)) (q (w 0x1556012886081cf 0x2d21bcc02506f1 0x9416f40b5804a 0x155e012899a85bf) (w 0x77a086c0250219 0x9441a41df804a 0x960128af88ab3 0x157636b80f30795)))))) (q (q (q (q (q (w 0x157e3bc89a50fa5 0x1e7460084171681 0x11522b2c7d10d96 0x6cc34882bb05ca) (w 0x173c32f86d30b92 0xaee3bb877b0ef2 0x4a20ebc25303ad 0x73c094421d843a)) (q (w 0x2860508128839f 0x4a2051c2530145 0x94c11142918522 0x89612982248447) (w 0x4a214cc2530531 0x864094427184e2 0x7460e881288433 0x4a204fc09f0251))) (q (q (w 0x9a4094409d813a 0x996132812884d3 0x4a20ecc25303b1 0x22b409442e59162) (w 0x15b646881288ad7 0x248a2b8c2530d51 0x29ec094457384a6 0x16061298abc8af3)) (q (w 0x4a22c2cab10251 0x94c49d4587955a 0x163e1298ab28b1b 0x4a22cac2531599) (w 0x2ca409444838906 0x16665a581288b2f 0x4a22cfcb450251 0x305c09445a19766)))) (q (q (q (w 0x16a660d81288b4b 0x4a22d5c2530e8d 0x2c5c09445b796ee 0x16ee57f81288b73) (w 0x4a22dfc8450251 0x320c09445c19826 0x177640481288ba3 0x249a2efccc10251)) (q (w 0x2e6c09445e384a6 0x179e6d981288bcb 0x17a22f9c2531029 0x146c09445e984a6) (w 0x17d659681288a37 0xb6a0ccc2530331 0x2fe409442db84a6 0x148629081288bef))) (q (q (w 0x4a22fcc25314f9 0x94c39a45fb99e2 0x183e53781288c07 0x4a2308cce90251) (w 0x14d4094461599aa 0x187660281288a6b 0x4a21eec3dd0251 0x94c323461f9a46)) (q (w 0x91612281288c43 0x4a2198c2530661 0x2a1409441db83b6 0x189e12987d48c47) (w 0x4a229fc53f0251 0x94c75845418a82 0x18ae1298e688c53 0x4a20eec25303b9))))) (q (q (q (q (w 0x94c76446319036 0x18d664081288c67 0x4a221fc43f0251 0x153c09446379506) (w 0x108e21181288a9f 0x4a231cc2530c75 0x200c09441c5838a 0x94e12987d88c77)) (q (w 0x4a22abc5570251 0xb8c094463f960a 0x83e107812885c7 0x4a2320cbc50251) (w 0x15c09440318062 0x191e526812880af 0x4a204dc09b0251 0x44409445598ab2))) (q (q (w 0x19e03381288223 0x4a2218c4310251 0x23b409442118422 0x9601281288c9f) (w 0x4a2123c2470251 0xdc409443c18782 0x19465d3812886e3 0x4a21b1c3630251)) (q (w 0x1ac094437b86f6 0x7ce0f9812880d7 0x1a1204bc0970251 0x25340b741298a6e) (w 0x14dc2a787148ca7 0x3ec0b746558906 0x150c1ad85fe8cb3 0x5bc299817086b7)))) (q (q (q (w 0x150e305839e8a67 0x295a205c40b0dd5 0x12144ac465b882e 0xcf429683e88cbb) (w 0x3c41b785b10b5e 0x198608885848cbf 0x19821f4c23b07d1 0x10fc2418dbd0a6e)) (q (w 0xf2330c1870022 0x1f4c3e787b90aa6 0x199e65880908ccb 0x22467e837b037a) (w 0x604383879b1812 0x1f3c3e2888d0cca 0x1de43d487330f72 0x199605682e10602))) (q (q (w 0x3a32334c6410cc1 0x10fc38f866b8a6e 0x19a40bd466f8906 0x2b43bc87a90cca) (w 0x100a0bdc30105c2 0x743cd85171a3a 0x10dc06282551592 0xab441c8af305d6)) (q (w 0x9d432b86951a3e 0x1ccc4d182fd05f6 0x1e6a00ec3410f72 0x74048ccb10122) (w 0x1f4c3e2817b195a 0x1de43d487330f72 0x2b433285a30602 0xb4c471401d85c2)))))))) (q (q (q (q (q (q (q (w 0x13ec16d417b8ade 0x82e119820a8807 0x8ce076808902e5 0xb342e080fb06f5) (w 0xd043e782e10856 0x5bc09980508a2f 0x22341bd80fb0b82 0x2072099c2e10a2e)) (q (w 0x297465883b301ee 0x4cc6568e370402 0x7417080ad0fa6 0x1f3c3dc87330ef2) (w 0xe8c57741338602 0x1de400e817b0e0e 0x1421bdc3010266 0x5ac446843f05a6))) (q (q (w 0x1de400e837b0fa6 0x36b20b5c1330602 0xd044d18de104e6 0x32b420187d30122) (w 0x1ccc3bc82e102d6 0x7409983010f72 0x63c07b83e0803b 0x6f43f882eb1962)) (q (w 0xd52099c3130123 0x1dcc6e087f1009e 0x1c9c698404f8e26 0x13c156833d0122) (w 0x9f465782fd0596 0x141427f85c68123 0xc6c10585ae82d7 0xbf417d80f1086e)))) (q (q (q (w 0xab4203855306d2 0xbf417d804e8417 0x1dbc3bb827d195e 0xbac00a83b2809f) (w 0x18f40de8dc11962 0xc6c0c781fb1a62 0xda417e82fb086e 0x56156816b04fa)) (q (w 0x2b41aac3f30ed9 0x8c421d865e86f7 0x1f443ce84131bae 0x5ac1ab87ab0f8e) (w 0xdec15680ad0aa6 0xab40b5809086f7 0xbec4a389ea87c3 0x268c0ac827504ee))) (q (q (w 0xf843e8872f0f32 0x154c1bd8ed9009e 0x204c29a4159815a 0x8a40c484830d72) (w 0xdfa1bdc76d06c2 0x27467e43f3824e 0x120c26087091022 0x10ee07d81108807)) (q (w 0x7e4093857902de 0x100c1a08af31072 0x6040c380110906 0x174a27fc2ad05c2) (w 0x14d40b781710876 0x1eac1a08839024e 0xb84320837b09fe 0xef221dc159015a))))) (q (q (q (q (w 0x26bc49289f90a5a 0xbf417d876b070e 0x1db43b9877b0eee 0xef621d80ad0e26) (w 0x5ba27fc0150fa1 0x6f4698450581da 0x141417582fd05f6 0x20e40c781fb024e)) (q (w 0x5ac27f834115e6 0x10ec1de84ff855a 0x566056855302b2 0xef617f82ab0dad) (w 0x1baa21dc159003a 0xd5c17f85178556 0x10ec2d7c2ad02d6 0x564056801d0aa6))) (q (q (w 0x13b424187e88c7b 0x190414d81ab0416 0x141472e420b85c2 0x20e40938dff1642) (w 0x5ac1058657908e 0x7431e843b055a 0xeca105c159015a 0xbac65880f7086e)) (q (w 0x1cbc655834114ba 0x5ac17083e10fa2 0x2b42a9804f055a 0x14b4279404f8416) (w 0x16c42bf857d0baa 0x1284203861b0c32 0x1b5c242897912da 0xbfc1b482fd05f6)))) (q (q (q (w 0x1dcc3bd877704fa 0x67a1f0c7130ede 0x13ce0dd843b87fa 0x141417582fd05f6) (w 0x20e40c781fb024e 0xf82296c34115e6 0x564105804f09fe 0x13e056801d0aa6)) (q (w 0x1c120acc9471c49 0x100c21241af835e 0x212105c7ab1a12 0x32c407b83b30402) (w 0x1f1c0de82eb14ba 0x216156816b0e6e 0xb2625382c91235 0x1fc416582fd0265))) (q (q (w 0x23bc3bd413386de 0xd5c3ce43e18eda 0x13aa201c2ad02d6 0x105435c84f508e6) (w 0x1db43b5837d080e 0xdf602784fb0386 0xbfc375843f0505 0x5ac1ab87ab0f8e)) (q (w 0x4a2212c2ad0806 0x10941be41298906 0x13c27d85530386 0x109617f801086fb) (w 0x19041be86610cde 0x10021bec04f05c2 0xb2404244018ede 0x3dc1fe42c98802)))))) (q (q (q (q (q (w 0xbac17d883914c2 0x2b6c15683411346 0x1db438e879f0f56 0xb6c00e82e10592) (w 0xb261be804f09f6 0x3dc07a80010935 0xf841e584a7078e 0xf1e389876b0ef6)) (q (w 0xf1c156852d0109 0xb6c16481811da2 0x216027837d09f6 0x1e7c3c78adb0ccd) (w 0xb24042876d0e3a 0x194a042c37d05c2 0x157407682d31446 0x13c0e1877b0796))) (q (q (w 0x70c32b84fb010a 0x21416f804f09f6 0xe6200ec04f003a 0x1ccc0d8404f88ca) (w 0xc0417e82fb01e2 0x154c72982ad02d6 0x14d2042c01d0a1e 0xdec1808eb307e6)) (q (w 0x9ac2b741b1810a 0x154c0ab82bb0593 0x743b781b10a1e 0x1ae406582ba82af) (w 0x55c3ee86f502fa 0x21428785530ede 0x257a0abc1b1003a 0xaee0768505004a)))) (q (q (q (w 0xbac22c801f07f9 0x6cc34882bb06fe 0x154c18087331146 0x108a00fc2ad0a1e) (w 0x14403c82bb824e 0xb8400f830103be 0x55c0d88085003a 0x32c0218978803f)) (q (w 0x3440a0407984d6 0x1d242e0842315a6 0x120c29b8810810b 0x196434b41578a9e) (w 0x77e2a7848312be 0x9ae746843f1d7d 0xdf617082d30599 0x1c1c03d86ad0fa5))) (q (q (w 0x394c156837d0602 0x1b2a00fc1b1003e 0x1920d8c70902fa 0x19665782fd05f6) (w 0xc0439987b90f9e 0x7c00e850f0aa6 0x1e21bece53055a 0x7ec69840798592)) (q (w 0xbf417d831b0593 0x1ccc3dc82ad06d2 0x154c1be83010ef2 0xdf600f801d0a1e) (w 0x6ee07b81bb05d5 0x395c00f89b105b5 0xb221bec2e106fa 0x1f4c57982fd05f6))))) (q (q (q (q (w 0x154c0b583010e66 0xb8472b837d055a 0x7e00f801d0a1e 0x18021bec1631409) (w 0x24b21adc16306b6 0xea21e3c54513f6 0x1ddc3b5838704fa 0x84c3cc44018e26)) (q (w 0xed427a84328427 0x1f42219c95516f6 0x3c439b87ab019e 0xab4201816b06ae) (w 0x74287855306aa 0xd5e056801f0bda 0x14d2201c1270639 0x82e260820b00ce))) (q (q (w 0x11ce09385051b41 0xdec156820b0152 0x82e056801f06ae 0x5ac39b80650fa1) (w 0x63c1644357855a 0xda417d82fd0636 0x562164c2ad02d6 0x1cbc0fd827705f6)) (q (w 0x340457989a3094e 0xab410983571a36 0x143c2a98ed906aa 0x14e20acc0ad003a) (w 0x19b434c820d036e 0x15fc231841b075e 0x27e427085b10786 0xf8413e84a7124a)))) (q (q (q (w 0x1db43bd876b070e 0x56476882c90eee 0x7428785530416 0x566056801f0bda) (w 0x1dec48d845b13fd 0x7c0ac80ad0eda 0x7c0ac80bf003a 0x307461140bf803a)) (q (w 0x37bc1f785d31d1a 0x10cc27583c1076a 0xe7c2b1856912aa 0x56429e80bf1c9e) (w 0x27fa0dbc01f003a 0x348435c420b82c6 0x1db41b081890416 0x143c2a982c88417))) (q (q (w 0x5640db80bf0416 0x33b205fc01f003a 0x341c14a80350bd6 0x2fc0d681591a0a) (w 0x2fe056801d003e 0x16ba0acc01f077a 0x6bc37341b78aa6 0x346c17f86ad0c56)) (q (w 0xab40db83570682 0x74287855302b2 0x56600f80bf015a 0x59629e81650c01) (w 0x7c05f801d02b2 0x10d432e86d682b3 0x6ac14d83b509d2 0x6bc15587dc835f))))))) (q (q (q (q (q (q (w 0x12141f9810c835f 0x10d45d481cd12b2 0x4360d5829b076a 0x25644b685e502e1) (w 0x126418e8485024e 0xb840868847010a 0x2b40ac81af055a 0x6bc164801f017e)) (q (w 0x2fc00e850f0aa6 0x2fc0b28159003e 0x1daa00ec01d003e 0x1f0200fc76d062a) (w 0x1f243e587970392 0x9e43e240bf8f4a 0x43615682e11a86 0x14dc35140bf817e))) (q (q (w 0x1b94381854f0906 0x5663d282ff1a12 0x34045a084a30589 0xbec2098231143e) (w 0x1c9c0b38795019e 0x17b4156816b1aaa 0x7fc3e140cf82b2 0x596156816b0e5e)) (q (w 0x5940678d430f45 0x183405f85ed02b2 0x2fe00f82ad003a 0xd1417f81570dd5) (w 0x33e00e83a10f3a 0x37ac41c81270a69 0x33c41783410b4e 0x7c00e80bf0742)))) (q (q (q (w 0x2a8c00e82e103ce 0x7400f80bf0742 0x2fe1f98170803f 0x22404e8c1f1975) (w 0xdec1568e51017e 0x1b0a00fc01d003e 0x127a067c7c71c32 0x172c153820900a6)) (q (w 0xbd41e2855b0af6 0x3b043b9876f0ed6 0x743bb82fd0eea 0x56600e888480a7) (w 0xdd44bc839d0291 0x3d407b845b087a 0x397456189f301e6 0x1f040ac85ed0722))) (q (q (w 0x5ac26b872b0f2e 0x20e20acc01d055a 0xab400e830102aa 0x12144fb897882ab) (w 0x35543ca82ff0dc6 0x7c0298159021a 0x33c15d80a8821b 0xe8400f8d550f8e)) (q (w 0x79c029801d021a 0x166a00fc01d05c2 0x1dac1c88d4305d2 0x743b987750796) (w 0x32ec20b8ed480a7 0x2fc044809d0153 0x79c02982ad1ca2 0x7e00f801d05c2))))) (q (q (q (q (w 0x1e5c3e08ab50d89 0x81415785ca80a7 0xbec03a8e370032 0x1dd43bb81bd0a5e) (w 0x1dbc3b98ec10792 0x6600f801d05c2 0xab40b580910f91 0x24600e801f0032)) (q (w 0xab469783671d89 0xbf42798e36821b 0xcf408687c302b3 0x2afc697818d0676) (w 0xab40b580910406 0x1f22048c01f0032 0x6400f801d002a 0x80c22740158122))) (q (q (w 0x24400c801502cb 0x287c1d44015803e 0x267c3b583870836 0xbfc36b835b07a2) (w 0x54287876d05f6 0x17b43bb876f0e26 0x6672983bd1ca6 0x223419f81df0e0d)) (q (w 0x1e3a00fc30102aa 0x14fc35f40918732 0x307a0b3ccfb1bae 0x59c3d384e70a7e) (w 0x17fc294845b0122 0x36842e680ed0bfa 0x143c156816b1586 0x24600a8019003e)))) (q (q (q (w 0x1b9c36d8cfb0d5d 0x17f467785c10a52 0x2b0c6d085cd01da 0xab417f801f0122) (w 0x3d400040198032 0x2e1422a8917009a 0x35144bc840708b6 0x127c24b84a1028e)) (q (w 0x1dd41bd876b078a 0x174a000c01d0e26 0x13604e81110cd6 0x5bc07d83010d2d) (w 0xb841bf8127059a 0x244239837e8123 0xab405f80a1013e 0x1aba000c0190002))) (q (q (w 0x372414485cd19de 0x400e85428033 0x24602680be8003 0x100205fc18f0319) (w 0x19743b641118a1e 0x44672b835b0222 0x51e2bb834b0de1 0xbec36b81110ef6)) (q (w 0x9f4657830105fe 0xb8438987750eee 0x7400080150a1e 0x5ac03287c88223) (w 0x562032c0bf055a 0x2afc10180bf02d6 0xab4697833d0676 0xf141e6849682cf)))))) (q (q (q (q (q (w 0x34bc19c81670f32 0x143c0328203157e 0x740008015055a 0xf43e640658222) (w 0xf6156816b0f92 0xcec19e81590fa1 0x80c55f8d2f15e6 0x5ac03280bf007a)) (q (w 0x740008111055a 0x25401f806c807b 0x387c2688af70446 0x8a4266807f1c72) (w 0x204a01fc3611abe 0x26d43b540658912 0x24b457b8e1f0942 0x19401f837d02c6))) (q (q (w 0x8a40c486b91ca6 0x743ba876d06c2 0x1967318978807f 0x26d41ac84a101e6) (w 0x1ddc01f876b0cb6 0x183401e80150eea 0x2e201fc001003a 0xdfa036c01d02ca)) (q (w 0xab40dd816507be 0x5428780bf007e 0x1db200ac03d0002 0x400a827d0b06) (w 0x25b201fc777003a 0x395c0d587dd090a 0x1dec72c8407007e 0xf417087750eee)))) (q (q (q (w 0xfe000801d002a 0xfc000806d0079 0xbfc15586e480db 0x5400e82e1049a) (w 0xfc01e816500da 0x131c34b40018002 0x1f3432d86ca802b 0xfbc18b8014807b)) (q (w 0x24242a783bf0252 0x1c0a00ac4830992 0x1af201fc6c502fa 0x1c02036c6c30d56) (w 0x1b40be86f90d56 0x13bc2648e8080db 0x60c375407f8e92 0x55c0d841118d96))) (q (q (w 0xefc1f6862c82b3 0x394a0b1c4c91212 0x5246a2401f803e 0x12ec01f806d080e) (w 0x7417080850196 0xbf421d40858002 0x2afc19e833b0376 0x1ee43bc8155055a)) (q (w 0xc0400f87330f96 0x13a436b401f803a 0x1324169891d02ab 0x5e40be835882cb) (w 0x59630681650dea 0x59e32a82ff0dad 0x10fc1b782810d71 0xbfc14786d70692))))) (q (q (q (q (w 0x168c00e87731d82 0x1dbc389801f0bda 0x6360b386f50002 0x116c57b85e11269) (w 0x63427c89690bf6 0x4038801d02ce 0x9d43f84167803e 0x168c152418d83fa)) (q (w 0x1dbc38985ed0002 0x1dd43b9801f031a 0xd6c432418f803a 0x14f431986390b26) (w 0x63c0dbc4f9035f 0x400e82e102ce 0x7b41474167803e 0x10546678578831f))) (q (q (w 0x153c3cb8483044e 0x2f5421f87030d8a 0x1e943e080f10dca 0x5ac038801d05c2) (w 0x6ee17f8001055a 0x5ac27b8293031d 0x4a20c7c2fd055a 0x2c8441c41298a9e)) (q (w 0x63c37181291096 0x7c2f6860d0b46 0x63e2c882ff0002 0x33b20ddc1670376) (w 0x17ec0e4c2a90bc2 0x740dd807109f2 0x10da0ddc01f0002 0x32c409983b306ce)))) (q (q (q (w 0xbac3958a5d01ee 0xab40b581bd021a 0x96c00b83fc821b 0xcf41b3819f0ff6) (w 0x1c9c1018d2d1a5e 0xbec17e810d0f82 0x59c00e82ad02d6 0xb840dd81b70376)) (q (w 0x5e00f8001003a 0x13e40d786230391 0x14f4038801d05c2 0x1bd2099c001003e) (w 0xa04169836f0692 0xbfc14783590dae 0x1c4c3b78ec10ee6 0x183400085a3003a))) (q (q (w 0x59e00f80170bda 0x1b941b782d31d2d 0xbfc156816b01e2 0x59c00b8001031e) (w 0xcfc69740f1803a 0x3c408687c10472 0x740b382ad05fe 0xa2a078c0170002)) (q (w 0x3c4086c53d146a 0x5e00f8001002e 0x3b043b9818d051d 0x168c389876f06f6) (w 0x7405c85ed0002 0x24200fc017003e 0x7c15683691a5e 0x7e00b801d0172))))))))) (q (q (q (q (q (q (q (q (w 0x22448484071975 0x7413880851ca2 0x141417581b503f2 0xda441c81270636) (w 0x400f8165055a 0x96465f4085802e 0x49c28282eb010a 0xdb41b488390636)) (q (w 0x741708165055a 0x4cc00b8001003e 0x442000c01d0a86 0xe3c0ed401782b2) (w 0x13d41bc401d81de 0x288c43a401f885e 0x1b140c186e4810b 0x66c0ca8adc8123))) (q (q (w 0x4ce27c810281e3 0x1f720acc1011465 0x142c37d41659026 0x138a0b3c5d30e3e) (w 0x12a409589050296 0x1c1c095c33f17aa 0x1ee4399895f0297 0x38ba0b5c14d07a6)) (q (w 0x13c443a830b04ea 0x1eac1a089a3060e 0x154c2d184fb0bd2 0x12b20c6c71d0f52) (w 0x9ec12e418f87c6 0x1c1a0dbc3250d92 0x5340c086970996 0x16c41ed87d68303)))) (q (q (q (w 0x6cc2e385f115e2 0x190c18986930d42 0xcec19e830b0cc6 0xaf20d9c27d195e) (w 0x6ee13e8caf0676 0x6ea0dec3090dd1 0x1c743d287a70406 0x1b320e4c0010f3e)) (q (w 0x1dea0edc6eb1792 0x32ba042c847010a 0x77e05b86f3067e 0x20420a3c2cb028d) (w 0x79e28584cb1a36 0x43a981df0ec5 0xcfc1d881ba83bf 0x7f6000827e83db))) (q (q (w 0x29c60f84891b11 0x7f43cd809706ee 0x268c1f4836e812f 0x14fc36482890156) (w 0x2f5c22e84630202 0x104c6eb8741174a 0x154c0fe8073012e 0x73c05084c480e7)) (q (w 0x13e431a80a70006 0xc3424486e6812f 0x15b43468741183e 0x1cc3e7808b0aae) (w 0x1022039c1fd012e 0x24a04bc001015a 0x38143248393025e 0x106c1448b41170a))))) (q (q (q (q (w 0xd7c287804b0752 0x13e43b0820709ca 0x1d8c3ab8a99012e 0x43a9870f0eb6) (w 0x1b2a025c0730bda 0x1bac09681010a7e 0x3a1457080938f8e 0x169a04bc4e51c1a)) (q (w 0x104c1c3879d1d0a 0x16741b988a08157 0x2ac27380970c9e 0xbca096c04b015a) (w 0x3a14097c101130a 0x139c272845b175a 0x7fe080853e83fb 0x8fc1d78d35033d))) (q (q (w 0x36c36d84e3060a 0x353c648822b03fe 0x307c20e84190156 0x1e443ca84f703fa) (w 0x18d432887970e32 0x1cc09684f90096 0x2ec435585d88157 0x104c27c8635025e)) (q (w 0x104c6eb809708b6 0x4b427c86350156 0x32d2039c04b00e6 0x9cc2d2809f043a) (w 0x2b43e889a3012f 0x39ac22b40ab8116 0xbdc096c0ed0202 0x2ac3e48b97036a)))) (q (q (q (w 0x1e643bb87c3090e 0x13e2097c04b00e6 0x262c31a868d0ada 0x1cc045812f03a2) (w 0xc3436e404b8096 0x1ea450a86bf03fe 0x15b44b2863080e7 0x40e08181d10266)) (q (w 0x1e3c000875900e6 0x1692097c04b0f4e 0x9cc14486bf0bee 0x191c05687ab1346) (w 0x6d422882f68267 0x1e3c3d18391172e 0x17443d280010eb2 0x1db43d3812f0266))) (q (q (w 0x12e000804b0eb2 0x1d94015827d1ab5 0x1d8c0258a990ffa 0x3a743b5412f8002) (w 0x392c2448c1e8267 0x7f609780a706ee 0x2f5c233833d0ce1 0x1ff42d881e90596)) (q (w 0x7f42098caf1bae 0x7a6025827d0002 0x1e440dd82030365 0x43b5879b0e32) (w 0x1ff439983a883fb 0x7f4102c41304fa 0x7a602581e90a1e 0x7bc07681011cd9)))))) (q (q (q (q (q (w 0xb042f98a4b05e6 0x84c74d8d4f0996 0x7be0258caf0ed6 0x106c2978675061d) (w 0x375c2d88e0d0752 0x32bc1658cff0826 0x340a0fec27d01fa 0xcf428780ad0266)) (q (w 0x7f43b581ef0426 0x32bc16580fd017e 0x413e81e90bda 0x16020f4c12f0096) (w 0x27bc363812d0a1a 0x4b63cc808b0f86 0x142c314819d0c55 0x1a340958705026a))) (q (q (w 0x22c3cc812d1316 0x7a439787b50eee 0x6ca096c04b025e 0x1b7408088870566) (w 0x1c743cf8759061a 0x4be6578d1b04fa 0x6840da850b0c4d 0x353c2f98a4b0396)) (q (w 0x1d64265878f0f4e 0x2b40e4419d8002 0x4bc3d4819d0a1e 0x3b64657833f0df6) (w 0x12c096876d0f4e 0x4cc0dd404b8002 0x1e4438c876b0002 0x40398758825b)))) (q (q (q (w 0x7c43b340738f1e 0x128419f89ed10ea 0x1d9409886f30a56 0x1d8c05b802b0ebe) (w 0x4be02580010ea6 0x4c64d182b306dd 0x1ae20ceca670e0d 0x1de43b5877318aa)) (q (w 0x14ac3ef81308393 0x15b4061800e8263 0x214400d81b50632 0x1af41c88e5d13e6) (w 0x154c12381310512 0x70200dc52b0fbe 0xdbc495823b072e 0xc2c27b85b50c8a))) (q (q (w 0x435e87970512 0x2782098c52b0fbe 0x14ac00d813118b6 0x4c65468ab48037) (w 0x170400d879b0d92 0x212c09486e28037 0x1b0c144836f061a 0x17040e4801b0f8a)) (q (w 0x4a61dc84548037 0xe441a38b9308a9 0x4040e0c4590252 0x12c768801b01da) (w 0x284346401b825e 0x72e04585a11b0a 0x17040e588c91841 0x20120f4c08b0096))))) (q (q (q (q (w 0x7a40e78195013e 0x1e643e18e5d01da 0x12c097801b0116 0xa240f886b68037) (w 0xcfc4d2836f0ece 0x1d4c05b802b0de6 0x397438d412f8002 0x268c6a78066832b)) (q (w 0x16c467827305c6 0x41c08283cb032a 0x108c04e81ff01da 0x6c328804b0b82) (w 0x27cc6948cfa83df 0x4c20fec76b0d72 0x41c128413181da 0x1c6c098800e840f))) (q (q (w 0x3e757854f032a 0x4c635e8e9b1c2d 0x826358833f0729 0x22429485550bf9) (w 0x4c41048ab519f6 0x3c098845103fa 0x4bc0f781fd040e 0x11fa007c04b0036)) (q (w 0x1184235836f0786 0x212c22a849f060a 0xa6c07681270dc6 0x1d7c2e0842303fe) (w 0x1e543d687270002 0x1f041c68b40825f 0xa2420b80ad076e 0x17b409786c3019e)))) (q (q (q (w 0x3c3ca87270ee6 0x7a2007c01b0096 0x1f245cb81b508a2 0x1e643e180ab090e) (w 0x400787630eee 0x3abc2a785a4801f 0x7240ff8b0a8037 0x4be0ef804a8157)) (q (w 0x316c16841df801e 0xcfc15b828683d3 0x1e6c1098e9b1a36 0x3c65783390ed6) (w 0xc341ac41ef8096 0x7f6025877905e2 0x79c34b80cb1829 0x79e28684cb0a16))) (q (q (w 0x79c38381e91095 0x7bc0fe8d1b067e 0x29400781df195e 0x11440b940a58096) (w 0x1e643e1868d012a 0x77c28680a50116 0x33c2b282b2814b 0xefc2b88144819f)) (q (w 0x33c2648909056e 0x22fc07e82cb0002 0xcf419f8d1b017e 0x33e025800f195e) (w 0x212c168865b0261 0xcfc55d80cf0d62 0x3c65781c91a36 0x58e3028162819f))))))) (q (q (q (q (q (q (w 0x154c3e882d10672 0xe144d1862b14ce 0x1f0c3e786c70962 0x29445f80cf0eee) (w 0x211a052c00f0096 0x33e14d8caf05b2 0x95402d8a750179 0x384c28e809504e6)) (q (w 0x1fe4382868d06de 0x33c3bb87990f86 0x12c14d850d0972 0x2f605281df001e) (w 0x97a0efc5110e95 0x33ec04685d70a22 0x79e3b587730d72 0xfbc4d982dd0bf9))) (q (q (w 0x4ec0e68529094a 0x101c5d483b50b62 0x212a0f4c1ab0556 0x2342eb825f03be) (w 0xcfc0f486b10262 0xce445f804b03ce 0x3c05280bd0c56 0x268c0b187d0814b)) (q (w 0x1ddc25887f9070a 0x22fc3158339014a 0x3e007804b017a 0x1704211861d17b1) (w 0xdbc2158273059a 0x1d8c05b86f3067e 0x29602580010ea6 0x2960528103001d)))) (q (q (q (w 0xa6c423802306c5 0x3c025803703a2 0x34430e85848047 0x1704211809d0c1e) (w 0xdbc13982890d6e 0x1d8c05b86f3067e 0x3c02580010ea6 0x18043a6846c817b)) (q (w 0xa245738529091e 0x339a068c76b0d72 0x3abc2a785850336 0xdc2081c1d11866) (w 0x4c442386b11bb6 0x344671833f0206 0x12c0528ce30046 0xa82011c00f017a))) (q (q (w 0xb9403582110846 0x1a34308809f0ada 0x22c0e5846d020e 0x29405e81d10046) (w 0x4bc011c00f0096 0x154403084fc80d7 0x6f469840a587d6 0x80c19e82cb0366)) (q (w 0x9f407e81bb0626 0x2fc0528b0b195e 0x3c287804b0002 0x1b9a05ec02300d6) (w 0x34604a8551061a 0x268c3e880ad0709 0x40e3bb88bf0962 0x34628680d10d19))))) (q (q (q (q (w 0x2f43e7808b0206 0x32ba05ec06b0046 0x4be13e80fd03da 0x4bc35c865b0ee9) (w 0x7a442380ad025a 0x2fc6578339019e 0x3c287800104fa 0x33e01180bd0096)) (q (w 0x29402d8673119d 0xdbc04a895b04e6 0xa6c28687f90d1a 0x2f4067808b0206) (w 0x3c025802300d6 0x16040768458801f 0x8e00080b10972 0x1cc3c787a30722))) (q (q (w 0x3c058850d014e 0x9f46ab404b8002 0x130c60f8551009a 0x3c05885d31d66) (w 0x7c2025c04b0002 0x2694033405b9cc6 0x3b402d80ab093a 0x4142868ba10036)) (q (w 0x3c05885c10846 0x3aaa033c04b0002 0x273c6a28575080e 0x7c430280cb00de) (w 0x18425c8ba080d7 0x14341f580738aa2 0x10844d283ca8157 0x2e8460080ed0a16)))) (q (q (q (w 0x2ac25c80230b02 0x3c058850d00d6 0x8e033804b0002 0x5bc161888702c9) (w 0x16c6a280ed080e 0x2c428680cb00de 0x110a055c00f0002 0xc1c0fd82010186)) (q (w 0x97435181b9037e 0x1843e087cb00ea 0xfac2a888870112 0x400780b10202) (w 0xc343724075817e 0x2042067c7cb017b 0x49c750834107fe 0x1fec082808902e2))) (q (q (w 0x90c03a80cf110e 0x2c428680fd0156 0x12c13e8001001e 0x1fa011c02300ce) (w 0x1244028406780f2 0x19c00b83410036 0x2c4011804b0392 0x133a033c001001e)) (q (w 0x5401f806d0086 0x257c028401580fe 0x154404480531d2a 0x153c34b404387d6) (w 0x2443a48e951d5e 0x5400b83410086 0x3c05882070392 0x8c02580670002)))))) (q (q (q (q (q (w 0x28c0da8c32802b 0x1544044806104a6 0x400780b107d6 0x1b6c295874a802f) (w 0x5c18686e30d5e 0x12c00a80231576 0x16fc54e8ebe802b 0x143402681ff0a6a)) (q (w 0x6d413e825e802f 0x2240308ba11472 0x4058851f0aa2 0x142c5d04023801e) (w 0x8c75f40438996 0x542868043002e 0x5e000800f0162 0x2742d4856d05c9))) (q (q (w 0x8e2e0842303a2 0x157c04280a503b5 0x10c035849d02f2 0x5400b80230a1a) (w 0x12e000800f0162 0x13e40f888e50d11 0x12741018e1280cf 0x2943ee8067019e)) (q (w 0x12c011850d0086 0x3c0588015002e 0x262c01940178002 0x174c265851f026a) (w 0x400780b11d1a 0x1d22011c017002a 0x28a019c01b0c9e 0xfac2a880611316)))) (q (q (q (w 0x2c400a80230066 0x12e00b800f0002 0xe2c29286730a8d 0x400780b108b2) (w 0x2240768253036a 0x2e8409a853102de 0xcc4c587491d5e 0x405880150046)) (q (w 0x560258017001e 0x2c404580d10f9d 0x308200bc001001e 0x1a3401480211c6a) (w 0x15440be80610e0a 0x1fa436381010a3e 0x3c058808b002e 0x147a00ac0150002))) (q (q (w 0x61c0b3401780e6 0x4475f81430996 0x1652011c50d002e 0x4042a885a509fa) (w 0x174c265851f026a 0x405880231d1a 0x115408d849a8067 0x14740b9812701da)) (q (w 0x12e45d0804b812a 0x4058850d0066 0x31cc0b94067801e 0x11a409a8ba1020e) (w 0xed421a81cd07de 0x6ac5d48eaf0556 0x400d80b080d7 0x1ac05840738066))))) (q (q (q (q (w 0x3c03380330002 0x19c1558749002a 0x3e00780150066 0xd0443a83cf14c1) (w 0xdba00ac9a3060e 0x1d619f806799be 0x1e63b58bf10ee5 0x2164d1827502b9)) (q (w 0x3142052c7ff0515 0x74432884f90c76 0x78a055c5dd0862 0x14f4055800f0002) (w 0x3841cf40ab801e 0x14d2067c00f03ee 0x33c16640d1953a 0x13ac04e843f09ea))) (q (q (w 0x10543a040cf801e 0x1d5c3b286b701c3 0x3a07ec0010eb2 0x251c30b41038386) (w 0x173c183830b0502 0x1afc1b78c27097e 0x1c743d486fb0f56 0x3c2d18d770eda)) (q (w 0x53438f411b908e 0x120c265895f025b 0x4be08085590a3e 0x2ca08dc0fd0236) (w 0x40c08d8131896e 0x40e06784fb0aa6 0x1f2c3cb80e10d89 0x1f603e8eb681c3)))) (q (q (q (w 0x1bec6fd833f0c5d 0x404097807d0eda 0x89c138411b81fa 0x50e00181cf0142) (w 0x50c059816b0871 0x3f400785970236 0x28b2059c103019e 0x4c4097884700fa)) (q (w 0x1f606780fd0166 0x17a43b08ca105e9 0x1d9466980150ece 0x1d6c3ac87570ebe) (w 0x3c00087530e1e 0xc1c009401589f6 0xc2c216825f09ce 0x1ae4046827b082a))) (q (q (w 0x1c0a009c76f0ed6 0x1be2059c6c51d3e 0xc6a067c6bd1d3e 0x10b4358833f12d6) (w 0x40e0598203019e 0x5aa08dc8eb036d 0x1f2a063c0c70a1a 0x31c2f4814d04da)) (q (w 0x5428684fb001e 0x21542a587a4818f 0x3c3b6878f031a 0x132c2ca8550825f) (w 0x4c46bb81438202 0x5427d800f05b6 0x3a820aec12f018e 0x18a4093888706ce)))))))) (q (q (q (q (q (q (w 0x27cc6d54163820e 0x5940b18d8882cb 0x53423287410776 0x31c0ae811b01c2) (w 0x5603e8015025e 0x1b5437984771c45 0x18dc0e887590eca 0x10fc27a860f01a2)) (q (w 0x3c00084eb013a 0x262c2b681f280fb 0x1f407e85d103a2 0x31407c407d802a) (w 0xfdc186864b093e 0x114c22a80810726 0x1d6c40f87411b46 0x1d943ab875919a6))) (q (q (w 0x3a6c18f40818002 0x13f2063c1331bfe 0x3460808173012a 0x2cd436786df0255) (w 0x4ac36640f988ee 0x3e4704830d0d9e 0x262c021808301a2 0x52a068c081002a)) (q (w 0x34407cc7b90e66 0x2044c580430106 0x2b43d24083802a 0x384c19f8203145a) (w 0x10c041876d0df6 0x54040898b00fa 0x105418686ae8107 0x2b408d8d890e82)))) (q (q (q (w 0x2e8409a86290262 0x2044c5807d0996 0x4a00ac083002a 0x3ada009c77908ee) (w 0x3adc00980f908ca 0x4e041807d002a 0x63c4d180ad0f55 0x1e3c35f808d04f6)) (q (w 0x1f404180130eda 0x142c60a86968027 0x143400782d30996 0x32c4da80bc802b) (w 0x3c48e84a100f6 0x211c43a877a80fb 0x2474250876b00fa 0x1f40634081801e))) (q (q (w 0x3c040801f00f6 0xdbc13985bc80f7 0x1ec269884707e2 0xac48e8015097a) (w 0x4007842f12da 0xe8c24d407b8026 0x128400a807b0ef2 0x4217896d0056)) (q (w 0x56009800f123a 0x25e45e4883b12d9 0x2dc3b2802b0de6 0x3c2d180010ea6) (w 0x1a145cf89f280f7 0x132c103854f0e36 0x1f6009800f05a6 0x54423e807712f1))))) (q (q (q (q (w 0x2c2a03bc10106f2 0x9cc18680770816 0x13ec0e1884706de 0x3c009807b00fa) (w 0xa4406688828103 0x120c04f80770282 0x3c08083eb0aa2 0x2c2c3098eb88107)) (q (w 0x20c6c48081017a 0x4c03d807d002a 0x211c05685d08103 0x1ec04080670036) (w 0x104420f40678026 0x67c3e5864d136a 0x9cc0f281c31996 0x299c2af81f9045a))) (q (q (w 0xe8c38383431c26 0x4c03d84fb00fa 0x1ccc3dc8779001e 0x5403386c90f36) (w 0x6c03a870680fb 0x1ec033877900fa 0x2b44357401b8026 0x1152033c30d0492)) (q (w 0x101c22d8cbb0466 0x19c0bd89090ade 0x3c1698d891616 0x1d600d8013002a) (w 0x2d3c35889750d95 0x211c1b7827b0d72 0x1dd4046835080fb 0x2063b586b90ee6)))) (q (q (q (w 0x80c080842d0d5d 0x33c059830d0206 0x1d403e82db0102 0x6c00a800f09f6) (w 0x11ba03ac01300f6 0x2062b7815f0892 0x2e8458580670992 0x5400782d30996)) (q (w 0x1ec03a898b0036 0x9ec0ac40678026 0x1dac35c8b0b011a 0x10b470986b080eb) (w 0x2cc056807c8107 0x1d406780830406 0x1ec00d801500ce 0x5ec08d40678026))) (q (q (w 0x4c00789a30fa6 0x54364827b0ef2 0x9ec0ce801b00ce 0x6c03387790d92) (w 0x9ac0074013802a 0x33408e401580e6 0x27c1488141008a 0xfac25d855100ee)) (q (w 0x5400f87490202 0x2c4007820700e6 0x2c200ac0010026 0x310200dc0010286) (w 0x174c008850d0a16 0x2c44ae8ba0808b 0x6c033c0010026 0x114080851f026a)))))) (q (q (q (q (w 0x4c05880150996 0xe445c9401b8002 0x1ce094845908aa 0x1cc07685951009) (w 0x6c00782d30996 0x5400080130162 0x12ac1c086da80eb 0x186463882b1095e)) (q (w 0x11642e783410b92 0xb4c037808080ef 0x10403b407b801e 0x1ec08883410646) (w 0x14c40b7808901da 0x2e840aa8049026a 0x132c03a898b0086 0x2c400d800f05a6))) (q (q (w 0x10600a80010026 0x1b24286850b0d2d 0xb4c02086e90306 0x2c400784cb0036) (w 0x4b200dc0010026 0x184746850d0972 0x2c475f851f0aa2 0x21b424d40418002)) (q (w 0x21fc05c80ad0087 0x4040338a39036a 0x15440308089024e 0x40588ebf0a3e) (w 0x6c0098229002a 0x60402087a880cf 0x147c2a8806100ce 0x2c47468ebf0a1a)))) (q (q (q (w 0x10600d80130002 0x2474033c4a10935 0x154409380610146 0x4c058800f07d6) (w 0x5602080150002 0x1bc03ac49909a9 0x1d24007891d085e 0x10400d8013002a)) (q (w 0x41c43b816e802b 0x54020c0010162 0x5ba009c0130036 0x1b5200ac54f17b2) (w 0x1adc20a80151c1a 0x43ab82370a6a 0x1b54233854c802b 0x1d6400a80010906))) (q (q (w 0x2e8200ac0ab0002 0x5410384cb0a9e 0x4c00782df0066 0x1abc4de86e2802b) (w 0x16cc36d401b8db6 0x5bc2858bd880ef 0xb7c3ac8bdb0d6e 0x4c3af8237001e)) (w 0x1ee00a80010eae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(3,76471457997162163891142791),(5,98967590600843),(6,98967590600851),(7,1966266),(8,123155503128600),(9,2031802),(10,12483534894),(11,12282175622),(12,5050877107852886057797233645330456),(13,8486186900221101015054),(14,621521164245898494469209456686),(15,132506251829294),(17,123157584420897),(18,10067435566),(21,14564114486),(24,8892371074009248358446),(25,15033909281),(26,123159598211216),(27,2048231),(29,16980435131),(30,76170960360534657722867759),(31,1053928084376207393),(32,102265051471905),(33,138553498763290),(34,8264965590075552448545),(35,127006143774766),(37,15100682379),(38,123154899255329),(39,4464571487981794869280),(40,1116978479159509025),(41,8634112133582786740238),(42,68727597178909),(43,127005002620974),(45,139103321595926),(46,1085462629361762350),(47,136347495784540),(50,15101296662),(51,1810458),(52,1126029114626760843),(53,9187559536325265957008),(54,8486204914620282044449),(55,139103053217825),(56,139104395567159),(57,1117019161626615830),(58,9298276029566219944088),(59,126454037938198),(60,1035930175856394278),(61,8486340043503180128390),(63,76473708756673471066538017),(66,20771215915283921764393034171367555097),(69,16107331696),(71,126456051728409),(72,1053925885352951841),(73,5111736727851223698553323284332568),(75,1058446527544303662),(77,9150625494890412605486),(78,9731956782),(79,9597706286),(80,9597673518),(81,648596970684858415),(82,1121528813937500336),(83,9150666050926625734753),(84,70730646598310187164385294),(85,136904701329454),(86,2072811),(87,1135043460573085848),(88,12214255649),(90,16980074653),(91,123707273224246),(92,128657893703713),(95,16106512419),(96,9298276037813630410784),(99,8633913981793903009839),(100,9187528014426342031414),(106,102815948431406),(107,9298167898636351176720),(108,15101263965),(109,123155503587406),(110,842272646657892496),(111,6899897521421925163148),(112,9150638982044693831712),(113,136349643571216),(114,9150593952644885774368),(115,6936786505969716887691),(116,1008889889079107600),(117,524940984886627431325157736595),(119,1121528812326428718),(120,9187564043220945027206),(129,70728912658430799322243119),(134,1139547611097522401),(135,136904701305001),(138,123707608768662),(139,12215058510),(140,1116992771535421494),(143,995412625906122888),(144,76171477306276165736333480),(146,8486322008206633984042),(149,3689785696343640244253),(150,69521499593425204844478585),(156,1126002723327811731),(157,14228750536),(162,4746653330502347513326822482108460),(163,309521281765379609497696600098),(164,139103322218696),(167,8264843986837359869978),(168,132506252378321),(169,136904298930380),(171,1134993428028817454),(173,123709622419609),(176,1139547611097522321),(180,842273747646120104),(182,1121528814205984817),(183,1261718),(184,1261710),(185,1228942),(186,10335993998),(187,6641602578040793202721),(191,1121499123834781831),(194,436897547668365329),(197,80273610948643),(200,1117024655493529632),(201,15435685923),(202,657601420891840534),(203,94018043199622),(204,626468388938625793089275478063),(205,124804368777350),(208,92918531571846),(209,95117554827398),(210,99515601338502),(215,76473745654668521614262319),(216,1134992877669023777),(224,136354878128150),(225,139104396075234),(226,1116995521522630702),(227,1139543211641364653),(232,127005875298350),(233,1035951066040696911),(235,819747502366441519),(236,1035920284480225327),(238,76171219020307545581469743),(240,9150666050926557913120),(245,1058448727105191982),(250,123709554925713),(258,74957570239688160798171168),(259,12282028078),(263,8892366574258851520558),(268,102815813951534),(269,37480722140563735369343010),(270,129204093018158),(271,9335137998015013806219),(272,139104395993304),(274,1053936882281431087),(280,508960090381475872),(282,68726658187343),(287,6577430613),(288,1139513522344231051),(290,6973711529760827613230),(293,1008908581582602264),(295,123152483745818),(297,648580471902748686),(299,9298240005709218037820),(304,1053968763890524202),(305,1130527212065464465),(306,97318255845422),(307,98967590600871),(308,94019452526638),(311,128657893621786),(321,76167639856517851510333472),(322,1085495068377948360),(326,37783396479484438514507808),(328,132503030800430),(329,2515296121764062522643411443712034),(332,797231703320035375),(333,136904298438801),(334,1139547611097522208),(335,12282151028),(340,9187564043223227007144),(341,16711950489),(346,1134990675491291168),(351,100067639189650),(353,74962256307231153172643888),(355,1139513521673158810),(358,16644489368),(359,136905372737756),(361,132506251927705),(364,139104932864145),(365,9335137998015013797935),(367,136905372737693),(371,138555109343356),(378,58830784946218),(380,2515318406498379772378625712865312),(385,136349643030583),(400,30226244903701515753111566),(405,8855446045266509766737),(408,75566497648920365718929455),(430,16846184635),(437,1008889885857873975),(442,1338180840811147055749049461242982817025114118),(444,132506252345520),(448,247613398214215838445227622410),(449,481941789675544627),(452,1080992560946216974),(455,1130536011581227179),(463,250),(467,37782621648639761320222746),(469,1080949679992872986),(471,1824012830304206920),(474,16711819465),(483,136904701657257),(485,126456319918102),(489,9150620989089882620001),(490,436892599731879950),(494,1058448728715903022),(498,14832722058),(499,137454725906571),(501,123707340308633),(506,136351656935452),(508,1080966725309087856),(513,85216178167858),(514,1135043452049408032),(516,9297978721613478543392),(519,1134990677303369783),(528,136349912072220),(529,123705394077742),(530,123155503308833),(531,1139543212648317130),(532,1139547611097473240),(533,9150404794864540024864),(534,43433863757841),(543,132501419991086),(544,12550611091),(546,16711917781),(547,83569393541144),(549,136354543018136),(550,2072763),(555,56630755057686),(559,2028481147634302815966757558304774),(568,12282183827),(570,9261387053816064991401),(572,1925307),(577,10268762158),(579,131956831289415),(580,10268844167),(582,9187518998980749819958),(585,569520124632220564321810636822),(586,1135030815652741276),(588,138553566240924),(590,1135043461646614556),(600,1080943082922696719),(602,702623670787047456),(603,9298275989429750079520),(604,1499283),(609,1035951069262037025),(613,12282208403),(622,1062963870932803631),(629,132502560841774),(630,131950657454192),(634,132503030603822),(636,1917155),(637,1884387),(642,1261591),(643,68010047103451593574580358),(644,1013427026764472460),(645,10537279627),(646,12282110087),(651,1135044010395533336),(653,10335903790),(654,10335953035),(655,12282183833),(656,102814404665390),(665,100065894138002),(666,10335952942),(669,9224218816399394627726),(671,10067517486),(672,84672664100910),(680,12282175630),(690,9298240003513684820075),(691,8634112140176970268700),(693,103915459821614),(697,8560329705972183662639),(700,8486322022506594091054),(704,69520097640877802478682159),(706,657603620183785518),(707,9224214310050988122158),(710,76473192009122788559372335),(711,8523413684433464639535),(714,69520097640877802478755887),(716,1058470169796493358),(719,80273945772048),(722,100615112966190),(725,9187564044321865908271),(731,96767157788718),(732,99515601379374),(733,102816149495854),(735,1040432130646196270),(736,123705125642286),(745,123155504037921),(748,1035951069798907993),(749,1135039063197065294),(751,100617126461486),(753,1035928531555909679),(755,842268247806033966),(761,8486340044054479568943),(762,84672462807086),(764,623997044324487282064853745711),(769,75566497644411816678342703),(778,8597218666330316947502),(783,132502762119214),(784,76473192009125537338515503),(786,16443482301),(788,100615649959983),(789,1080943079433035808),(799,842267148361449518),(803,9187487455639067426862),(807,127005875183662),(813,508965587066937361),(827,80273610948709),(834,1035908187906162790),(838,1080944184179867760),(839,702641815480746012),(843,1116972981198831736),(849,1053922586415644778),(872,684627416971264024),(888,297139765567851494923754111010),(904,819735405792378934),(909,80273610948686),(911,1008886590141939808),(920,76171477229688580502634528),(928,66526963695648),(932,85772108693537),(936,6510010393),(1011,102814740168732),(1012,1080947483117223969),(1018,1116992775227015336),(1026,15100723342),(1032,1134987379708313724),(1040,136354475720800),(1059,138550948626493),(1060,68722698223645),(1062,1466484),(1063,1135035759427665981),(1066,1053968771675086944),(1067,116560246309013),(1078,138553498763357),(1088,16644489294),(1100,1139543212648317098),(1113,127005875126410),(1119,131951059410991),(1121,563012083009585200),(1125,1121528813870399661),(1140,123707608735891),(1143,8389402698),(1157,84672462856331),(1159,1085494518957400233),(1162,9298244509318174744777),(1165,68725987016736),(1166,132506252443793),(1179,9298280541413661024423),(1194,1121528814205984976),(1196,15101264077),(1197,123705394077835),(1204,8264979100320383057952),(1206,15101264080),(1212,15101296856),(1217,247613398214211334845600251910),(1218,9335174016363987886233),(1221,15503646855),(1225,9298280541413661139094),(1233,68723436552224),(1237,9335178537559492624589),(1238,123709823844560),(1242,7181402191),(1244,9298212978617385713678),(1253,100616790794378),(1259,563012083009683485),(1266,1139543210835968173),(1267,1058448728984338571),(1268,9224214310052061986962),(1273,6912933967),(1279,136905372786904),(1291,16711573655),(1294,138554908508349),(1296,136905372663977),(1302,9298276029012973977660),(1305,824241198402494478),(1328,14905419600110645796898),(1332,14563467343),(1334,6509797402),(1344,1139540463869198524),(1348,123707608768654),(1356,1080963972637270070),(1357,134702389682322),(1364,98416425255046),(1370,508963388043436046),(1381,9187577558973267255464),(1383,127008760782983),(1385,100065759912075),(1386,136355549462640),(1387,94017841135663),(1390,1121528813870399654),(1394,563008782595235866),(1396,1008892086827352125),(1400,62129655578671),(1408,56826413423925238221193362),(1411,129205234262155),(1414,1040455768535548038),(1416,9298244509318241452204),(1423,127008760971398),(1424,1035913683047768091),(1425,842273747645841542),(1426,1139513522277163178),(1432,138548934877277),(1433,1008891537675518010),(1440,58829241442374),(1451,56826413423925238221193367),(1452,1053968768856514614),(1462,138553297805468),(1477,58830046748698),(1480,486447590205251631),(1482,824241204777844783),(1488,100615112966278),(1490,136354475475033),(1492,131955691233424),(1498,684626315781218328),(1503,1135035757280067610),(1513,1117024664016519257),(1517,463924093235093521),(1520,123154966626337),(1522,58830852251686),(1524,702640713217220636),(1528,57181517504550),(1542,9298276032309361516649),(1551,131956428898385),(1563,15704121379),(1565,1053968763890286634),(1569,463901001343385614),(1571,563012083009773647),(1582,6899906541816393212043),(1592,8120377366),(1595,138548934721597),(1598,138555177107636),(1605,1053941280395296874),(1616,8633913996085943459883),(1617,8264843986837359870045),(1619,47153494062834282639663137),(1623,62126433886240),(1626,96768432914478),(1628,136354475729047),(1629,1053968762011246606),(1635,84672664158343),(1651,127008760971407),(1665,2069053383902744701677382698090530),(1682,1237080),(1685,84672462856327),(1697,7181492274),(1702,128658363957391),(1719,8633778821027248619567),(1721,138555109113911),(1723,9298275991628773335072),(1725,1116971880478548015),(1727,16711606438),(1733,9298280541963685273649),(1734,9298240005718076784654),(1736,3948067145969863876622),(1752,100065759854608),(1760,463901001410535438),(1767,481941790279524399),(1769,563012082338488352),(1776,9150404794860983148576),(1787,12683968544),(1794,128655074705434),(1798,53331682918425),(1801,3959767069),(1803,62126433763345),(1814,1135035759427666013),(1827,62129386946607),(1831,136905372786914),(1832,128658296127538),(1836,563012083009585199),(1837,7181295642),(1838,6912860182),(1839,1777815),(1840,8486150840636548497424),(1841,1777686),(1843,76171182126842483678380079),(1850,9335178522162370076818),(1860,76171182126781460783046704),(1861,1035927980054609999),(1862,123155772473377),(1864,2150183024130998385228195511517224),(1869,85767141957691),(1874,569496548955595773640415469647),(1878,16980385979),(1883,702640713217277984),(1887,123155772538913),(1894,1135033560404377661),(1896,101),(1897,1135043455203295248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520326 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15841eb821b06dd 0x1d846508b910526 0x2143b382db16b2 0x1ec36a8309060a) (w 0x1d4c01985a309f6 0xb7c3ac875b0e1e 0x43ab800f0026 0x4c2d1848d002a)) (q (w 0x1ee000802b001e 0x27fc0a285891501 0xcf43b384a117b6 0x268c27282cb0672) (w 0x1adc13d841506de 0x1d643a980330912 0xac007801305be 0x1ec00a80010eae))) (q (q (w 0x1d9c0b0808e80f7 0xc240c280850d6e 0x1d5c03d86d508ce 0x1d4c387875b0eb2) (w 0x3c16f80330002 0x115a03dc0150026 0x1c6c368868508ce 0x20606d845480fb)) (q (w 0x6a041c0e91cc1 0x20c04684151c1a 0x6e03e850b0102 0x6c3c78e5d0f45) (w 0x6e265858101da 0xed401a848b0c01 0x393c27c856312aa 0x14f401b80f10a16)))) (q (q (q (w 0xb7c01980170036 0x1ec2658013001e 0x16540b9401b802a 0x132c00d898b020e) (w 0x384a00ac01500f6 0x9cc300861503f2 0x1bcc055833f06de 0x43a980b10056)) (q (w 0x1c64095876a8037 0xd63c786f90f22 0x21b442386190125 0x116c2ff89850b9a) (w 0xd421f810b1d6e 0x193c019810105e6 0x5400d800f0556 0x100c2fa40358026))) (q (q (w 0x1db437d871f067e 0xbcc15180350c8e 0x6c10381010556 0xe3a01ac013002a) (w 0x3adc20384eb09ea 0x3c12584671c1a 0x135c019839f09ae 0x146203dc035002a)) (q (w 0x32d40da821d10aa 0x27c1b782730bbe 0x1e8c38f833f0722 0x191c3b6878f0df6) (w 0x5400d82070066 0x186203dc07b0026 0x2b42e1879d0966 0x2f9428a87971d22))))) (q (q (q (q (w 0x177c05281b50a52 0xc141b7830904e6 0x1e5437c8e9b0db6 0x5400d876b0f22) (w 0x1ec0098035001e 0xc745f88b2080fb 0x6d429482a300f2 0x9cc2ef80a505e6)) (q (w 0x5400d884706de 0x1f403d8013001e 0x1b5c08989f28103 0x10a2041c7730796) (w 0x396c3e0408594d2 0x2b404180851642 0xd400a800f0102 0x1f603d801300fa))) (q (q (w 0x2b4423809706dd 0x5400d807d020a 0x884305401b8026 0x3b422a845b0036) (w 0x1ec007839f00fa 0x6c00f87488037 0xd400a800f00f6 0x4aa00dc0130156)) (q (w 0x54379875b0e1e 0xd600080b10ea6 0xd43ac842f12d9 0xcfc1b7827b0d6e) (w 0x1d4c058802b0de6 0x6c00a800f0002 0x1c6409586f88003 0x17ca01ac76b0f1e)))) (q (q (q (w 0x28842ff85e305ae 0x138c0e9407b801e 0x3b4401a807b08b6 0x13ec00782db10da) (w 0x1c041c8856680fb 0x1ec72f82f68103 0xbcc1518d6e810b 0x115404080ed067e)) (q (w 0x21422d81b512d2 0x1f4768803500f6 0x4009801b002a 0x1f6063876a806b) (w 0x3b448e81030105 0x120424284550292 0x1f4000803508b6 0x6c27d800f05b6))) (q (q (w 0x403d8013002a 0x16f203ec0130036 0x143408140818b16 0x17f429485ab00f2) (w 0xa8c04085c90b9a 0x11540a880ed05e6 0x116c23d8153036a 0xdbc139807b010a)) (q (w 0x54007807d108e 0xd400080130036 0x5e4025868e806b 0x160407680770e92) (w 0xcc15584b90082 0x540098001006a 0x158c0b640018036 0x211c3058e4f06de)))))) (q (q (q (q (q (w 0x401b800f053a 0xa1200dc013002a 0xb3c08689ff16da 0x429e801b0066) (w 0x60078013002a 0xfac40280610145 0x1f1a007c7490202 0xc4400040138506)) (q (w 0x6e15c8000802b 0x2019c34f0001 0x85c00040358c12 0x12e09f80008083) (w 0x2030c1370001 0x4f40004079865a 0x1f619a800080f7 0x2040c3330001))) (q (q (w 0xcdc00040838c0e 0x24e1978000810b 0x204bc0d50001 0xc9c00040a58432) (w 0x2b610a80008157 0x2059c3530001 0x110400040bd8652 0x32e4748000818f)) (q (w 0x2066c44d0001 0x11e400040cf9512 0x3562c3800081a3 0x2cca074c58d0001) (w 0x2d5c0004015802a 0x3f6580800081f3 0x2081c5990001 0x16ec000410582d2)))) (q (q (q (w 0x43662e80008217 0x2088c5e70001 0x148400041138332 0x4a63f380008237) (w 0x2095c3f90001 0xec000412f8c06 0x4c61ee80008077 0x2099c4750001)) (q (w 0x90400041358c42 0x4f61228000826f 0x209fc3310001 0x2c1c000414193ce) (w 0x51629d80008287 0x20a4c9e90001 0x3ab4000414b964a 0x5460e38000829b))) (q (q (w 0x206ec0dd0001 0x2d40004153838a 0x55631f8000816b 0x20acc20f0001) (w 0x11c000409b8136 0x45608a8000808f 0x20aecb230001 0xd7400041398272)) (q (w 0x5860bf800082bf 0x20b1c1eb0001 0xb1c0004165843e 0x1e003800082cf) (w 0x1ada000c0df0001 0x1c1206fc7631c2e 0x1ed43d387d1074e 0x4643b341698e5e))))) (q (q (q (q (w 0x4c3ce411996b2 0x2ba43d540138f56 0x4b6096869682d7 0x1d5a0b6ca990811) (w 0x40a0b9c75f05ea 0x40a034c03500d2 0x30ea034c06901aa 0x13ec03440d58bb6)) (q (w 0x18545884069806a 0x9a46bf410382b2 0x1f2c14687cc82f7 0x21b40ab840e82fb) (w 0x5f41e289b511de 0x101406085a30232 0x55e0688ed1019a 0x1e3c1c883831a85))) (q (q (w 0x1d643d187a502ff 0x329a0abc0d102ae 0x31c08d816f00c2 0x111c076853f0906) (w 0x606058875108aa 0x60423284db00bd 0x17e06881570172 0x2c402f817f0f45)) (q (w 0x17e06881570172 0x1c6a0abc4a91715 0x12c093812915ca 0x2840ba417f80f6) (w 0x1be20c0c3d3020e 0x81c096418394da 0x4b60c0804b00f6 0x4c4050809f02b9)))) (q (q (q (w 0x17bc2e2413182c6 0x1e9427b89f30a26 0x3440b1c7a30722 0x17c09687a90f1e) (w 0x1160228ebe80bf 0x1a12096c467011d 0x15e404f8181832a 0x3b403b80fb02aa)) (q (w 0x1da0c2c12d02de 0x5d40768187825a 0x6160c280a10a82 0x12c0308127029d) (w 0x3fc0c3414f80f6 0x53c012818d81da 0x8fc1ba4025830a 0x3dc07980f5074a))) (q (q (w 0x215422c8b41136a 0x1d6403489f30f4a 0x1e3c1c8871d0f3e 0x17c2f680250f46) (w 0x5ec4e58174804b 0x12e42d240a5814a 0x5ee6fb809281eb 0x46c0858a1704e6)) (q (w 0x17c01280a501ea 0x29602580f480bf 0x174a02fc02500be 0x17c0118207002e) (w 0x21243b34017804a 0x1d82012c0b70de6 0x32c38d405f82e6 0x54c0508cbb00e6))))))) (q (q (q (q (q (q (w 0x5c420380ed0112 0x34428d896d02de 0x126a05bc01700e7 0x2dc09380d981b2) (w 0x3a2c18140b7802e 0x1a8c752871a8217 0x2014065848302a6 0x3b4243811b0216)) (q (w 0x116c015845508a6 0xae0688017016e 0xb343fa84830349 0x1ec03c81030522) (w 0xe7c0ac80d10096 0x141422a4079819a 0xac03c807308b6 0x2ad4346402b802e))) (q (q (w 0x2842cf871b0d0a 0x22455a40738112 0x167c38d86850d1a 0x32c241851b02e2) (w 0x684169817680f3 0x32c03c85b90346 0x5c405080170846 0x3b40e040b78a36)) (q (w 0xdbc17f8bb48207 0x46e569811a8217 0x5d407682ff00ed 0x7e40aa805f0142) (w 0x37a0b9c0690292 0xce403b817785fe 0x6160ba814501da 0x7e419c810b00bd)))) (q (q (q (w 0x39420c7c0850102 0x2240c782a30152 0x108c0b9808b030a 0x2a600b806900f2) (w 0x1dc13982ff0049 0x5d42c280ed0b6e 0x1cc0b9c0170236 0x20c00b80790236)) (q (w 0xbfc02f40738152 0x15e407681f900ee 0x61603c811b82ea 0x1dc049833902ed) (w 0xdba03bc0ed01a6 0x31da00cc2ff0032 0x37a069cecd188e 0x1dc08a80d30032))) (q (q (w 0x15942bb826103f2 0x22c0c2808900a6 0x2a40418073000a 0xac03480790846) (w 0xd9407e4019802e 0x146c0d2805382aa 0x121406585410442 0x5640b9807385be)) (q (w 0x20c00b802b0032 0x16e40294077873e 0x5c16f80770142 0x20c00c81590056) (w 0xbfc36d4053873e 0x99400d817a80ef 0x3bc00e800d04e6 0x32ec08b401b82b2))))) (q (q (q (q (w 0x46c044801b080e 0x1cc1cf8053000a 0xac00b801902b2 0x121406c401980d2) (w 0x53400b401b824e 0x127c1e28e2c803b 0x1ce03b80538936 0x5c702801b003a)) (q (w 0x1a400c8061024e 0x7e407c40198056 0x95c06a80dd0672 0x12840378cbb16da) (w 0x25644bc8407086a 0x3b422a845b12da 0x5bc0b885330112 0x6400b8423016e))) (q (q (w 0x3b4032401d80d2 0x1d2424d85c10942 0x6e03081270036 0xac00c8017003a) (w 0x6c05b8748803b 0x6400e82df003e 0xa8200bc0170056 0x5a00cc13d0166)) (q (w 0x60200dc51b01ea 0x6a00ec0ed020e 0x99a00bc017014a 0xaa200dc0b30066) (w 0xe7c27c81331196 0x26a00fc01701a2 0x26a015c017012e 0x3e40b74033835a)))) (q (q (q (w 0x69c032c5350032 0x1eac5748a2c80d3 0x1a40a580c100df 0x10ac56a4077808e) (w 0x28606582cc80f3 0x108c03c833901fa 0x1de00b802b00ee 0x68c03cc0cb0e91)) (q (w 0x1dc29a851b1d1a 0xac02b804700d2 0xae00b8033002e 0x5c04b80570345) (w 0x26c019c07b0096 0x442015c0170056 0x275c37d4069813a 0x13943d287ab0f4e))) (q (q (w 0x1960328c1f10da 0x6600c80f90229 0x11ec2ff86251359 0x397c2ff40779752) (w 0x32c03b8a1d01d6 0x2ac2b5809f0346 0x3440328019006e 0x1a4015803b00ae)) (q (w 0x6b40d380970066 0x37a03bc017008e 0x51c28b409b8216 0xd9c01282ff186e) (w 0x32c04d884f18ee 0x6403b80fd0116 0x17b428780d100ca 0xcc0d3802b0076)))))) (q (q (q (q (q (w 0x11c03481ad012e 0x2cc03c4019802e 0x5c407c81a3009a 0x1a400c816f0a36) (w 0x6b404b803300ae 0x1cc200cc017008e 0x24a015c0b30602 0x26e42e7802b109a)) (q (w 0x1a406880a10296 0x25c02e81530112 0x2cc3a4402b808e 0xac0b780c701f2) (w 0x1a400f80310346 0x69c04b861f0066 0x6400b8047035a 0x16fc0988d4c8033))) (q (q (w 0x74402380970066 0x1f1a00bc0170032 0x16b200cc7c1028e 0xf94316401f8a52) (w 0x16240b28427017a 0xae01a84fb1132 0xc63e98c710dd5 0x14042818af10f69)) (q (w 0x35fc49b81d88067 0x6a463e4047802e 0x1366bf85ab03b2 0x1e8c3d382f90f51) (w 0xc841ec849680af 0x1761c983811306 0xb0c7238e591819 0x1a60cb814880cb)))) (q (q (q (w 0x5c40b780270145 0x28c554817480ef 0x2b5c0a24079802e 0x75a04bc33900fa) (w 0x5c04dcb1f078e 0x89204ec0d109f2 0x4bc0a482bf035a 0xb40178526813f)) (q (w 0x34427c809d1a56 0xbe0318170805b 0x3fc7338e890dcd 0x5d429480c905fe) (w 0x2741e38acf0ae6 0xb445f80d109f2 0x32ba016c0cd002e 0x25e045827d012e))) (q (q (w 0x1a404ec09902e1 0x5c01a8141012e 0x1a346e9871e812f 0x246a050c8110e36) (w 0x5b420782b50656 0x2a66e787a4814b 0x64052878f0eb2 0x22c063827d195e)) (q (w 0x3342f6851d0142 0x5c0168097017e 0x2b2c2ff4019813a 0x25e07e8a9b0352) (w 0xce404980790012 0xb4092862b03f2 0x1e600b8019117e 0x7e419c80970125))))) (q (q (q (q (w 0x1e400281250c56 0x5c0168019117e 0x31dc118816a8033 0xb64368169195e) (w 0x6403cc12700c2 0x41200cc0cd002e 0xce403e8081015a 0x1f628e88bf06de)) (q (w 0x12c404685db0de1 0x96c12f82cb045e 0x22fc60f80d70c56 0x57c58f81b50a3a) (w 0x17b4459807d006a 0x33405f810f0a1e 0x2e5203ec0170032 0x41c6958175117e))) (q (q (w 0x5c25c807d0103 0x33400c80470032 0x1e400c80170102 0x1a200cc017019a) (w 0x3a3475f851d018e 0x5c40138083016a 0x137c3d1404782de 0x26c461845500f3)) (q (w 0xd40af80b91b1a 0x370412e81f90292 0x22407680b104fa 0x1f60b78171004e) (w 0x1a340c480950d8d 0x5c4013807d0f4e 0x31c212407d82de 0x11c00b80b100fa)))) (q (q (q (w 0x12240a7407d8032 0x2360308e8d1d7e 0x1f408080230ba5 0x6600c808d02de) (w 0x143c44082051041 0x5c00c8ad503c2 0x24c25c81968047 0x13c3cd407d82ba)) (q (w 0xcc053850f040a 0x1afc080890a809f 0x1e94186865b0dba 0x50c027878f0f52) (w 0x5c657833900fa 0x172027c0230032 0xfdc24f80c507f6 0x1d0422a84530946))) (q (q (w 0x1a340248bd30322 0x1ed439787a70f9e 0x64027808b0f32 0x12601180170102) (w 0x2e942448c1f01c9 0x93c02b404f896a 0x2fc01988b3009e 0x49c00b802d0c1a)) (q (w 0x8c025807b1742 0x8e00c804900c2 0x49c01183ab0f4d 0x230a011c04900c2) (w 0x57c05c8ce700f2 0x7e40da8149006a 0x9f412e8dc104be 0x11546b98ba501f6)))))))) (q (q (q (q (q (q (q (w 0x5bc0768019002e 0x11c05881710112 0x6456a8023011a 0x11c428f80448033) (w 0x8c0468019005b 0x5c0d785f88033 0xd46e78c8a8047 0x68c38d87110d0a)) (q (w 0x3c403481a50342 0x15d426e4045802e 0x2fa41a688490c36 0x12643684e5080e) (w 0x2cc1b78d8b0015 0x12400080fd0672 0x4c0b8806300b2 0x13e4727839f0106))) (q (q (w 0x1b12005c51d0282 0x9ec35e86c31b9e 0xad2024c05f024a 0x2c36d86af082a) (w 0x7e40a48083025a 0x50427c8e4f0092 0x8d43d2400b8a3a 0x4c005878f10aa)) (q (w 0x1240fc81490106 0x50428e84f91c9e 0x2e00c8017008a 0x27cc253845f092d) (w 0x1b8c37580f7081a 0xad436786d50db6 0x1b92009c12d030e 0x11636a86e31b9e)))) (q (q (q (w 0x4b43ac80f30925 0x1e8a027ce51008a 0x4c3c787590152 0x8c02782a301d2) (w 0x31c76880d109f2 0x5c00580090186 0x504034400b8032 0xbc0344013806a)) (q (w 0x77458f402f8292 0x373c3e3404f8106 0x5f41e2811911de 0x20c0278821080a) (w 0x4c27c8ed1005e 0x2c00c85a3002e 0x31c00582cc805f 0x122403b400b805e))) (q (q (w 0x5ba017c003015e 0x13e400c8023031a 0x20c017800b01a2 0xc00b80d1013e) (w 0x1762017c00b000a 0x397422d8ba513fe 0x34ac24480ed06d6 0x5240fc842d0d7e)) (q (w 0x1400c8017006a 0xbc3ac878f0016 0x2b3c66380ae80af 0x20c6e787a31c9e) (w 0x15c27c87a5013e 0x14017878f0eb2 0x6400b800b0006 0x2e31484b6800b))))) (q (q (q (q (w 0x17f42e68d25053d 0x4dc2a48a2108b6 0x15e0b187a8805f 0xbc1e9805d8f1e) (w 0xec00b81350226 0x59c11e89e4805f 0x350c361405f82c2 0x15c72880e1082a)) (q (w 0x394465d840700be 0x4bc0ba82a30112 0xbc00181071a56 0xbe00b80830076) (w 0x5c026ce4f0099 0x14068802f09f2 0x32e40b740578032 0x17202bc00500ae))) (q (q (w 0xa46bf8acf0016 0x15c0838d2b02ea 0x1406884f9005e 0x3a2002c019002e) (w 0x1a8a005c0171552 0xe9c40881c31716 0x66c65186770316 0x49c09480150e36)) (q (w 0x5603d80610096 0x10a017c035006d 0x49c00c802f0056 0x39d2015c00500c2) (w 0x10e19c813f00ce 0x1c416684891bc2 0x35da02bce050106 0x15c039806f0912)))) (q (q (q (w 0x49c00b80231c0a 0x1400a807b00c2 0x15e01584f90032 0x1d5c37981570ec1) (w 0xf541d7405d8eb2 0xdbc17d8a6104aa 0x3adc231845d0086 0x64c02284890092)) (q (w 0x1c40418183025a 0x14c1378ed100ba 0xac02b826f0306 0x49c00c8017002a) (w 0x56002807b00c2 0x26401c82970175 0x39420384d91d6e 0x89400389ab010e))) (q (q (w 0x2cc40a8808302c2 0x53c24d84a104de 0x6400b801501a2 0x14030804b024e) (w 0x2e8404a85d2800b 0x23c62185d8800f 0x65c05880c70022 0x2aa404281f91396)) (q (w 0xd401784fb07ce 0x5c40138089002e 0x522008c00502de 0x3ec034801580c6) (w 0x11c0278023015e 0x13e40b780270032 0x5c00281710022 0x11c428f80068033)))))) (q (q (q (q (q (w 0x5bc0b880270032 0x36442614007800a 0x373c06d401997c2 0x14740c080c70bb2) (w 0x22407680b10032 0xb40b78171004e 0x4405c800708aa 0x1400b816f01da)) (q (w 0x1da002c005011a 0x27a001c003013a 0x3b402d4007802a 0x212008c00502de) (w 0x256c0b7815d1396 0xd9407c4015800a 0x5bc0d18197034a 0x5ba00cc00512b6))) (q (q (w 0x11144bc40238212 0x70422a845b092a 0xae24c839b0b1e 0x2c0158e6303e9) (w 0x2427c816f01da 0x1dc005c017000a 0x5c06880230012 0x28cc1868d7a8047)) (q (w 0xb65d080228057 0x7e40ba8a170125 0x6d412f825b0112 0x22fc31583391afe) (w 0xbe00b84f9009a 0x340c07381f90219 0xb84424834b093a 0x1f4201cc2cb0672)))) (q (q (q (w 0x45201ec79d007a 0xe424e850f0206 0x18ac019803d1092 0xce4ad88bf017e) (w 0x1084424827b01c5 0x6c03180928073 0xbb40188039019e 0x1baa018c95b01da)) (q (w 0x45404480390056 0x243c58f803102ea 0xe4173402b92b6 0x70407681150063) (w 0x33401780330056 0x8c27c802d12b6 0x11c400b800501a2 0xc00b40238046))) (q (q (w 0x98c00c40038046 0x3fc00980070106 0xfac0b880cb02de 0x1200cc017000a) (w 0x2b52011c0030556 0x2c7c0ad81210cb6 0x141c14c8c77109e 0x6b40008ed303ae)) (q (w 0x3f415182d50352 0x1646f083390126 0x20c27c80a300c6 0x5bc07f8013000e) (w 0x141f581710196 0x8c0018019002e 0x1b8c0bc87008003 0x5c14d80371886))))) (q (q (q (q (w 0x5405880190112 0x2aa401a808503f2 0x5c4013800512b6 0x972001c00102de) (w 0x1d2009c4ed04fa 0xde414b800d0272 0xc0088013085e 0x21429981f90082)) (q (w 0x22400b8035002a 0x144ad8aa90032 0xe0b78171004e 0x5bc013800b0a65) (w 0x2e001801902e2 0x2c2388b0d0039 0x144ad800309f2 0xe0b78171004e))) (q (q (w 0x2b4c002806b0e91 0x5c0b780270146 0x2e00081710006 0x1400582df001d) (w 0x5c01380a315a6 0x40b7800302e2 0x15dc00f85228017 0x24403f803d036a)) (q (w 0x2243f488bf04a6 0x1d2400d8508801b 0x24542258b1f0276 0xe2c006803b121e) (w 0x2b4c00581c108b2 0x16427c80ed000a 0xc0b780270146 0x4068801702e2)))) (q (q (q (w 0x3600282ab0017 0xe241d6858f00c9 0x101c27c88bf086a 0x13c036803e801f) (w 0x2564203800f05a6 0x3422a845b12da 0x2c1f580070106 0x1400b80a30012)) (q (w 0x5c4013808901da 0x13e4001800102de 0x12cc3ce400181a2 0x49c029849b0df2) (w 0x5fc408400380c2 0xb6400140078d46 0xe0688001000a 0x36c413d80730049))) (q (q (w 0x3440938005019a 0x1840018749002e 0x12cc4eb40038002 0x4a435188110256) (w 0x264a004c07b0096 0x403d804b1166 0x260008009020e 0x1e03d804b000d)) (q (w 0x2e0688001019a 0x3942006c1d515b9 0x41c17982a300a6 0x2c0068061024e) (w 0x400180cd0012 0x2e82001c0d109f2 0x1ec02582cd0a1a 0xc2004c0030002))))))) (q (q (q (w 0x2406680610e92 0xe00080170006 0x3fc4028021023d 0xd346b980248013) (w 0x2e6f083f506ce 0x474177847d10ad 0x5fc351400d8246 0x2efc004807b0096)) (q (w 0x12144bc84950942 0xc0008061024e 0x2606680d1000a 0x6c402a80530df1) (w 0x1c244800b00a2 0x1a005c061024e 0xa400640078912 0x154400380a30042))) (q (w 0x334004800b0202 0x1400b800301a2 0x80610096 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u107 := (R u43 Z2170 43)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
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
  have good : Claims4 f s2520326 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1037,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z289,(R u32 Z1196 32),Z2266,Z3639⟩,⟨(R u79 Z544 79),(R u32 (R u28 Z1401 28) 32),(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨(R u32 Z793 32),(R u98 Z1737 98),Z2775,Z4087⟩⟩,⟨⟨(R u65 Z115 65),Z1070,Z2031,Z3220⟩,⟨(R u79 Z343 79),(R Z1234 u96 96),Z2329,Z3817⟩,⟨(R (R Z614 u80 80) u92 92),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2643 u119 119),Z4002⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2805,Z4134⟩⟩,⟨⟨Z185,(R u82 Z1108 82),(R u34 Z2134 34),Z3327⟩,⟨(R Z405 u80 80),(R Z1286 u121 121),Z2367,Z3911⟩,⟨(R Z669 u109 109),(R u32 Z1504 32),Z2680,(R Z4022 u103 103)⟩,⟨Z938,Z1852,(R Z2911 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R u43 Z2227 43),Z3496⟩,⟨Z498,Z1341,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3933⟩,⟨Z722,(R Z1549 u96 96),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4045⟩,⟨(R u28 (R u18 Z972 18) 28),(R Z1929 u166 166),Z3004,(R u28 (R u18 Z972 18) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1044,Z2013,(R u127 Z3165 127)⟩,⟨Z300,(R u32 Z1202 32),(R Z2270 u107 107),Z3661⟩,⟨(R Z562 u107 107),(R u32 (R u28 Z1411 28) 32),(R u98 (R u82 Z2583 82) 98),Z3960⟩,⟨(R u32 Z797 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2781,Z4095⟩⟩,⟨⟨(R u65 Z126 65),Z1075,Z2054,(R Z3225 u128 128)⟩,⟨(R Z374 u136 136),(R u57 Z1242 57),(R u45 Z2333 45),Z3854⟩,⟨(R u45 Z625 45),Z1481,Z2647,Z4006⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2878,Z4139⟩⟩,⟨⟨Z194,(R u82 Z1115 82),(R u98 Z2158 98),Z3390⟩,⟨(R u1 Z423 1),(R u18 Z1297 18),Z2371,Z3916⟩,⟨(R Z692 u142 142),(R u32 Z1514 32),Z2691,Z4028⟩,⟨Z950,(R u45 Z1872 45),(R (R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61) u185 185),Z4158⟩⟩,⟨⟨(R u65 Z238 65),Z1167,(R u43 Z2231 43),Z3517⟩,⟨(R Z510 u66 66),Z1355,Z2463,Z3938⟩,⟨(R u79 Z768 79),(R u32 (R u28 Z1618 28) 32),Z2744,Z4051⟩,⟨(R u28 (R u18 Z985 18) 28),(R u98 Z1938 98),(R Z3015 u121 121),(R u28 (R u18 Z985 18) 28)⟩⟩⟩,⟨⟨⟨Z88,Z1052,Z2018,Z3196⟩,⟨Z319,Z1215,(R Z2274 u107 107),Z3773⟩,⟨(R u28 Z573 28),Z1447,Z2604,Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R u43 Z1763 43),Z2788,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1082 18),(R Z2058 u103 103),(R Z3229 u128 128)⟩,⟨Z386,(R u57 Z1254 57),(R u45 Z2338 45),Z3896⟩,⟨(R Z639 u15 15),(R Z1495 u95 95),Z2655,Z4010⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4143⟩⟩,⟨⟨(R u1 Z207 1),Z1126,(R u43 Z2179 43),Z3430⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R Z2377 u109 109),Z3921⟩,⟨Z703,Z1533,Z2699,Z4033⟩,⟨Z961,Z1905,(R u57 Z2968 57),Z4164⟩⟩,⟨⟨Z261,(R (R Z1181 u95 95) u119 119),Z2236,Z3582⟩,⟨(R u43 Z521 43),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2486 u80 80) u128 128),Z3943⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u34 (R u1 Z1663 1) 34),(R Z2750 u119 119),Z4058⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R u28 Z3086 28),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1063,Z2025,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R Z1229 u96 96),(R (R (R u45 (R Z2298 u41 41) 45) u47 47) u173 173),Z3799⟩,⟨Z595,Z1464,(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1769,Z2799,(R Z4110 u103 103)⟩⟩,⟨⟨Z173,(R u18 Z1089 18),Z2117,Z3318⟩,⟨(R Z401 u80 80),Z1267,Z2343,Z3902⟩,⟨Z650,Z1500,Z2671,Z4016⟩,⟨Z924,(R u98 Z1838 98),(R (R Z2906 u119 119) u128 128),Z4149⟩⟩,⟨⟨(R u65 Z221 65),Z1141,(R (R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59) u171 171),Z3489⟩,⟨Z486,(R u82 Z1331 82),Z2446,Z3926⟩,⟨(R Z718 u80 80),Z1545,Z2719,Z4041⟩,⟨Z966,(R u34 Z1916 34),Z2977,Z966⟩⟩,⟨⟨Z281,Z1189,Z2249,Z3632⟩,⟨(R Z533 u15 15),(R (R Z1393 u95 95) u123 123),Z2511,(R Z3949 u103 103)⟩,⟨(R u32 Z789 32),(R u34 Z1719 34),Z2756,Z4063⟩,⟨Z1023,Z1962,Z3111,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1038,(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R Z3123 u92 92) u128 128)⟩,⟨Z293,(R u32 Z1197 32),Z2267,Z3641⟩,⟨Z546,(R u28 Z1404 28),(R u34 (R u18 Z2560 18) 34),Z3956⟩,⟨(R u32 Z794 32),(R u98 Z1739 98),Z2776,Z4088⟩⟩,⟨⟨(R u65 Z117 65),Z1071,Z2051,Z3221⟩,⟨(R Z349 u103 103),Z1235,(R u45 Z2330 45),Z3823⟩,⟨(R (R Z616 u80 80) u92 92),Z1478,(R Z2644 u123 123),Z4003⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2859,Z4135⟩⟩,⟨⟨Z187,(R u82 Z1109 82),(R u98 Z2145 98),Z3328⟩,⟨Z406,Z1288,Z2368,Z3912⟩,⟨Z671,Z1506,Z2681,Z4025⟩,⟨Z941,(R u45 Z1854 45),(R u57 Z2921 57),Z4154⟩⟩,⟨⟨(R u65 Z232 65),Z1156,(R u43 Z2228 43),Z3498⟩,⟨Z501,(R u28 Z1343 28),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3934⟩,⟨(R Z723 u80 80),(R Z1550 u96 96),Z2731,Z4046⟩,⟨(R u18 Z974 18),(R u98 Z1932 98),Z3007,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1046,Z2014,(R (R Z3175 u109 109) u121 121)⟩,⟨Z307,Z1211,(R Z2271 u107 107),Z3725⟩,⟨Z565,(R u32 (R u28 Z1412 28) 32),(R u98 (R u82 Z2586 82) 98),Z3981⟩,⟨Z830,Z1746,Z2782,Z4099⟩⟩,⟨⟨(R u65 Z127 65),Z1076,Z2055,(R Z3226 u128 128)⟩,⟨(R Z377 u136 136),Z1247,(R u45 Z2335 45),Z3866⟩,⟨(R u45 Z628 45),Z1490,Z2652,Z4007⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4140⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1119 82),(R u98 Z2160 98),Z3422⟩,⟨(R u65 Z434 65),(R u28 (R u18 Z1299 18) 28),Z2374,Z3917⟩,⟨(R Z694 u142 142),(R u32 Z1515 32),Z2693,Z4029⟩,⟨Z951,Z1875,(R (R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61) u185 185),Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1177 u95 95) u119 119),(R u43 Z2232 43),Z3521⟩,⟨(R Z511 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2482 u128 128),Z3939⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u32 Z1620 32),(R Z2747 u119 119),(R Z4053 u103 103)⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R Z3016 u121 121),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1053,Z2019,Z3197⟩,⟨(R Z321 u15 15),Z1218,Z2275,Z3774⟩,⟨(R u28 Z575 28),Z1452,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),(R u43 Z1764 43),Z2793,(R Z4107 u103 103)⟩⟩,⟨⟨Z139,(R u18 Z1083 18),(R Z2059 u103 103),(R u127 Z3255 127)⟩,⟨Z391,Z1256,(R u45 Z2339 45),Z3899⟩,⟨(R u79 Z645 79),(R Z1496 u95 95),Z2656,Z4013⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),Z2897,Z4144⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R (R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59) u171 171),Z3445⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),(R Z2380 u109 109),Z3922⟩,⟨Z704,Z1534,Z2700,Z4034⟩,⟨Z962,(R u34 Z1906 34),(R u57 Z2969 57),Z4167⟩⟩,⟨⟨(R Z268 u2 2),Z1182,Z2240,Z3586⟩,⟨(R u43 Z522 43),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z3944⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u34 (R u1 Z1666 1) 34),(R Z2752 u119 119),Z4059⟩,⟨(R u82 Z1009 82),(R u98 Z1949 98),(R u28 Z3087 28),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1064,Z2026,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z332,(R Z1230 u96 96),(R (R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61) u173 173),Z3800⟩,⟨Z606,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2624,(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1794 u97 97) u103 103) u107 107),Z2801,(R Z4112 u103 103)⟩⟩,⟨⟨Z175,(R u18 Z1094 18),(R u34 Z2128 34),Z3319⟩,⟨Z402,Z1273,Z2344,Z3904⟩,⟨Z652,(R u32 Z1501 32),Z2673,Z4017⟩,⟨Z934,(R u98 Z1839 98),(R (R Z2907 u119 119) u128 128),Z4150⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2223,Z3491⟩,⟨Z488,(R u82 Z1332 82),Z2448,(R Z3928 u103 103)⟩,⟨(R Z719 u80 80),Z1546,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4042⟩,⟨Z967,(R u34 Z1917 34),Z2978,Z967⟩⟩,⟨⟨Z282,(R u32 Z1190 32),Z2261,Z3633⟩,⟨(R u79 Z539 79),(R u32 (R u28 Z1395 28) 32),(R (R Z2538 u97 97) u121 121),Z3952⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),Z2757,Z4064⟩,⟨Z1025,Z1965,(R (R Z3118 u123 123) u128 128),Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1039,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u127 Z3152 127)⟩,⟨(R Z296 u66 66),(R u32 Z1199 32),Z2268,Z3642⟩,⟨(R u79 Z550 79),(R u32 (R u28 Z1406 28) 32),(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z795,(R u98 Z1740 98),Z2778,Z4091⟩⟩,⟨⟨(R u65 Z118 65),Z1072,Z2052,Z3222⟩,⟨Z353,Z1236,(R u45 Z2331 45),Z3847⟩,⟨(R (R Z617 u80 80) u92 92),Z1479,(R (R Z2645 u119 119) u123 123),Z4004⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2871,Z4136⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1113 82),(R u98 Z2154 98),Z3357⟩,⟨(R u1 Z417 1),(R u28 (R u18 Z1290 18) 28),Z2369,Z3913⟩,⟨Z674,Z1510,Z2682,Z4026⟩,⟨Z948,(R u45 Z1866 45),(R (R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61) u185 185),Z4156⟩⟩,⟨⟨(R u65 Z233 65),Z1158,(R u43 Z2229 43),Z3500⟩,⟨Z504,(R u28 Z1344 28),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3935⟩,⟨(R u79 Z763 79),(R Z1552 u96 96),Z2733,Z4048⟩,⟨(R u28 (R u18 Z981 18) 28),(R u98 Z1936 98),Z3010,(R u28 (R u18 Z981 18) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1048,Z2016,Z3177⟩,⟨Z310,Z1212,(R Z2272 u107 107),Z3756⟩,⟨(R u28 Z568 28),(R u32 (R u28 Z1413 28) 32),(R u98 (R u82 Z2587 82) 98),Z3982⟩,⟨(R u18 (R u1 Z833 1) 18),(R u43 Z1751 43),Z2783,Z4101⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1077 18),Z2056,(R Z3227 u128 128)⟩,⟨(R Z378 u136 136),(R u57 Z1248 57),(R u45 Z2336 45),Z3868⟩,⟨(R u45 Z637 45),Z1493,Z2653,Z4008⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4141⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),(R u98 Z2161 98),Z3424⟩,⟨(R u65 Z437 65),(R u28 (R u18 Z1302 18) 28),Z2375,Z3918⟩,⟨(R Z695 u142 142),(R u32 Z1516 32),Z2696,Z4030⟩,⟨Z952,(R (R (R Z1899 u97 97) u103 103) u109 109),Z2965,Z4161⟩⟩,⟨⟨Z244,(R (R Z1179 u95 95) u119 119),(R u43 Z2233 43),Z3525⟩,⟨Z512,Z1381,(R (R Z2484 u80 80) u128 128),Z3941⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 (R u28 Z1623 28) 32),(R Z2748 u119 119),Z4056⟩,⟨(R u82 Z999 82),(R u98 Z1943 98),Z3071,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1057,Z2020,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u79 Z328 79),Z1224,(R u45 Z2285 45),Z3794⟩,⟨(R u28 Z584 28),Z1453,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,Z2794,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1087 18),(R Z2060 u103 103),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z395,Z1262,Z2341,Z3900⟩,⟨(R u79 Z646 79),(R Z1497 u95 95),Z2664,Z4014⟩,⟨Z917,(R u98 Z1836 98),Z2898,Z4145⟩⟩,⟨⟨(R u1 Z212 1),Z1132,(R (R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59) u171 171),Z3449⟩,⟨(R u65 Z449 65),(R u82 Z1322 82),(R u127 (R u79 Z2418 79) 127),Z3923⟩,⟨Z706,Z1535,Z2706,Z4036⟩,⟨Z963,(R u34 Z1910 34),(R u57 Z2971 57),Z963⟩⟩,⟨⟨Z275,(R u32 Z1184 32),Z2241,Z3587⟩,⟨(R u43 Z528 43),(R (R Z1391 u92 92) u123 123),Z2488,Z3945⟩,⟨(R (R u79 Z776 79) u95 95),(R u34 (R u1 Z1669 1) 34),Z2753,Z4060⟩,⟨(R u82 Z1012 82),(R u98 Z1950 98),(R u28 Z3091 28),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1065,Z2028,Z3209⟩,⟨(R u79 Z334 79),(R Z1232 u96 96),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3813⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z3999⟩,⟨(R u18 Z890 18),Z1799,Z2802,(R Z4113 u103 103)⟩⟩,⟨⟨Z176,(R u82 Z1103 82),(R u34 Z2131 34),Z3321⟩,⟨(R Z403 u80 80),(R Z1283 u121 121),Z2345,(R Z3906 u103 103)⟩,⟨(R u79 Z656 79),(R u32 Z1502 32),Z2678,Z4018⟩,⟨Z935,(R u98 Z1840 98),(R (R Z2909 u119 119) u128 128),Z4151⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1153 u31 31) u55 55) u151 151),(R u43 Z2224 43),Z3493⟩,⟨Z491,(R u82 Z1334 82),Z2450,Z3931⟩,⟨(R Z720 u80 80),(R Z1547 u96 96),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4043⟩,⟨Z969,(R u34 Z1918 34),Z2991,Z969⟩⟩,⟨⟨Z287,(R u32 Z1191 32),Z2262,Z3635⟩,⟨Z541,(R u32 (R u28 Z1399 28) 32),(R (R Z2539 u97 97) u121 121),Z3953⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),Z2767,(R Z4079 u103 103)⟩,⟨Z1027,Z1971,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1043,Z2011,(R u127 Z3154 127)⟩,⟨(R Z298 u66 66),(R u32 Z1200 32),Z2269,Z3644⟩,⟨(R u79 Z555 79),(R u32 (R u28 Z1407 28) 32),(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨(R u32 Z796 32),(R u98 Z1742 98),Z2779,Z4093⟩⟩,⟨⟨(R u65 Z125 65),Z1074,Z2053,(R Z3224 u128 128)⟩,⟨Z369,(R u57 Z1239 57),(R u45 Z2332 45),Z3848⟩,⟨Z618,Z1480,(R (R Z2646 u119 119) u123 123),Z4005⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2875,Z4137⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1114 82),(R u98 Z2157 98),Z3375⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2370,Z3914⟩,⟨Z675,(R u32 Z1513 32),Z2690,Z4027⟩,⟨Z949,(R u45 Z1867 45),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),Z4157⟩⟩,⟨⟨(R u65 Z237 65),Z1161,(R u43 Z2230 43),Z3506⟩,⟨(R Z509 u66 66),(R u28 Z1349 28),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3936⟩,⟨(R u79 Z765 79),(R u32 (R u28 Z1617 28) 32),Z2735,Z4049⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R Z3013 u121 121),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1051,Z2017,Z3194⟩,⟨Z316,Z1214,(R Z2273 u107 107),Z3765⟩,⟨(R u28 Z571 28),(R u28 Z1418 28),Z2594,Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R u43 Z1754 43),Z2787,(R Z4105 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1081 18),Z2057,Z3228⟩,⟨Z383,(R u57 Z1251 57),(R u45 Z2337 45),Z3895⟩,⟨(R u45 Z638 45),(R Z1494 u95 95),Z2654,Z4009⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4142⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R u98 Z2163 98),Z3427⟩,⟨(R u65 Z440 65),(R u28 (R u18 Z1303 18) 28),(R Z2376 u109 109),Z3920⟩,⟨Z702,Z1532,Z2697,Z4032⟩,⟨Z960,(R (R (R Z1900 u97 97) u103 103) u109 109),(R u57 Z2966 57),Z4163⟩⟩,⟨⟨Z249,(R (R Z1180 u95 95) u119 119),Z2235,Z3561⟩,⟨(R u43 Z516 43),(R (R Z1388 u92 92) u95 95),(R (R Z2485 u80 80) u128 128),Z3942⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R Z2749 u119 119),Z4057⟩,⟨(R u82 Z1000 82),(R u98 Z1944 98),Z3085,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1058,Z2021,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z329,Z1227,(R (R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61) u173 173),Z3795⟩,⟨Z593,Z1455,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3989⟩,⟨(R u82 (R u65 Z862 65) 82),(R u43 Z1766 43),Z2795,(R Z4109 u103 103)⟩⟩,⟨⟨Z172,(R u18 Z1088 18),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3317⟩,⟨(R Z400 u80 80),Z1264,Z2342,Z3901⟩,⟨(R u79 Z647 79),(R Z1499 u95 95),Z2665,Z4015⟩,⟨Z922,(R u98 Z1837 98),Z2904,Z4146⟩⟩,⟨⟨(R u1 Z213 1),Z1135,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3488⟩,⟨Z455,(R u82 Z1323 82),Z2435,Z3924⟩,⟨Z716,Z1536,Z2710,(R Z4038 u103 103)⟩,⟨Z964,(R u34 Z1911 34),(R u57 Z2972 57),Z964⟩⟩,⟨⟨Z276,(R u32 Z1187 32),Z2242,Z3613⟩,⟨(R u43 Z532 43),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u57 Z2499 57),Z3947⟩,⟨Z788,(R u34 Z1716 34),Z2755,Z4061⟩,⟨(R Z1021 u92 92),Z1959,(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1069,Z2029,Z3211⟩,⟨(R u79 Z340 79),(R Z1233 u96 96),(R (R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61) u173 173),Z3816⟩,⟨(R Z613 u80 80),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2804,Z4133⟩⟩,⟨⟨Z184,(R u82 Z1107 82),(R u34 Z2132 34),Z3325⟩,⟨(R Z404 u80 80),(R Z1285 u121 121),Z2349,Z3909⟩,⟨(R u79 Z658 79),(R u32 Z1503 32),Z2679,Z4020⟩,⟨Z936,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z4152⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R u43 Z2226 43),Z3495⟩,⟨Z497,(R Z1337 u92 92),Z2453,Z3932⟩,⟨(R Z721 u80 80),(R Z1548 u96 96),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4044⟩,⟨Z970,(R u34 Z1922 34),Z3003,Z970⟩⟩,⟨⟨Z288,Z1192,Z2265,Z3637⟩,⟨(R u79 Z543 79),(R u32 (R u28 Z1400 28) 32),(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z792,(R u98 Z1736 98),Z2768,Z4085⟩,⟨Z1032,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R Z3120 u92 92) u123 123) u128 128),Z1032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
