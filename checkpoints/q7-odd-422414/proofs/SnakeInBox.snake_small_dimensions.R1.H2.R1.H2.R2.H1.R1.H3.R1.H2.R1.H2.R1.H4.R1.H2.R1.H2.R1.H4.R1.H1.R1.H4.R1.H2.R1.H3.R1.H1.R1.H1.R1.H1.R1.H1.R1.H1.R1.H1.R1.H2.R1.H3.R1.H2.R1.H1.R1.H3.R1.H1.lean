import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044899) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 101553310987325458780586000) (lf 66528306077753)) (node (node (lf 5301723147) (lf 16643981413) (lf 5301723147) (lf 5301723147)) (lf 135801968418983) (lf 53332287332377) (lf 3490073)) (node (lf 10330573028833030774792) (lf 35737953509409) (lf 63229100089443) (lf 3244369)) (node (lf 18143888220177) (lf 7181295691) (lf 13429720636300764741676) (lf 3424633))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 132506252353681) (lf 136904835801273)) (node (lf 82209907429036952849055752) (lf 66524279021593) (lf 6241738779) (lf 3326245)) (node (lf 3959644179) (lf 614467) (lf 1612345848116297798) (lf 3318163)) (node (lf 123708011454617) (lf 7315628109) (lf 13577312604388730732592) (lf 9663963152))) (node (node (node (lf 83572548509830) (lf 131953878499386) (lf 83572548509830) (lf 83572548509830)) (lf 63225878437907) (lf 7852433491) (lf 2023647)) (node (lf 3422773267) (lf 1414163272303001642) (lf 123709890863261) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 6912794631) (lf 66528037642343) (lf 3539303)) (node (lf 100617059360903) (lf 1504246261309063182) (lf 1666395641519816754) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 2007219) (lf 5973368903) (lf 3326211)) (node (lf 117108257235091) (lf 35738221912093) (lf 123710025212121) (lf 3195205)) (node (lf 157232310468622) (lf 7047159881) (lf 58830516477995) (lf 3441009)) (node (lf 58827831877675) (lf 62127843434573) (lf 136905641320661) (lf 113260167282716)))) (node (node (node (node (lf 9799024774) (lf 12483674170) (lf 9799024774) (lf 9799024774)) (lf 7315365933) (lf 123709085573321) (lf 13872528070710125199448)) (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 1107986675685277862) (lf 136904298930389) (lf 3522845)) (node (lf 119309428007061) (lf 11806492703664302850080) (lf 133606435250403) (lf 3473751)) (node (lf 53330676293661) (lf 129206509478091) (lf 15906726093) (lf 3219847))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 11216124826914660876304) (lf 1728595) (lf 1121531562716496056)) (node (lf 114910844559501) (lf 16711622839) (lf 190221686226970) (lf 3162411)) (node (lf 483355) (lf 11953940565911115726914) (lf 135805324288167) (lf 3490145)) (node (lf 1008911880453062800) (lf 13758980237) (lf 132507057856689) (lf 105562780467216))) (node (node (node (lf 2885787659) (lf 113262583201856) (lf 2885787659) (lf 2885787659)) (lf 12550856883) (lf 7852499029) (lf 8658034753)) (node (lf 12013707411) (lf 103916399648939) (lf 1008927826794610844) (lf 3440955)) (node (lf 103914386186389) (lf 127007083520135) (lf 66528037642313) (lf 3342697)) (node (lf 100067236438150) (lf 114912858300559) (lf 135806129692883) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 1548437) (lf 22951903302) (lf 3514795)) (node (lf 14295441557) (lf 12953559227) (lf 123710025179297) (lf 3342661)) (node (lf 19193348110) (lf 15638012103) (lf 1630361895557480490) (lf 3391859)) (node (lf 10994736873683535806474) (lf 44535523123217) (lf 16443662549) (lf 128653330300956)))) (node (node (node (node (lf 2617368583) (lf 15033811040) (lf 2617368583) (lf 2617368583)) (lf 96218744414351) (lf 123709085573265) (lf 13872528070709319761976)) (node (node (lf 113811198697611) (lf 133057014022256) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 123709622395033) (lf 3473695)) (node (lf 7969822190145161576596) (lf 106115288670369) (lf 827491) (lf 3391835)) (node (lf 88521223381137) (lf 1679437) (lf 70926084186217) (lf 3408255))) (node (node (node (lf 13745036271623) (lf 133053121708086) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607889) (lf 942163) (lf 16443482301)) (node (lf 7674566190327676371080) (lf 12953526425) (lf 6510321741) (lf 3211569)) (node (lf 85772310036618) (lf 14228750536) (lf 127008828350631) (lf 3260771)) (node (lf 417827) (lf 15906611405) (lf 132506990739632) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 128655746220096) (lf 2885902347) (lf 2885902347)) (lf 16308986035) (lf 14295916693) (lf 14167680478939081080896)) (node (lf 12013756563) (lf 846779546229620890) (lf 53332555800657) (lf 3277117)) (node (lf 103914654638221) (lf 126457663250566) (lf 132506789404873) (lf 3457387)) (node (lf 3825541159) (lf 122609439694991) (lf 1108019665061036210) (lf 131951596797976))) (node (node (node (lf 24740957921293) (lf 15033213024) (lf 24740957921293) (lf 24740957921293)) (lf 1499191) (lf 5973385241) (lf 3178761)) (node (lf 819738705199775878) (lf 12953559197) (lf 123709890896033) (lf 3342667)) (node (lf 4362346525) (lf 14027399305) (lf 129207851638955) (lf 3539315)) (node (lf 129205167022219) (lf 62128917192781) (lf 16712130803) (lf 1425443)))) (node (node (node (node (lf 9597689991) (lf 16107552880) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 132505178579089) (lf 136905775456441)) (node (lf 1187857) (lf 66524279136297) (lf 1117012018828214424) (lf 3195173)) (node (lf 1269787) (lf 106115489988768) (lf 1892455) (lf 3539291)) (node (lf 123705863938193) (lf 5167996941) (lf 70926084153425) (lf 3539327))) (node (node (node (lf 84122371432583) (lf 123157785346106) (lf 84122371432583) (lf 84122371432583)) (lf 131954281685136) (lf 14228807826) (lf 16376365244)) (node (lf 7674638256168252833928) (lf 1531963) (lf 12839366271999003951132) (lf 3326259)) (node (lf 1286173) (lf 6912811079) (lf 1044962122311188646) (lf 3408231)) (node (lf 56628540153895) (lf 44535523139599) (lf 64329148555347) (lf 136349106503696))) (node (node (node (lf 10403029131) (lf 13825065027) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 16443482325) (lf 3227907)) (node (lf 1220629) (lf 102816283967642) (lf 12986944727638820388896) (lf 3506497)) (node (lf 8117414157133615939732) (lf 7047028807) (lf 131957033582792) (lf 3309933)) (node (lf 7046832169) (lf 999913480378695822) (lf 2007157) (lf 11678220316))) (node (node (node (lf 112160656171146) (lf 133055940280416) (lf 112160656171146) (lf 112160656171146)) (lf 170428060852262) (lf 8120901705) (lf 3375377)) (node (lf 100065692762246) (lf 1581121) (lf 1013431976714698912) (lf 3457359)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 129207784521898) (lf 3309941)) (node (lf 128655344099466) (lf 53331750363153) (lf 16577880247) (lf 13825064995))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 123709085573325) (lf 66528305946681)) (node (node (lf 5301723143) (lf 128658296356966) (lf 5301723143) (lf 5301723143)) (lf 135801968418967) (lf 66526963769417) (lf 3522841)) (node (lf 88520954929301) (lf 11806492703664571351088) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 53328528777241) (lf 5302214667) (lf 13429734148748914294828) (lf 3449251))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 8265082710607389065360) (lf 1121531563521933528)) (node (lf 97316511015053) (lf 11511308769138242289688) (lf 5570650139) (lf 3211559)) (node (lf 221203) (lf 680003) (lf 1612345848116297766) (lf 3375457)) (node (lf 123708011454609) (lf 14027432139) (lf 13577380161132188794928) (lf 11678122000))) (node (node (node (lf 109960827576454) (lf 133053390143546) (lf 109960827576454) (lf 109960827576454)) (lf 11289668611578869858322) (lf 6241853525) (lf 2015454)) (node (lf 5570256915) (lf 1414163272303001626) (lf 15101304989) (lf 3211577)) (node (lf 85837127663781805736280076) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3228009)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 1666395641519685682) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 1548473) (lf 188022394601542) (lf 3350935)) (node (lf 10537312403) (lf 1423171021246398492) (lf 123710025212113) (lf 3227973)) (node (lf 19193397274) (lf 5973286921) (lf 1630362445917470794) (lf 3457393)) (node (lf 58826892337163) (lf 44535523155985) (lf 16712114419) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 12886327360) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 132505178595529) (lf 13872528070710125199416)) (node (node (lf 96216999387271) (lf 131957099724906) (lf 96216999387271) (lf 96216999387271)) (lf 1107986675685277846) (lf 123709622493337) (lf 3359007)) (node (lf 101715631349897) (lf 106115557171377) (lf 15705358563) (lf 3490135)) (node (lf 53328528744465) (lf 129206509461643) (lf 16175177933) (lf 3416479))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 696403) (lf 1121530463204868280)) (node (lf 114910844559497) (lf 106115288719513) (lf 190221015138330) (lf 3244331)) (node (lf 3959644179) (lf 1679561) (lf 128108608413863) (lf 3514795)) (node (lf 1008911880453030032) (lf 14832771277) (lf 132507057660081) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 123158187999296) (lf 1812062219) (lf 1812062219)) (lf 12282388627) (lf 14564368595) (lf 8657969249)) (node (lf 10403111059) (lf 103916399648923) (lf 15101321423) (lf 3473723)) (node (lf 103914386186381) (lf 127007486173319) (lf 66528037642281) (lf 3359083)) (node (lf 126455515504774) (lf 122609573945543) (lf 135805995344051) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2007229) (lf 1777753) (lf 3547567)) (node (lf 954848893111279762) (lf 12685107357) (lf 123710025113761) (lf 3211591)) (node (lf 1318945) (lf 13490512009) (lf 130307900334283) (lf 3424627)) (node (lf 102816082649227) (lf 62128917192783) (lf 16712114389) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 1425509) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 132505178595473) (lf 136905775554793)) (node (node (lf 113811198697607) (lf 136355548954736) (lf 113811198697607) (lf 113811198697607)) (lf 35737953558569) (lf 136904298930329) (lf 3490079)) (node (lf 7969822186296669536392) (lf 869298094524989600) (lf 860261) (lf 3440987)) (node (lf 106113677893785) (lf 5436448843) (lf 62129722695761) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (lf 105564995960976) (lf 679955) (lf 15906611389)) (node (lf 7674638247921714299016) (lf 16711688377) (lf 6510321693) (lf 3162419)) (node (lf 102265051635858) (lf 1630279) (lf 135805189808295) (lf 3309923)) (node (lf 811043) (lf 15906480269) (lf 132506990543024) (lf 128652524994576))) (node (node (node (lf 5033385995) (lf 131954281152576) (lf 5033385995) (lf 5033385995)) (lf 16308920467) (lf 14832836821) (lf 3162371)) (node (lf 14161240211) (lf 103366643826858) (lf 53332555800609) (lf 3350935)) (node (lf 121506572181645) (lf 1646665) (lf 136904835915977) (lf 3506539)) (node (lf 7046766631) (lf 999913480378728646) (lf 1108019665060905138) (lf 133051108442136))) (node (node (node (lf 86321394720907) (lf 126458870415456) (lf 86321394720907) (lf 86321394720907)) (lf 31339772796967) (lf 6510288969) (lf 3457291)) (node (lf 83573018345606) (lf 1581245) (lf 123709622460577) (lf 3359055)) (node (lf 6509830173) (lf 15638143177) (lf 129758144512202) (lf 3178869)) (node (lf 102266259726474) (lf 53331750395921) (lf 16712130791) (lf 12214255651)))) (node (node (node (node (lf 10134560903) (lf 16241770610) (lf 10134560903) (lf 10134560903)) (lf 96218677297294) (lf 132506252353737) (lf 136905641238745)) (node (lf 44533509398543) (lf 66524279136281) (lf 1117015867454455960) (lf 3227941)) (node (lf 3959660571) (lf 106115221553312) (lf 57731273482279) (lf 3178845)) (node (lf 123708011454621) (lf 6241787981) (lf 62129454063665) (lf 3309953))) (node (node (node (lf 110510650499207) (lf 12483076154) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 16242073746) (lf 15839494332)) (node (lf 1204243) (lf 33539064487979) (lf 15101305045) (lf 3408183)) (node (lf 51131384569883) (lf 6912860231) (lf 1108013067185733798) (lf 3424615)) (node (lf 56628540137479) (lf 44535523106831) (lf 64329148555315) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (lf 1515699) (lf 14832803989) (lf 3260675)) (node (lf 46731190542357) (lf 1548349) (lf 12987084341976316444704) (lf 3522881)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 136355080093896) (lf 3342701)) (node (lf 3825541129) (lf 999912930287337614) (lf 1675403390463279188) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 170427993702438) (lf 5973286937) (lf 3457297)) (node (lf 1253401) (lf 35738222010417) (lf 1013431976446263456) (lf 3490127)) (node (lf 4362346513) (lf 1663051) (lf 1941613) (lf 3342709)) (node (lf 3288703019) (lf 62127843385361) (lf 16577781943) (lf 15033172003))))) (node (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 132505178595533) (lf 70926621024345)) (node (node (lf 9961593089371192508422) (lf 131956831289446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 135801968320663) (lf 53332287234073) (lf 3391773)) (node (lf 101715631349911) (lf 11806492703664571351072) (lf 106994141352965631956762658) (lf 3408215)) (node (lf 35736342732817) (lf 7181262859) (lf 16175177963) (lf 3473785))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 62126769446953) (lf 8855378520966094717072) (lf 1121531563521933496)) (node (lf 88520417992841) (lf 12953526455) (lf 190221686292554) (lf 3260711)) (node (lf 3959644171) (lf 811075) (lf 1612345848116068390) (lf 3440993)) (node (lf 864779649611399312) (lf 14832738507) (lf 13577380161131920359472) (lf 100065222246416))) (node (node (node (lf 109961364447366) (lf 136351925076026) (lf 109961364447366) (lf 109961364447366)) (lf 11289920813158002606098) (lf 7852466261) (lf 8658034801)) (node (lf 5570453523) (lf 1414163272302936090) (lf 14832803997) (lf 3359035)) (node (lf 103914654638235) (lf 127007486189767) (lf 66527500755017) (lf 3260777)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 1666395090623021106) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 1515669) (lf 22951952466) (lf 3449251)) (node (lf 10537345173) (lf 12953559227) (lf 123710025212065) (lf 3260741)) (node (lf 157232310468622) (lf 14027399367) (lf 1630362445917470762) (lf 3482023)) (node (lf 58827831861259) (lf 53331750412361) (lf 16443662549) (lf 10469810204)))) (node (node (node (node (lf 1006706695) (lf 1425475) (lf 1006706695) (lf 1006706695)) (lf 97318524510351) (lf 114912858284177) (lf 13872528070710125068344)) (node (node (lf 113809185431687) (lf 133056611369066) (lf 113809185431687) (lf 113809185431687)) (lf 1107986675685179542) (lf 136903762026649) (lf 3408159)) (node (lf 6789122479188201341064) (lf 106115557171361) (lf 16242229475) (lf 3539287)) (node (lf 53330676293657) (lf 113263389532298) (lf 131957302051020) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 7718215763) (lf 16443613405)) (node (lf 114910844690577) (lf 136902151184567) (lf 1810525) (lf 3309867)) (node (lf 102814874558611) (lf 1745097) (lf 135805190037703) (lf 3539297)) (node (lf 319523) (lf 15906513101) (lf 132506789224625) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 12885729344) (lf 2885804043) (lf 2885804043)) (lf 16308953267) (lf 14832804051) (lf 8657969217)) (node (lf 12013723795) (lf 103916399583387) (lf 15034212558) (lf 3506491)) (node (lf 121506572230797) (lf 113263121064070) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 126456052375686) (lf 122609439695047) (lf 133605898215603) (lf 126454038577176))) (node (node (node (lf 1155085) (lf 133054732320846) (lf 1155085) (lf 1155085)) (lf 2007189) (lf 6510288981) (lf 3383707)) (node (lf 100615582834835) (lf 1548475) (lf 123709890961617) (lf 3342663)) (node (lf 2214830105) (lf 14564335817) (lf 130307900334251) (lf 3473779)) (node (lf 129205167055019) (lf 53331750412305) (lf 2040053) (lf 133051376877596)))) (node (node (node (node (lf 4765048839) (lf 15436464230) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 132506252353741) (lf 136905775554777)) (node (node (lf 783705509597364358) (lf 136355683172466) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737953558553) (lf 136903761928345) (lf 3522847)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 893029) (lf 3473755)) (node (lf 123705863938201) (lf 6241755211) (lf 62129722695729) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 105565599039546) (lf 40133852274697) (lf 40133852274697)) (lf 131954281685166) (lf 7718199315) (lf 16376496348)) (node (lf 7674638256168252850316) (lf 16711622809) (lf 6241820701) (lf 3277107)) (node (lf 102265051635850) (lf 5302198343) (lf 1108013067185963206) (lf 3342691)) (node (lf 1315106069726691362) (lf 1695823) (lf 132506722107568) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 133053792796736) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 16443449557) (lf 3187075)) (node (lf 14161436819) (lf 103366643826842) (lf 53332287299617) (lf 3375425)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 136905372803273) (lf 3178861)) (node (lf 3825606697) (lf 936862535504150670) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 128657893703776) (lf 112710479126669) (lf 112710479126669)) (lf 1396146674501828646) (lf 8120967257) (lf 3162383)) (node (lf 100065759912082) (lf 12953559197) (lf 1013431976714764496) (lf 3408207)) (node (lf 2214797329) (lf 14564270217) (lf 129758144512170) (lf 3228021)) (node (lf 128655344124075) (lf 62127843418129) (lf 16712130743) (lf 12482723875)))) (node (node (node (node (lf 11208302727) (lf 16644423800) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 123709085524113) (lf 136905641238713)) (node (lf 82209907429036952849072140) (lf 66524816023593) (lf 6241804363) (lf 3260709)) (node (lf 237595) (lf 869298094524989600) (lf 57731273252903) (lf 3244381)) (node (lf 106113677861009) (lf 7315529805) (lf 13577380161132188991568) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 126456320278586) (lf 110511187370119) (lf 110511187370119)) (lf 63225878470707) (lf 1744981) (lf 134156258083004)) (node (lf 1812111379) (lf 33539064487963) (lf 123709890928797) (lf 3424567)) (node (lf 51131384602653) (lf 5302181895) (lf 1108012517094375590) (lf 3457383)) (node (lf 10846928731713944436742) (lf 43435743043599) (lf 64329148424243) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (lf 1548467) (lf 16443416725) (lf 3285391)) (node (lf 86321931657363) (lf 35738222026797) (lf 12987084341976316379168) (lf 3547567)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 136355549880520) (lf 3285391)) (node (lf 7046897705) (lf 1712209) (lf 1675405039932047444) (lf 102265050841116))) (node (node (node (lf 1140973575) (lf 16107044965) (lf 1140973575) (lf 1140973575)) (lf 135802102669491) (lf 8120901657) (lf 3375385)) (node (lf 48932092911641) (lf 35738222010401) (lf 1013430876934635680) (lf 3539279)) (node (lf 6509830161) (lf 5302231115) (lf 62129722712141) (lf 3252619)) (node (lf 4094009387) (lf 62128917192721) (lf 1117028513516142774) (lf 15435874339))))) (node (node (node (node (node (lf 1204363) (lf 12215238710) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 114912858316945) (lf 66527500640313)) (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 828762948696850582) (lf 66526963769369) (lf 3490077)) (node (lf 119307817394327) (lf 11806492703664571285536) (lf 106994141370980030466244642) (lf 3424599)) (node (lf 53328528777233) (lf 99740291179273090748661770) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 62126769446929) (lf 8855446076609772716176) (lf 1121531563521802424)) (node (lf 97317584773263) (lf 12416639129) (lf 190221686292506) (lf 3309863)) (node (lf 221195) (lf 630857) (lf 1612345298024710182) (lf 3473761)) (node (lf 1008894837687255184) (lf 15906480331) (lf 132507057856721) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 12885450816) (lf 1138699) (lf 1138699)) (lf 11289920815357025861650) (lf 5973385237) (lf 8658034785)) (node (lf 10134659219) (lf 1414162721943142426) (lf 14832738461) (lf 3391803)) (node (lf 121506840682651) (lf 113812943986823) (lf 66527500754985) (lf 3309929)) (node (lf 127005875298439) (lf 122609573945547) (lf 135806129692899) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 2007225) (lf 22951952454) (lf 3482023)) (node (lf 117108525703317) (lf 106115557187741) (lf 123710025179345) (lf 3293509)) (node (lf 19193397262) (lf 14564270279) (lf 1630362445917274154) (lf 3506545)) (node (lf 10994520700901422022666) (lf 62127843434569) (lf 2007283) (lf 126454307012636)))) (node (node (node (node (lf 4764803079) (lf 13825851470) (lf 4764803079) (lf 4764803079)) (lf 97318524477583) (lf 132506252353743) (lf 13872496542763149099064)) (node (node (lf 113811198713999) (lf 136355146301546) (lf 113811198713999) (lf 113811198713999)) (lf 1107986125593821334) (lf 136904298930377) (lf 3440927)) (node (lf 7969714099905612644488) (lf 106115557105825) (lf 16242262243) (lf 3359067)) (node (lf 53330676293649) (lf 128656552321162) (lf 1974385) (lf 3383707))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 7718215763) (lf 16443613373)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 6510321749) (lf 3326251)) (node (lf 102814874558603) (lf 1745101) (lf 135805190037671) (lf 3162467)) (node (lf 352291) (lf 14027432077) (lf 132506990739664) (lf 9664503824))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 12550824083) (lf 16443416787) (lf 8657838145)) (node (lf 14161207443) (lf 102816351084699) (lf 1843297) (lf 3522875)) (node (lf 121506840682645) (lf 126457260597382) (lf 136905372803303) (lf 3441003)) (node (lf 3288670247) (lf 113813078204559) (lf 1108019665061036242) (lf 128653061865496))) (node (node (node (lf 15944059559947) (lf 136353267253326) (lf 15944059559947) (lf 15944059559947)) (lf 1098981675520901268) (lf 8120901717) (lf 3424519)) (node (lf 100615582834823) (lf 12685107357) (lf 123709890961569) (lf 3162443)) (node (lf 2214830097) (lf 15638077641) (lf 130307900137643) (lf 3506547)) (node (lf 129204361715851) (lf 62127843434513) (lf 2007253) (lf 136349911810076)))) (node (node (node (node (lf 9666409167489381498887) (lf 15704899690) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 96768768688270) (lf 123709085556881) (lf 136905775456473)) (node (lf 927820697673220230) (lf 66524816023607) (lf 1008925627771322520) (lf 3178789)) (node (lf 7969822190145161560200) (lf 106115490054304) (lf 958565) (lf 3490139)) (node (lf 106113677893777) (lf 7315497035) (lf 70926084186193) (lf 3506559))) (node (node (node (lf 9740205152083657170950) (lf 113262180548666) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 131953275027600) (lf 133604958691475) (lf 16376496316)) (node (lf 7674638256168252850312) (lf 136902151184537) (lf 6241755165) (lf 3309875)) (node (lf 102264984453258) (lf 56630151028807) (lf 1108013067185963174) (lf 3359079)) (node (lf 1368103) (lf 44535523139655) (lf 1990771) (lf 133050571571216))) (node (node (node (lf 80396297311661228071944203) (lf 136352327729216) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 133603213631667) (lf 14564368533) (lf 3195139)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 12987084341976316444752) (lf 3473729)) (node (lf 8117288054694580748428) (lf 5973286983) (lf 136355549880550) (lf 3244397)) (node (lf 3288670217) (lf 999913480378728590) (lf 1108019114164240562) (lf 10469269532))) (node (node (node (lf 112159850864778) (lf 131956428636256) (lf 112159850864778) (lf 112159850864778)) (lf 170428060852274) (lf 6510288921) (lf 3244303)) (node (lf 100065759912070) (lf 1548445) (lf 1013431976714764448) (lf 3440975)) (node (lf 4362346521) (lf 15638012041) (lf 129758144315562) (lf 3277173)) (node (lf 128654538793098) (lf 62128917192777) (lf 16577880295) (lf 12885426211)))) (node (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 132505178546321) (lf 136905641107641)) (node (lf 82209907429036952849072136) (lf 66524816023577) (lf 6241804315) (lf 3309861)) (node (lf 3959660571) (lf 581699) (lf 56631493189671) (lf 3277149)) (node (lf 123705863905425) (lf 5436448781) (lf 13577380161132188991536) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 128655343566906) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 6241820755) (lf 3129472)) (node (lf 3422724115) (lf 32439015923739) (lf 15101305037) (lf 3506487)) (node (lf 85837127537679366701088780) (lf 56630151012359) (lf 1908841) (lf 3506535)) (node (lf 10847144904496058220550) (lf 1504246261309063238) (lf 1666395641519816786) (lf 11678187544))) (node (node (node (lf 10403045515) (lf 16241279043) (lf 10403045515) (lf 10403045515)) (lf 1466517) (lf 9003002018649834406036) (lf 3293443)) (node (lf 10268876947) (lf 35738222026781) (lf 12987084341976047943712) (lf 3178821)) (node (lf 2214813711) (lf 5436416009) (lf 1925227) (lf 3375473)) (node (lf 1400875) (lf 53331750412365) (lf 16712114419) (lf 105563585773596))) (node (node (node (lf 5301739535) (lf 16241279077) (lf 5301739535) (lf 5301739535)) (lf 100617327796375) (lf 66526963769429) (lf 3424537)) (node (lf 10330573028833030774804) (lf 35738221944865) (lf 1859683) (lf 3211601)) (node (lf 6510092321) (lf 7181279307) (lf 62129722712109) (lf 3375481)) (node (lf 3020251149) (lf 101553901350691461298487368) (lf 2039929) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225e3d182271015 0x148244cc3eb077d 0x148a44dc31f064a 0xcc244ec1ad0366) (w 0xd941eb489f86da 0x225c2d248a187b6 0x22963c787369147 0x1b54345c78f0d15)) (q (w 0x21ea454c163114f 0x1b52455c8730a82 0x229c18348ad8f1e 0x22c60948162915f) (w 0x22d642288b382fe 0x23c45bc40707ad 0x1b6e33586da9173 0x1e0245dc11905a9))) (q (q (w 0x1e0c3b048bd8f06 0x4a441c48bf8f02 0x230e28485349183 0x1c963c087830e49) (w 0x150430448c589be 0x23263458722918f 0x19b6336878d0c7d 0x1e32465c78f0efd)) (q (w 0x233e39188cd8f1e 0x234e26f88d18c7e 0x231c29088a50efd 0x1e3c36248d58a82) (w 0x22141fe87b08d8b 0x1b9c390869e91af 0x1cf246cc329036a 0x237629388db8cce)))) (q (q (q (w 0x18fc466c8cd0efd 0xe8c44f48df918e 0x1d7a471c3d911c3 0x16943c688e58f1e) (w 0x103419848e78c7e 0x19ac34a4407880e 0x23ae3be875691d3 0x23b60da85810d36)) (q (w 0xca42c088eb0dc5 0x23be0f6821a91d7 0x23c607781c10519 0x1faa479c25705a5) (w 0x1e5c31f48f58966 0x18fc335879891ef 0x1faa47dc69511f3 0xccc1ec48fd85be))) (q (q (w 0x2406094816491ff 0x238c1ed490382fe 0x228e2a088a291c7 0x24160bf817b0f59) (w 0x22483c6070b49 0x1e1c359490984b2 0x9160da82450d2e 0x1ace1b4852b0ab5)) (q (w 0x242e2ce88e50e6d 0x59a45dc2db1175 0x1b1436a490d82f2 0x243e2c285ae8d8b) (w 0x14da488c77d0dc5 0x17d42a789138386 0x214c4058821109e 0x16142b9491590ae))))) (q (q (q (q (w 0xbd41778834922f 0x246e20784fa9233 0xb5248ec5550c45 0x1cac394491f85de) (w 0x1be236cc6d91243 0xf0c3ca89238eca 0x106c27d49258c7e 0x1f1432787c8924f)) (q (w 0x24ae39586fa9253 0x1372332c6650d79 0x1e3c38746bd9192 0x130c17a815c8e1f) (w 0x24be33486cc925b 0x1a34363c78b0d8d 0x24be49787169263 0x24ce41a864f1071))) (q (q (w 0xcc2496c19b1259 0x12fc25d89358812 0x18fa49bc4f709f6 0x100c27c49398f26) (w 0x12442458331097e 0x1b0249dc4cb126e 0x12ec19848f991f2 0x4ca49fc4bf127b)) (q (w 0xcc2099c135000e 0x19a435f41358806 0x250e34982791283 0x1a3c4a2c7830e0d) (w 0x1c0a4a4c467128f 0x25363bf894b8f1e 0x1bda4a7c6650d1d 0x70c1474951928a)))) (q (q (q (w 0x209c23a883292a7 0x255e4a5872292ab 0x1c0a334c6690d25 0xa5c43d4959915a) (w 0x1a624adc8271096 0x1b0e0da86c30f12 0x1ad24aec94902c1 0x197634e82470cba)) (q (w 0x1a824afc6df0651 0x190a331c1b50cc6 0x177c31346a18bf2 0x258e17482d492c3) (w 0x259616a806505a5 0x85236cc6d9060d 0x8b418a496783da 0x25ae36386ba92d3))) (q (q (w 0x17424b6c27b0586 0x14242ba496f8bbe 0x25ce265864292e3 0x1c144bac78b0e21) (w 0x25e62ef862292ef 0x193442b497b8be2 0x248c348497d8c8a 0x21ea4c0c3c312ff)) (q (w 0x215a4c1c6450c96 0x21ea4c2c84b0c8e 0x26164c2864f0c92 0x261e41386471065) (w 0x59a4c4c8db0e11 0xa224c5c80f1302 0x25240b3498d84ba 0x26360e1898c931f)))))) (q (q (q (q (q (w 0x86a4c8c1c30a75 0x10c444349938386 0xc1c456878c932b 0xb7c3f348ad8c7e) (w 0xb7c4214997907a 0x7ac10d49998fda 0x267621888549337 0x21d24cfc5410a49)) (q (w 0x4743f149a18a02 0x26960f582169347 0xdbc2ad49a78122 0x1e5a4d4c5b30b62) (w 0x23ec0b347978e56 0x21dc32388929357 0x92416949ad9306 0xa2a4d8c2e5135f))) (q (q (w 0x16d24d9c0ed04aa 0x1d8a4dac36d06e6 0x11d440e49b78cce 0x102c2a883789373) (w 0xcb419784269377 0x1d2e3c7874a937b 0x1daa4dfc34b07b1 0x270e36489c18f06)) (q (w 0xf641ed83a3071d 0x271e3c586ba938b 0xf741ec49c98ed2 0x96c13182d49397) (w 0x273e3c38652939b 0x27460da80010d2e 0x1ce24e9c78b0ed1 0x43239cc7690f16)))) (q (q (q (w 0xdd402141498292 0x195432980008ed3 0x19561b2834e8ca7 0xf5a4eac02907b1) (w 0x86a32ac3db0caa 0xa5c3ea49d783f2 0x1b1416249d9852a 0x201c14b880a8d8b)) (q (w 0x2776205833093b7 0x15e2335c66b0d9d 0x15d2367c06500ce 0x239437949df8b0a) (w 0x199e33386d691cb 0x86a4f0c5d90c69 0x8624f1c1b703be 0x7b410b49e58056))) (q (q (w 0x199e333876293cf 0x18e24f4c23d1071 0x9d24f5c5d905b6 0x161431a496b92d6) (w 0x17cc2f8850c93db 0x17e42fd850c93df 0x27ce3b2875093e3 0x27d631d826b0c69)) (q (w 0x27de10d80270399 0x1d324fcc23d0585 0x176431b474d8f16 0x18e412e85d493f7) (w 0x27fe20583d893fb 0x18ea500c5ab0b19 0x281616d8a038af6 0x158c3b587830e9d))))) (q (q (q (q (w 0x15442d7476b8b7e 0x1bbe3c386ee940f 0x1842504c40f09e9 0xba431c4a0b8a7e) (w 0x283e2f58638941b 0x8742d14a1185d2 0x285614d88569427 0x1cea50bc3450a69)) (q (w 0x114c1984a198f06 0x183446586f29437 0x232e2ad85ae8de7 0xcc250ec4550661) (w 0x271c3884a1f891e 0x28862bb8850938f 0x188a511c2d51069 0x7bc10d4a258ab2))) (q (q (w 0x28a64f98566944f 0xf4a515c4090269 0x87418d4a2d881e 0xc6c1318318945f) (w 0x1d863b085a49463 0xca400089cf0dbd 0x273e20d83308dbf 0x13da519c4ff0ba1)) (q (w 0x126451ac4fb0756 0xb6251bc32b065e 0xdb427b4a3984ae 0x115431a4a3b89f2) (w 0x28fe1b3834c947b 0x137a36cc6d909b5 0x1cac3b34a4187fa 0x291622c85ce9487)))) (q (q (q (w 0x6d2523c5f112c1 0x232426d465d8cba 0x292e12b85d69493 0x1a32526c24b0515) (w 0x23343064a4f8f16 0x234426d4a518c7e 0x29564ba879094a7 0x9da52bc63f094a)) (q (w 0x10c411e84a7138e 0xdf41c186de938f 0xdbc1b2853a94b3 0x58c49882c494b7) (w 0x59a52ec11b1263 0x189a52fc277129e 0xafc2e24a6184c6 0x176430442bf8ad2))) (q (q (w 0x132c5164a638a7e 0x29962a785b4945b 0x255e233895709bd 0x1c42533c193062d) (w 0x29a64588a4f949e 0x12a2535c1290952 0x1a5438881690772 0x1e643c886dd0f16)) (q (w 0xca448887008773 0x10ac36f44018802 0x1e5431f47018866 0x1cf4536c7651223) (w 0x29be2f986248e7b 0x29c6248848b0661 0x874539c53f0b69 0x29d614f83090c22))))))) (q (q (q (q (q (q (w 0x273a50fc489143d 0x47425449cf882a 0x1d9438a4a778702 0x9ac16947518ea2) (w 0x232426f4a7984c2 0x29f608d816294f7 0x150424388c50c21 0x58c23b8948918b)) (q (w 0x1e740b787ba94ff 0x2d400c80449503 0x17c1eb4a838172 0x1b4c3784a8580ce) (w 0x2a1e00083870cc2 0x2a261c485890ae5 0x1672545ca430e51 0x173a2a1c54307ee))) (q (q (w 0x2a3e2848a8d8bd2 0x8ec2e94a918c82 0x2a5617983169527 0x1c2a47cc8f904ed) (w 0x2a5e13b89419282 0x122c0cf80e90221 0x2a6653686f881d3 0x96c2e94a9b878a)) (q (w 0x2a4a54fc267153b 0x1afc30682770bb2 0x1c2c3c7872b0efe 0xcec23e84670e06) (w 0xa6c54888150c82 0x58a549c8070f7e 0x2a7c0744aa191f6 0x9da074c0430c82)))) (q (q (q (w 0x2a7e0b1894f929e 0x174c08e81710476 0x39c22e880b0fb2 0x45408782910562) (w 0x1fc4d54aa38c82 0x5ac0cf87a3154b 0x3e424580e91546 0x2a4c4038007099a)) (q (w 0x96c31340e9901e 0x9da551c6411527 0x148429f86250522 0x1c2c39586bf0e7e) (w 0x201c3208aa788ce 0x2a8c235833b0476 0x17842e785d309fe 0x2062554c8150c82))) (q (q (w 0x2ab63228aab8b0a 0x203c554881d01d2 0x1ec1ea40e99522 0x20444ab898f07ba) (w 0x23a40b14aa98996 0x137c08e872d155f 0xf5403983dd0fb2 0x20440bc808900d6)) (q (w 0x29045554ab18996 0x5e455887a311a2 0x2a8c235848d0f7e 0x17842e785d30ada) (w 0x2ace26588110c82 0xf7420988c51031 0x20440bc808907aa 0x251c48648c58996))))) (q (q (q (q (w 0xf54380807b08ca 0x1e8c46983dd07e6 0x2aa419c8341118a 0x1fc4406829b02f2) (w 0x132c40880471026 0x1504521859c918b 0x104c26f88190e52 0x205404483d507ba)) (q (w 0x59a394c4cb1022 0x1ec521c465128e 0xf741f983d50e02 0x2ade16c8808956b) (w 0x1ca43d18ab511a5 0x203455483390682 0x11c2bd88130fe2 0x2ae62658811102a))) (q (q (w 0x39c1ea80ab0219 0x1f6404482b10636 0x5fc0b987a31016 0x1efc55c816b02fa) (w 0x2acc40e89b9118a 0x2ace2658811102a 0x2acc55cc64b1555 0x132c1a780f91022)) (q (w 0x2a44403800701d2 0x1efc0bc88d281d3 0x174c551846b091a 0x58a559c6410bc2) (w 0xbd418b4a7b94f6 0x1f6455ec2b11577 0x5fc0b98abf9016 0x23143df8a7b02d6)))) (q (q (q (w 0x2054559881d1372 0x2ae41ee84cb1022 0x132c1a7881107aa 0x17c08c8a91100e) (w 0x11ac55348c581d2 0x17842e9823b1546 0x2a9e40388150c82 0x13324a4c94902c5)) (q (w 0xe6c2544ac1899e 0x2b0e3808a59077e 0x11a404184790866 0x1c5c562c16908ce) (w 0x1cac34986fb0e16 0xcec553881d11ee 0x10f440987f1101a 0x15e427f8119008e))) (q (q (w 0x231440780e900ca 0x2a9a563ca91102a 0x2b1c556881d0676 0x15e427f88c5101e) (w 0x2a4440a80e900ca 0x23160f88a3881d3 0x2ad251cc3e509bd 0x1e8c553c3390682)) (q (w 0x2ac40bc8a7f14f6 0x2a8c235848d0f7e 0x17842e785d30ada 0x190440987f1101a) (w 0x132c4088815008e 0x2aa45538a7a9563 0x1fc440687290f46 0x2054023857b1026)))))) (q (q (q (q (q (w 0x2a9e09484cb1022 0x1efc40582ab1529 0x2aa60b5817902fe 0x2ac440e89b9154e) (w 0x202426588110252 0x287c2664aa7918a 0xcbc2f085d31546 0x2a441a78aa70c82)) (q (w 0x2abc3cc4ab181d2 0x2024557c63f0252 0x2b1e0b987d8956b 0x1c4438386f91589) (w 0x1e2c3c187650d2a 0x1e443c987950dba 0x207431f81290f32 0x2a9c407833b1562))) (q (q (w 0x1fc440688c51012 0xd3c023843d1026 0x23160748a91102a 0x12343df817914f5) (w 0x17842e98aa308d6 0x109a53dc1190c82 0xcbc2bd87290b0a 0x20744dc8aa90996)) (q (w 0xf5440883dd14f6 0x29fa394c05f0996 0x20443df8a7b82f2 0x174c5518a1f091a) (w 0x464320832f0bc2 0x29fe54888150676 0x95c2f4c5e90ba5 0x2aa655a8aa78c82)))) (q (q (q (w 0x1fc27e84210f45 0x119c0b4881908d6 0x1e0c39d85210a82 0x1cac3c986930e16) (w 0x4cc47b863f097a 0x5ac5608811154e 0xcec53f881d1552 0x15e427f8729101e)) (q (w 0xd3c462811900ca 0x3a60748a91102a 0x2a8c50f8ab91021 0x2ab440e85e10ba6) (w 0x190419780e90e53 0x23163c8863e81d3 0x3a453fc56b1519 0x1ec4d540e98c82))) (q (q (w 0x2acc1ee83d51523 0xcbc50f881102f2 0x174c551848d0f7e 0x1c2a553c6410bc2) (w 0x119c3cbc63f0f2e 0x203c558c33b1553 0xd3c2358aa71567 0x174c2848aa3102a)) (q (w 0x2a9e32085e10b9e 0x24242eb856d05b1 0xac454a4ab98c82 0x5fc3df880b158b) (w 0x2b2e0b581791593 0x2b362658811155e 0x20404184791585 0x1be40b4846708d2))))) (q (q (q (q (w 0x1d9434a87110e0e 0x1e5436e878b0f06 0x4a43cc87910f26 0x2b34407833b0c7e) (w 0x1fc44068ab91012 0x2405d843d1026 0x17a2383c815103a 0x24320870701a2)) (q (w 0x7ca2f4caa701d2 0x175c2bc87079212 0xcbc39447118c82 0x14242f487298c82) (w 0x29fa074c0e90e22 0x1f62074c0e90c82 0x1c4625985e985de 0x234426d87918c72))) (q (q (w 0x20443df8179156a 0x11ac50f848d08a6 0xcbc2f085d31546 0x9342e94a7f8c82) (w 0x1e4625687909547 0xac4553c2e714cd 0x5cc3df880b0fb2 0x1e44529817902fe)) (q (w 0x26e456688090bca 0xca255cc4cb1022 0xbd453346e98dd2 0x13f425e807894cf) (w 0x1e8c0cf80390162 0xf141ee807b00fe 0x10cc3df8a59077e 0x11a4235847908fa)))) (q (q (q (w 0x1cac37d870b08ce 0xcec560881111ee 0x29fc40e8ab9101e 0xcbc40987f1101a) (w 0x3a40058003087a 0x19045478729102a 0x1ca639e852081d3 0x190a39ec8190a82)) (q (w 0xf7427a4a7f81d2 0x24ea547c75f0b3a 0x242c2904ab98342 0x2b062f886429217) (w 0x2b02561c5a70c45 0x1843834acd81d2 0x2ad2383c5cb0af2 0x2540be805f05b2))) (q (q (w 0x127c26b40958f46 0x1c24393816908ca 0x16743b187650d22 0x25420988190a82) (w 0xf7403d88150af6 0x29fc38385d50ada 0xf4c1ed89b90bca 0x2b3440e80e9069e)) (q (w 0x1c1e5368762812b 0x20642a087278b3a 0x207404a8811145a 0xd3c1e983dd159a) (w 0x25640a80e90af6 0x29b62a083eb1215 0x5a255ac72b0e15 0x7c44844acf8106)))))))) (q (q (q (q (q (q (q (w 0xcec4dc8aa895a3 0x2b560cf84fa95a7 0x16741ee83ef0f46 0x148439b878f0ebe) (w 0x18e256bc46b0a82 0x175456cc93f04ba 0x205404a8ab295b7 0x1e8c03f898a95bb)) (q (w 0x13d40b5819f07ba 0x2b5a4c5c80f09ee 0x15ec40c8adb09fe 0x19ac3cc4ad781d2) (w 0x2b8631f82c715bf 0x11a4041843314b1 0x1bec3858169077e 0x23dc1dc872b0d26))) (q (q (w 0x1fc4406811d0c7e 0x12f43ec833b1026 0x1efc1dcc98b095a 0x2b74235847908fa) (w 0x2b3440e8ad31022 0x10f404a880f0676 0x167204ac81501d2 0x20642a088c7117e)) (q (w 0xe2c5594693902a 0x1e8c0ce831a8df7 0xff410e829113b6 0x1dfc2ce859f0c22) (w 0x20642a0866d0ebe 0x20542bd849b0b0a 0x20442f8881d0bf2 0x13145638a528937)))) (q (q (q (w 0x32422f88bf895a 0x126c2ea86fb0012 0x29fc2f288151022 0x1b02064c0950ad6) (w 0xa6c47c449b8dba 0x1e3c2458a8e8d83 0x18fc360878d0f7e 0x161440c8541100e)) (q (w 0x20542bd80c9127e 0x8ec2f8881d0bf2 0x3a453f85e50baa 0x1f62064c0950ad6) (w 0x2b6440846fb823a 0x17942ea80c91372 0x29fc2f880950ad6 0x3264c587be812b))) (q (q (w 0x262e1eb802507a5 0x189a547c8d109ad 0xccc4854ac7855e 0xf74213808d07b6) (w 0x29b2485c5411316 0x2064485880f0676 0x262c407490b9022 0x20641f5869294db)) (q (w 0x167454584d68d27 0xf741f58a6c959b 0x15e40f98791159a 0x2064485854109fe) (w 0x204400188150af6 0x20742f289b90b0a 0x3a404a8a7f0be2 0x2aa2485c811065e))))) (q (q (q (q (w 0x27f2536c3d90666 0x22cc4054acd895a 0x5ac36e83170d2a 0x97431f8a530f32) (w 0x2b34128880904b6 0x26e4485856b0baa 0x29fc2f285f11022 0x262c1ee87268d2b)) (q (w 0x2aa42a0833b101e 0x207440a857b1032 0x29fc07480950be2 0x2b36207898a9217) (w 0x25440a890b1566 0x2ada485c69501d2 0x1ec0b481190252 0x1cdc290833307b6))) (q (q (w 0x1d7c3b2878f0d22 0x262c1ee859d0ec6 0xcec56b4ab38a82 0x172c2b68ab3101e) (w 0x15ec40c8adb09fe 0x3a404a85e5102a 0x242c23e87bf0d2a 0x2ace53f85f1103a)) (q (w 0xee255bc1a1062d 0x2acc566880f0676 0x11ac23e84790f7e 0x207440a843d1216) (w 0x29fc07480950be2 0x15ac56d40958d2a 0x2562f28695012a 0x326235847d0191)))) (q (q (q (w 0x25604a85f714fd 0x28943258a1f1021 0x173c28485851032 0x2ab440e85f10bc2) (w 0xd3a04ac32f012a 0xa32074c3d31316 0xf521dcc02b0052 0x2b440f94695869e)) (q (w 0x9c0e5490b80c2 0xcc20e5c2890516 0x25604a8a7f8b12 0x13d2559c44f1449) (w 0x2aca566c3b1075a 0x1efa559c331143e 0x184444b829f033e 0x202c3af877f0b3e))) (q (q (w 0x1b9c390877895a7 0x18241f883290bb6 0x1d7c3bf85430b3a 0x26e433685410c96) (w 0x113c512881d0a87 0x1624198843d0896 0x16dc409880d0c96 0x206440a80950af6)) (q (w 0x2b662a0852095af 0x11a256dc19f0f45 0x2b8e2148add8f2e 0x132c407833b012a) (w 0x20543218ad71022 0x20742c48ab295cb 0x2b5c4088ae5155a 0x25142324ab3812a)))))) (q (q (q (q (q (w 0x2b963cb846295af 0xa2a559c5851565 0x298431c4ae7819e 0xcc4225844d15d3) (w 0xca2575c5890bbe 0x2bac04a46e38dc6 0x14dc015834c95db 0x14f2578c53515df)) (q (w 0x157429a4af38696 0x202409482c495eb 0xd2c2bc8ad103be 0xf3616d8509079a) (w 0x2bc41f5853f0b39 0x174431c83cd101e 0x1b3453f844f089a 0x1c2c3c7872b0ebe))) (q (q (w 0x190c4dc84630e06 0x206404a84290af6 0x14245768af50666 0x157457843cd9566) (w 0x2bb432184cb0e17 0xf344088ab30a12 0x29fe2a78622879b 0x20721e6c5850799)) (q (w 0x2541e68aad15d6 0x204c4068542879b 0x207440c8aad0af6 0x6843df4543902a) (w 0x2ace40389db0536 0x202c184819f112d 0x184423e87bf0342 0x1d9436b87851566)))) (q (q (q (w 0x5ac1ee859d0ec6 0x150c40884f709ea 0xcc421e844b089a 0x16dc40c85410b12) (w 0x205404a86410af6 0x207455685f90bee 0x2562c283cd0be2 0x15da1e6c5df0c69)) (q (w 0x24fc1e6454386f6 0x3a236bc64b1022 0xcc451587638712 0x1e3c38184668f0b) (w 0xcec381c4d70e46 0x178c5514ad187d6 0x2bae27f85209547 0x1a52576c1290951))) (q (q (w 0x7cc407800300c2 0x15dc40882c915a2 0xe941d584bf08d6 0x18dc2e98a25095a) (w 0x25436b85df079a 0x2bde40c8331102a 0x184257cc6e70651 0x173a466c63f119a)) (q (w 0x14842ec8afb89fe 0x1e0c3bf873b118e 0x19143c687930f1e 0x81c3b0473b8a82) (w 0x1d543c085810f06 0x17643c386090d26 0x13fc28385cf0e5e 0x16dc40987f1101a))))) (q (q (q (q (w 0x20542a086450abe 0x18d22c0c81907d6 0x1c8c26b8693895a 0x235439b85d90f1e) (w 0x20542a086450a42 0x278239bc81907d6 0x135c4638761895a 0x1e4e32287230efe)) (q (w 0x203c19d85810e6d 0x235610388ea8b03 0x242a475c9db0609 0xf543d185d3011a) (w 0x231c1ee83fd0bb2 0x1e3c199877f0f26 0x15dc322878d0e76 0x160432283890c7e))) (q (q (w 0x20641c888151372 0x1cec31f4581903a 0x141c394473b8c8a 0xca437387210e66) (w 0xcec39d847908de 0x160440884cb101e 0x16dc40987f1101a 0x150432283910abe)) (q (w 0x190c40a8819103a 0x160604a833115ee 0x148429381d30a99 0x1b9e12e863683a7) (w 0xc5a394c5df0ba6 0x254394473b89d2 0x4742f488088e53 0x191c38145e98252)))) (q (q (q (w 0x63c4ab47038676 0x1f6431d82f51016 0x26e419d87030966 0x203c40887a30c8e) (w 0x10144e783ab0832 0x1ca440e88cb07ba 0x16041988815012a 0x1d9434881648b03)) (q (w 0x1fc1e187298df2 0x202c11887a28f27 0x1c5a485c17f02fa 0x2b7c31f47178e56) (w 0x174c04a86e695bf 0x2062373c5810bc2 0x1cf440a4af791be 0x2bde57b88148e7b))) (q (q (w 0x1e3c0d0875f1145 0x18fc23e878d0f7e 0x104440c881515ee 0x202a3c6c3dd1412) (w 0x39c22f478f91d6 0x15cc034838c81cf 0x2b7c16148a38aea 0x2b7e25d863491d7)) (q (w 0x191c4088af78bca 0x1be403f83c295fb 0x10843b283dd0f46 0x18fc39e87951196) (w 0x1cda37cc81d15fa 0x205419d85cf09fe 0x1c0e34987028e6f 0xf744d4890b12ad))))))) (q (q (q (q (q (q (w 0x20444dc87371196 0x2054407833b0df2 0x173c27f881d15fa 0x1cde45f86348df3) (w 0x132c40889b915fa 0x1b9c40e86430df2 0x2492373c0950b02 0x179437346f980fe)) (q (w 0x233c26e45818b02 0x13fc39e46e78c7e 0x1be619d86f88e7b 0x1e5631f8a55094d) (w 0x22fe27c845309f5 0x25456f48cf8c82 0x20444dc87369217 0x2542c085f11216))) (q (q (w 0xe9439e85728e6f 0x2054407833b0192 0x242e55888148e7b 0x242a492c93f0c69) (w 0x232a4abc80f0e7a 0x1e144ab8a55939e 0x17c440e8641012a 0x255e39b83310b02)) (q (w 0xe2407483ab0c69 0x20643498ad1101e 0x1c0c4074ad1902a 0x2b4446583dd080a) (w 0xcc44ab88111372 0x190440a80950e6e 0x1c0e2c085f1103a 0x203c39bc33b077d)))) (q (q (q (w 0x1e043c186f70f1a 0x13dc1ee8ab30c16 0x176422a845909ea 0x1e3640a88190a82) (w 0xcc43c2873d11bd 0x190440a88190f1a 0x17642f8881d0bf2 0x1c0c2e3857306f6)) (q (w 0xefa39ec581012a 0xcec55980c90de6 0x115422c880f09ee 0x232c1ee89cf081e) (w 0x17e432088150e7a 0xdec2ec85f1103a 0x25438185c70ae6 0xcec44c40c98b02))) (q (q (w 0x1cf62f283308de7 0x1bdc379880f0712 0x176446387810f06 0xe8c39e46f386f6) (w 0x26e437988191196 0x171c2b980c91022 0x207440a80950e06 0x2042064c5810be2)) (q (w 0x191c57e881914aa 0x17c440e80c90c8a 0x7ca064c0950b02 0x132c50445818592) (w 0x26e429f86088de7 0x190a381c81d15e2 0x17dc546473d8bee 0x18ea3c0c0c90a12))))) (q (q (q (q (w 0x17dc2eb80690b02 0x1e0419883a512e2 0x32404a85090ae6 0x16062a785ae8193) (w 0x148a3c0c5df1039 0x1fc0b24785836e 0xa224abc11d0f1b 0x2022504c28b004e)) (q (w 0x191440e4a55858a 0x1fc3d146d78dae 0x26462fd899095a3 0x29fa525c5f91495) (w 0x6bc0f44a7f8be6 0x231e32288c683d3 0xe1a2edc5170bb5 0x144c2a643878642))) (q (q (w 0x177628b85dc8a9b 0x90a123c1b1048d 0x6b40de42438362 0x145628a8582837b) (w 0x6fa0f3c1af03cd 0xc7c1a141bf835a 0x14160d985048687 0x141a281c1b30a05)) (q (w 0xd144dd45078366 0x24de26589368b07 0x9124ddc64b1481 0xc2c4c642458362) (w 0x26361908a868617 0x1b62520c32114b1 0xc8c38046d98c9e 0x197e32f80008e03)))) (q (q (q (w 0x2330c6610001 0x196400046578cae 0x632d80008cb3 0x15a00bc66f002d) (w 0x1a5c0da40578ce6 0x19be34c81b48cb7 0x6d2339c69b0369 0x1a7c0da46978d3a)) (q (w 0x1a663708328836b 0x18fa194c6e50651 0x1e6c328463f8f32 0x1a163c586848ca3) (w 0x5a33fc7830cfd 0x1d9433d40178f06 0x15e3b280568cf7 0x1a1a340c72b0d01))) (q (q (w 0x1b7434146878e56 0x1a2636e86888d07 0x19d234dc7870e5d 0x1e1c35446758f0e) (w 0x195e3c486568d3b 0x1a62337c7890cdd 0x1df43a146998f12 0x1aa63be87748d3f)) (q (w 0x19ca32cc77d0cb1 0x1df437146738efa 0x1b863ae87308dbb 0x1d12352c75d0d49) (w 0x1d7400046e38eba 0x1a5e3ae86968003 0x197a194c75d0651 0x1c8457c465f8e42)))))) (q (q (q (q (q (w 0x1abe36986ae8dcb 0x198235cc6d30d71 0xc9428246618da6 0x140e19285028a0b) (w 0x1412283c3250a0d 0x144428145058a22 0x141e28885068a07 0xc2a369c3ad1401)) (q (w 0x5b452e430b8bf6 0x1cae4c485208e43 0x254198844f1249 0x11bc372472f8192) (w 0xccc1e9473188f2 0x1d164a284688e87 0x203c19d8ae30191 0x1d7640a86430996))) (q (q (w 0x236c29084ff12dd 0x16bc29f84690e12 0x1b5c40c84151196 0x203c06a833b0eba) (w 0x25432184cb0872 0xcbc40a80c90852 0x1724492472f8e5e 0x172606480950e5e)) (q (w 0x99c145472f8e7a 0xd342e8853d0392 0x10e400280cf01aa 0x1cbc265838d065e) (w 0x25c42fb857300d2 0x25406485c90a12 0x1cbe1c087368b93 0x15042ce857b1249)))) (q (q (q (w 0x1d764ba86f48e6f 0x203a3b2c6c70585 0xf7420787758e5e 0x1e0e17d860a8efb) (w 0xc1239bc7371031 0x100c3ba478785be 0x25d4462477587ba 0x1e2e1c08a568f13)) (q (w 0x24923ccc3b10b65 0x1e6e32288190b16 0x25c621c80d50ba1 0x232a4c4c29f0611) (w 0x151c46c4a018b16 0x1940fb45458a8a 0xb54032813094af 0x34c0fb82d894b3))) (q (q (w 0x19b436a4a5d800e 0x1c1e38385a2950f 0x1fc571ca4f02c9 0x1ade32f86b695f3) (w 0xeb420a86d71031 0x2bfe39881b495fb 0x205c1ee877d0e6d 0x1cde2f8881d0b92)) (q (w 0x1efc580c23b0d81 0x13d4225848b0baa 0x1d7c49185e50e6e 0x142c49e866d1222) (w 0x20742fc8807102a 0x172432183310be2 0x8ec21485d48e6f 0x25d41c082c30956))))) (q (q (q (q (w 0x1bf437a880f0cd6 0x1a323bec77d081e 0x17540b1823b0eca 0x233c27a816b0896) (w 0x20243ec811f0efa 0x18e416d82e905ea 0x202c40c893f0bca 0x205c39b86490c8a)) (q (w 0x20742e4850b102a 0x1cde19886430be2 0x1f643b2c11d02c5 0x5ac24c81950efb) (w 0x248c3ba84f909ea 0x24fc31f891111d2 0x1cdc19785f1102a 0x1dd62e488170c86))) (q (q (w 0x233e3228a011031 0x190c2f8881d15fa 0x291239bc7750e6e 0x113c2eb4775889a) (w 0x10a4546493d8ba2 0x119a522c33b15ba 0x204041870106b6 0x248c55a872f078a)) (q (w 0xe4456e891111ee 0x1fc44098a450662 0xcec1c086410a16 0x1cdc40a84cb101e) (w 0xb0a522c5c9102e 0x17a440484ab125e 0x202c31c82db05d2 0x2a4c40e4a8d8c92)))) (q (q (q (w 0x173c214844b151a 0x1dd449e823b0bca 0xe04320850b0662 0x205c39b84cb101e) (w 0x233a546ca450b92 0x1ca41e248cf8bfe 0x1f6403f811d1607 0x5ac0d1819b0f46)) (q (w 0x173c4678780960b 0x1cdc2e486410a16 0x1e065228a8d15fa 0x4a423489770955) (w 0x10e406a8a5d1012 0x2a3419787810852 0x132c40783810676 0x172440b88150e6e))) (q (q (w 0xf4c031838e8e6f 0x1cf439b478187b2 0x194c09581e6919f 0xe84372895f0d5a) (w 0x13419e83350402 0x158c2b484a50956 0x27cc38b83c1077e 0x204c48888f71246)) (q (w 0x29161c087f1101a 0x168a52ec58d15bd 0x2a361ee8411112e 0x1b7a583c5e114fd) (w 0xf02584c33d066a 0xf742108ad195a2 0x2c3623e8a749617 0x12ac2b1842915f5))))))))) (q (q (q (q (q (q (q (q (w 0x23144ba874d15f7 0x18e456f85e90af6 0x1cdc2fb893f0bca 0x132c40783810662) (w 0x2c3e2e48817119e 0x13e2588c1c70519 0x130420b8b138332 0x2c5e03081f6962b)) (q (w 0x91258cca870611 0xac418b424583aa 0x2c760db853a9637 0x1fc394c7290781) (w 0x2942590c5e9163f 0xfbc3944b238536 0x1d2c57d472980fe 0x18bc18286d50e1e))) (q (q (w 0x2b423a5c57b05b6 0x2362568c3dd082e 0x1524162843f03c2 0x202425484ab03ba) (w 0xba42f48a510c12 0x249431d85d905b6 0xe443f8880d1026 0x1b1c40e8381097e)) (q (w 0x19b43bf88c512ea 0x233c265880f161e 0x1c2a57dc5c9102e 0x1c2e2bd856309fe) (w 0x1cdc2fb846b15f6 0x203c462874d0702 0x172440b88cf0996 0x66c3be4afb9032)))) (q (q (q (w 0x298c2d7477d82d6 0x11ac57d858b124a 0x207425f877d09fa 0x2b44336877f0cd2) (w 0x205c1c088f71256 0x233c265880f0b92 0x15fc2b14afb961e 0x2bc437284ff036a)) (q (w 0xa7429f8549087e 0x294430484a90956 0x249431d85d90bd2 0x17dc3f8880d1026) (w 0xe0425f83910e6e 0x23143a68975103a 0x203c587866d0efe 0x172440b88cf0996))) (q (q (w 0x11ac3858afb1016 0x1d341c087370bee 0x205c265880f118a 0x1c2e40c85c9119e) (w 0x19a431d85e902c5 0x12fc38584fd02d6 0xe0447b892b15a2 0x132c40785c9102e)) (q (w 0x2b4a592cb0f119e 0x2bc4399853f0e62 0x15ec2b184ff0a0a 0x206438584fd164a) (w 0x14642db880d1026 0x12fc1c887370bee 0x23143a6866d103a 0xe0447b892b15a2))))) (q (q (q (q (w 0x132c40785c9102e 0x1c2e57d8b0f119e 0x1c2c2c585e71249 0x8ec519470b961e) (w 0x1b1c3a682c30ac6 0x1f640b681630d1a 0xb6c17482f51012 0xc1c10e8a829467)) (q (w 0x1ca434587a30daa 0x28cc405817702c6 0x17dc27e84930f7e 0x132c40783810e6e) (w 0xecc2bd85c9102e 0x18e42f482db075a 0x162c40c88cf0bbe 0x2c3c25f870b079a))) (q (q (w 0xc343a5880a9507 0x5ac27486270522 0xf3431c85e91506 0x203c1c0870b0bbe) (w 0x205c25f88cf0996 0x2c3c39b85f70b92 0x1c2e0ba8728861b 0x1d2e347847d15ad)) (q (w 0x2c1a541c2e90c75 0x5bc5904ad18912 0x13f41ee84210f46 0x28cc3df8a710342) (w 0x132c40783810bd2 0x15ec2fb8817119e 0x202c17a87d9124a 0x2974568881d0c92)))) (q (q (q (w 0x179425d86390b92 0x249639b830d0662 0xc3449285e70f35 0x124c0d084fc8f37) (w 0x18e42f48a330f7e 0x19342bd880b0bbe 0x2bf439b85f70dae 0xe0449f830d124a)) (q (w 0x205c46784cb101e 0x17263cd881d0b92 0x1b5e2a7858b0b5d 0x1e6c40e85c91032) (w 0xc344928afd0e6e 0x17260b78792861b 0x12923cdc4351481 0x25dc23248cf8eba))) (q (q (w 0x10c423e84a71467 0x2b4e08e879495a3 0x12f421887d9095a 0x2bee186881b0662) (w 0x2b4a57ec291062d 0x17cc3214b078862 0x2c9638b873e961f 0xe0419d8521094a)) (q (w 0x2ca65438304964f 0x58c595ca4f094d 0x2cbe0b5811d165b 0x18c001834f07b1) (w 0x3a4599c38f1663 0x11944ac8308966b 0x202c3df847d053e 0x6640cd8195112e)))))) (q (q (q (q (q (w 0x474550495982d6 0x1e5259cc16b166f 0x11740ac4b3b8862 0x17a408e86390fb2) (w 0x15ec509445d8232 0xba431d83191427 0xaac51785a2967b 0x8f42bb88070af6)) (q (w 0x202416282c303be 0x5b440587bf167a 0x118a09ec13d02e2 0x1c7436e8479066a) (w 0x2a8409e837d0972 0x25d455a84ab06f6 0x231447b875f0d8e 0xf7422e8b3b0cda))) (q (q (w 0x133c406881309fa 0x58209ec431087a 0x2cdc3ec4a2f928e 0x5ac4acc959167b) (w 0x190c265880f027a 0x206440e8afb0662 0x4f6186881b0862 0xccc59fcaf51029)) (q (w 0x10c45228add0a02 0x13f426583dd101e 0x2bec198843d09ee 0xc3428788171036) (w 0x10c44ac413d827a 0x207409e895982d6 0x4f640c830d1036 0x1efc218874b0ef9)))) (q (q (q (w 0x2814546474b8342 0x19b436a875f060e 0x2062546c411112e 0x13dc186881b12b2) (w 0x207457d813d0c82 0x18d42bd859c827b 0x2d06011800892b3 0x23dc5a1cab508c9)) (q (w 0x2d1e218846b168b 0x2d2e1868b499036 0x17642df413d827a 0x2d3e0b78aa0969b) (w 0xcc422e82f50fb2 0x2bec27e84210f46 0x11f40ba8a4296a3 0x1efc5a88b1a96a7))) (q (q (w 0x1bcc407807f16a6 0x13f421087a30862 0x2d46186881b15f6 0x5ec198845d1541) (w 0x10843d18b511016 0x4f440e8afb09fa 0x2d464e985be827b 0x228a09ecb4b0279)) (q (w 0x65459e4b4b8b0a 0x5ac23e87bf16ab 0x2d560b58b5496af 0x1dfc18289eb0c19) (w 0x2d66386894b0db6 0x11925adc5fb0c85 0x2d543df829f16b2 0x10c43a5880b16ae))))) (q (q (q (q (w 0x1fc0b34b5582d6 0x206c57d8b5496af 0x27cc3844b55861a 0xcec28084630ac6) (w 0x4f25aec4310702 0x257209ec81d16aa 0x23fa4aec33b00fe 0x2cfa47fc46700f6)) (q (w 0x1e3259fc3330676 0x248c5854b5591f6 0x2d4a585c78d0d22 0x1e8a5afc7bf00fe) (w 0x2a82585c4211616 0x5d40b14b6182da 0x2d9627f8b3e96c7 0x14fc393c57b0e4d))) (q (q (w 0x27b431186351032 0x190427e83dd0bd6 0x4f42448afb09ee 0x11742554b678662) (w 0x205c1c088f70e2e 0x132c407843116ce 0x2bec186881b09ee 0x2d9e198813d0912)) (q (w 0x2ba25b4c2630c71 0x122457d8b6b8bd6 0x2b725b6c331027a 0x2dc619d8b6f8862) (w 0x203c5b685f3102a 0x2db6186881b027a 0x1bb633086ed0685 0x17ac5b9c58d0c69)))) (q (q (q (w 0x1df4546880a96eb 0x13d440c863f11d2 0x2bec5b684cb0de6 0x5ac198813d0912) (w 0x153c578413d96ce 0xc2433385a4951b 0x2bee19d85208ccf 0x24ac2df8b650785)) (q (w 0x278449c88f71382 0xeb420a87a300fe 0x24fc27e83dd082e 0x206c407813d0862) (w 0x255c3d14b65861a 0x225c4c487be92af 0x5ac0cd81951016 0x2d9e135863a9313))) (q (q (w 0x4f45b6c3ad13e9 0x6545af87a296ef 0x10c459ecb3d0332 0x206c40e880f16bf) (w 0x2d965b2816b061a 0x13d24c4c1991311 0x2d9432084bf16ee 0x8ec16a4b65827a)) (q (w 0x27043894b798232 0x2df629f85ae96f7 0x24e44a28b3f08c5 0xc342c4858b0a1e) (w 0xc3440d8431027a 0x2cfe09e84bf13ea 0x2cfc3208b6d09f1 0x11ac407813d097e))))))) (q (q (q (q (q (q (w 0x1343804b3f96ca 0x15a444c83c1067a 0x1fc44098381148a 0x24ac462874d07d6) (w 0xe942b94a4591ee 0x118c0958b0896ff 0x173c11d84290586 0xcc40f284ff127a)) (q (w 0x202416d85670ac6 0x1e4431c857b0b16 0x12b425884490d26 0x17643f8880d1026) (w 0x80428a47918702 0x13fc3ab85690ac6 0xf941ef85cf0dba 0x129426b84290856))) (q (q (w 0x25d43a689210f22 0x231447b866b128a 0x204c1c0863f1272 0x1e462ec858f101a) (w 0xbcc40581890db1 0xb6c2d987d9043a 0x18d431b83ab098e 0x1c4431d46d98b16)) (q (w 0xedc26b4711895a 0x25d44908463094a 0x24e446288f7128a 0x2e0e1f58a8e9703) (w 0x205c1c085010ac5 0x2e025c2c57b0b0a 0x131c1984b878862 0x1f6431d8b89898a)))) (q (q (q (w 0x12922f4c11d0bd2 0x1424214857306f6 0x114c51e4b8b8192 0x2e3615f84aa947b) (w 0xc125c7c1290955 0x10c42df4b91831a 0x207423a8b829727 0x2e5e13082d4972b)) (q (w 0x2e6617a82310631 0x60c40587a30fb2 0x2e6e0b5818d0316 0x2ad45cec43108c9) (w 0x26e45d0c8f7173f 0x2e9619588a29747 0x2e9e1b483650b5d 0x2ea62d9836f0b61))) (q (q (w 0x2e2a5d5c3091015 0x16d25c5c509174a 0x2e545554bad8462 0x2e5619e84669557) (w 0x1441f283df0e02 0x2484254856709ae 0x23dc4a289750e9a 0x205c1c08939118a)) (q (w 0x1fc4409857b1556 0x2052555c9b91702 0xcac4518ab10a12 0x10a440d83b50192) (w 0xcec2824baf9702 0x12c02883c50ad2 0x257c3998b950ca6 0x135c1f283df0dca))))) (q (q (q (q (w 0x1d3449589210952 0x231447b894512ea 0x2ebc40b83811272 0x2e04219842b1556) (w 0x2e8c3f8880d1026 0x230c40b4aab9372 0x2ebe28485729703 0x18225d8c21d1159)) (q (w 0x127444c4bb38bb6 0x29145c0489988c6 0x206c40a85f70a0a 0x203440986e50e66) (w 0x1ddc5d9853f0676 0x226419983350652 0x23dc4a288bd1256 0x12c440688131272))) (q (q (w 0x1e443814a45895e 0x141439986e506a6 0x205c1c0856309fe 0x2034409857b0b0a) (w 0x17dc25784b1076a 0x291440c88151036 0x20745d18aab1372 0x23143a68939117a)) (q (w 0x1e4617b863a8e07 0x12cc3ec84ad0e06 0x159c40b47039556 0x29525c0c57b0b0a) (w 0x2e0431d871105b6 0xf141f28701009a 0x127424f8b95077e 0x25143a6892b08c6)))) (q (q (q (w 0x24e446288f70cd6 0x2064381833b0c7e 0x20743f88813148a 0x2e8c55584b1095a) (w 0x179c2e847039372 0xe6c1ca83be948b 0x1dcc29f8bb294ab 0x14142fb869b0a6a)) (q (w 0x1dce27f88151036 0x202a555c1970631 0x6260b58189152a 0x23525c0c4290b9d) (w 0x23562ce85a50742 0xe542b14ba38a82 0x1a7c3ab4bb58742 0x1d5e31685ae8d3f))) (q (q (w 0x2ede29e83690a6d 0xb525dcc2e905ad 0x14825ddc5d30c62 0xe944514b7d96fa) (w 0xb5a5d7c509175e 0x58a5dec2d904ba 0xdcc48746bd8d7a 0x8ec13b4bbf86da)) (q (w 0x4bc16b4bc18936 0x2f164e784f89787 0x10c45c7c381171d 0x2f262358466978f) (w 0xdf41c18acf0e01 0x1e2a5e5c4a9094e 0x13a45b24bcd8862 0xcec2314b3f967e)))))) (q (q (q (q (q (w 0x230e2fb88c296cb 0xe0419d8817102a 0x1e8c03f83c10786 0xf7420e836f06ca) (w 0x2f462b685d4979f 0x2f4e18b8269022d 0x2dde51d8b7709f1 0x12b42618b070fb1)) (q (w 0x206c381881116ee 0x2f562c589f496ef 0x206c3818b5f1021 0x2d7e5bb816b103a) (w 0x243c45185510a19 0xdcc29a4b778b0a 0xccc19d84fd102a 0x143c3c58add095a))) (q (q (w 0x190420d8b77102e 0x10c41da8b3f0656 0x206c381881116be 0x874518889697af) (w 0x225e1ee841d0b46 0x225a5ecc46b08c9 0x225e4fa84fd0af6 0x12b426186fb094d)) (q (w 0x1c5c4db8bd9112e 0x206447b8911156a 0x10c41da8b3f17ae 0x206c381881116be) (w 0x1bec0b58b3c8df7 0x204440e881b0862 0xcec23346fb8e06 0x251437d88c3102a)))) (q (q (q (w 0x95c14448979272 0xcf45754b3d8bf2 0x29042b9853f102a 0xdec2c2890f1716) (w 0x12a440b842b0866 0x1f6408e8a77094e 0x1fc440984ad0986 0xc3420d8353076a)) (q (w 0xe043b98562967f 0x205c215833b0af6 0x2efc5ec8bc90b5e 0x13f4235836706e6) (w 0x22f44ba874d167e 0x24e446289451432 0xc3420d85b7103a 0x2cfe38188110df6))) (q (q (w 0xc325afc5e70c6d 0x2040b44b8b979e 0x158c2be8701024e 0x225c3b98a41102e) (w 0x10ac219833b067a 0xd9c1b98bd91792 0x20743f8881308d6 0x1bec18683530b6e)) (q (w 0x1d3449c88bd128a 0x206447b8669118a 0x1dce3818811167e 0x130c3ec811d1795) (w 0x2e2c3b984fd095a 0x23dc4ba89230cd2 0x1fc440988c51222 0x204437d830d06a6))))) (q (q (q (q (w 0x97c5dd47738e06 0xa40988439021e 0xde41a88003000a 0x1f621a8c32d007e) (w 0x1efc0ca819f12ae 0x1b6c3be880b161a 0x23dc31f88bd0cd2 0x1dcc0b5881d1272)) (q (w 0x204437d830d0836 0x27ac18246fb8e06 0x2b6c3df489794a2 0x5ac08e8b610f1a) (w 0x26243ec88f70cd2 0x1bec40c863f0db6 0x1c0c408881d0ee6 0x1c0e4bf83c08df7))) (q (q (w 0x19ce33986ab03d1 0x18d2355c02b0391 0x1aac29a47738b16 0x96c14646ab8a6e) (w 0x11ac3134957851e 0x161c2b949898522 0x14d41b38af08b0f 0x1254246833095b7)) (q (w 0xc6a59fc7bf161b 0xeac44f4b61856e 0x17b44f6489f88a6 0x2eee2f686229717) (w 0x110c23988d50a7e 0x203440984dd09be 0x2f2e15b86289793 0x2f3e2f9854f15b5)))) (q (q (q (w 0x256629f861b12b1 0x2f5e2f682a90c49 0x17b45edc2ed0c71 0x196c34e81e697bb) (w 0x24e44e085be8d3b 0x290419e846897bf 0x146428185c50182 0x1b9439984310fe2)) (q (w 0x2f86406881306fa 0xb525f1c2a90c4d 0x2f9e1758be58492 0x2d325f4c5ed14fd) (w 0x14fc39986230a06 0x226419a88d50dca 0x12c42578bc909a6 0x14642af880d1026))) (q (q (w 0x20641f584310be6 0x11b45f0489997d2 0x2e1c25384a508e6 0x2ad438b89c11132) (w 0x24e4391875f1256 0x1bec218866d11ee 0x2266408855f1036 0x11a246ac2f70c71)) (q (w 0x2e1e2188b4d8676 0x2dc440d4bc9956a 0x2e2a44cc899102a 0x16142b988a3074a) (w 0xcb4197813c96e3 0x2f862f686349717 0x2fae09e893f0b12 0x17cc5f585531775)))))))) (q (q (q (q (q (q (q (w 0x11a244cc6fb1132 0xcec56e4beb956a 0x206c2188899102a 0x2fb64e7890e9133) (w 0x2fbe40b8bcd1035 0x12b425987910fb1 0xfac2ce857b179a 0x204437d854f1032)) (q (w 0x205c336875f0a7e 0x19823c8c81b1132 0x20245c681e5086a 0x12c425787110dd2) (w 0x15a43f8880d1026 0x79a5e6c5630af6 0x14432f86ad0252 0x2f343c584a9086a))) (q (q (w 0x158c19f83370402 0x205428085210ad2 0x28644e0874d0f22 0x23dc49c88c50e2e) (w 0xe0440d87f1101a 0x14fc4088899102e 0x2f362f98bba8f23 0x1c4440484311719)) (q (w 0x205428085630af6 0x1c5c4e0874d179a 0x206c47b8939118a 0x204444c88170702) (w 0x2fba388c7910df6 0x2022388c7111132 0x13f45ee816b1162 0x17a42554791875a)))) (q (q (q (w 0x205c1c0881b0862 0x19a438b87911132 0x24fc09e86fb11ee 0x2f3437d85530e22) (w 0x1a7c28a413d8df6 0xe742c9820103a6 0x14842b1856906ba 0x24ac50c874d077e)) (q (w 0xcec47b8939118a 0xe0409e88150a02 0x17fc4098899102e 0x1e6a09ec81b0df6) (w 0xbdc31e435d885e 0x164e0148a3e885f 0x2ad42f4c43116c9 0x2d1c09e469f91ee))) (q (q (w 0x142456d413d9036 0x17c42f18be28e23 0x2545d783cc8f23 0xbdc3ec40958aa6) (w 0x1e6e25684b30c72 0x142a44cc57b0c6d 0x3bc5884b478e7a 0x62449084de9623)) (q (w 0xfac4ac87d90ece 0x18842a7881905ee 0x95c16a418988d6 0xed4388890a8c43) (w 0x11ac37d813d0be2 0x178c12885d28e23 0x13fc46d85209217 0x35423185d10e12))))) (q (q (q (q (w 0x10a422584390676 0xdcc04a80c9102a 0x11ac2f883b50a7e 0x4f437d87110bbe) (w 0x2e0c36c8818812b 0x1bec2ef846b1022 0x2e6c59f40c9827a 0x3245c18a531032)) (q (w 0x32637d846b1022 0x18e40c482630c49 0x20442f880c9095a 0x32637d813d0bbe) (w 0xcec2e7842915c9 0x25406488150a16 0x4f42f8846b0bbe 0x2e043c540958df6))) (q (q (w 0x2262064c8170a16 0x19b43af859d04c6 0x14fc313881107d6 0x17c404a85df0c46) (w 0x3220c4c6fb027a 0x188c0c488190a9e 0x4f42f880950bbe 0x98c31b40c98df6)) (q (w 0xf32388c5850db3 0x3224acc3310b16 0x189c0c488190e22 0x4f42f880950bbe) (w 0x12b45b440c98df6 0x2542ef86270192 0x25637d813d0be2 0x13fc064c9710b9d)))) (q (q (q (w 0x24e450c833b0a42 0x154c40a853f1716 0x5ac3be8baa8313 0x177c0c486228e23) (w 0x25418685f1091e 0x1d0a04ac6fb027a 0xd9c074413d86f6 0x1404290418987a6)) (q (w 0x8a433786b08df7 0xcb42f58a248453 0x257c37783868d63 0x1d0e19984688ddf) (w 0x17742df497187a6 0x2cfe2f5833095cb 0x2e0614882b71755 0x1aaa5c1c47708c9))) (q (q (w 0xcc2355c629055e 0xdec4b84b7596ea 0x1c8c0bf84dc92e3 0x25c42524b8d8cda) (w 0x24e4462894512ea 0x25c62188095101e 0xd3c014801f0225 0x15cc509831a9757)) (q (w 0x13741bd82b702d6 0x1c8c40584a50f7e 0x2e344ba89b708ee 0x23144888ba10cda) (w 0x245a509c4311032 0x1c8c38784a506f6 0x1e8c4f7817d09ba 0x25c41ee8a130826)))))) (q (q (q (q (q (w 0x10c44f78095101e 0x194c1a0846892e3 0x8fc1bf838512be 0x11cc23685c5094a) (w 0x2e844a289c112ea 0x205c2808939118a 0x2034409843112e2 0x201c2f988150fe2)) (q (w 0x2a2c2d149718bea 0x20444b886429427 0x16244fa49719036 0x1841eb4a8b8662) (w 0x161e1c48586971b 0x1322392c72509b5 0x67454a4bcd865a 0x884112866297c7))) (q (q (w 0x151c0dc852297df 0x2fce17482d297e3 0x26e45d0cba11035 0x2e724b8c81112e2) (w 0x2f8c4ed4bf59296 0x8c0e449db8522 0x65c18b41c9855a 0x2fde156831697c7)) (q (w 0xf4a5fcc3a51435 0xe2445b4bfb86d2 0x2ff630d80c8916f 0x1d8a4eec40513b9) (w 0x28f419847638656 0xc725ffc585177e 0x154450b431d85b6 0xa6c4ed87be942f)))) (q (q (q (w 0xff43d188cd100e 0x20642a089b90bf2 0x17c440e85f7102a 0x276e2f889b9151e) (w 0x1e3e16d82e90f1d 0x30062f889b914a5 0x5ac0c78187157d 0x2b220c3cb9b0f7e)) (q (w 0x276c600816b1736 0x63e40889710c86 0x90a4b8c1270ddd 0x153c35549db8d6a) (w 0xe4c4b846ab8c82 0x2c6a4b8c4a5094e 0x1e244b84abf82d6 0x11b4336872309ba))) (q (q (w 0x204c2af8a5308e6 0x25c62188095101a 0x59c330801308d1 0xfc41c281230dd2) (w 0x1c5c26e84a5094e 0x11b43918669156a 0x294c33688f708e6 0x1fc44068813102e)) (q (w 0x1fc64b888190862 0x25c626d8bf50e45 0x2e042c38b3f0c4d 0x153c2aa821d0a1a) (w 0x13741ee890f0b66 0x203c33686d50e46 0x1efc4dc8585012a 0x206c4b8846b08ee))))) (q (q (q (q (w 0x2c6e11d85c49593 0xdfc5c0c6e50ef1 0x1c5c4e984a515ca 0x205428088f7118a) (w 0x11b423b87bf0d56 0x11ac23a89b908e6 0x2b2440b850f14a6 0x204c40d84310fe2)) (q (w 0x189a355c641101a 0x177c3df87f1856a 0x294c23589b908ee 0x20440c786ab0c82) (w 0x2bca0c7c8111596 0xd2c29d46ab838e 0x17b446a4ac9838e 0x12cc3ec84ad1597))) (q (q (w 0x14d41b98af49737 0x2fd64a5846495eb 0xcc2600cab50edd 0x2e6c0c74c038bde) (w 0x20445d089b91022 0x2e6e1d683309373 0x63c4dc85e70f35 0x166c184418f9022)) (q (w 0x22f436a84df0c22 0x23dc49c866d1242 0x26e621884aa8f37 0x10c42314ba186f6) (w 0x242648482d4980b 0x11a2521c4311485 0x30262528c0792ee 0x2a2a497c92f0589)))) (q (q (q (w 0x2efc3c04a8b927e 0x1ba2605c32b06ce 0x2c1a121c2430d72 0x130c3ec881b095a) (w 0x2e2c5158b4909ea 0x63c04a880f0996 0x201c2fc89728d73 0x1efc247881d0536)) (q (w 0x1504466830d0922 0x132c3c088c3102a 0x2544078b8b1456 0xdcc23588190656) (w 0xc34247881d06ce 0x25ca583c18f0d72 0x23a43b24b498be2 0x1f6459c84fa981b))) (q (q (w 0x28ac58384f50986 0x203c0c784cb1716 0x34c5e84b07812a 0xb5431b81f10262) (w 0x1e3c11d85d905a6 0x22f436a82770c16 0x1d94347868b0cca 0x20220f8c8070fb2)) (q (w 0x17e455981f114d6 0x12b427d816b12e6 0x302c29f84f50986 0x155440e84cb1456) (w 0x2fb41b48a2d06f6 0x1ae4583830d1716 0x7c60c78095101e 0x23a440e8ab30e21))))))) (q (q (q (q (q (w 0x18fc2fc85f10db6 0x142c316821d0192 0xda41a28ba70b6a 0x13ec27a81f10f02) (w 0xc341958b071816 0x2e2c51584cb0d72 0x2560c78095101e 0x18da0c7c5ed0c4d)) (q (w 0x161430d81f185e6 0x17b431c46b9921e 0x18da3c7c2f30e23 0x186c19882f30762) (w 0x2052559c45306e6 0x18b41598a6f16ba 0x1e3c55985af0af6 0x202c23586b9102e))) (q (q (w 0x2064323881d0c9e 0x162c59f46b98c96 0x1554179863b0c72 0x2ce62f6862a960f) (w 0x17b431b4b8b8566 0xc52608c2f3181f 0x30442d48c138566 0x18925c5cb8b05e6)) (q (w 0x206c2f885df0566 0x2e2c3c786b91566 0x191c40e864f1016 0x18ea35cc64b1032) (w 0x2d7440d4c1585e6 0x29bc31288150be2 0xcc4159881708aa 0x30542bd858b0b0a)))) (q (q (q (w 0x11ac1b6889f160e 0x191c40e864f1016 0x305e35c864b1032 0x18dc60cc4590661) (w 0x169c58382f30756 0x18bc18a4c1b86de 0x30442d582b30c56 0x203c35c8c171836)) (q (w 0x191c40e864f1016 0x1ae6408864b1032 0xacc608c5ed0c49 0x1f642188b2e982f) (w 0x307621884a6965f 0x1c2a60fc68d12ea 0x1efc3ec87a3023a 0x202c0d0819b0346))) (q (q (w 0x24fa385c0950c9a 0x308627d84f9091e 0x13bc611c5890c69 0x2052612ca1f0c36) (w 0x1e4c32185f30676 0x1f643d1811d07de 0x30840b5819b0346 0x191440e86b9101e)) (q (w 0x309e04a864d1016 0x30a631a86150c85 0x30ae50f889f075a 0x15cc616c9ef0c85) (w 0xdec1c08acd102e 0x13dc0d1870b084a 0x202c615880f127e 0x2064322881d0c9a))))) (w 0xcec3c9470b812a 0x1f642f9811d102a 0x30be0b5819b0c86 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,15532473782929018912775),(43,128451098641342737766514699),(74,1425536),(100,1108019665061036244),(115,73752592536779443454320793),(116,8486502187386772472008),(153,12483526811),(154,1013426478418354376),(158,999913480377688135),(164,467996951341241270804879163528),(195,1085463174217736209),(196,8486502192334641946826),(199,136905708208312),(218,1819509227992186914),(222,1324087979945549830),(223,1324114368224616454),(228,9187347845151943090319),(229,9076834013346746745006),(233,7302553858654636807934968194465862),(243,1342104577746755594),(244,1342130966025822218),(248,16376496321),(276,33853612518724932483694608),(289,2028448957264014187374941544275986),(290,282280554205729115229970071570),(291,1378164162030886930),(351,7505387856700126030729720984199195),(389,8523265060698026549423),(390,133605763907758),(398,869295894964731965),(404,14794739153262386675778),(417,12027736546106405347334),(424,184101253368418386973085177396220970347081341590511761),(430,284756435243643170799032221702),(451,12175328513094859710474),(476,1107994922089635975),(486,136905507045596),(512,2028478670243140771177216585777168),(515,116562259992721),(535,134156258082973),(558,990909027688120347),(589,3547447),(641,194620672491619),(642,194621209362531),(643,194621209395299),(650,1639371844329504812),(673,129758144053323),(674,2454431560583631633390943951224866),(678,13282196226605859799080),(704,1121528814205984976),(705,8892371093803075444872),(707,1085496717980852429),(713,119310837670039),(740,2951834874648943869969),(749,204517015437396),(750,204517216788564),(756,1540294301392240719),(784,1094478076094898330),(799,3539072),(808,14905550241887463145536),(809,14351864145614343323654),(810,8486502186836680622214),(811,14499438098204019736582),(812,14647012050793696149510),(813,1747451633954258978),(814,282280554242609088729612304402),(815,14942159955973048975366),(816,15089733908562725388294),(817,1842027226129039394),(818,3449143),(819,316946806048744554688024018976),(820,3514655),(821,3547451),(822,3383424),(823,1769969632091111458),(825,32040223766784440828968970),(826,3186959),(829,3481873),(831,3449113),(832,3514649),(833,3547417),(834,3416349),(835,3514653),(836,3547421),(837,3383583),(841,16376496221),(842,69520909405732027682111622),(843,1805998429110075426),(844,14499591248083033849922),(845,3187043),(846,30225285510860305464573962),(847,576523981134954575),(848,16309272759),(850,3285287),(852,3252597),(853,9076838540037728952455),(855,3350827),(856,9187586566172521988309),(857,136355079839911),(859,11326598117525976858630),(860,123159128162433),(862,4722803382616404000794),(864,576527276448301081),(865,1409681661901471778),(866,1445688469694529562),(867,3416379),(871,129207784136843),(873,130307833077937),(875,1121528813870252237),(876,16376496313),(877,3547457),(878,14647165200672710262850),(879,2028448957264014187361744988487686),(880,3285347),(881,3285353),(882,14942313105852063088706),(883,576514084792041504),(884,15052993570294320398402),(886,2068998919981883390543564107759622),(887,2150183031385254387290908018622474),(889,1085491220020134095),(892,576517382521610257),(893,13208386729564038815814),(896,30226207992195121533763590),(897,1292577078822649870),(899,576522881958805552),(901,72543851211624949848015022),(903,3383643),(904,16711909564),(907,3514715),(912,270248416054059033),(914,13909421545661794025504),(915,1067423488015138896),(916,4169319985712998858769),(917,1544791853705740358),(919,1504261106326700111),(920,14942407690241203339330),(923,1094501168389357742),(924,3039591),(925,8302039255196167012536),(926,16309346526),(929,22952861778),(930,28253503558),(933,8301904123565697867891),(934,3416427),(936,2974043),(939,1103514415427985616),(942,2842959),(944,15838650461),(945,8671005664617535496397),(946,19193397277),(948,119306676412550),(949,35063092006408789468790858),(953,134156593627341),(954,1108019114164330709),(958,1288153201439522977),(960,8634076139976448901318),(961,930969599633468175431185702961),(962,1612380482799722594),(963,96718788228419618752167965),(964,2842752),(965,576519582350196815),(966,1288072926284955665),(967,16711909569),(968,136905506881719),(969,2951834874649145196561),(970,70374918864922),(971,2809984),(972,1085489020191482032),(973,316949224232501751111798423584),(1016,1121531563521802393),(1099,792348120785633647347479543840),(1100,16376103021),(1101,196819561537603),(1102,196819561537571),(1103,14832836817),(1104,999912930287362190),(1105,1062978719843991756),(1106,3383655),(1107,2629919),(1108,21542207514),(1109,9150621011627119288416),(1110,576496490458251296),(1111,10589007594799740878880),(1112,19193618464),(1113,157236672864315),(1114,10552654605132086648897),(1115,8670969627573977489550),(1116,8191286726563405881489),(1117,102816283074587),(1118,3449209),(1119,1013431976244936864),(1120,123157785346075),(1121,1094503917638443206),(1122,3408000),(1123,13872496542763753201752),(1124,2892063),(1125,9150670557827942711496),(1126,576527279736946744),(1127,184174372339786),(1128,2891904),(1129,576514084523606048),(1130,16376365213),(1131,8855473062466563088465),(1132,247613398103517356856353030178),(1133,3481959),(1134,1914086473058533414),(1135,4722911482203815600216),(1136,119311240405195),(1137,8191331766408306016398),(1138,3023183),(1139,576522881690370096),(1140,3547423),(1141,576493741612089370),(1142,32947139744644018567708706),(1143,1058448728514674830),(1144,9076626847213594812551),(1145,1094478076094898346),(1146,1080949679992873053),(1147,3506304),(1148,70372502724658),(1149,2351232),(1150,8855139778499468304443),(1151,12618572859897711099919),(1152,157234122457102),(1153,1288082824104468494),(1154,123154966519841),(1155,911162559004888571988586995760),(1156,8965964399367460831366),(1157,1121531563454644411),(1158,157236672536590),(1159,132506923630800),(1160,3473536),(1161,9076843046387410460847),(1162,68311392898444387619962934),(1163,132506923581642),(1164,103914385440826),(1165,8892344075504450134176),(1166,9187586568372283441353),(1167,102816283861146),(1168,3514721),(1169,3481935),(1170,1094498418201002158),(1171,8892344075504450085024),(1172,1008911879848861720),(1173,3514703),(1174,1013416029567746188),(1175,1562782060006162458),(1176,270248416054083610),(1177,1008911882130563130),(1178,1013426478418354380),(1179,123709555335328),(1180,3440768),(1181,123708950970521),(1182,1108019114164265138),(1183,15101305032),(1184,2810167),(1185,157783677132838),(1186,3449175),(1187,2810143),(1188,48383209504794),(1189,3383639),(1190,3088727),(1191,157783677132850),(1192,2810191),(1193,9076838516396282732694),(1194,1117015865104736310),(1195,135252212498582),(1196,9187573055922724569288),(1197,9150593972441799458873),(1198,3800425639384233230353),(1199,14315123807345938333762),(1200,1121531563454693560),(1201,106115422896282),(1202,103366643826827),(1203,1058448728581857446),(1204,1085473625686343855),(1205,1418664672638681126),(1206,2213875031463086571546),(1207,1121531563454775474),(1208,4722884450159281504288),(1209,16510623951),(1210,3416411),(1211,2842967),(1212,1121531563454824664),(1213,136905507012824),(1214,136352327802993),(1215,2744607),(1216,1292577078822617102),(1217,136354475286641),(1218,136354475802753),(1219,1117015865105063990),(1220,1121531563520761913),(1221,999913480378728583),(1222,262466865186225991416331452422),(1223,48383209504782),(1224,1044962120432017583),(1225,1040432130981970062),(1226,133056342835283),(1227,8486340029205837258813),(1228,8929061886975671803965),(1229,842269348726947979),(1230,133053792542784),(1231,13208413754460270542886),(1232,8634085096041432768608),(1233,123155772080155),(1234,842269899086741643),(1235,932347939015483531),(1236,1117025214578606256),(1237,8590196750),(1238,136355549806721),(1239,103366643867818),(1240,106115422937258),(1241,9076640358562769608851),(1242,132505715417264),(1243,3481969),(1244,190223229730842),(1245,12987016787981636993041),(1246,1080987070167130256),(1247,8523395675534191083655),(1248,3449203),(1249,3039547),(1250,8634076139426088599690),(1251,4243165500558266523674),(1252,3039543),(1253,999912930018443345),(1254,12550873242),(1255,132506252378321),(1256,247607956756593337525648572422),(1257,3416435),(1258,8191291231259122057351),(1259,8633913992245169733770),(1260,1116976274834137143),(1261,1801471740409700370),(1262,132505379938511),(1263,132506923581610),(1264,15839494261),(1265,96216797241383),(1266,896313094615187591),(1267,1058448728581857422),(1268,8264979077780931534899),(1269,14764908605),(1270,134156593750236),(1271,16712130787),(1272,16577749175),(1273,3481963),(1274,1933532),(1275,8486322025257252348046),(1276,11585073225236054728730),(1277,15839232117),(1278,1099011914909581522),(1279,8892330556458224107662),(1280,9150670554527931408584),(1281,14765490285),(1282,14764843069),(1283,1085497268072218825),(1284,1107986675685277831),(1285,13873000952519625211960),(1286,134155184119995),(1287,136903963353276),(1288,1121517267790078139),(1289,13023977838920902246448),(1290,9150449786876590481433),(1291,9076883578784056991945),(1292,3449191),(1293,121510599164104),(1294,134704738697416),(1295,136904298930380),(1296,8707773035480162844736),(1297,7084396498901283635258),(1298,75264709168105197135397064),(1299,1058442130840731787),(1300,1914089222441615402),(1301,123709286916303),(1302,1085491219147604166),(1303,188568391860238),(1304,12953452704),(1305,23287496786),(1306,1013431976446238880),(1307,9150598492535645274264),(1308,106390194929467784688115744),(1309,1013431976714641568),(1310,15839469781),(1311,119310837670022),(1312,247613398214211335395356065798),(1313,63227824439310),(1314,135256239521970),(1315,136905506881720),(1316,10589007612394074734624),(1317,1094498968359362743),(1318,1107986675685048467),(1319,2842911),(1320,576527280542253112),(1321,576514084792107040),(1322,1504253408134668358),(1323,128654538793115),(1324,6936818042713121456274),(1325,1108012515953549478),(1326,9003092100538791796940),(1327,252231819058216974),(1328,1121531563521802429),(1329,13873055053439984148568),(1330,1121528813870252208),(1331,106115221397657),(1332,23287259168),(1333,50582501416992),(1334,8191291231258517962840),(1335,1121530463204991160),(1336,123709622419609),(1337,132505111232617),(1338,62480206769714182362099314979481321497),(1339,1558304301116940317),(1340,16443203754),(1341,53331011780633),(1342,157234122457117),(1343,1121530463808970968),(1344,702645114417455128),(1345,129757137608891),(1346,999913480378343563),(1347,2629760),(1348,129207784562893),(1349,129207717494984),(1350,75264709154589450182443208),(1351,576514084792107088),(1352,9597616160),(1353,1121531563521802419),(1354,12953518240),(1355,188570002710578),(1356,2744448),(1357,576504187979350030),(1358,1108019665060905145),(1359,252231819058216986),(1360,8590196762),(1361,1121531563454644407),(1362,70374046040081),(1363,869297544769020057),(1364,8590655558),(1365,869298093987963025),(1366,1067482315981070457),(1367,8590417952),(1368,70375657111631),(1369,1121524415152726209),(1370,3514711),(1371,1013416031648415897),(1372,123708951240857),(1373,106115221422237),(1374,106113610784921),(1375,106115489800225),(1376,16712098014),(1377,75264709168105747360973009),(1378,12953321625),(1379,9187586568370605449369),(1380,9076843046386135392391),(1381,16711909533),(1382,1067476821644869837),(1383,157235464585223),(1384,544998783004655641),(1385,70374918864925),(1386,8302034751047790174353),(1387,28253552722),(1388,13208413754460270772294),(1389,9076843046387410739406),(1390,8590606406),(1391,134156258123989),(1392,576493191252230170),(1393,190767415115790),(1394,112443752355270242096283730),(1395,9076748444953826705555),(1396,1121531563521835224),(1397,1612413468148555846),(1398,190221686227003),(1399,74357498236005668038967495),(1400,9076843046387410649288),(1401,9076838540037728813191),(1402,74962477695182193261486278),(1403,133606502310101),(1404,1562792503554555921),(1405,1612345848116297807),(1406,106115489857593),(1407,299611715936415147233772896290),(1408,806214710164119577),(1409,2914918868503589240846),(1410,68009198580250194114854982),(1411,1121528814004568257),(1412,2028448958170856148560897942634506),(1413,596755108724429307973885755418),(1414,136903761952921),(1415,16711999710),(1416,9076838516946373910663),(1417,8302034753246813462673),(1418,1013431975707648145),(1419,128654538793103),(1420,576496490189815840),(1421,1666430276136091730),(1422,1108013067185733671),(1423,2951834876848168452113),(1424,57128164804060285294084113),(1425,4722911482202137485337),(1426,2941275),(1427,32342603061383305873735759),(1428,576496490458316832),(1429,157786093273114),(1430,50583038066714),(1431,783714856318427228),(1432,69521425919072440157798539),(1433,579425459811477041093015068872),(1434,70730646949643193492799688),(1435,8590196765),(1436,136904768684216),(1437,70376462450714),(1438,1094477526137757862),(1439,136905641001160),(1440,91819019985034),(1441,28790423634),(1442,8590655570),(1443,133606368108766),(1444,136905506955471),(1445,1085496717980844236),(1446,188023401234511),(1447,70370690547729),(1448,1878064824006230098),(1449,544980636566429710),(1450,576504185160417297),(1451,157235464634385),(1452,849293362592761139992839258144),(1453,15503966391),(1454,4243237584543737905231),(1455,16309387452),(1456,1121502421899804825),(1457,157231907807249),(1458,1540287703315791951),(1459,16443605212),(1460,16376365241),(1461,1121531561911189717),(1462,14765662413),(1463,8590876742),(1464,1121528814138835150),(1465,1099010266179010764),(1466,9187559541275551695048),(1467,73148904475788868541055177),(1468,103366642786331),(1469,3039579),(1470,108207753249116707321823302),(1471,1062978719844114637),(1472,13761721485134651785282),(1473,188022998581273),(1474,109416679073216245231575119),(1475,188024206712911),(1476,14832697501),(1477,136905372664001),(1478,8191291231262544846987),(1479,1558304300445851707),(1480,96718788372538105631539225),(1481,203417436708962),(1482,188022394576903),(1483,134702792401050),(1484,1085473623807074449),(1485,130306356682952),(1486,22952173656),(1487,28790644824),(1488,190229135646746),(1489,4103511361208363789542352484517682080536657986),(1490,1062978719843991753),(1491,132506990485703),(1492,132506990485680),(1493,69521204522110359302250644),(1494,1085495067505336465),(1495,8966180598543021744334),(1496,797207507151323168),(1497,931043344366741608341088960596),(1498,1630361895557636173),(1499,1108012517094400166),(1500,106115422830746),(1501,136905708339416),(1502,12550750362),(1503,132506923507913),(1504,238056280358967),(1505,846779545692643467),(1506,8892344075504718610592),(1507,1558308700170084411),(1508,235852962521167),(1509,9187586561773535764633),(1510,1008927826257715356),(1511,9187564043226314383566),(1512,73753441181594520896553131),(1513,7969862735736417230984),(1514,16175038669),(1515,136905708339383),(1516,22953009234),(1517,16376365243),(1518,16711909563),(1519,576524531696156754),(1520,16712040668),(1521,869298094524833937),(1522,103366643867802),(1523,102816619405466),(1524,136905372786904),(1525,28790374470),(1526,1085496718383653076),(1527,15089945614032249954338),(1528,13208413748962376736809),(1529,106115422896298),(1530,27716681810),(1531,1121502422705299616),(1532,121510599155912),(1533,8597182651829029781705),(1534,75264709163597748948902100),(1535,132506923507916),(1536,3039575),(1537,16443343048),(1538,188024206590022),(1539,23287447622),(1540,50583038410822),(1541,8892330561956252082377),(1542,29058400285),(1543,16712040636),(1544,136905708339384),(1545,136902151209136),(1546,15839494337),(1547,136905708339393),(1548,134705007132872),(1549,1121528814004478145),(1550,190223229878298),(1551,157787636858906),(1552,1121520017173250208),(1553,134156190974157),(1554,9187537022727994679457),(1555,999913480311390321),(1556,1121526064487301337),(1557,1121520017173323985),(1558,16711966942),(1559,5050877131429448572225792477093905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c61c088cf0e5d 0x228c31682b30c55 0x20542188c31102e 0x17c42f989ef1036) (w 0x30bc27b84ad0c86 0xcac1b7841d0f46 0x309c1ee8c2b0e16 0x1914326881d1016)) (q (w 0x25435c880f1032 0x17a4280872a8e17 0x309440a88170676 0x206c2d7853f0a9e) (w 0x123c50f830d0b16 0x10c4604472b88d6 0x17c419d881b184b 0xe0453f8623102a))) (q (q (w 0x243c2d788170c5a 0x13d4256893f0aaa 0x1ae44078c210e56 0x206c3a584f88e57) (w 0x202c1b9830d127e 0x309e04a881d0c92 0x206c615c5e70c71 0x192440584f90e96)) (q (w 0x28cc2524c2f812a 0x1cf428585d49863 0x30c421484311036 0x13bc316831704b6) (w 0xe041798c2f095a 0x309c48785af102e 0x2074324880b08d6 0xc3c5af4c27812a)))) (q (q (q (w 0x205c5568b770b66 0x1e34346897514ee 0x12fc3ec87a3023a 0x66c0d184ad127e) (w 0x309c27d84f502d6 0x1cac40e86491016 0x1c2c04a86b9101e 0xe040c08b208e57)) (q (w 0x2ffc17a88170fb2 0x1efc324880b0c72 0x287c22a848b103a 0x10541ee880f012a) (w 0x10843d189cf0976 0x1cbc49587529643 0x18d44f68b85102e 0x203c2f58a7f102a))) (q (q (w 0x206c4e784bb07ba 0x30523a9c41b061a 0x2c2c1c08817155a 0x202c0cd87d9023a) (w 0x5ac3a9881d0c92 0x273c25d8b2109ee 0x1ae4407870b0e56 0x2d44382470b812a)) (q (w 0x1d4e33582c48e57 0x16ba590c37b1811 0x2acc5a8c3310762 0x202c3c784531816) (w 0x2064323881d0c9e 0x252c5c14b858c96 0x136440d87230862 0x1f6431284b30be2))))) (q (q (q (q (w 0x17ac31c82f50566 0xcc460d81870f7e 0x102c44f87a3161a 0x2e141ee8413080a) (w 0x2074327880b08d6 0x2e2c32588190c8e 0x192c405881d1032 0x1c2c04a864f0c8e)) (q (w 0x252e0cd8b2e830f 0x1df456bcad70d1d 0x16bc30d8634965f 0x2e1640c8b838b16) (w 0x10c4597880b0c9a 0x24fc201881b09f2 0x2542478a1f061a 0x11ac0c388110e16))) (q (q (w 0xc343a5881a9837 0x191440c840f09f2 0x2074324880b0e16 0x61c40880951836) (w 0x20642078c0b127e 0x25460d881d0c8a 0x306e0c388110e16 0x306c49b894b1035)) (q (w 0x61c40884ad0e16 0x306c27a870b1692 0xf5a5a4c1871022 0x206c05384311642) (w 0xccc31185f10466 0x16bc2da87810c5a 0x193440c8555121e 0x1c2c49b8b491016)))) (q (q (q (w 0x13d425f893f095a 0x61c40880951836 0x12a409e84669643 0x1a343478975128a) (w 0x1efc08e847d0efa 0x2074324880b0342 0x12b426187d91642 0x306c49b809509ea)) (q (w 0x4f60c388110e16 0x1ac431381c90a79 0x8f44b641c98bd6 0x201c40482db0a3e) (w 0x17d45088639102a 0x2b9427f81c90be6 0xdec199877707b6 0x11ec25584690652))) (q (q (w 0x2cbc4ba89d3128a 0x10c4346868f096e 0x2034409877d1296 0x249440d843d09e2) (w 0x20742f584090806 0x6843df8a2b0c8a 0x202c0cd87d9023a 0x4f420788190c9a)) (q (w 0x1c2c60d8937012a 0x287a09ec1871022 0x197c3bc41878806 0x147e1598a948393) (w 0x287c5c2864d1016 0x1ae427384e909c2 0xc5a385c13d012a 0xbcc3bec63904ce)))))) (q (q (q (q (q (w 0x1c2c40e86491016 0x25435c84e109d2 0x2acc58346b9827a 0x202c40e8819182e) (w 0x204432786470c96 0x190404a86b90996 0xacc0c746b9827a 0x193440586b90c82)) (q (w 0x1cfa385c13d012a 0x205c280852117d6 0xcec40d8b710862 0x155440a87370a1a) (w 0x132c407853f0a9e 0x2e2c405864f1022 0x25435c870b1032 0x4f43208bbb027a))) (q (q (w 0x154440a470b8d72 0x11f408e830d12ba 0x1efc3d187d91036 0x6840d1819b0e96) (w 0x2064324880b02d6 0x2044265880f0c8a 0x254385881d0c8e 0x99c31b4737827a)) (q (w 0xbcc18c83170b52 0x2064324880b0e6e 0x254385881d0c8a 0xbd40b787d88e6f) (w 0x11743d183191616 0x13f44e784210b56 0x2ab440b83810d72 0x202c3228819182a)))) (q (q (q (w 0x2044265880f0c92 0x254385881d0c8e 0x7429d445d827a 0xc341bc88150082) (w 0x2c1440d83330676 0x13ac0d081a30e96 0x2ab440b838108ba 0x202c35c8641182a)) (q (w 0x2044265880f0c92 0x254385881d0c8e 0x29da186c737027a 0x1e8c08e816f15f2) (w 0x243c5d687d9102e 0xc3425684e30986 0x2064265880f0e6e 0x192432288111016))) (q (q (w 0x4f4385881d0c8e 0x185c3214095812a 0xc362fa8642827b 0x2222ec11f094d) (w 0x1f6a35cc027019e 0x2362385c4b305de 0x754102839f088e 0x20ca102c1430282)) (q (w 0x7b416c439f853e 0x1cde2848578888f 0x85a39fc22b0431 0x494330474b83be) (w 0x49c32f47d98242 0x12f419848098246 0x204e27a880d8982 0x22e240ac39d0a29))))) (q (q (q (q (w 0x112c2e748178712 0x22c10c481d88aa 0x1ae0f7806a9173 0x85a492c4ff0a69) (w 0x7b416b494b845e 0x14a42d6821892db 0x2ab604883da9423 0x86a559c44b0871)) (q (w 0x8bc10c4ae5839a 0x142c2ea85fc95f3 0x12ac4bb8462960b 0x2c2e12882d2960f) (w 0x15e42ba83a70719 0x2cbe5c08bb29643 0xb525a4c41109f1 0x193c47b4b7184b2))) (q (q (w 0x2e1604782189703 0xcc25c5c5330399 0xb4a5d6cadb06e6 0x59260ac2d701a2) (w 0x6dc10d4c17823a 0x309e16d83069837 0x16fa5bec8db16f9 0x272413c47398e72)) (q (w 0x18a42ec82910b7e 0x1b1418349c98c46 0x30be06680088d8b 0xa32618c1eb1779) (w 0x6141834c338386 0x25ac161418585be 0x30d60f9857892d7 0x170a61bc23d0b85)))) (q (q (q (w 0x8f413a4c3993a6 0x30f613086369877 0xc96192851113a1 0x9601180250a79) (w 0x21e261fc3fd1121 0xd1c4ff4c418ba6 0x310e2a7853693ff 0x28aa539c3dd14e5)) (q (w 0xffa622c4fb097a 0x30821ffc6990dfe 0xd1449f4699830e 0x311e1b4834e8dff) (w 0x16ba624c367069d 0x177c0644c4b8aaa 0x313e2f8881d189b 0x17c42ef85d11526))) (q (q (w 0x15d41d385789527 0x314e1f785a498a3 0x1ea262ac1ed0129 0x1f8262bc84b02fa) (w 0x1faa62cc8370236 0x315a62dc8410236 0x5ac05c8905920a 0x31761f583c098af)) (q (w 0x21ac442833b0789 0x79c32f86ac98bf 0x1edc115885483cf 0x85402f8b408d5b) (w 0x7ac0044b41842e 0x2d02631c2d718c3 0xa3a632c2d7182a 0x1832633c1c101de))))))) (q (q (q (q (q (q (w 0x17ec29e47258e4a 0xd365db834c98d3 0x213a635c5090a79 0x98c1694c6d8676) (w 0x31c6199853c98df 0x31ba639c44d0871 0xff44354c6f84b6 0x70410d4c7587da)) (q (w 0x31e64e785b498ef 0xefa2d8c5850b61 0xe041e04c7b8702 0x13e41d7815c98fb) (w 0xebc03c4c7f8982 0xc5a1d7c0af016e 0xdf43804c8185ca 0xec42c64c838706))) (q (q (w 0x18e431b81ed190b 0x32261338c6f190f 0x15e2645c1ed1641 0x17dc5824c8d83da) (w 0x7b42fb850a991f 0x34c60a85d50ba6 0x321431c4c9196e2 0x324e1338c858c6e)) (q (w 0xc5a64ac46b09ed 0x1752644c2e51912 0x71410c4c9798e6 0x326e28785369933) (w 0x327620b841d0661 0x327e01080270431 0xa341448ca1985e 0x24fc2644ca38c82)))) (q (q (q (w 0x132622c8b890756 0x189c652c3730ab1 0x2492654c625194f 0x19416a49258666) (w 0x32ae130826b14f2 0x167a656c3eb09b9 0x25441df4caf8a82 0xba418a495188c6)) (q (w 0x16145b389ec9963 0x18dc264863a96cf 0x23dc49583c08993 0xbb431b4cb38702) (w 0x273c27a4cb58bda 0x18da65cc5eb196f 0xe042544cbb8b0a 0x32fe20f8330997b))) (q (q (w 0x157239cc7390a41 0x23c1eb4cc186e6 0x331626584111987 0x12cc3b288c909b1) (w 0xa5458c48c988ee 0x2442663c18d0c9e 0x1f0a46ec50111ba 0x1f02664c84508fa)) (q (w 0x1172665c83308fa 0xdbc2ae4ccd8862 0x11d423e87c8999f 0x1f5423b887a99a3) (w 0x9841444cd199a2 0x1f4c23b887899a7 0x335e030821499ab 0xcbc25d858d0c79))))) (q (q (q (q (w 0x336e0e189a899b3 0x1da66bccd70431 0x18ec02c8cdd8766 0x249a66fc15902ba) (w 0x1712670c32b14e2 0x30062188b9d1802 0x338e195838f1141 0x2ada672c16d02c5)) (q (w 0x7ac6174ce7856e 0x1bc2674c2d505ae 0x7b453c46af8d5e 0x12b450185a28de3) (w 0x17403c4ceb8ebe 0x33be072811699db 0x45a678cb0d056a 0x33ce2ad837306ee))) (q (q (w 0x2af25ebc5f517ad 0xac5c54cf58326 0x25be2f8896e9717 0x312a551c5f51545) (w 0x5b43b24cf78816 0x302e1b68c0a99f3 0x32b2192c1b30649 0x193c5c84cad8c96)) (q (w 0x1bbe19086ee9723 0x23220f3c1af03cd 0x191446f48c982da 0x1516289854491bf) (w 0x29d25acc64916b1 0x1407b4a758c92 0x96464840f581ea 0x9661958b7681ef)))) (q (q (q (w 0x3d25bbc6451745 0x19dc0424ba3833a 0x172c28646598cb2 0x19c1c746778a5e) (w 0x33ee0e089569923 0x2bba67ec22f18f1 0x2bbe46185f70a12 0x73267fc5010a45)) (q (w 0xc52680c02b0a56 0x34161528d0385e6 0x341e2b7806903f1 0x342610a8cd703f1) (w 0x190a685c2a50629 0x6dc10c4d0d93e2 0x70c6544d0f80f6 0x1a432a4d118bea))) (q (q (w 0x17d4688828c9a27 0xccc1bd8b069a2b 0x1945a04d1787ae 0x14dc5db855c9a33) (w 0x14fc19989909a37 0x34763ba80c89323 0x15d42b9806903e5 0x6f635181bc83e7)) (q (w 0x30ca68fc09313a9 0x150444a4c338bf6 0x12b46664d21910e 0xd361a6853c999b) (w 0x28861bd83811441 0x348e001838b0ca9 0x12aa692cb9d10f1 0xe042b44d278702)))))) (q (q (q (q (q (w 0x34ae0f68c649a53 0x1c0a696c0cb0261 0x69a0b0c1610702 0x1e2381c413081e) (w 0x23c0594d2f8766 0x34ce568887a9a63 0xb5269ac0cb05a9 0x7b42ba4a5794ae)) (q (w 0x17ec0e18d1a9a6f 0x1edc1f7886c9a73 0x34f610583149a77 0x1a724d8c2e51362) (w 0x1a5c3684d3f83fa 0x24c4f283da8da3 0xb5c033813093cb 0xdbc5fd4d41982a))) (q (q (w 0x13cc0c44bfb8ab2 0x19044f24d438996 0x35162a0860a93cb 0x86a6a3c5f90ba5) (w 0x4b41684d498116 0x2cf4013828a9a97 0x9241454d4d84ae 0x35465f786e89a9f)) (q (w 0x13d26a9c47d1739 0xdb43144d558932 0xd1c1ea4d5786de 0x356e06582d89ab3) (w 0xb4a6aec0cb0515 0x15ec2cf4d5f84aa 0x358e33781bc9ac3 0xa22593c431164d)))) (q (q (q (w 0x359e2fd8d658386 0x16d26a7c5fb1a9d 0x11d45294d69881e 0x35b611e82769ad7) (w 0x25ca6b7c2ed05a9 0x23ec4804d718be6 0xa226bac07f1ae7 0x14045934d778496)) (q (w 0xbcc4b48094964f 0x35ee4e0868e9af3 0x35f62f885df0c49 0x218a6bfcb0d0c55) (w 0xacc6bc4d818702 0x360e1c08a6a9af3 0x290a6c2c2e90c6d 0x297c41387c108ee))) (q (q (w 0x56402c80769b0f 0x191c4694d8982ba 0x8c0fc82169b17 0x4743ee4d8d8006) (w 0x36366c681cc9b1f 0x36464168c7d1049 0x364e0ba81790f59 0x35826cac11b19c9)) (q (w 0x5dc1824d61843a 0x17b44c24d97852a 0x35963208d649b33 0x30da6cdcab51a49) (w 0x19244494c378862 0x13045384d9d8c9a 0x36860bb87cc9b3f 0xc626d1c2971631))))) (q (q (q (q (w 0x369e0d18da58456 0x12626a3c2571a8d 0xcec1e14da988aa 0x24be49784a89b57) (w 0x1dea5c8c29f1721 0x120c51c4dad97de 0x28e6077828c8907 0xb52579c1c515e5)) (q (w 0xdec5764daf849e 0x36ce0f782169b63 0x15924d2c0871349 0x24410b4db593e6) (w 0x36e6012834c9b6f 0x194a6ddc09313ad 0x153c5374dbd824a 0x36fe249862694df))) (q (q (w 0x2ca23a9c7530c7d 0x104427d4dc182fe 0x12b427e4dc38996 0x12f464e4dc588d6) (w 0x2c5453884fb09ee 0x371e1138c52897b 0x37262eb893d0871 0xc626e5c1ef0af1)) (q (w 0x1ec3a54dcd845a 0x373e03d82188e97 0x1ec109c1b70425 0x178c15986269ba3) (w 0x67c24981109ba7 0x375e2018a709bab 0x25a2555c22b1555 0x16d26ecc25d04b6)))) (q (q (q (w 0x35426edc37706e2 0x19246d14d5187e2 0x43400e87689b47 0x1da613182690222) (w 0x7326eeca4f14ed 0x28ac27a4ddf8046 0x378e259845c9bc3 0x18e26f2c4410bb9)) (q (w 0x31e26f3c25d04c2 0x37a649f84bb0aaa 0x13dc27c848b1939 0x37b62ef86389bd7) (w 0x18e255bc2b1156d 0x19146a24def84ce 0x149c1ac854c9be3 0xec419843598a46))) (q (q (w 0x36f22a6c5b3136a 0x37ce32d8dbd8242 0xc5a48dc4cb1235 0x287c27d4df58566) (w 0x13ec2608a1e9bef 0x17ac4ee44c189f2 0x17046f285c49bf3 0x140e3bd85031bcb)) (q (w 0x37ee32d86630d36 0x18e26fec5091525 0x1cd42814dff8bca 0x1cd62c285b28a07) (w 0x2d22589c4211625 0x114c2a64e018346 0x17540698c968a9b 0x380e49f84f6992f)))))))) (q (q (q (q (q (q (q (w 0x3702702c2b71b7d 0x106465f4dc18c9e 0xa2466b8ca0997f 0x1b62650c1c31866) (w 0x335c65146d984ce 0x381e28085c49947 0x35f2704c2db0c79 0x197a652ca47194a)) (q (w 0x17b46534e0b802a 0x3212653c5f517ae 0x281a706c5ed04ba 0x11142ed4e0f883e) (w 0x1452708c60b0c22 0x107c2da4397872e 0xdec1ea441f8aa2 0x23143a685689c27))) (q (q (w 0xa2270bc5011c2b 0x252a70cc25d04c6 0x1e0c6574e1b83be 0x2cca3c1c6490a82) (w 0x287c27b4e1d9816 0x37ae0cf8dea9c3f 0x1f6a710c2a719dd 0x1adc1234e23852e)) (q (w 0x337666e815a8d6f 0x23c25e1c1eb1785 0xccc29d48f18c82 0xc7c19184689c4b) (w 0x6dc10c80949c4f 0x1ada714c21d00f6 0x326235bc1b10182 0xccc1ea4c998126)))) (q (q (q (w 0x38b611183089c57 0x3522171c6d105c5 0x24c10d46d183da 0x1eac1f587b49a93) (w 0xdcc24b4c7598ea 0x189c3128453092f 0x27641cf87c09c5f 0x276450a87c4873f)) (q (w 0x28263208a0893b3 0x19043f8c5ed0fe1 0x1d942598a48942b 0x224c2c2888e9493) (w 0x38ce1998c049c63 0xa2a71ac2e10cc5 0x119271bc641054e 0x294c5508ab5093e))) (q (q (w 0x295c169449f91ee 0x38e602f813094af 0x1d5271dc11d0fd5 0xbac5cb47558ca6) (w 0x37766ee8c16972f 0x182271ec2491c6d 0x6d2289c5170a26 0x1826372829d05ba)) (q (w 0x95c6a689650011 0x19a460b4e3f8c82 0x390e5cb86269c83 0x1b9c4ba83930951) (w 0x4c2722c4b1118a 0x35ba723c003000a 0x1409b4e498492 0x4a440f4e4b8006))))) (q (q (q (q (w 0x393e072810c9c9b 0xc8618f83211605 0x39464b28a090011 0x4bc729c12d0011) (w 0x23ae11e88ea9cab 0x34726dcc6411b71 0x190431b86390ada 0x12a41ae84a69caf)) (q (w 0x258615a896086bb 0x193c14b84750c21 0x396e19d85269cb3 0x1fba72ec2eb0fc1) (w 0xa5c4374e239c46 0x10c42e24e5f904a 0x217446c4e61847a 0x1742731c80110fa))) (q (q (w 0x24643ef4e6584b6 0xa8e36182a29ccf 0x1f7a361c1b718e1 0x12cc53b4c7182e6) (w 0x49c1c284aa9cd3 0x39b60b987dc9cd7 0x223a737c11b02c9 0x1ca2738c88b1af2)) (q (w 0x1e7a394c381023a 0x3212739c17302fa 0x9c0874e7585e6 0x97413585d09cef) (w 0x5cc53e45d18c82 0x39ee0b787e29cf3 0x3212524c1731491 0x25940984e7d8bce)))) (q (q (q (w 0x38bc31c4e7f85aa 0x5fc0bc87c49d03 0x127e23b849e9d07 0x3a160bc81730f75) (w 0x2112743c33b1109 0xaa40c74e898252 0x3a361c78d589d17 0x3a3e0be81790f39)) (q (w 0x24e44d5894511fd 0x2f8e17a8be291ff 0x7ca748c449165d 0xfac46941f38b0a) (w 0x21b41f687b69d27 0x3a562a088cc87db 0x1dfc1f883f71d21 0x19b46c58a5311be))) (q (q (w 0x3b45264e918a82 0x1e7c1fe87ea949b 0x3a6623b87c29d2f 0x2bc05a83710089) (w 0x32461d28c909d37 0x371a649c2631925 0x132c7004dc78c9a 0x34d60668d349c03)) (q (w 0x1a72657c645195d 0x6bc69f469d835e 0x12f60c884bc9a7f 0x2cba394c16f0e51) (w 0x17dc2e74b2f8a26 0x17e46a64e9d8a12 0x244e2fd89129a9b 0x120a485c5f11215)))))) (q (q (q (q (q (w 0x17ec65044838c8e 0x29762f28a5c9943 0x217a4d8c2a51361 0x3a5a74fc31f180a) (w 0x3a5e52988d30966 0x8de17982371a15 0x2a52750c33306f1 0xa946404ea3854a)) (q (w 0x9f613e82d29d4b 0x22fe27d88bf0931 0x2942753ca37084a 0x5d43cf4ea988fa) (w 0x3ab60b78c169d57 0x1faa757c4ad1bd5 0x29c427d4eb182da 0x2a040b68eaa9d67))) (q (q (w 0x13dc2458bc49503 0x3ad61f78daa9d57 0x28ba75bc47d0f9d 0x9540044a2f823a) (w 0x3aee23a88389d73 0x58a000c00113b5 0x46c55049db98b6 0x3afe42287ef1d7b)) (q (w 0x252760cc5b1541 0x376c0214ec39942 0x39cc73d87ac9bb7 0x39ee1168a309ce7) (w 0x29f43f34ec5812a 0x29f43f74ec7907a 0xfec3724ec9908a 0x3b2e75887d087f7)))) (q (q (q (w 0x582766c16d0fc5 0x22943c24ecf823a 0x229602a869c8f0b 0xf5a1fdc3f507f5) (w 0x5b43f64ed1841a 0xa9455d4ed38fa6 0x3b560b58aa09577 0x3a941248d6f0232)) (q (w 0x3b5e49f863a9d4b 0x8741878899195d 0xf7447f8c749133 0x3b6643b88ff91a6) (w 0x11d44228e790fdd 0x3b2474a8ec69cf3 0x8ac6814edb93b6 0x226276ec095034e))) (q (q (w 0x21cc43d88df0bb2 0x26dc668816b11fe 0x33440b58ed91222 0x3b745f182f5062a) (w 0x226468148ff854a 0x21cc46f88998bb2 0x64c1558e9710f6 0x23fc0ce8911136e)) (q (w 0x3a5c43b42ab82d6 0x23fc0ce81930556 0x19a473c42ab82d6 0x29f43f14be391ee) (w 0x19a40b58be31072 0x11d443b4be391ee 0x2f8c1554e799126 0x64e75288ff0326))))) (q (q (q (q (w 0x2262155ca2f1aa5 0x3b2476388c70522 0x19a445e89b71db6 0x5ac47b89391222) (w 0x66c0b58ec10336 0x1eea44cc1931d4a 0x5ac75f847d1d7a 0x66c0d088991992)) (q (w 0x21120c9cea50326 0x87447348999d76 0x64e0c98ea291ff 0x254517c22d1a09) (w 0x64e5ad819317c7 0x13e418c86d30c75 0x26ea74bc4c305ea 0x32c6744ea582fa))) (q (q (w 0xa2410582d29d7f 0x21c6d94ec18492 0x3b1e1f58daa9b67 0xb52044c0891a45) (w 0x2abc41b4d239d72 0x3b6617b81589d93 0x32ba76dc8f51ad5 0x2fbc33188ad0412)) (q (w 0x237c14e84490dd2 0x150444d889d1d2a 0x144c49c8a190ebe 0x384276ec66d0efe) (w 0xfdc76e4dad9b5a 0x11d46c58a5307e2 0x2412a8d6e9dbb 0x2b642dc84629dbf)))) (q (q (q (w 0x1ea404783d90666 0x3a4c4dd83dd1092 0x1c8c46f8e911b16 0x226c47b8ab50cda) (w 0x21342a089391432 0x119a2dccedd08ea 0x219c04783d90666 0x3a4c55a83dd11ae)) (q (w 0x16e423a88f71b16 0x31c22dcc0950326 0x5fc4ce48d782fe 0x21224ddc47508ca) (w 0x2ed45bb4c7182fe 0x173c1f884ff09ae 0xce42148441165e 0x144c2a0846708ca))) (q (q (w 0x17e42db85d908ea 0x1dfc3af87231376 0x1d3447b8ab50cda 0x24e450c889b118a) (w 0x110623a88df0a82 0x110426bc17f109d 0x226e1778d228883 0x11062dc81930881)) (q (w 0x16e64288d271091 0x2e4446682dd0a89 0x151633686d5053e 0xfe445686090611) (w 0x26e33686d50136 0x1cc0c880e502ad 0x15143e8809b0f6a 0x294c6c584ad095e))))))) (q (q (q (q (q (q (w 0x39e443e885d1002 0x4a44818e451db6 0x210447b8669099e 0x22140c988531c92) (w 0x3740c88ed887f3 0x151404d87d10f6a 0x200447a8903095e 0x23dc334887d10ba)) (q (w 0x294c6c5839b095a 0x64c42984cf1cf2 0xfe476f88410012 0x2a820c8c441110a) (w 0x5fc0c883f98232 0x6460c9844110a6 0x22d2220c4310949 0x215c72488f70cd2))) (q (q (w 0x5fc1fc81930322 0x6460c9819110ae 0x17122a2c33b10d9 0x2e32304c1b10366) (w 0x21c4a548f580d2 0x26ee2188e069207 0x2e742338545110d 0xd041aa87008a8b)) (q (w 0x2e7423384651006 0x144c5c6cb9d110e 0x362c55a88bd0962 0x11c47b893914a6) (w 0xa747164b9188ea 0x381e50083309a47 0x243a5c8c6a11721 0x12b41ee89ed14c6)))) (q (q (q (w 0x24e45298d8b117a 0x17141aa824294c7 0x23dc55a8431180a 0x2ec28089391382) (w 0x20f40048843107e 0xcac1d388ca8177 0x1eda121c78107a6 0x240403d809b1296)) (q (w 0x2ec5ce88551006 0x12bc25885131d3e 0x234c3bf8669156a 0x7e433688f714a6) (w 0x25423a819104e2 0x298c0c98e491722 0x381a04dc19108ea 0x26a531c32f080a))) (q (q (w 0x1b5444b409b8d42 0x2ec410b48978cda 0x35606a8ae69723 0x1fb2573cc6d1091) (w 0x23dc55a84b3173a 0x240978bb194a6 0x4b45d84d8b8136 0x2ec623a809b1b16)) (q (w 0x26c09b80471719 0x234c1cd88f7156a 0x19b43bf851314a6 0x21225c6c4751762) (w 0x1a7e42788550d3e 0x12bc74f8aaf0175 0x234c1cd88f7156a 0x19b43bf851314a6))))) (q (q (q (q (w 0x2e3423a800704e2 0x6ac6c440bb9762 0x1c8c38784a88a27 0x2d9c23a84ad09b6) (w 0x2ec2c2857306f6 0x644286809b0232 0x19c02f86548137 0x26e350809a8177)) (q (w 0x175e06880d30bad 0x34a234fc17f0d3d 0x2e36424870f8a02 0xf6405b803f069d) (w 0x5ac34f808f0826 0x133c482822f1d06 0x26c0c984750d42 0x3a5a04dc191012a))) (q (q (w 0x7046dd41918336 0x2ec60bb87c68d3f 0x15d24e1c9c313f1 0x87410a4d8b98aa) (w 0x38b66a085789c0f 0x189a722c47d0f8d 0x2b92724c5f11cca 0x323c2e94e6583d6)) (q (w 0x43c1328114991f 0x3a7e4ec88209d2f 0x3b660bd81710f3d 0x293c76dc129094d) (w 0x364c3e44edd9162 0x31c44314d939d1e 0x3a3e0bf885098e3 0x5dc3e44edf90ea)))) (q (q (q (w 0xbc46fa4ee19096 0x1f7c0b687c49dc7 0x3b9e0bb87ba9dcb 0x32f2454c8a91b2d) (w 0xeac3cc4ee9949e 0x3bae20e84fa8f33 0x3bb614c81b904f1 0x3b9a777c19b0981)) (q (w 0x107456a4ee782e2 0x21240bd87aa95ab 0x2124324886e9de3 0x25f46ce88529de7) (w 0x1b3438b8de292fb 0x5c43f14d9d8852 0x1d2a46bc8d71096 0x58a77ac2c5043a))) (q (q (w 0x8bc5d449439286 0x3be62c28ba89def 0x214a5e6c32b1799 0x21aa77dc64b0c9e) (w 0x222a77ec86f0c8a 0x21ba77fc88f0c8a 0x3baa780c8630c8e 0x19144424eeb8346)) (q (w 0xfbc3dc4f039112 0x36946c94f058c8a 0x23f44294f0782d6 0x3b967738ee491fb) (w 0x3c263f0816d0f8d 0x219c412829b1d29 0x1fba785c86f0f8e 0x2422786c7d519f2)))))) (q (q (q (q (q (w 0x94416a49099786 0x22e60e288b89e1f 0x394a774cee902c9 0x3c46479862100ca) (w 0x24265e18e531211 0x3192729c4ff1869 0x3c4e182821d05b6 0x214278ac17b0f19)) (q (w 0xc2278bc7df1bba 0x5fc43d4f139e26 0x3c6e0bf88269e33 0x29661748a5917e5) (w 0x3c762c284c91195 0x59c13c821d1ba1 0x1b6c474849b0612 0x24010821a9ba3))) (q (q (w 0x31da78fc25504fe 0x390447b4c778042 0xad40d289269c83 0x33f4311862b0c82) (w 0x106c62585550c5a 0x24fc25d84c3091e 0x35e44484f219af2 0x185431a4f238c96)) (q (w 0x100c07484f5074e 0x35e4320893f16ea 0x287a792cf2310f2 0x24fc3798f279706) (w 0x193443c8891081e 0x3c9679288550c9e 0x12a2790cf211035 0x3ca667c837b149e)))) (q (q (q (w 0x263a795c58101d1 0xf4c1eb833300f6 0x13d43208bba9e5b 0x3c8624785551e42) (w 0x27d42c58b6b0661 0x3c9c49f84f50c82 0x18aa790cf21127e 0x3cbe31c85a704c6)) (q (w 0x24fc2f58f318c6a 0x3c844e784890836 0x3cce2498bca9e43 0x119279ac48f12b1) (w 0x5d44c74a97952e 0x177c48e89589e6f 0x15544bc491d8be2 0x3cd448e49598be2))) (q (q (w 0x189c1318dec923b 0x247424485f10bc2 0x247604186b68bc3 0x3c824bcc1750f51) (w 0x47c49745e18bc2 0x2bae50c8aea925f 0xdec1df86f70eea 0x3cd64a384688eeb)) (q (w 0x12fc49f8a1f12b1 0x188c2aa893e92b3 0x374e2f88dd29e73 0x178679089590bc1) (w 0x20dc41f8ddd0fb9 0x36ac4bf81669bbb 0x377e6ef821692ff 0x3cee32084e90c4d))))) (q (q (q (q (w 0x363a6efcddf0429 0x32c279ec1631162 0x1fc4bf4f3f8566 0x21b44438d3b12ff) (w 0x38b269dc7b71122 0x17b46424e2d83da 0x66c4f78e2d1e83 0x190c79f830f1af2)) (q (w 0x3d0c2728bdc9e87 0x120424286e89e87 0x1216356881a8903 0x3b0a36bc4150dad) (w 0x334c3134ec3843a 0x229c0b24f458552 0x13ea453c11b030a 0x3b0c183454d8a9a))) (q (q (w 0x13741d085a29d87 0xe861f887230ebe 0x3d1e1ef84b109b9 0x29ba7a4c2270f6d) (w 0x3ca669c2a919a6 0x1b7a7a5c003000e 0x29fa061c43f0186 0x12b450246df8bd6)) (q (w 0x3fc05e8162940b 0x191c23a8a8e817b 0x2a3e1e9886c81ff 0x21540b98cf50fd9) (w 0x5e43e94f4d82fe 0x369440d4f4d9e9a 0x5360a680b09e9f 0x3d3a054c0a902b9)))) (q (q (q (w 0x5a27a7c2f102d6 0x320c2544f5191f6 0x3d3c0ba87b69ea7 0x382a7a7ced30fa6) (w 0x119c13c81b5018a 0x2ad424d854b08ca 0x23e447b863f119a 0x5bc2424e0b8c8a)) (q (w 0xc6c18b82f10fda 0x3d3c15882f902d6 0x12140bd8854890b 0x12f43f64f4f8f6e) (w 0x21547a6887902e2 0x34627a7cf4f090a 0x5dc3e94d19800e 0x121624288551e9e))) (q (q (w 0x3d3e0cf8a7109f9 0x16142c0840517fd 0x11d450a88949eab 0x3d5e43c846b19aa) (w 0x3c8e3238f231129 0x227acc1c111dd 0x356a7adcd490122 0x5d43e24d5b84aa)) (q (w 0x1d763ae83c09ebb 0x3d7e2e28b7b0955 0xa3414581c11d71 0x3d8e0f68ae49ec3) (w 0x31a27b2c4991599 0x2f0c7164f678386 0x3dae79a81689ed3 0x3db677d8a6f1309))))))))) (q (q (q (q (q (q (q (q (w 0x251413d86c308d1 0x3b5a361c6410cca 0x261276bc5851df2 0xe140e44c0f981e) (w 0x12a46f281bb086a 0x1c5c4e085231bc6 0x1b2c36686c911b6 0x215411e89f90a02)) (q (w 0x17fc428850b0ba2 0x212c42387f7130a 0x1f7c08f884f05b6 0x367416241c985ee) (w 0x15dc28681df0ba6 0x2fe408f81c90ae6 0x27d431387df095a 0x9ac13182f704ba))) (q (q (w 0x16042d78c4b0a7e 0x212c77d89850c82 0x189a0e4cc0f05b6 0x9ac13189f5113e) (w 0x1b2660789850c82 0x72c10786950999 0x2fe44108e191412 0x27d441a86270392)) (q (w 0xbb4135826304ba 0x1b242d985811896 0x19044258efb181e 0x10c462041c9930a) (w 0x11720e5c6410852 0x97425681cb1466 0x189c235864f0fc6 0x2e24499864104c6)))) (q (q (q (w 0x312c31b863505da 0x724327864d10ee 0x7264c285ed130a 0x722365c7750a19) (w 0x2c343f841c98d92 0x46c54f46c98c82 0x251c6924775847a 0x2f742e882f71e7a)) (q (w 0x38bc235850b0c72 0x303e320862714de 0x20e46b781191659 0x18e40e584ad1dba) (w 0x3664607826304b6 0x161436487c902ee 0x212c32688770b16 0x1c020e5c1c9130a))) (q (q (w 0x13641bf838506be 0x1c8c25484a70202 0x1a2c00a89750cfe 0x250c53d868d0d1e) (w 0x288a1afc47702c6 0x21341af81190252 0x3bec2c288510fee 0xd7e0e5864f0392)) (q (w 0xd7a26cc23d153d 0xa447418639095a 0x208415a87c504b6 0x72c32789850552) (w 0x21521afcd9904c6 0x158c5ce84ff148a 0x1c5438989f3128a 0x1c644748a7c8d93))))) (q (q (q (q (w 0x1f7c0c184311bc6 0x207417b883510aa 0x38bc198863917ba 0x2c342aa850b0f8a) (w 0xd7c31386251eda 0x162c4c286411b32 0x193c0e48efb0b0a 0x14d463641c98396)) (q (w 0x21420e5c6410666 0x320c2bd84ff0ac6 0xf342ef80c91d3a 0x2154573833d066a) (w 0x11945ce84670852 0x1a34347874d128a 0x21243fb884d0c82 0x30121afc1c90996))) (q (q (w 0x4747334a23956a 0x26e442a4a7b8252 0x97453d85d30d92 0xcc422a844b0c72) (w 0x21442bd858b0702 0x212432087350b66 0x139c270846b0996 0x16a44fa46c98392)) (q (w 0xdcc0e484e10d92 0xbdc67c87de8d93 0x122431c87c506be 0x1b244be861b0926) (w 0x1b260e4846b09c2 0x303e32085ed15d1 0x129a620c97d0d92 0x1a340dd89751ea6)))) (q (q (q (w 0x2084692ccf91286 0x1fc415487c51dca 0x189c08e884f0522 0x18b43ef83530aa6) (w 0x310425684c3127e 0x21243fb884d0c82 0x25f436481c90996 0x17b436c86269883)) (q (w 0xfbc2e44d9d8c82 0x25f46208d9c8b93 0x2bac4514c418d92 0x5bc3c68f170d1e) (w 0x474265884900fe 0x252575c1c90fbe 0x2b9c57587a91dee 0x24fc25f8551109e))) (q (q (w 0x132c4fa84ad0986 0x2bae620853f0392 0x32446d86fb10a9 0x213c573850b0e2a) (w 0x18b43ef855114ee 0x12b426184bb127e 0x72426588490c82 0x2bac2c288510a7e)) (q (w 0x11f44a446fb9882 0x1fc3d48f4f0f8a 0x29a42dc4de39606 0xbb422f88350852) (w 0xcc42f7863904d2 0x162c6f18ae70aa2 0x21242c288510702 0x72427e816b0996)))))) (q (q (q (q (q (w 0x1bec60788570b4e 0x1b263648c4115d6 0x1f7c575cb970c71 0x4a408e8a7b106a) (w 0x1b2637d86c90232 0x1f1437dc8e919f1 0x20842df82af0ee2 0x2e5e31189c90bb2)) (q (w 0x138450f861f1845 0x13fc2db850f172e 0x14ec0db88490396 0x2b9c32086c90666) (w 0x28ca5cbc1c90996 0x230c31185b908d6 0x19045cb88550bbe 0x132c57383330d92))) (q (q (w 0x177c54e4a338392 0x28cc214843110aa 0x3b944a44a338c82 0x2eec0e4846b0926) (w 0x1f7c36486411466 0x16bc27189f49467 0x20d254ec6c90392 0x31bc4108855138e)) (q (w 0x13fc0ef82a70192 0x33e42b185670f8a 0x1c6438a88e913e6 0x18e425684bb0952) (w 0x21441c0826304ce 0x25f454e857b0b0a 0x212432082911466 0x271e3ef81c90996)))) (q (q (q (w 0x3240e58c2510a9 0x1c544f9856309fe 0x12b425d862d0952 0xe042bd86c90c82) (w 0x212454e858510a2 0x16e2519c1c90996 0x10c40e5846912ee 0x132c42488550a1e)) (q (w 0x158a0e5c6c90392 0x10a427f85b90ea2 0x72c2f385d3148a 0x21441c08a331bce) (w 0x190454e857b0b0a 0x1d460e484cb1092 0x12243e2835f19f1 0x18a423584e10926))) (q (q (w 0x1f7c4e3875112fa 0xd7e36481c90c82 0x2da23a8c6411821 0x1d4460784c30c3e) (w 0xd7c0e484c30d92 0x18e42f381ca8d93 0x25f454e858505ee 0xd7c0e484c30d92)) (q (w 0xd7e17b8aea8397 0x47441a87df0986 0x7240e581190252 0x1b264e18c368397) (w 0x1ee4234894716ad 0xccc27e816b0332 0x22242a8853515b6 0x10c4287876b0a02))))) (q (q (q (q (w 0x273c2af83810662 0x224c4378bd5112a 0x17b42f385ef1c62 0xbdc2bd86390bb2) (w 0x132c32084c313ea 0x72c32686490392 0x1f540cf87b88ea3 0x2b6c67c878d09fa)) (q (w 0x1c6444488e90aa2 0x10c43b584ab0a02 0x225428789cf0662 0x4742ec85e70bde) (w 0x1dae437838116ce 0x270e25581e50e01 0x12dc3638975058a 0x3ba4346833d066a))) (q (q (w 0x47403f878d1606 0x173c44a49c78702 0x158c214843109fe 0x1a344ba874d0956) (w 0x10847a787d519f2 0xbb442289c70f72 0xe043b5863905b6 0x27d42bd858b1c62)) (q (w 0x474440880510de 0x77c2a1888e8ed7 0x1f543908d8314d6 0x16bc503884519e6) (w 0x98c319826905da 0x223a2a1c4ad05b6 0xcec21887390a02 0x14fc444889504b2)))) (q (q (q (w 0x16bc50385d90bce 0x159a4e3c86f0c6e 0x27cc3dc80951c36 0x3ba438a807b00fe) (w 0x15ec718838114ee 0x13942718543138e 0x19043b584ad127e 0x5c408e84cb10de)) (q (w 0x150e32686490fde 0x303a38aca4f0955 0x162c319876b943e 0x7240e587510a86) (w 0x28ce2708d9c938f 0x72c3a8854313ea 0x24fa4e3c9c70392 0x291631d84e31896))) (q (q (w 0x287c3b5862d1e71 0x271c522858b0c82 0x1d440e581c90a86 0x1f44692882e8a87) (w 0x21f440087f10552 0xd4c2a988850522 0x18b449f86230c4e 0x21ac32084ad09c2)) (q (w 0x173c448476b8996 0x158c5ce842909fe 0x25d43a689450956 0x222c346868f0702) (w 0x287c3e8858919f2 0x1904607846b0926 0x17b42bd84cb10d6 0x15cc445476b8ed6))))))) (q (q (q (q (q (q (w 0x16fc1bd838109fe 0x271e4ba89d30956 0x10c44e3868d02c5 0x271e2ec85df1122) (w 0x1dac4e38a330c69 0x1fac4be886b02e2 0x132c3a885431c76 0x7260e5864d0392)) (q (w 0xe320e5c7550a29 0x17d4563438d874a 0x1d4664580948a87 0x1d56366866902c5) (w 0x73400e8b8b06f1 0x29164f380949467 0x190a54ec8e916ad 0x26045ab4ac78392))) (q (q (w 0xad40d2498180fe 0x212a5cbc0a715d7 0x304677d88770c9a 0x211440f8da31069) (w 0x171c31b82ed14d6 0x8344ef850d13e2 0x246c0b584ad0466 0xf641bd8ba9043a)) (q (w 0x281c5d38243145a 0x103c0e486f3127e 0x20d2620c97d130a 0x25ca692c8450c92) (w 0x2252620c9851882 0x17546f1c8550c92 0x117270dc4290862 0x301e32487ef180e)))) (q (q (q (w 0x301c3ef8a6908b9 0x246c0b584c3095a 0x1bcc25f87810666 0x25f44c2840f0392) (w 0x119c302852494d3 0xe141bf87010376 0x1c3438c87410952 0x3242fc8821181a)) (q (w 0x213c3ef8855023e 0x21343fb885110ae 0x1816285843106a6 0xb0c36686690ec9) (w 0x19243f782df023e 0x29a470d823b0c0a 0x5ac25d84c3095a 0xd1428583331236))) (q (q (w 0x1bcc49f84bf0f02 0x25f44c2840f0392 0x305454281308c0b 0x261420781c905ae) (w 0x130c3028d2512fa 0x31042c286330c5a 0x18164be89850de6 0x23d40fb820d19c5)) (q (w 0x1e041b48d690c0a 0x12fc49f8c410b0a 0x26144be840f0de6 0x3b440fb46058392) (w 0x24d43a0c8f5071e 0x24d60e484bb097e 0x17ac534c6d90c55 0x2a162d685ab13ba))))) (q (q (q (q (w 0xcac2c583a51e55 0x24d46088a850e82 0x184c3b949358392 0x30442c585af0c86) (w 0x301e0e484f50e82 0x24d46038a850471 0x12ec5ba49358c0a 0x304420484030662)) (q (w 0xc0488d12950b 0x129a0fac1f503f2 0x1a3416a89750232 0x24146c381670476) (w 0x301e218821900f6 0x7dc58b80031a25 0x84415a8c0683ef 0x269c1c789e50caa))) (q (q (w 0x3c94315829103ee 0x2b0c2d385f50be2 0x12b40fa8cb50c66 0x17ac202840b0392) (w 0x24d420789dd0dbe 0x213a0fbc605150a 0x7d258bc8730c9e 0x277436f81f717ba)) (q (w 0x7de30281c9150a 0x162c2aa838f01d1 0x29942d985b511ea 0x22443268854950b) (w 0x1814649862a980f 0x16fc5f5876e9883 0x2fae44588850a02 0x1ce43b685911b69)))) (q (q (q (w 0x214442785010b7e 0x17642188beb0c9a 0x311c4bd8c071882 0x1e041c783331316) (w 0x13d425f81df11ea 0x24d40fb8a851822 0x1e0239cc1c90c0a 0x12fc39c86ff8dfe)) (q (w 0x7dc5428c1109ea 0x7de30281c9126a 0x1ce62568edd1069 0x1ce43268edd1081) (w 0x2540b584ad03da 0x25cc2f88c070862 0x18140e484f509f6 0x18aa39ccc1103ee))) (q (q (w 0x17cc131876d97f6 0x136249ac6050392 0x262e4208129052a 0x298431a856f1269) (w 0x17ac0fb84bb0c72 0x304420484030662 0x24ca39cc6050e72 0x15cc1bd8cb5125e)) (q (w 0x29843ef892f93de 0x12b45c4893f05b6 0x16140ef89ed0c6e 0xcc42c08762926b) (w 0x24d42f5876393ba 0x24d62c28cf70392 0x1f8a3b1ccf70ec5 0x24fc16d8a61125e)))))) (q (q (q (q (q (w 0x27b431b84ad1712 0x77c0e487630bd6 0x181449a864f19ee 0x7de0fb87390b0a) (w 0x1ce636985ad14d1 0x1d8e43a864f10a1 0x17d4497cddf0129 0x215426c8820926b)) (q (w 0x21e426c882694d3 0x190a534ca690c9e 0x1b7c0fb81c9126a 0x101419885eb0e72) (w 0x132239cc6050816 0x25aa49ac62b0b4e 0x30b44ef496b823e 0x7dc30281c90e72))) (q (q (w 0x162c2aa8b348e73 0x1cd42d98a650b6a 0x16a430e8636950b 0x4a4534461d950a) (w 0x96c1698933120a 0x98c30e897b17ae 0x1ce414881c903ee 0x2e5c5724a698c0a)) (q (w 0x29fc31183470bea 0x161431682330f02 0x12fc49f8cf70aaa 0x29a4379891b0986) (w 0x181439c8a8503ee 0x193c41043478392 0x16a459c491b904e 0x2cd61d289f494d3)))) (q (q (q (w 0x143459889df071e 0x29a467b858101d2 0x1ce45428347148e 0xd1e0fb86050392) (w 0x1ce62528c0d0e31 0x1ce43f54a698fbe 0x2fec1bd8a690c9a 0x17b4313862b0be6)) (q (w 0x18145238c070862 0x5ac27a84c3095a 0xd1c60881c909f6 0x13ec57586048e73) (w 0x304427a87390986 0x2c3a39cc1c9068e 0x2e846034a698392 0x27bc2f88b730af2))) (q (q (w 0x1d943468975158e 0x17ac0fb87eb1c76 0x24dc0b584bb0c0a 0x1ce420484030662) (w 0x2ce61a3864d1822 0x20bc60382ef1315 0x19342fa85f10c72 0x29a653486b09317)) (q (w 0x2ce40ca87d11316 0x12ec30285eb0c9a 0x100c198893702d6 0xd1c60887390812) (w 0xcc453486049317 0x304439c84090806 0x1d544fc4a69868e 0x301c16d8a7b1232))))) (q (q (q (q (w 0x17d42f886391042 0x12ec30285eb14d2 0x100c198893702d6 0xd1c60887390812) (w 0x1c543b247559316 0xdec2188a69823a 0x17c45b98579180e 0x18142f581f713de)) (q (w 0xcc449b816b0976 0x304439c84090806 0x262c3aa87df068e 0x301c74e8a5c83ef) (w 0x1d5660884290862 0x7dc31384bb16d1 0x102419886050bd6 0xd1c60887390806))) (q (q (w 0xd1e482816683ef 0x18aa0fac1f5125d 0x2152302cd99056a 0x304239cc8790c9e) (w 0x21424c5c97d091e 0x262a59cc88f0c92 0x2dce0fb81c91816 0x2525cbcb410129)) (q (w 0x11ac4c74ba18436 0x1ec516833303ee 0x24fc27c816b07ae 0x261420781c916e6) (w 0x2fae11d82c6945b 0x122407486d70661 0x83c64d4c0d881e 0x29bc13182331bda)))) (q (q (q (w 0x162c198845508a6 0x153c2f98f550b02 0x28b407483d7150a 0x8ce0e481f716e6) (w 0x37b4616c25d0ba5 0x17cc2a785350a1e 0x311e0e4873c9883 0x30ec413864f1229)) (q (w 0x163c5ee82a91266 0x126c14885190bfe 0x14dc60281b70e1a 0xccc623850f0e72) (w 0x153c2f98a6f1882 0x10145ff889f08d6 0x7dc4ee844b08aa 0x1ec56b83469883))) (q (q (w 0x16ac04a89e50caa 0x31044ee846b147a 0x303439c84310466 0x7240fb8b73145a) (w 0x17c42e74347958e 0x3104285834713cb 0x27745ff84550896 0x28b46068233080a)) (q (w 0x8ce5b981f70392 0x3cb21a3c1351821 0xd1c610816b08d6 0x25f40fb84890392) (w 0x8ce1198c1116e6 0x25f4531840f1665 0x12246084347930a 0xe245ff833112fa)))))))) (q (q (q (q (q (q (q (w 0x28b61198b7303ee 0xccc29085910ac5 0x1c244e288db13e6 0x1404521846500f6) (w 0x5ac1e68c070862 0x287c27c8b31074e 0x7246088853030e 0x2fe4427837b08d6)) (q (w 0x21445b981f70466 0x186c2174591945a 0x162c217c5af034a 0x103c2498a1f09f2) (w 0x7dc1198bf90392 0xe3a56bc59116e6 0x724606cb311706 0x2dcc0fb823317f2))) (q (q (w 0x1f7a64dc591145a 0x212c0d588c902ae 0xc02e80bb0f8a 0x101422b848d071e) (w 0x2b5c64d83dd11c2 0x8cc5fc81c90b22 0xd1c5168b7303ee 0x8cc5b981c9145a)) (q (w 0x28b45318b3280bb 0x7244c2897d081e 0x6921a3c23316e6 0x124c217440585ee) (w 0x7246108b7317f2 0xd1c0fb8a1f074e 0xbbc31b442f8466 0x22c42df88410bb2)))) (q (q (q (w 0x1c3438288e913a6 0x10c428081a5173a 0x10bc442888b180e 0x30841d3816b079a) (w 0x7245fc8a2d143e 0x19341198b7308d6 0xd1c0fb849300ba 0x2dcc0fb8489026a)) (q (w 0x25145ce4135868e 0x158c2bd8a3c885f 0x1ce4280842f0e9e 0x238422a844b13ca) (w 0x2c5c1a3837b08d6 0x21d428581f70466 0x4d402e864f145a 0x30445fc8a2d181a))) (q (q (w 0x7dc0e48347026a 0x29ba02ec23316e6 0x162c198845516d2 0x3044620858117f2) (w 0x8cc5b981f7130a 0x4a4583413580ba 0xd1e5ed8d250862 0xd1c22bc73d1bc5)) (q (w 0x18c20783d90666 0x1224516838f12fa 0x724197845508a6 0x8cc1bd81f708d6) (w 0x27d2031c13500ba 0x12645388bf9074e 0x4d41198b7303ee 0x193441a406380c6))))) (q (q (q (q (w 0x19343ef41f79082 0x35c403142338fd6 0x1f1202ec05d026a 0x301a031c7d10c9a) (w 0xe9c03d83cd1486 0x252419983d311c6 0x287c36b8233023a 0x5ac27a846b0912)) (q (w 0x72402e84f90332 0xcac1978498826b 0x164605388e2868f 0x107e198841f06ce) (w 0x1e043a7c3331291 0x18e41768d250252 0xd1c5ff841f08aa 0x13d4235813512fa))) (q (q (w 0x72427c819f02d6 0x2ffc1c7413580ba 0x350c196832f1662 0x72427c84f512fa) (w 0x16444da4347826a 0x25f41a3849906ce 0x72427c819f09ea 0x10c4603434780ba)) (q (w 0x350c1d383cd083f 0x58c347894508ca 0x664119811d02d6 0x17424784890662) (w 0x4d41a38f2708d6 0x4d60e484f509f2 0x162c0e48e1d0311 0x18e41318a6f0b0a)))) (q (q (q (w 0x261460889f51b32 0x16a45424347826a 0x18e413183470c56 0x261460889f51b32) (w 0x304209ac1c9026a 0xd1e02e84130822 0x16d424cc22f0129 0x126454245918aaa)) (q (w 0x304402e81c9068e 0x29c1ec48c9930a 0x252053c5b3174e 0x1e041b484bb19fa) (w 0x249c05384bf0b0a 0x4d4464893f1816 0x1760e4805d068e 0x10a4218890b180d))) (q (q (w 0x58c3468975094e 0x2fea053c97d095a 0xdec603897b0aa6 0x7dc76e8a6b0862) (w 0x30840b5811d014e 0x25f419882331316 0x12ec25f84c300ba 0x72409a84ad1192)) (q (w 0xda43c0405d868e 0xd1e4748f3c826b 0x174424864f10c5 0x15ec5be87089193) (w 0x140419d8b5d0bd2 0x10d41208f5e91c3 0x7940f081ca886b 0x4ae09584348397)))))) (q (q (q (q (q (w 0x2324608846b11c1 0x794627873883cb 0x193c3ef41e5930a 0x1d8c28581e4886b) (w 0x4f448741e5962e 0x30444c281c903ca 0x2b6c39e850e827b 0x4f42f9854f121e)) (q (w 0x30444c2805d0392 0x261412d896e827b 0x2d745e78b1683cb 0x1d8c464846b0af6) (w 0x1ce402e841917fe 0x32fc225845513ca 0x28f44c28c11027a 0x2386608813d197e))) (q (q (w 0x2ffc2878c470a15 0x304409e841911c2 0x10645b684228833 0x17409e889f06da) (w 0x4f450f8b38827b 0x17450f8ef286db 0x3c846f14419827a 0x192450f88888847)) (q (w 0x2f12470c13d109e 0x13cc27681c9147a 0x8f454b48e3827a 0x19241cf8833145b) (w 0x4f420a8a1e947b 0x1f7c11e896a94c7 0x349451e88211d3e 0x14e40db82ed05ee)))) (q (q (q (w 0x244c21889510666 0x16dc287863905b6 0x4f427683dd08d6 0x115453885a708ae) (w 0x13b42798bc50702 0xdb420c8a630392 0x4f420a88e30b0a 0x112c22a89fc88af)) (q (w 0x72427684f3178a 0x161422b850b027a 0x2d74211496b91c6 0xdb422b88e112d6) (w 0x238c2bd85850832 0x115e09e841508d6 0x17542e989f1191d 0x115e22b809491c7))) (q (q (w 0x215c419839f04ed 0x208474f827692d7 0x1c3424d896b0c92 0x17e4470833b08ce) (w 0x238c11d8ac70bee 0x122c225845508d6 0x12241978bff0832 0x2f6c692496b827a)) (q (w 0x1c144ba84ab0252 0xdb420c838108aa 0x2ffc4b584230862 0x4f42448453065e) (w 0x11ac4b58423173a 0x8041624419827a 0xe7c74f496b8412 0x27d425684a493fb))))) (q (q (q (q (w 0x10c4382857b12ea 0x23841c085e916ba 0x2ce402e8ef308d6 0x238625f8bd48bd3) (w 0x28f641986491041 0x2e74386849b04f2 0x14e42fd81b713fa 0x143c1b98367175a)) (q (w 0x2ffc2f4833114e2 0x1064235805d11c2 0x287c2f4c13d0846 0x12fc5c14a63827a) (w 0x4f42f4845714c6 0x2224324884e8bd3 0x179c202863894c7 0xcc41b9809519fa))) (q (q (w 0x10644fa858b14e2 0x115c0e484f90bd2 0x311c2f44405827a 0x1c345e08e1a952f) (w 0x28f44fe84671812 0xcec3ab80c90bf2 0xe0454b850b14c6 0x12445df837306da)) (q (w 0x1014256893f097e 0x17a42db85e11de6 0x11ac02e84570832 0x2d1c626436d827a) (w 0x25f424481c90be2 0x10162af813d06da 0x18c67c88d50465 0x122419884bf0926)))) (q (q (q (w 0x4f41b6898b12fa 0x1742f98adb0c36 0x221220cc36d12fa 0x1cbc57384578c9a) (w 0xdb4235805d12a2 0x3040f345e98702 0x15a415f82010022 0x2d74293804b1802)) (q (w 0x221462f85010676 0x27cc46d892310ba 0x25d425589d30e12 0xe0421884650e0a) (w 0x165c5ae884e857f 0x10642f482bf0c9a 0x1c3438488e91246 0x143c235805d08ca))) (q (q (w 0x101460384310abe 0x115c42742bf86da 0x2124326886a880b 0x1624614441980ba) (w 0x12fc0e4864d1116 0x262c4be84890662 0xdb420c82bf027a 0x18d430a8ac688af)) (q (w 0x122419884bf0b12 0xafc428898b12fa 0x115c09e836d0832 0x130c0cc84f6827b) (w 0x1f1475784a6857f 0x1c14474897519f2 0x7242188b9d0e1a 0x2b9c4a4436d823a))))))) (q (q (q (q (w 0x17456a85531dca 0x4f460882bf12fa 0x2c3c51244578392 0x25ec2ef85f108ae) (w 0x8cc08e836d180e 0x25f409e81c9057e 0x320c1e0436d9822 0xcd44a2892308ca)) (q (w 0x26043478691067a 0x8ca22bc07f02ce 0x5ac0b784f70986 0xdb43d483ef08ae) (w 0x2134608813d0392 0x10121b6c8530fee 0x166458784ff0a42 0x20c1e185f1189a))) (q (q (w 0x33346418461180e 0x28644918aed1db6 0x1a3c34881f712ea 0x3b9467c80a70d1a) (w 0x12ec1a98ad500c6 0x21344be84ad127e 0x4741b688530fee 0x4f460882bf0466)) (q (w 0x17cc57440a78392 0x165e4be85eb027a 0x2b9c2f8841f08d1 0x1a3c4a285970d62) (w 0x37ac64e806319f2 0xafc11980a709ea 0x25f409e805d0392 0x17cc3f840a79822)))) (q (q (q (w 0x4742e481a515ce 0x214c4be805d0272 0x4f427b80a70f52 0x129a20fcc110392) (w 0x1b74091871d0972 0x248c1e0837d1482 0x118419e859792ea 0x59c4c0868d0d22)) (q (w 0x654031847b08e2 0x13dc0b5841f0466 0x304477d813d0392 0xdb442387f7109a) (w 0x1ea403f885307de 0x1184595441f814e 0x5bc08e85c9182e 0x107c25684c30466))) (q (q (w 0xdb405387a900fe 0xefa053c8531822 0xdb619d8431119e 0x222c20fc8ef0129) (w 0x31ec0db81f700f6 0x248c13c8d6d1b56 0x11a438687090936 0x19342fa882f052a)) (q (w 0x17cc202833b014e 0x25f42f88c070862 0x1ed471d879283ef 0x7dc3e88deb032a) (w 0x25f42f984050676 0x13d41ee80a70c9a 0x72409e84f702d6 0x1f79822))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602532670644250820614),(11,15532473782929018912775),(18,1108012517093924999),(43,128451098641342737766514699),(46,13893107841),(49,1080969473886789656),(53,71031845175179849388621963),(68,8671005664617467879563),(74,174),(77,614087780911355058662230925409),(83,1080969472342876224),(84,544756790596415182150296567953),(93,8486502186833526481030),(94,86448526675474819022266387),(97,16617236416925606785221221818539524102),(100,1108019665061036244),(106,1108001519159402643),(115,73752592536779443454320793),(116,8486502187386772472008),(122,12215058583),(123,9003105586046356021395),(127,66526963794000),(149,517967838183907347),(153,12483526811),(154,70730757630107635750109385),(158,14564196481),(164,467996951341241270804879163528),(166,547232367410423296172934414472),(176,3947963563176890679310),(194,96718788228419618215272465),(195,1121520016837714127),(196,8486502192334641946826),(199,136905708208312),(200,1053966022762569885),(201,1117014766332076160),(218,1819509227992186914),(222,1765440743427858438),(223,1324114368224616454),(228,14966849665),(229,18611402988577760685609519626504519686),(233,7302553858654636807934968194465862),(242,8966135556496816545921),(243,19949416044135956002979846),(244,1342130966025822218),(248,16376496321),(249,1085496717980680366),(250,70730646949642642327519408),(251,9113772557282252431439),(258,212523165492200682788326650029407069528578917757329434),(265,792729753094307879),(276,33853612518724932483694608),(281,1080969474155225116),(283,1080970025723347088),(289,614091105900292574227858055366),(290,282280554205729115229970071570),(291,1378164162030886930),(300,8929309628392195866825),(318,9113538351959217987754),(337,297135834935421602510680637464),(341,4464629997388991504398),(351,1013431976445845649),(369,30225396254375692260884508),(389,8523265060698026549423),(390,16711925943),(398,869295894964731965),(400,355821206349496334),(402,3652653506969536118790),(404,14794739153262386675778),(417,12027736546106405347334),(419,238056750940192),(422,9076838540037661704326),(424,184101253368418386973085177396220970347081341590511761),(428,891425031574052344718489354278),(430,7017998479299053651248222931468294),(431,120958829699226),(438,4243215058297720266826),(451,12175328513094859710474),(454,121509860958346),(459,1639371844329496620),(463,1116992773347090489),(464,124524082295749764014538784),(471,53198639723788536736989320),(476,1107994922089635975),(486,136905507045596),(502,8929151952371149709393),(508,10402922528),(509,122407908650548009959440401),(511,2271877492634163252127011237855298),(512,2028478670243140771177216585777168),(514,1080990367292072038),(515,116562259992721),(524,131954281291854),(527,129205166981262),(529,8929309622893563355250),(535,28253773912),(538,864776899019939868),(544,190223229878346),(547,1058448728716075162),(555,30226392477654105429639185),(558,1558296054108479517),(576,123314123386405014953541657),(577,12987052816778052313120),(578,133055806062625),(587,1049461873043996824),(588,16174686353),(589,3547447),(591,70375253999641),(606,1013431972486389905),(608,9187491980683265704093),(612,129756399468732),(619,1035933474257379361),(620,4243016880121228558362),(641,123324084731801905205657650),(642,194621209362531),(643,194621209395299),(649,4543804506497560939118584090755216),(650,1639371844329504812),(655,16711688352),(673,1121530462130856089),(674,1540364128904396888),(678,72846082666535204345479328),(704,1121528814205984976),(705,8892371093803075444872),(707,1085496717980852429),(712,1121528812326690961),(713,119310837670039),(715,318060847784795353972413612005173032376376179153813510),(728,132506923630768),(732,104580717400739001540280346),(740,4169319983513774276625),(744,133605831205053),(747,1108019114163789971),(749,204517015437396),(750,204517216788564),(752,136905372737650),(770,75264192569185944030355585),(772,203417369329699),(782,616566985941933810136569577657),(784,1094478076094898330),(799,3539072),(808,14905550241887463145536),(809,14351864145614343323654),(810,8486502186836680622214),(811,14499438098204019736582),(812,193138594659002634868287946758),(813,1747451633954258978),(814,282280554242609088729612304402),(815,14942159955973048975366),(816,15089733908562725388294),(817,1842027226129039394),(818,3449143),(819,316946806048744554688024018976),(820,3514655),(821,3547451),(822,3383424),(823,1769969632091111458),(825,32040223766784440828968970),(826,3186959),(827,135804921208999),(829,3481873),(831,3449113),(832,3514649),(833,3547417),(834,3416349),(835,3514653),(836,3547421),(837,3383583),(841,16376496221),(842,69520909405732027682111622),(843,1805998429110075426),(844,9187491980683870068896),(845,3187043),(846,3689610047712439631882),(847,70729798237272470224715911),(848,16309272759),(850,3285287),(852,3252597),(853,9076838540037728952455),(854,8929021365024385925136),(855,2711851),(856,9187586566172521988309),(857,136355079839911),(859,34456821090471478885957638),(860,116009685147786),(862,4722803382616404000794),(864,576527276448301081),(865,127247965928137891286278194),(866,316932297315501115712523730970),(867,3416379),(868,4280162572047072288794),(869,334876068959736478288389663487295530590278),(871,129207784136843),(872,8670811983992216232071),(873,130307833077937),(875,1121528813870391501),(876,1933497),(877,3547457),(878,14647165200672710262850),(879,1121528813870317781),(880,3285347),(881,3285353),(882,14942313105852063088706),(883,576514084792041504),(884,15052993570294320398402),(886,2068998919981883390543564107759622),(887,262473514573395310948597170186),(888,134705946517679),(889,1085491220020134095),(892,576517382521610257),(893,29058375705),(895,579425762153675467284199104716),(896,30226207992195121533763590),(897,8892272009660383592600),(899,576522881958805552),(901,6973711533054597242934),(903,13355960682153647923242),(904,16711909564),(906,157785422118938),(907,3514715),(912,270248416054059033),(914,316949224343182217754622492704),(915,1067423488015138896),(916,508965587066789905),(917,1544798451580813394),(919,1504261106326700111),(920,14942407690241203339330),(922,132506923434160),(923,1094503917571096746),(924,1089994268011929714),(925,8302039255196167012536),(926,16309346526),(927,869290946491195534),(928,70730351738687069399425195),(929,22952861778),(930,28253503558),(933,96768767647759),(934,3416427),(935,109407312805914),(936,1058470171071963274),(937,576493741612023834),(938,604187283243797592838769746003),(939,1103514415427985616),(942,1562793056464879630),(944,15838650461),(945,1053965470992965738),(946,19193397277),(948,6973621448971180490896),(949,5050914274165279769459056751910938),(950,5050924178592472880206551644192952),(953,134156593627341),(954,4243016880121228558365),(958,120959232606368),(960,8634076139976448901318),(961,7627097171416228316220263823319101),(962,1860078462305099874),(963,96718788228419618752167965),(964,2842752),(965,576519582350196815),(966,1288072926284955665),(967,16711909569),(968,136905506881719),(969,2951834874649145196561),(970,70374918864922),(971,2809984),(972,132505983885488),(973,316949224232501751111798423584),(1004,15089733922307694616582),(1016,136905708208281),(1028,1823994135250690054),(1030,123709890822301),(1033,8302034751047790559389),(1034,1639371844329545772),(1035,8670969627573977735313),(1038,1108019114164297941),(1099,66495642990271412040040480),(1100,1117015865373171770),(1101,6899906528621179781254),(1102,196819561537571),(1103,14832836817),(1104,999912930287362190),(1105,1062978719843991756),(1106,3689686616602753458216),(1107,316932297278558079172237991950),(1108,38688024574643932191997977),(1109,9150621011627119288416),(1110,576496490458251296),(1111,10589007594799740878880),(1112,19193618464),(1113,157236672864315),(1114,10552654605132086648897),(1115,8670969627573977489550),(1116,1040428282691068039),(1117,102816283074587),(1118,3449209),(1119,74961702850853658038632600),(1120,123157785346075),(1121,1094503917638443206),(1122,3408000),(1123,13872496542763753201752),(1124,123158188269646),(1125,9150670557827942711496),(1126,576527279736946744),(1128,2891904),(1129,576514084523606048),(1130,16376365213),(1131,123158188490785),(1132,247613398103517356856353030178),(1133,3481959),(1134,4722884455657577693222),(1135,544999334170386520),(1136,16175079629),(1137,9150684072475383972018),(1138,3023183),(1139,576522881690370096),(1140,3547423),(1141,4722884429816101527578),(1142,32947139744644018567708706),(1143,1058448728514674830),(1144,8228076619822955438215),(1145,1094478076094898346),(1146,999913480378474635),(1147,3506304),(1148,70372502724658),(1149,2351232),(1150,8855301932278463569979),(1151,797207510372909136),(1152,157234122457102),(1153,1085463728873414795),(1154,123158188392481),(1155,911162559004888571988586995760),(1156,8965964399368870273158),(1157,136905506832571),(1158,157236672536590),(1159,132506923630800),(1160,3473536),(1161,1044962122311065775),(1162,68311392898444387619962934),(1163,132506923581642),(1164,103914385440826),(1165,1008911881862127670),(1166,282274207677235546150607642634),(1167,102816283861146),(1168,3514721),(1169,3481935),(1170,1108013067184922695),(1171,8892344075504450085024),(1172,1008911879848861720),(1173,3514703),(1174,1013416029567746188),(1175,126456052449450),(1176,270248416054083610),(1177,1008911882130563130),(1178,616567892931419405239325262008),(1179,123709555335328),(1180,3440768),(1181,123708950970521),(1182,1108019114164265138),(1183,15101305032),(1184,2810167),(1185,252231818252910618),(1186,3449175),(1187,2810143),(1188,48383209504794),(1189,1085463728873414798),(1190,3088727),(1191,157783677132850),(1193,9076838516396282732694),(1194,1117015865104736310),(1195,135252212498582),(1196,1121529914053107933),(1197,9150593972441799458873),(1198,3800425639384233230353),(1199,14315123807345938333762),(1200,1121531563454693529),(1201,106115422896282),(1202,103366643826827),(1203,1058448728581857446),(1204,1085473625686343855),(1205,1414190210337841178),(1206,1058449279075868826),(1207,136905506963634),(1208,4722884450159281504288),(1209,16510623951),(1210,3416411),(1211,2842967),(1212,864770297587572761),(1213,136905507012824),(1214,136355549544577),(1215,463914747386134545),(1216,360331405596819473),(1217,136354475286641),(1218,136354475802753),(1219,1117015865105063990),(1220,1121531563520761913),(1222,262466865186225991416331452422),(1223,48383209504782),(1224,1040432130981437511),(1225,1040432130981970062),(1226,133056342835283),(1227,8486340029205837258813),(1228,8929061886975671803965),(1229,842269348726947979),(1230,133053792542784),(1231,13208413754460270542886),(1232,8634085096041432768608),(1233,123155772080155),(1234,842269899086766219),(1235,932347939015483531),(1236,1117025214578606256),(1237,8590196750),(1238,136355549806721),(1239,103366643867818),(1240,869297544702058663),(1241,9076640358562769608851),(1242,132505715417264),(1243,3481969),(1244,190223229730842),(1245,1666395091227172914),(1246,1080987070167130256),(1247,8523395675534191083655),(1248,3449203),(1249,470968576271451606302033225054781954015238),(1250,8634076139426088599690),(1251,616568195126070839407311847450),(1252,5050929127934261391714289319338022),(1253,999912930018443345),(1254,12550873242),(1255,132506252378321),(1256,247607956756593337525648572422),(1257,3416435),(1258,8191291231259122057351),(1259,8633913992245169733770),(1260,1116998270905163831),(1261,10552618576337483726880),(1262,132505379938511),(1263,132506923581610),(1264,15839494261),(1265,96216797241383),(1266,1121530463943147730),(1267,1058448728581857422),(1268,8264979077780931534899),(1269,14764908605),(1270,134156593750236),(1271,16712130787),(1272,16577749175),(1273,3481963),(1274,1933532),(1275,8486322025257252348046),(1276,11585073225236054728730),(1277,15839232117),(1278,1116998272919207993),(1279,8892330556458223648903),(1280,9150670554527931408584),(1281,14765490285),(1282,7315628093),(1283,1085497268072218825),(1284,1004403884255756423),(1285,13873000952519625211960),(1286,134155184119995),(1287,136903963353276),(1288,74660061741312600339505294),(1289,13023977838920902246448),(1290,136904164704409),(1291,9076883578784056991945),(1292,3449191),(1293,121510599164104),(1294,134704738697416),(1295,136904298930380),(1296,8707727987383154073664),(1297,235852962398278),(1299,1058442130840731787),(1300,1914089222441615402),(1301,123709286916303),(1302,4243147498804342095927),(1303,132504104657071),(1304,12953452704),(1305,611612505590990670080905756839),(1306,1013431976446238880),(1307,9150598492535645274264),(1308,9076626847212990832775),(1309,1013431976714641568),(1311,119310837670022),(1312,247613398214211335395356065798),(1313,63227824439310),(1314,129205167063182),(1315,136905506881720),(1316,70375254458397),(1317,1094498968359362743),(1318,1107986675685073043),(1319,2842911),(1320,576527280542253112),(1321,576514084792107040),(1322,1504253408134668358),(1323,1053945679448522926),(1324,869297544366358674),(1325,1108012515953549478),(1326,8966198612391372693708),(1327,252231819058216974),(1328,1121531563521802429),(1329,1117019164311036006),(1330,1121528813870252208),(1331,106115221397657),(1332,45084943056925),(1333,50582501416992),(1334,8191291231258517962840),(1335,1121530463808970936),(1336,123709622419609),(1337,132502963167313),(1338,7626978365443625745080110658355225),(1339,1558304301116940317),(1340,16443203754),(1341,105565800366107),(1342,157234122457117),(1343,1121530463808970968),(1344,85772108693537),(1345,129757137608891),(1346,9187564038277304017072),(1347,2629760),(1348,129207784562893),(1349,129207717494984),(1350,75264709154589450182443208),(1351,73148203377913578566598734),(1352,9597616160),(1353,16712098018),(1354,12953518240),(1356,2744448),(1357,576504187979350030),(1358,238049569275921),(1359,252231819058216986),(1360,8590196762),(1361,136905506832567),(1362,70374046040081),(1363,869297544769020057),(1364,8590655558),(1365,869298093920854161),(1366,8191286724913870004363),(1367,8590417952),(1368,70375657111631),(1369,14564352146),(1370,3514711),(1371,123708011675801),(1372,123708951240857),(1373,106115154313373),(1374,106113610784921),(1375,106115489800225),(1376,16712098014),(1377,75264709168105747360973009),(1378,12953321625),(1380,9076843046386135392391),(1381,16711909533),(1382,1067476821644869837),(1383,157235464585223),(1384,544998783004655641),(1385,70374918864925),(1386,8302034751047320412305),(1388,13208413754460270772294),(1389,9076843046387410739406),(1390,8590606406),(1391,134156258123989),(1392,576493191252230170),(1393,190767415115790),(1394,8486322025257252274310),(1395,1035941176878358592),(1397,9187343341551443214480),(1398,190221686227003),(1399,8966176093294126809288),(1400,9076843046387410649288),(1401,9076838540037728886919),(1402,74962477695182193261486278),(1403,133606502310101),(1404,1085463728604979342),(1405,1612345848116297807),(1406,106115489857593),(1407,299611715936415147233772896290),(1408,806214710164119577),(1409,2914918868503589240846),(1410,614092919657974896442501152946),(1412,2028448958170856148560897942634506),(1413,133603280773290),(1414,136903761952921),(1415,16711999710),(1416,9076838516946373910663),(1417,8892344075504718160017),(1418,1013431975707648145),(1419,1035951072483483750),(1420,576496490189815840),(1421,1666430276136091730),(1422,1108013067185733671),(1423,2951834876848168452113),(1424,1058470171071824010),(1425,4722911482202137485337),(1426,2941275),(1427,4243233079294843125839),(1428,576496490458316832),(1430,50583038066714),(1431,62476312249936261170533370821792563266),(1432,69521425919072440157798539),(1433,579425459811477041093015068872),(1434,15839371467),(1435,8590196765),(1436,1117021363334291562),(1437,70376462450714),(1438,1094477526137757862),(1439,136905641001160),(1440,792729753094414482),(1441,28790423634),(1442,8590655570),(1444,8302034753246746378385),(1445,1085496717980844236),(1446,188023401234511),(1447,70370690547729),(1448,8892375600151817486536),(1449,544980636566429710),(1450,576504185160417297),(1451,157235464634385),(1452,103673506144330821719752736),(1453,15503966391),(1455,16309387452),(1456,1121502421899804825),(1457,157231907807249),(1458,1540287703315791951),(1459,16175161564),(1460,16376365241),(1461,1121531561911189717),(1463,8590876742),(1464,1094478076094660755),(1466,9187559541275551695048),(1467,500915750973232424705161973518060919259202),(1468,103366642786331),(1469,3039579),(1471,1062978719844114637),(1472,28723388481),(1474,932341891634348177),(1475,188024206712911),(1476,14832697501),(1477,135803042185383),(1478,896330855206393169521863557162),(1479,1558304300445851707),(1480,52896777140706607834300448),(1481,203417436708962),(1482,188022394576903),(1483,96768433021074),(1484,1085473623807074449),(1485,130306356682952),(1486,22952173656),(1487,28790644824),(1488,11409866894),(1489,869294794446397585),(1490,1062978719843991753),(1491,132506990485703),(1492,132506990485680),(1493,69521204522110359302250644),(1495,8966180598543021744334),(1496,927825091357057057),(1497,931043344366741608341088960596),(1498,1630361895557636173),(1499,1108012517094400166),(1500,106115422830746),(1501,136905708339416),(1502,12550750362),(1503,132506923507913),(1505,846779546028187787),(1507,1558308700170084411),(1508,235852962521167),(1509,9187586561773535764633),(1510,123160135016604),(1512,73753441181594520896553131),(1513,7969862735736417230984),(1514,16175038669),(1515,16712007863),(1516,22953009234),(1517,16376365243),(1518,16711909563),(1519,576524531696156754),(1520,16712040668),(1521,16174817463),(1522,103366643867802),(1523,102816619405466),(1524,136905372786904),(1525,1414228693244788762),(1526,1085496718383653076),(1527,15089945614032249954338),(1528,13208413748962376736809),(1529,106115422896298),(1530,27716681810),(1531,1121502422705299616),(1532,121510599155912),(1534,75264709163597748948902100),(1535,132506923507916),(1536,63228495986738),(1537,16443343048),(1538,188024206590022),(1539,1090003064104951922),(1540,50583038410822),(1541,1085489570551292105),(1543,136904164737240),(1544,131956429291649),(1545,136902151209136),(1546,103366643761299),(1547,157232310493198),(1548,134705007132872),(1549,96218677100583),(1550,190223229878298),(1551,157787636858906),(1552,1121520017173250208),(1553,134156190974157),(1554,63228093218886),(1555,11806767457876792705056),(1557,16309256380),(1558,1108019665060905149),(1559,98416425255046),(1560,102816082509963),(1561,1040432681274695830),(1562,8670987639222433071242),(1563,1666395641519497271),(1564,1878064824006098994),(1565,11437499272096421175334),(1566,15839232179),(1567,8929305058264664907793),(1569,9187586566722344992934),(1570,68010268703105896915665053),(1572,126458401448070),(1573,1121528814205796553),(1576,129207784546474),(1577,111225898279992691517685777),(1578,15772115115),(1579,67707520608741791831752737),(1580,927843788289327131),(1581,1080966175620202523),(1582,12322934001327489499150),(1584,842269349062525062),(1585,6936818041062713081990),(1586,846779546095444138),(1587,9076622340865188372615),(1588,1040455772025577638),(1589,9076892588182670459046),(1590,1035933472713662528),(1591,12550873258),(1592,1008919579114192929),(1593,14832787602),(1594,1080977169931051089),(1595,824254950485975175),(1596,1085495068646342832),(1597,1504261104783188038),(1598,1504261104783187982),(1599,68010268631032906560807060),(1600,106115422945440),(1601,30226208005707572233650182),(1602,134156526633148),(1603,9003092075247473909931),(1604,1080970025991790752),(1605,8670987641421523443850),(1606,1058470170803527855),(1608,128657693171867),(1609,16108044473),(1610,1013431976714305625),(1611,9003105606939358675099),(1612,1040445325188653191),(1614,123709286916241),(1615,96768768532615),(1616,1040432681274704047),(1617,8228076619823022727334),(1618,1121529913986039992),(1619,1121528264047132855),(1620,9187586568372216447160),(1621,16443203723),(1622,12987016787981905813536),(1623,13577348635934797389872),(1624,106115422945456),(1625,576519581544865806),(1626,16712040635),(1627,8892344075504718643412),(1628,75264672261098003960135896),(1629,134156593750204),(1630,1558304301116940314),(1631,132505379938449),(1632,136355549880537),(1633,8191291231262544879761),(1634,1013423729169260689),(1635,436884901674221593),(1636,1116994972370542650),(1637,1116992773347287094),(1638,1558366974823063581),(1639,136355549880529),(1640,136354475475033),(1641,9187586566722344640678),(1642,1089994265327452249),(1643,96768768655499),(1644,9003092100538791796924),(1645,74962293209700666021634215),(1646,586850076478031976435410927754),(1647,8117414157133615890576),(1648,8892344075503443116185),(1649,8634076139426289926282),(1650,157232109142041),(1651,1121520015226929305),(1652,6936818041062713122950),(1653,124526295972601400738316336),(1654,112163810410637),(1655,7969822190145430036616),(1656,9187397371002807853192),(1657,74961998034774437586477204),(1658,12953297049),(1659,1121528814205788361),(1660,19193372697),(1661,1107986125392363655),(1662,8892375602350840471697),(1663,13208386729564038815782),(1664,128106460790951),(1665,12953518256),(1666,12953510064),(1667,130305752514731),(1668,1053944579198673062),(1669,106115490046128),(1670,15235530935),(1671,96768767614991),(1672,75264635363083714307678375),(1674,75264635363083714307678358),(1675,549708249223177143685128798234),(1676,96768768565387),(1677,9150693078025170075814),(1678,1108019665061036253),(1679,8191291231260732743815),(1680,9150675058121249792105),(1681,96718788480624495413166097),(1682,1116998273187455034),(1683,1558304300445851674),(1684,1630361895557521450),(1685,1058449279075877039),(1686,85772310077578),(1687,130302598029450),(1688,62871780364736984255660168),(1689,74961665475418770590875673),(1690,103366643605651),(1691,1062978719843836079),(1692,9150666051479267631279),(1693,73148867559781619311984672),(1694,7121289990348647784615),(1695,3689623566207903137802),(1696,914334090999971996),(1698,113643749955257346237980728),(1699,1099011913835569335),(1700,932341341542989959),(1701,6936818042713054355603),(1702,1094477526137757831),(1703,1040434330609311894),(1704,18777373921608059924081185397051629602),(1705,188024609464345),(1706,614086269754247216448298090648),(1707,1121531561172869304),(1708,7674777890850203615367),(1709,842273747041968275),(1710,9076626847213796155539),(1711,846779546565165203),(1712,13577871088677286715496),(1713,30225137936906066453610502),(1714,8523400165938068603055),(1715,1040432681274720431),(1717,576527279267217440),(1718,1396179110363332663),(1719,12550815898),(1721,70372703862798),(1722,576504186972405777),(1723,1107986675685179539),(1724,16712081601),(1725,3039519),(1726,136905507012792),(1727,9187577554573475643545),(1728,1008919573410086987),(1729,481935742965604384),(1730,134156257861819),(1732,66498447197151379519078544),(1733,129758144512187),(1734,70730646787499311175688359),(1735,102265050841115),(1736,100953939941889616323723278),(1737,123155504037921),(1738,157234122432537),(1739,11806492703664571342873),(1740,134705208361089),(1741,1932177296082075736),(1742,136905037177048),(1743,1013431426757140633),(1744,1035911484024561697),(1745,544971292731113504),(1746,869298093920878737),(1747,1013416031648342161),(1748,1117027412326547608),(1749,1504258905759932430),(1750,511805949951477854229682835766944677109794),(1751,103366643630227),(1752,190229135458363),(1753,1058442681200550027),(1754,1914089222441812010),(1755,932341891634380939),(1756,8523413698178970861711),(1757,70729798237268071574225031),(1758,14351864159359312551942),(1759,9187586568371209437337),(1760,53330676514872),(1761,1013428677307007121),(1762,1013424276105830489),(1763,13577312602188029632529),(1764,1108019114163978386),(1765,1058470170803429515),(1766,1085473625686270112),(1767,96768768655375),(1768,1072108970798216939640472395808),(1769,136905506881729),(1770,75263934134590289566924945),(1771,1013429227197423769),(1772,132504104624303),(1773,1085464276884332678),(1774,579418204928159529598537957390),(1775,1035927981665935530),(1776,8302034753247350784207),(1778,13726043988680449474610),(1779,1802419),(1780,1121528813467705520),(1781,1013431976714248337),(1782,136905506914492),(1783,14765490361),(1784,13872496542763753201720),(1785,247607957310013677435053367302),(1786,136902151209120),(1787,9187491980683266064544),(1788,1121531013564604623),(1789,61479228978963046655695379598277935138),(1790,136905507037415),(1791,133605428469948),(1792,1013430876330533009),(1793,1013431976446197920),(1794,9187586568371209511065),(1795,96218677297201),(1796,134156258082877),(1797,20106865596146671876758014196120305674),(1798,136905305702579),(1799,1085497268072161425),(1800,113652751997893262736949304),(1801,936862535235256395),(1802,576519582752784426),(1803,4722884455657577725994),(1804,135252615291046),(1807,9187491980684071370912),(1808,7969817686545802666120),(1809,9150404801458388541468),(1810,1108013067185471559),(1811,2801731),(1812,3288653839),(1813,936862535503691847),(1814,8670987631525918793884),(1815,75264709168096400438132888),(1817,188029843955800),(1818,123616354697178088592392221),(1819,1004403334164193430),(1820,85772310036623),(1821,131951865233435),(1822,1004405533522993302),(1823,73450471636225143455801490),(1824,70370891898894),(1825,75264709041975267423395994),(1826,927825094242934862),(1827,10470252679),(1828,1121530463943147736),(1829,12483518599),(1830,102266795638811),(1831,6789122481387425939592),(1832,67404551261561588951695506),(1833,8670879544034477555811),(1834,102814874558598),(1835,9003105611887295299755),(1836,13872496536165609381943),(1837,1612345298024783910),(1838,927845439637143580),(1839,9150512902143969075257),(1840,1666395090622832695),(1841,72539681625894416395108392),(1842,69520134529876093897367686),(1844,1558304301452484637),(1845,190222692925451),(1846,837755299107913761),(1847,1288061931168702478),(1848,1053948423730757738),(1849,123155772473377),(1850,134156526633153),(1851,65288156192370657376403591),(1852,1117024664016519257),(1853,132504104591520),(1854,133606770819260),(1855,846779546229506194),(1856,75264709168096398223540376),(1857,105563317608481),(1858,85772108308513),(1859,1080990361922953287),(1860,136351925075995),(1861,136905708208311),(1862,579418810166048820720061988999),(1863,1053947873035296801),(1864,21270102386405180730532719012201644064),(1865,4722875442959758254112),(1866,4722911480553876947000),(1867,972865490711134344),(1868,837753100084912186),(1869,53198639705774138227523718),(1870,1099011915513651410),(1872,8560262142083443261511),(1873,12953510048),(1874,1585329197751664657),(1875,5030631860934739883213973156462736),(1876,576527280541990937),(1877,8892344075504718184601),(1878,157232109068302),(1880,1080949679992348697),(1881,8302034746649475285145),(1882,12322934004626023915534),(1883,1053925883809448025),(1884,842273747645841542),(1885,1008908579233275962),(1886,70372703862813),(1887,6936818041062511763590),(1888,74355874724345706706247855),(1889,792351447397952169000309325856),(1890,16174817440),(1891,12322934004627232382990),(1892,927843786410278944),(1893,1080949682677350433),(1894,1008892084880678937),(1895,3947963563176890703886),(1897,1089956881932107809),(1898,10805575706),(1899,1085496717913587888),(1900,85771571175457),(1901,190221686292539),(1902,50583038287904),(1903,1053965470992777249),(1904,1008911879848591393),(1905,136902150979741),(1906,105563586494497),(1907,85772108046369),(1908,3948017606372419125262),(1909,8302034751047320739985),(1910,1396182411850997801),(1911,9187491980683265974429),(1912,927847086018904097),(1913,1117005970171502670),(1914,94907133470422605081296911),(1916,132506923376816),(1917,131954281291873),(1918,1117024662808698958),(1919,1117024664687747178),(1920,1117015866715676750),(1921,1117024664419311718),(1922,9150233649832362909775),(1923,8265010643115799937057),(1924,927827295346475041),(1925,5030607096390080549679124378746958),(1926,1288165843340034168),(1927,133603280773274),(1928,8965964399369407144070),(1929,792338148881836467957459779616),(1930,1288072928499548177),(1931,579413972580697996451278749710),(1932,1117015860943790113),(1933,1008906376451637281),(1934,9150670557278186832060),(1935,56524034381555443589898378),(1937,1089977221353717857),(1940,914281303837458457),(1943,75264635367616453476548817),(1944,9187577559522351972561),(1945,9187586561774139744409),(1946,19260915782),(1947,396355251793436686),(1949,9187577550726460014753),(1950,157242646298656),(1951,136902151200944),(1952,136905305702588),(1953,9187491964738937938081),(1954,1121531561642483878),(1955,12987084341975443939360),(1956,8928872712701510950961),(1957,10201784459),(1958,133048558166049),(1959,8302025739450220486801),(1960,8590147598),(1963,1089994270092181593),(1964,8670811988390866698375),(1965,7637740269920173834383),(1966,864774695634083857),(1968,74355837817346210112127114),(1969,71032878246906568029356166),(1970,614089896642395531977132933272),(1971,1040455772025577647),(1972,8670987631525918793867),(1973,45084674572302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc09e87f112f9 0x118423885968b33 0x2d5c22b868d0d22 0x3bec0d2807f0272) (w 0xf7443e885d1002 0x4f427b816b09ea 0x16640318c110392 0x19343da8335067a)) (q (w 0x2dac64e41a5814e 0x4f427a897d034a 0x6960fb8c110392 0x1ac43aa8f3519f1) (w 0x105c64e82330bd6 0x4f427a897d057e 0x1ed22cbcc110392 0x19340d285971302))) (q (q (w 0x5ac27a83dd014e 0x30440e4813d09ee 0x18e2cc806303ee 0x1d1c20284ff03a5) (w 0x177c2f88e9d0b9e 0xdf460386e5067a 0x10a4218842b1906 0x29dc25384a91116)) (q (w 0x1a3434789751432 0x17fc71d817102c6 0x21f442e880112fa 0x193449f8353095a) (w 0x18c2618233014e 0x249c70140639822 0x273c3ab8cb6814f 0x18aa0d2c5eb0c26)))) (q (q (q (w 0x18cc2aa82d504b6 0x79452341d3927e 0x2d2a0f2c985027a 0x7de02e8573166a) (w 0x1602119c5eb15bd 0x2c942554405939e 0x10ec22f45818a42 0x165e10f866288bf)) (q (w 0x166649f84f104b1 0x17a63dc86490f51 0x108a384c16b02cd 0x2bdc2ec84ff1726) (w 0x2ce42c289ed1696 0x274c49183c10702 0x273c384868d0d22 0x1741ee841509e2))) (q (q (w 0x4f40318985014e 0x2bec53144238392 0x2d2c5d7853f09fe 0x1742c2859917da) (w 0x1a3c50c84bf0976 0x29c21184f50e12 0x72409e8063130a 0x29dc32487ee8e8f)) (q (w 0x25d43a38b391e2e 0x12b426187090d1a 0x29c0b5842309ea 0x72409e8063130a) (w 0x34bc02d8c648847 0x2ce46c180b31a4a 0x12b449f83770c66 0x13d42da85b30e6a))))) (q (q (q (q (w 0x17a421082bf045e 0x108c03d807f012a 0x7244c280a702d6 0x1e7a059c063027a) (w 0x24fc2aa8cfd0eca 0x1c6447484c30976 0x2cc2f08431094a 0x5ac256838100c6)) (q (w 0x1bda211c07f012a 0x17a619d872f0e8a 0x17a43d885f31519 0x106c210807f0862) (w 0x143c21184f507ba 0x4f402e81c90abe 0x18c05985e10b6e 0x1ecc59f89ec8847))) (q (q (w 0x105420d842100fe 0x16643d9441589ea 0x1bdc1178de88def 0x108c20a807f012a) (w 0x16dc09e805d0392 0x29c03180b30bc2 0x1056031813d0392 0x108e3d6864f0f51)) (q (w 0x18dc37bc9ef14c1 0x1b2a384c5850ae6 0x1c245a5853f13de 0x1b2e36f85eb0b62) (w 0xe044f2836d0e71 0xcec36587630a16 0x17ac36f844d162e 0x1741ee83ab197e)))) (q (q (q (w 0x18c11780b3027a 0x2c9c39c436d895a 0x142c198844d13ca 0x14fc2aa862d0ec6) (w 0x1e642d98735162e 0x12b41b68a650b6a 0xdb6031822f0166 0x1ce421885010b01)) (q (w 0x2f7449981e50252 0x1d8c285833b0702 0x16d439a8b170a7e 0xeae059806314ca) (w 0x10a421889e50e71 0x2c5c3b1850b0bd2 0x32fc2f586df13da 0x8bc1b683ab07ba))) (q (q (w 0x105403f80950846 0xdb60598063027a 0xeae74181771095 0x366446a44159252) (w 0x4f40e480a68847 0x18122c0c16b00c6 0x18c09e8b890aaa 0x160420a88d70166)) (q (w 0x10562c088d70846 0x15a45da889d0395 0x286419f812b0ac6 0x3ba458185010e9a) (w 0x1ce4346868f0642 0xe040f289010252 0x2f743b1850b1266 0x10541b6858f16ce)))))) (q (q (q (q (q (w 0x18c2a78b170a7e 0x10d44d1412b8166 0x8f452f41cb823a 0x18ac48d89330522) (w 0x1ce46cc8bd717ba 0x2cc09e812b12f6 0x3cd2095c41506da 0x1ce40b384310676)) (q (w 0x2c5c20a836d12f6 0x2cc09e806314fe 0x18dc37b81f683cb 0x72c77487630b0a) (w 0x4f40f285551712 0x10541b680b300c6 0x2cc2f6812b095a 0x72e65c86348257))) (q (q (w 0x12ec49f89cf1895 0x17b45b4862a83cb 0x72e27a81cb0b4e 0x307c60b41e583ca) (w 0x7942c287e9023a 0x7960e584ad0986 0x47409481d30fb9 0x130c3168ee90232)) (q (w 0x13d20e9ccb7095a 0x4ac2f584bb1e5e 0x72409e80630166 0x4ac2f081e503a6) (w 0x18c059836d082a 0x16fa0e9c1c9027a 0x25d44e984a50ec2 0x140419d83c50dea)))) (q (q (q (w 0x24020fbc4310702 0x20f2190c1290e2a 0x1b7c202433f996a 0xcfc2188320878b) (w 0x17840f28381078a 0x74c0e4836d082a 0x4f403180b30256 0x10540f281d303ee)) (q (w 0x18c09585e10392 0x18e09e80b306da 0x232402e81cb1de5 0x72409e80630832) (w 0x4ae575862a8167 0x130c1178c4b0c5a 0x24fc2aa84f10b6a 0x72409e80a70166))) (q (q (w 0x106402e8ef31192 0x273202ec09500c6 0x3b9454840639c8e 0x73402e8a570432) (w 0x2e242c285a900c6 0x2eec2aa8bdd196a 0xaa4131825b0fe2 0x252031c5ed0c4e)) (q (w 0x18c2c285a91a12 0x17b431382a9039a 0xaa449740b39776 0x18c0fc85ed0c4e) (w 0x189c131861c80c7 0x18a09ecbbb0bda 0x16142d480b30006 0x18e5dd813d1b3a))))) (q (q (q (q (w 0x24c2059cc251085 0x2eac77280b30252 0x7cc10683d90666 0x277c22d81df196a) (w 0x2e2416d838f0662 0xdec59883a5095a 0x16a407486350c6e 0x17c42aa86130c32)) (q (w 0x18c3208a8513de 0x4f61e78ba08167 0x3b820e4c05d1355 0x72e0b58e83126e) (w 0x72403d813d07ad 0xad43c08b8b0396 0x16bc2c587410bea 0x18ac3208a85121e))) (q (q (w 0x18e2f680630166 0x18a059c43108d1 0xa4458c406397d2 0x189c56186d8827b) (w 0x72e32089dd0bd6 0x102c4ee8b89141d 0x7962d681f483a7 0x20e20fac9a31541)) (q (w 0xd1c39641f794d6 0x15cc1bd81f709ba 0x14342fa85a703ca 0xbb452386270c56) (w 0xf7402e826305ee 0x72c209840f120a 0x273479e41cb8bda 0x1cb447486bd0232)))) (q (q (q (w 0x24d40fa83dd09ba 0x1742f681cb03a6 0x104c20789050816 0x3cf20e5c06317d2) (w 0x37e479841d391f6 0x18e03181cb095a 0x228a0e5c5850991 0x3a2a0f2c5730746)) (q (w 0x270449c41f58bea 0x24e44e08e6083ef 0x17403181f5104a 0x18c218886c8643) (w 0x2cec08c8d6e867f 0x171411d8bdd095a 0x17449c89c1067e 0x18c4368321106e))) (q (q (w 0xcfe2ef8e488643 0xcfc43685010641 0x18c433855f0a16 0xe344f6432197d2) (w 0x277c2c2857300d2 0x17b4031832110d2 0x143436c8a46867f 0xc844348585067e)) (q (w 0x189a190cbe900c6 0x5dc454433f98de 0x10c44f08bde868f 0xa7c3e3436d90da) (w 0xf160f68f128747 0xd9657883650a69 0x20942d181c31c0d 0xdb4730857b0ada))))))) (q (q (q (q (q (q (w 0x270427f850910da 0xf3e48889b71272 0x86c202c07b02d1 0xb6c2bd84c8882b) (w 0x10540ef87530aca 0x23dc334883714b6 0x21a477e88c50e9a 0x106654a8848882b)) (q (w 0x209413c8291052e 0xf3c20a81b70386 0x13fc1ee886f10d6 0x24e433288370252) (w 0xc1a1e7c0951dfa 0xb6c3d58ef1044e 0x2bdc31d8849193a 0x132c435857b1506))) (q (q (w 0xa5c13c441589c6 0x70c17288251092 0x77c10a8c65036e 0x10542d18565043a) (w 0x19943a689b70daa 0x24e446289110cda 0x21bc43588690a1e 0xf3c27f83dd1dfa)) (q (w 0x203c32084e309d6 0x17645ed44158996 0x1424436843117be 0x190427f83cf082a) (w 0x13ac27184cb1dfa 0xf3c6678364879f 0x239a1b2c4cb0c82 0x219c2a083dd1dfa)))) (q (q (q (w 0x132c437886b06ca 0x21b4280836c879f 0x26dc2ce8a5d0af6 0xf7477e88691222) (w 0xd94433854109c6 0x327420b886f10d6 0x1c9c0f2436d8996 0x15041ee8efd06da)) (q (w 0x21bc435836510ce 0x28c4424436d8996 0xdb43d58227082b 0x21ac27583cf043a) (w 0x13ac518436d8996 0x1d7c3c28ca2879f 0x199c2d282911cbe 0xf3c4248ef1044e))) (q (q (w 0x219c2a083dd1dfa 0x13fc437886b06ca 0x23fc26587ab06da 0x219c2a083dd1dfa) (w 0xd94265886f10d6 0x15ec57b43cf812a 0x327448889b70b3a 0x15041b6850d079e)) (q (w 0x21ac1ee836510ce 0xd962658efd10de 0xa7c0cc831b1091 0x33e446687e10522) (w 0x23dc33484cb08fa 0x11ac4f088c686db 0x15ec49c88bd09fa 0x150448889b70b3a))))) (q (q (q (q (w 0x12a40278084879f 0x267c1a0880902ca 0x196c0da81b70cea 0xa441808e5f1946) (w 0x21bc3fc885910ca 0x216112880f043a 0x1f8416d81710609 0x182c2ec84c30c6e)) (q (w 0x19a44378541010a 0x286445e88f70e2e 0x132c33686d51272 0x105425682070af6) (w 0xdb43e3819f0132 0x132c437821d0a82 0xdb43e3819f079e 0x87448889b70b3a))) (q (q (w 0x216265886f0a82 0x70c4128e5f04f1 0x3b471e43cf836e 0x397c57f8e0a882b) (w 0xdb43e38415104a 0x15a42ca857d070a 0x7b400488690aca 0x216443281df03d6)) (q (w 0x23143a6886f0ff2 0xd3427f8221044a 0x190449c8665079e 0x874265880f1172) (w 0xb1417f890086db 0x77c1b688370252 0xf3c10c807b042a 0x23dc334821d101e)))) (q (q (q (w 0x231436389390cca 0x9e4412436d8996 0x28c21e7c1b70386 0x219c1b688490346) (w 0x216265821d010a 0x26dc2d1857b0db1 0x1a2c67c436d9222 0xc243e387e10daa)) (q (w 0x10560b5819f0332 0x119220bc80d09f9 0x6d437284238856 0x27ea21ac57f0afa) (w 0x13f222dc2db0af6 0x116c306846b0986 0x18b4064445b8fc2 0x132c3208baf0976))) (q (q (w 0xe8c20a45818a12 0xe8e0d1819f1092 0x5c42d1845b0605 0x2c6445e89b70daa) (w 0x21ac49c89110cda 0xd942658efd10de 0x2f7c4928c04882b 0x169429f86010c0e)) (q (w 0x23dc4888ab5136e 0x2bba22dc6410862 0x10d44348509174a 0x14fc2a486070af6) (w 0x2ad44db85a50b46 0x116c43688f71222 0x21644328415053a 0x3bf4437886b0ff2)))))) (q (q (q (q (q (w 0xe8c20c84cb10ce 0x3bf44358365010a 0x2141b684cb10de 0x132c4358efd06ca) (w 0xd4467c87c686db 0x1384261893f0fc2 0x239a1a8c4cb0c82 0x21ac042836d0a82)) (q (w 0xd942658efd10de 0xd942ab8350810b 0x2cec43688fb09ca 0x3bf426187e1023a) (w 0xd4628c84ad0996 0x10ac254837f0801 0x21a447b87950e2e 0x47459d886d0b02))) (q (q (w 0x130c49f87e106a6 0x2194267835110ce 0x2642658efd10b2 0x24fa1a8c4ad010a) (w 0x10ac1c9840106a6 0x4a438b87950952 0x12b41a8883711ee 0x3bf442c8865099e)) (q (w 0xd4604280990996 0x2aa21b6ce5f1091 0x20921d1c35b06aa 0x11546a385d31602) (w 0x1f8441b819909fa 0x19a438b8cf915da 0x21b4214864111ee 0x9e220ac4cb0862)))) (q (q (q (w 0x2094785829b163a 0x106643787c708fa 0x106421ac2ef0c41 0x20dc0cc84fd06e6) (w 0x2bb43f083330232 0x199467c84670952 0x24e43348ab50e2e 0x21bc23e864111ee)) (q (w 0x105419884cb0f8e 0xe4c1cd8f4f0f8e 0x21b41d184010722 0x219426784310856) (w 0x264265886f10b2 0xe8e23e846486e7 0x1f1c0cf8bd909f9 0xdcc47b8ab50746))) (q (q (w 0x21bc435808506a2 0x2161b284cb1dfa 0x244458c89b7120d 0xd4611384cb10de) (w 0x2c64456829d1c69 0x21941a883f50dd2 0x11e423787f910b2 0x6543f0816b10de)) (q (w 0x132c0d08849044e 0x1eac5a2846b09fa 0x2b4c3f043518996 0xd4425684cb0986) (w 0x4745a787aa86a3 0x132c26183738fc2 0x10062658efd010a 0x3bc220ac16f1d91))))) (q (q (q (q (w 0x1eaa22acec919ea 0x1f8220ac4cb082a 0x2143e3841508aa 0x294220ac4cb1dfa) (w 0x3745538e3f06da 0x18e466f85d90212 0x11ac0ca886f05de 0x89c6d1436d8996)) (q (w 0x6541b684fc88ab 0x132c1a8843110da 0x1f1c200841506e6 0x2141b28efd10d6) (w 0xa6c50543518996 0xccc21a88250832 0x4646a9846710da 0x2a8455a88bd0cca))) (q (q (w 0x2cdc3f088f71272 0x3ec0ba847d1d92 0x190404287ab06a2 0x132c77e886f10d6) (w 0x3b6c0b58dc4810b 0x2ad438b8163173a 0xd4621881290cd2 0x77c27f8db90435)) (q (w 0x9ec16385c5036e 0xd4435f86cd0ede 0x132c0948431047a 0xe1c35781e886cb) (w 0x12ac0fe8055072a 0x1c5c16382c31db6 0x17143b8876f0cd6 0xaa46b241e98252)))) (q (q (q (w 0xdb411e882486db 0x143c2af81e90476 0x7a6436843109fe 0xd9427184e7181d) (w 0xd340148957104a 0x21432081e90a7a 0x7a6265886d106e 0xd5c1ca85610ddd)) (q (w 0xb1c730804d0886 0x11942348edb0956 0x1c5c36389d302d2 0x1afc35d8669156a) (w 0x70c412823d04f6 0x4a443281e9036e 0x132c4368431106e 0xe5428086ee83d3))) (q (q (w 0x3984026844306ae 0x11a476d84ab058e 0x1b1c4e9816908ca 0x1aec3348ab50e2e) (w 0x4a411e827b0d7e 0x13a460743658862 0x18a21b6cbf709ca 0x19042738d570ab2)) (q (w 0x1f1c0bb8aa086e7 0xab4157805d1092 0x174179836c870f 0xe1c1b9835111ee) (w 0x21940db8365104a 0x219c41b8129010a 0x123c2ac43658996 0x9847a2836d8c4a)))))))) (q (q (q (q (q (q (q (w 0x189a1b9c6410512 0x1721b6c64106da 0xd4446284eb062e 0x30dc16d876f13a6) (w 0x132c41b81290d92 0x10042ec836c8803 0x2141b98825010a 0x132c43681e906ca)) (q (w 0xd96159805c83d3 0xe1c412823d11f2 0x4a404281e90522 0x254265886d106e) (w 0xdce1b2808483d3 0xc141c3c2db1bd9 0xb7c26187e08803 0x1a2c36a83050802))) (q (q (w 0x10060bb829102c6 0x1f1c20082b31091 0x4a40428373056a 0x10060f484cb106e) (w 0x2142f18f3b1529 0xdb220ac40103d2 0x10040f480850bbe 0x1a2c36a8ec286db)) (q (w 0x5dc1a38163104a 0x2142ef81e88833 0x1f1c1c3841888b7 0x116c3138dbf09c2) (w 0x4a4042864106da 0x17420081e9106e 0x7a626584151092 0x18a21b6c17702c5)))) (q (q (q (w 0x1f1c1c3c493056a 0x23a4265864106da 0xe1e32083868803 0x1f1c6cb84351049) (w 0x46408e87e1070e 0x132c31f86db0802 0x66c1738df48803 0x2142658cf90fc2)) (q (w 0x3ccc3e3441583d2 0x2142658641082a 0x8ec14a82768833 0x46431082d5104a) (w 0xb6c1c387c706da 0x126c20c88490802 0x7a4042863f11d2 0xdcc6be44018996))) (q (q (w 0x18a2200c0850802 0xba415986410e76 0x89c32c443580ba 0xc2409381230682) (w 0x5dc1b6846902ce 0x116c1c387c688b7 0x1b6c3fc88590522 0x23dc55a863f11d2)) (q (w 0x2e721c3c4cb10ce 0xe1c314445b88d6 0x2ad420c884908b6 0x10d431f88f711d2) (w 0x1904200886d0862 0x7a404284cb10d6 0x13fc0db89c8870f 0x100632085350a76))))) (q (q (q (q (w 0x16fc0db84ff0a6d 0x1c1424d89d304f2 0x100419984690e1a 0xabc31188250bb2) (w 0x10c414886410926 0x2b72200c4cb10da 0x139e32085350666 0x203c23483cf1c49)) (q (w 0x1dc43b7849b156a 0x176427384ff0b7e 0xf3e43682910c82 0x203c223811906d9) (w 0x171420c823b1092 0x13fc28788e913a6 0x116c56d870d0e0a 0x10043e383cf0c46))) (q (q (w 0x190443684350862 0xe1c0f480850996 0x8ec47c8824879f 0x2f6421485d31a8e) (w 0x132c320861f0f2e 0xdcc042829103d2 0x22ec1b64373879e 0x5dc36d88e9060a)) (q (w 0xf3c1b9897a8803 0x1cac22d4373810a 0x35f443643cf8862 0x2b6c2ec84ff079e) (w 0xe1c1b986290c4a 0xdce04284cb0c82 0xe1e042890b03d1 0x1c344748cf91cb9)))) (q (q (q (w 0x1734069846505aa 0x7a41c384291566 0x21424987c708d6 0xe1e0428a470996) (w 0x291c320848917f9 0xdce1b98085070e 0x23da1c3c5ed0109 0x116c5068ab500ba)) (q (w 0x19041c3862709c2 0xdcc43681e9010a 0x308c50f43738996 0xe1e320862709c2) (w 0xf3e15b84150f8d 0x1f1a20ac1710fc1 0x7a40428401056a 0x100626583730522))) (q (q (w 0x19a420083cf1091 0x23e447b863f0476 0x132c1b98291010a 0x20941b9808506ca) (w 0x2141b982a90996 0xd962eb8dc8810b 0x23121b9c19b0631 0x48c32943cf9872)) (q (w 0x19041358c2c8803 0x190476083148833 0x66c55d443585ca 0x13a662a82d289cf) (w 0x5ac0d18b570f3d 0x5a41de846889d7 0x5bc5aa45498956 0x16561738aaa8ac3)))))) (q (q (q (q (q (w 0x2da2d3c4130b65 0x24422dfc08b0072 0x203475545cd9452 0x16fc04a45d799c2) (w 0x17a601483788bbf 0x10e22f5ce2904f1 0xd9416a460181a6 0x13721b2c2510ba2)) (q (w 0x124456a460587fa 0x37ac30cc93f0c1b 0x18fc24d82788c3b 0x188602e866c8c3f) (w 0x1e0a311c1c51a91 0x18da315c5d90af6 0x2832333c2ed14f2 0xf2c2da467584ce))) (q (q (w 0x154463c43cb8d66 0x175a357c93f0976 0x9cc1ac45d7832a 0xec42d48d7e84e7) (w 0xec65ee85ed196a 0x3dc1288c7311c5 0x17361c085cc8d7b 0x592300c44d0c01)) (q (w 0x7b428546c991f6 0xac44b446cb85a6 0x1b7e4ce85b88d9b 0x209441684311a4d) (w 0x6444d646ef9062 0x180c61b46f580ba 0x1c6424d84651ada 0x10c438989c1128a)))) (q (q (q (w 0x190419581348c07 0x3a41d28b32826b 0x2b6442743a58c82 0x11b423986e88def) (w 0x1c2654c872e8e0b 0x1c5636a877f14e9 0xf9e1f383e10dd1 0x2c3c29c85ad199d)) (q (w 0x89c45647278c82 0x3410189d08e57 0x40418480bd03ae 0xd9c5fc40bd82ce) (w 0x1ce61eb83d903af 0x206439dc22b1461 0x1d1602e807f0f6a 0xf6427c81d709f5))) (q (q (w 0x1d14435808507ae 0x38ec4a441d780f6 0x1d1e449847d0e8b 0x1d1c7a18a6b1081) (w 0x6843e8819b02d6 0xdec256833300ba 0x13d423587448e8f 0xf5c1ec83330e8e)) (q (w 0x1fc40c886b010a 0x5ac0d1819b0f6a 0x1ec02e83dd03ae 0x1d1626184f883af) (w 0xd9c3e88f2907a5 0x1fac71d893f1572 0x13e427d8745095a 0x12a23a3c05d0996))))) (q (q (q (q (w 0x20523aac4ad1c76 0x1d64694856303c6 0x142438086e51116 0x10ac25488910736) (w 0x2bd471d84ff0556 0x11943aa84f90c82 0x22144ba874d128a 0xcec1db868d0d1e)) (q (w 0x59c199833d06aa 0x21743f58eb1131e 0x1d1c435887d1002 0x224c23e83dd03ae) (w 0x130c17a877c8eaf 0x25d43aa476180ba 0x59c27e83b70d1a 0x11f47588757131e))) (q (q (w 0x224c0eb874710d6 0x1f423abc3dd0ec2 0x1d5e02e8757158a 0x339c249863109f9) (w 0x7c2318c05d1c0a 0x18c4765876b138e 0x17461086411c76 0xf743a3886b0fd6)) (q (w 0x7c643b87610eae 0x18d4582856b0ba9 0xdec30787550bb2 0x21ac13c83d30a3a) (w 0x8ec4ba88bd0cca 0x1a3434783330676 0x59c214898f14be 0x22145a9847d0536)))) (q (q (q (w 0x1a8439e882f0c86 0x224a28ec8930fa2 0x75c3f588910556 0x68c3da851d0fa2) (w 0x5ac02e819b0342 0x2c8228ec3dd03ae 0x78c28a460f8a12 0x77c307888b0ac6)) (q (w 0x1414023806f00ae 0x221434d86530eb2 0x257c372833d076e 0x263c4ae874d1122) (w 0x1a44155842b0866 0xf8c5a9847d0d1a 0x21471d83e90f1a 0x21f4400885d0996))) (q (q (w 0x1f44449851d0fd6 0x5ac0d187b50342 0x1740f8819b03ae 0x10fc09f405790ee) (w 0x6ec00b40db81b6 0x42c02040178062 0xde41ec80a50032 0x154c1a284fb0c52)) (q (w 0xc626585f3091e 0x2f7a020c5fb12a5 0x42e21880a58a02 0x1a842ec805d1122) (w 0x222c6428e3d1a0a 0x22144d781ed0416 0xa7c75441d78386 0x176402e88531126))))))) (q (q (q (q (q (q (w 0x1f446428d051e82 0x26bc0eb81ed0416 0x5c43f541d785da 0x7c614082d883c7) (w 0x26e2140cd3d1abd 0x9f414742ab8e2e 0x944c9427d850e 0xa1c131827c804b)) (q (w 0x324a13ec1d70492 0x924143827d03da 0x2f418241d783ae 0x1a0433486d5017b) (w 0x23dc3368aa10096 0x200442e81771356 0x9f6429805d10fa 0x21c11c437988fa))) (q (q (w 0xde21f1ccd70436 0x1f441488893054a 0x3c7a1bcc2a9054e 0xb5c13f821b00be) (w 0x123e0eb82ed05a6 0x70c35c850b1495 0x14560f581ed167a 0x9f6429829f04f9)) (q (w 0x9f40c986f514b1 0x2407787d108fa 0x190414182d50196 0x7b40eb81eb1126) (w 0x9f228ec48f05da 0xa2213ec7d108fa 0xde428e85538492 0x3b4140827c8a3b)))) (q (q (q (w 0xbb428e81c10012 0x75c1bc81eb1126 0x356c004427d891e 0xde40eb8d4d0a2a) (w 0x14560138552891f 0x9f42fa837903ae 0x22142ec810a8a3b 0x30bc14481c31a22)) (q (w 0x17d41bc81d70a3a 0x222c247889104fa 0x356c63b80088217 0x42a247c1d703da) (w 0xa02085c48f00ba 0x241448d1104d6 0x9f42fa81d7185e 0xde40eb851506f2))) (q (q (w 0x42e085827d0bea 0x154a140c05d1189 0xde413e848f8bea 0x7ac17682d284fb) (w 0x9f40eb827f0216 0x23c39c8dc28217 0x104427c84cb0822 0xa5c41a41d78996)) (q (w 0x5c43f7427d908a 0x75c04a437990ae 0x14561728ab683af 0x210228ec48502cd) (w 0x3a0c425460f8252 0x1a0611e8ae08c63 0x10d21a4c3490a71 0x15b45f94435854a))))) (q (q (q (q (w 0x171c2e5850b1b0a 0x2ffc19045c78bee 0x1a6e17c81c88b97 0xbe402e8df31541) (w 0x1d1e1c58dca8deb 0xb7414980830de9 0x1b5418383090d36 0x1a6e17c805d0cda)) (q (w 0x13e23aac1951475 0x38e23abc4c3032a 0xdd450d475981a2 0x2a2a1bac10d0222) (w 0x1372248c48b0922 0x51c0a644dd9426 0x2a605680a8829b 0x2e23b0c56f07a9))) (q (q (w 0x26ec43340b9833a 0x3a0c770476390d2 0x1dbe4d088728ed7 0x1c123b8cc0110f1) (w 0x66470f47838cc2 0x33b23c2c80d162a 0x42c40c43a98752 0x1a6634c89368217)) (q (w 0x1ac651581870d61 0x170a3cbcb9d10a9 0x132c34c47f18862 0x203e2fa89728d33) (w 0x35aa21ac4350129 0x12b43238ea302d6 0x191c39248158c76 0x20663208d1c8e4b)))) (q (q (q (w 0x294a40ac2f31029 0x5ac32380ef19a2 0x379c2568ea3051a 0x216615286410512) (w 0x24426ecc7509b9 0x191c42c8009144e 0x8ac10e816b0af6 0x39d47518d771a0a)) (q (w 0x2054179896904c2 0x19041448de7095a 0x39e44b84859854a 0x5ac32388591122) (w 0xbcc4b4824d1d46 0x19041448de7095a 0x18b466e4859854a 0x69c06580c704de))) (q (q (w 0x241258a4d0516 0x31d4383485d8c82 0xcac1d683a70d2a 0x704115821d0c8e) (w 0x341442c820f0386 0xbcc2bd82a512d2 0x1d1c26648a3902a 0x22a631c85e70a1a)) (q (w 0x9bc0a78103034d 0x190414588a90c5a 0x12b43a384dc8207 0x40c1268de70a1a) (w 0x5ac32388a30b1a 0x25a442e81c3043a 0x341411588590382 0xbcc2bd8ea3054a)))))) (q (q (q (q (q (w 0x31d4373414f902a 0x379c28684ad0e8e 0x40e0b58103049a 0x1a5431f8a9d10d5) (w 0x1b4c2c6832b074e 0x21740a787b50206 0x21640e081c3041e 0x34140b589690456)) (q (w 0xbcc3238ea3054a 0x23443024103902a 0x26b476a8ea2829f 0x4a417982a512d2) (w 0x40e0818435108a 0x2aba26ec24d1c6d 0x5ac31b85ed1306 0xbcc4b4831710ee))) (q (q (w 0x1a5621a8839054a 0x289c126850f1a71 0x19040e18d651e8a 0x7d443d4815854a) (w 0x24440a8873195e 0x23c452681070012 0xa9434a857b0c82 0x5ac4588691136e)) (q (w 0x205643b84351072 0x2faa42ccf4b10b9 0x7046a48a0903be 0xc3c40a885890bb) (w 0x217434a8d05043a 0x1a343638129099a 0x20e4152816b1162 0x341240aca2f086a)))) (q (q (q (w 0x32ba40ac8150456 0x260c10e866d0ebe 0x21dc68a8d0b10f6 0x3764130825d10e6) (w 0x3a8c40a828b1866 0x190434a857b054a 0x98468a81028d2b 0x1a54320828b1bb2)) (q (w 0x40c34a4815854a 0x17b40838e808207 0xc3c081864103ea 0x41e6828815054a) (w 0x9ac1858ca90205 0x41c762831b062e 0x254081c641054a 0x9ae6bc8f00820f))) (q (q (w 0x1302185c3ef0785 0xed40cc81e90822 0x68c115831a83d3 0x1a5623b84668787) (w 0x19603289930175 0x2ee4b981030c85 0x40e32085f50325 0x324454148158c86)) (q (w 0xa468f83db0da6 0x7ac130800905aa 0x23bc10d82191cea 0x350242cc2e91a6a) (w 0x2fcc5dc8de7028e 0x1b4c264485d85d2 0x1632451c8a107ae 0x228c6488a83074e))))) (q (q (q (q (w 0x321410c826105aa 0x3a8a451c2e903da 0x252454c9ad0346 0xc3445448bb8456) (w 0x2ec04a48a9902a 0x28ac22d84f48177 0x22544d686390bde 0x12b42188edc9193)) (q (w 0x29f434789451192 0x1fbc55c87d50302 0x211417987b9112a 0x2ec2fc84e70c8a) (w 0x25146a948c9935a 0x1f4444989db0d1e 0x1f440c089ad1572 0x1ed444887eb1572))) (q (q (w 0x2ec2fc84e71192 0x22a440a8efd135a 0x302c49f40bb861a 0x139e207893709f2) (w 0x2ea40acda90c71 0x23c1ec40bb97c6 0x3a8c2728b669153 0x21408348c9820e)) (q (w 0x40a05dc0bb17c6 0x190a081c5f5135a 0x40e05d8103086a 0xab412489b10511) (w 0x216414344358bea 0x9245f989b1041a 0x64c77e82a51962 0x40c04280bb086a)))) (q (q (q (w 0x10d629585588207 0x32c2081c1030129 0x40c05d8095045a 0x70404a40bb854a) (w 0x213c4dd88548207 0x26d465b452b90a2 0x11d426d48598662 0x23460498094919f)) (q (w 0x64a473cbf50da9 0x23a40b44193820e 0x5bc3d448ff8e1a 0x172483ced90fbe) (w 0x41c02e491b9e46 0xc866bc8320924b 0xeaa018c4090061 0x9ac02e43ab81f6))) (q (q (w 0x24a61978a5c84d7 0x1812497c2a71499 0x17ec01246058c96 0x4d61b78134804b) (w 0x3d1204dc6470135 0x192c1d049318bea 0x24ce2fa8cd28743 0x75a1b2c64106c9)) (q (w 0x192469141d7833e 0x139e26584e6926b 0x19ca49bcf4300b9 0x5c445341af835e) (w 0x172e6bc85ca8ce7 0x127a032c05f00c9 0xc8c061449f82f2 0x193e327879a8187))))))))) (q (q (q (q (q (q (q (q (w 0x225a0d2c6410349 0x17418346498c92 0x59c34586d505f2 0x26e2ff809a8f37) (w 0x19244bc6451d29 0xaa465340658006 0x25463258e92914f 0x5921d8c2b50761)) (q (w 0x2d6423248af915e 0x18042e385d292a7 0xba416a8a0d192e 0x1c9623a87248b8f) (w 0x257602580110d6d 0x13da4bdc21d1b9d 0x26b40c9497d8336 0x3c1402b419397c6))) (q (q (w 0x1fbc08d88449303 0x1ed24c1cc5b0c8a 0x267a4c2c7b90c8a 0x66c275498b9c52) (w 0x1e7c37d863e931f 0x305c4c746fb8f3a 0x1fc4c7c8fb02d6 0x66c0d080bb0df6)) (q (w 0x1b9237dc1930346 0x115a25ac4b7096a 0x1f4443e880108fa 0x190a22bc645130a) (w 0x16142b989f11192 0x2ec1e0837b08ae 0x64c0d181a102d6 0x1394350859888af)))) (q (q (q (w 0x1cd42c2830f0c76 0x2ec1da83dd1302 0x26760c981a3099e 0x1bf44748c1709d5) (w 0x66c0b580bb08ae 0x222a22bc99d0326 0x2f8c71d805702c2 0x133c05d864508ae)) (q (w 0x5860c9819b02d6 0x64c32184e51855 0x6d222bc5f905e6 0xcc038835d096a) (w 0x27c04e800f006a 0x22541528315043a 0x26042e482f308ae 0x218426780bb1126))) (q (q (w 0x6843ea8881100a 0x25d408e81a30f72 0x305c348867b0d1a 0x5840c9819b0fde) (w 0x16645b3400f82d6 0xd60c980bb076a 0x3ba458f83e90969 0x1a82152c11d0702)) (q (w 0xa9444780351192 0x1ee4007858f0ca2 0x58443088810fde 0x5ac26780bb05f2) (w 0x263c0c981a30336 0x30aa007c0bb0326 0x28bc4c2403585e6 0x3c03f87a30df6))))) (q (q (q (q (w 0x3e0c980bb0346 0x12a20b0c47d112d 0x2d8c3e941938eba 0x19143f542a58f6e) (w 0x3c751435d8fde 0x21043228844801f 0x115e186800e87d3 0x17d40d189250c85)) (q (w 0xe1c58744b5801e 0x14f427f850f0ee2 0x359c2c9823b049a 0x12d411b8d151a22) (w 0x17b40c788a708d6 0x17d415680bb076a 0x2ee751864b001e 0x3a11bc3690869))) (q (q (w 0x3cec5874435914e 0x3c1568ea30bda 0x41c22b42ad886a 0x3e0078d79055a) (w 0x1f22083c9d30fe1 0x2ca2156ce851d9a 0x2b8c2534435852a 0x5ac0ac8ee488af)) (q (w 0x1f24360887a896b 0x1640ae44eb904e 0x211202cc1370266 0x242209bc7c3053e) (w 0x4a441b459385de 0x194655788388b93 0x1b064808d8f02c9 0x1bee0028007012d)))) (q (q (q (w 0x9ea37ec11d0fb5 0x3c6442b475d8d6e 0x9f613e881e8ee3 0x20bc42982971125) (w 0x1fc609487528f47 0x21bc43d89511125 0x16cc2b68dde9193 0x26ac093891c9203)) (q (w 0x24265578aa111f2 0x99c13180f71cfd 0x179c46a40f784a2 0x16602c8158923b) (w 0x39ca492cf5b0435 0x39024c7cd9319ea 0x67c3ef87a900fe 0x267602e816b032a))) (q (q (w 0x2247ac40f11e9 0x1904153892f11e2 0x2686743886a91e3 0x114e229889f16a1) (w 0x258244fc04b0179 0x251c79e49618be2 0x7bc1f149b188ca 0x213c558884887c7)) (q (w 0x7ec0d749c780ba 0x7ee16182c100a2 0x3c42102c35b0409 0x17324e4c2ef1a9a) (w 0x10743c249d183be 0x18345fc44c18982 0x132c6628dc31bd6 0xafc51d8a1c8f0b)))))) (q (q (q (q (q (w 0x38b404a49db8986 0x17477281d293c3 0x27c65278cf893cb 0xb4a4fdc2f3156d) (w 0xbb41288e7d1cae 0x14fc0178ea09417 0x248c6e3809f0616 0x89c1f789b70cf6)) (q (w 0x97c06f8e7e805f 0x34d473f409f822e 0x4a44e687dc941f 0xb4a509c119023a) (w 0x3d423acc2d70eb2 0x130c509807b00ba 0x3a5c15380f89437 0x2c403c8003000e))) (q (q (w 0x138c25f84c31436 0x143250dc4e109ca 0x16142bc82351ace 0x8d424c858c846b) (w 0xea4001805b01f2 0x16e05880b700f2 0x8400480870129 0x18dc21c85d300b6)) (q (w 0x9a4136825f01be 0x190450d8117022a 0x138c25f84bb0986 0x2a8202dc4e109ca) (w 0x130c483811d00ba 0x2b9c29040b180b6 0x160427f853f109e 0x9645a58bed1432)))) (q (q (q (w 0x1fc7568f170d1e 0x12b426587a91092 0x241c27184bf0976 0x1fa208ac93f0986) (w 0x9b43ee8cbb1b06 0xa4416d8117013e 0x3cf211ac309060e 0x1fac04f802f0d22)) (q (w 0xc1c11a829105b6 0x1fc31086d50612 0x1f843ef879f127e 0x139425684cb0162) (w 0x130c483805d09c2 0x2c6271805b043a 0x27e08b8269013d 0x16c483805d03a5))) (q (q (w 0x34b44e641d38986 0x85c0f5809f1d2e 0x139405881d3012a 0x72204fc4c309c2) (w 0x16c04f807b120e 0x2d543cf405b8986 0x19b436a87870fc2 0xa4426184cb0252)) (q (w 0xbc5f68840813f 0x1e3403f86911bba 0x47409487dc8163 0x1ea46ba88488393) (w 0x130c483805d013e 0x2c43d3409f8996 0x27c41b88350163 0xddc01f89070392))))) (q (q (q (q (w 0x130c25684cb127e 0x16c27084e30976 0xddc01f80b0813f 0x20dc41a893f023a) (w 0x130c25684cb0fba 0x16c27084e30976 0x1ba449a85968163 0x21f440088930ce6)) (q (w 0x19cc3f441d38fd6 0x74c2da890f043a 0xc8c2158aed06fa 0x115c4ba802f0daa) (w 0x1a34348868b1dd2 0xbe1a9878d00fe 0x20c5358c830f29 0xbc3d787a11ae6))) (q (q (w 0x17427084e3095a 0xddc1a984c30252 0x612017c05b007e 0x1eac2da821d150e) (w 0x132c01787e1010a 0xddc02e84e30986 0xddc314805b007e 0x27c02d84e10c82)) (q (w 0x1ea2017c93f0162 0x212449f803f0ac2 0x2c4094802f0fbe 0x16c02e84c30996) (w 0x241c01f893e805f 0xf14642409f8986 0xc2410e8ddb012a 0xa44133866d0daa)))) (q (q (q (w 0xbb406f8d350222 0x17427084e50012 0xf401f809f005e 0xdd2058c05b127e) (w 0x97c124825b01f2 0x2c400382ed1cfe 0xbc27284bf0986 0x16c49f803d013e)) (q (w 0x21544618c6c805f 0x214c1f78b3b0f26 0x1fc08e81151e2e 0xbc3d487df1092) (w 0x24fc1bb803f06d6 0x132c02e805b013e 0xbe4fd84c3095a 0xe047a889810325))) (q (q (w 0x2a0439d87be807b 0x23a44a281630746 0x12b425387190e26 0x16e26184e5005e) (w 0xcf425483351905 0x11f4346894912ea 0x21fc40187d302c6 0x16c2188ed310da)) (q (w 0x132c261802f095a 0x225460f8f0c813f 0x284c15984ad013e 0x139401782f3062e) (w 0x5b476e409f8986 0x16c3f787d5108a 0x27c2e985c70852 0xbc25686411426))))))) (q (q (q (q (q (q (w 0xacc133825b0986 0x16e27282f3062e 0x27e261802f13ca 0x2c6418885f1211) (w 0x17404a83f912d9 0xbb4261805b1dca 0xfe46b74111805e 0x17425f858d187a)) (q (w 0x130c017805b1dca 0x20b208ac11105da 0x9dc2bd88250b9a 0x8ec02e89fd187a) (w 0x64e4e6818e830b 0x35bc16b81df030a 0x18fc24d8aa10232 0x3b94176805d0c82))) (q (q (w 0x23a459d82a4830b 0x82c1088e9b0c7e 0x464723828f00f2 0x283c169896514ae) (w 0x19040c282491ade 0x139425f84ad0996 0xbc02d805d09c2 0xbe08882ed0986)) (q (w 0x9444ac86bd14ad 0x44408a802f0bce 0x2a82017c09f05da 0x20d43ee805b82e2) (w 0xc1a04fc05d0392 0x5c416f8d731dea 0x44631f866b0db6 0x5c43f68c9d06a1)))) (q (q (q (w 0x4563348f3d120e 0x23da088c1110129 0x45a08ac05d022a 0x124454584fd06e2) (w 0x99c08a86df133a 0x1c5c0e4826d0bde 0x18e404f805d11ee 0x616265802f13ca)) (q (w 0x6143f081111091 0x72402e84cb013e 0x1fb45e387e8813f 0x61647b87170222) (w 0x7243ee817102c5 0x4520e9c8f70cd2 0x18bc134892f08be 0x12ac3ed837b0aee))) (q (q (w 0x1fb4248843111d6 0x1c5c32081850222 0x74c3a981df11ee 0x27c16d802f13ca) (w 0x1f82088c1c900ba 0x174265811100b6 0x1e2436f405b8392 0x24bc22f411180ba)) (q (w 0x3274510862f04d2 0x77c27e88210956 0x267447587a90e2e 0x12442b088f70fe2) (w 0x20d442a84310222 0xb6c02d87df1092 0xbc2658641013e 0x16e4f281c900ba))))) (q (q (q (q (w 0x29c456c8c0f10ad 0x16244278ae709fe 0xdec51087370af2 0x16c4f2802f0996) (w 0x4562148418813f 0x1c5c50c809f0956 0x1fc447b893903be 0x72402e883510a6)) (q (w 0x27e16d808500b6 0xcec36081710fcd 0x19a42558469077a 0x142447b8717156a) (w 0x45404281c90ba2 0x27e02d805d013e 0x22b418181711c45 0x5a403d8217043a))) (q (q (w 0x19a438b86db0b72 0x7e404a88f70c7e 0x10e46df8007125e 0x179c20c82630852) (w 0x27940e4805d0c82 0x27c02d892905b6 0x32747a7409f8996 0xbc04f8c2a822b)) (q (w 0x10847a7405b80b6 0x27c4838aa0813f 0x72402e802f0b16 0xbc4fa805b13ca) (w 0x6162ec88de80b7 0xd602d802f0069 0x35e43ba829b10dd 0x21b44128f090f8e)))) (q (q (q (w 0x132c3f08085106e 0x74e01a805b001e 0x10c44dd8b7b171d 0x9664fd805a846b) (w 0x8f412c823503a5 0x33945278b8e846b 0x9a63e689950fce 0xa9604080830e01)) (q (w 0x2c0c53484b708f6 0x3b4c1c08d831292 0x1f4c43f88030fda 0xd40e4833b046a) (w 0x25211ac25903a6 0x36e41a6800313ae 0x132c320823504d2 0x143c12c81d30392))) (q (q (w 0xcec4414235806a 0x1a3c4a286c308d2 0x1fa4672823d0862 0x72411a87cf111a) (w 0xd4287825903a6 0x1f6c4f886ee846b 0x3c26582350f82 0x96401a81c900b6)) (q (w 0x11ac6078cca846b 0x10c4347894508ca 0x1f0441887db19f2 0x27e44f58c3684d3) (w 0x2252181c9d30d8e 0x17b447b83358c8a 0x18ec31c85851122 0x1a34334830305e6)))))) (q (q (q (q (q (w 0x1ec39f8094867b 0x72479e81691502 0x8d419e826886a3 0xd4401a81c9005e) (w 0x8d602d8259001e 0x2e74422846b181d 0x8d43e188431aa6 0xbc1a8868f128a)) (q (w 0x8d612c805b006a 0x211441f85ed070d 0x29a4148829b0702 0x207c0b684311286) (w 0x7243e188430fba 0x74c02d800f006a 0xd4611a81b704b2 0x8f418186bb04f5))) (q (q (w 0x1edc0d18a9486d7 0x22546bc88910e52 0xcf4148829b111a 0x1fb47698d951286) (w 0x724017836b0fa6 0x9640e9805b006a 0x9a41a88235036e 0x16c007803504b2)) (q (w 0x66c3be4035805e 0x23dc02e805b85ea 0x74e3348035005e 0x1640ac8d5d1041) (w 0x18e4133826d062e 0x58c0b58de705ee 0x19040e9812906da 0x5620e9c035005e)))) (q (q (q (w 0x9b414580590196 0x379c17b863904ce 0x17447d88b102d6 0x19040e987c1001e) (w 0x247202cc035005e 0x2c20e9c035005e 0x1f4c436885502ee 0x17413888f9047a)) (q (w 0x16426589d90163 0xd4017805b03a6 0xbd40cd8df4846b 0x9a614880b084b3) (w 0x8d219ec2950fa5 0x2e7419e43518bda 0x23dc0588ab50f2e 0xd44134862708d6))) (q (q (w 0x74c11a825900ba 0xd4265864100b2 0xd40178aca80b3 0x211409b86488163) (w 0x20d40bb80b11992 0x16c02c87c3005e 0x45202cc035005e 0xbc0ae8cdf00ea)) (q (w 0x16e01a8059032a 0x1d6410817b0f49 0x39431c85ef00b5 0xd402c802f05ee) (w 0x22446e387b6806b 0x34ac04a405990aa 0xd40178bdc80b7 0x4567238bbc8163))))) (q (q (q (q (w 0xbc6f382ed09d1 0x2e1c441415d806a 0x23dc55a85cd111a 0x77c2ae8af100ba) (w 0x15ec2c68a790656 0x143c320863b0c72 0x21401a84cb05da 0x74e01780b102ba)) (q (w 0x260411ac07f1d9d 0x2a844c28eff06ba 0xc5c08c8da702d6 0x9b44968d6f14ae) (w 0x16341d98de704ce 0x74c5068a8305d2 0xbc267808502ba 0x25a2042c0b1006a))) (q (q (w 0x379a0aeca5704ce 0x21401a815d005e 0x1eca0aec02f0c72 0x58c0bd8ef10b9a) (w 0x4640ef809f0222 0xd426582d505a6 0xbc31d857b17aa 0x57402e88f70cd2)) (q (w 0x27e0178de7010a 0xbc31c8a790069 0x223475b8b9c83a7 0x27440e94259911e) (w 0xbc12c863b0af6 0x17447b8ab5013e 0x1f1a0e9c0b102ba 0x74c436886f1aa6)))) (q (q (q (w 0x17447b8ab5013e 0xbb405884cb02ba 0xbc0428b67006a 0x30ac1768034810b) (w 0x13ea017c02f010a 0x1f7a01accc1199e 0xa6c14f87db001e 0x27e2fd8b10810b)) (q (w 0x2da2058cbb11091 0x6ec293415d84ce 0x25dc22e41d38682 0x91212cc431173a) (w 0xc1418381ff017e 0x1a2436d81430282 0x47c16f8752817f 0x21604287ba8283))) (q (q (w 0x32020a1c3570dd1 0x2de447c41ff8566 0x74429142459542 0x98c52341dd83ba) (w 0x13146ff42699bda 0x20fc280883c84db 0xd466ca87ec867b 0x31aa1b5c4751d21)) (q (w 0x2dfc5a5436d8bee 0xb9458543778b0a 0xea6124828e870f 0xece429817b0f69) (w 0x3d721dec2af1471 0x1e7222bc7a90bae 0x115c0bb817b0bae 0x241c261890488af)))))))) (q (q (q (q (q (q (w 0x10c43018eda88bb 0x11ee458883488bf 0x1f12253c0391ced 0x212c04a88f1093e) (w 0x12de007805d0996 0x4a453d8be51069 0x23dc38b84ab0232 0x21541bd805d0862)) (q (w 0x12dc04683db001e 0x1745b744e18012 0x1384199800f10aa 0xa247178de689c3) (w 0x13a6007876a89c7 0x12de27084b70d41 0x1740778f5d1355 0xa9c14344e1801e))) (q (q (w 0x1f1411d80ef0a4f 0x23a43358b63058e 0x17431f81df001e 0x7046a488350f52) (w 0x20d4094800f0012 0x3d622b0c095001e 0x2404a85778126 0x1aaa2c0c4b70ac2)) (q (w 0x1a4c59d45978bf6 0x42b280c10af6 0x385c488838513e6 0x143c2dd8597109e) (w 0x211c02e827110aa 0x214415c800b0fee 0x144a2dcc5d9001e 0x114407b8e19065e)))) (q (q (q (w 0x319c4b98439089a 0x17e46a680f79a8e 0x77c007823b0b72 0x144e2ec81c11a92) (w 0x17e46a6825701ed 0x14aa07bc1c1001e 0x3dc287859703ee 0x3c02e85d90a26)) (q (w 0x165c052884e83ef 0x214402e88550a1e 0x99c07b40a5801e 0x7dc05240f79a9a) (w 0x3c07b88550862 0x12dc2b08581012a 0xa7c44b40a58012 0x7de225810e81ef))) (q (q (w 0xc195836f1d19 0x14445c9887e84af 0x3c482436f8a2e 0x70411c8218896f) (w 0x144e00780950126 0x366a083c1071189 0x12da2b0c8f711a6 0xa1a2cbc16b09ce)) (q (w 0x2c6414885b98492 0x294007805d0b77 0x86410e8003000a 0xc4e280290382) (w 0x2542bb85970126 0x92450445138a26 0x874007805d027a 0x25404981c10432))))) (q (q (q (q (w 0x12dc0018005014a 0x193a289c5130996 0x2e7444a4577853e 0x17460bb87d48b2f) (w 0x2b2212bc2570ab9 0xa442a946218bf6 0x1405284e91632 0x17410c821d0006)) (q (w 0x23404a81c1001e 0x347c1d445538a26 0x18be0e084110996 0x154e04a85130aa6) (w 0x3c02e84e90b75 0x86410e8005014a 0x154c32089c50052 0x2540e086d10006))) (q (q (w 0x35522ddc513011a 0x10443a083a5065e 0x154c3208ce30b76 0x188410c8d490006) (w 0x7043688af904ae 0x95e289808d012a 0x95c07782490a4d 0x25212bc0950382)) (q (w 0xc07782af1ec2 0x4f21d2c2570bea 0x18bc247821d09d2 0xe9404a81c10432) (w 0x144c04682570bea 0x14052800f00ba 0x984271408d8006 0x7042fa82a90512)))) (q (q (q (w 0x2542fa81c1077a 0xef601089d4827b 0x393a09ec80f0279 0x12dc01c88d7054e) (w 0x12de077800f02d6 0x7da271c9dd0485 0xc34f41f788a2 0x149e14883b88a27)) (q (w 0x13a22a9c5130129 0x1d1c04a44b7896e 0x1743238e7089d3 0xc0488e648b77) (w 0x18be04780948c43 0x3b9446b81d7120d 0x1876017861c8c9f 0x1f840b587850129))) (q (q (w 0xbe446b8ee71db2 0x1a261db85668ce7 0xef2349c6210129 0x3bc67d469f8826) (w 0x13e46eb84f68d57 0x1b7e2188a2c8d77 0x314a377c24d1b91 0xb9418c471391ca)) (q (w 0x1ca60db89428e33 0x59c0b1807d1b79 0x1cfe3af8b768e6f 0x33621b9c2f506e5) (w 0x13e458a8c9d13b6 0x21523bac4c3005e 0x1e1e0cd81991e92 0x253a3c4cb0f110d)))))) (q (q (q (w 0x21e23c6cce50536 0x191448d88950d32 0x1df6261877c8f27 0x22523d0c2db15f9) (w 0xf9437447ab88ea 0x120452988d3095e 0x1ba647b89211e8e 0x2a822a6c54d09f1)) (q (w 0x11d423347bf8246 0x396441847f18676 0x1b9c3368cea901f 0x230e11383fd1236) (w 0x12c00682bd0d6d 0x360b1810104ee 0x121c42f829b121a 0x3c2bb88548d6f))) (q (w 0x1a0c24d86b71062 0x121c26f872d11d2 0xf6c2b8872689bf 0x71431189bf0c86) (w 0x15de0498c990696 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425616602532670644250820614),(6,3457004835325296405604506715878553646763548687),(7,1581239),(11,1042376645500937150210190196743),(18,8523413676186657964167),(23,1843423),(24,1121523315909451977),(26,9150666052578712469664),(30,5030631836449748789425441096286222),(32,1040432131183337622),(43,9150665995396523491409),(44,911197017781428493072353525839),(45,129205234262192),(46,1572993),(49,1121528812863611072),(50,8191286714466965872779),(53,71031845175179849388621963),(58,864791193677381665),(66,702645112874147868),(68,8671005664617467879563),(70,113812004331655),(74,174),(77,8486502173637977514081),(79,1040432681274515591),(82,932345737978658880),(83,1085491220154351776),(84,66498631664601462463430801),(88,927847086555775009),(89,22952173638),(92,62871263855890825760309384),(93,1080970025722978417),(94,29233222134318968871025431756740292259702865338378),(95,39553315463145642715806163736004528017219766165530),(97,2028471242300489109506482273075206),(100,1108019665061036244),(106,1108001519159402643),(109,703175635050066454381190127628),(115,73752592536779443454320793),(116,8486502187386772472008),(122,12215058583),(123,4464621029226359300121),(127,66526963794000),(129,12282290311),(131,70376529748018),(133,131953946189936),(136,8929278087250810765338),(138,102815746982023),(149,616567892599378002564086988944),(153,12483526811),(154,1112517766459023561),(155,9150422813657874776121),(158,136903090692231),(160,576496490391093277),(161,123314123350373469155549250),(164,467996951341241270804879163528),(166,66800826086393288456257672),(167,4722875442960026304529),(174,1802425),(176,544997684231471129),(194,1103448436743397464),(195,1121520016837714127),(196,8486502192334641946826),(199,136905708208312),(200,1053966022762569885),(201,1121531561642516634),(210,9187591072521666699480),(215,3911160127781303812106),(218,1819509227992186914),(222,1765440743427858438),(223,1324114368224616454),(228,12483526683),(229,1085496716839944380),(233,1612345298024587271),(235,123708950913169),(238,1612345298024603689),(241,1080949679992610849),(242,1062978719844016334),(243,19949416044135956002979846),(244,75264487721589774805606545),(248,9113533846159560597658),(249,1085496717980680366),(250,16711876791),(251,7859263322892843270280),(253,777458384895057663468281143336),(255,136902151200928),(258,25942769225122153660669548427196984680334556897306),(265,792729753094307879),(276,33853612518724932483694608),(281,136905037193429),(282,3947963563176890703889),(283,131957033328807),(289,614091105900292574227858055366),(290,6936818015217612415008),(291,1378164162030886930),(299,1117006519592214663),(300,517964540588548125),(308,136905506914520),(309,1085490669324083278),(310,133604958503069),(313,59822521210098784730594229708680224808),(318,9150449853955188408377),(320,3408064),(337,297135834935421602510680637464),(338,30226208005708121989464079),(341,235852962283546),(342,123155772538913),(351,1013431976445845649),(369,30225396254375692260884508),(385,15385575412617666027546),(389,12322933991431280402446),(390,16711925943),(398,869295894964731965),(400,136905372663886),(402,3652653506969536118790),(404,14794739153262386675778),(410,1117025757152821361),(414,8634112156672665083962),(415,9187586568370605482154),(417,12027736546106405347334),(419,4722659249834464329753),(420,8560329705973458714759),(422,9076838540037661704326),(424,10552627567041245044761),(428,891425031574052344718489354278),(430,1117024659453255708),(431,120958829699226),(434,133605831205051),(437,2596448045215476163395107301113888),(438,1094503917571063974),(439,24832262245),(441,123708011577501),(442,66800678634040638034854036),(443,1085496717980967118),(444,1116998271174115361),(451,133603616317610),(454,121509860958346),(459,1639371844329496620),(463,1116992773347090489),(464,15200626076826045120544),(465,188024609194009),(466,932347939485065351),(468,1107988324952621206),(469,123158187483161),(471,53198639723788536736989320),(472,1121528810917208217),(473,1080969473349779489),(476,1107994922089635975),(478,999913480378310791),(481,1013416031379906705),(482,792352656434416219274722344992),(485,74962293151167066548863143),(486,136905507045596),(487,576524531696025650),(497,8855495606857878519947),(499,123314603015258981840576578),(500,1117024661466521658),(502,8929151952371149709393),(508,10402922528),(509,122407908650548009959440401),(511,2271877492634163252127011237855298),(512,14351864145614947303430),(514,19194306586),(515,116562259992721),(522,927827290380312609),(523,8302007725051442626717),(524,133605629771965),(527,129205166981262),(529,22951952469),(535,28253773912),(538,4722659249834464378905),(544,190223229878346),(547,1058448728716075162),(553,1085495068377948360),(554,4464621008333423509521),(555,72846082666519258004062241),(557,22953009267),(558,121508920950817),(559,544998783004926007),(573,1288135059027001376),(576,123314123386405014953541657),(577,12987052816778052313120),(578,133055806062625),(583,1121499123901980838),(584,129207717535897),(587,1049461873043996824),(588,16174686353),(589,3547447),(591,8590729241),(595,65288156192370657376477319),(602,66498004475290311619412001),(603,123157584338977),(606,1013431972486389905),(608,9187491980680044454033),(612,129756399468732),(619,1035933474257379361),(620,4243016880121228558362),(622,1094497317279703190),(623,40211743320538920631476526085484838937),(624,6752188448742758817806),(625,614091105900292574228126490822),(627,132506252337312),(628,129207784562827),(629,74961665777190734366769202),(641,123324084731801905205657650),(642,194621209362531),(643,194621209395299),(649,8634008573885799587975),(650,123708011667609),(654,1288162549234024462),(655,16711688352),(659,1107994922022133817),(661,111834567592453643610619954),(673,1121530462130856089),(674,1540364128904396888),(676,12766687287315236773914),(678,8892344075503913009312),(681,1053956124741918855),(688,8929233008366604386336),(699,8671010168217095495815),(704,8670902060381467918400),(705,8892371093803075444872),(707,1085496717980852429),(712,1121528812326690961),(713,1094477525533565062),(714,869297544165040273),(715,1540367428243882072),(716,73148904475798215396540577),(723,1085497266461343889),(728,132506923630768),(732,842274297670320278),(733,1053913238821748833),(735,62870636662092568835793031),(739,1099011912694718642),(740,113262180548635),(741,1121528814138654798),(742,576520133112619050),(744,1116976278525190177),(747,1085491220153868441),(749,204517015437396),(750,204517216788564),(751,7674638256168789745799),(752,136905372737650),(756,70125667467947568205463687),(757,1396146674501820431),(768,14832787611),(769,1562815598869045303),(770,12987016787981905428497),(772,203417369329699),(774,1013431975439179921),(775,131953878499355),(780,1013431976781357201),(782,15100747921),(783,70372502724646),(784,8486434621845811880075),(785,1040445325121503367),(789,7627097208897392872371151748735037),(791,13892722831),(792,1008911879848329249),(799,3539072),(804,8117112376369988698144),(807,113812339654689),(808,1008908579703095328),(809,14351864145614343323654),(810,8486502186836680622214),(811,14499438098204019736582),(812,193138594659002634868287946758),(813,1747451633954258978),(814,282280554242609088729612304402),(815,14942159955973048975366),(816,15089733908562725388294),(817,1842027226129039394),(818,3449143),(819,15839223978),(820,3514655),(821,3547451),(822,3383424),(823,1769969632091111458),(825,702604427185627164),(826,120959232598201),(827,135804921208999),(829,3481873),(831,3449113),(832,4722884429266077171738),(833,3547417),(834,3416349),(835,3514653),(836,109411771653773557225807914),(837,3383583),(841,1035941726299537547),(842,188022998482969),(843,1805998429110075426),(844,136904298848416),(845,2028436574841048498591740620718112),(846,3689610047712439631882),(847,8892330556454868230279),(848,16309272759),(850,3285287),(852,3252597),(853,1107986125392388231),(854,8929021365024385925136),(855,1085494518890602672),(856,75264709150085300732174543),(857,136355079839911),(860,116009685147786),(861,8302034753246746378393),(862,614092012926716692373922341039),(864,1288131758478589966),(865,127247965928137891286278194),(866,316932297315501115712523730970),(867,3416379),(868,70370891874318),(869,8486524694388450672815),(870,1085473625686270105),(871,129207784136843),(872,8670811983992216232071),(873,130307833077937),(875,1121528813870391501),(876,1933497),(877,3547457),(878,14647165200672710262850),(879,517962339619110967),(880,3285347),(881,3285353),(882,14942313105852063088706),(883,576514084792041504),(884,1010197761372883679792179970073),(886,2068998919981883390543564107759622),(887,1108019114164019346),(888,134705946517679),(889,1085491220020134095),(890,2028404388097574195309809747886086),(891,886434588447054839993682411584),(892,576517382521610257),(893,113259563843727),(894,100066027552795),(895,579425762153675467284199104716),(896,30226207992195121533763590),(897,8892272009660383592600),(898,15052993577442018426946),(899,576522881958805552),(900,576519583088377935),(901,6973711533054597242934),(903,13355960682153647923242),(904,16711909564),(905,101252260268172000826359825),(906,1020135437826175646525613670425),(907,3514715),(908,106115422879904),(912,270248416054059033),(914,4464634536726974890016),(916,752131927787700250),(917,4722875425365692776465),(919,1504261106326700111),(920,14942407690241203339330),(922,132506923434160),(923,117578587792402862385135633),(924,8191349783555661750414),(925,106114617442449),(926,16309346526),(927,560805447551317594274715904426052124475458),(928,70730351738687069399425195),(929,22952861778),(930,1013431975908999325),(931,1058470171138973835),(933,96768767647759),(934,3416427),(935,109407312805914),(936,1058470171071963274),(937,576493741612023834),(938,8302034753246343700633),(939,1013431975908974745),(940,846779545692635279),(942,6287829247410390991799128627953670),(944,71637525718743957326094478),(945,111834272426520866441510962),(946,19193397277),(948,6973621448971180490896),(949,123158188458017),(950,5050924178592472880206551644192952),(951,8634112177563386011744),(952,1117015865776078881),(953,134156593627341),(954,72544183266517527542603921),(958,1013416031648219293),(960,8634076139976448901318),(961,2028481147634192094949026859925510),(962,8301967174510170022033),(963,73148313846684093688717361),(964,1121529363021316198),(965,576519582350196815),(966,4464359791306953932825),(967,16711909569),(968,136905506881719),(969,8929156464767876874353),(970,70374918864922),(971,1540364126353293376),(972,132505983885488),(973,292766964349403150),(976,106113609998393),(977,9150666030035837517881),(981,1117025756146049113),(991,8590196755),(1004,15089733922307694616582),(1016,1540297599927197775),(1028,1823994135250690054),(1030,123709890822301),(1031,931004056269852492853542658113),(1033,8302034751047790559389),(1034,9150575971788394037400),(1035,8670969627573977735313),(1036,1099011914909606109),(1038,1108019114164297941),(1068,72846082666534654858330288),(1070,914336839779041441),(1099,544997684231733304),(1100,1117015865373171770),(1101,6899906528621179781254),(1102,196819561537571),(1103,239478555724340992991440336951216474191485872986333199),(1104,999912930287362190),(1105,4868328012822876061128256260456590),(1106,3689686616602753458216),(1107,136905305669815),(1108,8191291231262276444305),(1109,9150621011627119288416),(1110,576496490458251296),(1111,38688024574640083901300750),(1112,19193618464),(1113,157236672864315),(1114,10552654605132086648897),(1115,8670969627573977489550),(1116,1040428282691068039),(1117,12953460881),(1118,3449209),(1119,74961702850853658038632600),(1120,123157785346075),(1121,599219802734012549516734234641),(1122,3408000),(1123,13872496542763753201752),(1124,74962256262181963698995232),(1125,9150670557827942711496),(1126,576527279736946744),(1127,12987084355170791555104),(1128,13892706439),(1129,576514084523606048),(1130,16376365213),(1131,123158188490785),(1132,247613398103517356856353030178),(1133,3481959),(1134,4722884455657577693222),(1135,544999334170386520),(1136,16175079629),(1137,9150684072475383972018),(1139,21542666322),(1140,3547423),(1141,4722884429816101527578),(1142,32947139744644018567708706),(1143,1058448728514674830),(1144,1004403333962866826),(1145,1094478076094898346),(1146,8892344075503845859467),(1147,3506304),(1148,70372502724658),(1149,2351232),(1150,8855301932278463569979),(1151,23018553358),(1152,596758131813980357348623253679),(1153,1085463728873414795),(1154,123158188392481),(1155,105563586428961),(1157,136905506832571),(1159,132506923630800),(1160,3473536),(1161,1044962122311065775),(1162,68311392898444387619962934),(1163,132506923581642),(1164,103914385440826),(1165,133049564938337),(1166,16309256349),(1167,102816283861146),(1168,3514721),(1169,3481935),(1170,932341341542989970),(1171,8892344075504450085024),(1173,3514703),(1176,136903694672038),(1177,1121528813870047398),(1179,9187491961439597633665),(1180,3440768),(1181,123708950970521),(1182,1108019114164265138),(1183,15101305032),(1184,2810167),(1185,252231818252910618),(1186,3449175),(1187,2810143),(1188,48383209504794),(1189,1085463728873414798),(1190,3088727),(1192,508960090113040416),(1193,66495384587232293868208160),(1194,1117015865104736310),(1195,135252212498582),(1196,1121529914053107933),(1197,9150593972441799458873),(1198,34456821090471479691403279),(1199,14315123807345938333762),(1200,136905506881689),(1201,106115422896282),(1203,1058448728581857446),(1204,1085473625686343855),(1205,1414190210337841178),(1206,1058449279075868826),(1207,136905506963634),(1208,4722884450159281504288),(1209,16510623951),(1210,3416411),(1212,864770297587572761),(1213,96218407903247),(1214,8302034753247350628509),(1215,463914747386134545),(1216,74962255901851660701016143),(1217,9150666026735557943323),(1218,1117024658647949328),(1219,1117015865105063990),(1220,1121531563520761913),(1221,108203325476538536287412239),(1222,262466865186225991416331452422),(1223,123158255501345),(1224,1040432130981437511),(1225,1040432130981970062),(1227,8486340029205837258813),(1228,8929061886975671803965),(1229,842269348726947979),(1231,13208413754460270542886),(1232,1080990368231456839),(1233,123155772080155),(1234,842269899086766219),(1235,932347939015483531),(1236,1117025214578606256),(1237,8590196750),(1238,136355549806721),(1239,103366643867818),(1240,837755298504130592),(1241,9076640358562769608851),(1242,132505715417264),(1243,3481969),(1244,190223229730842),(1245,1666395091227172914),(1246,1080987070167130256),(1248,3449203),(1249,470968576271451606302033225054781954015238),(1250,8634076139426088599690),(1251,1035941176878497856),(1252,1094477526137757853),(1253,999912930018443345),(1254,12550873242),(1255,132506252378321),(1257,3416435),(1259,8633913992245169733770),(1261,74055008486140484449968273),(1263,132506923581610),(1264,1058470169864003740),(1265,96216797241383),(1267,1058448728581857422),(1268,8264979077780931534899),(1270,134156593750236),(1271,16712130787),(1273,3481963),(1274,1933532),(1275,8486322025257252348046),(1276,11585073225236054728730),(1277,15101075609),(1278,1116998272919207993),(1279,8892330556458223648903),(1280,9150670554527931408584),(1281,14765490285),(1282,7315628093),(1283,1085497268072218825),(1284,1004403884255756423),(1285,1099011915849130171),(1286,134155184119995),(1288,74660061741312600339505294),(1290,136904164704409),(1291,9076883578784056991945),(1292,3449191),(1295,136904298930380),(1297,235852962398278),(1299,1058442130840731787),(1301,123709286916303),(1304,12953452704),(1305,611612505590990670080905756839),(1306,1013431976446238880),(1307,9150598492535645274264),(1309,1013431976714641568),(1311,119310837670022),(1312,247613398214211335395356065798),(1313,63227824439310),(1314,129205167063182),(1316,70375254458397),(1320,576527280542253112),(1321,576514084792107040),(1322,1504253408134668358),(1327,252231819058216974),(1330,1121528813870252208),(1331,106115221397657),(1333,50582501416992),(1334,8191291231258517962840),(1335,1121530463808970936),(1336,123709622419609),(1337,132502963167313),(1339,1558304301116940317),(1340,16443203754),(1341,105565800366107),(1342,157234122457117),(1343,1121530463808970968),(1344,85772108693537),(1345,129757137608891),(1348,129207784562893),(1351,73148203377913578566598734),(1352,9597616160),(1353,16712098018),(1354,12953518240),(1357,576504187979350030),(1359,252231819058216986),(1360,8590196762),(1361,136905506832567),(1362,70374046040081),(1364,8590655558),(1365,869298093920854161),(1366,8191286724913870004363),(1367,8590417952),(1368,70375657111631),(1369,14564352146),(1370,3514711),(1371,123708011675801),(1372,123708951240857),(1374,106113610784921),(1375,106115489800225),(1376,16712098014),(1378,12953321625),(1381,16711909533),(1382,1067476821644869837),(1383,157235464585223),(1384,544998783004655641),(1388,13208413754460270772294),(1390,8590606406),(1392,576493191252230170),(1394,8486322025257252274310),(1395,1035941176878358592),(1398,190221686227003),(1401,9076838540037728886919),(1404,1085463728604979342),(1412,2028448958170856148560897942634506),(1414,136903761952921),(1415,16711999710),(1417,8892344075504718160017),(1418,1013431975707648145),(1420,576496490189815840),(1421,1666430276136091730),(1425,4722911482202137485337),(1428,576496490458316832),(1430,50583038066714),(1431,62476312249936261170533370821792563266),(1435,8590196765),(1437,70376462450714),(1440,792729753094414482),(1441,28790423634),(1444,8302034753246746378385),(1446,188023401234511),(1451,157235464634385),(1453,15503966391),(1455,16309387452),(1456,1121502421899804825),(1458,1540287703315791951),(1459,16175161564),(1464,1094478076094660755),(1466,9187559541275551695048),(1467,500915750973232424705161973518060919259202),(1468,103366642786331),(1472,28723388481),(1474,932341891634348177),(1475,188024206712911),(1476,14832697501),(1477,135803042185383),(1478,896330855206393169521863557162),(1479,1558304300445851707),(1480,52896777140706607834300448),(1481,203417436708962),(1482,188022394576903),(1483,96768433021074),(1484,1085473623807074449),(1485,130306356682952),(1486,22952173656),(1487,28790644824),(1488,11409866894),(1489,869294794446397585),(1491,132506990485703),(1492,132506990485680),(1497,931043344366741608341088960596),(1498,1630361895557636173),(1499,1108012517094400166),(1500,106115422830746),(1501,136905708339416),(1502,12550750362),(1503,132506923507913),(1505,846779546028187787),(1508,235852962521167),(1509,9187586561773535764633),(1510,123160135016604),(1512,73753441181594520896553131),(1513,7969862735736417230984),(1516,22953009234),(1517,16376365243),(1518,16711909563),(1519,576524531696156754),(1520,16712040668),(1523,102816619405466),(1527,15089945614032249954338),(1528,13208413748962376736809),(1529,106115422896298),(1535,132506923507916),(1537,16443343048),(1538,188024206590022),(1540,50583038410822),(1541,1085489570551292105),(1543,136904164737240),(1545,136902151209136),(1546,103366643761299),(1547,157232310493198),(1548,134705007132872),(1549,96218677100583),(1550,190223229878298),(1552,1121520017173250208),(1555,11806767457876792705056),(1559,98416425255046),(1560,102816082509963),(1561,1040432681274695830),(1562,8670987639222433071242),(1565,11437499272096421175334),(1566,15839232179),(1567,8929305058264664907793),(1569,9187586566722344992934),(1570,68010268703105896915665053),(1572,126458401448070),(1576,129207784546474),(1578,15772115115),(1579,67707520608741791831752737),(1580,927843788289327131),(1582,12322934001327489499150),(1584,842269349062525062),(1585,6936818041062713081990),(1586,846779546095444138),(1588,1040455772025577638),(1591,12550873258),(1592,1008919579114192929),(1593,14832787602),(1595,824254950485975175),(1596,1085495068646342832),(1597,1504261104783188038),(1598,1504261104783187982),(1599,68010268631032906560807060),(1601,30226208005707572233650182),(1602,134156526633148),(1603,9003092075247473909931),(1604,1080970025991790752),(1605,8670987641421523443850),(1606,1058470170803527855),(1608,128657693171867),(1609,16108044473),(1610,1013431976714305625),(1611,9003105606939358675099),(1612,1040445325188653191),(1614,123709286916241),(1615,96768768532615),(1616,1040432681274704047),(1618,1121529913986039992),(1620,9187586568372216447160),(1621,16443203723),(1622,12987016787981905813536),(1623,13577348635934797389872),(1624,106115422945456),(1625,576519581544865806),(1627,8892344075504718643412),(1629,134156593750204),(1630,1558304301116940314),(1631,132505379938449),(1633,8191291231262544879761),(1634,1013423729169260689),(1635,436884901674221593),(1636,1116994972370542650),(1637,1116992773347287094),(1638,1558366974823063581),(1639,136355549880529),(1640,136354475475033),(1642,1089994265327452249),(1643,96768768655499),(1645,74962293209700666021634215),(1649,8634076139426289926282),(1650,157232109142041),(1652,6936818041062713122950),(1655,7969822190145430036616),(1656,9187397371002807853192),(1657,74961998034774437586477204),(1658,12953297049),(1659,1121528814205788361),(1660,19193372697),(1663,13208386729564038815782),(1664,128106460790951),(1665,12953518256),(1667,130305752514731),(1668,1053944579198673062),(1670,15235530935),(1671,96768767614991),(1675,549708249223177143685128798234),(1676,96768768565387),(1677,9150693078025170075814),(1679,8191291231260732743815),(1680,9150675058121249792105),(1684,1630361895557521450),(1685,1058449279075877039),(1687,130302598029450),(1688,62871780364736984255660168),(1689,74961665475418770590875673),(1691,1062978719843836079),(1692,9150666051479267631279),(1693,73148867559781619311984672),(1695,3689623566207903137802),(1698,113643749955257346237980728),(1700,932341341542989959),(1701,6936818042713054355603),(1703,1040434330609311894),(1704,18777373921608059924081185397051629602),(1705,188024609464345),(1707,1121531561172869304),(1708,7674777890850203615367),(1711,846779546565165203),(1712,13577871088677286715496),(1713,30225137936906066453610502),(1715,1040432681274720431),(1718,1396179110363332663),(1719,12550815898),(1721,70372703862798),(1724,16712081601),(1725,3039519),(1728,1008919573410086987),(1730,134156257861819),(1732,66498447197151379519078544),(1733,129758144512187),(1734,70730646787499311175688359),(1736,100953939941889616323723278),(1737,123155504037921),(1738,157234122432537),(1739,11806492703664571342873),(1743,1013431426757140633),(1744,1035911484024561697),(1745,544971292731113504),(1746,869298093920878737),(1749,1504258905759932430),(1750,511805949951477854229682835766944677109794),(1751,103366643630227),(1752,190229135458363),(1753,1058442681200550027),(1754,1914089222441812010),(1755,932341891634380939),(1757,70729798237268071574225031),(1758,14351864159359312551942),(1759,9187586568371209437337),(1760,53330676514872),(1761,1013428677307007121),(1764,1108019114163978386),(1766,1085473625686270112),(1768,1072108970798216939640472395808),(1769,136905506881729),(1770,75263934134590289566924945),(1772,132504104624303),(1775,1035927981665935530),(1776,8302034753247350784207),(1778,13726043988680449474610),(1779,1802419),(1783,14765490361),(1784,13872496542763753201720),(1785,247607957310013677435053367302),(1786,136902151209120),(1787,9187491980683266064544),(1789,61479228978963046655695379598277935138),(1790,136905507037415),(1792,1013430876330533009),(1796,134156258082877),(1798,136905305702579),(1799,1085497268072161425),(1800,113652751997893262736949304),(1801,936862535235256395),(1802,576519582752784426),(1803,4722884455657577725994),(1804,135252615291046),(1808,7969817686545802666120),(1811,2801731),(1812,3288653839),(1813,936862535503691847),(1814,8670987631525918793884),(1817,188029843955800),(1822,1004405533522993302),(1824,70370891898894),(1825,75264709041975267423395994),(1826,927825094242934862),(1827,10470252679),(1829,12483518599),(1830,102266795638811),(1832,67404551261561588951695506),(1833,8670879544034477555811),(1834,102814874558598),(1837,1612345298024783910),(1840,1666395090622832695),(1841,72539681625894416395108392),(1844,1558304301452484637),(1845,190222692925451),(1846,837755299107913761),(1847,1288061931168702478),(1849,123155772473377),(1850,134156526633153),(1853,132504104591520),(1854,133606770819260),(1860,136351925075995),(1863,1053947873035296801),(1864,21270102386405180730532719012201644064),(1867,972865490711134344),(1868,837753100084912186),(1870,1099011915513651410),(1874,1585329197751664657),(1875,5030631860934739883213973156462736),(1881,8302034746649475285145),(1882,12322934004626023915534),(1884,842273747645841542),(1885,1008908579233275962),(1886,70372703862813),(1887,6936818041062511763590),(1890,16174817440),(1891,12322934004627232382990),(1892,927843786410278944),(1898,10805575706),(1899,1085496717913587888),(1901,190221686292539),(1902,50583038287904),(1903,1053965470992777249),(1905,136902150979741),(1906,105563586494497),(1907,85772108046369),(1909,8302034751047320739985),(1910,1396182411850997801),(1911,9187491980683265974429),(1912,927847086018904097),(1916,132506923376816),(1918,1117024662808698958),(1921,1117024664419311718),(1923,8265010643115799937057),(1927,133603280773274),(1930,1288072928499548177),(1933,1008906376451637281),(1934,9150670557278186832060),(1946,19260915782),(1947,396355251793436686),(1950,157242646298656),(1951,136902151200944),(1952,136905305702588),(1955,12987084341975443939360),(1957,10201784459),(1958,133048558166049),(1960,8590147598),(1963,1089994270092181593),(1968,74355837817346210112127114),(1969,71032878246906568029356166),(1970,614089896642395531977132933272),(1971,1040455772025577647),(1972,8670987631525918793867),(1973,45084674572302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4644b688b11085 0x3428e46b782c6 0x217c47486830936 0x2152006c831090a) (w 0x187455c87b708aa 0x1586242856088ab 0xff43db808f14d9 0x21e423a856107ba)) (q (w 0x2254322848508aa 0x254222ac81b161e 0x2a943db456188ea 0x21b42b088790c3a) (w 0x2254322848508aa 0x2d6c4184455961e 0x192222ac89108aa 0x21e426182bf08d6))) (q (q (w 0x1dec708859b09be 0x89c4cc87b717de 0x200c14f8309078a 0x1b54242881b10fe) (w 0xf16322866d0efe 0x20c414d847d0019 0x18fc1e28855001e 0x225422a87d30c8a)) (q (w 0x32221e2c891161e 0x11560f68c8d10ba 0x17b4159876d1a75 0x225450f8df50346) (w 0x224448d864510f2 0x12140948aa1090a 0x137e28685730b12 0x21fc40182fb1b59)))) (q (q (q (w 0xe761ce88ec8ac3 0xc242cf85a5053a 0x21fc40182dd0ac2 0x34ac6b08d368ac3) (w 0x206c2a085611086 0x1ada2b0c2db0abe 0x206c02e863f11d2 0x9da2b9c2db090a)) (q (w 0x18fc24d8aa1057a 0x1ade618881a8d07 0x1c9e48d848507f1 0x1db6001800701f1) (w 0x9fc42a8c2705a1 0x19b436a876d001e 0x36dc048821d0436 0x206c0f5891b090a))) (q (q (w 0x281418347278e4e 0x1ab465683eb0b46 0x252c4d28891043a 0x1b54391875f00f6) (w 0x2a9433689ab0f6e 0x246c242872710da 0x2152393c81b03d6 0xb6c172876d860e)) (q (w 0x8740138c2f05a2 0x46403d82170436 0x19b455089ab0daa 0x1fb2472c91b1036) (w 0x242617788ed823a 0x240658aa119d2 0x1214393891b1036 0x32b41178890921b))))) (q (q (q (q (w 0xf7468f886d07da 0x1c8c242881b0dce 0x31ea494c91b0cda 0x257c28283e5066e) (w 0x21b432987331c2a 0x12c440484af0942 0x217c40189c50246 0x23dc495888d10fe)) (q (w 0x26ac494804b1236 0xa40108c9f1542 0x246c40d890d0016 0x121439388e503be) (w 0x9c01088ee866f 0x30bc065844687cb 0xcdc282c3e50012 0x206a19bc81b0e4e))) (q (q (w 0x1ade35b85058a0a 0x23bc286852f0c85 0x141435b805f0d9e 0x2ab443645059036) (w 0x1741428b8b154a 0x240c11686430f6e 0x17c10d8067090a 0xa1640d8d1903d6)) (q (w 0x17405d851501e1 0x121414288911542 0x464003833710f2 0x1edc5ab886c8177) (w 0x206c0f589a51b6e 0x9fc13d883081e3 0x2152142c1b70476 0xb4416d82e5115a)))) (q (q (q (w 0x26ac03d821b050a 0x19a424d80f1043a 0x206c0f588f70c7e 0xa145dc805c850b) (w 0x121440d81eb0176 0xa164b1805c8177 0x23dc334890902c5 0xa1440d8ce9090a)) (q (w 0x2ec61780090196 0x59c4ae81628177 0x16541d7428590be 0x206c3db86ad0346) (w 0x103c45143af85f2 0x2d5c43683bd1a92 0x9c40d88f70cd2 0x6c01083af090a))) (q (q (w 0xcdc43c80bb0006 0x3d0419a88908037 0xba440d8c9f045a 0x6e28280bb0036) (w 0x32143e983b11129 0x20c413082951b46 0x2c6416d82d50506 0x327c321821d115a)) (q (w 0x2a8408c88551036 0x141405d801b00ba 0x4644e6401b890a 0xa0e02e80bb9542) (w 0xcd610e822d0ed9 0x13ea19bc2b504dd 0x206a1d7c4cb0e72 0x3be40e54335866a)))))) (q (q (q (q (q (w 0x17b407283368397 0xa5c14a88950fa6 0xec626485b2866f 0x173443645059752) (w 0xa443948d088a2b 0x206c11689691dae 0x3c418891b10f2 0x17415c82f300ba)) (q (w 0xdac43c46b79542 0x225414f87d30c3a 0x20c46b388a7110e 0x2c6411d8291066e) (w 0x1b1416d899915c2 0x206c43f885f0472 0x87435b88910572 0x1df219bc85500ba))) (q (q (w 0x1d4a1b5c2f30336 0x2254322829b0d06 0x224400788310bda 0xcdc4fd87d30d6e) (w 0x1a0e35b83371cea 0x1b9444a854b0369 0xd842bd896b17c2 0x12b422185a50b46)) (q (w 0x1b9c3af83a10cd6 0xff4336863f11a6 0x200c34188791236 0x1adc448887f10be) (w 0xcdc17c86ad043a 0x87438343619036 0x1adc44883fd1236 0x27d42bd82f90d5a)))) (q (q (q (w 0x16922a5c81b066e 0x12b40a746839a42 0x224443c891b0a96 0xcdc17c86ad0d6e) (w 0x1c843e9414f9036 0xbc35b83c513f6 0x53c1b587ed06c2 0x12b4535454b866e)) (q (w 0x17b426f863906f6 0xbc1798645112a 0x19a46ca44df9122 0x1fb42a584df11ee) (w 0x53c4fd836b0fa6 0x53e35b833706c2 0xb1419bc2db1825 0x1f4c6ca868d0d8e))) (q (q (w 0x22540cd81a10fda 0x246c322879310f2 0x1adc4488aa100ba 0xcdc02e4361829e) (w 0x19a436388f7058a 0xd443e942c58d1a 0x21e415b819b066f 0x17448d83150632)) (q (w 0xb1416d814f1542 0x27ec19b4351829e 0x17448d887906e6 0x53c16283510ea6) (w 0x163c3c38774858b 0x17d46a28894866f 0x206c6a78f61110e 0x206c4d781eb04ce))))) (q (q (q (q (w 0x32142ec8939117a 0xa1413b43518b1e 0x6c1a888310c3e 0xcdc3f6899905be) (w 0x89c33286690f6e 0x15cc58c893911ee 0xb6c32682f9005e 0x21e47ab84da850b)) (q (w 0xd462198548866f 0xbc43c891b1541 0x3d3448d8a9086d7 0x210a26dc02f10f2) (w 0x3d341b584df8252 0x8ec48f802f10f2 0x8640db811904f6 0x136c49c86651036))) (q (q (w 0x21e448d8f4d06d6 0x2f9c26f44db805e 0xdac08c84db1062 0x23b401788791e9a) (w 0xbc43c8f4d06d6 0x8640db875c89b7 0x26ac03d804b00fa 0x24e4332881b10be)) (q (w 0xa4458c885489bf 0x1eac32086291796 0x1d7c10e85a50a7e 0x3d34469846b0cda) (w 0x152601788791236 0x76c01b84010ce1 0x284025807d06c6 0x3940ad806d013a)))) (q (q (q (w 0x4ec42a87ed1632 0xcd411687b705b6 0x12b42a48891045e 0x217c40188d30dce) (w 0x3d341b581191036 0x19e436a821d01f6 0x21e448d84db0cda 0x1f43304037805e)) (q (w 0x48c093870502ce 0x217c40187b707e6 0x21e47a6836b10fe 0x134419b406d805e) (w 0x246c33687231e9a 0x1f601b802f10f2 0x2154356822d187d 0xd7c42140a19036))) (q (q (w 0x22b409d87ed0252 0x1f452984ad0142 0x246c26d821d006e 0x21e47a6836b0232) (w 0x28240794037805e 0x564071825f0516 0x331c0d582911062 0x246c32082f91632)) (q (w 0x234a03ec7d310f2 0x246c7a680a119aa 0x294a071c02f10f2 0x19a47a686e700da) (w 0xbc43c891b11ee 0x4ec03e87ec80db 0x22b416d806d095a 0x46448d809901c6))))))) (q (q (q (q (q (q (w 0xbc43c8f4d06d6 0x1c42036c21d006e 0x225419b807d895a 0x22b458c82db053e) (w 0x19b4391806d0d5a 0x3d3448d881b043a 0xdc3e9802f10f2 0x12b4324403789b6)) (q (w 0x2662da889080db 0x38e10b83d10af1 0x198209dc25b0081 0x31f404080830f7e) (w 0x31ec0a189111246 0x27120a1c9111246 0x338a0acc3db00d2 0x56e1a7865500d2))) (q (q (w 0x18a441882910c3d 0x22540ad85f30386 0x56411b802b08ea 0x163c2358219036e) (w 0x12c4446814310da 0x246c46986e70886 0x217c43f8037090a 0x23c10b881b1006)) (q (w 0x200c446814310da 0x110c40d887f10be 0x246c46986e70962 0xd820a1c037090a) (w 0x279c0ef88430252 0xdc242808f042e 0x65c51841db9036 0x210c09487530ae6)))) (q (q (q (w 0xdc40d81df03da 0x5942508c5c832f 0x21b40cb821700f6 0x248c40d814303b6) (w 0x1fb447b86691222 0xdc24286e70966 0xbbc69541439236 0x85c03d8d72832f)) (q (w 0x246c01b84851036 0x1fc1b0886c83b7 0x76c0ef8d730252 0x1fb440d81971086) (w 0xdc24286e70966 0x121455741979236 0x246c11bc03703b7 0x21546498cb08517))) (q (q (w 0xa2c42182ef1186 0x121437384b30fda 0x1edc0cb891b006e 0x190a0a1c58f0286) (w 0x1eac4694197806e 0xa2e01b84851236 0x1eaa19bc07b0a39 0x184c321435f8be6)) (q (w 0x11d444a85b113da 0x121437384ad11a6 0x50c448891b006e 0xd7c384888686c3) (w 0x11ac1458321032e 0x246c01b848511a6 0xd8444681431122 0x168c2bd8be08287))))) (q (q (q (q (w 0x1d7c40d822d1122 0x246c37384ad0cda 0x50c10e8037090a 0xb6c03e435f8516) (w 0xa2c1af8855115a 0x12143738143043a 0x16e203ec91b006e 0x20c4619809b0382)) (q (w 0x206c5ee88951b46 0x121448d8b190522 0x12b40a1c0370036 0x246c01b848514a6) (w 0xa2c55788428517 0xa2e01b84851236 0xa2c23a830d1129 0xdc186435f806e))) (q (q (w 0x22441d0870486c3 0x2254331869b0642 0xd7c4188da30526 0x217c401884305ba) (w 0x2c64456866d10fe 0x11ac01b84851236 0x338c28a435f8516 0x1ec08c896d111a)) (q (w 0x7f4104851d02c6 0x50c5e182e31712 0x206c43f88030272 0x22b416d88f70cd2) (w 0x2c64149835f0572 0x20c401b84851236 0xfc419088908287 0xb84331870507be)))) (q (q (q (w 0xa4c44a81430fda 0x217c40188311b46 0x2c64456807d10fe 0xa2c23584851236) (w 0xd843d54143806e 0x221a0a1c28b0286 0x6dc1998533133e 0x1edc0478b8507b2)) (q (w 0x206c1f583fd10da 0x377a145c3dd006e 0x8e10880230136 0xf640ef868910d9) (w 0x221c2928023042e 0xdc40d85290d66 0x16cc2bd891113e6 0xa2c44885b50a7e))) (q (q (w 0x246c49c8a19112a 0x2a3a011c07d07ba 0xf7401b8333076e 0x2d6c40742e186f6) (w 0xb84292835f910e 0x8c10a81df0ace 0x27cc45e80371036 0x22342d9857b1222)) (q (w 0x22442da853f0e6a 0x24e450c88950516 0x87403e83dd1236 0xd7a011c1970286) (w 0x11fc46c435f806e 0xc14466820306b6 0xfb21b1c66d0daa 0x20c404d83a50116)))))) (q (q (q (q (q (w 0xd8c14f82970fa6 0x159c1c9835f0a32 0x342410a821903be 0x14fc01181b7039e) (w 0x1cd42da857b111a 0x65c14588910b66 0x21fc42f8803112a 0x22f401b84851036)) (q (w 0x24444f989391432 0x87403e83dd1236 0x22a43db40238286 0x206c1f583fd10da) (w 0x1472145c3dd006e 0x159c17085251c52 0x22344438ddf03be 0x16cc39a8a650af6))) (q (q (w 0x24e450c80371036 0x23dc334891113e6 0xd8403e83dd1236 0x14943c442e1843a) (w 0xccc0478219036e 0xff4145886d0f6e 0x206c170889107d6 0x246c49c8a19006e)) (q (w 0x262170c21d00fa 0x8c170853f0b36 0x50c10e807d07ba 0x8645c586428047) (w 0xa2c43687b7011e 0x35e444883eb07fa 0x1f405080371036 0x2660118855001e)))) (q (q (q (w 0xa443e984871199 0x206c17983150d9a 0x14fc04c88951236 0x8c42a80a10b6a) (w 0xfac448807d07ba 0x2aa20a1c07d10da 0x23c1ec833308ea 0xf7448d80371036)) (q (w 0x50c03e8099112a 0x86468083d88133 0x22442da83370517 0x50c04c87b707fa) (w 0x8c42a80a1001e 0x23dc334807d07ba 0x8e48d80371036 0x8e203ec1cb0e69))) (q (q (w 0xa2c2da409985ca 0x335c0e180f88143 0x22520a1cc99000e 0x71436841cb961e) (w 0xb8601b8b0e8517 0x225432281db1085 0x76e01b889105c2 0x30543cd82e910a9)) (q (w 0x2ab403d821d0012 0x14bc29688ef12ce 0x190c0f68485191a 0x3052170c0371036) (w 0xb841c5800905da 0x76c1e281ed0aee 0x76a170c81b006e 0xe346f3433785da))))) (q (q (q (q (w 0xcdc4b682d300ce 0xb840ed881b03da 0x24261811480cf 0xb4c60a805f1bce) (w 0x21e440d81ed12da 0x14bc47782ed0046 0x206c3218067191a 0x2a7a033c1db006e)) (q (w 0x46411d8855052e 0x34ac4b682d3045a 0x206c0f68037090a 0x2d6c44a883105da) (w 0x76e0338037161e 0x1ada170c1b704f1 0xdc24280670252 0x8da033c1db1086))) (q (q (w 0x23e20edc2f900ba 0x1745508b29057a 0x17ac6d1423785f2 0x1214418851d052e) (w 0x18fc24d88e9006e 0xea219bc2f900ba 0x37521afc5fb0386 0x2414a87d301be)) (q (w 0x1edc0db81c50c3e 0x225407884df0432 0x147419b816300f6 0x23a41af88310506) (w 0x76c421801b0c7e 0x8c43c8037090a 0x37e17c805d1036 0x46408d89cd1085)))) (q (q (q (w 0x3c41b987ec81e3 0x6dc68182911286 0x8c43c8037090a 0x37c42a800f1062) (w 0x1ad435281be81e3 0x1edc12380150066 0x68c06284670202 0x1f4c51883a308fa)) (q (w 0xacc15882b9112a 0x19c28c848503f2 0x335c10a802310f2 0x9dc13c89450cfe) (w 0x147434786651062 0x3c078821900f6 0x37c42a8d03006e 0x215468182911036))) (q (q (w 0xa6c0e5403381be 0xdc1798ab70fa6 0x3c418802310f2 0x3c649b889481bf) (w 0x46c29e846b0e9d 0x225442185f3031e 0x26ac11d864517e6 0x1ec106820f14be)) (q (w 0x22442878037090a 0x37c033881b045a 0xcc188800f1062 0x8c43c819b0fda) (w 0x53c4f189428203 0x206c01b84850236 0x3c41880df0066 0x8c43c819b0fda)))))))) (q (q (q (q (q (q (q (w 0x191407841018202 0x3c601188791036 0xc3c0808843048a 0x8b44488037090a) (w 0x20c406f881b0066 0xb8429c4101801e 0x2aa431f83330936 0x225401a847d0c8a)) (q (w 0x2adc18b87d30566 0x143c01b810105e6 0x3c418802310f2 0xcc40d822d1122) (w 0x3ca01ac0df00ce 0x6c0668999032a 0xa246348c330772 0x8c43c85fb0386))) (q (q (w 0xa44456850f1036 0x121442a80671632 0x174019821d006e 0xcdc0e5401b806a) (w 0xd442a80370036 0x103c62188be8037 0x33434c8d1a819b 0x6c0118879006e)) (q (w 0x143c0e185fb176e 0x2c62066c81b00ce 0xdc242834d0a4e 0x215402e8033043a) (w 0x70c63485fb006a 0x19e40d80670a1e 0x8c43c893b0199 0x3062033c0670036)))) (q (q (q (w 0x13ec27b8a351aae 0x1f4c2f98dbf0926 0xcdc1488295112a 0x6c03388311632) (w 0x87401a805d10aa 0x21e401b84850066 0x24fc43c401b8046 0xb6c31d80338046)) (q (w 0x121417c805d115a 0xbcc2644035806e 0x874369803510aa 0x2a8408d84de80cf) (w 0x8d2066c037090a 0x37e3f68037090a 0x163432282331129 0x28ac20784031122))) (q (q (w 0x1edc06680df10da 0x21e40cd81a30fda 0x19c1ee888d0046 0x37e558886c819b) (w 0x19e03380cd1461 0x11ac00d840f0a89 0xdc011887909ee 0x34844fe88cc819b)) (q (w 0x21e4244848b112a 0x11ac02e801b0046 0x1edc11380348203 0xcc464e83ad029f) (w 0x13dc06688910202 0x8c43c8037127e 0x23dc55a885504e2 0x53a066c06700ba))))) (q (q (q (q (w 0xdc1988c9d159a 0xd2080c02310f2 0xcbc3db82270b1a 0x33427988910202) (w 0x19c42a802310f2 0x210c16d8b78806b 0xa546ca8d9711f2 0x67c3f687d319ca)) (q (w 0x1b5401188790332 0x40631f88e90cda 0xdc2428aa510d9 0x4043db8035081e) (w 0x19c02e8855019a 0x1f4a01ac02310f2 0x368c14a88950926 0x21e401b84851632))) (q (q (w 0x19e17c805d0046 0x159c1bd80e901bd 0x16cc6ef857b03be 0x13d42358067043a) (w 0x17448889f30066 0x6c443803705f2 0x206c01a888d04e2 0x156a066c02310f2)) (q (w 0x8c43c801b0bc2 0x33442a822d0b6a 0x13d2066c0351036 0x21e401b80df927e) (w 0x2cda080c0350046 0x270a0a7c037090a 0xdec4ba83390682 0x3a43468949058a)))) (q (q (q (w 0xe444218f3d023a 0x225450f80f11a76 0x66c3f6814f0c8a 0x121443f88030346) (w 0x2244446801b110e 0x13e4080846b019a 0x8c43c80350066 0xa5444f40e9806e)) (q (w 0x67c3e98ce502ce 0x89c3c387b70fda 0x19c36a867d11d2 0x17442a866d0c7e) (w 0x11ac01984f901d2 0x21fc42f88030202 0x8c43c8037090a 0xd60668891006a))) (q (q (w 0xa54066c2851651 0xdc242860d0fa6 0x3a601a802310f2 0x1fb2078c4c30ea9) (w 0x1f4c07881018eca 0x1edc1138b19052a 0x21e401b848501d2 0x18fc47480350046)) (q (w 0xdc242876481d3 0x72e2fe8642829f 0x18fc474814f0fd9 0x365c235800c829f) (w 0x130c3e984f5052a 0x9c401b814f0bae 0x273c33686d50c7e 0xd419680e91122)))))) (q (q (q (q (q (w 0x3aca006c02310f2 0x1cbc44340e98342 0x23dc495888d0036 0xd4204886d07ba) (w 0x1fb20edc02310f2 0x3a43e984c319f2 0xdc01188790656 0x13e40cd814e8467)) (q (w 0x21e4006885503b6 0x76c11980370046 0x18fc474800d10aa 0x5c380400d806a) (w 0xf4c450833300f6 0x21b41bd838506fe 0x2cb44ba8a770952 0x33e408e868d0d1e))) (q (q (w 0x21fc40181a30f6e 0x8c43c8037090a 0x5e1a9801b110e 0x1914448822d1369) (w 0x206c27d8c21112a 0x8c43c805d006e 0xd9c3c08544829f 0x1a3c27a894508d6)) (q (w 0x6c00b8cf9095a 0x1f4c0cd87ed111a 0x8c43c832b01d2 0x5e02e814f006e) (w 0x102400d84851a75 0xd400b841b083a 0x8c43c800d006e 0xdc242897e801b)))) (q (q (q (w 0x21b41ee801b110e 0x21e420e87b70812 0x1cac3db40178046 0x1f4a01ac037090a) (w 0x15cc01a860d086a 0x206c22a805d10aa 0x6c2868037090a 0x8c43c800d1122)) (q (w 0x1fb408d8346829f 0xdc30681990fa6 0x15cc01a802310f2 0x224401b805d10aa) (w 0xd60a78843001a 0x76e01b84851541 0x77c2568db10af1 0x225450f82c509ea))) (q (q (w 0x1a344ba81db0c8a 0x1f4c3f68d950236 0x210c01a81a10336 0xdc2428891029e) (w 0x6c286802310f2 0xd600b832b001a 0xda465b83d90b31 0x277c4878bbf041a)) (q (w 0xd40a7c32d0e6a 0x14340118879006e 0x5c40d800d0036 0x8b40338854806b) (w 0xdc49389b5043a 0xd440d802310f2 0xa5c2b08b2880cf 0x19b436a875f0efe))))) (q (q (q (q (w 0x221c242805d10aa 0x143400680671122 0xd46fb88950036 0x8c43c832b002e) (w 0xa6c44b41db806e 0x13ec3e9846b0467 0x37dc44a81db01d2 0x5c01a80671122)) (q (w 0x8c43c80370656 0x72a00bc01b110e 0x17fc00d8271006e 0x12140ca8100806b) (w 0x19e0118879006e 0x21e401b803309ed 0x1f4c24980670046 0x5c0118879052a))) (q (q (w 0x23a442a8035112a 0x2ca2019c05d0c7e 0x17442a80330ae6 0x360068037090a) (w 0x8c43c893f0f1d 0x3401a8895002e 0x53c2fa88ca801b 0x5e28686430b0a)) (q (w 0x16bc2fa81351195 0x139c00b8643081e 0xdc0118879081e 0x34418801b1036) (w 0x29c438a87d28067 0x21e401b848508d6 0x20c400788550046 0x26bc4cc4035801a)))) (q (q (q (w 0xda463c83350e82 0x12ec31984c30f02 0x225401a84f5127e 0xcc2c586430bea) (w 0x139c00b866d0daa 0x6c01b8485081e 0x21e4007885500ba 0x34418881b0046)) (q (w 0x85c2b7858c802f 0x89c3db808f198a 0x17d444a8caf043a 0x21e442a84bf12e6) (w 0x19b43af881b0046 0x6c44380171122 0x34418800f00ba 0x3dc3e940338af6))) (q (q (w 0x21e450f8a71112a 0x215400d88870046 0x11ac0068831001e 0x19c1d3818880cf) (w 0x21e401b803309ea 0x6c00b88910046 0xb0a033c9f50067 0x266408f8141017e)) (q (w 0xdc242887f1086 0x17431f866b10aa 0x1fb40068831001e 0x3de0ad821a817f) (w 0xdc242807b182d 0x3dc64881f08203 0x95c1eb83d902b6 0x65c05f81011a6e))))))) (q (q (q (q (q (q (w 0x12b426187ed061a 0x143401b803300ce 0x23a440d802310f2 0x3c02e801b0c7e) (w 0x1ac2019c00d1062 0x1edc11386830bea 0x1d7c01983dd0822 0x21e400b88910cda)) (q (w 0x215402e801b0046 0x5e0068831001e 0xce14f847d0c91 0x21b4007805d0df1) (w 0xf7400d8887002e 0x10843db800d1062 0x36aa033c02310f2 0x24ac50c86831316))) (q (q (w 0x19b447b89390ebe 0xcec44a80671122 0x1741ee81970bea 0x21b40068831001e) (w 0x19e00d8887002e 0x21e401b84850199 0x3c42a805d0046 0x1f4a05fc00d1062)) (q (w 0x150414f80590c3a 0x6c443802310f2 0x34418800f10aa 0x1662c7801710da) (w 0xdc006830d1061 0x1d7c05f8059112a 0x20c4007805d0cda 0xcac50040cd801a)))) (q (q (q (w 0xddc53b888c81ef 0x6c00b886d0a1a 0x130c3f684ad0e2e 0x63a00bc02310f2) (w 0xa4402c88950bea 0x13d400b8891017e 0x19c0118879006e 0x174336875f11ee)) (q (w 0x5e0068831001e 0x16bc19a861b1c11 0x121450f858b0b66 0x19c0118879006e) (w 0x3c02e866d0daa 0x224400b800d1062 0x3dc01a4059819a 0x1743368067112a))) (q (q (w 0x6c0068831001e 0x360668891002e 0x3461084ef00b1 0x8c43c8037002e) (w 0x31bc6b3400d80ce 0x3d2a00bc1ed0492 0x246b38041054e 0x1e5c09488fe8037)) (q (w 0x99c42b85d308fa 0x33c07687c50552 0x17ec4c9807b0036 0x359c0078017106a) (w 0x12d4458401b8082 0x1c3456888e9095a 0x1f1423e87970252 0x386442b8e9d001a))))) (q (q (q (q (w 0x3b406382a904ce 0x7bc00480cf0196 0x20d40e185fb0036 0x359c020800f002e) (w 0x215c23e88cc8037 0x14ec3e2853f0552 0xa4400d802901de 0x3c02e80411ace)) (q (w 0x233200dc1c30bf6 0x1fc270402380ba 0xd6007822f0f52 0x167c16082090cb5) (w 0x2b843af866b1b7a 0xd4429866d0c7e 0x77c29f80230542 0x31dc424821d0a76))) (q (q (w 0x16040058c9f0052 0x1fdc02e89570012 0x70c2fd884d108e 0x5c00d823b106a) (w 0x92c00d4023801e 0x255c7a58022806b 0x3ec0e185fb006a 0x1f644e985028047)) (q (w 0x31dc0ef8ae1118a 0x24cc1f180090016 0x8c42b803512ae 0x146442387f700ba) (w 0x20d42af81c30bf6 0x5c006801b0476 0x24c442b4017801e 0x70c00b846b08fa)))) (q (q (q (w 0xd44054017801e 0x32ec1f14023801e 0x8c130800904ba 0x1f14355801b0386) (w 0x17ec007880b002e 0x5c126801a802f 0x342200bc00f1016 0x202c00b81c3041a)) (q (w 0x11ac498401b801e 0x3d9c199805d1552 0x202c0e180170a1e 0x11d44a44023801e) (w 0x132c42589050252 0x5d45ab403587ae 0x16b401a834c806f 0x8c42b8d1b045e))) (q (q (w 0x8644eb800300d2 0x70c2fd88350036 0x143c7b383331226 0x924007880b002e) (w 0x2470c8ebe8037 0x23a401b402383d6 0xd43e288490c7e 0x16b403082a70f52)) (q (w 0x7e466b8069045e 0x244c02e88571a36 0x359c0148023106a 0x3d9c199801b0082) (w 0x202c0e180170a1e 0x25e2011c00f0bf6 0x359a01ac9ab011e 0x3c405801b0552)))))) (q (q (q (q (q (w 0x2441a6401b8046 0x143c2fd80251326 0x202c0e1801b002e 0x11f479b4023801e) (w 0x8c00480ed0f8a 0x215c68d822f0f52 0x70c10a8f670666 0x5c28780250bf6)) (q (w 0x202c00d899300f6 0xd43e24023801e 0x3c02e80ed069a 0xd603d81c30bf6) (w 0x21243d487130615 0xd40048091010e 0x9c401185ff122a 0x244c29f851900ba))) (q (q (w 0x143c0128f670666 0x8744c9807b002e 0x202c0e1801b042a 0x4ec6194017801e) (w 0x5e007880b002e 0x359a00dc99108cd 0x2ad400d4023849a 0x215c23e88f7119a)) (q (w 0xa4415382a90f8a 0x202c02e824d1ace 0x79200dc017001e 0x130c27b4025881e) (w 0xde0b58ee5006b 0xefa020c36d0019 0x11a423984d51906 0x2ad4495833b1562)))) (q (q (q (w 0x12c44af405991ee 0x5fc3e44061895e 0x1f546bc87d080cf 0x1f5205fc6470c96) (w 0x1f443228c89126e 0x31e05f87c9045a 0x3362fe86af0ce9 0x1f5432287d10c86)) (q (w 0xbc06383151e7e 0xba400780bf0f92 0xba405d8314817f 0x133c0d340bb817e) (w 0x1d6433b821a818f 0x1f2401784550c86 0xb4c5068147018e 0xba44b681ed0de2))) (q (q (w 0x31e1168c890456 0x32240b580bf1541 0x321413082d50232 0x2fe174822d018e) (w 0x2ea022c0451a61 0xba405f831902d6 0xc5413385c68177 0x2fe1748c65059e)) (q (w 0x31e2c6832b1ec9 0x2fe17480bf1e1d 0x4063d2807f1049 0x4d63dc807f10dd) (w 0x8b41c385e7190d 0x109a05fc2e9017e 0x14c41ea8973179a 0x7b4492820f0cee))))) (q (q (q (q (w 0xbc266413b8a1a 0x289c33b81418c86 0x7b4169896d00be 0x454004414f85d2) (w 0x11542b5813b029e 0x7b40a382d3182a 0x2834642858912da 0x8ac05f82e91b0a)) (q (w 0x2a8209dc22d1912 0x32240b5814f935a 0x98416a81190bda 0x56e09d822d05d2) (w 0x223c43781350079 0x1fc521403d88fa 0x3455089851dfa 0x2ec54184ad007a))) (q (q (w 0x133c01781a1018e 0x5ac11580bf02b6 0x17bc378822d1912 0x98416a81190bda) (w 0x53a01ec2e90276 0x46401e88a3005e 0x17b416a820d0416 0x5ac09d826114f2)) (q (w 0xf6174822d1912 0x69c72387030089 0x5740a38bcd1a5e 0xc541588319139a) (w 0x324c0f586d905d2 0xf418a8c6f03da 0x3344b9404585d2 0x31bc0f68c93008a)))) (q (q (q (w 0xf418a800f1e7e 0x2832022c2e9017e 0x251c2cb40c78d5e 0x34cc668864702c6) (w 0x31c0b5800d1542 0x99c08c8a0d095a 0xac405d8319139a 0x3cfc63781ed1926)) (q (w 0xba405f803d062a 0x2ec2fe81408177 0x3c01e8f3f008a 0x11604a803d817e) (w 0x2ee417864b104d 0x2fe3dc817d10f5 0x1bfa063c5f30a6d 0x192c2dd40cd805e))) (q (q (w 0x506022805c8277 0x3c41786451065 0x1cf4006414f80ba 0x4ee09d887482b7) (w 0x63e195858b0761 0x65e41c86471089 0x138a0d3c40f07ad 0x72e2ad832d06d2)) (q (w 0x76e420864b1071 0x36520f8c5e71ce9 0x145c28885c11af6 0x12b476e420b847a) (w 0x19143e8420f8606 0x9162148b42846b 0x83a11ac2350fa9 0x22c434681290862))))))))) (q (q (q (q (q (q (q (q (w 0x91e6fe8ca4841f 0x2544d6822d0a09 0x1b7c006424b80ba 0x11466888e3032e) (w 0x113402e800f130e 0x8b4148807d0662 0x25a41338dd90b16 0x26b404a805d0d9a)) (q (w 0x29ac0cb424b8496 0x2f341c081471ade 0x1f409d831902d6 0x25402e8dd9045a) (w 0x102c13584ad135a 0x8b412585510b6a 0x18e44d6809500ba 0x25402e896904ce))) (q (q (w 0x3634684413b935a 0x51e02e8095001e 0x8b403e813b007a 0x4ee4d6809500ba) (w 0x65e02e8def0629 0x5046848529028d 0xbc03e85b50c86 0x17404a831909e2)) (q (w 0x2d7a0a3c13b032e 0x7e4125c26717a2 0x2cb42148cd7042a 0x4744a181b7095a) (w 0x8f4006823b02d6 0x1a3c332827707d2 0x66c1ae819719f2 0x68411a83150522)))) (q (q (q (w 0x4ec02e80950632 0x25401e8147029e 0x604107414780ba 0x6440f8835d001a) (w 0x8d41158985029e 0x8b40a083e913f6 0xbc02e8095028e 0x36c1fd41918276)) (q (w 0x15ec28d80490b42 0x6d42ba8dfb035e 0x77c0fe84ff03a2 0x17042e1827b04ee) (w 0x19944db82c713f2 0x224c34286c713a6 0x1a3c3488861100a 0x260c6ca878d0d1a))) (q (q (w 0x66c11e835d0416 0x179c18b800d02d6 0x53c10e85d904ce 0x27ec11a822b130a) (w 0x8b40a083e90276 0x157c02e8095028e 0x6e40d740498322 0x9ec44081fd00aa)) (q (w 0x1b1c3c682c70586 0x365434786650d1a 0x25c1da898c80ab 0x74c10d839900de) (w 0x15b409f8005000e 0x175406c80eb09fe 0x1540d8823b04de 0x155c7818a330866))))) (q (q (q (q (w 0x2864107800d0e7a 0x1a3434784290d0a 0x13c46ca8edd14d6 0x53c007831109de) (w 0x18dc2af802f0c86 0x64449f84bb095a 0x26144fd82350302 0x130c1ae811f0456)) (q (w 0x1240a083e90c72 0x2540a3822d0276 0x3ad4731405580ba 0x1be1cc8071131a) (w 0x260402b83f51319 0x15e4c2806f013a 0xe0c0048d491df9 0x35c03d8057008e))) (q (q (w 0x86c0dc81bb0856 0x1cf41258f0301ea 0x83c13b800d018a 0x6b4332867b1246) (w 0x1a3c3488429036e 0x3b7453581331286 0x874267800f1b2a 0x12b42af802f029e)) (q (w 0x6040c8893f06a6 0x8ac4c289fb046a 0x18e4261835d023e 0x4ec024814107d2) (w 0xc5c132825b0522 0x2540a3822d00aa 0x35e47a0404980ba 0x12202ac05d0092)))) (q (q (q (w 0x83a02bc05d0566 0x724596406f82d6 0x3418b816b0862 0x1540248d79048e) (w 0xc5c0cd804500ba 0x1c631c84ad00ba 0x91c006806f062d 0x35e400780bb00aa)) (q (w 0x1140ed805d0092 0x1246bc85ed00e2 0x174179805700ba 0x15649e800c8093) (w 0x23ea02bcac10019 0x1e143dc405d8092 0x5cc0b787d510f6 0x1be3f7816b02da))) (q (q (w 0x46402ec05d02c5 0x25e096806f00e3 0xb6c172830710ad 0x1b5413d823b05a6) (w 0x124347868b0cca 0x2ee0248a90813b 0xb6c17288571722 0x30f472840c58092)) (q (w 0x15941bd857b155a 0xccc0ee8d3f0ad2 0x3da444788dd0a02 0x27cc6af8009008e) (w 0x22b4488829111b6 0x704444850d1632 0x86c4c9821d036e 0x215c15c8881042e)))))) (q (q (q (q (q (w 0x314479800d001e 0x95416840478092 0x2440498009012e 0xb5a023c0c5008e) (w 0x2740b140c5818a 0x4640238833036e 0x31404b8b41043a 0x11e0628097124a)) (q (w 0x11a04bc0971779 0x1ee204ec2eb00de 0x17440ba88570456 0x9c00e810d0faa) (w 0x5ac0378bc30012 0x2d0412d825f008e 0x2ef404e82d3124a 0x32cc4474047812e))) (q (q (w 0x98464240978092 0x1241bc83f8813b 0x8ac1728d2a818b 0x7b45de40c5818a) (w 0x215c0bd86c881af 0xc5a06cc0491bb2 0x34ac06c82391daa 0x1240f68c6f0f72)) (q (w 0xb2c06880090116 0x35c02f811900f6 0x215c0bd88ae81a3 0x1bec04c8b4081b3) (w 0x34416980d7008e 0x4b4062409983da 0x17c04c808b0012 0x3954062405f81ae)))) (q (q (q (w 0x36204cc0d70116 0x1bec5a0821d045a 0x1ec02f80990f72 0xb4c16d8119008e) (w 0x12406b81ed01a2 0x22c043800880bf 0x2660248aa4810f 0x224c42b822d0e31)) (q (w 0x2641f7816b02f6 0x17c437807b012e 0x346017854c818b 0x8bc0688a310ee1) (w 0x18742e840d982d6 0x36e0b5871910ae 0xde412782eb1a95 0x21e043820d0456))) (q (q (w 0x224c1f580db10f5 0x1ec04b83dd01b2 0x1ee4043805f10de 0x17e0248a91018a) (w 0x215a043c0491355 0x1bc0bd82eb0632 0x8343dc89ab02d6 0x1ec02f8047011e)) (q (w 0x12fc066405f8092 0x3b9430e8906812f 0x105442440c591ae 0x36603387c4819b) (w 0x133206dc22b16c1 0x213a075c095011e 0x25208fc7b102f6 0x129c0e64133838a))))) (q (q (q (q (w 0x4fe02488f68277 0x1e720a0c8b90129 0x12aa0a3c17b02ee 0xd420a7c1270706) (w 0x1bdc42941818246 0x210456c883c8323 0x75411e81fa832f 0x6e62fc800c8343)) (q (w 0x320e2c5f10019 0x94400641cd849a 0x756129800c83a7 0x320edc5e30019) (w 0x173c00641dd8bce 0x82e2e9800c83f7 0x143a107c5090019 0x12418442158b6e))) (q (q (w 0x91e2f2800c846b 0x182a125c0490c21 0x10dc006424d8092 0x94e2db843a84a3) (w 0x167212ac0490b45 0x17dc00642578092 0x9ae2db85fc84bb 0x1692141c0490609)) (q (w 0x16dc28642858092 0xb0e0248a528543 0x23e2162c6a10019 0xf3400642c78092) (w 0xb46551800c8597 0x2b72170c0491551 0x12433642e58092 0xc0e0248a5085e7)))) (q (q (q (w 0x24e2182c0490c7d 0x12446243078092 0xc2e02489108613 0x2eca187c0490f15) (w 0x12457043118092 0x326064800c862b 0x3218cc7910019 0x1244694335903a)) (q (w 0xd1e0248b2e866f 0x23721a6cc970019 0x2dc400643518092 0xd7e0248bde86bb) (w 0x1b9a1b0c96f0019 0x242c00643638092 0xdae0248a9a86d3 0x321b6c0491159))) (q (q (w 0x12470b43739b92 0xe0e0248aae86f3 0x1d4a1c8c0491491 0x1244b843998092) (w 0xe96024849e8747 0x321d3c04911d5 0x12474843a99cfa 0xec60248d72875b)) (q (w 0x23321dbce9d0019 0x1246e843b98092 0xf36787800c878b 0x3d1a1efc0490f29) (w 0x12459d43e38092 0xfb60248b1887d3 0x321f7c8e30019 0x374c00643f192b2))))))) (q (q (q (q (q (q (w 0xd961b2800c87e7 0x187a1fac0490d01 0x12405e43f98092 0xfee0248ab0817b) (w 0x38521fec0491c81 0x1af400644018092 0x102e02485cc8807 0x3af220ac4190019)) (q (w 0x12438444198092 0x10ce02488ce884f 0x14aa21ac0491ea1 0x206400644378b6e) (w 0xf3e02483ce8877 0x442221ca0b0019 0x164c00641118b6e 0x121648e800c88ab))) (q (q (w 0x2c8a243c0491651 0x12427544898092 0x12be0248ec8893f 0x3225ac0490ca1) (w 0x2a4c00644bb9392 0x9b6136800c8993 0x321c3c3870019 0x12408344d18dde)) (q (w 0xdbe2db836e820f 0x3226ac0490dd1 0x1243df426984d2 0x5e2db801689b7) (w 0x162011c0230019 0x2d7c00640498092 0x7c60f8800c80b3 0x3226fc9610019)))) (q (q (q (w 0xbc27b400d89ba 0x138647e884089bb 0x318a271cb8d109d 0x3734644435d86ba) (w 0xa5424344eb85d2 0x18e42c58c0289df 0x102c41244f38c76 0xc2c2808db48a07)) (q (w 0x142643388690a0b 0x33fa281c5031059 0x1ec4e5450d8a82 0xfde1fb8d508a1f) (w 0x210441c8951106d 0x146e11e82c68a2b 0x1e9228ec1730fd1 0x2e7c09f45258c3a))) (q (q (w 0x201a294c46b0a4f 0x1f6c295c2f51556 0x62c0c188210f4a 0x5b43ed4183831a) (w 0x60c41384c30317 0x149441341838f82 0x60c0c6c17302de 0x3c6c55e88208a4b)) (q (w 0x60c29287db0986 0x14ac410418382d6 0x1f6a292c61d1e36 0x1f020c6c525031a) (w 0x18e20c5c18d0316 0xbc58a82f513b6 0x5e40bb88271042 0x5ac0c687c10316))))) (q (q (q (q (w 0x42463f418b8306 0x137418b802f14e2 0x5f417a87c1104e 0x60c0b5807502ea) (w 0x1f6a03ac18b0f4a 0x62c3d2807502de 0x42611d820a80eb 0x2f20c1c20f0875)) (q (w 0x207c2ca882113fa 0x58c4588095024e 0x1fcc41480fb08fa 0x1f0441980751046) (w 0x19a4179867d0daa 0x1d41c140bd827e 0x12f426080bc81f7 0x271205ec02f0332))) (q (q (w 0x119c0ad83330c42 0x21c55a807b100e 0x62e03a813f0a4e 0x201c08c82eb12d9) (w 0x207c0c5807500ba 0x3ee2658ccb01f6 0x1e9403f8075010d 0x13720c5c825017a)) (q (w 0x280c12a418d988a 0xbcc1b6875f05b6 0x1e9441083dd044e 0x130c15f897d09ea) (w 0x14a403a882f005e 0x1bcc080808684ab 0x323440f447d80ea 0x1fc6c883b10983)))) (q (q (q (w 0x69a292c075076a 0x1d429288250176 0x1102292c13f1256 0x1c5c220452b86f6) (w 0x13044164441827e 0x209408083810762 0x11c4521410180ea 0xed40d383ff00f6)) (q (w 0x149422083930202 0x4fc38b88070a56 0x133c03a88231052 0x1f043d2858f0542) (w 0x12b440684e506a6 0x2f4294819508fa 0x130c26e410184aa 0x406294810104ab))) (q (q (w 0x209403a8b570f49 0x3ea1c9c13f0cd2 0x14a427b8195161e 0x102440684cb0202) (w 0xc407d43b18316 0x14a427d8813032a 0x62c1d884cb0202 0x3bbc0c3818c8063)) (q (w 0x632080c4cb0336 0x61e0ca86bb1b3e 0x2f41c984cb01f6 0x7144b9818a817b) (w 0xf32018c031017a 0x9f439240bd85ce 0xe4207dc8451072 0x62e3ee88391d76)))))) (q (q (q (q (q (w 0x1ddc3a482731bc9 0x9ce14986970cc6 0x2412173c4d710e5 0x14a46774391931e) (w 0xfc0b586d900b2 0xc3c76f439385ee 0x7541f7430f98e2 0x18b418784290862)) (q (w 0x33c425683930b0a 0x5ac4828b89007e 0xf520eac4c70ed6 0xc3e605836701d6) (w 0xd9e04a80eb15f1 0x19540e580a30b69 0x4ec065815506ce 0xc3c74b85831c42))) (q (q (w 0x1614319838f19e2 0x131465f8007000a 0x2e24263803f01ba 0x33dc36c8cf28147) (w 0x5ac0518e0f0b5e 0x13144828cbf1712 0x28e0ea876b01ba 0x32c09dc2b106e9)) (q (w 0x364c03b80dd02aa 0x131c05182f51732 0x2e2051c00702d6 0x8c465f8331007e) (w 0x9742c289a88173 0x37622f820b07de 0x30bc06780450fba 0x1fbc1188007000a)))) (q (q (q (w 0x38409d41559af2 0x1e405c845902aa 0x1e620aac007095a 0x3740c541cb8462) (w 0x21ec09d8c2f008a 0x5cc070844d08b2 0x12b415681550172 0x72c03c8231000a)) (q (w 0x35e4003816b1ce6 0x28c46b800f00ea 0xac401c811680f3 0xab4158831a8147) (w 0x5ac46b8e730462 0x3766d280948173 0x38605c82f5157d 0x4ee17a8f070129))) (q (q (w 0x17a2070c0e10172 0x33bc36c80f90b52 0xfc03c8e211d2e 0x220aac16b0172) (w 0x54c039810f0042 0x5ac0aa8c57016e 0x241465f876b007e 0x131426380790662)) (q (w 0x26d201fc0e10172 0x2414198803f0932 0x2e426384c501c2 0x1f7422f87ee807f) (w 0x5b412c87c280f3 0x3bac610846b00f2 0xbc540816b083a 0x114156800f00ea))))) (q (q (q (q (w 0xab4256893f1dca 0x130c09d876a80f3 0xac45e9407980f2 0x241c03c816b06e2) (w 0x24fc0748e7309da 0x39cc01784bf120e 0x186403c40b780f2 0x42205bc0b7005e)) (q (w 0x11241af40b98bb2 0x1cc00440e1885a 0x1ce11785bf016a 0xbf40ef8c1b04e9) (w 0xc1c33289f907ea 0x2d611e83090d8e 0x3a64138d6d1071 0x22084c1ed0429))) (q (q (w 0xa5c141410f8516 0x188c0848af28277 0x54e1ee82568213 0xb120aac3f706c5) (w 0x2534125416d84a6 0x55c4d8417388ca 0x1dc4b981ab19a2 0x8d466888e680ef)) (q (w 0xa242b88291198a 0x87403b81cd09a2 0x25410c851318ee 0x4f404680211c96) (w 0x1ae4007842901e6 0x11441978c73014a 0x33c12981b90872 0x3ce077800880ef)))) (q (q (q (w 0xafa03bc0cf00ee 0x3b940a384cb1566 0x1dc07980cf0ed6 0x1de00780cf014a) (w 0x2ac079c2a7022d 0x50c28584d08157 0x2540dc80ab1b66 0x10c07940ab9e96)) (q (w 0xcb455980030156 0x33c129843908a2 0x1aa021c0771e96 0x9bc2858151028a) (w 0x6a401181cd09a2 0xdca011c1b9001e 0x3284035c27f0a16 0x8c0568cd71b66))) (q (q (w 0x11441ea8043020a 0x94c0dc8439089e 0x3d2c04a8091019e 0x86a011c0770996) (w 0xe2c034899300d6 0x1dc04a80910046 0x5b406782530372 0x67c27e4023819e)) (q (w 0x5fc42940438822 0xccc21482e480d3 0x284404a40238046 0xf6c26589bc80d7) (w 0x341c31a407787aa 0xe3c04a8d4907ca 0xa4013800300ee 0x31cc01180f90042)))))))) (q (q (q (q (q (w 0x33c21c844f065e 0x2ae45a885680ef 0x10e422789ed00ed 0xd92056c0cf18e6) (w 0x16b429d80f38a16 0x190404a8c9f1b76 0xc1c783db07aa 0x2b40108029004e)) (q (w 0x94c01180f900ee 0x1de0678439065e 0x2b601383670d3d 0x48c40288810f05) (w 0x12ac23a84b1024e 0x1c5c2328e27094a 0xdec005813f156a 0x3e4010802907b6))) (q (q (w 0x94c13484290046 0x2e0678ab318e6 0x18d2051cba30145 0x4163b382570af6) (w 0x1c5c179873f0949 0x22ac0b98479020a 0x21cc42d887110ee 0x28c005895b10f6)) (q (w 0x113c228843d04d2 0xe3c01380410abe 0xdec0018439065e 0xf74010802907b6) (w 0x1dc02180ad077a 0x2acc639825301ea 0x10a401180cf01f2 0xc0798dba8017)))) (q (q (q (w 0x19046f380548083 0x1542b6863480ab 0x137c2ae853b0082 0x2c32080951a92) (w 0x113c03b8043015a 0x31cc21c8253065a 0x3d401380291566 0x2e01180cf01f2)) (q (w 0x27a2011c1790f85 0x3c41381f109d6 0x147c00782b1093e 0xe0a013ce7b152a) (w 0x9c01e883902d6 0x87416d807c804f 0xf614b82350276 0xc1a020c17b07d9))) (q (q (w 0xc7c17240439432 0x25c27a40558646 0xcd406440778996 0x8d44bd816680fb) (w 0x212a04bc6db11d2 0x84404a40a3808a 0x2040938164815b 0x33e1758dae8193)) (q (w 0xb1c29385d91311 0x3c543d840f3879e 0x89c02040f590ce 0x3e616184b48083) (w 0x252082c2510661 0x25e43e24117812e 0xfec6d0413d828e 0x1f6320807c8287))))) (q (q (q (q (w 0x12cc02a82ff02a9 0x516110822505c6 0x51e25483dd1c25 0x12c09180130dd9) (w 0x21c02e82e508e6 0x54602a84310a4e 0x92a0aac37716cd 0x7741db41578a82)) (q (w 0x6cc72d87fc82db 0x67406d4173835a 0x62e02a8b0881b7 0x6760b1811901ad) (w 0xc4a0cfc22b10a5 0xeec19b41a99176 0x12745b241ab85c2 0x24ac55a83bf0367))) (q (q (w 0x21ac44289a1027e 0x14096889a8397 0x35c04a41d5800e 0x8462658b4883e3) (w 0x8c6420860f09b1 0x197a125c0550e61 0x154330425180aa 0x96602a8b7684a7)) (q (w 0xca212ec0550db9 0x1544af426980aa 0x9d602a865284df 0x202213fc0550cad) (w 0x1540f3428380aa 0xa2e02a834683cf 0x120217ac0550759 0x15437a42ff80aa)))) (q (q (q (w 0xc7e02a869a861f 0xf9a191c0550e09 0x15432c432980aa 0x81602a82048663) (w 0x37ca19ac05509a9 0x154000434780aa 0xdc602a87368003 0x25202ac05500c1)) (q (w 0xd7404a406198c2 0xdce22a809486bb 0x2e618180b9058d 0x1d5a1bac02f057d) (w 0xbc51d4377805e 0xe4e26588f4871f 0x3c2053c02f014d 0x132c6f040f1805e))) (q (q (w 0xec626586ba875b 0x142a1dbc1dd0885 0xbc01b43bb9202 0xef62fa8814806f) (w 0x71e2fd81c712ad 0xf3e4828457120d 0x208208dc11b0731 0x58a1eac835074e)) (w 0x3e79e6a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17531416862474357566423046),(5,14161666199),(6,1004403332486447218),(7,1581239),(11,127005874872384),(13,15503646784),(17,837753100084658209),(18,8892393622247848026321),(19,1053965471060451424),(23,1843423),(24,123707273224246),(25,990858442837327897),(26,1013431976445870237),(27,1013428676300308513),(30,96722957958226299228446752),(31,132506185343009),(32,62126769504273),(33,359),(34,1581243),(35,9150517408498885935224),(36,31133529640784040005214214),(42,1747451637511462984),(43,16711925874),(44,15839232114),(45,129205234262192),(46,262170),(47,1116995523670302840),(48,102815814008966),(49,1121528812863611072),(50,8191286714466965872779),(51,1008889883777048600),(52,1080969471202172961),(53,9113777068031323283598),(54,4464530948985931104288),(55,9150517401900540690465),(56,1269792),(57,4888575750432803563758522981294222),(58,12214255649),(59,8634116681719548084431),(60,121506236358689),(62,1099002568859394162),(66,702645112874147868),(67,262158),(68,8671005664617467879563),(70,113812004331655),(74,174),(75,15975668589031089176608),(76,5301862417),(77,8486502173637977514081),(78,131957100347571),(79,1040432681274515591),(80,596754201993319784273983955086),(81,123157852454976),(82,932345737978658880),(83,132506252411040),(84,66498631664601462463430801),(85,10552654608435050905697),(86,11476983951),(88,927847086555775009),(89,22952173638),(90,433321934859523318918655778842),(91,1013431422663155745),(92,74356686083808885236760631),(93,1171488),(94,869297542957056114),(95,1117015862554853409),(97,2028471242300489109506482273075206),(98,12886179873),(99,1121523866068074662),(100,157235464634379),(102,927847086824210465),(103,102814874550419),(104,1085491219214500000),(106,1108001519159402643),(107,129205167055002),(108,1008911879848075288),(109,1121502421832638609),(110,106115489857681),(111,1013431976446263496),(112,63228496027733),(113,71032730835097308901007530),(115,73752592536779443454320793),(116,93700015999248376886198328),(117,123160268775567),(120,123708548292761),(121,9187586497443111821362),(122,86446682532540587306393626),(123,1117025214175772877),(124,1008908577287110688),(125,5030592236878516465518603496013856),(127,66526963794000),(128,1121520016166494365),(129,12282290311),(130,950371684984184946),(131,7785570354),(132,74357461234409687005323379),(133,131953946189936),(135,71032915140390865211629706),(136,8634004073580142788634),(138,102815746982023),(139,1950149902479065120),(141,32989308600349),(143,1035933477075992609),(149,616567892599378002564086988944),(153,15503515783),(154,1117005966950203407),(155,9150422813657874776121),(157,11806461178467179749408),(158,105563317993505),(159,428),(160,127005405356167),(161,8486186869433567813665),(162,2292159902540046305387674687905826),(163,104579721240502737086062618),(164,467996951341241270804879163528),(166,66800826086393288456257672),(167,190221015179275),(168,4243210557446737379360),(169,1657439569421631592),(170,132506923581646),(171,13872496541113814548536),(172,8634076139426088837262),(173,15503966322),(174,1802425),(176,544997684231471129),(182,129208120131698),(185,196828017057827),(192,1558433506752323603),(193,9003069580891253350514),(194,1103448436743397464),(195,1013431975841865881),(196,8486502192334641946826),(197,247613398214215838445227622410),(198,8302034751047723122845),(199,132504910004400),(200,886437612163876186140134916160),(201,1121531561642516634),(203,886437612163849164542370693178),(206,1288158698595016736),(207,8855234388731628486720),(208,6368961373795883989433495803322417),(210,9187591072521666699480),(211,8892344075503846113422),(212,869298094524858513),(213,436897547668422671),(215,3911160127781303812106),(217,12618036868312149385291),(218,1819509227992186914),(220,16577388658),(222,1765440743427858438),(223,1324114368224616454),(226,16712130674),(227,127005875159175),(228,12483526683),(229,72544035606954759007436880),(230,12282388594),(233,12550824050),(234,102816619405459),(235,123708950913169),(237,16712114290),(238,2007154),(241,1080949679992610849),(242,1062978719844016334),(243,2140020494574620327942),(244,75264487721589774805606545),(248,15772115098),(249,1085496717980680366),(250,16711876791),(251,7859263322892843270280),(253,1108019663920054386),(255,136902151200928),(258,3166841946426044148029137236295895989476368410),(261,1108019662846050418),(263,129208120270962),(264,1013430876330262673),(265,792729753094307879),(266,15705333875),(276,33853612518724932483694608),(280,72542411883648703992881184),(281,4464621029226359218201),(282,1441187618644951072),(283,292766415130648608),(289,614091105900292574227858055366),(290,28791431256),(291,16443416690),(293,1824024376250146892),(294,1693419988130267192),(296,1823976541990764550),(297,1841990940500246534),(298,123709554950301),(299,1657386792527921232),(300,61146942257474661218891842470466420808),(302,1787984033285242952),(308,1805998431794724936),(309,1117028512710443123),(310,117110606110834),(311,1747451636638908488),(313,33801217360022313011377338762068873468206637219874),(314,1751918947952836614),(318,9150449853955188408377),(319,1769933346462318598),(320,3408064),(321,222653386547206),(322,1657386792259289136),(325,930967483754975380807849967688),(336,15436898419),(337,297135834935421602510680637464),(338,30226208005708121989464079),(341,235852962283546),(342,123155772538913),(351,1013431976445845649),(353,53332488683552),(354,14899667058),(355,3758546994),(357,136905037152370),(360,136903292018802),(368,720966),(369,30225396254375692260884508),(370,671814),(371,1035951072483262497),(377,413),(378,299615948062349129859136684064),(383,15052993577442018426905),(385,66528238829624),(386,432),(387,420),(388,416),(389,424),(390,16711925943),(391,247607655078558773777759731718),(392,113652751966364216383438932),(394,32438948806682),(396,136903694671986),(398,869295894964731965),(399,247611886540355916106073128992),(400,136905372663886),(401,1837523630058840140),(402,3652653506969536118790),(404,15053052125886106181711),(408,23575307942155871548686342),(410,15052993577441346977817),(411,53332220182560),(414,8634112156672665083962),(415,9187586568370605482154),(417,12027736546106405347334),(419,30225322404346803213524998),(420,8560329705973458714759),(422,9003029042994028437618),(424,517972787932479526),(428,891425031574052344718489354278),(430,846779544618713202),(431,63779392733266),(432,136904365719666),(433,53332488618016),(434,124259780747378),(435,1085490670465237137),(436,136903292051570),(437,43435675926542),(438,35738154827808),(439,24831221861),(440,14352854951277334102033),(441,102814874386546),(442,123709554925713),(443,123709018054809),(444,517972787932512298),(449,483360),(451,106115422830706),(454,121509860958346),(455,123709823721632),(456,15033565217),(457,1085491219147350155),(459,1639371844329496620),(460,32989308600346),(462,32947139744646767346778146),(463,1116992773347090489),(464,15200626076826045120544),(465,517967289636290592),(466,794649),(467,517946946456313882),(468,131957100347506),(469,123158187483161),(470,1013430876934668495),(471,8302030243050049241230),(472,1013430876330262681),(473,1080969473349779489),(475,131956362141810),(476,66527433523256),(477,72846267156486791007436975),(478,74659286905986866660958360),(481,1013416031379906705),(482,130872677099357081044443168),(485,74962293151167066548863143),(486,103366643630194),(487,1085489568873054241),(490,58035302350015978734583834),(495,6174687258),(497,1585320400450592800),(498,1058448728514551943),(499,45084674621466),(500,7718273050),(502,35737886392352),(504,1121528813467705458),(505,136903694753906),(506,517946396431958042),(508,3758546982),(509,6912933967),(510,2147721230),(512,58830449360938),(513,614092012594616734109985529970),(514,19194306586),(515,116562259992721),(517,59380809195562),(522,122609640906866),(523,8302007725051442626717),(524,3959685149),(527,129205166981262),(529,22951952469),(531,58830784954447),(535,28253773912),(537,1585333595798208544),(538,213006),(539,111834272426513169860001842),(541,1099002568859426930),(547,1058448728716075162),(553,1085495068377948360),(557,22953009267),(558,121508920950817),(573,1288135059027001376),(577,12987052816778052313120),(578,14765236338),(579,35738154893344),(580,544999332492271641),(583,1121499123901980838),(584,129207717535897),(587,1049461873043996824),(588,16174686353),(589,3547447),(595,65288156192370657376477319),(599,113262180548640),(602,123157785346080),(603,123157584338977),(605,842274297670246514),(606,1013431972486389905),(612,16711958642),(619,1035933474257379361),(621,262163),(622,123709823844512),(623,136903694426226),(624,8855301948774091194429),(625,896338109278166472930401714218),(627,132506252337312),(628,129207784562827),(631,292766964819165209),(633,132505916735676),(641,8634004068082114805802),(642,517973337956999210),(643,194621209395299),(644,70730646877534465519370282),(646,108203325485551235583762470),(647,999912930017943567),(649,8634008573885799587975),(650,72543814246066556087255072),(653,63225878478903),(654,1053928081825996833),(659,942168),(660,1777779),(673,1121530462130856089),(681,1053956124741918855),(707,1085496717980852429),(712,1121528812326690961),(723,1085497266461343889),(740,113262180548635),(741,1121528814138654798),(744,1116976278525190177),(747,1085491220153868441),(749,204517015437396),(750,204517216788564),(751,7674638256168789745799),(757,1396146674501820431),(768,14832787611),(769,1562815598869045303),(770,12987016787981905428497),(772,203417369329699),(775,131953878499355),(782,15100747921),(784,8486434621845811880075),(785,1040445325121503367),(789,7627097208897392872371151748735037),(791,13892722831),(792,1008911879848329249),(804,8117112376369988698144),(807,113812339654689),(810,8486502186836680622214),(813,1747451633954258978),(814,282280554242609088729612304402),(817,1842027226129039394),(818,3449143),(819,15839223978),(820,3514655),(821,3547451),(823,1769969632091111458),(825,702604427185627164),(835,3514653),(841,1035941726299537547),(842,188022998482969),(844,136904298848416),(846,3689610047712439631882),(852,3252597),(855,1085494518890602672),(864,1288131758478589966),(865,127247965928137891286278194),(869,8486524694388450672815),(871,129207784136843),(875,1121528813870391501),(877,3547457),(880,3285347),(881,3285353),(888,134705946517679),(889,1085491220020134095),(894,100066027552795),(896,30226207992195121533763590),(901,6973711533054597242934),(903,13355960682153647923242),(907,3514715),(922,132506923434160),(925,106114617442449),(929,22952861778),(930,1013431975908999325),(931,1058470171138973835),(933,96768767647759),(934,3416427),(936,1058470171071963274),(944,71637525718743957326094478),(945,111834272426520866441510962),(946,19193397277),(948,6973621448971180490896),(949,123158188458017),(951,8634112177563386011744),(952,1117015865776078881),(953,134156593627341),(954,72544183266517527542603921),(976,106113609998393),(977,9150666030035837517881),(1016,1540297599927197775),(1035,8670969627573977735313),(1068,72846082666534654858330288),(1070,914336839779041441),(1099,544997684231733304),(1100,1117015865373171770),(1102,196819561537571),(1106,3689686616602753458216),(1108,8191291231262276444305),(1109,9150621011627119288416),(1112,19193618464),(1113,157236672864315),(1115,8670969627573977489550),(1117,12953460881),(1120,123157785346075),(1123,13872496542763753201752),(1124,74962256262181963698995232),(1125,9150670557827942711496),(1128,13892706439),(1130,16376365213),(1131,123158188490785),(1133,3481959),(1135,544999334170386520),(1136,16175079629),(1140,3547423),(1143,1058448728514674830),(1144,1004403333962866826),(1154,123158188392481),(1155,105563586428961),(1163,132506923581642),(1164,103914385440826),(1167,102816283861146),(1168,3514721),(1170,932341341542989970),(1173,3514703),(1181,123708950970521),(1183,15101305032),(1184,2810167),(1189,1085463728873414798),(1193,66495384587232293868208160),(1194,1117015865104736310),(1195,135252212498582),(1197,9150593972441799458873),(1204,1085473625686343855),(1209,16510623951),(1210,3416411),(1225,1040432130981970062),(1227,8486340029205837258813),(1229,842269348726947979),(1231,13208413754460270542886),(1233,123155772080155),(1235,932347939015483531),(1241,9076640358562769608851),(1244,190223229730842),(1245,1666395091227172914),(1248,3449203),(1250,8634076139426088599690),(1251,1035941176878497856),(1254,12550873242),(1257,3416435),(1263,132506923581610),(1264,1058470169864003740),(1271,16712130787),(1273,3481963),(1274,1933532),(1275,8486322025257252348046),(1278,1116998272919207993),(1279,8892330556458223648903),(1283,1085497268072218825),(1290,136904164704409),(1291,9076883578784056991945),(1292,3449191),(1295,136904298930380),(1297,235852962398278),(1307,9150598492535645274264),(1309,1013431976714641568),(1311,119310837670022),(1312,247613398214211335395356065798),(1314,129205167063182),(1322,1504253408134668358),(1331,106115221397657),(1333,50582501416992),(1335,1121530463808970936),(1336,123709622419609),(1337,132502963167313),(1340,16443203754),(1341,105565800366107),(1342,157234122457117),(1343,1121530463808970968),(1344,85772108693537),(1348,129207784562893),(1359,252231819058216986),(1369,14564352146),(1370,3514711),(1371,123708011675801),(1372,123708951240857),(1378,12953321625),(1381,16711909533),(1382,1067476821644869837),(1383,157235464585223),(1388,13208413754460270772294),(1394,8486322025257252274310),(1395,1035941176878358592),(1398,190221686227003),(1401,9076838540037728886919),(1404,1085463728604979342),(1414,136903761952921),(1415,16711999710),(1417,8892344075504718160017),(1418,1013431975707648145),(1421,1666430276136091730),(1441,28790423634),(1446,188023401234511),(1451,157235464634385),(1453,15503966391),(1459,16175161564),(1466,9187559541275551695048),(1472,28723388481),(1474,932341891634348177),(1475,188024206712911),(1476,14832697501),(1479,1558304300445851707),(1481,203417436708962),(1482,188022394576903),(1483,96768433021074),(1485,130306356682952),(1486,22952173656),(1488,11409866894),(1491,132506990485703),(1498,1630361895557636173),(1501,136905708339416),(1502,12550750362),(1508,235852962521167),(1510,123160135016604),(1516,22953009234),(1517,16376365243),(1518,16711909563),(1528,13208413748962376736809),(1535,132506923507916),(1538,188024206590022),(1540,50583038410822),(1543,136904164737240),(1546,103366643761299),(1550,190223229878298),(1560,102816082509963),(1562,8670987639222433071242),(1565,11437499272096421175334),(1572,126458401448070),(1576,129207784546474),(1578,15772115115),(1580,927843788289327131),(1591,12550873258),(1592,1008919579114192929),(1602,134156526633148),(1604,1080970025991790752),(1605,8670987641421523443850),(1606,1058470170803527855),(1609,16108044473),(1610,1013431976714305625),(1620,9187586568372216447160),(1621,16443203723),(1622,12987016787981905813536),(1623,13577348635934797389872),(1629,134156593750204),(1630,1558304301116940314),(1633,8191291231262544879761),(1634,1013423729169260689),(1636,1116994972370542650),(1638,1558366974823063581),(1639,136355549880529),(1640,136354475475033),(1645,74962293209700666021634215),(1649,8634076139426289926282),(1650,157232109142041),(1656,9187397371002807853192),(1658,12953297049),(1663,13208386729564038815782),(1668,1053944579198673062),(1670,15235530935),(1671,96768767614991),(1675,549708249223177143685128798234),(1677,9150693078025170075814),(1684,1630361895557521450),(1692,9150666051479267631279),(1705,188024609464345),(1708,7674777890850203615367),(1713,30225137936906066453610502),(1715,1040432681274720431),(1718,1396179110363332663),(1719,12550815898),(1728,1008919573410086987),(1732,66498447197151379519078544),(1733,129758144512187),(1737,123155504037921),(1744,1035911484024561697),(1745,544971292731113504),(1746,869298093920878737),(1760,53330676514872),(1761,1013428677307007121),(1772,132504104624303),(1778,13726043988680449474610),(1779,1802419),(1784,13872496542763753201720),(1792,1013430876330533009),(1798,136905305702579),(1812,3288653839),(1813,936862535503691847),(1814,8670987631525918793884),(1817,188029843955800),(1822,1004405533522993302),(1825,75264709041975267423395994),(1826,927825094242934862),(1827,10470252679),(1830,102266795638811),(1833,8670879544034477555811),(1834,102814874558598),(1840,1666395090622832695),(1844,1558304301452484637),(1845,190222692925451),(1846,837755299107913761),(1847,1288061931168702478),(1853,132504104591520),(1860,136351925075995),(1863,1053947873035296801),(1867,972865490711134344),(1868,837753100084912186),(1874,1585329197751664657),(1875,5030631860934739883213973156462736),(1884,842273747645841542),(1890,16174817440),(1891,12322934004627232382990),(1899,1085496717913587888),(1901,190221686292539),(1903,1053965470992777249),(1905,136902150979741),(1906,105563586494497),(1907,85772108046369),(1910,1396182411850997801),(1912,927847086018904097),(1934,9150670557278186832060),(1950,157242646298656),(1969,71032878246906568029356166),(1973,45084674572302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2452350 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79a1f7c27504dd 0xe0469485630402 0xaa406a8ab28403 0xa8206ac31905a2) (w 0x7bc3a380911326 0x10e0218cfe8123 0x2d0a154c1eb0129 0x1224163813f0b7a)) (q (w 0xe6c06142d18536 0x6ac04340c386aa 0x70c0478af88357 0x322a1aac0950633) (w 0x24c01780031a1a 0x130c05b86c08127 0x2de18288e91bce 0x18e409e84c30d81))) (q (q (w 0xa1c1318267054e 0xc14474800f016e 0x840e0808b00f6 0x8601782c50126) (w 0xb455a83330165 0x379c49f803b027e 0x8e414682870372 0x7040108219001e)) (q (w 0x20d466687de805b 0x130c09f83ed0e2e 0x6e4148815d00f2 0xb4153825b051e) (w 0x23bc10c821d001e 0x792016c1c10042 0x232a01dc40f0b56 0x5540d389ff0ade)))) (q (q (q (w 0xa8410c821b0076 0xb144ab85f5038e 0x704010802f005a 0x11ac15f87a8805b) (w 0x29f41fd8b570fbe 0x294424801b109e 0x14001800f106a 0xbdc1de4003805e)) (q (w 0x1e47728037071e 0x4da01bc00f02d6 0x23a400183ed0706 0x190c2fa8037060a) (w 0x86410e80ef005e 0x70401088ef005a 0xe04a802f058a 0x5dc43b84bd0fa1))) (q (q (w 0x214c0f183b302fe 0x236c4e082728043 0xc1c1f6850105ba 0x222c6d1836d0616) (w 0x6ba016c80110fa 0xa6c3e34037809a 0x8bc0cf403b90de 0x22e0bf883480f3)) (q (w 0xcec049c47505c1 0x2de25683e8814b 0xdaa0aec4a31635 0x1a1c102419f8676) (w 0xb0c1b18dc106da 0x13ca0d3c11d1702 0x20d20d7c2f71712 0x9d402a41c18252))))) (q (q (q (q (w 0xefc1e0801306ae 0x71e06481230942 0x78e137847f0585 0xb1a0f2c1790fa9) (w 0x81611e83a70f42 0x20e2013c0270129 0xbf428d408b8116 0x174442b425b874e)) (q (w 0xa3e6188094851b 0x144a165c5890595 0x7dc21c42fd811a 0xbc474741f782d6) (w 0xbc40b581a885e3 0x6a674782b11d1e 0x5e60d481790f9d 0x14740bc817d0f65))) (q (q (w 0xcdc53983b882f3 0x44009835082fb 0x14402984008353 0x14e11e827a80a3) (w 0x3b6a178c5ed19a1 0x273474c43638862 0x4fc08c871706c6 0xbc431387c907d2)) (q (w 0x12b4235864119a2 0xd8e2358cd1181e 0x3621b5c3830f85 0x18041b440d987e6) (w 0xd8c06c836b139a 0x19041788627181e 0x390a06cc46b19a2 0x362178c641139a)))) (q (q (q (w 0xbc44d1436388ee 0xe0c41c805d0232 0xbc61b18cd108d6 0x1dac00781ff01d1) (w 0x5ac66883050936 0xbc406c847701fa 0xbc41f9876a81b3 0xbc668846b01b2)) (q (w 0x3a6320819281b3 0x19040f686f1067d 0x64e0e083e881fb 0x4fc55a80d91739) (w 0x1b603682c283ff 0x254a0f2c1e510f5 0xbc621883a3095a 0x198c3bd84230bb5))) (q (q (w 0x121c55a81d90406 0x4fc1dc830307da 0x21c43fd81ff01b2 0xe94425887b053e) (w 0xc0e007876b001e 0x2e20cec19d0129 0x2e6320813f048a 0xe9443d88270536)) (q (w 0xbc18181ff01b2 0x2c40a189c6848b 0xc437e805c8287 0x12ec45887c28537) (w 0xe7c33484b30f76 0x1b45c082c30522 0x1f240ff87d501b2 0x9143e2802f00ce)))))) (q (q (q (q (q (w 0x47405e87ba80cf 0xe0c02e87c30232 0x2f603381ff048a 0x119418b84290829) (w 0x4fc05c8ab50522 0x7fc3e087d501b2 0x3c05e816b048a 0x1fe4061406780ce)) (q (w 0x6ac161833710ca 0x174043804b0026 0x2f609f8ab508ca 0x119a061c64101a9) (w 0xfec55a8863017a 0x6ac43940bd827e 0x72205ec0bd10ce 0x3e402e84ad090a))) (q (q (w 0x112c24b862481ab 0x17408c80e9139a 0x36432080d506d2 0x7fc017806703b6) (w 0x354017876a81ab 0x19c77182ac81b3 0xbc06a816b01b2 0x3564d9800880cf)) (q (w 0x25c03d82911336 0x366033864102ce 0x22644cd809f01a9 0x25c458807b0522) (w 0x2540e1801b02ce 0x1b0a04bc64100ce 0x1bac10a827f0362 0xd5c009834301ae)))) (q (q (q (w 0x136c02581191132 0x59c0b188b105ca 0x146404a809712aa 0x19a41da8307060a) (w 0x25e2668431027e 0x256c42585eb07d9 0x19a40b383050936 0x149a04fc827027e)) (q (w 0x9443534097812e 0x35e00880d5837e 0x11ac07cca1500cd 0xdfc2524097812e) (w 0x25e04b85268357 0x10d20d0c2fb0341 0x1a8c13f8081024a 0x35b413d8299037e))) (q (q (w 0x496182849b047a 0x23c20dfc47508c9 0xc6468d82150122 0x24603386410386) (w 0xccc47782150a79 0x35b41728899036e 0x1d44ad846504f2 0x19043b881bf0122)) (q (w 0xc1424d813f156a 0x10c44828095011e 0xc52048c097099a 0x77c11d808b1182) (w 0x264c6b3817f091e 0x254157801b0386 0x42472a401b80ce 0x11ac11e808b01d2))))) (q (q (q (q (w 0x6c03a846501e6 0x2ad446b86410122 0x241404a808f027e 0x6e04b84cd0862) (w 0x24626981ab0645 0x211441a827d05e1 0x190450b40979132 0x6ae5c48aca8213)) (q (w 0x1d82067c12d019d 0xd9c2d3894b0796 0x254047822f0826 0x7fe47880668387) (w 0xa8426682458e8e 0x3ea128c0950036 0xbdc65d85d914d6 0x232c5b384ad179a))) (q (q (w 0x245c1bd83c70b96 0x13342c383b50b0a 0x3ee128801b0542 0x7407285290225) (w 0x3d8c477811507ca 0x7b46468c6f07a2 0x254266825101f6 0x3ee00d82a100ce)) (q (w 0x13341228383012d 0x44e04a801b0542 0x9d419880550c09 0xd5c1a08127022b) (w 0x149c02e84db010e 0x4fc3918ab508d2 0x20f441d87f505e6 0x3e213fc4311082)))) (q (q (q (w 0x3e625a81130a52 0x2f6c71680390299 0x29e417682391ec6 0x38c1e883c7177a) (w 0x91407c81ed191a 0x19c04a84cd01f6 0x2aa071c01b0542 0x149c09f866908ea)) (q (w 0x149c23581f48157 0x11a055c4b50156 0x2207cc00903d6 0x11d407c85431956) (w 0x19c71e80ed08d6 0x25426682fd0a4e 0x25407780d881db 0x3660338e3d00ce))) (q (q (w 0x26ec73584db0001 0x6dc1a883410862 0x19a438b89d301b2 0x21cc09f8309060a) (w 0x3b442587fb10ea 0x6c13880ab0572 0x22cc42b400181c6 0x11ac0318475012e)) (q (w 0x4266813f0cd2 0x274c73040978a4e 0x20e4413876f0612 0x4071801b012e) (w 0x58c08c80e8812f 0x542055c13f0cd2 0xdfc13740d98ffa 0x6a426d827506f2))))))) (q (q (q (q (q (q (w 0x59c2188e6b03be 0x19a4023888f100a 0x274c1b7813f0e2e 0x11ac04a80ab0612) (w 0x11d4236847301d3 0xed406c852701db 0x38c00d8097099a 0xd5c22280e881df)) (q (w 0x11941af84690bfe 0x1dbc2668431013e 0x4fc55a80ef10e6 0x6c04b800101c6) (w 0x176411d8106812f 0xed41c1827e81d3 0x25e00d8097099a 0x209c3b78e611071))) (q (q (w 0x6c18489d3012e 0x3b404bc00101c6 0x133407183b501b2 0x2aa06cc5270036) (w 0x364218809f17b2 0x4fc55a8001012e 0x1cc00381f88003 0x1e033894b0826)) (q (w 0x11ac23a85430ee1 0xd7c2ec852700ce 0x3a3c26b84310a02 0x1ce000801b04a2) (w 0x6dc654850d0ee1 0x21cc00086410512 0x21dc12888750036 0x25e03382a700e6)))) (q (q (q (w 0x8bc00389a703fd 0xd7c11d85d9012e 0x133404784311376 0x5ac04a88d7120a) (w 0x1dbc43a88730002 0xc244e9807304a2 0x1ce00d83071432 0x38aa04bc1bf0ee1)) (q (w 0x2c3460284070712 0x3ca04fc46b091a 0x2ae2188641047a 0x27c05580fd0115) (w 0x13340478431012e 0x1d40338095120a 0x4fc55a800100e6 0x39ac1298090812f))) (q (q (w 0x8fc234834108ca 0xdbc21889bb0362 0x3a3c039807509ae 0x1c5c55a8001012e) (w 0x6c18489d3027e 0x22c46080b48123 0x244425807300ea 0x241404a84cd011e)) (q (w 0x39425340978002 0x23c03388ef1ec6 0xdfc5da84a4813f 0x8fc13a844504de) (w 0x1dbc4dd8e6b06be 0xd0404b809f10ea 0x10c423582e50672 0x235c48284cd173a))))) (q (q (q (q (w 0x1cc03a816b012a 0x21cc43887fb0002 0x4fc38b8ab50122 0x6c18489d30e9a) (w 0x5444604001805e 0x19a44e9860902c6 0x6e218813f0612 0x1ce0b5873b0721)) (q (w 0x33d4048c1c900b9 0x27e0338001012f 0x27a039c0730129 0xbc0008073008a) (w 0xad40ed8a6e8003 0x82a04fc00100ce 0x340e6800b03ba 0x133400080670c82))) (q (q (w 0x9f444c80b8801b 0xe0c000881f108a 0x42408280088157 0x5b43a3858715e6) (w 0x2d60008641041e 0xbdc0ee81830751 0x2aa05cc001090a 0x12540d540ab801a)) (q (w 0x2ac000806709be 0x2d400340918122 0x5ac26680950172 0x24448280eb018a) (w 0x2540e180068157 0x35642b68ae4800f 0x2e2421d84070ad6 0xbdc0ee826d00b2)))) (q (q (q (w 0xbdc1d48001090a 0x3405580070002 0x3140b584cd012a 0x1e048890501d6) (w 0x101c2ac822f0775 0x1254246807d0c4a 0x30c26f81db056a 0x2ac00080670c82)) (q (w 0x2540488905000e 0x25c0334007899a 0x1e0038073000e 0x2f6a006c3eb084d) (w 0xbb40ee820f0806 0x254003800106ca 0x27c1db800680b3 0x188202cc0590002))) (q (q (w 0x34c00581311c7a 0x142c37884470416 0x19c320836503a6 0x1c04a84cd0002) (w 0xbac365400b80b2 0x2c000836503a6 0x604a800700b2 0xb9a003c4750269)) (q (w 0x2005cc71014a 0x235c02e4001805e 0x4162402f8392 0x1ec57c813480b3) (w 0x1ce0008b5a80cf 0x21c23f808307dd 0xfb4241821d02fa 0x20ec3fa827d108a)))))) (q (q (q (q (q (w 0x704094812307c6 0x19a406489211182 0x2dc4fa407d827e 0x1f40b140918b0a) (w 0x25e039813f0cd2 0x4a45c780911dbd 0x25d404b808b0862 0x136c13a40918502)) (q (w 0x19a4064882904de 0x16403e409f827e 0xfe01f848480fb 0xbe048802f012e) (w 0x175c048cd530f85 0x2ad43348f3d0002 0xe0c0178845027e 0x13ec55a845a812f))) (q (q (w 0x5ac1e78421027e 0x25e000802f012e 0x2162055c00102b5 0x1abc0c78639048e) (w 0x368c09d821d05b6 0x1b6c0008b5b103e 0x25c4228835060a 0x1d1204bc383005e)) (q (w 0x5ac1e780c50842 0xbe000802f012e 0x103c5ff8a0701bd 0x2264293409791c2) (w 0x2e630e87a6816b 0x2124437803d1049 0x30c04b801a8187 0x1b6c01785190b0a)))) (q (q (q (w 0x25e0008073060a 0x1da00dc5190035 0x12bc00d840f0a52 0x190a03bc02f012e) (w 0x345c1ec40978002 0x1dc0ad40c38002 0x175c06640778002 0x33600080b118e2)) (q (w 0x1dc0668355079d 0x330a069c001005e 0x180c4dc881106f6 0x139c04587711182) (w 0x3341e7841302d6 0x5fc0698075005e 0x3daa06cc00100ee 0xf5c1e9807b0666))) (q (q (w 0x215c30189b906f6 0x10c406c81c1106a 0xf3c01780cd0826 0x403b80d300ea) (w 0x514243402f8156 0x20e4420847f1b46 0x1454422881f04fa 0x8c203bc83b0fea)) (q (w 0x1da069c82f0f46 0x1de01780730706 0x2463d3861d0121 0x210409f8041156a) (w 0x34a06cc84504fa 0x362069c02f00e6 0xbc03b80730706 0x1dc1da801a80ef))))) (q (q (q (q (w 0x12b40cc82108037 0x10c41f38c090392 0x33141ec837b0666 0x1043d38411011e) (w 0x6c069827d012a 0xe0c000807700e6 0x3840c582e48037 0x1fec04a8d3909fe)) (q (w 0x1d203bc17f10e2 0x53c1be807704b6 0x2ad438b81810956 0xc1409f83e911d2) (w 0x31c404588c10862 0x1de00d817f005e 0x34e3d3861d0f85 0x1c6c009804f04e9))) (q (q (w 0x12e412082e502d2 0x34e427f80e10b8a 0xe54304830511d2 0x10c409f87170956) (w 0x274c04a812907d2 0x5fc017804f8502 0x5dc03b80d302e2 0x96a06cc01b02f6)) (q (w 0x5dc0bd80d30252 0x6c03b80d900ea 0x5c40bf804e80ef 0x1d0c1ed404f8116) (w 0x2541bd8ab5011e 0x180c6b684ab0d7e 0x10c4027807512b6 0x22c3b889051182)))) (q (q (q (w 0x1dc00d817f005e 0x61c09e402f8002 0x1e9c0eb87c2809f 0x36649d813c81a7) (w 0xd1420b40df82d6 0x23c06183d908d6 0x4a404a80df0822 0x5ac218867301a6)) (q (w 0x6c0bb817102f6 0x40178077076a 0xbe1c188348037 0x5c03a8acf0249) (w 0x23a455a87170302 0x14644248305027e 0xbc41a81c10fee 0x5e00d801680ef))) (q (q (w 0x212c061c4750a4d 0x38c66280d881c7 0x180c4dc809506f6 0x5ac03b801700ea) (w 0x70441a8857005e 0x8200bc0ab0036 0x12f43dc401b8002 0x130c1084021851a)) (q (w 0x894041830e80ef 0x36618f80870442 0x1922071c61d0f3d 0x256c28d40eb9992) (w 0xb02076c08b00ea 0x30419840ef83c2 0x84409e40c18096 0x3ce000816b030e)))))))) (q (q (q (q (q (q (q (w 0x142207ccd811371 0x3e443a40fb8816 0x3f6726805c81f3 0x26a082c2df0235) (w 0x41e00088450aa6 0x41c13e889900d9 0x41e109809480db 0x22a2084c3830169)) (q (w 0x1002089c0950002 0x379415d8565072e 0xb74331875b0ef6 0x159208dc3071382) (w 0x10a092c1e1040e 0x46c0ec8043839e 0x46e280848707da 0x4fc33488b11089))) (q (q (w 0x379415e805c826b 0x270416e86630ef6 0x175c3e64145860e 0xe320a6c0010fce) (w 0x83420d8ba707b2 0x161476b8f1d0c76 0x1cd20a7c00103de 0x16141b6821d004a)) (q (w 0x277c48b814f05b6 0x42400b82a103e6 0x196c1b88228804b 0x175c03f86c0829f) (w 0x72460e41518002 0x3dc53886f3095a 0x1e9c0a88837081e 0x1c5c33485d70c3a)))) (q (q (q (w 0x158a0b6c001027e 0x15ec2a38505114a 0x34240db8cdb19fe 0x7e20bec83f1076) (w 0x2641e28c590726 0x207c5f88ce50452 0xc142c787dd02fa 0xc1c50c813f0cd2)) (q (w 0x8743e187f51076 0x26609b83ed0406 0x5f440f8bf105c5 0xc1c50c80990272) (w 0xcf441e87f51076 0x4dc1f68203043a 0x25204cc09502da 0x18743d3821f02fa))) (q (q (w 0xdb413e8137043a 0x20f419e8099090e 0x28640128109026a 0x5c140874d060e) (w 0x148430383fa8133 0x90a09cc5010676 0x103c28986f31892 0x1f0426181390f8e)) (q (w 0xc1c50c87cf0f76 0xfa209cc001029a 0x1bcc0a6c4ad0392 0x1f8420780f714e2) (w 0x3de30e879f02a2 0x4fc33481390bae 0xa7c04a8001002e 0x4e616f8109052e))))) (q (q (q (q (w 0x1f940a785470085 0x10e3f487e70fae 0x130c42c832d09e5 0x54666d80010b16) (w 0x35b402180311a12 0x199409f86690b1e 0x10e1f6821d060e 0x2520b6c0011625)) (q (w 0xb7c16e81390086 0x9409a810905b6 0x212021c099002e 0x3da09cc4870832) (w 0x39ba07bc13f0cd2 0x19a407b81050e96 0x4e404a821d027e 0xbdc0a840f786da))) (q (q (w 0x424018821d1a12 0xdb409d80f7012a 0xbcc36a80990086 0x9409a8109002e) (w 0xa14104839c804b 0x150414e82fb195e 0x1e9c1ba8f3c8087 0x10c44b804108d6)) (q (w 0x4fc33482f30ebe 0x21043fa883b0212 0x5c41e8135004a 0x89c05c40998abe) (w 0x2e6243836d026e 0xbec657857f1ac5 0xbcc3af8297053a 0x3de05c87f51076)))) (q (q (q (w 0x5407b80410121 0x20fc19e850d032e 0x20f442080b90132 0x2ad401281350212) (w 0x5c1838a19027e 0x1ef402187cc8123 0x26614f87d10f96 0x3de24881950069)) (q (w 0x10a09cc0010fce 0x3dc27087d70fca 0x42af80990272 0x1f3426180328087) (w 0x5843dd40338fce 0x151c0a7409989c2 0x37c4126880110fa 0x26426186390bb2))) (q (q (w 0x19a4179877f0066 0xb7416f82db027e 0x104071403387da 0x3254324409989c2) (w 0xcc04c84c3032a 0xbcc3af82df0086 0xdc73740338002 0xde09f8669020a)) (q (w 0x13e4021c57b02a5 0x214261819913ea 0x89c110879d006e 0x1f443e587cd0a82) (w 0xa7414f82f30ebe 0x89c07140378002 0x106407b80998fd6 0xcc243836d006e)))))) (q (q (q (q (q (w 0x5c01281350abe 0xce00080910212 0x15f431e824b0309 0x32bc0da84c30af6) (w 0x1f2c3de87cd010a 0x6f201bc7cf0fa2 0x19bc56c8015802a 0x1f94280850d010b)) (q (w 0x13844cb87e90fae 0xa7414b83071432 0x61c09480f481c7 0xfa207ac0010c3a) (w 0x430781870396 0x3dc2a0828481ef 0x13dc1ee846b01ea 0x38c261819506ee))) (q (q (w 0xa7c14e82fb006e 0x4fc33482f30ebe 0x416e82df05b6 0x19bc00a8520806f) (w 0x1504112850d0a02 0x265c3f487d70fca 0x6643ba401589c2 0x1ed4111814e81c7)) (q (w 0x3d6400887d01c6 0x18f2071c0e30f61 0x11ac2ec84f50086 0x38c2a088971be2) (w 0x5426180f50082 0xbcc3bf875f1ada 0x2864332813f0cd2 0xb7416f82db060e)))) (q (q (q (w 0x56000803707da 0x140428681250109 0x1f443e587bd0f9a 0x106404c40378f9e) (w 0x2e6c4fa404386da 0x3c41bb84f70916 0xdc02184c3032a 0xdb409d829f053a)) (q (w 0x2440198015090e 0x1b5401281350212 0x1d341838a1905e6 0x5600080170502) (w 0xba012c0010bad 0xb1440f4015802a 0x417986d5007a 0x183c44c82f48067))) (q (q (w 0x20ec2678033006f 0x1212019c83d108a 0xcc41c803d8986 0x1f441b40338392) (w 0x211403684cf002a 0x32b2021c4cf002e 0xda036c3eb038e 0x211441d84cf0086)) (q (w 0x5c00a8033107a 0x175c09b80ea802b 0xce00084c3108a 0xb6c31d862b0c71) (w 0x130c019860f0172 0x1d7c3bf80151072 0x5c422883d05e6 0x5602e81290392))))) (q (q (q (q (w 0x9da019c46b112d 0xba01bceed0cba 0x2f2409f4015802a 0x19540478c34805f) (w 0x425b89050112 0x9d40d481688087 0x38412084b90e36 0x21d43b789bb1cd6)) (q (w 0xe540178c710086 0x1c5c4e089b906f6 0x4fc18383e90cd2 0xb9c150817101da) (w 0x5fc3fd8839002e 0x5fc46080150862 0x12f46d04043802a 0x5c408f87e700fb))) (q (q (w 0x400b80150086 0x18747784085805e 0x5402180850162 0x5dc0bd80d2810b) (w 0x21400a80430252 0xec40798ee68123 0x2441f484ad02d6 0x10e0218015010a)) (q (w 0x1c0201fc03f0189 0x20c04083fb08f2 0xc42040c4ab033e 0x12a4215837d0496) (w 0x1c5c179877f07be 0x1b843bb8733027e 0x20412581b2810b 0x24ac399808514aa)))) (q (q (q (w 0xcec09f8717156a 0xe0452a8080810b 0x141a040c33b197a 0x2b64040c081010a) (w 0xcec01f88770a82 0x5fc43887fb10c6 0x286409f87171256 0x10141ec4085860e)) (q (w 0x962048c0010666 0xc42058c3270736 0x1c74354825d08f2 0x10fc05880b98972) (w 0x2c62a084ab0952 0x38656c808f1ca5 0x246000809107ae 0x91c180803301cd))) (q (q (w 0x103420382851712 0x1504214809107ba 0xf5c19980e08067 0x225a048c00107a6) (w 0x10f4180825908f2 0x2441ee8407050a 0x2c41bd803307be 0x5fc0b8855f0112)) (q (w 0x19a4179877f0ebe 0xc1c50c813f0e2e 0x1c7a019c0010a82 0x95a044c4b904d2) (w 0x10fc05c857d0736 0x1dfc3af84ab0952 0x24609f871705e6 0x5a43808011133d))))))) (q (q (q (q (q (q (w 0x7ea058c47908c2 0x225c2ec895b0372 0x1fec21480b1118e 0x11bc04440b190e2) (w 0xce404440b988f2 0x2e446384630892 0xdfc1c280b107be 0xcc28588750122)) (q (w 0x24143b580c502e2 0xbcc3bf817f10e2 0x286409f8ab50cd2 0xb9c3b88541060e) (w 0xfc43b8015002e 0x5c1738043010a 0x540bf88c10ee2 0x5c03e811e8067))) (q (q (w 0x40198015018a 0x3140bd8020807f 0x8600080150066 0xcec0cf84a308d1) (w 0x10c06985c88087 0x5dc0bd815f0252 0x4fc55a803f0066 0x6240664043802a)) (q (w 0x11ac254837b07f6 0x10840b684fb095a 0x1c5c062816b079e 0xa1203ec001027e) (w 0x11ac1ee88970602 0x5ac261803509f2 0x20201ac0010a82 0x227409f87171256)))) (q (q (q (w 0x6a040c3071432 0xbcc3af80c5006a 0xfc010804300fa 0x6e00b80150066) (w 0x16d2010c14701fd 0x1a404a841300f2 0x12c4145853f0a82 0xccc19c842b0042)) (q (w 0x10d4170846500f6 0x1c5c0528c71085e 0x4fc183877f156a 0x5c42781c105e6) (w 0x215c4258475120a 0x202010c0150036 0x286442981910a82 0x704017830700fa))) (q (q (w 0x844278857109a 0x5400d8ae71092 0x13c062401b802e 0x400a80210036) (w 0x6c062816b00ee 0x37a00ac0150042 0x6e062816b00ee 0x860008b0f0029)) (q (w 0x8d2019c001161d 0x59a01ac293044a 0xbc41b403f8106 0x41864043907a) (w 0x1e60368162809f 0x94c19d832308cd 0x136c1f180c9007e 0x4fc3918669156a))))) (q (q (q (q (w 0x1fd441e883705e6 0x12d401083831076 0x46c09282728043 0x74406b407d8a02) (w 0x1f40164081835a 0x1f60008056805b 0xe0c3d38529057d 0x58c79e85c916ae)) (q (w 0x56c000813f0cd2 0x6b406a40858002 0x204029408983a2 0x174332804b0242) (w 0x8f41638307010e 0xcd406d87c28103 0x2d5c04a82530f4e 0x3243fa883b09b6))) (q (q (w 0x20dc01f813f0cd2 0x19a404283831072 0x1540f140a5827e 0xfc06484db04ea) (w 0x20e441b848307c6 0xe0c41d87f5108a 0x4fc3918669014a 0x9ea02ac08505e6)) (q (w 0x8f46b681210112 0x11ac00982d10f86 0x66c0c3818d0166 0xc1c332813f156a) (w 0x474481c90096 0x17406188c0810b 0x21c02e8e89010a 0xcda042c0550a32)))) (q (q (q (w 0x22600080870a1e 0x2160008b0f0109 0x22617083330111 0x1f6c018882712aa) (w 0x4fc334881f14fa 0x296007808500aa 0x222058c2b714cd 0x209c05887c108ee)) (q (w 0x29453e87db0062 0x21440f813f0cd2 0x40ad8055001e 0x156722886e8063) (w 0x5ac18d822b0721 0x2d46b68291010b 0x3c03a83070cca 0x212052c0950062))) (q (q (w 0xc405280858566 0x4a410240a5812a 0xc403a816b0163 0x10441d740b3801e) (w 0x61a05ac08f1c02 0x61c3ee40b98002 0x1e9c0ba816f0f86 0x4040e440cd8002)) (q (w 0x13e451d842481a7 0x33d43ee40d58002 0x35e0ba816f0f86 0x11ac27b82bf0299) (w 0x2cc06b87a70a4e 0x4018816b014a 0x39b467a80228063 0x52c15883128047)))))) (q (q (q (q (q (w 0x21d2052c039015e 0xc40ad40af82f2 0xa4418e40318002 0x36e2358dc28167) (w 0x6ec0438013133d 0x9e206fc3071432 0x77c0db83990166 0xc1c33282170432)) (q (w 0x8ac5628d928167 0x10d403d816b0166 0x4a404a800f00ea 0x23c05040b38706) (w 0x9ea047c0010826 0xc1c33280871a1e 0x3861488a668143 0x3a9417f8cf50f85))) (q (q (w 0x38a419882530742 0x20f43fa883b0376 0x20e4007881f0062 0x9e2071c7230166) (w 0x3cf426d80e301c2 0x12c1da813f0cd2 0x2104179808700ba 0x2cc40f83070cca)) (q (w 0xe943e140e1801e 0x386059883901c2 0x38441b806d0a29 0x20e43fa883b00ba) (w 0x19a417987231082 0x8c059813f1256 0x3cf2070c0b31072 0x4fc33482f91232)))) (q (q (q (w 0x6dc13c829112d2 0x21c03d822d0432 0x2cc40f83070cca 0x8c04a80e1001e) (w 0x1f0a011c0b31072 0x61c4228cc90466 0x20f40118f3d0202 0x3c09f8669103e)) (q (w 0x3692059c0010062 0x68c070c3c304c6 0x20dc5ab80950f4e 0x8c09f86690166) (w 0x55a059c3831082 0x219c437803b00aa 0x66c762403b90d6 0x2cc02e80230392))) (q (q (w 0x2ce135897280ab 0x5ac06680db0a4d 0x814069826a819b 0x1d40b580230c86) (w 0x4018800f00aa 0x3360118055019a 0x2c441e8b87106d 0x5ac066813f156a)) (q (w 0x3c02a80750062 0xf455c8a808163 0x2c404a816b016a 0x8a05ac02300aa) (w 0x33602a816b01c2 0x2902069c0d70f4d 0x2bb403f842b0f5e 0x12b421a8acf07be))))) (q (q (q (q (w 0x4a40c0817306a6 0x28dc01d8ea701aa 0x1c5c55a866902d6 0x2864179877f027e) (w 0x86a01dc001060e 0xe640ef89f70ed2 0x10d403d8ab705b6 0x34c01d803d0392)) (q (w 0x5ac0118057019a 0x2c4007805500ea 0x25400080b50062 0x25402a816b1cf6) (w 0xc600084f48047 0x28da01dc00107b1 0x458a403d8002 0x15e0008acc80ab))) (q (q (w 0x338a03fc001102d 0x445b40b18002 0x33600084bc816b 0x271204dc0010135) (w 0x403240d38002 0x356000815880cb 0xfea000c001079d 0x1fc04a40d788d6)) (q (w 0x36e5c2809480ff 0x252070cc890129 0x188c04a40e39bb2 0x196032809481cf) (w 0x252075c9250129 0x17c04a40ed87ca 0x11e023809480bf 0x252037c06f0129)))) (q (q (q (w 0x43c04a40f195e6 0x3d67b1809481e7 0x252047c08f0129 0x19c04a40a18142) (w 0x216042809480cf 0x2560b582550189 0x11ea07bc0230029 0x3fe18288e90046)) (q (w 0xf541fa81fd0545 0x35b402981c103a2 0x18bc05a8b0d09be 0x1fdc41a85ff04e2) (w 0xc1424d8023109a 0x64c26f40b581ee 0x31c41fd846b09a6 0x241431883ab016a))) (q (q (w 0x8c427884b01fe 0x6ec06040b581ee 0x1040b1816704ee 0x126c474883d1082) (w 0x9e46b681ad060a 0x3061da83050936 0x10c417280130229 0x12c29384730246)) (q (w 0x20e4420816302ce 0xbcc39187f51076 0x22c41da830511d2 0x3dc03e830511d2) (w 0x4c01180208027 0x5fc460825a8027 0x8c009808b016a 0x2c3426382ca8097))))))))) (q (q (q (q (q (q (q (w 0x1dac46b804b09be 0x4e07b80230026 0x12e28b85110b81 0xa543e181951e79) (w 0x1a6418288e90182 0xe0c00980f701fe 0x6b41a340438086 0x59c02981630022)) (q (w 0x8dc0d0836d05ba 0xc14335849b11d2 0xc1c4e0823d0096 0x10c008c2370526) (w 0x3b92021c55f01fe 0x124c50f813d00aa 0x8c0218053812a 0x3dc03e801301ee))) (q (q (w 0x1f0c14a80408027 0x10e0f480b90f4e 0x214c76380830091 0x4fc495884d1096) (w 0xed454485ca8093 0x15615080f70026 0x15602a807d01ed 0x33c2041c499011d)) (q (w 0x554009408f8072 0x3dc03e82a100aa 0x15601180170027 0x2e4a05ac94104f1) (w 0x4a060c3071382 0x22a009c0550066 0x1de42ee40558046 0x119422281a90506)))) (q (q (q (w 0x10c4060816702c6 0x4fc55a830511d2 0xcf441e87f50bfe 0xe0c07b8013107e) (w 0x270401184368117 0x3982060c013060e 0x3b7c17380550a02 0xc1c4e080230116)) (q (w 0xb444240558026 0xc243a68a191002 0xc1c4e0823d0096 0x40606c8868805b) (w 0x10643e680b90fcd 0x72205cc51b052a 0x20d400a805d0086 0x10e02a88410046))) (q (q (w 0x12ac1e0843f0651 0x198c028804d197a 0xe042b1857f0d3a 0x24ac02188370e1e) (w 0xc243a6813f0e2e 0xcf441e883b0fea 0x1b544208035107e 0x8c41a801305e6)) (q (w 0x8f400880c08087 0x66403b404d8086 0x2e44dd804c80a3 0x15418389c10182) (w 0x10da026c043047a 0x1de18389c1047a 0x2e63ff81011115 0x28643b1817301b1))))) (q (q (q (q (w 0xc1c4e0823d0096 0x2e407b85ff005a 0xc1c4e0823d0096 0x4c021804d00ee) (w 0x14c00a402d8046 0x5601680550046 0xcc00a8023002d 0x38341b04015802a)) (q (w 0x142a00bc0150026 0x4c07b80170156 0x11ac0444015802a 0x3dc00a802100c6) (w 0x4400bc8390046 0x51407782728023 0x2864182866b0a02 0xc1c4e0823d0096))) (q (q (w 0x20400b40218526 0x1ddc3718358805b 0x14040108de5035a 0x146c1498011005a) (w 0x270450c85ff0b1e 0x8f407b8015060e 0x3dc03e80ff002e 0x30ec1488a6e8023)) (q (w 0x85406381b70bda 0x2d434a40178a9e 0x1afa010c8390f86 0xad401080171446) (w 0x29fc537846b0522 0x14d40db83330bda 0x17cc0098215018e 0x5e00a80f70a9e)))) (q (q (q (w 0x22c1f88de706c1 0x3dc00a80130a16 0x287c5dd40218022 0x842f9854f0dae) (w 0x4607b80150022 0x4402a802300a5 0x4c28584c901ee 0x4cc51f402181ee)) (q (w 0x31c29a84e7014e 0x5ac0098215002e 0x842a785f30022 0x1dca008c01501ee) (w 0x2aa009c32b08a6 0x342008c0210022 0x241a00ac4210932 0x4407e4017804a))) (q (q (w 0x8e02780f68043 0x2c41a740218042 0x8c03a402581a6 0x1f32008c0210022) (w 0x42010c7c7170e 0x11400840238572 0x10e1358096805b 0x42022c2490021)) (q (w 0x74c008404b849e 0x1561768010809b 0x42031cc550021 0x4bc0084077859e) (w 0x22609680108103 0x42045c2d30021 0xb5400840b585ae 0x30617780108173)))))) (q (q (q (q (q (w 0x42063c2d90021 0xba400840d18552 0x3be164801081b3 0x4207bc2cd0021) (w 0x1c2c00840fd97ba 0x40660a801081ff 0x79a082c28f0021 0x38400841098046)) (q (w 0x43e3a8801081c3 0x4208ac41f0021 0xda4008411b98de 0x4966b780108243) (w 0x42094ce550021 0x2784008412d879a 0x4d63338010825f 0x42085c10b0021))) (q (q (w 0x16c00841379b16 0x4e6522801080b7 0x420a2cbbd0021 0xe1c008414790ba) (w 0x53634980108297 0x42046c08d0021 0x17c00840ed81da 0x11e023801080bf)) (q (w 0x420a7c3730021 0x3cc008406180c2 0x5461ae801081e7 0x420a9ceb90021) (w 0x33c00840a38146 0x3d607a8010819f 0x420aac1f10021 0x7540084157833a)))) (q (q (q (w 0x56e011820082b3 0xda008c91f0021 0x1ec08340238046 0x126c474816704f6) (w 0x41e6498286806f 0x9c4ad84871095 0x22245a6886e82bf 0x1720b0c46508ea)) (q (w 0x3fc0d3416d94f6 0x4ec3f988290fb6 0x1b6c16d80c102da 0xccc04940ff860a) (w 0x3fc0a888d101a6 0x24e031802d029a 0x3043f784b3034d 0x4ee402888105b6))) (q (q (w 0xb40498857025a 0x235c060812c8127 0x87406d4151805a 0xfe41f687ad036e) (w 0x21dc4ad884b0082 0x5440168093104e 0x4b2020c1450086 0x24e021802d01fe)) (q (w 0x224c464807910dd 0x24ac0498881100a 0xbcc09f88e90e46 0x1a203cc041060a) (w 0x2bc63882e7001a 0x18c020802d00f2 0x136c01a8324801b 0x21ec41380df0192))))) (q (q (q (q (w 0x1b6c013884b10e6 0x54401ac30511d2 0x360420584010afe 0x3443b886310ea) (w 0x10402181df00c6 0x106038800d828a 0x1ec06984751c65 0xc14474814d02ca)) (q (w 0x352034c13f156a 0xb840b4833300f6 0x23a403cc47500c6 0x22ec0524093860a) (w 0x2fc0f2806f004a 0x18c08c809300be 0x1e43b8406f82d6 0xc14474804100de))) (q (q (w 0x1be0a6800d0232 0x2a203cc14701c1 0xac2548113095a 0x3ac004823904be) (w 0x16c097808b0202 0x53409f80ff0e2e 0x15e403c837b008e 0x46403481190542)) (q (w 0xae0378047001a 0x3fc02dc04d0115 0x1bc015814b008e 0x1a606180468057) (w 0xb446b80c100b5 0xae037802b00d2 0x16e415870f1049 0x55a034c6cf021d)))) (q (q (q (w 0x1dc2037c30511d2 0xac020802d0016 0x3b408d810c8017 0x11ac74b402b80c6) (w 0x34c44b802900f3 0x18bc01c80e50056 0x235c482895b0252 0x5ac43d802d0ed6)) (q (w 0x21dc006814d0082 0x56a015c00b10e6 0x8d40648221006a 0x136c36d88e913e6) (w 0xc2c06f895b1096 0x209c43a8027060a 0x218c439887b10ee 0x1ec0db8114806b))) (q (q (w 0x23a446d81650a46 0x1a427f83050616 0x22ac4398119006a 0xa84026403590ee) (w 0x10603180690116 0x21d46c0802f0121 0x235c0b880c10082 0x21cc08c802d0146)) (q (w 0xac01a886310e2 0x2c43b887b1156 0xaac09f400b801a 0x15e41bd81550232) (w 0xb92006c2a100c6 0x1ec06983330862 0x53418288e902ce 0x43a006c07d001a))))))) (q (q (q (q (q (q (w 0x27bc015c069020a 0x5742004035812e 0x21a43f085010022 0x219c0ef83071382) (w 0x1063f080c1016a 0x1040368b871109 0x58c218811d0c12 0x2ad44e0836f017a)) (q (w 0xc1c47487231256 0xd418282f3027e 0xd428584c9001a 0x36038800b001a) (w 0x18bc03f808f01e9 0x1340248c70809b 0x1dac46b89050fee 0x2c042817f05ce))) (q (q (w 0xb82036c00d02d6 0xe4199802900f2 0x534317802501a6 0x24143fb804918e2) (w 0x5fc03682e70ed6 0x2c006816b010a 0x4611d8010801b 0x58c4dd81191346)) (q (w 0x21cc005803980fa 0xc1c4e088e910ea 0x126006806f060a 0x1dac46b804d1209) (w 0xd4024816b0016 0x48201ac00b005a 0x1417281f70862 0x94199801f0052)))) (q (q (q (w 0x160a6862f01a6 0xb941ad83e10549 0xcec21383fb033e 0x241400288631b02) (w 0xd443a80270ed6 0x21cc43887fb0092 0x16005800d10ee 0x1403185850269)) (q (w 0x36150802a8017 0x46400fc0550259 0x712014c04300ba 0xa41da83210a52) (w 0x241201ac005012e 0x20c01a816b1d8a 0x1fc44274035800a 0x2e2024c8571092))) (q (q (w 0x46411d84750276 0x23a40b180a1017a 0x2e5404f404d860a 0x20944aa848307c6) (w 0xbcc39187f31066 0x1a02ec13f156a 0x59c02680bd0932 0x584215804900ba)) (q (w 0xc1409f88e9156a 0x1e01a8005005a 0x80c084870f0045 0x27cc6d1803f0192) (w 0x256c26d88e90936 0x57c182830b1096 0x218c43a802710f6 0x209c43988710ff6))))) (q (q (q (q (w 0x1e0058035000e 0x1824191803f04a5 0x47402083e308ca 0x1c8c2188123024e) (w 0x27041b78ab505e6 0x23a40b18119060e 0x21d2011c13f060a 0x23a401188730072)) (q (w 0x1f418389c1060a 0x1e0058035000e 0x2ad42ef8b87029d 0x109c24c813f07ba) (w 0x1dac46b890518e2 0x5ac0578ec505ce 0x140058035000e 0x23404d8046800b))) (q (q (w 0x2e02a808a800f 0x1404684e902a6 0xa8401582a100c6 0x92011c00500b2) (w 0x1c04d80d100be 0xff43f14007811a 0x24012815900f6 0x1940634009811a)) (q (w 0x26ec11d800901a2 0x21d443983071382 0x26ec09480108013 0x21cc43a800911ae) (w 0x23418389c1000e 0x1e0028023001e 0x2e840a281030251 0x1c3c73481df0fde)))) (q (q (q (w 0x17c444886f111e 0xc2c4f9813f0e2e 0x1c01180050186 0x21cc01788628013) (w 0x1402c80070012 0x32002c005009e 0x138c42840078166 0x46021801e8013)) (q (w 0x8e200fc05b1059 0x3d409c8e4700a2 0x98426188d48047 0x9e080808b0262) (w 0x452015c0630295 0x1200cc019003a 0xb400d4007800e 0x22a00dc029000a))) (q (q (w 0x8ec14889fd0292 0x4540db827b04f2 0xc1421a849b00f6 0x1d40b5811900c6) (w 0x314094801901da 0xa400381550056 0x5400b813c800f 0x11ac0a1401582d6)) (q (w 0x137200bc375019a 0x3bc422e811f01ae 0x5e062816b002e 0x2a0401e834d1b11) (w 0xc5c55b826704ca 0x5ac03b80f701ba 0x142c01480050296 0x5c0088043000e)))))) (q (q (q (q (q (w 0x1e00280290036 0x9c1e486330061 0xe2c50f81550046 0x15e46288137001a) (w 0xa84002800700c6 0x11ac19783ac801b 0xccc49f8c0516ea 0x1c05d80d30162)) (q (w 0x3409f8ab5000a 0x3212008c14d005a 0x26200bc0b901d2 0x13bc1b680210eca) (w 0x2400b82db0182 0xa043a681df003e 0x3409f8ab50cd2 0x260028011005a))) (q (q (w 0xdb410e80370535 0x2d411d82db086e 0xc140028009018e 0xb4006828113a6) (w 0x1854009400980e2 0x4aa006ca1f0c2e 0x24fc27885910aaa 0x29c0d280fd0986)) (q (w 0x140038097001a 0x1c03e8009005a 0x2401680528013 0x2a003c005000e) (w 0xa84274815300c6 0x1c002800300b2 0x1a415080588007 0xe0aa8003000e)))) (q (q (q (w 0x2600380450249 0x32c01280ad020d 0xc003808d00c2 0x36004807701a2) (w 0x223c441846b11bd 0x15ec2c680fb00ae 0x4405b863a8023 0x42c0ef8119001a)) (q (w 0xc64285d9000e 0x164002800901ee 0x540384003800e 0x240028003001e) (w 0x1140054003800e 0x1c02780070006 0xec66785388007 0x16099834b11a2))) (q (q (w 0x49403180ef0139 0x38c05c4007828a 0xea004c00701b2 0x2344078853900d6) (w 0x492005c1330696 0xc00580610096 0x2e0318215000e 0x442006c5510691)) (q (w 0x268a007c7df023a 0x45c54f872d0866 0x21a007c00f052e 0x6bc281800f00ce) (w 0x15ec099800d127e 0x12c31b84ad00c2 0x1c00182611bce 0x24031821503be))))) (q (q (q (w 0x494077823b0016 0x50406780608013 0x5446b89050932 0xc004816b1d8a) (w 0xc0558145000e 0x193a004c071000f 0x184044800b805a 0x18c10a8003000a)) (q (w 0x11ac04a80f8800b 0xb4088817f085e 0x4fc18387170232 0x1c0048005001b) (w 0x504030400580c6 0x235c48280890932 0x240b58ec5002a 0x2ac0038003000a))) (q (q (w 0x4a400540058006 0x24002800301ce 0x3cc11c400b800e 0xc0448081172e) (w 0x1c01680c5005a 0x32007c009000a 0x1c00780090016 0x12640448b968017)) (w 0x3b1400a800111ae 0x1c004816b0016 0x1cc00180ab000a 0x180330006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h11 h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h90 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4009,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2033,Z3086⟩,⟨⟨(R u15 Z315 15),Z4149,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1382,Z2236,Z3437⟩,⟨(R Z590 u11 11),Z1623,Z2499,Z3691⟩,⟨Z788,(R u45 Z1866 45),(R Z2778 u62 62),Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,Z2057,Z3117⟩,⟨Z379,Z1414,(R u45 Z2285 45),Z3496⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨Z822,(R u34 Z1922 34),(R Z2882 u55 55),Z3898⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4061,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1254,(R u34 Z2125 34),(R u127 Z3258 127)⟩,⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2370,Z3579⟩,⟨Z694,(R u43 Z1766 43),Z2652,Z3792⟩,⟨Z960,(R (R Z1982 u47 47) u55 55),(R (R Z2934 u59 59) u61 61),Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 (R u82 Z1323 82) 90),(R u43 Z2172 43),Z3327⟩,⟨Z489,Z1514,Z2462,Z3633⟩,⟨(R (R u15 (R Z746 u11 11) 15) u47 47),(R u34 Z1813 34),Z2719,Z3828⟩,⟨Z1032,Z2014,Z2994,Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4018 u23 23),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1094 18),Z2042,(R Z3092 u59 59)⟩,⟨⟨Z330,Z4156,Z330,Z330⟩,(R Z1389 u95 95),Z2261,Z3458⟩,⟨Z607,(R Z1631 u31 31),Z2525,Z3721⟩,⟨Z793,Z1881,(R u126 Z2787 126),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u23 23),Z2064,(R Z3122 u128 128)⟩,⟨Z395,(R u90 Z1424 90),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3517⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 (R Z1729 u2 2) 34),Z2629,Z3762⟩,⟨(R Z827 u79 79),(R u98 Z1938 98),Z2898,Z3903⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4067,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u90 Z1262 90),(R u34 Z2134 34),(R u63 Z3271 63)⟩,⟨(R u65 Z440 65),Z1478,(R Z2377 u109 109),Z3593⟩,⟨Z703,Z1782,Z2664,Z3800⟩,⟨(R (R Z964 u81 81) u84 84),Z1988,Z2941,Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u90 (R u82 Z1331 82) 90),(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3337⟩,⟨(R u90 Z501 90),(R u126 Z1530 126),Z2468,Z3641⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R Z1046 u23 23),Z2018,(R u90 Z3001 90),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4025 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1167,Z2046,(R Z3096 u59 59)⟩,⟨⟨Z342,Z4162,Z342,Z342⟩,Z1394,Z2267,Z3464⟩,⟨Z614,Z1649,(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨Z814,Z1905,Z2870,Z3882⟩⟩,⟨⟨⟨Z146,Z4047,Z146,Z146⟩,Z1228,(R u45 (R u43 Z2076 43) 45),(R u126 Z3222 126)⟩,⟨Z401,(R u90 Z1432 90),(R u45 Z2331 45),Z3546⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3771⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u90 Z1268 90),(R u98 Z2152 98),(R Z3290 u62 62)⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),Z2446,Z3602⟩,⟨Z711,(R (R Z1798 u97 97) u107 107),Z2679,Z3806⟩,⟨(R u18 Z972 18),Z1999,(R Z2960 u125 125),Z3936⟩⟩,⟨⟨⟨Z261,Z4133,Z261,Z261⟩,Z1341,(R u43 Z2227 43),Z3351⟩,⟨(R Z559 u79 79),(R u90 Z1538 90),Z2476,Z3670⟩,⟨(R u15 Z780 15),(R u98 Z1838 98),Z2745,Z3841⟩,⟨Z1069,Z2025,(R u127 Z3045 127),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4030 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),Z2053,Z3106⟩,⟨Z353,Z1403,(R Z2273 u107 107),Z3489⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),Z2594,Z3741⟩,⟨Z818,(R u34 Z1912 34),Z2876,Z3886⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,(R (R Z1234 u84 84) u86 86),(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z405,Z1447,(R Z2355 u62 62),Z3561⟩,⟨Z671,(R u43 Z1754 43),(R Z2643 u119 119),Z3786⟩,⟨Z926,Z1962,Z2920,Z3916⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4079,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1280,(R u98 Z2160 98),Z3321⟩,⟨Z459,(R (R Z1499 u95 95) u125 125),(R Z2457 u47 47),Z3618⟩,⟨Z720,(R u34 Z1802 34),(R (R Z2696 u84 84) u114 114),Z3816⟩,⟨(R u18 Z983 18),(R Z2009 u119 119),Z2965,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4138,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),(R u43 Z2231 43),Z3392⟩,⟨(R (R Z564 u79 79) u107 107),Z1606,(R Z2485 u128 128),Z3684⟩,⟨(R u15 Z784 15),Z1850,(R (R Z2752 u119 119) u125 125),Z3848⟩,⟨(R (R Z1074 u81 81) u86 86),Z2029,(R u127 Z3057 127),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2039,Z3087⟩,⟨⟨(R u15 Z318 15),Z4153,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1383,Z2240,Z3439⟩,⟨Z592,(R Z1628 u31 31),Z2511,Z3716⟩,⟨Z790,(R u45 Z1867 45),(R Z2779 u62 62),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,Z2059,(R Z3118 u128 128)⟩,⟨Z382,(R Z1420 u26 26),(R u45 Z2294 45),Z3500⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 (R u1 Z1668 1) 34),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨Z823,(R u98 Z1932 98),(R Z2883 u55 55),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4062,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R Z1256 u26 26),(R u34 Z2128 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),(R u126 Z2371 126),Z3582⟩,⟨Z695,Z1769,Z2653,Z3795⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),(R (R Z2935 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u90 (R u82 Z1325 82) 90),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3328⟩,⟨(R u90 Z491 90),(R (R Z1525 u26 26) u62 62),Z2463,Z3635⟩,⟨(R (R (R u15 (R Z747 u11 11) 15) u31 31) u47 47),(R u34 Z1814 34),(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨Z1033,Z2015,(R u90 Z2995 90),Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4019 u23 23),Z88,Z88⟩,Z1156,Z2043,(R Z3093 u59 59)⟩,⟨⟨Z332,Z4158,Z332,Z332⟩,(R Z1390 u95 95),Z2262,Z3460⟩,⟨Z608,Z1643,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨Z795,Z1894,(R u126 Z2793 126),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R u45 (R u43 Z2065 43) 45),(R Z3123 u128 128)⟩,⟨Z398,Z1426,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3521⟩,⟨(R u45 Z637 45),(R u98 Z1735 98),Z2630,Z3763⟩,⟨(R Z828 u79 79),(R u98 Z1942 98),Z2901,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u90 Z1264 90),(R u98 Z2145 98),(R u63 Z3272 63)⟩,⟨(R u65 Z443 65),Z1479,(R u127 Z2416 127),Z3594⟩,⟨Z705,Z1791,Z2665,Z3801⟩,⟨(R (R Z966 u81 81) u84 84),Z1989,Z2953,Z3932⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,(R u90 (R u82 Z1332 82) 90),Z2223,Z3339⟩,⟨(R Z507 u66 66),(R u90 Z1532 90),Z2470,Z3644⟩,⟨Z777,(R u98 Z1829 98),Z2732,Z3837⟩,⟨Z1063,Z2019,(R u126 Z3003 126),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4026 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z2047,Z3099⟩,⟨⟨Z345,Z4163,Z345,Z345⟩,Z1399,Z2268,Z3465⟩,⟨Z615,(R Z1653 u95 95),(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨Z815,(R u34 Z1906 34),Z2871,Z3883⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R (R Z1229 u84 84) u86 86),(R u45 (R u43 Z2077 43) 45),(R u126 Z3223 126)⟩,⟨Z402,(R u90 Z1433 90),(R u45 Z2333 45),Z3553⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z2640,Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4075,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u90 Z1271 90),(R u98 Z2154 98),Z3317⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),Z2448,Z3613⟩,⟨Z715,Z1799,Z2681,Z3808⟩,⟨(R u18 Z974 18),(R Z2005 u119 119),(R Z2961 u125 125),Z3937⟩⟩,⟨⟨⟨Z275,Z4135,Z275,Z275⟩,Z1343,(R u43 Z2228 43),Z3366⟩,⟨(R (R Z560 u79 79) u107 107),(R u126 (R u90 Z1539 90) 126),Z2479,Z3680⟩,⟨(R u15 Z781 15),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3842⟩,⟨(R (R Z1070 u81 81) u86 86),Z2026,(R u127 Z3049 127),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4031 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1181 u95 95) u119 119),Z2054,Z3111⟩,⟨Z363,Z1404,(R Z2274 u107 107),Z3491⟩,⟨(R u15 Z621 15),(R (R Z1657 u95 95) u128 128),Z2598,Z3742⟩,⟨Z819,(R u34 Z1916 34),Z2878,Z3891⟩⟩,⟨⟨⟨Z174,Z4057,Z174,Z174⟩,Z1235,(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z406,Z1452,(R u126 Z2367 126),Z3574⟩,⟨Z681,(R u43 Z1763 43),(R Z2645 u119 119),Z3787⟩,⟨Z937,Z1965,Z2921,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4085,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 (R u82 Z1316 82) 90),(R u98 Z2161 98),Z3323⟩,⟨Z472,Z1500,(R Z2458 u47 47),Z3619⟩,⟨Z722,(R u34 Z1810 34),(R (R Z2697 u84 84) u114 114),Z3817⟩,⟨(R u18 Z984 18),(R Z2010 u119 119),(R (R Z2990 u26 26) u62 62),Z3944⟩⟩,⟨⟨⟨Z300,Z4139,Z300,Z300⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),(R u43 Z2232 43),Z3395⟩,⟨Z565,Z1617,(R Z2486 u128 128),Z3686⟩,⟨(R u15 Z785 15),Z1852,Z2753,Z3849⟩,⟨(R u18 Z1077 18),Z2030,(R u127 Z3062 127),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z2040,Z3088⟩,⟨⟨(R Z323 u23 23),Z4154,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1387,Z2241,Z3452⟩,⟨Z597,(R Z1629 u31 31),Z2512,Z3718⟩,⟨Z791,(R u45 Z1872 45),(R u126 Z2781 126),Z3862⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1200,Z2060,(R Z3119 u128 128)⟩,⟨Z384,(R u90 Z1421 90),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3503⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2619 u55 55) u59 59),Z3760⟩,⟨(R Z824 u79 79),(R u98 Z1936 98),(R Z2884 u55 55),Z3901⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4063,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1259 u26 26),(R u34 Z2131 34),(R u63 Z3269 63)⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),(R u126 Z2374 126),Z3589⟩,⟨Z700,Z1778,Z2655,Z3797⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),(R (R Z2938 u59 59) u61 61),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 (R u82 Z1328 82) 90),(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3333⟩,⟨(R u90 Z497 90),(R u90 Z1527 90),Z2465,Z3637⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨Z1043,Z2016,(R u126 Z2997 126),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4020 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1158,Z2044,(R Z3094 u59 59)⟩,⟨⟨Z333,Z4159,Z333,Z333⟩,(R Z1392 u95 95),Z2265,Z3462⟩,⟨Z612,Z1644,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨Z796,(R (R Z1900 u97 97) u109 109),(R (R Z2802 u86 86) u114 114),Z3880⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,Z1217,(R u43 Z2067 43),(R u126 Z3220 126)⟩,⟨Z399,Z1427,Z2329,Z3524⟩,⟨Z650,(R u98 Z1736 98),Z2634,Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z2904,Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4071,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u90 Z1265 90),(R u98 Z2148 98),(R u63 Z3273 63)⟩,⟨(R u65 Z446 65),Z1481,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3595⟩,⟨Z706,(R (R Z1794 u97 97) u107 107),Z2673,Z3803⟩,⟨(R (R Z967 u81 81) u84 84),Z1995,Z2958,Z3934⟩⟩,⟨⟨⟨Z247,Z4111,Z247,Z247⟩,(R u90 (R u82 Z1334 82) 90),(R u43 Z2224 43),Z3341⟩,⟨Z541,(R u126 (R u90 Z1533 90) 126),Z2472,Z3651⟩,⟨(R u15 Z778 15),(R u98 Z1836 98),Z2733,Z3839⟩,⟨Z1064,Z2020,(R u126 (R u90 Z3004 90) 126),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4028 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),Z2051,Z3100⟩,⟨⟨(R Z347 u79 79),Z4165,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1400,Z2269,Z3467⟩,⟨Z616,(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨Z816,(R u34 Z1910 34),Z2872,Z3884⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,(R (R Z1230 u84 84) u86 86),(R u45 Z2083 45),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z403,(R u90 Z1436 90),(R u45 Z2336 45),Z3559⟩,⟨(R (R Z668 u79 79) u109 109),(R u43 Z1751 43),(R Z2641 u119 119),Z3774⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z1958,(R (R Z2910 u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,(R u98 Z2157 98),Z3318⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),Z2453,Z3614⟩,⟨Z718,(R u34 Z1800 34),Z2690,Z3810⟩,⟨(R u18 Z981 18),(R Z2007 u119 119),(R Z2963 u125 125),Z3938⟩⟩,⟨⟨⟨Z288,Z4136,Z288,Z288⟩,(R (R Z1363 u31 31) u59 59),(R u43 Z2229 43),Z3382⟩,⟨(R (R Z561 u79 79) u107 107),(R u126 Z1542 126),(R Z2482 u128 128),Z3682⟩,⟨(R u15 Z782 15),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3845⟩,⟨(R (R Z1071 u81 81) u86 86),Z2027,(R u127 Z3051 127),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4032 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2055,Z3112⟩,⟨Z377,Z1412,(R u45 Z2281 45),Z3493⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1658 u128 128),Z2604,Z3745⟩,⟨Z820,(R u34 Z1917 34),(R Z2880 u55 55),Z3895⟩⟩,⟨⟨⟨Z176,Z4059,Z176,Z176⟩,Z1248,Z2117,(R (R u126 Z3229 126) u128 128)⟩,⟨(R u1 Z411 1),Z1453,Z2368,Z3575⟩,⟨Z687,(R u43 Z1764 43),(R Z2646 u119 119),Z3789⟩,⟨(R Z938 u23 23),Z1971,Z2922,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4095,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 (R u82 Z1319 82) 90),(R u98 Z2163 98),Z3324⟩,⟨Z486,Z1502,(R Z2459 u47 47),Z3620⟩,⟨Z723,(R u34 Z1811 34),(R (R Z2699 u84 84) u114 114),Z3823⟩,⟨(R u18 Z985 18),Z2011,(R (R Z2991 u26 26) u62 62),Z3945⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4145,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1371,(R u43 Z2233 43),Z3432⟩,⟨Z584,Z1618,(R Z2487 u128 128),Z3688⟩,⟨(R u15 Z786 15),(R u45 Z1854 45),Z2756,Z3854⟩,⟨(R u18 Z1081 18),Z2031,(R Z3068 u107 107),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4017 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2041,Z3091⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,(R Z1388 u95 95),Z2242,Z3456⟩,⟨Z598,(R Z1630 u31 31),Z2513,Z3719⟩,⟨Z792,Z1875,Z2782,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1202,Z2063,(R Z3120 u128 128)⟩,⟨Z387,(R u90 Z1423 90),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3505⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1719 34),(R (R Z2620 u55 55) u59 59),Z3761⟩,⟨(R Z825 u79 79),(R u98 Z1937 98),Z2897,Z3902⟩⟩,⟨⟨⟨Z194,Z4065,Z194,Z194⟩,(R Z1260 u26 26),(R u34 Z2132 34),(R u63 Z3270 63)⟩,⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),(R u126 Z2375 126),Z3591⟩,⟨Z701,Z1779,Z2656,Z3799⟩,⟨Z963,Z1986,Z2940,Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 (R u82 Z1329 82) 90),(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3335⟩,⟨Z498,Z1529,Z2466,Z3639⟩,⟨(R (R (R u15 (R Z749 u11 11) 15) u31 31) u47 47),(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R Z1044 u23 23),Z2017,(R u126 (R u90 Z2998 90) 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4022 u23 23),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1161,Z2045,(R Z3095 u59 59)⟩,⟨⟨Z336,Z4160,Z336,Z336⟩,(R Z1393 u95 95),Z2266,Z3463⟩,⟨Z613,Z1646,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733⟩,⟨Z797,(R (R Z1903 u97 97) u109 109),Z2859,Z3881⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z1218,(R u45 Z2070 45),(R u126 Z3221 126)⟩,⟨Z400,Z1430,(R u45 Z2330 45),Z3525⟩,⟨Z652,(R u98 Z1739 98),Z2635,Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u90 Z1267 90),(R u98 Z2151 98),(R u63 Z3274 63)⟩,⟨(R u65 Z447 65),Z1490,Z2435,Z3596⟩,⟨Z710,(R (R Z1796 u97 97) u107 107),Z2678,Z3805⟩,⟨(R u18 Z971 18),Z1997,(R Z2959 u125 125),Z3935⟩⟩,⟨⟨⟨Z249,Z4112,Z249,Z249⟩,(R u90 Z1337 90),(R u43 Z2226 43),Z3343⟩,⟨Z546,(R u126 Z1536 126),Z2474,Z3661⟩,⟨(R u15 Z779 15),(R u98 Z1837 98),Z2736,Z3840⟩,⟨Z1065,Z2021,(R u126 (R u90 Z3010 90) 126),Z3959⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),(R Z4029 u23 23),(R Z113 u11 11),(R Z113 u11 11)⟩,(R (R Z1179 u95 95) u119 119),Z2052,Z3105⟩,⟨(R Z348 u79 79),Z1401,(R Z2271 u107 107),Z3488⟩,⟨Z617,(R (R Z1655 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨Z817,(R u34 Z1911 34),Z2873,Z3885⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4053,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1231 u84 84) u86 86),Z2100,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z404,Z1439,(R u45 Z2338 45),Z3560⟩,⟨(R (R Z670 u79 79) u109 109),Z1752,(R Z2642 u119 119),Z3784⟩,⟨Z917,Z1959,Z2912,Z3915⟩⟩,⟨⟨⟨Z218,Z4077,Z218,Z218⟩,Z1274,(R u98 Z2158 98),Z3319⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R Z2456 u47 47),Z3617⟩,⟨Z719,(R u34 Z1801 34),(R (R Z2695 u84 84) u114 114),Z3813⟩,⟨(R u18 Z982 18),(R Z2008 u119 119),(R Z2964 u125 125),Z3941⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4137,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R u43 Z2230 43),Z3385⟩,⟨(R (R Z563 u79 79) u107 107),(R u126 (R u90 Z1545 90) 126),(R Z2484 u128 128),Z3683⟩,⟨(R u15 Z783 15),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3847⟩,⟨(R (R Z1072 u81 81) u86 86),Z2028,(R u127 Z3055 127),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,Z2056,Z3113⟩,⟨Z378,Z1413,(R u45 Z2283 45),Z3495⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1663 1) 34),Z2610,Z3746⟩,⟨Z821,(R u34 Z1918 34),(R Z2881 u55 55),Z3896⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1251,(R u34 Z2122 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u1 Z414 1),Z1464,(R u126 Z2369 126),Z3578⟩,⟨Z693,Z1765,Z2647,Z3791⟩,⟨(R Z940 u23 23),(R (R Z1979 u47 47) u55 55),(R (R Z2933 u59 59) u61 61),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4097,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u90 (R u82 Z1322 82) 90),Z2166,Z3325⟩,⟨(R u90 Z488 90),Z1503,(R Z2460 u47 47),Z3632⟩,⟨(R u15 Z726 15),(R u34 Z1812 34),Z2700,Z3826⟩,⟨Z1023,Z2013,(R u126 Z2992 126),Z3946⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4147,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1381,Z2235,Z3434⟩,⟨(R Z588 u11 11),Z1620,Z2488,Z3690⟩,⟨(R u15 Z787 15),(R u45 Z1860 45),Z2757,Z3858⟩,⟨(R u18 Z1082 18),Z2032,Z3071,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
