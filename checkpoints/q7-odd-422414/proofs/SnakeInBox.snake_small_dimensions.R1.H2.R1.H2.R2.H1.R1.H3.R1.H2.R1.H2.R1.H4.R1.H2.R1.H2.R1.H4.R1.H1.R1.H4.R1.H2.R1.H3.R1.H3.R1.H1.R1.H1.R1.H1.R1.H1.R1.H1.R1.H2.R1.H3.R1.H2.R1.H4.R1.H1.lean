import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2483903 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128655075131446) (lf 90119) (lf 90119)) (lf 12416524455) (lf 14564335817) (lf 139104127639757)) (node (lf 1140973575) (lf 792729753094504590) (lf 133605092909203) (lf 66528238829624)) (node (lf 5838659591) (lf 1499191) (lf 136903762043081) (lf 3350935)) (node (lf 1745010702) (lf 68723570860085) (lf 1941733) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 6241755211) (lf 7248609328)) (node (lf 360314359609671692) (lf 97318524526737) (lf 14564368533) (lf 68726725247036)) (node (lf 396347555212083220) (lf 101167352037526) (lf 14966939803) (lf 3293523)) (node (lf 1368227) (lf 851282596235411612) (lf 127008828350631) (lf 117658213859356))) (node (node (node (lf 92919001325703) (lf 126458870415456) (lf 92919001325703) (lf 92919001325703)) (lf 8633913990596238000266) (lf 5369315398) (lf 133605831098546)) (node (lf 5570224147) (lf 100617462112403) (lf 122609976631495) (lf 3293443)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 1843423) (lf 3342701)) (node (lf 30239724216359) (lf 1876169) (lf 136904835915977) (lf 14362632278))) (node (node (node (lf 11476787339) (lf 133056342933606) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 123709085524113) (lf 139104664576181)) (node (lf 10182981059645553156114) (lf 7852171315) (lf 48934106505241) (lf 3162407)) (node (lf 1286173) (lf 32989308600346) (lf 1859683) (lf 9664225296)) (node (lf 127005875364007) (lf 127008023044231) (lf 130307900137643) (lf 117659421818926)))) (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15638012041) (lf 1135037413930598604)) (node (lf 122891) (lf 1071952929991475342) (lf 5973385299) (lf 136905574121688)) (node (lf 100615582834835) (lf 30239992635415) (lf 123709622493337) (lf 3260741)) (node (lf 1745010702) (lf 8389107765) (lf 57731273482279) (lf 15369175064))) (node (node (node (lf 13355786375) (lf 16643981379) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 7315628109) (lf 64329148555315)) (node (lf 114909770817679) (lf 32439284441139) (lf 48934106587207) (lf 16980541628)) (node (lf 101715631349911) (lf 3825655849) (lf 14899822746) (lf 3244381)) (node (lf 10773348927599370633250) (lf 4026990640) (lf 1044962122311188646) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 3020251149) (lf 1712209) (lf 66528306159669)) (node (lf 10403094675) (lf 102816619585683) (lf 999917878962176150) (lf 3293449)) (node (lf 3959660571) (lf 136901614280857) (lf 53332555800657) (lf 3309941)) (node (lf 56628540203047) (lf 125358554317000) (lf 1117020815994978472) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 123159329702032) (lf 136905641074869)) (node (lf 954862087250813074) (lf 4094074901) (lf 66526426865689) (lf 3162411)) (node (lf 414364153013288980) (lf 103916399583387) (lf 106994141370980030466244642) (lf 15369109520)) (node (lf 8486322024707362447522) (lf 1646665) (lf 1071986469458690218) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 8560118009301034123400) (lf 7181262859) (lf 16040943791)) (node (lf 385039) (lf 3288719401) (lf 7852466261) (lf 136904768684216)) (node (lf 118209782161559) (lf 30239925518358) (lf 136904298930329) (lf 3293511)) (node (lf 123705863905425) (lf 95509714816837451367415836) (lf 57181517430822) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 13758980237) (lf 63779392602162)) (node (lf 7674638247921714299016) (lf 32439284424723) (lf 48384350765126) (lf 1958111)) (node (lf 119307280490633) (lf 66524279136281) (lf 53332555767837) (lf 3260771)) (node (lf 1417385) (lf 581699) (lf 8121032807) (lf 138548935098396))) (node (node (node (lf 5033287691) (lf 15705350250) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 663625) (lf 66528305913909)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1777753) (lf 3244315)) (node (lf 102814874558611) (lf 1531963) (lf 6510280784) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 58830516477995) (lf 16241680498))) (node (node (node (lf 112709673787531) (lf 138555109113976) (lf 112709673787531) (lf 112709673787531)) (lf 26391433527334) (lf 12470386349580669698066) (lf 9298262528114529304756)) (node (lf 1677910023) (lf 12685058227) (lf 66526426767385) (lf 3326251)) (node (lf 103914386186389) (lf 103366643826842) (lf 1089999767986790562) (lf 136349106503696)) (node (lf 1384489) (lf 5973352521) (lf 1941613) (lf 138550143057966)))) (node (node (node (node (lf 1006706695) (lf 136351925076026) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 15772246155) (lf 7315726385)) (node (lf 1187857) (lf 401453) (lf 14564368595) (lf 68726792364093)) (node (lf 963870386017198226) (lf 100617327796375) (lf 9150562459341049888920) (lf 3244363)) (node (lf 319523) (lf 139100906021037) (lf 128108608643239) (lf 95667980976156))) (node (node (node (lf 9740205152083120300038) (lf 136353804124246) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361715851) (lf 1062963875027697804) (lf 133605898215603)) (node (lf 1204243) (lf 92484965266054652776169490) (lf 122610110882003) (lf 3195139)) (node (lf 7969714099905612644488) (lf 8120639529) (lf 68725718556701) (lf 3309929)) (node (lf 1876141) (lf 630857) (lf 66527500754985) (lf 12215148598))) (node (node (node (lf 9597722763) (lf 16644874360) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 6510223437) (lf 139104933028083)) (node (lf 14161436819) (lf 8929061901273685835922) (lf 53332287348809) (lf 3227941)) (node (lf 12550643867) (lf 32439015923739) (lf 123709958062240) (lf 10939924496)) (node (lf 127005338443943) (lf 98531217821732469624815622) (lf 58830449360938) (lf 16912769148))) (node (node (lf 918828891648401546) (lf 131403519221931) (lf 16309199059) (lf 66528305946681)) (node (lf 3691175955) (lf 12416622741) (lf 119311441764505) (lf 3326259)) (node (lf 846764701413228684) (lf 4094124085) (lf 893029) (lf 10939990040)) (node (lf 3288670217) (lf 14027399367) (lf 68726792478765) (lf 123157516910646))))) (node (node (node (node (node (lf 286731) (lf 133053121708086) (lf 286731) (lf 286731)) (lf 11342766217) (lf 15638077641) (lf 139104127639725)) (node (lf 3154255887) (lf 1071953480082866342) (lf 16309182611) (lf 66527433523256)) (node (lf 5838921751) (lf 31339772796967) (lf 119311441666201) (lf 3178821)) (node (lf 213014) (lf 68723570860077) (lf 2007269) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 90067113590792198824411146) (lf 6241787981) (lf 7248412720)) (node (lf 360314359609655304) (lf 97318524493969) (lf 16443416725) (lf 139104664527037)) (node (lf 396347555212083208) (lf 100617260679318) (lf 14161633435) (lf 3342675)) (node (lf 1400995) (lf 1135011022429913260) (lf 131407143297191) (lf 123155772080156))) (node (node (node (lf 92919001391241) (lf 128657893703776) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 5369315342) (lf 2007157)) (node (lf 3422773267) (lf 133602945179827) (lf 118211661586583) (lf 3326211)) (node (lf 1269787) (lf 101717107875993) (lf 15101321431) (lf 3285391)) (node (lf 56628003282983) (lf 1745101) (lf 136904835915945) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 123159329734856) (lf 134706483601589)) (node (lf 86321931657363) (lf 4094107701) (lf 66526426882073) (lf 3211559)) (node (lf 33537051025421) (lf 32438948806682) (lf 63229100089443) (lf 117657408552976)) (node (lf 127005338427527) (lf 126458200129735) (lf 131407411962059) (lf 123156980039726)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 8560262142083443769480) (lf 1067481769849749676)) (node (lf 3154239495) (lf 1450033) (lf 6241820755) (lf 136905574121656)) (node (lf 118207768879251) (lf 30790016974886) (lf 136903762026649) (lf 3293509)) (node (lf 88521223381137) (lf 4094009373) (lf 56631493189671) (lf 126454038577176))) (node (node (node (lf 10134610055) (lf 16912449603) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 6241755149) (lf 64329148424243)) (node (lf 114910844690577) (lf 63225610018867) (lf 48934106587159) (lf 16980476092)) (node (lf 119307817394327) (lf 3825655833) (lf 14094516378) (lf 3342685)) (node (lf 1384611) (lf 491576) (lf 1071984270166769830) (lf 128653330300956))) (node (node (node (lf 1812045835) (lf 15435874405) (lf 1812045835) (lf 1812045835)) (lf 7315234859) (lf 6510223437) (lf 68727329415253)) (node (lf 12013707411) (lf 133603213631667) (lf 972895731106496662) (lf 3178773)) (node (lf 3959644179) (lf 136901614182553) (lf 53332488683600) (lf 3342709)) (node (lf 56628003266567) (lf 1630279) (lf 1925227) (lf 15436374118))) (node (node (node (lf 7453250302387237781643) (lf 138554169589866) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189349391) (lf 1728595) (lf 139104664330421)) (node (lf 954862087519248530) (lf 7852236853) (lf 66526963769417) (lf 3195179)) (node (lf 414364153013288972) (lf 102816351084699) (lf 133606435250403) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 5436416071) (lf 1071986469458493610) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 12175328511995280900106) (lf 16040911023)) (node (lf 96216999387275) (lf 3288719377) (lf 5973385237) (lf 2072701)) (node (lf 118209782145171) (lf 101717107957927) (lf 136903761928345) (lf 3342663)) (node (lf 88521156264080) (lf 103916399665309) (lf 56631426072614) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 129204227498123) (lf 15906513101) (lf 63228495937586)) (node (lf 7674638256168252850316) (lf 63225878470707) (lf 48384350765078) (lf 1949918)) (node (lf 119307817394313) (lf 3825639449) (lf 68725987057741) (lf 3309923)) (node (lf 1482921) (lf 614467) (lf 7047274569) (lf 11677319203))) (node (node (node (lf 2885902347) (lf 16241279077) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 794705) (lf 112434528969722038816768052)) (node (lf 14161207443) (lf 8929061901273753084066) (lf 53332287348821) (lf 3326235)) (node (lf 10537361555) (lf 33539064487979) (lf 123710025179345) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 6912925767) (lf 59380809351242) (lf 16643981347))) (node (node (lf 112710479093899) (lf 26391433527310) (lf 12470512450370236071954) (lf 9298276040562678857908)) (node (lf 3691192343) (lf 12148170901) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 6936696433977169445004) (lf 103366643761306) (lf 1876069) (lf 138548129792016)) (node (lf 3288670247) (lf 7047094345) (lf 8389501035) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 128656552321162) (lf 7315529777)) (node (lf 44533509398543) (lf 3288670225) (lf 16443416787) (lf 68727262249052)) (node (lf 963870385950048390) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3342667)) (node (lf 352291) (lf 139100906021021) (lf 128108608413863) (lf 100066027552796))) (node (node (node (lf 9740205152083657170950) (lf 138552827412566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167022219) (lf 5436432399) (lf 134156727894226)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 119311441748167) (lf 3227907)) (node (lf 7969822190145161576596) (lf 8120639513) (lf 68725718491165) (lf 3342697)) (node (lf 1876149) (lf 11953940565911115726914) (lf 8121032777) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 16912449637) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 6510223433) (lf 136905641320661)) (node (lf 7748434236364146507923) (lf 1482805) (lf 66526963769431) (lf 3260709)) (node (lf 12550627475) (lf 270248416591036442) (lf 123709957996704) (lf 95667175669776)) (node (lf 100616656707719) (lf 127008023060679) (lf 131407546245323) (lf 100067235512366))) (node (node (lf 918828892453707914) (lf 96218744414351) (lf 14295916691) (lf 66527500640313)) (node (lf 5838659603) (lf 16443187381) (lf 123709622509769) (lf 3211577)) (node (lf 846763051944411276) (lf 4094124077) (lf 958565) (lf 95667712540696)) (node (lf 7046832169) (lf 14564270279) (lf 8389501005) (lf 12214640694))))) (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 15637749927) (lf 14027399305) (lf 130307900154029)) (node (lf 139279) (lf 1071953480082866318) (lf 1089988771796639890) (lf 136905641238745)) (node (lf 47832446984199) (lf 31339772796951) (lf 136903762043033) (lf 3195205)) (node (lf 213006) (lf 68723570860061) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 15704342595) (lf 10134560903) (lf 10134560903)) (lf 90068884478223274941366282) (lf 7315529805) (lf 6979977264)) (node (lf 79724190736521) (lf 97318323159184) (lf 1098997070630109332) (lf 16980541676)) (node (lf 101715094462613) (lf 1515577) (lf 14899888330) (lf 3211609)) (node (lf 1466531) (lf 1135011022027194524) (lf 1071984270166999238) (lf 10469810204))) (node (node (node (lf 110511187435657) (lf 133055940280416) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 5369282574) (lf 68727597867123)) (node (lf 5570256915) (lf 102816485367955) (lf 122609976533143) (lf 3350935)) (node (lf 1946378259) (lf 136901614297257) (lf 1827031) (lf 3178869)) (node (lf 56628540153895) (lf 1876173) (lf 136904835670185) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 114912656949392) (lf 139104933028053)) (node (lf 99516339658901) (lf 3825639445) (lf 66526963769429) (lf 3309863)) (node (lf 51131384569883) (lf 103916399648939) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 127005875298439) (lf 117661167575174) (lf 129207851638955) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 1663051) (lf 1135037413527748780)) (node (lf 122887) (lf 3288719405) (lf 7852433491) (lf 136905573990584)) (node (lf 100615582834823) (lf 30790016974870) (lf 136904298930377) (lf 3342661)) (node (lf 123705863938201) (lf 8389107757) (lf 57181517660230) (lf 128653061865496))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 14027432139) (lf 63779392733266)) (node (lf 6493974569610265067656) (lf 32439150206995) (lf 48934106488855) (lf 139104597409980)) (node (lf 101715631349909) (lf 8120639543) (lf 122059885199514) (lf 3318163)) (node (lf 1417379) (lf 491568) (lf 1071983720075411622) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 663629) (lf 68727329415221)) (node (lf 14161191059) (lf 133602945163411) (lf 999917878962077846) (lf 3277077)) (node (lf 3959644171) (lf 1116994424628740264) (lf 6510313560) (lf 3252619)) (node (lf 56628540137479) (lf 5839069255) (lf 59930565173323) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 136355683172466) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 63227757764691) (lf 9298276040563618513108)) (node (lf 1237015) (lf 4279914871868140961812) (lf 53332287234073) (lf 3244331)) (node (lf 88521223397525) (lf 846779546229620890) (lf 1053968771944571042) (lf 128652524994576)) (node (lf 8486322021408760414342) (lf 5973286983) (lf 1062978719843958954) (lf 133052584837166)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 15772262603) (lf 131407344877742)) (node (lf 96216999387271) (lf 401455) (lf 7852499029) (lf 68727329366109)) (node (lf 118209782145159) (lf 101717107957911) (lf 9150593986187843240136) (lf 3162443)) (node (lf 123156108116120) (lf 139100906021045) (lf 131407277777123) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 128657222615126) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 14027432077) (lf 134706483716275)) (node (lf 7674638256168252850312) (lf 63225610002451) (lf 48384350666774) (lf 3162371)) (node (lf 119309428072601) (lf 8120639541) (lf 53332555702301) (lf 3342691)) (node (lf 1876137) (lf 680003) (lf 7047274537) (lf 11678277678))) (node (node (node (lf 5033385995) (lf 16242221170) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 6510223377) (lf 112434676543674628493180980)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 66526426882133) (lf 3178789)) (node (lf 102814874558603) (lf 33539064487963) (lf 123709958062288) (lf 85771570872336)) (node (lf 100617059377319) (lf 5839052807) (lf 59380809351210) (lf 16644333688))) (node (node (lf 95118293082253) (lf 26391433494542) (lf 14430150867) (lf 2039929)) (node (lf 5838675991) (lf 16443154611) (lf 123709622509781) (lf 3277107)) (node (lf 720662262378037388) (lf 102816283967642) (lf 827491) (lf 85772107743256)) (node (lf 3825541159) (lf 5436416009) (lf 7315742797) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 1679437) (lf 7047094321)) (node (lf 216182128902242312) (lf 401449) (lf 14295916693) (lf 68727262249020)) (node (lf 1253401) (lf 101167352135846) (lf 14967005387) (lf 3162451)) (node (lf 417827) (lf 139100905971869) (lf 131407143526599) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 15033213024) (lf 84122371432583) (lf 84122371432583)) (lf 6862972516324592599178) (lf 5436399631) (lf 134156727894194)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 122610110881991) (lf 3260675)) (node (lf 7969822186296669536392) (lf 94300641405253634983526424) (lf 12839366271999003951132) (lf 3178861)) (node (lf 1026919682631073954) (lf 1679561) (lf 8121032745) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 16913309820) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 6510223377) (lf 136905641320629)) (node (lf 46732801122323) (lf 3825639475) (lf 53332287348761) (lf 3309861)) (node (lf 12550627467) (lf 32989308665898) (lf 1013431976446263456) (lf 100065222246416)) (node (lf 127005875314855) (lf 118210990497927) (lf 130307900334283) (lf 102266258800686))) (node (node (lf 1171471) (lf 131403384971431) (lf 16309215443) (lf 66528238960728)) (node (lf 47832446984211) (lf 16443220149) (lf 136904298930391) (lf 3277113)) (node (lf 846764701413179532) (lf 4094124061) (lf 1876195) (lf 100065759117336)) (node (lf 7046897705) (lf 15638012103) (lf 8389500973) (lf 15369420854))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550679928886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 15638143177) (lf 139104127393965)) (node (lf 3154239499) (lf 1071953480082833550) (lf 1744981) (lf 136905641107641)) (node (lf 84023517546404981246148614) (lf 31339772698647) (lf 136904298930389) (lf 3227973)) (node (lf 180238) (lf 4094074909) (lf 57731273482311) (lf 10201374744))) (node (node (node (lf 11208302727) (lf 16241279043) (lf 11208302727) (lf 11208302727)) (lf 90068884532266470469812234) (lf 5436448781) (lf 1990771)) (node (lf 88520417992841) (lf 1466419) (lf 1761367) (lf 139104597409980)) (node (lf 119307280507029) (lf 3825655861) (lf 14899888282) (lf 3178845)) (node (lf 1859747) (lf 4094107697) (lf 1071984270166999206) (lf 15369207836))) (node (node (node (lf 900812294652502150) (lf 136354475212896) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 4966629390) (lf 66528306159701)) (node (lf 5570453523) (lf 133603213615283) (lf 999917878962176198) (lf 3211529)) (node (lf 1946378251) (lf 136901614297241) (lf 1843297) (lf 3277173)) (node (lf 30239724199943) (lf 1876181) (lf 1049465172316979368) (lf 1876003))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 123159329734800) (lf 139104933028021)) (node (lf 117108525703317) (lf 7852204085) (lf 53332287332377) (lf 3326247)) (node (lf 270231922305826828) (lf 103916399648923) (lf 106994141352965631956762658) (lf 9664503824)) (node (lf 6715398561535624495238) (lf 126457260597382) (lf 1071986469458690250) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 7181279307) (lf 16040943847)) (node (lf 3154239495) (lf 3288719405) (lf 6241853525) (lf 1121530463204868280)) (node (lf 118207768879239) (lf 30790016876566) (lf 123709622395033) (lf 3211591)) (node (lf 123705863938193) (lf 8389107741) (lf 57181517660198) (lf 133051108442136))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 15906480331) (lf 63779392733234)) (node (lf 7674566190327676371080) (lf 63225878454323) (lf 47834326425623) (lf 139104597409980)) (node (lf 119307817394325) (lf 66524279136297) (lf 68725987057749) (lf 3162467)) (node (lf 1482915) (lf 458800) (lf 1908841) (lf 136349911810076))) (node (node (node (lf 2885804043) (lf 15704342629) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 6510223433) (lf 68727597867093)) (node (lf 10403111059) (lf 133603213598867) (lf 999917328870719638) (lf 3211543)) (node (lf 10404224881745549475850) (lf 1116994424494424216) (lf 6510313552) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 6912811079) (lf 59930565173291) (lf 16241279011))) (node (node (node (lf 95117487743115) (lf 138554706460786) (lf 95117487743115) (lf 95117487743115)) (lf 216198623455920142) (lf 63227757748243) (lf 9150688575524852891828)) (node (lf 1677910035) (lf 12416622771) (lf 66526963769369) (lf 3309867)) (node (lf 103914654638235) (lf 103366643826858) (lf 1089997568963535010) (lf 133050571571216)) (node (lf 8486322024707295297670) (lf 7047028807) (lf 1071985919098699946) (lf 136351119769646)))) (node (node (node (node (lf 1105927) (lf 133053390143546) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 13758980235) (lf 7315726417)) (node (lf 79174434898054) (lf 3288702993) (lf 6241820693) (lf 68727329366077)) (node (lf 963853893275631750) (lf 101717107859607) (lf 8265118743802991411352) (lf 3195211)) (node (lf 123156108116112) (lf 103916399599773) (lf 128108608643271) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 133055269191766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167055019) (lf 15906480269) (lf 134706483585203)) (node (lf 7674638256168252833928) (lf 63225878437907) (lf 47834259308566) (lf 3187075)) (node (lf 6789122479188201341064) (lf 3825541145) (lf 68725987057693) (lf 3211625)) (node (lf 1482925) (lf 811075) (lf 66527500755017) (lf 12214255651))) (node (node (node (lf 5033517067) (lf 16643981413) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 663569) (lf 112434676557187076642734132)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 48934106603545) (lf 3195173)) (node (lf 10537361547) (lf 33539064422427) (lf 1013431976446263456) (lf 9663963152)) (node (lf 96218610196615) (lf 6912794631) (lf 59380809154602) (lf 16912449571))) (node (node (lf 112710479126669) (lf 25841342136334) (lf 133605092925651) (lf 66528306077785)) (node (lf 47832447000599) (lf 12685090997) (lf 136903762043093) (lf 3309875)) (node (lf 846764701413228692) (lf 1548349) (lf 860261) (lf 10200834072)) (node (lf 3825606697) (lf 7047159881) (lf 7315742765) (lf 117659958689846)))) (node (node (node (node (lf 4764852231) (lf 15033172035) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 5436448843) (lf 7248609360)) (node (lf 360297316978098184) (lf 401425) (lf 16443449557) (lf 68727262117948)) (node (lf 396330512580509704) (lf 101167352135830) (lf 14967005339) (lf 3277139)) (node (lf 811043) (lf 139100905906333) (lf 131407143526567) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 15369764960) (lf 92918464454791) (lf 92918464454791)) (lf 8633859947400709554314) (lf 5033746447) (lf 134156727763122)) (node (lf 3422740499) (lf 102816619602099) (lf 119311441649815) (lf 3285391)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 12839492372788570325020) (lf 3244397)) (node (lf 1368103) (lf 1745097) (lf 108807751456828358694338600) (lf 14362001443))) (node (node (node (lf 10403045515) (lf 128658296356966) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 123709085556881) (lf 139104664576213)) (node (lf 10182981059645284720658) (lf 4094074931) (lf 66526426882121) (lf 3326245)) (node (lf 837755303000948874) (lf 32989308665882) (lf 123709555343520) (lf 102264245534736)) (node (lf 100617059360903) (lf 127007083520135) (lf 130307900334251) (lf 11677491246))) (node (node (lf 1140973579) (lf 131403384971407) (lf 14430134419) (lf 66528238960696)) (node (lf 3691175943) (lf 16443154581) (lf 123709622509721) (lf 3277117)) (node (lf 1812127759) (lf 8389107771) (lf 1908965) (lf 102264782405656)) (node (lf 11879653543) (lf 13490512009) (lf 110016824868412175078228012) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fa439c47d098d 0xa543ad48758af2 0x114c2204877853e 0x189412885fe90f3) (w 0x163243dc5790c3e 0x163a43ec3b1076e 0xf2243fc199033e 0xa7c3b848818802)) (q (w 0x221643b86249107 0x221e42085b1108d 0x16c4444c4ef0f15 0x223606783709117) (w 0x222643188891081 0xeba447c14306e1 0x15ac2d24891853e 0x140e28183c89127))) (q (q (w 0x1b7244ac5b10cf9 0x225e0d4870b0e5a 0x80418f48998776 0x2276192831e9137) (w 0x149244fc2050b91 0x10b444048a188fa 0x228e3a6873e9103 0x22960d485ff0db2)) (q (w 0xeec2ff88a30e0d 0x228e11b82888bff 0xc82453c1c904e1 0xdba454c10d03be) (w 0xa541d748ab8596 0x22be076831e915b 0x22c62c981bf0645 0x2212459c10f0999)))) (q (q (q (w 0x87413948858b62 0x22de26d8550916b 0x22e6405880d1032 0x154445dc67b0c49) (w 0xb3c00a48bd875e 0x1d3c37948bf834a 0x1bce0d482bb0daa 0xea2460c32d0615)) (q (w 0xbec33948c386fe 0xa1403185ea918b 0x223e1bb888e918f 0xb42464c0f3030d) (w 0x96c35348cb85de 0xdfc1d548cd84ae 0x156c24c8880919f 0x150429485270ab2))) (q (q (w 0x1ca43a6870691a3 0x169a469c53d0776 0x141434848d583c2 0x236632c863e91af) (w 0xc4246dc7c10029 0x55c00a48dd86b2 0x1f6400a48df82a6 0x1f163e2801491c3)) (q (w 0x140a3dec7bd0029 0x784141450389f2 0x16042c186a491c7 0x239e067811a91cb) (w 0xa123dcc7b90029 0xcb441c48e98456 0x78419148eb8fee 0x1fdc26d880491db))))) (q (q (q (q (w 0x8140de48ef8ff2 0x1fe4196884691e3 0x1bec3a886d691e7 0xd1c18f48f58352) (w 0xaf435f86f491ef 0x1f040de46bf8db6 0x1c0c1dd47c19062 0x21743ec81bc91f3)) (q (w 0x6a436286de8fb3 0xeec17288968d8b 0x1b7e02f828885cb 0xdbc06a8313002a) (w 0x1a3244bc22906e6 0x197447848fb8cb2 0x68434686910b06 0x23f62c1863c91e3))) (q (q (w 0x1941b748ff8afa 0x8d43e2490186e2 0x11fc26449038fc6 0x6840d28322920b) (w 0x242611b8282920f 0x18f2485c2370bd5 0x15ac2f4490d8cb2 0x244632c8688921f)) (q (w 0x244e0f086130b55 0x1ec248ac1e10511 0xeb248bc37f06fa 0xdf43d44919871e) (w 0xdf440b491b9026 0x8d4144491d8f5a 0x1e641c787f0923f 0x248e2d885909243)))) (q (q (q (w 0x23d642b88f50679 0x1ac411a86df06e5 0x24963da80148dbf 0x210a483c9070029) (w 0xbcc07549278ac6 0x15f42c1863a9253 0x24b611a82849257 0x1ea20f5c1a103d5)) (q (w 0x1a2a497c8130292 0xc7a498c57f0b06 0x1fba499c1090592 0x17aa49ac7e109b6) (w 0xd8249bc25704c6 0xa4c1d74939843a 0x6c40db834c9277 0x7a610081e8869b))) (q (q (w 0x24f617782f706e1 0x1b5449fc74f0d69 0x87c4a0c1a9000e 0x16bc33f4217842e) (w 0x251632386809287 0x9ca4a3c32d10d1 0xa9c18d49498526 0x1a4a6c1bf1297)) (q (w 0x1a7235ac6b70d6a 0x191431846b78c86 0x254612a8240929f 0x1e424a9c3770755) (w 0x1fba4aac32b065a 0x1f6a4abc819043a 0x72413b4959865a 0x2576322869e92b7)))))) (q (q (q (q (q (w 0x15ba4afc1c90b25 0x17ba2b7c1a70afa 0x17ba4b0c06500ce 0xeba4b1c06100c6) (w 0x16c43414965865a 0x25a632186a492cf 0x1aa24b5c2130511 0x25be321896d86ee)) (q (w 0x25a631685f112d1 0x149a4b8c6430d51 0x974142497382b6 0xacc1af497584ae) (w 0x25e624d848492ef 0x1aaa4bdc5630bb1 0x724185497d8be2 0x1c763a7871c92ff))) (q (q (w 0x1c524c0c5af0b19 0x199435449838e9e 0x14940ad8484930b 0x17cc35049878a52) (w 0x262e1fd83e69313 0x14b24c6c4cf0992 0x17cc311498f88fa 0x226e44d81ea9323)) (q (w 0xf224c9c3fb0991 0x13ec1e44995893e 0x14341e4499789ea 0x266e15383229333) (w 0x19c24cec1b1069d 0x267e344869105f6 0x174a4d0c2f10741 0x190c344496992d2)))) (q (q (q (w 0x16bc34849a38b5e 0x8342e349a5864a 0x1a424d3c6890d1a 0x8040f549a98412) (w 0x226e44d83229357 0x1c0a3bcc7790029 0x24fe1dd8007127e 0x26b630986110ad9)) (q (w 0x26be15482b11281 0x267a0d5c1ab0029 0xf224d8c6890b06 0xb2c19149b38806) (w 0x26de2d7868a936b 0x15624dcc2cb06e9 0x1aaa4ddc55b0802 0x127c35249bd86ee))) (q (q (w 0x15b62be856c937f 0x15424e0c3fb07c9 0x11f426449c388ba 0x271e28188b2938b) (w 0x1a324e4c4790a4d 0x133a4e5c689041a 0x20c3ae49939326 0x1afc0d449cd8fb6)) (q (w 0x243e307890e8d7f 0x273e08981150029 0x274606a836702bd 0x19024e9c0f50305) (w 0x16842b749d58596 0x2766160831e93af 0x1a024edc37f06bd 0x15ac31d49dd8c8a))))) (q (q (q (q (w 0x1494033841a93bf 0xe3c1d549e18a4e 0xbd431b866e93c7 0x15640c7846493cb) (w 0x279e1e183bf0aaa 0x27a62ec83590c65 0xf224f5c5f30ba5 0x26624f6c50f0a12)) (q (w 0xbf41b749998a0e 0x2140c249ef85ea 0x27ce0a4818293e3 0x6124fac4750791) (w 0x21dc1d749f78122 0x27ee30085e693f3 0x187a4fec2cb0c79 0x17224ffc5b308b6))) (q (q (w 0x114c30f4a018cb6 0x281620c85ee9407 0x12d2503c56b0d62 0x2140c34a0989c6) (w 0x142c07b877a9417 0x12d2506c3d3096a 0xf4c49a8a0f8206 0x196c27b89a69423)) (q (w 0x285607b84b49427 0x50c50bc1030305 0x196c4ef8a129433 0x1ae036806a9427) (w 0x183250dc23b1371 0x281c31d82330cbe 0x8ce1e187e70ad6 0x1542503c44f0aa1)))) (q (q (q (w 0x15043f14a1d88a6 0x142c4e9877a943f 0x50c3f3865b134e 0x11cc2584a218466) (w 0x1c36187010e46 0x1ecc3ef810101f6 0xf4c0a180490306 0x189c50f89350fc2)) (q (w 0x288411987e9090e 0x10642a287e10a56 0x288603e81868467 0x2832511c3d30969) (w 0x15ac4d387e909a2 0x196c509863b0fc2 0x14dc2a64a0d8fce 0x24d446f8799144b))) (q (q (w 0x197c3f88a1f0f6a 0x151429580d50c7e 0x28343da8233002a 0x22fc12d823c91bf) (w 0x283635886410bde 0x273e4e783e70995 0x3b40848a090ef5 0x1ed400a82cd01b6)) (q (w 0x2824067889a9413 0x1fbc4e787e107a6 0x18fc24f865b0946 0x1fa446f87db059a) (w 0x8cc00a8a0d0ad6 0x28443f048df8f6a 0xb343ed87e90a8a 0x15043f187b5002a))))))) (q (q (q (q (q (q (w 0x177431d86410cb6 0x2802119c23311be 0xf942d285ad040a 0x177431d82330a8a) (w 0x8ce35887e711be 0x14ac46fc14313a5 0x269c285877b0fc2 0x273e3f3865b1426)) (q (w 0x28260ed83430641 0x112c386c70d0775 0x24dc0ac83a4941b 0xdbc1ba86630cbe) (w 0x275416585df0c7e 0x284632188948bbf 0x6f449b826502f9 0x43450480e70316))) (q (q (w 0x274c4f8877b0eb6 0x1ed4295814302be 0x2c00486b10fce 0x177c508863f0586) (w 0x177e3f086b10fb6 0x177a509c1430305 0xf4c3f78935141e 0x273c2a28a1f0fc2)) (q (w 0x1fba2efc7e90466 0x24d431d865b1422 0x196c2a285410fc6 0x1fa42ef85dd0c76) (w 0x273e01a85a68bbf 0x18340d88a010b4a 0xf0c2b5863b0cbe 0x1f9c35882330bbe)))) (q (q (q (w 0x177e2d8858c8467 0x22fa500c37f0d41 0x6442324a278476 0x28ae2aa85591453) (w 0x28b6168800f0479 0x214517c103030d 0x28ce1f384c69463 0x132251ac4490c3d)) (q (w 0x1a3251bc4c70066 0x40c1864a39868e 0x28f611985249477 0x8cc51e85db0d65) (w 0x28f61b5823c8467 0x16bc51fc4d10d21 0x28ce51b8a329483 0x269a521c4530c45))) (q (q (w 0x13f42aa4a4589fa 0x1dec07a84b4948f 0xc7c01881ea9493 0x6fc2c94a4b863a) (w 0x19740de8345063a 0x28f60328a3c949b 0x1a2a527c6410bde 0x283c3ed83471302)) (q (w 0x18d44d384d10a2e 0x15843f487e10fce 0xd2c4c0869094a3 0x283c26884dd0ef6) (w 0x197452681bd0fb6 0x177c3f78a510c7e 0x1f8c1e98a4f0ac2 0x1ac42a285410fc2))))) (q (q (q (q (w 0x10bc3da85250a56 0x8cc1e487e90c0a 0x289c5164a4f8fce 0x16942d3803503ba) (w 0xbd40de86730b86 0x183c31d86410bde 0x18043028a4f0ad6 0x1ed411983c9085e)) (q (w 0x13442a542338fce 0x28b61a3877a944f 0x2602527c49b134d 0xd2c39986910ad2) (w 0x197438581bd0e5a 0x134c4d3877b0776 0x1344528c4d909ba 0x1ecc3ef83d30962))) (q (q (w 0x189c3f387e50f6a 0x1fa4119846b0b96 0x11e41e4841d0c0a 0x8cc23e87e10fce) (w 0x16c45014a538fc6 0x17c43f18a530fde 0x10cc2aa4a538fd2 0x11dc27e83c914ab)) (q (w 0x296626884b094af 0x1f8423584330aaa 0xf244cc8a4e94b7 0x1f841e98a5a949f) (w 0x8cc5298a57149e 0x1dea52bc7e90fce 0x21dc19d8a5b8322 0x297e310868314bb)))) (q (q (q (w 0x1632530c3d30961 0x1c2c39687330ad2 0x15a626f84d50776 0x11f43f083d314c2) (w 0x1f943d987df083a 0x8cc23585cb0c4e 0x1fa452b87ef0b62 0xf2424c855494c7)) (q (w 0x8cc5298a630fce 0x17c42d88a3494a7 0x1fa452b87ef14a6 0x24d252bc54514a7) (w 0xf4c25884d114a2 0x1ecc3ef841d0c0a 0x189c3f387e50f6a 0x1fa4119846b0b96))) (q (q (w 0xf22528ca570fc2 0x8cc3f38a5108f2 0x1d6a50fca53143e 0x10342204a518322) (w 0x295e103832094a7 0x1a42531c0d3063d 0x29962e185a70402 0x19741e486050379)) (q (w 0x15ac532868d0936 0x16bc5014a678c1e 0x7742d34a698b4a 0x1974161863c94d7) (w 0x28b651687da94db 0x18142f78a3d0a51 0x15ac23c83c9085e 0x183c3594a3d8c1e)))))) (q (q (q (q (q (w 0xeea538ca1f14df 0x16bc30f47078e0e 0x17c425883cb0b4a 0x287c307856b08d6) (w 0x6f2539c4530466 0x2994533877b0692 0x181453984d109ba 0x15043f083c90fc6)) (q (w 0x1ed4538847d08f2 0x183c2b582330fce 0xd41f24a67943e 0x16b2539c5a50b4e) (w 0x12c244fc5a5113e 0x29c426087e1126a 0x227c1e5823308d6 0x287c2b5860f14ce))) (q (q (w 0xbf41b844c18fce 0x542e489ce94e3 0x14a433980650366 0x10bc300863d0bde) (w 0x120c2a083c9147a 0x227c26087e308f2 0x8cc3f387b514ce 0x8ce50f860f0ad6)) (q (w 0x289a260c6590d49 0x105429249cf88a6 0x289e3f383c9143f 0x132a51ec37f06c1) (w 0x15145134a678796 0x29de229854e94eb 0x171a53cc4530a95 0x190c34f4a7b840a)))) (q (q (q (w 0x1974161863e94fb 0x2a0626087f094ff 0x104a541c0f50ef5 0x21e4222871500a2) (w 0x134c1dd87030e9e 0x1f7c2298a0f09b2 0x1fa41e985cb0fca 0x8c4526863e8e07)) (q (w 0x50c51e47158596 0x1f6c38a87dd0a56 0x158410983d30e06 0x10543f185e70bd6) (w 0xf2420e87b50a82 0x8cc53a87e10fce 0x2a0451386b10fd2 0x1c2c1dd47038466))) (q (q (w 0x190c2b0863a8e17 0x1c562d888950b1a 0x18ec32082f50ce5 0x16c41e9858c947b) (w 0x29d62688550949b 0x9442ff4a8188a6 0xf4c2b48714950b 0x189c3f287b30fbe)) (q (w 0x1fbc2d8841d0b96 0x289c2a287e10fd2 0x15a63f383c90e06 0x28ca381c0850889) (w 0x178c292471589ee 0x196c2f1c63b0d66 0x142c5244a278ad2 0x26043444a4989a2))))) (q (q (q (q (w 0x15143f083d31492 0x196c31d8561144e 0x1fa24c0c5690fd2 0x11242a84a27912a) (w 0x2a1e1e988789493 0x14942068a330fc2 0x2a262b4849f0fd2 0x1dec2d884e30cf9)) (q (w 0x22143f44a8b9456 0xcec49083aa910b 0x28cc54587e0951b 0x1fbc1e18a890fc6) (w 0x127c32187e91302 0x17ec30f45698ad2 0x15a62b485e29513 0x2a222f1c0e70949))) (q (q (w 0x29442ab4a8b88a6 0x1fc22abc44908ae 0x10342f34a518d4a 0xf4c52688790ac2) (w 0x15043f186b10fd2 0x8cc3f785690fc2 0x15a62b485451302 0x26061b282570479)) (q (w 0x183c526c5410d65 0x16bc33e4a8f8ad2 0x2a463f78a73126a 0x272406a8015146e) (w 0x127c32086430f6a 0x2a42549c63b0cb6 0x196c0348a930a8a 0x243c31d86430fc6)))) (q (q (q (w 0x183c119856b0bce 0xd72547ca8f0ad2 0x8c43ee8a9186fe 0x1f9c3da85c3037a) (w 0x2a4e17a82a70426 0x5453282cd03cd 0x169c5398035097a 0x1fc451e8a930b4a)) (q (w 0x1a44c0863b0d56 0x2a3c3da890f0c82 0x8cc2b585e70fce 0x183c35985690c1e) (w 0xc7c3ed44bd8ad2 0x13341e584448ad3 0xeba3dac18701da 0x2143da49818656))) (q (q (w 0xc7c018831c951f 0x1fa41e987029527 0x155422f875b0892 0x1f841e483d314b2) (w 0x11ac3f3847d08f2 0x1c0e35887e9097a 0x15b2494c0cb1251 0x69416b456d834e)) (q (w 0x79e0d081e685af 0x19b20f7c1a103dd 0x160c337466d8b06 0x19c62c186708cdf) (w 0xb522b8c1a70ae1 0x68c11e42d5834a 0x9060d18240847b 0x7b211fc1a3047d)))))))) (q (q (q (q (q (q (q (w 0x69416c41ed8342 0xb4e0d282d285b3 0x2312168c1a505a1 0x160c33948c58b06) (w 0x182e2c0860a8ce7 0x17222e3c57f0b8d 0x160430645c98afe 0x18262c086088c1b)) (q (w 0x263a465c1a51195 0x6840f4498f8a8a 0x25460d1895083d3 0x27924d6c1a71359) (w 0x150c52349e58b06 0x8960cd8224948f 0xf6232ac57b0ca9 0xecc20943d98762))) (q (q (w 0x89e0cd82268827 0x195a2dfc5770b7d 0x15ec32946578af6 0xaf60ce82bc8ca7) (w 0xae215dc19d0575 0x6640e742b9833a 0x11ce1da8472839f 0x88a238c3b508e1)) (q (w 0x6640e942238336 0x7460cc81d083a7 0x15922b3c19f0acd 0x4345044565833e) (w 0x1bce0ce86f29413 0x85a47ac7d311e9 0x6b444b42178336 0x285626e8a14912f)))) (q (q (q (w 0x1a360c6c1000d 0x1ae400346c38d86 0x1aee35d80068d73 0x6a2003c6bd000d) (w 0x1b5c0d446bd8daa 0x1b5e36c81a88dab 0x6a236cc6db0351 0x1c141dd41a98dba)) (q (w 0xeee38483ba8db7 0x1b8236ec74f0e5d 0x1d3c37446e18e9e 0x1bae3a886ea8dd3) (w 0x1ae2382c7510e2d 0x1d4436a46b98ea2 0x1b6e3a886da8dab 0x1b5a35dc74d0d75))) (q (q (w 0x1d3438346d78e9a 0x1c263a187308e0f 0x1b62003c743000d 0x1d0c1dd46d98e86) (w 0x1b2639686c88777 0x1c82388c72d0e21 0x1cb436047178e5a 0x1c2e396870a8d83)) (q (w 0x1b9a369c7010da5 0x1c0437846e78e02 0x1be638086f88de3 0x52361c7010d85) (w 0x6bc00a41a18342 0x69e0d38014835f 0x520d1c1a30029 0x6b400a41a5834a))))) (q (q (q (q (w 0x1c063e58014835b 0x52390c7d10029 0x1f5400a472d8f2e 0x563ac80148e5f) (w 0x6f2006c00d0379 0x4c0de40118022 0x6f61db85668027 0x6f22b2c3b70ac9)) (q (w 0x15d42b241bd8aea 0x159e2be85708acb 0x27922b8c57d1359 0x135438547318936) (w 0x1c0c526474389be 0x19fa381c54114de 0x188434e874d874e 0x1d4623c89e08e9f))) (q (q (w 0x1d6638187e70792 0x1e5e008800d0349 0x22623e5c37d0755 0xcec1d747d187e2) (w 0x16dc2dc88988fab 0x279612b83a4935b 0xdd41b88257047d 0x188a52cc00f01ae)) (q (w 0xc7c4ac4a9590ee 0x1bde36086f6952f 0x1aca54cc4170a51 0x5241af4a9b8c2a) (w 0x298254fc37d153b 0x3d42594aa189a2 0x2a6e3818a9a9547 0x1902552c7430351)))) (q (q (q (w 0x2a6a553c63d0936 0x27ac3f54a9b8a82 0x2aae131860a9553 0x1b0a556c6a50d52) (w 0x2abe0c3810101f6 0xeb2558c38d0d89 0x24fa559c8771242 0x1d6255ac3d5079a)) (q (w 0x115c31147598a82 0x2ade0c7875b10ee 0x8fa55cc0f51415 0x63c2ad4abb9202) (w 0xa2c1d74abd88be 0x2b063618722957f 0x44009800d1249 0xe2c19c89409587))) (q (q (w 0x6c03f80fb070e 0x6140c183ad075e 0x21dc1d64ac590ee 0x1a02564c377158f) (w 0x2b243554acb8662 0x2b364a986aa9593 0xc72567c2191131 0x2272568c68b0b32)) (q (w 0xa2c1d6489d854e 0x26d4076818095a7 0x574492808503ca 0x16f437941818286) (w 0x19f418280bf05ba 0x1f6a56ac4b30d02 0x2b520c0c1811462 0xddc1af83a90cf6)))))) (q (q (q (q (q (w 0x1fc435286ab0c86 0x188c31285f30bee 0x1f9443b81810fba 0x2a6c38187eb0c4e) (w 0x120c3f081430eb6 0x1494294846b08fa 0x112422f842d0866 0x6063f787590a82)) (q (w 0xddc294842f0d55 0x15045628ac70286 0x6443cc875b1566 0x1f943f08519031a) (w 0x1fbc1e187b30fbe 0x6042a085550ab6 0x15845544ac58eb2 0x2b343f387f1147a))) (q (q (w 0x149419d840d085e 0x2b1427f847d0ef6 0x15041e187030aaa 0x6060c087ef0eb2) (w 0xdfc562c1590fb9 0xcec4f183ab0f32 0x117c43b899095ab 0x2b5e3f887eb0892)) (q (w 0x50c56cc46b0a4d 0x2b6e07a89d30966 0x155456ec4d10a82 0x1554288877b0a82) (w 0x149256bc54115ae 0x1504523847d085a 0x144446f877a95bf 0x10bc21985290aaa)))) (q (q (q (w 0x2b7c3f08ad70982 0x1d6438185410302 0x1c0e1f084ce8303 0x187a3acc4e31545) (w 0x3b40c148df8be2 0x2b5e1bb83ac9547 0x2b862f7825b0c19 0x1a92571c0f70965)) (q (w 0xb40d048df91be 0x22be15388ae95cb 0x1ce2573c6430c59 0x28a43bd47398e16) (w 0x33c4924a2989c6 0x19c574c4c9146e 0x11d4575c5250a4e 0x15043f383c915db))) (q (q (w 0x2bc623584b295df 0x11940c88adb0ef5 0x155457787e11452 0xc7a514c5410ab2) (w 0x17cc34e4aef9546 0x28a651487ee95e7 0x1fc457ac9530d51 0x156a57bc33b15aa)) (q (w 0x2bdc2934af98892 0x127c3bd8af78a82 0xf2451484990a12 0x2942514c7ef0fce) (w 0x5244f84a518be2 0x17f42fd889895f7 0x2bfe2f9861e95fb 0x141c580c5410ab1))))) (q (q (q (q (w 0x2c0e3f383c91452 0x150428384650aa9 0x180c17b8ac2960b 0x272c34686a50d52) (w 0x278a583c7e70cca 0x19945564b09864a 0x274c0a185269617 0x28ac307877b149e)) (q (w 0x141c2a08aed0fc2 0x28ae3f383c91452 0x1034527c1430a51 0x150451586b2961b) (w 0x187c4f18a509457 0x1124582818f0f32 0x1a3419285410aaa 0x28a428386890b5e))) (q (q (w 0x278424d87e70792 0xf242a08b031456 0x285c5164a2b8fce 0x294633286a4945b) (w 0x1322581c40d0a49 0x190c3464b0588d6 0xeb2587c69f064a 0x1f543bd4b1186fe)) (q (w 0x19ba3eac18d10ee 0x63c3ea4b1385fa 0x2c5e1538370962b 0xbc2674b198286) (w 0x1a9458986aa9637 0x2c7603e84429627 0xf62561c7e71585 0x23449f4b1f803e)))) (q (q (q (w 0x197c23b85e29643 0x26fe4df8b128bc7 0x110c220870f163d 0x2c8e27585490db6) (w 0x16f431281f70cfd 0x2c9e2f9869a964b 0x1692594c2f506e1 0x2c7c2204b2b87b6)) (q (w 0xf844594b1f8886 0x224e30788929167 0x111a596c56b1479 0x2cbe1ea84b50036) (w 0x183c598c56b0bcd 0x1a0c17386549667 0x197c23b863a966b 0x2cd659a867c88ef))) (q (q (w 0x18f259bc1110999 0x7741904b398cc2 0x108c21084409677 0x14400d86c2967b) (w 0x11ca59fc4450882 0x2d0625884b50182 0x3042398b3f0e45 0x106a5a1c4b1096a)) (q (w 0xf345a14b45885e 0xfa41dd4b47889e 0x2d04235871f097a 0x1fb43ef87e50962) (w 0xf2423c84bc8777 0x1ca429f4b498fce 0xc142b447298e0e 0xc940768631054e))))))) (q (q (q (q (q (q (w 0x2d2e49a8a1c8ad3 0x18bc31680c708e1 0x10542818ae8969b 0x1f9c29285270832) (w 0x55c4924b4f8a8a 0x1514292852908fe 0x1104028841296a3 0x10c40574b53888a)) (q (w 0xa43bd818b0a06 0x3b436184cf01de 0x6140c1807d0112 0x1f9c224844f0e1a) (w 0x14cc3d987df0fca 0x5c29b87990a5e 0x2ba44f8875b0aa2 0x50c0338153124a))) (q (q (w 0x151423e85250a4e 0x1c0a014c5370f32 0xf6c4e34703822a 0x105420c83c9124a) (w 0x2d42574c5450fce 0x1fa4591840d1166 0x151425387df0fca 0x1344277877b09ca)) (q (w 0x271c23f89249167 0x10542a287e7169e 0x43c5a84b558832 0x2d4c1e584cd16aa) (w 0x151445985630fd6 0x1f9438387190a92 0x1dec27584e50fbe 0x1a72459c4d109de)))) (q (q (q (w 0x14cc4594b5786fe 0x1c745a685370f32 0x1f94299864511f2 0x139427584a70fbe) (w 0x2d4c00083d89167 0x2c8c38787190826 0x139427586db0e0e 0x271c5a840018a92)) (q (w 0x14d459e87990796 0x11fc5748001083a 0x1f943f385cb169e 0x13bc3bd84a70fbe) (w 0x151426887e915da 0x18cc2e883628003 0x1f740c18b3f056e 0xf2c1f0892502ba))) (q (q (w 0x11fc0a18aa3099a 0x1034292852908d6 0x1f7c3f2870d1646 0x13442a284a70f66) (w 0x1fa42a484e509d6 0x6a4157822287b3 0x13c12286310dd6 0x19dc2de870f0e22)) (q (w 0x110c58f85d708d6 0x10844f0861f0c46 0x1fac1ec841d0852 0x129c3d987e50002) (w 0x28742a484eb0a8a 0x2a12000cb4b0fde 0xf6630f86250852 0x1f942e586eb8b62))))) (q (q (q (q (w 0x1332387c7ef0fbe 0x19e457a47118796 0x23e438e8b4d0c86 0x2a162b187df0fca) (w 0x2ba621484210ba5 0x1fac2538a850fdd 0x1c3c3f5856315d2 0x2d2c45987f10002)) (q (w 0x28742a484e509d6 0x11f457540018fde 0x43f6470f8a8a 0x2d2c50e84d10e1e) (w 0x15a62b484b28003 0x2d22459c6c50e75 0xf6c2634a85882a 0x2bd6225854e95d7))) (q (q (w 0x2c9a000c00114ed 0x2c0c43c4b238c8a 0x2c0e2a284c70796 0x14a24c7c157131d) (w 0x4f25a5c15d0832 0x10342214b4f9252 0x96c1de860c96b3 0x15ac59885ef0466)) (q (w 0xff42d34b5b8c1e 0x5641b84b5d8b5a 0x2d86044893e96bf 0xdcc5b1c2f105a9) (w 0x14d449f4b6586ea 0xdca5b3c1850112 0x2dae11d8b6982aa 0x121206dc0e301b5)))) (q (q (q (w 0x287c5b6c52901ae 0x2dbe2a083c3082a 0x249406780d5063d 0x16bc2d5895903ca) (w 0x1a0433e860f064a 0x10642938645144e 0x43f185410a4a 0xe0c34e49598fde)) (q (w 0x1cd43a186c50bf6 0x18c42b282af0e66 0x2c941e984a90c5a 0x138c3bd85570882) (w 0x1ecc3ef87e509a2 0x35454b45578c8a 0xf7c1928925019e 0x155c513868112b2))) (q (q (w 0x149c292840d0832 0x172c3f786450fc2 0x43f18a290a82 0x155c2b4868087bf) (w 0x121406b8529081a 0x28a41df83df08d6 0x43f1854116de 0x1fc43f686450fc2)) (q (w 0x2d5a1efc5cb0fde 0x1fb432285578be6 0x1fc41ef87eb0fde 0x29741d643df8fba) (w 0x1f8c3f7837f0756 0x16943f449598002 0x26ea513c3d30b5e 0xf2c513495992b2)))))) (q (q (q (q (q (w 0x2ba459e861f0ac2 0x25640c04a27889a 0x1fc400087e30a82 0x1fa21efc3df0fba) (w 0x19e434f495994c2 0x14640c689209453 0x261a490c55b0aaa 0x17cc34e8921085a)) (q (w 0x1fb43228b6f0fd6 0x28ac1e187ef0fe2 0x24861ef80010fc6 0x1dec2b4846b15ed) (w 0x1554268850f13ba 0x29622b4c7f10c8a 0x183c4f0848501b2 0xefc1de88850d66))) (q (q (w 0x1f842b4844908c2 0x24841df866d0fda 0x1fbc1ef80010fc6 0x15a62308a9487bf) (w 0xeac3cc8697156d 0x1fbc19d868113c6 0x143c3bd80010fc6 0x19b600087e309a2)) (q (w 0x155423087d51565 0x1fc43f789bb0cda 0x43f183df0302 0x2acc5468a5a87bf) (w 0x1a5e44987e88cdb 0x18323eac2990351 0x2c5433648858462 0x1f8c2a083de8cdb)))) (q (q (q (w 0x22142f343df8002 0x113454448858bde 0x13fc56a877a9243 0x150c3f3855911a2) (w 0x43f183df0cda 0x2c121efc7ef0fe2 0x11ac318466d81da 0x14a252cc2a7130f)) (q (w 0xf0c5894a5b881a 0x26ec2ad8a2b0866 0x297600087e307be 0xebc38586490fa9) (w 0x16f42dd89450d02 0x1f7c3f28a5f0676 0x121427f877b0f66 0x14a42aa80d709a2))) (q (q (w 0x17c421784330a4a 0x43f183df1626 0xf0c52e87ef0fda 0x43f18a2b083a) (w 0x15542248568928b 0x1f8c1ef8b130be2 0x15a64a283bf0002 0x35c52ec41b0a51)) (q (w 0x297e4f08485001e 0x2a26340896f0755 0x1dec1ef87ef0676 0x1f8c4a28a8d8a1e) (w 0x15042b484d10002 0xc722b4c0010fc6 0x17c456449458596 0x15542248461152a))))) (q (q (q (q (w 0x15042b4818107be 0x2a321efc0010fc6 0x15a40c083df09a2 0x1d2a000c0010fc6) (w 0xc941d543df8d8a 0x2a36321868a8ad3 0x2a5636b86ed0449 0x2a5e5a9898311f1)) (q (w 0x2a1c26c83d30842 0x16fa559c48f08a6 0x14bc29987398e72 0x153c2a881fb07ee) (w 0x153a55bc61f0c46 0xd40f34ac98a6e 0x11ac206896895ab 0x16924b4c5270a52))) (q (q (w 0xb5a56ac5a715aa 0x2bde191832105de 0x153419284d10d19 0xc941d74b058756) (w 0x11bc07d84b6962b 0x113c2258b60964b 0x12c4220844708da 0x2cbe1e98b2f164a)) (q (w 0x140628084f70791 0x172c2a88ab30a9d 0xad435a4b5788a6 0x1a543ed88f90c62) (w 0x15442a7811509ce 0x1dec235847f124a 0x2245aa84c7099a 0xf5e1e583d7079e)))) (q (q (q (w 0x15945a984a90c59 0x1a5447c86dd1306 0x15442a784d309b2 0x1a562298ab70bf6) (w 0x152a595c5c11655 0x1a525b0c52f09a6 0x1f8c33a87df0fca 0x42c287f10b96)) (q (w 0x1fb453785450fc2 0x16941fd8a728d2b 0x144c28583c896e3 0x2bc4509852a96e7) (w 0x1f7c3f28b5696eb 0x110c1eb844096ef 0x1f7c3f2840d0832 0xd8456243d78f66))) (q (q (w 0x50c29b86990f32 0x14a42f682130a9e 0x187c49085f107ae 0x1fc43f3899f0b5e) (w 0x457684530fda 0x2ddc3f0845314ea 0x1a543f4856f0fc6 0x134c0448b2087af)) (q (w 0xf4c5928b2f088e 0x104a53ac44b089e 0x61402a8aaf0e36 0x1f942258a750876) (w 0x1f842e587b30fbe 0x14cc2a74ac58a8a 0x1aec38c8b531643 0x2b142228089011a))))))))) (q (q (q (q (q (q (q (q (w 0x2c942e587b30fbe 0xf5c2a287e107a6 0x1f8c3f686950fd2 0x5241b043d78fe2) (w 0x2b165b685248d2b 0x1542597c2f71585 0x190c2b0862d0952 0xf2c2e086890b4a)) (q (w 0x103420a84410792 0x15143f0860f0fce 0x180c49b86aa96db 0x199c1a58ac2926f) (w 0xf642d786890d22 0x123c26e84d90ef6 0x1f7c3f2854f0aa2 0x2db45bbc9370d26))) (q (q (w 0x1fb453785450fc2 0x114c583860f0b96 0x1a22583ca810002 0xf642d7858715ce) (w 0x11ac2a8854f09ce 0xf3c5aa84c70ef6 0x1f9420684410796 0xf6622985cb0fbe)) (q (w 0x1cf41fb887b13fd 0x2d4c38c89830e0e 0x123c26683cb167a 0x15440c1854f01da) (w 0xf64294814308a6 0x1f7c3f28b570fc2 0xf6600086930b96 0x1f84543840d16ed)))) (q (q (q (w 0x172c1ec86b10a8a 0x1fa4540800108a6 0xf5c3f187ed160e 0xf660fd873887af) (w 0x249423f81530a4d 0x1ce62a28b51082e 0x161422985f3156d 0x433a87df0fca)) (q (w 0x18ba43dc7f10fd6 0x1b14111864d055e 0x24963d987e50de2 0x1c34297864b0d35) (w 0x188c12285b5124a 0x103c4ff85d50c3e 0x2aa422985f30822 0x1fac2b187df0fca))) (q (q (w 0x1fb43f8887b0fd2 0x110243dc3d70fc6 0x28b2492c3d314ea 0x1034295814313a6) (w 0x190c316846b124a 0x16342d786910d12 0x1ecc3ef87e507a6 0x18b44d1858c924b)) (q (w 0x1324266846b0796 0x25a40a1818301da 0x449287e10a8a 0x27ca492c7e90ac6) (w 0xe6443c87dd095a 0x199c5628ac3081a 0x1a9435587290cca 0x170c30f85f10bea))))) (q (q (q (q (w 0x1a4c3ef87e50b5e 0x1f8426c848f08a6 0x297c3038acc9307 0xbec1a586651586) (w 0x260c3488689064a 0x13743bd80010fd6 0x2cfa4c1c7e30fc2 0x1f744f984ad01f6)) (q (w 0x1c343338ac30732 0x17d435286ab0e52 0x1ecc3ef87e50be2 0xf624d1c48f0d26) (w 0x268c30f8623144e 0x13644c186b114ca 0x19d43ef87e50fc2 0x153c24780010b0a))) (q (q (w 0x159c43d84530aa2 0x260e3f183d70fd6 0xe643cc86950fb9 0x18b456185cf073e) (w 0x1aac321866706ee 0x170c30f85f10d4a 0xc5c0f347dd8b5e 0x13342d480310402)) (q (w 0x50c1fb8b66862f 0x14a430f8799056a 0x10342e687390fb6 0x130c43c83c90646) (w 0xf2c1f083db0b46 0x18b431882a7062e 0x1a4434486b30c86 0x2c0c046846b0fba)))) (q (q (q (w 0x260c2a28aed0f6a 0x1f9c2a8854f091e 0x114c3d987df0fca 0xf5c3f5856710f6) (w 0x249400087e30fda 0xf5c3f587e30fda 0xc944a543d790f6 0x16bc34288de87b7)) (q (w 0x199c1a0868a8987 0x1ce6245870c8b47 0xf5e3f18a8107ad 0x1aaa3dac41513f5) (w 0x1f9e30187dd8732 0x21ee33383950d51 0x237e1b980d505a9 0x100c4cf492586de))) (q (q (w 0x2a3c3ad494b877e 0x2b124c1cb6f08be 0x11041df89a3881a 0x1f845b783d31456) (w 0x186c35049fb8a82 0x234361871a944f 0x2c942228b530112 0x1ba41114a2d87a6)) (q (w 0x11244c14a758d7a 0x260e1eb85410aaa 0x11244fd8a6f0fd1 0x2a3c1eb85410aaa) (w 0x260c51584610eb6 0xf5c2a085550892 0x1d6c5478ac49307 0x11241e1845f085a)))))) (q (q (q (q (q (w 0x1d6e1eb85410aaa 0xc5c3f485630c59 0x297c34486910c86 0xefc20183f908d6) (w 0x159c3ad8a2b13c2 0x1fb42aa89830fd6 0xc5e1eb85410002 0x1f842888add0ef5)) (q (w 0xf5c000831709fa 0xf5e1648322862f 0xc8424d859b0995 0xd1c08886910d1a) (w 0x260e1a0868c8eb7 0x284a265c46b0995 0xe7c35549fb81e6 0x1a42554c6031457))) (q (q (w 0x6cc3384ab7868a 0x114c57f4acd8b8e 0x2bb62d789b095bb 0x12f2581c0331381) (w 0x183c1fd8b710976 0x260a25dc8930ad6 0x15a418f4b078cba 0x17045428b5a96a3)) (q (w 0x2d562418640950b 0x60a5abc2630d51 0x10bc2924b5b81e6 0x11f42a2850116cf) (w 0x130e22984c296db 0x15425bbc5af15b9 0xb2c1b84b7989ba 0x1f8c014854c96f7)))) (q (q (q (w 0x2562014c31709a2 0x2d2423584151666 0x1faa4acc4bd0466 0x16bc203895915ba) (w 0x1f8418b84d10fc6 0x14bc5a149598052 0x2d0e22983d314f2 0x11ac25e85131505)) (q (w 0x12f626884b1096a 0x2a0e32e82c70c7d 0x12ec3f483d30979 0xa43f083170002) (w 0x2d1c1ec44bb92b2 0x29e45b086230a66 0x114c2f98add1686 0x1f8425d87eb07b3))) (q (q (w 0x1f7c3f287f10052 0xc5c31386750f66 0xa626887e30002 0x1a2a25dcb6d0981) (w 0x1aa41bb84c30ad2 0xc5c01486590fc6 0xe241d540298002 0xf2c1e98696897b)) (q (w 0x1a5e53b87e28987 0x2a143f48ab31685 0x1f7c3f28add0fd6 0x1fc43f186270f66) (w 0x434b870f0fc2 0x1fa62d78029062e 0xeec38c84d90e0d 0x1f942e584c316a6))))) (q (q (q (q (w 0x1b121ddc6270fbe 0x190c34e824d0712 0x188c38681fb0d12 0x2b742f983d907ee) (w 0x1f9422983bb0fd6 0x189c33a87b30fbe 0x1f8c3f885330a5e 0x434b870f0fc2)) (q (w 0xeee3f48029062e 0x2cba1ecc0750159 0x1a3426086a904c6 0xa41dd86591396) (w 0x1552014c001062e 0x2f436043bb8a82 0x155423089f88987 0x15542018691064a))) (q (q (w 0xc5c0c0850d0a82 0x171a000c0010052 0x19944d340298412 0xbdc1d04181877e) (w 0x18cc1708656862f 0x19941e446978c5a 0x1c3e26e8ae28e0f 0x1a223d9cb0b0791)) (q (w 0x29441e447df8806 0x1fa6192868e8fcb 0x51c55747eb8c86 0xbd45384959830a) (w 0xf243008b1293f3 0x29e6076818694a3 0x2a1614c829d0d89 0x7162dc81c50b1d)))) (q (q (q (w 0x194a2dcc1430309 0x194a559c70b0e92 0x12445594ae387be 0x1a8434d845905d6) (w 0x120408984c88d43 0x2d0e32d863a965f 0x14561de83c30a29 0x1d225a3c2cf06e9)) (q (w 0x8842ec47498e16 0x2d861a586909693 0x10cc5554b6d8b86 0x1b12555c6a90d4a) (w 0xf0c3054b7d866a 0x1a0c30e83ae96ff 0x22fc1b84b818aa2 0x2e1627e8ac49707))) (q (q (w 0x19c25c3c6670d19 0x2e2e3458b89893e 0x17525c6c40d150d 0x10c403c4b8f8426) (w 0x227e2b5889e9723 0x6825c9c8f30cfd 0x89a5cac03101a6 0xdca374c6bd0dd2)) (q (w 0x124c1724b97846a 0x5a40fb824f084e 0x84c139416982d6 0xb9627f84cc849f) (w 0x2012213c37d0759 0x8dc1ba44938676 0x2e6e2b585ee9733 0x2bf25cec2130509))))))) (q (q (q (q (q (q (w 0x1b0a5cfc5bb0b7a 0x12f25d0c14b029a 0xb9c34f44bd866a 0x1af25d1c3890756) (w 0xeaa5d2c28d0522 0x6a25d3c3790666 0xdd25d4c28d0522 0x1ee25d5c37305e2)) (q (w 0x2eb63fe80130022 0xdca5d7c3390d89 0x345d64bb182b2 0x127c24c863a975b) (w 0x2ed604a82869767 0x2eca5dbc2931621 0xbc43544bb98ad6 0x275e31389d69777))) (q (q (w 0x254614389510511 0x2ef629480d70a49 0x2eb23a4c7491669 0xb3c1b84b358ffa) (w 0x5e4064817c975b 0x2cc42b58ae08193 0x1ee445f8b5495c3 0xb1c32e863c9663)) (q (w 0x2f060ec8282977f 0x2f0e1b980d506dd 0xcac47985050f09 0x2f1e0df8274978b) (w 0x269a5e4c0cf0a59 0x1a3a4cfc99f159a 0xbd416a4acd8c86 0x2f364f588489797)))) (q (q (q (w 0x9745e7c2f10749 0x2f4e18c837497a3 0xb425eac0d10349 0x2f5e320863b05ea) (w 0x26325ecc5f90d39 0x11f43204bdb88fe 0x18ec17a864097bb 0x91c4a04bdf88fa)) (q (w 0x2f7c168864097c3 0x8d45b24be388fa 0x2f9e14f8b1097cb 0xa225f4c1e10641) (w 0x79a5f5c1a30342 0x79e2d285ad040a 0x1fe25f6c21d04e1 0x70c4a04bc5978a))) (q (q (w 0x16bc31041c38396 0x21625f7c6910397 0x13443444bf19262 0xacc1854bf38c86) (w 0x2fde14a898097eb 0x2fe61db85751281 0x2fee20383fd0999 0x133c264802f1315)) (q (w 0x2ff620a85289317 0x1c425ffc2630c19 0xbc2d6471189a2 0x191433f4c01805a) (w 0x3016153894e9807 0x188a603c29504e5 0x18a434e4c098892 0x27241e44c0b8baa))))) (q (q (q (q (w 0x303e0df8270981b 0xaa6154838106b9 0x266a1c0c6070d55 0x19644fe499b837e) (w 0x304e30086a49823 0x30562f786b10a51 0x305e2ed851d0d65 0x305635483671829)) (q (w 0x305c60a83650d51 0x101c34588cb0d4a 0x18ec06c8c130792 0x30565d986590c7a) (w 0x196460a85810d49 0x180c1cc86a6982b 0x232c177857f0f2e 0x305434689cb0d12))) (q (q (w 0x196431e863b01b2 0x17a421785ee982b 0x301e0488c069833 0xda60dc3d30889) (w 0x144427e811907c6 0xf8e22b86248233 0x84c11b8c070001 0x101c2e381b305a2)) (q (w 0x307631e863b01b2 0xeb260fc091030d 0x115c3b24c21852a 0x30643588bfc9847) (w 0x15fc5d984070792 0x309e1c78c20984b 0x30a650188490f46 0x612615c1030965)))) (q (q (q (w 0x46608c8c2d80fa 0x6942f882331852 0x10545a581590bda 0x3640d982d1182a) (w 0x1844358863d0c76 0x307461281431832 0xf242e38a7b041e 0x16bc203857f1766)) (q (w 0x8ce2a08bfc841f 0x20c40e480f70621 0x2ff63fe884d0f12 0x1814006820b0231) (w 0x50c1b581a50bda 0x266420a82331696 0x18440f48a9b17fa 0x14342a085110d66))) (q (q (w 0x1a2c46582ef054e 0x11f431e80d9041e 0x8c42f641198c76 0x145c1a587970c0a) (w 0xbbc1de83c5082a 0x1ac41b5852883d3 0x82e2c085e70bda 0x4119c091145d)) (q (w 0x82c28e86b30c22 0x7a41e487fd1062 0x1f82105c0d91196 0x143655087f712fe) (w 0x1c3c3c5497f864a 0x1c3e41988410ffe 0x1474359861112fe 0x1c3a4bfc46b054e)))))) (q (q (q (q (q (w 0x25fc44286110a1a 0x4640f4820b0a26 0x11ac1538c1508fa 0x1a2c46583251766) (w 0x18f431d80d9041e 0x7a650e87f88233 0x8f400489c103cd 0x20340a487a28417)) (q (w 0x283c416420f9406 0x1fe2286c5af1406 0xf2c286870f9406 0x8e40d281e30b5a) (w 0x170c3cb82c70416 0x16042f886050b5e 0x2ccc57085ef16e2 0x183c25c851d0a82))) (q (q (w 0x18ec06c8c1514de 0x46608c84d10c7a 0x17bc2f48c170c75 0xbbc3cb88cb0462) (w 0x1a242bf89cb0d1a 0x18f431d80d90232 0x12e64fb80008417 0x307c000450d8286)) (q (w 0x22160768c1e8c0b 0x111a4bfc4530885 0x254c1b94a9b87a6 0x1e5c11883250a46) (w 0x364465857f05de 0x155461480008a47 0x17c4131837302b2 0x269c20185230bda)))) (q (q (q (w 0x82c35886110c1e 0x16bc2bf87970462 0x272c34488cb05de 0x36460a81190d1a) (w 0xdca08cc63d0c76 0x82e60c85e917fe 0x88c291c6c10ddd 0x4400687208447)) (q (w 0x343de45ed90aa 0x7b2465c8110022 0x2a8614282810c26 0x340d181a10505) (w 0x17c5724ae18022 0x232a572c2850506 0x2f0c57248cb8026 0x2b860098ae09667))) (q (q (w 0x8a4599cb3306e5 0x225e12e88969697 0x2ff60ef810d0645 0x231631e8aa71189) (w 0x2ffe1ba825706e1 0x16b260bcb5d07c9 0x15ac2d34c1d8ad6 0x30a617b836e984b)) (q (w 0x30be10382010505 0x1a92618c3991249 0x8b44a84b5796ae 0x180c2f44c338512) (w 0xdca61ac611045a 0x159a61bc22912ea 0x30e62d585a90c1e 0x30a261dc6110d65))))) (q (q (q (q (w 0x8041404c2985de 0x6841914c3d840e 0x31062b8863c987f 0x184c3594c438d66) (w 0x311e1778322988b 0x1a1e26486870c75 0xc8a624c4811319 0x19144334c4b83be)) (q (w 0x313e32c86a6989b 0x1ea628c5630ffd 0x10d605680b5086a 0x228a629c39506dd) (w 0x8dc2f748a38c22 0xf042bf8a7298ab 0x316611b8c2e98af 0xa0262dc1d71769))) (q (q (w 0xa8c0eb8c5d812a 0x117c23083c898bf 0x10cc201846298c3 0xac018828698c7) (w 0xc745ea86b118cb 0x101c53d4c678642 0x1a42634c68b0d1a 0x19c424f83bf14f6)) (q (w 0x108c3e84c6b98d2 0x187c12681f705c6 0x1f46310869d0d36 0x31b620c81570a51) (w 0x119e23383bd08d1 0xbf44f7806506e1 0x97c141446985ea 0x902637c6b104b6)))) (q (q (q (w 0x30bc638c28700c2 0x31ce10382010362 0x2ec263ac5b10c41 0x150c1724bb18736) (w 0x31de2a089e085cb 0x1a9a0afc06702bd 0x149a63cc667072a 0xe743544c7b82b2)) (q (w 0x31fe10e85d498fb 0x320620383fb1125 0xa1a641c5c30b4d 0x149a642c5a70412) (w 0xc4c3484c878a8a 0xf22644c5c116ba 0x158c2c94c8b8b82 0x1f8e49a87e2991b))) (q (q (w 0x24d640284e30ef9 0x323e41f84db17e1 0x324626d84e30f09 0x32443c884dd108d) (w 0x20b427787829923 0x325606c82d69927 0x20e264bc2f50c6e 0xc72649cc911926)) (q (w 0xff45194c9985ea 0x13744224c9b898e 0x1841414c9d8f1e 0xc7406882d6993f) (w 0x11242aa4ca18642 0xf0c30586ae9947 0x231e11c88c6994b 0x1e264fcc9f050d)))))))) (q (q (q (q (q (q (q (w 0x8141434ca7886e 0xa7c3114ca98412 0x32b616283709957 0x32be26886911925) (w 0xdc41b9823517a9 0x32ce4be86229963 0x157265ac6690791 0x3940a04cb7932e)) (q (w 0x145a65ccb730692 0x2e4265dc3bd0786 0x15fc53d405d80ba 0x21ce2a2887294f7) (w 0x1a92485c6111215 0x4c3cb4b918cbe 0x2f063098bc08f2f 0x178a625c1151895))) (q (q (w 0x67c5fc44f989f2 0x231e30888c68bc7 0x60251ec92b1479 0x15ec5594181878e) (w 0x88e0cd82229567 0x32e25fcc93118d1 0x13dc3ad4c698376 0x1d6e2bc8afc89ef)) (q (w 0x70a57ec577173d 0x15dc4d641c38332 0x2e162838b84935b 0x2f925cfc541143d) (w 0x183c44f4be5801e 0x2e162a08b84913f 0x232a65cc25b0c15 0x19cc31e48cb9022)))) (q (q (q (w 0xac58d4aa7954e 0x32f60ef8af69637 0x226248ac6131229 0x158c2c7489984a6) (w 0x330601181ce997f 0x1d52661c4550ee5 0x96c1204cc588aa 0x1642663c283193e)) (q (w 0x6fc1434cc987a6 0xbc418f4ccb80fa 0x333e1e98864999b 0x1902668c1e117f1) (w 0x33441904cd381ae 0x169c5ae85c899ab 0x21942d888708b93 0x303654c8c0c99af))) (q (q (w 0x17a42f380690479 0x336637181ce847b 0x18f2459c8b30b7d 0xbf43454cdb8b3e) (w 0x1a2c17a831e99bb 0x1974668831c99bf 0x30643064ce18586 0x16c4436460d8bd2)) (q (w 0x16c44344ce390c2 0x4c5f54ce590be 0x44009872e99cf 0x16b2674c859001a) (w 0x191441d4c17982e 0x15042944ceb906e 0x1ee21b807a99db 0xc7a677c1d50635))))) (q (q (q (q (w 0xb2c4624cf18222 0x33ce2a286b2918b 0x217267ac25b06dd 0x33de42c88550c8a) (w 0x1cbc47086450bd9 0x33dc00680110026 0x4400981a699ef 0x1e5a67cc57d001a)) (q (w 0x4c0d04cfb857e 0x33fe22b876e99fb 0x1bfa680c24714e9 0x191440246ff8db2) (w 0x24d649a87f69a07 0x2cca682c5b10cfd 0x18ea683c2370c22 0x11f451b4d0988fa))) (q (q (w 0x51c0a286c29a17 0x3c607886c29a1b 0xdca687c1590a51 0x34461ba8cfb072e) (w 0xc7a689c0950511 0x345616589450062 0xc40ed8cfb063d 0x3466542870c9a2f)) (q (w 0x19ba68dc4571321 0x19be35486ab16fe 0xc825bfc10d0279 0x1a4268ec02d0056) (w 0x19c268fc4030802 0x25d2338c2cb057e 0xa2202fc37500be 0x17c1b74d2183be)))) (q (q (q (w 0x348e12e8c9e80bf 0xb2418f80cf06e9 0x19bc12f86aa9a4b 0x34a636a8cd89a4f) (w 0x14b2695c2090b91 0x44c18f452d881a 0x34be0f0831c9a5b 0xc7c19081dd19f5)) (q (w 0x34ce0ee8c169a63 0x19f269ac15b15c9 0x34de3ad8afd09be 0x33e269cc2b30619) (w 0x33e269dcc29185e 0xdc269ec341068a 0x29c44fe4d3f872a 0x350e2a283e49a83))) (q (q (w 0x1e2400880130ef1 0xd8a6a2c789001a 0x17444c3852b0286 0x7541904d47881a) (w 0x8a45e14d498686 0x4c00681a29a97 0xb06160831c9a9b 0x1e0a6a7c6590d15)) (q (w 0x1f126a8c10301e6 0x354e0088013001a 0x2401682410509 0x1dfc07a880a9aab) (w 0x1df407a87f69aaf 0x20fc6a94d599aa2 0x4c00687009aa7 0x17b26adc84d0022)))))) (q (q (q (q (q (w 0x72413a45ed8026 0x151423e85269abb 0xfe420088729abf 0x3586048844690e7) (w 0x40c1874d6387a6 0x9c40278be09acb 0x5245ad4d6784ea 0x35ae10982709ad3)) (q (w 0xc426b6c32b0755 0x14c1124d6f8562 0x68a6b8c35d06be 0x682085c10b021e) (w 0xc417e8469111a 0xbd417d831d063e 0x35ce1598a90821f 0x35d62a281031059))) (q (q (w 0x35de33f858917e9 0x1a226bcc6a91075 0xa0a6bdc5830afe 0x127c28c4d7d8626) (w 0x26760db899c9aff 0xa1a6c0c1e118dd 0x14bc3854d8383ae 0x2ac61c48ab09b0b)) (q (w 0x189431084591131 0x1164375854e9133 0x361e27284eb0e1a 0x362627284eb0e15) (w 0x19546c5ca850e95 0x1a0c33f84e505d6 0x17d46c44d8d8756 0x153a6c4c61f0aa2)))) (q (q (q (w 0xa8c3e04a27944e 0xb9c5594d8f8542 0x1a741d585330a5e 0x1c326c8c5f31312) (w 0x194a6c9c5330a5e 0x18326cac2e71b16 0x13ac5034d978426 0x36162998d849b33)) (q (w 0x366e0f2810d0641 0xeaa6cec6271941 0xfcc33e4d9f91d6 0x23540f08d2a9b43) (w 0x9cc00e81d29a57 0x840e84da384e2 0xdec1bc8bae9b4b 0x2ebe14a83ad115a))) (q (q (w 0x369e2d38ca90b91 0x17a6d4c1d50f81 0x54446d405f846a 0x5ce03681729b57) (w 0x22526d6cb5d0791 0x1b842a68da3092a 0xdec38686bd09ca 0xcd41d6821d175e)) (q (w 0x2e626d1c8ad0672 0xce43ad4daf819e 0x36ce24189729b63 0x16c42ef8cc10b1d) (w 0x1af437081d09983 0x17fe21485fe9b6b 0x24b26dbc2390509 0x300460b492d8126))))) (q (q (q (q (w 0x1394275875a9b73 0x36f629b87a09b77 0x364c514ca290a99 0x12f41d58d990d8a) (w 0x370651483aa9b7f 0x20da6e1c14d0d69 0x14443464d739ae6 0x23ac540868c9b8b)) (q (w 0x367a6e3c8cf064a 0x7646414dc986fe 0x372e308856b1907 0x9440a6808d1281) (w 0xc1434e8361030e 0x20745488b110562 0xc9c1bf87bf105e 0x7c410988cf1b9b))) (q (q (w 0x190c6e4865d0f82 0x20d411687f71b8e 0x35ce10987f71ae6 0x20d46e3c6111499) (w 0x1f026b9cd73105a 0x17cc2ea4dcf9b96 0x18f42b082131ba3 0x37326b9c80b1ae6)) (q (w 0x1fdc1bf83ab0652 0x35cc40586430426 0xacc1098a909ae7 0x202c3fb8d73106e) (w 0x144450e882c9ae7 0xc0c6b84dcd89a2 0x1b5c2b086ed0b1e 0x1a742f885fd0bd2)))) (q (q (q (w 0x16bc193832906fe 0x373434686910c86 0x233c192832b0f06 0x9a43df882f1066) (w 0x4626e9c8350c22 0x243c2b585f10d6e 0xdfc3fb8dc91ba6 0x1bb46b84dc9906a)) (q (w 0x2a4458882450dae 0x374e1bf87bf105e 0xacc4678329064e 0x9a46e487f7106e) (w 0x2af44f685589b93 0x375e3218af29bab 0x1a742d78bf30aa1 0xdfc2f98add08a6))) (q (q (w 0x375c3464bf3905a 0xcac3c18bf30a22 0x1fdc467832511d6 0x11c26e4cdc906fe) (w 0x18cc36c864b0e3e 0xd7c10c814b0c5e 0x372238fc37f1522 0x60a6b9c80b1ae6)) (q (w 0xf8a6e4c35f060a 0x6fc1884dd7853e 0xd8403e8b9c9bb3 0x1f41434b9d830a) (w 0x16d46c281a89bb7 0x37762f98add13fe 0x1f46efc1bf0501 0x35b43c14de18622))))))) (q (q (q (q (q (q (w 0x23426f2c7f71bc7 0x20c44ed8de78286 0x37ae07f86b49bd3 0x1ad407f8081030d) (w 0xa6c14b83270d7a 0x5341bf8b110756 0x62c3b189db0296 0x1fdc3df882f103a)) (q (w 0x276e4058d73054e 0x1e826f6c37f1bc9 0x37b44ed8def953a 0x202c1bf8d73054e) (w 0x53404686b493b7 0x2fcc6e94ded8296 0xeac4758329064e 0x151c1bf82690fee))) (q (q (w 0x2fce4058d73054e 0xa9c5f98de91059 0x276e4ed880b1ae6 0x1f025f9c3851539) (w 0xeb26b9c39d073e 0x259441c4dd3853e 0x35cc10482071a9e 0x1aa26f4c28b1076)) (q (w 0xebc4758df18cb2 0x1fdc1458de91be7 0x250a6f4c9db1076 0xddc6e949438c86) (w 0x37d414f8df29beb 0x276c41d818b0ec6 0x37d647583ae9be7 0x276c41d84c11b3d)))) (q (q (q (w 0x8143008cc69bef 0xd2c4e58d4f16e6 0x37dc3518c411b3e 0x20ec6b983771062) (w 0x20ca6fbcde913b6 0x2b946fcc6131a0a 0x96c13281790192 0x7642b58b5c8193)) (q (w 0x18041e48d051066 0x239c09f4dfb9062 0x14546aa820302f2 0x182c6398cc7086e) (w 0x3243e0865f1bf6 0x1aac32186591072 0x276c41d86a90cc2 0x1a04268855e886f))) (q (q (w 0x10dc6fd860b0866 0x20e406487c10cbe 0x198435586430cb2 0x37e44ed883b0d52) (w 0x190c32c883911d6 0x3264ed883b0d52 0x32221bc4591a31 0x3266f98de91bee)) (q (w 0x1e8228ac22106c1 0xa2c40580c9084e 0x5241be8b9c9bd3 0x20ec32c8d9e9be7) (w 0x202c3d0837d13b6 0x37dc6208df29bef 0x3246f4880b0f42 0x37a630187c08193))))) (q (q (q (q (w 0x60c6f9c3550619 0x1fdc1958de51bef 0x3246f2c7831ab2 0x10cc4f640c99016) (w 0x37ee300856c9bf3 0x1af232bc48d0cad 0x13444e146e18dc2 0xa8c3488dfd8ec6)) (q (w 0x32aa6ffc82d0412 0x1f04151876308ba 0x199c35585f104be 0x20b44b288391af2) (w 0xddc14587f71076 0x20e42888b009c03 0x1fdc700818d12ca 0x1f02700cad30516))) (q (q (w 0x7cc6da4e038cce 0xacc4608d390042 0xc42702c37906f6 0x20cc35a81cd01fe) (w 0x84c1228bc10d7a 0xc9c0a5814d06ba 0x20741d683ab06be 0x20dc15987bf105e)) (q (w 0x35cc3544e0783e2 0x3fc6ec4e099c0e 0x1f042f1852718de 0x199c355824508d6) (w 0x35cc1ae862f0c62 0xc9c0a1814b029a 0xd7c70388eb0652 0x20dc15983ad0756)))) (q (q (q (w 0x380470486430fee 0x202c3fb89db1076 0x25946bb8e049bb3 0x1efc417883911d6) (w 0x1fdc41b82b30c5e 0x1acc30988329aef 0x54c5724e058ac6 0x184429285270bc2)) (q (w 0x2c72703ce05106a 0x20d414284531a8e 0x2c76317860304b6 0x28fe2d78a3f0aa1) (w 0x1f041a58a0308a6 0x20b258ec5f1163a 0x1ac458e8d478a82 0x11ac6bb86671c0e))) (q (q (w 0x1aac134862f0c62 0x20dc15986a90c86 0x276c41d83770fee 0x276c7008dd91016) (w 0x96c3554b1d8192 0x2c7454f87a09aef 0x1fdc06488370566 0x125c06f40c99016)) (q (w 0x18ec2e18dfa81bf 0x272c06c8d4f16e6 0xe746b982d10696 0x367c32c84c10d52) (w 0x32441d88311bb2 0x98c4d0449793b6 0xa9c24b8dee9343 0x329a24bc80b0192)))))) (q (q (q (q (q (w 0x5dc0bd86af0316 0x35406581b705ea 0xb4e16c82d3001e 0x5ec0c58265194d) (w 0x3c06a80cb02ee 0x1aac31a8c9717ae 0x1e84169c2d30d52 0x32424b837706fa)) (q (w 0x3264ed883b1016 0x379216cc643130d 0x149a064c80b0192 0x84c1b044978a82) (w 0x31842af46af850a 0x276e2888665130f 0x5f258ec6591885 0x142463044a18942))) (q (q (w 0x1302621c5590ab6 0x18924d0cb1d1342 0x3fc0c349b7936e 0x53435a808b163b) (w 0xeb46e48ba50296 0xdfc2b44c978756 0x325c19383aa994f 0x376614a8b10992f)) (q (w 0x1efc417881d192d 0xdfc3f08c978fee 0x3796064880b1076 0xc2a6f7c307030d) (w 0x370a197c32f0382 0x17cc3104dc38296 0x38066e186bc9bf7 0x26ba6f5c0f91bd5)))) (q (q (q (w 0x85410d81c70382 0x382610e835c9c0f 0x30544868835054e 0x1f8464b880a9c17) (w 0xa541384c978192 0x15ac41a821d1c1b 0x18ca705c8331c16 0x159432bc62f0cae)) (q (w 0x1af436286dd0e96 0x384619483271c1f 0x26ba709c56b1829 0x6c1488e15810e) (w 0xc3c1a9827704e2 0xdec0e48e179182 0x20bc40e8e169c33 0x169a70bc37b0f7e))) (q (q (w 0x183c2b5863d1286 0x14414a88b49287 0x26bc4a188350bb2 0x20bc40e82a706a6) (w 0x324a70dc7bf06f6 0x169c2d7868305a6 0xddc307856b1286 0x202c64b837d0f42)) (q (w 0xb4e6f288eb1072 0x17641b180550985 0xc341698835043a 0x1af436e81bd1c36) (w 0x6fc0e381c10352 0xde41bd86271c2e 0x20e44758e191066 0x1fdc06487e1192e))))) (q (q (q (q (w 0x207441787bf1016 0x191c060847085a7 0x130e38b862f0c66 0x159410e8dc306c5) (w 0x6a435e86dd0986 0xc345fa832f038e 0x386416988370566 0x1fdc3df882f103a)) (q (w 0xde41bd80c90fc2 0x23ac41c880b192e 0x18c43218d7885a7 0x6c36080c1065f) (w 0x6a413882750436 0x2fd41888329074e 0x7246f888370566 0x1a4c3df882f103a))) (q (q (w 0x130e1bc837b06ee 0xc2c1d38bed1c21 0x175a4a1c2b306f6 0xcba5f6c05512fa) (w 0xd8c5f686c1018a 0x1d2c32b8565043a 0x6a435e86c50dba 0xacc4a181c70382)) (q (w 0x20742618df1106e 0xddc34987bf105e 0xb4c33a837906f6 0x1f843fb880b192e) (w 0x18ba169cde50192 0x1ccc0d485650c92 0x130e00d89ae865f 0xa3c70a808f0fc1)))) (q (q (q (w 0x20bc40e827704e2 0x1f843fb880b0f7e 0x10344bf408f8192 0x250e06c82d0851f) (w 0x190c33f81fb011d 0x9c4153856b0c7a 0x16fa047c0c90fc2 0xa541d44c9787e6)) (q (w 0x14414884c29c23 0x175c1388277061e 0x7241a98e0c8987 0x38560e488c11c22) (w 0x3243f088eb1c21 0x2d740df808e9c2f 0x183c2b586010792 0x385441983531062))) (w 0x3243f0883911d6 0xddc354865f0d56 0x1fdc15988371c2e 0x47cde51016))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(20,128108541313201),(46,111611974123661),(47,8781492450084345192587),(53,61057026490673648194666635),(61,1067447680156934282),(71,74962071749694239374229555),(100,963872587053916246),(109,63475173277808086433841299),(111,10183021592041931055122),(120,123615100178949695544115210),(133,968367938397724810),(135,134702725259445),(140,9187577560622870315190),(175,914332989407846546),(180,1115162498626862568999740453831568170053509146),(185,56825417187140972093513867),(192,1139547610359202005),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(225,2089335797133173826439968242941962),(226,544992186337779753),(229,15637250096),(231,10846928735012546469894),(232,10847144907794660253702),(233,10847144912192706764806),(243,71939609680754869359984774),(244,123157516845110),(245,1035923583082487942),(246,1035927981128999046),(247,1035927981531652230),(261,76171108344370893549813914),(263,8264979100321725612059),(267,2170465435547780508135207559380998),(273,163425616307353245215308726278),(274,10994736874783114616842),(275,10994736881380184383498),(281,5838921775),(286,71939794188743396533059756),(287,1053937981860438154),(288,1053944578930204810),(295,94011465785358),(327,13623894030),(340,562982392705753130),(348,11289668611578937106450),(349,11289920813158069854226),(350,11289920815357093109778),(352,828762948898177171),(360,837769598330101906),(361,1008923976758902870),(362,1089971177462849682),(363,1089973376486105234),(364,134704335314994),(370,1013428126947156118),(395,851282596570955932),(407,67128468243458542767206983551720685602),(422,136351858475181),(448,139101979771053),(477,15101264080),(491,842273746773524627),(492,53199119357155448965939336),(493,824250001340702771),(495,13761721467540317995042),(497,6979715089),(521,1486246156249423882),(531,3959816221),(538,435806883542358030672054009992),(539,2028481146123219314910669719347234),(563,15034097808),(564,134702725243019),(568,1522263958689046546),(569,1522279351851835410),(571,1139544311555875029),(585,1116992766971658265),(587,15101214874),(592,8006846298075407032460),(604,1425434),(605,9335174031210213744855),(606,8389599285),(608,139104933011692),(609,9866329277975630182354388247524113344693327413282),(613,972895730300797011),(635,9187518998433074962585),(636,9335146994218279608473),(640,1121521666105204940),(641,1026940026482163865),(646,1425563),(650,481918149437112331),(657,11031450212346624032774),(662,122059884806219),(683,68727262240827),(690,194620672491619),(691,16242262243),(692,1515580),(694,15705358563),(695,16242229475),(696,16040878255),(721,1139547610493149365),(732,1269774),(735,13282196222757367775272),(739,128108541313192),(740,9150657044280012767398),(751,66527366496326),(753,29922832695026112912244742),(758,8929251051358054056050),(767,2515288693821595332952751874785324),(770,1425430),(772,138554371817676),(773,130307833036972),(774,9298230999068712468650),(809,13724918087124272185396),(810,13724936101522781667380),(811,112434676557185976996626482),(822,999917878961135639),(823,76473708765685620539818156),(824,9298262511619103187123),(825,1135043461982617780),(835,616567590146589204267715207318),(842,32989308600349),(843,112434676557185976996888658),(848,170161124192868125561281504387281610932290),(855,71937580309192385799610394),(858,14351864145614343323654),(859,134698563895356),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(868,3318025),(873,3350811),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,8228094636420488282251),(880,10884029392041627942946),(883,3350823),(884,2150183023526277184971203076702218),(885,20605488368702659740253697723727413314),(888,3350827),(889,282280554095039643588122443794),(891,11326598117525976858630),(892,3350835),(895,11695686131284848214050),(896,1035908187906162790),(897,8523395679382683443335),(898,3219787),(899,9335174032309725266120),(900,3285347),(901,14942313105852063088706),(902,15052993570294320398402),(903,1008906379337728054),(904,999917324843294791),(906,75264118773201901591347400),(907,3318099),(910,3187027),(911,170160293283374085117801793639772844261410),(912,1089951383434608754),(916,307039356319737415769300418588),(918,702641815480746012),(919,1116972981198831736),(920,136355885244595),(924,123314123368387317909225538),(929,122408203798455938494070850),(932,20605488388510002600252167781001789506),(934,544999333566062641),(935,563016481660305512),(936,1094503367211393228),(940,66526292623385),(941,309517956149306867213540851746),(956,684627416971264024),(971,1026919683100868776),(985,9335174026262411313352),(986,1139541563380875469),(988,819735405792378934),(990,837749804301860922),(992,963869287847886934),(994,1008886590141939808),(997,3959881757),(1000,20771540461079818354592964227447070754),(1002,14905419600110645739554),(1004,1135006073687965820),(1006,139104060137645),(1007,1121530462131069129),(1009,9150593984535890436142),(1010,9335174027361922941128),(1011,139103993028781),(1012,1121530463204868153),(1013,1121523865060548665),(1081,133605092892873),(1082,13429788191944845393964),(1083,11678122033),(1084,6510166086),(1085,139104932552885),(1086,6980165699),(1087,6980165667),(1088,1026940026280878283),(1089,136349106503729),(1090,1237039),(1091,1117019166458323040),(1092,9150621011629736509529),(1093,8486186887577254764633),(1094,846779546229465235),(1095,102816283074587),(1096,458769),(1097,1094503917638443206),(1098,66528238952536),(1099,589315982808027558088768069766),(1100,141574081956659439493087107318158106886178),(1101,8486326530506415587462),(1102,100615380738099),(1103,74962366992199753001402566),(1104,133605562704074),(1105,1058448728514674830),(1106,2515288693821595256373964144181282),(1107,463901001410535466),(1108,828762948495417479),(1109,1094478076094898346),(1110,458799),(1111,101167351095319),(1112,6752310054181652938822),(1113,2434149150677748454006948261855266),(1114,481917598943272974),(1115,66526963753040),(1116,9150593984536695668794),(1117,544984488548442160),(1118,66526963695664),(1119,1094477525801844870),(1120,66524144877606),(1121,68723436617776),(1122,76171477315281164759933111),(1123,1062978716488294539),(1124,3691192334),(1125,837768498281513018),(1126,139104596893867),(1127,8389091384),(1128,125359426371738),(1129,247617025508219547944967749660),(1130,8781695141208057634991),(1131,1121523864993988761),(1132,1139547611231568050),(1133,963850593868234838),(1134,2176963522319282823190),(1135,73146948904729977818603690),(1136,1134987379708313724),(1137,8781690611216795689130),(1138,2072805),(1139,963870386218524806),(1140,8781442908839042203787),(1141,1117010367546572857),(1142,1040432131183337622),(1143,9150593984536427307062),(1144,9187573042176412975271),(1145,1117015865104793657),(1146,614054529363309102598229131288),(1147,1121496924475826326),(1148,14315123807345938333762),(1149,1139547611231617208),(1150,133606032556210),(1151,16309330098),(1152,103366643826827),(1153,67706745750898610778406958),(1154,999917878961684627),(1155,824241204979908742),(1156,8781708627814328426662),(1157,1062978718233223343),(1158,1139547611231699122),(1159,1094504467595583658),(1160,1139547611231748312),(1161,1044962120432017583),(1162,1040432130981970062),(1163,138548934582331),(1164,8389001245),(1165,1035930179346415677),(1166,1089973374874959933),(1167,8781492448434473517195),(1168,8389460045),(1169,66527366266918),(1170,8929070911221921120426),(1171,8634085096041432768608),(1172,116560246309013),(1173,16309330130),(1174,8781492448984833335435),(1175,1035930179346415643),(1176,16711983288),(1177,842274297670213779),(1178,9150548930945954291766),(1179,1139541563380678829),(1180,481918149437284378),(1181,3758481425),(1182,102816753819802),(1183,2028448957264014187361744988487686),(1184,2028404384168011861222355525255174),(1185,950361788171845811),(1186,1094477526137757862),(1187,1117021357562339383),(1188,25841341964302),(1189,76171514204266814009647305),(1190,828762946816860199),(1191,563016481592983602),(1192,71939720181062681064751242),(1193,1548344),(1194,136349642858551),(1195,9150422825756194070571),(1196,15089828501748160110606),(1197,463901001343385614),(1198,563016481593065532),(1199,463924642386993199),(1200,1071985919098314891),(1201,1071985919098216587),(1202,8120623152),(1203,66527366414392),(1204,9335052385084423102562),(1205,1071952929722843179),(1206,16980541501),(1207,16979501117),(1208,16980082805),(1209,122059885076627),(1210,1071960626908471438),(1211,517946946456313882),(1212,1103514963975757970),(1213,517972787932512298),(1214,16980082797),(1215,6510166030),(1216,3691380761),(1217,1121530462130856117),(1218,139104932765884),(1219,8412728726289198088337),(1220,68726658138172),(1221,8486502191235264069775),(1222,8486502191235264069766),(1223,1094492920508293259),(1224,68726658039856),(1225,999917328870744214),(1226,1103507267595632840),(1227,1026944424662982860),(1228,1121521666642092236),(1229,100615380688935),(1230,136351858401432),(1231,623997044361362754163825082568),(1232,626472924476790952621533159580),(1233,1089993169977376843),(1234,136903694032953),(1235,9187577553475574890696),(1236,1121515066820534441),(1237,1035929630799093894),(1238,2454431560583041301546289728946210),(1239,16616688732438838669006218255830958086),(1240,9298280542513307254996),(1241,1049464071731683532),(1242,1094477526070509718),(1243,1121530459982528560),(1244,1094477526070542490),(1245,123709957939360),(1246,16980475965),(1247,1139547061408858329),(1248,119311374540934),(1249,6510280721),(1250,1094496769738989718),(1251,68916963040788673358667911),(1252,133605562687642),(1253,136905573990569),(1254,819750799357165583),(1255,14563418204),(1256,851278746333962378),(1257,5838684185),(1258,1094498968359362743),(1259,124807925784691),(1260,828762948898046099),(1261,626472924550604970303599878289),(1262,563016481593032760),(1263,1099011915513651410),(1264,128657760338124),(1265,8389066781),(1266,1135011022027186332),(1267,1013431976446304413),(1268,34760565358550211042435099),(1269,68726658187338),(1270,1026944424662892697),(1271,134702725243050),(1272,213009),(1273,3959660566),(1274,1026938926702100680),(1275,385050),(1276,134702725243034),(1277,10402324505),(1278,1099011914909311159),(1279,59380540907593),(1280,68726725247035),(1281,7248609377),(1282,1071985919098437771),(1283,6510280777),(1284,100616656593031),(1285,180241),(1286,123314123386402266510065730),(1287,48384350666807),(1288,134698295418968),(1289,1269782),(1290,436896997308817433),(1291,5838921754),(1292,10402586679),(1293,8966176068551893532811),(1294,794712),(1295,129207516152013),(1296,1171478),(1297,56630755123222),(1298,68725987016733),(1299,563003285909766193),(1300,4612231007314788188217),(1301,139104060022941),(1302,284758249370278387237243076642),(1303,5838921742),(1304,5838921745),(1305,8486502191785355919560),(1306,14026637416),(1307,999917878962176135),(1308,1121530462130856089),(1309,47832514355250),(1310,9298276039463033012434),(1311,1121497469332234320),(1312,136901546549337),(1313,7248551984),(1314,75264635318071910108684488),(1315,136904298914000),(1316,14026547288),(1317,8486331036855090659496),(1318,1949921),(1319,14899822619),(1320,76473708765686172980248776),(1321,13623754822),(1322,1067476821644869837),(1323,824256049930616982),(1324,116010490167411),(1325,14899429451),(1326,1053964372286849162),(1327,8929278096048381395148),(1328,56630755123282),(1329,950360688727310483),(1330,9187550532427432263849),(1331,972895731106103367),(1332,8781690634857771532385),(1333,8781695141208057634985),(1334,1121529913046130869),(1335,15772475614),(1336,1103484725191131290),(1337,8781695141208057888968),(1338,2028384577127457100133599765872650),(1339,794716),(1340,1237006),(1341,128108541313191),(1342,134698563764284),(1343,1121529911972389045),(1344,1777761),(1345,1121529911972421813),(1346,1842027226665984034),(1347,56631359103050),(1348,139096341807160),(1349,68726456852557),(1350,136904768422005),(1351,999917878961111057),(1352,68723436568618),(1353,101167352135815),(1354,2150183021712667094620374800023562),(1355,262473514573404318147650568258),(1356,122059549261963),(1357,56630687907854),(1358,32989308665885),(1359,3959832605),(1360,55012618834602977764950150),(1361,1237018),(1362,20106601897586841678289148997976522786),(1363,9298276039463032750258),(1364,139103992914077),(1365,139104597393617),(1366,139104597393612),(1367,15089828501748159987722),(1368,15089999657227509891106),(1369,297140974714950986839901093940),(1370,2028456387322249135360833805762570),(1371,1121523865061089449),(1372,5838675985),(1373,70729097265498520043225259),(1374,1013431975707648145),(1375,1450040),(1376,12507189738243388162054),(1377,810743601982406702),(1378,1089993169977376970),(1379,11678122044),(1380,68725986951197),(1381,544999332492271641),(1382,1121523865061097589),(1383,145657470096019569166547312004427082432546),(1384,75264635322574957228515506),(1385,1450044),(1386,71939646596776408078729384),(1387,1548336),(1388,14899429459),(1389,122051696975897),(1390,68726658236513),(1391,1121529912979284173),(1392,71939498793112749145948328),(1393,2434178864865468816020628893401122),(1394,8781442908838840983698),(1395,134697892724818),(1396,58830449516621),(1397,8523395679932775022793),(1398,9298280542512233480297),(1399,101167352135706),(1400,116004383023126),(1401,68727262240828),(1402,6510313549),(1403,8929061901822569136274),(1404,123709957603409),(1405,3959660561),(1406,309521583849251543470790049826),(1407,68726658236496),(1408,15101264032),(1409,119311374540951),(1410,1121530454144155708),(1411,1121529912375042229),(1412,12416163869),(1413,1139547610627612876),(1414,14898782235),(1415,9187451394952519974969),(1416,8389091376),(1417,1139547061408858324),(1418,1515568),(1419,103366643630131),(1420,103366642786331),(1421,999917328870269063),(1422,3691102215),(1423,12027736550504988753992),(1424,68725986951245),(1425,563016481593188444),(1426,63227757641747),(1427,68727262240860),(1428,1103485275349622938),(1429,9187550532427432255689),(1430,623996742166823858302160109778),(1431,8966117537701804040339),(1432,73450582312183234219262006),(1433,8781496958631842013354),(1434,819754099772031030),(1435,8191327264457341984921),(1436,1139544311555596466),(1437,1040432681274646678),(1438,6241755206),(1439,123615616849935886723506194),(1440,12470512452569527910470),(1441,1121529913046376658),(1442,130307833028746),(1443,1094477525197996179),(1444,481939041164943371),(1445,8781496958631842013357),(1446,12470521474612927840340),(1447,534854176828931903333271257224),(1448,100617260548156),(1449,1486246156517867590),(1450,133605830836371),(1451,16980541613),(1452,13623754766),(1453,3691200537),(1454,1071983720075436198),(1455,103366643826845),(1456,1121523865060974745),(1457,1089975025887764626),(1458,8929066404872709161106),(1459,130307027779789),(1460,846779545692643467),(1461,1058449279075721355),(1462,1121523315305160857),(1463,1090000317541171405),(1464,8781695141208057913558),(1465,1121521666105114777),(1466,111056580698134),(1467,128101494120545),(1468,53332153073689),(1469,1094478076094898330),(1470,123617129618052972596756514),(1471,65288783485251954930679943),(1472,66526963761208),(1473,8965964399367460831366),(1474,1121529363223486666),(1475,1139547609419415733),(1476,1135041812513890484),(1477,76171514204269013099806900),(1478,111607343226967),(1479,94015492808802),(1480,139104530301141),(1481,74961665777173691131297888),(1482,116009685147786),(1483,846779546028163211),(1484,1058448728716075162),(1485,8966189605742276329642),(1486,8781442908831458222106),(1487,129207717478605),(1488,15089733922307694616582),(1489,8389361717),(1490,14315123789751940145186),(1491,3959857177),(1492,14905419600110645796898),(1493,102816485294234),(1494,1094478076094660755),(1495,15089981642828866248738),(1496,139100771664029),(1497,133605831155925),(1498,8781442908838572466311),(1499,68723436544017),(1500,1094503917571219669),(1501,139104596959411),(1502,14899822739),(1503,1121529913046163637),(1504,1040428282691272873),(1505,103366643761299),(1506,8265118744350733107257),(1507,91812442529806),(1508,999914579554394259),(1509,1103514961828012178),(1510,9298167878296594546762),(1511,1135011021960085660),(1512,1135011021960126620),(1513,6899906535768877908119),(1514,98416425255046),(1515,8966135548799832473746),(1516,563013732276863021),(1517,8486502191231237513350),(1518,133605831139506),(1519,133605831139509),(1520,16616688737389691836617105506075492358),(1521,8966135551548611543186),(1522,8929066404873044705419),(1523,8389091345),(1524,1040432681274695830),(1525,8781438389294415822982),(1526,9334899236853669650443),(1527,1121515066819969072),(1528,15369437304),(1529,68723436568605),(1530,517946396499173414),(1531,3691372569),(1532,1121530463070388391),(1533,1049460773398061206),(1534,824256600088977543),(1535,102816283992218),(1536,1071983720074961031),(1537,563016481593163832),(1538,806213060897169490),(1539,385066),(1540,14026637360),(1541,37783175100541702561488938),(1542,8966144562597096276107),(1543,91812442529834),(1544,9335174031210079281335),(1545,139104597401805),(1546,9335174031210683580598),(1547,8781690634858845749382),(1548,1071985919098724522),(1549,56630687957006),(1550,8966189605742276296870),(1551,385046),(1552,491567),(1553,123154966773841),(1554,8966189605742343676070),(1555,8388993053),(1556,102816753819818),(1557,48384350765111),(1558,1171482),(1559,1071958427885191337),(1560,76473487157030168680571050),(1561,71937949244090909535092874),(1562,1139539913509036205),(1563,8781492448434943377550),(1564,1089998668676251814),(1565,15772401839),(1566,833262149740863630),(1567,6752310054184538947718),(1568,1099011915781652655),(1569,8412728729584243253393),(1570,15503966383),(1571,833266548525547670),(1572,73450730043779953600913542),(1573,968374537145409671),(1574,8929278042715825545322),(1575,1139547611231781052),(1576,8486321992267675230262),(1577,1139513522210095274),(1578,8781708649256550097071),(1579,1071983720276967638),(1580,8781708627814932406441),(1581,8781442908838773792903),(1582,6494042137350181625991),(1583,788223404620783751),(1584,1026944424327389329),(1585,130307766091985),(1586,1071953480082710663),(1587,67404403669590202182320266),(1588,75263159357832243644145800),(1589,623997044361362754161677336743),(1590,129207515717771),(1591,1067475718978773158),(1592,589330187723269991831885406374),(1593,8781704123665549222057),(1594,66527702081584),(1595,128657961664716),(1596,1139547610761617589),(1597,122059885076637),(1598,139104596959389),(1599,486447590205251631),(1600,1094503917571219657),(1601,9187550532427431927977),(1602,71939609680742224103784590),(1603,14430126234),(1604,616566079173800141666003640499),(1605,9187528014429429596364),(1606,517972787932479526),(1607,1031447472318914647),(1608,1117015863091470423),(1609,1117015867252736089),(1610,1089987120784113843),(1611,13282196222757367849000),(1612,1103483076057931942),(1613,8597218688323234226386),(1614,8929233021562488823895),(1615,1071953480082833547),(1616,8929061902373466046630),(1617,123709958062161),(1618,9335151508263267696812),(1619,12416163899),(1620,1071984816164249742),(1621,7248412689),(1622,846779546430816403),(1623,8560298174177856389209),(1624,6936818041062713122950),(1625,139100838035504),(1626,9187582055974079889589),(1627,68917073752784360993030304),(1628,130307833036971),(1629,1008925627905581208),(1630,73146875099735434166681735),(1631,517972787999858726),(1632,88860512317665723365572648),(1633,1134986279256858705),(1634,702640713217220636),(1635,71939831077705953421156518),(1636,57181517570086),(1637,1071953480081793039),(1638,851281496925184150),(1639,1135033558256771143),(1640,9187577528183787217063),(1641,1094498966211616915),(1642,9187577528183787217046),(1643,1135043460975263849),(1644,14462490573459618586630),(1645,9003105614086855344295),(1646,1121523863249158325),(1647,9187523484988258820246),(1648,9187573024584159895727),(1649,1117025763930816617),(1650,1117021365884239977),(1651,4827778040735130712100415426609286),(1652,1116991675178483832),(1653,9298249001915302977622),(1654,15101149338),(1655,6789226075725204103318),(1656,968375087236792473),(1657,1949911),(1658,1067456478330634413),(1659,76171477310752275358351477),(1660,124806650757288),(1661,8412557571359201657000),(1662,68915413320611904489603206),(1663,133050571571281),(1664,2028392006581302911773276692037642),(1665,9150404784419448447030),(1666,66528238952504),(1667,1058449279075877039),(1668,134156727894231),(1669,1094496769738989703),(1670,15089733908563463725062),(1671,122059348205725),(1672,68915671624569631903293594),(1673,8781438402490166026375),(1674,1094477526137757831),(1675,68915671629080378624761991),(1676,247613398103517356856889974818),(1677,68726657777681),(1678,101167351849095),(1679,136903225057464),(1680,8781474434036232470663),(1681,8781501455634198216843),(1682,842274297670353043),(1683,76473708765685620539818161),(1684,2028374673607142817089751238328326),(1685,74962182506741865597247663),(1686,968375087236792467),(1687,1040432681274720431),(1688,69823878640316744065187990),(1689,71939609680763665520074886),(1690,8781492448984833540251),(1691,20771641892936387919147812837428363298),(1692,517946396499173398),(1693,71939461931154746920763562),(1694,1121521114201645228),(1695,1139513522210095258),(1696,73450582312183786861117594),(1697,122608969900166),(1698,810742502202212376),(1699,122609908580438),(1700,824254950418882710),(1701,846779546028318867),(1702,8412526040113959207050),(1703,1139547611231748280),(1704,117657945169943),(1705,1008905284121591904),(1706,589330187723269991831885373575),(1707,963872585039691799),(1708,117659959230487),(1709,1035926881885814886),(1710,463901001410535438),(1711,16309215386),(1712,4966629423),(1713,56630687907887),(1714,47832514355238),(1715,136123914136696357036982884273683326713862),(1716,32439284244505),(1717,94011465785382),(1718,4026982425),(1719,265742617134940179),(1720,90068884541281916531621932),(1721,9335016375532414804054),(1722,1008928918520389655),(1723,139100838797483),(1724,1098995969440055382),(1725,16711983320),(1726,71937912386634858341195946),(1727,9150688561780017922200),(1728,8744797145060078903469),(1729,8781442908838773768327),(1730,122408351372412926619615298),(1731,8275530163993541524290556178145346),(1732,1002768005775273026318007664706),(1733,1679897640080646178),(1734,2515318406800537426793540622884898),(1735,7896017208799139078230),(1736,309521281802273094897074978876),(1737,123315045737123898500644930),(1738,297140974715023048830978760738),(1739,9298230999068712468523),(1740,8120967241),(1741,1040432681274515591),(1742,6863017558368784269427),(1743,1117010367546572860),(1744,544999332492484681),(1745,1349340741981462390956924974522742712308195362),(1746,10847144907794660253719),(1747,74962182506741865060286606),(1748,64684283668457790280884310),(1749,64684431138816591129526358),(1750,71939609689777463791026342),(1751,8670811985642087702675),(1752,2535600814892293826818421094252578),(1753,133605562474643),(1754,2069053383298060412922936460328966),(1755,8781708621766947094667),(1756,8781690634858845749391),(1757,2535600814892773518725530872250402),(1758,7895909093815544946774),(1759,2535600812172690321006524727885858),(1760,563016480385105980),(1761,14351864159359312551942),(1762,1121530462734844057),(1763,15772426415),(1764,270248417060904986),(1765,9187573052624927580329),(1766,1121515618589417558),(1767,5050921701201273892367272420671574),(1768,68726658187306),(1769,491537),(1770,68917073752754121000296593),(1771,851985),(1772,8389091375),(1773,1071953480082833423),(1774,20771357907012776060223271383727439906),(1775,792729753094307879),(1776,53199193189111658608508943),(1777,963853888912850999),(1778,1135024766325276758),(1779,125359426371611),(1780,76473302905779805884842070),(1781,14351864157160289263626),(1782,14351864159359312551951),(1783,31339772698638),(1784,139104933011644),(1785,2250768520160596942870),(1786,1117010367546572848),(1787,274752016621166614),(1788,8744783635362990399641),(1789,68726658236464),(1790,977398776548040790),(1791,616561847306053019331196166230),(1792,2028404386283927211470834052063238),(1793,76473745672673570650914902),(1794,67103278983268630774177878),(1795,2028404386284037923464322595741730),(1796,481918149437308975),(1797,344407132474513957565537605091761003552806),(1798,3154460710),(1799,168799994745461830155495944966730982686754),(1800,4026990639),(1801,9335174031210683621558),(1802,4464575969038682218543),(1803,9150548933146990788668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2483903,get4 s2483903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2483903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc417881d0985 0x1b740de8c7e8987 0x20d426181c10d7a 0xd4c35585f1011e) (w 0x38543df882f0566 0x3243f0883911d6 0xde41bd83770fee 0x23e6f2880b1c2e)) (q (w 0x183c2b5865f1b59 0x130c31788368987 0x70435e86dd0aca 0x20c441788c1037e) (w 0x190c41a88330f7e 0x36b66f586bc98ff 0x1aac354860118fd 0x1b0263fce15106a))) (q (q (w 0xc341b180bd17da 0x7040d487bf103a 0x31fc10e88c1038e 0xddc1bd8379011e) (w 0x1efc41788eb1c2e 0x3243f087f71016 0x26fa047c8391bca 0x2fb62ad85591bf2)) (q (w 0x36b263fc6490351 0xd8c0c4821b042a 0x2443df882f103a 0x272c21789988437) (w 0x15046b984c1149e 0x20c40a487a11af2 0x382a1b1c6590d26 0x144434485af0b1e)))) (q (q (q (w 0x35e63fb8de30cb2 0xd826d6c3771be1 0x20bc40e8d791c0e 0x36b41b187f70f7e) (w 0xd7c153890d0ac2 0x2c021b1c3631b5a 0xc326bcc511031a 0x1e846bc8de39ab2)) (q (w 0x1fdc15983ab06fa 0x1e840c688d09bf3 0x381e41881430292 0x1fdc41b82b30435) (w 0xc9c19587831c0e 0xd8c41b8df90652 0x3243f087f71016 0x23e04782d31bca))) (q (q (w 0x32640588cf1075 0x184441a82991bb9 0x28a462286b31066 0x1efc417881d1622) (w 0x202c19a837f105a 0x15ac60b421b9072 0x52c37c82ba85a7 0x36645ce8a911b26)) (q (w 0x2c446df828b048a 0x86c358837f1b82 0xc043df882f103a 0x20e419a83391016) (w 0x86e416808f0c4e 0xdfc588828d1b7d 0x1efc417881d06c7 0x20e410d87e10672))))) (q (q (q (q (w 0x20ec064882d1016 0x13ac6d085508437 0x1a7412886c51b26 0x20741bf895d1622) (w 0x202c41687bf105e 0x86c67588371072 0x20e40648339066a 0x16cc6c8421b9076)) (q (w 0x20d422985f30c3e 0x1acc62286111066 0x202c41d837f103a 0x20b4313821b0cea) (w 0xd041a287c09453 0x17ac03e828e99d7 0x23c4633428f850a 0x231c147822d19d6))) (q (q (w 0x1c94279428f8d62 0x17c414748c78db6 0x134434885af0c3e 0x324192808f0aa2) (w 0x86c5148b110516 0x20b4229880b1076 0x17cc51f861e851f 0xc94229828f106a)) (q (w 0x20b410d883b0192 0x95412f85ea8193 0x202c653883a851f 0x28a661087e08bd7) (w 0x202c41d837f0192 0x28fe6ec87e08193 0x110253eca7d1609 0x1c3420983cf089e)))) (q (q (q (w 0x2c4441d4d918e36 0xabc6b84da19016 0x14bc6c886f1150a 0x2e74513814d0a66) (w 0x20b43df882f103a 0x172c3f0883706fe 0x236a378c2990516 0x328464f82c118ca)) (q (w 0x1bc441981e117d2 0x20ec2f58da10516 0x23c3f080c91016 0x1bc6653880a8bd7) (w 0xc7464f8c6517a9 0x1c7a513c1e117d2 0x2e741ac869d0c9a 0x289c41985631ba2))) (q (q (w 0xdfc3df882f0de2 0x23c3f088371016 0x17ac41a85f30192 0x368414e828b1076) (w 0xd6414a8da086b3 0x17ae1bf8a7c86b3 0xa646ee864d0d39 0x20d42f985eb1622)) (q (w 0x207430986111066 0xdfc41687bf105e 0x202c1ac8a3f106e 0x326064821b1076) (w 0x86e5fc82f518d5 0x32821accc9f18cd 0xc9455f45eb9b52 0x1c7e17b86a88de3)))))) (q (q (q (q (q (w 0x36341d74b9d85f6 0xde43628d86994f 0xeac341829d0532 0x20cc2d883af1b1b) (w 0x202c3df882f103a 0x172c1928693105a 0x324c50e4d919072 0x2e743e083431b53)) (q (w 0x36440f08283045a 0x2e7604786f1105a 0x2ff46c8c10911b5 0x95c35386350646) (w 0x17241208567133a 0x78464f8283198e 0x3302639c08f18e6 0xa7414c83790dc2))) (q (q (w 0x329c1d783ab0ac6 0x1efc41788330b62 0x202c41c808f0602 0x329c3788c72994f) (w 0x20b41928b9d106a 0x2e763f080c90d26 0x31d422c83391149 0x22f41bd8379075e)) (q (w 0x1efc4178c73875a 0x3632660c5cb1016 0x361c50e4d8d8b62 0x20746c68335150a) (w 0x20e42e587bf105e 0x202c4198cc11066 0x114c45e4cc19072 0x289c145882d1b0f)))) (q (q (q (w 0x23c3f0882d1982 0x2842660c6931072 0x17c444c86a709ca 0x22f463a837708b6) (w 0x362244cc5b1075a 0x207414c81a908a6 0xce42d887bf105e 0xcd444c882d066a)) (q (w 0x20744198ca70672 0x1a4c41687bf105e 0x25b41d648999072 0x159c31a896d8516) (w 0x784513831d1a56 0x330441a8899011e 0x22663f080c9173a 0xa0a5cec6030981))) (q (q (w 0x2e742b781e1157e 0x33ac301822d0bd2 0x32ca660c08f064a 0x34ae1d6837708a6) (w 0x101c0144d8d8516 0x380a014c8fb1a9e 0xa140ea8bf9045a 0x37a42f44ddd850e)) (q (w 0x7545fc827b0cce 0x3774359896318ce 0x258e5fc835884f7 0x363413d856f0cb2) (w 0x9ee660808f0d66 0x2e766708b9d1b9d 0x319e65086671775 0x9ec0f08d2f173a))))) (q (q (q (q (w 0x9ee047882d1982 0x196448688cd1af9 0x2e764be85d4919b 0xddc3a5865706a6) (w 0xebc1d58ba7150a 0x20bc46688370ac6 0x1e0c33a86930f7e 0x23c6758abf068e)) (q (w 0x20cc2b6880b064a 0x159c6dc48cd906a 0xa0c6638257189e 0x23340f08abf050e) (w 0x2336047832519d6 0x199c2e384070d19 0x29042c74cc18b46 0x32843b181bf1386))) (q (q (w 0x158c6ff8cc11b1e 0x23c4168029106e 0x258c3594a419066 0x116439c49638cb2) (w 0x134436285510a9a 0x18bc3168691055e 0x16bc2d985b50486 0x2fe42c787c10c86)) (q (w 0x207465081bf03aa 0x20dc04787bf105e 0x330239cc80b1066 0x20dc2b187390366) (w 0x23c4198a4112c6 0x363c6fe4963905a 0xc746338ce111f6 0x23344b181e1144e)))) (q (q (q (w 0x1f8444c827b106a 0x9ee064882d011e 0x1efc4178c731065 0x8361068a6a9133) (w 0x15ac466c2c31671 0x29060df859092c7 0x1a4c41688991015 0xa5406485cb1072)) (q (w 0x1804261489984f6 0xeb41bb86ab0d52 0xa5441887c103ba 0x35aa261c08f12c6) (w 0x180c2e4890f037e 0xa542b584c30362 0x258e245854c8987 0x159432384e50c5a))) (q (q (w 0x116422d87350e1a 0x130c41b88bd175e 0x172c14a88990b0a 0x202c3df882f103a) (w 0x20e413d80c9105a 0x1a0c24886548987 0x116c6d146558cfe 0x226614a88bd08b2)) (q (w 0x207441c84c3106a 0xc0440587bf105e 0x130e13d882d011e 0x9ec535c29515ad) (w 0x8f42f88a429673 0x2ebe4168df10ade 0x2ebc633c6030d55 0x16aa5d7c29504d2))))))) (q (q (q (q (q (q (w 0x2dcc0ee851707f6 0x1a2c34887c10cca 0x145e67588310b46 0x145c2e089850791) (w 0x23c41886ab0c02 0x168e14a8b148a2f 0x2ce45d78c670a2d 0x145e13d80c90986)) (q (w 0x1b1415b874b0cad 0x9c40fa80510386 0x158c1d785d9116a 0x1efc417881d106e) (w 0xdec1bc8df1043a 0x19d43498833075a 0x1aa20e1c835052a 0x72c2d34b398cce))) (q (q (w 0x1aac2f88271037e 0x29ac0e18df10ace 0xa5428b8835043a 0x324405827b0986) (w 0x170428986908387 0xa54695427b868e 0x145e30887e10987 0xce419a8d890fa9)) (q (w 0x329c22985b1075a 0x20743f086131066 0x1f5641c87bf105e 0x1efc417881d1131) (w 0x202c41c808f0602 0xe9c45e47d58faa 0x1f843098ca708a6 0x22d244cc7d51072)))) (q (q (q (w 0x319e4058baf8122 0x6140c380211b85 0x319c5d2809104ee 0xde43df882f103a) (w 0x1f5444c880b043a 0x20b428b88350d26 0x1ce433389b68fab 0xc946f888371c0a)) (q (w 0x22662298ad7075e 0x16bc50185f10981 0xd140ea8ca11a9e 0x26de0478d73073a) (w 0x1ce670286670e71 0x268419288370d1a 0x1ac42a884d10756 0xddc2298613106a))) (q (q (w 0x70c28b87d5136e 0x20da4d0c82d0192 0x37c435483250e72 0x27fc38647398756) (w 0x2ba43558a850be2 0x154439c848f06f2 0x207441b8e050a9e 0x20cc40587bf105e)) (q (w 0x114c44c89a11be2 0x145c41a86b10c26 0x3240e187d5105a 0x22661bb8a290e73) (w 0x1aa43338c0f1941 0x22b41928df1052a 0x1ce43f0821d1132 0x202c28b88350faa))))) (q (q (q (q (w 0x70c064882d011e 0x11920e1ca4d0193 0x156c4dd8dd50c02 0x1e843c1818d0d56) (w 0xebc1bb837d0676 0x145e14a8831075a 0x1ce62d8874d18e9 0x17aa3a6c1d51941)) (q (w 0x2d422f5c08f19d6 0x1f560c182a701da 0x202c1bf86131451 0x2bfc0c88af89133) (w 0x184419d88350f06 0xa7c3f087630756 0x20cc2d88b111bb2 0x70c35880c91132))) (q (q (w 0x20ec41c880b06fe 0x26864cc85589133 0x6fc4dbc0ed0641 0x156c22f89a095f3) (w 0x28fe3088a3e98e7 0x1cac4f989210a79 0x1a2c54280ed0b5e 0x125432182e719aa)) (q (w 0x17cc1bf89890d3a 0x117c4cc4ca7864a 0x20bc65383aa998f 0xdfc2a3808f0f7e) (w 0x20ec4058a3f106a 0x70c44c82950fc2 0x20d244cc0c91b42 0x1ac428b4a3f98ce)))) (q (q (q (w 0x25f463a45179072 0x184c41983ad06ee 0x145c3f04c679072 0x319c3f08a3f18ce) (w 0x226406481c31016 0x28fe0c88c428a2f 0x310e1d5896f0cfd 0x1d8c51f87830676)) (q (w 0x184c419829f0b62 0x319e41c86b11062 0x145c63382950fc1 0x145e44c80c90386) (w 0x199c52f86070bd5 0x36b435486ab0cca 0x1ac430883ad06ee 0x17ae0e188990a2e))) (q (q (w 0x1aac33285db1589 0x1ac41bb8dad0d52 0x70c44c8517075a 0x176c5d788348bb7) (w 0x176e40585eb0fc2 0xdf404787d51539 0x63c3d0880b0292 0x176c14f876318e6)) (q (w 0x1ac406488310a2e 0x3941d140c98386 0x145e19683aa8387 0xcb43cd45db900e) (w 0xaf637b82bc8bd7 0x23ba303c0270279 0x1bde25389c31462 0xc8410981bf04dd)))))) (q (q (q (q (q (w 0xddc0a180ed06e6 0x9be1d68185030e 0x77c1ac47d58526 0x1f5604187d49133) (w 0x8d45b44a9d8002 0x9ba5d7cad716d3 0x404180010516 0x8d40aa8d1098cf)) (q (w 0x22641ac872f03aa 0x2a7626d8c8f153a 0x24cc4548baf0e5d 0x136c54e8c670516) (w 0x65c37b89331386 0x28bc6658d648def 0x2ebe4a98370953b 0xc340a18c67854e))) (q (q (w 0x1d741968103142e 0x323e26d8a1c98e7 0x359237bc6f70ee2 0x1f8c1928287037e) (w 0x28bc03e86f10106 0x1bdc25389c311de 0x1f8c63987708fc7 0x8a467b86808fc7)) (q (w 0x2eba639c283136a 0x5641928c730626 0x24ec0004c738de2 0x65c1928c73194f) (w 0x340088c3e98e7 0x31ca61fccfb0026 0x5646884c7389b6 0x5ea670c2291997)))) (q (q (q (w 0x329a695cd1104b2 0x31cc42c8ce919c2 0x34aa639c197064a 0x4a46394ca7872e) (w 0x1bdc3f1833f0686 0x65c0ac8ca698e7 0xcfc6398769187e 0x4a409687e30686)) (q (w 0x28943cd41298dee 0x1f8e58c830c8def 0x31ce26d832d0ded 0xc341538ad706e1) (w 0x1bdc54e81030516 0x28943cd8a1909b6 0xdd254ec4db18e6 0x176a4f2c37113ca))) (q (q (w 0x60c0a1837106ee 0xcb4081830d054e 0x21c22edca9d100e 0x28841434a9d944a) (w 0x3434506854e98e7 0x20a45178a17011a 0x201429b87d310ae 0x2a7426984d910e2)) (q (w 0x4a40c585db0f5e 0x1bde26d86f68bb7 0x1b4635d86d1029d 0x1e540e380870186) (w 0xc340c381830f3e 0xcb40818a251aca 0x201a043c4db0dee 0x21e1a880870466))))) (q (q (q (q (w 0x21c0e3c2331009 0x4a40c585db0002 0x33ec0ae8374810f 0xa2414281d50542) (w 0x1cb42edc2350126 0x22a44998a250f4e 0x21742ed88e08def 0x22a449984db0dee)) (q (w 0x24c56982848bb7 0x1ebc397838f046a 0x24cc45485db10e2 0x18452480b08bb7) (w 0xe94396837300b6 0x6cc0d880431412 0x6fc109827680c3 0x36fa37bc31d06ea))) (q (q (w 0x9ba506c3ab0672 0x90c50689dd074e 0x1bdc1658cfb0f5a 0x449980610122) (w 0x1e9c3ca87a50f3e 0x28360a189f680c3 0x184145809104dd 0x136c2ed8001141a)) (q (w 0x1c32030c4db144a 0x14d40488d9912b2 0x176c000854d0a62 0x1f5c42d882b09b6) (w 0x23d2030c0610f62 0xeac148828d1746 0x4180811d1232 0x1ebc1c785370bb6)))) (q (q (q (w 0x21c0c5806110e2 0x2240c240618252 0x21c44f187ae810f 0x62c0308325191e) (w 0x319c51d40618252 0x4a63fc88f302b2 0x6fc149808304e9 0x2824499831d1206)) (q (w 0xe4c1cb8d530686 0xea2edc37506e2 0x12c04e80a107ea 0x61c08080fb0d82) (w 0x240a04ec6c9030a 0x20c00083f59152 0xe9c1b981a9013a 0x257454ec377071a))) (q (q (w 0x207c3e1883d023a 0x176c16588450592 0xeb25d1c339066a 0x47454e869d0c32) (w 0xb2440f87c3107a 0x176c16588450c8a 0x211c19c83350eca 0x211432286810cfa)) (q (w 0x211c3b285db0596 0xd0c6538d52953b 0x2a92633c83f025a 0x1a741d6842904a2) (w 0xec0514aa5897a 0x274211842b0102 0xe9c0d486c90e86 0xce45d18aa5071a)))))))) (q (q (q (q (q (q (q (w 0x207c3e1883d023a 0x211432284bd09be 0xdca04ec5db0596 0x24ec1bb800107ea) (w 0x176c164809d0756 0x176c15f8c67153a 0x4a40ac8765108e 0x278a04ec0611092)) (q (w 0x2740cb40a391e6 0x212405187a2813b 0x240c04886f68147 0x24cc1ba831f021a) (w 0xce429c8d368253 0x278c25e869f0d3a 0xfd616588450c8a 0xe3c40f87c30252))) (q (q (w 0x1e8c58488490f46 0x50c57741299092 0xe3c40f87c307ea 0x21221fac8490f46) (w 0xfd419287a313c6 0x2740c580a30252 0x1c8a030c061108e 0x314239814f0da6)) (q (w 0x28e22a875c813b 0x285c026809d1855 0x4a62a880a3145e 0x53a1fac29f0eb9) (w 0x6a4369814f800a 0x12dc1d88d850e1a 0x28bc50b804d013a 0x9441fa8103064e)))) (q (q (q (w 0x1a34321869d0af2 0x14bc09484d109b2 0xeb40fb8a7d0a66 0x1b4c001814e813b) (w 0x14cc6c2870d0352 0xed425b40038a5e 0x10f450741298762 0x53e2a880a3145e)) (q (w 0xc1db83b50c59 0x15e41288327142e 0xeb434e81f707ea 0x134426c868d0c86) (w 0xeac04e8a7d029e 0x9b414380008007 0x276145807d037e 0x53e0ce80c30579))) (q (q (w 0xd441b883770005 0xd44001426d82c2 0x14aa001c18b02c2 0x1a3402e850b090a) (w 0xb1c17a82c502f6 0xc03042bd81ca 0xfd62f98caa8007 0x174295450b88ba)) (q (w 0x2e24097863702f6 0x4654868b0d22 0x62c517807d0122 0xaf403089310f2e) (w 0xddc0c58061094e 0x1a7e1148604857b 0x62c1368103057a 0xc1bb837300c2))))) (q (q (q (q (w 0x1bf419e8890857b 0x19d408e81f10db2 0x1542364c7b70ff6 0x1bde26886d38146) (w 0x8a400089cd1291 0x1bdc34682f50f2e 0x84c15e875d0d92 0xddc1c6838906e6)) (q (w 0x24c40c5826d0006 0xa6c1d7400380c2 0xe0ac800284db 0x16c3cb83c500f1) (w 0x254c1b9817b04b2 0xd2c0968159175e 0x18400183250692 0x1bfc1c840038316))) (q (q (w 0x96650c8806825b 0x201c0c58a310ee5 0x2fa410d40038006 0x20c07680010642) (w 0x50c49881850306 0xc8215ec3470596 0x287408684d10c0e 0xd1c49982bd002a)) (q (w 0x50c0aa816d15de 0x33ea0b6c3470316 0x4bc1908205194e 0x24c4346868b0256) (w 0x329c006412f868e 0x16c0bd42bd9412 0xa0c563405b86e6 0xd9467d82050412)))) (q (q (q (w 0x69402d8377072e 0x2e240738691057a 0xb2c15f812f0ce2 0xd1c49989310316) (w 0x81400881a280b7 0xe5c095810d0d22 0xdc418f831d0726 0x24c40b6805b06ea)) (q (w 0xc03083471266 0x16e2b58c188007 0x60c29b81030f35 0xaf61c78a7c82db) (w 0x50c0b68a170f36 0x20b6c00300c2 0x5b412c4391852a 0x96611a872c82db))) (q (q (w 0x1974364c9cf0d19 0x1bf619386bc8def 0x1b2237fc09d0621 0xa8c6c146c985ea) (w 0x30dc11a87970e5a 0x28bc03e80910002 0x2526498837706e6 0x29f24e6cc370001)) (q (w 0x18124a4c2bd1292 0x273e1bb8373046e 0x1bdc4f282cf1291 0x22404686d08def) (w 0xb5405c81871293 0x1e7c081835113ca 0xbf458240b98f2a 0x1b241b88377153b)))))) (q (q (q (q (q (w 0xdc205cca170172 0x2e2364c6c9153a 0x1cb205cc6f7057a 0xdcc15182351b06) (w 0x461b83a50f2e 0xb3c517807d0122 0x134425942bd93ca 0x1974541868d08d6)) (q (w 0xaf60818931057a 0x15840df85ad0f51 0x18cc18883cb07a6 0x252406282b5164a) (w 0xaf43d68183030e 0x1e543cf810306a2 0x1bde11b8d12857b 0x5b405c85370579))) (q (q (w 0x2e60308003032e 0xaf61c7853714f9 0xc03080b90f36 0x2a761538a3a8173) (w 0x279454e89e30f35 0x18405c83250692 0x1a4205cc16d0006 0x2b1e1e48aa58b8a)) (q (w 0xca443585e30bb1 0x51c0a2843b011a 0x61c2a7830d139e 0x84c1c3838b0306) (w 0xddc1b882a706e6 0x1bfc1d645e38206 0x279415389cf830e 0x1ec408185e30d92)))) (q (q (q (w 0x1b260b281828bc7 0x1c341e684d9141d 0x51c0a2808d0d86 0x14d40818183030e) (w 0x216c41585e30a62 0x27922f1c7b10fae 0x178c1928349153a 0xf3426c84b48bc7)) (q (w 0x2e42f18806953b 0x2e6001806102da 0x5b649881e10435 0x24cc39688a90971) (w 0x50c1a3815d057a 0x24cc45482588bc7 0xc7c0958b0684b3 0x2c161a382cb13ca))) (q (q (w 0x128c0d2803d16fd 0xd1c499868d0ce2 0xbf4095868c9613 0xd1c4f28371063e) (w 0x61c57c82768257 0x84c12c80010122 0x9661bb838f06e6 0x2be661b8d4919f5)) (q (w 0x24c11a816d0511 0x24cc454872d02db 0x14c13b472d868e 0xc843688b7f837e) (w 0x614076810101f6 0x1cb40008091030e 0x29f429b879f0f2a 0xd1c1a88259032e))))) (q (q (q (q (w 0x9662f1812b160a 0xc8434581e514f5 0x2c2408685131712 0xb2c15f815d11c2) (w 0x2bba2f1c3471266 0x65c2f18143068e 0x2be43f845e384b2 0x614076807d0122)) (q (w 0xe42364c1650d92 0xd1c49988e11152 0x1fc626c8a068e5b 0x40488aaf0e1a) (w 0xeb4396804902da 0x29dc29885350d92 0x20ac1a38931032e 0x4ac3d887d710b6))) (q (q (w 0x2e412c85e3160a 0x284a001c0610006 0xc7c09580b981da 0x1d9451887f88257) (w 0x40c4e742598006 0x178e42487a3071e 0x53c42185f91815 0xc9c10982370352)) (q (w 0x278c14286c10652 0x1f40468089028a 0xeb40c381830516 0xd4411980010bc6) (w 0xe3c40f87c3107a 0x62c08188490f46 0x51600187f904b2 0xc7c0aa810d0f89)))) (q (q (q (w 0xd6212cc9330bb6 0x4bc0ea8b891352 0x1f1448181551a22 0xafc3ea80011152) (w 0xc41f82590596 0x51403083471266 0x4be0018765032e 0xb9c34e85cf0c5d)) (q (w 0x1b043778ba9044e 0x6140df814704ee 0x3ec146832113c6 0x307c1d680ed0202) (w 0x1f0c41e83510122 0x2114153838f103e 0x5b43e242598596 0xb2c12c80011152))) (q (q (w 0x4ac1a389331092 0x4bc0c587a3068e 0xe0a280610006 0x1112030c4690021) (w 0x15440c3812b895a 0x5162e185aa825f 0x1a420b6c0910001 0x136c2a642599716)) (q (w 0x173e505876488d3 0x8a42edc2a10509 0x2554249877c8bc7 0x9dc14881d28927) (w 0x1540298d6304e6 0x61438686d10dce 0x15442978533089e 0x24408080fb0a9a))))))) (q (q (q (q (q (q (w 0x3d460f41d3983e 0xa8c0ea82868d93 0x1cb60088d4c8dcf 0x1f5633383490d19) (w 0x8fc0bd860100f1 0xb5412d800f01c6 0x4f203ccdf10d56 0x199416a892901a2)) (q (w 0x10c1a589cb11f6 0x122c39448e18faa 0x1f5447087969207 0xd2c09e48e19af6) (w 0xc9449d49558086 0x20c149826f1353 0xd0c19f8c3e939f 0x29f61cc8cf4940f))) (q (q (w 0x2152503ca07063d 0x1e41b8492b9256 0x2ec41cd815910f6 0x72c3454079832e) (w 0x4d414a86590be2 0x62c32c8b5711c2 0x6dc12d88de8397 0x3c11f8bc291bf)) (q (w 0x237c354866705aa 0x10bc06c852a91bf 0xe541b3860b05aa 0x238246fc8df0732) (w 0x72c46f4af996e6 0x72e35880030002 0x72c301860115f1 0x1ac4001818b0b02)))) (q (q (q (w 0x7bc56982108397 0x8fc5e181e706ee 0x3c00586b10ace 0x1a942958685082a) (w 0x2704498879716e6 0x1f744708133026a 0xb54005815b01b2 0x62c0e58c790982)) (q (w 0x1ac400184a700f2 0x29ac55d836e8267 0x2c209aca7d0002 0x239c0158c630412) (w 0xd2c02189550d22 0x1cb433280eb16e6 0x56c03d887b0d52 0x129c1b783711202))) (q (q (w 0x29ac3008a7d0b02 0x403c818b026a 0x1e609986b10006 0x2cd203dc8550bd9) (w 0x12b42a841338466 0x29ac3554135888a 0x1ac4001800100f2 0x1dc4196875c8007)) (q (w 0x72e14a8d8680f3 0x25c434041c7838e 0x71e0e3800083cf 0x71c0f7c2330ff1) (w 0x2d12001c0010006 0x14ac0e3c0690bc2 0x1aa46f886ab12f2 0x17865d8839b02b2))))) (q (q (q (q (w 0x442f6c1a10639 0x114c09747dd801a 0x2386000809111bf 0x4048829504dd) (w 0x136c0f340038006 0x42d1800291cf 0x240625189288007 0x2ca253ec53714ed)) (q (w 0x37bc13a4abb8726 0x1fdc3b182931276 0x404880030a8a 0x2be63858ba89277) (w 0x29dc0b2c1650309 0x2c1614a8091075a 0x2c140004b098f42 0x14d4298870c960b))) (q (q (w 0x20b458287a09653 0x66c0cc8276960b 0x62c2a28b0484ef 0x7aa49dc0031276) (w 0x141427b80e70c0e 0x235c0888321040a 0x273c3b144f7868e 0x1a3427b86708c0f)) (q (w 0x181c6788505032e 0x449d83470006 0x24cc2f0819689ef 0x24ec27b8545068e) (w 0x1e8415e883a832f 0x441684c30316 0x65e2a281970006 0x24ea15ecbc70641)))) (q (q (q (w 0x130e00180010c0e 0x2441d7832504dd 0x13ac225870a84df 0x2ea42a6854f09ca) (w 0x1efc417881d070e 0xcd457c44f78002 0xeac27284eb0896 0x20bc40e854d0a9e)) (q (w 0x9bc27b80010f7e 0x9be000818b0f42 0xa541d6809102c9 0x130c0c587a104de) (w 0x449d882d1072 0x281a001c1970006 0x1514001416599f6 0x65e51787f28007))) (q (q (w 0x8cc3ae8bb7100d 0x9be0648091032e 0x4ba0cbc091032d 0x7bc04882330146) (w 0xc00080c90147 0x130e0a4818483df 0x65c119879b0122 0x7bc0c581978002)) (q (w 0x285a0f7c0030192 0x3b415e44f78292 0x113c59442bd830e 0x17864ac85510a9a) (w 0xeb41bf8cc3025d 0x24415e46078122 0x41a3887711af 0xa541a388d690ef)))))) (q (q (q (q (q (w 0x273e0f780011277 0x281e0c584c30f45 0x1a0457cc3250579 0x270e4e1875e960b) (w 0x2d1626d80910bc1 0x270c0c585e10f39 0x202440784db0122 0x178606488190f76)) (q (w 0x4be3b88455025d 0x190c09784db1609 0xeb404883770d52 0xe9c0f3412f8c0e) (w 0x370c5d241e786ee 0xeac0808335030a 0x1dcc0f38607983e 0x1d9c3b884db06c6))) (q (q (w 0xa4c14887610eae 0x17840648091025e 0xc00081ef139e 0x79e1ab8272825f) (w 0xd5e1d68091030a 0xdf41d388e70f5d 0x1eba1b1c377122e 0x1e5430348e78986)) (q (w 0x6140a4879f0f4a 0x15ec2bb867c8c0f 0x24430388e69387 0x4bc0c5835706c6) (w 0xc06480010bc2 0x26a415e412f939e 0xdf43d1818b0eca 0x1d9215ec3ad0122)))) (q (q (q (w 0x24415e8293140e 0xc000812f101a 0x2df41d5400383de 0x1514001412f9652) (w 0x7be55d868c8007 0x5e215ec1551b55 0x33ec69f436380ea 0x93c1b945e18022)) (q (w 0x40488a6b052a 0x2ac46c9424f82b2 0x168c14a88d68c0f 0x44708b0891af) (w 0xbd43cb424f849e 0x99e1bb826691c3 0x2dcc0228cb50d19 0x199c63e48e798d2))) (q (q (w 0x4fc006811a9353 0x19941e480450b8a 0x273e5b986910d1a 0xd8a503c07702e9) (w 0x8cc3fe4abb873e 0x29ae5358178960b 0x5d2584c00100ea 0x18920e1c1790386)) (q (w 0x16bc2298b7d852a 0x70c03b8b730d22 0xd241a581329717 0x2c142868b091716) (w 0x324000800304de 0x1dc5354133849e 0x2aec47289a9139e 0x1dc5b9814084df))))) (q (q (q (q (w 0x38c00981750086 0x2aec47289a904de 0x2434159872084df 0x440068103061a) (w 0x2cd467c80130f2e 0x9bc192834b1196 0x28c4d4850d1576 0x4001813311ca)) (q (w 0x292a051c24f0192 0x24c413d85c50f2e 0x39c0bb4133868e 0xe8c34881330792) (w 0xd1c49888e716e6 0xe8e072813684df 0x10245258319027d 0x1a3433283c904f6))) (q (q (w 0xd1c4988b730d22 0x10261cf838084f7 0x10246f8827b1941 0xd1c0db81b1073e) (w 0x1a34099870684f7 0x24c45b987d50d22 0x8146504133868e 0x682286c69111f6)) (q (w 0x14346508011001a 0x1f72383c93111f6 0x8146a747dd8f2e 0x49c18f832105ae) (w 0x28240d5807302ea 0xd1c49887070fba 0xc84101813680e7 0x1cc07181090026)))) (q (q (q (w 0x2442dc8a6a80e7 0x49e43b80750002 0xc8400680270745 0x17b2101c10d1412) (w 0x55c0a983a3834a 0x9bc03b81c28b73 0x49c10185b910ee 0x1ca093c3471262)) (q (w 0x16e44d483471262 0x24c413d81330406 0xc0518127068e 0x65c0644003849e) (w 0x449d8003049e 0x8cc4778a1c8007 0x21a2039c0c90002 0x2e846c940a392ae))) (q (q (w 0xc0451281d2824f 0x2be41d7413389b6 0xbac34041978122 0x1eec5a283a7025a) (w 0xa3426d880f1012 0x2dfc36041c38522 0x3b408080fb0642 0xcd45d48185030e)) (q (w 0x70c1d58091064a 0x203c40c8133032e 0x2099c7bb1012 0x4cc0cbc39106ae) (w 0x32400180730002 0x41a001c545049e 0xfcc55940738d9e 0x4ce14a8964820f))))))))) (q (q (q (q (q (q (q (q (w 0x1fe20e1c3431675 0x460f8d7511ae 0xb9c34e40038006 0x80e6ec884883a7) (w 0x210a119c6710d19 0x114c4c8424f916a 0x9ee3588db884df 0xa361a4865d0d19)) (q (w 0x164a148c1c91991 0xe4c3e0435787a6 0x17ae2f587ae8723 0x17b659a832d19d1) (w 0x19c61cf839d1195 0x18f2367c33f1999 0x17a2383c63b1286 0xf2c534480984c6))) (q (q (w 0x22d60c08ac690ef 0x306a473c40d0a55 0x11b449f493b88a6 0x1a2c66f8b8892af) (w 0x3b430249a98d22 0x132e26884ca939f 0x32fa525c2550e59 0x34144344a698392)) (q (w 0x341440c4a6b90be 0xbf431e4ac79026 0x4c3ee4af985e2 0x4445a78cf08fbb) (w 0x8f62c0823c960b 0xc7454981090341 0x5243aa4a93863e 0x10640d54b098ebe)))) (q (q (q (w 0x2d1633086a89677 0x2e1a5a7c4ef1031 0x13bc4384b7f8682 0x2d3c3bf4b898f26) (w 0x2e2e3648792969f 0x2e8e2a385451925 0x2ea62a28dbd1075 0x20ea5d7c5370f5d)) (q (w 0x21c25dbc79309ba 0xe408f4baf975e 0x47e26e878a8073 0x2b6a5e3c7971219) (w 0x12543a44adb89ba 0x302e01589b48e93 0xc8426780351319 0x318e5d98a3c9857))) (q (q (w 0x1dba2d0c5a1099d 0x139c3864c6788aa 0x33f2634c45908b6 0x146a653c011001a) (w 0x146e26484cf07f6 0x1d2265ac65917f1 0x153444a845908b6 0x27023a4c5b10aa2)) (q (w 0xc7225fc033097e 0x4244ec49c1981e 0x24c46358ca093b3 0x32862f98c74981f) (w 0x25a2626c5f31899 0x14dc59149698ac6 0x1dfc26e880a999b 0x1dd426e87a099c3))))) (q (q (q (q (w 0x33f6322889499eb 0x2b40598405008d 0x2ce2a28d0a808f 0x2e6a202c5411ae9) (w 0xe6c3384b9b8c1e 0x235630988d48ce3 0x2262030c58300c1 0xd0466f48998d62)) (q (w 0x2236068888c99bf 0x34ea685c2bf1a81 0x184c5134d138ae2 0xd663588358944f) (w 0x22ca4a5c3c11295 0x66c53a48b38aee 0x34060cd8d0094eb 0x37522ffc5790bfd))) (q (q (w 0xd142864d2b8316 0x26be0ce89ae8a1b 0x2fb2635c93118d5 0x24c410d4bed8a82) (w 0x1bde30886f68437 0x252a32fc65f1559 0x6cc28644018802 0x12141e18a5c8a1b)) (q (w 0x6941ba494b8a4e 0x34ee12d872c94bb 0x325618f8c951855 0x27ca6a0c5f31085) (w 0x277466b4d4d81ea 0x12842ac4d638d06 0x156c4408ac48943 0x35ce22b8c1a9ad7)))) (q (q (q (w 0x305a094c1291039 0x3400880130342 0x75430889089aeb 0x35f616481a49213) (w 0x360e0f086130b91 0x202e40584db1019 0x358e3418d6319c5 0x17a26c3c6450f25)) (q (w 0x35343d44d898c22 0x363641988130f16 0x20ea6d0c64f0e19 0xa026d1c84909b6) (w 0x158c4354dab8126 0x36e602b8a749b5b 0x15726dec22d0509 0x28ca439c4fb10e6))) (q (q (w 0x36fe23e8b9f132e 0x1f423a6c1b30e99 0x2bac1e44dcf8eb6 0x206c26187b095d7) (w 0x31c663882829bab 0x1f0467484db1aa5 0x379640588189bbb 0x37a61e581bf1245)) (q (w 0xf2c319899b0b25 0x266e26484cd08d6 0x32c2696c2c91a59 0x1cb2658c117019e) (w 0x158c4cd4df98452 0x36de0498db69337 0x2e243c785b11805 0x37f66b184ef1112)))))) (q (q (q (q (q (w 0x146a6ffc1a30c19 0xb34089863f093e 0x241228dc481165e 0xcec45649058226) (w 0x33f43c74e038ef2 0x33f619d87930f16 0x2a9c4a2827d13dd 0xb2c2b88c41118a)) (q (w 0x15b46858aa684fb 0x36a250dc2cb1436 0x33f46fe4c418a8e 0xb8c6d84cfd8a8e) (w 0x19146108dfd0e9e 0x222c3bb87810f1e 0x13bc27284eb1712 0x342e2a3800119fa))) (q (q (w 0x1e1c3c685f30fa1 0x22245c4887d10fe 0x19ec33c84ef09ca 0x19e62a38dfd19fa) (w 0x19e633c8c3b1a15 0x47018a131435 0x9f428d889b01da 0x151c33c86b30596)) (q (w 0x12f4542451b9882 0x1e04545870d1622 0x2e2444587870eee 0x13bc27284eb169e) (w 0xf5a28dc51b143a 0x19e608489331356 0x1d6e3e688250eb5 0x241a3e8c1cb0001)))) (q (q (q (w 0x346463a488b8222 0x1f3c41388611137 0x19dc3228c4d1516 0x19de27584e50af6) (w 0x16c44d5c5f30e9d 0x219a545c833106a 0x2c8a4d5cce31356 0xebc5358a851b26)) (q (w 0x15d41538cf1064a 0x18b4318819f076e 0x444264846b1356 0x134425e86771516) (w 0x266a33bc4eb09b6 0x21bc6d1886b0222 0x151c61d867710ca 0x146c50e87d109a2))) (q (q (w 0x69c46283a28cef 0x266c0ae8a1a9337 0x19dc359827d0cf2 0xdec1d646798a36) (w 0xc8c06c8af69337 0x286e2e6858c9357 0x136c06481111389 0x19e433b8a1d09a2)) (q (w 0xe642f0451b8a36 0x8bc2f0467786e6 0xb240d1422f8cee 0x36422f0c37306e2) (w 0x323c06446778222 0x38c0c581368cf3 0x136c26480c894d7 0x35c50e8a8b89a2))))) (q (q (q (q (w 0x19dc3bc40d7819e 0x11fc5454c41819e 0x33f65108280989b 0x2ca2685c0ed0632) (w 0x20744178a77150a 0x356a68cc7a10f7e 0xf2c0df81d51246 0x13ac68c84cd0642)) (q (w 0xcd450e84d109b6 0xa2c68583ab064a 0xe541cc8235075a 0xdcc1ba83770736) (w 0x94c63a4d0b846a 0x1c3454286c5075a 0x225419c8335092a 0x16c443e887f12ce))) (q (q (w 0x362c32a4d199386 0x19fc1d583af05d6 0x2bdc1908627064a 0x248c2ef81bf0aea) (w 0x27a2175c5b110fe 0x11f43c6878f0ac6 0x149c206841908d6 0x4445a781830a52)) (q (w 0xf2c175465581da 0x1a4c32a82eb899a 0x32427784d1001e 0x296c43c465589b6) (w 0x222408884cd0796 0x134426d80c90caa 0x2aea32ac547143a 0x342c32a4abb8316)))) (q (q (q (w 0x184411c8a048cab 0x1f4432a851a940b 0x116422d8d188cab 0xbaa5a7c5510a9a) (w 0x134426d80c91546 0x246c09742eb969e 0x55c14e82990f52 0x208c3e4854f117a)) (q (w 0x3c0a182eb1096 0x574229855109d6 0xbae32a851b0d26 0x33ba32ac11307ad) (w 0xe641d58013064a 0x178433b8d3f06ee 0x236c3c188310592 0xc9469683a299df))) (q (q (w 0x33bc2f083770756 0x33be5a784db09de 0x153414c845b025d 0x33c2097c3ad0aa2) (w 0x136c44488330686 0x1cb43d481f1025e 0x34fc1bb839b0732 0x1c0416485e106ea)) (q (w 0x1f24411884b109a 0x26aa097c54719de 0x2cbc54584cd1bd2 0x222c3bc484d8226) (w 0x136c27780c9109a 0x31323bccb4f09a2 0x136c44480c90222 0x4bc3bc8701143a))))))) (q (q (q (q (q (q (w 0xbac3e8851b0a8e 0x8dc1648374825f 0x13bc62089068a37 0x13be3808b4f09b6) (w 0x1de609782eb02b6 0x1de409780d709dd 0x6fc66440d785d6 0xbae03e8a78825f)) (q (w 0x1ebc5b5826f10d1 0x21c4610891906ee 0x17dc1ef44ef852a 0x21a42b185d50cae) (w 0xb2c109823b10da 0xdc41b982e3054e 0x1f4c6108377115a 0x1a4c11781f110ae))) (q (q (w 0x1fbc431885909de 0xc9410989c087bf 0x30841bb88ad06da 0xa541ef872f0592) (w 0x162c13843df8fde 0x21a405188790bb2 0xa54294840d0832 0x35c1ef88630fde)) (q (w 0x11fc54388388147 0x1cbc5de8527081a 0x28e06b88630146 0x7541178d11175d) (w 0x1dc40498a770502 0xddc1d6828b053e 0x8d406b885906e6 0x75400942718146)))) (q (q (q (w 0x23d408482db0636 0x34b441c8adb0f22 0xeac14c829d064a 0xdd41bb8229075a) (w 0xb2442c83010bc2 0x28c06b82710e5e 0x133407689f28147 0x2a1c22080c90796)) (q (w 0x20643d78529081a 0x74c1d5427188a6 0xdfc2f98a8503a7 0x1ca43868a971622) (w 0x114c3f883d3167a 0xf7e50e8a77091e 0x189421485b30e51 0x49a277cb110c46))) (q (q (w 0x60c3c8808d09da 0x1f4c0768111030e 0x5ea093c8571052 0xc7c64a82f105e6) (w 0xeac19281271abe 0x21b2093c81906fe 0x106423e886912d2 0x49c43885290a4e)) (q (w 0x13bc14f877100da 0x9c40b083df0192 0x287453b84d1091e 0x215c41487d308a6) (w 0x35c051881910c6 0x9c60ca8046824f 0x2a12277c2cd16a9 0x2ca41d5835f05ba))))) (q (q (q (q (w 0x29dc1be84270292 0x1f4c41c87f107be 0x206443188571052 0x2f6a051c0d70146) (w 0x1cbc05183df8226 0x36da051c0d7024e 0x57405141278c22 0xd7c076889c884f)) (q (w 0xdf42c5c1830756 0x1f4640c87af0ef3 0x50c06b842702ae 0x56c39744278146) (w 0x1fbe05180d7084e 0x1cbc3f781530fa1 0x28c0a180d7084e 0x6740cf86328147))) (q (q (w 0x146c11b8a5c81af 0x9b619c826c884f 0x178228dc33f063d 0x36453145e1972e) (w 0x1fbe17a8bba8fa3 0x240a3f8c2450de5 0x354669484d876a 0x227623789569117)) (q (w 0x37e2481c8c51a29 0x255e1438289040e 0x29124b4c23506e9 0x13f46bd49c18cb6) (w 0x297620b8524948b 0x2b12531c1bf193d 0x14a2545c3c3085e 0x25ca20bc41702ba)))) (q (q (q (w 0x29744f04adb88fe 0x265c21989be94bb 0x17cc3ad4b2f89fa 0x1d461e187508eb7) (w 0x2d3e0d381ad1bfd 0x1d725aac38f1311 0x2d5441d4b6b9bae 0x131a5cbc7a1106a)) (q (w 0x10b420d4baf87f2 0x2ef606680e89777 0x4e409f82f901d5 0x2f6e042875485f3) (w 0x282a620c0850ee5 0x63c3bf875f01e6 0xcb44674c4d831a 0x334e1a38cf09993))) (q (q (w 0x18ea4d3cd7b134d 0x2677c6890b2e 0x30ec0004d0b9842 0x11840c8855c9a23) (w 0x271e1ee89c68abb 0xeba68cc3350d79 0x124c1d54d2d8926 0xb1c11487969a7f)) (q (w 0x2e0e5b48b829b17 0x362e1b98d8b06e1 0x2ed26c8cb8318b6 0x11ac5334bb583c6) (w 0x36a62a18c4494cf 0x51630981d90289 0x184c1f081e30b59 0x5440d1836e9b63)))))) (q (q (q (q (q (w 0x2e0e5b48b83117e 0x2122641c6131905 0x8d40d14d419a82 0x37a610482829b6f) (w 0xeac14583771665 0x33e45e34b33875e 0x2dec03288aa978f 0x312c08981a280cb)) (q (w 0x30a418f4df98646 0xc8261fcc3f19f6 0x1ac461f81d5185e 0x1844c18010987f) (w 0x2adc1048c9e80c3 0x186358806103aa 0xc640d2802b0511 0xac69049838592))) (q (q (w 0x1ac469186de9a43 0x37f64ab80009a47 0x7b26ffc2850001 0x94c4594e03805a) (w 0x1c32702c6250c46 0x2273c4e709da 0xeac192828b144e 0x1a32703c3ad1842)) (q (w 0x159a64cc3411932 0x33ec103820d1212 0x184c5f48323133a 0x10a4311420d83c2) (w 0xa0222cc4590a9e 0x242611a815d17a6 0x1dba5e9cbfb0b8d 0x9940bd4bfb853e)))) (q (q (q (w 0x382e07786c284cb 0x110c6c980550d85 0x15141ef4e158a9e 0x122c062893e87bf) (w 0x840fa8be0927f 0x9d413980bd00a6 0x861718187030a 0x364c3628ab103a5)) (q (w 0x9ce1a2807a83a7 0x21ba5f0c1fd1165 0x17c434c8e178d56 0x841d64e1986ee) (w 0x2ec0c14021875e 0x2da05dc0ef0242 0x4c603b81750262 0x14f270dc33f00f5))) (q (q (w 0x9343624e1d8e56 0xeac0f98ab09c3f 0x260c1904e21875e 0x184411b81d5063a) (w 0x180c12e86aa9307 0x389604985e29c47 0x1ac4691831300bd 0x56c069852680bf)) (q (w 0x77c16481a081a7 0x2a82713c321063e 0x2a865e78bd10362 0x1ac403e80911bf9) (w 0x199c38f868c979f 0x2f462b188688e3f 0x37f6064887b0f81 0x339e008800d19cd))))) (q (q (q (q (w 0x38a61a583490e59 0xd82715c39906e5 0x3832125c2530496 0x184c0df8001043e) (w 0x38b60c78558843f 0x1492717cc9b0d11 0x19b43184b5996b2 0xd140ea83588cdb)) (q (w 0x22ee45d83ae9c63 0x1ac42e4827b1909 0x176e11685da8b93 0x274a02dc6b100b5) (w 0xe02447c3ab111e 0x6fc70643818732 0x32263588c88990b 0xbc617e82f10c7d))) (q (q (w 0x2026358822d1011 0x38ce0cd819f0bb1 0x1dd271ac0910311 0x2fa40004ab99572) (w 0x2c0c3484e3781da 0x281c4f64b038642 0x2a8c2b48136940f 0xe4c0b887c10082)) (q (w 0xaf40a18377072e 0x4de47588908083 0x32271cc0891bd5 0x2a8c09c4e3b82b2) (w 0x1060b780409c7b 0x62c0b7c0e7130d 0x2f3e5e78186930f 0x3b44c381410402)))) (q (q (q (w 0x261e02181b30316 0x23c4c3816f0271 0x261e02188310316 0x4c415181330fc1) (w 0x154c28889ed1072 0x62c3fb8831130e 0x3941cb87c08263 0x1dc0c58a0702f2)) (q (w 0x2ba4c3c83113da 0xaf401e8a07985a 0x27b403b89870286 0x34ac047818b0aa6) (w 0x39c71e49879062 0x20c40c5855f18c2 0xaf60a182bd007a 0x5da1c8c3970721))) (q (q (w 0x261c15e839102de 0x5be418808f0316 0x154c4f68077140d 0x10c0988143057a) (w 0x62c4188d2b02de 0x5640474131811e 0x1f453c813882df 0x154e0998838857b)) (q (w 0x4fc049834b0fc2 0x38c3fb811b0356 0xaf60c58043057a 0x1f8409f834b0aa5) (w 0x1fdc15e80950056 0x8215ec0430316 0x154e40e87bf105e 0x2dcc41c88eb1701)))))))) (q (q (q (q (q (q (w 0x20b4418855f80ee 0x261e15e84d10262 0x62c4c38a49016d 0x13440218131105a) (w 0x154c3f040b7857a 0x1f405b828b0546 0x11242af80ae816f 0x20b40c588310aa2)) (q (w 0xaf605b80430262 0x23aa2afc0910041 0xaf44c3c8ad0d22 0xa8c10382090fc2) (w 0xaf452480b4857b 0x10c098882d0316 0xddc0bb4131816e 0x62c0a083250756))) (q (q (w 0x4c4268816f0086 0xf241fc803682df 0x2b403680770356 0x62c09282070402) (w 0xde07180e70086 0x2b410880771365 0x8244c387e0815b 0x46c01880ad0546)) (q (w 0x62c4188037027e 0x4c426880b70086 0xde0b780e301ce 0x6ac1e480330815) (w 0x8240368077027e 0xdc05a80af040e 0x13440b780e701c6 0x62c41880b70262)))) (q (q (q (w 0xe440bb40378086 0x62c71d808f006e 0x3941b187c0815b 0x23c01b8391015a) (w 0x337201bc18b1c76 0x165c34440ad85ee 0x20ec1cc8c4e815f 0x1f0205bc5f10be6)) (q (w 0x17cc05b883b18f2 0x14443c140b78be2 0x39e192832b0d22 0x2992017c02f07c9) (w 0x49635885c316e2 0x15841638b8f06dd 0x2efc2b58835016e 0xa0a098c08f0366))) (q (q (w 0xeb4000828b171e 0x2b42ca85991842 0x20d405b813106ee 0x6cc5df85610ad6) (w 0x14e457140ad811e 0x278c5cb869d064e 0x1e8441d83ad053a 0xe4405b82430732)) (q (w 0x189c3df882f0f82 0x4c641a83770cea 0xa2c2ea82131781 0x255a09fc5f3075a) (w 0x24446a783fb005e 0x5142b0813f1076 0x4c42e18c8303b2 0x184c1bb8831106a))))) (q (q (q (q (w 0x8dc404860c8263 0x3114098856b1c26 0x2b404787f70c26 0x20ea098c3771452) (w 0x494537416f9be2 0xe340e941258ad6 0x15442a6845b0be6 0x1a44416883b09a2)) (q (w 0xebc19280e71a9e 0xa5409288351842 0x7c440e87bf105e 0x36e42ea41258b86) (w 0x4fc1c4838d13d6 0x5bc00081f10be6 0x372c64188350ac2 0xd4441781250002))) (q (q (w 0x49609887f7011e 0x2b5402d865b1915 0x29bc30782310232 0x1cec64b405b8ad6) (w 0xe2419486c50c42 0xa544c88c21075e 0x16c41a80b702de 0x1efc417808f0fc2)) (q (w 0x19d42c288310fee 0x4943e082430262 0x346c41d405b815a 0x4fe6278835016f) (w 0xa8412f8763121e 0x352c1148ae50516 0x1f0402d86131b16 0x20c40568131024a)))) (q (q (q (w 0xddc6cf405b811e 0x2ed45c140ad80b6 0x43b187a10c26 0x23ac14a829f13c6) (w 0x2b4145805b011e 0x1fdc02d883912ca 0x2ed43b140ad9076 0xebc0ad829f11b6)) (q (w 0x7642e4863506e2 0x1f043098c45046a 0xddc1148b450d52 0x22f41d58b330516) (w 0x20b422986131072 0x4cc0008c450a82 0x2b404787f71072 0x190202dc05b11d6))) (q (q (w 0xb1c57c83710a3e 0x98c12f8d06815b 0x4c64758b32824b 0x23c11b860d182a) (w 0xa405b416f8d62 0x363c10387631bea 0x114c41640298516 0xebc31085af01ce)) (q (w 0x2de2f987f71322 0x74c2a686a10a9d 0x2dc14c8d4713fe 0x20743df882f0cea) (w 0x2de2f981f10c4e 0xd943d08d910ec5 0x2ccc4f1836b053e 0x20e44758aa712ca)))))) (q (q (q (q (q (w 0x23c41887f7016e 0xa4419883b0d62 0x2b40d8816f106a 0xa0a05bc05b011e) (w 0x1aa41b28c2f196a 0x310a073c659121a 0x20e447582318b62 0x20d401480b701ce)) (q (w 0x16c41981b102de 0xa604780ad0d62 0xa43e082290261 0x2de04786b1015a) (w 0x39e1428e030505 0x97c3b185e9027d 0x39c145825d1b1e 0xa43e08229016e))) (q (q (w 0x1ac402d808f015a 0xa3c2908d8a8053 0x15b4358883104ba 0x2b5c1b740ad811e) (w 0x2de0478237058e 0x1e0a056c0ad0f81 0xddc1d28d6d0082 0x1a2c31a8b9906de)) (q (w 0x30bc10481371a9e 0x363c3b180ad0362 0x1ac43fb828b016e 0x16c014856d046e) (w 0x34d45cc4041811e 0x2fe431a82370d62 0x20cc2c785b11072 0x8dc14181bf0ac2)))) (q (q (q (w 0xa0c10086b10ada 0x15b411b804101ce 0x16c358808f0052 0x106634854e8053) (w 0x16e3f082950aa5 0x16a056c0d905a9 0x157202dc7e10122 0x2fc35f40b78a1e)) (q (w 0xeac185830f05be 0x4c61d7829d0532 0x1fdc3df882f064a 0x4c209bc08f06a2) (w 0x4fe1a887bf105e 0x2b7422485551059 0x1a4441d85af15fe 0x184441a8dcd11f6))) (q (q (w 0x23ac19587830d66 0x20dc0148137027e 0xa6047805b0fee 0x4de30084151215) (w 0x2db434689ef0f81 0x1a4209fc60d0ade 0xa0c07385e90b32 0x6c4492825d04c6)) (q (w 0x8dc308813f036e 0x23ac192808f00b6 0x4fe3fb832b0f06 0x190c34e83a717dd) (w 0x4fc41a85f30d1a 0x189c41d88eb064a 0x1e0c4758dcd0052 0x20ca09fc7f70656))))) (q (q (q (q (w 0x21d46fe8c8d16da 0x2a1435587410732 0x280c31285f104a2 0x154446383f707da) (w 0x23c298853508a6 0xcb440e87bf105e 0x4fc6e68693064e 0x1fdc19587830052)) (q (w 0x1e844168a7711d6 0x6444ed868c8053 0x1a442d78dd682df 0x5bc163c763057b) (w 0x373419288310052 0x1fdc1958783027e 0xdc163402991d6 0xcac3c18dcd0052))) (q (q (w 0xa63fb832511d6 0xa7409682df0615 0x5841d583af049a 0x1a4c1a887bf105e) (w 0x1efc71c8184827f 0xa9c1b88143103a 0xa7435e830b061e 0xebc1bb824d070e)) (q (w 0x1e843df882f0756 0x23c3fb8029027e 0xc3c01b8d58827f 0x278c14f87a10ec6) (w 0xa409f883b075e 0x150451f40298fee 0x2e5a0b7c831027f 0xb1e3d0883b0a6e)))) (q (q (w 0x20dc41985630cad 0x37343e088fb16da 0xb1c3498399072a 0x1d2c01b816f105a) (w 0xa7c54287830ec6 0xcac19683270606 0xeac1d6832511d6 0x1efc417808f06ee)) (w 0xc0e2e580290fee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,123160269013145),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,3689646078708750237710),(20,117659958689830),(23,117661167575183),(27,7896026205001801146454),(28,5354774034573095824041765148688390),(32,123314123386406665093398553),(35,435805674616520401644369838214),(45,14362722390),(46,111611974123661),(47,67404514359065691985125515),(48,5050884559372764348197385964716171),(50,1094478076094898315),(53,61057026490673648194666635),(57,118477903405421912725274630),(60,1116992772810154000),(61,1089970077414260850),(67,213003),(71,117660227911766),(78,130845172359183),(81,9150621010532305518689),(86,1089987120515678387),(87,9187577554025263595719),(89,133605160050823),(91,1013431975439179921),(92,1269911),(93,48382269923347),(100,14362820694),(105,122058341277843),(107,7718191139),(109,63475173277808086433841299),(111,10183021592041931055122),(115,71939572589096243238879400),(120,123615100178949695544115210),(131,2434178864865653283477311055216692),(133,968367938397724810),(135,134702725259445),(140,9187577560622870315190),(143,8486186877131357364311),(146,1067482316853862573),(147,1058442681200550027),(148,14361845782),(149,400868200960679950),(150,2515266397298923014271456770277404),(151,91816201085015),(152,34458075469071241793814562),(153,8120623151),(154,436896997979643918),(155,1139539912099848367),(159,125359426314385),(162,1121523314097250473),(167,282270278373146871828672757766),(175,914332989407846546),(178,68915671624570731414888598),(180,1115162498626862568999740453831568170053509146),(182,1425423),(183,1013427574171377750),(185,56825417187140972093513867),(192,1139547610359202005),(203,1425467),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(222,194621209362531),(225,1040432130579177622),(226,544992186337779753),(227,15906463915),(229,8120967215),(231,10846928735012546469894),(232,10847144907794660253702),(233,20771378181993832634148174527314853922),(243,2250768515762013560846),(244,123157516845110),(245,1035923583082487942),(246,1035927981128999046),(247,75263602106724806187786394),(257,1135030257842610223),(261,76171108344370893549813914),(262,5030636814508507029508163267395734),(263,8264979100321725612059),(267,2170465435547780508135207559380998),(269,76171514204267911373545639),(271,1076487315742613515),(273,163425616307353245215308726278),(274,10994736874783114616842),(275,10994736881380184383498),(279,76472970648196653763477643),(280,139096341930040),(281,623997043402050974995499638963),(286,71939757268233651349733548),(287,1053937981860438154),(288,1053944578930204810),(293,59927343505434),(295,70730425021178831641632782),(300,9298280542513306992820),(306,8744603462786566275220),(307,8707655931444491026493),(310,8120508433),(311,68726658179120),(312,4543695556892443121413238981492870),(313,75264561328408890006929522),(315,3154403342),(317,8523413698179507732623),(318,76171477315288311585497263),(326,1121529912375025817),(327,1071985917487882413),(328,468430991934283823),(340,562982392705753130),(348,11289668611578937106450),(349,11289920813158069854226),(350,136903694680081),(352,828762948898177171),(355,9298212973120632660054),(360,837769598330101906),(361,73451025250240728497700998),(362,1089971177462849682),(363,1089973376486105234),(364,134704335314994),(370,1013428126947156118),(373,1237135),(376,133604757184693),(380,534854175943384603354314457224),(385,963874236320800854),(395,851282596570955932),(407,67128468243458542767206983551720685602),(422,136351858475181),(427,56631426211878),(428,8228076619823022727334),(448,139101979762861),(465,828762946549137542),(477,15101264080),(491,842273746773524627),(492,53199119357155448965939336),(493,824250001340702771),(495,1035946124077326470),(497,6979715089),(506,68726658039825),(512,1135044011537080521),(514,122601989398551),(516,139101979648157),(521,1486246156249423882),(523,122059549532299),(531,71031291808897980798419078),(538,435806883542358030672054009992),(539,2028481146123219314910669719347234),(556,6510190640),(563,15034097808),(564,66526963794007),(568,1522263958689046546),(569,1522279351851835410),(571,1139544311555875029),(585,136351656902713),(587,15101214874),(592,68010268667061703579771020),(604,1425434),(605,9335174031210213744855),(606,8389599285),(607,14564253847),(608,139104933011692),(609,3959660558),(613,968382781602865235),(627,123314123386405014953541657),(631,133605830877331),(635,47832715681821),(636,9335146994218279608473),(640,1121521666105204940),(641,1026940026482163865),(645,68726658179089),(646,9335174016363987919017),(650,481918149437112331),(651,8120664119),(653,824258249557745814),(657,11031450212346624032774),(662,122059884806219),(683,68727262240827),(687,450396249842376738),(690,194620672491619),(691,16242262243),(692,1515580),(694,15705358563),(695,16242229475),(696,16040878255),(709,100609340956698),(720,69823841904471627846181014),(721,1515567),(732,828762947287474310),(735,13282196222757367775272),(739,128108541313192),(740,74961924229805188339589286),(743,123154966773782),(749,8781708621217057087630),(751,66527366496326),(752,6936818045462168944774),(753,8781492448434943303822),(757,1116992773615460380),(758,9150404814659709632569),(767,307042076882487431396084695084),(770,1425430),(771,2535548817784198423396314847182882),(772,138554371817676),(773,130307833036972),(774,9298230999068712468650),(809,13724918087124272185396),(810,968376736504135827),(811,112434676557185976996626482),(815,1139544312092729548),(822,67103352950389460999487511),(823,76473708765685620539818156),(824,1139514620849135674),(825,1135043461982617780),(827,6752197464743073595478),(828,117660227412065),(835,616567590146589204267715207318),(842,32989308600349),(843,112434676557185976996888658),(847,102815948431382),(855,71937580309192385799610394),(858,14351864145614343323654),(859,134698563895356),(860,14499438098204019736582),(861,14647012050793696149510),(862,14315123789751604543522),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(868,5838856217),(871,851280947034923158),(872,163425615864559321056148537350),(873,819734303528910902),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,8228094636420488282251),(880,10884029392041627942946),(883,8781474434036165386382),(884,2150183023526277184971203076702218),(885,20605488368702659740253697723727413314),(888,1515697),(889,282280554095039643588122443794),(891,8670811983992216232071),(892,3350835),(894,117269494108169190139822114),(895,8780897904556331155471),(896,1035908187906162790),(897,8523395679382683443335),(898,3219787),(899,9003105606937009897652),(900,3285347),(901,14942313105852063088706),(902,15052993570294320398402),(903,1008906379337728054),(904,999917324843294791),(906,75264118773201901591347400),(907,3318099),(910,3187027),(911,139104932790453),(912,1089951383434608754),(916,307039356319737415769300418588),(918,1026919682631098536),(919,1116972981198831736),(920,136355885244595),(924,544999333834842173),(929,122408203798455938494070850),(932,307045703955139225257006268482),(934,8929061902373466005673),(935,563016481660305512),(936,133606368067797),(940,66526292623385),(941,70726772624412777812230184),(956,100609273602074),(971,1026919683100868776),(985,9335174026262411313352),(986,1139541563380875469),(988,819735405792378934),(990,837749804301860922),(992,963869287847886934),(994,1008886590141939808),(997,3959881757),(1000,116010826260627),(1002,1139547609419391129),(1004,1135006073687965820),(1006,8412544060560386654376),(1007,1121530462131069129),(1009,6936817975635126476822),(1010,9335174027361922941128),(1011,139103993028781),(1012,1121530463204868153),(1013,1121523865060548665),(1015,16980025523),(1016,2312442299146564760276648040136722),(1028,8670987650767506497709),(1029,8265105217604838694970),(1062,37480390175748646505087004),(1081,8966131051799221182624),(1082,13429788191944845393964),(1083,8781690634851731644487),(1084,6510166086),(1085,139104932552885),(1086,6980165699),(1087,6980165667),(1088,1026940026280878283),(1089,136349106503729),(1090,1237039),(1091,1117019166458323040),(1092,9150621011629736509529),(1093,133605830647955),(1094,103366643605651),(1095,842270992692084761),(1096,458769),(1097,1094503917638443206),(1098,66528238952536),(1099,589315982808027558088768069766),(1100,8228076619823022727303),(1101,20106764191529921295749887990199386146),(1102,19109680895795185690677187267669344262),(1103,74962366992199753001402566),(1104,133605562704074),(1105,1058448728514674830),(1106,2515288693821595256373964144181282),(1107,463901001410535466),(1108,828762948495417479),(1109,1094478076094898346),(1110,458799),(1111,101167351095319),(1112,6752310054181652938822),(1113,297137347494716228791800496162),(1114,626472923997202643147464048809),(1115,66526963753040),(1116,9150593984536695668794),(1117,66526426824752),(1119,1094477525801844870),(1120,66524144877606),(1121,68723436617776),(1122,76171477315281164759933111),(1123,2434136767347830231678982132613144),(1124,3691192334),(1125,837768498281513018),(1126,1139544311555612853),(1127,8389091384),(1128,125359426371738),(1129,247617025508219547944967749660),(1130,1044962122311065775),(1131,1499183),(1132,1139547611231568050),(1134,2176963522319282823190),(1135,6510272526),(1136,1103507265045233832),(1137,8781690611216795689130),(1138,2072805),(1139,14094123083),(1140,8781442908839042203787),(1141,1117010367546572857),(1142,1040432131183337622),(1143,9150593984536427307062),(1144,9187573042176412975271),(1145,1117015865104793657),(1146,614054529363309102598229131288),(1147,1121496924475826326),(1148,14315123807345938333762),(1149,1139547611231617208),(1150,133606032556210),(1151,16309330098),(1152,134702188167317),(1153,76171477315281164759916679),(1154,999917878961954963),(1155,824241204979908742),(1156,56524034368044643432644747),(1158,1139547611231699122),(1159,1094504467595583658),(1161,1044962120432017583),(1162,1040432130981970062),(1163,138548934582331),(1164,8389001245),(1165,1035930179346415677),(1166,1089973374874959933),(1167,8781492448434473517195),(1168,8389460045),(1169,66527366266918),(1170,8929070911221921120426),(1171,8634085096041432768608),(1172,116560246309013),(1173,15369650290),(1174,8781492448984833335435),(1175,1035930179346415643),(1176,16711983288),(1177,842274297670213779),(1178,9150548930945954291766),(1179,1139541563380678829),(1180,481918149437284378),(1181,56631359102990),(1182,102816753819802),(1183,16617236416925606785221221818539524102),(1184,2028404384168011861222355525255174),(1185,950361788171845811),(1186,1094477526137757862),(1187,1117021357562339383),(1188,19949415999091713996111887),(1189,73148646162828336496263306),(1190,828762946816860199),(1191,563016481592983602),(1192,71939720181062681064751242),(1193,1548344),(1194,75263602025642968384438417),(1195,589328374371474593181169139854),(1196,15089828501748160110606),(1197,463901001343385614),(1198,563016481593065532),(1199,463924642386993199),(1200,1071985919098314891),(1201,53332220223571),(1202,8120623152),(1203,66527366414392),(1204,842270998598467723),(1205,1071952929722843179),(1206,16980541617),(1207,16979501117),(1208,16980082805),(1209,122059885076627),(1210,1071960626908471438),(1211,517946946456313882),(1212,1103514963975757970),(1213,517972787932512298),(1214,16980082797),(1215,6510166030),(1216,3691380761),(1217,71031291813405979881840778),(1218,139104932765884),(1220,68726658138172),(1221,8486502191235264069775),(1222,8486502191235264069766),(1223,1094492920508293259),(1224,68726658039856),(1225,999917328870744214),(1226,1103507267595632840),(1227,1026944424662982860),(1228,1121521666642092236),(1229,3959816237),(1230,136351858401432),(1231,623997044361362754163825082568),(1232,9187505493132355141792),(1233,1089993169977376843),(1234,136903694032953),(1235,1121530463070650568),(1236,76171514204269010885206166),(1237,8929174493463661822102),(1238,2454431560583041301546289728946210),(1239,2028404386284037923462673126735878),(1240,9298280542513307254996),(1242,1094477526070509718),(1243,101167352037399),(1244,1094477526070542490),(1245,123709957939360),(1246,16980475965),(1247,1139547061408858329),(1248,616567590294190183953049755848),(1249,8121000024),(1250,1094496769738989718),(1251,68916963040788673559994503),(1252,133605562687642),(1253,136905573990569),(1254,8781492447334156582958),(1255,1425559),(1256,851278746333962378),(1257,5838684185),(1258,1094498968359362743),(1259,124807925784691),(1260,828762948898070675),(1262,563016481593032760),(1263,1099011915513651410),(1264,128657760338124),(1265,8389066781),(1266,9298001285247925452954),(1267,1013431976446304413),(1268,34760565358550211042435099),(1269,68726658187338),(1270,1026944424662892697),(1271,134702725243050),(1272,213009),(1273,3959660566),(1274,1026938926702100680),(1275,385050),(1276,134702725243034),(1277,10402324505),(1278,1099011914909311159),(1279,59380540907593),(1280,68726725247035),(1281,7248609377),(1282,129207784300683),(1284,100616656593031),(1285,180241),(1286,1269807),(1287,48384350666807),(1288,134698295418968),(1289,1269782),(1290,436896997308817433),(1291,5838921754),(1292,10402586679),(1293,4021872150410328367174),(1294,794712),(1295,129207516152013),(1296,1171478),(1297,56630755123222),(1298,68725987016733),(1299,1040432681274704047),(1301,139104060022941),(1302,284758249370278387237243076642),(1303,5838921742),(1304,5838921745),(1305,8486502191785355919560),(1306,14026637416),(1307,999917878962176135),(1308,1121530462130856089),(1309,47832514355250),(1310,9298276039463033012434),(1311,1026944424998019217),(1312,91816201084998),(1313,7248551984),(1314,136904567431383),(1315,136904298914000),(1316,14026547288),(1317,1026919682966642856),(1318,1949921),(1319,14899822619),(1320,76473708765686172980248776),(1321,13623754822),(1322,1067476821644869837),(1323,824256049930616982),(1324,116010490167411),(1325,14899429451),(1326,128657760338059),(1327,8929278096048381395148),(1328,56630755123282),(1329,1071953480082612263),(1330,9187550532427432263849),(1331,972895727079022663),(1332,4243233079294842822703),(1333,55616380669045303061651592),(1334,1121529913046130869),(1335,15772475614),(1336,1103484725191131290),(1337,8781695141208057888968),(1338,247605539200129040543652315146),(1339,794716),(1340,1237006),(1341,128108541313191),(1342,8389402653),(1343,1121529911972389045),(1344,1777761),(1345,1121529911972421813),(1346,1842027226665984034),(1347,56631359103050),(1348,139096341807160),(1349,1090001416851472589),(1350,136904768422005),(1351,999917878961111057),(1352,68723436568618),(1353,828762948696744074),(1354,2150183021712667094620374800023562),(1355,262473514573404318147650568258),(1356,122059549261963),(1357,56630687907854),(1358,53332153016342),(1359,3959832605),(1360,5111635216467800335646038409986182),(1361,1237018),(1362,1121515067961442473),(1363,9298276039463032750258),(1364,139103992914077),(1365,139104597393617),(1366,139104597393612),(1367,15089828501748159987722),(1368,15089999657227509891106),(1369,297140974714950986839901093940),(1370,2028456387322249135360833805762570),(1371,1121523865061089449),(1372,702645110592208913),(1373,9334831710354567012497),(1374,1013431975707648145),(1375,1450040),(1376,12507189738243388162054),(1377,810743601982406702),(1378,1089993169977376970),(1379,9150620990736599302200),(1380,68725986951197),(1381,544999332492271641),(1382,1121523865061097589),(1383,145657470096019569166547312004427082432546),(1384,75264635322574957228515506),(1385,1450044),(1387,1548336),(1388,14899429459),(1389,122060220620947),(1390,68726658236513),(1391,1121529912979284173),(1392,71939498793112749145948328),(1395,134697892724818),(1396,58830449516621),(1397,571997215112890985324635373772),(1398,9298280542512233480297),(1399,101167352135706),(1400,116004383023126),(1401,68727262240828),(1402,6510313549),(1403,8929061901822569136274),(1405,3959660561),(1406,309521583849251543470790049826),(1407,68726658236496),(1408,15101264032),(1409,75264192524140601371189414),(1410,534855084556336815274632355976),(1411,1121529912375042229),(1412,837755302261776400),(1413,1139547610627612876),(1414,14898782235),(1415,9187451394952519974969),(1416,8389091376),(1417,1139547061408858324),(1418,1515568),(1419,103366643630131),(1420,103366642786331),(1421,999917328870269063),(1422,3691102215),(1423,12027736550504988753992),(1424,68725986951245),(1425,563016481593188444),(1426,63227757641747),(1427,68727262240860),(1428,123314123386407213708361757),(1429,9187550532427432255689),(1430,623996742166823858302160109778),(1431,76473487341701395386130641),(1432,73450582312183234219262006),(1433,1071959527396819000),(1434,819754099772031030),(1435,8191327264457341984921),(1436,139104932561077),(1437,1058457524204880006),(1438,6241755206),(1439,123615616849935886723506194),(1440,12470512452569527910470),(1441,1121529913046376658),(1442,139104529907893),(1443,1094477525197996179),(1444,481939041164943371),(1445,8781496958631842013357),(1446,12470521474612927840340),(1447,9298230999063343480966),(1448,100617260548156),(1449,1486246156517867590),(1450,68726658138141),(1451,16980541613),(1452,122059884199950),(1453,3691200537),(1454,1071983720075436198),(1455,103366643826845),(1456,1121523865060974745),(1457,1089975025887764626),(1458,8929066404872709161106),(1459,130307027779789),(1460,846779546028187787),(1461,100065222656054),(1462,1121523315305160857),(1463,1090000317541171405),(1464,8781695141208057913558),(1465,1121521666105114777),(1466,111056580698134),(1467,128101494120545),(1468,53332153073689),(1469,1094478076094898330),(1470,6979977263),(1471,1139547609419407541),(1472,66526963761208),(1474,1121529363223486666),(1475,1139547609419415733),(1476,9298275989428407902297),(1477,1134990677303287855),(1478,111607343226967),(1480,139104530301141),(1481,74961665777173691131297888),(1482,116009685147786),(1484,1058448728716075162),(1485,1094503917571096746),(1486,1139514066999197738),(1487,129207717478605),(1488,15089733922307694616582),(1489,1117015313335722073),(1490,14315123789751940145186),(1491,3959857177),(1492,9298163401634934923350),(1493,102816485294234),(1494,1094478076094660755),(1495,8191327264458147504329),(1496,139100771664029),(1497,133605831155925),(1498,8781690607368437637255),(1499,9298122867041077305433),(1500,1094503917571219669),(1501,128656887865482),(1502,954879131560116373),(1503,1121529913046163637),(1504,1040428282691272873),(1505,103366643761299),(1506,8265118744350733107257),(1507,76473745663674068514472104),(1508,999914579554394259),(1509,1103514961828012178),(1510,9298167878296594546762),(1511,68916999808165584643080214),(1512,9150638968851158327395),(1513,8597218688323166732438),(1514,98416425255046),(1515,8966135548799832473746),(1516,563013732276863021),(1517,85771570872335),(1518,133605831139506),(1519,133605831139509),(1520,297137347494716231541116469282),(1521,8966135551548611543186),(1522,8929066404873044705419),(1523,8389091345),(1524,1040432681274695830),(1525,8781438389294415822982),(1526,76473708765682324487798937),(1527,1121515066819969072),(1528,15369437304),(1529,68723436568605),(1530,517946396499173414),(1531,3691372569),(1532,1121530463070388391),(1533,133050571571249),(1534,824256600088977543),(1535,102816283992218),(1536,1071983720074961031),(1537,563016481593163832),(1538,806213060897169490),(1539,385066),(1540,14026637360),(1541,8965959893569615552647),(1542,8966144562597096276107),(1543,623997044361362731071933178036),(1544,9335174031210079281335),(1545,139104597401805),(1547,8781690634858845749382),(1548,1071985919098724522),(1549,56630687957006),(1550,8966189605742276296870),(1551,385046),(1552,491567),(1553,123154966773841),(1554,8966189605742343676070),(1555,8388993053),(1556,102816753819818),(1557,69521425950599285541626006),(1558,1171482),(1559,1071958427885191337),(1560,76473487157030168680571050),(1561,71937949244090909535092874),(1562,1139539913509036205),(1563,8781492448434943377550),(1564,1089998668676251814),(1565,15772401839),(1566,833262149740863630),(1567,564568062428483459448483168406),(1568,138548129792015),(1570,15503966383),(1571,833266548525547670),(1572,73450730043779953600913542),(1573,968374537145409671),(1574,8301872591221211742263),(1576,8486321992267675230262),(1577,1139513522210095274),(1578,8781708649256550097071),(1579,1071983720276967638),(1580,8781708627814932406441),(1581,8781442908838773792903),(1582,6494042137350181625991),(1583,788223404620783751),(1584,1026944424327389329),(1585,9298276039463033053394),(1586,1071953480082710663),(1587,1089950282312065105),(1589,76171514204267911373553831),(1590,129207515717771),(1591,1067475718978773158),(1592,71939720181063231424790694),(1593,1071953480082833430),(1594,66527702081584),(1595,128657961664716),(1597,122059885076637),(1598,139104596959389),(1599,1000292126065686686834744426530),(1600,1094503917571219657),(1602,11207565354),(1603,14430126234),(1604,616563963369134864528970277043),(1606,517972787932479526),(1607,8120967255),(1608,1117015863091470423),(1609,1117015867252736089),(1610,4908912643605091443856000754811030),(1612,1121515066753458342),(1613,8597218688323234226386),(1614,8929233021562488823895),(1615,1071953480082833547),(1616,563016481056284720),(1617,123709958062161),(1618,9335151508263267696812),(1619,1026919682631073959),(1620,1071984816164249742),(1621,7248412689),(1622,846779546430816403),(1623,8560298174177856389209),(1624,64684468167423723425685638),(1625,139100838035504),(1626,9335174031210347692199),(1627,68917073752784360993030304),(1628,130307833036971),(1629,1008925627905581208),(1630,73146875099735434166681735),(1631,517972787999858726),(1632,76473745605103084304244904),(1633,1134986279256858705),(1634,702640713217220636),(1635,9187505493132019638417),(1636,68727597391927),(1637,8412557571358597644445),(1638,4612231017211399774237),(1639,1135033558256771143),(1640,9187577528183787217063),(1641,1121514516997619865),(1642,9187577528183787217046),(1643,1135043460975263849),(1644,14462490573459618586630),(1645,9003105614086855344295),(1647,1121523862846480534),(1648,7896044216647773003834),(1649,1117025763930816617),(1650,1117021365884239977),(1651,71939498793112199188775054),(1652,1116991675178483832),(1653,9187442420744721891414),(1654,15101149338),(1655,75264635376620353927921863),(1656,968375087236792473),(1657,1949911),(1658,7895909108658951888924),(1659,76171477310752275358351477),(1660,124806650757288),(1661,8412557571359201657000),(1662,792729753094504470),(1663,133050571571281),(1664,247606446115881703097323814922),(1665,9150404784419448447030),(1666,66528238952504),(1668,134156727894231),(1669,1425468),(1670,15089733908563463725062),(1671,122059348205725),(1672,15772401710),(1673,8375664084311025746090),(1674,1094477526137757831),(1675,68915671629080378624761991),(1676,117270269065076169429549090),(1678,101167351849095),(1679,136903225057464),(1680,8781474434036232544391),(1681,8228090126223656927371),(1682,842274297670353043),(1683,76473708765685620539818161),(1684,2028374673607142817089751238328326),(1685,8412728729584041926801),(1686,136351656902704),(1687,1040432681274720431),(1688,69823878640316744065187990),(1689,71939609680763665520074886),(1690,8781492448984833540251),(1691,20771641892936387919147812837428363298),(1692,517946396499173398),(1693,1067478468093370536),(1694,1121521114201645228),(1695,136351656902716),(1696,1135035763991093344),(1697,122608969900166),(1698,810742502202212376),(1700,824254950418882710),(1702,47832715468825),(1703,1139547611231748280),(1704,117657945169943),(1705,1008905284121591904),(1706,589330187723269991831885373575),(1707,963872585039691799),(1708,117659959230487),(1709,1035926881885814886),(1710,463901001410535438),(1711,16309215386),(1712,4966629423),(1713,76171477310779759725838392),(1714,47832514355238),(1715,136123914136696357036982884273683326713862),(1716,32439284244505),(1717,599231896087876838512083501216),(1718,4026982425),(1719,265742617134940179),(1720,90068884541281916531621932),(1721,56630687440910),(1722,589329282578656984473988858024),(1723,139100838797483),(1724,136904298438809),(1725,16711983320),(1726,842273747645841542),(1727,9150688561780017922200),(1728,8744797145060078903469),(1729,9150625516330956480680),(1730,122408351372412926619615298),(1731,9297843626821280489496),(1732,1062978719843737770),(1733,73450656103665879947215002),(1734,8486466146491702640742),(1735,7896017208799139078230),(1737,123315045737123898500644930),(1738,297140974715023048830978760738),(1739,9298230999068712468523),(1740,8120967241),(1741,1040432681274515591),(1742,6863017558368784269427),(1744,1010196855453372303454191026242),(1745,9298167937122211668057),(1746,10847144907794660253719),(1747,74962182506741865060286606),(1748,127008694263983),(1749,6494042137350181625995),(1750,9298212923639857995875),(1751,8670811985642087702675),(1752,1040455773166362759),(1753,133605562474643),(1754,2069053383298060412922936460328966),(1755,842269349062525062),(1757,2535600814892773518725530872250402),(1758,8781708621766947348622),(1759,601709891971126391396380631240),(1760,563016480385105980),(1761,14351864159359312551942),(1762,1121530462734844057),(1763,15772426415),(1764,270248417060904986),(1766,1121515618589417558),(1767,1393954483208407668336018004288269117213179938),(1768,68726658187306),(1769,491537),(1770,1135009371148746766),(1771,851985),(1772,8389091375),(1773,1071953480082833423),(1774,74961665921321318558793817),(1775,792729753094307879),(1776,53199193189111658608508943),(1777,7896026202246511779890),(1778,9150593984536695742522),(1779,125359426371611),(1780,8781699614017601216678),(1781,14351864157160289263626),(1782,14351864159359312551951),(1783,31339772698638),(1784,139104933011644),(1785,2250768520160596942870),(1787,274752016621166614),(1788,64986515114354248252702858),(1789,68726658236464),(1791,1071953479747092526),(1792,2028404386283927211470834052063238),(1794,2434141716387387666637115038695458),(1795,15503646780),(1796,481918149437308975),(1797,123615100178949695544049670),(1798,3154460710),(1799,168799994745461830155495944966730982686754),(1800,4026990639),(1801,9335174031210683621558),(1802,170157800778008366903696169689291595825158),(1803,1090000864813219954),(1804,1089933789302071357),(1805,73146838206245638688153714),(1806,15052975560844150145052),(1807,123616354679158742884614178),(1808,15089999657227174338594),(1809,139103992946861),(1810,8781492448434943303819),(1811,6899911046515867697290),(1812,9187505471138766872729),(1813,1139513521673158810),(1814,1013431976445845649),(1815,75264635318068610969821394),(1816,9187482952041386860713),(1817,7181254691),(1818,3154329622),(1819,1040432681273638935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2483903 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b46c7802f050d 0x20cc3ea861316ba 0x172c2b388370ac6 0x24941098b9c805f) (w 0x6fc02d802f011e 0x37c459c8dcd0052 0x1c2c5948af4805f 0x13ac1c381a90d8a)) (q (w 0xeac14e829909ca 0x20e447589651702 0x1fdc40e87bf105e 0x106020854c86c7) (w 0xe4622d84ed0aa1 0xe1c36280411652 0x26041d5829d0532 0xd8c01787830656))) (q (q (w 0x1fdc40e87bf105e 0xb7c6f1402f8606 0xeac14e8299025a 0xdc3c1832b1302) (w 0x1efc417802f0f42 0x1a4c04783510fee 0xa7c22e8cb2805f 0xc0c017876306c7)) (q (w 0x1041c881d2805f 0x2604710829d0532 0x1d8c01b87830656 0x20ec16385f30a16) (w 0x20743df882f005e 0xbe2e580290fee 0xcac3c18dcd0579 0xa7c1d7832511d6)))) (q (q (q (w 0x5bc3c140378fee 0x2d6a020c7f70656 0x23c3fb8d590fc6 0x1d8c020816f0f06) (w 0xc0c017882d006e 0x190c2f88738805f 0xa2c6f783ae806f 0x1f430882370506)) (q (w 0xbc41a81bf1146 0x1fdc047805b0052 0xe544f786a68053 0x10602586d0805f) (w 0x3432025cc930aa1 0x16e0c2818701fe 0x2b82047ca250f41 0x25020b7c3970726))) (q (q (w 0xd84027801b0432 0x1c320e9c183030a 0x1ffa15ec4d309b2 0x1c32163c80512ce) (w 0xb52181c451089a 0xb1a1c8c47f08fa 0xba44a042c78926 0x4840fc8019049a)) (q (w 0x61c09183af0176 0xf96322869a8177 0xeac14b829b1a31 0x57c293440b875a) (w 0x184c051415f8a4a 0x5742f0445d8d62 0x2ec1d5450b8012 0xa92298c04d0177))))) (q (q (q (q (w 0x8d464f82890126 0x15764a9836e8aa7 0x7845ca856d13a9 0x1a6e11a8237128a) (w 0x200a350c32d1031 0x2e6400046bf945e 0x327c44c80148e73 0x2b5c36f473b8d62)) (q (w 0xc74164873b0516 0x2a343b8474183aa 0x158c1d7833b0c5e 0x1d4c489876d0ed6) (w 0x5445480331306 0x1cec14582090e82 0xc8415382c90ede 0xce0ea831d128a))) (q (q (w 0x1044360825318fd 0x3bc2ea862f0756 0x1dac2b181870bb2 0x26d410682a70ede) (w 0x1d9c00b8c650646 0x1d4c3b487610eae 0x8363b6807d0ee2 0x19541eb89531961)) (q (w 0x8d411b820d002a 0xd1410389570426 0xcc1928343185e 0x7c40d987690d62) (w 0x174c412401583aa 0x11ca019c3b3076e 0x83625a84b70912 0x1a741ebc4950ca5)))) (q (q (q (w 0x6a232ac37f1402 0x38040c2473b86f2 0x3fc193832906f6 0x1d060c383af075a) (w 0x37ac1af83790d79 0x370c37e476182fe 0x26bc3b08183061a 0xca4044808d0ec3)) (q (w 0xeb41d7874106f6 0x118e4f384628e83 0x30223b1c18d1375 0x6342ad4769853e) (w 0xa140ff88a28fc3 0x19da3f1c2370c22 0x29c09d4677821a 0x143c52840a7827a))) (q (q (w 0x101c119413b8a12 0xb2c12c85c7077e 0x184462a4233857e 0x1b9c50580148fef) (w 0xafc44c8d211496 0x1ac46be8d1d01da 0x564e783151262 0x1d4a418c9271081)) (q (w 0x2b64259489989ba 0xb2c509894a917b 0x5408a80ed0592 0xc6444280011146) (w 0x5618a8d7d1a3a 0x268246dc6c30579 0x45a475cabd031e 0x105c485c50116e6)))))) (q (q (q (q (q (w 0x9743cb82090d22 0x15142f082eb1212 0x2415f82c902ba 0x45c18a8931002a) (w 0x416480150012 0x428580149213 0xa0410482328a17 0xb2c12c82eb122a)) (q (w 0x8d418c8315057e 0x1ac42934233802a 0x541b382350512 0x16421c49118632) (w 0x25e4351891100c6 0x1a4434584671216 0xb2416582090546 0x8bc48481110012))) (q (q (w 0x5418a893106ce 0x33f400082330a16 0x5411a831901da 0x18429340598002) (w 0x24c400a83670732 0x37144bc80010466 0x144416582c90222 0x142c18a890900b2)) (q (w 0x13142d64059910a 0x308a030c6b1182e 0xa546fd423388a6 0x13163c6879308cf) (w 0x119e41d84671069 0x1ac411d89610415 0x2403780468417 0x17c0f08c6a808f)))) (q (q (q (w 0xc4c2a9405f9a46 0x17c61f81b51262 0x16415f82cb046a 0x22b4561405f8d62) (w 0xafc1908325068a 0x34c410d423b80b2 0xb2c11d83131262 0x1504001423b80b2)) (q (w 0x119c36484c50a17 0x9642d780010a8a 0x166410582bf0596 0xb2c18981eb04b2) (w 0x8ec0d88009057e 0x168c000420b80be 0x16402f820b0642 0x82e11b8d8880bf))) (q (q (w 0x111211dc2c30a35 0xfcc5f0425988ae 0x80449e872c88cf 0x146e20689ea898b) (w 0x305c0048c011865 0x60a2a9c1e10c26 0x187a2d6c1871bda 0xd7a364c3eb07de)) (q (w 0x29ea442c183115e 0x164190459b8b36 0xb60168c0a9213 0x95c2628cf911f9) (w 0xbdc10082cb1372 0x22ac44681a291fb 0xc8c47e8b7a911b 0x30c247ec2cb063e))))) (q (q (q (q (w 0x32e4305890b836e 0x184c0f18b5c9223 0x2ab439883749227 0x125c676841700d2) (w 0x58c020492782ba 0x282c05080bd0202 0xc72020c9f1010a 0x11d429341639212)) (q (w 0x76c1a1831a9213 0xd140b1431b821a 0x35aa4abc1db1283 0x15642ad849f165e) (w 0x25e623a8c7692c3 0x1dc24c0c5811a75 0x16842b64983810a 0x15522d0cbdd08fa))) (q (q (w 0xa287c4030a1e 0x2d7a4c3c5411a5e 0x151448249a18736 0x22862a288a0920b) (w 0x30924d9c6590c75 0x151456d49cf8c1e 0x197e1e1865e93b7 0xf7a4ecc33f13b1)) (q (w 0x184c5da43df8016 0x28a62a0855a940f 0x271a446c0651119 0x49410549c7877a) (w 0x11e0d88046824b 0x2702439c54310e5 0x66c54a49c1877e 0x2a362a18cb694f7)))) (q (q (q (w 0x182209dc5110275 0xed449f46099222 0x22761da889c9223 0x267a231c3bf08c5) (w 0x150c6df493f9af6 0x16a425f8ab6933f 0x170c0ee83450642 0x8dc3088284897f)) (q (w 0x2b0e33a80a2952b 0x24221e0c3c1138d 0xf1c4e049098a8a 0x271e1a08cc09383) (w 0x297a231c3c308c5 0x19d46b14ad58a82 0x2b6e28280b295b3 0x1b46368804d145d))) (q (q (w 0x53a4b4c15d12d1 0xe1c571c04d003a 0x28bc50b8d651476 0x2746b24ae58756) (w 0x2cbe1458dda95f3 0x21c1c38317b1 0x2ce603e80911b7a 0x166a5afc1d50001)) (q (w 0xa0430a43fd87fa 0x2edc5648cf48b37 0x20c42c746158aa2 0x33ba5c1c841108a) (w 0xcec40c4b8f8cb6 0xc1a74b958efe 0x39a1a7c8ed063e 0xb3c32040e7845a))))))) (q (q (q (q (q (q (w 0x7fc52b42cf8902 0x254411582888903 0x295e70680008457 0x25a115c6b10455) (w 0x1e125cbc00b001e 0xb740a74b9d96b6 0x211c4438b92976b 0x1a8635087f29727)) (q (w 0x211a444c8891439 0x30b44ba4bd9943a 0x10e652484389813 0x1302524c49f0ce5) (w 0x2a12605cdf104c6 0xdfc6b64c15864e 0x309615081269847 0x30c615186b118b5))) (q (q (w 0xeb414f80790755 0x1e741c7881a80f3 0x198463e4917922e 0x4f661e813c9867) (w 0x179e2f389810bdd 0x15bc31982a711d9 0xe8a2f7c6270ac2 0x30f619f89d91152)) (q (w 0x261fc1030ffd 0x10644c74c438c22 0x313e4cc8690931f 0x31562b58a650bcd) (w 0x316e32e8a6d0231 0x2f5406781a70c81 0x28dc20c84c90a4e 0x31a62a288a108fa)))) (q (q (q (w 0x2a5a520c5af1481 0x110463cc4210766 0x12c41e98c3e98fb 0x113c6c94c7f8966) (w 0x29ea641c54d0aa2 0xd7c1ae8053048a 0x5a61f881689917 0x196032823f1155)) (q (w 0xf6211fc15911a1 0x318264bc095007a 0x26ec4ca446388c6 0x265c23149959c5a) (w 0x21a2231cabd151a 0x1a42546c80112ca 0x158c2ef4b15962a 0x1041d64cb187a6))) (q (q (w 0x32ce32c89ca8083 0x37fa65bc3251109 0x3306358807d0122 0x40c66ec9f10eb9) (w 0x32a40004cef8306 0x341e6598bc699fb 0x33f268ccdd70edd 0x1ac40c38c1f00fa)) (q (w 0x1ebc44a87a899fb 0x348e22b8caa9a37 0xc4c2d4807d0b35 0x347c1fc8403030a) (w 0x1acc3d989990aaa 0xe040dc85670a82 0xdcc0a1825f0fce 0xe64355825b06de))))) (q (q (q (q (w 0x1f9c1c08c768807 0x1aac12d836f0e62 0x96e5ab84030732 0x22aa1c0c2950c45) (w 0x96e1cc825b1aee 0x339a201c3471b35 0x166e35889750d9e 0x20642d4c1490ef1)) (q (w 0x151406446cf8f5e 0x5243678805142e 0x2ca2367c7af1032 0x1f9e2a7855109b2) (w 0x312600585451891 0x1dd20b2cd4902c9 0x3f46b74c778676 0x107c21285d281fb))) (q (q (w 0x7f40fa858e8ba7 0x35ec17b8bc69a3f 0x2f1e6f888fb1966 0x302c6f88c110741) (w 0x158c4094cb3919a 0x31444004d2f902a 0x34c610e88a698a3 0x2c6a60ec60f1839)) (q (w 0xaf258dc54508fa 0x302c5e34d3b955e 0x2ee464083c8978f 0xa4c04180209773) (w 0xa4e19d89668107 0x2f3209cc4990271 0x1ea25e6c8431062 0x2d52640c865071e)))) (q (q (q (w 0x32844334d478a6e 0x3286430886d10de 0x32f2101c2031019 0xa2c1334cbd8016) (w 0x4e2133c3af0756 0x2d5c1d04139893a 0x25400043a18d52 0x153c30d8a00893b)) (q (w 0x158c6e84d4b9622 0x10614f80409ac7 0x28da6b5c9170755 0x78c6d34c6398c6) (w 0x13444b341e39802 0xce433d8dce9803 0x43465e467b866a 0x152c30b83e49adf))) (q (q (w 0x185c558869c8a97 0x185e0fe87950f4a 0x1a7431182e31c3d 0x2bf416e832e9af7) (w 0x185c6bd85f30bfa 0x7f42dd8d931b0a 0x1e543d288950cfa 0x185e29786450f3e)) (q (w 0x1e9430b84eb0cf5 0x14bc322879f0f2a 0x35ee4ee87ae8c2f 0x2d342b28ab115e5) (w 0x1c7433f8d050b7a 0x364c6c288f90e66 0x185c6bd84db09d6 0x1e543d2852f0a66)))))) (q (q (q (q (q (w 0x1e8c3d786450f3e 0x2bf416f832e8c2f 0x191433f8d050b7a 0x17ec385867b0bfa) (w 0x1e543d2895d07ca 0xb7e3228b270f3e 0x1e8c3d784e509d6 0x152c33e432f8c2e)) (q (w 0x19143d18617065e 0x140c575432f8f5e 0x11b43d08541173e 0x1cd42b2862d08d6) (w 0x17f457e86c5090e 0x1e9c4ae83e505c6 0x1eac3cf87950f4a 0x7f463b8645164e))) (q (q (w 0x191444a86810cfa 0x1ebc322832f1a36 0x19fc1d386248a97 0x1e621f8c5bb07e2) (w 0x1d5404189170416 0x18b42b08b010322 0xb7c27484890eea 0x25741f285f107e2)) (q (w 0x2c9c3d5854b09a2 0x1a4c3cf87950f4a 0xb7e19787af0c8a 0xa7c1d686991a45) (w 0x1d521f2c1910eaa 0x1e9c51f855b0ed2 0xfc61f286990a82 0x15644f684ff16dd)))) (q (q (q (w 0xfc457987ab0a82 0xb7c1f286270f4e 0xf963d78645065e 0x1c4c3868421163d) (w 0xc0469684bd150a 0x13a43cf87950f4a 0x11243228d0509e2 0x138c3d085430aaa)) (q (w 0x277426882df0eea 0xcbc3d783e518ee 0x1e642b388d485bf 0xb7c3cd88ad14de) (w 0x1ea42d787a10a86 0x34144ee867f09c6 0x189c1f28c770eea 0xb7e19787af0c8a))) (q (q (w 0x1db2197c1250c19 0x2ebc51943e5853e 0x13a65f3875287e3 0x2102057c0af098d) (w 0x1d2c32a411f823e 0x2a44542862909e3 0x2bcc2f982a90baa 0x2a14278454b86fe)) (q (w 0x16ee19388ce89e3 0xacc22d8bf30a79 0x2a14278872b0e1a 0x16f62dd8a010846) (w 0x152c31481070c41 0x125415485d51522 0x2804211837f15e6 0xfcc56741078be6))))) (q (q (q (q (w 0x18841948423020e 0x2bcc24a88c31322 0x41e2f98a0106fe 0x12d2154c5d10881) (w 0x11c436084450036 0xfdc1548633018a 0x20a43e9870d07de 0xdfc579849510ae)) (q (w 0x206411085f31402 0x158c45942a98e46 0x187415483b915d2 0x17cc2788a851402) (w 0x1f4c14c81a91032 0x2bfa154c857053a 0xacc4bb82a90b7a 0x1f4c083854b09e2))) (q (q (w 0x2bcc24a88571052 0x21a42f98a0106fe 0xaa640c85bb1032 0x61c0c180811b85) (w 0xee61cd88aa8103 0xa021f9c18f08c5 0x36ec2a84463957e 0x1d4652454b8c36)) (q (w 0x2af463089950942 0xfd2250c5410ab6 0x23ac2ad876f0892 0x63c5fd43f590aa) (w 0x16f65d38e008b77 0xcba2e8c0f51445 0x157a197c2370c22 0x214c41387cf052a)))) (q (q (q (w 0x5a41d546178fda 0x5a629b8a251592 0x53a1b1c3631089 0x134174801906aa) (w 0x285c0908123061a 0x200c08188270d7e 0x1094452401989c6 0x48e0e386aa8243)) (q (w 0x37da174cc3b0c2d 0x2f545cc461b81e6 0xdd402c80a28c53 0xdb232ac61316ca) (w 0x38641d6436d95ae 0xa2c53b84530c46 0x3b4505876f125a 0x8d450986550c2e))) (q (q (w 0x3b430b8009001e 0x43400a8c92801f 0x2f540688b63022a 0x50c50e837506e6) (w 0x19562a380ed0306 0x3c35fc0d30e41 0x17c44de83ac8e27 0x50c294840d0bae)) (q (w 0x84c43380ed0306 0x3194145800f0caa 0xeb2399c6170e26 0x21bc20685d70d32) (w 0x29dc0a187330a52 0x1c4c632828b0306 0x84c43380ed0c2e 0x2c2389c00f0caa)))))))) (q (q (q (q (q (q (q (w 0x14a420d8431085a 0x1dbc0c18143004a 0x9fc35f80ed1416 0x185c32a871304f2) (w 0xac4514025801e 0x2f546d7402b8062 0x3c012802b0e42 0x36ac68c400f8c2e)) (q (w 0xddc67183ad0516 0xdd41b980590632 0x185c11a861317ca 0x24b4505876e804b) (w 0xc4440140b18c2e 0x6fc07682a70632 0x61c03e828906da 0x8d407680b10516))) (q (q (w 0x1afc05c80250c2e 0x61c5718182804b 0x5433740b1904e 0x8a43548bcb05ea) (w 0x21b213fc37106e6 0x1ec19d880312ae 0xe541cc83ab1ada 0x4fc3c7827f06ee)) (q (w 0x185c42a8a0b0ede 0x60c0a1800b0012 0x3c422802501da 0x4343c7427f85d2) (w 0xdb6196833b1006 0x1e3c1cac18d07e9 0x21b40b188030656 0xe3c19287ad06da)))) (q (q (q (w 0x319414583ad075e 0x219c00788450c2e 0x21bc012803105d2 0x11d4576403184fe) (w 0x252c2938b8515fe 0x17cc2eb840d0876 0xdd2218c86710de 0x10c41098b65002a)) (q (w 0x50c0c3800b0012 0x211401280ed0306 0x3e13f82e9001e 0x1d3c54284910605) (w 0x12f41b68ad915fe 0x3c4368ca119c6 0x21bc01886130be6 0xba4433802504fe))) (q (q (w 0x185c42988270f9e 0x561458b10801f 0xe1430b86130d5d 0x1abc30b40258292) (w 0x21bc3d68149070a 0xc0c57f4031902e 0x2340e986c30b6a 0x262426182e10a72)) (q (w 0x219c05f822115e6 0x18441af83610306 0x1f3c01288610062 0xe1430b8853104e) (w 0x205c3d6814910de 0x9400a886e804b 0x1f42614015902e 0x5640b87ad002a))))) (q (q (q (q (w 0x92c11280bf0a45 0xd8a012c36106be 0x16ec25040318a82 0x96c485422190aa) (w 0x7544a0424b8452 0xdbc4f78cfb0cde 0x389c30b427f8d52 0xbec139866e85c3)) (q (w 0x215413f823505c2 0xc32139c6a90c2e 0x200c09880f30162 0xe1c007824b04e6) (w 0x1e3c3d6891d06fa 0xa7c3b7813f0442 0x1f3c2a082e9075e 0xddc30b885510a6))) (q (q (w 0x4c62a288368163 0x185c6148c2f00f5 0x2cf415e42218d62 0x60c07d84ad167e) (w 0x1f3c2298a1d14ee 0x151441b8853104e 0x5d2139c541108a 0x50c0768a6b014a)) (q (w 0x1c84071818b04e6 0x29630b80950126 0xeb404682990ec1 0x209c3e7881706aa) (w 0x9fe139804d10a6 0xe4c0b781d918d5 0x21b413f83710736 0xc44194832d054e)))) (q (q (q (w 0x6fc0a18855061e 0x61c3588617050e 0x5d20b7c2731442 0x1ec0728c3d00da) (w 0x28840b788030dce 0x9cc0a186b10c2e 0x5cc61e416f8316 0x166c18f807b05e6)) (q (w 0x1ac430b88550dce 0x40c09841738316 0x2940b988030263 0x9cc0a1816f01da) (w 0x200c6a48e1a814b 0x29430b80ed0262 0xd0c70d41318ede 0xbdc072817682df))) (q (q (w 0x80463941738286 0x294098817300f6 0x9cc35886170316 0x40c5e740a58ede) (w 0x88449e8803098a 0x205c0a1885502de 0x9cc2a288370292 0x6fc0a783108263)) (q (w 0x234108832702df 0x40c0c38cfd15ca 0x10c39089331006 0x24b40a388271862) (w 0x151441b86b10c2e 0x5ce1398149102e 0x1f4046816f050d 0x30f44018103030e)))))) (q (q (q (q (q (w 0x4c40b9807b05b6 0x205c2a2892d106e 0x2943d68149028e 0x1ac430b88270ede) (w 0x4d450540a584e6 0x15146338837010a 0x29404c8541108a 0x2c5445d886c8133)) (q (w 0x134414586250b5e 0x2642a088450aa2 0x150422988448133 0x10f425a40998132) (w 0x3d4052c551030e 0x21142a28837193a 0x26604c878f0a82 0x200c0f0893b10c1))) (q (q (w 0x61c2a288370206 0x97412b807d0506 0x2114358861712ea 0x4aa098c0990a82) (w 0x20dc0bf8a1d08a6 0x150442282730a8a 0x10fc0de85d88257 0x1cd4391820d07a6)) (q (w 0x23443382131742 0x4ac0c38b391982 0x20dc0a588270f9e 0x2645a588170a8a) (w 0x9cc09886170d62 0x2c44018886e8257 0xa841b9876f102e 0x4c4095828b04aa)))) (q (q (q (w 0x185c13981430132 0x26617788ec8063 0xa02095c03105d1 0x382c27341318426) (w 0xfdc50d89fe826b 0x2340c18135118e 0x103420885290286 0xf2c43c8445167a)) (q (w 0x123c42988270f9e 0x19d401885510a9e 0x161c501414790c2 0x5be2fa8b3d15d2) (w 0x1f3c1f685ad11f1 0x3b42478853104e 0x5ce018800f102e 0x21e42068a130a51))) (q (q (w 0x51c26680ed02e6 0x5bc2a884d1106e 0x185c359861310c2 0x51e018854f10ce) (w 0x51c25389a3150d 0x1acc30988610302 0xc42a884d10c2e 0x10fc53c84cc828f)) (q (w 0xc42e6858d0796 0x3c2d6881682e7 0x21e41e584cd01da 0x5bc50188f902e6) (w 0x209c3e7886119c6 0x153c24784d110a6 0x21b426d883709d6 0x185c62280310aa2))))) (q (q (q (q (w 0x51e018814710ce 0x2ac457982e70755 0xfdc6c9816f950a 0x209c2a7855102e7) (w 0x21bc4c88aff03f6 0x1f3c4298867028e 0xc4359412b8256 0x8462518264828f)) (q (w 0x1a445c385c500f5 0x4ae229812a80f7 0x8860ef81e11585 0x95630b80311889) (w 0x5600a85bb1621 0x95e0c18df30755 0x6343d6838f1c2d 0xcac3c785110ab2))) (q (q (w 0x21b41d683af06ee 0x4ac422803112ca 0x338c663876e84e7 0x21544c88aff053e) (w 0x112412a812b108a 0x338c249868284ff 0x2114283850910da 0xb8626882550256)) (q (w 0x10cc3b7829f04e5 0x156417083c918c2 0x4ac422803110aa 0xddc58c42738602) (w 0x35a46b6830d102e 0x1e3c0798b5b0656 0x21140c781910f5a 0x2c3422142e18256)))) (q (q (q (w 0xb843b7808513e2 0x9ce018844904e6 0xcac43685110f1d 0x4ac42283af12ca) (w 0x2114018855485c3 0xbbe13982e98256 0x2d6c0c3832b0a61 0x1dbc0c8878f01e6)) (q (w 0x13442ad82e1053e 0x214c41387cf05de 0x9cc09588450062 0x20dc00c886c84e7) (w 0x1eb41f9818f07ea 0xeac058886f13c6 0x215405b878f0656 0xc0409588450062))) (q (q (w 0x1eb200cc27310ce 0x2114018838f072a 0x92c03d40b78256 0x2dc4378763123a) (w 0xc94195886d0f1e 0xeb41d7896505c2 0x185c00c876f053e 0x219c09588450062)) (q (w 0x18440a3401984e6 0xcbc00a881680f7 0x4ac422861710de 0x6200ac2550ade) (w 0x1e3a00cc61700f6 0x26644f6886d0526 0x2184095884510aa 0x25f203dc4d104aa))))))) (q (q (q (q (q (q (w 0x11241d6862306ee 0x31842838180816f 0x215405b829f0ede 0x2de12a812b108a) (w 0xcec058c0b10755 0x338c68c813f0f1e 0x211442a80b710da 0x2a2205bc2550256)) (q (w 0x2112125c33b09c6 0x1e3a058c12b0162 0x16c419d8d19027e 0x2184095884510aa) (w 0x10345c2427384aa 0x13f441b83d30882 0x4ac422825510c2 0x2c4139886d0aaa))) (q (q (w 0x2dc09588450062 0xb8605b82e88527 0x1e3c52385d1106d 0x33fc139813f10da) (w 0x4ac42288550162 0xa4c12a8861016e 0x1e3a058c2e109a2 0xa7c19d876f147e)) (q (w 0x21544368ca115b2 0x2c409588450062 0x2bca05bc25509a2 0xe9c3a5898907ae) (w 0x21bc42987cf02de 0x3c4d442738162 0x2c4431088170b5e 0xc94199833704e6)))) (q (q (q (w 0x17cc00c88030062 0x3e33a80b110de 0xebc4f185bb0f59 0x2dc288878f001e) (w 0x4ac422801510ce 0x21142ad80b110de 0x205a007c0310256 0xa7c4338b11065e)) (q (w 0x1ec22f876f04fe 0x15bc09588450c2e 0x3c058886f04aa 0x32842f98bee801f) (w 0x205c192832f10ce 0x15bc30b8b11075e 0x95400780b110de 0x6600782e8802b))) (q (q (w 0x1eb4386853b16a9 0x2bfc24389e70b66 0x5bc00c844918c2 0xa74308876f10ce) (w 0x3c00a8147053e 0x95443080b110de 0x185c018812b108a 0x1f3c413885310aa)) (q (w 0x6b4084899c801f 0x183c16940158482 0x14a420689e88033 0x27aa018c52708d6) (w 0x1b440c1407b94b6 0x29446c388948163 0x1e2427d899e816f 0x1e2405b800e8257))))) (q (q (q (q (w 0x13ec268812b0f22 0x2de27e878b09ea 0x2de05b854314dd 0x1e1c3c087770abd) (w 0x150c622877b052a 0x51e10e8c068257 0x2bca120c3f30ea5 0x193c44d42558c8a)) (q (w 0x1a0c44a845105ce 0x1e043bb85f315fe 0x265c20e84d10f0e 0x16c405b878d0f12) (w 0x4ac3c584fd0f22 0x9fe1b386aa84e7 0x23343a98abd0741 0x124c3218dd713fa))) (q (q (w 0x9cc3c98683112a 0x1e244cb84d10a86 0x1e442d880b70ada 0x9ce095878b09fa) (w 0x1c341bb8a850759 0x177c3c983cf0d52 0xb9c32186450c8e 0x1e043bb8683112a)) (q (w 0x265c20e84d10f0e 0x13f43c885b10f12 0x1e2c139800f0ac6 0x2de05b878d0256) (w 0x1dd2095c47516b1 0x2214139c3f30292 0x1e241d6829f0ea6 0x328c31242938a86)))) (q (q (q (w 0x124c14982d3874e 0x1e442d88231064a 0xb4a118c0b70a86 0x25da169c0b70a86) (w 0xa7c3be875304e6 0x16bc16983ad0526 0x150c3c483250d22 0xa7c1204273816e)) (q (w 0x1e243e583af0eea 0x20c71b42418a86 0x1e2c1f987530102 0xdec2d887750d7a) (w 0xce414982d306fa 0x9cc3c88493066a 0x1e043bb8241064a 0x3c2a187890f0e))) (q (q (w 0x15ac23b42418efe 0x20c3a942738cbe 0x1ddc139855518c2 0x9043c487870f02) (w 0x36a43bd8543016e 0x9cc588879284e7 0x1dfc6d4877b052a 0x1e2c118877e84e7)) (q (w 0x2c3c467423184e6 0x3184274429386fe 0x27045e38a470f26 0x9043bf80b70f12) (w 0x2a146d042d384e6 0xdfc25e845115e6 0x1e4c5888aff1242 0xb4c3c882310b62)))))) (q (q (q (q (q (w 0x1dfc3c387810eee 0x1e32118c2730f16 0x2dc120823118d2 0xfc424d8aac8463) (w 0x2440008c451876 0x1e24630845f0256 0x2dc2a185550892 0x32ac1cd897c8257)) (q (w 0x15643a981930892 0x2dc118812b0aaa 0x30ec3c6412b8a86 0xa7c04189910002) (w 0x64e3c387810eee 0x309c0008a9512f1 0x318422f80a90eea 0x64c3a980ab07e6))) (q (q (w 0x4ac3c982310f12 0x2dc2ac85550892 0x307400740a98a86 0x2de06186328157) (w 0x1d72095cbdd001d 0x3cc0544193810a 0x9062c188e08463 0x3a139c641001d)) (q (w 0x26bc1ae42d38ea2 0xba6081802885c3 0x22d2177c8d9001d 0x3542179c9310a02) (w 0x2146b942318462 0x2fa444b8ce885f7 0xafc53c86130902 0xa0a1aec07d0012)))) (q (q (q (w 0xd8e1b9837715a6 0xeb41d582970df9 0x1f4c42b88291bd6 0xddc50581f10092) (w 0x24b43b8880506e6 0x26e400481ed03fe 0xe44293429786c6 0x11ac25b43638d62)) (q (w 0x134409e436d947a 0x12d43c88093008a 0x211c6e98a150ee2 0xe64493892919d2) (w 0x27241b68bb1181a 0x20e408d810307a6 0x2d1c431885906c6 0x26e44028bab06ea))) (q (q (w 0x1ac4004837306ee 0x11614b86110ae2 0x61a08dc3771a7d 0x254441413d9bc2) (w 0x2f6214bc28b0502 0xd426682e509a2 0x40c41c8545052e 0xeb4145813d01da)) (q (w 0xa9c08d880506ee 0x22fc4dc837306ea 0x2b5a01ac375008a 0xd45b181df052e) (w 0x1cba022c3730016 0x25a08dc0451786 0x13445d18289014e 0x323425a8325037e))))) (q (q (q (q (w 0x211c1e98a3b0206 0x1ac42a285411072 0x3c43188690a4e 0x3645ea82a7006a) (w 0x1cbc16488050196 0x276c41c413d808a 0x1f8c03e844707a6 0x82c206826319d2)) (q (w 0x15bc431813d0fee 0x11439782c5006a 0x2b4c64f411b8236 0x125c0ea884708ba) (w 0xdcc1bb8859045e 0x21c447389ea827b 0x158c319846b027a 0x46c5f28a0510d2))) (q (q (w 0x3c43182a7008a 0xd61ba80350ade 0x18443f18c3719d1 0x20e2022c2371756) (w 0x20140568c87145e 0x98c141890f03c2 0xd43088ce904ba 0x8dc1ba8bab06e6)) (q (w 0x2d8a08dc04500fa 0x25c5cb802b17d2 0x30bc022837306ea 0x76410489cf0c22) (w 0x46c01a8bc10546 0xd745f2402b846e 0x76410489cf0056 0xdd4022811b1782)))) (q (q (q (w 0x3a015c237006a 0x31240074045968e 0x343454e8b288237 0x1a4209ec08d02fe) (w 0x247a131c34b1952 0x23740c442978d62 0xa14141807d037e 0x339a0c4c6b10426)) (q (w 0xb1635882a30542 0x238a1aec0930001 0xb2c44743638d62 0x177c409436d801e) (w 0x2cb433189de8723 0xacc1938c8a872b 0x24c03543a183ee 0xf5e2b58c5a80d7))) (q (q (w 0xb5a1fac47d001d 0xb0c00742d78c4e 0x10c632e800e8587 0x3a219c661001d) (w 0x18ec007443b8c7a 0x117631f800e88a3 0x3a22fc56b001d 0x189c2b34477917e)) (q (w 0x120631a800e88fb 0xb52243c639001d 0x196400742d58c4e 0x11e623c800e8937) (w 0x3a242c6270909 0x18dc00744838906 0xb2e165800e89c7 0x3a274c65b001d))))))))) (q (q (q (q (q (q (q (q (w 0x23c400742cd859a 0x13ee313856e89eb 0x3a283c6271361 0x2724007450993aa) (w 0x14c651e800e8a47 0x3a260c4c1001d 0x29fc0074539936a 0x157e32f800e8a77)) (q (w 0x2c4a2b3cadf001d 0x224c007456b8c4e 0x13e627c800e8adf 0x297a2cdcb91001d) (w 0x12ec00745ad8c4e 0x16ee3138ac48977 0x3a200c6270801 0x189c5b745c5960e))) (q (q (w 0x174631389be8b9b 0x3a30bc89f001d 0x189c5c246359766 0x18e65f1800e8c6f) (w 0x2bda31dcbdf001d 0x3044007463d8c4e 0x46608c800e8c7f 0x3a320c627127d)) (q (w 0x189c5f24655977e 0x196e598800e8cb3 0x31aa32ec687001d 0x2eb4007465f8c4e) (w 0x198e486800e8cc3 0x3a343c8c5001d 0x2cc00746af954e 0x1afe684800e8167)))) (q (q (q (w 0x33da368cd15001d 0x27f400746fd8c4e 0x1c86455800e8e27 0x19ba399c945001d) (w 0x189c693466f8c4e 0x1d8e6a7800e8ea3 0x3a3b4ca83001d 0x357c007476f97ae)) (q (w 0x1e063138bec8ef7 0x3a3c7ca6d001d 0x23ec00747999be2 0x1e86466800e8f3f) (w 0x86a3d6ce13001d 0x2e6c007421b8c4e 0x1fb66d9800e8f9f 0x3a401c6271249))) (q (q (w 0x2d1400747078e0e 0x209e3138ad8902f 0x325241bc627181d 0x277c00748458c4e) (w 0x21564cf800e90a7 0x3a430c873001d 0x336c0074867996a 0x1d36313874c90db)) (q (w 0x3a13ec27d001d 0x189c54544ef89de 0x21ce31389aa90df 0x3a441c903001d) (w 0x228400748859116 0x224e6c5800e9117 0x3a44bc6271871 0x189c4a5489b9372))))) (q (q (q (q (w 0x22863138ad4913f 0x2f2a452c9b3001d 0x1a6c00748ab8c4e 0x22d65bd800e8d37) (w 0x1822178c2f1001d 0x23f400746098c4e 0x2236446800e9177 0x258245fc62716c9)) (q (w 0x189c5c148c38c4e 0x16862d0800e918b 0x3a09dc6270275 0xb400748cd95b6) (w 0x236647f800e805b 0x242a46ecb8f001d 0x2d0c00748e18c4e 0x239e605800e91c7))) (q (q (w 0x3a478cd07001d 0x315400748fb98d2 0x23fe619800e91fb 0x3a032c065001d) (w 0xb3c0074903931e 0xee61dc800e859f 0x32f2485cbb9001d 0x189c6b7490d8c4e)) (q (w 0x24765e3800e921f 0x2b248fc9c5001d 0x318c00740ad8c4e 0x2496659800e8c4f) (w 0x3a493cb1b001d 0xa3400740198032 0x8ee11d800e851b 0x3a1cac395001d)))) (q (q (q (w 0x9141d6400f87ae 0xc1435e837b06b6 0x5d21adc329064e 0x221c6eb41758316) (w 0x24a65c4884887af 0x19863308db706e5 0x1a3a496c3f50a4d 0xa84008468f89a2)) (q (w 0x184c6d3493b8546 0x25062b185d4927f 0x18824a2c5b1197d 0x271a233c62308ce) (w 0x29a43f9494b8366 0x10da4b0c8151026 0x1d1c32b443788b6 0x25de50e880c8e8f))) (q (q (w 0x289424984ff0ff1 0x20143cd84d113ba 0x263e54087f892f3 0x124c544499189fe) (w 0x25e44038991132b 0x263a4bcc4d1100a 0x16ea4bcc97909fa 0x348a4c8c3c3082a)) (q (w 0x27b43be499f8be2 0x20142e8824b10de 0x15044bc80290ffa 0x3562125ca810ff2) (w 0x2a043fc89a38a22 0x22724d4c24b12f2 0x16942598897043e 0x1ffc1e583d5079a)))))) (q (q (q (q (q (w 0x11f45118685096a 0x21bc4c886a51002 0x26a41258999083a 0x1fec54087f90a82) (w 0xa426887fd0f6e 0x284c24b421f92f2 0xa426884b308d6 0x28943fc424b92f2)) (q (w 0x1e6c268824b0b4b 0x1692125c21f100e 0x268c403879b09a2 0x92e4bc821f0496) (w 0xe3c48c86190d39 0x92c4028d030cfa 0x13443cd821f100e 0x370c28a85648497))) (q (q (w 0x1af228ac6dd0d6a 0xdfc34e85150bfa 0x15941c682548a2b 0xae437a87090db2) (w 0x253c31685870a2a 0x1fd43db87fb095e 0xcd4322867d03fa 0x3ec08084d113ba)) (q (w 0x20042ab87f28a2b 0x15042e6846b18f6 0x25722abc0290962 0x11b438688d31562) (w 0x155c1f785150966 0x13fc4f68029083a 0x1ff43fa87b70ff6 0x7f42a3824b02c2)))) (q (q (q (w 0x13444ee86450cfa 0x134433a89dd0926 0x1456505875c82c3 0x35642a0855791d6) (w 0x58440284fd0a22 0x155a0b0c24b0ffa 0x356412585410ffa 0x13444ca455789fa)) (q (w 0x5844038557100a 0x14440c687808aaf 0x1ff40b088070aae 0x95440341618496) (w 0x13440b081e88497 0x1696153845c8aaf 0xb4a2e6c46b08a1 0x5843fe82c71216))) (q (q (w 0x34ac49a8abd18c2 0x150471683f311d6 0x15040c7855b0ffa 0x1fcc467880682c3) (w 0xb4e20a888a858f 0x1bca342cbe70eb9 0x379c4f846dd8532 0x1c260b0875d0ffa)) (q (w 0x34b23c0cd591415 0x1d74384829f031a 0x26945b5489782c2 0xa7c44b84fd075e) (w 0x6343c081610eba 0x5860b0875d0e12 0x99a384c1fd0c0d 0xcb433f4267864a))))) (q (q (q (q (w 0xc346d2830a8f03 0x3ac0668272912f 0x33625182ff1202 0x128e31c88850ef5) (w 0x14c45b3827f0a4d 0xfd42a284fd132e 0x13440f486350256 0x149c0ae865b0166)) (q (w 0xfd42a287fd0946 0x15b442a81e884ff 0x1ff426783dd07c2 0x134413f83f50a8a) (w 0x149c0a18aa30166 0x1f6a1f0c54507ea 0x167403e809112a2 0x10541f385a1088e))) (q (q (w 0xf2c1fd849f0792 0x354267891f08ba 0xf843dc87ed019e 0x222c293840d00ce) (w 0x9fc1fa85450ffa 0xf8632185a484ff 0x13642a78b3d152d 0x1fd43fd855109a6)) (q (w 0x172c229827f0052 0x1ff451f8cdc87f7 0x5242a0827f1ab2 0x1fe43f981610f36) (w 0x9430f43fb87f6 0x130c4fb8089087a 0x5843cd8149070a 0x1edc4038a1d0ff2)))) (q (q (q (w 0x143a012c7f30fea 0x1eb430b81e90a82 0x35642e587fd004a 0x15bc2d784ad0202) (w 0x9fc01483d30ffe 0x18b2012c3fb0796 0x1ee21c2c46d092a 0x339a1fdc15302ae)) (q (w 0x8b423e445d9952 0x1ac4143828304f6 0x11f2287c1e115c2 0x15be5f58c170472) (w 0x25da2cec57d18ad 0x32ba2d0c80d19c2 0x375c1d785af064a 0x22643b245a5853e))) (q (q (w 0x1ac42ce850e8c2f 0x8dc23e827a8a1f 0x9ee3588283050e 0x7a22d2c5a50c2d) (w 0x185e3fc877d09ba 0xd141a08d3d1ae9 0x1704283459d8b3a 0x1ab442e43bf877e)) (q (w 0x160c1bb837f0c6b 0x82c00046398b02 0x1f6e12a88508cb7 0x6ec19289310bd9) (w 0xeaa2f6c1b9036a 0xcb442ec8110c72 0xb5a442ca4510b2 0x1e2424b8cf108fe))))))) (q (q (q (q (q (q (w 0x21641d583250676 0x15f42c186bf148a 0x1e260dd88110c72 0x1e241d58143196d) (w 0x1f6a3c4c8110c72 0xeb414a80010416 0x1f6452288590b02 0x160c35f878911ca)) (q (w 0x6e40da81bb0afa 0x31ec52c83708fb7 0xddc1c787a702b2 0x23943ec86fd0fb6) (w 0x6e40dd81b50f12 0x160c35f8a450a82 0x106c68746fd8afa 0x43d3820b16d2))) (q (q (w 0xeac14a8377071e 0x15042c083c512ca 0x29143ec85ed10b2 0x1bf43fe888511ca) (w 0x6e40da81bb0afa 0xc042f6885c8dfb 0x40c58b830c8f13 0xddc1c787a702b2)) (q (w 0x1e2447287d90756 0x1bf43e083010bda 0x17b60da81bb0372 0xe3c3d3815900f5) (w 0x356c42885630756 0x16042bf88d50416 0x1c4c47287d90a82 0x17b43fe857d0b06)))) (q (q (q (w 0x1e260dc81b50376 0x1e263c488ad0001 0x12161e387d10909 0x50c2d689f70cb5) (w 0x16041e383c50a4e 0x15f42c18713090a 0x1bf42a08789064a 0x248a1e2c5ed0ffa)) (q (w 0x36740df8bf107a6 0x23546ad83ab064a 0x17b43fe857f0afa 0x1bf43e088110c72) (w 0xf140da81bb0372 0xf1440886391a16 0x204431c83ac878f 0x193c29e4485878a))) (q (q (w 0x2624579872b0846 0x21445f98a8515fe 0x2fc46c483350b62 0xeac54883250426) (w 0xa5400088d51ab6 0x23643ec82a7090a 0x204431c83c711ca 0x15f42f687fd078a)) (q (w 0x1f1c2c0857f0ae6 0x151c0dc81bb036a 0xf1e1928bf0878b 0x6ec46c89431255) (w 0xcb426d8b80890b 0x17b608a890c8a7b 0x15f446a86398146 0x193e1e2883f0afe))))) (q (q (q (q (w 0x193a32dc4370a9d 0x233c0008325106e 0x204447287d91bb2 0x6ec0da81b90a8a) (w 0x233c28b83c68c9f 0x1f641bf864f0ffa 0x6d40dc881111ca 0x27fc6c943c78376)) (q (w 0x1f1c2b985f302de 0xa741e2883f1042 0x18445c685e68c9f 0x2c44000864f10a2) (w 0x20fc2be8d4b1bb2 0x23943ec8811078a 0x193e0dd81b9036a 0x6d46ad83c70f82))) (q (q (w 0x8f21e3c1bb0372 0xf1c2be860f0372 0x20446cb8a90847b 0x6e40da88e50fb2) (w 0xacc2be860f0376 0x15f411e88d50ffa 0x8f61e388110afe 0x10dc192868f0aa1)) (q (w 0x6fc15981070616 0x184c46a85a70ffa 0x15fc2b985830afa 0x21641e388210f8e) (w 0x2bcc326852f04aa 0xdfc11e88511312 0x1f641e2883f1022 0x6ec0dc81b511ca)))) (q (q (q (w 0x23943ec837f1a16 0x20440dc81bb036a 0x23543278d5a820f 0x1f041538e090002) (w 0x15f435f848511b2 0x1f641bf857f0b06 0x6e40dd81b511ca 0x211ec1071022)) (q (w 0x84c30686111bb2 0x214446c82a71522 0x1f642be8107047a 0x6e40dd81b511ca) (w 0xa740b941079022 0x9bc50e8a7715ba 0x20fc41087c70ae6 0x29dc41f4173878a))) (q (q (w 0x5cc3ec423d878a 0x15f4105885111ca 0x6e40dd81b50b02 0x116c3844107820e) (w 0x15cc34c83810c42 0xf1441f88210f8e 0x44568c21052a 0xddc31a823d020e)) (q (w 0x160c08380011842 0x4fe09f81078b02 0x17620b9cda310e1 0x1fbc16841b592d6) (w 0x1a0c32281728373 0x41c1e441bb8cfe 0x8f608388808417 0x2342168c1070a05)))))) (q (q (q (q (q (w 0x41c4cb43c5820e 0xf2608389f4878f 0x4a21bc1071331 0x41c0084013820e) (w 0x36083800c8023 0x1402242c1070fc9 0x41c3d94501820e 0x12ee08384ba8a07)) (q (w 0x1e5a2b9c10716e5 0x41c630457d820e 0x16060838cfa8aff 0x34aa2c1c1071a2d) (w 0x41c39645a7820e 0x18d608387dc8c1b 0x8ba327c10710a9 0x41c449422f820e))) (q (q (w 0x1a660838e288d1f 0x332a37ec10719cd 0x41c5254709820e 0x1cb60838ca68e27) (w 0x230a262c1070989 0x41c09d4789820e 0x59608381648277 0x8fa3cbc10711e1)) (q (w 0x41c627423f820e 0x1ece08388ea8f4f 0x242a1f9c10707e5 0x41c25047c7820e) (w 0xb1608382c48943 0x24ea1cac1070729 0x41c22e47db820e 0x3145608472820f)))) (q (q (q (w 0xf4c51184b70912 0x61c0c1804d011a 0xeb424a8d94818b 0x117657989890756) (w 0x6dc1a0858302c5 0xc1e18383ae8b07 0x1f7640e81030251 0x41d983b11ac1)) (q (w 0x274c1aa8a3a8fcb 0x2c423fec32b1ada 0x20461bf88cf0742 0x1f72374c2470dd1) (w 0x20a440f8449148e 0xec42ef88790882 0x207641183b70766 0x21e440f8da90fb9))) (q (q (w 0x1f9440e83b30762 0x1f942a08c448fbb 0xedc1d885de903b 0x13042f880329043) (w 0xedc1d989eb1056 0x208c4108829104a 0x1f942a08c3b103a 0xecc1d888788067)) (q (w 0xce01983b3903e 0x18ca40fcd130d0d 0x209601983b5076e 0x20ae20a83c90a4d) (w 0x20fe1d78b2f030d 0x208641488211045 0x15044108c450fc9 0x20741d947e58766))))) (q (q (q (q (w 0x3b427e8128903b 0x6fc2d783230d12 0xa9c321859310fa 0x207441188250c5a) (w 0xcc1da83b70762 0x1f743fa87e50766 0x109c0ad81a08067 0x1832094c1df140a)) (q (w 0x3c21d8c58312ae 0xb12078c03301de 0xece03e8cc11756 0xfca1dac3931959) (w 0x127c35643b78a86 0x109e4ab800c87e7 0x429c80ed1c69 0x109c006881f03b6))) (q (q (w 0x2a8c48341db8da2 0x76c0aa81510286 0x1c841dc8393072e 0xa8462e41518286) (w 0x76e4f8876a82ab 0xee62c68a670c65 0x1bf216ac7ef05a9 0x8dc3f18c371756)) (q (w 0x6c4073449f8c22 0x35940268bb481cf 0xcc50b8a2f0622 0x1f763588c588a87) (w 0x1d944248be71019 0x77458185aa8fc7 0x1f962e186b1068a 0x1a423fac45f14c9)))) (q (q (q (w 0x1f7411b84f51bd2 0x196a27ac1b10d62 0x1fec010465b8066 0x24413a8199060e) (w 0xc1e14a8033183e 0x16dc2c683ed0cf9 0x109e2c184268b6f 0x214a2c1c1c70ad5)) (q (w 0x18921cac3950866 0xebc19286910b5e 0xa8440ec5470466 0x208635880e70516) (w 0x7b40c5802707b1 0x30dc162822b125e 0x282c03e81430ed6 0x40c0c38183018a))) (q (q (w 0x151c00180290d62 0x15140d884d1051a 0xd5c3e440278066 0x2cca0f6c199033e) (w 0xd5e35882c70452 0xc941eccb770d21 0x9c400880706ae 0xc01484d103da)) (q (w 0xc41085450a8e 0x134448e84d10a8e 0x356c0838b60804f 0x40c51780c500fa) (w 0xcc0f6828d0d62 0x2cd41a583d8820f 0xa40838801100e 0x1e5c2a285470006)))))))) (q (q (q (q (q (q (q (w 0x940624357851a 0x1edc3ff8b3509ea 0xf6601985450052 0xf642a281070051) (w 0xc146802706ae 0x35aa013c4d10a8e 0xc9406585e904ca 0x11dc0d6822d1012)) (q (w 0x170448982410d22 0x1484274820b04e6 0x46450284150a3a 0x1ac43d6845f11fa) (w 0x41e08f88328197 0x20343d18afb0ec9 0x1b3c45b81198a82 0x1d72132c5450192))) (q (q (w 0x1d7c0a48a170ef2 0x3241328cc508aa 0x2f6a132c1190a8a 0x64a1abcc410a6e) (w 0xa9c50b80ed11ee 0x2fcc0a489f30986 0x331422a8cc30ebe 0x53469d855087b3)) (q (w 0x1e943ce8795030a 0xd5c6ea85370a66 0x151406483d90a9e 0x99601982650232) (w 0x1ae40fc86c70075 0x53408080a1013e 0x27c4505842b017a 0x1e543aa8729010a)))) (q (q (q (w 0x1a4c08e87a50f3a 0x134c26c854f04ca 0x151406481190aa2 0x1d9c46d403b8066) (w 0x40407d80890eae 0x5244f984c313e2 0x2144ac409f8066 0x203c3af87bb057a)) (q (w 0xec29a8033013e 0x151406485510a9e 0xee08c84530232 0x21450584c31aad) (w 0xec2a280c91572 0x1d7c6a68754813f 0x32401d809f0ea6 0x5242c5409f8a8a))) (q (q (w 0x84c66084c28143 0x5241d683610516 0x1514014411986fa 0x8140b141f9987e) (w 0x1832102c345156e 0x41d985e30dce 0x996358807d0122 0x127a1abc0331569)) (q (w 0x28bc50b807d0286 0x342c08c5287b3 0x142c1a38cd48857 0x12d421e855089d3) (w 0xf4c59e854e89eb 0x1b9415e81d10896 0x23427a86c10d86 0x307c0c18187029a))))) (q (q (q (q (w 0x17060fa84f58066 0x85a30dc61b1ad9 0xcc3a142178066 0x1aee01986ba8e87) (w 0x1b02003c033000d 0xcc36146c18066 0x1de60198aae8d87 0x1ca2375c0330dd5)) (q (w 0xcc38547298066 0x1e5e01988f88e17 0x1b6a386c0330e19 0xcc35a46db8066) (w 0x1ae601986b88d6b 0x2aca3d6c033167d 0xcc51648218066 0x209601988d29047))) (q (q (w 0x88a414c0331741 0xcc4d642238066 0x21460198d0c9067 0x359a429c0331a6d) (w 0xcc6c948558066 0x21760198dea90b3 0x17fa43ec0331b85 0xcc59445ff8066)) (q (w 0x53e019814e9103 0x2522442c03312b1 0xcc3a448938066 0x8601980208e93) (w 0x3852273c03309cd 0xcc0e948998066 0x1d86019876083a7 0x2ea02dc03300b5)))) (q (q (q (w 0xcc3a040bb8066 0x230e01988c68e83 0xc0a15ec0330579 0xcc57243038066) (w 0x23460198c82918f 0x20a3f3c0330fcd 0xcc33d40838066 0x16f601985bc8cf7)) (q (w 0x5a22a5c0330a95 0xcc04041698066 0x2c601980b08103 0xb82303c0330c0d) (w 0xcc09a42e18066 0x1060198040826b 0x31209ec0330279 0x54444d40338066))) (q (q (w 0x1a041f0830c818b 0xf861a880c882a3 0x1f82469c5411c59 0x15044dd47e18a82) (w 0x23662a2891e91ab 0x39a2edc6110bb5 0x151432e40e78c22 0x236e6aa8c708cbb)) (q (w 0xeb20f1c61303c5 0x23960c281e783ce 0x1a163f98685100d 0x1e6c4038ac90ff1) (w 0x2054664886891d7 0x2122478c86b1002 0x1ca247cc54108a6 0x154459e84d909a6)))))) (q (q (q (q (q (w 0x46447c88fd8a9e 0x3242a0884910b6 0x287247cc3510a8a 0x15bc1614901976e) (w 0x289c4c381090e26 0x7843f2840317d2 0x15143588347122a 0xbac5f4490b8a16)) (q (w 0xbae1a3850b1216 0x25a247ccccf11f1 0x58c49981a100be 0x142e28583471152) (w 0xbac2a288f91075 0x1d82175c50b1036 0x1d04194850b8532 0x206c3eb885b04ae))) (q (q (w 0x40c0c3808d0112 0x23e62a2883b100e 0x20ec00080031715 0x244e0818a22921b) (w 0x22740df840f0369 0x323403e8089011a 0x21ac0c384b70ac6 0x244c01384fb065e)) (q (w 0x1f5c42d8865199e 0x201c0818a9d0d62 0x1a341208a70836b 0x178c1d987d90d32) (w 0x61c0a1807d1882 0x40c5b686b10306 0x201c48689011076 0x24040da8a811092)))) (q (q (q (w 0x151441d88f9121a 0x24020dac5411092 0x21242a281b505d6 0x114c5bc41b58a82) (w 0x6d40b98a1c8483 0x6d62a088490a8a 0x1112167c2cf0945 0x121c38142eb8e22)) (q (w 0x1f621d9c5450ada 0x167c5264699868a 0x192381c81b0a72 0xd3c359406592a6) (w 0xb2c29c87030b3e 0xd3e0d881b71036 0xd3c08689531119 0x15b4192899d1036))) (q (q (w 0x20fa1a7c81b0d0e 0x78413e88ed01da 0xd3c032856d0596 0x19640d8687064a) (w 0xeac1bb8a0d1169 0x302213ec81b064a 0xdbc5cc881f0286 0x9f40008611046e)) (q (w 0x196032881b0596 0x27940a1856915dd 0xddc16581b7072e 0x21b40da86b284fb) (w 0x1ccc0ee87d905fa 0xbdc34c41dd8596 0x84c70642f780ca 0x7ac0d983a5018a))))) (q (q (q (q (w 0x1ccc36881dd037e 0xd44000827d05ee 0x31405c88b4818b 0x2e464285388173) (w 0x406287210426 0x1a6c509889a8173 0x2e4165831f01da 0x1f64114855c818b)) (q (w 0xc940328341068a 0x2e41658351018a 0x2e659e82bc80cb 0xde470240c58f5a) (w 0x18941d783ad03fa 0xfac211891083bb 0x2de42a6804d003e 0x3dc25988c9142e))) (q (q (w 0x7f626880a483d7 0x9f614a80910041 0xf6c1af42f78002 0x2c94449434f8756) (w 0x158445843db87a6 0x173229cc4ef059a 0x157644a8a610c86 0xbb22cfc4111691)) (q (w 0xcd432880dd055a 0x1ae436d86d506f2 0x1af206ec1cf0dc6 0x1ac15242ad90ba) (w 0x29ea035c239051e 0x1ad435e428f809e 0x173667c85e685db 0xeb2328c45316b1)))) (q (q (q (w 0x32320b4c38f02d2 0xfdc5f04687837e 0xeb41d78a1d05c6 0x26604c8be88d33) (w 0x2ffa030c1e100c2 0xc82368c1830286 0x10842a74703988e 0x1a62210c44b0886)) (q (w 0x1c46312862304a6 0x1432399c2950041 0x1bfc3a0450d840a 0x1ae403946ff8566) (w 0x1f66054878480e7 0x1f5216fc2df0f61 0x694357481f8a0a 0x81c38946af834e))) (q (q (w 0x82a103c2870512 0x42389c5451326 0x2cda1cec39f073a 0xa04000486d8a8a) (w 0x22c6362870c911b 0xd1c34883fd0c79 0x2f121fec11110da 0xc9434884d1143a)) (q (w 0x7fc10485aa916b 0x1aec38c841283ff 0x104e04688288413 0x21aa0f5c1eb141d) (w 0x1c6632186450d52 0x2d345fa85890ac9 0x1c5c39a8881025a 0xc32096c1a90d8a))))))) (q (q (q (q (w 0x181c09682ab0cda 0x1f3438c867f03f6 0x139427584d1109e 0xddc26d88350a8a) (w 0x187433f412d849a 0xaac324865a8557 0x2a341d5812d0a9e 0xc0442787cd09ca)) (q (w 0x7c646412d8cea 0x1542ec42ab803a 0x19a4283405380a6 0xacc18845898d12) (w 0xd04087868c8c3b 0x151401480c9021f 0x1fe412b880c8cb7 0x19b622987848cd3))) (q (q (w 0x388c2068b390885 0x3302221c6b1126e 0x1084355828b1972 0x1ca41cf840908b2) (w 0x1eb2204c7870eea 0x60a22cc0fb095a 0x220422c8885027a 0x19b42a784430812)) (q (w 0x136426987770f0e 0x15143c18785176e 0x32bc10082068813 0x61c67e800100fa) (w 0x110e2a286b1183e 0x4dc3ee8aa50415 0x14346ac8442826f 0x134433384091a8a)))) (q (q (q (w 0x1e142a28bb71926 0x1c7c5ab8d448813 0x1e145db84091396 0x102626885451926) (w 0x7ba02fc05f1af9 0x104c3bc41ef927a 0xa4c2c58859029a 0x1e0c3bb878706fe)) (q (w 0x52c2e0450d8a8a 0xacc50b8d390622 0x1e1c286877d1ab2 0x14362a287830eee) (w 0x1f941a2865f02c5 0x29dc3c245c18a8a 0x199e11480008cbf 0x1dd422c869f0e11))) (q (w 0x197c29b88590a92 0x1e1c08785c11a8a 0x143467086930eee 0x324c3c184d90812) (w 0x17062a2878509a2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,123160269013145),(3,1805962143481282566),(6,98967590600839),(7,1121525515335147634),(8,98967590600843),(9,98967590600851),(10,5030616993865876554747850454548614),(12,8671010163816297185394),(16,450386354170511374),(18,8670807484237389152279),(19,616563661026814814204241649753),(20,14362787926),(21,9150643509288452178040),(22,842273745229897842),(23,1139540460647653546),(24,67101065103759409334935579),(25,513466988207816726),(26,74961887160650264221007992),(27,1103512208954679357),(28,5354774034573095824041765148688390),(29,1004404981955240080),(32,391857151938936849),(34,842266599142613106),(35,53199119357152700186869899),(37,9150593984534414106704),(41,58830448975883),(44,1121499123834839191),(45,1842002486446235662),(46,111611974123661),(47,76171514118675878886400134),(48,69823805015469485922312326),(50,1135009922716500082),(53,4827795378544846515791819202314379),(57,212942008510136900825406062598),(60,136351656837180),(61,999883788061073506),(64,1751932692922023953),(65,54978735783953),(67,213003),(71,7895909093815544905814),(76,1040432131384664214),(78,130845172359183),(79,122608030023824),(80,100609340956701),(81,9150621010532305518689),(82,53332220239894),(83,65288783350142316842197135),(84,123709487775768),(85,1058472919313989746),(86,950359589014364275),(87,616567892562534070508934848722),(88,215419098289335565845501460486),(89,118761685311602),(91,517967838720516115),(92,123314123386407214849384518),(93,30226392369542974757060618),(98,16617317571326751739989663048093851666),(100,14362820694),(101,41376988307058068420783018877662855282),(102,1103506163989913714),(105,122058341277843),(107,7718191139),(109,63475173277808086433841299),(110,11053721273032683642795678513014332971750082560006),(111,10183021592041931055122),(115,8671005642625155195053),(120,1841990940970115082),(126,391845606865551379),(131,8486511197880870289497),(133,968367938397724810),(135,1121515067021910197),(140,14965760029),(141,1035946121862733938),(143,8486511163792654278743),(144,2515288693821595278891962281033762),(145,139101845553323),(146,1058470169796796589),(147,1058442681200550027),(148,8670987630975894544551),(149,124259243802738),(150,579392512634829883031310237751),(151,91816201085015),(152,792729752825872427),(153,8120623151),(154,2028481147634191950828891317288966),(155,5132066194896056859745973108596905),(156,7859263322892843270280),(157,9335110970919087186035),(158,247617327739687939308513353743),(159,15100747921),(162,1121523314097250473),(163,7181131823),(167,34456525915544701768908806),(168,63473070155292609173970966),(170,6457139642003507781767),(175,999914578480693394),(176,123707273224246),(177,1121499123901980838),(178,6899906538517992513686),(180,4612136431718720839706),(182,1425423),(183,123617277223554399500304418),(185,9298276029016866521177),(186,5792971277609987088524),(192,1139547610359202005),(196,67404108485591896326234134),(201,100065222246415),(203,1425467),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,92918531571846),(214,95117554827398),(215,99515601338502),(218,16913260668),(220,1139512972521398418),(221,623996741465752947428298653752),(222,194621209362531),(225,1040432130579177622),(226,544992186337779753),(227,15906463915),(229,8120967215),(231,10846928735012546469894),(232,10847144907794660253702),(233,2170465433734650055646644197867538),(237,126453501706266),(238,36271538084557468557770786),(241,1117019716348928135),(243,265738769448263694),(244,123157516845110),(245,30226724555080628676345881),(246,15435751459),(247,9187451429043353919642),(252,1035950522056359959),(254,119303521886230),(255,1071983718196191401),(257,1135030263882711087),(258,1121515067021910185),(259,8781483443984602022030),(260,32039338462675541940060166),(261,14228750536),(262,12470512452018630737938),(263,8264979100321725612059),(264,74055451167457061612265626),(267,264949393471234821048244518918),(269,76171514150199426742018163),(271,9335029882482200567862),(272,8191178623677325320289),(273,17531121683048928624328710),(274,10994736874783114616842),(275,10994736881380184383498),(277,70730388533078430749868174),(279,9334894775043940892811),(280,123705259122711),(281,15033565265),(285,824258247879999602),(286,119311240405195),(287,123707608793245),(288,6510272537),(293,76169041795563252294844470),(295,70730425021178831641632782),(298,563016481593188412),(299,32439351566358),(300,4697759758),(301,1139534413333717165),(305,75264413894063489994137742),(306,67404514350056842053427215),(307,1062951228496232588),(310,8120508433),(311,68726658179120),(312,4543695556892443121413238981492870),(313,124258908258418),(315,3154403342),(317,571995703660337936026660290675),(318,6711271458),(319,118209714733110),(326,1121515066619011186),(327,262473513392659557448776220687),(328,468430991934283823),(329,1121515062860415035),(331,8228090126223186968715),(340,9150639005135713271863),(341,517972787932028935),(342,247604632505755320172889169930),(348,11289668611578937106450),(349,11289920813158069854226),(350,15052993577442018517068),(352,828762948898177171),(353,100617462112370),(354,8228058602125911007374),(355,1135009372893020214),(357,102816619585650),(358,100617327632498),(359,1017931725500735602),(360,119311441690777),(361,129207046348914),(362,1139510773296545907),(363,837768498751094899),(364,134704335314994),(367,1135043456009134108),(368,2028389531003566467373077434023942),(370,1013428126947156118),(372,117659958435863),(373,8191322725116271001614),(374,247603725516224686323537100806),(375,1139547609016713330),(376,115461405974642),(377,76473745605120128143786153),(379,11677761570),(380,534854175943384603354314457224),(381,6912925713),(385,224307083640913),(387,1490991),(395,851282596570955932),(397,824256599686324359),(407,1135036313881764015),(422,136351858475181),(423,6752256010983238492186),(427,247614305093047990154204168202),(428,8228076619823022727334),(429,960671695807917995166426939415),(430,79724190720046),(433,8523400165387843002538),(438,6899906504977182818329),(448,7248412719),(449,563013732276854829),(450,517967839459205205),(456,8486340009964115378234),(458,9150643533480057020530),(462,1139514620849135755),(464,2332739577933629964770504813715502),(465,828762946549137542),(472,9187320822454533054599),(473,70730536237639808068935794),(474,842272646657949843),(475,123709487816849),(476,534855082268629758326092873778),(477,15101264080),(479,9298280536464919437427),(480,999917328266371207),(482,15100805274),(483,123709622509772),(484,118211661627592),(491,1117019166458249233),(492,1058448728514027575),(493,284757342085487236225473667087),(495,126458267099283),(496,14362001467),(497,6979715089),(498,128652524994609),(504,8486502191785355919569),(505,1139540462661181628),(506,14430134386),(509,819741454247182390),(510,616559429491316288716578898035),(512,1135044009322422387),(513,1121523313090437255),(514,122601989398551),(516,8265145731309988683800),(517,14315218391733132083217),(521,1842004685469474831),(523,122059549532299),(528,6510190606),(531,1121499123834781831),(533,76471457997162163891142791),(536,136905640812658),(537,139104664068210),(538,435806883542358030672054009992),(539,136904298930380),(540,8707786551774589755480),(541,134155586650226),(545,67708073957016960104079382),(552,134155586912370),(556,15089837520495373991959),(558,37783359595004040105656354),(559,129208120270962),(561,788223404419432504),(563,297138254189013385769539436578),(564,66526963794007),(568,1522263958689046546),(569,1522279351851835410),(571,842271545871089778),(572,14295916658),(574,15705333875),(576,134705409581170),(577,14161174642),(578,1139547610761756872),(579,124808731189362),(585,136351656902713),(587,15101214874),(589,139104933027954),(590,79724190687278),(591,1058448728514576526),(592,76473192180265072360398993),(593,1017931725769457778),(604,1425434),(605,1139547609486778482),(606,8389599285),(607,1121523315976364201),(608,139104932954226),(609,3959660558),(610,6899915544067912818842),(613,968382781602865235),(625,134704335839346),(627,15052993577442018426905),(628,9187577549624263778454),(631,124257096065138),(632,2535598340524258100388636762972194),(634,2028481147029101878752365689094162),(635,47832715681821),(636,9335020892325443477618),(637,15436898419),(640,136903762043084),(641,1139547610627539144),(643,9298280537014675341427),(644,1017928977057505394),(645,2028387053914340698050215712735238),(646,41376744880983161631269155369004785688),(647,4685788804385340815992760294506611),(650,100065222246422),(651,8120664119),(653,111608819703906),(657,122060086132850),(662,122059884806219),(664,9298276030116244635762),(668,6752183951743557361734),(669,1121511768218574962),(670,66526963753015),(673,34457595853724774448676870),(677,309521583849215497080444092450),(681,69823804974938738677637293),(683,119309226369078),(686,8338473319550704877655),(687,139103926132850),(690,194620672491619),(691,1121520016703463538),(692,1515580),(693,1139547061006008435),(694,15705358563),(695,39549218641110924383041240562295423091),(696,16040878255),(697,136903761952921),(702,98968060395688),(703,123709286916241),(704,842273747646120104),(705,9335169510566478045299),(708,9298280537014675087475),(709,100609340956698),(717,139104060350578),(718,75264413961638925955424428),(719,58830449238027),(720,1008923976758657082),(721,1515567),(722,8265105198914684526679),(723,1013431972486389905),(724,12281405469),(726,8634076143275319328883),(731,544999333499256905),(732,828762947287474310),(733,999916779249156211),(734,247605841136409011925196939270),(735,13282196222757367775272),(736,67708073970518410654326808),(738,1121515066753458290),(739,128108541313192),(740,74961924229805188339589286),(742,8781708636060934045864),(743,123154966773782),(744,1139547061006049395),(745,58830449418317),(749,1058442131310518414),(751,66527366496326),(752,6936818045462168944774),(753,8781492448434943303822),(755,8781708649256550039720),(757,1116992773615460380),(758,7932937721842857205875),(759,8375646064413279936594),(767,37480722275694266527842348),(770,1425430),(771,309515236545922659105659748386),(772,8744810645413869043827),(773,130307833036972),(774,98967590625448),(778,9298122869241979609168),(779,1008906382290378806),(781,32439351566361),(782,517946396431925270),(787,623996741539576004203577925746),(788,71031291772857638706036870),(794,828762948831117480),(795,1121520016837656691),(796,5030607101227001466399133969309793),(797,124259243827314),(798,6863013045421294633075),(799,9335174021861613166706),(800,76171514150217021142925427),(807,8671005666267272642674),(808,122059884339214),(809,13724918087124272185396),(810,1121520564580032626),(811,112434676557185976996626482),(812,6899902034917157068915),(813,1121518917258747990),(814,75263971167721363864731762),(815,123155503611928),(816,6936818041062712983666),(817,1139547610090455154),(819,102815948431406),(820,8264979114614571073558),(823,76473708729631534216478835),(824,1139514620849135674),(825,1135043461982617780),(827,824242854582894678),(828,117660227412065),(829,2535600817008504383525471132262434),(834,1135009372893741110),(835,752164366870962246),(839,6936818041063652671602),(842,32989308600349),(843,112434676557185976996888658),(844,36271648864114845774348322),(845,56524071293057989585592434),(848,1116994974383554617),(855,76171477031510404481728626),(858,1751918947952836614),(859,134698563895356),(860,1769933346462318598),(861,1787947744971800582),(862,14315123789751604543522),(863,134155586953330),(864,1823976541990764550),(865,1841990940500246534),(866,15089887040847405711394),(868,7248355399),(871,1117015315617906808),(872,102816283992086),(873,819734303528910902),(874,14499591230488700059682),(875,14647165183078376472610),(876,14794739135668052885538),(877,1769969634775760968),(878,282280554095039643588457988114),(879,8228094636420488282251),(880,10884029392041627942946),(883,8781474434036165386382),(884,2150183024433192946639856491315210),(885,2515318404382648894073937710415944),(888,1515697),(889,282280554095039643588122443794),(891,8670811983992216232071),(892,3350835),(894,8781460923237484789902),(895,589294219006769488799532761103),(896,1035908187906162790),(897,100617462005910),(898,3219787),(899,9003029023752843591794),(900,842273747042107549),(901,1824012830304206920),(902,1837523629186318408),(903,1008906379337728054),(904,36271538161123060403798050),(905,968390482211733654),(906,75264118773201901591347400),(910,3187027),(911,139104932790453),(912,846779546565165170),(916,37480390175749196260900892),(918,98967590600871),(919,1116972981198831736),(920,136355885244595),(921,54978735783950),(924,1058448728715903022),(925,122105197404644304371384354),(928,450392402021449762),(929,14942407690241203429452),(931,120897157294488381219569714),(932,37481165033586331208130648),(934,6863017558368448749683),(935,563016481660305512),(936,76473708729631534216519795),(940,66526292623385),(941,70726772624412777812230184),(944,2028387053914156230609478617219078),(945,1139547610493157490),(948,1121511768487010418),(951,8338874179505261527154),(956,1842020078632157194),(957,14429667442),(960,66528238960695),(964,9335156006915696492659),(967,1121520564311597170),(971,1747451636638908488),(972,139104932561010),(975,1139547609419415666),(976,1139534962821079154),(979,1121523865665241272),(982,15089796978749791723538),(985,1121520017172832401),(986,1139541563380875469),(988,819735405792378934),(990,837749804301860922),(992,963869287847886934),(994,1008886590141939808),(995,1058472920589369458),(997,3959881757),(999,1058472919582457970),(1000,116010826260627),(1002,1139547609419391129),(1004,118207701319704),(1005,810745251450986635),(1007,1121530462131069129),(1008,123709018054809),(1009,1135030263883104352),(1010,9187519002831188582569),(1011,15052993577441884241949),(1012,1121530463204868153),(1013,1121523865060548665),(1014,122058341245042),(1015,16980025523),(1016,2312442299146564760276648040136722),(1018,75264413979662672394002546),(1019,1058470170803527855),(1022,47832715681817),(1025,6936818044912748806259),(1028,8670987650767506497709),(1029,8265105217604838694970),(1032,37783175091530654948974638),(1035,139100838862962),(1038,1121515064135524400),(1039,1139547609352282265),(1040,36272091640008665385730100),(1041,34760528487582810942046242),(1042,30226687684108831536250908),(1043,9298194907592080949304),(1044,1842004685469474822),(1045,8670969631971890233498),(1048,8634112177563386011744),(1049,299613227610234533879222730786),(1051,623997043918442713819720876147),(1055,1071952929722138646),(1058,4665503919203952728194609931534451),(1062,37480390175748646505087004),(1064,1841990941238583302),(1065,2535600817008836415911597307133986),(1066,16616587303057544092882480982233595910),(1068,15053106169082507141192),(1070,1751930493898776586),(1072,1013428127148540018),(1075,9335174024060434964594),(1078,972895730301067417),(1079,1067475171840467059),(1081,7785363769252576936051),(1082,13429788191944845393964),(1083,8781690634851731644487),(1084,6510166086),(1085,139104932552885),(1086,1751932692922064902),(1087,6980165667),(1088,15052993577442286829597),(1089,76171477238698530349047922),(1091,1117019166458323040),(1092,9150621011629736509537),(1093,14430060658),(1094,792727004046802990),(1095,842270992692084761),(1096,458769),(1097,2139975450332613459983),(1098,66528238952536),(1099,88859811129698100147765288),(1100,20771215915284224475404729802054287366),(1101,842273747041992818),(1102,2332724718724998253256490438705158),(1103,70730351765679526212878451),(1104,8634089654074201440371),(1105,1058448728514674830),(1106,1139547610090717298),(1107,463901001410535466),(1108,828762948495417479),(1109,1103481976277581939),(1110,458799),(1111,101167351095319),(1112,247613398103517349159771635746),(1113,297137347494716228791800496162),(1114,9187523506980638867513),(1115,66526963753040),(1116,9150593984536695668794),(1117,842273745968218226),(1118,999883785577881622),(1119,6899902032168378056819),(1120,66524144877606),(1121,297135835857889432578000748568),(1122,70730646958599258543751206),(1123,4206249493862954754077),(1125,837768498281513018),(1126,1121514514984001650),(1127,8389091384),(1128,1837537374155579480),(1129,123709554925713),(1130,15101141152),(1131,1499183),(1132,118761685434482),(1133,71939720181063231424790663),(1134,75264155639667351533183090),(1135,6510272526),(1136,9334894774494520754291),(1137,1121520566325100658),(1138,32438814629902),(1139,139104932438130),(1140,8781442908839042203787),(1141,9298167919532172771382),(1142,1040432131183337622),(1143,9150593984536427307062),(1144,9298276034512546087018),(1145,1117015865104793657),(1146,614054529363309102598229131288),(1147,1121496924475826326),(1149,129207113539698),(1150,37480390193765244306243612),(1151,139100368904306),(1153,1058464120469282930),(1154,118761685704851),(1155,824241204979908742),(1156,14430150810),(1157,9187519002829107961998),(1159,6863013050369298194547),(1160,2028471242300489109506482273075206),(1162,1040432130981970062),(1163,138550948626493),(1164,8389001245),(1165,1035930179346415677),(1166,139104932790386),(1168,8389460045),(1169,66527366266918),(1170,9335174021861344510066),(1171,118207097659506),(1172,9298276029012705771609),(1174,122060220350578),(1175,1035930179346415643),(1177,842274297670213779),(1180,481918149437284378),(1182,102816753819802),(1183,9150625516330419536014),(1184,517973337956999210),(1186,544998784011919398),(1187,1117021357562339383),(1189,1139547610358931637),(1190,828762946816860199),(1191,563016481592983602),(1194,75263602025642968384438417),(1197,463901001343385614),(1198,563016481593065532),(1199,463924642386993199),(1200,579425458483194323611368767535),(1201,53332220223571),(1202,8120623152),(1203,66527366414392),(1204,102816284008587),(1206,16980541617),(1207,16979501117),(1208,16980082805),(1209,122059885076627),(1210,1071960626908471438),(1211,123157785280570),(1213,517972787932512298),(1214,16980082797),(1215,6510166030),(1216,130304208887976),(1217,136349106503695),(1218,139104932765884),(1219,8523400165938068603033),(1220,68726658138172),(1221,8486502191235264069775),(1222,8486502191235264069766),(1223,123159866425398),(1225,999917328870744214),(1229,3959816237),(1231,1941521),(1232,139100771729565),(1235,1121530463070650568),(1243,101167352037399),(1246,16980475965),(1249,8121000024),(1253,136905573990569),(1254,8781492447334156582958),(1256,851278746333962378),(1259,124807925784691),(1260,100617461899411),(1261,14429937811),(1262,563016481593032760),(1264,128657760338124),(1268,34760565358550211042435099),(1269,68726658187338),(1271,134702725243050),(1272,213009),(1273,3959660566),(1275,385050),(1276,134702725243034),(1277,10402324505),(1279,59380540907593),(1280,68726725247035),(1281,7248609377),(1282,129207784300683),(1283,1040428282691068039),(1284,100616656593031),(1285,180241),(1287,48384350666807),(1288,134698295418968),(1289,1269782),(1291,5838921754),(1292,10402586679),(1294,794712),(1295,129207516152013),(1296,1171478),(1297,56630755123222),(1299,1040432681274704047),(1300,15101198496),(1301,139104060022941),(1303,5838921742),(1304,5838921745),(1305,8486502191785355919560),(1306,14026637416),(1307,999917878962176135),(1308,1121530462130856089),(1309,47832514355250),(1312,128104312660038),(1313,7248551984),(1315,136904298914000),(1316,1135043461982658740),(1319,14899822619),(1321,13623754822),(1322,1067476821644869837),(1323,11677286438),(1325,14899429451),(1326,128657760338059),(1328,56630755123282),(1329,1071953480082612263),(1335,15772475614),(1337,8781695141208057888968),(1338,247605539200129040543652315146),(1339,794716),(1341,262473513392659557448776220682),(1342,8389402653),(1344,1777761),(1346,1842027226665984034),(1347,56631359103050),(1348,139096341807160),(1351,999917878961111057),(1352,68723436568618),(1353,828762948696744074),(1356,122059549261963),(1357,56630687907854),(1358,53332153016342),(1359,3959832605),(1360,5111635216467800335646038409986182),(1361,1237018),(1364,139103992914077),(1365,139104597393617),(1366,139104597393612),(1368,15089999657227509891106),(1373,9334831710354567012497),(1375,1450040),(1377,8486502173637977514081),(1379,9150620990736599302200),(1380,68725986951197),(1381,544999332492271641),(1382,1121523865061097589),(1384,75264635322574957228515506),(1385,1450044),(1390,68726658236513),(1395,134697892724818),(1396,58830449516621),(1400,116004383023126),(1401,68727262240828),(1402,6510313549),(1404,8781042023043344769039),(1407,68726658236496),(1408,15101264032),(1410,534855084556336815274632355976),(1412,837755302261776400),(1413,1139547610627612876),(1416,8389091376),(1422,3691102215),(1424,68725986951245),(1425,563016481593188444),(1426,63227757641747),(1427,68727262240860),(1429,9187550532427432255689),(1433,1071959527396819000),(1434,819754099772031030),(1436,1071985915743019023),(1437,1058457524204880006),(1438,6241755206),(1440,12470512452569527910470),(1445,8781496958631842013357),(1446,12470521474612927840340),(1447,9298230999063343480966),(1448,100617260548156),(1449,1486246156517867590),(1451,16980541613),(1453,3691200537),(1454,1071983720075436198),(1455,100616656707630),(1456,1121523865060974745),(1459,130307027779789),(1462,1121523315305160857),(1464,8781695141208057913558),(1466,111056580698134),(1470,6979977263),(1471,1139547609419407541),(1472,66526963761208),(1478,111607343226967),(1481,9150621011631749890144),(1482,1116994972370288697),(1483,9866182799),(1484,1058448728716075162),(1486,1008889885857603610),(1490,14315123789751940145186),(1491,3959857177),(1492,9298163401634934923350),(1493,102816485294234),(1496,139100771664029),(1499,9298122867041077305433),(1501,128656887865482),(1502,954879131560116373),(1505,103366643761299),(1508,999914579554394259),(1510,76170960747899201392476234),(1512,9150638968851158327395),(1513,8597218688323166732438),(1516,136354475212888),(1523,8389091345),(1524,1040432681274695830),(1530,517946396499173414),(1531,3691372569),(1532,1121530463070388391),(1534,824256600088977543),(1535,102816283992218),(1536,119305132630072),(1537,563016481593163832),(1538,806213060897169490),(1545,139104597401805),(1546,15089887043596923052066),(1547,8781690634858845749382),(1548,1071985919098724522),(1549,56630687957006),(1551,385046),(1552,491567),(1553,68723436609561),(1554,1058442131310518411),(1557,69521425950599285541626006),(1558,1171482),(1560,1004398935513636999),(1562,1139539913509036205),(1563,8781492448434943377550),(1565,15772401839),(1566,824258249356419210),(1567,1035927976699158551),(1568,138548129792015),(1569,16040943662),(1570,15503966383),(1573,968374537145409671),(1574,8301872591221211742263),(1576,8634112154473641828406),(1577,1139513522210095274),(1583,788223404620783751),(1590,129207515717771),(1591,1067475718978773158),(1592,71939720181063231424790694),(1594,66527702081584),(1595,702645112874147868),(1596,262473514905463728072156577862),(1598,32040223987483365243158598),(1599,1035927975759634514),(1600,1135033560404377661),(1604,616563963369134864528970277043),(1605,2150183024130998385228195511517224),(1606,517972787932479526),(1607,8120967255),(1608,1117015863091470423),(1609,1117015867252736089),(1611,435807790716356108556700885127),(1612,1121515066753458342),(1613,8597218688323234226386),(1615,1071953480082833547),(1624,544998784011919447),(1629,1008925627905581208),(1632,122607359049743),(1636,68727597391927),(1638,4612231017211399774237),(1639,1135033558256771143),(1640,9187577528183787217063),(1641,1121514516997619865),(1643,1135043460975263849),(1644,14462490573459618586630),(1647,1121523862846480534),(1648,7896044216647773003834),(1650,1117021365884239977),(1652,1116991675178483832),(1653,9187442420744721891414),(1654,15101149338),(1655,100065222516762),(1656,968375087236792473),(1657,1949911),(1658,7895909108658951888924),(1660,124806650757288),(1662,128108071297046),(1664,247606446115881703097323814922),(1665,9150404784419448447030),(1666,66528238952504),(1669,1425468),(1671,122059348205725),(1672,15772401710),(1678,101167351849095),(1679,56631425966121),(1680,8781474434036232544391),(1682,842274297670353043),(1684,2028374673607142817089751238328326),(1687,8634112156672665083962),(1688,3948067134974747607087),(1689,71939609680763665520074886),(1690,8781492448984833540251),(1692,517946396499173398),(1695,136351656902716),(1696,1135035763991093344),(1697,122608969900166),(1698,810742502202212376),(1699,68726658179101),(1700,824254950418882710),(1701,68725987049531),(1705,1008905284121591904),(1707,963872585039691799),(1708,117659959230487),(1709,1035926881885814886),(1710,463901001410535438),(1712,4966629423),(1713,563013182521401386),(1714,47832514355238),(1717,138550948626488),(1718,4026982425),(1720,90068884541281916531621932),(1723,139100838797483),(1724,136904298438809),(1726,842273747645841542),(1727,9150688561780017922200),(1728,8744797145060078903469),(1729,9150625516330956480680),(1732,1062978719843737770),(1734,8486466146491702640742),(1740,8120967241),(1741,1040432681274515591),(1742,6863017558368784269427),(1750,9298212923639857995875),(1752,1040455773166362759),(1754,2069053383298060412922936460328966),(1755,842269349062525062),(1760,563016480385105980),(1763,15772426415),(1764,270248417060904986),(1768,68726658187306),(1769,491537),(1771,851985),(1772,8389091375),(1774,74961665921321318558793817),(1775,792729753094307879),(1777,7896026202246511779890),(1778,9150593984536695742522),(1788,64986515114354248252702858),(1794,2434141716387387666637115038695458),(1795,15503646780),(1796,481918149437308975),(1798,3154460710),(1799,168799994745461830155495944966730982686754),(1800,4026990639),(1806,15052975560844150145052),(1809,139103992946861),(1810,8781492448434943303819),(1811,6899911046515867697290),(1813,1139513521673158810),(1814,1013431976445845649),(1815,75264635318068610969821394),(1816,9187482952041386860713),(1817,7181254691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2483903 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1854428844b0e19 0x110c6a2466d99ea 0x461b866d03de 0x307c0a1807d011a) (w 0x1df46ac8a17145e 0x1ac42868ce10b82 0x1ddc3c38c9309a2 0x1e0c3c284d909a6)) (q (w 0x7be20486930a8a 0xd5c22c871d0419 0x14cc42c85490f2e 0x162c0a6814b0526) (w 0x1ddc3c384d106fe 0x1e0c3c284d909a6 0x151464981ef0812 0x2bd4386420d8efe))) (q (q (w 0x61c046882910b2 0x1dfc1068d590306 0x136426987770f0e 0x151420487830f0a) (w 0x5640b48cf4841b 0xb2c2a28bff0286 0xd5c1028d4486af 0x1ddc3c384d10b8a)) (q (w 0x151464984090f0a 0x1a321abc20d03de 0x1da4218851f127a 0xe5c34786048a1b) (w 0x14dc32f45c182b2 0x14346a285c119ea 0x8341ab8d5909a2 0x10242a28c9303de)))) (q (q (q (w 0x356428684430f0a 0x324c268820d06ae 0x8ba0f7c1ef0a8a 0x2d2c000420d82ba) (w 0x1aac2f8825f0702 0x1ac45db839908a6 0x324102865b0f82 0x324c0f784dd0052)) (q (w 0x6b2117c4d10a8a 0x17c5ff815b02ba 0x27dc077889880bf 0x8a40008c1f0122) (w 0x29dc5d485490e12 0x8bc349805f002e 0x20bc32d82050f82 0x13b401480c90f7e))) (q (q (w 0x151464984d109ba 0x35dc660405f83de 0x2dfc6a982c5073e 0xf4c08340ef80fa) (w 0xa2c1928b3d144e 0x6d458888cf0526 0x173c361870d01de 0x5340a5808d0002)) (q (w 0x60c0c38c1f0f46 0x324c268880d0232 0x135c270883d0f86 0x151441681ef01ea) (w 0x16940a1826481df 0x7bc07a8183030e 0x324c41680ef021e 0x41e02f84d10a8a))))) (q (q (q (q (w 0x1514416832b111d 0x1bfc0c3410f8ff2 0x1f0c358880d040b 0x151441680f7107a) (w 0xc34153810e845f 0x1514195882d01ee 0x41c3fc822f0ff2 0x110a07bc05f03de)) (q (w 0x20b407b81b301ea 0x3de0f7854500be 0x20b2077c05f01dd 0x41e40685450ffa) (w 0x1fe42e2844301dd 0x3dc64984d1020e 0x17c41681ef01ea 0x1f44e640ef8a8a))) (q (q (w 0x60c0c38c1f0286 0x3d46a981078d62 0x143402f882d03de 0x151464980f701de) (w 0x1ac43fa410f89a2 0x1434221810e845f 0x324c26880f501de 0x17c41680f703de)) (q (w 0x27e4346405f8a8a 0x150402f40ef927a 0x2774544883a80bf 0x3de2a288390676) (w 0x6d2087c0a5108d 0x43c19d89dd1512 0x3de02f80f701ea 0x218a087c33b06d9)))) (q (q (q (w 0x17c50e41ef8066 0x93404685bc858b 0xeac0c3818303f6 0x203419d8683075e) (w 0x3dc02f80f5021e 0x1514416883d0f86 0x542087c2c5108e 0x124c5c0415195e2)) (q (w 0x7ee087880500be 0x7aa126c33102a1 0x7ec12688570fa6 0x356401480f700be) (w 0x211a0f5c10f0a8a 0x35640f587f9049a 0x43c01480f700be 0x1e1207bc5410a8a))) (q (q (w 0x3dc2a0810f858a 0x1504162882c81ef 0x38401c41eb8a8a 0x2e9c36686c7066e) (w 0x2ec50583cd0232 0x20f440680070d72 0x11bc23680a50f86 0x61c00f804d0966)) (q (w 0x7ac07a84b50306 0x11f4030403980be 0x99424f8841084e 0x173c0008a23020e) (w 0x2940a1807d0122 0x150401c8183030e 0x7ac07a80f700be 0x1fe419580ba8073)))))) (q (q (q (q (q (w 0x29402687c3107a 0x150407a8183030e 0xe602f81eb0072 0x2d5c45d8427022d) (w 0x126c177851f0906 0xa406482cb01ee 0x1a6c52b40618a8a 0x6fc08b8d250426)) (q (w 0x33ac2138163063e 0xa406482cb01ee 0x56404740bb8a8a 0x18403280bb17fe) (w 0xb2c02f8541105a 0xe42a280290192 0x1e3c1618ad080c3 0x1ac42ce86350862))) (q (q (w 0x101c10540658a8a 0xd0465d868b08f2 0x356c2e284310a76 0x150407b854500ca) (w 0x23e644820a80cb 0x381a05dc24100c1 0x150405d880d06fe 0x11e447140bb836a)) (q (w 0x17c511806481c3 0x294420406581ea 0x1943f281179446 0x150407b805f0a8a) (w 0x19601c806101ea 0x17c08b88e70175 0x18407a854101ee 0x1b4205dc0650072)))) (q (q (q (w 0xe403280bb0596 0x19a2032c06101ea 0x3d405287f90656 0x2943b48d528177) (w 0x17c0f5c4b308d6 0x150a0fdc54101ee 0x7c2d587f9037e 0x170c25a83cb014a)) (q (w 0x17c3588187022e 0x2dc4117401f81ee 0x151435885c308be 0xe400f81fa81ef) (w 0x150405d835101ea 0x7e02f806100ca 0x2ec00f80f5020d 0x17c03080650a82))) (q (q (w 0x20fc0df830e803f 0x58c0ea86348073 0x9cc04780ca80bf 0x105428e87c711c6) (w 0x1ac407b845f0bce 0x1963038d6c80c3 0x1e5a047ca4119bd 0x14bc2278b410e3a)) (q (w 0x2ee2a68551167a 0x2a6a00fc01f021d 0x2274044818500aa 0x40459e844f14c2) (w 0xf4c511854d0aa2 0x7e2a0801e8197 0xc9414b89330745 0x1ac40c3883f00fa))))) (q (q (q (q (w 0x1b7c6be40f7803e 0xc941bb8d9b063a 0x9ec14583af075a 0x151401480c903c2) (w 0x4242b7410f803e 0xc9448a8d9b17d2 0x1ac40c3883f00fa 0x7ee0f0801f0a8a)) (q (w 0x12ac0e185ef1b05 0x7c00181fb01da 0x35941da85ea845f 0x76439681a1027a) (w 0x24fc0f18a77037e 0xf6461b865908fa 0x215c3e986ff1bca 0x1f408186b109b6))) (q (q (w 0x23bc50b8143145e 0xc2a2810f045e 0x2be41d74241803e 0x93651786b111e6) (w 0x43c11788ef0482 0x8be00f80030a8a 0x2fa404c86f10a1d 0x15140fd80ed0386)) (q (w 0x7a204cc01f0006 0x26405281c38206 0x90612687f883f7 0x43c117809903f6) (w 0x2ce2087c01f0006 0x1ac43ea86fd1c46 0x1e5a0fdc07d003e 0x1edc3f9887d1242)))) (q (q (q (w 0x62c0bb422f8ff6 0xa2c15283ad122e 0xad453e80b0849b 0x6fc188819d0566) (w 0xbfc117824d050e 0xd242d7868d05fa 0x7c35886fd0b12 0x23403e81830286)) (q (w 0x6d42a28029030e 0x2ce4145881c8163 0x1ac40fd80b10bb6 0x7c5b6818700fa) (w 0x74436086e483f7 0x46455d879a83a3 0x61c00f87f30326 0xbb2126c1830286))) (q (q (w 0x67415982b5101e 0x359418883270652 0x90c11581bf049a 0x7c35887d50dfa) (w 0x2340c1804d00fa 0x9362a28029030e 0xc441598add1029 0x8ac2d781bf045e)) (q (w 0x6d41df80b114e6 0x7c5b686b1049a 0x7ec23e807d0306 0x2c62a28187011a) (w 0x7ee0778c370df9 0x61c0a1807d0162 0x7c5b686b10306 0x114c0628a768163))))))) (q (q (q (q (q (q (w 0x40c07d87fb0f6e 0x134c26c80b1095a 0x2c626885450052 0x20342f180ef1aa5) (w 0x1f437f81430eca 0x40c5178a171416 0x2c43e1883d0ff2 0x26401480030d62)) (q (w 0x43c2688b6d0a8a 0x1ac40fd40b1803e 0x203420e8573018b 0xf3437f8145113a) (w 0x20f43fc83cb07aa 0x50c03e804d0f86 0x61c05284b50966 0x7c00186b10306))) (q (q (w 0x151404c8029021e 0x26401481c30162 0xe8204cc0b10a8a 0x3be69c80b1874e) (w 0x1514064867702c9 0xd0c465410f803e 0xa20e1c01f1b3a 0x70a087c545021e)) (q (w 0x228a0e1c8cb03aa 0x4a40b28d21012e 0x1ac461e81c3046e 0x1d7a04bca05003e) (w 0x22fa0e1c7f31462 0x1fdc290849f172e 0x25c27d81c3046e 0x25e27d8a05021e)))) (q (q (q (w 0xc04b81251171 0x25e2a284fb003e 0x22dc43189831835 0x264119809707c2) (w 0xbec3b240978a8a 0x25c41688410387 0x32a04bc0990a8a 0x2064405880f0f76)) (q (w 0x40c30e41fb9026 0x8be0fd80c88457 0x59429086f70c51 0x7c09287f70252) (w 0x8bc4064129940a 0x13ec00f80030252 0x323c01541298a8a 0xc0fd87f70a42))) (q (q (w 0x4a401484fb003e 0xae2a28099012e 0xac40683d90ff1 0xc2a281290052) (w 0xae04b8099003e 0x114c1e98b3d1045 0x136c431809794ee 0x3622094c1ed143a)) (q (w 0x6fc0098c6f045a 0xf4c08489231a92 0x211c42087c5187a 0x28142e5890f0252) (w 0x4e00f800309f6 0xf8400981290481 0x172c04c802b06a2 0x1bfc51740138a8a))))) (q (q (q (q (w 0x1ac442587ff187e 0x30d42be402b83da 0x30f4549874d106e 0x7ee27d801f068e) (w 0x114c26984d918f1 0x25dc54383d314ee 0x25a117c813101e 0x264064802b03da)) (q (w 0x3242e5822f0a8a 0x1514502801303f6 0x7c001809909f6 0x40c0778740845f) (w 0x1f0c41e880d0ff2 0x9a406481fb045e 0xc50280130b96 0x26427d8545003e))) (q (q (w 0x60409b857c81df 0x148443d85731732 0x4943fb832f1832 0x1ac400980ef046e) (w 0x26427d801f0006 0x7c1a1874c8027 0x496343870281df 0x326209bc1010d69)) (q (w 0x7c1a386911482 0x3b4047870283f7 0x23e0fd84d1022e 0x57401a41fb87a6) (w 0x27ba117c72f046a 0x28e402f89690346 0x136c117834700b2 0x424086811709a2)))) (q (q (q (w 0x7c001816501da 0xa4015881280bf 0x1014102402b8a8a 0x1f0c41e880d0ff2) (w 0x50c03e80c4840b 0x32a062c183030e 0x40c3fd81030f6e 0x3b418c80f6849b)) (q (w 0x43c0b2800912d2 0x3de2a280c9003e 0x2ea4192820d1c4d 0x41c3848b3301da) (w 0x29dc07b81b10452 0x3de2a286b10192 0x252c54288590369 0x29dc22981dd05b6))) (q (q (w 0x1f244098d5b10c6 0x2cf444e410f9096 0x29dc1e9808d096e 0x136426d87d310ae) (w 0x5960c38183009a 0x61c03e86fd03f6 0x7ee00f80030d62 0x151443481251bb9)) (q (w 0xd1c0478634824b 0x7ec07684ad024a 0x3dc26d84d9021e 0xc07780990026) (w 0x280a047ca1d003e 0x20dc2d7839f12fa 0x4641a386910f52 0x6dc00f881310c6)))))) (q (q (q (q (q (w 0x116405c8a7681df 0x215c22984ad0173 0x43e26d81650fa6 0x1a446ce85af025d) (w 0x136c077810f068e 0x6dc04c801f09a2 0x7c00180f7143a 0x11643f3408f811e)) (q (w 0x28743d48453020e 0x2902077c84b0f92 0x3140b18691095a 0xc268810f068e) (w 0x1c240778a1d003e 0x23c02f81b10452 0x26400f800301ee 0x1a2c17a8d9c80bf))) (q (q (w 0x6fc2d78347063a 0x32c4646858d108e 0x1514416801f07a6 0x6fc1a38162811f) (w 0xf4c6588c8d108e 0x210c4208831011e 0x26400f805f105a 0x45a02fc0130a8a)) (q (w 0x15dc3cb408f849a 0x158c046858d0d6a 0x2cf459284111836 0xf4c5438453012e) (w 0x1364077c1ed14ee 0x23c092c4d301ef 0x17c01480990056 0x17c35882050a8a)))) (q (q (q (w 0x31467e8b608057 0x3bc00f81f910c6 0x134426d84d309b2 0xa4015801f0006) (w 0x287404c854500be 0x31403e826281df 0x7c3588103145e 0x4be50784d1018b)) (q (w 0xc65883d3108e 0xac2a28029003e 0x26442080131086 0x4e02f80ef0ff2) (w 0x4a015c4570081 0x376440840138a82 0x17e47781e88083 0x1ac4006872d182d))) (q (q (w 0xb0c18e400d8a8a 0x4c00f81e1067e 0x3be6c08a2a8133 0x23fa0b2c4db0e91) (w 0x1ac401c41f98026 0x1fec3a488048073 0x4c47341fb8ffe 0x8361bf845c840b)) (q (w 0x20f4126c8491086 0x8cc2a842638f86 0x1f3c0f181a284cb 0xe54502851d0906) (w 0x7c001801308be 0x1a8408c85ea84f7 0xa9648b82978756 0xa9214bc377052d))))) (q (q (q (q (w 0x2640098297102e 0x285a14bc01f0006 0x83e2d7870f041e 0x120c0d280710871) (w 0x1664228843b0a3a 0xeb41458c7111b6 0x83c2f884c1122e 0xd2426885730d16)) (q (w 0xa5c007828d0862 0xc35881b70132 0x7c01d85450192 0x34405340718026) (w 0x33452481a104e6 0x14742ed834d186a 0x1c1c50285c903c6 0x117c2f3800d0aa6))) (q (q (w 0xc00985450d62 0x23b2053c01f0076 0x281c0d68015059a 0xa8464f835906c6) (w 0x1ac40f08d8319f2 0x33e400640158026 0x17c29e86ce801b 0x54066c5450192)) (q (w 0x7c01d8003014e 0xd1c51340a780e2 0x78653e879a81a3 0x6740a787a50ec1) (w 0x2741888a7d011a 0x40c5178a17009a 0x151406480130d62 0x7841938329075a)))) (q (q (q (w 0x81448b81b51ad6 0x90c15080a701a2 0xec0018071001a 0x646384071803e) (w 0x6c40ec82a31862 0xc00985450d62 0x46440640a7803e 0xec05380710f46)) (q (w 0x23bc3694071803e 0x78626d80a481a3 0x3440818a2f1306 0x14cc41040d18192) (w 0x2a7457984db09a6 0x1a841aa8a1d14ee 0x40c50b8d650622 0x9bc1458c71037e))) (q (q (w 0xc00986b111e2 0x32402f81b5003e 0x6dc13d81f90a8a 0x7c001809905b6) (w 0x147c17841b780e2 0x62c03b817502fa 0xa34268857304ca 0x7c03880e5036e)) (q (w 0x23cc33440778026 0x26403b87f90206 0x1514064801f0006 0x6d427886208133) (w 0x1a2c0fc8d410b5e 0x19d400784310692 0x1f0c41e880d0132 0x7c00982db00ee)))))))) (q (q (q (q (q (q (q (w 0x844339400f80e2 0x202461a85e90a42 0x179c11685530e0e 0x4c2a286b108be) (w 0x1de006801f0006 0x26600f80ef0005 0x22dc40c8be70ee1 0x8cc04c81b501cb)) (q (w 0x32400f8003002a 0x3c03b800d0a8a 0x28bc02f40ef80e2 0xa1403e85450192) (w 0xe7c355898104be 0x5d600f80030d62 0x6d402f853d0551 0x151406480ef02ea))) (q (q (w 0x1c40078077001a 0x52c09b86bc81df 0x27c414d8a0b0b3e 0x15840da8b11097a) (w 0x542a980990eca 0x90c064801f0006 0x20f43e18843001a 0x1dc2a28847101a)) (q (w 0x9040778071001e 0x562a280c901de 0x121c2dc80630a55 0x242c4c382cd034a) (w 0x15141a384030aa6 0x1de00f80030026 0xc9c4108af307c9 0x20740818039074e)))) (q (q (q (w 0x14cc33a801f0006 0x6d400982330a9e 0x1a1426884d309b2 0x1842a280c904ca) (w 0x1dc102801f0006 0x3c00680710026 0x8344004099802a 0x3be3fd87b70fe6)) (q (w 0x50c03e897502f1 0x3bc3588a17145e 0x32404c818b00ea 0xc03086750a8a) (w 0x1dc10281b5003e 0x3c00680710026 0x4c1314071802a 0x814038880d0cea))) (q (q (w 0x3c006801500c2 0x3600f80030026 0x6d40728b111019 0x350c1de860b0d4a) (w 0x8cc240828b03fe 0x34cc4c38a270032 0x4c35883431412 0x7640d885450192)) (q (w 0x3e053801f0006 0x32400780d10481 0x3e00680a70a8a 0xf2c2688a0f0d09) (w 0x170c0a28b6d0ec6 0x29c00787e50696 0x7c0018013001a 0x49a006c5450192))))) (q (q (q (q (w 0x10cc45481a712da 0x4c19f89d90f42 0x9ca007c01f0006 0x33e42be85cd0a3a) (w 0x99a00ac0130d62 0xb343558a9304c2 0x176c6128095034e 0x541168c350c06)) (q (w 0xc009803b001e 0x2aa400a400f803e 0x3e009800f11fe 0xa8c09381a30505) (w 0x6600f80030d62 0x22dc030ca0b0ee1 0x2dd426d806080e3 0x1f0c019884080c3))) (q (q (w 0x42459d801900c2 0x352450481d501da 0x7c0018013001e 0x3e00685450192) (w 0xc61e8ad3024d 0x15a45494075803e 0x309404a86af059a 0x245c03a80150bb6)) (q (w 0x3c00f80030076 0x260c222403b8026 0x1c42a888b7095a 0x151406487e30466) (w 0x1ac0934071801e 0x30f445485b90832 0x7c00186b1067e 0x4240a980da80d7)))) (q (q (q (w 0x325c3578483059a 0x1ac00a82a1184a 0xc01d80710316 0xee009800f003e) (w 0x2cec00c80610fc5 0x28240ea80ed0212 0xc007803b1a92 0x3e2a280c9003e)) (q (w 0x1e200cc1030049 0x174071817b06ee 0x6403085211676 0x15140648013003e) (w 0xa22012c09f001e 0x14743b785e51442 0x94030800b03ae 0x7c00186b10032))) (q (q (w 0x5400785450192 0x4c04f88ff1552 0x1d9400c8a0a804b 0x15140648013004a) (w 0x388c0734025801e 0x33201dc01f0006 0x13dc3fc405d801e 0x32402e880d0f46)) (q (w 0x23fc02ec00f0a8a 0x3c01d8013002a 0x8f40a0403b801a 0x1f414380b50402) (w 0x4c358859b030e 0x62c02180030546 0x17743834043803e 0x10a030c0130d46)))))) (q (q (q (q (q (w 0x1842a280c90032 0x62c0bb84830a56 0x49c0d5815301c6 0x9461880130546) (w 0xec0d9801f0006 0x7ba012c05d001e 0x10e0f0803b8fa6 0x642a280c90026)) (q (w 0x342a280c90026 0x734414405d801e 0x624187872306c2 0xac414584d508e6) (w 0xc341d48151096e 0x23cc1bf801907a6 0x203442088470ff2 0x940da805d0f86))) (q (q (w 0x7c0018013001e 0x3e00685450192 0x282c3b587570065 0x342a280c90026) (w 0x144c2e3868a804b 0x4c0d985c50862 0x2a4a02ec01f068e 0x4c61281ad059a)) (q (w 0x38c2030c01f1152 0x17403080150546 0x5600f83470006 0x68427484811409) (w 0x4c47b8321059a 0x7c00183471152 0x174076802480bb 0x56007800d002a)))) (q (q (q (w 0x7c012c027022d 0x5400c800d001e 0x3e00985450192 0x1f0c42080190065) (w 0x3240098015001e 0xea007c00d0a8a 0x4c00ac11709b6 0x32464788628077)) (q (w 0x23f202ec00d0a8a 0x21a4229820d0b52 0x7b46f284db10ae 0x151402e80c907a6) (w 0x2874006800f0026 0x6b4531892280bb 0x1d940c582a1192e 0x352411d8d5307ae))) (q (q (w 0xf4c01987a301da 0x203442088470b52 0xc358805d0f86 0x13bc2a280c9003e) (w 0x4c006800f0ada 0x3664225884c80bb 0x15442a68c7f0176 0x23bc40283d30232)) (q (w 0x40c61f87fb0fe6 0x15140648013002a 0x324120805d001a 0x1bf202ec05d0a8a) (w 0x24c3ed86e711d2 0x1e7c0da40618d62 0x217c50e84d1041a 0x3c33a884b1026))))) (q (q (q (q (w 0x1741a38013001a 0x134405d406b803e 0x219c2d781b50d22 0x6fc2c985910aea) (w 0xf4c01980ed0642 0x151406481ed00d6 0x34009801f068e 0x1840e1406b80ba)) (q (w 0x22a403588410f8a 0x4c1a3878f09de 0x1514064801f0006 0x174006800f0ada) (w 0x283c3fd80ba80c3 0x22940da8117095e 0x7c0138c7f08d6 0x1842b680c90026))) (q (q (w 0x174006800f0a8a 0x1fe42028032801f 0x3c02ec7c31082 0x1514064801300c2) (w 0x147c44d400d801a 0x4c0d381a30a12 0x4240ad88ba801f 0xb2c4b48bfd001e)) (q (w 0x3e00f80030026 0xca419384531c09 0x1f4c04e8039075a 0x23447784db0a86) (w 0x1ac40c380a5153a 0xd4400f80030026 0x3400785450052 0xe4081805e8073)))) (q (q (q (w 0x3c2a280290b0a 0x1b8444b4039801a 0xa401c824080c3 0xe62a2800d001e) (w 0xa400f80c50005 0x7f4035c545001e 0x3c014851500e3 0x1d601c800d0a8a)) (q (w 0x25469a847717fd 0x8a471285e30542 0x7c00180130d62 0xa345b68b3480ef) (w 0x1344049c013003e 0x3c0148077014a 0xa403a80710a8a 0xe40068545001e))) (q (q (w 0x1d622c82bc80e3 0x64c22a84210aa2 0x40c3db87fb0eba 0x1dc4c78092812b) (w 0xa40388103012a 0xe40068545001e 0xf2c0a281ea80e3 0x1ac097810709a2)) (q (w 0xe403887f9080a 0xa400f80030026 0xe2a2800d001e 0x34007854500bd) (w 0x40c001803a8073 0x3400780290072 0x151401482410a8a 0x7a201cc00d001e))))))) (q (q (q (q (q (q (w 0xc009801f004e 0x9e01c800d001e 0x7c01381030049 0x151400180290026) (w 0x17401c800d001e 0x3c01480130006 0xe2a08545001a 0x215a006c29504e9)) (q (w 0x1344547400f9386 0x7e0018c3a8027 0x1d7a012c00314dd 0x277440d4027827e) (w 0x1cea01cc8190d42 0x1b04205826d06f6 0x1a64312403b8d6a 0x7c000405d88a6))) (q (q (w 0x15dc2bc862080d7 0x1de2258b2080e3 0xccc36284e711a1 0x1b04377409380ee) (w 0x154204cc225012b 0x14a2009c0030026 0x1aca04fc0031056 0xa7403040a78006)) (q (w 0xaf205ac37b06f2 0x60c046882900ee 0x1d82062c187014a 0xa6414e8089011a) (w 0x172066c741030e 0xcd45d2405d9336 0x23941d5810110fa 0x3460488c1f13ee)))) (q (q (q (w 0x203206dc13f0ea9 0x2a641e440e394ee 0x39600181570a4e 0x2392009c4550025) (w 0x9f2073c091052a 0x2a12077c7c3107a 0x2cf2083c881070e 0x280a084c42910ee)) (q (w 0x145a08cc5770af2 0x139446840b5816a 0x49e03b8d990e1a 0x4be0ce8a910fad) (w 0x1f2a09bc0031889 0x5060a4837d1b92 0x3220a2c1370001 0x66470641518ef6))) (q (q (w 0x61c209818282eb 0x3fc07c86c282ef 0x1f4c13e417982ee 0x1eec13e417d90ae) (w 0x21f45d24189901e 0x62e0c281e704ee 0x4dc00080e70311 0x1e245558a2881cf)) (q (w 0x145c12541938006 0x6c649680c88357 0x1cd467681bd0a35 0x6ce0c181770286) (w 0x1a520dac5ed1585 0x220457a41b786fa 0xe1c0d486c50e16 0x75e0018a4e8387))))) (q (q (q (q (w 0xc600181430061 0x6d20eccddf0001 0xc31c41b58006 0x217443e808683c7) (w 0x3fc1d583790d7a 0x3340588299053a 0x3240f188050e82 0x215c0be80970002)) (q (w 0x2c640c88630fa6 0x1baa0f3c5cb108e 0x28740f5c4e509d6 0x1a4c229880f01c6) (w 0x39c40981e70b96 0x6d409480c883f3 0x3fc1bc8db48253 0x145c4608299053a))) (q (q (w 0x1ffc1598965019a 0x29da0fec84b0f92 0x4642298a1d03d6 0x409481fd03d7) (w 0x79c2e586930396 0x1f120fcc0e703f2 0x2a6a0ffc3df0bda 0x11ac20684b702fe)) (q (w 0xf4c0a185270a52 0x113443a42018006 0x189463a837b0e7a 0x22404e834f0d6a) (w 0x60c0c280ed0202 0x2c9449181bf0402 0x28140ff80c907a6 0x172c34984fb0c22)))) (q (q (q (w 0x203442085b10f86 0x17c4181861e813b 0xddc3568a85040b 0x145c32186490c8e) (w 0x2743fc8b9312ca 0x20f43e180ef0002 0x7e40f388410b62 0x43c064409d81ce)) (q (w 0x2f640be800103c6 0x6d433c417d90c6 0x39c0be81cb0002 0xa640e1872882fb) (w 0x259428b81c509ca 0x1fcc4bb8d9915d2 0x20544098d2f01c6 0x38e40787bb1032))) (q (q (w 0x2ba429f81790e55 0x29dc24781410b3e 0x21a45ec88050ac6 0x3720bcc7d310c6) (w 0x2ba414c829d0046 0x29dc31285df0b3e 0x31444a28d9908a6 0x16c443f88010ff6)) (q (w 0x4b42b183b881bb 0x2e0406480ed09a2 0xacc196853d061a 0x5e40fe85b101ba) (w 0x1a4c0be830701c6 0x2d206ec0e7013a 0xacc4b2832d0266 0x2d642587c90ffe)))))) (q (q (q (q (q (w 0x18942ec828b0261 0x3bc21e843f0002 0x6140df80e380fa 0xc42ef8945110e) (w 0x210c40688471082 0x39c04e80dd1062 0x37643e86bc813b 0x1394275867b0cfd)) (q (w 0x204c2d88645112a 0x203c3dd88191036 0x21940f5887081df 0x4a4000412d8b96) (w 0x3bc09680b11bb2 0x4a604e85cb01ce 0x1fec3db84eb0cf5 0x2d4297832d112a))) (q (q (w 0x19141bf8dc10756 0x3bc09680b10252 0x2c62e5809d01ce 0xa9c077ccf10191) (w 0xcec64588530f0a 0xa742478325066a 0x2c444ae83ab0ff2 0x16c41bf874f0f02)) (q (w 0x21241018645112a 0x1f0c41e88471082 0x39c2e580b1101a 0x1be409340b1813a) (w 0x20cc2e9854e8253 0x19fc1c6860709ca 0xcb428b81c50072 0x31c09482b90602)))) (q (q (q (w 0x18b425e85b70c5e 0x206c4098d2f0c8a 0x203c3dd8819102a 0x8642fc85d48073) (w 0x5cc4368928818f 0x132a094ca1d09a2 0x18cc5c081bb01da 0x201c159832d061a)) (q (w 0x335c2ef83cb0252 0x2194438886b0ac6 0x17cc4ff88588253 0x218c434898902de) (w 0x152a096c8570fa6 0x12f434e82550f9a 0x233c0fb812d0c8a 0xe4094837f1622))) (q (q (w 0xe6058809d01ce 0x7dc574848b1161 0x257425e85b70706 0xdfc588862d0756) (w 0x211c42088490c8a 0x210c40687c3107a 0x27405880391062 0x50c24b403981ce)) (q (w 0x11ac15b82af03a6 0x1f4c42b862d0c5e 0x86412885d4813b 0x32407a80808163) (w 0x63c1e387910ee2 0x156c2aa87e10d7a 0x188c31084490b6a 0x1ebc35585f10c02))))) (q (q (q (q (w 0xdf41bc837b074e 0x20643e9885706ee 0x308468840818006 0x35fa040c0030102) (w 0x63c1db86a911aa 0x1dc43d7813f11a6 0xeac44887cb06ee 0x1b02040c8190102)) (q (w 0x6142ec801b00a2 0xadc1aa83530306 0x1b140d4874b0cae 0x75a028c37906f6) (w 0x18ac0e989e9081a 0x2a143a58657056e 0x1441d6809d05ce 0x158c3e988571a3e))) (q (q (w 0xebc14e8050813b 0x21a42b1809d0756 0x218c40c88710102 0xe407388570fa6) (w 0x1dcc2688e2c8103 0x4a61188d38813b 0x482096c46b092d 0xe9c63a862504a6)) (q (w 0x4862d883350672 0x191c36282050d4d 0xa6414e86430c92 0xddc09083af158e) (w 0x2042d887bb101e 0x4c62e580e71026 0xeb45ca829f004d 0x20c69441798756)))) (q (q (q (w 0x4fc63a875f0bee 0xcb419a8339074e 0x5e43dd880f172a 0x5f44b88ac682fb) (w 0x34bc4a283910046 0x5e41bb8131102a 0x39c04080391026 0x1ddc090878a8263)) (q (w 0x15620bec33b0f0e 0x1ea409dc13b031a 0x1e9409041b58006 0x5f40da813b0f2a) (w 0x34420bec0030b96 0x36a0dac003115a 0x5f40da41bb9122 0xa3c261417d86fa))) (q (q (w 0x17c451a41b5836e 0x63c2e8855b0387 0x1d4c0da8c7711a6 0x16c414f82950532) (w 0xcec19a87870f16 0x36a0e2c0030672 0xadc04c40db853e 0x9ac122804f0036)) (q (w 0x27cc2618a9f0336 0x4ec06d4099836e 0xeac1d681c50132 0x39c04085cb02fa) (w 0x4ee00181310072 0x17d435687431421 0x31d406481a90be2 0x2a43c387770f16))))))))) (q (q (q (q (q (q (q (q (w 0x20c0e7417d8f1a 0x177c01187550dc6 0x158c4a2813f0daa 0x246c3d587950f4a) (w 0xce41d3817d065a 0x64a0e2c3770676 0x5f40e281cb831a 0xddc19d8339074e)) (q (w 0x5f61bd837906fa 0x16340e2c02319b1 0xa744a285630daa 0x1e543d285b1115a) (w 0x12820f1c91b0f56 0x1ab20f3c76b031e 0x134432185550386 0x79c2d889671a0a))) (q (q (w 0xddc09481e31122 0xebc1bd837906fa 0x6ea094c00302fa 0xdf40be81290396) (w 0x1b540e285de8253 0x158c4a280b1052a 0x1e343c387770f16 0x6fc4a2884a8163)) (q (w 0xadc000828103a6 0x24e40cd821300fa 0x6dc2618a9f0132 0xce419a80db0292) (w 0x72c1d6828b0756 0xcd419d83390162 0x4a41d583ad0a2e 0x20401c81310276)))) (q (q (q (w 0x224404e40b181ce 0x219448b8121104e 0xc2e587d710b6 0x1dcc2d382de813b) (w 0xcec14f80990f26 0x172c04e83ab075a 0x206c07380810072 0x73a04ec0030162)) (q (w 0x1af4371887d13ee 0x216c19683390daa 0xdec1bc80230fae 0x17d430f41219036) (w 0xfb438641298ba6 0x209c6828a850922 0x206c1bc8121075e 0x177c4a287d710b6))) (q (q (w 0x486432886b0ac6 0xcd419c82991a51 0xeac1d685171842 0x177c01181290242) (w 0x2744358563128a 0x219442d87d719ae 0x20604080e70162 0x204ec4ff0191)) (q (w 0x2c640c8dd91b8e 0x1c342d986c90b19 0x2bcc0b78ae90c96 0x21a42f985631312) (w 0x2c441d581f70162 0x1f4c431881906fe 0x25344a740b190ae 0x13241e5846b1246))))) (q (q (q (q (w 0x1d0c064811110da 0xce42fd85fd0352 0x12f419286a1172a 0x16c4268867f0e9e) (w 0x203c3dd8813112a 0x322090c0030c8a 0x2a444a81a90e86 0x3ba094c7770f16)) (q (w 0x322c33e82a70e86 0x1f246ec86190352 0x4c6128857906fe 0x123c153885301dd) (w 0x16c444a8c8b10fe 0xb7c0b081311bb2 0xc940fb86930132 0x15e41d58335065a))) (q (q (w 0xdfc34e895d0852 0x17cc58880b10c8a 0x15e421482510252 0x7dc19a833b0d3a) (w 0x191458883ab12ba 0xe4058812106fe 0x74a01cc08101ce 0x60c1af80bf055e)) (q (w 0x63c2bf855a8103 0x24b46f240998006 0x206440785470e92 0xdc35440b18006) (w 0x20340bc83770d56 0x206440d88130162 0x1dc201bc03901ce 0x2e34423809905f6)))) (q (q (q (w 0x149c49684790192 0x50c43181d70f5e 0x149a058c0030292 0x40c12b40ef8006) (w 0x4a62f5879b0243 0x48647981210ff1 0x4c600182210641 0xcd40c5800103f6)) (q (w 0x1ca424a8681064a 0x149c23584b107d6 0x3b40bf81030202 0x11a400788bd0846) (w 0x1dec06484db116e 0x50c01b80b10292 0x3e00180e70072 0x4fc06d83e30ea9))) (q (q (w 0x1e8c49787750b62 0x80442040db8292 0x1d4c17d878a8277 0x4ec1e28099031a) (w 0x1d6423c80e701b6 0x11ac01c83f50192 0x2c4007814301de 0x39c01c8143006e)) (q (w 0x2a6c0bf8032801f 0xc08a8ac2806f 0x2c62178aac8133 0x203206dc10302a1) (w 0xb0c103413b827e 0x18440ef8c4b0642 0xa742854151822a 0xd6a0b7c7410112)))))) (q (q (q (q (q (w 0x60c448807f10ba 0x1e2c09f876a82f3 0x1fc01d417d9082 0x1fe4fb806a8077) (w 0x136c09883251511 0x3cc0bc817c8317 0x60c42587c90ffe 0xc944b34179830a)) (q (w 0xfd446c8c2b09a2 0x62c09d418f8006 0x1d7c0c780c91aae 0x206404880850002) (w 0x60c0c280ed1026 0xe400780e71036 0x1f40a884b88277 0x3b41fa898d030a))) (q (q (w 0xd7a0ddc0030306 0x4ac5b382a7137a 0x19c0dd856d0836 0xc3bd83f50a4a) (w 0xaf42078a8680cf 0x4fc361884717b2 0x21a44c187910112 0x6ee42b87d310c6)) (q (w 0xc1398a5d0349 0x1d9c207870c8387 0x11242bf84410eda 0x134426f84d50aaa) (w 0x5f436183d314c2 0x6140f689f10112 0x62c0b641c58006 0xc0c14e862482db)))) (q (q (q (w 0x248c26a86e3039e 0xf4c2ae86c30d72 0x210444387c30112 0x62e180883d0122) (w 0x7140be84ab0ab9 0x3d40c2801b13e2 0x62c2af856d01f6 0x1fc2b681bb02da)) (q (w 0x3d40c2801b01da 0x60c03380c901f6 0x1e4c09f884880cf 0x63c06480f502ca) (w 0x3b4432885b1882 0x19c4388183030a 0x3c01c80e70276 0x32460088d880cf))) (q (q (w 0x204c3f986a10206 0x3b401c80e71032 0x1c4c20a856c8277 0x13e41fa84a31116) (w 0x3cc3d780c90f22 0x3b440281410206 0x17741f9871282db 0x15b42928377082a)) (q (w 0x9fc25188d90a2e 0x1d720bec00307ea 0x59401d87f9027e 0x30fc07d87fb0f6e) (w 0x5f40648d59142e 0x3b401c813b02da 0x19c0c181850036 0xb4201dc00f01ce))))) (q (q (q (q (w 0x23642b6813b85a6 0x3cc06487930946 0x3b401d88070206 0xe407380670306) (w 0xc328400f801e 0x19e49381508077 0x59650e84d111f5 0x5b64028dc90755)) (q (w 0x2b0c09380170d85 0x296c01b41278006 0x1dec06480030286 0x204c3dd80390286) (w 0x5442b6417d81ce 0xf9c04886270002 0x1f41fa8993099e 0x224093418b8006))) (q (q (w 0x9a093c7bb101e 0x16c463a8aff0136 0x2054093880d0be6 0x3246ab80fb00fe) (w 0x60c0c280ed0316 0xe4007869302fa 0x9e07388131032 0x111c20f80550411)) (q (w 0x50c3bd407f9836 0x5fc080807e8137 0x218c3e9801507a6 0x1fe0a585cb108e) (w 0x29840bf87790579 0x1f4c42b801500ee 0x14c4235884710c6 0x50c03f856d0a46)))) (q (q (q (w 0x1a4c04d80c9029a 0x103401b407f8006 0x1f4c431807f19da 0xde04d80c90286) (w 0x7b401980151081 0x9146ec8d70802b 0x1bb437a82bb1522 0x5408086bb000e)) (q (w 0xeac19a8b1103da 0x20f203fc30106fe 0x91400081a90262 0x1bd415d8a911c12) (w 0x3b408080070d82 0x7dc18081ed002a 0xeac19a83251622 0x52c0a6807f06fe))) (q (q (w 0x1e04d80370192 0x307c42586dd1915 0x7b41d581f70066 0x15ec2bc869c802b) (w 0x544578c8a80ff 0xeac19281f70602 0x7b401981b2802b 0x1af4121857c824f)) (q (w 0xc7c43e81d50586 0x49c07681010642 0x7b40688001002a 0xc9458881f70296) (w 0xdfc03f83ab066a 0x26c0648037000e 0x3c013803901ce 0x10346b08000800f))))))) (q (q (q (q (q (q (w 0xf2c2b6888b02a2 0x26344c584cf0c4e 0xfd4349818301da 0xc61540158006) (w 0x91403f86f2806f 0xd840fb80fb05ba 0x2c441d5818306be 0xdfc00380150192)) (q (w 0xe40738301004e 0x30c4494007801e 0x60a00ac30d030e 0x4ec3bf402782fa) (w 0x9c07680f311b2 0xe407384a30ada 0x322013c0070fe6 0x9e0be8027142e))) (q (q (w 0x3722061c0070fe6 0xdfc1d5827f0136 0x34608180328137 0x3243e98863100a) (w 0x3c00380c30136 0x12c2093c03901ce 0x1de4235885907d6 0x22dc45e817f0a4e)) (q (w 0x58409088ef08d2 0x4a40938cc90f6e 0x1fc0a18149029a 0x30c1bf809b0192) (w 0xc01c800f000e 0xcd405f87f08137 0x37241af83610306 0x7dc03f809b02da)))) (q (q (q (w 0x30c1bf8b110756 0x1e01c800f000e 0xc8416181d50af9 0x264c327400f863e) (w 0x187a01cc00307ea 0x1dfa04dc5f50846 0x1c32061c75f027e 0x9dc010409b8136)) (q (w 0x1cac210853e8043 0x49e14e83ae8243 0xfb41fb8aff16a5 0x49a094c7050db6) (w 0x23458e41278652 0x44e089811a8263 0xa4c386854908b1 0x134426c84d300ee))) (q (q (w 0x16bc3f540bb8176 0xdfc57f8af3119e 0x3de07b80c88237 0xbda09dc11902dd) (w 0x1eec407816d988a 0x2a0448e417d8006 0x2df42bb80208317 0x40488453052a)) (q (w 0x63e25d891c8043 0x2d74105847911b9 0x24745a781e50156 0x179c20a84190f8e) (w 0x117c25f84ef0f1e 0x4dc01040ab8c1e 0xc23a87148043 0x3140bf858a8367))))) (q (q (q (q (w 0x7b4425886506fe 0x32e15e80ca8377 0x23448880b70d85 0x139c07881870306) (w 0x13b440a8d2f15d2 0x1ef43bf8049140a 0x13ec1ef85ed07fa 0x13442a787bb101e)) (q (w 0x123c07b84530aa2 0x6242a785510002 0x126003881308a6 0x1a41ce81d50501) (w 0x55c036852902f6 0xd143a640698006 0x2de034819480db 0x217c54288b30135))) (q (q (w 0x1e2c5028ba709da 0x42f683fd0e02 0x1344247829d0532 0x287402e827d14ee) (w 0x13ec33a884b0f92 0x190c5ab409b87be 0xc941d583550c62 0x2634422801108d6)) (q (w 0x61c0c280ed120e 0xc03685ed07be 0x1a65de806881ef 0x1db43ed80b7008d) (w 0x11ac321862d0ac6 0x7c0088a5d16ae 0xc9423140118006 0x441d181a30342)))) (q (q (q (w 0x2874268818101d2 0xb5c66980f700fa 0x26c00983df1296 0x1b42f680210092) (w 0xbac50e4011800e 0xc0c380ed08a6 0x2c445428858808f 0x1e344358ba709da)) (q (w 0x5dc27340b78f9a 0x2ba43eb8793026a 0xff405b85630236 0x114c50e811909a2) (w 0x18445a740b794ee 0x23404480b7140a 0x13ec2f68011008e 0x84024809b07be))) (q (q (w 0x840248197000e 0x16b41de85c68023 0x6ec00f81810d22 0x134408f834711be) (w 0x23f2023c003143a 0xf4c22981190fce 0x1dc03f80ca8137 0x224361809b06fe)) (q (w 0xf4c59288df011a 0x403680468137 0x7b404d884b04fa 0x1c02480110192) (w 0xd545a840118042 0x26342358633054e 0xc0c3818501da 0x12605981c2808f)))))) (q (q (q (q (q (w 0x23441482bd0aa1 0x13442b68048816f 0x1261fa8a1d02ca 0x32e00880210226) (w 0x2cf407d87ad0579 0xcc05c8a1c81d3 0x203c409845307a6 0x3a401940b983da)) (q (w 0x134448e81bb07a6 0x114c50e8a770232 0x3240f680b911be 0x1c00880210196) (w 0x126c25d8e2e8023 0x93a010c00307ea 0x40488295004a 0x444068003188a))) (q (q (w 0x26344c280688123 0x334c076837704e2 0x1f6c0c1858b00de 0x252c0188d5305ae) (w 0x1f4421806d07be 0x20c402380850eca 0x17b427d81ff140a 0x1f0c41e827d0002)) (q (w 0x440038091101a 0x334414040318006 0xa2c19282130c86 0x2c444678d630d3a) (w 0xc44248d4106fe 0x210c418804700fa 0x40ff85ed140a 0x13ec41e87c304fa)))) (q (q (q (w 0x440488841101a 0x16d40284031800e 0x210c418858b0b1a 0x19d4349801f0402) (w 0x20f413e800107a6 0x2092023c7c31082 0x163420783850b66 0x210c4188bcd1312)) (q (w 0xdfc2c58149003e 0x9f400080471092 0x210401880c907a6 0x1f0c40680070122) (w 0x200fc011107a 0x2ac4218137028e 0x240c0af4031901a 0xc1fa80670f8a))) (q (q (w 0x350435b86be808f 0xdfc08980470ada 0x342c40680211092 0x2034010884906fe) (w 0x309412640478062 0x3c0ef88670342 0x1d941a385390642 0x3d400082fb0f0a)) (q (w 0xf4c019827d01da 0xc442080470192 0x20343e1883d003e 0x3e00386750022) (w 0x1f9a008c0150305 0xf6c361889d0896 0x136459284b70112 0x40c5178a170262))))) (q (q (q (q (w 0x204c3f9808f07a6 0x195a00ac80f0f76 0xc9c3a584f50aea 0x28ec0bb814b03ea) (w 0xacc0818a170456 0x213c408886a803f 0x11e54888648063 0x7c1bf807f0189)) (q (w 0x21c361401f8206 0xaf459281011052 0x23c1e98077018a 0x7c3ff87fb100e) (w 0x19e064801503da 0xc5a034c7110759 0x180c34689cb0ce2 0x82c2428665130a))) (q (q (w 0x5c418b406d8f6a 0x11d425286030d1a 0x121433289851212 0x183c3da8b2b0416) (w 0x1fec3db816c80df 0xc05740878006 0x24650f8500811f 0x18cc321846b011e)) (q (w 0xc2b0847d0c5e 0x1ed4280806e811f 0x20a40c2406f8c1e 0x35a055c13102de) (w 0x2ac38e800508e2 0x123c29f87270e56 0x107408c8a1d14ee 0x1a4c3098b2b0a06)))) (q (q (q (w 0xacc0478141094e 0x141838000800b 0x21c159808f00de 0x16003800f02fa) (w 0x2dc31685610211 0x21e425684a90306 0x190c33285bb081a 0x459a861316ae)) (q (w 0x9f453b8b6d0faa 0x7a4229861711be 0x1fec3f987b70aae 0x1e72037c0030192) (w 0x1d7c09e88cb1576 0x282c53b8b6d0faa 0x50c40787bb0b42 0x32400380a509a2))) (q (q (w 0x8ac0cc801e810f 0x28bc50b8087003f 0x14064806f0206 0x1600780070cea) (w 0x1c8c50185871699 0x1ca454285ff167a 0xebc3e5837906f6 0xfa419286430756)) (q (w 0x2cd410582f31396 0x172c3088c350f6a 0x1ffc25384fb0d26 0x1c7c0c087b70ff6) (w 0x2b9a037c55714ee 0x28cc4d3808788d6 0x3c40bb408f8006 0x23c1f4870d1186)))))))) (q (q (q (q (w 0x20046288ae90b3e 0x29dc000848f00de 0x1edc2ab81e904fa 0x129c33a87fb0fe6) (w 0x41c079801080df 0xd2c1d583af0efe 0xfa446582f3064a 0x18440368c350f6a)) (q (w 0x29dc38f87bb101e 0x21445ad406d800e 0xfa438687291186 0x20546978ae9011e) (w 0x29dc000848f00da 0x25dc0c4813109a2 0x1a4c33a880f0f76 0x1427d806f094e))) (q (q (w 0x22d2036c007001e 0x1f245fa858f0b5e 0x482057c199033e 0x29dc0b780ab091e) (w 0x4c40a08119143a 0x1a92065c693016f 0x190c2358aad16ce 0x32a074c62f0c66)) (q (w 0x3c037806d015e 0x26a036c007000a 0x5400f87ff0f6e 0x19d4002806d0192) (w 0x11f2002c00f000e 0x68a00ac00314de 0xa2411c85e51792 0x28dc263807d13ae)))) (q (q (w 0xc23e803b0992 0x1324067852680db 0xc5028b4f08fe 0x149c23f87b880df) (w 0x36c447583fb01ca 0x430980151656 0x1fcc40384531bb2 0xc003800f000a)) (w 0x2b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425454),(1,223),(2,1139533863510237281),(3,2031802),(6,3154427918),(7,15033909431),(8,2140074544368292429846),(9,14429200401),(10,69823731192466038902759478),(12,8670807484237389422615),(15,4427736544979592896567),(16,1139547610359193714),(18,1925351),(19,136351924568119),(20,14362787926),(21,47832648400913),(22,842273745229897842),(23,1139540460647653546),(24,76170960229920369300398126),(25,513466988207816726),(26,74961887160650264221007992),(27,8486470663287348846742),(28,8671005666267272233074),(29,14093656078),(32,4612203990665363152951),(33,9150620951152905871382),(34,842266599142613106),(35,9298194897142962077738),(36,1035946121594028129),(37,9150593984534414106704),(40,20605468108577185721562238706178654242),(41,58830448975883),(44,1121499123834839191),(45,1842002486446235662),(46,4427677998182557941794),(47,1117015867252981814),(48,16949685325883951595234815622439567394),(50,2535548817784198423390266123894809),(51,5111736740246034164413536695902305),(52,4427677998183967227938),(53,1925166),(54,589328073210065970280524570721),(55,623993719557086375906014257286),(56,827440),(57,212942008510136900825406062598),(58,247617327592114012010758553623),(59,8389402701),(60,136351656837180),(61,999883788061073506),(63,8389435452),(64,284758551490931217715052167194),(65,54978735783953),(67,134704335315042),(71,75264118746180302953930850),(72,9187537016680143839442),(73,309515236545760514124502286361),(74,1346594981489491974),(75,4243228575145057247266),(76,8486470648441726771297),(78,1013429225653477462),(79,129207046307994),(80,100609340956701),(81,9150621010532305518689),(82,53332220239894),(83,238),(84,123709487775768),(85,1842027227135795234),(86,950359589014364275),(87,5050889511435116028578606118002723),(88,1139544862050042059),(89,118761685311602),(90,8486321995566747009083),(91,558499684067762210),(92,8486340006115757711418),(93,41374756952286518684551258518105374743),(97,1013412174632255504),(98,37782621648668900190339094),(99,563008783870550061),(100,14362820694),(102,450392402021335062),(104,513466988207988770),(105,122058341277843),(107,7718191139),(109,837754200737112087),(110,247605841431574934802063908870),(111,10183021592041931055122),(112,136904366006386),(113,554647311969436030283161329679),(115,1892538),(116,9335106465663346819122),(119,1720474),(126,391845606865551379),(131,247617327739620400158852005917),(133,968367938397724810),(135,9150103031148444328023),(139,1035951065503817750),(140,827489),(141,9187451394953526771771),(145,139101845553323),(146,8486020244494900469847),(147,450601),(148,118781573913564640445071436),(149,124259243802738),(150,15100756051),(151,138542424866851),(152,450567),(153,8120623151),(156,7859263322892843270280),(157,3578934092916519460870),(159,15100747921),(160,3959873565),(162,1892398),(167,34456525915544701768908806),(168,71032324826566107727978610),(170,6457139642003507781767),(176,123707273224246),(177,1121499123901980838),(178,129207045603425),(180,4612136431718720839706),(183,3689614557358776770566),(185,9298276029016866521177),(186,3154460707),(188,8486321985120111124506),(192,1139547610359202005),(196,12482723887),(197,139104931954785),(199,139104932782194),(201,1139539363685990515),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,14905419600110310195234),(213,9297978734809967321148),(214,95117554827398),(215,99515601338502),(216,999901382193332310),(217,1121522765482598600),(218,262473513650940997178052902941),(219,3959767069),(220,1139512972521398418),(222,194621209362531),(227,15906463915),(232,252553672137058329290067755014),(236,792727002435403815),(237,126453501706266),(238,36271538084557468557770786),(240,66526963752982),(244,123157516845110),(245,558512881361805409),(246,15435751459),(247,74961886858875548511518742),(257,1135030263882711087),(262,37783359595004040105648162),(267,264949393471234821048244518918),(269,76171514150199426742018163),(271,9335029882482200567862),(273,17531121683048928624328710),(275,10994736881380184383498),(277,517961789863288870),(279,74961887160650262610231416),(280,123705259122711),(281,15033565265),(287,123707608793245),(293,76169041795563252294844470),(298,563016481593188412),(299,32439351566358),(300,4697759758),(301,1139534413333717165),(305,76170960720820428956500027),(306,123154966782040),(313,124258908258418),(315,3154403342),(318,6711271458),(319,118209714733110),(328,468430991934283823),(341,517972787932028935),(342,247604632505755320172889169930),(350,15052993577442018517068),(352,828762948898177171),(355,1135009372893020214),(357,102816619585650),(359,1017931725500735602),(362,1139510773296545907),(364,134704335314994),(367,1135043456009134108),(368,2028389531003566467373077434023942),(370,1013428126947156118),(372,117659958435863),(380,534854175943384603354314457224),(381,6912925713),(387,1490991),(397,824256599686324359),(407,1135036313881764015),(430,79724190720046),(465,828762946549137542),(472,9187320822454533054599),(473,70730536237639808068935794),(475,123709487816849),(477,15101264080),(480,999917328266371207),(482,15100805274),(498,128652524994609),(504,8486502191785355919569),(506,14430134386),(512,1135044009322422387),(523,122059549532299),(531,1121499123834781831),(533,76471457997162163891142791),(538,435806883542358030672054009992),(539,136904298930380),(558,37783359595004040105656354),(559,129208120270962),(563,297138254189013385769539436578),(568,1522263958689046546),(571,842271545871089778),(574,15705333875),(577,14161174642),(585,136351656902713),(587,15101214874),(589,139104933027954),(590,79724190687278),(593,1017931725769457778),(608,139104932954226),(610,6899915544067912818842),(625,134704335839346),(631,124257096065138),(632,2535598340524258100388636762972194),(637,15436898419),(643,9298280537014675341427),(644,1017928977057505394),(651,8120664119),(662,122059884806219),(670,66526963753015),(673,34457595853724774448676870),(683,119309226369078),(690,194620672491619),(691,1121520016703463538),(692,1515580),(693,1139547061006008435),(694,15705358563),(696,16040878255),(703,123709286916241),(704,842273747646120104),(705,9335169510566478045299),(721,1515567),(723,1013431972486389905),(733,999916779249156211),(735,13282196222757367775272),(744,1139547061006049395),(751,66527366496326),(752,6936818045462168944774),(758,7932937721842857205875),(770,1425430),(771,309515236545922659105659748386),(772,8744810645413869043827),(774,98967590625448),(778,9298122869241979609168),(781,32439351566361),(787,623996741539576004203577925746),(795,1121520016837656691),(797,124259243827314),(798,6863013045421294633075),(799,9335174021861613166706),(800,76171514150217021142925427),(807,8671005666267272642674),(809,13724918087124272185396),(810,1121520564580032626),(811,112434676557185976996626482),(812,6899902034917157068915),(814,75263971167721363864731762),(816,6936818041062712983666),(817,1139547610090455154),(819,102815948431406),(823,76473708729631534216478835),(843,112434676557185976996888658),(855,76171477031510404481728626),(858,1751918947952836614),(863,134155586953330),(864,1823976541990764550),(865,1841990940500246534),(866,15089887040847405711394),(875,14647165183078376472610),(876,14794739135668052885538),(884,2150183024433192946639856491315210),(896,1035908187906162790),(900,842273747042107549),(902,1837523629186318408),(912,846779546565165170),(920,136355885244595),(921,54978735783950),(924,1058448728715903022),(928,450392402021449762),(931,120897157294488381219569714),(936,76473708729631534216519795),(940,66526292623385),(941,70726772624412777812230184),(944,2028387053914156230609478617219078),(945,1139547610493157490),(957,14429667442),(967,1121520564311597170),(972,139104932561010),(975,1139547609419415666),(979,1121523865665241272),(985,1121520017172832401),(988,819735405792378934),(990,837749804301860922),(994,1008886590141939808),(997,3959881757),(1000,116010826260627),(1004,118207701319704),(1007,1121530462131069129),(1012,1121530463204868153),(1014,122058341245042),(1015,16980025523),(1025,6936818044912748806259),(1032,37783175091530654948974638),(1039,1139547609352282265),(1044,1842004685469474822),(1048,8634112177563386011744),(1064,1841990941238583302),(1066,16616587303057544092882480982233595910),(1070,1751930493898776586),(1072,1013428127148540018),(1079,1067475171840467059),(1081,7785363769252576936051),(1082,13429788191944845393964),(1085,139104932552885),(1086,1751932692922064902),(1087,6980165667),(1088,15052993577442286829597),(1089,76171477238698530349047922),(1091,1117019166458323040),(1092,9150621011629736509537),(1093,14430060658),(1094,792727004046802990),(1101,842273747041992818),(1103,70730351765679526212878451),(1104,8634089654074201440371),(1106,1139547610090717298),(1107,463901001410535466),(1109,1103481976277581939),(1110,458799),(1114,9187523506980638867513),(1119,6899902032168378056819),(1121,297135835857889432578000748568),(1122,70730646958599258543751206),(1123,4206249493862954754077),(1126,1121514514984001650),(1127,8389091384),(1129,123709554925713),(1131,1499183),(1132,118761685434482),(1136,9334894774494520754291),(1144,9298276034512546087018),(1145,1117015865104793657),(1146,614054529363309102598229131288),(1154,118761685704851),(1156,14430150810),(1163,138550948626493),(1164,8389001245),(1166,139104932790386),(1170,9335174021861344510066),(1175,1035930179346415643),(1184,517973337956999210),(1186,544998784011919398),(1187,1117021357562339383),(1191,563016481592983602),(1194,75263602025642968384438417),(1197,463901001343385614),(1199,463924642386993199),(1200,579425458483194323611368767535),(1201,53332220223571),(1202,8120623152),(1204,102816284008587),(1207,16979501117),(1209,122059885076627),(1211,123157785280570),(1213,517972787932512298),(1214,16980082797),(1215,6510166030),(1217,136349106503695),(1221,8486502191235264069775),(1222,8486502191235264069766),(1231,1941521),(1232,139100771729565),(1243,101167352037399),(1256,851278746333962378),(1261,14429937811),(1264,128657760338124),(1269,68726658187338),(1272,213009),(1275,385050),(1277,10402324505),(1280,68726725247035),(1281,7248609377),(1282,129207784300683),(1283,1040428282691068039),(1285,180241),(1289,1269782),(1291,5838921754),(1292,10402586679),(1294,794712),(1297,56630755123222),(1303,5838921742),(1307,999917878962176135),(1309,47832514355250),(1313,7248551984),(1315,136904298914000),(1321,13623754822),(1322,1067476821644869837),(1326,128657760338059),(1328,56630755123282),(1338,247605539200129040543652315146),(1339,794716),(1341,262473513392659557448776220682),(1342,8389402653),(1351,999917878961111057),(1360,5111635216467800335646038409986182),(1361,1237018),(1366,139104597393612),(1368,15089999657227509891106),(1375,1450040),(1380,68725986951197),(1381,544999332492271641),(1382,1121523865061097589),(1385,1450044),(1407,68726658236496),(1408,15101264032),(1410,534855084556336815274632355976),(1412,837755302261776400),(1413,1139547610627612876),(1416,8389091376),(1425,563016481593188444),(1427,68727262240860),(1449,1486246156517867590),(1453,3691200537),(1455,100616656707630),(1459,130307027779789),(1481,9150621011631749890144),(1486,1008889885857603610),(1493,102816485294234),(1496,139100771664029),(1501,128656887865482),(1505,103366643761299),(1510,76170960747899201392476234),(1512,9150638968851158327395),(1513,8597218688323166732438),(1530,517946396499173414),(1531,3691372569),(1532,1121530463070388391),(1534,824256600088977543),(1536,119305132630072),(1537,563016481593163832),(1538,806213060897169490),(1545,139104597401805),(1546,15089887043596923052066),(1551,385046),(1552,491567),(1553,68723436609561),(1558,1171482),(1567,1035927976699158551),(1568,138548129792015),(1569,16040943662),(1573,968374537145409671),(1574,8301872591221211742263),(1576,8634112154473641828406),(1577,1139513522210095274),(1583,788223404620783751),(1590,129207515717771),(1598,32040223987483365243158598),(1599,1035927975759634514),(1600,1135033560404377661),(1605,2150183024130998385228195511517224),(1606,517972787932479526),(1608,1117015863091470423),(1609,1117015867252736089),(1613,8597218688323234226386),(1624,544998784011919447),(1638,4612231017211399774237),(1639,1135033558256771143),(1650,1117021365884239977),(1652,1116991675178483832),(1654,15101149338),(1655,100065222516762),(1657,1949911),(1664,247606446115881703097323814922),(1665,9150404784419448447030),(1671,122059348205725),(1678,101167351849095),(1679,56631425966121),(1684,2028374673607142817089751238328326),(1687,8634112156672665083962),(1688,3948067134974747607087),(1692,517946396499173398),(1695,136351656902716),(1696,1135035763991093344),(1699,68726658179101),(1701,68725987049531),(1707,963872585039691799),(1708,117659959230487),(1709,1035926881885814886),(1710,463901001410535438),(1713,563013182521401386),(1714,47832514355238),(1718,4026982425),(1724,136904298438809),(1726,842273747645841542),(1734,8486466146491702640742),(1740,8120967241),(1750,9298212923639857995875),(1752,1040455773166362759),(1755,842269349062525062),(1764,270248417060904986),(1768,68726658187306),(1769,491537),(1771,851985),(1772,8389091375),(1777,7896026202246511779890),(1788,64986515114354248252702858),(1796,481918149437308975),(1798,3154460710),(1799,168799994745461830155495944966730982686754),(1800,4026990639),(1806,15052975560844150145052),(1811,6899911046515867697290),(1813,1139513521673158810),(1815,75264635318068610969821394),(1817,7181254691)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2483903 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4503847f034d 0xa2c636847d0c1e 0x134403480010f3a 0x114c0c4875f14fa) (w 0x19d43dd881b12ee 0xc009847d0b0a 0x165c3f4825680db 0xc26484c701da)) (q (w 0x18cc321846b0122 0x11f42b082b30c5e 0x16fa036c06d0006 0x1bc40a8aff07ee) (w 0x184c6d881290e6e 0x49c53b80010a5e 0x114c0c4807709a2 0x19d4407881b12ee))) (q (q (w 0x1c002806d0b0a 0x1f5c05b406d802a 0x1062e581190082 0x9f405b811b0061) (w 0x1f5a037c11908a6 0x66c0cf87cd1ba2 0x244268806e8123 0x1b4020c041143a)) (q (w 0x560038005002a 0x114c062807700e9 0x1fcc3db880703d2 0x305415e406d8ff6) (w 0x29f403b80690022 0x203c3dd881b08a6 0x29400f806f8206 0x54064806d0206)))) (q (q (q (w 0x3c00386750b0a 0x50c04f4015800a 0x13cc15783e906be 0x1c940498801067a) (w 0x7dc08d82990df6 0x2c4403b852f0252 0xb1c229837f1a96 0x1edc2ab880703d2)) (q (w 0x129c33a87fb0fe6 0x123c03288c2803f 0xfa40d9864080cb 0x13440938a7700ca) (w 0x1eec40d897700ee 0x7c2538675101e 0x19c00fc01f0082 0x1c33a8005002a))) (q (q (w 0x284c2934005801e 0xc1fa88d901da 0x1dfc4fd8526802b 0x9fc1fa80150a0a) (w 0x24409d40158006 0x63c1fa81310076 0x9fc251801508be 0x560038005001e)) (q (w 0xee064818b00d9 0x4640b7819b025d 0x40c0c3808d00de 0x40c05284d1123a) (w 0x161400a80c90076 0x1c002800f0cea 0x198c24181b8802b 0x2ec403403b914a))))) (q (q (q (q (w 0x1edc3f987fb0076 0x642b6827f0192 0x9fc06483d30066 0x742020c7ff0f6e) (w 0x52c18881f50332 0x11c2033c2b31a72 0x1b6319862f091a 0x27dc0a180db183d)) (q (w 0x11c4244896280df 0x7dc0d482e70c62 0x256c6ae8bf5042a 0x1b42ba85650392) (w 0x20a436087350e46 0xacc07f817f04ee 0x1814081814b029a 0x6c2036c0010b96))) (q (q (w 0x1d600181430172 0xc4418782dd029d 0x13602681c90116 0x2240c2805512fd) (w 0x60c02681868113 0x6401c80c8809b 0x282c584401981da 0x40c04e40398306)) (q (w 0x46463e408d8462 0x134c2298a7707a6 0xc717409389b2 0x27600180e88137) (w 0x18cc235852d0bb1 0xc266409f8006 0x2e60018528816f 0x132205dc0030a49)))) (q (q (q (w 0xc4f040c58006 0x33e0018a368197 0x295206dc0030b75 0xc5b340e58006) (w 0x3c6001897281d3 0x263207bc0031315 0xc64d40fb8006 0x40600187ec81ff)) (q (w 0x28a084c0030b4d 0xc43740a38006 0x4660018a5c8227 0xf0208dc003082d) (w 0xc687411f8006 0x4a6001889e8243 0x34a097c00317a5 0xc3d940d38006))) (q (q (w 0x4de00183f0826b 0x1ea09dc0030c4d 0xc547407b8006 0x4f6430864e8007) (w 0x20a3c2370001 0x8d4000414b83be 0x55e13c8000829f 0x20afc5710001)) (q (w 0x317c000416d8cb2 0x5c65fe800082df 0x20bbcc4b0001 0x2814000417b8bc2) (w 0x5fe6fc800082fb 0x20c4ce270001 0x25a4000418b9542 0x65e1978000831f)))))) (q (q (q (q (q (w 0x201ac0350001 0x198400041a19b6e 0x5560aa8000834f 0x1b20d4c22f0001) (w 0x17b4000406d84d2 0x60a880008363 0x5460b280930051 0x1a4434682d901fd)) (q (w 0x66c08288548367 0x724453831101fa 0x229c02786e881fb 0x4163dd88131aba) (w 0xdec07e87c91c1d 0x22b417181050566 0x3f614a8c21024e 0x6e661083770f31))) (q (q (w 0x6ee2bd85750c5d 0x41439f80af0dad 0x15e4129842510ea 0x22d42d786250c42) (w 0xb8c14a86930602 0x15dc148884a815f 0x22b4057802901fa 0x19d41808c21024e)) (q (w 0x1ac2e581b90d26 0x2fc04a40af800e 0x6c0cd8247044e 0x2fd4185830f009e) (w 0x2560e48d5d114e 0x2fd41bc81c11c1d 0x204c3e482b306f6 0x25614a8e11012a)))) (q (q (q (w 0x7063af857f148d 0x13f40e084570005 0x12dc0a1812c8007 0xf4c0818a17025b) (w 0x66406e41c19026 0x28bc1158a17003a 0x2fdc04180c281bb 0x6ca041c7bb101e)) (q (w 0xc9401480c389fa 0x172c18088ad01fa 0x1c0dd86930cea 0x1ac05780830566) (w 0x49c19381048107 0x203c45682951842 0x10dc2d1879e820b 0x1ac041849b1826))) (q (q (w 0x2b32041c007015e 0x11ac2c886310b5e 0x3b405b80c50796 0x1440640af8622) (w 0x204400288488367 0xacc04185cb0376 0x1b44fb41c38366 0x70c08280830406)) (q (w 0x1414057406d8b96 0x1e4c0e480af8052 0x2fdc192886501fa 0x19d418088ad1bb2) (w 0x2c020e1c2b30376 0x6443af41c589fa 0x35b41d6877f053e 0xf120e5cc4d122e))))) (q (q (q (q (w 0x7140148a170286 0x1b404183010396 0x234c3b941c5800e 0x1d043d8808d053e) (w 0x20443eb8141019a 0x172c0e282b30376 0x70a036c06d0106 0x1c03681050106)) (q (w 0x594014406d8b96 0xc044068075142e 0x54450e407580da 0x4162e5884910ca) (w 0x6741bf807f0199 0x7dc1938c8b060a 0xdfc03f88cf1622 0x172c180810502a3))) (q (q (w 0x1bc03a806d0106 0x4f4014406f80da 0x20c00c81cb0066 0x204c3dd806d0602) (w 0x216c066407580de 0xc0400c81510fae 0x1bc03680830b96 0x2364014401980ea)) (q (w 0xc040768103011a 0x1bc00c8075983e 0x344432401980da 0xcac30d406d83da) (w 0x9400c406f8f26 0x7cc0cc80608033 0xebc5fa837b06f2 0x9615981bb0756)))) (q (q (q (w 0x1c6c38683ed16a5 0x20e241827280c3 0x1d842b180c70cad 0x53403383270e8a) (w 0x28bc50b8a3b10fa 0x19e15981bb0206 0xacc00288310139 0x3872046c0190366)) (q (w 0x2ac319840f0916 0x21244188bcd1402 0x7c0a087c31a82 0x6415981bb0602) (w 0x7e0d9808d000e 0x1408187c30199 0x7c01482b30376 0xc040d9808d0062))) (q (q (w 0x7ac42f401f8032 0x218a046c84310d2 0x60400140ab816a 0x1c0e0802909fa) (w 0x3402001c01f0602 0xa6453a41058712 0x4141d583ad064e 0x206c6b189eb00ae)) (q (w 0x34bc40a81270006 0xe00c880f1026 0x1eac1f281090461 0x15e0a08741019a) (w 0x24bc195818d0f15 0x15c2b1802502f2 0xacc0dd85470602 0x64c04e8019033e))))))) (q (q (q (q (q (q (w 0xc159801f0032 0x2a406e802880af 0x1bc61180c70c9a 0xacc31781bb0602) (w 0x33406182e8818f 0x158c01280ab064a 0xacc0dd8301033e 0x8ac00e8066804b)) (q (w 0x144404d8029145e 0xc040488127018e 0x18bc321863308d6 0x19d41598031004a) (w 0xc00f8019000e 0xad43a3400380ae 0x91c15582170db2 0x3084193800d1c1a))) (q (q (w 0x22b40e485b10b6a 0x204c6978961102a 0x6418087bb101e 0xc94057401f8006) (w 0x2543c680fd0392 0xacc0dd830110be 0x19d400c8003003e 0xc0998bf710d2)) (q (w 0xe9c5fa40258032 0xacc70481c91a62 0x22b44be84668063 0xdec01880b5052a) (w 0x38240ba837706f2 0x7c1598025043a 0x7e34980030602 0x257c4f5843f0019)))) (q (q (q (w 0x34bc40a881b0392 0x7c00180191026 0xc040e188f0801b 0x3400f80030032) (w 0x8740188046804b 0x7c00680250566 0x72c58040038006 0xa006c00709fa)) (q (w 0x66c0ba400381ce 0x961c68466803f 0xc600183010075 0x1c018815f014d) (w 0x153424886528077 0xfdc57f4047964e 0x11c303845b0aa2 0x11741c48ab10e96))) (q (q (w 0x1eec40680070cea 0xc042514047901e 0x15e00c856d0006 0x204c02b80d10051) (w 0x15e00187bb0602 0x175450b80550209 0x340de802913d6 0x11c2f980570b0a)) (q (w 0x117455887350602 0x205400180070cea 0x6409387bb101e 0x9a006c03b1036) (w 0x9e00680030372 0xca404580f910a9 0x1ccc0e4804d064e 0x1eec40988ad1842))))) (q (q (q (q (w 0x92023c295101e 0xa544568c21064e 0x17cc02385850266 0xc00680271036) (w 0x3600c88150f76 0x29c2ca85a30ec5 0x1c018856d0006 0xa2012c03b0032)) (q (w 0xc18084a300da 0x9e00c856d004a 0x217c0e683d10b21 0x29ec170875b0c32) (w 0xa64278820d0a5e 0x1fc58880911a96 0x233c194832706fe 0xdfc4678dc9029a))) (q (q (w 0x19d40068003004e 0x5400c8025000e 0x94006800304c6 0x9e00386750032) (w 0x37644358d3110c9 0x9c012800d052a 0x24402e40318032 0x1c33a8025001a)) (q (w 0xa5401885850032 0x940138203004e 0x1e943ca820c804b 0x5046bc87b10f56) (w 0x19d4012800d0006 0x9e00c803b000e 0x1fc3c687770419 0x9c037837f1846)))) (q (q (q (w 0x3401d80070cea 0x1ec2006c0190006 0x663d587a5041a 0x94006800300e9) (w 0x3668f80808007 0x6d2012c3c31615 0xeac122829d05ba 0xdf40db83ad06be)) (q (w 0x143fc40278292 0x5402040058006 0x5600187f9000e 0x52002c00f0009) (w 0x36a002c005001e 0xecc0bb400f881a 0x3ec07b865d0002 0x32000c3f5006e))) (q (q (w 0x5243e5837d0ac6 0x5843ff879b004e 0xc3f987b70ff6 0xf9c1fc8a46801b) (w 0x291a00ac4fd016e 0x34bc018c08f08c2 0x1ef4505817d0ebe 0x3b427e890509f6)) (q (w 0x1c00681b1002a 0x310c6794037800a 0x213c01387aa8077 0x9c2b18030804f) (w 0x1db2018c4fd076e 0x21c55640419416 0xef41dd8401026e 0x158c023c4fd011e)))))) (q (q (q (q (q (w 0x3b401b80310082 0x3401d81b1002a 0x1daa018c007000a 0x60c505892f076e) (w 0x540768031000a 0x14003800d0362 0xc60968182802b 0xf4c3af813f1aae)) (q (w 0xde06487bb0056 0x21cc19180d5092d 0x233c028403b8c7a 0x134434883250756) (w 0x16d401d80ed1446 0x16340df85770b5e 0x158c0f683d3191a 0x1ac33a8135004e))) (q (q (w 0x54c0774027801a 0x32340df863d10e6 0x1061e982fb0eda 0x1402080ed0061) (w 0x3b401c403187a6 0x32340df80310076 0x9c1e982fb0eda 0x1ac00a80c9006e)) (q (w 0x360028007001a 0x9e09a813f1b19 0x375c12c83ef03b9 0x1dac14f808508ae) (w 0x3440987c9004e 0x1c00a8675000a 0x5609f8d58801b 0x3240a4803319de)))) (q (q (q (w 0x1edc0b0827f0f36 0x1e9a018c0030fe6 0x159c09580ff062a 0x57c27e800107ea) (w 0x355c0194001814e 0x28400c40378192 0x7b401b8925122e 0x19d40188135027e)) (q (w 0x1d7a00cc0050192 0x2472015c7bb0056 0x3d43b987530a22 0x1d9c3b68033041a) (w 0xac0f682fb0cea 0x406480050032 0x1c053806b02be 0x66002800d0062))) (q (q (w 0x9c260899f0ed5 0x1f24409820d10ca 0x9e00386751096 0x217a015c14b0639) (w 0x1c000806b004e 0x3400180190ffe 0x1c413e4001800a 0x4001c01f052a)) (q (w 0xfd409b8a468003 0x514000400589fa 0x52c19040018006 0xd440004003821a) (w 0xb5406c80f0800f 0x1fbc337400d8002 0x66000839b1342 0x29dc21f805b1101))))) (q (q (q (q (w 0x25042f8856a803f 0xc60838a76804f 0x1ea44b285171b32 0x9c3ff88631096) (w 0x3bc484846b01ae 0x9e10980268067 0x60c04482990559 0x1f244258965024e)) (q (w 0xb6c01387ff10c6 0xda4354866f0cd6 0x84c00c80330286 0x25bc28b40198002) (w 0x9e3fc88471726 0x287429e810f10c5 0x9c00c802900be 0x259200cc693011a))) (q (q (w 0x1ac00c40318062 0x34a200cc0010cce 0xeac28b829d066a 0xbc4018377075a) (w 0x42f885790bee 0x177c43f80231406 0xbe2b185b1128a 0x5bc16a8c5319d1)) (q (w 0x56c4f881a90ee2 0x447080350286 0x1ea401885168067 0xbc3ff87c91096) (w 0x45d880331b32 0x64349808d004e 0x358c438401980d6 0x251c601402790c6)))) (q (q (q (w 0x2004434886b19ca 0x201c3eb801e805f 0x358c2ec85df0af2 0x7e6cc85631282) (w 0xc600f8a7d10c9 0x25140088309013d 0x201c432832d0ac6 0x49c3034011800e)) (q (w 0x2c8c12a87ff1096 0x35c6cc80111ac6 0xb7c0ac80ef08d6 0x401780270062) (w 0x21046a089408023 0x84c01780110063 0x49c0448a748023 0x32044038849003e))) (q (q (w 0xb7c0dd838b071e 0x200c0ac82a705b6 0x6ac1bb837306de 0x4003802f0022) (w 0x56453e82de803f 0x7c01a884710e2 0x1ac00c80010022 0x358c53e87a88023)) (q (w 0x1a5c42e87448033 0x2ec0a1846b0306 0x123c2ec840d0172 0x287453b80890ac6) (w 0x7e40387d710ca 0x2b407740198032 0xce0008bab06ea 0x1b1400e83271ac9)))))))) (q (q (q (q (q (q (q (w 0x28bc05282bd10a2 0x30fc2fa85f7142e 0x38cc3ff884b0f52 0x76014897b0bae) (w 0x210a01bc56310c9 0xafc00040318062 0xee1c980008073 0x2020c1470001)) (q (w 0x574000404d88ee 0x1560ad800080a3 0x202bc1590001 0xd9c000405b86d6) (w 0x19e1b7800080bb 0x2036c3730001 0xe6c000406f86e2 0x1d61ba800080e3))) (q (q (w 0x203fc2cb0001 0x53c00040818cce 0x21e1648000810b 0x2045c3650001) (w 0xe5c00040918732 0x26e1b48000812b 0x2050c5090001 0x11400040a590f6)) (q (w 0x2ae31f8000808b 0x2056cbc30001 0x5b400040af8caa 0x2ee0038222816b) (w 0x2061cbb10001 0x1c8400040c78b02 0x33608080008193 0x206ac8830001)))) (q (q (q (w 0x46c00040d782f6 0x376090800081b7 0x2073c89b0001 0x200c00040f18312) (w 0x3de39c800081eb 0x2069c0d30001 0x182400040fb8e12 0x3fe4ed800081fb)) (q (w 0x2080c18f0001 0x1c46341059342 0x4260b18000820f 0x202cc0590001) (w 0x22fc000410d898a 0xb60168000821f 0x208dc8e10001 0x8fc000412184b6))) (q (q (w 0x4ce0cb8000825b 0x201ac0350001 0x69c00041358342 0x4f66be8000826f) (w 0x20a0c3b10001 0x1c2a14147884e 0x5267158000800f 0x2552000c42b0001)) (q (w 0x3ac21a81950216 0x18340828157007e 0x20405282d5014e 0x68c0678475093a) (w 0x294a01fc08501fe 0x1eac03280dd079e 0xfc4358ac900ee 0x20d426880130eda))))) (q (q (q (q (w 0x25c50e8a7708a6 0x1f3442f884f024e 0x19d403588011086 0x48c06e40138022) (w 0x26c355406580e2 0x17642f8840d0172 0x84c2b180719282 0xfc007801c80ef)) (q (w 0x1344034829f0ed6 0x1f2450e812708a6 0x84c33a80770ffe 0x19403580250026) (w 0x20c4038400f8022 0x84c035800f1082 0x103406e400f8026 0x6400f85f30bae))) (q (q (w 0x4c00780310033 0x84c008867500d6 0x3e43618060801f 0x2240c1848f0a6a) (w 0x287453b84530262 0x213c3d580330286 0x30c40088430f9a 0x766e9875c8027)) (q (w 0x10fc64683090139 0x60c0c285630bb2 0x356a00fc0330286 0x76c3c5816f103e) (w 0x46c079801f0e02 0x50c0c1805500a2 0xf74047401f8066 0x87c62887b9016e)))) (q (q (q (w 0x15402880c3003e 0xcc0a1818301da 0x28740928c3e803f 0x91452140318306) (w 0x3144319403f8bee 0x18607c80bf0182 0xfe027803f0175 0x4c0188029003e)) (q (w 0x60c03081850036 0x23a009c0330286 0x285c0148505023e 0x1fe441887c5173a) (w 0x1440a18013003f 0x1eaa009c03300aa 0x62018c86b14fa 0x19d400f8031007e))) (q (q (w 0x15402880570026 0x60c03081850036 0x4400780330286 0x1afc014400f80d6) (w 0x2e4c3d18643020e 0x20a008c7f911e6 0x1dea009c135009a 0x4200cc12b00b6)) (q (w 0xa402f81030086 0x7840cc81ee8023 0x68c00b8103000e 0x1f0c0684007819a) (w 0x17c00380179082 0x15b404280190052 0x1aa2003c06b001e 0x7e24d86630116)))))) (q (q (q (q (q (w 0x175a01fc09310bd 0x333c01f85f3087e 0x50c077846b096e 0x40c50b8a2f022e) (w 0x29dc26c8606807f 0x201c40081e908ba 0xfe01f87b70ff6 0xfc00bc0170ff1)) (q (w 0x19d400c80290426 0x7c057860d03e2 0x1ac003856d0102 0x4ec3574007801e) (w 0x7e1fa82cf0c76 0x8432180491725 0x862b682cf0d7e 0x11ac63f84d11239))) (q (q (w 0x840148011114a 0x30c007806b0ada 0x1f40ec4011800e 0xfd408c801e8043) (w 0x134450e8b9c803f 0x14402680b3119a 0x4ac00f877b0286 0x3c035856d04fe)) (q (w 0xddc28b403f8022 0x17c50c803500da 0x8418840438052 0x2b4a010c103145e) (w 0x1174400404986ee 0x843db87fb100e 0x1d41bb82a70092 0x1e6a010c67500da)))) (q (q (q (w 0x1edc3fd880702d2 0x840a18057142e 0x10c01480170052 0x1ac0038011007e) (w 0x158c4444007801e 0xa9c06386330686 0x5dc08a846b0642 0x214040812901de)) (q (w 0x3e051814b0016 0x16c008caa30645 0x1a4c046800f0286 0x21a200bc0a30296) (w 0x5dc235808d180a 0x21409480ef001e 0x9a007c0a30016 0x28740188173199a))) (q (q (w 0x16c02b817705be 0x28c1098017001e 0x114c0b8804a801f 0x3c03f8019002f) (w 0x27a007c56d0146 0x20b40bf82a700b6 0x20c44628cb1037e 0x210c42080850426)) (q (w 0x20b43ac87848043 0x68c00c817108d6 0x8403f84ef0142 0x15b40078847110e) (w 0x3e042800700d6 0xc6c0b78c9304c9 0x200cc0a302ee 0x351c0b940018122))))) (q (q (q (q (w 0x416f8a1d0062 0x1d40bb80570032 0xc8200cc0a300ce 0x4a41bb80990ad2) (w 0x2232010c03500da 0x2afc44640318ea2 0x24640b9403f985a 0xa2c16f8a1d022a)) (q (w 0x347444680310642 0x15c02e803f064a 0x6401c80210286 0x28c004800b0296) (w 0x2dc19d8c008033 0x2f402980ed00e6 0xf2c0718185030e 0x177c0df8023105a))) (q (q (w 0x221c41889451962 0x211c42087c31086 0x28a00cc3010032 0x5c46484017802e) (w 0x21043e2882d14c2 0x404095846b002e 0x6403f84ef0142 0x1ac003856d001e)) (q (w 0xd145af8108801f 0xb0417e8bf8802f 0x15406b860d0682 0x5c0408141026a) (w 0xe8a00cc007001e 0x8cc30a40218ad2 0x5dc0b8800102aa 0x5c01081470296)))) (q (q (q (w 0x1d4080805506ee 0x6400b80fb00ce 0x422000c007001e 0xddc1d583250436) (w 0x5c063806d0292 0x52c192803e8043 0x50c028813d01e2 0x402c80190042)) (q (w 0x552000c007001e 0x1d940a380218296 0x50c02a89f10f8a 0x2122011c0750202) (w 0x1d92018c14900f6 0x1444f8813d0042 0x8c06380310286 0x1ac00088431062))) (q (q (w 0x1c0078019002e 0x52c016888c8003 0x4041d281ad04ba 0x2ac27780c90f1e) (w 0x6407d800100fe 0x1ac2b6800f002e 0x340c3164001800e 0x218a003cc51100e)) (q (w 0x36b4432400f97a2 0x201a00cc00f0c8a 0x1aa2010c7ff1ac6 0x8e05680671156) (w 0x760c381030039 0xb604081410269 0x3ec01d80950c19 0x4d423f80ee8063))))))) (q (q (q (q (q (q (w 0x15aa01dc0330073 0x9a021c8a101ca 0x10c003802f0a2e 0x31fc03784d106ee) (w 0x3bc23580d908f6 0xa41098041026a 0x1e01980010076 0xda019c58319d9)) (q (w 0x1bc153809f129e 0xbc01381ab06ee 0x4a423584750066 0x43c109804101de) (w 0x405a80070016 0x4e0428012800f 0x125c06d87311559 0x6342498de2804f))) (q (q (w 0x1dec0c58161025a 0x1140d28027054e 0x1ac2b6801300ea 0x9e0008007026e) (w 0x9c03e835d0039 0x4dc1bb877b0052 0x4c03a8045034a 0x76003806b0ada)) (q (w 0x10b41dd84d118fd 0xeea013cced0836 0xa2017cced1776 0x24077846b004e) (w 0x1ac00e877b0002 0x2c46764007800e 0x4fc69f40098d4a 0x84400401d80f2)))) (q (q (q (w 0x2a4565800e8043 0x13442ab84ff0c5a 0x44c07480e508d6 0x1aa4355864301fa) (w 0x1db46b1876a801f 0x4e406740279882 0x9c01e819105f2 0x27c4076823109fe)) (q (w 0x285c01481850306 0x3e00780218042 0x402b8055026a 0x1c04d82130286) (w 0x7400040278082 0x15416a806706ee 0x260a00ec007004e 0x8c409f83770a2e))) (q (q (w 0x92c4004037830a 0xddc01b803b900a 0x59c5ad80de806f 0x91c124803b02d6) (w 0x13c35a80bb0d96 0xb6c0d7800f0336 0x18400d803701ea 0x50c00081850306)) (q (w 0x9c035805500a2 0x1c02b801d05be 0x222c21780ca801f 0x4ac00f89d10d56) (w 0x6e028805707ea 0x5667780150305 0xa200ec0290286 0x6c00e4015802a))))) (q (q (q (q (w 0x1c007806b0ada 0x3409940078002 0x31fc014400d81ee 0xbc007c4d109fa) (w 0x3405a80ef08d6 0x36000800709f6 0x3f40e3863701c9 0x6c35580208037)) (q (w 0x50c109809b026a 0x34035805500ae 0xf9200dc001000e 0x15fc0ed83ad0ac6) (w 0x50c00e8a47008e 0x1ac0118377004a 0x6c0008007001a 0x291c20086408037))) (q (q (w 0x13f407680c508ea 0x6c0a180150306 0x3600680070002 0x40423284e30fbd) (w 0x125c676802f085a 0x3842bf80a71886 0x341dd80a702be 0x3a00dc001000e)) (q (w 0x1c00d80ef08d6 0x15fc677400f8002 0x50c00283bb0052 0x3c053815f01c2) (w 0x160008007001a 0x50c00284fd0029 0x160038001001e 0x18c2003c3130435)))) (q (q (q (w 0x11ac15386330032 0xe401980ef02ee 0x143bd89090002 0xffc0188b04801b) (w 0xb9419083e716be 0x1f64001811109fe 0xddc1d583250676 0x2424006803500da)) (q (w 0xe00280010a8e 0x22c00981710a31 0x126435585d1077a 0x33b401781c70836) (w 0xc2b680050002 0x1db2006c08501de 0x4fc47a877304aa 0x434191400f823a))) (q (q (w 0x4d409e80d30fa2 0x2140778081000a 0x2c09480d48027 0x14042800d0026) (w 0xe03580030ada 0x2624b87310011 0x3c3c982550f19 0xcec19a8299053e)) (q (w 0x241d583ad0672 0xd4036807506ee 0xc04000800301ce 0xc7a001c00500d6) (w 0x1834063834101a6 0x1400b8081005a 0x242409785068013 0x1c446400b89fa)))))) (q (q (q (w 0x2c05c812900c6 0x164063812104ba 0x5c0368075010e 0x4001800901ce) (w 0x42000c06b000a 0x50c02a81350296 0xe002800100b6 0xeac192802b0745)) (q (w 0x14001806706ee 0x1e000805100aa 0xfc19289b70305 0x14409e40098296) (w 0x400181430012 0x60a28005000e 0x235c0004003860e 0x6))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h110 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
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
  have u154 := (R Z3563 u206 206)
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
  have good : Claims4 f s2483903 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4045,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z998 82),(R u98 Z1836 98),Z2787⟩,⟨(R u15 Z305 15),(R Z1176 u95 95),Z2106,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z530 15),Z1341,Z2257,Z3613⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1507,(R u98 (R u82 Z2586 82) 98),Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R u34 Z1910 34),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184)⟩,⟨(R (R Z377 u16 16) u136 136),Z1211,(R u98 Z2158 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1392 u95 95) u123 123),(R u109 Z2317 109),Z3704⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1547 u96 96),Z2636,Z3950⟩⟩,⟨⟨⟨Z175,Z4135,Z175,Z175⟩,Z1074,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1264,Z2207,Z3325⟩,⟨Z617,Z1424,(R u127 (R u109 Z2411 109) 127),Z3817⟩,⟨Z922,(R u98 Z1737 98),Z2681,Z3996⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4155,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2055,Z2998⟩,⟨(R Z484 u2 2),(R u18 Z1297 18),Z2232,Z3498⟩,⟨Z671,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,Z3904⟩,⟨Z961,Z1792,Z2736,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u98 Z1841 98),(R Z2800 u120 120)⟩,⟨(R u39 (R u15 Z315 15) 39),(R Z1181 u95 95),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z541,Z1355,Z2262,Z3637⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u32 Z1513 32),Z2598,Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u34 Z1922 34),Z2921⟩,⟨Z388,Z1236,Z2172,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z597,(R u32 Z1399 32),(R (R (R u109 Z2326 109) u110 110) u125 125),Z3745⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2644 u123 123),Z3955⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,(R u18 Z1082 18),Z2011,Z2969⟩,⟨(R u65 Z437 65),Z1273,(R Z2219 u123 123),Z3357⟩,⟨(R u15 Z621 15),Z1436,Z2446,Z3848⟩,⟨Z935,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2699 u120 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R (R Z2062 u103 103) u120 120),Z3007⟩,⟨(R Z509 u66 66),(R u18 Z1305 18),Z2239,Z3517⟩,⟨(R (R Z694 u16 16) u142 142),Z1481,Z2513,Z3911⟩,⟨Z965,Z1799,(R Z2748 u125 125),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1021,(R u39 Z1868 39),(R u127 Z2847 127)⟩,⟨(R u39 (R u15 Z320 15) 39),(R u32 Z1187 32),(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z548,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2268,Z3649⟩,⟨Z821,Z1525,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,(R u98 Z1938 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨Z402,Z1247,(R (R (R Z2191 u47 47) u59 59) u171 171),(R u127 Z3260 127)⟩,⟨Z606,Z1404,Z2342,Z3771⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),(R u56 Z2652 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4144,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R u56 (R u39 Z2017 39) 56),Z2981⟩,⟨(R u65 Z446 65),Z1282,Z2223,Z3445⟩,⟨Z650,Z1447,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3868⟩,⟨Z940,Z1756,Z2719,Z4012⟩⟩,⟨⟨⟨Z277,Z4167,Z277,Z277⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R Z2086 u45 45),Z3016⟩,⟨(R u15 Z517 15),(R u82 Z1319 82),Z2243,Z3525⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),(R Z2539 u97 97),Z3916⟩,⟨Z970,(R u34 Z1810 34),Z2753,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4063,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,(R u109 Z1898 109),(R u56 Z2872 56)⟩,⟨Z353,(R u56 (R u32 Z1197 32) 56),(R u98 Z2145 98),Z3197⟩,⟨(R Z561 u79 79),Z1381,Z2273,Z3665⟩,⟨(R u18 (R u1 Z833 1) 18),Z1535,Z2624,Z3943⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4122,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1065,(R Z1955 u110 110),Z2958⟩,⟨Z406,Z1256,Z2197,Z3319⟩,⟨Z613,(R u32 Z1412 32),Z2348,Z3799⟩,⟨(R u82 Z912 82),(R u34 Z1719 34),Z2656,Z3984⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4150,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),(R u56 Z2025 56),Z2992⟩,⟨(R u65 Z452 65),Z1287,Z2228,Z3491⟩,⟨(R u109 Z654 109),Z1464,(R (R Z2484 u110 110) u128 128),Z3899⟩,⟨Z950,Z1770,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4016⟩⟩,⟨⟨(R Z296 u66 66),Z1159,(R u109 Z2096 109),Z3087⟩,⟨(R u15 Z524 15),(R u82 Z1328 82),Z2253,Z3561⟩,⟨(R Z721 u110 110),(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R u18 Z982 18),(R u98 Z1826 98),Z2762,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4047,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u82 Z999 82),(R u98 Z1837 98),Z2788⟩,⟨(R u15 Z308 15),(R Z1177 u95 95),(R u109 Z2109 109),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z531 15),Z1343,Z2258,Z3632⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1509,(R u98 (R u82 Z2587 82) 98),Z3929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1044,(R u34 Z1916 34),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184)⟩,⟨(R (R Z379 u16 16) u136 136),Z1214,(R u98 Z2163 98),Z3221⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),(R u109 Z2320 109),Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1548 u96 96),Z2639,Z3952⟩⟩,⟨⟨⟨Z184,Z4136,Z184,Z184⟩,Z1076,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2965⟩,⟨(R u1 Z423 1),Z1265,Z2211,Z3327⟩,⟨Z618,Z1428,(R u127 Z2414 127),Z3823⟩,⟨Z924,(R u98 Z1739 98),Z2682,Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),(R (R Z2058 u103 103) u120 120),Z3001⟩,⟨Z486,(R u18 Z1299 18),Z2233,Z3500⟩,⟨Z679,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,Z3907⟩,⟨Z962,(R (R Z1793 u97 97) u103 103),Z2738,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1850,(R Z2802 u120 120)⟩,⟨(R u15 Z317 15),Z1182,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z542,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2265,Z3639⟩,⟨Z814,(R u32 Z1514 32),Z2610,Z3934⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,(R u34 Z1923 34),Z2922⟩,⟨Z399,Z1239,Z2174,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z598,(R u32 Z1400 32),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3749⟩,⟨(R u82 Z901 82),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R Z2645 u123 123),Z3956⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4141,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1083 18),(R u39 Z2013 39),Z2971⟩,⟨(R u65 Z440 65),Z1274,(R Z2220 u123 123),Z3412⟩,⟨(R u15 Z630 15),Z1440,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3849⟩,⟨Z936,Z1746,Z2700,Z4006⟩⟩,⟨⟨⟨Z244,Z4161,Z244,Z244⟩,Z1132,Z2064,Z3010⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2240,Z3519⟩,⟨(R (R Z695 u16 16) u142 142),Z1490,Z2525,Z3912⟩,⟨Z966,(R u34 Z1800 34),(R Z2750 u125 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R Z1877 u45 45),(R u127 Z2850 127)⟩,⟨Z329,(R u32 Z1190 32),(R u34 Z2132 34),Z3177⟩,⟨Z554,Z1369,Z2269,Z3651⟩,⟨(R (R Z824 u79 79) u96 96),Z1532,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1059,(R u98 Z1943 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨Z403,Z1248,(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z609,(R u32 Z1406 32),Z2343,Z3773⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),(R u56 Z2653 56),Z3981⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4147,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R u56 (R u39 Z2019 39) 56),Z2989⟩,⟨(R u65 Z447 65),Z1283,Z2224,Z3449⟩,⟨(R u109 Z651 109),Z1452,Z2466,Z3895⟩,⟨Z941,(R u39 Z1763 39),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4013⟩⟩,⟨⟨Z282,(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2089 u45 45),Z3017⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2247,Z3553⟩,⟨Z718,(R (R Z1497 u95 95) u125 125),Z2541,Z3917⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),(R u56 Z2755 56),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R (R Z1901 u97 97) u103 103),(R u56 Z2875 56)⟩,⟨Z363,(R u32 Z1199 32),(R u98 Z2151 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z564 u79 79),(R Z1388 u95 95),Z2275,Z3670⟩,⟨(R u18 (R u1 Z836 1) 18),Z1536,Z2630,Z3944⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4123,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1069,(R u39 Z1962 39),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z411 1),Z1259,Z2198,Z3321⟩,⟨Z614,(R u32 Z1413 32),Z2349,Z3800⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4151,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R u56 Z2028 56),Z2994⟩,⟨Z455,Z1288,Z2229,Z3493⟩,⟨(R u109 Z663 109),(R (R Z1468 u31 31) u157 157),(R (R Z2485 u110 110) u128 128),Z3900⟩,⟨Z951,Z1780,Z2729,Z4017⟩⟩,⟨⟨(R Z298 u66 66),Z1167,(R u109 Z2097 109),Z3091⟩,⟨(R u15 Z525 15),(R u82 Z1329 82),Z2254,Z3582⟩,⟨(R Z722 u110 110),(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨(R u18 Z983 18),(R u98 Z1827 98),(R u56 Z2767 56),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u82 Z1000 82),(R u98 Z1838 98),Z2789⟩,⟨(R u39 (R u15 Z309 15) 39),(R Z1179 u95 95),(R Z2114 u97 97),Z3111⟩,⟨Z532,Z1344,Z2259,Z3633⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1510,Z2594,Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1046,(R u34 Z1917 34),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184)⟩,⟨Z380,(R (R Z1234 u96 96) u120 120),(R Z2166 u110 110),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z594,Z1394,(R (R (R u109 Z2323 109) u110 110) u125 125),Z3726⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1552 u96 96),(R Z2641 u123 123),Z3953⟩⟩,⟨⟨⟨Z185,Z4138,Z185,Z185⟩,(R u18 Z1077 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z2966⟩,⟨(R u1 Z424 1),Z1267,Z2214,Z3328⟩,⟨(R u15 Z619 15),Z1429,(R u127 (R u109 Z2420 109) 127),Z3842⟩,⟨Z926,(R u98 Z1740 98),Z2693,Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4157,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R (R Z2060 u103 103) u120 120),Z3003⟩,⟨Z497,(R u18 Z1302 18),Z2235,Z3505⟩,⟨Z681,Z1478,Z2511,Z3909⟩,⟨Z963,(R (R Z1794 u97 97) u103 103),Z2745,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),Z1852,(R Z2805 u120 120)⟩,⟨(R u39 (R u15 Z318 15) 39),(R u32 Z1184 32),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨Z546,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2266,Z3641⟩,⟨Z816,(R u32 Z1515 32),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,(R u98 Z1932 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨Z400,Z1241,Z2179,(R (R Z3228 u110 110) u125 125)⟩,⟨Z603,(R u32 Z1401 32),(R (R u109 Z2328 109) u125 125),Z3756⟩,⟨(R u82 Z902 82),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),(R Z2646 u123 123),Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R u56 (R u39 Z2014 39) 56),Z2972⟩,⟨(R u65 Z441 65),Z1277,(R Z2221 u123 123),Z3417⟩,⟨(R u15 Z632 15),(R Z1442 u96 96),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3854⟩,⟨Z937,(R u39 Z1751 39),Z2706,Z4007⟩⟩,⟨⟨⟨Z275,Z4165,Z275,Z275⟩,Z1135,Z2067,Z3012⟩,⟨Z512,(R Z1311 u154 154),Z2241,Z3521⟩,⟨Z698,(R Z1494 u95 95),(R Z2537 u97 97),Z3913⟩,⟨Z967,(R u34 Z1801 34),(R Z2751 u125 125),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,(R u109 Z1886 109),(R (R Z2855 u103 103) u120 120)⟩,⟨Z332,(R u56 (R u32 Z1191 32) 56),(R u34 Z2134 34),Z3194⟩,⟨Z558,Z1370,Z2270,Z3661⟩,⟨(R (R Z826 u79 79) u96 96),Z1533,Z2621,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,(R u98 Z1944 98),Z2947⟩,⟨Z404,Z1251,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3317⟩,⟨Z610,(R u32 Z1407 32),Z2344,Z3774⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),(R u56 Z2654 56),Z3982⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4148,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),(R u39 Z2020 39),Z2990⟩,⟨(R u65 Z449 65),Z1285,Z2226,Z3488⟩,⟨Z652,Z1453,(R (R Z2482 u110 110) u128 128),Z3896⟩,⟨Z948,(R u39 Z1764 39),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4014⟩⟩,⟨⟨Z287,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u109 Z2091 109),Z3071⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2250,Z3559⟩,⟨(R Z719 u110 110),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3918⟩,⟨(R u18 Z972 18),(R u34 Z1812 34),(R u56 Z2756 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,Z1905,(R u56 Z2878 56)⟩,⟨(R (R Z374 u16 16) u136 136),(R u56 (R u32 Z1200 32) 56),(R u98 Z2152 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z565,(R (R Z1389 u95 95) u123 123),(R u109 Z2313 109),Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1545,Z2632,Z3945⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,Z1070,(R u39 Z1965 39),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1260,Z2201,Z3323⟩,⟨Z615,Z1418,(R Z2351 u45 45),Z3810⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),(R u56 Z2665 56),Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4152,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u56 Z2031 56),Z2995⟩,⟨Z469,(R u18 Z1290 18),Z2230,Z3495⟩,⟨(R u109 Z664 109),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2486 u128 128),Z3901⟩,⟨Z952,Z1781,Z2732,Z4018⟩⟩,⟨⟨Z300,Z1168,(R u109 Z2102 109),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z528,(R u82 Z1332 82),Z2255,Z3585⟩,⟨(R Z723 u110 110),(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨(R u18 Z985 18),(R u98 Z1828 98),(R u56 Z2768 56),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4049,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1839 98),Z2799⟩,⟨(R u15 Z314 15),(R Z1180 u95 95),Z2117,Z3113⟩,⟨Z536,Z1349,Z2261,Z3635⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u32 Z1512 32),Z2597,Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4097,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1048,(R u34 Z1918 34),Z2912⟩,⟨Z384,Z1235,Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨Z595,(R u32 Z1395 32),(R (R (R u109 Z2325 109) u110 110) u125 125),Z3742⟩,⟨(R u82 (R u65 Z866 65) 82),(R u32 Z1617 32),(R Z2642 u123 123),Z3954⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4139,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z2968⟩,⟨(R u1 Z426 1),Z1268,(R Z2217 u123 123),Z3352⟩,⟨(R u15 Z620 15),Z1430,Z2435,Z3847⟩,⟨Z934,(R u98 Z1742 98),(R Z2696 u120 120),Z4002⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,(R (R Z2061 u103 103) u120 120),Z3004⟩,⟨Z498,(R u18 Z1303 18),Z2236,Z3506⟩,⟨(R (R Z692 u16 16) u142 142),Z1479,Z2512,Z3910⟩,⟨Z964,(R (R Z1795 u97 97) u103 103),(R Z2747 u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R u39 Z1855 39),(R u127 Z2843 127)⟩,⟨(R u39 Z319 39),(R u56 Z1186 56),(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨Z547,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2267,Z3644⟩,⟨Z818,(R u32 Z1516 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,(R u98 Z1937 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z401,Z1242,Z2185,(R (R Z3229 u110 110) u128 128)⟩,⟨Z604,Z1403,Z2341,Z3765⟩,⟨(R u82 Z903 82),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2647,Z3959⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4143,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),(R u39 Z2016 39),Z2977⟩,⟨(R u65 Z443 65),Z1280,(R Z2222 u123 123),Z3424⟩,⟨(R Z643 u45 45),(R Z1446 u96 96),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3866⟩,⟨Z938,(R u39 Z1752 39),Z2707,Z4011⟩⟩,⟨⟨⟨Z276,Z4166,Z276,Z276⟩,(R (R Z1150 u31 31) u151 151),Z2080,Z3015⟩,⟨(R u15 Z513 15),(R u82 Z1316 82),Z2242,Z3524⟩,⟨Z700,(R (R Z1495 u95 95) u125 125),(R Z2538 u97 97),Z3915⟩,⟨Z969,(R u34 Z1802 34),(R Z2752 u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1027,(R u109 Z1887 109),(R u56 Z2871 56)⟩,⟨(R (R Z348 u79 79) u103 103),(R u32 Z1196 32),(R u34 Z2135 34),Z3195⟩,⟨(R Z560 u79 79),Z1375,Z2271,Z3663⟩,⟨(R (R Z827 u79 79) u96 96),Z1534,Z2623,Z3942⟩⟩,⟨⟨⟨Z139,Z4121,Z139,Z139⟩,Z1064,(R u98 Z1950 98),Z2948⟩,⟨Z405,Z1254,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3318⟩,⟨Z612,(R u32 Z1411 32),Z2345,Z3794⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),Z2655,Z3983⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4149,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),(R u56 (R u39 Z2021 39) 56),Z2991⟩,⟨(R u65 Z450 65),Z1286,Z2227,Z3489⟩,⟨(R u109 Z653 109),Z1455,(R Z2483 u110 110),Z3898⟩,⟨Z949,(R u39 Z1765 39),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4015⟩⟩,⟨⟨Z288,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2093,Z3085⟩,⟨Z522,(R u82 Z1325 82),Z2252,Z3560⟩,⟨(R Z720 u110 110),Z1500,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R u18 Z981 18),(R u34 Z1813 34),(R u56 Z2757 56),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4085,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u34 Z1906 34),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,⟨(R (R Z375 u16 16) u136 136),(R u56 (R u32 Z1202 32) 56),(R u98 Z2157 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1390 u95 95) u123 123),(R u109 Z2315 109),Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1546,Z2633,Z3947⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,Z1072,(R u39 Z1971 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1262,Z2205,Z3324⟩,⟨Z616,Z1423,(R Z2354 u45 45),Z3813⟩,⟨Z917,(R u98 Z1736 98),Z2671,Z3995⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4153,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2052,Z2997⟩,⟨(R Z483 u2 2),(R u18 Z1293 18),Z2231,Z3496⟩,⟨(R Z665 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2487 u110 110) u128 128),Z3902⟩,⟨Z960,Z1782,Z2733,Z4020⟩⟩,⟨⟨(R u15 Z302 15),Z1171,(R u109 Z2103 109),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z529 15),(R u82 Z1334 82),Z2256,Z3602⟩,⟨(R u15 Z735 15),(R u32 Z1504 32),(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨(R u82 Z997 82),(R u98 Z1829 98),Z2778,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
