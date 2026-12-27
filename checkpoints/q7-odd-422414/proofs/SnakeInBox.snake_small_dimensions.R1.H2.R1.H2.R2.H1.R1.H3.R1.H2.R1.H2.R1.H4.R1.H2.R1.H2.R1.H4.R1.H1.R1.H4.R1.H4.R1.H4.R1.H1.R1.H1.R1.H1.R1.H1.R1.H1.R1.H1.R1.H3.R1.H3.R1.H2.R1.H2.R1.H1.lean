import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 119858445107246) (lf 286731) (lf 286731)) (lf 26941189316623) (lf 1080978823225868432) (lf 1711438234930479196)) (node (node (lf 3154255887) (lf 131956025983066) (lf 3154255887) (lf 3154255887)) (lf 8929061900174174208146) (lf 1558296054712647706) (lf 3277107)) (node (lf 7969822190145161576596) (lf 12550824091) (lf 2007269) (lf 3178857)) (node (lf 1876141) (lf 14564335817) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 4764852231) (lf 126456051843126) (lf 4764852231) (lf 4764852231)) (lf 26941189365777) (lf 5973385299) (lf 3187075)) (node (node (lf 114910844559503) (lf 16241279077) (lf 114910844559503) (lf 114910844559503)) (lf 170428060852274) (lf 6510321749) (lf 3408193)) (node (lf 50031738707979) (lf 175930450911280) (lf 62129454243881) (lf 3359091)) (node (lf 1035927981531652258) (lf 981896882577490058) (lf 64329148424243) (lf 10940022812))) (node (node (node (lf 110511187435657) (lf 136351925076026) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849681) (lf 16443416725) (lf 3375377)) (node (lf 12013723795) (lf 35737953558553) (lf 1843419) (lf 3440975)) (node (lf 14832345229) (lf 11953940565911115726914) (lf 59930565173291) (lf 3375485)) (node (lf 90067113590792198824411146) (lf 15906611405) (lf 8121131123) (lf 11677319203))) (node (node (node (lf 11476885643) (lf 1876035) (lf 11476885643) (lf 11476885643)) (lf 63225878437907) (lf 8120901657) (lf 3227941)) (node (lf 100615582834835) (lf 136901614297241) (lf 63229100089443) (lf 3318163)) (node (lf 123708011454609) (lf 6912794631) (lf 7584194667) (lf 100065222246416)) (node (lf 1417261) (lf 6510223433) (lf 66527500640313) (lf 1876131)))) (node (node (node (node (lf 1204359) (lf 126455514972206) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 63228026200147) (lf 3129472)) (node (node (lf 122887) (lf 15369764960) (lf 122887) (lf 122887)) (lf 7852204085) (lf 14832853147) (lf 3424567)) (node (lf 1269787) (lf 12953542829) (lf 1612345848116068390) (lf 3391851)) (node (lf 30239724216359) (lf 15638012041) (lf 132507057856721) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 62126769446959) (lf 5973385237) (lf 3293443)) (node (node (lf 7674566190327676371080) (lf 128658296356966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957911) (lf 6510321693) (lf 3522881)) (node (lf 102814874558603) (lf 12953460897) (lf 108807751456828358694338600) (lf 3539315)) (node (lf 7046766631) (lf 6241755211) (lf 1666395641519685682) (lf 105563585773596))) (node (node (node (lf 1138699) (lf 123158187999296) (lf 1138699) (lf 1138699)) (lf 132504104607889) (lf 22951952466) (lf 3326235)) (node (lf 14161436819) (lf 66524279136281) (lf 12987084341976316444752) (lf 3342675)) (node (lf 19193348110) (lf 1679561) (lf 1630361895557480490) (lf 3359103)) (node (lf 96218878664843) (lf 5436432455) (lf 8121131093) (lf 12483584058))) (node (node (node (lf 86321394720907) (lf 15705071722) (lf 86321394720907) (lf 86321394720907)) (lf 100617462112403) (lf 136904298930389) (lf 3326247)) (node (lf 100065759912070) (lf 136902151184537) (lf 133606435250403) (lf 3490145)) (node (lf 319523) (lf 1646665) (lf 7584194605) (lf 13087408144)) (node (lf 7315267629) (lf 7583965201) (lf 13872528070709319761976) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 136351119769646) (lf 1335435) (lf 1335435)) (lf 96218744414351) (lf 63228026183699) (lf 1056833)) (node (node (lf 79174434898054) (lf 133055940280416) (lf 79174434898054) (lf 79174434898054)) (lf 12148170901) (lf 990912328639266970) (lf 3211577)) (node (lf 6107144219) (lf 12953493661) (lf 127008828350631) (lf 3539307)) (node (lf 56628003266567) (lf 7181393995) (lf 132506990739664) (lf 10201374744))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 62126769446953) (lf 14564368595) (lf 3482023)) (node (node (lf 7674638256168252833928) (lf 131957099724906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352135830) (lf 121510733455517) (lf 3227973)) (node (lf 120409073868939) (lf 581699) (lf 136904835915977) (lf 3252619)) (node (lf 1400875) (lf 5436448781) (lf 134706483585203) (lf 123155772080156))) (node (node (node (lf 2885902347) (lf 128655746220096) (lf 2885902347) (lf 2885902347)) (lf 1080969475564863632) (lf 6510288981) (lf 3359007)) (node (lf 117108257235091) (lf 66524816023593) (lf 15101305049) (lf 3473751)) (node (lf 106113677893785) (lf 1876173) (lf 129207851638955) (lf 3473791)) (node (lf 102816082649227) (lf 183623811153990) (lf 136905641320629) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 16241942642) (lf 112710479126669) (lf 112710479126669)) (lf 133602810945683) (lf 123709622395033) (lf 3359023)) (node (lf 1261056277933662228) (lf 1116998273120764056) (lf 1876069) (lf 3309923)) (node (lf 1368227) (lf 5973352521) (lf 132507057627309) (lf 15369109520)) (node (lf 11611234445) (lf 132506252353741) (lf 136904835801273) (lf 16241680498)))) (node (node (node (node (lf 873787397950750854) (lf 119858981978166) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768655502) (lf 133605361344659) (lf 8657969249)) (node (node (lf 1187857) (lf 15704342629) (lf 1187857) (lf 1187857)) (lf 2007221) (lf 6241869909) (lf 3506491)) (node (lf 3959644171) (lf 105565197271196) (lf 127008761233574) (lf 3457393)) (node (lf 127005875364007) (lf 99740291233316286277107722) (lf 1085497268139327664) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 126456320278586) (lf 13745036271623) (lf 13745036271623)) (lf 97318524526737) (lf 14832836821) (lf 3424519)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 35737953558581) (lf 1008927827197329564) (lf 3244363)) (node (lf 1279072873654468628) (lf 1630403) (lf 1117020816129425608) (lf 3506553)) (node (lf 32438747488267) (lf 14832738507) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 63225878454323) (lf 8120967257) (lf 3490079)) (node (lf 117110136348821) (lf 101717107974297) (lf 15101206689) (lf 3391835)) (node (lf 123708011454621) (lf 598087) (lf 129758144315562) (lf 85771570872336)) (node (lf 6862972516324592599178) (lf 1712209) (lf 1117027413064843444) (lf 15033172003))) (node (node (node (lf 1171471) (lf 14630559834) (lf 1171471) (lf 1171471)) (lf 133603213598867) (lf 1794139) (lf 3506479)) (node (lf 119307817394313) (lf 172627285393434) (lf 958565) (lf 3424615)) (node (lf 10773348927599370633250) (lf 5973286921) (lf 1974385) (lf 133050571571216)) (node (lf 1417357) (lf 123709085524113) (lf 136904768684216) (lf 102266258800686))))) (node (node (node (node (node (lf 286739) (lf 123156980039726) (lf 286739) (lf 286739)) (lf 1360113478899417126) (lf 1728595) (lf 208915800162412)) (node (node (lf 3154239499) (lf 133055537627226) (lf 3154239499) (lf 3154239499)) (lf 1482805) (lf 1558296054712582170) (lf 3309875)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 1892455) (lf 3211625)) (node (lf 1876149) (lf 15638077641) (lf 13577312604388730732592) (lf 95667712540696))) (node (node (node (lf 9666409167489381498887) (lf 128655075131446) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 35737416622121) (lf 6241820755) (lf 3195139)) (node (node (lf 114908697043081) (lf 16242221170) (lf 114908697043081) (lf 114908697043081)) (lf 170428060852262) (lf 53332555767837) (lf 3440961)) (node (lf 85232590957988797898440714) (lf 1441222253865271344) (lf 66528037642313) (lf 3391859)) (node (lf 1035923583015338118) (lf 1053954476615417994) (lf 63228563054643) (lf 95667980976156))) (node (node (node (lf 109960827576454) (lf 12885450816) (lf 109960827576454) (lf 109960827576454)) (lf 106114751766673) (lf 9003002018649834406036) (lf 3277077)) (node (lf 14161207443) (lf 66524816023607) (lf 1835226) (lf 3457359)) (node (lf 8117288054694580748428) (lf 1646787) (lf 1630362445917470794) (lf 3391869)) (node (lf 90068884478223274941366282) (lf 14832738445) (lf 66528306159669) (lf 11678277678))) (node (node (node (lf 13624369291) (lf 1597541) (lf 13624369291) (lf 13624369291)) (lf 92487031301390908245950482) (lf 66526963769429) (lf 3309861)) (node (lf 100615582834823) (lf 106115288703129) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 1008894837687255184) (lf 6912794631) (lf 7315742797) (lf 102264245534736)) (node (lf 3288703019) (lf 7583965257) (lf 13872528070710125199448) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 128654538260526) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 7718264915) (lf 1056889)) (node (node (lf 385039) (lf 126458870415456) (lf 385039) (lf 385039)) (lf 7852171285) (lf 14698569931) (lf 3473719)) (node (lf 1946378259) (lf 12953542813) (lf 1612345298024710182) (lf 3441003)) (node (lf 56628540153895) (lf 1663051) (lf 132507057856689) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 105565599039546) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 7852499029) (lf 3326211)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107859607) (lf 6241820701) (lf 3547567)) (node (lf 120407060603019) (lf 106115288670369) (lf 108807751488355205353373736) (lf 3178869)) (node (lf 3825606697) (lf 7315497035) (lf 1666395090623021106) (lf 10469531676))) (node (node (node (lf 1812062219) (lf 12885729344) (lf 1812062219) (lf 1812062219)) (lf 864788446912544912) (lf 22951952454) (lf 3375389)) (node (lf 10182981059645553156114) (lf 35737953542169) (lf 1585337444088905816) (lf 3359063)) (node (lf 2342926) (lf 1745097) (lf 130307900334283) (lf 3383707)) (node (lf 129204361732267) (lf 5436432399) (lf 8121131061) (lf 12885426211))) (node (node (node (lf 95117487743115) (lf 16107044931) (lf 95117487743115) (lf 95117487743115)) (lf 133602945179827) (lf 123709622493337) (lf 3244331)) (node (lf 100065692762246) (lf 864792845495992472) (lf 8634112179769926238370) (lf 3514795)) (node (lf 352291) (lf 5436416071) (lf 132507057873101) (lf 119856431841296)) (node (lf 7315234829) (lf 62128917192781) (lf 136905641238745) (lf 16107044899)))) (node (node (node (node (lf 1597579) (lf 102266795671606) (lf 1597579) (lf 1597579)) (lf 792729753094504590) (lf 102158438020455122562727954) (lf 8658034801)) (node (node (lf 95667176464522) (lf 136354475212896) (lf 95667176464522) (lf 95667176464522)) (lf 16443154611) (lf 1810525) (lf 3391803)) (node (lf 50031738724379) (lf 12953428125) (lf 127558852821190) (lf 3285391)) (node (lf 56628540137479) (lf 6107521035) (lf 132506990739632) (lf 15369175064))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 62126769446929) (lf 14832804051) (lf 3514795)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 121510733389981) (lf 3293509)) (node (lf 981870491076804746) (lf 614467) (lf 136905372803273) (lf 3375481)) (node (lf 32438747504683) (lf 7315628109) (lf 133605898215603) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 131954281152576) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 8120901717) (lf 3408159)) (node (lf 99516339658901) (lf 66524816023577) (lf 15101305041) (lf 3490135)) (node (lf 123705863938201) (lf 1876181) (lf 129758144512202) (lf 3506559)) (node (lf 129205167055019) (lf 183623811153934) (lf 134706483601589) (lf 1597603))) (node (node (node (lf 112711552966797) (lf 16643981379) (lf 112711552966797) (lf 112711552966797)) (lf 102816619585683) (lf 136904298930329) (lf 3408175)) (node (lf 1261056277933662216) (lf 1531963) (lf 827491) (lf 3342691)) (node (lf 1400995) (lf 7047094345) (lf 1080994218402152652) (lf 126453501706256)) (node (lf 15906218155) (lf 123709085556881) (lf 136905574121688) (lf 16643981347)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 96218677297294) (lf 981901281160872082) (lf 8657969217)) (node (node (lf 10035389090457605750792) (lf 15705350250) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16443154581) (lf 6241869901) (lf 3522875)) (node (lf 6107127819) (lf 1581121) (lf 1908841) (lf 3482023)) (node (lf 127005338427527) (lf 129207314784459) (lf 1990771) (lf 133051108442136))) (node (node (node (lf 9740205152083120300038) (lf 128655343566906) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 132503030849709) (lf 16443449557) (lf 3522823)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 1008927827197264028) (lf 3342667)) (node (lf 1279072873654468620) (lf 1663171) (lf 1117024664621449416) (lf 3539321)) (node (lf 58827831894059) (lf 15906480331) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 14631329882) (lf 10403045515) (lf 10403045515)) (lf 32439284424723) (lf 6510288921) (lf 3522847)) (node (lf 810733705035423890) (lf 136901614297269) (lf 123709622460577) (lf 3473755)) (node (lf 106113677861009) (lf 6912811079) (lf 1062978719843958954) (lf 9663963152)) (node (lf 8633859947400709554314) (lf 6510223437) (lf 2039929) (lf 15033720928))) (node (node (node (lf 25839664226311) (lf 15369715802) (lf 25839664226311) (lf 25839664226311)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3522863)) (node (lf 119309428007049) (lf 172627285327898) (lf 1876195) (lf 3457383)) (node (lf 1417379) (lf 14027399367) (lf 62129722695761) (lf 136349106503696)) (node (lf 1941677) (lf 132505178546321) (lf 1121530463204868280) (lf 105564793733166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677769774) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417102) (lf 6107603027) (lf 208915800162396)) (node (node (lf 122891) (lf 136354072559706) (lf 122891) (lf 122891)) (lf 3825639475) (lf 1558295504352788506) (lf 3359031)) (node (lf 7969822190145161576584) (lf 102816283967642) (lf 1612345848116297798) (lf 3309929)) (node (lf 125356406571170) (lf 14027399305) (lf 13577380161132188794928) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 7852433491) (lf 3227907)) (node (node (lf 114910844559497) (lf 16643981413) (lf 114910844559497) (lf 114910844559497)) (lf 170427993702438) (lf 6510321741) (lf 3473729)) (node (lf 102814874558611) (lf 12953526449) (lf 66528037642281) (lf 3424627)) (node (lf 1035927981061849222) (lf 1679437) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 109961364447366) (lf 13087801408) (lf 109961364447366) (lf 109961364447366)) (lf 132504104607917) (lf 5973368903) (lf 3490073)) (node (lf 12013756563) (lf 31339772715033) (lf 1843297) (lf 3490127)) (node (lf 19193348110) (lf 1679555) (lf 1630362445917470762) (lf 3416479)) (node (lf 90068884532266470469812234) (lf 15906480269) (lf 7852679253) (lf 12215148598))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 92487031319405306755432466) (lf 66526963769417) (lf 3326245)) (node (lf 83573018345606) (lf 136902151184565) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 1008911880453062800) (lf 126457260597442) (lf 7315742765) (lf 105562780467216)) (node (lf 7315234859) (lf 7584096337) (lf 13872528070710125199416) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 131953073193006) (lf 1597575) (lf 1597575)) (lf 97318524510351) (lf 6107586579) (lf 1056881)) (node (node (lf 96216999387275) (lf 128657893703776) (lf 96216999387275) (lf 96216999387275)) (lf 12416622771) (lf 14698569883) (lf 3506487)) (node (lf 1946378251) (lf 12550840477) (lf 128108608643239) (lf 3457387)) (node (lf 30239724199943) (lf 6107537483) (lf 132507057660081) (lf 119856968712216))) (node (node (node (lf 11208351879) (lf 12482797626) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 6241820693) (lf 3350935)) (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 100617327796375) (lf 6241755165) (lf 3178821)) (node (lf 120409073885339) (lf 106115221553312) (lf 136905372803303) (lf 3309941)) (node (lf 7046832169) (lf 6241787981) (lf 134706483716307) (lf 13087506460))) (node (node (node (lf 2885804043) (lf 15369502784) (lf 2885804043) (lf 2885804043)) (lf 1080969475564880044) (lf 22951903302) (lf 3391773)) (node (lf 86321931657363) (lf 66524816023605) (lf 1585337444088905808) (lf 3408215)) (node (lf 19193348110) (lf 1876169) (lf 130307900334251) (lf 3408255)) (node (lf 129205167038635) (lf 5436399631) (lf 112434528969722038816768052) (lf 12886237248))) (node (node (node (lf 112709673787531) (lf 16107724912) (lf 112709673787531) (lf 112709673787531)) (lf 102816485367955) (lf 136903762026649) (lf 3309867)) (node (lf 1253401) (lf 1116998273120780468) (lf 8929260084949279064226) (lf 3539297)) (node (lf 417827) (lf 5973286983) (lf 132507057873069) (lf 123154966773776)) (node (lf 11879686315) (lf 62128917192777) (lf 136905641238713) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 96768768688294) (lf 133605361361107) (lf 8658034785)) (node (node (lf 95667176464518) (lf 15435874405) (lf 95667176464518) (lf 95667176464518)) (lf 1515701) (lf 6510321755) (lf 3440955)) (node (lf 3959644179) (lf 105565599989932) (lf 127558852821158) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 7181262859) (lf 132506990543024) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 91882494582086001678942224) (lf 16443416787) (lf 3547567)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 100617260679318) (lf 123709890928797) (lf 3342661)) (node (lf 981886983751221386) (lf 680003) (lf 9150666052579048063176) (lf 3424633)) (node (lf 58827026571307) (lf 7315496973) (lf 134156727894226) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 133053792796736) (lf 5033517067) (lf 5033517067)) (lf 32439284441139) (lf 5973385241) (lf 3440927)) (node (lf 117108525703317) (lf 94300641405253634983526424) (lf 15101272273) (lf 3539287)) (node (lf 106113677893777) (lf 1026937276964864194) (lf 129758144512170) (lf 3539327)) (node (lf 129204361715851) (lf 183623811121166) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 918828891648401546) (lf 16644595832) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213631667) (lf 136903761928345) (lf 3440943)) (node (lf 101715631349911) (lf 32439015923739) (lf 860261) (lf 3359079)) (node (lf 1466531) (lf 5436416009) (lf 1067481769849749676) (lf 128652524994576)) (node (lf 1450157) (lf 132505178579089) (lf 136905574121656) (lf 16644333688)))) (node (node (node (node (lf 4764803079) (lf 12214640694) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1089990970752647314) (lf 8657838145)) (node (node (lf 88520417992841) (lf 16107044965) (lf 88520417992841) (lf 88520417992841)) (lf 1499191) (lf 51133398229021) (lf 3350935)) (node (lf 6107389979) (lf 1441222253865271344) (lf 66528037642343) (lf 3506545)) (node (lf 127005875298439) (lf 129206375243915) (lf 64329148555347) (lf 136349643374616))) (node (node (node (lf 9740205152083657170950) (lf 131953878499386) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783057) (lf 16443482325) (lf 3211529)) (node (lf 14161191059) (lf 66524279136309) (lf 995415378645057692) (lf 3359055)) (node (lf 10537361557) (lf 1728707) (lf 1925227) (lf 3187075)) (node (lf 58827026554891) (lf 14832771277) (lf 133605831098546) (lf 133051376877596))) (node (node (node (lf 11476787339) (lf 15033172035) (lf 11476787339) (lf 11476787339)) (lf 63225878470707) (lf 8120901705) (lf 3178789)) (node (lf 954862087250813074) (lf 106115288719513) (lf 1013430876934635680) (lf 3490139)) (node (lf 123705863905425) (lf 843847) (lf 129207784521898) (lf 10939924496)) (node (lf 8633913990596238000266) (lf 7583965261) (lf 66528306077785) (lf 1876003))) (node (node (node (lf 3154255887) (lf 126458467762266) (lf 3154255887) (lf 3154255887)) (lf 8929061901273753084066) (lf 50033349713947) (lf 3211569)) (node (lf 6789122479188201341064) (lf 1414162721943142426) (lf 1908965) (lf 3506535)) (node (lf 1482915) (lf 14564270279) (lf 62129722499121) (lf 85772107743256)) (node (lf 15906218125) (lf 132506252353681) (lf 8658002029) (lf 11677491246))))) (node (node (node (node (node (lf 1138823) (lf 15369355310) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 7718215763) (lf 208915800096860)) (node (node (lf 3154239495) (lf 15033213024) (lf 3154239495) (lf 3154239495)) (lf 3825639445) (lf 14832853203) (lf 3408183)) (node (lf 7969822190145161560200) (lf 12953542837) (lf 1612345848116297766) (lf 3342697)) (node (lf 1368103) (lf 15638143177) (lf 13577380161131920359472) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 133053121708086) (lf 10134560903) (lf 10134560903)) (lf 35737416622097) (lf 6241853525) (lf 3260675)) (node (node (lf 6493974569610265067656) (lf 16644874360) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 53332555702301) (lf 3506497)) (node (lf 120407060603027) (lf 12953526433) (lf 108807456308923179341512744) (lf 3506547)) (node (lf 3825541159) (lf 5436448843) (lf 1666395641519816754) (lf 102265050841116))) (node (node (node (lf 109961364504713) (lf 119859653066816) (lf 109961364504713) (lf 109961364504713)) (lf 132503030833297) (lf 188022394601542) (lf 3244315)) (node (lf 14161240211) (lf 66524279136297) (lf 53332555800657) (lf 3539279)) (node (lf 2342938) (lf 1745091) (lf 1630362445917274154) (lf 3506557)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 7852679221) (lf 12482723875))) (node (node (node (lf 7453250302387237781643) (lf 15436636262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816619602099) (lf 66526963769369) (lf 3309863)) (node (lf 100065759912082) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3440993)) (node (lf 1335331) (lf 109964519030918) (lf 7584194637) (lf 9664225296)) (node (lf 3288702989) (lf 6510223377) (lf 13872528070710125068344) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 133052584837166) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 7718199315) (lf 1056865)) (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 1482931) (lf 14698504347) (lf 3522871)) (node (lf 3959660571) (lf 12550774941) (lf 128108608413863) (lf 3506539)) (node (lf 56628540203047) (lf 7181279307) (lf 132506789224625) (lf 123155503644696))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 7852433429) (lf 3449251)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352135846) (lf 123709890978005) (lf 3195205)) (node (lf 120409073868947) (lf 1597507) (lf 132506789404873) (lf 3342709)) (node (lf 7046897705) (lf 7315529805) (lf 134706483716275) (lf 119857237147676))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 1080961229026328720) (lf 1777753) (lf 3490077)) (node (lf 99516071190675) (lf 35737953443865) (lf 1585337444088873040) (lf 3424599)) (node (lf 88521223381137) (lf 1745101) (lf 130307900137643) (lf 3441023)) (node (lf 129204227498123) (lf 5033746447) (lf 136905641320661) (lf 1597475))) (node (node (node (lf 95118293082253) (lf 16241279043) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 136904298930377) (lf 3326251)) (node (lf 1261056275853246472) (lf 1116994424628740248) (lf 8929278099347788546210) (lf 3162467)) (node (lf 811043) (lf 7047028807) (lf 130307900154029) (lf 9664503824)) (node (lf 1417387) (lf 62128917192721) (lf 136905641107641) (lf 16241279011)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 96768768688270) (lf 133604958691475) (lf 8658034753)) (node (node (lf 95667109314694) (lf 15436914790) (lf 95667109314694) (lf 95667109314694)) (lf 16443187381) (lf 53332555816989) (lf 3473723)) (node (lf 6107127827) (lf 102266662387868) (lf 127558852591782) (lf 3441009)) (node (lf 100617059360903) (lf 58829979607051) (lf 132506722107568) (lf 128653061865496))) (node (node (node (lf 7305658333200028598407) (lf 15369453626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783085) (lf 14295916693) (lf 3383707)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 123709890863261) (lf 3162443)) (node (lf 1286173) (lf 811075) (lf 1080992019110461640) (lf 3449251)) (node (lf 58827831877675) (lf 14027432139) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 11476770955) (lf 136352327729216) (lf 11476770955) (lf 11476770955)) (lf 63225610018867) (lf 6510288969) (lf 3473695)) (node (lf 117110136316053) (lf 106115288719541) (lf 15101272225) (lf 3359067)) (node (lf 123705863938193) (lf 1630279) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 129205167022219) (lf 183623408467982) (lf 1103514964915290292) (lf 14631067738))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945163411) (lf 1008925627771322520) (lf 3457327)) (node (lf 119307817394327) (lf 172627285393450) (lf 893029) (lf 3408231)) (node (lf 1859747) (lf 7047159881) (lf 1080994217999302828) (lf 131951059927056)) (node (lf 15906250925) (lf 132506252353737) (lf 136905573990584) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 15369420854) (lf 2617368583) (lf 2617368583)) (lf 35737416622125) (lf 1744981) (lf 3162371)) (node (node (lf 114908697059465) (lf 16108003440) (lf 114908697059465) (lf 114908697059465)) (lf 1396146674501828646) (lf 6241869853) (lf 3375425)) (node (lf 50031738707987) (lf 175930450911288) (lf 62129454243913) (lf 3539313)) (node (lf 819750800901554310) (lf 129207314768011) (lf 64329148555315) (lf 10469269532))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 14832803989) (lf 3326217)) (node (lf 10403111059) (lf 35737953558569) (lf 1008927826794610844) (lf 3408207)) (node (lf 14832378013) (lf 1859779) (lf 59930565173323) (lf 3219847)) (node (lf 58827831861259) (lf 15906513101) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 13624270987) (lf 15033983072) (lf 13624270987) (lf 13624270987)) (lf 63225610002451) (lf 5973286937) (lf 3195173)) (node (lf 954862087519248530) (lf 136902151184567) (lf 1859683) (lf 3539291)) (node (lf 123708011454617) (lf 581639) (lf 1941613) (lf 95667175669776)) (node (lf 8633913991695749628042) (lf 5436448785) (lf 66528305946681) (lf 1335397))) (node (node (node (lf 139279) (lf 128657491050586) (lf 139279) (lf 139279)) (lf 8929043885775664726162) (lf 1558296054712647754) (lf 3162419)) (node (lf 7969714099905612644488) (lf 12550824107) (lf 1941733) (lf 3539303)) (node (lf 1482925) (lf 15638012103) (lf 13577380161132188991568) (lf 10200834072)) (node (lf 1433647) (lf 1008921229187940496) (lf 7852630109) (lf 13087653934))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f63b6822b1005 0x22fe11582330ff5 0x22fc3af82290ec9 0x23061f283d0917f) (w 0x161a461c38106a9 0x1d2c37a48c5917e 0x19463a58650918f 0x1cdc33a48c98d3e)) (q (w 0x147444946758df2 0x1d2c34f48cb9116 0x233e08e8146919b 0x1a9a354c6350d51) (w 0x234632c83230c66 0x1a8c469c7370e69 0x1c5e39b871691ab 0x19c246bc4e90a25))) (q (q (w 0x1cdc37346718e96 0x179c267873511b3 0x236e28e85e28e6b 0x52c46ec6510dc5) (w 0x18dc3a4860891bf 0x238e3a5873291c3 0x1d22472c74b0dc5 0x182437188e78e96)) (q (w 0x1cca475c4cf11d3 0x147446d8505118e 0x23b631886fa918f 0x239c39948ef8a16) (w 0x230a478c60911cf 0x1d2c38a48f3876e 0x18242c3874911eb 0x23e637184ce91ef)))) (q (q (q (w 0x86a47dc6350cb5 0x63c10148fd83a6 0x38c0cb82b291ff 0x240e33887149203) (w 0x1822482c2290645 0x196431989078ea6 0x182431a87549213 0x19dc38d86569217)) (q (w 0x243e1ab8446921b 0x244619d833f0aa5 0x2312489c11d0291 0x17842c349158a3a) (w 0x5d413c8018922f 0x197439e867e9233 0x1762131c17904c6 0xa4022467f852e))) (q (q (w 0x247647a86f49237 0x247e10b805f0ab1 0x24860e5823b0ada 0x9ea491c69f063d) (w 0x66428a4925851a 0x24a623985f8924f 0x24ae19088c90295 0x41a496c2e30309)) (q (w 0x1d14372492f88e6 0x18dc3a049318e86 0x24d637586e89267 0x1c6c36149378d4e) (w 0x18241ea87511273 0xba423985fa9277 0x17ee27e8501114e 0x19e449ec6eb0d89))))) (q (q (q (q (w 0x18be3178688927f 0x1a263a187450d41 0x49e093812b0031 0x1b8c4a0c74b0dad) (w 0x251631986989287 0x194c4a3c7450d25 0x25164a286dc9293 0x20bc3e481271061)) (q (w 0x216c3eb80189297 0x4b409281290faf 0x25043a0494b9296 0x21143e680189283) (w 0x1f6c42f80188f9b 0x20bc3e480188fb7 0xcb40fa83168f93 0x253e31686b4929b))) (q (q (w 0x18224a8c6650682 0x242c34749538e9e 0x25560cc82149217 0x624abc6310ced) (w 0x1d2c34247e18fc2 0x235646a85e692b3 0xa8c4adc6330d19 0x1cdc367495d8cb2)) (q (w 0x112c4b0c65512bf 0x25963a586ca92c7 0x18bc32a49678e66 0x19644ad82a492d3) (w 0x624b6c25d12d7 0x1d423e2c8170f8a 0x25be30486770e36 0x18d433d4971840e)))) (q (q (q (w 0x25ce36a82070cf7 0x112c4bac95f0d81 0x72410b497787aa 0x25ee0cc82b492f3) (w 0x25f640d84591051 0x1d0a4bfc9650dc5 0x18cc32c49818e8a 0x260e46686ca8c67)) (q (w 0x206c42482c31125 0x1a4439f865e930b 0x8dc0c2469182f2 0x26264b18144930f) (w 0x19924c5c6ad0681 0x1ad4316c1790c5a 0x612143c341050e 0x17dc28086658ba2))) (q (q (w 0x14042db498d82e2 0xc824c8c4fb131f 0x7443ed4937926e 0x74c10a49939006) (w 0x265e0e98558932b 0x1a1a4ccc95f0895 0xa9417c899b928e 0x267e2748554933b)) (q (w 0x1b8c4d0c74b0d79 0x26963a286d89347 0x13a42de49a78d9a 0x184430588569353) (w 0x24be174892e9357 0xf544d6c9390cad 0x183c3058892935f 0x184c30c88929363)))))) (q (q (q (q (q (w 0x26d647686d09367 0x7d42fb82990309 0x5c40ba82ae936f 0x11cc2fd89b71373) (w 0xb740af832d0bb6 0x26be4d7814a8bf7 0x19dc31886570295 0x26de14782ae8cef)) (q (w 0x1b024ddc9630295 0x26dc4c349bd8e6e 0x145a4c3c9b90332 0x66410d49b78332) (w 0x22b4205887c9373 0xc844668748937f 0x74410d48cd8c12 0xce419f85189383))) (q (q (w 0x271628e85089387 0xb52468c8d10295 0x6216ac8a50d22 0x2232348c7c30ffe) (w 0xa4406f49c789c2 0x272e25981429393 0x273627d85010b69 0x81a4e7c1d1042d)) (q (w 0x15c42c849d18cee 0x68e0b881a293a7 0x16542c983830a71 0x275e375875293ab) (w 0x24240a549d98cb2 0x223c30a88b893b7 0x14042fa49b39366 0x9cc15849dd89fa)))) (q (q (q (w 0xe1c2cb49df81c2 0x18c438c49e18702 0x18c2ac84ee93c7 0x116440849e58026) (w 0x1ec424f887693cf 0x7bc0fd855893d3 0x13fc1df857693d7 0x27be0dd82fa93db)) (q (w 0x1c924f8c2270645 0x27ce34a87258e6e 0x27d602b805d014d 0xbb24fbc74b0e41) (w 0x63c43e49f982fe 0x24cc39049fb9032 0x24ce14a83168e43 0x6124fec4ff0ae9))) (q (q (w 0x1cf430f49ff83da 0x5e4002865d1403 0x6d60da81bd1407 0x1bda0dec7450e45) (w 0x214237bc7230e8a 0x12502c8b50586 0xa8230fc6210c3e 0x180a310c6370d0a)) (q (w 0x266c15246378b7e 0x772342c25d05ee 0x1d143394a0783da 0x1e72505c6931413) (w 0x682506c2c10586 0x6ec40841a182e2 0xb0c3fd4a0f9082 0x18d434d4a118fee))))) (q (q (q (q (w 0x1a6e2af86068c6b 0x13b2509c18f0a15 0x1a2a276c17709f6 0x18c2ae4a158c62) (w 0x157c3014a1780c2 0x17402f855c9433 0x23d647a86bc9437 0x18c638c86310d49)) (q (w 0x21d24cdc99b053d 0x1c8a50ec8450586 0x1c6c38647239412 0x7bc0fa82169413) (w 0x285650a86fa943f 0x1c22510c25d05f1 0x18d417b47098e8a 0x240e48182049447))) (q (q (w 0x1ada512c51b0a09 0x89c3bb4a278e7a 0x7fc1148a29901a 0x28a645f8a289457) (w 0x1c52516c5610c0d 0xb2442b4a2f92ca 0x28ce2b085849463 0x1af251ac7370df1)) (q (w 0x14e42c848e391c6 0x28e62378354946f 0x214251dc37d06a9 0xa5c2eb4a3d8ab2) (w 0x179a51fc5f30bf2 0x28541514a4188c2 0x16fc2f94a158a12 0x291614682ea9487)))) (q (q (q (w 0x151a523c5370be5 0x255c1024a499412 0x7ec4f64a4b8d2e 0x1e2c3c08018949b) (w 0x293e14a832c8f03 0xd040028a010d59 0x2946147827a9403 0x294e12a825b1405)) (q (w 0xd5252ac30b0979 0x140451f4a5787ee 0x9d415a4a598be6 0x297628d85f494b7) (w 0x5e252fc2750609 0x7d4196495192a2 0x298e14c831894c3 0xd9a275c4fb09d5))) (q (q (w 0x24dc2654a6586fa 0x12e41a784ba926f 0x12ee1f784ce8973 0x16d2533c6eb0e39) (w 0xf0c0554a69887a 0x7ac4a843c3877a 0xb34168842f076a 0x4e409d86050c0e)) (q (w 0x1a7c3258741063e 0xed613a85bc83d7 0x194a325c2690561 0x25240a44a6b8e8a) (w 0x179a537c2f914db 0x1704473c60911ce 0x29ce47484ca94e3 0x182423f89a50e99))))))) (q (q (q (q (q (q (w 0xe341c98a0094eb 0x185c08881ea94ef 0xe0c1bd851683d7 0x29ee27485b494f3) (w 0x29f60a3894905f5 0x25a40a54a7f821e 0x184418f4a818542 0x185c46a831e9507)) (q (w 0x15d61e0857491ab 0x165a542c5610a85 0x25fc2674a878a5a 0x1b62544c44b12ff) (w 0x10145004a6b94d6 0x1d443044a8b881a 0x1bec547c71b151b 0x11c423583549523))) (q (q (w 0x2a5628d85969527 0xb4c19185e9043a 0x28e62348a38952f 0x120a52bc3f114ad) (w 0x15d254cc3910222 0x15d62cb859103ee 0x1c36386871b0db5 0x51a54dc8dd099d)) (q (w 0x116c4b14a9d821e 0x940224a9f828e 0x120a550c0b1015a 0x250c2654aa3892a) (w 0x27640a449438902 0x2a9604589d98c12 0x16da533ca670dd1 0xfb42bf4aa784ea)))) (q (q (q (w 0xf9426643ed8a3e 0xa9c2fc85d88a3f 0x16d42de8293033e 0xd2c1bf841b0a2a) (w 0x2aa6274836714ca 0x614555c56d0a75 0x2aaa556c5d30b9e 0x9ac15381850bee)) (q (w 0x2ab42da85b70862 0x1ffc20d4aab86aa 0x16f414985d8955f 0x14c45578ab18b6a) (w 0x14640cf8aab0696 0x1ffc40387c30a26 0xe7c1ce8aa909d2 0x201c3e1855d0aaa))) (q (q (w 0x2aa600784e90ffe 0x16f40eb85d304f5 0x1f0c2748aa90b6a 0x94c2dc4aab801e) (w 0x242e48582a0955f 0x2ace26789a307a1 0x256e150895b0da5 0x27c05181cf00cd)) (q (w 0x10fc06b84dd030a 0x19e235815d0202 0xf5c06bca8f0d85 0x24b64f5892c887f) (w 0xbb414b828d0b71 0x16fc557492d925a 0x1ccc34685e70542 0x1b2c369874b0dd6))))) (q (q (q (q (w 0x20241ae84610896 0x1fdc3c182c91556 0x2ad64848146955f 0x276a55bc9ad0295) (w 0x2aee3af8ab980fe 0x2032033c92d00cd 0x24b61ec83e90b2e 0x201c3e180670085)) (q (w 0x51c4b482a080cf 0x16e4088825312d3 0xadc06a84410f46 0x2aea55ec10501fe) (w 0x11ac0338abd02ba 0x176c00784c301d6 0x19e4008aaf0fee 0xa34557c56d0309))) (q (q (w 0xa8255ec5f7148e 0x141428d85f5056e 0x1b4c375868d0dfa 0x94c3fb8abf8896) (w 0x137c55e844f06ba 0x1f0c2e785b50b72 0x132a560c809100e 0x279c22586cf11b2)) (q (w 0x1244401849306ba 0x204430580670982 0x19e55588091582 0x51a46cc3050ff1) (w 0xf942bf4ac19536 0x2af42278abe9587 0x1f0c2e785b904a6 0x2afe3fb8809100e)))) (q (q (q (w 0x4244b1c963028d 0x120a563c9e7158b 0x2a2c53b83d1075a 0x22422e840d1593) (w 0x1b740a6844b089a 0x1bac32c86c50da6 0x200c2608801120e 0xd7455f8811158e)) (q (w 0x107c40287c10ffa 0x157426f81090092 0x2aac404806700c2 0x20441ae8abe8093) (w 0x157426f80490c16 0x2aac404806700c2 0x19e0eb8a5e8093 0x16d40e785d30309))) (q (q (w 0x201c3e184e91552 0x2aae1f084ce839f 0x130a55fc49514e5 0x2af451c84390922) (w 0x201c3e185cf0b72 0x2b1e0e787ff069e 0x1314565c4790985 0x12442498a72959b)) (q (w 0x2b3e4f38acd1002 0x2b46355865b028d 0x2b4e304811d0eaa 0x2b3c40184c11002) (w 0x1240338ac70ff2 0x200c54f878280cf 0x16e455e8a3908da 0x1ffc40387c30b9e)))))) (q (q (q (q (q (w 0x20241ae8109069e 0xd745624ac7839e 0x27ac0c24ac593ce 0x2b5613a85b90ba6) (w 0x2b5e3758659119d 0x2b5456ccad30ff1 0x2b1440184c11002 0x73c40488070f86)) (q (w 0x1260248067158e 0x28e4033c60f1005 0x20442e785b9157a 0x73c0248ac58c16) (w 0xd3c3ff88070f86 0x73e3a686088093 0x2b563a18ac78e8a 0x20443058adb8c06))) (q (q (w 0x152c2da85bf0b9e 0x1b4a024c55f0092 0x275e225860913ae 0x20242278add86ba) (w 0x16e42748abd15bf 0x1f0c40385cf0b6a 0x16f42a6830495c3 0x1174564454d9232)) (q (w 0x112c22680850112 0x1b6436786c3029a 0x1d1439b871b0cb6 0x1d343a787510d56) (w 0x2004304811d0eaa 0xd7456788030982 0x1f043fe854d0ff2 0x64059841f100a)))) (q (q (q (w 0x202440887c30ffe 0x2b2637284ca8a9b 0x1e8c567c4a914e5 0x279c5668801024e) (w 0x2a2a093c7ff0f86 0x22422e86010936 0x112c2268741010a 0x1964369874b029a)) (q (w 0x241c30486eb0e92 0x49c40184c11002 0x3142dc85bf06ba 0x1ff4404854d0212) (w 0x642af88050f82 0x20443e187ff0092 0x7cc0ec412795c2 0x15362de855d1232))) (q (q (w 0x1ffc40387c31589 0x13a40938659869e 0x1f0c3ff80490a9a 0x1d3c4f38998824f) (w 0x20242a6c35d0c12 0x182c1d084c11006 0x152c2da85cf1022 0x1241a781270ffe)) (q (w 0xd9c55685128093 0x49c2a585b50092 0x1263ff88070f86 0x20042488109153d) (w 0x1e0c1ae88031596 0x2af451c846d0872 0x201c3e185cf0b72 0x49e404834f0ffe))))) (q (q (q (q (w 0x26663a187450e99 0xd0254fcad50c01 0x2af61ed86b58d6a 0x2b163a187451591) (w 0x1ccc46d8aaf1019 0x174c30487490e96 0x2b2640387c30b7e 0x13740fe84b500ed)) (q (w 0x1d7c0ae803f0152 0xf5c1ec807900fe 0x10343c18a7707a2 0x1134227845d08c2) (w 0x1bac36286d30896 0x200c2608801120e 0x49c408835d0a9a 0xd3c40287c10ffa))) (q (q (w 0x12400d8007083e 0x1ffc1d040779012 0x2b2440840a9869e 0x200c4f385b50b9e) (w 0x16d42e780a90982 0x1c40480770a96 0xd428a40778092 0x16d455685130153)) (q (w 0x196403b412789d2 0x201c3e18049024e 0x1de54885048093 0x7f640681278a3a) (w 0x181a32ccaaf148d 0xf6426646898d12 0x2a462c485f28d8b 0x1412556c1f30ab9)))) (q (q (q (w 0xf9448ec57f123a 0x1bac3694aaf8a3a 0x18244cc86069593 0x2b8624f87a29333) (w 0x182417e86350ea9 0x1bb43548a8285fb 0x1a3e355868e95c7 0x17da572c2c91215)) (q (w 0xa342fb4ae785c2 0x112c38d86d095d3 0x15fc53384c895d7 0x2bb615b832c94cf) (w 0x1d0e3a287430c0d 0xa92181c30303b1 0x28e44014aef8d1e 0x201c4068a470c32))) (q (q (w 0xcc1594af18ffe 0x2a3c38c4af3806a 0x236a547c57f0e33 0xc40d14af591e2) (w 0x113257bc2af0562 0x1b3c300814708f6 0x1aac39b87410cb6 0x1d243aa874f0e96)) (q (w 0x2be62df865b8c12 0x113c4eb4afb8b6a 0x2bfe4038afd948e 0x16bc57f81271021) (w 0x20343068afb09be 0x2bac37d41279012 0x49c57c85b88df7 0x2034306855f06ba)))))))) (q (q (q (q (q (q (q (w 0x1241aa856b1012 0xc0a093c8070ffe 0xc0e2de855d00c2 0x146c3a78a350a09) (w 0x16bc57e4aeb8c12 0x2be6406860d100e 0x204457c86650b71 0xd7418184df155e)) (q (w 0x200424884c11006 0xeec2af87c3024e 0x2034306856f0782 0x1241aa856b1012) (w 0x612093c8070ffe 0x13a42da85bd0526 0x1241aa856f024e 0x1263ff88070f86))) (q (q (w 0x111a093c435148d 0xf941ae857f145e 0x116c55f43038c32 0x279c28e8302945f) (w 0xd7422343039022 0xf944bf8446957f 0x19963328a4692ff 0x1d4e3a9860d0c11)) (q (w 0x49e1aa8a39024d 0x1e0a478c8f10bd1 0x1cf43564af982ba 0x172427383410dde) (w 0x15fc46d850507c6 0x1bac38a87330dfa 0x111c36586d30e96 0x279a365c35d0a3a)))) (q (q (q (w 0xd744bf844f0cca 0x100c40387c30ade 0x203430c88090092 0x10d452383028ccb) (w 0x201c33283550862 0x124201855f0ffe 0x1412181c80d1012 0x204426f86658a3a)) (q (w 0x16fc2278a470b6e 0x1b3c37c8603088e 0x1d3c3a587370e82 0x106c06486090e92) (w 0x157c3ff8807069e 0x130440680490806 0x2024181880306ba 0x1b3c38b857e92ff))) (q (q (w 0xd74365844707ba 0x5743af46cb8a3a 0x1c5e1ec892d09ba 0x157435e838b07a1) (w 0x247438a84df0e96 0x11843c187170afe 0x15dc0fb81f30d96 0x201c40287c10ffa)) (q (w 0x14741ae855f0a7a 0x10cc4088535101a 0x25fc1aa81270862 0x100c2cd87ff100e) (w 0x202418188030092 0x1122093c80d0c1a 0x1b3c226430392be 0x18243a785358e6e))))) (q (q (q (q (w 0x1b2e201835d0d7b 0x196238bc8090092 0x20443fd85f705ca 0x10d438b860b0c22) (w 0x49c2b583550862 0x1243ff88070f86 0x196606182b0824f 0x61238bc38b0ab9)) (q (w 0x10d42e883550ade 0x24b60ec855c923b 0x25fe2e8826b0b6d 0x16da358c6b10681) (w 0x2bee27480c9123a 0x15741d080071551 0x106c1a7857703e6 0x49c274847915f6))) (q (q (w 0x1f0c40387ff0092 0x61414785b69553 0x12409384e9123a 0x15bc3e188070ffe) (w 0x2aa4400841506aa 0x247602487ff100e 0x144c28a803506cd 0x144a57dc51b1553)) (q (w 0x47417d4afd8a76 0x1a4e563869295ff 0x14ec5544ac785f6 0x49c274891d0ffe) (w 0x14b42f9491d900e 0x24b61d0892c9603 0x1c1b3819f0a31 0x614135826f125a)))) (q (q (q (w 0x105421a85b709d2 0x24742b6856b06aa 0x1243ff88070f86 0x1322024c12709d2) (w 0x1b8c266412791d2 0x247630487490e96 0x113c539492d892a 0x2c161f2891c9607)) (q (w 0x17e2583c5bf0c09 0x55c3af4b098a6e 0x2c3603f875e9617 0x2c3e2e8826b0b71) (w 0xddc588c4df0a09 0x2241c58a770aa6 0x196a589c3d507a2 0x1bc427385050af6))) (q (q (w 0xf8c1a086b30dc2 0x113420684051626 0x16fc36786f90d86 0x1d4452387370e36) (w 0x275c304844f0e9e 0x112a1f1c35d0a7a 0x2c2c26e457b889e 0xf8a32dc3d907d2)) (q (w 0x166c40287c10ffa 0x201c3ff8355074a 0x2024024880d0c1a 0x1adc027839887c7) (w 0x1b0c39e88c107aa 0x1d441a0871b0d5a 0x275c304845708a2 0x14f440287fd07ca)))))) (q (q (q (q (q (w 0x20241ae880d0c1a 0xf8c40084c11006 0x201c3ff8355074a 0x1ab6359834087c7) (w 0x198c28286e106b6 0x6ac2da817909be 0x161c2df85c90b96 0x1bf438e88db0bd2)) (q (w 0x15a437486eb0e72 0x14743098a670992 0xb4c3c1435b87ca 0x16fc26f85b48d6f) (w 0x1ccc37c88db0a0a 0x1d243a7874b0e6e 0x184c304851d0c26 0xd044a786688d9f))) (q (q (w 0x1ba61ae80768cd3 0x1da39cc2d3063d 0x1acc37086f109ce 0x1b3c22e84530682) (w 0x20143e087fd06ba 0x184c1d2853d0b36 0x202440688110a3a 0x201c3ff835507c6)) (q (w 0x142c0d4852a80ef 0x183c53941a98a0a 0x1332359c49507c7 0xf9c03f83d31346) (w 0x91c2ac875f0716 0x1f0c2ca818503da 0x2ba42dc46cf900e 0x24b41ec86cf0ba2)))) (q (q (q (w 0x125430786b3089e 0x1b3e401804900ee 0x17443a4c28f0b71 0x27fa4a7c245030a) (w 0x137c2da85550ba2 0x1d3c39b86f90a0a 0x253c3fd86110c12 0x16442ca835d0a36)) (q (w 0x1243e186cf07e2 0x201c3ff83551012 0x185449646cf80ee 0xf6452b88031022) (w 0x1ffc02486cf146e 0x1642367c077100e 0x195c0a4474f95d6 0xf544ffc6c30e36))) (q (q (w 0x1d7c0848ae980fe 0xf641de83f50922 0x200c1ae860f0e9e 0xe6c2a984df0982) (w 0xd5403b86cf1002 0x202402487ff100e 0x1b3e19087fa80ef 0x1ba236ec6eb0db9)) (q (w 0x200c51c85f30a36 0xd3c3ff8807159a 0x1dc2e785b509be 0xc4c06d46e99012) (w 0x61426984430176 0x253c14682e90b2a 0x200c3fd8a390bee 0x201c3e1860f0c22))))) (q (q (q (q (w 0x173c2dc834f0ffe 0x1d3e2e7834f15e2 0x291c1f2844f1511 0x20241ae8807101a) (w 0x164437e8a24929f 0x2a2436983d90dd6 0x17ca369c44f0896 0xd744a786d315d6)) (q (w 0x1ba440084c11006 0x173c2da84df0e9e 0x1b4e03b88090092 0x236a0fec1fd1011) (w 0x299a374c8c111c6 0x2b8c265474f8ace 0x154c03283a091c7 0x1a4c17c494f8aaa))) (q (q (w 0xd6c1f2874e8d27 0x17fc463435b8a3a 0xd6e1ae835b155e 0xf5237cc9bd0df1) (w 0xf643af86c300fe 0x1d4451b83fd0e36 0x201c0fec60903fa 0x2032361c8110c16)) (q (w 0x20143e087fd06b6 0x20242da84df0c16 0x133c47286f48e37 0x20242c9851b0a0a) (w 0x28dc1ec8a888deb 0x1b0c40189e70e36 0x182c404880706ba 0x1b4c2da84df1022)))) (q (q (q (w 0x137c0fe46c38092 0x201c260894f06ba 0x7f640488110ffe 0x1ba426f838b0aa5) (w 0x2aca1adc35d06b6 0x612374c5530716 0x1ba426f86f5048e 0x203451b83d907fe)) (q (w 0x1f043fe835d06b6 0x202440388050f86 0x174c0fe880313ce 0x204430586c30b7e) (w 0x1b4c0248077069e 0x20341f2892c80ef 0xd6e28d859283fb 0x2302361c35d07a1))) (q (q (w 0x7bc0ec46d386ba 0x154c03286e985fe 0x1dc4cf84e90b7a 0x164203bc7c30092) (w 0x44424046f58a5a 0x18243a687450db2 0x1d2c3a086048db3 0x44436bc4810dae)) (q (w 0x1d2e03f81488e37 0x1d361588031055d 0x156418280630741 0xff458683d48e9f) (w 0xb7c2fb475187b2 0x202436580768f87 0x13b619f84ec8d97 0x13aa463c0bb1391))))))) (q (q (q (q (q (q (w 0x5d414044eb82ee 0x67e0b8819e8503 0x175a20dc33d0835 0x5dc27745d78a02) (w 0xd9619c836489df 0x9fa1b3c33906cd 0x5cc0ec427f82ea 0x7760b981dc83b3)) (q (w 0xe820edc17303b5 0xcf420e43a18676 0x6960b881a4883b 0x9ea13ec17504f9) (w 0x140433f427b82ea 0x176628085d88cff 0xe8a0efc17303bd 0xcec47943a38676))) (q (q (w 0x23ce27e853691cb 0x15da29dc4fd0a75 0x13fc2b9457789fe 0x14e627e85388ae7) (w 0x28a2492c1751249 0x5cc50349bd8636 0x281e19c8a649393 0x70a374c1750dd1)) (q (w 0x184c46d41c382d6 0x149e27a852691b7 0xe62514c61d099d 0x5ac0e243998666) (w 0x14a627a8528838b 0x1732295c4f50a55 0x5b413245cd89f2 0x104e19a841284cb)))) (q (q (q (w 0x6520e0c16b0381 0x5bc272419582d2 0x138e0b784e289cb 0x24ba273c16f09cd) (w 0x5d4528492f82be 0x12ee30c84ba94a3 0x261a131c16d04c5 0x1fcc16a4987864a)) (q (w 0x27960bb89e485ab 0x29da0dac16b0369 0x187449b4a658666 0x299e19a8a8a926f) (w 0x1253bc6111199 0x18ac00246298c52 0x188e31180048c57 0x12312c6250009))) (q (q (w 0x18e401140058c4e 0x8e31d80228c4f 0x5e231cc65d02f1 0x19840bc463b8cbe) (w 0x5e633181788cbb 0x18221a0c6af0681 0x1d1432646098eaa 0x189e39b86268c9b)) (q (w 0x193a322c6eb0c89 0x1aac011464f8dd6 0x197e39e86ee8047 0x18ea311c73f0c45) (w 0x1cfc1a0463b8e7e 0x189639886248683 0x1ac232ec7310cb9 0x1c4c00246618e62))))) (q (q (q (q (w 0x18a63708628800b 0x18fa331c6e10d59 0x1a74324463f8d3a 0x19be34e866e8c93) (w 0x62315c69d0c55 0x5f400c417182e2 0x5de0bb801882fb 0x620b3c1670031)) (q (w 0x5d400c417382e6 0x5ee0bd801882eb 0x6234ec7d10031 0x1f9400c46ab8fbe) (w 0x1abe3f880188d5b 0x62358c7ed0031 0x1fd400c46e18f42 0x1bbe3f480188dd7))) (q (q (w 0x61200cc75d0031 0x440c2400b8016 0x5600a81848023 0x13920c2c7d30309) (w 0xcdc27144e5866e 0x139e19b84e689c7 0x138a272c4f309c9 0x13cc27344e389e6)) (q (w 0x1c4e43287e089cf 0x13ba398c33f09d5 0xcfc0bb44ef89f6 0x59e3e7816682ef) (w 0x1aaa197c32f0d39 0x21940c2469d90c6 0x1aae43386ac830b 0x1ac2356c8710d5d)))) (q (q (q (w 0x1eb437046af90da 0x1b8643a86ea8d63 0x62375c8690ddd 0x184418e40198ed2) (w 0x1cde30989148ddf 0x141239ec06113c9 0x137c226873f936a 0x17cc28d894f06ba)) (q (w 0x100c365860b1022 0x10d440484150862 0x1ffc024807706aa 0x114c3314745900e) (w 0x1d76223875588ba 0x16dc0f685d10029 0x23b428284df0aaa 0x164428d844d0da2))) (q (q (w 0x20341f88595146e 0x3241ae86cb0c1a 0x100c02488070836 0x1d141a7880900ee) (w 0x32420d46cb8982 0xa5c0f780148e8b 0x16dc28c819f0562 0x2406180c906ce)) (q (w 0x13041d0834f0836 0x13a44cf855300ca 0x201c02480770d96 0x1e861c886c28d97) (w 0x1afa3d6ca8d1272 0x260430147cf934a 0x4400581748fa3 0x1f7e1c884848fa7)))))) (q (q (q (q (q (w 0x2a0a3a2c7450b6d 0x26940e747e185a6 0x1fa61c88a748fcb 0x2a023f6c3c10b29) (w 0x2b5430247f180fe 0x76a431c4930feb 0x31c48ac30503de 0x238434f49b5801e)) (q (w 0x28de354832093cb 0x161253ac7190b09 0x26d420d46318c62 0x2a2e30588109503) (w 0x44454c8a6b028d 0x2ace5358148955f 0x51a341c6290d05 0x18344064acd8c66))) (q (q (w 0x1fc0a54aeb87e2 0x2c4e3aa81789617 0x51a4bac97507ad 0x10cc5344b158222) (w 0x16dc21a85bc8867 0x1fec3f08782886b 0x20443af816102ba 0x173c1ec807f09ba)) (q (w 0x16d43d083d70876 0x2a34201869f1272 0xe4421986bd11c2 0x2a643d147e186ba) (w 0x13044008493096e 0x299c1b8844a94d3 0x1e841eb80850112 0x2a3448389391592)))) (q (q (q (w 0x1f841aa83a50d7a 0x13ac3e08805100e 0x20241ae83910ffe 0x1b2c40584c11002) (w 0x2c5e2e78a8a8fc3 0x14d63a885350d81 0x5843fb87f10ebd 0x1fea360c2b705be)) (q (w 0x14d426e86c10c22 0x182c4088af10bee 0x2c5c2da84030862 0xd54219843504a6) (w 0xd743ff84eb100e 0x14d63f086cb1012 0x1b061eb82491619 0x184449c85950ff6))) (q (q (w 0x29a430686db101a 0x130440083910782 0x20241ae86cb1016 0x1d463f0853515d6) (w 0xd3c40385db1561 0x2bc64ff83d68fe3 0x1d7c3d1807f0222 0x1b0258bc16102b2)) (q (w 0x17ac36885971272 0x1fec58b84dd0af6 0x20443068611101a 0x1ffc27585b50fe2) (w 0x202c26088010722 0x2bac404835d0d96 0x1b063a887e10a6a 0x47422689a70909))))) (q (q (q (q (w 0x106c06489b50ff2 0x14d41a786c10806 0x1304400839106ba 0x14d6365880b1012) (w 0x1b0648386dd1531 0x27f23a8c11f0381 0x1f862c8859703ee 0x20345428a091519)) (q (w 0x1d4430f47f19016 0xecc331898b0cda 0x1341af835903ca 0x150c2a4847f090a) (w 0x282436e83d307a2 0x201454689071272 0x1361c887c10ffa 0x50a3a8c1170c51))) (q (q (w 0x22fc2c249b580ae 0x2c6645f8320962f 0x44c30389410905 0xd5c57e4941893e) (w 0x1fc449e84df07a2 0x2c0258dc807120e 0xd645004b1d8b9e 0x2c341e94b1f86be)) (q (w 0x2a12590c3d907fa 0x1e8c26f8a990e1a 0xe4424984b50866 0x17cc28d8a8e8e1b) (w 0x20342b08b1b0b9e 0x127c5574b1b9016 0x1c3458d865b0f46 0x201c1aa8535101a)))) (q (q (q (w 0x130440083910ffe 0x1e8a386c6cb1016 0x2abe24984b50d82 0x2a5a58dc49f1531) (w 0x1fec3c18a9788c2 0x2c6c3d1815902a6 0x1a7c3998b2109ba 0x241c47089a5127a)) (q (w 0x2c744088aaf039e 0x201c1aa85350e1a 0x130440083910ffe 0xbe2386c6cb1016) (w 0x9d43fc8aaf823a 0x73c57289470fee 0x16e43c1881104a6 0x10c42358a390876))) (q (q (w 0xd5426088010e1a 0xc82235c8070ffe 0x196c3d146898d12 0x1f963f28a688e1b) (w 0x2bea360c49f0d81 0x2a142bf8a6989be 0x1afc4d087090e2a 0x55c26e4afb8ac2)) (q (w 0xf4c03f875f07e6 0x1b043d1865b15f6 0x11ac29a87ff0fca 0x2bee365880b0722) (w 0x2aea3f2c7e51015 0x1b043d18abb82ae 0x20341f887e509ba 0x1b2c405846b15f6))))))))) (q (q (q (q (q (q (q (q (w 0x2bee0ce82b28fcb 0x2c8e272862b0de5 0xc82592c0d707a5 0x279419146318c62) (w 0x243e201890e964f 0x2240a387510de1 0x276c31984e5010a 0x1f043fe89070fe2)) (q (w 0x140c2cd880b0722 0xbea3a8c6cb0a6a 0x18ac3644a6d94da 0x5400586909653) (w 0x100c2dc4b2b8022 0xbe42428253165b 0xc443fc85d9023a 0x73c4a389a50616))) (q (q (w 0x1c4447d814a965f 0x137c3af854300fe 0x164455482490abe 0x1ffc597852d150e) (w 0xd3c36087a30722 0x14d43a8846b07e2 0x145a597c6cb1016 0xa8c1ab851b030e)) (q (w 0x1fdc50889d70bd2 0x2141ac8a669423 0x52c224844b0112 0x2cce14c85d89663) (w 0x11e413a8a810b72 0xa0c16882629503 0x16e42df85d90bce 0x94c0db8403081a)))) (q (q (q (w 0x47417c82fb090a 0x284414e8a810ff2 0x251c4d287330c5e 0x20440e788e112a6) (w 0x1fec405859b100a 0x150c51b87109423 0x2aa410e855f09be 0x28442968a870b22)) (q (w 0xfc41c88b2f0ff6 0x1ffc3f2844f0ea2 0x202c235834f0a6a 0x27fc1e9446b8d96) (w 0x239a3f2c07f0ea3 0xfa43a849ff8592 0x2c543d14a1180fe 0x14341574a8182b2))) (q (q (w 0x15d259ac5f5165f 0xe444a045758a5a 0x157c10e86889283 0x1a2629685910b2e) (w 0xc0e32a84610605 0x29d259bc7090a85 0x100c2244a758ac2 0x2cee0848ab49673)) (q (w 0x2002318c5610c61 0x11ae2358b3d8982 0x204459fc4691639 0xd54306860b101a) (w 0x14d423587ff100e 0x182c2ba88109683 0x1b2c403860d101a 0x11ac5a08aeb0a6a))))) (q (q (q (q (w 0x2d0e306846a8aeb 0x2cc25a2c60b08d5 0x257c54084dd089e 0x1c4438587fb11f6) (w 0x157c26f85430c22 0x203429685911552 0xe445a288111686 0x20143ff84c11002)) (q (w 0x14d4365880b0f82 0x11ac5a08aeb074a 0x157c300446b8aea 0x1b2e354831e8aeb) (w 0x1b62575c94f1015 0x2cdc35f46d98816 0x13842b087a10722 0x20043ff894f1016))) (q (q (w 0x2d060888ab4966f 0x12d43d184930db1 0x201c1aa84af1002 0x12be235880f0ffe) (w 0x2caa36cc9e51505 0x12025a1c80705ca 0x4445a2c14714d6 0x2d262af8594968f)) (q (w 0xc7a576c21d15d9 0x23d41e848c99192 0x17043fa4b4b8afe 0x2d3e235880f169b) (w 0xb4c22489830645 0x22fc3fd878308c2 0x260e0ab815902a6 0x15dc0f987171695)))) (q (q (q (w 0x14741ae894f0abe 0x20343ff880909da 0x1bc41ab875c8e2f 0x169426f84e315fa) (w 0x73c48381bd1592 0x13741ec87170a06 0x127c24d87a31306 0x201440385c1169e)) (q (w 0x11e440884af0ffa 0x203c205853d101a 0x25840a2471788d6 0x1d765a087a2828b) (w 0x28644a749839306 0x11e43ff85a509be 0x15740f98576969f 0x2d4e57e880896a3))) (q (q (w 0x13435e84e106ae 0x107c26e83d90816 0x203c257880706aa 0x1ffc23584ef1016) (w 0x102c4c147178e2e 0x11ac40788110e2e 0xc0c5404717901a 0xc0e0af87830816)) (q (w 0x11224c1c02d02e1 0x113c4838b559592 0x203c5acc40b16af 0x1c5e38b8b5b88d6) (w 0x299259bcb371011 0x2d7e1af8b5d86b2 0x157c26f853f15d5 0x24f430185a51642)))))) (q (q (q (q (q (w 0x73c4838741037a 0x2aa229fc7ff11c2 0x14fa575c94f0b12 0x203c20584790b82) (w 0x16fc2d2453f88d6 0x198c3824b6189be 0x12bc29f84dc96c7 0x178a29fc8110e2e)) (q (w 0x14fa38bc5a514d2 0x54c3ae453f96b6 0x29a623087830ebb 0xb4c22486cb0da9) (w 0x1fec534875d0f06 0x1d7620583038606 0x29a603f811113b1 0x2d6e235875d101d))) (q (q (w 0x111c2a18a090da1 0x102c1c8835d09c2 0x20445ad853e96cb 0xd7403f89888a7f) (w 0xd5c1ae8b529313 0x14fc59e4b53900e 0x2d6e484874a8a7f 0x2c86483893d1641)) (q (w 0x2d4a5b3c10f0e95 0x159c4a84b5389be 0x7d41274b698ad2 0x7345a14b6b865a) (w 0x16fc12985f70e9e 0x137c39285a50b56 0x1ffc526894f12a6 0x17e42c7832c8e9f)))) (q (q (q (w 0x1d3e3a783091686 0x9742df87c30fed 0x137c39285ab0b4a 0x1ffc526894f12a6) (w 0x1ca25b6c74f0ff2 0x16fc26f85a515a2 0x102c3ff8b0115d6 0xd7449d47299002)) (q (w 0x1d7c03f87291012 0x1fe408e8b6d07fa 0x102c26e83d90e9e 0x11ac40784c11002) (w 0xd5429f8469095e 0xc7a394c7ff100e 0x2d3c2df85f7056e 0x254c34f87410e4a))) (q (q (w 0x1d3e3fd840b11c2 0x203c26088010e52 0xd5429f846908d6 0x15fa394c7ff100e) (w 0x144c28d8aeb8ac2 0x1c5440683571012 0x238459086bd09c2 0x202c2778391009a)) (q (w 0xf64400840b0e52 0x11ac40784dd0982 0x14fc23484af083e 0x1363ff880706aa) (w 0x16fc2fb82b71505 0x23ec540874e895f 0xd5429f84690c12 0x200402687ff100e))))) (q (q (q (q (w 0x2312394c46b101e 0x262c0ab880d07ba 0x187c3d1851b0a5a 0x46c08b81111552) (w 0xd6454084851012 0x23ec36e835f06ba 0x182448386bd0e2a 0x13bc1c8840b11c2)) (q (w 0x1ff440287291016 0x201c1aa841f0f82 0x2004026853f0ffe 0x51a026c46b101e) (w 0x1304026453f8212 0x1ca62b68592809b 0xadc3a7c5bf0bed 0xd7428248c58c0a))) (q (q (w 0x4442e086d69643 0x13424984b70f46 0x1b5e235880f0816 0x2db6088849f0901) (w 0x24f42d28b5307a9 0x17044a989070e4a 0xfcc1f8875f00fe 0x102c36b84dd07b2)) (q (w 0x11ac4078811009a 0x203c3ae88108daf 0x1b5e40086d708d6 0x234c1ae87171011) (w 0x102c4a986bd0e4a 0x203c2e0844f0ffe 0x1b5c400881108d6 0x1c5e49a84ce8daf)))) (q (q (q (w 0x28023aec8071655 0xf940934b2b8112 0x178c0d78526824f 0x2d4e18f87fa8a4f) (w 0x1d7c10e82490d9d 0x2dbe1ec83e70b2a 0x2dc62a9838b08fd 0x2dce03b84e90806)) (q (w 0x17925bac2470eb9 0x2dde29285870356 0x18125bcc40b0b49 0x2c144064b7b8b82) (w 0x2df61a4894e960b 0x2dfe2ca83830b25 0x2dca5c0c3230ff5 0x11e43ff84e916fa))) (q (q (w 0x2df6124859696e7 0x10962af84250c01 0x112a5c1c4e91561 0x13a42a94b8586be) (w 0x2e2610e88cc970f 0x2e2e1d683a907a1 0x16442c98b7507fd 0x2e0c48788d6971b)) (q (w 0xd241a5852f0fc2 0x150c1e4844a921f 0x139448780491016 0x157c4048807101e) (w 0x149c538490f87b2 0x1c0c378890f0b82 0xf6c25083410cc6 0x20443fe880507c2))))))) (q (q (q (q (q (q (w 0x257c2a6857913ce 0x73c384895311a6 0x12429788d68a4f 0x279c29384ce8a9b) (w 0x202a293c907126a 0xd5c1e4854d0a86 0x198c37884e50896 0x20243fe880507c2)) (q (w 0x112a2a6c80f0abe 0x1aa45b7490f86b2 0x241c49a84cf0c12 0x1da293c52713ce) (w 0x201c3ff8355082a 0x2e3e0fa859296df 0x23aa5c8c3110eb9 0x2e564068b9387ca))) (q (q (w 0x138a293c9e70a4e 0xe6c2a94b978de2 0xc440084b998ad6 0x2e76124832c9737) (w 0xf541e8804f0731 0x2e7e1f284ce8733 0x2dba293c52714e5 0x2b143024ba18736)) (q (w 0x2e0c1a58076958b 0x7bc0ec4ba3900e 0x149e4f38526974b 0x15da4f3c38b07a5) (w 0x157402481f30692 0x14525d3c4e9170e 0x28025d4c51906fe 0xee44a74bab810a)))) (q (q (q (w 0x9fa5d6c4e9170e 0x2ec61828baf851e 0x2ece29384c11005 0x138c5dac35d0899) (w 0x16dc14b82b0976f 0x30c0648015033e 0x253c20d80350ada 0x2e8c2978ba911ae)) (q (w 0xd2440387ff09d2 0x23ec4674ba38696 0x2ecc56c88009773 0x1b5e26086d695b3) (w 0x149c40183031021 0x218c26e43038816 0x1b5c1fb8b570606 0x170426088010816))) (q (q (w 0x149c4018811101e 0x218e20184468607 0x7aa2efc5df0c09 0x1e0c0a987a3093e) (w 0x201454087fb152e 0x16420f5c7c10ffa 0x141428d85dd0aea 0x11342018ab109be)) (q (w 0x7ac26e849313ae 0x28d446989810af6 0x238435488fb12be 0xd743048953039e) (w 0xd2c40888071012 0xc0c23583f706d2 0x149c40184c11002 0x14bc5d187e083d7))))) (q (q (q (q (w 0xd241fb84c103d6 0x149c401830308d6 0x11c435b8a7083d7 0xfe458b4303889e) (w 0x2c643fd45dd8ac2 0x2a5e1ae844a8d6f 0x1fec35b873915f1 0x17245b486068d6f)) (q (w 0x17a447385250b96 0x113c238878305a6 0x20443e087fd100a 0x73c4c0895311a6) (w 0x200c2358369101a 0x158440544718a4e 0x1ce646b88088bd3 0x20242c288d70bd1))) (q (q (w 0xe0c1bd8737117e 0x17a623583d907f2 0x2da416882310639 0x181c30285cb0b92) (w 0x17260e68576863b 0x137440583d90bb9 0x17042058303169e 0x26044a98725101a)) (q (w 0xd2454689e3039e 0x126c59843038ff6 0x17a426e844f08e2 0x1f044028303101e) (w 0x257c30488fb1022 0x203454689e312a6 0x130440086d703d6 0xc0e3fd85271006)))) (q (q (q (w 0x1fec18184930639 0x20443e087fd100a 0x73c4c086090d52 0x1b5c1b481eb101a) (w 0x2cda181c5271006 0xe0c1bd8a4d0a26 0x2d5c26f84dd07b2 0x20342e0840b0b4a)) (q (w 0xd2440089530e4a 0x137c5328a84863b 0x144c202840d1016 0xd7c404844911ae) (w 0xdf41c3857b06ba 0xda43e08805089e 0xd7439c880a86d3 0x1fc1e983d50722))) (q (q (w 0xfe41c1837b0ebe 0xda426e847187b2 0x257c408831d101e 0x24f40e7870912a6) (w 0x1b5c0f5880d120e 0x149c40184c11002 0x130456c830314aa 0x200c36b834b0692)) (q (w 0x2a0435b43038a4e 0x23ec26088010606 0x7ac40686090d52 0x7ae29388031022) (w 0xc0e2ae85c90aa5 0xc761ee85670afd 0xda61a4852f0fc1 0xf7632989a516d9)))))) (q (q (q (q (q (w 0x11aa293c275055d 0x26b41e9447188e2 0x16140d685288af7 0x12cc25883548b93) (w 0xadc2df85f48967 0x1aa44c0831f0c0a 0xf6426686ed0dca 0x19ac0e145dd8d12)) (q (w 0x14b42ee41c38cba 0xe64513898a8bbb 0x115c1ae83a90bd3 0x1a2621383e50da6) (w 0x1294294cb630a51 0x133c0d683770942 0x24d42bf8585099a 0x1ade546890713c6))) (q (q (w 0x12a426689310c0d 0x144c01a819e8daf 0xa3414047378a2a 0x17da498c2b50566) (w 0x29cc15b89ad889e 0xadc1914a4d863e 0x67412f87f694ab 0x2cc20786910b56)) (q (w 0x262c32f861f09c6 0x2b66207844c8d23 0x2eaa57cc53306a9 0xf5c20383e107b6) (w 0x2e1456c844707a2 0x113c2674b1786ba 0xe6422285a49633 0x262c32f8a2709c6)))) (q (q (q (w 0x133422884570bfe 0x24e449a85671452 0x2a3448386b70e4a 0x1d72513c3e512a6) (w 0xd3c5c68b378ada 0x2c0451f85d50696 0x1a425a7c8070a5a 0x14c418e8355083e)) (q (w 0x1ffc28985190a36 0x1f043fe8805100e 0x98446c46918a06 0x98620785ab04a6) (w 0x17262b385c90639 0x236625084510991 0x187c38285c91315 0x137c2a882610c52))) (q (q (w 0x2241ab83590d22 0xe7c1e988c1010a 0x20141c5848f0736 0x14f42ed87c10ffa) (w 0x1ada130c3e50a06 0x1ff440285530abe 0x9743fc45c98bb6 0xb7c5a187f70612)) (q (w 0x16942d5874f0d23 0x2ad408484910806 0x236413085c909be 0x1c9449c89e3126a) (w 0x254c54689070ff6 0x2d3c40683e5144e 0x200c2ed87fd100a 0x20040f585030a7a))))) (q (q (q (q (w 0xdf45544261901e 0x1aa452a437d8a26 0x92437685f50ff6 0x23941ff84cf0876) (w 0x164410e83d90702 0x201c1cd854b0b26 0x1726227880303d6 0x11d623a846d06a9)) (q (w 0x1fe624881091581 0x16fc3fd86910be9 0x1b9c2d285ab1452 0x1124366895f037a) (w 0x113c40787f90806 0x1aa436746e78a5a 0x1d7c304821d0492 0x1b9c1ec83e7150e))) (q (q (w 0x14b41be84df0b92 0x2e540f588030ffe 0x200c4008261089e 0x1726174832c84c3) (w 0xf5c22880851655 0xf841ae8ad9162e 0xf2c0a546cf87b6 0x1ff440286cf0dcf)) (q (w 0x129426646cf8f82 0x22431286b90732 0x1ff436783d5010a 0xd7456c853d0f82) (w 0x257c49c8633126a 0x20244a98a8d120e 0x200c40782610d9f 0x9242ee87fa84c3)))) (q (q (q (w 0xf641f385970ebe 0x17760f5852d0926 0x2c043fcc43d147d 0x2d0c5c048e58a5a) (w 0x27842fa821d056e 0x15b430083550b7e 0x201c3ff855f0782 0x230a513c4390926)) (q (w 0x1642461c439077a 0x1aa44c088c3144e 0x113c26486ed0dca 0x1ffc29685dd11ca) (w 0x13260f58493100e 0x17761a58533147d 0x28fa461c56b0b21 0x132458248e58a62))) (q (q (w 0x203c13086cf0926 0xba42fc42619006 0x14b42ee8aa88993 0x1ff440286b68d9f) (w 0x14a2513c5030bb6 0x158451341ad835a 0x1ffc367880d07ca 0xdf2294c1eb100e)) (q (w 0x14a40f586cf8a5a 0x14a640587ff09de 0x20341f285610d6d 0x1ff440285030a52) (w 0x14a640581eb0bb6 0x17542df8a191719 0x177451f85f3069e 0x146c59046b7900e)))))))) (q (q (q (q (q (q (q (w 0x1d0427081eb0d6e 0x20244a98a3511c2 0x202c40788030a52 0x171c12c85a68d6f) (w 0x2014337862d0382 0x1714300466f8f82 0x148433786b50942 0x15142bf858503c6)) (q (w 0x15841ca838f07da 0x201440687f107ca 0x1d0438a84e10ffa 0x1c244a9872511c2) (w 0x6a2290c80b039e 0x1284331870506ba 0x133c53983e107b6 0x28d447086e309c2))) (q (q (w 0x15e435b844f12a6 0x201429488090a42 0x203c0f585db0ffa 0x984290c80b1006) (w 0x14a61748b5284c3 0x19be1a58383147d 0x98235bc8fb0e95 0x15f43034261967a)) (q (w 0x1d7c0b087fb14ee 0x2866470874107d2 0x214044862b0d75 0xd7456c83d50732) (w 0x254c39285a4944f 0xd3c2ba8b8c9453 0x2c0451f85bf0baa 0xad22bac8070a5a)))) (q (q (q (w 0x2b542ba4a5584e6 0x200c24a88070bba 0x17da2bac1eb04c2 0xa642eb4ac185b6) (w 0x200c2ba81fc95ab 0x1a6c4a741fd84c2 0x1d0423c87ff069e 0xc8a2bac26111c2)) (q (w 0x87412487fb118a 0x15d41aa856b0b2a 0xf6424a88070ffe 0x203447087410d3e) (w 0x24b41f3875f07ca 0x20342ee826103d6 0x7f4276892d07ca 0x200c13081eb100e))) (q (q (w 0x15d628f880c83fb 0x55c2aa81ed0495 0x127c26e87a31502 0x1b745b885950926) (w 0x14b427689070c66 0xd3c2b583f1147e 0x7f440385dd009a 0x984407840b03d6)) (q (w 0xd2c1a7804c8d37 0x24b61ac844c918b 0x16945db86f10cc6 0x1e8c32d857f0bfe) (w 0x20142498499093e 0x196e18e840b0ffa 0xefc2bf8a1909b9 0x238438a855f0782))))) (q (q (q (q (w 0x11fc1e4844c929f 0x24b45b44a198816 0x28642c3857f0462 0x171c2fb86910ff6) (w 0x16942d585bf0b8a 0x1ff4402855309be 0x102c23f838b0f82 0x1b74472804d129e)) (q (w 0x2b244a987250cb6 0x146c4708715120e 0x20344628807147e 0x14f40fe81eb0d36) (w 0x2022026c80f04c2 0x241c564804d176a 0x136130880f0816 0x127c38641fd8a42))) (q (q (w 0x167430045218926 0x1d042bf85210fd2 0x203c47087f10e2a 0x15840fe82610722) (w 0x14b4026880b101a 0x7ac4038a3f0a36 0x2962290c1fd118a 0x28d41ae85050a36)) (q (w 0x148440484e112a6 0x7ac026880b101e 0x281a026c1fd118a 0x102c55f41fd8066) (w 0x113c35988028a43 0x171652b88c28b3b 0x9844078b590099 0x9863928952809b)))) (q (q (q (w 0x171e3ff84e906f9 0x2e9a32dc5d11581 0x2bea348c5311742 0x1c5c38e469b81c6) (w 0x141426f85528e1b 0xd7422386d111da 0x100c1cd8b871012 0x200403b804916de)) (q (w 0x1c5e1f28aea8093 0x13ac1ae88630b69 0x1c5c406852d1012 0x238448387151592) (w 0xe1c2f580491016 0x200c0f587ff0a36 0x126026859d089e 0x16762e8826f0b71))) (q (q (w 0x12402685c715bd 0x129448781ac8b8f 0x2b7409388d90b0a 0x1b8c1f285610e2e) (w 0x241c56488e10e2a 0xf242128446835b 0x157c2a685430942 0x2c641ec83db0b22)) (q (w 0x1ffc404837d09be 0x2a5c405844f0b36 0x2b2438481ad101a 0x241c0e786e30e82) (w 0x1242e3880b11c2 0x1342ed87fd100a 0x126227880303d6 0x1b4426f88ed0a09)))))) (q (q (q (q (q (w 0x202c2af8b72835b 0x1b741f287170afe 0x2384483880d0e2a 0x1340f5851b0a5a) (w 0x2dc2212c803092a 0x1de03b84030b5a 0xf9c2cc8b750ebd 0xe3433145ad87b2)) (q (w 0x111c23f845708a2 0x139c2da86f10806 0x171e26f859b0a7a 0xf6c025801f1401) (w 0xf5c202840d07c2 0xe443f487a11546 0x241c36e893d092a 0x14cc03b471d86ba))) (q (q (w 0x16fc300855f0aea 0x142438e880b0b8e 0x1b7451a835d0a0a 0x202437187411592) (w 0x1094470890712a6 0x1f043fe88050a36 0x200c24a81eb009a 0x1242f981ea80ef)) (q (w 0x23843a08077160e 0x2e6203bc803092a 0x20245b7835d1622 0x109628d852d0a66) (w 0xe641ae86911011 0x236422b86610d72 0x20341f28127063a 0x1ff4402853d084a)))) (q (q (q (w 0x1dc400880303d6 0x238438a86e3009a 0x254c51a8907127a 0x14a43c145758a36) (w 0x100c223852988b6 0x7ac2fb85b5056e 0xd7402680491006 0x20242758b070b8f)) (q (w 0x202c38b880d0a5a 0x7ac3ff851b0aea 0x1d0438a869f1006 0x15d64838ac911c2) (w 0x1c761ab835d0e71 0x16fc30085670bd1 0x49c46c84570be6 0x7ac3fe880507ca))) (q (q (w 0x1b8c03b80491006 0x241c49e88e10e82 0x1342ba871d0a7a 0x157c36285908e73) (w 0x20342f985bf0c02 0x12440181eb0e72 0x15d447087410dc6 0x158452186008d8b)) (q (w 0x23843a0804903d6 0x1b16362880b0aea 0x18042af85ad0999 0x20342f985bf0ba2) (w 0x1b8c3a085750d8a 0x200c0f5804d11c2 0x1a2456e45758092 0x1c5c40586911012))))) (q (q (q (q (w 0x200c3fe88050af2 0x241c49e88e10e2a 0x1dc40081eb0aea 0x2c322d6c51b009a) (w 0xf541c583c707ea 0x12a43d1807307a2 0x17443ae85711006 0xd742e385cf06aa)) (q (w 0x254c51a842509d6 0x15d4249852d1012 0x1a7c483893d1592 0x13403b880111c2) (w 0x7ac2d6880d0a66 0x112a039c7ff100e 0x20241ae8073098e 0x2b242d6880d0a5a))) (q (q (w 0x7ac2ba8803120e 0x1ae422b866080e7 0x14f438e83990896 0x17ca212c7fd100a) (w 0x109440585610c6e 0x24f4470874107ca 0x129425089071592 0x1dc0f585751006)) (q (w 0x1de0398049009a 0x1b8c34f8529099d 0x1cc2fc82b711c2 0x12640181eb0092) (w 0x112c1ae854d0b21 0x203402483d9098e 0x1284252807300ee 0x73c2ba8ac90e12)))) (q (q (q (w 0x134401859b120e 0x1ce59b85908093 0x137c03bc7450b69 0x254c51a835d0a0a) (w 0x202428d88c508f2 0x134024846b0a62 0x10960248b3d03d6 0x1094263c5bf0fe9)) (q (w 0x109426385f2884b 0x124026846b08de 0x1cc3f0442583d6 0x295c29985f30ba2) (w 0xe0c55d84dc80e7 0x124026846b08de 0x1fc46844c783d6 0x5643af87fb117e))) (q (q (w 0x35c23844eb82ae 0x17e415b84eb09ba 0x124c0f5846f098e 0x124235849f0f46) (w 0x10962128801009a 0x231440387ff00e5 0x1ce235846f0692 0x1cc40684c10849)) (q (w 0x1260f58049009a 0x762026c56b06a9 0x17542fb407383e6 0x8d431d867c83d7) (w 0x109629681a2846b 0x11c62fc82e10e6d 0x8be11782310c59 0x1732263c1090291))))))) (q (q (q (q (q (w 0x16d2275c6630e5a 0xa402145298b9e 0x9140fd85948a9b 0x9e613c83048aeb) (w 0x11c22d6cab30901 0x1c342bf44718a5a 0x180622c84ce8b8f 0x152231bcac90e4d)) (q (w 0x102c224463b89ca 0x19f62e088d48cc3 0xaba344c94505f5 0x102c5a3469184a6) (w 0x15ac5b2880a8d73 0x201c3ff844f1472 0x182c408860d101a 0x44450846c58abe))) (q (q (w 0x1c3e49e870e8e1b 0x44438ecab31635 0x2acc54c472780fe 0xcac2fc472d8222) (w 0x56435c87a28e73 0x1d161ae89ae8d73 0x17c419682451721 0x13bc1be88088be3)) (q (w 0x17c42c885c50d8a 0x18445b687fb0f46 0x1ffc4038a3909aa 0x203436689a508d2) (w 0x203c20584490c1a 0x135c227846f08d6 0x124545804900ce 0x200426080668be3)))) (q (q (q (w 0x122033c0490be2 0x1fc3a245f18c1a 0xf641fe875f0d8b 0x1d16296880909ba) (w 0x1d140ac8ae10d71 0x14b42998535101e 0x1fec2f8880d00ce 0x200c26088010c22)) (q (w 0x164a35cc0490c1e 0x2d0c3a2c24503f6 0x10f456a47838bf2 0x2d0a3d1c5f70f43) (w 0x14d426987a30aea 0x1e0c29685330d72 0x183c30888030ff6 0x17c440680670092))) (q (q (w 0x175a024c0491516 0x14d62fa80678876 0x17d22f8c38b0da5 0x12a456246b98532) (w 0x1f0627385048f07 0x5c23f8c4e915f9 0x15623fac0310186 0x10a414347fd83aa)) (q (w 0x4e40d581e70762 0x12a447141398276 0x10a62548936850f 0xc123ffc2d31051) (w 0x13a42ae480183a6 0x20161c884829007 0x2da2404c3e70999 0x18aa405c5230a4a))))) (q (q (q (q (w 0xc7a408c1150232 0xa243024863859a 0x88c31c48c3863e 0x46c31448c5843e) (w 0x12d41aa48d9822e 0xb2c18f48e3896e 0x87c11181788597 0x243e147830491cb)) (q (w 0x207c00a80110f89 0x10c42da492d8016 0x23c10c49458876 0x26be1208216929f) (w 0x85a503c4e91289 0x10c420d4a198476 0x8644e4821a9487 0x11a42e28a389393))) (q (q (w 0x2a0612082188b8b 0x1482545c3910a91 0xe82290c35d12ea 0x25d62ae85550776) (w 0x24b24d1c9a307a5 0x1874483492d903e 0xc4c188892c9547 0x2c41c48aa09567)) (q (w 0x2e1c2748b509577 0x2b161c383549583 0x281e2748a0706fa 0x2b7e13785d10b6d) (w 0x2b8618483071259 0x1d60a181f900e9 0x17ca575c1110291 0x23cc51f47f98ff2)))) (q (w 0x1bde37b85a4947f 0x240a57dc23b13a9 0xffa481ca330376 0xa3c18c4b05876e) (w 0x2c460608174961b 0x16f42da829304f5 0x162f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,657604719695413264),(17,15975195640698048151559),(36,1425454),(38,72846525446943617089863874),(51,134706416525492),(57,1067455377946534026),(58,544755278406032920444406988938),(59,1099011914909565140),(84,1044962122311196807),(107,2744448),(147,576522881220706392),(156,3166841946426044148032764345832170247262806042),(162,23018553358),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(194,13087703212),(202,10847144907794660253702),(207,100067236438150),(208,126456052433063),(209,126455515504774),(210,126456052375686),(212,7302553858654636807934968194465862),(214,1544859473737998406),(218,2170465435547780508135207559380998),(222,3416435),(224,10994520702001000833034),(225,2150183021712667094620374800023562),(226,10994736881380184383498),(231,3408000),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(245,1121515068766748853),(254,14564253847),(279,123616834470152191827386402),(282,2271877479334687806636249575604240),(304,3039360),(305,282280554095039643588122443794),(306,11289920815357093109778),(316,1094477525197996179),(317,837769598330101906),(318,1089973376620331187),(319,1089971177462849682),(320,1089973376486105234),(323,4722803380416374308893),(357,1441222253865246745),(362,614054529363309102598229131288),(382,576493191252230170),(385,8855495625551522644155),(398,1657395039200673869),(407,80273610948675),(416,14499591248083033849922),(429,132506990280809),(434,15436677319),(435,13423403142),(436,1085496168560591049),(446,1044962122311344322),(460,100957481266341228285886534),(464,119860459298954),(465,128656552321162),(474,1094498968359362743),(481,8154384215269987958920),(494,157786026164253),(497,6510313560),(502,111225898279994892151955529),(521,12470512453668838203410),(525,119860996235410),(526,133055538421906),(530,9187564044322335940742),(532,436897546729029661),(537,133605831188693),(538,133605831123122),(543,70373710807054),(565,1094498417932353582),(568,75264524642109967362801817),(570,9187505488733100589209),(599,1441288784452689985),(601,8412710713539151020189),(604,123160135155868),(605,1585329197751664657),(611,19194404878),(612,1121523865061171353),(625,194620672491619),(626,194621209362531),(627,194621209395299),(629,2434178864865468816033824912195636),(630,16242229475),(631,133056612294850),(655,1585337445162688604),(656,4243215057748501282830),(659,1094477526137757862),(660,1121529913046376658),(661,13282196226605859799080),(666,9187568547375093317812),(668,136355080093896),(669,136355549880520),(671,2343067),(678,109962371137673),(697,131957302051020),(698,132505111371949),(699,131957301805228),(701,157785287901198),(718,1121529911972421813),(726,414381199000289294),(738,616566986015765833424005963970),(739,38689795678274732820201552),(740,1121502421899804825),(742,13724918087124272185396),(747,134706416484532),(748,136355885252788),(750,9187568552323634102473),(751,14020102023298190876729),(756,55497419007053436558229601451265015874),(760,1504313883556110433),(765,1121520015226888345),(768,1585337445699559504),(772,3539072),(783,14351864145614343323654),(784,227052909682738),(785,14499438098204019736582),(786,14647012050793696149510),(787,15532473782929018912775),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(792,4722875448456779407408),(793,3514655),(794,3547451),(795,3039575),(796,14315123789751604543522),(797,109420847483397314911485994),(799,3350793),(802,3514649),(804,3350811),(805,828762948898046099),(806,3416349),(807,3514653),(808,3383583),(812,950360688727310483),(813,1121529912375042229),(814,14647165183078376472610),(815,3187043),(816,188024206614616),(817,14942313105852063088706),(818,13208413754460270772294),(820,10884029409635961733186),(823,9187568545176003158217),(824,3383599),(826,2941231),(827,2482190),(829,3547439),(830,544998782736539704),(831,136355885252793),(833,11326598117525976858630),(834,517946396431958054),(836,190769227186202),(839,3547447),(840,101167352037427),(841,70372704010266),(845,1040432681274515591),(846,80273610948709),(852,3547457),(853,1035908187906162790),(854,1089951383434608754),(855,1080944184179867760),(856,702641815480746012),(857,6510305368),(858,15052993570294320398402),(859,29058351121),(860,136904768422069),(862,8590606406),(864,70375925571613),(865,183625354707018),(866,6912868369),(869,238052857880632),(871,9187564043226314383554),(873,1504264404861722698),(875,576520132441538589),(876,8590467128),(878,3514715),(880,1116972981198831736),(883,19193798731),(884,98417969029258),(885,1053922586415644778),(887,175926222979120),(890,1121528814205984976),(891,1616856045618741330),(892,2941263),(893,24092803142),(900,3416427),(902,508956790638223377),(903,2974031),(905,125903880405126),(907,13577380161132121882721),(908,3022976),(909,4722888951010062647325),(910,481935189854076942),(912,3121523),(913,3039535),(914,3449203),(915,58829979230225),(916,1085496718383251629),(918,481935743770664974),(920,15705358563),(922,38690090862204860297248824),(923,1044962122311057582),(924,9187523502581115920545),(926,8929287106547042967691),(927,1544791853705740358),(929,229256765210716),(930,132506721984685),(932,134156727763125),(933,19193348113),(934,101167352135815),(935,136903694680181),(936,43985431379982),(937,3506289),(938,14942407690241203339330),(942,98967724851246),(960,684627416971264024),(961,576524530488115229),(976,16443654365),(977,1121529362955043000),(982,576519583088468048),(992,108211921663782136115421254),(993,1121530462130938039),(994,819735405792378934),(996,837749804301860922),(998,864771402066083904),(999,2842959),(1000,229256765276268),(1001,8412589094907325808786),(1003,981864992377716826),(1005,1008886590141939808),(1007,1558304301049856026),(1008,1085496168627699916),(1010,43985431379985),(1012,576519582350270546),(1014,1085489020191482032),(1016,614091710584585833374241325254),(1018,950366185211486346),(1020,9187568547375831818456),(1022,1062978718233125003),(1023,9150404751430072582169),(1024,1058448728716075162),(1025,1094503917571096746),(1026,1558304301117038618),(1028,1585337444088905745),(1029,2454451369437833468400015279292450),(1032,15089733922307694616582),(1073,1441222257623441461),(1118,8264925050529462878257),(1119,864786795631353905),(1120,1504264404458881094),(1121,14020966718274936512565),(1122,117269494144196338226946082),(1123,116560246309013),(1124,157788509052984),(1125,9150621011627119288416),(1126,8590467120),(1127,19193880635),(1128,576496490189815822),(1129,3449209),(1130,544999332492353592),(1131,1094503917638443206),(1132,14942272563556993163270),(1133,13872496542763753201752),(1134,2892063),(1135,2891790),(1136,3383424),(1137,8412728729037172129949),(1138,122105197422654854925770786),(1139,576527280542253112),(1140,2891904),(1141,70375254458448),(1142,3481959),(1143,1914086473058533414),(1144,576527279736946744),(1145,131957033582792),(1146,3023183),(1147,576522881690370096),(1148,1855553421731102800),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,828762948495417479),(1153,316946806159425015831209566222),(1154,11806492730053185962031),(1155,3506304),(1156,2351232),(1157,70372502724658),(1158,2482463),(1159,102816485294234),(1160,15839617219),(1161,157236270161934),(1162,8633918497494601515146),(1163,911162559004888571988586995760),(1164,8965991420966902775942),(1165,109962371203209),(1166,70375254491216),(1167,8707921645472109117579),(1168,1085496714558021771),(1169,226507985788984),(1170,837771247731761298),(1171,1044962122311065775),(1172,1121523865665077401),(1173,70373106647054),(1174,100067639132214),(1175,9187491964736656015496),(1176,8929061901822569136274),(1177,102266997932188),(1178,3514721),(1179,436899747295928368),(1180,3481935),(1181,70374113460238),(1182,3514703),(1183,2744623),(1184,4722852930459380703261),(1185,38689205310399632647012378),(1186,133605831155925),(1187,3416379),(1188,2580767),(1189,707150362641645626),(1190,7121280983149728497820),(1191,792729752825897095),(1192,2028448957264014187371642338213922),(1193,3440768),(1194,1040432131049119914),(1195,3481903),(1196,3383607),(1197,188570002710578),(1198,157783677132838),(1199,3449175),(1200,2810143),(1201,5906153498),(1202,3383639),(1203,3088727),(1204,30790016974874),(1205,157783609983014),(1206,1292596318933803046),(1207,2482304),(1208,576487143736918030),(1209,1544761063621574670),(1210,1058470171877130378),(1211,48383880904718),(1212,792729753295634571),(1213,1040432131183337622),(1214,1117015865104736310),(1215,1121529913046130869),(1216,3416445),(1217,873790146729861258),(1218,9150593972441799458873),(1219,8523422688884007772335),(1220,56630754623505),(1221,14315123807345938333762),(1222,9187573042176412975271),(1223,133606032556210),(1224,16309330098),(1225,67706745750898610778406958),(1226,1058448728581857446),(1227,1062978718233223343),(1228,8590819420),(1229,1418664672638681126),(1230,265742617940377626),(1231,1094504467595583658),(1232,3383631),(1233,194069171617806),(1234,3416411),(1235,2842967),(1236,1094503917571162290),(1237,16644571265),(1238,136905573728345),(1239,1085463728873414798),(1240,16644833409),(1241,136355549806721),(1242,66497229585940075653529739),(1243,1044962120432017583),(1244,1040432130981970062),(1245,5906153486),(1246,1080959577744744497),(1247,1089997568291422291),(1248,842269348726947979),(1249,15503745190),(1250,13208413754460270542886),(1251,8634085096041432768608),(1252,8633913992245169733770),(1253,66196252509633430609363084),(1254,16309330130),(1255,842269899086741643),(1256,26391433494542),(1257,1085495067505434797),(1258,9150670557827942875312),(1259,8590655558),(1260,8590147598),(1261,1048590),(1262,16711983288),(1263,842274297670213779),(1264,132505715417264),(1265,3481969),(1266,2629760),(1267,183632065593358),(1268,1008926173768187997),(1269,15772237997),(1270,131957301846188),(1271,1414189110826229786),(1272,11806492703664302841873),(1273,3039547),(1274,6494024117452704669832),(1275,3383667),(1276,1116998273120780461),(1277,8486484158686758821927),(1278,130307833036972),(1279,4722911482202137485337),(1280,2028448957264014187361744988487686),(1281,2028404384168011861222355525255174),(1282,9150639008432972570679),(1283,73450914551760238665105602),(1284,3481963),(1285,2580783),(1286,1116976274834137143),(1287,9150422825756194070571),(1288,62127373238289),(1289,13208332681418425950255),(1290,3837386676579871416358),(1291,129207784136843),(1292,1085463729074946190),(1293,129207784038539),(1294,1116999922856960055),(1295,11745468558),(1296,1414193508872806426),(1297,238048227246122),(1298,1612416766616289350),(1299,56831271429371022594851248245039448098),(1300,576524531696156754),(1301,1080943079768596527),(1302,1711438234729144412),(1303,70375254482969),(1304,9150449786876590481433),(1305,13577380161132121686064),(1306,3449191),(1307,238052857880624),(1308,9187505493132019597506),(1309,8412692695292619317442),(1310,8707773035480162844736),(1311,616567288431679170618536394952),(1312,13872528070710124806169),(1313,119861331779730),(1314,864792845495984280),(1315,75264635363109006095352008),(1316,1914089222441615402),(1317,1418660274055233550),(1318,96723253146667725666091073),(1319,106115020226720),(1320,102266796662930),(1321,16616688732438838669006218255830958086),(1322,842273746773524627),(1323,8892357587952331268290),(1324,1121529363693240532),(1325,1094477526070509718),(1326,136905573728361),(1327,1094477526070542490),(1328,106115221528736),(1329,134703060713628),(1330,247615514018863101733507317766),(1331,247615513981974117185715519494),(1332,70374851321873),(1333,2842911),(1334,32438411804686),(1335,32438948675598),(1336,576527280475144248),(1337,70375254491224),(1338,576522881891696688),(1339,532528),(1340,127007620407462),(1341,1099011915513651410),(1342,3959767066),(1343,3959767069),(1344,1085463728604979342),(1345,21475369016),(1346,1630365194696540234),(1347,1121528813870252208),(1348,576514084523606086),(1349,1630361895557619754),(1350,3473536),(1351,576522881959002192),(1352,9187577559523492823249),(1353,8412728726838417309849),(1354,132505111232617),(1355,22952075352),(1356,1558304301117038621),(1357,1292603468309790800),(1358,19193618461),(1359,70376529690716),(1360,62871522110311706454532236),(1361,28723388481),(1362,8590319642),(1363,1099011914909311159),(1364,1044962122311205058),(1365,1585337444088873033),(1366,1067482319471329453),(1367,172629432950834),(1368,9150679560628882538706),(1369,106115087179830),(1370,1048602),(1371,2744334),(1372,1048593),(1373,70427603630808318149271692),(1374,123314123386402266510065730),(1375,188023401283666),(1376,8966198612941531087050),(1377,13577380161132188991585),(1378,8597209678374931890370),(1379,70372703944730),(1380,3514711),(1381,1835099),(1382,3514394),(1383,70375254458397),(1384,3547162),(1385,8590680123),(1386,16443654356),(1387,28790448187),(1388,188024206442515),(1389,8590884972),(1390,8590778456),(1391,1121529913046163637),(1392,106115422928950),(1393,23689961528),(1394,576527276448301081),(1395,1121530462130856089),(1396,43985162944529),(1397,157236269916174),(1398,106113609965617),(1399,238047958810662),(1400,40686628061198),(1401,109413756493959),(1402,4722911482203815600216),(1403,1035929081647349934),(1404,75264524651118265860980930),(1405,74962293209726508034547885),(1406,74962256293719262832951494),(1407,172629432950826),(1408,1121530463808970968),(1409,119305602343004),(1410,1008921229120831632),(1411,208923651997788),(1412,75264487744119319828168888),(1413,2342929),(1414,105565130162332),(1415,1121529911972389045),(1416,873796744135131270),(1417,2454419176951112886143465881403426),(1418,19193880605),(1419,8966135548799832473746),(1421,190222692999197),(1422,9187573055923462799573),(1423,247613398103512853256054390794),(1425,282281160218219458583758716934),(1426,70374113493006),(1427,70373106712624),(1428,12507189738243388162054),(1430,134156727500883),(1431,8597223194669492920498),(1432,103373709565070952723218466),(1433,16645005524),(1434,75264635322574957228515506),(1436,22952960088),(1437,1269888),(1439,9187573055923462873301),(1440,8590680093),(1442,50583642456090),(1444,132505111232621),(1445,38689795678274731679236166),(1446,70376865292380),(1450,28790423634),(1451,14563672146),(1453,8590147601),(1454,247615514018863101183751503878),(1455,30226503176130749656219666),(1456,1666466567536140370),(1457,13318999627365622546498),(1459,157234122432529),(1460,2292182186367447838471540521107490),(1461,8855306451275415290000),(1462,190221619183645),(1467,931042135440921994812029796393),(1468,1666395641519816795),(1469,1711438235266080860),(1470,1085495067505336465),(1471,132506990485680),(1473,74962366992199753001500882),(1474,22951952391),(1475,1094504467595583690),(1476,11879317569),(1477,183624683593798),(1479,132506990739629),(1481,70376328274008),(1483,222108463186019),(1484,1085496717980950733),(1485,1026926829456564363),(1486,1085473625417711761),(1487,1585337445162688600),(1490,102266259726474),(1492,127008761258150),(1493,2028448957264014187361744988528646),(1494,73450951463264434129682626),(1495,133053122240658),(1496,8929066404872709161106),(1500,29058883643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c258cc1d11761 0x66415946318466 0x5cc0b8821a9643 0x2cde0f985929657) (w 0xbe259ec19f0a31 0x282c17b499b9336 0x157403985529417 0x2d0e115876280e7)) (q (w 0x229a5a3c25d0b51 0x6f42d44b4f93ba 0x2d4e12e829e96a3 0x280e19b84f31405) (w 0x8225acc1fb0aed 0xbc28c4a0b9416 0x167c3014b65805a 0x61c348459f8a8a))) (q (q (w 0x18d410182f70d23 0x14b428a4b6f8cf6 0x2a561ec8a9496e3 0x1325b9c25505ed) (w 0x13842d3404d93c2 0x2e06299859096eb 0x24940c18ac50be9 0xeec2ae4ac584f6)) (q (w 0x19dc1044b8d8aaa 0x2e461ae83d48cef 0x8225cac3e90b0d 0xe1c479496f92de) (w 0x18641f285c69743 0x2e8e04589da8b8f 0x1db25d3c18f12e1 0x268c2674bb387d2)))) (q (q (q (w 0x26ea4d1c61907ca 0x7342ad4bb586ba 0xd441cd87d30ade 0x122c181455b851a) (w 0x17d4492833d0ab6 0x16dc2da80c91742 0x2e7e30c8b9e8ab7 0x156e4a2855b00ed)) (q (w 0x2e8641e810f0f75 0x20cc5dbc10f0f61 0x132a2e3cba10b8e 0xa3c3e94bbb8952) (w 0x2e1c56084ff0ade 0x32419e80770916 0x156c4a285b70b6a 0x73427f87d28ab7))) (q (q (w 0x2b142a9855d15be 0x156c03b8b990916 0x16d4064833d128a 0x15b42aa455b8b6e) (w 0x1c1b38b3c928b 0x7ec2aa4ac58742 0x24945dfc1cd177b 0x13f42fb828d0fa6)) (q (w 0xcf4064855b0be6 0x15fa2adc5b70b6a 0x18645614bc18c1a 0x2e345ac85549587) (w 0x288e511860896b3 0x7060e086290cd9 0x19b63bc823d10a9 0x228c008800b0d59))))) (q (q (q (q (w 0x2f1611b800a9787 0x1f225e3c2370fa5 0x2f2641b80110016 0x8523e7c7cf07a5) (w 0x44005817302e2 0x16c4c14bcb830a 0x2f224c1c217042a 0x6140b94bc9802a)) (q (w 0x2f2e00a8bca979b 0x2c00880150f99 0x38c15a4bcf909a 0x10d433f4bd1832e) (w 0xefc4fe4bd38b6e 0x2f5e2c9859717ab 0xd9a5ecc1ef0609 0x13a428c4bdb9752))) (q (q (w 0x2f7e1ae884e97bb 0x27225f0c3570a31 0xad25f1c21b0396 0xd3c1ff4be582e2) (w 0x2fa652b859697cf 0x125e41984970f4d 0xf4a5f5c39107a1 0xf9c2674bed8722)) (q (w 0x125425487ae97df 0x2fce270882097e3 0x2fd61c9838d14cd 0x15725fbc1d312e9) (w 0x16fc5964bf983a6 0xc241838bca965b 0x27a65f889e897f7 0x5c004891917a5)))) (q (q (q (w 0x130420d4bfd801e 0x2d940cd821897ff 0xfcc1fc83549803 0xac01882189807) (w 0xabc603cb11180b 0x72c4a24c098566 0x17dc1c385369817 0xd2c58445378bea)) (q (w 0x2c2629b85d70876 0x2f9a606c60d0c05 0x7dc10a4be78696 0x1740ee4c0f83e6) (w 0x14742c04c118432 0xd0c52b83689827 0x7401e43698696 0x26c26783d506f2))) (q (q (w 0x14b42c9403d87ce 0xde603c82168137 0x14121fdc3fb06a9 0x1bdc28246f98df2) (w 0x18342b08a8e8def 0xd9c004841a951f 0x24fe49f8206982b 0x17e260bc2b304f5)) (q (w 0x30662988ba9054e 0x14be2b5852f06a9 0x306e30786111091 0x2a3260ec2df055d) (w 0x1e1a477c4e111de 0x1e1260fc84108c2 0x14ea610c82908c2 0xb7c2fc4c238706)))))) (q (q (q (q (q (w 0x222422c8b4e984b 0x1164230878e984f 0x1e7422d88929853 0xd742844c299852) (w 0xd2c1a784009857 0x30be14982ae985b 0x180a618c7150afd 0x116c3cb47218e42)) (q (w 0x116c4484c33911a 0x17410a4c358f36 0xabc060828080bb 0x75448f4c378566) (w 0x17602e8218923f 0x2f5c2fa843b0099 0x18dc2d5404d8bf2 0x17ca31bc40b0cc2))) (q (q (w 0x14041a984fd08ee 0x9144964c39869a 0x30f6045814c9877 0x52a61fc0270085) (w 0xd3c23b4c418116 0xcfc2774c438692 0x1fd619e87f489df 0x28ca622c6110641)) (q (w 0x543e94a338c1a 0x2dee3058b7a8fa7 0x2862516c60d1459 0x13ec39e4c478396) (w 0x17761a685dc8e7b 0x280a431c60b10c5 0x186428f4a0382de 0x14be27f852e8a3f)))) (q (q (q (w 0x13aa558c9cd1561 0x186438b44eb89f2 0x18c630d86308e2f 0x14da0e0c16b0381) (w 0x184c57a453793ba 0x29c63058a7095eb 0x2dda093c619024d 0x13dc5b44b778c26)) (q (w 0x202e27a880a96d3 0x1e0a461c6111185 0x1c04a47838c1e 0x2407440938126) (w 0x1941d0409581ce 0x1f4a073c5530aaa 0x18641f640e9830a 0xc76306831c87db))) (q (q (w 0x2c623e9c18115f5 0x183c36b4afb801e 0x288e3088a228daf 0x2f22481c60d1205) (w 0x17642db4b19906e 0x65c4984bc9886a 0x312e17286b89893 0x235c27480a906cd)) (q (w 0x31361df83fe8153 0x692627c4e10a0d 0x1d62287c0350a1e 0x7cc0ee4c5187ce) (w 0xac2629c21500ba 0xd244fe4c5581ca 0x4c00b87cc98af 0x316e0c3821898b3))))) (q (q (q (q (w 0xedc1d04c5d80f2 0x318614782b098bf 0xd44631c4ff01cd 0x1d72633c4fb18cb) (w 0x13fc2c94c6985ae 0x25543e94c6b89fa 0x2752636c1fb03de 0x24410c4c6f8332)) (q (w 0xac1594c7180ba 0x14e662b853898e7 0x16f262bc1990a6d 0x7240bd4c75818e) (w 0x31641358277179e 0x31de62b82b298b3 0x14ea4c1c0611305 0x76263cc5151752))) (q (q (w 0x31ee2aa855300ca 0x2e1c03281ed03b1 0x14b42fa4c7d933e 0x320613582ae98ff) (w 0x320e2aa8b8d0aed 0x3216454851d1169 0x44643c0151655 0x2f1611b8185178a)) (q (w 0x2c00880150dc1 0x1462645c8a71913 0xe4451e4bdb97b6 0x198443b4a3d8716) (w 0xe442bd4c8d9122 0x229c2e088a2991f 0x1b842e08bc29923 0x32440058011002a)))) (q (q (q (w 0x4400a81769927 0x3a264ac4fb0016 0x540b84c9784ce 0x326e0c280111933) (w 0x221264ec5c1116d 0x179264fc7bf093e 0x265c4114ca18a3a 0x18aa651c55f0ac2)) (q (w 0x1132652c10d0216 0xc3c64b4ca79592 0x86a655c3051953 0xc41584cad811e) (w 0xac2657c2750a4e 0x32ce0188cb1992e 0x31ca65ac4610cc1 0xe042fc4c73805a))) (q (q (w 0x11cc0724cb78706 0x9d413385d69973 0xc1402d8a1e9977 0x32fe0cb821a997b) (w 0xac2660c1f500b9 0x33161828cc3817e 0x331e64181f70aa9 0xaba29cc53917ad)) (q (w 0x182c5a64bd78332 0x12045968604969b 0x14d629a8c24965b 0x17e2664c35d0a15) (w 0x178a665c5f500ce 0x182c5b4880b08ba 0x333e0af832c999b 0xa82668c19917b5))))))) (q (q (q (q (q (q (w 0x1c842d34cd384ba 0x335614a8c948e43 0x335e2fa82e51929 0x1e0266cc2db1929) (w 0x2c3c98011002a 0x9842d44cdb8f26 0x4400586ea84c3 0x5ca2d4c89b002a)) (q (w 0x61466ec0150016 0x2f2266fc2b1052a 0x19d41034ce1992a 0x339613482ae99c7) (w 0x339e15980e302c5 0x244c674c10f0f5d 0x1c8c1014ceb8292 0x1c9432a47238b4e))) (q (q (w 0x2d8e5b1852a99db 0xd52677c4e110f9 0x4746744cf187ea 0x33ce296873699d3) (w 0x285267acc6b1795 0x6ec4114a15831e 0x2c3ed4cf79026 0x23aa67cc011002a)) (q (w 0x77410b4cfb8c2a 0x1e9a67ec007005a 0x4400c4cff8222 0x33e64448cf89a03) (w 0x4400a800b0d55 0x545e14d03912e 0x292e52582fa9a0b 0x341e414818f115d)))) (q (q (q (w 0x147c684c08b11bd 0x4c00b81349a17 0x343e3068a8c9a1b 0x34461ae808b07ad) (w 0xc7a689c2290641 0xa240bc4d158582 0x274268bc4f9034e 0x346e10e8d198116)) (q (w 0x18a268ec08b1225 0x2b246464d1f8106 0x89c03e88d0991b 0x2d1e2058b469a43) (w 0x181426585bf1359 0xe1404f8042935b 0x140427e85f29a47 0xd741c888a89a4b))) (q (q (w 0x214a693c3d507a6 0x9ea45fca2b117e 0xb0c5934a2b801e 0xcf41a38ab09a53) (w 0x184438d4d2b867e 0x9d42dc471b893e 0x34be0bf82f09a5b 0x198a344c6890905)) (q (w 0xf945194d318942 0x129425086b49467 0x34d61cf855c9a67 0x34c2555c4651555) (w 0x166c61b4d31894a 0x144c1bd8aa8986f 0x1a944f18a329a6f 0xb1c15e862c8d4b))))) (q (q (q (q (w 0x14640198bda858f 0x32f60e88cbc9467 0x85a352c6a50641 0x34ee50d8d3983aa) (w 0x2ea428c8b6506cd 0x34fe04689ce9a7b 0x13326a0ca090a89 0x177c5394d43892a)) (q (w 0x18b469988e10e82 0x1b8c431831f1556 0x177e470869f11c2 0x29da555c1190c3d) (w 0x11cc2fb4d45843a 0x352630886d89a8f 0x343a297c52f0b29 0x16526a0c5611a82))) (q (q (w 0x113c58e4d4b87fa 0x353e1198b949a9b 0x35462de84350835 0xa926a9c3e71239) (w 0x2cfc52b4d55830e 0x26044d28b2c9aaf 0x356603c8218965b 0x84a6adc60d0c11)) (q (w 0x35761528079030e 0x343a6afc4a91239 0xb942fb4d0f93c6 0xfbc6a14d618ba2) (w 0x2b3434c43ef8c1a 0x1b62566c10f05f2 0xe142cb4d43856e 0x3340754d638712)))) (q (q (q (w 0x34a2066c105020e 0xb40d24d298c2e 0x359e23a85f89acb 0x32826b4c53317d1) (w 0x1adc3764ca18c26 0x251c51046b7899a 0x35b61148a769ad7 0x293630486a91499)) (q (w 0x141c285836f0a55 0x14ae1e0835486df 0x2aaa2cccabb0b31 0x2aee31c8aab822a) (w 0x294a6b7c5c50bf1 0x6cc0dc818d0312 0x81c57682a29ae3 0x138c2e185a69ae7))) (q (q (w 0x81a271c6f102f2 0x21c68f45c3843a 0x347e064827a810f 0x351a6bac08b0411) (w 0x24341024d7785d2 0x35ee2748bda9af3 0x35f60f681f70ab1 0x1a9630e82290d49)) (q (w 0x16542cb857115f1 0x2be41fa83fa95f3 0xfee0dd82f687eb 0x1874526cb071499) (w 0xabc02e8c068c3b 0x1872583c1991642 0x2c2230ec8e10e82 0x233a603c5370526)))))) (q (q (q (q (q (w 0x35fe190869f0ca2 0x16aa604c05d1811 0x7bc10a4d8189c2 0x27964f289049b07) (w 0x2e962a980651749 0x15226c2c1870a11 0xaba6c3c1cf0e12 0x34726c4c28f052a)) (q (w 0x47417d86990c66 0x6ec5254d8b8376 0x13602685929497 0x363637688fb1539) (w 0xb7c296823f15ed 0x364616187a49b1f 0x23aa341c68304c9 0xf9c47c4d9387ce))) (q (q (w 0x71c1868c8891f3 0x364c22c8c27042e 0x24b2644c1651836 0x364a6cac30d061e) (w 0x194447c4d979836 0x4b426148f98296 0xafc11681789b33 0x34c418f83210572)) (q (w 0x1944371869f099a 0x1fcc42b83e70296 0x115c4be8873114a 0x322403c8d9708b2) (w 0x24d45f7422d9836 0x22c47c4bef8d4e 0x1f449548f99836 0x116442b8c89844e)))) (q (q (q (w 0x306c116804911f2 0x23e65f78322845b 0x116442b807f1255 0x306c116821d1b26) (w 0x340cb8c08845b 0x7440948caa97df 0x92c0f68caa9b27 0x2fbc6c986e09957)) (q (w 0x322664480489b37 0x309e22c8c271b36 0x215c6138b8910ad 0x8b44ef8d9708b2) (w 0x248a116cc1b02ca 0x3174151492392b2 0x172c1324c278296 0x14340867d11aa))) (q (q (w 0xa84025801f016e 0x248c0a581470546 0xbcc3b082c31192 0x1d943ad87671836) (w 0x364c00c45cb88b2 0x364e3b88bef0ecf 0x1d7e6c98ba30ebd 0x277c3b889010ecd)) (q (w 0x130c0968caa8ecf 0x1dc40b2875f0ece 0x8b43bd85cb13be 0xa54176422d9836) (w 0x228a3afc22d0b97 0x61464a8b2b17fa 0x1cd23b3ccdf0cfa 0x296c0e38c9307ce))))) (q (q (q (q (w 0x7443b34735842a 0x65c182830f0422 0x366415b8735054e 0x2f0c11d88b68e6b) (w 0xc123b3ca5514b6 0xa9c0cb820b1296 0x12ec2e084950ece 0x234c49a85e70996)) (q (w 0x87419186a30d4e 0xc8e39a82b705e6 0xc8c024822711f1 0xc8e0b282b71836) (w 0x54005801117c9 0xc8a25dcc97030a 0xc3c645432388b2 0x2f3a191c1650646))) (q (q (w 0x59419186a3861e 0x8b43af82d901ea 0x12ec18781648647 0x1d7c16c83230ee2) (w 0x1e9207ac22d01ea 0x1164161822d959e 0x8b45c48c268647 0xc8c22c89231192)) (q (w 0x7bc18c422d9836 0x1e44ed4323860a 0x2c4405d81028e6b 0x23c046809d0dc2) (w 0x53c1918c8b143e 0x2af448e475f90ea 0x52c0a38089194a 0x12a43f988a510e6)))) (q (q (q (w 0x27f41dd84908ecf 0xc142ca80c303a6 0x33c13688b90206 0x27426186e10a3e) (w 0x1efc254808f011a 0x22e2067c17f029e 0x22d451686071692 0xf64067821703a6)) (q (w 0x19444c086e3099a 0x1efc25487670ca6 0x2da43a140cf829e 0x90419088b90d42) (w 0xeee3f98873043a 0x115c22780cf0ebd 0x8b43df8acf08a2 0x33e60d80f5029e))) (q (q (w 0x4ec0f383b112a1 0xc8426680cf0212 0x1944326869f0dc6 0xae41dd87670ca6) (w 0x1fcc4528873057e 0x114422b84a91052 0x53c11687bf159e 0x22e2067cc1b01ea)) (q (w 0x24d461382410a3e 0x1a7c353865112b2 0x20a425480cf1506 0x3d40a7822d0f7e) (w 0x1ea422c8ace819f 0x23ec620413b90ae 0x12a468484ca83cf 0x48a1d8c4590f4a)))))))) (q (q (q (q (q (q (q (w 0x1acc1ddc6250c8e 0x1e7c0c68083016e 0xa840a581470f56 0x232449182870546) (w 0x20e22c83b10586 0x42c04343b185e6 0x239447d814b028e 0xa1c26582b90dda)) (q (w 0x181a312c4a90852 0xae44728663075e 0x1b8c19084cd1506 0x194c32889810d3e) (w 0x189422b84511882 0x1fcc3df88290952 0x1241d88873114a 0x53c60d813b019e))) (q (q (w 0x4c43d740cf81ea 0x8e464b83050d66 0x1ac40e8808d042e 0x17435643b18f6a) (w 0x23450f46258a4e 0xc8c13a8bc30d5a 0x1cc455386ac8c8f 0xc140e981d10532)) (q (w 0x66429f864704ce 0x23ec4c08b7b0c4a 0x132c10e86ed0dca 0x306c1d884a90852) (w 0xec622c890113be 0x1a7c18286510a7d 0x87411c8321192e 0x1b840e8808d042e)))) (q (q (q (w 0x306c48083b1114e 0x6c433b43b193be 0x10a61578305030e 0x78433e82d10bbd) (w 0x10a413a8c970f7a 0x1eac0248c1b0116 0x177e3da879f0f66 0x306c2ef81091549)) (q (w 0x2b3c22c83b10092 0x10a22efc4591836 0x230c16a44298116 0x1a7c3a08223043e) (w 0x3b44708a770db2 0xec4024829d1836 0x53c2ef87bf0952 0x306c06782d58276))) (q (q (w 0x1ef2067c0f5029e 0xa1c191827514e2 0x23242e582d90a7e 0xa1e22c82b71836) (w 0x306c1438acf0f51 0xa54191428788b2 0xa1c36c88568763 0x53c0678287856e)) (q (w 0x16e2067cc1b01ea 0x1a7c2df89651672 0x19f418f88d51122 0x1a7c3288b0a81eb) (w 0x212460d8985063e 0x172e03e89d08a7f 0x177e186830f19f1 0xc841d981e91625))))) (q (q (q (q (w 0x1a7c43187410c06 0x59406785de8c4b 0x1ad42568b7a8c8f 0xa0c229845d04ca) (w 0x1419180f50d02 0x4240858ca504a6 0xa8c150804b003e 0x25644c0814b028e)) (q (w 0x2a0c34f86a10ca2 0x306c179881b130a 0x224c42e87d9110e 0x264a07ac8490f62) (w 0xc1415880e30852 0xd6c2f1426593be 0x157c6668625111e 0x180c168821d0956))) (q (q (w 0x2a0c43183210c0a 0x238434f87330e82 0xd6e13a88910b82 0x1f644438c1b04ca) (w 0x350c42487b110ba 0x2242132c8491836 0x27a443b8b7b165a 0x1f6c32981311302)) (q (w 0x42415880e3028e 0x1f64443835b13be 0x190a1adc7b110ba 0x350c1ad4429800a) (w 0x191c0a780f504ca 0x306c06788491126 0x48c32486c8819f 0x2a8a1adc0b90826)))) (q (q (q (w 0x12c1ad84491592 0x48a312c14b028e 0x5e432480038006 0x11341988d310d6a) (w 0x12c1ad89071592 0x24b415c814b028e 0x16fc30184f703d2 0x189422784570bee)) (q (w 0x293425284a1092a 0x1a7c3a083210356 0x26044d6412391c2 0xd6e32886e30ca6) (w 0x5e432480010005 0x12842528d310d6a 0xcd42264001892a 0x18cc55140038662))) (q (q (w 0x275a091c123092b 0x133c0a58625879a 0x28a2323c8e10dc6 0x51c0008337066a) (w 0x24b427b81e90572 0x1d0419086030356 0x17dc2df88e10d3e 0x1874323844f08ae)) (q (w 0x636c84950246 0x804091c2190091 0x80610e8079030e 0x12560b680b70d05) (w 0xbcc186830f0001 0x660d80cf026e 0x1a7a27bcba30091 0xc3c18f892d0c42)))))) (q (q (q (q (q (w 0x2dc56583ba8c43 0xc00f81470096 0x25644b2814b0546 0x24b40b6869f0ca2) (w 0xbcc1878621063e 0x415b82e7026e 0x2cea000c0cf1836 0x2774654401f9836)) (q (w 0x445e640b785c2 0xac4186830f01c6 0x277400f80b7060a 0x406782e113be) (w 0x7e55280488003 0x284a05bc4e90f71 0xae431c462186ba 0x27a460d861c8c8f))) (q (q (w 0x19361008aee8c93 0xeea331ca1f0091 0xc121ddc0850112 0x287c33ec1d3161a) (w 0x12450f83188d03 0x24240a580790116 0x17dc2018b568633 0xc6618c85d10b3a)) (q (w 0x137c0c385190f6d 0x16ac152835706ba 0xeec05c825f15b2 0x276c317895f0e4a) (w 0xc643de8ab512a6 0x1e7c3d5847905e6 0x1a0e0e98cac8633 0x192430e84a90631)))) (q (q (q (w 0xc6606780011836 0x1e94324c4a90c39 0x16c42d9855a8d43 0x306c18c86a08b63) (w 0x306c6a18001019e 0x16fc22787828633 0x26a2d9c5f50bf2 0x2332350c1fb03ea)) (q (w 0x193630489db0c9a 0xd6422b83e11511 0x6644d78c068d4f 0x240400f46ad93ba) (w 0x4c432489df0d62 0x306c08482e10986 0xac407b865a803f 0x192617082750646))) (q (q (w 0xac414c80f70bed 0x86a359c2e10646 0x1ab604681d10d5a 0xb844ef89010d62) (w 0x59430e84a909ee 0x7c35986491836 0x606780010632 0x306c00fcab90ec9)) (q (w 0x11445004319829e 0x434085808907b6 0x2ad44ed891d14e6 0x210c3e5884b0d4e) (w 0x1b963d484a90c93 0x1b923a1cb030bed 0x60008c1b0632 0x2ae218cc62f1aa9))))) (q (q (q (q (w 0x1e0e000876d1836 0x125444685650b3d 0xae40d881d302f2 0x2a0c10b8629057e) (w 0x1e404480850216 0x1a7c3a08a09043a 0x2a3446689db156a 0x2e8c024864d11c2)) (q (w 0x21743ec888705e6 0x1e0c0a7859f8f62 0x44248c1b1036 0x240435687da8c9b) (w 0x277c13a8ba30092 0x27a430246ad85c2 0x194c2df81311302 0x4240a385f70fb6))) (q (q (w 0xac435980f701c6 0xb844ef8c1b0d5a 0x43c186ad829e 0x1952000c64d019e) (w 0x11643bd40cf8632 0x180218cc8090996 0xc6425487bf18a2 0x2fea326c8e90633)) (q (w 0x176c5a787838652 0x202630784f705d2 0x54440489b10c99 0xf943bb464d82b6) (w 0xc2464b480987ce 0x193400048d393ba 0x23962058b6c91ab 0x33e2474c29900cd)))) (q (q (q (w 0x248e18488f9860e 0x194a000c00111aa 0x2356575840b16a2 0x1224a5c3091961) (w 0x4fc0b249518116 0x1b924b2c00112b3 0x306c249814f0c3a 0x301230ec00112ca)) (q (w 0x1b8401f81031712 0x9bc148826d15f6 0x1efc567844f0ebe 0x4ec25c8489045a) (w 0x306c30e8965029e 0xa4660d84f70002 0xbcc041822d0091 0x1b92041cc1b0276))) (q (q (w 0x1e41e1821d126e 0x132c37688fb0296 0x10e407c84bf0926 0x59460d85f7089e) (w 0x1224191817f14c6 0x4148813f0972 0x2a8c319876681f3 0x1efc3538acf08a2)) (q (w 0x3e460d813b0106 0xbb2041c001027e 0x3e630e8083051a 0x4fc25c84890761) (w 0x404180f90277 0x3e621e8cba8107 0x306c24982e10e85 0x3e6000808301f2))))))) (q (q (q (q (q (q (w 0xb52116c13f0001 0x8b40b280831836 0x8b460d828701f2 0x1acc16a40f981f2) (w 0x4ec25c81650912 0x306c00080f9027e 0x1db2041c64d0106 0x20c60d814f1572)) (q (w 0x212460d859e81f3 0x256207cc0f90106 0x20c07c881b0d5a 0x53c3b640f98002) (w 0x3d604180f50a7e 0x99209dc69f13e1 0x3d42ef84b90912 0x404180f91126))) (q (q (w 0x3d6306888e8003 0x604189230001 0x85a041c38708ed 0x4fe0e380f98472) (w 0xa9434589571ae9 0x28343ff8784845b 0x2834518878884cb 0xa460e68944850f)) (q (w 0x337216ac6331881 0x4ca176c1850022 0x28da099c0150022 0xb6425d4227844e) (w 0x273445143238562 0xf0e4518d048763 0x10e664a82ed0aa9 0xaba1cfc39f0ab1)))) (q (q (q (w 0x2c008843d82e2 0x12e604583d48913 0x220225fc441118d 0xc1229fc7bb0222) (w 0x1ad2099c2ed0266 0x2a92251c4a70946 0x23ec57544a78222 0xc8e64b83228b3f)) (q (w 0x2e422efcc1b1745 0x2d1a30ec18f127e 0x122326ca2113e6 0x2044ed45df8bbe) (w 0x30aa359c7630d5b 0x313404d46e5830e 0x1d0e08789d88ddb 0x1d3407b84250bf1))) (q (q (w 0x109617082b1055e 0x17e23afc10f14dd 0x45c50047678a5a 0xcfc19c85128fff) (w 0x32bc0bb8d50926f 0x325c57b495984ea 0x4ce074813292cb 0x34024c9c30f0021)) (q (w 0x3a24d6c00b002a 0x2c142ca49e98526 0x47440949f196fe 0x27f6021810693e7) (w 0x12c4506c0d50285 0x122607484888963 0x22d221ec1750879 0x3846a84a13941e))))) (q (q (q (q (w 0x1a441044a318562 0x32ec2fb420985ee 0x11c61be84708d23 0x17da526c35d0cc9) (w 0x29be1738a638ba2 0x17e2539c18f1855 0xa642fb4a25944a 0x2a966c887be9513)) (q (w 0x2af649682c31915 0x4400580150d61 0x2c00a86ae8d63 0x102c2d54acb8022) (w 0x7e40a14aef84ba 0x2e942aa4b03862a 0x16dc0648924960b 0x347c2db49258b6a))) (q (q (w 0x174463f4b0d8b6a 0x11c629684709627 0x1bd2596cce30a0d 0x124c2484b498abe) (w 0x17442fa4b518716 0x2e261a487f096af 0x28025d2c18717c1 0x116456e4bc3880e)) (q (w 0x2f8622c8cfa979b 0xe5e08d83970909 0x313a5f2c1ed05d9 0x9741164bfd831e) (w 0xa92116c18f0376 0x11b456a4c2784ba 0xbb2626c4c90bea 0xa8a627c3050612)))) (q (q (q (w 0xcb2654c9530c5e 0x19ec000808b0b86 0x313428d85070dfe 0x63c270822d1066) (w 0x223440d88911116 0x13dc4d882e90c1e 0x522116c0490bbe 0x167c36f45c3821e)) (q (w 0x1b7e30784f68b3f 0x26c43068471111d 0x8b427786df10be 0xe44386422d89ee) (w 0x3a400a8d5088e3 0x31361228c948e1b 0x3fa655c10f14d9 0x3a46a84cad8062))) (q (q (w 0xa3c14c85b699bb 0x249428080e899bf 0x27ba671cc9517a6 0x340642087bf021e) (w 0x34164758acf18a1 0xc44196831319c5 0x20f40dd88b099c7 0x22c30789da9a13)) (q (w 0x33860748ce09aab 0x26c43d8810f158d 0x338e41985c919c6 0x2043d8810f1495) (w 0x92467c876d0622 0x6ec671821d048a 0x22c6554d759066 0x36460dd81510f62)))))) (q (q (q (q (q (w 0x350666f84df1a81 0x1db45d980811205 0x240c1218cf89207 0x223c671821d1a82) (w 0x20cc0dd8d911aea 0x223411680490bbe 0x248c2ef422d8dbe 0x1222116c22d0dbe)) (q (w 0x2e72244c185002a 0x61c68c490382b6 0x248e10e80491b12 0x194c4a381bb0411) (w 0x282a104c65712ae 0x2d0c41e4a0b8376 0x338e000832c9687 0xc1c2444d4185ba))) (q (q (w 0x36462548d0a9aeb 0x2d9e0a88b670f61 0x292c67c8311176d 0x2d9c19681f5043a) (w 0x240c3b680810412 0x91447c4a4b85ba 0x12452588331a82 0x2d9a525c88d0bbe)) (q (w 0x56c3b6808b0412 0x356a104c2dd065a 0x8740dd82dd16de 0x177c44688330412) (w 0x1241168a4b111e 0x338c2ef42098dbe 0x2dac12188f896df 0x2dbc00085df05ba)))) (q (q (q (w 0xb7436f8a4b0412 0x2c12000c5df045a 0x35c4103420989fe 0x251c4ab82fb05f2) (w 0x43c3a586530cae 0x33e43b683110f62 0x1f6442e881b1066 0x240c04586df110e)) (q (w 0xcb410e81f50092 0x35ac329422d8bbe 0x320c27f82ec9497 0x22425b5cc95160a) (w 0x345c26f84e90b4e 0x634314890b1906 0x45417a81b10366 0x53410282070232))) (q (q (w 0x254c319867b0e4a 0x21743ec89070c12 0x18340458ba71116 0x1b7c419881b111e) (w 0xcb40fa821d045a 0x8b62ef80490002 0x27c62b689f113d5 0x13a444583610a15)) (q (w 0xc5c3798cdf09ce 0x8944f88a530c5a 0x35c44488207043a 0x28840dc81b304aa) (w 0x221c29e82fb05f2 0x20cc40d885d0fb2 0x146c2c141b98eda 0x1564445855f0a2e))))) (q (q (q (q (w 0x6c40c3818f06ae 0x8141038ae90716 0x223c45e8bb31422 0x28d44f189570372) (w 0x194c32a8657128e 0x1ec43b68b67021e 0x22c36f881b1066 0x4116815102b6)) (q (w 0x2c920dcc5df0092 0x26c45d1422d8116 0x1242c1c2e904ab 0x313a0dcc5df0372) (w 0x3a4099855d091e 0x31ac64a830b05da 0x1b7e12483070612 0x4ca2c1c58319c5))) (q (q (w 0x162c2d9485d860e 0xc1c21c8cf90d62 0x160c12289dd0616 0x325463281328b67) (w 0x52c46e8318917b 0x26c41838cf911bb 0x914045830b0b66 0x40dc86df0b06)) (q (w 0xbb22d9c5df0092 0x1b7e64a897518ca 0x1242c183250b65 0x1ed22c1c1b90bbe) (w 0x320c176889f1b22 0xc1c1848c9519f2 0x177c02480010616 0x12220dcc5830372)))) (q (q (q (w 0x3a22c1cc6b13e2 0x160c0fa8c950412 0x26c44ed4209851e 0x22c19684250b07) (w 0xb7448182090092 0x346c2ef80010372 0x240c10482af030e 0x40dc804905ba)) (q (w 0x24340a642098bbe 0x248c5b54425840e 0x7d410480010372 0x3dc3e188dc8b67) (w 0xb7414c828f0562 0x1240ad808b02a2 0x3840b848dd8c1e 0x243615882af0e9a))) (q (q (w 0x248e1598ce71621 0x8ac3b1810f0eb1 0x22c3a849f19742 0x27c449f83d28ea3) (w 0x243449181870ea2 0x27ac1cf838b0676 0x23745b581fb03de 0x22c0a882091012)) (q (w 0x1242d9832d02b6 0x40dc82dd0986 0x18344ed439f8bbe 0x22c104839f111e) (w 0xbfc57b42098092 0x13f427f8aa90aaa 0x122464a8185069a 0x410483070612))))))))) (q (q (q (q (q (q (q (q (w 0x62ef81b905ba 0x6e600a8c9519b9 0x54008800b0fad 0xe7e44f8aca8413) (w 0x16ce62083e51535 0x8222efc35d1155 0x1dc44d6420990f6 0x200c0f98b868ea3)) (q (w 0x248e2628c2891bb 0x3ba49fc4a90f75 0x116c3ca403b8076 0x524535880481df) (w 0x27c65a780e8935b 0x284618983110785 0x10a254dc02b14b5 0x2e6a214c7c7105a))) (q (q (w 0x340445a4acb8626 0x2c961f288b695d3 0xa025b3c3e70ef1 0xc244b24b6b851e) (w 0x227a4b2c2df13ba 0x75c2ae4b6f9726 0x6140058c98970f 0x14744784b9b8022)) (q (w 0x23842ff8c30974f 0xf9428e8af5024e 0x540b88c1c976f 0x1e9c08888309863) (w 0x192e070864a989f 0x1562612c52d1849 0x1c645ca4c658abe 0x2c2266ec22b1933)))) (q (q (q (w 0x32745ba4b0993ba 0x2e42671c8b71162 0x1eba673c6571272 0x2a7a680ca9d119e) (w 0x1ed43584d1b8ac2 0x350622d87988d63 0x1df26adc45b0f0d 0x10c0824d6b88b6)) (q (w 0x2b41c280449ae3 0x946914045814e 0x22fe0ff88be870b 0xda268bc1691a2d) (w 0x186c6a74369869a 0x241630d89049a47 0x2752609c6131825 0xd3433749d598d6))) (q (q (w 0x353e1a58d688cdf 0x2be2529c16d14a5 0x6041fa4af98302 0x14d616f853487eb) (w 0x132603c9dd180d 0x183c1ad404d98d6 0xe061c0866e86b7 0x29d2337c3431a9d)) (q (w 0x91c1fa4a758c1a 0xfd61f38b90848f 0x338e45c8ce31155 0x1e6445c8c9d1481) (w 0x353e0f982ec993b 0x241c5648a970ee5 0x35a60f681da952f 0x1d626c8c5611119))))) (q (q (q (q (w 0x43c35946ad8d5a 0x241c31981470d5a 0x1ace19e85b48d5b 0x364e418849f0f4d) (w 0x322a6cbc07d15d5 0x33e26ccc3110626 0xc1c6454d9b8622 0x36643df4d9d8612)) (q (w 0x367e50887bc9b33 0x27c400580111861 0x27742ed8307030a 0x36860fa8c3185be) (w 0xa3c14c8d8f0be9 0xd7443e4d8f85be 0x2e426d1c44b0cc2 0x12b43034da587b2))) (q (q (w 0x369e23088f0895b 0x4400a817117b5 0x32546d4c1850016 0x36b623087969b57) (w 0x5d26d7c1110289 0x66463c4db184e6 0x36d622c88329b67 0x2ad26dbcba1028d)) (q (w 0x36342654db9821e 0x270c5834d8d8952 0x14e44ea4dbb8332 0x358e6b180428a73) (w 0x12411f8a4f19e9 0x36f654e87b699eb 0x36fe4208a9d0f7d 0x1c82256c5630959)))) (q (q (q (w 0x84a390c5c109c2 0x2ae43bb4dc18e6a 0x30365b48c0c9b87 0xcb26e2c10f05f1) (w 0x365c3b14dc785ba 0x2ac26cbc8310f4e 0x13845264ab18866 0x304660882149b93)) (q (w 0x372e645845919f1 0x223a6dbc6331b6d 0x32d26e6c8b908b2 0x36d44204daf9b5e) (w 0x374603f877a9b9f 0xbb26e9cc410091 0x23469c4dd5838e 0x85c0f880449a73))) (q (q (w 0x35b66b680489baf 0xc1269ac1d51a69 0x211a6ecc1d304e6 0x26ba3efc8510fbe) (w 0x102c6c049af811a 0x157419d81749b03 0x376e6ec81d3060a 0x1f4a6eec2d31481)) (q (w 0x32432c4ddf8ada 0x37861dc80e68cb3 0x2a2a63ac0c518e9 0x1046784de389c2) (w 0x2344fa84b1015a 0x90400989af00d2 0x2f0e2078bc28963 0xc12678cdd50435)))))) (q (q (q (q (q (w 0x25e40084dd583a2 0x13fc2c84de5978a 0x6c46324de789fa 0x37a612282ec98cb) (w 0x348e3b08d231049 0x2c5a6f5c5610a8d 0x37b619f833d002e 0x25026f7c2871029)) (q (w 0x211c42885610c1a 0x1d624a0c8530f52 0x183445c4df180fe 0x293c6f24df38c16) (w 0x1e40458049047e 0x276c03f876a9bcb 0x12026fbcad31beb 0x233c5358df9823a))) (q (q (w 0x124120876494d7 0xe4408986889bf7 0x27bc4a48cea8d13 0x318a4a4cce90116) (w 0x17445804c6389f6 0x25be0c7896e99d7 0x1fb235bc3e70d6d 0xee46be83bd877a)) (q (w 0x37f614185d88fdb 0x214a523cd25148d 0x223a6ffc60d0c22 0xc4c64a4d919b22) (w 0xe445424e018622 0x13ec27e87369c07 0x381e4ae81469c0b 0x2db2704c6151745)))) (q (q (q (w 0x2c543df459f8b3e 0x12be25786049c17 0x1d941c8808107ad 0x18444234e0d90a2) (w 0x1e9c1ee8d969c1f 0x14fc38e4d979062 0x183454f471d9162 0x66c4a74e118ac2)) (q (w 0x4a40928176929f 0x214c09388489c27 0x3d630780f49c2b 0x234270bc07f0ec5) (w 0x4ca70cc07f0466 0xa5415841338486 0x12ee25d8c971c37 0x1b0265fc02b197d))) (q (q (w 0x4447034e1d8c22 0x13bc1958d6e9c3f 0x22b429685130b2e 0x228c4dd898906ae) (w 0x5843bc807f10e2 0x220a6b7c61110aa 0x11145b68e218982 0x17741b385169c47)) (q (w 0x189c45681870a5a 0x139c00d80390352 0x176c2bc8b1b17ea 0x28d403f87ef1142) (w 0x197c710895f089a 0xf7c1a0898b0e06 0x115471183d707aa 0x21bc450844f08be))))) (q (q (q (q (w 0x1e6c0b0877900fe 0xd06308885502be 0xd046b781111c41 0x195432b89a51272) (w 0x1de403f814b0ca6 0xd06308885502c2 0x314a1efc44f12c5 0x165402481870ada)) (q (w 0x9141848a151c0e 0xb7c28d83c3104e 0x1e8c3fc82b705ca 0x228c1ae83df09ba) (w 0x22ca1efc61110aa 0xb944d685f90b8a 0x1d143bc83c300fe 0xf7c456852d16fa))) (q (q (w 0x1304441849f0222 0x184442a88711146 0x184442a8d9f0682 0x284430888548683) (w 0x189e678804887bf 0x7aa381c2170091 0x155445941eb85ca 0x127c08889ad09da)) (q (w 0x220c35081fb03de 0x11a40f584c10786 0x1ef443888a314ae 0x184442a834107be) (w 0xd041fe877900fe 0xf7e19f86b28683 0x31fc66b8cd91489 0x15c42b587310a5a)))) (q (q (q (w 0x213c37d85048d67 0x137c227861117be 0xf1c02b85588df7 0x25401b8177073a) (w 0x9ac13881a10126 0x8fc122804701d2 0x146c1b286fb0492 0x165437a85910e62)) (q (w 0x16d452b8a390d66 0x11cc23789cd0b72 0x79c36a403787be 0x113c11f846b0892) (w 0x1cfc223404788de 0x11c3088bdf109e 0x17142b5851b0b2a 0x295c26f844f0e62))) (q (q (w 0x383a023c4fb1472 0x28242a183910982 0x184442884490da2 0x13a42af857119ae) (w 0x28e402386f50a5a 0x113c26f84fb14ae 0xde01b840307be 0x1122023c6111029)) (q (w 0x1844427405792b6 0xdc26080768127 0xcfc27d8a56806f 0x686308884c812b) (w 0xdf21b2c6111089 0xdc2f585d1192a 0x24dc52b8a3913a6 0xdf601b85eb0a02))))))) (q (q (q (q (q (q (w 0xe760c789730895 0x11ac60e80810f8a 0x8fc00c817106ba 0x5400880e90492) (w 0x8745e7800b1a06 0x2fa42c885710c22 0x11bc2278a571472 0xd1426a87e08033)) (q (w 0x1744280837d0032 0x165a00cc0370bd6 0xd942ae8de909aa 0x642e2833f0676) (w 0xdc28085d10bd6 0x15b42e886de8033 0x295c07380770026 0x137426083f1012a))) (q (q (w 0x15b407440379a4a 0xf7c07385bd0ba2 0xd1619f833d068a 0x349433785330e71) (w 0xcac531843886fb 0xd542b58595048a 0x1364260834506fa 0x2be201bcd25006e)) (q (w 0x17443864345848a 0x33ac64a437d80ee 0x13041a2837d0e62 0x17b4196446b94ae) (w 0x15d412284d90e8a 0x11ac1ef85d1030a 0xde00c80371a4a 0x64692836514ad)))) (q (q (q (w 0x17440dc446b806e 0x2e0429981f70be6 0xdf2359cd250cde 0xd542c88571192a) (w 0x15c669284c10d66 0x22c023818f1659 0x87411d804915ee 0x137c64a85af15f2)) (q (w 0x2be237dc0930ba2 0x17b437d837d03ea 0x17442b8851b0a5a 0xdc1b2846b0982) (w 0xf5a2b8c0191a4a 0x113237cc35d0df2 0x1bee14685b90806 0x22c37c44398872))) (q (q (w 0x8ec6be80490716 0x141437e8ac90872 0x1cc42b5859506ba 0x1dc049851b09be) (w 0x15c458085f30bee 0x130469286b306aa 0x6401b846b06ca 0x10e449089508033)) (q (w 0xe2c2a583a10df2 0x137c28286fd1592 0x35f42ca403786ba 0x1bec64a446b8ada) (w 0x1bf4564803708d6 0xd7426f87310a0a 0x152e03c8662806f 0x1b5447d814b1882))))) (q (q (q (q (w 0xa3420180e9089a 0xd7401b85b70b6a 0x137426083270126 0x146c59f834f06a6) (w 0x11a42e785f70be6 0x15ec68045718032 0x12422184031b2e 0x3c48f8de501b6)) (q (w 0x1cc42ac838b0742 0xc241898b0d03de 0xd4c26084d90372 0x1f0c1fe83d9069e) (w 0x163c59f81eb1aee 0x173c2b88a910be6 0x385a06dc01908d2 0x1bfc47d814b119e))) (q (q (w 0x146c2da84df0a0a 0x48a2bdc5cf0be6 0x142403c808b030e 0xf6449c88ed1722) (w 0xa84023412386ba 0x16e42bd82531a5a 0x1a2c368844d0806 0xd742608e0f0246)) (q (w 0xff42c780db0126 0x17dc28d82b70ae2 0x173c59f84690be6 0x17da00cc3410032) (w 0x12f421985cf006e 0x1cc43f68438806f 0xf041a785f700ee 0x214454c87a8808f)))) (q (q (q (w 0x174402340db8c22 0xee43f68553192a 0x184470640478782 0x91c11d89390092) (w 0x1cc406d837d0db6 0xd7470781a106ca 0x6b402340db8126 0xee41de80db0aa6)) (q (w 0x124c01b834f0782 0xde049835d0342 0x17cc2c885cf0a55 0x146c2968036808f) (w 0x134435988e3008e 0x641a084c109a6 0x113201bc1a106ca 0x134c2ca404792c2))) (q (q (w 0x2cfc21987310ada 0x34946b081b9048a 0x24e00c8341006e 0xef404983130979) (w 0x358469281b9048a 0x13041a08019006e 0x20ec39687a68127 0x134404940db9062)) (q (w 0x2041ce40198032 0x694638409386ba 0x15b42778aa88247 0x2fa451c81eb1796) (w 0x26c49b8597077e 0x686635866f0a5a 0x85c0f78bfb19f9 0x68463581a5005a)))))) (q (q (q (q (q (w 0x7bc5fd81dc835b 0x31ac0d6805d042a 0xfc42c480e6835b 0xd9626b85f68683) (w 0x56418b839d8532 0x166c0d681d3065a 0xb945e543b98032 0x8546b28216877b)) (q (w 0x31ac1de83b90783 0xee600c859b0342 0xee421cc1cb0781 0x642cd81a1035a) (w 0x164c27683408343 0x21f20d6c5950136 0x52a1a0cd271722 0xd742058047808e))) (q (q (w 0xee61848d030412 0x102c25ec49f14d5 0x14ae10486b11632 0x4742bdc1450899) (w 0x1562337c40b1b2e 0x21fc0d8838b0ada 0x25240878a7f15e2 0x19be33787af1062)) (q (w 0x20e43db89bf0979 0x166c337835d10fa 0x22c1dc852b0116 0x3c1408c548773) (w 0x68450f8c730122 0x12411f8bcb0612 0x5840af81590772 0xe742cd84c113ba)))) (q (q (q (w 0x135c16f8019184a 0x194c4a38a211032 0x6467487af153a 0x33fa0d0c4c102b2) (w 0x144a1dcc147119e 0x113c1ab8b0116c2 0x6f44af8661089a 0x14b41dc86530caa)) (q (w 0x12f600c840b02b2 0x102c1ae8b6d0f6d 0x26944af844d0a57 0x12f41dc86530caa) (w 0x12f60ac80190816 0x12f426081a11061 0x2c5420583dc8343 0x56418382090d62))) (q (q (w 0x68418480190982 0xf76306839e8343 0x27745fd44bd85ca 0x1eec205859e8cdf) (w 0x19ba2cfc60d1102 0xca418481a1097a 0x1ace14b82ea8cdf 0x12236dc8c91225)) (q (w 0xadc37cc21d160e 0x1bee1908d13063e 0x1c3616d8c2f0bed 0x8545ed81cb09dd) (w 0x1612396c239129e 0x1b8c38a84cd0766 0x72c10a43b387d6 0x1ce66bc814a87d7))))) (q (q (q (q (w 0x1cfe003800f01c9 0x28023cdcb671121 0x2802211c4230172 0x2a1a05ac42d016a) (w 0x26a216c6f503ee 0xb8c1e146f58ada 0xefc2ac47e1865a 0x22b600789828fdb)) (q (w 0xb4c30bc6170db1 0x57454984dc9193 0x2526330884682bb 0xc124adc4031a59) (w 0x33124b0c273017e 0xa9c65e497384e6 0x259c52049839982 0x256a4b3ccb50b82))) (q (q (w 0x66428c495b8b7e 0x23064608852937f 0x11324e9c12f0985 0x18bc4af82a5174a) (w 0x6b626081ac9423 0x189a50ac00108ed 0x17da313c0790116 0x43c4b44a45852a)) (q (w 0x144c5ef496984ba 0x102c2424a6386ae 0x344403f8dfa9527 0x6b42a9838b0a42) (w 0x141427088510ad6 0x111c368893911da 0x102c4278bdf09da 0xdc2968a390ae2)))) (q (q (q (w 0x211c422884d1356 0x1344227851b0982 0x1ea2223cc1b09aa 0x111c6ff44d1962a) (w 0x13845df8850888f 0x16fc18686f7179e 0x2f7c427840b0a36 0x14b401b859b09da)) (q (w 0x4744158dff1356 0x148660d84c1108e 0x17dc2b8c2950d45 0x111c08e882b0a42) (w 0x306c4d584c1108e 0x14861208c5a888f 0x23b43b287fb0a12 0x1b4403c807f0116))) (q (q (w 0x102c28d844d0af6 0x213c2608847006e 0x37fc4d5852d17be 0x111e22386a39836) (w 0x111c3d481110d45 0x111e60d84c1108e 0x298c22689a70fbd 0x211c42a84ef0816)) (q (w 0x1a8e2238c1b0982 0x1bde2fc88e90be9 0xa5c5e7856d171d 0x1bdc35185c50be6) (w 0x37fc4d580370b36 0x111c60d8845109a 0x166c2b886f68b8b 0x111c6ff89ab006e)))))))) (q (q (q (q (q (q (q (w 0x4443d4811d1056 0x306c26088470b8a 0x12140df8a66806f 0x12744a389a505f6) (w 0x26b4329835f06b2 0x44403f874b15e2 0x7ec64544478722 0x15c603f8776893b)) (q (w 0x321a01bc611006d 0x311c2e2c0110016 0x8ec59b8a188d47 0xa540f782ec8def) (w 0xa54176474b8bee 0x211617382ec8fbf 0x1c8a474c25d1079 0x1d2391c18f04ba))) (q (q (w 0x14b449b4075801e 0x9961328dee934f 0x25da02bc25d00ad 0x24dc554497797be) (w 0x12024d6c52d1357 0x102c22644818816 0x34041dc883094cf 0x154c1db80e68773)) (q (w 0xd9c01788fc9533 0xbb2288c51106f6 0x3841914aa98396 0x3ec47184dc95f3) (w 0x3ee03780b10082 0x1122596c67f1a59 0x278c48b4b3788c2 0x4248bca8d164e)))) (q (q (q (w 0x25d402f8a1f19be 0x74c26084e91006 0x2d8623788f293c7 0x86207cc1cb01f1) (w 0x330c4ac4b67978a 0xe5c3ff495984ea 0x269424d8499090a 0x73c3f4835f06b2)) (q (w 0x1d221cbc3910d7a 0x72c5de47498532 0x1ac436085a88fff 0x13041858209117a) (w 0xe5c20588a28d83 0x2184631889b00ee 0xd441a984f10fba 0x102c1cb4b7d8a02))) (q (q (w 0x1bac0b3869d065e 0x2c1e18c83065f 0x6e417680150022 0x2e025becb7d1703) (w 0x8241cf860d192a 0x32543068b7c9703 0x28a25bec39f0412 0x15225c7c4f909e6)) (q (w 0xe5a5d2c16b02de 0x102c35e8b8f0662 0xe440e78709174a 0x2e9612e8aae971f) (w 0x306e0b08b0b0eb1 0x30960a683cf0899 0x1e9c08e8c2f890a 0x102c5b68311060e))))) (q (q (q (q (w 0x241c4d286331592 0x1e9e2608b7d039e 0x20fc17d8c650c0d 0x120c459838b060e) (w 0x1ef4088849f1636 0xd5c28b48b38622 0x26944c088b2988f 0x2df43d381cf128e)) (q (w 0x2dc66f47a78982 0x1ecc1ae83970f6e 0x26945b6844d0f3e 0x241c5648003039e) (w 0x2dc2018748816f 0x130c0af8a60816f 0x163c2868214872f 0x104471815c9167))) (q (q (w 0x2be05680af078a 0x241a1e2ca491519 0xa5435c4a49806e 0x2d5e1728b568d73) (w 0x1ace2f986b30bf1 0x2b6e2b0860d15b5 0x9fa5bec3e514e9 0x19c3b3427f8192)) (q (w 0xe441e2406798fe 0x314e01b86d8878b 0x316e187830d1795 0x211a631cd231029) (w 0x1ad2632c037063e 0x2062638c45108ae 0x183c6af4c878cc2 0x330e5458818997b)))) (q (q (q (w 0xe7a2b8c1610ae1 0x8f452780ad03f2 0x1fc0458777101a 0xf6401b857100f2) (w 0xdcc37887c0815b 0xe441c98bf50c52 0x27ac1cf4373881a 0xf244b1844f1ac2)) (q (w 0x22dc4d284830716 0x2c542cf871d0ca6 0x220424f853f006e 0x2b46f984c10f76) (w 0xc441898b80815b 0x2b444f84c1006e 0x15c65308036815b 0x25d2056c0ad111d))) (q (q (w 0x644284459f89d2 0xc24183839e8323 0x325c70d839e8e3b 0x350c15847c1913e) (w 0xc2442980370602 0x301c67143018f82 0xc7c15b82b104a6 0x254c30487250d52)) (q (w 0xc0452f84ed0aaa 0x7ec0f7803710a6 0xc060cc87c10612 0x1f0601b82df1be5) (w 0xe7a406c3010565 0x298614a821503ea 0x2f1c5c0c3091795 0x21b444f826704e6)))))) (q (q (q (q (q (w 0x2fd4629885297eb 0x26e2406c80d056e 0x203415a4bf596ca 0x23412843018602) (w 0x20360e8805d0436 0x2982603c295073d 0xc041558c07038e 0x1c7401b8ab48557)) (q (w 0x214a530c3050212 0x8745e380371256 0xab410d821500f2 0x227c4368a6104ce) (w 0x3272495c30112c2 0x1e6416988e10e66 0xbfc45c82ab121a 0x24ac0e88853006e))) (q (q (w 0x1cc41da4a6190da 0x74c29381990fea 0xc1c2e24c0783a2 0x71c44f886d14c2) (w 0x24ac18082ab180e 0x314e01b89da94c3 0x2984108820d1811 0x83649582ab10da)) (q (w 0x2b7451a844f1449 0x8461ae84e112a6 0x32bc60389610d5d 0x28ca495c2ab0602) (w 0xc0410888ab0332 0x22dc277820d0556 0x1aba108c8b11256 0xc040e98961197e)))) (q (q (q (w 0x24ac01b82109257 0x315c14c839e8423 0x21b458882af1257 0xaac10683090602) (w 0x2f1c17f821292c3 0xc401582af04ce 0x227c43689610012 0x84610882ab0602)) (q (w 0x3702109c037039d 0x325c18481f5006e 0xabc10881d1113e 0x2346e143018556) (w 0x8424b0c0370422 0x24aa108c961139e 0x834155821103ea 0xc2449542118602))) (q (q (w 0xaac10683010422 0x2104161882a8423 0xc060c389708557 0x24ae440811d1079) (w 0xcb24b0c8ed0c41 0x2b324e7c2df1b42 0x10842094a2584ba 0x1732519c44b089a)) (q (w 0x1d044cc86030856 0x2aac323442b91c2 0xdc5298ab51216 0x6445d431b8636) (w 0x1736306860b116e 0x191e01682a7033d 0x276081809d0201 0x3a2081c05f18bd))))) (q (q (q (q (w 0xaa44694a618612 0x2f1c01b8734978f 0xd2c1c38690978f 0x99c13a8ccb11e6) (w 0x327611d80e8980f 0x2852657c267042a 0xd0c15486911972 0xd0e1398175068e)) (q (w 0xd0c10d8be50431 0x9cc38982ad04ce 0x17ec0724343978e 0x1c4e01b8ba28d23) (w 0x99c5f78be5197d 0xd0e15489dd0686 0x13da50acbb51115 0x27b454c4bb5806e))) (q (q (w 0x29841a18bb497df 0xd0e13382a913ba 0x222a530c0f51745 0xd7453349c7938e) (w 0x2ac0f881da94cf 0x7c64a488548157 0x32ba3f6c3b70fd9 0x25945da4caf83a2)) (q (w 0xab44ee8caf00ce 0x99c15482750686 0x220c5ba887e92cb 0x1ef45ba87b89973) (w 0x223a5baccb90222 0x26e46034cb99a82 0x7444b282a9178e 0x214a154c0490686)))) (q (q (q (w 0x1c4c1544bc78642 0x259453082a8980f 0x1c3488c068553 0xaa615482730686) (w 0xd0e4048bb3111d 0x112348c1d716b1 0x68a035c00700d6 0x2ed2033c2b300ce)) (q (w 0xaa4003806705be 0xffa033c27504ce 0xd446928de709aa 0x3f423b41a3869a) (w 0x2f9c65d88c70bee 0x21f207ec2a902ca 0x24f40a48b751a4e 0x84c48388fb037a))) (q (q (w 0x13042fb85bf0c12 0xf6407e83f11472 0x358c03c85330b2a 0x2864665803703f6) (w 0xa9c184823b1242 0x32bc25d89930332 0x19c0e889af0346 0xaa4133827504a6)) (q (w 0x2c22033c013000e 0x3f666089830332 0x277429a82a71019 0x9d407e84bb09fa) (w 0x213207ec2a904ce 0xe7c074875d13ca 0xacc15b82df0f82 0x32c20b2c2a904ce))))))) (q (q (q (q (q (q (w 0xaa40b282a713ba 0x5941848bb482cb 0x332a033c06701fa 0xb8461c40fd8a1a) (w 0x954024416593ba 0x12ee6358bfa8347 0x1c820d1c1a3047e 0x320c44b85a90ac2)) (q (w 0xf0c64a89f11b66 0x9d4106825301d2 0xbfc0d184f704ce 0x15520d1c9b10612) (w 0x138444d820d83a6 0x179c39989f70b4e 0x2e8c233889718d2 0x336c27e84ff0a2a))) (q (q (w 0x325467c8c8b1926 0xa9c16e80e90786 0x94c4d881a3056e 0x68e184826704ea) (w 0x176c16f8b4f192d 0x30c20d1c3090346 0xc246ba45358612 0x16a468d889e8bcf)) (q (w 0x25cc6ec820b0a72 0x13ec5538c93017e 0x1d42390c1830a02 0x8f443d889f07de) (w 0xc144568131047e 0x24d4390817103a2 0x1ed42548b7b0e8e 0x1d3415882af0616)))) (q (q (q (w 0x13ec55383c310ca 0x2f5c28083090306 0x229c30a8ba3100e 0x14d40d185e71112) (w 0xfbe11f8c6a8347 0x225c1f78ba7113d 0x2e8c2338c69124e 0x229c44487930c2a)) (q (w 0x14d427d818109fa 0x119e0d182dd056e 0x31a22f3c32517f5 0xb5c67c8c8b1c12) (w 0x68c23385e70612 0x121c03b41a38a6a 0x3632219c4330b6a 0x56c6e344679246))) (q (q (w 0x1adc3bd823d08ce 0x21046cc84a9021e 0x32e2233c9b10346 0x183c484448787ca) (w 0x287c03c814a8a6b 0x7cc63745358a6a 0x36922f3cb67042e 0x1d4c44746b780f2)) (q (w 0x18cc49c86b70b2a 0x222c03c85c30cae 0x2c1c0fd8a1f0f62 0x217c11b82df0626) (w 0x1ade0d185351066 0x1ec450f80790e85 0x26cc0d188330626 0x179a29ac5350d6e))))) (q (q (q (q (w 0x179e11b818102fe 0x14d42f380790b05 0x1ff43fa45358d6e 0x337c3a487310916) (w 0x142c56886fe8b07 0x29fa2f3c88b138e 0x13b42f385550362 0x43c1ae85831122)) (q (w 0x61c18887b11066 0xac45eb888b1b12 0x68c67c82d7051e 0x26c22c1c4c30a6a) (w 0x58c07b89070f86 0x2c2c31983110532 0x3de29a8cf90eda 0x26c44b1844f0f85))) (q (q (w 0x222c0878ab506ba 0x55458387b10532 0x68c41980f7047a 0x14d442f8cf905ae) (w 0x224c6878c1281ef 0xa644c385371116 0x33d4196888f043a 0x160c2af888903fe)) (q (w 0x14de29a8cf905ae 0xb5c29b80f718c1 0x2eea07bc53519f2 0xd6c371846708b2) (w 0x36f430784a90ca2 0x3dc0d188390f6e 0x119c4d88bcc86b7 0xb5c188835b01ee)))) (q (q (q (w 0x113c3078adc8a6f 0x3dc1ad85370f86 0xd6e16b82990622 0x6644e18987160d) (w 0xd6e16b818306b6 0x14d416f81650911 0x2edc681416586b6 0x5942338db31b96)) (q (w 0x33d41cf8619192a 0x3dc29a835b03fe 0xb7c5a7848888cf 0xcac5e545378bb6) (w 0xfbc5b745838912 0x14d44d88dcb0b06 0x594233835b01ee 0xc4c3af87b081ef))) (q (q (w 0x20cc07b80490116 0x267c07e41658346 0x251c4f7888d160a 0x7ec0878a9d0ca6) (w 0x12418987b103de 0x3dc57b81a31066 0x14dc0b28253055e 0x3dc0248d5505be)) (q (w 0x3f607b804904aa 0x3f20b2c4ed18f5 0x3dc27b41a38532 0x113c3078a1484ab) (w 0x68c4d88c7f0f86 0x22c12a80fd05ae 0x3d407ec0f70092 0x8a42b088508347)))))) (q (q (q (q (w 0xd6e01b85870afe 0x18cc18f84d1108d 0xdc47089070d3e 0x31fc23682ea87df) (w 0x5fc12385cf163a 0x6046ab842c88cf 0x13461f483d488db 0x19fa29ac07f0ec1)) (q (w 0x10d4280865906fa 0x9d455383b51aa2 0x179e16d8b128b07 0x2f8a33fc2e11251) (w 0x6645ed800716ca 0x58411e832c8d6f 0x1d0e4d3886c8e43 0x10ec4f08a5708ed))) (q (q (w 0x31ac63f8767150e 0x30741298acc8e8f 0x322c2b685948ebb 0x94c15782d70656) (w 0x194c4a38ae91b8a 0x1dec3df807d0b86 0x5640b0860b1082 0x182c64547c19362)) (q (w 0x65c1838c9a8feb 0xc244a582a9055e 0xaca3fec2df13ba 0x182c6ce42a98552) (w 0xb60168a9a900f 0x7bc3ef8c95131d 0x1f7e14a827514be 0x5cc0bb833d0769)))) (q (q (q (w 0x9d43ef82b0901b 0x219622c84ca8fbf 0x353a154c2a9055d 0x68c01b48ad89fe) (w 0x6860d080368347 0xda325c2d90c95 0x68c5d144bd897a 0x11b64d3846c8347)) (q (w 0xeca24fc49f0d11 0x7ec10643b38c32 0x1fe669287f88d13 0x34da463c61b1c31) (w 0x182c4b34929926e 0x6160c285c49297 0xda2e2c6110db5 0x5ac0e1466f8cde))) (q (q (w 0x119e4d384668387 0x2b3a36dc807006d 0x18642d948078c1e 0x186e30d86fa8b67) (w 0x2f0a211c3350845 0xdc5e346fb866a 0x25966928a3e92c7 0x2ba258c14f0961)) (w 0x60407d40af89fe 0xdce1e4837281f7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(1,2801731),(2,14794586003383372562438),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,1121528813466951794),(15,105562780991552),(17,15975195640698048151559),(22,1094477526070321287),(27,1572993),(29,5679728347962234942316563449118726),(30,479173073410974460017327329520702634205198),(34,53198639705774138227523718),(35,5503500302),(36,1425454),(38,75264524646595972656660652),(43,4243147498804342095927),(46,96768768655499),(51,1121499123834839179),(53,53199119357152700186869899),(57,8670987639222433071242),(58,544755278406032920444407013520),(59,1099011914909565140),(65,1049461873043996824),(67,14942159963120948363279),(73,3800425626191167610897),(74,1085492319867273425),(77,1121528814205984944),(78,65288783350142316842197135),(84,1094503917638443208),(85,4746598883509989897574609851596936),(86,1080934836585889873),(87,39382943432330650099564752373426561166),(90,16617236399593237087901235419493253126),(91,1094474225723375707),(102,534845714274322056791045767302),(103,157791126216754),(107,2744448),(109,70730204065627242857185294),(115,1062978719844090060),(116,125356406628524),(119,1035911484024823897),(122,16107962497),(123,123158255820975),(124,1058442131310518414),(125,37388756603024973028785602511607373969),(126,132506185113783),(129,119860794843279),(145,8486322025807343648902),(147,62128917282904),(153,564566551492587887194153386129),(156,3166841946426044148032764345832170247262806042),(157,15200693613226860339217),(159,842269349196734606),(162,23018553358),(174,564568668108990981562980049041),(178,73148720008360224731021484),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873793445264703622),(190,873797843311214726),(194,1026919682832433294),(200,13208337187766832324615),(202,10847144907794660253702),(207,100067236438150),(208,1121528813467213953),(209,15033884719),(210,126456052375686),(212,7302553858654636807934968194465862),(214,75264561580639609889235120),(218,2170465435547780508135207559380998),(220,1094500068407804076),(222,3416435),(224,163425616307353245215308726278),(225,262473513392659557448776220682),(226,10994736881380184383498),(231,3408000),(236,837765199746654346),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(243,3547183),(245,1121515068766822581),(248,12618662937386810015808),(254,14564253847),(256,3288653839),(260,119858848432218),(262,1062978719843836079),(264,1080966727188471920),(265,3408064),(275,1950129011758063633),(278,70374113493039),(279,123616834470152191827386402),(282,2271877479334687806636249575604240),(291,9187564032778806075537),(298,123158255820928),(304,576524531696025650),(305,282280554095039643588122443794),(306,1116998272919207993),(316,1094477525197996179),(317,837769598330101906),(318,1089973376620331187),(319,1089987120515678387),(320,1089973376486105234),(323,1116998270905163831),(328,1085496717980688557),(340,1121499123901980838),(341,9150449853946866901047),(355,123617129618052973334986786),(357,1441222253865246745),(362,3514415),(374,125356406571179),(382,576493191252230170),(384,752171509736661006),(385,8855495625551522644155),(396,12987624806370683912289),(397,16616688747295328213824348773471567878),(398,202317723664461),(401,8412557571358731739286),(407,70727547518295754356449371),(416,12323479010009252757518),(417,131956428898385),(418,75264524556531677361873069),(429,111229809345525637985206319),(434,1121530462734844065),(435,13423403142),(436,1085496168560730313),(439,891425031574052344718489354278),(441,487303293019059619420845367396303223668742),(444,96768768688143),(446,75264598415575463453425836),(448,136905439715529),(450,14026924169),(459,981890833988296857),(460,100957481266341228285886534),(462,1121520014622892193),(463,131953476337776),(464,119860459298954),(465,128656552321162),(472,15369650290),(473,1855545175393804336),(474,1094498968359362743),(476,157244794028188),(477,222849156487367541195838472207),(478,75264044855604722401665196),(480,1035927981665935530),(481,133052987965554),(482,576520133112717354),(494,131953476337793),(495,16376553667),(497,6510313560),(501,1058442681200779430),(502,13577312604388663763017),(503,119859653607480),(506,1504258906900275214),(509,1414189110826254383),(521,12470512453668838203410),(525,119860996235410),(526,133055538421906),(529,2028471242300489109506482273075206),(530,216198623187386382),(532,10220333918252827754502),(533,13724954117570558787636),(534,1121528813870252205),(537,134156727894237),(538,133605831123122),(540,8671005642625155195053),(542,7158165463545855164550),(543,70373710807054),(547,32342455433366076299386897),(563,616567590700032046229385224337),(565,1085496716772851885),(566,9187573055923462873261),(568,508965587872096273),(570,9187505488733100589209),(576,1558308699163549722),(579,8855446045266509766737),(580,1026921882392625324),(586,282270278373146871828672757766),(587,8264979100320718872634),(590,136355348119672),(591,481935191867473949),(593,123314123386407213708361757),(595,70374851469341),(598,1711438234326245405),(599,114859759901112008771862593),(600,4888625281333112397053201380155531),(601,8412710713539151020189),(604,183623811121199),(605,1085473625619169455),(606,1121528261027135617),(607,134702188167317),(611,19194404878),(612,1121523865061171353),(616,1504264402646474766),(625,549957784193497929607120731413282958934050),(626,194621209362531),(627,194621209395299),(629,297140974714950986839901093940),(630,16242229475),(631,16242262243),(635,1425536),(647,128106460790951),(648,71032915320553545561235631),(655,193521630584924),(656,1085463727195668519),(659,1094477526137757862),(660,1121529913046376658),(661,12766182812690930163783),(663,596758131924678838390158278832),(666,100065222246415),(667,1121502422369730732),(668,9150670556728430821548),(669,136355549880520),(671,1080983767806246939),(677,11610210319),(678,109962371137673),(685,9187577560622870315190),(696,101166680899713),(697,131957302051020),(698,132505111371949),(699,131957301805228),(701,45084674572302),(705,8966135553197946101932),(716,596758433233548811791408177292),(718,1121529911972421813),(719,8966176092743498285194),(724,128654941454442),(726,414381199000289294),(728,9187573052623585460403),(729,62128917250095),(737,157234122432526),(738,409863304178499598),(739,594278925565772367527794114587),(740,1121502421899804825),(741,26391433494545),(742,133056007512178),(747,134706416484532),(748,136355885252788),(750,1121529364297220297),(751,131956831289415),(755,9187573055923462529205),(756,55497419007053436558229601451265015874),(760,1504313883556110433),(765,1121520015226888345),(768,1585337445699559504),(772,3539072),(779,8120705080),(781,11806956645352945360961),(782,3800389597394148646926),(783,14351864145614343323654),(784,1612345298024587311),(785,14499438098204019736582),(786,70374650421263),(787,1026923531458625551),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(792,508965587134193681),(793,3514655),(794,3547451),(795,517967839324995634),(796,14315123789751604543522),(797,109420847483397314911485994),(799,3350793),(802,3514649),(803,833264349032538255),(804,7084126238389259730973),(805,100617461899411),(806,4280162589089502519322),(807,3514653),(808,3383583),(812,116010826260627),(813,1121529912375042229),(814,14647165183078376472610),(815,3187043),(816,188024206614616),(817,11610996782),(818,13208413754460270772294),(820,10884029409635961733186),(822,8929021365024385925136),(823,9187491961439597633665),(824,3383599),(826,2941231),(827,25841342136334),(829,3547439),(830,71031476294353117611524250),(831,1121523865665069209),(832,71031476294353116537766030),(833,8670811983992216232071),(834,517946396431958054),(836,1058470169796796589),(839,3547447),(840,1080993118353318027),(841,70372704010266),(845,1040432681274515591),(846,80273610948709),(848,136905372786861),(849,72846451628423431014703246),(850,508965588275044399),(851,8590729289),(852,3547457),(853,1035908187906162790),(854,837755302262603823),(855,1080944184179867760),(856,98967590502428),(857,9187523502581048852632),(858,15052993570294320398402),(859,8523413677836462317741),(860,16712007861),(862,8590606406),(864,8301904130713798934656),(865,183625354707018),(866,6912868369),(869,238052857880632),(871,9187564043226314383554),(873,1504264404861722698),(875,59380138115101),(876,8590467128),(877,16644530305),(878,3514715),(879,1058465771280498826),(880,1116972981198831736),(882,196823789404263),(883,19193798731),(884,98417969029258),(885,1053922586415644778),(886,616566985868155841590272065680),(887,175926222979120),(890,9187564045425672847533),(891,1085495065290580110),(892,8523269561548873801774),(893,284756435243629658348332335110),(897,96768432914478),(900,3416427),(902,1121515066753458342),(903,2974031),(905,1572911),(907,1657386792460812385),(908,3022976),(909,522467590057500701),(910,131954348875888),(912,1013416031379906705),(913,2353044271366085089298874074783786),(914,3449203),(915,58829979230225),(916,1085496718383251629),(918,8929264559408224190609),(920,15705358563),(922,1171584),(923,1044962122311057582),(924,26391433527310),(926,1090000867430719627),(927,10201784459),(929,136904701403248),(930,132506721984685),(931,75264524642092373029290136),(932,16309174453),(933,1121530462936432811),(934,101167352135815),(935,136903694680181),(936,98967590404112),(937,3506289),(938,14942407690241203339330),(942,9187347844051893706781),(943,32438948700174),(947,1121528813870317752),(960,684627416971264024),(961,1026926830463344801),(973,1089994264790581329),(976,16443654365),(977,1121529362955043000),(979,73148867537256476228714587),(982,576519583088468048),(992,41210956445088265989117835793998553135),(993,1121530462130938039),(994,819735405792378934),(996,837749804301860922),(998,864771402066083904),(999,190770636734478),(1000,229256765276268),(1001,9150670557827942441133),(1003,981864992377716826),(1005,1008886590141939808),(1007,1094477526070411414),(1008,73147133322625620112515186),(1010,43985431379985),(1012,576519582350270546),(1014,129206643695786),(1016,614091710584585833374241325254),(1018,136351522848897),(1020,1121529363693281496),(1022,1121502422638190767),(1023,129207784300717),(1024,1058448728716075162),(1025,1094503917571096746),(1026,1558304301117038618),(1027,6510280733),(1028,131951059804241),(1029,299615645683329272013247643682),(1030,73449143448125039587704966),(1032,15089733922307694616582),(1058,9187505471138766872729),(1070,8412697188445745152156),(1073,175929981149237),(1074,1585337445699559516),(1110,15906275499),(1113,72846377854976078946623658),(1118,8670951602178674229404),(1119,1080969473349263407),(1120,100954161239721376408453184),(1121,1711543786435780661),(1122,117269494144196338226946082),(1123,62126769504273),(1124,8120705049),(1125,9150621011627119288416),(1126,8590467120),(1127,19193880635),(1128,576496490189815822),(1129,9187347846252125937843),(1130,4280162589088898326542),(1131,1094503917638443206),(1132,14942272563556993163270),(1133,13872496542763753201752),(1134,1094503917571096749),(1135,2891790),(1136,3383424),(1137,8412728729037172129949),(1138,190223229870109),(1139,576527280542253112),(1140,8855274888140710928435),(1141,70375254458448),(1142,3481959),(1143,4722884455657577693222),(1144,576527279736946744),(1145,131957033582792),(1146,3023183),(1147,576522881690370096),(1148,1008912431953838176),(1149,3547423),(1150,1058448728514674830),(1151,11142297321521979711530),(1152,828762948495417479),(1153,1085473625417654417),(1154,1441214007528063023),(1155,3506304),(1156,2351232),(1157,70372502724658),(1158,7158165463548002771082),(1159,102816485294234),(1160,15839617219),(1161,157236270161934),(1162,8633918497494601515146),(1163,38690090848689662831632432),(1164,8965991420966902775942),(1165,109962371203209),(1166,70375254491216),(1167,1062978716488294539),(1168,1085496714558021771),(1169,136349643186265),(1170,9003105606937009922230),(1171,1044962122311065775),(1172,127558852821201),(1173,1080983769819512859),(1174,100067639132214),(1175,9187491964736656015496),(1176,8929061901822569136274),(1177,102266997932188),(1178,3514721),(1179,15571148995),(1180,3481935),(1181,70374113460238),(1182,3514703),(1183,1080949679992873053),(1184,72544183234994528905068603),(1185,38689205310399632647012378),(1186,1085496717980573866),(1187,3416379),(1188,12618554836696934580288),(1189,544998782937792537),(1190,7121280983149728497820),(1191,1040428282691068039),(1192,1425423),(1193,3440768),(1194,1040432131049119914),(1195,3481903),(1196,73450287164279157398134922),(1197,1094477526070108243),(1198,157783677132838),(1199,3449175),(1200,1914086473058410543),(1201,1441283835039711280),(1202,75264561576132710451806408),(1204,517946396499173405),(1205,157783609983014),(1206,1292596318933803046),(1207,4722830383870988599310),(1208,576487143736918030),(1210,1058470171877130378),(1211,8486367013418729734158),(1212,792729753295634571),(1213,1040432131183337622),(1214,1117015865104736310),(1215,1121529913046130869),(1216,3416445),(1218,9150593972441799458873),(1220,56630754623505),(1221,14315123807345938333762),(1222,9187573042176412975271),(1224,16309330098),(1225,1026923531458551947),(1226,1058448728581857446),(1227,1062978718233223343),(1228,8590819420),(1229,2176968032516785356826),(1230,265742617940377626),(1231,1094504467595583658),(1232,3383631),(1233,508960090112999438),(1234,3416411),(1235,136905372786883),(1236,1094503917571162290),(1237,127558852821192),(1238,1121528813870399688),(1239,1085463728873414795),(1240,16644833409),(1242,66497229585940075653529739),(1243,1044962120432017583),(1244,1040432130981970062),(1245,5906153486),(1246,1080959577744744497),(1247,1040455772025577647),(1248,842269348726947979),(1249,15503745190),(1250,13208413754460270542886),(1251,8634112177563386011744),(1252,8633913992245169733770),(1253,66196252509633430609363084),(1254,16309330130),(1255,1121502422638190752),(1256,26391433494542),(1257,123157852938387),(1258,1117025214578606256),(1259,8590655558),(1260,8590147598),(1261,1048590),(1262,16711983288),(1263,842274297670213779),(1264,132505715417264),(1265,73450914551760239201837231),(1266,576522879072927791),(1267,183632065593358),(1268,134705476690092),(1269,15772237997),(1270,131957301846188),(1273,837769592356388891),(1274,6494024117452704669832),(1276,1116998273120780461),(1277,8486484158686758821927),(1278,534850550051387489403224064134),(1279,4722911482202137485337),(1280,2028448957264014187361744988487686),(1281,29922832695026112912244742),(1282,9150639008432972570679),(1283,73450914551760238665105602),(1284,3481963),(1285,3947868971642804027406),(1286,66498779112442267255906444),(1287,9150422825756194070571),(1288,15533198965827682361394),(1289,9150639005139001606187),(1291,129207784136843),(1292,1085463729074946190),(1293,129207784038539),(1294,1116999922856960055),(1295,11745468558),(1296,1414193508872806426),(1297,35738087735338),(1298,63225878470685),(1299,56831271429371022594851248245039448098),(1300,576524531696156754),(1301,837769598330101899),(1302,208914793455708),(1303,70375254482969),(1304,73450582451795925199634585),(1305,12619095225769587687442),(1306,3449191),(1307,238052857880624),(1308,9187505493132019597506),(1309,8412692695292619317442),(1310,8707727987383959380032),(1312,13872528070710124806169),(1313,119861331779730),(1314,136905573990581),(1315,9187577558973267247304),(1316,3506368),(1317,1292596318933803034),(1318,1612355194636263522),(1319,106115020226720),(1320,102266796662930),(1321,2028404386284037923462673126735878),(1322,842273746773524627),(1323,8892357587952331268290),(1324,1121529363693240532),(1325,1094477526070509718),(1326,136905573728361),(1327,1094477526070542490),(1329,1044959371249377344),(1330,247615514018863101733507317766),(1331,188024206712923),(1332,70374851321873),(1333,50583642456123),(1334,32438411804686),(1335,1121529912375025817),(1336,66528171720760),(1337,1612345848115945519),(1338,62129588273200),(1339,532528),(1340,127007620407462),(1341,1099011915513651410),(1342,3959767066),(1343,3959767069),(1344,1085463728604979342),(1345,21475369016),(1346,1630365194696540234),(1347,1121528813870252208),(1348,136903694680245),(1349,1630361895557619754),(1350,3473536),(1351,62129588469840),(1352,9187577559523492823249),(1353,1558308699096301594),(1354,132502963167313),(1355,1035907087723069456),(1356,1062978719844090065),(1358,19193618461),(1359,70376529690716),(1360,62871522110311706454532236),(1361,28723388481),(1362,9150404801458388541468),(1363,1099011914909311159),(1364,1058471268838662315),(1365,14351864159359312551942),(1366,1067482319471329453),(1367,172629432950834),(1368,1117026313419071698),(1369,106115087179830),(1370,1048602),(1371,2744334),(1372,1048593),(1373,2028404386283927211470834052063238),(1374,9150404814659708788793),(1375,188023401283666),(1376,8966198612941531087050),(1377,1657386792527921249),(1378,571996610502353175626967859374),(1379,70372703944730),(1380,3514711),(1381,125357278863499),(1385,8590680123),(1386,16443654356),(1387,28790448187),(1388,188024206442515),(1389,7785554027),(1390,8590778456),(1391,1121529913046163637),(1392,106115422928950),(1393,23689961528),(1394,576527276448301081),(1395,1121530462130856089),(1397,157236269916174),(1398,106113609965617),(1399,13651108582384392953911),(1400,40686628061198),(1401,109413756493959),(1402,544999334170386520),(1403,1035929081647349934),(1404,8412557571358731739283),(1405,8929066404873044705419),(1406,74962256293719262832951494),(1407,172629432950826),(1408,1121530463808970968),(1409,544751652587908354480348020884),(1410,1062978719843827886),(1412,9187568551774012244148),(1413,2342929),(1414,9003105606937009897652),(1415,1121529911972389045),(1416,873796744135131270),(1418,19193880605),(1419,8966135548799832473746),(1420,102266662387770),(1421,190222692999197),(1423,247613398103512853256054390794),(1424,1040432681274695830),(1425,282281160218219458583758716934),(1426,1090003058870198353),(1427,70373106712624),(1428,12507189738243388162054),(1429,7158124910807975280774),(1430,74962366888605413948203191),(1431,8597223194669492920498),(1432,103373709565070952723218466),(1433,16645005524),(1434,75264635322574957228515506),(1435,188024609194009),(1436,22952960088),(1437,1269888),(1438,8523413684433464967302),(1439,9187573055923462873301),(1440,8590680093),(1441,8855274904080005603375),(1442,50583642456090),(1443,13651113095329869160503),(1444,1121528813870252141),(1445,38689795678274731679236166),(1446,8121114716),(1447,15369437304),(1448,986403777450582091),(1449,11437499272096421175334),(1450,28790423634),(1451,1121529913448865973),(1452,131957167767722),(1453,8590147601),(1454,247615514018863101183751503878),(1455,30226503176130749656219666),(1456,9187559540726467141849),(1457,2434166482744992868098160277864488),(1458,127008760782983),(1459,8412584591307429953678),(1460,279807395206457740615961870370),(1461,133053390676114),(1462,190221619183645),(1464,1121528813870399654),(1465,1414162722278776874),(1467,113652604392412726822567977),(1468,1666395641519816795),(1470,62129588412464),(1471,132506990485680),(1472,8412584595156056277167),(1473,74962366992199753001500882),(1474,22951952391),(1475,1058470170803527819),(1476,614091710584585833374241366214),(1477,183624683593798),(1478,129207784546474),(1479,70376462573659),(1480,183625354706958),(1481,70376328274008),(1482,13577380161131920097297),(1483,222108463186019),(1484,1085496717980950733),(1485,125356406571175),(1486,1085473625417711761),(1487,193521630584920),(1488,1080966175620202523),(1489,1048623),(1490,1414193511020322871),(1491,4722911480553876947000),(1492,127008761258150),(1493,2028448957264014187361744988528646),(1494,73450951463264434129682626),(1495,133053122240658),(1496,8929066404872709161106),(1498,1573038),(1500,29058883643),(1502,129207784284330),(1503,129207784399021),(1504,1657386792527921232),(1506,8412584591307564245134),(1508,1117026313418735794),(1509,1026919682899566764),(1511,105565197271104),(1512,824256600088977543),(1513,1117026313418776754),(1514,130307833077932),(1515,1040432681274720431),(1516,102816283992218),(1517,127008760971398),(1518,1094503917571063974),(1519,126456722677824),(1520,8120967248),(1521,6862977020473640075402),(1522,125356406612139),(1524,72846340947976033335263408),(1525,1504261105521393734),(1526,1504261105521393678),(1527,8855495625552462225580),(1528,119857237205085),(1529,8486321992267675230262),(1530,8523413676186657964167),(1531,8670987648018593210506),(1532,1058470170803527855),(1533,1026926830463353007),(1534,108203104088588605979025455),(1535,123709286932626),(1536,1040455770549117063),(1537,8412728724089973784721),(1538,96768768532615),(1540,7158165463547868733606),(1541,1085496717980590253),(1542,7707602885632002750736850020007970),(1543,130303873360038),(1544,8633913992795529773222),(1545,13577348635934797389872),(1546,981901281160921287),(1547,56221839824645732097507474),(1548,75264155684704996470218931),(1549,10552551026191699771420),(1551,1116994972370542650),(1552,1116992773347287094),(1553,136355549880529),(1554,1540388308227022874),(1555,1396179110363324454),(1556,136354475475033),(1557,196819561537574),(1558,131955691233424),(1559,12766687287315840778266),(1561,1053965468308422745),(1562,1089994265327452249),(1563,6863017558368784269427),(1565,8892199938323725557814),(1566,19193520154),(1567,109961297395849),(1568,2342959),(1569,123159866613912),(1570,21475369008),(1571,127558852329543),(1572,73146875099735434166681735),(1573,136904768495797),(1574,1085492317719527601),(1575,981886983817609243),(1576,702640713217220636),(1577,1572878),(1578,6789226075723660411014),(1579,75264635363083714307678375),(1580,601696894284350887331099623488),(1581,1026923531190263965),(1582,96768767614991),(1583,119860794843274),(1585,111230030706492458335535158),(1586,1441271740411625528),(1587,15772459226),(1589,16175112368),(1590,9150670528687260426413),(1592,15052993577442018426946),(1593,101167351849095),(1594,133605830647955),(1595,75264635363083714307678358),(1596,1117024664487215270),(1598,73450951463264431780536494),(1599,1121530463808970936),(1600,1094475876803190950),(1601,1080993118353195178),(1602,9150639029324163661929),(1603,12618554831199376441398),(1604,95666102083601),(1605,136351522848888),(1606,15828396409512551776344),(1607,1292591923034980366),(1608,136355684065397),(1610,15235186860),(1611,1026923531660058796),(1612,576522881690107921),(1614,8892357563211104788655),(1615,1117012564825276509),(1616,13872496542763753201720),(1617,61057653792573687728021558),(1618,15089733908563463725062),(1619,28790374470),(1620,70372502724646),(1621,32438411829262),(1622,65288156192370657376403591),(1625,68915671629080378624761991),(1626,1540297600732454937),(1627,136903225057464),(1628,1080987066072694873),(1630,6510215197),(1631,824254950485975175),(1632,96218878623883),(1633,109415830275254040306040874),(1635,1080993118353236138),(1636,196819494387750),(1638,62476170260689333168981113226119151650),(1639,1013416031379914905),(1640,1040455771018879110),(1641,1396179110363332663),(1642,15235227820),(1644,1121521114201645228),(1645,98967590469656),(1646,576522881690099729),(1647,16309305525),(1648,1117026313552953516),(1650,828762948898177171),(1651,157786831454222),(1652,119857236893723),(1653,9187573055923462799541),(1654,3039519),(1655,8486484121854260568154),(1656,8412557569709665730702),(1657,9187564043226314096814),(1658,1085473624612405294),(1659,8633913996085943459883),(1660,123157383315552),(1661,66526963761232),(1662,70729023428980979902242951),(1665,126455918198886),(1666,702640715297726552),(1667,9150620988537844391975),(1668,8855491099955487432747),(1669,62128917282863),(1670,119859855179931),(1672,183625354657839),(1674,1441222253865263129),(1675,1819518574713471015),(1676,3221610534),(1678,157236270161967),(1679,950361788171845811),(1680,576496490189807633),(1682,16711983320),(1684,66524816007216),(1685,16644989123),(1686,1099011913835569335),(1687,1116998273120706712),(1688,14942313113000029519938),(1689,15052993577442286829634),(1690,1058470171944280203),(1692,1058442681200550027),(1693,1058470169058599051),(1694,127008760971407),(1695,842269899086766219),(1698,1450049),(1699,1121530462734844057),(1700,532536),(1701,1085497267669303441),(1702,9187573055923462774873),(1704,1094498968896159890),(1705,70375254491153),(1706,794671),(1708,96768768655375),(1709,837753100084912186),(1710,93698245062271103771492367),(1712,1121529912375124149),(1715,75264192587193745604542617),(1716,1053939631262097546),(1717,702645111263797276),(1718,11677868097),(1720,534850550051387489403358281862),(1721,767614105377480493572137730062),(1723,1121530462734917785),(1725,1094503917570801798),(1726,129206173704365),(1727,576510784445046832),(1728,13651108587333000847410),(1729,96768768712870),(1730,1612380482799722566),(1731,576519582752784426),(1732,12282405030),(1733,58829979476015),(1735,9187564022332707479729),(1736,1080992568462647392),(1737,981886983817895994),(1738,102816552296502),(1741,1008912430947082336),(1742,136352395387000),(1745,1540357531028578392),(1747,576527279736684569),(1748,1040456873416229036),(1749,127008895303852),(1750,1053925883809448025),(1751,4464630029824584523790),(1752,7158178974346951868550),(1753,9150666051479267631279),(1754,1008908579233275962),(1755,1932176194020802672),(1756,8590417949),(1757,1040432681274704047),(1759,1288165845353332856),(1762,172627285393437),(1764,13208413755560453562471),(1765,1117015864971198553),(1766,1117024664016519257),(1767,1117015865373171770),(1768,136349106503695),(1769,2343086),(1770,842270998598467723),(1771,435807790716356105807384920198),(1773,581900129672843494267743715462),(1774,13872528070710124879897),(1775,9150670557278186627245),(1776,8707921672962987213003),(1777,13355960682153648021546),(1779,16175112400),(1781,1630365194696343594),(1782,133603750527158),(1784,85771570872335),(1785,16644964481),(1786,119856432152666),(1787,119856432152635),(1788,1558296054712647739),(1790,136355885252661),(1792,15235293341),(1793,1630365194696540251),(1794,127008962429102),(1795,30790016876570),(1797,1288165843339771995),(1800,63779258589276),(1801,1022419930287661190),(1802,8855446067256406769728),(1806,58829979525149),(1807,409858356107591709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31121e4c50d0aad 0x259e0a586510d3e 0x37ca4b9c1d3042d 0x184c5d344bd897a) (w 0x1d2e692874a9307 0x2e4a308c6111331 0x269c36746198c32 0x261e11c8dd68d9f)) (q (w 0x2ba095c12b0961 0x53c07d40af829e 0x12c6296804c81f7 0x26c543846717a9) (w 0x263e0988dd488cf 0x9524ccc21d1ab1 0x26ce26082559362 0x1d624f7c1591835))) (q (q (w 0x4444f749f19682 0x27c43048b5b11f6 0x5840ac89b31bea 0x1c9c44249ef84aa) (w 0x182c3df877b116a 0x5840ac89b30ada 0x95426c823f0b2a 0x1732393c9ef1be6)) (q (w 0x15ec201840b0e92 0x44403f835d0fea 0x1efc3bd88af110a 0x5840ac89b30c16) (w 0x27c639389ef04aa 0x27c46dd82d70fe9 0x27bc6f9823f0e4e 0x27c63058a128e4f)))) (q (q (q (w 0x1cfc33b81d912ea 0x362415881870a1a 0x1fd416b86db051e 0x37cc0af89b30b2e) (w 0x124045825509b2 0x1f02158c9ef0e4e 0x37cc68c8187060e 0x1c9c024825509b2)) (q (w 0x874195848913de 0x37cc12a84d91bce 0x6441b9432b93de 0x15ec5788a350816) (w 0x444362835d0caa 0x1dec45788851882 0x21cc3f988a50f7e 0x165c158851b0c16))) (q (q (w 0x5840ac89b30656 0x22c12a84d91be6 0x6464f787270092 0x1efc4428b1b1169) (w 0x13642ba81908563 0x6464f78df304aa 0x327c420840b14d5 0x182c442432b8c16)) (q (w 0x1b16305877a86e7 0x8243588daf19b5 0xb5e16b8c8a8e4f 0x33d2393c7270785) (w 0x22c0248df3143e 0x1d423e0c0790322 0x2dc3d349ef80fe 0x27bc188807f0ed6))))) (q (q (q (q (w 0x33d412a87c11366 0x6440458049143e 0x11844c140b780f2 0xe7c0cc8793112e) (w 0xadc16e82d719ea 0x287c52782191796 0x1e40ff823d0e42 0x25440c880b704aa)) (q (w 0x3a407282b4816f 0xb5e00a8b9b0016 0x293c12a83fd1bce 0x644124832d05ba) (w 0x7e40fd85988f27 0x92419682dd0f26 0x16660c8825507fa 0x1efc45a8a0f093d))) (q (q (w 0x21023c9c1ff0c16 0x1f3c24147a78c16 0x1f3e1228c6c8f83 0x1efa195c32b06e5) (w 0x260e1b981130c16 0x17341c588dd0f25 0x1e9c19589830fca 0x23c2195c6c506e6)) (q (w 0xe444f588b51b5a 0x35c1e98df50716 0x1d144ea851b0656 0x15d41ec87cf0092) (w 0x253415b82dd03f6 0x5fc1898309048a 0x64405b89b304aa 0x874180432b8b32)))) (q (q (q (w 0x24cc18b832d1b12 0x6441958cf5016e 0x32542c187268b33 0x26cc2cc83071b3a) (w 0x1b022c1c32b016e 0xc046c44599860e 0xcb410e8599062e 0x2dc12a858305ba)) (q (w 0x9560c8832b19ea 0x2dc6c481870849 0x33d40c88a4f043a 0x1b6c3d389830fea) (w 0x26cc12a832b0322 0x6ec3fa8ac684ab 0x64412a831119ea 0x319c00841918656))) (q (q (w 0xc444d982dd8dbe 0x642180c32b04aa 0x2c6418085a9023a 0x26cc12a83110412) (w 0x64612a830b0656 0x64405b8df313b5 0x25420c8c537016f 0x9566c4829918ae)) (q (w 0x1dda180cb911155 0x14fa195c1611616 0x183407a81370982 0x1f0c14c8190884b) (w 0x14de05b80f509ae 0x183c05681990601 0x2bdc1e48d088603 0x14dc0fd83010092)))))) (q (q (q (q (q (w 0x94c0d884d70bf2 0x20f43ae8dc505f6 0xf4c1c584250e3a 0x194c32b89471272) (w 0x2b43bb807f0656 0xb7c07a860f02c2 0x19e2180c60d016e 0x12404582071b6e)) (q (w 0x362414c818718ae 0x273c196821d129a 0xb7c09b860d0602 0x18343dd4301816e) (w 0x15c40c883110657 0xf2618080b705be 0x18343dd815901e9 0x642180c3010792))) (q (q (w 0xb7c19681f504aa 0x315c0248971016e 0x6446c481870532 0xb7c196821d03ea) (w 0x2ae212ac301016e 0x36e43b143c98602 0x58418083c90eb2 0x64212ac25502b2)) (q (w 0x95612a83070612 0x73634881cd12e9 0x1b5a180c30109ed 0x3da1e4c3e50ac2) (w 0x35aa07bc30104aa 0xd0212ac8eb197a 0x1ff405b430181ae 0x12c635084b0884b)))) (q (q (q (w 0xfec16ac2d50d31 0x3f607e80f687f7 0x136c52b85cf0f85 0xa040c881fb0b2a) (w 0x3f42ed8b4f051e 0x3dc11f832d084a 0x3c62a80b705be 0x17ec39080910026)) (q (w 0x2dc16f8c7301fa 0x136e0b08b9c884b 0xcb40fa8d8f0321 0x14de07b80b705be) (w 0x12405b81a11745 0x3dc07e8537047e 0x3dc2128a188a7f 0x1ab4024442583de))) (q (q (w 0xb7c26d8317084a 0x3f429b81590342 0x160e05b828f01ee 0x166605b82df11a5) (w 0x160a2fdc4d90b29 0x269c25845838b32 0x14dc1ce81908963 0x3f605b82df01fa)) (q (w 0x12c407e842515ed 0xb7c07b853f0b06 0x16c03540b7816e 0x292449e834081ef) (w 0x2dc38940fd8116 0x2dc62941918092 0x7bc50c82df80f2 0x22c1a0439d8322))))) (q (q (q (q (w 0x14de60582dc884b 0x1a242cf8a2b1791 0x14dc16e8db30396 0x317c2ac453789d2) (w 0x72c490823b0b2a 0x15dc073453f8ada 0x286c66382168aef 0x16661008d288b07)) (q (w 0x22044588d8b1079 0x167e0e5859e8d23 0x25d2356c43905b9 0x16c09a45838b06) (w 0x27240e4821a80b7 0x1b5e63a805a8d83 0x242389c2371b05 0x374393c009001e))) (q (q (w 0x4443d240dd9606 0x1240e3821a8ebb 0x12523c9c0790116 0x24241dc47c3850a) (w 0xaae15588128f9f 0x209442982c31171 0x176621d85d88fcb 0xf4a3fec2c31505)) (q (w 0x34e2387c5430e1e 0xe4438748d38472 0x2426585876c8e1f 0x9601480250431) (w 0xa62a988ad0ab9 0x154e26e8de10aa5 0xb6432589010879 0x248623a84c8915b)))) (q (q (q (w 0xa2499ca390bf1 0x25fc2ad494d89d2 0x146c6c249718ba2 0xea419985e89367) (w 0xea64b880288667 0x17a601b8add109d 0x132c26783e11a65 0x230c0f48638939f)) (q (w 0xc8418f81ab0c0e 0x27de1bb8d329187 0xbdc02881e30385 0xdc409c4a0f85f2) (w 0x284e2df8e108273 0x351a2ddc5eb0b75 0x22c30e4a1585c2 0x163c479422b8456))) (q (q (w 0x11c44114a2b8706 0x11c641287a50ec2 0x2f0251fcb2710a9 0x33a46274a498ac2) (w 0x974508869494c3 0x137c5144a119442 0x21f4526888494d7 0x1e40458702949b)) (q (w 0x576601815c8e07 0x2a7254dc3d909b9 0xb04423496d92da 0x2ec0a14ac78f1a) (w 0x2062062c281018a 0x189c4ed428193e6 0x1ea425388468c4f 0xdc45f8a3693e7))))))) (q (q (q (q (q (q (w 0x129c3dd4a3790a6 0x1e62253c0371102 0x33bc43f415d82ba 0x2b3e4418acd949a) (w 0x211c4428ddd0f19 0x5743bb4ad1806e 0x684195415d90da 0x22045c788b095d3)) (q (w 0x2bde170869a95e3 0x164c2ca88b30aa9 0xd8c0c9850a960f 0xdb61b686b48a17) (w 0x150a589c59b0bb9 0x2a1a1d3c3a7075e 0x33e21d7c09b077e 0x20e258dc29503f6))) (q (q (w 0x208a58ec83b09c2 0xf040004b4f97e6 0xf9c03f8ce696df 0xdd405a4b759616) (w 0xdc5ef843e816b 0x10fe55b83d686eb 0x211c428839106e9 0x1441b08a0086eb)) (q (w 0xdac20884091516 0x138440283d7074e 0x24e41c88bed0fd2 0x241c36e8a8d1412) (w 0xd8649e8bec80a3 0x214c3b2803719b9 0xfa411543a78a36 0x1d94429884f102a)))) (q (q (q (w 0x102601f8cac8457 0x1dca055cd690155 0x2de44504227844e 0x104627c84f310f2) (w 0x13ce48388eb1919 0x13e645786011115 0x34bc27e8c970569 0x2c9a159c0b70566)) (q (w 0x19844424601937a 0x24ae4958146900b 0x1f7a500c0091891 0xed46a880c70186) (w 0x8ec10a4ab784ea 0x27ca5bcc197038e 0xdc30486a9063e 0x24742be8610863f))) (q (q (w 0x118c093457d94ee 0x66c63c41278942 0xb341688c0c88c7 0x18460718a00859b) (w 0x15a4405828509c5 0x148c69886030ac2 0x1ecc57a85e3035e 0x12842e087ab0f3e)) (q (w 0x1c9447087410e66 0x1e92271c61312a6 0x1ea42b480b7058e 0x119469982cd0c06) (w 0x1ecc470874109c6 0x170430987ab0f3e 0x29c43df42c78942 0x1ec43df82c708b2))))) (q (q (q (q (w 0xb1c5a687be858f 0xb3624d86b4858f 0x1af41ab8afd0a55 0x28a426f80e70692) (w 0x1ed426087af0816 0x184c48386dd0af2 0x180c3dc855f0f7e 0x184c470874115b6)) (q (w 0xb1e3df85c1058e 0x1efa271c2c30541 0x183c30587b10032 0x15e20580568a47) (w 0x2dc2295cb3f0129 0x144a2b4cb9b192a 0x1a943e645138b76 0x522ddc6af0dd6))) (q (q (w 0x222a309c3110626 0x9ac6a840ef81de 0x83c62383d48d4b 0xc1c5e2420f80f2) (w 0x23d45ca480b92e6 0x5bc54587e691eb 0x293c5c0497382d6 0x293c64549f398d6)) (q (w 0x8bc397842a95eb 0x47452589128e5f 0x2dee03e867696e3 0x1c0a5c0c07f17d9) (w 0x2e4e53a8bed043a 0x1fa624c84050fd1 0x2d6255dc2cb1575 0x13040004b5983a6)))) (q (q (q (w 0x183c2e68890972b 0x5e615d8178973b 0x2e8a5d3cd55101d 0x203c5d388910b9a) (w 0xc8619088548b9b 0x112a407c1171569 0x4e25d3c35d08b2 0x201c65e86d90c9e)) (q (w 0x2d8a09cc4a9120e 0x193e0d783770bc2 0x23f25b1cb111001 0x359a5d9c0310056) (w 0x8fc1904bb785ce 0xf9465e4321843a 0xc8619085cc9777 0xf0a206c40d185d))) (q (q (w 0x1ef441f830f061a 0x13044418111023a 0x2ad25cecb9d156a 0x2f065ce88910c1e) (w 0x183c2e68735042d 0x1cd25e1cb9d1122 0x2f165ce88910c1e 0xc6c39581e90855)) (q (w 0x20fc46680891556 0x2154450886f0fde 0x12c307814f0fc2 0x316c5ce88911782) (w 0xa8c15c82bf0586 0x173410c81871146 0x2f144a9862f13b6 0x183c0a787e110aa)))))) (q (q (q (q (q (w 0x220a215cb9d1122 0x4740a180410966 0x22b441f806913ea 0x209c1e180d3061a) (w 0x173443888a30856 0x2f0c0a78bc10212 0x125415240418ef2 0x1e40448219030e)) (q (w 0x209c4a989db0c5e 0x34fc1e18283115a 0x1ef4087810d107e 0x21c443787790082) (w 0x22445e0860f0b9a 0x183c55c4041973a 0x1060208b9d1122 0x17e426482b7147d))) (q (q (w 0x19b403f803c8787 0xf0c45d89170a4a 0x146c1bb86b50c7e 0x228443783b30b0e) (w 0x190410e80ed0b9a 0x24e447087150dc6 0x23ac213844f151a 0x2e74448860f123a)) (q (w 0xf419088b6807b 0x183c02088e10d3e 0x1e6a01ecb9d1122 0x9045924321973a) (w 0x224402085cd0642 0x276a01ec03d173a 0x183c61a88eb0c4a 0xf601e8b9d1122)))) (q (q (q (w 0x183c2e68735143d 0xf601e8b9d1122 0x214044880f0c55 0xdb4546893917da) (w 0x106546893917d6 0x8bc56d82890db1 0x2f5c0fa8cd48513 0x325a190c199042a)) (q (w 0x66410a884d03ea 0x1f321b6c0b703a6 0xc8405f8cbf142e 0x74c1b6897b1002) (w 0x146c1074321816e 0x7c408e8144841f 0x1cd44dc4145908e 0x21921b6c0b7006e))) (q (q (w 0x124c260884911be 0x33642a888570922 0x72c5eb803717b6 0x1f3405f80c30332) (w 0x2dc4bd836d03aa 0x215c66c8d3c8767 0xf0e05b819908c2 0xecc1e189a90289)) (q (w 0x72c5eb83211056 0x1f3407087890186 0x2dc4bd836d03aa 0x2ee436a414580f2) (w 0x1e24230884703e2 0x124c2608e1483e3 0x15443b284910482 0x7c41d98bdb00fe))))) (q (q (q (q (w 0xa5c42b8a7b08c2 0x51410c82ed05b6 0x30c05f80e10f12 0xdb40e581d50f9a) (w 0xc844158199109a 0x5165eb897b016e 0x146c66c8da710ad 0x2f8c28b85190f12)) (q (w 0x1c019802b01c6 0x25ec5eb82b7028a 0xc840cc80b7006e 0x7c606b84d0828b) (w 0x1c5449c820f0b0d 0x8741f488e1151a 0x214c4dc82390eca 0x9a464e8be5179e))) (q (q (w 0x1fec0a2884d006e 0xc840a28b6b016e 0x2aa2107c0b70ff6 0x83c6dd8215051a) (w 0x1fec0a28199109a 0x300462c420f816e 0xa5e0cc80b7042a 0x2f945e781f7133d)) (q (w 0x2134274826b052e 0x1fec1078145016e 0x33443fd4145816e 0x5142778b65016e) (w 0x6640fe870c841f 0x1fec0a284ef137e 0x90400f41fd816e 0x3c49881fd18f2)))) (q (q (q (w 0x83c10c89c917ca 0x13bc0cc884d006e 0xbfc05b87fb028a 0x5ec0708d2e803f) (w 0x33420fec0b703ba 0x7c4df897b0066 0x2dc3fd814509de 0x83e47a84d0803f)) (q (w 0x5142778bf519a1 0x7e05b87fb003e 0x8ec00882d90e7d 0xac426809100ba) (w 0xe3c35a42d9816e 0x361c408845d08a6 0x137c00d82fd11e2 0x85414b81b118b2))) (q (q (w 0x20ac129828d193a 0x146c16c8a5b12f6 0x210c3e5884d006e 0x7c0a288511096) (w 0x2dc42b87fb0332 0x3624008428d856e 0xbc048805d0476 0x664426828d136e)) (q (w 0x3272146c0b70ff6 0xa5e5eb8dbb04d6 0x8ec2368a790dd9 0xa342f38569085a) (w 0x1fec0cc884d052e 0x2f2a146c0b7003e 0x664426821503de 0x326216cc0b70ff6)))))))) (q (q (q (q (q (q (q (w 0x1d9442980370a36 0x26dc1ab81f085fb 0x1fec01b821d05fa 0x2dc3b2828d10a6) (w 0x5fc01681dc83e3 0x85402e82d90f9a 0x7c393814503e2 0x51605b87fb0332)) (q (w 0x26e40f68d89179d 0x1fec0cc81450432 0x1fc3b24145816e 0x36220a2c0b7028a) (w 0x8e45e781dd8332 0x7c60a280b70ff6 0xa3605b829505e1 0x36ec14681ef19b1))) (q (q (w 0x9dc5ed897b01c2 0x85402e801f0f9a 0x5140f8894f0332 0xc520a2c0b70ff6) (w 0x130440c41f18d42 0xb662e08ada851b 0x230a178c0d717d5 0x1aa43a080890c3e)) (q (w 0xbf630488e113b6 0x30a2190c4e11c05 0xf21b6c44f0d66 0xcec5fc43b397ba) (w 0x185426743c3867e 0x1e342308884884f 0x10ae225844d0816 0x62415181ab040d)))) (q (q (q (w 0x195c4ab86550c5e 0x474045857a89a3 0x33cc454840b06ba 0x166c26084ef10fe) (w 0xdc05b81ff0032 0x1496458860f111a 0x17360ff883b13e2 0x173418483070b51)) (q (w 0x20ca2e6c60d006e 0x17340dd85e78c1e 0x189630588748c2b 0xda31fc1830fe9) (w 0xc243fa4641860e 0x2584345466d806e 0x63c27082a30db3 0x24b467986ed9a06))) (q (q (w 0x2dc00c8309192a 0xf72395c1ff006e 0x19b4395873f8612 0xdc32085cd056e) (w 0x33cc0498d028cdb 0x136c61d8c950ea2 0x190422781ff07ba 0xcb410e8571016e)) (q (w 0x15c43fa80370cda 0x24b2049c6410cda 0x2dc15b82e50dda 0x2a6c30e466d806e) (w 0x1d4468180810f46 0x136c10e830715c2 0xc2405b866d065a 0x33cc00c859b006e))))) (q (q (q (q (w 0x1b6c00c859b09de 0xdc2e681ff016e 0x190439f40938126 0x18343bb46ed806e) (w 0x2dc30688248e57 0x24c3764779806e 0xd8c01186fe8127 0x1d8c03d80390a16)) (q (w 0xb1412f84db036a 0xa8c15282b70576 0x20b441a80370db2 0x1872011c18f0376) (w 0x1d8c26e808107b2 0x11cc481821d0f46 0x8c3c385c905d2 0x1e9c00c859b006e))) (q (q (w 0x33cc58e81bb1072 0x20f400c859b09de 0x24c67b87a70c1a 0x6ec0ff8037016e) (w 0x183c67c40238b9a 0xc2403dc3070073 0x6d630a8093806e 0x183443640238046)) (q (w 0xd8e306889c8577 0x342226dc30707b9 0x1e9a285c6ed0c1a 0x17340dd86150342) (w 0x1b6a0ddc50b0046 0x142c18581630342 0x8c04c80370376 0x183c445416381da)))) (q (q (q (w 0x8c0d0807a8b9b 0x1ee01b850b0612 0x57c30ac60b0f39 0x1ec30ec0371362) (w 0x1ee0dd802302c6 0x1db20b1c2990071 0x68436241bb8c1e 0xdc03d81b502c2)) (q (w 0x20a2011c50b0046 0x183c40d407b8c16 0x142e307888c836b 0x19d647f867517f9) (w 0x6d601b80b70369 0x27a236cca5d0ce9 0x16bc277479b8a02 0x2d0a3deccf318fe))) (q (q (w 0x2ba439cc7390ebe 0x37cc01b815902c2 0x1f3630688aa8ebf 0x32419589cd0c25) (w 0xdc05b8a510e72 0x25c02240c984a6 0x324004800f0b92 0xc240fc8a510ebe)) (q (w 0x7fc01b80b707ba 0x22c6f9828f04a6 0x32439f827c8193 0x8c1478037016e) (w 0x3240fa83dc8193 0x63c70f40c9851e 0x1ac46818209056e 0xc2419684c115c2)))))) (q (q (q (q (q (w 0x13bc13e8cf30616 0x2dc0d080190b36 0x32414781ff006e 0x1e9c16a82f68c27) (w 0x8c01b87f50612 0xb56309828f04a6 0x1ee01b80b700f5 0x643de86d91a05)) (q (w 0x30ec3fa85a90f36 0xb5410e832503ea 0x8c0ff8037016e 0x1732064c0c9051e) (w 0x282c18b818f0d42 0xb560da89b105e6 0xe2192c0c90125 0xc942f382d50626))) (q (q (w 0xa3c12980370116 0x32407a80c90a16 0x23fc5768b528193 0x1a5c34a89570c5e) (w 0x63c01b825d05ee 0x33cc5ab84ee85ab 0x112a192c0b70a5a 0x29e41ab83551a9a)) (q (w 0x1ec2309c1870a2e 0x184c15146978c1e 0x1c2c15b868f12be 0x24842a287470e22) (w 0x137c27783af0abe 0x313470285930b2e 0x14b467989a7064a 0x19da192c037016e)))) (q (q (q (w 0xc942e6818f0116 0x7fc28589b1036a 0x2f4c01e43258046 0x8c03d82d5075f) (w 0x32628187310192 0x13043d2849f1031 0x6429282d51566 0x15e401180b70192)) (q (w 0x32601b8327064a 0xc4c6c9808101b5 0x3243b184c11632 0x3261928037052a) (w 0x1b1406dc18f16f5 0xcb216ac1a100f6 0xc9416a80370192 0x36c3a840c98046))) (q (q (w 0xc1c18480b715c2 0x32601b80230192 0x33ca06dc60b115d 0xc1c36d8d03192a) (w 0xb5601b80b70612 0x142e0d08a4f006d 0x127c3db83131a05 0x22a4260887d0a16)) (q (w 0x166c2778cf31072 0x8c01b80b70032 0x7fc19280c905aa 0x184e57a80368a17) (w 0x127c358c4c106e5 0x8c30983130f7e 0xdc0ff82d50f4e 0x182c45a80c9064a))))) (q (q (q (q (w 0x1f465546138a16 0x182c30981590f7e 0x1e9c3628023006e 0xc9406482d50a16) (w 0x19b419640c983fe 0x1fd42d48019150e 0xc941fe803702c2 0xdc0b08a4e8a17)) (q (w 0x142c0fd8d4a8c27 0x32619280c90c26 0x20e4188849f0f6d 0x3241228d031152) (w 0x166c2778cf30046 0xdc05b83250032 0x27ec183850b83fe 0x33cc1228d030982))) (q (q (w 0xc9400c859b09de 0xdc06481ff016e 0x204c24f87a48c27 0x13044fd83070622) (w 0x184c0c788231876 0x13bc67980230192 0x2dc19280190b36 0x330a24fc1ff006e)) (q (w 0x2dc4118b4f0982 0x20ea309c019006e 0xdc2d48525060e 0xc1c54582088a4b) (w 0xda336c0370982 0x17f439146d99896 0x146c33686d91632 0x6427086750a8a)))) (q (q (q (w 0x17f610186730e12 0x130443e82d50a15 0x1c2430985250bfa 0x33cc24f82030ce6) (w 0x2dc00c859b09de 0x874122857903fe 0x8c01b80c9064a 0xf216ac6db0407)) (q (w 0x244c358449f8b7a 0x20410286790c66 0x9243628023043a 0xb543d380370192) (w 0x51a064c3250406 0x183445842039496 0xb560118676840b 0x2c8a192c71d006d))) (q (q (w 0xc9441e825d04b6 0x1de40c7818d02d2 0x20f212dc39510d6 0x151412d82f70e3a) (w 0x81401180370a8e 0x96e0648709128e 0x18ea192c0c90649 0x294c12e865f00a6)) (q (w 0x2dcc17d82f70c72 0x96c2b28325107a 0x8141b1802310d6 0x63c0c6818902d2) (w 0x1c244a380c90ef2 0x194c62040238c1a 0x183444040238046 0x137c2d1849e80a7))))))) (q (q (q (q (q (q (w 0x8c16a40c98806 0x1f439540238116 0x62649b886680fb 0x90c12dc31107b9) (w 0x6041ee4243806e 0x183441e42d58306 0x142e2748cc6864b 0x47c0d986291a2d)) (q (w 0xbdc5a3818d0242 0x18d40de82a505f2 0x1b340b783370d1e 0x15c33086370daa) (w 0x90c127405784ba 0xcb42b881130656 0x1d3c3264113806e 0x15c22781ff0226))) (q (q (w 0x251c5d241138ef2 0x44c15b82a10d0e 0x2b2089c77904ba 0x324226411f87d2) (w 0x94c4768ac90c42 0xa8c4ce868b0d1a 0x267c3e6818f06ba 0x12f408e81ef03f6)) (q (w 0x44c01e8779056e 0x23ca064c02300a6 0x35844b8846f09d2 0x15c41ee803716ae) (w 0x8c089803d0192 0xc2445e40c980a6 0xc92089c30b060e 0x32626080c90dda)))) (q (q (q (w 0x486122856d0359 0x1ae4296858b02c9 0x48416e8a4f060e 0x130401b802303fe) (w 0x324090c0190b36 0x71402a83d28193 0x1c1c1b784e704ba 0x1974316866b0de6)) (q (w 0x24e415282a3050a 0x894110862f146a 0x195432b87eb015a 0x52c30689d10cee) (w 0x1cac03e87cd031e 0x2b6011853d06c6 0x95c12f835f1405 0x235402385a50726))) (q (q (w 0xf40f0840b1526 0xd540f585cf05ba 0xd942fc85bf0a62 0x135c16a87790576) (w 0x56419580530222 0x52c32981bd134a 0x11e01b81a10982 0x5960648327006d)) (q (w 0xc242eb84e91609 0x7fc01b817f0ade 0xf720c6c34f0046 0x11c0c681b38532) (w 0x52c268816506ca 0x6843bc807d015a 0xdc2ed80c902c2 0x1652023c4c50046))))) (q (q (q (q (w 0x1364011856b0652 0xb7203ecdf3006e 0x13a4073856d19be 0x2db43df40ad8046) (w 0x2b2064c40b196a 0x1f62608df300fa 0x341c4c4864f1c0d 0x2db42418405071a)) (q (w 0x22943df8c9f0222 0xdcc03d8037016e 0x182c06d8df30af2 0xf403e80db14e6) (w 0x257c51a80030192 0x1b143298655134a 0x18740b081590296 0x13041b9807b006e))) (q (q (w 0x2a5203ec0470116 0x81c5c88a73043a 0x1b4433d893911da 0x16f2064c18f0daa) (w 0x11ac26f85b50f36 0x2e44310838b07b2 0x79c36386ff1a22 0xd74064844d0806)) (q (w 0x22c6f9807b0046 0xfc42b5855282cb 0x13a4260844f015a 0xd3c5c1418d8046) (w 0x1b5422480ad0806 0x8c2608c671be6 0x19ec3478d72838b 0x6340e241e7806e)))) (q (q (q (w 0x22c03d8df303ce 0x25d43748d50831b 0x61c6bd80070012 0x59406d84e9031a) (w 0x1f401184c103fe 0xbbc2b84165808e 0x63601b80b70fea 0x6341838b710f4d)) (q (w 0xf403e808b00f6 0x11c260837302ca 0x100c5aa4047806e 0xdc1248d4a80fb) (w 0x31f402b803c82cb 0x165416e83070f4e 0x7fc22784d50aea 0xdcc01b8df30046))) (q (q (w 0x33b40a6405780f6 0x1e9a0e2c11d15de 0x137c01e81c50226 0x13741f88a99015a) (w 0x1b1403d808100ae 0x57c260837302ca 0x8c6f98047006e 0x1a6436e848080af)) (q (w 0x260c63e803d1442 0x1ec0ff8311149e 0x13041b986db0f4e 0x15c249802302be) (w 0x44e3fa8047006e 0x1a5426f872515dd 0xe2c0f78a210aae 0x260c04087c1007a)))))) (q (q (q (q (q (w 0x2dfc1ec88e3175a 0x124c08982450b2a 0x1894260837300ae 0x8c0b286c500f6) (w 0x37cc01b86db0f4e 0x2060c0863e80af 0x260c0e284df1421 0x1b6c3fa87a70622)) (q (w 0xdcc205807b006e 0x130404580ad007a 0x20402b856b0ada 0x137202bcdf30046) (w 0xf6426f803d1562 0x1884201840b089e 0x1bfc2bd844b1722 0x79c08e80c90d8e))) (q (q (w 0xd740c787a70116 0x1ec06d86db06e6 0x57c6f980570982 0x35da02bc037008e) (w 0xba42b881210366 0xdc023815f00ae 0xd74064844a808f 0x7ac2ee835480af)) (q (w 0x28ec28b40ad9ac2 0x63c2e689a70ece 0x32602381b5030e 0x2c1206dc60f10bd) (w 0x173c2b6830909da 0x14b405683550072 0x36c01181ff0a66 0x2b601b8501008e)))) (q (q (q (w 0x44e01b82450e51 0x48601b82e50071 0x11c05681130bf2 0x3242e540ad8046) (w 0x13410e82490376 0x17bc21d85eb0226 0xdc06d8023015a 0x58a026c501008e)) (q (w 0xedc4f540ad808e 0x2b41a78037068a 0x11c06d8023009a 0x6d40458056809b) (w 0x1340908c7f0b9a 0x292a02bc44f008e 0x15c2fb40ad821e 0x13602680470242))) (q (q (w 0x13401181ef1289 0x1bf449e86c280af 0xe2c02b84df0a0e 0x44c28d81ef0ab2) (w 0x17340c7859507b2 0x1342b682450136 0x11c01b81b50046 0x11c4d8804701ea)) (q (w 0x61c4ae814a8047 0x1365e4803c808f 0x37cc11f8a4f0319 0x15e01b80230092) (w 0xac2064c1fb0fe9 0x97429140db8982 0x37cc53682f7021e 0x52c329894702b2))))) (q (q (q (q (w 0xdc0b086c500fe 0x44e02b807b1362 0xb2401e880301b5 0xa94151805f04ba) (w 0x85c0cd81870122 0x44c0d883c1042a 0x8fc05b83070f4e 0x185401180491be6)) (q (w 0x18bc32989a502b2 0x1b1403f814b0caa 0x1ec4d8803702c2 0x16dc01e405f80ae) (w 0x17ec02f80c881b7 0x8c0248df3047e 0x15e02b89b1006e 0x97402fc4350079))) (q (q (w 0x61c393899b14a2 0x47410a88b314ae 0x1f4c50f85751a96 0x3241b981ef0e8a) (w 0x130415b87a70fea 0x57c6678bfb149e 0x18944d880b700ae 0xdc11f808100f6)) (q (w 0x15e01180491be6 0x8f4395860f023d 0xdc0118049047e 0xef435083c080f7) (w 0x2dc1e04081865a 0x8c024823f0193 0xadc2584113806e 0x52c32a862f0546)))) (q (q (q (w 0x8540c380570226 0x12411f821700f2 0x44e0da80370046 0x31ac08981a10101) (w 0x8c02480b7047e 0x852040c057006e 0xc940878e07030e 0x12f418983090656)) (q (w 0x8c024832d056e 0x44e0408779006e 0x12208fc66f062d 0x32601b80230192) (w 0x7ec4cf84470409 0x5645748363131a 0x14c0b681610e56 0xc9412e803d0982))) (q (q (w 0xadc15282d50f06 0x52c32a862f0546 0x1de40c3821700f2 0x15c04080f50226) (w 0x8c02480c9042a 0x2ce4289415f806e 0x143c286815f089e 0x97401e825312be)) (q (w 0xa9416a8783064a 0x1e40a586550c5e 0x8543bc8187042e 0x8c02480c900ae) (w 0xdc05b80810226 0x32426b85f88193 0x195431782a3056e 0x85c0c380790296))))))))) (q (q (q (q (q (q (q (q (w 0x8c0248113042a 0x2043bc80f500ae 0x44e4b683248193 0x8dc1ee86b900ad) (w 0x12401b80c90102 0x44c195415f8046 0xf743bc8311060e 0x8c02480c9046e)) (q (w 0x2e02089c0370102 0x233c32b893900f6 0x156c0298325040a 0x44c01e84c115be) (w 0x8dc1ee80f50bd6 0x124040823d0e56 0xdc05b80c90046 0x15c0c3815f0a1a))) (q (q (w 0x17dc0f58ad480f7 0xf7425e807b1ac2 0xdc0648081046e 0x1ee02b80230092) (w 0x324040823709b5 0x44e0118049006e 0x324040823704b5 0x5860118049006e)) (q (w 0x44c19280ad0b85 0x5841958779007a 0x1ec10d80790102 0x111a056c0230092) (w 0x16741928a7f02d6 0x11245ee8403040a 0x19544dd895f06ae 0x3584029844f15d6)))) (q (q (q (w 0x86c03c80ad0982 0xd8c07a805700f6 0x584195823707ba 0xdc064823d0e56) (w 0x14e04080230092 0x15c5ab8b611ac1 0x20411b83dd01ea 0x8c02480370192)) (q (w 0x1ae41ee407b80a6 0x3d423788f3046e 0x12401b80c900ae 0x2b604080530046) (w 0x28ac19487a309b9 0x14c03d80ad02be 0x3d40648237097a 0xdc01180490102))) (q (q (w 0x2a245f2405380ae 0xb5402b8037065a 0x1ee02981ef097a 0x35841928a250079) (w 0x1de402b80370c82 0x1ec0ac8ae9023e 0x3d402981ef00ae 0x1ee01b80230092)) (q (w 0x15c19681ef0779 0xdc11f8c6b00a6 0x14a040c0230092 0x58c2fb40ad83de) (w 0x15c04081a10242 0x3174342407b80f6 0xbdc34c86330296 0x8fc02981b104ba))))) (q (q (q (q (w 0x6d40118049006e 0x32602b80810342 0x24a03dc0ad00f5 0x24e02b80810342) (w 0x10c405687490071 0x1ec4f0801908ee 0xc9201cc0570b36 0x19bc03dc32b14fe)) (q (w 0x8c024832d02b2 0x3d401b80530362 0x7bc25e40ad80ae 0x3d602980ad815a) (w 0x1a5c0498a7f0bcd 0x20400c803902a2 0x14c0d8805701ea 0x1ea00cc0370b36))) (q (q (w 0x14c0d88311060e 0xb5401cc2ed006e 0x8c024823f046e 0x6600c8053006e) (w 0x68404980c90bcd 0x6401e80570102 0x14a00cc053015a 0x8fc16a82370072)) (q (w 0xdc01180490032 0x276a011cadd0033 0x64304868f1aba 0xe610e8214806f) (w 0x64466821d006d 0x297c18282531052 0x233201bcd9d10ae 0x2dc42b81970072)))) (q (q (q (w 0x2401b8baf0032 0x14464e83788073 0x21cc19085ff1172 0x169c45387f3114a) (w 0x150c12989530e4a 0x2a3450484e10722 0x360445740518032 0x254c3928037007a)) (q (w 0x242029c01904a6 0x113c491821b013a 0x23bc4eb82b7030e 0x1304449835d0542) (w 0x22bc45a8053110a 0x2c441298037007a 0x9cc41480bb10ea 0x182434780390dc2))) (q (q (w 0x127410640538032 0x9b401b84ed00a6 0x2d6201cc0390dc2 0x14445a8a1b0d46) (w 0x13b44428875114e 0xdc457803d121e 0x2d4454240518072 0x2ae43bd4053945a)) (q (w 0x100c02988b9135e 0x1c943a08a090b56 0x13844a988e1151a 0xe40288d35116a) (w 0x13b401e88af04a6 0xde1828019006e 0x322a01cc01916b5 0x1460e9890f143e)))))) (q (q (q (q (q (w 0x664414896b0295 0x322c0fa8215030e 0xc14129890f006e 0x146028807903a6) (w 0x2ae2029c0190e69 0x9e401e40578032 0x20600c89da80f7 0x24e2168ceb0ad1)) (q (w 0x13742498a130865 0x137c0d88b9307b2 0x24e42b08e03078a 0x2b600c8a8d1412) (w 0x211c05dc0191681 0x6455a40c98982 0x44e00c864881eb 0x22465286a70945))) (q (q (w 0x1f2c55a811f8032 0x276c00c884b1086 0x21243d481130032 0x28ca064c7a90192) (w 0x12ac36486b506b2 0x257c04482fd194a 0x64085810d12a6 0x216443c859b13b6)) (q (w 0x1ad2085c0190faa 0x21fa020c04106e2 0x42a05dc7b90176 0x130470e80f5095a) (w 0x42e00c88e10e82 0x254c4af80411661 0x10600c89070c66 0x187c020849b1185)))) (q (q (q (w 0x46c04080890c56 0x1ebc07a87e9022e 0x42c3cf87ab0f66 0x23843a0869f0176) (w 0x10600c84c10192 0x8645f282db1901 0x22c02481991372 0x1a0402440bb80f2)) (q (w 0x2e8c0848a6100f2 0x1042608ab513b6 0x162c10b410b8032 0x75450d8afd01ce) (w 0x1dc0be834b069e 0x319c29b829304e2 0x4366bd850f09d2 0x15da089c1cb0b05))) (q (q (w 0x4862748c671712 0x13a466f82910371 0x34f4067814a82a3 0x287c5cd40cf80f2) (w 0x8f42e4415996ce 0xd6c1c888b082bf 0x17cc201851b090a 0x343460185cf0886)) (q (w 0xf64692830f027a 0x269408483fd09a6 0x238438a85c90426 0x1afa09ec01908e6) (w 0x645f685610fa2 0x300c19f83a882c3 0x34944a68a470b9e 0x28320b1c3f907fa))))) (q (q (q (q (w 0xe8402c8c0300c6 0x2202031c3f30676 0x12409e884713ca 0x14ac0fa8a1f0086) (w 0x2c3458180ff0e62 0x6e4020830f01aa 0x17dc6bb80eb056e 0x134c2e78a6f142a)) (q (w 0x1c26084d909aa 0x4f600c834b001e 0x241c31987030299 0x3540a1810900c2) (w 0x6426c84d300d2 0x146c494842480c3 0x129c38a893d06b6 0x13041ec88e1120e))) (q (q (w 0x612034c01909de 0x7244228d470baa 0x1840348049042e 0x300c1fe84d90b92) (w 0x53600984d51a4a 0x59617385d51a8d 0xc5a0b5c2390309 0x1a417483970266)) (q (w 0x5ac02483fd0982 0x4ce26a8d250142 0x35449781f50499 0x294050816b0266) (w 0x5941fe84d51a4a 0x1a404680488143 0x2842e48061029a 0x4c26c83fd1806)))) (q (q (q (w 0x27ba030c4d51a4a 0xd0403c808b0cc6 0x1304483893d07b2 0xb8407540a58032) (w 0xe1407f81070056 0x287c5e540eb8e4e 0x13bc4d680a48267 0x53661681650696)) (q (w 0x3ac09980fd0091 0x53459f804101aa 0x59469283d90982 0x13642e484d5185a) (w 0x2e44113884e8267 0x644838609127a 0x15b4024809b0116 0x172409982dd0a7e))) (q (q (w 0x59426c83d90982 0x2a6407e4133985a 0x3f626083d909da 0x1c1b3819f0a2d) (w 0x26b42778d7d0742 0x1304024824b01fa 0x61207ec58f0b1a 0x110407580fd1432)) (q (w 0x19fc26485f30b9e 0x30b4099858f17ca 0x13641a5834f02ca 0x1baa075c4d51a4a) (w 0x216c54c81890f5a 0x16340068013002e 0x130452b80950b1e 0x6426a8d2507b2))))))) (q (q (q (q (q (q (w 0x4ce151853481fb 0x1c3a0a6c1f50371 0x206441188251946 0x94c13d87931216) (w 0x1dc2dc84df0a1a 0x63600c8bff0982 0xba40c7c1f504a1 0x6e20d0c0eb01fa)) (q (w 0x63c1cb8ad50532 0x135469284c11a8e 0x3f60d080eb01fa 0x14620c7c5af165d) (w 0x2ffc0c785bd055a 0x1a6c1b38d7101c2 0x63e1c184d909aa 0x285407585d711e6))) (q (q (w 0x68633f838305c2 0xa4c14d874d13f9 0x21a43d688668367 0x6d62c4885b1222) (w 0x175c0d0818f14ae 0x285417083830366 0x13641ec84c10cfe 0x6407584d51a4a)) (q (w 0x295c29681b4831f 0x135469283d90982 0x301427b41a18032 0x9427b41b38032) (w 0x136407e81b3020a 0x332012c01909aa 0x172408580250086 0x32dc0c784d901fa)))) (q (q (q (w 0x30fc083402589aa 0x942eb829b0202 0x136426a8d47196e 0x2c9c1d3402581d6) (w 0x6415b8049117e 0x66c1f584ee8087 0x349400580431802 0xb9c26c80fd0b92)) (q (w 0x135452c81a1004a 0xa8c631404381d6 0x23844a987150c5e 0x6402e80cd830e) (w 0x2440668218820b 0x28da066c019020a 0x12445f860911ee 0x146c0d08043019a))) (q (q (w 0x3ac26a83d914b2 0x63c26c80fd0b92 0x10e00c8025056e 0x161c4298d210eed) (w 0x33600c88bf0e32 0x1240c687270431 0xedc274850d019a 0xe0c2f6840100ee)) (q (w 0xadc1ec84c10a36 0x6465440cd88da 0x20542e28812820b 0x2444c981051032) (w 0x287c08584c100f2 0xd9c28b818d830e 0x6ce26081b90692 0x6cc1aa818d14f1))))) (q (q (q (q (w 0x63626089370372 0x67c28b8a7906cd 0x22c49d418d831a 0xd5c01782190092) (w 0x2052017c0190a2e 0x41433887610276 0x12404588bf040e 0x63401781870336)) (q (w 0x10c0dc846d019a 0x135469283d90982 0x136407e85c901d6 0x9417382b7031e) (w 0x2ffc58b402f8032 0x48c1e08009038e 0x24f41a0808b0092 0x642608731120e))) (q (q (w 0x124300822a8087 0x6426080430d5a 0x37b40d286268087 0x6e40218a57001a) (w 0x135469283d90982 0x2592021c019056e 0x10c1c08a590342 0x63c01282e7005e)) (q (w 0x135407580fd0b92 0x10240d2402589b2 0x86403c8340805f 0xd02021c4c10d5a) (w 0x130403c81030052 0x7ec54c40cd87b2 0x122075c4c105ba 0xd0404580a10086)))) (q (q (q (w 0x13641ec802f01d6 0x291c220816509da 0x24f426a83f912ca 0x130401283fd120e) (w 0x23cc2fc402f8032 0x10c170802e8087 0x941fc83fd09aa 0x10e00c8ba2805f)) (q (w 0x28a434f840b18c9 0x137c00c803d11c2 0x13042df85ed1252 0x3ae17482b7005e) (w 0x20aa07ec31f0091 0x3f407c8d491282 0x2f6407f8b03013e 0x9fc06380c3002a))) (q (q (w 0x134c0758443083a 0x941fe8d2509b2 0xb9c15b84d50982 0xcba061c2e105d2) (w 0x5c19d885b0052 0x130419f800d0026 0x30040bd40eb8032 0x28403480491796)) (q (w 0x35417484ef00c2 0x3ac1aa80c301a2 0xff401e802f05ce 0xfe41f984d51a4a) (w 0x7dc69c4069804a 0xa454c8c5f158a 0x130416e83f307f2 0x143439680fc8143)))))) (q (q (q (q (q (w 0x17cc03482dd0142 0xd5406180d50882 0xb8417382e901d6 0xfe469284c1056e) (w 0xbc01e802507e6 0x10c024406989aa 0x130416e80f90143 0x175c2208107013e)) (q (w 0x9403484d51a8e 0x50c3e7409f89b2 0x2e6c0b880bf17b2 0x13bc0308bdb1622) (w 0x41c01f80a3013e 0x175c1a384410202 0x9469284d909a6 0x1a46a3802f0982))) (q (q (w 0x21a2017c01909aa 0x300c488885b171e 0xbc0bf85d513da 0x130401e80691a8e) (w 0x941fe84d51a4a 0x2b4434402f8032 0xcec42d8163007f 0x351c2e78c0302ba)) (q (w 0x349426c84d30982 0xff41f9809901da 0x13540178a6f004a 0x57401f885a80c3) (w 0x135426984c11806 0xff41f9809909b2 0x16c09e8134807f 0x110c0a18417061e)))) (q (q (q (w 0x58c01f85cf01aa 0x6e4085806300de 0xbc537806105d2 0x134c26080ed004a) (w 0x9626a8d2509b2 0xbac18983090f9d 0x349426081b9004a 0x211a017c01909aa)) (q (w 0x26841e98905147a 0xd6c38f87150d52 0x2ec348803f8982 0x255402480b70982) (w 0x34941ec81f50e96 0x16e26a85f30a36 0x16a030c01911ed 0xfe452383f30ae6))) (q (q (w 0x42c18784d507fa 0x173c0dc802f016e 0xadc26a8d250982 0x18e3d68188805f) (w 0x216c1ef88690bda 0xf64260802f1806 0xbe00c84d51a4a 0x173c523850b0089)) (q (w 0x1641aa800700ca 0x58c19d8c5f0206 0xff41fc83f3005e 0x135469284d90982) (w 0x8b4024402f804a 0x7ec1c58c5f123e 0xf6426081f513d6 0xc2408540598032))))) (q (q (q (q (w 0x1640dc4069861e 0x16626a8d250982 0x130426a8d250371 0x11c440c409980d2) (w 0x7bc10a8187020a 0xc4c0218049046e 0x130426a8d2514ae 0x249204fc0b71bda)) (q (w 0x30b42e78b3f0e62 0xbc15b80b7013e 0x2c0a04fc09900b2 0x1cc42da84371676) (w 0x134c61685cf167e 0x26402c802f09b2 0x28e00c809f0216 0x68442d806310d1))) (q (q (w 0x34941ec84c114ae 0x20ea031c01909aa 0x1eb405fc90715ae 0x231c42840c38032) (w 0x323a068c7751162 0x582075cb0b00fe 0x3ac3bb87730176 0x10041df805a81d7)) (q (w 0x13542f9838311e6 0x18c4440405b80c6 0x3aa076c8470ed6 0x16c2df80ed0186) (w 0xbac051806301a2 0x135469283d9013e 0x16401782b7004a 0x13040dc80990982)))) (q (q (q (w 0xd82017c4d51a4a 0x12448380ed0116 0x130454c86b701a2 0x13ba02cc01907b2) (w 0xedc6d5805913d6 0x291c1758401077e 0x349452c85d70342 0xe0415b802509aa)) (q (w 0x6b40524059805e 0x2c04548858f00b7 0x30b401784d50be6 0x1bdc4a8406380b2) (w 0x241c49e80cd0682 0xbc27684c107b2 0x15b454c40998032 0xbc26084ed0132))) (q (q (w 0x30b403185ed03e2 0xb5c175405980b2 0x16602c831480c7 0x130404cc30f07dd) (w 0x1354692805900c6 0x56202cc2b7004a 0x349402180490e6a 0x16600c805909aa)) (q (w 0xb741048b8f0b51 0x1aa04fc0190982 0xee2035cc5f0206 0xc4c48386330982) (w 0xbc01e809f0612 0x2f6449540a38032 0x146c32380f7007e 0x34f45b28049012e)))))))) (q (q (q (q (q (w 0x24f406689551252 0x13641ec84c10c66 0xfcc2b982eb056e 0x1e40f781f507fa) (w 0x25e00c8906807f 0x246c01380991261 0xfc02280a70012 0x13640fc81f5012e)) (q (w 0x13bc17584c1056e 0x28c02c802f0702 0x1ac4f5402f804a 0x130426c802503ea) (w 0x28c0318059005e 0xbe01284d51a4a 0xba01fc01915e1 0x173c02d402f852a))) (q (q (w 0xff42fb81a10baa 0x17e42c785890ece 0x2fba022c02f09aa 0x28a442884df039a) (w 0x16fc423840b171e 0x11426a802f0bee 0x16600c84c1007a 0x6410e870313b5)) (q (w 0x87414c8bca80b7 0x8a4024805b038e 0x17dc69283d900c2 0x135401785f90a36) (w 0x1a24024405980b2 0x16401f8c4117de 0xf402289070c66 0x27aa02cc0190982)))) (q (q (q (w 0xa6447e82dd0206 0x13b428684f70982 0x17dc2fc805909de 0x16600c84d5005e) (w 0x8a44158d1d108d 0x241c319892b00c2 0x16e00c851b0092 0x4742058c251525)) (q (w 0x269401e882b108e 0x18cc4a9895f0426 0x20ea031c019120e 0x143454c87e71576) (w 0x1e40448a8f0432 0x51c00189db11e6 0x257c34f8cb70982 0x874483863312a6))) (q (q (w 0x1c542bf81e90abe 0x114030823111c2 0x135401785f90a36 0x70a001c01907b2) (w 0x1a4c549805504b2 0x1e34547811d05f6 0x7fc01e80030f0e 0x10444d2894700b6)) (q (w 0x15fc0f48213037a 0x18c11888e10e2a 0xbc2fc851b00c2 0x18cc49583d909aa) (w 0x940228059120e 0xe7a001c0190982 0x8740fa829900c2 0x13641ec8003065a))))) (q (q (q (q (w 0xbc2fc851b0bee 0xcb2001c04509aa 0x349426c84c1029a 0xbc2fb80030ba2) (w 0x300c06e405589aa 0x85c6f6850d0dae 0x7bc02d8955042a 0x23cc0dc81f5061e)) (q (w 0x136426983d90982 0x32dc2fc80251a4a 0x17dc2e785d1008a 0x15408584d5005e) (w 0x2b4c3b140038006 0x6426080570ed6 0x60c0c0809e804b 0x13ec2808076805f))) (q (q (w 0x31c03a40458982 0x36414c8443083a 0x646fb4055869e 0x3fc2a682b480b3) (w 0x18e11f89f280b7 0x1d8416185990265 0x1ae00c89530c5e 0x13545c780ad0079)) (q (w 0x1dd203ac01909b2 0x18c3bb80751016 0x22c024806b0eca 0x1dec01284d900f2) (w 0x13043b587710006 0x2994229844880d7 0xd641af847d022e 0x1ac1ea83d313b2)))) (q (q (q (w 0x254c483895f127a 0x1dbc001877b07b2 0x64260876b0eb6 0x2902035c0191572) (w 0x1b5439d8b3712b6 0xb4c4a5803d0d96 0xc3c01240998032 0x1dec53487be8147)) (q (w 0xb1c3dd40a58032 0x2942e0871b014f 0x1ee45358290814b 0x16b2061c0190e36) (w 0x37443df8c9f0222 0x29406185c1018f 0xc26080250146 0x6401e8b8f0816))) (w 0x147 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(1,16711950545),(2,14794586003383372562438),(5,125356406571143),(8,125356406571147),(10,125356406571155),(12,129),(15,1089998115698114606),(17,843864),(18,15101018256),(20,129207784521908),(22,1094477526070321287),(23,15369773171),(27,74961887160650264221007992),(28,213009),(29,5679728347962234942316563449118726),(30,1982578),(31,1080992568060043376),(32,1094503367412547740),(33,47),(34,133606032548052),(35,91812979466254),(36,1425454),(38,1117016964482875506),(40,9150643509288452178040),(41,143),(42,4908887883595416931719560144593040),(43,17),(44,14630912059),(45,4381495705719398972602154356998288),(46,96768768655499),(47,124259109585010),(48,62129386946608),(49,1085473625619161248),(51,1121499123834839179),(52,133605763801261),(53,123709085368464),(57,8670987639222433071242),(58,1013424822707642459),(59,1099011914909565140),(61,842266599142613106),(62,28791431256),(64,14),(65,1049461873043996824),(67,14942159963120948363279),(73,75264598474125008059433168),(74,1085492319867273425),(75,428),(76,6899906508825742024729),(77,1121528814205984944),(78,65288783350142316842197135),(79,123707139129459),(80,174),(81,73148314062865673908609089),(83,1117024659453141020),(84,1094503917638443208),(85,579418808948415062281202778248),(86,73450545549287379688054875),(87,4807488211954425060980375900266638),(90,136128400686889749762659555718424179056646),(91,1581239),(93,9187573050425703063567),(95,1053944575976882267),(98,599229476797202399425694245004),(99,74961444299163860957093970),(100,12886179904),(103,1040455768333541426),(107,2744448),(109,134155586650226),(115,1062978719844090060),(116,125356406628524),(119,1035951069798907993),(122,26),(124,1058442131310518414),(125,4564057202517696902927929792733329),(133,133605763842204),(134,337600488052886129315266337506844611043462),(137,8855495625552461947053),(143,247617327739593363716338573327),(144,614091710584585833373570220204),(147,66528037576789),(149,596756015787733446905841197195),(156,2596396046594157278953631232794650),(159,842269349196734606),(162,127005874454574),(168,73451135930705171694960827),(175,9187347839653445312657),(179,80273610948643),(181,8412526042863006523534),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,1000285776991254174422194733081),(189,873793445264703622),(190,873797843311214726),(194,1026919682832433294),(200,1499310),(202,10847144907794660253702),(209,15033884719),(210,126456052375686),(212,7302553858654636807934968194465862),(220,1094500068407804076),(222,3416435),(224,163425616307353245215308726278),(231,3408000),(236,837765199746654346),(237,1053937981860438154),(238,127005875413167),(239,1053944579064422538),(254,41210814433556603670356409465697288326),(256,3288653839),(257,63225878470682),(262,1062978719843836079),(263,38689795660241639324131342),(264,1080966727188471920),(265,3408064),(279,123616834470152191827386402),(282,2271877479334687806636249575604240),(291,9187564032778806075537),(298,702645113344237648),(304,576524531696025650),(305,282280554095039643588122443794),(306,1116998272919207993),(317,837769598330101906),(318,1089973376620331187),(320,981886985562406939),(323,1116998270905163831),(324,1012673641931114833799505387554),(326,123707272675382),(331,73451135912689120964960431),(340,1121499123901980838),(341,9150449853955188408377),(345,74961997841119104256376982),(357,1441222253865246745),(358,123314123368391716492607554),(364,66528171925611),(366,129207247470764),(367,1499279),(376,576519582283071558),(384,8634112174265723387918),(385,8855495625551522644155),(396,12987624806370683912289),(397,16616688747295328213824348773471567878),(398,202317723664461),(401,8412557571358731739286),(409,55497419007054343473973257905394745414),(417,131956428898385),(435,13423403142),(436,1085496168560730313),(438,8560298162083094265945),(442,8634112174270018224142),(446,75264598415575463453425836),(459,981890833988296857),(460,100957481266341228285886534),(462,16174735533),(463,131953476337776),(464,119860459298954),(465,128656552321162),(471,1117016964818419826),(472,15369650290),(473,1058472919313989746),(474,1094498968359362743),(476,157244794028188),(477,222849156487367541195838472207),(478,75264044855604722401665196),(480,1035927981665935530),(481,129205704024239),(482,576520133112717354),(484,62129588412445),(497,6510313560),(502,13577312604388663763017),(506,1504258906900275214),(509,58827831918639),(518,12766687287315840319507),(520,203425893269605),(521,12470512453668838203410),(525,119860996235410),(529,2028471242300489109506482273075206),(531,1585333595798175824),(532,10220333918252827754502),(533,12618689958981890105414),(534,1121528813870252205),(537,134156727894237),(538,133605831123122),(540,8671005642625155195053),(542,7158165463545855164550),(543,4966629390),(561,9150666051479267565703),(563,5050921703014773378821449644900497),(570,9187505488733100589209),(579,8855446045266509766737),(580,1026921882392625324),(586,282270278373146871828672757766),(587,8264979100320718872634),(591,124258908258418),(599,114859759901112008771862593),(600,1121528813870055600),(601,8412710713539151020189),(604,183623811121199),(605,1085473625619169455),(607,134702188167317),(611,19194404878),(625,1396182409300860978),(626,194621209362531),(627,194621209395299),(629,297140974714950986839901093940),(630,16242229475),(631,16242262243),(633,8929233057847312056400),(636,106394622747098995500040272),(648,71032915320553545561235631),(655,193521630584924),(656,1085463727195668519),(659,1094477526137757862),(660,1121529913046376658),(663,596758131924678838390158278832),(666,100065222246415),(668,9150670556728430821548),(669,136355549880520),(677,11610210319),(685,9187577560622870315190),(698,132505111371949),(702,576522881220706369),(705,8855495625552461947050),(718,1121529911972421813),(719,73450914551754738288140426),(728,9187573052623585460403),(729,62128917250095),(733,594281948101637313483659550767),(737,157234122432526),(739,594278925565772367527794114587),(748,136355885293748),(751,131956831289415),(756,126456722817088),(760,1504313883556110433),(772,3539072),(776,8929061901823173140615),(779,8120705080),(780,7584096344),(781,11806956645352945360961),(783,14351864145614343323654),(785,14499438098204019736582),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,3449143),(793,3514655),(794,3547451),(796,14315123789751604543522),(802,3514649),(805,100617461899411),(808,3383583),(812,116010826260627),(813,1121529912375042229),(816,188024206614616),(818,13208413754460270772294),(820,10884029409635961733186),(830,71031476294353117611524250),(833,8670811983992216232071),(836,1058470169796796589),(839,3547447),(845,1040432681274515591),(846,80273610948709),(849,72846451628423431014703246),(850,8966135553197677650066),(851,8590729289),(852,3547457),(853,1035908187906162790),(855,1080944184179867760),(857,9187523502581048852632),(858,15052993570294320398402),(859,8523413677836462317741),(862,8590606406),(864,8633913992245639692430),(871,1121528813870399705),(873,1504264404861722698),(878,3514715),(879,1058465771280498826),(880,1116972981198831736),(882,196823789404263),(883,19193798731),(885,1053922586415644778),(887,175926222979120),(890,9187564045425672847533),(891,1085495065290580110),(892,8523269561548873801774),(893,284756435243629658348332335110),(897,11812552719),(900,3416427),(902,1121515066753458342),(905,106114617548966),(907,1657386792460812385),(909,522467590057500701),(912,1013416031379906705),(914,3449203),(915,9866182799),(918,8929264559408224190609),(919,21270082103995577263329718207443771426),(920,15705358563),(923,1044962122311057582),(926,1090000867430719627),(929,136904701403248),(931,75264524642092373029290136),(932,16309174453),(933,136905573990571),(937,3506289),(938,14942407690241203339330),(942,819740900195745819),(960,684627416971264024),(961,1026926830463344801),(969,102815948390415),(973,16443138220),(976,16443654365),(982,576519583088468048),(993,282270278373169389826809610246),(994,819735405792378934),(996,837749804301860922),(1001,9150670557827942441133),(1003,981864992377716826),(1005,1008886590141939808),(1007,1094477526070411414),(1010,9150666030035837517881),(1014,129206643695786),(1016,614091710584585833374241325254),(1020,1121529363693281496),(1022,175929981149239),(1023,129207784300717),(1024,1058448728716075162),(1025,1094503917571096746),(1026,12618689958979742621784),(1027,6510280733),(1028,131951059804241),(1030,73449143448125039587704966),(1031,8590680083),(1032,15089733922307694616582),(1058,9187505471138766872729),(1070,8412697188445745152156),(1073,175929981149237),(1074,1585337445699559516),(1110,7158160958848662446218),(1113,72846377854976078946623658),(1120,100954161239721376408453184),(1121,960756330244811206001489879074),(1122,117269494144196338226946082),(1124,8120705049),(1125,9150621011627119288416),(1127,19193880635),(1128,576496490189815822),(1129,1058442131310518411),(1131,1094503917638443206),(1132,14942272563556993163270),(1133,13872496542763753201752),(1134,1094503917571096749),(1136,3383424),(1137,8412728729037172129949),(1138,190223229870109),(1139,576527280542253112),(1140,8855274888140710928435),(1141,70375254458448),(1142,3481959),(1143,4722884455657577693222),(1148,1008912431953838176),(1149,3547423),(1150,1058448728514674830),(1152,828762948495417479),(1153,1085473625417654417),(1155,3506304),(1156,157245196337248),(1157,70372502724658),(1158,7158165463548002771082),(1159,102816485294234),(1162,8633918497494601515146),(1164,8965991420966902775942),(1166,70375254491216),(1171,1044962122311065775),(1172,127558852821201),(1174,100067639132214),(1177,75264192587205291147804856),(1178,3514721),(1179,15571148995),(1180,3481935),(1182,3514703),(1183,1080949679992873053),(1185,38689205310399632647012378),(1187,3416379),(1188,12618554836696934580288),(1190,1094503917571096756),(1191,1040428282691068039),(1193,3440768),(1194,1040432131049119914),(1196,73450287164279157398134922),(1199,3449175),(1201,1441283835039711280),(1203,4362469390),(1204,517946396499173405),(1207,4722830383870988599310),(1208,1121529913650462901),(1209,199027308847139),(1210,1058470171877130378),(1211,8486367013418729734158),(1212,792729753295634571),(1213,1040432131183337622),(1214,1117015865104736310),(1215,1121529913046130869),(1216,3416445),(1218,9150593972441799458873),(1219,52896887902249042893193350),(1221,14315123807345938333762),(1223,986391134678147211),(1224,16309330098),(1226,1058448728581857446),(1227,1062978718233223343),(1228,96218407903247),(1229,2176968032516785356826),(1233,508960090112999438),(1235,136905372786883),(1237,127558852821192),(1238,1121528813870399688),(1241,1612416770911297606),(1242,66497229585940075653529739),(1244,1040432130981970062),(1245,5906153486),(1246,1080959577744744497),(1247,1040455772025577647),(1248,842269348726947979),(1249,15503745190),(1250,13208413754460270542886),(1251,8634112177563386011744),(1252,8633913992245169733770),(1253,66196252509633430609363084),(1255,123323420685035801739460674),(1257,123157852938387),(1258,1117025214578606256),(1259,8590655558),(1262,16711983288),(1263,842274297670213779),(1265,73450914551760239201837231),(1267,183632065593358),(1270,131957301846188),(1275,123314307867360950118719554),(1276,1116998273120780461),(1279,4722911482202137485337),(1280,8929061901823173116039),(1282,9150639008432972570679),(1283,73450914551760238665105602),(1284,3481963),(1287,6368939089060275454118814315561000),(1294,1116999922856960055),(1295,11745468558),(1297,35738087735338),(1298,63225878470685),(1299,56831271429371022594851248245039448098),(1300,576524531696156754),(1303,70375254482969),(1304,73450582451795925199634585),(1306,3449191),(1308,9187505493132019597506),(1313,119861331779730),(1314,136905573990581),(1316,1657386792460812368),(1318,108208011476517639720550490),(1319,106115020226720),(1322,842273746773524627),(1323,8892357587952331268290),(1325,1094477526070509718),(1327,1094477526070542490),(1328,119859250954267),(1329,1044959371249377344),(1330,247615514018863101733507317766),(1331,188024206712923),(1335,1121529912375025817),(1336,66528171720760),(1338,62129588273200),(1339,532528),(1340,127007620407462),(1341,1099011915513651410),(1342,3959767066),(1344,1085463728604979342),(1345,21475369016),(1347,1121528813870252208),(1348,136903694680245),(1349,1630361895557619754),(1350,3473536),(1351,62129588469840),(1354,132502963167313),(1355,1035907087723069456),(1356,1062978719844090065),(1358,19193618461),(1359,70376529690716),(1360,62871522110311706454532236),(1361,28723388481),(1362,9150404801458388541468),(1363,1099011914909311159),(1366,1067482319471329453),(1367,172629432950834),(1369,106115087179830),(1371,1094498968896233655),(1372,1048593),(1374,9150404814659708788793),(1375,188023401283666),(1376,8966198612941531087050),(1377,1657386792527921249),(1379,8043645190834743615543),(1380,3514711),(1381,125357278863499),(1382,886440030163260558101455970394),(1383,886440030458426484283300257882),(1384,113648177610725984444514394),(1385,8590680123),(1388,188024206442515),(1389,7785554027),(1393,23689961528),(1394,576527276448301081),(1395,1121530462130856089),(1401,109413756493959),(1403,1121523313090437255),(1404,8412557571358731739283),(1405,8929066404873044705419),(1407,172629432950826),(1410,1062978719843827886),(1411,72846488553457116522078378),(1412,9187568551774012244148),(1413,2342929),(1414,9003105606937009897652),(1415,1121529911972389045),(1416,873796744135131270),(1417,1121528812863561843),(1418,19193880605),(1419,8966135548799832473746),(1420,102266662387770),(1421,130307161792608),(1423,247613398103512853256054390794),(1424,1040432681274695830),(1427,70373106712624),(1428,12507189738243388162054),(1429,7158124910807975280774),(1430,74962366888605413948203191),(1433,16645005524),(1434,75264635322574957228515506),(1438,8523413684433464967302),(1442,50583642456090),(1444,1121528813870252141),(1445,38689795678274731679236166),(1446,8121114716),(1449,11437499272096421175334),(1450,28790423634),(1451,1121529913448865973),(1452,1080993118353318063),(1454,247615514018863101183751503878),(1455,30226503176130749656219666),(1457,581890458266250536892253683846),(1458,127008760782983),(1460,279807395206457740615961870370),(1462,190221619183645),(1463,8486511180290295414937),(1466,6913007633),(1467,113652604392412726822567977),(1468,8892172917275381571719),(1470,62129588412464),(1473,74962366992199753001500882),(1474,22951952391),(1475,1058470170803527819),(1477,183624683593798),(1478,129207784546474),(1479,70376462573659),(1480,183625354706958),(1482,14698266777),(1483,222108463186019),(1484,1085496717980950733),(1485,125356406571175),(1487,193521630584920),(1488,1080966175620202523),(1489,1048623),(1491,188024609366113),(1492,127008761258150),(1493,2028448957264014187361744988528646),(1496,8929066404872709161106),(1497,1058448728514551943),(1498,1573038),(1499,75264192587193745604518041),(1501,7584096285),(1502,129207784284330),(1503,129207784399021),(1509,1026919682899566764),(1511,105565197271104),(1512,824256600088977543),(1515,1040432681274720431),(1516,102816283992218),(1517,127008760971398),(1519,126456722677824),(1520,8120967248),(1521,6862977020473640075402),(1524,72846340947976033335263408),(1527,8855495625552462225580),(1528,119857237205085),(1531,8670987648018593210506),(1532,1058470170803527855),(1533,1026926830463353007),(1535,123709286932626),(1536,1040455770549117063),(1537,8412728724089973784721),(1538,96768768532615),(1540,7158165463547868733606),(1541,1085496717980590253),(1543,130303873360038),(1544,8633913992795529773222),(1545,13577348635934797389872),(1546,981901281160921287),(1547,56221839824645732097507474),(1548,75264155684704996470218931),(1551,1116994972370542650),(1552,1116992773347287094),(1553,136355549880529),(1555,1396179110363324454),(1556,136354475475033),(1557,196819561537574),(1558,131955691233424),(1561,1053965468308422745),(1563,6863017558368784269427),(1566,19193520154),(1568,2342959),(1569,123159866613912),(1570,21475369008),(1576,702640713217220636),(1581,1026923531190263965),(1589,16175112368),(1592,15052993577442018426946),(1593,101167351849095),(1595,75264635363083714307678358),(1596,1117024664487215270),(1599,1121530463808970936),(1601,1080993118353195178),(1602,9150639029324163661929),(1603,12618554831199376441398),(1604,95666102083601),(1605,136351522848888),(1608,136355684065397),(1610,15235186860),(1614,8892357563211104788655),(1616,13872496542763753201720),(1618,15089733908563463725062),(1619,28790374470),(1625,68915671629080378624761991),(1628,1080987066072694873),(1631,824254950485975175),(1632,96218878623883),(1636,196819494387750),(1638,62476170260689333168981113226119151650),(1640,1040455771018879110),(1641,1396179110363332663),(1644,1121521114201645228),(1645,98967590469656),(1647,16309305525),(1648,1117026313552953516),(1650,828762948898177171),(1656,8412557569709665730702),(1660,123157383315552),(1661,66526963761232),(1662,70729023428980979902242951),(1665,126455918198886),(1666,702640715297726552),(1668,8855491099955487432747),(1669,62128917282863),(1674,1441222253865263129),(1679,950361788171845811),(1680,576496490189807633),(1682,16711983320),(1685,16644989123),(1686,1099011913835569335),(1687,1116998273120706712),(1688,14942313113000029519938),(1689,15052993577442286829634),(1690,1058470171944280203),(1692,1058442681200550027),(1693,1058470169058599051),(1694,127008760971407),(1698,1450049),(1700,532536),(1701,1085497267669303441),(1704,1094498968896159890),(1705,70375254491153),(1709,837753100084912186),(1716,1053939631262097546),(1717,702645111263797276),(1718,11677868097),(1726,129206173704365),(1727,576510784445046832),(1731,576519582752784426),(1732,12282405030),(1733,58829979476015),(1736,1080992568462647392),(1738,102816552296502),(1741,1008912430947082336),(1745,1540357531028578392),(1748,1040456873416229036),(1749,127008895303852),(1752,7158178974346951868550),(1753,9150666051479267631279),(1754,1008908579233275962),(1757,1040432681274704047),(1759,1288165845353332856),(1762,172627285393437),(1764,13208413755560453562471),(1765,1117015864971198553),(1766,1117024664016519257),(1767,1117015865373171770),(1768,136349106503695),(1769,2343086),(1773,581900129672843494267743715462),(1775,9150670557278186627245),(1777,13355960682153648021546),(1781,1630365194696343594),(1782,133603750527158),(1784,85771570872335),(1788,1558296054712647739),(1790,136355885252661),(1792,15235293341),(1793,1630365194696540251),(1797,1288165843339771995),(1801,1022419930287661190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4084867d1911 0x170438d87590f72 0x1ac05b8025018e 0x2e3c20580030982) (w 0x27a052c019007a 0x135426984c100aa 0x322202ac03d09b2 0x4c3b4886917ee)) (q (w 0x29402a8a57012a 0x2e3c01784c1004a 0x15600c80a3007a 0x25600c8ab90ee9) (w 0x1cf418282ad14f1 0x5dc0eb87ed0802 0x13b457c832301c6 0x1544f6809517de))) (q (q (w 0x1ac0128b8f0146 0x6401e802f0982 0x384c4da8a5e80ab 0x16c07180e102ee) (w 0x134c1fb8a5701aa 0xc69584d909aa 0x13ec13a80b70216 0x1ac01284c1156e)) (q (w 0x2ccc5ff8d2c80b7 0x2cb204ac7df01c2 0x494094895917fe 0x42c02d8c2d012a) (w 0x2dc01280030982 0x15c3b5405b80d6 0x15602d84c100aa 0xefc1c185890801)))) (q (q (q (w 0x137c1ea8a9914c6 0xf644838a29127a 0x170426088470816 0x1ac05b800310ae) (w 0x1fc5c788510032 0xf402a8765108e 0x1ac05b84c100b6 0x2e8c0a240558032)) (q (w 0x1e2403f846112ee 0x6405b876510ae 0x145c28884ee80b7 0xc52d82b3124e) (w 0x2560358199004a 0x15c3bd80990ead 0xc035805b004a 0x1f5a04cc05507b2))) (q (q (w 0x17410c8c050e4e 0x87443e8199012a 0x3484468835d0092 0x1184169807f1376) (w 0x264442876b0f1a 0xf64260805500b6 0x15600c806b0006 0x1bc431488d90819)) (q (w 0x1c0c0d883c509ce 0xcdc0b780850112 0x2ab45f7405b8032 0xf4c180838b1532) (w 0x1541fe83d90982 0x1eb4458406b8032 0x8e42c28bef1156 0xf64260805b043a))))) (q (q (q (q (w 0x254c4af88e10e2a 0x22c02486dd0c66 0xff4483893d00d6 0x22aa02dc01900aa) (w 0x13541ec87ad015a 0x6402a83fd09b2 0x26664288b0812b 0x16e54c855f00b5)) (q (w 0x146c49480950132 0x1541fe80030982 0x130402d40a38b36 0x804284405b8b36) (w 0x254c030835d146a 0x16c18088b11152 0xff41ec84c1012a 0x16e00c80a300aa))) (q (q (w 0x16c051c53b1251 0x1541fe83f90006 0xfe4001853a80b7 0xa2052c05507fa) (w 0x157c0bf8b4b0716 0x2a3c43f8a9917de 0x24a443e835d0a3a 0x16c4428881014a)) (q (w 0xff400183d90982 0x279a02dc01900aa 0x7cc0fb80290e06 0x130454c8bef02fe) (w 0x30e02a83fd07b2 0x31e04c8c2b1151 0x182066c3911bd5 0x33404c80c70402)))) (q (q (q (w 0xc1ec806b159e 0x2a345048953146a 0x241c49e80c3007e 0x130402a83fd007a) (w 0x6c405180998032 0x1541fc83fd0006 0xfe400180a2818f 0x3212051c05507fa)) (q (w 0x8742c280610a82 0x28c03580990e06 0x24f4061803f018e 0xf447089070e2a) (w 0xc1ec84c100b6 0x16e00c805507fa 0x6420585c11451 0x2adc271882280c3))) (q (q (w 0x1ae43f8aaf1076 0xadc1cb828f19c1 0x208c57282a10f2e 0x94c0358851016e) (w 0x300c030803d086a 0x21fc45a88691136 0x18bc02d80550006 0x1304304863512a6)) (q (w 0x18401e406b8032 0x308c4948095115e 0xff400183d90f5a 0x30c035805b00aa) (w 0x24a4526406b8032 0x28d40358881014a 0xff400184c112a6 0x35c00c805b00aa)))))) (q (q (q (q (q (w 0xeac54f405b8032 0x18ac35d83991716 0xf441ea804f0112 0x13e00c8907127a) (w 0x29c41428ccd0c05 0x2ddc207804f088a 0xf42e08a290b4e 0x28d43928a4d09d2)) (q (w 0x254c38a87330e82 0x21643ea888111c2 0x300c20f84df110a 0xff402d84fb067e) (w 0x13041ec800300aa 0x1212035c0190a7a 0x103204ac11b0726 0x159c3034099822e))) (q (q (w 0x21431586b50936 0x225404c8a6507a6 0xf427488ab0fc6 0x257c319893d0dba) (w 0x254c48380610e82 0xd7419884df11c2 0x28e00c835f06b2 0x299431582cd08fd)) (q (w 0x18cc36e8099012a 0x102c4a9890712be 0x1fcc45784e9007a 0xd641af80a3114a) (w 0x28e00c833106ba 0x2960018aff1081 0x2bfc41e86651071 0x294030803d09d2)))) (q (q (q (w 0x254c3048a350c6a 0x15640d8899709be 0x12e402480f913da 0xf441c583d500f2) (w 0x300c20f806b0146 0xff402d84fb067e 0x641ec800300aa 0x12e45af83d280d7)) (q (w 0x24f403540a38116 0x3252035c019120e 0x2dc0858069061a 0x2142052c05b09de) (w 0x30e15b82c30e42 0x275c00d845d14c9 0x641ab836707a2 0x31c29d8516818f))) (q (q (w 0x12406182a3030e 0x24f436e80990146 0x2264317895f0c66 0x254c48388b50fce) (w 0x107c1fc80751046 0xff427d833f1806 0x1cc41ec800300aa 0xe00c805b00d6)) (q (w 0x2940568019017d 0x13bc26c84d50006 0x52a001c05b00d6 0x151410e81b10e06) (w 0x158453a86331412 0xc43f8907151a 0x13041ec805b09be 0x2eaa001c01900d6))))) (q (q (q (q (w 0x150c1e980990ac6 0x1b74504835906be 0xe444af8633127a 0x254c4838a8d05e2) (w 0x21ac3f5889d1162 0x107c26f80031102 0x16c27d833f1806 0x13041ec805507fa)) (q (w 0x29ea001c01900d6 0x283a02acb830ba6 0x16e0d5825d0572 0x25c2035c0191aa5) (w 0x9ac01e407589d2 0x296137803c8147 0xf2056c2710079 0x16d401e40bf8ba2))) (q (q (w 0x31e2dc803c8187 0xf2066c4e90079 0x166c27740d19232 0x35e2d7803c81ab) (w 0x132a06cc019099d 0x642f140dd8032 0x3b600c85e481d7 0xf207bc4150079)) (q (w 0x6430340fd8832 0x40600c858081ff 0x1812081c0190999 0x9d401e41058032) (w 0x45e2cd827c820f 0xf2091c5cf0079 0x166c276412984ee 0x4d61da803c8267)))) (q (q (q (w 0xf209dc0191215 0x2c3c01e413d94b6 0x53600c89428287 0xf20acc01913ad) (w 0x235c01e415d9706 0x58e00c86bc82c3 0x239a0b2c01911c1 0x6430441898032)) (q (w 0x63e00c8952831b 0x2a320cfc019039d 0x1dc01e41a18032 0x6b632d803c80ef) (w 0xb2a0d9c7f10079 0x156c01e41b58032 0x70e00c88ea8377 0x2bea0e2cac10079))) (q (q (w 0x166c3fc41c98b36 0x73e2cd87a0839b 0x2c220ebc01911dd 0x2a401e41e78b36) (w 0x7a600c891c8153 0xf20f5c59b1921 0x149c01e41f1954e 0x7e6695803c83ef)) (q (w 0xf2102cd2d0079 0x2c5c01e42078b3a 0x88600c8d148413 0xf2112c0191afd) (w 0x354401e422792fe 0x8ae401803c8453 0x1a9a116c01915a5 0x6418c42318032))))))) (q (q (q (q (q (q (w 0x91600c8a2e8487 0xf2125ca310079 0x337c01e424d961a 0x94646e803c849f) (w 0xf212bc01912dd 0x16c401e42599bda 0x97e52f803c84b7 0x2c9a0dcc1b90079)) (q (w 0xdf401e426b8032 0x9c62cd872c84df 0x2e3a139c9e30079 0x2d5c01e42758032) (w 0x9e600c8d8684ef 0xf213ec0190789 0x64432427f8e92 0xa4600c8a96850b))) (q (q (w 0xf2156c4670079 0x6412a42b18866 0xace406803c84ab 0x2ec215dc7df0079) (w 0x6468242c78b36 0x98600c82608597 0xf2016c02d0079 0x14a401e42cd9322)) (q (w 0xb5e2cf803c85ab 0xf2176c94d0079 0x644ff42ef92e2 0xbde00c89ce85e3) (w 0x230a062c59b0189 0x1a9401e42f98032 0xbf6503803c85f7 0x15f2180c01909f1)))) (q (q (q (w 0x166c20843158032 0xc662cd8a00862f 0x1cba18fc59b0c21 0x6409c43218032) (w 0xc9655b803c8273 0xc9e00c859b09e5 0xa22194c019101d 0x6410742898032)) (q (w 0x7e2cd801e841f 0x12ba14bc2970079 0x24c01e40198032 0xcae537803c8127) (w 0xf205dc0bb0079 0x43401e40418082 0x486090803c821b 0xf20a8c1510079))) (q (q (w 0x1a401e410b8216 0x116022803c80d3 0xf202ac0550079 0x13f428a403d80ea) (w 0x272a03ac0e9192a 0x8fc258432f829e 0x4140b28740866f 0xd161608d488683)) (q (w 0x2f6a008c2390021 0x25a1a3c1d501aa 0x186441943579592 0x186440d435b907a) (w 0x8c4104361904a 0xd960b286e286c7 0xa321b7c10901e9 0x113c04b8ac90cc2))))) (q (q (q (q (w 0xdc629a8080851b 0x31a1abc3570cc1 0x100c061437384a6 0xdf634f8a8286f3) (w 0x47413181e314f9 0x36544098a77155e 0x20744318d4905a2 0x2640c686351052)) (q (w 0x25c31986dd1592 0x130440c81650d3e 0x98c559881484c7 0x205c07d892c84c7) (w 0x24b418986b281f7 0x2c60a080b085a3 0x17e400180fb05a1 0x3ee13185f3017e))) (q (q (w 0x238c07d83890161 0x205c001815709ba 0xadc13540b1903e 0x24b405f85f701f7) (w 0x87411e8239102a 0x67a058c2630162 0x137c4118e030e12 0x24b41378825007a)) (q (w 0x206440f82390482 0x1c401188211542 0x11cc2378a3908d2 0x205c40f80b1089e) (w 0x98c260800302ae 0x5064c081048163 0x2c605880430fed 0x2c4c29881330605)))) (q (q (q (w 0x2d3441441cd839a 0x37e41c58813039a 0x238c25b86dd08fe 0x137441180970926) (w 0x2c414682750816 0x207c00184c11032 0x2c61b88157102e 0x2d620e6cb590e6d)) (q (w 0x1c540804263819a 0x26146a4884884df 0x9862058260851b 0xb4642089690f7d) (w 0x12fc06f80bd093d 0xdca05ec4410536 0xf640e140df8b7e 0x45e14781168537))) (q (q (w 0xa3e1a684fd1355 0x85469e81cb01a9 0xc0e0cc8bcb0432 0xd1e4e183471655) (w 0x7a2147c4fb051d 0x68c0a2437187ca 0xc0e14783028347 0x8640e980d51a79)) (q (w 0x33646d44373842a 0x2c4a147c28f05b6 0xa21c0c9ad0d9e 0x9241ff43838be2) (w 0xd441a6859118d6 0x7c2124c4ff09fa 0xbe28084fb005e 0x21ec017822d106d)))))) (q (q (q (q (q (w 0x7c615b86ee805f 0x2af21c2c1870a29 0x6040c182b713ba 0x6040c18bcf1a92) (w 0x282017c4c1005e 0x164463583ff0482 0x13fc27e8351069a 0xadc6a4434d805e)) (q (w 0xb3468f83b086a3 0xfb469943898306 0x1f7427885610512 0x2f3c017888910c2) (w 0xd3444f81810306 0xe341c1889a871b 0x2f3c27d8315188a 0x1d4c49e802f1112))) (q (q (w 0x60c0c0834d113e 0x59434f8715062b 0xe0e0c181811a06 0x2f3c1a68d6d113d) (w 0x2af21c6c1810306 0x1a3c14f82b70bea 0x6045e78501031a 0x13f428a81870306)) (q (w 0x207c12e881f09f6 0x13f427d838d124e 0x340a14fc383106e 0xfec0248927062a) (w 0x1c541c482cd04a6 0x13f427d81650d3e 0xa7c41b81810306 0x288c0d88c82862b)))) (q (q (q (w 0xc5444d82cd04a6 0x2f3c1a684fb053e 0xa7e41b81810306 0x147c38b828913ed) (w 0x1f742788b7d0c32 0x6040c18bcf10c2 0x59438a802f1112 0x2a8c49a834d113e)) (q (w 0x13fc27d820d1136 0x22240c08183179e 0x2f3c6b6829f005e 0xd3444f81810306) (w 0x12a418587b4805f 0x83644f802f06e2 0x113c144c619113d 0x2da4561429f9a4a))) (q (q (w 0x21843ee82bd0bc2 0x1ccc5bb8127103e 0xe240f581650e2a 0xf9401780b7041a) (w 0x229c1448465113e 0xe1444b4127853e 0x1a3c0938ca116a6 0x7ac0b2818d0e66)) (q (w 0x20dc1c4829f114e 0x13f427d889f041a 0x49e01780b7103e 0xbc09384c50491) (w 0x49e2278158805f 0x22241a9809f0089 0xbe0c18181005e 0xc4c5e540459596))))) (q (q (q (q (w 0xbc1aa4181805e 0x576017815c8307 0x2a00ac02f0029 0xbc259400b805e) (w 0x836017847483d7 0x3a20d9c02f0365 0xbc5f440e9805e 0xa260178bca8493)) (q (w 0x2fea14fc02f1965 0xbc19142bd805e 0xc560178488859b 0x4aa191c02f19e1) (w 0xbc351412b805e 0xd4e0178844869b 0x6e20c2c02f0309 0xbc1de41b9805e))) (q (q (w 0xdc60178c5a86ab 0x2172139c02f04e5 0xbc5cd4383805e 0xe260178932870b) (w 0xbf21c6c02f1939 0xbc3c142fd805e 0xe5e0178bb68727 0x36aa0a8c02f02a1)) (q (w 0xbc0b54399805e 0x2ee01780ba82d7 0xa5a02ac02f00a9 0xbc0494297805e) (w 0x4601780108127 0x1c52017c3131b35 0x43c07a43a782ca 0x1ec418488330753)))) (q (q (q (w 0xb961728cf90626 0xc1c13b8a251065 0x1ec40808cf90a36 0xcb4017821d046e) (w 0x206c6c883a705ca 0x86a080c88f016e 0x31e4445427780a6 0x224c447821d1826)) (q (w 0x6c42a284df149e 0xa8c0c38d9104ee 0x67c31787150e12 0x223440d818f02ca) (w 0x9de15b8101016e 0x1c4c172c1870545 0x33e40c7862f056e 0x9de05b881b04ee))) (q (q (w 0x1321d3c02f0f61 0x51a026c0db0532 0x13426f854505ea 0x67c38480970c66) (w 0x223408088331b22 0xbd66e283a6809b 0x20cc0c68635009a 0x13412982f4809b)) (q (w 0x1360c686351066 0x134196823711f1 0x40444982d904ee 0xeba026c88d111e) (w 0x43c4cd825304ba 0x27540c088b30f62 0x20cc15b80b71036 0x61c58d85930b2a)))))))) (q (q (q (q (q (q (q (w 0x18c67c81ef042a 0x13411f8a4f065a 0x18c04d83c080c7 0xcb458d8cf903de) (w 0x2dc026823f149e 0x2422031c393009b 0x18cc08787b102aa 0x18c419809701ea)) (q (w 0x2ca4209404d809a 0x8c0b184210172 0x3d4025808906ba 0x2d407940638102) (w 0x9fa04dc3ad01e2 0xa7c15440b581fa 0x602080c17f05b6 0xd520aac23f0622))) (q (q (w 0x60611f83370dea 0x8de541805b1889 0x9de19a833102c5 0x23ec37789990295) (w 0x4bc0b8429f8d52 0x65c69a83c31bb6 0x1e6c034827a85b3 0x544039427b8526)) (q (w 0xd2c1a781b30742 0x334114827b00ee 0x241d9819b033a 0x9ec11441b3800e) (w 0x2406681b30376 0x4320d9c3b3033a 0x334104822904b6 0x14bc090410d84b2)))) (q (q (q (w 0x82c056803d00be 0x3c16b897505ba 0xc1398259021a 0xecc0b080cd167a) (w 0x153c582405f8366 0x436192807312ea 0xa41c280651779 0x334086800f05f6)) (q (w 0x17e1d9805f0332 0x2ea4153838902b9 0x1960668b8d0306 0x8240ae80930399) (w 0x3c114841b00ca 0x60c1bd837f0742 0x3345c682fd0456 0xd9a032c05f0672))) (q (q (w 0x2e3411583a1000e 0x334032834b00be 0xcc2f68c1680cb 0x1a424f8009006a) (w 0x1dc60a83670152 0x17c06682ef0372 0xcc60a815c8067 0x33407383490067)) (q (w 0xd3c073409380be 0x1ca049c0cd0126 0xd42c581510432 0xd9c054800716ca) (w 0xd3c0e2834b00be 0x33403280930a9e 0xd4019805e806b 0xc9400781d88067))))) (q (q (q (q (w 0x82c3cd87370452 0xdfc0e2824900ee 0xce406683491752 0x24c0f9854f00be) (w 0xce019803500ca 0xac42df84930681 0x17e6a480c8806b 0x1e92032c079143d)) (q (w 0x1de05b88130752 0x8640f6803d0309 0x46c0a440938436 0x243c0b540a9810a) (w 0x8a2073c0790e06 0x41c09681251c26 0x436186830f0016 0x60a090c2111079))) (q (q (w 0x243c0c241258baa 0x21da0a4c1d3143e 0x5461f18833045a 0x1f0a0aec4230891) (w 0x52c15282a30096 0x9dc47d868f028e 0x5ae6a2859682c3 0x214c41287fd1171)) (q (w 0x716119820e8367 0x2302080c1010015 0x68449c8a7717be 0x8746be823b0716) (w 0x19404041cd8872 0x7ce26280658002 0x5a40b78cc90fc5 0xcac0318d0282d3)))) (q (q (q (w 0x9dc0c78a3502d2 0x1e6a0b7c44f03e6 0x6ec245849f0ffe 0x6e20ddc0cd05da) (w 0xe20f9c30d061e 0x20cc3d8876d021e 0x116421340398982 0x83e2548df08413)) (q (w 0x31441f38a9d0ec5 0x40c107814a8423 0x63447d80390422 0x116c06c403986ca) (w 0x1d8c1d487588207 0x56c0af420f80ae 0x6c438185c282bf 0x29dc53e8633043a))) (q (q (w 0x21f2108c10f012e 0x2c7a10cc8a904ea 0x126c0b1822984ee 0x26444a87e30932) (w 0x1b7404a86331592 0xc3436f4095812e 0x20e41c58bbf170e 0x1edc04a8df908fe)) (q (w 0x102c04b86dd16da 0x30da04ac13310fa 0x4240a4423399ca 0x9260a5814700f2) (w 0xe2c2a885491161 0x282408284930922 0x137c0b281a10e82 0xdbc24f807b0362)))))) (q (q (q (q (q (w 0x3c06880c70b7e 0x1ee07e80170012 0x130444782851171 0x1b9c0f440d18926) (w 0x9e41c584910926 0x1304447836f0362 0x127c04b863309be 0x1c0a12dc8b101fa)) (q (w 0xf5c1cf83430472 0x6fc024822907a2 0x12441c585491a12 0xd0424984a50942) (w 0x22743f580b3017e 0x20f4260888f06de 0x31c2df84df00f6 0x6845048097127a))) (q (q (w 0x96c07e849f1162 0x187c6fe863884b7 0x2e141a781bf036e 0x3c1c583a30a92) (w 0x282404b8ac90166 0x12420dbc2770342 0x6240d781b701a2 0x96c45c8dcd01d6)) (q (w 0xdbc44e87eb1162 0x137c03d883d0982 0x1ccc37180c70b7e 0x34607e849f02ca) (w 0x2b244478ba71171 0x34c408241af812e 0x13c1f081a90e0a 0x22ac2ef81af0bb6)))) (q (q (q (w 0x23b4068853d019a 0x16fc0b281a10e82 0x2cc24f80c709be 0x3f423c889d0fd6) (w 0x13e13b84c1111e 0x61c5ed80631155 0x1fac0c7862f054a 0x11e406b80d184ee)) (q (w 0x4a4412800904a6 0x6fc18d40d7809e 0x784189854910a6 0x33403a838b1162) (w 0x7ac455835f0922 0x113c1c3802302b2 0x17d43dd8187034e 0xadc54e82a50bee))) (q (q (w 0x4ec3198a090c5e 0x137c04b81a1031e 0x1fac00b80d70186 0x20f407e836f113a) (w 0x2094056825300f6 0x1d613b804f0252 0x1f9454e8e010f75 0x209404b813b0c66)) (q (w 0x4a4412807501a2 0x11e4004804f04a6 0x1eea027c07b107a 0x1304447830b100e) (w 0xa7402787e5022e 0x94c09d84c11b9a 0x8f415e811680eb 0x1ee14e8b0b0eee))))) (q (q (q (q (w 0x101c1d686690329 0x3640d3835f06ba 0xa94225844901ba 0x1944317895f0dc6) (w 0x2274118807b0caa 0x28413b81ff04a6 0x9c428680ce80f7 0x22ac1a1839f027e)) (q (w 0x2e5413680230386 0x1ec42982c10f32 0x4ec02784c1111e 0x17d4227811704a6) (w 0x1d409d82b70bee 0x1d6129804f053a 0x1ee5ca82e118ed 0x2b60ac83cd0385))) (q (q (w 0x33e44780811972 0x66411c872717c5 0x312068c00f0606 0xd0c249806f029e) (w 0xea45f083e30f76 0x1ec1cf88b91b9a 0x36c4134883d019e 0x13044478075104a)) (q (w 0x3c00b8b11009e 0x45c02740098012 0x113c3a58dcc80df 0x24fc186839e80eb) (w 0x13044478bd907c6 0x1304182807506de 0x1ad203ac00906de 0xe8c6528451074a)))) (q (q (q (w 0x124404480ad0776 0x73c0a581470462 0x20042608075111e 0x25c31980430092) (w 0x22743f580b3001e 0xdbc179804f08f2 0x2004050407584ee 0x78c2a3407b86de)) (q (w 0x6ac11a83cf0aca 0x7fc54180811616 0xc1c050885312c6 0x1fac5ec839f0506) (w 0x18cc0b2869f113a 0x113445881a11412 0x2b2403a840300f6 0x1dda03ac36f012e))) (q (q (w 0x124040807f01ce 0xdbc03a82ff0086 0x13843ff88b080eb 0x4cc0cf81bd0b4e) (w 0x2e543cd80d11156 0x94c02784c1019e 0x1bc00485bf0526 0x2e2c0f4400980ea)) (q (w 0x31c40ca83db06ba 0x2b4314862b0cce 0x3d404081190112 0x9dc04b893d0086) (w 0xa9403dc1a700df 0xb8430b88b8818b 0x2dc4868853056e 0x33c004800f002e))))))) (q (q (q (q (q (q (w 0x31466940098982 0x18bc004882504ba 0x2cc260888f031e 0x1d441e889d0fd6) (w 0x8a40934009809e 0x124c24c849b09ba 0x13e13b8754801f 0x18aa002c2770009)) (q (w 0x9dc4c540c584ee 0x34613b86b4819f 0x188a06bc2770c3d 0x9dc27540dd84ee) (w 0x45e13b8a26820b 0x2042093c27711b1 0x9dc0e0413f84ee 0x65613b8ca4829f))) (q (q (w 0x21a0d3c2771a65 0x9dc24a408784ee 0x6be13b831a8357 0xbda0dbc27718e1) (w 0x9dc09c41bf84ee 0x47e13b811e8273 0x26a031c27700c5 0x43412f409b84ee)) (q (w 0x62406f813a821b 0x70667e8c1081bf 0x208c42887fd1169 0x5c4033898e839f) (w 0xb8448082a913be 0x9041e041e3972a 0x53a0f5cb5903a6 0xe44545854303ca)))) (q (q (q (w 0xb6c32c8a42829f 0x2d520f2c1ad0286 0xbc409d80970b42 0x2b404042358592) (w 0x96e1168884815b 0xc6415a80a30309 0x644003819717c6 0x36240c2426985be)) (q (w 0x1c0c88be304db 0xc6134803105be 0x24520c8c22d108d 0x11fa134c1070066) (w 0x11545ae82290936 0x9a4205894902c6 0x1c61e81090236 0x212c3e580310036))) (q (q (w 0x2b2436e809903fe 0x130442380970c66 0x98200dc0b7028a 0xad409e85c104a6) (w 0x1e2457b80e310ae 0x130405b88470036 0x146200dc19d0062 0x2c845798bb301aa)) (q (w 0xdcc10e80fb033a 0x67401880430092 0xc3419140fb8036 0x42c018819d005a) (w 0x9aa114c0b701f6 0x2ac6978a87137a 0xadc11481db1ad2 0xcc086802701c6))))) (q (q (q (q (w 0x4f40fb802d0216 0x2dc0ce801b01f6 0xc400184c1000e 0x8740f883748037) (w 0x86c10a807918e6 0x1240cb80b7038e 0xc40b2869f0086 0x2b32013c4c10036)) (q (w 0x124179812114ce 0x25c56482190086 0x1cc419281a111da 0x9c08084c10036) (w 0x23c54040ab8062 0x4360cb826c81f7 0xad429c82670719 0x404055810d0056))) (q (q (w 0x65c00d8031004e 0xb2013c0430092 0x9c5fb88fd0266 0x6c0218049032e) (w 0x1e00384c10062 0x236c55f85bf06f1 0x9e64a80288037 0x5ca015c1d31679)) (q (w 0x18bc152402d84b2 0x61c3e4825d031e 0x5dc0b983390a32 0x1ce03981de8063) (w 0x5dc0188817137e 0xc60b9833b0672 0x26fc0ef825103b1 0xce40bb8031005a)))) (q (q (q (w 0x374a016c1730676 0x18cc0bb8339137e 0xe12018c173012e 0xce459e8519038e) (w 0x1d0c15e8a1c8157 0x1c5431787170546 0x61c1058165031e 0x14643ed86eb0a36)) (q (w 0x13040158b3d126e 0xb40b9833902ee 0x127a086c0310f8a 0x2ae19e80ab014a) (w 0xce401582750dd5 0xc4055810d0fae 0xae0bb8173005a 0x5dc19e82ff093d))) (q (q (w 0x116c4dd403182e6 0x1f6c000878106ba 0x25c1ae8ca68157 0x13043eb810d8816) (w 0x22c01586ab0156 0x6c412b40ab8092 0xcec03982b30f8a 0x1aac055817702e6)) (q (w 0x12404580490056 0x1f2408e8a7c80e7 0x378c43481d30157 0x5cc0d881a11412) (w 0x1f5c01586ab00e6 0x6c401880aa827b 0x29da018c13d0fae 0xf6c0f440ab8272)))))) (q (q (q (q (q (w 0x8c24981b70273 0x31407a81090922 0x1a740b3806315b2 0x22423c833b067a) (w 0x2b240b98031010a 0xac355835d012e 0x59e260885e827b 0x4f60b98031027a)) (q (w 0x3fe0b2874101fd 0x3fc24984c70921 0x1da412085950abe 0xf641f283e710da) (w 0x18cc19d833d1722 0x4f43558097127a 0x59c015817300e6 0xd7421f402b82e6))) (q (q (w 0xc6015803080e7 0x20aa07fc8e91049 0xa9208ec847023a 0x1a3c12e8a770402) (w 0x29dc424413d831a 0x5ce184838282cf 0x676169814504c9 0x6dc225836b01b1)) (q (w 0x4fa0d0c4a5034e 0x19c6d841b78112 0x69c0db814a80cf 0x2dc3c4801901ea) (w 0x25c319877f0f22 0x6de0b287410d3e 0x334c152811500f5 0x6dc3c2825d028e)))) (q (q (q (w 0x25c319877f0f22 0x2a2203dc18d0d1e 0xf6c06841b785b6 0x6566b58255032a) (w 0x287c0ca830d19b5 0x10c03c80890092 0x1ec6ad81470296 0x30a422780970c66)) (q (w 0x115c228877f0f22 0x4e4068407b8f1e 0x204044813f034e 0x1dfc3c8878701ea) (w 0x4e63c7845708a2 0x42409680ab1ad5 0x1e2466d810717b2 0x1e4422780b7035a))) (q (q (w 0x30a4261878f0efe 0x2912055c13900f6 0x98c0e6412d817e 0x342c54780491866) (w 0x1d5c1238cb9090e 0x30a43c7878b00d6 0x48c055813900f6 0xbac1b685f70a36)) (q (w 0x336c1878d6b0952 0x4e4055844f025a 0xc243c78c2900f6 0x1ec09c812d19b6) (w 0x5ea035c44f1852 0x19c5ec812f0262 0x1ee22d806a80cf 0x2e2c6dd835d01dd))))) (q (q (q (q (w 0x2a0c00c821d056e 0x12406280d114ee 0x1d0408c81150112 0x204021893d0d3e) (w 0x20cc04b816501ea 0x221c3ec8c29089e 0x2dc424845508be 0x65c3c940ab80d6)) (q (w 0x10c03380490102 0x130c05581b719f2 0x1ec42f8c29089e 0x1ec4017884880cf) (w 0x3d4040810f027a 0xd14424402f9066 0x1243198249009a 0x206c0178043012e))) (q (q (w 0x19e03d806b00ce 0x4ec04382c502f1 0x2f6450f82530092 0x52c194810900f2) (w 0x18cc44387d901ea 0x1b02035c1e1012e 0x10c2a540878332 0x1ec67c80ab8102)) (q (w 0x113c6148067025a 0x1ee116878c80cf 0x307c03d846104b5 0x11fa03dc0670982) (w 0xf3c0ab80d1801e 0x1fcc7058dd10132 0x1b745648633110a 0x9d45cb40ef812e)))) (q (q (q (w 0x1e34093806114ce 0x8407784610efe 0x3d4215804b088a 0x2b240de83170102) (w 0x13040018097033e 0x2ac04f406180ce 0x43e14a8a8881df 0x19c030844f01de)) (q (w 0x33c2b1827c80c3 0x39c06b88b50362 0x1246e880890492 0x20431981090236) (w 0x25c07a83290086 0x221445287f300f6 0x1304230845f08aa 0x43c0dc40ef80ce))) (q (q (w 0x3bc26081198156 0x3be0308067089e 0x18405b81f30215 0x46e03384c100f6) (w 0x61c132829f0f11 0x22402481610616 0x2c540a580430efa 0xbcc319811b1842)) (q (w 0x18403d8097031a 0x19c07784c10f1a 0x19c260844f0232 0x8d4643406180c2) (w 0x19e04b8ac9100a 0x2f7a03dc0ad1125 0x56403d88c90346 0x42402840ef816e))))))))) (q (q (q (q (q (q (q (q (w 0x46662081470092 0x206a077c06101dd 0x3bc03d8235015a 0x18c457407b80c2) (w 0x6d431681be8237 0x87c111869f0dc6 0x22c62089670ca2 0x49e12288188247)) (q (w 0x1f604b807d01bd 0x1f206fc0610159 0x206c449812d8592 0x3bc03d806101be) (w 0x233c08c884080f7 0x221440286d511f6 0x1ccc2e08ad081df 0x19c1ab8165016e))) (q (q (w 0x1ec26080ef00cf 0x8c45740ef80c2 0x2dc46485e88233 0xd8c03084c10066) (w 0x464260803300c2 0x1ec26080ef0066 0x4b408c412f80c2 0x18409780ef0066)) (q (w 0x22d2077c07b0982 0x19c097c88504ea 0x18403d80ef0982 0x362c37c822480cf) (w 0x4e40f988408273 0x20a445a888503f2 0x10442b84c106a2 0x4e41438d488273)))) (q (q (q (w 0x3bc08c806710ae 0xe6209cc06100f6 0x382c09dc3130622 0x46409c80970c66) (w 0x18403d84c1110a 0x17a4021819c8233 0x814214413985a6 0xa2c21784030196)) (q (w 0x3c42258449003a 0x2b2402585bf01e6 0x62411683290c8a 0x4dc04b80f50102) (w 0x744648846803b 0x2c200ec0410982 0x46409c801d00fa 0x1ec033804100c2))) (q (q (w 0x1d7407a401d81de 0x130409680b11032 0x2dc030811900ce 0xca00ec07b003a) (w 0x1e34011879506ae 0x10600e80610986 0x1304033c0df0f1d 0x5aa020c01d0082)) (q (w 0x1ccc1ec80eb0a36 0x18643cc816519f6 0x1e3c3ce80610b82 0x1304056878e80f7) (w 0x130413a878c80fb 0x1ec00e80410f2e 0xa8a03dc01d0f12 0x13940a740eb8402))))) (q (q (q (q (w 0x1c241948023045a 0x2e1431980a9033e 0x1bcc46280971592 0x218c06b80c514ee) (w 0x2b2434f80a9170a 0xca404b81650c66 0x37c3c784c10f1a 0x1e743bf879100c2)) (q (w 0x7403d87890f2e 0x1f43c640418082 0x444185877c80f7 0x7411680f50f0e) (w 0x74030807b0082 0x12c1d6815c803b 0xf8c564836b0042 0x25c0ac80f50102))) (q (q (w 0x1f5443c832710ee 0x32c01d404186ae 0x6d4321863d059e 0x2a0c58583590422) (w 0x2124419800501ba 0x103c20380ad0fb2 0x1a7c010804b0892 0x20432286331592)) (q (w 0x25c0b2815901ea 0xaa4119400580c2 0x1244dc8199068e 0x2a0c6208da3056e) (w 0x18cc564869f00f2 0x25c0b28081000e 0xd5c00e88470082 0x354668403b80c2)))) (q (q (q (w 0x2ac0a4888b0202 0x1e404580490046 0x3d404080ad0212 0x18401d84c1000a) (w 0x2b1c1be4005803a 0xee423881902ca 0x1a7c42482211035 0x1062608165015a)) (q (w 0x1841ab80050076 0x89c0518b34800b 0xee1478315017e 0x17d407b83870305) (w 0x2fc0a182db1886 0xec6818867035a 0x60a01dc4c1003a 0x127c16a807b9832))) (q (q (w 0x9441cd848b05fa 0x7d43a3407d819a 0x227409140cb803a 0x32fa06ec5b30fd6) (w 0x2f5c06080e503da 0x122072cb211b76 0x18406580e501ba 0x3be571810281cb)) (q (w 0x1b04046808f02ed 0x12400481990d6e 0x10b440480dd07ca 0x39415b80ef07b2) (w 0x1400e806100fa 0xa42dd8048811f 0x5c19d89a70d6e 0x23c19f800d0026)))))) (q (q (q (q (q (w 0x122009c17f003a 0x52c62080790dee 0xadc541869f0ca2 0x23e00e852d0196) (w 0x310403c80870091 0x186c34f86510296 0x217c03e808f111e 0x1304002801d0026)) (q (w 0x1f6058810a8027 0x21e443b80c50341 0x24d40a8847b0faa 0x3d422480b90096) (w 0x25c564844b0042 0x55c4c340878102 0x1fc05d80490522 0x18404080790116))) (q (q (w 0x740f281b9000e 0xea045c4c30216 0x222a01dc0610046 0x22a047c023015a) (w 0x68a01dc0050076 0x1304030808f0026 0x4e01d80050116 0x4c083836f17b1)) (q (w 0x17d2009c0050076 0x43c14a84310106 0x2fc0308087040e 0x88408e403b803a) (w 0x1f40b280f50d3e 0xec085830d0107 0x206a01dc013000a 0x26a035c87700d6)))) (q (q (q (w 0x49c3ea8879158e 0x1ac12283e30386 0x2b24025844b0042 0x25c07a80810c8a) (w 0xec0dc80870026 0x20c010c061000a 0x8403480050026 0x16002803b0372)) (q (w 0x100c056820719f1 0x8604b8ac90892 0x18400980410009 0x4e172829e800b) (w 0xb5424f807b0375 0xcec1cd848b05fa 0xaf201dc0cd0052 0xbc4848041847a))) (q (q (w 0x37c021881b0092 0x1405b818d11f6 0x3e401e8384805f 0x1243b6804d0126) (w 0x204021807900fe 0xbc002801d01be 0xbc030808e805f 0x1c8450f8354805f)) (q (w 0x12403c876b047a 0x23ec02180811616 0x740308357031a 0x16002802f0982) (w 0x100c13f80ab0371 0x140c7895f0892 0x1601784c100c2 0x8c3ca402f80ce))))) (q (q (q (q (w 0x1e3403083568087 0x19e002802f0982 0x380c2a18b490f31 0x2e1406286f309ca) (w 0x18cc56487090152 0x18404b819f0652 0x140c001877f003a 0x19c01987970722)) (q (w 0x1401784c10f1a 0x1600280610086 0xadc4e089df0879 0x140a5829f00f2) (w 0x2c840708346803b 0x1e415b89b90d36 0x664002814b053e 0x1400081a3005f))) (q (q (w 0x35c08f82f88087 0x5c41b880b30f7e 0x12c54082410336 0x1fcc45288750112) (w 0x2a92030c0791ba2 0xe1408f82a3061a 0x373463c851f030e 0x287c0e480d500c2)) (q (w 0x215c09e8dcf0492 0x1a7c22c88a50fe6 0x1a3c0b287410dc6 0x51c084814b00f2) (w 0x18cc0c6804312fa 0x1860028001012e 0x261442480eb04d5 0x18cc0a5818d0d1e)))) (q (q (q (w 0x10c4be8061012e 0x18604b8633031a 0x194434f89851505 0x10c0c640678492) (w 0xa32021c0970c66 0x10e0308043015a 0x1860878a1f0309 0x113c034c08100f2)) (q (w 0x14021800100d7 0xe94106806080f7 0x217c1af83590df6 0x1e402587d9110e) (w 0x20405681590892 0x10c002800101ea 0x10e03d80971592 0x3114030c05b19a5))) (q (q (w 0x1ee354868f0c6a 0xb3465f809111f9 0x22b458c81d305b2 0xb1a041cd35000a) (w 0x2fe424781490e4e 0xf0c417408783a6 0x22b41a640838106 0xac2ae408b800a)) (q (w 0x22c015c0170676 0x34d4002831f0122 0x24e4be80228117 0x2046e88459011d) (w 0x21a054c0430137 0x1400088330106 0x22c14640838986 0x46ef808305e6))))))) (q (q (q (q (q (q (w 0x2a42618133000a 0x232c0e240838086 0xd7403f8083111e 0x2a4424888b0eda) (w 0x36d401140838086 0xf02054c8391082 0x9040e9899505b2 0x1445682888167)) (q (w 0x1418f802b0173 0x24c41040bb9a6a 0x1a3c5408187184e 0x4040818d00f2) (w 0x2ec0548043000a 0x20c1208ddf0166 0x402181330986 0x1a0c5b14093800a))) (q (q (w 0x2fe416c82cd091e 0x34d400283c30d12 0x1400080a90167 0x1d2062c4c30266) (w 0xb1c22c80791346 0xe2c24780510292 0x405481d317f2 0x3142618133000a)) (q (w 0x14602180830126 0x14442480671065 0x10c0028001018a 0x2e2c08b40518106) (w 0x19e28f83e506ba 0x1d622c8dcd115e 0x1862004c0090d5d 0x2b2449e816900ea)))) (q (q (q (w 0x20e0c78a35012e 0x2a6261800908f2 0x5460781cb0aa9 0x22b41ae89c5030e) (w 0x224c42f888b0fb6 0x14f418f80090152 0x409984c31a6a 0x260c78a35000a)) (q (w 0x20c03a80231155 0x25c564893d02d2 0x24146818f146a 0x14417981650dc6) (w 0x11e429e80430126 0x2cc05d40098986 0x49200ac2411816 0x1461cb85f70a66))) (q (q (w 0x20bc1068b1905ce 0x7ac0434075800a 0x4cc00283c303c6 0x5600a808a8107) (w 0xfd2043cb0b0ee5 0x1ba045c7610a6a 0x309c5ba818b0ede 0x28d40b480870116)) (q (w 0x454319893d0d1e 0x3d404b818d031e 0x52a03ac07500df 0x18cc4278821027a) (w 0xd4c0284087812e 0x41068b6f0512 0x340154051800a 0x90403a81668057))))) (q (q (q (q (w 0x20c00a8051043a 0xac0048c0b1732 0x130c00280011a6a 0x79a00ac0430266) (w 0x14600282e1115a 0xf9422884570665 0xd6c369835d0a3e 0x1d641e8839106a)) (q (w 0x2094150805b14ed 0x19c429889d01fe 0x40ff808702d2 0x24f40b286e3000a) (w 0x67c4a380971592 0x63c51a818d0d1e 0x11e429e80750086 0x25c49e81650dc6))) (q (q (w 0x24015801500a2 0x10c09984c31a6a 0x29da02dc0050002 0x221c419881b00c2) (w 0x1a3c0cf89471092 0x7fc028805b031a 0x34d401580090a7a 0x4cc26180050002)) (q (w 0x545ac8043002a 0x10c09980050002 0x561b282428013 0x1443a88ad1915) (w 0xcec018855c8057 0x1dca006c00d002e 0xf9c45687b70256 0x20e41808d030752)))) (q (q (q (w 0x5e002800110ce 0x4ac6e883f50ef5 0xae002802b1b7e 0x18cc01584590045) (w 0x400b8097127a 0x130c0b286e3000a 0x15c3b940178086 0x1aac1d487b70256)) (q (w 0x1c32015c0051072 0x1417085f91366 0xc4227808e8063 0x1461ae818f146a) (w 0xb8418a864b0056 0x14000831f002e 0x142200bc0430986 0xae1ae8b91152a))) (q (q (w 0x1bda00bc39d002d 0xac28480790a36 0x1db202dc23b06ba 0x4608824100ae) (w 0x303c2c94057800a 0x146c0c380570476 0x271c1ae850503ae 0x28d400b888d1116)) (q (w 0x40048043031e 0x4c401b4017800a 0xc5201bc6e103a2 0xdc1708ae70532) (w 0x23c261844f08b2 0x416680e101c6 0xac10c4037800a 0x63c51a8097127a)))))) (q (q (q (q (q (w 0x8540c3821700f2 0x401b81c70476 0x78c3e9402b800a 0x219a02bc00503f6) (w 0x61c015805700b6 0xdc11d81c7042a 0x25c0c7893d146a 0x72015c0050002)) (q (w 0x217c002800101c6 0x2de466087da803b 0x400e82cd14aa 0xd740eb401d800a) (w 0x634319801d030e 0x2124446888b012e 0x2402180170056 0x69404889c8802f))) (q (q (w 0xae09e8080803b 0x26c02bc52103ad 0x22bc02988b506ba 0x116403580050002) (w 0x10c04780050002 0x1ac01140538012 0x5c0028001051a 0x5e02180531116)) (q (w 0x29dc141822f034d 0x1f8c4558d030a3e 0x594371884f112a 0x58c5c586fa80a7) (w 0x229428f835d0112 0x5943718dcd0fe6 0x115c22c8097127a 0x16e04080f50096)))) (q (q (q (w 0x20403c818500a2 0x115c02980050002 0x10c0478043002e 0x22bc17081e680a3) (w 0x1b92029c17f000a 0xb842fc8c370a36 0x113c22c805300b6 0x5c0c78a35000a)) (q (w 0x10c047817f0086 0x2ac01b405180a2 0x30da01bc04300a2 0xb8415785f50526) (w 0x141444981870a36 0x141ae8dc903ae 0xaa2028c18f146a 0x75c449818705c2))) (q (q (w 0x271c028835d1b92 0xdc446888b111e 0x5c0c78a35000a 0x33a01bc0090086) (w 0x22428280d709ea 0x2b641ca8b9109c2 0x1b4c1f280671716 0x1460b4851f06ba)) (q (w 0x1c02029c069115d 0x6a40c9808501ae 0x209427081d70296 0x14456c88b1113a) (w 0x114422b805306ba 0x14000844f08b2 0x24f431981650dc6 0x130c23c80971592))))) (q (q (q (q (w 0x5c0c78a3502d2 0x23c02180370012 0x1ac0ac40378086 0x46e4835d1126) (w 0x22340c78a35000a 0x223c021888b0012 0xba004c037002e 0x7c04b818d0c66)) (q (w 0x34ea00bc0a103fe 0x4343eb8a77043a 0x1c002809f0c96 0x211a00fcc0b0982) (w 0x130404a801f021a 0x28400480170266 0x34456809e803f 0x142c1811303aa))) (q (q (w 0x4cc00f80a10982 0x282006c009002e 0x240038bdb0332 0x1daa00bc00d01aa) (w 0x2c2c43f807900ae 0x8641ae8a670102 0x2b24319800d003f 0x242608017012e)) (q (w 0xbe04b86331ba6 0x113c170803103cd 0x145338023159a 0x63c51a80971592) (w 0x5c10c803f06ba 0xbc00680090982 0x9040578d4a801b 0x1e403d8763105e)))) (q (q (q (w 0xee45858281023a 0xc00280f50102 0xc5c04b8633031a 0x24260819f037a) (w 0x18cc12481ff001a 0x374c00bc53d012e 0x8da017c0970c66 0x67c4a381650d3e)) (q (w 0x208c13a88188063 0xb0c13a8846806f 0x17040768037140a 0x3409781650e66) (w 0x26ac28d80090982 0xbc06a83690702 0x5c00f402f8012 0x2b243198c410092))) (q (q (w 0xbc00484c1012e 0x206447287a4802f 0xf3c23f401f8162 0x102c04c8163001e) (w 0xc40a988310f8e 0x924042811d14c2 0x14f400f814b028e 0x1b745648003000a)) (q (w 0x1240cf81bd062e 0x130404b86331882 0x20ea007c009001a 0x20c200fc275119e) (w 0x51c08e801f0056 0x25c319800f006e 0x3600680090982 0x1ee41e7815301a1)))))))) (q (q (q (q (q (q (w 0x25cc13a809902c6 0xc002840b162a 0xc5c38486dd1592 0x52c042819f037a) (w 0x7e26080970c66 0x58c52483770df5 0xf3c1e5838f0896 0x158407381b10a8e)) (q (w 0x7c3ea887f0ed6 0x2140448109001a 0x1c540a581471616 0xc5c3848ac902ca) (w 0x3104024819f037a 0x3c01f80970c66 0x2600b80090982 0xa240fd81cb160d))) (q (q (w 0x8fc002890305c6 0x25f45f8814c801b 0x2405b840b1036 0x80c24b8b44801f) (w 0x3e530840b001e 0x3c40c82031061 0x3415e803914c2 0x2dc0aa8181047e)) (q (w 0x25f41b0400d8012 0x25a46e7835a801f 0xcb415b80a7001e 0xe411e815b02be) (w 0x3e00480b7000a 0x5e005838517b5 0x2d6418483071929 0x34261813b001e)))) (q (q (q (w 0x298407a400d8012 0x2409d801f8982 0x13040b9402b801a 0x24006813b0056) (w 0xae1848008801b 0x36410482d112f9 0xa242ba836507b2 0x240c0af82b705c6)) (q (w 0x13405b80050072 0x12ec004823f0276 0x22017c009047e 0xac00b8031860e) (w 0x130c09d802f001e 0x36006800901aa 0x24260802b0705 0x4ec04b86330772))) (q (q (w 0x284004800d0982 0x2dbc0f78288801b 0x14000823f016e 0x411f815b149e) (w 0x240aa820f000a 0xbe0028001001a 0xa2458c823d00dd 0x3c188831319f2)) (q (w 0x3400480b70986 0x3e01780050002 0x113c01580691b95 0x140008031011e) (w 0x612006c00d001e 0xee403c83110626 0x2404b86330296 0x3e050800d0982))))) (q (q (q (q (w 0x3c183802b013d 0x31fa004c00d0012 0x2400282e7017e 0x3e3478012801b) (w 0x2418883130371 0xae1a181c28027 0xb423182411801 0x34d424580fd0456)) (q (w 0x400480cd00aa 0x2a92016c4c3000a 0x3246a482ab0422 0x1400081dd005f) (w 0x146c2e380f48063 0x1b414d83c6806f 0xac424580fd02ea 0x70428680c301b6))) (q (q (w 0x157c53b821d1822 0x113c10685f5006e 0xcac05f800d05ce 0x77412c8031007a) (w 0x1401c800102fe 0xc626180090192 0x5c424f80c10139 0x3e44fc80bd0bb2)) (q (w 0x31e4231833b0916 0x1adc605824d1a6a 0x240668029002e 0x130c00280390002) (w 0x7f4094897a8053 0x1744aa803782f6 0xa5c12080fb0512 0xfe0cc89c30012)))) (q (q (q (w 0x30244aa894f006d 0x36cc64a823900ba 0x240cc89c3007e 0x4014802f006f) (w 0xc426180050072 0xbe1708dba8053 0x8e401780090559 0x209201fc0050002)) (q (w 0x10e3d288230792 0x5b40d587b3035d 0x2e841528bbb0112 0x52c0a3804b0402) (w 0x1a3c04b86330012 0xae415f8a77031a 0xbc01f805f0086 0x78411c80290076))) (q (q (w 0xe400080310732 0x130c00480c9000a 0x20cc10880c88053 0x93a014c0290f62) (w 0x2b2017c009019a 0x52c6e8803188b2 0x5f201dc0970c66 0x4ac12081c1016a)) (q (w 0xa40bf84c30076 0x1400081dd04b2 0x1294082403b8012 0x8c456d845908a2) (w 0x6cc0e78b9f0a3e 0x1aa404b89350012 0xa0c017803b031a 0xbe002800103ba)))))) (q (w 0x1c4197848d04fd 0x34227820d0056 0x34c261802f0656 0x40ee82590052) (w 0xa34014c009000a 0xae002800103ba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033811097),(1,1843409),(2,152),(3,15100993671),(4,115),(5,12081004679),(6,136905372786869),(7,1950154850281390135),(8,810745251450986635),(9,14631313565),(10,136349912006753),(11,127008761086124),(12,14020966784803711713345),(13,931034281038656337069954883672),(14,579425458483194356599402610822),(15,15101018268),(16,9187487457839768551512),(17,843864),(18,15101018256),(19,129206173728940),(20,8523404673935943835745),(21,9150625515232048922805),(22,74962071826276324029669521),(24,991329),(25,1058472921126355058),(26,15168413810),(27,614088990169229604358584656017),(28,120409006768272),(30,1121525515335147634),(32,106115422871697),(34,12953297035),(35,91812979466254),(38,1053965471060451424),(39,1824024376250146892),(44,14630912059),(49,62679075733538),(50,15033802905),(52,16711876783),(57,6912819214),(59,106115355607094),(62,1013415481489375286),(64,14),(71,15436873816),(75,428),(80,174),(81,100617462112370),(82,102816485367922),(85,173),(86,794712),(91,1581239),(92,7158160956099883532426),(95,136905640812658),(99,134154512908402),(102,129208120270962),(116,12081062060),(122,26),(131,102816619585650),(133,123707944304754),(141,9150620954452581629986),(142,981890284365807643),(144,1080964527627829306),(148,100617327632498),(154,1017928977057505394),(157,15503728797),(160,27985346652),(162,127005874454574),(175,1121502421832638609),(176,15975393810079520440326),(177,671814),(178,413),(183,75264118462397994179969113),(185,119859720970396),(186,873796743799586950),(187,124804368777350),(189,873793445264703622),(193,116561924391106),(194,98967791960206),(198,432),(199,420),(200,119859652853819),(238,127005875413167),(249,119859318071410),(252,16644595826),(256,3288653839),(263,12483526800),(265,3408064),(289,1585403418746421345),(293,68312352417405634432147570),(295,15168086130),(301,136354072559675),(303,842273747041992818),(305,8855495628299160641650),(311,1855545176132223024),(324,98967859093676),(326,1117015865776586848),(341,9150449853955188408377),(345,56524034345510701504708722),(349,842273745968218226),(357,85771571437656),(398,202317723664461),(400,2434171436923296868805242958258210),(411,9187564043224099520687),(450,12081004711),(460,15503622316),(471,1117016964818419826),(591,124258908258418),(627,194621209395299),(793,3514655),(818,13208413754460270772294),(836,1058470169796796589),(852,3547457),(864,8633913992245639692430),(920,15705358563),(1023,129207784300717),(1110,7158160958848662446218),(1129,1058442131310518411),(1152,828762948495417479),(1158,7158165463548002771082),(1159,102816485294234),(1178,3514721),(1212,792729753295634571),(1214,1117015865104736310),(1216,3416445),(1223,986391134678147211),(1257,123157852938387),(1295,11745468558),(1306,3449191),(1319,106115020226720),(1339,532528),(1345,21475369016),(1380,3514711),(1498,1573038),(1512,824256600088977543),(1540,7158165463547868733606),(1570,21475369008),(1610,15235186860),(1632,96218878623883),(1665,126455918198886),(1692,1058442681200550027),(1698,1450049),(1736,1080992568462647392),(1765,1117015864971198553),(1769,2343086),(1775,9150670557278186627245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084367 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x59428d832104dd 0xb9c2fa888f1b22 0x176c01e80bf001a 0x21243ec88870056) (w 0x1400482830052 0xe640328004801b 0x122c24f400d801a 0x2464a80e9004e)) (q (w 0x1f64031888a804f 0x90469c80b88053 0x1fcc08d402b9bbe 0x130c23c80090062) (w 0x4a4486402f801a 0x240400488d302f6 0x5bc0474031800a 0xbc014403b800a))) (q (q (w 0x130c004800d08f2 0x444bc8184805f 0x2401d4011811a 0xbc00684c308f2) (w 0x130c23c80090052 0x123412f400d801a 0x240bb82b3026a 0x3844e982ba8053)) (q (w 0x41c4c78bd10052 0x130c00280010012 0x215c1008c448053 0x2244be845902c2) (w 0xbcc0048081015a 0x34014818d0d52 0x1a241278016805f 0x140008009019a)))) (q (q (q (w 0xa4017828c802f 0x1a40004029801a 0x113c010402f800a 0x24014802f0156) (w 0x1234063400d801a 0x240528299121e 0x1400081d30986 0x85402380768043)) (q (w 0xadc50f81ef00f2 0x56c527832d0512 0x140008039047a 0x2014c00d0986) (w 0xee00680050082 0x3409d8029002a 0xb43ff8288802b 0x33400b8039047a))) (q (q (w 0x4ec0048015009a 0x3426180050002 0xb2c227802e802b 0x83c1318017809a) (w 0x54174815f066e 0x1400080090276 0x372c0114015801a 0x5418883131a06)) (q (w 0x72011c029001a 0xc4c022800b004e 0x8c0af820f0622 0x2dc26180050002) (w 0x9a005c015001a 0x3418484c30042 0xc2c12140158016 0x540268097126a))))) (q (q (q (q (w 0x2c01d80050002 0x5400b401d801a 0x2c01d801d0616 0x600680050002) (w 0x7fc0a28d450511 0x3304048400b83ba 0x1304019800b0d82 0x66400080070012)) (q (w 0x130401981dd006e 0x96a005c0090002 0x47400782ab0586 0x1f4260818d01ea) (w 0x2c006c0010012 0x504109400b976a 0x60c29885f30b7e 0xd425a84b7067e))) (q (q (w 0x2c23984dd0926 0x2408581530006 0x2005c001000a 0x13c378400f804a) (w 0xc7426f84e70036 0x4841ae851d0cca 0x2441a88411072 0xc44568384802b)) (q (w 0x87415b8d391812 0x6440028a771506 0x28d4007802b002a 0x2b2435487150e66) (w 0x25c0c68165031e 0x40fc84c10016 0x3e5da853d0012 0x28c094801102e9)))) (q (q (q (w 0x100c3b1849f0023 0xe44039816300fe 0x20c441c883b06ba 0x1cc400384c10012) (w 0x130402c40158002 0x2400840178002 0x92a003c001000e 0x13040048005075e)) (q (w 0x1c00b40118002 0x18cc6e9800b002a 0x1cc400881f9012e 0x1e004800b001e) (w 0x1e003800d0141 0x260435480190239 0x1304109818d01ea 0x1c23984dd0926))) (q (q (w 0x42c00281530006 0x2001c0010012 0x42608013003e 0x240f940038006) (w 0x42c00180010982 0x5ca002c0090002 0x1400084c10616 0x6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h62 h79 h84 h94 h95 h107 h119 h123 h125 h126 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4024,(R u1 Z13 1),(R u1 Z13 1)⟩,Z1135,(R Z2060 u103 103),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u39 Z310 39),Z4129,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1286,(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z614,(R u94 Z1479 94),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨(R u82 Z912 82),(R u98 Z1836 98),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4044,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1185,(R u34 Z2119 34),Z3318⟩,⟨⟨Z389,Z4147,Z389,Z389⟩,(R (R (R Z1364 u11 11) u31 31) u59 59),(R u62 Z2341 62),Z3615⟩,⟨Z638,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2654,Z3833⟩,⟨(R Z965 u84 84),(R Z1900 u103 103),Z2922,Z3942⟩⟩,⟨⟨⟨Z185,Z4063,Z185,Z185⟩,Z1218,(R u98 Z2163 98),Z3392⟩,⟨(R u65 Z446 65),Z1400,(R u127 (R u111 Z2411 111) 127),Z3683⟩,⟨(R u94 Z717 94),(R u34 (R Z1729 u2 2) 34),Z2707,Z3873⟩,⟨Z1044,(R u98 Z1948 98),(R u62 Z2966 62),Z3981⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1254,(R u43 Z2233 43),Z3491⟩,⟨Z541,Z1430,Z2499,Z3756⟩,⟨Z823,(R u39 Z1765 39),(R u62 Z2755 62),Z3901⟩,⟨Z1076,(R u39 Z2016 39),Z3091,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),Z2070,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4134,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R u18 Z1303 18),(R u111 Z2306 111),Z3575⟩,⟨Z618,(R u94 Z1528 94),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z922,(R u98 Z1841 98),Z2897,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1191,(R u34 Z2132 34),Z3325⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1370,(R u62 Z2345 62),Z3619⟩,⟨Z652,(R u94 Z1646 94),Z2671,Z3841⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2935 u59 59) u61 61),Z3946⟩⟩,⟨⟨⟨Z194,Z4070,Z194,Z194⟩,Z1228,(R (R (R u43 (R Z2193 u11 11) 43) u47 47) u59 59),Z3449⟩,⟨(R u65 Z452 65),Z1404,(R Z2456 u47 47),Z3706⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨Z1052,(R u39 Z1959 39),(R u62 Z2977 62),Z3986⟩⟩,⟨⟨⟨Z275,Z4094,Z275,Z275⟩,Z1264,Z2261,Z3506⟩,⟨(R (R Z563 u79 79) u107 107),Z1439,Z2525,Z3762⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u62 Z2768 62),Z3905⟩,⟨(R u18 Z1089 18),(R u39 Z2021 39),(R Z3096 u59 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,Z2083,(R u63 (R u62 Z3268 62) 63)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4138,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u82 Z1322 82),(R Z2327 u125 125),Z3582⟩,⟨(R u15 Z622 15),(R u94 Z1538 94),Z2636,Z3809⟩,⟨Z936,(R u39 Z1866 39),(R (R Z2906 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1200,(R u98 Z2145 98),Z3335⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,(R (R Z1390 u95 95) u123 123),Z2362,Z3635⟩,⟨Z664,(R u34 (R u1 Z1663 1) 34),Z2681,Z3854⟩,⟨Z1023,(R u34 Z1918 34),Z2948,Z3952⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4074,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1234 u84 84),(R u43 Z2224 43),Z3460⟩,⟨Z489,Z1412,(R u111 Z2462 111),Z3721⟩,⟨Z815,(R u98 Z1740 98),Z2745,Z3884⟩,⟨Z1063,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2995,Z3991⟩⟩,⟨⟨⟨Z288,Z4098,Z288,Z288⟩,Z1271,Z2267,Z3536⟩,⟨(R (R Z588 u11 11) u16 16),(R Z1446 u84 84),Z2541,Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2795,Z3911⟩,⟨(R u82 Z1108 82),Z2051,Z3117,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4040,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2109,(R u63 Z3272 63)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u94 (R u82 Z1332 82) 94),(R u62 Z2335 62),Z3595⟩,⟨(R u15 Z632 15),(R (R u94 Z1552 94) u126 126),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z961,Z1877,(R Z2911 u128 128),Z3936⟩⟩,⟨⟨⟨Z146,Z4059,Z146,Z146⟩,Z1211,(R u98 Z2154 98),Z3343⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1395,(R Z2378 u126 126),Z3665⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 (R u65 Z1689 65) 98),(R Z2697 u84 84),Z3863⟩,⟨Z1037,(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1242,(R u43 Z2229 43),Z3465⟩,⟨Z504,Z1423,(R u111 Z2470 111),Z3735⟩,⟨Z819,(R u43 (R u39 Z1751 39) 43),(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z1070,Z2011,(R Z3017 u126 126),Z3999⟩⟩,⟨⟨⟨Z300,Z4125,Z300,Z300⟩,Z1280,Z2276,Z3542⟩,⟨Z609,(R (R (R Z1470 u30 30) u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1814 34),Z2859,Z3915⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2055,(R (R Z3122 u123 123) u128 128),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1151 u31 31) u55 55),Z2064,(R u62 (R (R Z3199 u30 30) u61 61) 62)⟩,⟨⟨(R u15 Z314 15),Z4130,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1288,(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z615,Z1490,Z2594,Z3794⟩,⟨(R u82 Z914 82),(R u98 Z1837 98),(R Z2882 u55 55),Z3922⟩⟩,⟨⟨⟨(R Z113 u11 11),Z4045,(R Z113 u11 11),(R Z113 u11 11)⟩,Z1187,(R u34 Z2122 34),Z3319⟩,⟨⟨Z392,Z4148,Z392,Z392⟩,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2342,Z3616⟩,⟨Z643,(R (R Z1631 u16 16) u31 31),Z2664,Z3835⟩,⟨(R Z966 u84 84),(R Z1901 u103 103),Z2932,Z3943⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4065,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1222,Z2166,Z3417⟩,⟨(R u65 Z447 65),Z1401,(R u111 (R (R (R Z2430 u79 79) u103 103) u107 107) 111),Z3684⟩,⟨Z719,(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨Z1046,(R u98 Z1949 98),Z2969,Z3982⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4089,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1259,Z2235,Z3495⟩,⟨Z546,Z1432,Z2511,Z3758⟩,⟨(R Z825 u79 79),(R u43 Z1766 43),(R u62 Z2761 62),Z3902⟩,⟨(R u18 Z1077 18),(R u39 Z2017 39),(R Z3092 u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,(R u43 Z2076 43),(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4135,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u18 Z1308 18),(R u111 Z2313 111),Z3577⟩,⟨(R u15 Z619 15),(R u94 Z1529 94),(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨Z926,Z1852,Z2898,Z3927⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4050,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,(R u34 Z2134 34),Z3327⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,Z1375,(R u62 Z2348 62),Z3620⟩,⟨Z653,Z1649,Z2673,Z3842⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2938 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4071,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1229 u84 84),(R (R (R u43 (R Z2195 u11 11) 43) u47 47) u59 59),Z3451⟩,⟨(R Z484 u2 2),Z1406,(R (R Z2458 u16 16) u47 47),Z3716⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1736 98),Z2732,Z3881⟩,⟨Z1053,(R u39 Z1962 39),(R u62 Z2978 62),Z3987⟩⟩,⟨⟨⟨Z276,Z4095,Z276,Z276⟩,Z1265,Z2262,Z3521⟩,⟨(R (R Z564 u79 79) u107 107),(R Z1441 u84 84),Z2537,Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2782,Z3908⟩,⟨(R u18 Z1095 18),Z2025,Z3111,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4034,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1176 u95 95),Z2089,(R u63 Z3269 63)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4139,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u82 Z1323 82),Z2329,Z3591⟩,⟨Z628,(R u94 Z1540 94),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z937,(R u39 Z1867 39),(R (R Z2907 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1202,(R u98 Z2148 98),Z3337⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R (R Z1392 u95 95) u123 123),Z2364,Z3639⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1666 1) 34),Z2690,Z3858⟩,⟨Z1025,(R u34 Z1922 34),Z2958,Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4075,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,(R u43 Z2226 43),Z3462⟩,⟨Z497,Z1413,(R u111 Z2463 111),Z3722⟩,⟨Z816,(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨Z1064,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3001,Z3992⟩⟩,⟨⟨⟨Z293,Z4099,Z293,Z293⟩,Z1273,Z2268,Z3538⟩,⟨(R (R Z590 u11 11) u16 16),Z1447,(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),(R Z2800 u126 126),Z3912⟩,⟨(R u82 Z1109 82),Z2052,(R (R Z3118 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R (R Z1181 u95 95) u119 119),(R Z2112 u107 107),(R u63 Z3273 63)⟩,⟨⟨(R Z378 u16 16),Z4144,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1334 82),(R u62 Z2337 62),Z3596⟩,⟨(R u15 Z633 15),Z1606,Z2647,Z3830⟩,⟨Z962,Z1886,Z2912,Z3937⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4060,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1212,(R u98 Z2157 98),Z3349⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1397,(R Z2379 u126 126),Z3670⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 (R u65 Z1692 65) 98),(R Z2699 u84 84),Z3864⟩,⟨Z1038,(R u98 Z1937 98),(R Z2962 u123 123),Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4084,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1247,(R u43 Z2230 43),Z3467⟩,⟨(R Z506 u66 66),Z1424,Z2479,Z3738⟩,⟨Z820,(R u39 Z1752 39),(R Z2751 u125 125),Z3898⟩,⟨Z1072,(R u39 Z2013 39),Z3071,Z4000⟩⟩,⟨⟨⟨Z306,Z4126,Z306,Z306⟩,Z1282,Z2283,Z3543⟩,⟨Z611,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2871,Z3916⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2056,(R Z3123 u128 128),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4026,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u43 Z2065 43),(R u62 (R (R Z3200 u30 30) u61 61) 62)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4131,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R u18 Z1290 18),(R (R Z2302 u47 47) u61 61),Z3572⟩,⟨Z616,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u98 Z1838 98),(R Z2883 u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,(R u34 Z2125 34),Z3321⟩,⟨⟨Z398,Z4149,Z398,Z398⟩,(R (R (R Z1367 u11 11) u31 31) u59 59),(R u62 Z2343 62),Z3617⟩,⟨Z650,(R u94 Z1643 94),Z2665,Z3837⟩,⟨(R Z967 u84 84),Z1905,(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4066,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1223,(R u43 Z2172 43),Z3437⟩,⟨(R u65 Z449 65),Z1402,Z2435,Z3686⟩,⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨Z1048,(R u98 Z1950 98),(R u62 Z2971 62),Z3984⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1260,Z2240,Z3496⟩,⟨(R (R Z560 u79 79) u107 107),Z1433,Z2512,Z3759⟩,⟨(R Z827 u79 79),(R (R Z1793 u103 103) u107 107),(R u62 Z2762 62),Z3903⟩,⟨(R u18 Z1083 18),(R u39 Z2019 39),(R Z3093 u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1158,(R u43 Z2077 43),(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z329,Z4136,Z329,Z329⟩,(R u82 Z1316 82),(R u111 Z2315 111),Z3578⟩,⟨(R u15 Z620 15),(R u94 Z1532 94),Z2624,Z3806⟩,⟨Z934,(R u39 Z1854 39),Z2901,Z3930⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4051,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u34 Z2135 34),Z3328⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,Z1381,(R u62 Z2349 62),Z3632⟩,⟨Z654,(R (R Z1657 u95 95) u128 128),Z2678,Z3848⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2946,Z3948⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4072,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1230 u84 84),(R (R (R u43 (R Z2196 u11 11) 43) u47 47) u59 59),Z3452⟩,⟨Z486,Z1407,(R (R Z2459 u16 16) u47 47),Z3718⟩,⟨(R (R (R u15 (R Z750 u11 11) 15) u31 31) u47 47),(R u98 Z1737 98),Z2733,Z3882⟩,⟨Z1058,(R u39 Z1965 39),Z2989,Z3988⟩⟩,⟨⟨⟨Z277,Z4096,Z277,Z277⟩,Z1267,Z2265,Z3524⟩,⟨Z565,(R Z1442 u84 84),Z2538,Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2783,Z3909⟩,⟨(R u82 Z1103 82),Z2028,Z3112,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1177 u95 95) u119 119),Z2096,(R u63 Z3270 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4141,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u94 (R u82 Z1325 82) 94),(R u62 Z2332 62),Z3593⟩,⟨(R u15 Z630 15),(R (R u94 Z1548 94) u126 126),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z940,(R u39 Z1868 39),(R (R Z2909 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1205,(R u98 Z2151 98),Z3339⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1393 u95 95) u123 123),Z2368,Z3641⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1668 1) 34),Z2694,Z3860⟩,⟨Z1027,(R u34 Z1924 34),(R (R Z2959 u123 123) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1236,(R u43 Z2227 43),Z3463⟩,⟨Z498,Z1418,(R u111 Z2466 111),Z3724⟩,⟨Z817,(R u98 (R Z1745 u66 66) 98),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z1065,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3007,Z3997⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4100,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1274,Z2269,Z3539⟩,⟨Z597,Z1464,(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),(R Z2804 u126 126),Z3913⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2053,(R (R Z3119 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R Z2116 u107 107),(R u63 Z3274 63)⟩,⟨⟨Z384,Z4145,Z384,Z384⟩,Z1341,Z2338,Z3613⟩,⟨(R u15 Z634 15),(R (R Z1628 u30 30) u31 31),Z2652,Z3831⟩,⟨Z963,Z1888,Z2920,Z3938⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4061,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1216,(R u98 Z2160 98),Z3352⟩,⟨(R u65 Z441 65),Z1398,(R Z2380 u126 126),Z3680⟩,⟨(R u94 Z703 94),(R u98 (R u65 Z1694 65) 98),Z2700,Z3866⟩,⟨Z1039,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4085,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1248,(R u43 Z2231 43),Z3488⟩,⟨(R Z509 u66 66),Z1426,(R Z2487 u128 128),Z3739⟩,⟨Z821,(R u43 (R u39 Z1763 39) 43),(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨Z1074,(R u39 Z2014 39),Z3085,Z4002⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4127,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1283,Z2294,Z3546⟩,⟨Z612,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3791⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2875,Z3918⟩,⟨(R u82 Z1121 82),Z2057,(R u62 Z3188 62),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4027,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R u43 Z2067 43),(R u62 (R (R Z3201 u30 30) u61 61) 62)⟩,⟨⟨(R u15 Z317 15),Z4133,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u18 Z1302 18),(R u111 Z2303 111),Z3574⟩,⟨Z617,(R u94 Z1527 94),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z917,(R u98 Z1839 98),(R Z2884 u55 55),Z3924⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4047,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1190,(R u34 Z2128 34),Z3323⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1369,Z2344,Z3618⟩,⟨Z651,(R u94 Z1644 94),Z2670,Z3840⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2934 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4069,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1224,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3445⟩,⟨(R u65 Z450 65),Z1403,Z2446,Z3688⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61),Z3878⟩,⟨Z1051,Z1955,(R u62 Z2972 62),Z3985⟩⟩,⟨⟨⟨Z244,Z4092,Z244,Z244⟩,Z1262,Z2242,Z3505⟩,⟨(R (R Z561 u79 79) u107 107),Z1436,Z2513,Z3760⟩,⟨Z830,(R (R Z1794 u103 103) u107 107),(R u62 Z2767 62),Z3904⟩,⟨(R u18 Z1088 18),(R u39 Z2020 39),(R Z3094 u59 59),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4031,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,(R u43 Z2080 43),(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨Z332,Z4137,Z332,Z332⟩,(R u94 (R u82 Z1319 82) 94),(R u111 Z2317 111),Z3579⟩,⟨(R u15 Z621 15),(R u94 Z1534 94),Z2630,Z3808⟩,⟨Z935,(R u39 Z1855 39),Z2904,Z3931⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4052,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,(R u34 Z2137 34),Z3333⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,(R (R Z1389 u95 95) u123 123),Z2356,Z3633⟩,⟨Z663,Z1659,Z2679,Z3849⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2947,Z3951⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1231 u84 84),Z2223,Z3456⟩,⟨Z488,Z1411,(R (R Z2460 u16 16) u47 47),Z3719⟩,⟨Z814,(R u98 Z1739 98),Z2736,Z3883⟩,⟨Z1059,(R u39 Z1971 39),Z2994,Z3990⟩⟩,⟨⟨⟨Z287,Z4097,Z287,Z287⟩,Z1268,Z2266,Z3525⟩,⟨(R (R Z587 u11 11) u16 16),(R Z1444 u84 84),Z2539,Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2789,Z3910⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2031,Z3113,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1179 u95 95) u119 119),Z2100,(R u63 Z3271 63)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4142,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u82 Z1329 82),Z2333,Z3594⟩,⟨(R u15 Z631 15),(R (R u94 Z1551 94) u126 126),(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨Z960,Z1872,(R (R Z2910 u119 119) u128 128),Z3935⟩⟩,⟨⟨⟨Z139,Z4058,Z139,Z139⟩,Z1210,(R u98 Z2152 98),Z3341⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,Z2370,Z3661⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R Z2696 u84 84),Z3861⟩,⟨Z1032,(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4077,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1239,(R u43 Z2228 43),Z3464⟩,⟨Z501,Z1421,(R u111 Z2468 111),Z3733⟩,⟨Z818,Z1746,(R Z2749 u119 119),Z3895⟩,⟨Z1069,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3016 u126 126),Z3998⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1277,(R Z2271 u107 107),Z3540⟩,⟨Z598,(R (R (R Z1469 u30 30) u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),(R Z2805 u126 126),Z3914⟩,⟨(R u82 Z1115 82),Z2054,(R (R Z3120 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4043,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1184,Z2117,Z3317⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,(R (R Z1363 u31 31) u59 59),(R u62 Z2339 62),Z3614⟩,⟨Z637,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2653,Z3832⟩,⟨(R Z964 u84 84),Z1898,Z2921,Z3941⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z1217,(R u98 Z2161 98),Z3359⟩,⟨(R u65 Z443 65),Z1399,(R Z2381 u126 126),Z3682⟩,⟨(R u94 Z713 94),(R u98 (R u65 Z1695 65) 98),Z2706,Z3868⟩,⟨Z1043,(R u98 Z1943 98),Z2965,Z3959⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1251,(R u43 Z2232 43),Z3489⟩,⟨(R Z510 u66 66),Z1427,Z2488,Z3741⟩,⟨Z822,(R u43 (R u39 Z1764 39) 43),Z2753,Z3900⟩,⟨Z1075,(R u39 Z2015 39),Z3087,Z4003⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4128,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1285,(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨Z613,(R u94 Z1478 94),(R u98 (R u82 Z2586 82) 98),Z3792⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2880 u55 55),Z3920⟩,⟨Z1129,(R Z2059 u103 103),(R u62 Z3194 62),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
