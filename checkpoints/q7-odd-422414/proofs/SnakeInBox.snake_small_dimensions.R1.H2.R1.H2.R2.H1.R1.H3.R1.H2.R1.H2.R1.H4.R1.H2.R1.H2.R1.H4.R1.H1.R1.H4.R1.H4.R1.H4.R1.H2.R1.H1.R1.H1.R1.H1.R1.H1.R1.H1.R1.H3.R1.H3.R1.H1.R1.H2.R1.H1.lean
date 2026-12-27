import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 1630351) (lf 139104664527069)) (node (lf 1140973579) (lf 132503030849705) (lf 6241804363) (lf 3309933)) (node (lf 100065759912082) (lf 100617260679318) (lf 62129454243913) (lf 136349911810076)) (node (lf 1335331) (lf 614467) (lf 16175169768) (lf 12483035194))) (node (node (lf 2617434119) (lf 3288703019) (lf 7718199315) (lf 3244303)) (node (lf 79724190736521) (lf 8855301943827363070096) (lf 53332555767837) (lf 102264245534736)) (node (lf 972865490711117960) (lf 35737953443865) (lf 132506789159081) (lf 1335392)) (node (lf 1482925) (lf 1876181) (lf 134156727763122) (lf 128655746220096))) (node (node (lf 110511187435657) (lf 26941189349391) (lf 14564368533) (lf 3309875)) (node (lf 10403094675) (lf 102816619585683) (lf 106994141352965631956762658) (lf 10939990040)) (node (lf 102264984453258) (lf 102816283967642) (lf 129758144512170) (lf 102266258800686)) (node (lf 127005338443943) (lf 860233) (lf 139104664576213) (lf 16241279043))) (node (node (lf 11476787339) (lf 1450033) (lf 53332287348809) (lf 3211591)) (node (lf 1237015) (lf 4094074901) (lf 57731273482279) (lf 138548666662936)) (node (lf 990878240020267148) (lf 68723839311901) (lf 139104127639725) (lf 12214362166)) (node (lf 7046832169) (lf 1679437) (lf 66528238960696) (lf 1876064)))) (node (node (node (node (lf 1597575) (lf 136354877866086) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 7583932433) (lf 16980476124)) (node (lf 3154239495) (lf 106114751766673) (lf 6174687258) (lf 3277173)) (node (lf 396347555212083220) (lf 100617260679318) (lf 57731273269289) (lf 12214255651)) (node (lf 811043) (lf 1663171) (lf 1990771) (lf 128655343566906))) (node (node (lf 10134560903) (lf 3288702989) (lf 5973385299) (lf 3227941)) (node (lf 720655664502898824) (lf 32439284424723) (lf 68725718556701) (lf 9664380944)) (node (lf 32437539397651) (lf 94300641405253634983526424) (lf 9150666052578913616040) (lf 15436374118)) (node (lf 1368103) (lf 56630687883271) (lf 68727597867123) (lf 138551351017536))) (node (node (lf 1138699) (lf 26391433527334) (lf 48934106587207) (lf 3309881)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 8929260084949279064226) (lf 105563317338136)) (node (lf 414364153013288972) (lf 102816283967642) (lf 68727060930667) (lf 11677646894)) (node (lf 127005875364007) (lf 15638143177) (lf 136905641074869) (lf 16912449603))) (node (node (lf 13624500363) (lf 62126769446959) (lf 48934106505241) (lf 3178833)) (node (lf 5838675991) (lf 16443154581) (lf 57181517430822) (lf 100066027552796)) (node (lf 213014) (lf 1581121) (lf 132507057627309) (lf 12214640694)) (node (lf 15637749927) (lf 893005) (lf 136905574121688) (lf 16241279072)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 1513271052548505616) (lf 3195139)) (node (lf 96216999387271) (lf 132504104607913) (lf 6510321749) (lf 3187075)) (node (lf 119307817394327) (lf 35737953558569) (lf 108807751488355205353373736) (lf 12885426211)) (node (lf 1859747) (lf 1646787) (lf 63779392733234) (lf 138550948364346))) (node (node (lf 11208417415) (lf 11611234445) (lf 5973385237) (lf 3162407)) (node (lf 792721505079361672) (lf 92484965266054652776169490) (lf 121510263619740) (lf 126453501706256)) (node (lf 3959644171) (lf 33539064487963) (lf 59380809351210) (lf 16107462768)) (node (lf 30239724199943) (lf 13490512007) (lf 68727597867093) (lf 1597536))) (node (node (lf 5033287691) (lf 97318524510375) (lf 48384350765126) (lf 3326269)) (node (lf 14161436819) (lf 8929061901273685835922) (lf 893029) (lf 10201333784)) (node (lf 86322065875085) (lf 35738222026781) (lf 68727060930605) (lf 126455514972206)) (node (lf 8486285992611741450374) (lf 1663051) (lf 9298262528114529304756) (lf 1876054))) (node (node (lf 112709673787531) (lf 35737416572945) (lf 66526963769417) (lf 3162467)) (node (lf 5838659603) (lf 31339772796951) (lf 128108608413863) (lf 13087506460)) (node (lf 88521223381137) (lf 4362567728) (lf 9298240007367613317292) (lf 131953610063926)) (node (lf 1044931881915957384) (lf 15906480331) (lf 136905574121688) (lf 15704342629)))) (node (node (node (node (lf 1006706695) (lf 138554572243056) (lf 1006706695) (lf 1006706695)) (lf 6862972516324592599178) (lf 7718215763) (lf 3293443)) (node (lf 11745222791) (lf 8855301943827497320616) (lf 8389369941) (lf 9663963152)) (node (lf 720660063086346376) (lf 66524279136297) (lf 136904835915977) (lf 1597603)) (node (lf 1482915) (lf 1745097) (lf 134706483716275) (lf 12885688384))) (node (node (lf 9740205152083657170950) (lf 15906218125) (lf 16443416787) (lf 3162411)) (node (lf 5570224147) (lf 100617462112403) (lf 6510313560) (lf 136349106503696)) (node (lf 3959644171) (lf 32989308665882) (lf 130307900334251) (lf 16644333688)) (node (lf 88858040197222780681601030) (lf 598087) (lf 112434676557187076642734132) (lf 15704342595))) (node (node (lf 10403029131) (lf 96768768688294) (lf 1777753) (lf 3227973)) (node (lf 99516339658901) (lf 7852171315) (lf 1941733) (lf 128653061865496)) (node (lf 720662262378037388) (lf 68723570860061) (lf 139104396091627) (lf 136351119769646)) (node (lf 3825541159) (lf 15772262603) (lf 66528306077753) (lf 16241279062))) (node (node (lf 112711552966797) (lf 97318524526737) (lf 136903762026649) (lf 3309929)) (node (lf 84023517546404981246148614) (lf 30790016974870) (lf 127558852591782) (lf 126454307012636)) (node (lf 88521156264080) (lf 12953452704) (lf 7584194609) (lf 105565599039546)) (node (lf 32438747488267) (lf 15906480269) (lf 68727262249052) (lf 16241279077))))) (node (node (node (node (node (lf 1138823) (lf 16913309820) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 13557612686) (lf 139104597410012)) (node (lf 1140973575) (lf 106114751783057) (lf 6241804315) (lf 3342701)) (node (lf 100065759912070) (lf 12282380454) (lf 62129454243881) (lf 138548935098396)) (node (lf 319523) (lf 680003) (lf 132506990739632) (lf 12483076154))) (node (node (lf 4764917767) (lf 4094009387) (lf 116562394103954) (lf 3293463)) (node (lf 88520417992841) (lf 1466419) (lf 68725987057741) (lf 105562780467216)) (node (lf 1269787) (lf 66524816023593) (lf 136904835670185) (lf 1335397)) (node (lf 1876141) (lf 1026937276964864194) (lf 1099011914909499570) (lf 131954281152576))) (node (node (lf 110512261243017) (lf 26941189316623) (lf 16443482325) (lf 3178809)) (node (lf 12013707411) (lf 133603213631667) (lf 106994141370980030466244642) (lf 95667712540696)) (node (lf 1286173) (lf 12550815914) (lf 129758144315562) (lf 105564793733166)) (node (lf 100616656707719) (lf 598025) (lf 139104664576181) (lf 16241942642))) (node (node (lf 13624270987) (lf 35737416622125) (lf 66526963769431) (lf 3342663)) (node (lf 1677910035) (lf 7852236853) (lf 56631493189671) (lf 10469269532)) (node (lf 990879889489035404) (lf 95507501207548606221221916) (lf 130307900154029) (lf 13087719478)) (node (lf 7046897705) (lf 630859) (lf 66528238829624) (lf 15435874400)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 7584096329) (lf 139104597410012)) (node (lf 9961448974183116652550) (lf 132504104607917) (lf 6174621722) (lf 3309941)) (node (lf 396347555212083208) (lf 35737953558581) (lf 66528037642313) (lf 12215148598)) (node (lf 1368227) (lf 1728707) (lf 64329148555315) (lf 131953878499386))) (node (node (lf 11208302727) (lf 7315267629) (lf 6241820755) (lf 3260709)) (node (lf 792713258540826760) (lf 63225878470707) (lf 139103053717661) (lf 9664462864)) (node (lf 3959660571) (lf 94300641436780481642561560) (lf 1925227) (lf 15704342563)) (node (lf 30239724216359) (lf 12027664485213765386246) (lf 66528306159701) (lf 704579))) (node (node (lf 1812045835) (lf 26391433527310) (lf 48934106587159) (lf 3178813)) (node (lf 14161207443) (lf 8929061901273753084066) (lf 8929278099347788546210) (lf 10201096216)) (node (lf 88521223397525) (lf 102816283967642) (lf 62129722712109) (lf 11677728814)) (node (lf 127005338427527) (lf 14564270217) (lf 139104664330421) (lf 16913031292))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 66526426882073) (lf 3244369)) (node (lf 47830433718279) (lf 134152566751380) (lf 56631426072614) (lf 102265050841116)) (node (lf 213006) (lf 35738222010417) (lf 139104127393965) (lf 15369420854)) (node (lf 11879653513) (lf 630797) (lf 16712106216) (lf 16643981408)))) (node (node (node (node (lf 1597587) (lf 138554169589866) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 1728595) (lf 3227907)) (node (lf 9731956871) (lf 132503030800529) (lf 6510321741) (lf 3219847)) (node (lf 119307280507017) (lf 35737953558553) (lf 136905372803303) (lf 12886237248)) (node (lf 10773348927599370633250) (lf 1679555) (lf 63779392602162) (lf 12885450816))) (node (node (lf 13355901063) (lf 15906218155) (lf 7852499029) (lf 3211559)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 138553297895580) (lf 128652524994576)) (node (lf 221195) (lf 33539064422427) (lf 59380809154602) (lf 16241279011)) (node (lf 56628540203047) (lf 15503777927) (lf 68727597867061) (lf 1597541))) (node (node (lf 2885902347) (lf 97318524510351) (lf 48384350765078) (lf 3350935)) (node (lf 86321931657363) (lf 1482805) (lf 958565) (lf 10201374744)) (node (lf 121506572230805) (lf 68723839311931) (lf 110016382146554406048989228) (lf 128654538260526)) (node (lf 8486322021408760414342) (lf 7181279307) (lf 9298276040562678857908) (lf 15435874390))) (node (node (lf 112710479093899) (lf 62126769446953) (lf 53332287234073) (lf 3309923)) (node (lf 3691175943) (lf 31339772698647) (lf 127008828350631) (lf 10469687324)) (node (lf 106113677893785) (lf 4362534960) (lf 1974385) (lf 133053121708086)) (node (lf 1400875) (lf 13758980237) (lf 2072701) (lf 15705350250)))) (node (node (node (node (lf 1543626759) (lf 136355683172466) (lf 1543626759) (lf 1543626759)) (lf 8633859947400709554314) (lf 7718232147) (lf 3326211)) (node (lf 783705509597364358) (lf 8855234388183685070992) (lf 8389369933) (lf 10939924496)) (node (lf 972865490711134356) (lf 66524279136281) (lf 136904835915945) (lf 704547)) (node (lf 1417385) (lf 1876169) (lf 134706483585203) (lf 12885729344))) (node (node (lf 84122371432583) (lf 1062946280693907596) (lf 14295916693) (lf 3244331)) (node (lf 3422773267) (lf 133602945179827) (lf 1859683) (lf 138548129792016)) (node (lf 102814874558611) (lf 32989308600346) (lf 130307900137643) (lf 16912449571)) (node (lf 88859811120682653817520134) (lf 5973286983) (lf 139104933028083) (lf 15705071722))) (node (node (lf 11476770955) (lf 96768768688270) (lf 53332287348821) (lf 3293509)) (node (lf 117108525703317) (lf 4094107701) (lf 2007269) (lf 131951596797976)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 132507057873101) (lf 138550143057966)) (node (lf 7046766631) (lf 13758980235) (lf 66528305946681) (lf 16643981398))) (node (node (lf 918828891648401546) (lf 132503030849709) (lf 136903761928345) (lf 3342697)) (node (lf 100615582834835) (lf 30790016876566) (lf 127008761233574) (lf 128653330300956)) (node (lf 105563922071704) (lf 12953452704) (lf 7584161841) (lf 12482797626)) (node (lf 58827831894059) (lf 1062970472097464460) (lf 68727262249020) (lf 16242221170))))) (node (node (node (node (node (lf 1204359) (lf 128658296356966) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 7584096333) (lf 16980541676)) (node (lf 3154255887) (lf 132504104607919) (lf 5570650139) (lf 3285391)) (node (lf 100065692762246) (lf 12282380438) (lf 66527500755017) (lf 11677319203)) (node (lf 352291) (lf 811075) (lf 16175169712) (lf 15369453626))) (node (node (lf 4765048839) (lf 7315234859) (lf 133055068520594) (lf 3178789)) (node (lf 97317584773263) (lf 32439284441139) (lf 53332555702301) (lf 9664225296)) (node (lf 3959660571) (lf 66524816023577) (lf 8855486620552901755048) (lf 1876131)) (node (lf 1876149) (lf 1630279) (lf 133605831098546) (lf 133053792796736))) (node (node (lf 900812294115631238) (lf 25841409253391) (lf 14832803989) (lf 3211577)) (node (lf 14161191059) (lf 133602945163411) (lf 133606435250403) (lf 100065759117336)) (node (lf 51131384569883) (lf 12550815898) (lf 129207784521898) (lf 11677491246)) (node (lf 127005875314855) (lf 14564270279) (lf 139104933028053) (lf 16643981379))) (node (node (lf 11476885643) (lf 35737416622121) (lf 53332287348761) (lf 3162443)) (node (lf 30238247673875) (lf 12148170901) (lf 57181517660230) (lf 10940022812)) (node (lf 1812127759) (lf 95509714816837451367415836) (lf 139104396091597) (lf 12214517814)) (node (lf 11879653543) (lf 7315497035) (lf 66527433523256) (lf 15704342624)))) (node (node (node (node (lf 1335435) (lf 131957099724906) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 6510157841) (lf 3162371)) (node (lf 96216999387275) (lf 132503030833297) (lf 5503533082) (lf 3342709)) (node (lf 88520954929301) (lf 31339772813337) (lf 66528037642281) (lf 12482723875)) (node (lf 1400995) (lf 1859779) (lf 64329148424243) (lf 133053390143546))) (node (node (lf 10134610055) (lf 7315365933) (lf 7852433491) (lf 3309861)) (node (lf 792721505079378060) (lf 63225610002451) (lf 139103053652125) (lf 9664503824)) (node (lf 3959644179) (lf 1531963) (lf 59930565173323) (lf 15704809578)) (node (lf 56628003282983) (lf 12027736542807803314182) (lf 66528306159669) (lf 1597526))) (node (node (lf 1812062219) (lf 26391433494542) (lf 48934106488855) (lf 3277117)) (node (lf 12013756563) (lf 8929043885775664726162) (lf 827491) (lf 13087473688)) (node (lf 88521223397517) (lf 35738222026805) (lf 68726792478797) (lf 11677769774)) (node (lf 127005875298439) (lf 15638012041) (lf 9298276040563618513076) (lf 786518))) (node (node (lf 86321394720907) (lf 35737416605713) (lf 66526963769429) (lf 3211609)) (node (lf 47832447000599) (lf 1499191) (lf 128108608643271) (lf 105563585773596)) (node (lf 180238) (lf 35738154893360) (lf 8855504637150434525356) (lf 126456051843126)) (node (lf 15637815465) (lf 7315628109) (lf 16712106200) (lf 16912449632)))) (node (node (node (node (lf 873787397950750854) (lf 133057014022256) (lf 873787397950750854) (lf 873787397950750854)) (lf 129204361715851) (lf 5839167571) (lf 3260675)) (node (lf 11745239183) (lf 132504104607889) (lf 8389402717) (lf 83572547584016)) (node (lf 119307817394325) (lf 66524816023607) (lf 132506789404873) (lf 1597475)) (node (lf 1384611) (lf 1745091) (lf 63228495937586) (lf 13087801408))) (node (node (lf 13356032135) (lf 11879686285) (lf 14564368595) (lf 3309863)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 138553297830044) (lf 131951059927056)) (node (lf 483355) (lf 32439015923739) (lf 58830449360938) (lf 16241680498)) (node (lf 56628003266567) (lf 1035937878814244998) (lf 112434528969722038816768052) (lf 1876163))) (node (node (lf 5033385995) (lf 97318524477583) (lf 48384350666774) (lf 3178821)) (node (lf 99516071190675) (lf 3825639475) (lf 1876195) (lf 15369175064)) (node (lf 121506572230797) (lf 68723570860085) (lf 110016824868412175078228012) (lf 131953073193006)) (node (lf 1384489) (lf 7181262859) (lf 2039929) (lf 15704342614))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 66526963769369) (lf 3342691)) (node (lf 5838659591) (lf 30239992635415) (lf 127558852821190) (lf 10469769244)) (node (lf 106113677893777) (lf 1581232) (lf 7584194665) (lf 136351656640566)) (node (lf 32438747504683) (lf 15906611405) (lf 68727329366109) (lf 16107044965)))) (node (node (node (node (lf 2617368583) (lf 138554706460786) (lf 2617368583) (lf 2617368583)) (lf 8633913990596238000266) (lf 5839151123) (lf 3350935)) (node (lf 1187857) (lf 8855301943827497320592) (lf 8389369885) (lf 95667175669776)) (node (lf 972861642219094152) (lf 35737953542169) (lf 136905372803273) (lf 1335382)) (node (lf 1482921) (lf 1745101) (lf 134156727894226) (lf 15369502784))) (node (node (lf 92919001325703) (lf 1433647) (lf 14832836821) (lf 3162419)) (node (lf 5570256915) (lf 102816485367955) (lf 63229100089443) (lf 85772107743256)) (node (lf 102814874558603) (lf 32438948806682) (lf 129207851638955) (lf 16912769148)) (node (lf 100617059377319) (lf 7047028807) (lf 136905641320661) (lf 16107044931))) (node (node (lf 13624254603) (lf 96768768655502) (lf 66526426882133) (lf 3342661)) (node (lf 954862087250813074) (lf 3825639445) (lf 1892455) (lf 133051108442136)) (node (lf 990879889489084564) (lf 68723839311925) (lf 132507057873069) (lf 102266795671606)) (node (lf 3825606697) (lf 15772246155) (lf 66527500640313) (lf 16912449622))) (node (node (lf 918828892453707914) (lf 106114751783081) (lf 136354006204616) (lf 3178861)) (node (lf 100615582834823) (lf 30239925518358) (lf 1908841) (lf 131951865233436)) (node (lf 105563922071696) (lf 1597507) (lf 62129655578672) (lf 13087752250)) (node (lf 58827831861259) (lf 1663175) (lf 68727262117948) (lf 16643981413))))) (node (node (node (node (node (lf 1335431) (lf 131956831289446) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 6510190609) (lf 16980541660)) (node (lf 3154239499) (lf 132503030849681) (lf 6174687306) (lf 3228021)) (node (lf 1253401) (lf 12282282134) (lf 66527500754985) (lf 11678277678)) (node (lf 417827) (lf 1630403) (lf 16175136944) (lf 126456320278586))) (node (node (lf 9597689991) (lf 4094042157) (lf 1744981) (lf 3195173)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 68725987057693) (lf 13087408144)) (node (lf 237595) (lf 94298575369917379513745432) (lf 9150634525732254580904) (lf 15435874339)) (node (lf 1026919682631073954) (lf 56630687899719) (lf 2007157) (lf 136352327729216))) (node (node (lf 900812294652502150) (lf 216198623455920142) (lf 16443416725) (lf 3277113)) (node (lf 10403111059) (lf 133603213598867) (lf 8634112179769926238370) (lf 102264782405656)) (node (lf 414364153013288980) (lf 12550750362) (lf 1941613) (lf 13087653934)) (node (lf 100617059360903) (lf 15638012103) (lf 139104933028021) (lf 16644595832))) (node (node (lf 13624369291) (lf 35737416622097) (lf 66526426882121) (lf 3342667)) (node (lf 3691192343) (lf 16443154611) (lf 57181517660198) (lf 95667980976156)) (node (lf 1745010702) (lf 95509714830349899516968988) (lf 139104396091565) (lf 12214599734)) (node (lf 11342766217) (lf 761933) (lf 136905641238745) (lf 16107044960)))) (node (node (node (node (lf 1597579) (lf 133056611369066) (lf 1597579) (lf 1597579)) (lf 129204227498123) (lf 7584096273) (lf 3187075)) (node (lf 9731956875) (lf 106114751733905) (lf 1810525) (lf 3252619)) (node (lf 119307280507029) (lf 66524279136309) (lf 108807751456828358694338600) (lf 12483584058)) (node (lf 1466531) (lf 11953940565911115726914) (lf 63779392733266) (lf 136351925076026))) (node (node (lf 11208351879) (lf 11879686315) (lf 7852466261) (lf 3326245)) (node (lf 792721505079378056) (lf 63225878437907) (lf 138553297895628) (lf 15369109520)) (node (lf 221203) (lf 33539064487979) (lf 59380809351242) (lf 16107044899)) (node (lf 56628540153895) (lf 15503794375) (lf 68727329415221) (lf 786499))) (node (node (lf 2885804043) (lf 25841342136334) (lf 47834326425623) (lf 3309885)) (node (lf 14161240211) (lf 8929061900174174208146) (lf 860261) (lf 10201251864)) (node (lf 121506840682651) (lf 35738222026797) (lf 68727060930637) (lf 15369355310)) (node (lf 6715398561535624495238) (lf 1044953874296258696) (lf 9150688575524852891828) (lf 827478))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 53332287332377) (lf 3318163)) (node (lf 3691175955) (lf 31339772796967) (lf 128108608643239) (lf 10469531676)) (node (lf 1745010702) (lf 4362567736) (lf 9298226494919463764140) (lf 128655075131446)) (node (lf 15637749897) (lf 14832738507) (lf 16712007896) (lf 15436914790)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 63227757764691) (lf 3285391)) (node (lf 11745222795) (lf 7084346957107568115856) (lf 6510321693) (lf 85771570872336)) (node (lf 119307280490633) (lf 31339772715033) (lf 132506789404841) (lf 1335363)) (node (lf 1417379) (lf 1679561) (lf 134706483716307) (lf 12885606464))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 14832804051) (lf 3326247)) (node (lf 3422740499) (lf 102816619602099) (lf 6510321753) (lf 133050571571216)) (node (lf 3959644179) (lf 32989308665898) (lf 130307900334283) (lf 16643981347)) (node (lf 56628540137479) (lf 1646665) (lf 112434676543674628493180980) (lf 15436636262))) (node (node (lf 5033517067) (lf 96218744414351) (lf 47834259308566) (lf 3195205)) (node (lf 99516339626131) (lf 4094074931) (lf 1908965) (lf 126454038577176)) (node (lf 121506840682645) (lf 68723570860077) (lf 110016824881924623227781164) (lf 133052584837166)) (node (lf 3288670247) (lf 12175328511995280900106) (lf 66528306077785) (lf 16107044950))) (node (node (lf 112710479126669) (lf 106114751783085) (lf 103972048106303450790821912) (lf 3178857)) (node (lf 5838921751) (lf 30790016974886) (lf 127558852821158) (lf 10469810204)) (node (lf 106113677861009) (lf 1581216) (lf 62129722695729) (lf 138550679928886)) (node (lf 58827831877675) (lf 14832738445) (lf 68727329366077) (lf 16108003440)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 63227757748243) (lf 3293449)) (node (lf 216182128902242312) (lf 8855301943827497287824) (lf 68725987057749) (lf 100065222246416)) (node (lf 972865490711134344) (lf 66524816023605) (lf 136905372803241) (lf 786467)) (node (lf 1876137) (lf 1876173) (lf 134156727894194) (lf 126456722931776))) (node (node (lf 92919001391241) (lf 26941189349415) (lf 16443449557) (lf 3277107)) (node (lf 10134659219) (lf 133603213615283) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 85772310036618) (lf 102816351084699) (lf 129758144512202) (lf 100067235512366)) (node (lf 96218610196615) (lf 729161) (lf 136905641320629) (lf 16107724912))) (node (node (lf 10403045515) (lf 96218677297294) (lf 48934106603545) (lf 3162439)) (node (lf 954862087519248530) (lf 7852204085) (lf 57731273482311) (lf 136349643374616)) (node (lf 990879889489084556) (lf 68723839311917) (lf 139104127639757) (lf 105565330604086)) (node (lf 3288670217) (lf 1053954476615417994) (lf 66528238960728) (lf 827488))) (node (node (lf 1171471) (lf 97318524493969) (lf 119311240331416) (lf 3244397)) (node (lf 83573018345606) (lf 100617327796375) (lf 66528037642343) (lf 133051376877596)) (node (lf 105563922038928) (lf 581699) (lf 132507057856689) (lf 12482953274)) (node (lf 90067113590792198824411146) (lf 1663119) (lf 68726725247036) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2086355826b0e95 0x1d0a411c4d10aa9 0x1a8a412c26b04ea 0x2096412869d04d2) (w 0x209e0c1818909cd 0x1faa414c0850495 0x5a2415c7e309fe 0x20be3c7882d826a)) (q (w 0xd12418c0610135 0x4d43c048338246 0x20de27f85de906b 0x20e6403840f0d61) (w 0x64c32d866f0c59 0x5241ec38f1077 0xe3429f483f858a 0x7a429448418712))) (q (q (w 0x18a4347867e9087 0x84c12f45558aaa 0x211e0d98248908b 0x212609181f3068d) (w 0xc12425c40f0d71 0x71c183484d8586 0xd0a428c0fd109f 0x9a41b948538586)) (q (w 0x215e24b86fc90ab 0xc1242cc0f71059 0x384182485b81f6 0x217e09a816a90bb) (w 0x52430c1fb0495 0x18f2431c18f058e 0x64c15986250d22 0x18f618a82f68567)))) (q (q (q (w 0x21961e384f10a4d 0x17ea433c35306d9 0x5b2434c5b306aa 0x8cc302486b81ce) (w 0x21be2ac858090db 0x1682438c1c909ed 0x156429f48738b76 0x1eb438e801490eb)) (q (w 0x1cf43e5801490ef 0x1e54389801490f3 0x1c843d880148e27 0x1df438780148e43) (w 0xe8c39280148e1f 0x21ee15183388e4b 0x21f626c84db0c05 0x5243fc0c70209))) (q (q (w 0x1f6a385c7630e16 0x22063cb8765062a 0x1dd2441c1c90611 0x22163b3876508c6) (w 0x1faa443c1e9034d 0x22263b38799062a 0x64c32286930c4d 0xad430b863e9117)) (q (w 0x1c740d346178c56 0x19541c7471d8fa2 0x136426d8604911b 0x200c39e81a6911f) (w 0x64c30e862e8e7b 0xe3c16e883a8c3b 0x18be02f825e85bb 0xd0a41dc5bb0bd9))))) (q (q (q (q (w 0x221a448c375045e 0x17b42f784db0b7e 0x1941a148878316 0x1c8244ac3451127) (w 0x96244bc74b0422 0xa141ba48998426 0x15562aa81929137 0x150244ec5bb0b3d)) (q (w 0x144c40c489f898a 0xa1440c48a19016 0x16ec2f448a38eb6 0x1f5c28987d2914b) (w 0x22a62b28584914f 0x97a455c3870769 0xd4438148ad8392 0xd841b848af86a6))) (q (q (w 0x22ce108825e9163 0x22d61c3838d09f5 0x1ff4445c88b0651 0x8443178346916f) (w 0x1c1c3a380148c5f 0x11140a980de9173 0x12f43f241538182 0x22f617280de9177)) (q (w 0x167245fc1270de9 0x96a460c4d509b6 0x742461c0970422 0x7a42c341d18316) (w 0x6f413e825c918b 0x135c26d85ea918f 0xe6c1d0847c9193 0x3ec16083049197)))) (q (q (q (w 0x233e1e48586919b 0x23463a484630eb1 0x234e37a849d0fd9 0x1e0246ac4fd0b0d) (w 0x99c1b948d7868a 0x16c03080a691b3 0x23762a3858491b7 0x1f5a46fc5470b05)) (q (w 0x13642b748e1881e 0x2396348860c91c7 0x239e0c980010c4a 0x1612474c4fd0bc1) (w 0x110406f48eb84c2 0x23be1e5804491db 0x2180c2a30601 0xdd2306c60f0c1a))) (q (q (w 0x169c2fd460f845e 0x23ce117821c91e3 0x23d618983150dbd 0x23de3c781fb0eb1) (w 0x23e639f83150e85 0x17f247dc1b3049d 0x135426448fd8b52 0x18c2a244c98322)) (q (w 0xc541b9406380c2 0x240627f85e491ff 0x1642481c5590a81 0x110c25849058b4e) (w 0x242613a87e6920f 0x1b6a485c5a70c0d 0x2384354490d881e 0x24461558594921f)))))) (q (q (q (q (q (w 0x1aaa489c40f0d51 0x123c4854915810a 0x24660f2825a922f 0x14d248dc2ab0671) (w 0x14542c0491d897a 0x24862078814923f 0x1822491c2610b0d 0x1a4433249258886)) (q (w 0x249e2e286068ccb 0x24a63aa82670d69 0x24a2495c23d04d2 0x15242ff4929904a) (w 0x24be1518304925b 0x1bb2498c31b0f4d 0x10f41d1493386b2 0x16a42f487a6926b))) (q (q (w 0x68415049378b4e 0x16140f685269273 0x7ec3bc493b8b02 0x24fe21b83a2927b) (w 0xa7614f819b0539 0x15f214fc21504bd 0x73c27b494189c2 0x1b3436080149287)) (q (w 0x447286548d83 0xaa44734655871e 0x65400a48e5854a 0x251625d859e832b) (w 0xd2a4a3c2c30611 0x10fc30149498586 0x25360d987d29297 0x131a4a7c12b0de5)))) (q (q (q (w 0xe7425a44c789aa 0x110c2ce44b38966 0x1cfc042869e896b 0x254e303875a92a3) (w 0x5a230bc6170325 0xb0c2d2495581d2 0x256615c830492af 0x121a4adc5a90bc5)) (q (w 0xd841b7495d892a 0x15be1fa856e92bf 0x167427e85a70bbd 0xa442c1496189ea) (w 0x25962a4852e92c7 0xdda4b3c5130b0d 0x4d4245496982e6 0x107420a865492d7))) (q (q (w 0x179413088d492db 0x15ba4b7c32506e6 0x15be2c38581046e 0x5a24b8c2e70685) (w 0x12542454973824a 0x246648c825e92eb 0xf5c30d86530ccd 0xb0c2cf46678002)) (q (w 0x25e61ee854492ef 0x5a24bdc3450e81 0xed4201497d824e 0x25fe24b84b8876b) (w 0x25224c0c0f702d1 0x145c27b4949842e 0xa3c1bd4983838a 0x261e24784b8930b))))) (q (q (q (q (w 0x5b24c4c1e503a1 0x12542fc498b80fe 0x263e25384b8931b 0x12e44a9c49512a5) (w 0x17b422c843d0e96 0x26343ad49918b7a 0xc1a4c9c5a70b82 0x125425c49958386)) (q (w 0x12e42478952932f 0x151c3a588d11326 0x197632e838e92a7 0x11524c9c03b0231) (w 0x26444a9499981ee 0x264627f84e492a7 0x8624cdc21710c5 0xdea4cec2c90016))) (q (q (w 0x23e434e899f82ee 0x15f42f2840f04c2 0x3b418d82f89343 0x26961ac83389347) (w 0x17ba4d3c29106e9 0x169c2fc49a988b2 0x26b63ad859d1357 0x17b44d7c4590971)) (q (w 0x268c4d086c29363 0x26c43ac88d109fe 0x1d4439f87550e92 0x1d6c24a89ad0b32) (w 0x3d441649a18546 0x122c244805712da 0x1d2409a840b067a 0x12543a687050e8a)))) (q (q (q (w 0xa8c4d082c30e82 0x156c3aa83e10a8e 0x254c1d1855f0eb6 0x16824d0c74f0e8e) (w 0x151c24a89a11356 0x254c1d1855f0eb6 0x8624d0c74f0e8e 0x7424d6c0611336)) (q (w 0x26ce18183050062 0x1d2a4dac1350679 0x266c4ce49a19342 0x13d427b8035038a) (w 0xb9c0d385d30a36 0x13142ce85a50a8a 0xfc42af85631342 0x1d3c38389530746))) (q (q (w 0x169c2f649538e8e 0x17e422c88d11337 0x1d6c2a384950972 0x19bc345499d8abe) (w 0xb7c1c785b70cb6 0x102c2ef85e5080a 0x1d64468899709fe 0x109c21a84390bda)) (q (w 0x1d343a2899d0746 0x254c2c487470e9e 0x26763a587550ea2 0x10e44d0c4350bd9) (w 0x1d1c4ce855b0746 0x12e24dbc9530e9e 0x12544db89b991a2 0x1d2c4ce85590eb6))))))) (q (q (q (q (q (q (w 0x26de0658304933b 0x13da4ddc51b0bdd 0x167a4dec51b038a 0xe8a4dfc5bf0576) (w 0x26862af85bb1342 0x263232cc659071d 0x26843ad85470b4e 0x27063a7874712a6)) (q (w 0x8cc2a283d1090d 0x344211839d0ae2 0x131420989c10b3e 0x26843ad8495133a) (w 0x26863a7874712a6 0x1d2a4e0c0f705f1 0xecc27d49a19342 0x13d442184fa9387))) (q (q (w 0x271609a833a9087 0x104c3a488d108a1 0x268442183a512a6 0x26863a7899d098a) (w 0x271e06780d10689 0x17a24d0c9a10e95 0x12544dc49c98a26 0x10e44e4874b1397)) (q (w 0x156c3ad83a3086a 0x1d1c3a789a10ab2 0x180a4a9c99d12a6 0x7a4292499d8b76) (w 0x16fc15d85a09343 0x273e4d585ec939b 0x266427284590aea 0xe944c5840293a3)))) (q (q (q (w 0x1d443aa80f713a2 0x169c2f549d1892a 0x13f42ba85f913a7 0x275e070816c93ab) (w 0x23c00a82c50612 0x6a4201807f0126 0x275427284e7074a 0x1d54383840f0d3a)) (q (w 0x274439f84950ea2 0x12ec3a387490e96 0x1d1c1d183d90a7e 0x18124e8c9530e9e) (w 0x27443ad89d58b76 0x196c1c749d192a6 0x169c25d859c8cb7 0x276627f883709ca))) (q (q (w 0x16742d282e70ba5 0x21b404989ac93b7 0x169c201869d0b42 0x27641d28837081e) (w 0xf642a187470e0e 0x1d4446889970eb6 0x27443a587590eaa 0x254c3a787470746)) (q (w 0x13ac0ed8510935b 0x11642f641db89ca 0x27662df89b093a3 0x161428f822f034e) (w 0x12541ec85430b02 0xe8c4d689d50eb6 0x1c1c3a789530e8e 0x1d3c4a9893b0e96))))) (q (q (q (q (w 0x16f44d849ad935a 0x26c63a589ad092a 0x26744eec43d0bd9 0x16f44a989b10eb6) (w 0x20dc3aa49ad935a 0x261c30149b18ea2 0x23444cb875b13bf 0x27864a989ad0e96)) (q (w 0x26c24f1c28b034d 0x169c3a588d11276 0x26b43ac874f13c2 0x13f42c149ad92a6) (w 0x66c294894293c3 0x218c00a8219058a 0xf641d149438766 0x1c1c4a1884293cb))) (q (q (w 0x210e03487470e9e 0x178c1d9883f11f1 0x1d1c38388d112c2 0x1d642ce85a70b4a) (w 0x20fc28b89e2907f 0x210c1fe84f50b0a 0x1a43a787070b7a 0x16742d282e7113e)) (q (w 0x26b44a984c50a7e 0x1d3c3a389e50e96 0x26b44a984c50a7e 0x1c1e289858087fb) (w 0xdca41fc1270911 0x26c43ac48438626 0xc1401883029287 0x13261c684c892c3)))) (q (q (q (w 0x131a45ec0c31179 0x63c16744c78322 0x73e0c581ce859f 0x173a211c38b0845) (w 0x136c2e845cf89b6 0x132e0c884ca8ba3 0x862166c18f0599 0x63410e4219831a)) (q (w 0x86e0c6821a843b 0x74a212c38b0849 0x63c16841d38316 0x219626b886485a3) (w 0xb2a2e6c4db0b99 0x63c16442cb831e 0x174e26d85d28593 0x15b21efc38907bd))) (q (q (w 0x135c292456d89b2 0x14a626b85288a4b 0x149a2b8c4d90ae1 0xda4494452789ae) (w 0x23ce0c688f29253 0x16da100c1850401 0xe041eb45b789a6 0x80e0c2820287af)) (q (w 0x1442287c4cf0a1d 0x134c2dc4511899e 0x16d626985b48b73 0xac215ac1870569) (w 0x60c0dc42b1830e 0x155e26885568373 0x7fa2a9c4d10aa5 0x60c0dd41ff830a)))))) (q (q (q (q (q (w 0xeb61bf83ac8377 0x13021d5c37f0755 0x62425f44c18312 0x130e0c484c2897f) (w 0xaca4cac0fd1329 0x1cdc45b42b3830e 0x199e1c08666916f 0x24b6c38312d9)) (q (w 0x186c00046198c32 0x184630880008c37 0x2309c6130001 0x18940c940018c2a) (w 0x189631381928c2b 0x64a313c6290325 0x18b40c946298c56 0xe3e32b838e8327))) (q (q (w 0x197a315c6910ce1 0x1a44318462d8d22 0x18e634886388c63 0x1892308c6930c21) (w 0x1a4c1c746258d26 0x195e3478686871f 0x189a309c68f0c25 0x1a3c32c46278d1e)) (q (w 0x634280008cb3 0x187a314c6850c51 0x19bc311461f8cde 0x186633786188c47) (w 0x18da32dc66f0cb5 0x194c32846378ca6 0x186e329861a8ca3 0x520c5c18b0029)))) (q (q (q (w 0x64400a41998332 0x6060c080148323 0x520c6c18d0029 0x65c00a418f831e) (w 0x194e38b8014832f 0x5232fc7230029 0x1cd400a466f8e52 0x1a1639880148ce3)) (q (w 0x52343c6e50029 0x1cb400a468f8e72 0x5634d80148d23 0x69a003c007034d) (w 0x440d3400d801a 0x69e38c81a68023 0x12fa260c3850981 0xe1426144bf870a))) (q (q (w 0x130626684c08987 0x130a25fc4cd097d 0xe3426344c3899a 0x132e26a84ca8d27) (w 0x64234dc1e910c9 0x1c540c04191871a 0xdf61be86528303 0x69a329c7b30cbd)) (q (w 0x1edc33741a78f6a 0x19be3e186708cbf 0x1a1a338c7bf0d09 0x1f1c34746858de2) (w 0x1a3e3dd86908d0f 0x196a00ac6a70029 0x269222ec46708ba 0x1c0c746918256))))) (q (q (q (q (w 0x4d44aa46a7801a 0x1c5607382f88dcb 0x3442cf47178636 0xefc41e47198846) (w 0x1414283883c8e47 0x1cb6032821a8e53 0x1902398c8330911 0x3a422946418c32)) (q (w 0x1ce622e81928e6b 0x12d23d9c1271301 0x10e42d244b5886e 0x8dc47147b58b3e) (w 0x186a432c5810b0e 0x26960b680f501e2 0x108a4d6c35f0c39 0x186c33a49b18196))) (q (q (w 0x9841b949e38982 0x22e24f4c58513cf 0x27ae0068011000e 0x5aa4f6c4130b41) (w 0xa8c4a249ef80fe 0x17ac2778302928b 0x15be289856e93e3 0x161c4f9c26106e1)) (q (w 0x3dc0b649f58a26 0x27e62b2860893ef 0x12224fdc2c30689 0x38422b49fd8836) (w 0x106c41f49ff874a 0x280e130837a9403 0x17f4348858d0911 0x1cc415185928b1b)))) (q (q (q (w 0x28162a3853e8e63 0x62a503c26106e9 0xa8c42e4a09805e 0x283622c87349417) (w 0x2832507c31b0bc5 0x153c41e4a0d8836 0x198c1d64a118aa2 0x48c4c04a138c36)) (q (w 0x285e2ae8582942b 0x163624e812b0b19 0x2866093849d0911 0xd124dbc0d1136d) (w 0x28760918a1b8546 0x27e24f5c74f13d5 0x123c3044a1f891e 0x12ac25683a29443))) (q (q (w 0x289630e86829447 0x1d2a4a5c43d1295 0x15242fc4a278972 0x17f411685529453) (w 0xb9c1a245538bf2 0x28b6262853e9457 0x177c2f282df0b6d 0x28c62e1859e945f)) (q (w 0x64a519c1c5060d 0xe9427a4a358646 0x28e60ba8378946f 0x5a251dc29506f5) (w 0x1a042a94a3d81c2 0xe5c2b845538cb6 0x28b42a289530466 0xf1c27b4681898a)))))))) (q (q (q (q (q (q (q (w 0xf24437495389f6 0x28fe09e8346945b 0xcc42fe4a41842e 0x1782521c5930912) (w 0xd4c1b84a458aee 0x176e2ed85fc948f 0x2844191827306d9 0x17fc2fe85b30b62)) (q (w 0x2926106857086db 0x1cc62d4841b0e61 0x29262a28a490a7d 0xc0a525c20d068d) (w 0x242c2f14a4d8586 0x189c31d8200949f 0x294e2ac870694a3 0x13dc27a8035039d))) (q (q (w 0x107c078845694ab 0x29662ad853e94af 0x13d252dc51d0745 0x11e41d14a5d8a32) (w 0xb9c2e84a5f88f6 0x298e17385ea94c3 0x17b2532c51d0bdd 0xd4c1b74a678ba2)) (q (w 0x29ae2e385ea94d3 0x1822536c42b0cb9 0x171c3034a6f8ac2 0xd1c06682cc94e3) (w 0x17fa53ac34314e7 0x18e40ff4a778af2 0x12f42c741ff8c2a 0x29ee160830894f3)))) (q (q (q (w 0x5a253ec2b70689 0x147c2f74a7f8246 0x14940ce85d09503 0x14bc2a38a209507) (w 0x2a1e22c8996950b 0x29ba544c4ef060d 0x106c39a4a8b891e 0x2a362df85ec8e6b)) (q (w 0x2a3e161820d0685 0x5a2548c48f0c0d 0xafc2d04a9381ce 0xd741b74a958b7e) (w 0x2a662b38604952f 0x186238cc7190b39 0xb0c4d94a9b816a 0x2a7e0b28488953b))) (q (q (w 0x14922c6c3590b19 0x159452f4aa183da 0x2a96091816a9547 0x22e2553c2330431) (w 0xf5a554c093011e 0x742555c88d0cca 0x1392556c51f0a26 0x17a430684fd0752)) (q (w 0x163c2ca85a70176 0xb642dc4aaf897a 0xe8a558c58f0b2a 0x2abc4464ab38b8a) (w 0x1d344cd8552956b 0xa342c24ab78e8a 0x273a55dc55d1573 0x17bc28987550a92))))) (q (q (q (q (w 0x249c1d149cf8ea6 0x114401183ac957b 0xfa42a94abf88a6 0xf6452c45538bf2) (w 0x2b061cc84b094b3 0x2b0e13782730c39 0x6be28381af09cd 0xaca562c34f0e81)) (q (w 0x9842be4ac785aa 0x2b262f5837509fa 0x16d2565c17506ed 0x24d2566c65b0d16) (w 0x10bc566493587de 0x17e42028acf85c6 0x2b4e2058ad18bfe 0x2b3e2ff8acf0bf1))) (q (q (w 0x17ba569c54915a5 0x252c1d14ad58a26 0x11f24a5c559145a 0x258a516c397073a) (w 0xb1c1a549638a2e 0x2b660998aaa95af 0x116c2028adb8912 0x106c25c895d08c2)) (q (w 0x1d6c3a587450e9a 0x14ac3aa87490eae 0x1cc4521874095bb 0x1d2420d87590b52) (w 0x223455787508e63 0x10141ea89cf0912 0x257422c846108b6 0x1d3456e87530972)))) (q (q (q (w 0x1d2420d87050e8a 0x1d6c3ab87550e62 0x18fc15847318e96 0x25741f18ab68563) (w 0x265c22c846108b6 0x1d2420d85730a56 0x1cc43a5875b0eae 0xf5455a84888c7f)) (q (w 0x2b543a8895d07a6 0x265c22c846108b6 0x1d143a6863f0ea6 0x106c3ad874b0e0a) (w 0x272c39887490eae 0x1d6a31fc75b0e96 0x104c1fe4731932e 0x17bc1e8851912ba))) (q (q (w 0x121a340c75b0d02 0x130c272844915b6 0x2b3c32d85750ce6 0x116c3408751080a) (w 0x14ac398845908c2 0x1d6c3a487450e9a 0x1a062ea87550b12 0x152425c846115a1)) (q (w 0x1d342ea86810ea6 0x16243ad87490e8a 0x2b62340c9b90eaa 0x1cc6243848907c6) (w 0x16f42cb8a590745 0x17bc28e83fd0bda 0x1d3c3a384b908b2 0x15340db896c8b2f)))))) (q (q (q (q (q (w 0xa8c39f85f905fa 0x16742d289570b4e 0x5a402681350e82 0x1d34209844b02da) (w 0xea40ed454d8e0a 0x197429686790c36 0xf540978acf0cb6 0x1534243848907a6)) (q (w 0x116c56a8751098e 0x1d4c513845908c2 0x1d343a385d50b2e 0x1d6c3a487050e8a) (w 0x18fc34085730b12 0x76e3a589b90e96 0x12e4230845b0e61 0x106c3a2874d0a56))) (q (q (w 0x59400f8456898f 0x4bc32e89a50c36 0x121c244840507aa 0x1d4c25c846108b6) (w 0x106c38287450e9a 0x131e3a484c70eaa 0x2964296cab30bd9 0x21bc289851d0992)) (q (w 0x1164468874f0e8e 0xa8c2ca454d8972 0x18fe32d868a8b2f 0x12f42438ab107a6) (w 0x118422d8ad50ea2 0x12e422c846311a2 0x106c263854d0ea6 0x1d243a2874d0eae)))) (q (q (q (w 0x20ec46844c78be6 0x76c26384b908b2 0x4d44bd41db8e96 0xecc27c44c78246) (w 0x12543ad454d839a 0x131a340c1db0e96 0x21ac3a0873f0582 0x13e2263c16b10be)) (q (w 0x5c40ae473183ca 0x1fc26386c301a6 0x15041ee8218898f 0x156451046c38a7e) (w 0x76c25b874a8e7f 0x2aa455284c68e83 0x18b455f44c780fe 0x169c2c9497b911a))) (q (q (w 0x272e205897a9373 0x273e3a2874d0eaa 0x186a510c5590c11 0xf4424680b50266) (w 0xe9432e84c70806 0x1144205869d0046 0x1cfc3aa840f08a6 0x123c38287450e9a)) (q (w 0x1b9c24884930d02 0x106c3a581db092e 0x27aa513c7570e92 0xe8c30485cb0ace) (w 0x1d1c28b85151522 0x27aa521c48f0e9e 0x8dc1d18a910b96 0x160427b83af03ca))))) (q (q (q (q (w 0x27e452184f50b0e 0x123c3a784dd139e 0x76c24884930d02 0x1d5c3a4841b0e96) (w 0x27e63a38a270996 0x197454283d50c35 0x165401183a7016e 0x1d4425e845308a2)) (q (w 0x1d34513875313f2 0x124c34087050e8a 0x106c3a581db0922 0x1d2c25b87570e92) (w 0xebc52e49f983b6 0x13d40f489ea944f 0x16741d7895305ce 0xff626283fd0b4a))) (q (q (w 0x13741fe84131395 0x124424987450e9a 0x27e439f87551516 0xff63a581db0d02) (w 0x139427585030371 0x26040b4844f01ea 0x4cc24649cb8906 0x3c4201861b07a2)) (q (w 0x114422983a50752 0x18dc31584c31396 0x1a7432e888d098e 0x1d143a6840f0816) (w 0x27e42c4848f0e0a 0x125c37384910926 0xff43a8874b03b6 0x1cfc3aa852b0e92)))) (q (q (q (w 0x24ea1fec1db0d02 0x131e1d18565133a 0x13c31584c10a69 0x3d4205896d111a) (w 0x1204241816902d6 0x1d143a68755139e 0x124c4fc85890e0a 0x1d4c3a581db0922)) (q (w 0xebc39844818e92 0x17042e183a313d6 0x16042c385671522 0x287c521874f0e8e) (w 0x1a044fc84dd0902 0x16ec4a143af83b6 0xb0c56244818b4e 0xdc418f83030c3a))) (q (q (w 0xa440f2874311f2 0x161c2b3826113d6 0x13f4283865d0b02 0x131c2ef85e3076e) (w 0x17042e184810eb2 0x1d4454885a70b76 0x1d343a78747075e 0x1a0424787050e8a)) (q (w 0x76c248849313f2 0x76e3a083fd0e96 0xdca1d7c39d0ad9 0x17821fec5e50af6) (w 0x106c229448185c6 0x15ee20d8450898f 0x182a31bc8630689 0x179e2b285810bce))))))) (q (q (q (q (q (q (w 0xdd2340c5c70bd9 0x170c303469d8afe 0x1c162e186048dcf 0x1742398c2370c09) (w 0x1d062f5873f887e 0x19723a2c3f300f5 0x1d3630e8747880a 0x62a095c12b0911)) (q (w 0x1a7a3a8c0310196 0x8542a14753881e 0x1d6610883468eab 0x8a41f5843105b9) (w 0x51e0a4814703ba 0x1dc20a4c1f30495 0xc943ba4229881e 0xc8c16d819285bb))) (q (q (w 0x84c1a543eb845a 0x23e626285448863 0x284249dc1f304b5 0x1dc24a1c50b0a1a) (w 0x272e3b3899d8ea6 0x273e09681310c35 0x17f24fcc31f152d 0x287e1ae836f05be)) (q (w 0x290e13182650c29 0x297609781330c31 0x2a1613182650325 0x1dac008800d0e15) (w 0x2a5e191861c9517 0x1672545c0071515 0x972554c43f086a 0x84c1a34aaf8122)))) (q (q (q (w 0x2ad626485449563 0x108a55bc27b04b5 0x74c12f4ac5886a 0x13cc12f4ad99232) (w 0x1443334adb8a8a 0x974479825e95bb 0x2b7e0e084f691e7 0xd0a570c4351361)) (q (w 0x18fc5174ae3857e 0x2a2e3b58a8a8c7f 0x58a572c2c70689 0x74a573c15f0182) (w 0x23c3854ae983d2 0x16fc2cf4aeb8126 0x70412c4aed857e 0xd1c066834295df))) (q (q (w 0x2bce093816a95e3 0x164257ac1a90499 0x2a0c2f64af78556 0x9ec2c24a838bde) (w 0x2bee4b287ec95f3 0x63a57ec31306dd 0xb9c1644aff8192 0x239a580c5a50b3a)) (q (w 0x7241834b038446 0x6340c5825e960b 0x13ec0f481ce960f 0x7ec12441cf89ea) (w 0x1514553853e9613 0x6d40d688e6954f 0x2c2e1fa84b0836b 0x1ffa586c2ab0b25))))) (q (q (q (q (w 0xaac17b4b0f9192 0x2c4e17386049623 0x2c561c284cd11cd 0x17f258bc28b06e9) (w 0x6cc3f1499b9336 0x2c6e28984f69633 0x2c761528355066d 0x14c258fc56b0c11)) (q (w 0x2c8e0fd8b21897a 0x17b2592c5490bf5 0x12f42c84b278886 0x2cae28e85809653) (w 0x17aa596c55f0c09 0x2cb41c583a30792 0x2c3c55485bb0b3a 0x2cb62dd85ed0baa))) (q (q (w 0x2cbe2a083f10a89 0x932598caa90e31 0x2c643b34b338366 0x2cd607b84529633) (w 0x2c259bc3610de9 0x15742a04b3980ee 0x2cf609386fc9677 0xcda598cb310bd9)) (q (w 0xa0c3d24b3f86a6 0x1c3374b418d6e 0x1a5a1c7fb001a 0x1a9a5a2c27d04ee) (w 0x1c3a5a3c27d04ee 0x2d263c2800d000e 0x1c0c6818b04b1 0x28225a5c1a7001a)))) (q (q (q (w 0x282612d825900be 0x28225a4c0111691 0x445a54b4d95e2 0x2d365a683469697) (w 0x110c2e74b4f840a 0x2d4e3048b518c0a 0x1c5aac0110e25 0x2d5e3ce82050422)) (q (w 0x2d525acc40f0f31 0x2d563ce8007001a 0xda5adc0fd0611 0x2d643514b5d8766) (w 0x2d7e26284fa96b3 0x1e8a5b0c4c509ed 0x2d445374b63881e 0xe9427d4b518ac2))) (q (q (w 0x104c2d287a496cb 0x2da621b842296cf 0x23ca492c9250b9d 0x2be25b5c25f0412) (w 0x15842a04b6d8ace 0xd1a5b8c20916df 0x24942e64b73840a 0x1bf420786968b9b)) (q (w 0x125424b8702924b 0x2dde20786a096eb 0x125c3754b798f16 0x15642c14b7b8f02) (w 0x2dfe24a877696fb 0x2e0640a840f0d6d 0x1db25c1c84b102d 0x8bc1a34b85897a)))))) (q (q (q (q (q (w 0x47c4768118970f 0x2e26207869491db 0x84c5c5c3f50ad9 0x1d4a5c6c6070c0a) (w 0xfc05747538506 0x2d8e5b186a2971f 0x27b25c8c2130a89 0x2dd446949ed8b4e)) (q (w 0x2b9406785a091a7 0x18145c586069727 0x2e560e5825c9717 0x9725cbc1bf155d) (w 0x2bfc5ccc02d0062 0x2e7618383031737 0x26825cfc2091675 0x2e862f585ed0792))) (q (q (w 0x10fc1cc89a10bdd 0x1c8a4d0cba10ba2 0x89c0ee82db07ce 0x1c8e2be85fb0bf2) (w 0xb9c4b880650689 0x8cc11b82589747 0x974030821c974b 0x2ea627f857c974f)) (q (w 0x16642644bab84d2 0x2ebe2898582975b 0x161a5d8c5c70c09 0x15643024bb38a3e) (w 0x1945c9813e976b 0x14c25dbc343068a 0x146c27b4bb983f6 0x2ef628c83a29777)))) (q (q (q (w 0x182a5dfc0670281 0x12f42754bc19446 0x2346468874a9787 0x2f163f08463161d) (w 0x2f1e231846b0da1 0x2f1c36f84650fd5 0x1f3423a86ce9793 0x166c06882ce9797)) (q (w 0x2f2c3ed459b85ce 0xb9c1814bc99792 0x2f3e1e680aa979b 0x2f463f284650db1) (w 0x2f4e36e84650fd1 0x9625eac27706e9 0x3241674bd780c2 0x1e9a5ecc3070606))) (q (q (w 0x2f5c12e4bdb88c6 0x2f761fc807a97af 0x5740b1860900b2 0x7b40f4825c97bf) (w 0x11642f78bc897c3 0x2436486869497c7 0x135434981c11695 0x135c23f85e897cb)) (q (w 0x2f9e1cd84db0742 0xd141a3821115fd 0xa441458a8a97d3 0x2fb62e483a297d7) (w 0x186a5f7c0d90241 0x2fba5f8c65d010e 0xe7423f4bf394be 0xe342654bf5872e))))) (q (q (q (q (w 0x1d461c587508997 0x26123a2c05d0e89 0x2f1c5e5498582ee 0x24d61c48934978f) (w 0x2ada353c0110d4d 0x62458a4bcb8412 0x2d460d08b50962b 0x2b32460c8c113b5)) (q (w 0xe0455549db89a6 0x2b364648ba09557 0x2fca5d0c1a31781 0x13445084bc1834a) (w 0x250e26789429423 0x1ca20dac1830369 0x140814729899e 0x69c35341018202))) (q (q (w 0x1a9e1638b928207 0x15b25c9c35106e1 0x18840454bf38466 0x19c1ef408b8c26) (w 0x18863c28b488c27 0x2d263da85d30b3d 0x139a5fbc22d1079 0x940dc4bf9897a)) (q (w 0x2f5c119821c804b 0xe5c47141b984b2 0x2fee33a84c291c7 0x2ff6167800503a1) (w 0x2ffe26b84d90b05 0x149a600c02d060d 0x724566452791c6 0x14a2601c30711c7)))) (q (q (q (w 0xc9a602c4f712a6 0x1c62193c6250c8a 0x1a410c4645896a 0xe9c4b64c078a7e) (w 0x17ac17383049813 0x303615d83029817 0xaec2df88e30605 0x15045978570981f)) (q (w 0x30460088b068ae3 0x9f40d38b45001a 0x443434b4584ee 0x1ffc609c007001a) (w 0x1fa426387cc982b 0x1f642d487dc982f 0x306e2b385849833 0x11a60ec0c7027d))) (q (q (w 0xfe403e4047879a 0x307e04a80aa80fb 0xd12610c23315f1 0x1cb41a24c23818e) (w 0x30962b386088e5b 0x161a613c41b0b1d 0x173454c4c298a42 0x7945264c2b8ace)) (q (w 0x440c84c2d953a 0x30be26a8007001a 0x62a618c2b70205 0x16a440a4c338022) (w 0x9441ba4c359032 0x30e611181fe986f 0x193261dc18500ae 0x9f41ba4c3d8c52))))))))) (q (q (q (q (q (q (q (q (w 0xd1c033813e987f 0x13fc2f04c4195e2 0x31161098b4c9887 0xe341c483931491) (w 0x13ce27984029493 0xdda623c0cf0b49 0x24412f4c4982ee 0xa241478c309897)) (q (w 0x313e063834a989b 0xcc1834c51860a 0x2934018830498a7 0x30c41824c558586) (w 0x316601881c318af 0x2e2c5a983af0b9d 0x27762e289dc875f 0x15b262dc0fd0239))) (q (q (w 0xbc6004c5d8a8a 0xec61d884029803 0x317e16182b70ba1 0x3142630c1c704bd) (w 0x8dc2a04c518582 0x7b46024c638ae2 0x149e293858698cb 0x30c2633c1c90605)) (q (w 0x31a61828307038a 0x27b624489ed0bf9 0x147c3a0c7410bdd 0x31b628b858698d7) (w 0x177a637c4630971 0x119e508894308ce 0x31c618d80ed05f5 0x1b02639c2ab05f1)))) (q (q (q (w 0x1c36a800d0022 0x1c3474c758daa 0x1fce3f98011001a 0x2bc263bc1bd060d) (w 0x1c0c64c79840a 0x306c0d34c7b8022 0x31f445483a298fb 0x17aa454c5c70b8a)) (q (w 0xc0a63ec6050afe 0x31f41ba4c7f8572 0x2fae1818bea98fb 0x197a640c51314a9) (w 0xbb41558c811652 0x69c0c58c2f17d6 0x1fcc1a1870f0516 0x1c5a1818d1206))) (q (q (w 0x40c0d38011001a 0x136c2dd85c7185e 0x269c44d8c7d0b4e 0x274a3f9c3750516) (w 0x13642c049d389fa 0x16ec2f54beb89ae 0x3dc07386ce98fb 0x1b7423a84b89907)) (q (w 0x125c3904c858fd2 0x440038c878d0a 0x1c3904c89801a 0x96a645c00d0022) (w 0x3236001802f043a 0x1dfa647c1270dd5 0x1d92648c6c701d2 0x320e64186c501d2))))) (q (q (q (q (w 0x322a649c00d0029 0x1c32f4c8b8fc2 0x1fbe3f7800d0022 0x20225a1c0111685) (w 0x20a264ac7750366 0x203c35b882983f6 0x3c0098140992f 0x326e13383709933)) (q (w 0x2c0a64ec0f705f5 0x327e1268249009e 0x18f427385a71289 0xafc51849458bc2) (w 0x2dbe1068b6e9943 0x922651c3a5006d 0x9a41b84ca583e6 0x32a662c8306994f))) (q (q (w 0x32ae05a82a905f9 0xcdc19c80530401 0x76416f81928403 0x247c5114cad89a6) (w 0x2e8c611818a995f 0xb9c18183050062 0x32ce070882c9963 0x32de1738cb5860a)) (q (w 0x32e63d88cb10f02 0x235e091813511ad 0x5740ac8077095d 0x5a407b87cc9977) (w 0x32e43b382e711ae 0x32e6043861891af 0x32f6383855b14bd 0x2c3265fc08502d9)))) (q (q (q (w 0x13845884b0d8836 0x169c4e844e18bc2 0x129c660c5fd0972 0x17a2662c7cd1987) (w 0x1e8a26bc4db09ae 0x2012412c92b104a 0x934430876f0366 0x331e2a48bb89257)) (q (w 0x2b405481eb0531 0x332614183788533 0xe341c583951181 0x332e16185a09183) (w 0x2b2666c28906f1 0x972667c239046e 0x2140b54cd1837e 0x1fc42f4cd3826a))) (q (q (w 0x335e24f865a99ab 0x26b266cc32506dd 0x10145fb49ad86ba 0x11c43a34bf78afa) (w 0x271c2d24cdb88da 0x3376561868c938f 0x178423682e30b6e 0x1ca266fc36f0bca)) (q (w 0x9fc38e4ce18946 0xb7c4ed4ce384f2 0x17ec1b784a3093e 0x1972672c549125a) (w 0x276a673c4a3093e 0x17e425c8405085e 0x33941ae8ac319ce 0x16d2672c5490816)))))) (q (q (q (q (q (w 0x335a66ec2df19ba 0x3f418344a38946 0x2f62674c1cd19af 0x72c4e14ceb8b12) (w 0x21c40e48c6499db 0x92c00e81ba98cb 0xaf41a241bb8492 0x1014112882299df)) (q (w 0x16ac2ef4cf18afa 0x2a5a679cbf708da 0xdc442a834f069a 0xc3c30e4a9784d2) (w 0x6f438e4cf58632 0x33e609d887699ef 0xe8a67dc06d02b1 0x18c40dd4cfd92a6))) (q (q (w 0x10cc41b4cff8c2a 0x11b431884b90376 0x2a5c1a7865d0c2a 0xc8c18f837103f6) (w 0x306457b4d0190aa 0x3f408d4af78fb2 0x264401284e69a07 0xf9c32e402589fe)) (q (w 0x16c41dd8ac306da 0x26442f085e50b66 0x1d1a1b6c4ff06a6 0x25c12d45b39586) (w 0x26460d08b488e8f 0x12e2682c09911e5 0x18322edc36f0bb6 0x144c2f54d078262)))) (q (q (q (w 0x342e440836e9a13 0x13145ddc1c11775 0x343e1a989c49a1b 0x343a688cd0d0e39) (w 0x23742984d0f83e6 0x17ec46e87d69a27 0x1eac523826119ca 0x23761a9871b0f9e)) (q (w 0x3396140827b0e39 0x343e3bf8d0f0f2d 0x34561e8813512e9 0x13142a388f10b3d) (w 0x139a68bc353113e 0xa9424d84990e52 0x96419c89ed0352 0x27141308221026a))) (q (q (w 0x1eac2cf84bb10ce 0x345c3e987db0e36 0x13f446f4d1786a6 0x219c13085e10bf6) (w 0x1f6c1a98d170b4e 0x26464c8857091bf 0x21da1b6c36d10cd 0xdb43e948678132)) (q (w 0x1f5c4c884bb098a 0x1eac3ed888111be 0x17cc3b2871b0f9e 0xf642a1436d8f2e) (w 0x1f324c8c55b11bf 0x346622c8d17932e 0x1c7468dc55d15f1 0x17b42f785bf0a3e))))) (q (q (q (q (w 0xbbc1004d1d9a32 0x189c25d863b09ce 0x17ec2a385510a82 0x13f4185831106a6) (w 0x34642f685ef0b4e 0x1f4c68e87d714d2 0x1f5411e871b0f9e 0x1ed451383a29a33)) (q (w 0xdb468c84c5165e 0x1e5c3b287ad0fa2 0x2ba42c3436d8faa 0x3466534879695d3) (w 0x884313863b0401 0x1c6c3e78b3f148e 0x3464188830b06a6 0x1d943ec82ab0f2e))) (q (q (w 0x1f32100c23d06da 0xc542cf85a711ba 0x1e5c3b2869314d2 0x16d21b6c5890a56) (w 0x2b0c2fd849f0d1a 0x27d43eb854914ee 0xd4c38d87cf148e 0xc2c18a87cd0b12)) (q (w 0x1d941b68a691102 0xce2100c2010f2e 0x127e1a9836d826a 0x1d943ec82ab0f2e) (w 0x8063bf8d0f0402 0xbc619c82f102d1 0x189e2d287b50845 0x18ee09a849513d9)))) (q (q (q (w 0x23761428283121d 0x5ac19d807f1275 0x29de0b9837a93eb 0x1f32561c07f04b9) (w 0x103c3e648dd91ba 0xdd2687c6a9167f 0x161a100c20111ba 0x3cc3064d198a2a)) (q (w 0x804151836c9a3b 0x1dfc3cb83531a3f 0x348e1418a389a43 0x239a68fcd1f0efd) (w 0xc5c0268083025a 0xd5417c816d02d2 0x348c3548d1f06ae 0x25a464186cf0eca))) (q (q (w 0x80415186910de6 0x1eac3e7871b0efe 0x100427d42019a42 0x3641754d1f84ba) (w 0xa0438e85c31a43 0x8043ee88e104f6 0x23a62d388e89a47 0x15941d18c290e39)) (q (w 0x181c30485c10b86 0x8043ee87ad0fa2 0x168c4d8811c9a4b 0xbac38e8be50086) (w 0x161430085590372 0x12ac5118157119e 0x1eb43e88c1b1a4a 0x1aa469182010fba))))))) (q (q (q (q (q (q (w 0x1aa447087cd02e2 0x1f322d1c1710f9a 0x238614386a91a46 0x8dc38e827f1a1d) (w 0x2f9630386090b86 0x9fc0208bc10e39 0x23fc35487db04f2 0x288c25687cd1a46)) (q (w 0x98447087d717ca 0x1f743b287ad0fa2 0x6e2470c7970402 0x31f452f81e90abe) (w 0x34c0824be58bda 0x3234691c11f0242 0x1c740dc88cf0086 0x170c2b285590746))) (q (q (w 0x306c30386090b82 0x1f443d682010fba 0x323468c8ae88087 0x288c2c285590372) (w 0x1eb43e88c1b0086 0x2822021c2010fba 0x8cc11c815f15ce 0x13144a94ae98f5a)) (q (w 0x310c692c7d30382 0x1eb43e8855f0746 0x57c43f811e9a4f 0xfe45168c8d03ce) (w 0x1704693856d0372 0x16ec3ed8ae90e3a 0x170c3eb86090b4e 0x220410087dd0c0e)))) (q (q (q (w 0x8043ee86070b76 0x11b41a685b295d3 0x169c2f188ff06de 0x275430287db1102) (w 0x1d9438d87cf0f56 0x335412d4c8d8f2e 0x34a638e886d1a4f 0x349447f84ff19bd)) (q (w 0x2f942b687db1102 0x18046908d290336 0x12b41db87cd191a 0x10c3eb8ae91446) (w 0x1f443e785a311c2 0x1d943bf87ad0e36 0x16243cb82010fba 0x1bcc5c987968087))) (q (q (w 0xede130877f0086 0x27d22d1c5610e39 0x1e5c3798351024a 0x10e1db877f0086) (w 0x16ec3ed8bc90bc5 0x2bf436743b78b4e 0xcc417c48e18eca 0xc4c47081690663)) (q (w 0x10c3678c830eca 0xe8a021c77f0f2e 0x2ba470c5651852 0x2ba635481710082) (w 0x1e5a57ec6e70e39 0x16e25f2c26106e2 0x18c430a442d885a 0xa0413f890e8c63))))) (q (q (q (q (w 0x13c3064c8d8f9a 0x217c19e80ef01e6 0x1854692c135105a 0x1eac1b98d298622) (w 0x1f64155871b0f9e 0xd341a782610eca 0x1c725f2cbe50f2e 0xaac1b64d2b8b8e)) (q (w 0x1d94697c7d91a5b 0x7cc6934d318efe 0x17ba693c135067a 0x34d628f8d3394be) (w 0xaac6934d378aca 0x2f943bf87650fb2 0x1e5a5f2c0430efe 0x16ec3034d0b9a16))) (q (q (w 0x1f746988d0b1a4f 0x5c45ee4d0b8402 0xb9c0ae81610c16 0x2c06680c30342) (w 0x2f72165c2d10596 0x5740b081710472 0x2c0400580cd0186 0x181c30485990b36)) (q (w 0xd4437980c38596 0x1f743bf8be51a16 0x1f6211cc7970402 0x1dfc15182ab0086) (w 0xedc30340438eca 0x1d9436783130fba 0xb2e10082390f2e 0xc4c1658c730fb1)))) (q (q (q (w 0x1dfc11c86cf1906 0x34a211cc7970eca 0x1d9438d87cf0f56 0x9c457442cb8f2e) (w 0x5ac692807f0c2a 0x4d438d87cf0f56 0x288c165837304c2 0xd3c1a8834d0de6)) (q (w 0x1d943d687d106da 0x320c41642cb8f2e 0x10c11c82cb05a3 0x10e10087dd0efe) (w 0x80613c827f15f9 0x10a11cc1390679 0xdd402142cb91ba 0x3cc0b640438596))) (q (q (w 0x4b4098860d0112 0xdbc1b882f11486 0x1f5c45385868597 0xb2c185836e876f) (w 0x166e1348a468597 0x1d941b7813505e1 0x151c47842f186a6 0x1e5a305c89f1662)) (q (w 0xbc63bf87dd05e2 0x139c27583bd0a21 0xaa465583388a23 0x233c1fa83a291bb) (w 0x131430548f18b0a 0x2ba6179816c8c17 0x3bc079831911cd 0x2f9614a858695fb)))))) (q (q (q (q (q (w 0x21a427385b119c1 0x12ec0d985fb0bfe 0x150c2a287d30a8e 0x27140f981f511f2) (w 0x1d9438d87ab1a2a 0x1f743e687db0e92 0x21451c86a88b63 0x21a6124824f04c2)) (q (w 0x1d243b287d30366 0x12d40b04cab8086 0x16c58084230876 0x23e4553800b00ca) (w 0xbda670c043098a 0x7e419782fd15fa 0x33843e98cab0366 0x1c6c3e787ab1a2a))) (q (q (w 0xbc402187490eca 0xd64379835506ae 0xbda57ec77f0fba 0x16c2655c3190356) (w 0x1f343ed804315fa 0x7ec4e245b18efe 0x280c12449c58faa 0xaa419e4a0383f6)) (q (w 0x29dc3674afd825a 0x1bcc430886b04c2 0x6ac5014a7786b2 0x1834354861502ea) (w 0x29dc0438089010a 0xd641ab86f315fa 0x1f540fd8b1d138a 0x1c6c3e787ab0b62)))) (q (q (q (w 0xbc402187490eca 0xbf22d8c77f0fba 0x2c52501c24f02ca 0xd5c50181b10356) (w 0x2bf419e83370262 0x3cc58a4a77963a 0x138417e831901de 0x2c4218cc2ab0366)) (q (w 0x19d467a861d0356 0xdb41aa8319097e 0x7e438d87cf0a56 0xc661558a7703ea) (w 0x29dc18c81fb0fa9 0x1f6460c8af70556 0x1d243b287db0b62 0xc663ee877f0086))) (q (q (w 0x185426181e109cd 0x22430d860d0cea 0x6cc124824f010e 0x1dfc68a8ce086db) (w 0x16c617a816e89c3 0x1bcc1b684e10fa5 0x4d419d835906ae 0x1c6c3e787ab0a56)) (q (w 0x2bf42c480430e92 0x1dfc3ee8765163a 0x21c2d8833c86db 0x6ac30a860d0262) (w 0xd5c37988690362 0x2c741b689c506b2 0x1c6c3e787ab15fa 0x1dfc02187490eca))))) (q (q (q (q (w 0x341a098c7dd05e2 0x15242be412d825a 0x16c619a816a86db 0x17ec27385770a21) (w 0x185433982df0986 0x77430686190cee 0x16c417e82f701e6 0x1c6c3e787ab049a)) (q (w 0x7d40fc81fb0baa 0xeaa2d8c1b311ba 0x130c27384eb0a12 0xce4339866111ca) (w 0x22409a86190c22 0x1f4c0d988dd0b62 0x1c6c3e787ab0c16 0x7e40f985890eca))) (q (q (w 0x14260fd87d503ea 0x327c25d81e309cd 0x345407787d30a8a 0x91417e82f709c2) (w 0x1bcc0b582410112 0xd641aa8333065e 0x1c6c3e787ab0a12 0x1f540f987dd0eca)) (q (w 0x1dfc3e6813103f6 0x1852098c0430e92 0xd5c0d881ab025a 0xcf419b8b1d1406) (w 0x21456586a889c3 0xd6419986f302d6 0x1f6415584e11a5a 0x1f3c3d583190262)))) (q (q (q (w 0x10c3a487650e36 0x4c6178877f0fba 0x139a178c0ef1a39 0x6ac47243198986) (w 0x13860fa81f90362 0xcda284c4950bf9 0x2fec0d745b183f6 0x6be15488e50c36)) (q (w 0xb2a305c5590b09 0x1e5c38d87cf0f56 0xa8c2d842cb8eca 0x2cb444e88698faa) (w 0x17ac27e84e70976 0x27163b281b30b76 0x1dfa53bcb7d0fad 0xb2e02187490596))) (q (q (w 0x10b62c8842d0b29 0x18ac57bc68d097e 0xc2c57ec6150c3a 0x13145964b1d8622) (w 0x99404388e497f7 0xcbc12782490036 0x6cc31ec63d05f6 0x1eac31e4ce1869e)) (q (w 0x18f61a7871b0f9e 0x13142cf88e909ed 0x155c134886091d3 0x14d429883e500a2) (w 0xcbc47288e90faa 0x187434187ab0546 0xd3438d834f0f9e 0x17940618bc89a0f)))))))) (q (q (q (q (q (q (q (w 0x13dc4a984fd1446 0x1eb43e884c511d2 0x1dfc16583510de6 0x4c444087db0f2e) (w 0xcf402a8a9a8187 0x30c3ea81fb0a6a 0x18ac2608d0705f2 0x6c40d581930c2a)) (q (w 0xd3c2c4863d0352 0x220467087d3069a 0x17cc3cb82cb0fb6 0x1d9402187490262) (w 0x1eac3e7871b0efe 0x18640fc82388187 0xcf211cc5950172 0x8e425f81fb025a))) (q (q (w 0x6c40c986150c56 0xaac17c8b111956 0x1eac67080c30fb2 0x1d243b2871b0f9e) (w 0xb2c1a6834f0086 0x22043ed87970efe 0x18f642186ce8187 0x17a41348a9b94be)) (q (w 0x139c2ac84fd0fae 0x12b438c84bb0d26 0x16ec4ea8d270956 0x6cc26e87ad0fa2) (w 0x16e421984888bd3 0x6c30c80b90b26 0x93434681f90666 0xdac0c9861d0492)))) (q (q (q (w 0xaac58882fd0622 0x1eac0d985e90fb2 0xd3c2f9871b0f9e 0x17541a886f3069a) (w 0x13145dc87d48b73 0x151c25587190976 0x1f4c2dd89d51a4e 0xdac5848b1c8bd3)) (q (w 0x2c26155834f05ee 0x4e409bc1370c31 0x12fc0fd833d163b 0x1874315868d085a) (w 0x6c40d581930c2a 0x17a43ec82ab1612 0x1c6c3e787ab0b72 0x1bcc1a6834f0be6))) (q (q (w 0xb2c06185d506a2 0x1d243b2877f0f2e 0x922061c1310086 0x16e60d982cb940e) (w 0x98427e84ff14ed 0x6c011824d09d2 0x9341308b7c94ef 0x13f427f801f0fae)) (q (w 0x19d426184e709d6 0x6bc53b82fb19ea 0x1f542dc81f903ea 0x6cc38d87cf0f56) (w 0x130e0fd82ca835f 0x7d41878a7711cd 0x32ac17b82fd03f2 0x1c6c3e787ab066e))))) (q (q (q (q (w 0xaac0d745b98366 0x237426187d50b72 0xf4424641af8366 0xb2c0f9833511f2) (w 0x131415185a50826 0x6bc3e984c30faa 0x594503824c866b 0xcd419c84c385fa)) (q (w 0x182465787d6866b 0x13045dc85470a96 0x4e430c88e50ce6 0x23a419d87d5129e) (w 0xa8c15482ef09c2 0x1c6c3e887cf0f56 0x6a43e985890f5a 0x1f5a270c1ab0362))) (q (q (w 0x240c2a384fd0afa 0x152e262889f09ee 0xcdc3ea81f3047e 0xcd40d484e10b62) (w 0x130a19ac1af0fa6 0x16b42c844c38556 0x13863398193097e 0x7d426181b1026e)) (q (w 0x16c419b8cab03f2 0xcd43ec82ab1236 0x1c6c3e787ab035e 0x10c3a487650efe) (w 0x4de3ed80c30262 0x13fc3eb829116f9 0x156438241af89fa 0x13fc0d787d70e3a)))) (q (q (q (w 0x1f5c1458b7c835f 0x6be27e84ff035e 0xcd63b289c51a5d 0x12ec5dc854713a9) (w 0xe7425a8abc8987 0x21a225ac7190732 0x1d243bf813117f6 0x130c44e45b98086)) (q (w 0x1f4c5fd87d50b72 0x10c3a48131066a 0x1dfc69781370efe 0x22465c41378eca) (w 0x89c0fa8248866b 0xb2e19782ca8b73 0x6bc18c48698366 0x93a0d7c5890a56))) (q (q (w 0x7ec18cc33d02ca 0x33d433a81af0faa 0x16e443482f705fa 0x6cc38d87cf0fb6) (w 0x139c27e8c7c835f 0xb22434cb2d0976 0x22742ce81a101a2 0x21a434980d18ada)) (q (w 0x16ec4ea8d2707ea 0x4c43bf81af0fe6 0x6cc26e81370186 0x6be02187490eca) (w 0x185418c81f905e1 0x21a617e8cab061e 0x1eac3ed85b91622 0x2376155871b0f9e)))))) (q (q (q (q (q (w 0x102c33e862d0755 0xcaa1d5c4e919e2 0x18a464f864701ca 0x93400d83ab0a06) (w 0x7ec50382db0366 0x16e458882fd0632 0x23742ea87f30fae 0x6cc0d787d90556)) (q (w 0x1dfc38d87cf0f56 0x17cc02187490eca 0x30c1b487cd0262 0x13b420140e5826e) (w 0x4da0d7c21900c2 0x10c3a480c30596 0x21a417b42cb8efe 0x1f3c3d585b90596))) (q (q (w 0x10c3a487650e36 0xb2e3bf87db026e 0x14cc5dc805113c5 0xeae113822d10c2) (w 0x155c43085a71489 0x151c1f280510c0a 0x1a0c2608bb90a6a 0x239430a861d0c56)) (q (w 0xbbc47487d50756 0xa8c15282a9065e 0x17cc38d87cf0f56 0x6ac0d881a90fa6) (w 0x170430342a58b12 0x193409483668553 0x8fc2a587d48253 0xa944da81f303f6)))) (q (q (q (w 0x26d211fc1a90fa6 0x1872152c7d90556 0x12fc2c986750b5a 0x5bc27082390172) (w 0xccc12284e10c32 0xa940fd81f903ea 0x6ac11f87d90556 0x1eac3ed82cb0362)) (q (w 0x1d943bf871b0f9e 0x4dc09880430e92 0x130c3ea423981ca 0xaac3ec8bfb113a) (w 0x34211fc7650546 0x349c3ea83f50986 0x1dfc5fd85bb13aa 0x4c43f980430e92))) (q (q (w 0x3943e982390186 0xa9633a8af681a3 0x78c67882f10cf9 0x7e4152861d03ba) (w 0xbf416d831903f6 0x1f3c3d585b905ee 0x267c64142a58e36 0x92c130826b0d52)) (q (w 0x1eac4e7426b82ca 0xf0428742cb8e36 0x89c116857d0633 0x18a40948b1486cf) (w 0x1a34216813906ce 0xcc416d82cb0cf6 0x1c6c3e7833d04d6 0x17541b485f30eca))))) (q (q (q (q (w 0x1f4c11f87f30fae 0xb6c05c8c728253 0x164c25f86750c36 0x7d457e82e30b22) (w 0x6ac09481fb03f2 0x3443ec82a50362 0x1c6c3e787ab047e 0x4dc2f987650efe)) (q (w 0x1d2407285d50fa6 0x8e43f987d70086 0x10e3e680c30262 0x30e26285c119f9) (w 0x2412068c43d11e1 0x156448186050976 0xcf40f981fb0faa 0x4a664182f881cb))) (q (q (w 0xd4c3e684950bb5 0x4c63ed877f0fba 0x18ea09bc0270239 0x1c7209cc13510f6) (w 0x19b423b41b18a3e 0x8dc2a141f5871e 0x15a452d41f9845e 0x26ca11cc5850b0e)) (q (w 0xa3438e423f8576 0x2ec563426b8526 0x27d2152c33b066e 0x1d405642cb826a) (w 0xc0c5eb8b9a8663 0x330219bc1c9160a 0xd4c3e6838f892a 0x1e5c098877f0fba)))) (q (q (q (w 0x2b3417389a08263 0x11de5e4896e8757 0x26c2260c7db0d9e 0x170c2d08305086e) (w 0x28d41b944c38576 0x11b41a7865b0a1f 0x12e41b88407081a 0x1aa41698a21091e)) (q (w 0x98414082870e3a 0x1eac2ac858515f2 0x1f343bf871b0f9e 0x319c34945338fb6) (w 0x2e722a5c2bb1462 0x19360de863b97ae 0x152c6728b6d0e3a 0x32dc302466d8f5a))) (q (q (w 0x21a6021877f0cfb 0x5ac05c808301f1 0xcbc199859502d2 0x21c43e984bd0a62) (w 0x10c17685470afe 0x3e614386a90efe 0x21a2438c4bd0b29 0xc8c0c9862301f2)) (q (w 0xdc41b982d3069e 0x1c6c3e7826119ca 0x8c09640f98efe 0x1fc30a816d02d6) (w 0x2f0c273825b0a0e 0x14c40d481f303ee 0xb4c2c285470372 0x33dc5ec412d897a))))))) (q (q (q (q (q (q (w 0xcdc3e98b6d025a 0x132c260810701f2 0x14cc3ea866d0fb2 0x1eb438d87cf0f56) (w 0x1f5c3ed80430efe 0x26ba07cc1310f2e 0x7de2f6812d891e 0x182c67285c71442)) (q (w 0x17b422c89de8a0f 0x339453585c70afe 0x6a40dc45338fae 0x12e4247860309ce) (w 0x17b43ec8459097a 0x29ac2e389bf09fa 0x10c19b87d30d26 0x108a0dcc7d50f5a))) (q (q (w 0x20ec2ce8aa9058a 0x27822cfc5bb0b3e 0x6f438e84e70ace 0x1f645ec84bd0352) (w 0x1f4c34981b90b3e 0x1f543d68043066e 0x3e43eb85070a66 0xdca07cc1310f9a)) (q (w 0x187466d41b999be 0x1794139826f069a 0x14ce07d88768a0f 0x9bc1a686310049) (w 0xdcc1b784bd04e6 0x1f3c3e984ff0372 0x1f6c02182ed0e36 0xc8c2aa41b98efe)))) (q (q (q (w 0xd341b98ba9080a 0x1f3c2aac371069e 0x188e295877f0e36 0x141e27f850706dd) (w 0x1eac283836b0595 0x1f6c130871b0f9e 0x1dfc3e986230fa6 0x2c12165c7db0e92)) (q (w 0x1dfc16585079966 0x17cc02187490f9a 0x11b44c382008597 0x33cc5fb86a90fb2) (w 0x9841b8840b081e 0x80638d87cf0f56 0x181423685a7106d 0x2ea4205854717ee))) (q (q (w 0xa92311c4ff06e2 0x9425e80951276 0xdac31286a90c66 0x1c6c3e7826f04ea) (w 0xc8c021874905da 0x804311877f063e 0x6e427f8323063e 0x1c6c3e787ab0fa6)) (q (w 0x1f6c3a485f30f9a 0x6e66718912804b 0xcdc63284cb0a96 0x9402185730f5a) (w 0x1f343cb82cb0faa 0x963a480f90262 0x300a100c56113a9 0x338c2e3882d01c2))))) (q (q (q (q (w 0x10c3bf840f0d52 0xf2455042cb8ae6 0x288a2a5c83b18fa 0x20ec63e8d270792) (w 0x2b341048d2a8c47 0x189612e825b037a 0x95c2e385a30a81 0x18c5ce81bd159a)) (q (w 0x18ea031c6250f5a 0x13242d1c5bb159a 0x15cc3d682cb00c6 0x80468840638086) (w 0x288c2584201981e 0x1814303855f13ba 0x2f6453585c70a32 0x1f4403181c90402))) (q (q (w 0x10c2b987cd0f5a 0x14941e485ec80c7 0x6e4100ca6b0b8e 0xb2e2b987cd191a) (w 0x187425c840514d9 0x163c2f782a708b2 0x1404281821f0b22 0x139c38e85a709fa)) (q (w 0x2f640d481bd159a 0x15cc38d87cf0f56 0x1dfc3e987d90086 0x14040ce82008a03) (w 0xb2c2d187d9097a 0x1f3402187ad0fa6 0x303c0dc42cb8ae6 0x171c5c541b98ae6)))) (q (q (q (w 0x2f642d1c1a10a03 0xb2c0e483370372 0x15cc01280630faa 0x10c3d6874901f2) (w 0x1f4a012c1310f9a 0x18e38d87cf0aaa 0x3e60ce823f0085 0x3e42648c071205)) (q (w 0x4c42ac823d0342 0x7b443740f9804a 0x26ca0dcc1310e3a 0x8bc4818a990b32) (w 0x4c411e81b90336 0x4c43058043004a 0x30ac10c41b981f2 0x1324481853f00d2))) (q (q (w 0x9411e80f90372 0x28c207cc1310ab2 0x8fe26281b98576 0x1f445118b930de5) (w 0x98448f82cb8f5a 0x288430585590f2e 0x21ba2aac1310efe 0x155407c46258a2e)) (q (w 0x15560d484e881f3 0x17cc3e680630efd 0x9a4098852b0fb6 0x943cb80f90fae) (w 0x181c2af80c280c7 0xd443798a230c12 0x1c740e2895306e2 0x9a43bf87ad0fa2)))))) (q (q (q (q (q (w 0x30e021823f098a 0x301444f81a91949 0x1314061819b0ac2 0x12e2061c7d704d2) (w 0x16ac236858f0856 0x102c33a865d097e 0x30c3ec8a97080a 0x3e43eb806309ba)) (q (w 0x1c6c3e787ab0a56 0x4c43cb87cd0efe 0x2e3a031c7db004a 0x214354829302e2) (w 0x2e4c43086f300fe 0xa941b740c38efe 0x179421785b681f3 0x187434688d50bc2))) (q (q (w 0x98c07c834d06d6 0x1c740ea80c304c2 0x10c176871b0f9e 0x16243bf81fb0be6) (w 0x3e604286a88187 0x1614130828d10c2 0x30a11fc77f0ace 0x155a061c0430372)) (q (w 0xd3419181b9944a 0x23ac1b88373069e 0x2ee429a854707ca 0x8fc06187d9097a) (w 0x1c6c3e785730982 0x1f4c0fd87db0be6 0x102c68040c38efe 0x8fe3eb8269080a)))) (q (q (q (w 0x1f3c3d586930186 0x1f3402182ed0e36 0x30e3ea877f0fb6 0x2ee429a83e50aad) (w 0xdcc1918cfe854b 0x1f3c1b8834f069a 0x1f6c02182ed0e36 0x10ae26e877f03f6)) (q (w 0x18143038565127d 0x1c7415d85c30b42 0x10c3d687d118da 0x1dfa2d5cc1b1a32) (w 0x3640ae4631929e 0x18c451181710c67 0x31b419d871d0246 0x1dfc0fd87ad0fa2))) (q (q (w 0x172c175466d9a32 0x1dc07283a30546 0x3640ae81630246 0x1f443d68a230efe) (w 0x5c40af40e582e2 0x48c31880751446 0x1eb43e8833b0cda 0x18c668c877f03f6)) (q (w 0x2e840b184470b9d 0x39438e856700ea 0xd443798a2302e2 0x132c26089830c62) (w 0x1aa468c85ab0fb2 0x1f44215826104ce 0x1dfc3ea80430f5a 0x18c3ea823f0186))))) (q (q (w 0x1c6c3e787ab0fb6 0x1e5c02182ed0efe 0x18e01281310f9a 0x306a061c55913a9) (w 0x14fc0348219045e 0x156406184c91206 0x1f4431140c3847a 0x6b40dc40e58f5a)) (q (w 0x2ee429a824907ca 0x1bcc07287d9097a 0xdc41a78351069a 0x15cc2f9871b0f9e) (w 0xd6c77f03f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,105565599219758),(33,12483739734),(35,1049431082355728518),(49,136352328269910),(62,1067447680156934282),(69,163421989087055435124835434502),(97,76473745654670720905986095),(104,8892357585753643434160),(114,1139547611231133782),(124,79170608947215),(128,12215058583),(129,1026919683100868776),(148,819738698823688242),(149,50583038287901),(150,14832836705),(152,138551351525462),(155,7969682573058819350663),(156,1094443435437817915),(163,136128234695639649958033888907136952672282),(164,94011465785358),(169,121508115734677),(192,80273610948643),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(214,42041886283432591680750983723763499055),(215,576949882148801591792956178603),(216,9187564044322738634838),(218,2089335797133173826439968242941962),(221,88859811120687052400967720),(231,8523413684433464967302),(232,1035923583082487942),(233,1035927981128999046),(237,1425454),(250,2434136767347830231678982132613144),(251,136905574031457),(252,129206173704365),(255,2028384577127457100133599765872650),(256,9335174029561080225960),(257,10994736881380184383498),(269,1053937981860438154),(270,1053944578930204810),(276,1080963972637048849),(284,75264524628591470422917293),(309,1085466478122246230),(332,594269253716565678909459382412),(334,1080969475564880016),(335,1058442130840731787),(338,7383104138712821802451567416541226),(340,139104530170069),(344,14757656497436332810258),(345,282280554095039643588122443794),(346,11289920815357093109778),(356,837769598330101906),(357,76472712452273083758633008),(358,1089971177462849682),(359,1089973376486105234),(360,12215058491),(366,9150404751430072582169),(376,14351864157160289263626),(384,100616455241779),(396,1621361843598311464),(403,2028399433919380983149711151349784),(408,6494033124652764766350),(410,14942159963120948363279),(411,1040438178832842927),(435,108807751492857153095835688),(438,563012083009781808),(446,80273610948675),(455,136897587060796),(469,623997044361407791260415451303),(470,1468229558448218118),(471,76473708765688922161709228),(472,111064164450439),(474,8486412110995305644166),(475,1121493071755526230),(491,1486246156249423882),(495,128656552321162),(501,1000292125770471208420668547106),(510,544997683224911928),(529,14228807826),(530,16242073746),(534,112434676557185976996626482),(536,1058448728716075162),(558,122408203798455938494070850),(563,170161290386944800003175935223805742743586),(571,9150670511641138307097),(576,544992733610573877),(591,68723839295538),(593,122408351372412926619615298),(601,16913244316),(602,76473745668185917700718786),(607,194620672491619),(609,1139544311220068533),(611,63227824889878),(612,16242229475),(613,16242262243),(619,16711983320),(624,67128468243458542767206983551720685602),(633,1040456322049695886),(640,9335174029561348661420),(643,127005875363899),(644,68727262158908),(647,1000292125438272181959240548386),(648,108807751488354105707266086),(658,1080992019110232232),(659,5111781311226231937892171847663784),(660,1117024664621220008),(662,76473745596113478644990146),(665,6752197464743073595478),(677,9335174031211019157681),(678,127558852468871),(681,2535588436399407120580972233949250),(682,91816201084998),(683,13429788193594314162220),(694,1080994218401956012),(695,76171514199766513923948765),(696,9298240006267967209642),(701,63227824889926),(710,68727194738717),(715,98414009008210),(717,563012080190840879),(719,1139547611231699127),(721,1139547611030438069),(728,481918149437308975),(729,18777373921608059592012769921887248418),(730,13724918087124272185396),(731,13724936101522781667380),(732,274752016017104934),(742,1117027414004564148),(744,1135041812513849524),(745,1135043461982617780),(749,4612231007314788229180),(755,9335174030110165246157),(756,626472924476498170810286432303),(773,139104396075184),(774,14351864145614343323654),(775,12953428139),(776,14499438098204019736582),(777,128656552321179),(778,14315123789751604543522),(779,2312442300355490579888528234397714),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,3318025),(784,837768498281513018),(785,9335174031210213556381),(786,1139543212648358057),(787,133605830836370),(788,14794739135668052885538),(789,3187043),(790,3187015),(791,102816082608267),(793,8117382631936224346265),(795,8965991420965225054342),(796,3186987),(797,873798944836411558),(798,684594426722836528),(799,20605488388510002600252167781001789506),(800,11326598117525976858630),(802,134156727894237),(806,873798944836411561),(808,3350845),(809,80273610948709),(810,2028448957264014187361744988487686),(811,3252597),(812,14647165200672710262850),(813,14942313105852063088706),(814,15052993570294320398402),(815,1035908187906162790),(818,3187019),(819,32039338462675541940060166),(823,1089951383434608754),(824,1080944184179867760),(830,1139540460379217979),(832,139104932790453),(834,702641815480746012),(835,1116972981198831736),(839,1053922586415644778),(840,68723436568605),(841,15705358563),(845,136355079839911),(846,132507057856705),(851,134156727574675),(864,684627416971264024),(865,8707921672960638042284),(882,5838954521),(883,139104530170037),(898,139104530301109),(899,136905372827879),(901,819735405792378934),(903,837749804301860922),(905,864771402066083904),(906,30790016974873),(907,66524144877593),(908,134156727894228),(910,98967590600790),(912,80273610948704),(913,170160459558587824708729868625326983553058),(914,64080595611984007657504902),(916,2454431560583041301546289728946210),(918,8633918497494601662635),(920,139104596926637),(922,63227824889881),(924,20106601897586841678289148997976522786),(926,1135006073687965820),(927,1135041812513890484),(928,1135044011537268916),(930,111611974123661),(931,96768768688267),(934,18777373921608059592012762774524723234),(936,116009685147786),(937,58337386208482036852465718),(938,1062978718233125003),(940,102816082509963),(985,5838921757),(986,133605831123122),(1015,1035926881885814886),(1017,139104932995265),(1040,783705507583754289),(1041,13429788191944845393964),(1042,8855301942176215605295),(1043,6980165667),(1044,481917598943272977),(1045,1117019159009239136),(1046,483350),(1047,136351925075990),(1048,783720353071489158),(1049,12550815771),(1050,12483035163),(1051,544999334170386520),(1052,1080990364070625377),(1053,139104933011672),(1054,2028448957264014187371642338213922),(1055,6174687261),(1056,15839617219),(1057,35737819283481),(1058,1058448728514674830),(1059,463901001410535466),(1060,12549709851),(1061,1116971880479072353),(1062,133603213631638),(1063,100617059221639),(1064,100617059246215),(1065,133603213631658),(1066,62126769504303),(1067,1080949679992873053),(1068,5838954551),(1069,100617260572819),(1070,12282380311),(1071,483342),(1072,481917598943272974),(1073,8965991420966902775942),(1074,1135039612953886924),(1075,788210208736362582),(1077,3691192334),(1078,139104596893867),(1079,139104396075240),(1080,517972787932577842),(1081,1139547611231568050),(1082,1139543212648317130),(1083,80273610948694),(1084,1134987379708313724),(1085,98410317701146),(1086,16980418780),(1087,100065961238662),(1088,1116998272918667321),(1089,1040432131183337622),(1090,136351656386614),(1091,1121529912374952103),(1092,1116998272918749241),(1093,2434136757675242939008448914014232),(1094,14315123807345938333762),(1095,2072805),(1096,106115422896301),(1097,102816283844747),(1098,12550815883),(1099,6899852479376994861102),(1100,1058448728581857446),(1101,16174817455),(1102,1139547611231699122),(1103,1094504467595583658),(1104,9298280537558256320614),(1105,9298028305192797995054),(1106,1139547611231748312),(1107,1121524407836917846),(1108,626472924550663518750707679400),(1109,126457260597382),(1110,1040432130981970062),(1111,1134992872366907451),(1112,68723839205405),(1113,842269348726947979),(1114,15503745190),(1115,614054529363309102598229131288),(1116,783706608773414958),(1117,1053905541636317280),(1118,116560246309013),(1119,10469769243),(1120,138555110088899),(1121,102816149790859),(1122,132502963691687),(1123,869295345141883022),(1124,2040037),(1125,16644874457),(1126,102816619372691),(1127,132505715417264),(1128,136351119515694),(1129,16912711773),(1131,16443154528),(1132,35737886384145),(1133,6494024117452704669832),(1135,129758144340138),(1136,626470506403817828721353949353),(1137,9187577558970112794791),(1138,16616688732438838669006218255830958086),(1139,2028404384168011861222355525255174),(1142,54407565543407564495143048),(1143,977373487780929670),(1145,8633913992245169733770),(1146,1116976274834137143),(1147,9150422825756194070571),(1148,1094503917571096746),(1149,463901001343385614),(1150,563016481593065532),(1151,66524816007216),(1152,544997684231733304),(1153,1139543212648317098),(1155,134705007132828),(1156,1080916691489529873),(1157,16980344949),(1158,1080947483117101080),(1159,131951059804246),(1160,517967838720778295),(1161,79172421296214),(1162,79171280035855),(1163,16979501149),(1164,96218677321870),(1165,517946946456313882),(1166,517972787932512298),(1168,1090003058870198289),(1169,16175136817),(1170,1080949682140356636),(1171,139104932823253),(1172,1080959577744744497),(1173,70730646769417284110114830),(1174,563012083009683516),(1175,12282150963),(1176,9150449786876590481433),(1177,7084252354570109820987),(1178,1026942225639629000),(1179,70125667395848190443806784),(1180,8855301946026721869968),(1182,7084387452663326171179),(1184,4169450606049607680039),(1185,2535600816102142132265419658395682),(1186,601675432936124829964601581606),(1187,1094477526070509718),(1188,8966176068551893532811),(1189,76473450479740094625972418),(1190,1035875196986581031),(1192,819750799357165583),(1194,5838684185),(1195,1094498968359362743),(1196,100617461874835),(1197,563016481593032760),(1198,68725986967626),(1199,68723839270941),(1200,12282380423),(1201,1085497268072095913),(1202,563012083009732682),(1203,136905372786864),(1204,12953297049),(1205,6174621755),(1206,247614305056154502556540813318),(1208,134702725243050),(1209,3959660566),(1210,68725986902042),(1211,1099011914909311159),(1212,129207784259723),(1213,2069053394179905602635720538259522),(1214,237590),(1215,6510280733),(1216,5838921754),(1218,106114214731921),(1219,14831853656),(1220,1035925232752582790),(1221,1171478),(1222,68727262249057),(1223,68725987016733),(1224,132506923409578),(1225,5903647236803349586055),(1226,100616656593031),(1227,8389402712),(1228,48384350666807),(1229,1121515062860415036),(1230,1080963975791517750),(1232,623997044361407791260415459495),(1233,544983387359035417),(1234,15089828501748159987722),(1235,16174817449),(1236,16712007769),(1237,134698563895388),(1238,123617277192009961460531234),(1239,14563418204),(1241,1035928531555958952),(1242,3959832618),(1243,14161469587),(1244,134697892593714),(1245,136904701575337),(1246,1121523315976364201),(1247,1121529913046130869),(1248,47832514355250),(1249,127008760971399),(1251,1094498966815785107),(1252,1121530463808970968),(1253,131953610326070),(1254,1121529911972389045),(1256,16712106073),(1257,16711065705),(1258,139104933011692),(1259,1237006),(1260,1121529910025527388),(1261,297140974714950986839901093940),(1262,139104932831445),(1264,132506990280809),(1266,8670996651920387014850),(1267,11878801464),(1268,132506989371448),(1269,810743601982406702),(1270,8965919329282165276698),(1271,1171482),(1272,9187577554025263325362),(1273,11878801468),(1275,5838921742),(1276,68727597441077),(1277,133603213631642),(1278,63228093325338),(1279,109411541114962),(1280,63228093325341),(1281,2029367053930761338907),(1282,129207784521837),(1283,1581105),(1284,7158129430352400441490),(1285,12281339927),(1286,119304729845785),(1287,544999332492271641),(1288,2535581007851665260734022372622370),(1289,252561531298705554139634548742),(1290,10402586679),(1291,1085496718383251629),(1292,8389279773),(1293,12550619187),(1294,12549775387),(1295,68725651284021),(1296,139104396075228),(1297,9335079443521531822237),(1299,136904701657289),(1300,563013732679901276),(1301,134702725243034),(1302,16644776141),(1303,112434676561689027271131220),(1305,127005875314838),(1306,1000292125438272184708288053282),(1307,127558852821063),(1308,106114684526737),(1309,132504104468625),(1310,1237018),(1311,102815746990219),(1312,129205166907531),(1313,117269494144196338226946082),(1315,68723839295536),(1316,1135039063264878779),(1317,129205167038618),(1318,133603213631654),(1319,1139531660124684344),(1320,2150183021712667094620374800023562),(1321,1139547611097555175),(1322,8560329705972183711912),(1323,63227757641747),(1324,132506923581645),(1326,1823994135250690054),(1327,9187505488733100589209),(1328,1135041812513849523),(1329,136904768397491),(1330,136905372664009),(1331,9298280542512233480372),(1332,68723839295544),(1333,139104932921525),(1335,139103993299117),(1336,139104932823221),(1337,8929066404873380454570),(1338,1089973926376145066),(1340,522480785875066962),(1341,842273746773524627),(1342,102816619602074),(1343,1269782),(1344,136905372663977),(1345,623997044361407791259610415304),(1346,122105197422654854925770786),(1347,14563647585),(1348,1049465722005545110),(1349,819754099772031030),(1350,136905506881717),(1351,1094503914618151085),(1352,16980541533),(1353,3691200537),(1354,1121529911972421813),(1356,139104597450925),(1357,5050884557558932928389536868130864),(1358,8966153550553756844200),(1359,50583037992975),(1361,626472924403071551763662782617),(1362,1269774),(1363,8670987639222433071242),(1364,133605831155925),(1365,32040223946946570214768650),(1366,9187564044322335940742),(1367,792729752825897095),(1368,129205167055002),(1369,76473745672681269380055234),(1370,1090000317876617386),(1371,1085463729074946190),(1372,132506990256273),(1373,132506923147409),(1375,12027736551604970209352),(1376,121509726724252),(1377,96768768655375),(1378,14564352146),(1380,1121530460586778732),(1381,12953297041),(1382,1121530463741853863),(1383,20771621605574722358532351492748804162),(1384,170161124192880507379636700403379150061634),(1385,20771621605576233774097320007290265666),(1386,136905372786904),(1387,1094477525197996179),(1388,8486322025257252274310),(1389,71032915207958055708082318),(1390,32039338462675541940101126),(1391,1044962122311000233),(1392,14564352151),(1393,133603213615274),(1394,133603213394067),(1395,990879889489027212),(1396,31339772698638),(1397,819735406262214710),(1398,1121529913046163637),(1399,1040428282691272873),(1400,12550750355),(1401,237582),(1402,91812442529806),(1404,132506990272685),(1405,9297667978737956421706),(1407,873796744135131270),(1408,8966135548799832473746),(1409,16616688737389691836617105506075492358),(1410,127005875363990),(1411,7158124910807975280774),(1413,130306960687260),(1414,522480784532529207),(1415,1876088),(1417,139104060088499),(1419,16174817453),(1420,1035927976296177703),(1421,1121528813870399654),(1422,14942159969718018203654),(1423,139102986543277),(1424,517973337956999210),(1425,4243237584543737667631),(1426,563013732679901244),(1427,136904030486741),(1428,522480785875066930),(1429,136905372827849),(1430,1139547611231772898),(1431,129207784546474),(1432,136905574211810),(1433,463901001410535438),(1434,48384350765111),(1435,702630267789516861),(1436,7563957791726800871560),(1437,1085496717980573866),(1438,131951865233435),(1439,7584006161),(1440,8929021365024385925136),(1441,8929251051358054056050),(1442,8412584591307564245134),(1443,564559297937638673671957897362),(1444,9298276039463032750258),(1445,8412526042313250930856),(1446,873801143859667114),(1447,873801143859667117),(1448,1139547061408850093),(1449,1139547061408858292),(1450,864790096045736000),(1451,58035339234529919429312576),(1452,105562780868672),(1453,824256599484997767),(1454,8523143442064859005063),(1455,1094503917571063974),(1456,1094503917638443174),(1457,1080969473349656640),(1458,127008760971335),(1459,8338793110309358428224),(1460,14832787602),(1461,6862977020473640075402),(1462,139104395583661),(1463,1139539913509134509),(1464,1139539913509036205),(1465,102816082665626),(1466,138548934877277),(1467,837748703112208442),(1468,1080966174814773306),(1469,102265051127866),(1471,1135007168165814326),(1472,1090003060883603553),(1473,1117024658647875681),(1474,8486321992267675230262),(1475,102816216883354),(1476,684626315781611544),(1477,1139544862251368620),(1478,76473561182699992212930731),(1480,1058470170803527855),(1482,1040428282691043463),(1483,792729753027223687),(1484,96768768532615),(1487,1085496717980590253),(1489,134702725243019),(1490,130303873360038),(1491,70729023428980979902275750),(1492,544997684567400496),(1493,4464621031976145002543),(1494,134705611301043),(1495,1121528814205984944),(1496,139104932954293),(1497,136905372336297),(1498,139104597450987),(1499,1099011912291991708),(1500,486447590205251631),(1501,1121523315976298665),(1502,75264229494205887253414082),(1503,111612913737874),(1504,616555801939071663091001532552),(1505,517972787932479526),(1506,15368659031),(1507,10201538649),(1508,16644243545),(1509,1085496714558021774),(1510,134702456807590),(1511,8597088058640507715724),(1512,1053925882802675799),(1513,1089954680358510679),(1514,12953444525),(1515,96768768655499),(1516,1089973376687440038),(1517,9150449805020680085568),(1518,1067447679351627914),(1519,76472675432724834878128272),(1520,128104850071694),(1521,15570501721),(1522,132506721984657),(1523,16711983256),(1524,7158178969947227742342),(1525,1974501),(1526,75264672202539662455619765),(1527,7969808679346547925128),(1528,16617053857906804222925970537476907014),(1529,1080994218401956011),(1530,14564303000),(1531,1260133677798936866936261169511950583194779682),(1532,517972787999858726),(1533,1139547611231772903),(1534,599232499111751435999570624679),(1535,16175112368),(1536,12282093703),(1537,9187577558970112794774),(1538,9150666051479267508390),(1540,2089335803481178208168573667459078),(1541,1121523862846480534),(1542,133602945179814),(1544,4624869764775942602002249773301894),(1545,9150611980242568675448),(1546,1116991675178483832),(1547,133047350132758),(1548,1135040155125456982),(1549,139104395591853),(1550,85772310077578),(1551,792729751416569992),(1552,132502896615595),(1553,102816283811987),(1554,139104395952301),(1555,63779392733271),(1556,132504641470633),(1557,9335169527061702672557),(1558,8966153550553756868782),(1559,124806650757288),(1560,8412557571359201657000),(1561,564559297457987292910505246854),(1562,9298249016208954138736),(1563,106114617532583),(1564,2028392006581302911773276692037642),(1565,247610677466957843638193053736),(1566,11695686131284848214050),(1567,12953444521),(1568,111612980969628),(1569,544999334170386488),(1570,1058452577610760367),(1571,1094498966211616915),(1572,12953264273),(1573,788223404419457159),(1574,68915893003520062491336849),(1575,842270998262898835),(1576,102816619511955),(1577,109413689245831),(1578,133603213631623),(1579,8412557571358731862166),(1580,8412557571358731853959),(1581,7969817682696907849863),(1582,72544293951494368339001514),(1583,9298262511619103187123),(1584,824254950485901447),(1585,9298240006267967250602),(1587,127005875388591),(1588,8523422685585472848022),(1589,9298280542513910939817),(1590,132506654736553),(1591,66526963794007),(1592,544983387358937113),(1594,810742502202212376),(1595,100617059377302),(1596,102816082665619),(1597,68915929865476964667949194),(1598,139104933011688),(1599,100617462005907),(1600,75264524642109965081100456),(1601,12215058455),(1602,1089954680828477532),(1603,702641815480746077),(1604,8412526040113757782109),(1605,98967590600800),(1607,102265050841115),(1608,102264782405655),(1609,564555065922452710034360025104),(1610,9150620988537844391975),(1611,73148645811492583603830831),(1612,13087752347),(1613,35738154819601),(1614,47832514355238),(1615,136123914136696357036982884273683326713862),(1616,1139544311555645621),(1617,6124994650490130194503),(1618,94011465785382),(1619,62126769537071),(1620,8412557571358731714695),(1622,14905496164052754554914),(1624,1103488573884522677),(1625,1237051),(1626,12282380347),(1629,76170148775871153234411665),(1630,616566986015761329823841534105),(1631,3154296849),(1632,1121465033202303036),(1633,1121465033202040861),(1634,1121465032463843357),(1635,4612194984015730008111),(1636,106114617442449),(1637,1099011913835569335),(1638,106114483224721),(1639,1067448230181216398),(1640,792729753027199111),(1641,3959808017),(1642,1171515),(1643,100616455266439),(1644,66524816048153),(1646,19940793260981850140194676532354359330),(1649,810745251450986582),(1650,1085466478122491990),(1651,123315045737123898500644930),(1652,127005875183751),(1653,837770148085809267),(1654,127008761045127),(1655,102816485163155),(1658,123617129618052973334986786),(1660,6899789433930282745942),(1661,5903665253400882323595),(1665,7969817686545534189703),(1666,8633913992245169700999),(1668,136905574195431),(1670,9187573052624927580329),(1671,9664602198),(1673,1085464274400985130),(1675,8389328982),(1677,132506923163821),(1679,1040455770549117094),(1680,1098977826827378841),(1681,65288709594695068021751942),(1683,139104933011676),(1689,9187523509178924023961),(1690,75264524628587072376348825),(1691,626472924403071551762119073945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a0dcc59f0085 0x14d430e83e50d06 0x12f42d882a71772 0x1c6c3e781b90fb2) (w 0x1dfc0fd85730be6 0x6e60d6826304ca 0x1a0c3ec84bd0549 0xd34379861d01ca)) (q (w 0x99413181b906a2 0x1f5434981fb035a 0x1c6c3e787d30186 0x30e2b985f30efe) (w 0x31b438e40e594a6 0xdc41308baf0ace 0x1c1a0d6c51314d6 0x132c4de871d0ace))) (q (q (w 0x6b41a886f30bd2 0x13742898a6b01ca 0x30e021877f0186 0x116432e84910971) (w 0x140c20285ef0c3a 0x151c2be840b09fa 0x1bcc31184c90d86 0xdc41a78351069a)) (q (w 0x1c6c3e887cf0f56 0x1f4c3e6877f0f5a 0x1fc5e785ee81cb 0x103c22c824b0d52) (w 0x12e40f9822f0462 0x132424782cb0a82 0x3942b089d50c12 0x9a411e87cd0efe)))) (q (q (q (w 0x13e2072c0c30fae 0x7144dd81ad878a 0x171c165871d0a32 0x1dfc02186050c12) (w 0x7140d6847e8373 0x17bc38e85c514be 0x1eb43e88a6b0bd6 0xe8c5118926835b)) (q (w 0x6e42af81ad0a32 0x1f441b883510de6 0x6b6021877f0f5a 0x14640dcc9a90971) (w 0x1584304848f0596 0x1f343bf80e5035a 0x18c06187d704d2 0x39601287970262))) (q (q (w 0x1874157868d0859 0x9240ec8051036a 0x12f41b9853510c2 0x1c6c3e787ab0fb2) (w 0x16ec25a41ad83f6 0xd3c1a681ad036b 0x1f443e9869306e2 0x9a42ea85f30f5a)) (q (w 0x1c720d6c7d50fae 0x17a426589bd0a02 0x137465383510de6 0x10c06187d7035a) (w 0x6a45ec42198efe 0xd4437985e90492 0x137410c81a1194e 0x3943ea81fb035a))))) (q (q (q (q (w 0x18c06187d704d2 0x1e5c021877f004a 0x11ec2f740258262 0xcd454240638a32) (w 0x3960de8bd88187 0x4c60d480e1060d 0x45e054811702c5 0x6b628982851365)) (q (w 0xad210cc9970f51 0x120c59a423f8c82 0x1ddc18a8c9c854b 0x207a153c4950f52) (w 0x12e415382af892a 0x472153c25d0352 0x265c40f42b58056 0x10ae15182fc8597))) (q (q (w 0x29fc1a244b58352 0x221407b84b50983 0x2702280c25d054e 0x1ea43bb83151436) (w 0x27dc3ba4557932e 0x2644fb870a8b3f 0x167c2ab813d0276 0x2f740b0455780fe)) (q (w 0x34c2c28c790b57 0x2642078687102e 0x9b40c945b19186 0xdbc1b8830b0622) (w 0x16c409d868684db 0x155c23188c30132 0x23fa2abc17d0a02 0x2144fb45b184ce)))) (q (q (q (w 0x17a64cb87770b9f 0x76c2f485cf1109 0x164a2abc5570c63 0x23fc3bb46418836) (w 0x19b613089970f52 0xc4433aca5d0325 0x19b416546839302 0x186c09789808597)) (q (w 0x20404184070cba 0x1f143fe873713ee 0x118c230845b110a 0x91a2abc5570596) (w 0xd1c18381f30352 0x5ac0b6812301c2 0x18ea336c267048f 0x28fa434c009038e))) (q (q (w 0x237643c88d58422 0x21433648e990d2 0x23a4478c1db11d7 0x23a646689970f52) (w 0x2334428899711b9 0x76c130824691bb 0x2374482c1db010a 0x235434348dd91d2)) (q (w 0x118c478886911d3 0x233442888e891e3 0x1e9c474c8f1120a 0x155c46688dd08c6) (w 0x287417c455782fa 0x241607b898111e3 0x247e351869f062a 0x1ae449dc463132d)))))) (q (q (q (q (q (w 0x1ae22abc5570d76 0x103c40c491f923e 0x253e04c825e927f 0x254e1a3823102c1) (w 0x25be3bb87b30e05 0x263a4c1c7b30e01 0x1ea43d386ed08c6 0x26a649d896e933f)) (q (w 0x26c638087b30ee9 0x27162ab81711352 0x1fc182833f04b5 0x48c0b4816b01c2) (w 0x9e46188342939f 0x23412f825b037a 0x265c40188790422 0x277e42888cd08c6))) (q (q (w 0x84404689f304b5 0x207c380868706c2 0x277e466885113be 0x278e0d481f3049d) (w 0xd1a4f9c3030696 0x28962c289f58466 0x28c623188d30971 0x9941318a1f116d)) (q (w 0xbb408388b106de 0xd8425389df03b6 0x5c4518881f0e02 0x28c620d8a1893bf) (w 0x27144cfc9df133d 0x9722abc55702e2 0x277e13089c58132 0x24163b388891209)))) (q (q (q (w 0x12c04f83c30071 0x5b407a80f10c32 0x225a01cc61f02d6 0x2140ed804b90a2) (w 0xdac1a381930072 0x41c47e803986be 0xb043d7871f0fbe 0xc7c1a282c30fd2)) (q (w 0x16143f3409f8646 0xdc42a3857704c2 0x41c01c87990bf6 0xb043d7871f0fbe) (w 0xd1416187e90b52 0x1e64191831f0d56 0x16a42f185df0fd6 0x1fac1a282c30fd2))) (q (q (w 0xfb411587388073 0x8ae4fc85fb06e2 0xd7c0c983e708b9 0x1f7c191809f0456) (w 0x16a44fc87af0e3e 0x27e1a282c30fd2 0x23640ed804b068d 0xe41a282c1013e)) (q (w 0xe63cc86ab0fd6 0xa8c3f485a90c81 0x1c8407e830518aa 0x241401c813d0276) (w 0x5f42ab87ed0fd6 0x1bd4444895e8097 0x5a204fc7ed0f32 0xc1407083c3917e))))) (q (q (q (q (w 0x1f9c4f085de87db 0x12a42a384670456 0x17f42fd832304c2 0x16a44af89f906e2) (w 0x1f7c1f682c30fd2 0x1bd41b087af0e3e 0x1fa2115c7ed0f32 0x8ac04f445d93da)) (q (w 0x155c3f5804b02e2 0x2a2c28f87708097 0xdfc1c18456813f 0x90c12e81da88cf) (w 0x12a6130807f0352 0x8fe0c380bb047d 0x5a40b684a91405 0x2645ca455781ee))) (q (q (w 0xe3e1c7804a8aef 0x2f8441c81b303b5 0xbf42f789bb0a3e 0x1fc30fc99708b2) (w 0x23240b8810313ee 0x1ce607b82a30096 0x1fc20183a508a9 0x17b43a2845913ee)) (q (w 0x1ce406c82e702c2 0x1ce607b81710096 0x119c0c186ad0ce9 0xc4450180850112) (w 0x76c17c816902da 0xa8c07b8739040a 0xd741af8171068a 0x1ce61c7834703e6)))) (q (q (q (w 0x98413a8bb30ee1 0x18a4323832906e6 0x1da42ea810703aa 0x99c12549e18e12) (w 0x8140ed8951148b 0x2a1c2f682e70206 0x7cc39c869f13c2 0xe3c1af835d068e)) (q (w 0x12c4648171068a 0x9c61388372871f 0x25440b547398622 0x9c015825f14a7) (w 0x294a013c123067e 0x2a2c0138343040a 0x27f43b940278246 0x47401e80270b7e))) (q (q (w 0x2a1c2f6816901c2 0x52c50a870b092a 0xe3c091813d0276 0x9b2013c04b02e2) (w 0x1ce432e865b135a 0x265c230845b080e 0xe3e61e836484db 0x24fa39cca150eed)) (q (w 0x87c12e81030502 0x183430a875b0352 0x1fc041808505fa 0x4cc09783110616) (w 0x1f240b482f902da 0x1aec39d88031002 0x1d6e15180f702e2 0x106c49fc4591669))))))) (q (q (q (q (q (q (w 0xafc173881d0bda 0x1ce43bb83450eb6 0x30c2013c04b004e 0x2c140de83ab04f6) (w 0x3840ed8307139e 0x23240b58169010a 0xc1a3adc2c30246 0x265c07e8459056a)) (q (w 0xad6466875b002a 0xad44e7ca3d0609 0x5c4091813d0296 0x296e04b8918856b) (w 0xc1c0f489531861 0x17b42f58111022a 0x254c0034a6d9192 0x16c0b04a77932a))) (q (q (w 0x29dc0c78a97868e 0x29b462f839501b6 0xd1446688c9056e 0xad6013804b056a) (w 0x21e407e875b0609 0x21e2550c8cd027a 0x317c06d8a77152e 0x233446482b714da)) (q (w 0xad435d8aa1068a 0x9e0258171004e 0x1ba215ac4c5165d 0x2a860b484a701ee) (w 0x2a122b1c5630a85 0xd846604abd8616 0x2bde4c086e9158f 0x2bda57ec9810dd1)))) (q (q (q (w 0xa4c5d94aa19542 0x12c0918aa095ef 0xfc08e4aa1804e 0x1ce655087389613) (w 0x5c0ed82110d09 0x18540c9860d066a 0x2a8637186f70dde 0x7544fb835f06ba)) (q (w 0x2c4646481031982 0x5b4188830b1541 0xd1c588821f05f2 0x3dc15182bf058e) (w 0x2b1c1a28133025e 0x164a550c98111a6 0x11642f685a71436 0x1bfc20d8b11898e))) (q (q (w 0x234c55080f7158e 0x2c561098c4a9543 0x12c01387391541 0x1ba41b08cc28e73) (w 0x9c025873916fb 0x17b239cc02712de 0x27f437f496f9372 0x194660836110a6)) (q (w 0x233409188d3027e 0x2e4e22c896e971f 0xb0c37f841b132e 0x33041b083450546) (w 0x63c01d8c5a972b 0x17b462f8395088e 0x234c5ca4b9b919a 0x4c41274b8f971e))))) (q (q (q (q (w 0x14c127413182da 0x48c4fe4b958352 0x21e25cec2c3103a 0xc141a180fd00ca) (w 0x234c5ce4ba1919a 0x2e745c78ba0973b 0x28043814b9d971e 0x27ec5d0c81d11a6)) (q (w 0x1ce45c7cb8f173a 0x187a013c04b004e 0x76a39ccb570132 0x1a8c39c8b57997e) (w 0x2d5239cc75f01ee 0x1c4c10580610c3e 0xa8c53f83470e72 0xb1c3af80f713b2))) (q (q (w 0x4740f780448c3f 0xe6406d80050192 0x17bc17385d1059a 0x1e9426384590bda) (w 0x1d7c07b87a90c3e 0x29fc1a287a9092a 0x187e0b8875f01ee 0x1ecc376473982fa)) (q (w 0x12c3af861f173b 0x2a5c389461f804e 0x29b462f80db14ee 0x23343ce82b70eb6) (w 0x2e8c4a98b548eb7 0x17b438981e9027a 0x44408680fd0bde 0x1d6c46683050606)))) (q (q (q (w 0x1a8c30f804b02fa 0x28043d2475b804e 0x5c437684a70586 0x224c38949538f52) (w 0x254c182834501fa 0x9c30f875b119a 0x187e65f874a804f 0x235430f475b81ee)) (q (w 0x44465189988c3f 0x7ac5f085ef08b2 0x2dcc6458cd1037e 0x187c390875b0132) (w 0x7ae07b82bf058e 0x106c30fcb9308a5 0x1aac0f587e90eb7 0xa8c3b380f703d7))) (q (q (w 0x3dc2608767142a 0x9c3b3804b02fa 0x254e07b83c28097 0x9c3b3804b02e2) (w 0x1c8444b8a3e8097 0x1e6447581db10a2 0x5f402588cd004e 0x1fa251fc0270d56)) (q (w 0x29b63f682c31462 0xd1453bc0e114fd 0x29b637a8a6d060a 0x9c51f8a9782e2) (w 0x260452940278096 0x8bc1a381230097 0xb9c1ba81ed0206 0x12e422c85ef0bda)))))) (q (q (q (q (q (w 0x40a51fc8d31192 0x11642f682e7187e 0x114a529c8c90972 0x190c22c860d017a) (w 0xb4c173832b0bda 0x76400e825d168a 0x1fc02681a90306 0x260417e82f908ce)) (q (w 0xa8c1b480f713ee 0x294a05ec8c90baa 0x2f43748777094e 0x5cc0838a3f17aa) (w 0x166427b40bd82ee 0x202c45086439a12 0x21434b4a3f9032 0x12e2529c7b313ee))) (q (q (w 0x31bc3804b93910a 0x2e4c0b988d30f66 0x2f605e817311a6 0x2bca5d7ca5303b5) (w 0x2ebe5d786e912a2 0x8a25dcc8331301 0x5dc5dc869f1136 0x5cc0bb80bd175e)) (q (w 0x8a61488bb2817b 0x17bc58b851f1861 0x1bf45008814975f 0x1a5c50086b69773) (w 0x11645d78bb8979f 0xb0c46484b9081e 0x2f765c38374975f 0x5cc1618baf179d)))) (q (q (q (w 0x2e8c0064baf82ee 0x2f3e09f83449747 0x17bc2f681e91746 0xc1418188910222) (w 0x2ebc46488cd02e6 0x9c05e817311a6 0x1c04518881a975f 0x2d2a518c4b908c6)) (q (w 0x76c5ea88c7168a 0x28c2463c07f010a 0xb0c5d088d30586 0x118c4be87009463) (w 0x234c18280e10972 0x2f40b98baf1462 0x118c40b40bd804e 0x190a518c4b9081e))) (q (q (w 0x254c3b346438a26 0x9c0b980bd1743 0x1f844638af2975f 0x225439048c7856e) (w 0x231c466830501fa 0x2f437a86ab175e 0x9e013817302ee 0x76c05ec0851489)) (q (w 0x2f2463c1f3040a 0x2f840dc40bd83e6 0x2782522c07f0373 0x33044fb835f06ba) (w 0x2ebe28d84f893c3 0x2f40ed8a4513c1 0x231c46482bf0206 0x17b42218a60918f))))) (q (q (q (q (w 0x123c46389af13c3 0xc440448674918f 0x5a417c816d06ba 0x87c10281db1982) (w 0x1ab434c86a50546 0x22452e46758d3e 0x26040dc81db14c3 0xd7c1ae819300fe)) (q (w 0x40c66081d513ee 0x1a6435288c9057e 0x1a7c07b86750d5a 0x19d63ad86b68373) (w 0x1a7c07b82a30372 0x2d5a0dcc8c7091e 0x29140ed475b840a 0xafc08180bd13ee))) (q (q (w 0x1ddc07b875b1192 0x131c22c89e08eb7 0x1aec07b875b103a 0x123c39c81b90eee) (w 0x9c0be814f068e 0x18c610286308373 0x2f1460982811461 0x4da39cc2cb08c6)) (q (w 0x218c39c85011732 0x123c0ed89af0422 0x53c1a3863102ae 0x6e4460817d004e) (w 0x4de07b8cbf057e 0x218a318c4a913ed 0x76c10882a70132 0x4dc44282cb0bd2)))) (q (q (q (w 0x5f40a783471182 0x9b209bc1b9004e 0x118c3e287fd0e6e 0xa9e03f85010596) (w 0xb2e4e083150b3d 0x118c26342a7854e 0xb2a280c7a70f4a 0x140415381db010a)) (q (w 0x123c09b8b9301ee 0x4de0dc80270546 0xa9e07b831505f1 0x4dc3d48777103e) (w 0x6e448f82a30372 0x4dc0b884b2826f 0x53c1a24137804e 0x4dc165c4b30373))) (q (q (w 0x110c62f4137804e 0x9c09b81f70a03 0x167e23188dc83ef 0x1e9c23188e90d71) (w 0x4dc0b8899708c6 0x1aec2cf881e8bd3 0x7dc0b881370bd2 0x4da2cfc1370582)) (q (w 0x7dc2cf817d133e 0x12ca09bc0270596 0x9c09b81f782e6 0x5c40a781ea826f) (w 0x9c09b80f70546 0x7ac09b895283d7 0x76c0e3889683d7 0x53c4758307068e)))))))) (q (q (q (q (q (q (q (w 0x17b40be86ab0222 0x1d9c1608501152e 0x9c09b879903d6 0xb2e09b890483d7) (w 0x8ac0b8814f0071 0x1fb40f587eb0596 0x2e8201cc027026e 0x4dc01c81b907da)) (q (w 0x9e01381f7004e 0x11fa01cc4650d91 0x17ac21e81378792 0x9e412d41eb8bda) (w 0x1dc1d141f7840a 0x23d416e86c48597 0x23d449886c885bb 0x10f61068b3a87db))) (q (q (w 0x12ce13f81bd04b9 0x14060d3800d18f5 0x53c5388d270599 0x190435b459f8276) (w 0x2f441d86748bd3 0xb3233ac2a303b6 0x9c34080cd1076 0x3dc05e869e8e73)) (q (w 0x1ea05ec1db0cea 0x34c10d81610abe 0x182416682330016 0x2f41a346759a4e) (w 0x1d6e22c8171017b 0xb3445e80c90239 0xfc2f6883b0b8a 0x25b42c948978d02)))) (q (q (q (w 0x1bdc37186ff118f 0x5b409381330112 0x164c3b948dd82d2 0x76c46e80f70896) (w 0x12c41f085bb0b4e 0x21b42e282330c12 0xa8c44783470206 0x23d62e786a291d3)) (q (w 0x167c3ad89058ebe 0x23a23adc1db02e2 0x1d6c0be88970e72 0x1164013868108c2) (w 0x1d6e4bf86e88e73 0x9c091859f1302 0x247e2dd871891d3 0x288c1c68013059a))) (q (q (w 0x156429246758cea 0xe1c00781cf0436 0x288c2f5838d0012 0x6845388bb10b8e) (w 0x11ec23c8675033a 0x5c44478347017a 0x19d64c38608817b 0x225c08149318466)) (q (w 0x2c2c4ea48978d02 0x2c2c5d8499f9a4e 0x24c444b49af94e2 0x157c33a4897911e) (w 0x2c52f86758436 0x24c44d782cd0026 0xd1c44b8479133e 0x237a44bc027111e))))) (q (q (q (q (w 0xe343498a5f0abe 0x16ec63e87190a36 0x5f246fc8c908f2 0x23a401380bd112e) (w 0x5c447a40bd8e72 0x76c05e875f173a 0x5c42e786aa817b 0x1ce63b389530ece)) (q (w 0x21fa05ec1db017a 0x7bc1d1811d0012 0x100a44bc5ef0a46 0x297c00483871062) (w 0x14042af853b112e 0x52c11985c50436 0x223c53886090c0e 0x6e41a28343112a))) (q (q (w 0x112c244414b82e2 0x18240b4848f1063 0x30458485010466 0x2254091813f018e) (w 0x135c34083450686 0x3409f489788b2 0xe244f248e98022 0x26043b348f58a7e)) (q (w 0x2c24280893112a7 0x48c44783430d02 0x225409f80c1018e 0x24c433a49af868a) (w 0xd0c4d78a5f12a6 0x4fc0098123111e 0x5f444b8345112a 0x2f601380bd0296)))) (q (q (q (w 0x53411d85470af9 0x1ab41c7414d868e 0x21416d818303b2 0xdc412388550492) (w 0x17cc196814d03e6 0x20520a6c21f0286 0xa74412814d0c82 0x169c16182a303b6)) (q (w 0x8ee2f784fd0bda 0x3c1c4809b0805 0x18245118009070e 0x2d8a04dc5671656) (w 0x8ee464809b0476 0x1a6435682db17ed 0xdc4042846710aa 0x21435a86a302da))) (q (q (w 0x209418380e102da 0x30c40ea851f03d2 0x5c446481db0476 0x116c33ac5ef09fa) (w 0x1aaa44bc45908c2 0x26be3cc893191d6 0x5c401381db112e 0xe9c33a4897817a)) (q (w 0x38441c849108aa 0x147c0f483070972 0x17bc11d8c311376 0x17a211dc1711192) (w 0x5344e985e9881e 0x91c04286b4829b 0x214126414d829a 0x20940a686a30ceb)))))) (q (q (q (q (q (w 0x232404d81db053a 0x17a433a86b48137 0x169c2c381db104a 0x30c40f481e50bd6) (w 0x44418381a90136 0xa8c0b888c90476 0x5c40ed89af0586 0x26e05e8027112e)) (q (w 0x17bc11981e9034d 0x4445388609031a 0x25840dc8343112a 0x9c04d83050606) (w 0x150a04dc0bd119a 0x53610685611882 0x2a7a11dc28d1835 0xfa425b88dd0896))) (q (q (w 0xa8c13482470afa 0x280214ec4610586 0x150e37687a5092e 0xa7437e84971771) (w 0x13f42f685a703b6 0x8ec16184590bde 0x2cf22b0c2c30a86 0xb0c2a18169053a)) (q (w 0x17bc27e85ed0b4e 0x2bdc58480e108b2 0x23240ed85611862 0x11642f685c5117a) (w 0xa7432087e8853b 0xa8c22c85ed0b4e 0x85c4bc45438586 0x125c32086fe8ac3)))) (q (q (q (w 0xb0c15185e98972 0x17a233ac5ed0b4e 0x15ac25848398b4e 0x17a42d386050c0e) (w 0x2bdc41c8acc8bd3 0xa8c4648c3118d2 0x11e42f483070586 0xa8c01386750222)) (q (w 0xa8c4b745e98586 0x181233ac2c30fd2 0xed241cc56b1372 0x31a462c872107b6) (w 0x297c41c83070f62 0x5a4070867508f6 0x22fc20d8af300fe 0x17a43d886f50fd2))) (q (q (w 0x233446480270a86 0xb0c151809b02fa 0x22545e74543817a 0x2f4466809b0a86) (w 0x106c43987a48137 0x79452a40bd8826 0x1cfc2cc86430a87 0x229c68485ef05ce)) (q (w 0x2ccc3eb87d3076e 0x2141338765081e 0x214133824703b6 0x5241a343b783b6) (w 0x91c04282670b3e 0x1aa41338085076e 0x33120a4c1db02e2 0x22321dbc6f306c2))))) (q (q (q (q (w 0x10a41f1808705e2 0xefc244848b15e6 0x49c24b81690972 0x1c6c3e787ab0b3f) (w 0x1d9437987cd0bd3 0xf8c0448bf08c87 0x122c57984210852 0x125c25c83bf0912)) (q (w 0xb0c3ec8675824e 0x76c0a486f30c86 0x1e5c38d87cf0f56 0xd120a4c09b0f9a) (w 0x5c43548085154a 0x21da1dbc797076e 0x190e4668961112a 0x26c0ed83b70fb9))) (q (q (w 0x17a40ed43b78292 0x52c41cc6f30eca 0x5241db86430f9a 0x21435c409b8136) (w 0x3dc17c816d062a 0xc7c11181928293 0x2364125865b0646 0xdc42498491081a)) (q (w 0x22143ba82670972 0x1c243b0869f12a2 0xa8c0ed81490ed2 0x26c0b881db120a) (w 0x49c18a87008293 0x52e07b816905f2 0xa4c08143b78546 0x22143ad4873851a)))) (q (q (q (w 0x1ecc3af43b7876e 0x5241db88978dda 0x156440841498136 0x23ac35c43b7902e) (w 0x1a6446386b691bb 0x231e0428089010e 0x1a6407a8a5d1509 0x5b4123816b0d4a)) (q (w 0x133c1e088c70cda 0x169c2f185df063e 0x12e424784930c0e 0x76c46e84cf88c6) (w 0x123c48585928cdb 0x118c20d84b9118f 0x5c433687a70f4a 0x1c0433a881a8cdb))) (q (q (w 0x24163e287fd0e6e 0x1fc43dc872b0ce9 0x15ea3dcc80f0df6 0x203e20187f1874a) (w 0x321c03f86ff07ba 0x25be25c8247092e 0x25bc24b82690df9 0x156461889950972)) (q (w 0x241423182c116a2 0x25ea4b7c4d90586 0x15ec2ca83b9097a 0x1bbc37b86ff0836) (w 0x12e424b84930922 0x25bc5a947b98f72 0x76c48284630f72 0xb0c15b82a3004e))))))) (q (q (q (q (q (q (w 0x1bb433a87a492df 0x25bc3cd87110f26 0x524161866d03b6 0x52604d80270546) (w 0x19b635c840f076d 0x2d8c33688ff1339 0x86c2958559104a 0x18241a188950466)) (q (w 0x19b60ed81710372 0x209647f84a902d9 0x1c02318c63106e5 0x1cdc3ba896f8b3e) (w 0x25e60ed87c50ffa 0x99413182d9071d 0x23fc2f1836f0296 0x1b8c37b83150be6))) (q (q (w 0x118c3ad84630f66 0x76c19689790297 0x26c33688970eb7 0x131a336c149004e) (w 0x118c5c0889790ba 0x14e43138b6311ba 0x4ec119821b0ab2 0xd141a188950c12)) (q (w 0x6e60ed81710372 0x20c625c883102d1 0x25e609388dd892e 0x49c418497b8e02) (w 0x2796241845293c3 0x118c500c4b902d2 0x25ec18280e11463 0x26c0a4866d0372)))) (q (q (q (w 0x5c44984149804e 0x231c24441b983b6 0xa8c16187e90836 0x22fc336c9cf117e) (w 0x5243cc87390372 0x1bca0a4c1db004e 0x16c435481710b3e 0x1c6c3e787ab0eca)) (q (w 0x1aa20dcc7db0f2e 0x101432a47398b62 0x5240dc87cc918f 0x1aa204dc1db0136) (w 0x76c0a4879711d6 0xb0c32141b98136 0x5c437986750fb2 0x1c6c3e6809b0372))) (q (q (w 0x76c0a487ab0f9e 0x6841198a728137 0x2c10d8af08293 0x5245c585c7059a) (w 0x6e639683428293 0x190e28f82930b05 0x1502396c7fb1685 0x297a498cc2f0a02)) (q (w 0x1c64349838d0abe 0x17b463e84790a36 0x13642dd82bf0206 0x297c34082cc92f7) (w 0x86c2b2800f0016 0x27d426c83470292 0x8bc2e282388293 0x522522c3471532))))) (q (q (q (q (w 0x526522897b0ab2 0x1a7a321cd370c85 0x7c24bdc6b9062a 0x325401f82930a2e) (w 0xafc17e8c150352 0x12e20f8c7750546 0x29162f18917922e 0x34539c18b0605)) (q (w 0x3f46544a97800e 0x27d45a94a999192 0x223c1a281030586 0xe84258887c953f) (w 0x85c1d7439f873e 0x111c06f4aa5868e 0x125440c4b098182 0x2cee24a86ba9617))) (q (q (w 0x4fa5a1c4471179 0x2ba41264b5780be 0x2e4e13388d916c7 0x25ba101c0530405) (w 0x25be3e287fd0e6e 0xc8c18f8223071d 0x2e7646c83710496 0x1f8469b85671915)) (q (w 0x23a41a54bb98f62 0x128432e48e98a02 0x2bd418344a1894a 0x2bd61338b9c894b) (w 0x231614988c5060d 0x1e425cec1351061 0x1dec3c186a104da 0x2e4a136c75d0e1a)))) (q (q (q (w 0x20b43504bcf810a 0x76c4a8808501ee 0x217c4fb875c92a3 0x26c5f8c02512a2) (w 0x301e1798c9e97ef 0x1dec3c1859f0dd5 0x2e74607c75d0e1a 0x4d424b8afc9827)) (q (w 0x2bf60ed8c0f173a 0x1d9c607c8590f01 0x2bf60128afd187b 0x2fde04d8bf702e2) (w 0x129246ec13511b9 0x214625c16d01c2 0x1a84632c26718b7 0x31ce04d8bf703b6))) (q (q (w 0x2dec63dc9e10dd5 0x31cc0b88025190f 0x2cec5ce4c738136 0x312a64ac085191b) (w 0x76c64a8c8d04ce 0x92419785929947 0x171c20d8bd90352 0x181c35b832f8b4e)) (q (w 0x22a2654c3711a4e 0x17bc2f6851d0a3e 0xa8c19e48a99192 0x9044548111060a) (w 0x123c65482611252 0x76c0428135173a 0x11e41c687189153 0x232441d85bb0c46)))))) (q (q (q (q (q (w 0x328c454885e9253 0x31cc5fb809b004a 0xa8c42e89729153 0x32ae4698b9c9953) (w 0x349c303832f0dfd 0x7ec19e432f86e2 0x259c4d986fb0546 0x9a437e8af70c16)) (q (w 0x123c24b832f04c2 0x32ac197c135173a 0x940ed88a902e2 0x22a66398bf70136) (w 0x5c42a388d30bfd 0x99c3f386ab0b0a 0xd4c1b8826104d2 0x31943554caf8fda))) (q (q (w 0x159452f8680996f 0x9a43f385851772 0x1bd41a8837104c2 0x76c6578cb702e2) (w 0x1e043d88bf71192 0xa5a454c09b1152 0x325442f4caf83da 0x32540b88caa992b)) (q (w 0x32e60e28bd8992b 0x1a9434c86ad1079 0x178c207840b0646 0x181c2d3884b08c6) (w 0x124c247834d069e 0xeda41ecb9d0922 0x327a425c6b91052 0x6a435286990d5a)))) (q (q (q (w 0x3d4078830719a6 0x178c0b4832301c2 0x18242d3884b08c6 0xdc41a6883d0c0e) (w 0x20f609a8b9d091e 0xcd419d834d1509 0x5a4078885f0482 0x1a9434c86ad026a)) (q (w 0x28d241ec83d04ce 0xd3c42f8373066a 0x5a41b880f1069a 0x1bdc37187011097) (w 0x4d45ce84970dde 0x330e1b5833a946b 0x1bec27e81fb0bca 0x1bf4231860b0b0e))) (q (q (w 0x4d45ce84970e02 0x5c451a826104d2 0x76c6398c95107a 0x22a45fb809b004a) (w 0xcec120885e8df7 0x22a609a8353148e 0xd444e7c87b139d 0x5c4639c6f5146b)) (q (w 0x1e0409a8cd30d56 0x2fdc04d81db0df6 0x2fde1a781928df7 0x2ae65dc8ab91915) (w 0x1a0452f85650c09 0x1ec43218ab90b8e 0x2ae666986a28c87 0x2ae40b888dd0dd9))))) (q (q (q (q (w 0x1de43cc802503b6 0x64204dc09b0df6 0xb0c62a8627112a 0x222e3b4888a8df7) (w 0xb6c19481d90491 0xdc41a3837303e6 0x1d8452e86491573 0x48c07b80f50e12)) (q (w 0x99c2ea8ab89773 0x3d452e86490246 0x3dc3b0870902d6 0x2ae6042810702da) (w 0xdcc0f982f30491 0x99c55c8765068e 0x2140b5816d0246 0x144c0a4858085e7))) (q (q (w 0xd9c45a86bb0d6a 0xdc430a86b106be 0xc4418581a90366 0x7cc17c82fd0aae) (w 0xd1c30686790546 0x48c0978a5d068a 0x1a9435785d502d2 0x1a7c07b86ad0d32)) (q (w 0x21c04482f30d52 0x1a7c07b816d03b6 0x5260ed82f30d52 0xf8c22d812f0ca9) (w 0xbce4ae8831077e 0x1a9435d8b3b132e 0x26e22abc6ad0d32 0x123c18286070546)))) (q (q (q (w 0x106c0b4883101c2 0x48c0b28b109373 0x22404385571372 0x278c1a345578836) (w 0x5ac0708123060e 0x1adc2ab89e382da 0x319435488cd0df6 0x22120a4c1db0292)) (q (w 0x2ae604289971726 0x1da43848af50ee9 0x2140a1832d179e 0x291435d4ab99572) (w 0x1ae42318315132e 0x2ae655c86a90d3e 0x133a57ac1db18ca 0x1bec35b89b9143a))) (q (q (w 0x118c4cb86bb119a 0x2ae457a86a90d72 0x2a820a4c1db0292 0x2dd45be88310246) (w 0x2a8657986e8899f 0x5240ed80850b9e 0x1a7c2cf86968b9f 0x1a6635286990d5a)) (q (w 0x20e40a481db0b9e 0x16c43ed45cf8292 0x1a9663281da8b63 0x16ec41d8ac51995) (w 0x1aa44bc86968d5b 0x5260a485cf0d4a 0x16042ad838d1a65 0x202c4098af71902))))))))) (q (q (q (q (q (q (q (q (w 0x173e40188191142 0x1a961c6838709e9 0x20e60b488490491 0x3272424c1b304d2) (w 0x2ae6660883906d6 0x231a57ac1b31071 0x116c2308831025e 0x1d843848769118f)) (q (w 0x1ddc49487729623 0x21245888997098e 0x163a588c0870112 0x169c20d88391282) (w 0x182430387730a8e 0x125442487771a4e 0x5b41348b11091e 0x1244205865c9093))) (q (q (w 0x59430d88310926 0x1da407a80f1010e 0x250607b87610e12 0x21244a08bb902d5) (w 0x21262ea810704d2 0x286e0918a1b05f9 0x5a2198c28d0661 0x2c460d98a1b9436)) (q (w 0x48c5beca2b0bd9 0x131c4188b9388b2 0x1dda4ecc9d90ee6 0x2764247849514e2) (w 0x2bdc1988a8b13b3 0x212403f8b110ee2 0x24d45384b1182da 0x265c45587770806)))) (q (q (q (w 0x46422c847b0076 0xcc454580d90236 0x27d404f476b8ed6 0x2a142c2858705a6) (w 0x17545dc8a5d04c2 0x1d84384876901ea 0x4ec0b580f70ee2 0x2bdc3b5807f15d6)) (q (w 0x2c4407080f70ee2 0x1dae08384dd1092 0xd9465684d11319 0x192c33b83670d06) (w 0x119c30686190616 0x4bc0c186310356 0xcb40b4883906e2 0x192e13480870112))) (q (q (w 0x76c3b581430baa 0xb6c0ec83288cef 0xdc452e88550c92 0x212613481691072) (w 0x41c33b87090ec2 0x19de0ed80890baa 0x1a0c65684d10bf1 0x2ae40c1863114ba)) (q (w 0x1254660835d06be 0x13da268c46702d2 0x202c51f852b0996 0xe8a2e7c5cf1142) (w 0xb3429185c50026 0x17bc2f683e10206 0x116423084110d02 0xb321f0c8c90972))))) (q (q (q (q (w 0x123c538815d01a6 0x87c2e7892907c2 0x193c3348365068a 0x297430683710616) (w 0x6a40c184a90c62 0x4bc23384d11436 0x27419681690246 0x21c044876b0286)) (q (w 0x276461742cd83b6 0x1db457b8c810662 0x1fc33b82cd0ee2 0xb360b681db0ed6) (w 0x16fc4b885390995 0x1c1c1988c2f1a12 0x25043b88af71902 0x1dac07b876d00fe))) (q (q (w 0x88c445436583b6 0x93412582db03b2 0xf86384837106e6 0x98413489670ee1) (w 0x3dc3b6836507c2 0x76c083876b059a 0xafc0dc42cd8baa 0xd9c185819286cb)) (q (w 0x6cc0d588550cf2 0xdc40b4883914ba 0xc4460341ab84d2 0xdc407788550616) (w 0x297a0d5c2690356 0x5740ac85ed07ee 0x264a1f0c0d91456 0x4ec0b4819901c2)))) (q (q (q (w 0x3641f08123027a 0x1f5c57b83310e3a 0x1f3c3d585d50356 0x1fc3d6871b0fa2) (w 0xfde3b281db0112 0x2bdc1358a250e39 0x6ac09187d707c2 0x17540b680f302d6)) (q (w 0x1c6c3e887cf0f56 0xb343b283f70f5a 0x2af464e41ab83b6 0x267a166c0f71072) (w 0x76a1fbc83b08f2 0x192a268c0f71072 0x13440d98981024e 0x3dc2ea81db04d2))) (q (q (w 0x1b8c19a82cc89a3 0x49c09786ef0dee 0x1c0a2e7c1db1302 0x30bc68485c7099e) (w 0x2bdc6408707199e 0x26040938b3d0df2 0x26c26885cf0366 0x1ba2267c07f03b6)) (q (w 0x27dc267c4cf12f2 0x2a840a4809b0356 0x26c0a481ab099e 0x1d942f486f2899f) (w 0x26c0d584cf09a3 0x192a0d5c14903b6 0x9a407b88ff15ea 0x173e0f680ae899f)))))) (q (q (q (q (q (w 0x106c1a281f11035 0x198c0d983ad08ae 0x4bc52e861b059a 0x22407b81690246) (w 0x1cdc3fe87c5010e 0x118c23088170662 0x7c60a184cf00fe 0x3dc0b482a50971)) (q (w 0x3dc0b681db03e2 0x186c078845283e3 0x177c1e0865d12da 0x124c24886070b4e) (w 0x1ddc152c4b9091e 0x76c0448087132e 0xb363b087090ed2 0x3d40b581330549))) (q (q (w 0x265c3bb84cf82da 0x1d844428775059a 0x26c0f887690e12 0xbea0f8c1ab0292) (w 0xd741218a4305e2 0x21c24a85db11fe 0xb3641282fa8487 0x17a624983e30915)) (q (w 0xb340b282f1111a 0x1c6c043847108da 0x1f7452287ab0f9e 0x1c6c3e787ab0486) (w 0x2a1452e816a8487 0x12542ed88ff06ba 0xdbc240838e85e3 0x9943eb858709fa)))) (q (q (q (w 0xdcc130826904c6 0x90c0b680f305e2 0x1c6c3b287db1102 0x50c0f887ab0f9e) (w 0x3ce0d5832d03b6 0x76c3ad89a912dd 0x1dd40a589a883e3 0x134419681db03e2)) (q (w 0x3ce0ed81ab01e6 0x73425c849510f1 0xadc5cd89a108b2 0x38418283070df6) (w 0x48c46488cd02d2 0x644313414b827a 0x20c20d5c2c318aa 0x119c52e41f1892a))) (q (q (w 0xca4070864902d2 0x6a40c181d9060e 0xd1c16d81f30492 0x9a4176837110aa) (w 0xbc646686fa8487 0x12544cb841b05e5 0x1fd43de8819102a 0x315a121c2430e5e)) (q (w 0x5a457b80e10662 0x52e46481230296 0xcc4179cc310689 0x41c0a5824315ee) (w 0x21c04488c90baa 0x2a20a5c07f05e2 0xec54c824380ea 0x2b45c382988653))))) (q (q (q (q (w 0x176e10583468903 0x1202318c13d0e3a 0x1b41f0863115ee 0x1eb41948877027a) (w 0x23340ed807f0296 0x24c194414b9192 0x76c0a589e28653 0x48c4dc866e8297)) (q (w 0x4f443b8481827a 0x5944dc4631919a 0x60433786711092 0x192604482ed06fa) (w 0x1924036820b0531 0x192603f834703b6 0x192e57b83310205 0x23242ea807f0c92))) (q (q (w 0x41c0988345056e 0xca41a381f303b6 0x192c14c4131919a 0x21dc036808f0416) (w 0xd141a382b70262 0x52c49483290c62 0x1bfa098c8c9119a 0x4c45c7414b93c2)) (q (w 0x18c604d814901e6 0x18c43798ac70fb9 0x524079813116ea 0xa7442e46318136) (w 0xa62324c4b902d2 0x123c2b98609199e 0x23c09186490c9f 0x198e466813f00b2)))) (q (q (q (w 0x215c11d8af70019 0x1924331848f14e2 0x233404d8123027e 0xa741a246499192) (w 0x16c03e429d8972 0xd1c304864f13ea 0x76c1348c4b00fe 0x322203ec29d091e)) (q (w 0x215c538823b15ee 0x26c03e829d091e 0x1bca03ec6491192 0x1f3c38d823b8cea) (w 0x1f414ec7d90f56 0x233409886310d5a 0x3cc0a481db0136 0x24c0e68b5c80fb))) (q (q (w 0x33e2098c03b01fa 0x4f40d54631827a 0x54405446498276 0x7c443c464f8232) (w 0xec32741f18246 0x3840b5807f03e2 0x315a0f8c12302d2 0x3f44ca80930486)) (q (w 0x198e3e886310076 0x7c609d813d03e2 0xec07e80930c9d 0x7c4331813b0902) (w 0x1d40af41f18c92 0x28b406d8c59095e 0x47c08c83071196 0x12ba240c03b01fa))))))) (q (q (q (q (q (q (w 0x82c0c780db0726 0xd1c1a2815f02b2 0x24ec60a464980ea 0x24ec43c464f8e7a) (w 0x23c05446638d0e 0xfc331866980da 0x233424086490c9e 0x2a14287448194fa)) (q (w 0x11c423683e90cb6 0x12e42fc835d06be 0x1f7460c84950a12 0x1eac3e7871b0fb6) (w 0x12060f889fb0902 0x26e42678165098d 0xdf40c0865308c6 0x19a443b86870cde))) (q (q (w 0xfc4ca82c30582 0x29f42408a9f068a 0x4fa0f8c1db03e2 0x2252240c003000a) (w 0xfc054450f9862 0x2dd4418829c8c93 0xbc609181db05e2 0x143c0d08ccf16a5)) (q (w 0x1bec324808f073e 0x233409f808f00b2 0x3cc03e81f105e2 0x1502178c09b0292) (w 0x110445e450f841a 0x3f44b0811f0232 0x194c33a46498076 0x1a14337837d0302)))) (q (q (q (w 0x24bc3dc41818356 0x2414518846301c2 0x85c1a3437d83b6 0x6044fd829d06fa) (w 0x7c40ed88cd0c92 0xdf608188e883e3 0x26c03e82f103e1 0x29a03ec0f30292)) (q (w 0x1c1a38075045e 0x29f401d89951802 0xd1c118815881e7 0x7c61308c4a8293) (w 0xbc600380111925 0x1d02324c2e70205 0x3401f88db03da 0x502327c8c90416))) (q (q (w 0x502329c003000a 0x5aa331c011001a 0x261c08b466992a2 0xfea08bc07508b2) (w 0x54c1d18bbf199e 0x46c02080db01a6 0x326403a8117023e 0x27bc464865310fe)) (q (w 0x23c14c41178246 0x46406981510282 0x45c3318af7007e 0x45e464865310fe) (w 0x3dc0a8c9970eed 0x48c012815382d2 0x45c06c811b08b2 0x48c334865310fe))))) (q (q (q (q (w 0x22a44014677804a 0x26c33b46838f0a 0x2fb42f6467780fa 0x1a165e08a5f0082) (w 0x9b6334813504d9 0xe4c1f7806b032d 0x5640af80db095e 0x2a4056803b045e)) (q (w 0x22a443c40ad80ea 0x23c04986698e1e 0x34c0ac40ad815a 0x1d72056c075015a) (w 0x11e459346ad826a 0x18823adccbb02ba 0x1c3a3b5c73d1152 0x24c24787b9973a))) (q (q (w 0x209614c815f011e 0x297c39f838d0c4d 0x24c2e785ef0bd6 0x209403b806d0cd2) (w 0x9b4164876b007e 0x173e0ed80250d06 0x173a3adc0d30eb5 0x2b43ad876b15ee)) (q (w 0x1f4012809b04da 0xe5434245cf83b6 0x3640ac8cbb00ee 0x9b434185cf0eb7) (w 0x1f401281db0136 0x12b4303426d8cee 0x45c2e7c5c70d0a 0x45e5f88c99111e)))) (q (q (q (w 0x47c054802d0209 0x12b45118a5f0082 0x2400787b88cef 0x34c24786770d07) (w 0x68c03a815902be 0x123c2b686088cef 0xe241c98683154e 0x1a0e1c6800f0026)) (q (w 0x148c08f80070209 0x17b42e283a30082 0x2baa3b5ca5f0bde 0x1dc14c807f13ee) (w 0x56a3b5c0250ed6 0x11ec52f8a2300ee 0x34c008803f0242 0x2164387476b8ed6))) (q (q (w 0x2400780130e16 0x188442c8a8a8f73 0x1ee42e7876b15ee 0x2fc408b8677004a) (w 0x123c5ce4117804a 0x9408b887d0f0a 0x45e03e809b04da 0x9b652f8a650745)) (q (w 0xfc03b8a5f0241 0x19de069801102b6 0x4823b5cca316f1 0x9b41cc80db008a) (w 0x2efa3c2c8c914be 0xed23dcc3fb15ce 0x2bfc1f7883980be 0x2ab44d983070f72)))))) (q (q (q (q (q (w 0x1e42b485810e0e 0x32640cd8785072e 0x2a043c240798ca6 0x2f622b4c8c914be) (w 0x6744de83030b32 0x34244b3829703ca 0x5045df88388f73 0x216a424c6531932)) (q (w 0x1ee41da485b819a 0x1dac03c8569072e 0x17c5df86531932 0xe8a03cc85b0282) (w 0x100c1e3816301b6 0x1ee422184ae8f73 0x232452f85ef0bda 0xfec24788308f73))) (q (q (w 0x58a3dcc7b9199e 0x1a141da89910ade 0x2a4331804101b2 0x1e43dc829915ee) (w 0x2efc032805900be 0x3264329885b0282 0x1f4012809b0246 0x340a02cc1171192)) (q (w 0x297c136878501b6 0x316c35040799192 0xe7411c82611946 0x1dac46481db00f2) (w 0x4c334456f8336 0x1e2334c009001e 0x160203cc569132a 0x57a2b4c585195e)))) (q (q (q (w 0x1e42b483f507f2 0x76c334876b0ade 0x2b605681da80f3 0x18c29181031365) (w 0x110c0ae45699192 0x17b42b483a301b6 0x23243428a5f0bde 0x1a160698cba8adf)) (q (w 0x1c1c4d9875b0205 0xfd4342882515ee 0x15bc1ce807702be 0x1643348079015a) (w 0x1f401281db0136 0x47a02cc1171192 0x18c1e689b305fe 0x17bc2f685c50746))) (q (q (w 0x2c7a031c8c914be 0x99c4144079895a 0x2a9c00a870f0f76 0x2400780130712) (w 0x18c5ec4015871a 0x6840cd80791252 0x17b42b48ab2815b 0x232452f86810bde)) (q (w 0x20ec0f48bd8879b 0x7141da45698bde 0x198c2b488df17b2 0x1945df86531192) (w 0x17e42d814100be 0x62a2b7c0d917bd 0x15a45ec800d000e 0x2a5a331c8c91076))))) (q (q (q (q (w 0x7a463e46698206 0x43c1828307059e 0x26540ca807302b6 0x12b446486630cd2) (w 0xc1c0f3811880e7 0x1cc06980fb0022 0x12b42b7805f021f 0x5405683cd072e)) (q (w 0x4d44dc40159192 0x3c009866f0e1e 0x15be05689290012 0x12b402f867700e5) (w 0x23242e783cd072e 0x1ce57b868280bf 0x123c0398633034d 0x4c64c870f173a))) (q (q (w 0x15bc02f8009001e 0x26c02c81db002a 0x5608b807d004a 0x43a02cc18f14e5) (w 0x5457e405f9192 0x2dd463d407380fa 0x214579410f9956 0x1a5a08bc6a10dd6)) (q (w 0x1a5a2b7c35118ca 0x45c2b78c9b11ba 0xcbc643456f83b6 0x1cc08781db0ade) (w 0x5603e8025002a 0x1ce3c8893b0f1d 0x1cc42c88a90eed 0xb32087c02503b6)))) (q (q (q (w 0x1d743c780f7062a 0x5ac04382a4865f 0x1dd409a816901ea 0x1da43848761110a) (w 0x940ed832f10b2 0x19ac208410f821e 0x12545ce42a58cb2 0x212a208c81f065f)) (q (w 0x1cec40087c9026a 0x904661456f948e 0x161c27e885f0bca 0x9a44cb81351032) (w 0x1044231856f04c2 0x6a464f407380e6 0xdcc18f8323060e 0xdc43c1877b0e1a))) (q (q (w 0x3c407a80e103b6 0x133a120c4631402 0x18841698a85066a 0x1a8446285850ace) (w 0x98413482670f16 0x280407080f10482 0x1dec3c1878f08c6 0x9060ed80730e1a)) (q (w 0x15f412488f7076d 0x22dc2a381e303b2 0xd3c1a683730c12 0xbb408381db06e2) (w 0x2e7424781db00e6 0xd34061885e8823 0x4d40b4833b01e2 0x205c2c283b711ee)))))))) (q (q (q (q (q (q (w 0x1cdc208826104d2 0x76c03987c50ffa 0xfc0f280ae8187 0xc1c66782e70206) (w 0x21f43038609060a 0x38442f807f076f 0x118c5ce8a01091e 0x1cc120883d0186)) (q (w 0x43c01281db0136 0x186200ac07d002a 0x3d40788307172a 0x1ce0b5816d01c2) (w 0xcd203ec0f102d1 0x2af41b740c38176 0x6cc1b38192821f 0x280c3f3831105b6))) (q (q (w 0x7cc151864b05f2 0xf841a383450cf2 0x48c45f8a5d0d56 0x5a403f80850112) (w 0x1c7c3ef81db02da 0x1fac3d887e10f5e 0x26c3b380f70ece 0xd1a120c0150f9a)) (q (w 0x225409e82b70c9e 0x2cdc46683290e42 0x1b414c43678fda 0xca4390813d0bb6) (w 0x123c1db4299919a 0x22fc0b4848901c2 0x9a4123807f0532 0x1aac1b386430fce)))) (q (q (q (w 0x543f0809b11d6 0x1bec3f4841b03b6 0x1f343f58241119a 0x29740874241802a) (w 0x5b40b483710112 0x1ebc38f87df03b6 0x1d9c120810f81ee 0x29a123c0150f9a)) (q (w 0x322c01f837104c2 0x4f42ed806d07c2 0x1f841948721011e 0x1f9a14cc8cd0f62) (w 0xa645368643194e 0x1f840ed809b135e 0x543f582410f9a 0x9a447f4241848e))) (q (q (w 0x222407b82cc848f 0xa662ea80150ece 0x90414c8cb703b5 0x1f2166c0150f9a) (w 0x1f6044833514ba 0x8b41118bab0375 0x312c03e86350326 0x9a442a831f0646)) (q (w 0x25840c641bb85da 0x30a2111c343112a 0x181c6458a230526 0x169c2d487ed1856) (w 0x106c11182a30b26 0x1f8446686fb0fd2 0xa4e3e685d50f62 0xa4c15b88d71a41))))) (q (q (q (q (w 0x1c7c3ef81bb0fce 0xa4e3e681db0f5e 0xc7c0c9807d00e5 0xdc41b7826304ca) (w 0x1c7c3ef81db0526 0x8aa039c7cd0f5e 0xb3403988bf0cda 0x543e682410532)) (q (w 0x4f409d872080e7 0x1d9c0398c0e8457 0x2122120c0150f9a 0x322c02f8ae7038a) (w 0x182446b83f917b2 0xf341cb84ad0c0e 0x1ec43f080ad0c46 0x9a40dd837080bf))) (q (q (w 0x4641e58a22815b 0x235c06c86070236 0x1f9c19888c51916 0x217c355807f015a) (w 0x1fac0b480e119a6 0x26c45487ed00be 0x1ebc38f87df03b6 0x4d43e687b10fc2)) (q (w 0x90400a80730f02 0x2b616f85fa80bf 0x6ee18280fb0c4d 0x1e041a8810f0f99) (w 0x5402f86f500e6 0x43c4e78766821f 0x4d402f86f506a2 0x5600a80730f02)))) (q (q (q (w 0x2d4a02fcc5f0bd9 0x4c32f40739626 0x36c08d410f801e 0x4433841c588f2) (w 0x1652120c00d000e 0x204a132c2ab0836 0x1c40534293892a 0x1c62038c11314be)) (q (w 0x17b42f5847909de 0x14fc1f78608814f 0xcec2dc88e48227 0x327409a82fd03ba) (w 0x224043879701ee 0x1e6c0fd8249049e 0xa660d987930e22 0xb362f685a70b1d))) (q (q (w 0x1e9422c82df897a 0x2f605e889d166a 0x118c59a84c716cd 0xbf415180bd0f4e) (w 0x2f63cb81b301ee 0x163c22c84fd126d 0x106c25e84c709ce 0xcc64e386268653)) (q (w 0xbf415183290f4a 0xa643bc81b301ee 0x1ea43cb87430f42 0x1a4c3d08743017a) (w 0x296413640bd8f3e 0xa662af88f484db 0x2d5429183298746 0x17bc2f685c516de)))))) (q (q (w 0x116423187a70d02 0x1e7415584c70ef2 0x118c22943518f2a 0x2cb42d287a70826) (w 0xa8c3af83510f4a 0x13fc43787a286a3 0x139c27e8c7d0f4e 0x1e641a884bb0992)) (w 0x1d7c3cf80f705fa 0x6a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,105564794462273),(18,12886425686),(19,1135009921240342615),(28,7084234324780115484736),(33,12483739734),(35,1049431082355728518),(37,819750799357435930),(44,873798942822842502),(47,76171514087164425658622131),(49,42041886191827449429496972503795630233),(56,338959124852897837638193787327510108815499),(57,1139547061408858291),(60,139101979648157),(62,14942254549159356153871),(69,163421989087055435124835434502),(77,105564794527897),(79,75264229273503114548084790),(83,9187577560622601396377),(86,563009331076210741),(94,70730646814516505590890551),(97,122406174435908355400884239),(104,8892357585753643434160),(114,8929061901823508865193),(121,4624852434521533501505471526346887),(124,79170608947215),(128,12215058583),(129,1026919683100868776),(135,126456924520550),(137,1139540463869247693),(139,837755302262030383),(148,819738698823688242),(149,50583038287901),(150,14832836705),(152,1040432129505370247),(155,128107668996248),(156,1094443435437817915),(163,136128234695639649958033888907136952672282),(164,6899861494274374975636),(165,8928926755895965876311),(166,1139539910891774108),(168,1135007168165773366),(169,9297978721614015684634),(192,463044888805021344515287162927),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(213,1094477526070345866),(214,616566985941803192001534238888),(215,576949882148801591792956178603),(216,9187564044322738634838),(218,9335174031210213818562),(220,1053945129088696492),(221,1094498966547349657),(226,9187437903399454187670),(231,8523413684433464967302),(232,1035923583082487942),(233,1035927981128999046),(237,1425454),(245,136905574031512),(248,100617192595470),(250,2434136767347830231678982132613144),(251,842269349196734606),(252,129206173704365),(255,2028384577127457100133599765872650),(256,9335174029561080225960),(257,10994736881380184383515),(268,1135012665723912256),(269,1053937981860438154),(270,1053944578930204810),(273,873801144329453714),(276,136905372475561),(277,842259452384034912),(284,75264524628591470422917293),(285,386272052564138277546494386210),(287,282270278373146871828672757766),(288,8855464075063215849584),(289,6383294111765278867592),(291,544997681681326127),(306,517967839056322615),(309,1085466478122246230),(310,616566986015747817925112250521),(312,35737886334993),(329,1135035756072149085),(332,76473229087284912872595656),(334,1089956878240890927),(335,1058442130840731787),(338,33853612676368513775452176),(339,544983388030165042),(340,139104530170069),(343,1135043453593067613),(344,14757656497436332810258),(345,282280554095039643588122443794),(346,1094503917571121322),(356,837769598330101906),(357,68916594038347704447410317),(358,1121515062189375570),(359,1089973376486105234),(360,12215058491),(366,1116992773347090489),(367,9187451389455968821330),(376,8412526040113757683728),(377,8412557571358731862170),(384,100616455241779),(396,1621361843598311464),(403,2028399433919380983149711151349784),(404,76473229087284912872554690),(407,68725987008571),(408,133605830910130),(410,14942159963120948363279),(411,1040438178832842927),(424,626468692756671843659216846886),(434,8966171564952132108460),(438,563012083009781808),(446,8412557569709464420508),(455,2515266397298923014271456770277404),(463,16980418716),(469,623997044361407791260415451303),(470,1468229558448218118),(471,76473708765688922161709228),(472,111064164450439),(474,8486412110995305644166),(481,10469769238),(486,626472923037818810783281545369),(491,1486246156249423882),(495,128656552321162),(496,5050884550606982217800805938053273),(501,1000292125770471208420668547106),(502,1116998270905163831),(507,1139547611231125657),(510,544997683224911928),(529,14228807826),(530,16242073746),(533,98409981984790),(534,112434676557185976996626482),(536,1058448728716075162),(542,1085496717980688557),(558,53801811172332565915205658),(563,5839020054),(571,9150670511641138307097),(576,10470252679),(591,68723839295538),(592,123314123386407213708361757),(593,122408351372412926619615298),(594,824241198402494478),(596,3288653839),(601,824254950418817166),(602,98417498316822),(607,194620672491619),(608,12550815766),(609,1139544311220068533),(611,63227824889878),(612,16242229475),(613,16242262243),(616,819740900598661167),(619,16711983320),(624,67128468243458542767206983551720685602),(633,1040456322049695886),(640,1026919682631098536),(643,127005875363899),(644,68727262158908),(647,1062978719843836077),(648,108807751488354105707266086),(658,1080992019110232232),(659,5111781311226231937892171847663784),(660,1117024664621220008),(662,76473745596113478644990146),(665,6752197464743073595478),(673,70126220951324129169359015),(677,9335174031211019157681),(678,127558852468871),(681,2535588436399407120580972233949250),(682,91816201084998),(683,41376014632530969357643614099546963983),(688,129207784398987),(689,1058458625931321514),(692,76473745542053789032677545),(694,1080994218401956012),(696,9298240006267967209642),(699,127005405601927),(701,63227824889926),(710,68727194738717),(715,98414009008210),(717,563012080190840879),(719,30226724455983844151279645),(721,1139547611030438069),(725,586850075887736166076705276042),(728,9149972405865710739473),(729,18777373921608059592012769921887248418),(730,13724918087124272185396),(731,13724936101522781667380),(742,1117027414004564148),(744,1135041812513849524),(745,1135043461982617780),(749,102815948292235),(755,9335174030110165246157),(756,6510190618),(773,139104396075184),(774,14351864145614343323654),(775,12953428139),(776,14499438098204019736582),(777,128656552321179),(778,14315123789751604543522),(779,2312442300355490579888528234397714),(780,14942159955973048975366),(781,15089733908562725388294),(782,15089887040847405711394),(783,9186996510498763456534),(784,837768498281513018),(786,1139543212648358057),(787,133605830836370),(788,14794739135668052885538),(789,3187043),(790,3187015),(791,102816082608267),(792,842259452384034902),(793,8117382631936224346265),(795,8965991420965225054342),(796,3186987),(797,873798944836411558),(798,684594426722836528),(799,20605488388510002600252167781001789506),(800,63779392643122),(802,134156727894237),(804,1103507265045233832),(806,873798944836411561),(808,3350845),(809,12483518599),(810,2028448957264014187361744988487686),(811,3252597),(813,14942313105852063088706),(814,15052993570294320398402),(815,1035908187906162790),(818,3187019),(819,32039338462675541940060166),(820,68915929878992161663680658),(823,1089951383434608754),(824,1080944184179867760),(826,34760307099620781576175645),(830,1139540460379217979),(832,139104932790453),(835,1116972981198831736),(839,1053922586415644778),(840,68723436568605),(841,15705358563),(844,6715317483543493730320),(845,136355079839911),(846,132507057856705),(850,15571148995),(851,134156727574675),(854,102266795638811),(864,684627416971264024),(865,8707921672960638042284),(882,5838954521),(883,139104530170037),(893,133603213631634),(898,139104530301109),(899,136905372827879),(901,819735405792378934),(903,837749804301860922),(905,864771402066083904),(906,30790016974873),(907,66524144877593),(908,134156727894228),(910,98967590600790),(912,80273610948704),(913,170160459558587824708729868625326983553058),(914,64080595611984007657504902),(916,2454431560583041301546289728946210),(918,1089970077414260850),(920,139104596926637),(922,63227824889881),(924,5313207276066625216559),(926,1135006073687965820),(927,1135041812513890484),(928,1135044011537268916),(930,111611974123661),(931,96768768688267),(934,18777373921608059592012762774524723234),(936,116009685147786),(937,58337386208482036852465718),(938,1062978718233125003),(940,102816082509963),(985,5838921757),(986,133605831123122),(1015,1035926881885814886),(1016,109409125204055),(1017,139104932995265),(1031,909805197772652631),(1040,783705507583754289),(1041,13429788191944845393964),(1043,6980165667),(1044,481917598943272977),(1045,1117019159009239136),(1046,483350),(1047,136351925075990),(1048,53332488675354),(1049,12550815771),(1050,12483035163),(1051,544999334170386520),(1052,69520688013273544709464198),(1053,139104933011672),(1055,6174687261),(1056,15839617219),(1057,35737819283481),(1058,1058448728514674830),(1059,463901001410535466),(1062,133603213631638),(1063,100617059221639),(1064,100617059246215),(1065,133603213631658),(1066,62126769504303),(1067,1080949679992873053),(1068,5838954551),(1071,483342),(1072,481917598943272974),(1073,8965991420966902775942),(1074,1135039612953886924),(1075,788210208736362582),(1076,100617126535303),(1077,3691192334),(1078,139104596893867),(1079,139104396075240),(1080,517972787932577842),(1081,8892357563211104788625),(1082,1139543212648317130),(1083,80273610948694),(1084,1134987379708313724),(1085,98410317701146),(1086,16980418780),(1088,1116998272918667321),(1089,1040432131183337622),(1090,136351656386614),(1091,1121529912374952103),(1092,1116998272918749241),(1094,14315123807345938333762),(1095,2072805),(1096,106115422896301),(1097,102816283844747),(1098,12550815883),(1099,824256596061913175),(1100,1058448728581857446),(1101,16174817455),(1102,1139547611231699122),(1103,1094504467595583658),(1104,9298280537558256320614),(1105,9298028305192797995054),(1106,1139547611231748312),(1107,1121524407836917846),(1110,1040432130981970062),(1111,1134992872366907451),(1112,68723839205405),(1113,842269348726947979),(1114,15503745190),(1116,783706608773414958),(1117,1053905541636317280),(1119,10469769243),(1120,138555110088899),(1121,102816149790859),(1123,18777373921610478070935873827083730950),(1124,2040037),(1126,102816619372691),(1127,132505715417264),(1128,136351119515694),(1129,16912711773),(1130,102816082534539),(1132,35737886384145),(1134,53332152901661),(1136,626470506403817828721353949353),(1137,9187577558970112794791),(1139,2028404384168011861222355525255174),(1142,54407565543407564495143048),(1143,977373487780929670),(1144,842203920335069206),(1145,8633913992245169733770),(1148,1094503917571096746),(1149,463901001343385614),(1150,563016481593065532),(1151,66524816007216),(1152,544997684231733304),(1153,1139543212648317098),(1155,134705007132828),(1156,1080916691489529873),(1157,16980344949),(1158,1080947483117101080),(1159,131951059804246),(1160,517967838720778295),(1161,79172421296214),(1162,79171280035855),(1163,139096073445464),(1164,96218677321870),(1165,517946946456313882),(1166,517972787932512298),(1167,1139547611231699156),(1168,1090003058870198289),(1169,16175136817),(1170,1080949682140356636),(1171,139104932823253),(1173,70730646769417284110114830),(1174,563012083009683516),(1175,12282150963),(1176,8707921674059747000488),(1177,7084252354570109820987),(1178,1026942225639629000),(1180,8855301946026721869968),(1181,68727597703255),(1182,7084387452663326171179),(1183,119302850756663),(1185,2535600816102142132265419658395682),(1186,601675432936124829964601581606),(1187,1094477526070509718),(1188,8966176068551893532811),(1189,76473450479740094625972418),(1190,1035875196986581031),(1191,96218677297287),(1193,100062001291290),(1194,5838684185),(1195,1094498968359362743),(1196,100617461874835),(1197,563016481593032760),(1198,68725986967626),(1199,68723839270941),(1200,12282380423),(1201,1085497268072095913),(1202,563012083009732682),(1203,136905372786864),(1204,12953297049),(1205,6174621755),(1206,247614305056154502556540813318),(1208,134702725243050),(1209,3959660566),(1210,68725986902042),(1211,1099011914909311159),(1212,6510272541),(1213,9150404794861318774800),(1214,237590),(1215,6510280733),(1216,5838921754),(1217,1116978477548625975),(1218,106114214731921),(1219,14831853656),(1220,1035925232752582790),(1221,1171478),(1222,68727262249057),(1223,68725987016733),(1224,132506923409578),(1225,5903647236803349586055),(1226,100616656593031),(1227,8389402712),(1228,48384350666807),(1229,1121515062860415036),(1230,1080963975791517750),(1232,623997044361407791260415459495),(1233,544983387359035417),(1234,15089828501748159987722),(1235,16174817449),(1237,134698563895388),(1238,123617277192009961460531234),(1240,1116992773615976535),(1241,1035928531555958952),(1242,3959832618),(1243,14161469587),(1245,136904701575337),(1246,1121523315976364201),(1247,1121529913046130869),(1248,47832514355250),(1249,127008760971399),(1250,96768768655495),(1252,1121530463808970968),(1253,131953610326070),(1254,1121529911972389045),(1255,100609340956698),(1256,16712106073),(1257,16711065705),(1258,139104933011692),(1259,1237006),(1261,297140974714950986839901093940),(1262,139104932831445),(1263,96218408607793),(1266,418883149695770646),(1267,11878801464),(1268,132506989371448),(1269,810743601982406702),(1270,8965919329282165276698),(1271,1171482),(1272,9187577554025263325362),(1273,6899906540166051127310),(1274,130304678666394),(1275,5838921742),(1276,68727597441077),(1277,133603213631642),(1278,63228093325338),(1279,109411541114962),(1280,53332220239894),(1282,129207784521837),(1283,1581105),(1284,7158129430352400441490),(1285,12281339927),(1286,119304729845785),(1287,544999332492271641),(1288,2535581007851665260734022372622370),(1289,252561531298705554139634548742),(1290,10402586679),(1291,1085496718383251629),(1292,8389279773),(1294,12549775387),(1295,68725651284021),(1296,139104396075228),(1297,9335079443521531822237),(1299,136904701657289),(1300,563013732679901276),(1301,134702725243034),(1302,16644776141),(1303,112434676561689027271131220),(1305,127005875314838),(1306,824194469896364058),(1307,127558852821063),(1308,106114684526737),(1309,132504104468625),(1310,1237018),(1312,129205166907531),(1313,117269494144196338226946082),(1314,1139477232688496696),(1315,68723839295536),(1316,1135039063264878779),(1317,129205167038618),(1318,133603213631654),(1319,1139531660124684344),(1320,2150183021712667094620374800023562),(1321,702640712545919023),(1322,8560329705972183711912),(1323,63227757641747),(1324,132506923581645),(1325,96218677321867),(1326,1823994135250690054),(1327,9187505488733100589209),(1328,14942159963120948437007),(1329,136904768397491),(1330,136905372664009),(1331,9298280542512233480372),(1332,68723839295544),(1333,139104932921525),(1335,139103993299117),(1336,139104932823221),(1338,1089973926376145066),(1339,1269911),(1340,522480785875066962),(1341,842273746773524627),(1342,102816619602074),(1343,1269782),(1344,136905372663977),(1345,623997044361407791259610415304),(1346,122105197422654854925770786),(1347,14563647585),(1348,1049465722005545110),(1349,819754099772031030),(1350,136905506881717),(1351,1094503914618151085),(1352,16980541533),(1353,3691200537),(1354,1121529911972421813),(1357,5050884557558932928389536868130864),(1358,8966153550553756844200),(1361,626472924403071551763662782617),(1362,5132063721132225531987548104245387),(1363,8670987639222433071242),(1364,133605831155925),(1365,32040223946946570214768650),(1367,792729752825897095),(1368,129205167055002),(1370,1090000317876617386),(1371,1085463729074946190),(1373,132506923147409),(1375,12027736551604970209352),(1376,121509726724252),(1377,96768768655375),(1378,14564352146),(1380,1121530460586778732),(1381,12953297041),(1382,1121530463741853863),(1383,20771621605574722358532351492748804162),(1384,170161124192880507379636700403379150061634),(1385,20771621605576233774097320007290265666),(1386,136905372786904),(1387,1094477525197996179),(1388,8486322025257252274310),(1389,71032915207958055708082318),(1390,32039338462675541940101126),(1391,1044962122311000233),(1392,14564352151),(1393,133603213615274),(1394,133603213394067),(1396,31339772698638),(1398,1121529913046163637),(1399,1040428282691272873),(1400,12550750355),(1401,237582),(1403,136905372278929),(1404,132506990272685),(1405,9297667978737956421706),(1407,873796744135131270),(1408,8966135548799832473746),(1409,16616688737389691836617105506075492358),(1410,127005875363990),(1411,7158124910807975280774),(1412,1103480875222524053),(1413,1135039055009685597),(1414,522480784532529207),(1415,1876088),(1418,8670811983992216232071),(1419,16174817453),(1420,1035927976296177703),(1421,1121528813870399654),(1422,14942159969718018203654),(1424,517973337956999210),(1425,4243237584543737667631),(1426,563013732679901244),(1428,522480785875066930),(1429,136905372827849),(1430,1139547611231772898),(1431,129207784546474),(1432,136905574211810),(1433,463901001410535438),(1434,48384350765111),(1435,702630267789516861),(1436,7563957791726800871560),(1437,1134986277444886544),(1439,7584006161),(1440,8929021365024385925136),(1441,134702188167317),(1442,8412584591307564245134),(1443,564559297937638673671957897362),(1444,9298276039463032750258),(1445,8412526042313250930856),(1446,873801143859667114),(1447,873801143859667117),(1448,1139547061408850093),(1449,1139547061408858292),(1450,864790096045736000),(1451,85772310036623),(1452,105562780868672),(1453,824256599484997767),(1455,1094503917571063974),(1456,1094503917638443174),(1457,256735418551492622),(1458,127008760971335),(1460,14832787602),(1461,6862977020473640075402),(1462,139104395583661),(1463,1139539913509134509),(1464,1139539913509036205),(1465,102816082665626),(1466,138548934877277),(1467,837748703112208442),(1468,1080966174814773306),(1469,102265051127866),(1470,1121515067021893786),(1471,1135007168165814326),(1472,1090003060883603553),(1473,1117024658647875681),(1474,8486321992267675230262),(1475,102816216883354),(1476,684626315781611544),(1477,1139544862251368620),(1478,76473561182699992212930731),(1480,1058470170803527855),(1481,1121499123699884059),(1483,792729753027223687),(1484,96768768532615),(1486,53332488675387),(1487,1085496717980590253),(1488,100066027896919),(1489,9039931519648602062987),(1490,130303873360038),(1491,70729023428980979902275750),(1492,544997684567400496),(1493,4464621031976145002543),(1494,134705611301043),(1495,1121523314097201318),(1496,139104932954293),(1497,136905372336297),(1498,139104597450987),(1499,1099011912291991708),(1501,1121523315976298665),(1502,75264229494205887253414082),(1505,517972787932479526),(1506,15368659031),(1507,10201538649),(1508,16644243545),(1509,1085496714558021774),(1510,134702456807590),(1512,1053925882802675799),(1513,1089954680358510679),(1514,12953444525),(1515,96768768655499),(1516,1089973376687440038),(1517,9150449805020680085568),(1518,106115422855322),(1520,128104850071694),(1521,15570501721),(1522,132506721984657),(1523,16711983256),(1524,7158178969947227742342),(1525,1974501),(1527,7969808679346547925128),(1529,1080994218401956011),(1530,14564303000),(1531,1000285777286429109446454345762),(1532,517972787999858726),(1533,1139547611231772903),(1534,599232499111751435999570624679),(1535,16175112368),(1536,12282093703),(1537,9187577558970112794774),(1538,9150666051479267508390),(1540,2089335803481178208168573667459078),(1541,1121523862846480534),(1542,133602945179814),(1544,4624869764775942602002249773301894),(1545,56221765929537961259098159),(1546,1116991675178483832),(1547,133047350132758),(1548,1135040155125456982),(1549,139104395591853),(1550,85772310077578),(1551,792729751416569992),(1552,132502896615595),(1553,102816283811987),(1554,139104395952301),(1555,63779392733271),(1558,8966153550553756868782),(1559,124806650757288),(1560,8412557571359201657000),(1561,564559297457987292910505246854),(1562,9298249016208954138736),(1563,106114617532583),(1564,2028392006581302911773276692037642),(1565,247610677466957843638193053736),(1566,102266795982935),(1567,12953444521),(1568,111612980969628),(1569,544999334170386488),(1570,1058452577610760367),(1571,1094498966211616915),(1572,12953264273),(1573,100608535552014),(1574,68915893003520062491336849),(1575,842270998262898835),(1576,102816619511955),(1577,109413689245831),(1578,133603213631623),(1579,8412557571358731862166),(1580,8412557571358731853959),(1581,100608535552017),(1582,72544293951494368339001514),(1583,9298262511619103187123),(1584,824254950485901447),(1585,9298240006267967250602),(1586,100609676402705),(1587,127005875388591),(1588,8523422685585472848022),(1589,9298280542513910939817),(1590,132506654736553),(1591,66526963794007),(1592,544983387358937113),(1593,6752210945300486381594),(1594,810742502202212376),(1595,100617059377302),(1596,102816082665619),(1597,6862891410294311673914),(1598,139104933011688),(1599,100617462005907),(1600,75264524642109965081100456),(1601,12215058455),(1602,1089954680828477532),(1604,8412526040113757782109),(1605,98967590600800),(1606,9297807584828108267536),(1607,102265050841115),(1608,102264782405655),(1611,73148645811492583603830831),(1614,47832514355238),(1615,136123914136696357036982884273683326713862),(1616,1139544311555645621),(1618,94011465785382),(1619,62126769537071),(1620,100609273782301),(1622,14905496164052754554914),(1624,1103488573884522677),(1625,1237051),(1626,12282380347),(1628,8929264565456209346729),(1630,616566986015761329823841534105),(1631,3154296849),(1635,4612194984015730008111),(1636,106114617442449),(1638,106114483224721),(1640,792729753027199111),(1641,3959808017),(1642,1171515),(1643,100616455266439),(1644,66524816048153),(1646,19940793260981850140194676532354359330),(1649,810745251450986582),(1650,1085466478122491990),(1651,123315045737123898500644930),(1652,127005875183751),(1653,837770148085809267),(1654,127008761045127),(1655,102816485163155),(1658,123617129618052973334986786),(1661,5903665253400882323595),(1666,8633913992245169700999),(1668,136905574195431),(1670,9187573052624927580329),(1671,9664602198),(1673,1085464274400985130),(1675,8389328982),(1677,132506923163821),(1679,1040455770549117094),(1681,65288709594695068021751942),(1683,139104933011676),(1689,9187523509178924023961),(1690,75264524628587072376348825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aac2f683e51355 0x1164230845b00aa 0x106c263895d0912 0x116408d4367892a) (w 0x104c06280cb08a6 0x2f6a1dbc5a50c4e 0xf2e3cd84c706ce 0x17e42fe822d0c51)) (q (w 0x17ac19585a70c8e 0x10542a9422d8baa 0x118c27f85d9166a 0x78c1de822d0f4e) (w 0x12ec27384eb09fa 0x12541e587a5076e 0xa8c16a83510f52 0x41c07b8c9d05fa))) (q (q (w 0x1e643c987110f36 0x1e7c3af852b0366 0x1fc201422d8f2e 0x26c11680bc8657) (w 0x543af87430f32 0x8b64e9858e817b 0x115c23082ad1425 0xab620d84c70c3e)) (q (w 0x2cc21a8caf71901 0x1e8c2a485f90b4e 0x6d43d4849506a2 0x21c35182ad0f4a) (w 0x1c443ce80850112 0x1d0c26e87950f26 0x1e843af879701ee 0x3dc05e879902da)))) (q (q (q (w 0xd4600a875f0f2e 0x1e9427d84b50b49 0x114c26383a50826 0xd443d384631332) (w 0x1e5c07b80bd0f32 0x16021a8c0150ebe 0xede28989c91546 0x2a441dec8c70971)) (q (w 0x1e742dd83b70f46 0x1e543c987110f36 0x21c04484cb0f2e 0xf2e2df85ea876f) (w 0x259c57b828d16aa 0x10ac1a143f98a26 0x1de429881f3048a 0xfe43d18cc70a92))) (q (q (w 0x21435183b70f52 0x1e843af879701ee 0x1e640b684cb0976 0x9163af879701ee) (w 0x184433083b90759 0xbe21dbc089010e 0xd2c32e82a319ea 0xfa411281f30772)) (q (w 0x12143bc852f0a6a 0xedc0b78123026a 0x26642298415083a 0x12ec12287a708c6) (w 0x1e843cb80f706a2 0x1e643c987110f36 0x137400a875f0e86 0x6a45b24225817a))))) (q (q (q (q (w 0x1e4c38882ac848b 0xab63cb84dd0ebe 0xe8c2fc83d91409 0x289c2d385bd092a) (w 0x2fec2628b310f52 0x1e543ce82ad0f4a 0x114c20e83b6855b 0x1e9c23180f71332)) (q (w 0x13743c98711055a 0x2243af879701ee 0x1e5a156c743010e 0x894156875f13ee) (w 0x2f600a8799017a 0x2b32112c4170ca9 0xc0c2f589b30a3e 0x1e9c2318896855b))) (q (q (w 0x16542d382a3055a 0x1e7c25e841b0b1e 0xd2e0fd89b4855b 0xd4615182c30ef2) (w 0xd442d289b70c4d 0x1a4c3cb82ad0f4a 0x1d0c05e87990f42 0xe9c52b42ad802a)) (q (w 0x12442498aab0cce 0x104620d8489091a 0x3cc4668a410e25 0x4d437687790f3a) (w 0x1a8c2088123024e 0x1e6c04380850112 0x2a9a079c52b0e22 0x3d41e884110092)))) (q (q (q (w 0xcb409a816f091a 0xa62208c41b0a56 0x2dbc1e68397073a 0x71413683aa8533) (w 0x3843768305060e 0xa643d483671432 0x106c29587950f3a 0x1d0c07984110ef2)) (q (w 0x1e7c3cb87a50992 0xc9a0e2c79b0e22 0x16b411085e503ba 0x164c126824f09be) (w 0xc1c15181a90b2a 0x131c07082ed060a 0x7143d384630af6 0x41c3d2841b01e6))) (q (q (w 0x1e5c3a187110f36 0x157c4ea40f38f3e 0x17e2083c83b14be 0x199c34583e50b6a) (w 0xd5420e8415066a 0x125409c89750912 0x1e7409a81070f52 0x14ac3ca87930e22)) (q (w 0x175404480870b12 0x1c444341078e86 0x293418281ab0336 0xb0c4668a9d185a) (w 0x1c4083877880e3 0x1fc3cb87950f3a 0x1c63a180850d46 0x41e2298c0908a9)))))) (q (q (q (q (q (w 0x1a2c32e8505145d 0x12e403e861b0922 0x21c08380f1132e 0x12e203ec4630112) (w 0x1e9c231807d0926 0x1e4c388879b00e2 0x16243cf87970e86 0x5bc091894880e3)) (q (w 0xc1446680e10356 0x1c442f87790586 0x1e6405e82ad01e6 0x27c2038c09b002a) (w 0x1f62ca85a70546 0x2b5427a84590fe1 0x27fc18340878a26 0x19d437640f389f6))) (q (q (w 0x18c2d18b5500f2 0x106c4de808701e6 0x1c443cd87a50996 0x1d0c3ca87970f26) (w 0x1e44be86ec810f 0x146c07089cd16aa 0x6d452f8a8915c2 0x1e54043883b18fa)) (q (w 0x82c5aa40878f3a 0x23341f083470e26 0x1bb409181350ef2 0x106c4de8a190912) (w 0x1e543ce87a50996 0x1de2083c79719d2 0x1e5c0dd82c3173a 0x27ca09cc799092a)))) (q (q (q (w 0x20c404287790246 0x34243518599173a 0xd2a0b7c79907f2 0x293418187790546) (w 0x6ac4d580a68357 0x4e40b787a30a92 0x21c3d48495020e 0x2f403887970f32)) (q (w 0x543d087430136 0x18c2af8112810f 0x1e9420d89bd01e6 0x163a031c7950f2e) (w 0x106c03184bb00fa 0x1c62031c7970f4a 0x131441d85bb08f2 0x4cc1de406380c6))) (q (q (w 0x12541b380f50912 0x32f42f7407d8836 0x1f43d240a78a26 0x1e5c3c987110f36) (w 0xf7410788f880fb 0x6ec5aa82c50e26 0x1f426289bd137e 0x18c3d480a70f46)) (q (w 0x26c67480870a56 0x543ca87990f3a 0x177a031c071017a 0xe9427a84fd122e) (w 0x118c3d284cb0af6 0x93c44a893c80fb 0x1154389841d076e 0x38407d81a908a6))))) (q (q (q (q (w 0x1f41a883050606 0x118c26e87930e22 0x118c10c8ce90f42 0x123203ec7970f32) (w 0x1d0a043c13307aa 0x1e9c03880bd00fa 0x93a03ec01500c6 0x186419a848d00ae)) (q (w 0x165425f867314ba 0x38407883050546 0x15ec26381a90046 0x1c4420d84dd01e6) (w 0x1e5c29587430f26 0x131c50585948047 0x118c01184bb0836 0x1f43d287a70f2e))) (q (q (w 0x1e6403180bd00e2 0x7cc19e4023802a 0x1c4c09a83dd11f2 0xa8c16182c50ef2) (w 0x8c2628ce90376 0x5405e807100fa 0x8e1178500802b 0x1aca031c1b317f1)) (q (w 0x13da038c78919a6 0x26e0f6807d83ca 0x6e2053c1a11715 0x2f6148828b0206) (w 0x1e42079c1030c4d 0x44334410790be 0x130c3034113834e 0x68414d41398b86)))) (q (q (q (w 0x5dc51d416f833a 0x6d61bb80148357 0x62a0ddc91b08b9 0xc14181896101f6) (w 0xe7c3248604838b 0x167c37e41dd8ab2 0x1dc439787f50f7a 0x103c64686a0841f)) (q (w 0x2c8c37c422182ee 0x1c45bd8c97092e 0x15fc2e184cb14aa 0x322430486070a8e) (w 0x26c423184b9091e 0xe7c130804303b6 0xdd414a828b12d2 0x10c61e80150fe6))) (q (q (w 0x25a44698c12849f 0xd6419d426d8086 0x7ec09a89690dea 0x9b43f287810fda) (w 0x93e00a81db049e 0xddc0bb840f0d31 0x25a400a81db041e 0x30f4127826d802a)) (q (w 0x8841bb424f8086 0x6bc4c84221841e 0x170c25884c907b2 0xa2c361893112d2) (w 0x110c26d860b10de 0x6be2ac86090c0a 0x10a14cc9690029 0x6bc0ed88d31826))))))) (q (q (q (q (q (q (w 0xab614c8015049e 0x1d9c3f6887b0375 0x1fb445f86f506b2 0x234c15681bb8f02) (w 0x93c00a81af0532 0x18141ec8906835f 0xa6c11b81f90c12 0xa641bb837502ee)) (q (w 0x93e0d78015049e 0x234c0dd82210085 0x76c0d7824f0532 0x118c4c341af802a) (w 0x6e417389b10c0e 0x223c1ba828b017a 0x20c205ec9690fe6 0x77424783450246))) (q (q (w 0x25a405e8a21029a 0x76c2688015035e 0x1f3205ec01512d2 0x25a405e81bb9742) (w 0x2e2a05ec26d002a 0xf0a0eec1a10b86 0x1d9c3e680f712d2 0x134205ec015017a)) (q (w 0x6bc05e8377004e 0x88614c801503b6 0x93e0bb8027121d 0x1f34136c02706ed) (w 0x540d780bd0442 0x103c529869e817b 0xa4448781db041e 0x2f44c2896906ea)))) (q (q (q (w 0x544b481bb002a 0x1a5c46e86a0817b 0x76c1308c4b010a 0x2f44b483750356) (w 0x22540c041af802a 0x233462b8c3101fa 0xdd414581db035e 0x5405e8969073e)) (q (w 0x44c09c81db053a 0x25a41cf83750516 0x1a8209cc0bd002a 0x312c0428557173a) (w 0x31ea0a5c3f70296 0x173442981af973a 0x5dc1ba82610296 0x1824302848f06ee))) (q (q (w 0x8bc0b781db12d2 0x4e41ba829b046e 0x5405e837702ee 0xddc09c8177121e) (w 0x334c34b4139802a 0x52e0d78b7b092e 0x6ee00a89a70271 0x7942f78111060d)) (q (w 0x4461ba837703da 0x7945528a77060d 0x23341ba81810df6 0x66c0ce81110296) (w 0x4e44b48985132a 0x76c0dd8015017a 0x4e44c281bb121e 0x7c41ba4111802a))))) (q (q (q (q (w 0xddc0bb86ab010a 0x4443a58015017a 0x1aa4669877e8223 0xa720a5c1af0273) (w 0x52c466826d0df6 0x2f44b488d30356 0x1a420a5c111002a 0x1bcc3ee877f1952)) (q (w 0x2f44b488d3035e 0xdda05ec111002a 0x5408880bd049e 0xa8c22e40bd8296) (w 0x52e1ac86910b1a 0x52c3c080270369 0x1bd445f88d30f9a 0x76c05e87ed12d2))) (q (q (w 0x181a00ac0150222 0x2f62e3802783d6 0x2802088c82d0d8d 0x1e5c0a5c46501d2) (w 0x60611e80150d92 0x6ae0a58cbf0d51 0x6ac0748c5b0d51 0x316c34a41ab84c2)) (q (w 0xddc13081750356 0x6ae11e801506ea 0x3ce0088c2f01e5 0xa3c14480bd0225) (w 0x2f61ba837702f2 0x6ba088c14b0221 0x44407486bd092e 0x4444bf86f28223)))) (q (q (q (w 0x307418241119792 0x5e46268345112a 0x4440dac37506ee 0x8f400a80bd073e) (w 0x90205ec1ab073e 0x2f40c041118fee 0x6062808342817b 0x1f720d5c6af05e1)) (q (w 0x1a820ddc4b9092a 0x2f220f8c16d010a 0x1a52107c23d002a 0x88609a8cd312aa) (w 0x6ec1108c9103e1 0x545e4823d002a 0xb9c08941bb847a 0x17bc464828b035a))) (q (q (w 0x13144d941ad8bda 0xa2c39e89bf0576 0x1cd440c8293103a 0x1e44370840f1052) (w 0x8f425c84951676 0x6b448641f184c2 0x4e40f8845908ca 0x5d411e80150376)) (q (w 0x1dfa09cc37506ee 0x100c1e881af12d6 0xb9c18189b309e2 0x135c2f785ed0226) (w 0x8f425c8459041e 0x5e414480a516ea 0x541bb83750272 0x17bc0dd4139847a)))))) (q (q (q (q (q (w 0x103c58541af88b2 0xec20ddc4b91676 0x83e1cb81f187be 0xa440f681af0375) (w 0x4e609c8375051e 0x30c453e813b0445 0x6be40187cb0e7a 0x12e422c81ad1791)) (q (w 0xdd414581af092a 0x1b8423287dc835b 0x100c1e88975035f 0x14940c78c010766) (w 0x17b42e88399072a 0xb041618123027a 0x2f7422c8be31792 0x5bc14d81bb1122))) (q (q (w 0xdd41bb8179035a 0x5be11e80150272 0x6b625c8bc50fa1 0x5bc0ba8b75036a) (w 0x4e411e801506ee 0x1d045e481ba82df 0xa440f281ed149a 0x5bc0ce8375051e)) (q (w 0x4e609c823d002a 0x3720b7c28f1471 0x6d60ac815f088a 0x4e4110c14b0d91) (w 0x1e5c11e8015017a 0x2cea05ec0bd0272 0x10cc31f4139881e 0x13fc41b840b07ce)))) (q (q (q (w 0x156436142418972 0xd140918954849f 0x67465c84c884db 0xa7609a87908533) (w 0x1a82156c3690179 0x5b40b48085026a 0x207c348870085e3 0x2f244cb43278f1e)) (q (w 0x1e440fd88128677 0x102c237865c8697 0x31341ba4351880a 0xe641e48a6686ab) (w 0x26cc15b87410a4a 0xd9e147837486b3 0x340d380071865 0xede3988b8a873f))) (q (q (w 0x18221dec2e7059d 0x79461843c3829e 0x223c1ba8305060e 0xa6e11b829a879b) (w 0x25621f0c40f0d5d 0x2ff45ec43e581f6 0x15245d443f79366 0xfe635d86b30d6a)) (q (w 0x20544068c351651 0x10760f684f68823 0x1621fcc3f90d61 0x1f5a215c38907ba) (w 0x1f52221c6db08ca 0x11943bf444597a2 0x119437944558d8e 0xfbc309445d8d7a))))) (q (q (q (q (w 0x11e0f78046895b 0x32b20f7c2e91611 0x4f42ed41838306 0x12d626d8ba28963) (w 0x7fa064c0c91845 0x61461c41ff830a 0x8e60d182388987 0xeaa267c8c91341)) (q (w 0x6742b443ab9192 0x3465ff80d089a3 0x201a26fc28d0471 0x1a5a208c8170822) (w 0x13ae42b840f092e 0x602278c2330a01 0x8bc10d41818206 0x154e2a487e48a0b))) (q (q (w 0xd1403288910435 0x1bd407489728aaf 0x15a61c5859c8abf 0x1e422b7c9550db9) (w 0x1eaa2c6c6e10dca 0xb040c7446788ce 0x1dfc23187808b27 0x84c5248b4c8b3f)) (q (w 0x600082b08b6b 0xac60e488b5066d 0x1f7219bc5270b09 0xd02293c7ed08c6) (w 0xc0c070825114fe 0x15c0ff4341860a 0x16e615d8cb483ff 0x1c8a072c19d01c9)))) (q (q (q (w 0xf8464545cd9422 0x173e5d3825887c3 0x1c7460a84631915 0x184e2cf878e8bb7) (w 0x2fa22d6c5ad0e51 0x186607f8013018e 0xd02311c2510685 0x103c1fc46359862)) (q (w 0x18fe0de8bd687f3 0xbca321c32510a9 0x632105c3470416 0xbce1a383450582) (w 0x462323c2c30c4d 0x562324c0d302e2 0x23bc08c464b82e2 0x104054464f8236))) (q (q (w 0x2b6056836e8083 0x165232cc2e502c1 0x21c20c4c1870312 0xc8c13846638836) (w 0x199e0bf815c84e3 0x1e4231fc2810c7d 0x6f412c4669932e 0x1d64179466b8502)) (q (w 0x19ce17386068cdb 0x3346234675859e 0x19e61a985088cef 0x23ca112c41f0449) (w 0x7344e1441f805a 0x1a160e38d048d07 0x15f2030c061068d 0x320c17d468b84d2)))))))) (q (q (q (q (q (q (q (w 0x1f741b0892c8d23 0x1a6637987d50fae 0x2c02357c21115b1 0x1ace1c6838b0026) (w 0x12221f6c3ed0ebd 0x16fc4e446b5826a 0x1bee5ac87a28d87 0x9722a9c5530fcd)) (q (w 0xe5c5604723850e 0x1cc616e83728e53 0x1a7e35881b30d3d 0x1ac615f82050205) (w 0xd1231bc8d50c6d 0x2e5c358c3470d62 0x72c55747438c6e 0x19409d818c8e97))) (q (q (w 0x6423acc85313f6 0x7045d7475b8276 0x4ec0c683428ed7 0x18de46a863710c6) (w 0x1fb23adc13d0eb5 0x12c4006477f8aa6 0x1e16108818c8963 0x25123d7c2611699)) (q (w 0x98465247b9862a 0x1ebe3d783728f93 0x2d3415f827d0205 0x1fc644782130686) (w 0x3182401cc7718ad 0xe342b44813805a 0x209601a8c528ad3 0x323a418c02f03a5)))) (q (q (q (w 0x1f4a41ec169105a 0x115a424c7651666 0x31042a244e389c6 0x2f342f6484b8426) (w 0x2ac03a817a90b7 0x21be29e840290bb 0x21c6001800b01fd 0x57c0ac82e903d5)) (q (w 0x103c3f4487b836a 0x840ec8b0290ff 0x93412580b500a6 0x8616d816d02d6) (w 0x339c30e89ad0159 0x2b642e80ae80a7 0x259a05ac5c51391 0xdc20ecc707046e))) (q (q (w 0x5a2010c3730042 0x2ce07181090166 0x372071c1550151 0x57c22082e5022a) (w 0xd1c1a2805b02c2 0x972005c13d0016 0x52c36e41158802 0x5563f480150fb2)) (q (w 0x118c0afc6811035 0x26b20b0c7e908b2 0x75e1b9836f03ae 0x7da125c1c71089) (w 0x25c0c74401811a 0xb046274441929e 0x71c160818a90bb 0x13ea0c5c307060a))))) (q (q (q (q (w 0x2f43cc488b8392 0xbf41228456912f 0x22a628f85ea848b 0x1232312c6250991) (w 0x7b42c248ab8836 0x1c60848b78b02 0x23165e588bd801a 0x20a635588290fc9)) (q (w 0xfb2463c2ab0f15 0x289c39243ed85ba 0x4400680070aca 0x171c0ec8707185e) (w 0x144c35289bb09b6 0x14b205ac9c9016a 0x17bc28e8beb0aca 0x164417783728a5b))) (q (q (w 0x169c02c809f09ce 0x12f45aa84fd0bda 0x1a3c081889d0e5a 0x14046178903000e) (w 0x2fac28f800d0022 0x17bc28f87ef0ae6 0x27e296858504c2 0xd2408b886100e1)) (q (w 0xb3c1ed806b00fe 0xfec5118839068e 0x27542e283a307b6 0x8d414682610bda) (w 0x1324481827b03b6 0x65c2c2822f13aa 0x17bc28e852d013e 0x27545ec406b97d6)))) (q (q (q (w 0x1c62c2898915e2 0x24ac3c38b330eb9 0xe8c1f783b4822f 0x1fc30286090b8a) (w 0x98428e8beb022e 0x17bc035807103b6 0x2754264890304f6 0x14b42c2809f045e)) (q (w 0x8bc035807114ea 0x27c4ea858504f6 0x320c178406b8a5a 0xa3453a81db002a) (w 0x27542c2822f04f6 0x1202038c52d013e 0xb3c1a386091446 0x1ac002807112c2))) (q (q (w 0x161404f822f13aa 0x17bc28e8beb0a5a 0x1eea035c0b50d02 0x1c620d87b705be) (w 0x1f0c03885591081 0xe341ca87ad123e 0x2d3a035c0b500d6 0x248c1b9407184f6)) (q (w 0x2d61d384e4813f 0x97208bc49d13d9 0x18d41ba428d968a 0x69416fcbd5187e) (w 0xd260938a9285e3 0x2bbc2778a170e39 0xe561098ce504b2 0xfbe43b863119dd)))))) (q (q (q (q (q (w 0x348a1fdc9870c0d 0xb2a24ec171007e 0xb408f42cb879e 0x127601f8171093a) (w 0x22042c384fd0bc9 0x1eb459c8a5f0fb6 0x25a401f81710fa2 0xff2272c49d08b2)) (q (w 0x1dc52f87db1102 0x1e5c3e887ad0a5b 0x1f5c24e845912d2 0xfc0b880b109ca) (w 0x9fc01087488163 0x1f3c03f80b104c2 0x25a43cb87ab0e36 0x1eb429680a88163))) (q (q (w 0x1e5c01f81710fa2 0x2a224ec0b112d2 0x34c08280330596 0x1274090811f01b6) (w 0x5c43e887ad03da 0x5c405780b1007e 0x2ba165c0b1007e 0x5c416587d704d6)) (q (w 0xb2e058803f033a 0x116401f81710241 0xcc1e7449d8596 0x1dc08f81950746) (w 0x2bc05481ed00da 0x116424e80db01a6 0x1f443d680b10596 0x2fba036c03f02e2)))) (q (q (q (w 0x29fc06c815d025a 0x1c740b887cd0076 0x384036804303ee 0x1dc3188be880ef) (w 0xfba03bc0430f5a 0x1c7406c80771326 0x1b40b888d503ee 0x1041d1406d8086)) (q (w 0x1b6036801480ef 0x1b4057c07f13ad 0x56405081188163 0x2c6058806d02e2) (w 0x1b402180930c61 0x24c030887681b7 0x1b406d80b101a6 0x27543ee40618086))) (q (q (w 0x1b3a036c5470a92 0x9dc5a640b180c2 0x5423f40db840a 0x26ec27a83c50233) (w 0x7cc298412d8a36 0x1b425d82bf0686 0x10c57684c50faa 0x14c40f98aee82b3)) (q (w 0xb2e2a4837104c2 0x4b64dd8aa90259 0x1f741e2c5bb1715 0x4b6262812c879f) (w 0x102c2a4835f00a5 0x1f343ee84590972 0x1f546538c7d0bde 0x1c6c3e7823d025a))))) (q (q (q (q (w 0x4b628d81d50f56 0xd7c4b281ff0a61 0x7542a482cb06ba 0x1f5425d83cf03b6) (w 0x4b40ed8d0d1776 0x66c2b9832d0f9e 0x343a096c0430f2e 0x4b60968375051e)) (q (w 0x1bcc0bb83490d9d 0x103c3548acb199a 0x4b438e87650f9a 0x16f45de41ff82b2) (w 0x8345988a55056a 0x19ec18c42b5898a 0xd74188861d0afa 0xb2e1348ca706e6))) (q (q (w 0xc6641d8a5f03d5 0xfd42dd87d10f5a 0xb2c3ee8d2713aa 0x1e5c15a87d500da) (w 0x1f3c021874903fe 0x1f443b287ad0e36 0x1c7410f85d509ba 0x343a036c159025a)) (q (w 0x31e41028a0904f2 0x4b438e806d0d62 0x10c3e887ad02b2 0x265c2eb8a2880db) (w 0x1f342a4857d092a 0x1d2c31b412d8faa 0x257c0ed86a90de6 0x1e5c440826904ea)))) (q (q (q (w 0x98403680430f5a 0x2f244c786f282b3 0x2cfc354817702ea 0x984036815906f2) (w 0x1b43ed812d0f9a 0x30fc38e412d8fba 0x10c3d680db03ba 0xa8c2ab834281b7)) (q (w 0x1d94367831b0e2a 0x36c00a80430fb6 0x36e2b9812d00da 0x1841be81c104b9) (w 0x1aa40ee8205012a 0x23fc13082750f5e 0x1f443b287ad002a 0x15cc09687db0086))) (q (q (w 0x1b406d88810f2e 0x56625482fa825b 0x1e5c3ed8bc907f9 0x4b403680db1102) (w 0x1c7404d837481b7 0x26e2628b6f1942 0xcea096c2bf0661 0x26c3ee87cd002a)) (q (w 0x26c12387968137 0x36c03687db0eca 0x16d2036c7490086 0x2bba04dcb6f046e) (w 0x1c740eec1c1083a 0x1b4109889f0136 0x10c06d84c5025a 0x22043d7406d8ae6))))))) (q (q (q (q (q (q (w 0x15c459687f10f2e 0x15cc02187ad0426 0x7fe6718d0e81b7 0x18dc123c09919a1) (w 0x1eb41b883610de6 0x12e215ac7970086 0x1f34205805315a2 0x1f3c2ea82b504de)) (q (w 0x7542c487ab0e36 0x1aa215ac7970a92 0xcfc13a86f30e86 0x2d2447f87af12be) (w 0x1e5c15a87db1102 0x10c3e887650f5a 0x7fc1ba42b58fba 0x36c3ea81ff056a))) (q (q (w 0xad6021812d0336 0x2e2a165c19b0789 0x220427f85e10b4e 0xad41ba82cb0fb6) (w 0x15cc0cd80db03fe 0x10c096806d0fa6 0x96c418825881b7 0x1c7410281ff056b)) (q (w 0x1b4021812d01b6 0x10c1098ae281b7 0x1b406d869303fe 0x1a4c3d68c4483ff) (w 0x1b402180db03fe 0x1bcc641897c80db 0x36e1bb817502ee 0x343a0ffc5891569)))) (q (q (q (w 0xc4c05840db81b6 0x1d9445883730de6 0x1d9400a863c8163 0x1d2406d879704d2) (w 0xcc607c8b328597 0x1f6219dc2130f5d 0x1bca036c2cb00da 0x103c3548061092e)) (q (w 0xd2622c87cd0972 0x10140fa8429107d 0x1f3424b84b90816 0xc5418987ab0f9e) (w 0x7d637987970eca 0x1b3c0fa80611a1d 0x7d63cb87650626 0x9cc1c782d705ed))) (q (q (w 0x50c1b78373044e 0x17cc196871b0f9e 0x102c20c865a8287 0x1f3424b85e90912) (w 0xbdc15183450246 0x89c1ad82730326 0x1c6c3e7836f06e6 0x7d40a186f30f56)) (q (w 0x10c3b2879700da 0x50e0e5894e80db 0x1aa417d80611905 0xdcc4af82750de6) (w 0x1e5c0fa806d0fba 0x1a62036c0db0eca 0x7d637987dd094e 0x2e2c3e985a71651))))) (q (q (q (q (w 0xd76295819b1376 0x1a245c5821f0c51 0x17cc2c8842d0b4e 0x13ec671811486f3) (w 0x1f6425e87d30d02 0xdca1e2c52b0996 0x1c741ae82ef0af2 0x29d40f982050a62)) (q (w 0x1b416585730eca 0x36c1a480430f2e 0x6a416583c50fb2 0x14ac2d1834900da) (w 0xd261a4883b0ae6 0x11b4238835b0e99 0xff41b7827304de 0x1f3c3ed888111fe))) (q (q (w 0x1e5c3b287ab0e36 0xd4425c435d81b6 0xd4420584a086a3 0x9cc137835b0c3a) (w 0x1b3c189884306de 0x1c6c3e7835d0692 0x36c3cb87650f56 0xe3c16b81288693)) (q (w 0x210c1b7827304de 0x1bcc03086cf0626 0x1d9438d87cf0692 0x36c3cb8043065a) (w 0x14a094c9130be6 0x9cc13783510816 0x1b3c189884303ae 0x152420786a900c2)))) (q (q (q (w 0x1f3c09487dd03ea 0x15cc3b287ab0e36 0x14ac06d879700da 0x2ba41b940538f9a) (w 0x1fc109825904c2 0x14c3ea81a9108a 0xb2c03680db0f2e 0x1812029c7650086)) (q (w 0x23fc3b2406d92e2 0x4a6109890281b7 0x1f5c06d889b0f2d 0x75e50380db80a6) (w 0x2d320fac69b0b0d 0x15941ef840304ae 0x1eb468f81f50b0a 0x14c3eb88c30252))) (q (q (w 0x36c13085d50086 0x1ebc0f98d1283eb 0x22040fa87d3097a 0x36c13081d70f2e) (w 0x1f543ec87ad0baa 0x10c02987d70252 0x2ec40d8858281b7 0x7cc10285310a8e)) (q (w 0x1b3c52f85f08363 0x1eb40d88b4c83af 0x6c602987d70086 0xc4c2b2857f03ad) (w 0x33941b985c71762 0x1f4c25e81b104c2 0x1f543e887650f5a 0x14c3eb87f30f2e)))))) (q (q (q (q (q (w 0x1c4535871c8363 0x1f6c0d88bbb0a26 0x1f643d6812901b6 0x36e02987d70086) (w 0x161a094cd090fb5 0x2b5439f82e70c46 0x13dc06d80430252 0x14c3eb87db0a26)) (q (w 0xa1447f87968253 0x14c3eb876504c2 0x175444085e08363 0x161c27e889b03af) (w 0x1f5c0948c190362 0x1f5a094c0db00a6 0x75a0fac0531136 0x1f5c2c3826f89fa))) (q (q (w 0x98447f427380a6 0x1d940fa879704e6 0x15fc54d85f08597 0x1eb4597854112e2) (w 0xd2667282610fa2 0x164433d82ef0a21 0xdcc1b88311135a 0x1c6c3e787d5097a)) (q (w 0x84c1a442ef8fa6 0x1f6c3eb826105de 0x1f5c5d982b486a3 0xbd40b6435b80a6) (w 0x13f427385910952 0x1f542c382ef097a 0x1e5c1a8835b0426 0x1f5c02187d90eca)))) (q (q (q (w 0x1f4c06d87dd00a6 0x226c16587db0252 0x344a165c0530fae 0x7cc10987d5097a) (w 0x14c3eb804306b6 0x1f742d487db0fa6 0xdc42fb853085df 0x7cc10987d5097a)) (q (w 0x30ec29843518fa6 0xdc418885f70a5e 0xd243ea84bd06e6 0x1e5c177826106a2) (w 0x16a42d787db03ea 0x1f7409487d30596 0xcb43b287cf01b6 0x1f6402987d70086))) (q (q (w 0x6c43ed40db847a 0x25c468487ad169a 0x14c3eb84c9072a 0x10c06d84cb0426) (w 0x10c0368a7481b7 0x14c3eb84cb0ab2 0x161444089e680db 0x1e5c38e85c70253)) (q (w 0x14c3eb85590c0a 0x6c431284ca8363 0x1b410680530fae 0x5e2036c4cb0086) (w 0xa541a2814f002a 0xddc5a9837505ce 0x1b43f986090c0a 0x132c06d80430ab2))))) (q (q (q (q (w 0x283a036c0530fae 0x306400a86cf1792 0x36c3b287070fb6 0x1b426480530fae) (w 0x1f6c60c859083eb 0xd0c4b88d090546 0x1f6402987d70a72 0x1b426584c90976)) (q (w 0x1c720fac1f50086 0x29d4106853912c6 0x132402987d703ea 0x2b520fac0430996) (w 0x1f6c165cd090e7e 0x27a429c8a7485df 0x7d43cb84cb062a 0x10c3b280530fae))) (q (q (w 0x1f5c264806d05de 0x259c3eb42ef80a6 0x67414b84c900a6 0x7d406d82ef0342) (w 0x1d243b286a90b62 0xbbe0fa879701b6 0x9bc2c382610161 0x14c3eb87db1832)) (q (w 0x7d43cb806d0fba 0x2c43ee426f85de 0xbbc0fa879700da 0x132413785131246) (w 0x75a036c0530fae 0x174445441d79832 0x2c43ed8297033a 0x36c3b2879711fe)))) (q (q (q (w 0x161c1308581046e 0x7d63ee80530fae 0x1d2452a80f91091 0x2f94148806d01b6) (w 0x21941ce81f504df 0x14c3eb858704c2 0x98413741f58a56 0xa5e02987d70b0e)) (q (w 0xc4c0358a5f0d9d 0x1e5c47f83730fb6 0x1eb40fa8565052e 0x9842c087d10eca) (w 0x7d602987d70b0e 0xdcc1898d330d9d 0x1f443b287ad0f2e 0x1b452c858704c2))) (q (q (w 0x7d43ea80530fae 0x320419887d283eb 0x1d940fa8be50522 0x161c130806d0e92) (w 0x7d606d80530fae 0x1f6c47f826f0f2d 0x161c130876503ea 0x30620fac0530fae)) (q (w 0x1f32137c5a70c0a 0x172c3038a230476 0x1c6c3e785670e3a 0x1f643e887ab0f5a) (w 0x22044f481d70e92 0x145c27e80db0f2e 0x7d428987db0a2a 0x181211dc0530fae))))))))) (q (q (q (q (q (q (q (q (w 0x3e45b142978b96 0x306407cc7db0bc2 0x15fc14a871d052e 0x8ec1ba82610516) (w 0x13f406d87490eca 0x7d428987db0a2e 0x3e211dc0530fae 0x9842bf829504de)) (q (w 0x36c3a4876506ea 0x7d428987db09fa 0x75a07cc0530fae 0x1e5c44089e90aca) (w 0x1f6c11d83a301f2 0x1f443d685150a26 0x7d427e80530fae 0x1f6403187d481f3))) (q (q (w 0x182c3e4890280c7 0x1d9405883308477 0x80c0b5426f8e92 0x3bc0b4420391f6) (w 0x80c044833514ba 0xb4c5428a430c72 0x98c2c2855d0e3a 0x1f6c28f826f04c2)) (q (w 0x1c6c3e7879703ae 0x14ac021832d0f56 0x13f4031823b0fba 0x1f4c3b281b303ea) (w 0x36c3a4806d01f2 0x1502044c0530fae 0x22434e85850f92 0x3e43e981b300c6)))) (q (q (q (w 0x1f5c3b281f509fa 0x1b406d874900a6 0x1f5c4d3871c80c7 0x2c5c3eb406d80a6) (w 0x1a9c5b4408980a6 0xafc2e186070b42 0x18c044806d01b7 0x2da42d0406d8086)) (q (w 0x21da044c6a7057e 0x33945a68211048e 0x181c35380890e3a 0x1f4447040ef8f5a) (w 0x1eb42e18ce50b82 0x170c38e8ce50b0a 0x1f5c021806301de 0x148404f40ef80a6))) (q (q (w 0x27a42b2809f8746 0x1eb42dd85c11102 0x18c02987d70fa2 0x27a07cc06d0f2e) (w 0x181c1fa87d10f5a 0x31b44a6409f8c0a 0xa8c47f826105ee 0x181c04f84370b42)) (q (w 0x22a43ed409f8e92 0x75c18a809e83af 0x1d9402987d700c6 0x1c7407c806d0f2e) (w 0x6c40dc409f81de 0x18c04f819d057e 0x27e077806d0086 0x27c2b389d50251))))) (q (q (q (q (w 0x1e5c03180530fae 0x257c3ee406d80da 0x1ce204fc79700da 0x1d9404f86f300c2) (w 0x30c17c409f8f2e 0x1cc4542816902da 0x1c6c3e78c8313f2 0x1b43ee87650f56)) (q (w 0x30e44087970fb6 0x1aa4030895f0de5 0x18603687dd11b2 0x22043ed809f0185) (w 0x13bc4f7825c813f 0x1c740918337025a 0x1c45a686b10426 0x1eb41ba809f03b6))) (q (q (w 0x1f5c03680630fa2 0x219a061c04300a6 0x2f8413985a70d4e 0x1eb45a6889b0422) (w 0x1f5c3ed804300c6 0x1a42077c0c300a6 0x1d940d9831500c2 0x1f4c3ed80ef0e92)) (q (w 0x1e5c02987d70a2e 0x1c72030c0c306ea 0x1eb42df85bd0472 0x3be25d84e68187) (w 0x13f403180c31662 0x1d940d987d70a3e 0x30e0298061114e 0x311438e869315d9)))) (q (q (q (w 0x144c06181db00e2 0x1f5c3d680610a3e 0x186021806300a6 0x30e1a182130d25) (w 0x3e667282bf15da 0xcc2077c0ef15d9 0x1d240d980ef04d6 0x1d9428988a701f2)) (q (w 0x98427e804300c6 0x3be02987d700c2 0x211c3e984c50259 0xafc1a181b903e6) (w 0x8f404f828b0e3a 0x14c3eb80630eca 0x1840f682610086 0x22041b9409f81de))) (q (q (w 0x76c14281298f2e 0x18413080ef013e 0x1f6a030c0530fae 0x1a9c562409f91fe) (w 0x4a436185bf152a 0x1f5c672828504c2 0x3be021806300a6 0x1e5c07780f9013d)) (q (w 0x14c3eb8765050a 0x27e130804300c6 0x116425c840d0945 0xd7c2f787cd0326) (w 0x1aa43ed83110616 0x2c447f837306e2 0x1d943d5871b0f9e 0x1b43ee826100c2)))))) (q (q (q (q (q (w 0xa2c1b2871c80db 0x1f5c03687970522 0x27c021806300a6 0x1f4c2628a5480db) (w 0x1b404f806100c6 0xd0c0f988468163 0x131403e40ef84c2 0x18403187d30162)) (q (w 0x3bc021406d80da 0x27c3a4876500da 0xafc439833080fb 0x27c3a4806d00fa) (w 0x18c3e8876504c2 0x10e02180530fae 0x18402985870fad 0x14432a40438086))) (q (q (w 0x4ac4b580b90852 0x5a40b5801b0bd2 0x14e25c83bf024a 0x18622d84610cb9) (w 0x6411382e111cd 0xdcc059810903be 0x17e200cc16d0216 0x25b422840638b52)) (q (w 0x169c1db8b4c80db 0x151440684bd0b22 0xa8c40a84c900ce 0x2bc41a188530ce2) (w 0x1efc33681c9100e 0x81462b4067838e 0x19e0de87f700ce 0x1f60e387bf0cd9)))) (q (q (q (w 0x27e09d813d0ce1 0x2d343d182611161 0x1bf43fb87bf05be 0x71c03e809f040a) (w 0x62a033c0671032 0x1efc0338c311126 0x19e03e81bd0fee 0xc1a03ecc3718a1)) (q (w 0x641b7406780ce 0x1ef40b68169009a 0x663d187f50e5e 0x384058ca7f068d) (w 0x255a05cc0670167 0x29340e487510d26 0x1862077c2110426 0x844016867101f6))) (q (q (w 0xc9400c40f980ce 0x1b6c3eb846b0f46 0x2bfc5a380fd0033 0x97418182c1056e) (w 0x84440b80e10fee 0x2e407c80670f7e 0x3ec03e801881f3 0x38407c81c70ce2)) (q (w 0x2e40338211102e 0x3bc42e86708033 0x1d0205cc06718aa 0x2f8416d84bd06f2) (w 0xa8c15b880703aa 0x13ec618837106e6 0xcc10282610606 0x204c5cc8031005a))))) (q (q (q (q (w 0x19c3fb87f50e5e 0x205426580190baa 0x12f461340ef901a 0x238c40380f98b4e) (w 0x3bc57f83030392 0x205400c80670f7e 0x2e63eb880d0172 0x84c42e88130ce1)) (q (w 0x2e43d140ef80ce 0x1f418140b981de 0x19c3df8aff0ce2 0xc0c61f8c3080fb) (w 0x1fdc5ea807d0062 0x2c203ec0b900ce 0x19c05cc0e10422 0xc543bc406780fa))) (q (q (w 0x4d43c5407d8f1e 0x4262a98ba881df 0x1aa085c2690491 0xf2429241259296) (w 0x4ae07b87d88253 0x6c61ee82150a89 0x21120d9c0e71059 0x75e109825b03ca)) (q (w 0x2d5a0efc0fd0a65 0x28c08d40cd819a 0x53c07140a3823a 0xe641e4805e81c7) (w 0xadc16187410a4a 0x46e13d810280bf 0x100a0fac01501fd 0x2bc101c389070e)))) (q (q (q (w 0x1822057c2c1031e 0x5fc0da82158e52 0x11fc1cb807b17e6 0x17bc2f58741087e) (w 0x81425981ed0502 0xa344098023067e 0xb04161884510d2 0x3f460082ff056e)) (q (w 0x5b211cc8c9015e 0x98e156823b922a 0x9ae34a814b0d55 0x123c304853b0161) (w 0xec41ef8c170972 0x9be22c83971802 0x1824054814f02f5 0x8c11b8235068e))) (q (q (w 0x9ce15b8355015a 0xddc14d83c302f1 0xa2e3f98bdd06ea 0x1ca2146c4ad0761) (w 0x27d20a4c28d0292 0x5fc0a4860914fe 0x5265b782730516 0xb0c1e4826f0e81)) (q (w 0x9be15b80af01c2 0x146400384c90291 0x17b42f78c5f0a46 0x300407082c304de) (w 0x37411c88c90052 0xb0405780fd0732 0x182462f4149856e 0xfc41ce847f0bda))))))) (q (q (q (q (q (q (w 0x12e4247840307be 0xcc60080e1182e 0xb0c05780fd0292 0x66c10d834684df) (w 0x5a403581230a4a 0x1f8a139c459055a 0x9cc0d7428d9176 0x17b42d38591051a)) (q (w 0xa8c137845917c6 0x3f40a4823901c2 0x8e41618155015e 0x1f645e9899684e7) (w 0x100a14bc7e90523 0x317c170c39d07be 0x300413784590bda 0x2bc13985f30066))) (q (q (w 0xca44ee892684df 0x1b82139c4c91192 0x1fb43ee82ef8296 0x3f40a4800904e6) (w 0x9ce05782c304de 0xbde28f843d000d 0x1f4c3f1814b0dad 0xefc508868a8653)) (q (w 0x2f44cb8a1f0886 0x109c54140bd892a 0x17cc4cb80bd08b2 0x42c2718594817b) (w 0x1f343f387990836 0xdd41948827017a 0x7b42b8846703e6 0xbdc02f819b03aa)))) (q (q (q (w 0x17cc3a084fd052e 0xadc151826f04e6 0x3f4464814901c2 0x76c16180af0992) (w 0x83405940bd8472 0x13e428d84cb185e 0xadc16180bd09f6 0x2be057803305fe)) (q (w 0x86a059cb4706e9 0x3fa055c0ab0462 0x6bc3f640bd94be 0x1f9c3bf868a8217) (w 0x110c3f341498f32 0x8c659b87988437 0x7d209ec13d11a5 0x3c46480b30006))) (q (q (w 0x2ce16082b7015e 0xbfc001862f03e9 0x2a2057c2c1015e 0x40c258806f02f6) (w 0xc00a80470a36 0x1be134836c808f 0x2a636d86d90dc2 0x1f743eb806f0fa9)) (q (w 0x15840a480a90296 0x225c02384c900df 0x5416182b703b6 0x545f3835509fa) (w 0x5e40f484b0808f 0x1ba054c377060e 0x13f418384cf09de 0x2f9c05481db112e))))) (q (q (q (q (w 0x23c023406f802a 0x2bc15b82c300de 0x11e15b82c30e82 0x25c52d88ad00bd) (w 0x22f2023c0470422 0x25c31f8ab71192 0x17e00782b70422 0xb0c18382cb03a1)) (q (w 0x31ac00180af056e 0xadc161804700be 0xc1c63483aa808f 0xadc161810318d6) (w 0xab4390405f815e 0x11c18381db039a 0xb0c0578b1706b2 0x1be5ea819b0582))) (q (q (w 0x1fa436887350f99 0x2f240ed82ad0153 0x1bc1618bd5002a 0x31341458b5280df) (w 0xadc1618375046e 0x2f5400a81a30336 0x2344263406f80de 0x2cc13187570e92)) (q (w 0xdd41e68c4d01c2 0xb0c4478103187e 0x275a059c06f056e 0x7943558307010a) (w 0xab43f08c8b189a 0x5261ba806f056e 0x620bdc40f0355 0xb7c141827d07c2)))) (q (q (q (w 0x1bc15b814903b6 0xab44f5401986ea 0x644d382851916 0x6603782b706ea) (w 0x17a0a4c2130a81 0x2cc00c85d5161e 0x6f4089401980de 0xab445c405f85e2)) (q (w 0xc1444a80c90e42 0x224402f801912c2 0xdd202fc0190606 0x1f84156874f0682) (w 0x243a00cc01900be 0x226c14184b908c6 0x17e304848f06ea 0x872037c27d0c99))) (q (q (w 0x2f5c12c863b1082 0x442059c27d037a 0x2d2c142828302f6 0x14ec1d88a228193) (w 0x3f44098c0102f2 0xc1c1ba828309b2 0x226c17380a706ee 0x446181867300be)) (q (w 0x44402c8097053d 0x226c17380a718fe 0x2ea43df40a78606 0x29c00488b5021e) (w 0x98402f889b0a8e 0xe4c62e40a786ea 0x16aa087c38d0712 0x31c05f82eb0c02)))))) (q (q (q (q (q (w 0xae41f2830502f2 0xfc41da40bf80b2 0x9540e481c7072e 0xdd40538251021e) (w 0x136461f80c91136 0x13240d8411180be 0x6ae30385c302f7 0xbac0ab810d02f1)) (q (w 0x43618281ab0c02 0x15b408682bb02f5 0x43c05f81c90222 0x29c0e3889b04a2) (w 0x3241bb83750506 0x2f5402f84d9187e 0x226c1418b8280bf 0x12e202fc05f06ea))) (q (q (w 0x12541bb81731792 0x14a053c05f103e 0x125439b87c50ffa 0x643c78701103e) (w 0x1bca053c05f014e 0x1eac38d87cf00a6 0xaec18240bf98de 0x29c4b480be8193)) (q (w 0x29c5e384b8817f 0x228a05fc1db017e 0xddc0ba83750272 0x17c05f849511a6) (w 0x17c33480bf83b6 0x2fc309801903b6 0x181c3f640bf8032 0x15c408487ea821b)))) (q (q (q (w 0xc1c18282510756 0x132433e87ed1966 0x9842dc87e70fc6 0x322c44d83750a0e) (w 0x643c08bd50166 0x6465987808167 0x1fac1308ba88213 0x1f8c3f38c0306ea)) (q (w 0xc14582889b05ce 0x151c0378c8b0212 0x1be5ea87b10166 0x9442b883f90821) (w 0x17c05382610506 0xaec60183750992 0x2c14151889b05ce 0x1bc5ea8307060a))) (q (q (w 0x1bc11e80be80bf 0x644168b78814f 0xa0c14280e100de 0x44a02fc37500be) (w 0x30fc02f8bd51192 0x157c3e6405f814e 0x1f32037c7810da2 0x1e04053c82d01d2)) (q (w 0x2ce15680150da2 0x310205fc29506e9 0xd0c1a38673029e 0x1d9c3a9825c8213) (w 0x2d2c0de85ce821f 0x1f9c410824c8223 0x53e2a583748273 0x76a0abc39707bd))))) (q (q (q (q (w 0x6600c805f0166 0x17e18180af060d 0x1aec34b8465131d 0x27ea057c6ab0d2a) (w 0x1e92059c84d14ee 0x1e843cf87970cc6 0x5ee1408c6c82f3 0x17a0d5c1a114e9)) (q (w 0x136427841d18386 0x8e60cf8d3483eb 0x22f204dc09b0291 0x6145284149834e) (w 0x4963f98124830b 0x1dc2112c3830449 0x10f404d410f821e 0x9361f883de8137))) (q (q (w 0x2752131c4630bc5 0x14641d1860707ea 0x984561426f8b76 0x606447818084e7) (w 0x1f8c3f4828d09cd 0xa5623289968517 0xa4a081c6730205 0x1c5c3f542979836)) (q (w 0x1e0214fc7670da2 0xab63b386d10366 0xc1a15cc2090569 0x81c12f42cb83ca) (w 0xb5411f42df91e6 0x1d7216ac2fd05f6 0x125c029407d80fa 0x3740bf816280a7)))) (q (q (q (w 0x58e21f85d281bb 0x2e5a175c475149d 0x6f452642f184fe 0xca60be88ec85ef) (w 0x1e42198c2bf176d 0xcfe45786eb06c2 0x97a08dc2810235 0x1a0436f43418882)) (q (w 0x7d42a243498dc2 0x214402c43518a7e 0x3dc3b6435587ca 0x9400c804286b3) (w 0xd6e2df8b30804b 0x51a1aec4fd0aa9 0x31543ac4147877e 0xd962d38a2886bf))) (q (q (w 0x1e843b788ff1021 0x1e7c62187a686db 0xd0a1bcc3730f46 0xa82066c347019a) (w 0xe3e0cf81a317d6 0x2c321c9c135191d 0x12041a343959216 0x1c2c15182a6872f)) (q (w 0x1e543e389570b4a 0xe2c00780130f5a 0x1ba2153c38d0012 0x201a1e1caf313ee) (w 0x1f5c40a880d0cc6 0x1ba400c86ec878b 0xf3635e831b064a 0x84c1c683890a89)))))))) (q (q (q (q (q (q (w 0xaa219dc33b079f 0x12f43c342a98956 0x2e143b743e18f12 0xfd615a801487df) (w 0xc621fcc8630861 0x30c418443198b76 0x8c1aa8220881b 0x71c4a7825d0966)) (q (w 0x1e7444b879903b6 0x1c4c04980190f2a 0xb32011c0190f2e 0x7ac33a42218892) (w 0x1232166c05f0606 0x6444b4411826a 0x1b241518b5a8833 0x7cc00c8955067a))) (q (q (w 0x1c4c0e3894f0ef2 0x643bc81350032 0x106620c81da883b 0x264125441d883a) (w 0x1e5c20e87130832 0x3c40b3424b8032 0x21404380010176 0x5e420d858f05b2)) (q (w 0x132c341879f097a 0xbb40ed80b30f4a 0x1c4c00b87110f26 0x8c20e832d0d46) (w 0x6412587a10f2e 0x17d430187a88047 0x2ec2a389fd091e 0x24741ea80010a62)))) (q (q (q (w 0x132c2c586830f3e 0x1c443c982ed0f4a 0x1e8419680170f2e 0x315416c85a70032) (w 0x5e0e3894f03e6 0x3154265868302f1 0x1e7a00bc019002e 0x1e94265868314f2)) (q (w 0x106c00b80190f42 0x643cb8c550f4a 0x1c4c20e824b0046 0x8200bc0190f2e) (w 0x2bea011c267010a 0x2ee3f387e5051a 0x59e3ea89550db1 0x2aa0bcc56f0fb1))) (q (q (w 0x21f408140ab8a0a 0x83e001820e8497 0x13343fc8c270f9d 0x9ac354441989a6) (w 0x99c04284a484d7 0x71c00a826b03b6 0xc0028017060e 0x99c018805e84cf)) (q (w 0x1a0c62a84ca84cf 0x54632826a883b 0xc002801703b6 0x19c1c7811a884f) (w 0xadc00c826b081e 0x2f2462a8961182e 0x24001818b01c2 0x26442881c704ba))))) (q (q (q (q (w 0x1f9a133c267084e 0x1fac368832510aa 0x89c21985ac871f 0x178c40a87bd0e5e) (w 0x17943218cd906e6 0x109e25c83e7064a 0x5c213814b0fb5 0xfaa213c003000a)) (q (w 0x2eac1fe840b0cb6 0x1b2c36d8491194e 0xf9c21386df0d7e 0x1400b838f0972) (w 0xe3e5e484190006 0x201c36b832507f9 0x5c5e4838f1012 0x1b7a1c7c003000a))) (q (q (w 0xfae3ed881b0e6a 0xe3e62a838f03b5 0xe9c1f384910549 0x2f24368857b0972) (w 0x1b4c36b86cb0dba 0x15cc133809d0d9e 0x1400b8477054b 0x52c3f544278006)) (q (w 0xe3c15284270fb6 0x2c2152c01518aa 0x384201841d0a7a 0x7341d98683060e) (w 0xa961338093054a 0x31d2107c20f0a51 0xc0c1f582b7064a 0x1400b8bc906e6)))) (q (q (q (w 0x97413081f70006 0x24c15281c70966 0x1a4c002864704ce 0x12cc391820f0a9a) (w 0x71c1338b150126 0x176c2bd420f854a 0x10340d287d10ff6 0xec4a38037074a)) (q (w 0x12cc0fb820f01fa 0x99c04982a5038e 0x140428780aa806f 0x74404981f51192) (w 0x4c462a84c90076 0xadc00480030316 0x90a098c0fd060a 0x1c1a3813f02e2))) (q (q (w 0xc1415b81311192 0xc00280fd0076 0xdc0e882670126 0xf7c03c8c408263) (w 0x100c1d58b6f0156 0x24c004800309be 0x2b32055c02b0992 0x2b2107c3ab0b8a)) (q (w 0x24c055820f10e6 0x209462c82b70056 0x6462a805f1366 0x4c401b81d104ce) (w 0x24c0e6805e8127 0x46426b4093806e 0x135a055c3a10736 0x1b544bb872d141a)))))) (q (q (q (q (w 0x135426d81a30fa2 0xdc0e88093034a 0x71c02f40938262 0x1a01bc0370126) (w 0xc01b8b6b1192 0x1ba049c099038e 0x86a08cc8d30972 0x2bc08c806f081e)) (q (w 0x1d1420140af804a 0x5fc32980af036a 0x394259882518fa 0x6404981ed0502) (w 0xc01b8b6b000a 0x24e04c81c704ba 0x71c0498a630605 0x216c3418128815f))) (q (q (w 0x2644a784030a7a 0x4a60e38825033a 0x4a439181eb0ccd 0xc0c17282e70032) (w 0x2640e388f30ca6 0x4a601b80030126 0x1bc22e897308a9 0x38405781290232)) (q (w 0xb340e38037060e 0x24c18182bb05ce 0x71c66b81c7000a 0x24e414878080df) (w 0x2be523834b1369 0x1dec38680230d41 0x98443980af0f06 0x52011c2a30b0a)))) (q (q (w 0x32440b440af80de 0x1f9c2cd87ec8253 0x32444f241318f02 0x1e0422a84b90252) (w 0xdc05780250253 0x3bc4aa86da836b 0x134441d83f683a3 0x11640d784650692)) (w 0x107c5d5004a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,990911227583766667),(6,1026919682631073931),(8,1026919682631073939),(10,1425561),(11,100615112966208),(12,1581239),(16,30225580753343826241011726),(17,41875570512317759164742105355803697199),(18,1523798),(19,139104933019800),(27,12550856839),(28,7084234324780115484736),(32,7416311777693990502540),(33,1491030),(35,9298280512273448853643),(37,819750799357435930),(41,3689785700193608679453),(44,873798942822842502),(47,136901748514982),(48,123314123386405015691821122),(49,563016481593196636),(51,1080966727188471920),(53,1139547611097399488),(54,2028458864109022075338154135601158),(55,136901480013959),(56,1085474175374975149),(57,1139547061408858291),(59,4624914337871612715603280488677516),(60,139101979648157),(62,9150449853955188408377),(67,7181320203),(68,1099011914573766837),(69,163421989087055435124835434502),(73,8633913975198041112623),(77,1058470169796796589),(79,8855279414832968810608),(81,7969682573058819367055),(83,6442934297),(84,133051108294744),(85,16711983278),(86,58034933374622454298820744),(87,136901479833735),(88,12550750230),(89,16308986039),(90,468430992672743497),(92,102816082485387),(93,76171182126845782951460938),(94,616563056342643179739413627014),(95,16174817425),(97,1035952721415782575),(100,133602945179798),(102,102815746982031),(104,1085489020795371696),(109,139104529899701),(110,4462655057415105371022402516025484),(113,8154168030943002083464),(114,1089973376687399081),(119,131953878499355),(121,1094500065857601704),(124,1103445137805860951),(128,12215058583),(129,9335079442970366541992),(131,138550948364302),(132,9334966834837874622625),(133,138548666663001),(134,134155183554656),(135,72542670439841552959389750),(136,579424854020289055635369484460),(137,1026921332435419304),(138,109413219557542),(139,8965919329280017539098),(140,1135009371148976216),(141,8892357563211104788655),(146,76473745654670720771915970),(148,102264782643258),(149,133048557821975),(150,133605830910133),(152,9298239979321207300143),(155,128107668996248),(156,72541969292386527460245518),(158,1135009920837574749),(161,127005338452103),(163,16617216149368260847663942678272516122),(164,8412526041763293757582),(165,6510272537),(166,1139539910891774108),(167,9335174031211019157697),(168,1135007168165773366),(169,9297978721614015684634),(170,16241770610),(171,128656485195914),(172,252231818991026191),(175,9335142491166260265074),(176,9335142471920310231127),(177,1135043461982658740),(179,128653061865498),(183,106114214764689),(188,133051108442138),(189,132506654728361),(192,1139513522142937256),(193,1819518574713471015),(194,262473513392659557448776220682),(196,7718191139),(197,7158178974346683531402),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(213,1089973926376087722),(214,15368724572),(215,1134990677303369817),(216,129207784300683),(217,3959873561),(218,136901479686202),(220,1053945129088696492),(221,1135039057157169240),(226,873798944970449034),(231,8523413684433464967302),(232,1080966175351767127),(233,1035927981128999046),(235,1058448728514699406),(236,136905372786861),(237,1425454),(238,1040455770481967273),(239,824242854582894678),(245,136905574031512),(247,134700644655253),(248,8633995071330502918279),(250,130304208887976),(251,842269349196734606),(252,129206173704365),(255,1058472369826644083),(256,9335174029561080225960),(257,1597582),(261,8412557571358463312011),(263,5050889499949140114610459855560793),(266,139104060252316),(268,1135012665723912256),(269,131951596798041),(270,1053944578930204810),(272,75263601782418347842527303),(273,873801144329453714),(274,2332724718724998253256490438705158),(276,136905372475561),(277,842259452384034912),(278,1121459536181084242),(280,864776898751496253),(284,9187564028380759531673),(285,79171280035862),(287,282270278373146871828672757766),(288,2515318406800869481699318296150082),(290,69823804402924402805981206),(291,96768768680071),(293,1139531664017686696),(294,130307833028746),(295,76473450479738993033724076),(305,544999333096513592),(306,517967839056322615),(309,10201726992),(310,102816283287577),(311,626472924476840515309997293762),(312,66524815892497),(313,96218407903247),(325,8929278100439044980774),(326,1053968764360220768),(328,1089954681096912993),(329,1135035756072149085),(330,68725987008537),(331,72846414500736553133547613),(332,1089995916877160617),(333,8855504605810728960144),(334,138550948364315),(335,1116992773347344434),(339,1117026311338459323),(340,139104530112669),(342,102266796441696),(343,1135043453593067613),(344,127005875372207),(345,282280554095039643588122443794),(346,8486322025807343861928),(348,71032878224385271357874344),(356,837769598330101906),(357,100617193595030),(358,626472924513774509461622423698),(359,1089973376486105234),(360,12215058491),(362,2312358120432929795938135138451462),(366,1116992773347090489),(367,8633913992245639692430),(368,1053959424081772682),(373,9335043359742018125849),(375,1134990677303369815),(376,96218610016391),(377,7158178974345274146950),(379,1094477526070583465),(384,100616455241779),(396,76473745663674071266197698),(403,9298276008122253246514),(404,475423382503541968087664427144),(405,13557612559),(407,68725987008571),(408,1099011912292016284),(410,14942159963120948363279),(411,623996742093032377854448730280),(413,1058448728513847352),(415,1135009371148263485),(416,7158142941151282643090),(424,1058470170803470504),(426,7158160958848662446218),(428,1035927976699158551),(429,136905506963637),(430,128104312660038),(431,1094481374629781661),(434,1103450635766685788),(435,12953395345),(438,9150639008438073245744),(444,74962256289195864613126192),(446,8412557569709464420508),(457,12483526683),(458,9335043356442812178487),(459,102815746982023),(463,1026919682631073959),(470,1468229558448218118),(471,76473708765688922161709228),(472,111064164450439),(474,8486412110995305644166),(475,1139544862251368625),(478,1103514962096447634),(481,100066027823118),(482,8929305124244288307250),(485,136905507012789),(486,702645112874147868),(487,129205704024239),(491,1486246156249423882),(495,128656552321162),(496,8634112156672665083962),(498,100617461899411),(502,1116998272919207993),(503,8634112154473641828406),(506,8486322025807008301209),(507,73148498426729119549341864),(508,601709890642776143012215996550),(509,139104596271192),(510,544997683224911928),(512,842269349196734603),(520,5503533115),(524,1982565),(527,70729023424472431063023751),(529,14228807826),(530,16242073746),(533,1058457525144404102),(534,112434676557185976996626482),(536,1058448728716075162),(546,128653061865561),(554,837753100084912186),(558,702645111263797276),(563,548886),(591,68723839295538),(596,3288653839),(600,8412557569709195894923),(601,824254950418817166),(602,1103484724587069579),(607,194620672491619),(608,12550815766),(609,247606446115881703097323814922),(611,63227824889878),(612,16242229475),(613,16242262243),(616,9335174016363987919017),(624,67128468243458542767206983551720685602),(629,1080949682140356701),(633,1040456322049695886),(644,68727262158908),(658,1080992019110232232),(659,138546787590233),(660,1117024664621220008),(673,70126220951324129169359015),(677,9335174031211019157681),(678,127558852468871),(689,1058458625931321514),(692,16376553667),(699,127005405601927),(701,63227824889926),(710,1135009370880311383),(713,7158178974346951868550),(715,98414009008210),(717,563012080190840879),(719,102262702284858),(729,18777373921608059592012769921887248418),(730,9298240006265349996719),(731,13724936101522781667380),(742,11419275138694105665279225301307527153371190722594),(743,8633913992795529773222),(755,9335174030110165246157),(756,6510190618),(773,139104396075184),(774,14351864145614343323654),(775,12953428139),(776,14499438098204019736582),(777,136351924822074),(778,14315123789751604543522),(779,2312442300355490579888528234397714),(781,15089733908562725388294),(782,15089887040847405711394),(783,9186996510498763456534),(784,837768498281513018),(787,133605830836370),(789,3187043),(790,3187015),(791,102816082608267),(792,842259452384034902),(793,8117382631936224346265),(795,8965991420966634496134),(799,1085468127255666827),(800,63779392643122),(802,134156727894237),(804,5792966772361025167496),(805,5792971277609987088524),(806,873798944836411561),(807,50780788071051228687237254),(808,3350845),(809,12483518599),(811,3252597),(812,8117382642381584810124),(813,14942313105852063088706),(814,15052993570294320398402),(815,1035908187906162790),(817,517972787932618802),(818,3187019),(821,1085468127255675049),(823,1089951383434608754),(825,139102986346675),(827,133605830647955),(828,563013731605815355),(832,139104932790453),(833,127008761110663),(834,8633913996643820191879),(835,1116972981198831736),(839,1053922586415644778),(841,15705358563),(847,8486322008206566809616),(850,15571148995),(851,134156727574675),(854,102266795638811),(855,69520134529876093897367686),(856,8966144543353965183130),(857,133603750527158),(858,6174687291),(864,684627416971264024),(865,9187573055923462799541),(882,5838954521),(883,139104530170037),(893,131954281414720),(898,139104530301109),(901,819735405792378934),(903,837749804301860922),(908,134156727894228),(910,98967590600790),(912,80273610948704),(913,1085463728604979342),(918,1089970077414260850),(922,63227824889881),(926,1135006073687965820),(930,111611974123661),(931,96768768688267),(938,1062978718233125003),(940,8965991420967171367046),(941,1022419930287661190),(949,1121523314097250473),(959,1135039063197065312),(962,7158178969948368552070),(985,5838921757),(986,133605831123122),(988,73446708122085550532780070),(1015,1035926881885814886),(1017,139104932995265),(1025,8412557571358933221526),(1031,909805197772652631),(1040,783705507583754289),(1041,13429788191944845393964),(1042,13356163207),(1045,1117019159009239136),(1046,483350),(1047,136351925075990),(1049,12550815771),(1050,12483035163),(1051,544999334170386520),(1053,139104933011672),(1054,12483526678),(1056,15839617219),(1057,35737819283481),(1058,1058448728514674830),(1061,1058470169796796572),(1062,133603213631638),(1063,100617059221639),(1064,100617059246215),(1065,133603213631658),(1067,1080949679992873053),(1068,5838954551),(1069,1121515066753458342),(1071,483342),(1073,8965991420966902775942),(1076,100617126535303),(1077,3691192334),(1078,139104596893867),(1079,1058470720290775182),(1080,10201784459),(1082,1139543212648317130),(1083,80273610948694),(1084,1134987379708313724),(1085,75261535936264067276226700),(1086,16980418780),(1087,133048558297105),(1089,1040432131183337622),(1090,136351656386614),(1091,1121529912374952103),(1092,1116998272918749241),(1093,1040455772025577647),(1094,14315123807345938333762),(1099,105565397712943),(1100,1058448728581857446),(1101,16174817455),(1104,9298280537558256320614),(1106,1139547611231748312),(1108,136905574195369),(1109,63227757674522),(1110,1040432130981970062),(1113,842269348726947979),(1114,15503745190),(1115,16175169705),(1119,10469769243),(1120,138555110088899),(1121,102816149790859),(1122,596758131740044746872449204366),(1123,8855274888140710928435),(1126,102816619372691),(1127,132505715417264),(1129,16912711773),(1130,102816082534539),(1144,842203920335069206),(1145,8633913992245169733770),(1150,563016481593065532),(1151,66524816007216),(1152,544997684231733304),(1156,1080916691489529873),(1160,517967838720778295),(1161,79172421296214),(1164,96218677321870),(1166,517972787932512298),(1167,1139547611231699156),(1168,1090003058870198289),(1170,1080949682140356636),(1174,563012083009683516),(1175,12282150963),(1177,7084252354570109820987),(1178,1026942225639629000),(1180,8855301946026721869968),(1181,68727597703255),(1183,119302850756663),(1185,2535600816102142132265419658395682),(1189,76473450479740094625972418),(1191,96218677297287),(1193,100062001291290),(1194,5838684185),(1195,1094498968359362743),(1197,563016481593032760),(1198,68725986967626),(1200,12282380423),(1204,12953297049),(1205,6174621755),(1208,134702725243050),(1211,1099011914909311159),(1212,6510272541),(1213,9150404794861318774800),(1214,237590),(1216,5838921754),(1217,1116978477548625975),(1219,14831853656),(1221,1171478),(1222,68727262249057),(1223,68725987016733),(1226,100616656593031),(1227,8389402712),(1228,48384350666807),(1229,1121515062860415036),(1230,1080963975791517750),(1233,544983387359035417),(1234,15089828501748159987722),(1238,123617277192009961460531234),(1242,3959832618),(1243,14161469587),(1245,136904701575337),(1248,47832514355250),(1250,96768768655495),(1253,131953610326070),(1254,1121529911972389045),(1255,100609340956698),(1256,16712106073),(1258,139104933011692),(1259,1237006),(1261,297140974714950986839901093940),(1263,96218408607793),(1267,11878801464),(1268,132506989371448),(1274,130304678666394),(1275,5838921742),(1278,63228093325338),(1284,7158129430352400441490),(1285,12281339927),(1289,252561531298705554139634548742),(1290,10402586679),(1294,12549775387),(1296,139104396075228),(1297,9335079443521531822237),(1299,136904701657289),(1300,563013732679901276),(1301,134702725243034),(1302,16644776141),(1305,127005875314838),(1306,824194469896364058),(1307,127558852821063),(1310,1237018),(1314,1139477232688496696),(1315,68723839295536),(1317,129205167038618),(1318,133603213631654),(1319,1139531660124684344),(1322,8560329705972183711912),(1324,132506923581645),(1325,96218677321867),(1327,9187505488733100589209),(1328,14942159963120948437007),(1330,136905372664009),(1332,68723839295544),(1335,139103993299117),(1336,139104932823221),(1338,1089973926376145066),(1341,842273746773524627),(1342,102816619602074),(1343,1269782),(1344,136905372663977),(1347,14563647585),(1349,819754099772031030),(1350,136905506881717),(1351,1094503914618151085),(1353,3691200537),(1354,1121529911972421813),(1364,133605831155925),(1368,129205167055002),(1371,1085463729074946190),(1373,132506923147409),(1375,12027736551604970209352),(1378,14564352146),(1380,1121530460586778732),(1382,1121530463741853863),(1383,20771621605574722358532351492748804162),(1385,20771621605576233774097320007290265666),(1386,136905372786904),(1387,1094477525197996179),(1388,8486322025257252274310),(1389,71032915207958055708082318),(1390,32039338462675541940101126),(1391,1044962122311000233),(1393,133603213615274),(1394,133603213394067),(1398,1121529913046163637),(1400,12550750355),(1401,237582),(1403,136905372278929),(1404,132506990272685),(1407,873796744135131270),(1410,127005875363990),(1411,7158124910807975280774),(1419,16174817453),(1420,1035927976296177703),(1421,1121528813870399654),(1422,14942159969718018203654),(1424,517973337956999210),(1426,563013732679901244),(1429,136905372827849),(1434,48384350765111),(1440,8929021365024385925136),(1441,134702188167317),(1444,9298276039463032750258),(1447,873801143859667117),(1448,1139547061408850093),(1455,1094503917571063974),(1456,1094503917638443174),(1460,14832787602),(1462,139104395583661),(1463,1139539913509134509),(1464,1139539913509036205),(1465,102816082665626),(1466,138548934877277),(1467,837748703112208442),(1469,102265051127866),(1470,1121515067021893786),(1471,1135007168165814326),(1472,1090003060883603553),(1475,102816216883354),(1476,684626315781611544),(1477,1139544862251368620),(1478,76473561182699992212930731),(1480,1058470170803527855),(1481,1121499123699884059),(1484,96768768532615),(1486,53332488675387),(1487,1085496717980590253),(1488,100066027896919),(1490,130303873360038),(1492,544997684567400496),(1494,134705611301043),(1497,136905372336297),(1498,139104597450987),(1501,1121523315976298665),(1505,517972787932479526),(1507,10201538649),(1508,16644243545),(1514,12953444525),(1515,96768768655499),(1520,128104850071694),(1521,15570501721),(1525,1974501),(1530,14564303000),(1531,1000285777286429109446454345762),(1532,517972787999858726),(1533,1139547611231772903),(1536,12282093703),(1537,9187577558970112794774),(1538,9150666051479267508390),(1541,1121523862846480534),(1542,133602945179814),(1546,1116991675178483832),(1550,85772310077578),(1551,792729751416569992),(1552,132502896615595),(1554,139104395952301),(1555,63779392733271),(1559,124806650757288),(1560,8412557571359201657000),(1566,102266795982935),(1567,12953444521),(1568,111612980969628),(1569,544999334170386488),(1570,1058452577610760367),(1572,12953264273),(1579,8412557571358731862166),(1580,8412557571358731853959),(1585,9298240006267967250602),(1587,127005875388591),(1588,8523422685585472848022),(1591,66526963794007),(1592,544983387358937113),(1593,6752210945300486381594),(1595,100617059377302),(1596,102816082665619),(1598,139104933011688),(1601,12215058455),(1602,1089954680828477532),(1605,98967590600800),(1614,47832514355238),(1615,136123914136696357036982884273683326713862),(1616,1139544311555645621),(1619,62126769537071),(1624,1103488573884522677),(1625,1237051),(1631,3154296849),(1636,106114617442449),(1642,1171515),(1644,66524816048153),(1646,19940793260981850140194676532354359330),(1651,123315045737123898500644930),(1652,127005875183751),(1653,837770148085809267),(1654,127008761045127),(1655,102816485163155),(1658,123617129618052973334986786),(1661,5903665253400882323595),(1666,8633913992245169700999),(1668,136905574195431),(1670,9187573052624927580329),(1675,8389328982),(1677,132506923163821),(1679,1040455770549117094),(1683,139104933011676),(1689,9187523509178924023961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59c0568d2718c5 0x7ec199800707ee 0x9241738bad03e6 0x6a40e1802b159a) (w 0x123c13580e1060e 0x83c25c840f105a 0x329c1348c0112c2 0x9400c81d10b36)) (q (w 0x29c36840ad83b6 0x1400b80ab015a 0x2bc03780370006 0x144c2a640a7836a) (w 0x3004170847e8157 0xc2a6851919d2 0x2b61d981cd16be 0x73418185990bd9))) (q (q (w 0xc02056c0ad0d06 0x5e40b4842d01c2 0x19fc32b81350baa 0x15f41a783e91046) (w 0xdcc16d81b5148e 0x14ac25d8269194e 0x1bc0ed86830996 0x5c0e680ad015e)) (q (w 0x153427e8003000a 0xdc01280af03a2 0x93401140ab8156 0x274408c402397d6) (w 0x8d41d1887b0b7a 0x2aec2c28b2b02fe 0x2401183d90aba 0x1400b8beb0032)))) (q (q (q (w 0x2bc03781db0006 0x258415d80370ca6 0x8c2b389d48047 0x25845f582bb000e) (w 0x127c37286e08047 0x7ac339806f8252 0x70c01183bd059e 0x940018005002e)) (q (w 0x258415180af006e 0x2b64128c010806 0x5c1de82cd00dd 0xdc0128003000a) (w 0x5e4b082a3015e 0xfc425780dd0231 0x1d1422c8c7d0b7a 0x2a0428f88a9116e))) (q (q (w 0x3034011819b15ee 0x300420180ad002e 0x1401b8019104a 0x2ac0534017815e) (w 0xc3424017802e 0x189c065884c8047 0x1d52037c2c312ae 0x25c35740a787ba)) (q (w 0x9ec12c40ab8006 0x24e2056c1c7040a 0x17742e640af833a 0x18a06ec31f0646) (w 0x312437641198aea 0x24942ba85fb135a 0x78c2b986e30dee 0x1bdc2ef850b19ce))))) (q (q (q (q (w 0x4a61e685a90dde 0x59e00c8cf50dd1 0x1bb2094c4b70251 0x1bac19f835702ce) (w 0x59e2f986e30dee 0x4a425b895b0e01 0x1382094c6f50e02 0x310c286894305ae)) (q (w 0x5e62a885a90bc2 0xb6c0b3832d06c5 0x196c328817901ba 0x18c2a8854f0cba) (w 0x1bbc37186f711fa 0x11b423885a91452 0x18e09486f50e02 0x4a403181190bbd))) (q (q (w 0x2c6a031c7010b52 0xb2206ec39f185e 0xaec31341198cb2 0x1b4463887ea8253) (w 0x318c2da41678ece 0xc340c941798426 0x1dcc0958168836b 0x263c0a3836e8387)) (q (w 0x4241bb41c7894e 0x641098b9114ea 0xc40168844839b 0x78e461815483a3) (w 0x2d020fdc21312e1 0x173a107c2851242 0x1ada11ac19b03d2 0xc140e1424390fe)))) (q (q (q (w 0xcf4151816901c2 0x12e40b087d88387 0x70c3c641618fd2 0x3dc40187728387) (w 0x8140b480e10fb2 0x5543fd81f30386 0x2adc0fb8b808493 0x5ac3b9807f1006)) (q (w 0x1fec0b480e101ee 0x1f6412487e902aa 0x1fec0818304849b 0x40c61288148207) (w 0x1dcc48c808b081e 0x123c03f804f103a 0x38407b80f101ea 0x5a45ce885f065e))) (q (q (w 0x9343c681c30fb2 0x8f43e087330492 0x56a081c7e902aa 0x28c0508459130e) (w 0x40c09180e10c92 0x19bc06981710fd2 0x2360aa8091011a 0x40c048c1350f19)) (q (w 0x48c17e82a3068a 0x262c0aa825d0352 0x29f404840a18206 0x2843b984b30e5a) (w 0x40c09181551316 0xb9467d83548143 0x1f0c25983050e5a 0x1dca051c17102aa)))))) (q (q (q (q (q (w 0x38404680a30256 0x1adc08181230142 0x23409386fe811b 0x6a416a408d8206) (w 0x1fc026808304ba 0x4ac0aa87c102da 0x78c02c40a18206 0x2843b988cd10d2)) (q (w 0x2340aa87c3065a 0x186a046c1030122 0x4cc03089a50106 0x1adc20387d9025e) (w 0x40c3fc87c10e66 0x2df43c640a18fd2 0x118c40d8b41148e 0x1cb40b0881d0fb2))) (q (q (w 0x12dc050809d04fe 0x40c091815508b2 0x28e3f4808d04c2 0x34e0aa820f0f49) (w 0x9fc0b886330e59 0x28ac303412b82aa 0x1254396878d103a 0x103c40a8281026a)) (q (w 0x51437f812b0d6e 0x12e424780d306e2 0x55404682610146 0x2363f481030246) (w 0xb94182896101fd 0x5fc3b9815d01ae 0x28e36e83691086 0x12e2069c0d30fd1)))) (q (q (q (w 0x392050c7e90142 0x28c39681e500be 0x28424781450dfe 0x210c19287731036) (w 0x274069837106e6 0x1b74081812302aa 0x1e3204ec261011a 0x29c2050ca4714fa)) (q (w 0x28440e8161091e 0x1cb419287731036 0x2d0413f83731086 0x554130809d0d6e) (w 0x23436e81030246 0x29c40688200813b 0x1dcc40d82b10d02 0x1f0c1b98843064a))) (q (q (w 0x57a050c19d02aa 0x1fa425c8c8508b2 0x29c4175881a8147 0x344247816081a3) (w 0x23436e80a106d6 0x1e92050c7e9013a 0x28604e80a106ea 0x1fa405082911039)) (q (w 0xfa44ed40a1811a 0x17f42ff83bf08de 0x1b743e084b9190a 0x20743f484950fd2) (w 0x34605082d3011a 0x206c1ba8cd90f49 0x123c05140d394e2 0x1b7405080d101a6))))) (q (q (q (q (w 0x293a050c09d011a 0xc4c0ac40a3891e 0x1dcc073886b1086 0x1f0c1ba87a50c9a) (w 0x27404686dd02aa 0x242046c0a10e5a 0x1f0c0aa808d169e 0x90c40a40918206)) (q (w 0x234048827b04f2 0xffc2a2408d82aa 0x72453d409184b6 0xac415d811a813b) (w 0x8d42c340a198ce 0x34e13a8a4681a3 0x17a06bc3531335 0x124c44640e78392))) (q (q (w 0x170c5c641038922 0x9f413b818115c6 0x13ca08dc375050a 0xf3c109834104aa) (w 0x2bc40e685370992 0x18145c582130686 0x43a095c2850236 0x94c12881231302)) (q (w 0x4ac1738971068a 0x10c142827d0302 0x6aa087c3750032 0x6408d810f040a) (w 0x6430781aa821f 0x182414d83748237 0x64025412b8336 0xdd411783470246)))) (q (q (q (w 0x64021837702ee 0x268c368404b821e 0x1faa0a2c4b90ece 0x123c5e481450972) (w 0xa2411b812b13aa 0x640218375162e 0x183c1a182a3021e 0x53a025c11b0096)) (q (w 0x12c2dd8b8b17f6 0x12e4054411b8fe6 0x7b424785ef08b2 0x46c025818106ea) (w 0x2e22054c1eb0b8e 0x1a5208dc21b08ca 0x76c11d8cbf0296 0x6408780431906))) (q (q (w 0x6041ba828f0257 0x2a602580a914e2 0x1a5435c869f18e1 0x51600c816d010a) (w 0x123c0a7c4b9053d 0x6426082a30ce6 0x2a45e480191906 0x56658c816682ab)) (q (w 0x1b120a2c3670289 0x5540c081450296 0x76c64181590096 0x6402180a9021e) (w 0xebc1738b8a828b 0x52c02141558372 0x100c29d810882b3 0x36c0aa8375014a))))))) (q (q (q (q (q (q (w 0xd9c29483c70302 0x854087804b0152 0x2a41b381750a52 0x181417384c0814b) (w 0xd1c29c8a548213 0x42453f810f0032 0x2a40c080db02aa 0x2940a2810f0096)) (q (w 0x2fc00c8c8306ce 0x4e2025c3770256 0x21658c86ab010a 0x12e08780150095) (w 0x13da052c5a50119 0x1a943db40a98a86 0x36e2098452817f 0x232084cbe10bdd))) (q (q (w 0x3b417c412b9692 0x26457886868273 0x1f6a0a2c91914b6 0x1dd40aac0b101ee) (w 0xd0c0a287ff1862 0x1cc09e89fc828b 0x1f6c429818b011a 0x2c40aa80e10eea)) (q (w 0x48c1a18145046e 0x1f1c57883471412 0x2c656b808c80e7 0x38407b8a7b0ee9) (w 0x1cc12b87db1316 0x4f604b80990d0e 0x3760ec86c301b9 0x1e643cb89790dd9)))) (q (q (q (w 0x18142b58318828b 0x13541c68c2f0c0e 0x56e04a801482ab 0x57613f82790291) (w 0x57e012806f0085 0x58624d854f0bf1 0x2320b3c4c506b5 0xafc04641758576)) (q (w 0x6062df808c82ff 0x2320c5c5c30119 0x168404641ab8b3a 0x736262808c8387) (w 0x132a0f1c8630119 0x166404641eb8b12 0x83e2dd808c8403 0x23210ac5890849))) (q (q (w 0x16f4046423b8586 0x926163808c8487 0x232126c2c50119 0x16242644253910e) (w 0x99e4e6808c84ab 0x232135c7b50119 0x2a3404642758e32 0xa26554808c850b)) (q (w 0x232148caed0119 0x16245a8429b95ca 0xa96353808c853f 0x23215bc9770119) (w 0x293404642bb90a6 0xb0e460808c857f 0x232162cc7d0119 0x2a3c04642c7952a))))) (q (q (q (q (w 0xb36650808c8593 0x232167cd270119 0x189c04642d59076 0xb6e5fd808c85af) (w 0xa62170cd0d0119 0x162407242998b12 0xbae33b808c81cb 0x232180c6370119)) (q (w 0x1ac4046430d8eb2 0xd263dc808c8667 0x2321a5c6b30119 0x3cc04643578a96) (w 0xd6e48f808c81e7 0x2321b1c5690119 0x4b40464369914a 0xe3e5b0808c825b))) (q (q (w 0x2321cdc3cb0119 0x2cc04640898112 0xe86322808c8167 0x232137c26f0119) (w 0x21340464117822e 0xa2e2c4828a8757 0x2321d7c5890789 0xcc404643c58dce)) (q (w 0xa9e153808c8663 0x2321afc35f0119 0xaa404642f785ee 0xc6618c808c8553) (w 0x2321e3cae30119 0x162420c41298252 0xf361fc808c8797 0x2321dec5890779)))) (q (q (q (w 0x284046406f80de 0xfa6382808c8143 0x23206ec0dd0119 0x55404640c98192) (w 0x57e0af808c82ab 0x1a8a046c1670119 0x4f40eb416792f6 0xfae24b87ea827b)) (q (w 0xfde14d8785068d 0x321fcc3710df5 0x2fe2203c27f04f2 0x102c2d9440d89fe) (w 0xdbc25c834d0922 0x2dec25c441986e6 0x6cc3b3441d8f02 0x10962f3894a8367))) (q (q (w 0x109e0218c83098d 0x5ac214c0511155 0xee4081860d0266 0x131c07880f50972) (w 0x1da4021857b085b 0x1d9c22c87610e12 0x10f615181c2886f 0x98a21fc1cd02f1)) (q (w 0x98e3c7878100fa 0x10763c7859f0839 0x1d1a1f5c3eb0e01 0x81415a4441840e) (w 0x217c38744438336 0x217c3ae444980fe 0x540ad872288a3 0xda628c836888d7)))))) (q (q (q (q (q (w 0x292236c4631201 0xba45a180df018a 0x169c21e40c5888e 0x105c219858e81bf) (w 0x2d61e080b485d3 0x52220bc41b157d 0x5443b3443d97c2 0xe4429480be888f)) (q (w 0x11c60bd8620817f 0x125c5ba83950dd1 0xe564fe848f16f6 0x11d63af8a470eed) (w 0x42a23bc2af0fd5 0x42e222821b1452 0x1ea2240c3cf1889 0x2c82248c33f1266))) (q (q (w 0x125439e449d8a92 0x68c3f0848f10fa 0x1f820cfc19f034a 0x3fa0cfc19f035a) (w 0x100a0d1c0090026 0x2f2422941a5811e 0x3fc00b8037004a 0x6b6065841301c2)) (q (w 0x66415b882d0c41 0x3f40ca8191032e 0x108c10a8439035a 0x666065838b01c2) (w 0x6b617f869305ad 0x21c400a80970805 0x6b412f42b78332 0xadc1ee8069115a)))) (q (q (q (w 0x6644388015012e 0x115a0ccc0cb042a 0x920d6c3a50826 0x38410a81ad0166) (w 0x207a0ccc1990196 0xcfc3bc41ad8a4e 0x46441e42b78922 0x14f40a0807b04d6)) (q (w 0x2e644a781d1045e 0x38420183df002a 0xcc01880030202 0x2da40cc8105005a) (w 0x32c211839d042a 0x466349812c80f7 0x34120a0c03108d5 0xc9a08cc0030232))) (q (q (w 0x4840b888d318de 0xa1413582a30ce6 0x67c00a815d10de 0x9ae4168780845f) (w 0x13e408c81d1045e 0x253c0ae82850a52 0x50400a8b9905e2 0x8541cc843b00f6)) (q (w 0xb45628b690846 0x40401880330052 0x32c07081050086 0x1da014c19f0332) (w 0x23c0d283db00ba 0xe74211402d833e 0x1760cf83a28067 0x32008c19f0021))))) (q (q (q (q (w 0x67c003400d833e 0x1de0cf8a5e800f 0x24d203dc19f1445 0x67c62c408f833e) (w 0x4060cf8c688197 0xdf208cc19f18ad 0x67c0894141833e 0x6660cf820a8227)) (q (w 0x12c20d2c19f0665 0x67c462420b833e 0x5260cf8148842b 0x492079c19f01e5) (w 0x67c0884125833e 0x8be0cf839e8223 0x2f2137c19f04dd 0x67c40140bd833e))) (q (q (w 0xbfe0cf831885af 0x57218cc19f1a65 0x67c050415d833e 0x3760cf80dc8143) (w 0x1092193c19f080d 0x67c21e4333833e 0x14c425d8c04833f 0x1f8c1e381f304a2)) (q (w 0x9f413b8ba91916 0x9463f587e704c2 0x130c59285a71591 0xa4405d849d00ae) (w 0x2ea42be87eb0a06 0xcb43ef87ed0efe 0x1f9c16987e30d26 0x9f4645804b0fca)))) (q (q (q (w 0x8f45ea837504c2 0xe6c12840579136 0x13f413b827d1916 0x2ee3f382610afa) (w 0x20c1128a3708ad 0x3dc4c089f7009a 0x102405d81eb0086 0x15f435584fd0782)) (q (w 0x1c7c1ba82610506 0x1f9c00c87670fbe 0x226c3bf80570fca 0x21640214057821e) (w 0x15c3c080190ece 0xdc42198cdc80af 0x20e592892d06de 0x115a05dc26f0d25))) (q (q (w 0x1042087c7ab01ee 0x43a112c3830702 0x3012087c38306fe 0xb345b781dd045e) (w 0x73421f821305b6 0x8be140825c83bb 0x1dea128c28904e9 0x83c4e84225844a)) (q (w 0x43c059876084df 0x9de07083aa8167 0x1652059c0b30449 0x2ce0598383070a) (w 0x2ca112c0e108cd 0x43c3b08225125e 0xdcc139816c8167 0x896175813e821f)))))))) (q (q (q (q (q (q (q (w 0x16e032805b0c95 0x1b42032c1c1045d 0x19c3c5422f9526 0xa0e2e4805c84e7) (w 0x85c10680cb0319 0x21140eb81d28197 0x85e25c826a83a7 0xfea148c19b0571)) (q (w 0x146c1c742b9841e 0xb6e48486aa859b 0x11e41b180bb04e9 0x2ee16a820f058a) (w 0x1ec43f683010461 0xee424c865c8463 0x26b40b08a291332 0x1fb43f387e50ece))) (q (q (w 0x1bec0dd871f0fbe 0x9aa13ac0b307f2 0xb2c15f80e10376 0x754349815f04ea) (w 0x17bc22c81e504c2 0x9ae0f685eb0b4e 0x11640dd89990ecd 0x8041d28c670086)) (q (w 0x17ac1358bbb0ed6 0x9f413f81ed0bde 0x4543b5426b8502 0x8ec08841158382) (w 0x66c0ce81bd0606 0xcfe4fb87628223 0xcfc0ca82eb0535 0x1bec16d8274867f)))) (q (q (q (w 0x17ac22c85a70376 0x9d6349815f0bde 0x2f5c4e2807f067d 0x9d40f48be1046a) (w 0x1a4c5d9815f03aa 0x9d61358111022a 0xed403b83f3183d 0x1f2a16dc47b012a)) (q (w 0x116416d87b1132e 0xbc404a8be10bde 0xfe00a8115007e 0x1164084c07f0211) (w 0x15c0b981bb0786 0x44401f827506f6 0x2ecc08a869302be 0xfe00a80bb04d6))) (q (q (w 0x1fb43f380d30f01 0xed205dc7990d56 0xd2c23d807707b2 0x75c2f781bd037e) (w 0xfc1708be104ba 0x1df432640d3802a 0x944fb885f0eba 0x34c03f803f0902)) (q (w 0x6ec05d40d3802a 0x45610083428223 0x1164088821302f2 0x7b41ab85ef0bd6) (w 0x34c140827d04fe 0xfe00a803f05c2 0x34e07083071905 0x2f8c042c1bb0109))))) (q (q (q (q (w 0x7940f6828f059a 0xfc114801906ea 0x83c0134173847a 0x5ce01f8173004f) (w 0x5ce0b98c3f03b5 0x49c45f845d0971 0x5bc64188d302d2 0x2120b7c03f0032)) (q (w 0x17ac5f182010152 0x76c1ba81b903da 0xfc11480190336 0x21661f816f02e6) (w 0x9f411a8be30375 0x6ea054c22900ae 0x2084049411b8236 0x2a40ed811b0fce))) (q (q (w 0xd9c11480190086 0x9c0b9803f010a 0xa241ad4085807e 0x2a601f80268127) (w 0x111a08dc1390da1 0xa8c136413988b2 0x3b417c82ad02df 0x2a1c3cc86d10626)) (q (w 0xfc05480850272 0xbbc3f641398086 0xfc021813902e7 0xfc0b941398152) (w 0x4c20b9c0a90fba 0x11fc46781b9932e 0x17ac0ed8243112e 0xb2c18381e9037a)))) (q (q (q (w 0x21411d824d01fe 0xfc0b984590152 0x6e207fc139002e 0x161c0638897068a) (w 0x6f40d180bd03b6 0xc0c18281e903ca 0x2a4042801701fe 0x2fd409c817308b2)) (q (w 0x6e444b40bd807e 0x1ec414a87ca818f 0x31c0ed40ff8d9a 0x4c45238454818f) (w 0x225c063821b04d2 0x3fc326858d03b6 0x94c0f682bf004a 0xfc0cd8a810bde))) (q (q (w 0x31e05e80a9010a 0x1ea4400873b0831 0x20640d783130166 0x1b843d487770f22) (w 0xc4c53440ff8fda 0x1b443b387990f02 0x4e607f89970263 0x115423286790d91)) (q (w 0x3fc09c81310086 0x3fe2f685a71502 0x182098c2950085 0x12e428489ad02c2) (w 0x1b4c35f86c90db6 0x17b42d381d50262 0x2a0405984950086 0xfc04280bd018e)))))) (q (q (q (q (q (w 0x5bc08d413182e6 0x1b443b387990626 0x31c02180ff0262 0xfc04280a9017a) (w 0x6b41fe87a8807f 0x1e642318218810b 0x2a418a833a8153 0x22140a840a98086)) (q (w 0x2a609e80a90ece 0x111c18a80851031 0x10c2318219132e 0x6a44ef8230810b) (w 0x20ac1a4836f06e6 0x1e6444487e70fc6 0x21601f80850ece 0x204440b8ad3132d))) (q (q (w 0x1ff440f87eb08ee 0x2cc01f80a9010a 0x1e8c47f8770810b 0xffc0eb40a9902e) (w 0x4b45c8809b01e6 0x5b453081688137 0x7c50940bd8166 0x115c230804d025e)) (q (w 0x106c263816d02d2 0x3dc26340c78166 0xf24047856281ff 0xb5443682ff0d26) (w 0x83c16783a1058a 0x28a42698ace811f 0x37410d8549080a 0x2f1c5e483bf007e)))) (q (q (q (w 0x125425c8459088a 0x35c36440dd8166 0x1bc0af845508ca 0x2f2422c80190d26) (w 0x35c164845480df 0xa1401f80f3092a 0x1e5a08dcbc908b2 0x64037811b0072)) (q (w 0x5dc6644039892a 0x17bc0f4805e80df 0x26040918ab08263 0x11e02385928273) (w 0x2b6415a80950541 0x2f0c17a8456827b 0x1409d83f682a3 0xd4c4e740058026))) (q (q (w 0x5c403a804082bf 0x26043b84041812a 0x256059861a80eb 0x196a0b0c0b31349) (w 0x2cc446416f8166 0x68e059865c82e7 0x18420dcc0b30c19 0x2cc64f41bf8166)) (q (w 0x7a6059833483ab 0x2c72100c0b3047d 0x2cc120421b8166 0x8605980208453) (w 0x14a030c0b300c1 0x2cc04540538166 0x51e05981468117 0x71a000c0b30001))))) (q (q (q (q (w 0x2cc08141c78166 0x2ce059842c8207 0x37e2f180df05f1 0xbe01a802f0805) (w 0x9201ac32d0049 0x26dc56242318c62 0x185211ac28504ce 0x52c390423f8372)) (q (w 0xe1c44580150d82 0x9060c688770322 0x73c27d82570405 0x9040c683870322) (w 0x21dc0a586c0839f 0xa9a101c721002a 0x69c01f82c30096 0x26d438741a7840a))) (q (q (w 0x6ac15182e7034e 0xe2c0c881f3014a 0x27f20d3c203031a 0x12142cb4241892a) (w 0x12f40918535068a 0x1df41e7868f02d6 0x197c0d381f310be 0xcac0c68203039e)) (q (w 0x6360c68389070e 0x71e1b081c706e1 0xdc20e7c8c70ee1 0x51e25c836f028e) (w 0x10840d183d50129 0x12242f4848b0036 0x49e0938af302d2 0x13420aec15d04b9)))) (q (q (q (w 0x18c37e42038262 0x9a401040638e06 0x90e01b80228043 0x7960f281ed09f1) (w 0x2f0a129c12f02d1 0x115200ec01d003e 0x2e7432089fd143a 0x169c36886cf096e)) (q (w 0x2f2436881af041e 0x95e5e484590bda 0x594063801d07ad 0x1afc0978161012a) (w 0x199402a86d10d9e 0x1b4c1f1806102e6 0x106c4ae846108b6 0x95c368849513fa))) (q (q (w 0x37401c40558d9e 0xe600c86c90236 0x83408580bd0305 0x16140ed89c105fa) (w 0x27d45b982a3068e 0x3cc10f8345170e 0x320c0b4812316fa 0xcbc22a80390d8a)) (q (w 0x17cc36786bf08b2 0xfc12b86d1092a 0x17b201ccbc900aa 0x71c22e40559962) (w 0x9402a8042817b 0x8c40a640558f5a 0xbca06ec0251496 0x9402182310416))))))) (q (q (q (q (q (q (w 0x125c093410b8f5a 0x374222810b08ba 0x10c2378473002e 0x15438e87cf0e36) (w 0x11645e4803908ca 0x8c405e4055835e 0x9402383450246 0x1e5c3e7871b0f5a)) (q (w 0x5c2f980430032 0x11945e4804300aa 0x10c01281310072 0xe45e4845908ca) (w 0x1f343728038808f 0x6641794055808e 0x2f2400b89550246 0x1e043e687b10072))) (q (q (w 0x8ba05ec04700aa 0x1e0415180dd9066 0x2f2402a841b0c3e 0xe405e876701da) (w 0x1d9a05ec0470f9a 0x1e04151813101ba 0x11c3e680550c82 0x2f2405e85ed0b4e)) (q (w 0xd8408b404788b2 0x1eb400b830d08ba 0xd1409180190f2e 0x6bc01280430476) (w 0x119422c8bc905aa 0x9ba02ac0470072 0x68a05ecbc9008e 0xc7406b861d0936)))) (q (q (q (w 0x1fb41a9836f0642 0x1e64645821f017a 0x1c7c22c8019050a 0x1f3422f84690fbe) (w 0x2f24023803f0072 0x1e040d980550f02 0x9b205ec0550072 0x1f3401c80d78476)) (q (w 0x37605e804700aa 0x6d208bc4590509 0x76c17c81e9062e 0x48c1a28b730546) (w 0x1c7c11789f704a6 0x87c3e680ed0fbe 0x1d9c08b8c8b0237 0x2f2401f80bd01ba))) (q (q (w 0xe602a80470072 0x12e419280a30fb9 0x1f6c3e68797132e 0x15601c84c6808f) (w 0xe400c804701d2 0x27a2051c039084e 0xe402340bd8ab2 0x86a023c14b0032)) (q (w 0x10cc229848901d6 0xb8c1a985b7082a 0x37406b878081bb 0xb8c30e81930d1a) (w 0xdcc1b781e1044e 0x28c01c85e50bc6 0xc943e687df0e3e 0x6402387990fd6))))) (q (q (q (q (w 0x35e0e6809a808f 0x37a06ec04702b1 0xc6c07680db81b6 0xe406e87eb0ece) (w 0x11e02380430146 0x11c01c84c70d9d 0xfb447881688147 0x20b4363835f0d8a)) (q (w 0x25f435e86cd0146 0x265c37040a3808e 0x7a45fb8ca681bb 0x93c0ed86db0042) (w 0x29bc125829901ca 0x1b1c09a8489091e 0x1b3c20d86bf0da6 0x32c0ff4021808e))) (q (q (w 0xdc16081010856 0x34c1828021053e 0x1b7c3668323063e 0x11c36780f101c2) (w 0x2f436d40219906 0xe401080bd87fa 0x8602386c90dbe 0xd3c02781d50309)) (q (w 0xce442f833d06d6 0xa8c11d86c7026a 0xc7c06983050352 0x1b7c35f86d30646) (w 0x3d40788c8301c2 0x8405e80470d9e 0x1b2429586df0072 0x1b4405180dd008e)))) (q (q (q (w 0xb42010c0470072 0x8402586c70032 0x265c3684021808e 0x11c01c80210dc2) (w 0x28e059857a8043 0x1afc36980390da2 0x6e2059c0470d9e 0xacc30a833d03fa)) (q (w 0x273c07880f5069e 0xd7c3638135105a 0xc8c18f84970d7a 0x291425c831505ba) (w 0x1b3435f86d30072 0x2cc36c86cf0dbe 0x11c01086c90da2 0x2f62548c9c8043))) (q (q (w 0x843708039132d 0x8602386d1008e 0x2cd41008483029d 0x36c099801f061e) (w 0x20b40b4816d1332 0x1b1436786df0072 0x6464180b3008e 0x2c10140218042)) (q (w 0x1bcc11882f30216 0x5c247849714e2 0x10c01080390972 0x2e3e687ad004a) (w 0x2c3ee80391a2d 0x1bca005c0390e6a 0x844be8017061a 0x9dc3d680250086)))))) (q (q (q (q (q (w 0x11e0058043004a 0x5a42298483042d 0x2cc11d83448167 0x3a401c81690246) (w 0xf12065c00b008e 0x4dc2f540d3891e 0x25540918b7d086a 0x3a401c80b3058e)) (q (w 0x11c00580210302 0x3ae24782ce81bf 0x32c0a5811b0ecd 0xfc06f80f30166) (w 0x84005804701d2 0x6a417d400b8072 0x9e40884047821e 0x6f408940cb84f6))) (q (q (w 0x75c0a440df80be 0xd0a074cb9107fe 0x3b6102862f03c6 0xee420b862d0205) (w 0x10a080c4b90af6 0x15600c8c8300aa 0xe402582b90559 0x15601080550032)) (q (w 0x1b4436980390201 0x42e26e800b0d9e 0x40c087c0870371 0xccc1d386d90223) (w 0x1b84247806b0af6 0x265c25c80f101ea 0x1afc3698021098e 0x1b3c20d86d10d9a)))) (q (q (q (w 0x2c08586d70072 0x1234028816a80d7 0x102c08181b90266 0x131c25c80f101ea) (w 0xe420d806b0db6 0x1b3c36886bf0da6 0x37401080270016 0x8600586d10072)) (q (w 0xe44cb80550dc1 0x2e00580210da2 0x22cc010c8cd00b1 0x9e005816d00fe) (w 0x220c04e862f031d 0xdc0e4802701c2 0xde02180250f5a 0x184c4598ce90041))) (q (q (w 0x22d40b6882d00fe 0x8600580150392 0x5401080e11609 0x61c12240218016) (w 0x2ac433081eb037e 0x184c1dd801f075a 0x115c129804d0246 0x3dc4fb898110b2)) (q (w 0x2c00a8021110a 0x5401b841b09ba 0x2f41b9401f8016 0x1d9c4fb88890f32) (w 0x2c58280148043 0xf2c08080208073 0xdc26380e10072 0x7c26e800b002a))))) (q (q (q (q (w 0xb9402d883c803f 0xd041038d090542 0x2bfc1de80e519d6 0x22d402f80e101f6) (w 0x33a45828c670562 0x7c00580150392 0x2df45b98148806f 0x18ac25f8c268073)) (q (w 0x17b42d3840502e6 0x2b54077804d8796 0x48c26e852b1562 0x17e2028c04302d2) (w 0x17b42a485a7096e 0x1164340804d053a 0x31a026c46108b6 0xb7c0d482fd030e))) (q (q (w 0x1ab4077804d0292 0x10c0b6807f02d2 0x116c2308050809b 0x132028c4590086) (w 0xe441a805115aa 0x5a40b6812300fe 0x26ec01b84dd002a 0x7e005801f08b2)) (q (w 0x17a44558add02d5 0x48c55886ac809b 0x3d4078852b009a 0x121a028c0f70e12) (w 0x6e4030810307a6 0x1443b78087012a 0x3d4384876708c2 0x7c22580f701e2)))) (q (q (q (w 0x10c00580150796 0x4043b3401f806e 0x7c1e584c701ee 0x7e26e80370086) (w 0x2c01281df05ad 0x184c07f875c806f 0xfac24440518086 0xaf41a281230276)) (q (w 0x1cc1028785182a 0x54231841b0f8e 0xd202ac0430016 0xffc0fc403581fe) (w 0x166104825904be 0x16e5b88c630121 0x33ba02fc07b14e1 0xdc021406b8276))) (q (q (w 0x18840de8cea806f 0x85407d8c76813b 0x2f60058355160e 0xc642f6851d0505) (w 0x1df411c80770c42 0xffc05e40dd8016 0x6c42ac88751082 0x1df41aa809c817b)) (q (w 0xf9439e409d8016 0x2144072800b10f2 0x125435a40ef8016 0xdc20d809d0217) (w 0xd540728c8a813b 0x2f4077809d0f62 0x9545cf81b110a2 0x2760058015003e))))))))) (q (q (q (q (q (q (q (q (w 0x2ed42d3896b04c5 0xf440928a21091e 0x29642ac88751082 0x9540d88b9f006e) (w 0x2740058015003e 0x3be42c8884817b 0x4d401a8b7f0911 0xdc028841b01de)) (q (w 0x7c12a81b1173e 0x2f404e800b002a 0xaac07b861e806b 0x106c085841b0eee) (w 0x6c45cf80370227 0x2c00a801f04aa 0xe240c68544822f 0x3a2004c0090026))) (q (q (w 0x6c4004809d06aa 0x5400f8255173e 0x45c06e40138016 0x2e7c52c80bd006a) (w 0x2c00a801f04aa 0x2e7c01b8c3d0026 0x5400f82550362 0x10da01ac0130016)) (q (w 0xac06c811d0272 0x74c422839703a2 0x84c5c880e907fe 0x2e7c01b8013006a) (w 0x95400580150362 0x82402d4013803e 0xd441ff8148806b 0x2c1aa80e901ca)))) (q (q (q (w 0x132004c1b10012 0x3dc07880f50e12 0x1440778135098e 0x240d880370a56) (w 0x7c12a8013006a 0x22a026c00b002a 0x5b41d48133081e 0x3dc22b816904a6)) (q (w 0x1e2c3c3870d0eba 0x106c0058015047a 0x17bc03f819e80b7 0x24089868110be) (w 0x6c40098035006e 0x2c00a801f04aa 0x116407f84368117 0x6c401b805b0116))) (q (q (w 0x95400980350012 0x1340058015003e 0x240d88037187a 0x7c12a8013006a) (w 0x38a026c00b002a 0x74c303884b0076 0x6741a389710542 0x3a40bc809107fe)) (q (w 0x2402682131722 0x2c00a8013006a 0x198a004c01f04aa 0x118c40883050546) (w 0x3d40dc4013804a 0xd7442d403b81e2 0x1164110404d8bde 0x3c407a80948117))))) (q (q (q (q (w 0x40406385e900c2 0xc14125880a8123 0x1224070848f092a 0x228204ec135098e) (w 0x20242f786810216 0x1fbc04e845908c6 0x276012841b0f0e 0x118c00980e1105d)) (q (w 0x17641b94013804a 0xa4c3208bf904c2 0x6a419b84770432 0xc14183824b0546) (w 0x123c01284c701c2 0x39404e80130972 0x7c2b9800b002a 0x4422440bd8012))) (q (q (w 0x2c00a800d0292 0xf841498b9c801b 0x134340808b097a 0xa4a008c02508b2) (w 0x6a4026c4fd17f2 0xc141838c0b0496 0x131c25c80e1091e 0x9400680bd0022)) (q (w 0x54072809d10a2 0x7c00485730016 0x27604380908117 0x1e1c0858b6d1015) (w 0x7c00580150836 0x204205ec08b004a 0x161c27e8bf91276 0x6a455b807f020e)))) (q (q (q (w 0x2db457c8ba50466 0x2c00a827b004a 0xa8c0e240dd8012 0x2c3c4877d0cc6) (w 0xa5c5ce40e3804a 0x12f41168bf881d3 0x9420d80e301d2 0x3740d08ceb0352)) (q (w 0x22c13d84410012 0x22e05e800b002a 0x169c24783530219 0x20d42c789fd139e) (w 0x1e643c0828d0836 0x2400f80250116 0xdc05c82d68117 0x1c63d68071006f))) (q (q (w 0x2e6343821100e5 0x37c25a818d12e1 0x118c05c8a810bda 0x2c16b80fb08b2) (w 0x90c16b80e1098e 0x2f6005801500e2 0x48c63c824110f1 0x230c2c289f50ace)) (q (w 0x90c03880bd04f6 0x9a038c00b002a 0x2c00a80e101fa 0x18bc39040278f62) (w 0x9c16b8a7b015a 0x94a056c00b002a 0x163c16c8001016e 0xea420d8663010e)))))) (q (q (q (q (q (w 0xa3405681a91786 0x1f3438f87e50fc6 0xbb4045832d00e2 0x107a038c009003e) (w 0xa0406840318062 0x2b607b84368117 0x2de02180ef00a1 0x116405b8a650769)) (q (w 0x25c56c8069001e 0xc0058015003e 0x2b64034880f00e2 0x2c00a8003012e) (w 0xe00f80710086 0x112406a89d70239 0x2b64006804500fe 0x87400f800b002a))) (q (q (w 0x3640be400f8012 0xc4015811f023a 0xa1c0078d05000e 0x2dc54082b514ca) (w 0x1c4005801508b2 0x24001821d003e 0x12f44888450800f 0xae004805106da)) (q (w 0xad41438a65001d 0x2c00a821d00e2 0xac0568009003e 0x113c1ac8ad900fe) (w 0x98402184c70af6 0x1c4003808b056a 0x24001821d003e 0x1602007c00b002a)))) (q (q (q (w 0xf7c1f88609009a 0x3c68281a9005e 0x131c25c8359091e 0x2c00a8003000e) (w 0x1c40218009003e 0x9ec61083f48007 0x2c00a80030336 0x992001c071003e)) (q (w 0x1e3c08767051a 0x10c004801f0006 0x1fc01c400380e2 0x3e0b4816d0246) (w 0x31a015c27b0885 0x5ca017c72706b2 0x94c0dc891d07a6 0x106c04381f3003a))) (q (q (w 0x204439b80f713ee 0xf2c021888500e6 0x21c1698000803b 0x1c243b78a8b0cc6) (w 0x112c07b80f101ea 0x5400e8a81001e 0x116419680430016 0x118c22d84610003)) (q (w 0x4443b740318086 0x10c59a80f10e12 0x15ec1d383a9089e 0xc401cc4c70972) (w 0xac02183cb005e 0xc038800b002a 0x2018c009003e 0x5442ea83bb085e))))) (q (q (q (q (w 0x198c0108b350b1e 0x1f8c3b3828d0836 0x10c00480310fca 0x1c400580150056) (w 0x272000c01f0006 0x106c4028787026a 0x4400940038e4e 0x341e580250006)) (q (w 0x5412180e5003e 0xa4a008c0090016 0xebc6018477081a 0xa8c173824b0352) (w 0x3842478305060e 0x3400884c70972 0x2c00a80e50486 0x41e580250006))) (q (q (w 0x43a006c01f0012 0x2e7408180f101ea 0x20bc40887370836 0x9423084630c26) (w 0xf84226882c8023 0x13f40d484e709d2 0x116400885ef19d6 0x241e580250006)) (q (w 0x4600681a1003e 0xabc40880f90c0d 0x1cac0514013891e 0x13639780a28063) (w 0x11b441b81830819 0xba405a816f009a 0x12e41f38031097a 0xa8c32040318796)))) (q (q (q (w 0x13660183050b4e 0x12e407080310026 0x3410f8011098e 0x2c00a80250006) (w 0x7c00480010796 0x21dc20089128007 0x360058037119a 0x118c05c8131001d)) (q (w 0x38407d84c708b2 0x2c00a824305ae 0xe4415182228023 0x23342d385250c82) (w 0x118c03985ed0bde 0x8140cd800b08b2 0xc402680728027 0x4c26380e10202))) (q (q (w 0x34008821f040a 0x90c1e5800300ce 0x7c000800b002a 0x282c33140038012) (w 0x363e68781105a 0x20aa008c0270611 0x440d4828b159a 0x198c2c782a30b4e)) (q (w 0x1f9c146800d0836 0xc3e687e50fc6 0xe004801f0002 0x1e22006c1cf075d) (w 0xea008c76f10b2 0x20b408180870e12 0x106c02d8265173a 0x10c01784bd0796))))))) (q (q (q (q (q (q (w 0x400180430022 0x34205801f0012 0xc004801f0002 0x10c004801f000e) (w 0x42400740018006 0x309a003c0f713ee 0x1c1f789d10b4e 0x10c0058015003a)) (q (w 0x3622d846108b2 0x10c017800108c6 0xe400f80030012 0x2400f83cb005e) (w 0x1a004c0030086 0x1d9c20d8021127e 0xc02180010012 0x1222000c00b002a))) (q (q (w 0x226c000400396f6 0x244214885e800f 0x6243b3875d0d5a 0x31c41a40098836) (w 0x62400480f71302 0x26021841b0796 0x64005806f1395 0xe4c001400f8002)) (q (w 0x2c007885912d2 0x400c80430836 0x310456d84028007 0x2c1098969019a) (w 0xe00380030002 0x426e80190011 0x1543d984468013 0x12c00c804300c6)))) (q (q (q (w 0x644ce400f8002 0x12245c984c68023 0x106c007801101ee 0xddc0bb80190086) (w 0x12c46980010016 0x2f54000400f8002 0x25a400781408023 0x347a007c0010016)) (q (w 0x4400781c104fa 0x7ac67680070012 0x54000800300ae 0xe543b340038016) (w 0x64021816901ee 0x44b483930002 0x1c00a40098016 0x31bc00640078016))) (q (q (w 0x5e402b802f0972 0x2c00a82550096 0x10c0018009000e 0x234a001c0010032) (w 0x24025800312d2 0xc0a000c00b0002 0xe00081c902ea 0x1d9c3ae80530dd1)) (q (w 0x5a407b87690e12 0x3422003c393004a 0x2c12004c0010302 0xe4c0058015147a) (w 0x3e00080a0801b 0x322006c00d000d 0x461c98001147a 0x18fc33580fb0319))))) (q (q (q (q (w 0x4e0058c77132a 0x1104095824d032d 0x9ec34980230586 0x4c0798d1b16da) (w 0xcbc11440138002 0x1bdc380801d88c6 0x451a86f90dfa 0x4c6398393004a)) (q (w 0xe4c0058015083a 0x23c15b8146803f 0x1e0c3868b7b0dd6 0xe4c00087810efa) (w 0xcbc04787028047 0x31cc51a80010de2 0x7c01f80f30046 0xe4c01280010022))) (q (q (w 0x360a2800d000e 0xac457f832716ed 0x9cc6748c67160a 0x72445a80030f02) (w 0xb7a008c00b002a 0x540e4805919aa 0x32cc519401f8016 0x44000801f01e6)) (q (w 0x2c00a8003001e 0x1e044c687908007 0x151c2d3818b105a 0xa434980a70386) (w 0x4a4428819101c2 0x41f280c902ea 0x8a2007c00b002a 0x1e3c3098273132e)))) (q (q (q (w 0x43c087870f06 0x6ea008c00b002a 0x9e411b8609035a 0x4aa00fc00b002a) (w 0x7d412686930c12 0x110412d81a70412 0x1fc5ce848f003e 0x38463b80f310be)) (q (w 0x40058015105a 0x204138823e8047 0xaa402e80410d56 0x1ec43f587ed00f2) (w 0x3cc011871f0fbe 0xd341a7884f18ee 0x6c07080f106a6 0x4d442f882d139e))) (q (q (w 0x4c00880250002 0xc007800b002a 0x743d1401b801a 0x1e6c3cc879f0f4e) (w 0x3c00980110036 0xc012800b002a 0x104350400f8002 0x2be41398525081e)) (q (w 0x17bc2d385f90a8e 0x12544cb84590bda 0x1e043be808f0f22 0xfc079800b002a) (w 0x32a008c001046a 0x13c220809500c2 0xa8c126833d032e 0x38407880f5060a)))))) (q (q (q (q (q (w 0x1cec400885f105a 0x123c24982cf0f96 0x2c00a832f173a 0xfc0798017004a) (w 0x3c0088135046a 0x4e000800d0006 0x1ec4047815f0fd9 0xfc07981350026)) (q (w 0xc0078011046a 0x1e62001c001001a 0x36a001c0030026 0x1e3c03e861301ee) (w 0x3e01280010eba 0xcbc5ce80d30eed 0x3c416802101ee 0x1b2008c0250002))) (q (q (w 0x1dc41d280490816 0x19427c838f11e6 0x4545819f0382 0x4e3848769004a) (w 0x182400f81f504b5 0x123c009819b184a 0xcbc5ce88850eee 0x17a403f80f701ea)) (q (w 0x4d442f882d0042 0x940058015001e 0x3bc0a940118022 0x347a009c135004a) (w 0x3cc0e08adf03da 0x5e00081cd006a 0xec2008c0030021 0x14e42ac813d0132)))) (q (q (q (w 0xe841f486930a6e 0x6841e2818b00f6 0x2c00a8001033a 0xa04305808a8037) (w 0x760008b6d01e6 0x1db43b482290ee9 0x3bc03a8859003f 0x4c2f9801b003a)) (q (w 0xd2c006800b002a 0x4d400880250002 0x940108003001e 0x764238400f8006) (w 0x116405940118012 0x4e0128001050a 0xc440d4861705f9 0x1fc02382df0616))) (q (q (w 0x5c10f825302da 0x54008801301e6 0x1e0c000803f0016 0x4601280f70e1a) (w 0x185417e81b70371 0x4c079821f0c2e 0x11c099830b0622 0x443c3825302d2)) (q (w 0x1de43c1870d01ee 0x9400580150eba 0x3ca008c001007e 0x401f800903b2) (w 0x56c01688f28013 0x13bc2e780af02e2 0x11e412885eb09da 0x6841428181011a))))) (q (q (q (q (w 0x2c00a80010012 0x2e7407587768027 0x1dc1b4401b865e 0x2c167807900f6) (w 0x216400d401d8002 0xd4c041401b8002 0x1f7c3f387ed0fca 0x6c011c7990e3e)) (q (w 0x4c0798017003a 0x9400580150012 0x4401f85d50696 0x40068003001e) (w 0x4d44c084748027 0x14942ad858504c2 0x9442f5805f0d26 0xa140c0847b00ee))) (q (q (w 0xfc1a580250016 0x2be200bc0110002 0x5413d83f503ea 0xd2c047401d8016) (w 0x9e414840278002 0x5400080230176 0x74013801b0016 0x44009801701e6)) (q (w 0xc00785d5007e 0xe0008025001a 0x640058969000d 0x72415f40038006) (w 0x22430340078002 0x96a006c0010316 0x504102827b019a 0x260a007c17b001a)))) (q (q (q (w 0x10c25c888508c6 0x1c009c8d30023 0x2c00a8003001e 0x1c0068012801f) (w 0x5e00580150006 0xedc0f7817d0c9d 0x96c0d2810503ee 0x8140a18af1019a)) (q (w 0xc00381dd0282 0x6e00580150002 0x2c00a815b02b9 0x1c2758010803b) (w 0x3c00580150006 0x2c00a81c1003a 0x6c009401d802e 0x1c0078017003a))) (q (q (w 0x3e00580150006 0x122c23b84630bbd 0xf7c01981c30b4e 0x13e427e840307a2) (w 0x48c1d980990396 0x7340d288d50602 0x5fc035800d071a 0xc0038043025a)) (q (w 0x54000817b001e 0x2854385400d8016 0x8140a181a518f2 0x5ec006820b01e6) (w 0xc00080070086 0x36007800b002a 0x13e429481570805 0xc041d980990396)))))))) (q (q (q (q (q (w 0x13740ce80bf11aa 0xc02009c00103ba 0x2fc07982050286 0x4e00984dd0002) (w 0xc041d981e5048d 0x4c0e088b50037 0x54000800f001a 0x2b12006c0030016)) (q (w 0xb1c1428181054a 0x3e00680010006 0xb5410781550125 0x17aa009c001007e) (w 0xe3407684ef022a 0xfc07982050286 0x2c00a800f0002 0x2c200ec003001a))) (q (q (w 0xca2011c00105d6 0x8140118105008a 0x54000803f01e6 0x7da011c0030016) (w 0x74513802302b6 0x3c07982050286 0x2c001801501ce 0x3e000800d007e)) (q (w 0xb1c0358ac50509 0x12541b2401d8002 0x27c43c868f06c6 0x240ee81430602) (w 0x69410280130416 0x3cc005801518f2 0xfc001800f003a 0x2aa004c001001a)))) (q (q (q (w 0x33c014813f0232 0x1a4c0fd84310386 0x6740d0812d02fe 0x415d400d8002) (w 0x31e409f400f840a 0x3c05582b5170e 0x3400080f3040a 0x8e00082f68027)) (q (w 0x1a4c10980cd03ad 0xa9c0ca40258026 0x91c14d80278002 0x401180ab0502) (w 0xa240f8847c805b 0x6ac0628121145a 0xf40be83290052 0x26c0ca809905e2))) (q (q (w 0x2c00a80010006 0x104c59a801e8053 0x29425b88570be6 0xa412480110256) (w 0x94112802d054e 0x4c01180430156 0x2c00a8001001a 0x5200fc0090006)) (q (w 0x4e001800b0026 0x24000801f007e 0x4b40bf80c2803f 0x26044ce40258002) (w 0xac15a812304f2 0x81400781a50086 0xc004802501e6 0xa6000800b002a))))) (q (q (q (q (w 0x75c04c875b0799 0x59a015c38d0d26 0x169c0548379081e 0xa040428261076e) (w 0xfc013824705e2 0x8c055802b0136 0xc004801f0052 0x1400580150002)) (q (w 0x54001801f0002 0x40d240058016 0xc0038ba08013 0x143e6800b002a) (w 0x22244f38576803f 0x1ec43cc801d0602 0x540018001000e 0x1e00f80050016))) (q (q (w 0x322c11582050285 0x2c00a80070012 0x6c00f80050006 0xc0058015003e) (w 0x1e00080050f62 0x6e01f80230041 0x322c091800f12a5 0xc01287cd0012)) (q (w 0x1c00d800b002a 0xc00580150002 0x5a002c0050f9a 0xc00083310302) (w 0x3cc01f8010800f 0x545ea8019000e 0x12c46980010016 0x35a003c003000a)))) (q (q (w 0x25a400540098002 0x240038056801f 0x540018005001e 0x58c08e40078016) (w 0x33c06081e70386 0x1a4c2188899183a 0x91c0ca81e30256 0x3401f827d0586)) (q (w 0x400380ab0026 0x14007804b0032 0x580150006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h40 h45 h55 h59 h61 h64 h79 h92 h94 h95 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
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
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,(R u111 (R u103 Z2002 103) 111),Z3220⟩,⟨(R u15 Z302 15),Z1215,(R u45 Z2281 45),Z3816⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1388 u92 92) u95 95),Z2653,Z3959⟩,⟨Z830,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1077 18),(R u45 Z2083 45),Z3385⟩,⟨Z380,Z1234,Z2342,Z3902⟩,⟨(R Z617 u92 92),Z1411,Z2692,(R Z4000 u112 112)⟩,⟨(R u82 Z910 82),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),Z4074⟩⟩,⟨⟨Z185,Z1132,(R u98 Z2158 98),Z3560⟩,⟨(R u65 Z437 65),Z1273,Z2512,Z3921⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1494 u94 94) u95 95),(R (R Z2748 u119 119) u125 125),Z4018⟩,⟨Z950,(R u40 (R u34 Z1811 34) 40),Z2997,Z4097⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2228,Z3644⟩,⟨Z512,(R u18 Z1305 18),Z2598,Z3939⟩,⟨(R Z722 u94 94),Z1516,Z2788,Z4036⟩,⟨(R u18 Z983 18),Z1905,(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,(R u40 Z2027 40),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z317 15),Z1222,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3847⟩,⟨(R (R Z588 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),Z2657,Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),Z2912,Z4060⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1088 18),(R u34 Z2119 34),Z3491⟩,⟨(R Z401 u104 104),Z1247,Z2348,(R Z3907 u107 107)⟩,⟨Z624,Z1418,Z2699,Z4006⟩,⟨Z917,Z1766,Z2966,Z4078⟩⟩,⟨⟨Z194,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2172,Z3586⟩,⟨(R u65 Z446 65),Z1282,Z2538,Z3925⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1498 u94 94) u125 125),Z2755,(R Z4023 u107 107)⟩,⟨Z961,(R u98 Z1839 98),Z3007,Z4101⟩⟩,⟨⟨(R u65 Z239 65),Z1191,Z2232,Z3689⟩,⟨(R u15 Z519 15),(R u82 Z1334 82),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3944⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1606,Z2795,Z4042⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3118 u123 123) u128 128),(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,(R u40 (R Z2034 u39 39) 40),Z3319⟩,⟨Z332,Z1226,(R u45 Z2330 45),Z3866⟩,⟨Z598,Z1399,Z2673,Z3987⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1730 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),(R u34 Z2132 34),Z3498⟩,⟨(R Z405 u104 104),Z1256,(R (R Z2377 u109 109) u112 112),Z3912⟩,⟨(R u15 Z632 15),Z1453,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4010⟩,⟨Z934,(R u103 Z1779 103),Z2977,(R Z4086 u112 112)⟩⟩,⟨⟨(R u1 Z207 1),Z1156,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3604⟩,⟨(R u65 Z452 65),Z1287,(R u34 (R u18 Z2560 18) 34),(R Z3931 u112 112)⟩,⟨Z702,Z1503,Z2768,Z4028⟩,⟨Z966,Z1852,Z3016,(R Z4117 u107 107)⟩⟩,⟨⟨Z277,Z1199,Z2240,Z3765⟩,⟨(R u15 Z525 15),Z1344,Z2630,Z3948⟩,⟨Z814,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2805,Z4046⟩,⟨(R Z1021 u92 92),(R u98 Z1937 98),(R (R Z3123 u92 92) u128 128),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4164,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1070,(R u45 Z2070 45),Z3325⟩,⟨(R u103 Z345 103),Z1230,(R u45 Z2335 45),Z3898⟩,⟨(R Z612 u92 92),Z1403,Z2681,Z3992⟩,⟨(R u82 Z903 82),(R u98 Z1736 98),Z2947,(R Z4070 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1121 82),(R u98 Z2151 98),Z3517⟩,⟨(R u1 Z421 1),Z1264,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3916⟩,⟨(R u45 Z638 45),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2733,Z4014⟩,⟨Z938,(R u40 (R u34 Z1800 34) 40),Z2991,Z4093⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),Z2223,Z3635⟩,⟨Z497,(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R Z718 u94 94),Z1510,Z2781,Z4032⟩,⟨(R u18 Z972 18),(R u103 Z1881 103),Z3086,(R Z4121 u107 107)⟩⟩,⟨⟨Z293,Z1211,Z2265,Z3799⟩,⟨Z536,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u40 Z2875 40),Z4050⟩,⟨Z1037,(R u98 Z1950 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,(R (R (R u103 Z2007 103) u104 104) u119 119),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z305 15),Z1216,(R u45 Z2283 45),Z3817⟩,⟨(R (R Z563 u79 79) u107 107),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2654,Z3960⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z4057⟩⟩,⟨⟨(R u1 Z103 1),(R u18 Z1081 18),(R (R Z2112 u107 107) u109 109),Z3428⟩,⟨Z384,Z1235,Z2343,Z3903⟩,⟨Z618,Z1412,Z2693,Z4003⟩,⟨(R u82 Z912 82),(R u98 (R Z1745 u66 66) 98),(R Z2963 u125 125),Z4075⟩⟩,⟨⟨Z187,Z1135,(R u98 Z2160 98),Z3581⟩,⟨(R u65 Z440 65),Z1274,Z2513,Z3922⟩,⟨Z671,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4019⟩,⟨Z951,(R u40 (R u34 Z1812 34) 40),Z2998,Z4098⟩⟩,⟨⟨(R u65 Z233 65),Z1184,Z2229,Z3651⟩,⟨(R u15 Z513 15),(R u18 Z1306 18),Z2610,Z3941⟩,⟨(R Z723 u94 94),Z1521,Z2789,Z4037⟩,⟨(R u18 Z985 18),(R u40 (R u34 Z1906 34) 40),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,(R u40 Z2028 40),(R (R Z3229 u94 94) u128 128)⟩,⟨(R Z323 u39 39),Z1223,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3848⟩,⟨(R (R Z590 u16 16) u140 140),Z1395,Z2664,Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1694 65) 98),Z2921,Z4061⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1089 18),(R u34 Z2122 34),Z3493⟩,⟨(R Z402 u104 104),Z1248,Z2374,(R Z3909 u112 112)⟩,⟨(R u45 Z628 45),Z1420,Z2700,Z4007⟩,⟨Z922,(R Z1768 u39 39),Z2968,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2174,Z3598⟩,⟨(R u65 Z447 65),Z1283,Z2539,Z3926⟩,⟨Z698,(R (R Z1499 u95 95) u125 125),Z2757,(R Z4025 u112 112)⟩,⟨Z962,(R u98 Z1840 98),Z3010,Z4102⟩⟩,⟨⟨Z244,Z1192,Z2233,Z3691⟩,⟨Z521,(R (R Z1337 u92 92) u94 94),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3945⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1617,Z2799,Z4043⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1918 34) 40),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1064,Z2064,Z3321⟩,⟨(R u103 Z333 103),Z1227,(R u45 Z2331 45),Z3868⟩,⟨Z600,Z1400,Z2678,Z3988⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1731 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R u34 Z2134 34),Z3500⟩,⟨(R u1 Z411 1),Z1259,(R (R Z2378 u109 109) u112 112),Z3913⟩,⟨(R u45 (R u15 Z633 15) 45),Z1455,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4011⟩,⟨Z935,(R u103 Z1791 103),Z2978,Z4089⟩⟩,⟨⟨(R u1 Z211 1),Z1158,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3613⟩,⟨Z486,Z1288,(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨Z704,Z1504,Z2776,Z4029⟩,⟨Z967,(R u45 Z1860 45),Z3017,(R Z4118 u107 107)⟩⟩,⟨⟨Z282,Z1200,Z2241,Z3773⟩,⟨(R u15 Z529 15),Z1349,Z2636,(R Z3950 u107 107)⟩,⟨Z815,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2859,Z4047⟩,⟨Z1023,(R u98 Z1938 98),Z3177,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4165,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1072,(R u45 Z2076 45),Z3327⟩,⟨(R Z347 u79 79),Z1231,(R u45 Z2337 45),Z3899⟩,⟨(R Z614 u92 92),Z1404,Z2682,(R Z3995 u107 107)⟩,⟨(R u82 Z906 82),(R u98 Z1737 98),Z2948,Z4071⟩⟩,⟨⟨Z172,(R Z1126 u94 94),(R u98 Z2152 98),Z3521⟩,⟨(R u1 Z423 1),Z1265,Z2488,Z3917⟩,⟨Z650,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2736,Z4015⟩,⟨Z941,(R u34 Z1801 34),Z2992,Z4094⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),Z2224,Z3639⟩,⟨Z498,(R u18 Z1299 18),(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z719,Z1512,Z2782,Z4033⟩,⟨(R u18 Z974 18),(R u103 Z1882 103),Z3087,(R Z4122 u107 107)⟩⟩,⟨⟨(R Z296 u66 66),Z1212,Z2269,Z3800⟩,⟨Z541,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u40 Z2878 40),Z4051⟩,⟨Z1038,(R Z1955 u104 104),(R (R (R Z3199 u61 61) u64 64) u190 190),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u40 Z2025 40),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z308 15),Z1217,(R u45 Z2294 45),Z3823⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2655,Z3981⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4058⟩⟩,⟨⟨(R u1 Z104 1),(R u18 Z1083 18),(R (R Z2116 u107 107) u109 109),Z3488⟩,⟨Z387,Z1236,Z2344,Z3904⟩,⟨(R u15 Z621 15),Z1413,Z2696,Z4004⟩,⟨(R u82 Z914 82),Z1746,(R (R Z2964 u123 123) u125 125),Z4076⟩⟩,⟨⟨(R Z190 u66 66),Z1141,(R u98 Z2161 98),Z3582⟩,⟨(R u65 Z441 65),Z1277,Z2525,Z3923⟩,⟨Z681,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4020⟩,⟨Z952,(R u98 Z1827 98),Z3003,Z4099⟩⟩,⟨⟨(R u65 Z237 65),Z1187,Z2230,Z3661⟩,⟨Z515,(R u82 Z1322 82),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3942⟩,⟨(R u15 Z735 15),Z1525,Z2793,(R Z4039 u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4158,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,(R u40 Z2029 40),Z3317⟩,⟨Z329,Z1224,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3849⟩,⟨Z592,Z1397,Z2665,Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1695 65) 98),Z2922,Z4062⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),(R u34 Z2125 34),Z3495⟩,⟨(R Z403 u104 104),Z1251,Z2375,Z3910⟩,⟨(R u15 Z630 15),Z1447,Z2706,Z4008⟩,⟨Z924,(R Z1769 u39 39),Z2969,(R Z4082 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2179,Z3602⟩,⟨(R u65 Z449 65),Z1285,(R u34 (R u18 Z2551 18) 34),Z3927⟩,⟨Z699,Z1501,Z2761,Z4026⟩,⟨Z963,(R u98 Z1841 98),Z3013,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨Z275,Z1196,Z2235,Z3726⟩,⟨Z522,Z1341,Z2623,Z3946⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2802,Z4044⟩,⟨(R u82 Z1009 82),(R u34 Z1922 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4162,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1065,(R u45 Z2065 45),Z3323⟩,⟨(R u103 Z336 103),Z1228,(R u45 Z2332 45),Z3895⟩,⟨Z604,Z1401,Z2679,Z3990⟩,⟨(R u82 Z901 82),(R u98 Z1732 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4066⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1114 82),(R u98 Z2145 98),Z3505⟩,⟨(R u1 Z417 1),Z1260,(R (R Z2379 u109 109) u112 112),Z3914⟩,⟨(R u45 (R u15 Z634 15) 45),Z1464,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4012⟩,⟨Z936,(R Z1796 u107 107),Z2989,Z4090⟩⟩,⟨⟨(R u1 Z212 1),Z1161,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3632⟩,⟨Z488,(R u18 Z1290 18),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z706,Z1507,Z2778,Z4030⟩,⟨Z970,(R u45 Z1872 45),Z3071,(R Z4119 u107 107)⟩⟩,⟨⟨Z287,Z1202,Z2242,Z3774⟩,⟨(R u15 Z530 15),Z1355,(R (R Z2641 u119 119) u123 123),(R Z3952 u112 112)⟩,⟨Z817,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u40 Z2871 40),Z4048⟩,⟨Z1025,(R u98 Z1948 98),Z3194,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4166,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1074,(R u45 Z2077 45),Z3328⟩,⟨Z353,Z1232,(R u45 Z2339 45),Z3900⟩,⟨(R Z615 u92 92),Z1406,Z2690,(R Z3996 u107 107)⟩,⟨(R u82 Z907 82),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4072⟩⟩,⟨⟨Z175,Z1129,(R u98 Z2154 98),Z3553⟩,⟨(R u1 Z424 1),Z1267,Z2499,Z3918⟩,⟨Z652,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2745,Z4016⟩,⟨Z948,(R u34 Z1802 34),Z2994,Z4095⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1180 u95 95) u119 119),Z2226,Z3641⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),Z2594,Z3937⟩,⟨(R Z720 u94 94),Z1513,Z2783,Z4034⟩,⟨(R u18 Z981 18),(R u103 Z1894 103),Z3091,(R Z4123 u107 107)⟩⟩,⟨⟨(R Z298 u66 66),Z1213,(R (R Z2270 u107 107) u112 112),Z3810⟩,⟨Z546,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2647,Z3957⟩,⟨(R (R Z827 u79 79) u112 112),Z1659,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4052⟩,⟨Z1043,(R u111 (R u103 Z1995 103) 111),(R (R (R Z3200 u61 61) u64 64) u190 190),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u40 Z2026 40),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨(R u15 Z314 15),Z1218,(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3845⟩,⟨Z565,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2656,Z3982⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1689 65) 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1087 18),Z2117,Z3489⟩,⟨Z400,Z1242,Z2345,Z3905⟩,⟨(R u45 (R u15 Z622 15) 45),Z1415,Z2697,Z4005⟩,⟨(R u82 (R Z916 u66 66) 82),Z1754,Z2965,Z4077⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1150 u31 31) u151 151),(R u98 Z2163 98),Z3585⟩,⟨(R u65 Z443 65),Z1280,Z2537,Z3924⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2753,Z4021⟩,⟨Z960,(R u98 Z1828 98),Z3004,Z4100⟩⟩,⟨⟨(R u65 Z238 65),Z1190,Z2231,Z3670⟩,⟨(R u15 Z518 15),(R u82 Z1323 82),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3943⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z1526,Z2794,(R Z4041 u112 112)⟩,⟨(R u82 Z999 82),(R u40 (R u34 Z1916 34) 40),Z3111,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4159,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1059,(R u40 Z2031 40),Z3318⟩,⟨(R u103 Z330 103),Z1225,Z2329,Z3854⟩,⟨Z595,Z1398,Z2671,Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),(R u34 Z2131 34),Z3496⟩,⟨(R Z404 u104 104),Z1254,(R (R Z2376 u109 109) u112 112),Z3911⟩,⟨(R u45 (R u15 Z631 15) 45),Z1452,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4009⟩,⟨Z926,(R u103 Z1778 103),Z2972,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2185,Z3603⟩,⟨(R u65 Z450 65),Z1286,(R u34 (R u18 Z2557 18) 34),(R Z3929 u107 107)⟩,⟨Z701,Z1502,Z2767,Z4027⟩,⟨Z964,(R Z1850 u104 104),Z3015,(R Z4116 u107 107)⟩⟩,⟨⟨Z276,Z1197,Z2236,Z3756⟩,⟨(R u15 Z524 15),Z1343,Z2624,Z3947⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2804,Z4045⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4142⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,Z1069,Z2067,Z3324⟩,⟨(R u103 Z342 103),Z1229,(R u45 Z2333 45),Z3896⟩,⟨Z606,Z1402,Z2680,Z3991⟩,⟨(R u82 Z902 82),(R u98 Z1735 98),Z2946,(R Z4068 u107 107)⟩⟩,⟨⟨Z139,(R u82 Z1115 82),(R u98 Z2148 98),Z3506⟩,⟨(R u1 Z420 1),Z1262,(R u40 Z2446 40),Z3915⟩,⟨(R u45 Z637 45),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2732,Z4013⟩,⟨Z937,Z1799,Z2990,Z4092⟩⟩,⟨⟨(R u1 Z213 1),Z1167,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3633⟩,⟨Z491,(R u18 Z1293 18),(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨Z710,Z1509,Z2779,Z4031⟩,⟨(R u18 Z971 18),(R Z1875 u39 39),Z3085,(R Z4120 u107 107)⟩⟩,⟨⟨Z288,Z1210,Z2247,Z3793⟩,⟨(R u15 Z531 15),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨Z820,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2872,Z4049⟩,⟨Z1032,(R u98 Z1949 98),Z3195,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2080,Z3357⟩,⟨(R (R Z374 u16 16) u136 136),Z1233,Z2341,Z3901⟩,⟨(R Z616 u92 92),Z1407,Z2691,(R Z3999 u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),Z4073⟩⟩,⟨⟨Z184,Z1130,(R u98 Z2157 98),Z3559⟩,⟨(R u65 Z434 65),Z1268,Z2511,Z3920⟩,⟨(R (R Z666 u79 79) u109 109),Z1490,(R (R Z2747 u119 119) u125 125),Z4017⟩,⟨Z949,(R u40 (R u34 Z1810 34) 40),Z2995,Z4096⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),Z2227,Z3642⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),Z2597,Z3938⟩,⟨(R Z721 u94 94),Z1515,Z2787,Z4035⟩,⟨(R u18 Z982 18),(R Z1903 u109 109),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4133 u112 112)⟩⟩,⟨⟨Z300,Z1214,(R (R Z2271 u107 107) u112 112),Z3813⟩,⟨(R (R Z560 u79 79) u107 107),Z1381,Z2652,Z3958⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2898,(R Z4054 u107 107)⟩,⟨Z1044,(R u111 (R u103 Z1999 103) 111),(R (R (R Z3201 u61 61) u64 64) u190 190),Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
