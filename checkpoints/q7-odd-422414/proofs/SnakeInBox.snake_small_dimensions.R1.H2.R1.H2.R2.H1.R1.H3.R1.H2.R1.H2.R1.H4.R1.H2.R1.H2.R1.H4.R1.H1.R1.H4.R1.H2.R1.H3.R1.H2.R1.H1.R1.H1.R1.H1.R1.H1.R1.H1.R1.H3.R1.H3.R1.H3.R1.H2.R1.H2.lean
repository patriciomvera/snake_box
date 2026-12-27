import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2541400 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 136354006221000) (lf 3391835)) (node (lf 7674638256168252833928) (lf 32439015923739) (lf 1612345298024710182) (lf 9664512016)) (node (lf 990879889489084564) (lf 7047094345) (lf 9298276040562678857908) (lf 548910)) (node (lf 58827026571307) (lf 50033618214931) (lf 3227941) (lf 136354072559706))) (node (node (lf 13355786375) (lf 16443154611) (lf 120410617757850) (lf 3539303)) (node (lf 14161436819) (lf 68723570860077) (lf 68726792478797) (lf 1875992)) (node (lf 417827) (lf 7181393995) (lf 2072701) (lf 15369420854)) (node (lf 3288702989) (lf 1089990970819895442) (lf 3211569) (lf 16241279082))) (node (node (lf 2885902347) (lf 101167352135830) (lf 139103053766813) (lf 3424627)) (node (lf 118209782145159) (lf 12953518256) (lf 1990771) (lf 10469851164)) (node (lf 1876149) (lf 14027432139) (lf 1056893) (lf 138550948364346)) (node (lf 1450033) (lf 16443482325) (lf 3522875) (lf 1450033))) (node (node (lf 139279) (lf 66524816023577) (lf 63229100089443) (lf 3416479)) (node (lf 102814874558611) (lf 1876173) (lf 68727329415221) (lf 14631067738)) (node (lf 3825541159) (lf 183623408467982) (lf 3514795) (lf 16241279043)) (node (lf 1466419) (lf 118211594469526) (lf 3244363) (lf 1466419)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 51133398278171) (lf 3178845)) (node (lf 3422740499) (lf 1414162721943142426) (lf 13282128667113555558440) (lf 138548129792016)) (node (lf 1812127759) (lf 15638012103) (lf 66528305946681) (lf 1876014)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 3162407) (lf 868453))) (node (node (lf 11208417415) (lf 31339772796967) (lf 8389369947) (lf 3342697)) (node (lf 1677910035) (lf 35738221912093) (lf 16980484301) (lf 16643981336)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 14020102025498824900700) (lf 136351656640566)) (node (lf 15906218155) (lf 7852433491) (lf 3309875) (lf 138554706460786))) (node (node (lf 13624369291) (lf 1515577) (lf 995415378645057692) (lf 3178869)) (node (lf 1946378259) (lf 106115221553312) (lf 1666395090623021106) (lf 376867)) (node (lf 56628003282983) (lf 14832771277) (lf 1056833) (lf 12885729344)) (node (lf 35737416622097) (lf 48934106488855) (lf 3375425) (lf 35737416622097))) (node (node (lf 3154239499) (lf 106115288719529) (lf 860261) (lf 3441023)) (node (lf 120409073885339) (lf 6912811079) (lf 112434676543674628493180980) (lf 1335398)) (node (lf 7046897705) (lf 663569) (lf 3211543) (lf 14362124374)) (node (lf 63225475784723) (lf 8120901719) (lf 3457359) (lf 63225475784723)))) (node (node (node (lf 1105927) (lf 4094074931) (lf 1558296054712582170) (lf 3375457)) (node (lf 5570453523) (lf 102816283967642) (lf 1117020815994978472) (lf 376856)) (node (lf 19193315342) (lf 15638143177) (lf 13872528070709319761976) (lf 16643981358)) (node (lf 102815948431499) (lf 133605361361107) (lf 3309867) (lf 16643981413))) (node (node (lf 109960827576454) (lf 1396146674501828646) (lf 6241820701) (lf 3539307)) (node (lf 47832447000599) (lf 95509714830349899516968988) (lf 1135037413527748780) (lf 10469359644)) (node (lf 10773348927599370633250) (lf 1679437) (lf 139104664527069) (lf 117660227125306)) (node (lf 26941189349415) (lf 7852499029) (lf 3424567) (lf 26941189349415))) (node (node (lf 95118293049483) (lf 35737953558553) (lf 6241853521) (lf 3252619)) (node (lf 50031738724379) (lf 811075) (lf 134156727763122) (lf 12482723875)) (node (lf 56628003266567) (lf 15906480269) (lf 3227907) (lf 133053792796736)) (node (lf 106114751766673) (lf 1540278906820018198) (lf 3522881) (lf 106114751766673))) (node (node (lf 385039) (lf 136902151184553) (lf 1908965) (lf 9663873040)) (node (lf 981870491076804746) (lf 6912794631) (lf 136905641320629) (lf 16241680498)) (node (lf 12416589993) (lf 14027399313) (lf 3359007) (lf 133055269191766)) (node (lf 63225878437907) (lf 5973385241) (lf 3277139) (lf 63225878437907)))) (node (node (node (lf 2617434119) (lf 7852204085) (lf 990912328639266970) (lf 3539297)) (node (lf 12013723795) (lf 68723839311931) (lf 1630362445917470762) (lf 548888)) (node (lf 12886220956) (lf 1663051) (lf 136905574121688) (lf 12214362166)) (node (lf 3288703019) (lf 133605361344659) (lf 3457327) (lf 868454))) (node (node (lf 1006739467) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3342701)) (node (lf 5838659591) (lf 1441222253865304120) (lf 1908913) (lf 117658213859356)) (node (lf 1482921) (lf 6241787981) (lf 16980476124) (lf 12483084346)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3211577) (lf 1360113478899417126))) (node (node (lf 918828892453707914) (lf 35737953542169) (lf 193522637176920) (lf 3187075)) (node (lf 6107127819) (lf 1679561) (lf 68727597867123) (lf 1335363)) (node (lf 88859811120682653817520134) (lf 5033746447) (lf 3326211) (lf 14630469699)) (node (lf 12953460905) (lf 118761685926086) (lf 3227973) (lf 12953460905))) (node (node (lf 114910844559501) (lf 1531963) (lf 57731273482279) (lf 102264245534736)) (node (lf 10478164998020038606860) (lf 5436416071) (lf 139104933028021) (lf 16912769148)) (node (lf 15637749897) (lf 63227757764691) (lf 3490079) (lf 15369715802)) (node (lf 102816619602099) (lf 136903762043093) (lf 3473751) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 136354006204616) (lf 3473755)) (node (lf 1204243) (lf 1414163272303001642) (lf 1908841) (lf 9664544784)) (node (lf 990879889489084556) (lf 7047159881) (lf 2039929) (lf 14362001454)) (node (lf 58827831877675) (lf 63227757748243) (lf 3260709) (lf 138553095848026))) (node (node (lf 10134610055) (lf 16443187381) (lf 1810525) (lf 3178857)) (node (lf 99516339626131) (lf 68723570860061) (lf 68726792478765) (lf 835608)) (node (lf 811043) (lf 6107521035) (lf 68727329366109) (lf 12214648886)) (node (lf 7315267629) (lf 1744981) (lf 3244337) (lf 16643981418))) (node (node (lf 5033385995) (lf 828762948696850582) (lf 139103053717661) (lf 3473779)) (node (lf 100065692762246) (lf 12953518240) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 1026919682631073954) (lf 14832738507) (lf 8658067521) (lf 12885450816)) (node (lf 35737416622125) (lf 16443416725) (lf 3178813) (lf 35737416622125))) (node (node (lf 3154255887) (lf 94300641405253634983526424) (lf 15302680738) (lf 3359103)) (node (lf 120407060603027) (lf 1876181) (lf 68727597867061) (lf 1876003)) (node (lf 7046766631) (lf 1712209) (lf 3547567) (lf 16643981379)) (node (lf 32439284441139) (lf 1777753) (lf 3342667) (lf 32439284441139)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 51133398212635) (lf 3244381)) (node (lf 5570224147) (lf 12550815914) (lf 13282196222757233557544) (lf 10469212184)) (node (lf 157231907782670) (lf 13490512009) (lf 13872528070710125199448) (lf 835630)) (node (lf 58827831861259) (lf 102158438020455122562727954) (lf 3211559) (lf 1876074))) (node (node (lf 13355901063) (lf 31339772796951) (lf 6241869853) (lf 3391851)) (node (lf 1677910023) (lf 68723839311917) (lf 16980484269) (lf 16912449560)) (node (lf 1859747) (lf 120410282221707) (lf 14020102025498824900668) (lf 138550679928886)) (node (lf 11879686285) (lf 6241853525) (lf 3326259) (lf 138555109113976))) (node (node (lf 13624500363) (lf 35737953558581) (lf 1135028616763703452) (lf 3277173)) (node (lf 1946378251) (lf 581699) (lf 134706483585203) (lf 1335342)) (node (lf 56628540153895) (lf 15906513101) (lf 3162371) (lf 15369502784)) (node (lf 35737416572945) (lf 1540279456911474758) (lf 3408193) (lf 35737416572945))) (node (node (lf 3154239495) (lf 136902151184567) (lf 893029) (lf 3473791)) (node (lf 120409073868947) (lf 56630687899719) (lf 112434676557187076642734132) (lf 868387)) (node (lf 11879653543) (lf 5436448785) (lf 3244315) (lf 15369683030)) (node (lf 32439284424723) (lf 5973401625) (lf 3490127) (lf 32439284424723)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 1558295504352788506) (lf 3440993)) (node (lf 10403094675) (lf 35738222026805) (lf 59930565173323) (lf 12214255640)) (node (lf 157231907782670) (lf 14564270217) (lf 136905641238745) (lf 16912449582)) (node (lf 94569476931722) (lf 133605361377491) (lf 3359023) (lf 16644874360))) (node (node (lf 109962438189190) (lf 1396146674501828630) (lf 8389369933) (lf 3178861)) (node (lf 3691175955) (lf 1581121) (lf 1941737) (lf 100066027552796)) (node (lf 1384611) (lf 5436448843) (lf 139104597410012) (lf 119859250413626)) (node (lf 26941189349391) (lf 7852433429) (lf 3473719) (lf 26941189349391))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 8657805393) (lf 3375481)) (node (lf 3959644179) (lf 696397) (lf 1099011914909499570) (lf 12483584058)) (node (lf 56628540137479) (lf 5436432455) (lf 3260675) (lf 136352327729216)) (node (lf 12953460909) (lf 119311441748167) (lf 3547567) (lf 12953460909))) (node (node (lf 9664848010) (lf 864792845495992488) (lf 1941733) (lf 10939924496)) (node (lf 981886983751221386) (lf 118210990497927) (lf 139104664576213) (lf 16643981347)) (node (lf 15637815465) (lf 114912656949392) (lf 3408159) (lf 136353804124246)) (node (lf 92484965266054652776169490) (lf 8120901705) (lf 3293523) (lf 92484965266054652776169490)))) (node (node (node (lf 4764917767) (lf 7852236853) (lf 120960977617050) (lf 3424615)) (node (lf 14161207443) (lf 33539064504349) (lf 1630362445917274154) (lf 14362001432)) (node (lf 1335331) (lf 6107537483) (lf 136905574121656) (lf 117659958689846)) (node (lf 4094009387) (lf 1089990970954121427) (lf 3506479) (lf 16241279078))) (node (node (lf 1812062219) (lf 101717107957911) (lf 139103053766869) (lf 3285391)) (node (lf 5838921751) (lf 1441222253865304112) (lf 1712305) (lf 119857237147676)) (node (lf 1876137) (lf 7315529805) (lf 139104597410012) (lf 12483117114)) (node (lf 1360113478899417102) (lf 14832836821) (lf 3359035) (lf 1360113478899417102))) (node (node (lf 1171471) (lf 66524816023605) (lf 193522637176912) (lf 3219847)) (node (lf 6107389979) (lf 1745097) (lf 66528306159701) (lf 14362001443)) (node (lf 92370185240710) (lf 183623811153990) (lf 3350935) (lf 1876035)) (node (lf 11879653521) (lf 118761685926038) (lf 3260741) (lf 11879653521))) (node (node (lf 7674566190327676371080) (lf 33539064487979) (lf 1612345848116297798) (lf 105562780467216)) (node (lf 121506840682651) (lf 5973286983) (lf 9298276040563618513076) (lf 12214255662)) (node (lf 8560118009301034123400) (lf 63228026200147) (lf 3522847) (lf 14630568026)) (node (lf 133602945179827) (lf 136903762043081) (lf 3490135) (lf 133602945179827))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 1794139) (lf 3490139)) (node (lf 1543675923) (lf 1414163272303001626) (lf 66527500755017) (lf 133050571571216)) (node (lf 990878240020267148) (lf 14027399367) (lf 66528306077785) (lf 14630469678)) (node (lf 32438747488267) (lf 63228026183699) (lf 3309861) (lf 835685))) (node (node (lf 11208351879) (lf 16443154581) (lf 6241869909) (lf 3211625)) (node (lf 116560313360530) (lf 35738221977629) (lf 13429720636300764741676) (lf 868376)) (node (lf 1368227) (lf 7181262859) (lf 68727329366077) (lf 12214681654)) (node (lf 7315365933) (lf 5973385299) (lf 3162419) (lf 16912449642))) (node (node (lf 10403029131) (lf 101167352037526) (lf 139103053652125) (lf 3506547)) (node (lf 117657878806662) (lf 12953452704) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 1368103) (lf 15906480331) (lf 1056889) (lf 117660629778496)) (node (lf 26941189365777) (lf 1761367) (lf 3277117) (lf 26941189365777))) (node (node (lf 3154239499) (lf 106115288719541) (lf 1876069) (lf 3383707)) (node (lf 102814874558603) (lf 125358554317000) (lf 66528305913909) (lf 1335397)) (node (lf 3825606697) (lf 663629) (lf 3383707) (lf 16912449603)) (node (lf 63225610018867) (lf 5973401685) (lf 3359055) (lf 63225610018867)))) (node (node (node (lf 1335443) (lf 1482805) (lf 1558296054712647754) (lf 3342685)) (node (lf 3422773267) (lf 12550815898) (lf 16712016073) (lf 286744)) (node (lf 19193348118) (lf 14564335817) (lf 13872528070710125199416) (lf 868398)) (node (lf 90067113590792198824411146) (lf 120410953392339) (lf 3309863) (lf 16241279077))) (node (node (lf 13356032135) (lf 31339772698647) (lf 68725718605909) (lf 3441003)) (node (lf 3691192343) (lf 68723839311901) (lf 15906480301) (lf 10469269532)) (node (lf 434221) (lf 14631403723) (lf 14020102025498824769596) (lf 105565599039546)) (node (lf 15906218125) (lf 7852466261) (lf 3359031) (lf 15906218125))) (node (node (lf 7453250302387237781643) (lf 66524279136309) (lf 1135028616763637916) (lf 3309941)) (node (lf 3959660571) (lf 614467) (lf 134156727894226) (lf 12214255651)) (node (lf 30239724199943) (lf 15906611405) (lf 3187075) (lf 12885737536)) (node (lf 11215841098488869093392) (lf 1540279456911474710) (lf 3440961) (lf 11215841098488869093392))) (node (node (lf 122887) (lf 136901614297257) (lf 958565) (lf 3506559)) (node (lf 120409073868939) (lf 6912925767) (lf 139104933028083) (lf 1335402)) (node (lf 12416524455) (lf 5436416017) (lf 3391773) (lf 14362132566)) (node (lf 63225878470707) (lf 66526426882073) (lf 3539279) (lf 63225878470707)))) (node (node (node (lf 2617368583) (lf 4094107701) (lf 121510733439131) (lf 3490145)) (node (lf 14161191059) (lf 35738222026797) (lf 58830516477995) (lf 12482723864)) (node (lf 106113677893777) (lf 15638012041) (lf 136905641238713) (lf 102266795671606)) (node (lf 102266058326154) (lf 120410953375891) (lf 3408175) (lf 16912449637))) (node (node (lf 109962438246537) (lf 1396146674501730326) (lf 6241755165) (lf 3244397)) (node (lf 5838659603) (lf 35738222010417) (lf 1941713) (lf 102265050841116)) (node (lf 1482915) (lf 6241755211) (lf 16980541676) (lf 12483076154)) (node (lf 26941189316623) (lf 14564368595) (lf 3506487) (lf 26941189316623))) (node (node (lf 112711552966797) (lf 66524279136297) (lf 1585337443753328720) (lf 3424633)) (node (lf 6107127827) (lf 827477) (lf 133605831098546) (lf 12885426211)) (node (lf 88858040197222780681601030) (lf 5436432399) (lf 3285391) (lf 138551351017536)) (node (lf 11879686289) (lf 119311441748119) (lf 3178821) (lf 11879686289))) (node (node (lf 9664848006) (lf 1116994424628740264) (lf 2007269) (lf 9664053264)) (node (lf 1286173) (lf 13423403142) (lf 139104664576181) (lf 16644333688)) (node (lf 12416524425) (lf 1728595) (lf 3440927) (lf 138552827412566)) (node (lf 92487031301390908245950482) (lf 5973286937) (lf 3342675) (lf 92487031301390908245950482)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 120960977551514) (lf 3457383)) (node (lf 12013756563) (lf 68723570860085) (lf 1630361895557480490) (lf 14630469656)) (node (lf 319523) (lf 7181279307) (lf 136905573990584) (lf 119858981978166)) (node (lf 7315234859) (lf 981902380739747986) (lf 3522863) (lf 16643981414))) (node (node (lf 2885804043) (lf 100617327796375) (lf 121510733455517) (lf 3482023)) (node (lf 84023517546404981246148614) (lf 1441222253865271344) (lf 15906709713) (lf 10469810204)) (node (lf 1482925) (lf 5436448781) (lf 3129472) (lf 133053390143546)) (node (lf 1360113478899384334) (lf 16443449557) (lf 3391803) (lf 1360113478899384334))) (node (node (lf 25839664226315) (lf 35737953443865) (lf 193522637144144) (lf 3375485)) (node (lf 50031738707987) (lf 1876169) (lf 66528306159669) (lf 14362632278)) (node (lf 1384489) (lf 183623811153934) (lf 3449251) (lf 835651)) (node (lf 12953460881) (lf 972895731106496662) (lf 3293509) (lf 12953460881))) (node (node (lf 7674638247921714299016) (lf 33539064487963) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 86322065875085) (lf 7047028807) (lf 9150688575524852891828) (lf 12482723886)) (node (lf 1400875) (lf 63227623530515) (lf 3178789) (lf 14630600794)) (node (lf 133603213615283) (lf 119311374647496) (lf 3539287) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 51133398278219) (lf 3539291)) (node (lf 1812127763) (lf 1414163272302936090) (lf 66527500754985) (lf 136349106503696)) (node (lf 990879889489035404) (lf 14564270279) (lf 66528306077753) (lf 827438)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 3326245) (lf 1876070))) (node (node (lf 13355835527) (lf 1499191) (lf 6241869901) (lf 3309929)) (node (lf 1237015) (lf 68723839311925) (lf 13429788191944442740780) (lf 16241279000)) (node (lf 1400995) (lf 58829979607051) (lf 68727329235005) (lf 133053121708086)) (node (lf 11879686315) (lf 6241820755) (lf 3277107) (lf 136355683172466))) (node (node (lf 11476885643) (lf 100617260679318) (lf 1135028616763703500) (lf 3539315)) (node (lf 1269787) (lf 106115221553312) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 30239724216359) (lf 13758980237) (lf 8658034753) (lf 119859653066816)) (node (lf 35737416622121) (lf 48934106587159) (lf 3350935) (lf 35737416622121))) (node (node (lf 122891) (lf 136901614297269) (lf 827491) (lf 3408255)) (node (lf 120407060603019) (lf 1630279) (lf 112434528969722038816768052) (lf 835619)) (node (lf 7046832169) (lf 663625) (lf 3162391) (lf 119861129461846)) (node (lf 63225878454323) (lf 5973401673) (lf 3440975) (lf 63225878454323)))) (node (node (node (lf 89070240874630) (lf 3825639475) (lf 1558296054712647706) (lf 3318163)) (node (lf 5570256915) (lf 12550750362) (lf 16712016041) (lf 1335320)) (node (lf 19193348110) (lf 15638077641) (lf 13872528070710125068344) (lf 16241279022)) (node (lf 90068884532266470469812234) (lf 133605092925651) (lf 3162411) (lf 16242221170))) (node (node (lf 7305658333200028598407) (lf 30239992635415) (lf 8389369941) (lf 3457387)) (node (lf 5838675991) (lf 95509714816837451367415836) (lf 139104127393965) (lf 10940022812)) (node (lf 827445) (lf 13691871370) (lf 14020102025498287898684) (lf 12482797626)) (node (lf 1062946280693907596) (lf 5973385237) (lf 3408183) (lf 1062946280693907596))) (node (node (lf 86321394720907) (lf 35737953558569) (lf 1135028616360984732) (lf 3342709)) (node (lf 6107144219) (lf 680003) (lf 134156727894194) (lf 12215148598)) (node (lf 56628540203047) (lf 14832738445) (lf 3195139) (lf 12885770304)) (node (lf 11215908654132547092496) (lf 1540279456911376406) (lf 3506497) (lf 11215908654132547092496))) (node (node (lf 3154239495) (lf 136902151184565) (lf 1876195) (lf 3539327)) (node (lf 837755303000948874) (lf 5839052807) (lf 136905641320661) (lf 16241279011)) (node (lf 15637749927) (lf 14027432081) (lf 3490077) (lf 14362165334)) (node (lf 63225610002451) (lf 8120901717) (lf 3162451) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 3825639445) (lf 120960977617098) (lf 3514795)) (node (lf 10403111059) (lf 35738222026781) (lf 1630362445917470794) (lf 12885426200)) (node (lf 10805805200) (lf 8560262142083443769480) (lf 136905641107641) (lf 105565330604086)) (node (lf 1417261) (lf 133605092909203) (lf 3440943) (lf 16913309820))) (node (node (lf 1138699) (lf 1396146124410372118) (lf 8389369885) (lf 3309933)) (node (lf 3691175943) (lf 11806492703664571351088) (lf 1941681) (lf 105563585773596)) (node (lf 1417385) (lf 7315497035) (lf 16980541660) (lf 15369453626)) (node (lf 25841409253391) (lf 14832804051) (lf 3522871) (lf 25841409253391))) (node (node (lf 918828891648401546) (lf 66524279136281) (lf 193520221225040) (lf 3449251)) (node (lf 3959644171) (lf 11953940565911115726914) (lf 2007157) (lf 12886237248)) (node (lf 88859811084653856798556166) (lf 5436399631) (lf 3293443) (lf 14362001475)) (node (lf 106114751733905) (lf 118211661586583) (lf 3195205) (lf 106114751733905))) (node (node (lf 1187857) (lf 1116998273120764072) (lf 57731273482311) (lf 100065222246416)) (node (lf 10478164998020038606868) (lf 1646665) (lf 139104933028053) (lf 16912449571)) (node (lf 15637881001) (lf 50033618231379) (lf 3473695) (lf 14630559834)) (node (lf 92487031319405306755432466) (lf 8120901657) (lf 3424599) (lf 92487031319405306755432466)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 990912328639266970) (lf 3506535)) (node (lf 14161240211) (lf 33539064438813) (lf 1941613) (lf 827416)) (node (lf 352291) (lf 58829979623499) (lf 136904768684216) (lf 12214640694)) (node (lf 4094042157) (lf 1089988771796639890) (lf 3178801) (lf 16912449638))) (node (node (lf 5033287691) (lf 101167352135846) (lf 139103053766861) (lf 3391859)) (node (lf 118209782145171) (lf 106115288670369) (lf 129757943038128) (lf 10469818396)) (node (lf 1876141) (lf 7315628109) (lf 8658067577) (lf 136351925076026)) (node (lf 1360112928808026126) (lf 14564368533) (lf 3506491) (lf 1360112928808026126))) (node (node (lf 3154255887) (lf 66524816023593) (lf 1859683) (lf 3391869)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 68727329415253) (lf 14630469667)) (node (lf 3288670247) (lf 183623811121166) (lf 3482023) (lf 868419)) (node (lf 864788446778294416) (lf 118761685827734) (lf 3342661) (lf 864788446778294416))) (node (node (lf 7674638256168252850316) (lf 33539064422427) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 121506840682637) (lf 5973352521) (lf 9298262528114529304756) (lf 12885426222)) (node (lf 32438747504683) (lf 63228026216531) (lf 3195173) (lf 133055537627226)) (node (lf 102816619585683) (lf 136354006221012) (lf 3359067) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb923d6c39307b1 0x17c0dd47af861a 0x15c633285708f63 0x195c2cb47b38b92) (w 0x1a8a3dbc61b0f6b 0x19942e447b987ee 0x1ef606d810c8f77 0x17423dfc7810e7e)) (q (w 0x1ee43ce45d18ac6 0x1f06063828c8f73 0x100a3e1c6570ca9 0x19942c947c5861a) (w 0x195432b86128f8f 0x19562b886108c27 0x198c29e47c98222 0x199433145658aca))) (q (q (w 0x1f3629e86110f97 0x19942dd47cf88ba 0x1f462af861c8b77 0x1f2c32947d38902) (w 0x164a3eac53d0f97 0xfdc34d45938f76 0x1f6612482408faf 0x15ea1a0c3410f5d)) (q (w 0x1f6e087857b8ac6 0x1f7629e866f01b6 0xa3a3efc14f0371 0x1f860dd80c702fa) (w 0x14f23f1c2010515 0x15e42b087e58cda 0x166431e85768fcf 0x1fae057869c8fd3)))) (q (q (q (w 0x91a3f6c0a70481 0x36c08747ef828a 0x1fce0c381ba8fe3 0x1fd60948205001d) (w 0x15f42d2c6590b49 0x8c23fbc13103ea 0xa6415b47f984a6 0x1ff611185008ff7)) (q (w 0x14fc271829d0a55 0xc1418683de89c7 0x20063f4810e8fff 0x81a401c0ad0221) (w 0x6a429a4805843a 0xa0c2dd85c8900f 0x20262a082990572 0x3a405c48d0a31))) (q (q (w 0x185c30a480d8dba 0x203e31e85e88c2b 0x1a5a408c1d9058d 0x185c2f548138a92) (w 0x16c240ac59b0bd7 0x19842e5455d8aba 0x19942ff45cb8cbe 0x16f240bc6110bff)) (q (w 0x206e2b988198cc2 0x1d1a40ec5490e59 0x1b84007481f8a92 0x208637c800e8dc3) (w 0x3a36bc6d7001d 0x156c2ef46d38da6 0x14f2411c58705ae 0x157c2cc48258cd2))))) (q (q (q (q (w 0x16b633285ac904f 0x15842da48298b92 0x14ca2dac579046a 0x17da415c47308ea) (w 0x20be2ba882d8cae 0x15742ba4831879e 0x1b3e367800e9067 0x14f42cc863d0cd5)) (q (w 0x167241bc1bd106b 0x20b42f3459d8ac6 0x1c6c12987729073 0x10fc172483b8e8a) (w 0x20fe330865e907b 0x50a2b0c5610af1 0x196c2bf484182de 0x169a2dcc1310b72))) (q (q (w 0x15562c181f70aaa 0x1b763b586dd0285 0x14d2421c5d505ad 0x211e239884588ea) (w 0x1be63cb86f90285 0x156e098855b0b0d 0x85e16b82170bbe 0xa2a2c3c4ed0a39)) (q (w 0x2102424c2c1034e 0x147428f847509e2 0x11d42674841824a 0xe541ed484b88de) (w 0x213e27684ce909b 0x18442f2c6650bc9 0x214e330860090a3 0x15da42ac4ed0a31)))) (q (q (q (w 0x21661af8857901e 0x216e2a485450ea5 0x16c242ec5450e51 0x74c16245b18f6a) (w 0x216642c81108f6b 0x16642af85770221 0x166641881108abf 0x1dea2f3c6570bcd)) (q (w 0x1b1a42fc79b06fe 0x198a430c299052e 0x1eee29e82bb0f76 0x218e36182970e79) (w 0x98e3c885b904c5 0x1e722dcc6cb001d 0x11d426646cb8a8a 0x157c0de486588de))) (q (q (w 0x56e092815a8abf 0x219e39c80cd0d7d 0x15e4336c6170cd9 0x21a63f381108af3) (w 0x146a435c1f90515 0x1c42436c47108ea 0xa1a437c70307d2 0x9d2438c2a3030e)) (q (w 0xaf2439c137027a 0x195c32048758392 0x10841a1832e90ef 0x5c40ef48798836) (w 0x14b42e582b883bf 0x1c740a7877a8b97 0x18fc33085ae90f7 0x21fe0f0828a90fb)))))) (q (q (q (q (q (w 0xa32440c4730961 0x19642a54883843a 0x4c4000857d110b 0x22260c08189110f) (w 0x18fa445c4db0a1d 0x61c0df488d8cc2 0x2246128869a911f 0x164e0dd85930575)) (q (w 0x2449c1c90532 0x14aa2a5c54d0a96 0x1364263454d89ae 0x225e3308594912b) (w 0x1aa244cc2610d35 0x1c4244dc25104a6 0x170244ec73f030e 0x136429645638ac6))) (q (q (w 0x227e0a784808b83 0x14da450c4d70a65 0x95c34d48a389ae 0x20f621d883c914b) (w 0xef427e48a7882e 0x20a641482329153 0x18fa455c2210a6d 0x127c450463f912e)) (q (w 0x108c45148a18986 0x22be075841a915b 0xa12458c63d0c5d 0x61c24d48b383da) (w 0x22de330862a916b 0x9a416048b98b5e 0x22f6230849c9177 0x18b245fc49f0a71)))) (q (q (q (w 0x130c24b86410cae 0x23062b182828c83 0x8c2315c8970c55 0xf0429c4897829e) (w 0x17be32c85ee9187 0x13dc29b48c58baa 0x232612b8752918f 0xf841ed830705e9)) (q (w 0x23361c984209197 0xf82467c6570c35 0xb92468c029005a 0xd0c20d48d38776) (w 0xef418982e491ab 0x16c62d881b891af 0x9da46cc1e1048d 0x88c27f48db826e))) (q (q (w 0x1d3a46ec5190a3e 0x23863a688df88c2 0x1462450c8a1092d 0x126a471c48309ae) (w 0x209c0dd48e59162 0x9040b6815a91cf 0x3a475c24711d3 0x22142ea468f8d1e)) (q (w 0x221a2eac2d70002 0x3a442c1e303d6 0x5c413a41338266 0x2372476c2c50586) (w 0x133a477c51908ea 0x120c28d48f188be 0x208e411813091e7 0x14ca47ac3bd0a65))))) (q (q (q (q (w 0x16c411b48f789da 0x118e23784628b63 0x23e62a085490ea9 0x112e22582df0899) (w 0xa32226c201048d 0xf0426648fb8402 0x23fe1c8841b11fb 0x240628c81770a39)) (q (w 0x240e37d805f0ced 0x11622aac5550261 0x235421049058caa 0x241e057810c91ab) (w 0x15ca484c20109a9 0x206c087490b8cc2 0x14f43e5850e9037 0x1162486c4d90f97))) (q (q (w 0x214c333490f8f9a 0x244e29e840d1223 0x175248ac5410852 0xcba18dc31b0646) (w 0xc8e20d84170092 0x245e11988330221 0x246611084cb09f9 0x1322258c34d0961)) (q (w 0xca48dc49d0502 0x1802185c0210616 0x10443de86019216 0xddc2ea490b81b6) (w 0x19ac29e491d8702 0x187448fc63d0cd7 0xc8406784108c3b 0x18bc31e86029243)))) (q (q (q (w 0x248e110828a8c5f 0xda4087865508b9 0x334086492580c2 0x1fc00e8032924f) (w 0x10a4208401d8102 0x1fe40b84588067 0x15e40874817881e 0x19122bcc0710a7a)) (q (w 0x191630284c30c2e 0xd6a494c201099d 0x442495c45d10a2 0x1bf2417c3cd105e) (w 0x1f9c08642918522 0x20c6418810c925b 0x1162497c36708b9 0x199c29e493187ee))) (q (q (w 0x197c499c6610ccf 0x24d606d892c8cbf 0x19b629e866d0bf5 0x24e61768937879e) (w 0x1a4249dc437121d 0xfdc348493d815e 0x250632f8528927f 0xf3a2efc5df05ad)) (q (w 0x19a432b85f7127a 0xfac34845f78a7a 0x17ee30b85fa8caf 0x19ba334c0bb126d) (w 0x24f629e82890ac6 0x16da32ac6550219 0x8cc33785b78ba6 0xac1ed45d38a7a))))))) (q (q (q (q (q (q (w 0x764160402b87b2 0x25162a087129287 0x251e01582f507b1 0x9b428f494987c6) (w 0x17de17685f69297 0x8fc120802902b5 0x253e06d893c929b 0x14424a8c0bb0219)) (q (w 0x98434847d58faa 0x2556134823e92a7 0x255e27881fb099d 0x10322ecc5d905ad) (w 0x24cc2de407f80fe 0x902499c2870b7b 0x36c14449598a2e 0x1994308845a92b7))) (q (q (w 0xf7617383dc8ccb 0x198e29e86650cc5 0xf8c48746658852 0x14b24afc42312bb) (w 0x36c208496189ae 0x17762ee82d692c7 0x133426a82210a01 0x12040b1848a92cb)) (q (w 0x13b429a496788f6 0x10a42a0890e92d3 0xd74428845a92d7 0x18f42bb810e92db) (w 0x231416b463d8bd2 0x25be1fc8946918b 0x1082302c6170c09 0x2ec119497181da)))) (q (q (q (w 0x254e4a986fe92e7 0x186a2dec5bd0509 0x247c2f445e78bce 0x186e21186628bd3) (w 0x244629e8911081d 0xd6a0bbc1770581 0x184087491f85da 0x1fbe05387ee92eb)) (q (w 0x118a4bbc26b0a39 0x4a410544638256 0x13f623a84fc8417 0x82227fc47509fd) (w 0x49c0c942098252 0x13ee23a84fa8327 0x1ff2103c129040d 0x11d428047fd88ea))) (q (q (w 0x65609381948a03 0x2012248c4710921 0x11d446b48058252 0x22a623a88a891af) (w 0x122248cc4751231 0x11b4274448988d2 0x25e62a4845c89d3 0x63a194c2cd0651)) (q (w 0x11a4245418f823e 0x13ae23684ea8917 0x7da273c46d09cd 0x4840fa41f78242) (w 0x7ce09081f283eb 0x129a0aac11d02a9 0x11ac25244a788d6 0xe2e167838a894b))))) (q (q (q (q (w 0xe221c3c2cf070d 0x47c0c64389859e 0x56608e8158831b 0x1fda0abc11d02ad) (w 0x1bcc13147f78242 0x222608f888884c7 0x247218dc2cd0635 0x155c000491d859e)) (q (w 0x15662ac80008aaf 0x22a7c54f0001 0x154c00045518aa2 0x154e2be81308003) (w 0x4c22bec57f0261 0x160c098457f8b02 0x4c62c281308b03 0xb5a2c1c5d705ad))) (q (q (w 0x19bc29e42d78bb6 0x15b6330856c8a7b 0x159a2b7c6170add 0x19642c445678cb2) (w 0x162632c858e8b0b 0x15f22a7c65b0a9d 0x196c2c1457d8cb6 0x154632885508b07)) (q (w 0x17622bfc6510afd 0x18ec000458f8ca2 0x160631d85808003 0x17ca16bc63b05ad) (w 0x183c2ab45d78c1e 0x176630785dc8aaf 0x15622d5c5c70b55 0x49400745598b8e)))) (q (q (q (w 0x4d609a800e824b 0x3a095c12b001d 0x49c007411b8236 0x4a6094800e824f) (w 0x3a2e3c6d9001d 0x1ba400745db8dca 0x17ce378800e8bbb 0x3a307c6af001d)) (q (w 0x1bb400746178dea 0x3e339800e8c77 0x50a003c0070285 0x340a1400b8016) (w 0x50e1dc8918801b 0x1992328c5430ff5 0x4241b046598a82 0x20b4407841307a2))) (q (q (w 0x199c412866b10a6 0x1986190891e8cb7 0x133a337c23b1009 0x1c09446738142) (w 0x19cc1ce46af8016 0xc842094673899a 0x1b9614b82b88db3 0x208a374c3211225)) (q (w 0xb02376c485090e 0x11c0c946f18a2a 0x1404d88ea8deb 0x244e04f828c8ff7) (w 0x16a248cc5650b91 0x184088491f8aae 0x23f61db88fc92f7 0x25f626783b909a9)))))) (q (q (q (q (q (w 0x24824bfc63d06c1 0x104a4c0c7e50c0a 0x2d42ac49838c02 0x156a4c2c1110172) (w 0x246415e49878556 0x262e04d839c9313 0xa1a4c6c1670ab5 0x15642fa481b9036)) (q (w 0x3400385b8931f 0x12bc37a49918016 0x12be29c828d0516 0x1f2a31ec63d06b9) (w 0x784478499384ae 0x265612482c091e3 0x241a4cbc16b047d 0xc6a4ccc691018e))) (q (q (w 0x197c296499b870a 0x9bc1388990933b 0x246415c499f8e12 0x130c24985289343) (w 0xd82249c83f081a 0x1e416249a3901e 0x29c49640798206 0x269e05383de934b)) (q (w 0x18a24d4c5d90c4d 0x223426149ab8ab2 0x12942ec8636935b 0x189424449af834a) (w 0x22c42fc49b18afa 0xbb423083cb092e 0x16e22fcc37f0642 0x26ce1ed802b012e)))) (q (q (q (w 0x26d620b841b0092 0x13dc29949b7871a 0xdd418c84169373 0x26f61ba83da9377) (w 0x14b412484d70a39 0x270614c87ba937f 0xa323fdc0a10ff5 0x10324e1c0c703c2)) (q (w 0x24c05246458c8a 0xf824e2c1070206 0x108c29b49c7804e 0x272e21185389393) (w 0x67425349cd8952 0x12a429c49cf892e 0x2646384899093a3 0xe224e9c4f30a6d))) (q (q (w 0x1b42ea49d5918a 0x142c0b4848893af 0x118424b49d98f96 0x276e24f870d0642) (w 0x2776221844505c9 0x18e24efc2df0805 0xeec47a49e18ab6 0x278e0ea899091eb)) (q (w 0x2796173837507b1 0xf7c1ec809b0741 0x129631a84a493cf 0x1c424f4c06d0ab1) (w 0x27b648789eb927e 0x1c4c29c89db0e15 0x10a42118667116e 0xaf437f49db93da))))) (q (q (q (q (w 0xd824f7c1c103ba 0xbbe17783cf0026 0x27c6288821909d1 0x27ce279838f0999) (w 0x1f2a4f8c9f10a15 0x27de38989f59146 0xb2608a81dd0591 0x19d44fb824912a6)) (q (w 0x27c423b835b06d2 0xb9417b82d70c96 0x118c190849713e6 0x1c2424f84a90e1a) (w 0x108c38787010e0e 0x10ac3588425084e 0x20943e184290e26 0x1f942f58667116e))) (q (q (w 0x108c38885390e16 0x276c4f684290e26 0x126c386495393d6 0x247401e8539093e) (w 0xbbc1ad836106ce 0x22dc2f583cb080e 0x209433387e5105a 0x254c381870b05da)) (q (w 0x109c21186c90e0e 0x27ac4f684290e26 0x254e27a84ce880f 0x276e19c833506b5) (w 0xd6c01f80130ab1 0x17dc38149eb86be 0x97c09845f790de 0xaec15e820d0552)))) (q (q (q (w 0x7740ed86ff1322 0xaa636487070382 0xf2c1e7808b0715 0x17de2fb870a90df) (w 0x22c1c589eb0be9 0xcba4f6c3cb079e 0xd9c2ec49f7868a 0x20943e189d893f3)) (q (w 0x21ba4ecc5830c4a 0x75415448c5918a 0x27ee11581f28553 0x182e2c7860b0871) (w 0xe1a4fec3750999 0x27fe26284c30122 0xaac29581a30575 0x1bfa500c25b0262))) (q (q (w 0xda433a8a010592 0x10dc35886c90e0e 0xfc1944a018492 0x11dc230835f06b6) (w 0x17842f78a0113fe 0x12142c785d91086 0x243426c850b090e 0x14f42e887010e0e)) (q (w 0x20fc41287c310ee 0x10cc3f285eb0cce 0x2a43484477885e 0x43c08680670ab2) (w 0x1c0438383670bbe 0x4421784330d92 0x12407185b908ba 0xe4c20b841b018e)))))))) (q (q (q (q (q (q (q (w 0x16e621b86b10846 0x1c1c1b3847713b1 0x136421784330e02 0x1c442dc870f08ba) (w 0x17dc1e284070e0a 0x1f9430a853d0af6 0x11741aa810e88ef 0x125c18c841d018e)) (q (w 0x127c386870b08c2 0x14f42bd84230a72 0x1f9430a8667116e 0x101c38284770e26) (w 0x12a415484be8d63 0x19344f884830646 0x1c04383860b0bb2 0xaa638987050846))) (q (q (w 0xe8c19182d90805 0xd941b486750552 0x26cc388836306ce 0x108c20d84170092) (w 0x1174382870f0726 0x1f0c30a84770d62 0x14f441287e50ba2 0x100a154c4070bee)) (q (w 0xb9c1ef4407860e 0x1c4449f82a888ef 0x17de1c989b48553 0x1c4449f82a9121d) (w 0x1ac6074828c8553 0x175249fc43708b1 0xb644ef49b380ce 0x27660f08232936b)))) (q (q (q (w 0x277e20e809f073d 0x14b2500c2ed0795 0x2844894a038a12 0xb6c18289e69227) (w 0x281e05389bc940b 0x1072504c3190839 0xe7c004809f065e 0x80411f4a0b8646)) (q (w 0x283e13582c0941b 0x2282291c523092d 0x106c20e83750632 0x91410e820a9143) (w 0xf8c28e4a11848e 0x284e15c890f0492 0x14c412489ef097d 0x19d424685190a3e))) (q (q (w 0x243c1b1836907c6 0x1854154842308b6 0x27be29e85d10fca 0x28561c180b507a1) (w 0xde41b383651365 0x28541e5835b06c2 0xb924d9c2ed05de 0x115250bc3fb07f2)) (q (w 0x275a50cc42f07ca 0x26cc1b083e500ce 0xd941b382ed142a 0xeec1a487ae9367) (w 0xb6c24688dc8f5f 0x277e4ef841693af 0xae24f7c9ef1079 0xa6415d4a1b8532))))) (q (q (q (q (w 0xb7c1dc8322943b 0xee638488dd0a32 0x24b404680670a95 0x137c4218a1f90d2) (w 0x29c26184c90662 0x26dc1ef837505ca 0xbc4174870307b2 0x120c23d82e705da)) (q (w 0x1c1c38489d70772 0x1c4c15486c90e02 0x209443b88cf08c2 0xee6386870f0e16) (w 0xbb41a9852313fd 0x189c2f7852392ce 0xd9421785d91086 0x118422e890f06ce))) (q (q (w 0x21dc46785650c22 0xf8c33388b7104a 0x1c1c389870b0772 0x1c3c15485030e02) (w 0xd6a1dcc70d0e0a 0xbb42fd85eb1366 0xc644cc841e9367 0x135c26183751366)) (q (w 0xbb423d84830a32 0x158436487010e0e 0x130c471847a883f 0xf6c1ef837505ce) (w 0x2284063892d014e 0x1f94154841f0e06 0x22dc4128877119e 0xee438584610cce)))) (q (q (q (w 0x107e38787050e1a 0x238e27c82670a35 0x640aa85570b19 0x19a41e7832502c6) (w 0x26cc23d8481142a 0x1b24380870705da 0x177a0aac5fb08c2 0x130c1b38559074e)) (q (w 0x243c05580a900ce 0x24b408784d708ba 0x1b2438087070a66 0x1f942b085650c22) (w 0x31c254882510ee 0x285c45083310d22 0x21dc45b81550e06 0x1f944128667119e))) (q (q (w 0x107c1f1870b08c2 0x1c3c15487090772 0x259a0b1c70d0e0a 0xf9c1f285d90c4e) (w 0xbb44d98155063a 0x118436487010e0e 0xf7c0538a1e82ab 0x11ec42182e705e2)) (q (w 0x137c241833106ce 0x132446e82e508b6 0x251c1ba83b70986 0x21dc0aa870313ae) (w 0x1f944128611119e 0x1c2438584610aca 0x140c36487010e0e 0x108c386870f0552)))))) (q (q (q (q (q (w 0x27bc211895d0e26 0x556382870902c6 0x8220b1c4f90a6d 0xee6145828f013a) (w 0x107e41288770985 0xa3226fc2670a39 0x12842ea466983f2 0x125c17882e90082)) (q (w 0x1c2c230847b093a 0x181446788b70066 0x2094333837b070a 0x1c0438386e90fca) (w 0x1c34190870f0d92 0x266624181550852 0x1c0c46e82db128d 0x1c24374837506fe))) (q (q (w 0x10a4386870f0552 0x2376389899902aa 0x266624b849f1395 0x155c2c880db0319) (w 0x1ba420883850082 0x125c178819d1332 0x1c2c230847b093a 0x199c30288cf116e)) (q (w 0x1b2438087e5104a 0x55438683210e1e 0x26624d9c48311ba 0x199c45b870b08c2) (w 0x55438683210e1e 0xa0414848dd91ba 0x146426b84c503c2 0x104424e80c702fa)))) (q (q (q (w 0x199c3028877116e 0x1c2c23087e5104a 0x1c3c15489b311ba 0xa060aa870d0642) (w 0x25aa148c37b1335 0x55414088dd87c6 0x26ce053810c9337 0xa024dbc37f1401)) (q (w 0x266c389899912ba 0x22dc386832108c2 0x1c3c0aa870b0cce 0xa0633689b682ab) (w 0x133a336c8771049 0x13c426f495992b2 0x26661cc84d489bf 0x1f024cdc1d5097d))) (q (q (w 0x17fc37e84110402 0x11642e586110532 0x9ac34886ff07d6 0x146428f84d70492) (w 0x172e21482a902aa 0x17fe1a68345082d 0x285a348c43f11ed 0x251a2ffc3930bfe)) (q (w 0x243a37ec3d90612 0x1f9430885610b72 0x237438283e30aca 0x7f426845b982aa) (w 0x28644f647c189e2 0x243c21788c49397 0xbb44e5836706ca 0x18442f585fb0e16))))) (q (q (q (q (w 0x16e438185650fca 0x1c04383871311ba 0xf8c0aa84c10d92 0x285c2ff86908b73) (w 0x13b44e4895c8bff 0x16e615481550b72 0x1a4623189fd0dd1 0x174c37d48dd8e1a)) (q (w 0x23740aa495d8476 0x19924e5c7130852 0xe9404789d506ce 0x1c3419086e90066) (w 0x13bc24682e50662 0x1c0438387091396 0x10a415481550982 0x1c4c4b587e50c0a))) (q (q (w 0xe9417d89d489df 0x278a332c45506b6 0xda425f867502e2 0xcc047866506c6) (w 0x1c3419086e90942 0x135c2788529093e 0x181427785190a3e 0x1f94308865d0bd6)) (q (w 0x130438087070aca 0x10a42dc82a902aa 0x542ea44ef8e26 0xe041b383650076) (w 0x1984019836106ee 0x17ac21483210dd2 0xdde17687e50c0a 0x233c176847f0e1a)))) (q (q (q (w 0x1c1c24188250e16 0x8c2330c6c90e02 0x118c1bb84d503c2 0x172c12486fb0e16) (w 0xc8437483750a3e 0x1c1c412855d0e1a 0xaa40aa86c90e02 0x13bc33084290b72)) (q (w 0xe4c37e43778e26 0x13540f0895c89df 0x13bc28f824908c6 0xaa41c983db014e) (w 0x5541bb87050b72 0x184432b845889df 0x13be27787030aca 0x1b24380865713d9))) (q (q (w 0xbb4389842f0982 0x108c2fb87030e16 0x1f942f585fb09de 0x5542dc83770e0a) (w 0xd9c22888c48b97 0x1c1c38582ed0b96 0x1f942fd84c10e02 0x1c0c3898433085e)) (q (w 0x1c1427784230bee 0xdde2dc815506ee 0x2372277c4ab0a69 0xaa41bb815509da) (w 0xb9425488f68b97 0xe461c8883d0bef 0x13341c885cb0e09 0x1464384848d08c6))))))) (q (q (q (q (q (q (w 0x5542dc837709da 0xddc27689c90552 0x25320aac2a902aa 0xc06142a98402) (w 0x16e6063810e86ef 0x7360e6857d0b41 0x130c264821309d5 0x172e27b82e48b43)) (q (w 0x195e41e89b905c9 0x198608780cb1309 0x116229dc1430a75 0xb6c22446138c26) (w 0x121c0a5847c8ccb 0x1b2605d81108ceb 0x139a37dc20f0fed 0x234a383c5d90c9a))) (q (q (w 0xeb438343438686 0x231629785290436 0x44a46ec0bb0f79 0x169c0f941138c02) (w 0x26e60c5849c92bb 0xf324e5c3b50741 0xdfc1e549e386fe 0x2bc1bf882e93db)) (q (w 0x7cc2d585de905f 0x14724fec21313df 0xd3429a4a1989f2 0x1c24188851305ca) (w 0x12a42e54a1f8776 0x1c2424685390a6e 0x28864cf82c08b97 0xd2429a83c105c9)))) (q (q (q (w 0x1c2418784bd0b96 0x12f627c8534861f 0x14d2510c4ab1441 0x1bc625984b90de2) (w 0x267c4c884f90a35 0x2884511c1d303b2 0x14cc3d785189443 0x1c243d785388a67)) (q (w 0x1c0a512c5410e26 0x1914172837f140a 0x289429c84230692 0x13b427b870f08c2) (w 0x288425f853309ae 0x1c3419086f11446 0x1bfc38887130e16 0x1c242a485450a82))) (q (q (w 0x2b448b45338e0a 0x1c3629885188e17 0x552512c4f50a69 0x288425f45338a66) (w 0x172e2e58a219446 0x1bfc2e58a1f1441 0x1c4c2a287110a92 0xed419145cb8a82)) (q (w 0x14e425482e5143f 0x1c4c2e5830d0f5e 0x14cc0aa87090a82 0x1c4c3788a208b97) (w 0x15142a086ff0e22 0x2162378c1550a92 0x552389c0af05da 0x9c428f4859928a))))) (q (q (q (q (w 0x12ac4cf851e928b 0xb124cfc30f0a72 0x11041878a23022e 0x1bfc4cf883d06e2) (w 0x1c2442c85cb0a92 0xc3e0aa86f10a66 0x55418785450e21 0xc3e030871282ab)) (q (w 0x13fa299c1c10581 0x1bc628d84ff877a 0x49237fc0d1081d 0x1a4a389c0290136) (w 0x85a42cc72907ee 0x5940d0833d075e 0x1ca20d0c0f901ee 0xfdc487421784c2))) (q (q (w 0x34c06b8558875f 0x96c15382b8933f 0xae410c852c9443 0x71c2a94a27854e) (w 0x3642ab4a298386 0xcec2534a2b81aa 0xa4c12c82b8945b 0x70c0e38130945f)) (q (w 0x3400586ce9463 0xda433b4a338e42 0x28de074828e946b 0x1332519c0071465) (w 0x1a4a51cc3bd076a 0x2bc2cc4a3b815e 0x262e1da898a8b33 0xffe1ff82db0801)))) (q (q (q (w 0xb12200c7211465 0x8141464a3383a2 0x28fe0708100947b 0x28fa520c5490fc9) (w 0x24c08340a38146 0xc5400e40938206 0x266200ec08102f2 0x133a040c6cf0fea)) (q (w 0x1caa081c1fd09e2 0x344438417992d6 0x1b3e067810e862b 0x106a01ac1750069) (w 0x5140de4999907a 0x290e24f8498947f 0x8d251fc59d147d 0x135c12484c310fa))) (q (q (w 0xf7a43ec5190a3e 0x106a389c3d90e26 0x16740dd4a458776 0x235452282e4948f) (w 0x29161f083db060e 0x13542668221040d 0x292e251852a9493 0x1352526c3951195)) (q (w 0x88426a4a4f8726 0x221a528c393099a 0x81c26a4a538336 0x90252ac39314a2) (w 0x56c09c816d0416 0x524443416d9422 0xd342244a5782a2 0x130a52cc5370a6a)))))) (q (q (q (q (q (w 0x21b43c94a5b88c2 0x297e44684c694bb 0x6e2530c5af03da 0x7b41184a638b3a) (w 0x299e110853494cb 0x29a61688467110d 0xf7a535c1d30581 0x132536c3110612)) (q (w 0x1072026c1a9035a 0xe7e4b8839f076e 0xa0a4b8c8bf0935 0x1262537c1e3053a) (w 0x2362538c18708c2 0x11843be48d9828a 0x29d623084c494e7 0xd7a53bc4ed1251))) (q (q (w 0x20d40df4a7985da 0x29ee0388868906b 0x53c41b4a7d815a 0x172e44b85ca94ff) (w 0x14f244bc0bb122d 0x2a0614c88c19182 0x1e3c00580070be5 0x2c00386d29507)) (q (w 0x13f2542c00d0e6e 0x2a1e29c85350782 0x1c005800d0dad 0x25f43fe4a898e96) (w 0x184c2874a8b899e 0x1d3417687448c27 0x2a3e1db839c951b 0x64a461c8c309f9)))) (q (q (q (w 0x8741454807900e 0x13ee46184fa9523 0x1b1e214842b0d8d 0x230e36283f70d15) (w 0x2a4e3c083f70d39 0x133254aca6d0921 0xd7254bc3db0a2e 0xc841ad4a998bca)) (q (w 0x2a76190835c9537 0xd8254fc3971195 0x268c3014aa185ce 0x1a4d1c40d05ce) (w 0xd2551c26f04e2 0x10dc3c140358626 0x1e7a189c6c70d76 0x136426e86f70dda))) (q (q (w 0xeec29b46c788d2 0x2a9e2308722954b 0xb1a554c1a7051d 0x27c2684aab84e2) (w 0x10545474aad947a 0xf6c01580c2951f 0x2ac641e8448955f 0x2ace1e089dd0692)) (q (w 0x27ea55ac2ed12cd 0x14e24fdc20f0112 0x3ba559c5351566 0x124425f40ef8092) (w 0x2ade2a4890e8923 0xc842084ab987d6 0x2af61b882e49577 0x11ea55fc0e90835))))) (q (q (q (q (w 0x1417a45e78bce 0x1262560c3a113ce 0x20540de4ac3830e 0x15042a287aa902b) (w 0x15241288988958b 0x11843e9866a958f 0x2b261f686948fa7 0x9ac28f4acb8e7e)) (q (w 0x2b3e1f48a5c959b 0x2b461f483eb0d51 0x88426580a10415 0x2b443eb877295a7) (w 0x2b46110823e8faf 0x82a56ac3eb0d4d 0x2b5e122823f0132 0x2a8c005800d0c75))) (q (q (w 0x2a8e138826f0f16 0x2b661ec83090a3d 0x2b6e0e881d70801 0x156251dca3b0e35) (w 0x262a56ec5df00ca 0x11cc258498b87aa 0x28762a18a1c8963 0x1702357c00d0d5d)) (q (w 0xc3450245c18a7e 0x275e16e89d6940b 0x29a2510c53f1441 0x152415c4a698246) (w 0x2b661fd8ad895bf 0x27524b2c86512c9 0x11b438349d5859e 0x243629f890c8e0f)))) (q (q (q (w 0x295a513c543144d 0x11a43764a57823a 0x1b1e26d86c68ddb 0x1ce039800300e9) (w 0x1e203ac2051559 0x150c4e04079822a 0x2a062a18a809383 0xb02556c2970f75)) (q (w 0x1cdc5424ae18446 0x25f428084ce950b 0x8e01189c695c7 0x1c544e3c0ad0d29) (w 0x2b9e230847c95cb 0x1a22574c2650581 0xbb423f4aeb86d2 0x9a4132899095db))) (q (q (w 0x82c002815a95df 0x2bce17a83de95e3 0x90248ec2eb1239 0x185a57ac51b0442) (w 0x1e4c003800b001a 0x1dc426c877495ef 0x2bee190849c95f3 0x283a57ec0fb022d)) (q (w 0x1bd41464aff83a6 0x21ae09e886b0deb 0x2a2a45dc1d91175 0x18bc24e4b018402) (w 0x2c0e25585388c5f 0x2c16100846315c5 0x13ba583c37f0985 0x1e5a27dc4ab09f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e5e3c9878f09b2 0x1c005800d0255 0x7e43574b0988de 0x17162c085c49617) (w 0x1332586c4d90e51 0xe4c0154b0f8726 0x32c06485589623 0x2c4e05585588193)) (q (w 0x90258ac0e90839 0xa61008a0d0052 0xf6c1f0830711a5 0x234e20a839c860f) (w 0x170258bc3d51211 0x2b322e0c53f0cbe 0x2c66247865f8de2 0x13fe28d84ff0a3d))) (q (q (w 0xd8258dc1ed0465 0x233258ec7e50bd6 0x147258fc0470096 0x34347427384e6) (w 0x1a8400386a10016 0x2c003863a9643 0x49a591c78b001a 0x1aea592c00d000e)) (q (w 0x43c3f88b27819a 0x131431f81b89653 0x18642ce87f28c7f 0xda414584570da6) (w 0x2c8c093800f00c6 0x1abc006800b000e 0x147c21184f907c6 0x14e452e851b1446)))) (q (q (q (w 0x7740e984b9096e 0x140c4a182c10382 0x131443b8574801f 0x2cae276851a9447) (w 0x2c9a22bc85108ad 0x22e4118485181b6 0x242a45cc14f1586 0x12ac4c84b278642)) (q (w 0x2cb6007827104de 0x22e60f684611171 0x177445c828b1509 0x213c2f98127165a) (w 0x1abc00680071646 0x12ac2008b090016 0x9bc1248473093e 0x11ce007827104d6))) (q (q (w 0x122c19b83a91351 0x132426282fd02ce 0x6e423e8481093a 0x209c23081871172) (w 0x22342d988b10fa2 0x53c0f682310b5e 0xa2c5428aa31173 0x171c2ee884f1506)) (q (w 0x140c09481270bb6 0x2c2413584010492 0x26a6007826f04e2 0x9bc4d48845000d) (w 0x26a6239800f04e2 0x11cc4d488450015 0x26a6007826f04e2 0x11cc4d488450019))))) (q (q (q (q (w 0x2644007827104de 0x2116007827104de 0x1c6a4c8c51509dd 0x20ba4d4c69b0e16) (w 0x1c74417c69307d6 0x225c3934aa3912e 0x28140f089a91546 0x3ec1b9828d00e2)) (q (w 0x9ac1248449022a 0x1ed427b815512d2 0x14d428a84bf0692 0x11cc42281d3001e) (w 0x45c1b8883c9353 0x145425f87b5027e 0x74c239800f0a6a 0x26a64d48441108a))) (q (q (w 0x131c23081ed0e75 0x18c0df487d90fa 0x1e8439e8685030e 0x16bc413888d10fa) (w 0x16be0a782350b66 0x1ce43cd8a611635 0x20bc38d45af8b5e 0x8d2417c7270e3a)) (q (w 0x157439a873914ae 0x7b40f781e5059e 0x44448b85af0aea 0x2ec056869a8b5f) (w 0x1cf4593877e90fb 0x20bc43e85af0f42 0x279c0d78195006e 0x1c4182844101fe)))) (q (q (q (w 0x25a40cb8373022e 0x2ac207fc3490846 0xb1407f811506e2 0x145c27b84bf0692) (w 0x92429a84d70a2a 0x74c09f800f04d6 0x26a40aa8473108a 0xeba007c4730a72)) (q (w 0xebe34a80ff8a8a 0x15a239c0ff0d4d 0x1160838101008a 0x1cc202bc5450f9d) (w 0x28ea2d7c695015e 0x2b4351482f90fa 0x1fc243ec14f108b 0x17724d4c1bb0fd2))) (q (q (w 0x1e1c005800d000e 0x29860068a829477 0x126a541c14f0abd 0x14f2551c49f0632) (w 0x53c3ce4a6394c6 0xe4c5224ab18e52 0xc2418887ac948b 0xc1418687ac9613)) (q (w 0x2c241a186fc9637 0xd0e1c9841b119a 0xbb4466c07106c1 0x11f426b88f0964f) (w 0x1574467850d0ff2 0x7f44a948f18f86 0x2cbe12882b8965b 0x2cc647c84f910b5)))))) (q (q (q (q (q (w 0x442599c0710abd 0x2cde0538b3580e2 0x155a59cc071021d 0x16ac3274b3b80ca) (w 0x139e10981f509ce 0x1d9c35c84410a6d 0x11c428c4b3d8eea 0x53c3cc4b3f88ea)) (q (w 0x2d060de87f30e4a 0x1f8a5a1c2531311 0x2641ed4b458322 0x236e09e88da968f) (w 0x36c5a4c05f021d 0x2d3621785d89697 0x261a5a7c26115bd 0x2d3c34d4987854e))) (q (q (w 0x14425a8c53d0ba2 0x10bc2ef4b538fae 0xfcc4974b558866 0x2d362198b4c925f) (w 0x1f2a44cc8990579 0x3844064b578fae 0x2d6604789d4901b 0x1f25adc8b10931)) (q (w 0xe941c4430b8616 0x2d7e06b854a96bb 0x11ea252c57f0949 0x25f41ce4b6186a6) (w 0xda4331439d89aa 0x2d9605b854a96c7 0x21400982ff0ba9 0x14b419e80390766)))) (q (q (q (w 0x43c086845908b6 0x185432e80f901ee 0x16fc2dd856f0ac2 0xa8c0668437050a) (w 0x9f42e940398a82 0x3de21586fe810b 0x14da07cc3a909d5 0x7b42de433d89da)) (q (w 0x15be0e089888767 0x268237fc0b70221 0x2d9e14c85430492 0x284a2a6c49f0a99) (w 0x122a509c53d0ba2 0x2da623e848105fa 0x1a6a00ec01d097d 0x1c0c38d80711006))) (q (q (w 0x1dd42a087e50ac2 0x6fc084823696d7 0x2d7e0698b5e96db 0x5340a38b6f8aa6) (w 0xa0c5378b6d0542 0x158c2db859d127a 0x2cc5b24a6f8a7a 0x11561f9845496cb)) (q (w 0xb0a452c8a50469 0x61c4604b7184de 0x2dce2a489a09183 0x13225bac71b1122) (w 0x1d1207cc4c501f2 0x1944424b7596ea 0x6fc0dc8013038e 0x16dc3fc823504f6))))) (q (q (q (q (w 0x15240a7853d0b3a 0xcdc2534b77852a 0x1db25bcc49d0932 0x2dd43b9883b16ee) (w 0x1cc438d87030e8a 0x2dde3ab87690db6 0x110c22084630ce5 0x205a5bdc4ed067a)) (q (w 0x13ac59e83ad0762 0x155c04584c709ae 0x193c0c2827f0026 0x4c42ad81b9037a) (w 0x299411b824f056a 0x16dc5bd877103da 0x199c29e888d0b3a 0x1b6c3b48757029e))) (q (q (w 0xa4c14a85490a42 0x61628182970d72 0x1db2275c441117d 0x1d145ba8b77030a) (w 0x2dac381871b0e62 0x6fc08488a4830b 0x16dc3b78187050e 0x199c29e88190b3a)) (q (w 0x1cc42a2876d029e 0x22963b987030e36 0x14da299c5330379 0x3c4524b3d907a) (w 0x2cea452c18516d6 0x5fc0dc4b3b80d6 0x15145a9417f833e 0x1740e74b538ee6)))) (q (q (q (w 0x121c2bf88850b46 0x1d5c11a801316a6 0x53c15986db0ed2 0x7044ca81e30ee6) (w 0x1f0c13d81bf0372 0x6fa02ec14f02fe 0x1dbc0c3893d0212 0x16742db805d046e)) (q (w 0x1dcc2a2853d104a 0x284103405d829e 0x1cc4007805c82ff 0x1c6c452818516d6) (w 0x129a02ec76d0e06 0x16dc29e41858c72 0x19b633684c483c7 0x6ea442c071037d))) (q (q (w 0x15245a848a58fd2 0x1dd43b987310532 0x2d465a68a30932b 0x2d4e133826d0db9) (w 0x1fdc52b81c70371 0xa1c10780d701a6 0xa643e385bb0506 0x24427345bb830e)) (q (w 0xa14207852d0752 0x15cc40c8853107e 0x139e21480db0fe2 0x6fa55ec36f1579) (w 0x15c43e381110fde 0xae440485c903c2 0x12fa3f7c2990a92 0x14722a6c51b0a9a))))))) (q (q (q (q (q (q (w 0xb9446a8ad307fa 0x1534247848d129a 0x23fc55e805d0ed6 0x197440d876b018e) (w 0x1db43f782490b76 0x7040e1867d08c6 0x1dbc0c385931126 0x139c3b387690eae)) (q (w 0x140c260870300e2 0x15243ba8299132a 0xff6398805d044e 0x1b72273c1870505) (w 0x1bea2a6c1db03aa 0x16ee1438283011a 0x1bee2a489611425 0xca4174836706b5))) (q (q (w 0x189a1adc5e30bbe 0x11f45b482fd169a 0x1eea2f1c4610fa6 0x197437d47ef8a92) (w 0x1bee14c85490aca 0x12742f1804314ad 0x70c45b88cf050e 0x7c40f38563038e)) (q (w 0x14f44e08667104a 0x118437d81871182 0x1da43ab876d0ede 0x1dc428182990a92) (w 0x26543ba87310e06 0x14d20f8c74507fa 0xc444ee42238446 0xff62c38b2b067a)))) (q (q (q (w 0x254a2f1c06306b9 0x16ec15c46fb83f6 0x14441d684e89037 0x278425344e98a1a) (w 0xff42778b529127 0x224a1fec76b09da 0x12740dc83370292 0x19ac45b88271586)) (q (w 0xff43b884610cce 0xa5414b82930d72 0x17436d87690f76 0x254e39881870a42) (w 0x156c0c2c3370309 0x79c4b0cac3093a 0x118433388c1116e 0x22dc24e49958ee2))) (q (q (w 0x284e23089e18cce 0x284c2ad81851585 0x22dc40d81e708c2 0x71c0e185c91032) (w 0x23043dd85650cce 0x89c36d87690eda 0x1cc40c3854900ba 0x645af41858e06)) (q (w 0x1c40df810f10d2 0x19ac41387e50ac2 0xec419c86ec9037 0x2d5c48780570a22) (w 0x194c44c82b50fae 0x1d5c3b685650b92 0xa543b985490db6 0x14840c287310526))))) (q (q (q (q (w 0x18a45b441858ede 0x2b0a5b5c55b1133 0xc8445b876709d6 0x1dc42308a130cce) (w 0x1cc40c3805d07fa 0x12cc5a98b2a87fb 0x2654276896909de 0x70c1fe86b9052e)) (q (w 0x1da43b68953038e 0x61c290805d0db6 0x614381876f0e62 0x6160f887450a92) (w 0x28c20f8c0710fe1 0x1f9c0f843fd9676 0x1f9e19088b489d7 0x91245ac4f915ad))) (q (q (w 0x254e0888145014e 0x15ec0f84995837e 0x10a44828b4a96a7 0x94c35949058a82) (w 0x7de48f81f696eb 0x37e2a8856b01bd 0x15ae08887e9037d 0x7da3f4c48f0801)) (q (w 0x14f20fbc121011a 0x72c15e491f948e 0x171415741cb849e 0x227a2e2c211055f) (w 0x1b406f4a4785da 0x29ec0aa4b7780ce 0x17ac1e4835e96f7 0x2df63f287cf10d2)))) (q (q (q (w 0x11725bfc0fb0519 0x10a44ce4b8186d2 0x16cc4138884933b 0x226c10b86928b67) (w 0x226c4648696842f 0x23260578b34910b 0x2c925c1c7e50ac2 0xf1c2074b258016)) (q (w 0x1ac56e4b858c0a 0x1b3c1c283a50666 0xbfc2bd840f0822 0x198c29e890f10a6) (w 0x2b76067842b0cce 0x1aba5c3c05f0d0d 0x2b725c4c1d503b6 0x1b043c4875f0dd6))) (q (q (w 0x2e144964b8b8f42 0xf325c2c90f0fca 0x243c49685fb0812 0x21943c744098fca) (w 0x1bd637a828a971b 0x19da530c78f14c1 0xae40e4868704a6 0x22b44874b8f8576)) (q (w 0x27da5c8c7cb115b 0x49411f49f78096 0x2e56003800b1727 0xca5cbc0630cf5) (w 0x10a433f4b998642 0x17645184b9b8d12 0x10d421885de973b 0x1d64374875e973f)))))) (q (q (q (q (q (w 0xa942ad4ba1859e 0x2e962a487449747 0x170251fca3f0489 0x36c5c24ba7855a) (w 0x53c40a8a78970b 0x14f40538a3e902b 0x1fb44934a3f90d2 0x7842de47ed83c2)) (q (w 0x2eae17c886e9753 0x1fc25d6c1871265 0x270449985610366 0x2ebe06d82990fca) (w 0x247a5d8c5611481 0x247e5d8810f04fe 0x2ec623684690a15 0x2ece0a282490489))) (q (q (w 0xaf25dac27f0375 0x1c725d9c1bd1766 0x26ba5dbc7670176 0x26be294852d0676) (w 0x198c42983330821 0x25325dcc4270cce 0x3944064bbb9616 0xc00280f0901b)) (q (w 0x2efe585828c977b 0x1aba5e0c98716a9 0x140794bc38442 0x36c38a40f38006) (w 0x2e563578b94978b 0x14da5c9c1291725 0x22743d14bc39786 0x247e2a4891e913b)))) (q (q (q (w 0x28a25e3c5690179 0x9fc40d4bc996ca 0x247c2b08a29021e 0xa4c03885491482) (w 0x28ac05a892c84ff 0x2eba40dc06b1676 0xd9c22a491f8a86 0x1044148840e88ab)) (q (w 0x29060a78aec8523 0x1b125d7c2ed0901 0x110429c4b7596ea 0x2f3631a84a69797) (w 0x2f3e1f383670f9d 0x208a556c5491559 0x208e3bb86df0eb2 0x2f4621384250bbd))) (q (q (w 0x2f4e3d284290ef9 0x146a5eac1e1046d 0x2f5414544f189e2 0x2f5e1bc85d497ab) (w 0xc9418e836702a2 0x29e450a87d30796 0x203c17683e9164e 0xc76412882d0cd6)) (q (w 0x1cb44a7c187129d 0xf3a5ecc1e10402 0x27c248ec3cd123a 0x109432685df090a) (w 0x25ac487881b0ab2 0x1ac032891d016a 0x20b42b2865307d2 0x109c487464d904a))))) (q (q (q (q (w 0x256a326c3e90c9a 0x10ac490481b830e 0x61c3178962923b 0x36419384128c5f) (w 0x24860d38b24864f 0x247639d891d0d69 0x43a4adc14f15cd 0x3c3d149f1819a)) (q (w 0xfa43e54bdb8f4a 0x1ccc0388b2897bb 0x1b1418a87809653 0xc5639f87a30f56) (w 0x1d025efc6cf1651 0x345ca4be18fe2 0x2f7e5ef86b4972b 0x2f8e34e81f10d29))) (q (q (w 0x10261f580af0811 0x1b825f2c05f147d 0x2e006800b000e 0x1abc006cb250515) (w 0x28ce08a8a3297cf 0x1cfa005c7790015 0x2f8c0f88be987ee 0x254c0de4beb9526)) (q (w 0x1a1c1fb867092a7 0x2fb622c845b06d2 0xb040e08071147d 0x2fbe1338a18947f) (w 0x364238b0b0019 0x2fc635583f70f55 0x243a5efc07117bd 0x2fa434a4bf38626)))) (q (q (q (w 0x2fd6464868a97d3 0x2baa5fbc4370d89 0x2fe622e84590852 0x2fc25fdc1dd0581) (w 0x2ffe5f68bfd8852 0x2fe25fbcbf70f55 0x2d2433e4bff97fe 0x75c08a8aaa9693)) (q (w 0x75c08a82c69803 0x5cc506865e858f 0x5ce134813902d6 0x298232fc2691021) (w 0x2be42964811921a 0x2aea601c7750ee6 0x252a602c10f0c02 0x255c3574c07891e))) (q (q (w 0x1aba4abc463129a 0x28e43394c0994ba 0x302e13582a88ce7 0x904062809711f5) (w 0x45a606c2010052 0x4f427d4c0f9796 0x2c062318b0089f7 0x21ac5924c118552)) (q (w 0x3c27d8b0b0516 0x29ac36e4b25908e 0x11d453586ae9827 0x25340fd8c13161e) (w 0xb44654c1588c6 0x259260bc24507c2 0xef44a34c199472 0x30523fec7fd05b6)))))))) (q (q (q (q (q (q (q (w 0x149c4604c159706 0x1f5c3b787cb121e 0x149e3ba87310ee6 0x149c1c987fd161d) (w 0x9242318ae303c2 0x3054293c26b04ca 0x45a3fec8bb1706 0x75e16182c103ae)) (q (w 0x15cc4298abb0edd 0x1cc406d842903e2 0x41260ac7670eea 0xb0260dc2c10356) (w 0x306c08b41d183a2 0x1abc16181d1088e 0xf7c20182d905ba 0x3cc0608245005a))) (q (q (w 0x2a14214890a81e7 0x255a0e8c00b0df2 0x242e135886d14d6 0x2c591832103a1) (w 0x56c12280a714d6 0x25340fd80a501e6 0x1ba2079c38f072e 0x2c59186f90852)) (q (w 0x2fe45c0867e83a3 0x31c08785710c22 0x12fc094832d009a 0x100c3e2802f05b2) (w 0xbe1f1803507a6 0x2ffc5cd8a931701 0x111c082403597da 0x4a417a805105b2)))) (q (q (q (w 0x12b402a81ae809b 0xc179819505ca 0x15ec08780c7009a 0xbc1ef80350c32) (w 0xb1408a807100e6 0xc52017c1d3027e 0x15c440c86111262 0x205a026c3130ae6)) (q (w 0x2fac5ef8b2901b6 0x1e0a026c313009a 0x2a54017405197c2 0x8e411d81d1014a) (w 0x118c0798a8b04ca 0xdd41cb838f009a 0x1ff45c18c151216 0xb6c51c8946805f))) (q (q (w 0x242c017846312ca 0xbe5c187fd182a 0xb1c03887c90069 0x118c26a404d83ae) (w 0x4dc4aa884107aa 0x262c4bb405584d2 0x123c0bd407395a6 0x1cc56c803103b2)) (q (w 0x9a40608055047a 0x5bc569851a8063 0xc41208245182e 0xc613481d71802) (w 0xc413480a70099 0x9140b582c08063 0x305401782690062 0x1e0a017c7fd1706))))) (q (q (q (q (w 0x230a018c74101b6 0x3042026cbe9124e 0xe4c4c540559816 0x118c5668909181a) (w 0x25540b78b050482 0x804435805504d2 0x204457b402f805e 0x29c53d40558df2)) (q (w 0x3ce1b4868480e7 0x283c0e08071106d 0x5be1358245028a 0xd430c859d0a65) (w 0x70441b403580e2 0x1c4122814515d2 0xe5404e887882f7 0x5ec1058c130012))) (q (q (w 0x9045c1816f006a 0xbc0398245028a 0x24343b8403597f6 0x5ee3ba87730fae) (w 0x91c00280a11195 0xfdc02a41959422 0x2494343405595ee 0x3cc20e890d018e)) (q (w 0x2fb422e842315d6 0xcbc0d6807d0f9a 0x100c3e282d9097e 0xf7c1f183b50742) (w 0xb401288d103a6 0x1540018005003e 0x5ec0ca815b152a 0x5bc01a824904ca)))) (q (q (q (w 0x7e5c1802f00e6 0x1e92012c0710379 0x5b201ac741030e 0x3ce3fd8a11005a) (w 0x2eea00fc8bb003d 0x5be135886d15fe 0xc01684030e25 0x1b740ad82dd05c6)) (q (w 0x29ac12281f91616 0x1a1a0d6c16f129a 0x243c1b48bf71466 0x31c59c41d18f9e) (w 0x12fc0d4828f03af 0x15c3f283630ac2 0x15454a81d303a2 0x6b4124826502f6))) (q (q (w 0x7c0b78b8300e6 0x7e4435402f805e 0x9a409c8b1880ab 0xbe45d802e82f7) (w 0x6b630883691531 0xd7c19980430ba9 0x43c1ef82e706c2 0x1c405380a90156)) (q (w 0xfd41f883e314f6 0x1e4437987630fae 0x1f942b085eb07ee 0xbc00f816f03a3) (w 0x9a40b982c08473 0x7c017823903a2 0x12fc3ff8ab2803f 0x2a54017c4ab03a6)))))) (q (q (q (q (q (w 0x3c3c9877315ee 0x29ac42386ae82e7 0x135c27741d1929a 0x8e600786dd16ae) (w 0x1e357800711d5 0x2a5423186fb005e 0x8e4423802f801e 0x1cc0b981d10492)) (q (w 0x74645d84630df6 0x8e607d84151779 0x82c002894302b5 0x56e12082451156) (w 0x3c27d882b000d 0x1cc0ad826504d2 0x7c0e8890f0846 0x22ec59240079706))) (q (q (w 0x2e0c0e8800702b7 0x250c57b4007803e 0x3c23186fb14d6 0x9a4039817283a3) (w 0x5ce23186fb03a2 0x192c4b389e50b41 0xcdc2c182d70c4a 0x2234467849d0932)) (q (w 0x11843338825116e 0x22740b987a70f72 0x1d8c3eb83e30a42 0x5ce00787a30f22) (w 0xdd408783211305 0x135403880c71526 0x804231828d149e 0x1f5c3d1817302b6)))) (q (q (q (w 0x1c1f883f507ee 0x1e00f8b83001e 0xf8200fc0c70fb5 0x49a0adc3db080e) (w 0x5ce29c82c50472 0x5ca0e8c17b02dd 0xa340d381a9013e 0x8045a287e31212)) (q (w 0x1ad4067873282e7 0x8e602f89948417 0x8ee2b9881910e1 0x1a7c34587ed0071) (w 0x2b5a01cc6990d1a 0x8ea163c94d15e2 0xe63458039019a 0x167411c82c90ce1))) (q (q (w 0xe43f2853d0ac2 0x1a5435586a5030e 0x2444ea4039800e 0x206c019840f063e) (w 0xfcc2b9881910a6 0x36c5a58b8507de 0x149a019c429120a 0xcc34e836916fa)) (q (w 0x28cc352867100be 0x1aac13586a90d3e 0x9a41328b210d2a 0xce26080070072) (w 0x29c0df81450329 0x2d5c43481870b3a 0x19c402f86a50a7a 0x2c8434a82491466))))) (q (q (q (q (w 0x1a9c26c826904ca 0x1c35486ab0066 0x2eb2019c03904d6 0x1a2c06686a50546) (w 0x1c34a86ab0066 0x2f8c2558bca8067 0x70416082691642 0x14f42b0859d0376)) (q (w 0x1bec0c380710fca 0xe634a84630d4a 0xb240e087b10ce1 0x13ec59041958582) (w 0x16740ca826504d2 0xe435281870a7a 0xcc00780070d2a 0x1a2c06685788067))) (q (q (w 0xce00386950066 0x210201cc4611141 0x9046068463162e 0x9ac1008a0d1092) (w 0xcc00386a903a2 0x74623086a4832b 0x29c1ed83750986 0x1c4333888d10d2)) (q (w 0x13644868b5707c6 0xcc3518b010d4e 0x92435581950a06 0x6ea0cac007147e) (w 0x118c0b942399002 0xa3c2b081d682e7 0x5cc54381a90fca 0x99413582691642)))) (q (q (q (w 0xcc0038195147e 0x1a541f58730800f 0x5ce1d7873e8067 0x13ea0cac4710685) (w 0x99c57a41a9801e 0x8ee2a2845483af 0x12920bdc00f02f5 0x11ac44942a388d6)) (q (w 0xc562a0899c8593 0x2d0a18fc545125d 0xda41ae432d8a8e 0x1d844f687568687) (w 0x18c1a1438f8596 0x69c0c943438cf2 0xf4e13282c2875f 0xf56429888d0925))) (q (q (w 0x3ba203c483097d 0x135420d84170406 0xb140d3800c81df 0x1dea006c3d30fc6) (w 0x1cc222ac6bf01a2 0x44ae44939592 0x12b60038154894b 0x149e3a0893b0d69)) (q (w 0x269a299c3e90ee9 0x5ac16345a185ce 0x18434446b595ae 0x1cc623c8a628e27) (w 0x105a3d8c3191541 0x33414247c98726 0x1fb61f189bc8fb7 0xe4c07788fd12c9))))))) (q (q (q (q (q (q (w 0x1ff60c3893c81df 0x206a3ffc9971299 0xfa457b480183c2 0x124c39f48118dba) (w 0x29c23b847a8927 0x1a9c352892708c2 0x120223bc3e31186 0xdd417384c911b2)) (q (w 0x55240bc3db07be 0x29c2b08837966a 0x2fc42648418fca 0x118c3348ae29093) (w 0x23a422646698402 0x2fc475484d8402 0x28c43dd486b83fe 0x243c5aa8b4d130e))) (q (q (w 0xae414c873c90db 0x2842438c50909b2 0x1a5a449c2470142 0x6445df48a187ee) (w 0x2b743534191851e 0x1a3434c868b0d3a 0x2b743cd468b8d3e 0x1d743c286bf0ef6)) (q (w 0x7fc09346998dce 0xc720ffc28f051a 0x24d43bd431d80e2 0xf6c0c248ab8e72) (w 0x1a3a46cc3e307d2 0x29c026468f812e 0x2fa43de8a92809b 0x118448d48e9814e)))) (q (q (q (w 0xdd41c986a50d4e 0x24b420e841b0632 0x29c0268be90882 0x223445b87e50ac2) (w 0x4d413b49058cce 0x2f2099cb930266 0x24b442180130ace 0x1da435c8bb90d9e)) (q (w 0x4d63f285610ece 0x1d1a13bc4410835 0x177a2b3c74f0db2 0x4c05a8559179e) (w 0x1f5414a86ec8db3 0x17241308b4f145e 0x1104362490b8aca 0x1dcc20486a8924b))) (q (q (w 0x243c3f6840e925f 0x23aa3f6c7e50c0a 0x4124a1c097013a 0x246443a43c38786) (w 0xb6c1da8af29233 0xf0c27e43a18742 0x15641758bd08787 0x2e405a89ed08b2)) (q (w 0x1d443a283e913c6 0x1d0c3a486d50e9a 0x132227ec6150bf6 0x15644a6c1210246) (w 0x2e405a82eb0bbe 0xbae1bf89e313da 0x102c0be849f0935 0x1934087828f0a72))))) (q (q (q (q (w 0xbac3d486ef0f42 0x22dc43b85fb0ac2 0x1f0c5d8896b0cce 0x109c2128423104a) (w 0x25563f2861508b2 0x2e405a82f90ba9 0x1b9c3cd89e313da 0x2ec402b85fb12aa)) (q (w 0x109c21288250f86 0x15e3f2861508b2 0x14e44aac17d1485 0x1dbc3ba8461051e) (w 0x108c02b876d0ee2 0x17ec22c896b071e 0x199c45b87e50c2a 0xe1419d89ee80af))) (q (q (w 0xa9c1ea8941098a 0x199c601853315f2 0x159432e882510ee 0xf563b887690eae) (w 0xa3c09c8955150d 0xf5432c49558322 0x11844aa85330852 0x1db43b587710ede)) (q (w 0x15c1f483ef07e6 0x1f9433388b709fa 0xdc13c822702aa 0x55202bc8fb095a) (w 0x1ddc3ac877d063a 0x23ec3bf877b0dbe 0x125a02bc0570ece 0x1b0c2308321117e)))) (q (q (q (w 0xc76211842b0626 0xc7448783f70d15 0x199c34c8b8b116e 0x11844aa431d82aa) (w 0x1d443a7875509fb 0x2f92345c74b0e9a 0x1a660e489190492 0x2f324aac82b12a9)) (q (w 0x125c24e858f0302 0x25543b28321063e 0x22dc3f2861508c2 0xf0c29b49558cce) (w 0x6460c8804f0272 0x108c3c58bd30d06 0x1e3c0c886848787 0x64434049578f52))) (q (q (w 0x255c4aa87870f3e 0x109c34586990786 0x25ac5d88423084a 0x22dc41287c3121e) (w 0x64625681550cce 0x233c2308073102d 0xf0e1f1882510ee 0x1e9433184d9135d)) (q (w 0xf0c3c4875f17a6 0xfcc1f785650cba 0x1a9442384fc8787 0xfdc33388b70786) (w 0x6441fb86a70f72 0x64618e805702aa 0x6440aa80731099 0x205c4e588ca8323)))))) (q (q (q (q (q (w 0x1dec3bf8a7b014e 0x243be84610787 0x209443b88cf0efe 0x15e02b81910ef6) (w 0x1e0c35d8313174d 0x64402b870489fb 0x646130869c80af 0x23ec02b468b96e6)) (q (w 0x1dbc23083d480af 0xfa41f783f30eda 0xc4e189890f0cc6 0x7fa1eac86b0265) (w 0x24343aa405780ae 0x67c15c46998ea2 0x1ea43b286c7057a 0x1f543e585c9084e))) (q (q (w 0x1a642b2890f12d6 0x97c242886c8d33 0x13644868a210a16 0x15942e488250f86) (w 0x193632687f08d8f 0xb240d2840b1265 0x97c2308ac3093a 0x1d5437b879f04b6)) (q (w 0xd43d4869917a6 0x25ac33388b70e82 0x5b234cc90f084e 0x22aa435c0091082) (w 0x15c43548ab814e 0xe861d088ca92ab 0x47c090893d0da1 0x257648586aa92af)))) (q (q (q (w 0x23324c1c6f70eca 0x265639d82ed0642 0x19324cbcbd90e9d 0x26544a786eb0ebe) (w 0x1304004839d03c2 0x1f0c5d8856108c6 0xfa43f285eb104a 0x1752326c155030a)) (q (w 0x2f3c19082ef01ba 0x61c1ce81e1127a 0x1b9c3ae87390f32 0x118c01b80090c9a) (w 0x2ec43f285fb0bd6 0x109c21288250f86 0x5540c283e9121e 0x24f4205897081bb))) (q (q (w 0x372177c423030e 0x50c29b40dd895a 0x210447588cb0287 0x243c211896b0e82) (w 0x10944c18754873b 0x242c352440b884e 0xbbc3a786eb0ebe 0x102c42088eb03c2)) (q (w 0x243c2128427073a 0x55433388b712d6 0x2a6a1cec4ad00ae 0x17ac39d86e908a2) (w 0x36c3f6440b8fca 0x1ba4352464d97fa 0x1d7417786a48ebb 0x784173840b0c9a))))) (q (q (q (q (w 0x236447583df06ea 0x3741f183f711d2 0x22dc3f2856112aa 0x12b402b81550cce) (w 0x23ac0f082ee8817 0x1ce43cc88ab0f3e 0x102c4b5890f073a 0x199c45b895501ba)) (q (w 0x27f206ec05702aa 0x27b4264841f05f2 0x21dc3f285fb06fe 0x1fec46542ef904a) (w 0xbbc0c2839d817e 0x116422e8425084e 0x12b42b28611044e 0x1184041872f0e6a))) (q (q (w 0x205a041c7390e76 0x20c1f1849311d2 0x21dc46787e50ac2 0x1cec23086d3104a) (w 0x7c2041c73d0e72 0x13ac0aa42ef8ac2 0x20e02b80dd0106 0x1b4c10187fb09a9)) (q (w 0x5543f282ef08c6 0x20e02b80dd0106 0x61c23088bf0931 0x243c3be88b70846) (w 0x1d6436387830cce 0x1ccc3bd86df0eee 0x1bb206ec3e90efe 0x2884285852b0346)))) (q (q (q (w 0x10bc26c82991382 0x159432e86530b92 0xbbe3e7890f0672 0x1d1c0c280dd02a9) (w 0x37602b8083095a 0x28842e083f316a1 0x172414c86c71382 0x233c1e1440b8aca)) (q (w 0x1df4230882510ee 0xe743bf877b02aa 0x2eaa06ec08301ba 0x71c518886d0bae) (w 0x243c4e0842f1442 0x15942e483e90f9e 0x1cc21cec7e50bf6 0x2f742858ac3056a))) (q (q (w 0x14dc29c84d7093e 0x22dc2b2865307d2 0x11fa1e1c1870cce 0x1d64376882305f2) (w 0x71c2dd81b10dbe 0x288421782b90386 0x17243bb82991382 0x158c41288cf0aca)) (q (w 0x243c3e783390a7a 0x1e0c0c889f488ff 0x89c487842308fe 0x1dec26084ad0e8e) (w 0x323 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,106115154051119),(5,981883686357368922),(6,76473524077542662844252320),(7,16980582593),(14,8707800048281163276428),(15,29059407886),(17,118211594018951),(18,166029477404710),(20,1094477526137757831),(21,118761685926023),(23,626471110534627685467914829974),(24,1135026965348057115),(25,117660227149882),(26,1135009369000632363),(28,7505387898412236316570225952514151),(34,66498447125093785481150608),(38,10552654605134503010393),(40,10552672637127211581454),(42,12550856885),(43,614084152842624140610557182073),(46,117660227911766),(57,10134487087),(58,134156727574675),(60,8117508750867732578449),(63,4722780864069048614986),(64,601707171482019217629267410998),(65,614084152694919572636168036443),(66,38687876996188294187540502),(73,990879889489027212),(81,8117409665079062012051),(100,15089733908563463725062),(110,614091407541239960955597619321),(111,1825580289944514897476308764278790),(119,5111781311830288951767624748294300),(121,8929174500610688868502),(123,1558295504352665629),(124,921139219441970303187357696050),(127,8120926233),(129,1121529913046163637),(137,190767012429838),(141,80273610948643),(146,91819019944070),(147,94018043199622),(148,98416089710726),(149,124804368777350),(152,14905419600110310195234),(153,9150449852303505703046),(154,2431072534268464524938321731746864294831259666),(161,1139547059932258483),(170,46),(171,10847144907794660253702),(172,10847144912192706764806),(173,1117010919316668566),(177,139104932823221),(182,8929061901821495361670),(183,1121502422638190760),(185,136351924846650),(187,128106058088617),(188,1135007167763120182),(189,1121529361075724457),(191,950361788171845811),(194,117660630597718),(198,10994520702001000833034),(199,10994736881380184383498),(200,4929165330857563497656231309828143),(201,11544125578),(202,1094502817254269082),(208,25942769225122153660684405521167855167062856146970),(212,139104462839981),(214,194068768497678),(229,11806492703664235683857),(230,247603725700719154157431570448),(232,63228831621144),(235,1121523862846480534),(239,864792845160382608),(241,2547840),(248,157236270161967),(249,11289668611578937106450),(250,11289920813158069854226),(251,282270278373146871828672757766),(255,842273745968119942),(259,837769598330101906),(260,1089971177462849682),(261,981886983817609243),(267,136351656190009),(273,139104060121269),(284,216198623455821838),(285,193522167414857),(305,614054529363309102598229131288),(313,75264635255001721230229672),(315,1139531116342124698),(319,30225580753350973872005154),(320,4722884453457749278807),(328,7017998479299053705291418459914246),(337,32947139636544433371283490),(340,1094477526137757864),(343,2515266397298923014271456770277404),(355,8929061902373466046632),(356,37480722140563735033741346),(363,14794739153262386675778),(373,4126103387115854900214981738439910714532970506),(375,21270183533375360350065485724879642658),(387,8412710711340798935190),(389,62871485216827956612153484),(391,463918595743883281),(393,23021416409795895742153089298235881761192840478774),(394,68727262109756),(397,247615514018863101733507317766),(398,8929206002164687642715),(399,23623311433),(401,120960977617100),(403,1558304301049856011),(404,12175328519691929477130),(406,66524816007216),(414,139104933011676),(416,1026940026280878283),(417,12323262789938475122735),(429,67797402372312751034125638329052971018),(443,100065692762251),(451,12470404365078758055954),(452,12470512451469814947858),(453,12470512453668838203410),(455,12618662935181008764995),(456,76473745663674071132037320),(462,1427417853996306228846898422899749069087170594),(463,599229175598864247485581377675),(464,8929206034601757261958),(471,11879669898),(473,4722884429816101527578),(476,1089973926376145066),(481,344402311690321853310926929526301286424623),(489,106115154485408),(490,74961333780852649013362822),(494,972895731106103367),(510,2028404388097315963414624241598479),(511,16644776150),(512,819754099772031030),(515,129756332163177),(516,70374851797017),(517,174245343505410951988179180915983061999650),(527,576524531696156754),(549,138553297944732),(550,1094477526070509718),(554,981870487519322139),(555,184174372388944),(561,227),(569,133049028067420),(571,487331874362270000092155795004974185275416),(580,1621353597059530792),(581,1621361843598065704),(584,9150648024434629542056),(585,1117010367815032890),(594,1338782651207984607975840436797446),(595,1639378441399271468),(598,12953510016),(599,1139531665762640050),(600,138554371711148),(606,139104932954293),(623,1121529912375042229),(625,14020088512500382261301),(627,11585037196439035723823),(628,7627107077052457967525339045756980),(631,16980541613),(632,1121529913448792245),(637,139104865894573),(638,76170370118765845412528193),(639,9298280542513306992820),(640,1135043461982617780),(657,152227352245898735853438927594917568786319055415146388936003821640),(659,9297996768450802548794),(665,1135024762164027481),(669,9335169523761758757043),(670,3539072),(677,14351864145614343323654),(678,963869288183242838),(679,14499438098204019736582),(680,14647012050793696149510),(681,14315123789751604543522),(682,2312442300355490579888528234397714),(683,14942159955973048975366),(684,15089733908562725388294),(685,15089887040847405711394),(686,3449143),(687,216198623187353614),(688,3514655),(689,3547451),(690,3383424),(691,12766128789284396204058),(693,211692274780913678),(694,3416349),(695,97315369525304),(696,3383583),(700,8590319642),(701,3547423),(702,14499591230488700059682),(703,14647165183078376472610),(704,14794739135668052885538),(705,14499591248083033849922),(706,3186983),(707,1139547611231617208),(708,3186987),(711,14647165200672710262850),(713,38688024574640084908064782),(716,396364600662237198),(718,3547439),(720,118761684787223),(722,3186995),(725,3350835),(726,3383607),(727,117660226895895),(728,16624574910307145563291670),(729,170977212579878),(730,1292563883072208918),(731,3547447),(732,19194404878),(733,52174511276858908223245567086349860904),(734,576493741612089370),(736,563016481593065532),(738,2515266397298923009767857142906908),(739,80273610948675),(741,11437958663447668777010),(744,3547457),(745,576491542320398358),(746,2028448957264014187361744988487686),(747,3318099),(748,14942313105852063088706),(749,80273610948709),(750,80273610948710),(751,15052993570294320398402),(753,1504246260973297681),(754,3383631),(755,1508763056686776390),(756,2744448),(757,3514703),(759,3187027),(761,1089951383434608754),(763,76473745663674071199154376),(764,34760602292582301121052759),(765,3514711),(767,76473745663674071132086487),(768,2842911),(770,3514715),(773,2515266406971510306941989988876316),(775,702641815480746012),(777,4722911482202406191160),(778,3514721),(779,1116972981198831736),(781,14832107600),(782,2941056),(789,2973999),(791,32342381650910975959195695),(797,80273610948714),(798,43985431379982),(799,287236849347309189185243791398),(800,35063092006408789468790858),(802,35063091961364546388115530),(808,11806479192865622130736),(810,23689642006),(811,76473745632148873740386504),(812,8389353552),(813,4722776358269995270214),(815,106115154387104),(816,123623216985055448724119566),(817,8590688336),(818,995415378108162204),(819,3408000),(820,9298276039460415529114),(821,3473536),(822,576524531696156722),(823,837771247530205330),(825,9003105606939157668054),(826,13208413748962376736809),(837,981851245260578876),(839,698140964632444952),(840,9003105553055637799003),(844,41875590750148826131245142388863860783),(855,1026919683100868776),(856,120409074057373),(858,8929061902373466046641),(867,174245343505410951988179279995725022617634),(868,157236001693710),(869,16644055142),(871,157236269916174),(873,837749804301860922),(875,864771402066083904),(876,21269676388945976215573738207230156810),(878,963869287847886934),(880,981864992377716826),(882,11806492703664504242205),(884,576519582350270546),(886,2454431560583041301546289728946210),(888,76171514204269013099806900),(890,12550815916),(892,1135006073687965820),(893,1139544311555612853),(894,128107601912018),(895,157233853874183),(899,297140974714950986839901093940),(901,252231819058159630),(902,9335174027911947329752),(905,138548129792015),(971,1135043461781430389),(982,1094495120471548102),(983,125359158403281),(984,183632066568206),(985,2629919),(986,12953428128),(987,2941231),(988,16643833945),(989,70373106745392),(990,157236270161942),(991,10552654622728702066710),(992,1121529911972421813),(993,3449209),(994,136354006204625),(995,3383599),(996,1094495670428688586),(997,576527280542253112),(998,2891904),(999,8590655568),(1000,3481959),(1001,4722884455657577693222),(1002,576527279736946744),(1003,16644751449),(1004,100617260548153),(1005,1414163272303001629),(1006,70374851567630),(1007,11142297321521979711530),(1008,11142675620042320863246),(1009,133603213631658),(1010,3506304),(1011,13355929156955450859567),(1012,9187527987488173162550),(1013,119852807938071),(1015,4362567728),(1016,157236270161934),(1017,11142315338119512449038),(1018,1094477525801844870),(1019,282280554095039643588122443794),(1020,11437526296992653131814),(1021,14161469587),(1022,4722848400468722704410),(1023,101167352135857),(1024,11585361481452877209647),(1025,157233853964302),(1026,837771247731761298),(1027,139104596877450),(1028,4611978784842518511658),(1029,136905573990601),(1030,7896048723000072126550),(1031,3481935),(1032,9150548929847785488473),(1033,12885958680),(1034,31133049948863736691679246),(1035,7505377983709173572520184189345890),(1036,3416379),(1037,11585037213481465954351),(1038,105565599572026),(1039,119859653386330),(1040,1134987379708313724),(1042,3440768),(1043,3481903),(1044,1445686270402904086),(1045,16980418780),(1046,3449175),(1047,14362787863),(1048,396364600662245398),(1049,2547999),(1050,576486593645559822),(1051,2342934),(1052,2810191),(1053,9150548936445525671993),(1054,1139536064883155144),(1055,3416445),(1057,14315123807345938333762),(1058,6845554711),(1059,2072805),(1060,986407080079843475),(1061,16309330098),(1062,1094477526070378630),(1063,1139547611231699122),(1064,119857236893723),(1065,3416411),(1066,1139547611231748312),(1067,2744607),(1068,136351656386614),(1069,16644571265),(1070,136351656714294),(1071,1089990963436904531),(1072,1134992872366907451),(1073,8929061886975671803965),(1074,16309330130),(1075,102265051201563),(1076,8590114830),(1077,8929061901820757065856),(1079,846853145309220565352855535686),(1080,6490970292367322201295779583959105),(1081,136351858475181),(1082,11806492703664302841873),(1083,3449203),(1084,120410617364618),(1085,981884780365078567),(1086,30239724199959),(1087,12550750259),(1088,138554371571884),(1089,102816753819802),(1090,136352327213111),(1091,2028404384168011861222355525255174),(1092,2170465435547780508135207559380998),(1093,113643749955256794804297784),(1094,3416435),(1095,11142315338119445266446),(1096,963817603619823671),(1097,8929174493463661822102),(1098,13651153631026661179442),(1099,391843957598208014),(1100,123323642009937538569273382),(1101,136343804387383),(1102,136351925076011),(1103,13208332681418425950255),(1104,105561237168192),(1105,16980344949),(1106,1292559484488859662),(1107,9335079442422691348680),(1108,1117027414004408500),(1110,139096811806808),(1111,990912328639144083),(1112,3481963),(1113,11585073225236054728730),(1114,626472924550667999259517182118),(1115,3416427),(1116,19940752678828459972228400124432670767),(1117,12953510057),(1118,13355960682153647882282),(1120,4722848401019082522671),(1121,136349911556124),(1122,4237315833064303522959802078134545244209348674),(1123,139104932823253),(1124,157236001628185),(1125,118211594076294),(1126,183623408468015),(1127,3449191),(1128,118211594215559),(1129,8154424767462272884882),(1130,120410617782426),(1131,134704738697353),(1132,7748497304351115518041),(1133,136352328261805),(1134,1288079527045980215),(1135,864754357286756416),(1136,105560834596928),(1137,1139547610493149365),(1138,1914089222441615402),(1139,1914056233065988110),(1140,10552654622728702320729),(1141,100617260548230),(1142,1116998822675251360),(1143,9298280542513307254996),(1144,69955552220664109067963232467118645286),(1145,136905573728361),(1146,139104060383445),(1147,1139547611231781084),(1148,16913006721),(1149,133603213631642),(1150,133605831188693),(1151,1094498968963555482),(1152,136905573990569),(1153,100065222246415),(1154,344406965834239131054336546471351331528728),(1155,157236001456153),(1156,1094498968359362743),(1158,563016481593032760),(1159,8590688344),(1160,576511335945879578),(1161,14161502355),(1162,68725584314442),(1163,252231819058135054),(1164,576496490189807633),(1165,7505387856700126030729720984199195),(1166,1558347736121303098),(1167,562999985562935343),(1168,1026919682966642856),(1169,134702725243050),(1170,9335169515515353694236),(1171,157234122432534),(1172,1099011914909311159),(1173,576509136184361030),(1174,8590147606),(1175,1117010363922972763),(1176,1585337445699518489),(1177,576493741612023834),(1178,70374851567638),(1179,576509136654090262),(1180,576517383058546710),(1181,70377133506589),(1182,576493191252230170),(1183,1585337445967921181),(1184,576529479565672540),(1185,100615717019782),(1186,1121523865061171369),(1187,118761685926088),(1188,118211594485849),(1189,1121523865061089449),(1190,203417369329699),(1192,157236001693722),(1193,91284451747277604525563918),(1195,102263171604506),(1196,75264598406563314047271062),(1197,108203104088588605979025455),(1198,2810068140192210397597279192498178381022978082),(1199,14832836736),(1200,4036603678768488501333539082732380446903304226),(1201,1558296054712582203),(1202,9298276039463033012434),(1203,891425031574011810672575840326),(1204,139104933011692),(1205,8389353560),(1206,576511335207616526),(1207,1121514519011147976),(1209,1396163716999209010),(1210,19193348113),(1211,1121530462130938039),(1212,193519952724033),(1213,19193315345),(1214,133605831123122),(1215,40686628061198),(1216,576519582350270493),(1218,123623216985055448723996682),(1219,123617277192009961460531234),(1220,70373106712624),(1221,119861331779735),(1222,123616539322239865447612450),(1223,12507189738243388162054),(1224,1139547610560274605),(1225,4722911482202137485337),(1227,601696894284350861487207088175),(1228,9335079442422691332250),(1229,1062977069368320145),(1231,15089733922307694616582),(1232,70373106745400),(1233,7342218522535402225678),(1234,10134487066),(1236,3357573160184586780686),(1237,13318846477486608433158),(1238,1878064824006230098),(1240,259998239548003133278107533346),(1241,19194372122),(1242,16644776141),(1243,12618090917005437370455),(1244,13355924648406880313355),(1245,120960976576587),(1247,940909693458729988909940834361),(1248,68723839295536),(1249,12549775387),(1250,8117522254519990460556),(1251,102258474147863),(1252,16980541533),(1253,1089990971155439762),(1254,16980222045),(1255,901329760961706433388141428779),(1256,16980345037),(1257,139104530170069),(1258,282280555275775397087943393298),(1259,1135044011537137865),(1260,1396214294534086678),(1261,183624683593798),(1262,1139536064882999453),(1263,8929215044004330766538),(1264,576519582752784426),(1267,8929206035155875692742),(1268,15089733908562725429258),(1269,1012735900393173226457181380626),(1270,12618090910408166268998),(1272,157234122432526),(1273,1139544311555875029),(1274,9335043363591919697976),(1275,15906463915),(1276,14942313105852398665794),(1277,1378133375638200343),(1279,916177787583101432530488442964),(1280,1540287703315832914),(1281,940873120095347681622732800057),(1282,1089990971021205705),(1283,118761684885527),(1284,120960977158219),(1285,8929215044004330766540),(1287,136902151168176),(1288,8929061901822569136274),(1289,4722884455657577725994),(1290,1540294300318351379),(1291,1121521666105204940),(1292,1139547609419415733),(1293,11806492736650255753272),(1294,1441220604597854256),(1295,990912329109119180),(1296,1441220608355999797),(1297,1292596872448065586),(1298,139104530301109),(1299,14020966716625669070901),(1300,117269494144196338226946082),(1301,14942272563556993163270),(1302,1639378441399312428),(1303,11806492703664504217625),(1304,122105197422654854925770786),(1306,100065222467638),(1307,120409073991837),(1308,133605831155925),(1309,98967590600806),(1310,133603213394067),(1312,13208337187767973240879),(1314,8966144560948835467414),(1315,13208332681419566800943),(1316,8966135548799832473746),(1317,114852675792886373519163437),(1318,986406525961658502),(1319,1094498968963571890),(1320,1094498968963571893),(1321,16616688737389691836617105506075492358),(1322,73450582456316567458594962),(1323,2089335797133173826439968242941962),(1324,1139544860774793372),(1325,13651113095330943262802),(1326,15369437304),(1327,1878064824006098994),(1328,1089970077414260850),(1329,576487143736950822),(1330,11437499272096421175334),(1331,139104060088499),(1332,29922832695026112912244742),(1333,12953518253),(1334,128107534688406),(1335,21270183481367067735327128900281384994),(1336,109412029912708484048576559),(1337,981847947598389338),(1338,13651113095330943262770),(1339,9335174031210079281335),(1340,1504258906229702670),(1341,8590319638),(1342,70372435550233),(1343,4722830383871055749134),(1344,562985691509047338),(1345,3800277003555106373646),(1346,837768498281513018),(1347,1139547061408858292),(1348,864790096045736000),(1350,117660629655616),(1351,995413179554291858),(1352,102816753819818),(1353,136354072313945),(1355,75264598406562216347639958),(1357,1504261105521393734),(1358,1504261105521393678),(1359,1094492917018550406),(1361,1630433370859986986),(1362,139104597254357),(1363,819718361281486902),(1364,102816216883354),(1365,1121502421899878560),(1366,35738087718941),(1367,972895731106365586),(1368,1116992771199459367),(1369,1139540463399346376),(1370,891425031574011810672575963208),(1371,6174736449),(1372,50583373881369),(1373,1558304301117038618),(1374,125358554357905),(1375,990912328639144093),(1376,73148055839996933675049160),(1377,13355929156955920621615),(1378,16913465473),(1379,35737819283481),(1381,1116994968142667834),(1383,125906430140503),(1384,1103483076057931942),(1386,133048558100567),(1387,8929061902373466046630),(1389,7121262966551994310710),(1391,175926223011896),(1392,134703127896240),(1393,9298276039463032750258),(1394,102266795671575),(1395,13208386729564038815782),(1397,138548129792081),(1398,1612345848116207654),(1399,869296445190406190),(1403,1116991675178483832),(1405,1630361895557619754),(1406,121506840666256),(1407,136902151168173),(1409,16980345005),(1411,13651113095330339184727),(1412,1094502817254269129),(1414,9150404784419448447030),(1415,1099011914909573335),(1416,1094495120471548039),(1417,123615100178949695544115210),(1418,990912328102273181),(1421,1094495120404390089),(1422,70373710807054),(1423,1094495120404078731),(1424,98967590600728),(1425,98967590600810),(1427,1504258906229653551),(1429,1139547611231748280),(1430,1139544311555645621),(1431,11806492703664571342873),(1432,134703060787329),(1433,26391433494550),(1434,19193520150),(1435,19194372143),(1437,14942159963120948363279),(1438,1139544861445939400),(1439,16711983320),(1440,11142653108091565236238),(1443,972895731106341011),(1444,10552501459652729757722),(1446,14942425704639981224002),(1447,1441218405574606873),(1448,20771215905378286088261154794421739554),(1449,238050374803503),(1450,15053106169082238533698),(1452,282280555275775397087943393307),(1453,1914089222441812010),(1454,12470512453119216607250),(1455,14351864159359312551942),(1456,13208337187768711651403),(1457,8590688273),(1458,14351864157160289263626),(1459,101713214709819),(1460,108816532174561988472799270),(1461,59485386955573298366970991795922845730),(1462,767614100285683728870908674075),(1463,2028404386283927211470834052063238),(1464,136902151151776),(1465,4362567736),(1466,9150404801458388541468),(1467,222849156487367541195838472207),(1468,110025605586145804856688682),(1469,1048598),(1470,70374583304206),(1471,995398333932773533),(1474,576511335945920571),(1475,1116971880478531599),(1476,1026919683100909713),(1478,15369650290),(1479,792356585258722914493996171311),(1480,1139481082589806648),(1482,8412544060560386654376),(1483,864770297587687439),(1484,1558314197728321562),(1486,16617053857906804223007045228454862882),(1487,15052993575241854238749),(1488,119855358115907),(1489,1012665177679282903948303024157),(1490,117660630130774),(1492,806214706070511642),(1494,4722848401019082498074),(1495,1612345298024849446),(1496,1693423836756484184),(1497,6491118844266153752437046743785486),(1498,91276150149420264703877134),(1499,981902378725490711),(1500,70374851715098),(1504,2535548816574497813508442351271970),(1505,9335079442970366541992),(1506,837769592356388891),(1507,118477903405421912725274630),(1508,16616688747294119177346791548467208202),(1509,139104060399773),(1511,8590647369),(1514,11437823592292419944470),(1515,156546505898354161178027518096747805097990),(1517,106111194562666),(1521,1288149352678023192),(1523,1026923531458674856),(1524,136351924822074),(1526,1585403417940983900),(1527,1139547609419407541),(1528,138555109113945),(1529,1135026963334824024),(1530,1288115261173784604),(1538,481935743770640398),(1539,136903694672041),(1540,6789212565475876470904),(1543,1139540462794973328),(1547,968389380955103382),(1548,9298276039463033053394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541400,get4 s2541400 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541400 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c42848b4d0a59 0xa644e08a210572 0xfcc2b2865d0b92 0x554549819088ff) (w 0x20c06e81918e66 0x241cf405780ae 0x12c14740838096 0x7fc041828e81bb)) (q (w 0x171c36385f28107 0x13ae2ed85dd0236 0x21dc45b80390e9d 0x243c41286670846) (w 0xa32284c74d0ea2 0x107448980dd0252 0x15c48784230836 0x7840e884c88c9b))) (q (q (w 0x7464128877051a 0x1ee2239c42308e5 0x10741ba847303a2 0xf5406e83f70842) (w 0x15c256864d0106 0xdd446f841e8107 0x136448784230836 0x1d343a887551142)) (q (w 0x746053816c81bb 0x1b1a239c08310d5 0x1e92326c8950242 0x193632680351426) (w 0x1e7c50e8a2116a1 0xe72398c6e70e72 0x193439e87a90dde 0xf2c16582f90e62)))) (q (q (q (w 0x17243e7890f030a 0x209443b87e50bf6 0x19362b286531762 0x19341ca84eb1041) (w 0x10741ba831908e6 0x101448784230836 0x12b404180dd02aa 0x296c39d447380ae)) (q (w 0x14b414c87390e7a 0x108c35584eb90e2 0x1724210841d06ea 0x209443b85650cba) (w 0x1184205873a8c9b 0x130c09082d108ce 0x1bbc23f440b912a 0x11fe39e878d0ec2))) (q (q (w 0x102c16884670e61 0x21c4275847f0986 0x159432e85c907e6 0x1e92168c82510ee) (w 0x1e7c3d48035117a 0x170414c8be88817 0xb441ba841b0846 0x193418c840b08fe)) (q (w 0x11cc1fb8667116e 0x15c04180dd02aa 0xe435240dd895a 0x5b201cc6a30d4e) (w 0x98401c42d18ff6 0x1424487842313ea 0x22dc412887700ae 0xe625680dd0cce))))) (q (q (q (q (w 0x21240b689050f71 0x1104026440b87c6 0x107a239c41b11b2 0x1a9423b84610a0a) (w 0x15845f487b90d4e 0xfdc41288cf0fca 0xfdc205818488ef 0x20c256803907d2)) (q (w 0x2a3201cc05701ba 0xb2c0c282ed0e62 0x17ec5d883cb05f2 0x243c3e785c90ca6) (w 0x6141f485650fca 0xdd41c9866902aa 0x15c01c84ad0836 0x118c21e89648107))) (q (q (w 0x6141c983db009a 0x1f941f183e90ac2 0x15c01c88fb121e 0x13625680830846) (w 0x92420d81430481 0x6141e680a713ea 0x23ec1c987e50bf6 0xfa420d8375095a)) (q (w 0x23ec20d8393030a 0x12b402b8039009a 0x6141c984728107 0x1f94487856107d2) (w 0x13447d80830846 0xe625680570072 0x136370896b1041 0x13602680e117e5)))) (q (q (q (w 0x1d143b383130ee1 0xf5402683e9101a 0x9e401c84ad044e 0x1d1c27e877e809b) (w 0x12b402680e5063a 0x23a446c404d8072 0x1dfc363878280af 0x2ec43a387590ef6)) (q (w 0x20e2b286530d32 0x20c02b88e905a1 0x5544ab87e50ac2 0xe406384ad009a) (w 0x15e4b58754809b 0x1b5c15684370b81 0x3b430785f31042 0x1ada041c0e901d6))) (q (q (w 0x1b0206ec755086e 0x24cc0c380351276 0x149c48780dd10c2 0x31c07380dd82aa) (w 0x177408d82ee85a3 0x17cc41086d70b8e 0x38c06e411b8da6 0x20c06382d10236)) (q (w 0x23641ba847681bb 0xfa40c280c7134a 0x90a071c0e7095a 0x1b4c41086d716ce) (w 0x38c3478129024a 0xfa41fb81851092 0x13404180dd07c6 0x1afa026c039095a)))))) (q (q (q (q (q (w 0xe3c36186b905d6 0x1b62041c4250856 0x1d9c496810f0862 0x20c3ac86df0d76) (w 0x21dc3f285fb0ac2 0x243c3e78339104a 0x3764d283a08107 0x15943298bb10106)) (q (w 0x4cc063803701ca 0x27d201bc039095a 0x25c48784230fb2 0x13401c8037013a) (w 0x1814045840e806f 0x1f9409a842b125a 0x1363b387570d72 0x89c09980e501ba))) (q (q (w 0xfa401c80c7095a 0xdc1f983ef07ee 0x3841ed804c8107 0x89c0418097013e) (w 0xfa41f18039018e 0xdc1f983ef07ee 0x1360768132806f 0xe4256803701d6)) (q (w 0x61c1e18932806f 0x18ec36986d70bba 0x1cb453887508107 0x5b204bc74f0e9a) (w 0xe44a180c7134a 0x11c3f14037806e 0x242404f813301bb 0x118c01b8039095a)))) (q (q (q (w 0x1d94212895c81c7 0x243c02b87410f3e 0x31c4ab8bb912d6 0x27d41308be280af) (w 0x108c4d288eb132e 0x31c29e890f0af6 0x38c0c8805702aa 0x15e01b84ad0072)) (q (w 0x55429e857b17c5 0x15e02b83f701c6 0x27604e809f09a9 0x15c01c84ad0099) (w 0x176c2e3839c809b 0x255c41086d30dae 0xfa420280c705a2 0x29c0a188ea81c7))) (q (q (w 0x12420b8375079a 0x243c41684230106 0x38c1f480c7104a 0x12b401c84c100ae) (w 0x1340aa8185006e 0x2ab434b404d895a 0x243c1fb8be91186 0x2c2458d84bf0382)) (q (w 0x3bc211883d0a62 0x4a402480e7082e 0x293c587890910ca 0x274256804d0726) (w 0xe401b846300ae 0xe62308afa806f 0x2f5a024c00903fd 0x2cdc1d0404d8706))))) (q (q (q (q (w 0x1f942b08781125e 0x7c439f4057806e 0xdc02b87108107 0xe7c18c8b2680af) (w 0x11843d140e38ee6 0xdd40f084c901cb 0x2cd405388cb11d6 0x15843d3861701c6)) (q (w 0x209443b87e50bd6 0x131a071c79d0e22 0x177c10c81e706f2 0x2f3c4c282630666) (w 0x1bcc0578b2716fa 0x21dc2f587910ec6 0x158459a8071104a 0x74459a40e78fca))) (q (q (w 0x1c443f2856101c6 0x16ea02bc057006e 0x1eec0b281c3113a 0x14f42b1827f16e6) (w 0x1c443c887630de6 0x15c47d873f0982 0xdc2568753044e 0x20c024c04900af)) (q (w 0x1c443c087e50ac2 0x29340c24083806e 0x35c0b281c301ce 0x43c5b987bb014e) (w 0x1cfc038827f14f6 0x89c3f285610092 0x1d4c3c887630de6 0x1e743888057095a)))) (q (q (q (w 0x12604180370f4e 0x1dcc3f285eb164d 0x2fc52240e38f3a 0xe64210831901c6) (w 0x1e4c38880490106 0xf7a024c057006e 0xe5c26a402d805a 0x3b41cf40578406)) (q (w 0xcac20b40838012 0xb7c1a289de81c7 0x3be05f8a4c81cf 0x22ba08dc30905e9) (w 0x38c1914125872a 0x4ce05686a481c7 0x1e0a09ac8850e2d 0x1c5a0a1c7a51576))) (q (q (w 0x646038874d1506 0x74639080ad0d41 0xd720f8c0db081d 0xdd437441ff8e26) (w 0x8665b1867e8407 0x2c8c00581871351 0x29fa121c1d90382 0x9fe392879900e2)) (q (w 0x258a168c0ad1269 0xbae19087f10c02 0xbbe16c82db088d 0xda403181ad08b5) (w 0xc261ba8914835b 0x251a189c1d91555 0x178c344431d8406 0x20fc501432b95d6))))))) (q (q (q (q (q (q (w 0xd16333890f16e6 0x1c1a1bcc14f1069 0xeb41b28367144e 0x25ac33185d1107e) (w 0xc5629e8667062a 0x1fc41c7c35512c5 0x19642bd8853072b 0xe66211853d0cce)) (q (w 0x20fc4df439d91f2 0xd143c0866716e6 0x108c1ce87470532 0x15041cc439d91f2) (w 0x1c40c383788733 0x45400e439f8e3a 0xd3c1a6834903ba 0x111c10cc219003b))) (q (q (w 0x112c211846311fa 0xe661ce83990a82 0x15ec429838f00a1 0x9e429e86670cc6) (w 0xe6421188f90f06 0x7457581fe80a3 0x118c40788fd088e 0x1e940a183210c06)) (q (w 0x1443c1844b0846 0x1461cc878301b6 0x8d20ffc397040d 0x2752103c2550296) (w 0xe3e1d2836506ce 0x133a1ccc0990cdd 0x181c22f85631002 0x36c1908abb0c5e)))) (q (q (q (w 0x133c13781fe873b 0x7fe4bb851d099a 0x16ea1d6ca97182d 0x15044af43c384a2) (w 0x80c4b243d580a2 0x108c55b87548407 0x102e02883d507c6 0x2bac0aa84570655)) (q (w 0x1e941908423003a 0x111c20583e30f06 0x1441dd83d50896 0x1e8c49886a480a3) (w 0x108c3f286e90c2a 0x1d1c5498ab68657 0x216c211832b07ab 0x292404c84d48657))) (q (q (w 0xb64332440b87b6 0x1584302839488af 0x108c42d87e50cc6 0x29621cac42307aa) (w 0xe54276846313e6 0xe5c337445f80a2 0x29b423186fd099e 0x161c13c845f13ba)) (q (w 0xe542768519167e 0xe745ed439580a2 0xe762a287810a8a 0x1dea22fc4630999) (w 0x18140f8877d073e 0xe74003839f8fca 0xdd4290842302aa 0x117e028839508be))))) (q (q (q (q (w 0x5de2488177097d 0x90a239c54515ed 0x2acc0bb807103a6 0x117c27a853108ea) (w 0x115c1ca805102aa 0x102e231840a88ef 0x9e423fc5451139 0x13f62a2878089d7)) (q (w 0x6fc2ca885303e2 0x2174038814f09d6 0xdd40aa839f0d96 0xe7e13c84230816) (w 0x1abc205c1d3097d 0xf6426a86fd060a 0x7c406d81128a0b 0x1c4282837509fa))) (q (q (w 0x22ec0aa802f014e 0x27741cf84ad08c6 0x11d429884f508ee 0x1441ca842308be) (w 0x44e056869c805f 0x7fa0f8c545000d 0xe5401784ed08c6 0x257a017c05104f2)) (q (w 0xaf20ffc02f10b6 0x12ac2054395842e 0x13d412184be873f 0x257c1ce80710a62) (w 0x100c3e28311073e 0xbc1dd85210846 0x7fe0ff805102aa 0x14427683bb14b1)))) (q (q (q (w 0x2772121c02f03fe 0xfec0288243108e 0x1ada017c02f03fe 0x2132028c74f1302) (w 0x1e92016c44d005a 0x150c3a341ff863a 0x53c33b42438f06 0x2d1c557431d8d02)) (q (w 0x5ce2118172873b 0xdd41ee4403805e 0xf7619086e906c2 0x1162205c3ef13a9) (w 0x1844206835d071e 0x15dc2b88853101e 0xdd44d1438f8ae6 0x49a206c3db07be))) (q (q (w 0x1f8c47d804701c2 0x25941ba832a808f 0x28a2070c46311fa 0x29fc5b28315054e) (w 0x150c39787350da2 0x1cec60280d90e82 0xdd403f41278846 0x1c5420683ad07c6)) (q (w 0xe3c59a80a7024e 0x150c0388c0501aa 0x1cb439c81550642 0xf1439d87350e82) (w 0x118c01784c10846 0x2f2203fc0e10a06 0x1e24392827f0086 0x24542078a7b0dd6)))))) (q (q (q (q (q (w 0x251c51383750dd2 0x20fc2e483e303fe 0x15944878ba110a6 0x29c20641278cce) (w 0x1d3c0388b7b0642 0x23e4487812707c6 0x49e177842302aa 0x11a0ffc98b12b1)) (q (w 0x24240ff802d0182 0x38403f81270402 0xf52016c4630896 0x289c5ce407f8846) (w 0x2b1c55b83f507e2 0x1b7c3bb87590d3a 0x159441f85c90e8e 0x69c25f40e18cce))) (q (q (w 0x2c15485150516 0x242449481ff180e 0x1c14070871d0402 0x111c1988349069a) (w 0x1ccc121807f0206 0x118c47e802d0f06 0x80a005c02f0846 0x1cfc29f846311fa)) (q (w 0xbc211873b0e82 0x209c3f0840e805b 0x1c4333866b10a6 0xd340bb81c102aa) (w 0xbbc56284470692 0x118c47e896506ea 0xb60058423005a 0x150400e85e90685)))) (q (q (q (w 0x1d040aa8321088e 0xf74341407f8e76 0x29ec1f18369014e 0x19ac407890f0cc6) (w 0x215c40140e180e2 0x2bac355832106ba 0x3842a087a50e56 0x74211815500e2)) (q (w 0x112c23188fd088e 0x22ec0b7401d8016 0x118c47e807f003a 0x2c225802f005a) (w 0x111c2a08218803b 0x743c1846311fa 0x2e22584230016 0x135200ec0ad1669))) (q (q (w 0x94c478402d873a 0xedc1dd894680ff 0x49e43e823081c3 0xf043e0890104e5) (w 0x1c2c34e41ff876e 0x8662a080068407 0x5cc27686910e75 0x1ccc0058423103a)) (q (w 0x3c2014173805e 0xaba121c00b02e6 0x285c40542738436 0x16d459a427f93ba) (w 0x1dec0a781130553 0x14602887468227 0x13542db80a713b1 0x1ba41ba853d060e))))) (q (q (q (q (w 0x26043d142ef8846 0x101c03f43158d8a 0x243c1ba89488657 0xfbc2ea43438dd2) (w 0x116403780690112 0x6f43fc8235090a 0x1f1c2d6807f0c2a 0xaf42e485cd0b9e)) (q (w 0x1c921c7c253029e 0x15d21d6c71d0686 0xe3c36781c10656 0x1b043cc8071029e) (w 0xc541a186eb0f12 0xa9444443159742 0x17342cb82b9037e 0x2cc25f848300fe))) (q (q (w 0xaa40e081c7016e 0x94c038814f071e 0x1aec3be87810ef6 0x14418a87770dbe) (w 0x216c0aa8ba1075a 0xd24198842308ae 0x118c4f98449069a 0x2b415440518016)) (q (w 0x53c09982a880ff 0x94c0aa81338f32 0xc541778112862b 0x211c42d844504a6) (w 0x44e0aa84630016 0x1bf42988b89097d 0xf8c34384cd09aa 0x243c0d6837506c6)))) (q (q (q (w 0x1e8c19086e90cc6 0x108c0aa81130f02 0x2cb4028884710b6 0x44e121800b08c6) (w 0x108c0898859121d 0x2214177411390b6 0x11143a584630e9e 0x44c38b874710b6)) (q (w 0x2f9a028c00b00a2 0xd340bb81d903a6 0x38459684490692 0x144005884708c6) (w 0xc8420641138486 0x92418b813307ae 0x12dc35782c102ea 0x14d427784cf0966))) (q (q (w 0x4ce2318b2d108e 0x245a089c4570225 0x28d41af4127824e 0x18442db85e5024e) (w 0x49e0388bed0c32 0x49c42e81330405 0x30c12483df05ce 0x12d425b80030582)) (q (w 0xb42658535100e 0x55403881e108c6 0x1c2c2a286a8805b 0xb04124890f10ba) (w 0xc441cf86af03b2 0x1c401683e30f5e 0x45442389dd02aa 0xa340f0828f147a)))))))) (q (q (q (q (q (q (q (w 0x118c59688ed01f6 0x2c02882430226 0xeec0ff402d8846 0xb4276824314b2) (w 0x2c016800f0016 0x1114423827e80a3 0x2c01684ed00a2 0x64c46d8028805b)) (q (w 0x14606e88fa8053 0x118c02b88fb01e2 0x30e016840300af 0x11c3f180510051) (w 0xa601684030186 0x15c5bf865f0019 0x100c100800b0052 0x118c53b400d805a))) (q (q (w 0x285c1a689688053 0xa439b817312ee 0x2c016800d09da 0x3c3d4400b805e) (w 0x123c4a2400d8a82 0x4e424782710de2 0x20ac2fb4029801e 0xbe46486a2805b)) (q (w 0xb2023c1fb1811 0xd82016c4ed1016 0x1c8a028c2ed0bce 0x15ca02bc76d112e) (w 0x16841af40c3935a 0xfc41fa85de81bb 0x99c568851c81e3 0x65c53040fb95ae)))) (q (q (q (w 0xd94213845a8227 0x4ce0548558824f 0x4e602f88a50221 0x5ce1d3808f0ba9) (w 0x10400c816114a5 0x43c0de81bb010e 0x8542bd859d0222 0x5d62e882bd0576)) (q (w 0x5de2e8859d1765 0x27d20d6c3bd1549 0xef429b41fb8a8e 0x80e05686a683ff) (w 0x362a2800d0f4d 0x1a5a10ac0a71061 0x26c43c40af815e 0xdc3a9409b81d6))) (q (q (w 0x29e441c89b681d7 0x9c61bf89108487 0x9fe1b8836f0cad 0x2cc4177c5491511) (w 0x22e438b43158a32 0x1d0c3a6874f0ea2 0xbba18bc5490e92 0xcae0a0813b027e)) (q (w 0x1d321a1c53511f1 0x15243a7434d8a92 0x25e2a4809686df 0x4421c7c5490e2d) (w 0x15243a843ad905e 0x9b413382ee876f 0x18cc25343d5862e 0xf762a4874887af))))) (q (q (q (q (w 0x26aa201c5490d6d 0x5408e82cf0706 0x6e41e5896700d2 0x167441688cf0fe6) (w 0x61c04b86310c5a 0x9e41ee885b0a06 0xbb41b783b708c2 0x13b43394015869a)) (q (w 0x23e440f85f9076e 0x1a65d2885b07c6 0x64c025c04b0105 0x13b42988a0a8107) (w 0xbbc1368804812f 0x213c266821d0142 0xbba050c85b11f2 0x2841ea438384da))) (q (q (w 0x216c281851b0492 0x28640e815508c6 0xee2025c04b100d 0x12ac0258a910706) (w 0x12e47c885b012e 0x17f42db85cb071d 0x24a40f083750796 0x924025884f099a)) (q (w 0x12ac04b851b0142 0x118c42d83e311f2 0x12e1a68ba505da 0xee406382150489) (w 0x4dc0b58083051e 0x20e1a68ba505da 0x7840638a23021d 0xa2c1478071012f)))) (q (q (q (w 0x118404182ef034e 0x135c2768517076e 0xf8c47c84bd0686 0x5541b7834d10b6) (w 0x25a400a40838096 0x12fc0e08083103a 0xfec5d280690096 0xb6416d82f70622)) (q (w 0x118c42d83e311f2 0x560aa836f069a 0x62403782e90ba9 0x233c0dc81bd0902) (w 0x18c4316837b0b3a 0x118419084970c82 0x1be41e85388097 0xcac3a1804b0e8e))) (q (q (w 0x5541b7834d07ba 0x70447c84a90662 0x53c09081ef0a92 0x125a025c155069a) (w 0x22c40de848106b2 0x191c321859d0fa2 0xe3c0a7804b098a 0xd3423081550ffe)) (q (w 0x207a025c1c106de 0x22c424b832100de 0x12c0f084c50c86 0xedc2548461097e) (w 0x13b4289851705ca 0x216c47c84d709ee 0x541b7834d0656 0x1a41dd8a1e8097)))))) (q (q (q (q (q (w 0xd0c2548a1705ca 0x216c47c80150096 0xdbc1a684630656 0x12fc2898534802b) (w 0x23e400a849f10b6 0x53c0f6863e8097 0x1a435a838e80d3 0x7040aa881d030e)) (q (w 0x1be1a683b708c2 0x6ec041c549172d 0x2e2426286470b3a 0x2860e0832b03c2) (w 0xdd45d283fb114d 0x130c5238319103e 0x2234467849d15f6 0x6e42ca8597116e))) (q (q (w 0x2843ff838f029e 0x135c0e081550656 0xedc230851709f2 0x127c025834309da) (w 0xd3442d88f9002a 0x5f41dc40a186de 0x13b428b806f0142 0xd0c27c836f09ae)) (q (w 0x216c00a849f0096 0x20c4a9406f91f2 0x1314323859d0af6 0x1bc3ff81e11712) (w 0x13b428b83b708c2 0x7041a184d709f2 0x55400a849f0096 0x216c47c834d06de)))) (q (q (q (w 0x90c40f40158656 0x23dc13f834d076e 0xd8c195885b11f2 0x2af41fc8ba5096a) (w 0xf8c19587af10b6 0xd2c29c404b802a 0x1ebc47c804b06e6 0x12e00a830d0656)) (q (w 0x2af447a84b50029 0x20c47c832b002a 0xa1a00ac1550096 0x4d2025c1a5033a) (w 0x7b411b406f842e 0x28637e85188107 0x14e209ac4a90645 0xe6a0b5c8f9087e))) (q (q (w 0x85627b81a59582 0x55210bc5490cf5 0x1c3425f424380e2 0x7540ed831484ff) (w 0x10ec172848d04fe 0x5442d832b087e 0x77c28f41db91f2 0x10ec172848d04fe)) (q (w 0x5442d832b087e 0x20720efc1db11f2 0x216c28183b9062e 0x205c5fa86b885d3) (w 0x33444688cf0ac2 0x16542cb859b014e 0x61c3f981390472 0xc362308243002a))))) (q (q (q (q (w 0x20741458097051d 0x147c12482e9061a 0x4f40d384ef09ae 0x5541a6846103be) (w 0xdbc1db84410486 0x123413f81c110aa 0xcac21f843b05ca 0x76c10b801510b6)) (q (w 0x30c4bd409791f2 0xf7c1ec80a706ea 0x1184409830f174a 0x21541db836f069a) (w 0x146426b830511f2 0x12341b18371042e 0xb9404b801510b6 0x23e421f843b0656))) (q (q (w 0xb6c0168a0a812f 0x216c04b88f905b2 0x5ac172402d802a 0x146417784f70956) (w 0x23e404b882b11c6 0x30e00a885b180e 0x203c1e889bb06c1 0x2ec2ba8577105a)) (q (w 0x31c4bf416b8d92 0x69e20b89990632 0xc64310801f0839 0xdbc230805108f6) (w 0x120c0d38391076e 0x5ac1c7802d0186 0x216c1e2834d05da 0x23e404b882b0486)))) (q (q (q (w 0xf7c3d8841c803f 0x44408780a7018e 0x191c321857b101e 0x14629b88f8805b) (w 0xd341ba8a5b06dd 0x13b41db8539026a 0x2e94016805109ae 0x90c42d8015003e)) (q (w 0xeb200fc8f9012e 0x216c00a8c070486 0x207c190836e805b 0xb42bb880f06c2) (w 0xd3400f824305da 0x215c1b0402d974a 0xdbc05683210222 0x204c173881f071e))) (q (q (w 0xb448084f713ce 0x2154603801f0486 0x23e442d8015091e 0x14658182ee805b) (w 0x14447c8b310a6d 0x100a028c02d11f2 0x146204bc81f019e 0xdba061c85b002a)) (q (w 0x25e4ee8097180a 0x216c47c80c3091a 0x7c40f832b0486 0x25a061c0510846) (w 0x7c40f832b0486 0x25e47c80510846 0x2e945028aa904fd 0xd34230864506fe))))))) (q (q (q (q (q (q (w 0x13e417784d7002a 0x25c24683b7005a 0x216c47c80c309da 0x36c40e80c70642) (w 0x144211836f180a 0x5600f881f0486 0x2d0439c8a7f0e29 0xb61bf83d0803f)) (q (w 0x92028c42308b5 0x15840864025828a 0x30e2fd83d0812f 0x199a067c0150fc9) (w 0xd641e8416b94be 0x19aa085c4130216 0x10a422c41a791ca 0x77e44882bc83b7))) (q (q (w 0xb0210bc26f09e1 0x22444c442e984de 0x20bc15442ef8e36 0x78e0f182308553) (w 0x78a154c2a90e35 0x2242aa41e383c2 0xc361088554860b 0x26c2187c9230a69)) (q (w 0x8a45b4431182ce 0xc5e0638b48862b 0x2b7a0efc1df0e35 0x1a6c12880f1130e) (w 0x1d5c36d87690866 0x231c3eb432b8e36 0x1c0c0e3832b0eea 0xbbc211876b157a)))) (q (q (q (w 0x1f3c33185650b92 0x3c3eb42ef86c6 0x1ae407480788657 0x1dd421484370ece) (w 0x108c17787450656 0xd8c02e86630f9e 0x18c53f876c80f3 0x1c6c0e081dd0cfa)) (q (w 0xc5c14742ef8e06 0x18744ad431782fa 0x39a195c7710ede 0xee2073c8810962) (w 0x1d9c0738343827a 0x126424b817d0642 0x1dbc230805d093e 0x19ac45887710eda))) (q (q (w 0xbbc0ef874481cf 0x120c07384bf0382 0x1c6c381876d0656 0x1532073c5650b92) (w 0x18c0be867d061e 0x70425b8a7f0372 0x10720efc76d029e 0xd4c3b3861b0b72)) (q (w 0x125c18c83590642 0x39c0ef84bf093e 0x1dbc3e9846100ba 0xcac2418771029e) (w 0x167438d87030eda 0x19ac458853d0af6 0x18c18b837881cf 0x15ec07380790cfa))))) (q (q (q (q (w 0x1c6c02e876d0a7a 0x15143b940638e06 0x542a08775001e 0x15145c8406380c6) (w 0x76416082490fae 0x1e600787730dba 0x3c073c87314d5 0x134403a8a8e83bf)) (q (w 0x7f427a828d0a6e 0x17403181df00f2 0x1e619081a680eb 0x92441d848f1655) (w 0x1bd20d3c07500c6 0x5402e871b03c6 0x2cb40a786dd034e 0x1c6c38184630eda))) (q (q (w 0x69e03a805d00c6 0xa3426a809d11a5 0xbbe55e84be83c7 0x14340e0867d0906) (w 0x172432982bd10ea 0x78c0f082310b5a 0x20ec231876d029e 0x135c27987030ee6)) (q (w 0x12ac27789690a72 0x18c3b5871b034e 0x1d43a2801500ba 0x1c6c417823680bb) (w 0x1dd42a0853c80c7 0x8ac59a405d80ba 0x1c6c0a780630552 0x17602e857b0b6e)))) (q (q (q (w 0x7f4031c13d0de9 0x1c0c02e876c80eb 0x4c0c1888680bb 0x24b40878287007a) (w 0x199c40c87e50ac2 0xf941f385de807b 0x7f6007872a834f 0x210a154c4d91281)) (q (w 0x199a187c36b06da 0x94c3964317802a 0x7b449e432b8e7e 0x19c412b86868697) (w 0x1e840c38a62869b 0x118433643538e7a 0x5be0bd816e86b3 0x5ee0aa801500e5))) (q (q (w 0xb21b5c01514f5 0x285c062402d85da 0x8040b7817a818b 0x5ee53a877c82df) (w 0x29d4360436d8efe 0x131c1bf836c86df 0x2cd442b88cc86db 0x9b424784fe86e7)) (q (w 0x7e60fc82010d5e 0x2bba1c1c0710ad5 0x9a41328af703e2 0x9962a2861283e3) (w 0x140c1358a5d1729 0x29c5d4824084d3 0xe462148b84871f 0x2c61f580b1079d)))))) (q (q (q (q (q (w 0x4e601a81390d11 0x11ca1cdcac50959 0x3c32f87b507a6 0xe3e1c7892c875b) (w 0x2a0b7c16f0489 0x14e447d81e3082a 0x8044be89090956 0x1d341ac875083c7)) (q (w 0x2cf2100c0150e9e 0x11621acc2db09ee 0x1341e543b787d2 0x1984033806d06ae) (w 0x5bc11f43bb973e 0x724177868282df 0x360068014847f 0x24fa177c4ed0999))) (q (q (w 0x10fc4e843cb8a82 0x3be00280ee87a3 0x76a1e9c5431435 0x9ac0f841db8a82) (w 0xeb61d6801483e3 0xda1acc2e306b1 0x2404d40378a8a 0x38616d80e08137)) (q (w 0xc42075c01501d5 0x150449d42db88d2 0x5ce16781728623 0x8fa026c2cf0099) (w 0x15241a2423f8382 0x8562898214859f 0xd1615980150575 0xaa201bc503006d)))) (q (q (q (w 0x1e2c11f42a98a7e 0x8562768214847f 0x292a1eac46908f9 0x18ac0df43d98542) (w 0x151425643dd8936 0x101e5a985ec8807 0xc841ae845305d5 0xb02175c40700e2)) (q (w 0x7c61cd84ab03e2 0x1e8c1758c0f0f01 0x12b41d6873f0e22 0x299a0f8c1f10736) (w 0x118456187ff093e 0x165437d88b70f4e 0x74c0ec81bb15ee 0x2e1c0f881c1057e))) (q (q (w 0x13ac388879d075a 0x118c3d184ad0e7e 0x168c0e741bb8736 0x84414f81490afe) (w 0x209c1438289037e 0x8e42b985771032 0x1b14066807113e2 0x13ac0dd8077022a)) (q (w 0x1e4437982b30e7e 0xe6c25683ad0f3a 0x118c0f141bb8e22 0x15457b41e389f6) (w 0xe6c0dd88bb03c6 0x211c5f340558806 0x78e0a2816e8377 0x1520f8c26900a9))))) (q (q (q (q (w 0x7045074239941e 0x29c0b781451666 0x3c57f81f90482 0x154135850314ba) (w 0x9ac3ff41f982aa 0x2b9c3cf424180aa 0x11c0eb800d0906 0x140c3d28241047a)) (q (w 0x6f42cb88cf04d6 0x7640f8821900e2 0x70402a800f03a6 0x1e11c8007028a) (w 0xb040e081dd0271 0x8641358245014e 0x1c0fc8055001e 0xdb442f400782aa))) (q (q (w 0x33a023c16b111a 0x2b438e40558ac2 0xc40a141398d3a 0x75e13a8a6a8287) (w 0x13520f8c9d105c9 0x252a0fcc397040a 0xe944ea4219942e 0x8f619587148473)) (q (w 0x1f32120c0710e15 0x9445b94269802a 0xb6a135c2990d3a 0x97415e429f8dda) (w 0x614003805c857f 0x11741b38b54830b 0x68c2a942db88b2 0xae40b2852f144e)))) (q (q (q (w 0xbfc0d042eb8576 0x7c64ee81f08343 0xf8c1f48b110309 0x82e428820a8657) (w 0x5aa1b6cbc50e39 0x9c61bf82711386 0xae422d81a108b1 0x15b42e486110576)) (q (w 0x68614b85730ae2 0x116c4bc83e7173d 0xe6e0028a9e872f 0x125a1d6c4c113ad) (w 0x11f2201c3330676 0x274a203c16902c2 0x8a4328440f8886 0x15944608a630b92))) (q (q (w 0x1ce220ac299030e 0x1c9221bc73b08c2 0x61c3ef443b954e 0x111e314848a8887) (w 0x8a225c591031d 0xbc42ea40238726 0xe141bd8afb0082 0x2aec1b0840305f2)) (q (w 0xc8454e86e908c2 0x181433588b1101e 0x1bc48643858fca 0x114e02f8174889b) (w 0x114a22fc7610d0a 0x2c1c3b444538392 0x11b423387770f1a 0x11e023866688ef))))))))) (q (q (q (q (q (q (q (q (w 0x1dea229c4530a79 0x7040d7449d923e 0x15045ed41af857a 0xaa256c0150a8a) (w 0x2bec375402b9832 0x2682258c11f0246 0x1bbc2ad898704b2 0x28bc5b744bd8f1a)) (q (w 0x1c9c1018a7a899b 0x36387800d000e 0x1c9a101c53f1275 0x3413444cf94fa) (w 0xec4180829e84d3 0x1f2c3ea821b033e 0x117419c89a11312 0x1d84377826908b2))) (q (q (w 0x9863a88261002a 0x982134c3f7001a 0x1a9a130c6a707ee 0x110458a426984d2) (w 0x28c415f855a853f 0x1bbc4628a270946 0x54387878d0ec2 0x44a15fc00d0ea2)) (q (w 0x147c50c855b091e 0x1bbc124825d04b2 0x13c08241138f1a 0x2c5416c80a5065e) (w 0x3a422081f1024a 0xd6410682a50d86 0x44c4d089891462 0x17643d082bf0f52)))) (q (q (q (w 0x20fc2e4836501e2 0x198c1f183f107ea 0x1bbc48786670aca 0x1c3c3c7878d0ec2) (w 0x343a886a7002a 0x1dc2027c2690f4e 0x1d44353804f1572 0x44c3d4404f801a)) (q (w 0x176451882bf057a 0x1e343b086ef01e2 0x343a880150e1e 0xfd41f883e30f4e) (w 0xccc19d849a820b 0x28bc3d08187020a 0x198c458883f0b92 0x243c33586670aca))) (q (q (w 0x54387804f0e7a 0x9a400687510d4e 0xb9c03983de809f 0x1f942f5870f06be) (w 0x1c3c038800d002a 0xf8c56a84510ee2 0x51407d4073809e 0xaf41a987270492)) (q (w 0x14f42e88751158e 0x3ee387800d002a 0x2982082c2b50b75 0xf4c3d48bef1606) (w 0x1e343938c07020a 0xfc24d41138ea2 0x7ac00982c914d2 0xde411a83d316d2))))) (q (q (q (q (w 0x44c128814f0462 0x71c2be879b0c4a 0x1e3437780fb0386 0x233c2b185b70f4e) (w 0x9e433588b1104a 0x174451787a1030e 0x543a8870f0a7a 0x27443d440fb801a)) (q (w 0x412089c75107a6 0x70c0e3811304a2 0x158c2e887510f1a 0x61c00680150a7a) (w 0x1ea2082c70f0f42 0xaec50e886303e2 0xfe450b83fb020a 0x14f42e887510f1e))) (q (q (w 0x44e13c800d002a 0x5143d488b50a6d 0xd4c50e87270492 0x17443a88ac7057a) (w 0x1c3c00680150a7a 0x6b450542bb84f2 0xa641e183d2835b 0x71c08281ad0f52)) (q (w 0x3ec08982bb0386 0x1d443d3878d030e 0x14f42b185d10f42 0x3ee387800d002a) (w 0x1e343b084bd05b5 0x1f9430a8751002a 0x1c3c0e381c3002a 0x133a082c00d0ea2)))) (q (q (q (w 0xdd450087710432 0x123c25f81350952 0x1ea40b18b0314c2 0x1e3c0e0879b020a) (w 0xd8c3f285fb0f4e 0x1c3c00680150f9e 0x940b741058846 0x2b1c15e87270492)) (q (w 0xce407d873d020a 0x13c21180730f9e 0x9a43d386a70ea2 0x5429e859d0ba2) (w 0x1e2012c70f001a 0xabc10882310362 0x2b1c4d081c3038e 0x127c3d0853d0b6e))) (q (q (w 0x1e3437782790a72 0x10a43d4842b0846 0x543a8870f04a2 0x54168404f801a) (w 0x13e027873d001a 0x156c0a782110461 0x70c0e385df0f36 0xfc41fa855d06ca)) (q (w 0x20943318ac71342 0x1e343b086ef121e 0x1d44353870f04a2 0x1dfc027800d002a) (w 0x3c2027c0250d4e 0x12fa039c1db130e 0x272207dc4ab1322 0xd8c55e866309ee)))))) (q (q (q (q (q (w 0x71c03987a901f6 0xaf456f8a610382 0x1bbc124826704da 0x1c3c3c7878d0ec2) (w 0x17243f286150ea2 0x1ce00680150aca 0xfc456a83f516b1 0x1e8422c86e91576)) (q (w 0x298425585390846 0x185409386050f1a 0x1dfc00680150fca 0x2bb207dc6a7004a) (w 0x1e43b8848b0362 0x160c24f82190c4a 0xd9c3cd84bf13a2 0x1f3c55e8423084a))) (q (q (w 0xf8c3d084f7121e 0x1d842478c070a36 0x2094467878f0f1a 0x543f28615024e) (w 0x1c3c0e381c10f4e 0xaba03cc00d0ea2 0x243c3d0842b0fce 0x8345f782c907c6)) (q (w 0x1e34377807901f6 0x1e9c039866b1162 0x1f9430a812704c2 0x1dfc0278727002a) (w 0x70c3d486a7004a 0x343a8870f038e 0x1f3c21289f880f3 0x28c42ad80f1121e)))) (q (q (q (w 0x71c03c82b904b2 0x1e343b086ef0386 0x185409385650b92 0x1d44353870f0fca) (w 0x3400a80250efe 0x1cf40f181b880f3 0x1d4438782950336 0xd9c2ef40fb801a)) (q (w 0x3c448787cf084a 0x4163f28615024e 0x1c3c0e180fb0f75 0x5433588270ea2) (w 0x261c03c40fb801a 0x156c12c82bd15be 0x4142b285c90dde 0x1cc07d87610f1a))) (q (q (w 0x543f28615024e 0x1c9c13087a70efe 0x1d443538025009e 0x9744c44025801a) (w 0x543878025038e 0x9600687510d4e 0x1e34377845f0a79 0x1d4434281c9002a)) (q (w 0x36012870f001a 0x354496808b0825 0x25b2012c7e50c0a 0x108420d83190846) (w 0x18440288416809f 0x43c31e85710632 0x14e2027c04f018e 0x9f4119405193ee))))) (q (q (q (q (w 0x14f42db80ad125a 0xe0405a810a80e7 0x3ee21181fa80f3 0x2682085c13301e1) (w 0xacc00a892d010a 0x5428389a0810b 0xc6448d41138566 0x7a41be84c88267)) (q (w 0x18cc31a854b0b1e 0x68c0b384a70592 0x298c17e803f002e 0x14f42ce8ae7037e) (w 0x199c446866b0fa2 0x5e23089e1066e 0x2a6a09ac06f07a5 0x1bc4d041ad8bd2))) (q (q (w 0x26fc1e941b9802a 0xe6428f41e38532 0x18406e897a83d3 0x1094213884281bb) (w 0x29940d8828283f7 0x61c537421983da 0x986527800c84bb 0x1aac2a2800f0d51)) (q (w 0x1c0ef42678a82 0x5f42ae8bd484d3 0x53c088856b0aea 0x1c417411180e2) (w 0x5543658a7a84db 0x17f42bd801c8573 0x55415c82ed079e 0x1c02e800f0fae)))) (q (q (q (w 0x444351401d84da 0x761368155003a 0x9b402e87d71271 0x74391800f10ba) (w 0xfb43c0401d800e 0x3c23f41118d3a 0x9b42a0803484db 0x794444426d802a)) (q (w 0x8cc0a3814d03de 0x150437c414d846a 0x3c1898b710573 0x6ea15dc0150f6a) (w 0xb0c1628a9102e2 0x543da82bb158a 0x1c2a0b8c17d04da 0x17c136817d10fe))) (q (q (w 0xaee57e8bc28377 0xa2c14782c103b2 0x5c40be8793158a 0x924535825700ee) (w 0xaf60dd801504da 0x53c15fc5410f3d 0xb040e0855f058b 0x6ec12482bd001e)) (q (w 0x1d9202fc05f002a 0x6ee00a800f0a82 0xaf616582cd1199 0x15f2165c5410f29) (w 0x5a45b48625041e 0x53c4ad8461046e 0x47c006814d0f3e 0xb2c28184ad0302))))))) (q (q (q (q (q (q (w 0x520a6c015001e 0x17e02f816984ce 0x92416081dd0699 0x4342ba855d0466) (w 0xa3c00781e1018e 0x532133c0150516 0x15740dd81030a82 0x73c5994103919e)) (q (w 0xae40ae857f0b46 0x8dc10784630206 0xacc53582c5046a 0x12b40c0811f002a) (w 0x17c13382cb158a 0x17e2ae817d04da 0x17c124887f0465 0x17e0be826d0aba))) (q (q (w 0x17e02f85751669 0x1c42e854103f9 0x15043554103802a 0x7640ee82ba829b) (w 0xa3c1458a6b0582 0x43a0ddc015108e 0x53c03882311066 0x31c0dd82490d96)) (q (w 0xa2c147800f03c2 0x40c02f80ad029a 0x1a5400a817d02e2 0x61c081805f015a) (w 0x188c5b4405f895a 0x1f7c3db895a8207 0x1c2a0872a829b 0x23cc0a64171802a)))) (q (q (q (w 0x3425c8216829b 0x88415f8171029a 0x70456282b904de 0x53600a81d303b2) (w 0x3c42e80ad02d1 0x12b40a68015000e 0x53c36541bb80be 0x3c42e81bb0b62)) (q (w 0x17c00384ad029a 0x53600a81c103c2 0x8c20ddc00711d9 0x2174365814f0b66) (w 0x17c0078015000e 0x54160824903c2 0x9040b841dd829a 0x54160824902d2))) (q (q (w 0x5360ee814d03c2 0x5a20eec5450e7d 0x1fe160824900fe 0x17c15f814f0705) (w 0x5a60b88169015a 0x2a1a0b8c4d50019 0x76403f42178982 0x3c42e86cb029e)) (q (w 0x1fe0b48015000e 0x9061ba87d71401 0x11840df862b0931 0x88c13a4267829e) (w 0x1c25d84b50582 0x5a400a800f00fe 0x13d412084d28447 0x2904241839f08e6))))) (q (q (q (q (w 0x233c27e8a4f00ba 0x342cb8321105a 0x53c13381bf07ba 0x53402f84630d96) (w 0x1fc003885d095a 0x88c0b48015001e 0x1bd403481dc8447 0x1b2c230853509ae)) (q (w 0x1c42e84ad029a 0x2894006805f0382 0x88c24f81d308e6 0x54007807f00e2) (w 0x2b84239405f82d2 0x5400781a90a6a 0x39c23940698982 0x17c034800d144a))) (q (q (w 0x1fc0388223093e 0x540b4800f000e 0x17e0038ae4802b 0x1a614d81e70509) (w 0x1fe14380970b7d 0x55204bcae30019 0x39e29e8015802a 0x21a20a6c39b0019)) (q (w 0x542bc4169802a 0x88e00a8a7a83bb 0xa8a120c0150fc9 0x35403c42678346) (w 0xfdc456899280f3 0xe4c006426d802a 0x9d63fa800c84df 0x822143c015056d)))) (q (q (q (w 0x5422e42098982 0xa6e00a84588517 0x143a15bc4ed0019 0x5428842b9802a) (w 0xafe00a850a8577 0x32162c0150a19 0x5429442cb8996 0xb4600a852a859b)) (q (w 0x14b216cc01508b5 0x8140064313802a 0xcee26088a8840b 0x23ba1a6c0151115) (w 0x5448743538982 0xd7e47f800c86b3 0x24aa1bec9650019 0x542e94381802a))) (q (q (w 0xe4e4f9800c8707 0x15921ccc0150cb5 0x543e5439b802a 0xf7600a88248787) (w 0x19aa1f6c0150ccd 0x5437443f1802a 0xfde47e800c87eb 0x3220bc0151259)) (q (w 0x17fc00644598f5a 0x117626f800c88b7 0x32140c0150501 0x542c9445f9472) (w 0x11fe52a800c88e7 0x320b6c4c102d9 0x1304508448b94a2 0x12a600a87ce8937)))))) (q (q (q (q (q (w 0x1f4a040c0810019 0x5420f44ad802a 0x12d6427800c883f 0x3225ccb110019) (w 0x5433144bb961e 0x132e2608796897b 0x32267c4c109f5 0x25a400644d19252)) (q (w 0x1356595800c89a7 0x16f226fcb1f0019 0x5459744eb802a 0x6560ca800c89db) (w 0x32277cb1b0019 0x2cb400644f1948a 0x13d600a8b1c89e7 0x230227ccb090019))) (q (q (w 0xcf400644fb802a 0x13a600a84e8867b 0x2e1227ec01514c5 0x545d844ff802a) (w 0x142600a88748a0b 0x24ca285c01514fd 0x540e5450d802a 0x102600a84088397)) (q (w 0xeca1dcc4c10771 0x130416343b3802a 0x3ce26080f2858f 0x1f520d4c4c10351) (w 0x5448c450f802a 0x145600a89348a23 0xe8228cc4c11125 0x5402443a18982)))) (q (q (q (w 0x27604e800c8093 0xde2005c00b0019 0x541ca4379802a 0x146e3e4800c872b) (w 0xa228ec0151221 0x5409340298982 0x5d600a8174824f 0x5da293c0151311)) (q (w 0x5400f4177802a 0x69626081a4803f 0x1b92177c2ef0019 0x541a54529802a) (w 0xf600a803c8697 0x24e2295c015171d 0x544f0452d802a 0x14c647d800c8a5f))) (q (q (w 0xeda03ac0750019 0x5449b43b7802a 0xe4600a83908a7b 0x8021c7c015071d) (w 0x13044e542018982 0x5ae00a816a8a7f 0xf622a0c84b0019 0x13041a143d9802a)) (q (w 0x150e00a87fc8687 0xb6a2a2c0150fb9 0xcac00642db802a 0xe5e00a83968657) (w 0x6820fcc1f90019 0x5417541a1802a 0x9c600a827085d7 0x322a3c0150add))))) (q (q (q (q (w 0x54229440f881e 0x152600a8bac88a7 0x2d8a1c2c0150709 0x54023454d802a) (w 0x130423b40478982 0x41600a810488ef 0x6ba260c0150999 0xac00641af802a)) (q (w 0x105600a84148057 0x32039c01500e5 0x54027400d8046 0x9600a80248047) (w 0x6b200bc015002d 0x540f1404f802a 0x5600a825c835b 0xb620f1c26f10f1))) (q (q (w 0x94434a425d86c6 0xfc42308b5a899b 0x157e1cd85c88aab 0x79c273821b02d5) (w 0xd622b2c0e70ac6 0x7b4100456b8846 0x256c38b456d8e2e 0x150a2b7c74d0e9e)) (q (w 0xc44395457583da 0x15e61f1856a8aef 0x58c0928209095d 0xd62092c721142e) (w 0xf8c092871d0856 0xf8c2bb86b30af2 0xf8c1ac41258d66 0x1acc1f18202895f)))) (q (q (q (w 0x88403142038e52 0x80c39585370676 0xd62031c579024a 0x49639583e3139a) (w 0xacc3908a170371 0x18c38a86b3052e 0x1acc1f183108407 0x2d82092c203024a)) (q (w 0x125c0c184dd0dda 0x1c8c21d855513fe 0xf7443b88cf0d9a 0xb5c2f883f11162) (w 0x12a41e287190e3e 0x80e39282f707c6 0x26d410181ff05c9 0x10d42188539093e))) (q (q (w 0xd6439584230856 0xf8c39087290622 0x18e35980630e2a 0x1c5c1f1831103f9) (w 0x18e03186b3024a 0x1b3438f831f0775 0x17ec14584350e32 0x1ca407382410af6)) (q (w 0xf8c359806300ba 0x1c8c21d8ab4824b 0x17438f83dd119e 0x1764313850300c6) (w 0x10d438c871f06ce 0xf8c14581250862 0x20bc29640638d66 0xe6c30841258e46)))))))) (q (q (q (q (q (q (w 0xa32031c4af00c6 0x25405281fd843e 0xed403180e90202 0xf8c2268728812b) (w 0x18c04a8abe83ff 0x271204ac3e30ad6 0xb7c4da805302c6 0x29411285368407)) (q (w 0x18c0498107077e 0x29607e81fc8127 0x31c20b80a702b5 0x28c29f80a50202) (w 0x18c04a83ff0126 0x108c29b83bd0676 0x24c1018a168127 0x17403187210846))) (q (q (w 0x25438e86930812 0x2712049c3e306b2 0x111429c816306a2 0x112051ca1707f2) (w 0x14dc19d8225027a 0x24c05189b50af2 0x102402e80630e42 0x5e404a871d0d26)) (q (w 0x1161f180950e3a 0xb0c12488a30785 0x924161409387c6 0x1c5c049872b121a) (w 0xaea04ac72907c6 0xacc329872900de 0x149a051c39b07c6 0x141c2ef8295131a)))) (q (q (q (w 0x29626d84dd0226 0x177c1d3843b083d 0x1c64366871f0ab6 0xd140e1815481fb) (w 0x96c12f80fd052a 0x28c18080a50786 0x2544bc83590672 0x1ca41cd85c90c22)) (q (w 0xf8c38c86cd0e3e 0x1162bc80450e2a 0x2e8a04ac82f0445 0x1a1c0d383450396) (w 0x1e4437986c50ea6 0xd642e483e90ec6 0xfa41ac40a38736 0x1a1c229875281fb))) (q (q (w 0x3f43b187910de6 0x108c0ea81d302aa 0xda40e488148203 0x1aa2083c687170e) (w 0x290430f85fb0162 0x41c1b884bf0906 0x1e740eb82ed0ea6 0x17409b813d0e22)) (q (w 0x40407e84ab044e 0x20f4211822700ba 0x20a41ca40b1827e 0x5540e081911136) (w 0x29c1cf84bf03c2 0xc1c27c84ef04c2 0x20f423180b104de 0x10fc255813f044e))))) (q (q (q (q (w 0x12ac26984ab0a72 0x19ec12481ae8163 0x75449081ab0a3e 0x12f41b18369097e) (w 0x123409f8137027a 0x20f407ec0e70ba2 0x6a4255813f0846 0xf8c14d41018162)) (q (w 0xe6c30884230202 0x41e1b8899a8203 0x133c25581010a71 0x123408340b18162) (w 0x3c25580fc8203 0x2c0c211813f13ba 0x3f65818423095e 0x9b434b4113899e))) (q (q (w 0x120c12e84be82b7 0x56c12982c50a8e 0xf741cd87c30c22 0x14d426b85390846) (w 0x290402e415b8956 0x89c083800b0906 0x92c22182ae820f 0x1a1c28481c90396)) (q (w 0x167446781070a56 0x7c407383dd0ba2 0x1bcc3a987a30f3a 0x14840aa815b0f22) (w 0x2c40cb813f044e 0x14e420780fd01ea 0xfc207ec4ab0226 0x9a407e41078fa2)))) (q (q (q (w 0x44e11381de81fb 0x192c314831501f1 0x92c12785810ab6 0x58e0e38b6a82b7) (w 0x5540a783d5029e 0xf7446781970a4e 0x56c11483d482f3 0x131409081e502f2)) (q (w 0x65c290853509ae 0xf7443b88cf0956 0x144c10a86fc82f3 0x13f411f848d0323) (w 0xd0c138817d00ba 0x135c27b8155029e 0x1df429c85350846 0x89c0bc8461086e))) (q (q (w 0x5e605885030956 0x1d3c57d817d0771 0x1d1c396874f08c2 0x22c409e822702f2) (w 0x4f6058811307e2 0x9c425f819100b9 0x14443408101157a 0x108c3bd813f0a8e)) (q (w 0x14d427b84d70a72 0x94435141798956 0x1ce43a6815502f2 0x44c11384cf027a) (w 0xa5c1d9413d8162 0x5e622a86bf0e9a 0x47c3bb8a7302b5 0x22cc141825301a2)))))) (q (q (q (q (q (w 0x65c29082970a52 0x39c2b185d103da 0x5e41ee8877119e 0x2c407e8113027a) (w 0x14d426b856c81a3 0x44c255822701a2 0x135c1b740d1827a 0x5e406884ab0a6a)) (q (w 0x4f40f683dd10ee 0x346058811301fa 0x65c00580a300b9 0x89c0e083310846) (w 0xd24248811303aa 0x4dc29a83c10892 0x3f429c80b108ae 0x28e06884ab09a6))) (q (q (w 0x98404e809909e1 0x137c1d7409988fe 0x92403782c1051e 0xf8c50b872904ca) (w 0x1c8404c84bb09ae 0x106c21188d508c6 0x2e2403e409d84de 0x2c639083690cee)) (q (w 0x814137809d155d 0x1c84231809904c2 0xbbc4da8322813b 0xf2a068c26f08b2) (w 0x31c068872b0caa 0x29c55f841b0d66 0x11641f1826f07c2 0x462068c7210132)))) (q (q (q (w 0x240c03d807d15b6 0x29c02d83e10042 0x18442b8810d021e 0xd3c25c83e30536) (w 0x3b422780810692 0x9bc04e80c701d2 0x108c39080990916 0x15ec4d9405b87ee)) (q (w 0xa6c21f8619060e 0x20425c83e300b6 0x1c8404c826f01da 0x16e04e80c70846) (w 0xb941a380b10701 0x841f1845f0682 0x20400684b905e6 0x34418c80ed05ce))) (q (q (w 0x26402d851b0836 0x9bc39082610916 0x16e417802188c6 0x285c1f1812500b9) (w 0x45451a407b8e42 0x12a403180930103 0x1ec39483590846 0xf8c38e896b0e56)) (q (w 0xc0405282728127 0x143c1e18167033e 0x1a4c0378395169e 0x172439480930e2e) (w 0x12a403d896b084e 0xf8c38e83590736 0x3d438c86cd0e3e 0xc04305409380c6))))) (q (q (w 0x7fc037834d0a1e 0x18c07a87190e3e 0x12a419c83dd0f86 0x20439483e306b2) (w 0x24c2028063008a 0x1161f184a900f6 0x11144e8407b936a 0x18e395804500c6)) (q (w 0x140c39285230e45 0xf7443b88cf00f6 0x189c21d83ed116e 0xd9c16b85f1169a) (w 0x10bc38f84a912d6 0xcc403183e306b2 0x22c719008a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1581239),(5,121510666362994),(6,986406525491798130),(7,16980582593),(10,2535566149850446600698311792255010),(11,1382802750310584181911351040286974821047517218),(14,139102583791803),(15,11142671190110039826446),(16,986406528108871734),(17,120410616758286),(18,6107512851),(20,136902151053427),(21,76171477238713925323776114),(22,12618090917005437362198),(23,157237008588847),(24,1135026965348057115),(25,117660227149882),(26,1135009369000632363),(27,12282019961),(28,13355960682153648021546),(30,17780452848009836217045239751548026898),(34,119309226369078),(35,981848498159411250),(36,136351724028038),(37,1414190210337841178),(38,2332724718724998253256490438705158),(39,58829979648070),(40,139102986526891),(42,2351296),(43,7896026174758721044494),(45,986388381603119127),(46,14362787926),(47,106115354804247),(52,11585073224685896048666),(55,136352328237113),(57,274752016621166617),(58,12550840434),(60,12766687287315840819219),(63,270248416054034454),(65,11437499272096353927190),(66,292766415130648598),(74,14362787887),(75,9298276030114096889970),(76,68917110632761708053446770),(77,120409073836179),(80,1121530462131118290),(81,16979959863),(87,105558955261975),(97,1932092074401251350),(98,75264044963701557141061766),(100,15089733908563463725062),(103,3506368),(110,12323713189493093302289),(111,1825580289944514897476308764278790),(112,14832820437),(113,120960977617035),(114,1116958686003912803),(115,432),(117,1116998272986169408),(119,120410953146515),(120,15052993573043099418649),(121,7785422317698141044851),(123,1558295504352665629),(124,921139219441970303187357696050),(125,9334597487985141751864),(127,8120926233),(128,1121526063077630097),(129,117279012911864392695742502),(130,1837523629655998489),(131,359),(133,2028461336664185536115473922473990),(136,1117012560395837527),(141,15637995654),(147,23623065677),(148,98416089710726),(149,124804368777350),(152,14905419600110310195234),(153,7505387883296789250697935456788507),(154,96723216019022086316499003),(156,119858981978135),(161,12766281925972357775452),(166,118207567519858),(170,46),(171,10847144907794660253702),(172,10847144912192706764806),(173,33801217365467661710456948560858443338369357676578),(177,3991996743188942522144407684479892077878231074),(180,180238),(181,63779392602162),(182,6863013036624933077107),(183,1121499123901980838),(184,124258908258418),(185,2028471242300489109506482273075206),(186,1072086299601892661888882589710),(187,130872972157190267312922638),(189,111833681617250121631350834),(191,950361788171845811),(194,14362820694),(198,10994520702001000833034),(199,10994736881380184383498),(201,11544125578),(202,1049459124130234482),(208,5821299172063615601848455277027354),(210,8043753310219270684787),(211,15052993573043837698114),(212,139101174341747),(214,940931153109909574209830920251),(220,1116998272918495292),(221,136352395329696),(230,247603725700719154157431570448),(232,15369420823),(237,193522435842136),(238,385050),(241,986406526230020210),(244,9187523502580646174871),(249,11289668611578937106450),(250,11289920813158069854226),(251,282270278373146871828672757766),(252,1017931725836279922),(253,14315123812294747291714),(256,864754907847589938),(259,11437526317883373985814),(260,819754100241612915),(261,119859250954267),(267,1139547061005746291),(268,6369444173129812637842476311650351),(273,385046),(284,282280555386464868729455443986),(285,193522167414857),(286,9150449853955188408377),(288,428),(289,15),(304,1017933926738837618),(305,614054529363309102598229131288),(307,32947139636544433706827810),(309,8043343415573171626039),(311,120410953375858),(314,842271545871089778),(315,1139531116342124698),(319,76473745614130626738913456),(320,517970588104065111),(323,1441187618913452080),(328,7017998479299053705291418459914246),(333,23623073880),(335,1139531115805499549),(337,32947139636544433371283490),(340,563016481593196636),(343,2515266397298923014271456770277404),(347,139104933027954),(348,1693419988130136120),(350,22414909487),(351,1693419988130267224),(354,1693419988130267192),(355,6863017558368784285811),(356,37480722140563735033741346),(357,134704335839346),(358,1711436585663037532),(359,563016480049340476),(360,1711436585663037500),(364,23623073872),(365,15054128499942016876610),(372,136902151151792),(373,7870515857365382719099762832277538),(375,1139547610090717298),(386,2312442300355490579888528234397719),(388,116006866083914),(389,62871485216827956612153484),(390,2312442301262406305528384630046738),(391,14315123807346273828881),(393,1711436585662906428),(395,3408064),(397,247615514018863101733507317766),(398,819734300173066256),(399,23623311433),(401,120960977617100),(403,1558304301049856011),(404,12175328519691929477130),(405,8080511648040630501465),(406,66524816007216),(414,139104932823154),(418,175926223011888),(421,517946396431958042),(425,9298280537014675341427),(428,753752),(429,67797402372312751034125638329052971018),(431,1017933926604423282),(437,12885286934),(438,981886985562406939),(441,40686628233238),(443,100065692762251),(444,463901001343385614),(446,9298276030116244635762),(449,30790016974870),(450,2332742054721878788405403396096014),(451,12470404365078758055954),(452,12470512451469814947858),(453,12470512453668838203410),(455,828762940777127962),(456,68725584355387),(457,1139534964968824946),(459,1010265461218737063579445895197),(460,409875400350056518),(461,413),(462,972895731106365619),(464,8043748772530420236403),(470,1135044009792184435),(473,517946946456313882),(475,193522167414871),(481,66528238829624),(488,16980336845),(489,1441220604597854264),(491,1747464832456163372),(492,14020088509751536082989),(494,420),(502,416),(504,424),(506,58830046847058),(507,124259646742642),(510,2028404388097315963414624241598479),(512,819754099772031030),(513,1630361895557537869),(515,1612345298024603689),(517,2454453842597238586166346861051922),(518,65289927034732198289293326),(522,37782879758955350617096239),(523,213014),(527,63779392733266),(539,102262299713594),(541,100063276458038),(545,91277847448039477437923375),(547,1837534625711849512),(549,14905446625006609326090),(556,986407080079966322),(557,76473745596115128784969842),(558,1121515066753458290),(561,227),(569,2398346971951317467150),(571,1666451723256750181),(580,1621353597059530792),(581,1017933926738862194),(585,1117010367815032890),(589,6863013045421294633075),(590,8043343422170241392687),(594,1338782651207984607975840436797446),(595,1639378441399271468),(596,720976),(598,517972787932479526),(600,24294154275),(602,1139547610090455154),(604,986407080079450226),(605,1099002568590942322),(606,753744),(608,435578046347548528560927475474117658091526),(613,1135043460908097651),(614,837705268711596087),(616,1099002566443196530),(617,139104932954226),(618,1139547610493157490),(625,14020088512500382261301),(627,11585037196439035723823),(628,931043344219167655751412285492),(629,32989308665882),(630,1441187618913443865),(632,8412701704137785655410),(633,1139534963089514610),(634,4966629390),(637,481918149437308975),(638,26391433527334),(639,50583642497083),(640,1135043461982617780),(642,206716307021912),(645,463901001410535438),(646,32989308600346),(650,6107389974),(652,7785363769252576936051),(654,50583642456090),(659,4362534960),(660,1441187618846343197),(662,56630755123222),(663,58830449360938),(664,102816619380850),(665,1135024762164027481),(669,9335169523761758757043),(670,48384350666774),(671,981904029939548275),(672,15369388146),(673,481917599077490714),(674,6107389966),(676,481918149437284378),(677,14351864145614343323654),(678,753681),(679,14499438098204019736582),(680,14647012050793696149510),(681,14315123789751604543522),(682,517973337956999210),(683,14942159955973048975366),(684,15089733908562725388294),(685,15089887040847405711394),(686,3449143),(687,321),(688,3514655),(689,3547451),(690,4243233067197262110767),(691,12766128789284396204058),(694,7084369443216041705531),(695,108205945224951976683896879),(696,3383583),(698,4243233054552609906714),(701,3547423),(706,3186983),(708,3186987),(716,396364600662237198),(718,3547439),(722,3186995),(725,3350835),(727,117660226895895),(731,3547447),(733,52174511276858908223245567086349860904),(736,563016481593065532),(738,2515266397298923009767857142906908),(744,3547457),(747,3318099),(748,14942313105852063088706),(751,15052993570294320398402),(757,3514703),(759,3187027),(765,3514711),(770,3514715),(773,2515266406971510306941989988876316),(778,3514721),(808,11806479192865622130736),(812,8389353552),(826,13208413748962376736809),(837,981851245260578876),(855,1026919683100868776),(856,120409074057373),(868,157236001693710),(878,963869287847886934),(886,2454431560583041301546289728946210),(890,12550815916),(892,1135006073687965820),(895,157233853874183),(985,2629919),(990,157236270161942),(991,10552654622728702066710),(995,3383599),(1000,3481959),(1005,1414163272303001629),(1007,11142297321521979711530),(1012,9187527987488173162550),(1013,119852807938071),(1015,4362567728),(1019,282280554095039643588122443794),(1020,11437526296992653131814),(1028,4611978784842518511658),(1031,3481935),(1032,9150548929847785488473),(1036,3416379),(1037,11585037213481465954351),(1043,3481903),(1046,3449175),(1047,14362787863),(1051,2342934),(1054,1139536064883155144),(1055,3416445),(1057,14315123807345938333762),(1058,6845554711),(1059,2072805),(1075,102265051201563),(1079,846853145309220565352855535686),(1083,3449203),(1084,120410617364618),(1085,981884780365078567),(1086,30239724199959),(1089,102816753819802),(1092,2170465435547780508135207559380998),(1094,3416435),(1095,11142315338119445266446),(1098,13651153631026661179442),(1100,123323642009937538569273382),(1102,136351925076011),(1103,13208332681418425950255),(1104,105561237168192),(1105,16980344949),(1112,3481963),(1115,3416427),(1125,118211594076294),(1126,183623408468015),(1127,3449191),(1128,118211594215559),(1130,120410617782426),(1131,134704738697353),(1132,7748497304351115518041),(1134,1288079527045980215),(1136,105560834596928),(1139,1914056233065988110),(1153,100065222246415),(1155,157236001456153),(1158,563016481593032760),(1162,68725584314442),(1166,1558347736121303098),(1170,9335169515515353694236),(1171,157234122432534),(1187,118761685926088),(1190,203417369329699),(1192,157236001693722),(1197,108203104088588605979025455),(1200,4036603678768488501333539082732380446903304226),(1201,1558296054712582203),(1205,8389353560),(1207,1121514519011147976),(1209,1396163716999209010),(1210,19193348113),(1218,123623216985055448723996682),(1219,123617277192009961460531234),(1223,12507189738243388162054),(1231,15089733922307694616582),(1242,16644776141),(1244,13355924648406880313355),(1248,68723839295536),(1251,102258474147863),(1255,901329760961706433388141428779),(1256,16980345037),(1261,183624683593798),(1268,15089733908562725429258),(1269,1012735900393173226457181380626),(1270,12618090910408166268998),(1272,157234122432526),(1275,15906463915),(1277,1378133375638200343),(1280,1540287703315832914),(1283,118761684885527),(1284,120960977158219),(1290,1540294300318351379),(1291,1121521666105204940),(1294,1441220604597854256),(1296,1441220608355999797),(1300,117269494144196338226946082),(1301,14942272563556993163270),(1302,1639378441399312428),(1304,122105197422654854925770786),(1307,120409073991837),(1309,98967590600806),(1323,2089335797133173826439968242941962),(1326,15369437304),(1330,11437499272096421175334),(1333,12953518253),(1340,1504258906229702670),(1344,562985691509047338),(1346,837768498281513018),(1348,864790096045736000),(1361,1630433370859986986),(1366,35738087718941),(1367,972895731106365586),(1368,1116992771199459367),(1371,6174736449),(1373,1558304301117038618),(1374,125358554357905),(1377,13355929156955920621615),(1379,35737819283481),(1381,1116994968142667834),(1383,125906430140503),(1391,175926223011896),(1395,13208386729564038815782),(1405,1630361895557619754),(1409,16980345005),(1414,9150404784419448447030),(1417,123615100178949695544115210),(1424,98967590600728),(1427,1504258906229653551),(1434,19193520150),(1437,14942159963120948363279),(1454,12470512453119216607250),(1455,14351864159359312551942),(1458,14351864157160289263626),(1460,108816532174561988472799270),(1461,59485386955573298366970991795922845730),(1462,767614100285683728870908674075),(1465,4362567736),(1466,9150404801458388541468),(1467,222849156487367541195838472207),(1468,110025605586145804856688682),(1476,1026919683100909713),(1478,15369650290),(1484,1558314197728321562),(1487,15052993575241854238749),(1495,1612345298024849446),(1498,91276150149420264703877134),(1499,981902378725490711),(1504,2535548816574497813508442351271970),(1507,118477903405421912725274630),(1509,139104060399773),(1528,138555109113945),(1539,136903694672041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541400 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a031c0a702ed 0x30c120407b84a6 0x9242af82868103 0x2760e882348127) (w 0x1502052c249071d 0x92456740b183c2 0x20b40a78a010462 0xf740aa8a3b0aba)) (q (w 0x7841ba87210dba 0x15045c684d10976 0x11d409d846f0282 0x4fc37a40c3827e) (w 0x108c1f18ab681a3 0xdd4265832306a6 0x3440f084c9098a 0x28ec23083dd10ee))) (q (q (w 0x11c417182e10f16 0x4fc09d80c31512 0x1c41c240c38282 0x10a43ad86e308ca) (w 0x4ec37c80c30ef2 0x1e2c0aa8141027e 0x92452e40c38f0e 0xf742ae82310ff2)) (q (w 0x2a240aa8a3b029e 0x1c8409f81410276 0x30c2a084d103c2 0xb1a061c47508de) (w 0x4ec09f8a890126 0x78454040938282 0x1c8404980d18a82 0x4ec5448299082a)))) (q (q (q (w 0x1cdc0c3813f0282 0x344544409382aa 0x61c09f81410276 0x1b444740d18e6e) (w 0x10c5188a570aae 0x14bc2ce808d03ce 0x118407384fb0a92 0x61c04981c301a2)) (q (w 0xa640aa878b1476 0x119437c80c30e6e 0x4ec544875b0dc6 0x24e423813f0282) (w 0x251c2308375083d 0x136448683e31022 0x1e2c42386f905ba 0x50409d813f1476))) (q (q (w 0x2c411840c38a06 0x53c07385b70186 0x50409d813f1476 0x55404980070e42) (w 0x53c124809c8163 0x4fc51d80e70b6e 0x1c8438481410276 0x2c204ec093000e)) (q (w 0x1a8404e8a5d04ae 0x24e04980070e42 0xde204ec5330f55 0x24c17240b1830e) (w 0x346049883c8187 0x116a07ec093142d 0x24c35741138126 0x46604984f0822b))))) (q (q (q (q (w 0x2af2092c0931711 0x24c06241378126 0x24e0498098818b 0xe94047898f0715) (w 0x1b4176852d0102 0xee0b484170076 0x149a04cc4230679 0x17ac15e413b845a)) (q (w 0xf8c0d6413d8482 0x50614b87da827f 0x43a09ec13d0e01 0x2c4a0bbc06701b2) (w 0x27a2054c13d0152 0x2a4086816901aa 0x1d2434b810502ee 0x4f4073857b0daa))) (q (q (w 0x5f6470852e82f3 0x2b7a0c8c00b0679 0xb620d5c10d0f66 0x38420d41af86ca) (w 0x71c16440e1871a 0x1c7c0ba41c98346 0x1c40de811d0276 0xfc441380e70446)) (q (w 0x1045b2413b827a 0xafa0e5c13d03ba 0x746242847b05f6 0x74e234846708f5) (w 0x4740918baf0dcd 0x2960528b728247 0xd9c0bb8b6503f5 0x90425483590ac2)))) (q (q (q (w 0xbec02741d5827a 0x13e09e845103f6 0xd1456f81650b75 0x12a20ebc5d10ac6) (w 0x13f20efc53d06ae 0xfc4413888f07fa 0x276c25e41f1827a 0x69c0ab836505da)) (q (w 0x77c2ab85590b1a 0x105c0b480d700da 0x4f412085eb0446 0xc844e78afa82af) (w 0x7fe09e888883fb 0x2101c13d0aa1 0x4f42ab4001827a 0x85609e8558840b))) (q (q (w 0x182a10fc13d1309 0x4f42ec4221827a 0x8fe09e8842844b 0x152a12bc13d0bbd) (w 0x4f42a7425d827a 0x9a609e89ea84cb 0x267a136c13d1455 0x4f452b4271827a)) (q (w 0xa0e09e86ec84e7 0xd6a064c13d0191 0x4f459d4287827a 0xaee09e8b648517) (w 0x2e7a15ec13d16bd 0x4f406f42c3827a 0x7de09e81f681bf 0x5d2163c13d16ed)))))) (q (q (q (q (q (w 0x4f40784175827a 0xf609e803c81e3 0xc3a0d3c13d034d 0x4f416d42d7827a) (w 0xb7609e839685b7 0x4120d0c13d0341 0x4f42604105827a 0xb8609e84a485bf)) (q (w 0x2f0200bc13d002d 0x4f40fd42e3827a 0x42e09e810a83f7 0xea00ac13d0029) (w 0x1c46c403b827a 0xb965da8344827b 0x15842e8859d021e 0x1432179c0cf01ce))) (q (q (w 0x7bc11b42f7819a 0xc06137841a85f7 0x24a183c25d047d 0x41c573430f83f2) (w 0xc4606381dc820f 0x154a0efc1df02d1 0x1fbc29382ab04be 0xc561cd85c91442)) (q (w 0xb41768a15058d 0xc9619289b88673 0x155424c847909d1 0xad42ad81c90c9e) (w 0xfc445882990526 0x2b0c18984a68393 0xb141e184790756 0x18cc11f825b09ca)))) (q (q (q (w 0x1524046825d04e6 0x22c41cd865d09f6 0x8ac20b433b87e2 0x9742a9422b89d6) (w 0xd0e00b85548683 0xd1617683eb0b31 0xe641f383e50635 0xbb4140837f00f2)) (q (w 0x90430285fb0ac2 0x2f608280bc8503 0xc1a1a3c2ed09e9 0xccc01f837b07e6) (w 0x258c07b829b05b2 0x15843028615021e 0x35410a403f8856 0x2a40b4841700da))) (q (q (w 0x5dc366871f020a 0x12f207bc2410ac2 0x17ac1b2835d066a 0x1b414843078482) (w 0x84456f4291821e 0x1cb219ac1f304b2 0x7ea1a4c74701b6 0x9945e3434d84ba)) (q (w 0x7541f7823e869f 0x9042b081770576 0xa540af81cc86a3 0x1ec19687f90526) (w 0xd76056822286b7 0x25e0958129012d 0x95a095c46306f9 0x281c28e43638ab6))))) (q (q (q (q (w 0x1784194436f882e 0x49c1a842038406 0xca61cd86110a2a 0x1c921b8c06d04e1) (w 0x554352800706ba 0x104021852e86f7 0x2d41e482688703 0x1b7c01d877a84d3)) (q (w 0x3ee07d8358870b 0x8fa1c5c03b0f39 0x10bc1b3886f0bde 0x12a4416880f13b6) (w 0xe3e1ee83f106b2 0xd1a193c32704b9 0x134033810f0086 0x203c4ed83671402))) (q (q (w 0x12a405c857b105a 0x39c1ee83f106b2 0x20a1cac2ed0a5a 0x124c1ca40838176) (w 0xe5e0c287350da2 0xe521ccc0b90429 0x2ec38f80bb0d9a 0x2d405c8326873f)) (q (w 0x1bcc1bf84ff03f6 0x124c08887bf0f46 0x7ee0c283e707d2 0x188a193c39f03bd) (w 0x23743a0439f84ba 0x6fa1d5c7830e56 0x16a1d7c11f023a 0x1bcc1c5405b8176)))) (q (q (q (w 0x1e421c5c1df07d2 0xd5420843b58a0a 0xc7c1a843b9897a 0x1cd439f871506a3) (w 0xeee1208615024e 0x13e0ea82bb009d 0x5dc3c887290f46 0x1e221dec2410ac2)) (q (w 0xefe319846703fa 0x1cea06ec3e301b9 0x9412e43c19732 0x1c7c392823f0642) (w 0xf0e120856102ee 0xf0c19482bb077d 0xee41de8425063e 0x5dc2588615024e))) (q (q (w 0x1584087806d082e 0x102c1fa43b98482 0x1cfc39d83b70476 0x49c21481db0e6a) (w 0x76e06d80d50062 0x1cfc11e890d0e81 0x7d414585a88477 0xefe15d8552877b)) (q (w 0x145419483f303a9 0xd9421982d883ab 0x3c607882da85b3 0x96616c82590ab6) (w 0x98a194c10b05b5 0x17ac06e426384b2 0x39c12084a90af6 0x9c416c81a681bb))))))) (q (q (q (q (q (q (w 0xe6c20b806d0c22 0x223a1e1c16903be 0x2ec1e143c980e2 0xf560d382da8797) (w 0x1ca436281ed0281 0xda406e41418e7e 0x73612f81cc81bb 0xc7c12b83ef05b5)) (q (w 0x19c15d43e185b2 0x88411f89f1124e 0xa5c11585288443 0xfae1cd85c9019a) (w 0x105a1f9c1190309 0x8521b8c16906e2 0xfe61b880b70166 0xb941d782bd1451))) (q (q (w 0x247439942e5821e 0x4412e863287fb 0x5dc01b81fd004a 0x1c5421b81270642) (w 0x1ccc368873f0e76 0x9042b0839b0c22 0x12404f83a087ff 0xf7c07983da8093)) (q (w 0x12602488ca813f 0x1429f88d10935 0x20dc053809f0092 0x442002c2410ac2) (w 0x9042b081df0f7a 0xbe44a6834c8093 0x15144f6837f00ca 0xf7443b82410bf6)))) (q (q (q (w 0x1dea04fc4a906b2 0x55404f86df072a 0x904302856103f6 0x2e41ee887708ee) (w 0x140c28049016a 0x1c741b683b8800b 0x181445b83ff000a 0x162908241062e)) (q (w 0x3fa024c29705ed 0x21c20e834f0846 0x88c0ee80c70702 0x441e2832f02aa) (w 0x10dc01b83970006 0x1cfc39d87150e72 0x54419d409f8da2 0x61c447831f0392))) (q (q (w 0x1b1435e81c3038e 0xc1c1d782f30d82 0x1c443380cd01ae 0xe6c329861103ba) (w 0x554079c0e70b3a 0x3fe00283d1013e 0x1e443d185651451 0xc00d803704ba)) (q (w 0x107418c832f119a 0x31c06b80d305e6 0x17ac11181dd00e2 0xf7443b894d0482) (w 0x11040aa832306ea 0x141e8809f01fe 0x6644ba81cc81ff 0x33429480690092))))) (q (q (q (q (w 0x172435980f3155a 0x158c12085610736 0x1b34394871f01ce 0xdd445184c28093) (w 0x10ec02484410646 0xf7443b809f01fe 0x752002c00507a2 0xfac08f86bb0d7a)) (q (w 0x82c1fe81410696 0x158c1208605044e 0x6642e2404981ce 0x1ec01c86750706) (w 0x1ce421b83bb065a 0x1b4439f873b047a 0x172411387330e6a 0x22dc1ee88cf0736))) (q (q (w 0xe602480f5062e 0x90430280db0771 0x153418382208093 0xd6c18f84db00c2) (w 0x1ddc3c0877b02f6 0x172411380490dbe 0x9042b0839b0c22 0x7b41ee88770aba)) (q (w 0x1df403880b080c3 0x89c02480610ef6 0xe618b88b70072 0x156c11282c3035d) (w 0x1312024c2a50262 0x12415784dd0422 0x3ec33a819f07de 0x10dc196807b063e)))) (q (q (q (w 0x1b4439f823d0e72 0x172411385210e6a 0x21dc467839b0c22 0x2cc1a0404987ba) (w 0xa540a58153064a 0x1fe423080850526 0x1ab435e8b7500f6 0x89c0a086bf0d82)) (q (w 0xf742ae839b0b92 0xfac0f680e70ac6 0xdd445184c680c3 0x1a61ee88770646) (w 0x7b4034844100c1 0x22dc01c83d10092 0x162908005062e 0x158c0f6881b02a9))) (q (q (w 0x249420e403981ce 0x4ca024c0c7019a 0x1ddc2a9406186ea 0x43a034c0db057a) (w 0x99c168409f80ce 0x3ce2d583e08163 0xfbc14184030979 0x8ec16282ab05c6)) (q (w 0x89c129807b0cea 0x131404880f303e6 0x21dc45b8a2103a2 0x174430a8653119e) (w 0x107c1cd83dd062e 0x10dc07384d90482 0x1cfc39d87410e72 0x129a079c7350da2)))))) (q (q (q (q (q (w 0xaf417986330386 0xcdc07fc1dd00e2 0x55401a8ac30a5e 0x118437b80370022) (w 0xc5c45b879f0f4a 0xe42fa83868223 0xa5405983a90ab6 0x25cc26484c50526)) (q (w 0x94c03d86750706 0x21dc088872b03da 0xf742e885b7119e 0x1bdc3d280e708c2) (w 0x3cc3cf87ab0f2a 0x128c24c4039800a 0x9cc0f841118306 0x13ec06b80d303ce))) (q (q (w 0x1e440aa889d0a92 0x22dc08887a30de6 0x1e743d18461062e 0x1407980390532) (w 0x96c12f80b08267 0xb3c5b9865d0866 0x2c614c839b1382 0x4841a041418dd6)) (q (w 0x152427d80d701a6 0x11ac0d1814102aa 0x197412d825f05a2 0x441cd89c116e6) (w 0xd8a0a9c299006e 0x1c8c38f86cd03a2 0x96c12f83d90876 0x233c219842f04a6)))) (q (q (q (w 0x2dcc0a086530cba 0xa641cd83dd059e 0x4cc26c815309b2 0x1600280f30072) (w 0x193c07c827b16f1 0xa4c14a855b0c72 0x126201cc3dd10ee 0x41a079c1830346)) (q (w 0x149c01c816702be 0x2582099c46116e6 0x1ab435e8461030e 0x5520a0c6c10d7e) (w 0x28241a441539586 0xd220afc17d018e 0x12a0bec0c7083a 0x57e396819d02be))) (q (q (w 0x13ac04481e70079 0x89431b403d882e 0x100c17f8a2d07de 0x1cb20c1c4bd06b2) (w 0x238418b88b702a6 0x110435b41538e9e 0x12c0af8349019a 0x14e43aa404b8e5a)) (q (w 0x127c02581830846 0x158c3a9874902a6 0x238418b88b701ce 0x12e00287550e9e) (w 0x110413b806102f9 0x31c1a480cd0d6e 0x22dc1ee88770e5a 0x228415f4061862e))))) (q (q (q (q (w 0x10cc21782a10506 0x1b5415482d109c6 0x197432984d90e5a 0x5cc2e041538736) (w 0xa0a0afc0d704fa 0x4f414d82bf085e 0x440af8417014e 0x1b540a980370942)) (q (w 0x194c308874d0e92 0xe6c32e84d907b2 0x15b41ba872d03ce 0x233c32981d10e9e) (w 0x238420f874d07ba 0x12c1cd84d90402 0x16002872d0ea6 0x2cd459385690179))) (q (q (w 0x440aa8265042a 0x17ac2b08227006e 0xeec41b404b8482 0x1b4439a83210096) (w 0x35406c87390e7e 0x1cec12085610e66 0x4b414981d68097 0x5540c3807105ca)) (q (w 0x167411380370022 0xfbc183823e817b 0x21407d81090576 0xc7c05e836d04a6) (w 0x39c3bb86df01ae 0x15841cd86110b92 0x2f606d877d0482 0x1e0209ec14b0ff1)))) (q (q (q (w 0x12c01880db017a 0x2c9c0c24031800a 0x108c20e83010632 0xdc19581550536) (w 0x17ac1cd86110e72 0x24c249404b8482 0x12c11e80fb08c6 0x12e3a0873f000a)) (q (w 0x9042f58b270f39 0x1104180818502aa 0x1eac02486c50632 0x612024c0cd018e) (w 0xc040848375079a 0x96c21182e50836 0xcac07d829b076a 0x31c01b81550022))) (q (q (w 0xe6c32986110b92 0x167412085fb0ac2 0x42402b40bd81ce 0x1104042827d0602) (w 0x1c8c433825300f6 0x15e1cd85c9018e 0x2802042c4630125 0xedc211841b06ea)) (q (w 0x2140c283e901f7 0x184406380bd00ae 0x1412085fb0736 0x108c5f8835880af) (w 0x27407d40858602 0x18440638085030a 0x1e7c12085fb0736 0x31c025804900ae)))))))) (q (q (q (q (q (q (q (w 0xea018c0050062 0xda024c3470212 0xfca025c1190182 0x55202bc0a70176) (w 0xc6018808583ba 0x2761c482150be9 0x2f60b880e30251 0xdc1f080110429)) (q (w 0xe6c30881da81f7 0x272094c7330a42 0x2aec0128413085a 0x4c30280670642) (w 0x105c1208561021e 0x1b44399873b0252 0x2761e280050062 0xa6406d868b0f01))) (q (q (w 0x274094c299014a 0x2b2c296409d8062 0x1ccc19083470212 0x52c48386948297) (w 0x15840c287390e76 0xc404e81290482 0x81c1868232813b 0x7dc09e85528253)) (q (w 0x35409480b70576 0xf8c1b7412981b2 0x105a09ec42912d6 0x1ec1558129138e) (w 0x1ccc38a823d1442 0x1cd4368873f0e72 0xe6c2e483dd0aba 0x4d4002809d0062)))) (q (q (q (w 0x274018839b0b92 0x276025873e80f7 0x37c21182ad05d5 0x21c05c841d04ba) (w 0x12401d83190086 0xe6c32e85c9080a 0x31c04e8185018e 0x1cd4002807b0062)) (q (w 0xc52024c7390da2 0x194145825d1462 0x1961cd85c91442 0x15840248243021d) (w 0x10c10140498482 0x10e53c83610666 0x12c362843d0255 0x12e063826f0602))) (q (q (w 0x2804084821f034d 0xe6c308838b05b2 0x1e4412085fb0ac2 0xdf41ba879d0de6) (w 0x31c202846306be 0x334025818501ae 0x11b4058409d8a42 0x7d454081990262)) (q (w 0x2e400082050b4e 0x27040b281230716 0x2dcc12d83dd119e 0x552058c2270532) (w 0x42d381f509f6 0x89c091838b0172 0x2dcc12d83dd119e 0x35c20280b10532))))) (q (q (q (q (w 0x12c04e818501a6 0xb42025c521019a 0x12a04ec46d08d6 0xc4024807b000a) (w 0x5940cc82628097 0x18441428a1d041e 0x15cc2b888190b92 0xa6408681ab00fe)) (q (w 0xaa03fc6f30f22 0x1fc05388cb08c6 0x1fe13782270a42 0x2c60cc809d0fed) (w 0x59432e825b0112 0x2dcc20b84eb0a1a 0x89c03f89c10736 0x83c058407f8532))) (q (q (w 0x14340b2865d016a 0xe6c5b9841709d6 0x12c03f81851382 0x1411380490532) (w 0xb1a024c07b0062 0x3d41c18169011a 0x1c543688521089e 0xc0446a80e1014e)) (q (w 0x1014018826f0232 0x12411e800500f6 0x81c186404b818e 0xe0c2ae82ab011a) (w 0x61405d83dd16e6 0x1cd400280310096 0x1c5439c873f0da2 0x271c20b8049047a)))) (q (q (q (w 0x6e2025c0490e2a 0xc4024804b0532 0x1260d0810e8063 0x8542fa80af0711) (w 0x2aec033808b074e 0x1d3c1a486d50ace 0x1d1c28a85450026 0x1412086050e5a)) (q (w 0xfe438b40138062 0x12e3aa83e101f6 0xdd40c283e91401 0x12c22082770602) (w 0x33406b80d30d6e 0x1cb43a486d5018e 0x17ec1cd86110e9a 0x4c3a980850482))) (q (q (w 0x5d2002c031000a 0x13fa009c59d075e 0x1b437f40318132 0x63417888cc8097) (w 0x674319858904ba 0x49c0bb849703fa 0x15842f5852f116e 0xc8418b80250c22)) (q (w 0x10dc39d839b0482 0x21203dc6d10e72 0x148403d807f81b6 0xd54184894680f7) (w 0x19640168169030a 0x25ac1f182410bf6 0xe8c008831a810b 0xf7c20681a505ea)))))) (q (q (q (q (q (w 0x2e41404099928e 0x29c0848099030a 0xa441d680d5010a 0x1584302836707c6) (w 0x10a4120865912d6 0x1cd436887390e82 0x1ee002807b00fe 0x1c41a383210e75)) (q (w 0x6440c280310e72 0x1174542403182aa 0x2c9c11c4085980e 0xc841fa80d502aa) (w 0xd941b3873b0782 0x19644b585eb0c0a 0x1ce43a084290482 0x1ec03f80310e6a))) (q (q (w 0xc1c1644031800a 0x1c42738ac303ce 0x3cc0aa80e70ac6 0x4cc20380390fde) (w 0x1ccc281877d08c2 0xf7446787770dbe 0x96434e40398ef6 0x223c0f3827280f7)) (q (w 0xc94069807109ce 0x1184088803d02aa 0x27041e981650efa 0x158c45b80390532) (w 0x39c18b85c90b3a 0x1dec39980050736 0xe601887770dbe 0x6440c287eb0709)))) (q (q (q (w 0x35c0698272807b 0x26605f814c80ff 0x1ee3bb86df00f5 0x5441a782710651) (w 0x43c447808901ae 0x17242b887c7166a 0xb6403d83d31012 0x71c0e181d70c32)) (q (w 0x554038818708e6 0x1b7c3bd8227078a 0xf43c182990eee 0x1401c877d0e66) (w 0x1144134407b8062 0xf9416c81ad04ae 0x19742f583e307ce 0x9041c785c90c22))) (q (q (w 0x6141c282ed0736 0xe401e878300f6 0x1ccc3bd86df0eee 0xe12018c0050062) (w 0xcf41d5403d976e 0x13fc12084230ac2 0x245203dc1850722 0x6443a0896b16ba)) (q (w 0x69c1e740af878a 0x2bc0c282ed0176 0x12c00082150be2 0x17ec012812702ee) (w 0x90419086110ac2 0x1ce438a873b0736 0x13a012c7350da2 0x1e5437b814302ee))))) (q (q (q (q (w 0x158430287a50e56 0xcf41208515027a 0x1ec01280db0016 0x9ac3c14025804a) (w 0xf40c2404f8322 0x94399871d009e 0x9601880050072 0x3441fd848d04fd)) (q (w 0x125c10982c88063 0xdd418c84c30992 0x10dc018841b083a 0x1b4407081370e76) (w 0xe629083dd10ee 0x1a540a280a91131 0x1cec21b83810936 0x88c0ba80a7038e))) (q (q (w 0x3bc0aa807103ba 0x39c36887350a06 0xf639c83dd119e 0xf40c280330729) (w 0x1439a86d10e72 0x1afc43380488067 0x50201ec7850dce 0x22dc0e381c30526)) (q (w 0xc5c1798b730a52 0x147c124839b0b92 0x110406883fb091a 0x12600281550a42) (w 0xb7c55b82d50871 0x8541a783e30c1a 0x2334173801b07be 0x70c1d7841d0632)))) (q (q (q (w 0x35c06980a7038e 0x17ac2ce80c7019a 0x88c17983070b92 0xe6c12080e703ba) (w 0x89c20283c50092 0x55403885210066 0xd6435e81a68093 0x223a027c4230882)) (q (w 0xc641a3879902b2 0x9942c5804f083a 0x2e40e38123043e 0x31c06680d701a6) (w 0xc1c2b088cf0b3a 0x39c0ee822305e6 0x1240c2824107ba 0xcc113815500e2))) (q (q (w 0x1ee1c6896e8093 0xb7a054c3fb0759 0x5141a7888f0f12 0xebc0b6849b0022) (w 0x34c05381c70386 0xbcc2e4859d01ae 0xe6c07381dd0446 0xf14077815500e2)) (q (w 0x2be0128033044e 0xf8c0d381ad0f29 0xe6c32e85c906b2 0x1e141ea879e8163) (w 0x51428c8418817f 0xd1c02184ad0632 0x2c421180bf05da 0x2d405c80c704e2))))))) (q (q (q (q (q (q (w 0xc1c0b4810f014e 0x15841cd8611080a 0x233c09182410bd6 0x285410a40b587ba) (w 0x12f41b283570162 0x19c03682410bf6 0xf0c08480a481a3 0x48c3c2879f0532)) (q (w 0xe52052c3dd119e 0x8540e980d5834e 0x29417689db142a 0x2d4036806701a2) (w 0x48c12085fb0bd6 0xd1a036c3dd119e 0x2fc21180a59412 0x1b40c240b18162))) (q (q (w 0x940198049015e 0x110401e4033800a 0x3140f4403d8846 0x4640ca88d50182) (w 0x4044a3404984de 0xb341f1849f010a 0x145c122406d8536 0x2f425c80c111a2)) (q (w 0x20fc308806d0846 0x31c08785730ae2 0x5c426b87410092 0x19e423184bb05de) (w 0x9bc04c802306d2 0x6142d7803a8047 0x101436887390046 0x44c050402380e2)))) (q (q (q (w 0x1162024c26f056e 0x304062837305ce 0x46446a8319014e 0xd2036c26f0842) (w 0x78414282890532 0x9bc024846302e2 0x31c08785731032 0x8c038809900da)) (q (w 0xadc01e8536806b 0xf402780a4807b 0x48c13880b1060e 0x233c06380cd0172) (w 0x77411183070c22 0xd40c2839b07ba 0x140aa80710046 0x1a52011c0250066))) (q (q (w 0x31c01c4033958e 0x7740e381c3060e 0xcc0e0815500e2 0xce38a80dd0cf2) (w 0xd618e888f0d05 0xb9c1ef89d101f9 0xc420e8319119a 0x29c0708035026e)) (q (w 0x88c03881c1018e 0x17ac06e813b03ba 0x554073859d0482 0xd9416e40318066) (w 0x19c19c8215009a 0x12c1f38a150102 0xbb405d86c912a2 0x1b4439c8715064e))))) (q (q (q (q (w 0x15841cd86110e6a 0x3e2019c2410bf6 0x92c327815708ce 0x25cc1b880d302c2) (w 0x7b405d89510106 0x21dc2ae82410ac2 0x2e407f403987ba 0x10ec11183071586)) (q (w 0xe40aa80710e4a 0xc40c280330246 0xf7446785030a42 0x940118317116e) (w 0x72c0814031800a 0xde409d8223038e 0x10dc0aa8071029e 0x140c36887390e2a))) (q (q (w 0xc2a01ec3dd119e 0x14c247811b004e 0x114359835307be 0xa6421782ea804f) (w 0x1e643c487a5050e 0x136540879e8097 0xaec025818706f2 0x4dc01381ed07f2)) (q (w 0x35c05383af006a 0x88c03881c1019a 0x3740aa813b03ba 0xe6c32e85c9080a) (w 0x39c2ce82410bd6 0x1ec0618331007a 0x2741e140278152 0x197405d80390532)))) (q (q (q (w 0x27c10a40358736 0x69c50a80b904e2 0xc9c17682d90786 0xd4391871f0e56) (w 0x15841cd86110246 0xf7446782410bf6 0xc401381850066 0x8c01280050a06)) (q (w 0x61402d803a804f 0x101439186cd0042 0x2f2c551841c8063 0xea41c340338882) (w 0xfc01ac4c9098a 0x19242f880f90562 0x4236821b0b86 0x47c0c584c50576))) (q (q (w 0x7b41a584610336 0x25441ee88770766 0x2dc05982410ac2 0xcc3cf4039882e) (w 0x53c3c28867002a 0x36c5b6811d10f6 0x1c2ba81ed018e 0x16741ee855d030e)) (q (w 0x561f688b701ce 0x42402b83790ef5 0x5406d8223018e 0x560aa81dd030e) (w 0xd3a01dc3c902a9 0x88c16d80d50216 0x9c435980330e56 0x33406b80d306da)))))) (q (q (q (q (q (w 0x1844366871f018e 0x1c8c2aa83370736 0x1c1f688b7030e 0x167401d815103ba) (w 0x61c21d80e70a5e 0x1c00a872302aa 0xb5c0d384a88077 0x84c189842f0866)) (q (w 0x1fc15e829d09f6 0x223c10f81c50172 0x19dc481801f02d2 0x1b3438f872302aa) (w 0x15841cd865d01ae 0xf6073859d0482 0x4b415081f509f5 0x5242cf85a9039e))) (q (q (w 0x7c44782bd040a 0x1c8c15981090172 0x61406980d70d9a 0x1cac073859d0042) (w 0x1acc1f688b70066 0xdb40c380c7019a 0xf403b8b35000e 0x158445b80330e56)) (q (w 0x840c2824107da 0x31c066836d0d66 0x540aa8187000e 0xef4087401f8076) (w 0x105c2b080890422 0x7c12085430a92 0x55400a86cd0076 0x5602f800706f6)))) (q (q (q (w 0x1ac0f781e503fd 0xf742ae8169046e 0xce1218168803f 0x8142254015802a) (w 0xde428580410332 0xee05980b70212 0x5e5618017113d 0xf625a817f05dd)) (q (w 0x1312002c0150009 0x1cb201fc46d08ce 0x4f2025c015004e 0x25aa027c7470692) (w 0x19742e48429027e 0xf2c3aa40538736 0x1cc27640578daa 0xe6c2e486ab04a2))) (q (q (w 0x158c10c865080b7 0x17e14c85d10b6e 0x1d3c47080610071 0x9c29080150e9a) (w 0x299201cc04b002a 0x13ec0a78443056a 0x61c026804b83da 0x24c027404d83da)) (q (w 0x70c3ef404f802a 0x1240c840618302 0x61c0a780168093 0x1b543a7874d11c2) (w 0xfc1f688b7119e 0x5e1ee887703da 0x16dc2ce804b0d49 0x1352025c25101ce))))) (q (q (q (q (w 0xf410e84d30966 0x89c2318039096a 0xa9c0b14039800a 0xe6c2e48adf0a4e) (w 0x2daa01ec3dd119e 0x18401e824b049e 0x10dc39c8741029e 0x1b4439a873b0e5a)) (q (w 0x233c073859d002a 0x2b0a033c03907ba 0x238400b84fb0a4a 0xfb445b874f0402) (w 0x12c02f401783da 0x5c02687a50f32 0x14281815500ce 0x54073859d0b6e))) (q (q (w 0x71c18240178072 0x149c1188235054e 0x16dc1cd85c915be 0x184266804b81ce) (w 0x1ce43a08155029e 0x1b4439a873b0e5a 0x39c2ce8017002a 0x15c02e404d8072)) (q (w 0x543a48755009e 0xe400b8463044e 0xe402d404f809a 0xf2a01cc04d009e) (w 0x8a40f840578dd6 0x61c27d812103d6 0x118c049805d00ae 0x27400b822702aa)))) (q (q (q (w 0xf4c125865d0532 0x1341cd85c90072 0x1ac0344017809e 0x1df436f888f0456) (w 0x5c24e8053029e 0xa6400280e70b3a 0x5544e081c70386 0x172401c83d30496)) (q (w 0x16027804d0736 0x8c01280270061 0x130a002c005002a 0xd9c0b983b111c2) (w 0x12a41ac82db0872 0x223408581190c12 0x3341a482bd04e2 0x29c05580c701ae))) (q (q (w 0x5e418b83070c2a 0x1cb4067836b03ba 0x1a5c03887490daa 0x5e0aa8005002a) (w 0x1d3400b83450309 0x5400280710d2e 0x894518400582aa 0x5e13c8004802b)) (q (w 0x110413b89f70a75 0x14074829f0d62 0x9651b80048047 0x12013c28f0009) (w 0x3b4002403184ea 0x13614680048073 0x7ca027c017031d 0x220c0024053802e))))))))) (q (q (q (q (q (q (q (w 0x16e00b89fa80af 0x1202fc4f30009 0x1d400240618136 0x1a60b7800480cf) (w 0x12036c5310009 0x5c170407383f2 0x7600e800480eb 0x1203bc6f50009)) (q (w 0x5c19a4005853e 0xee00b803a80f7 0x14200bc0170095 0x1322002c0050882) (w 0x2cc044808b0876 0x122c01580968097 0x38a015c26f061e 0x9bc015850107ee))) (q (q (w 0x130a015c48b0976 0x14621d872b161a 0x3da03fc0e50f39 0xe6406a4081815a) (w 0x1e643b7802d00f2 0x14012402d82ee 0x15e02b82c0800b 0x1574118887d0705)) (q (w 0xec087407987ba 0x92c118403b82d2 0x240c9408383ca 0x9c02681a90412) (w 0x79426e82008013 0x7c02580b703fe 0x53c24384ad0686 0x1b543a4874f0ade)))) (q (q (q (w 0x1f443a687530e2e 0x9e1ee887707e2 0x6d4042c84502d1 0x554558814f065a) (w 0x25e03883788127 0x71c083846903fd 0x142c01d804b016e 0x21dc120856102d2)) (q (w 0x47c1ee855d0106 0x1e4403f815a8133 0x149c3f7832d0336 0x25c08f80990366) (w 0xf7443b83f10fa2 0x7fc14581be8137 0x8d40f78a31016e 0x94c3fc832d02ba))) (q (q (w 0x1e143ce87991476 0x24c041809b0dce 0xfc441385210146 0x20e0aa83dd0aba) (w 0x24e2aa849f042d 0x2760db81b10025 0x13742d3807b0989 0xbb40ff8001069e)) (q (w 0x6cc0b4804b0036 0xf7443b839b0b92 0x120439281890d9a 0x1c7c04e847d090e) (w 0xfc43e8843b01ce 0x1c94049813b0e46 0x55404187230e52 0x5540048521004e))))) (q (q (q (q (w 0x2da415d862280f7 0xd0c0ae801f0312 0x53c051889f1512 0x1b543a4874f11c2) (w 0x1f44290874d0e2e 0x1c404c401f87e2 0x1a8a041c14f012e 0xf5a041c08306ba)) (q (w 0x14bc0a8833704ba 0xfc441381bf0aaa 0x2da4178839e8127 0x70c04981b1095a) (w 0x4ec0438381038e 0x1c940ee822300e2 0x20c36687230876 0xfc43e885030a42))) (q (q (w 0x2403d8503003e 0xebc01d400982aa 0xfc441382410ac2 0x7941268230803f) (w 0x19d423481308077 0x604230895b040a 0x7c02580b70312 0x209c0b483af06f2)) (q (w 0xec43b83f10fa2 0x1c41ee855d029e 0x85444c407b82aa 0x12c05b81670312) (w 0x21dc0b4850b06f2 0x1f440a7847d07ba 0x1e8c038808387e2 0x55403d86f300fe)))) (q (q (q (w 0x17bc136838680f7 0xc0c24486230c4e 0x2434162816b074a 0x194c0a3822d045e) (w 0x25e05b84d90736 0x7fc12a81670589 0x25c01d81bd037e 0x1b24087804b016e)) (q (w 0x194c120856102d2 0x15741f888270736 0x1e1437383dd10ee 0x1e7c03884d90f32) (w 0xee0aa807b0f3a 0x1704168833f02e5 0x1ee04880750422 0x1ec0a8801b0959))) (q (q (w 0x15840b4810f0702 0x21dc262865d0482 0xfc43e881d107ba 0x1c403dc39b0ca6) (w 0x10ec3948b0d0e4a 0x1c7c39180510e56 0xf7443b803b0d9a 0x20a048c00902aa)) (q (w 0x209c1d7801f08c2 0x7e281807107e2 0x1c4042808382aa 0x13204bc09102aa) (w 0x9cc27084c503c2 0xf7443b871f032e 0x59c10a84468133 0x41c0de801b05fa)))))) (q (q (q (q (q (w 0xa9c5b9409d895a 0x1c5c12480131462 0x10043f480290a3e 0x2740a88099040a) (w 0x5a4087804b0702 0x1cac38f86cd0a06 0x9042b080e7008a 0xf7443b83f1104e)) (q (w 0x1c4392843b0e46 0x5540048091012e 0x4e47383f08013 0xefa014c0b305f5) (w 0x5a40c08189028e 0xfc44138013037a 0x6d4014828a808b 0xa63a68a31010a))) (q (q (w 0x1b9c10680710089 0x15c01440458f0a 0x1e143cc80450382 0x1574004820d0dce) (w 0x142a014c15507ba 0x7c01d404580e2 0x9a00fc1550052 0x70402b80830136)) (q (w 0x53c00f8521008a 0x7e0aa80090052 0x6240c0804b04e5 0x209c00981bd02d2) (w 0x4e1ee887707e2 0x27438b81c304e5 0x1b34106850305d2 0x1ea013c1c10e3e)))) (q (q (q (w 0x9c3948051161a 0x43c009804b0702 0x834395807102d2 0xfc441382410ac2) (w 0x1c7c36683dd10ee 0x9e392843b0e46 0x1c7c10680710025 0x1202009c7250e46)) (q (w 0xe0410282730036 0x15840b4810f0096 0x21dc1f887d10482 0xd0c240402987ba) (w 0x28c401481b50366 0x70402b87170386 0x1c9401385210026 0x1b3438f87230876))) (q (q (w 0x5541f887d1003e 0x5541888009041a 0x4e41780328013 0x8b400fc1ff037d) (w 0xf8c20640278496 0x8e01180248053 0x1c407380630445 0x2dcc4c380f0804b)) (q (w 0x4141a7403b84b2 0x11604380d9042a 0xd2025c07b083d 0x7842f880d502f2) (w 0x5441238001042a 0x21c1c0809d028a 0xc1c2ce8877014e 0x39c1ee822303ba))))) (q (q (q (q (w 0x1d243a7874d11c2 0x140c00380710daa 0xa1c21883588003 0x1b0406580c90216) (w 0x2ac022877d000a 0x1e243528799060e 0xb0a01ac2410bd6 0x42c254835906ce)) (q (w 0x1435f80cb0192 0xc1c05580450ef6 0x6c404e40058d46 0x21c23083810126) (w 0x146073859d075e 0xd402887850009 0x14842818227078a 0x16741d7822303ba))) (q (q (w 0x10a002c07101ce 0xc1c17680b9005a 0x17ac2b0876f0f32 0x21c12086050bf6) (w 0x144017876c805b 0x88c2908503005a 0xebc0ee82410ac2 0xb603880e70b3a)) (q (w 0xb43c280510f11 0x88c0ee81c3000a 0x1c42908503004a 0x160aa80090002) (w 0x90430a82d90075 0x1e143cf86a3005b 0xebc01281c70386 0xbe03880e70b3a)))) (q (q (q (w 0xb63d2802d0d49 0xa9c01e838104e5 0x21c016805108c2 0x16741d781c70386) (w 0x1d201acb7301ce 0xfc34f83810156 0x21dc233812f0f12 0x27201dc08707ba)) (q (w 0x9241c08069028a 0xec016803508c2 0x88c0438503044e 0x940e381c303ba) (w 0x1c4073859d075e 0x56400f402d805e 0x7e0e38a290b0a 0x554002802d0001))) (q (q (w 0x125426240018012 0x6402988cd037e 0x28a400f85a50036 0x6602781be800b) (w 0x21dc12085eb0009 0x39c2ce83af07ba 0x23444a400580e2 0x5a40358065011e)) (q (w 0x6e1ee8877082e 0x7e044808b02d5 0x78411f84db0401 0xc7c008804d04ba) (w 0x1d2436a80eb060e 0x1c12086150ea6 0x7741c080c7010e 0x5543a788e10446))))))) (q (q (q (q (q (w 0x5540048071000e 0x136c00a402d8002 0x70c028401589ba 0x1e443d1879d02ea) (w 0x1c41d781dd0446 0x92017c0e70b3a 0xdd401f816b002a 0xc026887903c2)) (q (w 0x185401b8307063e 0xebc1ee88770482 0x31c073859d00e2 0x1dea001c02f03ba) (w 0x54023804502f6 0x1340f0803f02ea 0xdc183831f0022 0x21dc1208615044e))) (q (q (w 0x1c41d7822307ba 0x77406380e70b3a 0x240aa802f0006 0xaa2001c02d0002) (w 0xe1c16983a70546 0x175c2d28053112a 0x70c0e38a311452 0x28842ce83af02ea)) (q (w 0x162400c40118ba2 0x5d40e18a2904e6 0xafa00ac59d075e 0x225426283c708f2) (w 0x169400881bf00a6 0x5451480d90082 0x9042b0810f02ea 0x21dc1cd86530b3a)))) (q (q (q (w 0x39c2e88a2107ba 0x2dca008c01b003e 0xa9c2d484c500b6 0x544139820509c2) (w 0x5d41c081c3013a 0x1e443d1879d00fe 0x1c41d783dd10ee 0x77404380e70b3a)) (q (w 0x140ba40158446 0x1c41d787850f32 0x77404380e70b3a 0x118402540058446) (w 0x39c2ce83af0022 0x54403a401189b2 0x1e2401f8ae70702 0x14008846908ce))) (q (q (w 0x21c00a84d91442 0x1c411181dd075e 0x233c073859d0ba2 0xb400183dd10ee) (w 0x2411381550002 0x43c063806c8003 0x1540aa80710002 0x1c5c05680328007)) (q (w 0x402440058d2e 0x78c03083768013 0x8440ff40118232 0x5745b9837900f2) (w 0x1a7c35186a51642 0xcc05980ad016e 0x4231805f0146 0x24037815500e2))))) (q (q (q (q (w 0x2040b44009800a 0x2434980210e3a 0x260aa800100e2 0x70c0e38027002d) (w 0x1a94073813b0b3a 0x21f434f868d0d56 0x88c05980ad016e 0x560aa80710002)) (q (w 0x5e01080f70e39 0x2400080150d26 0xe0018013000a 0x235c02c800d00f9) (w 0x4940188137136a 0xe408b8aaf0146 0x9bc01084bb04c2 0x1cc00380110046))) (q (q (w 0x3c0dd801d0726 0x16000800300ce 0xf8c03c82b90e51 0x784165839d0492) (w 0x12dc26b80770582 0x14e429b8b030ca6 0x3c002800b0736 0x74003815508c6)) (q (w 0x452002c0030002 0x145c53582c103b2 0x9bc13084bb155e 0x260398067000e) (w 0x10a4190802912d5 0x29c05681390d56 0x1400380090446 0x55403884630002)))) (q (q (q (w 0x1c04a800306f6 0x3da004c1550006 0xd1402e400b800e 0x1c8c005871d0042) (w 0x240388693000e 0x5540008003000e 0x4e418383508013 0xebc015869f0d52)) (q (w 0x1844413882f015a 0x41cd83f10066 0x1c4001800708c6 0x5c417400b82aa) (w 0x400586930446 0x1c0048155000a 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u117 := (R u127 (R u120 (R u119 Z2834 119) 120) 127)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have good : Claims4 f s2541400 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R (R Z2274 u76 76) u112 112),Z3735⟩,⟨Z405,Z1464,(R (R Z2620 u55 55) u59 59),(R Z3912 u115 115)⟩,⟨(R Z720 u94 94),(R u34 Z1811 34),Z3017,(R Z4020 u87 87)⟩,⟨Z1027,Z2077,Z3491,Z4131⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3792⟩,⟨(R u65 Z452 65),Z1509,Z2761,(R Z3933 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1866 39),Z3177,Z4043⟩,⟨(R u18 Z1088 18),(R Z2115 u97 97),Z3546,(R Z4159 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1390 u95 95) u123 123),Z2365,Z3837⟩,⟨Z558,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2912,(R Z3956 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u63 (R u48 Z3267 48) 63),Z4064⟩,⟨Z1182,(R u98 Z2160 98),Z3596,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1413,Z2499,Z3875⟩,⟨Z650,(R u98 Z1740 98),Z2972,Z3998⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3337,Z4097⟩,⟨Z1235,(R (R Z2222 u111 111) u123 123),Z3665,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2283,Z3742⟩,⟨(R u1 Z420 1),(R (R Z1473 u31 31) u61 61),(R Z2670 u56 56),Z3917⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),Z3087,(R Z4027 u87 87)⟩,⟨Z1039,Z2088,Z3498,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),Z1343,(R u48 Z2332 48),Z3800⟩,⟨(R u15 Z513 15),Z1514,(R u120 Z2793 120),(R Z3938 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R Z3198 u61 61),Z4048⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3560,Z4166⟩⟩,⟨⟨(R u65 Z238 65),Z1394,(R Z2377 u112 112),Z3842⟩,⟨(R u15 Z619 15),(R (R Z1658 u94 94) u128 128),(R (R Z2938 u59 59) u61 61),(R Z3981 u87 87)⟩,⟨Z924,(R u98 Z1942 98),(R u63 (R u48 Z3274 48) 63),Z4071⟩,⟨Z1190,Z2179,Z3614,Z1190⟩⟩,⟨⟨(R u39 Z316 39),Z1425,(R u34 (R u18 Z2557 18) 34),Z3883⟩,⟨Z654,(R u39 Z1752 39),Z2990,(R Z4006 u115 115)⟩,⟨(R u18 Z985 18),(R u48 (R u39 Z2020 39) 48),Z3424,Z4116⟩,⟨Z1245,(R u48 Z2229 48),Z3684,Z1245⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3758⟩,⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R Z2697 u115 115),(R (R Z3922 u76 76) u87 87)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1839 98),(R Z3096 u59 59),(R Z4032 u87 87)⟩,⟨Z1057,Z2096,Z3524,Z4149⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z1363 u31 31) u59 59),(R u48 Z2342 48),Z3809⟩,⟨Z522,Z1526,(R Z2804 u117 117),(R Z3943 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z3220,Z4054⟩,⟨Z1130,(R u34 Z2134 34),Z3575,Z1130⟩⟩,⟨⟨Z281,Z1400,(R u48 Z2446 48),Z3854⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨Z936,(R u98 Z1950 98),Z3321,Z4076⟩,⟨Z1222,(R (R Z2196 u47 47) u59 59),Z3619,Z1222⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1438,(R u98 (R u82 Z2583 82) 98),(R Z3895 u76 76)⟩,⟨(R Z666 u79 79),(R u39 Z1765 39),Z2995,Z4012⟩,⟨(R u82 Z1007 82),(R u120 Z2056 120),Z3460,Z4121⟩,⟨Z1254,(R u48 Z2236 48),Z3703,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1303 18),(R Z2324 u111 111),Z3764⟩,⟨(R u65 Z446 65),Z1504,(R (R Z2722 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1852,(R (R Z3118 u123 123) u128 128),Z4036⟩,⟨(R u18 Z1077 18),Z2109,Z3540,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R u1 Z195 1),Z1369,Z2354,Z3817⟩,⟨(R u15 Z530 15),(R (R Z1629 u16 16) u31 31),(R u120 (R u119 Z2892 119) 120),Z3950⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4059 u115 115)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3582,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z298 u66 66),Z1406,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3866⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),Z2966,Z3991⟩,⟨Z941,(R u39 Z1971 39),Z3327,Z4083⟩,⟨(R u120 Z1226 120),(R (R Z2217 u111 111) u123 123),Z3635,(R u120 Z1226 120)⟩⟩,⟨⟨Z395,Z1447,Z2598,Z3902⟩,⟨(R Z695 u16 16),(R u34 Z1800 34),Z3004,Z4016⟩,⟨(R u82 Z1012 82),Z2067,Z3465,Z4126⟩,⟨Z1262,Z2252,Z3721,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R (R Z2275 u76 76) u112 112),Z3738⟩,⟨Z406,(R (R Z1469 u31 31) u61 61),Z2647,(R Z3913 u117 117)⟩,⟨(R Z721 u94 94),(R u34 Z1813 34),Z3071,(R Z4023 u87 87)⟩,⟨Z1032,Z2080,Z3493,Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1329 82),Z2329,Z3793⟩,⟨Z491,Z1510,Z2762,(R (R Z3934 u76 76) u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1867 39),Z3194,(R Z4044 u115 115)⟩,⟨(R u18 Z1089 18),Z2117,Z3547,(R Z4160 u117 117)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1391 u123 123),Z2374,Z3839⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u63 Z3268 63),Z4065⟩,⟨Z1184,(R u98 Z2163 98),Z3598,Z1184⟩⟩,⟨⟨(R u39 Z310 39),Z1418,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3880⟩,⟨Z651,(R u98 Z1742 98),Z2978,Z4002⟩,⟨(R u18 Z974 18),Z2011,Z3339,Z4099⟩,⟨Z1236,Z2223,Z3670,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2285,Z3745⟩,⟨(R u1 Z421 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2673 u56 56),(R Z3918 u76 76)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u98 Z1829 98),(R Z3092 u59 59),(R (R Z4028 u87 87) u115 115)⟩,⟨Z1043,Z2089,Z3500,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1344,(R u48 Z2333 48),Z3803⟩,⟨(R u15 Z517 15),Z1515,(R u120 Z2794 120),(R Z3939 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1887,(R Z3199 u61 61),Z4049⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),Z3561,Z4167⟩⟩,⟨⟨(R u65 Z239 65),Z1395,(R Z2378 u112 112),Z3847⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1663 1) 34),Z2948,(R Z3982 u87 87)⟩,⟨Z926,(R u98 Z1943 98),Z3317,Z4072⟩,⟨Z1199,(R (R Z2191 u47 47) u59 59),Z3615,Z1199⟩⟩,⟨⟨(R u15 Z317 15),Z1427,(R u34 (R u18 Z2560 18) 34),Z3884⟩,⟨Z663,Z1754,Z2991,(R Z4007 u117 117)⟩,⟨(R u82 Z997 82),(R u48 Z2026 48),Z3445,Z4117⟩,⟨Z1247,(R u48 Z2230 48),Z3686,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3760⟩,⟨(R u65 Z437 65),Z1501,Z2706,(R Z3923 u76 76)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1840 98),Z3111,(R Z4033 u87 87)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2102,Z3536,Z4150⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),(R u48 Z2343 48),Z3810⟩,⟨(R u15 Z524 15),Z1606,(R u120 (R u119 Z2886 119) 120),Z3944⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),(R (R Z3224 u125 125) u128 128),Z4055⟩,⟨Z1132,(R u34 Z2137 34),Z3577,Z1132⟩⟩,⟨⟨Z288,Z1401,(R u48 Z2449 48),Z3858⟩,⟨(R u15 Z630 15),(R u34 Z1723 34),(R Z2963 u125 125),Z3986⟩,⟨Z937,(R u39 Z1959 39),Z3323,Z4077⟩,⟨(R u120 Z1223 120),Z2198,Z3620,(R u120 Z1223 120)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R Z1441 u76 76),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨(R Z670 u79 79),Z1781,Z2997,Z4013⟩,⟨(R u82 Z1009 82),(R (R Z2059 u103 103) u112 112),Z3462,Z4122⟩,⟨Z1256,(R u48 Z2240 48),Z3704,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3787⟩,⟨(R u65 Z447 65),Z1506,(R (R Z2724 u55 55) u61 61),(R Z3929 u76 76)⟩,⟨Z830,(R u39 Z1854 39),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨(R u18 Z1081 18),(R Z2111 u97 97),Z3542,(R Z4155 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1370,Z2361,Z3823⟩,⟨(R u15 Z531 15),(R (R Z1630 u16 16) u31 31),(R u120 (R u119 Z2895 119) 120),Z3951⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R (R Z3228 u94 94) u125 125),(R Z4060 u117 117)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3589,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1407,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3868⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),Z2968,Z3995⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3328,Z4088⟩,⟨(R u120 Z1227 120),(R (R Z2219 u111 111) u123 123),Z3637,(R u120 Z1227 120)⟩⟩,⟨⟨Z401,Z1452,(R (R Z2615 u55 55) u59 59),Z3903⟩,⟨Z701,(R u34 Z1801 34),Z3013,(R Z4017 u87 87)⟩,⟨Z1021,Z2070,Z3467,(R Z4127 u115 115)⟩,⟨Z1265,Z2257,Z3722,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,Z2276,Z3739⟩,⟨(R u1 Z408 1),(R (R Z1470 u31 31) u61 61),Z2655,Z3915⟩,⟨(R Z722 u94 94),(R u98 Z1826 98),Z3085,(R Z4024 u87 87)⟩,⟨Z1037,Z2083,Z3495,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1334 82),(R u48 Z2330 48),Z3794⟩,⟨(R (R Z509 u66 66) u76 76),Z1512,(R Z2776 u56 56),(R (R Z3935 u76 76) u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),Z3195,(R Z4045 u117 117)⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3553,(R Z4161 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1392 u95 95) u123 123),Z2375,Z3840⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨Z917,(R u98 Z1937 98),(R u63 (R u48 Z3270 48) 63),Z4068⟩,⟨Z1185,Z2170,Z3602,Z1185⟩⟩,⟨⟨(R u15 Z314 15),Z1421,Z2541,Z3881⟩,⟨Z652,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2981,Z4003⟩,⟨(R u18 Z981 18),(R u48 (R u39 Z2013 39) 48),Z3341,Z4101⟩,⟨Z1239,(R u48 Z2224 48),Z3680,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,(R (R Z2297 u47 47) u61 61),Z3749⟩,⟨(R u1 Z423 1),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u120 Z2690 120),(R Z3920 u76 76)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1836 98),(R Z3093 u59 59),(R (R Z4029 u87 87) u117 117)⟩,⟨Z1044,Z2091,Z3505,Z4147⟩⟩,⟨⟨(R u65 Z130 65),Z1349,Z2335,Z3805⟩,⟨(R u15 Z518 15),Z1516,(R u120 Z2795 120),Z3941⟩,⟨(R u18 Z894 18),(R (R (R Z1899 u97 97) u103 103) u117 117),(R Z3200 u61 61),Z4050⟩,⟨(R u82 Z1121 82),(R u34 Z2131 34),Z3572,(R u82 Z1121 82)⟩⟩,⟨⟨Z244,Z1398,(R Z2379 u112 112),Z3848⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨Z934,(R u98 Z1948 98),Z3318,(R Z4073 u115 115)⟩,⟨(R Z1205 u56 56),(R (R Z2193 u47 47) u59 59),Z3616,(R Z1205 u56 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1429,(R u34 (R u18 Z2561 18) 34),Z3885⟩,⟨Z664,(R u39 Z1763 39),Z2992,(R Z4008 u117 117)⟩,⟨(R u82 Z998 82),(R u48 Z2029 48),Z3452,(R Z4118 u115 115)⟩,⟨Z1248,Z2233,Z3688,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),Z2309,Z3762⟩,⟨(R u65 Z441 65),Z1502,Z2719,(R Z3924 u76 76)⟩,⟨Z817,(R u98 Z1841 98),Z3112,Z4034⟩,⟨(R (R Z1075 u87 87) u117 117),Z2103,Z3538,Z4151⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1366 u31 31) u59 59),(R u48 Z2344 48),Z3813⟩,⟨(R u15 Z525 15),Z1617,(R u120 (R u119 Z2888 119) 120),Z3945⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4057⟩,⟨Z1135,(R u98 Z2145 98),Z3578,Z1135⟩⟩,⟨⟨Z293,Z1403,(R u48 (R Z2456 u47 47) 48),Z3860⟩,⟨(R u15 Z631 15),(R u34 Z1726 34),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨Z938,(R u39 Z1962 39),Z3324,Z4078⟩,⟨(R u120 Z1224 120),Z2200,Z3632,(R u120 Z1224 120)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R Z1444 u76 76),(R u98 (R u82 Z2587 82) 98),(R Z3900 u87 87)⟩,⟨Z671,(R (R (R Z1795 u97 97) u103 103) u115 115),Z2998,Z4014⟩,⟨(R u82 Z1010 82),Z2064,Z3463,Z4123⟩,⟨Z1259,(R u48 Z2241 48),Z3706,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),(R (R Z2326 u111 111) u125 125),Z3789⟩,⟨(R u65 Z449 65),Z1507,(R (R Z2726 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1855 39),(R (R Z3120 u123 123) u128 128),Z4040⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),Z3543,(R Z4156 u115 115)⟩⟩,⟨⟨(R u1 Z206 1),Z1381,Z2362,Z3830⟩,⟨Z536,(R (R Z1631 u16 16) u31 31),(R u120 Z2897 120),Z3953⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3591,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z303,Z1411,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3873⟩,⟨Z637,(R u98 Z1737 98),Z2969,Z3996⟩,⟨Z970,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3333,(R Z4091 u115 115)⟩,⟨(R u120 Z1228 120),(R Z2220 u123 123),Z3639,(R u120 Z1228 120)⟩⟩,⟨⟨Z402,Z1453,(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨Z702,(R u34 Z1802 34),Z3015,(R Z4018 u87 87)⟩,⟨Z1023,Z2074,Z3488,(R Z4128 u117 117)⟩,⟨Z1268,(R (R Z2271 u76 76) u112 112),Z3724,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2281,Z3741⟩,⟨(R u1 Z417 1),(R (R Z1471 u31 31) u61 61),Z2656,Z3916⟩,⟨(R Z723 u94 94),(R u98 Z1827 98),Z3086,(R Z4026 u87 87)⟩,⟨Z1038,Z2086,Z3496,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,(R u48 Z2331 48),Z3799⟩,⟨Z512,Z1513,(R Z2779 u56 56),(R Z3937 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1872,Z3196,Z4047⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3559,Z4165⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R Z2376 u112 112),Z3841⟩,⟨Z618,(R (R Z1657 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨Z922,(R u98 Z1938 98),(R u63 Z3271 63),Z4069⟩,⟨Z1187,Z2174,Z3613,Z1187⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1424,(R u34 (R u18 Z2551 18) 34),Z3882⟩,⟨Z653,Z1746,Z2989,(R Z4005 u115 115)⟩,⟨(R u18 Z983 18),(R u48 (R u39 Z2016 39) 48),Z3422,Z4114⟩,⟨Z1242,(R u48 Z2228 48),Z3683,Z1242⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3756⟩,⟨(R u1 Z424 1),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u120 Z2691 120),(R Z3921 u76 76)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1837 98),(R Z3094 u59 59),(R Z4031 u87 87)⟩,⟨Z1048,Z2093,Z3517,Z4148⟩⟩,⟨⟨Z139,Z1355,(R u48 Z2341 48),Z3806⟩,⟨(R u15 Z519 15),Z1525,Z2799,Z3942⟩,⟨(R u18 Z898 18),(R (R (R Z1901 u97 97) u103 103) u117 117),(R Z3201 u61 61),Z4051⟩,⟨(R Z1126 u94 94),(R u34 Z2132 34),Z3574,(R Z1126 u94 94)⟩⟩,⟨⟨Z275,Z1399,(R Z2381 u112 112),Z3849⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z935,(R u98 Z1949 98),Z3319,(R Z4074 u117 117)⟩,⟨(R Z1208 u56 56),(R (R Z2195 u47 47) u59 59),Z3618,(R Z1208 u56 56)⟩⟩,⟨⟨(R u39 Z319 39),Z1433,(R u98 (R u82 Z2577 82) 98),Z3886⟩,⟨(R Z665 u79 79),(R u39 Z1764 39),Z2994,Z4011⟩,⟨(R u82 Z1000 82),(R u120 Z2053 120),Z3456,(R Z4119 u117 117)⟩,⟨Z1251,(R u48 Z2235 48),Z3697,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1302 18),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨(R u65 Z443 65),Z1503,(R (R Z2721 u55 55) u61 61),(R Z3925 u76 76)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1850,Z3113,Z4035⟩,⟨Z1076,Z2106,Z3539,Z4152⟩⟩,⟨⟨Z194,(R (R Z1367 u31 31) u59 59),(R u48 Z2345 48),Z3816⟩,⟨(R u15 Z529 15),(R Z1628 u31 31),(R u120 (R u119 Z2889 119) 120),Z3946⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4058⟩,⟨Z1141,(R u98 Z2148 98),Z3579,Z1141⟩⟩,⟨⟨(R Z296 u66 66),Z1404,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3861⟩,⟨(R u15 Z632 15),(R u34 (R Z1729 u2 2) 34),Z2965,Z3988⟩,⟨Z940,(R u39 Z1965 39),Z3325,Z4081⟩,⟨Z1225,Z2211,Z3633,Z1225⟩⟩,⟨⟨Z353,(R Z1446 u76 76),Z2597,Z3901⟩,⟨(R Z694 u16 16),Z1799,Z3003,Z4015⟩,⟨(R u82 Z1011 82),Z2065,Z3464,Z4125⟩,⟨Z1260,(R u48 Z2242 48),Z3719,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),(R Z2327 u125 125),Z3791⟩,⟨(R u65 Z450 65),Z1508,Z2753,(R Z3932 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1860,(R (R Z3122 u123 123) u128 128),Z4042⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),Z3545,(R Z4157 u115 115)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1389 u95 95) u123 123),Z2363,Z3835⟩,⟨Z554,Z1649,(R (R u120 Z2911 120) u128 128),(R Z3955 u115 115)⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R u63 Z3265 63),Z4063⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3595,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1412,Z2488,Z3874⟩,⟨Z643,(R u98 Z1739 98),Z2971,Z3997⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3335,(R Z4093 u117 117)⟩,⟨(R Z1229 u87 87),(R (R Z2221 u111 111) u123 123),Z3641,(R Z1229 u87 87)⟩⟩,⟨⟨Z403,Z1455,(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨Z712,(R u34 Z1810 34),Z3016,(R Z4019 u87 87)⟩,⟨Z1025,Z2076,Z3489,Z4130⟩,⟨Z1273,(R (R Z2272 u76 76) u112 112),Z3733,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
