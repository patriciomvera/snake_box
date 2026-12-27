import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2076273 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094042157) (lf 66526963769431) (lf 3547567)) (node (lf 25840603750407) (lf 1396146674501828646) (lf 7047274535) (lf 3408249)) (node (lf 30238650327047) (lf 811075) (lf 134706483716307) (lf 286750)) (node (lf 1288047087694561294) (lf 1712331) (lf 3383707) (lf 548928))) (node (node (lf 4764917767) (lf 97318524510351) (lf 51133398278219) (lf 3162451)) (node (lf 97317584773257) (lf 35737953443865) (lf 13282128667113555558440) (lf 9663963152)) (node (lf 119307280507017) (lf 126457260597382) (lf 139104933028083) (lf 12214255651)) (node (lf 53330676293661) (lf 14027399313) (lf 3490077) (lf 16241279043))) (node (node (lf 84122371432583) (lf 11879694480) (lf 68725987057749) (lf 3318163)) (node (lf 5570256915) (lf 103916399583387) (lf 130307900334251) (lf 10200793112)) (node (lf 50029859659795) (lf 15638143177) (lf 1693419987324829752) (lf 11677646894)) (node (lf 88859811084653856798556166) (lf 16242073746) (lf 3457321) (lf 16643981402))) (node (node (lf 11476787339) (lf 133602945163411) (lf 1585320401323098144) (lf 3244397)) (node (lf 86321931657363) (lf 11658900734477227884572) (lf 843823) (lf 10469228572)) (node (lf 85837127663781805736230924) (lf 5167996941) (lf 139104597278908) (lf 126456051843126)) (node (lf 3825541129) (lf 14832836821) (lf 3522871) (lf 138553901154406)))) (node (node (node (lf 1138823) (lf 7315365933) (lf 66526426882073) (lf 3260741)) (node (lf 96216999387271) (lf 101717107957911) (lf 128108608643271) (lf 3539321)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 134156727894194) (lf 524318)) (node (lf 18144022470673) (lf 1712271) (lf 3244303) (lf 827456))) (node (node (lf 10134610055) (lf 792729753094504590) (lf 12765561280206010400794) (lf 3408215)) (node (lf 7674638247921714299016) (lf 12416639129) (lf 16712016073) (lf 9664200720)) (node (lf 7969714099905612644488) (lf 5973352521) (lf 16980549875) (lf 704547)) (node (lf 10805805200) (lf 1728595) (lf 3440927) (lf 786518))) (node (node (lf 109961364447366) (lf 63225610002451) (lf 68725987057693) (lf 3490145)) (node (lf 14161191059) (lf 103366643761306) (lf 129758144512170) (lf 102264782405656)) (node (lf 50031738707979) (lf 1663051) (lf 136905574121656) (lf 126455514972206)) (node (lf 127005338427527) (lf 7852433491) (lf 3440943) (lf 15704342624))) (node (node (lf 13624500363) (lf 1466517) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 14295441557) (lf 16980091037) (lf 15906513073) (lf 102265050841116)) (node (lf 121506572230805) (lf 7315628109) (lf 3162371) (lf 138550679928886)) (node (lf 32438747488267) (lf 16443416725) (lf 3473723) (lf 136355683172466)))) (node (node (node (lf 1105927) (lf 26941189316623) (lf 66526963769369) (lf 3211591)) (node (lf 11745222791) (lf 101167352037526) (lf 127558852821190) (lf 3391869)) (node (lf 100065759912070) (lf 14228750536) (lf 2007157) (lf 786462)) (node (lf 35736342749209) (lf 114362766901390) (lf 3326229) (lf 16643981376))) (node (node (lf 13355901063) (lf 1450033) (lf 1810525) (lf 3293529)) (node (lf 1543675923) (lf 1531963) (lf 7315742795) (lf 9664462864)) (node (lf 1269787) (lf 5973286921) (lf 16712114389) (lf 15704342563)) (node (lf 417827) (lf 50033618214931) (lf 3178789) (lf 16241279062))) (node (node (lf 2885804043) (lf 12550856883) (lf 105181121531399715324264476) (lf 3195235)) (node (lf 12013756563) (lf 35738222026781) (lf 13429720636300764741676) (lf 10201284632)) (node (lf 102814874558603) (lf 12175328511995280900106) (lf 68727329235005) (lf 138550143057966)) (node (lf 126455515504774) (lf 5973385237) (lf 3162419) (lf 15435874405))) (node (node (lf 112710479126669) (lf 2007225) (lf 16242262243) (lf 3391859)) (node (lf 17044108140551) (lf 35737953509409) (lf 15839396016) (lf 10469720092)) (node (lf 6936696433977169445004) (lf 13758980237) (lf 3260675) (lf 12482986042)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 3309885) (lf 129204361715851)))) (node (node (node (lf 1543626759) (lf 3154468879) (lf 136354006204616) (lf 3342667)) (node (lf 82208726765350394861289480) (lf 35737953558553) (lf 127008761233574) (lf 3539325)) (node (lf 84628054252200188107210760) (lf 12027736542807803314182) (lf 68727597867093) (lf 16241279006)) (node (lf 53330676293663) (lf 1513254010118275088) (lf 3522841) (lf 786499))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 53332555816989) (lf 3490139)) (node (lf 1812127763) (lf 1414163272303001626) (lf 7181459499) (lf 133050571571216)) (node (lf 50029859676187) (lf 15638012103) (lf 66528305946681) (lf 100067235512366)) (node (lf 1368103) (lf 102158438020455122562727954) (lf 3309861) (lf 827482))) (node (node (lf 10403029131) (lf 16308986035) (lf 121510263619740) (lf 3211625)) (node (lf 15944596496403) (lf 35738221912093) (lf 16980484301) (lf 128653061865496)) (node (lf 33537319477275) (lf 1679437) (lf 1711436585126035516) (lf 12214517814)) (node (lf 7046766631) (lf 14564368595) (lf 3359031) (lf 16912449637))) (node (node (lf 17043571204107) (lf 1499191) (lf 958565) (lf 3309941)) (node (lf 47832447000599) (lf 1441187618644951072) (lf 1666395641519816786) (lf 128653330300956)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3449251) (lf 128655343566906)) (node (lf 128655344099466) (lf 53332287348821) (lf 3440961) (lf 128655344099466))))) (node (node (node (node (lf 548871) (lf 3288702989) (lf 53332287348761) (lf 3178821)) (node (lf 9961448974183116652550) (lf 1396146674501828630) (lf 6913024071) (lf 3424633)) (node (lf 47830836371463) (lf 598083) (lf 134706483716275) (lf 11677319198)) (node (lf 1288046537603203086) (lf 14027415695) (lf 3178761) (lf 704576))) (node (node (lf 4765048839) (lf 97318524477583) (lf 51133398278171) (lf 3277139)) (node (lf 114910844559497) (lf 66524816023593) (lf 16712016103) (lf 95667175669776)) (node (lf 119307817394313) (lf 1646665) (lf 136905641320661) (lf 12482723875)) (node (lf 53330676293657) (lf 1712273) (lf 3522845) (lf 16643981379))) (node (node (lf 110511187370119) (lf 1466419) (lf 53332555767837) (lf 3375457)) (node (lf 5570453523) (lf 102816351084699) (lf 130307900137643) (lf 10200834072)) (node (lf 32437673615371) (lf 14564270217) (lf 136905641238745) (lf 11677679662)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3244331) (lf 16912449626))) (node (node (lf 13624270987) (lf 133603213598867) (lf 1585320401323032608) (lf 3309933)) (node (lf 10268876947) (lf 12685107357) (lf 201217742258222) (lf 10469269532)) (node (lf 88521223397525) (lf 6241787981) (lf 139104060407996) (lf 128655075131446)) (node (lf 7046897705) (lf 16443449557) (lf 3359035) (lf 133056611369066)))) (node (node (node (lf 1204359) (lf 7315234829) (lf 66526963769429) (lf 3293509)) (node (lf 9731956871) (lf 100617327796375) (lf 128108608643239) (lf 3187075)) (node (lf 100615582834823) (lf 1679561) (lf 134156727763122) (lf 548894)) (node (lf 35736342749213) (lf 1663175) (lf 3457297) (lf 15435874368))) (node (node (lf 11208351879) (lf 96768768688270) (lf 1558296054712647706) (lf 3424599)) (node (lf 7674638256168252850316) (lf 16711622839) (lf 136355080093896) (lf 9664225296)) (node (lf 7969822190145161576596) (lf 7047094345) (lf 16443662549) (lf 737315)) (node (lf 10805772432) (lf 50033618231379) (lf 3473695) (lf 827478))) (node (node (lf 1138699) (lf 11289668611578869858322) (lf 68725718556701) (lf 3514795)) (node (lf 10403111059) (lf 102816283967642) (lf 129758144315562) (lf 10201071640)) (node (lf 85231410240267290920763402) (lf 58829979623499) (lf 136905573990584) (lf 128654538260526)) (node (lf 127005875298439) (lf 5704933397) (lf 3457327) (lf 16241279072))) (node (node (lf 7453250302387237781643) (lf 2007219) (lf 133606435250403) (lf 3309935)) (node (lf 1237015) (lf 138551150198940) (lf 15638077617) (lf 10469507100)) (node (lf 121506572230797) (lf 6241755149) (lf 3187075) (lf 12482773050)) (node (lf 90068884478223274941366282) (lf 9003002018649834406036) (lf 3506491) (lf 138554706460786)))) (node (node (node (lf 1006706695) (lf 3288719399) (lf 103972048106303450790821912) (lf 3293511)) (node (lf 1187857) (lf 100617260679318) (lf 127558852821158) (lf 3416479)) (node (lf 100065692762246) (lf 1630279) (lf 68727597867123) (lf 827422)) (node (lf 53328528793625) (lf 1712209) (lf 3375385) (lf 16912449600))) (node (node (lf 13356032135) (lf 35737416622125) (lf 53332555817045) (lf 3359067)) (node (lf 1812111379) (lf 33539064487963) (lf 7315742763) (lf 9664503824)) (node (lf 17044376608787) (lf 7047028745) (lf 16980549845) (lf 16241279011)) (node (lf 811043) (lf 63227757748243) (lf 3195173) (lf 16643981398))) (node (node (lf 5033287691) (lf 12282388627) (lf 139103053717661) (lf 3309923)) (node (lf 14161240211) (lf 68723839311931) (lf 16980484331) (lf 10201333784)) (node (lf 85772310036618) (lf 15772262603) (lf 1711436585663037532) (lf 102266795671606)) (node (lf 126456052375686) (lf 7852499029) (lf 3277107) (lf 15704342629))) (node (node (lf 112159850864778) (lf 2007229) (lf 827491) (lf 3424627)) (node (lf 30238650343447) (lf 1441187618913452080) (lf 15570960560) (lf 10469769244)) (node (lf 8117288054694580748428) (lf 14832771277) (lf 3293443) (lf 12483035194)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 3350935) (lf 129205167022219)))) (node (node (node (lf 2617368583) (lf 3154436111) (lf 119311240331416) (lf 3211601)) (node (lf 82209907429036952849072140) (lf 66524816023607) (lf 1908841) (lf 3383707)) (node (lf 84628054252200188107194376) (lf 15503794375) (lf 13724918087124272316500) (lf 16643981342)) (node (lf 35736342732825) (lf 1712333) (lf 3244315) (lf 827459))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 68725718605909) (lf 3539291)) (node (lf 3422740499) (lf 1414163272302936090) (lf 7181262891) (lf 136349106503696)) (node (lf 50029725442067) (lf 14564335817) (lf 1693419988130267224) (lf 102266258800686)) (node (lf 56628540153895) (lf 133604958691475) (lf 3326245) (lf 15435874394))) (node (node (lf 11476770955) (lf 16308920467) (lf 138553297895580) (lf 3309929)) (node (lf 46731190542357) (lf 68723839311917) (lf 138554371817676) (lf 133051108442136)) (node (lf 51131384569883) (lf 5436448843) (lf 139104127525053) (lf 12214550582)) (node (lf 3825606697) (lf 14832804051) (lf 3408183) (lf 128658296356966))) (node (node (lf 17043571204103) (lf 31339772796967) (lf 1892455) (lf 3342709)) (node (lf 30238650327059) (lf 581699) (lf 1666395641519816754) (lf 133051376877596)) (node (lf 17044242358287) (lf 14832738445) (lf 3482023) (lf 133053390143546)) (node (lf 3288703019) (lf 66526426882133) (lf 3473729) (lf 3288703019))))) (node (node (node (node (lf 548875) (lf 7315267629) (lf 66526426882121) (lf 3195205)) (node (lf 96216999387275) (lf 1396146674501730326) (lf 6913024039) (lf 3449251)) (node (lf 47832447049751) (lf 630851) (lf 133605898215603) (lf 12214255646)) (node (lf 1318945) (lf 1712327) (lf 3260681) (lf 737344))) (node (node (lf 10134560903) (lf 96218744414351) (lf 51133398212635) (lf 3342675)) (node (lf 114910844690577) (lf 66524816023577) (lf 15638257865) (lf 100065222246416)) (node (lf 119309428072601) (lf 5436416071) (lf 16712114419) (lf 524323)) (node (lf 53330676293649) (lf 14027432081) (lf 3359007) (lf 16912449603))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 68725987057741) (lf 3408225)) (node (lf 10134659219) (lf 103366643826858) (lf 129207851638955) (lf 95667712540696)) (node (lf 50029859659787) (lf 15638012041) (lf 136905641107641) (lf 11677728814)) (node (lf 100617059360903) (lf 5973385299) (lf 3309867) (lf 827488))) (node (node (lf 11476885643) (lf 1515699) (lf 1585320401054597152) (lf 3162479)) (node (lf 10537345173) (lf 16980091067) (lf 15906709713) (lf 95667980976156)) (node (lf 103914654638235) (lf 7315529805) (lf 1139544861982818492) (lf 133053121708086)) (node (lf 89464347826477860678582280) (lf 14564368533) (lf 3391803) (lf 136355146301546)))) (node (node (node (lf 1204363) (lf 1433647) (lf 53332287332377) (lf 3342661)) (node (lf 11745239183) (lf 101167352135846) (lf 128108608413863) (lf 3219847)) (node (lf 83573018345606) (lf 1745097) (lf 1099011914909499570) (lf 704542)) (node (lf 53328528793629) (lf 1663119) (lf 3178773) (lf 15704342592))) (node (node (lf 13355835527) (lf 96768768655502) (lf 1558296054712582170) (lf 3490135)) (node (lf 7674638256168252850312) (lf 136901614297241) (lf 1925227) (lf 9664380944)) (node (lf 7969822186296669536392) (lf 5436416009) (lf 139104933028053) (lf 786467)) (node (lf 319523) (lf 63228026200147) (lf 3490079) (lf 15435874390))) (node (node (lf 1006739467) (lf 11289920813158002606098) (lf 68725718491165) (lf 3539297)) (node (lf 12013723795) (lf 1548349) (lf 129207784521898) (lf 10201096216)) (node (lf 85232590957988797898440714) (lf 50032947060747) (lf 136904768684216) (lf 133052584837166)) (node (lf 100067236438150) (lf 6241853525) (lf 3522863) (lf 16643981408))) (node (node (lf 42333143965709) (lf 1548473) (lf 15705358563) (lf 3482023)) (node (lf 17044108140563) (lf 35738222010417) (lf 15839592656) (lf 10469531676)) (node (lf 103914654638221) (lf 14832738507) (lf 3195139) (lf 12482797626)) (node (lf 102816082649227) (lf 48934106587159) (lf 3522875) (lf 138555109113976)))) (node (node (node (lf 2617319431) (lf 3288719375) (lf 136903762026649) (lf 3342663)) (node (lf 44531361898509) (lf 1515577) (lf 1044962122311188646) (lf 3441021)) (node (lf 1253401) (lf 56630687899719) (lf 66528306159701) (lf 15435874334)) (node (lf 35736342749201) (lf 53331750395921) (lf 3424537) (lf 704579))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 53332555817037) (lf 3391835)) (node (lf 3422724115) (lf 11584825526706189451290) (lf 59930565173323) (lf 126453501706256)) (node (lf 17044376608779) (lf 14027399367) (lf 1135043461982863572) (lf 16643981347)) (node (lf 827437) (lf 102157552558725185994768402) (lf 3227941) (lf 16912449622))) (node (node (lf 5033385995) (lf 16308953267) (lf 139103053652125) (lf 3342691)) (node (lf 14161436819) (lf 68723570860077) (lf 15906726093) (lf 10201374744)) (node (lf 102264984453258) (lf 15772246155) (lf 1711436585663037500) (lf 12214337590)) (node (lf 3288670247) (lf 6241820693) (lf 3309875) (lf 16241279077))) (node (node (lf 112160656171146) (lf 2007189) (lf 860261) (lf 3506547)) (node (lf 47830836387863) (lf 1441187618913452064) (lf 1990771) (lf 10469810204)) (node (lf 8117414157133615939732) (lf 15906513101) (lf 3326211) (lf 12483076154)) (node (lf 102266259726474) (lf 1540278906820018198) (lf 3375425) (lf 102266259726474)))) (node (node (node (lf 4764852231) (lf 11142049619144025096206) (lf 136354006204568) (lf 3244369)) (node (lf 82209907429036952849072136) (lf 66524279136297) (lf 66527500755017) (lf 85771570872336)) (node (lf 101715631349911) (lf 13490512007) (lf 13724936101522781798484) (lf 16912449566)) (node (lf 35736342732817) (lf 14027432081) (lf 3326235) (lf 15435874371))) (node (node (lf 9740205152083120300038) (lf 11215841098488869093392) (lf 68725718605901) (lf 3244381)) (node (lf 5570224147) (lf 1414162721943142426) (lf 13355929156955920744490) (lf 138548129792016)) (node (lf 50031738724379) (lf 15638077641) (lf 1693419988130267192) (lf 11677466670)) (node (lf 30239724199943) (lf 16242082003) (lf 3162407) (lf 15704342618))) (node (node (lf 13624254603) (lf 102816619585683) (lf 138553297830044) (lf 3391851)) (node (lf 1243039678253408274) (lf 68723839311901) (lf 876647) (lf 136349643374616)) (node (lf 85837127663781805736280084) (lf 6241755211) (lf 139104597410012) (lf 12214599734)) (node (lf 3288670217) (lf 16443416787) (lf 3424567) (lf 133056342933606))) (node (node (lf 25840603766799) (lf 31339772796951) (lf 7047274595) (lf 3252619)) (node (lf 47830836371475) (lf 614467) (lf 1666395641519685682) (lf 136349911810076)) (node (lf 1288047087694594070) (lf 15906480269) (lf 3514795) (lf 136351925076026)) (node (lf 4094009387) (lf 48934106603545) (lf 3506497) (lf 4094009387))))) (node (node (node (node (lf 9518817198302440800262) (lf 4094009357) (lf 48934106505241) (lf 3227973)) (node (lf 9731956875) (lf 1396146124410372118) (lf 6912794663) (lf 3506553)) (node (lf 47832446984199) (lf 630857) (lf 134156727894226) (lf 12482723870)) (node (lf 18144022470681) (lf 14027382927) (lf 3211535) (lf 786496))) (node (node (lf 11208302727) (lf 96768768688294) (lf 1558296054712647754) (lf 3359063)) (node (lf 7674566190327676371080) (lf 66524279021593) (lf 136904835915977) (lf 102264245534736)) (node (lf 6789122479188201341064) (lf 5973286983) (lf 139104664576213) (lf 548899)) (node (lf 88521223381137) (lf 14027399313) (lf 3408159) (lf 737366))) (node (node (lf 109960827576454) (lf 63225878470707) (lf 53332555702301) (lf 3440993)) (node (lf 10403094675) (lf 103366643826842) (lf 129758144512202) (lf 100065759117336)) (node (lf 50031738740763) (lf 8560262142083443769480) (lf 136905574121688) (lf 11677769774)) (node (lf 127005875364007) (lf 6241820755) (lf 3326251) (lf 15435874400))) (node (node (lf 13624369291) (lf 1548467) (lf 1859683) (lf 3211631)) (node (lf 117108525703317) (lf 139100906021021) (lf 15906709681) (lf 100066027552796)) (node (lf 121506840682651) (lf 5436448781) (lf 1139544861982818492) (lf 136351656640566)) (node (lf 1400875) (lf 16443482325) (lf 3440955) (lf 138554169589866)))) (node (node (node (lf 9799024774) (lf 3288719403) (lf 66526963769417) (lf 3162439)) (node (lf 11745222795) (lf 101167352135830) (lf 127008828350631) (lf 3375485)) (node (lf 100065759912082) (lf 1745101) (lf 133605831098546) (lf 737310)) (node (lf 18144022437905) (lf 1630351) (lf 3277077) (lf 16241279040))) (node (node (lf 11208417415) (lf 96218677297294) (lf 1558295504352788506) (lf 3539287)) (node (lf 1204243) (lf 16711622809) (lf 7315742819) (lf 9664413712)) (node (lf 7969822190145161560200) (lf 7047159881) (lf 16980582645) (lf 15435874339)) (node (lf 352291) (lf 63228026216531) (lf 3522847) (lf 15704342614))) (node (node (lf 1812062219) (lf 11289920815357025861650) (lf 105181121517887267174711324) (lf 3162467)) (node (lf 14161207443) (lf 35738222026797) (lf 1941613) (lf 10201251864)) (node (lf 102814874558611) (lf 58829979607051) (lf 2072701) (lf 136351119769646)) (node (lf 126456052433063) (lf 7852466261) (lf 3244337) (lf 16912449632))) (node (node (lf 86321394720907) (lf 1515669) (lf 16242229475) (lf 3359091)) (node (lf 47830433718291) (lf 35738221944865) (lf 15839592624) (lf 10469687324)) (node (lf 121508719763613) (lf 15906480331) (lf 3227907) (lf 12482953274)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 3277117) (lf 129205167055019)))) (node (node (node (lf 4764803079) (lf 3154468903) (lf 136903761928345) (lf 3162443)) (node (lf 44533509398543) (lf 35737953558569) (lf 127558852591782) (lf 3506557)) (node (lf 84628054252200188107210772) (lf 56630687883271) (lf 68727329415253) (lf 15704342558)) (node (lf 53328528793617) (lf 53331750363153) (lf 3490073) (lf 737347))) (node (node (lf 1122313) (lf 35737416622097) (lf 68725987057755) (lf 3440987)) (node (lf 5570207763) (lf 1414163272303001642) (lf 7181459531) (lf 128652524994576)) (node (lf 32437673631771) (lf 14564270279) (lf 2039929) (lf 16912449571)) (node (lf 1315106069726691362) (lf 102158438002440724053245970) (lf 3260709) (lf 786522))) (node (node (lf 5033517067) (lf 12550824083) (lf 138553297895628) (lf 3178857)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 139104127639757) (lf 126454038577176)) (node (lf 1286173) (lf 128656552321162) (lf 1711436585662906428) (lf 12214362166)) (node (lf 3825541159) (lf 7852433429) (lf 3326259) (lf 16643981413))) (node (node (lf 1171471) (lf 1098981675520901268) (lf 893029) (lf 3539315)) (node (lf 47830433718279) (lf 1441187618913386528) (lf 64329148424243) (lf 126454307012636)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3350935) (lf 126456320278586)) (node (lf 128654538793098) (lf 1777753) (lf 3408193) (lf 128654538793098)))) (node (node (node (lf 2617434119) (lf 97318524510375) (lf 136354006106264) (lf 3293521)) (node (lf 79724190736521) (lf 66524279136281) (lf 66527500754985) (lf 9663922192)) (node (lf 119307817394327) (lf 15503777927) (lf 13724936103172250566740) (lf 11677319203)) (node (lf 53328528777233) (lf 1712329) (lf 3391773) (lf 15704342595))) (node (node (lf 9740205152083657170950) (lf 11879702673) (lf 68725718605853) (lf 3342685)) (node (lf 3422773267) (lf 103916399648939) (lf 130307900334283) (lf 85772107743256)) (node (lf 32437673615379) (lf 14027399305) (lf 1693419988130136120) (lf 11677491246)) (node (lf 56628540203047) (lf 14228807826) (lf 3309863) (lf 16241279066))) (node (node (lf 10403045515) (lf 133603213631667) (lf 1585320401323098192) (lf 3457387)) (node (lf 1243039678521843730) (lf 68723570745373) (lf 876591) (lf 138548666662936)) (node (lf 85837127663781805736280076) (lf 7315497035) (lf 139104597409980) (lf 12214640694)) (node (lf 7046832169) (lf 14295916693) (lf 3506487) (lf 136354877866086))) (node (node (lf 25840603750411) (lf 11437233557518980268054) (lf 7047274567) (lf 3375481)) (node (lf 47832446984211) (lf 680003) (lf 1666395090623021106) (lf 138548935098396)) (node (lf 1288047087694594062) (lf 14027415751) (lf 3547567) (lf 138550948364346)) (node (lf 7315234859) (lf 53332287348809) (lf 3522881) (lf 7315234859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16923f7c33b0621 0x1fce2fa87f18d36 0x1a142e447f582fa 0x1fde34d85f48b93) (w 0x6643fcc14702f9 0x1fee3e0871b0efa 0xbe42ffc57f0bfd 0xbe42be85fc8ffb)) (q (w 0x4c416347ff8b5a 0x200e34286829003 0x201e29e88058bf2 0x51c3b9480985f2) (w 0x203623584909017 0x1a0c407c6850c8d 0x204e29f84651023 0x190a40ac19908c9))) (q (q (w 0x1a6c33f48178fe2 0x206e34d86429033 0x190c2f1c69b0bc5 0x19042dc481d8576) (w 0x207e18481b70c16 0x1762410c261001d 0xa5414748199032 0xe741d083109047)) (q (w 0x20962be86868743 0x5fc2d7c57f0b5d 0x7bc1174827828e 0x20ae12f828e9053) (w 0x20b608581c50521 0x16aa417c501098d 0x1fe2418c5cb0cda 0x20d60cc8833820a)))) (q (q (q (w 0x20de17a82d10de1 0x20e638181ef0e0d 0xa3a41dc109051d 0x51c0bf483d81d6) (w 0x1ac2420c199107f 0x3a421c199032a 0x1a2c2e8484584c6 0x6dc12685b10ba3)) (q (w 0x212614d8280908f 0x212e19c848d0955 0xc42426c2d305e5 0x18c265484f8736) (w 0xb3440040638456 0x64c07981809003 0x214e2f185f490a3 0x134c2764855856e))) (q (q (w 0x21660e3849290af 0x1cf43aa878b0946 0x217626984c690b7 0x217e17b87f30301) (w 0x218634886930c89 0x1a3a431c2e7058d 0x192c32448658b02 0x118c434c5fd10cf)) (q (w 0x15e62bc85dc90d7 0x205c231486d850a 0x1a4434985f690df 0x3a439c2f710e3) (w 0x21de0a7887582a2 0x190c319c69b0c65 0x21ee2be85ea90f3 0x169c43ec6930bc9))))) (q (q (q (q (w 0x21ee43d863890ff 0x1a3a440c8770ee1 0x21ac17b48838c66 0x221e43482f6910b) (w 0x17622bdc57b0b95 0x209429f45cb8d36 0x2226402853e904b 0xa14445c5cb0be9)) (q (w 0x223e12182b8911b 0xa14448c57d0bbd 0x1a1431548938b5a 0xfcc44bc5a9112b) (w 0x226e34d86269133 0x15e42d4489d8cfe 0x16b44488286913f 0x228e06581129143))) (q (q (w 0x18b22e6c57f0b99 0xa6c3d94825904a 0xa4a452c7830eb2 0x10043b348a7838e) (w 0x190a454c75d0eb2 0x1a4c34848ab9136 0x15f62be85ac915b 0xbdc2d6c7f70c4d)) (q (w 0x1e1c14d87cc8fef 0x180c18448af8eba 0x22ce27084a09163 0x15de0db85770b75) (w 0x16ee0f6808f045d 0x152a45ac62707e5 0x19416248b78a42 0x7b400748b9858e)))) (q (q (q (w 0x22f60f784ca9177 0x142245fc87d0bb5 0x11ac26448c18a42 0x231634986349187) (w 0x232621588c78c52 0x10aa465c4a30fc1 0x128c3d648cd875e 0x17262e485dc919f)) (q (w 0x125a2eec8990301 0x71c11748d1838e 0x23561d787ba91a7 0xb4437f48d78fba) (w 0xb4437b48d985a6 0xb443bd48db8eee 0x7b411748dd8df6 0x1c1c2dd800e91bf))) (q (q (w 0x1ffe3ff81808b77 0x238637981390f6d 0x238e04781ed0455 0x13c4277833d0955) (w 0x239e12882c491cb 0x23a6084825d051d 0x23ae19d834109e5 0x23b63a084010e9d)) (q (w 0x23be3a284df0f91 0x1bcc3e7843f0f6d 0xe7c252834691e3 0x23ce1638772868f) (w 0x19ca47ac23705f1 0x1a6c33746738d0a 0x23e626784ee91ef 0x155c47dc87105e9)))))) (q (q (q (q (q (w 0x19c434985da91fb 0x2196432866e8bb7 0x23fe132826d058d 0xbd2480c8ad0d01) (w 0x214c15c49038bea 0x17262e48280920b 0x16c4483c68b0ad1 0x14f2484c1b7000e)) (q (w 0x145429f490b8936 0x2436208853e8a2b 0xb1a487c5130e35 0x1a4c3384911859a) (w 0x244e11884f08ce3 0x90c2c0866f09f5 0x243c38e45818bea 0x15ac2b480068cdf))) (q (q (w 0xa1440c85408ad7 0x24560fc822e921f 0xb1c2fa82cd05e9 0xa6414d86dc922f) (w 0x214e42982ba9233 0x246e39c829b0e79 0xaf248ec39f0621 0x15fc2f6491f848e)) (q (w 0x17b628985568aff 0x154a486c29f1219 0xa6c17c49218892 0x249626984c89247) (w 0x1582493c1ef0455 0x1572494c511059a 0xa6c384492b89a6 0x24be4458282925b)))) (q (q (q (w 0x24c621885110ac1 0x197a45fc8bf056d 0x1a4c32e465f8cda 0x24ce25284ec8cbb) (w 0x188249ac4cf09d9 0xed4310c6030d16 0x144429f49378612 0x185e34586169273)) (q (w 0xa1249dc49b0a81 0xa7c3c8493d8372 0x250618d8490927f 0xc424a1c2d70dd5) (w 0x12ac276494587c2 0x25262678912928f 0x15324a5c3db0621 0x18a24a6c54704e2))) (q (q (w 0x14fa2f2c5e50d26 0x2546289894f8812 0xc2400389070c05 0x254e12f8292920f) (w 0x15724aac25f0595 0x4f4377495787c6 0x221c23049598f4e 0x116c187845c910f)) (q (w 0xb1c136828e88b7 0xf9c283445d84be 0x257644582f892b7 0x257e39c807d0d49) (w 0xfc24b0c5610ea1 0x205c2304963912e 0x5f24b3c17d12cb 0xb5c15d496981ea))))) (q (q (q (q (w 0x25b612f850e92d7 0xa3a4b7c48f08dd 0x1a4c2d3497184a6 0x25d6235850692e7) (w 0x6024bbc87f0575 0xbd24bcc283113e 0x222417a497b85ba 0x25f61bc84da9113)) (q (w 0x141c24d85110a75 0x128c279497f8922 0x260e45584649303 0x25cc31a498587e6) (w 0x51c21687f90c6b 0x1c03d839892e7 0x1a2c34685690c36 0x14c18486030c0a))) (q (q (w 0xeac483456986b6 0x126c27949878762 0x262617c85410462 0x25f4276498b854a) (w 0x9ac13982c492fb 0x263e40b8464931b 0x22624c8c13702f9 0x264e4b480f50806)) (q (w 0x11824cac4370859 0x2666215899790f2 0x18e427c864b0ce9 0x15d42f986189337) (w 0x1cea4cec00706a2 0x97c284499f84be 0x268e29585069343 0x66439e49a588d6)))) (q (q (q (w 0x2246448862c934f 0xa0a4d4c2c70e75 0x227c14149ab8486 0x1d424d7c17d135b) (w 0x9942a549b189a6 0x18ac40784609367 0x203e03b83908c57 0x192c2ef8487050d)) (q (w 0x26c24dac1050c92 0x6024d8c461086e 0x5f24dbc3f1112e 0x22640be498f931e) (w 0x26c24dcc1051133 0x1fe42d2869b0c86 0x41447689a70b4b 0x1d043a187030e8a))) (q (q (w 0x1c0c2d2873a9363 0x26ee17386e48b4b 0x26f621b84390ea2 0x190c4da869b1169) (w 0x10dc4de8960916b 0x1ce445a846112c3 0x3d40c985a504be 0x1d2412187430e06)) (q (w 0x10541f087450d8a 0x142c3a089b307ee 0x3ac09549b58a46 0x6140c983f30d8a) (w 0x14fc230829508fe 0x1a0432286290a76 0x10dc2a986910d26 0xf8c29383e90ea2))))))) (q (q (q (q (q (q (w 0x95428546918a22 0x1d242678691137b 0x25824dfc7030e86 0x22d423049618862) (w 0x25844d388b5820a 0x1cec348850b0486 0x23b44df87391362 0x1d043a187030e8a)) (q (w 0x1a463a78749099e 0x1a42306c60d0611 0x1692348c9a5136a 0x17622d2c7030326) (w 0x176614184611036 0x156240dc0f30326 0x6642ec496190e2 0x269639c873d1236))) (q (q (w 0x151a4d8c39308c5 0x21842a949b589ca 0x27060cb88b4937f 0x2112316c64b0c59) (w 0x17fc4bd49c383e6 0x4144d249c58c9a 0x178630085e0934b 0xa1a4e3c2d70571)) (q (w 0x205c0bf49c98bc2 0x273619083909397 0x7424e7c3f708c1 0x2746146828f005e) (w 0x1a444e9c4d50621 0x5640ba86e48d23 0x5660c282cd0262 0x180a4eac10502f9)))) (q (q (q (w 0x180e184864f0d16 0x19e24ebc45d0e71 0xc2428e860b0c82 0x191c44a83f093b3) (w 0x3d416285a493b7 0x142436284c10806 0x152c4d9826d055e 0x1d043a183dd07b2)) (q (w 0x1c0c34884d50622 0x4144eb45a58e8a 0x1a6c31383f101d6 0x4c40a386430e76) (w 0x1694476899908c2 0x1c0c3a289a7086e 0x134c3a887430752 0xa3a2d2c6910e82))) (q (q (w 0x181c1844627819e 0x1a4618f84988c0f 0x151a34dc273058d 0x14842ae49d78946) (w 0x277e321846293bb 0x27860f383490995 0x278e39d81470579 0x26f24f2c5110aad)) (q (w 0x51c21649bd8a4a 0x182e305830893cf 0x27a6283826b0a1d 0x27ae28582bf0abd) (w 0x148428582670abd 0x27be1cd894693db 0x90c45a83f71365 0x14944de850b0e72))))) (q (q (q (q (w 0x1d243a08703134e 0x16944f68751086e 0x27c6156882a93db 0x1cea4f6c9ed0e89) (w 0x26ee0a381391376 0xc442d289ed13dd 0x1886310830893df 0x18e24f7c9ef0e85)) (q (w 0x41414146398c96 0x27b64f6874293e7 0x155a4e2c9c508c1 0x1a54230899502b2) (w 0x56621b86470c6e 0x270439c825f13c5 0x1cea34ac243086e 0x27ac16689bb056a))) (q (q (w 0x17ac34a87510abe 0x65c23286490c96 0xe8c26586a303ce 0x23b44a383930702) (w 0x90c3a187030e8a 0x16944f687490a16 0xad64f7852b0e82 0xc42324c49b09dd)) (q (w 0x126c29d469586a6 0xc7c410891a9383 0x1a14341897f0a7e 0x144428788ed02b2) (w 0x1d443a1874f0a0e 0x149c1f483e70a46 0xd2428388c300d2 0xad42d2846b098e)))) (q (q (q (w 0x11ac26386950e8a 0x13b20acc5a5056a 0xbc14642b58946 0x6bc0f543e9851e) (w 0x128623a84a083d7 0xd4228ec4790a39 0x11e428f435185fa 0x146e23c851a8a3f)) (q (w 0x932127c1b1049d 0x6c4125424d8362 0x134623b84d08497 0xed21dcc2ff0771) (w 0xbfc1db43b585fe 0x70e0d681c2876f 0xc620e0c1ad0381 0x6cc234431985f6))) (q (q (w 0x1a0e23a88b288d3 0x211a1a3c31b068d 0xbf44ce46958362 0x211e17f89869043) (w 0x1a2b9c573000d 0x15b400345758aea 0x15be2b780068adb 0x6da003c571000d)) (q (w 0x16cc0db45718b62 0x16ce2da81b68b63 0x6da2dac5b7036d 0x17040f241b78b72) (w 0x16de302830883cb 0x138a184c6090611 0x19ac27145b98cce 0x138e33284e28b83)))))) (q (q (q (q (q (w 0x16522cfc6930b3d 0x19b42c545958d0a 0x79633681e48b17 0x16822cbc64b0b2d) (w 0x18042cc45a18c96 0x168e30085a28b33 0x183a300c68b0c9d 0x1a2c2de46058d16)) (q (w 0x138e34584e28b7b 0x15b2304c68d0ca1 0x1a342d8456d8d1a 0x16de34685b68b63) (w 0x16ca2b7c67d0add 0x19f430345b38cfa 0x161633485848c0f 0x16d2003c669000d))) (q (q (w 0x19a418445b58cd2 0x183e32086128613 0x18c2309c6410c3d 0x19042b9461f8c82) (w 0x182e320860a8ae7 0x16722c8c5f30b21 0x17cc2e3459d8be6 0x175e2f985d68b8f)) (q (w 0x11a22bac5f30ae9 0x264a234c4730602 0xfec30545f38326 0x21f415c4631880a) (w 0x192e09e89c68c83 0x207a327c2d105e9 0x7da24ec49d093e 0x15cc2ea449f80ca)))) (q (q (q (w 0x14fc44e83f08bab 0x199626e87488ca3 0x169a318c631036d 0x200c2a046418c82) (w 0x19a609c89d48ccf 0x256a335c4d9128d 0xf74287466d87b6 0x136c276467d8a12)) (q (w 0x1a2e31a842e8d0b 0x60408180fd0ae9 0x1a4e16d85768d1b 0x22ce2ac88830859) (w 0x246e16b843f027a 0xefa4adc96105ed 0x15d432a497f81aa 0x264e1668558930f))) (q (q (w 0x15024cec23105ed 0x8c424d82f9100a 0x142a402c4f109da 0xa8c48449c78752) (w 0x25f6251897c93c7 0x256a411c2431045 0x13b427984cf0462 0x4143ff495b8946)) (q (w 0x27b62ff82f493d7 0x27be2a988830855 0x3d421588c707e1 0x19424fac3af0812) (w 0x18d4215465181f2 0x156426784f093ef 0x13e425a855293f3 0x10aa25ac8ad084e))))) (q (q (q (q (w 0x27ee2ab864b09ee 0x155a4fec7f305e9 0x21cc2ab49ff89ee 0x2806173856090e7) (w 0x3a501c0f907e1 0x90c41e4a058056 0x194614f8650940f 0x196a504c51109f1)) (q (w 0x63c4db4a0b8c16 0xfc2506c40901ea 0x24a429f4a0f81ea 0x226c2ff867f05ea) (w 0x182c33149298c5e 0x284e1048a1189a2 0x16c62d886590941 0xfbc50ac48309f1))) (q (q (w 0x28660c78968942f 0x1fc440185f51315 0x90c27d4a1b8b52 0x287e098817c943b) (w 0x152a510c13113a9 0x4f44fd4a238a22 0x10fc21549fb887e 0x9cc2b14a258272)) (q (w 0x28a64cd8426944f 0x1572515c49b09d9 0xdb42634a2d944e 0x28c60d08886945f) (w 0x13c437282310e7a 0x157c1b98455059a 0xeda519c4d90aba 0xdcc49543b78c42)))) (q (q (q (w 0x18862358501128e 0xc4251ac1e30941 0x158c51bc45308aa 0x4e44dd86e51473) (w 0x131c1a484269477 0x28f60ac846b0752 0xbd24abc3e112ad 0x8242684a3f8346)) (q (w 0x1342520c5530aae 0x126c49a46618cc2 0xb1a521c53b0aa6 0x180c2344a4584d6) (w 0x29261d4842a948f 0xcd42764a4b8262 0xcf427743358672 0xb6c0db433d89e2))) (q (q (w 0x293e17c873c949b 0x27a2528c23105f1 0x11ac2634a5388d6 0x295e28e853a94ab) (w 0x6da52cc5290a11 0x2f41dc4a5b8546 0x14fa52ec3ef07e6 0x92a51ac53b146a)) (q (w 0x18f4227427d84fa 0x81417b4a5f8c0e 0x1182530c2db0aaa 0x298e2ab886190c2) (w 0xbd4532c86908c1 0x182c3318a4094cf 0x29a62df81c09483 0xce624c83390925)))))))) (q (q (q (q (q (q (q (w 0x1182534c57314d1 0xb4451849db93b6 0x134c417892a9463 0xb2c13382c8905f) (w 0x21be437817c94d7 0x29b619d834110ad 0xb22537c5f505f1 0x29ce0f98a7182a2)) (q (w 0x155a53ac3130921 0x12943424a77859a 0x200c5214a798616 0x11a427c4a43915a) (w 0x29f612f828c94f7 0x23e2415c2951055 0x22b417b85590462 0x118c32686450bfe))) (q (q (w 0x152247cc95b0726 0x170c0f5495b8a22 0x23e625188f88b87 0x157253fc0330399) (w 0x29fc2484a8189b2 0x9941484a7f8926 0xfdc2a54a838526 0x2a1e26a84c6950b)) (q (w 0x1242544c4a90621 0x10541884a8b894e 0x128c4a64a8d882e 0x293e14a8a4e951f) (w 0x1fbe1f083730fdd 0xbd2548c4a91299 0xb4c17b4a9385a6 0x14bc1558548952b)))) (q (q (q (w 0x2a661728560952f 0x3d44c24a9b8a5e 0x9741494a9d8326 0x2a86155854a953f) (w 0x9441634aa38a62 0x2822553c2e3154b 0x126c42b4a0988d2 0x2aae16988869553)) (q (w 0x2ab61a48633084d 0x23e2550c5251541 0xcec53c4aaf85a6 0x158417486e49563) (w 0x1192559c4310872 0xb344f64ab590d2 0x2ade079817c93db 0xb1a55cc2ad0a95))) (q (q (w 0x9642854abb84be 0xe4c49a4abd8a4a 0x190c347845f0aa6 0x25fc2844935886e) (w 0x97c4e8497f8a0e 0x27ee16b89fa957f 0x1d2c26e84a30e91 0x2b0e26c8a8c9583)) (q (w 0x208430a83070631 0x8402a80b90aea 0xfc41f784270856 0x2b160ea881e860f) (w 0x3a563c5310a95 0xd42564c08b010e 0x131a30bc8b10c2e 0x128c0e84acb88de))))) (q (q (q (q (w 0x2b36296831083a3 0x16e44eb86091411 0x8ec2bb4a0988f6 0x1cf417a82f905b6) (w 0x186c2a58399052a 0x290430685b70a22 0x290638f873f0e8e 0x1444567c2af0a95)) (q (w 0x29041b28ad18aa6 0x280a520c4ad08c6 0xab453f4a038806 0x15430b4ad38a9a) (w 0x5fc09a868c95ab 0x2b5e135869a8d1b 0xfc41f780210631 0xc1e1d7830695b3))) (q (q (w 0x191a49ac9c11269 0x11844e0c6451486 0x29b44ab84189487 0x19fc49a4adb89a6) (w 0x226c47b8a16926b 0x285e1d78513126a 0x16e447b860914f5 0xebc2898a17126a)) (q (w 0xd2423d8aca8b73 0x285e1a98a868c13 0x29ee101804d1211 0x1842408c81108c1) (w 0xc3422c4a878b6e 0x2b7e27b828295bb 0x2b2a570c1050301 0x18242134acb8692)))) (q (q (q (w 0x226c25683af060e 0x169451e46098c66 0x182c33c851a947b 0x1fe44cf850a95c7) (w 0x2b9e24d849695cb 0x2ba62a983cf15c5 0xc4c14a893d092d 0x3e429183f30a92)) (q (w 0x2bae3a086c50836 0x247253bc51114ed 0x12a4342491d8736 0x20fa576c311073e) (w 0x14942a34aef92ca 0x2bce29289d695e3 0x134c53689570621 0x2bde3fe864c95eb))) (q (q (w 0x2be649583db02b1 0x277457c846d0cd9 0x275c1cd89b50622 0x26d629085470952) (w 0x2be6185830f0831 0x12ec2e9824d0579 0x40c03c842d000e 0x266257dc83f028e)) (q (w 0x51c3fc8afb017a 0x267c39c40bd9066 0x25062528940933f 0xc4c1f94afb88d6) (w 0x226c319830695fb 0x92a183c4610c86 0x41400384ff0ba6 0xfbc1f880210906)))))) (q (q (q (q (q (w 0x51c321889b11ee 0x11841838141028a 0x2bfe25683af1332 0xd2426384cf15a1) (w 0x191431988ad084e 0xd6c4104ad18c86 0x40c07e81451603 0x18cc0c0817f084e)) (q (w 0x1a3c5204b038fe2 0x5042b44a418bea 0x18cc58184270856 0x2b442318a410ad3) (w 0x1b143a38a8f08de 0xfdc1ff83f90806 0x12b439f871f15fe 0x1d443a68741075e))) (q (q (w 0x29063a287030e86 0x226c3a48a7507dd 0x118432184dd1582 0x2b4a53ac74b075e) (w 0x1b143328ad38946 0x29d41fb8b038806 0x1d14520874b08e2 0x29063a087430e9a)) (q (w 0x23dc21384b709f1 0x144c49a85b90c66 0x1d14520874f11da 0x1d0c3a683af0ea2) (w 0x1c0c3a289a70e82 0x24d657d8a3c8b73 0x1fe428582590e75 0x1b142a980f50a22)))) (q (q (q (w 0x2bc42768417099e 0x16bc0ac839f0952 0x28f632288ad0c9a 0x1cec39c89f10d89) (w 0x51c075810501ea 0x28f41d4899907e2 0x1d4423086431136 0x29062358ad293e3)) (q (w 0x1cec163835f1325 0x5140a385050c2e 0x109c2158ad10262 0x28f431988ad0752) (w 0x1cfc3a386430c8a 0x285c1884505895a 0x152c29185011327 0x8c42b485f5149e))) (q (q (w 0x5642d283a909e2 0x118c1c98af10952 0xfe420186c50a0a 0x12b44f883f707fe) (w 0x1d4438f873f0e8e 0x148c57287388a03 0x1b1420d8aeb01ea 0x256c2a945058e82)) (q (w 0x13b411884cf149e 0x1054576839b1302 0xf6428245698ea2 0x17fc55885690836) (w 0x226c32685e10b5e 0x118432288ad0c86 0x1d2c26e87491582 0x1c0c3a185b90a02))))) (q (q (q (q (w 0x1d2457987450e82 0x16e4280874b09ba 0x1d143a087030e86 0x137457987488a0b) (w 0x140428283f70e96 0x16e43a187030e82 0x15bc2e145018e8a 0xae4081805303fa)) (q (w 0x51c3fc842d057a 0x1ce412f873b107e 0x14442858243116a 0xec40ac839f1382) (w 0x16bc38f873f0752 0x1d24256864d0afe 0x11843218633126a 0x1ce441585408a0b))) (q (q (w 0x3ac082847f0e76 0x26641f883ef028e 0x226c49a87490a0a 0x191c40186430c66) (w 0x269439c450588c2 0x90c0a3873b04be 0xb1c53b850a8ad3 0x4c40a3873b0ad2)) (q (w 0x97c05e873a8b4b 0x14442c4850b0106 0x1ce408185530ade 0x5fc0be834f0962) (w 0xec42d2842d13aa 0x13d438f873f0752 0x18cc326857f0b5e 0x118432288ad0c86)))) (q (q (q (w 0x156412f8910817b 0x414258873b0e72 0xfc42138131028e 0x14143a580bd1332) (w 0x191444d8633115a 0x1d3c47684610c86 0x1c0c3a087450a02 0x269c2dc87430ea2)) (q (w 0x190a05ec7030e8a 0x2b2a280c4610c12 0x18cc47b84271412 0x152a282c4ad0e9a) (w 0x11bc5278a17159a 0x13c425184a90462 0x190c231839310ae 0x23b426985050bea))) (q (q (w 0x1cfc269850107ee 0x1d043a683af0e3e 0x12dc12184fe8a0b 0x23dc39d8427058e) (w 0x4c44dd81470c66 0x169623089990c86 0x23b22dcc60b0cf1 0x11c42d283f71606)) (q (w 0x1d341d785050e96 0x14163a187030e82 0x255c13083bf02b1 0xab42a5828f14da) (w 0x5f439c86c501d6 0x157c4dd89d512d2 0x134c3a187410a42 0x157c17484588b4b))))))) (q (q (q (q (q (q (w 0x126c29d85111256 0xc2c186839f10ae 0x18844a545c389a6 0x10a41a484c7105e) (w 0x170c0ac8a3b0752 0x18cc40185a50e9e 0x193432186470b5e 0x134c3a1870308c2)) (q (w 0x56605e87450a0a 0x1fc411885f5149d 0x14842d284f10a96 0x5641fb88ed136a) (w 0x2f4282870309a6 0x1fe44cf41598e8a 0x10a612180f51036 0x3d421489c707e1))) (q (q (w 0x28cc14a8a8d0d8a 0x16bc44d85470a92 0x118432686431582 0x2b042a344298a42) (w 0x10a6290842907ee 0x12ec12f82bd0e75 0x15a44ea842d0e72 0x51c4d445698486)) (q (w 0x24e22d2c1311376 0xea4147850b052a 0x5f4215873901d6 0x200c2b485a513aa) (w 0x191c2d7857f0c66 0x23b4230864d0c86 0x5643a584290e9e 0x1c0c3a087450a0a)))) (q (q (q (w 0x1c0c4d380bd0e86 0x72c34840bd8e8a 0x10a618f849682b3 0x10dc3a145058396) (w 0x15a605e87450ea2 0x7d22d2c2cd05ed 0x170e26384c906aa 0x13f2304c62d0ce9)) (q (w 0xba42b146218a22 0x10e4372843109a6 0x15a43a18745017a 0x1c7e26c8a2c8d8b) (w 0x2acc39dc5330621 0x1d1a3a4c4a50e8f 0x1c7c3a484910636 0x1d1405e85690862))) (q (q (w 0x199436284710e86 0x2a2a332c6c50e96 0x27744a346c58636 0x2aca3a3c31109b2) (w 0x2f42b486650a52 0x263a05ec7430e8a 0xebc1f845698726 0x1d0e1d783ee8ccb)) (q (w 0xb1a3a4c5131111 0xebc4db474b908a 0x231c1fa481b81ea 0x21ec15d482f884e) (w 0x24d6297854a916b 0x151a49cc52f0ac1 0x25e24a5c55d0fde 0x14a42b0495b81e6))))) (q (q (q (q (w 0x2696294855e933f 0x269e188837909d9 0x13642ae854309d9 0x26d64fb89d49353) (w 0x11ac28449bb875e 0xdc61b880729383 0x3a4f8c13d0855 0x11b2504c02f019e)) (q (w 0x28ce0f7822d0392 0x1182439c51310e5 0xb9c3734a3b9152 0x28f621b84390ed2) (w 0x132a527c4371555 0xf4440f4a6d83e2 0x5740ed820306ce 0x11244e243d182be))) (q (q (w 0xb742248886938b 0x29de152876694eb 0x2a52545c1ef0595 0x1332435c43710d6) (w 0x8fc1164aab88d6 0x2b060f3822a9567 0x163406e4acb8576 0x258454a4acd8ad6)) (q (w 0x10441528a6692c3 0x4fc0a1857495a3 0x8cc11a857095cb 0xb4c4298a9495d7) (w 0x5040a2857290a7 0x2bc60cc875495db 0x6da57dc4391461 0x1d6a581c233046a)))) (q (q (q (w 0xefc2854b05886e 0xd5c2b0800d04ce 0x11c411183910a52 0x1d8442b8491092e) (w 0x23ac26f84dd0e72 0xc3418588570ec6 0x2c1e19d83370682 0x2c162188b050ed2)) (q (w 0x2c2601582230399 0x2c2e3b0849709e6 0x1d643ad8af10a01 0x2c2c1c884bf0e0a) (w 0x1c843ab880d0eca 0x1244582833b07ee 0x14063b083370682 0xb2431989e70ea5))) (q (q (w 0xd5c23080670c86 0x1d541c881990692 0x2c1c111821f0ab6 0x13cc27687050eb6) (w 0xd0418583f70d0a 0x1ce4582833b066e 0x125c280876309be 0x14063b083370682)) (q (w 0x26540bf8349101d 0x18cc0f782c90262 0x193432187530b5e 0x221c23082cd05a6) (w 0x1d6c11887550332 0x215c3b484f30e0a 0x137427087630e72 0xd041fb8b050a02)))))) (q (q (q (q (q (w 0xcee3ae833b066e 0x14063b184dd1615 0x13b42adc36f0721 0x1d8457c84a30a02) (w 0x1a12280c76309ba 0x8bc24582670ac2 0x2c161c6835700d2 0x244047825b001d)) (q (w 0x142c2838b050722 0x13743b084df0e72 0x10dc5214b058ec6 0x10e44cc4a438a26) (w 0x1d4c3738147160f 0x1da42b082e505d2 0x23435281971486 0x210c52187689617))) (q (q (w 0x8fc2738755145a 0xe441ab80690456 0x124425187671616 0x2c143b28471075e) (w 0xc441f083e307b2 0x1d743ac875b0a02 0x137439c87610e0a 0xcec1fb876309be)) (q (w 0x290c57887048a03 0x1d645788afe945b 0x1d5c3ae84370e0a 0x1d9428083f70e42) (w 0x28bc4954b058eb6 0x2b6c251854308de 0x1da442b84d315ea 0x141a517c501160a)))) (q (q (q (w 0x1d4a56dc3e307b2 0x18cc4f38b0584b2 0x142c21b84610c86 0x2bd41f183d90ed2) (w 0xfdc1a483530622 0x1c143ae8af10676 0x10dc57787529617 0x2bd42858769108a)) (q (w 0xfdc18783e307b2 0x13c411084ca95df 0x244577831109aa 0x2c2c1c88077011e) (w 0x1ce4382875d15e2 0x140419d876109c2 0x264a577ca2f0eb6 0x2bbc585c46b15b6))) (q (q (w 0x1406280833b145e 0x8b2517c437060d 0x7c40354aef8112 0x2c3611f822a80d7) (w 0x1da2587c1ef0591 0x65c4958759145e 0x1c843ab83a30d4a 0x8aa517c47b095a)) (q (w 0x2c460f788bd09d2 0xb5412181eb0579 0x1d942e285590a16 0x20841d7857306be) (w 0x10ac03c807b01fa 0x51c41f87f913ce 0x18cc4568b110ea6 0x190c32285af0afe))))) (q (q (q (q (w 0x65c21b84650c9a 0xe8c49586a50ed2 0x1c843ab84e10e72 0x2b6a1afc4ad0726) (w 0x28bc3b245c588d6 0x1d641af87610b8a 0xf8c1ec83810712 0x1c1428087ef07ee)) (q (w 0xcec427435f8eba 0x1fe21afc35f0a02 0x1d6a427c3af12c6 0x99c285435f86be) (w 0x1394248847112c7 0x1d843f789570ac2 0xc441ec83e309ba 0x1d8c280833b0736))) (q (q (w 0x144c29d4a2f86be 0x126c25187671627 0x1d843b284710922 0xaf258ac76309ba) (w 0x2c5e0a389e70976 0x2c6624584eb0459 0x142c1218b171609 0xc441ec83e3162a)) (q (w 0x10dc2bf833b0736 0x191c4018a2f0ed2 0x119432686430c66 0xe8c35281970726) (w 0xd7c3b185010eba 0x125a1afc70507ee 0xd7c3ad45019632 0x28be1ec83be86bf)))) (q (q (q (w 0x8ba582c6431029 0xb343fb4b1583a6 0x1a143b285610e86 0xc3c1f083e315b6) (w 0x1fde1af831307ee 0x10dc4c68aaf0ea5 0x136415787690a92 0x1fdc18884190836)) (q (w 0x12343aa84cd09da 0x8ac1178231091e 0x1d743ac835f0676 0x1d5442987688fef) (w 0x2604276823109b2 0xcec18884190946 0x2c6656d8764962f 0x1da43428a2d0912))) (q (q (w 0x28b6187835f07ee 0x108456d84670979 0xfbc3a184610eca 0x17ac32f862d10ce) (w 0x133c16682bb0bd2 0x1d9c51689570ac2 0x2c5c1f083e3082a 0x1d4c0a385f30d8e)) (q (w 0x79c0f881ed0ec6 0xc4c1fb8af10fee 0xcec1c289cd0eb6 0xd7c3ac808f0012) (w 0x1582210c75d0e0a 0xe2c21045e984ce 0x1c7c57a442186be 0xc1c21884370ed2))))))))) (q (q (q (q (q (q (q (q (w 0xfdc39087570eca 0x1d745788b0b0ec6 0x1d8c19d875b0e0a 0x13843b0875909be) (w 0x117a210c4210e72 0x884278465f886e 0x1da422a87468fef 0x51c57d88530dce)) (q (w 0x1d543ae88430eb6 0x1d4c0f38231047e 0x22f426584f10e0a 0x285c1cd84d508de) (w 0xc3c3b084e10e72 0x1224276474786a6 0x255e50b839b09aa 0x23222d6c5ad1529))) (q (q (w 0x1d1a464c743075e 0xd7c1fb833b12ae 0x2bc421b8afe8e8f 0xfdc39087570eba) (w 0x255e3ac87650eb6 0x1d1c4ab8af50ed1 0x2bc423049578e0a 0x30c34a4a2d886e)) (q (w 0x156417a81db040a 0xb4c54a82b91332 0xbda061c437028e 0x8ba4a4c5591292) (w 0xb14422802d0066 0x25243a982cd03de 0x1d7c57887550186 0x17fc21b84f506be)))) (q (q (q (w 0x1914456864d0afe 0x1d52422c3f7145a 0x1a943a981970186 0xdfc1c383a31622) (w 0x17fc2bf88ad108a 0x1d7c516864d0c8a 0x13d4210835f07ee 0x138439c8af50ed2)) (q (w 0x1d6c4ab85c50ec2 0x1c143a3833b0622 0xad420c40c38eba 0xf843f7831106f2) (w 0x1d8c26e87610676 0xba42b0437f8186 0x10e43b486e7070f 0x1d0c58c4747886e))) (q (q (w 0x1d1c23086431136 0xbdc11884f30912 0x1d843ac831307ee 0xd7c061876309ba) (w 0x12261f1837f0eb6 0x90c13182b90ea5 0x11843b284230a16 0x226c433874307de)) (q (w 0x12242fa85fd0bc6 0x1d6418983f70eba 0x13743b0831f001e 0x10841af80c30ec6) (w 0xc441ec83e30eb6 0x158426d44898676 0xcec18883e306fe 0x96c3b247478186))))) (q (q (q (q (w 0xa543b482771486 0xb343a388050ace 0x3c1fb84890eba 0xf941bf875b063e) (w 0x1d5419d831107c6 0x30c3b184dd0ec2 0x1d72244c35f0842 0x1c143aa84890332)) (q (w 0xd7a244c76715f2 0x9b43a34567870a 0xad426c852f0a92 0x122426e87610946) (w 0x1d1e06187630ace 0x1d4c373814f02ed 0x2abc16682dd01c6 0xcec21b88f90836))) (q (q (w 0xdfc3ad8421001e 0xc3c3b4835f063e 0x1a14382819506fa 0x8fc35282b50e8e) (w 0x1d8425184f30eaa 0x1ce42b3848909ba 0x30e061876309be 0x1d72071c0f50bb9)) (q (w 0x10dc2a940c38186 0xd7e16987488677 0x109a1bfc43108c1 0xfba210c46110f2) (w 0x107a244c42f118e 0x295a20ec41d061a 0x98c163441f8b72 0x16e6046822c8acf)))) (q (q (q (w 0x177612c85250a11 0x1ce616480d10589 0x125a3a3c07302e5 0x4e40bf48458946) (w 0x67e0cf86e090f3 0xa124a4c24709f5 0x144414a84f90bb6 0x243a4abc5470a9a)) (q (w 0x124424c849b0372 0x28b644682f8921f 0x14f2521c0cd001d 0x7b45354a579006) (w 0x2be60e3829095e3 0x1262516c2991459 0xe8c35741cd839a 0x67417b4aff846e))) (q (q (w 0xe8c3584b1785a2 0xd0424b4b19846e 0x2c761bc84589637 0x13f258fc5610abe) (w 0x133c2654b21848e 0x2c9612382809647 0x11ce18084731211 0x2c9e2fa85cb0501)) (q (w 0xb6015802d0931 0x1552594c2371529 0x142c3e549019202 0x2cb625184929657) (w 0x2c6a597c2990f09 0xb6c40f4b1b8636 0x274e47589d29663 0x36609d80d902b9)))))) (q (q (q (q (q (w 0x25fa09dc4a909d9 0x14244d98adb0a42 0x4141f84b338a42 0x1c240cb86a8966b) (w 0x11242304b378f0e 0x2cee56d897e9673 0x2cec4d9c9b30a11 0x2cf608289789677)) (q (w 0x281259fc1a10dc1 0x2816115822700be 0x28125a0c3af1331 0x14f25a1c2c90e72) (w 0x42c14949019202 0x14225a3c1c5168b 0xdd426d4b4984e2 0x14fa5a5c4ef09e6))) (q (q (w 0xc7c01a4b4d9022 0x2d462358498969f 0x12625a9c26d0589 0xf6c1df4b558626) (w 0x2d4e1328b5296af 0x2d6621b84390dfd 0x13ba5adc4390dcd 0x10dc3b44b5d89a6)) (q (w 0x1bc422487c296bf 0x18ac3324b5996b2 0x5d41bd80728c57 0x7bc2664b6182e2) (w 0x271e28889c696c7 0x23c25b2c50b0f1d 0x34c28548f196b2 0x7241164b678ace)))) (q (q (q (w 0x2c9e59382f296d3 0x2dae014802f0459 0xa441468b6d9486 0x28dc1b9845896df) (w 0x13843814b7187ce 0x1c0e0e581c50e2a 0x137405e81c70e29 0x1941634b7389be)) (q (w 0x2dd61358273131a 0x2dde116806103f1 0x24aa13ec0bb04f9 0x158a513c4d3144e) (w 0x13ba5b8c55f16e2 0xb942af4b798946 0x1c525bec52f16f7 0xf845bfc9d709ba))) (q (q (w 0x12a451b871708b2 0x2a6c1bc852f09e6 0x2dfa5c0cb7d09a6 0x2bdc2304b7f8fde) (w 0xa5436087090346 0x151c2a483f7151a 0x1c4457bc4310a5e 0x2dfc5c0823109ce)) (q (w 0x2df41bc84d30e2e 0x1c5a5bfc52f1536 0x14bc2a34b8189ba 0x2e164958b809707) (w 0x36c1948403076d 0x118c230824706ce 0x27c406c815f02ba 0x18cc2cf88670572))))) (q (q (q (q (w 0x17d42fb85fd0bc6 0x1b84168813d05ea 0x2e142188a370e1e 0x1b0438287110346) (w 0xa5415782ab0e12 0x275c38a87130e16 0x157a06cc4a90a5e 0x3642a540db89a6)) (q (w 0x2dfc383852f1706 0x1c542a18b8481b3 0x244c57d45438946 0x1b8418884d90e12) (w 0x28dc3f783e10e1e 0x1c1c25487110a86 0x150e06c83f716fe 0x1c44279823115ed))) (q (q (w 0x1fbc27687ef09b2 0x1c5a06cc54301b2 0x9b42a449f189be 0x150c06c852f0ac2) (w 0x150e11887fc81b3 0x1c3a3fec4a30e29 0x2dfe2308af7886e 0x2e161a083371019)) (q (w 0x264a585c31b1615 0x2c2c4eb846b0a46 0x101456a4b0b8636 0xfbc213842b07f6) (w 0x154c347889b0c66 0x1c3c0bb86e1087e 0x1c34389870b01a6 0x25fc28882730752)))) (q (q (q (w 0x1c744f483bf0192 0x133c1bc837d09ae 0xc3c1ac835314aa 0x32638d846b095a) (w 0x1184370818502e5 0x226c2bf86430c96 0x10dc20083ef0c5e 0x1c1c269871d0e22)) (q (w 0x13344e1806500b6 0x1c3c007835514aa 0x1c341d483df0776 0x11ac33e82430cda) (w 0x1c6c06483111346 0x11ac18f831b1616 0x102432840c98626 0x192e252831089af))) (q (q (w 0x95433e865189aa 0x1a40f88a55039a 0x324406846b0012 0x3540e4800e9347) (w 0x1774283850903ea 0x7240fa49c38a4a 0x142406a8259001e 0x14ac3284ad58a0e)) (q (w 0x2034235849915aa 0x1c42585c9a30192 0x14f25c3c427086e 0x2e1c31b8803125a) (w 0x282414787050e1e 0x14a44f4871d0752 0x1c6c288826b04e2 0x11ac24c89c315aa))))))) (q (q (q (q (q (q (w 0x268c064880d0936 0x268e5858a550692 0x24924e1c4310ac5 0x243a4f4c46b1346) (w 0x1b04200829f01f2 0xbc013812d0e22 0x1c343828499039a 0x174033817695ab)) (q (w 0x1b8456a81c9001e 0x9a4383870f1236 0x95412c826704ca 0x1c6c33685c50cfa) (w 0x27a438e84a30ca2 0xd24064880d0932 0x268c26484cf099a 0x96c33e491b88d6))) (q (q (w 0x1324064880d0ca2 0x32648d846b1346 0x20ba48dc06702a9 0x23b43a249a3875e) (w 0x100420486d291db 0x1b7420187cc93d3 0x10443674ad593d2 0x2b543d98b0b8f52)) (q (w 0x2e1e135828c95ab 0x2e263e484030db1 0x2e2e36d84030f95 0x18a030c061044d) (w 0x184116406383e2 0x2e361be807280c3 0x5d40bc856300b2 0x2e460648718971f)))) (q (q (q (w 0xf8c4e94b938e2a 0x274e2a68b4b0a92 0xebc332860909fd 0x2ade0c38ab68c13) (w 0xb1c16481ed1485 0x171e2e38618972b 0x210c34f81a50e21 0x186614e8540834b)) (q (w 0x4ba421c5310621 0x6844424b9781ca 0xabc5cb488585a2 0xc3c20d4b99951a) (w 0x1741b84b9b8616 0x2cde0d28b3686e3 0x4ea4f4c9e91615 0x6cc239413b873e))) (q (q (w 0xede17f83b68367 0x2a72239c47915c5 0xbf430b4a9d8806 0x29d60d08a748c2f) (w 0x44224ec4750939 0x2d9a087c10f0016 0x68c568411184c6 0x15bc2c4808284c7)) (q (w 0x2b460e28a828b13 0x2092571c2dd11f9 0x74a412c7430a26 0x1182246c033091a) (w 0x1a40fc4b0b90ce 0x2ddc1134b678986 0x2e7618584da96ef 0x1dc5cfc1b90459))))) (q (q (q (q (w 0x2e8e0e388e49743 0x23425cecb9d0955 0x25fa5d2c49b0626 0x1a40fa466d8cda) (w 0x1522461c8c314aa 0x23c0074ba784e6 0xa3a5d5c0911753 0xa325d6c54904d6)) (q (w 0x19943d44baf84aa 0x2ece3e58bb18f6e 0x1ec45dac5130f69 0x2ee65138792976f) (w 0x15025ddc1ef1685 0x220c2ab48119022 0xd140244883944a 0x1d61be80748093))) (q (q (w 0xb1a5dec3a901ad 0x13042774bbf8196 0x295e2888a569783 0x17ba432c86509f9) (w 0x144c3b345ef8b6a 0x19925e2c7651787 0x4cc2ba4bc781ea 0x20b40074135826a)) (q (w 0x152a5e5c8e91793 0xb2a5e6c8ad13ca 0x2241174bcf84a2 0x2f4e12f82c497a3) (w 0xa3a5eac0310521 0x2f5e12f8a7d005e 0xbc5ecc251051d 0x2f76288855e97b7)))) (q (q (q (w 0x19925efcb6b001d 0xa41484be18812 0xc741c84be38056 0x2f96128828c863b) (w 0x2e745a54be7838a 0x2fa60e3828c973b 0x1c425f5c89b0cc9 0x271c2ab4bed8892)) (q (w 0x32438b49c78856 0x91c1414bef8e32 0x2fce17282c697e3 0x29fa5fac69b1341) (w 0xfe440f4bf78946 0xdac10381e10662 0xbdc17c881508c6 0x17d4321809b013a))) (q (q (w 0x26e2d587f10b16 0x1f6a04ec2530519 0x1bc20f0c4e109be 0x5fc41f8331826e) (w 0x2fe6290854886d7 0x1b3a198c1470661 0x1ca5fdc10501e6 0x2ff60bc817500b2)) (q (w 0x2401581f90455 0x4f40a386e097ff 0x300e09c86e89803 0x73e0e78bff03a5) (w 0x1b2438380f50edd 0x1b1c07a875897ff 0xe8c2794bfb97f6 0x2cdc11b82f6980b)))))) (q (q (q (q (q (w 0xa12603c7870d62 0x4dc55b4c09820a 0xa640c882f49817 0x303e5ed8290981b) (w 0x1c7e1888a370e3d 0xe9c3ae88d10481 0xcf44998335048e 0x116451b84fb094a)) (q (w 0x132c233846f06da 0x1f2c2698925144e 0x9ac28882c50ee6 0xcd6294853304e6) (w 0x13b41aa848b098d 0xcd4269891d03ea 0x9ac4e8828d0a66 0xcd6477867504e2))) (q (q (w 0xe8c264848b09d9 0x155460381e7099e 0xcd43e782d30576 0x23bc38887b7028e) (w 0x274414687450a22 0x17ac2fe827104d6 0xcd63b987870d2e 0x9cc5ba8bbf001d)) (q (w 0x9c4146828f005e 0xcd619a836d84d6 0x115c247839d0721 0xebc3e585290a1e) (w 0xf9c033842b077e 0x1bc0bc81710862 0x1b4c3798109001e 0x1ac43c381910316)))) (q (q (q (w 0x60c0c2807700fa 0x1ea43db81470ff2 0x3ac13a82730e22 0x9c4146828f005e) (w 0xcd42be863904d6 0x9ac4e8836d0ee6 0x266a19ac74504e2 0x238450b842b08ce)) (q (w 0x24cc218871f0622 0x1f1c48e84d3144e 0x1c443a288ef09c2 0x1edc3d487cb075e) (w 0x1c7e28885290a66 0x220a4cdc6351449 0x1edc37988f105ba 0x9244c34c118f9e))) (q (q (w 0x137c040807f08d2 0x60c27c84fd09c2 0x18ec31b85af0ce6 0x4bc1f18534930f) (w 0x228c03880251732 0x61459b817502f2 0x43c138827504e6 0x11a419386029827)) (q (w 0x225427c8bb307ea 0x16a427084df0ce2 0x10f4609817d0b4e 0x261c21584310876) (w 0x1d7439687c50f32 0x1e1c60887cf01d6 0x1edc3d487cb075e 0x23ca193c5110e22))))) (q (q (q (q (w 0x1edc3888131028e 0xaec10b82848c07 0x169c2d4887d0af2 0x5c4038845691e7) (w 0x62c3794c1382ea 0x27540c28b371826 0xb1c3b982d311e6 0x304e3c387cf0e22)) (q (w 0x294c60ac4e10f8d 0x240aa898d03ee 0x304c06588a3077e 0xc9c292852b115e) (w 0xcd43ae874504ea 0x180c38f87a901d6 0x192a193c26b04e6 0x1f1c2358a7f142e))) (q (q (w 0x192e3a288ef09c2 0x1c7e15a84d51519 0x14c4251891d0a9a 0x9c414c88af0da6) (w 0x23bc3c383350eba 0x304e3a284e10f8e 0xfdc33a862d1765 0x128c233854d09f2)) (q (w 0x1ea43e583af17ee 0x1f43ff4c178f6e 0x69c3588c19846e 0xf8c369812b030a) (w 0x305c3e6853509ae 0x10ac2188a271822 0x1e643e583af130e 0x9c413a85110e5a)))) (q (q (q (w 0x1e1c19383350eba 0x180c27087c711de 0x1ea4388826b04e6 0x9d660987450f6e) (w 0xcd413a852b0c95 0x9d408287a884eb 0x9d638883350eba 0x215a193c3af1641)) (q (w 0x2a1219ac535123a 0x155c23085358a22 0xb7421f88828c07 0x220e12f850a8c97) (w 0x242245ac8b50859 0xfcc2a081df002e 0x226c40182f90232 0x190c32385ff0b32))) (q (q (w 0x98c23082cf0c9a 0x11942ca8646930f 0x113c06f8363022e 0x2b942b5863f0b1a) (w 0x4dc0a1813f028e 0x6043f88592889f 0x113c00b801d0232 0x24a41f883f3078e)) (q (w 0x3d44c384310f86 0x51c3dc87970e56 0x113e0c8813f0286 0x741dc8ae50c49) (w 0x226c0c083f107e6 0x1d2417a85f50fe2 0x261c227844105a6 0x1ee40a1813f0322)))))))) (q (q (q (q (q (q (q (w 0x3d40a3872b0f2e 0x27a40a387a70f6e 0x37c08d43b9822a 0x15ac306858d065a) (w 0xaec23280510aea 0x178c2ca886702fe 0x10e421a84330fe2 0x98c2fa85f90bfa)) (q (w 0x3c4076819105ea 0x10c41388560889f 0x17f443384610c7f 0x161c11d8082930f) (w 0x15ac2b6857115d6 0x279c07680f100a6 0x16bc319817d02fe 0x644230864d0c86))) (q (q (w 0x1ed44c382f90c7e 0xa5416682d3059e 0x1ca43d587950322 0xbd422787f481e3) (w 0x1ca43d487a701e2 0x27a40c887950f56 0x3c614a83b9022a 0xf43968395131d)) (q (w 0x163c2c285b50612 0xbfc16882cf01be 0xf5c1998017016e 0xbd417c847503be) (w 0x46408b83f107e6 0x22542fa85410a7e 0x16a43f888030b2a 0xee407880f512d2)))) (q (q (q (w 0x64408a829513d2 0x2de26f8740807b 0x5fa078c4390f4d 0x182a1dcc14700fa) (w 0xa9451f444f8882 0x18fe27087408b0b 0x261e22284410c19 0xa42227c445089d)) (q (w 0x2c860e58a3f8216 0x1552348c1c90d21 0x95c1634c11895e 0x15da60bc14f1827) (w 0x53c007429d853a 0x307627d87b09837 0x2a2a60fc14f058d 0x2edc4a44c218196))) (q (q (w 0x21c417949498f62 0x308e085812a90e3 0x7c2b885bd0381 0x30960f8822a8b7b) (w 0xbbe17782f11201 0xb12178c08f0455 0x1eb250ec8f7143a 0x13743d64c2789c2)) (q (w 0x2452615c7af1853 0x7141164c2d8122 0x8ec1cc4c2f97c6 0x183430385770c3a) (w 0xca41028a109863 0x11842ac83c506b6 0x219c347842b08c6 0x22d42f585e30c72))))) (q (q (q (q (w 0x10dc0a388530576 0x15aa45ac19905a6 0x22d43d34c338286 0x1e0c3d58795186b) (w 0x51c3d34c3783ce 0x30ee2f182bb1873 0x240a61ec4a30a91 0x1e0c0cc88a51876)) (q (w 0xa1400d81809207 0x178c15d8ae50202 0x17d44c387f10b96 0x222417a88fd081e) (w 0x1eac3ca87b3114a 0x66416987590e52 0x16cc3304c3f8f06 0x1c3461b87a88cc3))) (q (q (w 0x79c1698902986f 0x233c5a549038f06 0xabc20d4c4188f6 0x30f44eb8ab107b2) (w 0x1ea4256854f1206 0x142c256846d0e1a 0x240e3b78c370a12 0x14440f38525187d)) (q (w 0x1dbc38689030f52 0x25245db8c109207 0x1e0c169854f0f66 0x87c2494ab18eb2) (w 0x1eb44678c411823 0x2ac4256854f09ba 0x179c2f186730d1e 0x1ec42388247056e)))) (q (q (q (w 0x79c61b84ad1206 0x1dbc3c182d30eb2 0x1e9c0a389949207 0x10dc3d34ab18692) (w 0x133c61fc559186f 0x18cc4568ab10996 0x66417a85f50bee 0x1c34620c7a905a6)) (q (w 0x132a621c783114a 0x2a22622c4d506a6 0x2a342a5854d0a46 0xa5414c86cf188a) (w 0x310c3d7870d1882 0x148e3d787830eb2 0x17ac31c8ab10f51 0x13343d381470572))) (q (q (w 0x1ec412382d308de 0x11a457286549513 0x2fc415c8949003e 0x172c2f188f71092) (w 0xb4c2a787290f2a 0x284200fc7b1048e 0x8141e6832f06d2 0x14fc29e85ed0aaa)) (q (w 0x17d433f868f109a 0x1ecc4528bb7003e 0xb4c2a787ab0f2a 0x7e3ac87b10f06) (w 0x6641e6cc3711f1 0x11ec00f87a905a6 0x1d643d787831512 0x30ea291c5230e1a)))))) (q (q (q (q (q (w 0xb4c61f82d30966 0x66417a85f7115a 0x12ce3d4878305a6 0xf3232ac1990f51) (w 0x12cc2fa484d85a6 0x1e0c32a82d305ea 0x25262928c3c8967 0x1eb42598295114a)) (q (w 0x12ce291870d09ba 0x13fc31285170769 0x12e40a38ae509f6 0xadc15c80fb0202) (w 0x172c2f188f717e2 0x91c16982f50bea 0x22941e687a8876b 0x1ca43ca8655076a))) (q (q (w 0x1d643d8878305a6 0x240c29184b31852 0x23e21dac70d0ede 0x12ce0cc83cd886e) (w 0x12e6287867d077d 0x133228bc329076d 0xf1428b452383e2 0x10ac230846306b6)) (q (w 0x2bc4628643132a 0x20fc00785a70fe2 0x1eac03b808f0122 0x271a28bc437028e) (w 0x2b02481c8ad118a 0x271e0bf82bb00ee 0x271a544c0770459 0x2082560c5af0afe)))) (q (q (q (w 0x404029835b0962 0x2654231855901f6 0x219c34787f9107e 0x17ac2f1857d0c72) (w 0x30a621b81470572 0x233a61bc43f0f4d 0x30e415c4c3b89ba 0x30fe17b85f50bc6)) (q (w 0x1e9a620c2990505 0x90c3ac87291852 0x1dbc3c182d3076a 0x24bc60643b58f52) (w 0x1d643678bfb0532 0x30a632a8782925f 0x4ac5cb80250225 0x9612d826904ca))) (q (q (w 0xed63868c290769 0x241a5cbc1010ad5 0xf5c05880190652 0x118c2ab8367009a) (w 0x5740bf817d08c2 0x15f4433868f02be 0xae42f585e30b42 0x6616b81370892)) (q (w 0xd9e0a3843710dd 0x271e3f885e3138d 0x134c5bb8347039d 0x12620e7c3b50f6a) (w 0x142a614c22d071e 0x51c2fa86331492 0x10c414a87a705f2 0x14a4072856104ee))))) (q (q (q (q (w 0x13ca524c2e90462 0x23ac0e78345067e 0x14a42b0855f146e 0x1ed43b78a4905d2) (w 0x73e3868783076a 0x20e10680930105 0x167c0af80951109 0x3c416882f70bee)) (q (w 0x161c04186ad0f52 0x3ec08080510ada 0x178c4c8817f0576 0x1e5417b85f50fe2) (w 0x8c409b82d10e52 0x73c37787830eb2 0x17d2041c76f0e1a 0xac0e94095938e))) (q (q (w 0x24ac1b984f0867f 0x152c2368a8d09a6 0x2fe429088c10946 0xbd22b6c295114a) (w 0xed43da856d012a 0x1dbc377813705a2 0x1c340e780830f06 0x1fc43fc87a68107)) (q (w 0x8c414c82f90bea 0x1ed204ac70d0eb2 0xeda0e7c3b505d2 0xa0c2308245081a) (w 0x23142bc86430856 0x169c2d487f106b6 0x51c3fc897310de 0x10c451b87a70646)))) (q (q (q (w 0x1dbc3d585290ac2 0x1ed43d481cf09ea 0x1b3c14c8bfb076a 0x20c38687590f06) (w 0x1fc42fa8c0c839f 0x1bbc1688137156e 0x1dbc04186cf039e 0x20e38687830eb2)) (q (w 0x267a0e7c0450159 0x30fc3c1424585d2 0x8c43ac87b1048e 0xf2428f43b78e1a) (w 0xb342b087b48793 0x12040ec85bc881b 0x229429e884917e2 0x91c39487ab0f66))) (q (q (w 0x1e0c16787590f62 0x1eb4467849283b3 0x120623381b9090a 0x50c15e805102fd) (w 0xa5c07d81010366 0x7642408b25050e 0x200c206851109f6 0x1fc42e585e311ee)) (q (w 0x1ec412385f50bf2 0x6ce3c182cf0eb2 0x6cc17c89391149 0xb3411887b5041a) (w 0x6ce1db870d0f06 0xe1a0eccc39138d 0xbd445283878a5e 0x1ed43b781d90bea))))))) (q (q (q (q (q (q (w 0x9da0ecc783076a 0xe7c27943b781ca 0x137418887ad094a 0x136426987af0a66) (w 0x15842b183b50f6a 0xb341da87b5081b 0x2a342a6448183b2 0x1dbc0d984808a3f)) (q (w 0x1206041870d076a 0x15b62ae8ac30a95 0x1ed429783b50f6a 0xbd414a88a5076a) (w 0x91c15c85e30bea 0xb4409b87590f62 0x161e3b787830dde 0x1206041870d0902))) (q (q (w 0x4dc37782450365 0xbdc2fa85e30572 0x1c343c187b50462 0x2294290856c8367) (w 0x178c2fa82f5052a 0x1bbc2c381370572 0x1ed43b781b303b2 0x90c3868783076a)) (q (w 0x9ac2b041b38902 0x12040d982cd03b3 0x1ec20d9c3b50f6a 0x1dbc12182470106) (w 0x24bc38640838eb2 0x4dc3208c0a8903 0x1c345fd80948adb 0xb3420687830d9e)))) (q (q (q (w 0x1ed43b781b30902 0x2560418783076a 0x6ce1e2835b120d 0x118c07d810100a6) (w 0x20fc4f3842b08c2 0x15f431c88670ff2 0x1ea40a382b90bd6 0x1e5451b87a70646)) (q (w 0x10c438687290f56 0x120609b8904881b 0x3ec080804d0ad5 0x15c409b899102fe) (w 0x16842be815f0406 0xbd414b82b90bd6 0x1ca43d5879505ee 0x4dc21887830eb2))) (q (q (w 0x1d6420686ef0902 0x1440d9440d8e1a 0x118423180fb0202 0x5fc15e89e70856) (w 0x178c319886702fa 0x51c2fa85fd0fe2 0xaf443d89e68367 0x4042b5805100a6)) (q (w 0x51c0be817f01f6 0x11841d6841280a3 0x1fc446286430856 0x22dc3d880510b4e) (w 0x105c2b881b70c3e 0xa54452829b052e 0x1d6439487ab0f2a 0x1e0c0a38323022a))))) (q (q (q (q (w 0x69c1d381ce80a7 0x1dc2b8823b0d5a 0x1eac3ca817f00a2 0x14611881470e52) (w 0x118c1e2835b1861 0x190c4f3842b08c2 0x1442d387f1118a 0x51c0d9805305f2)) (q (w 0x28dc3d383230f52 0x103416782d10dde 0x1d6439487ab0f2a 0x146218870d0f06) (w 0x118416783c51589 0xbe41ad842b04fe 0x23142bc8643181a 0x16a43f881b310de))) (q (q (w 0x51c3fc89730b4e 0x28dc3d383230f52 0x10c439487ab0f2a 0xb442b640538532) (w 0x1b3c5fd80530dde 0x1dbc041809500a2 0x1e0c1da87b50eb2 0x1e0c38686550e1a)) (q (w 0x14e288892a80a3 0x13c2041c5210ac1 0x79c61a40959362 0x7c558846b099a) (w 0x138431987af0f5a 0x229417a85f509be 0x66416987ab0f2a 0x11ac5fb401f8f06)))) (q (q (q (w 0x138442687ac8367 0x133c1c982b4839f 0x14441fb8555102a 0x1eb44678c3d0a9a) (w 0x14441fb89d684ff 0xe4c2aa88150647 0x233c5bc84f3099e 0x274c5bc43ad8f5a)) (q (w 0x7a1dac7ad119e 0x1d043d48199039e 0x1dbc38687b50f06 0x126c602401f80a2) (w 0x13541d282b4839f 0x11ec467854d151a 0xa0645f8280874b 0x1e9a1e2c8031215))) (q (q (w 0x1036558863b104e 0x25e2209c5c90439 0x943678bfb0326 0x6e419c83110b8a) (w 0x1ea438687590826 0x13843d6846b142e 0x9612184df0f5e 0x30ca19cc8cf1809)) (q (w 0x3ec5cb4413827e 0x15b631989948903 0x161e2b8860108d1 0x230a2d0c0510c7d) (w 0x137c3d785bd89a6 0x172600f80510e82 0x91c593820f0501 0x1d643b785c90f62)))))) (q (q (w 0x1eb2140c0510e82 0x215417945c98b92 0x1ec41238213042e 0x1d643b782810b92) (w 0x22943d680510e82 0x2472140c5a10f06 0xad44a5852d8a5a 0x187e3d688cf09a6)) (w 0x11a427d83c909fd 0x15c42bb86010cf6 0x3c9852e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(12,20771215915279992755492794126762762269),(15,138550948839510),(18,330784704215003800642240519691669495693326),(22,127008760782983),(30,6825840278565533507609),(36,128103306305670),(40,102266796630102),(41,139103993299061),(48,96768768655499),(49,1062978716488294539),(53,71031845175179849388621963),(58,130302598029450),(65,1139547611231649980),(74,12987570774167117332512),(77,26216800788927012968970154280804049089308794167310),(78,101167352037523),(91,11677818966),(94,1425454),(97,14564114486),(100,133606435250206),(108,16980582430),(109,139104597401788),(113,26599578080260235488075790),(120,53332555776029),(135,12215058583),(136,1099011912359174291),(154,123615100178952994481725446),(157,16712040649),(172,127008761110663),(207,702614870398582801),(210,9664208929),(217,9187573052624927637678),(219,1819509227992186914),(224,10847144907794660253702),(225,10847144912192706764806),(230,8523413684433464967302),(231,11812348009),(232,1121524411998199942),(236,139102986404019),(240,15705358383),(242,128452205509049651562856456),(245,10994736874783114616842),(290,139104530170013),(293,1378133375436873746),(294,1378164161762451474),(295,1378164162030886930),(305,4464548965583463874585),(314,16443097184),(318,1378133375638200343),(319,517287688802416591789155561955614140104735),(320,1116994974383783996),(334,123617129618052973334986786),(346,136905037242576),(375,309521584107519482296655028257),(376,96768768688267),(387,156547503123621811077211596800598703620128),(388,14794739153262386675778),(396,1468229558448218118),(398,936859786657513607),(401,136904700764249),(403,111829918476942290041921591),(408,85765866643483),(410,9150688575525322817748),(412,1121493073970118742),(413,14020088509751603503195),(414,15839338672),(415,126456052375695),(419,127008090169480),(424,1486246156249423882),(431,309521584070535900715809177632),(435,309514329630138465305336471574),(437,10552240204141474078734),(438,16443203767),(440,13624279181),(447,1585388571379564576),(451,139104932823197),(464,14228791441),(466,75264303281157988875903062),(470,517287688802396784748526995871215754117151),(474,9298280510623711019094),(475,9002857885867223261337),(476,86441553675605619815735313),(482,1896143544348737592),(484,33798608172834084806772845579824859166915435003938),(486,616563959642325039357987618848),(488,212523165492200682788326650029407069528578917757329434),(500,101167352135815),(518,502641438460783041076101636110),(521,117570471193471488694116358),(526,16644776088),(527,511805285337479959051515661745160391819330),(528,29319845736440270149992480),(532,127558852329607),(551,122408351372412926619615298),(557,16913244316),(558,1094477526070411414),(564,194620672491619),(569,36272091640008665385730114),(576,117570471175457090184601610),(580,27506309415048039130251290),(582,128106460790951),(590,299613227610234533880162254882),(591,128654538793115),(592,1621353597059530792),(601,616563959642325039357987618847),(602,69293514628534381390676508779802746962),(604,133605830836370),(616,1639370194860736556),(619,4464634531228745654297),(625,213862125977646),(640,69823841845915484492710030),(642,127558852468871),(650,13872496542212319518776),(651,29079763101887824694923714705530028063),(653,1675405039932162132),(654,1675407238955417684),(655,1121523864255791257),(657,1058470170803429515),(662,139104933028049),(666,136901546647641),(673,1950155949793017888),(685,1067467474655035534),(691,1094478076094660755),(692,63169953139549035506647062),(693,14351864145614343323654),(694,15237573608169932406810),(695,14647012050793696149510),(696,1747451633954258978),(697,14942159955973048975366),(698,15089733908562725388294),(699,1842027226129039394),(700,3449143),(701,3481903),(702,3514655),(703,3547451),(704,1445753894462185570),(706,11806461196059701379097),(707,32040297805993101393985570),(708,163421989087055435124835434502),(709,3481873),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(718,3350811),(719,3416349),(720,102266796040278),(721,3547421),(722,1441255788969852960),(726,12655029420256261439520),(727,3547423),(728,31738066351074600693334050),(729,1787984030600593442),(730,1805998429110075426),(731,14499591248083033849922),(732,96768768655505),(733,6457108103609828458526),(734,9335147005214604083374),(736,222108463185966),(737,1062978719843827886),(738,1094503917571219669),(739,2711851),(740,1094476976247062614),(741,3383607),(742,3547439),(744,3186995),(746,11326598117525976858630),(747,3350835),(748,240188176162094098593387642902),(749,3039543),(750,136905506963643),(752,3547447),(753,3383611),(754,2810171),(756,139104597278899),(758,14020088512500852293692),(759,1427696060410953762),(761,3579060201952221806617),(767,3547457),(769,7708187234437712904646561622360096),(770,3187015),(771,14647165200672710262850),(772,34760233285634986286137366),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318087),(777,3318097),(779,32040223946946570214768650),(780,13872496536165005320233),(783,1139547610693812310),(784,1666466560019677234),(787,950360688727310483),(789,284755528881373903497283764246),(790,3514711),(792,2454419176951518759556780346638370),(793,3383643),(794,2842911),(796,3514715),(799,11677786198),(804,15839133801),(805,37783211917454912755327005),(807,11806208973589243494429),(808,1067482319941329108),(814,3416427),(815,12987070831177367224400),(816,32947139744644018567708706),(818,12618090910408166268950),(819,1896081970556502072),(820,86441553801710807428620317),(821,9335169520462418518216),(822,134156727894237),(823,1135043453391888414),(824,3416435),(825,3449203),(830,133605831123122),(833,1621353595046060072),(834,1135035764528775372),(837,1292583126337929242),(838,8296213655892576140887563882962958),(840,127008761045127),(841,123617277192009961460531234),(842,34458075451054093767082002),(845,134702725218458),(866,136904701657289),(897,100616522227742),(911,9187537021627946107033),(924,103366643761299),(925,139104664256712),(929,12618090910408166268998),(931,544755278406032920444406988938),(932,309521584070535900715876286496),(933,8965964399367460831366),(1015,14832836817),(1016,3383583),(1017,2629919),(1018,1445673074652561430),(1019,1062963873014177935),(1020,10551947470165694996502),(1021,86447346525242053827764246),(1022,136904834859038),(1023,19647110820264355939139598),(1024,102816283074587),(1025,3449209),(1026,71334297747781722267123744),(1027,1445722008624889912),(1028,36574286156377732283760672),(1029,837722313356206107),(1030,1094503917638443206),(1031,114362766901263),(1032,36573843403009611417452576),(1033,36574286124865180886564896),(1034,12986944725439260139551),(1035,2892063),(1036,3088695),(1037,284753715345052483775252078606),(1038,1589803657770385434),(1039,247613398103517356856353030178),(1040,32039338462675541940060166),(1041,100615380738099),(1042,309521584070549424160954171448),(1044,1058448728514674830),(1045,1094477526070378553),(1046,828762948495417479),(1047,27808651550416138681237526),(1048,2482463),(1049,86441553801713007995387935),(1050,708131022280062442320593084447),(1051,96719821358681035907727392),(1052,1058439924568932382),(1053,828762948696744083),(1054,101167352135703),(1055,10551947470165694996494),(1056,86441775180659589822799886),(1057,136905641001160),(1058,136904701427878),(1059,2028466291749516060052333485178886),(1060,11437526296992653131814),(1061,136355079839911),(1063,284753715345052498618726211606),(1064,10551974489564368805902),(1065,37781330205425513064038426),(1067,139103993397456),(1068,1044962122311065775),(1069,9187496418302530863150),(1070,139103993348298),(1071,19647258394216945615552526),(1072,1715924790516842528),(1073,1139513522008596634),(1074,1715935237420761138),(1075,3514721),(1076,2892097),(1077,309514329630138468605683433504),(1078,1896046233139855382),(1079,29319845686869884500394006),(1080,1715907196183052336),(1081,309521584070553915114385702944),(1082,842259452384133254),(1083,102814874558598),(1084,10551947455322220896270),(1086,3416379),(1087,2580767),(1088,707150362641645626),(1089,1099011913835569335),(1091,29319845722916825407553568),(1092,36574286084320138514333728),(1093,2629943),(1094,1445686270402805782),(1095,1414228693312036890),(1096,2810167),(1097,1292563883072208918),(1098,3449175),(1099,2810143),(1100,26599578080260235488083990),(1101,3383639),(1102,3088727),(1103,2547999),(1104,1292563332980850710),(1105,100065961238662),(1106,136351656362041),(1107,1040432131183337622),(1108,136351656386614),(1109,2892119),(1110,3416445),(1111,136351656443961),(1112,14315123807345938333762),(1113,37782916774058281436413978),(1114,20771337617174625256993328191460687903),(1115,1139547611231617208),(1116,103366643826827),(1117,842269349062525062),(1118,1062978718233223343),(1121,8966180598543021457582),(1122,3416411),(1123,2842967),(1124,34760011924706101771681818),(1125,1135044010932404326),(1126,12765664863547799822362),(1127,136904834859094),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1035891143059628115),(1131,1089997560506671187),(1132,1134992872366907451),(1133,8486340029205837258813),(1134,8929061886975671803965),(1135,842269348726947979),(1136,85768349671451),(1137,102816149790859),(1138,136355281420464),(1139,103366643867818),(1140,842274297670213779),(1142,136351119515694),(1143,15704899680),(1144,16912711773),(1145,710595718614070529746301829142),(1146,11806208971939372072977),(1147,3383667),(1148,616563959642325039907743432736),(1149,1715907196183052320),(1150,37783211921949166198521888),(1151,12550873242),(1152,37783396497499936803749944),(1153,1032515441575152628765896966170),(1155,2028448957264014187361744988487686),(1156,247607956756593337525648572422),(1158,13872496542762679066649),(1159,571996609764109550677930729494),(1160,102816283836477),(1161,15839395889),(1162,8633913992245169733770),(1163,124526259304315772796862496),(1164,1116976274834137143),(1165,111612913737874),(1166,1736913),(1167,11585073224686030372890),(1168,14020088509751603503133),(1169,11806461178466844147744),(1170,139103993348266),(1171,1058448728581857422),(1172,849303339624973870246088081440),(1173,139104597401820),(1174,66524279136286),(1176,139100838338653),(1177,129757875929289),(1178,139104932790456),(1179,2028463815567242959403672777801746),(1180,139104932823228),(1181,1693481561116835896),(1182,1396207697464320022),(1183,1116927895785627673),(1184,15503999177),(1185,702630265642000443),(1186,121510599164104),(1187,1117022465396703432),(1188,136905507004600),(1190,16712007896),(1191,13872496542762007986201),(1192,113643639274792352479641625),(1193,1094477526070509718),(1194,1094477526070542490),(1195,5050894460773731803735194545209366),(1196,85767678812187),(1197,16926990841650492131713038),(1198,1400655221998616608),(1199,6715398548333900587023),(1200,309517654212968340240143351840),(1201,134156727763133),(1202,1292586425544015904),(1203,29319845722898681519357974),(1204,10551929440923711389721),(1205,11585118260681431556122),(1206,1094498968359362743),(1207,133056142303399),(1208,101167351906451),(1209,27808651491856696322809878),(1210,1099011915513651410),(1211,1292566082363932698),(1212,16926990841650492131688462),(1213,11806479192865420607517),(1214,9298280538115193675984),(1215,134156727894228),(1216,136904701509808),(1217,1544788004408262688),(1218,29319698144468883111936022),(1219,123315045737123898500644930),(1220,931027631282565655659077369888),(1221,931027631282565655659077173273),(1222,16443203754),(1223,29319698112917294823981078),(1224,10551803340134145040406),(1225,129207784603848),(1226,12765709902292852490266),(1227,1562802403186245664),(1228,29319845736440270149648410),(1229,10588994098295986184221),(1230,1441249191900184608),(1232,1099011914909311159),(1233,34760011924705551143452694),(1234,139104530301116),(1235,1044956623813607624),(1236,9335174018565091754189),(1237,1396214294534086678),(1238,1292563883072307222),(1239,16926990841650492131721238),(1241,1121530463943147736),(1242,227808473501008997628787286042),(1243,26599578134303431016497166),(1244,26599578080272879938953242),(1245,284754017687187864519253942298),(1246,136905506832567),(1247,1589839395724034140),(1248,1099011915513651378),(1249,139104060145757),(1250,37782510927659966457446429),(1252,1950088878576943126),(1253,1589788262728417294),(1254,8486439133692984148102),(1255,1585386372356341792),(1256,1035929081647349934),(1257,9298280539764527923376),(1258,10551929453568162258970),(1259,136905574113496),(1260,307044495029306091031447011394),(1261,29319845722928921511723030),(1262,1139547611231781084),(1263,1855536378965262368),(1264,129758143275051),(1265,20106601840634950078078412002041085958),(1266,1711502556964552764),(1267,12765561280205473407007),(1268,10201538649),(1269,215421213946507966181938552846),(1270,1950162546862784544),(1271,37783211994021605724012570),(1272,15703859230),(1273,11437373169657520209951),(1274,299616249518986732073845473305),(1275,1292583676697788442),(1276,14020462341507164897340),(1277,940939013525403965817992208413),(1278,1292568831210225696),(1279,114852565067372739238002739),(1280,1139544860908806301),(1281,12618009843415447429145),(1282,792729753094414482),(1283,101167351095319),(1284,116009685147786),(1285,13318999627365622546498),(1286,36573216146123571549315086),(1287,12617969311018800898073),(1288,269902968788159846498022473772),(1289,269902968788159846498022473789),(1290,13651113095330674655303),(1291,15772434637),(1292,10551929440373620023313),(1293,86748101947868244244430873),(1294,124828527693248773672034402),(1295,1288114707726852118),(1296,10552235715936553009183),(1297,136903694680181),(1298,12765709898993713274909),(1299,16980467932),(1300,35063091961364546388115530),(1301,15839395945),(1302,19647073926779507122053142),(1303,14564352146),(1304,29319845722916825340444701),(1305,68613440138143526198296711),(1306,113652309244507546731610184),(1307,139103053611165),(1308,1139540461520126109),(1309,106394622530856391981580320),(1310,57128644878783260614418486),(1311,828762947891437703),(1312,75264598447103409489559705),(1313,98416425255046),(1314,134702792401050),(1315,262474119626695508612178575426),(1317,1558361479949549659),(1318,122106119917491674992148514),(1319,309514329630174497402702397472),(1320,1441249191900151840),(1321,133606435250386),(1322,1094504467595583690),(1323,1896150141418405944),(1324,139104530219186),(1325,122105972343539085047332898),(1326,846853145309220565352855535686),(1327,2515266406971510306941989988876316),(1328,114859759342610675168288800),(1329,37783211944482009621430304),(1330,1445708812874612768),(1331,29319845722916825407619104),(1332,2068969201561778894192116961984518),(1333,12550750362),(1334,1062978718233125003),(1335,1855518784363036704),(1336,846779545692643467),(1337,1058449279075721355),(1338,4612122915974116933661),(1339,9150404751430072582169),(1340,1135035764461666505),(1341,2028404383261169895528399909265414),(1342,1094477526137757862),(1343,1044962122311057582),(1344,139104597278925),(1345,12282282134),(1346,136905573728345),(1347,12064621030353373036610),(1348,96768768655375),(1349,1058448728716075162),(1350,136903761952921),(1351,16711999704),(1352,16711876809),(1353,11806479192865622130720),(1354,11806479192865622065184),(1355,139104932921527),(1356,139104597278907),(1357,139104932823227),(1358,3579060207452397232153),(1359,842273746773524627),(1360,136905506881719),(1361,136903694917815),(1362,103366643867802),(1363,102816619405466),(1364,139103993200745),(1365,1094503917571096746),(1366,1860098252708995154),(1367,616563959642325039907743424544),(1368,104579573337762635197145119),(1369,96218408689806),(1370,1445708812606111776),(1371,10551785325185745502233),(1372,1121530462130856089),(1373,1094478076094898330),(1374,136905506832571),(1375,8966153550553824026798),(1376,1072109273213833035960054702106),(1379,136903694917816),(1380,9799082127),(1381,94907170881870340119027738),(1382,207993875130454222513822056454),(1383,136905573990553),(1384,100617059221639),(1385,9187519004480590168217),(1386,16644243545),(1387,16443203738),(1388,103375185313602399407587400),(1389,133605831155925),(1390,121509726724252),(1391,93696068076206599713513494),(1392,10551929453568162258958),(1393,37783211921949165929889821),(1394,123615100291544634567647238),(1395,127006881923177),(1396,517249969341432039186687935647780430217282),(1397,14315123796898765725730),(1398,122407096840658888262115334),(1399,792729752825897095),(1400,102816082509963),(1401,136905507004632),(1402,139103993274572),(1403,68725987057694),(1404,1040432681274695830),(1405,29319808829428677921341469),(1406,1540340479873966102),(1407,941301804506161199),(1408,32039522930116279035576326),(1409,14905419607257471377442),(1410,15200554014284406333471),(1411,29319808829438021958082586),(1412,100067437764751),(1413,1932097572630626336),(1414,96218677125262),(1415,1058449279075868826),(1416,8670911078028834889870),(1417,13872514559911175979096),(1418,8486322025257252274310),(1419,11806208973588706598929),(1420,941305103041044527),(1421,127008157278374),(1422,130306960687260),(1423,1139544860371943580),(1424,1040432681274515591),(1425,129206173646957),(1426,11437499272096421175334),(1428,96718677547955175890878481),(1429,1098993769745629280),(1430,136904701657254),(1431,49481848905753),(1432,20771215883096574528309364107185029154),(1433,139104933011682),(1434,12617969311018801094687),(1435,1179681),(1436,12987070831177165439005),(1437,136905574211810),(1438,26296202859679909463449614),(1439,702614872546091038),(1440,284755528881373903497283764250),(1441,846779546095444138),(1442,824256599484997767),(1443,824256600088977543),(1444,133605830893746),(1445,138554170474672),(1446,36574286124867380446691360),(1447,8523143442064859005063),(1448,1094503917571063974),(1449,12550873258),(1450,127008760971335),(1451,14832787602),(1452,138548934877277),(1453,6715317457704702402614),(1454,139103993397424),(1455,9297978721614351261750),(1456,56825417187140972093505674),(1457,1058470170803527855),(1458,1098993769745629248),(1459,130305752514731),(1460,1040428282691043463),(1461,96768768532615),(1462,806241102067851402),(1463,6789226074625692450954),(1464,1139540462124204220),(1465,100616521998366),(1466,16443203723),(1467,1053944579198673062),(1468,136905037242544),(1469,139104597409979),(1470,139104932954299),(1471,12987070831177165439006),(1472,15704317982),(1473,139104932921560),(1474,1094503917571219657),(1475,134702523932838),(1476,1053925882802675799),(1477,1089954680358510679),(1478,130301792723082),(1479,76472675504782428916056208),(1480,129208119345182),(1481,129200267509790),(1482,6936818041062713122950),(1484,9187397371002807853192),(1485,14564303000),(1486,9298276036165035147440),(1487,96768768458791),(1488,96768767614991),(1489,9150648010689123573927),(1490,1040432130981437511),(1491,136904768463032),(1492,96217066496134),(1493,11745247375),(1494,1121523862913605782),(1495,133603012305062),(1496,1540294300922478614),(1497,1540364119910842390),(1498,1134973634403524694),(1499,1135040155125456982),(1500,129207381229632),(1501,1058449279075877039),(1502,6567734527056520831059),(1503,846779546229465235),(1504,1058473471016042667),(1505,9150404784419448447030),(1506,9150675031733708955702),(1507,103367400738063698075312153),(1508,6789226074074460078218),(1509,6899911046515867721866),(1510,126039704146252481790967868),(1511,102816619511962),(1512,788223404419457159),(1513,1094478076094898346),(1514,896317493198766215),(1515,1094477526137757831),(1516,102816686727318),(1517,842274297670328455),(1518,139104060145781),(1519,792729751819272330),(1520,103367622207080622914215958),(1521,101167351849095),(1522,102816686727334),(1523,842274297670393991),(1524,1040432681274720431),(1525,15237528568874922598422),(1526,68725718106141),(1527,127001244287006),(1528,11437499272096421175318),(1529,139100771729562),(1530,8966135536155247394970),(1531,1121523315976356014),(1532,1139547611231748280),(1533,100065758928919),(1534,66498447197151379519078544),(1535,102264782405655),(1536,85768014356507),(1537,6862891406993494630427),(1538,15570698385),(1539,1441231052038701103),(1540,11437373169657520111647),(1542,11806208974138932191257),(1543,842274297670189191),(1544,8560329705971848175787),(1545,103366643630227),(1546,15435825199),(1547,103366643654803),(1548,19647110815760756311769105),(1549,842259452384067718),(1550,13651680549433143640114),(1551,846779546229514387),(1552,8670811985642087702675),(1553,65288783485255803557019783),(1554,1058442681200525451),(1555,15435743279),(1556,1040455770549117094),(1557,15705358422),(1558,8633913992245169700999),(1559,828762948562706567),(1562,20771337617174625072525887454365171743),(1563,68725718564893),(1565,136904834900054),(1566,136905574113464),(1568,11437274089915626496022),(1570,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076273,get4 s2076273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180626f861f0f5d 0x187e00f80510e82 0xa02320c46b1665 0x1722140c5a10c3e) (w 0x1686028874109c2 0x114c51b84a50669 0x1ebc26985630abe 0x13843d685a109be)) (q (w 0xb3400f80510e82 0x1dbc14082d10dde 0x137c3d742818f06 0x16862708600866b) (w 0x7c02887410502 0x20403f8572803f 0xa06293856080a3 0x1c32293c4d309e1))) (q (q (w 0x51c48145c997f6 0x79c4294601886e 0x2d24147461f8462 0x234c30f822c8cab) (w 0x954300461f838e 0x8ac11882f70bee 0x1eac3ca88b503ce 0x1ea40cc876f05a6)) (q (w 0x13d428b84ad003e 0x209e3b787a90332 0x1ebc26e861f0f59 0x1e9c0a38517104e) (w 0x1c340cc84f50ede 0x2aaa28bc01f0f52 0x1ebc0f38219081a 0x30d427087ad09be)))) (q (q (q (w 0x1dbc3d5879509be 0x1c3428b87410332 0x2b02206c7b50f52 0x17b443986990462) (w 0x6641698437028e 0x1ec43b787a90f4e 0x83c43945178f66 0x6641698437116a)) (q (w 0x145c3a087a709be 0x1dbc3d487ab0f2a 0x103438687b10f66 0x223c300440d8f6a) (w 0x133c04a4517828e 0xd941e78472812b 0xca445685590aae 0xbdc4358a4f0bee))) (q (q (w 0x15621e7c43705a6 0x2fc34a4095812a 0x2082300c2bb056e 0xd9402b807b0176) (w 0x1fe44f385590572 0x51c43588b5107e 0x18cc45687a7086e 0x17d42fb87f10bc6)) (q (w 0x8c411f82f70d5a 0x1ea439487ab0f2a 0x12b43b787b505a6 0x2ac459185588177) (w 0x2b040f3863b0d32 0x1e9c21b8147116a 0xb4c3d487ab0f2a 0x1dbc3da80bb095a))))) (q (q (q (q (w 0x137413f40bb8e82 0x17dc2fe88ad10ce 0x1ea411882f70556 0x10343b787b505a6) (w 0x13741d6461f803e 0x17dc2fe88ad10ce 0xed21d6c2d30f52 0xeb417a829509ba)) (q (w 0xb4c05d87af0c3e 0x1c34206876f0f6a 0xa340308b6c8177 0x7a1d6c1c715f2) (w 0x1a56206861f8556 0x138413f48278f06 0x17f44568867104e 0x1ea411882f70bee))) (q (q (w 0x10343b787b505a6 0x9fe38687830176 0x9fc34a84e10769 0x2ee3c180bb081a) (w 0x2ec13fc1990e19 0x1b3a05dc7a90f06 0x7c3b7803d0552 0xae201ec70d0f66)) (q (w 0x1fc42f187f9140e 0xed60a382f70bea 0x103626982cd1349 0x1a565d1806316dd) (w 0x1034413c3b50f4d 0x1dba206c01f0ede 0x2492413c01f104e 0x2fa4146846f043e)))) (q (q (q (w 0x209c166855f04d6 0x134c34a8231081a 0x139c2af440d803e 0x9ac133847110b2) (w 0x71c1d6828d04aa 0x10343d784dd0f5a 0xf6386801f007a 0x1036138826d0abd)) (q (w 0x1e0a34aca5b05f1 0x1bba01ec0bb007a 0x10c451b83f71462 0x14bc51384a90a96) (w 0x7c3b78231152e 0x3ac078886e904f 0x1bbc1298137051e 0x2dc40e282e9001e))) (q (q (w 0x18c19e839316de 0x1dbc26988270a4e 0x2a5a031c61f003e 0x18c3d7801f1876) (w 0x1e0c3d4803d0e1a 0x424007403d8176 0x20c1a08a3680c7 0x1d02078c8b717f2)) (q (w 0x187e613803d807a 0x209e235825514b1 0x18cc15d89e10859 0xb4417b85f50bc6) (w 0x28dc3d389590dde 0xe9c499484d8862 0x8c4120884d10ab 0x2072439c4d30f06)))))) (q (q (q (q (q (w 0x118c1668959041e 0xe4c5b88a37109a 0x10c44398527067a 0x1e0c3d4876f144e) (w 0x2ec269803d041a 0xdfc2b1461f8c3e 0xf430f8334903b 0x187e42a8a38807b)) (q (w 0x1e0c3d4827f0079 0x99c136828c807b 0xce619c86ac909b 0xee2439c5a10e81) (w 0x13ba43dc43712ca 0x21243b244ef93a6 0xa6c17a48858f1e 0x22fe11b8886911f))) (q (q (w 0x3a460c29b0dcd 0x24160e488eb84ae 0x21243b184dd0ec2 0x6e417182c70486) (w 0x8ac0f681ef045a 0x242e230864d0bc2 0x1ec2eac5d5049d 0xa1c332804f0282)) (q (w 0x24be08289d515c2 0x1e0438487850eaa 0x19342f085af0e4a 0x242c4a5c6431136) (w 0x118411681b90562 0x1d9c497871a9217 0x242c3d187350f82 0x190c2d785e11136)))) (q (q (q (w 0x6e415884610c9a 0x25c17c490b845a 0x219c2fa8ae108ca 0x30242ef85cb0afa) (w 0x1e143ad870f0536 0x27542118b34812f 0x30242ef857d0c5a 0x1e4c3b4871d0536)) (q (w 0x1f02497c097086e 0x267e3f68959886e 0x8b40dc890b125e 0xbd42a8853e9217) (w 0x9c09649b18cfe 0x271e00780c316d6 0x3c38c8a330a1d 0xea41d789c713aa))) (q (q (w 0x19342d781ed1332 0x6e404b892f08c2 0x13740e487de938f 0x271c3f289d3801e) (w 0x4c4161814f02c6 0x7bc11681851216 0x1f7a4e3c22b03da 0x274a482c4dd120a)) (q (w 0xb8c48282c7029e 0x7b44e384010fca 0x6a4116822b03de 0x191445689f8920b) (w 0xb3460949c788c2 0xe24471800f138e 0x90c48b49c78122 0xa6c5708b3d0fe2))))) (q (q (q (q (w 0x1e143ad870f122f 0x271e03b89c7086e 0xb3424d8bbb1695 0x274e14d82f50a82) (w 0x1e4c3b489170e39 0x118248bc077138e 0x2b843f8864312b2 0x25663f687670e36)) (q (w 0x2b844e3c43712c9 0x245c0a78baa93c3 0x5da48bc07712b2 0x133c2ac82cd171a) (w 0x10dc00780e109e2 0x1f0447183890122 0xa5c11c81b69467 0x26a51cc2f505ee))) (q (q (w 0x28e416d85770476 0x17d42318987089e 0x113e57087f10c86 0x238c0488c1b1465) (w 0x1c6c57085a7115a 0x245c20088a90fda 0x6a40c2890500ee 0xb1c12c87649467)) (q (w 0x137c27082cd060e 0x1d6c3aa8437117e 0x2dfa51cc7210eae 0x17f43f8886715c2) (w 0x8dc4914a498bea 0x1c244f087849247 0x11824f0ca491246 0x28e421b81311396)))) (q (q (q (w 0x1f44f0875b0e0a 0x299449149cb8e0a 0x1f43878709086e 0x272e4e589e193c2) (w 0x8dc14d807d13d5 0x1e4c3b4871d13d7 0x1f44ac49cb9396 0x2cc24e5c9cb0e36)) (q (w 0x1ffc42f8395052e 0x1f451cc105089e 0x1e443f6871b046e 0x22a43d187d70e6a) (w 0x272c20083ff07f2 0x28ce0c28a33017a 0x2f1452cc3af09f9 0xb1c12182590eca))) (q (q (w 0x221c32182cd11ee 0x1d6c118843708c2 0xa8c03c890894b7 0x17fc2d782f902fe) (w 0x266432682db0762 0x4421b8461110e 0x5440a7800f0eb6 0x1d543828a5b0262)) (q (w 0x8c43af87210eae 0x1674060814c94b7 0x183403c89d5166a 0x10dc1cb87970e1e) (w 0x119423a83d3088a 0x219c2a0853f08c2 0x29243f8889b1006 0xbe42fa85f90bfa))))))) (q (q (q (q (q (q (w 0x126c30c459d8536 0x1e2c2df84970382 0x50418984870ae6 0x27541f9807900f6) (w 0x226c40181b915c2 0x190c323894b0b5e 0x41421b84610c9a 0x1c943c087090f0a)) (q (w 0x55c1588a5b0b3a 0x1f0a0e0c20d0462 0x275459a84610846 0x17f43f8889b10ce) (w 0x1c7414d82f90bea 0x24222cec7930ed2 0xa8c0a281410206 0x16bc17c817f0302))) (q (q (w 0x22fc32682db0bfe 0x186603e843708c2 0x1d5c3aa87050eb6 0x2f44f0875f0e42) (w 0x706118859d0382 0xa5c45fcaed036d 0x16bc17c8a4993aa 0x221c32682db0bfe)) (q (w 0x1ec3e0843708c2 0x1fb43b3871b12b2 0x1e8c3eb87350f22 0x22fa0e0c2310382) (w 0xbdc4ea829705b6 0x19342ff85af05f2 0x15d40a089b494b7 0x118c1ca860d108e)))) (q (q (q (w 0x1ec3e0843714b6 0x1fb438d8a3900f2 0x1e8c3eb87350f22 0x10041ff83f91152) (w 0x61451982310382 0x2f9c00749b58352 0x872519c8e911c6 0xa440f38a658372)) (q (w 0xb3409880eb0592 0x16bc17b817f0302 0xc62558c5ff0b9a 0x297442f802109c2) (w 0x184429d85130aa2 0xc242db849b0c46 0xe5c3dc879709e6 0x111422084370726))) (q (q (w 0x1934344846108ca 0x2f411b8ab10c5e 0xc1c5c946239466 0x2b0626f84e10e2e) (w 0x1c3c21b8a33017a 0x3a561c7010e16 0x2b16471822d038a 0x188c03b807d017a)) (q (w 0x1e3a311c8e91586 0x1384147830704be 0x60405e80eb09be 0x16bc3c087251466) (w 0x1e1421b84610c9a 0x1f4562873c9587 0x1c244748ac300ee 0x8dc55846238c46))))) (q (q (q (q (w 0x1d3a519ca33017a 0x28cc03b807d158a 0x1f0421b84610c9a 0x188c3c8871b11d2) (w 0x1d3e0a88bce8c47 0x28ce617800f03da 0x9f456c848309fd 0x17441d786650e86)) (q (w 0x10cc458841f0c0a 0x13cc24d87c30a82 0x11941c9839706c6 0x193433b868908c2) (w 0x1f411b8ab10c5e 0x1fb438e8a33017a 0x188c3d287d90f26 0x29c213ec8e90562))) (q (q (w 0x42c007462383da 0xb8c3118bca94e3 0x29361518a4c9587 0x1c0438784371581) (w 0x2b0c1204ac18e16 0x185a13ec27d158b 0x109c21584df00aa 0x13c42678ae9075e)) (q (w 0x10dc2318393072a 0x1e8c1fc83ff0f82 0x193431d84010fae 0x1f45588b238d32) (w 0x1c6c51980bd046e 0x1e443f68ac50802 0x26d4474827d0802 0x11824dac1850352)))) (q (q (q (w 0x28ce29f82f50aa2 0x1fc440185f50c86 0x19fc5194ac58b52 0x177c2e588670bea) (w 0x2b845d08c089467 0x174c3a4824e964f 0x2fc1638007059a 0x4c4027801b0486)) (q (w 0x2b844ea8c090506 0x2b14519869f020a 0x61415886a50536 0x1aa435e86a10d56) (w 0x11ac25c4b318802 0x1ad418386b904be 0x10dc26f84e10d6e 0x2cce35086ab0d5e))) (q (q (w 0x6140d48ac30d46 0x1aec2008b3111d2 0x1d92351c9b50d7a 0xebc285871913aa) (w 0x25c49789990752 0x227c6044097958a 0x25c3b3871b13aa 0x4c416181b904e2)) (q (w 0x245c485822b045a 0xa540e089cb017a 0x8e411d881e812f 0x113e2278a39072a) (w 0x4c42ef857d13a9 0x994163889f9812 0xa5411682e30372 0x1f5c3d1844e936b)))))) (q (q (q (q (q (w 0x2882561c735089f 0xbe42fa88ff0fe2 0x23b25a4c2950462 0x1dc5a4807d136a) (w 0xfe4454871b1586 0x25e04b840107fe 0x8b448581b9113d 0x2d244e58751122e)) (q (w 0x1fb43b4871d0802 0x118204bc295012e 0x8b40dc894b125e 0x27840e0873d122e) (w 0x1e4c3c887550802 0x61415881a9012e 0x2cc435d40978d46 0x8ba04bc0970ea3))) (q (q (w 0xaa404b489f8122 0x56c17a40978d46 0x219c2fa89d508c2 0x56e2ef85cb0afa) (w 0x142c1d48a250eb5 0x190c31982c704e6 0x1a8e12c844908c2 0x57c08180fd14f5)) (q (w 0x1a8c098817f02fa 0x168c45685ed0eca 0x118432686450b5e 0x1c1422482dd14ea) (w 0x1d7c39087570dce 0x168e200829b0546 0xb7435187490ec9 0x8fc59346a38dce)))) (q (q (q (w 0x10045198ac50d46 0x271437086e71442 0x168e20085a3158a 0xe4c40185f51311) (w 0x5f44c785a90fe2 0x1a8c09c87c28d47 0x1bfc38e829b020a 0x10042d188ed8ed2)) (q (w 0x242e33487c08b47 0x1fc445686430129 0x1c6c0c2890b0b4e 0x1fb40d386fd0892) (w 0x1bf43b387ed05ba 0x61404b81a70b46 0x1e1204ac097047e 0x118432685af0cd2))) (q (q (w 0x1bac3aa84010892 0x168e38487930f22 0x22c27880750151 0xe8c4fc40758746) (w 0x11841188645115a 0x1b9c22482dd14ea 0x166c0a649178802 0x86c0c0414d8ade)) (q (w 0x4145628a331812 0x245e20089170536 0x1c14370829b1389 0x23b448bc401122e) (w 0x4cc02848ed8802 0x2c0c2d78ae113aa 0x112453a84610c9a 0x182c1b28558925f))))) (q (q (q (q (w 0xbdc231894b9606 0x1fc445685f50c86 0xffc1fc890b0b4e 0x1c6c22482dd125e) (w 0x1cd43f686fd0ece 0x2f447687a30fae 0x69c0c285a3012a 0x2145864095812e)) (q (w 0x3c4c4c1ed125f 0xb344788886936b 0x8ac1188251058a 0x100400781ed010a) (w 0x287a4fcc82d11d2 0xb2c3f88a2181d6 0xbdc12885f5051e 0x7b4042822b0462))) (q (q (w 0x1bf438d800f05ba 0x23a441689f90fda 0x7cc2458b4a93f3 0x2afc165800f17ea) (w 0x1bec12f8a7d17ae 0xb345524a7b8bda 0x118432288ad14f6 0x1bea53dc8e911e2)) (q (w 0xa3c12f86f11682 0x19342d7817d01d6 0x4c44788abf88c2 0x3044844b318802) (w 0x2040bd83f10546 0x2ac444d82f900fe 0x193432182db0bfe 0x10042308abf110e)))) (q (q (q (w 0x23c437186f50dda 0x1b845988a7b0462 0x29ee20089f9017a 0x142c39987d51211) (w 0x20409983a905fe 0x6040be83f100fe 0xa3c16380eb04e6 0x3c0f98716957f)) (q (w 0xa3c1658abf0216 0x2c0a55fc8e904a2 0x1f543d08b318ae6 0x3f4147825f0e66) (w 0x5f403f808101d6 0x2afc0988ac102fe 0x226c45685ed09be 0x193432186450b5e))) (q (q (w 0x29d423082350466 0x2f453d844905ba 0x220a53dc40113f2 0x4cc5984abf8752) (w 0x5f4443807f0102 0xb1c07582cd0302 0x19342d78251051e 0x1f643d280bd08c2)) (q (w 0x23c438e86ff0e6e 0x2cc653d840113f2 0x97c3e18b410fd5 0x16bc0be80eb051e) (w 0x23c45b6c4610c9a 0x29ec38e8b310262 0x137c3f24a7b8802 0xb2c085800f03e6)))))))) (q (q (q (q (q (q (q (w 0x1f7a598c8e9051e 0x9445984b6f89c2 0x69c53d89f9017a 0x240c2d34b31830a) (w 0xa3c075817d0f82 0x1f925bfc13104be 0x8540bf4b8d89ba 0x17fc2d782f71727)) (q (w 0x1f041d78a250c76 0x2cc40988b7f0fd2 0x1bf438d844905ba 0x27e405e8a7b0fda) (w 0x2d924fcc1a7030a 0xb341f885ed0752 0xa3c16380eb04e6 0x11f42c34b318f26))) (q (q (w 0x14ec16f84af03c6 0x17b4490853f09f6 0x90c12f878f0a26 0x190c47b87250f12) (w 0x191c4018645115a 0x2cc20f1c44908c2 0x16bc0f1828f1442 0x22b4321889b0c9a)) (q (w 0x112420084610c8a 0x1c243c887930dd6 0x69c0c2809513f2 0x2d245934095812e) (w 0x28cc48b86e70dca 0x10044e286e1158a 0x1e120f1c2a9052a 0x1e3c44183a9144a)))) (q (q (q (w 0x200c29f85110a26 0x118432186470c66 0x1c2437585a30892 0x78e200829503c6) (w 0x1a8c23ec13111fd 0x1e4c2008295020a 0x161c15487688b0f 0x1d9a0f1c1e30e3a)) (q (w 0x17d43f882a91216 0x1fb437e871b12f6 0x25414a81e30f22 0x2560c28097034e) (w 0x226c28583a91669 0x22243e585f50a22 0xb1c166874905ea 0xb8c16340978e22))) (q (q (w 0x8ec45f87b683c7 0x275417a82f905b6 0x172c03d857d0bea 0x1f141418b3d0bbe) (w 0x1c4408287990e5a 0x168e12181e28b0f 0x8b22c3c7cf0b0e 0x6e405e82310122)) (q (w 0x17d4604892305f2 0x3c2d487f10af2 0x4c40a8814f13aa 0x1f343ae88af0b0e) (w 0x1eda2c3c7870e22 0x1b9647b84fd075e 0xbdc1b482050c61 0xda62fa868f0aaa))))) (q (q (q (q (w 0x1f427e8ab10ced 0x1d1428983af046e 0x2f5c41682430f96 0x1edc154810b051e) (w 0x2a9c0a8814f001e 0x1e1c0c287110b0e 0x25435887cf0f9a 0xebc43285ec8c63)) (q (w 0x90c12f87cb0a26 0x18c631881a890cb 0x93c306844d0bd9 0x25c2e983fb080a) (w 0x4cc09a8243000e 0xa0c027801b0262 0x22b457089d51812 0x17d42fb87f10b96))) (q (q (w 0x1d74457810512f6 0x1e6439687c50562 0x1bcc16e87110f9a 0x23ba003c7cf0f0e) (w 0x42c00781ed03e6 0x25e47482cb051e 0x133c1b486490a75 0x155c2aa82a30462)) (q (w 0x19fc347897b05ee 0x1f2c28986e50bea 0x25c099c24304be 0xb743cc872d0f8a) (w 0xaa43e787870de6 0xda648187ca812f 0x22b447887b70bda 0xa3c075817d0b4e)))) (q (q (q (w 0x1f1409981310f9e 0x1bcc16e87990e5a 0x13456641338f9e 0x23f40af815d0a32) (w 0x25ec2fb859f05ba 0x1e64396811511e2 0x3f437987cf0262 0x1fc40be817f0206)) (q (w 0x4cc14a897b0bea 0x1c4400380970262 0x1f3c31881a70de6 0x61404a87870f9a) (w 0x169c4568602809b 0xfd204ac7f10c86 0x2f21fdc2fb05fe 0x1dc0dc8211045a))) (q (q (w 0x2fc2ea42118462 0x1f435744058362 0x175612c87be8ba7 0x180e44d8afd0721) (w 0xbdc42f85f500ee 0x19260488b688c63 0x244c31881050185 0x1cc1fb837d06ee)) (q (w 0x5dc2a5837100b6 0xb8c072826b0592 0x61402681a703c6 0x1abc3dc8a388dcb) (w 0x6b41928441086e 0xfec1f9846108ca 0x15e444a8643050e 0x41457085a90fe2)))))) (q (q (q (q (q (w 0x5341d984fc9113 0x10dc2a885d50f2e 0xa1c230804f035a 0x1784338864313aa) (w 0x18bc314889b0b5e 0x1dc1c8831307e6 0x3c00889131112 0x1cc1fb837d06ee)) (q (w 0x5dc2a5837100b6 0xac4072826b04ae 0x69c0ab804d030a 0x41416682c90486) (w 0x152a02dc6e503c6 0x16c06183b384d6 0x183202dc04d03c6 0x17561ff83f9072a))) (q (q (w 0xe5c4c346e588c6 0x2f245fc46108ca 0x6e41188213044e 0x118c1b285529227) (w 0xffc1fc89870c1a 0x1dc01a8880922f 0xfcc44484370626 0xfdc08f812308c2)) (q (w 0xa1c2a581b91226 0xac412182c304d6 0x22542bc8105034e 0x27543f886430b52) (w 0xbe2440c1850262 0x22fa11dc2970476 0x1cac11d8577122e 0x2842444c6af0f72)))) (q (q (q (w 0xfe423b89218962 0x118c2a9835b07fe 0x222421b899508c2 0x288628889f994c2) (w 0x58c0d3888104ee 0x169c45688c502ca 0xfec3f886430bea 0x4c44ea85a9112a)) (q (w 0x2482440c105030a 0x265421585530756 0xe541cb88c5115a 0x10dc0be886f0b4e) (w 0x298627080bc9473 0x5f451c82db0129 0x92c27e4a39886e 0x18dc30686730bae))) (q (q (w 0x266421583ff07f2 0x1d9418883af06b2 0x4b402185250a62 0x144451c80eb01fa) (w 0x1d6c21b80c30a96 0x1d7c3ab86a5001e 0x5440a781631102 0x614158805b0262)) (q (w 0x2662021c04d034e 0x1c642a583af07ee 0x245a02dc25904d6 0x1a3c11d85570d26) (w 0x18ec31985ff0c86 0x1c641d789990856 0x16c13b85110a4a 0x58c0b2870f086e))))) (q (q (q (q (w 0x1c2c38081850262 0x1c140d3869f0e26 0x92e26f80bc80b7 0x1c5c2ebc4dd0ff9) (w 0x15241fb8ac11072 0xb1c440c26b0a96 0xac402d82e30592 0x10e021804d030a)) (q (w 0x16e08289ad13a9 0xfec1d7847313f1 0x22542fa86430856 0x1fc41ca88c5115a) (w 0x275443785a70b52 0x10dc1fc83ff020a 0x1341578042935b 0x27e61fb88868087))) (q (q (w 0xc622f7c5ef05c1 0x10cc2438a87950e 0x11841f98359072e 0x2b361fb8a8d131e) (w 0x90c14380110766 0x15e408287d90f4a 0x1fc432185a9112a 0x2bf63b4813113aa)) (q (w 0x10d424184b7148d 0x13e41fa83ff07f2 0xebc332842b085e 0x9dc28885250fd6) (w 0x4143ec87a515fa 0x22542d38671118a 0x1da409889d50b52 0xbd411c85ee948f)))) (q (q (q (w 0x8ec523829505f2 0x3c3e187f10bea 0x53c0b1816513aa 0x614158813102a2) (w 0x1af439b87d902ae 0x58e3b4871d034e 0x17d4143891305ed 0x8e62d487f10af2)) (q (w 0x118401184231599 0x190c1438b3507e6 0x16a43f88579112a 0x232a489c3f7020a) (w 0x18bc2f08287090a 0xebc1fb8b350c12 0x9ac3f5854b0a92 0x1c74082824304b2))) (q (q (w 0x58c3b487c303c6 0x134157804d0086 0x58e27087ba8087 0xe543ea84731471) (w 0xeac1d783ed07fe 0x10ac230846305fa 0x1fc44628643132a 0x11ce21b85370b4e)) (q (w 0x5441288a71051d 0x155a242c2ad11d2 0x12145534609886e 0x10e021804d090b) (w 0x72c51cc4e10fc1 0x42c4168291017a 0xab44748151001e 0x2b3603e885e948f))))))) (q (q (q (q (q (q (w 0x54a57ec1050dcd 0x16bc4ea4b2781a2 0xe7461e89cc9663 0x9ac2a58417151a) (w 0x2c9c004805f00ce 0x2c9e02680430352 0xebc32585351331 0x275437387650eb6)) (q (w 0x26ec3784535812a 0x14d416e86e70df6 0x2d260698a2e9377 0xb342a58535157a) (w 0x14d609882c5131a 0x54c0698abd1375 0x4c4478853500ca 0x10c0268185164e))) (q (q (w 0x16dc30d83988a6b 0x1e94216835b0c37 0x24c0988b278fb2 0x23343f54b658f86) (w 0xffc1fc8b6496d3 0x414478886f08c2 0x1fc432185a7118a 0x2d96098876913aa)) (q (w 0x2d925bfc8cb0a99 0x10c0d481850a6a 0x5f41f68a248a6b 0x25ec2fa87f10c66) (w 0x2d96373875b138a 0x14d602682af0a69 0x1c5c04688391619 0x1c5427084dd017a)))) (q (q (q (w 0xac45f682dd11f2 0x2e5e38e88398dc2 0x1340c281a90a6a 0x15dc48b45358086) (w 0x2542a982db08ee 0x152c28885a7115a 0x1fc4321846107ee 0x2e8e292854a9743)) (q (w 0x1fc4321846107ee 0x26ee47889d51376 0x152c1d483f713b5 0x4144edc525157a) (w 0x1bda5e5c8f11757 0x1a4a5f3c4e111f2 0xa0c2ab8917052e 0x23dc2f088670d1e))) (q (q (w 0x245e27e86770cea 0x144448b82430d35 0xebc31583f70a96 0x1bd437186fb0de2) (w 0x8444e4469b8dda 0xfdc23088870c9a 0x2fb6121826b0a96 0x22b414389ff1669)) (q (w 0x191410885e11136 0x1184443864d0c86 0xb1c139854b07ee 0x2543df8ae117da) (w 0x41434d82dd0272 0x1a6e47889bb1796 0x2f424ddc89b1669 0x61434d49ff83de))))) (q (q (q (q (w 0x2f2e02680430a6a 0x192c34b83ed1615 0x30c2a585110aae 0x2543ad813902fa) (w 0xfb6373844905ba 0x10c02681851796 0x1c52585c04d055e 0x1d25e5c4e111f2)) (q (w 0x152c0078123047e 0x1d6135825715e2 0x9cc38b85d70a91 0x1d416582c703de) (w 0xb740d48bcb017a 0x152a03ac1850dc2 0x1d40264123951a 0xabc58585350086))) (q (q (w 0x11243704075809a 0x2f460dc88288baf 0x10c58585d700e9 0x9644628b6880eb) (w 0x1f0c09c86690b4e 0x2c9a2ebc2cd058e 0x10ac23083cb07fe 0x167c462864302ba)) (q (w 0x19a443785a70fe2 0x175c08287c30272 0x1bfc0c281a90126 0x2b820aec8f10e3a) (w 0x5743b443cb92ca 0x1d6021853500ea 0x18dc2a586730c41 0xebc4cc842b07ee)))) (q (q (q (w 0x1bc412186fb02bb 0xb3416e82c517a6 0x1b8c5f385888a6b 0x2f342fb45898dda) (w 0x85453a82f707ee 0x3f458680bd0b12 0x2540be817f0206 0x12c02f80650a6a)) (q (w 0x24c09888f102a6 0x20e429ac2ad11d2 0x2a822c4c1850352 0xab412f828f023e) (w 0x9cc08f854a8baf 0x188615682c7051e 0x276a2c4c58904a2 0x1384465483981d6))) (q (q (w 0x266405e83f70a9a 0x1f0c0a983af1312 0x23a412f87eb0262 0x1940074989855a) (w 0x23a414782c50216 0x262647889889617 0x47c160898d0a95 0x2624156828f1616)) (q (w 0xb062c481850352 0x1bfc3e1813902b9 0x61438e88f10486 0x175c3f58621055a) (w 0x10c03a85890582 0x2af43c74043809a 0x231421583a9075e 0x5f43c285a7086e)))))) (q (q (q (q (q (w 0x92c3c640758262 0xb065d5875482bb 0x162631583f70765 0x4143c282c10f1e) (w 0xb0615787550e12 0xb042ebc4370f09 0x41403a81e30f26 0x6143c987090eaa)) (q (w 0x207a160c1a900eb 0xeac1ad81d707fe 0x10b4143846105be 0x15e43218095144a) (w 0x16a43f88295118a 0x19a4437805b0b4e 0x1e1408284490272 0x1c943c481850486))) (q (q (w 0x75e3c986eb0f02 0x2ba448182091241 0xebc1ad83ff0f1e 0x289421684610756) (w 0x1fc446288ad0c86 0x4e4334886f0b4e 0x41422487810f12 0x14dc0c281d70f0a)) (q (w 0x75e38487930dd6 0x75a16fc2af13b5 0x10c026875500ea 0x1d65ba800e8087) (w 0xa3c08f810b0a96 0x13412882ad11d2 0x154a021c04303af 0x146c1a6834f0cc2)))) (q (q (q (w 0xec41d583af0ad6 0xd362b8842b085a 0x13843e3831f16a1 0x1f2a1a7c74511de) (w 0x154444f834f14b2 0xa1c33d81b9069a 0x22b42bc869305b6 0x8e400888c50ce2)) (q (w 0x1edc2d385a9052e 0xb0c0be805b001e 0x1f140988151029e 0x1c4408287990e5a) (w 0x144461e42c38486 0x138433887c709fa 0x2b844bc85a7052a 0x1f1a1a6c10500fa))) (q (q (w 0x1f241c884dd063e 0x7bc1b8807306ee 0x39404882c902ee 0x2bc412b800f05c6) (w 0x1f2c1d7834d017a 0x1ac40c287b704b2 0xb0c121875d0e22 0x5de3ae8537030a)) (q (w 0x1f1c0dc831f1089 0x8dc03e84e1043a 0x128c0e484288587 0x7bc3e484dd0f8e) (w 0x79c2bd82c3017a 0x5f400782c50b56 0x4c40a8814f02ca 0x8dc56642c3830a))))) (q (q (q (q (w 0x1c4416181e2869b 0x1c440d4810502ee 0x1d743e78787009a 0x30f20bbc0430d62) (w 0xa5445687c713ca 0x19a402d85a709c2 0x1f3c47887b711c2 0xebc3e542c38de6)) (q (w 0x169c4628903144a 0xb0c3348243069f 0x1f3c47887b711c2 0x12c43e442c38de6) (w 0x22b40f7842d0ab2 0x19a42d38239118a 0xb7447887b711c2 0x2f408287cf0de6))) (q (q (w 0x1f3c37982dd0586 0xd3c3344239830a 0x1f3c47887b711c2 0x61411c82430de6) (w 0x8e63e786f305ba 0x1d740bb81a70e22 0x10e0218787009a 0x13842888c3d0f8d)) (q (w 0x97c3e583af09fa 0x29c2026c6770486 0x23a40f1828f02a2 0x2ac402687b682ef) (w 0x21e21b8c23700fa 0x17fc2d782f7042a 0x1edc16e804d06ef 0x2f441689b4809b)))) (q (q (q (w 0xab447487cf009a 0x10e0eb8042809b 0x1eec0ebc26b1879 0x2b8403e869c8853) (w 0x205c43c44498cd2 0x1b9c4af875b08c2 0x128c3b045519152 0x211609c8b408c43)) (q (w 0x1a7435786b90802 0x21143e149218d76 0x21163f586ff11e2 0x30a4b3c13912cd) (w 0x152c1e5c3f70796 0x29a24bcc07d04d6 0x1e406081ad090e 0x2cd41fd83f300f6))) (q (q (w 0x8ec57089d5050e 0x17fc2d785e11136 0x1184082864d0c86 0x25e41d983f70186) (w 0x245a1d9c4310486 0x18ac1d783f71446 0x90c12c86b90d5e 0x41435986a10d56)) (q (w 0xece1d984310d4a 0x96421885890fd5 0xecc3b481050f86 0xb0602181850582) (w 0x241a1d9c21115c1 0x118c0a08589872a 0x1cd43e08a5b135a 0xffc1fc87a30fae))))))))) (q (q (q (q (q (q (q (q (w 0x241411881c10802 0x6a403b807b00f2 0x1e60c280430862 0x25641ff83f91585) (w 0x61403c8b3d0536 0x1004315878480f3 0x1b920e0c7910f1e 0x1f5c39a89590d26)) (q (w 0xa6c14b86430f46 0xd345708b3d0fe2 0x70403c80bd00fa 0x10c2188185020a) (w 0x154c257876280f3 0x23dc45681ef09f6 0x272c3218645017a 0x1d944548bc508c2))) (q (q (w 0x10c40c2825900f2 0x5bc0b382c90486 0x1e616080430352 0x414200829b0bb1) (w 0x12be3c987690fda 0x11842ecc4010f81 0xb0403c84ae8dcb 0x61402184310486)) (q (w 0x116a03cc2c10ea2 0x1e60218079034e 0xb2438e82b11101 0x6140d4816f02ce) (w 0xb040d38b968583 0x1e43848043030a 0x8c44e980bc8583 0x69c17c869f13c2)))) (q (q (q (w 0x191c37085ff1006 0xa6c23089c50c9a 0x1c14160871b0802 0x61403c871d0e12) (w 0xb1a03cc0430862 0x116c160c16f02ce 0x1e6021807908b7 0x10c03c826508b5)) (q (w 0x100413e407984a2 0x1e32257c6bd0fda 0x1e422d475189be 0x75c3e340798086) (w 0x15e414381bf1103 0x1d1403e8ae10b52 0x22023a2c1050486 0x1d140f787c909ba))) (q (q (w 0x69c0b382c90d62 0x1e4388818502de 0x8e43c3416f8086 0x5ba11cc0790e22) (w 0x10c11c816711fe 0x59c128875c82cf 0x69c358416780f2 0x1e40c280070b0e)) (q (w 0x10c22d816704a2 0xf841a0841a8087 0x18aa03cc54b0a92 0x29dc3634167886e) (w 0x24fc365416f9232 0x10dc40842399232 0x2fec07c86c088b7 0x1d16251854c8b0f))))) (q (q (q (q (w 0x16bc17c82150301 0x2046230864d0bfe 0x2b3a440c21505f1 0x28dc54d49058a5e) (w 0x2df248bc905082e 0x241420a8a9b163a 0x245e02189170086 0x2466334843912c9)) (q (w 0x1ff249fc3f71209 0xdc435847fd89c2 0x1ff42a643718f0e 0x256645c800e8ffb) (w 0x30720ebc1d70f59 0x119c281851111ee 0x23d456989d70bea 0x1eb40eb8295024a))) (q (q (w 0x2f4121818509c2 0x1eb2092c1a70d5a 0xb743d484e10966 0x1c343da84b38dde) (w 0x4942d087830f4e 0x49648b8783017a 0x16ac24b857b14c9 0x79c007817f063e)) (q (w 0xb1445c8131029e 0x1eb447c82cd058e 0x8dc03e84e1119e 0x1c340c281a70d5a) (w 0x1ea425987a7086e 0x1ed438687a70f06 0x21cc0928917017a 0x69c3784125922e)))) (q (q (q (w 0x2cf414185d302b6 0x1e14200829b020a 0x61438787c10eb6 0xa6c03e8b3c8967) (w 0x2012281c7df0d6a 0x134c52a89178702 0x1aec35b84010536 0x158c4998a3692f3)) (q (w 0x1f9404d84d30726 0xa6c3d187d70e6a 0x8dc03e87ff0302 0x138426f850312f2) (w 0x134c4e14503820a 0x1adc200862b12f3 0x13f24c4c6bb0d72 0x19c426983af17ba))) (q (q (w 0xa6c2d387e50fd2 0x8dc03e87ff0302 0x41426f85031312 0x9ac2af44fd85ce) (w 0xb9c26f876309a6 0x90c05e818509fa 0x184630883189313 0xeac1ca8397150d)) (q (w 0xfcc23281bd037e 0x2254321828707e2 0x2b842d487f10af2 0x1d54200807d020a) (w 0x1e243c087910d52 0x90c05e81851312 0x14fc49884609313 0x17f440188671263)))))) (q (q (q (q (q (w 0xa6c49189b58bf2 0x1c1438d869f0802 0x69c17389890e12 0x90c2598043030a) (w 0x1bf24c4c0bd024a 0x17d433482f90536 0xa1c2ef85cb0afa 0x272e08282150436)) (q (w 0xebc1a48a550fd1 0x4e44e9c42b085a 0x1f7c46284d30872 0xa6c2d387e50dfa) (w 0x137c4e58b3d15c2 0x288e12189db89c2 0x1d8c44284d314a9 0x86c1d783490ec2))) (q (q (w 0x10ac21684e109be 0x190c319864d0bc2 0xb640db488588c2 0x21e2532c2f70546) (w 0x118432685af110a 0x1d9c37384390272 0x22161218a231152 0x1d54511c4011231)) (q (w 0x221644287910dd6 0xbe42a08231039d 0x193432385ff1006 0x100414d843908c2) (w 0x1c24382871b0dc2 0x12cc4c481a9110a 0x10c09280bd030a 0x134c3de41cf8486)))) (q (q (q (w 0xa5447a44b389be 0x262611b85ff1562 0x1f92534c4b30179 0x2a1e26f8a7789a6) (w 0x2b62558c4d30d6d 0x196430285b705fe 0x14ec51a84750cae 0x10cc1cb85610a22)) (q (w 0x118440a8431086a 0x2624317864d0d12 0x138426f8ab100fa 0x134c3c646578802) (w 0x134c38b465989be 0xd542654a3589be 0x2b3621c83069587 0x1f8c37c879f0e62))) (q (q (w 0x29dc20084d3159f 0x73e12881ce9617 0xb1445c84d303ed 0x2c7616082e70ac6) (w 0xa6c593c3a31009 0x1e14259840116d3 0x274a5bac7c10eb6 0x10e409c85a7118a)) (q (w 0x29dc3ef87e51216 0x242e3b3871b0dfa 0x41414d84391021 0x274e20087630df2) (w 0x2e5e26f8a3509a6 0x1d824e9c9d30e2d 0x2c0e64b6996d2 0x11ac52a84b90716))))) (q (q (q (q (w 0x1d9456686e6839b 0xa6c0e687210eae 0x2e5c4e9880516d2 0x138426f890b0802) (w 0x7021c5c0bd0746 0x1e340828439039a 0x1bac3aa86590f16 0x137c5ba838b0e12)) (q (w 0xbe20e0c0bd09c2 0xece2ff85af0766 0xfcc2a0831315cd 0x1eec1d9862f0d12) (w 0x56c60481b9037e 0x1bc408284010536 0x1c3c3e0875b0f0a 0x2c740e081a882b7))) (q (q (w 0x73c0218125030a 0xb9c5348562837f 0x7cc26443b38582 0xa341f4848b001e) (w 0x215c593829511d2 0x12cc3dd87bd0746 0x2b0a4e9c4e109be 0x274c0d44a5583e6)) (q (w 0x1f043c284010766 0x10c09280bd030a 0x28d21d9c1bf039e 0x196454386578cae) (w 0x69c16082e70ac6 0x2f2160c0bd030a 0xdb42af49d3950e 0x274e4e98a6985ca)))) (q (q (q (w 0x26641d4836d0a15 0x134c37c84390272 0x138426f8a351616 0xaa41474ac3817a) (w 0x259e21c8966959b 0x18a561c4011585 0x10c45a640638216 0x2b9e2af85630a22)) (q (w 0x6144e98ac314d1 0x73c0df83b30582 0xbe20dfc043024a 0x17d40e7cc090426) (w 0x19a42d487f10af2 0x306435881a70de6 0x6143ae88af020a 0x134c47742c18f0e))) (q (q (w 0x5de15481768767 0xecc53449d384a2 0x1c443db82c11587 0x49405e8043037e) (w 0x102c20785888087 0x5fc2308463028a 0x40407d87f110ce 0x248c60c85f50bfa)) (q (w 0x96448141bf80fa 0x25ec47e85f7176e 0x69c377813905ba 0x1d6445281bf0d5a) (w 0x1ca43d58795030a 0x1ed421b87b30f06 0x2edc23589a08b13 0xb6c50849038a22))))))) (q (q (q (q (q (q (w 0x1ebc48185570aa6 0x1e5427084df0f5a 0x103c1ca87b50f56 0x1a6423084630816) (w 0x10dc03e89890c9a 0xddc34c49a18f6a 0x1ebc1bbc9030aae 0xb7427084df0f5a)) (q (w 0x268435681a70dde 0x6143da84370b12 0x241a2c4c7b30f06 0x5fc29f8145081e) (w 0x15843f888030a22 0x10d4219810101f6 0xb9c2fa85f90862 0x1f449181bf1832))) (q (q (w 0x1e540c286ad0352 0x1e0c3d487290f56 0x295c2af49038e1a 0x8c417c82e50bf2) (w 0x134c42b85270936 0x295e26f87af0746 0x6143ac88a51206 0x1c342c487b30f06)) (q (w 0x49402187a90f4e 0x134c5344903817a 0x2da626f87af163b 0x1e9c38685891206) (w 0x2f409280430f52 0xb1445c81f68087 0x16261fb854c824b 0x240e156810b181d)))) (q (q (q (w 0x2e5e35e84370d5d 0x1c725d5c2dd0129 0xb8c5224af795ee 0x6fe14d81be948b) (w 0x110c3064bc5886e 0x11ac32a4443888e 0x944566444784be 0x1a9c45a86bc8cab)) (q (w 0x174c10c86ab0d66 0xd325e6c4df00fa 0x1f0c5eec2d3020a 0x2fb63b8875b0d5e) (w 0x2fd63bb81b30ef1 0x244a5fcc2b503c1 0x1ad43b0879d0fa2 0xabc1358c3d0a96))) (q (q (w 0x137c2708bf5107e 0x142a489c243017a 0x231421583a90a4a 0x244c0a3883f0b4e) (w 0x2f426f84e117ea 0x1f840d987e69227 0x13845f68913086e 0x2fd605e8bcd09be)) (q (w 0x1fac0a389ad10f5 0x2fb43bd86b90eca 0x306414a854c9817 0x1ddc35381050946) (w 0x27dc41f4c0f8ea6 0x13841e58c0f028e 0x19c416783c8983b 0x91c2d38c19069a))))) (q (q (q (q (w 0x1cdc3b4883f020a 0x2e5c21b87d90efe 0x2fd460583af183a 0x13845f68537179a) (w 0x1dca1e4c0bd09be 0x1f3c3ae86b117ba 0x2f40c283c917bb 0xe4c04d4bf58086)) (q (w 0x2b8411b82b51817 0x1abc2e984b30f76 0x1d6c3dc872b0f2e 0x21f448f4c1d89c2) (w 0x51c32085a70d72 0x1a9c35a86b70ff2 0x257c03e8219020a 0x199248fc4df09c2))) (q (q (w 0x16a41fb877b112a 0x4145708c0f0c82 0x303e3a987770ef2 0x244e05e891f1225) (w 0x13640f08a8d13ad 0x244c21889dd1256 0x215a489c0bd0a42 0x1f8c11b84a31816)) (q (w 0x1ccc3d087d50fba 0x85c15e49dd8d72 0x85e0828247050e 0x277410b80c31209) (w 0x16a443e85791226 0x303c0a3883f0b4e 0x138426f8c1d123e 0x2dc2489c03d017a)))) (q (q (q (w 0xb343e382b50276 0x4141a684e10766 0x614489875d0d62 0x10c01e8bf5017a) (w 0x2bdc1698bca97eb 0x1c1c605c0d90e3a 0x2f40c28bf50e22 0x2abc3dd4bf58086)) (q (w 0x2f427087710f86 0x30c616e88f8985f 0x30ce3bf86e90eee 0x17d415d820f05ed) (w 0x30d62d387f110fa 0x1d5c3b482191169 0x30d44ea817f0ebe 0x30bc61988d9028e))) (q (q (w 0x30e605e84e109be 0x1d7437982dd0585 0x2f44788c390f9e 0x134c15a4c39807a) (w 0x1de461fc3a31877 0xe8c15a4c438eee 0x311e27084b30f76 0x85c37c864111b9)) (q (w 0x21f42bc82d111b6 0x20cc2d385a9186a 0x19060a384df09c2 0x31263b08c3f0ec5) (w 0x137c6218c470c82 0xf461c80bd09c2 0x2f2c06c871c9887 0x1b8438382d10872)))))) (q (q (q (q (q (w 0x69c62187110e1e 0x10c05e818517ea 0x414166834c9797 0x312e3f9897a97eb) (w 0x1a9c3bf840113c1 0x1fb2626c7530efa 0x30d416986bd1246 0x1fe40a387f10bea)) (q (w 0x2b02627c10517da 0x314638d871d0802 0x1a943b488a910f5 0x31346288bed189e) (w 0x2f743884bed807a 0x30625eec03d17da 0x27ac3534bed8536 0x27ae3a987070efa))) (q (q (w 0x2fb63e08bed0d5d 0x1fa40e682430a05 0x138454387df0fca 0xa6c0e7450389be) (w 0x30d416682170a06 0x15e42d3887d028e 0x20cc3f885f50b52 0x20120e7c10517da)) (q (w 0x219c23285038726 0xa6c49185fd146a 0x73c38d869f0802 0x10cc1cb881e839f) (w 0x205416782a3086a 0x190c17b88f508c2 0x8dc1dc87f10bea 0x1c1435287671152)))) (q (q (q (w 0x1d7c39087570eb6 0xb043db41cf839e 0x2f744f581cf0e22 0x2f2c05e81850352) (w 0x1ba2160c043007a 0x702626c77d1446 0x30d446c89db0486 0x56c62681471066)) (q (w 0xb4447941c1817a 0x1bcc3db88e11066 0x4140e088af0ee6 0x30d45c941c1817a) (w 0x51c57d82d113b7 0x1d4c45486e70eb6 0xf405e81c10eba 0x100414d8a668383))) (q (q (w 0x1c3c168843915f7 0x1c6c38887050e0e 0x70601e81c10dc2 0x6145e582c1034e) (w 0x6cc3c742c18086 0x1e2c5e5c78d1727 0x15e427084df042e 0x20cc2d385a910fa)) (q (w 0x1d543c28709028e 0x230c3c74c4d830a 0x196410b878b0f1a 0x21f42bc84e109be) (w 0x20cc3c985a70b52 0x1e144f08709028e 0x1e44200876b017a 0x1d5405e8185189a))))) (q (q (q (q (w 0x1e1c01e86a90ed6 0x1e3a461c0430582 0xfdc3c5878d1482 0x246427084df042e) (w 0x16a42bc85a710fa 0x1d543c2813713aa 0x24643c249e18e12 0x1bac4f087910802)) (q (w 0x230c0d387090eaa 0x61416087870ed6 0xb06021803d017a 0x230e2a6811f1759) (w 0xab427087770946 0x30f4296885693c3 0x137c3bb87790946 0x278405e4c4d89c2))) (q (q (w 0x30ca4f0c0430582 0x128c3dd4c3389c2 0x30d441f4c4f89c2 0x232c1698c4f028e) (w 0x285c5464c5389c2 0x2f3462988c298ab 0x230e05e82ad030a 0x30f4251852d09d9)) (q (w 0x314e35a8ab10a5b 0x12cc3dd824116f1 0x26a45464c5789c2 0x205423083930862) (w 0x315c41f87f10c86 0x314c03e890507ee 0x61427084df1186 0xb0402182ad017a)))) (q (q (q (w 0x30d40bf48c393c2 0xed40a389da98af 0x2f447888d9185e 0x30fe61f86f8985f) (w 0xed262cc2d111b6 0x311c0a38c5913b6 0x2f427084df185e 0x61446181a713b7)) (q (w 0x278416082ad0086 0x31660c28c0a9187 0x31625f7cbef0e29 0x230e05e89e11186) (w 0x8c458c89811829 0x6143e782d3076a 0x1f1a4f0c7b7055a 0x14b627083b30a5a))) (q (q (w 0xb0415680bd13c2 0x1c4402188c30ee6 0x8dc30c48c39186 0x85453a46198802) (w 0x1a9c0d386e910f2 0x118432685af0c32 0x1db43918185086e 0x289a4f0c4010eea)) (q (w 0x316e1838c598862 0x1dfc62ec5bd0ef6 0x137c3bb877913c2 0x1c8c05e818509c2) (w 0x1df420087710eda 0x27864618043007a 0x11841518433103d 0x190c1cb839511ea)))))))) (q (q (q (q (w 0x20fc3f8809b0bea 0x1fb43e186bd0802 0xb3c3d287d90e6e 0x22d43574c5f85a6) (w 0x83c35586b30d7a 0x22fa359c4df046e 0x1e5c3e18ae50802 0x1f0435787b90e56)) (q (w 0x1fc4433884102fe 0xbdc08185f50bfa 0x2f343598c5f10be 0x18cc45689fa8d67) (w 0x1fb41e786fd0bc6 0x17d42fb87a30f82 0x2d6444382f70802 0xcc461a43cf91b2))) (q (q (w 0x23641e7821506d6 0x22fe0c286b3034e 0x904146848b16b9 0xba42af826b0b86) (w 0x1eec3de82a913f7 0x2d7626f84e10966 0x2ac435b89fb0d69 0x1f7c4fd87e4979b)) (q (w 0x317e26f84e1150e 0x1e7c39887d3103d 0x10cc1cb856309a6 0x118440a8431086a) (w 0x23d462f84010546 0xee43f885f50c86 0xed416682cf179a 0x207e05e84df09c2)))) (q (q (q (w 0x100440283931029 0x219c1dc86bb1562 0xbe42fa85fd0fe2 0x2f426f881f052a) (w 0x1fc41c98b04903f 0x2ac441f840109e2 0x8c411b82150d76 0x6140d48b5d103e)) (q (w 0x230c4f088bf0582 0x10c05e84df007a 0x100462c8a30960b 0x137c3e086f10f7a) (w 0x158c21883069463 0x16f420084d311ba 0x1bb437186fd0df2 0x236e16682d111b6))) (q (w 0x2f362f182190575 0xbdc61a85f51082 0x28c40a38c5f91b6 0x28c605e84df09c2) (w 0x8c42598aff09e1 0x15ff 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,623996740100549790025894256672),(12,20771215915279992755492794126762762269),(15,12483739734),(18,330784704215003800642240519691669495693326),(22,127008760782983),(30,1523798),(33,102816015458457),(36,128103306305670),(38,23021427485300558202484880466176743218095753256989),(40,122406174417886809864421391),(41,139103993299061),(45,26296202859679909463449626),(48,96768768655499),(49,100615582834826),(53,71031845175179849388621963),(58,134702724956294),(60,1121530462466408600),(65,1139547611231649980),(74,710652844971044110869247524896),(75,41874475130953941026539643658140573728),(77,26216800788927012968970154280804049089308794167310),(78,101167352037523),(91,11677818966),(93,16912957526),(94,1425454),(97,14564114486),(100,133606435250206),(108,16980582430),(109,139104597401788),(113,26599578080260235488075790),(120,9335174031207529119901),(135,12215058583),(136,1099011912359174291),(145,1121530461325557913),(146,1053945679448522926),(153,2810148456801271348098847036128369129912795167),(154,123615100178952994481725446),(157,16712040649),(166,1825580289944514897476308764278790),(172,127008761110663),(173,614073271366162131622511894560),(174,15704899648),(177,15435776047),(179,309519770017737215563647942678),(183,1116992773347090489),(187,842273747578888345),(207,702614870398582801),(210,9664208929),(217,9187573052624927637678),(219,1819509227992186914),(223,11053721301619726183210795354219865268137601785873),(224,614074481251559251543666991136),(225,10847144912192706764806),(230,73450951463264431512109230),(231,2821381857965575830494592772491699661610278944),(232,1121524411998199942),(235,1121497474298331222),(236,139102986404019),(240,15705358383),(241,102816283861146),(242,128452205509049651562856456),(245,10994736874783114616842),(264,3288653839),(267,6369444173130808762021906334605338),(284,136349642858551),(285,11806208971389213605905),(290,139104530170013),(293,1425515),(294,1378164161762451474),(295,1378164162030886930),(305,4464548965583463874585),(314,16443097184),(318,23021416334928125171812327167345256316764548235281),(319,53332085841953),(320,1139544311153205436),(334,123617129618052973334986786),(346,136905037242576),(352,100067236389017),(353,41875732573482468949118597175949131807),(367,5050921686691285837946682813448214),(375,309521584107519482296655028257),(376,96768768688267),(387,156547503123621811077211596800598703620128),(388,14794739153262386675778),(396,1468229558448218118),(398,936859786657513607),(401,136904700764249),(403,111829918476942290041921591),(408,85765866643483),(410,15704178735),(412,1121493071084306448),(413,14020088509751603503195),(414,15839338672),(415,126456052375695),(419,127008090169480),(422,19647258389713345988182033),(423,390673735083682483186779305448989354336282),(424,1486246156249423882),(431,309521584070535900715809177632),(435,309514329630138465305336471574),(436,8458205549159870315165983231672346),(437,10552240204141474078734),(438,16443203767),(440,338952311890072689249079565120262564479007),(443,12656077817219767346895010148487024830717441057374883811680285),(447,1585388571379564576),(451,139104932823197),(453,2821381857965657002226597263267650052630781984),(464,14228791441),(466,75264303281157988875903062),(470,1040432681274704047),(473,139104127139936),(474,3732416480631746550397719739105311),(475,9002857885867223261337),(476,86441553675605619815735313),(482,1896143544348737592),(484,2810232847160554501939649069505153598295900191),(485,537320986753730234229943689230),(486,616563959642325039357987618848),(487,5111781285531392520620800425197600),(488,212523165492200682788326650029407069528578917757329434),(500,101167352135815),(502,338951813388942585613969875524962543206431),(509,188022327369750),(514,34456821090471478885957638),(518,16980476089),(521,117570471193471488694116358),(526,16644776088),(527,511805285337479959051515661745160391819330),(528,29319845736440270149992480),(532,1121497474298331226),(545,123314123386407213708361757),(547,8966176092741418016918),(548,5801155427461321985286155127750687),(551,185587051221447132548140619073384823474506717842251790),(557,309521583664748077786442694688),(558,1094477526070411414),(564,194620672491619),(569,26218462391824194116772591911749268162369934278673),(574,12550873115),(576,117570471175457090184601610),(578,1121499123834658969),(580,27506309415048039130251290),(582,128106460790951),(590,299613227610234533880162254882),(591,128654538793115),(592,1621353597059530792),(599,2810231486197280904762246968670090077991002144),(601,139104126451759),(602,69293514628534381390676508779802746962),(604,133605830836370),(616,1639370194860736556),(619,4464634531228745654297),(625,213862125977646),(631,1135044010865787056),(638,189339731454007866724775831885711806506977733390893087),(640,69823841845915484492710030),(641,71331087865690260811218976),(642,127558852468871),(650,13872496542212319518776),(651,8458542304514273450104985848602655),(653,1675405039932162132),(654,1675407238955417684),(655,1121523864255791257),(657,1058470170803429515),(659,139103993200816),(662,9335173998770995855407),(666,188591533959582168973266237538345421138101641507242015),(673,1950155949793017888),(680,41209759698730543755411676444498329631),(685,1067467474655035534),(691,1094478076094660755),(692,63169953139549035506647062),(693,14351864145614343323654),(694,15237573608169932406810),(695,14647012050793696149510),(696,1747451633954258978),(697,14942159955973048975366),(698,15089733908562725388294),(699,1842027226129039394),(700,3449143),(701,3481903),(702,3514655),(703,3547451),(704,1445753894462185570),(706,11806461196059701379097),(707,819738700904062999),(708,136904768421977),(709,3481873),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(718,5111617867775685782271660938100768),(719,3416349),(720,139104931725359),(721,102814874550323),(722,1441255788969852960),(726,12655029420256261439520),(727,3547423),(728,31738066351074600693334050),(729,1787984030600593442),(730,1805998429110075426),(731,14499591248083033849922),(732,96768768655505),(733,6457108103609828458526),(734,9335147005214604083374),(736,222108463185966),(737,1062978719843827886),(738,1094503917571219669),(739,2711851),(740,100065759379479),(741,3383607),(742,3547439),(744,3186995),(745,648567827518971919),(746,1010189298781429888547734175761),(747,68725987057728),(748,1116946039942357079),(749,3039543),(750,136905506963643),(752,3547447),(753,3383611),(754,2810171),(756,139104597278899),(758,14020088512500852293692),(759,307039355139028683867243692060),(761,3579060201952221806617),(767,3547457),(768,6368958896100940945218756199923752),(769,124829265630550321422589974),(770,3187015),(771,14647165200672710262850),(772,14020088509750865256508),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318087),(776,1765467133854670854),(777,3318097),(779,32040223946946570214768650),(780,11419330872861255654905323605672234756118539395089),(781,30226244908203468663570448),(783,9335115477815303315601),(784,1121524412534538294),(785,846779546028187787),(787,950360688727310483),(789,284755528881373903497283764246),(790,3514711),(792,34564025155051493782075139429155201046),(793,3383643),(794,2842911),(796,3514715),(799,11677786198),(800,2821383219759292265342725273056970110534942751),(804,127005405601927),(805,37783211917454912755327005),(807,11806208973589243494429),(808,1067482319941329108),(810,102816619372694),(811,23112637534524342613922756106083364027620970061856),(812,139104126238767),(814,3416427),(815,12987070831177367224400),(816,32947139744644018567708706),(818,12618090910408166268950),(819,1896081970556502072),(820,86441553801710807428620317),(821,9335169520462418518216),(822,134156727894237),(823,1135043453391888414),(824,3416435),(825,3449203),(830,133605831123122),(833,1621353595046060072),(834,1135035764528775372),(837,1292583126337929242),(838,8296213655892576140887563882962958),(840,127008761045127),(841,123617277192009961460531234),(842,8194885798074113179568266415456288),(845,188591533959583534422745192472613929654299446359621663),(849,2454411749008239845541545320333334),(857,343045835697060045893327662573448209891359),(866,136904701657289),(882,106394622148047674742071328),(897,100616522227742),(911,9187537021627946107033),(924,103366643761299),(925,139104664256712),(929,12618090910408166268998),(930,136904701575352),(931,544755278406032920444406988938),(932,309521584070535900715876286496),(933,8965964399367460831366),(935,842273747042017419),(936,15703998511),(1015,14832836817),(1016,3383583),(1017,2629919),(1018,1445673074652561430),(1019,1062963873014177935),(1020,10551947470165694996502),(1021,86447346525242053827764246),(1022,1121515066819469342),(1023,19647110820264355939139598),(1024,102816283074587),(1025,3449209),(1026,71334297747781722267123744),(1027,1445722008624889912),(1028,36574286156377732283760672),(1029,837722313356206107),(1030,1094503917638443206),(1031,114362766901263),(1032,1967621539120206901572308702584854),(1033,36574286124865180886564896),(1034,12986944725439260139551),(1035,2892063),(1036,3088695),(1037,284753715345052483775252078606),(1038,106394807241541537069989920),(1039,1551071079980178542407617395994338919372396527775467700255),(1040,32039338462675541940060166),(1041,100615380738099),(1042,309521584070549424160954171448),(1043,1139544312159985847),(1044,1058448728514674830),(1045,1094477526070378553),(1046,828762948495417479),(1047,27808651550416138681237526),(1048,2482463),(1049,86441553801713007995387935),(1050,708131022280062442320593084447),(1051,96719821358681035907727392),(1052,5050921686692429779276381798719520),(1053,828762948696744083),(1054,101167352135703),(1055,10551947470165694996494),(1056,86441775180659589822799886),(1057,136905641001160),(1058,5111766430251917265286124487835679),(1059,2028466291749516060052333485178886),(1060,11437526296992653131814),(1061,136355079839911),(1062,12685074598),(1063,284753715345052498618726211606),(1064,10551974489564368805902),(1065,37781330205425513064038426),(1066,129757875871889),(1067,139103993397456),(1068,1044962122311065775),(1069,9187496418302530863150),(1070,139103993348298),(1071,19647258394216945615552526),(1072,1715924790516842528),(1073,1139513522008596634),(1074,31074416525650194245387629942215991356),(1075,3514721),(1076,2892097),(1077,309514329630138468605683433504),(1078,1896046233139855382),(1079,29319845686869884500394006),(1080,1715907196183052336),(1081,139104932446294),(1082,842259452384133254),(1083,102814874558598),(1084,10551947455322220896270),(1085,2535541388330389455694742132350993),(1086,3416379),(1087,2580767),(1088,11806208971939372072975),(1089,1099011913835569335),(1090,344406965083700834967349347232867208658975),(1091,29319845722916825407553568),(1092,284381915163437006809695999161175380155317029102256160),(1093,2629943),(1094,1445686270402805782),(1095,11806461178467179749408),(1096,2810167),(1097,1292563883072208918),(1098,3449175),(1099,2810143),(1100,26599578080260235488083990),(1101,3383639),(1102,3088727),(1103,96218677297287),(1104,1292563332980850710),(1105,100065961238662),(1106,136351656362041),(1107,1040432131183337622),(1108,136351656386614),(1109,2892119),(1110,3416445),(1111,136351656443961),(1112,14315123807345938333762),(1113,37782916774058281436413978),(1114,20771337617174625256993328191460687903),(1115,1139547611231617208),(1116,103366643826827),(1117,842269349062525062),(1118,1062978718233223343),(1119,343045835697102152779993874071568559497247),(1120,6715317470896962609180),(1121,1121491975532650561),(1122,3416411),(1123,2842967),(1124,34760011924706101771681818),(1125,1135044010932404326),(1126,12765664863547799822362),(1127,136904834859094),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1035891143059628115),(1131,1089997560506671187),(1132,1134992872366907451),(1133,189339731442880635320485706731970269435702917525364768),(1134,8929061886975671803965),(1135,842269348726947979),(1136,85768349671451),(1137,102816149790859),(1138,136355281420464),(1139,103366643867818),(1140,842274297670213779),(1141,102816350814342),(1142,41874373652053834883035719709359464480),(1143,15704899680),(1144,16912711773),(1145,710595718614070529746301829142),(1146,11806208971939372072977),(1147,3383667),(1148,616563959642325039907743432736),(1149,1715907196183052320),(1150,37783211921949166198521888),(1151,12550873242),(1152,37783396497499936803749944),(1153,1121499123834626183),(1154,139104932790425),(1155,2028448957264014187361744988487686),(1156,247607956756593337525648572422),(1157,344406965083643878845541934146982460973088),(1158,13872496542762679066649),(1159,571996609764109550677930729494),(1160,102816283836477),(1161,344407131318337379578908316484553916284959),(1162,8633913992245169733770),(1163,71334113280340985171607584),(1164,240187873930778806523334483997),(1165,111612913737874),(1166,1736913),(1167,2821383219759819813507694890147415061472469007),(1168,41210976598737292929888115818592722960),(1169,96718529974000387191210001),(1170,139103993348266),(1171,1058448728581857422),(1172,849303339624973870246088081440),(1173,139104597401820),(1174,66524279136286),(1175,96218677125259),(1176,7627057597232179598503592690384928),(1177,129757875929289),(1178,139104932790456),(1179,2028463815567242959403672777801746),(1180,139104932823228),(1181,1693481561116835896),(1182,1396207697464320022),(1183,139104932274265),(1184,15503999177),(1185,702630265642000443),(1186,121510599164104),(1187,1117022465396703432),(1188,136905507004600),(1189,34712057819312087065533747433496562257445018525730),(1190,16712007896),(1191,13872496542762007986201),(1192,113643639274792352479641625),(1193,1094477526070509718),(1194,1094477526070542490),(1195,5050894460773731803735194545209366),(1196,846779546229424262),(1197,16926990841650492131713038),(1198,1400655221998616608),(1199,6715398548333900587023),(1200,309517654212968340240143351840),(1201,134156727763133),(1202,1292586425544015904),(1203,29319808829410534100279318),(1204,10551929440923711389721),(1205,11585118260681431556122),(1206,1094498968359362743),(1207,133056142303399),(1208,101167351906451),(1209,27808651491856696322809878),(1210,1099011915513651410),(1211,1292566082363932698),(1212,139103993036893),(1213,11806479192865420607517),(1214,9298280538115193675984),(1215,134156727894228),(1216,136904701509808),(1217,1544788004408262688),(1218,29319698144468883111936022),(1219,123315045737123898500644930),(1220,8782746403266620561577615816794126),(1221,931027631282565655659077173273),(1222,16443203754),(1223,29319698112917294823981078),(1224,10551803340134145040406),(1225,129207784603848),(1226,12765709902292852490266),(1227,1562802403186245664),(1228,29319845736440270149648410),(1229,10588994098295986184221),(1230,1441249191900184608),(1231,1135043453593067613),(1232,2810148456633860193134037408248683272341807121),(1233,34760011924705551143452694),(1234,139104530301116),(1235,1044956623813607624),(1236,9335174018565091754189),(1237,1396214294534086678),(1238,13154908695904689285198517600047065258824632057873),(1239,16926990841650492131721238),(1240,8357145076113027251948350610014240),(1241,1121530463943147736),(1242,794833976715825522382461141024),(1243,26599578134303431016497166),(1244,26599578080272879938953242),(1245,15237406969485557424159),(1246,136905506832567),(1247,1589839395724034140),(1248,1099011915513651378),(1249,139104060145757),(1250,37782510927659966457446429),(1251,10588994101595125514272),(1252,1950088878576943126),(1253,337586029777403456761400835348676026294287),(1254,8486439133692984148102),(1255,1585386372356341792),(1256,1035929081647349934),(1257,102816619405465),(1258,10551929453568162258970),(1259,136905574113496),(1260,307044495029306091031447011394),(1261,2776695977874007774198834136397767456898416671),(1262,1759494220737451522388580685220493791134779137477277114382),(1263,1855536378965262368),(1264,52594213693932177239523359),(1265,20106601840634950078078412002041085958),(1266,1711502556964552764),(1267,12765561280205473407007),(1268,10201538649),(1269,5030498150411666273208942194974752),(1270,1950162546862784544),(1271,37783211994021605724012570),(1272,15703859230),(1273,11437373169657520209951),(1274,299616249518986732073845473305),(1275,1292583676697788442),(1276,65587804796810836253736992),(1277,42041622597266067068031982238478606480),(1278,1292568831210225696),(1279,8670811983992216232071),(1280,1139544860908806301),(1281,12618009843415447429145),(1282,792729753094414482),(1283,101167351095319),(1284,116009685147786),(1285,13318999627365622546498),(1286,36573216146123571549315086),(1287,12617969311018800898073),(1288,269902968788159846498022473772),(1289,269902968788159846498022473789),(1290,13651113095330674655303),(1291,15772434637),(1292,10551929440373620023313),(1293,86748101947868244244430873),(1294,124828527693248773672034402),(1295,1288114707726852118),(1296,284381915453586273115894354248816093917975116148637722),(1297,299610809315886946104511815709),(1298,12765709898993713274909),(1299,16980467932),(1300,35063091961364546388115530),(1301,15839395945),(1302,19647073926779507122053142),(1303,14564352146),(1304,2821381858630189825896965382958406783883018271),(1305,770036487831918451533405421600),(1306,139104126099486),(1307,139103053611165),(1308,138553901154351),(1309,106394622530856391981580320),(1310,57128644878783260614418486),(1311,828762947891437703),(1312,75264598447103409489559705),(1313,98416425255046),(1314,134702725046426),(1315,623997042332009197836531081340),(1316,26125456928427054446523688106842994351275981922310),(1317,1558361479949549659),(1318,1000293335139012680818872492066),(1319,309514329630174497402702397472),(1320,1441249191900151840),(1321,133606435250386),(1322,129758144192651),(1323,5131912663126590809922917982658592),(1324,13651113095329869389874),(1325,32245773806316022298375644657554082278776754135046),(1326,846853145309220565352855535686),(1327,2515266406971510306941989988876316),(1328,1425511),(1329,37783211944482009621430304),(1330,67132504457823135167063773071087501341),(1331,29319845722916825407619104),(1332,139104060137655),(1333,12550750362),(1334,1062978718233125003),(1335,1855518784363036704),(1336,824242854582960266),(1337,1058449279075721355),(1338,4612122915974116933661),(1339,1139547061072363626),(1340,1135035764461666505),(1341,23021416334928125171809851287303687135701028577312),(1342,1094477526137757862),(1343,1044962122311057582),(1344,139104597278925),(1345,12282282134),(1346,136905573728345),(1347,1139547061072363567),(1348,96768768655375),(1349,1058448728716075162),(1350,136903761952921),(1351,16711999704),(1352,16711876809),(1353,11806479192865622130720),(1354,11806479192865622065184),(1355,139104932921527),(1356,139104597278907),(1357,139104932823227),(1358,3579060207452397232153),(1359,842273746773524627),(1360,136905506881719),(1361,136903694917815),(1362,103366643867802),(1363,102816619405466),(1364,139103993200745),(1365,1094503917571096746),(1366,1860098252708995154),(1367,616563959642325039907743424544),(1368,1139541007517171728),(1369,96218408689806),(1370,1445708812606111776),(1371,10551785325185745502233),(1372,1121530462130856089),(1373,1094478076094898330),(1374,136905506832571),(1375,1099011912292032595),(1376,37782510927672060481372190),(1377,1139513522344280160),(1378,710615365946220198338247458848),(1379,136903694917816),(1380,9799082127),(1381,94907170881870340119027738),(1382,100617260572822),(1383,40213893342610292201050490906226647072),(1384,100617059221639),(1385,9187519004480590168217),(1386,16644243545),(1387,16443203738),(1388,103375185313602399407587400),(1389,133605831155925),(1390,121509726724252),(1391,93696068076206599713513494),(1392,10551929453568162258958),(1393,37783211921949165929889821),(1394,123615100291544634567647238),(1395,626468993438280442822187745312),(1396,517249969341432039186687935647780430217282),(1397,14315123796898765725730),(1398,122407096840658888262115334),(1399,792729752825897095),(1400,102816082509963),(1401,136905507004632),(1402,139103993274572),(1403,138544975421470),(1404,1040432681274695830),(1405,299610809352780439751368302624),(1406,6715317452202982998039),(1407,1139460188110463023),(1408,32039522930116279035576326),(1409,14905419607257471377442),(1410,52594213693958017910317087),(1411,29319808829438021958082586),(1412,100067437764751),(1413,344406966300789012231338767720013768613920),(1414,96218677125262),(1415,1058449279075868826),(1416,8670911078028834889870),(1417,13872514559911175979096),(1418,8486322025257252274310),(1419,11806208973588706598929),(1420,941305103041044527),(1421,127008157278374),(1422,139103993028791),(1423,1139544860371943580),(1424,1040432681274515591),(1425,71783342245759839090456752598058008593),(1426,11437499272096421175334),(1427,71331973458028434863620128),(1428,96718677547955175890878481),(1429,1098993769745629280),(1430,136904701657254),(1431,49481848905753),(1432,15975272211238770434074),(1433,254561619508853917268165880032996651958288),(1434,12617969311018801094687),(1435,1179681),(1436,12987070831177165439005),(1437,136905574211810),(1438,26296202859679909463449614),(1439,702614872546091038),(1440,284755528881373903497283764250),(1441,846779546095444138),(1442,824256599484997767),(1443,824256600088977543),(1444,14564352155),(1445,138554170474672),(1446,36574286124867380446691360),(1447,8523143442064859005063),(1448,1094503917571063974),(1449,12550873258),(1450,127008760971335),(1451,14832787602),(1452,138548934877277),(1453,6715317457704702402614),(1454,5131910198733263200177116517449775),(1455,9297978721614351261750),(1456,56825417187140972093505674),(1457,1058470170803527855),(1458,247751485599902394381473410793774451515418),(1459,130305752514731),(1460,1139513522343559215),(1461,96768768532615),(1462,2810148456801271268853154027532434338948046874),(1463,136354877866031),(1464,1139540462124204220),(1465,100616521998366),(1466,5132063702994832951020655477121056),(1467,1053944579198673062),(1468,136905037242544),(1469,139104597409979),(1470,139104932954299),(1471,9298280528216434114662),(1472,15704317982),(1473,139104932921560),(1474,1094503917571219657),(1475,134702523932838),(1476,1053925882802675799),(1477,1089954680358510679),(1478,136355146301543),(1479,76472675504782428916056208),(1480,129208119345182),(1481,75264303281156890773307456),(1482,6936818041062713122950),(1483,1134986277444886544),(1484,9187397371002807853192),(1485,14564303000),(1486,9298276036165035147440),(1487,96768768458791),(1488,3200495887801377119961682754070249649234788384),(1489,136905506881720),(1490,1040432130981437511),(1491,136904768463032),(1492,96217066496134),(1493,5821668106002793356240876059492381),(1494,1121523862913605782),(1495,133603012305062),(1496,1540294300922478614),(1497,1540364119910842390),(1498,1134973634403524694),(1499,1135040155125456982),(1500,129207381229632),(1501,1058449279075877039),(1502,6567734527056520831059),(1503,846779546229465235),(1504,1058473471016042667),(1505,9150404784419448447030),(1506,11419330872861255654853329821421858999441291468817),(1507,103367400738063698075312153),(1508,6789226074074460078218),(1509,75264155486523517282631744),(1510,15237280853300479213583),(1511,102816619511962),(1512,1058448728514478119),(1513,1094478076094898346),(1514,896317493198766215),(1515,1094477526137757831),(1516,102816686727318),(1517,842274297670328455),(1518,623996740063656295279324684320),(1519,792729751819272330),(1520,103367622207080622914215958),(1521,101167351849095),(1522,102816686727334),(1523,41375385734218005871681530531533815836),(1524,1040432681274720431),(1525,15237528568874922598422),(1526,5030394135640157720440648115675158),(1527,62679277158430),(1528,11437499272096421175318),(1529,139100771729562),(1530,467967631384774815498836893713),(1531,1121523315976356014),(1532,1121526065292509231),(1533,100065758928919),(1534,66498447197151379519078544),(1535,102264782405655),(1536,85768014356507),(1537,6862891406993494630427),(1538,15570698385),(1539,1441231052038701103),(1540,11437373169657520111647),(1541,75259211232127380304953374),(1542,11806208974138932191257),(1543,1551071828269005664614953540107598204376361350859430551566),(1544,8560329705971848175787),(1545,103366643630227),(1546,15435825199),(1547,103366643654803),(1548,19647110815760756311769105),(1549,842259452384067718),(1550,344407131237113634447169371830201406980127),(1551,846779546229514387),(1552,8670811985642087702675),(1553,65288783485255803557019783),(1554,1058442681200525451),(1555,15435743279),(1556,1040455770549117094),(1557,15705358422),(1558,8633913992245169700999),(1559,2810232847160595089048124383257668918148595743),(1560,616563959642325039907743203357),(1561,41875732647777005562614635268080525344),(1562,86742825904327641916506138),(1563,68725718564893),(1564,5111783770481551076846795420336159),(1565,1139547610694869200),(1566,136905574113464),(1567,76473745609591288218075164),(1568,11437274089915626496022),(1569,5050780560016425059069667242672159),(1570,15772262570),(1571,1139547604653916207),(1572,76473745388908856545689654),(1573,10588994084000590200861),(1574,9335173999871178260527),(1575,136904834760751),(1576,76171476657679193709215774),(1577,76473745397915506044616720),(1578,1121525514999898265),(1579,160950341171321142648986877966),(1580,16980467805),(1581,2821364152148832136955164506725185345231798304),(1582,1551061356335787274020281405316336063361645658607372746784),(1583,104090618160716188253848139423905196143443507835696539273665962010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfc0a388db1869 0x69c518821506d6 0x61427084df160a 0xf446189e1117e) (w 0x214a45fc043017a 0x30d441f82150432 0x29ba46dc2d3028e 0xee44fd87f1052a)) (q (w 0x2f40c286b10352 0xaa41da49e18ee6 0x27840d386f305a2 0xecc3b987b7030a) (w 0x2f447784e10f8e 0x2c6429349e18086 0x2f447789e10462 0x1dcc3db88db0f9e))) (q (q (w 0x10c05e8185117e 0x11d429d48bf8582 0x316c38c447988f2 0x137c38a87170192) (w 0x1c2c380870f09c2 0x31444f0c71b0802 0x10c01e80bd030a 0x22fc38888bf1186)) (q (w 0x47c0e8854c917f 0xab4147828d07d2 0x2a340f38c44823f 0x128c121854d057a) (w 0xab4270878b023e 0x21f40a384df0f1a 0x6143c283b90b4e 0x643c948c38d52)))) (q (q (q (w 0xe8c251824310ae 0x137c3c5878d023e 0x230c0d386eb09c2 0x1e043928789030a) (w 0x1dac3c382c1017a 0x1e3200cc043117e 0x118426f8431144e 0x21ec3f887930c86)) (q (w 0x1e1c0c286a90772 0x8644b58792823f 0x15fc3c7883f0b7a 0xebc3c5878d0b5e) (w 0x266427084df0c9a 0x69c375843908c2 0x6143c28147023e 0x1e44200876b017a))) (q (q (w 0x1e1c021803d0032 0x6645f8709117e 0x190c61e85111111 0xb6c14a88ad0bea) (w 0xd343ff85a70fe2 0x30740828ae10f86 0x174c3cb81990eb6 0x1abc11b84e10f76)) (q (w 0xe4c38f4043817a 0x153432683f7102a 0x1ef402182ad1312 0x174c3578c4f0f76) (w 0x137c27081990f4e 0x288435e4043817a 0x302414a8c53187a 0x22b42bc85f50c86))))) (q (q (q (q (w 0x169c2d487f1118a 0x1ad4355819913aa 0xbdc1218910823f 0x1fc42bc85f5050e) (w 0x3945b042c18b52 0x2e5c47c45d394e6 0x174c16682e70d7a 0x1adc08f81310e3f)) (q (w 0x1f410d86ad0d6a 0x137c270819912be 0x10dc5d0411f817a 0xf2c4d68b7e907f) (w 0x1fc4321853708c2 0x1faa43dc19902fe 0x26e43328313101a 0x232c3f3854d07ee))) (q (q (w 0x41443d84370fc2 0x6640bf85a9112a 0x153421b89ce9113 0x190c44488cf0f6a) (w 0x22260cc817f0fe2 0x4144ee893f0cc9 0x138444485a101e2 0xa542d4889509be)) (q (w 0x5fc3f885f511ea 0x1d12078c199017a 0xa5407887610186 0x17d405e84e111ea) (w 0xb340cc817f0fe2 0x19941fb895681e3 0x1ae423381b9075e 0xc7c0d98491092e)))) (q (q (q (w 0x29cc2e9814f001e 0x1adc35281050946 0xb3407886ad0d6a 0x10c05e84df09c2) (w 0x47c0bf85a9112a 0x20fc35e40f18332 0x1ab435586a118a6 0xbd411b8235052a)) (q (w 0x1fc42fa80f105ee 0x137c270819902fe 0x3c608f8043017a 0x26c04c8397007d) (w 0x160c17081b5040e 0x2bb42b5883f0be2 0x162c0d681bd07f6 0x16a42d582c1112a))) (q (q (w 0x4c4158810515c2 0x8ec11b8141028a 0x75c0cc88f5052a 0x13840cc88f5052a) (w 0x4c416682c7017a 0x2b8415781d6807f 0xb1c01f85f50fe2 0x13840cc8115059a)) (q (w 0x1ed201fc131017a 0x4142d087ad079a 0x13840cc803f10be 0x153201fc0bd046e) (w 0x6d62518099855e 0x2f427087610186 0x1ad438f86b6837b 0x3c409881bd007e)))))) (q (q (q (q (q (w 0x13840ab8199023e 0xfe02180bd09be 0x1af42a683f71665 0x1ab435a8c530946) (w 0x97c5eb895881e3 0xb345238aa4823f 0x5fc3f885f505ee 0x2f411b819900fa)) (q (w 0x134c4e1842a837b 0x13ca0ebc7db11ae 0xfdc40a83930482 0x6f40eb84a30a9a) (w 0x18ec26f84e108e6 0xbdc16689890c9a 0x1f40bf87f10bea 0x2f415682370332))) (q (q (w 0x233c1b68548837b 0xbdc166811f037a 0x6640bf87f10bea 0xab4474804309c2) (w 0x6f605e807d046e 0x3c40de8131154d 0x137c01f82ad11d2 0x66405e801909c2)) (q (w 0x1e9c082875a807f 0x6643ad8bed037b 0x10044d688a883af 0x81e0cc843708c2) (w 0xb863f684010b39 0x6640bf8817040d 0xffc1fc844e840f 0x11840d684011152)))) (q (q (q (w 0x1fc42bd8643043a 0x1f411b81990b56 0x18643b341ad886e 0x2b843af87210eae) (w 0x4c416481e7035a 0x1f40eb8199040e 0x1d8c4bc8460835b 0x7f410e42079152)) (q (w 0x1f5c39a85ef04f6 0x81c491823b09fa 0x17d432188f505ee 0xac42d587f10af6) (w 0x1f40eb84df02ae 0x66411b81ad05c2 0xa8c0e1821c8477 0x2b9c2e681e70b7e))) (q (q (w 0x134c32682c915da 0x1d8c10381310206 0x1c843ab88a90ece 0x8ec570817f0302) (w 0x13840cc81ad05c2 0x1f411b81d709be 0x70e2698562835b 0x6fc21884370f6a)) (q (w 0x1ca43ac87b30f5e 0x6640d687950f56 0x28ea0d6c1d709be 0x81e1708105086e) (w 0x1d643d98bc50f69 0x81c3ca87ab0e52 0xd3417b85fd10ce 0x8dc0d682cd05ce))))) (q (q (q (q (w 0x158a0d6c1d70332 0x10c45cb82e71562 0x414200829b1022 0x6b435686a50d76) (w 0x19520d6c4df0332 0x9f414a8c1901d6 0x66405e87c10802 0x11841208b22840f)) (q (w 0x1f44c4864d086e 0x12ba11dc199017a 0x664103823b0552 0x1b9425989c2840f) (w 0x9ee53b8a688477 0x9ec20086571039 0x137c10382e70476 0x2f403e89890c9a))) (q (q (w 0x2c744d042078332 0x81c3d387b30f5e 0xfc0d684df0332 0x111c35c4207817a) (w 0x2e5c59983070212 0x1a8435586af0d7a 0x1aec20086b70d6a 0x23a408f86b884f7)) (q (w 0x2b9c2188295060e 0x9ec1738ab10ac6 0x1aac35086bb0802 0x6b410386ad0d5e) (w 0x66405e84e109be 0x4c434d403f807e 0x153446583ed10f6 0x47e0cc8b590796)))) (q (q (q (w 0x1b9c3b4813916c9 0x47c14a8c19020a 0x47e270807d0332 0x246421881c30df1) (w 0x6b61fb80c30796 0x17d437387f110f1 0x66460c88f5020a 0x2fd40d641c380fa)) (q (w 0x10c08f89050186 0x2f403e819909be 0x290435c411f807e 0x10ac35a86b7075e) (w 0xfdc46284e109be 0x4e421c89190b4e 0x1abc352869d0892 0xfc0cc80bd023e))) (q (q (w 0xb7443987b4823f 0x21e43f885f505ee 0x1e9c377823700fa 0x66405e811f0d5a) (w 0x10e42a8411f807e 0x15dc2ea41ad8dce 0x1bf416c809b1232 0xd343d187d70e6a)) (q (w 0x414224829b052e 0x1f411b81990386 0x1bbc21c81be8137 0x1e543d587290f66) (w 0x1a720dfc1990136 0x1ab4103c6bb1446 0x47c0eb81ad037e 0x47e01f8199017a))))))) (q (q (q (q (q (q (w 0x82416e86ed1421 0x14442a9855708ee 0xe542a6854b1196 0x118c1fb83ff07f2) (w 0x1be20dfcb5908c2 0x10e41c986f71876 0x24141fb8461102a 0x2f427084df037e)) (q (w 0x10c0dfc2ad0332 0x1f44c486990c9a 0x1ed2021c199017a 0x11845d583f7120a) (w 0x1e9c377843910f2 0x262432682ad0086 0x10e0cc80bd00fa 0x17d417b82cd0475))) (q (q (w 0xe5c221868d0fe2 0x1b9420088f1102a 0x1cac3cb86f10f82 0x1f411b81990f72) (w 0x316437f41d7817a 0x1be4200861908c2 0x1bb437a86e30dfa 0x25b211dc4df0332)) (q (w 0x1fa43ef87e508d6 0x11841d483af0802 0x8ec09c84390856 0x193431d84e109be) (w 0x2f40cc807d1312 0x1f44c4864d03ae 0x23d20ebc199017a 0xe542fa860b14ca)))) (q (q (q (w 0x118c3f8840f0816 0x1bbc21c887908c2 0x1eac39487a70f66 0x193402181d70f2a) (w 0x2f411b807d1312 0x137c07840438332 0x3c615688e909c2 0x854490882b05f1)) (q (w 0x1abc34e84390332 0x3ac2ff85af10f2 0x100423089670c9a 0x1a7421c80f10d76) (w 0x2f402186ad0d5e 0xfe01f811f0332 0xb8c15784290589 0xe8c53f84ed0982))) (q (q (w 0x138462787bb0f7a 0x184c331404389be 0x154c1b284d10732 0x169c04a88ad05b6) (w 0x155c1b28a1281e3 0x268c202411f8aa6 0x178418c835b050e 0x15d434c86150c1a)) (q (w 0xbfc41741d7823e 0x272211dc2fb05fa 0x47c0eb86990362 0x128c3e841d78476) (w 0x4144ea814103ae 0x232c28880f10c42 0xfdc231854d0a96 0x66423083f907fe))))) (q (q (q (q (w 0x137c2708093055e 0x2f410d807f0102 0x6c423b8a4884f7 0x41414385530476) (w 0x232c310851105b6 0xa540cc854d0a96 0xbfc1d7840484fb 0x2cd408289d5050e)) (q (w 0x9f416cc3f70186 0x226c45682f705f2 0x19142ff85af0bc2 0x66413d864d0c86) (w 0x85403f808109c2 0x211a13dc0bd0436 0x10ac21681b106b6 0x23142bc8131050e))) (q (q (w 0x9f62d385a90582 0xb060cc893f08c1 0x178444d82d91209 0xb0432686430b5e) (w 0x204158819904f6 0xb0605e821b00fe 0x13045468b530a99 0xe8c5fb84ed09aa)) (q (w 0xb6646587e10fce 0xb8621884371536 0x2b843f880f113bd 0x15342a586210a22) (w 0x15e460440f18332 0x2b843ff85a90426 0xb621b2c199020a 0x11841ff80f1120a)))) (q (q (q (w 0x188457087f10c86 0xb041e582af0a9a 0x138426f804305c2 0x10e0498199017a) (w 0x18ba160c88b1811 0x29142a542e19392 0x1eb41d287ae879b 0x2a321d2c4e109be)) (q (w 0x5d40b8854b06f6 0x39415782e3148a 0x10a603880a687db 0x10c1d2c2af0749) (w 0x30c43e14043817a 0x311c37887bb16b2 0x9f2223c0bd09c2 0x19a448c886f07fe))) (q (q (w 0x1bdc3e881390872 0xb7a224c1050332 0x2fdc23586f90872 0x66422380bd09be) (w 0x215c5ac827a85bf 0xe8c5fb84a308e2 0x86c223844905be 0xac40cc84e1042a)) (q (w 0x41405e807f0102 0x137c624827a85bf 0x10e43ad80bd09c2 0xac416f875b0dce) (w 0xb7e0cc844684f7 0xf2c23083ff01e1 0x24c0cc8b5905b2 0x3c605e84df09c2)))))) (q (q (q (q (q (w 0x246216ccc3f0ded 0xa5407882d9127e 0x2f427084df06ca 0x66457087f10c86) (w 0xfc021827b05be 0x1384310809881e3 0x190c23083f7017a 0x1b9c21c88790fe2)) (q (w 0x66413d80f10eb6 0x2f41d2803f0086 0x28cc6044043807e 0x2dd4200829b0f86) (w 0x2660cc80bd0f82 0x268c1d489750fd1 0x18541ad8319105e 0x15ac2ba85111162))) (q (q (w 0x9f44ea814103ae 0x1f7c3f28a5b08c6 0xffc1fc87d70e6a 0x8ec15881990802) (w 0x2922078c105086e 0xb6c3eb87350b5e 0x1184443829b0c9a 0x10dc11d80f11022)) (q (w 0x1fc04081050332 0x66416082f881e3 0x134c173861e83af 0x1f7c3f287ed0477) (w 0x26407881d70536 0x138426f82150436 0x252c42f427b817a 0xebc213427d8332)))) (q (q (q (w 0x19ec306851b06b6 0x118c08f827d0d26 0x22b44628105086e 0x2b843f886430b4e) (w 0xffc14b829b0332 0x2a1c30f427d87f2 0xa5e27087df05ce 0x1fb421b827d08c1)) (q (w 0x1f5c39a87c1052e 0x190c26f83650536 0xfec0cc8ae10fe2 0x9ec57085a9112a) (w 0x9ee0cc80bd020a 0x16bc0db8aed02f9 0x221c151864d05b6 0x66421b881108c2))) (q (q (w 0x1442ff8694852f 0x221c07e864d05b6 0x1da421b829708c2 0x8543b087630476) (w 0x1d7c0cc84e109be 0x2043ad87570e42 0x293417c42c1817a 0x15ac2b98aeb110e)) (q (w 0x6040a281410206 0x19342ff85af02fe 0xb660cc843708c2 0x137c3b0823b0ec5) (w 0xb0416c876909c2 0x1d5c3ad88a90ece 0x2f413d875f0e42 0x22c213dc043007e))))) (q (q (q (q (w 0x1204205899506b6 0xa14230832902f6 0x172c319886708c6 0x1ed42fa85fd086e) (w 0x85410d8a5705f2 0x1ca43d587950332 0xb7e3d382c180fe 0x1ffc2d4821310d9)) (q (w 0x92224c1990302 0xb241638bb703ce 0x5fc2318131023e 0x17f43f888ad10ce) (w 0x66417c85f50bee 0x1ed426f87ab0f2a 0x2baa012c40b081e 0x9208fc7290f56))) (q (q (w 0x306c47f402585c6 0x39c094812b0082 0x13c424086510096 0x94118811f180a) (w 0x1d64394879507ee 0x137c3d784e10f5a 0x1e9c3da84370746 0x47c17c402581d6)) (q (w 0x19340a285ff0902 0x94562846102fe 0x295c3da84370892 0x1e9c39487950332) (w 0x1ecc452875905be 0xfc05e801904f6 0xe2c3f640258086 0x75c07882430536)))) (q (q (q (w 0x137c10a821b1396 0x12e0cc80bd09c2 0x242c48c827d0fd9 0x1e8c3eb87350dfa) (w 0x137c02583650536 0x66405e815b09c2 0x23b4442838a8097 0x2f40ad804b0ece)) (q (w 0x312c3da404b8332 0x6641608a5710f2 0x1d643d988a50dde 0x10c012804b0f4e) (w 0x3a012c03f017a 0x3a021c08717c6 0x16245b6404b97ae 0x66409885351196))) (q (q (w 0x20e414740f1855a 0x2794465411f84be 0xfdc456854d0a96 0xb3417b88870bee) (w 0x13840cc8215154a 0x25443c427b96b2 0x211213ec19917ce 0xb3413e88cb0b12)) (q (w 0x3c408f827b154a 0x1384156819916b2 0x1954090890481e3 0x54c02c83a3014e) (w 0xab447480430032 0x10c1288bf28087 0x2f41d2844701e2 0xfc01284850332)))))))) (q (q (q (q (q (q (q (w 0x53c154804a8087 0x12e12f81e302a2 0x1cbc3ce8401060d 0x3a078c7df0fba) (w 0x3c6078811f9642 0x3c421b811f0fc1 0x22c0e58b4e81e3 0x274208fc0410216)) (q (w 0x25bc5f2412184a2 0xe8c55584cd0722 0x1f94043806500ce 0x23a453d81530fbe) (w 0x24005815282a3 0x664154815083c7 0x54605e84df09c2 0x1eb43d782dd06ed))) (q (q (w 0x1e9c3d986ef0f6a 0x274c0cc8b5902a2 0x138401f80250086 0x22e20a8c0bd09be) (w 0x9ee0a9825105ca 0x9f612e81091599 0x944e9815104f6 0x9ee474800e82a3)) (q (w 0xfc13d811f0241 0x29ec3f24121804a 0x7cc5e742c18f5e 0x274c0cc81210582) (w 0x54401f80250086 0x9415480bd09be 0x7ce13481268243 0xb06020810b07d2)))) (q (q (q (w 0x2b3a16fc25f17e5 0xdde3f287bd0802 0xddc52a8b0b0965 0x137c5b4827b05be) (w 0x66405e82c109c2 0x54409082a913a6 0x9401f80190086 0xfe14d8b3c804b)) (q (w 0xfa4148802703e5 0x6641e440438216 0x2400581548243 0xdbc1a98bf882a3) (w 0x2a344dc83130722 0x39409583f70186 0x2f409880770746 0x30d43ba860683e7))) (q (q (w 0x5e41cc82cd0c3a 0x1c417d83c7064a 0x2cd440a843106b2 0x30c1e58a8d1372) (w 0x190c072812b07ee 0x5fc2d487f1112a 0x640a888a303e6 0x48404981310332)) (q (w 0xabc05e8025007a 0x1042148b9883e7 0x10c44fc427b801e 0x5c40b9812b059a) (w 0x9ec004806f0226 0x152a160c0e50332 0x2e6454680451086 0x2aa1acc07105bf))))) (q (q (q (q (w 0x9ec160806f0462 0x25f40f0427b9592 0xb7c0388c4502e6 0x39413d800d03ea) (w 0x48415780bd0746 0x7cc012803d0032 0xabc1ac81708243 0x11544d441f381ca)) (q (w 0xe8c157890505be 0x640cc891303eb 0x5e2090c121004a 0x12a42a6427b84e6) (w 0x5ca160ca8d0622 0x11c097435981ca 0x2a34160830d01ce 0x26021bbc2ad06df))) (q (q (w 0x34441d438b8482 0xe6c1c589cc874b 0x246c0a883770616 0xab41d2815500be) (w 0x25f413d8c3c86ef 0x39416f89cd188a 0xddc1d180a7008a 0x246c032805900be)) (q (w 0x640a883a502aa 0x16609082ad004a 0xb041b780e71845 0x13c202fc2ad151a) (w 0xdf41ac40e78482 0x17c1cd80e706f2 0x9ee15682de80bf 0xad44e8826703e5)))) (q (q (q (w 0xe74038835906f2 0x6402c805f04f6 0x241202cc121055a 0xba45c7405f951a) (w 0x7d402f845501ca 0x30e202cc01900b2 0x1904061405f8332 0x4860cc8c4d120a)) (q (w 0xa5432081c30d49 0x307448f8121181e 0x2f462184e109be 0x16402f803d0332) (w 0x664619405f804a 0x66405e8c2f16b2 0x2c5c3784121855a 0x22b42fa8643037e))) (q (q (w 0x1f41b585a70fe2 0x137c6268c53046e 0xab40cc80bd09c2 0x2f44ed8c4c837f) (w 0x48415681bf0332 0x9401e805900be 0x100414d881080b3 0x1dc43be8105086e)) (q (w 0x17e0cc87530efe 0xa6c090c8db0fd9 0x2f40eb80998132 0x22d43ad41bf8332) (w 0x6fc3af87570ed2 0x2f426f821b0432 0xa6c16987ec837f 0x664082836510be)))))) (q (q (q (q (q (w 0x1da446d875a8387 0x6fc0e141f38332 0xd920dfc0bd03e6 0x6fc10a82130132) (w 0x66405e805f03e6 0xf40cc80bd17ba 0x1de42698b2680bf 0x1df4200829b09be)) (q (w 0x2660cc89eb0ea6 0xa6c543861f0fbd 0x22041b241bf89c2 0x30d42fa82cd037e) (w 0x51c0cc88330fe2 0x16f462d8764837f 0x1d5c45487610ec6 0x137c5ba81bf0e42))) (q (q (w 0xf404c81cf09c2 0x17e0cc80bd00be 0x56c0d6809b040d 0xf40cc80bd0382) (w 0xb6c4f1405f80be 0xa5c44382f901fa 0x20403f82150bfe 0x100423082d90c9a)) (q (w 0x1dfc3b8877d086e 0x664391876d0eea 0x66409087c08133 0x3840848bbc8137) (w 0x3c1f881310486 0x178c44d8853056e 0x18c42fa821906aa 0xb4c54a811f10be)))) (q (q (q (w 0x6643e187bb0f7a 0xe62090c4df09c2 0x118430e8325086a 0x190c16785b307e6) (w 0x1fc461a82a3112a 0x1cdc3ec86a30b52 0x51c46d87f9131e 0x100404981990242)) (q (w 0x8640bd88528243 0xcac5898a5c82b7 0x2b943128987064a 0x219c40a815b02fe) (w 0x11043f8889b1006 0x221c2fa85f90bfa 0x1e5c3e182d3152a 0x10040cc87b90e56))) (q (q (w 0x1bc0bc415b8206 0x11420c80f107c2 0x4ac166825504a6 0x3941da828f024e) (w 0x3ac0ad81990552 0x13840cc83cf0242 0x11604d83a309be 0xbb430084f7056d)) (q (w 0x11e42a0853b07e2 0x16a443e8803112a 0x10040cc81810b4e 0x4860cc8c5681e3) (w 0xb4c090841315d5 0x1ee439587970f86 0xbb4333415b842a 0x51c42081210b52))))) (q (q (q (q (w 0x126c078810302b6 0x8d410a820f180a 0x100402282310466 0x2f404c86b30136) (w 0x3172022c2790332 0x1df43bb87790802 0x266391876d0ee2 0x207c04dc2e90c3d)) (q (w 0x1f7c54387c10332 0x51c62f80bd09c2 0x137c27081990f82 0x207c5ae40f1817a) (w 0x1eea0adc199017a 0x26e27084b30136 0x8720bcc9b505f1 0x1440f488411062))) (q (q (w 0x15c40db81b90ad6 0x5e414a82a30522 0x1460cc82cd059e 0xbdc0908bcd0be9) (w 0x10d430d417b8332 0xfcc23083c7064a 0x190c23c83fb07e2 0x16a43f88803112a)) (q (w 0x51c20087f9131e 0x118421881d8835b 0x86415e85eb10ce 0xbfc02841b78486) (w 0x10d4410842f08f2 0xaf423081af03d2 0x21f446288030c86 0x21042d385a90fe2)))) (q (q (q (w 0x3f41478243036e 0xa540d680eb0206 0x51c0bd82cd02f2 0x6640ad80930136) (w 0x28c420080bd09be 0x64022809901e2 0x17c05e84e109be 0x664012803d00b2)) (q (w 0x1aec30f86fc80a3 0x26e2708a870fbe 0x190c04d84011261 0xb3416882ed1006) (w 0x210409085a90fe2 0x8dc10a8aff028e 0x137c022809900a2 0x66405e801909c2))) (q (q (w 0x9402c805f007a 0x135415782de804b 0x1461d182b5008b 0xa5402cc2751879) (w 0x1bcc02886b11832 0x17e05e87cf05ba 0x14b448285450abd 0x23bc3e3805f0766)) (q (w 0x1f3416680bd09c2 0x1ea400c875d020a 0x1643e3405f804a 0x1f44c4405989c2) (w 0x9415680588133 0x943e6805f017a 0x23bc02887c680b3 0x694379805189c2))))))) (q (q (q (q (q (q (w 0x2f400c80590316 0xad202cc0250f9a 0x1f1c16183a30766 0xd3435884e100a2) (w 0x1f3400c8105017a 0x943d4875d00b2 0xdc441e834c80bf 0x14405e409b8d62)) (q (w 0x3ac1a7817c81e3 0x1f3c478804d051e 0x238437987b7055a 0x6404d80f10a5a) (w 0xab402c87a9017a 0x13602f80250f9a 0xb8c13a8259076d 0x69407887cc80b3))) (q (q (w 0x13400c818b0de6 0x8544ae404d804a 0xfe082803f0506 0x1fc405685f514a1) (w 0x3c4ea808b0082 0x90c1638131029e 0x1ac44778a73007e 0xb8c05e81051832)) (q (w 0x17e13a855e807f 0xfc00383b305ca 0x41460c86b10746 0x2f400c875d115e) (w 0x5da003c537004a 0x1f2c2898a590486 0x19dc3db87cf0096 0x2f456187a90132)))) (q (q (q (w 0x12e52a800e807f 0x1f3c47480430766 0x301c47a82dd052a 0x1bcc43c87f10bea) (w 0x1ac403e88ef007e 0x1c3db80bd0032 0xfe01287a9009a 0x29cc007825d183d)) (q (w 0x23bc3e3811f05c6 0x17da021c0bd09c2 0x23f417a851306d2 0x4cc16e8865052a) (w 0x1edc04b87cf11e2 0x10c56188e10de6 0x1ea40268007007e 0x176c52c4007804a))) (q (q (w 0x1f2c12185130506 0x39413a805904ee 0xf041fb83ea807f 0x21540e6890f0622) (w 0x1c40b584c3098a 0x10418f80a70722 0x9940a7800f0116 0x29cc01f88ff16a6)) (q (w 0x1f3c3db875d0f52 0xe8c07282750476 0x13843e382e311de 0x62c37981a5017a) (w 0x22bc3d4875d020a 0x1c02685370032 0x10c0d2403f804a 0x94003818b0de6))))) (q (q (q (q (w 0x16f43e54007807e 0x138447782170f8e 0xfe3b987b7028e 0x21f42bc88db0f9e) (w 0x2f44ea85a70b52 0x1c3b987b7028e 0x10e01287a90eba 0x85410d888d05e5)) (q (w 0x14445788f30306 0x51c05e801905a6 0x136012875d0f6e 0x13841d9861f0f8d) (w 0x69402680518f9e 0x2f43ae81050086 0x9400387730f52 0x25e46d87b680b3))) (q (q (w 0x25c3e783b300bd 0x1c3b980bd00bf 0x42425c4099804a 0x19cc52c409b851e) (w 0xae43e585e70a26 0x39413b824304aa 0x1f343db82a904ea 0x51c3d482d301e2)) (q (w 0x2640d280510f6e 0x1dcc05e801900b2 0xfa028c025000e 0x17a01fc87d0af2) (w 0x2f402886f30316 0x14601280070ee6 0x13402cc2e90f9d 0x1c3b98043034a)))) (q (q (q (w 0x1ea43ae810500a2 0xfc2d44043804a 0xbac0c586690b4e 0x2f43ae80430de6) (w 0x943db80070f52 0x25c02c403f80a2 0x940038773017a 0x17941fa404380a2)) (q (w 0x1f2c0f383af0576 0xc4c247809b099a 0x3c1aa80870722 0x213414780eb0212) (w 0xe8c08f82a904ce 0x2f427088ef0f8e 0x13616687b70f52 0x14401f8043034a))) (q (q (w 0x1c3b987b7028e 0xee43584043804a 0x51c05e804d186a 0x1bcc0c582cd0f6e) (w 0x1dcc028803f0086 0x1c3c003c025000e 0x2b041fb894c804b 0x1c54251871d166e)) (q (w 0xfe00380bd09c2 0x1354157898d0245 0xe8c5fb82b50982 0x137c38a8717007e) (w 0xfe00380bd09c2 0xc4c33f8aad0721 0xebc28988250a7e 0x1c5c1d180c90e32)))))) (q (q (q (q (q (w 0x100427084df0e2a 0x15bc2cd814a8087 0x10c60b8ac8809b 0xa6c0d281a10dc2) (w 0x1c1401f871b18a2 0x10dc00380bd0e1a 0x1c1c003871d004a 0x138438a4025800e)) (q (w 0x1c52028c0c90087 0x1b842708a350c3e 0x5e402cc1a1034a 0x36438d84010536) (w 0x1304336405f8e1a 0x2f204bc55f0ac2 0x1c382800700be 0x29cc0074025804a))) (q (q (w 0xfdc53a86e11206 0x1c7415688e90ffa 0x9f4007405f93e2 0x6942708715023e) (w 0x1c6c200871d1582 0x1b844f88a730e1a 0x1c7438d840114ea 0x29a202fc05f0e1a)) (q (w 0x2f402f8099946a 0x1c0128707000e 0xabc5468ac6804b 0x13c425484d50622) (w 0x2e8a02fc3a3180a 0xfc38640f1855e 0x19bc177403f800e 0x13c424d8719099e)))) (q (q (q (w 0x31441d18c050192 0x1a7c11884e10e2a 0x3f638d871d046e 0x27c43868103807e) (w 0x2dc2090c007017a 0x48429384d3074e 0x8c4383869f13e2 0x1c05e8025046e)) (q (w 0x48e21b87e08243 0x4ce14d84010a81 0x1c34118805f01f9 0x944f882370d3e) (w 0x1c1a012c007017a 0x2f409080250132 0x14438c4025800e 0x17e4401853f0cde))) (q (q (w 0x1c6c14d840105e6 0xb3405e89f1007e 0xfe003870d0e0a 0x1c1c01f810313e1) (w 0x9400380bd0e1a 0x14646086fc807f 0x1c1a02fc40114cd 0xfc012800705ca)) (q (w 0x2661718024807f 0x1b8453a836d1509 0xfc156871d0132 0x7441464099800e) (w 0x26411884ef04a2 0x26601f82ad1206 0x1c7453a82e30dc1 0x3f6386871b0802))))) (q (q (q (q (w 0x6844e2829514f5 0x1c6c200871d0dc2 0x3f411b869f05c6 0x1c05e80990e1a) (w 0x94172803f004a 0x13b2012c0070e0e 0x128c0d283a3008a 0x137c38a87171816)) (q (w 0x135415a403f89c2 0x91c1d784fe808b 0x302c01f8b3e8133 0x9400c8007017a) (w 0x2e40a48b00807f 0x10ac213865f0042 0x18cc43387430cca 0xebc34786971136))) (q (q (w 0x10dc06487190bda 0x137c38787150e2e 0xb4c200870109c2 0x2f401f871d0e36) (w 0x94158803d000e 0x36402c89e08043 0xac401e8007017a 0x1ef201fc021004a)) (q (w 0x1b8202cc7e7086e 0x3644f081a105d2 0xac401e8007017a 0x1c44010803f004a) (w 0x2643c74007800e 0x1cf2010c46708d6 0x96003878b09c2 0x29fa01fc00702b9)))) (q (q (q (w 0x96433e4099894a 0x3260dc8b548173 0x119c26a8a8d12ad 0x128c5fb83a309da) (w 0x1d5439e83af0436 0x3f65c987850f06 0x144c3c9865916f5 0x194c23484f90a22)) (q (w 0x92412385730ed6 0x1784338821b050e 0xebc332862f0c52 0x12b423d87810e4a) (w 0x44a081c7850f06 0x994097812b0082 0x171433e80e904b6 0x11ac50b80990622))) (q (q (w 0x1e4420081030f1e 0x1d543c1810501fa 0x1f4354807f0102 0x2b4a040c73d0e12) (w 0x16bc0c140e998aa 0x840a3867701fb 0xfb43754021820a 0x2b840c1818d0262)) (q (w 0x1c243c181050f0e 0x13e419183f08207 0x169c2d48671112a 0x119c010876b0206) (w 0x4143c283af01d2 0x1c2404087550f06 0x1c3c38025007e 0x9401f8b930032))))))))) (q (q (q (q (q (q (q (q (w 0x90c52c4021800e 0xb8c47f851304ee 0x8ec3c98a4501ca 0x4c40a386eb0ed6) (w 0x2b840c1818d166e 0x18bc31485af0ce2 0x1d5408287850cca 0x9401f87090102)) (q (w 0x843c884010032 0x3a600387870f06 0xc4c306829d121d 0xd6c19282d50756) (w 0x279c28b842b07e6 0x231444a864308be 0x16a43f8843710fa 0x16f40c187930b4e))) (q (q (w 0x1c943c482b1028e 0x100408287850f02 0xc42081c46b0f06 0x11ac50b80990172) (w 0x3a43c781030ed6 0xfc04080210f22 0x1c243aa87870032 0x1baa00cc025000e)) (q (w 0x24740224021831a 0x1534022c415151a 0x6401f82ad0946 0x23a42e14081804a) (w 0x19642638355001e 0x13fa04ccb210e7a 0x22543398665140e 0x316421540b9875e)))) (q (q (q (w 0xebc384876b028e 0x3a63c2878f0f06 0x196407488e90095 0x26423380b90c6e) (w 0x1e0c200873d1642 0xaa43c2878f0f22 0x51c26789ee8097 0x2a9a04cc76b0b86)) (q (w 0x18da074c8e910ea 0x51c233842b0172 0x1c24074876b0132 0x47c3c28783075e) (w 0x63459b86eb0552 0x1e4c2898437060e 0x1e04392878f0096 0x1c243c284ad08f6))) (q (q (w 0x9401f87830802 0x1e1c04087910032 0x95404d4007800e 0xfc00382a908d6) (w 0x1a72003c019004a 0x142200cc18d032e 0x1a7a012c26704e6 0x264200cc019033e)) (q (w 0x624379403f831a 0x2060c689188097 0x26616388b902a5 0x1b2a04dc0790ac1) (w 0x1b0205cc1990326 0x24ca074c1990346 0x1e345138a37073e 0x138426f86590f16))))) (q (q (q (q (w 0x3d420189670dd6 0x1c2436587830172 0x40e10680070f0a 0x296208fc2ab1269) (w 0x10443f641218a22 0x100c3da41498dbe 0x100c36b414b8dbe 0x1ecc5db855682b7)) (q (w 0x25944b441778f6a 0x1e1405d8147086e 0x2e43b586cb0f26 0x83400381030e12) (w 0x2ec20187828177 0x2ee10680070d96 0x1bac2d78a1f154d 0x3d423089670c9a))) (q (q (w 0x175c3c287830806 0x1c2405c86cb0f26 0x2ec10680070206 0x40e298841a8177) (w 0x1fe20bcc07d1035 0xa44a9417b912e 0x1dfc0a387c28313 0x1abc0a386a6833f)) (q (w 0x1f60c0817d00fa 0x6b637481390ee1 0x1bc20d7c10912e1 0x1dba0dbc9910ff2) (w 0x1bba0dfc6c90806 0x106a0e0c6bf0806 0xb8c60b41c3894e 0x73e13c8586839b)))) (q (q (q (w 0x2efa0e8c2ab1759 0x11dc50841d9819a 0x7ce23b866083d3 0x107a0fac1951831) (w 0x6344b3420788f2 0x85e0d089c4831b 0xbec3d087430f29 0x4f609e8b068433)) (q (w 0x12d210ec91d1455 0x264211dc8c50ce2 0xfec3ca427b81ea 0xa5e12e800e84fb) (w 0xa763b784010ee5 0x1f82066c0cd0219 0x1c5a151c7e709ba 0x13743ee42b796e6))) (q (q (w 0x2e7447242c18fc6 0x1ac402587108587 0x10043da40198032 0x13743bb404b8f9e) (w 0x137437c42d98ef2 0x13743de42db8dee 0x4dc15c42df8f76 0x1df216bc2d7026f)) (q (w 0x10e43e042ed853a 0xc8e0658b9485df 0x199a042c0851849 0x1c221a6c5a908fe) (w 0x2a21a7c0b901d2 0x98a054c0ad02da 0x21843044359886e 0x10e43154365886e)))))) (q (q (q (q (q (w 0xa5e14b82c686d3 0xb2a010c0210e11 0x1b821b7c1ef04ba 0x8601081a10332) (w 0xdc63c581990e29 0x98a1bbc57f1595 0x13743c6437985a2 0xe660f080bc86fb)) (q (w 0x3a1bec37d0f15 0x6ac0ba439d86de 0xe6c3358310874b 0x13843ee43a7861e) (w 0x35606a86268767 0x1c521dbc26b0bd1 0x6ac5fe43b99702 0xf2e2a1864c8793))) (q (q (w 0x17ac17a88230571 0x71461643cf8bfa 0x7de0fb8b5287db 0x1722205c8fb0aa9) (w 0xf9c28641cf839e 0x7b458a440f87b6 0x8e611c8754883f 0x18d4214c1470855)) (q (w 0xb4c13144478ff2 0x1f240cc878c8893 0x1c3c0cc8784889f 0x117e227871688ab) (w 0x11a6387818b0de1 0x1bac36581870e11 0x11ce0c886be830f 0x120660680f30fe9)))) (q (q (q (w 0x115e185830d08ad 0x145a22ac4550f6d 0x123e2d3848590fa 0x1c42239c18b08e5) (w 0x843c386f30316 0x12be449817c8043 0x2b7219ec4d30679 0x27f44c844b38616)) (q (w 0x300415c44b585a2 0x1d6c14d880489a3 0x14360b782f889fb 0x11cc360819b0dc1) (w 0xafc2844187830e 0x11ce311874a857f 0x2bba28bc259058d 0x19460d451b8392))) (q (q (w 0x11ca296cbd31576 0x2d0a239c6231836 0xbe417a8231059a 0x1f340cc871a8a6b) (w 0x1d740cc87048a87 0x2aec0328bd28a8b 0x1dc0dc82288aa3 0xbe40c082850462)) (q (w 0x8a62ff85af0bc2 0x15be1288b53051d 0x73e5fd81cf0e09 0x38a2b9c03317a9) (w 0x225c1fa40e3831e 0x89c19f822a8af7 0x5f43fc8c02867f 0x161e4f6864c8b07))))) (q (q (q (q (w 0x15da2c4c06f02e5 0x2e1c2a5458b8542 0x6643c7459b8556 0xaac5c38c3c8b3b) (w 0x24006810c8b43 0xf1c06089068b57 0xf5405989068183 0x16fe55a88f48b7b)) (q (w 0x3b408b80b302f9 0x4a43f780a68167 0x4ca053c16b02d2 0x1f8a076c8030936) (w 0x20543c7413389be 0x5a60be87f10c86 0x20a20b5c437084d 0x19943c245c3838a))) (q (q (w 0x173644f8ba88b93 0xa3c12e80cb0595 0x22744a745d384ba 0x109a2eacbe10a26) (w 0xfca213c629118a 0x144455f45d79156 0x17960e384988bb7 0xfd205dc0bb0f0d)) (q (w 0x15e444a82870192 0xea41d78b2a8193 0x17b61d7842e8bd3 0x17c6297840d0a95) (w 0xf2304c0d90e35 0x7fc15d46139536 0x5bc11c41ff8412 0x8e625484f28413)))) (q (q (q (w 0x23fa30ac52f13ad 0x2314466461983c6 0x169c16082df1856 0x61c09880770302) (w 0xb1c11680d9039e 0x103c30c81d3024a 0x134c2738b1f08da 0x2a6c5be8431146e)) (q (w 0x9944828b830952 0x14bc2a582ab04da 0x139c5bb8398824b 0xaac0e9812509a6) (w 0x103e5c1852f0a96 0x152c155833f0731 0x2409281f90a5e 0x17c426984e7081e))) (q (q (w 0x1f22092c6151706 0x1dc2207c7c709ba 0x2dc20dbc1b70b06 0x644516458389a6) (w 0x2d4c2a545f181e6 0x12060c884808c2b 0x2b6229ac1ef0a69 0x102450746198756)) (q (w 0xd442e381ea8c37 0x10bc0fe805706ba 0x18e415e82b90852 0x13fc33b86750afe) (w 0x6444b44057828e 0x16bc17a880103d7 0x258a0fec1910bfe 0x4e455b435184e6))))))) (q (q (q (q (q (q (w 0x229443881768b8f 0x11bc0e3848b0a92 0xd24459461d8f06 0x187426484cd099e) (w 0xb2c3da8131087e 0x2d4c4c6826705ca 0x10fe11881ef059a 0x1c3230ec18b0e19)) (q (w 0xbdc2fa87f110f2 0x10fc11780770c3a 0x1e0c11881ef059a 0x18761d184f0887f) (w 0x11341978249126d 0x14f427d84f90896 0x2edc21f81770e92 0x1ecc3ca87ab0f62))) (q (q (w 0x22b42fa88f70f6a 0xbcc2fc88030bee 0x2b8a0bbc231059a 0x30dc3da432f986e) (w 0x6ec01d81e4887f 0x82c0f981e9093a 0x10fc2ac815f00da 0x11ac3d6832f0a32)) (q (w 0x6742cf88ad02ee 0x1bbc3da85f70bf6 0xb3417182e505e6 0x7bc54582c50262) (w 0x119c3ca8729095a 0x8fc35687830462 0x118c3d4403b8f66 0x2b2036c4f30726)))) (q (q (q (w 0x304a044c0890082 0x1ea2056c00f10ee 0x11820bbc78304fe 0x1fd417c419d886e) (w 0x7960f78c2a8377 0x2e52105c23f16d5 0x7c171820b10ee 0x10dc5db8b4c8417)) (q (w 0x1e9c51787b50a16 0xabc05385610f66 0xa5447f827104ca 0x104094812707ee) (w 0x39410580ad0016 0x69c3d481770c46 0x106003801f05c6 0x8f2053c21b0509))) (q (q (w 0x16cc2e7820b8426 0xbd4142820103aa 0x2e643c188a505f2 0x5d40b8837b013e) (w 0x1fc407085790bea 0x60443b81130b52 0x1ca43d580eb0052 0x69c3ac809302ee)) (q (w 0x1dc00f82e30e1a 0x82c42441d58082 0x17442e78513049e 0x77c2b885b30bde) (w 0x6042a0820101f6 0x178440182f905ea 0x193432385ff0b5e 0x1ecc3c18461169a))))) (q (q (q (q (w 0x49c5cc83f7052a 0x10c41bd809f0252 0x1ca43d5817502e2 0xac43ac809302ee) (w 0x1c343d481a702ae 0x10403b801f05c6 0x22c43b409383aa 0x2b2204fc041003e)) (q (w 0x10404f809301c2 0x24e1368ba68083 0x27e11882370671 0x672070c0410d9d) (w 0x34c1df40fb937e 0xb1c287867d0253 0x3820eac259004a 0x227a070c6ef0532))) (q (q (w 0x5fc386420b8392 0x9fe1c684cc847b 0x8f60bb81310479 0xbce11684e70925) (w 0x5dc03684390f51 0x1394425839080db 0xd5c179821f00da 0x8f437780770f4e)) (q (w 0x95c5f98739015a 0xb9426c800b001a 0x7b4162406d89a6 0x724424800f0486) (w 0x1734117423d8372 0x1254273822c85e7 0x7b4007831f0122 0xb94036823d05e6)))) (q (q (q (w 0x87429e406d8a6e 0xb942af85110a66 0x219c03685f91006 0x17d43f885cb0bfa) (w 0x1b60bb829b05f2 0x876172898d0abd 0x1b63ac806d003d 0x30aa19cc1ef1249)) (q (w 0x1e0c00f833900da 0x212c1c284f280db 0x13941728b7086f7 0xb941128b42887f) (w 0x13c426c83570722 0xdec24884a5087e 0x7c47183391852 0x1b603682310a6e))) (q (q (w 0x30aa0efc1df0b61 0x1b600f833900da 0xabc19b83e10835 0x184c297854913ae) (w 0x1ecc61584a30922 0x1b600f833900da 0x1e0c11885f10e19 0xabc36781b91696)) (q (w 0x1ecc25184930a92 0x13bc10f82c4866f 0xcdc138827304d6 0x124c0368759003e) (w 0x30f219bc7b30946 0xcdc0f78b53131a 0x240219bc01f0f66 0x139c5a182cd114a)))))) (q (q (q (q (q (w 0x133c29b801f0936 0x13a41c18926887f 0xe0e0f784c9099a 0xb3439c823d05e5) (w 0x17dc2e588ad0aaa 0x1e0c45282f90bea 0x14dc3ac81770462 0x7c0f784c9099e)) (q (w 0x10fc1c184f2847b 0x7c0f784c9047a 0xb8c31180ac847b 0x2b419786ee815b) (w 0x1e0c452820b065f 0x1ed429b801f02ee 0x125418f832e8707 0x17e4401853d0936))) (q (q (w 0x87c3c188a505f2 0x14dc0bb801f0462 0x2294403897a865f 0x10fe29b81770f06) (w 0x126c3da80ad0dde 0xcbc5a5801f0c92 0xcdc5db823d0706 0x7a11ec06d0f6a)) (q (w 0x1e9a197c33f03ca 0xcde45687a90676 0x7bc26485f7099e 0xcbc1188c2b05f2) (w 0x5dc29b8783114a 0x8f403687b5003e 0x26342738548865f 0x30ac0f784c916a6)))) (q (q (q (w 0x79419f433b8f66 0x8f400f833b8676 0x144c19d432f865e 0x1b43da823d065e) (w 0xea036c7b1003e 0x1e0c45282f90b02 0x119c3ac81770462 0x30dc47e423d803e)) (q (w 0xb8c3c188a50dde 0x2edc11e8b43059a 0x1ecc3d881770f6a 0x11bc5a9898d187a) (w 0x7c036847103de 0x8f4269821c847b 0x7c036847103de 0xe84120833c80db))) (q (q (w 0x126c404421d96e2 0x8f627884ed0462 0x14bc3d988a5043a 0xf9c288878302ee) (w 0xb94269855f0ac6 0x876238806d003e 0x5dc14d8bb70815 0x1c4f4432f8f6a)) (q (w 0x1b40bb87a91026 0x2edc3c187590536 0x2d4a19dc393043a 0x128c5bc84ef0982) (w 0x87400f847108de 0x17e21c1c06d0482 0xcec49184f3078a 0xe0c3d988a5176e))))) (q (q (q (q (w 0x1d640bb86ad0482 0x1e0c10e806d0e82 0x14f419b86808707 0x14fa205c49b078b) (w 0xbe42fc880313d2 0x10420584f30462 0x133c19782dd0dde 0x22945db833b047a)) (q (w 0x1ed43ac81770f66 0xcbe1c18783043a 0x38219dca1d0be9 0x5dc17b82f905ba) (w 0x2d4c61e40e18eb2 0x1304070833b0a22 0x119c3d883a3056a 0x8743da801f08e2))) (q (q (w 0x128c04983830f06 0xcbc04f846f065e 0x1d04237847b0f06 0x139453f409f80da) (w 0x1d0427087ad013e 0x1ebc1c084c700da 0x27c036874109be 0xbe419b85f681c3)) (q (w 0x5dc3d98bb7114a 0x215c5fb87830f6a 0x138426f87ad0f5e 0x13b427984cf0462) (w 0x38404f806d0e82 0x14445bd8bb6813f 0xcd210ec177047a 0xf12197c74109a6)))) (q (q (q (w 0x133c19787b5176e 0x7c3c188a5043a 0x1ecc24d80e100da 0x1d04613809f0946) (w 0x134c24f406d80da 0x27e2068b5311fe 0x44412c8b570a15 0x1b4294856101c3)) (q (w 0x40409a421d803e 0x872080c17f0302 0x4a210ec01f05ca 0x27043d7412987b6) (w 0xcbe27084df0f5a 0x1eb423582670a11 0xcd626f87af09c2 0x1b219bc4e1119d))) (q (q (w 0x12c42164335866a 0x1c3409c833b8ab2 0x18cc45687a711e2 0x1bbc3da85f50bee) (w 0xcfc23682be8707 0xa544528231187a 0xb8c1c182f505ee 0x8740368177095a)) (q (w 0x7c19a80bd059a 0x2ce43d442bf8f06 0x5dc452854b07ee 0x1e9a1e2c21d0f6a) (w 0x1b428583a9085e 0x7c54581310692 0xbdc45e85f50c66 0xcfc11884e704ce)))))))) (q (q (q (q (q (w 0x7bc3c182cd02ee 0xcd405e82bf0f5e 0x11ac0124335803e 0xafc3d7806d066a) (w 0xcbc03642bf84e6 0x10449186ac865f 0x10fc34486ef0bfe 0x1ed43ac81770a7a)) (q (w 0x1063c1849b043a 0x12bc4ad80bf049d 0x2bac2e88213042a 0x6c20240bf8a1a) (w 0x6041418285009e 0x17d43f885cb02fa 0x1ca43d58bfb017e 0xac43ac81770f2a))) (q (q (w 0x1e0c00f806d09ea 0x2fe38686cf114a 0x1042888259065d 0x1ecc00f806d017e) (w 0x19242394041914a 0x1fc42fa897b0dde 0x8b403b870d02fe 0x4c416181d50916)) (q (w 0x2f45a1851703de 0x5dc3c188a50082 0x7c10e87b500da 0x2fe19b8041857e) (w 0x2f45dd846d0bb9 0x1b402084a3017e 0x11b2020c2bf003e 0x177405fc2c503de)))) (q (q (q (w 0x128c467863f04b2 0xb0e15f801f00da 0x1ea43d384370855 0x1444319850b0752) (w 0x229417c823d0bea 0x145c12c81310f06 0x139c27582c30f66 0x5dc15f80410462)) (q (w 0x7c10e87b500da 0x1bbc16e83828083 0x229417c831f08e6 0x1ebc3c1801f02ee) (w 0x8743da806d08d6 0x2af40888a2e857f 0x125c15f8af30a4a 0x8c402082c5043e))) (q (q (w 0x7c03681d504b2 0xb8c1c182f6857f 0x11ac3d782bf059a 0x874036817703aa) (w 0xafe3c1801f0462 0x1d6401280930075 0xe0c3d782590082 0x17f443383c500da)) (q (w 0x1e0c11882cd05ee 0x1bbc1398177043a 0x96136801f05c6 0xafc01281e50589) (w 0x9600f806d04b2 0x29fa01dc7af016e 0x10403687ad08d6 0x1d04270803b004a))))) (q (q (q (w 0x11ac5a54025804a 0x83427087ad14fe 0x1b410e8041004a 0x8ac1c484f28077) (w 0x8740208b4b03de 0x7c01d8741004a 0x2fc429c8326803f 0x18ec2f08105166a)) (q (w 0xebc31b8673112a 0xee41b8784804b 0x1061fc83ff0c19 0x1b62fa867f1315) (w 0x199205bc40308c9 0x79620184651156 0x1d8a10eca270ed1 0x804484427389ba))) (w 0xbe405981dd0026 0xeec1810232 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1425561),(12,10470162465),(15,1491030),(16,1277985),(18,859166961513258265664530341919),(22,127008760782983),(29,11806618818197965963296),(30,1523798),(31,10551974491763392094230),(32,123314123386405015691821122),(33,15435423774),(34,1121525515335442585),(36,128103306305670),(37,138546787590233),(38,1338782645162543749576811622776838),(40,9150404801458388541468),(41,139103993299061),(43,2332739577330310856679650824142879),(44,1135035756072149085),(45,26296202859679909463449626),(47,299610809352780439751368310816),(48,96768768655499),(49,100615582834826),(53,71031845175179849388621963),(54,124527033810825405953998873),(58,134702724956294),(60,1121530462466408600),(62,86445058939785592957034518),(64,29319808829440772280672285),(65,1139547611231649980),(66,1058442681200550027),(68,62870636662092568835793031),(73,16712007869),(74,710652844971044110869247524896),(75,9335151513212546416811),(76,846779546229506194),(77,9335174031757284933784),(78,101167352037523),(79,139100771786926),(83,11437233557518778810383),(84,62871116281940435107168392),(86,102816082534534),(89,708186330525489717430808944659),(91,12986944724889504055321),(92,83569393541151),(93,12281446447),(94,1425454),(95,8486524694388450672815),(96,16617236416925606785221221818539524102),(97,14564114486),(100,1042415336882693115867868577814),(102,98416492470406),(106,116010826260627),(108,16980582430),(109,139104597401788),(112,1099011914573775035),(113,26599578080259685329543182),(115,129756332146832),(116,83569393803297),(118,127248039242166956353658935),(120,136905506881689),(125,309520072655047512639608127520),(126,1950075682826665998),(128,8296213649545309759541139105619982),(129,1121531011953918104),(135,12215058583),(136,1099011912359174291),(143,139104932790455),(144,13651694059681800183858),(145,9298194897145512566875),(146,16980582616),(148,14832787611),(153,133056611369007),(154,123615100178952994481725446),(155,11584825526706189361181),(157,16712040649),(158,29319808829438023770046493),(164,9298275989428407902297),(165,1134990677303369817),(166,1825580289944514897476308764278790),(168,12483518599),(172,127008761110663),(173,8486186877131357364311),(174,15704899648),(177,15435776047),(179,309519770017737215563647942678),(180,4908625403732359422215206635520022),(181,12765709902292852555850),(183,1116992773347090489),(187,704545),(188,2332702436106670014641409597054993),(189,12654876294568583880726),(195,10470228001),(196,8965959893569615552647),(198,3579078226246335963158),(206,12987070831177367224352),(207,1135009369000501275),(210,9664208929),(214,837755296490446875),(215,101167351931027),(217,9187573052624927637678),(218,136904701575321),(219,10552375365456609140758),(221,19647110820264355939172374),(222,100061598179351),(223,837753100084912186),(224,702645111263797276),(225,9187528014428691398808),(230,12550643859),(231,12215058455),(232,136904768413846),(234,16309305531),(235,240186664156269352916145717279),(236,103366643605651),(238,1961808328493489187815890802094615967662415104354891776010),(239,31738066351074601028911138),(240,15705358383),(241,10470252679),(242,284755528844462396549617623062),(244,32947139672586426409041964),(245,10551929459065653248025),(249,4021867631413578498082),(250,2398328957001978265617),(251,1053945129558458506),(254,1072112597870639041122626953241),(255,1414190210337841178),(259,62476231120297846563851675032787419202),(260,136351656902713),(261,127005338452103),(264,3288653839),(267,4612122915974116999197),(268,1540364119575298115),(270,1058466870925951030),(276,8782716688776668839248514517295126),(284,136903157948592),(285,1032479775976032704315389599826),(286,71334297747797115429912608),(290,139104530170013),(293,1425515),(294,1378164161762451474),(295,1378164162030886930),(305,4464548965583463874585),(313,128655075106870),(314,16443097184),(317,86441406101644783734988825),(318,22951780374),(319,129207784259727),(320,1139544311153205436),(331,6936818045460759527558),(334,102262702284858),(337,138554170458236),(346,136905037242576),(347,128655142739998),(352,133056612319346),(363,11585118260681968443421),(364,128658297012282),(365,128658296766492),(367,15705358426),(368,1544764912113598486),(374,136351924822074),(375,1116958684795871261),(376,96768768688267),(377,96218677297298),(387,156547503123621811077211596800598703620128),(388,14794739153262386675778),(396,1468229558448218118),(398,936859786657513607),(401,6936818041062511763590),(408,85765866643483),(412,1139539913509134511),(413,940939006552453628518105317402),(414,139103993143472),(415,1035927981665935530),(419,127008090169480),(422,10588976090494949449784),(423,10201341985),(424,16309174461),(428,37783396411922195417628697),(431,309521584070535900715809177632),(434,37783211944481459865616416),(435,309514329630138465305336471574),(436,284755528844466903997535723542),(437,10552240204141474078734),(438,16443203767),(439,8670811988390866796691),(440,126450683093025),(443,130872714015405558066536474),(444,36573585126059735993524249),(445,136352797950119),(446,15705358400),(447,1585388571379564576),(451,139104932823197),(453,1121523314768330896),(460,15705358510),(462,71031291808897980798419078),(464,14228791441),(466,66497856761726133494513808),(467,1139547060603297992),(470,1040432681274704047),(473,133056342933551),(474,3732416480631746550397719739105311),(475,16980345011),(476,15705358366),(484,66498447197149729916092560),(485,1589867979603378208),(486,9187451429043555246234),(487,1059731987518848873676346228762),(488,212523165492200682788326650029407069528578917757329434),(500,101167352135815),(502,8633913996643820191879),(509,188022327369750),(514,34456821090471478885957638),(518,16980476089),(519,15705358432),(521,117570471193471488694116358),(526,16644776088),(527,69520134529876093897367686),(528,29319845736440270149992480),(531,1544785255830536266),(532,12765561280206010277919),(545,123314123386407213708361757),(547,27808651527885493341773846),(548,37783396411922745173434393),(551,128649974259743),(554,737313),(555,16913244361),(557,309521583664748077786442694688),(558,1094477526070411414),(559,15704342561),(564,85767947296801),(569,8965964399368870273158),(572,206716307021912),(574,12550873115),(576,2398346975798534291481),(578,1032515439619671655611281924127),(580,27506309415048039130251290),(582,128106460790951),(583,710651029405472784137509625887),(592,1621353597059530792),(599,16926990787607296603275286),(601,14832705692),(602,19647221536757595215470614),(604,133605830836370),(616,11585257889863274291250),(619,4464634531228745654297),(625,213862125977646),(631,1135044010865787056),(638,584370569400479278338589335584),(640,69823841845915484492710030),(641,71331087865690260811218976),(642,127558852468871),(646,96723215973969593341706272),(650,13872496542212319518776),(651,133603280773274),(653,1040428282691068039),(654,1675407238955417684),(655,1121523864255791257),(657,1058470170803429515),(659,139103993200816),(662,8965964399369407144070),(666,96722736381154319414001696),(673,136347495440417),(674,100059920646177),(680,1094478076094898315),(685,1067467474655035534),(691,1094478076094660755),(692,63169953139549035506647062),(693,14351864145614343323654),(694,15237573608169932406810),(695,102816619511958),(696,1747451633954258978),(697,109413756493959),(698,15089733908562725388294),(699,1842027226129039394),(700,3449143),(701,1292580927314640918),(702,3514655),(703,3547451),(705,1139539912368390332),(706,11806461196059701379097),(707,1589874576673144864),(708,66496823744058005491163275),(709,123616354697175889837572121),(712,3350805),(714,3449113),(715,3514649),(716,3547417),(717,136903694672038),(718,1089933788496273439),(719,3416349),(720,136904701304998),(721,102814874550323),(722,1441255788969852960),(725,10201784459),(726,12655029420256261439520),(727,3547423),(730,1805998429110075426),(731,14499591248083033849922),(732,96768768655505),(733,6457108103609828458526),(734,16617236399593237087901235419493253126),(735,240186966941167111731060932625),(736,222108463185966),(737,8670811988390866698375),(738,1094503917571219669),(739,10551947467966604615705),(740,12618090908758831530006),(741,3383607),(744,3186995),(745,842274297670353043),(746,309521584070549423609117614102),(747,1589819052812451862),(748,1116946039942357079),(749,1094477526070108243),(750,136905506963643),(752,3547447),(753,3383611),(754,1040455772025577647),(756,9002812801486598889555),(758,12765664862997775466522),(760,2398324453952576544793),(761,3579060201952221806617),(767,3547457),(768,6368958896100940945218756199923752),(769,124829265630550321422589974),(770,3187015),(771,14647165200672710262850),(772,16979525662),(773,14942313105852063088706),(774,15052993570294320398402),(775,3318087),(776,1765467133854670854),(778,1121530462130888874),(779,32040223946946570214768650),(780,846849518089044367295929557064),(781,12618117929806504124441),(782,15839133841),(785,846779546028187787),(789,284755528881373903497283764246),(790,3514711),(793,3383643),(796,3514715),(804,127005405601927),(805,37783211917454912755327005),(807,11806208973589243494429),(810,102816619372694),(814,3416427),(815,12987070831177367224400),(818,12618090910408166268950),(820,86441553801710807428620317),(821,9335169520462418518216),(822,134156727894237),(823,1135043453391888414),(824,3416435),(833,1621353595046060072),(834,1135035764528775372),(837,1292583126337929242),(840,127008761045127),(866,136904701657289),(897,100616522227742),(924,103366643761299),(925,139104664256712),(929,12618090910408166268998),(930,136904701575352),(931,544755278406032920444406988938),(935,842273747042017419),(936,15703998511),(1015,14832836817),(1016,3383583),(1017,2629919),(1018,1445673074652561430),(1019,1062963873014177935),(1020,10551947470165694996502),(1021,86447346525242053827764246),(1025,3449209),(1026,71334297747781722267123744),(1029,837722313356206107),(1030,1094503917638443206),(1031,114362766901263),(1033,36574286124865180886564896),(1035,2892063),(1036,3088695),(1037,284753715345052483775252078606),(1043,1139544312159985847),(1044,1058448728514674830),(1046,828762948495417479),(1047,27808651550416138681237526),(1049,86441553801713007995387935),(1050,708131022280062442320593084447),(1056,86441775180659589822799886),(1057,136905641001160),(1059,2028466291749516060052333485178886),(1062,12685074598),(1063,284753715345052498618726211606),(1064,10551974489564368805902),(1065,37781330205425513064038426),(1067,139103993397456),(1068,1044962122311065775),(1069,9187496418302530863150),(1070,139103993348298),(1071,19647258394216945615552526),(1073,1139513522008596634),(1075,3514721),(1076,2892097),(1077,309514329630138468605683433504),(1079,29319845686869884500394006),(1083,102814874558598),(1086,3416379),(1087,2580767),(1088,11806208971939372072975),(1089,1099011913835569335),(1091,29319845722916825407553568),(1095,11806461178467179749408),(1096,2810167),(1098,3449175),(1099,2810143),(1100,26599578080260235488083990),(1101,3383639),(1102,3088727),(1103,96218677297287),(1104,1292563332980850710),(1107,1040432131183337622),(1108,136351656386614),(1109,2892119),(1110,3416445),(1111,136351656443961),(1112,14315123807345938333762),(1115,1139547611231617208),(1116,103366643826827),(1117,842269349062525062),(1122,3416411),(1123,2842967),(1124,34760011924706101771681818),(1125,1135044010932404326),(1128,1044962120432017583),(1129,1040432130981970062),(1130,1035891143059628115),(1131,1089997560506671187),(1132,1134992872366907451),(1133,37782289463144991374442527),(1134,8929061886975671803965),(1135,842269348726947979),(1136,85768349671451),(1137,102816149790859),(1138,136355281420464),(1139,103366643867818),(1141,102816350814342),(1143,15704899680),(1144,16912711773),(1146,11806208971939372072977),(1147,3383667),(1151,12550873242),(1158,13872496542762679066649),(1159,571996609764109550677930729494),(1162,8633913992245169733770),(1163,71334113280340985171607584),(1166,1736913),(1170,139103993348266),(1172,849303339624973870246088081440),(1173,139104597401820),(1174,66524279136286),(1175,96218677125259),(1177,129757875929289),(1180,139104932823228),(1181,1693481561116835896),(1182,1396207697464320022),(1184,15503999177),(1185,702630265642000443),(1186,121510599164104),(1187,1117022465396703432),(1188,136905507004600),(1190,16712007896),(1191,13872496542762007986201),(1192,113643639274792352479641625),(1193,1094477526070509718),(1194,1094477526070542490),(1197,16926990841650492131713038),(1200,309517654212968340240143351840),(1204,10551929440923711389721),(1209,27808651491856696322809878),(1210,1099011915513651410),(1211,1292566082363932698),(1213,11806479192865420607517),(1215,134156727894228),(1216,136904701509808),(1217,1544788004408262688),(1218,29319698144468883111936022),(1219,123315045737123898500644930),(1221,931027631282565655659077173273),(1222,16443203754),(1223,29319698112917294823981078),(1224,10551803340134145040406),(1225,129207784603848),(1226,12765709902292852490266),(1227,1562802403186245664),(1228,29319845736440270149648410),(1229,10588994098295986184221),(1230,1441249191900184608),(1231,1135043453593067613),(1233,34760011924705551143452694),(1234,139104530301116),(1235,1044956623813607624),(1236,9335174018565091754189),(1237,1396214294534086678),(1239,16926990841650492131721238),(1240,8357145076113027251948350610014240),(1241,1121530463943147736),(1243,26599578134303431016497166),(1244,26599578080272879938953242),(1245,15237406969485557424159),(1246,136905506832567),(1249,139104060145757),(1251,10588994101595125514272),(1254,8486439133692984148102),(1258,10551929453568162258970),(1259,136905574113496),(1260,307044495029306091031447011394),(1267,12765561280205473407007),(1268,10201538649),(1273,11437373169657520209951),(1274,299616249518986732073845473305),(1275,1292583676697788442),(1279,8670811983992216232071),(1280,1139544860908806301),(1281,12618009843415447429145),(1282,792729753094414482),(1284,116009685147786),(1285,13318999627365622546498),(1286,36573216146123571549315086),(1290,13651113095330674655303),(1291,15772434637),(1292,10551929440373620023313),(1293,86748101947868244244430873),(1295,1288114707726852118),(1298,12765709898993713274909),(1299,16980467932),(1300,35063091961364546388115530),(1303,14564352146),(1306,139104126099486),(1307,139103053611165),(1308,138553901154351),(1310,57128644878783260614418486),(1311,828762947891437703),(1313,98416425255046),(1314,134702725046426),(1317,1558361479949549659),(1319,309514329630174497402702397472),(1321,133606435250386),(1327,2515266406971510306941989988876316),(1328,1425511),(1329,37783211944482009621430304),(1333,12550750362),(1334,1062978718233125003),(1336,824242854582960266),(1337,1058449279075721355),(1338,4612122915974116933661),(1340,1135035764461666505),(1342,1094477526137757862),(1344,139104597278925),(1345,12282282134),(1348,96768768655375),(1349,1058448728716075162),(1350,136903761952921),(1351,16711999704),(1352,16711876809),(1353,11806479192865622130720),(1354,11806479192865622065184),(1355,139104932921527),(1356,139104597278907),(1357,139104932823227),(1358,3579060207452397232153),(1359,842273746773524627),(1360,136905506881719),(1361,136903694917815),(1363,102816619405466),(1364,139103993200745),(1365,1094503917571096746),(1367,616563959642325039907743424544),(1369,96218408689806),(1371,10551785325185745502233),(1372,1121530462130856089),(1373,1094478076094898330),(1374,136905506832571),(1382,100617260572822),(1384,100617059221639),(1386,16644243545),(1387,16443203738),(1389,133605831155925),(1391,93696068076206599713513494),(1392,10551929453568162258958),(1394,123615100291544634567647238),(1396,517249969341432039186687935647780430217282),(1398,122407096840658888262115334),(1400,102816082509963),(1401,136905507004632),(1402,139103993274572),(1403,138544975421470),(1404,1040432681274695830),(1405,299610809352780439751368302624),(1406,6715317452202982998039),(1409,14905419607257471377442),(1412,100067437764751),(1414,96218677125262),(1415,1058449279075868826),(1416,8670911078028834889870),(1421,127008157278374),(1426,11437499272096421175334),(1428,96718677547955175890878481),(1430,136904701657254),(1431,49481848905753),(1432,15975272211238770434074),(1434,12617969311018801094687),(1435,1179681),(1436,12987070831177165439005),(1437,136905574211810),(1438,26296202859679909463449614),(1440,284755528881373903497283764250),(1442,824256599484997767),(1443,824256600088977543),(1444,14564352155),(1445,138554170474672),(1446,36574286124867380446691360),(1448,1094503917571063974),(1449,12550873258),(1451,14832787602),(1453,6715317457704702402614),(1455,9297978721614351261750),(1457,1058470170803527855),(1459,130305752514731),(1461,96768768532615),(1463,136354877866031),(1467,1053944579198673062),(1468,136905037242544),(1474,1094503917571219657),(1475,134702523932838),(1476,1053925882802675799),(1477,1089954680358510679),(1478,136355146301543),(1480,129208119345182),(1485,14564303000),(1487,96768768458791),(1490,1040432130981437511),(1492,96217066496134),(1495,133603012305062),(1496,1540294300922478614),(1497,1540364119910842390),(1498,1134973634403524694),(1500,129207381229632),(1501,1058449279075877039),(1504,1058473471016042667),(1505,9150404784419448447030),(1507,103367400738063698075312153),(1508,6789226074074460078218),(1509,75264155486523517282631744),(1512,1058448728514478119),(1513,1094478076094898346),(1515,1094477526137757831),(1516,102816686727318),(1517,842274297670328455),(1519,792729751819272330),(1521,101167351849095),(1522,102816686727334),(1524,1040432681274720431),(1525,15237528568874922598422),(1527,62679277158430),(1528,11437499272096421175318),(1529,139100771729562),(1531,1121523315976356014),(1533,100065758928919),(1535,102264782405655),(1538,15570698385),(1540,11437373169657520111647),(1542,11806208974138932191257),(1544,8560329705971848175787),(1545,103366643630227),(1546,15435825199),(1552,8670811985642087702675),(1555,15435743279),(1556,1040455770549117094),(1557,15705358422),(1558,8633913992245169700999),(1565,1139547610694869200),(1566,136905574113464),(1568,11437274089915626496022),(1570,15772262570),(1580,16980467805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c2100c84707dd 0x234a15fc395072e 0x77417a402d805a 0xb0e3fa82f483bb) (w 0x1e12193c08f11a5 0xebc213432f88d2 0x6f438743358e86 0x1daa19bc74307e6)) (q (w 0xea1c1c77d0536 0x1bf201dc771065e 0x1e1a197c7910316 0x266c2e340b98172) (w 0xb5e43f82d6878b 0xfcc205c89117e1 0x10ae57a8124884f 0x1b6c3f48a8d0e89))) (q (q (w 0x10fe14a82990536 0x148a225c1050f61 0x2494160444d86aa 0x26342b0446988de) (w 0x4ac1a189448927 0x226c5014343824e 0x12762618390892b 0x1c4405cc1910171)) (q (w 0x5f21a7c34f0da6 0x127e38687b5138e 0x1e3c261c5c90f05 0x13ee0a587ce898f) (w 0x1322284caf70e21 0x5f438d450f83de 0x14e612a8acc8a47 0x1e9c36880f50301)))) (q (q (q (w 0x21fc268453d8e1e 0x1bcc38887b704f6 0x9ee3b986d30f52 0xfca268c2ab1291) (w 0x26422aac40301f2 0xc44a942d785ae 0xac0c440338066 0x6260ec800e8057)) (q (w 0x18ba2c0c40108c1 0xea44dd40fd81fa 0x2e608a80b88b63 0x6220d7c2a9035d) (w 0x11d40ef41898aa2 0x30617f80c083bf 0x15460a6804f15c1 0x2d322d9c92907e1))) (q (q (w 0x24b438245c78802 0x1c2402f87108b93 0x8461088c0880bf 0x16d22e6c2311511) (w 0xdc43e34235846a 0xb4c247884086e3 0x6140ba8186891f 0x1b7c4868768830f)) (q (w 0x11ca2dac7cf0fda 0x6b40bf45cf85ce 0x150c3c8436b86d6 0x17262e4871a8a87) (w 0x2a4a1c1c3830ea5 0xb4c24045ef8536 0x13c4260833e8bef 0x17de2fb87868bf7))))) (q (q (q (q (w 0x184e29285290fd9 0x9c413681110131 0xb743bf461f84b2 0x1b7a310c8d90dd2) (w 0x122c279462580da 0xb4c4b042238446 0x290c0f882f28c4f 0x2be45f481c70212)) (q (w 0x16dc00086108c63 0x19941fa84070c2e 0x10f44628895085e 0x111c2d385a90876) (w 0x1e4a000c1470ff2 0x10ee21884371256 0x16de15481af1791 0x18463b081050e29))) (q (q (w 0xf861f087ef134d 0x2cea30bc6210ed5 0x225c0db46358a4a 0x8142b8463f87e2) (w 0xbdc17a81db0ab2 0x1b04152871a8ae3 0x194612a86da8c83 0x582194c32907a1)) (q (w 0x163c2bb80dd0406 0x158a06ec3090c1a 0x58651b831109b2 0xee2101c23f1775) (w 0xf4611f88770a36 0x1c412b8bdf0685 0x5c416388ff02ea 0x614072823f07a2)))) (q (q (q (w 0xb8c3118203069e 0xebc26b40718042 0x5d614d823c82e3 0x6b2101c1d90131) (w 0x225c30d41ad8662 0xcc64fb817c847b 0xdac0c1818b15f9 0xd0e204806c8307)) (q (w 0x29aa1b5cb2f0da1 0x4143b341e383c6 0x1c6c20486c087a3 0x146e0cc88da89af) (w 0xbd4231832908c1 0x167c2fa864305ee 0x194e16885a70fe2 0x226c2e58adf07e1))) (q (q (w 0x2de41ba89808caf 0xc4448e823886eb 0x20c13688b68473 0xa0622982808107) (w 0x196603b8bd10ed5 0x178442887f9050a 0x2aa43c946618b5e 0x6742a083930cc7)) (q (w 0x1984326868908ca 0x2e410487910822 0x1986365875501e6 0x2fc400d804f0299) (w 0x21440be80b3050a 0x1a242d785990bc2 0x1e4c2898b390a7e 0x1e04232839310ae)))))) (q (q (q (q (q (w 0x3cc05c84110e4a 0xa145f886588ccf 0x3cc2d785e110a2 0x150424d86668cb3) (w 0x198432c864d0d12 0x8243aa87910822 0x215c3c946598d96 0x150428986628cc3)) (q (w 0xe4c2088689121a 0x199e19685bc8cc7 0x45c142801b00fe 0x1784428817d0232) (w 0xd8c33185af0b32 0x1e043c4846508c2 0x3cc05c84110e4a 0x1784053885080ff))) (q (q (w 0x2f403f864d0b5e 0x1e4436580f30cb2 0x28fa03fc2090eaa 0x2e1418840a7855a) (w 0x71455940b98b8a 0x22c05d80bd0b8b 0x1e41db4659801e 0x51c2174663851a)) (q (w 0x1d441f680bc885f 0x51c3844673801e 0x1b2c1218b448cef 0x16bc2bf8a19057a) (w 0x10dc5dc467b83ce 0x2a843c7467d8862 0x11841d7879107ee 0x2cdc33e84290b02)))) (q (q (q (w 0x1aa433d864d0f0e 0x3c0e2889f0ed6 0x1c2433d863b0ce6 0x227c3b586a90f0a) (w 0x1e12339c00f038a 0x19ce3b586730cee 0x19cc33bc0bb0179 0x170e04885c28ce7)) (q (w 0x1964339800f0cee 0x5760ae86778f06 0x19ee238815906f9 0x187c426830f0791) (w 0x2d1c1df83db07be 0x7145eb825f1106 0x19ec33ecbd704e2 0x1964339867702ba))) (q (q (w 0x1b620aec783001e 0x19663d7871703d6 0xa4a339c40107dd 0x72c1cc429384a2) (w 0x2f921ccc293038a 0xe64017867b8556 0x11c40fb8bd68733 0x7840fbc00902b2)) (q (w 0x9441f44681817a 0x30ac5f585f48d1b 0xbe425c82c105be 0x3ac34682950512) (w 0x2b5423682310016 0x16dc0e2822d0526 0x19f423842898012 0x1a04048828902b2))))) (q (q (q (q (w 0x24005815d0732 0xcc43884289966e 0x1c3a1ccc62b075e 0x1f2a0fac6af03ea) (w 0x1ea20b4c71902d2 0x7d40b48399093e 0x247409883eb0862 0x23fc04f836d04de)) (q (w 0x2cdc004815d052a 0xc7c5a883c1017a 0x2b5420e800b0396 0xe4c14485c3000e) (w 0xe4414980eb0d1a 0x72c18f8159098a 0x1394265409f8512 0x12fc07341698702))) (q (q (w 0xa404f81690722 0xc7c28285c30526 0x128c0ac82890396 0xaac5ed409f8a0a) (w 0x2f045a940e78cf6 0x2f5c12f84b90482 0x5a600582890b86 0x1f7438a81790dad)) (q (w 0x138435a87bb0f5a 0x12fc18e417995aa 0x12e425588e5073e 0xac12f81690482) (w 0x1c04f80e702f2 0x2cdc14485c3017a 0x131418e402b8016 0x11b42558b53073e)))) (q (q (q (w 0xe4425f84ec813f 0x27c1d180330116 0x2f5c12f84b908da 0xce015808b0016) (w 0x1c6a04fc3a30055 0x1fa43e086dd178e 0x64438d41698f66 0x138436b41798dba)) (q (w 0xebc30d804283eb 0x10c44d806c8087 0x2b540b18c270766 0x2c0ae81f5069e) (w 0x2f404f8b6f0012 0xa32019c0070066 0x7dc262825116a6 0xc7c0ac809f0722))) (q (q (w 0xac04580330396 0x39c015808b0b8a 0xce25185048057 0x23c4310888704f5) (w 0x2acc03c83a48087 0xa34134826b109a 0xaac04881c502a2 0xb5c360406d8056)) (q (w 0x52c0e08403037e 0x1b4310804304f6 0x8b4118803d02ba 0xa44075800b069e) (w 0xac155828d0486 0x198c0488009038a 0x714155828d04d6 0x1c021c1c5014e))))))) (q (q (q (q (q (q (w 0x1384019877680db 0x2a4c3f987f88117 0x1c740cf8968813f 0x236c3dd40a78dbe) (w 0x28e4270870301cf 0x9ac03c83b70116 0x24005815d0066 0xd3c02180bd0056)) (q (w 0x1b5a0acc3e900da 0x1eec46b87dd0002 0x13843ce87d10e2a 0xc3c51c8357095a) (w 0x15241a0841b0116 0xcc135854b0cc6 0x2f4015803d0012 0xfa4036834f0086))) (q (q (w 0x5645d7829101d6 0x62b98be30722 0x28e4073c0e70e29 0xaac000415989c2) (w 0xf420181f48003 0x2ca43f04163982a 0x13840f086b50856 0x17fc1d1839b0116)) (q (w 0x58c60a84650c9a 0x1b402180bd069e 0xac004800b02ba 0x600083930066) (w 0x29b2019c00907d9 0x23c20f404386aa 0x2754370406d8012 0x58e1a284968117)))) (q (q (q (w 0x26c20e0c21115c1 0x716317889b0bfe 0x2a4a0e5c10b15a1 0x56c3e341f590d2) (w 0x7de0f688d282b7 0x116a108c2550971 0x71c3ef426f8822 0x104a13dc4dd044e)) (q (w 0x1ee0c0817d00f6 0x1ec2144c31f001d 0x2c406f42919716 0xccc28c81190236) (w 0x14fc2c7897b03be 0x1fa411a82a504de 0x8cc29389810fd6 0x1d343ea87330462))) (q (q (w 0x16642ff847b0f7e 0x118432388030c9a 0x1faa0efc78f0346 0x215c26785110aa6) (w 0x1fa425182b5187a 0x77c17c8295054a 0x193432285ff115a 0x77e3c781a308c2)) (q (w 0x10c421b8a270fd5 0x1d3409987bf03be 0xa443a683a30766 0xe2c3f441338db6) (w 0x13843ee878f054a 0x282c34141df8e9a 0x1fa429f854107a6 0x200c43384610716))))) (q (q (q (q (w 0x77c47a85f90bfa 0xe4c1ca83970522 0x1b6c0d187d50f42 0x1f7409986b90f1e) (w 0x16fa0efc74d09c2 0x8ce0d182a50822 0x1fac23184370f7d 0x30f41f18744846b)) (q (w 0x19342ff88f5052a 0x24741cd842b046a 0x77c11987e90716 0x137c27087e30fba) (w 0x1e3c36d81a30e9a 0x14720efc1330d72 0x164433c80df042e 0x2c429f860d0c16))) (q (q (w 0x46408d87e907aa 0xe5c148838b08c2 0x1f543d08393072a 0x17e42ca88030072) (w 0x1f7447a85fd10ce 0xa840d186b909c2 0x1d3436d813303be 0x49411a40398f1e)) (q (w 0x8cc23287e907ee 0x23d42fe88670072 0x4cc35c81df0542 0x1b6c3c7874d0346) (w 0x1e3a01cc0070f96 0xa441440b185ee 0x290c610411b805e 0x4ce01c811b001e)))) (q (q (q (w 0x15220efc2af0a3d 0x8ce0f78b53131a 0x2632058c2310161 0x5fc38c423583de) (w 0xdd43f4429180ee 0xeb43b2843f0536 0xc76225817c85af 0xd6c10284b103e5)) (q (w 0x265421b84630ab2 0x1a3c3df82f503b6 0x178c31c88670bea 0x214c16982bb0bd6) (w 0x7ce39987cb0f1e 0x149c1c98c5908c5 0xd0416b82c08683 0x1e3c01c82f5052a))) (q (q (w 0x17d405887cb10ce 0x1fac15d85eb0bc6 0xc7438c42bb83e6 0xc760e3876505af) (w 0xe42938b770582 0x1fa420087b08683 0x160a1c5c3f7024a 0xe2c232433d867a)) (q (w 0xa4418e822c8717 0xe41a0833d0582 0xe4c1c587ca8523 0x28dc2998560863b) (w 0xb0426c84a50622 0xc7429384f109e6 0x237414887f10c86 0x1592148c78f059a)))))) (q (q (q (q (q (w 0xe7c48e8a370a66 0x5d43b2431d89d2 0x9ac5f487e902eb 0xb0428882710a5e) (w 0xd0601c8a270aca 0x1444135828d02e9 0x1fa410f80db081a 0x24cc09d84690582)) (q (w 0xe43c78341146e 0x17d43f882d68277 0x21643b2843f05f2 0x134c26c84710582) (w 0x237418e813b09ce 0xb3414882310f1e 0x1fac15880390576 0x2fa43b2413b83e6))) (q (q (w 0x5d614a8039087e 0xa3a0f9c2a90c61 0xb8c3bd4291855a 0xaee09c81470df6) (w 0xb1c160864911d5 0xaec01c88e31776 0x1efc0a3877b0262 0x1d941548af88577)) (q (w 0x3ac07a81050db6 0x11c460842d78072 0x126218ecb0f0592 0x87c12b84710512) (w 0xb241638af1161e 0x51c37d877b05c6 0xaec09880390272 0xb8c58742898f7e)))) (q (q (q (w 0x4e40a386fb0ef6 0x4c414482c10f7e 0xa6c0eb42898072 0x8cc3b281b90fd2) (w 0xe34273856f1052 0x7bc5b1850f0266 0x8c43d887cb089a 0x11bc16080390f1e)) (q (w 0x1fac21b86268267 0x79c2648469099e 0x1e3c099877b0276 0xb0423782890462) (w 0x4ce3e5859d0f7e 0x1dea0ebc27f0455 0x4ee0f381ef0276 0x1f2c2ce813303ae))) (q (q (w 0xa2401c846f0582 0xa2409d80388267 0x88a09dc7cb0b3a 0x8ac11381d70712) (w 0x4ee09980390276 0x10cc21a8325040d 0x160444c898f033a 0x13cc3f4849b0802)) (q (w 0x9fe2ce87a11302 0x9fc1cd81750f1d 0x15e432182870486 0x12bc2d487f11006) (w 0x71c3b2810513aa 0x4ec2388c290372 0x1f2c3df87b10b3a 0x4ee09982890072))))) (q (q (q (q (w 0x2e2c20081b50fd1 0x225430c417587ee 0x263c2d48325057e 0xb5c0ba817d1132) (w 0x138c30787bf0f62 0x1e8425687cb0b82 0x11ec144820d0faa 0x1ae43c781950266)) (q (w 0x6d609d8039047e 0x139c16689c30fd5 0x1244058819d08c2 0x1fc418985f50c86) (w 0xb5c0ba817d1132 0x11c43e587bf0f62 0x1ae43c78195036a 0x4cc1448039047e))) (q (q (w 0x99445340398276 0xe601c87188163 0x44a099c33d0a4d 0x19240068061038e) (w 0x110415f84648277 0xb4c2fe888710ce 0x7244ff4175952a 0x6d60e38292832b)) (q (w 0x19aa13fc4e7067d 0x2d4c5f442898616 0x71c12e82f28527 0x9760f7829303de) (w 0x3f2149cba911a5 0x10243c284c7028e 0xaac13887910a16 0x42438487830d96)))) (q (q (q (w 0x234c03b8293019e 0x3ac5f4825d0ed6 0x61c3fc40fd914e 0x18bc4fa85af0862) (w 0x1c243c284c7028e 0xe43c186cb0812 0x9c4426879112ea 0x32c08480c50556)) (q (w 0x3f40f8800f019e 0x3ac12e876b038e 0x19da07ecbe9114e 0x94c07e80090016) (w 0x2a0c2d5867681fb 0x3f608a81c701fa 0x3f436581cb03e5 0x71c61440fd8e7a))) (q (q (w 0x88439e80fd08e2 0x9e442d41878e7a 0x72e07e847108f6 0x51c0f9c4011131) (w 0x1e143848787166e 0x1e4412ec23f0f06 0x8b454180eb0396 0xc4c0e3876b030e)) (q (w 0x1cf407e84710bca 0x2134191418784a2 0x182149c1ed001e 0x3ac3c881f904ba) (w 0x229c01882930ed6 0x11c42f28313030e 0x72c39e81c701fa 0x72e39e8327030f)))))))) (q (q (q (q (q (q (q (w 0x1b2c384840901c5 0x72c00781090f06 0xc4c3c8823f0d52 0xb40e382270bca) (w 0x234c03b80fd08e2 0x9e442d873d030e 0xb607e847108f6 0xb4058c0b115f1)) (q (w 0x2e941f9402d8e7a 0x13443c884090a82 0x6042d48803112a 0x42414a86cb031e) (w 0x229c5f4878301d6 0x23c384800f04c2 0x1aa4016873d0122 0x61e12a8be881c7))) (q (q (w 0x63e0c382a90b55 0x1cf40168255114e 0x1e0c1d48a0c8397 0x72c48a88830e12) (w 0x9c415487910d96 0x71c071818709a2 0x1aa401680fd0e7a 0x23fc065815c81c7)) (q (w 0x1dc48a8a7d12a6 0x38c0e3802d031e 0x229a071c0fd0e7a 0x38c39e802d04aa) (w 0xb411f873c805b 0x1cf40e3802d0b72 0x38e2a8817c805b 0x3f61f383db0a15)))) (q (q (q (w 0x7620c7c23f1809 0x2d4401c41cb85c6 0x10cc21a88b083b3 0x98607486d284bb) (w 0x121401c42938d96 0x1aec0cb87cc8577 0x10243e041978e36 0xfcc1fa83af0da2)) (q (w 0x1b4c07c8bb28583 0xc8e2e5859285af 0x1ce2193cb8d0fbd 0x1fc42fa87910b4a) (w 0x89c03b823102fe 0x15bc0e9417f845e 0x5fe005847b02fe 0xbd41b081db01b9))) (q (q (w 0x1e440af842d05ee 0x1fc42cf88c50bea 0x100c1ff83f90b4e 0x229c3b3808113aa) (w 0x1f5c3d1817f0fbe 0x32c05781310e6a 0x1ecc38d832f01a2 0x1f3421c8739059a)) (q (w 0x3463e0814f0dfa 0xb1416682f70f21 0x15e42fa82870486 0x148a06ec5a90fe2) (w 0x60438d415f8262 0x57c165417f80ee 0xbdc13385f50fe2 0x1e44166822b0462))))) (q (q (q (q (w 0xa1c12182ca84cf 0x15e411882270372 0x1c6c2d480d110be 0x23c048817f001e) (w 0xb343b3826700ee 0x9ec3f242278f22 0x34442f836f0462 0x23c048800f0e36)) (q (w 0x57c545426780ee 0x13742fa87e50fe2 0x8c43ef825105ee 0x89c133822b11a6) (w 0x239c0afc2cd0f22 0x57e0af82c8844f 0x1d9c0dc80dd0a45 0x28141188131044e))) (q (q (w 0x344179815f01a2 0x4143d940dd82be 0x344535415f81ba 0x15bc1e887b281a3) (w 0xb8c19780dd01d6 0x49c0bc879081bb 0x188c007802f004e 0x1d9c0af8185065e)) (q (w 0xbcc128826504d2 0x1c6c06880dd058a 0x44206ec1ef01a3 0x49e3f6861305ca) (w 0x10dc0ce83ff15d1 0x133c25e834b024e 0x190c24c84f108ce 0x1fc43ef865d115a)))) (q (q (q (w 0x1e8c0bf84dd0b4e 0x89411081e70fae 0xe243d984f501a2 0xe3c3e081970f9a) (w 0x2340478091001e 0x1d9a093c0dd0fca 0x49c0758105153e 0x344112871b0f66)) (q (w 0x49e0478091001e 0x89426e8c290fbd 0x1f94110812708e2 0x1e1206ec0d101ba) (w 0x3c2093c6eb0102 0x100c3c886cb07ee 0x1e0c3aa81270802 0x2a843c841278f0e))) (q (q (w 0x57e3c183f70802 0x3ac07a85390d95 0x49c3c2815f031a 0x1c243c387830dd6) (w 0x2314456833a824f 0x5e623581d482bf 0x253a0bfc08d000d 0x18bc344861b0bb6)) (q (w 0x65e01c825f03fa 0xe2113c46b0c69 0x96401c425584aa 0x96e12d803884b3) (w 0xe2133c5250071 0x14a401c427b8a56 0xb2e2838038858b 0xe2197c50b0071)))))) (q (q (q (q (q (w 0x13d4238433b88d6 0xcfe2908038867b 0xef21a0c3bb0071 0x13d41e0434b89ea) (w 0x97e12f803886c3 0xe21b7c4f508dd 0x203401c438b937a 0xe5e4bf8038872b)) (q (w 0xe21cccaa10071 0x177401c43a595b6 0xeee2b380388767 0xe2088c1110071) (w 0x2f4c01c43bd97ae 0xf4644180388783 0xe21e9cabd0071 0x209c01c43d5916e))) (q (q (w 0xf9e25c803887b7 0xe20d9c1b30071 0x25c01c43e99556 0x86627a8218812f) (w 0xe21f5c4730071 0x145c01c43ed8a5a 0x107e57980388813 0xe221fc9550071)) (q (w 0x38401c41d583aa 0x110655d803881c3 0xe21a8c3510071 0x19b401c444b89a2) (w 0x117622e803888b7 0xe20c4c1890071 0x91401c44698b9e 0x11ae30f8038848b)))) (q (q (q (w 0xe2237c48f0071 0x84401c42818502 0x2e605c80388423 0xe20b4c4f502d1) (w 0x26cc01c40838106 0xc7627a831c88e3 0xe20c3c1870071 0x13d416b40fd81fa)) (q (w 0x11ce4d2803885af 0xe2078c0f10071 0x49c01c44858a72 0x5e60bc8038824f) (w 0xe2247ca530071 0x7ec17b4039844e 0x89e1388b8683f7 0x1f3a177c2ef0f99))) (q (q (w 0x22ec16441498292 0xddc32643bb8776 0xdde44384610462 0x127e0fc83b7058d) (w 0x158c2b084d90e75 0x12e62ec87b68957 0x10042c088ab0e85 0xebc11e44bd8872)) (q (w 0x15143aa423d92d2 0x12342ad84da898f 0x8b41d18c050c3a 0xe0c2e3448d811a) (w 0x1c1a265c77d0ee6 0x1dc43b9829d0102 0xa7613c801f0dd2 0x2aca177c2ef0df9))))) (q (q (q (q (w 0x115a268c00702fe 0x115e3f783e110ae 0x224055806f001d 0xf641a54089847e) (w 0xbd415984fe8697 0x190c25b85ff11ee 0x266418384210c9a 0x12de20083af0b02)) (q (w 0xcf226dc1ef0679 0x222119c4910466 0xdd418844df8726 0x2ec01643758832) (w 0x18ac21885b289cb 0x1da4263885289eb 0x118416b45058eaa 0x2532283c62d10ce))) (q (q (w 0x1e1a253c4a71636 0xdac14c83af1406 0x145e4cf87cc8a17 0xfdc20182750a95) (w 0x82c26d869084eb 0x18844a187928417 0x18c00084d689b7 0x142422444d7801e)) (q (w 0x1c1c2d984498e3a 0x4015871b0c82 0x43436080e909ae 0x1c241d480eb0b56) (w 0x33c5ab87110e1a 0x2cdc26f802089af 0x137e0ce865f030a 0xedc15b82a90519)))) (q (q (q (w 0x190c26f871d1256 0x1c6c20083f11136 0x23c55c87110e1a 0xf7426b800700c6) (w 0x1c3c5178b57077e 0xa3606783a901d6 0x135e1f8889d0a81 0x137e3fc81470d15)) (q (w 0x1ddc073892b1471 0x39e05e84e103c2 0x6ac56a81730c7d 0x39c01e8ab300e6) (w 0x4015802902a2 0xa341d480eb021a 0xc3c5ab815d1412 0x33c1df83dd07be))) (q (q (w 0x263a039c0cf14e2 0x2b543de8779028e 0xe441c9824b11de 0xc3c0ec803306ae) (w 0xac00083bf06c2 0x3c014810b001e 0xa3406780eb00e6 0x29c41a740739412)) (q (w 0x5ca039c0cf00e6 0x4ba02ec05d00ce 0x28e05180678552 0x21409d846d0421) (w 0x28e2d580070146 0x24051804700cd 0xefc1ef830d145e 0x1cc2d580cf06c2))))))) (q (q (q (q (q (q (w 0x5b40b2806a808f 0x954108827708da 0xf9a033c1a9030e 0xeb4035c28b08da) (w 0x19c0528061010a 0xf7c1c88047023a 0x33c1b083bf07ba 0x1cc2d58007011e)) (q (w 0x234c035822e808f 0x23c023835500d2 0xd8403985ab000e 0x69c2c44047819e) (w 0x10fc45d800680c3 0x5f40988061036e 0x1a60fb800680cf 0x92c227406b807a))) (q (q (w 0x18403283e911a6 0x19c0c2802100ba 0x21c1fa862f0b5e 0xc4c1d4808700d6) (w 0xc841b083df16ae 0x1f202ec3bf061a 0x18601e80bd0af6 0xea403082a9030d)) (q (w 0x1a2030cb370626 0xc8402e8061071e 0x3ac1df8361061a 0x33c018810d051a) (w 0x11c018800f008e 0x12c3f64047819e 0x18626d861680bb 0x196200898307e1)))) (q (q (q (w 0x251a00cc7470031 0xe442628b6708e2 0xc401781d90052 0x118c200899e80cf) (w 0x1fc444a864307e2 0x1fec3c840698b52 0x196034806500d7 0x1f3c3b9814710a5)) (q (w 0x151c03287b70f0e 0x2cdc033839309d6 0x2dac44f823103ce 0x19608d802f01d6) (w 0x1a00cc1850031 0x43c00f83a900ca 0xf744958a2f061a 0x44c1b08b57077e))) (q (q (w 0x752032c047019e 0x30b4275849708da 0xd5c1c8800716d6 0xa4018802f0012) (w 0x1c241c9886a8053 0x2dac44f823100ce 0x46c0aa87070032 0x1c44387871d14c2)) (q (w 0x76449580650e2a 0xbc004810f0052 0x28bc02381130062 0xc3c186836116ae) (w 0x33c1df83dd07be 0x2401784d08013 0x11c0678113021e 0x1d6c26f87528013))))) (q (q (q (q (w 0xa618783be8033 0x1e7c3988059060d 0x1444197402f8f7a 0x11e2d189f28063) (w 0xb34118864907d5 0x172c2fa82f505f2 0x41425a4047808e 0x199c08c40658316)) (q (w 0x2fba033c363022e 0x1a605e824b09c2 0x166408c8037068d 0x126c46881cf0c9a) (w 0x191c40186c10a82 0x1c1201bc3b90636 0xdc25288d1053e 0xde36083b90636))) (q (q (w 0x1422038c0710349 0x27ca039c4311536 0xa6460681eb0566 0x4c427c840880fb) (w 0xb9c50089d50a22 0x1e9437685af0ce2 0x10e431786290eda 0xfec26f8431086e)) (q (w 0x1e54082882f0332 0x1e0438587970f32 0xbfc18082fd05f6 0x2f414c8880810b) (w 0x8c41668132810f 0x28e14d82f9111e 0x10ba052c2290c5d 0x5aa067c2ff05fa)))) (q (q (q (w 0x1e7a073c2ff05fa 0xbe43c0410b89ba 0xe4c24d84f30462 0x190c33f84650a82) (w 0xfbc317889b0bfe 0x44e17f82fb0802 0x1c2a08ec89b0685 0xbec339412f819e)) (q (w 0x92c3cf413b85fe 0x214225875682a3 0x5760cc870a82ab 0x59607388c70275) (w 0x44a0b5c7a50f32 0x5440c3829502ba 0x2143ab87810f32 0x44e0aa87a30f2a))) (q (q (w 0x1e5408983db02d5 0x2143ab81550f46 0x2ae436641138f2e 0x2143ab83f70806) (w 0x5761d2839682ab 0x1162085c10b0f39 0x157c12a82e901fa 0x42c26982c50aba)) (q (w 0x3f604287570226 0x1db40aa81a10279 0x28dc17282890dda 0xbfc540855f06e6) (w 0x1e5408987970f02 0x3f426c830b0f32 0x42c19f83a68217 0x3f608980fd0616)))))) (q (q (q (q (q (w 0x1e640b282670f45 0x554100410b8f2e 0x59431b87a3112a 0x1e94085879901ce) (w 0x1e6c18282fb01fa 0xc0c00280030e4e 0x1d12001c7950f2e 0x100c3d186cd055a)) (q (w 0x1e541f7813b07ee 0x2143ab82ff05f6 0x3f61688136800b 0x1b340aa826b0521) (w 0x86409d80f50f46 0x1e643cb879504fa 0x2143ab80030e16 0x4bc29a876c8217))) (q (q (w 0x6641478797052a 0x1d5c3cc87810e16 0x19c427f8243010a 0x18bc31485ff118a) (w 0xc17f83010216 0x138439f84dd0f3e 0xce43d2410b8f3a 0x137c4d184370eda)) (q (w 0x42c07587970f2a 0x1374270879f0e7e 0x66417f82fd05f6 0x1e743cc87810e16) (w 0x12085c00306de 0x33c089c637112a 0x1e5c08587990e16 0xe4c61d40cf8eda)))) (q (q (q (w 0xbec00386cd153a 0x834085870b0f32 0x4de5398296825f 0x1bb424482e70262) (w 0x4bc3d184bd0802 0x66417f82fd05f6 0x1e5c3cc87810e16 0x1e5404287570056)) (q (w 0x39a067c003019e 0x1e5c06787a50226 0x8340a8810b0f32 0x19d43168004819f) (w 0xbfc180824309fe 0xe08587990006 0x16bc17c85cd0301 0x18bc00240e78bfe))) (q (q (w 0x2fa4075829501ce 0x1c2c0cc8003114e 0x1d5c0e387990f02 0x42c067873f010a) (w 0x1e2c1258bca8007 0x51c257820909c2 0x1b2c07a876b0f0a 0x2ec3aa834f0f06)) (q (w 0xe4c3304005817a 0x6cc31581e5086e 0x5e2042c4030946 0x1e343c5808500fe) (w 0x1e1c3c1824b09c2 0x2ec3aa80f3069e 0x1fe3c286cb017a 0x1412388a10ff1))))) (q (q (q (q (w 0x3cc3c2807f0ed6 0x6e405e80bb0eaa 0x1e42002c34f0d96 0x10ec3c98207067e) (w 0xc9423f83ab086a 0x263c1f88461033a 0x1e0c20188990986 0x1fc440188950c86)) (q (w 0x51c3fc837d0b52 0x1fe001878b0f0a 0x21dc042c2e31825 0x33e048808f001e) (w 0x10044ea89c70f25 0x1e1c3c1879108e6 0x125c25184e7166e 0xb1c1f58131063e))) (q (q (w 0x8b4559825905c6 0x1e14106802d0eaa 0x21dc17183ba805b 0x1c24067802d0392) (w 0x33e1718408805b 0x4ca085c2e30781 0x6643c9411385ca 0x4ce0e98828825f)) (q (w 0x5f209dc1ef14d5 0xd04188415192ee 0x152c2548a2f02ab 0x99c136809306a2) (w 0xa1c027840482cb 0x16bc2f089d515c2 0x51c0a8416b8006 0x3ee21b80fa82db)))) (q (q (q (w 0xc21a843313b1 0x15040c5c32b02e7 0x5242da846108ca 0x14dc08a87d90f9e) (w 0x5260cd864e822b 0x17d42e58c09003d 0x66e10d821505f2 0x68616480851175)) (q (w 0x4c44ca84b10cb1 0x190c319864d0b5e 0x61c14a80e6834b 0x92c5ff8707038e) (w 0x292c1e841a78ef2 0xb4c28881a70882 0x19342ac8553059a 0x191445686430c66))) (q (q (w 0x144400483d08357 0x117416685570367 0x191445681a50882 0x10dc27280e90356) (w 0x180410780bc834b 0x8c40ed8205075a 0xb4c5498a95052a 0x6ac23b81a5034e)) (q (w 0x1394074843704f2 0x696326857f0bfe 0x11841fb841f15a9 0x10dc27280e9034a) (w 0x56e0ad87ac81d3 0x6961fb839915a9 0x69e4ea81310275 0xbe429a8b030179))))))))) (q (q (q (q (q (q (q (q (w 0xc03d82be8357 0x6de169857080f7 0x14fa0e9c8170b01 0x21fc07e41db9032) (w 0x8c45cf403f807e 0x57e0af85a681fb 0x14fc230819d02e5 0x1fc419288030c86)) (q (w 0x27544dc898f0b52 0x6740c541eb820a 0x190c29f854108c2 0x263c2d487f11006) (w 0xc2ba418b82fa 0x8060018a5e83ef 0xc22102c0030c0d 0xc305420f8006))) (q (q (w 0x8b600188b08433 0x15aa117c0030c19 0xc574426b8006 0xa1e0018aec84fb) (w 0x2b92144c003060d 0xc103428b8006 0x4d60018134840f 0x261a0f4c00303d1)) (q (w 0xc209428d8006 0xa5e00184428523 0x10120a6c0030299 0xc02642ad8006) (w 0xafe00185bc809b 0x772080c0030201 0xc02041dd8006 0xb1e00183288083)))) (q (q (q (w 0x5d217dc0030ca5 0xc07141758006 0x976001825c81c7 0x19a17ec003096d) (w 0xac401e40038006 0xbfe43b803c80cf 0x60a180c5fb08d9 0xb5c3d44183835a)) (q (w 0x4142bd89d485af 0x172402f871a8607 0x1f3c097871c80bf 0xc1614f8002825f) (w 0x1454124826b0459 0x35451742498506 0x3561cc838b0556 0x16a444a84fb0cc9))) (q (q (w 0x32c0c8839d014e 0xa3c36f871d01d6 0x2c0068253035e 0x2e3da87c30f26) (w 0x113404788d306dd 0x71c2d0419183e2 0xc260c880d4860f 0x2c1848001001d)) (q (w 0xa3a005c2ab01aa 0x97e12f83bd0312 0xc2614d8adf0a7d 0xbe2185c8cb0d09) (w 0x18bc2ff87930346 0x1f0c61e8743052a 0x2a3405c83e30dbe 0x260411887cf07ee))))) (q (q (q (q (w 0x2e618d83110626 0xc4405c853113ad 0x3ac4db40b98636 0x74438e812f0296) (w 0xe440ef80771612 0xe543e184bf075e 0x1f3c05c8491092e 0xc2c46582b51302)) (q (w 0x23455940b988f6 0x7fc2ac412f838e 0x5c07141a385aa 0x18b408c80b307e6) (w 0x27cc2ef85970afa 0x4c0a6401781e6 0x2ce02781190166 0xcb40098435057d))) (q (q (w 0x46408b846108ca 0x13c2ef859710ce 0x64c4ad8283135e 0x51400140e381e6) (w 0x214423084650026 0x15f4433811902fa 0x4e07981930b2e 0x51421a84f71331)) (q (w 0x1744135820f049e 0xf5c06f858d0b1e 0x45c1998015016a 0xab200ac1930232) (w 0x6c21a832b0492 0x21442308465028a 0x16643f8864d02fa 0x150414280150b26)))) (q (q (q (w 0x4c34385df121a 0x10440c980f301c6 0x1dac0cc8706802b 0x2d6134812a8037) (w 0x286a079c4a309dd 0x289c3bf414d8726 0x12aa0c9c431086e 0x1daa0ccc2e9146e)) (q (w 0x6820ffc785028e 0xcba124c1c905c6 0xcba127c25b04ce 0x2f212dc27104ca) (w 0x6c3b9421b8436 0xce01580328037 0x1194192801d0181 0x13c0828427166a))) (q (q (w 0x219c316805b167a 0x16e12389f30bbe 0x1041f9832508c9 0xcba020c445051a) (w 0x193428885e11356 0x223a134c4610b8e 0x17fc2b082ad859a 0x1194409864d0a22)) (q (w 0x1f0c53a87b6857f 0x73a16ac6f10f0a 0x152a185c0eb0162 0xf4186c2ab06da) (w 0x13840ad430f803e 0x2b5413883f713ae 0x49456a415b817a 0x52e369814b07ee)))))) (q (q (q (q (q (w 0x4a647f812907a5 0x111c31c80eb079d 0x9c60a3842905a6 0x1b2c138830d037d) (w 0x10dc56a83f70526 0x1b3c1d7814b0da6 0x152a186c6c10da2 0x291456a83f711fe)) (q (w 0x1afc22381bf0262 0x1b3c1d783310272 0x73c0a586d3086e 0xa4c36086d1061a) (w 0xc8647f83cc861b 0x7a2194c30d0349 0x22b413e81a30962 0xd9c2d3835b10fa))) (q (q (w 0x73c0a3883312e6 0xffc1fc86d50d82 0xca436384370d9e 0x52c36886d313d2) (w 0x11f419841a3861a 0xf4c13383a90a96 0x1b040d281cf03d3 0x1b4c21b81a3037e)) (q (w 0x2b541fb86d10296 0x1c420a5c293061a 0x68e3c3829903fa 0x7a094c12907a9) (w 0x100c1fb8ad50732 0x4a404141a58296 0x1ea412c81a28107 0x100c18741298eba)))) (q (q (q (w 0x68e0a58ad507ee 0x103c1b78a911325 0x2a8c2cd8275038e 0x52c56a83f70556) (w 0x52422841bf8f52 0x15dc31e82a11526 0xd742fa822f040a 0x137c3fc84470fe2)) (q (w 0x7ec0b6414981ea 0x5243f882cf0bea 0x1cb43c3834f0ff2 0x52638880f50f8a) (w 0x1edc1d783fd080e 0x5b60d187a90296 0x143a0dfc1a3037d 0xdbc05e8bbb09ce))) (q (q (w 0xc6423d84e1081e 0x10f41168605129a 0x21dc19883030022 0x1bcc19082e30262) (w 0xfdc09287cf078a 0xff420387c515aa 0x1c4407a87b7075e 0x5b43b987a90296)) (q (w 0xd3c0d181bf0eba 0x152c13285e882db 0x1dcc3d482670292 0x1edc3d4840707fa) (w 0x2b541fb814b034a 0x137418c414982da 0x21dc3028b890022 0x2d4c47f822d03de))))) (q (q (q (q (w 0x23c421e83f502b6 0x7a41d4854b0c5e 0xf4c1cc82670252 0xff420387b70f8a) (w 0x1ea40a5871101ea 0x2b540a480830f9e 0xd3c0b681a507ee 0x23fc56b854a8107)) (q (w 0xc0c24180568253 0x7bc11a86148293 0x56e09881288297 0x1f020b6c3630401) (w 0xbfc55341a38cca 0x10dc5a641a5807a 0x1bba0dfc7b5176a 0x1c34015818d034a))) (q (q (w 0x7a63d387a9007a 0x30ac3d781b50495 0x2d34166851101b6 0x694377843904c6) (w 0x6fc0f4802b01d6 0x1e0c152803d0f4e 0x4820d2c7b30f52 0x1bf44318a010486)) (q (w 0x1ac09884310a2e 0x25a4338862b06d2 0x18bc31480f50b5e 0x1f343e081690e36) (w 0x13d2090c083034a 0x16640ee41b5875e 0x50c0dfc5ff0b5e 0x7a605b898f0c9a)))) (q (q (q (w 0x1ef418985e50495 0x226c26983f3067a 0x7a41c98343100a 0x1cac3dc870f0ee2) (w 0x7ee27282a5036a 0x1c2403fc07f0ed5 0x7a426985028403 0x1ee4387877105be)) (q (w 0x80415281b50e56 0xe4c31241fb83f6 0x19940f285d51136 0x1f0a0f2c2a50106) (w 0xa940f2877106be 0x139403f42058106 0x20c0fd82050e12 0xcf415b849880ff))) (q (q (w 0x24a41f7831318b2 0x1c0423d82fd0862 0x7ee38783af0e12 0xee442e84d3122d) (w 0x7ee38481fb06de 0xa940fd835f0e39 0x1fc07a8bff0e12 0x1fe04181a50242)) (q (w 0xe041d18b110481 0x44c26988050712 0xc4c31782c08227 0x92c0e385e501ce) (w 0x20c089833d0f7a 0x1eec19c8a6083f7 0x1c3c0fd836f05be 0x7ee04182a5036a))))))) (q (q (q (q (q (q (w 0xdf405e836f0671 0x6940fd80bb09ca 0x7ee03f81210106 0x166429e80b312d1) (w 0x254410b86890b5e 0x794395870f0f86 0x1e4a059c083054a 0x7ec059878502ce)) (q (w 0xac40908083034a 0x2a7c2dd41e580fe 0xac438b82b70496 0x14245a641fb8056) (w 0xa940fd81130cde 0x79407580f50e12 0x1fc0908083034a 0x5140df862e80ff))) (q (q (w 0x3d411e82a507e2 0x1edc3888787075e 0x48403f872d0f8a 0x38a03fc083034a) (w 0x1df443182430412 0x145c4ea87f90262 0x20431585af0dfa 0x5a438d80f90c5e)) (q (w 0x1f043eb87350ece 0x38e03f801f0106 0x7a42e583930685 0x47419b412197e2) (w 0xb7c4878313070a 0x4843b88113067a 0x1cac3dc870f0eb6 0x2ca08ec01f036a)))) (q (q (q (w 0x5bc08e82050562 0x2ce0e7801f0106 0x11d400c87230029 0x8f426b8425028e) (w 0x661d7862b06d2 0x141c05b836300b5 0x1dc45f885df10ce 0x6439587b90eb6)) (q (w 0x1c1c20586648033 0x6600c87050e1e 0x1d543c483690029 0x16e38487850e4a) (w 0x47639b87d90029 0x82400c82b100b5 0x7c04181cf0166 0x1e1a00cc0e300fe))) (q (q (w 0x17d42c985af03ba 0xb5c0a286570c5e 0x8f40b881cf053e 0x1edc38887cd0eba) (w 0x20c00c872d0f8a 0x661a7807f003e 0x67202dc2e707d9 0x162c08b407f83ea)) (q (w 0x163c15c80df059e 0x1744107822f049a 0x9741d583b106c6 0x190c19283f108c2) (w 0x263c43e8595112a 0x169c2d487f10be6 0x9e43be806b028e 0x6343c887350fae))))) (q (q (q (q (w 0x1ae38d87c101ea 0x117416681b314c5 0x21dc1f687ed133e 0x1bf4035802b00b6) (w 0x1ecc38d80f5031a 0x3d4100406b8f82 0x2ce01e84e50e12 0x1f4c3fc814d03d1)) (q (w 0xa9412580690e62 0x2c4004825a81bf 0x3d406f40e3830e 0x38c12580690ef2) (w 0xf6c08bc03d0106 0x1ef4071824a8243 0x1612090c12107b6 0x2dc166864d0bfe))) (q (q (w 0x20141c9839f0b06 0x286a0b4c2a509a6 0x1fe40a381718ad2 0xee416c80f5030f) (w 0xb7a0d2c03d02d2 0xf409081a502d2 0xe144c541218106 0x191c1ca85ff1006)) (q (w 0x9bc0ce849b0c9a 0x5c405341a5854a 0x2e4407a81a5033e 0x175a053c03d0106) (w 0x9bc0ce817188fe 0x11220d9c7770efe 0xa9401e81b3030e 0x3d42248bfe8367)))) (q (q (q (w 0x29c08b41bf807a 0x2cc09081bf0366 0x29e041801900d6 0x14f41f9801d0005) (w 0x286c44d85950286 0x17d42fc82630586 0x7a454982d30726 0x1ee438787710f86)) (q (w 0x4840df80a70e56 0x1ac01e80b3054a 0xf42001c0190106 0x2d344cc85110752) (w 0xd62053c4390272 0x16c1f687b5059a 0x1c3415280a70dde 0x65a053c7830f4e))) (q (q (w 0xb340c44117854a 0x5a421c81fb04c6 0x45c015805b0dc2 0xb341f686e08243) (w 0x142438e8263042e 0xa9408b870f0242 0xdf2053c02b014e 0x139405e810b03de)) (q (w 0xc05380bb024e 0xe041801900d6 0xc4c401893b0729 0x51c3fc88990b52) (w 0xa943d4871101ea 0x1ae3db87870f9a 0x51c3fc834d1131 0x1ea43e3871101ea)))))) (q (q (q (q (q (w 0x1ac07188ee814f 0x640418773014e 0x1edc3c387cd054a 0x45c388406b8006) (w 0x1f343d4801900d6 0xe1a780030f0e 0x1f7a035c33b121d 0xc4c0dc848703b2)) (q (w 0x1c6c0a389b9095e 0x8c45bb40a78f82 0x17f4257850d0372 0x92c38d8013028e) (w 0x1df407c80a70fca 0x1f043eb87350ece 0x5bc00f80190106 0x55c00a40a78006))) (q (q (w 0x1dd414e87070177 0x1c72085c7530e46 0x42c03f8169030e 0x8c1824117803e) (w 0x50c14285550b2a 0x172c44d85f904c6 0xd0c54982d313aa 0x5a41c987c31436)) (q (w 0x1c3c3ad877103d2 0x73c08b872b0f72 0x5bc041801f014e 0xdc1bf41178006) (w 0xde0418199048a 0xdc370843906f1 0x1fc0c380df0e3a 0x7c053841d0216)))) (q (q (q (w 0x6408b816f0106 0x98a01bc003039e 0x8c1598595060a 0xa1414185550bf2) (w 0x172c44d814300fa 0xe4c50d834313aa 0x1c3c3ad877103d2 0x73c01b872b0f72)) (q (w 0xc0b7801f0106 0xea424a4037814e 0x29e23082690c86 0x81c32d847f0941) (w 0x6741d584350432 0x190c19283f108c2 0x17cc4c78803112a 0x1fe40a385a90fe2))) (q (q (w 0x1d7c3ad87530e0a 0x11e206fc29f054e 0x51c2d4818b1006 0xcb40b941178ff2) (w 0x11840ce8479129e 0x1664321867f0232 0x15544c2862f1136 0x45c384411981f2)) (q (w 0x1e1400f80df0216 0x6404181cf0f22 0x2f201bc0370006 0x143429a82850426) (w 0x1c6c00985fd0bbe 0x1f043eb87350ece 0x5c43b040df82de 0x1da40d2826f033a))))) (q (q (q (q (w 0x42e00f875b02d2 0x200c433819d0229 0x5208ac5f90bfa 0x13840c687d10e5e) (w 0x45200ac0bd00d2 0x1ac00a853502d2 0xac400f81190626 0x24341d48030802b)) (q (w 0x7f431786891406 0x1f0c10b80170486 0x54395870f02d2 0x20c0e780df0216) (w 0xdc158801f0032 0xa1200ac00302de 0x17f42ef850d01fa 0x1c6c125801301ba))) (q (q (w 0x1f5c39a87670fca 0x73c0b780830f82 0xd40b18160802f 0xa0404881c9063e) (w 0x2d2a018c2e708d2 0x9bc286849b0462 0x1d840188769022a 0x63426e824b0dce)) (q (w 0x20c3ad87050ec6 0x43c0e7801902de 0xc01b8015002e 0x286c018808a806b) (w 0x275451a80bc80d3 0x108c50d880500d2 0x10c415f85b30726 0x1c72034c01f0872)))) (q (q (q (w 0x286c4ea406b823a 0x1a41c984230772 0x10e403582bf0b66 0x29c21882b1086e) (w 0x7409a4069803e 0xc9455b82970202 0xe4c2aa86f11436 0x10c415f89290062)) (q (w 0x2752035c7b90e56 0x11c098898f029a 0xb7c125806b11e2 0x29c034870f0f7a) (w 0x73c0878017006a 0xdc00f80190106 0x5600a800302de 0x5e00a80030ea9))) (q (q (w 0x1e2409380bb0e11 0x5c158829f0e4a 0x5401b80190f22 0x1f3a00ac0150f0a) (w 0x1bcc166891d0502 0x1942408a1b0bee 0x1e1c38887f9028e 0xa7c07c87b70ee6)) (q (w 0x69a00bc01f0eba 0x2f401ac5350fe6 0x1c440bc87c709c2 0xde3c3875d003e) (w 0x6e41c48501121d 0x26e42578a1b0626 0x1edc37988e10cd2 0x1a638880f9053e)))))))) (q (q (q (q (q (q (w 0xc7c0e485011435 0x21dc4ea86910122 0x1c4403480470262 0xdc477840f0f0e) (w 0x1f343ae829f002e 0x7c00c8083002a 0x4da001c34f0006 0x4c436482e70056)) (q (w 0x18bc2d7817d0ff2 0x1b740da866502de 0x20c0c686bf0d9e 0x2aa410340158006) (w 0xfc423083ab086a 0x225432183250726 0x1fc444c898f1006 0x153c3fc81470b52))) (q (q (w 0x66015805a802f 0x25c141851103b5 0x4c443182c90486 0x6436382090316) (w 0x5400b86c905ce 0x1b2c36786dd0daa 0x20c368818d0d7e 0x97c0b740158006)) (q (w 0x15c40d582cd052a 0x74364826b050e 0x1fe41f981450282 0x226c456817d0302) (w 0x190c32285ff0b5e 0x10dc0ce862b0c9a 0x1b5404180150dbe 0x1b4436586cf0d86)))) (q (q (q (w 0x10c41db40158006 0x20c36481471332 0x2f6400186cf075e 0x1b040758295051e) (w 0x14a00bc1cf0006 0x247435f881308a6 0x1b24402813d0726 0xebc00b811309a6)) (q (w 0x1b2c36786dd0106 0x194414740178006 0xc0e780eb052a 0x11942c385828033) (w 0x134c4028393073e 0x1b7404180170032 0x1d0a00bc0030d96 0xebc2898289142a))) (q (q (w 0x190c47b889b086e 0xac43b4037833a 0x85c36486bf08ba 0x1b7c01b801900fe) (w 0x5407581cf002e 0x1b0c04186d304c2 0x1b2c25686dd0d9e 0x5600186d10d82)) (q (w 0x15e444a830907e1 0x662d480179006 0x1b240b5813b0435 0x1fe41f9801d0262) (w 0x16bc44d818102fa 0x760ce864d0c86 0x92c36b83b717d1 0xa540b7843109ba))))) (q (q (q (q (w 0x1b7404181b50c56 0x1b4c00a86d90d9e 0xae00186d104c2 0x1374125830b0dad) (w 0x5436586d90056 0x8ec322402b8006 0xebc023c437033a 0x1b6436780830da2)) (q (w 0xc36e8513002a 0xac36f86d304c2 0x1b22015c0030d96 0x82408781170062) (w 0x20c0c686bf01c6 0x984369802b0dba 0x92c36086d10d96 0x5436c84dd0dae))) (q (q (w 0x95445340318006 0x1b5c01880eb039e 0x5436c84dd0496 0x1432018c02b0006) (w 0x3a436382090382 0x17fc2d785e10dae 0x1b040ce864d09ba 0x1b6436780830da2)) (q (w 0x1b7c01586cb002a 0xc36980030062 0x354001c0030526 0xae0668be8802b) (w 0xc2978079144d 0x1dc40b3877e8063 0xae01580b080a7 0xb4c25f880f10bd)))) (q (q (q (w 0x2e427686c50636 0xf8c5cd83a10836 0x30f43a282310482 0xac00184a301e6) (w 0x16e00182ab0002 0x1a61d78437088d 0x1ae273821f0991 0xfcc02083170515)) (q (w 0x1fc404a88950c86 0x10600180830b52 0xe4c03d80a90d5d 0x15c203dc7b90e56) (w 0x22b40fb8291051a 0x191418a83170bfe 0x1ec05b8a9d0c9a 0x8940a881430082))) (q (q (w 0xbac03581d703ce 0x2a8c1f183e504ee 0x12a402483110786 0xaac000803d01ea) (w 0xc00582d3142e 0xb52020c7b90e56 0x8c411f84570792 0x13bc062894d0126)) (q (w 0x274129828f0082 0x1a43dd800f015e 0x2cc000800b142e 0x3d402980030556) (w 0x6441b78083007a 0xc4041805300b6 0x3d405980030556 0x56405e400b807a)))))) (q (q (q (q (w 0xc4029805b0016 0x2cc01e80f50106 0xb7a005c0030556 0xba425182db06d2) (w 0x20c2978a970136 0xba018c0030556 0xbe23d802b0496 0xbc16f80690545)) (q (w 0xaac005803100a6 0x401e80f50106 0x5ec3b9400b8006 0x20c0058bb10f6e) (w 0x2e00a803d01ea 0xa644b4814503b9 0x1dd42ff85af0b32 0x18bc3a9876b0e46))) (q (q (w 0xbe07a8665109e 0x165c2be85f503b9 0x26bc2ef85cb0286 0x1dc414c824717e2) (w 0x1cac3dc87850eb6 0x8e2017c0f5005e 0x17f41ec82f90462 0x30f40098b9b04b6)) (q (w 0x1c8c3ba8299083e 0x20c3a987730ed6 0xbca018c00304ce 0x90c24582bd03ce) (w 0x93c165832f0a92 0x22541f883a904b6 0x1fe42d385a910fa 0x3d40418031028e)))) (w 0xc60018267007a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711606407),(1,2031768),(2,783718154584457247),(3,1425561),(4,1728663),(5,6863013037716793450521),(9,71281879755114352782148243267682295833),(10,12282167410),(11,1042382087327481035551121268758),(12,710614156798999121878155976726),(13,12482723873),(14,21467500325092851865503607718925294132320157237270),(15,1491030),(16,1277985),(18,859166961513258265664530341919),(20,14161649810),(21,8523224525002308255878),(22,8523238031401935585344),(23,460568704982101429441232363545),(24,38385231357138795453606501939159490585),(25,128655142805639),(26,4766829299326549916224033975959583),(27,20771641890459601515178760084308377632),(28,136904970133618),(29,1441254145809662008),(30,1523798),(31,29318849468124207614500886),(33,129758144094347),(34,1121525515335442585),(35,2535588437306138365268743164674080),(37,138546787590233),(38,143611321533501596293037899782),(40,9150404801458388541468),(41,5111627768575031486932458081091606),(43,2332739577330310856679650824142879),(44,1135035756072149085),(46,138555109113945),(47,74960115845328837609259038),(48,138550948626493),(49,100615582834826),(50,26296534919090934823247901),(51,704571),(52,2535585955985303265378411156332566),(54,1035930730847658123),(56,842269341948059678),(57,136901747777566),(58,134702724956294),(60,1121530462466408600),(62,6491138682434297600114784385359897),(63,309514329630174497402702463008),(64,29319808829440772280672285),(65,1245273),(66,102814874550419),(67,96720485328872199396990991),(68,515035952750991587235421364366),(73,16712007869),(76,846779546229506194),(79,309512515282083774287235506198),(81,96723400680084068257685536),(82,6957299824448018501093261901553686),(86,102816082534534),(88,127005875363990),(90,7969822200590991827094),(94,1425454),(95,8486524694388450672815),(96,2028471242300489109506482273075206),(97,14564114486),(100,1042415336882693115867868577814),(103,102814874550386),(104,1116995523670524024),(106,16711606386),(108,16980582430),(109,139104597401788),(112,1098999817731268722),(113,127005875363954),(115,1072108970650359255324858507286),(118,127248039242166956353658935),(120,136903694426226),(125,37783211994024354503131168),(129,1121531011953918104),(135,12215058583),(136,1098981675721973874),(139,20106885871129542798751118056910741526),(141,1058448728514551943),(143,139104932790455),(145,9298194897145512566875),(146,16980582616),(147,10469916736),(148,136903694704794),(151,127005875363985),(153,71032878246906568029356166),(157,129205167055002),(158,29319808829438023770046493),(164,10505725098022843752266862011004689251791003705370),(165,1121525514328563887),(170,950371684984184946),(173,136903694704667),(174,134155586969714),(175,86745039725303814443991066),(178,136902889414770),(182,307039356319764441765715181596),(186,64470093344386203849759068954793607185),(187,704545),(191,10268844175),(193,708157924237167049704187617294),(197,164715609117155299606559870824600372985878),(198,3579078226246335963158),(199,15570690193),(200,1058446529491198067),(201,8670807437506735988794),(202,8671010148973494280327),(204,16980181149),(205,450629821410730217863016341519),(206,12987070831177367224352),(207,1135009369000501275),(208,6936818041062914474118),(209,103372307702606537484328982),(211,708172733763010338040922243103),(214,102265050619931),(215,12282175635),(218,344385862230143264171385650368692571340822),(219,64475265903537215234865257121950482464),(221,19647110820264355939172374),(222,100061598179351),(225,9187528014428691398808),(226,849264650346164774728439889952),(229,102814874525843),(230,12550643859),(231,12215058455),(232,136904768413846),(233,10588976087196683132960),(234,15168135282),(238,29233222134314316329594321042099601097795785900042),(239,136904768585881),(240,15705358383),(241,102815746982023),(245,1349350269887736214376939605601358411091664922),(249,299610809168236419676719235094),(253,1053945129424044062),(255,102258876604443),(256,69520097253520947873521686),(257,846779546229506199),(261,1040434330004938867),(264,124257096056946),(270,1058466870925951030),(273,8523418193530180657295),(275,16443170982),(276,8782716688776668839248514517295126),(281,75264192600701245481934963),(282,134705946517679),(290,139102986150002),(292,8523238031402607026330),(293,1425515),(298,12282388594),(300,12550824050),(301,14094377074),(302,14315123814493904920648),(307,16712114290),(308,285857295099459439154265002365190611927062),(309,1751918947952836614),(312,3711990470286728560539865455001631),(313,128655075106870),(317,16443416690),(319,8744806156107557232810),(324,19109802627395240610011181250072821792),(329,10200817688),(334,837755300718526519),(337,138554170458236),(342,11806767454028502065184),(346,136905037242576),(347,128655142739998),(349,1032479775902164654429017956383),(353,19647258430245742634549270),(354,16980549746),(355,3166841946426044148029137236295895989476368410),(364,128658297012282),(365,128658296766492),(367,15705358426),(368,1544764912113598486),(374,136351924822074),(375,136349911810141),(376,96768768688267),(381,47688082829932397421023843468236267546),(384,8486524705383231389871),(387,136904701305007),(398,574474000631317234551666983027),(401,2547993),(403,136355147202680),(407,134154512908402),(408,27808651527870649867649046),(410,34760011924706101771714630),(411,12618392664777339625542),(412,1139539913509134511),(413,129208120270962),(414,15705333875),(421,14564352115),(423,1245217),(424,14094409842),(434,37783211944481459865616416),(436,284755528844466903997535723542),(437,83568923975735),(438,16443203767),(439,15436898419),(440,15435874337),(442,1040450825162916016),(443,29079742750146929419105613692732178458),(445,136352797950119),(446,15705358400),(449,1116994974383554617),(451,139104932823197),(462,71031291808897980798419078),(464,14228791441),(473,136904365793394),(474,3732416480631746550397719739105311),(475,16980345011),(476,15705358366),(485,1589867979603378208),(489,136903292051570),(496,127558181658824),(501,6936818041062914310258),(516,103366643630194),(518,16980476089),(519,15705358432),(527,136904701575282),(528,29319845736440270149992480),(533,139104932946124),(550,129207784300683),(554,737313),(557,134155587002482),(559,15704342561),(565,102816753614962),(567,309519467786282299260091490318),(578,100615582826610),(582,9298212955529789431953),(583,129208120131698),(585,1139531664621789354),(590,8744815151213257777294),(591,76473192157747074961719434),(595,136904701452454),(597,139102986502332),(601,14832705692),(604,136345482371159),(606,299616249703454172813558284317),(609,1540294300385411094),(611,12214255649),(613,614074481251298007577015042080),(616,11141324945),(625,213862125977646),(626,15503646784),(638,584370569400479278338589335584),(642,76169041516306536333656090),(644,16912195614),(645,103368765905210991870140441),(647,1062978719843836079),(651,138555109081181),(653,37782510941170765541007391),(666,96722736381154319414001696),(673,16643981345),(694,15237573608169932406810),(700,3449143),(704,12987052816778924843040),(719,3416349),(725,10201784459),(726,12655029420256261439520),(727,3547423),(728,15237960912789815353375),(731,100617059246218),(733,6457108103609828458526),(740,136351656124446),(741,3383607),(745,842274297670353043),(752,3547447),(754,1040455772025577647),(758,12765664862997775466522),(759,96718677800160054364004384),(760,2398324453952576544793),(767,3547457),(769,124829265630550321422589974),(772,16979525662),(776,1035927976699158551),(782,15839133841),(785,846779546028187787),(789,284755528881373903497283764246),(793,3383643),(804,127005405601927),(805,37783211917454912755327005),(810,102816619372694),(818,12618090910408166268950),(820,86441553801710807428620317),(840,127008761045127),(866,136904701657289),(930,136904701575352),(935,842273747042017419),(1016,3383583),(1019,1062963873014177935),(1020,10551947470165694996502),(1025,3449209),(1026,71334297747781722267123744),(1029,837722313356206107),(1036,3088695),(1037,284753715345052483775252078606),(1044,1058448728514674830),(1046,828762948495417479),(1049,86441553801713007995387935),(1050,708131022280062442320593084447),(1057,136905641001160),(1062,12685074598),(1063,284753715345052498618726211606),(1065,37781330205425513064038426),(1067,139103993397456),(1068,1044962122311065775),(1070,139103993348298),(1075,3514721),(1079,29319845686869884500394006),(1083,102814874558598),(1098,3449175),(1100,26599578080260235488083990),(1101,3383639),(1108,136351656386614),(1110,3416445),(1111,136351656443961),(1116,103366643826827),(1117,842269349062525062),(1122,3416411),(1124,34760011924706101771681818),(1125,1135044010932404326),(1129,1040432130981970062),(1130,1035891143059628115),(1135,842269348726947979),(1136,85768349671451),(1144,16912711773),(1151,12550873242),(1166,1736913),(1175,96218677125259),(1180,139104932823228),(1182,1396207697464320022),(1184,15503999177),(1187,1117022465396703432),(1190,16712007896),(1204,10551929440923711389721),(1209,27808651491856696322809878),(1227,1562802403186245664),(1228,29319845736440270149648410),(1230,1441249191900184608),(1231,1135043453593067613),(1233,34760011924705551143452694),(1236,9335174018565091754189),(1243,26599578134303431016497166),(1244,26599578080272879938953242),(1254,8486439133692984148102),(1258,10551929453568162258970),(1267,12765561280205473407007),(1281,12618009843415447429145),(1291,15772434637),(1295,1288114707726852118),(1298,12765709898993713274909),(1299,16980467932),(1300,35063091961364546388115530),(1303,14564352146),(1307,139103053611165),(1310,57128644878783260614418486),(1319,309514329630174497402702397472),(1333,12550750362),(1338,4612122915974116933661),(1340,1135035764461666505),(1344,139104597278925),(1349,1058448728716075162),(1350,136903761952921),(1351,16711999704),(1355,139104932921527),(1356,139104597278907),(1357,139104932823227),(1367,616563959642325039907743424544),(1372,1121530462130856089),(1382,100617260572822),(1400,102816082509963),(1402,139103993274572),(1403,138544975421470),(1405,299610809352780439751368302624),(1414,96218677125262),(1426,11437499272096421175334),(1430,136904701657254),(1432,15975272211238770434074),(1434,12617969311018801094687),(1435,1179681),(1440,284755528881373903497283764250),(1444,14564352155),(1449,12550873258),(1453,6715317457704702402614),(1455,9297978721614351261750),(1457,1058470170803527855),(1485,14564303000),(1505,9150404784419448447030),(1528,11437499272096421175318),(1529,139100771729562),(1531,1121523315976356014),(1533,100065758928919),(1538,15570698385),(1556,1040455770549117094),(1557,15705358422),(1566,136905574113464),(1568,11437274089915626496022),(1570,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xfc400681f90149 0x30f412d83a9145e 0x1e143ad8299083e 0xe413380f50062) (w 0x20c01e800b005e 0xea44db40318006 0x30f414c825b0336 0x2f412587630f1a)) (q (w 0x99c07a80390062 0x20c01e800b005e 0x24f407340318006 0x4c32685df0083) (w 0x1dd40c9829908c2 0x1dcc16c876b0e46 0x4e01e80f50ea6 0x30a024c2010f0d))) (q (q (w 0xcbc2a582431882 0x22541f883a904b6 0xc13380830af2 0x3d43fc801280b7) (w 0xc8c0ee4013807a 0x1d6c3b8836b00fa 0x25a4027872b0f72 0x1d4a027c0f50302)) (q (w 0x13c3fc8013010e 0x16c2fc85a90302 0xbc07a80310092 0x2e041803d0016) (w 0xc155836d1879 0x11342e9800e8027 0x1eb427080bd03de 0xbe0008c2b0556)))) (q (q (q (w 0xb6c16f8369081d 0x43406581cb073a 0xaac128828f0b56 0xbc00180010106) (w 0x18aa018c00306de 0x1f1c3dd842b0246 0x2f40f084e1142e 0xbc07a80310093)) (q (w 0x4c1b780030106 0x142c29a402f8016 0x1fc444a85f50986 0x52c06181a70b52) (w 0x7c00580030106 0x1d12018c02f17f6 0x35a027cc3d0206 0xd2c20d83e504ae))) (q (q (w 0xc0948af1001e 0xc4c251823280d7 0x1b1403581311132 0xc0418031067a) (w 0xbc0878bfb003e 0xad2035c00b0416 0x13c1c28b530982 0xc25184a7092e)) (q (w 0x301440d86ae809f 0x17c41188215046e 0x30c02781b9000a 0x20c2518bf7129a) (w 0xbc00f800b0006 0xc5fb833d017a 0xa8a002c06b005e 0x18ac21884371536))))) (q (q (q (q (w 0x20c01882df081e 0x2fec00f800b0006 0xdbc0248005005e 0x7c0018083000a) (w 0x1522002c02f17f6 0x4a447f83d90386 0x18bc2d789690262 0x99c1e983a907e2)) (q (w 0x2fec00f80030106 0xbe002800b002a 0x11b45458b490295 0x2c12c83d30766) (w 0xc60178003000a 0xea42fc8087136d 0x541e9805b0ec2 0x1eb407a80030106))) (q (q (w 0x13843c580bd09c2 0x2c0178031017a 0x3642844005800a 0x1c44380824b0512) (w 0x4155802a8017 0x1cc5f887068003 0x280c315862f0bc2 0x438281cf0532)) (q (w 0xebc388847b0016 0x20c384870f0e1a 0x1c1a005c0050006 0x22b45b1826b036e) (w 0x3dc1a480550bfe 0x2664326864501de 0x14240ce862b0842 0x138405e80d90e3a)))) (q (q (q (w 0x1c2438a83af0772 0x1c4438687130e02 0x20c005836f0e1e 0x592005c0050006) (w 0xae49c82671502 0xac06d826d00f1 0x191a015c00304ce 0x1c740e7819d00b6)) (q (w 0x1c4404180d9002a 0x2c387870d0006 0x161a780050e12 0x18aa005c0530ee5) (w 0x1b7a017c71115ee 0x2a5c05e86c90a36 0x1b0400180010026 0x1b7a000c0050da2))) (q (q (w 0x18ac21884371272 0xc0498001039e 0x20c00286d10d9e 0x1b2c36980030946) (w 0x73a000c0050526 0x4e00180eb03a2 0xd240a38b630d91 0x1b7a018c4211332)) (q (w 0xc450b84370856 0x138426e80bd0db2 0xebc36086d30006 0xdbc04186cf0da2) (w 0x1414980010dae 0xd5c18d83908003 0x3420d891d00ee 0xea451783d9136e)))))) (q (q (q (q (q (w 0x4c61e8b9b04b6 0x1b041338039083e 0x1414986cf0106 0xe00184a30002) (w 0x1b6400e802b0dbd 0x5436381cf09ba 0x414986d30106 0x1b3c00186d70da2)) (q (w 0x69a000c0050d82 0x202c3db40038032 0x4e2fa80a2800b 0x401e80630ca9) (w 0x660c885b6802b 0x2a00ec001000e 0x237c2af803d05da 0x16dc113884d01d6))) (q (q (w 0x30a41c784e70162 0x7419e88590bca 0xae0008007038e 0xdc08281b50efd) (w 0x1dac39183830ea6 0x7c3b882ed0efa 0xdc218821c8063 0x12b43ad87210512)) (q (w 0x41400140398802 0x16a444a84c28007 0xe08281a70006 0x10c451e84930ed1) (w 0x1d6c3908289006e 0x7bc06884010006 0x400384ad0062 0xc6015801f08f6)))) (q (q (q (w 0x1d4c08281b50015 0xbb43be876b0706 0xcc2005c01f0ee2 0x126098814f05de) (w 0x1bf44cf81390661 0x95c024808517e6 0x4141d780d11176 0x1c45484b90802)) (q (w 0x682024c01f0002 0x18bc02885af143e 0x7c33281b5031a 0x53c5ad8998809f) (w 0x14e12b8bf30262 0x188c5a981a90169 0x3c45d892f1172 0xb9402780eb00a6))) (q (q (w 0xcf4348800b0092 0x1d9c00080070062 0x1d6c1d780c30eaa 0x11a027c02b003e) (w 0x13c3b440479786 0x1d6c3b183af008e 0x1a440058049003e 0x40038031067a)) (q (w 0x5c0d1404f8056 0x127c5354017912a 0x1184098843115e2 0xb942d4864702fa) (w 0x225400b84c280a7 0x23c4042800e802f 0x2bc4323846100a6 0x1c2d4817d0262))))) (q (q (q (q (w 0x41400b805b8002 0x1a4400f8049009e 0x40038031067a 0x2015c02b0016) (w 0x214c02e40198032 0x89c42681e70abe 0x139c1c7823111a6 0xcf442c85e51852)) (q (w 0x1c0e384e50032 0x19c25c81470002 0xfcc2d687c28063 0x3ac2af884f0093) (w 0x8c40588227109a 0x179461484e70626 0x19c00c833d10b2 0x1c2728031038e))) (q (q (w 0x97419840198002 0x4141d781470fae 0x22a425c840107fe 0xe43b3403180ce) (w 0x17bc05187c28073 0x5c3e087850bf2 0x13e0338105109e 0x12b427180310072)) (q (w 0x11ec0008007041a 0xc6015801900ce 0xebc41980c90b51 0x22a425c8105048e) (w 0x6643b4403980ce 0xebc09e80470dce 0x1f0a023c75b0ec6 0xa6c2f7803b0332)))) (q (q (q (w 0x5c3e087850bf2 0xac40238105109e 0xcf401c894100ce 0x5e01580190062) (w 0x91c1d7846700ad 0x83445484b90072 0x660338001000e 0x1dcc00288530f9d)) (q (w 0x89c42681ed0abe 0x234c27381e70b6e 0x1794614838f0462 0x71c00e833d10b2) (w 0x213a015c001000e 0x12b401a87730032 0x4143db8001000e 0xcc200cc7a90eba))) (q (q (w 0x66425588e10862 0x1bca018c7b705ca 0x1f3c289864b015a 0xebc00080070062) (w 0x1ea43ae81050f6e 0x1dcc01c884e8063 0xcf434889410062 0x1d7445781050032)) (q (w 0x1f343db87870056 0x400380170f52 0x40228a8e802f 0xe1a015c0170033) (w 0x30c5474031946e 0xe65478016806b 0x2a3426c805b0efd 0xe4c1fb8001056a))))))) (q (q (q (q (q (q (w 0x225421b864308ca 0xfdc332862b1136 0x41419e86910072 0xc1c00f802b006a) (w 0xe60008007002e 0x16c1898895066d 0x128c547849107ee 0xcf434880390ee2)) (q (w 0x7c0158035020a 0x40038017060e 0x26e4098831c8073 0x105418983750126) (w 0x128c547849107ee 0x7c01a80390ee6 0xac19e86c5060e 0xd600b8001000e))) (q (q (w 0x41412382e1066d 0x6e41fb80c30626 0x128c5968a8f0922 0x7c015833d006a) (w 0x40038017060e 0x10c45138508802f 0x1c0423d84ad0512 0x1c4438684010e1e)) (q (w 0x4242dd402b802e 0x1c1c00081c703f6 0x12440768646806b 0x12f421c83130b02) (w 0xe405686e08073 0x1c3438380350e0a 0xd619e86910e1e 0x8c452781990e39)))) (q (q (q (w 0x150440c8b248073 0x12442e487050936 0x30a41bd81b9056e 0xd409e86e10072) (w 0x1004015833d1282 0x1c2400080070e36 0x1c3438783af0e22 0xd600c802b802e)) (q (w 0x3fc08380550099 0x232419a8a75155e 0x8c4284871d005e 0xdd448e89a90626) (w 0x30c54683e10922 0x128c15b83f7082a 0xcf43628b2d151e 0x1c34387802b006a))) (q (q (w 0x5c38087090e22 0x21dc09d40178002 0x840008007032a 0xaf2015c017166e) (w 0x3240f3802f8bce 0x15c1a48467099a 0x41401282470bda 0x115426383af028e)) (q (w 0x12b4015801b025e 0x5dc0008007041a 0xae00b8543166e 0x1c26888770491) (w 0x12ec01740358002 0x9412385ed0192 0x41401a801b028e 0x1a4422a84c7075e))))) (q (q (q (q (w 0xac22f833d025e 0x5dc00080070a86 0x6e00b8b370042 0x1c00d84a3031d) (w 0x6e00b8b370002 0x1874586837b0939 0x23411f83a309a2 0x2cdc012c001000e)) (q (w 0x7e200cc019002e 0x23411580ab00de 0x1c400c823f0746 0x8459b801b0e12) (w 0x40038017030a 0x5600a801e802f 0x77c2a584a91085 0x660008a8d055e))) (q (q (w 0xdc1b282d30e49 0x1c5200dc4010a26 0x28a44d189730906 0x13f43e0402b875e) (w 0x132c01587850972 0x36c096851101d6 0x12cc20682e901ca 0x251c51383450862)) (q (w 0xe0457a842b10ae 0x285c269885d0692 0x5c1b7844d002a 0xae00e8001000e) (w 0x1a2005c00b0e0d 0x100402e871b020a 0x2d7c4cc402f9152 0x1c7201ac147009e)))) (q (q (q (w 0xd4380871b006e 0xbe25683af005e 0x1c3c25c804f0eb5 0x113400a800b005e) (w 0x4003801706de 0x522005c02b003a 0x64005402b848e 0x2e00b836f142e)) (q (w 0x1dcc3ae83af0055 0x1edc38880050f8e 0x54256820d0016 0x1c00b836f089a) (w 0x2d02005c01d0002 0xc38787110a12 0x39409683f70186 0x78c08d802701a2))) (q (q (w 0x4cc41481df0262 0x2d4c1c6827f14d6 0x7bc5b1850f0672 0x285c00a801d0016) (w 0xdbc0008007089a 0xedc5664003802e 0x2b341db87e08017 0x26640758431086e)) (q (w 0x560a38001109e 0x47c465843704e1 0xfdc20087df0a9a 0x23543bb82a9002a) (w 0x438a878b0f76 0x3ac0054015807a 0x266442782a30862 0xebc00084010036)))))) (q (q (q (q (q (w 0x164138400b828e 0x1be200dc2df0546 0x12a41fb8199027a 0x1f9400d8a97024a) (w 0xb6416f83af0016 0x5426e837d0772 0x103c01e8003002e 0x342005c003002e)) (q (w 0x2ae200ac00f03da 0xfdc200801500ea 0x5600086550212 0xda40f6874f05b5) (w 0x42400a82df001e 0x30ac019865501d6 0x2c2078001000e 0x9ca005c003002e))) (q (q (w 0x561dc8611020a 0x10041518125064d 0x54427806907ee 0x7c16c82df0772) (w 0x103c0058003002e 0xcc200dc003002e 0x494151843702b6 0x6c1fb8401064e)) (q (w 0xebc00a83b9081e 0x7c00b800305be 0x14c151401d8016 0x18ac3328437112a) (w 0xb7c1dc8015003a 0x2c00f801b081e 0xc00b8001000e 0x22400681f88007)))) (q (q (q (w 0x2e0008b0d0746 0x2cdc50b80190049 0x36001801706de 0x3422f84dd06e1) (w 0x1dfa001c003002e 0x363e187691066 0x3c200ac00301c5 0x1ba43be808107ee)) (q (w 0x1dcc3b88753053a 0x5e01e80030002 0xddc17d80770305 0x1b9c45482d10872) (w 0x4003875f0e42 0x45a00dc1ad007a 0x41402886fd0802 0x6c43eb82c6803b))) (q (q (w 0xfc14d82f710de 0x19416884390102 0x1fc42cf85f5003a 0x6c08289d50b4e) (w 0x6e0d6803d0006 0x415782671879 0xa6c032401d8006 0x9e3ad86f10f82)) (q (w 0x1d7445780650de5 0x6e01e80270036 0x1c00a8017003a 0x9e00181270002) (w 0x18417885f51339 0x5f416281f10fe2 0x24197846d001e 0x954108882d01d6))))) (q (q (q (q (w 0x415481af090a 0x400381ad0006 0xd4c3fb83908057 0xc4c48e8c4509aa) (w 0x2a340ae89b908da 0x99c1fb80c3082a 0x1c00b801b01e2 0xac0d6803d0002)) (q (w 0x5e0018127004e 0x6e0008015000d 0x1dc417680fb0efd 0xb4c02e40278ee6) (w 0xae0a383b51132 0xae01584b90091 0x1e1c0ff81f30f21 0xe42015c03d0056))) (q (q (w 0x9c015831309d2 0x133c1188511058a 0xd540f882f1065e 0x242368043011e) (w 0x844416800f01d6 0xaa40d7848504aa 0x6c00080070006 0x3a00dc00301aa)) (q (w 0x285c348894102aa 0xc19d848f089a 0x193410f8228801f 0x12942c0849709e6) (w 0x664218831b073e 0x9e0828003048a 0x67413485b10c85 0xc013877f086e)))) (q (q (q (w 0xae01e81050efa 0xaa017c5e10081 0x1d4c3b5838305da 0x6c00080070ee6) (w 0x88c1c8402b802e 0x12944f384970692 0x10c422d831b073e 0xc12282c50332)) (q (w 0xd616982ba8067 0x169c462803300ba 0x1c00188a9106a 0x10c44cb40378002) (w 0xe600182450066 0x11bc169807706ed 0x1c00187ed0a2e 0x3201dc1470002))) (q (q (w 0x193432285af006a 0x62a006c03d0006 0x1da43ec81050536 0xec0068035833a) (w 0x400380370072 0xde0a3803d0006 0xe4321819d0f25 0x1e4441984010fe2)) (q (w 0x400380370eaa 0x74c4194037807a 0x1e4c3aa8791086e 0x1f3c46280328073) (w 0x414419809f0b4e 0xdc3c3875d115e 0xce01e8001000e 0x20d416982bb0b4d)))))))) (q (q (q (q (q (q (w 0xde00188a900ba 0x3401b80350075 0xe40a3803d0006 0xcc015400d807a) (w 0x302015c0170036 0xa1423283250046 0x172c43383f3166a 0x17f40e284450286)) (q (w 0x17bc57d82c30bea 0x1f0a011c29b05a6 0x12e414d8023004e 0x1d6c0de87710f82) (w 0x1e1439587b90f6e 0x5c00080070056 0x116a013c01b007a 0x91416280db08da))) (q (q (w 0x1602015c00305d2 0x18bc3268b350846 0xbb408281eb005e 0x1dac3ba877d0706) (w 0x1c00187730ea6 0x32019c03d0002 0xcc01380170056 0x4c3e7400d8036)) (q (w 0x414419809f0fe2 0x1d7445787cd081e 0xf4019800d0f0e 0x5b2006c0270036) (w 0x11942c08325078e 0x18bc32683f3166a 0x12e414d8023005e 0x1d6c0de87710f82)))) (q (q (q (w 0x1e1439587b90f6e 0xf40008007001a 0x3600d801702ae 0xd4c32182210c05) (w 0x11b40ce8301188a 0xfdc0ae877f0736 0x3c4133802b0032 0xf43b880030002)) (q (w 0x7401e8753020a 0x4e00080070ee6 0x141200cc01d0019 0x9ac0ba40239372) (w 0x67c39587b90d5e 0x7fc0a38143027e 0xc4c0088023000a 0x8fc1108391139a))) (q (q (w 0x24740f384f10462 0x11b4622835309aa 0x1054546815d0062 0x3c413383f7082e) (w 0xc01e8001000e 0x6c00680190026 0x940054005802e 0x840c28001000e)) (q (w 0x4005cb3702fe 0x4600e800d800a 0x5741d0823f0601 0x3540788267082a) (w 0x44009c0030002 0x1c0028b37001a 0x10e402f40058002 0x36388870905a2))))) (q (q (q (q (w 0xe7c23083cb09e5 0x9140cc8431094a 0x1fc38e800d0dc2 0x1c00180150b92) (w 0x1c6c20087090002 0xf4383870f0e22 0x3ec38e4011800a 0xcbc2678511058a)) (q (w 0x16dc004846d0086 0x6bc24282550422 0x100438780030002 0xee200bc71b007a) (w 0x1c7416282e901b6 0x1724006807f0dc2 0x40038011002e 0x1c1c38787090006))) (q (q (w 0x1c4401e871b0802 0x2e000800b000a 0x8c4527400d803a 0x182448e871d0602) (w 0x99c1fb841502ba 0x1c3c00080d501e2 0x1c00680030a6e 0x1c1c38887090002)) (q (w 0x4a002c00b000a 0x2c0028b37001a 0x202002c001000e 0x1da437f87ed0096) (w 0xb140708a988017 0x19a2006c00305ca 0x1f9416e813902be 0x100402e871b0dfa)))) (q (q (q (w 0x23c400f84b91152 0x2c51280508023 0xd4402f82f50752 0x49c010801f059a) (w 0x284246400b8006 0x1064095812d0352 0x44413d891d14f2 0x102404c8203018e)) (q (w 0x3c2358259002a 0x1c0018005001a 0x2cd43ad40138002 0xd44005805f0752) (w 0x226c3198013059a 0x118432686430bfe 0x5400f800f0022 0x3447881270042))) (q (q (w 0x400380050006 0x1c6c598863a8017 0x12e44548401085a 0x14ec3e0400f803e) (w 0x191c3198803085a 0x3e00784610c86 0x19fc3ad856d0ed1 0x1004402853b0536)) (q (w 0xcbc288800f0a2e 0xe441a483570052 0x139c275849b166e 0x19240e48497047e) (w 0xfac098831f0122 0xb419d80cf0c46 0x9640e6800d05c6 0x1400a801f03aa)))))) (q (q (q (w 0x400380030016 0x3600180ce8017 0x3c2005c01d0015 0x41e981cd145e) (w 0x1954036400f8006 0xcbc069800902a6 0x96423682351516 0x1c001800103aa)) (q (w 0x2c004c0050002 0x96417180be8023 0x4400bc00303aa 0x400380050016) (w 0x4c15687cc8017 0x1fc42fa8787003a 0x543ae86f30cd2 0x1c01087110f6e))) (q (q (w 0x4600587a90002 0x8c411f8b370375 0xfac09888af0c92 0x1e1c171800d001e) (w 0xc00a875d020a 0x1ea40008007000a 0xe008800b0e22 0x5c00240098012)) (w 0xc0048001000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h90 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076273 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1087 18),Z2229,Z3620⟩,⟨Z317,(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),Z3859⟩,⟨Z529,(R u34 (R u1 Z1669 1) 34),Z2946,(R Z3961 u79 79)⟩,⟨(R (R Z749 u31 31) u47 47),(R u111 (R u103 Z1986 103) 111),Z3341,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1158,Z2281,Z3697⟩,⟨Z396,Z1411,(R Z2670 u56 56),Z3898⟩,⟨Z600,(R (R Z1796 u97 97) u107 107),Z2992,Z3983⟩,⟨Z793,(R u103 Z2044 103),Z3456,Z4097⟩⟩,⟨⟨Z172,(R (R (R Z1229 u84 84) u86 86) u96 96),Z2341,Z3756⟩,⟨(R u1 Z424 1),Z1481,Z2733,(R Z3919 u79 79)⟩,⟨Z631,(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),(R Z4023 u107 107)⟩,⟨Z940,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3512,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1277,(R (R Z2458 u47 47) u64 64),Z3813⟩,⟨Z486,(R Z1525 u26 26),(R u63 (R u55 Z2824 55) 63),(R Z3940 u79 79)⟩,⟨Z697,(R u34 Z1912 34),(R (R Z3226 u125 125) u128 128),Z4044⟩,⟨(R u18 Z984 18),(R u98 Z2154 98),Z3579,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z1094 18),Z2233,Z3637⟩,⟨Z332,Z1370,Z2623,Z3864⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),(R (R Z3966 u79 79) u96 96)⟩,⟨Z779,(R u111 (R u103 Z1993 103) 111),Z3385,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1178 u119 119),(R Z2298 u47 47),Z3718⟩,⟨Z402,(R u90 Z1423 90),(R u120 Z2690 120),(R Z3903 u96 96)⟩,⟨Z613,(R u34 Z1810 34),(R u90 Z2998 90),(R Z3995 u107 107)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2064,Z3463,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1251,Z2345,Z3762⟩,⟨(R u65 Z441 65),(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3924⟩,⟨Z638,Z1852,(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨Z962,(R u34 Z2125 34),Z3539,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1322 82) 90),Z2511,Z3823⟩,⟨(R u90 Z501 90),(R u90 Z1545 90),(R u120 Z2901 120),Z3945⟩,⟨Z704,(R u34 Z1922 34),Z3317,Z4049⟩,⟨Z1037,(R u98 Z2163 98),Z3594,Z4165⟩⟩⟩,⟨⟨⟨Z88,Z1135,Z2242,Z3644⟩,⟨(R u103 Z345 103),(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R (R Z563 u79 79) u107 107),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2965,(R (R Z3972 u79 79) u112 112)⟩,⟨Z783,(R (R u103 Z2007 103) u119 119),Z3420,(R Z4077 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2329,Z3730⟩,⟨(R u1 Z408 1),Z1447,(R u55 Z2703 55),(R Z3909 u112 112)⟩,⟨Z618,(R u34 Z1814 34),(R u90 Z3007 90),Z4007⟩,⟨(R u18 (R u1 Z838 1) 18),Z2077,Z3488,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1262 90),Z2355,Z3767⟩,⟨(R u65 Z449 65),Z1503,(R Z2776 u56 56),(R Z3930 u109 109)⟩,⟨Z652,(R Z1875 u39 39),Z3196,Z4033⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2132 34),Z3553,Z4141⟩⟩,⟨⟨Z288,(R u90 (R u82 Z1329 82) 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3835⟩,⟨Z517,Z1623,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3951 u109 109)⟩,⟨Z718,(R u98 Z1938 98),Z3323,(R Z4055 u109 109)⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),Z3603,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u55 Z1145 55),(R (R Z2270 u107 107) u112 112),Z3670⟩,⟨Z374,Z1400,(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨Z590,(R Z1769 u39 39),Z2977,(R Z3978 u79 79)⟩,⟨Z787,(R (R Z2034 u39 39) u56 56),Z3439,(R Z4085 u112 112)⟩⟩,⟨⟨Z158,Z1196,Z2333,Z3739⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R u55 Z2713 55),Z3915⟩,⟨Z622,(R u98 Z1828 98),Z3087,Z4017⟩,⟨Z917,Z2089,Z3495,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1268 90),(R (R Z2377 u109 109) u112 112),Z3794⟩,⟨Z460,Z1514,(R u120 Z2793 120),Z3935⟩,⟨Z674,Z1905,(R (R Z3201 u61 61) u64 64),(R Z4039 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3572,Z4151⟩⟩,⟨⟨Z302,Z1341,(R u34 (R u18 Z2561 18) 34),Z3848⟩,⟨Z522,(R (R Z1631 u31 31) u64 64),(R (R Z2933 u59 59) u61 61),Z3956⟩,⟨Z723,(R u98 Z1948 98),Z3333,Z4060⟩,⟨(R (R Z1074 u81 81) u86 86),Z2224,Z3616,(R (R Z1074 u81 81) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1088 18),Z2230,Z3632⟩,⟨(R Z323 u39 39),(R (R Z1364 u31 31) u59 59),(R u55 Z2606 55),Z3860⟩,⟨Z530,(R u34 Z1714 34),Z2947,(R Z3963 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1988 103),Z3351,(R (R Z4068 u96 96) u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1161,Z2283,Z3703⟩,⟨Z398,Z1412,(R u120 Z2678 120),Z3900⟩,⟨Z609,Z1799,Z2994,Z3985⟩,⟨Z796,(R u120 (R u103 Z2047 103) 120),Z3458,Z4099⟩⟩,⟨⟨Z176,Z1235,Z2342,Z3758⟩,⟨(R u1 Z426 1),Z1490,Z2736,Z3920⟩,⟨Z632,(R u98 Z1840 98),Z3111,(R Z4024 u109 109)⟩,⟨Z941,Z2117,Z3521,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z233 65),Z1280,(R (R Z2459 u47 47) u64 64),Z3816⟩,⟨(R u90 Z488 90),(R u90 Z1532 90),(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3941⟩,⟨Z698,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),Z4045⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3589,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1095 18),Z2235,Z3639⟩,⟨(R u103 Z333 103),Z1381,Z2624,Z3866⟩,⟨Z546,(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z3967 u79 79)⟩,⟨Z780,(R u111 (R u103 Z1995 103) 111),Z3395,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3719⟩,⟨Z403,(R u90 Z1424 90),(R (R Z2697 u84 84) u114 114),Z3904⟩,⟨Z614,(R u34 Z1811 34),(R u90 Z3001 90),(R Z3997 u109 109)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2065,Z3464,(R Z4116 u107 107)⟩⟩,⟨⟨Z194,(R Z1256 u26 26),Z2348,Z3763⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨Z639,Z1860,(R (R Z3120 u123 123) u128 128),Z4029⟩,⟨Z963,(R u34 Z2126 34),Z3540,(R Z4138 u112 112)⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1323 82) 90),Z2525,Z3824⟩,⟨Z512,(R (R Z1550 u86 86) u96 96),(R u120 Z2904 120),(R Z3946 u96 96)⟩,⟨Z706,(R u34 Z1923 34),Z3318,(R Z4050 u96 96)⟩,⟨Z1046,Z2166,Z3595,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u55 Z1136 55),Z2247,Z3649⟩,⟨Z353,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R (R Z564 u79 79) u107 107),Z1746,Z2966,(R Z3973 u79 79)⟩,⟨Z784,Z2011,Z3432,(R Z4078 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z1184,Z2330,Z3733⟩,⟨(R u1 Z411 1),Z1453,(R u55 Z2704 55),Z3910⟩,⟨Z619,(R u34 Z1815 34),(R u90 Z3010 90),Z4011⟩,⟨(R u18 (R u1 Z840 1) 18),Z2080,Z3489,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1264 90),Z2374,Z3773⟩,⟨(R u65 Z450 65),Z1504,(R u120 Z2781 120),(R Z3931 u112 112)⟩,⟨(R (R Z666 u79 79) u109 109),(R u103 Z1881 103),(R (R Z3198 u61 61) u64 64),Z4034⟩,⟨(R (R Z967 u81 81) u84 84),(R u34 Z2134 34),Z3559,Z4143⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 (R u82 Z1332 82) 90),(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z518,(R (R Z1628 u31 31) u64 64),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R Z3952 u112 112)⟩,⟨Z719,(R u98 Z1942 98),Z3325,(R Z4056 u112 112)⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),Z3613,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1148 55),(R (R Z2271 u107 107) u112 112),Z3690⟩,⟨Z377,Z1401,Z2647,Z3881⟩,⟨Z591,(R u103 Z1778 103),(R Z2989 u26 26),(R Z3979 u79 79)⟩,⟨Z789,(R u120 (R u103 Z2040 103) 120),Z3445,Z4087⟩⟩,⟨⟨Z160,Z1199,Z2335,Z3741⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R u55 Z2716 55),Z3916⟩,⟨Z625,(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z4018⟩,⟨Z926,Z2100,Z3496,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u90 Z1271 90),(R (R Z2378 u109 109) u112 112),Z3799⟩,⟨Z472,Z1515,(R (R Z2804 u86 86) u114 114),Z3937⟩,⟨Z681,(R u34 Z1906 34),Z3223,(R Z4040 u109 109)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3574,Z4153⟩⟩,⟨⟨Z305,Z1343,Z2594,Z3849⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),(R (R Z2934 u59 59) u61 61),Z3958⟩,⟨Z735,(R u98 Z1949 98),Z3335,Z4062⟩,⟨(R u18 Z1077 18),Z2226,Z3617,(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z1089 18),Z2231,Z3633⟩,⟨Z329,(R (R Z1366 u31 31) u59 59),(R u55 Z2607 55),Z3861⟩,⟨Z531,(R u34 Z1715 34),Z2958,(R Z3964 u79 79)⟩,⟨Z777,(R u111 (R u103 Z1989 103) 111),Z3355,(R (R Z4069 u96 96) u109 109)⟩⟩,⟨⟨(R u65 Z116 65),Z1167,Z2285,Z3706⟩,⟨Z399,Z1413,(R u120 Z2679 120),Z3901⟩,⟨Z610,(R u34 Z1800 34),(R u90 Z2995 90),(R Z3987 u96 96)⟩,⟨Z797,(R u120 Z2053 120),Z3460,Z4101⟩⟩,⟨⟨Z185,Z1247,Z2343,Z3759⟩,⟨(R u65 Z434 65),(R (R Z1495 u95 95) u125 125),Z2745,Z3922⟩,⟨Z633,(R u98 Z1841 98),Z3113,(R Z4025 u112 112)⟩,⟨Z960,(R u34 Z2119 34),Z3524,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1316 82) 90),(R (R Z2460 u47 47) u64 64),Z3818⟩,⟨(R u90 Z497 90),(R u90 Z1533 90),(R u120 Z2897 120),Z3943⟩,⟨Z700,(R u34 Z1917 34),(R Z3228 u125 125),Z4047⟩,⟨Z995,(R u98 Z2158 98),Z3591,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,Z2236,Z3641⟩,⟨(R u103 Z336 103),(R (R Z1389 u95 95) u123 123),Z2630,Z3868⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1736 98),(R Z2962 u123 123),(R (R Z3970 u79 79) u107 107)⟩,⟨Z781,(R u111 (R u103 Z1999 103) 111),Z3412,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3722⟩,⟨Z404,Z1430,Z2700,(R Z3907 u107 107)⟩,⟨Z615,(R u34 Z1812 34),Z3003,(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2070,Z3465,(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1259 u26 26),Z2349,Z3764⟩,⟨(R u65 Z446 65),Z1500,(R (R Z2752 u119 119) u125 125),Z3926⟩,⟨Z643,Z1861,(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2128 34),Z3543,(R Z4139 u112 112)⟩⟩,⟨⟨Z262,(R u90 (R u82 Z1325 82) 90),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3830⟩,⟨Z513,Z1617,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3947⟩,⟨Z711,(R u98 Z1936 98),Z3319,Z4051⟩,⟨Z1063,Z2174,Z3596,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u55 Z1139 55),Z2265,Z3651⟩,⟨Z357,Z1394,(R Z2643 u119 119),Z3876⟩,⟨Z565,Z1754,Z2968,(R Z3975 u79 79)⟩,⟨Z785,Z2026,Z3434,(R Z4081 u107 107)⟩⟩,⟨⟨Z139,Z1187,Z2331,Z3735⟩,⟨(R u1 Z414 1),(R Z1468 u31 31),Z2706,Z3912⟩,⟨Z620,(R u98 Z1826 98),(R Z3012 u114 114),Z4013⟩,⟨(R u18 Z896 18),Z2086,Z3491,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1265 90),Z2375,Z3774⟩,⟨(R u65 Z452 65),Z1509,(R u120 Z2782 120),Z3932⟩,⟨(R (R Z670 u79 79) u109 109),(R u103 Z1894 103),(R (R Z3199 u61 61) u64 64),(R Z4035 u96 96)⟩,⟨(R u18 Z971 18),(R u34 Z2135 34),Z3560,Z4147⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 (R u82 Z1334 82) 90),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z519,(R (R Z1629 u31 31) u64 64),Z2912,Z3953⟩,⟨Z720,(R u98 Z1943 98),Z3327,Z4057⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2196 u47 47) u59 59),Z3614,(R (R Z1070 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1150 u31 31),(R (R Z2272 u107 107) u112 112),Z3691⟩,⟨Z378,Z1403,Z2655,Z3896⟩,⟨Z597,(R u103 Z1779 103),(R Z2990 u26 26),(R Z3980 u79 79)⟩,⟨Z791,(R u103 Z2041 103),Z3449,Z4091⟩⟩,⟨⟨(R Z164 u2 2),(R Z1205 u56 56),Z2337,Z3745⟩,⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),(R Z2725 u61 61),Z3917⟩,⟨Z628,(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),(R Z4019 u96 96)⟩,⟨Z934,(R (R (R Z2111 u97 97) u107 107) u109 109),Z3498,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),Z1273,(R (R Z2379 u109 109) u112 112),Z3803⟩,⟨(R (R Z483 u2 2) u26 26),Z1516,(R u63 (R u55 Z2817 55) 63),Z3938⟩,⟨Z694,(R u34 Z1910 34),(R (R Z3224 u125 125) u128 128),(R Z4041 u112 112)⟩,⟨(R u18 Z982 18),(R u98 Z2151 98),Z3575,Z4155⟩⟩,⟨⟨Z308,Z1344,(R u55 Z2595 55),Z3854⟩,⟨Z525,(R u34 (R u1 Z1666 1) 34),(R (R Z2935 u59 59) u61 61),Z3959⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1950 98),Z3337,Z4063⟩,⟨(R u18 Z1081 18),Z2227,Z3618,(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1093 18),Z2232,Z3635⟩,⟨(R u103 Z330 103),(R (R Z1367 u31 31) u59 59),(R u55 Z2613 55),Z3863⟩,⟨Z532,(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨Z778,(R u103 Z1991 103),Z3384,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1177 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3716⟩,⟨Z401,Z1414,Z2681,Z3902⟩,⟨Z612,(R u34 Z1801 34),Z2997,Z3989⟩,⟨Z814,(R u120 Z2056 120),Z3462,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1248,Z2344,Z3760⟩,⟨(R u65 Z437 65),(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3923⟩,⟨Z634,Z1850,(R (R Z3118 u123 123) u128 128),Z4026⟩,⟨Z961,(R u34 Z2122 34),Z3525,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1319 82) 90),Z2488,Z3820⟩,⟨Z498,Z1536,(R u120 Z2898 120),Z3944⟩,⟨Z701,(R u34 Z1918 34),(R Z3229 u128 128),Z4048⟩,⟨Z1023,(R u98 Z2160 98),Z3593,Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u55 Z1133 55),Z2240,Z3642⟩,⟨(R u103 Z342 103),(R (R Z1390 u95 95) u123 123),Z2636,Z3873⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1739 98),(R (R Z2964 u123 123) u125 125),(R (R Z3971 u79 79) u109 109)⟩,⟨Z782,(R u111 (R u103 Z2002 103) 111),Z3417,(R Z4076 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z406,(R u90 Z1436 90),(R u55 Z2701 55),(R Z3908 u109 109)⟩,⟨Z617,(R u34 Z1813 34),(R u90 Z3004 90),Z4005⟩,⟨(R u18 (R u1 Z836 1) 18),Z2076,Z3467,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1260 u26 26),Z2354,Z3765⟩,⟨(R u65 Z447 65),Z1502,Z2753,(R Z3929 u107 107)⟩,⟨Z650,Z1872,Z3177,Z4032⟩,⟨(R (R Z965 u81 81) u84 84),(R u34 Z2131 34),Z3547,(R Z4140 u112 112)⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1328 82) 90),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3833⟩,⟨Z516,Z1620,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R Z3950 u107 107)⟩,⟨Z713,(R u98 Z1937 98),Z3321,(R Z4054 u107 107)⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),Z3602,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u55 Z1142 55),Z2269,Z3661⟩,⟨Z363,Z1399,(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨Z588,Z1766,Z2971,(R Z3976 u79 79)⟩,⟨Z786,Z2029,Z3437,(R Z4083 u109 109)⟩⟩,⟨⟨Z141,Z1190,Z2332,Z3737⟩,⟨(R u1 Z415 1),(R (R Z1469 u31 31) u61 61),(R u55 Z2712 55),Z3913⟩,⟨Z621,(R u98 Z1827 98),Z3071,Z4015⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2088,Z3493,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1267 90),(R (R Z2376 u109 109) u112 112),Z3793⟩,⟨Z455,Z1510,Z2787,Z3934⟩,⟨Z671,(R (R Z1903 u97 97) u109 109),(R (R Z3200 u61 61) u64 64),Z4036⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),Z3561,Z4149⟩⟩,⟨⟨Z300,(R u90 Z1337 90),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z521,(R (R Z1630 u31 31) u64 64),Z2922,Z3955⟩,⟨Z722,(R u98 Z1944 98),Z3328,Z4059⟩,⟨(R (R Z1072 u81 81) u86 86),Z2223,Z3615,(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1156,(R (R Z2274 u107 107) u112 112),Z3694⟩,⟨Z380,Z1404,Z2656,(R Z3897 u79 79)⟩,⟨Z598,(R u103 Z1791 103),(R Z2991 u26 26),Z3981⟩,⟨Z792,(R u120 (R u103 Z2043 103) 120),Z3452,Z4093⟩⟩,⟨⟨(R Z165 u2 2),(R u120 Z1218 120),Z2339,Z3749⟩,⟨(R u1 Z423 1),Z1478,Z2732,Z3918⟩,⟨Z630,(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),Z4020⟩,⟨Z935,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3505,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1274,(R (R Z2456 u47 47) u64 64),Z3806⟩,⟨(R (R Z484 u2 2) u26 26),Z1520,(R u63 (R u55 Z2821 55) 63),Z3939⟩,⟨Z695,(R u34 Z1911 34),(R (R Z3225 u125 125) u128 128),Z4042⟩,⟨(R u18 Z983 18),(R u98 Z2152 98),Z3578,Z4156⟩⟩,⟨⟨Z314,(R Z1362 u31 31),(R u55 Z2600 55),Z3858⟩,⟨Z528,(R u34 (R u1 Z1668 1) 34),(R (R Z2938 u59 59) u61 61),Z3960⟩,⟨(R (R Z748 u31 31) u47 47),(R u103 Z1985 103),Z3339,Z4064⟩,⟨(R u18 Z1083 18),Z2228,Z3619,(R u18 Z1083 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
