import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094009387) (lf 48934106505241) (lf 3490135)) (node (lf 11745353871) (lf 7852204085) (lf 13060772240729089523746) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 134706483716275) (lf 11677491246)) (node (lf 6509830169) (lf 15906480269) (lf 3178773) (lf 138553498501216))) (node (node (lf 11208302727) (lf 3154436111) (lf 136904298930389) (lf 3342691)) (node (lf 12013707411) (lf 1396146674501828630) (lf 15168225446) (lf 119857237147676)) (node (lf 87421711769739) (lf 175925618933792) (lf 139104933028083) (lf 12214640694)) (node (lf 417827) (lf 102158438002440724053245970) (lf 3195173) (lf 138554572243056))) (node (node (lf 1812062219) (lf 7583703057) (lf 1558295504352788506) (lf 3424633)) (node (lf 117108525703317) (lf 8120639529) (lf 7181262891) (lf 10604027934)) (node (lf 86322065875085) (lf 13490512007) (lf 1693419987324829752) (lf 136351925076026)) (node (lf 10846892702916925472774) (lf 5973385299) (lf 3408183) (lf 10846892702916925472774))) (node (node (lf 1171471) (lf 92487031301390908245950482) (lf 68725987057693) (lf 10939924496)) (node (lf 100615985504407) (lf 12685107379) (lf 7584194609) (lf 14630469667)) (node (lf 720663361889681550) (lf 15638012041) (lf 16980476092) (lf 133055269191766)) (node (lf 12416524455) (lf 12617969311018801217558) (lf 3178821) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 7315365933) (lf 66526963769417) (lf 3440987)) (node (lf 97317584773261) (lf 12685058227) (lf 893029) (lf 10201415704)) (node (lf 1269787) (lf 1532087) (lf 134156727763122) (lf 11677769774)) (node (lf 123705863954589) (lf 1654926) (lf 3490073) (lf 16108003440))) (node (node (lf 11208417415) (lf 11745452175) (lf 123709622395033) (lf 3285391)) (node (lf 14161207443) (lf 12416639143) (lf 16175145161) (lf 133051376877596)) (node (lf 120407060603019) (lf 811075) (lf 139104664576181) (lf 133053121708086)) (node (lf 1466531) (lf 118211795902611) (lf 3326245) (lf 1466531))) (node (node (lf 5033385995) (lf 132503030849705) (lf 14698561690) (lf 3187075)) (node (lf 47830836387863) (lf 101717107875993) (lf 68727060930637) (lf 133051511095326)) (node (lf 846764701413228684) (lf 14430036103) (lf 136905573990584) (lf 15033172035)) (node (lf 12282355879) (lf 5973385237) (lf 3359035) (lf 12282355879))) (node (node (lf 25840603750411) (lf 133603213631667) (lf 53332555800657) (lf 117657408552976)) (node (lf 118209782161559) (lf 1548349) (lf 132507057856689) (lf 1876131)) (node (lf 2214846493) (lf 14698520779) (lf 3195139) (lf 14630559834)) (node (lf 15637815465) (lf 119311441748167) (lf 3293509) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 12684992653) (lf 136903762043093) (lf 3318163)) (node (lf 1204243) (lf 12416622741) (lf 1941733) (lf 138548666662936)) (node (lf 50031738724379) (lf 1499295) (lf 68727597867123) (lf 133052584837166)) (node (lf 123705863938201) (lf 53331750363153) (lf 3490077) (lf 16644874360))) (node (node (lf 84122371432583) (lf 3288719405) (lf 8265118743802991411352) (lf 3506547)) (node (lf 7748434236364146507923) (lf 1515577) (lf 136905372803273) (lf 10940039198)) (node (lf 120409073868947) (lf 1679561) (lf 9298276040563618513076) (lf 117660227125306)) (node (lf 1482915) (lf 133605361377491) (lf 3244331) (lf 1482915))) (node (node (lf 11476787339) (lf 797232803100295312) (lf 53332555817037) (lf 3416479)) (node (lf 30238650327047) (lf 136901614182553) (lf 139104396091565) (lf 11678277678)) (node (lf 1288047087694594070) (lf 5436416071) (lf 1711436585663037532) (lf 16643981379)) (node (lf 1384489) (lf 14564368595) (lf 3522875) (lf 1384489))) (node (node (lf 87420906365063) (lf 8929061901273753084066) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 118209782145159) (lf 8389107771) (lf 16175169712) (lf 16107462768)) (node (lf 53328528793625) (lf 1679437) (lf 3326211) (lf 133055537627226)) (node (lf 1400875) (lf 118211594469526) (lf 3342663) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 3288719403) (lf 123709622509721) (lf 3490145)) (node (lf 5570224147) (lf 16443154581) (lf 15571108038) (lf 100066027552796)) (node (lf 50029859659787) (lf 1441184869865881632) (lf 68727597867061) (lf 12214362166)) (node (lf 1008894837821505680) (lf 63228026216531) (lf 3440927) (lf 16643981418))) (node (node (lf 110512261243017) (lf 3288702993) (lf 51133398278171) (lf 3342709)) (node (lf 99516071190675) (lf 8120639543) (lf 7315742795) (lf 10603749406)) (node (lf 51131384569877) (lf 1630279) (lf 66528305946681) (lf 15369453626)) (node (lf 1876149) (lf 981902380739747986) (lf 3162419) (lf 1876149))) (node (node (lf 86321394720907) (lf 63225878454323) (lf 68725987057749) (lf 3383707)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 925803) (lf 12483584058)) (node (lf 88521357582479) (lf 7047028745) (lf 139104664527037) (lf 14362124374)) (node (lf 3288670217) (lf 14564368533) (lf 3440961) (lf 3288670217))) (node (node (lf 10671480971) (lf 3825639475) (lf 15101264032) (lf 95667712540696)) (node (lf 84628054252200188107210772) (lf 8389107757) (lf 1666395641519816754) (lf 16644333688)) (node (lf 2214830105) (lf 7315529805) (lf 3547567) (lf 15033253984)) (node (lf 90068884478223274941366282) (lf 53332287348809) (lf 3342675) (lf 90068884478223274941366282))))) (node (node (node (node (lf 1138823) (lf 4094042157) (lf 66526426882073) (lf 3539287)) (node (lf 6420178585566483398790) (lf 4094074901) (lf 133056209641634) (lf 119856968712216)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 134706483585203) (lf 117659421818926)) (node (lf 6509830161) (lf 13624729743) (lf 3277077) (lf 868453))) (node (node (lf 10134610055) (lf 11879702695) (lf 123709622493337) (lf 3211625)) (node (lf 14161191059) (lf 1396146674501730326) (lf 1908841) (lf 123155772080156)) (node (lf 120407194837147) (lf 581699) (lf 136905641320661) (lf 15369420854)) (node (lf 811043) (lf 102158438020455122562727954) (lf 3227941) (lf 136355683172466))) (node (node (lf 2885804043) (lf 91882494582086001678942224) (lf 120410684874907) (lf 3449251)) (node (lf 1237015) (lf 8120639513) (lf 1941613) (lf 15369224222)) (node (lf 103914386186381) (lf 14430052551) (lf 13872496542763149099064) (lf 138550948364346)) (node (lf 11745435815) (lf 6241820755) (lf 3424567) (lf 11745435815))) (node (node (lf 17043571204107) (lf 92487031319405306755432466) (lf 105181121517887267174711324) (lf 95667175669776)) (node (lf 118208171548823) (lf 12685107355) (lf 7584161873) (lf 14631067738)) (node (lf 1318945) (lf 1044953874296258696) (lf 139104597409980) (lf 136353804124246)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3195205) (lf 15637749927)))) (node (node (node (lf 1335435) (lf 15906218155) (lf 53332287234073) (lf 3490139)) (node (lf 720655664502898824) (lf 12148170901) (lf 958565) (lf 131951596797976)) (node (lf 32437673631771) (lf 1532079) (lf 1099011914909499570) (lf 15369355310)) (node (lf 88521357598865) (lf 1622158) (lf 3522841) (lf 16241279077))) (node (node (lf 13355901063) (lf 11745419407) (lf 136904298930329) (lf 3359091)) (node (lf 12013756563) (lf 12282388647) (lf 16175145129) (lf 136349911810076)) (node (lf 120409073885339) (lf 598083) (lf 139104933028053) (lf 136351656640566)) (node (lf 1859747) (lf 133605361361107) (lf 3162407) (lf 1859747))) (node (node (lf 5033517067) (lf 132503030849681) (lf 14698496154) (lf 3219847)) (node (lf 47832447000599) (lf 136901614297257) (lf 68727060930605) (lf 136350046027806)) (node (lf 846763051944411276) (lf 1630343) (lf 136904768684216) (lf 868419)) (node (lf 11745419399) (lf 7852499029) (lf 3391803) (lf 11745419399))) (node (node (lf 9961448974183116652550) (lf 133602945163411) (lf 53332555800609) (lf 123154966773776)) (node (lf 118208171532435) (lf 4094124085) (lf 16175169768) (lf 868387)) (node (lf 53328528793629) (lf 13758980235) (lf 3227907) (lf 15369715802)) (node (lf 12416524425) (lf 118761685926086) (lf 3342661) (lf 12416524425)))) (node (node (node (lf 1006706695) (lf 15906349229) (lf 119311441764505) (lf 3375457)) (node (lf 1812111379) (lf 16443187381) (lf 2007269) (lf 86871887822876)) (node (lf 32437673615379) (lf 1433759) (lf 66528306159701) (lf 136351119769646)) (node (lf 123705863938193) (lf 62128917192721) (lf 3522845) (lf 16912449637))) (node (node (lf 92919001325703) (lf 3288719401) (lf 9150562459341049888920) (lf 3539315)) (node (lf 10182981059645284720658) (lf 3825655861) (lf 136905372803241) (lf 95668115193886)) (node (lf 6862900449933387776138) (lf 1745097) (lf 9150688575524852891828) (lf 119859250413626)) (node (lf 1876137) (lf 120410953375891) (lf 3326251) (lf 1876137))) (node (node (lf 13624270987) (lf 1080961228892078224) (lf 68725987057755) (lf 3441021)) (node (lf 47830836371463) (lf 833265998702641304) (lf 132507057627309) (lf 12214255651)) (node (lf 1288047087694594062) (lf 5973352521) (lf 1711436585663037500) (lf 16912449603)) (node (lf 3288670247) (lf 16443416787) (lf 3350935) (lf 3288670247))) (node (node (lf 9731956871) (lf 8929061900174174208146) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 16175136944) (lf 16241279011)) (node (lf 2214846481) (lf 5436448843) (lf 3350935) (lf 136354072559706)) (node (lf 58827831877675) (lf 1777753) (lf 3342667) (lf 58827831877675)))) (node (node (node (lf 2617434119) (lf 3288719399) (lf 136903762043081) (lf 3514795)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 15571108006) (lf 102265050841116)) (node (lf 50031738740763) (lf 175925887434800) (lf 112434528969722038816768052) (lf 117659958689846)) (node (lf 1008894837821472912) (lf 50033618214931) (lf 3490079) (lf 16912449642))) (node (node (lf 900812294115631238) (lf 7583703085) (lf 1558296054712647754) (lf 3252619)) (node (lf 117108257235091) (lf 66524279136297) (lf 7315742763) (lf 117658348077086)) (node (lf 85837127663781805736280084) (lf 1468213065706651654) (lf 1693419988130267224) (lf 12483117114)) (node (lf 1026919682631073954) (lf 1089988771796639890) (lf 3277107) (lf 1026919682631073954))) (node (node (lf 95118293082253) (lf 32439284424723) (lf 53332555767837) (lf 83572547584016)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 925743) (lf 548899)) (node (lf 10805829775) (lf 14564270279) (lf 16980541676) (lf 15369683030)) (node (lf 7046832169) (lf 1098997070630109332) (lf 3506497) (lf 7046832169))) (node (node (lf 11745222795) (lf 4094074931) (lf 1843360) (lf 100065759117336)) (node (lf 84628054252200188107210760) (lf 8389107741) (lf 1666395641519685682) (lf 16912769148)) (node (lf 2214830097) (lf 5436448781) (lf 3383707) (lf 131956428636256)) (node (lf 837764100167843978) (lf 66526963769431) (lf 3359063) (lf 837764100167843978))))) (node (node (node (node (lf 1204359) (lf 3288702989) (lf 66526963769429) (lf 3359067)) (node (lf 1187857) (lf 7852236853) (lf 827491) (lf 123155503644696)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 134156727894226) (lf 119858445107246)) (node (lf 88521357631641) (lf 1654982) (lf 3375385) (lf 1876074))) (node (node (lf 11208351879) (lf 97318524477583) (lf 136903762026649) (lf 3309929)) (node (lf 10403111059) (lf 1396146124410372118) (lf 13282160193960214593576) (lf 10469851164)) (node (lf 102814874558611) (lf 614467) (lf 136905641320629) (lf 12214681654)) (node (lf 1368227) (lf 120410953392339) (lf 3260709) (lf 138554706460786))) (node (node (lf 5033287691) (lf 132503030849709) (lf 14698561738) (lf 3506553)) (node (lf 17044108140563) (lf 101717107974297) (lf 68727060930667) (lf 10604068894)) (node (lf 720662262378037388) (lf 118210990497927) (lf 136905574121688) (lf 14362001475)) (node (lf 100616656707719) (lf 7852433491) (lf 3506487) (lf 100616656707719))) (node (node (lf 17043571204103) (lf 133602945179827) (lf 105181121531399715324264476) (lf 100065222246416)) (node (lf 100615582834823) (lf 12550824091) (lf 7584161841) (lf 15033172003)) (node (lf 18144022470681) (lf 1663051) (lf 3162371) (lf 138552827412566)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3227973) (lf 12416589993)))) (node (node (node (lf 1335443) (lf 12685025453) (lf 66526963769369) (lf 3539291)) (node (lf 792721505079378060) (lf 16443154611) (lf 1876195) (lf 133051108442136)) (node (lf 50029859676187) (lf 1532063) (lf 133605831098546) (lf 11677810734)) (node (lf 123705863954585) (lf 13557612686) (lf 3244315) (lf 16242221170))) (node (node (lf 13356032135) (lf 792729753094504590) (lf 136903761928345) (lf 3391859)) (node (lf 14161240211) (lf 12282290327) (lf 16712016073) (lf 138548935098396)) (node (lf 120407194820755) (lf 630857) (lf 139104933028021) (lf 138550679928886)) (node (lf 434221) (lf 120410819158163) (lf 3211559) (lf 434221))) (node (node (lf 13624254603) (lf 132503030833297) (lf 120410617757850) (lf 3375485)) (node (lf 30238650327059) (lf 136901614297241) (lf 110016382146554406048989228) (lf 138549069316126)) (node (lf 846764701413179532) (lf 14430036103) (lf 2072701) (lf 16107044931)) (node (lf 12282290311) (lf 6241820693) (lf 3440955) (lf 12282290311))) (node (node (lf 87420906365067) (lf 133603213598867) (lf 1585320401323098192) (lf 9664544784)) (node (lf 118209782145171) (lf 4094124077) (lf 132506990739632) (lf 1335402)) (node (lf 18144022437905) (lf 14698504331) (lf 3285391) (lf 14630600794)) (node (lf 15637881001) (lf 118761685926038) (lf 3162439) (lf 15637881001)))) (node (node (node (lf 2617319431) (lf 15906218125) (lf 123709622509769) (lf 3408225)) (node (lf 3422724115) (lf 12685058197) (lf 15638225095) (lf 10940022812)) (node (lf 50029859659795) (lf 102266796621982) (lf 66528306159669) (lf 138550143057966)) (node (lf 123705863905425) (lf 1728595) (lf 3359007) (lf 16107044970))) (node (node (lf 92919001391241) (lf 3288719377) (lf 9150593986187708924056) (lf 3277173)) (node (lf 10182981059645553156114) (lf 3825655849) (lf 132506789159081) (lf 100066161770526)) (node (lf 8043618172539877081226) (lf 1745101) (lf 9298276040562678857908) (lf 123157785346106)) (node (lf 1482925) (lf 133605092909203) (lf 3211569) (lf 1482925))) (node (node (lf 13624369291) (lf 1466419) (lf 53332555816989) (lf 3506557)) (node (lf 47832447049751) (lf 1531963) (lf 1080994217999302828) (lf 12215148598)) (node (lf 1288047087694561294) (lf 7047094345) (lf 1711436585662906428) (lf 119861129461846)) (node (lf 7046766631) (lf 14295916693) (lf 3375425) (lf 7046766631))) (node (node (lf 10671497359) (lf 8929061901273685835922) (lf 1843416) (lf 85772107743256)) (node (lf 7896026205551422750854) (lf 8389107765) (lf 1990771) (lf 16241680498)) (node (lf 53328528793617) (lf 6241755211) (lf 3449251) (lf 138553095848026)) (node (lf 58827831894059) (lf 53332287348821) (lf 3162451) (lf 58827831894059)))) (node (node (node (lf 4764917767) (lf 3288719375) (lf 119311441666201) (lf 3539297)) (node (lf 5570256915) (lf 1499191) (lf 127558517047462) (lf 10469531676)) (node (lf 85232590957988797898440714) (lf 175925887434784) (lf 112434676543674628493180980) (lf 119858981978166)) (node (lf 319523) (lf 63227757748243) (lf 3522847) (lf 133057014022256))) (node (node (lf 1138699) (lf 3288670225) (lf 1558296054712647706) (lf 3375481)) (node (lf 99516339626131) (lf 66524279136281) (lf 59930564976683) (lf 119857371365406)) (node (lf 85837127663781805736280076) (lf 14430052551) (lf 1693419988130267192) (lf 131953878499386)) (node (lf 1368103) (lf 1089990970819895442) (lf 3309875) (lf 1368103))) (node (node (lf 112710479126669) (lf 63225878470707) (lf 68725987057741) (lf 85771570872336)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 876591) (lf 14362001443)) (node (lf 10671579279) (lf 15638012103) (lf 139104597409980) (lf 14362165334)) (node (lf 7046897705) (lf 1761367) (lf 3522881) (lf 7046897705))) (node (node (lf 10671480967) (lf 7852171315) (lf 15101264032) (lf 102264782405656)) (node (lf 84122774184073) (lf 139100906021045) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 6509830173) (lf 15906480331) (lf 3211535) (lf 133055940280416)) (node (lf 1417261) (lf 53332287348761) (lf 3408215) (lf 1417261))))) (node (node (node (node (lf 1335431) (lf 7315267629) (lf 53332287332377) (lf 3391835)) (node (lf 97317584773263) (lf 12416622771) (lf 860261) (lf 15369175064)) (node (lf 7969822190145161576584) (lf 851282596235411612) (lf 134156727894194) (lf 123156980039726)) (node (lf 88521357631633) (lf 13557612686) (lf 3424537) (lf 16107044965))) (node (node (lf 13355835527) (lf 11879702671) (lf 136904298930377) (lf 3309933)) (node (lf 12013723795) (lf 12416639155) (lf 16712081641) (lf 131951865233436)) (node (lf 120407060603027) (lf 680003) (lf 139104664576213) (lf 131953610063926)) (node (lf 1400995) (lf 133605092925651) (lf 3309861) (lf 138555109113976))) (node (node (lf 2885902347) (lf 97318524493969) (lf 120410617757850) (lf 3539321)) (node (lf 30238650343447) (lf 136901614297269) (lf 68726792478765) (lf 131951999451166)) (node (lf 846764701413228692) (lf 1761479) (lf 136905574121656) (lf 14630469699)) (node (lf 12282306727) (lf 7852466261) (lf 3522871) (lf 12282306727))) (node (node (lf 25840603766799) (lf 133602810945683) (lf 1843297) (lf 9664225296)) (node (lf 118207768879239) (lf 846779546229620890) (lf 7583965233) (lf 15033720928)) (node (lf 18144022470673) (lf 12175328511995280900106) (lf 3187075) (lf 123159932829786)) (node (lf 11879653513) (lf 1540278906820018198) (lf 3260741) (lf 11879653513)))) (node (node (node (lf 89070240874630) (lf 15906250925) (lf 123709622509781) (lf 3244381)) (node (lf 792721505079378056) (lf 12685090997) (lf 1908965) (lf 136349643374616)) (node (lf 32437539397643) (lf 1499311) (lf 2007157) (lf 131953073193006)) (node (lf 88521223381137) (lf 53331750395921) (lf 3391773) (lf 16643981413))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 9150593986187843240136) (lf 3424627)) (node (lf 14161436819) (lf 828762948696850582) (lf 16712016041) (lf 10603487262)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 139104664330421) (lf 12482797626)) (node (lf 10773348927599370633250) (lf 133604958691475) (lf 3309863) (lf 10773348927599370633250))) (node (node (lf 10403045515) (lf 132503030800529) (lf 53332555817045) (lf 3391869)) (node (lf 47830836371475) (lf 136901614280857) (lf 139104396091597) (lf 11677319203)) (node (lf 1302559) (lf 1646665) (lf 68727329235005) (lf 16241279043)) (node (lf 6715398561535624495238) (lf 7852433429) (lf 3506491) (lf 6715398561535624495238))) (node (node (lf 9731956875) (lf 6863008549520194945170) (lf 1585320401323098144) (lf 131951059927056)) (node (lf 118208171532423) (lf 4094124061) (lf 132506990739632) (lf 16107044899)) (node (lf 2214846489) (lf 119860459298954) (lf 3293443) (lf 131956025983066)) (node (lf 15637749897) (lf 118761685827734) (lf 3211591) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 1433647) (lf 136904298930391) (lf 3440993)) (node (lf 1812127763) (lf 16443220149) (lf 15637995687) (lf 95667980976156)) (node (lf 32437673615371) (lf 4094107697) (lf 68727329415253) (lf 102266795671606)) (node (lf 725166411895472272) (lf 63227757764691) (lf 3408159) (lf 16241279082))) (node (node (lf 110511187435657) (lf 7583703087) (lf 1794139) (lf 3309941)) (node (lf 86321931657363) (lf 3825655833) (lf 9150666052578913616040) (lf 102265185058846)) (node (lf 1286173) (lf 125358554317000) (lf 2039929) (lf 12483076154)) (node (lf 1876141) (lf 133605361344659) (lf 3244337) (lf 1876141))) (node (node (lf 13624500363) (lf 32439284441139) (lf 68725718605853) (lf 3539325)) (node (lf 47832446984199) (lf 33539064487963) (lf 1135037413527748780) (lf 12482723875)) (node (lf 10805829787) (lf 5436416009) (lf 1711436585126035516) (lf 123159664394326)) (node (lf 3825606697) (lf 16443449557) (lf 3408193) (lf 3825606697))) (node (node (lf 11745239183) (lf 1482805) (lf 15101264032) (lf 86871619387416)) (node (lf 1253401) (lf 4094009373) (lf 64329148424243) (lf 16643981347)) (node (lf 6509830175) (lf 6241787981) (lf 3514795) (lf 15369764960)) (node (lf 58827831861259) (lf 48934106603545) (lf 3293523) (lf 58827831861259)))) (node (node (node (lf 4765048839) (lf 3154468879) (lf 136903762043033) (lf 3162467)) (node (lf 10403094675) (lf 1396146674501828646) (lf 15570878630) (lf 117658213859356)) (node (lf 87421711769747) (lf 175925887369248) (lf 112434676557187076642734132) (lf 123157516910646)) (node (lf 352291) (lf 102157552558725185994768402) (lf 3178789) (lf 136355548954736))) (node (node (lf 1006739467) (lf 7583703081) (lf 1558296054712582170) (lf 3408249)) (node (lf 99516339658901) (lf 8120639541) (lf 7181459499) (lf 123155906297886)) (node (lf 103914654638235) (lf 1646791) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 30239724216359) (lf 1744981) (lf 3359031) (lf 30239724216359))) (node (node (lf 918828891648401546) (lf 63225610002451) (lf 53332555702301) (lf 86871082516496)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 1974385) (lf 14362632278)) (node (lf 10671546511) (lf 15638143177) (lf 16980541628) (lf 131955757547606)) (node (lf 11879653543) (lf 1540279456911474758) (lf 3547567) (lf 11879653543))) (node (node (lf 11745222791) (lf 3825639445) (lf 1859683) (lf 10201096216)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 134706483716307) (lf 102266258800686)) (node (lf 2214797329) (lf 13758980237) (lf 3244303) (lf 136354475212896)) (node (lf 3288703019) (lf 66526426882121) (lf 3424599) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a3d4c3b107d5 0x16523d5c241046e 0x1ebe2ea87ad8cb2 0x1ebc18f47b182a2) (w 0x1dec206868a8f67 0x46c0a847b58f3e 0x1ee603b83888f6f 0xc842eec5790bb9)) (q (w 0xc842bb85da8f77 0x190c32047bd8b36 0x1cd23e0c5d90f7f 0x107419b47c38236) (w 0x190432186168f8b 0x1f2629f84730f8f 0x184a3e5c17708e5 0x196431e47cd8f5a))) (q (q (w 0x172632c85c88f9f 0x18442d347d18c26 0xcbc3e9c1af0bd2 0x1f3e3e785be8fab) (w 0xe2a3ebc1e3096d 0xdac19b47d98046 0x16762bc859c8fb7 0x1f763b784550d4d)) (q (w 0x5dc3efc0d50f6d 0x1f8e17786a68fc3 0xfba3f2c3390715 0x46c0a947e781ce) (w 0x19aa3f5c1770fd3 0x1cf23f6c17702e6 0x9b400747ef89b2 0x19242dc47f18352)))) (q (q (q (w 0x6bc130859f0b73 0x1fce15c829e84c3 0x5523fac2f10635 0x17523fbc171018e) (w 0xc7416c87f98b92 0x17923fdc17705e2 0x1ff6197860f0c76 0x5523ffc5210a11)) (q (w 0x1852400c31f0f5e 0x3a401c64f0ca2 0x15ec32648058dbe 0x202616480fe900f) (w 0x176c405c61b0c31 0x170e2ba85c2901b 0x201c2ca480f8546 0x201e3e684708b2b))) (q (q (w 0x204632786510bad 0x184c302c6590c09 0x172e32885ca9027 0x1b8c00748158b2e) (w 0x1bee37d800e8dc7 0x3a373c6e7001d 0xd1c1c246d98db2 0x20661b4844a902f)) (q (w 0xc7a3e2c4130f89 0x1ba4007481b901a 0x19642df46e9866e 0x207e3e0853e903b) (w 0xa8c410c81d0ba9 0x209612a82da9047 0xa8c413c5770b89 0x124c2ad48298b36))))) (q (q (q (q (w 0x190c2ff482b8922 0xf94416c5990bff 0x17ee32c85fa905f 0x170c2cc48318c7a) (w 0x3d605280f49067 0x1d8a36ac6d5001d 0x1caa41ac71b0572 0x20de38f871b07f6)) (q (w 0x166a327c6510c9d 0xae43bf45778aee 0x15b42dd459b8e3e 0x6ea2b6c5a504c6) (w 0xcba2ddc75b0dbe 0x124c2ae46df8bc2 0x136c25248398922 0x6bc2b985a89077))) (q (q (w 0xcbc13f87d28ae7 0x16a6290854884ff 0x141a3e9c4cf09d5 0x1944303483d8a42) (w 0xe2a420c5fd107f 0x14842a24843867a 0x211e253875e908b 0x127a424c4cf09e1)) (q (w 0x21360e1884b8956 0xe2c1c280530105 0x21464178154909f 0x1112429c6b30e06) (w 0x1364362485586da 0xbbc35648578d8e 0xbec38a485985e2 0xbec3cd485b8d2e)))) (q (q (q (w 0x1ef40aa485d8d4a 0x2186368800e90bf 0xea620983a907d9 0x218e0ef81e309e5) (w 0x1c3a432c35f09e5 0x1c32433c79509ba 0x219e43384db09b2 0x21a638183fb0e25)) (q (w 0x1c1c435c4dd0ef1 0x21be254836290db 0x18ba438c34b0715 0x1964315462f8c86) (w 0x21ce0f282508cb3 0x155443ac8110639 0x21e60f6836290ef 0x19042aa85750ca5))) (q (q (w 0x3bc075800e8aeb 0x135e24884d68c83 0x159231fc64f0c7d 0x42cf887b8c92) (w 0x128c29e487d835e 0x2206289853e90ff 0x18b2441c40d0a7d 0x8bc278462d8ca2)) (q (w 0x15ec31584f8910b 0x221e15c87988c57 0x15962b385650001 0x159e2bd85bf0541) (w 0x15022bdc02b0715 0x1a3a2dfc2a30f9e 0xb72444c2b70572 0x7d4389488b8ff2)))))) (q (q (q (q (q (w 0xae437e488d8e82 0x15e62bc85d0911f 0xc822e8c2bd1105 0xba42af48838572) (w 0x14ca449c50f1123 0x2084150489587ae 0x112244cc31d112f 0xa5c2ad489b8262)) (q (w 0x97416d489d8ac2 0x22861e983ba913f 0x13ca451c4c309d5 0x19242fa48a5845e) (w 0x2182453c5e10beb 0x19ba454c07d0102 0x22ae3d5870f046a 0xe2a456c1bd0545))) (q (q (w 0xf4423a48af867e 0xa401683f09163 0x22d604083889167 0xcda45bc33d0709) (w 0x105419b48b986d2 0x83418348bb881e 0x22fe1a483f0917b 0x1782213c427066d)) (q (w 0x1786197800110f6 0x21ee12b825b10f9 0x19e2460c3d70ab5 0x11ba461c6fd056e) (w 0xe4c239481b9036 0x231e1d883ec918b 0x11223f3c7c50fcd 0x7b42a448c98756)))) (q (q (q (w 0xd6c1f641ed8a8a 0x157c38a48cb87e2 0x15b62b681ae919b 0x11ba467c82d07c5) (w 0x234e0a888d18f9a 0x165a46ac0c902a1 0x20540a948d78ca2 0xbc40b982db11b3)) (q (w 0x237640a82dc91b7 0x55246fc2130ab5 0xc72470c2a11066 0x207c18e48e385f6) (w 0x128c287853a903f 0x239e25384f291cb 0x1edc303c8d70c0d 0xcda46bc11b087e))) (q (q (w 0x13ca214c4290846 0x23ae11788e98946 0xb0c19088ed8a82 0x109e210842691df) (w 0x5423e6c7cd08e5 0xff441748f18216 0xfc2479c8d50192 0x114c21f48f5868e)) (q (w 0xe2c012884e91ef 0x154027838891f3 0x23f6409846e91f7 0x174c2f948ff887a) (w 0x240600083670ae2 0x3fa413c8270c01 0x95415049038182 0x20ce41982a0920b))))) (q (q (q (q (w 0x20b40aa490782a2 0x1f340a8490987c6 0x35441781508f9b 0x71c255849a905f) (w 0x24360b886789217 0x1c54487c3010d2d 0x114c466845308aa 0x24460bb86b2919b)) (q (w 0x155a2f5c5eb065d 0x1841c448119022 0x245617886fe9227 0x180248bc6b3061a) (w 0x177447146018c36 0x177c2e348e38c3a 0xfac01583ec8b8f 0x246619c83848057))) (q (q (w 0x246e1c480270709 0x155a48ac3091229 0x186630c861b0caa 0x195633180750d65) (w 0x11d248ec0751221 0x5d4359491f882e 0x3540a849218cc6 0x17a430886369247)) (q (w 0x152a492c32f0a3a 0x249e257849b03c2 0x24a625781c70935 0xcba495c37d102d) (w 0xd2c25045e58bca 0x12643eb84a0925b 0x24be1f984748faf 0xe2a498c4a70a89)))) (q (q (q (w 0x14842ad4933804a 0x243648686b2926b 0x1b44007864101ba 0x149413285088c83) (w 0x1b46166843084cb 0x10d249bc11b087d 0x3a61f583f101d2 0xc722f4c5e9065d)) (q (w 0x60c32a4939911e 0x243c37f465582ee 0xcba487c11b021a 0x10942a448a7914e) (w 0x182e30d860a9277 0x24f637f830d0d65 0x24f249fc0d50541 0xf6a49ec10d0222))) (q (q (w 0x1441c449418182 0x11bc3e882da80a3 0x11ba3e8c1770236 0x156c38a48e391c6) (w 0x11d24a2c4531287 0x2526282894787ae 0x13aa4a5c34707d5 0x6a4139494d894e)) (q (w 0x73e0d281ce84e7 0x120a299c4930a65 0x69c0fd44838356 0x9d60d4827483f7) (w 0x9c2298c4930a61 0x6a413742718352 0x14d6249853484df 0x12da26ac49109a9))))))) (q (q (q (q (q (q (w 0x1e445444b7891e 0x225624988949153 0x12920fcc19f03f1 0x122c28e44a5890e) (w 0xd9e19283668a3b 0x146a28fc48b0a3d 0x684131451b8916 0x133624484cc84c7)) (q (w 0xe7a1d1c3270745 0xc9c1d0439f864e 0x7060ce81c08743 0x120219dc3230675) (w 0x121c41d44818346 0xea606e83a89077 0x982437c33f10dd 0xc9448042618342))) (q (q (w 0x15be2b780009203 0x22b8c5710001 0x15ac00045698ad2 0x15ae2cf81ae8003) (w 0x6ba2cfc5a1035d 0x16940d745a18b46 0x6be2d381ae8b47 0xcba2d2c5e3065d)) (q (w 0x19442c7432f8bce 0x161e32185868b1f 0x16422c4c61b0b11 0x177c2c545918c36) (w 0x164e2ef85928b17 0x17b22d3c6490c3d 0x19242d545df8c92 0x15a632585688b57)))) (q (q (q (w 0x16922cfc64b0b3d 0x18ec00045a58c96 0x168631d85a08003 0x168a2f1c63b0bc9) (w 0x18a419745a38c52 0x179630885f6865f 0x17a22b7c6110add 0x174c2d945e78c22)) (q (w 0x15c62e985708b67 0x3a0d2c1a5001d 0x6ac00741b18362 0x69e0d3800e8357) (w 0x3a0d4c1a9001d 0x1bd400745d38d62 0x17b6378800e8bd3 0x3a2fbc695001d))) (q (q (w 0x1bb400746118df2 0x3e330800e8c37 0x6ea003c0070375 0x340dd400b8016) (w 0x12141948480801b 0x120624684828377 0x6a2241c17111e5 0x235230fc00b000e)) (q (w 0x62433c86b30236 0xc72314c1630322 0xb0c190463b85de 0x192618886b28c87) (w 0xf8a2dec56f0b79 0x248a325c53f1062 0xf4c2864651821a 0x210422043d38a0e))))) (q (q (q (q (w 0x1a560a986b28cc3 0xe14358c05306dd 0x1bc624a86ed8716 0x13ac279820f09ad) (w 0x153443386f10deb 0x1ebc31446f1886e 0x58c18382c3063a 0x84c14486ff08f6)) (q (w 0x156c2af82e905c2 0x19e438986f10e2a 0x103c21184270e06 0x1424385833708ea) (w 0x1acc46d86628c53 0xe2c0ab806100e6 0x1bc637f810908f6 0x11ec188813f0265))) (q (q (w 0x1c542af828904de 0x2ac0d4834b0de2 0x1c14224885505ca 0x251c28482550c52) (w 0xcdc4a4870b066e 0x181c22046298e16 0x157c10984d48de3 0x22c431446f98ab6)) (q (w 0x15c2314c70b066e 0x22c60aa80d3019e 0x24c246dc2f90ae5 0xd2c43048f38a46) (w 0x252620188ee928f 0x181432682fb0aad 0x2546408831e929f 0x54a4a9c19308f5)))) (q (q (q (w 0x10fa2cac5570b2a 0x24f622b893d129e 0xb724a7c16308f5 0x1bfc08d82f111b2) (w 0x214c06a86fd0612 0xe1403083390982 0x1acc38183650712 0xc843e0854091b3)) (q (w 0x13ac11784a312ab 0x64434b495789e2 0x24f6261893d08f6 0xb6c06781f304c1) (w 0x1eb42e4815105ba 0x46c178831f0baa 0xae415f83090dfe 0x255c11782c1111e))) (q (q (w 0x253c46c893d09e2 0x1c0c27a87090d66 0x24f60c6847a91b3 0x1c34389843311b2) (w 0x236631483f3066a 0x324461891310bd 0x1ecc3db48c38cf2 0x230c18486ff05e2)) (q (w 0xe22461c6790192 0x58c46186b302b6 0x13cc1be822f08f6 0x2364253842b09d6) (w 0x255a0adc6290e06 0x205c1be847b02c6 0x106438986790586 0x219c1f9815b082e)))))) (q (q (q (q (q (w 0x21820adc62908ea 0x230e005800d000e 0xce425181bd093d 0x834184830691b3) (w 0x1584278888f0a52 0x219c26789570ab6 0x10cc23d81630322 0xcd4389847507e6)) (q (w 0x244e0ad87150c52 0x244c49a84cf10cd 0x244e314815b0e2a 0x150a4acc06102a5) (w 0xba4251831d0f82 0x156c2b084eb0a1e 0x19e41618867099e 0x11ec1f9841902c6))) (q (q (w 0x56c38a871308ea 0x244c48f89130c52 0x150e47284ea82b7 0x13cc261822f12a1) (w 0xf8a472c4a709d6 0x13c0414913872a 0xda41c4891b0896 0x12ac1068250809f)) (q (w 0x133c27584f10ac2 0x6340ca804e92a3 0x11d423d83350866 0x13e314815b0e0a) (w 0x58c389895710cd 0x19e422282c306fa 0xfcc02784190762 0x56c382847b08ea)))) (q (q (q (w 0xe22027c7130c52 0x24641f0495b86d2 0x32446a85990bfe 0x111422583950212) (w 0xdf422581570d66 0x19e443384a709d6 0x11d40b183f30856 0x13c48f870308f6)) (q (w 0x13e314815b0e0a 0x192a0abc42111e5 0x181c21e415b8196 0x18a63d7831c87c3) (w 0xe361c6833907cd 0x157a325c25d120d 0x940d243018602 0x56e15e815a92bb))) (q (q (w 0x56c40f89150df9 0xf8a0adc2c30a22 0x224c29f495f8192 0x177431e831d1127) (w 0x189a4b0c6030bf6 0x82610484cd0bce 0x258e2cf86230949 0xe2c359807906dd)) (q (w 0xf8c19c80c9070a 0x56c38a896107be 0x1c0c33c83990586 0x11d41f9840f0846) (w 0xcdc21b847b02c6 0x13c38887130e16 0x2596029886082b7 0x21824b3c0610fc9))))) (q (q (q (q (w 0x110e22188fb1236 0x1eb43df85d511dd 0x21c443049698b32 0x1acc09688a912d7) (w 0x11ec0b1896911aa 0x19e4084805510ce 0x108c38184450892 0x11d41f9840f07a2)) (q (w 0x1c2c19b815b0e0a 0x13243ea415b8e26 0x4b443044238996 0xe64381412f825e) (w 0xcdc21084748993 0xcea0adc15b0e16 0x14ac37c44218be2 0x143c28889428997))) (q (q (w 0x1eac32186788fab 0x14ca321c1630322 0x64c32147ab852e 0x250e25184ea8c87) (w 0x10ec30487bf0a76 0x156c3d5856092db 0x25b61b2896c8f57 0x13aa461c70b1185)) (q (w 0x14a418288c30956 0x1a5c26789450ac2 0x5f440d494588aa 0x25c6267855a92df) (w 0x12921d0c8a70741 0x97437e41dd83ba 0x1582453c3110dfe 0xd9421d490f921e)))) (q (q (q (w 0x13c4106856092e7 0x25de0c0846e92eb 0x1eaa4bcc24d1185 0x2a41de497b9182) (w 0x25f61a183ef07d6 0xd0c4bfc4a90931 0x154425188a29303 0xccc4be49838a76)) (q (w 0x26160e3849e92fb 0x261e19884a90de9 0xf7c1f280990745 0x14ec0ee853e8133) (w 0x118a0eec5a50c46 0x22a231c5e30c1e 0x39c48645e386fe 0x25e2077c64101de))) (q (q (w 0xba440d460f8956 0x19244474641845e 0x11ba324c53f02ee 0x11ba486c5551006) (w 0x127a4bcc31d101a 0xd0c25488cb055a 0x262e0c086789313 0x5824c6c5af0381)) (q (w 0x198c06f812300e2 0x5f40c186790d2e 0x263e35981630302 0xd76250835d0935) (w 0x25ba4c8c2e30ac1 0x201c0a8496f85de 0x39c06e8860900f 0x265605b80b09327)))))))) (q (q (q (q (q (q (q (w 0x265e22580ad0775 0xc443598169063d 0x142408488249333 0x3241f2499b8892) (w 0x267e43181ce933b 0x11f24d0c8bb08e9 0xe5427d4415882a 0x193c3df89829347)) (q (w 0x269626787aa9307 0x7e24d3c46111c9 0x267a2d8c5a10b62 0x126424d8311005a) (w 0x1864238499f894e 0xb601681ce9353 0x1262453c30d114d 0x2182016c49b005a))) (q (q (w 0xaa401640eb81d6 0x26ae24d89270a96 0xcda4d6c4b1066d 0x1262208c41b0822) (w 0x109419b441b895a 0x265c22249af885a 0x26c6178831c932f 0xc7a4d9c1270891)) (q (w 0x129c4d549b585e2 0x14b41638546936f 0x26ee17e855e9373 0x13ca2d6c5ad0381) (w 0xc142b049bd83ca 0xd601a8106937f 0xcce199833502b5 0x270618183051185)))) (q (q (q (w 0xb2487c90f0d65 0xedc2864927924e 0x271617888e49387 0x11542af89c10d2d) (w 0x272626988c2938f 0x11124e5c0c702a1 0xec420889cd86fa 0x228c2a849cf926a)) (q (w 0x262a451c4530c9a 0x15724c5c8c3059e 0x133c49a49d189a2 0xd9448c49d3866e) (w 0x17ec30283df0876 0x275632a83889233 0x1a524ebc4a710cd 0xe54226810902ba))) (q (q (w 0x184c2ce85fb07be 0x1954030846f0c3a 0x27661c283890672 0x12624edc70307e6) (w 0x134c4c549dd868e 0x151c27586f503c2 0x185c451846f0a1e 0xe641ef85ff0bf6)) (q (w 0xdf44ed48a38e2a 0x228c38284eb0dea 0x1c441f9849b0672 0x120424c89dd0e06) (w 0x228e38389d710ce 0x10444eb87d310cd 0x26ba3e9c8a30e16 0x6042758679099e))))) (q (q (q (q (w 0x2464309846f10ce 0xe644eb83f30e16 0x1c4438387d30e06 0x22a434a47d39146) (w 0x16741c588a380c2 0xecc1f4846f0c3a 0x19e422281090302 0x104420f83691032)) (q (w 0x265a1f4c3f30e16 0x109419b898b86d2 0x267435949db885a 0x219c24c899f0672) (w 0x17ec381848113ae 0xfcc0c0846f0c26 0x1c141f489db0cf2 0xfa6383870b0fa6))) (q (q (w 0x24042f8832d0675 0x7402480970ae2 0xf8c1ef843b087a 0x42409786948093) (w 0x1841ef8395089a 0xe141c4891b0672 0x3ae07586b2812f 0xcb6121859f0b69)) (q (w 0x11361a487d907dd 0x16d6039806f10c1 0xe2a34ac3fd12ed 0xaa40e747d38caa) (w 0x152c16689268553 0x11141d685b4924f 0xcda4bbc389132e 0xcd44c544cb8996)))) (q (q (q (w 0x12b425384cb13bf 0x26aa4f0c4811356 0xfa61f4848113ae 0x205c22689650715) (w 0x5543594965868e 0x8c0aa80ea93c7 0x7419d40eb8186 0xfba4f2c3e307be)) (q (w 0x252c1a389650152 0x30c0af89e292cb 0xe64024415f80c2 0x3be07783ee8093) (w 0x260e30a89830c2d 0x276438149e388de 0xfbc4c9867893b3 0xc824f3c3f3081a))) (q (q (w 0x110a4f4c54109ca 0x200c2aa4443815a 0xe543ea896c9007 0x73c19a837d01d2) (w 0x14c01287d706de 0x205c1c583f306be 0xfa4389870b12ca 0xd1c25081e30e22)) (q (w 0x27ae382848113ba 0x73c1d280ed11e9 0xdb4012833710c2 0x205c1c5835f06d2) (w 0x78c1a3870b12ca 0x277425089eb13db 0x16924f5c481068e 0x14ec1b7851306e2)))))) (q (q (q (q (q (w 0xcec25180530bde 0xd4400e84990716 0x17fc1ef83e30672 0x18f41b2843b0c12) (w 0x11b44ea83991232 0x1c2448c861308de 0xdc638283990e02 0x1c44240870313b2)) (q (w 0x42405d80b088db 0x1acc47781530cf2 0xc442ee859d0f7e 0x185c1d682ad0556) (w 0xcdc43081cf0c3a 0x12a4030802508de 0x12641c587d303c6 0x21f2058c70b0942))) (q (q (w 0x75c12c8205007e 0x25bc16d813d063a 0x5440a980d305de 0x17742ce85930af2) (w 0x1acc0b5846f0c3a 0x4c409686970dfe 0xeb42248109024e 0xcfc43083370122)) (q (w 0xdb443380b10696 0x1c24385846d06d2 0x1c0c1b886cf0e02 0x27ac43487110902) (w 0xfe1f487130e0e 0x3ba058c7c708dd 0xe141b4836d0f8a 0x2ee0c086790e16)))) (q (q (q (w 0x3be11d823f0ae5 0x55211dc4f70541 0x12fc27e425981aa 0x9e413042ab872a) (w 0xab6188891084c3 0xdc62f386370a35 0x11221f4c30d1221 0x164e284846d8156)) (q (w 0x154414283c706e1 0xdf427547c78aae 0x276625388171223 0x127a4f5c70b0822) (w 0x151c19c82b1115a 0x10c4065852307ca 0x1bd2456c7030cf2 0x27524f7c431066a))) (q (q (w 0x109419b84eb06fa 0xa9c28449d593de 0x148c1e886fd0a8e 0x18742e38431115a) (w 0x1bf2153c6130bf6 0x245448b806104b2 0x130c1be85570712 0xa9c212833709d6)) (q (w 0x187430a859d0c9e 0x27ac381870b08de 0x219c01f84a70e0e 0x27ac385898713aa) (w 0x219c25387070e2a 0xcdc25886f4854f 0x14940f289c8915b 0x152c27584f30dea))))) (q (q (q (q (w 0xa9c4e4c4a71262 0x2722153c867007e 0xfc153871307e6 0x1572153c8670e26) (w 0x133c0c084f10c82 0x1c2c20f84110cf2 0x1eec30e455d87e6 0x19e415881810d2a)) (q (w 0x21942168547045e 0x26f42a344b18962 0xa244618641894e 0x23042af850909a2) (w 0x1c2c4b8833707a2 0x157438184b10a42 0x148449844b18a42 0x1c1c38982a70962))) (q (q (w 0xe2a153c867007e 0x12c61a388170d62 0x198c30a817508dd 0x22a42da883f0d66) (w 0x23d41ca83b50876 0xdac1b489930e0a 0xd1c40b838b06ca 0xcc419a843507e6)) (q (w 0xa9c29b803f0e0e 0xec407588f48abb 0xe2c03080530962 0x18742ce8347102e) (w 0x1f1433c818108de 0xfc383870b0aba 0xcd421740eb87e6 0x74c2d6455d8662)))) (q (q (q (w 0x35c3f983210ad2 0x1fc437e888f007a 0x95436787010612 0x155c26184ee807b) (w 0x1bfc4da82f1045e 0xd2c24a83e5007a 0x2464376839b0672 0xf638a85fb086e)) (q (w 0x42405588a312d5 0xf438288550892 0xf5c1e885050a12 0x261c217403d87e6) (w 0x219c01f803d0737 0x14dc075855d0e06 0x171c2ce85dd054e 0x185432786130c3a))) (q (q (w 0xf61f9870708de 0xe2c376846d0b69 0xf442848505092a 0x60c331839b07ae) (w 0xe6e2ae87070dea 0xf2236c35b0fa5 0x14dc433803f0736 0x1aca01ec0eb054e)) (q (w 0x223c17883110fa2 0x245c49186fc81d7 0x11244cd8109122a 0x1c1407589b08737) (w 0x3ae28482550736 0x1bf4447893f0d65 0x3ac37f8269061a 0xb62075c50904aa))))))) (q (q (q (q (q (q (w 0x9a617885570976 0x9ba1cdc22f1369 0x143c07545ad8512 0x16742ee87151306) (w 0x11bc30e85790b8e 0xeac45c809681d7 0x3ac1ca89190e0a 0x1874309859d0bf6)) (q (w 0x1922075c70b08de 0x244437a45758aea 0x143c28284950c93 0x5dc1c489170aea) (w 0xc6a2bac7150caa 0x150448b84a3114a 0x177431e888f02ee 0xe541ef86030bf6))) (q (q (w 0xab43e983390aea 0x14dc434870301d6 0x3ae4b289870e2a 0x198c33c803710dd) (w 0x1c1c01e80ea8aeb 0xf61538867007e 0x22a445184cf121d 0xec41da83370e0a)) (q (w 0x16740af83f1074e 0x14c4f3846f0c3a 0xd1c385838b070a 0x133c2a1897081d7) (w 0x228a1d3c53710d2 0x112428481090156 0x149c1c586ed0756 0xc7a2a1c70b066e)))) (q (q (q (w 0x1254279822f1122 0xce41ef83950a0a 0xe9c19b85270a86 0x16742ee87030e16) (w 0x1efc30985fb0c3a 0x3ac434846f0c2e 0x3741f840eb8a6e 0xd1c1c585b5076a)) (q (w 0x150e48e838a874f 0x13ac27885290c1d 0x157a307c4cf12e2 0x93c46186958512) (w 0x125427584f309a2 0x1ac629385090a0a 0x17f41c4883f12e5 0xeac1ef85b50e0a))) (q (q (w 0xcdc3588395075e 0x21a42a183390c1e 0x19e433183a70e06 0x1c2c07581810306) (w 0xec437640eb8a6e 0x18742ce815f1196 0xe1402989e708de 0x3ac198833d0716)) (q (w 0x14a4133850882bf 0x218c01288c310c2 0x12a4275849f09a2 0xe2c1c28053074f) (w 0x45c4588420875f 0x35437e83090dfe 0x22a4451801d0d66 0xe541db83df07c6))))) (q (q (q (q (w 0xe2c03086ed075e 0xd3c19886cf0e02 0x18742ce86130bf6 0x14dc43480eb08de) (w 0x3ac19f815f0e06 0x11b40c18574803b 0xf4075801d0302 0xfc3838867054e)) (q (w 0xf61748938803b 0x184c2fd86050091 0xfec239403f88de 0x3ae25389dc8093) (w 0x214c030895b0de9 0x27b4250415f87ba 0x1c141a382a793ba 0x1c54383801d08a6))) (q (q (w 0x276c33c43af8e06 0x26ac19c815f0192 0x53c38584a70932 0x7720afc3dd0902) (w 0x11cc0eec53b06aa 0x1122210c6130c7a 0x54c4308109075a 0x12a40308025066e)) (q (w 0x1c2c24c838b0942 0x21841ca89b288db 0x11b419c834b07be 0x1a5c04b836d06d2) (w 0x1eb4229870508c2 0x137c28884210bf6 0x1c1c00e845908ba 0x57c38987090e02)))) (q (q (q (w 0x1c1c00e84530e0a 0x219c38a8481075e 0x26dc43440978e22 0xebc1ee809707e6) (w 0x25e38388670902 0x57e178825d1131 0xecc19b88a91085 0xda4224870b074a)) (q (w 0x25c35981230896 0x114c38284610d2e 0xe96383801d0e2a 0x108432c88a709f5) (w 0x1c244cf87130a22 0x219c26f84810e02 0x1c140918449072a 0x1a5c38880970d66))) (q (q (w 0x114c22c845d08c2 0xebe3838715003a 0xebc434899f10cd 0x25c3598481074a) (w 0x1f6445f40978e0e 0x112409388610692 0x118434b83b110aa 0x1c542298705012e)) (q (w 0x24b21d2c707003a 0xedc4d943af839a 0x7341a5849e8a87 0x12a4499849e8aeb) (w 0xeac43083370696 0x112c224836d06d2 0x153c4cd460f8e16 0x129c38984210a1e)))))) (q (q (q (q (q (w 0x165c3d6849f0b96 0xe2c22188a3004a 0x42426f87010e12 0x21841a5812b0dfe) (w 0x1174433860f0252 0x1a5c04b854308b2 0x1c54229870508c2 0x219a358c01d0e0e)) (q (w 0x1ac41f988691392 0x25e3838097074a 0x8c47a83d10779 0x25941c5805310c2) (w 0xc7a1d2c347102e 0x2a44a543bd85d2 0x127a358c34707de 0x28c07447bb83be))) (q (q (w 0x9419a814b039e 0xe2c25883a506fe 0x126425081e3102e 0x78c4e083470902) (w 0x128424c80eb1302 0x1a5c04b88670902 0x1c1c00e870508aa 0x23d2074c703068e)) (q (w 0xe94075c0ad014a 0x1f5a074c70301d2 0x27921d2c49906be 0x73a2efc6df0bbe) (w 0x77c10788c31372 0x126c1a584f309d6 0x26923e8c4a70932 0x12ac45247d9866a)))) (q (q (q (w 0x157c4e383bd1087 0x17ec2ee84210a1e 0x1bb419c83df0c06 0x137c38087090fb2) (w 0x113c43387d10e26 0xe64240801d08a2 0x25c07487110e0a 0x1344461488f8e0e)) (q (w 0x271c19b85610a5e 0x1c2c25584a91382 0x152a448c4550d2e 0x249a451c4af05a2) (w 0xff433c848113ae 0xf7444783f310d2 0xa9a074c70701d2 0xa9e07483470902))) (q (q (w 0xaa220dc33f0835 0x126c2a3834b10c6 0xcdc253852b0932 0xb6a154c41b0996) (w 0x117c2e5842109ee 0x1a5c2cb87ad05de 0xc2409381530dfe 0x5740e788610d66)) (q (w 0x1c043848061004a 0xa9c38183970e0e 0x112408488550e22 0x11141b482a90e26) (w 0x137c385801d072a 0x78c074809710ce 0xe2c24084990942 0x7fc0fb887c82bb))))) (q (q (q (q (w 0xb6c16e81d704f2 0x34c177831f063a 0x17742ce857902a2 0x1b3c38087090c3a) (w 0xac427b881e8d9f 0xc5417782af05b6 0xc52447c6ff0b92 0x150415888a7855e)) (q (w 0x128c24b888f0c7a 0xaa438981090e22 0x1114385848106d2 0x2ac0528131025e) (w 0xd2c43081270d2e 0xe54224885502ba 0x772447c0e9012e 0x17243df82db09ee))) (q (q (w 0xbbc4cc85d50bb2 0x223c279802d045e 0x1c4c1cb87010e12 0x1c2c24083690552) (w 0x11cc22f886709be 0x1a5c09886ff0d9e 0x1acc42a8861024e 0x11140ae834b025e)) (q (w 0x741ca84490212 0x1c44386839d012e 0x1c1c07482a70e06 0x12ac431849a825f) (w 0x4be2408867025e 0x11cc1a883770bbd 0x17fc30983bf07be 0x12a42cc87ad066e)))) (q (q (q (w 0xc44359886708da 0x12640f18025039e 0x1c04384870b0942 0xa9c381801d0e0e) (w 0xdb41c5812f0902 0x576074838506d2 0xaba0eec1df039d 0x1a5c14488f10186)) (q (w 0x125c25589c11186 0xc7411782b109e6 0xc2435986ff063e 0x1344174803d0622) (w 0x108428787d50abe 0x1c4c3ec8337077e 0x219c26c83770fa2 0x17742ce861708e6))) (q (q (w 0xf7c30185ff0bf6 0x1c2c0ae8339067e 0x7438387010e12 0x12041538703012e) (w 0xf609787110e1a 0xf41f989e110d1 0x25c383870b054e 0xb2c2a3403d81d2)) (q (w 0x251425840e9895e 0x25c01e801d10ce 0x1422097c7070e0a 0xf7c1ca8439104a) (w 0x1bfc2ea85c90bf6 0x157c46682e9077a 0xcfc11783370a4e 0x1c2c37684f30672))))))))) (q (q (q (q (q (q (q (q (w 0xf443389451122 0x1c1c00e80970e0a 0x271a097c12f0e06 0x21a20aec52103da) (w 0x1c141f9815d12ca 0x4bc00e8097007a 0x110c222412f8e0e 0x212a0aec3691032)) (q (w 0x230c153c34b039a 0x2ac144886104de 0x2154224850905c6 0xedc221860e8553) (w 0x156c2af84d10552 0xdb427f83a68553 0x12a41c2838b0932 0x1c2c0ae8337067e))) (q (q (w 0xaa643382a90a4e 0xf601e812f012e 0x2ea04bc3410715 0xeb44d940bb868e) (w 0xdb41b48861066e 0x60c1a5866312ee 0x261c38580bb0fa6 0xf4230869710ce)) (q (w 0x7438a84530e0a 0xdb44a340bb8e0e 0x2482097c3890716 0x150c09785b51152) (w 0x1c1423086970176 0xf400e871508a6 0xe641f140bb8e0e 0xd1c2648440825f)))) (q (q (q (w 0xabe1c4838b06ca 0x23404581e71381 0x23ec02c8149072f 0xe9e1cc83de873b) (w 0xdf41bf83970ac1 0xd2443083a9066e 0xe741d38703067a 0x1c2c1c4838b0672)) (q (w 0x1acc06c8160872f 0xabc43081090236 0x17f441f838b0696 0x11ac0b18397073a) (w 0x1bfc38881810cf2 0x1c1422a869707d2 0x1c1c01e801d0176 0xabe383803d0caa))) (q (q (w 0xdba1cbc9450e09 0xe5c32a8389073a 0x219c0c18663055e 0x58c38284550d2e) (w 0x2ec383801d007a 0x3641b68860803b 0x48c0b0898f0896 0xab40b1831502ee)) (q (w 0x740c0867907d2 0xf432a8707007a 0xf40be86970e0e 0x144440f401d8e0e) (w 0xe1419c83a6807b 0xd6c1a384328177 0xab600e83330716 0xab443389d709d5))))) (q (q (q (q (w 0xe2c1ad815b06fa 0x2422156c01d0712 0x255a157c0c90732 0x1c4c16188671256) (w 0xabc38184171176 0xabe1f9870b003a 0xe5e198835b0dd9 0xabc388839d809e)) (q (w 0x7438282ad00c2 0xce442942af8cf2 0xda438183850192 0xfcc3858427082e) (w 0x21940ad43bd8d66 0x112c387822f06d2 0x177409586430642 0x14fc17886470dfe))) (q (q (w 0x1c4c1618511007a 0x58c23a83f3077a 0x11ec0c886790312 0xd7c37a8866877b) (w 0x13e388804f0662 0xabc1568061077a 0x58c0c481910d66 0x1c5400e847508f6)) (q (w 0xcc424087d6855b 0xef623d801c855f 0xabe3858347055d 0x21c47c815911e9) (w 0x25b427884a1072a 0xe2c1c2837d0902 0x1c4c28882af068e 0x1c2c00e84171176)))) (q (q (q (w 0x1c54382845709ea 0xfcc1de82ad0d2e 0x130c278886682b3 0x216c18f8557045e) (w 0xe6448c85d50c9a 0x115c1f981590e06 0xab434b87150e0a 0x7423a83bd02c6)) (q (w 0xab61b4881682b3 0xabe385801d1176 0x262c0ad835f0de9 0x7419982af10ce) (w 0x7423a815909ea 0x7423a801d009e 0x566267894c809f 0x74027870b084e))) (q (q (w 0x19e41618956855f 0xef60b183f30832 0x6d410685330ac5 0xef4219819504a2) (w 0x11ec27884eb03d2 0x13c199815b099e 0xe5c1578713003a 0xe7400e847510ce)) (q (w 0xe7600e8475003a 0x21c12881df0939 0xd7c1ad88650716 0x5743d5815b09a2) (w 0x11d42408867055e 0xccc027839d08f6 0x13c1ce82a9003a 0x13e06388e0803b)))))) (q (q (q (q (q (w 0x10f20adc37f00bd 0x2a40d2415d8222 0xf2413f40298052 0x4ec0eb820506f6) (w 0x47c36a413d827a 0x9fe23088e2840b 0xe2a154c2c30e55 0x48410242af8692)) (q (w 0xcce40889b4840b 0x1c921bdc4d90e49 0x45c2b8437f89ba 0xa042aa439d8226) (w 0x15aa140c2f5063a 0x26d21dec2310466 0x25ba1e4c2f11116 0x8cc0d743e988aa))) (q (q (w 0x2c36a42318462 0x1bf2119c723001a 0x772210c4db0456 0x1c9a0eec025044a) (w 0x127c0ee84f30842 0x10861ad835f0716 0x1bf41c5822b0941 0x110e240872509ba)) (q (w 0x1bb2235c19901fd 0xcd41eb83d10b26 0x132611384f088db 0x110c236833706fa) (w 0xe2c029807f0daa 0x1bf42108723070a 0x1c9426c872709ba 0x144422989e28887)))) (q (q (q (w 0x14ce003823288db 0x14122c9c0610715 0x1c7a2dac3d707a2 0x11022efc67b0852) (w 0x1eda2fec3991202 0xb7a307c399119e 0x1ec1c446438982 0x1bd42d6855e8cab)) (q (w 0x125424085090616 0xe9c1cc86608b5b 0x1ad438b87290236 0xfcc189830b0b6a) (w 0x110c2d684430672 0xf441eb83650012 0x1c9c3918421066e 0xd1c38d872509b2))) (q (q (w 0x19541b6836b0e3a 0xdfc37e45ad8886 0x267433d45ad8b5a 0x1c8c45d84290e36) (w 0x1956221833907e6 0x1ad432a882d11a9 0x11240b18109025a 0x10a41e8867b08f6)) (q (w 0x1c6c2108723066e 0x110c1a586d5068e 0xedc22246618b5a 0x198419a8369132e) (w 0x110c1a586d5068e 0x12ec2a946618b5a 0x1444394466385ba 0x1254237850b1306))))) (q (q (q (q (w 0x19e639686f508c2 0x1a5e24b84e90459 0x66401d828f01fd 0x13cc124824b0466) (w 0x157c26881fb0d2e 0x26bc39586791182 0x1a64241816b0cf6 0x49c05580f50d6a)) (q (w 0xfcc2248109025a 0x1c9c26e86fd0672 0x1b541a3871b09b2 0x1c7c2d687250696) (w 0xf6422183830cc2 0xda419b83d107ae 0x200a07ac7230842 0x226c07a41998a22))) (q (q (w 0x1c8c1b4833707a2 0x110c1a586d50842 0x2b422240f58b5a 0x1b5407a83838896) (w 0x3d62d684430696 0xe5428782670a15 0xe9c1ef853b0e52 0x17542ec85fb0f7e)) (q (w 0xbec2b0872c8907 0x8cc241831f05d2 0x12ac24a822f048a 0xce427584f10946) (w 0xbec22b85948907 0x133c1c4872d00c2 0x43424184c306fa 0x58c0c886b50d32)))) (q (q (q (w 0x1574219847b031a 0x1bf421083f3066a 0x1c6c26c872709ba 0x1c941a586d5068e) (w 0x3d438e85ad0886 0x18f44a444838e56 0x180c2fd867b0bba 0x1c9c39186550852)) (q (w 0x110c1a3871b09b2 0x16b41b788b50d6a 0x1c9426e86fd01ea 0x1576181855e8a17) (w 0x1cb434c84d10466 0x1ca22cac45308aa 0x184c2fd83a70b6a 0x12ac24a859508de))) (q (q (w 0xc7c117859589e6 0x1364393833907e6 0x1c941a3871b0696 0xf5c07a871d0886) (w 0x9b416d87168cab 0x1ca421c850904aa 0x202c1d383df08de 0x17542ed85c90bf6)) (q (w 0xc7c32a888484db 0xfcc285871f04da 0x1c6c26c87270672 0x1c941a586d5068e) (w 0x3d438e85ad0886 0x108419b83d107ae 0xfcc2ca426d8e46 0xd2c26c87270672))))))) (q (q (q (q (q (q (w 0x110c39283470e36 0x10e61eb80f50e3a 0x10e4122855f09ad 0x1c8c210833707ae) (w 0x137437e84d90e4e 0x99c39444398e4a 0x1cb4119829b08da 0x158c25582450562)) (q (w 0x10e427584f112ae 0x142c136871f05d2 0x1c741a586d507e6 0xcdc1eb83d901ea) (w 0x136439387230842 0x16b439284dd0dfa 0x5dc2ef42678886 0x22d435a826702de))) (q (q (w 0x16b4391848306de 0x3d439284dd0dfa 0x60c21c42678e56 0x109c2a3871f051e) (w 0x253439184cf0a5a 0x110c1a582490466 0x13cc1258665048a 0x137437e8267094e)) (q (w 0x9b639284d90e4e 0x1c5c34c81250295 0x271417482fb0172 0x119c22988e50862) (w 0x16b436a83470842 0x92411980f50e3a 0x1cb412284430696 0x1ad40b98381066a)))) (q (q (q (w 0x9b437a837d116a 0x13cc1258665129a 0x137437e8267094e 0x2e639284d90e4e) (w 0x19ec03080c910a1 0x2e438f842b0712 0xdf445a86b502e6 0x92c332826d0dea)) (q (w 0x99c253894d09e6 0x1bf439383470e36 0xfcc39284dd09b2 0x126a05cc4430672) (w 0xbc401e40f58386 0x11bc409843a824b 0x110442083de8467 0x9b6391853284cf))) (q (q (w 0x27e0a4809f0299 0xa6e106820f0ac1 0x17a1efc20d09e1 0x8460a281470422) (w 0x2064210c33f066d 0xd2403983868873 0xfac01483ee870f 0x128c0de85be87d7)) (q (w 0xc7a21dc4990942 0x208c19044439116 0x1414146826e88db 0xec428644838a1a) (w 0x1414146850c8a17 0x9bc28645338762 0x11b2299c3b10a66 0x78c0e7446d856e))))) (q (q (q (q (w 0x127a2cac4990942 0xd1c250435f86be 0x16fe1a183368b5b 0x13ea2cac3470b29) (w 0x97414f45df84ba 0x123424789dc8cab 0x19e61a3838a8cc3 0x1216194848510f9)) (q (w 0x1e2234bc347093d 0x1b3e247849109d6 0xcda31fc63f0aa5 0x129c24d46fd9192) (w 0x1c1603e88708dff 0xf8a1afc33f06bd 0x354470470781aa 0x2c00385e88e13))) (q (q (w 0x1c36c470b8f1a 0x1c3600687390016 0x1b0c003800b0ba5 0x14f2387c6c3001a) (w 0x2c429f463f8c7e 0x1c4e1a5802e8163 0x1a6a298c5610a61 0x1c3a38ac73508aa)) (q (w 0x402391c249048a 0x129c2764037806e 0x1b0c43283368f57 0x1c8c26e86b28fa3) (w 0x13ac26786c50fa2 0x190625986410a56 0x1904359c9bd0a95 0x126a320c70f0966)))) (q (q (q (w 0x12cc2a5848103c2 0x1b120f0c9310a42 0xa3c2a3472389ba 0x19043e8c52d0abe) (w 0x100c33e4641894e 0x2bc13947d38e82 0x1a22139c28d0a06 0x17a281c77907fa)) (q (w 0x12cc27947d58702 0x5960b289ca9007 0x1afa2d9c5b30be5 0x17ce3f6865f0306) (w 0x1b52297c52f066d 0x10c23f6c0d901be 0x56a218c331066a 0x3843f6404d809a))) (q (q (w 0x56e006861e81c3 0xe820d1c1a30909 0x122c1b843a1864e 0x108e244842286e3) (w 0x141a242c7390e19 0x99a244c3d30a6a 0x14d61c4833906ca 0xd7624d835d096d)) (q (w 0x174a25bc2970a8d 0x15ea30fc07f00f6 0x34308470d80fe 0x1ce63c880070016) (w 0xe0627583810de9 0x14c6268853113a1 0x1c005800d0355 0x340d2448d891a)))))) (q (q (q (q (q (w 0x1aac22b87728f23 0xae1d8802a8fdb 0x1122409c39308e1 0x6642374823872a) (w 0x209612e82a08333 0x186a420c8df0abd 0x1e14006800b000e 0x3400381a69097)) (q (w 0x214e08586a0834f 0x151a016c4a70059 0x46c429485b8a42 0x354063868090a7) (w 0x1b9c22a86e290c3 0x1c37348698bee 0x1a4a442c00b001a 0x1a6a445c1110236))) (q (q (w 0x32438d488f821a 0x2212448c8610cf6 0x3438548858eee 0x22a61d884488e17) (w 0xc72458c0d50545 0x1dea45fc2b702de 0x230e3bc88c189b2 0x232611a806710bd)) (q (w 0x15122efc3990bbd 0x1fd2465c493091e 0xf5c21948119022 0x1c6c448864a919b) (w 0x237e26c875e919f 0x238e26888e18eba 0x239608d806702a5 0x236a487c4590bcd)))) (q (q (q (w 0x1f0418d48db85ea 0x11642f5431b8a82 0x1174487491188ba 0x24560e5892c921f) (w 0x21c244dc3b71135 0x16ac0e0491780e6 0x246600d85ab8ad6 0x11843aa85430d3d)) (q (w 0x15c4488491d88a6 0x249e48d88049243 0x1592014c36d0051 0x129c2a3492b822e) (w 0x24ce2158548925b 0x20d426c88470a8d 0x640aa47fb8ff6 0xb741ce80d10546))) (q (q (w 0x24443d6881d0b92 0xc7443b84090baa 0x1d143b18835103e 0xbc438d86dd0eb2) (w 0x12541c5487782ee 0x112c0948926892b 0x4a62298755123a 0x1774279822f0fe9)) (q (w 0x13ac2648494923b 0x125626c875f0986 0xeac4c388b90251 0x114c23087550d3e) (w 0x143c28484950aae 0x1d7c178854d0eb6 0x12ec43b412989b2 0x141a24ac2f10aa6))))) (q (q (q (q (w 0x1254094c50f0252 0x5dc18e85d70c9e 0x25641c4449585e2 0xcdc34f837d0216) (w 0xf4421981630322 0x141e3ad847508f6 0x18fc32b84a31239 0x141c284850f0aa6)) (q (w 0x18fe3b182f10986 0x8bc251892f0635 0x261c31f84f109d6 0x15343d684950eae) (w 0x1d8c26c875f05e2 0x125623d87568637 0x253231fc16302ee 0x4a42a948778986))) (q (q (w 0x13643af82f110ee 0xdf411383888253 0x55c45684f3129a 0x193c42381290eae) (w 0xc742ea85d70636 0x1d7c31f82f10eb6 0x16ea094c54d09b2 0x253427984d30492)) (q (w 0x211c2928523115a 0x4a41588835125a 0x15343ad84d90ebe 0xe7a094c75d0d76) (w 0x13e427e85f90a2e 0x34425f811b073a 0x209416c82db019a 0x175440e85c90cb2)))) (q (q (q (w 0x55e12e82f1063a 0x211c24d822309e5 0x1d7c31f8157106a 0x1d8436e874509b2) (w 0x4a40abc4810e36 0x4a635d87310eba 0xc6e28683d30771 0xe7e2ab84bd087d)) (q (w 0xdc2094c3130251 0x15541bc8353079e 0x11bc2ab84710276 0x12e4480437188c2) (w 0x334068804506e6 0x1fa447b84710aae 0x182c405864d0f6e 0xb6c2e785c90aee))) (q (q (w 0x132022c4530236 0xa2c0a3814b0112 0x112c13781b50512 0x46c3aa81090a86) (w 0x172416d810b0d3e 0x8bc31f831f0baa 0x1cc4094825505e2 0x1d740ab86ba809b)) (q (w 0x1aec398804d0113 0x55e3fd875c809b 0x33406884091241 0x1efc15082690a82) (w 0x176440e85c90c9e 0x20d418e85d50bae 0x13cc25188470ec6 0x1b743ac874509be)))))))) (q (q (q (q (q (q (q (w 0x9a63ae82f10e36 0x55c3ae81f711be 0x55e12a828d050e 0x55c145c54304dd) (w 0x95417880450eaa 0x55e36e87310e36 0xcdc1dcc4a909e5 0x6440ab8756897b)) (q (w 0x152c120884682af 0x1d5c0ca842b0cd2 0x20d415c82b306e2 0x193418e831f0562) (w 0x17242c8880b0baa 0x1a7c08582db0b9e 0x95438d874502ae 0x55e27a873105e2))) (q (q (w 0x224415b8897117d 0x1fea25fc71b0d02 0xa34143826903ee 0x1d54145875d04aa) (w 0x95431f82f1008a 0x1b74398871b0252 0x9a626c875c808b 0x1aec026804511c1)) (q (w 0xa0415c8370808b 0x202c2ea864d063a 0xb6c2e785c90b22 0x11434f810b08c2) (w 0x13d4178871b0e8a 0x4a412a86bb0c7e 0x18fc0ab84950e62 0xbc435d84bf009a)))) (q (q (q (w 0x224398812904aa 0x3442b240458e62 0x2260f8822c809b 0x2382022c3130089) (w 0xc142dd41298492 0x12cc3af41578606 0xa0626884f083e3 0x214035428791c2)) (q (w 0x129c42d4085842e 0x55a145c2b1106a 0x4a42dd43718252 0x15842af820f0a52) (w 0x12563b2837186e2 0xc642ea87ad02c9 0x125434f82ef0216 0x1c6c15b86bb045e))) (q (q (w 0x1eb42ea88be8633 0x145e177810b02ca 0x21ba2c8c0450929 0xcdc26a88650072) (w 0xe63ad855b06fa 0x1d8c29e84a301e9 0xe4287852109fe 0x1d5422584490756)) (q (w 0x22201cc1090236 0x1eb40a982dd00c2 0x1efc01c80898b92 0xc1418e85d50bb2) (w 0x216a01cc1570386 0xe41588835095e 0x13fc24d403982ae 0x42408d87550892))))) (q (q (q (q (w 0x14f40e184a30112 0x148429487630b76 0x17643df855f0a1e 0x1356143831d0baa) (w 0x20d427fc5210abd 0x13ca01cc03909aa 0x1d6c2678337096a 0x13562dd88e1096b)) (q (w 0x157c2b085270a52 0xe41748287850e 0x19360c8847a8073 0x1aec39885910071) (w 0x201201cc0450eca 0xdb41d58337012e 0x1d6c22584491032 0x4243aa80610a86))) (q (q (w 0x1eb404487b702aa 0x55c45f81c30baa 0x1c6c398828705d2 0x224434080450eca) (w 0xe402286bb092a 0xec283846a8073 0xe2c42d8871067e 0x15f4042825309d2)) (q (w 0x33406880430ad2 0xb7414782950186 0x157c28488f102a6 0x14a444e87ad0b92) (w 0x4a418f85bb0baa 0x42c17786dd0e8a 0x89c11786bb0d3e 0x1143b2871b0536)))) (q (q (q (w 0x572042c7310072 0x133c25e409788aa 0x181404b41298eb6 0xc741d585d50eaa) (w 0x9a43af828b0252 0xbbc284855b072a 0x2cc22f813a812f 0x10c2b285810dbe)) (q (w 0xb7406680d104ae 0x163c478815305b6 0x17542eb87ad0b92 0x207c18e8409080a) (w 0x143c2908763106a 0x1b743ac8745012e 0x3dc08582ef0e36 0x133c2148474812f))) (q (q (w 0x1d6c2ad82690ebe 0x20d4497881e8167 0x2cc28785210ec6 0x1a7c17780970eae) (w 0x21439880450eca 0x1a02042c6bb0072 0x21435d869f0a2e 0xe638d87310072)) (q (w 0x1d92042c3c50a3d 0x246204bc2e90abe 0x14f43f9882503aa 0x1b743ac8763106a) (w 0xbb438d876104ba 0x9a442340b385d6 0x3de23f81bd0936 0x45c16f804302a5)))))) (q (q (q (q (q (w 0x10e06680d10346 0x3dc32a82a5056a 0x25c28784f90166 0x20742e486590f7e) (w 0x9742ea85d90f5a 0xbac176871b0ec2 0x3dc02182a4812f 0x20742e4865909f2)) (q (w 0x10e3b0825d0f5a 0x152c33483f31189 0x9240f482470ebe 0x91447040f78eae) (w 0x4a407b85ba8253 0x143c29680430c26 0xac441a82b50abe 0x85c38d80970642))) (q (q (w 0xbb4174822f0eca 0x10e35d864d05d6 0x1d5422482ab0eb9 0x25e16c81090236) (w 0x17542e4865905b6 0x1aec021822f063e 0x10e38d876104ba 0x55c2ac84b309d9)) (q (w 0x196404b808881ef 0x2263b0825d0b92 0x20d42a3826903e1 0x2242ea831d0562) (w 0x1c6c2af81570386 0xe5422487548113 0xb6c27d81090236 0x16ea04bc5c90cb2)))) (q (q (q (w 0x3dc2b08281096a 0x14b429582690ebe 0x25c2ea831d106a 0x1143b280890a1e) (w 0x1cc438d876104ba 0x18f40dd862a8113 0x1394077853d0c42 0x1d643b188350642)) (q (w 0x6ea04bc4d90dba 0x12d42d3875f09b2 0x14ac2dd81d10ad6 0x1efc27c80b30a5a) (w 0x17542ec881d0cb2 0x97410b86dd0eb2 0xbac176871b0ec2 0x74c2d540b38a1e))) (q (q (w 0x9743f988250036 0x14f200dc2eb05da 0x6c40e863d11d2 0x20d404b83210ebe) (w 0x97436e87590ec6 0x143c175871b0ec2 0x135200dc2e90abe 0x2cc00d852d0a56)) (q (w 0xba42af856111c6 0x1d9410b87310112 0x26bc2a5401b808a 0x25e16884cf0966) (w 0x11439880430035 0x1d7a00dc0390d76 0x26bc3e584cf09ce 0x24cc2a4875707e6))))) (q (q (q (q (w 0x90a059c75b0ab6 0x16dc031875d09b2 0xc1c0fe85a10346 0x3de36e87590ac2) (w 0x1d6c04b84d10b75 0x3bc31081ba812f 0x3dc04b875f09b2 0x2cc287852d09f2)) (q (w 0xad415980cd01a2 0x23c40a982b1106a 0x1b743ac831d063e 0x202c0228765042e) (w 0x17242ea85cd0c5e 0x97416d85cf0aee 0xbbc085871b0ec2 0x6c07bc7310d3e))) (q (q (w 0x10a00dc0390d76 0xb6c085869f06e2 0x8bc18f85d50b92 0x9ba021c6bb0eca) (w 0x1d5414385430606 0x17542e482db0236 0x1d943988835063a 0x2382094c255008a)) (q (w 0x24d42af8303012e 0x1d9404481290a42 0x14840594089808a 0xc7418f82b1106a) (w 0x173c2e4880b0baa 0x1a7c07b810b05b6 0x1d9439880430112 0x6c12a86bb008a)))) (q (q (q (w 0x158c0c787d48087 0x6d414681470296 0x9c400480ab0142 0x8543ea408984ea) (w 0x2840a3814b031e 0x9cc24180090156 0x2242af85610a02 0x10c17482ef0d3e)) (q (w 0x1143b287310036 0x97401c87608037 0xe638d873104aa 0x268a021c4bf0d75) (w 0x1d542af84490a1e 0x1704084811b0c5a 0xc643b08825119e 0xadc35d88910eca))) (q (q (w 0x10c174871b0d02 0xba414387648113 0xe400d80890086 0x1122044c731008a) (w 0x1edc3aa88cf0212 0x13ec1ca85c50aee 0x20942e0862d0a1e 0x157c398871b1122)) (q (w 0x10c17480890ec2 0x1c6c00d8681056e 0xe435d80450eca 0x6e18986bb0c7e) (w 0x227a01cc3d90299 0x1d72021c5d50b92 0x226381804589ba 0x6fc14f401b8036))))))) (q (q (q (q (w 0x44c49540978576 0x136066804c8143 0x15ac059c5a70375 0x3de2678336819b) (w 0x6ec27c808509f9 0x15ac2b985a70c72 0x2be057826e810b 0x1aea094c5270abd)) (q (w 0xe7c16e413b9122 0x13cc26989ac82af 0x26c130415d89e2 0x1c0a0d1c2dd05b2) (w 0x2320ddc01b061e 0xf1c28e408d80b6 0x11ea0dfc53d0a82 0x1140dd4195832a))) (q (q (w 0x6ee15c831c808b 0x98a0f8c2b90d31 0x114c3b942158b7a 0x153c29f42438f4e) (w 0x13ca123c63d063a 0x136435342538956 0x163408e42618d4a 0x13743cc411d8002)) (q (w 0xc8c19383e684d3 0x68404d821484e3 0x85626c876e8137 0x9ce15a823d0641) (w 0x248a13ac4dd0039 0x159a140c0d51066 0x2002143c5d501aa 0x17ec383428b80ce)))) (q (q (q (w 0x84c10687aa8537 0xaae4688258841b 0xa2a15dc4d90ef1 0xd8401d428b846a) (w 0xc8e08688d28633 0x2e21b0c4af093d 0x13ca155c3f30556 0x19ea1b8c4b3049e)) (q (w 0x19da154c8890552 0xe7e1ee88910196 0x69a1e2c30f0039 0xb3c2a441a78016) (w 0x115446843c78a5a 0x115419144058ca2 0x10263c6870a8647 0x11ae33982b90cc9))) (q (w 0x1256353810d0edd 0x175416e8219063d 0x8662cb87ad0b96 0x12d61fd82b912f1) (w 0x1fa410e821f0791 0xf26178811b0432 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,117660227911766),(14,1425454),(20,986404330495336599),(21,1094495120471548039),(22,9187564040474582171816),(26,65288783422205408773849233),(27,65289410570967669760229521),(28,8006846298075407032460),(30,37783396492985339107278880),(31,19109802615014329022975860717146882080),(33,11843327642267988451354),(34,14362820694),(36,12987052816778589241376),(38,117570471175457090184601610),(39,16926990841650492131713038),(40,13557391499),(66,503638508511097502809284319162434658304034),(68,14362722390),(70,6494033124652764766350),(75,11437526291494759424041),(76,846853145309220565352855535686),(77,282270278373146871828672757766),(79,846764701413171340),(80,117570471193471488694116358),(87,950361788171845811),(88,36574286124867380446691360),(89,26106216547),(92,14564114486),(93,12618482736770088370263),(102,32040224014487368405155874),(112,716156463526002742),(116,136905573720233),(117,14429675667),(119,15089945614031377539106),(122,127558516859049),(123,9335137999114659856584),(142,1825580289944514897476308764278790),(146,37783396492985339040170016),(148,139104530112700),(151,12618090910408166268950),(157,7896026205551489368087),(158,212523165492200682788326650029407069528578917757329434),(171,63145348290970494991996903881989120026),(172,139104932995277),(173,1026919683100868776),(174,9187564041576107081901),(175,37783174879837282938126358),(178,10551785325185745502233),(202,15100747921),(204,309521584070576447957808676896),(209,52174511276858908223245567086349860904),(210,91819019944070),(211,1026919682631098536),(212,98416089710726),(213,124804368777350),(215,14905419600110310195234),(216,99515601338502),(221,1441218405239021600),(223,931043344219167655751412285492),(224,1324083581899038726),(231,819750800968704134),(238,100067437764751),(240,1139547611097399465),(246,136905573990569),(248,819740902209036316),(252,10994736874783114616842),(253,102266125508746),(258,6715331001493094449206),(260,2271899778577775247328590166507581),(262,136905372442797),(264,61661120465599488792330378),(266,131956025942106),(268,10588701346725672255514),(280,14905419600110645796898),(281,29319845736440270149992480),(285,93696068076206599713513494),(289,9298276025712023183453),(291,1020159311048953521966351319072),(297,16174678185),(300,10551929453568162258958),(304,16107405340),(305,11289920815357093109778),(306,1121529911972389045),(307,27506309415048039130251290),(308,16643981359),(310,819754099772031030),(311,837769598330101906),(312,188022327369750),(313,1441182120080048145),(314,1425515),(319,4612122915973512822813),(320,26296202859679909463449626),(323,11843201539279130345503),(325,2213820975621899206673),(333,15237406969485557424159),(339,132503433453703),(340,136351656902713),(341,537320986753730234229943689230),(342,14698602701),(343,14429569159),(349,15033311328),(384,139104597008541),(396,1049431081818857606),(397,8966135553199758000274),(401,29319808829410534100279318),(406,2271877479334687806636249575604240),(407,14794739153262386675778),(409,37782916774041237999452192),(413,179225227747334),(430,1117024664151195814),(431,14564270246),(432,136902486597798),(435,1486246156249423882),(440,136905372278929),(445,12214738998),(447,12214255663),(448,138554640236685),(449,14698496147),(451,118211057164423),(454,12618482751613226860566),(459,14631510217),(461,1441249195926708256),(462,123615100291544634567647238),(463,6715326495140123959319),(464,282280555275775397087943393298),(465,12470512453668838203410),(466,9150666049830000468166),(467,12618090910408166268998),(468,118211795427475),(471,15168102535),(476,16174882992),(478,14315123789751940145186),(482,1499182),(483,1139547609419391129),(484,4612095878432226017311),(489,133605831123122),(495,132506990387373),(496,1292583676697788442),(500,3579078226248215167005),(501,972895730300936330),(514,240187873930778806523334483997),(516,1089970077414260850),(520,1121521666105204940),(522,123709488177312),(525,16711958729),(528,125358554316999),(529,2535581007851665260734022372622370),(531,1121521666642092236),(532,1026944424662892697),(536,1008925627905581208),(540,1026941125792424090),(541,68311614263863674535338006),(545,2213875027614258954266),(550,14497276039),(561,2515266406971510306941989988876316),(565,1116992772810154000),(566,2029358041783033077782),(576,1982691),(577,8966135548799832473746),(578,837768498281513018),(580,9298276039463032750258),(582,124806650757288),(586,8855419025868774957083),(594,1621357445551554600),(600,14631493836),(602,36573585126071830688751648),(603,1121523863249158325),(612,132506990272655),(613,9335174029560946196680),(614,13429734148749316948012),(619,138554371571884),(639,139104933011644),(641,1008889886528970839),(645,1094498968963571890),(653,13724918087124272185396),(654,13724936101522781667380),(663,9335156008563756302517),(664,76473708765689468830515373),(665,73450582456316567458594962),(666,60149298811020685395771418),(673,133605360902291),(686,139104596959389),(690,14351864145614343323654),(693,14315123789751604543522),(694,2312442300355490579888528234397714),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,15570755719),(699,3514655),(700,3547451),(701,10134601863),(707,3449113),(708,3514649),(709,3547417),(711,3416349),(713,1622031),(714,1017931725500956806),(717,1117015865104793657),(718,3547423),(719,14499591230488700059682),(721,14794739135668052885538),(722,14499591248083033849922),(724,1139547611231617208),(726,15168364710),(728,2150183021712667094620374800023562),(729,2711851),(730,133605831155925),(732,3186995),(735,1026938926769209543),(737,3449143),(739,3547447),(740,3383611),(741,3416379),(744,13872496542762679066649),(745,711649014735487006),(750,3547457),(751,111829918476942290041921591),(752,2028448957264014187361744988487686),(753,7564079388915934544008),(754,3318099),(755,14942313105852063088706),(756,1089951383434608754),(757,15052993570294320398402),(758,1080944184179867760),(761,123155906691105),(762,3187027),(763,702641815480746012),(765,3383639),(766,470969905621178990970151087914569603039238),(767,3449175),(768,3514711),(770,3383643),(771,2842911),(773,3514715),(775,284753715345052498618726211606),(776,1116972981198831736),(780,1589839395187032124),(781,80273610948714),(783,788216806007496734),(788,157783945576480),(790,3416435),(791,3449203),(797,1441184320109936669),(799,117653515804703),(800,9335174030106943537182),(801,11585037204685372932122),(804,138554640236747),(805,284744042757759830836367278102),(806,15100780697),(807,3416445),(808,86441553801710807428620317),(810,11437499272096421175334),(812,3383667),(816,1876183),(817,940929335145937252125610827802),(828,1761422),(842,139104596959411),(843,15571017894),(856,14497276051),(857,1121528813937426601),(871,1876080),(872,616561847416868611005405929655),(874,819735405792378934),(876,837749804301860922),(879,14315123807345938333762),(881,981864992377716826),(883,1008886590141939808),(884,7822338331537795268742),(886,14631403718),(888,1292583126337929242),(890,138554640236748),(892,139104597442764),(893,1134987379708313724),(894,8966144560948097646746),(895,136905372745894),(898,1302663),(899,12617969311018801094687),(900,26296202859679909463449614),(902,11745288327),(903,810742502202261534),(905,747680011046158471),(906,8264979100320718872634),(913,10603585566),(924,1116991675178483832),(968,68915413320611904489603206),(980,1094495120471548102),(981,136905372827824),(982,3383583),(983,2629919),(984,1445673074652561430),(985,157783945510944),(986,9150666047626010296409),(987,10551947470165694996502),(988,13557424273),(989,127556637827241),(990,157783677075488),(991,3449209),(992,3088705),(993,8264979067335235330075),(994,1026940026482163865),(995,517249969341432039186687935647780430217282),(996,36574286124865180886564896),(998,29319698112917294823981078),(999,3088695),(1000,139104932921525),(1001,9150422813659485626426),(1003,9150666049830000328902),(1004,1139547061408899277),(1005,1026937276897755275),(1006,8855419025868775497821),(1007,86441553801713007995387935),(1008,86441775180671684450902047),(1009,1080949679992578107),(1010,1163335),(1011,8412683683694915035271),(1012,10551947470165694996494),(1013,10551974509357457203214),(1014,9150566931049000927325),(1015,131953878458426),(1016,1094477525801844870),(1018,1441220604195176496),(1019,10551974489564368805902),(1020,2629947),(1022,12876277769596593307714),(1023,1139547611231568050),(1024,2213825479221526577166),(1025,136905372336297),(1027,29319845686869884500394006),(1028,55314591967526261657600136),(1029,3514721),(1030,2892097),(1031,1896046233139855382),(1032,37782916774041237999517744),(1033,12987016787981905428497),(1034,2580767),(1035,1761482),(1036,14698520730),(1037,3579082729847909646368),(1038,3383607),(1039,4464634531777025081376),(1040,2629943),(1041,14698102867),(1042,11437499272096421175318),(1043,2810167),(1044,1292563883072208918),(1045,2072805),(1046,2810143),(1047,26599578080272879938953242),(1048,3088727),(1051,9150593984536427307062),(1052,16980418748),(1053,1621353595046060072),(1054,1139547611231699122),(1055,3416411),(1056,16980541613),(1057,16174620721),(1058,1139547611231748312),(1060,139104395829424),(1061,98967590600810),(1062,132504440135849),(1063,891808394335355014),(1064,26599578080260235488051214),(1065,981870484633411611),(1066,14698561675),(1067,16107421726),(1068,138548934582331),(1069,1139547611231748280),(1070,138548934950973),(1071,2066251526631850164238),(1072,963853886832238615),(1073,16174620839),(1074,132505715417264),(1075,1966254),(1076,67707889381477186628796509),(1077,15033172015),(1078,15033811040),(1080,1163399),(1081,833263249520951440),(1082,209460992081952),(1084,7969898772231695442056),(1085,16616688732438838669006218255830958086),(1086,2028404384168011861222355525255174),(1087,1693481561117065272),(1088,13872496542212319518776),(1089,1441218404903419936),(1090,1008905284121591904),(1091,136346555850807),(1093,711654509138894875),(1094,9150422825756194070571),(1095,6862891406993494630427),(1096,963870386016215063),(1097,13873091020661667110968),(1098,1117027414004408500),(1100,2213861520664204410902),(1101,133605361148051),(1102,16980476085),(1103,11585073225236054728730),(1104,1103514963975757970),(1105,136903694557337),(1106,16175136817),(1107,56221839815635784063762582),(1108,133605361377434),(1109,131953073455153),(1110,9298280541963282972876),(1111,1646734),(1112,11437373169657520111647),(1113,118211594215559),(1114,13557424287),(1115,14430060745),(1117,1026944424662982860),(1118,851282596235452572),(1119,1441184869798633497),(1120,131956428595296),(1121,16107962464),(1122,12987016787981636993041),(1123,1094495120471548054),(1124,2066247023032222793745),(1125,16711983320),(1126,9150688561780017922200),(1130,10551929440923711389721),(1131,27808651491856696322809878),(1132,7047012391),(1133,15089999657227509891106),(1134,1292566082363932698),(1138,86441553675605619815735313),(1139,16712081584),(1141,16174096433),(1142,13873036977466138624049),(1143,113650834045416353091026969),(1144,10551803340134145040406),(1145,1121529914053034197),(1146,14430126230),(1147,12765709902292852490266),(1148,891808394939449488),(1149,1269899),(1150,1562802403186245664),(1151,29319845736440270149648410),(1152,32039338462675541940060166),(1153,64382089016960390979043464),(1154,1396214294534086678),(1155,16926990841650492131721238),(1156,26599578134303431016497166),(1157,132506319249577),(1158,37783211944482009621430304),(1159,122408351372412926619615298),(1160,123315045737123898500644930),(1161,1540347076943732758),(1162,15168036999),(1163,1187975),(1165,1654919),(1167,16711950551),(1169,10551929453568162258970),(1170,2515308503280075497729613917339700),(1172,136904365760681),(1174,136905574195384),(1175,1843289),(1176,136905574195416),(1178,139104933011692),(1179,12765561280205473407007),(1181,1121530461929537689),(1182,15100797081),(1183,11437373169657520209951),(1184,9002984002601855721625),(1185,16175169641),(1189,14497276114),(1190,16712081644),(1191,1843233),(1192,1139543210634625168),(1193,15100780689),(1194,4464580488581228134432),(1195,8892393559566422835232),(1198,91819019985034),(1199,12617969311018800898073),(1200,12655605911796836663328),(1201,277330306792363168098576302114),(1203,581647),(1204,10589516532345838239769),(1207,3579082729847842537501),(1208,139104597450957),(1210,139104396083373),(1213,1139547061408858329),(1214,1089990971088363721),(1215,132506319397062),(1218,127556637876393),(1219,16913408201),(1220,1085485721790783671),(1222,1819479540909793286),(1224,139104060137627),(1226,63475173277808086433841299),(1229,94909679945351480543248443),(1232,125359426822348),(1235,75264524164657477891391517),(1236,37782916796576829731733536),(1239,1121521666105114777),(1240,1441220604195176480),(1242,1441220604195110944),(1244,1139547610493149365),(1245,139104597008565),(1247,139104060022941),(1249,1094498968963268755),(1250,9187563984943204229152),(1254,130306826453197),(1255,76473745663674071132086487),(1257,76473745663681218561605832),(1260,136905372655821),(1262,15571108055),(1263,133055605555405),(1266,12619041168280206852168),(1268,113650833504979999760252960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87410fc21f0885 0x12fe10c8153097b 0x122e24584870a75 0x152a269c2ef0431) (w 0x35438e44d5894e 0xde410444e58eaa 0x22c2104c5510aaa 0x217c2cc821b0b86)) (q (w 0x208445844e984b2 0x236126808c89f7 0x13ee0bb84fb0641 0x217c2cc821b101d) (w 0x88427d450782aa 0x114c37d4517843a 0x1cc0e687128a3f 0x3fa0e6c03101ca))) (q (q (w 0xc0c0a3453d817e 0x22343cc40bf817e 0xd616480348a9f 0x1972164c24f04a5) (w 0x15222a8c17d0306 0x15022aac2cf0a4a 0x1aaa2acc2b907f6 0xae439c41f183e2)) (q (w 0x12bc2a3426d84da 0x342f642d185a2 0x1db22b1c00b000e 0x19b22b3c79b08a6) (w 0x15a639d86c511ca 0x23c218dc15b0635 0x15a43b6457d82d6 0x10160b584048ad3)))) (q (q (q (w 0x16360bb81810ced 0xc6e006848d0635 0x3400580070dc5 0x158e3c485628b23) (w 0x20f22c8c76b0b21 0xe941f745a182b6 0x10d619a84348b4f 0x3c607680f10355)) (q (w 0x169e1a386610b4d 0x252c4be8029102d 0xd1c33083a50fae 0x123c24c402986ba) (w 0x2c003879086bb 0x16ae38a87328933 0x205c278837d0dd9 0x7a424d45b7868e))) (q (q (w 0xff43af45bb838e 0x140c3ae45bd8d16 0x173626e861a8a07 0xe7a30fc0810c3d) (w 0x6d4298439f853a 0xa2e0b9828a8a63 0x21ea310c1731191 0x6dc0ae41a18342)) (q (w 0x6de29386f882bb 0x572315c2f11021 0x5ac191415d849a 0x9fe0be827e82d7) (w 0x1cc20d3c20b034d 0x100c34443238fa6 0xfec39a46398eba 0xfec3b246618e62))))) (q (q (q (q (w 0x19c33646698f02 0x169c0f180288d03 0x1112014c9dd0b5a 0x42c16d41e38762) (w 0x1dea2d3c2f3088b 0x1a7e3cf875f07f6 0x231236ec6610e81 0x1d2c211417582ea)) (q (w 0x1efc4f444238dd6 0x1b8e30e86170bba 0x11cc27384e312a9 0x5dc34944e38dc6) (w 0x5dc2e946e382fa 0x1c2e13589c28e07 0x1a22028c05700a1 0x1bc43f4405789ba))) (q (q (w 0xa3614686948e27 0x143605580ad0a19 0x1a560c181810cb5 0x1b0a38ac3d1066d) (w 0xda421346c382ee 0x1cc6029838a8e37 0x6d410988950abd 0x1244275475592f6)) (q (w 0xd741d2448f891e 0xfac0d585ac86bb 0x154a1d2c3470d62 0xda445d43eb90ea) (w 0x4ee1cf813a8d63 0x73a3abc0c311e9 0xd8c43182230042 0x8625484f3093e)))) (q (q (q (w 0x108a1b1c37b0e4d 0x1e40b0437b898a 0x108e38281aa80f3 0x22b2262c5bf0f51) (w 0x77c401448f891e 0xb601684a70936 0x1a2a0efc2150ed9 0xadc10ac68909b2)) (q (w 0x9c01183ee8b7f 0x5cc0b4865c804f 0x10f608d843c87df 0x1de2303c7b70c0e) (w 0x60c336465d82ee 0x1d6e0bb86bc8eb3 0x19d232ec65d0d89 0x604344467582de))) (q (q (w 0xf261e483c48ec7 0x1d9645f80c70f61 0x24c23acc7590ef1 0x5fc335476b8a4a) (w 0x1d9a34ac6950d0a 0x5a433a475b8eb6 0x1e26189801c8ceb 0x1e460bb88fd126d)) (q (w 0x1afa3b1c7630ef1 0x1b8e37186a302d2 0x4023d4c82902a1 0x23c23e5c0b701ba) (w 0x1e52314c2ef0c52 0x1a4a3e9c4db09ba 0x19d633a867702f2 0xd823eac7ef0e75)))))) (q (q (q (q (q (w 0x72c25041c38386 0x5ec32f41cb869a 0x5dc36543618d26 0x5dc35a47d78efe) (w 0x12342d047ef8e3e 0xd861f783608b43 0x8b21f7c16308f9 0xa8c1178061037a)) (q (w 0x16742e3832102aa 0x20ac4e947f38bba 0x224409d86b48ff7 0x201641683e68277) (w 0x203e0a887b7111d 0x512408c06702a9 0xa4c169482180b2 0x1fa43d789b09053))) (q (q (w 0x20d62ea89b49067 0x52a423c06f0715 0x42c0a9486f8146 0xc00480f290eb) (w 0xf0c04e85e081e7 0xf3404985e0813b 0x17861d988f4879b 0x24c21efc4d107bd)) (q (w 0x83c47348778a56 0x15dc0a8420f929a 0x24c0a8487b8142 0x582049c0c501f2) (w 0x19c408f80c580ea 0x58c0be86a90306 0x17a2444c1770d92 0x1562446c07100da)))) (q (q (q (w 0x6c27587bf0946 0x1f1426185d90f46 0x17431587f5135e 0xac4047808b045e) (w 0x1ca43c6810101fe 0x504045462b8e7e 0x18ae229862a911f 0x50c20482930abd)) (q (w 0x23c046808b049e 0x223c07f862b0f4a 0x23426d879c811b 0x48c2f487710062) (w 0x222444681610242 0xc4418683130e22 0x5f435481830ce2 0x5dc36481810d1a))) (q (q (w 0x3f4045408d82c6 0x1640908145011f 0x36406f888d0bd2 0x1a343548671011a) (w 0x6040be81830d92 0x1502046c16302ee 0x3fe2ec87bf1286 0x236046894f0ef9)) (q (w 0x50e02c81210289 0x1e5a204c6370a39 0x74c46d451d89ba 0x7260e484a08bd3) (w 0x18ae12e810b0501 0x1192354c25d0501 0x1122232c4010ffa 0x842388c12710de))))) (q (q (q (q (w 0x9bc05583070012 0x9be12e82a48423 0x1c4a3bec4d1137d 0x106c37447138236) (w 0x340058007099e 0x14b4107894d091a 0x24c443b81e10926 0x6c41d683da8927)) (q (w 0x18ec3514295852a 0x5bc23643db8e6a 0x5bc3b247fd818e 0x21be201895e8ecb) (w 0xdd41b385b303f1 0x10f422082010096 0x15e430582df05b6 0x46c27e86330c62))) (q (q (w 0x7e60b788d48097 0x1aea100c30b0039 0xb7e31f8045061a 0xce01980e51011) (w 0x54a1b3c45308dd 0x16ce117843d8f7a 0x22a00dc30b0035 0xa3c25b460b80b6)) (q (w 0x1514414854a896f 0xe2c1b484208c7f 0x14b42af44218712 0x1aee0ed89628a5b) (w 0x12743dec1dd0715 0x6e00d80889013 0xf44276886501ed 0x216c422850903ca)))) (q (q (q (w 0x10fa044c5210966 0x177a07bc5570972 0x35438388250a72 0x18bc2ff860d0b8e) (w 0x17aa276c3990c12 0x23ba29cc3f507f2 0x11e22efc5d50c7a 0xa0c43e44798172)) (q (w 0x3e40ec80130406 0x55407d83210126 0xe3c1c886de83b3 0xe3e0b4863a8507) (w 0xc720ecc1d90639 0x139435e45eb8f62 0x1d021d3c3a707ca 0x23412c46098572))) (q (q (w 0x1cf2306c7290d92 0x169a317c76f0236 0x209c41245a7902a 0x1dc33c47b187ca) (w 0x14410581fa904f 0xf041d14051845a 0x72105c3e507ce 0xf06189822d8a3a)) (q (w 0x18428ec6790ec1 0x1b2404687e90fbe 0x13643cb48298782 0xe2c24b805090ef) (w 0x92c03b84f309e2 0x21dc3ce822d00a3 0x1e8c4d784d48497 0xac415b82b90d1a))))))) (q (q (q (q (q (q (w 0x35428e44978f1a 0x1e940ac87a28a3b 0xbc4346c2b9092e 0x23428e880110be) (w 0x1e8a3c6c3c10d92 0x1e8a3d2c2b911ce 0x18d425184a7037e 0x6f40dfc5a30936)) (q (w 0x26c418e82a305d6 0x1efc2e185d50f4a 0x14740aa85990f5a 0x1b2404686f30f16) (w 0x8bc11e82390782 0x8f6240879d0f1a 0x2344da868d0641 0xce410587608b47))) (q (q (w 0xa8c0de84a10b5a 0xe242fc8369092e 0x5443b88113073a 0x1eb440e85fb1052) (w 0x147404686f30e9e 0x15aa24bc3c10d92 0xa8417585c510f6 0x8e43d281a1063a)) (q (w 0x175413985a3045e 0x194031851d092e 0x1bcc3c5874f047a 0x1e741e086c9011a) (w 0x2840a9423d8902 0xbac0df40d181a2 0xc844d8831d0472 0x9cc24086f30f16)))) (q (q (q (w 0x3443f941bf811a 0xbac323856b0b3a 0xc8418e81bf0472 0x1e2c3a782730f4a) (w 0xf04364808d0de6 0x1d82046c30f0e52 0x17543d6860d0b5a 0x89c114822b011a)) (q (w 0xc3c394823d00c2 0xf04240879704ea 0x19c443b879d0e7e 0x63c01b408d8496) (w 0x17e0c7805e806f 0x34615b80c710bd 0x6fe15b816f009d 0x8a606a880504b1))) (q (q (w 0x1634342816f0d7d 0x8f62de877a8457 0x24b2125c6c30eed 0x152a163c2c70a4a) (w 0xf921e0c2cd0856 0x12861fe84978196 0xfc228ec5a711e1 0xfc61a383b501da)) (q (w 0x163619b886508e9 0x11ba2d1c3950451 0x12440d345a787f6 0x149c1d58508834f) (w 0x16f6423884e8923 0x141214dc3950535 0xcd40db45058a42 0x50e0c38142836f))))) (q (q (q (q (w 0x16c2068c16f01a1 0x121c35d419f833e 0xe00185bc866b 0x27214ac2970529) (w 0xf741d3409d864e 0x23e0c7808e852f 0x222108c2890421 0x1ecc0a940898366)) (q (w 0x2c20d9c067046a 0xbf424643a787f6 0xae435a42fd85fe 0xb8e171844885ff) (w 0x1b2a243c28d02b5 0x182438b42ff85fe 0x1c9c15c879e8b63 0x13fc10989348b7b))) (q (q (w 0x182615c89b08427 0x1d0a306c2f10ec9 0x18d642c869b05f6 0xcca2aec5290ab9) (w 0xc442f9433385e2 0x1a8c0bd866a8ce3 0x107c1f6417b8aa2 0x1a1612488028aa3)) (q (w 0x1a3605680ab0ffd 0x14a414687150a11 0x341e986e88d77 0x2c0ad8007091a) (w 0x7fc0cf400b8d76 0x3616d82d9008e 0x22da023c3530279 0x158209ec33d0e62)))) (q (q (q (w 0x7fe19b819f899e 0xf120abc2f302ad 0xc3c13a433d89b6 0x1aee187872687a7) (w 0x1b0e39288830f31 0xa4608382910201 0x1ccc086888b0d35 0x20b4437410d90a6)) (q (w 0xf861f081508d93 0x13520f6c52103d9 0x100c2ef46e98856 0x1b1c0b486a68de7) (w 0xe2c02983a48e2b 0x11ba029c44d102e 0xc7c18e8471008e 0x1eb42c785d50c26))) (q (q (w 0x1682023c2ef0b2e 0x16a40f688cb051e 0x26240e7444d89fe 0x88c25883b11166) (w 0x12a4432849f10c6 0x20e40cf83370686 0x1c7c14086be839f 0x163e1ab83cc8687)) (q (w 0xc62226c2130899 0x5cc36341ef83de 0x193432d43198cde 0x582394c16f02e6) (w 0xd8206fc07101be 0x7e434447298e52 0x121a398c75d0d8a 0xc3c43344879056)))))) (q (q (q (q (q (w 0x18bc0fc868a8e7f 0x129c2ba474f8d8e 0xc44115475d8e7e 0x26c43d787b68ec3) (w 0x8e011857a8ee3 0xd243f385e3070d 0xc44125803100e6 0xb1429e434982c6)) (q (w 0x3041a0842e858b 0x7140198035005e 0x92c162860b000e 0xc41a483110dc6) (w 0x1d740b1867100e6 0xc1a017c76101ca 0xfba019c55f1082 0xd637186750832))) (q (q (w 0x180c2fd85dd048d 0x138427389a881cb 0x4840368160838b 0x92e03a8678848f) (w 0x19b2162c80d1361 0x123437f43078482 0x1ef42d643418932 0x12cc3594349868e)) (q (w 0x12ce06387b6870f 0x1e620c3c187048d 0x13643cf424789b2 0x153c18986ca89c3) (w 0x54403280a08a7b 0xc2c046454f82aa 0x15ee47d844a811b 0xa8a046c08d0459)))) (q (q (q (w 0x100c24b422d857a 0x17fc3f283e48807 0xa0c23944978b32 0x176c40d880b08b2) (w 0x1eea141c9b505e2 0xf4c34441e983d2 0x58c154895688b3 0x116426c868b08f6)) (q (w 0xfcc344881706fa 0x1a1c20b868f1176 0x178e45a819688b3 0x1164029c34700a5) (w 0x113c22886de88b3 0x13fe27f808c8c17 0x1162285c50b0119 0x31c33e4459818e))) (q (q (w 0x1a1e3ff808c8ce3 0xd0222cc45910c1 0xd82359c20f0ed6 0x193c07b4361832a) (w 0x1a1400e40f7907e 0x3e0c1800e8d0b 0x1d8636687f50d6d 0x196e32f816f0cb5)) (q (w 0x196c0bf81730ced 0x46c17882da82ff 0x974159800c8cb7 0xec4046400d83ae) (w 0x1496292808c8763 0x232294c5290119 0x1fc404645098a12 0x120627a84808ed7))))) (q (q (q (q (w 0x232280c5010119 0x149c04645218a42 0xeae1d5808c8a4f 0x2321ddc4f50775) (w 0xed404643b7876e 0x148e291808c876b 0x2282135c26b0119 0x24d4046477789ea)) (q (w 0x996132808c8f17 0x2320dbc1b70119 0x273c046478d91e6 0x1e764cd808c8f2f) (w 0x2323d1c4f50fb1 0x150c04645b58b6a 0x14ce299808c8a87 0x23237ec6fd0119))) (q (q (w 0x122404647a5907a 0xae015808c8913 0x232298c4f50a61 0x120c04647b390b6) (w 0x1eee454808c8907 0x277a2d4c5a90119 0x226c04647bd89ea 0xa627a80288fb3)) (q (w 0x1d52385c70b0119 0x143404644f589ea 0x78e0f1808c8a1b 0x232262c4c50119) (w 0x1414046431b8636 0x1d56422808c8a0b 0x2323f2c7fb0119 0xb1c04640898112)))) (q (q (q (w 0x1246248808c858f 0x2321f8c3f10119 0x1a3404642138426 0x16862d0808c8d1b) (w 0x2322aec55d0119 0x2c04641ed83da 0x73e0e7808c8017 0x232094c1290119)) (q (w 0x231c046444d889a 0x1ace359808c8fcf 0x1cf2046c5550119 0x115c0ab45558fc6) (w 0x207441241118222 0x14ba22bc5d502af 0x6e42b0855f099e 0x1d9c1fd87728373))) (q (q (w 0x2f605e814a8a5f 0x5220a5c96902a9 0x1b2204fc09f026a 0x10d209ac8d50732) (w 0x58c23c41498662 0x1a640be871f0663 0x1b403886d4886b 0x50406f86d480e3)) (q (w 0x58c0708101016e 0x37e21a80590172 0x10d406f89530fdd 0x50623d87ee81bf) (w 0x22c037816301c2 0x22a364c0df02c6 0x50206fc16301be 0x40405b80df00e2)))))))) (q (q (q (q (q (q (q (w 0x10d405c81630d92 0x11e403a87ee80e3 0x254c21a407582c6 0x3f40a180e081bf) (w 0x58c3f7820502c2 0x1d40388031086a 0x11ec38f407181be 0x1c433281630306)) (q (w 0x1d6215808c80e3 0x19ec19881810e3d 0x1884100408d80e2 0x38605c847481bf) (w 0x1e2207ec4d112e9 0x101435b414189ba 0x1a6c39987350cc2 0xf6a0a1c29d0036))) (q (q (w 0x5043bc41618b36 0x60e07386e68303 0x816299850d0f75 0x1f9a015c0b90055) (w 0xac36a80a50172 0xec40f1844900aa 0x156473842e8057 0x135449882930681)) (q (w 0x18fa122c249048a 0x90c3bf41e183c2 0x1e6c0e287788487 0x144443f429389b2) (w 0x1e1426c86ce8663 0xae41fd84e287b7 0x10be38186e6880b 0x1502037c5f300de)))) (q (q (q (w 0x11e61f184359062 0xf6c09e87db0709 0x1edc08d86f0827b 0x8e01181aa8a1b) (w 0x1cea299c2750ed9 0x134c352462184ea 0x1a02269c2750e76 0x208231fc01d04ea)) (q (w 0x20443364661831e 0x19a43d3467b8d8a 0x1a0618988668cd3 0x1f1219bc3db066d) (w 0xf6c45d46c987b6 0x109e1ed84268d9f 0x1a214c3db0851 0xf6c208400787b6))) (q (q (w 0x132e1ed84ca8823 0x26ba378c3db0f2d 0xf6c0ad470387b6 0x1bf61ed86fc82b7) (w 0x1c6a21cc3db0871 0xf6c358471b87b6 0x13161ed84c48d63 0x126218dc3db0635)) (q (w 0xf6c2d0449987b6 0x7fe1ed81fe8b43 0x2a210c3db0841 0xf6c1a0400b87b6) (w 0x16361ed858c8683 0x2682359c3db0d65 0xf6c122478587b6 0x8b6065822c848b))))) (q (q (q (q (w 0x18a21edc7af11e1 0xb4a0b4c16901aa 0x10b41ad82750386 0x66c10842d38ef2) (w 0x1c0c1ec808906e2 0x8344b887e5110a 0x1de426c81810ef6 0x151416985210a8a)) (q (w 0x60614782d50a42 0x1de40c084a71181 0x163c07d418189fe 0x9d20cdc37701f2) (w 0x104402942118616 0x1ae2169c9d9051f 0x9c406a835b8626 0x97427e86310c02))) (q (q (w 0x24fa194c3270652 0xadc45f81f905ae 0x248c16b831c83f3 0x1a74326874902ee) (w 0x7e433f8169127e 0x5dc1cd805485af 0x1d241eb89870ea6 0x1ba449684d50f66)) (q (w 0xac415c8751094e 0x171c0fc867f05ae 0x9c430185dd0b3a 0xca40a086b901aa) (w 0x84413a872f07ba 0x184389874680ab 0x1d241c58177055a 0xc9c19284190d92)))) (q (q (q (w 0x1d420fcc053068e 0x239c19a87bf0a82 0x95c11782390b32 0x6fc06887f70cce) (w 0xcac36d806100ee 0x14c1f9827509be 0x1d140fc867f056e 0xe2c108872f00aa)) (q (w 0x1543a283470e92 0x344358838481a3 0x5bc063850d0e8e 0xc9c19281f90cfe) (w 0x14c1a382110e5e 0x9d41ad80550e8a 0x17ec37940558e96 0x13643a540d18806))) (q (q (w 0x1d2a02ac0550e9a 0xc3c38041f984ea 0x9c617784448423 0x1c64108821703f1) (w 0x145419a405580aa 0x4ca0fcc5410a7e 0xaba099c44b0706 0x23740a8407d80fa)) (q (w 0xabe27087988423 0x154228844f1249 0x3b607685e085af 0x1e6a0bcc1790c75) (w 0x6a192c21704ea 0x175440e88b10cf2 0x184110821d0642 0x822193c0d509d2)))))) (q (q (q (q (q (w 0xd9c1a983f50a36 0x1eb4327861308e2 0x82602a84530b2e 0xb6a194c4ff0f41) (w 0xd1c1ae432b85d2 0x14c20f8028866b 0x1f2c0f5810286a7 0x40e05b84190322)) (q (w 0x1b1c0f5c5550ec9 0x1d7c2a885bc86b7 0x15dc2ea8923071e 0x1c5413885cf0b92) (w 0x294084835b0d16 0x1a9c09686c7015a 0x4c439e825d024e 0x12f443a435b8e4e))) (q (q (w 0x1cf436381090432 0x1c5409885550d4e 0xd7600e8127025a 0x1a343cf85550375) (w 0xc3c39381270262 0x1e8417986628707 0x172c32785d50706 0x1c9c49185970f5a)) (q (w 0x1424187875f0a1e 0x4243ca88670bc2 0x1b1c05680ab014a 0x1a9c098873d025a) (w 0xc3c1ad40a5824e 0x49c38a80a506ba 0x75c0d140a5825a 0x17742bc831f063a)))) (q (q (q (w 0xedc05284488157 0x4b60bb86c6815b 0x7bc23f81bd0939 0x170c08284fd054a) (w 0x166419c83f30c5a 0x96411489090b2e 0x2b4002831901aa 0xecc3af80a3072a)) (q (w 0x28e05483130d8e 0x24241f984750479 0x2a63af868b02da 0x28c15883190e11) (w 0x3541ca866f0152 0xecc3af83130d8e 0x2a603b84208147 0xcda051c3ad0146))) (q (q (w 0x1842258369115e 0x1aec05283ad0146 0x974185873c8147 0x2b4051830f0e4e) (w 0x5bc0af40a390ce 0x1122056c2b7018e 0x9c2051c0a50146 0x18ea052c57d102a)) (q (w 0x62c062410588ae 0x4c615b8178818b 0x5b60dd87af04b1 0x1d920bcc1b30789) (w 0x18bc306418b85d2 0x19c21e41a38e7a 0xb0c187801d1156 0x18bc337868b0f3e))))) (q (q (q (q (w 0x75e05186810d8e 0x7be17482f10651 0x1cf431781d702f2 0x58c34086c70146) (w 0x11ec0c9866f0322 0xadc06f41d78612 0x11640c9866f0d16 0x11ec0c881d70e4e)) (q (w 0x14fa114c6810d8e 0x1e7c2af850f125e 0x166417481ef0f7e 0x68c25987650f42) (w 0xadc114873d0c5e 0x64434581d70e4e 0x28c3b7847b02c6 0x1cf20ebc6810d8e))) (q (q (w 0x1a04363876f0792 0x19e20f7c3090146 0x1a04002830f0106 0xfdc23242298012) (w 0x14342ff837507c6 0x1d3c06485990c0e 0x1b1c3b787870732 0xbce02a868b0e7a)) (q (w 0xbcc3af89530451 0x4dc23386810146 0x19340f7830903ae 0x4dc4a98318826f) (w 0x105401d41378d02 0x192a01dc7cb0206 0x19ba081c73d0c5e 0xadc081819301be)))) (q (q (q (w 0x116423d81630d16 0x75c09b87270c9a 0x37e05186810d8e 0x227a09bc92f025d) (w 0x1254185873d0fc6 0x28c34086c701be 0x12540a885970b96 0x1a0436380a301be)) (q (w 0x1a0406f871510ce 0x116420c83a483af 0x75c06a875f0012 0x75e00286810d8e) (w 0x1c540bcc55502f1 0x37c24a81d70e4e 0x1a2c0ca866f0146 0xc2434086c70192))) (q (q (w 0x4da0f7c1d70e4e 0x7bc0a885990bfe 0x28c36384950ede 0x4de34080df0e2a) (w 0x1d7c20b84810669 0x5e209bc475026e 0x1b1c06f84950612 0x15b20bcc0a30d02)) (q (w 0x9ec17b85d504e6 0x5a448385eb0f5a 0x1c9c2de80d50ca2 0x5e40b387870dde) (w 0x1d7c0ca866f02ce 0x24423a84190856 0x37c24a86a70ede 0x4dc05186810d8e))))))) (q (q (q (q (q (q (w 0x59e07b8596826f 0x7aa0bcc0d50bd5 0x219c18787270616 0x1b1c09b868b092a) (w 0x37e34080df0146 0x4de39385bd02f1 0x1c1c12a83950d0d 0xba41f9873d05b6)) (q (w 0x148427f844d0602 0x1dbc3ee84530f42 0x16642ff85970b96 0xe54303856c82f3) (w 0xc84343827b03a6 0xa040fe8255063a 0xf1c15885631162 0x1e1c37781ed0b52))) (q (q (w 0x17542cc85c301aa 0x8220e9c9230f5a 0x189c31b84cd035a 0xdcc3e385e70972) (w 0xfd40e987a111ee 0x201c1f9823d07f2 0x193c309817908de 0x248c2cb87ad107e)) (q (w 0x3543bd876f0f0e 0x5e602a85370ebe 0x1dec051809102ee 0x1b1c39f872701be) (w 0x9f416b41ad8d02 0x184c29f846f06ce 0x16643d683510f7e 0x248c41787cd0502)))) (q (q (q (w 0x16f40bb81d381aa 0x1a7c3cf87270f0e 0x1dbc3af81ad03d7 0x1dec34086c70146) (w 0xb5a0d6c73f01be 0x11bc1b3827d06aa 0x1efc309853f0a82 0x1f3448385990f5a)) (q (w 0xb6c39e41ed82a2 0xb5c12a876b050a 0x11cc28783550a12 0x1efc309853f0a82) (w 0x165c2cc87ad0b96 0xed43c38009000a 0x1dec229879f035a 0x16051876f01be))) (q (q (w 0x140a980610cf1 0x160d686810d8e 0x18742ce875702a1 0x1dec34086c708de) (w 0x16f4002400981be 0x1cfc0d683b50012 0x1dec34086c702ee 0x3741f6400581be)) (q (w 0x141f987b50013 0x160d683b501be 0xe8441f8373087d 0x5441f088070b2e) (w 0x5c4203840b08a6 0x374343868b0f42 0xfcc1f680c3014e 0x1b1c3b787870122))))) (q (q (q (q (w 0xf7406f877b0d02 0x1405181ad076a 0x1e840c584fe814f 0x5443d6861306ce) (w 0x220c5c171018e 0x29c0c5868b083e 0x1c9c0d683b5000a 0x1b1c051876f0e7e)) (q (w 0x1606f877b0d02 0x15ba000c0550001 0x1542b8400980aa 0x37e02a8462814f) (w 0x179a0c5c055065d 0x15436f41ad80aa 0x7f602a85a483df 0xfa104c0550ac9))) (q (q (w 0x1541ce403f80aa 0x9ce02a890e8453 0x13213dc0551221 0x1540d0404d80aa) (w 0x28602a80a08343 0x26a08ec0550239 0x1541e6409b80aa 0x76602a81d8850b)) (q (w 0x11a16bc0550a71 0x1542a7404780aa 0xa0e02a828285e7 0x66a17bc0550c15) (w 0x4e4237405580aa 0x1eb42c3861301f2 0x31c3b281650b32 0x219a09cc177056e)))) (q (q (q (w 0x23d41da85ed00f6 0x1ec2f641658cf2 0xb5616a80448337 0x432028c30b00a1) (w 0x6cc336410d829e 0xc3c31041b38d8a 0xca639485f28603 0xd8a197c36d0af5)) (q (w 0x1e6219ac85701aa 0x1e6c392873b0c12 0xd7626e873a86b7 0x220412f820903dd) (w 0x8ec29f425f8542 0x10c18f423b8572 0xadc06381028087 0x14342e586428207))) (q (q (w 0x248c1cc836d8b2e 0x12041a9801b01aa 0xdce12e829d0f2a 0xd4a1bac6790089) (w 0x114081868b0902 0x1cf412e862f0502 0x136031804c8207 0x17542fd882307c5)) (q (w 0x24c009811c8707 0xa12049c04101f6 0x11cc1ab801308a2 0x202c07d80f908de) (w 0x241c02085c50b12 0x31c0b8804f0542 0x4c08c80548083 0x5443fb846f08e6)))))) (q (q (q (q (q (w 0x16242bb880b01f6 0x23fa009c0c702e2 0x98c08c845109ee 0x160c2dc82090316) (w 0x2541e780b50b02 0x3ec07c8359002a 0x26a00ac27d02e2 0x64228835504be)) (q (w 0x1fdc23784730232 0x162c3d6861d02a2 0xa8c13e80150b0a 0x19142e285d10a82) (w 0x5c406380410026 0xcfc0104013881a 0x860bb86b6802b 0x6ea020c2070155))) (q (q (w 0x6e2027c89f0ff2 0x8c41e240558606 0x26e06e8182812b 0x2d607380310521) (w 0x25e04b80cd09f1 0x3360d581a90911 0x1b2402e80730115 0x17cc01886e302c6)) (q (w 0x1c1a2887881f3 0x1e02e805b066e 0x58c01880270115 0x9c23e85f2804f) (w 0x8aa013c07d02c6 0x58c013808b88fa 0x58c045402780fa 0x304003408b80fa)))) (q (q (q (w 0xc405a81070202 0x22c07384770be6 0x1e03e8163004e 0x58c003847d0dc5) (w 0x8439a400780fa 0x1c20c80f88043 0x254c0bf400780fa 0x1c013c6750456)) (q (w 0x136432e400780fa 0x1f6125817a8063 0x1e2045c3f300a5 0x12041da40798242) (w 0x1c14e88f50b2a 0x2d41888070816b 0x1e418980070dce 0x1c60b1869501c6))) (q (q (w 0xc4404680b5001d 0x58c189807900e2 0x92c34a80e3000e 0x17b2007c94f00fa) (w 0x5cc336407183ae 0x1dc00e40798d8a 0x2d6028801c80fb 0x51201bc41d006d)) (q (w 0xdc19b805d01d6 0x2dc1d480dd02c6 0x17cc20c803a806f 0x3c0038163006e) (w 0xd6007803501ba 0xde00e830f0119 0x1064003803500dd 0x1e33c800f00a6))))) (q (q (q (q (w 0x3c003847b0455 0x6c4066400782c6 0x8dc2798794801f 0x245c3ac4035845e) (w 0x23c330403b88ce 0x4840c3806d00b2 0x1a9432e803b0c36 0x119c3b1875902fa)) (q (w 0x36408f80c48077 0x1d640be86a50076 0xee233865d0ec6 0x11a41c583390f61) (w 0x1b6030849680b3 0xb5c1f2835108e5 0xa92037c45d04f6 0x1eb440e82590032))) (q (q (w 0x2414284408f81aa 0x187428785c70183 0x6ea062c46f074e 0x1774066c55f05d2) (w 0x11cc3e4861d0a1e 0x18f447686c281b3 0x209440e80e38baa 0x138c3ca8537053a)) (q (w 0xec07140f98076 0x20ec00e40e38a6e 0x129207dc1d10492 0x26ec39d865503aa) (w 0x189427980fb1096 0xddc3cd81ad01fa 0x143c28884a306aa 0x14fc2a0888108e6)))) (q (q (q (w 0x176c40e87bf1016 0x1e543c185d50bb2 0x38a07dc03b09c6 0xee40dc40e3903a) (w 0x8bc01d84e30f2a 0x135c1be844a8203 0x21741ad812b12ae 0x1e540da81010ace)) (q (w 0x1b0c0dd82e909c6 0xec29b829d01f6 0x69c12a82e68203 0x7432c8957012e) (w 0x4ac29f830b0c7a 0x21741ad851105ea 0x212c07e879b0ace 0x80c17487830dd6))) (q (q (w 0x14dc07d86c30376 0xec271879501c6 0x1b0a04bc101053a 0xec29b829d1086) (w 0x3ec2718795012e 0x70c00e40978076 0x3ee1bb80de81c7 0x24e491809304b1)) (q (w 0x122a080c2c506cd 0x46c2cc81ed0f7e 0x8ec1f141078f6e 0x4763df85c30bfe) (w 0xadc46a811903b1 0x1cdc2ee859d0b16 0x183c30187170dae 0x76208cc0c9025e))))))))) (q (q (q (q (q (q (q (q (w 0x45c2c485770baa 0x209448385c5103a 0x1c7439982b704ba 0x32408c86e10ed2) (w 0x2642fa81ee8233 0x83401c878c8133 0x1d9a01cc05b02ba 0xc5c006405b8f86)) (q (w 0x23c114400d904a 0x3bc4da80430baa 0xf8208fc2f104ba 0xe6408d878f05ee) (w 0x14bc1fd83f901aa 0x26d2090c2d5106e 0x17742e38579001a 0x15043e78654801b))) (q (q (w 0x354137412f8946 0x57605185ec828b 0x1cea0b8c0d50c1d 0x5ce3b687250fc2) (w 0x1dd439687df0e85 0x1aac1fd810682f7 0x5a20bec0d503e2 0x1c7435087730572)) (q (w 0x31414d86128307 0x35415c81ec818b 0xd4400f809c830f 0xf9438382a308e6) (w 0x117408b881d1016 0x17ac2ea85db01ca 0xae41788609096a 0xd441e180fa803f)))) (q (q (q (w 0x1e8426c879a813b 0x62e30c85a681f7 0x9ac06d81271329 0xfec00f40db876e) (w 0x69e245878e803f 0x1cac3d382f1113d 0x212444e88bc8363 0x1b3c4a884cf12a6)) (q (w 0x11d4187840f039e 0x70e3268688836b 0x211c02e8087013d 0xd1c25885b70716) (w 0x16dc04388f8813f 0x74633c85ad068e 0x213a045c08b0089 0x1fa410c82e9013e))) (q (q (w 0x741a3811b029e 0x742c987e909a6 0x46c1d783470392 0xd942ff80ba813f) (w 0xe643f487130b32 0x240419c82668177 0x114405d80690b26 0x183c47f80cf01a6)) (q (w 0x9d43cc86eb07f6 0xe64187801d10da 0xc0408d809f008a 0x134c2b440698902) (w 0x4d434481950c9a 0x1cec3cc80450236 0xc3c00e827503a2 0x53c034847b0902))))) (q (q (q (q (w 0x27e326880e80d3 0xc8209ac3490b6d 0x11e42ec84a3114a 0x3543a086dd023a) (w 0x27c33e41c9808a 0xfcc08e81190b32 0xe6406a81c908ea 0x1c5c2d88135008a)) (q (w 0x27e24080690e82 0xdb208cc4810269 0x1e643f0825d01aa 0xe6408d877f0e56) (w 0x97415c83428393 0xe2a0e8c83707f6 0x2ec03081d78a6a 0xe6408d814f03a2))) (q (q (w 0x5c405c41c98392 0x1140e4847507e6 0x1a6034809f0232 0xf4c04fc3c90f35) (w 0x1841ba41198602 0x15dc3f487df0393 0x46c39581b10b9e 0x1df42ae848c8363)) (q (w 0x7b6255898483b3 0x80e3be855d0909 0x23fc0b583950ead 0x80c08685ab0d36) (w 0xd1c0da873503da 0x22720b5c05307e6 0x4d4246800b099e 0x5ac18a884d01fa)))) (q (q (q (w 0x53c0298347072e 0x924279413580d2 0x80e101816b8956 0xba40cb819f0851) (w 0x50c2f5847b08ea 0x14406a8203021a 0xc0418a87170b62 0x53c3a08135008a)) (q (w 0x25bc2fb413580d2 0x1cc11786e710d2 0xc1c585b712a2 0x14c1f983470962) (w 0x80e0d285ac8287 0x50c4a8807303b2 0x6d425880030716 0xd1c0f683f1061e))) (q (q (w 0x1fac10e83e880e7 0x134c3cc86a507f6 0xc6a0a1c4dd10da 0x2544278889d049a) (w 0xc3c0f686ed099e 0x7408d8142836b 0x6543984143808a 0x50c26e84d30ad2)) (q (w 0x1cc187801d0236 0x50e034814f026a 0xba422181f50365 0x254411783370252) (w 0x1df418d82c904a6 0x6d419f814300aa 0x1cc187801d0236 0x1ce034814f026a)))))) (q (q (q (q (q (w 0xd1c1c582270b6d 0x1de41fd882e8253 0x5f20a1c7990e4a 0x13040b082dd05de) (w 0x1eb446b85cb0baa 0x46c3ef80d50b2e 0x187411c80aa836b 0x133c26440ab8982)) (q (w 0x5f20fac6ed0716 0x1eb42ea816108aa 0x1e420bec7df036a 0xbbc1f485a70156) (w 0x20dc332869908aa 0x5f438f87210e56 0x11408d8143008a 0xfcc41780b88157))) (q (q (w 0x4d408d80ab08ea 0xce4094804500a2 0x53c039831503ea 0x1df418d40ab80d2) (w 0xcfc0b580ab00aa 0x53c18a812903ea 0xd9a039c06900e6 0x462055c7350dba)) (q (w 0xdf4277411980e6 0x1b2411784a3070a 0x1efc33e83210a82 0x187430b80130bba) (w 0x1cdc1f9836704fe 0xdf44ab40138dae 0x4c39a8785070a 0x1d043a187170b62)))) (q (q (q (w 0x147c49b401387e6 0x23d441f80dd0136 0x1c4c3f483950b2e 0xdac1b2806100fe) (w 0x12c440b838b0292 0x16ca04dc34700a6 0x10642db80610552 0x46c029809b0cf2)) (q (w 0x1cc02983470026 0x76c2b640138232 0xbe4190893f0ab2 0x14642ee85c70f7e) (w 0x187430b84b5022a 0x2ac22981d3074e 0x1cdc02287350dba 0x255a04dc7410dae))) (q (q (w 0x1bb423a837d07e6 0x18d42f540ab870a 0x34433e410d821a 0x2ac19c810d0c9a) (w 0x1c5c2d880d50136 0x1cc03487410e86 0x1cb204dc119008a 0x1e4c3348781030e)) (q (w 0x20cc47b859a81a3 0x20fc49b824301a2 0x1841b287e90b2e 0x45608d838b070a) (w 0x1f7a068c0d10f4d 0x46c395824302ce 0xd9c07b8614826b 0x46c41b871f08a6))))) (q (q (q (q (w 0xae406a877082fb 0x344178813502fa 0x46c08a83390286 0x434326869081a3) (w 0x1eb415c80d50de6 0x4363d3817b0e5a 0xaa407b864d0fd9 0x165c3b888870572)) (q (w 0xbc407087df01aa 0x1bb207bc11b021a 0x3dc068410d8672 0x26c08c804500e6) (w 0x53c18a80690026 0xc3c29940138232 0x1f0429d40698026 0x13ac11784a3136a))) (q (q (w 0x14ea039c51109e2 0x17743df89b511d6 0x130c2a986570ca6 0x1ce28882f100e6) (w 0x27741f981bd025d 0x7e204dc0530b5a 0x14bc2ac804906aa 0x1dcc15c86e10ece)) (q (w 0x1934379868281a3 0x6ec19082ed01a2 0x207440585d50c7a 0x1140c1893f0b8a) (w 0xae426f84810136 0x1a438e825d0ee6 0x1642068c0130e66 0x1140c1855d02d6)))) (q (q (q (w 0x53c07e83150252 0x34400980690e66 0xdf411284ee81ef 0x1a5c25888170716) (w 0x15043b684a304ea 0x456029834707e6 0x2ac2fc83390415 0x44c00c87670452)) (q (w 0x5b449188b1003e 0x1efc08a804509ca 0x17643d6881d0bf6 0x1dd417886090baa) (w 0x1c7415c80d101ee 0x1da4399877300d2 0x21b2009c0130dc2 0x144436401f861e))) (q (q (w 0x58c194847b02ee 0x9d2009c013029e 0x14c36e406980a2 0x14c02240d187e6) (w 0x138c07bc3f307f6 0x466009873e822b 0x4c39385bd0205 0x138c39a41038232)) (q (w 0x4a606887410b62 0x16743f4804d0f6d 0x9742b580850c66 0xa040e4843c809b) (w 0xbb4175804d056a 0x97408d82410086 0x12c0598120809b 0x1dfc022839902e2))))))) (q (q (q (q (q (q (w 0x1dc33c872b04ba 0x6c42a6804d0ce6 0x13643c786f70e56 0x40c09484db003a) (w 0x18142fe404b8232 0x19403180cf08a2 0x2ec307803f0c26 0x14c02288370092)) (q (w 0x11ac36980b90726 0x4a408d82b90b36 0x22e04584e280c7 0x2ce332866b080a) (w 0x74406a81750e3d 0x202c3db8679008a 0x17542ed80610f5a 0x2cc1208321087a))) (q (q (w 0x4a408d814f00c6 0x20dc1cc81d680c7 0x46c15c8679008a 0x5c4271871e8167) (w 0x2cc33c804503a2 0x46c025806300ee 0x136c26c801d0252 0x12e08c814f0206)) (q (w 0x1c7420282b90115 0x12c3b9876f0ece 0x132025c1190026 0x1d0437b878f09b2) (w 0x116448340638e56 0x19cc0ca82a90117 0x46c12e854d00c6 0x18e3a0872b0362)))) (q (q (q (w 0x382059c0130fa9 0x22a031c0630572 0x14c05c841904ba 0x11435480e08117) (w 0x2cc08d80630116 0x77c02581190206 0xcf43bd404b8026 0x1dc1c6406382ee)) (q (w 0x171400e83650c02 0x13b441284db0882 0x18c046859b01aa 0x17cc02d877b0732) (w 0x53c01087d70eb6 0x1c0bb82df0026 0x65434540078096 0x253c02540218632))) (q (q (w 0x15cc16b4007800e 0x1c7c41b84e28097 0x30c03f816480b7 0xd1c1f981070716) (w 0x1c9c3bd879f00a6 0x112031c7d3003a 0x1dec2de806303d6 0x46c08c80070026)) (q (w 0xae41b140638166 0x1dc27182ba80ef 0xaea045c05307e6 0x11403b805b080a) (w 0x4c03182470116 0x1fc0cd405b8232 0x157c1af88cc80c7 0x1e840de84750c9a))))) (q (q (q (q (w 0xba43f182f10f52 0x19e4022813701aa 0x16f43e9801d00c6 0x1c00980050e4e) (w 0x16c059811b0232 0x13644138306800f 0x18426d843d003a 0x22e08d867900ee)) (q (w 0x17544a983070641 0x5a426c87ad04c2 0x11403b83630fbe 0x16c00382470116) (w 0x77c08c80130166 0xc43bd40078026 0x82018c177029e 0x1a22010c16f029e))) (q (q (w 0x8426c8079032a 0x1c009816f0062 0x3540af4007829e 0x472010c7810027) (w 0x4c356403181aa 0x692009c69903e2 0xebc19785ad01da 0x2e415c809a80b7)) (q (w 0xf4c3cc407780a6 0x14ec1a7883a80f3 0x212c287862300aa 0x14c42af859f0d4a) (w 0x15617482ed05de 0xefc19b843912fd 0x10dc35280df024e 0x87c43a408b8a9a)))) (q (q (q (w 0x42c18f85d50f5a 0x116c0d68095011b 0xcbc1d7861b0116 0x1a9410e808c812b) (w 0x424093821902a6 0xd3c19b83ad0892 0x1241bb8055012a 0x242c30e86470b4e)) (q (w 0x12041d7861b07f6 0x28202ac7a3065e 0x8740a9815501a6 0x17c05f4095877a) (w 0x1a9442581270e22 0xc7c17482ef0a62 0x1542ee859d012a 0xebc30d890b0f46))) (q (q (w 0x20ea02ac32f0902 0x14ec1aa82730c4a 0xfec30e86470092 0x167404a89b480bf) (w 0x14440cc805f0bba 0x1a2402a879b05e2 0xafc187801d04ea 0x1141fd82c10586)) (q (w 0x23202ac48100b6 0x13cc045822f05de 0x15041bb84a306aa 0x187432385a70092) (w 0xbac04a405f87f6 0x17742ce831d0642 0x186c3cd87a300be 0x494187801d04ea)))))) (q (q (q (q (q (w 0xc041d7832f00aa 0x120402d804507f6 0xf4c3c1405580f2 0x1541e986ea80bf) (w 0x15639f801f00be 0x6941d980eb0891 0x17e19785ad0396 0x10e4254880909e5)) (q (w 0x49c22483ad066e 0x22c48a86108117 0x23619784810f46 0x23c004898d0289) (w 0x10c2ea8117103a 0x12a047c25d063e 0x11c42ab8379098e 0x19ca025c6570c3a))) (q (q (w 0x11ba04dc23900a2 0x17fc309806f0096 0xbcc2cc87ad0b3a 0x26c2b9856b065a) (w 0x1e6437b878f09be 0xad43d382f101aa 0x23a025c72b0566 0xad402580430226)) (q (w 0x1e9c178872b0dee 0x1aac04687a702be 0x17c02280d5014a 0x1cac26e827504ba) (w 0x12043a0877f0f32 0x10ea021c00700aa 0x14c1a386c90ce2 0x191c44981ba8097)))) (q (q (q (w 0x35401887f30bb2 0x3f40fd804b008a 0x34419784810f46 0x12e156804a80bf) (w 0x35445885e900dd 0x202c190804b008a 0x191407285dd0b8e 0xf429f80b10c8e)) (q (w 0x9d402f87430a22 0x1cec06887170b62 0x120439b86d70e6a 0x17e021800700aa) (w 0x1a6404589150da9 0x1e8c197848105de 0x15f400b8874811b 0x7dc3d681af0012))) (q (q (w 0xc7c22185d503e6 0xa540dc40178216 0x1344254826d066e 0xcbc0b584f109e6) (w 0x22c34c8017045e 0xb0419786d50122 0xae43698721057e 0x2e413a808d122a)) (q (w 0x17c2cd82b90e4a 0x1e8c240804300aa 0x35407c409b800e 0x2c63bc872507f6) (w 0x9c42f784f713c9 0xd541bb80df03fa 0x202c2a085a70092 0x144c2e485fb0f7e))))) (q (q (q (q (w 0x207c2ea85d90bb6 0x10dc390808d063a 0x1dc02283fb0a9a 0x164024408d8902) (w 0x1c2430b80610b4e 0x12612e80d50062 0x1dc02283fb011a 0x1ddc06640598902)) (q (w 0x207404584490baa 0xd0c49f86a30212 0x53c38f825d0c56 0x16413a408d80ee) (w 0x1e8c04d80b1011a 0x15402f8077008a 0x1662408043000e 0xae439683fb00e5))) (q (q (w 0x17c03b80450b36 0x1204021800700aa 0x124396408d80b2 0x1c7a024c3fb024a) (w 0x16404680490042 0x10c02f8077008a 0x8600380550902 0xae405884d902b9)) (q (w 0x219c0228915055e 0x841b180290faa 0x1c197848100aa 0x197403485f28043) (w 0x23040108043829e 0x53c010865d02ee 0x12615686c88043 0x168a02ac7a30115)))) (q (q (q (w 0xe24223833900c2 0x23d202cc369070a 0xcbc1d8805b01e2 0x4e4024868e80bf) (w 0x1a602983f30216 0x22e18a884d03b1 0x150c308870d04e9 0xec447a80690d56)) (q (w 0x1c19787990e82 0xe8c48440698e56 0x15cc03285e505ae 0x116c19681a1035e) (w 0x7cc0fb801708be 0x96c12b8047056a 0x15f40b4821109ba 0x35408582ef014a))) (q (q (w 0x2361a5884c802f 0xc542a187390c22 0x26e19780fd0aba 0x1844052c07f10e1) (w 0x5c35582750a86 0x10dc26f8069008a 0x1e643a086f70f1e 0x5e003832f0e56)) (q (w 0xaba034c33b0415 0x1f5c3bf8079002e 0x142a00bc021029e 0x150c42a81a90356) (w 0xd3404540798762 0xf9203cc20500f2 0x186a045c15512ce 0x1bf41db84a90aea)))))))) (q (q (q (q (q (q (q (w 0x2c619788190892 0xcdc425833f03d9 0x133c26885290a4e 0x12fa059c5610abe) (w 0x2c408480b305d2 0x2c6187801d04ea 0x187428c859d0129 0xfec2d3890d1036)) (q (w 0x245c336409585e2 0x2ce13a801d0516 0x6cc11a80a10505 0x32434481cd0cda) (w 0x150c30d80110166 0xbc404a84610d4a 0x9d43c186eb0f36 0xc04058830f003a))) (q (q (w 0x17c022832f07f6 0x8400f8007029e 0x10ba008c73f002e 0x8ac371802f01b6) (w 0xcbc010814f0022 0x14a41364011800e 0x7e2b0855f09a2 0x1234294828d0a11)) (q (w 0xd1c1d8884d01fa 0x121c284402f840a 0xce41ca850f109a 0x191c1f283e30a7e) (w 0x3540fd87f30c06 0xc5438b85b101fa 0x7fa04ac3fb029e 0x286174855f0a4e)))) (q (q (q (w 0x12442948971066d 0x7c1ef848704da 0xeac3ce401f82d6 0x143c26785c9066e) (w 0xc7440f89570baa 0x2e400a80a1003e 0x11bc0d3809c802b 0x191c38383e508e6)) (q (w 0x7ec3f986030c3a 0xae407e80d502d2 0x1141fd8095002a 0x10dc2a68315005e) (w 0x56003832f029e 0x206c30e84bb0081 0x7e17885a70316 0x1a642a180a50da9))) (q (q (w 0x11413a801f08c2 0x1c8439288370e5a 0x7e197802b0e2e 0x8e3dd80eb0045) (w 0xcbc10283b111ea 0xfec06285a6805f 0x125c491404181aa 0x1b64224807f0212)) (q (w 0x1a6c3838543072a 0xcbc3a1827f01ca 0x25606a83fb0572 0xbc403f85430df5) (w 0x248c2f584970c6a 0x1bea03fc0d5065e 0x11244d883b7014a 0x25403f81090706))))) (q (q (q (q (w 0x3541fd82b9065e 0x1fc193801c80ff 0xae401780450082 0x5c0088015003e) (w 0xf6a00ac0070042 0x23d40b086a30186 0x1c0a783b100f2 0x5439a80110042)) (q (w 0x1b9c0468884803f 0x5a435185430aba 0x3f418a801f008a 0x1c1978021029e) (w 0x542cd871f0e6a 0x143c060401f8022 0xfcc47a853f0186 0x1502020c0530762))) (q (q (w 0x70419d81d507fe 0x17c42fc85af0416 0x45c08982290012 0x5b449188b10032) (w 0x1efc020804501aa 0x17643d6881d0bf6 0x1e0417886090baa 0x1c7c2cd801f09ba)) (q (w 0x543bc87350dca 0x8400b8011086e 0x441b18009800e 0x17b40318870802b) (w 0x5443384050146 0x44197802f008a 0x240038021002e 0x2302004c0091186)))) (q (q (q (w 0x2432e81770086 0x254c3524009829e 0x3244b488f10cf6 0x137402b873b0f32) (w 0xc3c00e8045029e 0x1ef423a842907e6 0x1c004848100b6 0x244a7830f10ce)) (q (w 0x163404384208023 0x245c0d5826b0922 0x4cc1b48429032e 0x6aa00ac47b065e) (w 0x542a181d9054e 0xebc2e64015865e 0xcbc23a80150e16 0x24187801d029e))) (q (q (w 0x1cc200ac0070022 0xda408584290432 0xcbc0a781330d4a 0x52a00bc4dd0e76) (w 0x254c02b863f0192 0x1e6c17880170c9a 0xfcc26e873b0f32 0x17c022801508ea)) (q (w 0x44004830f003a 0x244a7873f000e 0xcdc111835e8023 0x23ba00ac4750b1a) (w 0x9d42ec87f30c8e 0x1d0439d867d0062 0x1ec44b38708802f 0xaa422c801704ba)))))) (q (q (q (q (q (w 0x13d4214804503f6 0x11d43c280b907e6 0x24003832f0f46 0x7e3ea80178022) (w 0x64c2ea83070d85 0x1c4130881d09b2 0xae448a862b104a 0xd8c06a82af10ce)) (q (w 0x5c0148045003e 0x1c197848108f6 0x10a200bc0090022 0xcbc099819706d2) (w 0x120c4b08912803f 0x26c02282a908b2 0x1e4326854303b2 0x1440b5801f01c2))) (q (q (w 0x1c23a83f308f6 0x53c0048017062a 0x1ac40f140218022 0xd7c4ae838a805f) (w 0x150c0178433067e 0x6dc054801f0c9a 0x11d423d83150042 0x44004814f002e)) (q (w 0x24a00bc007065e 0x191c2cc867d0b16 0x14fc01880d50c9a 0x1444022863505f6) (w 0x16c43a1804b007a 0x120421b86d70e82 0x5c23a80b907e6 0x860088009000e)))) (q (q (q (w 0xc615484591131 0x4c19c810b105d 0x10641b48045070a 0xfcc31a80310852) (w 0x11d405c802104ba 0x440048007002e 0x1e9c2ef86908027 0x1164150815f103a)) (q (w 0x974009864d0552 0x11d41f980b90042 0x4e00880170012 0xc6009801106c5) (w 0xf62de82b9048d 0x8401e815f01f5 0xa4022803101aa 0x5c00884810026))) (q (q (w 0x16d405281aa8027 0xbc0c885430866 0x14423a847b003e 0x7e1978987062a) (w 0x4400b801306c6 0x860a780070012 0x982014c02f00a5 0x18d42f587d50216)) (q (w 0x17c41ff833a805f 0xe54114870707ce 0x22c4224819d0032 0x5b440e85fb0212) (w 0x182417885d50bd6 0xf43ea82af01f6 0x84014804501aa 0x53c00b8013003e))))) (q (q (q (q (w 0x253c0088009000e 0x130c1f540078012 0x4649780728013 0x4e2f581090705) (w 0x239c431822304a1 0xd7c0054017841e 0x239c0ac801703ca 0x129c3d98755041e)) (q (w 0x5e1c386b28017 0x6629282cf0a8d 0xcda010c501114d 0x8fc19040318a56) (w 0x3a41a0403d856a 0x10e16385210426 0xb6a025c6f10899 0x165c07785cb04f2))) (q (q (w 0x1f340a885eb05ae 0x143c00487aa80a3 0x24c412282f10562 0x2605c872d09aa) (w 0x253202dc4d90dd5 0x6ac101405f939a 0x27941a7833680e7 0x17c41b483950756)) (q (w 0x424114844b0892 0x1fe291893a80f3 0xec447a832f0045 0x37407380728047) (w 0x9d401d886c80e7 0xee01d8778811b 0x15fc13d881300d5 0x100a000c001014e)))) (q (q (q (w 0x19f419182bd086a 0x72022c0450e82 0x24542f6406b916a 0x1e9405785048127) (w 0x1e642018688812b 0x20e10b80828137 0xc5204ec21704a1 0x1ec00e40a1842e)) (q (w 0x206040801c80f7 0x72052c21710e5 0x85c4a840a78f72 0x2c610b8594815f) (w 0xb2059c61f0039 0x3d400e402d842e 0xe10b80028177 0x7205fc5e30039))) (q (q (w 0x85c31f40c1922a 0x8610b8020818b 0x72046c2170119 0x5ac00e406380c6) (w 0x24e049801c8193 0x72004c0090039 0x2a400e4015802a 0x12b40188548803b)) (q (w 0xff4029801a8063 0x236411640a987e6 0xf2c2fd8098819b 0x6ec25a881f0baa) (w 0x254c33a40998572 0x33e1f7842b02fe 0x3463ef88150cb5 0x34e05a87890be5))))))) (q (q (q (q (w 0x147206dc2870639 0x193433b40dd81aa 0x386326836081bf 0x212072c41f00a5) (w 0xc42a5403d807a 0x1e2435b40318e06 0x39e22989c4810b 0x135445182cf0681)) (q (w 0x4c435240eb8e06 0xd9405340ed8d12 0x3c63de84ca81df 0x1c07ac78910ad) (w 0x215c0df82148207 0xd4c33c80610102 0x175401e41078902 0x207417582ed0c5a))) (q (q (w 0x97449f80db0b82 0x1434077866c807b 0x1ef40ef8399009a 0xcd442b85370a9a) (w 0x97408181070036 0x1bac3c1829d0faa 0xc4344404d89b2 0xf4158804d056e)) (q (w 0x153426c87830dd6 0x40c083801b0a6e 0x215c14e87d504ba 0x5c41b9823c8063) (w 0xc407881df0c5e 0x6c240841b10ae 0x1f5412e8103020e 0x5c201ec789053a)))) (q (w 0x1c419781df125e 0x120406088570062 0x1f5412e81070036 0xc63c4803d053a) (w 0x1c0bb80cf1185 0xc6018878910ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32154429971679019530210918059777461275238670090246),(1,108862255489071),(2,1080944732324888602),(3,16644522015),(4,623997044324253000314686652448),(5,1139547611096809586),(6,71947000857817277339193358803594903574),(7,9298275986130812846194),(8,72846082229631058667069472),(9,6511195727108971237884906900283414),(10,1085491219483164718),(11,136905372663922),(12,1121523862712033394),(13,14362787926),(14,120410751508526),(15,5111781311225789148456219554594930),(16,4969752433894334578095672135663663),(17,124809268355186),(19,10604445729),(20,123709756727410),(21,986406528108871734),(22,1121528813534494767),(23,623994322211899924049937293334),(24,9335133467469901389870),(25,1139544858627047580),(26,127550462763055),(27,3624255521),(28,75264524380864901131935858),(29,15033253921),(31,2332739577028116335812482997436448),(32,931024609374268345217953759287),(33,1139547611097129074),(34,614082943879771398753428652087),(35,5821299173575732080023232848306202),(36,120411087626393),(37,1139547609620996210),(39,36574249064727902658232346),(40,84565774196354611065076441211279771750216838418743318),(41,1769687),(42,5132063720829477712366113523916915),(43,10200932376),(44,66196252482573343293440031),(45,925731),(47,1121528813064962253),(49,1080944184515231790),(52,56831353081422551151973788182823190534),(53,13557293102),(54,1292581477405605903),(55,67797768039999964398932169738355474454),(57,118207768879242),(58,1121520014421336178),(59,8338896695300281229371),(60,56828938949785281817558020691115335686),(61,9597706286),(62,9731956782),(63,1121513417552896114),(64,10671480878),(65,5829819724262903169071),(66,102258474074142),(68,9335174030107346280562),(69,103373709511025554413051926),(70,15032770593),(71,1282411277149606083964986678882056131079036946),(73,8855455049169981276206),(74,76473745587089785239273586),(75,299616250035522591037837475895),(76,11053877410920335047893479646172604024750382440480),(77,103372307846716777690611767),(78,797231703320035375),(79,76169078621484207942402079),(80,102266796490799),(81,131956093378672),(82,833263249386504239),(83,13557178414),(84,100062068416537),(85,72846082648508155612823584),(86,4612203964823819771929),(87,1139543210634379311),(88,1017931725500629039),(89,80273945772062),(90,16174424110),(92,14564114486),(93,127558516809774),(94,6936791009569344217228),(95,7453209771090774196270),(96,15167709230),(98,79167991570447),(100,16174620718),(102,93696215605125393146109977),(104,309512516093740512981907931167),(105,132506183909409),(108,626434233463510472682576994336),(109,26296350438138848754270239),(110,309511306134885213076501815325),(111,1013396788113293336),(112,123705662578721),(113,136902486597678),(114,16711868569),(115,75264524164657479971987488),(116,136905573720233),(117,1121528812058017945),(118,11806618852285980565559),(121,963857191877664907),(122,16106504222),(123,102262702350425),(124,2454456320291001043248023547076630),(125,16913399932),(126,16980517037),(127,11843895192582221398072),(128,37782510941183409924800544),(129,136355549495342),(130,34758794281953104350126102),(131,8855405492526079426606),(134,14631403591),(136,940939013525403961419945697309),(138,6862733793103782019104),(143,4560672553392917500983468556426638774195453983),(146,37783396492985339040170016),(150,1080950779504500769),(157,963870386419859479),(158,118211728687243),(160,1302635),(164,1117015867454496920),(171,15237528551280588808214),(172,139104932995277),(173,98968060395688),(179,86745039725303814443991066),(185,708167595791415023365081718815),(186,12987016787981636984849),(188,2776769485512112659190157602347036366623424530),(192,626472923775648040781234307131),(202,15100747921),(207,139104395829436),(209,594277112176903336191318024217),(210,91819019944070),(213,124804368777350),(214,1824012830304206920),(225,123705595084824),(226,37783101264017565484982304),(231,76473450398668154172047474),(238,100067437764751),(239,16107913306),(240,76473745654669070698987672),(244,13289005225),(247,1747451636638908488),(256,1531950),(260,1751918947952836614),(263,16712081581),(265,139104932438130),(276,15089702383366206349318),(277,123155906756641),(281,29319845736440270149992480),(297,16174678185),(300,10551929453568162258958),(304,16107405340),(306,1121511768218574962),(308,16643981359),(309,100617327632498),(317,15053106169082507141192),(319,563003285641297949),(321,7869884441453394024625493323808785),(327,16711868620),(329,76170591286023999340290080),(331,846816880043695580120248672326),(340,136351656902713),(341,537320986753730234229943689230),(342,14698602701),(343,16644964472),(349,15033311328),(355,1121528810648805490),(356,16174620817),(360,136905573605529),(361,16712081623),(369,120410617651387),(377,963203790936997240536834424849),(382,1139535512979595432),(383,1116992773749678110),(387,79172421369905),(397,8043744285425212391538),(402,16912449583),(405,1414234190802993178),(407,1794187),(408,13873000950870357991480),(409,4612172457768638611488),(410,1080963976730959895),(411,14228750536),(416,1121528810447405224),(429,96723363845178457974456352),(430,12482723887),(431,14564270246),(433,16107618358),(440,136905372278929),(445,37783101318056363772248104),(447,12214255663),(448,138554640236685),(459,14631510217),(463,711652309847171095),(469,120410819158130),(472,120410953375858),(475,120410684416114),(477,963886882650996851),(480,1121523865665069209),(482,1499182),(501,4612208495361817772064),(513,12618117929805699014681),(516,14905527722240192970804),(528,14698578062),(529,124805241258122),(531,136904298930380),(532,123709622419609),(536,1008925627905581208),(550,139104932790386),(566,2029358041783033077782),(576,1859699),(579,139100234809512),(582,124806650757288),(583,1135044011469996236),(584,1139531116543623282),(585,139104932995288),(588,98967590600871),(592,12618009843414642122777),(600,14631493836),(602,36573585126071830688751648),(603,136904768463029),(610,8080646800016024371314),(618,136905372663992),(637,29319661111355401872654367),(639,139104932561010),(641,1008923974476578905),(643,16926990828139693249576974),(644,134154512908402),(651,29319661111355401805488143),(656,139104933027954),(657,136905641074802),(658,136905640812658),(660,139104664068210),(662,139104932561077),(670,1116994970222682142),(673,120407060537458),(686,139100368904306),(691,1135026959979126877),(699,3514655),(713,1622031),(720,9335173996571838972018),(726,15168364710),(731,132505782640816),(733,124257096310953),(735,131951596347447),(740,3383611),(741,3416379),(745,711649014735487006),(750,3547457),(751,15201202550773226143769),(757,2213861508018545573910),(758,1080944184179867760),(761,123155906691105),(765,3383639),(768,3514711),(770,3383643),(776,1116972981198831736),(781,80273610948714),(791,8855419042361449373723),(796,963853891262038105),(797,1441184320109936669),(800,9335174030106943537182),(804,138554640236747),(807,3416445),(810,11437499272096421175334),(828,1761422),(832,1966239),(834,136905372278830),(835,1139547609016713330),(843,15571017894),(856,1013430327245988043),(868,119311441690777),(872,616561847416868611005405929655),(881,123155906789409),(890,138554640236748),(892,139104597442764),(894,986400482003206258),(895,136905372745894),(897,136903761952921),(898,1302663),(903,810742502202261534),(909,1121520016971997387),(913,10603585566),(938,1139547610493419634),(942,16711606407),(944,96723363565939879458504734),(946,270246216292581401),(952,37782289436121743336136726),(962,15101255884),(964,1302574),(965,139104932954226),(966,1121528812863660146),(974,94909679837260135241580603),(977,1139547061341495411),(978,1139547610090455154),(982,3383583),(985,1139547610493157490),(989,120410952908914),(991,3449209),(1000,139104932921525),(1001,1966127),(1002,16107651130),(1004,120409073803378),(1007,86441553801713007995387935),(1010,9335174030109628235890),(1022,247724370334834713),(1024,2213825479221526577166),(1029,3514721),(1035,1761482),(1036,14698520730),(1038,3383607),(1039,4464634531777025081376),(1047,26599578080272879938953242),(1050,1855551769913196576),(1061,98967590600810),(1064,26599578080260235488051214),(1067,16107421726),(1070,138548934950973),(1073,16174620839),(1074,132505715417264),(1077,15033172015),(1080,1163399),(1091,136346555850807),(1105,136903694557337),(1111,1646734),(1112,11437373169657520111647),(1119,1441184869798633497),(1121,16107962464),(1126,9150688561780017922200),(1139,16712081584),(1146,14430126230),(1153,64382089016960390979043464),(1157,132506319249577),(1163,1187975),(1165,1654919),(1167,16711950551),(1169,10551929453568162258970),(1172,136904365760681),(1174,136905574195384),(1182,15100797081),(1183,11437373169657520209951),(1184,9002984002601855721625),(1190,16712081644),(1191,1843233),(1193,15100780689),(1195,8892393559566422835232),(1200,12655605911796836663328),(1208,139104597450957),(1224,139104060137627),(1235,75264524164657477891391517),(1240,1441220604195176480),(1242,1441220604195110944),(1244,1139547610493149365),(1250,9187563984943204229152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1874047806f0525 0x3408f80910c06 0x13643c187790c36 0x36c15a82b300b6) (w 0x24a006c25d05e2 0x3201ec32f0146 0xcbc01e84d90386 0x374068826103be)) (q (w 0x41c056801b066a 0x120414e88570182 0x1f5412e803101f6 0x1e24096400d8f12) (w 0xc601d84d90ef6 0x36006804d929e 0x51c1ea80b70775 0x1f4c006406f8892))) (q (q (w 0x254144852c801b 0x1c6006829d0f4a 0x1de2047c0810cf1 0xabc26c82b9022a) (w 0x2563c486c68127 0x24e04987d3000e 0x1be42ad837d014d 0x2de1be8388815b)) (q (w 0xee04984d90075 0x1c01d86810d8d 0x11341f981748077 0x24e19085db1016) (w 0x12bc18283031095 0x24c15887b309fe 0x2b426c866d060e 0x142049c00d0a42)))) (q (q (q (w 0x175422f831f09ce 0x35449187ad008e 0x1d9434480e50036 0x1e0c375810b05de) (w 0xa7404984d904c2 0x3d415d803b0faa 0x18bc0028062808f 0x1e24363804b0cf2)) (q (w 0x1e2c05b86f8800b 0x12e29080a300c6 0x96c2e5832b09fd 0x18bc3ef81790b2e) (w 0x1400d87d503be 0xec02387890d8e 0x11c025829d001a 0x1f4c018800d0076))) (q (q (w 0x10941d58940800b 0x3ea00ec01d0a46 0x1dc40ef4047800a 0xab436282b7018e) (w 0x394147808f0d12 0x96403280008097 0x743d6880b0cda 0x17542ed8113022e)) (q (w 0xbc44d885eb005e 0x3543c1800500b6 0x11c26c804b0036 0xa7400687d50076) (w 0x1f403f84208003 0x1eb41148922803b 0xccc2ea806504f6 0xc1c33689b51002))))) (q (q (q (q (w 0xac415a837b003a 0xbc41fc83f50002 0x6c06a878300b6 0xec02384d90096) (w 0x14614e800d0faa 0x4e17880131361 0x2004141806d05e5 0xac400e83070cda)) (q (w 0x763c182f10026 0xfe402882b30001 0x6c06a805b003a 0xec02384d90096) (w 0x614e800d0faa 0x159c3d681c51069 0x1364178829d02e6 0x1a2415b8012803b))) (q (q (w 0x35400e80010a06 0x1364025801b000a 0xa743ea803b008e 0x43c486c48003) (w 0x21c42f6400189b2 0x16051832f00c6 0x18bc3ef845302cd 0x39400d800503be)) (q (w 0x11c178803b053a 0x1600087950faa 0xf400980230035 0xadc06381a30152) (w 0x3414e80050d16 0x25400080470faa 0x63e988c30002 0x600087d30061)))) (q (q (q (w 0x77a002c71b08e9 0x38c19c882f0236 0x4fc42b848d0896 0x4e10987890aba) (w 0x11ec00980a7032d 0x6c2ad84ff06fa 0xfcc20b842b084e 0x1c4290844d0f12)) (q (w 0x1f54006829d0206 0x3342a040138002 0x6c31c86890136 0x10ac23a401d853a) (w 0x17e420080688047 0x17ec11480790be2 0x1754089806503be 0x22fc3b288010ee2))) (q (q (w 0x1a24183866d056e 0x3ec17884d900b6 0x424002844a8063 0xc434581a30eca) (w 0x8c07d82f112a6 0xa7448f801b066a 0x4009810310ae 0xba002c00d0faa)) (q (w 0xcd401180050b7e 0xa7442b891f0036 0x1e2408180130002 0x63e9804d0fa6) (w 0x7ba002c0070109 0x364104854106aa 0x117c1e5810f0f7e 0x13c40f85d901ae)))))) (q (q (q (q (q (w 0xbbc31d8105096a 0x174c04880550d26 0xbfc000832f0182 0x6c07b86c10d5e) (w 0x1c365848100ee 0xa5a006c29d000a 0x44b087a3021a 0x1dc00d80f705fe)) (q (w 0x1400386cb0902 0x2d42f9800d053a 0x1e2400080070d7e 0x4ec0ab85de801b) (w 0x255c26784290cee 0x403b847507e6 0xbfc00680050902 0x253c00386cb053a))) (q (q (w 0x1c3a006c789001a 0x4e07e855d0192 0xcc0d682770811 0x11cc1e5845f0722) (w 0x176c287880b08de 0x1a4c177863b103e 0x2d407b865f0026 0x1afc17f86cb0d82)) (q (w 0x1c2a6829d0d6e 0x34c3c4800d0002 0xf4400a40138002 0x255c2948509099e) (w 0x3241f9870f090e 0x3f417f86cb08ea 0xa74009800d000e 0x4c4a787890002)))) (q (q (q (w 0x340038722801b 0x614091806e8027 0xfc34482e90eda 0x1dc00d80cb096a) (w 0xa7424080f9012e 0x30c48140158dd6 0x26c1f28337030a 0x1a5c19c833f0036)) (q (w 0x2bc05281e903ce 0xb24255825310c6 0x542ae89611096 0x1e6444380fd053a) (w 0x1e741db861a802b 0x25c3b68705065e 0x1724405846f08aa 0x207c2ea85db0a1e))) (q (q (w 0x5435282ef0c76 0x1cec443879901ee 0x3400084dd10d6 0x56006808d0026) (w 0x1efc26787850039 0x176407f881d0bf6 0x11d407683f30baa 0x1cec23d893d0312)) (q (w 0x4c00682b909ba 0x341348001002a 0x2ec3e88340801b 0x3f414e8481005a) (w 0x4e000800d094e 0x1374005c0b50015 0x400680130e76 0x4009800a802b))))) (q (q (q (q (w 0xf443f2400b801a 0x9540de868706be 0xac43aa893f1162 0xb4c00d84a70f66) (w 0x128402b4023853a 0x17544b885fb01d6 0x86c24f83210672 0xac429080fd037a)) (q (w 0xb4c00d84a70f66 0xb3c2d0402f853a 0x32c12a86890112 0xac407e82a3053e) (w 0x175401a83208063 0x13740178031103a 0xb4c00d81810016 0x4c3d982b1002a))) (q (q (w 0x34000829d094e 0x109c07581e08017 0xa7400584a702b2 0x2e006800101fa) (w 0x109c04687890455 0x14843aa897101d6 0x3400584a70026 0x1ada005c00101fa)) (q (w 0x36003873b0282 0x126a009c7890d99 0xb640de853d0662 0x20742e487bf0caa) (w 0x1c4d885d50bb2 0x56178825d0902 0xa7400a878905fd 0x1c0058013000e)))) (q (q (q (w 0x3dc0924015801a 0x21ac3cd8799110e 0x2c006801509ba 0xbe04680d2801b) (w 0x4a006c001001a 0xe2a009c0070016 0x2642a183390166 0x11bc00d837706aa)) (q (w 0x1a4c2a0804108e6 0x20743df880b0d7a 0x17642ed810104fe 0x1afc4d880f70baa) (w 0xa7417f86cb0d82 0x4c178800d000e 0x3a002c789000a 0x1a9419785430e0a))) (q (q (w 0x3dc080827f0eda 0x1cec3cd8799110e 0x1426e886b0e46 0xbc00680070016) (w 0x128c02240058002 0xe2419c818d0c92 0x2041c5847b0cf2 0x14003800b0d6e)) (q (w 0x100c06f400d8002 0xd1c088801b0d26 0x17ec302864f0672 0x175c35e80ab0b92) (w 0x1b344d8801f0baa 0xa7417f86cb0d8a 0x1400380010016 0x363c4800d002a))))))) (q (q (q (q (q (q (w 0x1e6c39d80110001 0xd1c055400f8016 0x24f400e40118052 0x17ec3df800f0022) (w 0x221c2ea85d9103a 0x13741ad86c50f32 0x14003829d001a 0x12006c0010016)) (q (w 0xe22002c00d129e 0x129c473864903ba 0x2c24086ff001b 0x3e14e8001000a) (w 0x460d581a50dfd 0x1bd41a080190861 0x129c10780170d0a 0x1400582d3001e))) (q (q (w 0x108c050400f8002 0x118419786a50a86 0x39c4e284810eda 0x234016873b0f36) (w 0xa7400784dd10d6 0x3e00080050016 0xac42ee882f0ec1 0x2f449686030212)) (q (w 0x6ac29284b707ca 0x1ac03d8341073e 0x6c1078685017e 0x58c117838105a6) (w 0x11d421583f31236 0x13cc23d8389010e 0x129c32483850672 0x3c00686ff0902)))) (q (q (q (w 0x14000829d0016 0xadc28783ea8027 0x1cec344892d05e2 0x4c26e80a5064a) (w 0x58c1c4842b010e 0x11ec32484750986 0x2c10784f3129a 0x3c0008005094e)) (q (w 0x161e283630003 0x2e00387890d69 0x2c05c84930011 0xf140008717000a) (w 0x1c8c002c001006e 0x41bf4007800e 0xd740024001800a 0x1c18880008013))) (q (q (w 0x2e0508004800f 0x1a1c132821302b5 0x12007c52101d2 0x83c24c40138fa6) (w 0x26e424086ff1252 0x12dc05e4015894e 0x49c10783810682 0x1e6c4e284610d4a)) (q (w 0x69400484dd10d6 0xcbc24086ff1252 0x1400a84a70eba 0x76003800b0026) (w 0x2426e809f0ed9 0x1c00a801d0013 0x7600980050016 0x1424291805f091d))))) (q (q (q (q (w 0x44021826b076e 0x1b4200fc75d065e 0x3c3d9839707a2 0x7c16984a70926) (w 0x74005801f0012 0x260098007000a 0x1c8a007c6490711 0x272004c0050012)) (q (w 0xe2423d801d810e 0x5432484810b76 0x2c253820f11ce 0x4c0048007000a) (w 0x20c0798020802b 0x242c16581c701d2 0xe241a0847b010e 0xb1c1e0842706fa))) (q (q (w 0x83c00b894d11ce 0x1d7400a84a705a6 0x2400380050016 0x12dc0a640058026) (w 0x3ac1a0829900ba 0xdc4253820f125a 0x8ac37185f3059a 0x58c00380130016)) (q (w 0xc44002894f000a 0x83c32040018002 0x1e0958000800b 0x2004c3090001) (w 0xc34000400b8402 0x5617280008027 0x200fc2e10001 0x1f6400040219322)))) (q (q (q (w 0xbe17180008053 0x1de2000c2fd0001 0x221c00d819509f6 0x1ff401683470d12) (w 0x8743e98593018a 0x120400584dd0442 0xce3e9800a8063 0x19e42d680250161)) (q (w 0x141c06a801b004b 0xcc01684dd110e 0x1c8c240800b0062 0xc6005837f0016) (w 0xd633989170c21 0xde26e88870a0d 0x874435888709f5 0x35401b84dd0442))) (q (q (w 0x24018403b8036 0xc4046800a8063 0xc6018816308f6 0xc2016c02d0015) (w 0x164c28340318026 0xec447a80c30e46 0xc4004800b0056 0xaa40a484b1068e)) (q (w 0xcc029800905a6 0x2bc04385b68057 0xac23d86b106de 0xd1c40b80030716) (w 0xe019800b00a6 0x17142bb86010115 0x8c05c402b87e6 0x2400d80090056)))))) (q (q (q (q (q (w 0x4ec24980050062 0x1601980090006 0xcdc37e80150921 0x8440c40238062) (w 0x141a010c023099e 0xdfc005886b0a2e 0x2c39180090016 0x14154813b0036)) (q (w 0x72011c0090006 0xcfc432838b03d2 0x157c00f8508803b 0x7421988cd07a2) (w 0x8c23d847501fa 0xc018800b000a 0x42001c0270066 0x129c32480291236))) (q (q (w 0x2142002c32f0062 0x127c1f980610672 0x129c0068017001e 0xc400482d30036) (w 0xcc169813b0e46 0xe00180090016 0x141c10e822108d9 0x164c0638506801b)) (q (w 0x241a386890e4a 0x1c92007c00b09ba 0x4ec26e8689001a 0xc154800b001e) (w 0xe00587230012 0xc0b780570015 0xe009800b0e46 0x113429089710e05)))) (q (q (q (w 0x1eea006c0030062 0x269a007c0070062 0x137419286a510ba 0x21ac00680118016) (w 0x123a00bc00b0066 0xc402c87030f1a 0xcc00680070006 0x1e00b800f0036)) (q (w 0x63c01c824f0919 0x129c00c802d11ce 0xdfa006c0030062 0xc6a003c00b000e) (w 0x148416980fd05a2 0xc01884a70032 0x5e0728002801f 0xcc007801110d5))) (q (q (w 0x1352008c00b000e 0x159c28382ab0562 0x3426e886b018a 0x5c00d80d50022) (w 0x1c0058033001e 0x1c9426e800a800f 0x1e0058723000e 0xc41d880150891)) (q (w 0x73c0cf84c4801b 0xec40068491005e 0x22bc010400d8062 0x6c06a803700c2) (w 0xcc003800b001a 0x412780ae801b 0x1b2420981cf0b6e 0xc005802500a6))))) (q (q (q (w 0xec00680330062 0x2c1bf80070016 0xc02480528003 0xc40148034801b) (w 0x145c005400f865e 0x19c007886b0572 0x3400d80d5006e 0x2c1bf80070016)) (q (w 0x1db42b38232801b 0x23d41ca886b09ba 0xe1409e836500e6 0x14c1a383f30826) (w 0x400680030016 0xdfc003800b0076 0x2400587230016 0x1132000c00b011a))) (q (q (w 0x1e00180310856 0x4001841900a5 0x3540628036801b 0x654005800d0036) (w 0xdfc00080070006 0x1e00587230016 0x1c00580050fa5 0xc6c10787d2800b)) (q (w 0x1d44518005002e 0x4001800b0856 0x35401b40058062 0x1e26e80c50e4a) (w 0x1c00081950005 0x2c002800d0036 0xc070800b0e46 0x980090002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h95 h96 h97 h103 h104 h110 h115 h117
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1081 18),Z2232,Z3722⟩,⟨(R u103 Z346 103),(R u18 Z1303 18),(R Z2511 u51 51),Z3929⟩,⟨Z613,Z1536,Z2947,Z4020⟩,⟨(R u32 Z796 32),(R u98 Z1950 98),Z3412,Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R u55 Z1148 55),Z2261,Z3774⟩,⟨(R u65 Z440 65),(R (R Z1364 u31 31) u59 59),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3951⟩,⟨Z646,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2992,Z4042⟩,⟨(R u18 (R u1 Z838 1) 18),Z2088,Z3489,Z4164⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1202 32),(R (R Z2302 u47 47) u61 61),Z3860⟩,⟨Z498,(R u32 Z1412 32),(R u55 Z2716 55),Z3973⟩,⟨Z702,(R u103 Z1779 103),(R (R Z3096 u59 59) u64 64),Z4063⟩,⟨(R Z940 u51 51),(R u34 Z2119 34),Z3574,(R Z940 u51 51)⟩⟩,⟨⟨Z300,Z1259,Z2345,Z3899⟩,⟨Z544,(R u95 Z1474 95),(R u55 Z2863 55),Z3997⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4121⟩,⟨(R u82 Z998 82),(R Z2192 u47 47),Z3632,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1094 18),Z2240,Z3737⟩,⟨Z393,(R u82 Z1319 82),(R u34 (R u18 Z2560 18) 34),(R Z3935 u117 117)⟩,⟨Z618,(R u127 (R u95 Z1592 95) 127),(R (R Z2961 u123 123) u125 125),Z4026⟩,⟨Z807,(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3437,Z4146⟩⟩,⟨⟨(R u65 Z128 65),(R u95 Z1169 95),Z2267,Z3823⟩,⟨(R u65 Z447 65),(R u95 Z1372 95),(R u115 Z2679 115),Z3958⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2998,Z4047⟩,⟨(R u82 (R u65 Z864 65) 82),Z2094,Z3496,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3866⟩,⟨Z519,Z1428,Z2767,Z3978⟩,⟨(R Z721 u110 110),(R u103 Z1790 103),(R (R Z3120 u123 123) u128 128),Z4085⟩,⟨(R u115 Z961 115),(R u34 Z2132 34),Z3589,(R u115 Z961 115)⟩⟩,⟨⟨Z314,Z1274,Z2446,Z3907⟩,⟨Z548,Z1500,Z2898,Z4004⟩,⟨(R u32 Z780 32),(R u103 Z1880 103),Z3319,Z4125⟩,⟨(R u82 Z1009 82),Z2198,Z3639,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1119 82),Z2252,Z3756⟩,⟨Z406,(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3939⟩,⟨Z628,(R u127 (R u95 Z1598 95) 127),Z2966,Z4031⟩,⟨Z816,Z2029,Z3456,Z4150⟩⟩,⟨⟨Z172,(R u32 Z1184 32),Z2271,Z3840⟩,⟨Z455,Z1394,Z2690,Z3962⟩,⟨Z663,(R u98 Z1735 98),Z3013,Z4054⟩,⟨(R u82 Z903 82),Z2102,Z3521,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1229 u96 96),Z2331,Z3875⟩,⟨Z529,Z1440,Z2794,Z3982⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1800 34),(R (R Z3198 u61 61) u64 64),Z4099⟩,⟨Z970,(R u98 Z2145 98),Z3596,Z970⟩⟩,⟨⟨Z331,Z1283,(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z558,(R u32 Z1504 32),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4010⟩,⟨Z784,Z1905,Z3327,Z4130⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3651,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u55 Z1133 55),Z2256,Z3762⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3944⟩,⟨Z633,(R u32 (R Z1627 u31 31) 32),Z2978,Z4036⟩,⟨(R Z827 u96 96),Z2076,Z3463,(R Z4160 u117 117)⟩⟩,⟨⟨Z187,(R u32 Z1196 32),Z2283,Z3849⟩,⟨Z488,(R u32 Z1401 32),(R u55 Z2703 55),Z3967⟩,⟨Z690,Z1746,Z3087,Z4058⟩,⟨(R u82 Z914 82),(R Z2112 u97 97),Z3553,(R u82 Z914 82)⟩⟩,⟨⟨Z275,Z1242,Z2341,Z3881⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2808 55) 63),Z3986⟩,⟨Z755,(R u34 Z1815 34),Z3221,Z4116⟩,⟨(R u18 Z982 18),(R u98 Z2158 98),Z3616,(R u18 Z982 18)⟩⟩,⟨⟨(R u103 Z341 103),(R u18 Z1290 18),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3922⟩,⟨Z588,(R u32 Z1515 32),(R (R Z2934 u59 59) u61 61),Z4014⟩,⟨(R u32 Z789 32),(R u34 Z1917 34),Z3339,(R Z4136 u117 117)⟩,⟨Z1046,Z2228,Z3706,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1087 18),Z2233,Z3724⟩,⟨Z347,(R u18 Z1305 18),(R (R Z2539 u97 97) u117 117),Z3930⟩,⟨Z614,Z1545,Z2948,Z4023⟩,⟨(R u32 Z797 32),(R u103 Z1997 103),Z3417,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z125 65),(R u95 Z1160 95),Z2262,Z3794⟩,⟨(R u65 Z441 65),(R (R Z1366 u31 31) u59 59),Z2647,Z3952⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2994,Z4043⟩,⟨(R u18 (R u1 Z840 1) 18),Z2089,Z3491,Z4165⟩⟩,⟨⟨(R u1 Z206 1),Z1205,Z2320,Z3861⟩,⟨Z512,(R u32 Z1413 32),Z2753,Z3974⟩,⟨Z705,(R u115 Z1780 115),(R Z3097 u64 64),Z4064⟩,⟨(R u115 Z950 115),(R u34 Z2122 34),Z3575,(R u115 Z950 115)⟩⟩,⟨⟨Z302,Z1260,Z2354,Z3900⟩,⟨Z545,(R u95 Z1476 95),(R u55 Z2865 55),Z3998⟩,⟨Z777,(R Z1850 u104 104),(R (R Z3229 u110 110) u128 128),Z4122⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3633,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1109 82),Z2241,Z3739⟩,⟨(R Z401 u104 104),(R u82 Z1322 82),(R u34 (R u18 Z2561 18) 34),Z3936⟩,⟨Z621,(R u127 (R u95 Z1594 95) 127),(R Z2962 u123 123),Z4027⟩,⟨Z808,(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3439,Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R u95 Z1172 95),Z2268,Z3833⟩,⟨(R u65 Z449 65),(R u95 Z1378 95),(R u115 Z2680 115),Z3959⟩,⟨Z654,(R u34 Z1714 34),Z3003,Z4048⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,Z3498,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1218,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3868⟩,⟨Z522,Z1429,Z2768,Z3979⟩,⟨(R Z722 u110 110),(R u115 (R u103 Z1791 103) 115),(R (R Z3122 u123 123) u128 128),(R Z4093 u117 117)⟩,⟨(R u115 Z962 115),(R u34 Z2134 34),Z3591,(R u115 Z962 115)⟩⟩,⟨⟨(R Z323 u39 39),Z1277,Z2448,Z3909⟩,⟨Z551,(R u32 Z1501 32),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4007 u117 117)⟩,⟨Z781,(R u103 Z1882 103),Z3321,Z4126⟩,⟨(R u82 Z1010 82),(R (R Z2217 u111 111) u123 123),Z3641,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1120 82),Z2253,Z3758⟩,⟨(R u1 Z411 1),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z630,(R u127 (R u95 Z1599 95) 127),Z2968,Z4032⟩,⟨Z818,Z2031,Z3458,Z4151⟩⟩,⟨⟨Z175,(R u32 Z1187 32),Z2273,Z3841⟩,⟨(R Z483 u2 2),(R u32 Z1395 32),Z2691,Z3963⟩,⟨Z665,(R u98 Z1736 98),Z3015,Z4055⟩,⟨(R u82 Z909 82),Z2103,Z3525,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1234 u96 96),Z2332,Z3876⟩,⟨Z530,(R Z1441 u96 96),Z2795,Z3983⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1810 34),(R (R Z3199 u61 61) u64 64),Z4101⟩,⟨(R u18 Z971 18),(R u98 Z2151 98),Z3613,(R u18 Z971 18)⟩⟩,⟨⟨(R u103 Z333 103),Z1286,(R (R Z2460 u47 47) u64 64),Z3916⟩,⟨Z560,Z1510,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4011⟩,⟨(R u32 Z785 32),(R u34 Z1906 34),Z3328,Z4131⟩,⟨Z1032,Z2223,Z3670,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u55 Z1136 55),Z2257,Z3763⟩,⟨(R u1 Z423 1),Z1337,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3945⟩,⟨Z634,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2989,Z4039⟩,⟨(R Z828 u96 96),Z2077,Z3465,(R Z4161 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1197 32),(R (R Z2297 u47 47) u61 61),Z3854⟩,⟨Z489,Z1403,(R u55 Z2704 55),Z3970⟩,⟨Z694,(R (R Z1769 u39 39) u51 51),(R (R Z3092 u59 59) u64 64),(R Z4060 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2114 u97 97),Z3559,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z287,Z1247,Z2342,Z3895⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2815 55) 63),Z3989⟩,⟨(R u95 Z758 95),(R u98 Z1827 98),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4117⟩,⟨(R u18 Z983 18),(R Z2166 u110 110),Z3618,(R u18 Z983 18)⟩⟩,⟨⟨(R u103 Z342 103),(R u18 Z1293 18),(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3923⟩,⟨Z590,(R u32 Z1516 32),(R (R Z2935 u59 59) u61 61),Z4016⟩,⟨(R u32 Z791 32),(R u34 Z1918 34),Z3341,Z4137⟩,⟨(R Z1074 u117 117),Z2229,Z3716,(R Z1074 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1088 18),Z2235,Z3733⟩,⟨Z353,(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨Z615,Z1546,(R (R Z2959 u123 123) u125 125),Z4024⟩,⟨Z804,(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3432,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1161,Z2265,Z3799⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),(R Z2670 u51 51),(R Z3956 u117 117)⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2995,(R Z4045 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2091,Z3493,Z4166⟩⟩,⟨⟨(R u1 Z207 1),Z1212,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3863⟩,⟨Z513,Z1423,Z2755,(R Z3976 u117 117)⟩,⟨(R Z719 u110 110),Z1781,(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨Z951,(R u34 Z2125 34),Z3578,Z951⟩⟩,⟨⟨Z305,Z1265,Z2355,Z3901⟩,⟨Z546,(R u95 Z1485 95),(R u55 Z2866 55),Z3999⟩,⟨Z778,Z1852,Z3317,Z4123⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3635,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1113 82),Z2242,Z3741⟩,⟨(R Z403 u104 104),(R u82 Z1323 82),(R u98 (R u82 Z2577 82) 98),Z3937⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),(R (R Z2964 u123 123) u125 125),(R Z4029 u117 117)⟩,⟨Z810,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3445,Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R Z1178 u119 119),Z2269,Z3835⟩,⟨(R u65 Z450 65),(R u95 Z1384 95),(R u115 Z2681 115),Z3960⟩,⟨Z657,(R u34 Z1719 34),Z3004,Z4049⟩,⟨(R u18 Z894 18),Z2097,Z3500,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1224,(R (R Z2328 u111 111) u125 125),Z3873⟩,⟨Z524,Z1430,Z2776,Z3980⟩,⟨(R Z723 u110 110),(R u115 Z1792 115),Z3177,Z4095⟩,⟨(R u115 Z963 115),(R u34 Z2135 34),Z3593,(R u115 Z963 115)⟩⟩,⟨⟨Z328,Z1280,(R (R Z2456 u47 47) u64 64),(R Z3913 u117 117)⟩,⟨Z554,(R u32 Z1502 32),(R (R Z2907 u119 119) u128 128),(R Z4008 u117 117)⟩,⟨Z782,(R u103 Z1893 103),Z3324,(R Z4128 u117 117)⟩,⟨(R u82 Z1011 82),(R (R Z2219 u111 111) u123 123),Z3642,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1121 82),Z2254,Z3759⟩,⟨(R u1 Z414 1),(R u82 Z1331 82),(R u115 Z2623 115),Z3942⟩,⟨Z631,(R (R u95 Z1600 95) u96 96),Z2969,Z4033⟩,⟨Z821,Z2064,Z3460,(R Z4158 u117 117)⟩⟩,⟨⟨Z184,(R u32 Z1190 32),Z2275,Z3847⟩,⟨(R Z484 u2 2),(R u32 Z1399 32),Z2692,Z3964⟩,⟨Z670,(R u98 Z1739 98),Z3017,Z4056⟩,⟨(R u82 Z910 82),Z2106,Z3546,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2333,Z3878⟩,⟨Z531,Z1447,(R Z2802 u117 117),Z3984⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1811 34),(R (R Z3200 u61 61) u64 64),Z4114⟩,⟨(R u18 Z974 18),(R u98 Z2152 98),Z3614,(R u18 Z974 18)⟩⟩,⟨⟨(R u103 Z335 103),Z1287,(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3918⟩,⟨Z564,(R u32 Z1513 32),Z2912,Z4012⟩,⟨Z786,(R u34 Z1910 34),Z3333,Z4132⟩,⟨Z1038,Z2224,Z3697,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u55 Z1139 55),Z2258,Z3764⟩,⟨(R u1 Z424 1),Z1341,(R (R u115 Z2643 115) u119 119),Z3947⟩,⟨Z643,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2990,Z4040⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,Z3467,Z4162⟩⟩,⟨⟨Z194,(R u32 Z1199 32),(R (R Z2299 u47 47) u61 61),Z3858⟩,⟨Z491,Z1404,Z2710,Z3971⟩,⟨Z695,(R u103 Z1777 103),(R (R Z3093 u59 59) u64 64),Z4061⟩,⟨Z917,(R Z2115 u97 97),Z3560,Z917⟩⟩,⟨⟨Z288,Z1248,Z2343,Z3896⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2821 55) 63),Z3995⟩,⟨(R u95 Z764 95),(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),(R Z4119 u117 117)⟩,⟨(R u18 Z985 18),Z2170,Z3619,(R u18 Z985 18)⟩⟩,⟨⟨(R u103 Z344 103),(R u18 Z1297 18),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3924⟩,⟨Z593,Z1533,(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨(R u32 Z793 32),(R u98 Z1937 98),Z3384,Z4138⟩,⟨Z1076,Z2230,Z3718,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1089 18),Z2236,Z3735⟩,⟨Z387,(R u82 Z1316 82),(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z616,(R Z1547 u96 96),(R (R Z2960 u123 123) u125 125),Z4025⟩,⟨Z805,(R (R (R u103 Z2006 103) u104 104) u111 111),Z3434,Z4145⟩⟩,⟨⟨(R u65 Z127 65),(R u95 Z1163 95),Z2266,Z3816⟩,⟨(R u65 Z446 65),(R u95 Z1368 95),(R u115 Z2678 115),Z3957⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),Z2997,Z4046⟩,⟨(R u82 (R u65 Z862 65) 82),Z2093,Z3495,Z4167⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R (R Z2324 u110 110) u111 111),Z3864⟩,⟨Z518,Z1424,Z2762,Z3977⟩,⟨(R Z720 u110 110),(R u115 (R u103 Z1789 103) 115),(R (R Z3119 u123 123) u128 128),Z4083⟩,⟨(R u115 Z952 115),(R u34 Z2131 34),Z3579,(R u115 Z952 115)⟩⟩,⟨⟨Z308,Z1271,Z2435,Z3904⟩,⟨Z547,(R Z1498 u125 125),(R u55 Z2869 55),Z4000⟩,⟨Z779,(R Z1875 u39 39),Z3318,Z4124⟩,⟨(R u82 Z1008 82),(R (R Z2196 u47 47) u59 59),Z3637,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1115 82),Z2250,Z3745⟩,⟨(R Z404 u104 104),(R u82 Z1325 82),(R u98 (R u82 Z2583 82) 98),Z3938⟩,⟨Z626,(R u127 (R u95 Z1597 95) 127),Z2965,Z4030⟩,⟨Z814,Z2026,Z3452,Z4149⟩⟩,⟨⟨Z139,Z1182,Z2270,Z3837⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),(R u115 Z2682 115),Z3961⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),Z3010,Z4051⟩,⟨(R u18 (R Z900 u2 2) 18),Z2100,Z3505,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1227,Z2330,Z3874⟩,⟨Z525,Z1436,Z2793,Z3981⟩,⟨Z724,Z1799,Z3196,Z4097⟩,⟨Z964,(R u34 Z2137 34),Z3595,Z964⟩⟩,⟨⟨(R u103 Z330 103),Z1282,(R (R Z2458 u47 47) u64 64),Z3914⟩,⟨Z556,(R u32 Z1503 32),(R (R Z2908 u104 104) u119 119),Z4009⟩,⟨(R u32 Z783 32),(R (R Z1903 u97 97) u117 117),Z3325,Z4129⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),Z3644,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1129,Z2255,Z3760⟩,⟨(R u1 Z417 1),(R u82 Z1332 82),(R u115 Z2630 115),Z3943⟩,⟨Z632,(R u32 Z1617 32),Z2971,Z4034⟩,⟨(R Z824 u96 96),Z2067,Z3462,(R Z4159 u117 117)⟩⟩,⟨⟨Z185,(R u32 Z1191 32),Z2276,Z3848⟩,⟨Z486,(R u32 Z1400 32),Z2699,Z3965⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3071,Z4057⟩,⟨(R u82 Z912 82),Z2109,Z3547,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1236,Z2339,Z3879⟩,⟨Z532,Z1453,(R Z2804 u117 117),Z3985⟩,⟨(R u95 Z753 95),(R u34 Z1812 34),(R (R Z3201 u61 61) u64 64),Z4115⟩,⟨(R u18 Z981 18),(R u98 Z2157 98),Z3615,(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z336 103),Z1288,(R (R (R Z2483 u104 104) u110 110) u111 111),Z3919⟩,⟨Z565,(R u32 Z1514 32),Z2922,Z4013⟩,⟨(R u32 Z787 32),(R u34 Z1916 34),Z3337,Z4134⟩,⟨Z1043,Z2227,Z3704,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u55 Z1145 55),Z2259,Z3765⟩,⟨(R u65 Z437 65),(R (R Z1363 u31 31) u59 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3950⟩,⟨Z645,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2991,Z4041⟩,⟨(R u18 (R u1 Z836 1) 18),Z2086,Z3488,Z4163⟩⟩,⟨⟨(R u1 Z195 1),(R u32 Z1200 32),(R (R Z2300 u47 47) u61 61),Z3859⟩,⟨Z497,(R u32 Z1407 32),(R u55 Z2713 55),Z3972⟩,⟨Z700,(R u115 (R u103 Z1778 103) 115),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨Z922,Z2117,Z3572,Z922⟩⟩,⟨⟨(R Z296 u66 66),Z1251,Z2344,Z3897⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2859,Z3996⟩,⟨(R u95 Z767 95),(R u98 Z1839 98),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4120⟩,⟨(R u82 Z997 82),(R (R Z2191 u47 47) u59 59),Z3620,(R u82 Z997 82)⟩⟩,⟨⟨(R u103 Z345 103),(R u18 Z1302 18),Z2488,Z3926⟩,⟨Z612,Z1535,Z2946,Z4018⟩,⟨(R u32 Z794 32),(R u98 Z1938 98),Z3385,Z4139⟩,⟨(R u18 Z1077 18),Z2231,Z3719,(R u18 Z1077 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
