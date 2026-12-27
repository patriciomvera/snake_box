import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2208913 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685058227) (lf 6241755165) (lf 3490135)) (node (lf 5570207763) (lf 1646787) (lf 136904835670185) (lf 229392)) (node (lf 1368227) (lf 5436448843) (lf 66528306159701) (lf 11677491246)) (node (lf 7315365933) (lf 133605092909203) (lf 3408159) (lf 15704342629))) (node (node (lf 79187223900077411688054791) (lf 101717107859607) (lf 63229100089443) (lf 3457383)) (node (lf 14228299922) (lf 98530627489893313900199942) (lf 15772442827) (lf 1335320)) (node (lf 56628540153895) (lf 1695823) (lf 13872528070710125199416) (lf 119858981978166)) (node (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3457327) (lf 136355548954736))) (node (node (lf 11476787339) (lf 16711622839) (lf 1892455) (lf 3482023)) (node (lf 10330428896601853558792) (lf 7047028807) (lf 1080994218402152620) (lf 11677319196)) (node (lf 8486322021408760414342) (lf 113813011087502) (lf 8657936445) (lf 15704342595)) (node (lf 62125695639569) (lf 118211594469526) (lf 3440955) (lf 62125695639569))) (node (node (lf 43433863553039) (lf 12685090993) (lf 66528037642343) (lf 3187075)) (node (lf 51131384569883) (lf 58829979607051) (lf 64329148424243) (lf 1597603)) (node (lf 3154468875) (lf 1728595) (lf 3350935) (lf 136353267253326)) (node (lf 92487031301390908245950482) (lf 1794139) (lf 3244363) (lf 92487031301390908245950482)))) (node (node (node (lf 1335431) (lf 16443220149) (lf 6376087639) (lf 3391835)) (node (lf 5570453523) (lf 1745097) (lf 1925227) (lf 1597456)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 8121131093) (lf 119858445107246)) (node (lf 15906218155) (lf 8929206034056095482002) (lf 3522847) (lf 16241279077))) (node (node (lf 11208417415) (lf 101167352037526) (lf 133606435250403) (lf 3359083)) (node (lf 5838675991) (lf 113812943986823) (lf 1941613) (lf 1597464)) (node (lf 56628540137479) (lf 12322848423588720623686) (lf 136905641107641) (lf 131953610063926)) (node (lf 97318524477583) (lf 12617996333166656897094) (lf 3162419) (lf 97318524477583))) (node (node (lf 13624500363) (lf 1414163271698956314) (lf 1612345848116068390) (lf 3424627)) (node (lf 1269787) (lf 14027399367) (lf 13577380161132188991568) (lf 14362001436)) (node (lf 7046766631) (lf 62127843434513) (lf 1711438234930348092) (lf 16241279043)) (node (lf 11879702697) (lf 66526426882073) (lf 3350935) (lf 11879702697))) (node (node (lf 113811198697611) (lf 12617973936) (lf 66527500754985) (lf 3416479)) (node (lf 10478164998020038606860) (lf 120410416455883) (lf 1666395641519685682) (lf 14362632278)) (node (lf 129204361732267) (lf 50033618214931) (lf 3514795) (lf 126458199326806)) (node (lf 133602945163411) (lf 12765570287405265141786) (lf 3457359) (lf 133602945163411)))) (node (node (node (lf 1597579) (lf 31339772698647) (lf 778327) (lf 3514795)) (node (lf 14161207443) (lf 1876181) (lf 1630362445917470794) (lf 1875984)) (node (lf 1876137) (lf 15906480331) (lf 136905641320629) (lf 128654538260526)) (node (lf 12684992653) (lf 5973385237) (lf 3260709) (lf 128658296356966))) (node (node (lf 22541666230281) (lf 31339772715033) (lf 827491) (lf 3539307)) (node (lf 118209782145171) (lf 118211393151111) (lf 7315742765) (lf 827416)) (node (lf 100616656707719) (lf 114912858300615) (lf 136905573990584) (lf 13826023502)) (node (lf 96768768688270) (lf 119311441748167) (lf 3408183) (lf 96768768688270))) (node (node (lf 24740957921293) (lf 172626681348122) (lf 128108608413863) (lf 3309941)) (node (lf 50029725442067) (lf 15638077641) (lf 132507057856721) (lf 15704342556)) (node (lf 12416524455) (lf 14027448525) (lf 25636634718) (lf 117661569302606)) (node (lf 16174686377) (lf 14564384981) (lf 3227973) (lf 16174686377))) (node (node (lf 113261375774858) (lf 680003) (lf 136905372803303) (lf 3359103)) (node (lf 157236471218198) (lf 129207314800843) (lf 16443662515) (lf 15704809578)) (node (lf 1053937981860438178) (lf 102158438020455122562727954) (lf 3391755) (lf 136353804124246)) (node (lf 3825639475) (lf 14698569931) (lf 3244369) (lf 3825639475)))) (node (node (node (lf 1105927) (lf 1396146674501730326) (lf 1810641) (lf 3342691)) (node (lf 15944596496403) (lf 56630151028807) (lf 15906726115) (lf 16241278992)) (node (lf 1026919682631073954) (lf 15906611405) (lf 1103514964915290292) (lf 12214362166)) (node (lf 26941189349415) (lf 16443416787) (lf 3309863) (lf 131957099724906))) (node (node (lf 5033385995) (lf 11511025036863824265240) (lf 1876195) (lf 3375473)) (node (lf 963870385950048390) (lf 8486430125394151096454) (lf 132507057873101) (lf 16107044888)) (node (lf 127005338427527) (lf 114363102478534) (lf 1925339) (lf 14631329882)) (node (lf 62125695688749) (lf 118761685926086) (lf 3522871) (lf 62125695688749))) (node (node (lf 1140973575) (lf 499741) (lf 1044962122311188646) (lf 3424633)) (node (lf 745499) (lf 58829174317131) (lf 132506990739632) (lf 11677319203)) (node (lf 15637881001) (lf 16174948559) (lf 3162371) (lf 126457662455886)) (node (lf 7717953587) (lf 136903762043081) (lf 3211591) (lf 7717953587))) (node (node (lf 10035244958226898321416) (lf 1728707) (lf 136904835915945) (lf 3473791)) (node (lf 319523) (lf 8634004080183119200394) (lf 16309182643) (lf 16241680498)) (node (lf 4094009387) (lf 133605361361107) (lf 3424537) (lf 131956025983066)) (node (lf 7852204085) (lf 6241869909) (lf 3342675) (lf 7852204085))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 14832853205) (lf 3539287)) (node (lf 5570224147) (lf 1679555) (lf 8855486620552901755048) (lf 1335312)) (node (lf 1400995) (lf 6241755211) (lf 66528306159669) (lf 13087653934)) (node (lf 11879686315) (lf 8043744303020015894674) (lf 3440927) (lf 15705350250))) (node (node (lf 10134610055) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 1237015) (lf 98531217785703672605851654) (lf 15772442795) (lf 11677319192)) (node (lf 30239724199943) (lf 44535523139655) (lf 13872528070710125068344) (lf 15369420854)) (node (lf 1360112928808026126) (lf 1761367) (lf 3506479) (lf 136355683172466))) (node (node (lf 13624270987) (lf 16711622837) (lf 57731273482279) (lf 3539313)) (node (lf 10330573011789929414664) (lf 5973352521) (lf 1067481769849749676) (lf 12214255644)) (node (lf 3288670247) (lf 1712209) (lf 8657805373) (lf 15705071722)) (node (lf 11215841098488869093392) (lf 1777753) (lf 3473723) (lf 11215841098488869093392))) (node (node (lf 5301723147) (lf 1548473) (lf 62129454243913) (lf 3219847)) (node (lf 10478020865789331144716) (lf 99739700883462732043010058) (lf 63228563054643) (lf 13825064995)) (node (lf 7181033515) (lf 50033618231379) (lf 3416479) (lf 119861129461846)) (node (lf 100617462112403) (lf 12765570287955625001034) (lf 3342667) (lf 100617462112403)))) (node (node (node (lf 1597575) (lf 9002857885867424759956) (lf 6376087631) (lf 3490139)) (node (lf 14161191059) (lf 1876169) (lf 59930565173323) (lf 13825064976)) (node (lf 1417379) (lf 7315496973) (lf 8121131061) (lf 11677769774)) (node (lf 12685025453) (lf 1744981) (lf 3178789) (lf 16242221170))) (node (node (lf 13355901063) (lf 100617260679318) (lf 8634112179769926238370) (lf 3391851)) (node (lf 47832447000599) (lf 127008023060679) (lf 7584194667) (lf 13825064984)) (node (lf 88859811084653856798556166) (lf 12322848423588720623630) (lf 136904835801273) (lf 133053121708086)) (node (lf 96218744414351) (lf 12617996333166656897046) (lf 3277107) (lf 96218744414351))) (node (node (lf 7453250302387237781643) (lf 172627352502314) (lf 1612345298024710182) (lf 3473779)) (node (lf 1946378251) (lf 14564270279) (lf 13577380161132188991536) (lf 14630469660)) (node (lf 3825606697) (lf 62127843418129) (lf 1711438234393477180) (lf 16241942642)) (node (lf 132503030849705) (lf 66526426865689) (lf 3547567) (lf 132503030849705))) (node (node (lf 113811198697607) (lf 1597507) (lf 66528037642313) (lf 3441021)) (node (lf 1812127759) (lf 129206509478091) (lf 1666395090623021106) (lf 14631067738)) (node (lf 129204227498123) (lf 63228026183699) (lf 3547567) (lf 128657222615126)) (node (lf 819754100241744018) (lf 121510733439179) (lf 3490127) (lf 819754100241744018)))) (node (node (node (lf 1335443) (lf 30239992635415) (lf 778319) (lf 3162467)) (node (lf 12013756563) (lf 1026937276964864194) (lf 1630362445917470762) (lf 15435874320)) (node (lf 1482925) (lf 14832771277) (lf 134706483601589) (lf 131953073193006)) (node (lf 15906349229) (lf 7852499029) (lf 3309861) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 66524279136281) (lf 860261) (lf 3260781)) (node (lf 118209782145159) (lf 127007486173319) (lf 7584194637) (lf 1875992)) (node (lf 127005875314855) (lf 114912858300559) (lf 136904768684216) (lf 14362001475)) (node (lf 96768768655502) (lf 119311441748119) (lf 3424567) (lf 96768768655502))) (node (node (lf 11543879818) (lf 1548349) (lf 127008828350631) (lf 3252619)) (node (lf 6107144219) (lf 15638143177) (lf 132507057660081) (lf 16107044892)) (node (lf 15637749927) (lf 132505178595533) (lf 1056889) (lf 119860592590926)) (node (lf 1080961229026328744) (lf 136903762043093) (lf 3260741) (lf 1080961229026328744))) (node (node (lf 113261375774854) (lf 811075) (lf 132506789404873) (lf 3383707)) (node (lf 157236471218190) (lf 120410416439435) (lf 134706483585203) (lf 16107044899)) (node (lf 1053936882281627786) (lf 120410953392339) (lf 3457297) (lf 15369715802)) (node (lf 4094074931) (lf 14698569883) (lf 3162451) (lf 4094074931)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 1777873) (lf 3359079)) (node (lf 29139004497941) (lf 56630687948871) (lf 15906726091) (lf 16643981328)) (node (lf 1368103) (lf 14832738445) (lf 1117027413064843444) (lf 13087719478)) (node (lf 25841409253391) (lf 14832836821) (lf 3359023) (lf 133056611369066))) (node (node (lf 80396297311661228071944203) (lf 12416639157) (lf 1908965) (lf 3408241)) (node (lf 48929945346069) (lf 8486466154191170060422) (lf 132507057873069) (lf 16241279000)) (node (lf 127005875298439) (lf 936862535504150670) (lf 16242262234) (lf 1876163)) (node (lf 62125695688745) (lf 972895731106496662) (lf 3211577) (lf 62125695688745))) (node (node (lf 43431850270727) (lf 4094074909) (lf 127558852591782) (lf 3449251)) (node (lf 10403070090) (lf 58829979639883) (lf 132506990543024) (lf 11678277678)) (node (lf 1400875) (lf 16174948557) (lf 3187075) (lf 128656685744206)) (node (lf 3691405331) (lf 16711885013) (lf 3293511) (lf 3691405331))) (node (node (lf 10035389090457605750796) (lf 1859779) (lf 136905372803273) (lf 3506559)) (node (lf 352291) (lf 8634058123378647646346) (lf 1099011914909499570) (lf 16643981347)) (node (lf 3020251149) (lf 120410819158163) (lf 3391773) (lf 133055537627226)) (node (lf 7852171285) (lf 51133398229021) (lf 3408215) (lf 7852171285))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 14832853197) (lf 3277145)) (node (lf 3422773267) (lf 1745091) (lf 9150634525732254580904) (lf 11677319184)) (node (lf 1466531) (lf 6241787981) (lf 7852679253) (lf 113261375242286)) (node (lf 12684992683) (lf 8929188018558074372242) (lf 3473695) (lf 16107044965))) (node (node (lf 11208351879) (lf 101167352135846) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 1677910023) (lf 118211393167559) (lf 15772246187) (lf 12214255640)) (node (lf 56628540203047) (lf 44535523106831) (lf 13872528070709319761976) (lf 126456051843126)) (node (lf 97318524510375) (lf 48934106587207) (lf 3522863) (lf 97318524510375))) (node (node (lf 11476885643) (lf 16711622825) (lf 1612345848116297798) (lf 3359091)) (node (lf 10330573028832560988180) (lf 7047094345) (lf 1080994217999302828) (lf 1597468)) (node (lf 3825541159) (lf 44535523155985) (lf 1711438234930479196) (lf 16107044931)) (node (lf 11879702701) (lf 48934106603545) (lf 3506491) (lf 11879702701))) (node (node (lf 5301723143) (lf 1548465) (lf 62129454243881) (lf 3375485)) (node (lf 10478164980977407000588) (lf 99740291179273090748661770) (lf 1666395641519816786) (lf 13825761358)) (node (lf 7181000715) (lf 63228026200147) (lf 3449251) (lf 14362124374)) (node (lf 133602945179827) (lf 12765570287955625000986) (lf 3408207) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 1499191) (lf 778331) (lf 3539291)) (node (lf 10403111059) (lf 1745101) (lf 59930564976683) (lf 14362001424)) (node (lf 1417385) (lf 14027432139) (lf 112434528969722038816768052) (lf 15369355310)) (node (lf 11879686285) (lf 5973385299) (lf 3195173) (lf 16643981413))) (node (node (lf 13356032135) (lf 1515577) (lf 8929260084949279064226) (lf 3441003)) (node (lf 3691175943) (lf 118210990497927) (lf 62129722712141) (lf 14362001432)) (node (lf 88859811120682653817520134) (lf 12322848423588720590862) (lf 136905574121688) (lf 136351656640566)) (node (lf 96768768688294) (lf 12617996333166656798742) (lf 3375413) (lf 96768768688294))) (node (node (lf 1155085) (lf 172627352502298) (lf 128108608643271) (lf 3506547)) (node (lf 237595) (lf 15638012103) (lf 13577380161132188794928) (lf 1875996)) (node (lf 7046897705) (lf 62127843385361) (lf 1711431637323710524) (lf 16643981379)) (node (lf 16174686383) (lf 66526426767385) (lf 3178821) (lf 16174686383))) (node (node (lf 95667109314694) (lf 581699) (lf 66528037642281) (lf 3473789)) (node (lf 157231907782670) (lf 113813212455051) (lf 16443662563) (lf 15435874339)) (node (lf 129204361715851) (lf 102157552558725185994768402) (lf 3383707) (lf 131955757547606)) (node (lf 1089970077883973778) (lf 14832853203) (lf 3178833) (lf 1089970077883973778)))) (node (node (node (lf 1597587) (lf 1396146674501828646) (lf 14832836817) (lf 3228003)) (node (lf 14161436819) (lf 1630279) (lf 1630362445917274154) (lf 15704342544)) (node (lf 1876141) (lf 15906513101) (lf 136905641074869) (lf 133052584837166)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 3326245) (lf 133056342933606))) (node (node (lf 1138699) (lf 66524279119897) (lf 893029) (lf 3309933)) (node (lf 100065692762246) (lf 127008023044231) (lf 7584194605) (lf 15435874328)) (node (lf 100617059360903) (lf 114912858267791) (lf 1990891) (lf 14362894422)) (node (lf 96218677297294) (lf 119311441649815) (lf 3473719) (lf 96218677297294))) (node (node (lf 13691363466) (lf 499765) (lf 127558852821190) (lf 3375481)) (node (lf 221203) (lf 1663051) (lf 132506789224625) (lf 16241279004)) (node (lf 12416589993) (lf 14027448521) (lf 1056881) (lf 13825253454)) (node (lf 1466419) (lf 14564384969) (lf 3293509) (lf 1466419))) (node (node (lf 44533509398543) (lf 1630403) (lf 132506789404841) (lf 3408255)) (node (lf 157236471185422) (lf 129206509461643) (lf 16309313747) (lf 16107462768)) (node (lf 1417261) (lf 133605092925651) (lf 3522833) (lf 126458467762266)) (node (lf 3557187605) (lf 990912328639266970) (lf 3227987) (lf 3557187605)))) (node (node (node (lf 4764852231) (lf 101717107957927) (lf 14765719760) (lf 3408231)) (node (lf 46731190542357) (lf 47834057990151) (lf 15906726059) (lf 229400)) (node (lf 30239724216359) (lf 15906480269) (lf 2039929) (lf 113261912113206)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3408175) (lf 136355146301546))) (node (node (lf 9597722763) (lf 136901614297269) (lf 1941733) (lf 3441009)) (node (lf 48929945346057) (lf 1646665) (lf 130307900154029) (lf 16643981336)) (node (lf 6715398561535624495238) (lf 114363102478478) (lf 8658002013) (lf 15435874371)) (node (lf 62125695688721) (lf 118761685926038) (lf 3359035) (lf 62125695688721))) (node (node (lf 3154255887) (lf 4094009373) (lf 127008761233574) (lf 3473785)) (node (lf 14631002258) (lf 50033081278475) (lf 132506722107568) (lf 12215148598)) (node (lf 3154485291) (lf 16174948553) (lf 3293443) (lf 131955220676686)) (node (lf 7717969971) (lf 16711885001) (lf 3342663) (lf 7717969971))) (node (node (lf 10035389090457605750792) (lf 696393) (lf 136905372803241) (lf 3539327)) (node (lf 417827) (lf 8634058124478159274122) (lf 2007157) (lf 16644333688)) (node (lf 7315234859) (lf 133605361377491) (lf 3522845) (lf 136354072559706)) (node (lf 93091568025198314593337364) (lf 6241869853) (lf 3424599) (lf 93091568025198314593337364))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 121510666338508) (lf 3359067)) (node (lf 5570256915) (lf 1679561) (lf 9150666052578913616040) (lf 12214255632)) (node (lf 1859747) (lf 5436448781) (lf 7852679221) (lf 117659421818926)) (node (lf 11611234445) (lf 8929206032956583854226) (lf 3490079) (lf 16108003440))) (node (node (lf 13355835527) (lf 101167352135830) (lf 106994141370980030466244642) (lf 3211625)) (node (lf 3691192343) (lf 127007486189767) (lf 1062978719843958954) (lf 548888)) (node (lf 56628003266567) (lf 52232104534087) (lf 136905641238745) (lf 128655075131446)) (node (lf 97318524510351) (lf 48934106488855) (lf 3244337) (lf 97318524510351))) (node (node (lf 13624369291) (lf 1116994424628740264) (lf 1612345848116297766) (lf 3391859)) (node (lf 10330573028832560988168) (lf 5436416009) (lf 1974385) (lf 13825064988)) (node (lf 2751782921) (lf 44535523123217) (lf 1711438234930479164) (lf 16107724912)) (node (lf 132503030849709) (lf 48934106505241) (lf 3522875) (lf 132503030849709))) (node (node (lf 5301985295) (lf 1515697) (lf 66527500755017) (lf 3391869)) (node (lf 10478164998020038606868) (lf 99740291233316286277107722) (lf 1666395641519816754) (lf 14362001443)) (node (lf 96218878664843) (lf 63228026216531) (lf 3482023) (lf 15369683030)) (node (lf 133602810945683) (lf 12765570287955624935450) (lf 3440975) (lf 133602810945683)))) (node (node (node (lf 1335435) (lf 31339772796967) (lf 6376054863) (lf 3318163)) (node (lf 12013723795) (lf 1876173) (lf 58830516477995) (lf 14630469648)) (node (lf 1482921) (lf 14832738507) (lf 136905641320661) (lf 126455514972206)) (node (lf 15906250925) (lf 6241820755) (lf 3227941) (lf 16644874360))) (node (node (lf 13745036271623) (lf 31339772813337) (lf 8929278099347788546210) (lf 3457387)) (node (lf 5838921751) (lf 127008023109831) (lf 7315742797) (lf 14630469656)) (node (lf 100617059377319) (lf 12322848423038629232654) (lf 136905574121656) (lf 13825065027)) (node (lf 792729753094504590) (lf 12617996332616565440534) (lf 3359031) (lf 792729753094504590))) (node (node (lf 15944059559947) (lf 172627352436762) (lf 128108608643239) (lf 3539315)) (node (lf 6107144219) (lf 14564335817) (lf 13577380161131920359472) (lf 15435874332)) (node (lf 11879653543) (lf 12396716465226540220488) (lf 1056863) (lf 16644595832)) (node (lf 16174686381) (lf 12691900403601495457864) (lf 3195205) (lf 16174686381))) (node (node (lf 113259295359110) (lf 614467) (lf 108807751488355205353373736) (lf 3539325)) (node (lf 1288081172219478030) (lf 120410282221707) (lf 16443662547) (lf 15436374118)) (node (lf 783720904639398026) (lf 102158438002440724053245970) (lf 3424519) (lf 133055269191766)) (node (lf 1482805) (lf 14832853195) (lf 3211601) (lf 1482805)))) (node (node (node (lf 873787397950750854) (lf 1396146674501828630) (lf 1810649) (lf 3309923)) (node (lf 1220629) (lf 47834058006599) (lf 1630361895557480490) (lf 16107044880)) (node (lf 1876149) (lf 14027432077) (lf 1117027414004498612) (lf 136351119769646)) (node (lf 1433647) (lf 14832804051) (lf 3211559) (lf 136354877866086))) (node (node (lf 5033287691) (lf 66524279021593) (lf 958565) (lf 3285391)) (node (lf 117657878806662) (lf 7896134315035445444742) (lf 110016382146554406048989228) (lf 15704342552)) (node (lf 127005875364007) (lf 113813078204559) (lf 1990875) (lf 14630469699)) (node (lf 1450033) (lf 118211661586583) (lf 3506487) (lf 1450033))) (node (node (lf 1171471) (lf 499757) (lf 127558852821158) (lf 3408249)) (node (lf 221195) (lf 50033081294923) (lf 132506990739664) (lf 16643981340)) (node (lf 15637815465) (lf 132505178595529) (lf 8658034801) (lf 15369617486)) (node (lf 3691421747) (lf 16711885015) (lf 3342661) (lf 3691421747))) (node (node (lf 44531361882121) (lf 1663171) (lf 136904835915977) (lf 3441023)) (node (lf 1288081172219478030) (lf 8043708269824413548682) (lf 16309313715) (lf 16241279011)) (node (lf 3288703019) (lf 118211795902611) (lf 3375385) (lf 128657491050586)) (node (lf 4094107701) (lf 1810525) (lf 3277139) (lf 4094107701)))) (node (node (node (lf 4765048839) (lf 101717107957911) (lf 1859683) (lf 3424615)) (node (lf 12080816274) (lf 56630151012359) (lf 130307900137643) (lf 286744)) (node (lf 56628003282983) (lf 8707854109071898132620) (lf 13872528070710125199448) (lf 117659958689846)) (node (lf 1360113478899417102) (lf 16443482325) (lf 3440943) (lf 133057014022256))) (node (node (lf 10403045515) (lf 12416639145) (lf 2007269) (lf 3457393)) (node (lf 48932092846103) (lf 5436416071) (lf 132507057627309) (lf 1335324)) (node (lf 8486285992611741450374) (lf 114363102445710) (lf 8658001981) (lf 15436636262)) (node (lf 62125695672337) (lf 118761685827734) (lf 3391803) (lf 62125695672337))) (node (node (lf 5301739535) (lf 12685050028) (lf 1908841) (lf 3539321)) (node (lf 14631002250) (lf 58829174300683) (lf 1990771) (lf 1335363)) (node (lf 7181017131) (lf 1080978823360118984) (lf 3326211) (lf 133054732320846)) (node (lf 7717937171) (lf 1117012018962530504) (lf 3162443) (lf 7717937171))) (node (node (lf 1204243) (lf 11953940565911115726914) (lf 132506789159081) (lf 196624)) (node (lf 811043) (lf 1679437) (lf 8121131123) (lf 100067235512366)) (node (lf 4094042157) (lf 120410953375891) (lf 3359007) (lf 15436914790)) (node (lf 12416622771) (lf 6241820701) (lf 3473751) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11123d2c37d0771 0x111a3d3c26d04e6 0xa4a3d4c0f901fe 0xb2419e47ab859e) (w 0x1740cf47ad8682 0x1ec6339861a8f5f 0x167a3d9c6730afd 0x1ede30f87b58cb6)) (q (w 0x1b23dcc0d901e1 0x196c2c147bb8082 0x196c32c47bd8c3e 0x196432d863c8f7f) (w 0x1f0e21484548f83 0x19522cdc6730b35 0x118428f47c58f66 0x15b433885508f8f))) (q (q (w 0x1f2e33986548f93 0x19662b286590a45 0x19523e6c6730ce1 0x1f1c22287cf8f62) (w 0x19cc2de47d188c2 0x175430785928fa7 0x18823eac27f0212 0x1f6622587d78ace)) (q (w 0x1f3432a47db8cba 0x1f763e385510f9b 0x121a2d7c7cb0b5d 0x8c19f47cb82a6) (w 0x1f8618687aa8fbf 0x19cc31c47e3867e 0x1622338c6710fcb 0x1fa607987e78ad6)))) (q (q (q (w 0x6742cdc59b0c71 0x1fb633d85508fd7 0x16242a8856b0cf9 0x168432085848b13) (w 0x1fc605182268fdf 0xd023f9c0d901e5 0x58c0cf47e38fc6 0x1a3415786928feb)) (q (w 0x162c33085a88fef 0x12122d4c10903c2 0xce23fcc2cd08a2 0x81c28d47fb85da) (w 0x142c12a85468ffb 0xc5426c47ff8aa6 0x11b4265480189ba 0xb3c1df41bb8376))) (q (q (w 0x1f9430d48038592 0x1124402c4c90c37 0x201e2a984ab08c2 0x118429287c10995) (w 0x3ca404c5530956 0x7fc0f5480b8fde 0x203e23884d8901b 0x5a408c13708ad)) (q (w 0x1992409c7350dd2 0x19042f448158ada 0x17aa40bc6790bd3 0x15942d945eb8c22) (w 0x206640a857e8acb 0x1712303c6730c0d 0x19a42df481b8ad2 0x182a40fc581103b))))) (q (q (q (q (w 0x1bac00b481b9036 0x181c33246eb8e72 0x20861aa82928c0f 0x2082411c2af0671) (w 0x19dc2a84821880a 0x73409b81ac8cef 0x209e2b385a0904b 0x37606f800d01b9)) (q (w 0x1d4206fc3510525 0x16da414c4130822 0x161c10c85b78ad2 0x17f632d85fc9057) (w 0x20be1d6882d8b06 0x160a2bfc7e50afd 0x15ac32147e58aca 0x16dc10d4831899e))) (q (q (w 0x5a2dbc1dd0b0e 0x19e236ec71b0dba 0x20ce2a885a10c82 0x15ac2d248358342) (w 0x59e0b381b0906f 0x161a41cc6690ccd 0x54c08c45698ad2 0x20f60e281189077)) (q (w 0x46241fc82f01dd 0x9fa374c7670dd2 0x15842ca48418b9a 0x72441e45618212) (w 0x10fc288883a8b2b 0x20ee08085310a66 0x8aa41ec37f0779 0xf02421c101020a)))) (q (q (q (w 0x9a2422c27504f2 0x20742d84847839a 0x1822424c24d0b63 0x17ee2fd884b8cd2) (w 0xcfa426c7e501d9 0x1f9c076484f855e 0x1e840e6871690a3 0x1612429c5550aa6)) (q (w 0x215e19688558bd2 0x21663b684710ed1 0x1ae22d9c7b50b65 0x41411247b58aaa) (w 0x161407a485b8202 0x1c1a2d0c5a10ace 0x10c036485d8822 0xaea42fc33f0672))) (q (q (w 0x10443b3486184ea 0x2196100822490c7 0x1c1c433c82f01e9 0x101406e804a90d3) (w 0x21942ca486b861e 0x1c122cac85b026e 0x10343b1485b8826 0x104439a48658822)) (q (w 0x21be09b81b490db 0x21c63ca83670ee9 0x21ce13a827b08b9 0x71c26d81890359) (w 0x10343be487586b2 0x21e6230844890ef 0x1dc243dc4130ec1 0x1c0c00b487d8822)))))) (q (q (q (q (q (w 0x210c00b46db8db6 0x1b9400b4843908a 0x16840d046e58e62 0x5a425e84a690ff) (w 0xddc1de44bd85d6 0x4fe080813e9103 0x136c26c82d10909 0x80c27881ec9107)) (q (w 0x4bc0e481b2910b 0x222606686ce910f 0x161e2c386110cf5 0x14ba33dc58901e9) (w 0x1372445c43b087e 0x18fa446c2cf05a6 0xc54262463f8ace 0x19cc314488f887a))) (q (q (w 0x93a448c6550c53 0x91a449c25902c6 0x192244ac10d0226 0x19cc32246498cb6) (w 0x225e31486648ce7 0x191244cc6730c71 0x19542924645902a 0x226e21e84c2902b)) (q (w 0x151432bc8390cad 0x19842ac489d8a42 0x424001858b113f 0x191e33486469143) (w 0xa451c1b709b5 0x21822acc55b0ab2 0x1964335455b8592 0x229640e861c8cb3)))) (q (q (q (w 0x13a2453c8390c75 0x16c410d48a989fe 0x16bc29245b18496 0x156c19e45af8432) (w 0x60c0b9455b8682 0x22b6334859c9157 0x97c13448af8b7e 0x43c459c1d11163)) (q (w 0x58c38b48b5821a 0x22e61ab8292916f 0x68a45dc1dd04a1 0x15ac2e348bd824a) (w 0x171e12c86ca8ad7 0x112a45fc2590a91 0x10e421648c1824a 0x1f4c332442d820e))) (q (q (w 0x23162b385b49187 0x13aa463c4610a49 0x213410b48c983ba 0x18ba465c233014e) (w 0x233e2e188cd8c82 0x23460c2818b0361 0x1882469c14f0361 0x229445d4621918a)) (q (w 0x77412648a58896 0x1254467824e9177 0x2356334862a918b 0x233e12788cf0925) (w 0xcfa46bc23f04d1 0x15ac12548d986ae 0x166e2cd819e91b7 0x18aa22cc11b08b1))))) (q (q (q (q (w 0x19842f9462b915a 0x177e33085de8be7 0x1072410c4031041 0x153c46348ad86b2) (w 0x2376255854a918f 0xa4a46fc1d5044d 0xf041de82a507a2 0xf5415283be91c3)) (q (w 0x107419883be91c7 0x23841498395072e 0x12ac26648e591c6 0x187e32d861e91cf) (w 0x23a609f8151044d 0xcf2475c2af0681 0x101414948ed807e 0x23c61cd829291df))) (q (q (w 0x1212479c2a50671 0x23d626b84db02ae 0x23de1e883d50525 0x67247cc2b10781) (w 0x136a2d9c2190b66 0xf7414948fb86b2 0xfac47b83ba91fb 0xe5c14943bb861e)) (q (w 0x14cc103851891ff 0x110c24949018a5a 0x167431784cb033a 0x15b42b185670c72) (w 0x93c2de85bf0b86 0x58c2a782590956 0x158e20188ee8887 0x8622b3c3c90a45)))) (q (q (q (w 0x120a2b6c4490c42 0x16f6296853102b2 0x153c267861b0891 0x37e1aa80de8c43) (w 0x1692317c3590671 0x23a411545a59062 0x1aa435080169063 0x1d5c20587728d43)) (q (w 0xc44f85cc91d3 0xcc01785cd84fe 0x314063809d0132 0x75c0ed88a0913f) (w 0x240e104851a83b7 0x233a482c35d0525 0x34c364490782c6 0x102438449098ec6))) (q (q (w 0xff42a5490b8e0e 0x10aa486c54f0956 0xb2c15b442b8872 0x24461be83bc921f) (w 0x1a1a489c2f10671 0x3c248ac6ff00ba 0x93a48bc4110152 0x114c216491984b2)) (q (w 0x247633485809237 0x1f362a887cd0a45 0x212c33a491f89fe 0x1732490c55107c6) (w 0x93a491c2d705ba 0x33448b8925903e 0x24a61eb83bc924f 0x24ae10b87e501e9))))))) (q (q (q (q (q (q (w 0x1242261c3190985 0x11c426e492d8956 0x182648e8608925f 0x247606c83e70f72) (w 0xd8e1b483630b99 0x23f22e6c45f09b9 0xd6c48248fd87b6 0xb6c06783e6920b)) (q (w 0x135c0c784c29263 0x12fc149493389ba 0xe1a49ac88d09b2 0x3c249bc5390a6a) (w 0xabc1e04939819a 0x234e46981b49277 0x24f619f802510bd 0x3ca023c04711d9))) (q (q (w 0x85a2c3c5510b0e 0x20bc07847e58fca 0x4cc23a8456905f 0x23b633a855088eb) (w 0x199e33386690ce9 0x24fe2a286758aa2 0x11122ebc5d704fd 0x13442964805900a)) (q (w 0x1806308860089a3 0x199e2a886670a95 0x1544128856b0cf9 0x1f1c3e084c89283) (w 0x16e62e585b89287 0x25162a882170cfa 0xef24a3c2590d81 0xce24a4c3b90056)))) (q (q (q (w 0x14824a5c33d004e 0x964126494d845a 0x25461ac894a929f 0xee24a9c5b90435) (w 0xee24aac9490572 0x252c15d49578786 0xf5c2de42bb8672 0x256e1eb841c92b3)) (q (w 0x4fa4aec3bd0e0d 0x257e11282270052 0x10724b0c0af01e1 0x16f24b1c319062a) (w 0x259614988fd0732 0x1112338c6710aa1 0x17f41d5496788c2 0x25ae048822692d3))) (q (q (w 0x11e422b81510a65 0x25be099845692db 0xada2e8c5d104fd 0x25c622a8457005a) (w 0x11724b9c2b308b9 0x23b23e5c4550f96 0x93c2dfc5bf0cd2 0x25de238852c92eb)) (q (w 0x25e637f82330d45 0x9424bdc2d50575 0x54c241497d81b2 0x260606c83e692ff) (w 0x11ba2eac5d504fd 0x526222844b0292 0x182a237c3d712a9 0x1f74389460b8c22))))) (q (q (q (q (w 0xf2435146118e1e 0xa341af49838c22 0x26161ac88f486bf 0x24622dfc5bf0499) (w 0xa6c194498782b6 0x262e15783b89313 0x15424c6c47109ad 0x263e1948817902e)) (q (w 0x3ca4c8c05f01e5 0x1a1242bc05f10ae 0x904298499380be 0x10b613d842c932b) (w 0x10aa48dc2751235 0x4140f6442b820e 0x4f6080813c83db 0x14621c1c2790705))) (q (q (w 0x41c2174519887e 0xade13a82b6885f 0x5ba1c3c279070d 0x40c0b8416f8206) (w 0x5ce081817282e3 0xe1217bc27705ed 0x9e41c4438584f2 0x50608081408713)) (q (w 0xae23fcc43b0ff1 0x10fc28b42b984ea 0x7ae08281ea8a2f 0x146a3fec43f0ff9) (w 0x9dc17d451b887e 0xbe613b82f885f7 0x1f8217ec27705f9 0x10ec24147e184ee)))) (q (q (q (w 0x121e21d84868907 0x1302262c43d0989 0x10ec24244c1887a 0x2036082880c890b) (w 0x22aa442c1051109 0x9d448748ab8206 0x240e1cf8902921f 0x1f1a49bc279126d)) (q (w 0x9bc17347c78aae 0xb9613782e485cf 0x1432171c26f05c5 0x3f40f0450d886e) (w 0x12de21a84b683c3 0xdb21b8c27106e1 0x9c41b7436d84e2 0x4b607c812c86df))) (q (q (w 0xa8a095c0f90255 0x9b415042a384da 0x109607f84248543 0x109a211c0ff0845) (w 0x10343dc442781fe 0x6ee2ab81ba8f73 0x16a23e8c5570fa1 0x9842ca45a981fa)) (q (w 0x165642288e084c3 0xeea470c26f1245 0x9c41b143bb84ee 0x215e209885686c7) (w 0x21a2472c84511c9 0x1574001486990ba 0xe2af80028abb 0xea010c56f0041)))))) (q (q (q (q (q (w 0x162c084403b8ae2 0x15be2c681088abf 0x4222b8c58f0211 0x164c084458b8b22) (w 0x7f62d681fc8213 0x9fa2c6c5cf04fd 0x19f42a8427f8ba6 0x154633c85508b1f)) (q (w 0xea2bdc6690af5 0x196c2bc403b8cd2 0x8632d80208af3 0x15d22b9c6410ae5) (w 0x172c2be45758b96 0x164633086128afb 0x16322b7c6630add 0x194c30a458d8cc6))) (q (q (w 0x16b632985f48b27 0x17422b8c6530ae1 0x18dc31945cb8ca6 0x162e31b858a8b9f) (w 0x176a13fc63704fd 0x183c2ae45d18c1e 0x174e30785d48abb 0x5a001c5c90005)) (q (w 0x41c00b41018202 0x40e0818016820f 0x5a082c105002d 0x1b7c00b410b8216) (w 0x175637780168b93 0x5a2edc6f9002d 0x1afc00b45f58dea 0x184e37e80168c1f)))) (q (q (q (w 0x5a30ac6f1002d 0x2408c40178d06 0x3e00781188013 0x462009c0130231) (w 0x9cc21241198dc2 0x108e1398422884b 0x1092213c273084d 0x10c421144258862)) (q (w 0x109e21884268847 0x10ba319c27b0855 0x54c3fc442f8872 0x190621f89028c6f) (w 0x1722083c27b020d 0x1cec08c45c984d6 0x175639f85d48233 0x17d22edc74b0bb5))) (q (q (w 0x1b1430745f58e8e 0x184e3a786128c1f 0x5a30ac7430c29 0x10444b040178d12) (w 0x196e206891c8ca7 0x4a18dc31b10d5 0x212c47646618416 0x19a614a83388cc7)) (q (w 0x132233cc2db1311 0x14d438884610956 0x1c4c4b287170cfb 0x1a2640e824c8d07) (w 0x1b0406982590b7d 0x1b1606989168d7f 0x1c1236fc6a30d82 0x1b861a183590cf2))))) (q (q (q (q (w 0x63c086848509b9 0x1bc647a86ef9136 0x1c243f685690dbd 0x253a37ac7071216) (w 0x12a44c246f981a6 0x1994486854b0e26 0x93440e87d311da 0xfdc36080d304b2)) (q (w 0x1f9c3dc46fd8e1a 0xd0c389867d0c86 0x1c5c37e841d115a 0x75438785350e22) (w 0x87c40646fd8146 0x23c37e8531043f 0x1bd41e883bd12aa 0x13ec384870d0526))) (q (q (w 0x1bd629a87030856 0x34c12c8849042d 0xef438386c10156 0x1bfc40686a3011e) (w 0xf6c2988241045a 0x75437a85530e2e 0x1c34149842b09f6 0x1bd629a87090e06)) (q (w 0x15442f486e11305 0x1c3c38487071216 0x1f2237ec41d0aa6 0x132431c873f881a) (w 0x22b438984610956 0x154c1a186fd12aa 0x143c1cf8717083a 0x1c3c37a84fd073a)))) (q (q (q (w 0x1c24381870d0526 0x1a0a37ac5350e22 0x15442f4863f0dc2 0xdd438385350e22) (w 0x1c3c381870d0526 0xff436046838686 0x179416d884b07c6 0x259445686e10e0a)) (q (w 0x107434185530e2e 0x14d438887090e1e 0x1c1c1ca839706c2 0xa4c37a83751216) (w 0x179629b87030e1a 0x1a0e00780090209 0xd0c1ad867d0e25 0x1b8648586be8cfb))) (q (q (w 0x13ec0ea840d0d7d 0x14d438487030856 0xb6c19d87048deb 0x3cc1f4805705aa) (w 0x34c360433b81b2 0x1fe61fb83e50dfb 0x1c1c1d482950675 0xec419d48498786)) (q (w 0x19f43fc841d1092 0x18fc2b486010c16 0x14d438885510fda 0x1bd420683610e2e) (w 0xcee38485e50e1e 0x107418c826709b5 0x16f433ec53106b6 0xf5c37046f58e1a)))))))) (q (q (q (q (q (q (q (w 0x10ac27d81d50dea 0x14d438485e50e06 0xb6c49046e18676 0x212637a85e48ff3) (w 0xeac05588310dfd 0x24404a87ed0c02 0x242c1c186a3000e 0x21241e183d70e0e)) (q (w 0xa3419d86e106c2 0xc6426d433b8bca 0x1be440f89168dc3 0x1c1c35186c101a6) (w 0x1c4c38b867d07ae 0x13ec0ea85550aa6 0x154c37a87168cfb 0x1c1237ac5e50676))) (q (q (w 0xff4054865b05b6 0x1c4c1ad86c110be 0x1a8c00388610aaa 0x1bd41eb87070706) (w 0xcec33e85530e2e 0x179414687030856 0xcee29a87110e12 0x52c215c2c30fa9)) (q (w 0x148428f839102f6 0x3a412784c90996 0x15ac31f87bf01ce 0x19bc336866b0afa) (w 0x34c23084ab0a92 0x24cc360871304b2 0x1c2c38683f70626 0x1c4417f86d90e02)))) (q (q (q (w 0x102c4c187068723 0xd6c1a8870512aa 0x7bc2428391083a 0x1c3c381851b021e) (w 0x13f429a85e5051a 0x102c38243918e2e 0x19b61ad83510c22 0xf0c384840d0c21)) (q (w 0x119c23487d48cfb 0x147c12b83f90deb 0x20e432a85470a8a 0x12a420688ed0f92) (w 0x7bc336867d11ea 0x1c5c1c883c30a36 0x1b64380870b0e1a 0x179417f828d0e1e))) (q (q (w 0xe4619d84fd0e12 0x102c38388170cf1 0xd0c1a8870512aa 0x1cfc332466d883a) (w 0xfdc36082590a92 0x1c3c381866d0e12 0x14d438887090bca 0x22fa336c33b09fa)) (q (w 0x1f2433286c107fa 0xe4433683d71216 0xe4619d84fd0e12 0x19b600380911061) (w 0xe4619d84ef0721 0x89a33cc6710999 0x154c38b467d8766 0x245c051895c8e7f))))) (q (q (q (q (w 0x153240bc54f1272 0x20e412783e7091a 0x1a8a424c81d1096 0x21242c08417102e) (w 0xfdc36080d304b2 0x205e2a784fd0e22 0xff412c88490b01 0x1a8c36080d9122e)) (q (w 0xd6c40b895b0e0e 0x1c4439f85550e26 0x153c27e85e50a6a 0x205e30480f28bcb) (w 0xcec1c884ef0bc9 0x1554389433b8e12 0xaea2f2c35b0723 0x14dc19d486b85d2))) (q (q (w 0x1a2634485808677 0x240e197885501e5 0x1a14360805f019e 0x247602182fa921b) (w 0x1c12490c33f0672 0x63c44d49239316 0x263a4a7c4d709ba 0x242a4aec3b9052a)) (q (w 0xf9a1bcc37906ea 0xfdc36080d30cc6 0x181c1f3466385b6 0x9641fe80d30a96) (w 0x1c4c25586c112c3 0x260e38282db12cb 0x1a8c1fe80a90cb5 0x262638389858d82)))) (q (q (q (w 0x25724c7c50f12ed 0x10741a1898906ea 0x25741e8898892bb 0x1c4438282db0cc6) (w 0x1c0c38682930a6a 0x199a331c5370e12 0x1c4412c87130956 0x13ec0ea85be8ccf)) (q (w 0xd64317894f089a 0xe7c1fb82d50cce 0x1b040698259072e 0xe5c4c58707130a) (w 0x245c40c854a92bb 0x1a8c12c83fd01a6 0xdd44c548198d82 0x12ac40c8707132f))) (q (q (w 0x1c444ae88ad0e26 0x1c4c255881892bb 0x14dc38485350e22 0x8b411289789333) (w 0x195427d8525089e 0x1c2435f87c903aa 0xd644a7845f0a6e 0xe7438387171332)) (q (w 0xf0c1e8839511fa 0xcec29a866312ba 0x1c24381870d0526 0xf4449146638a6e) (w 0x198c1bc890b0816 0xa4c19d85370e12 0x13221bcc7030e1a 0x264c19546638ce2)))))) (q (q (q (q (q (w 0xff449846718686 0x242e04883828d7f 0x1c12491c8a70a8d 0x257616a82db1046) (w 0x25e63f685690f71 0x3c00980090db5 0x117c08d845a8db7 0x26662c480f09327)) (q (w 0x249a4cdc05701e5 0x25743838819091a 0x1c1240cc6a304b2 0x183441187e71322) (w 0x20644c283e70e0e 0xc4c36080d30d0a 0xde419d83f7061e 0x260a40cc5350e22))) (q (q (w 0x1c441bc835b06a2 0x25741ef49838a6a 0xa3419d85350e22 0x20644c1841d06f2) (w 0x93413388de86f3 0x1c4c2b586ff09b6 0x12ac30680a3014e 0x25841f3865b0952)) (q (w 0x1b0406c83fd04b2 0x1c444c183790d46 0x11c449943798a6a 0x206433386c09033) (w 0x21a24b0c70d07ee 0x1a8c02b87070152 0xa544b0841d0786 0x2574382833d0672)))) (q (q (q (w 0x257638882d505b6 0x1c44386881912c9 0x25844ad898892c3 0x14d41bc898312ba) (w 0xf244b443798676 0x12ac33c495d8b06 0x25860a782248cf3 0xde61bc85370e11)) (q (w 0x1c224b2c3810781 0xad41e04969881a 0xde429b89689307 0x26161ed898e86f3) (w 0x15542a987130e2e 0xcec38687030526 0x206438b498986f2 0x1c342aa87130aa6))) (q (q (w 0x26242f2833b0a6a 0x13f4424499d86f2 0xff412c852f0b02 0x1b0413386df01b2) (w 0x11c41eb88010e0e 0x15542a987130e2e 0x267429b841d0e12 0xde42a789890bca)) (q (w 0xde629a87110676 0x16e02d829f0659 0xf9c1b5c36b11c1 0xf922f2c40b07ca) (w 0x17ec1d546078c0e 0xd9c1e480a907ca 0x90c12286da8bf7 0x18241f248e18e1a))))) (q (q (q (q (w 0x267635180cf122e 0x96406986070a91 0x26861198520933f 0x152437c84e107c9) (w 0x199440e884b1347 0x34c12c87c911da 0x1b041bc8715134b 0x26a625d84da934f)) (q (w 0x269a4d5c8e104ce 0xa4c201870907ee 0x1c2420687030e1a 0x1c0c38682930806) (w 0x26b60548998934f 0x1c3a4d7c0a3077d 0x2a44ae49b192e2 0x257635183670dbe))) (q (q (w 0x1fc24d9c0250201 0x13f427247f183aa 0x174c31a49b5883e 0x23342ff4635896e) (w 0xa6c21083a90922 0x24b24dbc36705b6 0x13fc21087c71122 0xa6c02f883e9123)) (q (w 0x19c442a8990907f 0x1bf44cc46718d0a 0x257438383bd0146 0xff430388be8dfb) (w 0x1b04303c0cf09fe 0x1c5438b86fd06c2 0x3344c846fd86f2 0x1f9c45fc6850d82)))) (q (q (q (w 0x251c2a3495d8b1e 0x1c4c25587c90cca 0x13fc4ae8705115a 0x1bf438485390e22) (w 0xde438a8717134e 0x251e1fe899e8dfb 0x12ce25a84b30fa9 0x1b044cfc0cd1359)) (q (w 0x1bf41e887070d46 0x1bf6381870d0526 0x108440249ad92d2 0x1c4c38784ab08c2) (w 0xa5442d88ad1316 0xd0c42e83730772 0xf4442e49b9883a 0x26b429c87111372))) (q (q (w 0xde438a87170dfa 0x269c381870d0526 0x1b041fe899c8dfb 0x26e61b083bc935b) (w 0x1b044d2c3fd1349 0x1c124ddc3790e2a 0x13f429849bd92ba 0x8841de49bf845a)) (q (w 0xff406989a29383 0x29c0ee89449347 0x8b412086a30dfe 0x248e49184c8928b) (w 0x14c412c845f09fa 0x12ac4a286c10a66 0x1c444de88ad0e26 0xd0c4dd87090a72))))))) (q (q (q (q (q (q (w 0x269c1bc8715083a 0x1c3414986fd07b6 0x90429949458e06 0x23422f80b51377) (w 0xcc421083f5100a 0xef44a4870f052a 0x12ac1b9898b0772 0xd0c29c871110ba)) (q (w 0xf6c4568713083a 0x1bf44a2885b12d2 0x1c0c3868293134e 0xf9237ec3790e2a) (w 0x19b24a2c0cf07fa 0xa541e0466d812a 0x26f601383c0934f 0x115a36dc70d0db5))) (q (q (w 0x15124e1c45f0236 0x2441c349c58956 0x11524e3c3bf0772 0xb4426c49c9885e) (w 0x6c00149cb89b6 0x17e41968329006e 0xea41d6808306e2 0x1394044836c8037)) (q (w 0x2cc4c1403789ce 0xc24181849086db 0xc2627f89c48607 0x17e622e82cd08ad) (w 0xa4a4c1c2b5077d 0x24c11349c5855a 0x273e169894e939b 0x19ea4e8c29b0751)))) (q (q (q (w 0xaac4e349d38152 0x11cc4a749d58512 0x28c4dc4473850e 0x7541b084e89373) (w 0x276621184e493af 0x4f24edc24104d1 0x277622b8455005a 0x8ac11481ff03d9)) (q (w 0x27861ca87e093bf 0xa4a4f1c47b0525 0x260a1e9c3d907a6 0xb2c4b849e58166) (w 0x80c28c49e788aa 0x27ae1cf890093d3 0x1eaa4f6c47112ee 0x24023d5c39b0626))) (q (q (w 0x27c614489ef88f6 0x1b6a4f9c4b909ad 0xdcc4e049f582aa 0x25c4299845713ba) (w 0x11c44f8896d1202 0xa2416889009383 0x178e00185e293ef 0x27e633b864909c9)) (q (w 0x14624fdc23d0a61 0xa3437e49fd8412 0xc3c4ad49ff8512 0x43c28c4a01861a) (w 0x271c3834a038906 0x1072502c2950536 0xd941b54a078686 0x2826015890e86d7))))) (q (q (q (q (w 0x27ca4e8c36713a1 0x14444fd49f3920a 0x25b64b689dc93f7 0xf02505c0a701e1) (w 0x12ec4fa4a0d8146 0x19a24fac4d709ba 0x9644d14a0f85aa 0x284625c82929347)) (q (w 0xaea509c2af08a9 0xf9250ac3390596 0x14542984a1781b2 0x73c47086db1433) (w 0xac43ef83be9437 0x28761cc82928fbf 0x287e23e8471027d 0x288614482a5138d))) (q (q (w 0x1522511c0b11275 0x16342ec4a2589fe 0x83e10785208bb3 0x1432513c0af01e9) (w 0x23c2286c5d30ca2 0x264c2924651861e 0x28ae16683389453 0x28b61c080b10779)) (q (w 0xce2517c31109ad 0xbac19c4a318762 0x22e61a988b89467 0xa4c1ab847b129d) (w 0x28de1ab88f2946b 0x14b4299851113e9 0x13ec047880c93eb 0x137251cc3bd0a62)))) (q (q (q (w 0x247419f4a3b82aa 0x86248ec2af1046 0xa944904a299452 0x1bba51fc287147b) (w 0x8040f546ef8622 0x28be517894e83d7 0xd02377c6ef11e9 0xb344a74a4185aa)) (q (w 0xa1c29b85351242 0xc3c47f4a4386ae 0x291622f894e91ff 0x291e1e0833707e9) (w 0x25ca159c2b30681 0xe541c349738276 0xefc048898a9493 0xb4c3e54a4b855e))) (q (q (w 0x3244cd4a4d88aa 0x4f60a7813c9337 0xee2527c3670755 0x21a2528c2a50702) (w 0x1c1c19c80a9052a 0x1c0c47e83d705d2 0x1c22529c3c30e1a 0x266a4d2c6c1134a)) (q (w 0xcf41d883f50b12 0x23dc20282e90672 0x257438289ff01be 0xce24cdc7030e1a) (w 0x15c5294a5587de 0x294e17486a3067a 0x27fc06f8a5791fa 0x1c0c386895d0e0a)))))) (q (q (q (q (q (w 0x27fc14383de94b3 0xce417889c894b7 0x296c37e82d30596 0x296438b84ff0c22) (w 0x257438289ff01be 0xf0c26f87030e1a 0x253a308c9a51336 0x1bf416982cb1226)) (q (w 0x1c0c38689ff01be 0xa1c52983de9393 0x37c4cd86111392 0x1c344ae870513fe) (w 0x199a308c9a50e06 0x10741fb86c10a72 0x1c0c38689ff01be 0x2694308895d0e0a))) (q (q (w 0x266e1538a548ccf 0x15c4e4c0a30cf5 0xa9419f83390776 0x257438289ff01be) (w 0x101437e87030e1a 0x137c38689f08777 0x13941d2851e94a7 0x187c32487bf088a)) (q (w 0x1c3c22f84210cee 0x14e438884731266 0x1c1c529871709fe 0x101437e86670776) (w 0x37c4d28611083a 0x1c344ae870513fe 0x14d449043bb8e06 0x37c203841d0596)))) (q (q (q (w 0x1c344ae870513fe 0x1c541bc82870e06 0x27d451a46118776 0xa1c386870308f6) (w 0x1c5429b86108ccf 0xa941dc43bb8776 0x25760ea82248c23 0x1b7a4d2c0d307c9)) (q (w 0x1c1c4e886030fce 0x1c5438783c307ae 0x1c5c23d84710676 0xeec2aa87130aa6) (w 0x129c40e89868dbf 0xb6c4c887110b02 0x1b04187890d019e 0x107450d8a050526))) (q (q (w 0x1c0c26d86850dbe 0x11f438287090e1a 0x11ec19d842d0e1e 0x1c4c2a9871708e2) (w 0x2672486c3bb0aaa 0xe5c237870706ce 0x258c1fb82930d82 0x1c5448686df083a)) (q (w 0x1c0c238847b0676 0x1c4c38287090e1a 0xeec2a987170aaa 0x10bc4db89b08dbf) (w 0x27cc38387150e22 0x23f41eb83db0a22 0x14cc29783c307ba 0x73c0e888e10db6))))) (q (q (q (q (w 0x1b7c26b84dd0952 0x1c14384870d0e06 0x154c38b85550e26 0x212c2f246db8776) (w 0x215c2c0829f0532 0x1b041fe80cf1322 0x1c3c2f2c6d90e16 0xd0c382870908e2)) (q (w 0x1c3438189050716 0x1c5434285530e2e 0x1b6c1ae835b1312 0x1b7e1dd85550e26) (w 0x12ec387842f12d9 0x90450d84d90bca 0x1c0c299824511c2 0xf6c1c585550e26))) (q (q (w 0x1c541dd85530e2e 0xd744c486850dbe 0x1b6c1a1890506b6 0x1c3438185550e26) (w 0x17961dd87050e12 0x24aa36dc29b10ad 0x205c35f46df814e 0x1c1c1b389ac902f)) (q (w 0xf741bc871507ae 0x1c241dd85530e2e 0x1eec253853a91c3 0x101c187894b067a) (w 0x3c2486c4db1436 0xa5405384450f7a 0x1c4449086ff0842 0xe7c29889ab0482)))) (q (q (q (w 0x1c544868963080e 0x11f4387833b085a 0x1c5c22f847108f6 0x33c35188ad0aa6) (w 0xd6447086c10e12 0xeec2f285550e26 0x137413385328677 0x23842a987170676)) (q (w 0x17942aa871306b2 0x11c422a433b8776 0xa5414d870f0bcb 0x1a1402f80a910d2) (w 0x1c1c29c86a3085e 0x1c5c1ee83d706f2 0x1c0c2aa85530e26 0xcec1dd87050786))) (q (q (w 0x1c343818a5690d3 0x23f2470c8690676 0x1c0c470890d86a2 0xeec39f88690e1a) (w 0x238629b890090d3 0x154c389871708f6 0x100c20282930aaa 0xeec3868703083a)) (q (w 0x15624b6c8690676 0xb64126884103be 0x207414c829f05be 0x160442b86710e1e) (w 0x96445f80cd1382 0x1c2c29c8711085e 0xd0c38286d90e02 0xde438a86850716))))))))) (q (q (q (q (q (q (q (q (w 0x1c4c48286c106ba 0x25b438687030aaa 0xa661dd88690676 0x1cfa16cc2450a65) (w 0x27ba14cc3bb0532 0xa4c2aa87130cce 0x1c0c20e8403080a 0xd641c846678e1a)) (q (w 0x21a414c873f0cce 0x14a14cc3bb0676 0xe7428c433b807a 0x152a1ddc52f0723) (w 0x244080466784b2 0x56c0d846718052 0x11ac23684b28d0b 0x1b06034833c88db))) (q (q (w 0x1b6606a80d70005 0x1c8c009800f0db9 0x940d4813c8e07 0x1c0e0048702827b) (w 0x6c2382c4a50361 0x71c0d844d389a6 0x1c3603483408e17 0x6d2387c3950705)) (q (w 0x23ba388c8d30282 0x22ac0da473f8736 0x5cc0d648698366 0x219e05488669157) (w 0x22fe1ed89f311f9 0x6b4477c49d09b5 0x242e1ca890a92db 0x1c0a4c3c30d05f5)))) (q (q (q (w 0x1f3c22447038e46 0x54c0a047cf8a4a 0x267618c88f49313 0x224a4d5c47108b5) (w 0x8b432c49ad81a6 0x33c20680f28cb3 0x26de08d81b49363 0x241a4e0c06d0679)) (q (w 0x230c46e490784b2 0x6824e8c2591126 0x273c37749ef8236 0x1eac01f83f4939f) (w 0x27d617983390682 0x16f24f5c9eb0a59 0x1322501c9011406 0xd5c19c48999132))) (q (q (w 0x27be41b89ee86af 0xefa502c4a90999 0x16ba50dc3b90ce2 0x115422e845f0236) (w 0x28d60ee82168b5f 0x294e08681c71105 0x124a52ac4d50361 0x233426584470332)) (q (w 0x295e2a7863f0fae 0x166a2d2c5a50341 0xefa2cdc8e702c6 0x296615888f91492) (w 0xcfa52dc08f0209 0x27841df4987930e 0xb2c15c49e1867e 0xdfc52ec3c1077a))))) (q (q (q (q (w 0x298617c83f494bf 0x6d2531c1370451 0x1c42532c1030202 0xcfc19e82af0092) (w 0x29a6457824e94cf 0xac447c8395077d 0x67c457824a94d7 0x18ae3158494915f)) (q (w 0x2292536c2af08b9 0x229609281630842 0x43c0a881ed044d 0x1392537c9df027e) (w 0xa945014a718842 0x29d6445878e94e7 0x29de29a842d094d 0x176613685d90541))) (q (q (w 0x10e421d8a130efd 0x23ac4f0893a94f3 0xec43f149e1855e 0x10c44504a7b872a) (w 0x178c1714a7d84e6 0xb4c16683be8bc7 0x2a06131853094ff 0x192410b89bf09d1)) (q (w 0x944ef49bf8aca 0x9c22e4a8394de 0x200c51e4a85804a 0x46c4ae4a3d850e) (w 0x15ac0ce824b12bb 0x195c2a34a87906e 0x236615488d88caf 0x92a544c47108ad)))) (q (q (q (w 0xd3a12ac1d704aa 0x2852545c58d0bde 0x22345084a8d931a 0x2a3e18782fa9423) (w 0x3a548c2cd10c1 0x12ac2a34a93832a 0x2a5e1658860952b 0x228254cc41b0a65)) (q (w 0x39a54dc04f00a2 0x139a068c0d10132 0x1743454a9d8842 0x216c14c4a9f80ce) (w 0x2a8e1eb88289543 0x133a552c29b0659 0x3343634aa78692 0x2aae06686d29553))) (q (q (w 0xcba495c0af1255 0x2ab63ae87930536 0x176a46dc8db0b1d 0x176e3c5800f0012) (w 0x2abe0e481c50011 0x2408181010359 0x26ca558c119001e 0x26ce0d881ad007e)) (q (w 0xe1a558c0131561 0x195c2904ab3872e 0x137418a889a8caf 0x17e415b4ab589b2) (w 0x2ade214845c856f 0x6b24a3c367128d 0x220a55cc15502a2 0x121255dc1150976)))))) (q (q (q (q (q (w 0x241426e4abd94fe 0x2b060188a9a957f 0x10962b086190849 0x2282194c2db0651) (w 0x5440d948a1805e 0x9140044ac382aa 0xddc1494ac58486 0x2b2618888f6958f)) (q (w 0x1e6a565c4ff0ebd 0x13fc34c4acd89fe 0x2b462108724959f 0xb5e16e82d706c5) (w 0x2b4e1438289080d 0x2b561de89490169 0x6ca56bc1390365 0x25fa56cc0230052))) (q (q (w 0x2b6e297853105a6 0xe74144897f0a65 0x10aa56ecadb0a32 0x5fc0a581f7060a) (w 0x132c2a385450992 0x1040b9442b8aaa 0x5440868ab90366 0x1184265415182aa)) (q (w 0x2ae61e0882882ab 0xa24140890508e5 0x2b86482841c95bf 0xf9a571c26709b9) (w 0x1ac52d4ae585b6 0x6cc112822900d2 0x2ba61cc80de95cf 0xe1c4e380070571)))) (q (q (q (w 0x1554255866295d7 0x2bb60b184928cc7 0x1f0e16982cb0f85 0x1c04882271311) (w 0xcc01887d495df 0x2184187892095e3 0x9041124af38576 0x10843ec855095eb)) (q (w 0x2bde0168a1a8fb3 0x220a57cc2d1090d 0x7b257dc1150326 0x13ce10184f3012a) (w 0x29561688a550905 0x8921afc28906bd 0x13cc1134afd8406 0x9044ca83bd09e7))) (q (q (w 0x2c06421881295ff 0xfd2581c6450a8d 0x2552582c40505de 0x2ac2583c3b9059a) (w 0x6b2584c4db0326 0x23c0f64b0b8082 0x299a586c229044a 0x2c2c0d94a6780d2)) (q (w 0x2c3e1ac8a9e9617 0x2ad4297839d1421 0x54c0d94a118a66 0x295419f4b1182ae) (w 0x11f455a4a559522 0xee416685329627 0x194418c8a8c962b 0x75427e820a951b))))) (q (q (q (q (w 0x9342a48097162f 0x15ec40e883901ce 0x9ec2174b1984b2 0x19c613c8670885f) (w 0x130a485c3b31215 0x10ec4bf44c3887a 0x194613b865092ff 0x260247fc27911fd)) (q (w 0x15544734981881a 0x1a0e009868291cf 0x2372512c5531449 0x102452748dd8aaa) (w 0x24c62058930949f 0x26424a2c40d1289 0x102c35f49918826 0x1fce20687f28d7f))) (q (q (w 0x289a4f8c28b13e1 0x3fc53e4a278822 0x2c561ec8b1494fb 0x1432204c4090bf5) (w 0x14533450d886e 0x27462aa89d08bf7 0x2b6a533c27914f5 0x43455d4a7b9116)) (q (w 0x2b6e0868b129577 0x247a3eec5570fb9 0x45449a491f8aa6 0x21ae143886a926b) (w 0x11b2259c4350965 0x444fa446d8866 0x1bd621986f493eb 0x20fa433c41110cd)))) (q (q (q (w 0x14039483f881e 0x464341407180e2 0xf661ec8a2080e7 0x294a184c5570611) (w 0x102c3fc4683822a 0x166e2aa859a8ff3 0x26f2529c8d314a9 0x4d44ef49bd8046)) (q (w 0x1400380da94ab 0x2c6e21084469627 0x2622256c4ad0fa9 0x5ca58ec02d08a2) (w 0x2c7e0d68b0b0312 0xce2590c23b04d1 0x23f44ca4b239522 0x2c9e5698ae0964b))) (q (q (w 0x2dc1134b299226 0x2cb6143889a9657 0x6ca597c29b0891 0x1c09f4b318236) (w 0x804599cb0d03da 0x10ec21e84d8966b 0x2ce615c83be966f 0x220a59dc4f71509)) (q (w 0x8a259ec137025e 0x127458f4b3f8046 0x2cb42424b41835a 0x2d0e09b8a7a965b) (w 0x1144d94b458452 0x2d1e251842e9367 0x121e22b85f9090d 0x14ba2fcc42f08a9))))))) (q (q (q (q (q (q (w 0x78c1124b4988e2 0x14bc10182269697 0x2d3e12c8a24969b 0x2d463ca84610f45) (w 0x2abc007801314c9 0x29960e281c90232 0x2abc00780130ba9 0x184a557c1c9038a)) (q (w 0x1e3c004800f0026 0xade15b845c96a7 0x18ca502c63f1409 0x13fc3b74b558a6a) (w 0x144e28984fa96af 0x2d25acc4fd09f5 0xfbc4564b5b811a 0x235a5afc33916bb))) (q (q (w 0xfac1dc48d783a2 0x2d8e0a98b0c96c3 0x33c204c3fd0811 0x2d9e1a684b296cb) (w 0x2da63c784ff0f15 0x4c30984ff0bb5 0x2dae5b48009001e 0x2db620e83bd15e5)) (q (w 0x240078013020d 0x4dc24344398872 0x2dc6009810096df 0x14625b9c119001e) (w 0x13fc3cf4b758732 0x1b5c1fe877c96ef 0x2dee1cf8a0296f3 0x28ae24182d11455)))) (q (q (q (w 0x285650a82750671 0x1ac1594b7d8836 0x2dfe016833e8567 0x239a5c0c37d1291) (w 0xed405b48a7914e 0x211416588f09707 0x2cfa478c3bd0782 0xf5c05b4b3f804a)) (q (w 0x2e1e25f84da970b 0x89a596cb2d1569 0x12419e4b898162 0x19d451240498082) (w 0xeec4dd46758aa6 0x6e14d801a9717 0xe4629783910a65 0x1a8223cc24508f2))) (q (q (w 0xce419f87df0086 0x2e361df83b90122 0xa4a581cb0309cd 0x266e20184051336) (w 0xce25c7c4110d59 0x2e321f5c3b907d6 0xa4c5c782a511ee 0x101435486b30806)) (q (w 0x2e3e20686ae971b 0x1aaa5c6c419171a 0x2e365c68b918826 0x1acc00780130d41) (w 0x18525c9c6b30012 0x1e0c009800f0012 0x4c0048102972b 0x1d64092871c972f))))) (q (q (q (q (w 0x1ede3db81a09733 0x1fcc5cdc0cd0d95 0x18ac3fa4b9d81e6 0x11c44ee462b82c6) (w 0x58c06686d093bb 0x2e7e40e824b049a 0x2e6a462c1631189 0xb6c32d4b9b81b2)) (q (w 0x2e8e05382169743 0x2e9605780a70d59 0x1c9a2b6c1250ad9 0x2c57b4ba782c6) (w 0x5cc0d84af7800a 0xcb25d4c005004a 0x2a438f432d8826 0x1fca5d5cba50d4a))) (q (q (w 0x179a5d6c19f0fde 0x242ea45e78aca 0x2ebe3bf800f0026 0x1a522edc0130bb5) (w 0x2ece0b18bb180ba 0x2eb25dac1d512bd 0x1fca5d6c16300ba 0x104c4814bb780ba)) (q (w 0x2ee62aa85509207 0x21fa5ddc0cd1415 0x10ec2964bbd80ce 0xf45494bbf887e) (w 0x4943c8403d8082 0x1060d087f50e4e 0xef2549c4ab15d9 0xd2433c4bc1811e)))) (q (q (q (w 0x1ecc2bb4bc38aaa 0x1ece02e80f28aef 0x14e44324bc581b2 0x61e0c38172978f) (w 0x21a25e4c8cd0925 0xbcc3384bcb80d6 0x2f3e179833c979b 0x1b2206bc0d70ab1)) (q (w 0x2f245dc4bd1819a 0x225c2a34bc98956 0x1bd422348978926 0x20a4178886497a7) (w 0x152c24683e685e3 0x2f565d587b8891b 0x3cc12780570d09 0x2f5e5d589988d0b))) (q (q (w 0x6b25ecc35110d5 0x15ac3424bdb8236 0x15545eb46858fce 0x2f5e06c81cd0eda) (w 0x25ea497c359125d 0x26044978a4306b2 0x1b2435f83fd0ea2 0x154c2aa87710eda)) (q (w 0x2f5c342860d0b1e 0x1d8c06c876b0e6a 0x1b22342c5350a6e 0x2194342897b84b2) (w 0x15a45ea46858a6e 0x1d8c06c824d0b8a 0x290e38f81dd12f6 0x16c25eac05701d9)))))) (q (q (q (q (q (w 0x6c40d9815b0236 0x13f429787708b63 0x151c22f822d0466 0x159433284cb146a) (w 0x170c2e087d30c7e 0x1ab45d58bd1049a 0x7343b685550956 0x2f5e38f81dd036e)) (q (w 0x15a45d58bd50b61 0x1b24066824d0b8a 0x1c7c3b781dd17ae 0x290c29c897b0ed6) (w 0x3da2d8c6850ede 0x1daa07bc24f103e 0x18fc5dc46858a6a 0x144412185309487))) (q (q (w 0x2f5e29b886497ab 0x2f7610081ff108d 0x24c64c886091261 0x10725efc0251311) (w 0x15c0d84be181be 0x2f9623d8abe97c7 0x22ea2c4c5891321 0xe7449a4be7903a)) (q (w 0x203c5a48a110a66 0x1cd43b3876d10b2 0x261455f49358ed2 0x1cd43b3876d10b2) (w 0x27b420e48598ed2 0x223418c829297d3 0x3ac10d4beb89b6 0x35406b4bed8346)))) (q (q (q (w 0x1a160b1868481af 0x48c08e80d70abd 0x92c12a8bed04ae 0x15ac2dc88371282) (w 0x22fc29942558b1e 0x20745eb88ec97db 0x1db25f7c7710aa6 0x2fc625484ab11f6)) (q (w 0x93a5f9c05d0d19 0x1a144bd8bd117de 0x21625f7c5b10e0e 0x67c0d181b7024a) (w 0x29a242cc19f037a 0x174364885904b2 0x21665e8871f0d1a 0x584091811d03b5))) (q (q (w 0x1a1442c4bf582ba 0x1a162d8870717de 0x151c29c8bf10ed5 0x92c0db87d30cca) (w 0x25ec2a981dd115e 0x954414886517e6 0x1d94399855316ae 0x9563b781dd0dce)) (q (w 0x24d41168bab1469 0x67c0d181b7024a 0x170c2e088270aca 0x2f441288bf30e3e) (w 0x22ba2e0c71f03ba 0x1a3412c805d037a 0x9543b885c10d92 0x95638f876f03ba))))) (q (q (q (q (w 0x160440e897b0499 0x1dbc0ee8bd101e6 0x2f1c383871f17e6 0x1a1412a81630ed6) (w 0x236a12ac5b10e0e 0x140c27345b182c6 0x170630b81090846 0x1072342c39b17d5)) (q (w 0xd6426e47078786 0x137425f89e28e3f 0x28c3dc485989b6 0x2c2c56c8a5a915f) (w 0x236e09b8a63044a 0x2b7249ac4211791 0x9324f1ca7b0406 0x2c2c4554bc78fe2))) (q (q (w 0x5660ac896e9157 0x81610082050449 0xa4a4b7c0670fe5 0x4bc586447f88fe) (w 0x58c53487f497d7 0x284650884d894d3 0x90423881cd12bd 0x2fc627f86d497df)) (q (w 0x1fbe07a87ef0345 0x2fde14d87d90f39 0x2fe61368271075d 0x194a56bc06b15ad) (w 0x2302329c0af0fca 0x62c40748c18536 0x15c513418b8326 0x2fee02e8680944f)))) (q (q (q (w 0x19ea5fec3671289 0x3c5cb4bff80be 0x49441a4b978232 0x176e3c585da906b) (w 0x1e5a600c1010449 0x1de25fbc7a317ee 0x8a2601c6d3019e 0x1f9c4d849ef93de)) (q (w 0x4943db8448980b 0x163c05189ee8f6f 0x34c36349ef8cf6 0x4cc5864c078ea6) (w 0x10dc219851e8267 0x302e23885329813 0x1152606c5691361 0x3002607c27b04ea))) (q (q (w 0x22dc3ce4c01820a 0x9b41378902916f 0x25764ae81a09823 0xf9215bc11b056d) (w 0x17521b5c3e706d6 0x1d72609c011002a 0x183a60ac75b0956 0x183e00780090026)) (q (w 0x3c00480130be9 0x1e143a287d4982f 0x19bc2a44c198de6 0x3076288852e9837) (w 0x13624bec16312f9 0x2fdc3b04c1f8326 0x3016602860c97ef 0x224a5e2cbc50d29)))))))) (q (q (q (q (q (q (q (w 0x308e36b8c21819a 0x1e62612c7f50eb5 0x301435f4c2782c6 0x43c08981d2980b) (w 0x1d740de868a83a7 0x30ae06689909853 0x2e725f3cbe70b01 0xdba616c7ed0ad2)) (q (w 0x3343404c2f8be6 0x30b2618caab037a 0x33436d4c33953e 0x2f165e287768db7) (w 0x4c00780090dd5 0x305e3c38c16986b 0x93261ac7731869 0x2aa448b49099212))) (q (q (w 0x2a449c4c378d56 0x245c02e867e9873 0x1a3261ec0f31877 0x2ec0734c3f8f66) (w 0x31061028b0c8177 0x310e3b88b570a91 0x1ca622ca9f0cf5 0xa6c4334c4794ea)) (q (w 0x312e1ce83bc9893 0x8a41e0802d14b9 0x27d40838a4c989b 0x24ec157898b0162) (w 0x64413449f586da 0x313e16a865a8323 0x13bc27c867d1329 0x14bc22784fa8cfb)))) (q (q (q (w 0xee4293845498a3 0xed422889ba98a7 0x2bd462884ed18a6 0x1172628c67d044e) (w 0xf02629c223076a 0x14bc629822908a2 0x314427b84f1132a 0x307c134467d8cfa)) (q (w 0xedc22e4c1f839e 0xc4426d4c518442 0xefa629c91d1046 0x13d43e54c55949a) (w 0xabc53c8a3d18af 0x28f629a84411276 0x3c402e80d90d1d 0x13c453d4c5981ea))) (q (q (w 0x2c4059810698b7 0x308e611879c98bb 0x317e1208b4d1715 0x1d7a630c91f0f3d) (w 0x29e462a4c63923e 0x1f1c3674c55855e 0x2f344114c6597e2 0x1f2c57c898b13aa)) (q (w 0xabc53c8a13149a 0x1e824eac4870882 0x1e5c3ce88b7126a 0x110462a49358f46) (w 0x2a0c5bf8a6e979b 0xb45374a8393be 0x2dfe1df866d13be 0x43c0994c55877a))))) (q (q (q (q (w 0x318e63187608267 0x1e82633c43b08a9 0x8fc0994c6198c2 0x262c1cc89c68267) (w 0xabc1df4c69855e 0x1cc004883098d7 0x4640048b7098db 0x1f2440a4b71801e)) (q (w 0x2052637c45f102b 0x53c1344c7188c2 0x1f8a639c22512be 0xabc4758c7584ee) (w 0x30b602b8c2c98ef 0x29b233ec2410cf9 0xdf44fa4c79927a 0x1740de8a6893eb))) (q (q (w 0xac1da890e98f7 0x31f6278852e921f 0x161a63acc750681 0x31fe066858780ba) (w 0x276a640c4711375 0x276a641c1d30412 0x3216086815704be 0x321e4458add1619)) (q (w 0x4fa644c5390d5d 0x2ccc4af4c8b805a 0x1a5c25581549667 0x2ddc54e4c8d8d2a) (w 0x2b32647c79f0f32 0x13fc54a4acd8956 0x32463c987950f22 0x324e49c87b90d95)))) (q (q (q (w 0x3ac05188df04a1 0x237e5ce8c9302c6 0x27ba64ac8dd0d6d 0x202c0cf4c9780ba) (w 0x183e366860e9017 0x3002459c10d1165 0x1de264cc27705e6 0x206c37c4c9b91ba)) (q (w 0x2e544d686cc9037 0x17d264ec00f186a 0x327e2ea861318e2 0x1b5c3d189a30ef9) (w 0x23865df88e09943 0x2aba56fc28b15bd 0x103c5524aaf8efe 0xca62058328954b))) (q (q (w 0x27ca435c28310d5 0x8f45a649f3851e 0x11e60878478969b 0x2fba5dec4131779) (w 0x155c0aa4bef88fa 0x2f661418bd882ab 0x27da441cb371105 0x10d431a49f78516)) (q (w 0x24ae208892a8c6b 0x2fd25f2c28917c9 0x154c32b4bf581fa 0x76e07e81da8caf) (w 0x2e2a42cc11510b1 0x222c56e4b8b8482 0x278e44589e295bb 0x28422c4c4130b11)))))) (q (q (q (q (q (w 0xa0c4f94a11966e 0x2b962058ae493e7 0x2bba167c2cf13ed 0xa045f249f7812a) (w 0x19e62aa867895df 0xdaa342cb370d09 0x103c00d436b8816 0x1e8464787928037)) (q (w 0x1db45bb85668817 0x2e5a207c6b90f42 0x8fc5b145678312 0x151a5f2cabd021e) (w 0x20e41ff851f08da 0x23b433a82350f7e 0x13fc12c891f0cee 0x142411b8b66991f))) (q (q (w 0x149426584cf0a16 0x1744e94b678a3e 0x151a4e9c6810d3a 0x386255830901c2) (w 0x1f9c61e80cd13a5 0x102435a49d38b1e 0x102644487750d9e 0x30fa4a3c9470d5d)) (q (w 0x1b243f68569019a 0x30fe29c8ca0987b 0x249a3e2c7c5122d 0xfdc5034ca384b2) (w 0x2c946418c86994b 0x274e4e98c3c994f 0x11c461ec8bf1901 0x32ae12c8a689953)))) (q (q (q (w 0x58c61381bd0d29 0x2ee441387f4995b 0x1a72657c79f0f36 0x251e27f83c9128e) (w 0x19d2658c9a30ef1 0xfd2659c25907fa 0x1b1436a4cb58086 0x26c265bc6bb0ede)) (q (w 0x1a643bd86d500ba 0x32ee25581549973 0x6ec3ff84310849 0x166a212c4ab1526) (w 0x10c42d44cbd8692 0x93c54987ff010a 0x21625585b102c6 0x16c63b583c90d6d))) (q (q (w 0x97a3ffc1c90531 0x9a4549c10d021e 0x1ffe11f89d30ffe 0x1f060aa87c10f8d) (w 0x1da42558421112d 0x2d5c3b7876d0ed6 0x99c4e48a62912f 0x128c43781ad00ae)) (q (w 0x1db41e486b8997f 0x205448f8b509983 0x1da41e486b4902b 0x13fc65b877a9987) (w 0xf2427f86ba996f 0x11842908cc596ae 0x331e20788151986 0x3242664c0cd122d))))) (q (q (q (q (w 0x2b343ee4ccb84b2 0x2b366328ccb02aa 0x2b342d88cbb1985 0x1ae45558916959b) (w 0x15a45668ccd8eda 0x1fb431c86550cca 0x19546634acd8f92 0x6dc134822d0f92)) (q (w 0x267c36b4cc7959a 0x331c667c7710d7a 0x32de29c8cb6998f 0x33463ee87ed0ad2) (w 0x1e543b485390811 0x14e4658440999a2 0x160440e884b1072 0x1ae455586d3122e))) (q (q (w 0x1026204879f0eda 0x245e34e8b4f0d75 0xf2436482591885 0xd0c20e83f7122e) (w 0x1f2431c8665099e 0x330c66083c308c2 0x1f1420744098812 0x103e3b686b91556)) (q (w 0x19542b48cb70a41 0x330c23087c90fda 0x9a4116840f102a 0x331c6678409036e) (w 0x10bc5b78298881f 0x2cfc04780b68f8b 0x6b41338a63044a 0x4dc5b784a310de)))) (q (q (q (w 0x274c20787c50532 0x10ac290440f8ffe 0x1f1609b8c408857 0x15bc2dd8c390471) (w 0x2d5c56781f9037e 0x1f746048c650296 0x15a43e48655102a 0x187c23087a90fda)) (q (w 0xe9c4b341bf8cee 0x1a7435d89390842 0x2d5c54a42398792 0x19940df85b10472) (w 0x15a433b861f0f92 0x30e436942398fda 0x8e41d3c76d0d72 0x1fb433285691922))) (q (q (w 0x333c1298acd0f92 0x1e5464786b48473 0x31940df86ed0e7a 0x251a0dfc7c90caa) (w 0x16ee1e486bb0a72 0x8d41e583cd0965 0x1ab42a385210382 0x1ea43d38b570d1a)) (q (w 0x6fc66184610b76 0x19dc32a86650c3e 0x14e43bc41bf8f92 0x1ae43698b650383) (w 0x10240df879f0eda 0x6fe1298239199e 0x8e609b887311b5 0x98c13281bf0532))))))) (q (q (q (q (q (q (w 0x6fe4e9820d081e 0x220a204cbf70ee1 0x10bc542440f965a 0x6240b4806f0d06) (w 0x6b40d98b0b10ea 0x18bc1f78ae08967 0x18dc1408289111a 0x2cdc1ac84dd0de2)) (q (w 0x1ffe63784dc8b77 0x1d243b7801b0f29 0x318c2fe85e90dee 0xe2c33b8551123e) (w 0x2cdc3ff8343120a 0x1ffe12c869c8037 0x151a1e4c97b0792 0x1f2433283c9198a))) (q (q (w 0x1bc00884090036 0x6c429d83e10b76 0x12a40c484bf0976 0x46c59e8135026e) (w 0x2c841168ab10966 0x73459b88d7108e 0x6e0df89d30532 0x18bc1ac8a9109b9)) (q (w 0x2c2c24f8b3f00de 0x2c9a204c1ad0366 0x244c1408289111a 0xd6426e8637090a) (w 0x34595449f966e 0x127c24e81b100de 0x103c5ee8409026a 0x22d4441819304be)))) (q (q (q (w 0x73400d82630f8a 0x6e4e981bf0532 0x183a0dfc81518c1 0x10263748b93133e) (w 0x14dc3f685691925 0x10240f282270146 0xa640e281c904ce 0x2372204c9d30036)) (q (w 0xf2424fc663194a 0x1b3a1e4c5b10786 0x12ce3b486b51872 0x1dc435e8c390dad) (w 0x1ba61a685d28b63 0x1b445b380750cc5 0x2a461c867b0d02 0x15a43e486550c72))) (q (q (w 0x1d407947c58fda 0x1a345e8866316ce 0x195431c87c50ed6 0x1f163f685690f92) (w 0x198c079807502a9 0x1a7435b80cd0956 0x1f2431c87c50cfe 0x1ea43d387ed0ad2)) (q (w 0xf2433b861f08c2 0x12cc1d385b108c2 0x1f243f686650ad2 0x8aa1d3c01b0a6a) (w 0x8fc5b784f71392 0x6cc439805711b6 0xa6420483a7026e 0x103a1d3c01b13a6))))) (q (q (q (q (w 0x73442388b515f6 0x62461681b08793 0x8ec11f8ab11106 0x10260e68b370792) (w 0x2ad420781531155 0xa6429b84088967 0x6c1d3853513a6 0x2b6459d822a8813)) (q (w 0x16c60e681370366 0x5cc2d8887500dd 0x4dc0d68b0b0366 0x274c2048299039a) (w 0x6e00d83a70a6a 0xe9e29a83c90531 0x1a6a204cbb113dd 0x325c34947c5992e))) (q (q (w 0x235c64b8c8c91af 0x1f163e486390f8a 0x245e0db82670532 0x6f45678a950d29) (w 0x25ee4e48226928f 0x102c34b81d500ba 0x1f2433287c5128e 0x1a6a4a3c8ed0c8e)) (q (w 0x94c4a387a1037a 0x17623e2c7c504d2 0x112a00fc447003e 0xd0c14a88e70c36) (w 0x2c0a30dc33d0682 0x305a4a3c4ff0842 0x6dc5578b951976 0x2eba4cfc1c50392)))) (q (q (q (w 0x305c5b5852108c2 0x26be14a89ae93a7 0x1f1648b87c50531 0x245e586814f1665) (w 0x72460b8a43133d 0x332c367499f838a 0x2a5649c86d09487 0x1f9c52181550956)) (q (w 0x1f2433286390b1e 0x191c20580a3159b 0xd0c5e74afb91da 0x55455384cf182a) (w 0x18e45218c8d08c2 0x41429d87c90cca 0x277c42281350352 0x7540f1840b15f6))) (q (q (w 0x191c4cf81b70036 0x17741504b0391da 0x16436c84470582 0x1a5c21087d917fe) (w 0x1e7c3a287990f26 0x266433d86770c3e 0x2bec08d80fd159a 0x2c0c11382250146)) (q (w 0x6c0db87c50746 0x17841f082e280b3 0x59423285710a76 0x132c248834b02be) (w 0x7bc5e48639119a 0x2ee425586791786 0x2d4c34d84210f92 0x1e343d087970f3a)))))) (q (q (q (q (q (w 0x71402c87a30df6 0x1663e281b70392 0x88c04a89a70891 0x80458681ed0236) (w 0xafc28485d88543 0x198c2a38305064a 0x2a5400e84ab11ba 0x111c224867b0862)) (q (w 0x89c11280a30236 0x1f9c1d184610542 0x187c3e486650b1e 0x2f4a00ec2530cee) (w 0x27e4112838f0236 0x12c421081d503b2 0x102c33a8547095e 0x1bcc3a28b770f32))) (q (q (w 0x187c648801d0f3e 0x23b433b86650c8e 0x1f5200ec2530f92 0x46c223846508c6) (w 0x1414181815f1882 0x151c2a584930a0e 0x108433287d7119a 0x1e743e48bb90956)) (q (w 0x1d343c687a10f2e 0x94c00e87a30df6 0x7602c801b04d2 0x9645f8405984ce) (w 0x199427f879b093e 0x195429081bf0786 0x7411684610f92 0x1f243328a428583)))) (q (q (q (w 0x12bc200893e864b 0xf2c0ec86f50da6 0x1e6435c840b0a42 0x1e7c379874516ee) (w 0x274c0ba83250582 0x23b40df86550c8e 0x8fc11d822d0f92 0x141c3ea41bf803a)) (q (w 0x199c2a383030726 0x119423186d704b2 0x12ac3c6874d0df6 0x1f2433281750842) (w 0x111a160cbb9119a 0x124c0ad82c117b6 0x12ac21087d7119a 0x1e7449a8b531772))) (q (q (w 0x6fc3d187a10f2e 0x7411d823f00b2 0x9a41298084803b 0x5540dd81b70372) (w 0x2f1202cc4df0956 0x1f9c10680590a6e 0x199431c858f0ad6 0x16647688d50f92)) (q (w 0x169c2e9834d0385 0x31c40a585710212 0x97c0ba849f0786 0xe4c2308663060a) (w 0x151c285843711ba 0x1fca042c4ab04a6 0x242c24f407580ea 0x2140f2822709f6))))) (q (q (q (q (w 0x94c2a384fd0a6e 0x12ac0aa81b704d2 0x3345e3408588c2 0x163c2b587e71272) (w 0x89c457877682ab 0x6e64cf81e50a6e 0x9a412981550da1 0x16414c80850372)) (q (w 0x199430f87a70f52 0x1f2433b87e70c72 0x7431984610b1e 0x109412b8a8680b3) (w 0x22bc3ba408582c6 0x2abc0f28537044e 0x137c0db80850532 0x1b3a042c7e70dda))) (q (q (w 0x237429b877507fa 0x1994042826904a6 0x163c3e4863f119a 0x7402c87911772) (w 0xff429b877480b3 0x58c54340858cce 0x6e65e3893882ab 0x1de20ddc6cf1112)) (q (w 0x79429b8227115e 0x96436941bf933e 0x6dc0df829902aa 0x5562c787e70f32) (w 0x1f9c3698aab0371 0x9a4129858f0ad6 0x16600e805902aa 0x55628483ff0a89)))) (q (q (q (w 0x1a020dcc34b0dd1 0x127c12c86cb00ea 0x132c29b83c30cc6 0x31c431f87e70cca) (w 0x12ac5dc858f0f92 0x118402c822d003a 0x9641fe80ba80eb 0x1ddc36880d91926)) (q (w 0x31c43f3857d0a6e 0x7403a86b70b1e 0x1b3a02cc059045a 0x12ac3e48665010a) (w 0x16600e80590f22 0xff4069848d12e9 0x1e6412c85370ef2 0x23b442587c90cca))) (q (q (w 0x16600e80590da6 0x1b5c333853716f1 0x1e7425587c90cca 0x7600e80590f42) (w 0x97a02cc1d3122d 0x2a4c4af4075821a 0x16602c82690542 0x21634c89a30d1d)) (q (w 0xff40698b190bb5 0x148205dc84b1346 0x13fc49c8b67017e 0x21405d877b0d5e) (w 0x2164258bb90c7e 0x1b2c29080bf0f71 0x2ee6328bf10d3a 0x9940e281c90109)))))))))) (q (q (q (q (q (w 0x28c6494085836e 0x21413482a1044e 0x1ea402c85390176 0x2ee43eb84610f4e) (w 0x19542c7856b0fce 0x21647687c90cca 0x21436782590375 0x6c2c787e70ad6)) (q (w 0x264434b4085803a 0xff40e040bf9556 0x1b4c12c86d30cea 0x7404281bb8f3e) (w 0x32e2042c01d0a6a 0x1a4a0dfc4ff0a72 0x148423088890f66 0x19542c787e7037e))) (q (q (w 0x181c3ba41bf8f92 0xa5443c87950d9e 0x8841de83bf06c2 0x5a40d685390236) (w 0x19544e981bf0532 0x20543e487d70786 0x8b400e801b1772 0x214133823f0476)) (q (w 0x6c2042c01d0376 0x14d404241bb82d2 0x43c5f54085803a 0x13416a804a837f) (w 0x15ac61f801c809b 0x212c3e486650b1e 0x7429a808511da 0x2f340a989d4803b)))) (q (q (q (w 0x1a02042ca1314da 0x1a6434a8acf01c2 0x1fa461889ee81c3 0x10bc0428a9f0b1e) (w 0x106c4e483be82a7 0x1284475833900ae 0x14e461982af010a 0xa6400e801b02a6)) (q (w 0x1f405e86b682a7 0x32bc1a48bc3123e 0x3cc6188aa901c2 0x1f243f385750cca) (w 0x32f205eca9f0b1e 0x2f462240e1837a 0x15205ec42f010a 0x23ac19c803d062e))) (q (q (w 0x128424c8439032a 0xabc53c80850946 0x2f429c8c330882 0x8ec11f826704c6) (w 0x6c14c8153045a 0x32fc217403d803a 0x4cc01e813716de 0x161c34b403d803a)) (q (w 0x1fca05ec2991556 0x34c5868b190b02 0x15c130826707fa 0x14e443781ad0ef2) (w 0x4dc5b7842f0946 0xf43c386d3017a 0x93201ec01d0266 0x262a05ec259019a))))) (q (w 0x217c20d835518ae 0xabc53c8a3d0166 0x14dc61985370882 0x6c00e803d0532) (w 0x2a7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948624),(13,1117010367614025822),(14,9150666050926625685598),(15,487301631484064890391735115939970007236679),(16,127242025229758921382625287),(27,916177787583101432530488442964),(29,126033247002113479417102347),(30,74962330121203208728551518),(32,91282533493058971835424782),(35,114363102093451),(36,114363102224523),(38,6272586617478516924429),(44,59487861748779809041227048955016970343),(45,100949106390483070995275783),(56,13825851535),(57,1026919683100868776),(58,12685050025),(66,74962330121229603585056975),(93,62479517170270190696329018393471287324),(94,21072592925),(95,157246269816911),(104,85837127803408787347546131),(107,1751936541212762118),(110,1786011),(111,1026937277300465858),(112,4169446089252350861326),(123,3468258124926527127566),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,873793445264703622),(140,107214464712872),(149,10847144907794660253702),(150,10847144912192706764806),(153,133056410607785),(158,100067437764751),(159,1035923583082487942),(160,1035927981128999046),(164,7302553858654636807934968194465862),(168,128655277023401),(169,74962256077516787327901790),(170,14020102023299264585757),(172,1040455771153162409),(179,792729753295634571),(183,95669055742090),(184,128654538801323),(185,128654404575370),(195,128654337220746),(197,1121528813870096557),(200,101166882332813),(220,122407908650548009959440401),(221,1058442681200779406),(223,1089972277175771305),(233,131953543487662),(237,247607957162471252242194317318),(240,11289920813158069854226),(245,103916064104594),(246,133052988022930),(254,124523639335178673135697940),(258,103916131229862),(263,930969599633468175430514532391),(271,101716839293074),(284,1040432681274704047),(298,14362787926),(319,14794739153262386675778),(332,11677712430),(337,12027736546106405347334),(345,1040445326933483655),(347,8523413693231168274471),(348,1035941177416278150),(349,69521130771167260737863874),(359,136905439715529),(363,2028466291749516073564784185065478),(364,136904768684201),(369,12175256455500821782538),(370,12175328513094859710474),(371,12175328519691929477130),(376,129206979223647),(379,981897982156300426),(380,1053955576194228362),(381,1053962173263995018),(382,1053962173398212746),(388,14020070494803673833564),(397,995408229000396939),(404,12322906976431257542726),(406,1504246261309030414),(413,11543896205),(427,1085481323207401670),(431,131955691233486),(433,2028466291749516060052333485178886),(437,57491443542417847953778846112267059206),(438,1040449725516931207),(439,12470512451469814947858),(440,12470512453668838203410),(444,133604085973038),(449,981902380739747986),(450,1089988771796639890),(451,1089990970819895442),(452,1089990970954113170),(456,1121529363692978356),(467,74962367019220798056153134),(477,9187568547375093317812),(484,9150670556728430887087),(489,9187505488733838868674),(492,9187568539678377894089),(501,66801232180508277658476742),(516,579411555725345091605250834479),(519,74962293200719305290121384),(529,194620672491619),(531,194621209395299),(533,284384107951089109192711361750684151359496743438270498),(534,16242229475),(535,16242262243),(540,124806650757288),(545,279806791444627780997826715674),(556,1044962122311188519),(566,299615645683329272013247643682),(567,75264118741673954950840514),(569,1085496168560591049),(570,1085494518957400233),(572,136905439895721),(575,72846377841457033391915177),(577,1080992019110232232),(578,1117020816129196200),(579,9150666051479267508390),(582,63145347830451359732031829871780257818),(598,153825742750172195952898288667683769876514),(601,74962293200719305290145964),(603,13429734148749316948012),(606,8670987641972487217325),(608,131957302050988),(609,130307833176236),(610,131957301805228),(616,9187577559523492823249),(617,8892398111550401233038),(633,1103497919532032150),(646,297140974714950986839901093940),(649,8966135550450710519986),(651,136355885498548),(652,134706416484532),(653,136355885252788),(680,28455207006),(684,14351864145614343323654),(685,8486466158039661658246),(686,14942159955973048975366),(687,14315123789751604543522),(688,15089887040847405711394),(689,1026942225773822146),(690,3449143),(691,1067478468093370536),(692,3514655),(693,3547451),(694,31435871654542306642878486),(695,14499591230488700059682),(697,3481873),(699,2351385),(700,3449113),(701,3416349),(703,3023135),(708,70374045990929),(709,14794739135668052885538),(710,14499591248083033849922),(711,28992077918),(712,3187043),(713,3252579),(714,8412683686994054316182),(717,4169446089802174029838),(720,166582320021518),(722,316946806048744545341571121166),(724,282280554095039643588122443794),(726,3252563),(727,4685796227187843842207020426387478),(728,8966203114338913738887),(729,16926990832651539952484374),(731,1292596318665228310),(732,3547447),(733,5030634339535196754563264350126247),(734,75264635363109006095352008),(735,576512433376870426),(736,549957784193497929607120731413282958934050),(739,14630469693),(740,80273610948675),(741,14647165200672710262850),(742,132505111232617),(743,3285357),(744,3318087),(745,14942313105852063088706),(746,1035908187906162790),(747,15052993570294320398402),(749,1089970077414260850),(751,3187019),(753,1825610005947136739023415943446534),(754,1121528813870399686),(755,2744631),(756,3481935),(757,3514703),(761,3187027),(762,1080944184179867760),(764,1089999768255258822),(765,7933036814229268979851),(766,3449175),(768,3514711),(772,2842911),(773,3514715),(775,98967590600732),(776,972895731106570441),(777,1116972981198831736),(778,1053922586415644778),(781,4198958958652803113809925877661734),(783,3449191),(784,279805884750263087619675389990),(788,3383659),(789,3984978645766543630350),(791,132505044336838),(793,15705358563),(794,277331515939597768003812868140),(795,136355079839911),(799,3481969),(800,136355885326525),(802,3121523),(803,3416435),(804,3449203),(808,1026942225639629000),(809,391843957598208026),(811,4464634542775094181944),(812,14057252220474607173720),(813,50583642390550),(816,4949472500775224442290482588057747),(817,508965588745044048),(819,1711438234393477149),(820,114363102478407),(822,1035943925054292115),(824,116009685147786),(825,3383667),(827,28186771550),(829,70375052591118),(830,1121529913381937335),(833,9150670557827942441133),(834,8892326058356624605360),(836,157783945527322),(848,80273610948632),(863,1558304301049831453),(864,936862535503962251),(866,1288079527045734425),(877,3800421136337515814929),(878,819735405792378934),(879,3468240117676453863438),(880,1085489020191482032),(882,927821796849270862),(885,981864992377716826),(887,614091105900292577526392905928),(888,614091105900292577526392914120),(890,2454431560583041301546289728946210),(892,172629432877085),(894,918844286824349742),(897,819754099772031030),(898,1058457524674879630),(899,14765654105),(901,1085463729074946190),(902,932356186829086859),(903,981904030141407378),(904,8486322025257252274310),(911,132506722099376),(927,8412710713540291920066),(978,1094495120471548102),(981,1026942225639678146),(982,113813011112078),(983,1360113478899417105),(984,3383655),(986,16107184152),(987,31435871654541756417302542),(988,19193880598),(989,95668988403846),(990,2941215),(991,3449209),(992,36574286196933771584536624),(993,1094503917571219657),(995,13872496542763753201752),(996,27717009502),(997,74962256293719262832951494),(998,4722911482202540408888),(999,316949223900487379383126261798),(1000,36574286196931022469922886),(1001,3383611),(1003,3481959),(1005,1697913690944749606),(1006,4464634545523806421080),(1007,972895730972352647),(1008,1026940026280878283),(1009,68916778559838786648817806),(1010,1292563883072307222),(1011,3547423),(1013,1661854653933240358),(1014,28723642462),(1015,3468199578132176617486),(1016,101167351095319),(1017,19193880590),(1018,1360145914559586318),(1019,932354531118465040),(1020,4722848418613416312911),(1021,936862535705477259),(1022,136355885252793),(1023,499736),(1024,132506722082992),(1025,118211527385238),(1026,316946806196426614562297086022),(1027,36574175489444981240283174),(1028,36574175489444981777039408),(1029,3468204084480851525646),(1030,101717040849042),(1031,1121528814205984944),(1032,1044962122311065775),(1033,963850593868234838),(1035,32342234072448186565476366),(1036,75264524655623515829674192),(1037,190771374735389),(1038,3416379),(1039,2580767),(1040,8412710713539755106498),(1041,1040449725382910154),(1042,1085494516071653546),(1043,3481903),(1044,14362984543),(1045,1292563883072208918),(1046,2810143),(1047,3468384250458057949206),(1048,8486326530506415587462),(1049,20335034462),(1050,38689426680315922522431502),(1051,3547439),(1052,3416445),(1053,9187573042176412975271),(1054,986407080079573139),(1055,31133086873890274165309457),(1056,14315123807345938333762),(1057,7932924192900087103622),(1058,14430003350),(1059,132503769120943),(1060,1032477055560802594234395230234),(1061,3416411),(1062,170975803129870),(1063,1040449725382910094),(1064,238046012424206),(1065,136351321169966),(1066,2744607),(1067,360331405596770321),(1068,75264524556531677361733805),(1069,113261375381550),(1070,117659421892654),(1071,936862535235518598),(1072,1035945575462789254),(1073,15369683039),(1074,14631485535),(1075,396364600662237198),(1076,1053938531213361290),(1077,8486488679886492393677),(1078,14362894431),(1079,1040432130981970062),(1080,8929260079443331440723),(1081,15503745190),(1082,1085481321395232934),(1083,136354072559711),(1084,13208413754460270542886),(1085,136353267253343),(1086,136353804124255),(1087,3468204084480583057422),(1088,972895731307430035),(1089,9150670557827942449320),(1090,16443138194),(1091,100617059377294),(1092,15435874331),(1093,16711983288),(1094,132505715417264),(1095,131957301846188),(1096,36574249303445074409619530),(1097,1414189110020775962),(1098,136351858475181),(1099,40214015230224041072210711570341658666),(1100,13688060625574446301264),(1101,130307833036972),(1102,38690090862210908685041720),(1103,3122240455364105195389349438561857214248787978),(1104,136123913954134861145157962233594213646345),(1105,132506990542897),(1106,34760565381061610834354202),(1107,1715933587616432176),(1108,1666398390298755122),(1109,1053939081573400742),(1110,132505916866767),(1112,101167150792876),(1113,132503500652713),(1114,16174743721),(1115,1117021362126258219),(1116,8892357580805304344770),(1117,1414193508939915290),(1118,11142297321521912561678),(1119,75264524660127665212825794),(1120,108202661326189092844003375),(1121,3121467),(1122,3984978645767348936730),(1123,113643491664804369251631160),(1124,1666395090623021111),(1125,4464359791306752598030),(1126,3481963),(1127,3984978658961488429082),(1128,103915594293390),(1129,96218677321870),(1130,3416427),(1131,569508035411062047207034585135),(1132,1085481323139809415),(1133,8523269561548874842287),(1135,777512790910930437703937540143),(1136,1121523865262686420),(1137,118211393167510),(1138,8412683685344585539734),(1139,1657386792460615728),(1140,125908712800351),(1141,1040449725315760270),(1142,27918336094),(1143,1085496716772638891),(1144,8412710711340798935190),(1145,968388282987135177),(1146,74962293209726508034818248),(1147,1026940026482163906),(1148,968389382498336903),(1149,132506990534832),(1150,1121521666105114818),(1151,1026942225236975816),(1152,9187568547375831777492),(1153,355825057190330382),(1154,1085492868750647490),(1155,3984978658960615907354),(1156,11585537180661881208882),(1157,119861331779735),(1158,9187505488733436240066),(1159,119310837670039),(1160,1094495120471548054),(1161,1058466322915647686),(1162,100067235512335),(1164,172626144370714),(1165,133056142303399),(1166,70730683825120790760251596),(1167,544998783139381304),(1168,8634058125577939419334),(1169,38689906381259372707315772),(1170,157783945461786),(1171,391846155748876313),(1172,136903627784342),(1173,391843957598208014),(1174,1630365194696540234),(1175,1121528813870244016),(1176,32342160285471891727269905),(1177,8892384613399460028624),(1179,129206845071506),(1180,157236471242774),(1181,1040449725517127830),(1182,936862535235518631),(1183,576524531226361948),(1184,576512432705716250),(1185,2596448045819939095722619451408464),(1186,190221619183645),(1187,316949224306338277450448338994),(1188,118761685926023),(1189,114363102478471),(1190,13872784779737511657576),(1191,1085496168627699916),(1192,132505044336775),(1193,1950088878576943126),(1194,69521204589670402503540930),(1195,118211594469465),(1196,75264635363109006095343816),(1197,136903963369680),(1198,91280688606910400382230542),(1199,8486331036855090659496),(1200,828762948696940713),(1201,15906570445),(1202,1094492920239800467),(1203,13208413754460270772294),(1204,119858445148206),(1205,950360688727310483),(1206,8892389103801457828006),(1207,157236270325807),(1208,70126220951341723301773506),(1209,1040455772629557383),(1211,1121530463808970968),(1212,70375053156374),(1213,6789226075722049372174),(1214,1414189112973738031),(1215,1080992019110232231),(1216,190221686366282),(1217,1040450275608019079),(1218,1121529914053157077),(1219,70730204160228680669446282),(1220,1049465169229701254),(1221,1040450275608510671),(1222,1121528814205984976),(1223,9187573055923462799573),(1224,157235464585233),(1225,127006881423399),(1226,136905573990583),(1227,8966158070098450620623),(1228,70375052623894),(1229,69823878793458374527279298),(1230,614091105752709613889171071176),(1232,113643749955257345633607705),(1233,940939013525417476617075908637),(1234,12765570287955625000989),(1236,1085496716772638893),(1237,1121528813870170278),(1238,1414189112973713437),(1239,118761684787223),(1240,157236269916174),(1241,7158129430351393734795),(1242,1666466567536140370),(1243,96218677100583),(1244,118761684885527),(1245,136904768684215),(1246,118211594018951),(1247,1042420776680072601014530097174),(1248,7674777890848391643270),(1249,127008760471591),(1250,68916704772860842610278535),(1251,8929206035155875692742),(1253,132506990485680),(1254,828762947153215635),(1255,5030634339535196795101158823264459),(1256,4169446096399176540186),(1259,1666447872617250931),(1260,111838699131638170830815314),(1261,136901815623856),(1262,75264524642109965081100456),(1263,1089971726278901906),(1264,8523422700980246069390),(1265,75264561576132708304052391),(1266,1040450275608289415),(1267,70126220951343373106135234),(1268,134706416484531),(1269,9187568547375831818456),(1270,75264561580636860640370904),(1271,55617339787116352303915022),(1272,1121529364297220297),(1273,1085496718383546573),(1274,5030639293108779559533449582338231),(1275,8597218682273772396691),(1276,4722888963654916227154),(1277,1121529912375042229),(1278,134706416484541),(1279,117109666349102),(1280,136903627743435),(1281,616567288431679170618536394952),(1282,15680799886141133815856),(1283,14765719633),(1284,977398780709626007),(1285,1288081174165667865),(1286,118211594469399),(1287,114363101438023),(1288,75264524646595972656660652),(1289,1044962122311327951),(1290,8486479672687237652682),(1291,1558297154291458130),(1292,1121515068766748853),(1293,7969961822627082592394),(1294,9039931532844889342146),(1295,9187564044322335940742),(1296,8929206035155875651785),(1297,8523364151436311453843),(1298,1711434386572542012),(1299,157239760052279),(1300,62480003920856322745138433435445420054),(1301,8855486620551492485288),(1302,1094493471136735379),(1303,1085496168627699915),(1304,8006855317922267128010),(1305,1058460275534569670),(1306,1396179110161997846),(1307,1085485721589465289),(1308,616567893005251421379734683830),(1309,1085495067505270953),(1311,8634058129426297249993),(1312,113812742193227),(1313,940907578724466818134221725798),(1314,1085496167017054313),(1315,544759813907237043329574289551),(1316,1089990971155439762),(1317,1040450275608486035),(1318,74962256293719262833090758),(1319,12618090910408166268950),(1320,8966090515553747280019),(1321,576949579437753854169768378502),(1322,8929048386624566739079),(1323,8620303888645783627377463232553007),(1324,73148055835488931839885447),(1325,873796744135131270),(1326,8486470663288824971398),(1327,69521315270132641979064454),(1328,579422437386256546727319519370),(1329,1040432681274695830),(1330,1026919682966675598),(1331,8412692696942356586638),(1332,3947873474142919671822),(1333,968391031765778567),(1334,1040455773166624934),(1335,73148498413213370851410054),(1336,13651113095330943262802),(1337,41377130306210330752672156457958498503),(1338,15369437304),(1339,1062978720112394410),(1340,125908511481958),(1341,9187577558973266985127),(1342,29922832695026112912244742),(1343,128107534688406),(1344,136905573990589),(1345,599232499923529774631753007250),(1346,127008760782983),(1348,1121528813870399654),(1349,277328795044833386145847509058),(1350,338961285071564354922259188350926911504578),(1351,1053963823470960778),(1352,1049465171377447046),(1353,1548457),(1355,1035947225669755014),(1356,136904768626872),(1357,16616688715103144019930474951534026758),(1358,13651113095330943262770),(1359,13824811023),(1360,13825851438),(1361,136903761969247),(1362,12322888959833724805134),(1363,111225898279992691517685777),(1364,13825064987),(1365,16107044891),(1366,6774919088359350094984720541106190),(1368,8412526042313250930856),(1369,1089992620489990290),(1370,1085496168627437740),(1371,1094503917571063974),(1372,945869184734249055),(1373,9150670557278186635437),(1374,9150634525731381903510),(1375,8892375604000108069040),(1376,136123913954110099019494177768791812939782),(1377,101716571005070),(1378,1121521663957368967),(1379,68916704768357243050016915),(1380,8744783630964809621698),(1381,1089984367642452046),(1384,8486321992267675230262),(1385,14832845001),(1386,972895731106365586),(1387,1040445325188653191),(1388,96768768532615),(1389,1121528814071316649),(1390,75264561576132708304060583),(1391,132506856513737),(1392,8892357585203820658882),(1393,132506722107577),(1394,12765628834750780792858),(1395,62569069330520607659778214),(1396,9039931532845224943810),(1397,4908912642396202648349303235002568),(1398,1630362445917470767),(1399,1121528813668868272),(1400,16617053857904990317674203731435069449),(1401,38884584378153020884084269259488247942),(1402,136901480038566),(1403,118761685573767),(1404,1117024664621293736),(1406,1103483076057931942),(1407,1121515068900958358),(1408,6752183951195412414550),(1410,986403780873633931),(1411,70428415467721786926940354),(1412,596756015381968140324941717672),(1413,96768768655499),(1414,1089972277175812262),(1415,132505177284623),(1416,128104850071694),(1417,1269895),(1418,1121514518809747640),(1419,6936804533561962962995),(1420,1032498819066746077869668278298),(1421,13208386729564038815782),(1422,128106460790951),(1423,1067481766359851174),(1424,103366375415984),(1425,70428415458710739180142726),(1426,9187577552374452469943),(1428,40047760303843396544525760412719300802),(1429,7896035226496384778374),(1431,13208337187767973437478),(1432,96768768458791),(1433,73148498417721920294600872),(1434,599232499222449917039696265384),(1435,16175112368),(1436,69521204589668203077222534),(1438,614091105974070521880817033383),(1439,101167351849095),(1440,130303940485286),(1441,75264635363083714307678375),(1442,75264635363083714307678358),(1443,16242204843),(1444,1121530463808970936),(1445,828762948898177171),(1446,1121523862846480534),(1447,1711434386572541981),(1448,9150675058121249792105),(1449,1116991675178483832),(1450,16309338339),(1451,1089988765688963158),(1452,1094498968359288949),(1453,100065961238662),(1454,1085487921216741579),(1455,8892317050607614156998),(1456,8154447287659701821638),(1457,8929273571555952459945),(1460,136355684065397),(1462,318542515164977365302380361366157202210950),(1463,74962256293718160435437736),(1464,1026919682631073959),(1465,8412526040113757872262),(1466,134706416476340),(1467,1090003059340124272),(1468,136354072559709),(1469,5050926655077383331691285249196232),(1470,1035947225669820618),(1471,599232500218713724001891762326),(1472,1094495120471548039),(1473,977390530680995974),(1474,1121515614361501830),(1475,1085481873164337325),(1476,968375087236792467),(1477,1121529363692970164),(1478,14831837208),(1479,14630510616),(1480,13825204248),(1481,98967590600728),(1482,1053941280395296874),(1483,1026919682631098536),(1484,8486430115490425069607),(1485,1785883),(1486,157244793274382),(1487,1878129691500888111),(1488,481935743771074582),(1489,1396146674501828633),(1490,14361747479),(1491,1053942371987087403),(1492,8633868956249298886791),(1493,14362787863),(1494,481935191129317393),(1496,128649974374415),(1497,128646014918671),(1498,8486331036854822174771),(1499,157236270063633),(1501,1288081174165692441),(1502,355810761995763734),(1503,16711983320),(1504,972895731106341011),(1506,10552591572328549957679),(1509,8634008567837344481415),(1512,14362001435),(1514,136905506881717),(1515,16309207135),(1516,1035948325181448397),(1518,132503299317935),(1519,1049465169229701263),(1520,8412706208291061620930),(1521,96768768688143),(1522,74962330089703855699189910),(1523,1292596319000911898),(1524,75264561580636860640329936),(1526,75264524660127665212637368),(1527,9187564044322940010673),(1529,117653515919375),(1530,30225580708309479234822183),(1532,1540282755446235158),(1533,3154345999),(1534,1558308699096408093),(1535,576512434651709457),(1536,7158165463545855164550),(1537,131956025983003),(1538,481935193209544718),(1539,119860592492571),(1541,1121528813870317752),(1542,235851351302158),(1543,15571148995),(1544,43435205804046),(1545,126456924520550),(1546,1080992567254687822),(1547,1080962878159519856),(1548,594245071879327059109264850984),(1549,1945625415553613884),(1550,1121529913448792245),(1551,132506721910957),(1552,172630506594333),(1553,1414266638140637231),(1554,91282533384915406173888526),(1555,1080992560945946667),(1556,1080977165501472815),(1557,157235464609809),(1559,14352080346988189212690),(1560,131944684052507),(1562,981883686357368922),(1563,157243987910734),(1565,1288077325338099727),(1566,616566986015765835073474543799),(1567,7708172398804647759059446865526878),(1568,1089975026022015142),(1570,927811898291118102),(1571,6789212565475876470904),(1572,3800425643785433849870),(1573,1103500120501665942),(1574,69521167673662056447795350),(1575,111606604980246),(1576,69823804979456082334638231),(1577,596757829619378413292138127536),(1578,73148498561854700757827734),(1580,1288149346504007702),(1581,75264598469620855723155623),(1582,1022435325195247754),(1583,1121529363692970134),(1587,127008962789574),(1588,74055635715979087561023695),(1589,1040450275608486038),(1590,569521333595312034896233693334),(1592,38690090848697360352739384),(1593,8486349051803691532462),(1594,8412692695292820635790),(1595,69823878775441777262977166),(1596,69823804979454434543714478),(1597,4169446078806990471185),(1598,1121529913448792243),(1599,576512432504283153),(1600,1121528813870317751),(1601,9187582062569740214446),(1602,1121524412602286249),(1603,75264561576132708304085172),(1604,15771320344),(1605,1035937327380496551),(1609,157244793274390),(1610,14020579400460645400600),(1612,66196326490279354777616518),(1613,114856808282388700995469372),(1614,777497074875257427082936934447),(1615,41210936217133817416515543696430268472),(1616,7708172398804647759050101016690782),(1617,47831574618137),(1619,41377130306210330752618101715678716078),(1620,75264524660127115456823479),(1621,3947819430396427452430),(1622,1080992556718088235),(1625,544998783139405853),(1626,8117553796209653702795),(1628,1288162548965589039),(1636,157236001480729),(1638,157246270652528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2208913,get4 s2208913 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2208913 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c27b81c9090d 0x70609b8873044a 0x2c2c27b8c5d0455 0x70411f826716de) (w 0x6c01e8153026e 0x32cc61a403d803a 0x236a0a9c60f0bb6 0x31720e1c23f0392)) (q (w 0x70411582671616 0x20e461f41c189ee 0x22dc2c0881d1096 0x6f402e880b01e6) (w 0x1e8436b869b019a 0x1d8212bc03d0e2e 0x3841a182d51046 0x6f402e859b0c56))) (q (q (w 0x14d43ce869b0956 0x7400d871704ae 0x328212bc03d0f42 0x160440e884b1072) (w 0x21bc3be80570fe6 0x121c2178b470a72 0xf43a781c3026e 0x121c0e0801d04ae)) (q (w 0x1d3c12b81370386 0x7600d801d007a 0x28c11389d71899 0x23b43238a9f0cf6) (w 0x7445b184dc807b 0x13fc01e41c1821e 0x70e57b822a807b 0x13fc27384210811)))) (q (q (q (w 0x1b5212bc8ed0c8e 0x6dc46b8257017a 0x2ccc0ea820104d2 0x163c2b588b512be) (w 0x2c3c26e42578532 0x28c62a426181ea 0x14841e1845f04c2 0x1f2432a84ff123e)) (q (w 0x98614c87ed0ad2 0xa8636a8c210f35 0x95c116826704c2 0x95e14c858f0ad6) (w 0x2ccc1ac81e31505 0x32e445a895f007a 0x1fb42b48c590146 0xf612b85390532))) (q (q (w 0x8fc1338abb02a5 0x95c29c803d0476 0x1a6a01ec01b003a 0xf438b86d718fe) (w 0x2c3c4278a9e807b 0x114460f415380ae 0x8041b0825f0782 0x6dc0ea826909d2)) (q (w 0x191c4f782270452 0x95e33d80a311da 0xef4130c373157d 0x148459b83c308be) (w 0x95c11682670f9a 0x13fc33d80a3108a 0xa843e4865502a6 0x95e2c7856b0a76))))) (q (q (q (q (w 0x15a412b85391739 0x31e212bc1530fda 0x2d3a150c2af06b2 0x95c00d42c187fa) (w 0x95e14c801d007a 0x212c41c8c3f1845 0x3340798581103a 0x95c38b86d702a6)) (q (w 0xf600e803d0036 0x100c2028adf0525 0x8fc45942578a72 0x2c3c5714303821e) (w 0x28c55e8b9d11be 0x15a42b58bc518b2 0xc0c00d87ed0b1e 0x207c5db4317803a))) (q (q (w 0x14d429b8316864b 0x1a0218bc03d0532 0x2e7402e80eb1126 0x15a42b58bc518b2) (w 0x4b2075c7ed0b1e 0x15bc2d485970002 0x10d4576400181fa 0x7cc0a180010862)) (q (w 0x25f412781a302fe 0x16aa000c1630fea 0x7ec0f084b70b9e 0x152c2a4815d0616) (w 0x93c07480e701a2 0x1adc12c80bd07fa 0x50e000812d8da2 0x50c3bb88930d95)))) (q (q (q (w 0x235441c88271736 0x16042c2857b103a 0x131c1068153173a 0x14d414c844109be) (w 0x235441380008287 0x3642c08585103a 0xc5c29b81428003 0xf600e801b007a)) (q (w 0x21145f2826114b9 0x12fc09a82210b76 0x14ec25983c9163e 0x7341818883166e) (w 0x8ec02b897a8287 0x127455881b117ba 0xc0c44181431576 0x7401e81cd166e))) (q (q (w 0x8fc0df41538036 0xdd462584fa82ff 0x2af426e88030526 0x2c7c110821d108a) (w 0x12cc11f8683097e 0x54c29a83a70c66 0x73459b81970036 0x1ba0a9c01d007a)) (q (w 0x6fe5a38a6d150a 0x40c03783811445 0x6cc58581bf0b62 0x54c09b81ad10e6) (w 0x6c00e803d039a 0x764b0895e8037 0x1b3a01ec11b10d1 0x4bc58541539272)))))) (q (q (q (q (q (w 0x7860f48b88837f 0x223a0f9c0b11079 0x6c453b833d031e 0x7ee0b682f500d2) (w 0x876115809513bd 0x2ce2130cb4b0025 0x29741c38289072a 0xcf426984a68617)) (q (w 0x5b60b682f500d2 0x23d20dfc1cb037d 0xce4143828f0622 0x2544b541cb9242) (w 0x277c0118868812b 0x1c00285370a72 0xd2e1eb89e4862f 0xc5a1a6c539085d))) (q (q (w 0x14dc4ef4317826a 0xe9e208876a8727 0x329a200c2e911f9 0x2542204c8630482) (w 0x2f6447e840916ba 0x20a418b88630016 0x14e421789730a6e 0x280a204c8290a6e)) (q (w 0xab4149840515c2 0x2e041df8bbf06e6 0x2cc1eb834b077a 0x2194156c00b0812) (w 0x103420987528697 0xf5c1df82b10813 0xab6156834b0166 0x25441ac88d90ddd)))) (q (q (q (w 0x1b2412c88968697 0x10440b185390a9e 0xab443e88630696 0x20a429c83a710ba) (w 0x14dc21789730a6e 0xe4a1a5c8290a72 0x1c1a580250046 0x12ac3e0434b862e)) (q (w 0x102e174894a8727 0x10842558a570cb9 0x1e1c5b484610f8e 0x1e3c3bf87830f16) (w 0xf0c2a788f70dfa 0x10941a8840a884b 0x238c29b82ad0016 0xd2c05982b1077e))) (q (q (w 0x102c09a8bca8817 0x104c3ab440b800a 0xefc1b989c4884b 0x10c600588f71292) (w 0xe4a21ac4130eb1 0x1d6c3ae8acb1852 0x25221c9c3c30826 0x21ec059839316fe)) (q (w 0x295442d8435055a 0xd2c05980070816 0x104c3ae43938a6e 0x23e41f889508817) (w 0x1b1a21bc34b0166 0x104c3ad8aa91126 0x2a7c0d0859d103a 0x4c455e8801036e))))) (q (q (q (q (w 0x14dc00389df0236 0x10940598431055a 0xe4c21b885b0696 0x10bc22e4131862e) (w 0x4ec1b682b506fa 0x252a098c34b0262 0x4c21a5c00b01be 0xe4e43281318a72)) (q (w 0x25241df83751389 0x110a218c00b11ee 0x1b2c34781bd1736 0x10de20687790eee) (w 0x10dc221c40d0ee9 0x10c414383790262 0x299a21bc3930166 0x23e41df843700d6))) (q (q (w 0xe1c1c980b30562 0x1024535800711f2 0x10de1c980b30262 0x10dc24cc40d0ee5) (w 0x1c52c44378262 0x10de29a8436893f 0x10dc24fc49f0811 0x10de1c980b30262)) (q (w 0x102425bc2b10395 0xab4059843106b6 0xab621b83930262 0xa3c47482fb12a1) (w 0xab424f4431800a 0xe4c05981310862 0x4c424f8535086e 0x1172156c3930166)))) (q (q (q (w 0xad41e8838709ea 0xab409d836d13ca 0x4c600381310726 0x29da156c4130dc9) (w 0x103437542b5898a 0x2bd4569897e86db 0x10343bc43939376 0x1a3c5cd8c7a8863)) (q (w 0x10de20687770e12 0xed424fc0df0671 0x10c19f44d387a2 0xdd41db849e8a0b) (w 0x10342e38436893f 0x44282849e886f 0x441ba80df076e 0xed43fd88f6893f))) (q (q (w 0x1a421b45078022 0x6d421b450b8812 0x101c1cf84fb0446 0x141c20e850b0636) (w 0x126424f85350092 0x102409880b106da 0x29940b3800e8a0f 0x142e0f2851282cf)) (q (w 0x126421b888702cd 0x144e287895882cf 0xee419a850b02cd 0x141c1a880df11ee) (w 0x126429a8633093e 0x10241b680110862 0x14dc43281310162 0x127e21b843082cf))))))) (q (q (q (q (q (q (w 0xd4406f83750b29 0xf5c1e887fc8a0f 0xe0451681e109f6 0xbb436041e183d2) (w 0xdd427c82931062 0x1a424f450b908a 0x142c2ca82ed067a 0x14d431981e106da)) (q (w 0x211409884990a0e 0x14dc432816711c6 0x204a0b3c5370812 0x10443b4449f8822) (w 0x152e208876c8a17 0x1efc31c86650855 0x24b41e5862d0c52 0x12ac230854f1122))) (q (q (w 0xf0c50343cb8842 0x5456385948857 0xd844ab456f91c6 0x259c538851f052a) (w 0x19ac3d886730f7e 0x1184210854f0cca 0x15d6206877a8ae3 0x15f621884431122)) (q (w 0x1a3a2c3c40d0eed 0x15c41844597881a 0x1e0c5b4878f0b37 0x15122d3c7870f16) (w 0x153c5b4878f0ae2 0x1d7a2d4c4ab0f16 0x104c3ad45ab8826 0x16ee1b08a708b63)))) (q (q (q (w 0x280c2e7c37312a9 0x166e27f859a8bb3 0x153c2a2864514e1 0x148411680588bbb) (w 0x19ac02cc7b10f7e 0x59c2a785450cca 0xf54510460788c2 0x16ee2dd83b88c57)) (q (w 0x15c11380a301d9 0x156c0ea822d0b02 0x251c2a386571072 0x1b241e5825905aa) (w 0x1d943b786ad17a2 0x11845ab86e70e66 0xe9c43e84110956 0x153c414850b0a96))) (q (q (w 0xf2e29c81670262 0x8ac116811b0f9d 0xfc4218093044e 0xce414a83b107ea) (w 0x23dc174833d09a6 0x142e1e181310a9e 0x2244322ca0f0fa1 0x1e2c3c18b690842)) (q (w 0x9d413b83388caf 0x14e432b850b0ceb 0x250a285c4610786 0x153c3c18b690956) (w 0x15fc264467988c2 0x12ac02b80c901da 0x1d0c1a083f50146 0x1f8413c8275108a))))) (q (q (q (q (w 0x142c1a1867901be 0xf0c29c854f08c2 0x2942f1450b87a2 0x1f9c46a80ed125a) (w 0x112c0b286250c3a 0x8ac12c811b119e 0x184c03f80930dae 0xec41fa80c9007e)) (q (w 0x134c19c8057052a 0x108417f82e9067a 0x1af425580df11ee 0x1bec3a6874f0f46) (w 0x4c4285878f0f3a 0xf44190853907c2 0x1cfc32b878e8a17 0xfbc20a833904ea))) (q (q (w 0xf541e185390a16 0x46c3ed85228a17 0x24c113822b045a 0xec4523803f1086) (w 0xcf419c84d3052a 0x4c42a788f705d2 0x17d22bfc6750786 0x15fa2f1c011002a)) (q (w 0x10842f1873f01be 0x1e843cc8b770f3e 0x14e4098850b0f0e 0x89a285c3d507a2) (w 0x210c0498a430cb2 0x134c1d88a47007e 0x23dc174833d0672 0xf0c29c81310a9e)))) (q (q (q (w 0x59c3ca84ff0efe 0x304c39f80df0cea 0xf5428587970efe 0xf2c0b3813107a2) (w 0x15fe0d889fe8a17 0x1b542b5889313fd 0x46c2108643036a 0x12ac40388050992)) (q (w 0x248a2f1c4610a9e 0x6f42bf46598a9e 0x27fa2bfc54f036e 0x1f9c0da80ed00ba) (w 0x133c31086430236 0x11842f186950afe 0x30622f1c5390a9e 0x5f425783cd046e))) (q (q (w 0x151c28f852103e2 0x20e432a80bd049e 0x189430e87b10ad6 0x8de12c854f088a) (w 0x162c33985f7006d 0x233c0ec866502be 0x10842a789470a8e 0xdc33981fc879b)) (q (w 0x17cc11a81d90136 0x12c425788411832 0x8dc2348467079a 0x2ddc3cf82590842) (w 0x1d143c286b90f32 0x1142f186d30de6 0xcd41fa80c901b6 0xee405182950662)))))) (q (q (q (q (q (w 0x59c1c58373077a 0x7cc1d1853907c2 0x142c20e83430796 0x196412c86cc806f) (w 0x1e0c5b484610956 0xdc06f40db8f0e 0x142c20e834301b6 0xee201bc1670a72)) (q (w 0xa4a0ecc27904ea 0xfb41dc82a50b4e 0x14e41fb84050806 0x26dc4ff41fd83b2) (w 0x1b5c2bf89070c36 0xfd419a80c9008a 0x108417983730772 0x184c34d80df0956))) (q (q (w 0x1e3c3d0879d0f46 0x153c0fe841d006e 0x7cc29c81670262 0xde1e5850b03b2) (w 0x114521857f114d 0xdcc1dc83f5066a 0x10741a180df0d26 0x1e443bf81d90a9e)) (q (w 0x7f617987930a72 0x100c1f686110525 0x1dfc2ea81fd080a 0x7cc0ec80370f2e) (w 0xf2c0b381310a16 0xc9c12c86c6806f 0x10841e187d11122 0x19cc2dd41fd89fe)))) (q (q (q (w 0x13244028639052a 0x151c0fe841d0686 0x166c255857107ee 0x21ec230842109fe) (w 0x10d420585b10b56 0x59c2a783cb006e 0x90464340378a72 0x37c2de81fd8a2a)) (q (w 0x2f6447e841d06aa 0xdc0b3886d10c6 0x37c0fe8958846b 0x256c5df81d906aa) (w 0xdc0b3823507ae 0x23f45918900846b 0x8de436886301be 0xf5c1dc8bbf14e5))) (q (q (w 0x100c1f683ef046e 0x59c0988235080a 0x7642ec4235806e 0xc9e1f68b06846f) (w 0xa241678901083a 0x109455181d9046e 0x59c01b82351052 0xf04058836c806f)) (q (w 0x102443281310ff6 0x4400a836c846b 0x29c45198586846f 0x102443283610762) (w 0x12f411f80128717 0xcf4006813100da 0x8ac17581ff13be 0x108408d85870452))))) (q (q (q (q (w 0xa541da87d110f2 0x1ec4339838b046a 0x37c27f851f0caa 0x153c1e183d111ee) (w 0x12642048865085a 0x118409882370aea 0x1efc4a641ff8886 0x44c086863d1666)) (q (w 0x29dc25484c50992 0xbd40fd83410f76 0x1184098854f0a76 0x10741a883430886) (w 0x13fc204843103fe 0x8d60b380370aea 0x153c255889914e1 0x8d41db8a6e8717))) (q (q (w 0xdb41c5858703f6 0x1184432836106ee 0x107406f83430886 0x8dc204843103fe) (w 0x15d427f84990262 0x165a11ac167006e 0x18f21c5c431037a 0xe2c267863900b2)) (q (w 0x153c29d81fb12d2 0x10741a1844308c2 0xdb42ba84ff0812 0x8d41de81310162) (w 0x21940b3843103fe 0x6ac53b4059806e 0x2c43368963043a 0xe5c49b833d0526)))) (q (q (q (w 0x12a430341ff91fe 0x12417a81fb14ee 0x7fc1de80b106da 0x166c2c3841709fe) (w 0x4c411b805907ee 0x10c424c85750c56 0xdc43284430812 0x96405d423582ce)) (q (w 0x1f9c41c87bf144a 0x133c321863b0c7a 0xdb40fd89690716 0x37c1cb83bd0162) (w 0x161c20b82350686 0x118402c83f70b36 0x126421884430a9e 0x59c43284090aea))) (q (q (w 0x1660988037046e 0x280a05dca0514ed 0x1024315895903fa 0x21dc1eb849902ce) (w 0xde01b886500b2 0x23f45be82f1139d 0xd64435886310da 0x253c5488b5f10ca)) (q (w 0x4c4432886b0a72 0x28ba02cc03706b2 0x2d820b3c6ef0876 0x7f61498a37054a) (w 0x8d64a7843b0de1 0x72c15288f50632 0x8ac0d484b28783 0xfc42180931062)))))))) (q (q (q (q (q (q (q (w 0x23d41d884bf148e 0x1014317833d09a6 0x8d40b3828f0506 0xd6409883d707aa) (w 0xf2e29c8059006e 0x253c51b843b0525 0x764202840307de 0xd6429c83cb115a)) (q (w 0x31b21e5c059006e 0x7021e6c1e50606 0xf3429d41c1847e 0x7840e043cd9062) (w 0x1a40e6836d081e 0x12e431984bf079a 0x23d418884d3067a 0x23dc1eb835907aa))) (q (q (w 0xf2c11b8499006e 0x2c920f0c0590262 0x8dc4568407073e 0x2bd21e6c4990262) (w 0x27a2233c995110a 0x136c4ca8bef09e2 0x24cc1e6828d12c6 0x126402c83590782)) (q (w 0xdc0f088ad0796 0x29f404380ec879b 0x139c0ae8127023e 0x19cc0cf81a109d2) (w 0x19bc33288370fce 0x7540db84ff0a8a 0x2c94112826910ee 0xe7c0f7823b040a)))) (q (q (q (w 0x15c09f8407001e 0x70425484b90976 0x5b4253833d12d2 0xdb401a804905ea) (w 0x7fc1de80a30162 0x14d4216862b0aea 0x78445683f7079a 0xf2c2218499046e)) (q (w 0xd64098854f00b2 0x10f426b4035806e 0xd441440598876 0x47e0588a5e810f) (w 0x2aa4449881f01d9 0x6a402541278d8e 0x29bc4ef84b3034a 0x5b61778b050766))) (q (q (w 0x2a7c0cfc413024d 0x50c42d80350b62 0x5b41f98a5d0146 0x4421288f7006e) (w 0x14dc098811f055a 0xc7404380350812 0x23dc47a84b9097e 0xdc4ad841d07aa)) (q (w 0x47c1568011084a 0x4c401a80870812 0xfb458389328287 0x50c20288f70a72) (w 0x102408f82ad0022 0xd401b8131084a 0xff43334143810e 0x173a0b6c7530d8e))))) (q (q (q (q (w 0xab4008890511ee 0x4c42128409023e 0xd6c1ae8087006a 0x231201ac0370286) (w 0x10445e886c904b2 0x4cc5b7885d006f 0xe5404683f505aa 0x219409883df016e)) (q (w 0x2934153854b0956 0x21e01a882910c6 0xfd208fc39507bd 0xda023c2f3008e) (w 0x2174036833d05aa 0x5645b740379052 0x47c023803714c6 0x293425582a7010e))) (q (q (w 0x14e429b842f074e 0xd42a588630262 0x21e20e88651052 0x14dc1c282410129) (w 0x904113414390ca 0xfd424f808d0126 0xf6c0988143008e 0x107443188fd05d2)) (q (w 0x21c414886510da 0x218c43688651336 0x982043c0351052 0x136c22881cf04ce) (w 0xdc19e84a9145e 0xe9c431885f00da 0x11c24f842f08ea 0x14dc29c8473023e)))) (q (q (q (w 0x219401a8087115a 0x6b201bc1311052 0x4dc43a8173039a 0x11cc08f8047006e) (w 0x22b443280350a72 0x11a01bc0871052 0x2044036800d070a 0xcf429b811f885e)) (q (w 0xf6c47e88bf0622 0x22b401b898d08e2 0x218c43688650262 0xde04380351052) (w 0x2b7c15382f106ad 0xdc20284030526 0x21944368863010e 0x293201bc0351052))) (q (q (w 0x9dc200408798ce 0x286c0838a6c8287 0x25920acc2af1496 0x706217810718ba) (w 0x1f2c53681370541 0xf5447b8a330382 0x9dc021815907ae 0x29e441182af067e)) (q (w 0xdc01a84410262 0x1b1c6148caa8383 0x2a7c2d884131552 0x4400a82ac83c3) (w 0x7845b78aa083ff 0xd429b842f0266 0x27aa130c5390382 0xa4c15584770f4a)))))) (q (q (q (q (q (w 0x256c0ec84050806 0xd413083d7177e 0x30540b64261806e 0x704130840882db) (w 0x136c18e804a84c3 0x6840d181b702b6 0x117c28f865f106e 0x153c58283b108aa)) (q (w 0xbbc1e1895b10f6 0x4c40ff841d11ee 0x98401a8059006e 0x1b1a025c1c10812) (w 0xbbe20982a1817a 0x89c2ce81d5103a 0x13740db82670342 0x12c1f98ab908a2))) (q (q (w 0x4dc42d8071153e 0x13fc00689df0236 0x21ec29c842f0b56 0x70401b840912b6) (w 0xfd2025c261006a 0x13745178267139a 0x2e1c00942f186fe 0x8ac11481e304ce)) (q (w 0xdfc55c82f108a2 0x107447b804b055a 0xdc02c813103fe 0x102429c842f08ea) (w 0x12e13080350382 0x2a7c0b188370345 0x4dc28f885b0cbe 0x115422e845f0236)))) (q (q (q (w 0x16c4217804b076a 0x13fc1e1854f0a72 0x21ec2048035083a 0x7042d5803712b6) (w 0x95c0e084090a6e 0x98402c840903fe 0xde01a81310382 0x12e42d8b0f033d)) (q (w 0x14e42d880a3026e 0xd741498373077a 0x7fc1ad88f70812 0xd421288290262) (w 0x12a0cfc03706b2 0x67c22b84d51616 0xef405181f3055a 0x23dc1ae829306e6))) (q (q (w 0x20a409881ff06b6 0x14e421785b1084a 0xdc1ac8409006a 0xdc1ac84090a6e) (w 0x2bd444285308097 0x2c2c0bf8af904ce 0x78455081371022 0x14e4217804b006a)) (q (w 0xdc20d81f3055a 0x14dc09884091052 0xdcc06f417f8812 0xf5c4c581d9033f) (w 0xdc29c842f010a 0xd42208a790096 0x314429841c182fe 0x133a0f0c98b010a))))) (q (q (q (q (w 0x20dc31f81a11326 0xd42a7864f0c96 0x21da0f9c0370686 0x7cc27284ff164a) (w 0x1c3402b89690716 0x107c21784a111d6 0x5641df836103c2 0x15d447b898b18d2)) (q (w 0xabc0e08431046e 0x12c220813114f2 0xdc0bf8351006a 0x7863f588e68383) (w 0x152c0de84110d19 0x7cc0b181e083e7 0x21bc4ef885d0236 0x4c40068045016e))) (q (q (w 0x152c01b8343006a 0xbcc1fa803f0096 0x2bd2130c86502fe 0xb5424383f50126) (w 0x12c0f084950236 0x18e431484ab006a 0x127c01b834311ce 0x7cc0b1813304c2)) (q (w 0x152c43280350262 0x1141fa40938096 0xcd4198886f10d2 0x24c42e813708ba) (w 0x219401a817f006e 0x872049c42f074e 0x78408d8133816e 0xd0c09881f302c6)))) (q (q (q (w 0x37c1bd804b0a96 0x218c0bf803710da 0x4dc09941e190ca 0x24c1bd81e110ba) (w 0x218c29c80df074e 0x4c40e0886510da 0x24e01a817f006e 0x262c0ec88211565)) (q (w 0xd42208a791496 0x2082099c037082a 0x4cc432886d10c6 0x24e049817f006e) (w 0x12c4fa83d70f49 0xabc2208a790126 0x265a025c17f006a 0x12c11b80df11ee))) (q (q (w 0xd4220813114f2 0x24c01b817f06a2 0x1c7201ac09317ae 0x28d201bc0350826) (w 0x148c32f85b9014e 0xf0c27f8b910466 0x153c4ad841d10f6 0x2982025c0371052)) (q (w 0x2d4049c00d011a 0x4c61b98949077a 0xd420d81d915c2 0x4ce1ad84251052) (w 0xfd20bfc00b03fd 0x2b540468093061a 0x7064148035077a 0x18fc10a89c30991))))))) (q (q (q (q (q (q (w 0x22a4327864b0b72 0x26fa0f0c54f0466 0x117c264863d014e 0xd840f0887b11c2) (w 0x153c1af8b910382 0x12ac1a1803703ba 0x106c2d881330816 0x16ac29c842f0096)) (q (w 0x193c2b582ee8267 0x7740e0836109d6 0x106c2d88421006e 0x14e40258133086a) (w 0x117c22c404b8b56 0xdc1198b908267 0x9dc17488f68383 0x7ce0e684b283c3))) (q (q (w 0x108436189070dfe 0x14e401a87270e4a 0x232c35a41ff8192 0x8b41e4806c843b) (w 0x2a7405386b684c3 0x19542dc8673146a 0x87413085230cbe 0x153c27f81ff03ba)) (q (w 0x7fe06480570a72 0x984053884d1469 0xd40ff872d0d7a 0x7fe06480570a72) (w 0x554292815f0de9 0x207441c87bf049e 0x1b542c0858304b2 0x29c46580ed03ae)))) (q (q (q (w 0x1e6c39587a30466 0x1e5435d87490dee 0x14e401a854f03fe 0x11c1fa80c900ae) (w 0xec4025833d12a2 0x8d425484bf05fe 0x784411833911ea 0xf0c29c804b00b2)) (q (w 0x9a20aac3d507ae 0x13040c98895031e 0x6340c8415f806a 0x23dc18f8053112a) (w 0xd40f0833904ea 0x1e1a023c04707ae 0x57c023877f0cae 0x12c0aa80850786))) (q (q (w 0x57e1eb8539085e 0x22940a08b1f0e2d 0xa54064810d031e 0x252c19c83f50982) (w 0x1e5c3ce81e1008e 0xd40af872d0f1e 0x10bc0258155010a 0x2142023c3d70a72)) (q (w 0xfd432f80570192 0x8cc0538525067a 0x2d4439587a303c2 0x153c3cf878b0d76) (w 0xf5c1e1804b006a 0x10bc0258085008e 0x11e0aa83d70a72 0x12c02383f11461))))) (q (q (q (q (w 0x5562088254808f 0x2d2023c035008e 0x37c2ca800b002a 0x37c13c8351006a) (w 0x1e1c33c878e82bf 0xf44042815f0efe 0xd0c1e1842f07ae 0xd4023815506b2)) (q (w 0x2b52023c5390096 0xee419883f5011a 0xd40afc373077a 0x636023804b083a) (w 0x63406f80db0efd 0x2140ec841d0686 0x11c4568539085e 0x2341fa40db8096))) (q (q (w 0x57e0af80de831b 0x107401a80db0f1e 0x36e02381d90096 0x76406d8bbf02bd) (w 0x11c025841d006a 0x552023c03502aa 0x4f426d404b806a 0x29b463b891d0622)) (q (w 0x103439040db9046 0x77454e413d806a 0x19cc06d844302ab 0x2e3c11985230caa) (w 0x153c45683c307a2 0x12642048865006a 0x15d443b84ff027a 0x57e21780470b0e)))) (q (q (q (w 0x13fc20486450af9 0x15d422184210862 0x21940af80850e0e 0x11c2c388770812) (w 0x83c54e415f885e 0x1ec433987bf088e 0x108426486390c7a 0x214255844308c2)) (q (w 0x57c1a183590862 0x21942a78587085e 0x21dc27f813d0812 0x23da0afc0470aea) (w 0x23da0c7c27705d6 0x18bc47a82750972 0x22b41ea818f1046 0x63c3ef81588323))) (q (q (w 0x214411827b05ea 0x1f040db81ac83c3 0x14c18f84a9093a 0xce414a88790236) (w 0x12f43e386550f62 0x4944b4833d00d2 0xa543d888f710f2 0xd2c19c8655046e)) (q (w 0xf0c1e8818f0f8e 0x102409e849910ca 0x784221842d083a 0x102443281910862) (w 0x15d443b84ff0932 0x8da029c04702be 0xf440c788f70696 0x63e24c840910ca)))))) (q (q (q (q (q (w 0x292c01a80230169 0x219420482af077e 0x2e3c22f89a083ff 0x4f42a78a1b08b6) (w 0x21940ec8409055e 0x7fc475420f831e 0x19cc32a820f05ea 0x262c20f836109ca)) (q (w 0x21dc2ba8865010a 0x7fe023818f0812 0x83e09e8233171d 0xee410c83351661) (w 0xd442b783770146 0x29aa10ec1d901be 0x37c10e810315b2 0xd6453b81fb03b2))) (q (q (w 0x8741998704843b 0x12a40db838b12d2 0x16e431f84c9099e 0x83c290865f0cba) (w 0x4f424c88650a9e 0x7fc2218461031e 0x13fc0af834306a2 0xd6421888770aea)) (q (w 0x14e023840900a6 0x29b41df80290169 0x102401a82af1496 0x23aa0afc86507ae) (w 0xefc05a80230942 0xd41578a4b02be 0x57e204886507ae 0x25a4092838b0c41)))) (q (q (q (w 0x102422f8a2b1622 0x63e2218431027a 0x16cc2da815b0175 0x153c092838b0432) (w 0x2ee2218431027a 0x1c440b48ac3172d 0x14cc11680bb12d2 0xf5c24c8035031e)) (q (w 0xa5419a833110ca 0x16541dc89490146 0x57c2de83990a2a 0xd440ec80df0a76) (w 0x256c16788ad0686 0x1024432805307ae 0x8da023c0470932 0x14dc02340538016))) (q (q (w 0x136c0e6885e8177 0x31dc18884f5137a 0xd441182af01b6 0x23dc1e880470812) (w 0x2ec432849900a6 0x85458b8c9c81b7 0x74413282670a46 0x137440e87bf0aca)) (q (w 0x28422f859d0b3e 0x58c00687cf117a 0x153c4b4806d024a 0x8cc1e883c30b0e) (w 0x15c09e8865171e 0x12dc221887703e6 0x12fc19e88650812 0x72c47a8167052a))))) (q (q (q (q (w 0x23dc1ea840901b6 0x21944ad849900a6 0x1efc51440a18176 0x18c431680a30b72) (w 0x107c27a892d1276 0x208c157808705aa 0xc7a06dc3c30a9e 0x17ec58f81ad030e)) (q (w 0x21e408d812506f2 0x57e01a8339052a 0x46c1c08a0d0431 0x1ac0d6833706da) (w 0x56c0b183790362 0x57c16a82ed092a 0x6dc2dc87b10c52 0x231c404865f0caa))) (q (q (w 0x10c425580db0886 0x161c02384090142 0x14c47b83d50786 0x21dc5c782330932) (w 0x2ec09e886512b6 0x2474176815880d7 0x1ac20e40a19046 0x14840ea8b5880d7)) (q (w 0x1efc107854f042e 0x1324321863d0b72 0x144c255887708c2 0x28c4c584430c66) (w 0x141c21888f706ea 0xd641aa835101be 0x153c2c3806b0686 0x14c09e84990812)))) (q (q (q (w 0x1ae02380bb10ca 0x1f7c41182f502b1 0x1ac29a80468177 0x12ac2ee8434808f) (w 0x102c1b084fd08ee 0x27c458a85310a66 0x11c1fb81c110f6 0x1482035c22d0b56)) (q (w 0x16e43df82190266 0xc24051866f0cd6 0x2b7c155840b077e 0xdc02383f70a9e) (w 0x253a01bc4ff0b62 0x5fc21288f7160e 0x148206dc047080a 0x29c43398655148a))) (q (q (w 0x166c20580db06c2 0x13fc20283f70a9e 0xdc2d88435008e 0x109447b84030526) (w 0xde023840502fe 0x21ec4808477064d 0x1ac21785ab006e 0x23dc20182930b62)) (q (w 0x11c202817f084a 0x7640fe40378a72 0x100c2028059082e 0x1e0c2d4877e80d7) (w 0x1e3c3a7829281b7 0xfaa099c3d707aa 0x11a0afc293054a 0xabc1f54167882e))))))))) (q (q (q (q (q (q (q (q (w 0x1e1c5df80da82ff 0x7640bf853902be 0x100c20283f700d6 0x14dc023803702ce) (w 0xde02580470832 0x12e411830f1239 0x219402383590782 0x1ae01b84990812)) (q (w 0x10c4042859b0885 0xfdc2c3842f00d6 0x2194204857510ee 0x23d2042c037008e) (w 0x36e18783191046 0x151433785b91469 0x83c47a80a30952 0x23dc1cb80bb11e2))) (q (q (w 0x153c1ac80db0526 0x13fc09e886507ee 0x21dc023849900a6 0x2e8a06dc0370812) (w 0x2e3432f82330b72 0x4f402383c30f8e 0x26e4454415f806e 0x19542dc8673042e)) (q (w 0x57c10785210cbe 0x4f4432854f03ba 0x10c4221846109fe 0x21dc24c81e1006e) (w 0x1024315808501b6 0x106401b857510ca 0xdc21b4085808e 0x57e2a7889c81b7)))) (q (q (q (w 0xe045b68a5b09f5 0xd406d85fb06da 0x83c0af84fd0c66 0x214050844308c2) (w 0x161c25588650812 0x21dc029806b0862 0x1f7c02383f7006e 0xdc432840902ce)) (q (w 0xdc2048865147e 0x212035c0470832 0x552035c06b0a6a 0xa54222861d0c8e) (w 0x14c427e839f138e 0x15d4210813d045a 0x1ac1eb89eb08be 0x11c01b849910ca))) (q (q (w 0xc6445181a0810b 0xe5c19e829300ae 0x86405183bd11fe 0x111c31288370b72) (w 0x12642048047024a 0x1ac1eb8053027a 0x136a06dc03710ca 0x11c43a84c3039a)) (q (w 0x5564b480370812 0x15d4210808501b6 0x262422f85870886 0x284023849913d6) (w 0x14c03583d70fbe 0xd401b88650812 0x36e5bd85bc810b 0x2840238499010a))))) (q (q (q (q (w 0x14c03583d70fbe 0x21601b88650812 0x15c0db87b702a9 0x18bc19e84db052a) (w 0x110c09e830f0632 0x1264499898908be 0xf5c3ef80a1008e 0x2194204805300d6)) (q (w 0x28e20aac035006e 0x11c01a8375073e 0xdc432806b07ae 0x4941c581a082bf) (w 0x22c20b3c037027a 0x14cc515810d0392 0x29f401c80ec82ff 0x5d40ad8493092a))) (q (q (w 0x6b4090812903ae 0x86410b81410026 0x5fc116824504ce 0x1fc1c083bd0146) (w 0x59c4b4806906da 0x20dc3f385b90c52 0x14442a2866f0cca 0x16f402b84ab09fa)) (q (w 0xc3c0aa833d0862 0x18cc042815f0526 0x153c3ef80a10886 0x102409e83f7006a) (w 0x14c432806b07ae 0xdc2c380470932 0x129c024816e8073 0xa4c089830f0632)))) (q (q (q (w 0x129a024c39f0a32 0xc3c18c833d0f76 0x28c14a856c80ff 0xa4c1cb83bd0772) (w 0x124298822d00fe 0x110c3ef813d12d2 0x102401c80bb085a 0x1ac1eb89eb08be)) (q (w 0xdc24c805310ca 0x7344b6407f808e 0xd44f5898900fe 0x14c05d8499008e) (w 0xf5c20480390fbe 0x14d401b886500d6 0x14d4501407f8072 0x2ec03f85bd073e))) (q (q (w 0x126420480470072 0xdc43283d700a6 0x1f7c05a403980d6 0xe45108a5111c6) (w 0x1ac1eb8409006a 0x16f201ac03710ca 0xe61cb839f1316 0xd41ac835501be)) (q (w 0x1264029806b07ae 0x11c01b88650812 0x1e8403080e0806b 0x1d843ce869b0e2e) (w 0x31c04d8af0806f 0x27f45404047818a 0x1ae23889e680a7 0x11c422b814f15b5)))))) (q (q (q (q (q (w 0xdd4237407f93ba 0x13ea042c3d7131e 0xe2050c397073e 0xd0201cc3d7177e) (w 0xb241dc40bb85f6 0x3b62a987f881c3 0x1c9c36189d10e51 0x55664d8776827b)) (q (w 0x5520afc2330d6d 0x20e4425815587ca 0x2c7450d4167806a 0x308c2a9852082df) (w 0x16042c1881d0f7e 0x296c27d84fd1926 0xac1db82b9089a 0x28c22f8ad30a6a))) (q (q (w 0x258c47a4175806a 0xe5c27a840708ba 0x5fe02c8ad30772 0x22dc0ba815f0e4d) (w 0x2a7c5cd880b02c6 0x14d402c89331542 0x136c0db80350832 0x1134050840712c6)) (q (w 0x2b4c0158a5b0572 0x164499816f02fe 0x184a0afc5350832 0x1b94375861501da) (w 0x101c4b188f51306 0xef41b08381072e 0x164569853507ee 0x5d658f84da81db)))) (q (q (q (w 0xac0af806f10d1 0x24cc0b7817f01da 0x3b620c853500b2 0x13bc26d82670a61) (w 0x2064203895512c6 0x14d402c80ed010a 0x1a02076c41915a6 0x20e458c816d0b12)) (q (w 0x214c6498b9b0b02 0x44c0b981b1006a 0x28432087fd0a36 0xef40518a5b09f6) (w 0x40415c838108a6 0x65c4348a1b15ee 0x3b4569853507ee 0xdc2a980ea82bf))) (q (q (w 0x3b429a815f1542 0x8c1df4037806a 0x3ae0378027804e 0x2b943684037806e) (w 0x93c12c86c70d96 0x324c2c0881d1096 0x56c0afc0351736 0x99c1de81b10146)) (q (w 0x5bc08085330702 0x5b629a886915ee 0x1ddc36881db0df1 0x5740b08c110f02) (w 0x30943fa8123023a 0x20745cd81a11016 0x2e742c288270b02 0x84c1284161806a))))) (q (q (q (q (w 0x58465681a302be 0x16042c2881d104e 0x2a8454f813d173a 0xd429a8b9b02da) (w 0xfdc076803701d6 0x60c0e68170806f 0x101c4b1831b09b6 0x3420c8ad5072e)) (q (w 0x2c7458540eb8a6a 0x2d403883bf039a 0x24cc075800d000a 0xdc20c853500b2) (w 0x59c1f285c681d7 0x552076c0351096 0x17143e9860b0cca 0x1a0209ec035049e))) (q (q (w 0x4f412c86c700be 0x56c0768581173a 0xd841cb84070636 0x2e6c00683f715aa) (w 0x2b5209ec0350a6a 0x2e742c080ed06c2 0xfdc5cd813d00ae 0x3ac01a800d0a6a)) (q (w 0x18dc1154037806e 0x3ae1de83bf09f2 0x18543728ba10dd5 0x70a076c0a30166) (w 0x3b41de8b0109f2 0x4f651685350746 0x58c2a9812d0eed 0x4b65cd8aa1116e)))) (q (q (q (w 0x4b40df88250909 0x56c2bd881d1072 0x28c649815f0b02 0x83429a84df01d6) (w 0x3ae01a84c7027a 0x20644aa84ef1329 0x3ac20c853500b2 0x2b4c29a80591266)) (q (w 0x3ae1fb80370832 0x4b62a985550f41 0xe4a09ec0350036 0x4f433e899509e2) (w 0x285a01bc03701d6 0x3ae3dc8609006a 0xda0aac0350fd9 0x8cc2d74037882e))) (q (q (w 0x5400880ec82bf 0x57c11a8c9e81db 0x1aa407686dd0466 0x28c20a83d70aa6) (w 0x76442281330786 0xa1400880150506 0x9ec005828104ea 0xd41fb8535006e)) (q (w 0x224c40f8b9c806f 0x3b601a8b9b00ce 0x1b82099c60915c9 0xc4c4ce41618626) (w 0x5b6047821e82cf 0x3c20b7c0eb0ea5 0x1e620b8c0351056 0x24c20bfc79d0aae))))))) (q (q (q (q (q (q (w 0x25143634183819e 0x1e646018816830f 0x6fe02f818f806a 0x20ca0e0cbc115a9) (w 0x4cc07941c3806a 0xe6c4aa4133806a 0x242c11341db872e 0x25540ed8aea83c3)) (q (w 0x230c37c41db806e 0xd407841f38582 0x3d601a80f481e3 0x3ca0fec0350751) (w 0xd407740f3806a 0x7fe01a83e681df 0xf8a107c03507c9 0xd41d64213806a))) (q (q (w 0x87601a83ae842b 0xfa210fc0350755 0xd4195422b806a 0x94601a832e846f) (w 0x19ea130c0350b41 0xd443f4281806a 0xab601a891e8507 0x1f22160c0351271)) (q (w 0xd42c742c9806a 0xbb601a8676859f 0x1542177c03511d9 0xd44a042f1806a) (w 0xc2601a899885eb 0x268a189c0351091 0xd402d4319806a 0xa6601a829880b7)))) (q (q (q (w 0x269218dc0351559 0xd4331431d806a 0xcae01a89f8864f 0x282a197c0350fb9) (w 0xd449f4331806a 0xd2e01a8b9c866f 0x2eea1aac0350b7d 0xd42464357806a)) (q (w 0x3de01a80f686db 0x2fe21bdc0351069 0xd45ff438b806a 0xe6e01a86de8727) (w 0x31c21d3c0351015 0xd43f743a9806a 0xeb601a8c928757 0x31121d7c03518b1))) (q (q (w 0xd400d43c1806a 0xf2601a882e8037 0x54a1e5c03512f1 0x30340aa4035806a) (w 0xb5430481fe82a7 0x1d2c3b782bb0d8a 0x1f9c07843cd819e 0x23940ff80a30c1a)) (q (w 0xa621efc2d51402 0x4942ed83e390ea 0x2c94298872b0486 0x46c23e8293073e) (w 0x26c42c1861f0892 0x27ac22f833d00ae 0xf341ef8339052a 0x1dec36a80cf0d76))))) (q (q (q (q (w 0x1e541ac83f70ac6 0xf963c5874b13da 0x49400684670e55 0x5840e6871500da) (w 0x187c224811b07ca 0xa5402b89b10b06 0x1f7c1ef8339067a 0x117c35d80cf079a)) (q (w 0xd644f689eb0f2a 0x158c3bd86d507ee 0x23f21efc78b0e96 0x1e2c1ef83d7151a) (w 0x219a1efc3590e96 0xce419e829500ae 0xf321f2c3590622 0x21ac3bd86d507fa))) (q (q (w 0x1dbc35d83e5131a 0x1e2c45688fd0786 0xd641ef895b0e96 0xf341ee89f0879b) (w 0xf2605483c8879b 0x1374217826717d9 0xa543ca847108aa 0x1d2c3c58867107e)) (q (w 0xf343af869900be 0x1e521efc6bb0152 0xf0c3c5829b17d2 0x143431a854c87cb) (w 0x39c07481f502f6 0x17dc1b883fd0d7e 0x8741a2808904fe 0xf1c1e283e510ae)))) (q (q (q (w 0x964066892707be 0x1e2428e84c7017a 0x212c40e857b0e92 0x160c2fe85811072) (w 0x17c35d80a901ea 0x2261e6875f0d32 0x27b40bdc56303b5 0x1dbc1eb895b13e2)) (q (w 0xf34044874b0f16 0x1b6c3b740898daa 0xb620fac399160e 0x90c50c434588fa) (w 0x1d2c0fa853086e3 0x98c3ca83db0ebe 0x1a641a183cd09b2 0x176c0c581930daa))) (q (q (w 0x24141ed834506e2 0x73c3a5878b0112 0xf6c1a283710bb6 0x1d2c3c58089120a) (w 0xddc56c80b483eb 0x1dbc14c846f077e 0x1d2c3ca829b024a 0xa5439583db0ebe)) (q (w 0xcb408d82951356 0x16142b285e90432 0x1cac05380f50b06 0x73c13489db045a) (w 0xd741a283710bb6 0x1e2c48283db0d76 0xf343af83430e96 0x1a6402f808903ea)))))) (q (q (q (q (q (w 0xd12044c3cd0ebe 0x43c23e82450776 0x98e4a9862483eb 0x188c1bbc6010429) (w 0x285402c81428777 0xcb21e3c3d706b2 0xa6c05582170bce 0x1acc3ab872300c2)) (q (w 0x2414348877f0ece 0x7ac13440618686 0x89c0ea890883d7 0x3ac30680a30ad6) (w 0x1b241fe8259128a 0x85e12a87630482 0x106c1e6c19309b5 0x311a1efc1cf13b6))) (q (q (w 0x78427d43e583ca 0x11f41ef83e503c3 0x14dc28e82410a5e 0x5d41d7837887cf) (w 0x19821f4c5350a6e 0x11f41f481cf04ca 0x222c29789f7120a 0x180c3f3808b04f2)) (q (w 0x13ec3878bab043e 0xf0c29a863307ce 0xf5c1ee8537042e 0xfa620d8ae28117) (w 0x22e04583eb8a56 0x211a1f6c537075d 0xfce0e68bdd1612 0x1f9c1f684018532)))) (q (q (q (w 0x106c5d5821f0c06 0xfac445852f08fa 0xf5c1e182170116 0x14d431983e70a6e) (w 0x79c0c9825e8117 0x79e0f5826909b6 0x10402b833f153d 0x17f44138215052a)) (q (w 0x6dc1d685830b0a 0x2eac1f9837903ce 0x222c297847d0836 0x9541b084fb07d6) (w 0xf0c31983e70116 0x14d429b83dd07ae 0x11c41f48b488117 0x9d4035408b8116))) (q (q (w 0x2eb400b406b8bca 0x2e54009800f06f2 0x7440e68009186a 0x14d460f8ab5036e) (w 0x144421f83dd0a6e 0x22e04585290a4e 0x5a0f3c1cf10b1 0xd0c06c829b10ae)) (q (w 0x107439c8c130e6a 0x1cc429b85e503b2 0x2c13a8011002a 0x22b45df8ae104f6) (w 0x212c35f40178116 0x1b0c39087270e3a 0x22e07886530b02 0x1b3c3ba83fd1741))))) (q (q (q (q (w 0xd8410e829b0f22 0x22c2fe81d509f6 0x18cc1d68b9b0b06 0x4a40908a9a83d7) (w 0x15ec07480d103ae 0xff412c808b02e2 0x1c743a98c070b02 0x1aac61b86c70d16)) (q (w 0x1d643aa872f0dc6 0x14d429b825503d6 0x8b44c289951756 0xa1445680850a62) (w 0x5c1ed850f0512 0x6cc14c40178112 0x112402b8b0f0236 0xd0c2f487d7154a))) (q (q (w 0x1454740858536 0x24ca068caf30576 0x872090c47b0a6a 0x24ac38e4129905a) (w 0x24ac39241718ea2 0x96436741d78ed2 0x49e093875a83d7 0x2efc00b835d0241)) (q (w 0x34c39041218112 0x75c14d856d0d86 0xa6454f808b02e2 0x340a0806f035e) (w 0x3440ea880d000e 0x28412a8bab045a 0x101c4ed8269050a 0x136c0b085670326)))) (q (q (q (w 0x20643198113039e 0x22e29a893308be 0x3c06880ed0dc9 0x243078b950026) (w 0x14c414c85110232 0x130c26d8267039a 0xd145df88190116 0x22429a8121002e)) (q (w 0x464600890515aa 0x2efc0048013001e 0x13bc2878bd5068a 0x101a004c0890a62) (w 0x240e7800f82c2 0x22400b85310a1e 0x18cc0e084fa8013 0x101c40c850f072e))) (q (q (w 0xd145df84190116 0x2412085350242 0x5c04481cf02c2 0xa4c13381608117) (w 0x10e403981190142 0xd145df80090116 0x22400b8bd50242 0x5c20b80890a6e)) (q (w 0x5e59a895e8013 0x872039c85501e9 0x216042829b0bfe 0x2263c88163124d) (w 0x502045c6b50d9e 0x18414c40d1804a 0xd6411681dd13ce 0x2e2c38183d7039a)))))))) (q (q (q (q (w 0x2efc59b80591116 0x454148843b0e76 0x14e421781f5022e 0x2a62030c00909be) (w 0x10208cc4d504ce 0xf5c5d58a9f04c2 0x1b740928bbc8083 0x7643988bab1826)) (q (w 0x158c0058011002a 0x14e402089f1083a 0x137c0308119036e 0x158c20e40418012) (w 0x19d41e389f10243 0x2426f81190082 0x1f9c07a404180c2 0x1ce0398aa48233))) (q (q (w 0x1ad436781eb0111 0x9545d5812700e6 0x10741a18a9f0b9e 0x1ce2b18ae1115a) (w 0x49439882631181 0x18bc055842103ba 0x1aa43a18c130dba 0x5413b81d90e6a)) (q (w 0x1cc00582750022 0xa6c1dd88c080e7 0x304c36e80ab0842 0x5435487430e62) (w 0x180a044c00b0022 0x22c14d82150232 0x2a7c5d58253024e 0x22455f852b04d2)))) (w 0xf6c1eb83c704aa 0x10457780730786 0x137c29c842f00fe 0x10614c80610012))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,710612040883729943690815594510),(1,15089733908562725388294),(4,16712081522),(7,1085489020862628016),(9,1026919682631073939),(11,73148498440240468388593832),(13,16644497536),(14,8486331036855090684078),(15,487301631484064890391735115939970007236679),(16,127242025229758921382625287),(19,118761685377159),(26,157245598646294),(27,1094496220117393614),(28,75264487703579776154984648),(29,126033247002113479417102347),(30,1053938529602715687),(32,1121528813064732846),(35,25577393810344079191474197003519500690074068238353),(36,333516933496323013727782344449327743123630),(37,70730683838633239379574991),(38,6272586617478516924429),(41,1121529362619465917),(44,16175112400),(45,12322888955985366491143),(48,136905372770523),(53,75264524642109967430238414),(56,13825851535),(58,12685050025),(66,4888578226613047310855806546206742),(67,9150666051479267909830),(73,579422437386256546727319494803),(74,116010826260627),(80,1094498969097773234),(93,70730204160229230425260170),(94,21072592925),(95,157246269816911),(104,1035927981128999055),(107,1751936541212762118),(109,616567288431679170618871972040),(110,1786011),(111,1026937277300465858),(112,972895731106586825),(117,50583642456086),(118,981843547940839453),(119,157231907782670),(120,19193348118),(121,19193348110),(122,19193315342),(123,270239069131423758),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,873793445264703622),(143,22107821767638557144419871539641609217387699232902),(144,8412701704691165757634),(147,8634004010903416258574),(148,1292580927314640918),(149,10847144907794660253702),(150,16644964481),(152,4746628607068435032256433956159670),(153,3948017612972643008526),(158,16644964535),(159,1035923583082487942),(160,1035927981128999046),(161,9187505489833484738763),(164,7302553858654636807934968194465862),(168,128655277023401),(169,70374851321870),(170,3506304),(172,69823436044572409723961478),(175,4685796227187843842207020359032854),(179,74962293182703810289180872),(182,12416606359),(183,8043708208243641270294),(185,128654404575370),(186,8892384600201830457510),(189,569521334997426736627015286978),(191,1117024664687747178),(193,3948017612972643033105),(195,1558358726875430990),(197,1121528813870096557),(198,8117553796212874993811),(199,594281949060714857087010840590),(200,614091105937177054076980560079),(207,68916852360328080130695362),(220,122407908650548009959440401),(221,1058442681200779406),(223,594281949060714857087010840593),(225,2482304),(229,614091105900292572028834799814),(233,131953543487662),(236,14497276099),(237,569519219266561946583702241474),(240,604188189753717388217981264050),(243,9187564032779745771693),(245,15435874365),(246,133052988022930),(249,544998782937743389),(250,136905439977641),(253,8855495627750747005067),(254,1540279456911474758),(255,1558296054712582170),(258,103916131229862),(263,1558296054712647706),(265,1558296054712647754),(266,1540279456911376406),(270,1540278906820018198),(271,1540279456911474710),(277,1558295504352788506),(282,74962293200719307437867208),(283,1504246261309063182),(284,1040432681274704047),(296,1504245711217672206),(298,14362787926),(299,8892371100401084883138),(319,14794739153262386675778),(320,8590114830),(321,216198623187353614),(332,1425454),(336,172637150625842),(337,12027736546106405347334),(342,66528171720760),(345,1040445326933483655),(346,72544220182532472010277034),(347,8523413693231168274471),(348,1035941177416278150),(349,69521130771167260737863874),(352,19193372694),(356,3383424),(359,3539072),(363,2028466291749516073564784185065478),(364,136904768684201),(369,12175256455500821782538),(370,12175328513094859710474),(371,12175328519691929477130),(374,3440768),(375,3408000),(376,3473536),(378,70372099964954),(379,981897982156300426),(380,1053955576194228362),(381,1053962173263995018),(382,1053962173398212746),(385,16174735529),(388,8590147606),(389,599232500292500697545736077446),(393,126034796821385935850012698),(395,120408805597319),(396,114860719424489438063583261),(397,827016490278240978391219650574),(398,1558296054712647709),(402,173179188666385),(403,62129588469840),(404,12322906976431257542726),(405,576524531696156754),(406,1504246261309030414),(407,544999334170386520),(408,157233853972505),(411,70376529690716),(413,11543896205),(421,19194920974),(422,16242204891),(426,70372771119130),(427,157233853997081),(431,131955691233486),(433,2028466291749516060052333485178886),(437,57491443542417847953778846112267059206),(438,7708172342584394489531290641326106),(439,12470512451469814947858),(440,136903694917813),(443,1932092624492609558),(445,4722830383871055749134),(449,981902380739747986),(450,1089988771796639890),(451,1089990970819895442),(452,1089990970954113170),(453,188022327369750),(456,1121529363692978356),(457,70374045958161),(461,252231819058159630),(467,216198623455821838),(468,4722911480553876947000),(469,211692274780913678),(470,19194920982),(471,157244792889366),(480,113258287980566),(483,9187564042676088807631),(484,396364600662245401),(485,8590680086),(486,1085481872090595501),(489,9187505488733838868674),(492,9187568539678377894089),(495,1121528812930523309),(497,1085481321260957742),(498,73449032767664997121982584),(512,72846193283928908908265518),(519,74962293200719305290121384),(529,194620672491619),(531,194621209395299),(533,14764679249),(534,16242229475),(535,16242262243),(540,124806650757288),(566,299615645683329272013247643682),(567,75264118741673954950840514),(572,136905439895721),(575,72846377841457033391915177),(577,1080992019110232232),(578,1117020816129196200),(598,153825742750172195952898288667683769876514),(608,131957302050988),(609,130307833176236),(616,9187577559523492823249),(633,1103497919532032150),(642,936862535571259531),(643,73450656225275166661820566),(649,616567590663134074275762970824),(651,136355885498548),(652,134706416484532),(684,14351864145614343323654),(685,8486466158039661658246),(686,14942159955973048975366),(687,14315123789751604543522),(688,15089887040847405711394),(689,1026942225773822146),(690,3449143),(691,1067478468093370536),(692,3514655),(693,3547451),(694,31435871654542306642878486),(697,3481873),(699,2351385),(700,3449113),(701,3416349),(708,70374045990929),(710,14499591248083033849922),(712,3187043),(713,3252579),(722,316946806048744545341571121166),(726,3252563),(731,1292596318665228310),(732,3547447),(736,549957784193497929607120731413282958934050),(740,80273610948675),(741,14647165200672710262850),(742,132505111232617),(744,3318087),(745,14942313105852063088706),(747,15052993570294320398402),(751,3187019),(756,3481935),(757,3514703),(762,1080944184179867760),(764,1089999768255258822),(766,3449175),(768,3514711),(772,2842911),(773,3514715),(775,98967590600732),(777,1116972981198831736),(783,3449191),(791,132505044336838),(793,15705358563),(795,136355079839911),(803,3416435),(804,3449203),(808,1026942225639629000),(813,50583642390550),(820,114363102478407),(824,116009685147786),(826,13960339651),(834,8892326058356624605360),(836,157783945527322),(848,80273610948632),(863,1558304301049831453),(885,981864992377716826),(890,2454431560583041301546289728946210),(892,172629432877085),(901,1085463729074946190),(902,932356186829086859),(904,8486322025257252274310),(911,132506722099376),(978,1094495120471548102),(981,1026942225639678146),(982,113813011112078),(983,1360113478899417105),(986,16107184152),(988,19193880598),(990,2941215),(993,1094503917571219657),(1003,3481959),(1007,972895730972352647),(1009,68916778559838786648817806),(1010,1292563883072307222),(1011,3547423),(1016,101167351095319),(1017,19193880590),(1018,1360145914559586318),(1019,932354531118465040),(1023,499736),(1024,132506722082992),(1031,1121528814205984944),(1037,190771374735389),(1038,3416379),(1039,2580767),(1040,8412710713539755106498),(1041,1040449725382910154),(1043,3481903),(1051,3547439),(1052,3416445),(1053,9187573042176412975271),(1056,14315123807345938333762),(1058,14430003350),(1059,132503769120943),(1061,3416411),(1065,136351321169966),(1066,2744607),(1067,360331405596770321),(1071,936862535235518598),(1072,1035945575462789254),(1075,396364600662237198),(1076,1053938531213361290),(1080,8929260079443331440723),(1081,15503745190),(1082,1085481321395232934),(1088,972895731307430035),(1089,9150670557827942449320),(1090,16443138194),(1091,100617059377294),(1092,15435874331),(1093,16711983288),(1094,132505715417264),(1097,1414189110020775962),(1101,130307833036972),(1103,3122240455364105195389349438561857214248787978),(1104,136123913954134861145157962233594213646345),(1109,1053939081573400742),(1110,132505916866767),(1112,101167150792876),(1114,16174743721),(1115,1117021362126258219),(1116,8892357580805304344770),(1117,1414193508939915290),(1119,75264524660127665212825794),(1124,1666395090623021111),(1126,3481963),(1128,103915594293390),(1129,96218677321870),(1130,3416427),(1133,8523269561548874842287),(1136,1121523865262686420),(1141,1040449725315760270),(1143,1085496716772638891),(1145,968388282987135177),(1146,74962293209726508034818248),(1147,1026940026482163906),(1149,132506990534832),(1150,1121521666105114818),(1151,1026942225236975816),(1152,9187568547375831777492),(1153,355825057190330382),(1154,1085492868750647490),(1157,119861331779735),(1158,9187505488733436240066),(1159,119310837670039),(1160,1094495120471548054),(1161,1058466322915647686),(1162,100067235512335),(1164,172626144370714),(1165,133056142303399),(1170,157783945461786),(1171,391846155748876313),(1172,136903627784342),(1174,1630365194696540234),(1175,1121528813870244016),(1181,1040449725517127830),(1182,936862535235518631),(1186,190221619183645),(1188,118761685926023),(1194,69521204589670402503540930),(1196,75264635363109006095343816),(1197,136903963369680),(1198,91280688606910400382230542),(1199,8486331036855090659496),(1201,15906570445),(1203,13208413754460270772294),(1207,157236270325807),(1208,70126220951341723301773506),(1211,1121530463808970968),(1215,1080992019110232231),(1216,190221686366282),(1219,70730204160228680669446282),(1220,1049465169229701254),(1221,1040450275608510671),(1222,1121528814205984976),(1223,9187573055923462799573),(1224,157235464585233),(1226,136905573990583),(1227,8966158070098450620623),(1236,1085496716772638893),(1238,1414189112973713437),(1239,118761684787223),(1240,157236269916174),(1241,7158129430351393734795),(1242,1666466567536140370),(1245,136904768684215),(1248,7674777890848391643270),(1251,8929206035155875692742),(1253,132506990485680),(1260,111838699131638170830815314),(1261,136901815623856),(1262,75264524642109965081100456),(1264,8523422700980246069390),(1265,75264561576132708304052391),(1266,1040450275608289415),(1269,9187568547375831818456),(1270,75264561580636860640370904),(1272,1121529364297220297),(1273,1085496718383546573),(1275,8597218682273772396691),(1277,1121529912375042229),(1278,134706416484541),(1280,136903627743435),(1281,616567288431679170618536394952),(1284,977398780709626007),(1288,75264524646595972656660652),(1289,1044962122311327951),(1294,9039931532844889342146),(1295,9187564044322335940742),(1299,157239760052279),(1301,8855486620551492485288),(1303,1085496168627699915),(1306,1396179110161997846),(1307,1085485721589465289),(1309,1085495067505270953),(1312,113812742193227),(1316,1089990971155439762),(1317,1040450275608486035),(1319,12618090910408166268950),(1320,8966090515553747280019),(1321,576949579437753854169768378502),(1329,1040432681274695830),(1330,1026919682966675598),(1332,3947873474142919671822),(1334,1040455773166624934),(1338,15369437304),(1339,1062978720112394410),(1341,9187577558973266985127),(1343,128107534688406),(1344,136905573990589),(1345,599232499923529774631753007250),(1348,1121528813870399654),(1349,277328795044833386145847509058),(1353,1548457),(1355,1035947225669755014),(1359,13824811023),(1362,12322888959833724805134),(1363,111225898279992691517685777),(1364,13825064987),(1365,16107044891),(1368,8412526042313250930856),(1370,1085496168627437740),(1371,1094503917571063974),(1373,9150670557278186635437),(1375,8892375604000108069040),(1376,136123913954110099019494177768791812939782),(1378,1121521663957368967),(1380,8744783630964809621698),(1384,8486321992267675230262),(1385,14832845001),(1386,972895731106365586),(1387,1040445325188653191),(1388,96768768532615),(1390,75264561576132708304060583),(1391,132506856513737),(1392,8892357585203820658882),(1395,62569069330520607659778214),(1396,9039931532845224943810),(1398,1630362445917470767),(1399,1121528813668868272),(1402,136901480038566),(1403,118761685573767),(1406,1103483076057931942),(1407,1121515068900958358),(1413,96768768655499),(1414,1089972277175812262),(1417,1269895),(1421,13208386729564038815782),(1422,128106460790951),(1424,103366375415984),(1426,9187577552374452469943),(1428,40047760303843396544525760412719300802),(1429,7896035226496384778374),(1431,13208337187767973437478),(1433,73148498417721920294600872),(1435,16175112368),(1438,614091105974070521880817033383),(1439,101167351849095),(1440,130303940485286),(1441,75264635363083714307678375),(1442,75264635363083714307678358),(1444,1121530463808970936),(1446,1121523862846480534),(1449,1116991675178483832),(1450,16309338339),(1453,100065961238662),(1464,1026919682631073959),(1465,8412526040113757872262),(1466,134706416476340),(1468,136354072559709),(1473,977390530680995974),(1474,1121515614361501830),(1476,968375087236792467),(1481,98967590600728),(1484,8486430115490425069607),(1485,1785883),(1487,1878129691500888111),(1490,14361747479),(1491,1053942371987087403),(1492,8633868956249298886791),(1493,14362787863),(1496,128649974374415),(1497,128646014918671),(1498,8486331036854822174771),(1503,16711983320),(1512,14362001435),(1514,136905506881717),(1518,132503299317935),(1519,1049465169229701263),(1520,8412706208291061620930),(1521,96768768688143),(1523,1292596319000911898),(1527,9187564044322940010673),(1529,117653515919375),(1530,30225580708309479234822183),(1533,3154345999),(1534,1558308699096408093),(1537,131956025983003),(1538,481935193209544718),(1541,1121528813870317752),(1543,15571148995),(1545,126456924520550),(1547,1080962878159519856),(1548,594245071879327059109264850984),(1549,1945625415553613884),(1550,1121529913448792245),(1551,132506721910957),(1553,1414266638140637231),(1555,1080992560945946667),(1556,1080977165501472815),(1557,157235464609809),(1559,14352080346988189212690),(1560,131944684052507),(1562,981883686357368922),(1565,1288077325338099727),(1566,616566986015765835073474543799),(1568,1089975026022015142),(1571,6789212565475876470904),(1572,3800425643785433849870),(1575,111606604980246),(1577,596757829619378413292138127536),(1581,75264598469620855723155623),(1583,1121529363692970134),(1589,1040450275608486038),(1593,8486349051803691532462),(1594,8412692695292820635790),(1595,69823878775441777262977166),(1598,1121529913448792243),(1600,1121528813870317751),(1601,9187582062569740214446),(1602,1121524412602286249),(1603,75264561576132708304085172),(1604,15771320344),(1605,1035937327380496551),(1610,14020579400460645400600),(1612,66196326490279354777616518),(1617,47831574618137),(1620,75264524660127115456823479),(1622,1080992556718088235),(1626,8117553796209653702795),(1636,157236001480729),(1638,157246270652528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2208913 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac4448a690f21 0x92c2a08aec80e7 0x1fd42ce881d11aa 0x1ada03fc42102c6) (w 0x1fe03f876b1892 0x1d4435580a9024d 0x6dc54f807300fe 0x257c00b81d513b6)) (q (w 0x10bc0fa83c300d6 0xa6400484df0a72 0x2cca035c0410482 0x32044ca895f0406) (w 0x47c19e40738482 0x11c422b82570276 0xd641e381430cea 0x1cc1ed83d700d6))) (q (q (w 0x14e421781f50082 0x106030800909be 0x19d41e385631159 0x1ae5778359125e) (w 0x4d4037803f1969 0x265458688d10732 0x6ca01fc24113b6 0x1fe0a08b0b00de)) (q (w 0x2263638ca30d55 0x1ad40f589270d9d 0x2eac12a8089010a 0x117c0ca815b06e6) (w 0xe6429684d11502 0xbe402a83f506c2 0xfc03f80051626 0x107414683711562)))) (q (q (q (w 0x7d429c856315c2 0x1ac577800909be 0xfe0308041039a 0x6cc1a180571549) (w 0x27f44ca405582ea 0x17ac02a814113b6 0xa6c22f84450c46 0x1cc460989010842)) (q (w 0xa140ec87350e86 0x7d429c803f0016 0x734035800909be 0x63201fc0610082) (w 0x226c05b831113ee 0x105c10084db044e 0x2ac455a8ba90836 0x9044ed83df1882))) (q (q (w 0xf5c0e681f50a72 0x73420d817480ab 0x2ea448281e680ff 0x15403f81410016) (w 0x7d429c803f07b6 0x734030800909be 0x23f4098403f8082 0x20044b88563157e)) (q (w 0x11c422b8137181e 0x734577806b007e 0x14e421780610082 0x2b5201fc00909be) (w 0x4e40378971001a 0x12ec0d681b1085e 0x25dc55885670732 0xc5455f88fd06e2))))) (q (q (q (q (w 0x203c4978c0f09ba 0x2cdc577847108f2 0x23bc20d85308083 0x14ec423825f0412) (w 0x15600484df007e 0x18612282431561 0x6c401281f50281 0x2cdc0308055035a)) (q (w 0x15600484df0082 0x1860d68bdf0361 0x15425d816909b2 0x2426f80410a76) (w 0xff432d4041807e 0x17a411b86c70ea6 0xc2c5d580f50b0a 0x140068a9f016a))) (q (q (w 0xd641ad82d505ee 0x136c4078a770686 0xfc00484df0976 0x14ea02ac0410532) (w 0x2426f8055007e 0x1d4c1b3818680ab 0xff4075407f8ea2 0x2e4c1b380858152)) (q (w 0x1ca044cc350c1e 0x8740fe8bab0786 0x180c3f380f28117 0x7d41b380d90116) (w 0x29da045c19709be 0x1ddc0ad82d50976 0x3b406689271206 0x22c36586af04b2)))) (q (q (q (w 0x1b3c43880848117 0x22c14d86b50eea 0x5ba042ca9f09be 0x1aac1fe83670152) (w 0x22404286c70ea6 0x952042c4df03ea 0x7d40cb80851666 0x7b4595408589be)) (q (w 0x234459f806f001a 0x73455888470082 0xfc44580850532 0x14ea042c4df03ea) (w 0x5414984db0972 0x265405b83db0836 0x31041048227026a 0x211c5ee8aef0082))) (q (q (w 0x5601f888b039a 0x1b2437c881f1361 0x22b404240898ec6 0x14c400a8519073e) (w 0x2426f8c8100e6 0x1732045c3030482 0x1dd44af8447039a 0x3b645f853a8157)) (q (w 0x87c27180ab08e2 0x46c04583c30836 0x1c84120830315ea 0x187c05e88bb03aa) (w 0x16042c1881d0bfa 0x1abc66482590152 0x137c39c87730d96 0xfc0048b9b0746)))))) (q (q (q (q (q (w 0x22c44580ec8157 0x2426f803f0482 0x1152076c471181e 0xf0c14a8977136a) (w 0x191c2fe8a4f043a 0x2eac3dc85810b06 0xd9c1d1847101da 0x251436741198012)) (q (w 0xd9c1d1807f0536 0xfdc16a821280ff 0xa5403f88ad0c5e 0x17f4527821d0786) (w 0x1ee42c085831096 0x2401f83670232 0x25140ea881a80ff 0x2a4120869d044e))) (q (q (w 0xd9c03f80a31756 0x1fe00483a30156 0x754044805d0801 0xc0c04582270836) (w 0x1d9c34682550482 0x2652055c07f007e 0x270208cc24109e6 0x340ed88ff108e)) (q (w 0x24145708053000e 0x14c42388399070e 0x27c45df81d90a66 0x3c570400787ae) (w 0xcb45cc400f83b2 0x14e41385e90346 0x56c02985850fe5 0x2b1414c8055153e)))) (q (q (q (w 0x22b41a182b90082 0x25dc007839712b6 0x1c121826716ea 0x2efc4f882950232) (w 0x2ac1eb83bf077a 0x1e00484df007e 0x212c1278543041d 0x3640788581103a)) (q (w 0x2d4562805502b6 0x2654296853109aa 0xa441cb839912b6 0x242c0488389070e) (w 0x2426f803f06c2 0x152029c0070146 0x10bc21c82670946 0x25dc4ee8533040e))) (q (q (w 0x27c415c84711902 0x137c4a483b903ea 0x22c12a40ab8012 0x2ae03f80ab0117) (w 0x90418180ed1769 0x2ac1eb82550112 0x1fc01f8197153e 0x4dc00a80848113)) (q (w 0x2426f89db1882 0x560e680410482 0xae400a83d70771 0x9044ed8c41026e) (w 0x2b6459b8aef0082 0x137c0448299039a 0x5602980070012 0x104007839f1329))))) (q (q (q (q (w 0x22b41ac8059039a 0x23bc02a4041807e 0xdc4298801304ce 0x280417d82930092) (w 0x2d4006806d067a 0x25240fa804100e6 0x2b4c33a8053000e 0x22b44f6842d007e)) (q (w 0x137c00a835900b2 0x4e03f808b0012 0x3b415d83fd189d 0xf5c1ee86c904aa) (w 0x541ac86750026 0x1e03f80070146 0x8240208b7508dd 0x32044ca8073108e))) (q (q (w 0x137c4f881f50482 0xd5a009c3d70012 0x964009872117ce 0x1b2c3b186af019a) (w 0x2403f80070e72 0x1ef42244007807e 0x562aa8c168027 0x1de201fc05f01e9)) (q (w 0x1b4c34b875d037e 0xc406040418aaa 0x9c0ac40498462 0x14e3f3803e804f) (w 0x2dd202ac9af0659 0x1ce4bb8c0b040e 0x6dc0de88db0531 0x216051803e80ff)))) (q (q (q (w 0x22611e8afd0a61 0x46c3f380850451 0x19c55385a50c86 0x22e0f18b88810b) (w 0x2872055c0b11101 0x3b6299853108f6 0x3ca08cc8550659 0x2bf45a4411f819a)) (q (w 0x3405b4127847a 0xdfc49d4131800a 0x3bc3f382ce8273 0x5865fa82188287) (w 0x6820b7c9bb0035 0x20e4177417197ea 0x63600689b2830f 0x1eba0cac16305e9))) (q (q (w 0x1a408241af837a 0x6fe4c38340820b 0xd8a094c12901dd 0x212c127822b02ca) (w 0xa7414b83fb103a 0x264448181330b02 0x4ce16d80cf00be 0xa620e0c6090455)) (q (w 0x46401f41d78342 0x6b414c411980be 0x79e2388c0e83b7 0x8da0f5c0d90455) (w 0x17f42f4821f05ae 0x160c2c2829d052e 0x7d602f80f50232 0x7f614d80a90231))))))) (q (q (q (q (q (q (w 0x84e06c81c10fe5 0x2ea10bc05d01e5 0xb650f802d000a 0x87205dc3dd0905) (w 0x61c2a3421d8c02 0x4bc585806e830f 0x3fc24b422b910e 0x282429940ff81f6)) (q (w 0x90c60e42318452 0x98e46682f084c3 0x61e2558555030d 0x3460d880d10359) (w 0x195213dc5eb02a9 0x30ac36142858592 0x32b40d142978d0e 0xc0417142b98342))) (q (q (w 0x3c42bb80c48577 0x2061b780830102 0xa6c041c37702a9 0xb5e27f8336818b) (w 0x26ec388815b1945 0xaa4152876d025a 0x1ae436982a7059a 0x2eac32d42a7882e)) (q (w 0x4b43bc89950072 0xa9c1498563073e 0x1d1c1fb8417061e 0x4b201cc2d50f0e) (w 0x2aac1e4876d07ae 0xa5401c841d0786 0x1c4c3ae833d067e 0x1a5c35c805d00be)))) (q (q (q (w 0x39201cc0570686 0x1e2153c09d071e 0x306402380310296 0x39412d825d013a) (w 0x1e14379874501d2 0x11e12c80e88063 0x5943cc40798da6 0x1e41fe87790a72)) (q (w 0x1a5c369804f0196 0x3cc2c0857b0076 0x1a5c01c80cb009e 0xafc433403b8da6) (w 0x2a406140798586 0x256c20e876d0786 0x2a41e280c28197 0x27412c80e68553))) (q (q (w 0x1ae436980e787fe 0xe407985810af6 0xc14f879285c7 0x30c299809908ee) (w 0x1de403b822d0ac6 0x28c0ff8031113e 0x256c1eb83bf07ee 0x1d1c379876d079e)) (q (w 0x1b4c34b83430f0e 0x15ec01d851d0d72 0x160c2bc85811096 0x175c07985850ae6) (w 0x240c14a827f0c0a 0xb8c2c685ef069e 0xe43c28745025a 0x11dc2b180ca8007))))) (q (q (q (q (w 0x8b44a285330ef2 0x30c06083c3074a 0x30605487870e8e 0x1dc072854301c5) (w 0xc6c2ac80990182 0xc844818003053a 0x163442085ef069e 0xd0c3c286f30e8a)) (q (w 0xec35c86d30d2e 0x15e42c0884b0af6 0x3cc2c285e90b06 0xe09682e30072) (w 0xfdc2b181ff0ef1 0xaf403c876d12b6 0x212c1a187870e8e 0x11a01dc0f30b02))) (q (q (w 0xec0018305060e 0xe407985810af6 0xe09686b90da6 0x172c017809d0551) (w 0xee2f685f10ab2 0x11e12d825d0abd 0x4a2001caab0005 0x10843cf40c18152)) (q (w 0x2b4c1f0853705ce 0x28ac3ae8323088a 0xc0416a845f0902 0x238456940cb8f26) (w 0x11dc06540e38512 0x160c30f800301c6 0x107401c8aab01e6 0x32e09683dd0686)))) (q (q (q (w 0x109c24481210081 0x174c31386170292 0xf241e183c50b1a 0x1e1c3a387850e8a) (w 0x256c1eb817a8083 0x137c020876d01c7 0x1e4c28e87870e8e 0x189c21081488083)) (q (w 0xf141b3858d05ce 0x1db405483c90252 0xc8c020879f01c6 0x1e143a28321068e) (w 0x1a5c1a187870e8e 0xc04096851d0d72 0x3cc2c1861f0006 0x1e4c06580391556))) (q (q (w 0xec1b489448083 0x30a01dc079069e 0x274153838d00ee 0x1534617804680ef) (w 0x30c24581450132 0xb1c2248445113e 0x1dc54582c50586 0xee41de82950146)) (q (w 0x83c06d836109be 0xf5c4ac83f709fa 0xb9401d876d12b6 0x1d143c980410576) (w 0xd0c3c387850de6 0x4b435c86d30d2e 0x212c2bd80030602 0x187c2bc85811072)))))) (q (q (q (q (q (w 0xe455580f30b06 0x208c3b640418196 0xd0c1a380790eba 0x208c01d876c80ef) (w 0x1bcc3a2875d0576 0x1b4c34b83430f0a 0xc18082d50d72 0x160c2bc85811096)) (q (w 0x10401c8aab01e6 0x1e7c21482b68077 0x63c00c802f0042 0x1bcc1f0836306ce) (w 0x2a419086d30f0a 0x4843bc40198eda 0xf2409483c30032 0x1e1c3a3876d0152))) (q (q (w 0x306200cc0f30b06 0x30c02881450136 0x18141e78031113e 0x294017802104fe) (w 0x83c3cf836b06ca 0xfdc2b18779006e 0xc8c00c83a312b6 0x10403b803b0642)) (q (w 0x1e1437987450196 0x1a5c1a187870e8e 0x4b428e86b90da6 0x15ec001830105aa) (w 0x160c2bc85811096 0x2aac07985850ae6 0x39c2e540198072 0x1e143a280770043)))) (q (q (q (w 0xb5435c86d30d2e 0x16042bd80030602 0x178401c8aab01e6 0x1d141a380208063) (w 0x16042bd86d30f0a 0x11a010c03901e6 0x122c040854d028a 0x137c3bc8427041e)) (q (w 0xfdc06d856309fa 0x1db44ad83d712b2 0xafc03c8449088a 0xaf413e82c50586) (w 0xc43c98021069e 0x177c2c985ad0bda 0x1d1c3c286f30bc2 0x1b4c34b83430f0e))) (q (q (w 0xc180812d0d72 0x187c2c088391096 0xe455580f30b06 0x1de417087988043) (w 0xaf406d85630a6a 0xfdc072809d1516 0x1e143a2895b07ae 0x4b435c87870e8e)) (q (w 0x3cc2c0857b0602 0x1b4c02780391556 0xd0c01080190d2e 0xf1410f40318006) (w 0x2a403c8a8b054e 0x1e143a280310eda 0x15ec00183010d72 0x3cc2c185fd0b02))))) (q (q (q (q (w 0x6402780391556 0xc634b86d30042 0xb7c3bc85390f31 0xc018803b85ba) (w 0x302018c0210032 0xa9c19c876d052a 0xec3ae8a8b1046 0x64027803100ee)) (q (w 0x3cc2c0857b0042 0xc16a83011556 0xe434b86d30d72 0xe1a187850e8a) (w 0x212c41c836d049d 0x9643f98581103a 0x17d200cc5350f32 0xb02010c0b10166))) (q (q (w 0x81c44282270146 0x8ec53d813c8063 0x4c41eb89ba8073 0x160c30f844708be) (w 0xe44f18031044e 0x3408d87930476 0x1f8c4704031827a 0xa6c22f82950eba)) (q (w 0x187c3b684470896 0xb0401885830042 0x28c13481a90da6 0x14544f182270412) (w 0x4f41208c871686 0x1e7c21087870e8e 0x1e6429d811b0f26 0xe613184968063)))) (q (q (q (w 0xee08d81c30341 0xbd2020c1930985 0x207c05e404783ba 0x1460ee8357009f) (w 0x14bc08782d30905 0x243d14077990e 0x1e62aa85530f3e 0x1a12040c05d074d)) (q (w 0x106c19f40998f56 0x14c41cc83868137 0x2e14298409d9492 0x2c60518308814b) (w 0x3d2060c0a30501 0x2a7c14140cb8152 0x39633a873081b7 0x3ca073c90509ad))) (q (q (w 0x2d22000c0d90002 0x27ea094c23d0a22 0x8f40f2851103c2 0x52629381e0827b) (w 0x11720c7c1e70e8d 0x2e0c04d41e1869a 0x280c1ec8a52840f 0x4dc0d4820702de)) (q (w 0x278a11ec01b0052 0x89c5a28a6309e2 0x96e00d82410452 0x5542b482c10d8d) (w 0x22aa12ec25b0146 0x62097cab1025e 0x1de460186d307fa 0x15c14040198a6e)))))))) (q (q (q (q (q (q (q (w 0x4f409788d104c7 0x222c29a85370c66 0x90413482390146 0x824643412f8036) (w 0x9a40978c411686 0x4be00d82410472 0x9dc0b78a970fc5 0x904445855b14a6)) (q (w 0x3264515413d8036 0x2e24103816f047a 0x6a46438515027a 0x88c09b8b43034a) (w 0x6c120888b0052 0xac103413d8392 0x8c08242078136 0x80c03b8873040e))) (q (q (w 0x2bd4586808f0112 0x1de00d8241027a 0x2d0c0d4851114c9 0x71403b83e515ea) (w 0x96c12e812f0392 0x6c120888b0a3a 0x9d413b834080ef 0xd04186833e820b)) (q (w 0x1a3c4d68680825f 0x160402e881d0d2a 0x46c05183af0506 0x4f614c85370a6a) (w 0x265429784510135 0xa0a103c01b0482 0x31dc14a808317e6 0xa641e1839d0136)))) (q (q (q (w 0x133c66640838146 0xb240aa86390ad2 0xa4c1cc898b047b 0x114419f812f0686) (w 0x20c0b7845f08ee 0x222c0db801d040e 0x88c08d801b0482 0xb043694083820a)) (q (w 0x133c61880f0820b 0x55431c8569020a 0xcfc1a182990592 0x3c60b7845f08a2) (w 0x19fc3408cad124d 0x14d409e81bd0fee 0xf6c103809b0a32 0x9a422082530532))) (q (q (w 0x90404180a301e2 0x334184409b8036 0x146402e8018820b 0x26c1ed82070d2e) (w 0x6c051829901e2 0x1d603a895e8033 0x90404182690032 0x81a00cc2230036)) (q (w 0x43c09f801b1906 0x31ca00cc0290032 0x1d6111824100ea 0x4c44118ae91315) (w 0x340218b85014a 0x904445806d0022 0x82403a40838052 0x9040418c7314f6))))) (q (q (q (q (w 0x6600d80190446 0x1f8a027c04f0581 0xf6c0058b3f0056 0x222c4428995014a) (w 0x2bd4047800b8482 0x6a00cc0190036 0xae2005c08f0016 0x167203ac19d1766)) (q (w 0x2bfa047c075173e 0x32a04dc01b07ae 0x1a0434e86c900ba 0x1a340de808e8197) (w 0x30ec0d140f18eda 0x170c2e288270ad2 0x23c6568c310492 0x70c03a408f81e2))) (q (q (w 0x23c12989db036e 0x89c0ea811b0532 0x90400c82290136 0xd0c11e40758036) (w 0x23e22f845110be 0x30c4134825306a9 0x75414c808f036e 0x278c62f813b0136)) (q (w 0x8a403a82270a6a 0x6600d82410032 0x68408d85351619 0x16140b188270eb6) (w 0x2aa454f811f074e 0x30a400d82410d8e 0x1d603b82990032 0x2aa454f8689023d)))) (q (q (q (w 0x90413482530d8e 0x23c0e98074811f 0xa6400c801b03aa 0x46c06d407580ee) (w 0x1d41138af50146 0x6400d82411852 0x22c200cc0770532 0x8fc086810f029e)) (q (w 0x276c0ab8c7c80eb 0x43c586810d04be 0x1de11f807515ea 0x4b2047c5550eb9) (w 0x6203bc01900ee 0x114452040db825a 0x1de41c883fd1302 0x89c29c85350106))) (q (q (w 0x7543cc8af512be 0x207442580bd1126 0xa6402e80f30b02 0xc4a041c6970482) (w 0x1e643bc858107fa 0x13f429a853701e6 0x234453d8c8700ae 0x714134823915ce)) (q (w 0x1b4c55582590106 0x20e3a382410226 0x294c43082cb1375 0x6940d4833f0042) (w 0xc44ed80df03f6 0x14441048515044e 0x2d0c09b81350406 0x863a382411116)))))) (q (q (q (q (q (w 0x8a40ea80a3009d 0x24f2018c24115ea 0x14bc53d890d08a2 0xc40108c83132a) (w 0x1b4c3a382411116 0x1dc3ae8083182e 0xb4c4bf402181b6 0x7945ea826115ea)) (q (w 0x642aa802080ef 0x1df2010c0070033 0x154c34d8c23064a 0x2d4a041c5350a6e) (w 0x89411d82671352 0x207461180bd03aa 0x1b5c02e811f0b02 0x36e1ac85530d36))) (q (q (w 0x36a078c55316a5 0x8a2010c0190042 0x6c1208af50016 0x1354541400b8042) (w 0x7941018b4d1692 0x86120822303c6 0x22e405b83b510bd 0x28ba06dc2411116)) (q (w 0x1b4087c33d0936 0x22e44c680db001a 0x63c6408b490a2a 0x89c00e8bef0052) (w 0x90444584c70042 0x8245a4895e8043 0x90401089db0402 0xa40c58b728043)))) (q (q (q (w 0xb206dc22712be 0x2cfc29a853706a6 0x64c50f801709b6 0x36c6238c1f0316) (w 0x904445851d13b6 0x5c0e78b70802f 0x5e01082411116 0x168c2b4811f0195)) (q (w 0x15c08740218342 0x322c50984d70042 0x20c49e891b0c6e 0xd6408d8299036e) (w 0x24f2016c0170036 0xd64016871f0c6e 0x6414c800b002e 0x202005c0190606))) (q (q (w 0x154c3b04017819a 0x257a040c01b005b 0x224c0ea875b1952 0x47c2c0881d0542) (w 0x1b1c1818aa9153e 0xa6400c80810482 0x2e00587570e62 0x20e18487f106a9)) (q (w 0x9045ee80b1044d 0x6400d8aa90016 0xfd4287853a8163 0x10c4ca80ed14ee) (w 0x106c1ad8419031a 0x234426d806f120a 0x2c45588193030a 0x1b1c1818031026a))))) (q (q (q (q (w 0x6c12089db0472 0x6400581cd166e 0x1c04040b18e62 0x22b2040c0b10032) (w 0x12140e583ef111a 0x18dc09b84bb0c5e 0xd6438f887509b6 0x8ec11f8ab10482)) (q (w 0x2ca2058c1cd166e 0x1214144888d059a 0x1c7c59b84b9164a 0x14ea065c35909b6) (w 0x103c03589950292 0x2f7410480cb0c66 0x136c0c983031562 0x8e41ac871f01ca))) (q (q (w 0x2cdc04080b1108e 0x2e00c800b039a 0x2b8200cc47f157d 0x27ca035c293111a) (w 0xa2c5774081851a 0x32e008818c8163 0x23d204ccb370131 0x7644aa405980b2)) (q (w 0x3965df89ea81b7 0x642087c2890a25 0x244049413186b2 0x4d614381668127) (w 0x217a076c27901d9 0x2efc501413b800a 0x4fe0ec817a827b 0x13640a4c44f094d)))) (q (q (q (w 0x12ec385804314ee 0x53e0e38169035a 0x43a0abc5570751 0xa3c09a410f8522) (w 0x59e2a982d6826b 0x8aa0b4c1cd0531 0x11c4508416f8392 0x47c066892482f7)) (q (w 0x6a0c7c067031b 0x9640c741918aa6 0xa640c886d7116e 0x4c664418f8016) (w 0x88453f87710536 0x6b442386bd0236 0x1e5c20781890082 0x6456f89cb08be))) (q (q (w 0x1d3c36b8563157e 0x2cdc20284030016 0x6c096818f039a 0x4e29c801b0aa6) (w 0xa6c0fe842b10cd 0xdcc035401980be 0x6425f83f50ee2 0x1e5c20780cb0086)) (q (w 0x6c409b8b3d00de 0x214c0ad8317035a 0x2074611824f0e2e 0x96408f80cd0b02) (w 0x1a6c02f85390606 0x2c19086bd0dae 0x1e3c00d812d0026 0x4e00d85530e9e))))))) (q (q (q (q (q (q (w 0x1b5c3be86bf0f39 0x2de40c1879c8033 0x10636b869b0efa 0x4c005806b8aa6) (w 0xd9c07540cb8036 0x1af43b88b790152 0x154c3be40a98aa6 0x19c0dd829881d7)) (q (w 0x14f4272406780ae 0x191c253820f083e 0x84c2c082d51096 0xd8414c80d912de) (w 0x42c1d0814f02d6 0x76448280ab013e 0x106403380a913ca 0x1e428b84db0836))) (q (q (w 0x32c29a84bb1576 0x2c0898115039e 0x4c00d80eb025a 0x3a402681fe80cf) (w 0x1b5c5bc8613019e 0xeac038815b0aa6 0x3740758321032e 0x3d42c0884b0af6)) (q (w 0x2514270854c809b 0x154c36b8b79017a 0x13414c8b3d0952 0x160440e884b1072) (w 0x46c05180b301ea 0x94c1008205044e 0x4c075800b1642 0x3c411d808b022e)))) (q (q (q (w 0x6c09680670606 0x209c4ae80bc809b 0x26c42c08585103a 0x73414c85530dae) (w 0x8ec00980eb036e 0x6c096830301e2 0x1aa026c04d00ce 0x2c02680790a6a)) (q (w 0x1a6a026c0130036 0x212c5fe40678aa6 0x26c429a858100f2 0x154c36b87710082) (w 0x17c026801301d6 0x4e005801b00ce 0x29d46238b710449 0x6e00982410a3a))) (q (q (w 0x2aaa020c0bf0015 0xfd43bc404d8aaa 0x1db4046809503ea 0xf0c1eb8417170a) (w 0x1e1400982410016 0x1ae05186970de6 0x1f403d805b1581 0x4dc0ef81b70f26)) (q (w 0x824641807904d2 0x1d1400d81ef1076 0x15cc35c86f30f0a 0xa4035899500ea) (w 0x2f40ea82270062 0xb541208581103a 0x1042c285e9046e 0xc005869700be))))) (q (q (q (q (w 0x75a02dc0130aaa 0x1e62038c1b7038a 0x1e4c223848f0a6a 0x4c120813715ba) (w 0x46c001800b046e 0x257c0a48c2680f7 0x276c0c9807b0532 0x117c02d811300e2)) (q (w 0x89c014806b0a66 0x46c03a81d502b6 0x96401880bd049e 0x17a411b82d5009a) (w 0x161440e861f104e 0x17c02085810b06 0x90400580030d2e 0x1b4a018c5550026))) (q (q (w 0xc601880418aaa 0x1b22026c04f0d9d 0x13602680c5009e 0x16e00583930d19) (w 0x31434988890b11 0xf0c005803100b6 0x278a02dc01307ae 0x28c113822918b6)) (q (w 0x16e009824100b6 0x4f424180771909 0x2c190835f05a2 0x1ae00982410a66) (w 0x2b4a038cc850025 0x1dc03884830a6e 0x107400982410a66 0xd2035c05b00d6)))) (q (q (q (w 0x15a43eb80a3165e 0x55417882270236 0xc464382030112 0x14cc22f89950016) (w 0x16c03580130482 0x2f44060809a806b 0x16e005805f0b12 0x334035c2590105)) (q (w 0x90402d80718d02 0xd60098031006a 0x9043698aab00d5 0x190a02dc0130062) (w 0x28c22f8aa700a6 0x76404d853300fe 0x4c120800b07ae 0x1ae02d80350062))) (q (q (w 0x4c12080c114c5 0x46c118845a80eb 0x6f4042802108be 0x1ac02f80750532) (w 0x4c01882410642 0x2c02d8349006a 0x4c018824100e2 0xc60c5817a8043)) (q (w 0x3204094890f0bf1 0xc84113801d17de 0x6c00982410016 0xd601081cf03a2) (w 0x106c482850f1329 0x7b400d819309b6 0x211c28e8a7517ba 0x4c1208021039a)))))) (q (q (q (q (q (w 0x11bc1ad80ec80b7 0x89c5c280b701c6 0x1bc008800d00b6 0x734058823902de) (w 0x147453a800b0642 0x4c1208b3f0042 0xd40f38c3c80b7 0x147453a801d17de)) (q (w 0x840e680130482 0xf0c1eb804c803b 0x28c11181270112 0x6c00980070016) (w 0x75401081d1039e 0xec114401d803a 0x73414c8a9f003a 0x9040058321036e))) (q (q (w 0x2e0108013000e 0x614010805b0e15 0x76009800b13b6 0x276c10083cd04bd) (w 0xd600980210016 0xd420d88851329 0x90445a8b3303d2 0x276c100825f003a)) (q (w 0x62c010800b0026 0x276c010820104be 0xc201ac0130016 0x106c26e403183ce) (w 0x4c00580211376 0x3447781728077 0x6c44ca80a50836 0x287c00d805b0412)))) (q (q (q (w 0x276c010803b08fa 0x89c11280290016 0x6e0098241006a 0x6c086801d12bd) (w 0x2c4ed80350062 0x2e00982410042 0x4e35780a70e41 0x107200dc04305f9)) (q (w 0x95200ec05907aa 0xd8410f40218016 0x22e42828a368053 0x149c27d4031854a) (w 0xee1e38120806b 0x8d2026c1dd03e5 0x12b43ce405b8a6a 0x119423186fb0e9a))) (q (q (w 0x133c266843308c2 0x1be16d823680d7 0x102038c5b70581 0x10c0ac4075800e) (w 0x10e3ef8823067e 0xda00fc01f0889 0x2b4439340778a6e 0x1f60d388ee80f7)) (q (w 0x1b5a03fc1f10b81 0x1942041c5530012 0xce4021804b0f86 0x265a025c037055e) (w 0xdc02588b90f56 0x11f451d8532810b 0x22e07080da8113 0xc7a01ac03508a9))))) (q (q (q (q (w 0x1ba00dc01b0676 0x8cc3f2406f80be 0x5a046c0a70662 0x47c2c2882702e2) (w 0x1cac1ab86ba802f 0x1e416787e70016 0x2c7419f40798daa 0x26e26e80958366)) (q (w 0x27e35e84ff065d 0x27c052c53500f1 0xbac41186b5013f 0x1acc35488f70786) (w 0x19fa054c6ab07ae 0x52c0bb81090372 0x132c24a81f90a12 0x12ac1978157064e))) (q (q (w 0x1ac4353869f08c2 0x233416486390786 0x1af435b855305e2 0x1ae2055c2d507ae) (w 0xf5c18880ab00b2 0x1aac06f88f707aa 0x1ad41e886b30d52 0x14dc3f986ae8157)) (q (w 0x1aac06f833d00ae 0x1f9c1e886b30d52 0xf5c35e8553059e 0x19a44b340ab8156) (w 0x37c2ab82f10fae 0xf4435986a90d56 0x1bd2058c3d70d7a 0x151c24981f702f2)))) (q (q (q (w 0x195433288cd0a3e 0xcac16482f1071e 0x13fc2a982ad02ce 0x1a9c34f80590952) (w 0x1ad421086bd05fe 0x6dc0cc81da8167 0x5f408d82bf00d6 0x111c4b3849102b6)) (q (w 0x1f5c466801f0072 0x140c28082d50c72 0xcbc05882c905e2 0x2cc35c855708c2) (w 0x1ad405580790842 0xf541e183a30d62 0x23dc17f83d70d7a 0x1acc35486ab01be))) (q (q (w 0x5a200fc6b707a2 0x314c0db86b70fea 0xb3c41b8c7700ae 0x37c00f882305d2) (w 0x1aa447b86ab07a2 0x107c496406b8d66 0x233403586b9010e 0xabc35b83d705e2)) (q (w 0x37c00f882305aa 0x1acc35486ab07a2 0x1ae2a986bc803f 0x4c200fc3d7003e) (w 0x2a435c4087826a 0x7c1758823010e 0x23dc1eb86ab01be 0x7e1e886b30d52))))))))) (q (q (q (q (q (q (q (q (w 0xf5c35a83c3013d 0x4d425c801c810f 0xf5c04386b9120a 0xf4435986a911ee) (w 0x154c142851e803b 0xf0c29a807909fe 0x20422f83d70d7a 0x20635986a911ee)) (q (w 0x157c1b2859113b1 0x21e27f818108da 0x21c0b383fd0d39 0x1ac4353869f03ee) (w 0x5342ab82ed0c92 0x11b42e9807e810f 0x15242a383f9096a 0x1ac4353869f010e))) (q (q (w 0x1924164866509fe 0x11ac0a6855705da 0xb2432a851f1912 0xf0c03c84ff055a) (w 0x1acc35488f705fe 0x155c00e84410912 0x20435c83d70d7a 0x2c352401d8a6a)) (q (w 0x1ae425480e680ff 0x147c0c3854708be 0x1e2040c6a90d66 0x20427f80878a6e) (w 0xf5c35e83d10786 0x1adc16486650caa 0x1af42a987ff003a 0x17c602408187ae)))) (q (q (q (w 0x204357867f0d3a 0x7600e86b7003e 0x7e1fb87ff0a91 0x1aac34e8c2b0cfd) (w 0x1f9c332801f115a 0x154c00e82cf0592 0xdd4045401f8d7a 0x206456841d15c2)) (q (w 0xd6402c896300b5 0x1e40408537006e 0x7435e801f09fe 0x1a8202cc6b30d52) (w 0xa24018ca510062 0xdc1ac87df00b2 0x13fc03c80810a6e 0x7435486b3003e))) (q (q (w 0xc6434e401f8d7a 0xbbc2b586651096 0x1e435782cf0592 0x204045800706e6) (w 0x1aa4359895b15c2 0x27c201bc01f003a 0x1acc01b813f00ee 0x27c201bc01f003a)) (q (w 0x1aa435982890062 0x1a8c1bd807e8063 0x1b202cc05700d2 0x6dc19e8059039a) (w 0x3e149800f1402 0xc401d80070d6a 0x1aa41ac801d0fbe 0x16600f86b3006e))))) (q (q (q (q (w 0x14c40b68b550141 0x1641cb839f1252 0x7c00e8037115a 0x2e4c2b683e280b3) (w 0x2c1b886a50282 0x14c40518295045a 0xe5c1cf89290772 0x22445687df0d6a)) (q (w 0x117c007801d06b2 0xc401d805901ca 0x22b41ac87df000e 0x1acc35a801f006e) (w 0x10a007c01d0d52 0x21200fc359055e 0x95c4e340318f4a 0x10741dc83970062))) (q (q (w 0x19fc02f81528063 0x12c4f686bd0aa6 0xaac2b1869d0d5e 0x1aac359841d0062) (w 0x1aa400e800f003e 0x2c02686a48063 0xde34e86bd00f2 0x306a01dc27b0651)) (q (w 0x1a741fe805304b2 0x1aa4007801f0d56 0x1c051801d0cfe 0x25dc03984fd1252) (w 0xde00e800f006e 0x302c544822115a9 0xe4c33f4043877a 0xef400f86ab0146)))) (q (q (q (w 0x241401b86af06e6 0x7400786a90062 0x10c35e85530d66 0xd6c00f842f0126) (w 0xdcc1de835d0ac6 0xc448280370d5e 0x3c00e86b30d52 0xde01b86af0a72)) (q (w 0x1adc29b803b0d5d 0xa5429a85530d56 0x263c1ba86bd0772 0xc41a18905006e) (w 0x1aa4359800f003e 0x15401f400f803a 0x33c357401f80be 0x1aac045858906fa))) (q (q (w 0x28c2aa81428063 0x33442b8295077e 0x1a7433f834900be 0x3c35c801d0d56) (w 0x155412c8354806f 0x10e03c803b83ba 0x2c352800f0d72 0x3252025c69d019a)) (q (w 0x96416486650a6a 0xfdc34e804b0aaa 0x3c35c801d083a 0x1ae408780428097) (w 0x33406f800b0d4a 0x3c01b804b0d3a 0x28d2021c6b30d52 0x1e42c1822d0aca)))))) (q (q (q (q (q (w 0xdcc1ba83ad013a 0x292c635898b0146 0xdc02580df0086 0x1a9400e86a90d66) (w 0xf2c35740378016 0x31ac4c580a306e6 0x7435486b301be 0x1af400786b90aae)) (q (w 0x7c33f4043806e 0xb3c0aa87e70bd6 0xdc35e8557003a 0x1ae402186ab0686) (w 0x28c283401f801e 0x1a7433f82c10062 0x1f9c00e86a90d66 0x1af42ab801f059e))) (q (q (w 0xc600786b9006e 0x15c0ad88d301a1 0x33408f8299008e 0x6dc34e867f037a) (w 0xb3c31c87e7099e 0x118401880790592 0x155c1a1801f0d6a 0xdc35e800f0d72)) (q (w 0x1a9200fc00b0d4a 0x1a74066800b0076 0xc72018c00f0d72 0x24441de86af06c2) (w 0x554184860b0146 0x1ae42ab803100f2 0xfdc01b86bd001e 0x7c34e80cd083a)))) (q (q (q (w 0x90c105400f803a 0xa040828bfa803b 0x8cc0b0808c803f 0x139c0044031819a) (w 0x9342aa853f184e 0x3bc2c0881d0c8e 0x157c30c80d70846 0x66c0ae80fb0ac2)) (q (w 0x2fd40928123023a 0x2e9c0b187410f02 0x1e62004c00b0532 0x15940184037800e) (w 0x1b441ab80a70b06 0x1d043c0800b0e4e 0x65c01b88b70d6e 0xe6c11780088063))) (q (q (w 0x2ec405380170506 0x1adc3688695195a 0x1e040058727032e 0xc4263817f0e82) (w 0x154c3a7400982c6 0x45c08880f0802f 0xde2aa86968063 0xee00585550e51)) (q (w 0x1e12021c5550e8d 0x154c39640478aaa 0x3e053800e8097 0x12a026c00b052d) (w 0x19c035805d0736 0x2c02540538016 0x15602e818c8097 0x160440e85531845))))) (q (q (q (q (w 0x17402580a701ea 0x166003806b00ce 0x16e005824704d1 0x1de2036c5550f31) (w 0x96402a40738aaa 0x16402080370012 0x44408a80148013 0xd240014055822e)) (q (w 0x16600387b48007 0x14d403bc05100f1 0x16400380090082 0x29202cc0070076) (w 0x86c03fc04b03ba 0x29c07a85830aca 0x12c035806700ba 0x14a02ec0590012))) (q (q (w 0x1ac119800900fe 0x13a03fc0590096 0x12c02986d70422 0x12c29a807903ba) (w 0x1fc02c800900ba 0xc608a80308013 0x292027c00f1749 0x22d41168151146a)) (q (w 0xa64096804b009e 0x14e2c185650012 0x25402b804f01e9 0x12c00583590e3e) (w 0x2414c812d039a 0x13c01f405980a6 0xb4029804b00ce 0xd6404d405380b2)))) (q (q (q (w 0x2c02b805f005a 0x2414c812d039a 0x954564882280b3 0x16642e882a310ce) (w 0xcc01784410256 0x22340638485028e 0xc400b800b0786 0xd642bc806b00a6)) (q (w 0x73401688fb0e3e 0x8640048299025a 0x16407a85830aca 0x5e025804f00ce) (w 0x5c20e807d0985 0x159410c811b035a 0x19c02c80f50b06 0x25447d804b009e))) (q (q (w 0x73438f800b06b2 0xb40048299025a 0x226c188862e802f 0x56c0d68535163a) (w 0x334028824f00f2 0x8cc42386d704a6 0x2c0898017045a 0x3d42c0881d00d6)) (q (w 0x12c027806700b2 0x4b40e688fb0e3e 0x5e01680090532 0x5c078819300b5) (w 0x4b40e6802d11f6 0x5e02980090532 0x1e429a85370031 0x86c10c81dd0466))))))) (q (q (q (q (q (q (w 0x73400cc1ad0236 0x1ac0048299025a 0x160c2b285811096 0x13c033805901ea) (w 0x20a016c0170096 0x3dc12580cd03ba 0x3d42c0881d025a 0x12c027806700b2)) (q (w 0xbc0ad8018805f 0xa6409681cd04a6 0x1604425806b0012 0x16407a85830aca) (w 0x5c025804f00ce 0x86408d8b408033 0x159400c8847045a 0x19c02c80f50b06))) (q (q (w 0x4b40e6804b009e 0x5ca00cc0090532 0x46c03c8b0b156e 0x44c1168219146a) (w 0xbc129805b108e 0x3d42c1856502b6 0xa54029888300b2 0x6426d83430232)) (q (w 0x2414c812d039a 0x5c025804f00ce 0xc01b4017805a 0xe0048299039a) (w 0x34200cc007002d 0x2414c800b048a 0x2a4c068402d802e 0xa64005802d04d2)))) (q (q (q (w 0x2c741dc402d8012 0xf5c540853309de 0x2f82017c0170016 0x23c1a88339061e) (w 0xa4c29a806d0266 0x11c0218a810a1e 0x94c07e803700ea 0xbc12a853700e6)) (q (w 0x86c02a81dd00f2 0x159410c822d04d2 0x6c402b80f50b06 0x6401d804f0236) (w 0x2c58e801708ee 0x2414c802d035a 0xf0c01480348063 0x17f458e844f0062))) (q (q (w 0x1e4017825503aa 0x8b4134821b03ba 0x3d42c185650432 0x13c08d81b100ae) (w 0xb400b81ad0076 0x2c00c80090532 0xa5427684548053 0x14cc29783c3042a)) (q (w 0x1e401782550052 0x86c116826903ba 0x160c2b285fd0432 0x6c408d805701ea) (w 0x2c027802d035a 0xec00b80090532 0x1c403a40298032 0xbe03c804f005b))))) (q (q (q (q (w 0x5401d801704c2 0xa40e48019038a 0xea018c0090532 0x2c1eb8bab005a) (w 0x1ba016c019002e 0x161404785e90006 0x1cc03687b9025e 0xb403c85370a6a)) (q (w 0x10c1eb88fd1756 0x6a400c803700aa 0x2c7401480090532 0x5c08d80310016) (w 0xc5ea802e8007 0x71400a803b0236 0xa6401481c90032 0xea001c0170012))) (q (q (w 0x10400c87b500ee 0x594450402d8032 0x125c02480c302fa 0xb5404b80ff0922) (w 0x6c27b8339003a 0x7bc02384170836 0x235402a804311fa 0xda413685790b02)) (q (w 0x1304036845d083e 0x1ed44338295156e 0x26c42c185fd043e 0x10401b853700e6) (w 0x13c00181b500ae 0x9541e1803b0a22 0x5c0058bd507ae 0xa40e481c5002a)))) (q (q (q (w 0x6401680090532 0x2f52001c02904ca 0x5400b82610176 0xa40e48019038a) (w 0xe00180090532 0xc03c80510081 0xe00c803b0f6a 0x3342c0881d1231)) (q (w 0xec03a804f0582 0x1c001815b002e 0x1e1318003802e 0x10ba004c0030501) (w 0x137c1c2401589be 0x6626f8388802f 0xb2200dc38100f1 0xc167401d8006))) (q (q (w 0xb600182ec8053 0x552017c00305dd 0xc17840318006 0xd600183088067) (w 0xdb201bc0030631 0xc1e0403b8006 0x10e001815e8083 0x65201cc0030071)) (q (w 0x137c0f040478006 0xe001801e8093 0xff412c803b049d 0x118458d401f81a6) (w 0x11e0ee80468077 0x1c9c03d815b0071 0xac416a82eb0e22 0x24544f0812f067a)))))) (q (q (q (q (q (w 0xb0408f80a300ae 0x15a420d82970e3a 0x1c6c39188f70062 0xb04361404b8d86) (w 0x2eac018856900a3 0x31ac5d5404b8096 0x21c39040538146 0x1924016405581b2)) (q (w 0x16e10e803080b3 0xa42b580bd0d99 0x2c391808703ba 0x1dcc00f86cc80bb) (w 0x15ac00e866500ba 0x17e017884b0052 0x199405280370d99 0xbc2b5884b003a))) (q (q (w 0x1dcc02f87830052 0x1c1a0402f80ba 0x1ee406c81c080bb 0xac1f8834080bf) (w 0x2c04880b90046 0xd0405282fa80cf 0x2e4011802b000a 0xe0c14680190016)) (q (w 0x1a00cc09100ce 0x67c19f40078146 0xedc13c8007037e 0x84a003c02f0032) (w 0x244c19c86eb05aa 0x15c00c83b706c2 0xae04880070046 0xd641a883330569)))) (q (q (q (w 0x9c081810b0056 0xecc04882790046 0x6d2011c0070032 0xa62013c341094a) (w 0x1c01180270006 0x641db80a30ce2 0x1c00280b4800f 0x37a003c0910016)) (q (w 0xbc63a4019805e 0x9e01783d28047 0x2082015c02f13c1 0xbc2b14067805e) (w 0x1ae0ee8086805f 0x9bc14c81630071 0x289c04d406d84e6 0xe2c30187e706b2))) (q (q (w 0x1be0e6820d015e 0x1c64c5800718d5 0x5401380430e99 0x1cdc1fa808705d2) (w 0x1c02f86a716b6 0x9c4135826f0146 0x1c41e182af041a 0x172409c8736800f)) (q (w 0xac02b80690426 0x264138826f000e 0x1bc399826b00e2 0x942003c1cd15ae) (w 0xe42f5815b17c6 0x734003872f0062 0x9cc137826d00da 0x14e439b40078912))))) (q (q (q (q (w 0x9c413988c8802b 0x1c0528740804f 0x9c413781ea8073 0x9c326860b002a) (w 0x1e00387410072 0x560528059004d 0x49422587d70065 0x12a40e684d8804f)) (q (w 0x2334222849108be 0x9b401680330c3e 0x543a0827304de 0x1c0201cc0070e7a) (w 0x1c39e8039004e 0x24b2003c27304da 0x543a08033119a 0x1c3a2827304de))) (q (q (w 0x1c0058718800f 0x1c41e88022800f 0x1c2ae4015855e 0x8e0058baa800f) (w 0x1c42013c36100b5 0xbcc4758005008a 0xfd2002c00b00d2 0x44017801906e6)) (q (w 0xbcc034833d0f5a 0x2eac01a4005800a 0xce002800b0192 0xbc1fa8bab004d) (w 0xcc38682950f5a 0x954008806905e6 0x952002c00b000a 0xdcc1b08bab00b6)))) (q (q (q (w 0x2c017801907ea 0xa5419e87ad0022 0x5a013c2f30682 0x8c02e4017872a) (w 0x4419a801906e6 0x6617983f5004e 0x4ec20e83b1002d 0x341fa80870032)) (q (w 0x3d2006c00505e6 0x15c01885690046 0xbc03388f3004e 0x361798011001a) (w 0x85c48a80470d29 0xa64018856901e6 0x34064800b010e 0x86a002c0050a72))) (q (q (w 0x242dc8057007a 0x460ee800d8052 0x2bdc4c482d90281 0x1c2cc40178016) (w 0x40453640078256 0x5602b80148033 0x9e03280ad01e9 0xc42b4804f0759)) (q (w 0xce026871c805f 0x2c0188569005e 0x51407c8006805f 0x28d410d806301aa) (w 0x13c0208009006a 0xb42b281dd0882 0x1e0188569004e 0x1c0278aa90069)))))))) (q (q (q (q (w 0xc42b4804c800f 0x21c00580070e3a 0x15a41a54007805e 0x28c01580570062) (w 0x9e00380af0042 0x12200cc1070031 0x1409c8019004a 0xabc422802b004e)) (q (w 0x1c05180af0042 0x9e5cd8034804b 0x54004402f804a 0xc00882988013) (w 0x940178539000a 0x12c0294011800e 0x144008800b000e 0x2c00880310ad2))) (q (q (w 0xacc38680188023 0x84c00082d50532 0x1c9c02b83610036 0x294015893b0e42) (w 0x28c01182af010e 0x1c6c00880070882 0x15401a40018016 0x600580110002)) (q (w 0x2bc0138011010d 0x22008c0010042 0x1c0088001001e 0x182c2b580368003) (w 0x7401880290cca 0x2c02787210d86 0x1e29c80270a72 0x292004c04f0069)))) (q (q (q (w 0xfc3404007800e 0x33401885690d8e 0x1ac006400f806a 0x360028007009e) (w 0x46c00b803b0e59 0x15c04388690096 0x1b0c160811f1756 0x3439287270e52)) (q (w 0x187c0188569000a 0x2c0038001005a 0x14027800e800b 0xc42b480050066) (w 0x6bc34340058016 0xc0278729174e 0x2c0038029106e 0xca002c0050532))) (q (q (w 0x6ac030400d809e 0x7340ba871f0136 0xd6400380010016 0x1b0c48a811e8003) (w 0x15a414c8003009e 0x2c00280010062 0x15a4006800e8003 0x600580010062)) (q (w 0x4c393801f0d85 0x24305856b0cca 0xc4014801d006a 0x45cd800b000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h15 h29 h31 h55 h59 h62 h79 h80 h96 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u96 (R u80 Z819 80) 96) 112)
  have u76 := (R u112 (R u96 (R u80 Z822 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z823 80) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2208913 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1319 82),(R u62 Z2349 62),Z3722⟩,⟨(R u1 Z415 1),(R u98 Z1730 98),Z2693,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2968,Z4020⟩,⟨(R u18 Z1094 18),Z2106,Z3462,Z4143⟩⟩,⟨⟨Z113,Z1375,Z2499,Z3789⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1768,(R u125 Z2743 125),(R Z3921 u76 76)⟩,⟨Z926,Z1958,(R Z3093 u59 59),Z4040⟩,⟨(R (R Z1154 u31 31) u55 55),Z2166,Z3540,Z4163⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1427 96),Z2594,Z3830⟩,⟨(R Z586 u16 16),(R u34 Z1802 34),(R Z2801 u126 126),(R Z3943 u78 78)⟩,⟨Z967,(R (R Z2010 u111 111) u119 119),(R u62 Z3192 62),Z4093⟩,⟨Z1201,(R (R Z2222 u111 111) u123 123),Z3593,Z1201⟩⟩,⟨⟨Z310,(R u96 Z1643 96),Z2652,Z3866⟩,⟨Z681,Z1872,Z2922,Z3992⟩,⟨(R u29 Z1037 29),Z2064,Z3328,Z4112⟩,⟨Z1259,Z2276,Z3665,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R u63 Z2394 63),Z3735⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2700,(R Z3905 u72 72)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u62 Z2977 62),Z4024⟩,⟨(R u82 Z1109 82),Z2116,Z3467,Z4147⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),Z2525,Z3801⟩,⟨(R u15 Z519 15),Z1779,Z2753,(R Z3927 u76 76)⟩,⟨Z937,(R Z1979 u55 55),Z3113,Z4046⟩,⟨Z1161,(R Z2191 u59 59),Z3553,Z1161⟩⟩,⟨⟨(R u65 Z239 65),(R (R u29 Z1468 29) u31 31),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z618,(R u98 Z1826 98),(R Z2880 u55 55),(R Z3950 u78 78)⟩,⟨(R u18 Z974 18),Z2021,(R u62 (R Z3200 u61 61) 62),Z4097⟩,⟨(R u96 Z1213 96),Z2233,Z3613,(R u96 Z1213 96)⟩⟩,⟨⟨Z342,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2656,Z3875⟩,⟨(R Z695 u16 16),Z1880,(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z1053,Z2077,Z3337,Z4118⟩,⟨Z1277,(R Z2302 u61 61),Z3684,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1349,(R u63 (R u15 Z2401 15) 63),Z3763⟩,⟨(R u65 Z447 65),(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),(R Z3911 u72 72)⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z2995,Z4029⟩,⟨(R u82 Z1119 82),(R u34 Z2132 34),Z3493,Z4153⟩⟩,⟨⟨Z158,Z1402,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z554,Z1790,(R u62 Z2762 62),(R Z3932 u76 76)⟩,⟨Z951,Z1985,(R (R Z3120 u123 123) u128 128),Z4080⟩,⟨(R (R Z1179 u95 95) u119 119),Z2198,Z3574,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z261,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2630,Z3848⟩,⟨Z625,(R u98 Z1837 98),Z2897,(R Z3956 u78 78)⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4103⟩,⟨(R u96 Z1226 96),(R u112 Z2250 112),Z3635,(R u96 Z1226 96)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u34 (R u1 Z1668 1) 34),Z2678,Z3880⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1892,(R u125 Z2945 125),Z4008⟩,⟨(R Z1071 u93 93),Z2089,Z3363,Z4122⟩,⟨(R u18 Z1290 18),(R u125 Z2319 125),Z3691,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1366 u31 31) u59 59),(R u112 (R u80 Z2476 80) 112),Z3774⟩,⟨Z460,Z1752,(R u125 Z2731 125),(R Z3915 u72 72)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),(R Z3016 u126 126),Z4036⟩,⟨Z1130,(R u98 Z2151 98),Z3505,Z4158⟩⟩,⟨⟨(R u1 Z212 1),(R Z1415 u32 32),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨(R Z564 u79 79),Z1795,Z2782,(R Z3936 u76 76)⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),(R u127 (R u125 Z3164 125) 127),Z4084⟩,⟨Z1186,(R (R Z2217 u111 111) u123 123),Z3579,Z1186⟩⟩,⟨⟨(R u15 Z305 15),(R u62 (R u29 Z1510 29) 62),(R Z2643 u119 119),Z3860⟩,⟨(R u29 (R u15 Z634 15) 29),Z1855,(R (R Z2907 u119 119) u128 128),Z3981⟩,⟨(R u82 Z1011 82),(R u112 Z2045 112),Z3317,Z4108⟩,⟨(R u29 Z1242 29),Z2257,Z3644,(R u29 Z1242 29)⟩⟩,⟨⟨(R Z374 u16 16),(R u98 (R u65 Z1694 65) 98),Z2682,Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),Z1901,(R u125 Z2957 125),Z4012⟩,⟨(R u18 Z1081 18),Z2096,Z3434,Z4129⟩,⟨(R u18 Z1303 18),(R u62 Z2335 62),Z3706,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R u112 Z2356 112),Z3724⟩,⟨(R u1 Z421 1),(R u98 Z1731 98),Z2696,(R Z3899 u72 72)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2969,Z4021⟩,⟨(R u82 Z1103 82),Z2112,Z3463,Z4144⟩⟩,⟨⟨(R u65 Z125 65),Z1381,Z2511,Z3791⟩,⟨Z512,Z1769,(R u125 Z2744 125),(R Z3922 u76 76)⟩,⟨Z934,Z1959,(R Z3094 u59 59),Z4043⟩,⟨(R (R Z1155 u31 31) u55 55),Z2170,Z3542,Z4165⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1433 96),Z2598,Z3832⟩,⟨(R Z587 u16 16),(R u34 Z1810 34),(R Z2804 u126 126),(R Z3944 u78 78)⟩,⟨(R u18 Z971 18),Z2011,(R u62 Z3193 62),Z4094⟩,⟨(R Z1203 u32 32),Z2223,Z3594,(R Z1203 u32 32)⟩⟩,⟨⟨(R u15 Z315 15),(R u96 (R u80 Z1644 80) 96),Z2653,Z3868⟩,⟨(R Z692 u16 16),Z1874,Z2932,Z3993⟩,⟨(R u29 Z1038 29),Z2065,Z3331,Z4114⟩,⟨Z1264,(R Z2297 u61 61),Z3670,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1337,(R u63 Z2396 63),Z3739⟩,⟨(R u65 Z441 65),(R u98 Z1737 98),Z2706,(R Z3906 u72 72)⟩,⟨(R u82 Z902 82),(R u34 Z1924 34),(R u62 Z2978 62),Z4026⟩,⟨(R u82 Z1113 82),Z2117,Z3488,Z4148⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),Z2537,Z3803⟩,⟨Z522,Z1780,(R u62 Z2755 62),(R Z3928 u76 76)⟩,⟨Z940,(R Z1982 u55 55),Z3117,Z4047⟩,⟨Z1167,(R Z2193 u59 59),Z3559,Z1167⟩⟩,⟨⟨Z244,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3839⟩,⟨(R u15 Z620 15),(R u98 Z1827 98),(R Z2881 u55 55),(R Z3951 u78 78)⟩,⟨(R u18 Z981 18),Z2027,(R u62 (R Z3201 u61 61) 62),Z4098⟩,⟨Z1215,Z2239,Z3620,Z1215⟩⟩,⟨⟨Z345,Z1659,Z2664,Z3876⟩,⟨(R u15 Z735 15),Z1881,(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨Z1059,Z2083,Z3339,Z4119⟩,⟨(R Z1282 u93 93),Z2307,Z3686,(R Z1282 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1355,(R u63 (R u15 Z2402 15) 63),Z3765⟩,⟨(R u65 Z449 65),(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),(R Z3912 u72 72)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z3001,Z4030⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3495,Z4154⟩⟩,⟨⟨Z159,Z1404,(R u34 (R u18 Z2557 18) 34),Z3814⟩,⟨Z558,Z1791,(R u62 Z2767 62),(R Z3933 u76 76)⟩,⟨Z952,Z1988,(R (R Z3122 u123 123) u128 128),Z4081⟩,⟨(R (R Z1180 u95 95) u119 119),Z2200,Z3575,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1500,Z2636,Z3854⟩,⟨(R u29 Z628 29),(R u98 Z1839 98),Z2901,(R Z3957 u78 78)⟩,⟨(R u82 Z1000 82),Z2040,(R u63 (R u62 Z3265 62) 63),Z4104⟩,⟨(R Z1231 u72 72),Z2252,Z3637,(R Z1231 u72 72)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u34 (R u1 Z1669 1) 34),Z2679,Z3881⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1893,Z2948,Z4009⟩,⟨(R Z1074 u93 93),Z2091,Z3395,Z4126⟩,⟨(R u18 Z1293 18),(R u125 Z2321 125),Z3697,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),(R u112 (R u80 Z2479 80) 112),Z3784⟩,⟨Z471,Z1763,(R u125 Z2734 125),(R Z3916 u72 72)⟩,⟨Z917,(R u98 Z1949 98),(R Z3017 u126 126),Z4037⟩,⟨Z1141,(R u98 Z2154 98),Z3536,Z4159⟩⟩,⟨⟨Z218,(R u96 Z1421 96),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z569,Z1796,Z2783,(R Z3937 u76 76)⟩,⟨Z963,(R Z2006 u111 111),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z4090⟩,⟨Z1189,(R Z2218 u111 111),Z3582,Z1189⟩⟩,⟨⟨Z307,(R u62 Z1519 62),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z1866,(R (R Z2909 u119 119) u128 128),Z3982⟩,⟨Z1023,(R u112 Z2051 112),Z3318,Z4109⟩,⟨(R u29 Z1247 29),(R u112 Z2261 112),Z3649,(R u29 Z1247 29)⟩⟩,⟨⟨(R Z377 u16 16),(R u98 (R u65 Z1695 65) 98),Z2690,Z3885⟩,⟨(R u18 (R u1 Z836 1) 18),Z1903,(R Z2962 u123 123),Z4013⟩,⟨(R u18 Z1082 18),Z2097,Z3452,Z4130⟩,⟨(R u18 Z1308 18),Z2338,Z3718,(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R u112 Z2357 112),Z3729⟩,⟨(R u1 Z423 1),(R u98 Z1732 98),Z2697,(R Z3900 u72 72)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R u62 Z2971 62),Z4022⟩,⟨(R u82 Z1107 82),Z2114,Z3464,Z4145⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),Z2512,Z3792⟩,⟨(R u15 Z517 15),Z1777,(R u125 Z2746 125),(R Z3923 u76 76)⟩,⟨Z935,Z1965,(R Z3096 u59 59),Z4044⟩,⟨Z1156,Z2172,Z3543,Z1156⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1438 96),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R Z588 u16 16),(R u34 Z1811 34),(R Z2805 u126 126),(R Z3948 u78 78)⟩,⟨(R u18 Z972 18),Z2015,(R u62 (R Z3198 u61 61) 62),Z4095⟩,⟨(R u96 Z1210 96),Z2227,Z3595,(R u96 Z1210 96)⟩⟩,⟨⟨(R u15 Z318 15),(R u96 (R u80 Z1646 80) 96),Z2654,Z3873⟩,⟨(R Z693 u16 16),Z1875,(R (R Z2933 u59 59) u61 61),Z3994⟩,⟨(R u29 Z1043 29),Z2070,Z3333,Z4116⟩,⟨Z1265,(R Z2299 u61 61),Z3682,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R u63 (R u15 Z2398 15) 63),Z3741⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),Z2710,(R Z3907 u72 72)⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z2989,Z4027⟩,⟨(R u82 Z1114 82),(R u34 Z2119 34),Z3489,Z4149⟩⟩,⟨⟨(R u65 Z130 65),Z1394,Z2538,Z3805⟩,⟨(R u15 Z529 15),Z1781,Z2756,(R Z3929 u76 76)⟩,⟨Z941,(R Z1983 u55 55),(R (R Z3118 u123 123) u128 128),Z4048⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),Z3563,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z247,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2623,Z3840⟩,⟨(R u29 (R u15 Z621 15) 29),(R u98 Z1828 98),(R Z2883 u55 55),(R Z3954 u78 78)⟩,⟨(R u18 Z985 18),Z2030,(R u62 (R Z3202 u61 61) 62),Z4099⟩,⟨(R u96 Z1217 96),Z2243,Z3632,(R u96 Z1217 96)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u34 (R u1 Z1663 1) 34),Z2665,Z3877⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1882,(R u125 Z2943 125),Z4005⟩,⟨Z1065,Z2086,Z3341,Z4120⟩,⟨(R Z1286 u93 93),(R u125 Z2308 125),Z3689,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1363 u31 31) u59 59),(R u112 Z2472 112),Z3769⟩,⟨(R u65 Z452 65),Z1746,(R (R Z2724 u55 55) u61 61),(R Z3913 u72 72)⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z3007,Z4031⟩,⟨Z1126,(R u98 Z2145 98),Z3496,Z4155⟩⟩,⟨⟨Z194,Z1410,(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨(R (R Z559 u76 76) u79 79),Z1792,(R u62 Z2768 62),(R Z3934 u76 76)⟩,⟨Z960,Z1991,(R u127 (R u125 Z3161 125) 127),Z4082⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3577,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R u62 (R u29 Z1507 29) 62),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u29 (R u15 Z630 15) 29),Z1852,Z2904,(R Z3958 u78 78)⟩,⟨(R u82 Z1007 82),(R u112 Z2042 112),(R u63 (R u62 Z3266 62) 63),Z4106⟩,⟨Z1235,(R u112 Z2254 112),Z3639,Z1235⟩⟩,⟨⟨Z363,(R u98 (R u65 Z1689 65) 98),Z2680,Z3882⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z1894,(R u125 Z2955 125),Z4010⟩,⟨Z1076,Z2093,Z3399,Z4127⟩,⟨(R u18 Z1296 18),(R Z2324 u111 111),Z3701,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1369,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3786⟩,⟨Z472,Z1764,(R u125 Z2735 125),(R (R Z3918 u76 76) u78 78)⟩,⟨Z922,(R u98 Z1950 98),Z3071,Z4038⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3538,Z4160⟩⟩,⟨⟨(R u65 Z221 65),Z1424,(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨Z574,Z1799,Z2789,(R Z3938 u76 76)⟩,⟨Z964,(R (R Z2008 u111 111) u119 119),(R u62 Z3189 62),Z4091⟩,⟨Z1192,(R (R Z2219 u111 111) u123 123),Z3589,Z1192⟩⟩,⟨⟨(R u15 Z308 15),(R u62 Z1520 62),(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨(R (R (R Z667 u78 78) u79 79) u93 93),Z1867,(R (R Z2910 u119 119) u128 128),Z3984⟩,⟨(R u29 Z1025 29),(R u112 Z2054 112),Z3325,Z4110⟩,⟨(R u29 Z1248 29),(R u112 Z2266 112),Z3651,(R u29 Z1248 29)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 Z1720 34),Z2691,Z3886⟩,⟨(R u18 (R u1 Z838 1) 18),Z1904,Z2965,Z4014⟩,⟨(R u18 Z1083 18),Z2102,Z3458,Z4131⟩,⟨Z1311,(R u62 Z2339 62),Z3719,Z1311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R (R Z2380 u78 78) u126 126),Z3733⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),Z2699,(R Z3901 u72 72)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),(R u62 Z2972 62),Z4023⟩,⟨(R u82 Z1108 82),Z2115,Z3465,Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),Z2513,Z3794⟩,⟨(R u15 Z518 15),Z1778,(R Z2749 u119 119),(R Z3926 u76 76)⟩,⟨Z936,Z1969,Z3111,Z4045⟩,⟨Z1158,Z2179,Z3547,Z1158⟩⟩,⟨⟨(R u65 Z238 65),(R Z1444 u76 76),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R Z590 u16 16),(R u34 Z1812 34),Z2859,(R Z3949 u78 78)⟩,⟨(R u18 Z973 18),Z2018,(R u62 (R Z3199 u61 61) 62),Z4096⟩,⟨Z1212,Z2232,Z3596,Z1212⟩⟩,⟨⟨(R u15 Z320 15),(R u96 (R u80 Z1649 80) 96),Z2655,Z3874⟩,⟨(R Z694 u16 16),Z1877,(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z1052,Z2076,Z3335,Z4117⟩,⟨Z1271,(R Z2300 u61 61),Z3683,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1343,(R u63 Z2399 63),Z3756⟩,⟨(R u65 Z446 65),(R u98 Z1740 98),Z2719,(R Z3908 u72 72)⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z2994,Z4028⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3491,Z4150⟩⟩,⟨⟨Z146,Z1397,Z2539,Z3806⟩,⟨(R u15 Z531 15),Z1789,(R u62 Z2761 62),(R Z3930 u76 76)⟩,⟨Z948,(R Z1984 u55 55),(R (R Z3119 u123 123) u128 128),Z4079⟩,⟨(R Z1178 u119 119),(R Z2196 u59 59),Z3572,(R Z1178 u119 119)⟩⟩,⟨⟨Z249,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2624,Z3841⟩,⟨(R u15 Z622 15),(R u98 Z1836 98),(R Z2884 u55 55),(R Z3955 u78 78)⟩,⟨(R u82 Z997 82),(R Z2032 u48 48),(R u63 Z3235 63),Z4100⟩,⟨(R u96 Z1223 96),(R Z2244 u48 48),Z3633,(R u96 Z1223 96)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u34 (R u1 Z1666 1) 34),Z2673,Z3879⟩,⟨(R (R u15 Z746 15) u16 16),Z1887,(R u125 Z2944 125),Z4006⟩,⟨(R Z1070 u93 93),Z2088,Z3343,Z4121⟩,⟨Z1288,(R u125 Z2310 125),Z3690,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1364 u31 31) u59 59),(R u112 (R u80 Z2474 80) 112),Z3773⟩,⟨Z459,Z1751,(R (R Z2726 u55 55) u61 61),(R Z3914 u72 72)⟩,⟨(R u82 Z914 82),(R u98 Z1944 98),(R Z3013 u126 126),Z4032⟩,⟨Z1129,(R u98 Z2148 98),Z3500,Z4156⟩⟩,⟨⟨(R u1 Z207 1),Z1414,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R (R Z560 u76 76) u79 79),Z1794,Z2776,(R Z3935 u76 76)⟩,⟨Z961,Z1997,(R u127 (R u125 Z3162 125) 127),Z4083⟩,⟨Z1182,Z2211,Z3578,Z1182⟩⟩,⟨⟨Z300,(R u62 (R u29 Z1509 29) 62),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R u29 (R u15 Z632 15) 29),Z1854,(R (R Z2906 u119 119) u128 128),(R Z3959 u78 78)⟩,⟨(R u82 Z1009 82),Z2043,(R u63 Z3269 63),Z4107⟩,⟨(R u29 Z1236 29),(R u112 Z2255 112),Z3641,(R u29 Z1236 29)⟩⟩,⟨⟨Z366,(R u98 (R u65 Z1692 65) 98),Z2681,Z3883⟩,⟨(R (R u15 Z750 15) u31 31),Z1900,(R u125 Z2956 125),Z4011⟩,⟨(R u18 Z1077 18),Z2094,Z3432,Z4128⟩,⟨(R u18 Z1299 18),Z2329,Z3703,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1370,Z2488,Z3787⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1765,Z2736,(R Z3920 u76 76)⟩,⟨Z924,Z1955,(R Z3092 u59 59),Z4039⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3539,Z4162⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1425 96),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z575,(R u34 Z1800 34),Z2795,(R Z3942 u78 78)⟩,⟨Z966,(R (R Z2009 u111 111) u119 119),(R u62 Z3190 62),Z4092⟩,⟨Z1198,(R (R Z2221 u111 111) u123 123),Z3591,Z1198⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z1551 u78 78) u93 93) u126 126),Z2647,Z3864⟩,⟨(R (R (R Z668 u78 78) u79 79) u93 93),Z1868,Z2912,Z3991⟩,⟨(R u29 Z1032 29),(R Z2060 u72 72),Z3327,Z4111⟩,⟨(R u29 Z1254 29),(R Z2273 u76 76),Z3661,(R u29 Z1254 29)⟩⟩,⟨⟨Z406,(R u34 (R Z1729 u2 2) 34),Z2692,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R u62 Z2966 62),Z4017⟩,⟨(R u18 Z1087 18),Z2103,Z3460,Z4142⟩,⟨(R u82 Z1316 82),(R u62 Z2348 62),Z3721,(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
