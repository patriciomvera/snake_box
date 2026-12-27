import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1695947) (lf 12482723864) (lf 9518817198302440800262)) (node (lf 12550627467) (lf 1777753) (lf 138550679928886) (lf 12550627467)) (node (lf 96218677297294) (lf 1941613) (lf 138555109113976) (lf 96218677297294)) (node (lf 68723570860061) (lf 16712114409) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 13355835527) (lf 4058707078566841466894) (lf 524316) (lf 13355835527)) (node (lf 1482925) (lf 14094516378) (lf 14362001472) (lf 1482925)) (node (lf 102816619585683) (lf 4722875450107926216784) (lf 102816619585683) (lf 102816619585683)) (node (lf 576496490592534576) (lf 139104664395965) (lf 576496490592534576) (lf 576496490592534576))) (node (node (lf 43433863553039) (lf 132505178595529) (lf 1597603) (lf 43433863553039)) (node (lf 15637749927) (lf 8929260084949279064226) (lf 16241942642) (lf 15637749927)) (node (lf 279253966913847318) (lf 16443662563) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 1876169) (lf 576527829895462974) (lf 1876169) (lf 1876169))) (node (node (lf 117110136283283) (lf 14832804051) (lf 126455514972206) (lf 117110136283283)) (node (lf 15906218155) (lf 66528037642343) (lf 136353804124246) (lf 15906218155)) (node (lf 136351858475176) (lf 2040051) (lf 136351858475176) (lf 136351858475176)) (node (lf 8486466154191170060422) (lf 11677319184) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 1597575) (lf 6241755211) (lf 13825064984) (lf 1597575)) (node (lf 10403111055) (lf 16711885015) (lf 113262180548666) (lf 10403111055)) (node (lf 62125695688721) (lf 16980484301) (lf 62125695688721) (lf 62125695688721)) (node (lf 103916332548268) (lf 136905641238745) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 7305658333200028598407) (lf 114363102478534) (lf 1875996) (lf 7305658333200028598407)) (node (lf 1368103) (lf 2072797) (lf 16241279040) (lf 1368103)) (node (lf 8929043885775664726162) (lf 132507057856721) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680003) (lf 139104597278908) (lf 680003) (lf 680003))) (node (node (lf 11745222791) (lf 1080978823360118984) (lf 16107462768) (lf 11745222791)) (node (lf 15637881001) (lf 2007269) (lf 16913031292) (lf 15637881001)) (node (lf 100617327796375) (lf 2007157) (lf 100617327796375) (lf 100617327796375)) (node (lf 1026937276964864194) (lf 8658034801) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 14429642899) (lf 16443482325) (lf 138550143057966) (lf 14429642899)) (node (lf 1433647) (lf 136905372803241) (lf 16242221170) (lf 1433647)) (node (lf 4501284810151336165402) (lf 1990887) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 15638012103) (lf 1597456) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1335443) (lf 15906480331) (lf 16107044888) (lf 1335443)) (node (lf 1466531) (lf 14832787659) (lf 126456320278586) (lf 1466531)) (node (lf 97318457409704) (lf 9298240007367613317292) (lf 97318457409704) (lf 97318457409704)) (node (lf 4362592303) (lf 8255332411) (lf 4362592303) (lf 4362592303))) (node (node (lf 11476787339) (lf 113813011087502) (lf 16643981340) (lf 11476787339)) (node (lf 100617059360903) (lf 16980353229) (lf 13826023502) (lf 100617059360903)) (node (lf 16443154611) (lf 132506990739664) (lf 16443154611) (lf 16443154611)) (node (lf 1728707) (lf 1056863) (lf 1728707) (lf 1728707))) (node (node (lf 927837190347636870) (lf 14430150867) (lf 100067235512366) (lf 927837190347636870)) (node (lf 12550774955) (lf 495452590436827174) (lf 131955220676686) (lf 12550774955)) (node (lf 828762948696850582) (lf 139104664576181) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 127007486189767) (lf 3326211) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 963870385950048390) (lf 423386199232135190) (lf 13087719478) (lf 963870385950048390)) (node (lf 4058562945784431820814) (lf 9150666052578913616040) (lf 133056342933606) (lf 4058562945784431820814)) (node (lf 103916399583387) (lf 1892535) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638143177) (lf 16107044880) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 9597689991) (lf 8707854109071898132620) (lf 1335324) (lf 9597689991)) (node (lf 1482915) (lf 14765670602) (lf 138550948364346) (lf 1482915)) (node (lf 102816619602099) (lf 7449927759) (lf 102816619602099) (lf 102816619602099)) (node (lf 292768064666533936) (lf 4722929499901061201980) (lf 292768064666533936) (lf 292768064666533936))) (node (node (lf 13624500363) (lf 62127843434513) (lf 12482723875) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 1777873) (lf 15435874371) (lf 8486322021408760414342)) (node (lf 16443220149) (lf 1990771) (lf 16443220149) (lf 16443220149)) (node (lf 1679555) (lf 1007679) (lf 1679555) (lf 1679555))) (node (node (lf 12013756563) (lf 14430134419) (lf 13087653934) (lf 12013756563)) (node (lf 12550758539) (lf 127008828350631) (lf 15369683030) (lf 12550758539)) (node (lf 66524279136281) (lf 9298276040563618513108) (lf 66524279136281) (lf 66524279136281)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 12550627467) (lf 14430134471) (lf 126456051843126) (lf 12550627467)) (node (lf 96218744414351) (lf 15839543498) (lf 136355548954736) (lf 96218744414351)) (node (lf 102816283967642) (lf 576527280542384216) (lf 102816283967642) (lf 102816283967642)) (node (lf 13893214411) (lf 229400) (lf 13893214411) (lf 13893214411))))) (node (node (node (node (lf 1138823) (lf 13893197963) (lf 524312) (lf 1138823)) (node (lf 1269911) (lf 66526426882073) (lf 12482773050) (lf 1269911)) (node (lf 1450033) (lf 16980517101) (lf 1450033) (lf 1450033)) (node (lf 68723839311901) (lf 16712114393) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 11208417415) (lf 4058707078016750108686) (lf 1597468) (lf 11208417415)) (node (lf 1876141) (lf 1810525) (lf 1876032) (lf 1876141)) (node (lf 133603213631667) (lf 4722875450107926216752) (lf 133603213631667) (lf 133603213631667)) (node (lf 1597507) (lf 139104127525053) (lf 1597507) (lf 1597507))) (node (node (lf 11745222795) (lf 16174948559) (lf 13825761358) (lf 11745222795)) (node (lf 12416589993) (lf 1876195) (lf 16643981379) (lf 12416589993)) (node (lf 279253416822489110) (lf 16309313747) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1745101) (lf 8658067577) (lf 1745101) (lf 1745101))) (node (node (lf 1237015) (lf 16443416787) (lf 131953073193006) (lf 1237015)) (node (lf 12685025453) (lf 136905372803303) (lf 138552827412566) (lf 12685025453)) (node (lf 136351858458792) (lf 2040039) (lf 136351858458792) (lf 136351858458792)) (node (lf 8486466157489704943750) (lf 12214255632) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 1204363) (lf 6241787981) (lf 14362001432) (lf 1204363)) (node (lf 10335993998) (lf 16711885013) (lf 117660227125306) (lf 10335993998)) (node (lf 62126769446929) (lf 16980484269) (lf 62126769446929) (lf 62126769446929)) (node (lf 138551150149804) (lf 1121530463204868280) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 11275411590) (lf 936862535504150670) (lf 15435874332) (lf 11275411590)) (node (lf 56628540203047) (lf 16980353237) (lf 16643981376) (lf 56628540203047)) (node (lf 8929061900174174208146) (lf 132507057856689) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 811075) (lf 139104060407996) (lf 811075) (lf 811075))) (node (node (lf 13892706439) (lf 1728595) (lf 16241680498) (lf 13892706439)) (node (lf 1400875) (lf 1892455) (lf 117661569302606) (lf 1400875)) (node (lf 12282388647) (lf 68727597867123) (lf 12282388647) (lf 12282388647)) (node (lf 1630279) (lf 8658034753) (lf 1630279) (lf 1630279))) (node (node (lf 12282159239) (lf 1761367) (lf 102266795671606) (lf 12282159239)) (node (lf 61026184060967) (lf 132506789159081) (lf 16644874360) (lf 61026184060967)) (node (lf 4501275802401721630746) (lf 1990871) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 14564335817) (lf 13825064976) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1597587) (lf 14832771277) (lf 16241279000) (lf 1597587)) (node (lf 1859747) (lf 14832787611) (lf 131953878499386) (lf 1859747)) (node (lf 131953275011240) (lf 7584211047) (lf 131953275011240) (lf 131953275011240)) (node (lf 4228341815) (lf 2072701) (lf 4228341815) (lf 4228341815))) (node (node (lf 13624270987) (lf 1712209) (lf 16912449564) (lf 13624270987)) (node (lf 127005875364007) (lf 6376054863) (lf 14362001475) (lf 127005875364007)) (node (lf 12685090997) (lf 132506990739632) (lf 12685090997) (lf 12685090997)) (node (lf 1859779) (lf 1056831) (lf 1859779) (lf 1859779))) (node (node (lf 10403111059) (lf 16309199059) (lf 102266258800686) (lf 10403111059)) (node (lf 102816082649227) (lf 15638257891) (lf 133054732320846) (lf 102816082649227)) (node (lf 1515577) (lf 139104933028053) (lf 1515577) (lf 1515577)) (node (lf 113812943986823) (lf 3350935) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 1269787) (lf 119311441748167) (lf 113261912113206) (lf 1269787)) (node (lf 4058562945234340462606) (lf 15906660555) (lf 136354877866086) (lf 4058562945234340462606)) (node (lf 103366643826858) (lf 1761463) (lf 103366643826858) (lf 103366643826858)) (node (lf 8560262142083443769480) (lf 16241278992) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 11208302727) (lf 1695823) (lf 11677319196) (lf 11208302727)) (node (lf 1417385) (lf 120960373571738) (lf 548928) (lf 1417385)) (node (lf 100617462112403) (lf 7449927727) (lf 100617462112403) (lf 100617462112403)) (node (lf 4722659250934311747632) (lf 4722929499900524331068) (lf 4722659250934311747632) (lf 4722659250934311747632))) (node (node (lf 11543879818) (lf 14027448525) (lf 12483584058) (lf 11543879818)) (node (lf 8486322024707295297670) (lf 14765719760) (lf 15436636262) (lf 8486322024707295297670)) (node (lf 1499191) (lf 67627817787443) (lf 1499191) (lf 1499191)) (node (lf 1745091) (lf 909407) (lf 1745091) (lf 1745091))) (node (node (lf 14161240211) (lf 16309182611) (lf 113261375242286) (lf 14161240211)) (node (lf 6862972516324592599178) (lf 15503777959) (lf 126458199326806) (lf 6862972516324592599178)) (node (lf 66524816023577) (lf 9298276040563618513076) (lf 66524816023577) (lf 66524816023577)) (node (lf 118211393151111) (lf 196624) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 1269899) (lf 118211661586583) (lf 131953610063926) (lf 1269899)) (node (lf 96768768688294) (lf 15839543466) (lf 138554572243056) (lf 96768768688294)) (node (lf 1548349) (lf 576527280542384184) (lf 1548349) (lf 1548349)) (node (lf 13893214411) (lf 1335320) (lf 13893214411) (lf 13893214411))))) (node (node (node (node (lf 1204359) (lf 13893197963) (lf 548888) (lf 1204359)) (node (lf 1269903) (lf 14564384981) (lf 12482797626) (lf 1269903)) (node (lf 35737416622097) (lf 16175177933) (lf 35737416622097) (lf 35737416622097)) (node (lf 139100906021045) (lf 16712114361) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 13355901063) (lf 114912858300559) (lf 13825064988) (lf 13355901063)) (node (lf 1876149) (lf 1810645) (lf 15435874368) (lf 1876149)) (node (lf 133603213598867) (lf 4722875450107926020144) (lf 133603213598867) (lf 133603213598867)) (node (lf 581699) (lf 139104597410012) (lf 581699) (lf 581699))) (node (node (lf 13892706443) (lf 16174948557) (lf 14362632278) (lf 13892706443)) (node (lf 15637815465) (lf 1908965) (lf 16644595832) (lf 15637815465)) (node (lf 101717107957911) (lf 16309313715) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876173) (lf 8658067569) (lf 1876173) (lf 1876173))) (node (node (lf 47832447000599) (lf 14832836821) (lf 133052584837166) (lf 47832447000599)) (node (lf 15906250925) (lf 132506789404841) (lf 15436914790) (lf 15906250925)) (node (lf 1531963) (lf 2040023) (lf 1531963) (lf 1531963)) (node (lf 14027399367) (lf 12482723856) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1335435) (lf 14027432139) (lf 1875992) (lf 1335435)) (node (lf 1368227) (lf 16711885001) (lf 12483076154) (lf 1368227)) (node (lf 132503030849709) (lf 139104396091597) (lf 132503030849709) (lf 132503030849709)) (node (lf 4362592315) (lf 8389615731) (lf 4362592315) (lf 4362592315))) (node (node (lf 5033287691) (lf 114363102478478) (lf 16107044892) (lf 5033287691)) (node (lf 100617059377319) (lf 16980353229) (lf 16912449600) (lf 100617059377319)) (node (lf 12416622771) (lf 132507057660081) (lf 12416622771) (lf 12416622771)) (node (lf 1630403) (lf 1056891) (lf 1630403) (lf 1630403))) (node (node (lf 113811198697607) (lf 63227757764691) (lf 16644333688) (lf 113811198697607)) (node (lf 102816082665643) (lf 495453140528414790) (lf 15369617486) (lf 102816082665643)) (node (lf 12282388631) (lf 139104933028083) (lf 12282388631) (lf 12282388631)) (node (lf 56630687948871) (lf 8657969217) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14429642887) (lf 423386749323591750) (lf 12214337590) (lf 14429642887)) (node (lf 4058562945784431853606) (lf 8855486620552901755048) (lf 16913309820) (lf 4058562945784431853606)) (node (lf 4501284809600976371738) (lf 1990839) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 15638077641) (lf 14362001424) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 873787397950750854) (lf 15906513101) (lf 16643981336) (lf 873787397950750854)) (node (lf 1384611) (lf 14832722075) (lf 133053390143546) (lf 1384611)) (node (lf 1466419) (lf 7584211023) (lf 1466419) (lf 1466419)) (node (lf 4228341807) (lf 4722929499901061333084) (lf 4228341807) (lf 4228341807))) (node (node (lf 11476885643) (lf 44535523155985) (lf 11678277678) (lf 11476885643)) (node (lf 127005338427527) (lf 1810649) (lf 14362894422) (lf 127005338427527)) (node (lf 12416622741) (lf 132506990543024) (lf 12416622741) (lf 12416622741)) (node (lf 11953940565911115726914) (lf 1007727) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013723795) (lf 14295916691) (lf 11677466670) (lf 12013723795)) (node (lf 12550791339) (lf 128108608643239) (lf 136353267253326) (lf 12550791339)) (node (lf 35737953558553) (lf 139104933028021) (lf 35737953558553) (lf 35737953558553)) (node (lf 127008023060679) (lf 3178821) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12550627475) (lf 14564384979) (lf 117659958689846) (lf 12550627475)) (node (lf 97318524510351) (lf 15906463915) (lf 138553901154406) (lf 97318524510351)) (node (lf 103366643826842) (lf 1117025763931635894) (lf 103366643826842) (lf 103366643826842)) (node (lf 1663051) (lf 16643981328) (lf 1663051) (lf 1663051)))) (node (node (node (lf 10134610055) (lf 4058707078566841499718) (lf 12214255644) (lf 10134610055)) (node (lf 1482921) (lf 14765670554) (lf 1597504) (lf 1482921)) (node (lf 102816485367955) (lf 7449731119) (lf 102816485367955) (lf 102816485367955)) (node (lf 576496490592567352) (lf 139104664527069) (lf 576496490592567352) (lf 576496490592567352))) (node (node (lf 1171471) (lf 132505178595533) (lf 1335360) (lf 1171471)) (node (lf 11879653543) (lf 1859683) (lf 16107044931) (lf 11879653543)) (node (lf 279253966913945638) (lf 549502933931802674) (lf 279253966913945638) (lf 279253966913945638)) (node (lf 1679561) (lf 909375) (lf 1679561) (lf 1679561))) (node (node (lf 14161436819) (lf 8929188018558074372242) (lf 117659421818926) (lf 14161436819)) (node (lf 11879686315) (lf 1044962122311188646) (lf 131955757547606) (lf 11879686315)) (node (lf 136901614297257) (lf 9150688575524852891828) (lf 136901614297257) (lf 136901614297257)) (node (lf 127007486173319) (lf 229392) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1532059) (lf 14430134423) (lf 133053121708086) (lf 1532059)) (node (lf 96768768688270) (lf 15839346858) (lf 136355683172466) (lf 96768768688270)) (node (lf 35738222026781) (lf 576527280542253112) (lf 35738222026781) (lf 35738222026781)) (node (lf 1679563) (lf 11677319192) (lf 1679563) (lf 1679563))))) (node (node (node (node (lf 1335431) (lf 1663115) (lf 1597464) (lf 1335431)) (node (lf 1237135) (lf 14564384969) (lf 13087752250) (lf 1237135)) (node (lf 62126769446959) (lf 16175177901) (lf 62126769446959) (lf 62126769446959)) (node (lf 139100906021037) (lf 16712016089) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 13356032135) (lf 113813078204559) (lf 14362001436) (lf 13356032135)) (node (lf 1026919682631073954) (lf 1810637) (lf 16107044928) (lf 1026919682631073954)) (node (lf 6863008549520194945170) (lf 4722875450107657584688) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 614467) (lf 139104597409980) (lf 614467) (lf 614467))) (node (node (lf 113811198697611) (lf 16174948553) (lf 15436374118) (lf 113811198697611)) (node (lf 12416524425) (lf 1941733) (lf 16912449603) (lf 12416524425)) (node (lf 12416639155) (lf 1099011914909499570) (lf 12416639155) (lf 12416639155)) (node (lf 1876181) (lf 8658067521) (lf 1876181) (lf 1876181))) (node (node (lf 12282159251) (lf 16443449557) (lf 136351119769646) (lf 12282159251)) (node (lf 15906349229) (lf 136905372803273) (lf 16108003440) (lf 15906349229)) (node (lf 67624059232299) (lf 2039991) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564270279) (lf 524304) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1597579) (lf 14832738507) (lf 15435874328) (lf 1597579)) (node (lf 1400995) (lf 1117012018962530504) (lf 15369453626) (lf 1400995)) (node (lf 132503030849705) (lf 139104396091565) (lf 132503030849705) (lf 132503030849705)) (node (lf 4362592311) (lf 8389615675) (lf 4362592311) (lf 4362592311))) (node (node (lf 10403045515) (lf 114363102445710) (lf 16241279004) (lf 10403045515)) (node (lf 127005338443943) (lf 16980353237) (lf 13825065027) (lf 127005338443943)) (node (lf 12685058227) (lf 132506789224625) (lf 12685058227) (lf 12685058227)) (node (lf 1663171) (lf 1056879) (lf 1663171) (lf 1663171))) (node (node (lf 13892968591) (lf 63227757748243) (lf 16912769148) (lf 13892968591)) (node (lf 11745468587) (lf 495453140528185382) (lf 126457662455886) (lf 11745468587)) (node (lf 12282290327) (lf 139104664576213) (lf 12282290327) (lf 12282290327)) (node (lf 118211393167559) (lf 3162371) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14429905047) (lf 423386749323493398) (lf 12214362166) (lf 14429905047)) (node (lf 4058562945784431853582) (lf 9150634525732254580904) (lf 131956831289446) (lf 4058562945784431853582)) (node (lf 103916399648939) (lf 1892567) (lf 103916399648939) (lf 103916399648939)) (node (lf 14027399305) (lf 15435874320) (lf 14027399305) (lf 14027399305)))) (node (node (node (lf 1105927) (lf 15906611405) (lf 16912449560) (lf 1105927)) (node (lf 1417379) (lf 14161633435) (lf 136351925076026) (lf 1417379)) (node (lf 63225878470707) (lf 7584210991) (lf 63225878470707) (lf 63225878470707)) (node (lf 4228309039) (lf 4722929499901061333052) (lf 4228309039) (lf 4228309039))) (node (node (lf 13624369291) (lf 44535523123217) (lf 12215148598) (lf 13624369291)) (node (lf 8486285992611741450374) (lf 1810641) (lf 1876163) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 132506722107568) (lf 16443187381) (lf 16443187381)) (node (lf 1646787) (lf 1007711) (lf 1646787) (lf 1646787))) (node (node (lf 14161207443) (lf 16309215443) (lf 11677491246) (lf 14161207443)) (node (lf 11745452171) (lf 15504007335) (lf 138552290541646) (lf 11745452171)) (node (lf 66524816023607) (lf 136905641074869) (lf 66524816023607) (lf 66524816023607)) (node (lf 118210990497927) (lf 3342667) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 1269907) (lf 14564384967) (lf 15369420854) (lf 1269907)) (node (lf 97318524477583) (lf 15235375275) (lf 133057014022256) (lf 97318524477583)) (node (lf 103366643761306) (lf 2039929) (lf 103366643761306) (lf 103366643761306)) (node (lf 1486229663507824650) (lf 16912449552) (lf 1486229663507824650) (lf 1486229663507824650)))) (node (node (node (lf 11208351879) (lf 4058707078566841499662) (lf 12482723868) (lf 11208351879)) (node (lf 1876137) (lf 14765605018) (lf 13825065024) (lf 1876137)) (node (lf 133603213615283) (lf 1974385) (lf 133603213615283) (lf 133603213615283)) (node (lf 576496490592567344) (lf 139104664527037) (lf 576496490592567344) (lf 576496490592567344))) (node (node (lf 43431850270731) (lf 14027448521) (lf 1335363) (lf 43431850270731)) (node (lf 12416524455) (lf 16309346531) (lf 16107724912) (lf 12416524455)) (node (lf 279253966913945622) (lf 549502383035138098) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 1745097) (lf 778303) (lf 1745097) (lf 1745097))) (node (node (lf 7748434236364146507923) (lf 14564368595) (lf 15369355310) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 1908841) (lf 133055269191766) (lf 12684992683)) (node (lf 136351858475188) (lf 9298262528114529304756) (lf 136351858475188) (lf 136351858475188)) (node (lf 8486430125394151096454) (lf 1335312) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 12550627475) (lf 972895731106496662) (lf 136351656640566) (lf 12550627475)) (node (lf 96768768655502) (lf 15168258218) (lf 138554706460786) (lf 96768768655502)) (node (lf 68723839311931) (lf 576527279736946744) (lf 68723839311931) (lf 68723839311931)) (node (lf 13758980235) (lf 12214255640) (lf 13758980235) (lf 13758980235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140e084810b08a9 0x140c1f0810707cd 0xc4c18a84ce8a07 0x141e0f581c88a0b) (w 0x142611881e50459 0x1182285c503064d 0x118a286c4ef062e 0x143628683130636)) (q (w 0x682287c1050341 0xb841bc45118216 0x6440c784508a27 0x145e0ad81a08a2b) (w 0xf0228cc10b064d 0x80414c451b8626 0x6bc0d982f88a3b 0x8bc10685068a3f))) (q (q (w 0x148e06a81008a43 0x10b2292c1070341 0x65422a452782fa 0x6340c7846a8a53) (w 0x148629082308a57 0x114a285c2e10a15 0x52296c191031a 0x22a297c091024a)) (q (w 0x5fc0cd453180de 0x14d6170837e8a67 0x7940ef823d0391 0x14e60bf819c8a6f) (w 0xcc229dc2a90959 0x90c198453d8606 0x150618182f88a7f 0x150e25a84450029)))) (q (q (q (w 0x11c421b80430029 0x6340cf454588a2 0x113c26480148a8f 0x127421e80148a93) (w 0x121c21d80148a97 0xa9c11f81c88877 0xac415781c88a9b 0x1546101849e8a9f)) (q (w 0x127c2a9c23b0391 0x1ec00a45558946 0x12d4222855780ee 0x6c414c45598566) (w 0xb241d2455b835e 0x10dc00a455d858e 0x55c270443788e2 0x22a2afc4a108ea))) (q (q (w 0xa940e44561809e 0x15961c683988ac7 0x111626c8445014d 0x159e16382c9074d) (w 0x113e276844f014d 0x5da2b4c0570539 0x1f4045456b8102 0x15be022854a8adb)) (q (w 0x15c6022804308b5 0x22a2b9c0d501f5 0x127a2bac0790086 0x65c22a456f8ade) (w 0x15e606a82fc8aef 0x12aa2bdc2bf05f5 0x12aa2bec3c70786 0x7822bfc3c9079a))))) (q (q (q (q (w 0x2cc0804581835a 0x5fc0be84328b07 0x161e1c683c08b0b 0x1626248817d0855) (w 0x162e217817d0929 0x163620d818308d1 0x522c7c31d093d 0x15ba2c8c43508b2)) (q (w 0x136a2acc55900ee 0x522c9c4cb0632 0xcda221c4b10886 0x23405b45378a6e) (w 0xccc0f682ee816f 0x7c419b4595866a 0xdc17e459783d6 0x37c07382fc8b33))) (q (q (w 0xb1c10a83108b37 0x167e1a5837c8b3b 0x6722d0c1dd045d 0x2740af45a38306) (w 0xec4287415f82c2 0x4840ba4161877e 0x169e06181108b4b 0x16a60d681b104fd)) (q (w 0x520edc1db0461 0x5d22d5c06d00d2 0xf3a2d6c12d0266 0x89419b43cf87b2) (w 0x13cc1b784e087b3 0xd8c1b284da8b5f 0xd9426f45af8b5e 0xdac27045b186c2)))) (q (q (q (w 0x3ba2d8c5b109fa 0x7942c045b3820a 0x8c411683710b6b 0xc005820300e2) (w 0x9411745b78116 0x1dc2b4808a8b73 0x16de03d85b68ad3 0x8b20a0c1590281)) (q (w 0x80c2dac2310b6a 0x16f62af819c8b77 0x14e22dfc103033d 0x67229cc3bf0762) (w 0x40c0d045c182f6 0x23404781008b87 0x5540ab84148b8b 0x11440ab84548b8f))) (q (q (w 0x172e03e829c8b93 0x7222e6c15906f9 0x8a418885cf8482 0xa7c13c8251042e) (w 0x2ac07945d18542 0x76e02781da81e7 0x174e04982c30581 0x175601a803705fd)) (q (w 0x36c2ce832d01fd 0x80411845d781c2 0xbfc2eb82f88bb3 0xbe407085d08baf) (w 0xdac2e9820105fe 0xcc17f45d186de 0x55c0d040318062 0x177618182fa8bb7)))))) (q (q (q (q (q (w 0x5b405480cb0201 0x177e1df83b7027a 0x6722f0c02701fd 0xefc1d885e382fa) (w 0x179e06a80fc8bcb 0x4f22f4c1070649 0xc0c1d245eb822e 0x12740ab84c48bdb)) (q (w 0xe8c01a829e8bdf 0x17c617f82f901b6 0xb022f9c117067d 0xb022fac36306c2) (w 0x36a2fbc36d06e2 0x155c15045f982ea 0x17f613c81d70bf7 0x17fe149827d0115))) (q (q (w 0x180603f82590541 0x180e1df83bb01e5 0x7ca302c26706b9 0x1fc14e460785be) (w 0x38407280fc8c13 0x37c07180fc8c17 0x182e30583ab0c1b 0x2e4307c0bd01f9)) (q (w 0x2f401180b88c23 0xa82309c0fd0202 0x49a30ac08b04fa 0xdb41d48347025e) (w 0x1866131825c8c2f 0x67a30dc241045d 0x1f40bc461d82f6 0x188613483aa8c3f)))) (q (q (q (w 0x188e0d781b10541 0xaea2a6c2a50a99 0x13c2c846258486 0x80415046278096) (w 0x18ae03b843a8c53 0x1442316c5c102e9 0x129a288c3bf0762 0x18be08482df066e)) (q (w 0xfc6231810507e1 0xfc2318c0e9020e 0xec429a43f18a06 0x12ac1b284a08c67) (w 0x4f40a1815900ca 0x1ec2a5413d877e 0x18d614c829f00b6 0x174c0c585f905fd))) (q (q (w 0x96c04d809d00ba 0x15642b780b70542 0x744116804f008a 0xa9c15481c9047e) (w 0x12740138635054a 0x127c100843d0946 0x18d22fcc4a10566 0x12c11f823b0ac6)) (q (w 0x8042fc82310452 0xacc24f84a3093a 0x140c19245f98942 0x18de0ac84aa864b) (w 0x22a31cc18b02e9 0xdcc2fc463b852e 0x127411f85548c7b 0xa9c0e44555893e))))) (q (q (q (q (w 0x190615382988c7f 0xa62321c1810841 0x13c1164645854a 0x9fc15a82988c8f) (w 0x12742fd8023004e 0x15ba324c5f9087a 0x17fa2b7c49f0096 0xdbc05d464b8086)) (q (w 0x10f431a854b0c96 0x17e432482590c7a 0x100c08b813c8c97 0x1854326c07d0906) (w 0x95c254864b003e 0x18f423685f90152 0x1dc04546498c92 0x22a327c5ab0c97))) (q (q (w 0x127421e80270aae 0x184630880ba8ca3 0x7540e482a50539 0x16ac01c81ff0c22) (w 0x12742ab865104f6 0x18f42fc843d0946 0xbea0eac0270c92 0x14dc2e982a90622)) (q (w 0x3dc04d836b053a 0x6f40df81e901f2 0x89c0ef80bb0172 0x9c019801504b2) (w 0xcc00a807706de 0x128c24e802703aa 0x192431e85f9087a 0x9fc15a829c8177)))) (q (q (q (w 0x542d5825900ee 0x17e421e849d0066 0x17e205dc0bb0c92 0x10f400a80bb0c9e) (w 0x2ee3248207093a 0x12a20eac0a10225 0x8c1b5808b0c9a 0x18f423680bb003e)) (q (w 0x115205dc0a90bf2 0x45c09e80ab0bbe 0x1f4201848302b2 0xdcc236808b00e6) (w 0xd94255836b0952 0xbba09ec36f094a 0x7fe1988335018a 0x12841598201093d))) (q (q (w 0x72209ec13d044f 0x62213dc285050e 0xa340e442ef81c6 0x17e613d827e8bbf) (w 0xcc41cac3010729 0x5641bd82e1094e 0xa8c29d84030696 0x77c14e81e503d2)) (q (w 0xec413c80210aae 0x4f421e849d076e 0xdac254837308da 0xdbc25283650956) (w 0x80424f82b30942 0x83c14885f88c23 0x83c042829c841f 0x91c28584a68c7b))))))) (q (q (q (q (q (q (w 0x8cc10680490392 0x94412c82bb0a96 0x1844107863d04ea 0xd941b784ab094a) (w 0x80424f82b30942 0xeec1d8813d0066 0xa209ec4a3093a 0xa7c0f78635010a)) (q (w 0x127413d81c90576 0xa609e80bb0946 0x174c0f7c21505f1 0x12741b782750576) (w 0x944014813d04ae 0x15ba014c13d0532 0x8a4118855504aa 0x12841598299093e))) (q (q (w 0x1152014c13d0052 0xbfc06580d50c06 0xd2c19e81170906 0x11b425584a5007a) (w 0xdbc2ff84a90ba6 0x92c12b837306ca 0xedc29d82a70bf2 0xa409e84a3093a)) (q (w 0xa942aa8228841f 0x83c25082b3093e 0x18fa014c13d0052 0x40c317420f854a) (w 0xefc1dd80f1059e 0x12842fe820e81e3 0x10f4251849d0566 0x3c219ec029027a)))) (q (q (q (w 0xdcc252846d0156 0x120a078c1cb03b2 0x7660bd818102ea 0x7641cd830105f1) (w 0x1740e481d10ba6 0xa94153842104b6 0x3c42ac853b0542 0x191c2b7845507ce)) (q (w 0x128c24e83b70762 0x8b4010803d0546 0xa409e833d093e 0x8b4010863481e3) (w 0x9dc25082b3093e 0xa409e80f10576 0x10f41c985d681e3 0x44c07f41d98176))) (q (q (w 0x39c0c4809d0be2 0x76425683a50752 0x90c13182530ba6 0x127c2aa856f03ba) (w 0xacc31a807b00fa 0xa7c13c805b0942 0x2ec21e849d0532 0x2ee0788029027a)) (q (w 0x79405d82130ac5 0xa4251849d01e2 0x2ee06c81768053 0xa7a078c2070541) (w 0xb84191413d840e 0x9de06b810083b3 0x16ac036855701e1 0xa413e843d093a))))) (q (q (q (q (w 0xc8e100822884f3 0xa7a113c279044d 0xcf601482270106 0xa402b856f0459) (w 0x127c19e82a50aaa 0x89c13c84a10566 0x224012822a8737 0xe6c150450b8aae)) (q (w 0xcf415285550a16 0x127c014843d093a 0x89c13c84a10566 0x89e11f85528053) (w 0x8a213cc04f0461 0xfec00a433d8486 0xf3c1ea439b880e 0x520dac1b50002))) (q (q (w 0x91c0e44095812a 0xf561708326879f 0xfee26c82b30999 0x10f622182b30a85) (w 0xe92091c12302f1 0xacc258450b84ce 0xacc1f54553896a 0xacc22e43eb87da)) (q (w 0xacc268455988b6 0xd341d245ab89ba 0xefc1d881a08baf 0x11440aa83fc8be3) (w 0x17f60be85468bf3 0x180e1dc83ad0339 0xb02308c2a90751 0x168a160c36b06de)))) (q (q (q (w 0xf2c0ce45a3878e 0x18d61e683c08c5f 0xf3a2efc28b0bbd 0x4e40b943cf848a) (w 0x183c080463d8262 0xdc017822c8c1f 0x192618e83c08c7f 0x7ec326c30905f1)) (q (w 0x194610382fe8c9f 0x11a2329c06304dd 0xf241e184630606 0x195e06c81228cab) (w 0xf0232cc1cd04dd 0x1976230865b8632 0xb3232fc38f0781 0x118c28682cd85c2))) (q (q (w 0x114045466188c2 0x1996038808a8cc7 0x17ee22c84350bf5 0x116c18c81cd0439) (w 0x168c20d46678486 0x116421a85568cd3 0x114c0c9865e8aaf 0x9a41a3852f0cbf)) (q (w 0xa0c1fe466b88b2 0x19ac2ab829c8cdb 0x1641a345578ab2 0x11a4155834f053a) (w 0x116c00a83190aae 0xdac2288201040e 0x10d42fd82f306da 0x116a2abc46108b2)))))) (q (q (q (q (q (w 0x8a22fdc661039a 0x1732330c22d0042 0x1f432f466b8506 0x118418c84690cbf) (w 0xa74100845b0ab2 0x11441a782690532 0x1982337c36b06da 0x28418846718486)) (q (w 0xa7403e81270c2e 0x70c22f8435054a 0xa72093c34706da 0x11a41a3c2a50cbe) (w 0x156418c81270606 0x1914179820108b6 0xdb41b584510cde 0xda42308557000a))) (q (q (w 0x19541b08466824f 0x19840f04127824e 0xa2415d41e18452 0x10d6296845485e7) (w 0x72410b82110531 0x49e22f8459024e 0x7222abc1cd04d9 0x19b42ab461784a6)) (q (w 0x8540f0845b0ab2 0x117423084590422 0x116422f861708ce 0xdac1b481270496) (w 0x7ec0f0412786c2 0x155e0e48227042b 0x1902322c50d0781 0x153c2eb464183fa)))) (q (q (q (w 0x197e04082a08cab 0xe92337c2a50a39 0x19d61a78673855e 0x114233bc3c308d2) (w 0x19cc234836d068e 0x118422d8319024e 0xa640fa821c868f 0xd1e33783468cf3)) (q (w 0x7fa33dc54f0749 0x7842fd467d879e 0xbe414c82bd0426 0x1174230845903fa) (w 0x8341098298857b 0xd1c0e482bd03fe 0xdac093845908be 0x155a15ec36108ce))) (q (q (w 0x116422f85590cde 0x118c3368512868f 0xd84233845d08c2 0xdac1a382bd0692) (w 0x7fc11986668693 0x1174230845f0692 0xd0417c81f506c2 0x49c1b58347057a)) (q (w 0x19dc33e8462857b 0xd8423382bd0792 0xda4093845908be 0xd1e0ad862e857b) (w 0x10d21a4c1550341 0x6cc2e9451380fa 0x4ae048812a8ba7 0xd721acc2c906b1))))) (q (q (q (q (w 0xb241af435d8592 0x78e0d681e286bf 0x36a094c0910251 0x6c412e40db811e) (w 0x2e604680b884bb 0xd6a0efc1ad03bd 0xb14176435b8592 0xbc616282f085db)) (q (w 0x189a188c2c70621 0x6c430c45fb808a 0x181616486048c33 0x17da2fac0930be9) (w 0x24c16045f78126 0x7de0d381f68583 0x14ca13bc04304ed 0x17143094533831a))) (q (q (w 0x16de02285b68b8b 0x14da2e8c6230ba1 0xf440004537835a 0x23400a400187a6) (w 0x26604c8014811b 0x52049c0930029 0x24400a408f811e 0x25e04b80148123)) (q (w 0x521e8c43f0029 0x112c00a43d3888e 0x111e2248014887f 0x5220cc4190029) (w 0xf7c00a4449889a 0x1e00380a6802b 0x29a006c00d014d 0x110405340118022)))) (q (q (q (w 0xf7e0d985f4814f 0xb02220c1b30bed 0x6cc04942c18366 0x68e0d183d08127) (w 0xf4a053c4b7014d 0x130421f43d18976 0x10fe25f844687a7 0x112220cc4230831)) (q (w 0xfa400a4423898a 0xfa61e38532802b 0x1152223c0350b31 0x116430b44498a2a) (w 0xbe2225c2bd08be 0x112c1a1844d83fa 0x24215ec2bd024e 0x17921a1c00d000e))) (q (q (w 0x5fc2a3444b82b6 0x16661a383fc8a67 0x7fa2fac28f0575 0x16340cf45f7861a) (w 0x170e2e183348c27 0x3400880070b21 0x189e0ad86688c2f 0x158a333c3150641)) (q (w 0xc822b1c45908be 0xc0433343218602 0x1ac03385908ccf 0x19f613183a88cef) (w 0xbfc33fc0e10621 0xf02341c2f90d03 0x7c0464685862a 0x14d60ad85348d0f)))))))) (q (q (q (q (q (q (q (w 0x80414f468988c2 0x10d415d824900fa 0x144c14e44358ac6 0x72421a868b84be) (w 0x10d62b1845908be 0x19e4346c24b04d9 0xdcc22e8283039a 0xaec22d823307fa)) (q (w 0xdc423083bd0c4a 0x72421a868b0892 0x119c2b1845908be 0x19e612482ba886b) (w 0x94428e868b8ac6 0x158c22c845f0392 0x9b40e585d88d1f 0x147412582550bf6))) (q (q (w 0x1a3c22e866d0d16 0x158c22c845f0392 0x18fc33085908cdb 0x19b4233468b852e) (w 0xe4c2c685988cdb 0xeac0bd85988d1f 0x115434784690606 0x10d4233866d0ac6)) (q (w 0x11a42e086108b33 0x11422e0c15b0c4e 0xc6423083710b9a 0x11a41c6834b0782) (w 0x11522e6c45b0bda 0x166413383fd0b82 0x116422f81c9086a 0x112c229426788ce)))) (q (q (q (w 0x1f420d83fd08aa 0x56c288441b853a 0x11541f08463086b 0x9442ac862507fa) (w 0x19bc2ac441b8836 0x99c20d828504be 0x158c22c845f0392 0xd2c234426788ce)) (q (w 0x112e0c183468837 0x11222ccc68508c5 0xe92224c26706ce 0x17e430145c186a6) (w 0xd4c1d4845502f6 0xc641e0838d08d2 0xd9c1b1846108b6 0x180e10086828bf3))) (q (q (w 0xbfc2ea817101b5 0xe940738201053e 0x161c23483530752 0xf7c2fc86250a1a) (w 0xaf4232844906c6 0x724133828b0ac6 0xcca224c45908be 0xd942ac4587860e)) (q (w 0x11540aa85108bab 0xf841b3845107fa 0x11242ea862508c6 0x7242b182670516) (w 0xeaa224c45f08b2 0x4e41ae45638272 0x185a2eac3a50756 0x38c1d545f988be))))) (q (q (q (q (w 0x142e132850a8c2f 0x79419846278baa 0x7b4199466d83d2 0xafc17c4683866a) (w 0x82c104821c8d0b 0x82e182844c8413 0x88410e802d03ed 0x4f6040813c805b)) (q (w 0x49c07081bd0621 0x49e15f868505fe 0x5dc0fbc12f0251 0x7c429e444d82f2) (w 0x16c12e41f183d6 0x7f4320868f853e 0xff2348c1c3054e 0xf3c15d82810b9a))) (q (q (w 0x17360df845f08b2 0x112232ec3690cb9 0x86c2e646938d22 0x11522e6c46508ce) (w 0x173415185650b1a 0xd6423384650696 0x19742348693037e 0x1736068831086b3)) (q (w 0x19a21acc3590b31 0x11941b684670b92 0x11a41ac838d08aa 0xbfc2e682f886b3) (w 0x111c06e803a8b93 0xa7c10c82fd066a 0xee12281fd060a 0x99c13d82470575)))) (q (q (q (w 0x166422f84590076 0x11a4232838d06b2 0x91c12284488077 0x16342b242198576) (w 0xd2c22a803b0546 0xdac233846908ca 0xc242ea403b86b2 0x11240e1803b048b)) (q (w 0x8e418a832484cf 0xec2ea830107c2 0xc0c2318267037e 0x99c0df803b0baa) (w 0x118a133c03b0552 0x54c1bf43258d12 0xc96141832486b3 0xaf401d81f10431))) (q (q (w 0xc9422a421984ce 0x864233836907fa 0xdac22e421984ce 0x68210cc2670432) (w 0xaa410c426787e2 0xd8c230403b8076 0x19fa10cc03b0cb6 0xc9617c82ff042e)) (q (w 0x141a2ccc2630bd9 0xcc2283c2650426 0x1a3c14c45cd860a 0xc2c2cd83aa8cb7) (w 0x19360fe864c8b37 0x4a232ec1f50cb5 0x19a60b9817700b2 0x112410e81bf0cb9)))))) (q (q (q (q (q (w 0x118422e8691039a 0xaec11983b506c6 0x8641c684690552 0xec1b2803b08ca) (w 0x177c14486908433 0xec22f84590432 0x197609c835e8433 0x112233fc0dd0221)) (q (w 0x14f2344c1bf0386 0xf3c2e6468f879e 0x84e10981c88b9b 0x862349c30f074d) (w 0xaea01dc03b06c2 0x70c32d42198552 0x196a34ac603064a 0x78234bc51d04be))) (q (q (w 0x147234cc22903ce 0x38406d469b84be 0x9a4131851c8d3b 0x153c2e081c88d3f) (w 0x1a5610086948b83 0x1a6a122c2450391 0x744114469b84ca 0xa7c02d868a8d43)) (q (w 0x1592345c2010a3a 0x80409345658696 0x1a8e102822c824f 0x1a9612d807f0541) (w 0x173a353c2110661 0x6f410a423d847a 0x7c428581c8842b 0x4940bc45cf8606)))) (q (q (q (w 0xde61a583788d53 0x175212ac2550539 0x17ea355c1c3061a 0x8b4139829b00ee) (w 0x9ec15381f90452 0xec22d8689044e 0xc8a0fcc45908be 0xa6e224827383ce)) (q (w 0x1a42356c6910bbd 0x89c14d86af8672 0x117c01d845b0d12 0x19120fcc1f908b2) (w 0xc8a14dc469071a 0x112414d86b183a2 0x89c0fc82bb054e 0x116c22c845f0d12))) (q (q (w 0x184c22a429b8076 0xb9c309c3370206 0x8a41ca866c8d67 0x117c34482270402) (w 0x119c1a5838d08b2 0xa9c224829b0d66 0x89c0fc82bb0546 0x117c01d845b0d12)) (q (w 0x19120fcc46908b2 0x119401d845b024e 0x7a4309412783f2 0x117c34482270452) (w 0xaf4093820108b2 0xec22d81f908ca 0x1a942fd822c824f 0x49c1c784530402))))) (q (q (q (q (w 0xec22d8689044e 0x1194234845908be 0x153c122412783f2 0x916154868a83f3) (w 0x116c3448227024e 0xee22f84590076 0x1a42093c3c708a9 0xa342ef8289057a)) (q (w 0x189a14dc45f08b2 0x7c415482bd0606 0xa6c23383c908c6 0xa6e01d812708d2) (w 0xaa4093c12708d1 0xa6e14d803b0576 0x1152093c1270075 0xaf601d8463079a))) (q (q (w 0xf3c1cac3530bd9 0x116409382a9057a 0x1152093c29b08be 0xec09384670796) (w 0x49e15486248077 0xc341d283890661 0xaf61d985648537 0x5da17ec0d705f9)) (q (w 0x1f4235444981a6 0x96c1504613871e 0x1a2e0ad847e8c8b 0x5e2359c0d502f1) (w 0x42c0cf46b581b2 0x1ae61c7846a8d6f 0x67a2dfc5bf01f9 0x1f415046bb820e)))) (q (q (q (w 0x5dc09781788d7b 0x4400684368d7f 0xabc1d546c188ee 0x1b0600386c0855f) (w 0x5da361c31908e5 0xcb407e46c581aa 0x4022bcc0d50af2 0xea2363c60f0172)) (q (w 0x80434b46c9825e 0xa7c02d82988d2f 0xa2c2e685de8d97 0x1b36027822e8b9b) (w 0x2e2360c4770d81 0x3941d546cf85b6 0x30405c46d181c6 0x1a1415f86808da7))) (q (q (w 0x1a1605780fa8d03 0x1b560bb805902e5 0xa7236bc0e30669 0x90411446d98a9e) (w 0x26c08685948db7 0x192e034864a8dbb 0xec436fc1550339 0x4bc0c546e1877e)) (q (w 0x1b82372c0e30dc7 0x5240bc46e182fa 0x1ba602a80908dcf 0xa8414f82610425) (w 0x1132375c1e50427 0x23408046ed81a6 0x6bc13c46ef811e 0x1a7417c46f1835a))))))) (q (q (q (q (q (q (w 0x1a41cd469d85fe 0x58400a46f38816 0x157c0d040158bf6 0x8c4375822c8deb) (w 0x1bde10082fe8dd7 0xb3a37cc1070a8d 0x40c29942cf8156 0x4a409780ba8df7)) (q (w 0xe861d0865c8177 0x3ba32ec0e70621 0x15c04546fd820e 0x98414f46ff80ee) (w 0x197e32f870184ba 0x1c6001800b00e1 0x186a381c1830c5d 0x19f436c41d383a6))) (q (q (w 0xaae31181bf0556 0x50230dc2410b01 0x4140cf414180ca 0x1b660f485808cfb) (w 0x554382c3bf0b45 0xefc1d885168e0f 0x1c2617383308a2f 0x84617d821105fd)) (q (w 0xc541e682390a31 0x1c2e0e682208a33 0x11b2193c239064d 0xa7a28ac5150aee) (w 0xbea2bbc1fd054e 0xf3427d470d860e 0x1c4603e81768e1f 0x84417d865d02ed)))) (q (q (q (w 0x3400383d28cbb 0x1c21d471389d2 0x11ea38ac48f001a 0x1c5e1198239066a) (w 0x1a1a30fc0910c3d 0x1a1e07e80fb005e 0x1a1a38ac0110e29 0x5e238cc1770daa)) (q (w 0x442a5471b80fe 0x1c762518007001a 0x152a38fc07f0d0d 0x152a390c0430092) (w 0xa82391c07500f2 0x14a4241472580ba 0x12940e684a08a53 0x1ca603e84828e4f))) (q (q (w 0x5ca395c2bd0955 0x2fc07d472d8266 0x61c334472f8186 0x1886310835c8e63) (w 0x1b72399c0cf0201 0xc2c17d46dd861e 0x1240454735819e 0x33430681768e6f)) (q (w 0x4b6096872c8e73 0x4021adc62106b5 0xc1c2ca46218162 0x14b4294472d8146) (w 0x1cee1e783368a53 0x14ac241819308d9 0x1cf618183328a57 0x10ea39fc1330c21))))) (q (q (q (q (w 0x1b439b474180f6 0xdcc1b2815e8e6f 0x1c840c7854482bf 0x1cda2a2c0e90092) (w 0x6442fc473780fa 0x8404545f98e3a 0x1d16028808a8e87 0x1b43a147478dd2)) (q (w 0xfdc1a583f28e87 0xdf61d9837c8e93 0x1d2e23a819708b9 0xbfa3a6c0750d65) (w 0x2d407f474f81aa 0x7401180fe8ea3 0x1d562a783aa8ea7 0xcca3abc0cf0e19))) (q (q (w 0x158c2f647598186 0xb8c19945638606 0x1d761e782ba8eb7 0xc0c1d34395872a) (w 0x1d8619483a48ebf 0x10023b1c2010459 0x11723b2c4970506 0xd9c1b984670506)) (q (w 0x102a3b3c45107fa 0x12823b4c3ff06e6 0x1db6236876b86e6 0x6343b682830955) (w 0x1db60c684030326 0x6343b6836708d9 0x7b417841938326 0x1dbe385849e8edb)))) (q (q (q (w 0x1dc60df81c30491 0x2323b9c279093d 0x3fa3bac07700f6 0x22a060c0c50182) (w 0x3e40bc477780d2 0x1de603381210116 0x1dee23a818f0941 0xeaa3bec0d50c79)) (q (w 0xb0c1ef477f8312 0x1106161844087bf 0xe82160c2c30581 0x9c36743a184d2) (w 0x14ce1e385328d9f 0x1c221a1c0110685 0xf0c2b247818482 0x1b7605186dc8acb))) (q (q (w 0xc9a2a2c5450a29 0xf0c2cf4327862a 0x84e31182128b3f 0xaaa37ec1910df9) (w 0x26c39642ab838e 0xe661e383988e5b 0xd22077c19101dd 0x6442924349831e)) (q (w 0x1e161e585c28f07 0x1bb21a1c0a70685 0xf343c146ed8016 0xb5c1a285d28f07) (w 0x1c562478714868b 0x12643c3c1830731 0xb3618982cc8f13 0xaf23c5c2a90d95)))))) (q (q (q (q (q (w 0x804375478d8546 0x14ae0b2852a8f1f 0x1e4600780130a95 0xde61b683790951) (w 0x12b429581930766 0x63411983350606 0x1e4e0c684ab05be 0x1e4a3cac233066d)) (q (w 0x1e4e295879506ce 0x12b41b383790955 0xcdc19a82df0606 0x14ac0c681930766) (w 0x17c030873a86f3 0xca403b80670026 0x2b40a585950e3a 0x1d5c1b883790946))) (q (q (w 0xd9c0b285290882 0x1dba030c18d0a56 0x3fc0a5c03d009e 0x1e4c1df83bd00c2) (w 0xdc425281650a52 0x63429583730942 0x16c0a5808a80c3 0xdcc25284a100c2)) (q (w 0x6341df83bd06e2 0x19c0b285290f26 0x194c04540618a56 0x12940c983bf039a) (w 0xd429884a10166 0x3f407f80b10a96 0x14a403087210a56 0x9e20a5c18d02ca)))) (q (q (q (w 0x127a1bcc6470c36 0xe429883790296 0x2cc058854b006a 0x18439080ff01fa) (w 0x14ac0c681650a52 0x52e1df826e80c3 0x186e16282c70665 0x2de04e8371016d)) (q (w 0x12823b7c3670a55 0x1e443ba470b8e16 0x5ae1dc816a8eeb 0x242329c3bf0ca5) (w 0x3f405880350f22 0x16602c872101fe 0x59429480b10ee9 0x5423bac18d0a56))) (q (q (w 0x1294170877506b2 0x12ac0c983b306e2 0x1dbc03084a700b2 0x63429581650a52) (w 0x152c01a868680b3 0x16403580670f22 0x6340b285290a56 0x72c0e6877280b3)) (q (w 0x2cc01c84a50296 0x1c842a580ff01fa 0x1ac03780670942 0x14a4295819300c6) (w 0x22c1acc18d02ca 0xdc4295468780b2 0x12941b9870a8edf 0x8e429583bf077a))))) (q (q (q (q (w 0x5942948561093e 0xf41f3876f031a 0x129c02c83590d0e 0x23a02cc061031a) (w 0xefc32c406180ce 0x14a603b856086b3 0x6fc0e182610cf1 0xbe401c80da84c3)) (q (w 0x12c0e9465985f6 0x6540c6845483a7 0x19e61008646832b 0x1a1e033806b0ddd) (w 0x14c4031814b0941 0x1b3431f81cb0ac2 0x64c1f38239093e 0x10c119852b031a))) (q (q (w 0x4ac0a841cb832a 0x1ccc089809d0186 0x1c842a580b100d6 0x8e4294849e8e17) (w 0x72c385806707ce 0x14ac0c6816506da 0x59618f819500b2 0x14220e5c04d0b71)) (q (w 0x84418845298402 0xb8427e45b985f6 0xf54255470b89e2 0x6341de83b3094a) (w 0xdc40b280590206 0x1bba0b2c52b06ce 0x4421143d58022 0x1dce2758007001a)))) (q (q (q (w 0x1baa2ddc0030b75 0xd2c27147758406 0x64c0a5479389be 0x14ac29884a1039a) (w 0x52e0c6876f094a 0x52c3cac0630115 0x6541bc849f0297 0x14c43b78165094e)) (q (w 0x15423cbc18d0a56 0x1e5c04586870296 0x6343c881950a56 0x65403b86ee8297) (w 0x1ec0a5818d0f22 0x1a3402f414b8296 0x128409a81cd00ee 0x46c1b9849f02a2))) (q (q (w 0x1c8402780f700ce 0x14ac0c983bf0296 0x43438e876f094a 0x6540b284a7021e) (w 0x5aa02fc18d00b2 0xdf40a98151022a 0x32c0c981810696 0x108403984a90202)) (q (w 0x22c0c683670956 0x14ac058836d00d6 0x46e02f81950092 0x158c181829505f1) (w 0x43438e811b095a 0x1640b284a7021e 0x1240458441031a 0x14ac02f806b032a))))))))) (q (q (q (q (q (q (q (q (w 0x17e029817480b3 0x46e187835b0d25 0xd6209ac2e1064d 0xd2c276414b8506) (w 0x24a0b2c4eb09d2 0xb0c003800d0022 0x63608c834282d7 0x13da0c9c0110119)) (q (w 0x8c20cac4fb0696 0xbb21acc04d0bc2 0xdf61c582bb03da 0x108634c81ad0451) (w 0x14ae03f872502e9 0x17222a8c0d50e31 0x17260d981af0372 0x8ae2ce82d90455))) (q (q (w 0x5cc0bc802f0c19 0x14e029817885b3 0xc9a2cec1210e35 0x39417d41098212) (w 0xa0c2cf40e58b72 0xc8c0d681e08b3f 0xe2a306c2010bc3 0x19f21d0c3a1056a)) (q (w 0xff41ed84030306 0xefc1d882010c8e 0x1a36154841707f2 0x100c1a5878707f1) (w 0x10541db836b0826 0x10342a6868c882b 0xd9420a4407880e 0xacc15484170816)))) (q (q (q (w 0x101e15184070812 0x1036135806d0de5 0x10560088007011d 0x4400680070885) (w 0x2ac239468d899a 0x1640b44693899e 0x1a6608b813e82d3 0xf422f5c0590bd5)) (q (w 0x13940068011000e 0x1c4e00887128de7 0x140e3188503094d 0x18c61e683cb09f1) (w 0x1c6e0e683190441 0xb62390c79306f5 0x3642b542d981a6 0x1c9610086ca8ad7))) (q (q (w 0x16f23b7c2010cc1 0x40c29945bd86c2 0x1e5e10086708f23 0xf1c3ccc0590339) (w 0x434222479b82fe 0x1641e0479d821e 0x1e861b0855e8f3f 0x1e6c3d1c1550815)) (q (w 0x1e9625084750916 0x8523d3c1570f35 0x1b7c20547a98476 0x1eb6172873c8f57) (w 0xcd23d7c01f0da5 0x1ece12187b18606 0x1e7a3dac2270575 0xb9c39d47b78722))))) (q (q (q (q (w 0x102c0aa81988e77 0x5f423a80590206 0x666250848b084e 0x1ee60be810b0a8d) (w 0x5f423a80590f55 0x1eae250848b084e 0x17b41cf83810665 0xd4c1c1875c8703)) (q (w 0x138426e83810752 0x12d426c83cb079a 0x66425087a509c6 0x5f43cc41998f56) (w 0x1e9415484e28703 0xe4426f41998332 0x1ec01886ea8707 0x1bae08283ec873f))) (q (q (w 0xcd42cb82170391 0x3ae07585ea842f 0xcda10bc265042d 0x5f421342658486) (w 0x19ee184867a8bd7 0x15923ccc79101fd 0x1be426e456582fe 0x4dc09983a68df3)) (q (w 0x82e10585c0826f 0x1640ce815b0815 0x1284245817f078e 0x42c1f647a589c2) (w 0x1e963d284e28f57 0x196417d80dd0e59 0x6641b387a48e5b 0xf2c2f585468f4b)))) (q (q (q (w 0x164c3d984dc8a8f 0x1e722f5c4db0626 0xc4c2f584dd0ac6 0x158c3bf45eb89b6) (w 0x1ece18186dd0eff 0xdc415485eb0781 0x138425083cb00b2 0x1e941b684df0722)) (q (w 0x151a2f5c48b0332 0x13842f5845d0dd6 0x6641b384a10916 0xdc415487b28a8f) (w 0x8943b845eb8332 0x98c14c81890c16 0xe942ea82bb0272 0x17ac15486270756))) (q (q (w 0x4e63d2819906da 0x6641b884410e59 0xaa41d5817b0df2 0x1284245813908ba) (w 0x4e62a383b10f4a 0x7622f5c7a50606 0x136c2f584dd0f56 0xec4250819906e2)) (q (w 0xc0427085470776 0x4e60cc83670272 0x176a077c04101dd 0x37c0c541d9820a) (w 0x9c21ddc17502f2 0x1d422a3c1a50352 0x11c30745eb809a 0x1bae0c184248c4f)))))) (q (q (q (q (q (w 0x5e237cc0e70315 0x3540bb872d8dc6 0x39c071875a8ea3 0x1e9602681008eb7) (w 0xc74267c31b099d 0xf0432484ce8f57 0x171c34583fe899f 0x171c31b84028c93)) (q (w 0x1a2e068870c8c6f 0xff6201819107f9 0x1056053800d0829 0x1c4a292c1570a49) (w 0x414077471389d2 0xc7418b84d081df 0x127c02083e68f67 0x16440c8854a8f77))) (q (q (w 0x10b40c184fa8b23 0x1efe1c684de8f7b 0x1952167c1cd059d 0xe44269430d861a) (w 0x1f060be83dc8cab 0x1dca292c3cb0a49 0x10fa360c6c102ae 0x4600680070022)) (q (w 0x120a0dac24d0369 0x37420a424d8722 0xbb604e82ec81bb 0x1f0e38a838f089d) (w 0x1f161c8838f09fd 0x1f1424c838d0929 0x4627380108f8b 0x19623e3c1cd09dd)))) (q (q (q (w 0xc42dd46598606 0x9a6134835e8f93 0x3405380070325 0xd7e100869c8327) (w 0x8041b985bb0d39 0xe0c24547cb86e2 0x1f3604782fe8707 0x140a3e7c38d089d)) (q (w 0x1640b6450381d2 0x1c6e159871a82db 0x17a10ac1b90429 0x6e43d4405f80aa) (w 0x143e0c8850e8f53 0x46a2cac61b0b29 0x97c130411b8142 0x1de603a877884c3))) (q (q (w 0x76239dc1bf0e75 0xc7407741d98322 0xb3e18c82ce81df 0x14da292c1970a49) (w 0x6440cd45378c36 0x1f461e1837a8337 0x1a622edc18f0bb5 0x6dc39d469980b2)) (q (w 0x7661e581d88e77 0x85a2edc3cb0bb5 0xcc32f42178c36 0x18603580608fa7) (w 0x1dc23eac0e10829 0x18141ae82bb0d3e 0xf92302c2a90c22 0x10023ebc3f30722))))) (q (q (q (q (w 0x1f6e20987d98722 0x5ca3eec3710a19 0x1d9424547df828e 0x4bc05b81508917) (w 0x1d9611c871a816f 0x15723f0c0e70b71 0x48404847e38552 0x13bc18c84d08fcb)) (q (w 0x172438c45058a0a 0xc6426b45c981aa 0x1fa62e982fa8fcf 0x13ea3f5c0470b75) (w 0xe3428047ed871a 0x1f9e3f384f48fdf 0x1fc624983130921 0x1c5638a83910e25))) (q (q (w 0x1fce27883910921 0x1fd627b83910925 0x10523fbc2a90e49 0x23c2dc40cd819a) (w 0x1fee0ad87828ff3 0xe6e2a5843f0736 0x1ff6101807b053d 0x484033877902a1)) (q (w 0x129c0c884628ef3 0x1ffe06a86f688c7 0x197a400c6f10ddd 0x200e32b800b040e) (w 0x5dc0ba8121011d 0x201603f843e82ef 0x195424448078102 0x202603b854a8cab)))) (q (q (q (w 0x5e2328c0d70ca1 0x14c2405c0d50242 0x7940ef480d8086 0x79610085b483bf) (w 0x24205bc5ad016d 0x3540bc82ff035e 0x40c29b45b59016 0x17dc0e4480f8342)) (q (w 0x177406f811a8bef 0x2b407d46598cb2 0x2c32f4811821e 0x188c38881770072) (w 0x112622481769027 0x205624883190911 0x127a098c1310d91 0x1efc27146c98e4e))) (q (q (w 0x18ae02c862a8e4f 0x6223dfc55b0f99 0x93c0da47cd8266 0x10942f28488836b) (w 0x205e01481390566 0x84e10082130645 0xd1a40cc26104b9 0x1224212840902fa)) (q (w 0xa409c82b309aa 0x143a40dc367077e 0x1354204881d82b6 0x1da240fc3b10566) (w 0x156440f84e1103a 0x206c2b680490052 0xd9c09d83b107d6 0x1f43e5476980d6))))))) (q (q (q (q (q (q (w 0x1104035804b0116 0x62430247cb8ed2 0x19c434a8113013a 0x2c407f87330402) (w 0x1f4220836d0f96 0x1ac3b4804b0116 0x7742e9460586ce 0xc10085d90d3a)) (q (w 0x180c0b886108ed3 0x3323e5c20105fe 0x33607f81010186 0x10ce24c85e50865) (w 0x181228cc2e10a31 0x6f433d460586e6 0xedc3c4841e8cf7 0x206e03d86628f13))) (q (q (w 0xe62400c04f1001 0xaea3c4c7890b0a 0x1f041f2481d8a9e 0x197a3e0c19d0a22) (w 0xa8240fc00b0102 0xac0f947018e02 0x1e261db87888057 0x20860d681af0451)) (q (w 0x95234bc2a90d2d 0x214109425580ee 0xaec11f858103ca 0x15741b686050d2e) (w 0x1a5e1b982138552 0x1b2c380807b0879 0x145e28b84089047 0x16d408581390566)))) (q (q (q (w 0x15a4028802907d6 0x174c103843d00ee 0xaa434b88230b56 0x1352412c60506da) (w 0x2094413c4e10566 0x156c35646978d2e 0x1a5a356c2a90aba 0x174c34a837306ce)) (q (w 0x17d234ac37306da 0x1352106c1bd041a 0x132a28bc2b30a2e 0x145c26d84e1026a) (w 0xec401483eb0216 0xd9c1b986950b56 0xefc1d887c0826b 0xa1414385f68a2f))) (q (q (w 0x1e2234ac2430512 0xf4c04781790696 0x1a5e04884230a92 0x34440980b70315) (w 0xbfc04280870d3a 0x174c10081e506f2 0x4d41b686050b6e 0xcc20f2c3730426)) (q (w 0xc32109c2c5058e 0x4d435685df051a 0x794154855b07f6 0xdb435585ce861b) (w 0x4d4154855b061a 0x1092186c1e507f6 0xacc26b84d50e06 0x202c0a8813902a6))))) (q (q (q (q (w 0x14402e859701ee 0x9542b4829d0392 0x81c21e806700ee 0xd9c18683fb077e) (w 0x18141b688230ab6 0xc360f281350052 0x208c18681c30419 0x7941b3836d0c0a)) (q (w 0x112c212420d856a 0xacc26b84d50812 0xc361df80290272 0x112e00780130879) (w 0x19c045880b00a1 0xd9c186807d087a 0x83415d82a90c0a 0x5340bc459783ca))) (q (q (w 0x1ab63e980390116 0x1f42cb800b0cbe 0xaa41b3836d061a 0x8360f2820d0576) (w 0x5ec080867d0ab1 0x1ec04582ab029e 0x208c21e80330072 0xfac1df83b104aa)) (q (w 0x8341e782a50052 0xdb4302844b07f6 0x10f20a7c1e5026a 0x1f414f82550d5a) (w 0xfec10683cf054a 0x4d41b686050896 0xd9c186413583ca 0xdcc0f2814f026a)))) (q (q (q (w 0x80c31f829e826b 0x79602286a2829f 0x182209ac3710269 0x80c40f420d84b2) (w 0xc16182827a8557 0xa1c27584c50391 0x1c0c27a430d8512 0x1ef4317443d8856)) (q (w 0x112e3198029077e 0xa421685e50925 0xc143c245178a2e 0x10f2182c3bf0426) (w 0x95c320443d8896 0xa142ae81f904f6 0x95e0ac870483f3 0xa041df83050879))) (q (q (w 0x7e4320830d0052 0x9d41b782850ab6 0xad409a80290c92 0xe6213ac2bb03f3) (w 0x13b4214818302ca 0x10320b2c029076e 0x10ec20c84370dc2 0x4c2d4862300fa)) (q (w 0x5940e48009001e 0xa941b58029026a 0x7e413a82a3054e 0x17d20b2c1f90432) (w 0x5941fd8553041e 0x192403e881683f3 0x94c13ac029053a 0x154c107813503f2)))))) (q (q (q (q (q (w 0x12220fcc16507f6 0xacc26b42858dc2 0xaec12f8274854b 0x7e434881c9026a) (w 0x5941fd8553041e 0xefc32485a283f3 0x9d6014825f826a 0xc16280825f0861)) (q (w 0x1d241fb878707b9 0x25c3fc430d876e 0x116419e839a87f7 0x4c0d786f1098a) (w 0x7e400481ad001e 0x13b43838428867b 0x86419e820f08ee 0x4d415d8029080e))) (q (q (w 0xa3c34d81f8867b 0x203a0b2c33d02ca 0x106c23241f983d2 0x4d432485f0867b) (w 0x163419e83988737 0x17141cd810508d2 0x21c34b82a10072 0x1a4036827d0106)) (q (w 0xe6e09a830d076e 0xa8c02180490d2d 0x19240b0833c881b 0x17fc206837b026a) (w 0xe6c13f82590526 0x192415183b1061a 0x3c434b4161826a 0x1a4036827d0106)))) (q (q (q (w 0x75c13f40f186d6 0x1dc04282930dde 0x9fa13ec287036e 0x1034024825903f2) (w 0xec4328827d0116 0xa1c0df81b7077e 0x7e609a864906de 0x1f403d82950d39)) (q (w 0x6430381608527 0x22c018805103ae 0xdac160836f0526 0xa415d82a301e2) (w 0x5940db82870432 0x65621a819482c3 0xe643c4817b0d89 0x10d427d41d7876e))) (q (q (w 0x7e413e819503ae 0xb0418681610ca2 0xa8c20380f106d6 0xa1c10c80290576) (w 0x8641828165036e 0x3c60b282870052 0xfaa0b0c09307f5 0x4d401486490a22)) (q (w 0x75e15284e2832b 0x7e621382b30849 0xa407881d704be 0x174359805084bf) (w 0x6542e785aa84fb 0x8640e081bd036e 0x3c6078816504be 0x21c13f82910575))))) (q (q (q (q (w 0x73c1438229045e 0x252043c16501e2 0xc1c150811104b6 0x7a43368537010a) (w 0x1d8c0f2864703a2 0x6fc0db82010646 0x73e0b280f103a6 0x24a0e9c6e90115)) (q (w 0x79433080850c8a 0x6f410087630c06 0xaa40e780f102ca 0xa7412d8014837b) (w 0x79c290804b010a 0x6dc0de87fd0576 0x3c40b281c1037e 0x5609a80290c92))) (q (q (w 0xdd407886b102c9 0x560438135002a 0x1b7a043c6490341 0xacc23940f18306) (w 0x102a0b2c13508ea 0x168a0dec4090566 0xd8400a41cf82aa 0x75c078816483cb)) (q (w 0x101c154836503f2 0xa400a83bf0762 0x664159828481e3 0x18b20f3c165026a) (w 0x1f414e825d00ba 0x6f4145815503ce 0xbcc15d81f902ca 0x541df83b101e2)))) (q (q (q (w 0x14aa078c1e50052 0x38404785a70742 0x1a740f482130e76 0x191c33882ff05f2) (w 0x80419186030c1a 0x16dc1ef83631042 0x5415482a706ca 0x196a070c0f103ca)) (q (w 0xbcc15d828b0402 0x540f280f101c2 0x38603c843e802b 0x3c627384bf0391) (w 0x7e20f2c0650d31 0xadc00a422f83ce 0x209c12b816484b7 0xdac0eb81f90052))) (q (q (w 0x14e212bc36b037a 0x107a12fc1350c92 0x19241df825f0b46 0x4d43248433026a) (w 0x8bc014425f8052 0x97c1b281bd06ca 0x197406a8266845f 0xefc1d883cf0582)) (q (w 0x94403e8623002a 0x28c094863884bf 0xa4324825f014a 0xa7412c807d026a) (w 0x9d40fc425f80fa 0x95c12d825f03ae 0x73c0fc422f845e 0xd940b281bd03ae)))))))) (q (q (q (q (q (q (q (w 0x5961df822f0052 0xb0c2ab82530cdd 0x80430186810366 0x8fc121823b06d6) (w 0x22a0e7c01502ca 0x8be03681d78096 0x58402581dd0bb1 0x174c10787fd0d96)) (q (w 0x80430181b30586 0x8fc121823b039e 0xbe20b0c01502ca 0xf3a0b2c2c3058e) (w 0x156c00a85ed069e 0x73e0b082a90aba 0x73c2d583610329 0x1b740c4419586d6))) (q (q (w 0x158c181865906b6 0xa20e7c1610bda 0x58415481cf0a2e 0xd9432482c106de) (w 0x73e0ca81350052 0x9642ea82f50899 0x1f414f829d04a2 0xaa409a8365039e)) (q (w 0x206209ac19502c2 0x58415486190bda 0x1413e8568839f 0x1f409e829d039e) (w 0xaa40fc802903ce 0x65409a81bd02c2 0x44c07f87688053 0x176404e8099004e)))) (q (q (q (w 0x94c30880850312 0x157403e82270d3e 0xa642cd855b0ffa 0x80415486cb053e) (w 0x540b080290486 0x11b2014c3c1002b 0x1e4419a41358c6e 0x58600a879e827b)) (q (w 0x65624f83190949 0x6f61e283c7094d 0x73e24f83cb09a9 0x79e2bf8631094d) (w 0x6220fcc3030d05 0x149c2534257813a 0x14041e584ac84b7 0x1bac26b425f8afa))) (q (q (w 0x9d60c886ba84cf 0x9f61f780ab07c5 0x12b2142c0c105e1 0x23a0dec1bd0e1e) (w 0x5ec38c429181a6 0x133a149c19d0206 0xa4c0d042a5802a 0x159c18187548527)) (q (w 0x9b600a826c854f 0x9c2137c01504dd 0x5410f4271802a 0x88600a8220843f) (w 0x88a10ec0150439 0x540164223802a 0x82600a8208805b 0xea159c0150f6d))))) (q (q (q (q (w 0x542a3403b802a 0xc1600a863485e7 0x40200ac0150a35 0x4840a48091003a) (w 0xcf600e8620861b 0x12a214dc29b0bbd 0xaa41a7c4ff078e 0x83a1adc28d0c4a)) (q (w 0x1a9a1bdc4c109d2 0xe1e12185df070e 0x7841c3837b0c49 0x13a41b2836306b6) (w 0x8620f0c2430982 0x130440e4219851a 0x8642a7829b09d2 0x8661a784c109d2))) (q (q (w 0xf402080cd0075 0x1c4c0c480bf0e36 0xca4187838b0266 0xecc2d883a50752) (w 0x8cc26984e906ee 0x153c1a9836309e2 0xa2c1f9824703c2 0x86426084e9079e)) (q (w 0xf1c25040bf869e 0xf1c23640cd89c6 0xf1c20b41e18902 0xf1c25242198806) (w 0xf1c251429b89ea 0xf1c24e432989da 0x194137435b8992 0x135c02083f686f7)))) (q (q (q (w 0x1d721c3c7bb078e 0xf1c24f43998ab6 0xd8405f439b89ae 0xec60fa821c817f) (w 0xaa138c1cd04e1 0x640f9402b83c6 0x92c13843b78042 0xefe2e6838a84e3)) (q (w 0xf0607d87af01f9 0x1b5a1e2c0d70b05 0xc5c01443eb861e 0xfee18e802887df) (w 0xc12203c0790d69 0x7ac13943058322 0xbe418485de83d7 0xd8c2e984c109d2))) (q (q (w 0x103601e822284e7 0xa7a20cc2330439 0x1d94253441b80fa 0x129c28183268853) (w 0x1c8c401854a864f 0x10ce037806700d6 0xeea029c12100a5 0x8e411044358552)) (q (w 0x8e603f808c8443 0x1d320a3c14702f1 0x120c033851500aa 0x47c006443d80b2) (w 0x183c011808d03ee 0x148c36286b30e72 0x14542a2808301aa 0x164241849d0946)))))) (q (q (q (q (q (w 0xcc40f4083887a 0x120c21980828067 0x1f4c048408380b2 0x204c06f81790242) (w 0x1c34214409180fa 0x142b783e701a2 0xf4135849d0122 0x120c03e80830116)) (q (w 0xdc42e984a500b2 0xaa440c85ca8123 0x4640c585dd023f 0x2441b885d302f2) (w 0x1f4041808b0096 0x9ac00280590906 0x62c39e811e8853 0x16b42d381630192))) (q (q (w 0x10a40b7815106ce 0x12c024801f0122 0x120c03e80830116 0x47e135800500b2) (w 0x106c214c1f50445 0x1f4045803d077a 0x10ce04180590906 0x7cc16f82eb064d)) (q (w 0x10cc15a82b7041e 0x115408f8175031a 0x642b786c907ce 0x1402580490042) (w 0x9ac1d9849d0946 0x120c03e80830116 0x66048837100b2 0x1de2010c7d30a95)))) (q (q (q (w 0x47e03e80b70b5a 0x106c12a82f50ba9 0xd9c0c582a902eb 0x840908179023e) (w 0x9ac04880191026 0x120c03e80830116 0x145200cc36d00b2 0x120c03e80190d66)) (q (w 0xe8c371402180b2 0x35436282fb01ce 0x49402e85d30c12 0x145404585450042) (w 0x120c03e80830032 0xd8c395402180b2 0x12a430482a30a76 0x1acc354817b00ba))) (q (q (w 0x14542a280d50d8a 0x120c03e808b0032 0x66010808300b2 0x1daa010c0590e51) (w 0xc1c32e40838032 0xaa4371809185f6 0xdac0fb82590c12 0x35438881790582)) (q (w 0x120c00c84a10042 0x66041851500b2 0x177c14486af017d 0x6f4194825f06b6) (w 0x30c13483be8043 0x3d433f4083813a 0x20c100876305fe 0xd8c2e9826506b6))))) (q (q (q (q (w 0x2fc19c83290c4a 0x6f4010824304be 0x47c173820e823f 0x6f4194835b0c4a) (w 0x86208fc02104be 0xf1c24c412580ca 0x9c414d41f78906 0x49408f839b06c6)) (q (w 0x33412f836703c2 0x5b6039816c8433 0xbfc06582190542 0x45c1b185d3075a) (w 0xce41b381e103ee 0x86612f81bd017e 0x2e400d86cf03e5 0x148c17a82188037))) (q (q (w 0x20c00d81110202 0x1c2439d8367060e 0xd8c1ad820f05ce 0x2fc19c83290576) (w 0x6e12f81bd0042 0x1cec1db80830055 0xd8c00d820f05ce 0xce4194835b0576)) (q (w 0x8412f81bd017e 0x1c6c14d401b823e 0x8cc08f839b019a 0x6c12f8363007a) (w 0x10541ab83be8043 0x1d5c080810f065e 0x2a4055803b01fe 0x45c34c814302a6)))) (q (q (q (w 0xd6c00d83cf0766 0x174c14d80210652 0x6f405f833906c6 0x97c1b381e1024a) (w 0x15e401d402b819a 0x1c6c10e838703ea 0xe6c06683b3075e 0x7dc0de8233023e)) (q (w 0x97c1b1829b0056 0xa6a00dc0210036 0x33412f81cd06c6 0x6e00d811f0736) (w 0x1e006800707a9 0x3612f83650035 0x84c4108695024d 0xdbc1b281e70486))) (q (q (w 0x49c0f3401b801a 0xf340784021801a 0x44c1ac402b8aaa 0x23c06d8189013a) (w 0xa7c36582ff0f96 0x1f24100830b0752 0x8fc01585c106a6 0xaec3d4855b0aba)) (q (w 0xd8c006821b0552 0x49c010801b07be 0xa340f34021801a 0x1dcc1e5871c8057) (w 0x2e60f580208107 0x196c0e4834d0cf5 0xaa4145855b0aba 0x2e4010801b03ce))))))) (q (q (q (q (q (q (w 0x196a05cc201001a 0x6c154828b06c2 0x6e100800d0042 0x25c04a80990105) (w 0x19c4410814f0d96 0x2e400d82430552 0x152a00dc00d0402 0x722010c4230796)) (q (w 0x3c41e684a3093a 0x12841e684dc812b 0x2e60e185ce8133 0x2400780130041) (w 0x71c0dd80b88043 0x192409a40b9801a 0x27c0518082819b 0xac43554083814a))) (q (q (w 0x3401080830b9e 0xe242a785ec81b7 0xc0c29e851f058a 0x36c14682b9001a) (w 0xeac071841481b7 0x1ec42bd856305ca 0x7c42fb83030a7a 0x8400680b90572)) (q (w 0x36c19c80bf0106 0x13ba05cc00d0552 0x134205fc4a5079a 0x36e00d849f079a) (w 0xa2418485d70d21 0x79c14580950562 0xae05c800d0056 0x1dc204ac3550e7d)))) (q (q (q (w 0x2e601582bb0036 0x73405c83b10cb5 0xd941b080bf0132 0xebc15d823306c6) (w 0x3415481e70056 0x1cf416985948133 0x37c04d86d10bba 0xc0c2b182af0312)) (q (w 0x20c15485cb0eba 0x2e6015800d0042 0x2fe00683030131 0xe6208fc3530ce5) (w 0xaa408f83a50592 0x2fc04c802b001a 0x2e42cc875c817f 0x2fc04180210552))) (q (q (w 0x86006802b0132 0x82a041c2a90eb9 0x1d841c540998606 0xd5415d83a90266) (w 0x13341ca81ce8173 0x8406d801b0962 0x34154800d0056 0x170200dc029001b)) (q (w 0xd9410a83030f02 0x8641083630426 0xae17487590715 0x2fe181851f0ea9) (w 0x8206dc5150075 0x1d5c22d40218486 0x12c404c411f8f56 0x63c0144125899a))))) (q (q (q (q (w 0x841b38473093e 0xb9c1c54127801a 0xac3468099026e 0xae18184cd0962) (w 0x1a34174810f0e79 0xf7c08f802b06aa 0x8409387ab08b6 0x1a4c076402b86c6)) (q (w 0x40c24480d508b6 0x134c06581f90722 0x63c1b085dd024a 0xf7c1da849f08e6) (w 0xac1b1802106ce 0xae1b687a08043 0x1a1416a85870889 0x26606a879d01f6))) (q (q (w 0x1aca076c3fb0995 0xd24205411f8e3e 0x11d42508107001a 0x354149412588ba) (w 0xbea09ac4b5024f 0x1e8c23a413787be 0xd4c11341bb8942 0x1e920dec2bb0752)) (q (w 0x6ec09a41cf816a 0x494006877b0942 0x3542ee41258332 0x49426e8199026b) (w 0x78616585ae8377 0x40c3bd86f50941 0xb7c2af87d083cf 0xa5430441f786ee)))) (q (q (q (w 0x4bc2a186b300b6 0x15cc38c801f0062 0xbfc25a832d0bce 0x79a02dc0d505f6) (w 0xcda0f3c3c306ee 0x1a1422281f700b6 0x6643ab80d503ce 0x128202dc12509ba)) (q (w 0x79e23a81030bb6 0x138c0f0879300b5 0xddc1ba405b8376 0xcac1df41bb80b6) (w 0x12d417d812d0c7a 0x137406a879d09b2 0x164c10f41e189c2 0x8cc11281f50996))) (q (q (w 0x3f419b803d05fe 0x35409284dd0782 0x16c092819903c2 0x79c270405b8376) (w 0x1c64097811e8377 0x2641b184b50376 0x35409284dd0ba6 0x7e202dc19900b6)) (q (w 0x136425a87550222 0x61409284dd0606 0x18ba04cc199088a 0x7641f6411f82ae) (w 0x117428783ec8377 0x11d40ab800d00b6 0x174c1b184e10942 0x11743a580ec83b3)))))) (q (q (q (q (q (w 0x49426e824300b6 0x128407783ec81db 0x80426580cb08ba 0x1c9c2ee830305f2) (w 0x16c09284dd01da 0x31404c40ed83b2 0x17743d8853d01a2 0x16c09284dd0e4e)) (q (w 0x266014819903b2 0x766076805b0e96 0x128402d874b0de9 0x76418d84db06c6) (w 0x49426e83370206 0x766076805b08ba 0x157c2e183030e41 0x3b402d874b0942))) (q (q (w 0x76417184e105be 0x2620ecc12509ba 0x3b40ec84db0636 0x3402d845d0e96) (w 0xd443ce855080b7 0x66402d875f096a 0x16a04cc12509ba 0x12843bd800d0b7a)) (q (w 0x117204cc09902f6 0x128419c85b10376 0x26604c847500b6 0x109c25085a309c5) (w 0x1dec04c805b0056 0x1acc01186e88057 0x178c20e40238a46 0x3402c846d019a)))) (q (q (q (w 0x1854038405b86c6 0x5fc0b440718072 0x1bb41b485c48133 0x11c401140ed81a6) (w 0x158401285d8824b 0xcbc060876c8333 0x11b2060c36305ba 0x11ac20e800d0bfa)) (q (w 0x13c07f85230206 0x6ec01385d88377 0xb6c08041bb809e 0x13c2ec804f0d8e) (w 0x1dc21b41d98376 0x6ec0ec80d703c3 0x13c23884770f1e 0x3406685e28377))) (q (q (w 0x40c38b821c83b3 0x73418c82f50a66 0x11ac02d84790b8a 0x7d4240802307c6) (w 0xa8404582a90056 0x1dc2b4864b0dfe 0x11cc238800b08da 0x1c42e240238376)) (q (w 0x8c21b807b0116 0xdbc03d866480b7 0x8e011843700b6 0x11aa02dc0030249) (w 0x11b4081805b0bfa 0x8c0458753001a 0x11ac00687b880b7 0xc0c3bf407188da))))) (q (q (q (w 0xaa4305807108f6 0xc640b04071883a 0x184c3cc80b508f2 0x11cc23580710902) (w 0x107402d80230376 0x8e236800d07c6 0xadc2a782b503e5 0x16c03e802280e3)) (q (w 0x10c0f04023883a 0xa202dc0230092 0xc6415941258632 0xd840ec41e188f2) (w 0x11b400681e108fa 0xd8c0ec41e180b2 0x11b402c847303c2 0x2441a280fa83b3))) (q (w 0xa74154818b0dca 0x1b14359811d00ba 0x10740ec846b01aa 0x10c024843700b6) (w 0x11c1bb0046 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,68915929865478614002499726),(6,129),(8,1080962878159519856),(10,576527830096863294),(12,524351),(13,8188182590),(16,1139547611097399374),(17,12215246902),(20,70376932360254),(21,14362787926),(22,12175346528593082155078),(24,15167774859),(25,1089988770118361227),(29,11677450286),(41,842273747041968275),(44,516155),(47,103366643605651),(48,873798944500670602),(56,76473118406817720896602248),(65,9335137994166052225218),(67,9150404786065225793584),(70,873790146729820294),(71,873792345753075846),(72,9298176929481348169882),(73,124804368777350),(74,139104932536501),(75,873793445264703622),(76,4612235493320014774298),(83,107214464712872),(91,467997858884264306003884032134),(92,9335174030110165237941),(93,73146911988722181250105483),(95,1139543212178342076),(96,571996610170284746407102693518),(102,16644489273),(109,12215238702),(110,1026919682966642856),(112,8855279413732853203056),(114,1135039062660751530),(117,34760712756848120325087279),(118,56523997470041351514079371),(119,355820107844632593),(120,1080980472493310064),(121,33249260347934903093248014),(132,4722875446807444709393),(141,9335169527061702738093),(143,544971293200973879),(145,1094477526070542490),(146,576527829425578046),(147,58639802121793390242152504),(148,1089971177462849682),(149,1089973376486105234),(150,102816753819818),(152,139102986346675),(154,1139543212044017839),(155,16712040618),(156,14362820694),(158,8892393607397661745211),(160,4464503913093844484121),(163,842274847426166938),(165,36573806464478319221088278),(167,120960239394955),(175,1761465),(176,70376932360251),(178,1876170),(180,549472143847800858),(181,124806650757288),(182,698125016411553834),(186,76473708765677923891241107),(187,58639839069354975732777094),(198,8412557571359201657000),(201,1026919682631073959),(202,126457662529600),(204,932341340469051527),(205,4722659249834531618863),(209,80273610948675),(218,19109680895795185690677187267669344262),(222,626472923923379638055808286908),(229,936862533691826311),(231,1040445325121503367),(233,7158142929604531273862),(234,131953543487656),(235,113809789468807),(237,968387732895555719),(239,1035942827086372998),(241,1035945575865442438),(242,4243142982560129671193),(245,14564319433),(247,124258841370826),(248,139104395927753),(252,139104395796656),(255,74962293209726508034818248),(260,495447091603677254),(262,120960708993171),(263,125359158264002),(264,15168282794),(265,16175112400),(267,8892326058356624605360),(270,495439944778072134),(272,4169459600052776476686),(273,495439394686681102),(275,1026937277300465858),(277,41875550232383128860478830525384286350),(279,118211392782471),(284,7158178965549248233606),(286,8892357580805304344770),(290,1139525068826984494),(294,102262836715584),(298,14765695123),(299,103916332482729),(301,131948912025659),(302,1089988771796639890),(304,131955691249870),(306,132506722099376),(307,1135020361030049853),(310,48384350765126),(311,48384350666774),(313,9335174030659719610482),(314,576522879072960559),(315,11745411211),(316,113813011087535),(317,1026940026482163906),(318,1035927973007777808),(322,9150666052577034363022),(328,7158178969948368552070),(338,8486430085806564032559),(339,1139543210299244732),(341,1089988771460898955),(345,70376462598203),(350,4612231017210392862780),(352,1859799),(358,544997684231815238),(359,3837386685927263756335),(364,842270998598623371),(374,1080992019110232245),(375,103916332548273),(376,1117024664621220008),(377,5839020054),(382,129755929501835),(386,549501284328677423),(390,480377259277109102104450097290),(392,1135039063399170220),(400,8744333213820420685904),(401,13960339654),(402,1135039062661112010),(414,824254950485975175),(417,1026919683100868776),(419,544971293200973849),(423,138554706501746),(428,932356185352691847),(430,1117027414004367540),(431,1017927327722881162),(444,72846267097939447437975686),(445,396364600662482969),(446,616567892894588973535077007528),(448,576496490391207965),(449,1089988770051088470),(463,8412733224940352323723),(464,9187568547375361794232),(477,1135009922515615898),(479,75264635367613705234170040),(480,8597218666330316988586),(482,1040432130981740683),(488,1035908187906162790),(489,1089951383434608754),(492,8892375592454631850127),(495,2040035),(500,562985691509096496),(501,1139543210836074669),(503,576527830096527407),(504,131953072807985),(510,11677458456),(515,12550815883),(518,644075225155715142),(522,1026919682631098536),(524,941312800562167878),(528,8486479672687237652682),(532,914291202797912078),(538,995398334067130522),(539,819735405792378934),(541,837749804301860922),(543,1080944184179867760),(544,1859767),(545,927821796849270862),(547,15838961803),(548,58639839069354977142194310),(550,8929066404872709161106),(551,1135006073687965820),(561,131953073193023),(581,1117010367815032890),(641,16106528815),(642,131956832059503),(643,1026942225639678146),(644,113813011112078),(645,139104060383445),(646,131956831797359),(647,576496490189807633),(649,95667914006574),(650,12215238719),(652,4464621029225755320337),(654,14765670607),(655,1933507),(657,102816082608270),(658,544997681681326127),(660,13893181582),(661,111063292403859),(662,102266258858047),(663,8965991420966902775942),(664,118209782169742),(665,68723839295536),(666,38690090848697359949897753),(669,14832074816),(670,139104396050640),(671,132506990739663),(672,139104396001482),(673,963850593868234838),(676,1134987379708313724),(677,80273610948672),(678,1026942225102790850),(679,1139536064882999490),(685,1802435),(688,113811198787734),(689,139104395952309),(690,4612231017210392879163),(693,12617998475),(694,12550586510),(696,78624410157102),(697,102816149790886),(698,102816082477195),(699,1679514),(701,133606502359210),(704,1035945575462789254),(705,1040432130981970062),(706,138542827675707),(708,1035930175722233917),(709,1089973372055986237),(710,1135002767971557422),(711,113257147269167),(712,783706608773414975),(714,9150670557827942449320),(718,102816619511955),(719,4612231017210057261081),(720,1040445877024571527),(722,846779546565034131),(726,102816753819802),(728,8053997654),(729,33247858395380902785064974),(730,68311208714765065155330182),(732,1135039062660710570),(733,1035945575932084363),(735,52896777140706607834316860),(736,76473745632148872733720770),(739,136343804387383),(740,9298239980426826743983),(741,14765670587),(743,9335137994166119268546),(744,1135032464853033114),(745,16242229475),(746,9335169527061367455956),(748,13893157006),(749,66524816007216),(750,139104396001450),(751,1121521666105114818),(752,8486466158589753508040),(755,102816149790862),(756,38689795687284129957158959),(757,1040445325188653191),(758,139104597450972),(759,136352528539703),(761,4501523521823851372599),(764,810743601982406719),(765,113809252540462),(766,576496490391142429),(768,118211057508499),(769,1135039062660997324),(772,120960373448851),(776,16980541628),(779,1139540462862213293),(780,1103514963975757970),(781,16175112368),(782,851250702679785520),(783,7158178967197911695494),(785,1597594),(786,132505916866767),(787,932341341543014539),(788,14094557338),(789,837754752104185919),(791,544971293200973880),(797,116012101058702),(801,68723772203067),(806,16980394189),(807,139103389212877),(809,680091928083611711),(810,1089984372004577358),(811,1094477526070411403),(812,76473708765689471380701358),(813,1089992070465749194),(816,114363102478471),(817,113809789468811),(819,8744333213820017836111),(820,8929070911221921120426),(821,4722911482202070376473),(822,132506990485703),(826,139104530301141),(827,824254399454986286),(828,13960339631),(833,132506990485680),(835,7158160955548516860042),(836,117109666349102),(837,132506319282349),(839,9335137996365880787138),(840,16242098381),(845,14564368591),(846,1017924578943811722),(847,16443416783),(848,1040445877025063113),(850,133604220297363),(855,14362976371),(857,102816284008602),(859,4722875425365827223569),(860,837769594638655542),(862,14094516411),(863,102816485294234),(864,74960116241692341310070841),(865,927841586246377526),(866,103366643802266),(867,8486322025257252274310),(868,1035945575864393792),(869,14765605011),(870,114363102445743),(873,1049465169229701254),(874,103366643761299),(876,1049465171377447046),(877,1085481323207401670),(878,9335169526511208620205),(881,138551150141612),(883,6899906535768877908119),(884,873796744135131270),(886,8929066404873044705419),(887,7158124910807975280774),(888,13893132463),(889,1035926881885814886),(891,15168299178),(892,138554371449012),(893,797207511177895995),(894,4169459592354651783182),(895,14161174670),(896,1089988771125084306),(901,9150675058121249792105),(904,12617998506),(905,1089970077414260850),(906,8929061900173704495227),(910,98967590600768),(911,7158178970498392998043),(914,14765645971),(918,9298010296295068352666),(919,101716571013289),(920,76473487157030168680571050),(921,96218878623886),(922,139103388950701),(923,118210050777223),(924,842269349196808334),(926,139104396050608),(928,837754752641056826),(929,118210855911559),(930,7600842269375960531078),(931,62266837853094002950226054),(934,102816284008595),(935,124258371461295),(936,1135009922180022426),(939,132506319184045),(941,1121528813870096557),(942,8892357585203820658882),(945,13960339598),(946,4169428079254035374094),(947,95663484747822),(948,8929156479064548163719),(951,13960339591),(954,8412647649397385052299),(955,118207835955342),(956,842274297670394003),(958,134702725243055),(961,62126769504303),(965,16980197523),(966,8154023897061214642236),(967,1026934527514329230),(970,10335928343),(971,16174932103),(973,68723839295544),(979,563016478237351991),(981,126457662529583),(982,1139543212379472041),(984,139104395854000),(985,131955220668463),(986,8412706208291061620930),(989,113253993013263),(991,8338919224295212269702),(993,9297996781647895527547),(994,138554706968699),(995,8855473044873370263623),(998,103916332589228),(999,9297969755651815989363),(1000,563016481660272696),(1001,73147908135406415270502539),(1002,1067478468093370536),(1003,133053390217232),(1004,102262836715544),(1005,133053390217240),(1006,131953677680751),(1007,846779546699489450),(1008,9298240007367478976682),(1009,2072805),(1010,7158178974346951868550),(1011,1135033563760001135),(1012,133056746537130),(1013,1035945575932354699),(1014,1135039055748030576),(1015,1135043453794582643),(1016,1080990366889271354),(1017,1089997566144110694),(1018,1090003063702249584),(1019,16980238483),(1021,544997681681260569),(1023,124258707005615),(1024,932341339932147846),(1026,8855279413732316332144),(1027,1080966725309087856),(1028,85221413273664),(1030,968374536943911051),(1032,1085468127255675049),(1033,73147908139928159322849414),(1034,1035941176476033082),(1037,13892763787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc22486d501c1 0x34c402405b8162 0x12fc224805b80b6 0x61c008411d8162) (w 0x476056811d030a 0x110435981710b71 0x47405684e7031a 0x4760588806815b)) (q (w 0x37c08e81230fd1 0x2b605980ad01ce 0x2b405884bf0891 0x2cc056805a8167) (w 0xbc3e9405b8162 0x16c1b683730202 0x42056c0d30016 0x4cc07d872f01c6))) (q (q (w 0x2ce3ef81508023 0x10fc02d80490a45 0x2ca056c0ad0242 0x16c05681510022) (w 0xbc21f401181aa 0x16e0088101067a 0x5e402d80b101c1 0xc3202dc01100a6)) (q (w 0x16c0a481010086 0x4606a8011097e 0x16e24b81570905 0x1652056c0bb080d) (w 0xdea059c09b061e 0x173c01040bb8506 0x47615487c481c3 0x4ce10280d705fd)))) (q (q (q (w 0x8f42a7869f0bd9 0x8041cf41498482 0x1934160865a8377 0x14f20e1c1c303fa) (w 0xea062c7b1018a 0x2f429141d98bd2 0x19aa05ec0d501fa 0x85a0f0c3ad0676)) (q (w 0x4341a141e78a0e 0x7de0d886bc83e7 0x143401441fd835e 0x105c1c684128417) (w 0x6460c88018842b 0x13dc254830508c9 0x86606a82fa842f 0x6210fc0d50e21))) (q (q (w 0x1ac4094225831e 0x91211ec08b0a62 0x116c1d98689044e 0xaaa120c45908be) (w 0x1bc02c84530672 0x1192122c4510cee 0x114c33b82450cae 0xeea122c45100b2)) (q (w 0x17ec0bb8121016e 0x914331808b0096 0x114422c805908a6 0x89422d82410a26) (w 0x89401142418322 0x158212fc241048b 0xf143f5426980fa 0x13c378806f0d0e))))) (q (q (q (q (w 0x90c220860280df 0x90412f86790476 0x95c308426b8726 0xa643cb86190226) (w 0x3fc39982010552 0x13c00280b106e6 0x9a424c862b06da 0x160212bc56100b2)) (q (w 0x9e4284858306e6 0x95c0018037006a 0x9ac037804f0ac2 0x122201bc24104be) (w 0x1be01b80590ada 0x31c1dd807102e9 0x16b406f84150192 0xdb42d28367028e))) (q (q (w 0x4843bc837103c6 0x1bc024844300ea 0x12241b984cd0962 0x97c1208059006e) (w 0x1bc2b8856c80df 0xdc244824101d2 0x9dc221406f80b2 0x97c037806b00ce)) (q (w 0x34c37380370482 0x1ac033844300f2 0x97c01b848900de 0xa401bc0590482) (w 0x34e03e86b280df 0x22a0bac0a10e61 0x22a120c04900d6 0xb1c3ea425780be)))) (q (q (q (w 0x9a61e6827484bf 0x79a110c3150441 0x84c0ff41e78c36 0x52e0a5803683ff) (w 0x1a079c31b01e5 0xf241bf4007814e 0x6d60d481b4814f 0x67a056c00b0159)) (q (w 0x65c0794213801a 0x65e00781ba81e7 0x5aa048c0d50121 0x1d920b5c187030a) (w 0x56c24b41858082 0x16c23541bb8802 0x107c0c1849880b7 0x43c0f9426b8b0a))) (q (q (w 0x135418c84f283e7 0xbe412f82fe84e3 0x9d603d880884bf 0x18ea13bc0190035) (w 0x72e027822d0396 0x12743b1854d0a39 0x152a13cc04f0946 0x9e402786ff0332)) (q (w 0x62430886028333 0x94c131809d0ba6 0x1e5c113823b0226 0x3fc39984a3093a) (w 0x72c11881dd004e 0x1f413a8279052e 0x1dd40cc4027809e 0x13c251849d004e)))))) (q (q (q (q (q (w 0x129c18984a4804f 0x6663e384d08227 0xa0413780650fb5 0x11ac1c8847c8397) (w 0x72e0e681cb0477 0xd9401582010caa 0x94e1b187f306ce 0x29404f80a30e29)) (q (w 0xd940e5802a84eb 0x72e1b187f306ce 0x196c1c884870a0d 0x1f1434d842104e6) (w 0x9d4129836506c6 0x94c0e5865484a7 0x1f1415681c28397 0x121c1c884c08387))) (q (q (w 0x25405c837c84a7 0x2741aa8363023a 0x170204ac1cb0f8a 0xaec11981ed0642) (w 0x1f141da83ad023a 0x94c0e181cb04ea 0xeaa05cc2df0fea 0x1c5418580df023a)) (q (w 0xaea0f6c7c5012a 0xed410e8233023a 0x80432a81cd03ea 0x120c1c884a884e7) (w 0xc2c0f6813684f3 0x25604a87c50e2a 0x26c3e683850751 0x1f1415480950f8a)))) (q (q (q (w 0xe7413982f8812b 0x9cc32d41ed8f8a 0xd4c3f9838303da 0xe2c1b183df06ca) (w 0x72c3e280b9012a 0x6fc173868e812b 0x94c04a83030b82 0x2563e282750386)) (q (w 0x12b205cc6b90901 0xe3c24341c3871e 0xd8404a41cb8992 0x29e17080a6812b) (w 0x10220f6c31309c9 0x5f424f42738632 0x43c3d64289884a 0x1a6c0f581c88517))) (q (q (w 0x1ec4062811083d7 0xa5e0ca82768527 0x1aca0e1c1c30905 0xc6c13b429b8a5e) (w 0xc6c1684277894a 0x1ac0eb42ad8156 0xac6039878e855f 0x4aa157c07d055d)) (q (w 0xea2095c15106da 0x1f5c131810b0c3a 0xdc08e82270a3a 0xdb43fa82790436) (w 0x1dbc3cb8009001a 0xdb43e24227855e 0x592113c227055e 0xaaa0b2c2270402))))) (q (q (q (q (w 0x14c049422786e6 0x15c047405385fe 0x14c0b886230542 0xdb41008165044e) (w 0x14c0fb808e82e3 0x5c402f820102ca 0x24a029c1710ad6 0x62a02fc2ff0b3a)) (q (w 0x2dc22082f90746 0x344311829f02ee 0x14c113805f01aa 0x1f41b681650402) (w 0x23c08e86ca80a7 0x14c0b282530402 0xdc42e9405f86da 0x17c1b6820105fe))) (q (q (w 0xbc1b7870080bf 0x476101800b0a52 0x160c18081d90fe9 0xbc22382330292) (w 0x153c14f814f006a 0x9e40cb85d3023a 0x86c01b87c504ea 0x3c02983b5001a)) (q (w 0xbe1b6805f0406 0x75201ac20505f9 0x1f8417d4053813a 0x13f4066862e80bf) (w 0x12a40c1836306e2 0x13fc006812509e2 0x3942e4411d8f8a 0x40202fc0d500be)))) (q (q (q (w 0x11f2072c0b50092 0x406254818f047a 0xef41dc86b3042d 0x53e02c8495063e) (w 0x5960c886b308c9 0x5c6024804307a5 0x18c27e814b0825 0x13c40b8856d06ce)) (q (w 0xdcc09084df06e2 0x6440c7846508fa 0x53c02c84950952 0x16403e84948297) (w 0x12520a5c14b029f 0x125403e805902ca 0x5bc07e416580b2 0x4640b881f30202))) (q (q (w 0x16424a84e90242 0x52c27b814f02ca 0x11f40c784a881fb 0x64423240fd81fa) (w 0x40601480fd81fa 0x402090c19706bd 0x34287414b801a 0x59623284a9029f)) (q (w 0x56c23e836709f9 0x104c1f9816502aa 0x185c14941658952 0x46a0b8c3030f62) (w 0x162a0c7c29307d6 0x12a40bd8165043e 0x8c417b80c083ab 0x77405a81cf0b42))))))) (q (q (q (q (q (q (w 0x12a2026c04d0bd6 0xd3c08040c1833e 0xb5c3ab41018f8a 0x5a406585be833f) (w 0xac40b2818101fa 0x1f141a784c109d2 0x13c27f8495085e 0x3020b4c4a902ca)) (q (w 0x3f408e40c18206 0x476217816909a6 0x2661c780990951 0x2fa060c0fd0181) (w 0x26424a40bf83f2 0x2660b280cb01aa 0x1304093879b0929 0x49e0ab816501fa))) (q (q (w 0x1d420b4c20103b5 0x67c07d418180fa 0x7c36983d8833f 0x7662b985e70e9e) (w 0x12a20e8c1d10db5 0x3f420981590c5e 0xdc40ea847d09fa 0x49c27e415986c6)) (q (w 0x67e086819e824f 0x4740edc2a90ac5 0x67e067819e83bb 0x3f425481d50d6d) (w 0x7de00683f309ee 0x7c40414217848e 0xa543a84083837e 0xa1c1468374843f)))) (q (q (q (w 0x1d3c345821f0576 0x13a40fb80830202 0x4ec0ac85d30982 0x12a2080c21702ca) (w 0x7540ce41f782ae 0x52c25483ad01fa 0x73420c41f783ee 0x7d42ef84d30576)) (q (w 0x1d3c2d882110dee 0x13a404a820f01aa 0x5642e984f10982 0x7dc27e810102ca) (w 0xa607e800d0052 0x3d413285d10db1 0xbd4114822d0cc2 0x134c121816509d2))) (q (q (w 0x13c418984f70632 0x13fc0ac809900e6 0x43c0ee80dc80e7 0x5942748073066a) (w 0x13dc18c84d30486 0x1ce0ac84f10626 0x90c1d780c10669 0xc4c27b831909a6)) (q (w 0x2660ac84f10052 0xcda080c32b0781 0x59409d81010df6 0x13dc18c84d30486) (w 0xebc0ac84f10626 0x13fc0bf80730132 0x1ce24a80290952 0x1df409683bf024d))))) (q (q (q (q (w 0x4040ec810f0e26 0x1cc06a82190d16 0x59426084e909fe 0x134c1d7813b0ba6) (w 0xa418984f70632 0x1ce254815909e2 0x1cd42b180c50e25 0x134c12180730552)) (q (w 0xa4189831909ee 0x5642e984f102ca 0x20c1b381fe8053 0x13a412180738606) (w 0xa423e81590982 0x5600a84f68107 0x13c407e802f0106 0xa423e800d02b2))) (q (q (w 0xa9c2b181888107 0x91c36e854f026a 0x174c0b284c109d2 0xa423e836702b2) (w 0x26404182488133 0xa423e83730d22 0x6fc33385d4818b 0x8cc00682a9018a)) (q (w 0x13dc385808309a6 0x11f41b381590132 0x14d427b40838052 0x1cc27e82810826) (w 0x20c15483670576 0x56427884c109d2 0xa423e84a9001a 0x20440c680d280e7)))) (q (q (q (w 0x86406a805f060e 0x174c0b284e90f8a 0x1cc014847d02b2 0x472041c14b0053) (w 0x30419a83070302 0x90c0b28073001a 0x13c4041831909a6 0x13c400a81d502b2)) (q (w 0xa407e800d02b2 0x7c4285828e802b 0xd8400a40298606 0x20e139840e80e7) (w 0x2660d981af0e9d 0x30603e852b0e01 0xa72062c3690029 0xaa42ad40d38552))) (q (q (w 0x2fe30d80be81fb 0x135a087c3410029 0x340b0411d830a 0x4b62bd8014824f) (w 0x1ba0a5c00d0565 0x34152406f801a 0x5861b6801482b3 0x520b2c36b0029)) (q (w 0xce41ae4181857e 0x63600681a0830b 0x972094c3390251 0x341cb41a18672) (w 0x76619c837483ab 0x18620cec00d0339 0xce42e941dd8672 0x84633a801483ef)))))) (q (q (q (q (q (w 0x1a2210bc3390ba9 0x1a9400a421f801a 0x8a619c86ec844f 0x66a116c00d0bf9) (w 0xce408d419b801a 0x8c619c83a08237 0x422119c3390cd1 0xce43e24109801a)) (q (w 0xce19c8032847b 0x1da2123c3390cb1 0x3404342498672 0x48e0918014810f) (w 0x49212ec00d0701 0xce40564125801a 0x98e19c844c815b 0x5d210ac3390429))) (q (q (w 0xce438041758672 0x8ee19c823a84cb 0xfba129c33904a5 0x341054273801a) (w 0x63e19c818e801b 0x30200ac29b0029 0x96c24940c18672 0x3c40f681c88417)) (q (w 0x3c6282825f03f6 0x520e4c2250035 0x7b606a809904c6 0x1d420fdc3730045) (w 0x7dc10c83a301ce 0x54362820d06de 0x7b403e87370026 0x1f439b81fb0276)))) (q (q (q (w 0x15d402180ec81cf 0x39e03e80e7101a 0xc02180d70d8d 0x35e18081d48007) (w 0x3b6235823b024d 0x1ba0eac0b90035 0x43c1d3406f8436 0x153c187868301c6)) (q (w 0x3742ee410f8146 0x7e4051809b0142 0x147c08780a30a9e 0x38c05940dd861e) (w 0x4b418780dd0756 0xc3c06e83ab01be 0x1a2c04a40dd80e6 0xd8c06e81f70392))) (q (q (w 0x36c18e8020821f 0x1a0c198810d0a0e 0x147c2a782e7021e 0x8618780a30276) (w 0x1d6c06f81f70bb9 0x37418780210756 0x7dc36e82468043 0x374010811b030e)) (q (w 0x37c16982fa821b 0x38c086830f0666 0x8606e80210236 0x182206ec25d0849) (w 0xc5424940df8746 0x1e603c8228821b 0x36a087c15b029d 0x3e412b40db86e2))))) (q (q (q (q (w 0x64a08dc0750daa 0x23416380750d7e 0xb5c06a80990432 0xdc403c80af016a) (w 0x1824109853a815f 0x1b54359817b00ba 0x40c112839300ea 0x264072861f01aa)) (q (w 0x8c03c857301aa 0x36c03cc0af06e2 0x15cc07a8710815f 0x2bc03e872c816b) (w 0x1d4205ac0d5016a 0x3dc07c80990e3e 0x8e205ac0af016a 0x148c203875101ca))) (q (q (w 0x40c109849d01aa 0x9140bd812f0bce 0x39404640f58316 0x264291856b0236) (w 0x2bc05a80f501aa 0x26606d8371011b 0x12b2057c0770e81 0x133205ac26b0c86)) (q (w 0xb0c18c80f10a7e 0xb1c16281c70382 0x27c05186f3096e 0x1f3c06dc01b014a) (w 0x1f3c1b180da81e3 0x28c04f80a500e6 0x3d6112847681b7 0xd9c07a87e301b5)))) (q (q (q (w 0x3d63e7801a81b7 0xb0c18a86030999 0x3d207bc31f038a 0x3dc051809f014a) (w 0xec16784cc8237 0x6c3e182190c06 0x594379802b05c2 0xb0c09d811b018a)) (q (w 0x36c27582c7038a 0xc7c05280a3013e 0x3d40b0411b81ee 0x27c07b811b08ee) (w 0x3c207ac0a50146 0x27c052816106e2 0xfa424740f18146 0x1c7408886c10432))) (q (q (w 0x113c06d82c301e2 0xb1c05280a3013e 0x3d4273861b0206 0x123c10c85f881b7) (w 0xb0c05280db00b2 0x1f8c16380a3013e 0x24c0bc8120813f 0x13c02286e9011e)) (q (w 0x27c02b81b1003a 0x1be017806e803b 0x120a051c3f10425 0x1e3a052c0b504d6) (w 0x7600e809f0362 0x22600e80890bb1 0x9440080930241 0x7403e807b0112)))))))) (q (q (q (q (q (q (q (w 0x174200ec09f00ae 0x27c2a74025813e 0x22604f827a80af 0x170205ac09f0bbd) (w 0x27c3ae40db813e 0x3d604f854c81e3 0x1a07bc09f041d 0x27c0384007813e)) (q (w 0x46e04f81bc80e3 0x65a096c09f0291 0x27c070412f813e 0x52604f81f281c3) (w 0x1ed20c3c09f0f1d 0x27c090418b813e 0x27e04f81ea8243 0x47c081817b017d))) (q (q (w 0x17ca05fc157031a 0x5ee0d481ab0722 0x64e13682830809 0xd8c26181a9034a) (w 0x10120cbc36f0966 0x69403984c30176 0x5ec0dec1650966 0x80409284ae8383)) (q (w 0x1d3c09a84c7071a 0x7dc25c81c1090a 0x1212092c197037a 0xab422b413582f6) (w 0x12e40d581a5024a 0x6941564125832e 0x894092417b8356 0x65e16684c2824b)))) (q (q (q (w 0x55c09287830979 0x5ec25c41bd8986 0x115c24d81bd06c6 0x6060c0812082f7) (w 0x12cc2b0806305e5 0x65a0dec17b02ca 0x6ac0d28197812a 0x1f400d8125097a)) (q (w 0x12f425c8313037a 0x6f610d8037024a 0x7dc09a87ff02f5 0xc4c0934135837a) (w 0x65c09284bd0972 0x12e40d581a5090a 0x148a0cbc125097a 0x12bc0bd81a7081a))) (q (q (w 0xb440548197026a 0x6ac09284bd0626 0x1e409ac4b9034a 0x131c0bd813b02ea) (w 0xe4424280d5071a 0x1e609a80c502f6 0x31419f81150e99 0x1e40d481ab026a)) (q (w 0x65e0bd81c1090a 0x189c291816b0455 0xb6401a8133040a 0x5cc0cb81a3008e) (w 0x3140e7833f022a 0x12bc0e0848501aa 0x6a40d5801b062a 0x4d41128125097a))))) (q (q (q (q (w 0x3c201ac07902f6 0x11e0df82a903e2 0x1e601a836708dd 0x12ca08ac0f70c49) (w 0x6a40d283730326 0x1e4261803508de 0x460088492806b 0x180c10081ef0edd)) (q (w 0x49603e823c80f3 0x9fa099c0d504c5 0x5240f3833703be 0x7dc17d805f0202) (w 0x14106825906de 0x1acc09986bf00aa 0xdcc1c684c9047a 0x143a340558402))) (q (q (w 0x132411e817904c6 0x804103838d06e6 0x15611e807d00aa 0x18041b9812504c5) (w 0xfda02ac23d00aa 0x32c1da84ad0b66 0x8f402a80d50076 0x1522080c3b9071a)) (q (w 0x402034c06d00d2 0x1f4034808b007a 0xe3411e805501b2 0x1a6098812880ab) (w 0x2f439c86bf000d 0x3a400640bd81aa 0x1640088462801b 0x18e031826e8023)))) (q (q (q (w 0x36624c80a50579 0xb40fa82090a82 0xdc1de8059043a 0x8d411b81b4805b) (w 0xdc00083d7005a 0xd402c848d0872 0x1264052878c8003 0x88c0fa85410532)) (q (w 0xef41258001007e 0x9b41278059006e 0x2bc00b8367092e 0x164112846b0116) (w 0x12440e681f700c6 0x602c83e5006e 0x164112836708d5 0xa8c15480d8802f))) (q (q (w 0x10a4365402d80b2 0x10ec00b8497005a 0x401e80490086 0x73400c852d077a) (w 0x602c80370922 0x16424b81bb014d 0x4424880170032 0x89402c846b0002)) (q (w 0x1641b9846a8003 0x1642454017844a 0x5c09c800106ce 0x58402c822508d6) (w 0xdc4112805908d6 0x6112805908d6 0x5e00080330ad9 0x1172016c56d0001)))))) (q (q (q (q (q (w 0x73400b81910ca6 0x1d9c01b819108ba 0xdc42308373044a 0x1be200bc19102c2) (w 0x438882fb01a6 0x11a42c6878c8067 0x640c886110b96 0x684019816f0002)) (q (w 0x54408c821f030a 0xdcc000808b003e 0x164433b837103ee 0x5841b38467002e) (w 0x5e000807d0322 0x2c03380750e89 0xdc10d8017000a 0x2142da40178002))) (q (q (w 0x12400085750882 0x66000856d002e 0x53400086b3002d 0x5e000807d0032) (w 0x90400cc07d0001 0x5141488178803f 0x64000802d00ce 0x64422e801f096a)) (q (w 0x85a016c01702be 0x1e2c12a803385ea 0x32406383bb00e2 0xd9c2d6814702c6) (w 0x78c25a87e50a86 0xb402180370436 0x117400f82cb0032 0x5c0af80010322)))) (q (q (q (w 0x57c1b884db02c2 0x88401b401f802e 0xd606a8000805b 0x51401c8435053d) (w 0x64404585ad0cee 0xd400b80190002 0x64401683e08073 0x1cf42cf8468805b)) (q (w 0x324233802d0022 0x3442fc815d0186 0x58400b83fd02a6 0x64423081cd0002) (w 0xe401e8037003e 0x34404c4011806a 0x7e000819102c2 0x400f85ad0021))) (q (q (w 0x640a38019002e 0x1452000c0170002 0x6c000c001048a 0x5e1b8823a8023) (w 0x4200cc001027d 0x5540a7401b8636 0xb6000811e803f 0x67201ac0010319)) (q (w 0x40a140378002 0xf6000862e8073 0x50201dc0010075 0x4043403f8002) (w 0x18e000827280b3 0x562038c001068d 0x405140758002 0x21e00081d4810b))))) (q (q (q (q (w 0x32051c001017d 0x3f402340018002 0x11e39a8090801b 0x1ec40d801d0541) (w 0x7dc090401d8406 0x7439287be8123 0x29e365801d0126 0x1782057c0950021)) (q (w 0x9840d040bf8db6 0x4ac0618006818f 0x1ccc029800781fe 0x12407f80050a46) (w 0x14cc3f340538162 0x8f40088195102a 0x5841b8879703b6 0x1ccc002800700a6))) (q (q (w 0x12407f81030a46 0x29a003c06b0162 0x127a029c76f0402 0xc5421f40b1804e) (w 0x2c401d40c38886 0x2c62538317062a 0x32616e83630509 0x2a401c816d0f29)) (q (w 0xbe201cc1170196 0x32416e80ff0656 0xe40d781ad036e 0x31404782530126) (w 0x1f4201cc43b086e 0x15042a4834b0bde 0x24c0d784c505be 0xbe407e83108153)))) (q (q (q (w 0x6dc04982f10136 0x2a41b181b9035e 0xe407c82dd06c6 0x4ec04781ad0126) (w 0x23c0d780930d3a 0xe41b884708073 0x6c435e80c5011e 0x4201cc08f035e)) (q (w 0x7f434e409b871a 0x2a6049808f035e 0x23a064c1cb0021 0x23c25880a90de2) (w 0xc6407e80c88153 0x1af41e880a90193 0x23c01c81af0362 0x15602a80108073))) (q (q (w 0x6206cc3170295 0x2f401d401980ca 0x6bc01c82fe80cb 0x1b0c23c40398026) (w 0x11cc3d384d6817b 0x3e624f848909aa 0xd2c0bf80d70279 0x3f6085803481af)) (q (w 0x4207fc0bb0805 0x15c0294101847a 0x74408a4053825a 0x3dc07a86a080af) (w 0x18e03184f881ef 0xa9c17780b30311 0x1592059c00d03b6 0x3bc1fb41038546))))))) (q (q (q (q (q (q (w 0x42e07e83e481df 0xc0c29e81e903fd 0x3c610880f0822b 0x14c096866d017d) (w 0x2fe10081650606 0x122208bc3190849 0xc5426a410d821a 0x6c23c411989f2)) (q (w 0x2e605f80b88037 0xe6004800f0071 0xaa4181802901e1 0xc0c33683228053) (w 0x992029c12d00a6 0x2e005807b040e 0x1bdc0b480770151 0x86c00e80250242))) (q (q (w 0x1ee08b842a804b 0xea054c0cf0075 0x12401d40bf81aa 0x14607480508093) (w 0x442067c0fb0075 0x3a428640d581d2 0x10e021803a81e3 0xea027c04f0075)) (q (w 0x1bc401d40fb8dde 0x45e2b0803a8223 0xea08fc6870075 0x1b3401d412186b2) (w 0x4a61bc803a824b 0x2da095c0e90491 0x1b1401d40b781d2 0x4c6359803a825b)))) (q (q (q (w 0xea023c0470075 0x1cd401d40238046 0x9e013803a8267 0xea09ac0e902e1) (w 0x3a40c74139833e 0x136026803a827b 0xea00ac0150075 0x3a4042405f80be)) (q (w 0xe001803a810b 0xea072c0e50075 0x39c01d413f9002 0x236046803a81cf) (w 0xea0a0c0e90fb9 0xa2c01d4007800e 0x50e07481808077 0x16ea048c0e90121))) (q (q (w 0x6cc01c4045808a 0x3a60a584828073 0xb20a2c25d0861 0x454092414784b6) (w 0x496135802c822b 0x1fc440a82430229 0x97421641158022 0x52608981570626)) (q (w 0x44c0a485890059 0xe408a80110166 0x1eac12181348227 0x44c00882a901e2) (w 0x3fe36480fe81e3 0x4409280270329 0x1e9c27a411381e2 0x44c18d8491094a))))) (q (q (q (q (w 0xaa078c0f10022 0x9340b2802701fe 0x42c24940278276 0x5f407e83dc8217) (w 0x55c085803704b6 0x100a013c0f1004e 0x2ac0b2802b007e 0x2ae09d84a5049a)) (q (w 0x9c05585030bb5 0xe4059402781e2 0x4940e14027804e 0x512013c0f1004e) (w 0x12ac24b813b019a 0x2ae0578027804e 0xe2a078c15503c9 0xd4c3e6818905da))) (q (q (w 0xaec08d818b047e 0xaa4282864f016a 0x4cc01c80270156 0x4013807303ee) (w 0x29a05ac027012a 0x14141008079064a 0x1cc0fb80b50156 0x193c0704079804e)) (q (w 0x48205ac0390436 0x1d8c09482f9065a 0x2d40278201004a 0x1cc013807903ee) (w 0x9c0398091004e 0x9c04a8296804b 0x3c40414079804a 0x2ac40a83650056)))) (q (q (q (w 0x94013813b00f2 0xdbc012c02700e6 0x13407b80a6804f 0x44086804d8402) (w 0x78400c4079804a 0x125c02d80790fb2 0x6609d80270056 0x372013c0b10295)) (q (w 0xc540a3407982ae 0x52c026811900f2 0x660128019004e 0x121c09f80c30295) (w 0x64004800f0026 0x120c24b80a30013 0x3c052803c801f 0x4ec24b848300b6))) (q (q (w 0x1c7429d8562801f 0xec05180210726 0x3342cf84028027 0x4ec256836f0056) (w 0x9400980a5005a 0x51425540098012 0x12ac2e3800f0012 0x149424940098012)) (q (w 0x3e00484970906 0x3c00480d9094d 0xd407581268027 0x3c00481570722) (w 0xe4400480630026 0x804132400f801e 0x80404f80568027 0x163c00cc36f0d5e)))))) (q (q (q (q (q (w 0x3c004802501d2 0x125c05181008043 0x9e010800f0296 0xb618e813b01f1) (w 0x4f201ac04b0255 0x64016403b8486 0x3c00480250146 0x1352010c0270042)) (q (w 0x9c18e80210032 0xe40078009004a 0x941b18025018a 0x3e03b81168013) (w 0x6600481610045 0x3b2010c0090045 0x3c07d40258012 0x444027801d023e))) (q (q (w 0xffa007c021000e 0x11b423d847f0ff6 0x200ec00f0012 0x6007801d005e) (w 0x9e00780090035 0x24238823b0171 0x3a013c001004e 0xb6013802f04ee)) (q (w 0x13d201cc06f004d 0x90c0b0803b01ae 0xe418d849109e6 0x9c0178001001e) (w 0x9e1b88001805a 0x40c240401d803a 0xd41008053014e 0x11c4235846d001e)))) (q (q (q (w 0x3c0a1800908fe 0x6013801d0002 0x25400783630035 0x41b380010012) (w 0x1074083822c8003 0x24236846b08f6 0x52c0dd810a801f 0x6e000850501d2)) (q (w 0x1224248851907c9 0x6a00ec001092e 0x640008505015e 0xb8408483e68033) (w 0x129c24f84a50956 0x74249401b8002 0xdc0ad8408803b 0x7400084d50512))) (q (q (w 0x1bf2013c0190036 0x59c0be83dd0082 0x4282801104d2 0x6c00e80270032) (w 0x82c042401d8032 0x2bc00c801b003a 0xdc400cc0010a0a 0x641b8800f0042)) (q (w 0x400480bc801f 0x241b8846c8033 0x5c059823c8037 0x5e00780090022) (w 0x24239831d0045 0x6c0ca401d8002 0x5f4038401b8002 0x440a807b0106))))) (q (q (q (q (w 0x741b880170036 0xdc4138401b802e 0x5c00e80010036 0x5c1b38024802f) (w 0x6c1b380188037 0x21a00bc01706c6 0x2400c800f0166 0x3c00b8160801f)) (q (w 0x3c00b80c4801f 0x12ea007c01700e6 0x3c00084b10192 0x24007847106e2) (w 0x98c14a80688003 0x17406f40098002 0x2600080090daa 0x2007c0d10001))) (q (q (w 0x2040004017817e 0x6e03f80008033 0x200ec07d0001 0x89c000402182f2) (w 0x962d680008047 0x2013c0b70001 0xeec000402d82ee 0xde0918000806b)) (q (w 0x201cc2330001 0x4c40004041825a 0x13e2e58000809b 0x2023c0470001) (w 0x1af40004053815a 0x16e131800080af 0x2031c1750001 0x17c0004015802a)))) (q (q (q (w 0x1a6060800080bf 0x2037c0e70001 0x2640004071811a 0x1e63f2800080ef) (w 0x203dc6010001 0x1bc0ec400180ca 0x54024800080cb 0xe032801d0006)) (q (w 0x134024804300f1 0xcc14f40158002 0x3fc25540338552 0x10400486e28087) (w 0x4dc0398047009a 0x5c00183df05fe 0x7dc0184003803a 0x4026803700f2))) (q (q (w 0x7400b8003000e 0xe0c1803c8003 0x2a4003c0710189 0xb5c06740098002) (w 0x18c02f803901c6 0x314000800900ee 0x28400340098002 0x25a003c0010012)) (q (w 0x6400080a901ca 0x4e403b40098036 0x406280070002 0x1dc0048014800f) (w 0x40628001000e 0x13d408e83f68003 0xd9413240078fda 0x99c01e40098402))))))))) (q (q (q (q (q (w 0x5e047805a802b 0x66000805103a5 0x40288777002d 0x14c00b401b80a6) (w 0xc6100807a802f 0x1bfa00dc3730035 0x3bc26b403780a2 0xcd43d9809b095a)) (q (w 0x3c17a809d01aa 0x8401a82b70196 0x34c02b804f0032 0x2c0008017006e) (w 0x144045400f8036 0x3c03c802100c2 0x2e000801b0016 0x3e03c808f0041))) (q (q (w 0xc8c01286d90461 0x3dc07a803503b2 0x804392805d00d2 0xc43fb80170c52) (w 0x7da00bc00b002e 0x4200cc12f06e2 0x9c01a803b0282 0x1e4016800f00ce)) (q (w 0x5c01783670032 0x152005c0010016 0x22413f82510066 0x1402d87430aee) (w 0x1eaa007c06d06ca 0x4117800f06de 0x34c003400f8016 0xac0638075071a)))) (q (q (q (w 0xc0c2bb80da800f 0x7c1fb400d801a 0x5e1c682150902 0x3cc252401980ea) (w 0x3400c846d0f76 0xd8c0078001000e 0x2c002805b0196 0x1e00580050012)) (q (w 0x34a004c0c701a5 0xc0c15483a503ba 0x1400780098012 0x5c256400d8016) (w 0x1352008c011071a 0x4418e858f002a 0x1c0668001001a 0x3c00580050026))) (q (q (w 0x12b408783f6800f 0x361c687ef042a 0x24006837100e9 0x1ac0eb800506e6) (w 0x4005800706ce 0x1e0b28005803a 0x1ca004c0050189 0x314021400b800a)) (q (w 0x14003802b0016 0x140b0400d88da 0x13e2006c00d001f 0x11ec20881990176) (w 0x3400480010f06 0x1c015800b019a 0xfd413e803e8023 0x4e02c8001020a))))) (q (q (w 0xf6c0c181050335 0xa4009841707f2 0x59401580090022 0x33400680050002) (w 0xc24040118016 0x5943c1847b0052 0x1420e847f0002 0x3400580cd0022)) (q (w 0x23c37b4001801e 0x61c011804b0126 0x114002801d0402 0x60008009000e) (w 0x6bc00040038362 0x300ae 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h109 h111 h112 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u117 (R u109 Z1892 109) 117),(R Z3924 u76 76),(R (R u1 Z18 1) u2 2)⟩,⟨(R u109 Z664 109),Z2223,Z4049,(R u109 Z664 109)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,Z4167,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1510,(R u123 Z3099 123),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z127 65),(R Z1983 u167 167),(R (R Z3946 u78 78) u96 96),(R u65 Z127 65)⟩,⟨(R u82 Z910 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4068 u96 96),(R u82 Z910 82)⟩,⟨Z1273,(R Z2880 u184 184),Z1273,Z1273⟩,⟨(R (R Z1631 u16 16) u160 160),Z3222,(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩,⟨⟨Z310,Z2043,Z3992,Z310⟩,⟨(R u82 Z1000 82),Z2538,Z4098,(R u82 Z1000 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R u123 Z2940 123),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨(R u98 Z1737 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z495,(R u98 Z2148 98),Z4028,Z495⟩,⟨(R u82 Z1109 82),Z2652,Z4122,(R u82 Z1109 82)⟩,⟨(R (R Z1445 u76 76) u96 96),(R u127 (R u123 Z3045 123) 127),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z1796,(R Z3900 u72 72),Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 Z1910 34),(R Z3928 u76 76),(R u65 Z27 65)⟩,⟨(R u79 Z761 79),(R u112 Z2255 112),Z4053,(R u79 Z761 79)⟩,⟨Z1192,(R u117 Z2787 117),Z1192,Z1192⟩,⟨(R (R Z1547 u78 78) u96 96),Z3111,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨Z139,(R (R Z2005 u111 111) u119 119),(R Z3954 u78 78),Z139⟩,⟨Z917,(R u112 (R u109 Z2358 109) 112),(R Z4076 u96 96),Z917⟩,⟨Z1285,Z2897,Z1285,Z1285⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R Z3226 u125 125) u128 128),(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u79 Z343 79),(R Z2060 u72 72),Z4010,(R u79 Z343 79)⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2587 82) 98),Z4102,(R u82 Z1011 82)⟩,⟨Z1381,Z2965,Z1381,Z1381⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u63 Z3269 63),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u79 Z551 79),(R u98 Z2160 98),Z4033,(R u79 Z551 79)⟩,⟨Z1129,Z2691,Z4148,Z1129⟩,⟨(R Z1471 u157 157),(R u127 (R u123 Z3055 123) 127),(R Z1471 u157 157),(R Z1471 u157 157)⟩,⟨(R u98 Z1828 98),(R Z3905 u72 72),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1937 98),(R Z3936 u76 76),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2307 109),Z4059,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1229 u72 72) u96 96),Z2805,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u63 Z1562 63),(R u63 Z3137 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2010 u111 111) u119 119),(R Z3959 u78 78),(R u65 Z232 65)⟩,⟨Z960,(R u112 Z2369 112),Z4080,Z960⟩,⟨(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R u63 Z3235 63),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z349 u72 72),(R u109 Z2091 109),Z4017,(R Z349 u72 72)⟩,⟨(R u117 Z1058 117),(R (R Z2620 u59 59) u179 179),Z4110,(R u117 Z1058 117)⟩,⟨(R Z1388 u95 95),Z2998,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1778,Z3327,Z1778,Z1778⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z2196 u59 59) u171 171),Z4037,(R Z562 u76 76)⟩,⟨(R Z1154 u151 151),Z2699,Z4155,(R Z1154 u151 151)⟩,⟨Z1481,(R u127 (R u123 Z3062 123) 127),Z1481,Z1481⟩,⟨(R u98 Z1839 98),(R Z3914 u72 72),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1955,(R Z3942 u78 78),(R u65 Z115 65)⟩,⟨(R u82 Z903 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4064,(R u82 Z903 82)⟩,⟨Z1262,(R u63 Z2823 63),Z1262,Z1262⟩,⟨(R (R Z1627 u16 16) u160 160),(R Z3200 u190 190),(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩,⟨⟨(R u65 Z239 65),Z2021,Z3985,(R u65 Z239 65)⟩,⟨Z967,(R u112 (R u80 Z2479 80) 112),Z4091,Z967⟩,⟨(R u82 Z1332 82),Z2912,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1731 98),(R u63 Z3240 63),(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u109 Z2103 109),Z4021,(R u65 Z449 65)⟩,⟨(R u117 Z1069 117),Z2636,Z4117,(R u117 Z1069 117)⟩,⟨Z1404,Z3012,Z1404,Z1404⟩,⟨Z1789,Z3866,Z1789,Z1789⟩⟩,⟨⟨(R u79 Z658 79),(R u123 Z2210 123),Z4044,(R u79 Z658 79)⟩,⟨Z1167,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4163,Z1167⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3092 u59 59) u188 188),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u109 Z1880 109),(R (R Z3918 u76 76) u78 78),(R u109 Z1880 109),(R u109 Z1880 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z1893 109),(R (R Z3925 u76 76) u96 96),(R u65 Z24 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2233,(R Z4050 u96 96),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1182,(R u117 Z2781 117),Z1182,Z1182⟩,⟨Z1516,(R u123 Z3100 123),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z128 65),(R Z1984 u167 167),(R Z3948 u78 78),(R u65 Z128 65)⟩,⟨(R u82 Z912 82),Z2329,(R Z4072 u96 96),(R u82 Z912 82)⟩,⟨Z1274,(R Z2881 u184 184),Z1274,Z1274⟩,⟨Z1659,Z3223,Z1659,Z1659⟩⟩,⟨⟨(R u79 Z340 79),(R u112 Z2045 112),Z3994,(R u79 Z340 79)⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2577 82) 98),Z4099,(R u82 Z1007 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R u123 Z2952 123),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩,⟨(R u98 Z1739 98),(R u63 Z3265 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z512,(R u98 Z2151 98),Z4030,Z512⟩,⟨(R u82 Z1113 82),Z2678,Z4123,(R u82 Z1113 82)⟩,⟨(R (R Z1446 u76 76) u96 96),(R u127 (R u123 Z3049 123) 127),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z1798,(R Z3901 u72 72),Z1798,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1916 34),(R Z3929 u76 76),(R u65 Z28 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u112 Z2261 112),Z4054,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1202,(R u117 Z2788 117),Z1202,Z1202⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z3123 u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z2006 u111 111),(R Z3955 u78 78),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z935,(R u109 Z2361 109),(R Z4077 u96 96),Z935⟩,⟨Z1286,Z2898,Z1286,Z1286⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R Z3227 u125 125) u128 128),(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u79 Z344 79),Z2064,Z4012,(R u79 Z344 79)⟩,⟨Z1023,Z2594,Z4103,Z1023⟩,⟨(R u123 Z1382 123),Z2966,(R u123 Z1382 123),(R u123 Z1382 123)⟩,⟨Z1746,(R u63 Z3271 63),Z1746,Z1746⟩⟩,⟨⟨(R u79 Z555 79),Z2170,Z4034,(R u79 Z555 79)⟩,⟨Z1136,Z2692,Z4150,Z1136⟩,⟨(R Z1472 u157 157),(R u127 (R u123 Z3056 123) 127),(R Z1472 u157 157),(R Z1472 u157 157)⟩,⟨(R u98 Z1836 98),(R Z3906 u72 72),(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1942 98),(R Z3937 u76 76),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2309 109),Z4061,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1234 u72 72) u96 96),(R u63 Z2811 63),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u63 Z1566 63),Z3177,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z233 65),Z2011,(R Z3960 u78 78),(R u65 Z233 65)⟩,⟨Z961,(R u63 Z2399 63),Z4081,Z961⟩,⟨(R u82 Z1325 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R u63 Z3236 63),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2096 109),Z4018,(R u65 Z443 65)⟩,⟨Z1063,(R u123 Z2622 123),Z4111,Z1063⟩,⟨Z1394,Z3003,Z1394,Z1394⟩,⟨Z1779,Z3613,Z1779,Z1779⟩⟩,⟨⟨Z618,Z2198,Z4038,Z618⟩,⟨(R Z1155 u151 151),(R u117 Z2732 117),Z4156,(R Z1155 u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R u127 (R u123 Z3063 123) 127),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z1850,(R Z3915 u72 72),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1958,(R Z3943 u78 78),(R u65 Z117 65)⟩,⟨(R u82 Z906 82),(R (R u109 Z2324 109) u111 111),(R Z4065 u96 96),(R u82 Z906 82)⟩,⟨Z1264,(R u63 Z2824 63),Z1264,Z1264⟩,⟨(R Z1628 u160 160),(R Z3201 u190 190),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R u112 Z2039 112),Z3986,(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z969,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4092,Z969⟩,⟨Z1341,Z2919,Z1341,Z1341⟩,⟨(R u98 Z1732 98),(R u63 Z3244 63),(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2109 109),Z4022,(R u65 Z450 65)⟩,⟨Z1070,(R u123 Z2640 123),Z4118,Z1070⟩,⟨Z1413,Z3013,Z1413,Z1413⟩,⟨Z1790,(R (R Z3895 u72 72) u76 76),Z1790,Z1790⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z2211,Z4046,(R u109 (R u79 Z659 79) 109)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4164,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1500,(R (R Z3093 u59 59) u188 188),Z1500,Z1500⟩,⟨(R u117 Z1881 117),(R Z3921 u76 76),(R u117 Z1881 117),(R u117 Z1881 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z1894 117),(R Z3926 u76 76),(R u65 Z25 65)⟩,⟨(R u80 (R u79 Z752 79) 80),(R u112 Z2250 112),Z4051,(R u80 (R u79 Z752 79) 80)⟩,⟨Z1190,(R u117 Z2782 117),Z1190,Z1190⟩,⟨Z1533,(R u123 Z3101 123),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z129 65),Z1988,(R Z3949 u78 78),(R u65 Z129 65)⟩,⟨(R u82 Z914 82),(R u112 (R u109 Z2356 109) 112),(R Z4073 u96 96),(R u82 Z914 82)⟩,⟨Z1280,(R Z2883 u184 184),Z1280,Z1280⟩,⟨(R u34 (R u1 Z1663 1) 34),(R (R Z3224 u125 125) u128 128),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u79 Z341 79),(R u112 Z2051 112),Z3996,(R u79 Z341 79)⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),Z4100,(R u82 Z1009 82)⟩,⟨Z1370,(R u123 Z2953 123),Z1370,Z1370⟩,⟨(R u98 Z1740 98),(R u63 Z3266 63),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z522,(R u98 Z2154 98),Z4031,Z522⟩,⟨(R u82 Z1115 82),Z2680,Z4142,(R u82 Z1115 82)⟩,⟨Z1447,(R u127 (R u123 Z3050 123) 127),Z1447,Z1447⟩,⟨(R u98 Z1826 98),(R Z3902 u72 72),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1932 98),(R Z3933 u76 76),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2266 112),Z4057,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1212,Z2793,Z1212,Z1212⟩,⟨(R u63 Z1557 63),(R u63 Z3125 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z2008 u111 111) u119 119),(R Z3957 u78 78),(R u1 Z207 1)⟩,⟨Z948,(R u109 Z2363 109),(R Z4078 u96 96),Z948⟩,⟨(R u82 Z1316 82),Z2901,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u63 Z3232 63),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z345,Z2067,Z4014,Z345⟩,⟨Z1051,(R (R Z2615 u59 59) u179 179),Z4107,Z1051⟩,⟨(R u123 Z1383 123),Z2992,(R u123 Z1383 123),(R u123 Z1383 123)⟩,⟨Z1763,(R u63 Z3273 63),Z1763,Z1763⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2191 u59 59) u171 171),(R Z4035 u96 96),(R u79 Z556 79)⟩,⟨(R Z1151 u151 151),Z2696,Z4152,(R Z1151 u151 151)⟩,⟨(R Z1473 u157 157),(R u127 (R u123 Z3057 123) 127),(R Z1473 u157 157),(R Z1473 u157 157)⟩,⟨(R u98 Z1837 98),(R Z3907 u72 72),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1943 98),(R Z3938 u76 76),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z901 82),(R u109 Z2311 109),Z4062,(R u82 Z901 82)⟩,⟨Z1235,(R u63 Z2814 63),Z1235,Z1235⟩,⟨(R u63 Z1568 63),(R Z3198 u190 190),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u65 Z237 65),Z2015,Z3982,(R u65 Z237 65)⟩,⟨Z962,(R u112 (R u80 Z2474 80) 112),Z4082,Z962⟩,⟨(R u82 Z1328 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R u63 Z3238 63),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z2097 109),(R Z4019 u96 96),(R u65 Z446 65)⟩,⟨(R u117 Z1064 117),Z2624,Z4112,(R u117 Z1064 117)⟩,⟨Z1400,Z3004,Z1400,Z1400⟩,⟨Z1780,Z3632,Z1780,Z1780⟩⟩,⟨⟨(R u79 Z656 79),(R u123 Z2199 123),Z4039,(R u79 Z656 79)⟩,⟨Z1158,(R u117 Z2736 117),Z4157,Z1158⟩,⟨(R (R Z1496 u95 95) u125 125),(R u123 Z3068 123),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z1852,(R Z3916 u72 72),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1979 u167 167),(R Z3944 u78 78),(R u65 Z125 65)⟩,⟨(R u82 Z907 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4066 u96 96),(R u82 Z907 82)⟩,⟨Z1267,(R u63 Z2826 63),Z1267,Z1267⟩,⟨(R (R Z1629 u16 16) u160 160),Z3220,(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩,⟨⟨Z300,Z2040,(R Z3988 u96 96),Z300⟩,⟨(R u82 Z997 82),Z2488,Z4095,(R u82 Z997 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2935 u59 59) u185 185),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩,⟨(R u98 Z1735 98),(R u63 Z3245 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2114,Z4023,(R u65 Z452 65)⟩,⟨(R u82 Z1103 82),(R Z2643 u119 119),Z4120,(R u82 Z1103 82)⟩,⟨Z1429,Z3015,Z1429,Z1429⟩,⟨Z1791,(R (R Z3896 u72 72) u78 78),Z1791,Z1791⟩⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R u123 Z2212 123),Z4047,(R u109 (R u79 Z660 79) 109)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4165,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1503,(R (R Z3094 u59 59) u188 188),Z1503,Z1503⟩,⟨(R u117 (R u109 Z1886 109) 117),(R Z3922 u76 76),(R u117 (R u109 Z1886 109) 117),(R u117 (R u109 Z1886 109) 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 (R u109 Z1898 109) 117),(R Z3927 u76 76),(R u65 Z26 65)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u112 Z2254 112),Z4052,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1191,(R u117 Z2783 117),Z1191,Z1191⟩,⟨Z1535,(R u123 Z3105 123),Z1535,Z1535⟩⟩,⟨⟨(R u65 Z130 65),Z1997,(R Z3950 u78 78),(R u65 Z130 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 (R u109 Z2357 109) 112),(R Z4075 u96 96),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1282,(R Z2884 u184 184),Z1282,Z1282⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z3225 u125 125) u128 128),(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z342,(R u112 Z2054 112),Z4006,Z342⟩,⟨(R u82 Z1010 82),(R u98 (R u82 Z2586 82) 98),Z4101,(R u82 Z1010 82)⟩,⟨(R u123 Z1371 123),(R Z2963 u125 125),(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨(R u98 Z1742 98),(R u63 Z3268 63),(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u98 Z2157 98),Z4032,(R u79 Z550 79)⟩,⟨(R u82 Z1120 82),Z2690,Z4146,(R u82 Z1120 82)⟩,⟨Z1456,(R u127 (R u123 Z3051 123) 127),Z1456,Z1456⟩,⟨(R u98 Z1827 98),(R (R Z3903 u72 72) u96 96),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1936 98),(R Z3934 u76 76),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2273 u76 76),Z4058,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1215,Z2794,Z1215,Z1215⟩,⟨(R u63 Z1560 63),(R u63 Z3128 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2009 u111 111) u119 119),(R Z3958 u78 78),(R u65 Z231 65)⟩,⟨Z950,(R u112 Z2367 112),Z4079,Z950⟩,⟨(R u82 Z1319 82),Z2904,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u63 Z3234 63),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u79 Z346 79),Z2080,Z4016,(R u79 Z346 79)⟩,⟨(R u117 Z1053 117),(R (R Z2619 u59 59) u179 179),Z4108,(R u117 Z1053 117)⟩,⟨(R u123 Z1387 123),Z2997,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z1777,Z3317,Z1777,Z1777⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2195 u59 59) u171 171),Z4036,(R u79 Z557 79)⟩,⟨(R Z1153 u151 151),Z2697,Z4154,(R Z1153 u151 151)⟩,⟨Z1478,(R u127 (R u123 Z3061 123) 127),Z1478,Z1478⟩,⟨(R u98 Z1838 98),(R Z3912 u72 72),(R u98 Z1838 98),(R u98 Z1838 98)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1948 98),(R Z3939 u76 76),Z88⟩,⟨(R u82 Z902 82),(R u109 Z2320 109),Z4063,(R u82 Z902 82)⟩,⟨Z1248,(R u63 Z2815 63),Z1248,Z1248⟩,⟨(R u63 Z1571 63),(R Z3199 u190 190),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u65 Z238 65),Z2018,Z3984,(R u65 Z238 65)⟩,⟨Z966,(R u112 (R u80 Z2476 80) 112),Z4090,Z966⟩,⟨(R u82 Z1329 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1730 98),(R u63 Z3239 63),(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z2102 109),Z4020,(R u65 Z447 65)⟩,⟨(R u117 Z1065 117),(R u123 Z2635 123),Z4113,(R u117 Z1065 117)⟩,⟨Z1401,Z3007,Z1401,Z1401⟩,⟨Z1781,Z3670,Z1781,Z1781⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R u123 Z2204 123),Z4043,(R u109 (R u79 Z657 79) 109)⟩,⟨Z1161,(R u117 Z2745 117),Z4162,Z1161⟩,⟨(R (R Z1497 u95 95) u125 125),Z3071,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z1877 u45 45) u53 53),(R Z3917 u72 72),(R (R Z1877 u45 45) u53 53),(R (R Z1877 u45 45) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1982 u167 167),(R Z3945 u78 78),(R u65 Z126 65)⟩,⟨(R u82 Z909 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4067 u96 96),(R u82 Z909 82)⟩,⟨Z1268,Z2859,Z1268,Z1268⟩,⟨(R (R Z1630 u16 16) u160 160),Z3221,(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩,⟨⟨Z304,(R u112 Z2042 112),Z3991,Z304⟩,⟨(R u82 Z998 82),(R u117 Z2525 117),Z4096,(R u82 Z998 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2938 u59 59) u185 185),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨(R u98 Z1736 98),(R u63 Z3246 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z455,(R u98 Z2145 98),Z4027,Z455⟩,⟨(R u82 Z1107 82),Z2647,Z4121,(R u82 Z1107 82)⟩,⟨(R (R Z1443 u76 76) u96 96),Z3016,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z1795,(R Z3899 u72 72),Z1795,Z1795⟩⟩,⟨⟨(R u109 Z663 109),(R Z2218 u111 111),Z4048,(R u109 Z663 109)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4166,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1504,(R (R Z3096 u59 59) u188 188),Z1504,Z1504⟩,⟨(R u109 Z1887 109),(R Z3923 u76 76),(R u109 Z1887 109),(R u109 Z1887 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
