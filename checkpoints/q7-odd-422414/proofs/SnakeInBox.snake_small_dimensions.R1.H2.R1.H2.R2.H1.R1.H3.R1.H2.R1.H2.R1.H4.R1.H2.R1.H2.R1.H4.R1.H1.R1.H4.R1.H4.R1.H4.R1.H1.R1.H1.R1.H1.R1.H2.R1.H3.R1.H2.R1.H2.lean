import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126455514972206) (lf 155655) (lf 155655)) (lf 7084274890716363292816) (lf 7047028745) (lf 134706483716275)) (node (node (lf 918828892453732493) (lf 15369764960) (lf 918828892453732493) (lf 918828892453732493)) (lf 58827026554891) (lf 16309199059) (lf 3440927)) (node (lf 30238650327047) (lf 7852171285) (lf 136904298930329) (lf 3342691)) (node (lf 51129237069845) (lf 12953542837) (lf 1612345848116068390) (lf 133051108442136))) (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 13758980235) (lf 16443662549)) (node (node (lf 96217938911371) (lf 131956831289446) (lf 96217938911371) (lf 96217938911371)) (lf 26941189316623) (lf 16443416787) (lf 3522863)) (node (lf 100615985488007) (lf 1396146124410372118) (lf 14094516378) (lf 3539313)) (node (lf 88521357582479) (lf 1581121) (lf 66528037642281) (lf 133051376877596))) (node (node (node (lf 92918464454791) (lf 117660629778496) (lf 92918464454791) (lf 92918464454791)) (lf 88859811084653856798556166) (lf 5436399631) (lf 136905574121656)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 118761685926086) (lf 3522881)) (node (lf 119309428072601) (lf 66524816023605) (lf 123709890863261) (lf 85771570872336)) (node (lf 53328528793617) (lf 1728707) (lf 7315742763) (lf 133051511095326))) (node (node (node (lf 9597722763) (lf 15436636262) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 62128917192721) (lf 3293443)) (node (lf 29139004497941) (lf 8855301943827497320592) (lf 53332287234073) (lf 3539279)) (node (lf 10671595675) (lf 136902151184553) (lf 1859683) (lf 136349106503696)) (node (lf 88521357598865) (lf 5839052807) (lf 1657386792527921232) (lf 1335402)))) (node (node (node (node (lf 1335431) (lf 136351119769646) (lf 1335431) (lf 1335431)) (lf 319523) (lf 13490512009) (lf 134156727894194)) (node (node (lf 2080514063) (lf 133055940280416) (lf 2080514063) (lf 2080514063)) (lf 837765199746654370) (lf 133605092909203) (lf 3178789)) (node (lf 87421443301523) (lf 12148170901) (lf 9150593986187843240088) (lf 3506535)) (node (lf 121506572230805) (lf 1532085) (lf 15638257863) (lf 95667980976156))) (node (node (node (lf 11208302727) (lf 13087752250) (lf 11208302727) (lf 11208302727)) (lf 1876137) (lf 7315497035) (lf 9150688575524852891828)) (node (node (lf 783713206245908614) (lf 16241279082) (lf 783713206245908614) (lf 783713206245908614)) (lf 1360112928808026126) (lf 14564368533) (lf 3424565)) (node (lf 6715326495144419672198) (lf 101167352135846) (lf 15101305045) (lf 3252619)) (node (lf 87971601793166) (lf 175926222913568) (lf 136904835915977) (lf 95668115193886))) (node (node (node (lf 92919001391241) (lf 126456722931776) (lf 92919001391241) (lf 92919001391241)) (lf 100616656707719) (lf 183623408467982) (lf 942187)) (node (lf 5570224147) (lf 97318524526737) (lf 118211594469526) (lf 3227973)) (node (lf 7969822186296669536392) (lf 101717107974297) (lf 1585320401323098144) (lf 100065222246416)) (node (lf 53328528777241) (lf 1646787) (lf 7181262891) (lf 12214255651))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (lf 15637749927) (lf 132506252353737) (lf 3482023)) (node (lf 99516339658901) (lf 102816619602099) (lf 119311441764505) (lf 3359063)) (node (lf 10537361547) (lf 9150449853405433594024) (lf 827491) (lf 95667712540696)) (node (lf 123705863954577) (lf 127007083520135) (lf 16175177961) (lf 16241680498)))) (node (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (lf 1368227) (lf 15638143177) (lf 2007157)) (node (node (lf 25840603750407) (lf 1876074) (lf 25840603750407) (lf 25840603750407)) (lf 3020251149) (lf 6241820755) (lf 3326245)) (node (lf 100615985504407) (lf 1482901) (lf 14832787659) (lf 3342697)) (node (lf 1302559) (lf 12953493661) (lf 127008828350631) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 1026919682631073954) (lf 14832738507) (lf 1693419988130267192)) (node (node (lf 114908697059469) (lf 136355683172466) (lf 114908697059469) (lf 114908697059469)) (lf 11745452175) (lf 48934106488855) (lf 3506487)) (node (lf 1253401) (lf 100617260679318) (lf 1810645) (lf 3473785)) (node (lf 18144022470681) (lf 106115221553312) (lf 136905372803241) (lf 10603749406))) (node (node (node (lf 900803498022609030) (lf 136352327729216) (lf 900803498022609030) (lf 900803498022609030)) (lf 127005875364007) (lf 6510223433) (lf 2007277)) (node (lf 10403094675) (lf 106114751766673) (lf 53332287348809) (lf 3211591)) (node (lf 17044376608787) (lf 136902151184567) (lf 123709890961617) (lf 13087408144)) (node (lf 35736342700049) (lf 1745097) (lf 16175177901) (lf 12885426211))) (node (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (lf 12416524425) (lf 1080987069898653896) (lf 3326217)) (node (lf 17044108140563) (lf 133603213631667) (lf 136903762043081) (lf 3539287)) (node (lf 102815008776331) (lf 1531963) (lf 1876195) (lf 10201096216)) (node (lf 123705863938201) (lf 1035945575395639430) (lf 132507057660081) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 434211) (lf 1663051) (lf 13724904574675183108148)) (node (node (lf 96216999387275) (lf 16242221170) (lf 96216999387275) (lf 96216999387275)) (lf 15906250925) (lf 7852499029) (lf 3359023)) (node (lf 118209782161559) (lf 30239992635415) (lf 120960373571738) (lf 3375473)) (node (lf 1288047087694594062) (lf 1581213) (lf 66528037642343) (lf 15369207836))) (node (node (node (lf 7305658333200028598407) (lf 133053390143546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 15906513101) (lf 136905641238713)) (node (lf 6493974569610265067656) (lf 35737416622121) (lf 1540278906820018198) (lf 3408193)) (node (lf 101715631349911) (lf 35737953558553) (lf 1810589) (lf 3219847)) (node (lf 18144022437905) (lf 680003) (lf 8855486620552901755048) (lf 15369224222))) (node (node (node (lf 5033287691) (lf 15033983072) (lf 5033287691) (lf 5033287691)) (lf 3288670247) (lf 62128917192781) (lf 3162371)) (node (lf 14161207443) (lf 132503030800529) (lf 66526426882073) (lf 3359055)) (node (lf 32437673615371) (lf 106115288703129) (lf 123709823844512) (lf 126453501706256)) (node (lf 88521357631641) (lf 1026937276964864194) (lf 1974447) (lf 14362632278))) (node (node (node (lf 95117487743115) (lf 14362165334) (lf 95117487743115) (lf 95117487743115)) (lf 1400875) (lf 12470512450370236071954) (lf 3490073)) (node (lf 47832447000599) (lf 8929043885775664726162) (lf 123709622493337) (lf 3473761)) (node (lf 12550627467) (lf 12550824091) (lf 1892455) (lf 15369175064)) (node (lf 106113677861009) (lf 4899528713) (lf 7852679251) (lf 117659421818926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677810734) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8265006124671624773784) (lf 14027399367) (lf 134706483585203)) (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 102816082665643) (lf 14295916691) (lf 3473695)) (node (lf 47830836371463) (lf 11363716797751741530132) (lf 136903761928345) (lf 3359079)) (node (lf 10477894764999764770828) (lf 12953542829) (lf 1612345298024710182) (lf 136349643374616))) (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 112163810721930) (lf 16443662517)) (node (node (lf 96217938911367) (lf 133056342933606) (lf 96217938911367) (lf 96217938911367)) (lf 1360113478899417126) (lf 14295916693) (lf 3277107)) (node (lf 118208171532423) (lf 101717107957911) (lf 1810525) (lf 3277173)) (node (lf 720663361889681550) (lf 35737953509409) (lf 108807456308923179341512744) (lf 136349911810076))) (node (node (node (lf 110510650499207) (lf 123158187999296) (lf 110510650499207) (lf 110510650499207)) (lf 88859811120682653817520134) (lf 183623811153990) (lf 136905573990584)) (node (lf 1204243) (lf 62126769446953) (lf 972895731106496662) (lf 3547567)) (node (lf 6789122479188201341064) (lf 66524816023593) (lf 15101304989) (lf 86871082516496)) (node (lf 53330676293663) (lf 1859779) (lf 59930564976683) (lf 136350046027806))) (node (node (node (lf 11476770955) (lf 868419) (lf 11476770955) (lf 11476770955)) (lf 11879653543) (lf 132506252353741) (lf 3326211)) (node (lf 46731190542357) (lf 8855301943827497287824) (lf 66526963769369) (lf 3162451)) (node (lf 102814874558611) (lf 136902151184537) (lf 106994141370980030466244642) (lf 85772107743256)) (node (lf 106113677910169) (lf 98531217821732469624815622) (lf 1657386792527921200) (lf 16107044899)))) (node (node (node (node (lf 1597575) (lf 102266795671606) (lf 1597575) (lf 1597575)) (lf 352291) (lf 14564335817) (lf 134156727763122)) (node (node (lf 3154255887) (lf 136354475212896) (lf 3154255887) (lf 3154255887)) (lf 783720904639398026) (lf 16309182611) (lf 3195173)) (node (lf 100615582834835) (lf 16443154611) (lf 9150562459341049888920) (lf 3539303)) (node (lf 10537361549) (lf 12550774941) (lf 15638257831) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 6241787981) (lf 2039929)) (node (node (lf 1187857) (lf 16643981418) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 16443482325) (lf 3359031)) (node (lf 7895918115861830975622) (lf 101167352135830) (lf 15101305037) (lf 3375481)) (node (lf 87971601760398) (lf 1441187618644951072) (lf 136904835915945) (lf 100066161770526))) (node (node (node (lf 110511187435657) (lf 12885770304) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 1712209) (lf 942139)) (node (lf 3422773267) (lf 106114751783081) (lf 1777753) (lf 3260741)) (node (lf 7969822190145161576584) (lf 136901614297269) (lf 1585320401323032608) (lf 102264245534736)) (node (lf 35736342732817) (lf 1679555) (lf 1941613) (lf 12215148598))) (node (node (node (lf 13624270987) (lf 16241279043) (lf 13624270987) (lf 13624270987)) (lf 12416589993) (lf 123709085524113) (lf 3514795)) (node (lf 954862087250813074) (lf 133602945179827) (lf 123709622509769) (lf 3424599)) (node (lf 12550643867) (lf 9150449853405433594008) (lf 860261) (lf 100065759117336)) (node (lf 123708011454623) (lf 127008023044231) (lf 16175177937) (lf 16643981347)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 1400995) (lf 14564270217) (lf 66528306159701)) (node (node (lf 2080497671) (lf 16107044965) (lf 2080497671) (lf 2080497671)) (lf 7315267629) (lf 7852433491) (lf 3211559)) (node (lf 118208171548823) (lf 2007221) (lf 14832787611) (lf 3244397)) (node (lf 17044242358287) (lf 1581237) (lf 15503777959) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 15906480331) (lf 1693419988130136120)) (node (lf 97316511015049) (lf 792729753094504590) (lf 1540279456911474758) (lf 3522871)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 14832803997) (lf 3506553)) (node (lf 18144022470673) (lf 1597507) (lf 132506789159081) (lf 13087522846))) (node (node (node (lf 900812294115631238) (lf 14362001475) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 7584096337) (lf 2007261)) (node (lf 12013707411) (lf 132503030833297) (lf 66526963769431) (lf 3342663)) (node (lf 17044376608779) (lf 101717107875993) (lf 123709890961569) (lf 117657408552976)) (node (lf 53328528744465) (lf 1876169) (lf 15906480301) (lf 12886237248))) (node (node (node (lf 7453250302387237781643) (lf 123159664394326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637881001) (lf 1080978823225868432) (lf 3457297)) (node (lf 17044108140551) (lf 133602945163411) (lf 119311441666201) (lf 3318163)) (node (lf 10671579275) (lf 3959840795) (lf 1908965) (lf 13087473688)) (node (lf 106113677893777) (lf 1646665) (lf 1085497268139327664) (lf 105564793733166)))) (node (node (node (node (lf 2617319431) (lf 126456051843126) (lf 2617319431) (lf 2617319431)) (lf 434217) (lf 7181279307) (lf 16712114419)) (node (node (lf 87420906365063) (lf 16643981413) (lf 87420906365063) (lf 87420906365063)) (lf 1417357) (lf 7852433429) (lf 3440943)) (node (lf 100615985488019) (lf 1396146674501828646) (lf 14765670554) (lf 3457393)) (node (lf 1288047087694561294) (lf 1482909) (lf 66527500755017) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 56628003266567) (lf 14027432077) (lf 136905641107641)) (node (lf 7674566190327676371080) (lf 35737416622097) (lf 119311441748119) (lf 3440961)) (node (lf 119307817394327) (lf 66524816023607) (lf 15101305045) (lf 3416479)) (node (lf 35736342749209) (lf 811075) (lf 9150666052578913616040) (lf 126454441230366))) (node (node (node (lf 2885902347) (lf 1876035) (lf 2885902347) (lf 2885902347)) (lf 2751782921) (lf 53331750395921) (lf 3187075)) (node (lf 12013756563) (lf 132504104607889) (lf 66526963769429) (lf 3440975)) (node (lf 87421711769747) (lf 136902151184565) (lf 123709823778976) (lf 9664544784)) (node (lf 88521357631633) (lf 1630279) (lf 1892527) (lf 15033720928))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 58827026571307) (lf 14430150867) (lf 3522841)) (node (lf 30238650327059) (lf 8929061900174174208146) (lf 136903762026649) (lf 3490145)) (node (lf 6862900449933387776138) (lf 12550758555) (lf 57731273252903) (lf 126454038577176)) (node (lf 123705863905425) (lf 7047094345) (lf 7852679219) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 131953073193006) (lf 1138823) (lf 1138823)) (lf 8265006124671624773776) (lf 14564270279) (lf 133605898215603)) (node (node (lf 17043571204103) (lf 15033253984) (lf 17043571204103) (lf 17043571204103)) (lf 102815948431499) (lf 16309215443) (lf 3490079)) (node (lf 47832447049751) (lf 12416622771) (lf 9150593986187843240136) (lf 3424615)) (node (lf 10805813403) (lf 12953542813) (lf 15638257891) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 105565599039546) (lf 9597689991) (lf 9597689991)) (lf 1417385) (lf 1679437) (lf 16712114389)) (node (node (lf 783705509597364358) (lf 136354877866086) (lf 783705509597364358) (lf 783705509597364358)) (lf 1360113478899417102) (lf 14832836821) (lf 3309875)) (node (lf 118209782210711) (lf 100617327796375) (lf 53332555767837) (lf 3309941)) (node (lf 720663361889681550) (lf 175926222979120) (lf 108807751456828358694338600) (lf 10603487262))) (node (node (node (lf 92919001325703) (lf 12885729344) (lf 92919001325703) (lf 92919001325703)) (lf 100617059377319) (lf 183623811153934) (lf 136904768684216)) (node (lf 3422724115) (lf 62126769446929) (lf 118761685926038) (lf 3178821)) (node (lf 7969714099905612644488) (lf 66524816023577) (lf 1843297) (lf 10939924496)) (node (lf 18143888220177) (lf 696397) (lf 7181459531) (lf 11677319203))) (node (node (node (lf 13624254603) (lf 1597546) (lf 13624254603) (lf 13624254603)) (lf 12416524455) (lf 123709085556881) (lf 3350935)) (node (lf 10182981059645284720658) (lf 1466419) (lf 123709622509781) (lf 3277139)) (node (lf 10537361555) (lf 136901614182553) (lf 1035953273856082082) (lf 86871619387416)) (node (lf 123705863954585) (lf 127008023060679) (lf 1657386792527724592) (lf 16107462768)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 417827) (lf 15638077641) (lf 1099011914909499570)) (node (node (lf 25840603750411) (lf 15436914790) (lf 25840603750411) (lf 25840603750411)) (lf 837764100167843978) (lf 8929188018558074372242) (lf 3260709)) (node (lf 118207768879251) (lf 1515701) (lf 9150593986187843141784) (lf 3211625)) (node (lf 14832345237) (lf 1532077) (lf 15504007367) (lf 102265050841116))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 1876141) (lf 7315628109) (lf 66527500640313)) (node (node (lf 82209907429036952849072140) (lf 133057014022256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702671) (lf 14832803989) (lf 3424567)) (node (lf 7896026202252887867526) (lf 828762948696850582) (lf 1843421) (lf 3424633)) (node (lf 87421510402190) (lf 12953526449) (lf 128108608430249) (lf 102265185058846))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774343) (lf 6510223437) (lf 876603)) (node (lf 5570453523) (lf 97318524493969) (lf 53332287348821) (lf 3293509)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 1585320401054597152) (lf 105562780467216)) (node (lf 53328528777233) (lf 1745091) (lf 13429720636300764741676) (lf 12482723875))) (node (node (node (lf 11476885643) (lf 16241942642) (lf 11476885643) (lf 11476885643)) (lf 11879653513) (lf 132505178546321) (lf 3547567)) (node (lf 954862087519248530) (lf 133603213615283) (lf 136904298930391) (lf 3473751)) (node (lf 102815008776339) (lf 9150449853405433495704) (lf 893029) (lf 102264782405656)) (node (lf 88521223381137) (lf 963880284776317062) (lf 16175177905) (lf 16644333688)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 1466531) (lf 15638012041) (lf 66528306159669)) (node (node (lf 3154370575) (lf 16108003440) (lf 3154370575) (lf 3154370575)) (lf 1417387) (lf 6241853525) (lf 3309863)) (node (lf 100615582834823) (lf 1499191) (lf 14161633435) (lf 3342701)) (node (lf 10551681742394114621454) (lf 12953428125) (lf 1044962122311188646) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 12483117114) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 13758980237) (lf 1693419987324829752)) (node (lf 114908697059465) (lf 1450033) (lf 1540279456911474710) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 35737953558581) (lf 1810637) (lf 3539321)) (node (lf 35736342749213) (lf 581699) (lf 136904835670185) (lf 117658348077086))) (node (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (lf 8486285992611741450374) (lf 6510223377) (lf 1941725)) (node (lf 10403111059) (lf 106114751733905) (lf 53332287348761) (lf 3195211)) (node (lf 32437673631771) (lf 136901614297257) (lf 123709890896033) (lf 123154966773776)) (node (lf 53330676293657) (lf 1745101) (lf 1080994217999302828) (lf 1597603))) (node (node (node (lf 24740957888523) (lf 15369683030) (lf 24740957888523) (lf 24740957888523)) (lf 15637749897) (lf 1728595) (lf 3326229)) (node (lf 30238650343447) (lf 133603213598867) (lf 136903762043033) (lf 3375457)) (node (lf 12550660251) (lf 3959775259) (lf 1941733) (lf 117657945423896)) (node (lf 123705863938193) (lf 5436416071) (lf 1990771) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 12214681654) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370633250) (lf 7181262859) (lf 136905641320661)) (node (node (lf 96216999387271) (lf 16644874360) (lf 96216999387271) (lf 96216999387271)) (lf 1941677) (lf 14564368595) (lf 3457327)) (node (lf 118208171532435) (lf 1396146674501828630) (lf 14765605018) (lf 3482023)) (node (lf 1288046537603203086) (lf 1417373) (lf 66527500754985) (lf 10469851164))) (node (node (node (lf 9740205152083657170950) (lf 12885450816) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540137479) (lf 15906611405) (lf 136904835801273)) (node (lf 7674638247921714299016) (lf 62126769446959) (lf 119311441649815) (lf 3473729)) (node (lf 119307280507017) (lf 66524279136297) (lf 123709890928797) (lf 3383707)) (node (lf 53328528793625) (lf 1630403) (lf 7315742819) (lf 10604068894))) (node (node (node (lf 5033385995) (lf 1876163) (lf 5033385995) (lf 5033385995)) (lf 3825606697) (lf 62128917192777) (lf 3195139)) (node (lf 14161240211) (lf 8855301943827497320616) (lf 53332287332377) (lf 3457359)) (node (lf 87421711769739) (lf 136901614280857) (lf 123709555343520) (lf 131951059927056)) (node (lf 106113677910173) (lf 5839069255) (lf 16108011694) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 133055269191766) (lf 918828891648401546) (lf 918828891648401546)) (lf 32438747488267) (lf 133605092925651) (lf 3391773)) (node (lf 47830836371475) (lf 7852171315) (lf 136904298930377) (lf 3514795)) (node (lf 1286173) (lf 102816351084699) (lf 1612345848116297798) (lf 10201415704)) (node (lf 123708011454617) (lf 7047159881) (lf 7718199347) (lf 11677769774))))) (node (node (node (node (node (lf 1204359) (lf 133052584837166) (lf 1204359) (lf 1204359)) (lf 8265006124671490523280) (lf 15638012103) (lf 134156727894226)) (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 102816082649227) (lf 14430134419) (lf 3522847)) (node (lf 47832446984199) (lf 1482931) (lf 8265118743802991411352) (lf 3457383)) (node (lf 10537361557) (lf 1581243) (lf 128108608643239) (lf 10940022812))) (node (node (node (lf 10134560903) (lf 12482797626) (lf 10134560903) (lf 10134560903)) (lf 1482921) (lf 6241755211) (lf 16712114357)) (node (node (lf 783713206245908618) (lf 16107044970) (lf 783713206245908618) (lf 783713206245908618)) (lf 1360113478899384334) (lf 16443449557) (lf 3326259)) (node (lf 118209782145159) (lf 828762948696850582) (lf 53332555702301) (lf 3342709)) (node (lf 87971601793174) (lf 175926222979104) (lf 136905372803303) (lf 10940039198))) (node (node (node (lf 110511187370119) (lf 15369502784) (lf 110511187370119) (lf 110511187370119)) (lf 96218610196615) (lf 183623811121166) (lf 1121530463204868280)) (node (lf 1812127763) (lf 106114751783085) (lf 118761685827734) (lf 3195205)) (node (lf 7969822190145161576596) (lf 106115288719541) (lf 1585320401323098192) (lf 95667175669776)) (node (lf 35736342732825) (lf 11953940565911115726914) (lf 7181459499) (lf 11678277678))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 11342766217) (lf 132505178579089) (lf 3449251)) (node (lf 86321931657363) (lf 92487031319405306755432466) (lf 136903762043093) (lf 3342675)) (node (lf 102814874558603) (lf 7084382990303170461848) (lf 1089996469384528034) (lf 10939990040)) (node (lf 106113677910161) (lf 118210990497927) (lf 1657386792259289136) (lf 16241279011)))) (node (node (node (node (lf 1335435) (lf 12214362166) (lf 1335435) (lf 1335435)) (lf 811043) (lf 14027399305) (lf 133605831098546)) (node (node (lf 2080497675) (lf 868453) (lf 2080497675) (lf 2080497675)) (lf 837765199679471754) (lf 1744981) (lf 3309861)) (node (lf 87421443301511) (lf 12416622741) (lf 9150593986187708924056) (lf 3309929)) (node (lf 8117288054694580748428) (lf 1532061) (lf 15504007335) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 1876149) (lf 14027432139) (lf 1693419988130267224)) (node (node (lf 82209907429036952849072136) (lf 136355548954736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96218744414351) (lf 1761367) (lf 3473719)) (node (lf 7896026205551422750854) (lf 101167352037526) (lf 15101304989) (lf 3449251)) (node (lf 1318945) (lf 12953526433) (lf 136905372803273) (lf 105563719991326))) (node (node (node (lf 110512261243017) (lf 133053792796736) (lf 110512261243017) (lf 110512261243017)) (lf 100617059360903) (lf 7583965261) (lf 16443613405)) (node (lf 10134659219) (lf 132503030849705) (lf 66526426882133) (lf 3342661)) (node (lf 1269787) (lf 106115288719513) (lf 12986944727638820388896) (lf 9664225296)) (node (lf 53330676293661) (lf 1679561) (lf 16175177933) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 15637815465) (lf 132506252353681) (lf 3293449)) (node (lf 1237015) (lf 102816619585683) (lf 123709622509721) (lf 3490135)) (node (lf 10671579283) (lf 9150449853405299277976) (lf 958565) (lf 105563317338136)) (node (lf 106113677893785) (lf 1035937878814244998) (lf 132507057856721) (lf 100067235512366)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 1859747) (lf 8560262142083443769480) (lf 66528305913909)) (node (node (lf 87420906365067) (lf 16241279077) (lf 87420906365067) (lf 87420906365067)) (lf 1450157) (lf 7852466261) (lf 3326247)) (node (lf 118207768879239) (lf 31339772698647) (lf 14765670602) (lf 3285391)) (node (lf 1288047087694594070) (lf 1581229) (lf 1908841) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 131953878499386) (lf 13356032135) (lf 13356032135)) (lf 56628003282983) (lf 14832771277) (lf 136905641238745)) (node (lf 114910844559497) (lf 35737416622125) (lf 1540279456911376406) (lf 3375425)) (node (lf 119307280507029) (lf 66524279136309) (lf 14832738461) (lf 3187075)) (node (lf 53328528793629) (lf 614467) (lf 9150666052579048063176) (lf 123155906297886))) (node (node (node (lf 1812062219) (lf 15033172035) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 7583965201) (lf 16376496348)) (node (lf 12013723795) (lf 132504104607913) (lf 66526426882121) (lf 3342667)) (node (lf 32437673615379) (lf 136901614297241) (lf 123709823844560) (lf 15369109520)) (node (lf 53330676293649) (lf 1876181) (lf 1974503) (lf 14362001443))) (node (node (node (lf 86321394720907) (lf 126458199326806) (lf 86321394720907) (lf 86321394720907)) (lf 8560118009301034123400) (lf 47834460741651) (lf 3424537)) (node (lf 47830836387863) (lf 6863008549520194945170) (lf 136904298930389) (lf 3440993)) (node (lf 12550627475) (lf 12550824107) (lf 2007269) (lf 123155503644696)) (node (lf 123708011454621) (lf 7047028807) (lf 7852679267) (lf 13087653934)))) (node (node (node (node (lf 2617368583) (lf 131953610063926) (lf 2617368583) (lf 2617368583)) (lf 1384611) (lf 12175328511995280900106) (lf 136905641320629)) (node (node (lf 96217938927759) (lf 15435907174) (lf 96217938927759) (lf 96217938927759)) (lf 1433647) (lf 14832804051) (lf 3506479)) (node (lf 118209782145171) (lf 1396146674501730326) (lf 120960373571738) (lf 3506545)) (node (lf 88521357615255) (lf 864793395117523100) (lf 66528037642313) (lf 131951865233436))) (node (node (node (lf 84122371432583) (lf 13087801408) (lf 84122371432583) (lf 84122371432583)) (lf 88858040197222780681601030) (lf 14832738445) (lf 136905574121688)) (node (lf 7674638256168252850316) (lf 62125695688721) (lf 118211661586583) (lf 3506497)) (node (lf 119309428007063) (lf 66524279136281) (lf 15101305037) (lf 83572547584016)) (node (lf 35736342749201) (lf 1663171) (lf 7315742795) (lf 131951999451166))) (node (node (node (lf 5033517067) (lf 15435874371) (lf 5033517067) (lf 5033517067)) (lf 7046832169) (lf 53331750363153) (lf 3260675)) (node (lf 14161436819) (lf 8855234388183685070992) (lf 66526963769417) (lf 3490127)) (node (lf 102815008792731) (lf 106115288604825) (lf 1013430876934635680) (lf 133050571571216)) (node (lf 123705863954589) (lf 6912925767) (lf 1974385) (lf 868387))) (node (node (node (lf 918828892453707914) (lf 136353804124246) (lf 918828892453707914) (lf 918828892453707914)) (lf 58827831894059) (lf 118211795902611) (lf 3359007)) (node (lf 47832446984211) (lf 7852204085) (lf 123709622395033) (lf 3539297)) (node (lf 15944730714125) (lf 102816283967642) (lf 1612345848116297766) (lf 131951596797976)) (node (lf 123708011454609) (lf 5973286921) (lf 134706483716307) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1732459c4850981 0xb143f948b58ada 0xaf43a648b7857e 0x110a45cc8b70e8e) (w 0xeec2be48bb88a6 0x83c2bf48bd876a 0x102c1ec48bf8412 0x230e16287609183)) (q (w 0x1c0a462c0870549 0x1cf433f47038e7a 0x65c463c6b70cff 0x220c2cc888a9193) (w 0x233639e86b69197 0x22bc44384e30efd 0x18c43348730919f 0x19b436048d18e0e))) (q (q (w 0xeac33586be8d83 0x1cbc39648d38d0a 0xf6246bc6bb11ab 0x1cf434c48d989e6) (w 0x1cb439786f691b7 0x18cc46fc54d11bb 0x238e0e1854c91c3 0x1bd2472c5990c5d)) (q (w 0x23a60cd88e78cfe 0x1cb6333872d0c65 0x1aea475c7030e55 0x19a438348ed8e5e) (w 0x1a6646686988e0f 0xcaa466c8d10afd 0x10bc46048d18666 0x23c639e871891df)))) (q (q (q (w 0x1532479c8dd0c65 0x19b434348f58dea 0x1b2439487128d0f 0xcaa2e6c3c70b9a) (w 0xaf41d546c985e2 0x1a7438e86828e27 0x23de11983308e53 0x147247cc117098d)) (q (w 0x9fc15248fb80ce 0x70c0df875491fb 0x153431685e691ff 0x1adc37a87190756) (w 0x85417a80169203 0x24160f481aa9207 0xc6a483c1250359 0x102c26349098676))) (q (q (w 0x1ca40cc490b8806 0x243e18282f6921b 0x210a488c1eb0355 0x127447749138a5a) (w 0x147428d85590ab6 0x245e27a8644922b 0x66a48cc61b0c15 0x6aa48dc3a9118e)) (q (w 0x1f6400b491d8226 0xd4c0a1491f90aa 0x248e37e86fa9243 0x249e2a589258d7e) (w 0x191a494c71d0db9 0x15dc44e83630a02 0xb5c1d8492b8ae6 0x24be234855c925b))))) (q (q (q (q (w 0x1a7c36fc6fd0dbd 0x24ce15384471263 0x152a333c6670d59 0x5a400b493591ce) (w 0x5ac41487cf02ca 0x20fc3e98016926f 0x1f6c42c80168fa7 0x20a43e780168fb7)) (q (w 0xf1c33286ce8f9f 0x14ec1ec49398d22 0x13a446c493b8a7e 0x24f6296891491b3) (w 0xa9c34ec6690d39 0x8bc1cf493f8d7a 0x540bd4941845a 0xf0428b49438022))) (q (q (w 0x1cf43554945877e 0x251e46b86328d57 0x1ac24a4c6ab0d6d 0x1a1418f866b8cd6) (w 0x15d42bb86569297 0x156c28b88ef129b 0x1cbc375494f8a5a 0x12dc4a8c6810dd7)) (q (w 0x1ba639e86e892a7 0x199c34049558e56 0x1a14335832092af 0x20443e580168d0b) (w 0x19b633686a08f97 0x111c25b86eb0db5 0x204c19d887e8d43 0x94419849599082)))) (q (q (q (w 0x257629a83d892b7 0x205440984d31045 0x258637486f492bf 0x222a4b1c4f50c85) (w 0x259640a88430676 0x1f6643a87d90461 0x1a424b3c6c5078d 0x6a2332c21d0cca)) (q (w 0x4240d346918142 0x190a4b5c16d12d3 0x15dc304496d8c36 0xea24b8c57112df) (w 0x5d40d64973924a 0x25de24384c492eb 0x25e610882150661 0x25ee0b880a10359))) (q (q (w 0x25f61de83c10991 0x18224bfc62d0b01 0x24fc1d449818c36 0x26160b781a69307) (w 0x1bd439ec73d0db1 0x24ea4c4c447130f 0x1ee43df898b88d2 0x263e30d863e931b)) (q (w 0x111c4c8c9290d05 0x265638386ec9327 0x1914189826f0461 0xca24cbc2970c86) (w 0x24ac4cb8211042a 0x7f41d8862b0a02 0x634076492b869e 0x66a0c6c311095a)))))) (q (q (q (q (q (w 0x254c0cd49939326 0x2666067818c932f 0x1ed24cdc72f0db5 0x61c07646a18d42) (w 0x16642c0499d81a2 0x2686469819a933f 0x5a350c9930d41 0x5a3e3c7c70fee)) (q (w 0x3b24bcc97d12f2 0x62606884ad0312 0x181a184c30901d9 0x66a256c5710aee) (w 0x13124c9c2a70e52 0x952274c4e908fe 0x5543cd42558422 0x19023cdc8330f76))) (q (q (w 0xcaa4d1c5730aee 0x1c6a4d2c10b05de 0x134c40449a78cd2 0x89c1b549a98ff2) (w 0xaec1d5436b86da 0x26ae0ec81a686db 0xf0426149ad8226 0x11ec1ec49af877a)) (q (w 0x153e46e854e9363 0x19624d9c6b7074d 0xc34489b58e6e 0x9ec14089b7843a) (w 0xa06271863284f7 0xea24dcc4a901d9 0x1a641d449bb8d6e 0x196400149bd854a)))) (q (q (q (w 0x5bc3ed46598cb6 0xce419d87828cb7 0x1fbc19d87f2937f 0x270e0ba851a9383) (w 0x18ca4e2c0710a41 0xcfc14049c7867e 0x153e271854f0503 0x1dda4e4c2390b05)) (q (w 0xc544b2833f03c6 0xcec1d549cb9116 0x1b6647886d8939b 0x195a334c6690d79) (w 0x19a438d48f18c22 0x1c6e19d87ae8cd3 0x273e41f833b10e1 0x145c4aec53112b9))) (q (q (w 0x274e06c81a693a3 0xe9c4eac9490639 0x23c62e588f093af 0x195a4ecc1770a35) (w 0xc4c31449db8626 0x128424649dd8cae 0x17c62f885d493bf 0x1ab635688ed074d)) (q (w 0x23b61df83c10a41 0x1b14371c7370dc5 0x27862cb857c8e6f 0x1d724f1c1eb034d) (w 0xaf44f2c8050576 0x22e44f249e7853e 0x27a619f885093cb 0x1c124f5c4850a41))))) (q (q (q (q (w 0x14ac1ec49ed8e5e 0xcc01b84c893df 0x27ce25283d893e3 0x27d6253841307b1) (w 0x27de27284eb07b1 0xdba4fcc4fd07b1 0x136431949fb844a 0xb8c11282e093fb)) (q (w 0x190c13985b885c3 0x99412a42e38c7e 0x36c4ffc3310656 0x5a500c11b034e) (w 0x1b123b3c7730ece 0x1b161e38003136a 0x15924dac30705ed 0x127c2ac4a038bb6))) (q (q (w 0x87c00b4a05898a 0x281e23483d8843f 0x1822504c0970351 0xbc41984a0b8ac2) (w 0x157421b8558941b 0xf3c1ea850b141f 0x156c47785589423 0x2856178837e9427)) (q (w 0xec249cc9390439 0x102c2ac4a17852e 0x129c32b4a198ab6 0x28762da863e9437) (w 0x287e04b81e90351 0xf622b2c5710ac9 0xfb2026c229009a 0x25cc2a443ed880a)))) (q (q (q (w 0x288e230854c9443 0x1312512c6fd0e3d 0x1c0524a27890a 0x23e646c88f89453) (w 0x120428d84ab0c0d 0x28ae0f2896a8957 0x190a516c4d50a91 0x1312517c63f04e6)) (q (w 0xeaa518c4c9080a 0x28ce18e89499292 0x1fbc3f988091382 0x28de0438748946b) (w 0x28e60cb89510969 0x65c51dc8e70a91 0x28f628b814f0a46 0x28fe29084310a35))) (q (q (w 0x290606d837902f5 0x183a521c0f7032d 0x11942ad4a4585e2 0x1bc2114a4783fe) (w 0x66a524c51b0a2e 0x18a2525c31d12ae 0xe9a526c30b0c06 0x7d42394947928e)) (q (w 0xf541e885570ab2 0x29464b0854c949f 0x13e41ec4a53896e 0x13dc4fc4a5589fe) (w 0x281e2318a0693f3 0x66452bc8e70a99 0x65a52cc08908aa 0x237c31a4a5b82aa))))))) (q (q (q (q (q (q (w 0x1d8a46fc59909c6 0x6aa52ec73f0366 0x289437d4a5f83c2 0x289617886088df7) (w 0x6a2530c4530bc9 0x114c2a54a6382c2 0x25c0f081a294cb 0x15344c384428347)) (q (w 0xc7433586ee94cf 0x29a64c8819a8cd7 0x66a535c9570639 0x1782536c4b512a2) (w 0x254c0cb4a6f88a6 0x1532538c10512a7 0xb541d84a7388a2 0x29de131825494eb))) (q (q (w 0x251a53cc1b70f11 0xd4c1974a7b8666 0xf1a53fc24914fb 0x29e40cb46cf8d9e) (w 0x294a53cc14f02d6 0x1bba540c0f903aa 0x7ec2ae46ef8dfa 0x2a161f784c09507)) (q (w 0x1bfc543c6c1074d 0x2a2e0d781a89513 0x6a2359c6c30d65 0xd42624a8d80d6) (w 0x1bec2a340358982 0x10405e4a8f8bc2 0x1fcc4f28a349523 0x2a4e3598320946b)))) (q (q (q (w 0x1912542c0351509 0x13b42ab4a9586aa 0xcac0198254952f 0xf7c2594a998652) (w 0x2a7608281969537 0x2a7e21e84390aad 0x186436686f30e49 0x16642be4aa1878e)) (q (w 0x2a9637584b49547 0xd341944aa78dee 0x2aae2d3863e9553 0x270419f81fd0ed1) (w 0x1afc1d34aad8fde 0x2ac630d8656955f 0x9a42dc4ab392ba 0x2ade07b8768956b))) (q (q (w 0x130426481190a1d 0x1b3636683c69573 0x195a507c1eb141d 0xa4c2e64abb8a46) (w 0x2af646e862e8b9b 0x138c262810d0ed1 0x261c2a54abf8996 0x662561c4451583)) (q (w 0x1b7636e871d0d06 0xf1a562c089088e 0x153239bc4790e6e 0x5e429049899312) (w 0x2b261cb87f2958f 0x195a565c1050639 0x2a242a44acd8a62 0x20045518804959f))))) (q (q (q (q (w 0x18d446b83a695a3 0x22ec4cd870495a7 0x195a382c80515a2 0xca44e0499b8a76) (w 0x156c252855c95a3 0x36c06b81a695ab 0x2b6649d865695af 0x6aa56dc3df1175)) (q (w 0x251a56ec1a700ce 0x2240cc4adf868a 0x2b8e1ed844695c3 0xc22572c3390755) (w 0x85c2b240d381a6 0xbee10a82fa8613 0x159a2b2c5770c51 0xef41f84567842e))) (q (q (w 0xbe610a82f887e3 0xa32144c2130511 0x84c145428d8426 0x12361e0848c8517) (w 0xbda1f7c3bd07dd 0x84c14742f7842a 0x17562ba85d4851f 0x23ba211c3bf0845)) (q (w 0x15cc2db4629877e 0x16e62b985b88b6f 0x243a2ddc5730b75 0xe844f248ef842a) (w 0x27962bb89f4921f 0x280a4efc3c113bd 0xef41f649f5842e 0x280e2bb8a4c87db)))) (q (q (q (w 0x18622d1c56b0b45 0xed41f146198ade 0x107e1db841e87c7 0xb9a2d2c56b0b49) (w 0x82411f42e7841a 0x11e61dc8478847f 0x902121c2090485 0x83c2b142418412)) (q (w 0x13a608684e8841f 0x29fa2b1c5750be1 0x1ecc4c645f1822a 0x26d610a89b4931b) (w 0x293a509c3bf1425 0x82c13d4a4d8a7a 0x293e26a8a8084f7 0xa330c6610005))) (q (q (w 0x197400146638cc6 0xe32f80028cbb 0x87232fc6890439 0x1a3410e46898d16) (w 0x876347821c8d17 0xf1a181c6a90605 0x1b2c1e3468d8d8e 0x19f639d867c878f)) (q (w 0xc0a33bc72f0ced 0x1c7433943038e5e 0x19e637e86788ce7 0x1b5233dc6c30cf5) (w 0x1ce432e468f8e72 0x1a2639c86888cbb 0xa346c7390d19 0x1c5c34540038e2e)))))) (q (q (q (q (q (w 0xf1e38b83c68d17 0x1982337c6f30cdd 0x1bcc36646618de6 0x19c635a86708d53) (w 0x1a5a33ac6b50ce9 0x1ad435346978d6a 0x198e35a86628d4f 0x5a108c211002d)) (q (w 0x85c00b42238446 0x84e1098016842f 0x5a10ac215002d 0x1e9c00b42218442) (w 0x1b0e3ee80168d6b 0x5a363c7e9002d 0x1e1c00b46cb8fca 0x1b563f680168d9b))) (q (q (w 0x5a379c7e1002d 0x2411840178e8a 0x3e00782308013 0x8c2009c0130461) (w 0xeec10742318faa 0xf0c184420f8ad2 0x159e2b885668ad3 0x280a37ec57113e9)) (q (w 0xf0c10b47178942 0x8c642e8230842f 0x1ad22b1c4390ac5 0x218436146b58f66) (w 0x1b1e43686c68d87 0x1b32365c8690d95 0x21c436a46cd8f26 0x1bce43286f28dab)))) (q (q (q (w 0x296200bc751002d 0x133c354471d8382 0x14a452444cf89ae 0x1fdc3ff83d90902) (w 0xa6014825489af 0x1cbe00780090429 0x24e239cc4630bb9 0x4b22cdc59b0b3a)) (q (w 0x3644ff459d805a 0xa54145473b800e 0x3743c3c37f0e8b 0x1ce42ab47a7801a) (w 0xea433485e48fab 0x1a9633086a48fbb 0x7943f98adf0ed1 0xde40c2817b03d6))) (q (q (w 0x184430780db1012 0x132c30d81af0c0e 0x1084217855b0aae 0xc2451f86070a2e) (w 0x14723f0c52b0fee 0x19ac25a47e58842 0x142c0f287a9020a 0x156c2ab8aad0996)) (q (w 0xb9417887ef0e72 0x11d426b852b07aa 0x1fa640484850ff2 0x1fb631989550969) (w 0xcac3f78aad020a 0x5040f2813b0f52 0x156c2ab84cb0a16 0x1fa430486110e72))))) (q (q (q (q (w 0x14ac1ea87f70612 0x1f8424287f908ea 0x1fc239cc80909ae 0x200c39c87e98c9a) (w 0x21760f2850a8e73 0x1fca3eac52b0fa9 0x1acc18e8339070e 0x1fbc07c84b50de2)) (q (w 0x182449cc2e505e2 0x1da432687f10c36 0x1ce43ea84cb0a02 0x1f8423a84850ff2) (w 0x135c3fb83091006 0x1824250860e8e73 0x1f8636e84488fab 0x17524fac5d71009))) (q (q (w 0x266e4cd8a03853a 0x63a30ec61d1555 0x1860ae81a900c2 0x63c067831101d5) (w 0x7d42ad40eb834e 0x29fe2a0846514b3 0x18d2540c0690515 0x1f1a46bc3ab11ae)) (q (w 0x2b9e00780130012 0x2ba617284750c15 0x1112575c4570bc9 0x22422b86dd8dba) (w 0x282e1728a0a95db 0xcaa577c1b915d9 0xca2578c2f30236 0x136455245878b0e)))) (q (q (q (w 0x4540ca87690d02 0x2241298a0d01de 0x1ea43e387890366 0x53c0ba817902d6) (w 0x200c1c387e8832b 0x22408289a0954b 0x1e243f789c1036a 0x5d40b581950f52)) (q (w 0x2a9445c87e90fe6 0x1fe43a387391006 0x201423a84850916 0x10bc23185170a3a) (w 0x202426b852b08ca 0x106457789f4832b 0x121451f8517029e 0x1d1c3d487690a16))) (q (q (w 0x1ce452381eb03fa 0x14ac2ab855b07aa 0x2bbe23a84b4954b 0x1114579c5bf0bc9) (w 0x1adc39e808908ae 0x270257ac6bd134e 0x1fc457a83ab0d92 0x175c402890f0c9a)) (q (w 0x4ec0fd87a90e8e 0x200c28581e50282 0x6bc40483d50e72 0x1fcc29585570ab6) (w 0x1b2626b8195154a 0x2b6439cc611128d 0x1da428b83450866 0x1fcc36484ef090a)))))))) (q (q (q (q (q (q (q (w 0x155c0d784cb154a 0x14ac3ff87f70ab6 0x6560ca880909ae 0x145a364c7451429) (w 0x14ac54b8485085e 0x2a9607b8a388e8b 0x2a943d481750fd1 0x1da40d7814f1006)) (q (w 0x155c23a84cb0a02 0x10e428b851d0ab6 0x1d143fc8ab10866 0x65626b852b032a) (w 0x187226bc3eb0991 0x3e43f644f789ee 0xd6c1b08ae68c3b 0x231c1d347458ffe))) (q (q (w 0x178436c84428fd3 0x2bde07784c68fdb 0x178257cc0f90969 0x2bf632b8afb8b96) (w 0x29b230ec33f0c39 0x2bfe26c80f70372 0x168a543ca870de1 0x1cb2344c6890e1a)) (q (w 0x26c0d5470d89b2 0xd406a87c69603 0x145c28d806f098a 0x1ea40448afe9607) (w 0x2c160fe81eb0ed2 0x2472583c6491005 0x3bc0d54b0983ca 0xec414b82de9617)))) (q (q (q (w 0x2c3619983a685bf 0x1894501ca030cad 0x2c460a7851c961f 0x2c1c4034b138832) (w 0x195a58ac195160f 0x106428b4b178c4a 0x19a42f34b1988ea 0x37c39d4b1b8756)) (q (w 0x2c7618985648e77 0x2c7e0d38137031d 0x195a590c0310991 0xe643f94b1d963a) (w 0x2b9e3ff8ae69647 0xf8a592c1cf1441 0x9842d14b278042 0x2cae08984c49653))) (q (q (w 0x2b9a591cb230f11 0x2cb61c983b106be 0x2cbe1d386c10dc1 0x286e58e84a51435) (w 0x18c2598c1d5074d 0x2cce2d085e704ba 0x2c8e0ea81c91645 0x2c9e2228b270885)) (q (w 0xf8425b801d0891 0x18d417f8618966b 0x188423e8606966f 0x2cde59b862e9673) (w 0x110a59dc6230c11 0x198a213c42b084e 0x111c2218059003a 0x1d1c16d8b2c803b))))) (q (q (q (q (w 0x6bc0e781cd0fe6 0x1b9a596cb230ed2 0x12dc0648479003a 0x2ca431940c98966) (w 0xb545734b298c5e 0x1d1c1cb83b10726 0x6bc0e781cd0fe6 0xfac08b84c8967b)) (q (w 0x2d0616d83b0967f 0x111c2218059083d 0x2d0e21a80ba80b3 0x173226bc12709ad) (w 0x16642f085e7085a 0x2c0e2428b028b9b 0xcc25a2c9250a91 0x5d40d34b4784a6))) (q (q (w 0x238c07781af0f52 0x1bbc49184b50a9a 0x16400e86d69693 0x2d2e069814880b3) (w 0x12d25a6c4190889 0xccc5684b4f8bf2 0x2b9c3f9824d128e 0x188c1c683871482)) (q (w 0x1ea40db86570c22 0x5dc21987c70f12 0x29240bc816b02ea 0x1fc43fb851b0a2e) (w 0x65a568c8030c9a 0x20225a8c0ef0d0e 0x2b4658389a915a2 0x10cc32b86030f0d)))) (q (q (q (w 0x2d1a5a9c4230a2a 0x3bc08287ef05e2 0x1e243d481b71472 0x14740a7816b02ea) (w 0x19343f887c716a6 0x2d1e24584751006 0x7842eb82e51469 0x3bc09681af03c6)) (q (w 0x28d60d681a906fe 0x1fcc4e081c3150d 0x1ea408284b5070e 0x1ac50a87ef146a) (w 0x140bc851d00e2 0x26a43fc8809168e 0x11d4401864d0fe2 0x2b465838ad10916))) (q (q (w 0x114c19988f30a8d 0x163c40286110652 0xbc452285d70c16 0x6dc51d8a9c91e7) (w 0x2d1e0a781750f52 0xcdc12082e70641 0x124c59486331666 0x1c44351869508f2)) (q (w 0x198c00186610dce 0x2cd425b81510882 0x23540cb819b096a 0x1acc39e86e9134e) (w 0x1bd437c86f70d0e 0x6dc08285490dfe 0x1540358a350f52 0x108c0388005001a)))))) (q (q (q (q (q (w 0x1fbc5a385210832 0x20243e287f511e6 0x15e42fa89a90ff2 0x148c32687f1160e) (w 0x1ffc4ae83f30a6a 0x2b4429c87890fee 0x1c421140039006 0x1b9e329860a8d47)) (q (w 0xca45a48333155d 0x20142c781cf08a6 0xe1c2eb86090fe6 0x14e43c482f10ca6) (w 0x2a9e5538548946b 0x1fcc4e0890f0755 0x69c0d781e303c2 0x3e408287690f52))) (q (q (w 0x1b0437484b501de 0x114c2a386ff0dea 0x28d42eb87ef100a 0x148c00184750a26) (w 0x200c32687f115a2 0x2c1c4d487f91012 0x243e32688028007 0xc245224a358fe2)) (q (w 0x29c43f74aaf8fee 0x1e243d481b7155e 0x146c0a7816b02ea 0xc51a880107be) (w 0x28d63fc89a9160e 0x324259849311c9 0x1bdc39e86e911aa 0xf7c22985470dea)))) (q (q (q (w 0xc2432986068927 0xc51a87f714e3 0x2cb41d34a35960e 0xe1c3c487f31382) (w 0x1c450a838d071e 0x106456d880516a6 0x24a437886c10a3a 0x23c36249c18dda)) (q (w 0x664213852508a2 0x6dc07e85490a9a 0x1e243d4801914f2 0x5e40b581750f8e) (w 0x19343f889c1029e 0x1f143fa87fd1006 0x24a437886870916 0x12cc37586f70dda))) (q (q (w 0x202440083df08ea 0xc4d48a35160e 0xe343f844278ff2 0x14e43c4890f165a) (w 0x148c2498549100a 0x12cc37586f7084e 0x20041ef8a3508ea 0x1fd458385f50006)) (q (w 0x26a43fc88090f8a 0x109e1f584c68007 0xdfc249c30705f1 0x26a61f384c68d8b) (w 0xfac18483790c1d 0xf5428781170992 0x5dc3e38a49079e 0x145c037890f0fe2))))) (q (q (q (q (w 0x2c1c2428b030a36 0x270600185450fee 0x1c9c45a83c5166d 0x97417f86650e2a) (w 0x179c47286350526 0x1be437b89a711aa 0xa4e2cc8547151e 0xc7217fc935032d)) (q (w 0xb9417887ef067e 0x183c2eb83088e2b 0x152437f86b30e2a 0x13cc07787691646) (w 0x148c3fb84c10992 0x12141f28a70916b 0x130426588b4926b 0x1ffc3fb895d126a))) (q (q (w 0x1fba45ac4851012 0x23942a7880111e6 0x235438a860b0c22 0x1bfc37b81c90d66) (w 0x13cc07785470ed2 0x148c26084c90996 0x16f4382454f88a6 0x1ff41498a8f0b7e)) (q (w 0x20042cc84530f8a 0x16f44014293900a 0x27ac20c87050fda 0xa4c55f87c702f2) (w 0xf9c1f288010b32 0x14e43c4854f07b6 0x22d4402845312ba 0x1fc458385f5090a)))) (q (q (q (w 0x1fdc4e08523121e 0xe00188090ffe 0xa4e31182ed0c11 0x153e28e80dd0919) (w 0x156a382c0db0655 0x11d42594715940e 0x1e9e06f87a68f8b 0x26640a647c7891a)) (q (w 0x13942ac47fd8296 0x11a458a48b58e2a 0x286458a44698aae 0x23ce00187fb0a5a) (w 0x374487c4230a39 0x24d6524848d001a 0x132c27f8ab70969 0x270617883289333))) (q (q (w 0x52c0a680cf01d9 0x24e623a8938819f 0x1a8e28e86a306fd 0x53c3514a3582ea) (w 0x24e451a87a9154a 0x19343f88a4908ea 0x13fc3fc87691006 0x1fdc23484cb09d6)) (q (w 0x1fec5838195079e 0x11a647981af0006 0x28d43b484d91271 0x6541e78a4903ca) (w 0x2bd41d446a38fee 0x1fcc45c86a30f52 0x193423a87f1160a 0x11ac3a388031492))))))) (q (q (q (q (q (q (w 0xf3c40487f70aae 0xc3fd8b07032a 0x11a440288f3035e 0x1a8c58187f88d47) (w 0x23c42f246a3960e 0x1af446a89a70c66 0x115c1a283ab0d76 0x7ac3a387f31172)) (q (w 0x1fca3a3c1af03d2 0x28541c38aad150e 0x53c28e842300e2 0x292423a8999154a) (w 0x132c0d783cf0fee 0x13fc3b484eb0ff2 0x200c32687f1032a 0x13fc3b487470f52))) (q (q (w 0x11a440286a30996 0x1fec58381951012 0x1fec29688f30006 0x14cc1ec40038006) (w 0x173c32b44698a6e 0xcbc18282fa8a67 0x48412985378662 0x131c0418ae28d47)) (q (w 0x139c1ec4747835a 0x49c21344e789e2 0x140c27d83d891e3 0x24e61b183b091e7) (w 0x230625284371181 0x2b9a2a7c54f0a2d 0x59428d4999861a 0x165c31b8afc82cb)))) (q (q (q (w 0x189c1a58640946b 0x29e603f80bc94e3 0x47c556c2ef0661 0x2ade2d58a94955f) (w 0x2afe2178431152d 0xd943b480f90fdd 0xe745734ad186aa 0x101c2604af58736)) (q (w 0x2c16245860e95fb 0x1e241cb81cf0fe5 0x2c561868af515ce 0x2c8e21e84330a2d) (w 0x2a3a594c5351561 0x201455884530b96 0x165c20885a712ba 0x2a3e26587ff0fee))) (q (q (w 0x2cb62428b2309cd 0x1c7c59e89230a99 0x2bd42298a350f12 0x18f42d385ab100a) (w 0x10dc1ec471f8996 0x1e262918b10886f 0x2c0c2428afd12b9 0x2ca251ac7ff0fee)) (q (w 0x2b9a57ac4e7165a 0x1fbc18e8ad1071a 0xccc172830505e2 0xe242e98ae6860b) (w 0x1fdc4ae83d91562 0x163c5064afd8ffe 0x140c3b480f90fde 0x12d40778ad115fa))))) (q (q (q (q (w 0x18243058475093a 0x1bd435986e9060a 0x1fe430d84cb0dfe 0x2bf63fb87ff15ea) (w 0x2bf42a3845313e9 0x2a3c320864d0fe2 0x2c1c30d84cb0ff6 0x12d24fac8030006)) (q (w 0x1aac374831d15d2 0x1fbc0ea83a70d6e 0xd9456883550ed2 0xc343a28ae70fe6) (w 0xa7438f86410666 0x1fec4fa85231562 0x2bd43fc861b0996 0x1fdc3ff8003160e))) (q (q (w 0x173c45d88048e3f 0x25741ec85c51562 0x19042cb84110afa 0x1c1c32687f1060a) (w 0x1bc437686b31252 0x182423a849d0966 0x200418483df0c0e 0x200c57a87f90e3e)) (q (w 0x1ffc3fb84cb0c36 0xc163fd8003160e 0xc341d38ac915cd 0x151c37f86c1162a) (w 0x249c1d3471f8666 0xd8c3f98333162a 0x1fe438f84d50ed2 0x28bc3fd8453146a)))) (q (q (q (w 0xc1430d863f0c86 0x2ac238fc003160e 0x12044ae83d90b9e 0x16bc18486070e8b) (w 0x1fdc38f88050b4e 0xc1430d863f0ffe 0x2662184c003160e 0xc242918ab1053a)) (q (w 0xc1430d8a2f0c86 0x4a2182c003160e 0x14b42ab4309800a 0x13f430d863f081a) (w 0xc140018b07032a 0x65613785b88007 0xb8a182c4330cad 0x2be2171c3d10c4a))) (q (q (w 0x2c3c1ec471f89aa 0x257458b83d88fe3 0x1ffe37d85e48ff7 0x1522400c6e90965) (w 0xb0c332480391ba 0x53c0cc42c38582 0x2376082819a900b 0x2bba493c44b0a8d)) (q (w 0x47c262499981de 0x122426249f58912 0x2a3e17a837e946b 0x1834564c3790a35) (w 0x1532568c6210902 0x15322f0c5e10df6 0x2cc0294ae789a6 0x2bbe241851a95d3)))))) (q (q (q (q (q (w 0x15320b2c48b02c9 0x173c58e4abd957a 0xd943224af987aa 0x179a581c5ab15fb) (w 0x118451186fb8df6 0x2c3e08d81a6960f 0x190a58ac0f9063d 0x230431f4b178c4e)) (q (w 0x13f449d4b298cae 0x288a596c55d0ab6 0x15323ffc4610ffe 0x4440d546fb8df6) (w 0x2cd64d38a609667 0x6ac13680b305bd 0x36410840b38296 0x48c0d64b378066))) (q (q (w 0x17dc2de820e967b 0x17de0ad87ca8b7b 0x2925a3c3451045 0x1cf42234b49853e) (w 0x17de0ae85f696a7 0x2d562718345159d 0x198a5abc6990549 0xe9a5acc15702b2)) (q (w 0x14f41ec4b5b8682 0xae410e4b5d8a82 0x5d429042b9856e 0x2d86183837e96bf) (w 0x2064009800f0f95 0x12743034b638012 0x25844714b65894e 0x27be25289ee92c3)))) (q (q (q (w 0x2d9e28e80dd0a2d 0x6a24cbc0f7132d 0x2dae0af8b6983be 0x2db651f84230a41) (w 0x261c2224b6f81b2 0x14241e8850c96e3 0x143640c8b628a13 0xb545b1c35f0761)) (q (w 0xaf42cc88d696e7 0x18d4475858091af 0x1f2c4818b0491d7 0x187c3044b759022) (w 0x79c1d8461f85da 0x63c14d807c96ef 0xd641af850c80fb 0xbf4392861896f3))) (q (q (w 0x2dee0e687848e4b 0xbe25bec95d0a35 0x129428d4b7f8616 0x1c428e4b8187b2) (w 0x2e16192837e9707 0x10da5c3c0d70429 0x10de290851d093e 0x183c303830b05ed)) (q (w 0x2e2e08e89849713 0x13145c6c40507dd 0x2e462438b8f8992 0x183a5c9c4850c1d) (w 0xc2e24286070616 0x121418582f70c1d 0x2e5e14386c4972b 0xea25c0ca3f1701))))) (q (q (q (q (w 0x5cc32d4b998396 0x2e6e08e81a68cb7 0x2e763ba811d0ecd 0xcaa5cfc3e507b1) (w 0x954113826505f6 0x8dc4db4ba18a6e 0xafc3a5423b8476 0x2e8e4d1889c936f)) (q (w 0xa8a572c2bd15c9 0x101c26346998d32 0xebc1b34ba58822 0x2e9e3218a2f061a) (w 0x132426280311719 0x2e840178536971b 0x2c7431b86569753 0xf644ae851d0866))) (q (q (w 0x25f42b38595174a 0x109e2138031005e 0x2eae0b780d90359 0x2eb60b085390a39) (w 0x2ebe090811b123d 0x2b1c246849f0a39 0x14006812c9763 0xca40908b869767)) (q (w 0x8e44414bb5865e 0xf642408b7c976f 0x2b1622b8ac49773 0x1d0a5ddc74b0f5a) (w 0x111a5dec08b012a 0x115c2f34bbf87be 0x178622985e09783 0x1d525dbcbb71029)))) (q (q (q (w 0x2dc42a64bc388ae 0xf7c4cb4b7188a6 0x2f1e08284b4978b 0x210c3d781c10e99) (w 0x2f2e07a89a09793 0x181a5e6c1051495 0x2cbc56d4bcf890a 0x1ed43df87bb0f5e)) (q (w 0x2f462298444965f 0x1b1a5e9c0950f5d 0x2f5644c800f0012 0x2f5e16582c70011) (w 0xb1e16582c70e5d 0x20c400780090f9d 0x2f6e0ba837e97b3 0x25a25eec0a30355))) (q (q (w 0x4c5ec4bdf82de 0x2f861ef87ba97b3 0x1ee4004800f0d69 0x1f4a5f1c7b90026) (w 0x211c004800f0026 0x93c08a833097cb 0x2fa605187d297cf 0x2fae084816d0359)) (q (w 0x2fb605080a30445 0x6aa5f4c0a117d1 0x18ca5f7cb2b0282 0x5c43e948039006) (w 0xf7c4204bf182da 0x7845804bf39092 0x261e4c3854c97eb 0xcc25fbc29d0cad))))))))) (q (q (q (q (q (q (q (q (w 0x2940d64bf981b6 0x20061ef880097f7 0x2ff613582650565 0x20b40b8816d0fb5) (w 0x2fbe0888bee97ff 0x2f9c05182fb090a 0x15325f3c349000e 0x1bf43044c0188a6)) (q (w 0x74c22b88de9807 0x301e2ed8b8e980b 0x2e6a604c73d0889 0x5b45cd4c0b82b6) (w 0x27c05080169737 0xb243974c0d8146 0x6b2607c8910eb6 0x304e0918c118146))) (q (q (w 0x84c60ac48716d9 0xa1c0ba88ed1826 0x30661278330982f 0x306e1ad83610011) (w 0x27da60ec4550a99 0x26c4bc4c1f8866 0x2fea610c125012e 0x175c2b44c23970e)) (q (w 0x309e17c837e984b 0x1140a589b90285 0x9b40a149b9821e 0x344e98b6c9853) (w 0x30ae1b083b093a7 0x30b626280350251 0x91c617c09d0565 0x11ac1ec4c31859a)))) (q (q (q (w 0x104455a4c3388ca 0xf255ac6410c86 0x87200dc3ff0036 0x2bc148801b0cde) (w 0x1ecc49d403d815a 0x16642f1421d8f72 0x2f8a1ffc2bd0523 0xea2337c2d305b2)) (q (w 0x25cc2a64c358d82 0x1eb432687bc986f 0x30ee037817a9873 0x17ca61ec6490f81) (w 0x2874322864f04d6 0x1ecc49d898d09fa 0x26362d885df0f72 0x1ef461ec61b1879))) (q (q (w 0x2c52620ca2f187f 0x1bfc3da82390d66 0x152427387a90f76 0x7542e785d90bae) (w 0x1ebc3b287ab0be6 0xd841b2835504d6 0x1edc29185b10666 0x1ee446084cb131a)) (q (w 0x30f432047a98f66 0x16c462087bd0f52 0x263632487bc8f53 0x292258aca070aad) (w 0x1ba438f8c3d88ea 0x1ed40ea83a70d6e 0x139c3d787650f56 0xccc1b0836506aa))))) (q (q (q (q (w 0x1ecc32b86410b9e 0x1f02621c5b10f72 0x30fc621498d931a 0x80459647a98f52) (w 0x17cc1c3866f071e 0x27e428084630b9e 0x1ee43d987a90f6e 0xe245f18c410b62)) (q (w 0x8e415d89328cdf 0x19bc61c47a987be 0x24ce1b086408cdf 0x146a61fc46d07b1) (w 0x10442dd4c4182d6 0x9ce31e82731887 0xca230ec4d90c39 0x13643b6463d86a2))) (q (q (w 0x13643b54c459076 0x10342dd4c479046 0x31261a886448b77 0x312e26984d90eed) (w 0x312c3c184d51115 0x21cc2718774989b 0x31462718764989f 0xb2c629c34d0761)) (q (w 0x46c5fc8b0e98ab 0x315e06f82fa97f3 0x11ca62cc3df0b01 0x84262dc3d107aa) (w 0x21fa62ec16f02e6 0x247a62fcc4d189e 0x108428c4c6192f2 0x101c5424c638a56)))) (q (q (q (w 0x13543be4c658982 0x13544444c67910a 0x35c17d4c698f02 0x2142635c32f0652) (w 0x103c0294c6d89a6 0xf3c52a892e98df 0x5c40b68c6098e3 0x1bca639c125120e)) (q (w 0x224460d800f0026 0x18fa60dc36106b6 0x15dc1eb85730a0e 0x148c28d4c7587a6) (w 0x1d0c0eb87b698ef 0x114c40f48ff91fe 0xb4416a850c98f3 0x31f6297891498f7))) (q (q (w 0x66a63fc9f70ab9 0x2540cc4c81812a 0x27be27589ee9907 0x3216084810f0f95) (w 0x321e1e783d50a0d 0x1bf22b3c3c30acd 0xa642b146fd8786 0x158e1e08b368533)) (q (w 0x2de259bc125175d 0x23fc5e44b79869e 0x2ebe0fc8b7291ff 0x6a5e4cc4b189d) (w 0x444642401b84b6 0x2b363108acc84b7 0x1c92397c0130e5d 0x43c5fa47258bf6)))))) (q (q (q (q (q (w 0x30660938c1897eb 0x292247cc00b11f1 0xf5c1714c4b928a 0x1a8e00386a285c7) (w 0x10da3a2c3c10e89 0x268c55a443791da 0x26e611389b8956b 0x2b424e9c16f13a5)) (q (w 0x82411d4ad18a62 0x8ee2b5859a8413 0x24d22cdc865181d 0x23b45c04935928a) (w 0x109e01684269703 0x29e05380050151 0x2e5a054c2310e5d 0x1c4dc472f801a))) (q (q (w 0x2d560ea8b549373 0xf7c22a808b088d 0x2f664188bd8972f 0x5ea590c02d1641) (w 0xa32607c005000e 0xb41974c4f80e2 0x32260ad8b0e990b 0x322e19782511569)) (q (w 0x2c3a646c1c90f1d 0x267a382c11b0e0a 0x1f92647c70307be 0x32460088bb912ba) (w 0x1822649c111034d 0x98c6354c958b1e 0x2ed41278210992f 0x241604f89049933)))) (q (q (q (w 0x326e44f85991155 0x2400780130da9 0x18142904c9d913a 0x10fc0404c9f8ace) (w 0x25f2039c0730a32 0x206005891f166e 0x27da21fc1190655 0x165c2ca4ca18a82)) (q (w 0x3c00982169947 0x2a2652c5710012 0x4c1084ca785d2 0x32ae22b875e9953) (w 0xd2656c5990c61 0x5443314caf890a 0x5ac28e4cb182a6 0x32d637784b89967))) (q (q (w 0xbc44e080330655 0x924653832a996f 0x10144f94cb98066 0x32ee26284c912fa) (w 0x321265ec9231801 0x323c3954c85805e 0x31de23a8c76991f 0xcac197824b194d)) (q (w 0x33062258446997f 0x1ff2064c3df0191 0x7f41d8855904da 0x24cc1ad8ca49987) (w 0xd5465249338c82 0xc4c5124cc58696 0x1b403889ea8627 0x12bc0918b9c80db))))) (q (q (q (q (w 0x46c0908766973b 0x332649f83a4998f 0x1de400780130ecd 0x1bca665c7790012) (w 0x2244009800f0012 0x4c0048212999b 0x2f643268ccc999f 0x19242a4888899a3)) (q (w 0x33563258bd899a7 0x2a44c08bd5070e 0x18ac5d18013194a 0x190266bc393072e) (w 0x192441c4cd98c36 0x192c41a48398c9a 0xe1c41cc8391152 0x335c2d88cd919b7))) (q (q (w 0x18fc2a8865699af 0x15dc3128a0699bb 0x2b6266ec5f319ba 0x33742b986390b5e) (w 0xd6c1cb83ad0462 0x2c521d6ccd706c2 0x27e431f86250c9e 0x174411885750b9e)) (q (w 0x335c1ad8361075a 0x24ec1d7855e8c73 0x27e431c85af0bde 0x15d42e885cf0462) (w 0x335c1b0835b075a 0x2f543248c1a875b 0xd441c388ef1302 0x335c1ad8361194a)))) (q (q (q (w 0x19245e788988bdf 0xf5c2838ca5199a 0xeb41e985730c7e 0x17bc009857706c6) (w 0xd6e66b835b06c2 0x1dd21d6c5d90005 0xd6a2f7c10501ea 0x243ed435b872e)) (q (w 0x1cfa31cc00f0026 0x20aa60dc1cd0392 0x33763b687ad01ee 0x17bc3b580f71025) (w 0x6e40de87548bdf 0x3386007801699bf 0x1b0a31cc8810c71 0x223400780130012))) (q (q (w 0x22360098bd48d87 0x24c615289310889 0x2f5641182391149 0x121451f8cbb0a35) (w 0x101c20888b299c7 0x100c20588b2880f 0x339e04a844899cb 0x41418f4ce987be)) (q (w 0x33b6082868499d7 0x24242bf86111415 0x235433389ed0c62 0x33be01681a69417) (w 0xe9a678c2bd0751 0x2682679c3390376 0x1c9a67ac2bb010e 0x2d402946a78d4e))))))) (q (q (q (q (q (q (w 0x15cc31f4053881e 0x22e442640b58aee 0x215452a472793ce 0x13bc43a87950a82) (w 0x279e178860a8a83 0x275619c89d515c9 0xa2a572c0d70989 0x8ac4fd4cf78dfa)) (q (w 0x33e60f581a893f7 0x152a598c3451661 0x137c53945cd8b9a 0xa9400f824294e7) (w 0x58c48f42a38546 0x2cd659a86bc99f7 0x276267ec0ef1419 0x27c0d44cff8916))) (q (q (w 0x340e0ae8a089a03 0x190a682c5a70c81 0x5543ca4d078a02 0x156429e8c329a13) (w 0x29fc52a853d8aba 0x2f061628bc09a17 0x1962686c2330565 0x193443c4d0f8202)) (q (w 0x136c3674d119056 0x26042d385689a27 0x19fc0cc45a799b2 0x345e21c8a549a2b) (w 0x34661b285b10c8d 0x275a68dc5ab0ad1 0x14d44794d1d8672 0x157a68fc61b0c86)))) (q (q (q (w 0x157e28086251866 0x15642ad84f91865 0x2d8e0f18b629a43 0x2bea691c45311bd) (w 0x18442ab86570896 0xe5c3ec4afb8996 0x343e07d8d0e9a4b 0x1862692c3931a49)) (q (w 0x16ac4994d278e46 0x24404686609267 0x34ae06f82f69a53 0x7a4696c46f0ab5) (w 0x29662378a589a5f 0x155a698c5ef0f69 0x345c50d4d338996 0x345e296855b0ab2))) (q (q (w 0xbda69ac93b0ab1 0x165269bc6070916 0x119c61f4d398ace 0x33642088194987f) (w 0x1044321419592da 0x34ee53886270b72 0x52269ec2eb1675 0x125c30c4d3f81de)) (q (w 0x299224bc6310c6a 0x140c3224d418a46 0xae26a1c3570b52 0xbcc5824d299a52) (w 0x35164ef8656960b 0x1d4a6a3c24518d5 0x3bc1974d4983d2 0x34860fd8d209a97))))) (q (q (q (q (w 0x353615d808b0549 0x1e2a6a7c33b074d 0x1a941734d518676 0x354e04488dc8d4b) (w 0x237247ac45511e9 0xaec4e64d558fd2 0x23a6474854c939b 0x1ca60cd87290551)) (q (w 0x22aa6abc47513cd 0x21c4c94d598c92 0xed41dc84b89ab7 0x83406586a49abb) (w 0x357e044875a8d4b 0x106437487c50a3d 0x1f162a68a670dea 0x29ae0828a6b1539))) (q (q (w 0xae26b0c0871235 0x12c05e4d63866a 0x27261ef89c89acb 0x2a726b3c0490291) (w 0xcd432f4d698fd2 0x13442288a529ad7 0xaec6b043dd87ba 0x3586269854888a3)) (q (w 0x35b622a84530eb9 0x152423084d3115d 0x3e44eb4d6f8a96 0x10442834d718672) (w 0x35ce3218641094a 0x229a6bac0950f55 0x2d1c3b54d7796e2 0x27a43b74b47937e)))) (q (q (q (w 0x3e43b249e9937e 0x32026bcc4af0bde 0x3c6674d7b81ee 0xd743214ccf8462) (w 0x244658435d8c4e 0x1241b281488123 0xe341c486388c4f 0xb4c16c80a89afb)) (q (w 0x35fe15d8c3485a7 0x22626c0c2fd0d49 0x254446e4d83895a 0x114c61b4d85978e) (w 0xaf459a83a8986f 0x361e32488ac966b 0x22644464d89914e 0x212a6c5c649111b))) (q (q (w 0x22126c6c84f0c92 0x30da6c7c8890c92 0x22c3af4c37857a 0xaec04589bc9b23) (w 0x1d8419d87489b27 0xea41d382bb1b2b 0x41415e891a9b2f 0x148c5a24d99812a)) (q (w 0x2546aa4b45874e 0x298615e8a609aab 0x366e36386490de5 0xca26cec2f11b11) (w 0xbc46c64d9f8422 0x368e229884c9b43 0x22426d2c08b0e99 0x35644584da78c92)))))) (q (q (q (q (q (w 0x228c324889e9ab3 0x1c4a6d5c3df1b53 0x1f62492ca65124a 0x11346894dad871a) (w 0x149c29286ce9a27 0x152c68985489b5f 0x36c6291854a9a27 0x36ce43e864910f1)) (q (w 0x20726dac6631b5d 0xcec5674db78c9a 0x19344254db989a6 0x19344424dbb904a) (w 0x31aa6dfc82d1b7b 0xdd468a4dc18496 0x34561d489bd0d6e 0x34526e1c64d0eb5))) (q (q (w 0x19343ce4d15812a 0x371e32688aa9b8b 0x37262b7856b0c5d 0xeac1198333065d) (w 0x59c67d4dcb854e 0x37361c4800e99f7 0x3386004801319c1 0x373e3af86490eb5)) (q (w 0xcba6cfc2151b3d 0x19343794dd184ce 0x4400a87cf8f9e 0xfd41f14dd38016) (w 0x358e6b183a687c7 0x37561da83b70fc1 0x11126ebc0770175 0x75c3a04dd98b92)))) (q (q (q (w 0x42c35a4ddb839e 0x15a412982169bbb 0x1cf437480c89bbf 0x316611c8c589bc3) (w 0x378e19d84d30c69 0x1e8a6f2c8c1031d 0xcec64e4d519aa2 0x4c3664de78a1a)) (q (w 0x2b3a6f4c00f0012 0x16ac3204deb839e 0xe6c5ec4ded86ca 0x5740d14def873a) (w 0x2400986ca8347 0x99c0144df1801e 0x37ce2d88cd88053 0x1ac26e8cdd10295))) (q (q (w 0x18043204cb5996a 0x37de0db878e9beb 0x6626fcc1670fa5 0x1e7404a81b702aa) (w 0x33426fdc8350f7a 0x2e5c3ad4dfd872e 0x2e5c3a54dff913e 0x37fc3268e019066)) (q (w 0xe5c1c98ca49bff 0xe5c1c98cd09c07 0x371e6e3883a9c0b 0x381e0db81c10e81) (w 0x19b439e8dd90549 0x2cea704c6ff0dea 0x38242a64e0b860e 0x370e6e1874a9c1b))))) (q (q (q (q (w 0x229a6dbcdb71015 0x20b2707c83704fe 0x4441974e118c9a 0x134c0aa871c9c27) (w 0x1ef43ad88790f3a 0x10fa70ac8351156 0x2d0221fc1191696 0x2dec3a14b4183f2)) (q (w 0x2543d64b4b9c0e 0x26de4db883696f7 0x1d0270bc1b30f2d 0x111270cc74b02aa) (w 0x34244154e1b8dc2 0x387609d832e9a13 0x387e3bf81d51099 0x38860e181bd0edd))) (q (q (w 0x388e0e181d50ec9 0x38960de81b70ec5 0x38943b281c90f09 0x37c644a8df09c4b) (w 0x35ec713c45314ad 0x38ae32688369c53 0x37f2716c3df1141 0x19344534e2f870e)) (q (w 0x38a67148e31906e 0x38be1a3834d1c5d 0x2c1a719c3871871 0xd2c58b4e358b32) (w 0x33863ab8ce0962f 0x306c3b181d30e81 0x600084789837 0x15242a58453119d)))) (q (q (q (w 0x74c3b248cf8a8a 0x6f439f4e378382 0x24b271bce370e86 0x964121492d869a) (w 0x38e65d180a884b3 0x23a271dc3911119 0x260271ecbbd1ada 0xe4c7018e3f8152)) (q (w 0x141a720c61b17ee 0x33644b68b650b6a 0x3406a86c89c87 0xbc465b832b0256) (w 0x141c7018b648d93 0x380e66c896d0822 0x13540de85d71c51 0x39160168a0c9c53))) (q (q (w 0x227a5e2c0951789 0xf7c723c8330c9a 0x175c04a89971c93 0x392c71485dc9c97) (w 0xe1c26a81bd053e 0x132401b8b8e9c53 0x239c4674037865e 0x145c0a78523032e)) (q (w 0x392e2c7860e91cf 0x16146fa4e4d8c7a 0x31242c488b29beb 0x164e2c984c88b13) (w 0x12f42ca4c49865e 0x2f3c2c48637064a 0x16262428e4d1bea 0x148231bce4b0651)))))))) (q (q (q (q (q (q (q (w 0x53c17f48e791ce 0x16462c884c885ff 0x15a26fac3d50a1d 0x49c10b4e4b8b1e) (w 0x108451e4e4d823e 0x11543af4a3d947e 0x394604a8b709c9f 0x14de29b825318c1)) (q (w 0x14726e0c2271b81 0x114c4744e538866 0x395643d88e9812a 0x1772139c2730b29) (w 0x11546044e57853e 0x2d3428e4c098dea 0x85451e8c4a969b 0x49c08f84851726))) (q (q (w 0x152429189451a22 0x3bc640867f0dea 0x396e24280369cb3 0x38141a68e591a22) (w 0x39661c38c250bae 0x3c11880091951 0x38a472c8838801f 0x371a654c387037a)) (q (w 0x138c1c38e5986b6 0x16241974ca99952 0x33642d5858b1c06 0x146c0378b868b13) (w 0x2514242863711ce 0x1524291812701de 0x3954640867f0dea 0x18de2a2858901de)))) (q (q (q (w 0x3494624c4851891 0x18de31b832f0496 0x2ee44f28ce50179 0xb4403c806f00d6) (w 0x239c51e84c10c16 0x15c42c68e4d194a 0x3bc5c984850786 0x3bc1918e551c7a)) (q (w 0x18dc1a68351068e 0xaa412c82a480f3 0x1bfc330866d0d2a 0x114c728854d083a) (w 0x3c4079827f012a 0x21ec72a882b10f2 0x9660de87d710a6 0x10142c68b390a1d))) (q (q (w 0x1214168c4c50992 0xd4403c8259147b 0x151418a85790c6e 0x32a471481bd0262) (w 0x1e46548e5680f3 0x1324202850e80f3 0x186c55a4259898a 0x15142c48dc68c6f)) (q (w 0x2ad41a88dc6956b 0x1e472b84e30262 0x223203cc8391952 0x192c4584ab599aa) (w 0x30e41c380789953 0x349622987be80f3 0x10fa03cc38700f1 0x1314197847d04ce))))) (q (q (q (q (w 0x2ef41524e298232 0x1db4326877c9c7b 0x24e203cc0791cab 0x25b40ca86371c3a) (w 0x46472d4939869e 0x38a62658e289c3b 0x181c1e0895d1c81 0x24e42d585a90b0a)) (q (w 0x24e61a78cd90c36 0xd3c5d18e591b8e 0x387470a4e5980f2 0x261a70ac62b0c9a) (w 0x38766ff898789a6 0x53c684811919c5 0x20ac714871c9a13 0x2f6422a8e1d1a12))) (q (q (w 0x34f470a88310e96 0xe5c2eb8c251696 0x1e41a783991682 0x46462448319cb2) (w 0x134c7134b41869e 0x193468888a71bf6 0xec40fc874a9893 0x153470482b5057e)) (q (w 0x2dec415845309a6 0x2d046248837106a 0x396403c834f0732 0xafc5834b419062) (w 0xa7c5a085dc960f 0xb546f448319062 0xec450b87990726 0x20c40d781b71c0e)))) (q (q (q (w 0x1e603c834f0732 0x20e2418cca91075 0x335c49c407980f2 0x1e461c4b41869e) (w 0x243648682a480f3 0x1df2624c7991bd1 0x1e2654c7810c92 0x38044154079870e)) (q (w 0x135443d4cd78e7a 0x319c43c4d098efe 0x25c0b981a898cf 0x367c1298bb49bd3) (w 0x37ee0908b00976b 0x380661081250355 0x12140b984ad19c5 0x385603380a49c0f))) (q (q (w 0x389e003825517f1 0x6aa714c16f161d 0x39660928e271752 0x14a72dc08b0ec1) (w 0xa7c3934053804a 0x2e760898b9c8e4f 0x35e2663c111198d 0xe3c6f74d79862a)) (q (w 0x20600880809bdf 0x3812639c4af18e5 0x76c6814e5d870e 0x31c61e48c709a07) (w 0x342a661c35f1985 0x6fc22841ed83da 0x33d60df8cf488a3 0x298a01ec20b0079)))))) (q (q (q (q (q (w 0x54040420b83ba 0x31c61e98c708103 0x11124cdc6211335 0x1ac5d84d0b88aa) (w 0x48408d82129cbf 0x127c1ea890e9cc3 0x1d2a24fcb6d091a 0x38d2731c8370ffe)) (q (w 0x20ec3a58e35857e 0x23d2732c8371066 0x2ca47ac74b19ae 0xec42658c5f0222) (w 0x229c71a889e8167 0x335e3268dc70eb6 0x38d63a5808b1a15 0x19343ad808b1aed))) (q (q (w 0x11d403984191c6a 0x344447684b51b3e 0x153437a873d0dd2 0x3bc0d0819f0242) (w 0x395c125832f1ada 0x6bc14f82250512 0x317c1c381e703ba 0x1e4578854503c6)) (q (w 0x335c732407399b6 0x335e1ed841683bb 0x398a039c0731cb9 0x35de3a58837057e) (w 0x3872039c3af00e5 0x371c688875b08aa 0x6bc2eb88f50c9a 0x78c62f838703ce)))) (q (q (q (w 0x1ce039854500f2 0x162470185691c85 0x78c039835111eb 0x1ce66d80790a8a) (w 0x38d20eec38703b9 0x35de41a8d770b7e 0x9f420f868f0d25 0xa9421483e10486)) (q (w 0x22c2228447054e 0x2c1c15f85a10ffe 0x35dc326875b114e 0x19b439e8dc71a22) (w 0x35b42a686ff0dea 0xe1c18a81dd0af2 0x317c1a780b283bb 0x90e16a8c528167))) (q (q (w 0xb7c60d82631c25 0x306a13ec3990762 0x77413e834f0732 0x1e403985450166) (w 0x24b466840b3853e 0xe1c1c980b3072e 0x90c66840b380e6 0xe4c1c380b3072e)) (q (w 0x16240ca40b380e6 0xd6c4d183b11272 0x336c03980b306a2 0x36c61140738a8a) (w 0x28f472b40b3801a 0x151403c81e3024a 0xda0eec07319b6 0xe4c1d7832b18ae))))) (q (q (q (q (w 0x121412c427d870e 0x15142b4827d1672 0x1cc03c812503c6 0x2ca0eec1dd0bae) (w 0x2041c382fb000e 0x4941a8832b095e 0x18da040c1e70726 0xd6c19780810b12)) (q (w 0xa7c0f181dd06a2 0x1e403981250a8a 0x2ea41a687048103 0x2ce09281ab1cb2) (w 0xd3c12c83d70025 0x1c1406e83970486 0x2cc35185371c2a 0x19c1c984af070e))) (q (q (w 0x2ce09281a70356 0x19c3828c8512f1 0x77609281a70356 0x25e413ec4851641) (w 0x4940d381ab00ce 0x12241688e2685bf 0xd3409280b305be 0x7741a881dd069e)) (q (w 0x151403c80730102 0x192c4164073853e 0x179c36c8bbe80f3 0x2ce1c38dbe8103) (w 0x38cc0eec07303d6 0xbee0398d8e85a3 0x2ca1f0c095132d 0x3864552442980e6)))) (q (q (q (w 0xbcc61d453795fe 0x1626307851b0a2e 0x2a9429b80871c31 0x35419845a189b2) (w 0x15a42c7821701b6 0x145c2c48c0f00de 0x39542d084750a36 0xe1c6888dc70a5a)) (q (w 0x10a40fb81ff03fa 0x7740d782d119b6 0xbec5a088f483bb 0xb460ee83511346) (w 0x2a9217dc3510d91 0x2c8c28e8475029e 0x10cc61c8e551a22 0xf0430344298baa))) (q (q (w 0x195c14e84288b43 0x25b430d84cb0aa6 0xa7c66d82fb06b6 0x7744958351035e) (w 0x1d6a0eec2d103d6 0x9fe13f8e0f057e 0x1f6a168c7051769 0x2b5428542fb9a06)) (q (w 0x284423984298aba 0x1a8e622882a8d1f 0x1d02364c49d0a31 0x29743b247ff8372) (w 0x1efc0d8879e91eb 0x1a3e50c868e9273 0x265e1c183811939 0x1ffe47a81b10ffd))))))) (q (q (q (q (q (q (w 0x28f62ac84f90e29 0x278a03cc0791111 0x1a3a52ec9111c2a 0x325c1d8468f8a5a) (w 0x2ad40ee8393070e 0x2b561c98387072e 0xd341c383971569 0x214a56ac39315aa)) (q (w 0x13643be4b079aba 0x18144e84b2190f2 0xfb429f85951426 0x17c427c8a5509fe) (w 0x90c414868f1986 0xe1c6df8e5704de 0xec41318aa900e6 0x2b540ee8229069a))) (q (q (w 0x2b64301894e8c0b 0x156450c829918b6 0x1934432852d0ab6 0x36fc12182290c0a) (w 0x2b541d882631552 0x1cc0ee834d070e 0x14b42ad42439cba 0x1a3e296894c8c0b)) (q (w 0x2a43ea852d0e29 0x309431c82310d1e 0xe4c1218397125a 0x77656a81dd00e6) (w 0x20b2121c2ef0429 0x1eda414c82b09a6 0x20ae5a587551c2e 0x5362ae8c6f0299)))) (q (q (q (w 0x1e5a49cc9390efd 0xf3455c4aa98362 0xde428e43cd877a 0x2b561ed8af69573) (w 0x370257bc2271a8d 0x121428b4b41869a 0x1e040d887a09697 0x30cc4fb8a049753)) (q (w 0x2bda502c46512fa 0x14b42c44c23869a 0x7143a14c45890a 0x1ffe3ff88f50f0a) (w 0xacc6cf84751389 0x68409084b511da 0x1ba419780ef033e 0x334437a82cb048a))) (q (q (w 0x6bc6b6854d1a22 0x78c62f8dbf03ce 0x2bc41cb838703d6 0x336c2ee85691a7a) (w 0x6a40b98c98833f 0xec416582ad0462 0x2bc42b48d3d033e 0x67e2ee839719b6)) (q (w 0x67c1a3834d1bf9 0x134c31c419f870e 0x221a118c7d9193a 0xab6457887b09a6) (w 0xd1e1ef845314a5 0xd1c442434d905a 0x33421a3c34d0c9a 0xd3c1cb832f048a))))) (q (q (q (q (w 0xd1c07780f71caa 0x6bc6888c391c8e 0xd3671885691a7a 0x221247ac8291075) (w 0x371c688864d09a6 0xaca1a6c34d11ea 0x53c041851d189e 0x28e429b82cb048a)) (q (w 0x16241cb847519a2 0x30e472a852d01ee 0x34f40d78dc71a22 0x15a40ff81fd03ee) (w 0x17740cf8cdb069a 0x19345904537870e 0x14dc351c6a31b8e 0xe1c66d834d03fa))) (q (q (w 0xec20cfc19f0bba 0xe1c668434d8596 0xe4c2ee839718aa 0x79c2c4419f833e) (w 0x15246b6852303e6 0x248c6df81af0a9a 0x1664308862f0e66 0x371c7238485179e)) (q (w 0x336c0cf8569070e 0x33420f9c3871c62 0x14de1c9839718aa 0x7ce2ee838703e6) (w 0x102416382770151 0xfbc1de8397080e 0x12b42628323064a 0x12145c98caf1166)))) (q (q (q (w 0x15a466d89f51a7a 0x7cc26585dd033e 0xe1c6228cda83e7 0x7dc0f5819f0ad2) (w 0x17741c3853703e6 0xc0398dbe833f 0x311441c41f3870e 0x7742b481eb03ee)) (q (w 0xb1e0f983870006 0xe1c163892d1c09 0x67e0cf85d9033e 0x16340378e4d0991) (w 0x14b4622851b0a2e 0x77466d82c7890a 0x7ac0fb83870006 0x2fe2204c1f3033e))) (q (q (w 0x49416f84890b26 0xe1c00181dd058e 0x336c0f9819f0812 0x67e0cf85db0732) (w 0xf320eec4531579 0x25da0f9c3c90782 0xd1446b42c7823e 0x388471187ae85bf)) (q (w 0x95613382548793 0x2c3a133c1d30e99 0x75c60643cd82da 0x7543b3440997d2) (w 0x6a40b88bf10913 0xf341e481af0812 0x2c3a1e6c1af0792 0x47c4ff453783b6)))))) (q (q (q (q (q (w 0x32f435f458985de 0x44420481aa8b27 0x24b64b588d7835e 0x24b24bbc11918c1) (w 0x27c52f492d835e 0x27fe329851c938b 0xdfc2b48071144a 0x2bc61c68dcc957b)) (q (w 0x2af25fcc92d0799 0xd4c6b34abd85e2 0x1e3c0b18df8981b 0x2fc65f887af036e) (w 0x25c622c38f040d 0x26f2627c1ad034e 0x2262629c37f04f2 0x13c21f4c559b4e))) (q (q (w 0x30341024c5786a6 0x1e12606c3531ba2 0x3772630c17102ce 0x57c3664c978222) (w 0x1a641d44cbd82da 0x351e17787868d33 0x35760bc81770d95 0x39526b3cbf314a5)) (q (w 0x148c5534d77868a 0x2a9e290851d08ea 0x20e26c7c545068d 0x99c3b74da7890a) (w 0x6bc6498a0904cf 0x1ad464b81a69b83 0x13146884c978ece 0x1dba6e6c4cb09a6)))) (q (q (q (w 0x6ac3c781110392 0x374603381af02ba 0x2f26eecdf70f5d 0x25e212aca7704aa) (w 0x1d8a53bc16f166e 0x1bd259bc15d0222 0x37de29185491002 0x2ac1668d8b0b35)) (q (w 0xe3419282070566 0x2af41bf838f0712 0x391a2cdc00d050e 0x317c2cd8d11068e) (w 0x241c0d480ef0222 0x15140cf80a1035a 0x36841bf459b8bba 0x46439f4d8b850e))) (q (q (w 0xacc04c8e5f065e 0xea419982b5058a 0xbc40068b31074e 0x2772598c28706fe) (w 0x108423d8da18baa 0x148c6d9851d0a36 0x248c2a68a6509a6 0x9142298b310d7e)) (q (w 0xbc46c58c5515e2 0x67c143837f071a 0x8cc586832e9663 0x16f4148499f933e) (w 0x1c0411f82c10afe 0xd0c1a0865f0d26 0x18d432c865d0cc6 0x22f445f8dc911ca))))) (q (q (q (q (w 0x1bdc38189a711aa 0xa462cc86f50df2 0x1546c7810301fa 0x369c264457f9802) (w 0x395408c899f07b6 0x18d41a2857f1a22 0x1b0414f83150b32 0x235437a87030dfe)) (q (w 0x30e47238c010dee 0x369c6e6457f9b76 0x138c6888e550232 0x166c598857f09a6) (w 0x182a2bfc5dd033e 0x5e46dd459b88fa 0x3f41488c008b7b 0x15141a38c390206))) (q (q (w 0xa4618a8d11053e 0x301c077811911cd 0x1bc61c8839090a 0x15fc2ee817902e6) (w 0x34442698290868f 0x67c2de8173068e 0x17742bf817900aa 0xa462bf81791c8e)) (q (w 0xdfa1a3c9770ecd 0x15fe47682150426 0x87c111813106dd 0x12bc0f983471b3e) (w 0x16f62bf87ce868f 0x15dc5568245199d 0x197e5228a2501b2 0x27642918b551951)))) (q (q (q (w 0x2b4a085c10b01b2 0xbbc08583270666 0x333c1228d8d09a6 0xe3432f8db318aa) (w 0xbbc1bf83890ad2 0x15a458288388217 0x22fe39e8ada917b 0x42c45e48e78dea)) (q (w 0x197c62a410b8b32 0x15a41c68245199e 0xbbc556837f0712 0x47c5c84977823e) (w 0x192432f88a2933f 0xe242b4889f071a 0x42c72382ef06fe 0x17740cf85bd133e))) (q (q (w 0x33f451c410b8522 0x29141e084750422 0x1ad46cd85bd842e 0x53c48f84d302ea) (w 0x227e2a283470f9e 0x8cc19985611199 0xcc4195860f0c22 0x23362cc88390c16)) (q (w 0x182c195861114f5 0x2124419864b1146 0x3740bb8dcd119a 0x42c44f80db01aa) (w 0x1e12085c19f0522 0xa466ee81cf0386 0xf34496889f871e 0x233629c851a879b)))))))))) (q (q (q (q (q (w 0x1d8a496c1d5192d 0x37440ae81cf03aa 0x1ad253dc00d11ae 0x2fc40b18aad8386) (w 0x2ab43e941638522 0x2c3c34887ce955b 0x1f4c46b8488961b 0x2fe45868a7b02de)) (q (w 0x70c61c4489835e 0x12241e688d79b76 0x42e2ee819f0216 0x38c41438d9d06fd) (w 0x229c32f8d86879b 0xe241c6837f0ad2 0xf3471886cb05de 0x38c21e6c10b0bba))) (q (q (w 0x42e08583cd1aba 0xf366e38abd1ab1 0x197a244c28b06fd 0x22ac32488b10712) (w 0xdfc14a84890ad2 0x42c1e686d505de 0x10644738a648913 0x122c28d85210a46)) (q (w 0xf3436a84891062 0x42c45288af10fe 0x121432488b0879b 0x2bc2244c51b1156) (w 0x26414382b3048a 0xb1415e87611012 0x1bfc36083a9056a 0x2274244852314ca)))) (q (q (q (w 0x25dc2c444899b8e 0x162467188308b13 0xf3424486d5023e 0x42c42888af113a) (w 0x5e436a43cd833e 0x371c1e6810b02ee 0x340c36a43cd8216 0x1e8c3b087c31912)) (q (w 0x6bc0e781d70386 0x67c0858851079a 0xf360ec8c928217 0x1e1a244c0490179) (w 0x12243c04589842a 0x112c2f944898ebe 0x1cee39d8ba09063 0x239e1788abd0f0d))) (q (q (w 0xaec2f9846d1b9d 0x16cc32a8a21056a 0x25de62a852315e2 0x15fe3c382ef0afd) (w 0x36cc26281191951 0x25dc26584d309c6 0x31546c683d90afe 0x146c51f85310006)) (q (w 0x25de08588ed033e 0x16043ef88630475 0xadc15084890c92 0xd141d48449056a) (w 0x1b0449487070682 0x113437886ed150e 0x1f14259844b08aa 0x36cc24683df091e))))) (q (q (q (q (w 0x11443ad423b88ea 0x11443af42a18f7a 0x13415086490f82 0x3bc25f84bb082e) (w 0x29ee46c8c0c891f 0x2d5407880f31b69 0x1e743de877d0542 0x3c63ef888f10c6)) (q (w 0x1d7c72782bb1c19 0x2fc5de80f10c92 0xfcc2478a7b0406 0x34c2f585e90bda) (w 0x8ec23d890707b2 0x10644a688ed0a8a 0x32a2078cd8d0a3a 0x17ac2f4848f14f6))) (q (q (w 0x11ec48383d901a6 0x3c426984e31b66 0xdfc38b86571b52 0x1c40328af1071e) (w 0x15fc3d3805500d6 0x23b42a2819f1b1a 0x2be428e89770006 0x1cfa078c10b129a)) (q (w 0x102c236840f087e 0xad415d83330be6 0x19545aa8a21074e 0x148c2a486ff0d82) (w 0x315457885b31b1a 0x138c62b8ca881e7 0x2ec457880f30996 0x31542bf87a712ba)))) (w 0xc476810b033e 0x3c428885310a72 0x42c2ec883912ee 0x1e3))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,1425454),(4,1026919682631073927),(7,1026919682631073959),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(14,1012735900393173226457181380626),(20,126455515504777),(26,118761685926023),(27,8486470663287348846742),(30,24846642993039092099235815724867576661325478240270),(38,7822338328240803946633),(41,114910240563337),(44,6774587275089307034896707971375122),(48,8117288055794293702795),(54,133605092581515),(57,106115153797167),(60,133055940870240),(62,544755278406032920444406988938),(64,34155991790799201516257294),(72,1012654901145611788609271324687),(83,95668115996815),(84,1026919683100868776),(89,15033966688),(90,16711983320),(100,56831271426894235268499945912483201058),(103,534854176828936409132123234440),(105,116560246309013),(117,544757696257681158551681302668),(120,5030636814204615218992142751637536),(133,9150666050926625734753),(166,4564077006535383658608659358941318),(177,475425498197522270584937652257),(178,133605428011155),(196,121508115734677),(198,14832279698),(202,9187573055373639614641),(207,16644579511),(209,5866771764703841624203),(238,36574286196931572158627872),(246,8412728714190879137937),(249,1117015867320197303),(260,2089335797133173826439968242941962),(261,106113543676046),(263,194621209395299),(264,873790146729820294),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(270,1013431425616298014),(271,873791246241448070),(272,873793445264703622),(273,873797843311214726),(280,74961665921321318558793817),(287,10846928735012546469894),(288,10847144907794660253702),(289,7158178974346951868550),(298,569515288634114005683500318854),(300,74961665925842512922214550),(301,716156463526002742),(307,7084234350619175419937),(313,72544072590572630381633702),(317,2170465435547780508135207559380998),(318,133605092352135),(319,72542412014223955658661931),(320,13872496542762679066649),(324,102266259734699),(325,95669055742090),(326,102266125508746),(327,102266259726474),(328,864778000343506977),(329,133605830910133),(332,15906513073),(337,747804643539490373091471999016),(342,9150666047630171045977),(348,122105197422654854925770786),(353,123616834470152191827386402),(355,118761685704851),(360,69822624248208381634142346),(361,8892357563211104788625),(367,299615645461891771488432029721),(368,1080969475564880016),(369,1121528264047395029),(371,11289920815357093109778),(379,837769598330101906),(380,1089971177462849682),(381,67705712670180088998838368),(383,46849454592792328503812118),(385,15532680958410100195348),(386,134155184218315),(388,6715326495144419672203),(389,133605831139509),(393,1094498966815826101),(419,614085967264411779022424457350),(422,869295894897696928),(429,16712081601),(430,136903694655641),(437,1116998273120780440),(438,11806208971939372072977),(470,1974318),(483,14794739153262386675778),(484,864778000075071521),(486,824246153520562329),(494,436896997509955606),(496,26599578080268481892442137),(497,12027736550505055838214),(502,119311374540934),(503,126457260597382),(504,126458200121478),(511,111225640025577860217970735),(515,133606300901577),(516,58034896418080613427060769),(527,1486246156249423882),(529,13691871370),(531,599232802892890485976024080519),(532,74961702814824861019668632),(539,1026935627563204762),(552,292759816382890001),(564,1026942224498704541),(572,1522279351851835410),(580,4908858160339018662918310913572880),(582,1089988771796639890),(585,133053122240658),(587,113652751966364216383176756),(591,1089988767903793290),(597,133605831123098),(598,16309330130),(615,122408203798455938494070850),(619,1040449725516931207),(627,9187505488733838868674),(628,118211795427475),(635,9187573055923462873301),(644,1117015867454570648),(646,819754099772031030),(665,134156593627341),(667,6752224489640446550161),(670,68917073725751215135105169),(672,8302030247994227081244),(679,1089992070465749194),(687,5050926650845589515663179785642129),(689,116009685147786),(690,1117027414004367540),(691,1982691),(692,1884387),(707,8597223194669492920498),(708,58639802117304089702383750),(712,8523418197380820164758),(713,1445717609303179296),(717,1099011914171326642),(718,7896026202252887867535),(720,134156727894211),(721,13282160193960348811304),(722,13282196222757367775272),(723,1121529914052772018),(731,1117024664621465800),(732,1080992019110232232),(733,1117024664621293736),(734,330785535063596136567541164017389083549722),(742,33618462754481151593722803553762962172834648440864),(746,131957301805228),(752,4169450606599229603872),(759,963870386016215063),(760,100616656593031),(763,6715331001493094449206),(770,15101198496),(780,1675403390463148084),(782,4464634531228745654297),(783,1121529913046163637),(787,75263602025642968384438417),(788,1026940026280878283),(795,9187573055373639614631),(796,1008905284121591904),(798,1121502422369714342),(812,14351864145614343323654),(813,1008893738108371040),(814,14499438098204019736582),(815,4929185139109147290962479818301587),(816,14942159955973048975366),(817,15089733908562725388294),(818,15089887040847405711394),(819,3449143),(820,3023169),(821,1544765462205054998),(822,3547439),(823,1121528809910419486),(824,3350793),(825,3481873),(826,3350805),(827,3449113),(828,3514649),(829,3547417),(830,3416349),(831,3383583),(834,1292563332980850710),(835,3547423),(836,2271889873848535090615370251567138),(837,14794739135668052885538),(838,14499591248083033849922),(839,1876193),(840,788217906391629963),(843,3350823),(844,2398292928205697630240),(846,3481903),(848,529886092631004818937351421966),(849,1117010367815549017),(850,282270278373146871828672757766),(851,3055923),(852,14942313105852063088706),(853,3383607),(854,170978420654112),(857,3547447),(858,711649014735487006),(864,3547457),(865,1035926881885814886),(866,8929066404872709161106),(867,1089951383434608754),(868,990911229328965786),(869,1080944184179867760),(870,702641815480746012),(871,15052993570294320398402),(874,1116972981198831736),(876,3023183),(878,2951812335760220307470),(879,3514703),(881,3187027),(883,133605495554226),(884,3383639),(885,3449175),(887,3514711),(889,80273610948714),(893,34155991763778153507848224),(894,1859759),(897,3383655),(898,828762947488833683),(899,3481959),(902,15532703509395867631641),(905,11806425149669892284448),(906,72846193360509895997669536),(907,136355885244595),(909,7084261359569871495198),(910,436897544447148049),(911,12618009843415447429145),(914,222109201236019),(915,1080969473349263407),(916,14206428078128464511811598),(918,1896081971361808440),(919,8929066404873044705419),(923,282280555201983913344918634514),(924,9039449580055466278944),(925,599232500034115663481835536518),(926,3383631),(930,9187573055923261432008),(931,100953275899622720009322576),(947,684627416971264024),(963,842270998531358858),(964,13556752411),(973,8486340030308973068315),(979,116011027513491),(980,255041945181136770822800809998),(994,544740164508687199079827554336),(995,8929188018558074314926),(997,819735405792378934),(999,102264380407942),(1001,864771402066083904),(1002,133605831123122),(1004,963869287847886934),(1005,1008886590141939808),(1006,4169450593402942259232),(1008,2730433392477196206094),(1010,120960037634187),(1012,157784281120800),(1014,4169450606598088638534),(1016,75264487735107721721610434),(1021,9187541523577433555138),(1022,8154433759264942268552),(1023,711654513233231905),(1024,1860043276859138130),(1025,36574286124867380446691360),(1026,1288114707726852110),(1044,8265105217604838694970),(1045,1008893188419747873),(1048,1085497268139065425),(1052,1982650),(1070,614086269569752754112901161119),(1094,1089970077414260850),(1103,864793943396327457),(1113,133605160050886),(1114,72846193360509896198996128),(1115,864786793550454801),(1116,864786795631353905),(1117,1504264404458881094),(1118,126456320942227),(1119,15237519568273341603914),(1120,1026942225639678146),(1121,9150233644884560453681),(1122,11142049619144025038865),(1123,2629919),(1124,1445673074652561430),(1125,9150621011627119288416),(1126,14094147738),(1127,106394622792095407274688544),(1128,100617260548153),(1129,1292568830941724704),(1130,3449209),(1131,864793393640513569),(1132,8412692696941886718105),(1133,3383599),(1134,10551929453568162258958),(1135,299615645461932312132019552281),(1136,36574286124865180886564896),(1137,12986944725439260139551),(1138,13872496542763753201752),(1139,8966153550553756844186),(1140,34155733468806181718056982),(1141,36573843430029008950460454),(1142,1597594),(1143,837771247731761298),(1144,1040450275608289415),(1145,9187505488733100589209),(1146,9150593984536695742522),(1147,100617260548135),(1148,8412683683694915035271),(1149,120959836217483),(1150,11142315338119512449038),(1151,1008911880251637793),(1152,1020099166546597742856454406176),(1153,8965991420966902775942),(1154,1013406134097330321),(1155,968374535870169230),(1156,11437526296992653131814),(1157,118211527385238),(1158,14508844018487257410519054),(1159,120959970525322),(1160,1013416029701980302),(1161,121508920557632),(1162,8412728728487013384346),(1163,1121523864993988761),(1164,136905506832562),(1165,2398292919958622093326),(1166,968361891486441614),(1167,963850593868234838),(1168,55314591967526261657600136),(1169,3514721),(1170,34155733486830477442932768),(1171,1585381974309830744),(1172,3481935),(1173,1121520015226888345),(1174,30409335970446197844160376722505867294),(1175,1085491219751575712),(1176,2951812344557387202574),(1177,75264635322574957832405161),(1178,1089992070465749196),(1179,86322065752122),(1180,8855148809893817745441),(1181,1026944424931295426),(1182,1026944423119028378),(1183,1445681871819423758),(1184,125906967806108),(1185,878304192523108507),(1186,1802435),(1187,4464634531777360625696),(1188,1400655221998616608),(1189,1292563883072208918),(1190,1876188),(1191,8302012230850764619936),(1192,2810143),(1193,26599578080260235488083990),(1194,3088727),(1195,2547999),(1196,9150548936445525671993),(1197,1040432131183337622),(1198,125359158264002),(1199,9150593984536427307062),(1200,12654903332112488210463),(1201,1121530462063755417),(1202,9150593972441799458873),(1203,14315123807345938333762),(1204,720663361889706131),(1205,842261101920067731),(1206,136905506881720),(1207,133606032556210),(1208,16309330098),(1209,194068164771872),(1210,102815008735374),(1212,7932924192900087103622),(1213,842269348257251467),(1214,14430003350),(1215,108203325431494843432378406),(1216,136905506963634),(1217,2398292928205429145614),(1218,87971601760403),(1219,12359863518272464486432),(1220,3579064711052024610830),(1221,8892357587952935248066),(1222,16241639454),(1223,136905507012824),(1224,2744607),(1225,14508844000472858901004302),(1226,2941271),(1227,1116998823010697336),(1228,1540347081171599447),(1229,1094506665947603148),(1230,116560313409685),(1231,1035946124077326470),(1232,19647110820264355939139598),(1233,16711983288),(1234,842274297670213779),(1235,3481969),(1236,972895730502123655),(1237,716158662750707862),(1238,968361341596418201),(1239,118761685803158),(1240,8412683687543608770754),(1241,226503757856800),(1242,102266796662930),(1243,8855274904080005603375),(1244,55616823422433217888854151),(1245,226503757791264),(1246,2398292928205697581070),(1247,1116976274834137143),(1248,1094477526137757862),(1249,120960373448863),(1250,788217356233130129),(1251,13872496542762075086873),(1252,13208332681419566800943),(1253,74961665682618988334882871),(1254,96718529974000387191210001),(1255,1116999922856960055),(1256,1026936177319018690),(1257,10738720915),(1258,279794095952431733781381193750),(1259,2398328961401299927062),(1260,120960373448851),(1261,15839494325),(1262,9150675061427435962580),(1263,1103514963975757970),(1264,1612416766616289350),(1265,1013416029702013078),(1266,1103501219409182857),(1267,1099011913835569335),(1268,1116998270905163831),(1269,133605092835482),(1270,3449191),(1271,8412728729038313152706),(1272,118211594215559),(1273,8412710712439907877058),(1274,1094493471136735379),(1275,8412728726839155589314),(1276,9187505493132019597506),(1277,1116998273120706712),(1278,13872496542762007986201),(1279,16443326618),(1280,69519986919886462005698694),(1281,134156526518476),(1282,68917073721255861844885649),(1283,8892357587952331268290),(1284,720663361889640587),(1285,8539496118570289373311757392994342),(1286,1094477526070509718),(1287,1013428677173059743),(1288,9150598488137598763160),(1289,8412728728488221696160),(1290,1094477526070542490),(1291,106115221528736),(1292,123709823721632),(1293,1117025764334338265),(1294,1121530462131003561),(1295,1013397337668722827),(1296,3579082729848245190688),(1297,12987016787981636993041),(1298,1099011914909311159),(1299,133605160050838),(1300,783707158931955850),(1301,1013412731167121555),(1302,12986944727638752886809),(1303,136905573990569),(1304,118211594494102),(1305,19647110851799450076315670),(1306,1094493471136465043),(1307,6715263390866586460175),(1308,26599578134303431016529942),(1309,1292586425544015904),(1310,72846193360509894789431449),(1311,14094540954),(1312,806231205188165770),(1313,10551929440923711389721),(1314,1094498968359362743),(1315,1013430876196315281),(1316,120960373588162),(1317,16926990841650492131688462),(1318,1080987620124303517),(1319,29319661219450040407744537),(1320,1544788004408262688),(1321,29319698144468883111936022),(1322,8412728726838417309849),(1323,1292586425275514912),(1324,1085491220019650705),(1325,10551803340134145040406),(1326,68009198580249099368530054),(1327,716156463458951310),(1328,13577312604388260847663),(1329,87971601817742),(1330,1585329197751697440),(1331,3579064711052293357600),(1332,1508723469435715598),(1333,26296202859679909463449626),(1334,26599578134303431016497166),(1335,1657386792527921249),(1336,136904768413877),(1337,1585333595798052896),(1338,869295894494970001),(1339,64986515028774858001530966),(1340,4219246330294658328979492876402824),(1342,824251651682672790),(1343,123708816728209),(1344,95669055742095),(1345,1013428677374058641),(1346,8486475169637500256450),(1347,188570606698528),(1348,194068164837408),(1349,87421510336545),(1350,914318695958003851),(1351,1094477525197996179),(1352,62870636635062723996123271),(1353,1950088878576943126),(1354,1121523865061089449),(1355,1121520017039089872),(1356,8486331036855090659496),(1357,1540287703315832914),(1358,10551929453568162258970),(1359,130307229155533),(1360,289712427268365160154757873716),(1361,13208413754460270772294),(1362,26599578134303431016529945),(1363,61056435924611024069853206),(1364,8264843959342521901081),(1365,1121530463808970968),(1366,58034269170230913495998497),(1367,968376736504135827),(1368,136905507045596),(1369,9187573053174482272450),(1370,1089973376486047912),(1371,1121523315305275561),(1372,120959836577971),(1373,16376496221),(1375,1121520016703463627),(1376,1508759207657734176),(1377,3579082725450802528270),(1378,4169279430226541232145),(1379,115462278439051),(1380,120960373448883),(1381,11437373169657520209951),(1382,16309387477),(1383,3579082729848245256224),(1384,133605831123131),(1385,4464580488581832179744),(1386,118761684787223),(1387,98417029406867),(1388,9003074082841747325122),(1389,12322934004627232448586),(1390,87971601760395),(1391,4464634531777360429081),(1392,1288047087694594065),(1393,183631797157902),(1394,972895731106341011),(1395,12987052816778589241376),(1396,7379494858986439647366),(1397,1657386792527462417),(1398,4169297444625050714129),(1399,120960574505107),(1400,125356876300427),(1401,13577312603837364265008),(1402,9187573048775697686722),(1403,8929061902373466005673),(1404,1117025764669882573),(1405,111229477430235300407083097),(1406,1121523865060974745),(1407,36573216146123571549315086),(1408,720663361621205127),(1409,1121523315305160857),(1410,133605830877331),(1411,188030850195478),(1412,1013428124329910414),(1413,87971601694743),(1415,824246703410593939),(1416,14765604891),(1417,14764564507),(1418,72846193360509896266252482),(1419,136903694672053),(1420,14764630091),(1421,34155991687204313848217632),(1422,1117025764334338260),(1423,544759207414955676838149693580),(1424,963853891262038105),(1425,15906521293),(1426,3579082729848245190685),(1427,100957333674372041076719688),(1428,75264635345095707097440450),(1429,972895731106177177),(1430,9187505493131415535776),(1431,39881505357652687154403996675179020318),(1433,824246703410585742),(1434,4169450602748791087136),(1435,55314223010125689078906904),(1436,133605831139541),(1437,133605830860978),(1438,968361341394993287),(1439,1040449725516685447),(1440,8929264569304701395113),(1441,62871706699349633019265160),(1442,8153897778126350909472),(1443,1116992773347090489),(1444,648596970684858415),(1445,133605428486346),(1446,1504323232156221454),(1447,12618099930801560543254),(1448,1950141653927059482),(1449,227054520418318),(1450,544988887400325145),(1451,1445681871819456526),(1452,123615100291544634567647238),(1453,1441218405574549536),(1454,8412728729037172129949),(1455,115462278439071),(1456,102816485294234),(1457,869291496448450713),(1458,133605831155925),(1459,14765605011),(1460,1013397337870123150),(1461,1013412731167154318),(1462,14094123146),(1463,84672529981578),(1464,4169401058205691543566),(1465,869287647553724561),(1466,73450582312183234219262006),(1467,869295894964723857),(1468,869296444452053046),(1469,837756396002205711),(1470,1026936177184751770),(1471,1103514961828012178),(1472,1026940026146586778),(1473,120957755932811),(1474,6899906535768877908119),(1475,873796744135131270),(1476,8966135548799832473746),(1477,118208238706835),(1478,1035946125889290383),(1479,1035946125889290374),(1481,133605831139506),(1482,8966135551548611543186),(1483,12322888965331752443921),(1484,1441187618107924497),(1485,968376734960574611),(1486,968361341193633816),(1487,69823878766432928203858114),(1488,599232499111764944048062873734),(1489,15369437304),(1490,128107534688406),(1491,9187577545775906037912),(1492,8928926776787827171359),(1493,116009148244110),(1494,13557293213),(1495,106114214731921),(1496,73147908202978552159813771),(1497,963870386017198219),(1498,69822624248208381566926986),(1499,8486511180284925698087),(1500,8966144552701491953818),(1501,460561452497207478587918385178),(1502,86871082655759),(1503,1504258906229702670),(1504,1657386792259166225),(1505,1008885488952279121),(1506,31133086873872682381991961),(1507,12617969311018801094687),(1508,1008923974476701785),(1509,160949132097932079029763121166),(1510,26296202859679909463449614),(1511,134156727894231),(1512,1504264404458881038),(1513,864777994169081871),(1514,9150620988537844391975),(1515,8412584591307564245127),(1516,837768498281513018),(1517,102816283967647),(1518,788217906391597191),(1519,87971601784979),(1520,1035914781552861214),(1521,810742502202261534),(1522,864790096045736000),(1523,532370438769445160685529145479),(1524,7084337941660231131200),(1525,842260551761551502),(1526,7158151948349799022735),(1527,64987511270063823201181838),(1528,58035339121917383789772833),(1529,1035945574924869696),(1530,87421443252359),(1531,16376365229),(1533,52594139911488624389079174),(1534,833262149740863630),(1535,8264857502583775559738),(1536,1585329197751664672),(1537,1099011912761753775),(1538,36574175471427282584936465),(1540,1589823999741927438),(1541,968361891486474387),(1543,837756402579759239),(1544,788217356300238983),(1545,968370137823658119),(1546,118207835955338),(1547,968376735967305887),(1548,968374537145409671),(1549,702645114417979425),(1550,1585320401054203921),(1551,71637267540893617756922050),(1552,7932924197847889485967),(1553,8929093428670369226921),(1554,1974499),(1555,73146911988722732079726738),(1556,55617118610871343442477204),(1557,1121502421899878560),(1558,65289927304997658451706002),(1559,6494042137350181625991),(1560,788223404620783751),(1561,8412728724089973784721),(1562,238048629882912),(1563,4169401058205087686688),(1564,12483543070),(1565,7490215850328657715346),(1566,120959970852947),(1567,8892357580805304238225),(1568,120960373448861),(1569,1117024664621359272),(1570,8265006138965477228688),(1571,9150404799260976144438),(1572,810742502202245148),(1573,14765670604),(1574,1117015863091470423),(1575,554655172938990305935914877067),(1576,5829855740962542395422),(1577,463043377573595008880301309966),(1578,1982693),(1580,13208337187767973240879),(1581,131955691233424),(1582,873790147602374790),(1583,1117015867252736089),(1584,842258351797813276),(1585,1013425378637856907),(1586,8597218685024632193218),(1587,1008923974476578905),(1588,8929233021562488823895),(1589,8929061902373466046630),(1590,9150449805020680085568),(1591,941344690761965702),(1592,1085491218744606873),(1593,7932942225441410891910),(1594,1121522216330772632),(1595,10335526995),(1596,1080963972637270070),(1597,7121262966551994310710),(1598,8412728714191080497306),(1599,68917073721255315042222240),(1600,1288055334098952214),(1601,1288055334098952218),(1602,101167351849095),(1603,1008925627905581208),(1604,824246703410618515),(1605,75264635363083714307678358),(1606,7084252339176946802713),(1607,13909390029261233643558),(1608,1094500067199631499),(1609,824246703410593945),(1610,1099011915244781735),(1612,58639691477383589835980938),(1613,1117019159009247337),(1614,1116991675178483832),(1615,124808127209626),(1616,68917073748281861346967709),(1617,1040455772025438313),(1618,124806650757288),(1619,8412557571359201657000),(1620,16241590296),(1621,1089950282312196177),(1622,13872496542763753201720),(1623,133605160050823),(1624,123615100178952994481725446),(1625,120959836577949),(1626,1400667318371532822),(1627,1094477526137757831),(1628,68915671629080378624761991),(1629,8412710711340798935190),(1630,6899798441129537486876),(1631,69823878640316744065187990),(1632,183632468164622),(1633,1013428676367556761),(1634,1121521114201645228),(1635,824246153117777944),(1636,2398328957552807952398),(1637,810742502202212376),(1638,98967590600810),(1639,1026919682631098536),(1640,102266662387880),(1641,106394401359084189374939168),(1642,837768498281513075),(1643,8560262142083443261511),(1644,136905507012792),(1645,1982657),(1646,7896044219949998620695),(1647,1008885483583037465),(1648,810742502202146832),(1649,1094500068206264470),(1650,133605092892873),(1651,1504242962169978911),(1652,12322888959833321889823),(1653,11437373169657520111647),(1654,10588822941716789379103),(1655,720663361889624199),(1656,1441214007527989280),(1657,1441187618577702937),(1658,2398328957001978265617),(1659,124806113878154),(1660,1013416029702013070),(1661,7896048723000072126550),(1663,133605428256915),(1664,788217906391629969),(1665,87421711687819),(1666,1121530463808970936),(1667,1121530462734844057),(1668,8855401009271242760281),(1669,1504255606821888014),(1670,792729753094307879),(1671,117570471175457090184601610),(1672,14362820694),(1673,8276094664651234269741028175527968),(1674,2398342468351690014751),(1675,74962330067183107373793433),(1676,9187577559522083152025),(1677,136904835883177),(1678,2398324455051685470230),(1679,75264598415572713063514265),(1680,8412728728487013326993),(1681,36574175471427282584993817),(1682,1080950778497736734),(1683,1801504180029521972),(1684,16616688747293212372292601788047179791),(1685,950361788171845811),(1686,1085491220019675281),(1687,1085491220019667089),(1688,7896026205551489368087),(1689,123709823778905),(1690,8412728726288393060512),(1691,73753441132027985081565363),(1692,1089998668676251814),(1693,75264487744095128357609640),(1694,133605830877365),(1695,7969822186296535220247),(1696,1585388572453380128),(1697,1121523314298642585),(1698,8929287102148124500114),(1699,6899906537967028691082),(1700,8301998692010912563216),(1701,101167352037399),(1702,1360122824748253201),(1703,1441218405574565920),(1704,9150404801458388541468),(1705,10551929453568162258961),(1706,26296534905579585648459807),(1707,1099011912292032595),(1709,14508844000472858901004305),(1710,1080966725309087856),(1711,79171950993423),(1712,12987052816778924843040),(1713,8194885791725961309470857263071264),(1714,62871559003796005113151628),(1715,38219645789869807587185672138808098838),(1716,26296534905579584641818650),(1717,960671696029278924051612762146),(1718,131951059804241),(1719,871584749912597875665628561425),(1720,3210026233041166532633),(1721,75264635291046463315312792),(1722,819741997224288271),(1723,837753101695328313),(1724,711652309847171095),(1725,10551929449170115747865),(1726,123157853044832),(1727,1950094375933706257),(1728,289712426013869455805281026054),(1729,15369650290),(1730,26599578134316075467399182),(1731,133057014005867),(1732,16242311280),(1734,16241918016),(1736,1089950282311655439),(1737,292759817121169425),(1738,9150404794861318774800),(1739,96723215973965195295186976),(1740,34155364430346315150655519),(1741,133050705985670),(1742,1080966727188504688),(1743,7158165463545855164550),(1744,614091408353099398471168393388),(1745,1080969470195408960),(1746,864770297587687439),(1748,16242229350),(1749,133056342712391),(1750,963873136675455062),(1751,123314123386407213708361757),(1752,1585388571379499040),(1753,16242098262),(1755,12483739702),(1756,36573585126071831024295968),(1757,12886425664),(1758,15033172027),(1759,15033909344),(1760,475424289308591641050827194401),(1761,12483428368),(1762,10469466140),(1763,16644522104),(1764,206716307021912),(1765,6491118844266153468700924303376398),(1766,7748470262960195641433),(1767,16241524752),(1768,475424289308596144650454564897),(1769,1597626),(1770,301758769300455438),(1771,62870046285209169762017416),(1772,1504261104782893070),(1773,702640713217089569),(1775,1022417731935420554),(1776,8376917447770183825685918350065698),(1777,113643491624268673533354039),(1778,4624926718783162843926515575586956),(1779,74960116241692341310070841),(1780,87971601719435),(1781,3579082729848245256221),(1782,1121530463137374361),(1783,11275575354),(1784,1080962878159519856),(1785,1121529914052772009),(1786,9150593986187239162008),(1787,66796951999884994275852320),(1789,824246703410520199),(1791,100953792277844144520093743),(1792,7932924198398517723281),(1795,1094492917622554763),(1796,13023883245182758805518),(1797,16309305525),(1799,1080966172666880043),(1800,123157785436256),(1805,237499880914958),(1807,8855301930079440609313),(1808,864774697848676383),(1809,711652310518341665),(1810,711654513232846881),(1812,100616052662419),(1813,131953878499435),(1814,1080990361923018823),(1815,12953526455),(1816,16107651184),(1819,711652313672720417),(1820,6789212565475876470904),(1821,8929093420972781052018),(1822,11142545068429752524842),(1823,75264598415575460902961320),(1824,9187573048775898833064),(1825,616567590146598210915469172888),(1826,8965959893569615552647),(1827,15436562534),(1828,126456320155719),(1829,1859751),(1831,1089950282312065105),(1832,34155733468821026131673119),(1833,130306893521050),(1834,12483493912),(1835,16108011567),(1837,1116971880478531599),(1838,1581224),(1839,73147908135406415270502539),(1840,7158160953350030549130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b412a8d4b096d 0x18cc1998dff07be 0x1bdc39e86e911aa 0xc26985490dea) (w 0x138c51d40f39c8e 0x46461c8e551902 0x3444671890701de 0x1844035806501e6)) (q (w 0x181c2918bb9042a 0x28fc25685210c1e 0xc2b488ed0a36 0x1472079c8e7117a) (w 0x13420b423b9bee 0x1c5c32b404d8b66 0x33441b78a990ba2 0x6b40888509009a))) (q (q (w 0x24a46ff8ce91872 0x1f14259844b0dda 0x108464883f107be 0x34f4476854500d6) (w 0x14444a684190006 0x11d42428d110476 0x42c0cf88e71c8e 0x3342026c5690956)) (q (w 0x13411dc221043e 0x3cc2428d1109a6 0x23b408588e7117a 0x17642b480f11a7a) (w 0xd1c48f404d8216 0x5dc0bc8d9a81e3 0x5cc53b40f3809a 0x3cc41c4255895e)))) (q (q (q (w 0x36c06e860e81e7 0x1ad426985bc8543 0x67c0ba817901e2 0x3cc026814f0a8a) (w 0x11d4291851681e3 0x1bac37a84b30a92 0x2540cc86810cfe 0x53c03781731872)) (q (w 0x13472383df0f9e 0x3c40018d1109a6 0x1a1c0cb8c3881e3 0x39521a3c5490dfe) (w 0x3bc08c834709c6 0x145c29185351976 0x2914256821500de 0x7cc2428b9304aa))) (q (q (w 0xa840a7854501e2 0x176402680f30ad2 0x75439f404d8216 0x44450480f183ae) (w 0x1f4a079c1af1b82 0x2c3c0d380f3125a 0x32f2079c1af0322 0x7ce5f88171039e)) (q (w 0x6ac0e781d5166d 0xd1e0d780671ba2 0x58e148816702c5 0x5840b3c1cf0d99) (w 0x38a407983470fa6 0x227c46b40f3835e 0x1360cf804d01e6 0x1d32079c49d07b1))))) (q (q (q (q (w 0xd1e6ed878f039a 0x166a21fc28706fd 0x277c501448f8c42 0x340bc8bb0895b) (w 0x15fe21085168a13 0x13022cdc47b1509 0x2bba1dec3c1077a 0x10cc2a745b382de)) (q (w 0x1ac4bc45bd87aa 0x2e3c0d6851d090e 0xdba32ac12504aa 0x8546cf83310222) (w 0x1f16111821f0422 0x14723f2c1730fc9 0x24fa44fc42102f2 0x276246bc713057a))) (q (q (w 0x15fc62548e7890e 0x24b61628b1a8aff 0x1cfa4bbcd791a61 0x48c5804a3b8396) (w 0x29ee60b837e94ef 0x2a661ea84811895 0x2af60e381d10e81 0x1d8a51ac11d1469)) (q (w 0x7443bf4a3b9476 0x2ecc0d64aef8eba 0x2bae1628aea9603 0x2c3645983bd173d) (w 0x207a587cbc10eb5 0x1562598c7491782 0x186c5d34b3783ca 0x2e7e0f585589723)))) (q (q (q (w 0x2e9e0b681710d95 0x2e22201c4030981 0x2ec61e183c1002a 0x287a5f8c4391561) (w 0x2af451d4bf982e2 0x301e4f4880c9477 0x131e018802d098d 0x1d060df81b50e81)) (q (w 0x38dc3bb8cdf0f6d 0x22140e1884a981b 0x325e0eb875a98af 0x1eba65ecc570f79) (w 0x337e3c7876f0362 0x1df267ec1bb0ec5 0x2e1a698c84b03aa 0x6ec41f4b878246))) (q (q (w 0x33cc07a88c89a97 0x325e64b88849ab3 0x11540458c090a95 0x1ddc0e887549813) (w 0x16c454a40f181e2 0x363e235855c9b17 0xd3267ec1b519f9 0x11ac541434d86be)) (q (w 0x369e1f388f89507 0x1eda698cd311109 0xa444218797036a 0x36d64a581968523) (w 0x3706073810d0289 0x210a4d4c1271351 0x5a133c0f104ce 0x7fc6c74dd18366)))))) (q (q (q (q (q (w 0x151c2298e1e9b1f 0x2fe439f4ddb8a92 0x37760e381cb0ece 0x1b346308a1f1579) (w 0x31860c88ddd0ec6 0x37763b281c70f09 0x48c0d5809b1475 0x3772630cb9b18c2)) (q (w 0x2c6a66fccdf19fa 0x8e44c14cfd88ae 0x1d6411c87489bbb 0x2b965728c2c9bef) (w 0x2e26fcc9030f0d 0x57c4d64dfd84e2 0x37fe6818766935b 0x84a701c0f51901))) (q (q (w 0xcec5054e05850e 0x252e4a58c809417 0x383623581e90ab9 0x268267ec2c519f9) (w 0x1aea709c089058a 0x3d44a54e158cee 0x1e140e587429c2f 0x297e0898a5e8f0b)) (q (w 0x386644581c30f85 0x387640a81c30f55 0x1d2270bc2391c2d 0x2b163d5881f158a) (w 0x38fa0cac26b0329 0x165c2f04e27994a 0x231e4638cf09c67 0x22323c2c7410f09)))) (q (q (q (w 0x18945178643061a 0x22642e785d107b2 0xf0c2d04e3590da 0x186c2e783d90b43) (w 0x1eaa71bc94d1562 0x11122f7c5ef12ee 0x254425c49779252 0x39361ef84b89c7f)) (q (w 0x21dc3dd8bcd1035 0x398e4a188ec9cb3 0x32ac0448a69177d 0x1d7c43e88ad1146) (w 0x2240cd4a698f82 0x111a732c6871957 0xb1448d4ad595aa 0x19c3634e678112))) (q (q (w 0x3760d581a701ba 0x137626e84e10d9d 0xa270c6c119e5 0x39ae6788e698bb6) (w 0x16525a9cb530d6d 0xfb62d58ab707da 0x111a736c2030171 0x47c3634e6f812a)) (q (w 0x5e45c282b29ce3 0x49c7384b85850e 0x39ce162875e9ce3 0x39d6002800d0255) (w 0x38563898e150265 0x31c011805b0cc5 0x32040cc82a7054a 0x8e04a867f11b6))))) (q (q (q (q (w 0x372a02dc171189d 0x1b1a063c6c10cda 0x68c5fa81a702b6 0x26c04b86c68347) (w 0x75c0d1875e989f 0x7543c081cf0f42 0x68e0d781c30f82 0x4240878d030d8d)) (q (w 0x1e043d0875f0346 0x7540e781d70f82 0xe1441c41a38386 0x39de0d1884f1b97) (w 0x39e608781090d8d 0x7343c0875f1bd2 0x6bc73b87a10392 0xd7c1ac888c9cef))) (q (q (w 0x38ea73ec3b11cf7 0x1e841ca8e7d05aa 0x7040db87810ebe 0x6bc73b87c1037a) (w 0x223273bc1a3109e 0xe5473d80e914ea 0x50c0248e3a81d3 0xe5473d80e914eb)) (q (w 0x7040db875f0f42 0x213c0d781a70f82 0x29d2074ce770346 0x1e841ca81871cf6) (w 0x6bc0e081b70ebe 0x3a473b81a3109e 0x1d7c0b78c4e8347 0x6ac0b087a1039a)))) (q (q (q (w 0x6bc07481a30f82 0x313c0d540e99cee 0x1e840d3815b0347 0x74c0e487c10ebe) (w 0x39dc0748781037a 0x14bc2ad40e9835e 0x1fc6278dfc94eb 0xb546f485b30762)) (q (w 0x14ec1c98387156a 0x21b444c8c3308ca 0xe5c0748889035e 0x1e043d081c50ebe) (w 0x18141cc8ba90f82 0x14ee0748889035e 0x5322d9c93b0ab5 0x5120a6c147021e))) (q (q (w 0x345a0c4c5590312 0x22240d7886d1132 0xd8c55ac53b01d2 0x6bc50b8ba98a76) (w 0x63405b814c942f 0x15642ae8cc30ffa 0xec40848ab50a02 0x222429d8a171cf6)) (q (w 0x1ff205bc1af01d2 0x15642ae8cc300a6 0x50c0128ae880a7 0x50a084c88d0622) (w 0x424113826d133a 0x69c02984ff09f2 0x39ec1d880b71222 0x3a444481af142e))))))) (q (q (q (q (q (q (w 0xe4c44640538a76 0x42629787a0816f 0x6cc3af82d5016d 0xa5c02987c10f42) (w 0x372c0d78ba90762 0x22240e5810880a7 0x1d7c029884f01d2 0x5360d78de9016f)) (q (w 0x53473c89850d8d 0x5360d780b717ea 0x1f040da81ed0f41 0x22244368899029a) (w 0x2dc029884f01d2 0x21b444c8d20816f 0x53605b80e91112 0x6fc3e0843b163d))) (q (q (w 0x5343af81cb0f42 0x1564436889914aa 0x3a444480b7035e 0x6bc2ad8053109e) (w 0x58405b80e91112 0x6fc3e081cb0f42 0x14c427814d0ebe 0x15647068b5c816f)) (q (w 0x1e040e38108829b 0x2224029884f016e 0x584466410981d2 0x4242ad8c33093a) (w 0x1f043af87a1029a 0x1e040dd81d1038e 0x2224029884f016e 0x21b444c81af01d2)))) (q (q (q (w 0x2de1a287e880a7 0x2a82074c5930e25 0x167c24c830108b2 0x18d4319854d0a92) (w 0x1aec35f88d51246 0x4261a287131c2a 0x78408887050345 0xcec1a288210f02)) (q (w 0x1bfc36087130666 0x22c402984530a9a 0x2b8c261414d900e 0x2fd40d580dd0106) (w 0x240439e811303c2 0x1e0415e805308a6 0x132c26984e310fa 0x37640388b1029a))) (q (q (w 0xb9a0a6c4531311 0x312a0d1c6190d4e 0x9b6252849d07aa 0x2312173c1e3034d) (w 0xe244464301857e 0x130e0ba851c8623 0x11d429dc6e90969 0x3541bf459f8e56)) (q (w 0x6e43b7461985de 0x1c160bb8b6e8d4f 0xcac12782ef0421 0x25544fe47fd865e) (w 0x24062f58556918b 0x15fa488c49d0cae 0x11124c2c52d095a 0x18446ab46d98db2))))) (q (q (q (q (w 0xcaa4cec4b51313 0x2bd44b64a1786aa 0xa5c14d80c0956b 0x110c4c88a9c8537) (w 0x145c28d8419029e 0xa2c038850895c7 0x1dbc07c880c95d3 0x2ea65a38c06963f)) (q (w 0x2be2603c52d1269 0x6141cf4cc38a7e 0x7a4619855a830b 0x372e0dd8d7a9aaf) (w 0x147423a814f1471 0x15626fec4331646 0x1b82706c54303ea 0x77c2ac4e159cca))) (q (q (w 0xef442a4e3b8a86 0x2aac632863e9ccb 0x24be4978d349cef 0x309a73cc5cf1895) (w 0x18fa613c00d00e2 0x2ba41444e7b8ca6 0x12e458c84488513 0x1a0434186eb1252)) (q (w 0x1f82574c8dd020a 0x145c5be8419029e 0xe9c4214e7d928a 0x306c07888429cff) (w 0x3a0e73c86569d03 0x6d40468d0f032d 0x343e0dd8d58811b 0x356649d804b019d)))) (q (q (q (w 0x3a1626c80f70969 0x1b82521c1bb1485 0x24ea743c1cb186a 0x3a2643a885508d6) (w 0x28ac5fa8bf9123d 0x3442515c8730f6a 0x3a244ec43818702 0x1fc48f80c101b2)) (q (w 0x33e44f18a1f0136 0x6c43da8a1104e2 0x1e540e488731856 0xec41af8775070a) (w 0xe0c1c087d905aa 0x2e24ecc1af1a22 0x5b403f891f0136 0x1ed450889d902e2))) (q (q (w 0x1dd40e481b110e6 0xe141af82710f2a 0x1f6416a8c2b0762 0x6bc68883830702) (w 0x6d451587748173 0x210468881c7039e 0xe3c68840b98172 0x344205cc0b90f2a)) (q (w 0x7343ca816d870a 0x21cc3a981d71082 0x57c68842d58172 0xe060d7810f034e) (w 0x21021c1c52f0ab1 0xe043da81bf02da 0x34420b6c0b90ea6 0x1ed408781a702ea)))))) (q (q (q (q (q (w 0x6bc0b687950366 0x2daa0b6c0b90ea6 0x1ed4688815f19de 0x1e540d782d50372) (w 0x1d4c0b68775038a 0xe1c688416d8172 0x31c45ae8a3c8703 0x150409b806093b3)) (q (w 0x25ac0d3891f0706 0x1dd43ca87b519f6 0x21040e881cb037e 0xb540b683811a22) (w 0x1860d780b90ea6 0x2e602281151241 0x379209bc8d30331 0x39c0c7416d8162))) (q (q (w 0x1adc6b1891a831f 0x2c0216ac19b0cfe 0x2cb22a0c28b1502 0x112c22b875303d2) (w 0x1e5643d887510aa 0x36b2469c3891a21 0x16ac4c74921844a 0x1c4401187b492d7)) (q (w 0x21cc1fd85a50f2a 0x1f5c53085e30bca 0x18ac2ef806110a6 0x288443945a5857a) (w 0x172c55885230a5a 0x1adc35e89a70b4a 0xe1c42082bd19e2 0x1f6412b896b0996)))) (q (q (q (w 0x1842ed87f91242 0x169646985791a22 0x1a742f285c10601 0xc0615f8683134e) (w 0x2545ab471188ae 0x11123cac2bd0e26 0x1b4c080844907c6 0x1e540118c810b92)) (q (w 0x1cf433f82bd012a 0x1f5c1d386b71cd2 0x15e4409806110a6 0xe044ac884110f2) (w 0x314a1f1c7b50b4a 0x3bc04189d705ca 0x342a369c1a70352 0x1d4c530808b0b7e))) (q (q (w 0x1d4e0f281e110e6 0x111443984571a91 0x1f5e15285c917a2 0x2ecc4ea82e50f0d) (w 0x1f5c04181ad01de 0x5d436987530eea 0x1af446d873d134e 0x1fe415e87130d6e)) (q (w 0x21044ac83e30bb6 0x204c03088790702 0x25b21f1c5a51a22 0x5d449e45a591e6) (w 0xce42d287748da7 0x21d4409885512b2 0x299443945a59082 0x1d4e03085230a5a))))) (q (q (q (q (w 0x2a0a3bac4610a95 0x348449d87d789fe 0x18946ac855e90ab 0x157e0fd835d0c86) (w 0xe044208061074d 0x2a7c537887290eb 0x1d4c32b8a030b96 0x18d430884cb0bbe)) (q (w 0x1af446a89a70c62 0x21dc2cc88750d76 0x1845448db307c6 0x394a43ac3811082) (w 0x2ac4501887986f2 0x2a243a948d38c36 0x21d443f898111a6 0x15a442085df00c2))) (q (q (w 0x34441c08db307c6 0x260429a88d290eb 0x21d419989590b4a 0x177c6d983e30ad2) (w 0x1a221f1c3811a22 0x7c44ec425f84be 0x147440287b48b4b 0x32c2344c0610986)) (q (w 0x20160cc819b0202 0x21d61f185d910f5 0x2562338c6711b5d 0xf8c43d83331be6) (w 0x1a22490c3811b66 0x5d428a87b5012a 0xdfc5c187868a2b 0x182430786530a2a)))) (q (q (q (w 0x19fc355831b05ca 0x1f6449083a70d6e 0x309443b82930472 0x18443a87f90bae) (w 0x36cc1f1887b1026 0xe061c088411a22 0xe021f1cc3f0be5 0x2cea1c0cd11071a)) (q (w 0x203228ac2ed184a 0x9fc4db46899662 0x1b3a13fc2a70552 0x286a3fcc4cd09a2) (w 0x10cc58e481393de 0x2db428e847b0846 0x121417c48758a5a 0x13542a64487890e))) (q (q (w 0x24f62fb81a69243 0x12cc1e2847700b1 0x193439e86e91bc2 0x1661ef854d0dea) (w 0xf1622d845f12cd 0x117e28b8c3b0a35 0x37c223bc1790d95 0x25661228389071a)) (q (w 0x25664ac8a0d1b11 0x37c2182c3050845 0x10fa4b5c34906a6 0x46c09086cb174e) (w 0x231474249d992b2 0x2e4c23a861110f6 0x1924456860f0c12 0x229c45783330dfa)))))))) (q (q (q (q (q (q (q (w 0x256419189d90f7e 0x37c2462c96b0efe 0x2316462834b06aa 0x2312464c8c9074d) (w 0x25ae19488c5871a 0xdfc4b5824f08ed 0x11de6ce89590c32 0x9442b185691489)) (q (w 0x23146c382871382 0x11de23b88a712b2 0x231641d833b1049 0xb76110821f05b9) (w 0x256642881b50f45 0x20843e0805311b9 0x22c419d871292d7 0x210a4ecc821109e))) (q (q (w 0x194c28d4a1b9c42 0x16e620885b89457 0x3452537c47b1895 0x1adc6784a83857a) (w 0x10b41fe86ce9663 0x17942f388e3092a 0x215444484530a96 0x24c07d875f0cc6)) (q (w 0x6640cb8ae1011e 0x1e0433f89a71246 0x343c35b86bd0d7e 0x225c43587e70752) (w 0x2266029886d1132 0x2d0a36cc6d90bc9 0x1e9c5b64b43885e 0x12d25abc00d02ee)))) (q (q (q (w 0x14e46594a5194a2 0x290e05b8a4296d7 0x522238ca4d08e1 0xf3c6d34a4d822e) (w 0x2fe60ef8a189707 0x30ae15e897314c9 0x24225e5c3391795 0x198a4a4c33b1292)) (q (w 0x3743e04c3b8186 0x33e60ba8d0081bb 0xc5e48d83171305 0x50c0a3841313e5) (w 0x53c463819893e7 0x6a463c2bd18a6 0x152c2a683f90ce2 0x248c1538447015e))) (q (q (w 0x1afc46d873d0ce6 0x6e22a86b70d7a 0x1e5436b805f083d 0x8e0118ce7089e) (w 0x17e07a8339063d 0xaec043893f06d9 0x1cf40118e6e883f 0x8e15e83ab0d6e)) (q (w 0x114c61a87210bcd 0x10643c4444f857a 0x41471f88dc8ce3 0x1e260df8e668daf) (w 0x1e562768d070255 0x24fe17782f11b35 0xf8267dc7271c79 0x31a41f0c3df037a))))) (q (q (q (q (w 0x22243c0887d100e 0x286a403c8a30f82 0xf243bb87b70376 0xbc41bc849e8793) (w 0x21f649f812705de 0x127a451c38d0011 0x894578493f829e 0x268c43e866f1437)) (q (w 0x268c50d4d498646 0x19fc4dd8d8c9437 0x281c59649bb8336 0x2cb61ad81af11fe) (w 0x2cb44dd80871b9d 0xd6c00882b505b2 0x173c23385f29377 0x104c09e89e500a2))) (q (q (w 0x26ec001405184ee 0x19042538051059e 0x286c05485b11b16 0xc9407782e905e2) (w 0x268c43e8011000a 0x4aa028cd490646 0x270a09ec4e711e6 0x19044ef82cf8ca6)) (q (w 0x1440928af10b62 0xc8c17782f11346 0x3424443405190fa 0x129e1668c4488cf) (w 0x268c2ee83ed15e1 0x14400283250646 0x21f417881250ace 0x2a44c284a68b9f)))) (q (q (q (w 0x268c2e78b85052e 0x14240d48421070e 0x49408881711cbe 0xc8c17482ef05e2) (w 0x2872253c05110fa 0x2bc44ae86530976 0x44035851d158e 0x227a2e7c87d02f2)) (q (w 0x1914320813d0ca6 0x2e1414b80a904de 0x1417482ef0b9e 0x268c253887d0022) (w 0x21f4002812b0646 0x4ae00182ef094e 0x4f44ef8379147d 0xbc413786450c82))) (q (q (w 0x464008800505de 0xc8c4d18af10256 0xaca2e7c4a710fa 0xbc41bc85cf1cbe) (w 0x4ac08c832505de 0x4ae001887d050e 0x10c428484bb158d 0x143298643027a)) (q (w 0x2bc2192c9a30022 0x227c2ee813d156e 0xc944d18011000a 0x144253812b053e) (w 0xc8c17882ef10fa 0x19fc598884280a3 0x190a095cc8111d2 0x32043d7413d8f2a)))))) (q (q (q (q (q (w 0xc8e36086870752 0xc96640899119cd 0x10c66b68bc3110d 0x98e131819518d5) (w 0x1a1c38981970f7d 0x115c22344a78d82 0x190e04487488b9f 0x1e56132830d199d)) (q (w 0x135443ec0f9096d 0x1eb466e8d5a930b 0xcba4c8c9b70e96 0xd4431e89a380a2) (w 0xbe0178e44936f 0x25ba4ddc2950c31 0xa543ca896f994a 0xc3413282f1142a))) (q (q (w 0x85c1e08a448f2b 0x27f43b749e58426 0x235435b83a710a2 0xcc250dc6810cfe) (w 0x1e56178832b0f2a 0x1eba4c4c9891d09 0x1a1c2538b2d832e 0x1ef4649877c894f)) (q (w 0x2cc60d781b5038e 0xcbc06980290291 0x1441ab88f3071e 0x2d7c02d84228053) (w 0xc0398029100e 0x14462a8c071112 0xa641c82ef091a 0x329c6458e5f17f9)))) (q (q (q (w 0xddc1c68653093e 0x31542ec8a4906f2 0x20e4177848d00a2 0x148c15e8a2080b7) (w 0x31a42eb8935115a 0x350c65481d51b66 0x1cc6c683d90052 0x301c444805b0006)) (q (w 0x148c615402998aa 0x7542eb8935115a 0x32a400180731b1a 0x22241ec8d430bb6) (w 0x2202dcc55180e 0xd5438282130506 0x8cc19483310566 0x14242f28583056a))) (q (q (w 0x20c20c85bf0b8a 0x1c0c4d38bbf15b6 0x299437a86f90e7a 0x315445685dd08a6) (w 0xf7c02988391152 0x1902177cdb31b52 0xe34446865306aa 0xbba37cc83914e2)) (q (w 0x1be42d78411162e 0x22241ec89350a46 0x16c0148c55180e 0x16e1c3884e8053) (w 0x66c340866700be 0x312c250893485df 0xe2441c44a195f2 0x201e0ba8a7a8df3))))) (q (q (q (q (w 0x1144f689e104ed 0x1e042e2868106a6 0x2545e287e10332 0xf7c0a78175131a) (w 0x144548839093e 0x124c3c3484f800e 0x1e9c36289e180e2 0x29c64e181750986)) (q (w 0x146c28e87a713c1 0x320a53dc37b13c3 0x334a58bc003029e 0x25ac269867f0dea) (w 0x22224b5c88900a6 0x148c2968cd309a6 0x108c03886c4970b 0x139c73d4c4596ae))) (q (q (w 0x313c52f4c698b5e 0x152c2718e4f0f02 0x313e444805319a6 0x79c07789e9063d) (w 0x36440d681a914be 0x19b435982a90106 0x31a44588c4f0dfe 0x9e46228b5f0f8e)) (q (w 0x14d44ae85310a5a 0x29c436282390a46 0x22a44368c551042 0x2d5c2eb8da90006) (w 0x79e41c81750bb2 0x330c4f4c9f71629 0x1b8468588890a5a 0xaec6c980c70b92)))) (q (q (q (w 0x30845c6875f08f6 0x21b409289070106 0x9b44804c2180a6 0x14b460384a10cae) (w 0x142402684211112 0x22c4610849f000a 0x175c00188a918aa 0xe1c6c685d916ae)) (q (w 0x240641c817503ce 0x1f1c4838c850ca9 0x9b432086531386 0x24042d88d8b06aa) (w 0x79c1c4838d111a 0x175c2ec883902ea 0xcbc65c86c683cf 0xd5427384bb113e))) (q (q (w 0x31541c6888d1b16 0xe242ec8b5710da 0x1b1225dc51b1072 0x17645ab84bb13c2) (w 0x189c44644bb9072 0x13d408b875f071a 0x17c15387810576 0x223232ac8210472)) (q (w 0xe246c58901871a 0xde465c8326920f 0x139c299863b071a 0x1a7432a8e71120e) (w 0x1b1c34086830cce 0x5ac0bc819901da 0x31541c484bb029e 0x175c6d4805310da))))))) (q (q (q (q (q (q (w 0x263404a883916ae 0x36342ec800303ce 0x5e4363432786b6 0x14d4634895c8977) (w 0xc9e4368c55064e 0xc9c1e8826d0b35 0x39f2193c5d710da 0x21b44ae8e351a8a)) (q (w 0x4144a5459b80a6 0x191441083330472 0xf3c1e885af0052 0x14c4368c550b36) (w 0x263404a883916ae 0xf7c2ec800303ce 0x175c6d483271b66 0x140c29a8e7c8b37))) (q (q (w 0x2f143e3878111e6 0xf7c2cd84cb04da 0x20e462a83271b66 0x175c6d4805310da) (w 0xc0f3898d012a 0x3cc73e426d8bb2 0x662079c95d15f2 0x1343438005127e)) (q (w 0x148c5c2896b0dfe 0x13fc193c9351112 0x1e0407983cf07a2 0x21b462a84cb178a) (w 0x20e45ab80531152 0xc0f3898d012a 0xf7c13688b10bb2 0x3ce2eb8da91b66)))) (q (q (q (w 0xf3c1e88c07064d 0x2d5c02985d71152 0x79c4c680951072 0x9b445885d90006) (w 0x92442743279b66 0x155c44484d3009a 0xe342f585ed111a 0x2ba432b88210712)) (q (w 0x3cc193895d0942 0x20e462a8db307be 0x175c6d4805310da 0xc0f3898d012a) (w 0x3ce13688b10bb2 0x2be4193c9b11895 0x80c060459b92ba 0x9c403f8039014e))) (q (q (w 0x17c4124832f071e 0xc4231dc005044a 0x18ee31d85f30ba2 0x1bfc29184cb19a5) (w 0xad42f68c3513ba 0x242c4fb84110c76 0x20e409383e71352 0x17640f380531152)) (q (w 0x3cc2cd83d1079e 0x67c6c68c5510da 0x14b44f445ed84da 0x175c2f6804c8c77) (w 0xf4431d88891162 0x3cc136859b079e 0x1e022f6cc5510da 0x5e468786c71b4e))))) (q (q (q (q (w 0xe1c3628d8d029e 0x20e42ec8b5714f6 0x166c1e781e7131a 0x3154436826d01e6) (w 0x344a32ac5ed1042 0x40407d89230cc6 0x9e415487290d3e 0x1f9c02a81790d8a)) (q (w 0x208404a889710d6 0x32a407a82ee8e53 0x1ca436383e711f2 0x208411c86550a46) (w 0xfcc31d88890bda 0x3cc2cd83cf07a2 0x263404a826d1162 0x14c6d48b5703ce))) (q (q (w 0x31542ec80030bae 0x16a079c86d1072 0xe020f3c993057a 0x3d408287811b4e) (w 0x2762136c315079e 0x16542d482ef870e 0x3cc45688390ace 0x36a41f4831500a6)) (q (w 0x19fc11982390d6e 0x14c456819b03ce 0x315441c80f304da 0xaac53c41e7812a) (w 0xe34188426d8506 0x11ac73643119862 0xa0c1e7826d00fe 0xc441c38b6b0556)))) (q (q (q (w 0x108c044875f0086 0xc0c883cf000a 0x10e041883903ce 0x19fc35b8cf31b19) (w 0xe1c65480f50336 0x14c62a8da70086 0xc541c08839079e 0x114c17f849e8087)) (q (w 0x148c03fc007000a 0x22240828053115a 0x10c25783d1180e 0xf3c49a80f3079e) (w 0x10e1e88043095e 0x299c6d485c51545 0x11c01c83db07d2 0x6643c0824f0106))) (q (q (w 0x53c07780f70006 0x127c229807f1856 0x1c00280f3115a 0x134c291819f1b1a) (w 0x1bfc343852d1112 0x36cc5c286f50e06 0x21b41e780291162 0x14c021882107a2)) (q (w 0xf441e789351152 0x274602875e8053 0x93c2ed80391b52 0x1fe09380f3115a) (w 0xb7c6d482530b29 0x36341a2807f0006 0x104c458819f1112 0x32a426584e713ee)))))) (q (q (q (q (q (w 0x49c6d389a9174a 0x10c410802907ce 0x22b44368c550ace 0xa61e7805301e6) (w 0x28c24f84270bb9 0x1c0028121035a 0x8ac17c404382ea 0x1c00287870516)) (q (w 0x1fc60b849e80ff 0x1f040ba80430d8a 0x20e462a83d10052 0xa6003800501e6) (w 0x10e0038005093d 0x53c0ba8d691319 0xe1c6c6833b0086 0x14c07987f11162))) (q (q (w 0x21b462a802912ba 0x10e41c8db31042 0xe341bd8c311119 0x2bb43af838903cf) (w 0x270c20c814f131a 0x9b6246854f093e 0x22b441c804307aa 0x1c002805301e6)) (q (w 0x21b462a802912ba 0x36346cc898c8087 0xf5424683871386 0x14c07988ad1072) (w 0x3154014895d000e 0x1b1216fcdb310da 0x1c0ba807f80fe 0x1fe003807e85ff)))) (q (q (q (w 0x2a7433f86b705dd 0xbfc4c6807f029e 0x10c00182df0fe2 0x3cc45688391b66) (w 0x3154014895d00a6 0x231a021c82110da 0x20e41c38d8d0926 0x14c07988ad012a)) (q (w 0xbfc4c68003000e 0xb14244407f9072 0x32c436084dd0752 0x2dc45e886dd0dc2) (w 0x114c44b886b0fce 0x224548875e85bf 0x222415882ab05be 0x22341c78abf0f42))) (q (q (w 0x6402983890aca 0x10bc20c842507aa 0x1c3628283086a 0xe1c4c68d8d0cae) (w 0x14743628433182e 0x257400380f3115a 0x10c4368c550052 0x226216fc83900fe)) (q (w 0x22b40a781e71ce6 0x263403f882101e6 0x1be46c6883902ea 0xc9c41c838705be) (w 0x3154014895d0086 0x21e458e404390da 0x306443683d512ba 0x1fc1aa890080ff))))) (q (q (q (q (w 0x49c60c87fd05d2 0x21b462a8029000a 0xf5413688390086 0x1402980f3115a) (w 0x3154014895d000e 0x12b203fc83910da 0x3cc1ec8c4b08f6 0x3154014895d000e)) (q (w 0xcba014c07f10da 0x23c412983eb04e6 0x231a03fc1270bba 0x26341bc81e7812a) (w 0x159c03f849f02ea 0x1402980f3115a 0xc41c8043000e 0xa666d8d8d0052))) (q (q (w 0x1b1c021c1771a8d 0x280c38b837e80ff 0x146c28e889f00e2 0xa8a136c1790a5a) (w 0x29cc2e08daf0d2e 0x42c2bc8b3514ca 0x236c491826d1112 0x22c467886b70d7e)) (q (w 0x14c454889710d6 0xc5407988ad057a 0x2bc412b838f0f42 0xa414f807f18aa) (w 0x12f469c42739072 0x16ac12583ed197e 0x17741aa8225156e 0x159c03f8af104e6)))) (q (q (q (w 0xa4079883918aa 0x194c50e407f853e 0x25742738389111a 0xa1414489e10a6a) (w 0x9ce436800d0d8a 0x9cc142cb570d8d 0xa7c014883918aa 0x5dc25d427380fe)) (q (w 0x257444f87f08547 0x20e4151827285bf 0x227c4d842738052 0xba61f2895d16fa) (w 0x2546c880dd1111 0xa41518c5304da 0xaf40068493053e 0x9cc456807f00a6))) (q (q (w 0xa4142883901e6 0x20e402d829f1072 0x42c0288c8a80b7 0x1b041d38e6b0666) (w 0x194c4448a650dfe 0x14c45685230a5a 0x14438b8a0280ff 0x14740358bfd065e)) (q (w 0x363403f857f113e 0x2bc41c3837f048a 0x3cc62a872f050e 0x16c00180290546) (w 0x1384244407f9072 0x41425c87890de2 0xaac1ef8bab131a 0x22b42ed8da90562))))))))) (q (q (q (q (q (q (q (q (w 0x239c6d9847501e6 0x36450b882106fe 0xc1c68389111a 0x1b1c28d80df00b6) (w 0x1fc2118435085e 0x20e401482a30a3a 0x146c1c484830aca 0xa4151807f0d8e)) (q (w 0x16f432b40dd9072 0x239c07980dd1406 0xa403f86c71072 0x106c00e87f881bb) (w 0x1ba422184b30972 0x299423a86f50e7a 0x36a45b683df08a6 0x225c43587e70bb6))) (q (q (w 0x14c07988ad1152 0x16c00188390546 0xa403f86c70186 0x36cc29688890a46) (w 0xa8c60a8d8d01ba 0xa403f86c71072 0x319a00ec839070e 0x15346d484cb1606)) (q (w 0x19fc49486f5177e 0x221425788dd0d06 0xca2014c01d0c92 0xf8c3ad40539346) (w 0x219415e82bb114e 0x10e006804280b7 0x15fc44f84e713bd 0x190432980431b3e)))) (q (q (q (w 0x91465c82690c8a 0x219462a835500a6 0x74324838d199a 0x244203fc8390712) (w 0x9b4603851b0942 0x142421081790a5a 0x229c2c98e6a8187 0x2214269804d0bae)) (q (w 0x1fc4558db30186 0xe3c3ce8b31000a 0x36340bc801d0c92 0x113a061c839070e) (w 0x92c4538d390b2e 0x315402685d705d2 0xe241c68ccd10ca 0x2cc4002807f1156))) (q (q (w 0x74324838f0f3a 0x20e41c38d8d02f2 0x330c23d863a81bb 0x2214296826d0a36) (w 0x219462a80c301ba 0xc03f801d0c92 0x2d3a06ec83902f2 0x2c8435b89470dd2)) (q (w 0x3bc09383a71b66 0x32a41978345038e 0x37410f85f10492 0x33341c38d8d10ca) (w 0xe3c3ce8389071a 0x74324807f1156 0x2632079c8390086 0x363459881b502ea))))) (q (q (q (q (w 0x19241c7879d070e 0x2df2139c839003a 0x2212142c3d108f6 0xa8e291852d16aa) (w 0xba66d98d7b1319 0x3a144c68175093d 0x20e46d989fd0bf2 0x81a177cca9003a)) (q (w 0x6b40d3809b10ea 0x2be45e888a68623 0x21d42118095110a 0x263420c801d0c92) (w 0xcc41bc851d0622 0x37410f82ef024e 0x1cf437488d50546 0x71c1d386b70d76))) (q (q (w 0xccc1a982651952 0x2194001804301e6 0xe3466683871b1a 0x20e41c7879d0712) (w 0x74324807f1156 0x30c42cc8b0e8087 0x30642ed83771b52 0x1fc45583871b1a)) (q (w 0x19241c68ccd0086 0x37641c8389003a 0x5e444f82851b41 0x1af44d380dd0de6) (w 0x31541a282a3074e 0x22ac1c38d8d10ca 0x914557827300fe 0x20e41c4838d199a)))) (q (q (q (w 0x192402185d9114e 0x46453e40dd803a 0x10c12280dd0efa 0x74324838d199a) (w 0x87a06ec8390712 0x219406185f1134a 0xe34666835301ba 0x20e41c4801d0c92)) (q (w 0x3ce2ed8daa8187 0x17e435b86e90966 0x2c841a28947074e 0x3746d980c31952) (w 0x20e41c38d8d04e6 0x74324807f1156 0x176c6d440438086 0x17f407984b880ff))) (q (q (w 0x1ba46d98d7101f2 0x207419c83a70d6e 0xe3c3ce81c70086 0xe1c6c6801d0c92) (w 0x137444240c39072 0x14742118425157e 0x8f40a78cb10e5e 0x201c4c6805f1a1e)) (q (w 0x28bc32988e716fe 0x218c3ef888f0996 0x1aac1c4838d199a 0x207419c83a70d6e) (w 0xe3c3ce81c70086 0xe1c6c6801d0c92 0x30c41c85db1b52 0x30cc403820081bb)))))) (q (q (q (q (q (w 0x239c51782e316fe 0x14b454b84ed0ab2 0x229c06e8c01110a 0x219462a85db0bb2) (w 0x4c41c4838d199a 0xce41d386bf1246 0x1e740e38043103a 0x363400e8649071e)) (q (w 0x3760618839070e 0x16644428b15114d 0x18c414082410996 0x19742fd8693128e) (w 0x5444eb801f050a 0x3d40cd814f02a6 0x201c4c6805f1a1e 0x22ac15188e705f2))) (q (q (w 0x315414f80c301ba 0x95c43288630fbe 0x19fc1c4838d199a 0x1aec46a86b70d56) (w 0x10c40e8339074e 0x19241c7879d038e 0x20e41c38d8d003a 0x30cc2328a6e80bf)) (q (w 0x15642ab8a710402 0xa8c59084e3110a 0x17c098886518aa 0xe3c1c38d8d0086) (w 0x132c00e86491072 0x11ac23287f08187 0x155c538820108de 0x263206ec52d0ab2)))) (q (q (q (w 0x28bc3298a711c06 0x333426580c31156 0x17c0018389071a 0xce41d386b70cfe) (w 0x36340e38043103a 0x20e41c7879d070e 0x4ca061c01d0c92 0x263468780f50302)) (q (w 0x1aec33b852314e2 0x207419c83a700be 0xe1c6c681c70086 0x192441c838f0f3a) (w 0xba2079c0c3003a 0x14b406e8a7109da 0x31540798549110a 0x1afc491813110ca))) (q (q (w 0x1adc33f805f0006 0x10c40e8339074e 0x1e741c38d8d038e 0x743248839071e) (w 0x29c44c640dd8186 0x251c2fd89d701ea 0x30c06e88ab0546 0x363419c81c700be)) (q (w 0x20e41c7879d070e 0x743248043103a 0x1e9c613858880bf 0x5d417f89c30986) (w 0x229c1ed80228187 0x165c6d485d71a72 0x242431a82330472 0x1adc35d86ab11aa))))) (q (q (q (q (w 0x6d44a383a70bf6 0xe3c3ce88630fbe 0x1924021881d0676 0x20e41c38d8d003a) (w 0x14b46f588848047 0x1e741c38d8d0a46 0x743248839071e 0x8c061898c81bb)) (q (w 0x3741c488650006 0x1924021881d0676 0x20e41c38d8d003a 0x79468588848047) (w 0x27140d380830eb6 0x275c39e80ef035a 0x251c1d385fb0d6e 0x5d4011805f0efa))) (q (q (w 0xcec06e84c30832 0x743248043103a 0x3ce41c83871b1a 0x6bc0e78d171109) (w 0x17642ea411990ca 0xe342778657153e 0x39403a81828303 0x19d43328cb10cc6)) (q (w 0x238c2a483fb1b5e 0x18d41c08181110a 0x248c08080fb020a 0x26344eb867d11aa) (w 0x184c35c86bb0d7e 0x3cc30885fb0c2a 0x8c08c8947074e 0x3154455833b01ba)))) (q (q (q (w 0x363443187df111e 0x95c1c7879d070e 0x20e41c4838d199a 0x17c3be8043103a) (w 0x2932011c01d0c92 0xb7c47386f301da 0xb8c2da82750ca6 0x245c2ed89630bb2)) (q (w 0xd941c7886509ea 0x1d61c4838d199a 0x12cc4c6847516bd 0x299c37481050832) (w 0x300422986f514a6 0x17646d488a707be 0x73c021881d0bb6 0xe1c6c6838f0f3a))) (q (q (w 0x1df401180751b66 0x20e400e864900be 0xad448d40dd98aa 0x26342f98105012a) (w 0x19442a780c3085e 0x190447984fb0ca6 0xe1c6c68c550c8a 0x21940018043103a)) (q (w 0xd942d889171b66 0x20e41c4838d199a 0x74324805f0efa 0x1e740e7802301cb) (w 0x20e41c38d8d071e 0x3ce00e864901ba 0x259c40280910119 0x15344c6845d1b5e))))))) (q (q (q (q (q (q (w 0x149c33f89230186 0x1adc35f85230a4a 0x229c15e8cf11442 0x73c06e800301e6) (w 0x219443187df111e 0x1e741c38d8d0712 0x10c40e8839071e 0x3772046c01d0c92)) (q (w 0x1a82048c2bb010e 0x36cc08283df0112 0x2634048800300ea 0x36a40d781e50896) (w 0x2c0c2ac85570eb6 0x221429685010abe 0x31540118365011a 0xe1c6c6838f10ca))) (q (q (w 0x20e41c4838d199a 0x17c3be8043103a 0x2ba2011c01d0c92 0x166c62d408d87be) (w 0x60403a856507a2 0x219462a808d0702 0x10c40e88390712 0x74324805f0efa)) (q (w 0x14b401184cb0aae 0x1b3c22d854a811b 0x19fc49188051b5e 0x136c1d386b70d7e) (w 0xa206ec33b09be 0x22ac03a8db308aa 0x1d6c046888501ba 0x218c3ef888f18aa)))) (q (q (q (w 0xe3466683871b1a 0x20e41c7879d0712 0x17c3be8043103a 0x236011801d0c92) (w 0x229c16184590ff1 0x218c3ef888f0bb2 0x1adc1d383350052 0x41446e891b0cfe)) (q (w 0x363462a80751b66 0xe241c68ccd070e 0x1df4021881d1072 0x1924442802300be) (w 0x11342a54029803a 0x248c4028daf0d9e 0xe9c35b86bf0cfe 0x22ac19d84df09b6))) (q (q (w 0x1f7c44788850052 0x1e741c38d8d10c6 0x8c021881d071e 0x215441c801d0c92) (w 0x17c3be886518aa 0x1fa014c01d0c92 0x1fe2014c029011a 0xf54212848d1876)) (q (w 0x25743f8845315c6 0x2bf42d885b5114e 0x315403a8db307be 0x219443187df111e) (w 0x20741c4838d199a 0x132c02f877d0086 0x23c04988390046 0x1d600e86490052))))) (q (q (q (q (w 0x229a03fc4530b99 0x269c491807f0bb2 0x136c1d386bd0d7e 0x1d4455833b09be) (w 0x3634431888f1b52 0x8c021881d070e 0x176c41c801d0c92 0x221442a8d5e80eb)) (q (w 0x219462a802900ea 0x74324805f0efa 0x2fac087821e8053 0xac41bf4075835a) (w 0x28c3798b6d01be 0x26340ba872f00ea 0xe3466688650052 0x17c3be80430712))) (q (q (w 0xa641c801d0c92 0x22143ad83650abd 0x21940e781cb0232 0x185418140758f3a) (w 0x664056803d02fe 0x2c0c33f86731156 0x36a435b86bb0d7a 0x260c4de83170632)) (q (w 0x114404380910752 0x112c3ad898d0576 0x14b42ab88550186 0x95c3ce8865111e) (w 0xa40018043103a 0x1df401184cb00ea 0xe241c68ccd00be 0x20e41c783871b1a)))) (q (q (q (w 0xf662a801d0c92 0x36a203fc08701b9 0x229c66485d70472 0x148c0d687750106) (w 0x26340ba8a710226 0x1f7c44782bb00fe 0xa4001879d10c6 0xf444284d30702)) (q (w 0xcec1d386bf1246 0x132c03a8043103a 0x333402f877d0046 0x19241c78389071a) (w 0xe1c6c68c55003a 0x7840d3407f9072 0x1e1a046c1750226 0x24607680d3001a))) (q (q (w 0x9bc0a484bf082d 0x152c22580bd04d6 0x309c291895d158e 0x1e1c54089e100c6) (w 0x2445ab82f90d8a 0xe040148865050a 0x248c01e888509a6 0x207419d83a70d7e)) (q (w 0x8c26580750086 0xe1c6c68c55071e 0x333403f875b0092 0x1df441c8389071a) (w 0x18e00e864900be 0x132c03a8029162d 0xe3c1c38d8d0046 0xe241c68ccd18aa)))))) (q (q (q (q (q (w 0x192402f877d1072 0x2344c68063003a 0x1adc33f807f0eb6 0xcec26983a70702) (w 0xf44428043103a 0x1df401184cb00ea 0xe241c68ccd00be 0x20e41c783871b1a)) (q (w 0x18e62a801d0c92 0x81407681170c4d 0xb7c06188e70de6 0x16d413a8653019e) (w 0x245c4b180e505c6 0xa401e804310ca 0xe3c1c38d8d00ea 0x22ac581836518aa))) (q (q (w 0xe241c68ccd00c6 0x192402f877d1072 0x1fe01184cb003a 0x3b4069817706fd) (w 0x189468c87f0811b 0x2461e883d50a62 0x814027895d14e1 0xd9431381470292)) (q (w 0x1aa404a82d4815b 0xf640618425131a 0x218c3ef888f12ba 0x13342688003103a) (w 0x2b407788851b66 0x1fc1448091011a 0xa401e80631156 0x8c2658d8d00ea)))) (q (q (q (w 0x3334021805f0efa 0xe1c1c78389071a 0x20e400e864910ca 0x194c49a402998aa) (w 0xa41e785b50c8e 0x22ac1b2807f0122 0x8c265886500c6 0xe34666805f0efa)) (q (w 0x7432488390712 0x4840d6401d98aa 0x1a02011c1750146 0xfc10140298e1a) (w 0x182201ec0bf017a 0x17e2b4804393fe 0x94430c89bb0515 0x158c5228569042e))) (q (q (w 0x15dc6674063803a 0x92c2c786090626 0x17c00e82951382 0xcac031837b00e2) (w 0x17e00e8cb71382 0x18c02f81791429 0x7465b89c10656 0x1f4c0da88c880bf)) (q (w 0x5e435a86cd070e 0x53c1b88175126e 0x286c4c4885080c7 0x2f943b7884106aa) (w 0x19fc37586b7074e 0x1d619981970d02 0x1ba446a899d0c65 0x1f0c35b86bb09b2))))) (q (q (q (q (w 0x1ed43d78355074e 0x337c03a876517c6 0x741998387071a 0x454090816b00be) (w 0x18640a78063024e 0xccc00e8a15061a 0xdec031c0ef00be 0x1fe59787b680eb)) (q (w 0x2384046c0890ec1 0x222a048c45316e2 0x1fc0488843128e 0x142c2ab803d18be) (w 0x108c1e78435085e 0x194c28e84770832 0x176c2ec8cdf0c22 0xe3c30487d51302))) (q (q (w 0x1e1c15586fd070e 0x49c08a812100ea 0xccc00e8005005e 0x197a03ac06300be) (w 0xc3414389e50dfa 0x7403a829500be 0x1b473a407f80c6 0x18c1bd807f0f0e)) (q (w 0x25bc667407f803a 0x742ff82ce8123 0x12d43a9887a815b 0x1adc35f86e91246) (w 0x21045538842817f 0x6bc62f80bf074e 0x14740d485d70a5a 0x15a405689e708ea)))) (q (q (q (w 0x279403480710086 0xe1c03f81250236 0xd541bd80ef0666 0xc3414a809106a6) (w 0x17c00e806300ea 0x15dc45182108087 0x291430482930782 0x1e540bc81771bbe)) (q (w 0x740218a0d04ca 0x162c2dc404380be 0x25b466c835b04d2 0x17e0cf83510c7a) (w 0x18e00e8e4b1301 0x1844307859f13f9 0x1fe64a858f00eb 0x20dc41681d50211))) (q (q (w 0x1fa048c827105e 0x4943518d1101de 0x395402f8dbb068a 0x18c6e3832b0222) (w 0x1fe021801d0652 0x15a403ac0750c11 0x371c351834500fe 0x4446888e5500c6)) (q (w 0xca419580ef024a 0x10c00e805f1b76 0xdbc7258b3a80ff 0x1fc00e805f04ca) (w 0x2fe2056c1310c56 0x2cc4698879d0a86 0x30e0988dbb074e 0x6bc0e88a090e95)))))))) (q (q (q (q (q (w 0x1b04061864d074e 0x30e0b98dbb0de2 0x6bc04888031b79 0x175c2ed81a90006) (w 0x1844291852d00d6 0x11d4305851b0a42 0x5cc64880c3096a 0x36ec2fa8571042e)) (q (w 0x46c090807f0666 0x2b419881251a22 0x15a4021801d00be 0xcc40928d1100ea) (w 0xccc00e8043015a 0xc341b7407580fe 0x7402f833104ca 0x1a8c03a409180fe))) (q (q (w 0x4c404880ef024a 0x23d203ac62b0086 0x14b42ac40919b7a 0x134c04840ad83ca) (w 0x25e2048c62b1a22 0x381c24289f5006a 0x7426580ad0122 0x16442b440358222)) (q (w 0x183a061cb93090a 0x182206ec01d1c96 0x1cac31986111c96 0xd403f83330dd2) (w 0x1d472a81110662 0x221a072c01d0086 0x182430888030bae 0x147446b85230b1e)))) (q (q (q (w 0x20c03581af03ca 0x31743e281ad034e 0x17c12882530006 0xcc4119862b0666) (w 0x3942598e490222 0x3741e084750916 0xcc401a80c31a22 0x36ec03a8e550222)) (q (w 0x1fc021801d00be 0x1d65168e7e806b 0x1d40d78a091579 0x2fc25a86e90dea) (w 0x263c10b8d110996 0x14b429c80ef0242 0x122c24285230a26 0xcc42eb858508ea))) (q (q (w 0x39542b4860b17ee 0x260430d806319a2 0x371c1aa834b06ae 0x36ec03f8333006a) (w 0xd6021801d00be 0x6ec02fca870969 0x251c6e3406381ee 0x1d630586110c36)) (q (w 0x6ec00e806308ea 0x1fe02180351872 0x1fc688848500e9 0x30e400e8dbb0376) (w 0xccc0218e55006a 0xf944ae857e80eb 0xef42b88569042e 0x12144fa8caf1166))))) (q (w 0x257205fc01d1726 0x15a406ecbf70b52 0x33144c780b50786 0x2fc35189810c36) (w 0x7471780750996 0x758086 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,1425454),(4,1026919682631073927),(7,1026919682631073959),(9,1026919682631073939),(11,657604719695413264),(13,436939176443989452683625968299425346494478),(14,242),(17,842273747377578119),(20,10588976097641707798553),(23,1094477526070321287),(26,12282380447),(27,8486470663287348846742),(30,37222603098597377640277616519279640711),(33,12550856882),(38,9150620989088540336225),(40,1121499123834839191),(41,1121499123901980838),(44,155185875094005305429377068496044394020887),(45,4787223139556616566712033201233967),(47,26599578134321574636158998),(48,14362001441),(49,26599578134321574636150809),(54,133605092581515),(57,106115153797167),(58,101717107949720),(60,133055940870240),(62,544755278406032920444406988938),(63,55314923684624125670129689),(64,34155991790799201516257294),(70,1116971880478400527),(72,1008923976758403161),(83,95668115996815),(84,1026919683100868776),(86,123709554942105),(89,15033966688),(90,16711983320),(91,1292599617871151129),(92,6752269527285920596103),(95,118761685704882),(97,1094492918897762454),(99,1072111387911702669827462397966),(100,56831271426894235268499945912483201058),(103,534854176828936409132123234440),(105,116560246309013),(110,75264635331584358459392173),(116,34155733468816078933450784),(117,544757696257681158551681302668),(120,1008889889078911009),(133,9150666050926625734753),(149,554655170208552368621431808022),(155,19647110820264355939172366),(158,616567892340979451651708567686),(166,4169401058205423108110),(177,58035339135439730027274273),(178,133605428011155),(179,47153494035810483368894497),(182,37887399680271670017446015595208384655),(194,7084387492802749276315),(196,557138306314228841378277933192),(198,14832279698),(199,66496823744058005826723980),(202,9187573055373639557289),(207,16644579511),(209,35365286459710967164330002),(238,36574286196931572158627872),(243,56523849616816649693036575),(246,8412728714190879137937),(249,58035339139943329654644769),(260,2089335797133173826439968242941962),(261,106113543676046),(263,194621209395299),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(270,1013431425616298014),(271,873791246241448070),(272,873793445264703622),(273,873797843311214726),(280,74961665921321318558793817),(285,7158174469095842463878),(287,10846928735012546469894),(288,10847144907794660253702),(289,7158178974346951868550),(298,968374535870177414),(300,74961665925842512922214550),(301,716156463526002742),(303,2271889873848535090615370587144226),(305,5050914272048220563494363479810217),(307,1008911879848984609),(310,1117024664084242571),(317,2170465435547780508135207559380998),(318,133605092352135),(319,91282754655808581957632014),(322,1026938926836236442),(326,102266125508746),(327,102266259726474),(328,1008911880251736097),(332,15906513073),(333,936843840987472008),(336,133605830647955),(342,9150666047630171045977),(348,122105197422654854925770786),(355,118761685704851),(360,69822624248208381634142346),(361,8892357563211104788625),(362,67128042189047446319950871067619409934),(366,594269858843580798572375916678),(368,1080969475564880016),(371,869282149592932502),(379,837769598330101906),(381,67705712670180088998838368),(384,86744597003439445391958033),(386,134155184201866),(388,6715326495144419672203),(389,133605831139509),(401,130873304234603045187747862),(402,2730433400723600564246),(419,864776900026572833),(422,869290946692645017),(429,16712081601),(430,136903694655641),(437,1116998273120780440),(438,11806208971939372072977),(448,14362787926),(449,123709554950301),(470,1974318),(478,14497276099),(482,117269494288329120636485649),(483,14794739153262386675778),(484,1008911880251703329),(486,824246153520562329),(494,436896997509955606),(496,31133418919791600020480025),(503,126457260597382),(504,126458200121478),(511,111225640025577860217970735),(513,972895731106586825),(515,133606300901577),(516,58034896418080613427060769),(527,19647110815764054913835025),(529,13691871370),(532,74961702814824861019668632),(536,131956428898385),(539,1026935627563204762),(543,842270998598467723),(559,8117513250619136376978),(563,8855446079355061403737),(564,1026942224498704541),(568,72543519129699226295533725),(572,1522279351851835410),(579,968389930576674995),(583,133605092925618),(587,113652751966364216383176756),(595,8782877627634299040958023794376726),(597,133605831123098),(609,120959836577951),(611,118761685377159),(615,122408203798455938494070850),(619,1040449725516931207),(627,9187505488733838868674),(628,118211795427475),(635,9187573055923462873301),(646,819754099772031030),(650,133606837543093),(665,134156593627341),(667,6752224489640446550161),(669,1860035030454779926),(670,68917073725751215135105169),(672,529893349359176874090021732504),(689,116009685147786),(692,1884387),(703,14765670539),(707,8597223194669492920498),(708,58639802117304089702383750),(718,7896026202252887867535),(720,16376553667),(721,13282160193960348811304),(722,8892357587951122882713),(723,1121529914052772018),(729,8412728721890346549408),(731,1117024664621465800),(733,1117024664621293736),(743,1504264402646474766),(746,131957301805228),(752,4169450606599229603872),(759,963870386419859479),(760,100616656593031),(763,6715331001493094449206),(770,15101198496),(782,4464634531228745654297),(783,1121529913046163637),(788,1026940026280878283),(795,9187573055373639614631),(796,1008905284121591904),(798,1121502422369714342),(801,819734300642762767),(812,14351864145614343323654),(813,1008893738108371040),(816,14942159955973048975366),(817,15089733908562725388294),(819,3449143),(820,3023169),(821,1544765462205054998),(822,3547439),(823,1121528809910419486),(824,6241738779),(825,3481873),(828,3514649),(829,3547417),(831,3383583),(834,1292563332980850710),(835,3547423),(836,111230030706492458335535158),(837,14794739135668052885538),(838,14499591248083033849922),(839,1876193),(840,788217906391629963),(843,3350823),(844,2398292928205697630240),(846,3481903),(849,1117010367815549017),(850,282270278373146871828672757766),(851,7084234306634415071249),(852,14942313105852063088706),(853,3383607),(854,170978420654112),(857,3547447),(858,711649014735487006),(864,3547457),(865,1035926881885814886),(866,8929066404872709161106),(868,990911229328965786),(869,1080944184179867760),(870,702641815480746012),(871,15052993570294320398402),(873,8412728714192892461215),(874,1116972981198831736),(875,26297162157928485549760526),(876,4169450593403546238990),(878,2951812335760220307470),(879,3514703),(881,3187027),(883,133605495554226),(884,3383639),(885,3449175),(887,3514711),(889,80273610948714),(893,34155991763778153507848224),(894,1859759),(898,102814471839882),(899,3481959),(904,10588940063894201950225),(905,11806425149669892284448),(906,72846193360509895997669536),(907,136355885244595),(909,7084261359569871495198),(910,436897544447148049),(911,12618009843415447429145),(914,222109201236019),(915,1080969473349263407),(918,1896081971361808440),(919,8929066404873044705419),(923,282280555201983913344918634514),(924,9039449580055466278944),(925,599232500034115663481835536518),(926,3383631),(928,702640711069343775),(930,9187573055923261432008),(931,100953275899622720009322576),(947,684627416971264024),(962,711654512695713825),(963,842270998531358858),(964,508942494101323793),(970,1094477526070411414),(973,8486340030308973068315),(980,255041945181136770822800809998),(994,614076899472173896322188918918),(997,819735405792378934),(999,102264380407942),(1001,864771402066083904),(1003,123708548259985),(1004,963869287847886934),(1005,1008886590141939808),(1006,4169450593402942259232),(1008,2730433392477196206094),(1010,120960037675147),(1012,157784281120800),(1014,4169450606598088638534),(1016,75264487735107721721610434),(1021,9187541523577433555138),(1023,711654513233231905),(1024,1860043276859138130),(1025,36574286124867380446691360),(1033,614091408205525448630606684354),(1044,8265105217604838694970),(1045,1008893188419747873),(1048,1085497268139065425),(1066,1026944423118971025),(1070,614086269569752754112901161119),(1086,12617969311017995788313),(1103,120960037904523),(1113,133605160050886),(1114,72846193360509896198996128),(1115,864786793550454801),(1116,864786795631353905),(1117,1504264404458881094),(1118,126456320942227),(1119,15237519568273341603914),(1120,1026942225639678146),(1121,9150233644884560453681),(1122,9150449853946866901047),(1123,463043376060961994285355622414),(1125,9150621011627119288416),(1126,14094147738),(1127,106394622792095407274688544),(1128,100617260548153),(1129,9187573055372968550579),(1130,3449209),(1132,8412692696941886718105),(1133,3383599),(1134,10551929453568162258958),(1135,299615645461932312132019552281),(1136,36574286124865180886564896),(1138,13872496542763753201752),(1139,120960708993171),(1140,34155733468806181718056982),(1141,36573843430029008950460454),(1142,1597594),(1143,837771247731761298),(1145,9187505488733100589209),(1146,9150593984536695742522),(1147,100617260548135),(1149,120959836217483),(1150,11142315338119512449038),(1151,1008911880251637793),(1153,8965991420966902775942),(1154,1013406134097330321),(1156,11437526296992653131814),(1157,118211527385238),(1158,14508844018487257410519054),(1159,120959970525322),(1161,121508920557632),(1162,8412728728487013384346),(1164,136905506832562),(1165,2398292919958622093326),(1166,968361891486441614),(1167,963850593868234838),(1168,12986944724889504055321),(1169,3514721),(1170,34155733486830477442932768),(1171,1585381974309830744),(1172,3481935),(1173,1121520015226888345),(1174,34155991687204313848086545),(1175,8892357587952599580832),(1176,2951812344557387202574),(1177,75264635322574957832405161),(1180,8855148809893817745441),(1181,1026944424931295426),(1182,55012028466727876987764790),(1184,125906967806108),(1185,878304192523108507),(1186,1802435),(1187,4464634531777360625696),(1188,36572404367797585294180384),(1189,16926990828142991851642902),(1190,1876188),(1191,8302012230850764619936),(1192,2810143),(1193,26599578080260235488083990),(1194,3088727),(1195,2547999),(1196,9150449837458353037343),(1197,1040432131183337622),(1198,125359158264002),(1199,9150593984536427307062),(1200,12654903332112488210463),(1202,9150593972441799458873),(1204,720663361889706131),(1206,136905506881720),(1208,16309330098),(1209,194068164771872),(1210,102815008735374),(1211,233651590217742),(1213,842269348257251467),(1214,14430003350),(1215,108203325431494843432378406),(1216,136905506963634),(1217,2398292928205429145614),(1218,12618009843414642122777),(1219,12359863518272464486432),(1221,8892357587952935248066),(1223,136905507012824),(1224,39881180769764110437079925278097326112),(1226,2941271),(1227,1116998823010697336),(1228,1540347081171599447),(1229,1094506665947603148),(1231,1035946124077326470),(1232,19647110820264355939139598),(1235,3481969),(1237,716158662750707862),(1238,968376734893449369),(1239,118761685803158),(1241,226503757856800),(1242,102266796662930),(1243,1121502422638190758),(1244,55616823422433217888854151),(1246,2398292928205697581070),(1247,1116976274834137143),(1249,120960373448863),(1250,788217356233130129),(1251,13872496542762075086873),(1252,13208332681419566800943),(1253,74961665682618988334882871),(1254,96718529974000387191210001),(1255,1116999922856960055),(1256,1026936177319018690),(1257,10738720915),(1258,279794095952431733781381193750),(1259,2398328961401299927062),(1261,15839494325),(1265,1013416029702013078),(1266,73449143448125039587704966),(1269,133605092835482),(1270,3449191),(1271,8412728729038313152706),(1272,118211594215559),(1273,4624936620792319960538468557439124),(1275,8412728726839155589314),(1276,9187505493132019597506),(1277,1116998273120706712),(1280,69519986919886462005698694),(1281,134156526518476),(1282,68917073721255861844885649),(1283,8892357587952331268290),(1284,720663361889640587),(1285,1042418959786412277015595376678),(1287,1013428677173059743),(1288,9150598488137598763160),(1289,8412728728488221696160),(1290,1094477526070542490),(1292,123709823721632),(1293,710652543034858720026270564384),(1295,1013397337668722827),(1296,3579082729848245190688),(1297,12987016787981636993041),(1298,1099011914909311159),(1299,133605160050838),(1300,783707158931955850),(1301,16443392154),(1302,12986944727638752886809),(1303,136905573990569),(1304,118211594494102),(1305,19647110851799450076315670),(1306,1094493471136538771),(1307,6715263390866586460175),(1308,26599578134303431016529942),(1309,702645114417717281),(1310,72846193360509894789431449),(1311,14094540954),(1312,806231205188165770),(1313,36573216069562928042557465),(1315,1013430876196315281),(1316,120960373588162),(1317,16926990841650492131688462),(1319,29319661219450040407744537),(1320,29319698144469983294652438),(1321,29319698144468883111936022),(1322,8412728726838417309849),(1323,1292586425275514912),(1324,1085491220019650705),(1325,10551803340134145040406),(1326,68009198580249099368530054),(1327,968361341327909006),(1328,13577312604388260847663),(1329,87971601817742),(1330,1585329197751697440),(1331,3579064711052293357600),(1332,4908937404823691771079825236951062),(1333,26296202859679909463449626),(1334,26599578134303431016497166),(1335,120960709206220),(1338,123709018079389),(1339,968361891486376071),(1343,123708816728209),(1344,95669055742095),(1345,4169256927072885145631),(1346,8486475169637500256450),(1347,188570606698528),(1348,194068164837408),(1349,87421510336545),(1350,914318695958003851),(1351,1094477525197996179),(1353,1950088878576943126),(1354,1121523865061089449),(1356,16309256405),(1357,1540287703315832914),(1358,10551929453568162258970),(1359,130307229155533),(1360,289712427268365160154757873716),(1361,13208413754460270772294),(1362,26599578134303431016529945),(1363,61056435924611024069853206),(1364,8264843959342521901081),(1365,1121530463808970968),(1366,58034269170230913495998497),(1368,136905507045596),(1369,9187573053174482272450),(1370,9187573048775563296952),(1372,120959836577971),(1373,16376496221),(1376,1508759207657734176),(1377,3579082725450802528270),(1378,594266230811594681704119533594),(1380,120960373448883),(1381,11437373169657520209951),(1382,16309387477),(1383,3579082729848245256224),(1384,133605831123131),(1385,4464580488581832179744),(1386,12323397936960361390094),(1387,98417029406867),(1388,9003074082841747325122),(1389,12322934004627232448586),(1390,87971601760395),(1391,4464634531777360429081),(1392,1288047087694594065),(1394,65289927304997659861041304),(1395,12987052816778589241376),(1397,1657386792527601681),(1399,8855121781696299016225),(1401,13577312603837364265008),(1402,9187573048775697686722),(1403,8929061902373466005673),(1405,111229477430235300407083097),(1407,36573216146123571549315086),(1408,64684246680382504472526987),(1409,1121523315305160857),(1410,133605830877331),(1411,188030850195478),(1412,1013428124329910414),(1413,87971601694743),(1414,73450766964290252902662348),(1416,14765604891),(1417,14764564507),(1418,72846193360509896266252482),(1420,14764630091),(1421,34155991687204313848217632),(1423,7084369463005371957271),(1424,963853891262038105),(1425,15906521293),(1426,3579082729848245190685),(1427,100957333674372041076719688),(1428,75264635345095707097440450),(1429,972895731106177177),(1430,86445280363774218103635990),(1433,824246703410585742),(1434,4169450602748791087136),(1435,1013430876934234265),(1436,133605831139541),(1438,968361341394993287),(1439,1040449725516685447),(1440,8929264569304701395113),(1441,7564079388915934544008),(1442,8153897778126350909472),(1443,1116992773347090489),(1444,648596970684858415),(1445,133605428486346),(1446,1504323232156221454),(1448,1950141653927059482),(1449,176476985540622),(1450,544988887400325145),(1451,12550783123),(1452,123615100291544634567647238),(1453,1441218405574549536),(1454,8412728729037172129949),(1455,115462278439071),(1456,102816485294234),(1457,869291496448450713),(1458,133605831155925),(1459,14765605011),(1460,1013397337870123150),(1462,14094123146),(1463,84672529981578),(1464,4169401058205691543566),(1465,869287647553724561),(1466,73450582312183234219262006),(1467,869295894964723857),(1468,869296444452053046),(1469,837756396002205711),(1470,1026936177184751770),(1472,1026940026146586778),(1473,1026938926030594183),(1475,7932973748439779303562),(1476,8966135548799832473746),(1477,118208238706835),(1478,1035946125889290383),(1479,1035946125889290374),(1480,9187573042176278667416),(1481,133605831139506),(1482,8966135551548611543186),(1483,12322888965331752443921),(1484,1441187618107924497),(1485,968376734960574611),(1486,968361341193633816),(1487,1013430876934512799),(1488,599232499111764944048062873734),(1489,15369437304),(1491,8855279415932480438384),(1492,1116998272919207993),(1494,13557293213),(1495,106114214731921),(1496,133603750527158),(1497,963870386017198219),(1498,69822624248208381566926986),(1499,8486511180284925698087),(1500,8966144552701491953818),(1501,460561452497207478587918385178),(1502,86871082655759),(1504,1657386792259166225),(1505,1008885488952279121),(1506,31133086873872682381991961),(1507,12617969311018801094687),(1508,1008923974476701785),(1509,19647073926776208520060942),(1510,26296202859679909463449614),(1511,134156727894231),(1512,1504264404458881038),(1513,864777994169081871),(1514,9150620988537844391975),(1515,8412584591307564245127),(1516,837768498281513018),(1517,102816283967647),(1518,788217906391597191),(1519,87971601784979),(1520,1035914781552861214),(1521,810742502202261534),(1522,864790096045736000),(1523,532370438769445160685529145479),(1524,7084337941660231131200),(1526,7158151948349799022735),(1527,64987511270063823201181838),(1528,1121529912643690701),(1529,1035945574924869696),(1530,87421443252359),(1531,16376365229),(1532,1013430875927601309),(1533,52594139911488624389079174),(1534,833262149740863630),(1535,8264857502583775559738),(1536,1585329197751664672),(1537,1099011912761753775),(1540,3579082722150455705617),(1541,968361891486474387),(1542,1008893188151312417),(1543,837756402579759239),(1544,788217356300238983),(1545,968370137823658119),(1549,702645114417979425),(1550,1585320401054203921),(1551,71637267540893617756922050),(1553,8929093428670369226921),(1554,1974499),(1556,55617118610871343442477204),(1557,4169401060404110942240),(1558,65289927304997658451706002),(1559,6494042137350181625991),(1560,788223404620783751),(1561,8412728724089973784721),(1562,238048629882912),(1563,4169401058205087686688),(1564,12483543070),(1566,120959970852947),(1567,8892357580805304238225),(1568,120960373448861),(1569,1117024664621359272),(1571,9150404799260976144438),(1572,810742502202245148),(1573,14765670604),(1574,1117015863091470423),(1576,5829855740962542395422),(1579,1008911876761067551),(1580,13208337187767973240879),(1581,131955691233424),(1583,1117015867252736089),(1584,4564074531561704300151951996756001),(1585,1013425378637856907),(1586,8597218685024632193218),(1589,8929061902373466046630),(1590,9150449805020680085568),(1591,941344690761965702),(1592,1085491218744606873),(1593,7932942225441410891910),(1594,1121522216330772632),(1595,10335526995),(1596,1080963972637270070),(1597,7121262966551994310710),(1598,8412728714191080497306),(1599,68917073721255315042222240),(1600,1288055334098952214),(1602,101167351849095),(1603,1008925627905581208),(1604,824246703410618515),(1606,7084252339176946802713),(1607,13909390029261233643558),(1608,1094500067199631499),(1609,824246703410593945),(1611,1008885488482263073),(1612,58639691477383589835980938),(1613,1117019159009247337),(1614,1116991675178483832),(1615,124808127209626),(1616,68917073748281861346967709),(1617,1040455772025438313),(1618,124806650757288),(1621,1288047087694561297),(1622,13872496542763753201720),(1623,133605160050823),(1625,120959836577949),(1626,1400667318371532822),(1629,8412710711340798935190),(1630,1008911880251326497),(1632,183632468164622),(1635,824246153117777944),(1637,810742502202212376),(1638,98967590600810),(1639,1026919682631098536),(1640,102266662387880),(1642,837768498281513075),(1643,8560262142083443261511),(1644,136905507012792),(1647,864778000343957537),(1648,810742502202146832),(1649,1094500068206264470),(1650,133605092892873),(1651,1504242962169978911),(1652,12322888959833321889823),(1653,11437373169657520111647),(1654,10588822941716789379103),(1655,720663361889624199),(1656,1441214007527989280),(1657,1441187618577702937),(1658,2398328957001978265617),(1659,124806113878154),(1660,842269348324434065),(1661,91282754682837882812882986),(1662,4169432570757491458065),(1663,133605428256915),(1664,788217906391629969),(1665,87421711687819),(1666,1121530463808970936),(1667,1121530462734844057),(1670,792729753094307879),(1671,292764214429433881),(1672,14362820694),(1674,2398342468351690014751),(1677,136904835883177),(1678,2398324455051685470230),(1679,75264598415572713063514265),(1680,8412728728487013326993),(1681,36574175471427282584993817),(1682,1080950778497736734),(1683,1801504180029521972),(1684,16616688747293212372292601788047179791),(1685,950361788171845811),(1686,1085491220019675281),(1687,1085491220019667089),(1688,1008911879848673313),(1689,123709823778905),(1690,8412728726288393060512),(1691,73753441132027985081565363),(1693,75264487744095128357609640),(1694,133605830877365),(1695,7969822186296535220247),(1696,1585388572453380128),(1701,878307482668359705),(1702,1360122824748253201),(1703,1441218405574565920),(1704,9150404801458388541468),(1705,10551929453568162258961),(1706,26296534905579585648459807),(1707,68917073743775511530954897),(1710,1080966725309087856),(1712,12987052816778924843040),(1714,62871559003796005113151628),(1715,38219645789869807587185672138808098838),(1717,960671696029278924051612762146),(1718,131951059804241),(1719,871584749912597875665628561425),(1720,3210026233041166532633),(1721,75264635291046463315312792),(1722,819741997224288271),(1723,837753101695328313),(1724,711652309847171095),(1725,10551929449170115747865),(1726,123157853044832),(1727,1950094375933706257),(1728,289712426013869455805281026054),(1729,15369650290),(1730,26599578134316075467399182),(1735,1013428676904624273),(1737,292759817121169425),(1738,9150404794861318774800),(1739,96723215973965195295186976),(1740,34155364430346315150655519),(1745,1080969470195408960),(1746,864770297587687439),(1751,123314123386407213708361757),(1752,1585388571379499040),(1754,16926990787607296603275286),(1755,12483739702),(1756,36573585126071831024295968),(1757,12886425664),(1759,15033909344),(1760,65289927079803932852248712),(1761,12483428368),(1762,10469466140),(1763,16644522104),(1764,206716307021912),(1765,10551929459066727030809),(1766,7748470262960195641433),(1768,44131105699797611298676765),(1769,1597626),(1770,301758769300455438),(1771,62870046285209169762017416),(1772,1504261104782893070),(1773,106394327428017445808078936),(1777,113643491624268673533354039),(1779,74960116241692341310070841),(1780,87971601719435),(1782,1121530463137374361),(1783,11275575354),(1784,1080962878159519856),(1786,9150593986187239162008),(1787,8486322008206566809616),(1788,73449401720558119835222150),(1789,824246703410520199),(1790,586850077104910489725822033942),(1791,48060594291948071934803992),(1792,7932924198398517723281),(1793,10551785333982039891993),(1794,7158178969948368552070),(1795,1094492917622554763),(1796,13023883245182758805518),(1797,16309305525),(1798,123709554925713),(1799,1080966172666880043),(1800,123157785436256),(1801,34154552733062029826506769),(1802,1508723469435715601),(1803,31131906138136776894832665),(1804,9150593953745940783137),(1805,237499880914958),(1806,8264961087019841667105),(1807,8855301930079440609313),(1809,711652310518341665),(1810,711654513232846881),(1811,9187573048773214306472),(1812,100616052662419),(1813,131953878499435),(1814,1080990361923018823),(1816,16107651184),(1817,8596691704486682099744),(1819,9187573055922724569288),(1820,6789212565475876470904),(1821,123709554942109),(1823,1292580927314640918),(1824,9187573048775898833064),(1825,616567590146598210915469172888),(1827,15436562534),(1830,1540287703248683030),(1832,34155733468821026131673119),(1834,12483493912),(1835,16108011567),(1836,4665484102188652763256395961466894),(1837,1116971880478531599),(1838,1581224),(1840,7158160953350030549130),(1841,107214867251356),(1842,14497112150),(1844,1892398),(1847,1504246260704862239),(1851,75264635367604908268863682),(1852,132507057750226),(1854,564567156582745479327149973518),(1855,11806925119050203201568),(1856,8265006121922442952737),(1857,134156593627346),(1859,1508741612518481937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33644c085870ad1 0x3ce03a801d01cb 0x1a8c03fc34500fd 0x36ec6e38e551a22) (w 0x3ee02180f3033e 0x176c00187131c61 0x184431987350d82 0x2fc2b4860b0996)) (q (w 0xd1407d8b93090a 0x371c0cf8dbb0376 0xd461c801d01e6 0x2e4a079c0431caa) (w 0x7403f8d11184a 0x1fe0218e5501e6 0x10c26580bf0d45 0x1fc0cf8dba81f7))) (q (q (w 0x169c0218dc701f6 0x1d600e807501e6 0x1d400e835701c9 0x1884240860a80ff) (w 0xaf4715805a81cb 0xa9c15e8e0e80b7 0x163c19440f38552 0x70c70840fb8ad2)) (q (w 0x2922080cdbb18ae 0x741e78a030bfe 0x34ca084c52d0786 0x1d044e88947085e) (w 0x2b641ce86110bfe 0x15c41e183d90ba6 0x2c5408441198a5a 0x14b442a811909fe)))) (q (q (q (w 0x4262b883c3003a 0x117c4a380d51b99 0x18442ff839d16fa 0x25741ec85d30cae) (w 0x24208cc5710786 0x334408484cb017e 0xd3c6dd83530692 0x7407280fb0666)) (q (w 0x30e403a807f1b8e 0x280a05fc043006a 0x175c05f8611168a 0x36fc08c83cf0ad2) (w 0x334461c81090202 0xd3c6dd83530692 0x39407d833300ea 0x10c01a807f1b8e))) (q (q (w 0x17fc625417f803a 0x5fc40185231406 0x36fc0808119079e 0xccc1a78dbb0212) (w 0xd461c807f1b8e 0xd2466885d7017e 0x15a407d807506a6 0x2fe00e804301ca)) (q (w 0x8cc2cc8c8f0c61 0xcc47188e470666 0x371c2ec895b0656 0x3444304861100fe) (w 0x10c00e80bf1726 0xccc47b841e81f7 0x67c6dd80351872 0x3ec001804300fe))))) (q (q (q (q (w 0x107c4bf84b28213 0x30d411986f10e16 0x370c15d8109065a 0x1d401a8c3910aa) (w 0xf0430485771b8e 0x67c6dd860f08ea 0xf7c07d800300fe 0x2fc5c98d111c8e)) (q (w 0x1522084c043003a 0x1bd40cc84490ce2 0x1bb437486871252 0x36fc04884b30de2) (w 0x371c72383df0212 0x2e4c688860f08ea 0x25403f801d017e 0xc02180351872))) (q (q (w 0x2c4c224410981f6 0x1bb434389290332 0x38c208cc4b30de2 0x1bd4600817f8bae) (w 0x1064728817e8303 0x19fc0cc814f0a3a 0x3ca0c1c0950302 0xcb433682330bae)) (q (w 0x200c2a483330dfe 0x36fc04881830a46 0x2e4c30486111b8e 0x67c6dd801d017e) (w 0xd461c809500fe 0x42407d80030086 0x426468863281e7 0x132c2588cc10aad)))) (q (q (q (w 0x30d437087350212 0x14b442a8dc30576 0xd461c809501e6 0x15dc3088dc700ea) (w 0x344430783c10c12 0x36ec00e80bf1726 0xc021807f033e 0x3ca0c1c0ef01f6)) (q (w 0xccc67a8dc31866 0x39401a8c390656 0x183c1e086090aee 0x67c6dd801d017e) (w 0xc0c1804300fe 0x132c084420381f6 0x1a04296855711aa 0xd461c8c8101e6))) (q (q (w 0x1824308807f1b8e 0x60c021801d017e 0x3ce10180fb0006 0x14b42ab813b0c09) (w 0x12d4374818081f7 0x3ec6df8091009a 0x42608a8d111b8e 0x34446df809114a1)) (q (w 0x370c3c48e30822b 0x112c08a8c33140e 0x36ec0c180f30212 0x1d401a8c39033e) (w 0x2e4c072807f1b8e 0xf0430485770086 0x7405f860f08ea 0x370c0df8dba80eb)))))) (q (q (q (q (q (w 0x402079cc33033e 0x3cc3024109833e 0xf0403a81af0212 0x2fc304860f0aee) (w 0xd461c807f01ca 0x67201ac01d0086 0x2f1c08286f10d0e 0x11d46e183810112)) (q (w 0x18a44a78c331696 0x15642658db7003a 0x25344a28915029e 0x39400e40438a5a) (w 0x1fe4dc821e80eb 0xccc19d8dbb1cba 0x8cc65185e6817f 0xc045827f057e))) (q (q (w 0xf6c1ef8e470bb6 0x19b437489a70966 0x18cc39a872b0e62 0x58430885ff017e) (w 0x30e41c08ad90fca 0x284421c8e311b86 0x10c5a58b6708ea 0x253c1ec87151866)) (q (w 0x746e380750c52 0x286422580351b6e 0x251448a85590996 0x27e2021c52d129a) (w 0x25144a6804317e2 0x10e00e852d0ab2 0x2fdc21c8c250ba9 0x744c0861b1562)))) (q (q (q (w 0x30e45b18e5c81cb 0x74c0e08dbb1caa 0x280c61f8dc303ae 0x194414c8439129a) (w 0xd7c06740f39b7e 0x39741cc8e55019f 0x36fc0d78101037a 0x187423a8c4a8213)) (q (w 0x39741cc80cf1caa 0xf64207840b035e 0x30fc02d8002819f 0xad425a80ef138a) (w 0x1ba462583a508ea 0x370c39a872b0d82 0x7540eb86331caa 0x30e40678dbb0676))) (q (q (w 0x33941c084d30212 0xf64205840f081a 0x25346df8db7003a 0x16e32b861113b6) (w 0x51c0248e5d06d1 0x1ba425a80ef028a 0x3b405f86330e56 0x187472a8bad02e6)) (q (w 0x397205fcdc71b6e 0x30e408081090092 0x36fc26981af017e 0x371c6db861d1caa) (w 0xd7c0b9807e817f 0x36ec61c8e5d0732 0x2fc6e181d70382 0x141423a861d1caa))))) (q (q (q (q (w 0x145c5b3851d0702 0x16c1e7842f1696 0x3cc4ed86570c22 0x36fc6db81af003a) (w 0x37a43e7405b9b8e 0x16a05fcbf500ff 0x10c01a80e500ea 0x37143c6405b835e)) (q (w 0x39545ef80be819f 0x30e40e68dc30392 0x16a05fc1af036e 0x2fc0678539128a) (w 0x16e0d780431b7e 0x1ee03d80770845 0xb6404d809705b9 0x1ec06080bb059a))) (q (q (w 0xe741cd8cd10092 0xe640808c39175a 0x740b28545035e 0x2fc0678539128a) (w 0x3061cc8dba80f7 0x33c03d8dc303ae 0x754060407b817e 0x2fc067807b1caa)) (q (w 0x2fc3028dbe817f 0x84a02dc1af00b6 0x6a4034802d13a6 0x5d41bf88ed034e) (w 0x2fe0d783870522 0x1e3c3d781b30e99 0x337c69080c18f0a 0x14b44a2894d0da6)))) (q (q (q (w 0xe3c0d78387017e 0x37a4379405b80b6 0x3ce30d8606817f 0x1f92080c3d51335) (w 0x56c29b41098a56 0x606003899e822b 0x33e20c1c00d0e09 0x6ec5e5419d83c2)) (q (w 0x80e0df841e83a7 0x2a12108c3d70509 0xef4632423d877a 0x9960038a008497) (w 0x97a135c1af18c1 0xf44238425f8ad6 0x9ce0e18c2a84df 0x6a13ac43d1bf9))) (q (q (w 0x18ac026401b8116 0x9fe1e98b82809b 0x34ea140c1bf1c25 0xf5413742858696) (w 0x6e0e6801a84df 0x15a2144c4ef195d 0xa4e264828b87d6 0xe0407784851726)) (q (w 0xd400e8a9d032e 0x23a42d1429580b6 0x334190857b0482 0x1a5c38786e508f2) (w 0x12446d786a9078e 0x3361fb85490a4e 0x2b2c319801f1b01 0x1b5a00fc05719d6))))))) (q (q (q (q (q (q (w 0x304214cc3df0112 0x300c00e42a3821e 0x9dc1e785b68563 0x176426182ab0846) (w 0x15dc3298ccf0bb6 0xdac1588287071a 0xe1c1bf8389006a 0x6b401380330016)) (q (w 0x9c67b8980804f 0xdfc143838d003a 0x6b401a84af025a 0x364515860a804f) (w 0x9e00e81ad004e 0xce5b6848b0425 0x7401380a311da 0x68a013c37f050e))) (q (q (w 0xc7417e849b018a 0x3e419f89c70266 0x1bc4359867b09b2 0x9a06cc6e90e56) (w 0xe342a0402782ea 0xd4013817506fe 0x175c6b74027895e 0x4b6269876117aa)) (q (w 0x12d40968d930ea9 0x1aac3748923063e 0x68e1d386b70d7e 0x214448984d3154d) (w 0xaec09686988557 0x68c4e58d95154e 0x4b66cb86bf1246 0x1ba4096895f0969)))) (q (q (q (w 0x25b41558d970d6e 0x4ec09c84750a46 0x147407781e503c2 0x1c40d681a916be) (w 0x7400187871502 0x9c257805b006a 0xdfc13c8387071a 0xa8c019412d82ea)) (q (w 0x23b41bf812d050e 0x9e013801d02ea 0x370a019c1611355 0x26c6df8091183a) (w 0x1afc0d28923122a 0xe9c0b0853903b2 0x43c00583a1073e 0xaca096c229044a))) (q (q (w 0x4b20d1c0a3048e 0x36dc6e3833b00b6 0x2aec2a4412d806a 0x132c3198dbf0c22) (w 0x52446a892303ca 0x3b435d86bf0286 0x33441ce829d074e 0x12bc02d812d06d2)) (q (w 0x1d408780070742 0x9c6db8dc70676 0x288c718412d806a 0x184456c85331b7e) (w 0x1aec46a895d0c66 0x2420a1c6bf1246 0x38c20ecc4cb015a 0xeac00182c50bb2))))) (q (q (q (q (w 0xf642e98143139a 0x1146e18cd1045a 0x16c0968047007e 0x36dc19d800b00ea) (w 0x9c6e381d9006a 0x50c1d34047895e 0x8bc0058bf51b86 0x50e0f28604825b)) (q (w 0x36fc61b8c030005 0x38c409684390286 0x16c4ae83d90a66 0xd46db833b0016) (w 0x4b600e8623045e 0x12cc1ef85d71c8d 0x175425781d9150e 0x36fa13cc3cf0456))) (q (q (w 0x195c291852d159e 0x3002158c01d0c46 0x1aa439242bf9512 0x4b413c82b08587) (w 0x11c311860b08ea 0x371c03a833b03b2 0x36dc257805b003a 0x2aaa023c027006a)) (q (w 0x1d630d87450a06 0x176c001805b186d 0x26042b480751c62 0x744b8861b0c16) (w 0x4b628080ac80eb 0x263c58180dd1949 0x36fc03a84cb06ba 0x186c4b88569025a)))) (q (q (q (w 0x9c00e80471302 0x3a40bf40478016 0x36dc72a833909aa 0x1d62b485db0006) (w 0x155c35b84cb0a75 0x36fc29680e5074e 0x186c305847500ea 0x3e402d801d1302)) (q (w 0x36dc0238e550672 0x182a03ac035004e 0x12d423a80dd8e72 0x3e402d801d150e) (w 0xd46db8e550672 0x9c03a86a31b8e 0x20ba023c4af008e 0x17a03ac88f0c9a))) (q (q (w 0x209a072c4d30676 0x5fe431812d8c9a 0xfd421584991541 0x12cc31985490a9a) (w 0x1afc37488d51246 0xe9c26986b70d76 0x5fc03a801d0bea 0x198c02a821683b3)) (q (w 0x10ac72386cf0b2a 0x15ec1ed83f50b2e 0x18d42a4854d0466 0x2354491831b0966) (w 0x185c17e86ab0dd2 0x251c35b86bb0d7e 0x41c0ec8219074e 0x11d424580e501fe)))))) (q (q (q (q (q (w 0xcec0bf8075003a 0x7426980dd09a6 0x371c19d804700b6 0x15601a80271b6e) (w 0x15fc311816f0475 0x251400e860b0a36 0x10c0a140dd8a5a 0x3e402f40ff83ca)) (q (w 0x11d407f8e550d46 0xcec02a8dbf01ba 0x36dc257805b1b8e 0x1560238027006a) (w 0x36fc72a8a870e3d 0x336427e88f30666 0x32441e785a9131e 0x11d4245821702e6))) (q (q (w 0x2ec44b8860b0ad2 0x11c02a89810c36 0xd46db805b003a 0x2fdc4994047804e) (w 0x260430d8e410ad2 0xb0a02ac94d003a 0x18d418e849907f6 0x1546e3833f0c3a)) (q (w 0x15242a685230856 0x1ba435986f50e56 0x1d402d871f0de2 0x3e40238dbb02fe) (w 0x135401a80271b6e 0xfe4062873681bb 0x4d4099831d130a 0x1cac33d86b30dd2)))) (q (q (q (w 0x18cc21584910e6a 0xcfc30888e11006 0x742fa8dc70c16 0x3e40bf807500b6) (w 0x11d426a80351b6e 0x37423a8919018b 0x347a06ec027003a 0xd8c02a8bb112e2)) (q (w 0x27ca07fc035003a 0x194c0c6860b1332 0xd45d881e317be 0x1ba429a801d12e2) (w 0x134c29185490dea 0x37472a80ff1b8e 0x16c01380471b76 0x50e1af8e5c820f))) (q (q (w 0x36ec06e8e55020e 0x3342083c027008e 0x14720c6c35f06b2 0x26e410f8173151a) (w 0xe5c0c683991cba 0xd400e8bb1020e 0x11c6dd81e317be 0x37601380dd1caa)) (q (w 0x7ac021c0430c09 0x11c6dd80dd1b7e 0x1acc5654027804e 0x2a9437880d906e6) (w 0x742fa80c5178e 0x30e401a8db700b6 0x3952023c62b004e 0x10c6df80470286))))) (q (q (q (q (w 0xd8472e40dd8666 0x371c26980dc820f 0x3760218dbf020e 0x186c02a80ff1ae5) (w 0x23a400140ff803a 0x397416b82cb1c62 0x30e408284d30762 0x11e19f8046820f)) (q (w 0x37407f81071b8d 0xd46db80431b7e 0xe1c01384af00b6 0x41e269880281bb) (w 0x9020a1c3af01b9 0x18bc6e1857b010e 0x18440fc86950642 0x182c72a86610d4a))) (q (q (w 0x3140108337067a 0x54400f87cd08ea 0x296c5e384b702a6 0x1ba446a8a9d11ba) (w 0x1bd437b86870d66 0x371c26985490dfe 0x36fc067814301fe 0x17d4291852d0a72)) (q (w 0x374257805b003a 0x9c61c810502fe 0x8601a83871b6e 0x18cc13080010199) (w 0x153429283c50dc6 0x18bc5e384b70a92 0x235433386eb0dea 0x33c6a986810cfe)))) (q (q (q (w 0x17d40fc81ef1b86 0x4140bf8075003a 0x11c6db400189a6 0x1546e384d3006a) (w 0xf12023c3870042 0x153404285250cb2 0x1a1c37a88dd0a92 0x54437886e90f9a)) (q (w 0x28e425a815502a6 0x18440004085820a 0x33c04284750c16 0x39540fc81ef1b86) (w 0x16c00e84d3008e 0x1d401a8db701ba 0x371c0138c3902fe 0x61c3802100aa))) (q (q (w 0x182c6a986110051 0x9c61c805b003a 0x395419f81ff1b86 0x3740008dbf03fa) (w 0x36dc01080551b8e 0x362014c035070e 0x11d451c84b502aa 0x395435180cf0052)) (q (w 0x46df81fd03ee 0x41401080551b8e 0x3741c38db71872 0x16c00e85f5006a) (w 0x18a000c027095e 0xa04718402189b2 0x370c02f84cb162a 0x25340108e5503f6)))))))) (q (q (q (q (q (q (q (w 0x3946df852d0086 0x741e084750902 0x9c61c810500b6 0x36ec01a8db70676) (w 0x10bc62540218002 0x14b428b85570053 0x12bc01084cb0122 0x843058611128e)) (q (w 0x36ec02d801d0676 0x8601a8db70002 0x34146df8c011c61 0x33cc1998e551a0e) (w 0x1ba436086f5074e 0x186c08284b50de2 0xa746684043803a 0x28bc2d48ab3061a))) (q (q (w 0x10c265896d131e 0x25c4305856908ea 0x371c4c0861b1762 0x36dc61c8dbb0042) (w 0x9c02d8035003a 0xe2465240218002 0x186c5178043871a 0x11e010801d1302)) (q (w 0x10fa02ac6fd0005 0xb046b5406382f2 0x19641d483a704ba 0x1b043438a9d02a2) (w 0x12e436b86f1011e 0x176c45788a507be 0x1fac43784750bb2 0xe3c3d181051136)))) (q (q (q (w 0x122c03186d50032 0x175c46388ae810b 0x25436b83df114a 0xc411885108ea) (w 0x1f0c4118851010a 0xd400e84cb008e 0x84000802700b6 0x2146948002811f)) (q (w 0x5441d483a7066a 0x1a1c46e838f0f46 0x2f1c51c86f10d82 0x21bc3f5889b020a) (w 0x743e1882310a2 0x4013805b006a 0x21604784750042 0x207a062ca87178d))) (q (q (w 0x3612066c0c503ce 0x336066880d17a6 0x30046bc85010f6d 0x1afc3748923096a) (w 0x1ebc3df87130d6e 0x336419980cd0f56 0x1bf461285850006 0x260402385691302)) (q (w 0x7423a808f010a 0x4013805b006a 0x9cc00140478042 0x16140228276810b) (w 0x9343c182b50666 0x10c68783a9074e 0x85c54e867f0d6e 0x146c2bf8cff029e))))) (q (q (q (q (w 0x9c3e1802100b6 0x442880351046 0x21c44ae860f0ad2 0x740238919113a) (w 0x176c042888a811f 0x22bc62585230a5a 0x442880270f86 0x11c30785691232)) (q (w 0x309404783cf003a 0x11e00e80470c1e 0x3ec02280a70071 0x16342ab850b1a42) (w 0x329410b842f049a 0x5e40bb83cf0a2e 0x146c524838d0bb6 0xab201cc5690786))) (q (q (w 0x11143198d6d1786 0x3bc25386e10e6a 0x11413b81450666 0x18ca022cbbd0c56) (w 0x31345d483230e6a 0xb8439380450bde 0xc31584af040a 0x286c4a38b2c808b)) (q (w 0x12bc2f78c4d1752 0x41409540858c56 0x251c3d7880d109a 0x210c0f387b6811f) (w 0x18ac25784d3055a 0x1f8c35482d4814f 0x1104692881f109a 0x15346008dc90922)))) (q (q (q (w 0x2c1c25b84b50a92 0xf7437886ff0e6a 0x52415a80ef0646 0x23c199896504ee) (w 0x1140208085014e 0x85c0a784190086 0x145c2bf800301da 0x16145ab8a3f1882)) (q (w 0xd437e8c250b1e 0x15a4308800100b6 0x8431180390a0a 0x18841ec8425004e) (w 0x18ac257860b0aee 0x7430783c3008e 0x10638d87aa8073 0x1b9c01c83cf1895))) (q (q (w 0x355440a4039803a 0x175c40f4045820e 0x23e40a8273010b 0x1a2c12f8723092d) (w 0x8d415b82bd11aa 0x2684340820d05fa 0x41446e8bcd1296 0xfcc022856f011e)) (q (w 0xaaa022c0950af2 0x114047c80d020a 0x11629685230c56 0x1ebc3db8a891ac1) (w 0x14b42918045014f 0x3932022c5f51cd2 0x205444180dd820a 0x1afc37489231ac2)))))) (q (q (q (q (q (w 0xe9c04740e58d6e 0x148c31580a701ca 0x16c01a801d008a 0x11d40238001004e) (w 0xe4288852d0a26 0x13c2c78276808b 0x194c28686090b5a 0xea415a8389071a)) (q (w 0x203425983df1036 0x1bd408286c10dd2 0x134c6b08aa70dfe 0xccc5d489650082) (w 0x16c01a801d008a 0x18ac0108001004e 0x144c2918475008e 0x11601c85110a5a))) (q (q (w 0x211c6f382310189 0x8a411687b91032 0x14b402283d9045e 0x12bc02d80350a6a) (w 0x11c3158001004e 0xe424084750782 0x95c1204045803a 0x32ac14c83011b6a)) (q (w 0x1d340a780090032 0x10dc4ed884d0fa6 0x9b4690844b085e 0xe342ab8a9f162a) (w 0x133c3b788430d2a 0x18ac26584d909a6 0x211441e884b020a 0x23e42383d9084a)))) (q (q (q (w 0x1acc395801f11b9 0x28e437886e90d0e 0x17d441e808f096a 0x23e0828371003a) (w 0x12e434a83df0481 0x1ba4330821b19d6 0x83406586a50d56 0x24c1d389d70d6e)) (q (w 0x320446e8a9d00ae 0x1fa402bc10506e2 0x224690874e8127 0x216c3b888570dae) (w 0x13642698093076a 0x16c2fa808f018a 0xf0402380210002 0xe4240848b08ea))) (q (q (w 0x2b12047c045003a 0x2c54690842f1622 0x132c4af8c470aae 0x12ca049c819095e) (w 0x24e3158093150e 0x175c2ed80cd0005 0x1d24140881e814f 0x311c25888550bae)) (q (w 0x18ac25780a712be 0xf7c40d880d1032 0x206440683d90126 0x9c02d8035011e) (w 0xf0402380210002 0x7401c848108ea 0x29c40d408f808a 0x16c54384b307be))))) (q (q (q (q (w 0xe423a8021004e 0x24e0008035101a 0x2241d584b116a5 0x112c40f82c50502) (w 0x21542ab8b150e92 0x24c265895f188e 0x12bc02d8035101a 0xf04023862b0002)) (q (w 0x11400e80390902 0x2c42049c08f07a6 0x1a1c0318a9d0846 0x12e404a86f10006) (w 0x11d4010805b0dae 0x23c1e780450072 0x39a2031c093020a 0x210c15688cb1aaa))) (q (q (w 0x29e269862b095e 0x176c119894b0005 0xa0445040cb8b2a 0x11ac0658bf30eb2) (w 0x12bc2cb80a70aae 0xf7c1ed84cb020a 0x176c02b8bf2814f 0x1cd43438c810006)) (q (w 0x18c1da80a70c62 0x17d450186110bfe 0x4257805b003a 0xe423a80470042) (w 0x41404783cf008a 0x175c44140638126 0x1a1c02b40a787be 0x29c42b84b90de2)))) (q (q (q (w 0x17d40318b151086 0xf04010800100b6 0x7401c848108ea 0x41404783d3008a) (w 0x11c26984cb0126 0x7c062883c80af 0x1a1c359872b11ba 0x2f1c51c86f10dd2)) (q (w 0x17d4049810500ae 0xdc4000805b003a 0xe423a80470042 0x2ef46ec8cfa803f) (w 0x176c3a1800308ae 0x1efc15f87b710aa 0x26cc39e88db0f72 0x12cc5f085d70f5e))) (q (q (w 0x17c6bc89b30dd2 0x863d784750782 0x176c2e08cfb0005 0x236c4d387bb0bca) (w 0x2c6c35b86bd0b32 0x1d0c22582c50756 0x2c5442a85570f7e 0x136426987650f6e)) (q (w 0x1ebc3de80210996 0xd400f87ab0f72 0x11c000802700b6 0x7401c84810782) (w 0xb1461a401f808a 0x2c54344881f0e42 0x12bc265895f0c5a 0x18ac6ca833b1032))))))) (q (q (q (q (q (q (w 0x1b840a78b4c8043 0xc1808c3515c2 0x4641ef881b0bb6 0x21422b82c50112) (w 0x22408c83df1036 0xcec3158d950042 0x46404a83ac8043 0x11d42eb881b07be)) (q (w 0x25415e8e0880af 0xf7c40d85db0006 0x300437a86e90966 0x205402b881f08a6) (w 0x10440e802110aa 0x11d42408045004e 0x2ea440c801d00b6 0xe41e080010c56))) (q (q (w 0xd4023801f0676 0x2074010885512be 0x12bc02d833b1032 0xe424084750782) (w 0x18ac5d48045003a 0x4023801f0082 0x2132010c035004e 0x320460080030bb2)) (q (w 0x1bc437486870dea 0x215442184d3178e 0xa02bc105108e 0x176c225884d0602) (w 0x134c4b28557162a 0x1a043758bc70996 0x1d3414c8cab1092 0x212c423810500ae)))) (q (q (q (w 0x2ea40208021101a 0x11d42408045003e 0xd400e80390782 0x18ac000802700b6) (w 0x12143054001808e 0xe9a00fc6330c22 0x235400f402180b6 0x41c080210d76)) (q (w 0x85a00fc01d006a 0x35410b402187d6 0x2c345be89d10842 0xef4262856907ca) (w 0x12145c98caf1166 0x41c08971091e 0x132c013c01d006a 0x2cfc10b401f803e))) (q (q (w 0x23644ae889f11ce 0x2e4c013856909e6 0xcec6db8811090a 0x41c089711752) (w 0xe84315801d006a 0x13240b780208073 0x862428e0719c6 0x1cb200fc039003d)) (q (w 0xa5408b86811752 0x16343d787d30992 0x194c4e1857f11ce 0x9c2658b930ad2) (w 0xe04242860b0c22 0xe1c406801d0002 0xe600f80350c56 0x3540bd8123042d))))) (q (q (q (q (w 0xe64329857f0a36 0xe46dd858d0992 0x12145c9860b0ad2 0xd40008381003e) (w 0x79c457401f803a 0x270c2eb80030f86 0xe1c42886530bb6 0x246430585691b8e)) (q (w 0xe0402d84851726 0xe600e80350002 0xe1c73f401f803e 0x200c39a8dbf0d82) (w 0x132c01c805b0c66 0x53c28d852d0a46 0x182c3088027003e 0xd40008381090a))) (q (q (w 0xcfc72a4045803a 0x1145d483871b6e 0x28fc476891911b2 0x53c24280270072) (w 0x41c08971003e 0x147200fc01d006a 0x9e2968813183e 0x292201ac1f70ab1)) (q (w 0x253438a8463093a 0x98a01cc605128a 0x116113819f06a2 0xd442d58cd91681) (w 0x3c1944047833e 0xd443158ba31c72 0x11c022400f833e 0x15e1cb800e808b)))) (q (q (q (w 0x321414682b30bb9 0x35c30d813d000a 0xd4431e832f18d6 0xe4c007804703d6) (w 0x141a02dc19f072e 0xcbc09d8411156a 0x15a44b68cd916ca 0x3c0238c23048a)) (q (w 0xd443158ba3072e 0x11c2ee405f833e 0x67c4db8397001e 0x17c30d85a080c7) (w 0x3bc3258a6880bf 0x7ac0ff892b1322 0x13b40d782330006 0x9141348a950c6e))) (q (q (w 0x16c1c98397001e 0x67c1a883870762 0x1cec06d8b80810b 0x13f4042832b1742) (w 0x9a41228a950492 0xe5c02d800f0c6e 0x2e8c1d88393070e 0x16e0cf83510c56)) (q (w 0x67c022828500ad 0x3a02dc05b070e 0xe4c1c38397008e 0x18dc03c405b80b6) (w 0x16c001806300e6 0xe4c1cb800f008e 0x11e0cf8351070e 0x3c023805f15ed)))))) (q (q (q (q (q (w 0xec41c98387072e 0x3e02d819f06a2 0x3c022839300ad 0x3e0cf835b070e) (w 0x1167128aa90eed 0x11e3b683451075 0x2a202bc6851901 0x16e4c08ab1053a)) (q (w 0x1f0a02fce1910a1 0x231440540418082 0x213419d88ae80c7 0xd1446f4073903e) (w 0x1dbc691884c80f3 0x216421884910a2 0x2f0a047c29d1561 0x1dda049c44517a2))) (q (q (w 0x1efa053c81503a6 0xcec4eb40c5812a 0x3365fe81488197 0x396484833b0d59) (w 0x1f4a076c1db1bf5 0xc8207fc17302de 0x4143dd4119996a 0x24a4673412b9036)) (q (w 0x7545448a2c827b 0x36ec6df8e551a22 0x263c199850309e2 0x7466c835b0a5a) (w 0x2f3a0a1c5af0a46 0x25720a4c95d0ae2 0xd6c2d085391282 0x50e00e81430c36)))) (q (q (q (w 0x31d45d18363073d 0x25740a4822f045a 0x1684315852d0a72 0x1dea0a4c01d0c36) (w 0x2a6c25a881b01f2 0x54e29c839e82a3 0xc3400e8e2706c2 0x248c2a48dbe82ef)) (q (w 0x5ee27e84cb0d7e 0x6362298059096d 0xccc0bd83a71b75 0x6bc14d8e8082f7) (w 0xe741cb817b033f 0x102c27e841302ee 0x5241e985230a06 0x248c5168dbe82ef))) (q (q (w 0x6320bdc3a70d7e 0x135437a8bf30dd2 0x20943e88849145a 0x5ec426883d1226) (w 0x148c2fa819f1caa 0x10342d483330286 0x389c1cb839d082a 0xf4c186861b145e)) (q (w 0x5242038d110a5a 0x50e00e8177131e 0x7400f85691a6d 0x210c0e5875482f7) (w 0x5ea0c6c3470f2e 0x263c2d4814306ae 0x524186861b02ee 0x10444b64143803a))))) (q (q (q (q (w 0x740a4814319b2 0x52622988368287 0x38ca0bbc307003d 0x10e466c8e3100f6) (w 0x23cc1b28e371b7e 0x172c28184fb0a02 0x2a451784cb1562 0x2534047801f060e)) (q (w 0x7430d85a10286 0x14740c2860480f7 0x10cc21c8e43001e 0x16ac3f8856902f6) (w 0x2ac466c84110b62 0xc1c0548a2f15ea 0x50c4a6808f003e 0x1ec00e861b0b42))) (q (q (w 0x23bc0b2839e80f7 0x2a403d836106aa 0x74047801f060e 0x4aa03dc143129a) (w 0x4ae25a84b307be 0x132c2698caf1a21 0xe1c1c78cde8287 0x6160b58c7c82f7)) (q (w 0x9ba0cfc7d70b65 0x31fc4fb8c3308de 0x166404041d994fe 0x1ecc6e886cc8103) (w 0x79e0058011002a 0x1cfa0f5c6e1088d 0xec66b41ef9866 0x2f0405785cf0b2e)))) (q (q (q (w 0x115c4d386731252 0xc3c0a2403b858a 0x16a449d40af8296 0x7e630d8a2e8297) (w 0x20fa0fec2e5003d 0x1d220ffc793036a 0x389a102c80d037e 0x6d43cf420d83f2)) (q (w 0x16ec2ae42198f7e 0x75c3b0421b9886 0x295405642279116 0x74176801e846b) (w 0x2d41868e268477 0x1dba120c96d03f2 0x9263b18777039e 0x72126c1c70f2d))) (q (q (w 0x171c4e442578f2a 0x1b6c33689ed0552 0x130a12ec2390dc2 0x106412fcdbb1226) (w 0xf7c12e8449172e 0x22dc704854a84bb 0x1f4a130c29f039a 0x9843a6809b012e)) (q (w 0x368c291878f109a 0x97c2618bad0bae 0x7c17a84190106 0x214212fc01d1b76) (w 0x15246b084cb12da 0x2f3433f83330dea 0x2b2400f426191ba 0x14cc48742639b76))))))))) (q (q (q (q (q (q (q (q (w 0x180c1828ab884d3 0x23ea137cdbb003e 0x98e131826f00d6 0x9863d7829104c1) (w 0x302412e825f1091 0xc3a6818d0106 0x14e41308be9012e 0x98c29189130a5a)) (q (w 0xbc44f5880d1082 0x212c00f8dbb05ca 0x19c035800d0106 0x98e03d8c6c84c3) (w 0x1efa120c08f0481 0x9be426875d037e 0x1a9a102c2050f55 0x211c41f874d0b4a))) (q (q (w 0x1d443ab85a484e7 0x9cc0dd81bf0e7e 0x5846778a6284e7 0x51624e814484ef) (w 0x21dc4528ae71105 0x1e0c0dd87c284f3 0x5162518144850b 0xa36114822d19a1)) (q (w 0xe7a14ac2bd0df5 0x2f2456f429997ee 0x2d4502855c8537 0x1ee40da8798816b) (w 0x6d4366429d908e 0x1f5c69a42ab8fa6 0xac66f486cc855b 0x2e5215fc4cb178d)))) (q (q (q (w 0x338c010816f02ea 0x146c3298bce82df 0x25c0d242c1890a 0x44c17342c382ba) (w 0x1d6c162884a8597 0x8f6201823c859f 0x48c08e8173042d 0x15c4242816f147e)) (q (w 0x5be0ed82c2823b 0x34020edc1df1911 0x79464942c383d2 0x7660fa81d885ab) (w 0xb5e45a898b18fd 0xb66638893b1479 0xb761ef84d3096d 0x146c20c85231585))) (q (q (w 0x36c428b42df8a42 0x1b7433f84190dea 0xb7e16f814f0332 0x21f2170c33f063d) (w 0x94402642e389b2 0x14b428e424f849e 0x3c2ed87f284a3 0x9c2428b7c85cf)) (q (w 0x9e1bc84eb09da 0x1de43b9801f1caa 0x2c5423e823c85d3 0x118c53742ed8aae) (w 0x1de42968557162a 0x1d9a177c2e90ee6 0x1dac092897b0046 0xb1e174876b058e))))) (q (q (q (q (w 0x1cbc242852d1385 0x28d400e42f982e2 0xbe41748c130ece 0xb1e0ba82c7062a) (w 0x6b217cc52d0985 0x2e7405581751452 0x131c3b340ab858e 0xba40ba81ad0156)) (q (w 0x2e6c3b340ab973a 0x2ac39f81e914ee 0xbf64f586c48157 0x69c0358069024a) (w 0x2ac0b8800d0352 0x31c370874685ff 0x684034845705fa 0x1dbc15e808300d6))) (q (q (w 0x6860d78171001a 0x1112180c00d05f9 0x106422b808b1d0e 0x1dfc3b782bd0602) (w 0xbe2180c76305de 0x684639830100e2 0x287c39f82ff03be 0x1da4055800502e2)) (q (w 0xbbc3bf82e9058e 0x52c4c740719caa 0x339449d40ab8482 0x18c41d185e68297) (w 0x123c14081ee8343 0x1de42628ae501de 0x1dbc177877f0ee6 0x2ea42ab80710eca)))) (q (q (q (w 0x7be174852d0482 0x806619838f0401 0x1dcc3bc81ef08fa 0x155c2ac80711caa) (w 0x8020f7c2e90a5a 0x1de40f782f1091e 0x155c72a80710ee6 0x7429682e90ab2)) (q (w 0x7be37e8bce80e3 0x32aa100c38700e1 0x3952140c08915aa 0x302c3b342c78402) (w 0x5ba174cd0314ee 0x32246ff416f9766 0x2dbc3b342ef9bf6 0x3c4177816f04ee))) (q (q (w 0x388c0b081af034e 0xba41d082490eee 0xe840788e230492 0x72078c777035e) (w 0xe643b7416f9726 0x2e2c3b3424981e2 0x389460d8de914ee 0x9263bb81af0492)) (q (w 0xba63bf80f9103d 0xbdc06d80df0a35 0xbbe00f852d060e 0xe62968039125d) (w 0x8062f780f50401 0x7217cc52d0a35 0x14b44a242ff8c1e 0x11d42b082fe8603)))))) (q (q (q (q (q (w 0xc161728a928607 0x1a4216dc2db16ed 0x7b43b0430d82e6 0x2f3c2438a2a861f) (w 0x132c06643118dfa 0x294c3c180990096 0x1e242298a4f0ec2 0x34c4288c9d1116)) (q (w 0xe1c648838d04da 0x4141ef84ab071e 0x644188887f025e 0xdfc54788a5113a) (w 0x1450a882316c2 0x2662ec88af0dfa 0x1f7435b85bf117d 0x35b442882c50752))) (q (q (w 0x7840f1888b0ec2 0x229443f8bb303ca 0x176450a82c1115e 0x25ec34888ab0dfa) (w 0x265a04cc0990f86 0x6fc18740cd869a 0x334428895900be 0x1f0c0d78871113a)) (q (w 0x21441c287a280bf 0x17c3c182850362 0x2640d786910f86 0x27446188ae80bf) (w 0x26615a82b30bb2 0x276123838d1939 0x414066cce310fd 0x264041802d1236)))) (q (q (q (w 0x2d8444e809d0566 0x33204cca151046 0x2340cd88dd01de 0x327435b8c310cfe) (w 0x26415a82970752 0x2d8441187c3113a 0x30c464e408d942a 0x25640df838b0ec2)) (q (w 0x1f0c5b08851011a 0x68c4cb408d870e 0x275a04cc89d17ae 0x6b415180ef1752) (w 0x2a2c41188510146 0x240c04680a30132 0xdfc5b082e500be 0x17e00e8871142a))) (q (q (w 0x72046cced11b9 0x1c00f80999206 0x2a3c00e409d801a 0x399427782ac819b) (w 0x7fc156412f895e 0xa740608cdf0522 0x1ecc156419b835e 0x30414e81af0336)) (q (w 0x67a0cdc29119be 0x6bc3d9819f9866 0x66c27c80c1053a 0x67a0d1ccdf0522) (w 0x66c27c81a303fe 0x337c060829d035e 0x3c43b7419b8522 0x67e26584b481e3))))) (q (q (q (q (w 0x68e3a181bb0e7d 0x68c0e881bf0ec9 0x78e64d88a68347 0x720ffcc510f85) (w 0xbac00e4247890a 0xa76303801c84db 0x72156c60d0039 0x186c00e42b38c02)) (q (w 0xbae240801c858b 0x72187c48b0039 0xbc400e43118c06 0xbd617a801c85e3) (w 0x72179c2f30039 0x2ac400e431393d6 0x406080801c862f 0x7218cc4f70039))) (q (q (w 0x2b3400e43239672 0xca6459801c864f 0x72195caf50039 0x2d9400e43358e8a) (w 0xcf6568801c866f 0x720b2c1650039 0xc2c00e4347972a 0xd3e30f801c8617)) (q (w 0x721a8cbb90039 0x260400e435796ea 0xd6e657801c86b3 0x721aecbcf0039) (w 0x289400e43619922 0xd9666c801c86c7 0x721b5cb890039 0x339400e406d80da)))) (q (q (q (w 0xdee671801c86df 0x721c4c96d0039 0x382c00e438b9a7a 0xe8e721801c8743) (w 0x721d2ce070039 0xa8400e43af960a 0xec654c801c8543 0x721decb4b0039)) (q (w 0x282c00e43c5961a 0xf4e5c8801c87a3 0x721ebcdf90039 0x285400e4195832a) (w 0x3ce079801c87bb 0x721f1c5a10039 0x234c00e43e9931e 0xfce28a801c87db))) (q (q (w 0x721fac9e50039 0x17d400e40c38186 0x86010801c87ef 0x72017c02f0039) (w 0x23c00e43f992e2 0x836106801c811f 0x7202dc05b0039 0x50c00e41f983f2)) (q (w 0x986130801c8287 0x72144c2890039 0x289c00e42418482 0x47608e801c87f7) (w 0x72160c2c10039 0xbb400e427d84fa 0x52e0a5801c85db 0x72055c0ab0039))))))) (q (q (q (q (q (q (w 0x36543a6401d83de 0x100e1238b6c83df 0x72203c0150139 0x91c4e1801d8ca6) (w 0xbee53b82fa8817 0x1ef2206c45314cd 0x24f2207c79d036e 0xf3c6fa441384b6)) (q (w 0x107e42a87488837 0x3ae1ec843b01d5 0x12a45d9816d00f9 0x69c07583d509ca) (w 0x14bc5fc855b16d2 0x207a03ec1df02c2 0x135452b416d9802 0x91c01444219af6))) (q (q (w 0x14e43c54029877a 0x2052213c1c9084b 0x1dac21384378a5a 0x2ddc1c98c7a884f) (w 0x10da21cc39716f2 0x109c21c8749039a 0x107e20f8814886f 0x204440c81cf0396)) (q (w 0x6dc0d9841e8877 0x1eaa20fc8111032 0x10ec406841f086e 0x96a212c425084e) (w 0x1de0d280bb00ee 0x38740d2c3991019 0x109e408881910aa 0x26c2fb818f0f95)))) (q (q (q (w 0x2c60d480b1012e 0x2c60588bf50bed 0x2c405d818b00ed 0x25c04d841280ef) (w 0xe6c286407780ee 0x109c03b8049073a 0x1eaa03bc425035e 0x10ec20f880d0872)) (q (w 0x355a03bc0770f16 0x1eac40a8d2f0202 0x20643c581b10392 0x1dc3b584251022) (w 0x205403e8e0c8163 0x20641cc880d03aa 0x2c403b876b1022 0x1eac0dd81a48177))) (q (q (w 0x1dc3b580b10176 0x1dc1cc820480ef 0x13e43148bac8163 0x20543b5855b1c76) (w 0xe6440681d703a2 0x10940d788190162 0x96a058c0770e92 0xd344dc8a5d0212)) (q (w 0xe4c1cb8b790a1a 0x20544068b3714aa 0x7340e5876b0f56 0x2c43c581c50366) (w 0x206421280770e92 0x1eaa03bc1af1022 0x11d414e40b180fa 0x62e0b08c7c8177))))) (q (q (q (q (w 0x63e4068ba9074d 0x30ca0d2c1f50a79 0x2064408846f0202 0x36da102c1f514ea) (w 0x96e29782471882 0x142c57f83cf1879 0x20441d8825b0702 0x1eac29788230ed6)) (q (w 0x1d24408881900fa 0x224058434d840a 0x1d244088819069a 0x77c0c540b1840a) (w 0xd3640c88110317 0xa0633f873d0501 0xe041ef85d71035 0x2c5418c82ec8827))) (q (q (w 0x61218cc4ed0a5e 0x107e6db88111032 0x112c1b682810d6d 0xbb42ed85570fde) (w 0xa0603b88111032 0xa042f780b71955 0x208c0588ba90a5e 0x1d241a687ab00ee)) (q (w 0x1dac0fb880d040a 0x32ca058c41f03e2 0x36dc22484190a5e 0x17bc65586831252) (w 0x206432183190826 0xd343d580771022 0x107c0f882050e92 0x17bc70a40b18162)))) (q (q (q (w 0x310420c8247088a 0x190c6db80771966 0x2c440f84570f56 0x7c41a682050e92) (w 0x155401d4281883e 0xa043418b5d0aa6 0x190c12d85ef1956 0x7c440680b1103e)) (q (w 0x8143a4841f03ee 0x1eac03b88111032 0x41c0403b869a 0x396c22a87a88163) (w 0x34fc19041f78ec2 0x43c182e501a6 0x1c2435986ef130a 0x104420a8c590e16))) (q (q (w 0x7dc23685f30b2e 0xf7c18a836910a2 0x34c1c38dc681a7 0x222c40488a517aa) (w 0xc541c082250456 0x34e2e885d70bb2 0x17142cb88310885 0x24a438389c90b02)) (q (w 0x4172831b0d5e 0x22145db888307be 0x17ca0fbc31512ca 0x1ac42cb8923124e) (w 0x81619d890911d6 0xb94102838d1b75 0x8e426985230002 0xf7c2e885d90006)))))) (q (q (q (q (q (w 0x8141c68e46840b 0x34c1cb800303ee 0xe0414b85d90bae 0x14e42e88327062a) (w 0x34e116895d0a5a 0x3094069865306b9 0x8e44e78db481a7 0xe5c3fb87b30336)) (q (w 0x17645af814f10c2 0xd1c18980ef0bae 0x14e411683151976 0x541e083c30a6a) (w 0x26d20fbc0d3077e 0xf041e182ad071a 0x66c0834205802a 0x374c1c38b5f139e))) (q (q (w 0x7dc1c082050c22 0xf041df887110b2 0x148c29c852d01a6 0xa8428d40d3862a) (w 0xc5405841f786d6 0x30940fb8717048e 0x34c18a838d17ee 0x16bc59485f28163)) (q (w 0x14d41f182970ff6 0x8b4058808f058a 0x89c42840b18ba2 0x1e340e7882c81a7) (w 0x71c3b941f7904a 0x23a0e3c83f0f26 0x2ab442c408f8a5a 0x1b32102c00b0022)))) (q (q (q (w 0x1f4a112c7db036e 0x89e6058d0314ee 0x210a115c1d50499 0x8ae078822b191a) (w 0x1f6a126ce250f6d 0x96e53b8de91716 0xa0667081cd1891 0x7363ce81cd0eb5)) (q (w 0x4400a82250f65 0x2fd43e942258016 0xa5e14f82bd1172 0x97c49885c10db1) (w 0x212c1c0825d1092 0x177c393808304fa 0x1d3422b8be90fe6 0xbe017880d0136))) (q (q (w 0xbe01782610fa5 0x5bc15080d706f5 0xb4c05e40d7868e 0x114c22a881f0e92) (w 0x9c0b740bd9032 0x97620d8c4a804f 0x2044194802701e6 0x146c0bc8357022e)) (q (w 0x91c264881901ae 0x1bfc5a88cba84bf 0x9c40a85490a6a 0xd5c3d5835b0996) (w 0x204403b817902ea 0x148c40c80d7048e 0x299a130c2c1029e 0xf6440a8435017a))))) (q (q (q (q (w 0x132c19b80270c52 0x9f41ad83e70056 0x10640bc83db06ae 0x9841de851b04be) (w 0x1dc0b7830b01ae 0xae12388191022 0x2f62a283170a1d 0x19fc35b8387031d)) (q (w 0x20542768077032e 0x13240778117017a 0xf54591856907d6 0x146c0a7802b079e) (w 0x91c4e187ab06b6 0x2f41238c4a817b 0xac1238292817b 0x15a42eb816c831f))) (q (q (w 0xec33f88150dea 0x48c3d5845f032e 0x132c05e818f01de 0xac03b800706b6) (w 0xee123851b029e 0xfec202858d07dd 0xec3e580d50992 0x91c1de851b00de)) (q (w 0x33c43f7403b8056 0x15a41c385db101a 0x300437f86c10056 0x132c40889ef102a) (w 0x36dc40c803b00ee 0x2f60158c25103e 0xac2b483e512b9 0xec40c80bd0652)))) (q (q (q (w 0x124454d402b9022 0x28c20487da8077 0x59c3e940a18142 0x3562058002817b) (w 0x1caa0b3c52f1881 0x8c42cc86351002 0x1a3c5f2889d1bce 0x8a4117822d0fb2)) (q (w 0x2f8c0828aa682db 0x5043cc81a7039e 0x37bc1bc84cb0a22 0xfa418b8367027e) (w 0x15cc361816d06ca 0x1a3c4408be50aea 0x224400f864d112a 0x8a4116835d0fb2))) (q (q (w 0xd8c40c8d8308ea 0xa342b8857707ee 0xaf4592416d845e 0x176c29187990006) (w 0xfa418b8def0996 0x8a45f285750ae6 0x22543478881045a 0x5b4448864d045e)) (q (w 0x36e4291894c82db 0x22046f78799039e 0x20643ec88910c9a 0xa341b18be5113a) (w 0x15dc1ae822f02da 0x1a3c114822d0ae2 0x4140d387b882db 0x4641f4813f0282)))))))) (q (q (q (q (q (w 0xf7c44e8ba30ef2 0xd743ec8db91ae2 0xc3cc8239039e 0x17641c783791032) (w 0x22045f2857306c6 0x8b42eb86c30d1e 0xfe4172822f0452 0x25342918d8308ea)) (q (w 0x15dc0b683f70ae2 0x8b4117894d02a6 0xfe46958d82827f 0x3c1c38cd5045e) (w 0x8a4117822d027e 0x250c2978944827f 0x4fc18088548283 0x5b655687da82a7))) (q (q (w 0x12d20c7c9550c69 0x12e41c0422992c2 0x11d407783db097e 0x8be4da801e845b) (w 0x30b20ecc13f03b1 0x18a2118c13f09ce 0x4fc49d425f827e 0xa3609f88d884c3)) (q (w 0x2572149c13f1229 0x4fc4fb42ad827e 0xbb609f89f88583 0x295218cc13f1425) (w 0x4fc0094327827e 0x2609f80088027 0x22d2194c13f15b1 0x4fc1954337827e)))) (q (q (q (w 0xd1e09f87148657 0xcd21a6c13f1181 0x4fc2344335827e 0xd8e09f88f286af) (w 0xd42054c13f0151 0x4fc4e84351827e 0xf8e09f8b7c87b3 0xd821f2c13f1865)) (q (w 0x4fc65d4361827e 0xdee09f837a87cf 0x333a0f6c13f03d9 0x4fc16943ef827e) (w 0xf1609f83c485a7 0x30fa1fcc13f1941 0x4fc73e4405827e 0x104609f8d568813))) (q (q (w 0x1b4a209c13f18fd 0x4fc42a4415827e 0x107e09f8c7c8837 0x2c52010c13f0041) (w 0x4fc11a4425827e 0x83609f820c846b 0x61202dc13f00b5 0x4fc16c4185827e)) (q (w 0xb5e09f82d685b3 0x4ba055c13f0155 0x4fc01c412f827e 0x52e09f814a8073) (w 0x1f2075c13f01d5 0x4fc0d2407d827e 0x62e09f818a834b 0x9a06bc13f01ad))))) (q (q (q (q (w 0x4fc4f74027827e 0xb8607c82e0827f 0x339a213c9651595 0xedc1da869f0dbe) (w 0x10e60a78dd4886f 0x84451f828d0789 0x214c42f8771090e 0x203c36b823903a6)) (q (w 0x20f400f823b05e2 0xecc1da8439070e 0x23f441382a70772 0x41458341d3886e) (w 0x4f4376421190a6 0x7845858b06827b 0xb6c41e423b94be 0x1d3c11d87710672))) (q (q (w 0x339c041808b0f62 0x1b7c19983b70892 0x8e42c187090dde 0x217c1da83bb0fea) (w 0x7c172831b0bae 0x8e42c1870b0d66 0x175c42f85d90fea 0x1dc211dc3bb076a)) (q (w 0x6ec3a788570836 0xa9e1d981bf0386 0x6bc0f089d50ee1 0x6b40d4874f01de) (w 0x8ec43380830116 0x215c0f4860485b7 0x2bac530844b0e9e 0x1c6415285c10bca)))) (q (q (q (w 0x1124370873d0cda 0xedc1da817505b6 0xa9611d8867057a 0x1ec404a82a703a5) (w 0xaf400f82e5054a 0x20f4431823b10ce 0x74e0bf83870fea 0x1ec43b880ad10ad)) (q (w 0x84417184cb09a6 0x214c1dc83b50966 0x3ea056caa3132a 0x91c57283fb047a) (w 0xecc2b4801f004e 0x3ee0e9840b062a 0x21bc2b482c506b9 0x22ec36d89ed1546))) (q (w 0xedc1da80fb10ae 0x8ec433885f0776 0x73c56040fb82fe 0x215c3c888bb08a6) (w 0xed4291852d0a72 0x211876e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,1425454),(4,98967590600839),(7,1581239),(9,98967590600851),(11,657604719695413264),(13,6510901100098929594213157218484241),(14,14832820399),(15,178),(16,1040456322922045590),(17,842273747377578119),(19,8338941750544317300923),(20,14765711569),(21,14429896758),(23,58035339139938382456430656),(25,87421711753366),(26,1013430876934512797),(27,8486470663287348846742),(28,132506252230816),(29,12618036868312149450837),(30,37222603098597377640277616519279640711),(32,9150449851754554531870),(33,15235244200),(34,8264852999535111446559),(35,9150422813657874776121),(38,1035928528602734689),(40,1121499123834839191),(41,1121499123901980838),(42,1859630),(43,16624574905798597462450198),(44,155185875094005305429377068496044394020887),(45,1121520566794617000),(47,74961887160650264221007992),(48,14362001441),(49,9150449853955188408377),(54,14429806731),(56,1013428126544494616),(57,9150666030035837517881),(58,1523813),(59,12214255649),(60,299615645461932312132623532057),(61,2039994),(62,68010084114049274962223256),(63,6862909458781305970822),(64,36574175471421786637598734),(66,5030631862445970881631764957560864),(70,26296165943667166837727246),(71,16711950509),(72,1008923976758403161),(73,12323433926726932578318),(76,873801144060690566),(78,13020651667),(80,67706930236360894014677025),(83,554652149332885408491537424398),(84,98968060395688),(85,1121523315909525698),(86,529874910989614185490105786423),(87,7969808679346279465096),(88,16174653495),(89,15033966688),(90,75263934278739563174346897),(91,1292599617871151129),(92,6752269527285920596103),(93,16376414291),(94,58034195383254618657792033),(95,5903674256201889136746),(96,864778000343892001),(97,118209446731926),(98,1080950779504091151),(99,1072111387911702669827462397966),(100,56831271426894235268499945912483201058),(101,4464404830053416042518),(102,102815746965651),(103,12483526684),(105,9150593972439249518625),(106,118210050646062),(107,124259243868342),(108,849263441162063704976221536281),(110,12618036865013211652127),(114,4464404830053416091680),(116,34155733468816078933450784),(117,36558070272440550529311621302948413592),(118,824246153520488583),(120,1008911879848075288),(121,16711958738),(125,126458266148919),(127,864778550032515136),(128,16107970773),(131,36574286124867380379582496),(132,123708816744587),(133,9150666050926625734753),(138,824246153520504977),(140,26297162157928486757777430),(142,8523418197380484743327),(149,103371643899066700337438802),(150,12483125315),(151,8302007728897048912017),(155,19647110820264355939172366),(158,1544775358816313375),(159,1013431426757615810),(160,1013417131025612955),(161,837743755846754393),(162,7859263322892843270280),(164,1080966171660525626),(165,1013431426623348930),(166,4169401058205423108110),(168,103371643899063401802555474),(169,15100747921),(177,58035339135439730027274273),(178,14765236371),(179,123709152518301),(182,67706930159792552986853409),(183,15168364722),(187,181),(189,102814941642785),(191,1523779),(192,126458267099283),(193,12550594707),(194,1013416581336924317),(196,557138306314228841378277933192),(197,123708078547101),(198,1008911880117420065),(199,1544801199621603384),(202,1121528264047075497),(205,105563720744993),(206,842269348257276049),(207,1540350375411466262),(208,7627097171416228316218063256559649),(209,711652313672458273),(210,1013428676434567313),(227,878307490923741217),(230,702640713821331489),(233,11677491255),(236,1013428126678753425),(237,1013410532143898771),(238,36574286196931572158627872),(241,1117024664419123305),(243,878288799226003489),(245,237499880882190),(246,1013416579323601041),(247,9150449851753615007760),(249,58035339139943329654644769),(251,8265006138415385100321),(252,16711876777),(254,51),(255,9150296712870456139806),(256,557129541675814602756499693591),(257,2398328957002448101393),(258,8265019652512937033761),(260,2089335797133173826439968242941962),(261,106113543676046),(262,136903694647468),(263,194621209395299),(264,121503618719809),(265,873792345753075846),(266,873796743799586950),(267,124804368777350),(268,8855148809891133005857),(269,9150666052578712027296),(270,1013431425616298014),(271,873791246241448070),(272,873793445264703622),(273,873797843311214726),(274,1008913529519177761),(275,64986847074673984699244608),(276,240186967199498103152007438358),(277,1008911880117485601),(278,1540347084393595031),(279,12483739794),(280,5050852369002291324229571235217554),(282,1013422079364817049),(285,16173785143),(286,1035946675981140177),(287,10846928735012546469894),(288,16711909592),(289,7158178974346951868550),(291,1761491),(292,1008924524231794712),(293,1049465171511795922),(294,8264852999535111446558),(295,824254950284402785),(296,15101149338),(298,968374535870177414),(299,102816619380886),(300,74961665925842512922214550),(301,8265109706913365500000),(302,9150593987837311991960),(303,119311240405195),(304,123709890822338),(305,7084387447167446081600),(306,8486326528306452881555),(307,1008911879848984609),(308,1099010814994759818),(309,557138004341023851702978617377),(310,12282405043),(311,8855301933380123099169),(313,72846082531392026856136735),(314,71636418373601597629653014),(315,87971601817735),(316,871584749544235018415329902624),(317,2170465435547780508135207559380998),(318,14429577351),(319,118210990121095),(320,54408008319310177917214753),(322,9150296712871999447073),(324,123709487784071),(325,124808999788679),(326,977399330331181209),(327,102266259726474),(328,1008911880251736097),(329,1013430875457847450),(330,279805884528870633537433624608),(331,475417035532276995045563179055),(332,9003002005453882687644),(333,554661820739554943554306703385),(334,16376414418),(336,15167873171),(337,788217356300263559),(341,58034195383254618657267743),(342,14832697538),(344,48362899551842422576168988),(345,16443531443),(348,122105197422654854925770786),(351,12618550275370731888671),(352,1013429227600052418),(353,1013406134097363089),(354,2040053),(355,123709487775768),(357,968380033428308121),(359,864770300876505137),(360,69822624248208381634142346),(361,1085466478256726161),(362,1013410532143874201),(363,8892344071655354024096),(364,1085491218274844825),(366,12618117938603604238358),(367,7748069404104479465486),(368,11437526309087280939033),(369,12618117929805699014681),(371,127005874454574),(372,8855256894083166822423),(373,1745107),(374,1121520016837673154),(375,15101018294),(376,12550856883),(377,12282388627),(378,12550824083),(379,837769598330101906),(380,15101214874),(381,554662123266328911722218397792),(382,64987216131165294085488786),(383,15168323762),(384,1843395),(385,11946188883),(386,1950157048633409558),(388,6715326495144419672203),(389,15168364725),(390,96218006151307),(391,1728659),(392,16443400371),(393,14430060698),(395,16712040668),(396,1013430876666159264),(401,15168364757),(402,2730433400723600564246),(403,1013429226861772953),(404,1099008066551611586),(405,136903762043074),(410,136905372623048),(411,8892344074404871291040),(414,15168348347),(419,8892344074404669964448),(422,121510599205058),(423,136904365793461),(424,112163609395354),(427,121509458231453),(428,16711958706),(429,14497276039),(430,16376414423),(432,13423034507),(433,1121515617918664857),(434,16712007864),(437,1017928976990388370),(438,11806208971939372072977),(439,14430118089),(445,14429667478),(448,14362787926),(449,123709554950301),(452,16711876792),(453,15168102581),(464,1851573),(465,75263971208255959467368600),(466,118208171524235),(470,1974318),(471,15168102547),(472,1802453),(478,14765711562),(483,14794739153262386675778),(484,1008911880251703329),(486,824246153520562329),(488,127243907094936548807204902),(489,1121515066686185624),(491,7158178969397471821958),(492,115462278545602),(494,102816619511962),(496,31133418919791600020480025),(497,115462144278682),(498,1013426478418247825),(499,995413729243398294),(500,16712007896),(502,1121528263376068787),(503,98967590625448),(504,126458200121478),(505,16174768309),(506,6899906536317224304774),(507,115),(508,8302030247998388715677),(509,14497276054),(511,111225640025577860217970735),(513,14429667466),(514,1085484072456175761),(515,1532051),(516,66498668612073973149327374),(517,118210050777247),(518,4169401058205691854880),(519,711654510145839137),(520,8302025741648572702865),(521,8302003221452083970208),(522,1013416581336924319),(525,123708078497937),(527,1013416579524960410),(528,29319661219437393809235993),(529,13691871370),(530,8892344074404938547394),(531,51512615428902368443526764086327394335),(532,74961702814824861019668632),(536,131956428898385),(559,8117513250619136376978),(563,8855446079355061403737),(579,968389930576674995),(609,120959836577951),(619,1040449725516931207),(628,118211795427475),(665,134156593627341),(689,116009685147786),(692,1884387),(703,14765670539),(708,58639802117304089702383750),(718,7896026202252887867535),(752,4169450606599229603872),(759,963870386419859479),(760,100616656593031),(770,15101198496),(796,1008905284121591904),(813,1008893738108371040),(816,14942159955973048975366),(819,3449143),(820,3023169),(821,1544765462205054998),(823,1121528809910419486),(828,3514649),(831,3383583),(838,14499591248083033849922),(846,3481903),(853,3383607),(854,170978420654112),(857,3547447),(858,711649014735487006),(864,3547457),(868,990911229328965786),(869,1080944184179867760),(874,1116972981198831736),(879,3514703),(884,3383639),(885,3449175),(889,80273610948714),(894,1859759),(899,3481959),(904,10588940063894201950225),(905,11806425149669892284448),(907,136355885244595),(910,436897544447148049),(915,1080969473349263407),(926,3383631),(973,8486340030308973068315),(994,614076899472173896322188918918),(997,819735405792378934),(999,102264380407942),(1001,864771402066083904),(1005,1008886590141939808),(1008,2730433392477196206094),(1012,157784281120800),(1014,4169450606598088638534),(1023,711654513233231905),(1044,8265105217604838694970),(1045,1008893188419747873),(1070,614086269569752754112901161119),(1103,120960037904523),(1118,126456320942227),(1125,9150621011627119288416),(1126,14094147738),(1127,106394622792095407274688544),(1130,3449209),(1133,3383599),(1134,10551929453568162258958),(1138,13872496542763753201752),(1140,34155733468806181718056982),(1141,36573843430029008950460454),(1142,1597594),(1146,9150593984536695742522),(1151,1008911880251637793),(1154,1013406134097330321),(1157,118211527385238),(1158,14508844018487257410519054),(1166,968361891486441614),(1167,963850593868234838),(1168,12986944724889504055321),(1169,3514721),(1170,34155733486830477442932768),(1172,3481935),(1174,34155991687204313848086545),(1180,8855148809893817745441),(1186,1802435),(1187,4464634531777360625696),(1188,36572404367797585294180384),(1192,2810143),(1193,26599578080260235488083990),(1195,2547999),(1199,9150593984536427307062),(1202,9150593972441799458873),(1204,720663361889706131),(1209,194068164771872),(1210,102815008735374),(1211,233651590217742),(1213,842269348257251467),(1214,14430003350),(1217,2398292928205429145614),(1218,12618009843414642122777),(1219,12359863518272464486432),(1232,19647110820264355939139598),(1235,3481969),(1238,968376734893449369),(1239,118761685803158),(1242,102266796662930),(1246,2398292928205697581070),(1247,1116976274834137143),(1249,120960373448863),(1250,788217356233130129),(1251,13872496542762075086873),(1252,13208332681419566800943),(1254,96718529974000387191210001),(1255,1116999922856960055),(1257,10738720915),(1258,279794095952431733781381193750),(1259,2398328961401299927062),(1261,15839494325),(1265,1013416029702013078),(1270,3449191),(1272,118211594215559),(1277,1116998273120706712),(1281,134156526518476),(1284,720663361889640587),(1287,1013428677173059743),(1292,123709823721632),(1296,3579082729848245190688),(1297,12987016787981636993041),(1304,118211594494102),(1305,19647110851799450076315670),(1307,6715263390866586460175),(1309,702645114417717281),(1311,14094540954),(1312,806231205188165770),(1313,36573216069562928042557465),(1315,1013430876196315281),(1316,120960373588162),(1317,16926990841650492131688462),(1321,29319698144468883111936022),(1324,1085491220019650705),(1328,13577312604388260847663),(1329,87971601817742),(1330,1585329197751697440),(1331,3579064711052293357600),(1333,26296202859679909463449626),(1334,26599578134303431016497166),(1339,968361891486376071),(1345,4169256927072885145631),(1347,188570606698528),(1348,194068164837408),(1357,1540287703315832914),(1358,10551929453568162258970),(1363,61056435924611024069853206),(1381,11437373169657520209951),(1385,4464580488581832179744),(1387,98417029406867),(1389,12322934004627232448586),(1390,87971601760395),(1395,12987052816778589241376),(1397,1657386792527601681),(1399,8855121781696299016225),(1401,13577312603837364265008),(1405,111229477430235300407083097),(1408,64684246680382504472526987),(1412,1013428124329910414),(1420,14764630091),(1421,34155991687204313848217632),(1423,7084369463005371957271),(1424,963853891262038105),(1425,15906521293),(1427,100957333674372041076719688),(1429,972895731106177177),(1433,824246703410585742),(1434,4169450602748791087136),(1438,968361341394993287),(1441,7564079388915934544008),(1443,1116992773347090489),(1444,648596970684858415),(1450,544988887400325145),(1452,123615100291544634567647238),(1453,1441218405574549536),(1455,115462278439071),(1457,869291496448450713),(1462,14094123146),(1464,4169401058205691543566),(1465,869287647553724561),(1469,837756396002205711),(1475,7932973748439779303562),(1477,118208238706835),(1478,1035946125889290383),(1479,1035946125889290374),(1483,12322888965331752443921),(1484,1441187618107924497),(1485,968376734960574611),(1486,968361341193633816),(1487,1013430876934512799),(1491,8855279415932480438384),(1492,1116998272919207993),(1495,106114214731921),(1497,963870386017198219),(1498,69822624248208381566926986),(1499,8486511180284925698087),(1501,460561452497207478587918385178),(1502,86871082655759),(1504,1657386792259166225),(1506,31133086873872682381991961),(1513,864777994169081871),(1514,9150620988537844391975),(1516,837768498281513018),(1517,102816283967647),(1518,788217906391597191),(1519,87971601784979),(1520,1035914781552861214),(1521,810742502202261534),(1523,532370438769445160685529145479),(1526,7158151948349799022735),(1527,64987511270063823201181838),(1529,1035945574924869696),(1530,87421443252359),(1531,16376365229),(1532,1013430875927601309),(1533,52594139911488624389079174),(1535,8264857502583775559738),(1536,1585329197751664672),(1541,968361891486474387),(1542,1008893188151312417),(1543,837756402579759239),(1549,702645114417979425),(1554,1974499),(1556,55617118610871343442477204),(1558,65289927304997658451706002),(1559,6494042137350181625991),(1560,788223404620783751),(1562,238048629882912),(1563,4169401058205087686688),(1564,12483543070),(1572,810742502202245148),(1573,14765670604),(1574,1117015863091470423),(1581,131955691233424),(1583,1117015867252736089),(1585,1013425378637856907),(1591,941344690761965702),(1595,10335526995),(1596,1080963972637270070),(1600,1288055334098952214),(1603,1008925627905581208),(1604,824246703410618515),(1609,824246703410593945),(1611,1008885488482263073),(1612,58639691477383589835980938),(1613,1117019159009247337),(1615,124808127209626),(1618,124806650757288),(1622,13872496542763753201720),(1630,1008911880251326497),(1635,824246153117777944),(1637,810742502202212376),(1638,98967590600810),(1647,864778000343957537),(1651,1504242962169978911),(1652,12322888959833321889823),(1656,1441214007527989280),(1662,4169432570757491458065),(1664,788217906391629969),(1665,87421711687819),(1670,792729753094307879),(1671,292764214429433881),(1672,14362820694),(1674,2398342468351690014751),(1677,136904835883177),(1678,2398324455051685470230),(1682,1080950778497736734),(1683,1801504180029521972),(1686,1085491220019675281),(1688,1008911879848673313),(1696,1585388572453380128),(1701,878307482668359705),(1702,1360122824748253201),(1703,1441218405574565920),(1704,9150404801458388541468),(1710,1080966725309087856),(1712,12987052816778924843040),(1714,62871559003796005113151628),(1715,38219645789869807587185672138808098838),(1720,3210026233041166532633),(1721,75264635291046463315312792),(1722,819741997224288271),(1723,837753101695328313),(1726,123157853044832),(1727,1950094375933706257),(1735,1013428676904624273),(1737,292759817121169425),(1739,96723215973965195295186976),(1740,34155364430346315150655519),(1745,1080969470195408960),(1746,864770297587687439),(1755,12483739702),(1756,36573585126071831024295968),(1757,12886425664),(1759,15033909344),(1760,65289927079803932852248712),(1761,12483428368),(1763,16644522104),(1765,10551929459066727030809),(1769,1597626),(1771,62870046285209169762017416),(1773,106394327428017445808078936),(1777,113643491624268673533354039),(1780,87971601719435),(1782,1121530463137374361),(1784,1080962878159519856),(1787,8486322008206566809616),(1789,824246703410520199),(1792,7932924198398517723281),(1793,10551785333982039891993),(1794,7158178969948368552070),(1796,13023883245182758805518),(1803,31131906138136776894832665),(1805,237499880914958),(1807,8855301930079440609313),(1810,711654513232846881),(1812,100616052662419),(1814,1080990361923018823),(1816,16107651184),(1823,1292580927314640918),(1827,15436562534),(1834,12483493912),(1835,16108011567),(1836,4665484102188652763256395961466894),(1837,1116971880478531599),(1840,7158160953350030549130),(1841,107214867251356),(1842,14497112150),(1844,1892398),(1847,1504246260704862239),(1851,75264635367604908268863682),(1852,132507057750226),(1857,134156593627346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ba152c3ed003d 0x20f410882a5015a 0x219c1dd83b5070e 0x5fc07d885f0476) (w 0x7a056c1d30bb6 0x2b4407812d05e2 0x44401940ad90c6 0x3b468187d281f7)) (q (w 0xf2c0ec40ed822a 0x5fe1648c2e825b 0x155a0e9c1751679 0x129412c421187ca) (w 0x6e43d7423b898a 0x68e0d1876f0e9a 0xa963d98d4b0ee5 0xd92102c0150409))) (q (q (w 0x2fea153c3a31a36 0x56c0068007022a 0x291c160411b8236 0x199c0fe831c85b7) (w 0x85403783d88637 0x28c426480db07d6 0x25f400f824706f6 0xc3e18782fe80df)) (q (w 0xd9600f82f11c61 0x7c46e08271028d 0x1d72073c0e709de 0x6dc0d988870836) (w 0x6ce3cf87bf1272 0x2db206dc0db003d 0x38c2006c0db001a 0x119c6ed40db880e)))) (q (q (q (w 0x59c4434271910e 0x6ce3df81b30386 0x321d1c10d07cd 0x8e4170400d81be) (w 0xb860a5855881bf 0xece209853f0ab5 0x198213dc0ad04f5 0x2b41e343b5815a)) (q (w 0xee6056868c876f 0x8221ddc0ad16b1 0x2b40644209815a 0x16605680588193) (w 0xdea00dc0ad0035 0xb842ae40ad9aba 0x278a1e2c4ef05c3 0x26fc54443c78246))) (q (q (w 0x148c118881f0a92 0x146c51f8127022e 0x36c123886906f6 0x70c0c8835b0996) (w 0xbc409383308463 0xb341858df087cf 0xf42b480030592 0x1d742048435018a)) (q (w 0x1c7429a802907b2 0xa3426483db07d6 0x343c3bf827f022e 0x70c118814f02d6) (w 0xe1c42688690322 0xd6c265827d110e 0x91c4f883e7103e 0xf40e987be807b))))) (q (q (q (q (w 0xb9468e403d84fa 0x44c5ed877f1c3e 0x3bc4438387109a 0x1b41ee881f015a) (w 0xf46ae80db0d96 0xc9400e8002818b 0x4a414684c107b6 0xf7406287bf0366)) (q (w 0x28fc077806d0832 0x2b436585210a36 0x2134434803d1aba 0x7606d8247070e) (w 0xc6a01ec24705f2 0x1a04276881f137e 0x65c1ad8289024e 0x6d401e814f1aba))) (q (q (w 0x59c3cf8387109a 0xf60778247003a 0x1efc0918ba705f1 0xf600e8247007a) (w 0xfec264828b004d 0x91c00e803d015a 0x644022401d90d2 0xe61808038804f)) (q (w 0x26d2013c0270499 0xc0420a403d801e 0x1b61808234808b 0x3b2056c1f302c5) (w 0x64410040c5801e 0x45e0de842081db 0x1f12094c40b17cd 0x13541f04163801e)))) (q (q (q (w 0x23fc13980c082cf 0x41471f8a9c832f 0x6d61a686c88367 0x146a0e9c31b0ded) (w 0xfc5a141f3848e 0xd62978034807f 0x1db2100c1e505b1 0x2c82118c7ad1b96)) (q (w 0x2ea11ac0910836 0x2ee4728a9b0c22 0x6ec44381ed0efd 0x21a410c826f0386) (w 0x15220f6c84d0f7e 0x1ba449184b518ee 0x1eb210cc6b70d7e 0xb7a126c8250386))) (q (q (w 0x9ce04a826f88a6 0xa3c00f837d11d9 0x273c083427f8426 0x5060a088ec820f) (w 0xefc1e08b5f0f9d 0x14e473142898426 0x894083428b928a 0x14e448f83870c22)) (q (w 0x147c189829d0a46 0xdf43e588710fb6 0x7c1fa80f30602 0xf0410b82890f9e) (w 0x3892083c213077e 0x1ac10b42138732 0x9dc1c2852101ae 0x91c00781610416)))))) (q (q (q (q (q (w 0x29dc158420b9716 0x6bc5c5820b1836 0x151412482130392 0x84e16387768417) (w 0x1f6a112cc0b05f5 0xdc45cd8bff1412 0x96c3aa424994ee 0x6bc1cc8797038a)) (q (w 0x35a12dc20b0426 0x6bc5c58289842e 0xa3e0d78a77001e 0x2f6c4f188ed170d) (w 0xa7c13f82b182ea 0x6bc1478a771736 0x9fe0d78de904b6 0xa3e3ae81c50f3d))) (q (q (w 0x316c2a8825f0779 0x2e7a12fc5df0766 0x6bc1d9825f0296 0xb5a12fc27f04b6) (w 0xa3c19b813f141e 0x82c10981af04be 0x1e4a12fc27f04b6 0x84c12f8751038a)) (q (w 0xdaa12fc27f0416 0x302c00783c30782 0x3c03e427f835e 0x96c12f827f006a) (w 0xf1c08382b0806b 0x1ac189410782ea 0x2e6c0ba81a9020e 0xd60d7825b006a)))) (q (q (q (w 0xc007840b05dd 0x1d4201ac25b006a 0x291a083c7b30372 0x1ecc27582c1043a) (w 0x15646c7821c8373 0x13ac6c741b98372 0x98416d8558843b 0x6bc0dc81b10f26)) (q (w 0x84c1cc8027043a 0x1ffa013c0350416 0xd40138c0d0a5e 0x6e621783bc8363) (w 0x6c42ac855b0582 0xd40138c0d020e 0x9e0d7820b0426 0xf1201ac4ef0705))) (q (q (w 0x6bc013803503ce 0x6bc01384ef025e 0x6bc5b98026806b 0xe5465280d6820f) (w 0xe14083800f0722 0x2f8c0db8638820f 0x103c442412f9892 0xe5c5d7812e8363)) (q (w 0xe4c0838035004e 0x23542658632820f 0x41c1cc882a825f 0x9f40524035806a) (w 0x5d437e80d6820f 0x2474033800f020e 0xd401382cb035e 0x2d8c1af8c28820f))))) (q (q (q (q (w 0x5ba009c0d10026 0xe5c009821705ee 0xe4c0838a77070e 0x24740338113001e) (w 0x9c01a82cb035e 0x85c10a816e8027 0xd62778188804f 0x26c0c681230065)) (q (w 0x9401a809b8026 0xd60d78123034e 0xd405784ef0135 0xd60128123035e) (w 0x21243ac81d71105 0x6bc01a81aa8137 0x7143c740358246 0x29da057ca3b0e9a))) (q (q (w 0x6e423940d1835e 0x48c0a583371216 0x2c009803504ce 0x99c1d980d1035e) (w 0x4c0d7803501a2 0x4b40d140358016 0xd6c00584ef0582 0x34601a80130336)) (q (w 0xf2447f803f0519 0x4c0d783bd01a2 0x9f41ad80350016 0xd5c27983c8807f) (w 0x66c1ad803f07f2 0xd601a800b0026 0x68a01fc24d1059 0x1562068ccdf03b2)))) (q (q (q (w 0x14bc28c83bf00fa 0x71c0d782e080fb 0x28ec3e941078026 0xb0409f841118c6) (w 0x2e2c01a810709ca 0x44c092807d038e 0x1f600981af034e 0x1f40b982550511)) (q (w 0x91c0d78b8b006a 0x58405e865a80fb 0x2e7427789ae820f 0x20fc3a881d100e2) (w 0xda2038c0130022 0x51c0248e010446 0x2cac251814508fe 0x2d401a801307ca))) (q (q (w 0x44c27789af035e 0x1260d784ef0aba 0x31ba05ac01103b1 0x6bc0868dc101ce) (w 0x1f4a073c4ef006a 0x43635a8017037e 0x342091c28510a1 0x4c1e480d1854a)) (q (w 0x7ca09fc07d025b 0x4fc11581610a72 0x41a096c013025a 0x6bc5c5837b074a) (w 0x4b408980350026 0xe0c0cd407d80fa 0x13bc03e8013035e 0x193465e4107825a))))))) (q (q (q (q (q (q (w 0x1f4083803f807e 0x1ac6eb407d8026 0xd5c0b6804b06de 0x7cc1898a3f0746) (w 0xd40d7816b048e 0x81447f82910792 0x1572025c07d0026 0x39940d784e907ca)) (q (w 0xaaa083c4ef095e 0x399408386b5034a 0x13bc01a8013095e 0x39c2ae41078096) (w 0x13bc08380c1021a 0x12c01a8013035e 0x346025801301a2 0x4c0cd804b016a))) (q (q (w 0x2d40c280c0816b 0x1f406880110096 0xbf2025c013035e 0x1f40d381251736) (w 0x1ac034804b035e 0x12c0d781710352 0x2c2466540b580fa 0x88c10f822103a2)) (q (w 0x102c0388017014a 0x1f40258b9b0fa6 0x5e01a8013035e 0x7ca024c0490095) (w 0x124135815f0a5e 0x4c05a87d3002e 0x12c0d78b9b006a 0x2b40d3401780fa)))) (q (q (q (w 0x8ac0c681130492 0x12c01a8013035e 0x89a01ac01700fa 0x3c4133822503aa) (w 0x12c00b8035135a 0x4e0d7801300fa 0x6bc1c28de90399 0x69c087877c802f)) (q (w 0x5c0ba81c90de6 0x6bc17a83850f3a 0x2b5c01e4017803e 0x5e00f81af002e) (w 0xe541c88baf1999 0x7040de875b0efa 0x151400b87bd0362 0xd60b2822e802f))) (q (q (w 0xf65ef827700fd 0xf417a8277017d 0x34c464b81cf0f3a 0x7c00b884b197a) (w 0x1ba00bc1af0a8a 0xedc693403d81de 0x38c07084010856 0x15342a489c70c6a)) (q (w 0x248c3958133026a 0xc7435886ab0cf2 0xcfc00f83f705ca 0xa0c001404989c6) (w 0xfa42d482ac8097 0xb9418140718482 0x1f611c89c90642 0x1e5a03fc05914a5))))) (q (q (q (q (w 0x5e402f40a58a72 0xae205ac6d5050e 0xb8c3b740bf876a 0x353c18d86ba8183) (w 0x65a070c33b01a3 0x38e0d781911a5a 0x91c16f8b7b1cd1 0xaf461a40e78322)) (q (w 0x1bfc2ed8003020f 0x114c0738d1115ce 0x371c41685d7106e 0x5942bf802681cf) (w 0xd92013c2470a72 0x39c2ed80031506 0x39e0c8803f0bae 0x3442070c10501c1))) (q (q (w 0x3bc18d412d86f6 0x4ce600806f0dee 0xcec03780ef01a1 0x3846db41358056) (w 0x39c6e381351a22 0xfe6dd8191007e 0x47c06189fb0659 0x13bc22f8a41073e)) (q (w 0x2c8c2ab802713b6 0x7cc52484d70afe 0x14b414582470052 0x8c402387e8804f) (w 0x2bac2df84448187 0x30c20d8dc308ae 0x20d461a86e10e42 0xd9404a8a83057a)))) (q (q (q (w 0x176c68880030bae 0x644145803f004e 0x2e400440279b76 0x5a4086839d030e) (w 0xe6c20f83e50a16 0x6bc3028a190706 0x66c29781650026 0xa2c0cd852f0762)) (q (w 0x9e01f8191004e 0xfa05cc4cb0421 0xa013c02705de 0x2bec31a403f9a1a) (w 0x1af446a89a7195a 0x3862cc83a70d76 0x7d41f28a190851 0x39e2a1841b03b2))) (q (q (w 0x43617c88cd0f2d 0xcba052c52d0149 0x49c026411f849e 0x4d42b480d6826b) (w 0x91c1bd82f9105a 0x1bd46b0413f829e 0x2a6c14c86e90a46 0x2db41c584750622)) (q (w 0x20cc0a78569003e 0x1409f8d1109a6 0x4f454d4145809a 0x233428e84750832) (w 0x53c26981450a72 0x20cc09f8d1107be 0x1b8209ec5d90006 0x10643a58ce71afe)))))) (q (q (q (q (q (w 0xe428e80c303f6 0xc09e882d0a5a 0xf7c0a781910bb2 0x20cc41d813f1a22) (w 0x64c5294039804e 0x4f62698453029a 0x195c0a2c4331405 0x147400f81478622)) (q (w 0x4f441682f90a5a 0x53c1ef8039106e 0x20ec09f8d111066 0x8646a74039804e) (w 0x20b20a5c10509a6 0x344441d814b05de 0x20ec09f80391016 0xdea01cc14f004e))) (q (q (w 0xc44134413f826a 0x1e7400f8b6d0a72 0x19340a7804d000a 0x364c6e1414b82aa) (w 0x2946df879d14b2 0x17640018dc70296 0x52e1ba81550c9a 0x1e6c3cf83df0279)) (q (w 0x64c114413d8322 0x8fa0a6cb7108a6 0xe9c67485830686 0x83c36089290e0e) (w 0x1c0434a86f10dda 0x38b41dd83b51536 0x5640a687e31142 0x147423a841902ae)))) (q (q (q (w 0x344409e8539119a 0x13409f81430032 0x6618a8155029e 0xc6407081f11aed) (w 0x33c7238e311b7e 0x294175851d014a 0x53c6e38019021a 0x9c0a581550c9a)) (q (w 0x4b200cc03907ee 0x1e2c4eb80ef020a 0x14e401a40a59aa2 0x38663c8ae6806b) (w 0xdcc00c80350149 0x660a7803902aa 0x1d6201cc4611259 0x296441877b0836))) (q (q (w 0x43617f857f0429 0x4d4086852d1059 0x4362b48247024e 0xab4093c3db0811) (w 0x2540868a310992 0x64414585d90006 0x117a096c2471076 0x20b409ec52d03b2)) (q (w 0x269c5e0874b04de 0x4fe0c881990d06 0x1064073840d1059 0x132c1ec8c0f07b6) (w 0xfec5188b8f0992 0x15a4086832306f6 0x166409f80890e96 0x91c0c0812d106e))))) (q (q (q (q (w 0x20cc41d81910516 0x59c2f8876c821b 0x30a096c833009a 0x2f64096882d02a6) (w 0x1d2c2cb85f30ba2 0x24346a6857d056a 0x20d41c585c90b8a 0x24a4737844b0ad2)) (q (w 0x1a0434189ed0d3a 0xc04a81990fc2 0xf7c41d81910bb2 0x30e419810d1a22) (w 0x4b62f085bf0819 0x395209fc04d0286 0x4fc41681531486 0x20dc2cc8bbb106a))) (q (q (w 0x43468883df0186 0x30e0c8883b1066 0x28c42648523024d 0x1340a181350a92) (w 0x296422f410d848e 0x1d6c0868dbf0a5a 0x1bd46e38d150576 0x19340c881990cfe)) (q (w 0x60412385d90006 0x49e2ec8003012a 0x54c2918d611b7d 0x106472a84750a2e) (w 0x8d46748bc51536 0xaec3ad8dc71c8e 0x24a435b86f50752 0x1a04341867f0dd6)))) (q (q (q (w 0x64414580270332 0x34442ec80030c9a 0x17640018127012a 0x49e01380190186) (w 0x36fc472852d0171 0xd74191810d0c22 0x2ea05cce470ad2 0x1d6c05c8d11046a)) (q (w 0x1bac4d386f51782 0x1a04341867f11aa 0x2e672385690332 0x2ee085814303b9) (w 0x184405d813d1b7d 0x15a4145824706ba 0x2ee1b288bd1b8e 0x54c6df845300b1))) (q (q (w 0xf7c4a980f71caa 0x1d6c05d8d11046a 0x78c3ef80b90112 0x49c6e38e4706ca) (w 0x6401380c30c9a 0x1660c883f70516 0x134c16e8c011141 0xcec5358d108113)) (q (w 0x7c6db80d705ca 0x6402c85691b8e 0x4d408f4019804e 0x34442698a9a80b3) (w 0x14e446681f308ea 0x6600c8dba8173 0x1c6432b86110341 0x1b6c39e85cb11aa)))))))) (q (q (q (q (q (q (q (w 0x36fa05dc4430fda 0x2ea061c0190386 0x16641ef85170832 0x7b4225812305d6) (w 0x6bc302815301ce 0x66c297801300c2 0x66c29780e31b86 0x6440618141014a)) (q (w 0x640df81bb0386 0x1ec00ccdbb004e 0x29615e89bc804f 0x39da05dc32b00e1) (w 0x30e12382c50656 0xb14195824b0c7d 0x286423940e3848e 0x5c44240e78ab6))) (q (q (w 0xe4c00682f6802f 0xb8a006c00f003e 0x1acc06f400f831e 0x148c46740df8de2) (w 0x8408e81131896 0x8606b82470ad2 0x1fa07bcde90d95 0x11d40a8410d87be)) (q (w 0x47e1228002823b 0xa051c0a30005 0x27c0014123850e 0x49e1578002813f) (w 0xa09acc310005 0x326400141298252 0x4fe5f68002827b 0x9920a0c9050005)))) (q (q (q (w 0xa7c2c4414b853e 0x54e4bd8002829b 0xa0aac29f07ad 0x67400141579a02) (w 0x8e011800282b3 0xa0b2c9c50005 0xb0c00141698546 0x17e02f800282db)) (q (w 0xa0b8ce050005 0x5fc00140a18142 0x46e14f811a82ff 0xa0c0cbdd0005) (w 0x16400140b5816a 0xe186800280b3 0x6a2030c01300c1 0x4c0d781a70b3a))) (q (q (w 0x18401d80c8830b 0x1ba44918c010a8e 0x18d439587330e7a 0xf4435d403b8b32) (w 0xc5403188250e26 0x8e441d8599001a 0x10c449687548193 0x1ddc62f800e830f)) (q (w 0x134c086400f90e6 0x6340ad8968831f 0x3065f980c082b7 0x20dc3a5859919f9) (w 0x7845d941919066 0x65e07488368327 0x99a0cec2bd0bc5 0x27c0d780a102b6))))) (q (q (q (q (w 0x248c0a48ae6813f 0x35c1c08de30e66 0x209472385690b32 0x1ec18a8dc7106e) (w 0x1bdc0104149801a 0xc5403780ef0636 0x39a40a4402180f6 0xc541774149905a)) (q (w 0x65a0a4c14902b7 0x1eb4419802111ea 0xc5400c80630192 0x3441288370292) (w 0x350418b4063905a 0x2cd435f85cb1246 0x209403180c999e2 0x20b40a48837001a))) (q (q (w 0xc5401a406382b6 0x3403181f7006b 0x115c2e1844480c7 0x5266a68aeb0116) (w 0x2b4a031c15b00c5 0x78c00b80d70122 0x36ec6e3864d0676 0x3403183150ad2)) (q (w 0x288c0b28dc281af 0x35c449180ef1caa 0x38c41d386bf01a2 0x841c0801f05ca) (w 0xc540068dbb0676 0x5c010809101d2 0x38c43268c390676 0x35c6dd8dc71b7e)))) (q (q (q (w 0x86031800d0032 0x1ebc3db80c90f7d 0x8603d802080c7 0x82068c00d1b75) (w 0x6461c402182b6 0xeb401040d7801a 0x56e11c80e48043 0xb9401080d11c8e)) (q (w 0xc1c14c4021803e 0x251c6dc86110a46 0x686068833b001a 0x3bc08980491ca9) (w 0x33c03a80d700de 0x2440d04075806a 0xd401080750702 0x371c18a801f1b7e))) (q (q (w 0xd432681f68043 0xbbc0108017001a 0x1e5a00bc07b062a 0x8613387db1a06) (w 0x9a01acb330455 0x592013cc39001a 0x31c0f540758222 0xccc094808482cb)) (q (w 0xb9c428810b00b2 0x9c00b800d101a 0x98c03f405980f6 0x212402c8d1117e6) (w 0x1f444068da305ce 0xfdc00b800d104a 0x1fe00b8db680b3 0x395401c80751b85)))))) (q (q (q (q (q (w 0x371c22980790b32 0x2c09e83331c8e 0x9c0858005000e 0x1ec734807f00b2) (w 0x16600b802a8073 0x91c01d8333006d 0x3442487d10286 0x4940068da310a2)) (q (w 0xccc07440758216 0x91c1fd80370996 0xfdc02c8075024a 0x1d603d8039004e) (w 0x206c08680c912bd 0x203440587c918f2 0xe41fb8017001a 0x214203cc0751a22))) (q (q (w 0x1f446d18849031e 0xa52094c00d104a 0x20ec41488330b32 0x317c5fa8e5a8287) (w 0x16643f5418f89a6 0x5940c7810d052a 0x114c15e812107be 0x9e408386fe821b)) (q (w 0x4a42298143021a 0x344401c83f70216 0x1ec013807900ea 0x1e6092806e80eb) (w 0x16603a802700b2 0x1d2a086c0970359 0x20c04581ab03c2 0x11c57386ff018e)))) (q (q (q (w 0x344441d8829032e 0x1fc2298027057a 0x4a601c805901a2 0x2ed404181730359) (w 0xbcc37f8333018e 0x4573886501d2 0x34446e3864d0122 0x1fc2298027057a)) (q (w 0xe403a805901a2 0x313461b40758252 0x9c03f80750222 0xe406880591a22) (w 0x43201cce3100f6 0xe46df405982e6 0xf541e580ea8073 0x39c5fc855b05aa))) (q (q (w 0x1d60ef852f02c2 0xe2048c5010481 0x5cc0b140c785de 0x39e0a0816d0242) (w 0x11c03681090279 0x34441d81910666 0x31c2b483af01ce 0x2e62023c039004e)) (q (w 0x326c1678bc10cd2 0x343268dc3019e 0xc13b816280db 0x11a075c1df019f) (w 0x3ac07380d100da 0x9c0638569075e 0x38c401c83010072 0x4840c0404780f6))))) (q (q (q (q (w 0x77c0ed80ce80db 0x33e1728358818f 0x38a46f48dfb02c5 0x1ac5a440e783d2) (w 0x58453182770a3a 0x11a075c1df0a5e 0x19c16840479cae 0x4260f282d51666)) (q (w 0x10bc18c885d0aad 0xc446258517079e 0x39c13680750532 0x7c080852d00f2) (w 0x1fc01c800d01ae 0xe66e9807b008e 0xd2023c65b02ad 0x52c0b180971a06))) (q (q (w 0x346fd810b008e 0xe403b80d7035e 0xa5c0404035802e 0x2ccc0ae8083013e) (w 0x26c2188c89079a 0x340c6826701a6 0xe403b8061035e 0xd606b8035002e)) (q (w 0xe403b80d701ce 0xa840b14047802e 0x28ec08882d515ba 0x1b42b480c701a2) (w 0x35c00b8077035e 0x395c02380350072 0x4546818162806b 0x1b67148162808f)))) (q (q (q (w 0x8ac6498b3300ce 0x6bc6fd8047001a 0x5c01c807701ae 0xe403b80d701ce) (w 0x3ec1334047802e 0xe403b800d031a 0x1e602380d7002e 0x165413082b317ed)) (q (w 0xcc40c4821b09fe 0x94c01880250012 0x19c5a483530692 0x44416a8b330212) (w 0xd403c8e69035e 0xe400b807701ae 0x1d40574009808e 0xe403b800d0ede))) (q (q (w 0x3ac51d4025802e 0x1e47348009004a 0xe406b8035008e 0x6bc6fd80f68013) (w 0x3400c87bf01b6 0x9600b803900ee 0x4440e580330f3d 0x21340128aef0eba)) (q (w 0x1dc00680190f7e 0x1ec00480170072 0x660ea80208013 0x8651d80af0edd) (w 0xca012c28b0011 0x75405e80f1198e 0x54008800b10b2 0x240128301107e))))))) (q (q (q (q (q (q (w 0x3401c801700ee 0x2e047866e8013 0x1645ef804d0da9 0x4608881e117ea) (w 0x4440f0805900d9 0xaec22a8164802b 0x1ac0da40258116 0xd1c2ac827702c6)) (q (w 0x58408d8a630ab6 0x9c00481df0a5e 0xce1d680088063 0x3fc01883cd04cd) (w 0x3140d7800d04ee 0xc6013801700ee 0x5841e6801901e1 0x660be81af04ee))) (q (q (w 0x2e2010c2010041 0x36fc7238345150e 0x346dd8e551b8e 0x9c03f8161079a) (w 0x2fbc11d825c806b 0xfec1238037171a 0xde013807f024a 0xa6200acbf50029)) (q (w 0x2d5414d85230c22 0x370c0088e55001a 0x1341ef8121004a 0x371c6df8e470716) (w 0x341d68c251b76 0xd4013807f0012 0x4ba008c0371a22 0xa6435d84250c22)))) (q (q (q (w 0x14b41c5836d0762 0x39546dd8dc7068a 0x8041d68c251b86 0x1fc006818b01ce) (w 0x175c0048011004e 0x6401840118012 0x9c0d78e29001a 0x44019801700ee)) (q (w 0x63400a822a8033 0x1dc013800d0032 0x8200ac0170022 0x3400a818b01ce) (w 0x4403b80270012 0x266e9807b002e 0xe1c004400d86e2 0x561c780088023))) (q (q (w 0x2200bc0990011 0x5ac004401982f2 0x960ba80088043 0x22013c3790011) (w 0xdfc004403182be 0xd617880088067 0x2201bc04b0011 0xddc00440398246)) (q (w 0x12e1c68008808f 0x22026c33d0011 0xd3c0044059819a 0x1b66be800880cf) (w 0x2203ac14d0011 0x54c0044079913e 0x1fe0aa800880f7 0x22047c9c30011))))) (q (q (q (q (w 0x130c00440998306 0x2be0ac8008813f 0x22022c0450011 0x2d7c00440b987e6) (w 0x8e0118008817b 0x22029c0530011 0x95c004405180a2 0x3600680d8818b)) (q (w 0x22021c0430011 0x3b400440c782f6 0x27604e8008819b 0x2202fc05f0011) (w 0x2b400440d197b6 0x34e0b88008815b 0x2206ac0d50011 0x90c004402f805e))) (q (q (w 0x3664ba800881af 0x2200ec01d0011 0x5c1874009816a 0x11c00f40b581a6) (w 0x11e023835881a7 0x15fa06dc0270805 0x91c1ae80db0ca6 0x6ca06dc01f0ad2)) (q (w 0x22941ef8adb1632 0x1bd453280890a46 0x19fc03986eb1252 0x2a7453586810d06) (w 0xf7c0964089820a 0x206c40e895f0b32 0x39e1c0881f1046 0x349402084d30075)))) (q (q (q (w 0x1efc3d287bb0f86 0x368c5f98a668077 0x134c55380cb0832 0x224082814f00be) (w 0x7c17280e70076 0x414065403b8702 0x20543db888b1086 0xe0400f82e50076)) (q (w 0x17e0a2851c8077 0x1bd42a48523062e 0x834265812b0dd2 0x3cc23a82c50096) (w 0x20c01f40898ad2 0xf7c2658a6d0232 0x220c1068195020a 0x12c03688150f6e))) (q (q (w 0x3cc23a80270112 0x36c1c080110076 0x15a40bb801f05ca 0x66a01dc0d307ee) (w 0xec008803f802a 0xd601a801e8077 0x47c029403b8076 0x374452406d86aa)) (q (w 0x4ac4af84d30f86 0xeb401d40898702 0xfbc1a580528077 0xde0368037024e) (w 0x134c62f81690011 0x19aa029c02501aa 0x3645d4815101de 0x5c23a80a302d2)))))) (q (q (q (q (q (w 0x9406a838116da 0x353c6b3406d85ca 0x3bc05782190862 0x1403d8bb30012) (w 0x441d680e700da 0x9404e8053003e 0x2601d80d50702 0x232c0c380af001d)) (q (w 0x25941ef83ad110e 0x220c059888b1086 0x3541c08009102a 0xe6414040098076) (w 0x4fc3ed821f0442 0x6a44e980a30142 0x240d7800302ae 0xb8a004c03b004a))) (q (q (w 0x2b432d400f801a 0x2601a800880a7 0x2ecc09d81390711 0x7c00b807b0006) (w 0xe01d800901aa 0x11c0bf81350151 0x5a40088015040e 0x3645b685630352)) (q (w 0x9400280670146 0x242b48003003e 0x398406c40038076 0x35a01bc039006e) (w 0xdc068805100f6 0xec00480030046 0x14a4175851a8007 0x8e12382f88013)))) (q (q (q (w 0x280a01bc0390169 0xbe403c8717075a 0x16401982150a5a 0xde2b48003006e) (w 0xeb401cc05f0cad 0xcc38b803b8a5a 0xdc0028b6d01a6 0x8452040378006)) (q (w 0x9c00f40198032 0xd6201bc0370043 0x154162803b004e 0x2142001c0370006) (w 0x79402240378182 0xe73480028077 0x146a023c4271029 0x224023405184c2))) (q (q (w 0x11e1c086670dd6 0x2b9a02ac07d0971 0x254416e40599b46 0x674449405f9902) (w 0x2d22036c56b0ada 0xb60d481a7005a 0xc0d4809700e9 0x78404b8b0080f3)) (q (w 0x1d6001807900ea 0x25c0d681930351 0xbe017884c80f3 0x1daa02ac3df00a9) (w 0x292c72c881502ce 0x1f0c006898480f7 0x1d943db87ab17c2 0x203470b8848801b))))) (q (q (q (q (w 0x3a203ec76f0f5e 0x45a04bc7b703fe 0x286421876f1b46 0x1a0415e831b103d) (w 0xc04a8c811342 0xce402a877a8147 0x27b437586670006 0x1dac0b3881a80ab)) (q (w 0x32043408055102a 0x37c01b40558006 0x2ea201bc76f1092 0x121c18e8c2d0656) (w 0x7c0bb809d05ca 0x1a0433380f5015b 0x1dbc40687af1c06 0x175c05040af8006))) (q (q (w 0xc3d780af0702 0x33c19040a18792 0x212403e82391752 0x1a0433380a10ad2) (w 0x20343b78e0301ea 0x1f61e480030f5e 0x7415e80c9014d 0x28600180950186)) (q (w 0x2ea42eb803d0145 0x7f44ea40a78142 0x2b2c389881e815f 0x10e021805a8167) (w 0x16e16282a71ae6 0x16c19985d70165 0x28a059c3810006 0x1adc0598ba90bae)))) (q (q (q (w 0x1a0433f82e50cce 0xc640800102ee 0xf2405385ef0702 0x26418440a780fa) (w 0x2b204cc37b0806 0x2b60018c8112ae 0x2b4077824704b1 0x28405385690646)) (q (w 0x28601583c900fa 0x15400082e500f5 0x17bc1c08003012a 0x1f41e480a70142) (w 0x18c04b801c80ab 0xce41e480030bae 0x1543b2807d0f56 0xce4356831e80c7))) (q (q (w 0x38c12c407b8eca 0xe84191801f090e 0x1ec07780978ad2 0xc03187bb0472) (w 0x15403e87ab0792 0x19bc2eb800c80c7 0x17bc05787bf0162 0x1d943d580630702)) (q (w 0xfdc1e4807d00aa 0x334056400d8006 0xf4a02ac00d0056 0xa4c5d48475057e) (w 0x643758a4b0a36 0x434082e50a5a 0x20343b78bd31c06 0x17bc1c0800d0006))))))))) (q (q (q (q (q (q (q (w 0x9d4176406380aa 0x14b41c483170996 0x2545258333168e 0x1ee001800105ca) (w 0x208c23a819f07a5 0x6405b851b0526 0x1bac03d876b0a5a 0xc64080010d02)) (q (w 0x17bc1c0800d00c6 0x26202ac0c700aa 0x3a031c01f0032 0x2c3e185d717c2) (w 0xe042f780af0f7e 0x1d9400183f700c6 0x1543d780c70f56 0x395a005c035001a))) (q (q (w 0x30c006c0030176 0x740998084801f 0x210c42884e30026 0x1243c740558ede) (w 0x175c04b801501de 0x3c5d4885100aa 0x20343b788450026 0xccc02d400f9086)) (q (w 0x5dc35982e5063a 0x210c49086ff0002 0x1c03f40558ede 0x99c0188079030a) (w 0x1bc2003c0030456 0x8e44c28001060a 0x368c2eb884917e6 0xc005800700aa)))) (q (q (q (w 0x3c1c08b1f101a 0x16202ac76f1086 0x175c428884303a6 0x2ea44288037000e) (w 0x3c1c08b1f00aa 0x3e40680030016 0x9841948433013d 0xb1405584fd05da)) (q (w 0x90202ac0031cae 0xb14296853305da 0x3c005805500c7 0xde01b838080ab) (w 0x1bb2011c0250045 0x369425a845712ee 0x7a420c84750e9a 0x94022825105f2))) (q (q (w 0x2c7c26c8003109a 0x1dbc00580230702 0x11602a8851001e 0x1142eb8023006d) (w 0x2034007805510a2 0x312007c00b0006 0x148c04f4037804a 0x3e01a800e808b)) (q (w 0x1ddc40a80f9015d 0x248c1388a6500ab 0x280c1d385230d7e 0xccc1b381f9190e) (w 0xc162817700b6 0x340038381001e 0x106404f400d8016 0xff41dc86d1164e))))) (q (q (q (q (w 0x2c6c291842d092a 0x114c4928a611802 0x1adc39e82bd095e 0x269c03686bf1246) (w 0x1b600987130d7a 0x1ddc40a803d015d 0x15e403680030026 0x2ea4001800f0016)) (q (w 0xc72b801d001a 0x1560748054807b 0x224c00a80490f3d 0x221c3bf82e9115e) (w 0x1c62f8055103e 0x345d4803d0702 0x36007800b0006 0x7e42658a8702a1))) (q (q (w 0x3cc199836708ea 0x2e4612838100b6 0x175c00780c3000e 0x3201ec00b001a) (w 0x194c04740498bae 0x7c0bb848706ba 0x2c02480558ad2 0x41728d708093)) (q (w 0x1e0c0ad877a80b7 0x4172800300b6 0x12400385d70702 0x2c007800d007a) (w 0x1ba408e8e8280b7 0x2d5435b86110a46 0x208c2eb83a7128e 0x3c02d876b102a)))) (q (q (q (w 0x317c1c08ba9001a 0x2c0248007007a 0xb142968038800f 0x18c003800b004a) (w 0x51c000400d800e 0x14b412882f90702 0x2c01280070046 0x2ecc03580d88003)) (q (w 0x109428583cf0846 0x24011852d04a2 0x2c0068001004a 0x60088035000e) (w 0x1e428805f1091 0x35d415e8c790101 0x2054411881f1036 0x134c4744009901a))) (q (q (w 0x2f52005c381020a 0x14d4021400d8676 0x1c416283631bda 0xcd2007c00102ee) (w 0x2c4079820d0a06 0xe02011c0670002 0xe6077810506f6 0x7401ec2730005)) (q (w 0x395c001401d848e 0x15a4011800f0087 0x3240014023801e 0x12640f8815101a) (w 0xcd428185af07d1 0x12402dc00101e6 0x8e011800f0ad2 0xc00582470079)))))) (q (q (q (q (q (w 0x2e421884d10a2 0xc6cc80730145 0x741c0803d820a 0x4140378380803b) (w 0x259415e8a3301de 0x7c172801d110e 0x2e011800b0006 0x207c15e897301c1)) (q (w 0x2034001802b0702 0x2c0118823102a 0x7615e8a328017 0xe2005c5d70015) (w 0xc02b8027804e 0xc424823905ca 0x15c0068a4a8073 0xb94001800d812a))) (q (q (w 0x5bc013856902de 0x15a40b780390ad2 0x210a013c00b0046 0x1e0828003000e) (w 0xc00f82e50019 0xe04003800d820a 0x1e011800b004e 0x822013ca870111)) (q (w 0xadc20e86b716b6 0x66409b87e10cfe 0x359201cc817029e 0xf8c290806b00ca) (w 0xe4169804996da 0xb7c22584550e92 0x2034000802708ea 0x241ef8d75103a)))) (q (q (q (w 0x208c40a805f01fa 0xc005881b0046 0x5dc003802b0702 0x1741044039803e) (w 0x30d40cc8449056e 0x11c37886810db6 0x11e1c083df0112 0x1f84486841d017d)) (q (w 0x15c0a7804880af 0x112c22a874905a6 0x9ec023847505be 0x411b80390682) (w 0x207440688170f92 0x40c1ef80091aea 0x208c40a805f01fa 0xc005881b0046))) (q (q (w 0x5dc003802b0702 0xa7201cc01f05ca 0x10142f98e790c9e 0x1d2423a859705a6) (w 0x2034101802711d6 0xf7c4af8823102a 0x8c004804d1036 0xc003802b0702)) (q (w 0x7c0bb800b0ad2 0x171422440098072 0x1a7c4f686df0b06 0xd0413d82a90d36) (w 0x205c01c80090686 0xf7c6ba881d101a 0x205402f80fd0206 0x2c40d80231046))))) (q (q (q (q (w 0x1c01583810006 0x1efc077801c800f 0x1eac00185d700de 0x3a42eb87be8013) (w 0x241c084d30006 0x56c3dd400985ca 0xc00f82e50012 0x1f0c02087af0f56)) (q (w 0xd401180070f6e 0x14040554007807e 0xa42ab40098002 0x2e296800109de) (w 0x2c1c0871111b9 0x1d342eb8087109a 0x106c001880d1096 0x386a00ec0070002))) (q (q (w 0x1d2461a841908ae 0xf440f872704a2 0xe042eb8bbd0032 0x106c00f80030016) (w 0x7400380090002 0x91c11e85568013 0xe02005c00109de 0x8e4043800b011a)) (q (w 0x2034424874d0a5a 0x106c00f82e50006 0x7600380090002 0x72011c0910001) (w 0x240058381001a 0x2e003852d0046 0xc1ff85c10149 0xc4400c8050801b)))) (q (q (q (w 0x109419384ff0a66 0x35fc390800d103e 0x1d2451b88231036 0x134011800b103a) (w 0x106c00f80030a5a 0x1c00485690002 0x5243df4009803a 0x236c39e89a70bae)) (q (w 0x8e435b86bd0f76 0xaec3e18949139a 0x106c29687430046 0x243d787ab0f7a) (w 0x4001801f05ca 0x1e01a803f000e 0x24c2a584190089 0x2608386e10dfe))) (q (q (w 0x118402c8da51c11 0x44c393874d0702 0x940d480d903c2 0x212c428884d005e) (w 0x1c00080031086 0x8b42ca400b813a 0x1bc405e8c9f0b5a 0x41c119806b06c2)) (q (w 0x20c4c180a9002e 0x69c0d4804b021e 0xc15e80250002 0x22145798092801b) (w 0x41c00486e10e42 0x3bc5194009857a 0x22c06c874903de 0x7c17280090106))))))) (q (q (q (q (w 0x340f08431057a 0x5dc00f80010006 0x26003800f0016 0x1c9c3ae801b0755) (w 0x275c07781a703c2 0x1cc44388930f3e 0xc00a8009103e 0x7c17280010262)) (q (w 0x1c012800f0016 0x14c03a40098bae 0x4c00a818d17ea 0x400481af17be) (w 0x2e0218009800e 0xc0128de900fd 0x1c0008bf503c2 0x2c2b4805a801b))) (q (q (w 0x2402a400f8012 0x261c5cb4013800e 0x21243a6885108aa 0x37dc07240159086) (w 0xe0400a87490ec2 0x24006800f0026 0x5e00f82e50006 0x6a40d6813b082d)) (q (w 0x13c002806b07e2 0x17ac2f483510846 0xc4405486570a66 0x4047809f0096) (w 0x160128177003e 0x134c3558bd50641 0x365c51086b712be 0xb9400180ef0702)))) (q (q (q (w 0x660028523003e 0x28844c184d317a9 0xc00c80d90106 0x1600285230702) (w 0x20544458bb71291 0x1c00b82bb000a 0x4c1c080150016 0xc004800d001e)) (q (w 0x2f2002c01f05ca 0xcc172811908ea 0xf7c077806b00d2 0x8e40d3802d0352) (w 0x6bc03080770062 0x34002809b031a 0xec00380030012 0xda001c001000e))) (q (w 0x400380030222 0xe1e080018022 0x1482000c3bf0001 0x180010042) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h39 h55 h59 h61 h94 h95 h109 h111 h117 h123 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,Z824,(R u34 Z1815 34),Z2947⟩,⟨⟨(R Z299 u66 66),Z4134,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1039,(R u109 Z2096 109),Z3463⟩,⟨Z529,(R u18 Z1308 18),Z2268,Z3774⟩,⟨Z678,(R u94 Z1527 94),(R (R Z2619 u55 55) u59 59),Z3937⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z902 82),(R u109 Z1887 109),(R u126 Z2997 126)⟩,⟨⟨Z340,Z4154,Z340,Z340⟩,Z1135,(R u98 Z2151 98),Z3543⟩,⟨Z555,(R (R Z1367 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3832⟩,⟨Z755,Z1606,Z2665,Z3958⟩⟩,⟨⟨⟨Z173,Z4068,Z173,Z173⟩,Z940,(R u39 Z1965 39),(R (R Z3119 u123 123) u128 128)⟩,⟨Z405,Z1197,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z610,Z1407,Z2370,Z3896⟩,⟨Z786,(R u98 (R u65 Z1694 65) 98),(R u61 Z2709 61),Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4092,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),Z2031,Z3325⟩,⟨Z471,Z1232,Z2241,Z3688⟩,⟨(R u109 Z648 109),Z1438,Z2488,Z3916⟩,⟨Z808,(R u39 Z1764 39),(R (R Z2880 u55 55) u64 64),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4032,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u39 Z309 39),Z4138,(R u39 Z309 39),(R u39 Z309 39)⟩,(R Z1071 u117 117),Z2106,Z3488⟩,⟨Z539,(R u82 Z1322 82),Z2272,Z3791⟩,⟨Z704,(R u126 (R u94 Z1533 94) 126),(R u119 Z2626 119),Z3943⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z909 82),(R u34 Z1911 34),Z3015⟩,⟨⟨(R Z351 u103 103),(R Z4159 u117 117),(R Z351 u103 103),(R Z351 u103 103)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3566⟩,⟨Z559,(R (R Z1389 u95 95) u123 123),(R u109 Z2356 109),Z3854⟩,⟨(R (R Z774 u95 95) u111 111),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2681,Z3963⟩⟩,⟨⟨⟨Z184,Z4073,Z184,Z184⟩,Z951,(R (R (R u39 Z1984 39) u47 47) u55 55),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u1 Z421 1),Z1211,(R (R Z2222 u111 111) u123 123),Z3635⟩,⟨Z615,Z1423,(R (R Z2458 u47 47) u64 64),Z3901⟩,⟨Z790,(R u98 Z1730 98),(R u61 Z2720 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4096,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1000 82),Z2054,Z3335⟩,⟨Z497,Z1262,Z2253,Z3716⟩,⟨(R u109 Z653 109),Z1442,(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨Z812,Z1782,(R u119 Z2886 119),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4037,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2965⟩,⟨⟨Z317,(R Z4144 u117 117),Z317,Z317⟩,(R u18 Z1082 18),(R u34 Z2122 34),Z3496⟩,⟨Z544,(R u94 (R u82 Z1331 82) 94),(R u109 Z2307 109),Z3800⟩,⟨Z724,(R u94 Z1538 94),Z2636,Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z383,Z4165,Z383,Z383⟩,(R u119 Z1171 119),Z2179,Z3578⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),Z3862⟩,⟨Z778,(R (R Z1657 u95 95) u128 128),Z2691,Z3967⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4077,(R Z189 u66 66),(R Z189 u66 66)⟩,Z961,(R u39 Z2016 39),(R u126 (R u94 Z3221 94) 126)⟩,⟨(R u65 Z437 65),Z1222,Z2228,Z3644⟩,⟨Z619,Z1427,Z2472,Z3905⟩,⟨Z794,(R u98 Z1736 98),(R u126 Z2794 126),Z3987⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1010 82),(R Z2058 u103 103),Z3359⟩,⟨Z513,Z1274,Z2257,Z3724⟩,⟨Z658,Z1447,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z816,(R Z1798 u103 103),Z2901,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u18 Z887 18),Z1852,(R Z2990 u62 62)⟩,⟨⟨Z329,Z4148,Z329,Z329⟩,(R u82 Z1115 82),(R u34 Z2134 34),Z3536⟩,⟨Z548,Z1355,(R (R u109 Z2324 109) u111 111),Z3826⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 (R u94 Z1542 94) 126),Z2652,Z3954⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,Z935,(R u98 Z1943 98),Z3112⟩,⟨Z400,Z1187,(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z597,Z1400,(R u126 (R u109 Z2365 109) 126),Z3868⟩,⟨Z782,(R u34 (R u1 Z1668 1) 34),Z2696,Z3974⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4086,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z971 18),Z2025,Z3317⟩,⟨(R u65 Z447 65),Z1227,Z2233,Z3680⟩,⟨Z632,Z1432,(R (R Z2484 u111 111) u128 128),Z3912⟩,⟨Z804,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2841 119) 127),Z3996⟩⟩,⟨⟨⟨Z276,(R Z4119 u117 117),Z276,Z276⟩,Z1023,(R Z2089 u45 45),Z3437⟩,⟨Z522,Z1285,Z2262,Z3761⟩,⟨(R u109 Z664 109),(R u94 Z1479 94),Z2594,Z3933⟩,⟨Z820,(R u34 Z1803 34),(R u61 Z2918 61),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4029 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z826,(R u98 Z1826 98),Z2948⟩,⟨⟨Z300,Z4135,Z300,Z300⟩,Z1051,(R u109 Z2097 109),Z3464⟩,⟨Z530,(R Z1311 u30 30),Z2269,Z3784⟩,⟨(R Z692 u30 30),(R u94 Z1528 94),(R (R Z2620 u55 55) u59 59),Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),(R (R Z1901 u103 103) u117 117),(R u126 Z2998 126)⟩,⟨⟨Z343,Z4155,Z343,Z343⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3559⟩,⟨Z556,Z1370,Z2329,Z3847⟩,⟨(R Z771 u95 95),Z1623,Z2670,Z3959⟩⟩,⟨⟨⟨Z174,Z4070,Z174,Z174⟩,Z941,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3120 u123 123) u128 128)⟩,⟨Z406,Z1200,(R Z2218 u111 111),Z3620⟩,⟨Z612,Z1412,(R u126 Z2371 126),Z3897⟩,⟨Z787,(R u98 (R u65 Z1695 65) 98),Z2710,Z3979⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4093 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z997 82),Z2051,Z3327⟩,⟨Z472,Z1233,Z2242,Z3697⟩,⟨Z650,Z1439,Z2513,Z3918⟩,⟨Z809,Z1770,(R (R Z2881 u55 55) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u39 Z310 39),Z4139,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1072 u117 117),(R u109 Z2109 109),Z3489⟩,⟨Z541,(R u82 Z1323 82),Z2273,Z3792⟩,⟨(R u94 Z705 94),(R u94 Z1534 94),(R u119 Z2627 119),Z3944⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R u34 Z1916 34),Z3071⟩,⟨⟨Z353,(R Z4160 u117 117),Z353,Z353⟩,(R u119 Z1159 119),(R u98 Z2160 98),Z3572⟩,⟨Z560,(R (R Z1390 u95 95) u123 123),(R u109 Z2357 109),Z3858⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2682,Z3964⟩⟩,⟨⟨⟨Z185,(R Z4074 u117 117),Z185,Z185⟩,Z952,Z2011,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z423 1),Z1213,Z2223,Z3637⟩,⟨Z616,Z1424,(R (R Z2459 u47 47) u64 64),Z3902⟩,⟨Z791,(R u98 Z1731 98),Z2753,Z3984⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4097,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1007 82),Z2055,Z3337⟩,⟨(R Z509 u66 66),Z1265,Z2254,Z3719⟩,⟨(R u109 Z654 109),Z1443,(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z813,Z1792,(R u119 Z2888 119),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),Z2968⟩,⟨⟨(R u39 Z318 39),Z4145,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1089 18),(R u34 Z2125 34),Z3500⟩,⟨Z545,(R u94 (R u82 Z1332 82) 94),(R u109 Z2309 109),Z3813⟩,⟨Z735,(R u126 (R u94 Z1539 94) 126),(R u119 Z2639 119),Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R u98 Z1937 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z385,(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3579⟩,⟨Z588,Z1394,(R u109 Z2362 109),Z3863⟩,⟨Z779,Z1659,Z2692,Z3968⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4081,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,(R u39 Z2019 39),(R u126 (R u94 Z3222 94) 126)⟩,⟨(R u65 Z440 65),Z1224,Z2229,Z3651⟩,⟨Z620,Z1428,Z2474,Z3907⟩,⟨Z795,(R u98 Z1737 98),(R u126 Z2799 126),Z3988⟩⟩,⟨⟨⟨Z244,Z4115,Z244,Z244⟩,(R u82 Z1011 82),(R Z2060 u103 103),Z3395⟩,⟨Z517,Z1277,Z2258,Z3756⟩,⟨(R u109 Z659 109),(R u61 Z1466 61),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z817,Z1799,(R Z2911 u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z891 18),(R u39 Z1855 39),(R u126 Z2992 126)⟩,⟨⟨Z331,Z4149,Z331,Z331⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2137 34),Z3539⟩,⟨Z550,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3829⟩,⟨(R (R Z749 u31 31) u47 47),(R u126 (R u94 Z1545 94) 126),Z2655,Z3955⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,Z936,(R u98 Z1944 98),Z3113⟩,⟨Z401,Z1190,Z2200,Z3616⟩,⟨Z598,Z1401,(R u126 Z2367 126),Z3875⟩,⟨Z783,(R u34 (R u1 Z1669 1) 34),Z2699,Z3975⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4088,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z973 18),Z2026,Z3318⟩,⟨(R u65 Z449 65),Z1228,Z2235,Z3683⟩,⟨Z645,Z1433,(R (R Z2485 u111 111) u128 128),(R Z3913 u117 117)⟩,⟨Z805,Z1746,(R u127 (R u119 Z2850 119) 127),Z4000⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,Z1027,(R u109 Z2091 109),Z3439⟩,⟨Z524,Z1286,Z2265,Z3762⟩,⟨Z665,(R u94 Z1481 94),Z2604,Z3934⟩,⟨Z821,(R u34 Z1811 34),(R u61 Z2919 61),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4030,(R u65 Z24 65),(R u65 Z24 65)⟩,Z827,(R u98 Z1827 98),Z2958⟩,⟨⟨Z305,(R Z4136 u117 117),Z305,Z305⟩,Z1057,(R u109 Z2102 109),Z3465⟩,⟨Z531,(R u82 Z1316 82),Z2270,Z3787⟩,⟨(R u94 Z700 94),(R u94 Z1529 94),(R u119 Z2621 119),Z3940⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z906 82),Z1905,(R u126 Z3003 126)⟩,⟨⟨(R Z349 u103 103),Z4156,(R Z349 u103 103),(R Z349 u103 103)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3560⟩,⟨Z557,Z1381,Z2342,Z3848⟩,⟨(R Z772 u111 111),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2671,Z3961⟩⟩,⟨⟨⟨Z175,Z4071,Z175,Z175⟩,Z948,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z414 1),Z1202,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z613,Z1413,Z2435,Z3899⟩,⟨Z788,(R u34 Z1723 34),(R u61 Z2717 61),Z3981⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4094 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z998 82),Z2052,Z3328⟩,⟨(R Z483 u2 2),Z1235,Z2250,Z3703⟩,⟨(R u109 Z651 109),Z1440,(R Z2537 u117 117),Z3919⟩,⟨Z810,Z1780,(R (R Z2883 u55 55) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4035,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R Z2963 u125 125)⟩,⟨⟨Z314,Z4142,Z314,Z314⟩,(R Z1074 u117 117),Z2114,Z3493⟩,⟨Z542,(R u94 (R u82 Z1325 82) 94),Z2274,Z3794⟩,⟨(R u94 Z716 94),(R u126 (R u94 Z1535 94) 126),(R u119 Z2632 119),Z3945⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z912 82),(R u34 Z1922 34),Z3091⟩,⟨⟨Z377,Z4162,Z377,Z377⟩,(R u119 Z1165 119),(R u98 Z2161 98),Z3575⟩,⟨Z562,(R Z1391 u123 123),(R u126 (R u109 Z2358 109) 126),Z3860⟩,⟨(R (R Z776 u95 95) u111 111),(R u94 Z1643 94),Z2683,Z3965⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,Z953,(R u39 Z2013 39),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u1 Z426 1),Z1214,Z2224,Z3639⟩,⟨Z617,Z1425,(R (R Z2460 u47 47) u64 64),Z3903⟩,⟨Z792,(R u98 Z1732 98),(R Z2778 u62 62),Z3985⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4098,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1008 82),Z2056,Z3339⟩,⟨(R Z510 u66 66),Z1268,Z2255,Z3721⟩,⟨Z656,Z1445,(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z814,(R Z1794 u103 103),(R u119 Z2889 119),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),Z2969⟩,⟨⟨(R u39 Z320 39),Z4146,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u94 (R u82 Z1107 82) 94),(R u34 Z2128 34),Z3505⟩,⟨Z546,Z1341,(R u109 Z2320 109),Z3817⟩,⟨(R Z746 u47 47),(R u94 Z1540 94),(R Z2644 u123 123),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4060 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,(R u98 Z1938 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z386,Z1182,(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z590,Z1395,(R u126 (R u109 Z2363 109) 126),Z3864⟩,⟨Z780,(R u34 (R u1 Z1663 1) 34),Z2693,Z3970⟩⟩,⟨⟨⟨Z194,Z4082,Z194,Z194⟩,Z966,(R u39 Z2020 39),(R u126 (R u94 Z3223 94) 126)⟩,⟨(R u65 Z443 65),Z1225,Z2230,Z3663⟩,⟨Z621,Z1429,Z2476,Z3909⟩,⟨Z796,(R u98 Z1739 98),(R Z2802 u117 117),Z3992⟩⟩,⟨⟨⟨Z255,Z4117,Z255,Z255⟩,(R u82 Z1012 82),Z2064,Z3420⟩,⟨Z518,Z1280,Z2259,Z3758⟩,⟨(R u109 Z660 109),(R u61 Z1467 61),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨Z818,(R u34 Z1800 34),Z2912,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4045 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R Z900 u2 2) 18),(R u39 Z1868 39),Z2994⟩,⟨⟨Z332,Z4150,Z332,Z332⟩,(R u94 (R u82 Z1120 82) 94),(R u98 Z2145 98),Z3540⟩,⟨Z551,(R (R Z1364 u31 31) u59 59),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3830⟩,⟨(R (R Z750 u31 31) u47 47),(R u126 (R u94 Z1546 94) 126),Z2656,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4065,(R Z165 u2 2),(R Z165 u2 2)⟩,Z937,(R u98 Z1948 98),Z3117⟩,⟨Z402,Z1191,Z2205,Z3617⟩,⟨Z600,Z1403,Z2368,Z3881⟩,⟨Z784,(R u98 (R u65 Z1689 65) 98),(R u61 Z2705 61),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4090,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z981 18),Z2028,Z3319⟩,⟨(R u65 Z450 65),Z1230,Z2236,Z3684⟩,⟨Z646,Z1436,(R (R Z2486 u111 111) u128 128),Z3914⟩,⟨Z806,(R u39 Z1751 39),(R u119 (R (R Z2855 u103 103) u117 117) 119),Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4121,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1037,Z2093,Z3452⟩,⟨Z525,(R u18 Z1297 18),Z2266,Z3763⟩,⟨Z671,Z1490,(R (R Z2615 u55 55) u59 59),(R Z3935 u117 117)⟩,⟨Z822,(R u34 Z1813 34),(R u61 Z2931 61),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z829,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z308,Z4137,Z308,Z308⟩,Z1063,(R u109 Z2103 109),Z3467⟩,⟨Z532,(R u94 (R u82 Z1319 82) 94),Z2271,Z3789⟩,⟨(R u94 Z703 94),(R u126 (R u94 Z1530 94) 126),Z2624,Z3942⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4051,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z907 82),(R u34 Z1910 34),(R u126 Z3004 126)⟩,⟨⟨(R Z350 u103 103),(R Z4158 u117 117),(R Z350 u103 103),(R Z350 u103 103)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3561⟩,⟨Z558,(R Z1388 u95 95),Z2344,Z3849⟩,⟨(R (R Z773 u95 95) u111 111),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2678,Z3962⟩⟩,⟨⟨⟨Z176,Z4072,Z176,Z176⟩,Z949,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3123 u128 128)⟩,⟨(R u1 Z417 1),Z1210,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z614,Z1421,(R (R Z2456 u47 47) u64 64),Z3900⟩,⟨Z789,(R u34 (R Z1729 u2 2) 34),(R u61 Z2718 61),Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z999 82),Z2053,Z3333⟩,⟨Z486,Z1260,Z2252,Z3706⟩,⟨Z652,Z1441,(R Z2539 u117 117),Z3921⟩,⟨Z811,Z1781,(R (R Z2884 u55 55) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u39 Z315 39),(R Z4143 u117 117),(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1075 u117 117),Z2117,Z3495⟩,⟨Z543,(R u82 Z1328 82),Z2275,Z3799⟩,⟨Z719,(R u126 (R u94 Z1536 94) 126),(R u119 Z2633 119),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z914 82),(R u98 Z1932 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z378,Z4163,Z378,Z378⟩,Z1167,Z2170,Z3577⟩,⟨Z564,(R (R Z1392 u95 95) u123 123),(R u109 Z2359 109),Z3861⟩,⟨Z777,(R u94 Z1644 94),Z2690,Z3966⟩⟩,⟨⟨⟨Z187,Z4076,Z187,Z187⟩,Z960,(R u39 Z2014 39),(R u126 Z3220 126)⟩,⟨(R u65 Z434 65),Z1215,Z2226,Z3641⟩,⟨Z618,Z1426,(R Z2461 u64 64),Z3904⟩,⟨Z793,(R u98 Z1735 98),(R u126 Z2793 126),Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1009 82),Z2057,Z3357⟩,⟨Z512,Z1273,Z2256,Z3722⟩,⟨(R u109 Z657 109),Z1446,(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z815,(R Z1795 u103 103),Z2897,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R u65 Z866 65) 82),Z1850,Z2981⟩,⟨⟨Z328,Z4147,Z328,Z328⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2131 34),Z3506⟩,⟨Z547,Z1349,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3823⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 (R u94 Z1541 94) 126),Z2647,Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4061,(R u65 Z130 65),(R u65 Z130 65)⟩,Z924,(R u98 Z1942 98),Z3111⟩,⟨Z398,Z1184,(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z595,Z1398,(R u109 Z2364 109),Z3866⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),Z2694,Z3972⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4085,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,(R u39 Z2021 39),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨(R u65 Z446 65),Z1226,Z2231,Z3670⟩,⟨Z630,Z1430,(R (R Z2482 u111 111) u128 128),Z3911⟩,⟨Z797,(R u98 Z1742 98),(R u127 (R u119 Z2837 119) 127),Z3995⟩⟩,⟨⟨⟨Z275,Z4118,Z275,Z275⟩,Z1021,Z2068,Z3434⟩,⟨Z519,Z1282,Z2261,Z3760⟩,⟨(R u109 Z663 109),(R u94 Z1478 94),(R u98 (R u82 Z2587 82) 98),Z3931⟩,⟨Z819,(R u34 Z1802 34),(R u61 Z2917 61),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4046,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z901 82),(R Z1877 u45 45),Z2995⟩,⟨⟨Z334,(R Z4153 u117 117),Z334,Z334⟩,Z1129,(R u98 Z2148 98),Z3542⟩,⟨Z554,(R (R Z1366 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3831⟩,⟨Z751,(R u94 Z1547 94),Z2664,Z3957⟩⟩,⟨⟨⟨Z172,Z4066,Z172,Z172⟩,Z938,(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z403,Z1192,Z2211,Z3618⟩,⟨Z601,Z1404,(R u126 Z2369 126),Z3895⟩,⟨Z785,(R u98 (R u65 Z1692 65) 98),(R u61 Z2708 61),Z3977⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4091,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z983 18),Z2029,Z3323⟩,⟨(R u65 Z452 65),Z1231,Z2240,Z3686⟩,⟨Z647,Z1437,(R Z2487 u128 128),Z3915⟩,⟨Z807,(R u39 Z1763 39),Z2859,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4122,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1038,Z2094,Z3460⟩,⟨Z528,(R u18 Z1303 18),Z2267,Z3764⟩,⟨Z676,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3936⟩,⟨Z823,(R u34 Z1814 34),Z2946,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
