import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2209313 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548666662936) (lf 90119) (lf 90119)) (lf 1482925) (lf 62127843385361) (lf 139104664576213)) (node (node (lf 95118293049483) (lf 16643981366) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899384334) (lf 53332287348821) (lf 3375377)) (node (node (lf 117108257235091) (lf 138554706460786) (lf 117108257235091) (lf 117108257235091)) (lf 12416524441) (lf 53332555800609) (lf 3227973)) (node (lf 119857237680266) (lf 5436416071) (lf 130307900334251) (lf 3482023))) (node (node (node (lf 9597689991) (lf 138548935098396) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 63227757748243) (lf 13872528070709319761976)) (node (node (lf 3154239499) (lf 15704342595) (lf 3154239499) (lf 3154239499)) (lf 63225475784723) (lf 119311441764505) (lf 3195173)) (node (lf 47832446984211) (lf 33539064438813) (lf 106994141352965631956762658) (lf 3162451)) (node (lf 846764701413228692) (lf 1663051) (lf 110016824868412175078228012) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 15704809578) (lf 110511187370119) (lf 110511187370119)) (lf 58827026571307) (lf 1089990970819895442) (lf 14020102025498824769596)) (node (node (lf 114910844559503) (lf 126458467762266) (lf 114910844559503) (lf 114910844559503)) (lf 93091568025198314593337364) (lf 9150593986187708924056) (lf 3457327)) (node (lf 119307280507029) (lf 1548473) (lf 1612345298024710182) (lf 3342685)) (node (lf 6509830173) (lf 6241755211) (lf 13577380161132188991536) (lf 9663963152))) (node (node (node (lf 11476770955) (lf 15435874350) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 48934106587207) (lf 3162371)) (node (node (lf 5570453523) (lf 16241279077) (lf 5570453523) (lf 5570453523)) (lf 1396146674501828630) (lf 53332555817037) (lf 3211577)) (node (lf 3959660571) (lf 1745101) (lf 108807751488355205353373736) (lf 3457383)) (node (lf 15100813457) (lf 183623811153990) (lf 134156727763122) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 10469425180) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 123159329734856) (lf 139104933028021)) (node (node (lf 112711552868493) (lf 14630469690) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 66526963769431) (lf 3424537)) (node (lf 954862087250813074) (lf 1116994424494424216) (lf 12987084341976316444704) (lf 3211591)) (node (lf 85835946946058649289785356) (lf 7047094345) (lf 129758144315562) (lf 3424627))) (node (node (node (lf 11208351879) (lf 1335350) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 385039) (lf 16912449603) (lf 385039) (lf 385039)) (lf 63225878437907) (lf 136903762043081) (lf 3326245)) (node (lf 118207768879251) (lf 68723570745373) (lf 133056343859362) (lf 3359063)) (node (lf 2214813719) (lf 7181393995) (lf 130307900154029) (lf 3391869))) (node (node (node (lf 900812294652502150) (lf 16241680498) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 7852433491) (lf 139104597409980)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 50033349713947) (lf 3244337)) (node (lf 119307280490633) (lf 1515681) (lf 1044962122311188646) (lf 3440993)) (node (lf 18143888220177) (lf 7315628109) (lf 64329148555347) (lf 9664151568))) (node (node (node (lf 13624270987) (lf 16643981358) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 1540279456911474710) (lf 3285391)) (node (node (lf 12013707411) (lf 15435956326) (lf 12013707411) (lf 12013707411)) (lf 31339772813337) (lf 51133398294557) (lf 3391803)) (node (lf 3959644179) (lf 6912811079) (lf 136904835670185) (lf 3342697)) (node (lf 417827) (lf 1712209) (lf 68727597867123) (lf 10200989720)))) (node (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 1008921229187940496) (lf 1135041812513849524)) (node (node (lf 918828892453707914) (lf 15704342586) (lf 918828892453707914) (lf 918828892453707914)) (lf 11216124826914660876304) (lf 66526963769429) (lf 3359007)) (node (lf 30238247673875) (lf 32439015923739) (lf 123709555343520) (lf 3244363)) (node (lf 103914654638235) (lf 15638012103) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 15637749927) (lf 133605361361107) (lf 2072701)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 98968060313746) (lf 123709622493337) (lf 3326247)) (node (lf 1253401) (lf 12685058205) (lf 893029) (lf 3490135)) (node (lf 1288047087359016974) (lf 129207314784459) (lf 138554371571884) (lf 3408255))) (node (node (node (lf 2885804043) (lf 16912769148) (lf 2885804043) (lf 2885804043)) (lf 94569476931722) (lf 7852499029) (lf 3129472)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443220149) (lf 1558295504352788506) (lf 3424565)) (node (lf 7969714099905612644488) (lf 581699) (lf 66528037642343) (lf 3539297)) (node (lf 10805813401) (lf 15906513101) (lf 1666395641519685682) (lf 123154966773776))) (node (node (node (lf 7453250302387237781643) (lf 14362001462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906349229) (lf 118211661586583) (lf 3449251)) (node (node (lf 14161207443) (lf 15704391786) (lf 14161207443) (lf 14161207443)) (lf 66524279136281) (lf 53332555767837) (lf 3522875)) (node (lf 6107389979) (lf 56630687883271) (lf 1925227) (lf 3178861)) (node (lf 1466531) (lf 6510223433) (lf 68727329415221) (lf 119856968712216)))) (node (node (node (node (lf 2617368583) (lf 128653330300956) (lf 2617368583) (lf 2617368583)) (lf 92370185240710) (lf 63228026200147) (lf 66528305946681)) (node (node (lf 139279) (lf 16912449594) (lf 139279) (lf 139279)) (lf 1466419) (lf 66526963769369) (lf 3490079)) (node (lf 5838675991) (lf 1414162721943142426) (lf 123709555343520) (lf 3440975)) (node (lf 103914654638221) (lf 15638143177) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 15033720928) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 133605092909203) (lf 68727329366109)) (node (node (lf 82209907429028706310520840) (lf 136353804124246) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4094074931) (lf 136904298930329) (lf 3326251)) (node (lf 84628054252200188107210760) (lf 16980091037) (lf 57731273482279) (lf 3473755)) (node (lf 157231907782670) (lf 119860459298954) (lf 70926084186161) (lf 3539327))) (node (node (node (lf 5033517067) (lf 14362001454) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 14564368533) (lf 8658034801)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 31339772796951) (lf 14698496154) (lf 3473719)) (node (lf 7969822190145161560200) (lf 696393) (lf 66528037642313) (lf 3309923)) (node (lf 15100813469) (lf 5436432455) (lf 134706483585203) (lf 9664593936))) (node (node (node (lf 42333143965709) (lf 15435874358) (lf 42333143965709) (lf 42333143965709)) (lf 26941189349391) (lf 972895731106496662) (lf 3383707)) (node (node (lf 1220629) (lf 16241279088) (lf 1220629) (lf 1220629)) (lf 11511308765289616048152) (lf 68725718556701) (lf 3350935)) (node (lf 120407060603027) (lf 127008023044231) (lf 1630362445917470762) (lf 3285391)) (node (lf 1417379) (lf 7583965201) (lf 112434676557187076642734132) (lf 128653061865496))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 98967590600866) (lf 62128917192721) (lf 139104664576181)) (node (node (lf 112710479093899) (lf 16912449590) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 66526426882133) (lf 3457297)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 16711622825) (lf 53332555735073) (lf 3260741)) (node (lf 119857170497674) (lf 5973286983) (lf 130307900137643) (lf 3506545))) (node (node (node (lf 10134560903) (lf 376867) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 3154239495) (lf 917571) (lf 3154239495) (lf 3154239495)) (lf 32439284424723) (lf 123709622509769) (lf 3227941)) (node (lf 3691175943) (lf 68723570860077) (lf 106994141370980030466244642) (lf 3277139)) (node (lf 846764701413228684) (lf 6107537483) (lf 110016824881924623227781164) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 917539) (lf 92919001391241) (lf 92919001391241)) (lf 32438747488267) (lf 1744981) (lf 14020102025498287898684)) (node (node (lf 97316510998665) (lf 128657491050586) (lf 97316510998665) (lf 97316510998665)) (lf 12416622771) (lf 1794139) (lf 3506479)) (node (lf 101715094462601) (lf 1548465) (lf 128108608643271) (lf 3318163)) (node (lf 2214797329) (lf 7315497035) (lf 13577380161132188794928) (lf 10939924496))) (node (node (node (lf 13624254603) (lf 15704342574) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 48934106488855) (lf 3187075)) (node (node (lf 82814444134824463330082835) (lf 16643981413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146674501730326) (lf 68725987057755) (lf 3277113)) (node (lf 6107144219) (lf 14228750536) (lf 136904835915977) (lf 3506535)) (node (lf 1335331) (lf 183623811153934) (lf 1099011914909499570) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 10469457948) (lf 1335431) (lf 1335431)) (lf 30239724199943) (lf 114912656949392) (lf 136905641074869)) (node (node (lf 112711552966797) (lf 15033172026) (lf 112711552966797) (lf 112711552966797)) (lf 26941189333009) (lf 53332287348761) (lf 3244315)) (node (lf 954862087519248530) (lf 33539064487979) (lf 12987084341976316379168) (lf 3293511)) (node (lf 85837127537679366701088780) (lf 7047159881) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 13355835527) (lf 475171) (lf 13355835527) (lf 13355835527)) (lf 11879653543) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 9664848010) (lf 119861129461846) (lf 9664848010) (lf 9664848010)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3211559)) (node (lf 118207768879239) (lf 11658617006051033448476) (lf 133056612294818) (lf 3408215)) (node (lf 2214813711) (lf 6107521035) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 1138699) (lf 16643981347) (lf 1138699) (lf 1138699)) (lf 90067113590792198824411146) (lf 6241853525) (lf 16980541628)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685090997) (lf 1558296054712647754) (lf 3162419)) (node (lf 119309428007061) (lf 1450145) (lf 127558852591782) (lf 3473761)) (node (lf 53328528777241) (lf 14027432139) (lf 64329148424243) (lf 9664225296))) (node (node (node (lf 11476885643) (lf 16912449582) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 1540279456911376406) (lf 3293443)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 66524279136309) (lf 68725718605901) (lf 3440955)) (node (lf 6107127827) (lf 6912925767) (lf 136355080093896) (lf 3391851)) (node (lf 811043) (lf 6510223437) (lf 66528306159701) (lf 10201022488)))) (node (node (node (node (lf 89070240874630) (lf 123155772080156) (lf 89070240874630) (lf 89070240874630)) (lf 88859811084653856798556166) (lf 1728595) (lf 1135043461982617780)) (node (node (lf 1171471) (lf 917562) (lf 1171471) (lf 1171471)) (lf 11879686289) (lf 53332287332377) (lf 3408159)) (node (lf 47830433718291) (lf 1414163272303001642) (lf 15101264032) (lf 3342667)) (node (lf 86322065875085) (lf 13490512009) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 14630469667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653513) (lf 133604958691475) (lf 70926889558077)) (node (node (lf 26940249612303) (lf 128657222615126) (lf 26940249612303) (lf 26940249612303)) (lf 133052988022946) (lf 136903762026649) (lf 3195179)) (node (lf 31338296188951) (lf 16980091061) (lf 958565) (lf 3539287)) (node (lf 157232310468630) (lf 120410282221707) (lf 70926084186217) (lf 3441023))) (node (node (node (lf 5033287691) (lf 442414) (lf 5033287691) (lf 5033287691)) (lf 128654404575394) (lf 14564368595) (lf 8658067577)) (node (node (lf 7674638256168252833928) (lf 15033303136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154581) (lf 120410684874907) (lf 3359031)) (node (lf 7969822190145161576596) (lf 614467) (lf 62129454243913) (lf 3162467)) (node (lf 123705863938201) (lf 14027432077) (lf 1666395090623021106) (lf 9664503824))) (node (node (node (lf 1155085) (lf 14630469686) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 118761685926086) (lf 3482023)) (node (node (lf 12013756563) (lf 133056611369066) (lf 12013756563) (lf 12013756563)) (lf 66524279119897) (lf 68725987057741) (lf 3244349)) (node (lf 50031738707987) (lf 98531217821732469624815622) (lf 59930565173291) (lf 3244397)) (node (lf 1859747) (lf 7583965257) (lf 68727597867093) (lf 123155503644696)))) (node (node (node (node (lf 4764852231) (lf 10469900316) (lf 4764852231) (lf 4764852231)) (lf 126455045701766) (lf 63227623530515) (lf 13872528070710125199448)) (node (node (lf 3154255887) (lf 14362001475) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 66526426767385) (lf 3522847)) (node (lf 47832447000599) (lf 1548349) (lf 1859683) (lf 3457359)) (node (lf 103914386137229) (lf 14564270217) (lf 59930564993069) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 1335397) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 133605361344659) (lf 68727329366077)) (node (node (lf 82209907429036952849072140) (lf 138552827412566) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094107701) (lf 136903761928345) (lf 3359023)) (node (lf 88520954929301) (lf 139100905971869) (lf 1612345848116297798) (lf 3490139)) (node (lf 1318945) (lf 128656552321162) (lf 70926084153393) (lf 3309953))) (node (node (node (lf 80396297311661228071944203) (lf 14630469678) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7315234859) (lf 16443416725) (lf 8658034785)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 31339772698647) (lf 120410617757850) (lf 3506487)) (node (lf 1269787) (lf 11953940565911115726914) (lf 66528037642281) (lf 3342691)) (node (lf 10805780625) (lf 5436432399) (lf 133605898215603) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 15704342582) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 25841409253391) (lf 118761685827734) (lf 3391755)) (node (node (lf 15944596496403) (lf 16643981424) (lf 15944596496403) (lf 15944596496403)) (lf 12416622745) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 120407060603019) (lf 117661167575174) (lf 1630362445917274154) (lf 3375473)) (node (lf 1482915) (lf 62128917192781) (lf 139104933028083) (lf 10201464856))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940022812) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 123709085556881) (lf 134706483601589)) (node (node (lf 95118293082253) (lf 548922) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 48934106603545) (lf 3490065)) (node (lf 117108525703317) (lf 16711622809) (lf 53332287299617) (lf 3293509)) (node (lf 1286173) (lf 7047028807) (lf 129758144512202) (lf 3539313))) (node (node (node (lf 13355786375) (lf 1335342) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 102157552558725185994768402) (lf 136905641238713)) (node (node (lf 122887) (lf 16241279043) (lf 122887) (lf 122887)) (lf 63225878470707) (lf 136904298930391) (lf 3260709)) (node (lf 5838659591) (lf 68723570860061) (lf 133606435250403) (lf 3293523)) (node (lf 846763051944411276) (lf 7181279307) (lf 139104127639757) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 1335408) (lf 110512261243017) (lf 110512261243017)) (lf 58827831894059) (lf 5973385299) (lf 139104664527037)) (node (node (lf 114910844559501) (lf 14630649946) (lf 114910844559501) (lf 114910844559501)) (lf 12685058227) (lf 51133398278219) (lf 3522863)) (node (lf 119309428007063) (lf 1548449) (lf 127558852821190) (lf 3375457)) (node (lf 6509830169) (lf 6241787981) (lf 13577380161131920359472) (lf 9664053264))) (node (node (node (lf 10403045515) (lf 917550) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 47834326425623) (lf 3195139)) (node (node (lf 10134659219) (lf 16912449637) (lf 10134659219) (lf 10134659219)) (lf 1396146124410372118) (lf 53332555816989) (lf 3309881)) (node (lf 32437539397651) (lf 1630279) (lf 136904835915945) (lf 3178857)) (node (lf 319523) (lf 183623811121166) (lf 133605831098546) (lf 10939990040)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (lf 56628540203047) (lf 123159329734800) (lf 1135043461982863572)) (node (node (lf 774704907479523466) (lf 827450) (lf 774704907479523466) (lf 774704907479523466)) (lf 62125695688745) (lf 66526426882121) (lf 3391773)) (node (lf 1237015) (lf 33539064487963) (lf 12987084341976047943712) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 129207784521898) (lf 3539315))) (node (node (node (lf 11208417415) (lf 1335354) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 9664848006) (lf 123159664394326) (lf 9664848006) (lf 9664848006)) (lf 92487031319405306755432466) (lf 136903762043033) (lf 3227943)) (node (lf 83573018345606) (lf 11658900734477227950124) (lf 827491) (lf 3424599)) (node (lf 2214780943) (lf 7181262859) (lf 138554371817676) (lf 3359103))) (node (node (node (lf 1006739467) (lf 16644333688) (lf 1006739467) (lf 1006739467)) (lf 90068884478223274941366282) (lf 7852466261) (lf 16980476092)) (node (node (lf 7674638247921714299016) (lf 15033213024) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622741) (lf 1558296054712647706) (lf 3277107)) (node (lf 119309428007049) (lf 12685090977) (lf 127008761233574) (lf 3490145)) (node (lf 10625756950164750401552) (lf 15906480331) (lf 1666395641519816786) (lf 117657408552976))) (node (node (node (lf 13624369291) (lf 475190) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 31339772715033) (lf 68725718605853) (lf 3473723)) (node (lf 3959644171) (lf 5839052807) (lf 128108541313192) (lf 3457387)) (node (lf 1368227) (lf 7583965261) (lf 66528306159669) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 10469810204) (lf 1105927) (lf 1105927)) (lf 88859811120682653817520134) (lf 50033618231379) (lf 2039929)) (node (node (lf 25839664226315) (lf 16241279034) (lf 25839664226315) (lf 25839664226315)) (lf 11879653521) (lf 66526426865689) (lf 3440927)) (node (lf 1677910023) (lf 1414163272303001626) (lf 15101198496) (lf 3359055)) (node (lf 103914386186389) (lf 14564335817) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 1122313) (lf 14631067738) (lf 1122313) (lf 1122313)) (lf 15637815465) (lf 133605361377491) (lf 70926889492541)) (node (node (lf 44531361882121) (lf 14362214486) (lf 44531361882121) (lf 44531361882121)) (lf 1482805) (lf 136904298930377) (lf 3244331)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 1892455) (lf 3359067)) (node (lf 157232310468622) (lf 129206375243915) (lf 62129722695761) (lf 3473791))) (node (node (node (lf 2885902347) (lf 475182) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 16443416787) (lf 8658067569)) (node (node (lf 1204243) (lf 133055940280416) (lf 1204243) (lf 1204243)) (lf 9002857885867424759956) (lf 14698561738) (lf 3408183)) (node (lf 7969822186296669536392) (lf 680003) (lf 62129454243881) (lf 3228003)) (node (lf 10805813393) (lf 15906480269) (lf 134706483716307) (lf 126453501706256))) (node (node (node (lf 15944059559947) (lf 15033172022) (lf 15944059559947) (lf 15944059559947)) (lf 8707709976289488486540) (lf 972895731106496662) (lf 3514795)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (lf 66524279021593) (lf 53332555702301) (lf 3277117)) (node (lf 50031738707979) (lf 127008023060679) (lf 58830516477995) (lf 3309933)) (node (lf 10773348927599370633250) (lf 7584096337) (lf 68727597867061) (lf 10201374744)))) (node (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 63228026216531) (lf 13872528070710125199416)) (node (node (lf 3154239499) (lf 14630469699) (lf 3154239499) (lf 3154239499)) (lf 63225610018867) (lf 123709622509781) (lf 3178785)) (node (lf 3691175955) (lf 33539064504349) (lf 63229100089443) (lf 3490127)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 68727060930637) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 15436374118) (lf 110510650499207) (lf 110510650499207)) (lf 1400875) (lf 981902380739747986) (lf 14020102025498824900700)) (node (node (lf 82209907429036952849072136) (lf 123159932829786) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852204085) (lf 9150593986187843240136) (lf 3408175)) (node (lf 84122774184073) (lf 139100905906333) (lf 1612345848116297766) (lf 3539291)) (node (lf 2214830105) (lf 1679437) (lf 70926083956785) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 15033172014) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 1098997070630109332) (lf 8657969249)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 30239992635415) (lf 120410617757850) (lf 3522871)) (node (lf 1946378259) (lf 1679561) (lf 108807456308923179341512744) (lf 3359079)) (node (lf 123705863905425) (lf 5436399631) (lf 134156727894226) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 917558) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417126) (lf 118211594469526) (lf 3457291)) (node (node (lf 46731190542357) (lf 16912449648) (lf 46731190542357) (lf 46731190542357)) (lf 16711622837) (lf 1843297) (lf 3178821)) (node (lf 85772310036618) (lf 126457260597382) (lf 1630361895557480490) (lf 3408241)) (node (lf 1417385) (lf 62127843418129) (lf 136905641320661) (lf 133051108442136))))) (node (node (node (node (node (lf 1138823) (lf 10469359644) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 123709085524113) (lf 139104933028053)) (node (node (lf 112710479126669) (lf 14362001466) (lf 112710479126669) (lf 112710479126669)) (lf 26941189365777) (lf 53332287348809) (lf 3424531)) (node (lf 117110136348821) (lf 136901614182553) (lf 12987084341976316444752) (lf 3342661)) (node (lf 51131384602653) (lf 5973352521) (lf 129758144512170) (lf 3391859))) (node (node (node (lf 10134610055) (lf 442403) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 3154239495) (lf 16643981379) (lf 3154239495) (lf 3154239495)) (lf 63225610002451) (lf 123709622509721) (lf 3309861)) (node (lf 5838921751) (lf 68723570810909) (lf 128658297348258) (lf 3342675)) (node (lf 846764701413179532) (lf 58829040082955) (lf 139104127639725) (lf 3375485))) (node (node (node (lf 900812294115631238) (lf 16241279011) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827026554891) (lf 6241820755) (lf 16980541676)) (node (node (lf 114910844690577) (lf 133055537627226) (lf 114910844690577) (lf 114910844690577)) (lf 12148170901) (lf 51133398212635) (lf 3178801)) (node (lf 101715094446217) (lf 1515697) (lf 127558852821158) (lf 3408225)) (node (lf 6509830161) (lf 5436448781) (lf 1990771) (lf 9664118800))) (node (node (node (lf 11476787339) (lf 16241279022) (lf 11476787339) (lf 11476787339)) (lf 11611234445) (lf 1540279456911474758) (lf 3227907)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 68725718605909) (lf 3359035)) (node (lf 50031738724379) (lf 5839069255) (lf 128108608430249) (lf 3309929)) (node (lf 352291) (lf 183623408467982) (lf 2007157) (lf 10200924184)))) (node (node (node (node (lf 1335435) (lf 117658213859356) (lf 1335435) (lf 1335435)) (lf 56628540137479) (lf 123159329702032) (lf 1117027414004367540)) (node (node (lf 918828891648401546) (lf 15435874362) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688721) (lf 66526426882073) (lf 3490077)) (node (lf 1677910035) (lf 33539064422427) (lf 15101264080) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 1941613) (lf 3178869))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 118211795902611) (lf 136904768684216)) (node (node (lf 9597698182) (lf 14362124374) (lf 9597698182) (lf 9597698182)) (lf 133602810945683) (lf 136904298930389) (lf 3309863)) (node (lf 117657878806662) (lf 11658900734476825231388) (lf 860261) (lf 3473751)) (node (lf 1812127759) (lf 99740291233316286277107722) (lf 130307833036972) (lf 3383707))) (node (node (node (lf 1812062219) (lf 16912449571) (lf 1812062219) (lf 1812062219)) (lf 90068884532266470469812234) (lf 5973385237) (lf 139104597409980)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443187381) (lf 1558296054712582170) (lf 3309875)) (node (lf 6789122479188201341064) (lf 103366442483872) (lf 1908841) (lf 3514795)) (node (lf 88521223381137) (lf 13758980237) (lf 1666395641519816754) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 548918) (lf 13624500363) (lf 13624500363)) (lf 12684992653) (lf 119311441748167) (lf 3350935)) (node (node (lf 12013723795) (lf 138553901154406) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 68725987057749) (lf 3506491)) (node (lf 6107127819) (lf 6912794631) (lf 136355079848104) (lf 3539307)) (node (lf 1400995) (lf 5436448785) (lf 68727329415253) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 126454307012636) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 63227757764691) (lf 66528306077785)) (node (node (lf 3154255887) (lf 16643981370) (lf 3154255887) (lf 3154255887)) (lf 97318323159184) (lf 66526963769417) (lf 3473695)) (node (lf 3691192343) (lf 1414163272302936090) (lf 123709555343520) (lf 3408207)) (node (lf 103914386186381) (lf 15638077641) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 15033172003) (lf 13745036271623) (lf 13745036271623)) (lf 15637881001) (lf 120410953375891) (lf 70926889361469)) (node (node (lf 44533509398537) (lf 133055269191766) (lf 44533509398537) (lf 44533509398537)) (lf 3825639475) (lf 123709622395033) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 16980091053) (lf 57731273482311) (lf 3391835)) (node (lf 157232310435854) (lf 129207314768011) (lf 62129722695729) (lf 3506559))) (node (node (node (lf 5033385995) (lf 548910) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 16443449557) (lf 8658067553)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 14698561690) (lf 3424567)) (node (lf 7969822190145161576584) (lf 811075) (lf 66527500754985) (lf 3260771)) (node (lf 123705863938193) (lf 1062963875027697804) (lf 134706483716275) (lf 128652524994576))) (node (node (node (lf 24740957921293) (lf 827446) (lf 24740957921293) (lf 24740957921293)) (lf 26941189349415) (lf 118761685926038) (lf 3547567)) (node (node (lf 14161436819) (lf 138554169589866) (lf 14161436819) (lf 14161436819)) (lf 11511025036863824265240) (lf 68725987057693) (lf 3309885)) (node (lf 85232590957988797898440714) (lf 118210990497927) (lf 1630362445917470794) (lf 3342701)) (node (lf 1384611) (lf 6510223377) (lf 112434676543674628493180980) (lf 126454038577176)))) (node (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 50033618214931) (lf 13872528070710125068344)) (node (node (lf 122891) (lf 15033172035) (lf 122891) (lf 122891)) (lf 63225878454323) (lf 136903762043093) (lf 3178789)) (node (lf 5838659603) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 720662262378037388) (lf 8560262142083443769480) (lf 68727060930605) (lf 3506553))) (node (node (node (lf 92919001325703) (lf 15704342563) (lf 92919001325703) (lf 92919001325703)) (lf 32438747504683) (lf 1089988771796639890) (lf 14020102025498824900668)) (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 7852236853) (lf 9150562459341049888920) (lf 3440943)) (node (lf 101715094462613) (lf 1135011022027194524) (lf 1612345848116068390) (lf 3244381)) (node (lf 2214830097) (lf 5436448843) (lf 13577380161132188991568) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 827438) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 1761367) (lf 14167680481138641338464)) (node (node (lf 5570256915) (lf 917605) (lf 5570256915) (lf 5570256915)) (lf 1396146674501828646) (lf 53332555817045) (lf 3178809)) (node (lf 1946378251) (lf 1745097) (lf 108807751456828358694338600) (lf 3424615)) (node (lf 15100813465) (lf 5033746447) (lf 134156727894194) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 16241279030) (lf 95117487743115) (lf 95117487743115)) (lf 1360113478899417102) (lf 1777753) (lf 3244301)) (node (node (lf 86321931657363) (lf 136355683172466) (lf 86321931657363) (lf 86321931657363)) (lf 136901614280857) (lf 53332555800657) (lf 3195205)) (node (lf 119857237680274) (lf 1646665) (lf 130307900334283) (lf 3457393)) (node (lf 1482921) (lf 62128917192777) (lf 136905641320629) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2172482c43508e5 0x1682483c7d1051e 0xfd41f049098a62 0x24361ca83629217) (w 0x1d72487c09704fd 0x1ebc34849118f5e 0x1afe3ce86be8d23 0x154446b49138ebe)) (q (w 0x5c40d94915919e 0x24663ce879a922f 0x151248dc1711115 0x12ac1b1491d8a4a) (w 0x1aee3d786ba923f 0x1d263cd879d0e91 0x223a490c5510c35 0x1d12491c8c102e2))) (q (q (w 0x249e0db89258d22 0x19e633c87ad0ca1 0x1d12494c7af0f31 0x1ebc3d6492b8f5e) (w 0x1944497c745125b 0x1e62499c50d1263 0x1ebc37349119222 0x24d633987608dcf)) (q (w 0x24b43cc49378a82 0x15ba49cc651125b 0xf2c486493b8462 0x24f63d7877a921b) (w 0x6d449fc6770d35 0x1c043cb87729283 0x1a122d0c35b0b42 0x83413e46858e9e)))) (q (q (q (w 0x1aee35d877a9287 0x1ee24a2c7b70ca1 0x251e34d86510cee 0x252636087810d2d) (w 0x6d24a5c12b08f5 0x91413f494d82e2 0x1a7c3d186ca929f 0x184a365c1f50556)) (q (w 0xc7c31f4951859e 0x11ea4a9c6530bea 0x1d724aac38d072a 0x25240da475d927a) (w 0x71408b81b692af 0x256e16182b092b3 0x24324aec3390345 0x135c289851508a6))) (q (q (w 0x25860ef895f89b2 0x22624b1c5fb0bc1 0x20c400949658672 0x25a63a7874c92cf) (w 0x1ed44b5c7810e35 0x1c763a7871c92db 0x19c436b496f8d86 0x25c6492850a8ce3)) (q (w 0x1ba24b9c7af0e69 0x25de34989758f56 0x1e9a41ac8350025 0x2144009497992e6) (w 0x20e641c801292f7 0x1c1a416c82d0025 0x1aa41ad897d8cde 0x26063d9865092ff))))) (q (q (q (q (w 0x1b0248fc4a1123d 0x340bf49838ce6 0xa6418a417f8302 0x261633a86da8303) (w 0x1cb24c3c69905c6 0x262e34a89898f3a 0x1ebc394498d88d6 0x26463388694931f)) (q (w 0x264e2e286770f09 0x1ed2414c8290025 0x1b0632886c10f02 0x19dc36249958502) (w 0x22024ccc281132f 0x266e43a88710912 0x1ea24cec98f0e89 0x19d434c499f8f56))) (q (q (w 0x2686256862a8ceb 0x1a9415686690d99 0x1b3641882028cd3 0x80a418c6fd06b5) (w 0x19bc354485190a2 0x17ec315466f83ea 0xc544ba86d48d53 0x17ec2ef49a385ca)) (q (w 0x269e0358012934b 0x1c524d4c5250b0d 0x26b63a289ab8f5e 0x6c24d7c7ab0e6d) (w 0x25ac34b41b19322 0x235a4d9c3e51363 0x22024dac6590cba 0x1cba4dbc8750cb6)))) (q (q (q (w 0x1afc36b49b9926a 0x200432a87fa8d7f 0x26ee4d981b68daf 0x4a4dec98d036d) (w 0xb1c08549bf904a 0xa044a481b6858f 0x128421784769383 0x1ede3a787b6885f)) (q (w 0x251c0db46998d32 0x234c32d88fa9387 0x19cc3bf49b5936a 0x216424488688ce7) (w 0x236427688bc938b 0x9c42c449c79026 0xf442d849c984ca 0xc9412283169397))) (q (q (w 0x7f41008308939b 0x1e263ce87888613 0x19c06449cf8dd6 0x10ac23a49d180c2) (w 0x21cc10688c093a7 0x1e1c3d586d493ab 0x1afe35f828293af 0x1a7c4ecc7a30cc1)) (q (w 0x91c4edc1f5000a 0x153c30e49dd8482 0x27862f5861e93bf 0x1e1a4f1c4990c3d) (w 0x275c17049e58f56 0x91414149d78b9e 0x198c330800493cf 0x198e4cf877c8cc3)))))) (q (q (q (q (q (w 0x17424f4c5e70c7d 0x1eac35e49eb8bd2 0x1bc2374c6e913db 0x146c2c246778cee) (w 0x278e17889e28de3 0x1e9a294c1f30a51 0x1a42c646e78dce 0x24f438a49ef80ce)) (q (w 0x27c62f38646927b 0x27ce2f3831b0c95 0xb824fac4570c1d 0x6c617881170362) (w 0x11d648f812908e9 0x7d439087a30d3d 0x1e1e4f6878693ef 0x27b62e6858f13e1))) (q (q (w 0x1db24fcc5e70c95 0x27ee376876d8f02 0x15ea4fec2a50629 0x27ec18b49ff848a) (w 0x1eac3b549fb8af6 0x1932500c6d50ed7 0x19dc1894a038b1e 0x1aee35d827e940b)) (q (w 0x1c82503c58f0aed 0x282637e87218f46 0x34a387c7a30e1d 0x181c325439b8736) (w 0x283614285c29417 0x283e1c983910475 0x1dea508c5910c85 0x10d426e498f931e)))) (q (q (q (w 0x284e2c885c289bb 0x11da50ac79d0ebd 0x24a438a4a17871e 0x286622b83629253) (w 0x286e24e84a306c5 0xd8a50ec4b506c5 0xb3c3084a1f871e 0x15da510c6270c5e)) (q (w 0x179c31349ed93da 0x15b2512c54f1447 0x289e313862b046e 0x4a362c9930d89) (w 0x276437e47e58fca 0xdc4c9c35b000a 0x4e407e80fb0072 0x276a01bc1c9026e))) (q (q (w 0x184a09bc29b0546 0xcd40ce49d985a2 0x7dc0094a298102 0xd8425f851283ef) (w 0x153c3144a2b86ba 0x25fe4bf81f4945b 0x28be28a83950a25 0xdea518c4570c8d)) (q (w 0x1d3c3c14a33871e 0x28de21a8476946b 0x252a51cc3b109b1 0x10c426b4a3b923e) (w 0x14941b58860947b 0x189c11b862a947f 0x285e50b847c9483 0x290e42980970f8d))))) (q (q (q (q (w 0x6ca334c66903e9 0x101428a4a458232 0x70c0d94a4783c2 0x24b430f4a4982e2) (w 0x29362f48a4b8ca2 0x1ec2527c9310a11 0x19442658a51935e 0x295632b84e314a7)) (q (w 0x295e1d183ab1325 0x29661cb838d0a95 0xc5a52dc5250bb9 0x5845228a5d92ee) (w 0x2986252847694bf 0x135c26a806d0775 0xb844c881b694c7 0xb2c138820294cb))) (q (q (w 0x299e3158a410c8e 0x143c28981d70815 0x174a534c36106be 0x186a535c57d0622) (w 0x15142ee854f0bce 0xf8c4d6850694db 0x16442bb4a6f87ea 0x29ce52181b694e3)) (q (w 0x29d620f84151325 0x1e0453bc7b50ca1 0xd8a3b0c76114f3 0x287253dc4b70962) (w 0x24942864a1d895e 0x2641fb8925836a 0x29fe0b081b294fb 0x2a061b1842b0771)))) (q (q (q (w 0x2a0e3de81bf0fc1 0x34c06780210091 0x12627184ce8043 0x1a6632886990369) (w 0x1d32542c5a50b09 0xffc2df4a35946a 0xfd42854a878aa6 0x2a2e2fe856e9513)) (q (w 0x2a3628689ad07c1 0x261617089850e61 0x6cc4c8c99105c1 0x2a4608d87e6951f) (w 0x6da549c65910c9 0x16fa4c5c4691316 0x26340d94a9587ea 0x2a5e1f8850c931b))) (q (q (w 0x143454cc3f510c9 0x1d64291853a9537 0x2a7e0e287e6953b 0x13b418d81a5100d) (w 0x1cc20d2c63d0c7e 0x11ac3dbc6510f6e 0x2a8e4a389169543 0x293a552c7b10ca1)) (q (w 0x138c5274aa789ee 0x1ea43d587b09553 0x2ab631e8aab8ca2 0x179c300886b09c6) (w 0x1c1e383835a955f 0x18fa558c03b029d 0xc42a34ab38f4e 0x16c40fe8a8b0a8a))))))) (q (q (q (q (q (q (w 0xd8429285dd0c02 0x1d863b0853a956b 0x18aa55bc8650aa2 0x24ac3694ab992b6) (w 0x45c0e282e10a12 0x1784077812c8da7 0x11f423984570942 0x2aee23f8a269257)) (q (w 0x11fc2598a9108d5 0x1d7c29d854f0c4e 0x19443d9879d0e5a 0x21841b58a9190a6) (w 0x17f42ee851b0bfa 0x16fc3ae853a957b 0x2afe2a883f50ebb 0x2a82398c74f0e61))) (q (q (w 0xdac4298ac1824e 0x2b1642c89c51587 0x2182563cac310c1 0x2b1c42c4ab7956e) (w 0x2b261be892b158f 0x145a565c1df0a25 0xfa41fc87c503ba 0x123c56587e6959b)) (q (w 0x2b24568c47f159f 0x2af4562885d10d2 0x21841be892b10b2 0xac400682509257) (w 0x26409389ba957b 0x6ec0ee83e90f8a 0x1ee24ddc5130a1e 0x194418c8ac58cee)))) (q (q (q (w 0x2b4e1be84729593 0x1ee436ec6fb0db9 0xbc456ac65105c2 0xbc23b4ad78236) (w 0xbc4369402f88e6 0x21a425087e710a6 0x286c42e84e3093e 0x115c2f0829906c2)) (q (w 0x1b4e017847f005e 0x2b1e495885b158e 0x17842fe88251571 0x1b4c00489c50bfa) (w 0x21a256cc47f1256 0x2b3e23f85fd159e 0x21a424789bb0fcd 0x2b3c2f0836b1572))) (q (q (w 0x2164004882510a6 0x11fc430892b0da6 0x216c5638ad910ba 0x26ee17888528da7) (w 0x209432582c50561 0x18042f080091573 0x1b4e369886b1256 0x2b1e004800702f9)) (q (w 0x1b4a567c3250629 0x209415846d389aa 0x17742f2860515b3 0x24ac00486d30afe) (w 0x16fc51a85068da7 0x2b6e0dd85149257 0x209423b80ef0561 0x17742f284570c0a))))) (q (q (q (q (w 0x151256ec6d30a4a 0x7f45458adf86f6 0x1b741724a8b8a4a 0x2b7454585b095c3) (w 0x17743008ab506c2 0x2172369c6d30a4a 0x2194513865d143a 0x21a42fe85dd0a4a)) (q (w 0x1b4e1b086d31526 0x141c2a7847f0c5d 0x2a2e18183f50b7e 0x11fc55ac02f15a5) (w 0x1f12569c3f50a0e 0x2cc0dd8285019e 0x142c2e180b38126 0x21641b583f507ca))) (q (q (w 0x1d1c38b877d15a6 0x179c31e87a90f56 0x218443586550bba 0x1d1455d8506819f) (w 0x195432887ad0f5e 0x11fc2394abb90ca 0x154455f892b06ca 0x19541fa8abb10d2)) (q (w 0x21a2569c86110ca 0xdac1fa8abf1576 0x219432a8ad310b2 0x146c27185d710c2) (w 0x17842f38aac8baf 0xf442c780cf0bae 0x138c432865507aa 0x1b4c1b185a510d6)))) (q (q (q (w 0x175e2528a26819f 0x11aa55fc4a50a1d 0x1ecc3ce872d0232 0x12e41b587e70ca2) (w 0x2afc287885908fe 0x1954164861315a7 0x2b0c42c4add90d6 0x195451385d708fe)) (q (w 0x1f12561c86110ca 0x1dec2df83f9148e 0x154432887ad0f5e 0x2b74561886915c7) (w 0x21ac43088650caa 0x16941e880cf10ba 0x2b0e2c786d306c6 0x11fc56ec9391241))) (q (q (w 0x179c56988690a1e 0x19541e88ac30bc2 0x1694435886110ca 0x33c42e86d306c6) (w 0x2b0e0358250819f 0xf3406784d510b5 0x2af2067c6d306c6 0x17742f2858d0592)) (q (w 0xf342d480cf0a4a 0x33e41286d306c6 0x1eac3a3877d1515 0x17fc31e82030f52) (w 0x2aec32e88250bce 0x138c432858f07ea 0x1b4e2d285a910d6 0x114c3bec455144d)))))) (q (q (q (q (q (w 0x1b4e06786d306c6 0x16fc53cca790efd 0x19742c783f51517 0x1b4c43088690aa2) (w 0x119a369c86510ba 0xfd41b585bf131e 0x21a44e285510cba 0x2aee1b58466931f)) (q (w 0x14342e180b307c9 0x1e743a2877b0e32 0x119c394872d0f5e 0x2b0c2c640b387ea) (w 0x16a426c88250baa 0x216c2188363079a 0x6ca38cc0cf0da6 0x1c645134abd824e))) (q (q (w 0x195c1b580b308fe 0xf5443285a510d6 0x10d442c886107a2 0xd8c2c7841310ba) (w 0x33c369885b0862 0x10d442c8865131e 0x163c42e86d310b6 0x1b4e43080cf0826)) (q (w 0xd8c38cc3d10a1d 0x2b9621684a5131f 0x1df61b18a1d0ef9 0xdac573c7b708cd) (w 0x143c32a8ae988fe 0x1df42d283d110d6 0x2b9442c841310ca 0x2bae43080cf0da6)))) (q (q (q (w 0x2b8e4308ae310c9 0xd6c3a987a30df9 0x1b4c2c78ae28dfb 0x2b8e57588691526) (w 0x2b8c1b184530a1d 0x1bf2369c0cf0da6 0x119c1d18523091a 0x1c541b583e10eba)) (q (w 0x1dec3c087af0e5e 0x1b4c1f485bf0efe 0x10c4216885b10b2 0x154457183630886) (w 0x217c411885710ca 0x104c2c785710b8e 0x2bac4348a93019e 0x154429d46d390c2))) (q (q (w 0xf9c0d784d08dfb 0x11b4092811f14ae 0x1e0439b872d0e36 0x1ecc3da87ab0f3a) (w 0x256c31647378f62 0x151c116862e8c5b 0x16a4101475d8aca 0x1ec622a85ff06c6)) (q (w 0x2b8e292875d0c56 0xd8c2298a670c95 0x1f12533c5a50bf6 0x142420181bb01a6) (w 0x1ea43d587470a0e 0x1362575c4e30c7a 0x2bac42d843b134e 0x163410b822f0456))))) (q (q (q (q (w 0xf341e883d50a8e 0x1ec41b1886b0aca 0x20942f384550bf6 0x1b4c29280cf0b1e) (w 0x1514237862c934f 0x10f41fa892b0a9e 0x177c07b858f104a 0x33c3698525134e)) (q (w 0x1d141fa85068c5b 0xe8426587350f5e 0xd842d882690b1a 0x104c26184e30c5a) (w 0x21943698525019e 0x2b0c26c462d8c62 0xd8c1e685a90b1a 0x216c29287358862))) (q (q (w 0x21ac369862d134f 0x18b641280cf14ce 0x10f42b2800915bd 0x149441284550f62) (w 0x33c57284c30da6 0x144c1a48ae29587 0x177c07b843d08a6 0x209429284c31586)) (q (w 0x18b442e8ae50da6 0x1cd442d462d819e 0x149406788250c5a 0x1c041ad462d8da6) (w 0x177c07b895a8e03 0x14943ae8ae30f62 0x11fc41280cf0da6 0x24c4283462d8c5a)))) (q (q (q (w 0x138c3d8c3f50e6b 0x54a56fc86b1587 0x1d1c238850b0376 0x1ea42b787ab0a8a) (w 0x184c169863d03fe 0x18f2571c5e712a2 0x862331c5bf0cc6 0x15bc2a2854706f2)) (q (w 0x2b940ff8ad895cb 0x1f9c1fa8ae30bbe 0x11fc4e284990872 0x169443584e315be) (w 0x33c2c7882506c6 0x21a443286d30a4a 0xc41bd4ad98c5a 0x2b8e2a28adf8a8e))) (q (q (w 0x2b8a572c1fd0ade 0x1cbc2334aeb8a9e 0x15343bf83650f02 0x153c2b782310b7e) (w 0x21644e283f515c6 0x104c2c78ad9085a 0x21943698525019e 0x24ec2a6477f8c5a)) (q (w 0x179c0d2493b8a8a 0x3dc075886b0bbe 0x10f42d283d501ea 0x1494067858f06c6) (w 0x16fa0d2c4c30da6 0xf540594ad98a9e 0x21644e2836307a2 0x1dfc42d84350862)))))))) (q (q (q (q (q (q (q (w 0x219406784130b1e 0x1494316893b06ca 0x11bc4c740b38da6 0x143a3bfc0cf085a) (w 0x1cac233898f88fe 0x6941e887a90f56 0xd94067841306c6 0x2cc42e877f10b2)) (q (w 0x18b436985251276 0x177c55c85b0834b 0xd84219845515ca 0x21743bf80cf034a) (w 0x1b4c292893b0166 0x33c41289a70c5a 0x195443240b38da6 0x21a453381a590d6))) (q (q (w 0x33c41280b31526 0x33e0ef87e68167 0xc62219c85305e2 0x17ec323462d82e2) (w 0x4c0948a9e8da7 0x2b0c432472b904a 0x1ea655a847f0eff 0x1ea44d3c6d310d5)) (q (w 0xec426a47a98166 0x1ea455cc85b14cf 0x129455a47a986c6 0x269a3d4c7a910ba) (w 0x4842364ac38caa 0x15041078a7514ae 0x1c143a187590a46 0x121c24083ab06b6)))) (q (q (q (w 0x1d7c38d85071216 0x1e743c087450e5a 0x1eb43d987b50f5e 0x138c32883f506d6) (w 0x15c442f882310ae 0x21844328363077a 0xd8c55c885910a6 0x21841f48ad295cb)) (q (w 0x2b4e05988651586 0x83c53a812708d9 0x146c29d85410aa6 0xf841d083ab0b0a) (w 0x1cb43af871b15a6 0x1ecc3da879d0f02 0x217c41188570ca2 0xdac4298363077a))) (q (q (w 0x21642e38ae510ba 0x2cc4328ac30f52 0x269c1b18ab910c2 0x1d0c54e47a98166) (w 0x1453a866b0aa6 0x11ac1d5841f002e 0x1ca448583e508ce 0x1d3c3d787630e2a)) (q (w 0xdac283874d0e8a 0x75c3e2455387ea 0xfa41fc85150e2b 0x269e08c87e68e53) (w 0x146254ec171099d 0x1c561f483f90e2a 0x2676235899d0a0d 0xda4382c70506b5))))) (q (q (q (q (w 0x146c353853b0e86 0x17d411285dd03ea 0x18842e285e70be6 0x1e7c3b187831242) (w 0x141c2cf874d0e9e 0xfd42a886591256 0x1d342718ab88e9b 0x215c42e8ab508fe)) (q (w 0xef4430885f1046 0x1ea4434886506c6 0x194449686208e9b 0x17723cfc2f10ec7) (w 0x248429d85e70a36 0x1ebc3ce87990ebe 0x154432c87ad0f66 0x17941648612925b))) (q (q (w 0x24b43284ab98bba 0x2b4e434892d8cb2 0x1ac2572c86110ca 0xbd4108835b12fa) (w 0x2484310853d0be6 0x1ebc3ce87990ebe 0x1e7c32887ad0f66 0x196442f882310ae)) (q (w 0x2ae428d88690aa2 0x2b941b4836f0c62 0x129c3f3886110ca 0xef43a68ab508fe) (w 0x1d8217ac7a906c6 0x21a42a8865906d6 0x2ae428d886110ca 0xbd442c87a90c62)))) (q (q (q (w 0x2194496886085eb 0x1e644f889208be7 0x2ad423f86790cb2 0x1ea443486590166) (w 0xbd4435886110ca 0x27141b585f285eb 0x17ce42c886910c2 0x21644348ad115a5)) (q (w 0x21642f9885d06d6 0x21943d4886105ea 0x168612f85a085eb 0x1f9a2f9c7490c35) (w 0x11fc24c84770252 0x1d260b888548d63 0x2ad23a6ca0906b5 0x18b442a4761893e))) (q (q (w 0x1cea3cfc299047a 0xd2428947a98e9e 0x195c42e8a1d0c56 0x1d8442c836b1522) (w 0x19423b0c36110c2 0x1d84435492d958a 0x177428d80b30da6 0xb823b0c2f50bfa)) (q (w 0x2b74432497d824e 0x138c2ce855293e3 0x21644e28aaf10ca 0x217c4118857156a) (w 0x21843b085710b8e 0xbd4300886b08ae 0x27c64f888608aa7 0x219448589291241)))))) (q (q (q (q (q (w 0x2ad442c89c506d6 0x154c42d84d50742 0x179c430876110d2 0x33a2a9c2f508ae) (w 0x102a067c9f1091e 0x143c1b0892983c2 0x154c42e8a098a26 0x2a6a2a9c2f508ae)) (q (w 0x19443d687af0e8a 0x247c42e87e7038a 0xbd423f8361093a 0x1ebe56b88528f5b) (w 0x21841b58ab710d1 0x21641b58ab69523 0x21843b088690f5a 0x1eb62a985dd0a36))) (q (q (w 0x1172557c16710a9 0x1d845484ac5820a 0x21642a985dd0a36 0x24b649683148aa7) (w 0x154e3d68ab50aa5 0xee23d6c64710d5 0x2a462c3858500de 0x1bf643086fd10c9)) (q (w 0x194c43586010c8d 0x2b5e27187ac95a7 0x1612572c12710a5 0x142a576c51b0742) (w 0x138c497c651125e 0x21a4569855295df 0xbd605982f50ec2 0x154e3288a510999)))) (q (q (q (w 0x242a3b0c36b07c1 0x9941284a5186d6 0x135c07982b095a7 0xd8403788250772) (w 0x2bc62ee85e50592 0x2afc287862315c5 0xf2c3268ab915e7 0x2b4c2ee8af106c6)) (q (w 0x26a4292858500de 0x2bc641280b305ea 0x28f40ad831910a9 0x186a57ac299047a) (w 0x21a457189c50a9e 0x1e743758af495ef 0x4c0178af70f36 0x179c4128a3d01e6))) (q (q (w 0x17742fe84570bca 0x21741b0806f0772 0x1cec0b880488f37 0x1e7c42a86ef0e9e) (w 0x16143cd89a88e77 0x2bc417a80b30a4a 0x193439d886a8f37 0x1e6c1b183b110b6)) (q (w 0x2b4c1d08af110ba 0x14942f2858500de 0x209405982f51352 0x2b4c32681a48e77) (w 0x161439d882500de 0x2cc17a85251352 0x1cee04c89c285eb 0x1f123cdc96d0ca1))))) (q (q (q (q (w 0x2640da479f83c2 0x201c4b6c163104b 0x1ee437d869b03b2 0x10140dd86510f8a) (w 0xf9234dc50f0a26 0x1e0423d871b06ca 0x19444e187b5021a 0x26cc0da46fb8132)) (q (w 0x1964434471b8132 0x176c54847b59586 0x2b4e04c87c49587 0x2b0e17a80b31585) (w 0x119c29d838b0e6d 0x1ecc3ce872d0ebe 0x208c42b836b0ca2 0x2164209886110be))) (q (q (w 0x216c28d83630886 0xd8c22a8ac30bbe 0x3a4163472d85ea 0x149e0f98526858f) (w 0x86a10cc1ed0431 0x7cc295421b83da 0x9460f782508a57 0xaca129c1ef04a5)) (q (w 0x7c415842b383e2 0x1cde0f8895a8563 0x2482126c1e70499 0x14bc2ae475f8cb2) (w 0x17de29985f68abb 0xeba1b9c35106e5 0x79c12743af86a6 0x157e297855e849f)))) (q (q (q (w 0x17e22b0c52f0ac1 0x7a415645f98a66 0xaae0f482aa855b 0x168a108c1e50421) (w 0xd5421445a38a62 0x10961aa84248853 0x92a213c355084d 0x79410a424b83ce)) (q (w 0x84e0f28212842b 0x147a290c1eb0a41 0x7ac291451f83d6 0x10be094842e8a47) (w 0x1b2a3d9c65b13c5 0x197453746cb83d2 0x256e0f389dc9243 0x29d24eec35314ad))) (q (q (w 0x197449549e386aa 0x19ae33580049257 0x12336c66d0009 0x199c00246658cca) (w 0x199e33e805a800b 0x38a02dc67b00b5 0x1a7c0fa40e38d0e 0x19f635081f48cf7)) (q (w 0x7d2343c6a303e9 0x1a9c0fa469f8d4a 0xb0636882c083eb 0xd6a350c6ff06b5) (w 0x1ee4328435b8e06 0x197e3dd865e8ca3 0x16a346c7ab0d19 0x1e74344405b8f56))))))) (q (q (q (q (q (q (w 0x38e3ce80e28d13 0x1a0a160c79d0581 0x1e0433346838f02 0x1a3e3a7868e8ccf) (w 0x1aca351c7a30ea5 0x1e9433246a58f4a 0x19f63d2867c8ccb 0x1d52350c7a50d41)) (q (w 0x1e5c35646a78f2e 0x163cb80048d5b 0x1c02343c7970d0d 0x1de43ab46b38f2e) (w 0x1a7e3bc869e8da3 0x1c2a1adc77906b5 0x1d0c39246ff8e86 0x19ae3a1866a8e03))) (q (q (w 0x1ae2381c7430e09 0x1be433646b98df2 0x7b60f680128cdb 0x4a0fdc1fb0025) (w 0x78c00941f383e6 0x7be0f7801283c7 0x4a0f8c1f10025 0x20ec00941f983f2)) (q (w 0x1c1641e80128df3 0x4a385c8490025 0x20140094725908a 0x1d3e42680128e87) (w 0x4a3a9c8410025 0x2c10140138f86 0x3e00782028017 0x1482008c0110405)))) (q (q (q (w 0xd5c28f420386ae 0x14861ab85228a3f 0x147a101c52d0405 0x14b4290451f8a5a) (w 0x148e1e885ae8a43 0x29f23aac1bd14bd 0x195c5544757838e 0x1e0632b8aee8ef3)) (q (w 0x46c23689b90a75 0x1f9c429836b0a36 0x18ac2a783051522 0x1cb432988690c4e) (w 0x216421884530826 0x191c4358861085a 0x2cc17a836308aa 0x189c37e88688e5b))) (q (q (w 0x119c29d847f0a9e 0x146c4c08989142a 0x218417a84130bbe 0x143c23f8ae68dfb) (w 0x1bf42ea85850796 0xbd439684130166 0x123424187028dfb 0x12363da88648907)) (q (w 0x10f407b836b0dfa 0x218417a80b310b2 0x1f1237ec72d06c2 0x10140dd87978df6) (w 0x143c3cec51307d2 0x1e964dd86208f47 0x24643d2855110c9 0x129c43487e71302))))) (q (q (q (q (w 0x1e8c430847f094a 0x2cc37e848d0e5a 0x101456983e48dfb 0x29dc1eb896b07d2) (w 0x1364035825104ce 0x28fc24683b10b12 0x10d41d888590b0a 0x1cb417a80b30dfa)) (q (w 0xd8c21883b88dfb 0x804158472d80de 0x25023d1c0f704a2 0x201c3d08099155e) (w 0x7740e9861b0f8a 0x11fc57184bf0a9e 0x24ea3d0c8690376 0x179c57987a108de))) (q (q (w 0x143c28a87a30bbe 0x216c1e5836100de 0xbd44d4872d0762 0x1bf405985250b0a) (w 0x1d8237ec0b3091a 0x29dc4b5872d8752 0x163c2c887ac8ec3 0x1bf443185510b7e)) (q (w 0x1c5e4d787168f43 0x2b3a3d1c3e90e59 0x149c2ee47a582ce 0x25ac3d147ab8dfa) (w 0x216c42c87b994ee 0x143c435865310c2 0x18042fe8869156a 0x218c1b187ab08ae)))) (q (q (q (w 0x1ee443147bb8dfa 0xd8c21688590dfa 0xd1432547b990c2 0x2016329886b0f87) (w 0x1ee4402877d10d1 0x114c42d850f0a26 0x1df61b187bb08aa 0x1df43dcc43114c5)) (q (w 0x7c23bec6fd06c6 0x29123ddc00f0016 0x6ec0e987e702e2 0xfa43d08864900b) (w 0x29dc33985150f43 0x20f61e885149077 0x29dc33987a10a1d 0x210608b8ad48f43))) (q (q (w 0x1342422c8530866 0xa6442248498752 0x20ec3d084a70fce 0x149c2ef80f7087a) (w 0x21843be83610dfa 0x59c40347a18f56 0x1e863d088689077 0x201c40287a30a29)) (q (w 0x25ac33a89750f4a 0x1e8e53b8945154a 0x177a3d2c3a914a5 0x1294402c43d01ee) (w 0x1e843d58845944e 0x1bf43be83610a4e 0x2a4c42288688f43 0xd8429387a10bba)))))) (q (q (q (q (q (w 0x1df23d0c6fd0efa 0x11fc4f8469b8d36 0x1e8434d88690bce 0x1d8442c469b90b6) (w 0x218428783e9156a 0x1d8637e886310b6 0x129442c87a310a9 0x149c2f282990ec2)) (q (w 0x1bf4431885b10c2 0x1e8434d85fb10d6 0x33c37d88588ec3 0x143c1f484050f8a) (w 0x6ec3d085e710d2 0x170a067c77d0a26 0xc3c2bd47a394f2 0x26bc3b5863f09a2))) (q (q (w 0x215433c8aa50f4e 0x21ac43285910752 0x218c42d80cf0bf6 0x1d8420985e70dfa) (w 0x46423440cf8f42 0x21164a287310f57 0x129425c88590fce 0x104c067847f0d36)) (q (w 0x2a4c43440cf8ec2 0x1a6c2fd81a48d37 0x213633586ce8ec3 0x33e3d08761019d) (w 0x2ae4326819102f9 0x29120c8c5e501e6 0x21643f389450cea 0x6ec0c88abf0972)))) (q (q (q (w 0xf341e585150a1e 0x135c26a815b0766 0x13620c8c3610a4e 0x58418a47618766) (w 0x56c1b5871a8f43 0x10141e587c509b2 0x144c28781bb07d2 0x10d442c8ae910c2)) (q (w 0x1bf443081910826 0x1a6c0c8c77d019e 0x289e1e8848c9373 0x123626a83cd0919) (w 0x1f1451fc099036d 0x214c0dd811b148e 0x1ccc49f8a270a2a 0x1f9c24684131576))) (q (q (w 0x2afc23f84b910b2 0x6444dc8a270a1e 0x33e3be80cf10c2 0x6462ef84550bc9) (w 0x17f4435865310d1 0x26c40da448d8c02 0x92a4d8c3e70efb 0x1984268817382e6)) (q (w 0x1c0c41889e30d6e 0xd9c2cc859700a2 0xf8c2bb857d06da 0x25ac3b687a907c2) (w 0x215c42f8a77128a 0x165e1d4851b1046 0x11dc017813b0259 0x191a09dc0e90a26))))) (q (q (q (q (w 0x29dc435876d140e 0xfa409d88590b2e 0x146c221850f08ba 0x21a209dc5e10752) (w 0x287442c87e70f5e 0xa6409d849d0962 0x115c504413b8bc2 0x298c42d813b08bb)) (q (w 0x4ee37e836310c6 0x29c42cbc76d14ed 0x17723d7c86310ca 0x4ee1b1813b08ba) (w 0x20c435b81730cc1 0xd9c12d83c90e06 0x132c268805106da 0xf8c1f085770afa))) (q (q (w 0x25144b5876d0f52 0x208c42b885f14ee 0x9c42d741738752 0x16be323864b08bb) (w 0xdb4027816b0cd5 0xf8c1f084d10eb2 0x5cc4b587a90406 0x208c42b8a77128a)) (q (w 0x14d443185c70752 0x143c1f488590886 0x10c4216845310b6 0x33c1b1813b0826) (w 0x25e426740cf8dfa 0xc9427681670c86 0x26e61b2893a8277 0x281e1b683671325)))) (q (q (q (w 0x28260da80990f3d 0x1d6a529c51b15d5 0x145252bc2030cda 0x215252fc40503ae) (w 0xf8a09dc3a90276 0x1f143cd8a6f8132 0x4ec403872914be 0x21942c880cf0752)) (q (w 0x68a09dc6fd10c6 0x251c0d9472982b6 0x29d60ef851494e3 0x26fa53ec66d0e4d) (w 0x2aa600780110016 0x152a557c4130bc1 0xd942a78ac3840a 0xea438e8a6e959f))) (q (q (w 0xfa420287c5128a 0x2b4e431850f14df 0x12fc53a8a6f10c5 0x33c37e836115a6) (w 0x29d61a2851494df 0x17ec369864b07a2 0x33c09d886b14de 0x1df63be83e294df)) (q (w 0x6ec3a48ad38132 0x292a574c7c50a26 0x2bbe4298aeb85e2 0x11fc578c4a70fce) (w 0x191c2f383a915d2 0x218c1f4840507a2 0x21ac53788690dfa 0x1df2574c0cf0276))))))))) (q (q (q (q (q (q (q (q (w 0x1932579c09907f2 0x2bcc4324af5868a 0x7643e2880702c6 0x14540dd83a9148e) (w 0x33c37e886315d2 0x1b4c1e88abe95d3 0x4ec4358a6f15d2 0x58c522413b819e)) (q (w 0x77c0ec87e7100e 0xea44314a6f8376 0x2bce0e18af295d3 0x2b4457ccae508d1) (w 0x1e8a568c9450e62 0x2b4442c47a38b22 0xf2c26a8413086a 0x21a4067813b10b6))) (q (q (w 0xe84579886495a3 0x10d426b84d502b6 0x77c3e287e7097e 0x143c28a8361148e) (w 0x1354209846895f7 0x2bfe1bc89be95fb 0x33c09d8afb10b5 0x11fc57c4ad195a2)) (q (w 0x29143f34afb8a26 0x1cc457d81bb03be 0x56c3288945127e 0xf2c26a84d90826) (w 0x2bee08c873a948b 0x2c060dd81df0fce 0x291c3e28a450a2a 0x2c0e20984d6948b)))) (q (q (q (w 0x2afc21a83cb09a9 0x2c145228858960b 0x33c09d885b15a2 0x16bc2d687b4819f) (w 0xd8c24686fd10ca 0x17ec3e1413b819e 0x2a4c434865510d6 0x33c09d8a270a2a)) (q (w 0xd941f040cf90ca 0x123655586408277 0x1f122d6c9790999 0xc0c55446fd87f2) (w 0x16b432047b585fa 0x19022d6c32502ce 0x163c50647c38b96 0x28362c7858492f3))) (q (q (w 0x289e28989290a1d 0x215408b82a5151d 0x77c3f388530866 0x9a42d844338376) (w 0x24ec4304a458b1a 0x2a4e086847a951f 0x2b46323858f0b7d 0x15642ad825d12fd)) (q (w 0x16fc2e1863f12a6 0x2612583c77b0f4e 0x215423482f1054a 0x261623f8ae510a6) (w 0x2c261f1804f09a1 0x107425889850fcd 0x219c1b1849d10b2 0xd9c4ee4985819e))))) (q (q (q (q (w 0x179c2e64b0b86da 0x1d9a587c51b161b 0x70c4c547678e06 0x186a588c48f0232) (w 0x144a529c5cd14a6 0x10ca4c2c869130a 0x10ce0ec880702c6 0x21a44c280cf10ce)) (q (w 0xbc07689be930b 0x135c0368b1388ee 0x2c5e2158b1589aa 0x215458cc2a510a5) (w 0xd941b58a8e9637 0x1f9c04c8b10951f 0x209258fc1df163b 0x17a45774b21928e))) (q (q (w 0x14400d89da95df 0x156c154829f04ae 0xc5418b83e307c2 0x19dc38e85bf0b86) (w 0x19e432889450ef6 0x191c18d858f10aa 0x217c577886b0c96 0x2bbe432882310ae)) (q (w 0x2bbc591c3e90a29 0x135c0ad84d50742 0x78437e8aee964b 0x135c0ad84d50742) (w 0x11fc37ecb2510ca 0x114c25884570fce 0xd8c4c2885b144e 0x2616067886710d2)))) (q (q (q (w 0x201c513c1611049 0x6ec0f081d90f8a 0x16b627685ac95df 0x44e1b3811313b9) (w 0x2c962cf859d12fd 0x144a593c5910b7d 0xd8c4c28b29895e 0x2cb61658aa89657)) (q (w 0x18ac323864b0b4e 0x2152597c6071482 0x56c26c4b3195de 0x2cc259ac3a11667) (w 0x2cac598c651127e 0x2cde1a4862a9657 0x135259ccabd10a5 0xf842098b3b8742))) (q (q (w 0x25144c4871d08da 0x104c23b4b3d9302 0x58c27684cc967f 0x179c2f487ac9683) (w 0x25b64b687c48f5b 0x6ec32881e1127e 0x1f125a1c1d9100e 0x2c760eb81d3163a)) (q (w 0x144a5a2c2d10c1d 0x4225a1c85b1686 0x2d1e0d381a301ce 0x294a5a4c02b08f9) (w 0x11fc4f88859083a 0x219c4c089190f12 0x17a423f8af1019e 0x294a578c0cf10ce)))))) (q (q (q (q (q (w 0x27c44c087891232 0x2bc6578886894a7 0x2d163238b450c99 0xd845a2883d1655) (w 0x2d1241ecb2b019e 0x20f44354b4b87a2 0x20f65a1885b15e2 0x2b5c32580b308b9)) (q (w 0x219c39a83630c02 0x278a22ec86507ea 0x242c1f1836d00a2 0x217c1d481730afa) (w 0x2a943b583f51046 0x2bda0b9c9450e3a 0x80c0b988630a4a 0x156426f87030eb2))) (q (q (w 0x24644b4861b0a0e 0x217c42c8981128a 0xfd4433886910ae 0x1c241b94ad78a6a) (w 0x156400d86a115e3 0x1c7430d890b07c6 0xfd44c089451232 0x219442b885f09be)) (q (w 0x21a44f88535077a 0x2bde42d83a908be 0x1c9c1b98359084d 0x13c06f866d0e1a) (w 0x242c26584cf0036 0x24843a289ab12e6 0x215c1d48af70a0e 0x117443283f51046)))) (q (q (q (w 0x21a44f8853510b6 0xed457f435988be 0x149421c85851276 0xd6443180b305ea) (w 0x219c43489f115ae 0x216c22e83bd10ca 0x117619c880686b3 0x25a428384e50c96)) (q (w 0x248643283f5128a 0xd944d5c41308e5 0x24824f8c90b0996 0xd6642d83590bce) (w 0x1394490c45d0c99 0x2bde19c864c95af 0x109a57fc3390c95 0xd6443544278e9a))) (q (q (w 0x21842928a8e86b3 0xbd4209846706d6 0x1eb63d68a528e9b 0x134402a80d70cd9) (w 0x19b2529c3a90af6 0x174c06c89dd1612 0x1eb42c78a530a3e 0x137c38187070eb2)) (q (w 0xdac1b3836d09c2 0x25a423384690a0e 0x1e244d7876b0e3a 0x260455289451312) (w 0x215c42f886507ea 0x217442c841d1046 0x6c1b947ad90d2 0xfd41f1890b14a7))))) (q (q (q (q (w 0xc6c12b8316951f 0x17b432581f510aa 0x2c26411885f0bce 0x147c58484c50b99) (w 0x1d6454783a9098e 0x156435087030e12 0x16fc2e185510ab6 0x137c270885710be)) (q (w 0x1e24328867707ea 0x1dec4a2871d1302 0x163c57b44c78cf2 0x117c43484c71613) (w 0x264a5a1c4e5100e 0x2d0c4324b4d814a 0x15723d6c7ad10ba 0x1576525861b0452))) (q (q (w 0x1eb45a1c7b110c9 0x21741ac886b10ba 0x131c432435990b6 0x12244348ad70b1e) (w 0x19b438647ad90d2 0x108c02a8ad78036 0x133c48583e3151e 0x26bc1d487a50af6)) (q (w 0x251438e8aa50ed6 0x13c56b4b4f87ea 0x242c1f18a8f0846 0x2b5e1fa84cb099e) (w 0x2941f2801f0371 0x173421184c913ba 0xe8c38187590a3e 0x185c2a88b4f15ae)))) (q (q (q (w 0x208c42b885f0b7e 0x24fc2488489092e 0x26bc4c087890ca2 0x1dec4a2871d154a) (w 0x2482264c3f50cf2 0x13242c78b4f8382 0x25144b483f50a16 0x21a442d87ad10ca)) (q (w 0xf8c0d5850a96a3 0x26bc38e8969099e 0x2d4e1d48aa5128a 0x2d561fa80b310c6) (w 0x25144b48b4f0a15 0x16141d084ca969f 0xbd4292841316af 0xfd45aa8b4e96b3))) (q (q (w 0x2d44433886510b6 0x14dc2df4b5b90d6 0x1dec2bb8a8f1216 0x251433c876b0e3a) (w 0x2cc43183a9154a 0x2a3e24484970b1e 0x13fc433886515ee 0x1a8438484e5100e)) (q (w 0x124442b885f09c2 0x10b45624b5d892e 0x8e40ab4ac58c02 0x2d445ae8b5a96bf) (w 0x216c434885d06b2 0x11fc3d8435990d6 0x1dda5a8c86510ba 0x7142844b5b8cde))))))) (q (q (q (q (q (q (w 0x28c65188b4496bb 0x294a535ca6b09a1 0x1a841f183e10e12 0x2ab25b0c49709fe) (w 0x2cc4338b638bd2 0x89430e4b658b1e 0x147a5b3c55b0b8a 0xaec2e7861d0aa2)) (q (w 0x1d645b381f50572 0x19042cf859d0e06 0x19cc24b84910c7a 0x1ec43c48919133e) (w 0x17a44c08aa514ee 0xbac1704b6987ea 0x27740fa80d701ba 0x167c1b7821f0422))) (q (q (w 0x16fc2e28ab70a7a 0x1aac3ac85510a42 0x1334350870310c2 0x125c24883a316b2) (w 0x1b7450a89af0ce6 0x2a9453b87b114aa 0x2d941fa86511302 0x2da443382f50826)) (q (w 0x215c41184e310ca 0x2956434886310be 0x17a45b485910c79 0x2d96552899f09c6) (w 0x2d9426184fd06b1 0x217c42b882310d2 0xdd44d585cc96d7 0x154430b88610a3e)))) (q (q (q (w 0x1d64484825f0b8a 0x217c35987030ee6 0x2db623f837f10ae 0xfd45b683a313e1) (w 0x21a44e2849108fe 0x1e243d4871d16a6 0x215c4118b651302 0xfd44a28b6b10be)) (q (w 0x29dc33987b10992 0x1eb443544c990d2 0x217c42b882316ca 0x2be23d6c4c910d2) (w 0x2d142c784c7083a 0x2dac1af87310b8e 0x21ac3d684c9128a 0x215c411886916ca))) (q (q (w 0x87c0fa44c790be 0x11cc07884408993 0x43423b47ad88f6 0x2dae28f85ce96cb) (w 0x1512263c4c710c9 0x2dbe2928b6d86ea 0x16fc2a7855110c2 0x29dc5a9867310c6)) (q (w 0x163c5aa8b7187ea 0x104c3a484cc96ab 0x149455b836508e6 0x218c55289af0a36) (w 0x2a4443283f516a6 0x2d4c431835906ba 0xfd423f84c309fa 0x219c4e2886516aa))))) (q (q (q (q (w 0x11ea3a4c869098e 0xbac30e4b5586ea 0x87c10881f50bea 0x15441b7853d0b8a) (w 0x208c42f8861156e 0x19cc4c08919142a 0x2a425b9c86514ee 0x1d642908b730a4a)) (q (w 0x167435087030d56 0xd745b8858f0b3e 0x217c5a9886314aa 0x124424b84c310ae) (w 0x21a42638867138a 0x1d263a4886507ea 0xf8252ac35d1521 0x252a529c3e314a6))) (q (q (w 0x29545ac494b86f2 0x1ec252ac4c30a4a 0x2ae23a4c8650e92 0x5c1f34ab98a4a) (w 0x218a5a9c36d08d6 0xdd41d48b59923a 0x153c2a8886116c2 0x29dc38e86730b7e)) (q (w 0x13fc2448a8f128a 0x217c24b86a10e12 0x163c26f84e110ae 0x14942c24a8f90ca) (w 0x201c5478af696e3 0x2714271886b09ca 0x1d2443484c710ce 0x218c5b780b2951f)))) (q (q (q (w 0x1a843848a530752 0x163c2df854f0ab2 0x218422f885710be 0xd744dc890a96df) (w 0x14942c28a910742 0x21845b78a5315d2 0xfd422f84c310d2 0x217c350870910ca)) (q (w 0xaf42fb49b990ae 0x15443af8ae98c42 0xdfc1ad87911372 0x246438e867306b2) (w 0x21944c0894514ee 0x13f4434885710be 0x138c26f84e10986 0x2a3c26388670e92))) (q (q (w 0x180421685dc86b3 0x2ba6574861a9373 0xd3a5b7c5e715fd 0x13144854b738672) (w 0x5cc5ac44c588ce 0x1d6443388610406 0xdac42b885f0e06 0xd6c3c88ae90a9e)) (q (w 0x1c74262836506ce 0x26044a289891232 0x138c270885710be 0xd6442c886509be) (w 0x2a3c263874910d2 0xd6630185de82e7 0x13161e283c107c1 0xf8402980170cd9)))))) (q (q (q (q (q (w 0xccc32544c787ca 0x2a3e1b285448e93 0x119c23580db0851 0x11ac21084c696b3) (w 0x1d04359836708ce 0x2ba25bac4fb0e7e 0x1a8c2a2878f0a9e 0x1e3e28d88610406)) (q (w 0x36c21484c70e4d 0xd9c214c46708d6 0xedc26c4b7787e2 0xdfc1ad4b7982f6) (w 0x2d64209872305ea 0x219c42b885f08ce 0xd8c21882f486b7 0x170c12e863e8e47))) (q (q (w 0x173c15b81f50b3e 0x156438187590a3e 0x17a45268b670c36 0x267c4c089190f12) (w 0x2d6653b8673154a 0x2dee2df86390c35 0x219c1ad83651239 0x215c42f857116b2)) (q (w 0x21844c089891046 0xaec12e832a96fb 0x17a4526863f160e 0x7d44a9824a8657) (w 0x1ebc2bc83ad04ae 0x16442e1832b0406 0x215c42f8b7d10c6 0x267c3b586791046)))) (q (q (q (w 0x219453b8673154a 0x1ad437985510eb2 0x156c2ac86b30e06 0x13cc2778b7b0a9e) (w 0x246442b885f09ee 0xfd453b86731302 0xa145b94b0790ca 0x2dee1e48b738b86)) (q (w 0xb9c0e0880716ea 0xfd4411885710be 0x2dd25bec86b0376 0x208c42b885f0382) (w 0x2dfe19d8aa896eb 0x11a42e582e110a5 0x2dd41e083e3035a 0x194436e8b7d1496))) (q (q (w 0x19cc38e89811312 0x25144b4850d14ee 0x55c3f34b8187ea 0x1884086813305ce) (w 0x153c1ce839908d2 0x1d3453685450826 0x219c214852506ca 0x262441188571702)) (q (w 0x6ec38e89811232 0xfd44a289690a1a 0x21644e28b0710ca 0x11a23a6c17310d2) (w 0xf8c2bb81ad0b92 0x292c5ba83c90782 0x1dac4c0898916fa 0x29dc339871d154a))))) (q (q (q (q (w 0xfd44a289690a1a 0x1acc39f84fa94db 0xf043c785768e7f 0x217c0e0873f0792) (w 0x2ddc214836510ae 0x21843a6886314da 0x24644c4882310ae 0x1c74552876b1302)) (q (w 0xfd44a289690a1a 0x21644e28b0710ca 0x10a23a6c17310d2 0x1d7c55b84670b92) (w 0x215c3a6853506d6 0x21640b988691046 0x24644c483f5138a 0x21944a2871d1302))) (q (q (w 0x1d342238af88e9b 0x21644e289811312 0x173407084248e9b 0x247c589478f8b9e) (w 0x135426b83b70762 0x10dc0bd89be94db 0x3a55bc4d509b2 0x4ac23e4af98662)) (q (w 0xf8402983ae960f 0xf3c0654b7587ca 0x1f9c0e7891f16fb 0x19b423e810f004a) (w 0x6cc049809f021a 0xfc42818707036a 0x208c42b885f07d2 0x13dc40384ef09e6)))) (q (q (q (w 0x2c1c3f34b81802a 0x14341f081c506ca 0x2c4c3ab87c51702 0x56c0368179137e) (w 0x10d426a84d70742 0x170a583c4f7100e 0x1acc2c886f30656 0x21943af855916b2)) (q (w 0x219c2f4861b1532 0x13dc27984ef160e 0x21a4411885710be 0x19e43a6817310b6) (w 0x260448c8651127e 0x25a438e8aa5133e 0xcae53b8673128a 0x7044038b7b0e7d))) (q (q (w 0x292c30d82e70ab2 0x260448c885710be 0x6ec4358a770ce6 0x1bce4a289690a1a) (w 0x179c32581c108b9 0xfd4286886b0de6 0x2dca22ec94512d2 0x2d1440382e70b1e)) (q (w 0x117422184f113c2 0x21941fa850d0376 0x260448c88690b8e 0x29dc339894512d2) (w 0xcae0b9832b10d6 0x1176395812b153d 0x14341f0836508fa 0x135c1d0806d1532)))))))) (q (q (q (q (q (q (q (w 0xcac433843509aa 0x1d344a2871d12d2 0x28ea195c17310b6 0xedc1b189bf06ea) (w 0x252c55b44f18762 0x217c4308b610742 0x1f9c248845f10ae 0x26fa379c47f0932)) (q (w 0xec45368a3b086e 0x4ac55b472b876e 0x2dd41b2847b0e56 0x13fc379851d10c6) (w 0x215c42f86b30e22 0x12643f384970922 0x201c279885b08fe 0x1e2438e878f09ee))) (q (q (w 0x20c43908981128a 0x215c42f84f30bd2 0x1bce248849708be 0xebc5ba800106e5) (w 0x1acc5b087090e22 0x13fc24884970d42 0xd9451d8ab68003 0xef427a84c5100e)) (q (w 0x29b421b84f10002 0x117c42b885f0ae2 0x218458b84990fce 0x6ca000c85b08fe) (w 0x15d456444f5821a 0x29c426382a90ba6 0x13d423d836510aa 0x135426c841302b6)))) (q (q (q (w 0x217c3838b610742 0x11fc22f882310ae 0x13fc2808491092e 0x26043c48651127e) (w 0x92a154c9450e3a 0x174435281f5053e 0x1c2437f805104ae 0x15ec20986170ab6)) (q (w 0x16fc2e183e314a6 0xef41e483c114c6 0x219400088630552 0x125c22f882310be) (w 0x1dac4c0878909fe 0x19cc4a2871d154a 0x1d34434832b14ee 0x1682000c17310b6))) (q (q (w 0xaa62df85c50792 0x217c2b888650aa2 0x11ea27ac86910ae 0xf042bb457586ca) (w 0x165426443c98792 0x14f443285bf0b8a 0x1c843c785ed0c2e 0x14741e487031062)) (q (w 0x19cc00084f510c6 0x29dc50a87890ed6 0x217c3798981154a 0x1d3422f882310ae) (w 0x13fc248849702e6 0x2c52000c8690656 0x443343c9886a 0x1d34195847f0792))))) (q (q (q (q (w 0x2d0c000c17310b6 0x13260e088068657 0xf9a27ac3b10e45 0x2c6c2e945a19676) (w 0x1a961ba84728d43 0x29f2379c26504a1 0x17342e7878f01c2 0x15040258617041e)) (q (w 0xd944df88530a76 0x215c3588473005e 0x1244244847f1046 0xe942cd8576841f) (w 0x19b433087070cf6 0x26fc15382090096 0xdbc23d812b10a6 0x17b429d853d06ca))) (q (q (w 0x10dc2e685d30c2e 0x215c42f820f0826 0x124424b847f1046 0x147424c87e710b6) (w 0x153c5b6420f90c2 0x163c2d285bf06c6 0x163c5a245778b0a 0x146c2e686170b7e)) (q (w 0x10dc21584f10aee 0x12643f38a6d0826 0x13c64e2886710d2 0xedc485845d0ae9) (w 0x16fc2c785850742 0x13c443085290aa2 0x217c2b88b6910d6 0x271423f882310ae)))) (q (q (q (w 0x21a4195817310b6 0x19cc38e89810f12 0x25144b4850b14ee 0x219c43283f50002) (w 0xd9459d890a89e3 0x2adc264457588e6 0xd941bc890b0742 0x2b5430c85d08993)) (q (w 0x11ec0868b1b10a6 0x11fc2ba84130992 0xcac0b9885b138a 0x142c38e89810f12) (w 0x219c1fa894512d2 0x83c434800110ca 0x271443384f110c6 0x2854434832b02e6))) (q (q (w 0x2a943b589810f12 0x201c0bd84dc841f 0xd9448581c10742 0x10d423b847308ba) (w 0x1c744b4850b041e 0x443283f5128a 0x5cc42d89c508fe 0xd742d840018656)) (q (w 0x2dc42c680b304d2 0x179c2ef41738a4a 0x15341c88546841f 0x13261af86128657) (w 0x11ea26ec09f1325 0x25c40d944f186f2 0x18662ea8a908b37 0x1ac626c80f5087d)))))) (q (q (q (q (q (w 0x1bfe1b083b114ce 0x1f9c53d8aef0a25 0x2174328893f0dfa 0x18fa37ec8690002) (w 0x120c337859d0646 0x147c14f87590eb6 0xdac23085cd0ba2 0x1f9c56683e116ce)) (q (w 0x215c42f847f091e 0x19cc37e85e91046 0x1e2448c899f0e3a 0x2604552894514ee) (w 0x216426a83a110ca 0x442e857110d2 0x78458f87c48907 0x217442c886912be))) (q (q (w 0x104c21f80f50002 0x26141af860d0906 0x219c000885d0dfe 0x76441e448390d6) (w 0x2c74517800110ba 0x217442c885b083a 0x16b440388690002 0x216c20e886b0bd2)) (q (w 0x219c241886910b2 0xd8421f84d48907 0x257c59583cb02f2 0x201c0ec8a2f0a2a) (w 0x21942c8863f064a 0x267c43488670bd2 0x442e8863154a 0xea40b884d08b5b)))) (q (q (q (w 0x16b442d841d0c1b 0x120c4318aa5135e 0x2154435886710b2 0x4577885c8907) (w 0x17840ad81808b5b 0x16dc30e46fd89ae 0x24fc2d68a2e8e9b 0x442e80cf0ca2)) (q (w 0x119a241c48310aa 0x2bec3e245ad8826 0x1a8c101475f83c2 0x25c648e88609297) (w 0xf941d4836b10c6 0xe343e2809907c6 0x26161f48407072e 0x27161f6859d0b7d))) (q (q (w 0x27861af838d0f59 0x1742529c10d167d 0x29f626b8a6d8826 0x129c52689bb0fcd) (w 0x13624ddc51308fe 0x2cd41f14a9f8742 0x26ec0dd8099104a 0x19d4000885d0906)) (q (w 0x219c43489450e3a 0x26ee43283f910d6 0x26ec42d84331079 0x219c4348a470f8a) (w 0x10ce000885d1656 0x20944dd816310b5 0x7640f088070f8a 0x442e8a2f0376))))) (q (q (q (q (w 0x10ce21989450cea 0x144a41ec51f0b99 0x120c21980cf0946 0x2d024ddc00110ba) (w 0x20942098693135e 0x216c1c6816308e6 0x33c25183c90a1e 0x7640f088070f8a)) (q (w 0x120c21989bb0376 0x10ce000885d10d6 0x2cac1e883611689 0x21742198a2f0a2a) (w 0x19d450444838002 0xf3426c894502b6 0x442e8433168a 0x10ce1b084830376))) (q (q (w 0x76440381e112d9 0x10cc42d89450cea 0x6ec000885d1656 0x2c043e244338906) (w 0x120c287840712db 0x26ee219800110ba 0x3407a83bb09b1 0x21721ddca63087e)) (q (w 0x1f9c0dd80010ebe 0x21744dd84b7087f 0x216421984830002 0x120c0dd86fa8ebf) (w 0x143c20387c507d2 0x2174219875f0946 0x28bc06744338002 0x120e000885d0866)))) (q (q (q (w 0x42a3afc985019d 0x26160ab815901ca 0x101c4ddc96d10b1 0x10cc067850f0792) (w 0x2826000885d0906 0x128c25b843f10b1 0x217421980cf1412 0x29ba21fc4830002)) (q (w 0x216c504c9450cea 0x442e8483087e 0xfa42038796956f 0x33c55b88590a1e) (w 0x6ec000885d0866 0x282442c4ab78906 0x10fc42d8ab70946 0x10cc000885d019e))) (q (q (w 0x158c51040018906 0x10fe2f386288867 0x120e5ba870f1061 0x2944243836b0782) (w 0x157a504c44b07ea 0x13bc2798a518ece 0x142c28682270716 0x19cc4b485bf0b86)) (q (w 0x8621c5ca77128a 0xe844f64ab78062 0x27b626b84d90826 0x2ade2a38ab70a89) (w 0x18bc566c3050fcd 0xdd4254847a95df 0x2c0623f862a95f7 0xd8a589c75d156d))))))) (q (q (q (w 0x11bc24f84d50762 0xc45898a33071e 0x214a018c5450a8e 0x28ce21085d3054e) (w 0x20c435186610a3e 0x110c58b885906ce 0xf8c1b1801b013e 0x16141d083b11216)) (q (w 0x158c2df89c50b1e 0x215c42f8b130a9e 0xfd429a85711046 0x20c45198660962b) (w 0xd9c00d809f0886 0x216448583e306c6 0x135423983a10762 0xfd4411885710be))) (w 0x1467 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644046894),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,515043509127709532471063355532),(23,118761685926023),(24,9187537022178641592539),(27,3122240455364105195389349438561857214248787978),(36,12765709902292852490266),(45,126033247002113479417102347),(89,1094505017351143470),(103,133605763907630),(113,127242468005662085500534803),(137,16617195862012337758505627821839409158),(155,16616688732438838669006218255830958086),(157,183631797157962),(185,9298253517067185111086),(191,14631010459),(192,1414228693312036890),(200,133605831123122),(210,16912490542),(216,36572035410388215885144078),(241,80273610948643),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194621209362531),(263,133605830836341),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912192706764806),(268,11275657350),(269,15436406918),(293,10994520702001000833034),(294,10994736874783114616842),(295,10994736881380184383498),(296,11544125578),(297,15704883371),(340,4103511361706824287961998168311513385435463746),(341,11289920813158069854226),(342,11289920815357093109778),(344,12081062034),(345,16241819827),(352,127243722429311588778786836),(355,116560246309013),(378,1094503916161794094),(388,136351858401432),(405,127008761258150),(428,1139544311555596466),(429,56829263468339544744214227589519687726),(441,12027736550504451858438),(453,174245343485123592135601583605498446888992),(461,65591900464948588764602508),(471,12175328519691929477130),(477,8929278094399113953484),(484,1094495120471547950),(530,12470404365078758055954),(531,2312442308819152052944432278290450),(532,465561775529085388878530137027915274534946),(535,118211795427475),(537,76171514204268463277113545),(543,136904768422005),(558,7932780071111652392993),(570,7933045819780329840787),(577,55497419007053436558229601451265015874),(582,576529479565541436),(610,183624683593798),(611,1012735900393173226457181380626),(612,1135043461982527668),(622,2028448957264014187361744988528646),(632,1040450275608019079),(634,8966176086145422131246),(655,194620672491619),(656,194621209395299),(657,130307833077932),(659,15705358563),(660,16242229475),(661,16242262243),(681,576511335945879578),(686,7627077366491404415415201427030088),(687,13282196222757367775272),(688,13282196226605859799080),(698,100953386584621551977373793),(699,500937685709926369651102263404875366670416),(715,2973824),(717,38689205310393581574504470),(720,1504322686158422030),(721,13429788193594314162220),(726,1540347076943732806),(727,139104597393612),(747,9187577553475373555912),(761,13023977843319485825112),(763,13724936101522781667380),(764,13724936103172250435636),(774,1558304301049856059),(780,74055672631994579100000460),(790,1414180314733232170),(808,3539072),(815,14905550244087023403104),(816,14351864145614343323654),(817,316950433269073898775002185808),(818,14499438098204019736582),(819,128451098641342737766514699),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,3481969),(826,3514655),(827,3547451),(828,3383424),(829,14315123789751604543522),(830,14499591230488700059682),(833,3481873),(834,3514641),(835,14647165183078376472610),(836,3449113),(838,3416349),(839,3514653),(840,3383583),(844,70370891874318),(845,16644055086),(847,14794739135668052885538),(848,1666395090623021102),(849,3187043),(850,1040450275608510665),(851,3252579),(852,1139547611231617208),(854,3252519),(856,8929210537655790100682),(857,14647165200672710262850),(860,3350827),(861,1661854653933240334),(863,1400645325454360590),(864,2482304),(866,11179303431549678649392),(869,282280554095039643588122443794),(870,963869287847886934),(872,3285347),(873,139104933011692),(875,138548666703896),(878,3547447),(883,3121467),(884,2580783),(888,129758144315491),(889,12684976266),(892,80273610948709),(893,7969961784136524103697),(894,94909679945351480543248443),(895,1090000317138518221),(896,3318099),(897,14942313105852063088706),(898,1035908187906162790),(899,15052993570294320398402),(901,1089951383434608754),(903,3187019),(906,8302007697008056999982),(907,2842959),(908,130307229155533),(909,360326455244308497),(910,3514703),(912,3187027),(913,8966176086145489240110),(914,80273610948720),(916,846764701413113883),(917,71032472544649282401280046),(918,12322906983029065572432),(920,3514711),(922,576514084792107088),(923,12416606354),(925,70370891841553),(927,2515266406971510306941989988876316),(929,702641815480746012),(932,16980541621),(934,930969599633468180381940777009),(935,1116972981198831736),(937,1053922586415644778),(938,3210003717241516040217),(939,576514084523163665),(942,1121523315976634537),(943,100954272068866180161134638),(944,120410281820299),(945,576527279736946744),(947,13318999627365622546498),(949,3416427),(950,3481963),(956,563003285842886688),(958,360328654267564046),(959,4722929486155488100398),(960,563003285842821152),(963,3039535),(964,3449203),(967,916177787583101432530488442964),(971,65289927007730390995943456),(973,2744448),(974,68010047315151566211645486),(975,123705863028752),(976,1414163272303001629),(977,4722929494952654798896),(978,576519582350270546),(980,3514715),(981,1540279456911474713),(982,8929206035155875692742),(983,8633652755974427590702),(984,576522881220706392),(985,13872496542762679066649),(986,136901614207022),(987,2809984),(988,1094503367010066636),(989,810746350761476242),(993,940873120095320660024565923891),(1010,684627416971264024),(1026,73753441132045579415355603),(1042,157232310468625),(1044,80273610948662),(1046,80273610948666),(1048,14315123807345938333762),(1050,981864992377716826),(1052,1008886590141939808),(1053,702611573608661019),(1054,111838699131638170830815314),(1056,576491542320398361),(1058,576509136654188569),(1060,1558304301049856026),(1062,11326598117525976858630),(1064,1135006073687965820),(1154,1094495120471548102),(1155,1008885488952279089),(1156,13429788191944845393964),(1157,1504264404458881094),(1158,119311240405195),(1159,1360113478899417105),(1160,3088743),(1161,2941231),(1162,9150621011627119288416),(1163,1288079525166710806),(1164,3449209),(1165,123151745507355),(1166,1094503917638443206),(1167,119311441690777),(1168,139104058982428),(1169,126458467762203),(1170,38689205292379183065022478),(1171,194065949966350),(1172,1013424828815311009),(1173,34156139369260889183813712),(1174,576493741612089370),(1175,576514084792041504),(1176,2891904),(1177,576514084523606048),(1178,3481959),(1179,1914086473058533414),(1180,3088512),(1181,1117019716349132998),(1182,3023183),(1183,3547423),(1184,238046415110158),(1185,11142297321521979711530),(1186,3506304),(1187,2351232),(1188,2482463),(1189,213862662848611),(1190,1288079525166710798),(1191,11142315338119512449038),(1192,1135043461982617785),(1193,14020088512500382261301),(1194,118211527385238),(1195,166578159304718),(1196,1288082823433101326),(1197,2170465435547780508135207559380998),(1198,1139498677192310924),(1199,123709756276890),(1200,123709756227737),(1201,1139547611231568050),(1202,103914385932346),(1203,963850593868234838),(1204,3514721),(1205,3481935),(1206,8301759991882732724270),(1207,2744623),(1208,8966176093291911364654),(1209,3383643),(1210,3416379),(1211,2580767),(1212,13577871088677286715472),(1213,1134987379708313724),(1214,1396163716999209010),(1215,2028448957264014187371642338213922),(1216,3440768),(1217,3481903),(1218,534854176828936409132123234440),(1219,1292563883072208918),(1220,3449175),(1221,3247018815222586720270),(1222,3247018808625516986390),(1223,15101198425),(1224,1292563883072307222),(1225,2028448957264014187361744988487686),(1226,576487143736918030),(1227,3547439),(1228,1950085030084919310),(1229,1117015867252219958),(1230,316941969902780279295553617942),(1231,3416445),(1232,1121530462063755417),(1233,18136064257745605194104854),(1234,1139547611231699122),(1235,83568722558999),(1236,1094504467595583658),(1237,118761685827667),(1238,2892111),(1239,3416411),(1240,333304857480085518),(1241,157785287868430),(1242,16644833409),(1243,136354475286582),(1244,1139544311555875029),(1245,8301998692009906274350),(1246,3247018808625516953614),(1247,80273610948654),(1248,1771099121151471960078),(1249,70370891841550),(1250,13577380167729594302541),(1251,9298167939323382202461),(1252,129206173802669),(1253,138554371612844),(1254,94905289007684416478355482),(1255,3039547),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1035947767102824487),(1259,35063091961344752762634262),(1260,1135043461982617789),(1261,2028404384168011861222355525255174),(1262,247615514018863101733507317766),(1263,13873000952519625441336),(1264,8929206035155875668169),(1265,2028466291749516060052333485178886),(1266,3416435),(1267,11142315338119445266446),(1268,14020628948305098670140),(1269,13651153631026661179442),(1270,916185046192895401651203825762),(1271,129207784038539),(1272,7018540732099647468811142482845770),(1273,16979501117),(1274,1117027414004408500),(1275,12507342870528068485154),(1276,16980082805),(1277,32644945066126123295129626),(1278,11585073225236054728730),(1279,13355929156954310008879),(1280,2974007),(1281,16980082797),(1282,1950091627960090666),(1283,2028456387322249135360833805762570),(1284,454636019702004712985667672678885009055810),(1285,139104932765884),(1286,129207784521837),(1287,7416487435123968778406),(1288,114852675792884724251983932),(1289,111225898334040836727767088),(1290,3449191),(1291,118211594494102),(1292,134704738697416),(1293,123709622509772),(1294,136904298930380),(1295,119311240364231),(1296,9298280542513307254996),(1297,136904768684149),(1298,136903694131305),(1299,1288061931168702481),(1300,6383294111765882896523),(1301,9150598488137598763160),(1302,136905573728361),(1303,15101141152),(1304,1139547061408858329),(1305,276897381643281215497110205300453625518899132245835822),(1306,3023201),(1307,1094495120471548054),(1308,129207314784410),(1309,968386083359498375),(1310,133605361361050),(1311,157232310435857),(1312,136905573990569),(1313,9664118799),(1314,9298226495469085360330),(1315,15101173905),(1316,10551947470165225160721),(1317,576527280542253112),(1318,4722929499351238246456),(1319,576514084792107040),(1320,2434149150677748508063339809095720),(1321,118761684885527),(1322,856727958136946414655665561646),(1323,282281160218219458583758716934),(1324,127007620407462),(1325,1099011915513651410),(1326,1292566082363932698),(1327,123708816728209),(1328,1121520016703504534),(1329,128657559011532),(1330,2066283061724913516558),(1331,129207314825421),(1332,123709555384477),(1333,61484137894018148777336250832507191355),(1334,1666447868389384242),(1335,10552551008594815541294),(1336,70370891874326),(1337,1288108661889302550),(1338,15101198525),(1339,3473536),(1340,3022976),(1341,123709622419609),(1342,13651576987533643243570),(1343,1288061931168702486),(1344,7933050323380293140618),(1345,702645114417455128),(1346,1139539913509281994),(1347,111225898279994892151955529),(1348,12987084350772745044000),(1349,576522881959002192),(1350,38689205292379185883955232),(1351,127558852821063),(1352,1062978719844090060),(1353,118761685827607),(1354,13577380161132188991585),(1355,12987084341976047886368),(1356,6510223406),(1357,12987084341976047665184),(1358,1558296054712582203),(1359,14698102859),(1360,576509136654090262),(1361,576510784042172438),(1362,3408000),(1363,4722929486155286315037),(1364,98967590600750),(1365,3121280),(1366,576529479565672540),(1367,134156727500883),(1368,55616491349509745386070151),(1369,15200693646216236204092),(1370,1035946675981140168),(1371,127558852821160),(1372,76171477315286115515269330),(1373,1540287703315832914),(1374,1288077325875019802),(1375,136904298914000),(1376,576509136654090295),(1377,127558852591655),(1378,76473524181140849449738393),(1379,10470252679),(1380,576493191252230170),(1381,15101264025),(1382,136901613174808),(1383,127000640020519),(1384,111230510555995866512818256),(1385,360328654267564049),(1386,576491542320398358),(1387,31608697288277596418337443851041531193861811486754),(1388,13577853047339735679056),(1389,15101198369),(1390,4722911482203815600216),(1391,8560329705974331408583),(1392,1950088878576943126),(1393,1044962122311319752),(1394,5838848023),(1395,576509136654188614),(1396,7627107077052457967525339046019156),(1397,4722911482202137485337),(1398,129758143471691),(1399,1121523865059967000),(1400,14462706768234112671750),(1401,508947441568129041),(1402,16980476065),(1403,16980476061),(1404,851274898848587915),(1405,1121523315238314134),(1406,12618559345792308142102),(1407,16980541597),(1408,136905573728345),(1409,14698102867),(1410,9187573047126564462797),(1411,3925385819708426063824624989416094934047064110),(1412,16979828845),(1413,247615514129584100224161562642),(1414,1666466560019808338),(1415,1666466567536140370),(1416,4464503924086947323918),(1417,1121523866068074712),(1418,2268368801285638291738216294174239293418447622583159103534),(1419,986407080080089134),(1420,63225878437934),(1424,70370891874321),(1425,15100805201),(1426,20771479616325677961960456857401491490),(1427,111225898334040836727963728),(1428,136904298897568),(1429,1013422079767216174),(1430,851282045942693934),(1431,9335174026811361894446),(1432,123705863700526),(1433,14698496027),(1435,136905573990561),(1436,1288077325271040026),(1438,8080250412871212122134),(1440,1558314196654506013),(1441,576514084792107054),(1442,1139547061408858324),(1443,64080005226082965445083276),(1444,968389378673074311),(1445,9335169527059756753101),(1446,2028448957264014187361744988528650),(1447,76473265530342171000569902),(1448,1008925622133293102),(1449,12619077197077225750535),(1450,1040450275608436886),(1451,104580791318338377941213266),(1453,13466573562360965169186),(1454,12987084341976316444697),(1455,70427898814747242860322966),(1457,4722929499351238410332),(1458,118761685925911),(1459,931042135440921994812029796393),(1461,111838699131638170830815282),(1463,16979828853),(1464,1094504467595583690),(1466,100957481266341228285886534),(1467,465561775529102720643579949160223975424034),(1468,129207314391179),(1470,62871706699349633019265160),(1471,9334903776195881705518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209313,get4 s2209313 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209313 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac28581c51599 0x104c2e685e70c72 0x150c2df89c51466 0x1e24000854f0ac6) (w 0x29dc339896b1302 0x146c1fa894512d2 0x28cc27987b09637 0xe84485836508c2)) (q (w 0x115442c85cd09aa 0x189c1af8b170bce 0x2c5428d8b1b1442 0x1e2443588670002) (w 0x29dc339896b1302 0x2b941d88afc9467 0x12ec259885906c6 0x14340e287e7095a))) (q (q (w 0x21941fa8a3308fe 0x26044c4885d0002 0x11b2519c94512d2 0x1372572c421023e) (w 0xf9c20b83f107d6 0x2d4c572846707c2 0x127c1b144dd86d6 0x28242854afd8952)) (q (w 0x2cf41f281ad0a1a 0x29dc4b5857106d6 0x2c561fa894512d2 0x20c42e882a70cc1) (w 0x142c249863910a6 0x1f9c209845d0a1a 0x27c395847308f6 0xf8c1b2836f06d2)))) (q (q (q (w 0x16141d083b71216 0x153c2df89c50b1e 0x215c42f8b171442 0xfd443588671046) (w 0x1f9c0e2850c962f 0x216458b84ad08fe 0x14a443283f5162a 0x19cc4b48a3310c2)) (q (w 0x29dc4a2878912d6 0x442b885f1302 0x942519c85b10ba 0x16342d48b1780d6) (w 0x10dc23945a98b0a 0xedc1b189bf06ea 0x120428349bf8762 0xe3c5714b1b89de))) (q (q (w 0x12cc1b14b1d8a8a 0x27c5a64b1f8976 0x2b9426e83e70902 0x13761f583f106d6) (w 0xc5a59ac7b50c51 0x2c3c3134b3b82c2 0xd8c23085630062 0xc61d083b107c2)) (q (w 0x2bba358c6b109a9 0xd8c2868563038a 0x216435883b10062 0xb42a5403190ce) (w 0xd8c27883790ac6 0x2cb24dfc3b1137e 0x192c3158a411392 0x15dc28d85cd0bce))))) (q (q (q (q (w 0xc42ba8413137e 0x21941fa8b2f10ce 0x169c4e4864c8063 0x19cc4b480308aef) (w 0x29dc4a2878912d6 0xd8a018c0011302 0x12cc4dfc64d0b4a 0x201c3f383390976)) (q (w 0x25a428681c1038a 0x11fc00083f5128a 0xc601888650967 0x153c29b8b0d0c4d) (w 0x143428584930552 0x11ec3f3841308ba 0xd941b4872b08e6 0x217c1d083b707c2))) (q (q (w 0xaa61fa857110ae 0x13642bb8b170b19 0x217c58a88590552 0x26043c4863110ae) (w 0x25a453b867312d6 0x442d8865128a 0x1176182862e8553 0x14a443284b30551)) (q (w 0x2174433803110c2 0x1172018ca3310b6 0x7142df87e70a9e 0x217c33c838b0ef6) (w 0xaa629a861510ae 0xaa2249c22714a1 0x4435886507ea 0x1cae0bc84d68a6f)))) (q (q (q (w 0x21ac43285910a6d 0x215c42f838a8a6f 0x429a886b0c2a 0x153c58e438b87ea) (w 0x12b433c877b0b7e 0xfd400081c50fce 0x21942c8838b1467 0x21ac431852b0a6e)) (q (w 0x17c414f85ce8717 0x217c35c866f0496 0x17bc31e424b9046 0x1554125870709de) (w 0x15e42df85c304ae 0x16441d683a5150e 0x217c43287af07ea 0x1e9c3bd851d10ae))) (q (q (w 0x1dac4c087890cf2 0xe2c4308863154a 0xc442e886710d6 0x1c7426e83e08497) (w 0x2ce21c5c36b0e62 0xe2c1d084db02b6 0x189c2f385cd0826 0x217c1b5853b0a9e)) (q (w 0xe9633a882310ae 0xd942e68a250a75 0x43423b847b0826 0x21644f6815b14e2) (w 0x28544a28001074a 0x2a943b589810f12 0x118c53f43a58a3a 0x1ac41d0890b10aa)))))) (q (q (q (q (q (w 0x164c323873f0c0e 0x217c2a785bf0b1e 0xfd442d863110ae 0x117442c84870896) (w 0x122c3f3800110c6 0x19d43bd885d10b2 0x143428589450e3a 0x1d14125886507ea)) (q (w 0x136e42e80310cf2 0xcf44038b3b10a9 0xc6c2e68aa90ae6 0x191c32685e70c12) (w 0x153c2b285bf0b1e 0xb4116821889bb 0x2c4a29bc47b0a92 0x136c2ba841309ba))) (q (q (w 0x251438e86790ef6 0x2a944ba89810f12 0x14ac125886507ea 0x219c42d803110c6) (w 0x2b6226dc00110ba 0xc14326862f0b1e 0x71440387e70672 0x1dec00084db0382)) (q (w 0x92c43283f50cf2 0x25e41a744db90ba 0x1f9c19c83050c9a 0x6ec0e081c5100e) (w 0xfd426d8861074a 0x219c33c877b10ca 0x4018886310ba 0x201a1d2c85b0496)))) (q (q (q (w 0x14340e08a331612 0x2b4226dc3f508fe 0x136a26ec54f0c46 0x1aba26dc8651262) (w 0x742b9c2110cd6 0x2b0423583ad0446 0xe2c29d854115ca 0x208c42b885f06d6)) (q (w 0x2a6a111c7310a3a 0x216425687e7038a 0x26043a28a150446 0x136c4308679128a) (w 0x412583a508fe 0x218c295885d10ce 0xec454240318062 0x153c2df88648447))) (q (q (w 0xd7c1cb8a208497 0x1bfc20287968717 0x136e1fc879e874b 0xfa428981bb0749) (w 0xe96018885b0a1e 0x2cac20389bb0a25 0x1bec018850f074a 0xe9459584070f8a)) (q (w 0x143c1f485130376 0x1bec35843a58062 0xd8420283cb0f8a 0x143c1f485130376) (w 0x17322bac03110b6 0x14742c9c9810f12 0x18bc2f3853710c2 0xe3420983bb0c4e))))) (q (q (q (q (w 0x2cac531835f072e 0xe94431852b0aea 0xc400088670a1e 0x56c58143a590b6) (w 0x4640d984690777 0x1ac448685150376 0x12e43f384af08fe 0x216c4a287310cea)) (q (w 0x41d284a510b2 0x2bb42e740318062 0x5c415285e70092 0x214c18288550c56) (w 0xaa40e2858f0fce 0x1d1443283f50a16 0x1e244a287a90cf2 0x217443584e31302))) (q (q (w 0xaa6000803110ce 0x1242df83a11419 0x215431781710a9e 0x142c0e287e7060a) (w 0xaa4294886507ea 0x25143a2877b0f52 0x217443584e30cf2 0x16fa154c0010062)) (q (w 0x1d2c339863d144a 0x18421d2c747133e 0xcf4326453785a2 0x146c3ae45758b4e) (w 0x179c30485cd1552 0x192c5208b7e8d5f 0x1bee3da862e8d73 0x153c39fc3030c5d)))) (q (q (q (w 0x1d2e432858f0b7e 0x2bda3cbc04302ad 0x2aa443283f50e96 0x201c2ba86b90c12) (w 0xaa4000885d09ca 0x1ae601886790ef6 0x169c2df854f0df5 0xfd45a746fb8b1e)) (q (w 0x1ae443283f50df6 0x217415486790ef6 0xd8459542a98002 0x36426346b986be) (w 0x1d6c381836708da 0xeac2b946fb8eb2 0x36410f801d05ba 0xdac236853f07c2))) (q (q (w 0x17342e886fb0a3e 0x1c542e285bf0c72 0x217c27384ed100e 0x271420e882310ae) (w 0x136e26d85188ae7 0x1dec2c783d10b7e 0x146c35046fb8cf2 0x107426583a10b0a)) (q (w 0x1ea42198b2b0df6 0x260450a87890ae6 0x1dec4a2871d0e62 0x1ae4510854f0cf2) (w 0xaa4000886b10ca 0x10ce43380310ae2 0x16fc2f783f313b9 0x35c00e8a0d0c7a))))))) (q (q (q (q (q (q (w 0x14a41b5846d0a7e 0x132c1d0843310c2 0x28543c48573099a 0x1e9c38e87310f52) (w 0x19e44a289810ef6 0x217c51088650a9e 0x1ae400085711046 0x219c20e886b0552)) (q (w 0xf2c55f401d8062 0xfcc2a1858487e7 0x1eb41c88b2b0e32 0x1ae451080310986) (w 0xaa4000801d10b2 0x15b40ff86108867 0x1eb41c884330bae 0x130c00e88591442))) (q (q (w 0xaa435c80010062 0x99428d8586803b 0x191c2f386af0b9a 0x10ce59585a50c9a) (w 0x17342d3851b1521 0x158c31385e70d5e 0x26043c4843306ba 0x7400082a90986)) (q (w 0x10ce0188867083a 0x182431582ff134d 0x2cac2b48aa885ff 0x214a2b9c5a50b4e) (w 0x191c2f385d105ba 0x14fc20e82ff0ae6 0xc1c4d345738a9e 0x59c1d084d08baf)))) (q (q (q (w 0x99440388550b16 0x2aa42d3864d0aea 0x107417f862f0bae 0x28543c4846d0ae6) (w 0x25144c087310f52 0x10cc430852906d6 0xaa44338031083a 0x2afa17fc01d0002)) (q (w 0x1eb41c88b2b0f3a 0xaa435c80310986 0x10ce00082ff10b2 0x1694289834d0c99) (w 0x278455f45739656 0x18bc01884c30ae6 0x10cc00082ff10b2 0x198a00ec2a9003a))) (q (q (w 0x1ebc1fa85910b92 0x138c3d283a910ca 0x153c43188670062 0x18f42c888648553) (w 0x19e43d386270bce 0xc427188630002 0x7442e886b0552 0xcec19e8aa88553)) (q (w 0x1394403864d05ff 0x10741c18ad68677 0x163c19d87a50f62 0x21941fa890b0b7e) (w 0x208c42b85350aca 0xaa442e83a90002 0x1c7433c877b0a9e 0x7443189450f52))))) (q (q (q (q (w 0x19b2219c8670062 0x215453582490846 0x217c27084df0e0e 0x108e2be882310ae) (w 0x216421189ab0f49 0xd941b5836f06d2 0x10cc430851d0a76 0x1ea450a87890ed6)) (q (w 0x219c4a28981154a 0xc400e88630752 0x124a219c54f10ba 0x242c2e185bf070a) (w 0x217c2c7886507ea 0x15ce29a861510ae 0x152209dc3e90275 0x242c1b2833b045a))) (q (q (w 0x1384317857310ca 0x2c642e7433b89be 0x147442a86270bce 0x1c743c4833b10c2) (w 0x19e44a289810ef6 0x218c1d4852b10ce 0xaa442e8031003a 0x1932154c4330002)) (q (w 0x27c4432433b8b56 0x1c743d4841d10b2 0xea443389450f4a 0x2174018801d10c6) (w 0x29bc28942a98552 0x1eb2219c2a90062 0x10cc42c8abf0276 0x44a286750e3a)))) (q (q (q (w 0x7443183a90986 0x7615486b90062 0x138c00e847f1685 0x192a154c0310277) (w 0x10ce272880705fe 0x163c40382ff0c9d 0xfd43d885bf09ca 0x159433c88650ef6)) (q (w 0x11fc018854f0c46 0x4154886b003a 0x2194259801c8a93 0x2192154c2a910d6) (w 0x1c742a283651216 0x1524154852b128a 0xea415488628967 0xaa642e80310966))) (q (q (w 0x4ee018813b10b9 0x2482259c41d1575 0x169454c850d0396 0x1d1442e813b10d6) (w 0x12b43f38afd0cf2 0x251439884b310b2 0xc423f82a910c2 0x4ee00e800110ce)) (q (w 0x19e43a28b5d10b9 0x12cc42c84ad0fce 0xaa443089450e62 0x74433803108fe) (w 0xda421141cb8002 0xda628e83a906de 0x15041f880190845 0x72c1b483e107ce)))))) (q (q (q (q (q (w 0x4ec43183a90a3a 0x1ea450a87890ed6 0x25144c08aa50e3a 0xc442e82a910c2) (w 0x11fc422413b90ce 0x216420e84b90fce 0x74000813b094a 0xbd200ec03110ce)) (q (w 0x14941c78b1d08de 0xe4423c4031923a 0x13d40b9413b85ea 0x2cc36941cb8ac6) (w 0xfd42c8892a8553 0xdbe138864a86d3 0x2aa2211c58f0c91 0x6ca23cc2cb066e))) (q (q (w 0xf3426a44b3822e 0x152621a8afd09eb 0x1e0c0e089690a19 0xbfc1fa84dd100e) (w 0xbfe23f856510ca 0x137623f877f10b9 0x19d438e8b071685 0x217433c89450e8a)) (q (w 0x7426e885b08fe 0x24d4378853a8ae7 0x21841b584670e5e 0x1c8c20983b116e2) (w 0x2ce42d82f50166 0x17722c5c3f5164d 0x2184293836b0b5a 0x17262c588648b5b)))) (q (q (q (w 0x2cc43186790ef6 0x11fc42e854f0732 0x15cc42c801d09ba 0x1cc427784288167) (w 0xdac4a287b10e3a 0x12ec4d3442987ea 0x119c235841305ea 0x21841b587b708fe)) (q (w 0x216400e80010062 0x124a018c0b30ae6 0x2c6c2e184f316ee 0x16442c584290f62) (w 0x19e43bd874507ea 0x2ce4a287310e3a 0x2164018886310ca 0x217c43584dd0ae6))) (q (q (w 0x171c30a882310ae 0x11fc42e8001003a 0x1b4c2d387b48063 0x17ec15483990c52) (w 0xaa600e80310002 0x159443284330f61 0x42fd847f10ba 0x10ca249c01d0062)) (q (w 0x124c3148b510606 0xc400085fb10ba 0x7fc1584493803a 0x104c21c87a50866) (w 0x124c29385dd0bbe 0xc400085fb10ba 0x10ce1548863003a 0x10cc42c84930b59))))) (q (q (q (q (w 0x17ec23f89450e62 0xaa400e80310002 0x124e2a486d28867 0x192c13882ff1669) (w 0xc42fd885d0da6 0x2b9a17fc001003a 0x149c1b585dd0826 0x124c42c82ff10c2)) (q (w 0x17ec154843310b6 0x400e847f0062 0x218c2c78a548063 0x1ea41fa858b0b7e) (w 0x19e44a288650ef6 0x2174271801d0a9e 0x43456a88528553 0xc42f0813b0532))) (q (q (w 0x20ea09dc01d05ce 0x272413388550346 0xe843da815b0b12 0x104c133c4cd0996) (w 0x218c2c781bb0276 0xfd42c5824b0a16 0x216442e84e310ca 0x1ea433c877b0e8a)) (q (w 0x18ac2a7886b128a 0xd3a09dc0010062 0x171428582850376 0x2d5a125c31b07ea) (w 0x219217fc4130baa 0x179c31286410496 0x138c000813b0497 0x1e9c3bd874510ba)))) (q (q (q (w 0x4ee435854f0cf2 0x163c4a287a905fd 0x179c31e859110c6 0x217427186790f4e) (w 0x36c56a42ff803a 0x99c222842701c2 0x214c17f82f506fe 0x167428588630376)) (q (w 0x217c1fa87b10b22 0x25143d485c710ae 0x18f42c7862f05ce 0xc409d86270bce) (w 0x138c0008745003a 0x21ac33c87a710ba 0xe8c38140e190ca 0x119c26584870902))) (q (q (w 0x14842ee87590826 0x4ee28d85c70ae2 0xfac02780191325 0xf9c20a841f07e2) (w 0xea43d2872d0092 0x25143d4871d09c6 0x92c09d404986d6 0x14ec29f804910c6)) (q (w 0x1cc43d48a1506d6 0x21843a2877b0f4e 0xaa433c89451302 0x208c42b885f0a9e) (w 0x21742718001003a 0x1ec42458acc8093 0xc4000862f10ca 0x38442e84e30092)))))))) (q (q (q (q (q (q (q (w 0xc41e4404990d6 0x38600e804910b6 0x2dd41b581cb10c1 0x2c6c24386b30e22) (w 0x21941fa87b1138a 0x442b885f0ae2 0x12442d886b10ba 0x19e43bd8745003a)) (q (w 0x38442c89450e3a 0x1724431413b8a9e 0x21ac42e854f0276 0x25c209dc6790ef6) (w 0x120a125c36506d6 0x189c2f3863d0b3a 0xfd43d88b1b090e 0x2174000885710be))) (q (q (w 0x1d14024886b0062 0x251438e86790f4e 0x216409d824b0ae2 0x386432801d01c2) (w 0x42c88a230c79 0x19e43d3886b0062 0x219407088630276 0x2184504842881c3)) (q (w 0x217c2c588630396 0x21742e3882310ae 0x1c7433c877b10d6 0x3841e48859128a) (w 0x74024885b0002 0x4ee432854f0062 0xd6c38884870d65 0x217c2b8824b16ea)))) (q (q (q (w 0x2bba0e5c5c710ae 0x72c43180b30916 0x208c42b885f07ea 0x1cc438e85c70c2a) (w 0x21ac27984ef128a 0x3841e4885910ba 0x74024885b0002 0x126432813b0062)) (q (w 0x108a059c0850191 0x19e43bd85bf08f2 0x18ac520885d07ea 0xc42fd86270a9e) (w 0x21940008049003a 0x12640285dc8063 0x12d41cb8b310a2d 0x400e8031019e))) (q (q (w 0xd7430c847281c3 0x163c00080cf096a 0x179c33c87a70c7a 0x2afa09dc031003a) (w 0x1644431813b071a 0x179c33c87a70c7a 0x33c25a80e10c4e 0x21ac0008031003a)) (q (w 0x29bc3af85168277 0x19d438e813b10b2 0x33c25a885b128a 0x4ee000801d0062) (w 0x19b415c812115a9 0x155400c86870422 0x2184290853b0a82 0x1c4c0b986a70d5a))))) (q (q (q (q (w 0x2dd41d080530e22 0x216412583e107ca 0x167c2c888630792 0x285431e86410b3a) (w 0x25144c087a70e3a 0x217c09d84c30cf2 0x21ac2e3882310ae 0x18bc17386270bce)) (q (w 0xc406784b501c2 0x136a070c001003a 0x33c25a80e107d2 0x2194000801d0062) (w 0x4860ec851281c3 0x21ac42d84ed100e 0xc406784b501c2 0x144a070c001003a))) (q (q (w 0x2164287840712da 0x33c25a80e10792 0x3860008031003a 0x189c1cb8b370a2d) (w 0x7406784b50bf6 0x607080310002 0x18aa00ec26904a1 0x169c32440318c16)) (q (w 0x4ee0b881b881c3 0x5ce1b185a51689 0x14f20e5c5e90c81 0x6da104c5570412) (w 0xe6425e4211824e 0x99e16282b08497 0x1432154c7030f25 0x1caa17ac5bf146a)))) (q (q (q (w 0x114c22042ff8876 0x15141cc893a86b7 0xf263cc861a86ff 0x1e2a1f0c5f30a19) (w 0x107423444238e62 0x10a620e8466884f 0x10ce08c841d1315 0x18aa23cc3310339)) (q (w 0x182432544938c12 0x137632e886489b7 0x694000453b90ba 0x1f140b18af2834b) (w 0x7640f087e7100e 0x1694323454983be 0x28742c5c6230ae7 0x2322d6c53b0a1e))) (q (q (w 0xf5c2bb858900c2 0x18ba030ca1d0b4a 0x16b4030808d8692 0x15241d083a910c6) (w 0x216c28a81d903c2 0x196443481a50a76 0x26421940618002 0x193419c88070392)) (q (w 0x21643f388670f8a 0x12e406783d1148e 0x11fc1ca8a1d094a 0x102c38c8af48867) (w 0x10cc28981e10a93 0x4432865910d2 0x16b608b8a648aef 0x17ec4298867054a)))))) (q (q (q (q (q (w 0x6fc42a82e70fce 0x18bc22e86270132 0xe5c04685128b93 0x21a403084330aee) (w 0x14ec42d88650cb2 0x192a030c1a50002 0x180c32444338c06 0x15de33b83168a77)) (q (w 0x22ebc6dd05c5 0x58457945ef89ba 0x201c3e2886510aa 0x12e43f381d903c2) (w 0x12bc06786b10742 0x18428a84b5094a 0x434d85ef10ba 0x12bc1e586b08be7))) (q (q (w 0x33c34d8a1d094a 0x17bc42e85f3072a 0x2172030c0610002 0x18400084dd0a1e) (w 0x17be2f7885c89bb 0x144c0f083970a91 0x76440384dd0b92 0x69428981e10f8a)) (q (w 0x434d85ef00c2 0x18622b86108003 0x15ba0d2c3f50b89 0x23a26ec399046a) (w 0x59c2664549879e 0x17be292893a8b93 0x17ce01680f103d9 0x163230cc58910f5)))) (q (q (q (w 0x156c592464f8a4a 0x5b433646638ab2 0x3c414469b82d2 0x1772350c00b0022) (w 0x1d5a353c45708a6 0x149435346ad82e2 0x1ae608c89bc8d5f 0x2ba2378c9ad07c5)) (q (w 0xcc435042a98552 0x244429f46fb866a 0x39c0d347158c42 0x9b432640e78346) (w 0x1494522426b84d6 0xe641b1472396e2 0x14943578b1d0e57 0x185e30b863c8e5b))) (q (q (w 0x18f617d83010d41 0xc944e686e71421 0x1cbe10282808dcf 0x1cba3a5c2a50b9d) (w 0x17cc23d472f932e 0x1b1414045f388e6 0x284c12286ba8d8b 0x7c607781f08d77)) (q (w 0x17942ee82c90561 0x16662cc863e8ebf 0x17923bfc4350bc9 0x1e0e21a85dd0592) (w 0x179212cc25913b5 0x1e0e21a87830562 0x15142a682310431 0x222c12288d08f17))))) (q (q (q (q (w 0x1ba637483128f3b 0x762c6801d0b09 0x1f223cfc37506c5 0xa942e847a5851e) (w 0x1ed64f285d08f5f 0xb7a3dbc99704f9 0x14b44ed47c5854a 0xe4423d435786ae)) (q (w 0x83428f48058732 0xd361a6862a900f 0x1702374c6e90505 0x20142b548238a9e) (w 0x20ee10688ce900b 0x211614d831f0625 0x1de03a807713b5 0x18a242ac7370c55))) (q (q (w 0x2154395c7370e56 0x17ec2ef85dd01ee 0x217e133864890b7 0x1a9c42d48618b4a) (w 0x177407b886110aa 0x1caa42dc5fb0bbe 0x1a9c2ef85dd01ee 0x161c1e6858c8e57)) (q (w 0x218e1fc871a90c3 0x1c3c5846f06f5 0x7fc1ae856d04a2 0x3dc43082b10402) (w 0x21ae1da825090d3 0x1cac39b88690c51 0x1cae2ef85dd01ee 0xbd2434c3f90b89)))) (q (q (q (w 0x270a17ac65d07ea 0x20ec43a490b8152 0x24461fc87d09077 0x19741fa86f10a19) (w 0x248609384688de3 0x206a495c36b0d71 0x14224b6c89302c2 0x49c532497189ee)) (q (w 0x3dc395885492f3 0x16fa395c5df0bba 0xfd41f148558caa 0x269e32e8a949317) (w 0x1ada4d5ca050ca1 0x2c38549bb8cd6 0x2c41649bd801e 0x1c5c1f149c5801e))) (q (q (w 0x271600889c48e2f 0x27762ef819112a1 0x15324f0c32b06f5 0x14942a349ed8a4a) (w 0xdbe1b7864693e3 0x281627184e51041 0x80a044c08901a5 0xea41f14a098eb6)) (q (w 0x14541e981a6941b 0x288e1e68a1a9443 0x281440884f71195 0x28ce2fd8648944b) (w 0x24251ac51d10f1 0x24606480d107a6 0xe8e1d583a313c5 0x271a522c5e7155d))))))) (q (q (q (q (q (q (w 0xbc09649c7944a 0x101c1b14a2588ee 0xd742074407880a 0x8ac1a7440d881a) (w 0x1c741f1440f845a 0x29ae1d4894514ab 0x174a537c06d02f9 0xbf43154a858f12)) (q (w 0x2a561818628950f 0x2a2e32a85911515 0x15e254cc5250e55 0xe3c48e4a9b848a) (w 0x15bc55b4aa98732 0x1bc1284aaf83fa 0xdec004843c9577 0x2b464b78280959b))) (q (q (w 0x2ada56bc00d0561 0x149442d4ad98456 0x2b9e003878a95cb 0x24de28e893714ed) (w 0x2ba644b848f0fd5 0x14fa576c3970add 0xd842054aef86d6 0x2bd62878af386be)) (q (w 0x16fa583c3a911ed 0xa6c56a4b098ef6 0x108c2e94b0d85d6 0x12ca211c41d084e) (w 0xe4431744b3837a 0x19743cd4b0f88e6 0x260c02c827e9627 0x138c3878a77075e)))) (q (q (q (w 0xd4c58d85071062 0x170c297859d1262 0xd9c53c865d0b8a 0x197458983e307ca) (w 0xd9c528470f87ea 0x11a498c52f06a2 0x247c0ac4a518726 0x1c3a589c0870186)) (q (w 0x170a387c3f50f46 0xfd433c877b1406 0x2a43878883162b 0x2c7c43a89b7162f) (w 0x564438847f14f6 0x30c589887d10a6 0x2c5a589c087050a 0xd0c142887d0cba))) (q (q (w 0x2c5e438847f10a6 0x2c6625c8875095a 0x220c58dc5a50c99 0x142412284f710f6) (w 0x1a444c1874504fe 0x58423f81b50d2e 0x2a44294b1d8382 0x2c9e32e8b1c964b)) (q (w 0x21f4593851510e9 0x214c1a1834b050a 0x21f2593cb2510da 0x2cb62868b2b87ea) (w 0x21ec58d88830cae 0x260c3a2827f048a 0x2cbe23f86970d22 0x21cc26c83cf0345))))) (q (q (q (q (w 0x2cbc0da894d02b6 0x202428a8875038a 0xd2c1428b25164e 0x1fa443688530686) (w 0x56c5384b279632 0x116444181a10cae 0xd0c1a583631416 0x21e2597ca1d10ea)) (q (w 0xe3c2a5892b9256 0x27041028b2f0732 0x46423f8853050a 0x21d40e28afd10e2) (w 0x2c643f48b27143a 0x24aa597c8530152 0x24ae43881c508fe 0x21f4441865d12e1))) (q (q (w 0x25c623f86230c96 0x18a42a58457143d 0x2704102892b12e2 0x29fc348874510a6) (w 0x287443a81c510da 0x2a457e88710232 0xa145938b2f1012 0x1fa44298343068e)) (q (w 0x8f42c4492b9632 0x284c13f897190f6 0x1a5c32a86731306 0x19340e18a731106) (w 0xf443e3811910fa 0x291c3f480a90796 0xfa442984b9143a 0x284c58b88749427)))) (q (q (q (w 0xa141a1892b10e2 0x6d439488089427 0x1d4449f8b25163a 0x193444186570a1a) (w 0xf4c1e88875038a 0x12b457e84a50fd2 0x11fc49583e91426 0x214c1a1834b050a)) (q (w 0x91430c472990da 0x1e144cb827f047a 0xf4443a865d0b8a 0x2c941f485130796) (w 0xa4c208461990a6 0xd8c30585130d42 0xa141cb887d0c32 0x153c315886d0696))) (q (q (w 0xd1c394862f046a 0x5840d188088823 0x1dec0d2460b82b6 0xa1443e865d0cf2) (w 0x21d41a3862f0a9e 0xd2c39484110a2e 0x5840d088088823 0x6e230cc1b502b6)) (q (w 0x24ae0ad87298152 0x2ec0da80730c15 0x100c4a286850cea 0x182e32c8a430f8e) (w 0x1a1614982950d41 0x1a1443e82850c15 0x56c4af88728c17 0x21d44a381b5129a)))))) (q (q (q (q (q (w 0x21b41a1834b0c16 0x1044440887d0cb2 0x1622305c6851486 0x29ec509c3cb07a2) (w 0x152a539c5130a2a 0xdac43c86510e5e 0xfa443883e506ca 0x144c28a84dd094e)) (q (w 0x21d43f489450e3a 0xa1430581c70386 0x21f432c88530696 0x1f1c52184111102) (w 0x286c28b44dd8d0a 0x1cbe01180468c17 0x6da58bc10302b1 0x2a40da4b198152))) (q (q (w 0x2c9e544887c963b 0x3e414c85e705a9 0x267c0c683150c82 0xb56192868d12ea) (w 0x1cba597c9470371 0x2c5c0d381531626 0x1f1a397c1ff0206 0x56c28a88750eae)) (q (w 0x71459286988eaf 0x26dc43a87e902b6 0x1a661a584110a2a 0x6d4383809d0cd9) (w 0xf141ff810f022a 0x293c4998a71127e 0x43e22181c50ca2 0xd0c26e872f0d31)))) (q (q (q (w 0x21ca08ac34b068e 0x21c26c87c70d5a 0x68c0838363079e 0x1fa424c81150342) (w 0x21b41a183470e5e 0x26dc43a84dd1102 0x41e208834b0a2a 0x45622c81030981)) (q (w 0x1fa4260810f10f9 0x69c0ad87571626 0x41c23f81150342 0xd1c43b882710de) (w 0x21d426e88530686 0x10441a58515136e 0xb543a38b26820f 0xb4c325888309ee))) (q (q (w 0x26dc26e8343068e 0x70443681610822 0x43e1a5851510ea 0x2c944a286750c31) (w 0x41c40481c1021e 0x26dc43a886d0686 0x41e208834b0a2a 0x7040b08b1d10a5)) (q (w 0x21b41a5851510ea 0xd2c28a89b7128e 0xfd449241158822 0x1fa424c81c50152) (w 0x17c0478b1310fa 0x20240d081a702b6 0x214c1a18347022a 0x21d426e82011102))))) (q (q (q (q (w 0x10441a58515136e 0x2cb2047c10706ba 0x2a40da86910e8a 0x220424c89b710a6) (w 0x40c3f481c50822 0x23c26e810f1012 0x41e1a5851510ea 0xe8443e80a90de1)) (q (w 0x56c0b8887309b2 0x1fa424c81c5020e 0x23c08788090206 0x21b4429851510ea) (w 0xd2c26e84111102 0x9141d08970811f 0x170c13f83e30b1e 0x29dc339898312d6))) (q (q (w 0x21b4142887d0cb2 0x23c1f484111102 0x2862047c8530152 0xe54326864b07a2) (w 0x43e1368522820f 0x1eea031c0630a91 0x194c0e541158022 0xb5632a8a108397)) (q (w 0xd5a1a3c4a11589 0x1974544435783d6 0xf3e2548b0e878b 0x24c2208c6550dcd) (w 0x196456e445986d6 0x13763298a4c8933 0x2d9a291c65d0f61 0x14bc33145498cb2)))) (q (q (q (w 0xf8632d83e08c33 0x1c3a1d2c6550749 0x1c05646638caa 0x195435d40ab8156) (w 0x1a6632e8b14815b 0x1ab646c81c11041 0x1aee0c886130bbd 0x2b7a373c0271691)) (q (w 0x14f2378c91d0a4a 0x1d6c290470f8a3a 0x151c195856e8e5f 0x1ec61d0898a8eaf) (w 0x1b8633e86e105ed 0x1eee47785511205 0x24962c38abb0b09 0x2dc4037826304a1))) (q (q (w 0x252c2bc406f9352 0x21842d849318cf6 0x154447f494b8b0e 0x443a7497191d6) (w 0x15324dbc00b001e 0x17a445d49e193c2 0xca40fa4a11916e 0x25ec2f489bc9433)) (q (w 0x2c00780110e9e 0x3c00881f2949b 0x440f64a898016 0x2aee22a861083db) (w 0x2202562c3f90fb5 0x154430e4add8bd2 0x2c3e21a802e95bf 0x25fa1d2c3a50789))))))))) (q (q (q (q (q (q (q (q (w 0x123c2134b138bea 0xe5c1ca862e962b 0x252c1368586962f 0x194c55581ca964f) (w 0x133452286409557 0x19e43d487a7148b 0x1843174b2d928a 0x18618185650c52)) (q (w 0x2a22598c2a505c1 0x2a563148a9505fa 0x1f9259ac58d0ff1 0x2cde005800f0022) (w 0x44007800b0ea5 0x4400581ee9673 0x2cf60b088109677 0x9f259fc1b5129a))) (q (q (w 0x10fa3c3c5cf0f0e 0x1a5221fc5cf0a9e 0x17ec3144b438f12 0x27ee12289fa968b) (w 0x192259ec1711679 0x280416f4b498c4a 0xa9428e820d1536 0xf0c22487669403)) (q (w 0x173c1c282270ac2 0x14f42a0857d0ba6 0x14741228a0104fa 0x1b643b689351306) (w 0xa9416f86d513ca 0x45c3f74767841a 0x91443d4a01824e 0x2c41c4b4d90da)))) (q (q (q (w 0x24ca5a7c00f0022 0x58c4054b518cb6 0x1fa408c887096a7 0x7143e84a019402) (w 0x444de4b578386 0x2d6610689c0937b 0x1f244478117012e 0x25bc1f14b5d8fd6)) (q (w 0xe842bd496f84fe 0x1edc3284b618b1e 0x2d9e21a84d68f6f 0x249e1e280a9124d) (w 0xb8a5b4c65514ed 0x14412c4b6d824e 0xd3a12cc28104fa 0x6ec16f8b7385ce))) (q (q (w 0xc3c4c081b50ce2 0x5842594b758636 0x2dee0f8847696ef 0x2dfe06b82a305c9) (w 0x14cc11082bd03e9 0x1cfe2b2873e9703 0xa025c1c0a90275 0x10743d74b85840e)) (q (w 0x187429c87c48f5f 0x19e432887990dba 0x2c062f38b008a73 0x253c43d820d11cd) (w 0x164454d4b878502 0x2e2e07784769713 0xf925c6c457097d 0xfe43d14b8f86d6))))) (q (q (q (q (w 0x25c0da4b918caa 0x2e5627787029727 0x1c1a31dc63b0c39 0x2a5a5cbc4f309de) (w 0x13cc5ca4a97892e 0xfec12d8908972b 0x141a5ccc5c50b82 0xbac33746178c2e)) (q (w 0xedc4b34b9b85de 0x2e76195836292cf 0x2e7e2a8820d0a79 0x2e8645b8a110e95) (w 0x15e25d1c1710849 0x27dc2124ba58eda 0x2e9e0b6866093ef 0x24ca5d4c4b90c55))) (q (q (w 0x2e945b44bab87ea 0x15dc3284bad8b22 0x292c23f85188aef 0x177c0c885e7080e) (w 0x297c53d85128a33 0x22ac0b8892c975f 0x267c4d78a449763 0x2ece19a86cc948b)) (q (w 0x203c5dac1d912bd 0x2eca5dbc15b02c2 0x25dc0dc4bb38662 0x22aa5ddc3171773) (w 0x2a1a5dbc171176e 0x101c28b4a878bfe 0x2efe0918660977b 0x195c0b884e30b35)))) (q (q (q (w 0x277e2f389de8b37 0x22aa5e0c30d15a9 0x2f0e0ad817109b2 0x18725e2c3d114f5) (w 0x13942e44bc7844e 0x144c08385149793 0x17e622485f89797 0x24b44f2815b14f9)) (q (w 0x29b253ecbb1154a 0x1343304a6d8bce 0x29fc0da811d0246 0x5d4564404d82c2) (w 0x1454258840682eb 0x17ec3254bcd8a26 0x2f4619b86cc979f 0x1341e383871061))) (q (q (w 0x63c284850b089e 0x1a3c33a8969031a 0x163c4f4404d82c2 0x15821e3c9a90e56) (w 0x113e29e8541070a 0x1b741518b7f1259 0x148410445618ca2 0x1984335867b0eb2)) (q (w 0xf1e29283c68d1f 0x7d428f85f10b9d 0x35c336866b0eb6 0x1f14598820b040e) (w 0x13437745f1854a 0x195c0b084f7062e 0x226c0dd81d1101e 0x136456882f115e)))))) (q (q (q (q (q (w 0xd3a4f4c2ef13b5 0x177c4ee86bb05a2 0xa1410688b10a4a 0x9fc141804d0532) (w 0x1a3a026c8bb0626 0xa6c18881b90246 0x48c17589e88d1f 0x158434782e505be)) (q (w 0x1b744a28675041a 0x90c4c08a150ca2 0x5434d468f847e 0x140c5cb878b036a) (w 0xf9c321838106ca 0x26a41d0858f07c6 0x1a3c45885250c9e 0x25643f7804d047a))) (q (q (w 0x20bc457889b0152 0x19d445c885910e2 0x19dc4cb89450e3a 0x195c33c87a70ca2) (w 0x15c42e388bb115a 0x1aec0048736809b 0x22c417d852513c2 0xa14102820d069e)) (q (w 0x2164438827f0506 0x81c16f49e183a2 0x198433d89e985de 0xc2c0dc811d0246) (w 0x1fbc4f08243061e 0xc7c40780a912b2 0x13418d83250646 0x21c441788af1136)))) (q (q (q (w 0x251433a88b910b2 0x195c32886dd132e 0x13644388bb115a 0xb9c1a783310d75) (w 0x6bc3e682e303aa 0x9f41418285012e 0x27864588527041a 0x19ec101825f1535)) (q (w 0x81c34d86610eb6 0x2a44a782830416 0xa6440789e10a6a 0xc4c0b4816102da) (w 0x20bc457889b062e 0x22cc12288450b8e 0xa644ee49e19176 0x7541a782e705be))) (q (q (w 0xa0c14280970f9a 0x22c4293820d04fa 0x80c5c488b496ff 0xa0c103866f0eb6) (w 0x1dac4cb882f115e 0x19dc1228845154a 0x2f4e19186570ca2 0x19ec54d82270c75)) (q (w 0xa8c4ee86610a36 0xd3c17382df0532 0xc6c122827d050a 0xa8c564463b8646) (w 0x81c31d4bd582d2 0x1f3433d81d50c77 0x27405180970cc2 0x2dfc29a8bd517a6))))) (q (q (q (q (w 0xc6c1928323101e 0x22cc122884513c2 0x22bc44d85c7009a 0x22e442c8871105e) (w 0x194433b86dd132e 0x2a943b586790f32 0x221c45d88ad0cae 0xa0c0d782e4809b)) (q (w 0x82c103835693c3 0xc4c0b6832313c2 0x265c4228bd51592 0x2dfe32886770dba) (w 0xbbc08e812306ad 0x1b74106853905ca 0x1f1229cc2a50ca2 0x1d6c5cd866f040e))) (q (q (w 0x29f418f85390a3e 0x1b7441788af0ae2 0x2dfc11f82430ca2 0x9144594539854a) (w 0x2e841528b7f0a72 0x1e2402688b71422 0x216443888b91302 0x22ec4568657110e)) (q (w 0x2dfe14488b4809b 0x82c10386610cf6 0x5b4054827f0506 0x2f4e41788af1136) (w 0x19ec29082270a79 0x28c33686610eb6 0x83413e8283013a 0xa0c16e81b897af)))) (q (q (q (w 0x2f4c56480a917b3 0x251433a8bd510b2 0x194433b8845132e 0x221c45d88710cae) (w 0x2e9e0b48ba697a7 0xd3c407821d1765 0x48c0dd81c1026e 0x226c18881b9036a)) (q (w 0x2ece456882f115e 0x18fc29e85b7089d 0x19ec3ac82bd0a42 0x894330866b0eca) (w 0x2ecc17282df0246 0xa043f78285060a 0x20bc457889b12b2 0x8fc12182450c2a))) (q (q (w 0x1b744cb89450cea 0x285433c87a70ca2 0x195c10685611302 0xf1c45880a9115a) (w 0x22cc11e85c710e2 0x195c33c87a7048a 0xa145c24765915a 0xc14330834f0cf6)) (q (w 0x1fbc08e81230376 0x226c4ac81b9036a 0xc3c054882f115e 0x1d944acc31b063e) (w 0x25143288675132e 0x90c45d865710e2 0x221c4568bd3047e 0x2e9c33d476590b2))))))) (q (q (q (q (q (q (w 0x2784191820b040e 0x265c5648313108a 0x2e1632886770dba 0x2e9c33d82bd14f9) (w 0xb9414082250246 0x8fc36e89970f8a 0x22bc41782a5170a 0x194433b89fd1136)) (q (w 0x1d6c5c08b6a94fb 0x82c2f8869b0cd6 0x5a40548a7d041a 0x194433b86dd13fa) (w 0x8fc12189810f12 0x195c1528b85048a 0x256444d88af105e 0x265c5c28243047e))) (q (q (w 0xa944a286510cea 0x195c0268765116e 0x20bc457889b115a 0x221c45d885910e2) (w 0x1345db8576809b 0x22ec45c8653110e 0x1bc51085b08be3 0x1aec1a782d30402)) (q (w 0x22c429289dd0bbe 0x22bc44d857117ae 0xc6c2e38859105e 0x203c0ec831f0646) (w 0x21c45ea85f1064a 0x260450a8651132e 0x22e43298ac90532 0x221c0268bb71176)))) (q (q (q (w 0x28c31d813680df 0x1bc4598bd9013a 0x265c36e87990ed6 0x19e45528ac90cea) (w 0x22bc44d89450ca2 0x2edc42c8871105e 0xc7c19188b90ca6 0x17c4192880f03b2)) (q (w 0x1be02688871176 0x4dc140828b0f99 0xb740dd85250a32 0x6d4458812305b2) (w 0x22bc44d868f0372 0x8fc12185c7105e 0x251433a82451166 0x24b414c8651132e))) (q (q (w 0x2edc43880a90ca6 0x16c608e8bbe8a33 0x16c40dc827b05c9 0xc7c18589e90cf6) (w 0x194433a86dd0a32 0x20bc457889b128a 0x90c3298bb710e2 0x216445c806f047e)) (q (w 0x1be443804d1176 0x2a9428cc6551169 0x265c5ec45f192ea 0x14644a286510cea) (w 0x17c418c80a910e2 0x148429e45f1976e 0x1174335854f0eb2 0x48c16e88b10972))))) (q (q (q (q (w 0x28540dc83c71402 0x19e44c086750f4e 0x21c4417889b128a 0x4da1e3c8b30b8e) (w 0x8fc121820b040e 0xa8c28c83c68c77 0x90c11e8bb710e2 0x146449643c7848a)) (q (w 0x144a1e3c3c7176e 0x1d96500868f8972 0x6e433a85191289 0xc9440781d90eca) (w 0x1bc2f88bb7078e 0x216444388bb009a 0x2e12037c8590152 0x22bc44d88b50caa))) (q (q (w 0x22dc15288bb105e 0x1e245d043c790e2 0x194c45b89810a72 0x24b228cca111176) (w 0x18445d44539976e 0xc140a98103020a 0x7640868a010972 0xc94187880f0372)) (q (w 0x22ec4a286750a72 0x17c643888b7054a 0x6d450081bb0d1d 0x218450e46118372) (w 0x173c0ec851b0a26 0xc541928633101e 0x1844349897513ca 0xa9445d85f1176e)))) (q (q (q (w 0x146445c80a9116e 0x9144598871047a 0x1340378859078e 0x9144d5404d910e) (w 0x19b4397820880df 0x147a104c2a3026e 0xa6403743c78d46 0x146c42d89a51166)) (q (w 0x17ec314854f0a7a 0x21c44c08a15041a 0x173c2fc85d28a33 0x17e63ca851f0be3) (w 0x184633d866f0d46 0x151a050c0a1026d 0x18ce29285df13be 0x1094335824302e9))) (q (q (w 0x173c2e985eb01b6 0x5d63808aa513ca 0x1cbe02b8a030af5 0xce43b2c161101d) (w 0xd3c0e887649177 0xbc43f788bb12b3 0xa140d782e305ce 0x26ae18b827d0506)) (q (w 0x154445a49dd841a 0x284600f853f13bf 0x29f629089df0a79 0x28441718b9b0eb6) (w 0x2774121823f0412 0x83441788af1136 0x26ae12289aa8413 0x8fc1758a1113b5)))))) (q (q (q (q (q (w 0x27a416f82e50486 0x20bc457889b0626 0xa9410449db841a 0x1b7450a89ab13b6) (w 0x26042b08975132e 0x8261068aa50ca2 0x25624edc33317a1 0xa1417188bb05ce)) (q (w 0xc5c141827d035e 0x85c21d89669177 0x1b34268832b1156 0x21842d383a106c6) (w 0x8f418889a90c9e 0x179c3d987ef1176 0x17942ef81910826 0x25143d4829906b2))) (q (q (w 0x22cc29289811232 0x2a944ba89971356 0x82445886510dba 0x16c433d47b38cb6) (w 0x8fc4acc2eb1177 0x27a416f82e50486 0x22bc44d87b30626 0x1b745528975105e)) (q (w 0x2a6a3d9c65b0ca2 0x19ac3ac82031406 0x22cc3b283390e5e 0xb5c31d8633062e) (w 0x22bc44d82990546 0x81445885c7105e 0x170445a47658416 0x26a42a3858f0a9e)))) (q (q (q (w 0x8f413b89678a4a 0x1d9403783131166 0x82445887b3040a 0x2464552876b12ea) (w 0x196c33c877b1302 0x1f144ac82e48f67 0x27a441788af1136 0x17b42e74959854a)) (q (w 0x26ae3ac81f50a3e 0x82c4d581690cd5 0x27a4121823f12b2 0xa944fe806f0626) (w 0x279436e87b3116e 0x824552865112ea 0x221c41788af1136 0x196c026885910e2))) (q (q (w 0x17da3d9c8ad1172 0x148424886d10f22 0x196c29e861d0c42 0x2162368c919142a) (w 0x9f45bf80a1014e 0x20bc457889b0506 0x1e4642c8871110e 0x149a4acc6750e51)) (q (w 0xa6451989a50b4e 0xc0c16f89db0d9a 0x14d428c82e705fa 0x21c432886dd041a) (w 0x8f43d8858c8a33 0xc4c17281af1166 0x14a415289fd00de 0x25d436e8519116e))))) (q (q (q (q (w 0x251455286510e3a 0x19744388535041a 0x159454a4519916a 0x280e19b89db13bb) (w 0x280c54d858f1465 0xac2508c5fb0a36 0x28442ee80f70e92 0xa6418986ed0eda)) (q (w 0x2b9445982450bf6 0x1d2642c8887009a 0x1d244d285971421 0x22d432e8ae51166) (w 0x13445685191162 0x1d263d9888710b2 0x174c15e844913ed 0x1ec42c6851b0b9e))) (q (q (w 0xa041468bb10986 0x1f142b082e5035e 0x1c74496882f115e 0x1b744cb89e5128a) (w 0x8f403788b30ca2 0x2a944ba8313047e 0x2a522b0c2a50cba 0x1dd42d38b990a9e)) (q (w 0x37c501866b0c92 0x146c2e785d30bce 0x1974318882f1136 0x208a3bac8b3116a) (w 0x1dd42c385470b1e 0x1584102820b04ee 0x22cc189823d0486 0x24b44ba89e50ef6)))) (q (q (q (w 0xa94552867900de 0x14644588749116e 0x197442c8871110e 0x22b402687b3116a) (w 0x28c04e866a8a33 0xa343a4c1f50ac3 0x9f412e8b9a8eeb 0x1d6c14d830b0da2)) (q (w 0x2854106853d0a42 0x97411f827c8da3 0x15c44ef86d08f67 0x171c318882f115e) (w 0x196c107861c8da3 0xa42107c8ad1172 0x1a1c09b86c9012a 0x5c10785510aae))) (q (q (w 0x20bc457889b05c6 0xa6c14c88b9041a 0x226c1778748841f 0x83c2abc82f115e) (w 0xa0c13e86d10a4e 0x14d414d82a30616 0x1ecc48c88ad1172 0x15c453e420f841a)) (q (w 0x6bc14146c98b8e 0x22cc12286d19592 0xb945cd875b0d92 0x28543d9820f05be) (w 0x19444c089970dba 0x20bc45788b90cb6 0x221c5e7820d115a 0x21c428c831b009a)))))))) (q (q (q (q (q (w 0x265c368420f90b2 0x90c2d846c98ca2 0x27a4175867b0d92 0x1ecc3e286d185ca) (w 0x196c32889970dba 0x20bc457889b1172 0x19740d24749854a 0x1b8c08882f89047)) (q (w 0x208c2aa869f04b2 0xaec1068281002e 0xa1413c8b7484b3 0x1f1417286c904b2) (w 0x265c36e877b0f66 0x251432886790cea 0x1d2430a88b50cba 0x83410788b7054a))) (q (q (w 0x221c41788af1136 0x1464456885910e2 0x18741138790841f 0x246429285df0bce) (w 0x216413e82991302 0x2f1a12cc651132e 0x14c32481370bce 0x9e654d857d0b1e)) (q (w 0x1b8e10185610eb1 0x5c12c88b304f2 0xa0c13e855705c6 0x226c14d82a30616) (w 0x1dac18d882f115e 0x260448c86dd154a 0x196c32889970f66 0x22c43a488b71172)))) (q (q (q (w 0x21644568519041e 0x966026888710e2 0x1ecc12c86d105bd 0x21c441788af1136) (w 0x1b744cb851910b2 0x22b445c865b0ca2 0x14c52b4259910e 0x9844a7857b1536)) (q (w 0x179c3a6427984ba 0x14c32485a3129e 0x2a6c2be858f0786 0x19bc35187770406) (w 0x22cc13c81370cf6 0xa8c18582d70c66 0x22bc44d82990536 0x22c418d8631105e))) (q (q (w 0x171c103820b040a 0x1b46300864a8aaf 0x5c4455822306c6 0x168a3a4c5250656) (w 0x179c3bb861d0b6e 0xf0c02b86490cda 0x18c454d857d0b1e 0x253c13c866d1412)) (q (w 0x226c17081af01ae 0x192618d872f105e 0x20bc44d816904f1 0x1bd40b2832e84f3) (w 0x19ec34f86610e9b 0x192417582790f23 0x2b243a488b30e5e 0x18c441788af1136))))) (q (q (q (q (w 0x2a943b588b10636 0x246432886dd132e 0x22ca13cc5c71302 0x8f4122827712ce) (w 0x1dac458855704f2 0x24643288997154a 0x81433c877b1302 0x19aa13cc2070416)) (q (w 0x9fc12e89ab02da 0x22bc44d81af01ae 0x265c55289e5105e 0x196c1528ac90ca2) (w 0x1926054827e8aaf 0x17ac212474984ba 0x173c2e9816702ca 0x1d6c37a851f065e))) (q (q (w 0x26ac5cd869f0e02 0x155c5e08b0d0e92 0x18c441788af0ae2 0x19444cb8aa513ca) (w 0x59632d82a51592 0x292c2e884911745 0x974393867b057e 0x35c4a7866d0cc2)) (q (w 0x22bc44d8b31035e 0x265c55289e5105e 0xa9432d86510dba 0x15ec1d08bc281af) (w 0x35c175879104c2 0x2b240b288b30e5e 0x18c441788af1136 0x196c552876b0636)))) (q (q (w 0x19ba06bc8b7054a 0x147c2e8875b0bda 0x27944d5817501b6 0x26ac33581b9154a) (w 0x90c11f830f04f6 0x22dc15280d7048a 0x964105820704f2 0x2514552867513ca)) (q (w 0x22bc44d88b90cb6 0x21644388887105e 0x83c28c88ad009a 0x269450888b281af) (w 0xa6415288b715ca 0xc6c5e7416590e2 0x5d606b804d0a32 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(14,129207784521866),(16,515043509127709532471063355532),(23,118761685926023),(24,1121515068766748853),(27,3122240455364105195389349438561857214248787978),(36,9003105606939157643476),(38,16913186902),(45,126033247002113479417102347),(48,9298280542513239851177),(49,111611974123661),(55,4722848401019082522671),(59,16616688715103144019930474951534026758),(68,62871706577759590912499848),(70,136904768684193),(71,1450038),(72,435806883542358030672054009992),(80,136123914096138966376609638433908121001990),(85,1179791),(86,309519165923712734181814820878),(89,53199119357155448965939336),(103,133605763907630),(107,136354475982934),(112,1139544861915447469),(113,127242468005662085500534803),(115,846764701413171340),(131,139102785249468),(135,130307833077937),(137,16617195862012337758505627821839409158),(138,98968060395688),(144,15101264029),(155,16616688732438838669006218255830958086),(157,1288079525166628878),(178,7342858749445938726478327077822511),(185,9335169527061300281544),(186,133605696913494),(191,14631010459),(192,1414228693312036890),(200,133605831123122),(210,13577380161131920498736),(216,36572035410388215885144078),(229,14020088512500852293692),(241,80273610948643),(246,6641602578041531351174),(247,94018043199622),(248,98416425255046),(249,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194621209362531),(260,42041176119302369801570937641281970223),(263,123159664451670),(264,1288077325875019790),(265,10847144907794660253702),(266,10847144912192706764806),(268,11275657350),(269,15436406918),(273,1139539913509396685),(293,9150634522432981614804),(294,10994736874783114616842),(295,10994736881380184383498),(296,11544125578),(297,15704883371),(307,12685041810),(309,16979992749),(316,2821375057634216314878842064176477784011825191),(340,4192714342501109059612010883309064809450373186),(341,11289920813158069854226),(342,11289920815357093109778),(344,12081062034),(345,16241819827),(352,127243722429311588778786836),(355,116560246309013),(362,14020088508102268911676),(378,4169450606599229603872),(383,133605360902291),(388,136351858401432),(405,127008761258150),(413,139101979771053),(419,9335146994218279608473),(422,1121530462130905249),(427,29922832695026112912244742),(428,1139544311555596466),(429,1089990971155439762),(436,37783101309060161311834200),(439,16980541613),(441,12027736550504451858438),(447,1117019716349272262),(453,9298280542512233455817),(461,65591900464948588764602508),(465,247615514129579596624601300998),(466,5050854819189338533401534304747552),(471,12175328519691929477130),(477,14697521179),(482,1585329197751697440),(483,213862125977699),(484,15200693644017212915800),(487,1121514518809747640),(496,36574286156395326617550880),(505,1121520016703463627),(515,123709286916241),(518,15034097808),(519,103365435777184),(520,309519165923766777377276010522),(529,34760233285634986286137366),(530,12470404365078758055954),(531,12618090910408166268950),(532,12618090910408166268998),(535,118211795427475),(537,139104529907893),(543,111834825621627466419028018),(551,891425031574052344718489354278),(556,36271648796553706417479720),(558,136904768684185),(570,7933045819780329840787),(572,6678442016945235722380),(577,55497419007053436558229601451265015874),(582,576529479565541436),(585,1139547609419415733),(588,544999334170386520),(601,1288059731944095769),(610,183624683593798),(611,1012735900393173226457181380626),(612,1135043461982527668),(621,139104932561077),(622,563016481593032760),(632,1040450275608019079),(634,130306826453197),(652,123159664312380),(655,194620672491619),(656,194621209395299),(657,62128917282904),(659,15705358563),(660,16242229475),(661,16242262243),(667,1135041812513849533),(668,68009973136294474095747122),(669,1139544312226742453),(676,113652604392412726822567977),(681,576511335945879578),(686,7627077366491404415415201427030088),(687,13282196222757367775272),(688,14942159963120948363279),(697,139104597401805),(698,139103992914077),(699,576493741612023834),(709,9335174026812502778061),(713,576524531696156754),(715,2973824),(716,114852675792886373519163437),(717,37782510941179011878092822),(720,1504322686158422030),(721,13429788193594314162220),(724,1058470171004977307),(726,2066283061724913541134),(727,139104597393612),(728,14351864157160289263626),(740,12765561280206010277917),(747,1950089428668301334),(759,9150679564477508681926),(760,921139219441970303187357696050),(761,972895730300936330),(763,13724936101522781667380),(764,67798133153083089578344858618671038514),(773,1013428127618662560),(774,1558304301049856059),(776,4125806661722910743014263376384913609589063714),(779,63145469524914422804438884659992690768),(780,2535600816102142132265419658395682),(790,1414180314733232170),(793,7626787720865035874071287012728888),(797,2028404386284037923464322595741730),(798,101716369547318),(804,166029477404714),(807,1094503917571096746),(808,3539072),(815,14905550244087023403104),(816,14351864145614343323654),(817,309519165554813896897805541390),(818,14499438098204019736582),(819,128451098641342737766514699),(820,2312442300355490579888528234397714),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,3481969),(826,3514655),(827,3547451),(828,3383424),(829,14315123789751604543522),(830,14499591230488700059682),(833,3481873),(834,98967925956662),(835,14647165183078376472610),(836,3449113),(838,3416349),(839,136904298463385),(840,3383583),(844,1139514067401842736),(845,15089733922307694616582),(847,14794739135668052885538),(848,98967590600758),(849,3187043),(850,1040450275608510665),(851,133605831155925),(852,1139547611231617208),(854,1135030261869674529),(855,1094503917571219669),(856,1089991520709935306),(857,14647165200672710262850),(860,3247018808625516978190),(861,9298276039463032750258),(863,1400645325454360590),(864,2482304),(866,316946806048744545341571121166),(868,38687803168674654028349463),(869,282280554095039643588122443794),(870,963869287847886934),(872,139104530112700),(873,139104933011692),(875,138548666703896),(878,3547447),(880,247605237042488134778759692312),(881,282281160218219465731658104847),(883,118211594018951),(884,18136064235225958058344462),(888,8966176093294126874824),(889,12684976266),(892,80273610948709),(893,103915124400182),(894,94909679945351480543248443),(895,1090000317138518221),(897,14942313105852063088706),(898,1035908187906162790),(899,15052993570294320398402),(901,1089951383434608754),(903,13208386729564038815782),(906,316949223900487379383126261798),(907,190770636734478),(908,130307229155533),(909,360326455244308497),(910,3514703),(912,3187027),(913,9298253517067185127626),(914,80273610948720),(916,157233317101590),(917,1121530463943221474),(918,8966176092743431536844),(919,109417121574360793980559371),(920,3514711),(922,576514084792107088),(923,12416606354),(925,70370891841553),(927,136904701575337),(929,702641815480746012),(933,13651113095330338922551),(934,990389510379480791384550760467),(935,1116972981198831736),(937,1053922586415644778),(938,3210003717241516040217),(939,1117019716348870822),(942,1121523315976634537),(943,133605831098514),(944,120410281820299),(945,576527279736946744),(946,18883741308572117479571697325325464887654850427760178461270055),(947,163354646046384696539016463816118745096239),(949,3416427),(950,3481963),(954,18777373844846104901126468515104178191),(956,563003285842886688),(958,360328654267564046),(959,1094498968963571890),(960,563003285842821152),(961,1094498968963571858),(963,287236849347309189185243791398),(964,3449203),(965,127008761233542),(967,916177787583101432530488442964),(971,65288783422205408773849233),(973,2744448),(974,1053965464549842987),(975,1040449725651321031),(976,1414163272303001629),(977,4722929494952654798896),(978,648580472641036335),(980,3514715),(981,1540279456911474713),(982,8929206035155875692742),(983,111829918476942290041921591),(984,1504313883556061198),(985,11142108172536586280998),(986,1878064824006098994),(987,576487143736950822),(988,1094503367010066636),(989,9298276032309361516649),(993,940873120095320660024565923891),(994,11437499272096421175334),(1010,684627416971264024),(1026,1117020816129319062),(1027,13060772240176380764199),(1041,1657386792259428400),(1042,157232310468625),(1044,80273610948662),(1046,80273610948666),(1048,14315123807345938333762),(1050,981864992377716826),(1052,1008886590141939808),(1053,1035951066040360999),(1054,111838699131638170830815314),(1056,576491542320398361),(1058,11585118260682304167978),(1060,1558304301049856026),(1062,11326598117525976858630),(1064,1135006073687965820),(1066,13577366650333306880080),(1069,1139547611231772898),(1071,1139544861982482578),(1072,129207784546474),(1073,508945242947534865),(1076,13577380161131920097297),(1077,1058458625998422187),(1117,2028404385075001391856204877324298),(1154,1094495120471548102),(1155,1008885488952279089),(1156,13429788191944845393964),(1157,70371898556438),(1158,119311240405195),(1159,1360113478899417105),(1160,1008885488952279121),(1161,2941231),(1162,9150621011627119288416),(1163,1288079525166710806),(1164,3449209),(1165,123151745507355),(1166,1094503917638443206),(1167,119311441690777),(1168,1540279456911474743),(1169,126458467762203),(1170,129758144512172),(1171,4169401060402902859798),(1172,1013424828815311009),(1173,157240565030934),(1174,576493741612089370),(1175,576514084792041504),(1176,492747810991224017340240771176099479879714),(1177,576514084523606048),(1178,3481959),(1179,4722884455657577693222),(1180,3088512),(1181,1117019716349132998),(1182,3023183),(1183,3547423),(1184,238046415110158),(1185,11142297321521979711530),(1186,3506304),(1187,2351232),(1188,2482463),(1189,1135036313881641130),(1190,1288079525166710798),(1191,11142315338119512449038),(1192,1135043461982617785),(1193,14020088512500382261301),(1194,118211527385238),(1195,166578159304718),(1196,235848398487574),(1197,2170465435547780508135207559380998),(1198,1139498677192310924),(1199,123709756276890),(1200,123709756227737),(1201,1139547611231568050),(1202,103914385932346),(1204,3514721),(1205,3481935),(1206,10469900315),(1207,2951812344557387202574),(1208,9150675058121249792105),(1209,3383643),(1210,3416379),(1211,2580767),(1212,3209985700644520198158),(1213,1134987379708313724),(1214,1396163716999209010),(1215,2028448957264014187371642338213922),(1216,3440768),(1217,3481903),(1218,534854176828936409132123234440),(1219,1292563883072208918),(1220,3449175),(1221,1504264404458881038),(1222,3247018808625516986390),(1223,15101198425),(1224,1292563883072307222),(1225,2028448957264014187361744988487686),(1226,576487143736918030),(1227,3547439),(1228,1950085030084919310),(1229,1117015867252219958),(1230,316941969902780279295553617942),(1231,3416445),(1232,1121530462063755417),(1233,18136064257745605194104854),(1234,1139547611231699122),(1235,1657386792527921249),(1236,1094504467595583658),(1237,549957784193497929607120731413282958934050),(1238,2892111),(1239,3416411),(1240,333304857480085518),(1241,157785287868430),(1242,16644833409),(1243,1116991675178483832),(1244,1139544311555875029),(1245,11031450212346624032774),(1246,1089970077414260850),(1247,1139539912569716924),(1248,1771099121151471960078),(1249,70370891841550),(1250,98967590600762),(1251,1135030266030686301),(1252,129206173802669),(1253,138554371612844),(1254,94905289007684416478355482),(1255,3039547),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1035947767102824487),(1259,35063091961344752762634262),(1260,1135043461982617789),(1261,1139528366153859158),(1262,9187577554025263235241),(1264,767614100285683728870908674075),(1265,2028466291749516060052333485178886),(1266,3416435),(1267,11142315338119445266446),(1268,11437526291494759424041),(1269,13651153631026661179442),(1270,1094503917571063974),(1271,129207784038539),(1272,1094503917638443174),(1273,16979501117),(1274,1117027414004408500),(1276,16980082805),(1277,32644945066126123295170586),(1278,11585073225236054728730),(1279,13355929156954310008879),(1280,14362542103),(1282,1134992874514653275),(1283,2028456387322249135360833805762570),(1284,224308023312483),(1285,139104932765884),(1286,1504261105521393678),(1287,7416487435123968778406),(1289,129206643695786),(1290,3449191),(1291,118211594494102),(1292,1000293334364073782189368819741),(1293,123709622509772),(1294,136904298930380),(1295,119311240364231),(1296,8301958174457740894356),(1297,1067476821309317323),(1298,972895731106119826),(1299,1288061931168702481),(1300,6383294111765882896523),(1301,9150598488137598763160),(1302,136905573728361),(1303,15101141152),(1304,1139547061408858329),(1306,1035891143395270710),(1307,1094495120471548054),(1308,129207314784410),(1309,968386083359498375),(1310,133605361361050),(1311,157232310435857),(1312,136905573990569),(1313,9664118799),(1314,8458366497383761163934009743867930),(1315,15101173905),(1316,10551947470165225160721),(1317,576527280542253112),(1318,76171477310752275358351477),(1319,576514084792107040),(1320,896308694488260742),(1321,118761684885527),(1322,235850613473294),(1324,127007620407462),(1325,1099011915513651410),(1326,1292566082363932698),(1327,123708816728209),(1328,1121520016703504534),(1329,128657559011532),(1330,2066283061724913516558),(1331,129207314825421),(1332,123709555384477),(1333,576519582283071502),(1334,1666466566462398514),(1335,111610900471954),(1336,70370891874326),(1337,1058469618900009113),(1338,15101198525),(1339,3473536),(1340,3022976),(1341,123709622419609),(1343,1288061931168702486),(1344,7933050323380293140618),(1345,702645114417455128),(1346,1896078671618916402),(1347,136905506881717),(1348,124806650757288),(1349,563012083009781840),(1350,38689205292379185883955232),(1351,127558852821063),(1352,1062978719844090060),(1353,118761685827607),(1354,1121530463204958380),(1355,12987084355170791399456),(1356,1121530463943221479),(1357,13355929156955920621615),(1358,1558296054712582203),(1359,14698102859),(1360,576509136654090262),(1361,576510784042172438),(1362,3408000),(1363,4722929486155286315037),(1364,1094503917571219657),(1365,563016481593065532),(1366,576529479565672540),(1367,1117019716349132973),(1368,55616491349509745386070151),(1369,15200693646216236204092),(1370,1035946675981140168),(1371,127558852821160),(1372,76171477315286115515269330),(1373,1135041812513841332),(1374,1288077325875019802),(1375,136904298914000),(1376,576509136654090295),(1377,127558852591655),(1378,1089950282312196177),(1379,10470252679),(1380,576493191252230170),(1381,15101264025),(1382,8043744303020015943879),(1383,127000640020519),(1384,1508732266602610702),(1385,360328654267564049),(1386,576491542320398358),(1387,12081062027),(1388,1044962122311016615),(1389,15101198369),(1390,1116961434917298230),(1391,113643749955257346237980728),(1392,1950088878576943126),(1393,1044962122311319752),(1394,1139547611231772903),(1395,127008761233547),(1396,1116976276444995642),(1397,4722911482202137485337),(1398,136355079921832),(1399,1612345848116207654),(1400,14462706768234112671750),(1401,14295900304),(1402,123709555384464),(1403,16980476061),(1404,851274898848587915),(1405,1121523315238314134),(1406,136903762043084),(1407,16980541597),(1408,136901546647641),(1409,14698102867),(1410,9187573047126564462797),(1411,1135035757280059467),(1412,15200693639618629533776),(1413,247615514129584100224161562642),(1415,1094495120471548039),(1416,4464503924086947323918),(1417,170161290407195015609613930756355599433762),(1418,103367622207080622914215958),(1419,136903225057464),(1420,157233317150742),(1421,139103993176252),(1422,157233317150746),(1423,136903761952921),(1424,70370891874321),(1425,15100805201),(1426,442383),(1427,1135036313881682090),(1428,136904298897568),(1429,6510223414),(1430,601692661014597148005957599258),(1431,70370489188366),(1432,11437499272096421175318),(1433,14698496027),(1434,8338838141910135947288),(1435,810742502202212376),(1436,1053941280395296874),(1437,810742502403670154),(1438,119857236893723),(1439,10552519480646496944142),(1440,1558314196654506013),(1441,3039519),(1442,1139547611231748280),(1443,64080005226082965445083276),(1444,9335174027362258354361),(1445,9335169527059756753101),(1446,128646484713515),(1447,1008905284121591904),(1448,544988887132012576),(1449,85768014348315),(1450,1040450275608436886),(1451,123154966257689),(1452,31131869213123432084062222),(1453,13466573562360965169186),(1454,569498362565343814608765706272),(1455,70427898814747242860322966),(1456,1630433370859986986),(1457,4722929499351238410332),(1458,118761685925911),(1459,133605361377434),(1460,28455182449),(1462,1396163716999208998),(1463,16979828853),(1464,1094504467595583690),(1465,103365905481785),(1467,1288061932712206361),(1468,129207314391179),(1469,7969961829223145488518),(1470,62871706699349633019265160),(1472,14905496164052754554914),(1473,1288079525166833686),(1474,21270183481367067735327128900281384994),(1475,91282533492991351870316558),(1476,109412398870107956040917039),(1477,972895731106341011),(1478,9150688561780017922200),(1479,1504258906229702670),(1480,563012083009323025),(1481,1288055334098911249),(1482,122408351372412926619615298),(1483,123315045737123898500644930),(1485,123617129618052973334986786),(1486,1040455772965273766),(1487,108203325476538538166509615),(1490,1914089222441812010),(1491,14351864159359312551942),(1493,576522881220673568),(1494,563012083009732650),(1495,1013397887625928849),(1498,123709756252314),(1499,1013427569674379291),(1500,173174826385422),(1501,2213875024314650247182),(1502,1013428677642551441),(1504,38687876996188294187540502),(1506,1067476821309268121),(1508,12765583798204147130397),(1509,139103321948320),(1510,123705796796561),(1511,139104933011644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209313 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69212cc75b0bf1 0x96433782250452 0xb9415d86c9048a 0x20bc45787b305be) (w 0x1b744cb8aa513ca 0x197433c877b0ca2 0xc140ed834e834b 0xa1414787cd1402)) (q (w 0x1a6a2abc1af04fe 0x157a2f6c82f1136 0x9842e185c10712 0x1d341ab438984ba) (w 0x17c439783890d3e 0x17b43b4879504b2 0x2b242ab8bc10576 0x18c4438882f115e))) (q (q (w 0x279445a86150636 0x19e43bd8651132e 0x22c4552876b02ca 0xaec06d8b3084b3) (w 0x174428f875b0cda 0x8fc30882bf0b9e 0x81c12c82450486 0x5d445b81a50416)) (q (w 0x1dac4f286dd02ca 0x22bc44d8aa50ca2 0x18c44388887105e 0x83c30a88b10a32) (w 0x35c45a865d10b2 0x2e7206bc8ad009a 0xc5a0b2c5250c02 0x5d635e8975176e)))) (q (q (q (w 0x1b7418b81af05c5 0x696552865112ea 0xa2414680a70141 0x5d4141827d116a) (w 0x28641788af1136 0x83445889390c65 0x2802107c8b7040a 0x1914366840f03be)) (q (w 0x26a41ac85df0b4e 0x22c417185250c66 0x260410486dd1232 0x21c410788b70ca2) (w 0x22cc10780a1047a 0x28643882a50532 0x9140ba81a50505 0x1dac48c876482eb))) (q (q (w 0x22dc552898112ea 0x2840ba820d054a 0x2a414140a190e2 0x2edc0548bba82eb) (w 0x82632c88b4834b 0x1dd413e40a18142 0x226c4cb87b30506 0x83e328882f115e)) (q (w 0x5d6328899702e9 0x5d412cc20d04f1 0xa94050830b116e 0x28645c820910e2) (w 0xc4409b80a7165d 0x226c0d28243047e 0xb64177882f115e 0x196410740a78412))))) (q (q (q (q (w 0xb5c053830b116a 0x221c14d82a30142 0x35c026885910e2 0x196429c40a19172) (w 0x1b7432840a7916a 0x21c412c82de82eb 0x5d61048175014e 0x2cbc32882db1331)) (q (w 0x2edc05482850cb2 0x1fbc0ef834f116a 0xc6c0ba82e705e2 0x21644388887014e) (w 0x28445c80d7009a 0x19ac10689aa814f 0x90c11f89e905be 0x1b74091811d048a))) (q (q (w 0x194456a8ac913ca 0x226c5db8209154a 0x22e4438882f115e 0x2f145184175916e) (w 0x21620d2c5150a26 0x8fc45d417582ea 0x226c5648b2f0486 0x824054882f115e)) (q (w 0x22e417782eb176e 0x221c05080a702ea 0x28606b885910e2 0x29e18189db179d) (w 0x1242ee843b0561 0x276c2b28527134a 0x191c5e785a50666 0x1aa45a28a1d095e)))) (q (q (q (w 0x35c02685fb014e 0x12e456540a78142 0x826152892c82eb 0x19d40ba8a010e51) (w 0x2edc43889fd0dde 0x9664ac86da841f 0x27944c1894f0c21 0x1a5c04b828f0642)) (q (w 0x6cc3e6880f0d26 0x22bc0dd81e103b2 0xbb41068bcb105e 0x96459882e50576) (w 0xc6c0ba87ef1402 0x18543188bb7041e 0x22dc43882a5116a 0x216444380a1014e))) (q (q (w 0x9fa026c0d7009a 0x5c452240a19292 0x29e0b8818109c6 0x35e131826d0b11) (w 0x1ec20bac2450625 0x16940b241818152 0x188422685f682cb 0x2d6c2d1420f8c3a)) (q (w 0x9b6054894c84b3 0x143a01cc0390179 0xea44ff40bd962e 0xb6e50e851284f3) (w 0x69a0eec1dd1799 0x17a4410430b810a 0xab642682ac86b3 0xe2648184e31191)))))) (q (q (q (q (q (w 0x5de002868b02ed 0x103e0db89490505 0x11361a8835508d9 0xab60f480dd0559) (w 0x146609389911579 0x1caa29cc4e30c81 0x17422abc5d90bb6 0xe74023455f9602)) (q (w 0xfdc1fa87d8873b 0x176e32a88d28bb3 0x2c62246c4e30919 0x3c59d45ed8232) (w 0x1262fd80488be3 0x26522fbca790b89 0x27e42e845f9841a 0x1f7c27187ce8c43))) (q (q (w 0xb1e22d82c68c67 0x1a2e1068ad1171d 0x186a364c2991259 0x21ca366c5330a5e) (w 0x133a380c8ab024e 0x2a9449789af077e 0x2140d1472f89c2 0x1d3602180c88e93)) (q (w 0x1d9600380090305 0x67a3bac17110d9 0x181c3154791810e 0x1ec6081814e8f2b) (w 0x53a35fc6bf05c9 0x83457747b38086 0x1fbe08281588f9b 0x3c00580110e85)))) (q (q (q (w 0x2c00887248e87 0x22744bf482f801e 0x25fa426c8bf1066 0x216642188df1146) (w 0x21c647b84e31185 0x18a244ec86106c5 0x105c4c948ad8bfe 0x174c4e78318915f)) (q (w 0x18b6122862c9163 0x17c245cc39302ad 0x704405426384c6 0x2466106870e9177) (w 0x159419b83331511 0x7040e387be92b3 0x25fe10c875692cf 0x23f24cac1c70f91))) (q (q (w 0x23c24ccc65d0cae 0xa5a4e7c893048a 0x1ba24edc1ff0402 0x1e9444946e9848a) (w 0x277e0e08a7e8f4b 0x1efa4fbc1bf1025 0x25b414787c902c2 0x280e0e3859a93ff)) (q (w 0x44007800b1069 0x7140e087e09423 0x23240b888969467 0x29e6149882e94af) (w 0x29f60e381c50f79 0xa02565c09b0f9d 0x23143e78acb051e 0x2b4627185229597))))) (q (q (q (q (w 0x2bbe0ea8293069d 0x2842580c3311379 0x2692586c3350662 0x11441544b3b822a) (w 0x1146254856c8553 0x232a577c33515dd 0x22225adc89902e2 0x1f225b5c89909c6)) (q (w 0x6cc04b87cf02e2 0xcd457c4b75836e 0x2dfe1fb87da95f3 0x2e6647e84dd11f1) (w 0x2e7644c824511ed 0x7b25cccb9911f5 0x3820f6c00f0016 0xe3c26040e1866e))) (q (q (w 0x1d8a1c7c47708fa 0x7540d044c18aa2 0x19e431c8b089743 0xfd42a884990a46) (w 0xfec1ff82a88c73 0x2d4452784990f32 0xd3a154c5510cf2 0x22221fdc1d115f2)) (q (w 0xd3a0b1c80b02c6 0x15442fb43ff850a 0x29fc48b88109613 0x2ab62c88aac96a3) (w 0x1c924abc95704fd 0x1c16382874f0982 0x29e23a7c1e51701 0x7fc0304a79852a)))) (q (q (q (w 0x18ee0f4863a80c3 0x9625c0c1cf175d 0x7a409b42598a62 0x123632b848c826f) (w 0x2a5a30bc65b0c2d 0x195c29c4a978cb6 0x16be30085ae8a73 0x1e8a1c5c3950715)) (q (w 0x195c05347a38caa 0x9a613485f0814f 0x23422f8c6450bbd 0x2bd43074ba38b22) (w 0x29fa57ac64b13ea 0xa3c3eb4ba98232 0x1eea5d7c245139e 0x1efa5d8c76309ba))) (q (q (w 0x6f44104bb38386 0x2efe0de881a976f 0x2f0628a890d0d61 0x29fa5e1c331169d) (w 0x29ec28b4bc5837a 0x2f36198834e978f 0x2a0e54181bd1765 0x2ece4a28675167d)) (q (w 0x2b25e8c3f9171d 0x113444d40ad87f2 0x145c1cd8020889b 0xe6e138894a8043) (w 0x221e44384891115 0x226e3b18bb112e1 0x259e4b389f70fa1 0x1c0a44dc89b1731))))))) (q (q (q (q (q (q (w 0x2efc3fd44018802 0x2e6648388d293ef 0x1f725d8c1bd1025 0xa3c3ea4bbf8386) (w 0xd945494bd391d2 0xff61fe84009527 0x10d45338a1b1569 0x2b614780ac8803)) (q (w 0x1e825eac43509a9 0x6f440e47a1864a 0x5844314bd78ffa 0x1a96352836290c7) (w 0x1b2c35580030429 0x2a6a001c1e90cfa 0x87c001852d0a62 0xc5c141825d0572))) (q (q (w 0x260c122894f0c5a 0x1a4c34b89750ed6 0x221c44b421f82e2 0x2a410f826c8cfb) (w 0x1b2e17383fe843f 0xd3a443c295069d 0x7bc4a54bd9964e 0x2f761fa8b8e97b7)) (q (w 0x33606881990199 0x66607f81cf029d 0x6725efc42d0bc1 0x11fc5b24be1839e) (w 0x3cc07a85e496cb 0x108621088ae97c7 0x2f7a01bc3bd006d 0xecc26a46018c02)))) (q (q (q (w 0xd841e686b0915f 0x2f961c5840a97bf 0x298a1bec39106f9 0xedc26a4391915e) (w 0xf4451848af94c6 0x25f3c4a51436 0x26c0564be9841a 0x2fae014854a815b)) (q (w 0x2f6a3dcc3610f71 0x24125edc1f303f2 0x27344364bed8f3e 0x2f3a5f7c87b1012) (w 0x4221a6c5fb069a 0xe2c540410981d6 0x196432988fc8717 0xac013847a97e3))) (q (q (w 0x194c32a88fa97e7 0x270c04c87ce97eb 0x5c42664bf79546 0x29f45ab87f297f3) (w 0x59c3648b2c94fb 0x83436082828d93 0x2d5e13680008d83 0x1cda364c3250d91)) (q (w 0x25d40534bfb81de 0x189c2a185dc814f 0x2ffe054800097fb 0x76428a4c018372) (w 0x2fc65f889029807 0x9e25d1cba311a5 0xfd44624c058b22 0x302613688bc980f))))) (q (q (q (q (w 0x179251dc3771475 0x302e23b875f01de 0x5424c3c9870365 0xc62606c0ff0252) (w 0x2cf459f8c0f92ee 0x23d432c88f09823 0x232432c88c49827 0x305e0548b2e982b)) (q (w 0x23b6476865911d1 0x306632c83f90fb9 0x2fc260dc9dd0a4d 0x8343e34bf197ea) (w 0x2e2c5124c1d8faa 0x2e8e5d188d89717 0x21f260fc51b0039 0x2362610c8e9041a))) (q (q (w 0x1faa2edc9990bb6 0x4fc0ce4999838a 0xfe404d86c49847 0x2cee5448b3a8d8b) (w 0x132e1d487170995 0x263238bc65d11f1 0xbf4018498d8232 0x1ccc49f81b28063)) (q (w 0x2d744364c2588d2 0x6cc48b8b52984f 0x2a4e54983e4922f 0x25be1d4824512dd) (w 0x136421583cd06c5 0x25340ad88c709ae 0x2a41f24b53836a 0xfac270850a9853)))) (q (q (q (w 0x30b61e584089857 0x19b2617c1610369 0x142c1f18b9700ae 0x28605081b69863) (w 0x37c4c94c33812e 0x88413e40df888e 0x30de03f8274986b 0x1cd632d84890e69)) (q (w 0x19740ad810d182d 0x2bbc14a89bc982f 0x4f409f81030192 0x219c60b88f89873) (w 0xc0417d89bc982f 0x30f612d81369877 0xc5c267864300a6 0x25cc4cf81b9062a))) (q (q (w 0x1d143a3893f0cee 0x5c427185070ea2 0x12f422984d7118e 0x56423f8b1f072a) (w 0x4ac43f80d107d2 0x229447080150046 0x8e32b810d09fa 0x190c029801b1879)) (q (w 0x6e418a8317099e 0x24fc33b8973133e 0x26743a887450e8e 0x231c0b884e30a0e) (w 0x11fc43f84d7116e 0x564078812907d2 0x8c021870b01a2 0x26f4480821d0cae)))))) (q (q (q (q (q (w 0xc6c198819b0672 0x2294470834f112a 0x30ec043807d021a 0xcc45d04023810a) (w 0x8c14a89bd0206 0x1d32011c81d010a 0xcd419889bd052a 0x20740118c39033a)) (q (w 0x231c3b68c048047 0x162426c8b6911e6 0x1a447c89cb10ce 0x67c072870b00ce) (w 0x19e480802701a6 0x135c4638171165d 0x19c02e870b01e2 0x26f448080430cae))) (q (q (w 0xd3c44a83310672 0x30ec0138093021a 0x26f4081847880bb 0x17602e80bf052a) (w 0x21419a8c2315dd 0x207460b802300ba 0x71c0e087fd0fb6 0x68a011c1bb038a)) (q (w 0x231a02ec085066a 0x240426c88f915a2 0x34c19c847f121a 0xa54021834f02ae) (w 0x30ec0828103137a 0x10c580406780ba 0x30ec033814f033a 0x221c4de406780ba)))) (q (q (q (w 0x39661d81030336 0x10c0618bcd1379 0x30ec03380e5029e 0x1f6c40e805d80ba) (w 0x8c0dd81c70382 0xd3c061814e80cf 0x1c52072c1970326 0x23ac4b8836b041a)) (q (w 0x219c45b854b0912 0x1c2c5f9802b0052 0x324069806515da 0xb9c0a380ff0296) (w 0x196c0d388ff11f2 0xcd4577830511fe 0x21fc0fe8293010a 0x6543d989bc8327))) (q (q (w 0x69a23ccc3b0662 0xa544de84bd8206 0x30ec0728479069e 0x7043ed881d0326) (w 0x19c01181bb038e 0x8c0e287fc8047 0x19e06281a68047 0x153c1b28ac305c5)) (q (w 0x19443b18ac10dba 0x23fc47c86591136 0xce408340e590fe 0x286c45b847f01ca) (w 0x297c0dd8513143a 0xbc428a802311aa 0x287408c88ff10fe 0x297c2898a1b116e))))) (q (q (q (q (w 0x1ff401188d50376 0x3940e187da81cb 0xa02072cbd70ffa 0x156458941938c76) (w 0x8f453988f288f3 0xa3c04b827f129e 0x2da44c181dd0fb6 0x8c46a81bb1202)) (q (w 0x23e4433889501ca 0x12e45a58a7a8cb7 0x77428a851315e6 0x8c46a81bb0cb6) (w 0x524069402381ca 0x7fc2b740e5833e 0x196e1228ac88adf 0xfd428689ad07c9))) (q (q (w 0x1c56147890e8e17 0x154a3a6c25d0cdd 0x58428c4751883a 0x10742684519854a) (w 0x219e165864a8f67 0x221e04c89b3147d 0x1e1e10682a50f0d 0x96e130825b062d)) (q (w 0x1364209815b1849 0xf8a44dc3cd09ea 0x26244b584690746 0x1a5434b836d06ce) (w 0x243e04c81b7110e 0xee24b8c2a505c9 0x56c3be499d801a 0x1df626a84d70742)))) (q (q (q (w 0x2e1c44785f910d9 0x2d4448b8888935b 0x16141e58a909367 0x1eae24787aa937b) (w 0x2912364c4ed0d91 0x1ed45524a7389da 0x79c0f5857c8f6b 0x6e41ef846c9587)) (q (w 0xbf445643df89a2 0x195433c8ab2915b 0xfd43d14ab38b22 0x2c06014821a95a3) (w 0x291c3dc8a2f06c5 0x10744244b1383c2 0x2022424c87310f6 0x7840ec87c7144e))) (q (q (w 0x2ebc3d24b4b8376 0x264a5a8c2810506 0x2a7406d844500a6 0x5c3d4872f0b92) (w 0x29c44a28675036a 0x24bc527838702c2 0x120424387068b93 0x264e1b5846a8e5f)) (q (w 0x67a54ec36b1541 0x2a44324b8787a6 0x2c8e59188d2979b 0xe1c24a83bf10b1) (w 0x2dc09b81390cce 0x2eec05086890642 0x18ec34a869700ee 0x29fc14d82a3040e)))))))) (q (q (q (q (q (q (q (w 0x45c0d889870416 0x2194449896d05e2 0x237c42188a310fa 0x29bc26b40779036) (w 0x1dc47d40b789aa 0x1f640ec81bb179a 0x2c8c0ef87fb03c2 0x111c0c5407791a6)) (q (w 0xe04381813981fa 0x46423486b9077a 0x143c45a847f143a 0x228c318865f157e) (w 0x77c3fd83e911be 0x1f6403a80770c2a 0x2624349868d03c2 0x206c0af81b50d2a))) (q (q (w 0x2c8c5e681bb03b2 0xc9444943bf91a6 0x206c0dd818f0ccf 0x924449418f83b2) (w 0x11a42098a6711e2 0x2314287847f143a 0x1d40af818f09da 0x7843ec81d91036)) (q (w 0x1fec55f88b50232 0xefc47e418f83be 0x1a3402d8989031e 0x1d40da86930d2a) (w 0x6ec5e683e902be 0x76440d81e10fb2 0x16e03b88d31646 0x1d61c383810d71)))) (q (q (q (w 0x4d423480b50271 0xfbc38180fd090a 0x2afc45a811900ea 0xfa446f88a30cbe) (w 0x76440d81e10fb2 0x1dc30a81df0ff6 0x262434486930d1a 0x2f340dd81b50d2a)) (q (w 0x4d209cc8d31646 0x143c45a847f0232 0x199c0c64135957e 0x76440d84f901fa) (w 0x1a4c34681df0ff6 0x3f65e681bb036a 0xfa40afcabf1169 0x6220c7c8d300ee))) (q (q (w 0x4d405a818b0c6e 0x63c1b6866101f6 0x210c45188311362 0x7843ec83e911be) (w 0x77c3fd81d91036 0x1a24349868d00b6 0x2f340dd81b50d2a 0x2c8c03b813901fa)) (q (w 0x1d40af405b91a6 0xfbc02d407587d2 0x1f640dd8bcd00ea 0x2c8c0ef87fb03c2) (w 0x7644b6807711a6 0x25b202dc8d31646 0x1d64698b2303b2 0x57c469898f1319))))) (q (q (q (q (w 0x1fec1f483d911a6 0x1d402d807703be 0x16e4698b230376 0x15f203ac3c304b1) (w 0x5c444940b58b2e 0x2b8432840fd918a 0x4e61528ac8826b 0x1e820afc93f036d)) (q (w 0x62e1528b7712ee 0x63e3d081611771 0xefe32682650b0d 0x1932139c2730c99) (w 0x2e1418d890116a6 0x81416e832b02ea 0x19dc47588b70506 0x1b040938997127e))) (q (q (w 0x2384452890b0ca2 0x9140548023108e 0x2f2a1ecc5710a56 0x121619c83ef83b2) (w 0x4dc2c783ad0af5 0xc84103820b0c9a 0xc5c18c82830636 0x1a5c4ba876b1306)) (q (w 0x20740b081b50d26 0x8c47088a5090a 0x1c5c46a82450152 0x165e43f800107b2) (w 0x240231bc65511f1 0x21fc1ec86370b2e 0xd2405e43d98002 0x102a05eca2f096a)))) (q (q (q (w 0x143c1a281e11636 0x243c46345978a26 0x291c37f87db158a 0x129450e88b71402) (w 0x2f42cb847f0972 0x238447c865911fe 0x19d44a28023108e 0x121440e8161036a)) (q (w 0x23cc00080a90046 0x30ec45c459787b2 0x15d40e8847b06c6 0x135c40e891f0856) (w 0x231c0ad81611472 0x1ff445b826d036a 0x43408b8127127e 0x235438b890b0ca2))) (q (q (w 0x2a443f80230b2e 0xf661ec88f30002 0x30a428683831861 0x20740e8805d16fe) (w 0x1ff40da815b02c2 0x48c3a2893f0e3a 0x25140868117023a 0x195c48586790ca2)) (q (w 0x8c42388e1114a 0x240400080a910fe 0x56c4af405d87b2 0x6d40ef88c70707) (w 0x45c49f87fd04da 0x235431b890b0ca2 0x2a41ec890100ba 0x2254000887f0046)))))) (q (q (q (q (q (w 0x1761e58b7c8047 0x10221ecc1171545 0x74c517440994d2 0x165e1ae8a3a8aeb) (w 0xe7a31bc09712ad 0x12dc0b9465f8ace 0x31c03344b18962 0x181c50f862e80cf)) (q (w 0x2a41f340c78c52 0x1c5e04b89c08ccf 0x32a3edc4ad08f5 0x76c069403d807a) (w 0x211e4c588d88ffb 0x26044c48b0308d1 0x297c0eb82da90b3 0x115622a844085b7))) (q (q (w 0x2afa432c2391309 0x1154315487f97ca 0x12bc3ca445586b6 0x176448888d28f2b) (w 0x22561cb8c2c8bb3 0x229644c8c2f1041 0x1c5a45ac9471299 0x22de3e8890714fa)) (q (w 0xf9245cc9270001 0x8f43aa48c787f2 0xe041c285be8eab 0x20bc32c89b68703) (w 0x18de0b0863691ab 0x2f02470c1171631 0x144c28a845717ce 0xe5c25b850e91d7)))) (q (q (q (w 0xa54180834e896f 0x23e62fd85dc91e7 0x16ba479c1db11e5 0x6f45d445af86c2) (w 0x1e460eb879091ff 0x2ab2258c4b90961 0x195c55349018caa 0x249e32c8b089223)) (q (w 0x108206fc35501bd 0xd7c204435586aa 0x108632e86388813 0x13021c5c3cb0715) (w 0x197438544c18cb2 0x194e3298b628c73 0x1022385c65d1755 0xbec005440986c2))) (q (q (w 0x2a405049478602 0x263e5ff8210931b 0x1662019c0ab0065 0x288c26c45998646) (w 0x306403b4a1f9462 0x207c0b0889680ef 0x1f62511c96d0cb2 0x10ca51dc7dd0cb2)) (q (w 0x2f4446044338666 0x22ae45587cf118a 0x29a640f86591035 0x29be4498659112d) (w 0x2a9e41086551035 0x1782556c79b17a1 0x17f45fe4ac597f6 0x28cc5d887f29593))))) (q (q (q (q (w 0x1fc408b887295c3 0x235c17888409613 0x17c0d348418fe6 0x11a0bfc18302fe) (w 0x5560aa815303b6 0x2cfa420c84110e9 0x2322591cb3d14ba 0x2b5c1284b5385e2)) (q (w 0x2cfc0b181b495af 0x2d8e0328182967f 0x29c2583cb071195 0x2df643a87f3022e) (w 0x211e47e8b07108d 0x1722583c1ab07c5 0x19d458e44e589ca 0x115c30945c9928a))) (q (q (w 0x2f3c13886d296ff 0x2eae09481989753 0x262a5d8c91f1819 0x104c5a04bb98f36) (w 0x5fe0bf81a09683 0x163250cc2bb1431 0x21e2134c58504d2 0x169457e458d824e)) (q (w 0x114c03586b10b12 0x1ae1db84d509b2 0x169432686f30b11 0x19a2035c06b0762) (w 0xfd44494669911a 0x14943ae82688de7 0x2f362ff872a9783 0x7c407681f30bc9)))) (q (q (q (w 0xbc1db847709ae 0x9a25ebcbd5086a 0x1cc44c94269979a 0x119c1b5858c9327) (w 0xfc45cb446788d2 0x2ca284c5090a1a 0x1024203450d8076 0x102652f860b1436)) (q (w 0x15445c7893d0b89 0x26c147868a8b1b 0x1a2e2c888548c17 0x21560ab82cd02a1) (w 0x29020b1cb3d02c5 0x20943e3493d8bf6 0x29c44a281270cea 0x2ff6122857697cb))) (q (q (w 0x1eba602c3651851 0x27944ba89fd13e6 0x1dd63ba88728f5f 0x205a4f9c28f11f5) (w 0x303640d881f0932 0x219a60bc2f11011 0x305c3f04867859e 0xefe2d383be982f)) (q (w 0x1aa449e82cb1675 0x14945f142cb979e 0x10b425084769833 0x2aa42f9832a8943) (w 0x2dea2f9c52506ea 0x1a9e21681910d4e 0x250a51aca3510f5 0x1adc1274b7b848a))))))) (q (q (q (q (q (q (w 0x1e6e3cd8b8e9847 0x15da165cba90595 0xe72612c92d0c76 0x2aa41b1439d8472) (w 0x138c39a4aa98d5e 0x132e27184ca985b 0x11a2618c0970fb1 0x2c1c2674c398e62)) (q (w 0x13bc2488522960f 0x151c11b87569877 0x30fe38189aa987b 0x1d1428385b50ca5) (w 0xc8c4054c418cf2 0x16d431f82bb0cde 0x16d61148803102a 0x18fc2e182bb0e99))) (q (q (w 0x310e15b89aa8e9b 0x1d342c8859f0c32 0x15645cb8b950b6a 0x205424c861b0452) (w 0x13bc2f4880d1006 0x19e43d387990ef6 0x16d632c89810f12 0x167c622cb9b1011)) (q (w 0x13fc5cb85490e9a 0x1e643d385b5092e 0x200c40a86790ef6 0x16d62f48659101a) (w 0x205440583231889 0x137440f474d9006 0xb8406d8424988b 0x19bc15c880913d6)))) (q (q (q (w 0x147c55987a304ba 0x260436e87890f1e 0x187456f855b0ca2 0x1d6439086790f32) (w 0x13fc5cb8b951062 0x16d46228489092e 0x205450284ef09e6 0x18c432c880d1006)) (q (w 0x36e409881f0bd2 0x156c30c82b91355 0x17a432c861d15be 0x1c1c381874d0b3e) (w 0x2aac32987890b3a 0x203440188151302 0x13fe2f489010cb2 0x124424b86790f32))) (q (q (w 0x36c409881f0cb2 0x19e462083c88ab7 0x196440980db0ab6 0x1a9206dc81f0bd2) (w 0x20444078a67123e 0x164c2098419082e 0x19bc221875b0a3e 0x194c15d859f0c32)) (q (w 0x203440188151556 0x17a448088190cb2 0x187c30d8229182e 0x24e42f484990cb2) (w 0x207c2f48659181a 0xa140ef834e8793 0x1f8430e85c505ce 0x196424d8559070e))))) (q (q (q (q (w 0x1b2c2e243878636 0x1a8c28f855115be 0x145c1f485490cf6 0x77c32c8803102a) (w 0x1f843da85930572 0xe1c27f8495088a 0x1dec3cc831b0b3e 0x11fc33c8aab0ca6)) (q (w 0x17a432c89010792 0x20421c3c0db103e 0x186440c84e70dfe 0xf2640688030b22) (w 0x18fc2e1831b07fd 0x186c17382eb0792 0x29ec25383e909ba 0x171c289851508fe))) (q (q (w 0x19e43d387990ef6 0x20242f481df0cb2 0xe1e40f838701b6 0x7843df8117147d) (w 0x19644a286750376 0x137423f87e10a26 0x36c40f8387182e 0xe6c2c340db9012)) (q (w 0x253c4a186e2870f 0x1b04101439b848a 0x19ec0fa86a30ac2 0x2e241cd8289051a) (w 0x256454a439b848a 0x192c1b785270793 0x12bc2fd80490ae6 0x24fc5244049943a)))) (q (q (q (w 0x1ac440884270e66 0x2434369880b103a 0x12bc23f851507a2 0x202425c87e10236) (w 0x291c3df84a5101e 0x22721b7ca69143a 0xffe102823d0656 0x18aa221cad90a8d)) (q (w 0x10b42fe8477158a 0x177c21c8266888b 0x12565e785fb11f2 0x126e19883350021) (w 0x2bf41b18ac908e5 0x11cc2a18c0a89ff 0x150c077847c8a93 0x15222adc5dd0bc2))) (q (q (w 0x10222a4c55b0c46 0x45c619440983ae 0x12cc17889908ab7 0x6fc5c9459d822e) (w 0x144c5238a1c8b6b 0x1a961478c328c3f 0x1a5c4c181930c6d 0x2a7c4c54193985e)) (q (w 0x3960e780e48d97 0x96c12680d91375 0xf7a0e7c317062a 0x152a1efc41f023e) (w 0x102a115c2350456 0x70c51f441f94b2 0xae414680028dc7 0x260c18c894f0506)))))) (q (q (q (q (q (w 0x2eec349869712ea 0x1992001c2450372 0xc355816d02d2 0x103c1468289042a) (w 0x174a001c2450142 0x198435982a10836 0x168c12c87710ee6 0x6c12f82270b6e)) (q (w 0xa0c3db838500a6 0x24d432889970e1e 0xf0c55289e514ee 0x2baa00dc51d016a) (w 0xeec3d5405388fe 0x6f449f87310366 0x21cc4048651128a 0xa3c362405380a6))) (q (q (w 0x1fa406787bd041a 0x196450d84a3148e 0x1fdc25287ff0aa2 0x20042f48498819f) (w 0x33c3ff802302e6 0x1fdc24e84a308fe 0x20f2067c7fb094a 0x186433d84190d46)) (q (w 0x1faa10ac5e904c2 0x139c38181f50646 0x1f8c15d82150ca6 0x26043c487f50fda) (w 0x8562ac82290cb2 0x167c30c87031885 0x854320863f09ce 0x17a43fa87ed0fc6)))) (q (q (q (w 0x26043c486790f4e 0x8562ac82290cb2 0x11bc2e6851b06fd 0x8543f88a670826) (w 0x26043cc87890c36 0x8c2f484dd0cf2 0x15c450d83bd08fe 0x1ffc32c80cf0a6a)) (q (w 0x2ae210ac7fb094a 0x18c410a85ef08de 0x33c24e84a3094a 0x26a41df886a842b) (w 0x5cc2d285250b0a 0x33c24e82151002 0x33e2518a1b094a 0x291c3de828f1721))) (q (q (w 0x179c21a86fc842b 0x1fec10a800084c3 0x85606787f91436 0xa862528b67143d) (w 0x2f52130c2610045 0xc6c011864d079a 0x1f9c1228bfd0272 0x2004150815b0fd2)) (q (w 0x1fac3fc8a1b042a 0x19643fd4215819e 0x12943ff82150543 0xfe4147896e842b) (w 0x1fe43f3809b0ff6 0x8543f887eb019e 0x33e50d8a470f7a 0x2aca10ac3251555))))) (q (q (q (q (w 0x289c3de437f8bd2 0x28921ddc1e10fc2 0x2d043f843c38882 0x2645498a3e879b) (w 0x11cc48283cc8833 0x1c6c3498365135e 0x20043de8161104a 0xd340dd81e10fc2)) (q (w 0x1fac06785130242 0x2b1c096434d87d2 0x11cc3d680f109b2 0x2b4c1b283a108f6) (w 0x1ef457981610e36 0x4840dd81e10fc2 0xd341f480cf0a26 0xd36067850f0fd6))) (q (q (w 0xeea1e6c0cf0a25 0x24fc1e681bb03b2 0x1fec32c87eb0ca2 0x8a1a6c34d0ffe) (w 0x138441843bb93da 0x11141b143cd89be 0x9145c2441b95fa 0x1c411e8b848947)) (q (w 0x1fd425187f9076e 0x26021dbc7e30fda 0xedc4f7851b150a 0x200432b84a30ff2) (w 0x8c20982a512ba 0x1f40bd8b6709ae 0x1fa43fa87ed0fc6 0x2bf21dbc7eb0fce)))) (q (q (q (w 0x104c4f587ff1472 0x137e05786e717e6 0x2a02270c43709ad 0x7451c838b007a) (w 0x27ac2e987ff0a36 0x13843f284d70826 0x1fa43f582a509be 0x252a01ec8010046)) (q (w 0xa9420985d30a36 0x21426b87eb0fd2 0x26043c483b7007a 0x8c1528b85047a) (w 0x1fb43f587e70fea 0x1fa440086570fc6 0x11f41b285a0807b 0x1f9c0548b2f021a))) (q (q (w 0x134c60f85d28717 0xf40ad838b0826 0x25144c0871d0f12 0x1fac3f48023054a) (w 0xf64008657076e 0xb9459783110d81 0xd9423e810d0152 0x14943fb820d0a82)) (q (w 0x1fa400487830a36 0x194436e84350fd6 0x1f921c5ca77126a 0x200432b838b05fe) (w 0xf61db87e7007a 0x146c2be83a117a9 0xa6415280230efe 0x91453b84a30eda))))))))) (q (q (q (q (q (q (q (q (w 0xa6c151839a85ff 0x128c4cb876d054a 0x2ee21c5c65114ee 0xe843fd80a90cba) (w 0x1474458439b8fce 0xa9400e87f9048a 0x104c0ad80230a52 0x1f9c26a84d917aa)) (q (w 0x1fa41cd87f70fd6 0xbfc3fc439b876e 0x1f8c400803d0cae 0x1f9c3f487f50fda) (w 0x4e4011403d8fd6 0xe8426c8bd502b6 0xbfe53b876d0af6 0xbfa26ac65d0ff5))) (q (q (w 0x2aa45eb42ff848a 0x146c0c0801c89bf 0x260438e87890b9e 0x8c15287e7128a) (w 0x1fe458d87fb09be 0x163c2f384d505fe 0xf419c864d0c96 0x2b8453e83b70736)) (q (w 0x1fa43f987e70fd6 0x29c011403d8376 0x197441d88b6814f 0x308435f41818002) (w 0x40c08c3110fa 0x21f432e88748303 0xe6e26a87f285ff 0xede46286a50f9d)))) (q (q (q (w 0x13563ee81c711ad 0x137e462865d1179 0x18da270c9930db5 0x1f1c43d886d048a) (w 0x1e72273c0011012 0x15ee00089cf0cba 0x5c40dd895f1185 0x16860dc81b702b6)) (q (w 0x18442d1cbcf0045 0x27941068615173a 0x1a4c4ba83150636 0x19ec5d3827b0372) (w 0x82c0f3823f040e 0x91445088dd0c76 0x273a2e6c001169a 0x173600085cd0caa))) (q (q (w 0x1732329c65d11e1 0x27042d685cd85d2 0x2ebc05481170326 0x7843fc88190fae) (w 0x21ec0dd81df03b2 0x304c44888a111ba 0x101a32bc65311a2 0x18ec0118b510b5e)) (q (w 0x228446e887b054a 0x23dc32b85151122 0x194c46888f10caa 0xb942e682e08d4b) (w 0x1a5c33889830d4a 0x2a408b85a10d2a 0x2344609889110f6 0x195c34787f90ca6))))) (q (q (q (q (w 0x168632988d11826 0x1684122868f14dd 0x195e32a88928b9b 0x1a962d08245173a) (w 0x2222359c1bd1015 0x13448786d30d62 0x129448681c307a2 0x1f242058af308fe)) (q (w 0xfa430f8a2f0a26 0x45c44681e70a2a 0x9142bd85cd0fd6 0x29bc3528b4d0b42) (w 0x1f622e6c5a1048a 0x256a352c7df0caa 0x81c10582a7053a 0x21f2362c2e305c2))) (q (q (w 0x239237ec8830caa 0x2d6238dc8df0caa 0x25c47e88ef051e 0x21f432c88808e43) (w 0xff401c87028cb3 0x6240c68079088e 0x3ec0ae80e3065a 0x7d434f895b0dea)) (q (w 0x9140f385ad05d2 0x81c34a86550482 0x1a4c34689c10416 0x45c0db86970d06) (w 0xdc50e4039812e 0x1b1401182cb08fe 0x1a24338803905ae 0x25c0db89c10d2a)))) (q (q (q (w 0x1f243d28b9d022e 0x78432a87eb1016 0x273c53781df03b2 0x2d3444688850af6) (w 0x1684123824503ce 0x234201bc5cd0376 0x244c48c40398ca6 0x38e51680799286)) (q (w 0x8440df81a1154d 0x1b0c5308675009a 0x3bc07980f701d2 0x276c04b82b104fe) (w 0x1bf42ed82850d4a 0x200207dcbf10696 0x2a9c0de89f70caa 0x12e4500898d02bb))) (q (q (w 0x3ec16d8bbd094a 0x176c142834b1652 0x28ea07dc03717e2 0x7640f08a690c6e) (w 0x2f2c4da41898376 0xb241598bcf031b 0x3ee07d834b0c96 0x25c3fd81b111f5)) (q (w 0x6245118a3b051e 0x6ec0ef81d903c2 0x6c653786591796 0xaca120c0370532) (w 0x904123c4db179e 0x90412389b48483 0x23f2123c5db0483 0x28414787a5031e)))))) (q (q (q (q (q (w 0x45c1a68a00831f 0x2a9c352818f05af 0x6ec0ef81d903c2 0x6840ae432d8dfa) (w 0x3a4530804d12f2 0x2fec18280f301ee 0xcb41a782e70e6e 0x91c0548bf10dfa)) (q (w 0xa6401b80fb0482 0x2c5c5c3836281f7 0x6fc0c742418a2a 0x12e4010418f8d4a) (w 0x63a010cbbd080e 0x9bc01086a5012e 0x904553833f03fa 0x2ca4530804d024e))) (q (q (w 0xd041a28bf10dfa 0x90620385148043 0x29a453781bf1645 0x12435442479476) (w 0x90426b824714c2 0x8419c85af0152 0x3bc07980f701d2 0xd141a082670566)) (q (w 0xb1418d8299006e 0x1954474402181f6 0x2804050404991de 0x82074c097037e) (w 0x255a010c0fb0686 0x2a22123c097037e 0x17ec47c852713ba 0xcdc13382b301ee)))) (q (q (q (w 0x8416289b50bb6 0x2974617402181f6 0x3de04b8161037e 0x8a07dc5e50045) (w 0xe9c12c426f8f72 0x80c3358a9b0afa 0x966151820d0416 0x255c3d282a51821)) (q (w 0x222a159c03702c6 0x204a1a5c8930cba 0x195a1d3c81b0cba 0x76455388a5185e) (w 0x23c21fec5db0376 0xff22bdc8f70caa 0xdc14186c30cea 0x173609b83128b43))) (q (q (w 0x18de417865d169d 0x9fc60e828f1841 0x28ea329c0370506 0xdc0f0865781ee) (w 0x257c60a4689936a 0x1a364da815b02ce 0x136a34fc0970d49 0x197461846c38666)) (q (w 0x38a362c0970fa2 0x1d9c3c382e70bce 0x15f42bc83530b66 0x1e435e852f0ed6) (w 0x1e630a89430a3a 0x38e467865d11d1 0x15941b1833b0c6d 0x103c10285470656))))) (q (q (q (q (w 0x282c0ea86c50302 0x6060dd86c3006e 0xe9c5bb8161181d 0xdc09881170302) (w 0xd2c01182a50a56 0x5846078c2e8303 0x7440ed83a70d8a 0xdc0dd81810736)) (q (w 0x6061a58023054a 0x110c2b2826b0c6d 0xdc142807901c6 0xd2c011852b0d86) (w 0x56c139895c84d7 0x25d45bb8319074e 0x2cc436d86d50cea 0xc1431b839b022e))) (q (q (w 0x9ac1a782e70606 0xdc01182a50302 0x6065e7834b0d86 0x26cc1db87af0d25) (w 0x2a0c44d803702c6 0x28740838a471806 0x2f3c011847f0c9a 0x12e42528a01009a)) (q (w 0x1e94619426b8302 0x291c6018a830f92 0x28041358a1d020e 0x60401b84b9094a) (w 0x143c38c892884d7 0x2f413582738a26 0xaca0c0c1810c9a 0x291c5ef8c031506)))) (q (q (q (w 0xd8c25c84a5020e 0x192c05e860704e6 0x2a45e780230c9a 0x30ca0c0c1810072) (w 0x187a135c28f0386 0x6fc273427383c2 0x21f43e3828f030a 0xcec1f788088677)) (q (w 0x6060c082ff04e6 0xbfc40482730675 0x153219dc1810672 0x260c4b58653180a) (w 0xc4c37486ed040a 0xdc011852b054a 0x17ec60d8b3a876f 0x16f402d4443934a))) (q (q (w 0x260c05483b704fe 0x8c15283130dda 0x110c19d831b006e 0x840c083370666) (w 0x25843f543b789fa 0x6fc2ad82b302b6 0x1f243d28097048e 0xcec19c80371016)) (q (w 0xcdc19984430046 0x1f5a159c0210302 0xacc1db881901ee 0x60419c831b006e) (w 0x44404a83568567 0x173c14382e9002e 0x9f43e282e50506 0x151c31482050bce))))))) (q (q (q (q (q (q (w 0x87415280370aca 0xba403a40178606 0x1d9c2be8579050e 0x5c071851d00f2) (w 0x210c46f88a30fb2 0x87401c8615006e 0x1e400b80e2812b 0x25432e89070fa2)) (q (w 0x194a00bc039006e 0x12b457140798d8a 0x2563ae85650976 0x1e2400b839b00f2) (w 0x1bac4c1876d0ce2 0x18dc15283130dda 0x8c29582b30696 0x18c401080370886))) (q (q (w 0x60419983370636 0x10fc48c40178676 0xe6c04a80e30a3a 0x24d433a878916ee) (w 0xc4c37686ef0dd6 0x110c011852b054a 0xd2c31b83a70606 0xc6c01080370072)) (q (w 0x60419c8333066e 0x9cc00b40218676 0x6245e540178042 0x5c4da8a6f006e) (w 0x194c4a485b48043 0xe60548a691476 0xe203cc0170319 0xc3403c81e103b2)))) (q (q (q (w 0x29bc01b85350362 0x15e201cc017136a 0x1a8c101857d00ea 0x237c349867b0ed6) (w 0xa3c2da831d1086 0x76451d89ff14d2 0x304c318803703c2 0x5c4da821d14de)) (q (w 0xe44da8bcb04ba 0x195c5344039802e 0x1a2453440758482 0x8401c807903b2) (w 0x8600b8a6f136a 0xc6c19c834500e9 0x26d42d780370042 0x8600b802314de))) (q (q (w 0x5c46a83370319 0x1a8c12c40398866 0x19ec17885ad0506 0x1fec3b5898303ea) (w 0x210c46f88a311f6 0xa2c14786930d2e 0x25c12385b5063a 0x28ec53486891446)) (q (w 0x6ec0ef81e103b2 0xdc46a82550072 0x304c32c89b50c62 0x8c219801714de) (w 0x7741a640218042 0x19640dc8127009a 0x28ec0548017136a 0x1bbc33a8b770b6a))))) (q (q (q (q (w 0xa9401b8a230632 0x29a432c802114de 0xb3c1a74039802e 0x192c32689f5021e) (w 0x26d428a81210672 0xcdc19988d480eb 0x171c03a803880f3 0xe2010c0170042)) (q (w 0x5c4da802103b2 0x23f419280f6802f 0x260c61987150f4a 0xff4196869705ba) (w 0x1a940dd86fd006e 0x1a7c2d081d9154e 0x8600b85db03c2 0x1fec4e689770965))) (q (q (w 0xe647e896d1126 0x24c203ac1c30ab5 0x103c2dc828d041a 0xa6c19080a904fe) (w 0x260c18c8317054a 0x1a4c34b89750ed6 0x213c44c816116ee 0x1b5c01c81170caa)) (q (w 0x1c6c37e803702ba 0x2fc416d8aa70af6 0x2ef201cc0170bb6 0x2fc401c84b91652) (w 0xe601080170bb6 0x18d415282030af1 0x1d6c5d38bbb0632 0x25d4422866f0cf6)))) (q (q (q (w 0x1a4c3b7820d0416 0x103c42188a311fa 0xa1c3d281b702be 0x45c0e1828b051e) (w 0x1a7c34786d700ea 0x15ec01080390d4a 0x2fc437e871b0bb6 0x27c200bc037002e)) (q (w 0xd3c0118a990c4a 0x2eec18c831b054a 0x82c610867b174e 0x5c2078845040a) (w 0x210c0db869312ea 0x113c02440219146 0x1da41c385210a4a 0x8c337834f0eb6))) (q (q (w 0xb8c152829b05ce 0x8411e827705ca 0xa1c3d2884311fa 0x15c4142828b051e) (w 0x1c6c37e8615002e 0x1a5450a86710d4a 0x1ea010c69f036e 0x2c5c33f840b077a)) (q (w 0xb9c17485150d0e 0x18ec05d87a114ca 0x13f432a88a300b6 0x1a0c34989750e36) (w 0x260c140820703ce 0x8fc34f81b70d2e 0x70c01080750486 0xde35286fd022e)))))) (q (q (q (q (q (w 0xc54292831b17b1 0x19ec3088ba70046 0x18ec53282e705d2 0x15c411f80371152) (w 0x25d438d8615002e 0x8f40f3869313ca 0x124105820700ea 0x260c0108281041a)) (q (w 0x45c34f81b70d2e 0x8637e86a50386 0xde44986551131 0x8601b861f0041) (w 0xe610382ed05c5 0x1622010c0210dad 0x1694026831b0eaa 0x1294083890d06de))) (q (q (w 0x1454517851306c6 0x25619c8bca80f7 0x81405dca13083d 0x45c03a89c1047a) (w 0x21b43d28b5d0f92 0x9cc57980a900f6 0x5c01080950a2a 0x8f4509836280eb)) (q (w 0x1f8414780e9145e 0x1d43fd834d0f7a 0x9cc57980951506 0x8600b80210a2a) (w 0xc5401182bb0c21 0x64c11f8ae505c2 0x25d44f2867102c2 0x1a4c34a87eb0fee)))) (q (q (q (w 0x84432a8207041a 0x25c14780a11382 0x1fec36b804d1402 0xd343f187bd0fc2) (w 0x15c43f487ed0fea 0x7840dd8615002e 0x2dda03ac02103b2 0x14cc29685cf1686)) (q (w 0x2f44df407b854a 0xd8a074c0170143 0xd1407440bd817a 0x3a601083490f2a) (w 0x2dc428d874b0045 0x129438c83f30b0a 0x43c20d887e821f 0xdc31585630bce))) (q (q (w 0x12940f08349011a 0xba41908610821f 0x62c28c89fd109e 0xb92088c161054a) (w 0x57600b818f07fe 0x1e2c1218015026d 0x11b419283651776 0xa3c143841311fa)) (q (w 0x57414c81930bca 0x8c292872b0bfa 0x13422681610222 0x262401c810f006e) (w 0x1a544ba89e50ce2 0x2a9c08b81b70d26 0x3a438d86a50d3e 0x185400b85710a6a))))) (q (q (q (q (w 0x840ec81e10376 0x1641f1403780ea 0x113c29082a5049e 0x19bc35a875b0ed2) (w 0xb9417182b70d0e 0xa1c3388a1512d6 0x1a5c421805b0516 0x19544e0840f0d2a)) (q (w 0x45c390820d036e 0x1c6c352869f0092 0x309a01cc0170ae2 0x157c23340498f4a) (w 0x10744a087330f1a 0x2a402482a5009a 0x234004837c80b3 0x16e25287ad0786))) (q (q (w 0x250402c871f1155 0x1240ec8b3d00b6 0x2f3c01183490f2a 0x1d401b8039068a) (w 0x2a427e86150376 0x2f2024c02103c2 0x2f3c29480490446 0xe41a483450f2a)) (q (w 0x185427e8017006e 0x1d401081e10376 0xc7414f8314806f 0xd143ca80a08073) (w 0x5c01b86fd0692 0x70c38b40218042 0x845f84037822e 0xdc17889f28093)))) (q (q (q (w 0x288c51d8117130e 0x6ec0f081d90cb2 0xb3c3254037869e 0x1ffa02cc333006e) (w 0x8402c805b8542 0x1d6010805a80b3 0x28bc3258a1b1719 0xccc0108513148e)) (q (w 0x12402c89db03c2 0x236292892480b3 0x8fc03d859d0c21 0x1a4c4ba89e50632) (w 0x29a451181bd14fe 0x45c01182a507de 0x23b453787570a4a 0x1e403a8207041a))) (q (q (w 0x7945f88bf50cb2 0x15c415a8059040a 0x193202cc0170042 0x16446a80758b4e) (w 0x2fc40108079002e 0x94405d40598042 0x3c40968007042e 0x7f4083847b08e6)) (q (w 0x5cc24e850e80f3 0x1ee2a589ed0ace 0x164102822d006d 0x1dc44340378042) (w 0x1ea050c0b106ca 0x12427e80a100f2 0x2c400b802100b2 0x11b42098a5a80f3)))))))) (q (q (q (q (q (q (q (w 0x27b4492836502ca 0x1e40268af50a4a 0x6dc34a8989006e 0x7f40ff81170386) (w 0x16402480970162 0x2f2a01bc0170042 0x16c01b8a3b03c2 0xde01080490cb2)) (q (w 0x8ac54181170141 0x28ec02d84fd07de 0x8401b82950cb2 0x26a201bc0590092) (w 0x8c14c85250be2 0x8f44ba89fd062a 0x25c0db80f70d26 0x7241a2868d022e))) (q (q (w 0x196402d8a6f1476 0xdc19c8a690636 0x1e600b80490042 0x27f4377867511fd) (w 0x286c357804d0046 0x90434683610a26 0xce4534807903c2 0x16c32c80370636)) (q (w 0x12400b802114de 0x14842dd853c806f 0x19ec05186a31382 0x15c4121823f026e) (w 0x1e6152820d002e 0x28c04e8289026d 0x212c03c82831286 0xb9447d88a711c6)))) (q (q (q (w 0x28544c182e905e2 0x1a5434b89870ce2 0x8345bb81bd02c2 0x1e632c811714de) (w 0x87403c848514d1 0x84476804900b2 0x86010805b006e 0x1c7c346893f0b69)) (q (w 0x2e3c5378339181a 0x15cc026864d0bce 0xd8c23f84a70b4a 0x1454517851315e6) (w 0x1dc51d809b03be 0x5c0108bf103ba 0x2dc201bc8ed09fa 0xd8c258890d0b4a))) (q (q (w 0x1454517851315e6 0x77c5f881dd006e 0x77c34780170042 0x8d41a740218042) (w 0x5c2d386450c6e 0x18da01bc0210bb6 0x193419b833910ca 0x176c3048607006e)) (q (w 0xc14010845d0c56 0x5c2c58b1e806f 0x137a024c0210bb6 0x8c03582a50846) (w 0x249428d8049168a 0x49c1a5847f060a 0x1694256804d05fe 0x842ed8017163e))))) (q (q (q (q (w 0x12419b864c8093 0x842ed8b1f0b4a 0xde01b8049802e 0x169c1b185690c6d) (w 0x8f428d858710c2 0x25d44f283190b9e 0x30bc0118693054a 0x124c354860702c2)) (q (w 0x176c1a586c5074e 0x6ec00b802105fe 0x117401b81d103b6 0xc14024862b0bce) (w 0xb9c28d89d6806f 0x189c3178ab70bce 0xd045a440498e7e 0x18dc19b8b1a80b3))) (q (q (w 0x1cfc2d280590926 0x8c1a582a50092 0x45c2ed801715ca 0x8417f80370736) (w 0xc4070863680b3 0x1642b183630c0e 0x1cfc01182a50092 0xd2c2ed801715ca)) (q (w 0xdc1cd82ff022e 0xbf431b40318042 0x5c070862b1482 0x132024c0210bb6) (w 0x174420984730f9a 0x146c1b2885b0046 0x24d44f2853d0a7e 0x5c17286d90daa)))) (q (q (q (w 0x83401b839b022e 0x179c17f803101c6 0x153c01085db0092 0xc0c1df863680b3) (w 0x14a415280590c5e 0x12430485fb0046 0xbfc2ed834b0062 0x1d2018c021002e)) (q (w 0x176c00b8637066e 0x24fc5e240498042 0xce42e783a70f1a 0x5c492864d0a36) (w 0xd2c15281170bb6 0x137a02cc02105fe 0x146c2bf84230d62 0x1340118021002e))) (q (q (w 0x83427082e480b7 0x13402d854501c6 0x1642d28afd018e 0x188c2fd8023054a) (w 0xd2c23f85e708ae 0xdc1cd82ff022e 0x1b0c024830303fa 0x5c01880210bb6)) (q (w 0xa944b1802280b3 0x58422989a30532 0x38c1d38363041a 0x159418d83390b4a) (w 0x18a432586470732 0x1b0c024830300b2 0xbfc2ed834b022e 0x8401b839b002e)))))) (q (q (q (q (q (w 0x5e01089b50062 0x15f2010c09917a1 0x2018c249075a 0xde54e8017802e) (w 0x2322024c3f90c15 0x16600b88f514d6 0x24b42a987a70f85 0x2c1a02dc0170cf2)) (q (w 0x5c2e4406b8752 0x1de00b890a80eb 0x1dd203cc0170bed 0x251433a8be50422) (w 0x5c3cd407b802e 0x7a40f286be8143 0x27c1f140bb83ce 0xdb41b383a313c6))) (q (q (w 0x5bc1d584d0817b 0x3860b583de818f 0x30a4071cb0b07c5 0x181452d40e98152) (w 0x9ec09a40f79572 0x43e00b8139054a 0x2f32088c9a90045 0x10d401141358a4a)) (q (w 0x57e157802282bb 0x8a0b2c5ff0045 0x177c01141738c06 0x6262ee80228303) (w 0x8a0c5c5e10045 0x1494011418d8bc6 0x64e2e3860e831f 0x8a0d8c5c70a55)))) (q (q (q (w 0x171c22042178baa 0x8ae2fd80228447 0x1872120c0170c35 0x10b40114247802e) (w 0x93e21880228493 0x8a12cc43b0045 0x5c2e1427b8872 0xa1e00b85be84fb)) (q (w 0x1702145c0170c85 0x5c31f42a1802e 0xace00b850a855f 0x1902174c0170a0d) (w 0x17f401142ff802e 0xc6600b85c4862f 0x14a2196c0171385 0x5c527433b8b8e))) (q (q (w 0xd2651e8022868b 0x2b521a5c0171519 0x5c560436f802e 0xe66582802286fb) (w 0x1eb21cdcab90045 0x26e401143a38b8e 0xeae48e8022874f 0x292a1d6c0170cf1)) (q (w 0x5c2ae43b7802e 0xd1e1a380228787 0x26021efc0170ca1 0x5c55243ef802e) (w 0xfe600b894487e7 0x8a1fec01714ed 0x5c53841918322 0x103e5b8802287ff))))) (q (q (q (q (w 0x1bfa20ec9050045 0x171c518441f8b8e 0x10b62f780228847 0x8a218c7830045) (w 0x5c49944358e56 0x10ee39180228873 0x8a21fc5c70a6d 0x5c49b44418e5a)) (q (w 0x113600b85928887 0x8a227c01710d1 0x1aec0114467934a 0x1216378802288db) (w 0x24ba249cb0f0045 0x171c526449d802e 0x1862e380608967 0x24b225dc75f0045))) (q (q (w 0x2cb401144d1802e 0x2d9c01144df802e 0x6962e381a489c3 0x8a037c01700dd) (w 0x291401144e78d52 0x2b940114507802e 0x83e00b820e8a17 0x8a28cc0171709)) (q (w 0x5c59045258c9e 0x14ae00b87b68a53 0x17e229bc0170d99 0x5c2bb453f802e) (w 0x153600b873a8a8b 0xaa2104c0170411 0x5c5d942a9802e 0x157652d80228ab7)))) (q (q (q (w 0x8a2afc0170e09 0x5c3b144018802 0x15ce30080228acf 0x2f7a2bbc0171545) (w 0x171c5f3457b8b8e 0x15fe5f180228afb 0x8a2c2c0170d81 0x2f5401145879816)) (q (w 0x164e5f680228b17 0x1b222a9c0170aa5 0x2fda2cec023002e 0x155c01145a1802e) (w 0x169e00b8c2a8aaf 0x26b22d6c0170ea1 0x23e401145af802e 0x16d654380228b67))) (q (q (w 0x8a2dcc5c71575 0x5c09c45bb9626 0xf6600b83d88273 0x8a2dec9f10045) (w 0x5c05a45bf915a 0x139600b84e4816b 0x2cba2e0c01710b1 0x5c55045c3802e)) (q (w 0x11562e384548b8b 0x29ca1c0c0170701 0xd6a2e4c023002e 0x171c475435b8b8e) (w 0x12c62e384b08ba3 0x2ab22e3c0170f69 0x5c2cc45d5802e 0x176e5d480228b33))))))) (q (q (w 0x8a2eecbc10045 0x2f3401144338866 0x163600b858c8bbf 0x2baa2f0c0170cb5) (w 0x5c42045e3802e 0x17be00b88b48bcb 0x14222f8c93d0045 0x5c5be4509802e)) (q (w 0x9a613480228bef 0x8a24ac4950045 0x17cc01145f98da2 0x17ee00b8bfc8be7) (w 0x8a2fec0171849 0x5ff9832 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,85315250616272510975353303243905340398944906427613190),(2,14647012050793696149510),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(11,129),(13,11693395901397533929811390012770551132068507861026),(14,129207784521866),(16,1504264404861640721),(17,1982578),(23,118761685926023),(24,1630361895557357579),(25,7305658333200162816135),(27,56630755123222),(28,11585073224685896048666),(30,8265127751547974066200),(36,4169428079252425007121),(38,1753174),(41,4401669159974760382843333994815510),(44,9150639022727563444238),(45,37783175028475312430604314),(46,7564079388915934544008),(48,1135044010798555251),(49,111611974123661),(51,7711585796857854591121),(53,104584406303642405363646497),(55,481918149437308975),(58,3154378778),(59,3154378774),(60,62129386946608),(61,981863889442701326),(68,62871706577759590912499848),(70,1094504467595583660),(71,1450038),(72,435806883542358030672054009992),(74,139103321718941),(80,56630687957006),(83,126035128894307208792604731),(85,1179791),(86,4612194984013112664081),(89,53199119357155448965939336),(90,58830449360938),(91,120410617381010),(93,247723820377620494),(94,6774572423133787501197755578638370),(99,190221619183627),(102,62871116281940435107168392),(103,1013429227599626264),(107,129206173704365),(109,9150287690829002579996),(111,2028471242300489109506482273075206),(112,12766687287315840819219),(113,55497297290311987246705499096362401806),(114,537328847686436063783228153996),(115,846764701413171340),(116,6774572423133787505701353259548690),(123,76171477315286115515252917),(125,124258908258418),(126,14630649883),(131,139102785249468),(132,954879131560116373),(135,34758794277445106273533967),(136,1062978720179241074),(137,16617195862012337758505627821839409158),(138,98968060395688),(144,15101264029),(154,1121529913650503861),(155,2028404386284037923462673126735878),(156,517946396431958042),(157,1288079525166628878),(170,534850550051423518200377278598),(174,120410953375858),(175,99517816004722),(177,14631010331),(178,136905640812658),(185,139104664068210),(186,11585037196439035723823),(187,1825580289944514897476308764278790),(191,8043627180838777684114),(192,134155586650226),(196,134155586912370),(197,134154512908402),(198,1099002567986659442),(199,129208120270962),(200,124259109585010),(201,1117027411990839411),(204,55616380669045303061651592),(210,9335169517710417797235),(216,15705333875),(229,14020088512500852293692),(231,3501365376894895094145792193696597306704478214),(238,15100747921),(241,80273610948643),(246,98967590600871),(247,94018043199622),(248,98416425255046),(249,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(257,194621209362531),(260,517946946456313882),(263,931043344219167655751412285492),(264,1288077325875019790),(265,10847144907794660253702),(266,4612231017210392829981),(267,134705409843314),(268,11275657350),(269,15436406918),(271,282282671486287045049480241184),(273,981901281160478835),(277,139104933027954),(288,1693419988130267224),(291,1693419988130267192),(292,118211795902578),(293,9150634522432981614804),(294,10994736874783114616842),(295,120410819158130),(296,11544125578),(297,15704883371),(300,120410684416114),(301,1414190210337841178),(304,94908757481990923963826235),(305,98967926169768),(307,12685041810),(308,9187537018878160076914),(309,4169175852932267163665),(310,1288079525166833696),(311,128657559036018),(313,16711950481),(316,13355929156955450859567),(317,118211661160562),(318,1657386792527724592),(323,1657386792527921232),(325,1711436585126035516),(336,1657386792527921200),(340,20605488388512722794080815482061471776),(341,11289920813158069854226),(342,282270278373146871828672757766),(343,1711436585663037500),(344,12081062034),(345,1585320401323032608),(352,127243722429311588778786836),(355,134702188167317),(357,139104933011672),(362,14020088508102268911676),(363,123705259122711),(365,136904298438801),(372,1585320401323098192),(378,4169450606599229603872),(383,1711436585662906428),(388,136351858401432),(389,6936754982421794029713),(395,136905641074802),(396,1657386792259289136),(405,127008761258150),(406,2147663886),(413,15436898419),(418,53332488683552),(419,9335020892325443477618),(420,120410818691186),(421,3579064711052293357600),(422,123709487775768),(426,2332724718724998253256490438705158),(427,29922832695026112912244742),(428,9297861641219789971484),(429,981904029939548275),(436,37783101309060161311834200),(439,30790016974870),(441,12027736550504451858438),(446,48384350666807),(447,4612231017211802509372),(448,1657386792527667271),(449,123709756276763),(451,1135036313881780394),(452,9298276025712023183453),(453,21270183513565901759080624585122897954),(455,74961665925842512922214550),(456,128657559011467),(460,9187491979034468393074),(461,76171477279255118197964914),(462,128102769434758),(465,8043753311868605218931),(466,5050854819189338533401534304747552),(467,1139534964968824946),(469,1058473471284658290),(470,413),(471,12175328519691929477130),(475,66528238829624),(477,1058472919313989746),(479,139103993348269),(481,931039717331005828323848421448),(482,1585329197751697440),(483,213862125977699),(484,76473745668179320563540140),(486,117269494288334069109948482),(487,1121514518809747640),(492,409860005374984217),(495,432),(496,36574286156395326617550880),(503,420),(505,416),(508,428),(509,6789194545029046280331),(510,424),(511,2147696662),(512,71032878418063697519378546),(515,123709286916241),(516,123709487816849),(518,15034097808),(519,1062978720179503218),(520,309519165923766777377276010522),(524,100955858448327420332474385),(525,1121529912308105416),(526,986407080079966322),(527,1058466323318284403),(528,4612231016111619711064),(529,1139547061006049395),(530,12470404365078758055954),(531,12618090910408166268950),(532,12618090910408166268998),(534,9150643533479386071154),(535,118211795427475),(536,1017933926738575474),(537,16980025458),(538,1121530463406276722),(540,53332220182560),(541,9298217486069330952306),(543,1135041810500395123),(544,8671010165468786425970),(545,517972787932479526),(546,1121529912375304405),(550,63779392733266),(551,1657386792259026961),(552,9187528013878935609512),(554,9187460449436949430387),(556,36271648796553706417479720),(558,136904768684185),(563,1139547610090455154),(566,9298276030114096889970),(570,7933045819780329840787),(572,1393961291016005291199540440142141565838884898),(577,55497419007053436558229601451265015874),(578,8671014676764995158130),(582,563013731606028348),(585,986407080079450226),(586,1139547610090758258),(588,544999334170386520),(589,103915124400275),(590,53332488618016),(592,1094492921246458006),(593,21270183498708504413061611276277768226),(600,9335110970919087186035),(601,76171477031524700146016371),(603,128108205777049),(605,124258907996274),(606,6936791011218813034636),(608,544997684231733304),(610,183624683593798),(611,1012735900393173226457181380626),(612,1135043461982527668),(613,37782879903088132691197966),(616,32989308665882),(618,1117015862554853409),(621,139104932561077),(622,563016481593032760),(623,53801811172330366824841242),(624,120410952908914),(626,247617327665806401165731299357),(627,1139547609419415666),(632,1040450275608019079),(634,130306826453197),(639,75264598429080214484648136),(643,1032495794575179479632694444058),(644,1010265462141132823407404531744),(645,1139547610694869106),(646,435807185773817442327222927495),(652,2535548808413768866215935795871778),(655,194620672491619),(656,194621209395299),(657,62128917282904),(658,1058472919582457970),(659,15705358563),(660,2147696657),(661,26391433527334),(667,206716307021912),(668,14020088509750865256508),(669,1139544312226742453),(671,463901001410535438),(674,32989308600346),(676,75264598438096210168004755),(678,2147663889),(681,50583642456090),(683,1121525513992953970),(685,981870484633419790),(686,1099007517198532722),(687,74961886975982336117243960),(688,14942159963120948363279),(691,66527433523256),(695,136355079848117),(697,1139528917520367730),(698,123708548292761),(699,50031738748950),(701,1067473522573025395),(702,9335065930524633210995),(703,124255217016946),(706,463901001343385614),(707,1017932277471658098),(709,120410953302130),(710,36574175471421786637598734),(713,69823546729544850863652978),(715,118210990121095),(716,14020088509751536082989),(717,37782510941179011878092822),(718,563012631691485213),(720,981863887563653142),(721,139104932561010),(723,1585320401255899168),(724,1058470171004977307),(726,517964540790104090),(727,11142887389280432676878),(728,14351864157160289263626),(729,1139547610090717298),(730,136903694655602),(732,1135041810433212531),(733,1053966022560850034),(734,1058473471284396146),(735,136904768397426),(736,986372986695770134),(737,1745010702),(738,48384350666774),(739,63779392602162),(740,1032495794575179479080858001434),(742,427411269541433626037819477481425268195334),(744,9335156006915495166067),(746,508963388580306958),(747,1950089428668301334),(748,15033565265),(749,139104932438130),(750,75264303281175584350568562),(751,1121525514999603314),(752,481917599077490714),(753,544999332492271641),(754,1117015863091527730),(758,1288077325338148889),(759,50031738748942),(760,1139547609419292786),(761,8671010164368401842290),(763,1008889885857415194),(764,139102516641906),(765,481918149437284378),(766,247607957346974727824092749850),(767,1058472916428152946),(774,1558304301049856059),(779,7708187196958688130282974519984208),(780,2535600816102142132265419658395682),(783,136904298463377),(784,13651730128612604133426),(790,11585037213481465954351),(793,9298140877039728304144),(796,4169401058205423108110),(797,247607957310063223079140941863),(798,101716369547318),(804,166029477404714),(815,69823436013043914066174088),(816,14351864145614343323654),(817,309519165554813896897805541390),(818,14499438098204019736582),(819,183623408468015),(820,282267860300142206238763270162),(821,14942159955973048975366),(822,15089733908562725388294),(824,3449143),(825,3481969),(826,3514655),(827,3547451),(829,14315123789751604543522),(830,1117015867252219962),(834,98967925956662),(837,13577366650333239771216),(840,3383583),(844,1139514067401842736),(845,15089733922307694616582),(848,98967590600758),(851,8966135551550423122054),(854,1135030261869674529),(857,85765799551001),(860,3247018808625516978190),(869,12323411414226354053134),(873,139104933011692),(878,3547447),(880,247605237042488134778759692312),(881,157231840673809),(883,118211594018951),(889,6510223418),(892,80273610948709),(893,103915124400182),(896,119861129461783),(897,14942313105852063088706),(899,15052993570294320398402),(901,62128917250080),(903,13208386729564038815782),(906,1360149213027319825),(910,3514703),(914,80273610948720),(916,157233317101590),(919,123314123386405015691821122),(920,3514711),(922,544988887400505424),(923,12416606354),(927,136904701575337),(929,810742502202245148),(932,6936754982421794078865),(935,1819518574713471015),(937,1053922586415644778),(944,120410281820299),(946,14631002247),(949,3416427),(950,3481963),(954,14630174747),(956,563003285842886688),(958,986403772484026382),(960,563003285842821152),(964,3449203),(965,127008761233542),(968,8301958157414907936913),(971,65288783422205408773849233),(975,1040449725651321031),(978,79168729915439),(980,3514715),(981,1540297598853333017),(984,55617266144289887205113992),(985,12765664862997775466522),(989,9298276032309361516649),(994,11437499272096421175334),(1005,1121514518004048022),(1015,65289853400915678606860424),(1022,7674638252319962136712),(1026,1117020816129319062),(1027,13060772240176380764199),(1041,1657386792259428400),(1044,80273610948662),(1046,80273610948666),(1047,98967590600816),(1048,14315123807345938333762),(1050,981864992377716826),(1052,1008886590141939808),(1053,1035951066040360999),(1058,11585118260682304167978),(1059,100954604150800158439735310),(1060,104580717454739866206519322),(1062,539769061058762446553242501160),(1064,1135006073687965820),(1066,7969808679346279465096),(1071,1139544861982482578),(1072,129207784546474),(1073,4169279445070015340561),(1075,16980058293),(1080,9298212975316300472413),(1098,128108138733771),(1111,120410617774219),(1116,508960090381090838),(1117,85768417001505),(1123,1504264402646474766),(1136,1288059733152104473),(1145,103365435662481),(1152,563013732679901276),(1155,1008885488952279089),(1156,13429788191944845393964),(1158,119311240405195),(1160,563003285641101341),(1162,9150621011627119288416),(1163,1288115261442097174),(1164,108203104088588605979025455),(1165,123151745507355),(1167,119311441690777),(1168,1540279456911474743),(1169,126458467762203),(1170,129758144512172),(1171,544997684231667760),(1172,1013424828815311009),(1173,157240565030934),(1178,3481959),(1181,1117019716349132998),(1183,3547423),(1185,11142297321521979711530),(1187,101716369547399),(1189,1135036313881641130),(1190,1288079525166710798),(1191,11142315338119512449038),(1192,1135043461982617785),(1193,14020088512500382261301),(1194,118211527385238),(1197,2170465435547780508135207559380998),(1199,123709756276890),(1202,103914385932346),(1203,123155772473377),(1204,3514721),(1205,3481935),(1206,10469900315),(1208,11437499272096353927190),(1209,3383643),(1210,3416379),(1213,1134987379708313724),(1214,1396163716999209010),(1215,1117019716348870790),(1218,534854176828936409132123234440),(1220,3449175),(1221,1504264404458881038),(1223,157236001693728),(1226,79171347234849),(1227,3547439),(1228,83569393745953),(1229,1117015867252219958),(1230,119860459298963),(1231,3416445),(1232,1121530462063755417),(1235,1657386792527921249),(1240,333304857480085518),(1241,1288149350664634390),(1243,1116991675178483832),(1246,1062978719844090065),(1250,98967590600762),(1251,1135030266030686301),(1252,129206173802669),(1253,138554371612844),(1256,6494024117452704669832),(1257,8080646800016091431062),(1258,1035947767102824487),(1260,1135043461982617789),(1263,1288082823701569558),(1264,767614100285683728870908674075),(1266,3416435),(1267,11142315338119445266446),(1268,11437526291494759424041),(1269,13651153631026661179442),(1276,16980082805),(1277,32644945066126123295170586),(1278,11585073225236054728730),(1280,14362542103),(1281,37782510941179011878010897),(1283,2028456387322249135360833805762570),(1284,224308023312483),(1286,1504261105521393678),(1287,7416487435123968778406),(1288,981883686357368922),(1290,3449191),(1291,118211594494102),(1292,1000293334364073784938147889181),(1293,123709622509772),(1294,136904298930380),(1296,8301958174457740894356),(1300,6383294111765882896523),(1301,9150598488137598763160),(1303,15101141152),(1305,85772108308513),(1306,1053968764360220726),(1307,1094495120471548054),(1308,129207314784410),(1311,157232310435857),(1312,136905573990569),(1313,9664118799),(1315,15101173905),(1320,896308694488260742),(1321,118761684885527),(1322,235850613473294),(1323,136354072559643),(1326,1292566082363932698),(1327,123708816728209),(1329,128657559011532),(1331,129207314825421),(1334,1666466566462398514),(1338,15101198525),(1340,98967925956720),(1341,123709622419609),(1342,123155504037921),(1343,1288061931168702486),(1345,85772108693537),(1348,124806650757288),(1349,563012083009781840),(1351,127558852821063),(1352,1062978719844090060),(1355,1585333595798052896),(1357,13355929156955920621615),(1359,14698102859),(1364,1094503917571219660),(1365,563016481593065532),(1367,1117019716349132973),(1368,55616491349509745386070151),(1369,563013732679901244),(1370,1035946675981140168),(1371,127558852821160),(1374,1288077325875019802),(1375,136904298914000),(1377,199018785882147),(1381,11142815284410213326886),(1382,8043744303020015943879),(1383,127000640020519),(1384,563012083009724464),(1387,98968060395691),(1389,15101198369),(1390,1116961434917298230),(1392,123155772538913),(1395,127008761233547),(1396,1116976276444995642),(1398,136355079921832),(1399,101166680875153),(1400,14462706768234112671750),(1403,16980476061),(1404,103915124400267),(1405,1121523315238314134),(1406,136903762043084),(1407,16980541597),(1408,15436406927),(1409,14698102867),(1412,119856968712215),(1414,981888633891168346),(1416,4464503924086947323918),(1418,103367622207080622914215958),(1420,157233317150742),(1422,157233317150746),(1423,136903761952921),(1426,442383),(1427,1135036313881682090),(1429,6510223414),(1432,11437499272096421175318),(1433,14698496027),(1434,8338838141910135947288),(1435,810742502202212376),(1436,1053941280395296874),(1439,1288149350664634382),(1443,64080005226082965445083276),(1445,1288153199291097142),(1446,128646484713515),(1447,1008905284121591904),(1448,11142887342001365499918),(1449,9150566894760553275417),(1450,1040450275608436886),(1451,157236270161952),(1453,138553095847963),(1455,70427898814747242860322966),(1456,1630433370859986986),(1457,119857170497679),(1458,118211593576471),(1460,28455182449),(1461,1135026959375114298),(1462,1396163716999208998),(1463,16979828853),(1465,103365905481785),(1466,10552519474048621871126),(1468,129207314391179),(1469,91277847448039477437923375),(1471,1135043461982658740),(1472,123705595469969),(1473,1288079525166833686),(1477,972895731106341016),(1479,1504258906229702670),(1482,122408351372412926619615298),(1484,123154966773809),(1485,123617129618052973334986786),(1487,108203325476538538166509615),(1488,846763051944411281),(1489,1135035763991093344),(1490,1914089222441812010),(1491,14351864159359312551942),(1493,64986551913254707258335368),(1494,563012083009732650),(1496,64987289796530653948436616),(1498,123709756252314),(1499,1134992876326101017),(1503,1116971880478416921),(1505,8264992619920727711840),(1506,1288061930967343126),(1507,1013424279059169433),(1508,12765583798204147130397),(1513,1035907085977919535),(1517,1135036308512653446),(1518,12322934004627232448526),(1520,56825306493165181198278796),(1524,6912663591),(1525,1044962120431689863),(1527,94909310618605151255388186),(1529,118761685377159),(1532,1558296054712647739),(1533,12416606359),(1535,15),(1536,19193348118),(1537,15101198493),(1538,183631797157935),(1539,119853277724753),(1540,86446461225628507155324960),(1552,126451353772071),(1553,14905446625006609326090),(1556,183623811121199),(1558,4612231007314721300560),(1559,1288061931168702478),(1562,11142090152090762821673),(1563,71333560125763489681776779),(1564,1932092624492707862),(1565,563016481458888789),(1566,1117019716349010086),(1567,276877924064535709366595673838073737355698426647740450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2209313 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a300caa90045 0xb2c01144ff89fe 0x111622280228597 0x8a301c6a70045) (w 0x12840114605946e 0x15262a480228943 0x14a00dc0170035 0x106c0114053802e)) (q (w 0x128e00b84a28837 0x8a00bc0170715 0x234011438b8a76 0x14ee3698022811b) (w 0x8a07bc0f70045 0x2a45a84023826a 0xff428e8ba4826b 0x22f424488c88a3b))) (q (q (w 0x2244221888e8c0f 0x39c0c181a28887 0x235c5e4881e8307 0x77e0ef82d68c13) (w 0x21b2305c5510e1d 0x183e448888f1232 0x21d2308c70b10f9 0x222a30dc87d0e16)) (q (w 0xdba30ec8930e16 0x70440c4625854a 0x18d615285e08c4f 0xc2e19c830b0c79) (w 0x1f1a2d6c1670b59 0x18620e4c1c9148e 0xabc12084f905e6 0xc9456e821509ba)))) (q (q (q (w 0x202423f886f104e 0xeb43d387991102 0x15f444144f990da 0xd3428a887d09f2) (w 0x19d45a584a5094e 0x184227cc86d07f2 0x13dc10a463788fe 0x21f40e0870a842b)) (q (w 0x202423f84f910ea 0x20240e0863689ef 0x18de0ee87c689f3 0x209c43b81130fd1) (w 0x212200fc04d003e 0x13a43d9801f0962 0x10a443685ad02ce 0xfe439887a9084e))) (q (q (w 0x134404847f10e6 0x7e27c887509ee 0x21d4089c4b91401 0x28020b3c4f709f2) (w 0x59c211857b14f6 0x13dc27c8875003e 0x19d45e2886c82cf 0x15ec53d87e907f2)) (q (w 0x21d400f88090846 0x108e0b384f709f2 0x188c2e28a8f10f1 0x107c32381b1006e) (w 0x59c2118a1d0af6 0x11fc27c8875003e 0xffa00fc4f7009a 0x11a420984d702b6))))) (q (q (q (q (w 0x287425c87e90392 0xfe4398842710e6 0x202427b804d08fe 0x21d40e0891082cf) (w 0x202423f81670363 0x6c20b3c01f1106 0x44c441880908fe 0x44e27b801f02ce)) (q (w 0x107c43d837f10f9 0x59e0e584ed10e6 0x59c19383290dc1 0x21dc500811914f6) (w 0x8a43d38809104e 0x2b741d687990482 0x220426e84f7009a 0x11fc00f88830226))) (q (q (w 0x202410a886c8363 0x44c440801f1106 0x2b7402987e88393 0x6c421381131102) (w 0xfe439881c910ea 0x13423f801f1106 0x28640b3405389ee 0x14c53d83bd0e06)) (q (w 0x17142348385082e 0x8a40e488750362 0x220456e84dd0482 0x1e643d387310226) (w 0x7c44183ad07f2 0x21dc40484f7009a 0x7e23f886f104e 0xd545d3809f0371)))) (q (q (q (w 0xe141b684171062 0x1cc433a85c508d2 0x290c463405387f2 0x1c7452f887d0f8e) (w 0x1b7c2cc83c68227 0x113414f82f70dc2 0x44c232836b13d6 0x209c43b886d00a6)) (q (w 0x1e243d383f910de 0x1e64120822907de 0x11fc26e85e9075a 0x7c253804d0262) (w 0xd3a029ca7b077a 0x146c226408f811e 0x186443d8447124a 0xabc2c7887d1566))) (q (q (w 0x23c18d83350396 0x14c3f482f303b2 0xb9c3cc87a70482 0x209c2f484dd075a) (w 0x14e00f847f10de 0x19d416d86e30f8d 0x12e450087e907f2 0x7c0298881094a)) (q (w 0xb6c521832c80a7 0x28043e381c3003e 0x1fa400f84a505b6 0x6ec2e88afe8227) (w 0x21cc26b815b07fe 0x1cc43d584270826 0x11fc0268a0107f2 0x220c08988810fd2)))))) (q (q (q (q (q (w 0x300a089c01f00a6 0x14c44181130afa 0x74c0d24113803e 0x14c44181130972) (w 0x26241f74053803e 0xc140474113884e 0x220a0b3c1c50fd2 0x69618d83390396)) (q (w 0x8a4191831f0dc1 0x2b7426e8aab0482 0x220423f882710ee 0x23c0a5830a8363) (w 0x1fa40d887c71106 0xd140d281c5038e 0x14c43a801f08fe 0xeb43d387991102))) (q (q (w 0xb9c4fc83b6834b 0x6c623f8339011e 0x15642cf829f187d 0x21f430c849906fe) (w 0x21dc047831b055e 0xb9c114886f104e 0x137427984ef0482 0x6940d8888315ba)) (q (w 0x14c43a801f08fe 0xeb43d387991102 0x7e43683ef0f12 0x13403080a110f1) (w 0x1a2c207887a8143 0xf945c7845910f2 0x148c3bd871d09de 0x2c9405083ad07f2)))) (q (q (q (w 0x21f41f483d10796 0xef4043804d0ffa 0x185423f8b1f095a 0x10c10e83391106) (w 0x286182834f0df6 0xf2c26c848d10e5 0x66c08287fd06c6 0x5642b485e7032a)) (q (w 0x10c050862f1482 0x202419c86fb1106 0xc141a7831b0382 0x70c3e340a18376) (w 0x129c0678405034b 0x6c60dd85131436 0xc2c1b1813f12a9 0x1a14326834f07a2))) (q (q (w 0x6e619c8433068e 0xbec185845b0325 0x6e40b3808f0c96 0x20243f487c70672) (w 0x21d40e081c5038e 0x20220c9c1bb0362 0x18dc43a41b1837a 0x7260e081bf0373)) (q (w 0x64c2f3899b076d 0x51c04287fd0c96 0xbec185863d0d0a 0x59c047888105ce) (w 0x77443a81bb0672 0x59c0e4880882cf 0x59c0d887e882cf 0x71404a88748327))))) (q (q (q (q (w 0x6ec0b387e90326 0x29ec0a58a2082cf 0x1fa443a8513011e 0x6ec0e181c70672) (w 0x20220c9c1670f8e 0x59c3e38193037e 0x6fc0dc87e882cf 0x64e40481bd0382)) (q (w 0x21f442980a90cc5 0x56423f891f009a 0xa140b388830376 0x40c34241b190ea) (w 0x21c5e381b10373 0x64c0dd80cb01a2 0x6ec0cd834e8197 0x65c26b41b18326))) (q (q (w 0x30b42298873069e 0xe54026888106c6 0x6c40ac891f163e 0x59c44181bb10ea) (w 0x3140c983d307d2 0x29ec3f78406818b 0x64c0dd83d3018a 0x6f61988684818b)) (q (w 0x3240dc819300ce 0x64c0dd80cb018a 0x104c265887a80cf 0x162c23e842d10e6) (w 0x2254125801f0ad6 0x9c11d8157072e 0x59c44180290056 0x1bec43a83e90126)))) (q (q (q (w 0xa60dd834f0326 0x138c0b88aab09bd 0x20a403484d910e6 0x21b413388810052) (w 0xd3c050831b032a 0x59c441810501fe 0x2e0443a80670182 0x20a2014c1bb0326)) (q (w 0xae03280ed004e 0x314014819f029e 0xa603381930376 0x2f82060c79114f5) (w 0x64c0dd80d3037a 0x32e05383f2818b 0x59c44181bb003e 0x21b426b88730142))) (q (q (w 0x31405f834f0636 0x3c407680c110ea 0x56401481931052 0x19c0dd814f004e) (w 0x1f4032819e803f 0x19c0c981bb003e 0x6ec0d880d2803f 0x64a014c01f0052)) (q (w 0x7e00f80290372 0x6ec18086fb034d 0x62a014c14b0326 0x214014406781e6) (w 0xa600f81930c7a 0x7c0c980850c79 0x324015819c8143 0xbec18086850df6))))))) (q (q (q (q (q (q (w 0x7c09f81930376 0x13cc23c402b8142 0x1cd42b383b7051a 0x209c43b86631876) (w 0x266c0b3888310de 0xb9c5f98853009a 0x18f412a83051102 0x32404983e9003e)) (q (w 0x34c43e840710ea 0x41405088550d0a 0xa40dd802b02a2 0x1940d140bf8326) (w 0x1bec06480bf1052 0x215407f83010d0a 0xa4050802b02a2 0x7e0c981bb003e))) (q (q (w 0x7c02186fb0325 0xae49f83de8053 0xd3a050c0a90b85 0x6ec08181470d0a) (w 0x18f41a740bf8326 0x2fc0d380850186 0x64c0dd801f0052 0x21ec2a78484803f)) (q (w 0x1634056807910f2 0xfa4147804d1102 0x21f402984a70972 0x21d428985150aea) (w 0x21b442981c71486 0x64c0b388830376 0x1e200fc01f0f8e 0x265c1ef40298a9e)))) (q (q (q (w 0x2b60dd851280f3 0x2f205fc2990315 0x16ec439806b09d6 0x11ac43c855d10f6) (w 0x1ea450087ab006e 0x21dc1fc871d0e62 0x1fa40b38883104e 0xfa4029847f003e)) (q (w 0x2204203845308ae 0x64c204804d05b6 0x7c3f481a515b6 0x71443a40ad815a) (w 0x7e00f87e9015a 0x2b600f85ed0001 0x1fa205ec1d70a25 0x1341fc8675015a))) (q (q (w 0x21b2056cb810812 0x1ae2060c01f0bde 0x214a062c04d003e 0x304439409b8136) (w 0x30605687c70136 0x104c43c8a670c01 0x1340628b1106d6 0x162a062c05308fe)) (q (w 0x14c0628a1b0762 0x56c01581b4818b 0x14c00f815d09ae 0xd742098a628057) (w 0xac02684bf1622 0x22043f480c504de 0x2b43e380c100a6 0xae05687c70136))))) (q (q (q (q (w 0x26e0ec80530a25 0x1214429800310f5 0x21bc41388770aca 0x2d1a001c879003e) (w 0x23c17e86a10116 0x231c1b680030df6 0x175451f869712d6 0x2874257804d1402)) (q (w 0x144c25c84b5094a 0x7643e3809b003e 0x21ca001c0ad1486 0xc43e408f8bde) (w 0x129c015400390da 0x1ea001c0030242 0x134015c5290706 0x2b43e38a430006))) (q (q (w 0xaa001c01f03b2 0x2b452187c7003e 0x74c500854c8057 0x1f1c00f845f0056) (w 0x56c104402b815a 0x2b60b0820880f7 0x14fa060c2a50b8d 0x182446440c5812e)) (q (w 0x6963a282b28327 0x342047c08f10d9 0xc0400741b1815e 0x71c00941b985f6) (w 0x122426040139072 0x43e08785c2837b 0x22f20dfc6dd07bd 0xa020e4c8110382)))) (q (q (q (w 0x16c433d8207051a 0x90c08781ad835a 0x4e44cb8321063a 0x58442e83df0412) (w 0x233444f88d31116 0x72e0b381c1106e 0xaec197825d04fd 0x1d3c2e741d3861e)) (q (w 0x1bc11f81d78a3e 0x1d6437b81d30626 0x5a4106820b0cd6 0xdbc172816d0356) (w 0x1b744cb82a5021e 0xfbc3c483df0cee 0x1f1440385ce83a7 0x6b43ac82bb057e))) (q (q (w 0x4e411f82430cd6 0x4740d485e10412 0x1b743c481d30246 0xa941ef83ef132e) (w 0x202c40d80010353 0x72c4018815101a 0x3ea0b3c1670c62 0xb4c163810b01d6)) (q (w 0x15fc270410b88b6 0x2cac1a541cb8862 0xde4293840110ea 0x7c23e836506ee) (w 0x162c1d081cb02ba 0xffa0e9c49308fe 0x56c0e9810d003e 0x26c20e9c15d09ae)))))) (q (q (q (q (q (w 0x3b423e8365164a 0x56c03681d31052 0x7c2c584d70742 0x179c05f406d82ba) (w 0x202443187c6817f 0x74e00f800303ba 0x127438e84c50905 0x10e4240848707f2)) (q (w 0x130c00f886f10ee 0x8561fa806d009a 0x852114c96b07f9 0x21f210ac87d0ae2) (w 0x21b410a887503a6 0xa1a0e9c06d1402 0x1d404f83dd039e 0x20240b08325185e))) (q (q (w 0x25d443a893f0006 0xfcc38583df0ce6 0x21bc413888316d2 0x217a0e7c86d003e) (w 0x179c2ae818104b2 0xfd417a83e10b1e 0x220421684b710ea 0x7c43e81cf0a16)) (q (w 0x118c0928a010ae2 0x21e41d5854f031e 0xd94036804d06d6 0x7c308412583a6) (w 0x73e029887508fe 0xb920e9c01f0c35 0xfc0a741bf837e 0x8561c488d6807f)))) (q (q (q (w 0x92e16a899f07e5 0x312137c5910a39 0x24643eb40c5851e 0x1e9215dc7c70faa) (w 0x7440cf42bf8276 0x271c0b184cc858f 0x71c04b832c85a7 0x1f7a16ac7d5119e)) (q (w 0x1f4c3e087d7002e 0x1f3a179c7c90f96 0x225a17ac7c917f2 0x4ec44c41938326) (w 0x19d43d382af1196 0x23ba09dc3f9075a 0x230444787d51406 0x265444542f7919e))) (q (q (w 0x83417282a50617 0x19d416a8b75003e 0xb561f7867107f2 0x21cc436859b1105) (w 0x218ec01f10ea 0xca60ad83278142 0x247c1a3c083058d 0x4bc08681410652)) (q (w 0xf920a0c007025a 0x2a4194c3f90e3a 0xd561b280010697 0xb54000436b88e6) (w 0x434238854b0a22 0xdaa16ac36b03a2 0x102c1b182d50492 0x4b40a0812f068e))))) (q (q (q (q (w 0x10ac45742d5800e 0x102c28785d905aa 0x10c11c822f06c6 0x4bc0a08347008a) (w 0xa5a022c007025a 0x2be40ce808100fa 0x7440a1804507f6 0x6e2022c007025a)) (q (w 0x74402281591452 0x1160a08007025a 0x2060e880810345 0xe7c0cec3650651) (w 0x10342ec8363045f 0x2a40d185130106 0x3c47982350002 0x5040e8834f0102))) (q (q (w 0x414081813d027e 0x206003812d008a 0x1c52117c235045d 0x16bc15d8c2104ee) (w 0x2a45bc841d026a 0xf7c4cb83ef142a 0x83415f8aca826b 0x4d418e82f70a7e)) (q (w 0xfe41ef8675132e 0x8bc507823b0a9e 0xce4003810d0436 0x103400080a915f2) (w 0x4d60e885130bb2 0x2be409a83750cbd 0x4d60e88513081a 0x2de41d9825300e1)))) (q (q (q (w 0xe8452a83f8845f 0x2a4055825300e2 0xd2a11ac5d90002 0xf5c2c0893b06ca) (w 0x1cfc11a83b500e2 0x176420680ab0002 0x265c5c18aca80e3 0xfe41ef87a50cea)) (q (w 0x1c417b853f041a 0x4d41b1822f063a 0x2ac05485130bb2 0xce40e8810d0002) (w 0x5040978af9066a 0x4b4082813d027e 0x114040819b000e 0x95c188866880e3))) (q (q (w 0xa0c14082eb01ba 0x2ae05d82e305ca 0xa2429885cd1121 0xc641438a8b04ee) (w 0x814105823b0a9e 0x1641f183530156 0x19dc42385c301fa 0x1c74338877b132e)) (q (w 0xfe41f783ad07be 0xce418e831b043a 0x1640ce83a280b3 0x2acc462405987d2) (w 0x2e8c17f848d10e2 0x1c7409d87a7108e 0x26841fc85e7075a 0x1364000858900b2)))))))) (q (q (q (q (q (q (q (w 0x144c04980691396 0xa544e880c90ffa 0xcd457c819b00e2 0x414040831b0672) (w 0x434022813f027a 0x4b40e8812f0096 0x170a022c141000e 0x2a4022815b021a)) (q (w 0x4ac0fc40458002 0x204c0b085f68097 0x1660dd81d503b6 0x682034c0e307c9) (w 0x8a4333407182f2 0x20642b835306a2 0x2ae0c780090975 0xd7c0c885570859))) (q (q (w 0x17cc21640e3831e 0x2405580e3087a 0xf2c2874009800e 0x9a418b862306c6) (w 0x63c00484350ac6 0x261dd83ab0462 0x26004818f0f15 0xee4006843d0975)) (q (w 0x2184292836306ea 0xdea055c009031e 0x149412483b9000e 0x2ac1af800910c2) (w 0x63c25d40ab831e 0x14944ce80ab01c7 0x24a2055c18f10c2 0x18042878513071a)))) (q (q (q (w 0x2b32096c0090b4a 0x29d4326413588de 0x4b60c7812d137a 0xe6c55f86230909) (w 0x240c781350312 0xd74004c50f025a 0x4d60c789bd1522 0x63c09a83611521)) (q (w 0x4b41b0843a826b 0x4ee05581350b06 0xac40c781ff156d 0xd8c1e88008827b) (w 0x10ea004c13b026a 0x4d42c1812d06ba 0x6d2004c0090156 0x1dda055c09f02de))) (q (q (w 0xc6412f89091736 0x6ca096c3f5134e 0x1f4057413594ba 0x4ee0c7846c815f) (w 0x1f7a0a0ca471435 0x7140e188d90812 0x18045aa4191976e 0x188c21a419d86c6)) (q (w 0xde42f983ab085a 0x6ce0c7800709e2 0x14ec492835d155d 0x63c1d3819d0b4a) (w 0x9ec301839a83a3 0x4f2117c18f001a 0x25fa09ec2b10ade 0xd7409e846d03fe))))) (q (q (q (q (w 0x63c25d8249033a 0x11da09ec1b3045e 0x676300819d0492 0x12ec23785df0bb9) (w 0x6cc00683b50f16 0x74409e818f033a 0x8640fe8ad6845f 0x152407d85bd02be)) (q (w 0x4f411781ef04f6 0x63c0ce88610366 0x16441d2413d83a2 0x3dc0b9855c82bf) (w 0x5ce2f3818081ef 0x67605585b10799 0x10e41a2867507e2 0x2bc20e8c08107f2))) (q (q (w 0xf8c1f3866507e2 0xfe4196871d0246 0x20450341ef8102 0xeac23880fa845f) (w 0xeea118c13d031e 0xb60d9802d06f2 0x10e20d9c0750001 0x253a11ac5c507ba)) (q (w 0xc6c189407980f2 0xfe438e80688473 0x2a5c040819c80d3 0x94e040895a833b) (w 0x19aa002c0810009 0x20433642698102 0xa5e0408830850f 0x198215dc0810e0d)))) (q (q (q (w 0x20433242bf8102 0xbde04084c685ab 0x2e5217fc0810d35 0x20428c43178102) (w 0xc7604085608633 0x4da194c0810b61 0x2045d341378102 0xd46040863a868f)) (q (w 0xab20bbc08102ed 0x20415442ad8102 0xd4e040872e8553 0x14221aec08109c9) (w 0x2042fe43618102 0x5e040801686d7 0x173200dc0810035 0x2041e643758102))) (q (q (w 0xde604084a286ef 0x6a20d6c0810359 0x175c1ef40818102 0x21f40008c210353) (w 0xdfe253851286f7 0x2fe1db80bf06dd 0xd72022c00d0089 0xc3c13f435d8382)) (q (w 0xbce17987d8861f 0x6da0d2c6910349 0x5e43564385821a 0x1b9c23b897b094e) (w 0x13840c8880100ca 0xec02e439782ba 0x5e43ef858b12f6 0x129c46c86ad038e)))))) (q (q (q (q (q (w 0xe5c2708605123e 0x1760c888010376 0xa4c42889470f61 0xec04380c9052a) (w 0x236435681c70fbe 0x165c1b1837f0376 0x200425081bb12f6 0x276403343978322)) (q (w 0x21c07f81a7058e 0x236435681c70fbe 0x11dc1b184a7095a 0xe5c033c27b142e) (w 0x64440084a10376 0x12840dd8066872f 0x211a033c1911002 0x1dec09642298452))) (q (q (w 0x23bc3dd83ad0982 0x23f41148571005a 0xef446c89031106 0x11fc48f84a7095a) (w 0x24c033897b17e6 0x644400805d072e 0x226202ec84f11ca 0x70442788e50102)) (q (w 0x2002033c8d911fa 0x6ec033819106fe 0x176441805d0002 0xdbc1fc85cb1871) (w 0x19e178811b0bc6 0x232208dc2350659 0x15418a412d8aee 0xafc33d41918626)))) (q (q (q (w 0x138c29187fa8453 0x1f6211ac8010fe2 0xcf40d34397838e 0x2c7c0ac433d810a) (w 0xfd43be4307860e 0x6e00d851c8737 0x69627181a51299 0x239433a89690339)) (q (w 0x154a0cec4e3109e 0xf0424e439f82b6 0xfe438e83eb07c6 0xa5c24883448747) (w 0x7442488296868b 0xfe433a80ab0652 0xe9608b8076852f 0x1112114c2430451))) (q (q (w 0x4cc17243a7893e 0x4ce36e82a50f8a 0x6b21d3c3a7168d 0x4e44cb831f0486) (w 0x20408783df0412 0xc8c10441ad803e 0x6b600f8081035a 0xc8e14a8303069d)) (q (w 0x1fac1d5c1710359 0x1f8c3fa87fb0002 0x1fe21e3c1850fe2 0x15b4271802306d2) (w 0x11fc25488010ff6 0x16fc2da85a30a9e 0xf1c3f881ff0662 0x13f40e2803d1466))))) (q (q (q (q (w 0x1fac065880086d3 0xc8c065c31b0672 0x1fc40dd8369166e 0xf451983c714fa) (w 0xe9a191c4fd038a 0x80419a8369810a 0xf40dd83c70646 0x71451984fd14fa)) (q (w 0xc261848aee8403 0x1fc414a80cb069d 0xc8e1fa89268197 0xe842c7840f0ff1) (w 0xfd44c5827d141a 0x1c7419187f70152 0x1fc41d683f90ef6 0x1fec1a78001050a))) (q (q (w 0x1ffc0658b370662 0x80418481bb007a 0x71427e8a3314fa 0xee410b8b348197) (w 0x1f41c7827904a2 0x2d1c086858f010e 0x2e0c433864d0c96 0x42fc83090fe2)) (q (w 0x154a13cc7eb0672 0x1db413c43238826 0x6ec1fc83fd0cea 0x28cc27e8a7d007a) (w 0x9e606581c50402 0xb0e16782c30315 0xe7a167c51b173d 0xb3416181a10826)))) (q (q (q (w 0x154c0ad81a0871f 0x42620982490212 0x2e2c55a84c90315 0x8dc11685bd0212) (w 0x1ac3fc838f166e 0x11fc282871d0f52 0xc240dd823507f2 0x32c53e8a330402)) (q (w 0x1fc413c880109c6 0xd0427e81c5007a 0xeac4cc406b8196 0x1f8c3fa87fb0002) (w 0x1fc40358a33030a 0xf60e284fd007a 0x19ea035c34d0fe5 0x90c2e782bf0a66))) (q (q (w 0x32e0f382a5047e 0x4da084c2f10981 0xc542a2823f0486 0xb8a100c3df0cee) (w 0x5740bf42359076 0x222c31282c304f6 0x63c11a4249859a 0xcc4124834e846b)) (q (w 0x235c18482f1169e 0x2d3a124c06b022e 0xbf41a0862506d2 0x222c035811705ce) (w 0x2bbc5e142498492 0x6ec1248279869e 0xdd2124c01f007a 0xc413f825f061a))))))) (q (q (q (q (q (q (w 0x146c05485790e52 0xb8c41d820b0a8e 0x265c36e86770eda 0xfe41ef83fd0cea) (w 0x233444582450bca 0x4468806b022e 0xb9c11b822d0606 0x5c4694031843a)) (q (w 0x236446888cd106e 0xc41a7888b0672 0x401e801f0376 0x8d423640318492) (w 0xbc414c82a50dba 0x45c46b85e507be 0x14fc18e81f4846b 0x179c15785b70b3e))) (q (q (w 0x20dc2a7862911a6 0xaba12fc8d9119a 0x24940c0858f0bce 0x20ec12f853c8587) (w 0xb0c28d818f119e 0xeb41f787a7142a 0x1594118425f91b2 0xa8c14d825e8463)) (q (w 0x8740fe8299054a 0x6fe41d81be84bf 0x4f4118804503e1 0x97c0df8061005a) (w 0x1ac08b8001046a 0xc6c0ff801f007a 0x222c0dd834f0672 0x1860188249007a)))) (q (q (q (w 0x16f40d4c83b0351 0x8dc116888b0c4a 0x924018806105ce 0xf4035801f022e) (w 0x2018c4090002 0x5c46c40618352 0x7c646884330353 0x233441b8061005a)) (q (w 0x4469888b0c4a 0x8b61498295169e 0x20dc46884db0351 0x19ea0d4c8d3119a) (w 0x6b418c8347047e 0x8c600f8081054a 0x16d42df802d08a1 0xbb446b81a90462))) (q (q (w 0x61400a822d05e2 0x45c46988cd106e 0x222c5a78331056a 0xc414a82930812) (w 0x7c01e806b0002 0x16fc0118450802b 0x82c09940238b6a 0x6a4011823107be)) (q (w 0x7c17882ed11ae 0x234c466883700d6 0xf444582b50002 0x1e144cb8648805b) (w 0x23445d182a1048a 0x16fc01185a30a9e 0x222c198800111a6 0x233441b81f08047))))) (q (q (q (q (w 0xeea099c88b11a6 0x4cc07b813d08e2 0xb4312802300c2 0xcc444580150432) (w 0xa4c2048b4f022e 0x6140188285052a 0x401e806b003e 0x8e0a08512802b)) (q (w 0xb605481630b85 0x5457081bb0045 0x15c16a8708802b 0x13042ac820b06e6) (w 0xb8c06e83e507c6 0x170c3e087d905c2 0xbc42b381c3022e 0xf7c36e83f90e3a))) (q (q (w 0xfa45df80a908be 0x144c28a847f094a 0x1ac000801514fa 0x5600f81bb007a) (w 0x8e41080db1035 0xc60dd837f0029 0x7da016c02d0001 0x11f201ec12b008a)) (q (w 0xf2c26c835b06aa 0x247c04380d307d2 0x29c3a340618086 0x240c464889705d2) (w 0x22f206dc8d70712 0x376174888b17f2 0x5c4099c3290b85 0x222c45e869d018e)))) (q (q (q (w 0xfe43d48837039a 0x48c1008000818f 0x50604981710b86 0x95c4a983811099) (w 0x21c45688591175a 0x13bc21088c1081e 0x1dec0a088cb118a 0xeb43cc85370f4e)) (q (w 0x37406383e516d6 0xfe43a2871d0f52 0x146c20980db075a 0x1845bf81810316) (w 0xf2c26c83bd0126 0x247c06483e907a2 0x66c072847f095a 0xf40a7819502ae))) (q (q (w 0xc6c19c8bab0562 0xa5447980430602 0x2c409881ff043a 0x7c00a8031030a) (w 0x25541b140618376 0x4fc06480d1010e 0xd3c0bf8105028e 0x3fc19e80108163)) (q (w 0x2d8c05781a2818f 0x5fc058814b17e6 0xce41a782fb018e 0xbec0428850815f) (w 0x2142063c34f0346 0x172068c331066a 0x1765b180650252 0x17404280e70161)))))) (q (q (q (q (q (w 0xd3c06382fb10a2 0x5403080af01a2 0x194058405d8376 0x2140d1818301ce) (w 0xd3c17d8a11018f 0xcd406340db961a 0x138c13c82fb169e 0x54018805d01b6)) (q (w 0x2fca02ec0610376 0x69c05980c78296 0x2d3c41c80850076 0x7e406381a681b7) (w 0x30f42af40c7810a 0x2a244a381ed05ce 0xd3c17d8305018e 0x1c9206ec17b02f2))) (q (q (w 0x1be40f18001035a 0x2a244a389c50396 0x56c00a82fb030a 0x7e2072c17b02f2) (w 0x140406e80e50a1a 0xc40bc817b01b6 0xd3c17d805d00c2 0x6c206dc0150376)) (q (w 0x251c1b1847b071a 0x4140a58147027e 0x2e84043808500fa 0x541a780db0346) (w 0x12cc2e340db8376 0x104c2dc89a1054a 0x37403d84d681bb 0x2a244e281cb0682)))) (q (q (q (w 0xc6c19c8331066a 0x5400f805d01b6 0x2f6c3a9405d80c2 0x1be4152800106f2) (w 0x27140e5800b03c6 0x2be424d80d11512 0x7c19c8331066a 0x11fc529407b80c2)) (q (w 0x17a41db836f0b8e 0x1c9206dc9c5054a 0x78c00080db0102 0x2c4db81cb0df2) (w 0x7c0dc8a89138a 0xc141738061030a 0x6ec03d834f05f6 0x31c05940db802a))) (q (q (w 0x68a01dc1f90076 0x36c042803b02f6 0x6ec03d834f002a 0xec07f80708077) (w 0xee0dd801500f6 0x3400880850305 0x2d8c3a48a8880e3 0x88c05780b108da)) (q (w 0x5fc082814b08ee 0xbec0388737060a 0xc8c2c3407b869e 0x20bc0b88001035a) (w 0x20b40f986f903c6 0x1140a2883503f2 0xbec038807b0256 0x6ec00a8185069e))))) (q (q (q (q (w 0x1c601d805d00c2 0x300202dc17100b5 0x43402d85070d26 0x14e202dc9c502e2) (w 0x19dc3d389fd02e6 0x2a245fc873d12e6 0x63203dc9c502e2 0x12b45bf89b71556)) (q (w 0x16c03d841308ee 0x99c0688a89169e 0xcc419a849b161a 0xec038831b0672) (w 0xc400a801f00ba 0x4ac558403b80c2 0x2eac06180e680b7 0x7ec03e81a680bb))) (q (q (w 0xbec081805b00ba 0x18c4593875280b7 0x7c0e58081002e 0x2a2413189c5030a) (w 0x4400781e30df2 0x19cc411405d8016 0x104c2a78bf90e72 0x11b407d84ad08ba)) (q (w 0x2a2442884e3050a 0x5c40d68699022a 0x1be40f1805d1422 0x3c0058011169e) (w 0x61402d89c514f2 0x1840dd80150062 0xec0008293050a 0x1ec20980fa80b7)))) (q (q (q (w 0x28440b884e3035a 0x2d3c02e86f903c6 0x271453c8a890016 0x2be424d826701a2) (w 0x16c18d83390662 0x18401d82930002 0xee0c28031003e 0x16e3a181c1169d)) (q (w 0xa64152827b0315 0x18c4192861309a2 0x41c044405d82c2 0x11dc030c91f029a) (w 0x17446c816704f6 0xc1400f842f0252 0x540dd8293069e 0xd8a02ec1c11116))) (q (q (w 0x34c13a838d0b56 0x7e40a1807f13a2 0x1c6017847708e6 0x61c1df85fb11a1) (w 0x7243258553042e 0x184038841302ba 0x400a81670ae6 0x1cdc0e0888b02c2)) (q (w 0x1ee0dd8293069e 0x167445e815d016d 0x1ab419284d1054a 0x222c0b0805d00f6) (w 0x23cc02d801f0382 0x17600a80310076 0x12c2c789d1186d 0x141428086170286))))))))) (q (q (q (q (q (q (q (q (w 0x25441db82470942 0xb9c0dd818b0bce 0x1e9c3cc87450c62 0x2d94598407b875a) (w 0x1cdc03d407d89ba 0x17d4091822880f7 0xedc05f831913d2 0x11dc0c5847f0532)) (q (w 0x35421781290c26 0x95400f807d00f6 0xa4c1a7830505ce 0x1b7431880150376) (w 0xd64060407b87be 0x57416981c880fb 0x1ec209807d00ff 0x7c31883f90f52))) (q (q (w 0x207c40a88031026 0x4149834f060a 0x23cc02d81bb1016 0x17401d8031002a) (w 0x179c28083b680f7 0x72432581630aa6 0x1c203ec41302ba 0x11dc0948bfb0ae6)) (q (w 0x2084030816700fa 0x207c40982e700f6 0x6ec149834f060a 0xc400a88f300b6) (w 0x17c202ec05d0076 0x4041334061895a 0x1c64c281590ae6 0xec02e8167067d)))) (q (q (q (w 0x189c468407b8062 0x2261bc800080fb 0x2b640980ad1115 0x6b421780b702c5) (w 0x2684000843f0b72 0x2054011881b060a 0x540e088bb1006 0x17403d83370076)) (q (w 0xec018801f015a 0x24203dc05d0636 0x8ec580821b000e 0x169404640078ad6) (w 0x2342fd807c811b 0x184255891f000e 0x16c19f804300e2 0x204c44581610636))) (q (q (w 0x5401d807b0002 0xc41a183410376 0xe842c5409180ba 0x2e8c20889fb138e) (w 0x1ab4469881300fa 0x24541e7841a815b 0x22f429e815d0762 0x20ec5b4859d126a)) (q (w 0xe1c088851b119e 0x9c435680ad1392 0xd04048833704ca 0x234c44581610002) (w 0xc6c018803b1026 0x11ca048c07b00ba 0x15441b2881f095a 0x57428d853d0a82))))) (q (q (q (q (w 0x24d405381c90396 0x45b483f3041a 0x5400f8111102e 0x271a056c1c11036) (w 0x92c559867704c2 0x1ab4056807d07be 0xc419b826504e2 0x70440d88bb0636)) (q (w 0x56c2708162815b 0x1c046807d0bf6 0x18400084ab123e 0xa54021830100e2) (w 0x22ec056805b067e 0xec00a81bb0122 0x1ec02e831b0062 0x57405381c8800f))) (q (q (w 0x22ec011818b07e6 0x22f202dc6ad0382 0x8242e4818b02ba 0x204c445816107e6) (w 0x1ab418d801f00b6 0x70440d405b8062 0xb144d0805a80bb 0xd3c02dc33305a2)) (q (w 0x1c17d803b0376 0x1744694061802a 0x1c17d805a80bb 0x1fa02dc03b002a) (w 0xb3c40b40718826 0x1c407b818900f7 0x5c3d48a150c4e 0x8c40f83f907de)))) (q (q (q (w 0x402e801f1342 0x70440a88031176 0x1ab400a800705f6 0x3ea03ec03b0062) (w 0x189c03880f700f6 0xfbc00b87a9142a 0x7c011881f07f2 0x205440188bb00ba)) (q (w 0x58a011c6ad0382 0x6b42e3815b1606 0xb240118165054a 0x17400f807d0bce) (w 0x200c45d80010062 0x1c01d81c1102a 0x1dec1fa827c8047 0x59c1c5858f075a))) (q (q (w 0xa14003805b0046 0x184018803b00ba 0x16e0b384328047 0xdac4cb80a90501) (w 0x16c356832507be 0x2334409888b02c2 0xa14003801f0046 0x18400080310076)) (q (w 0x19ec1a38132800f 0x90c11f82070416 0xf7c4cb827f0502 0x222c3e880970047) (w 0xad400f8837119a 0xcc41a78001050a 0x1c4b381bb05f6 0x1f2201dc0150062)))))) (q (q (q (q (q (w 0x71c3e987c10046 0xec5ff82b5003e 0xcc41a782850002 0xbec018800712ce) (w 0x2a01dc1bb002a 0xfe0958947007e 0x5409480450025 0x16e018800712ce)) (q (w 0xc040a78233069d 0x2ec4528847480bb 0x3d402e80110116 0x17c3b2805b0026) (w 0x540dd81a1034e 0xec018800712ce 0x71c14788d28023 0x17641d686810172))) (q (q (w 0xf542c482f30152 0xc2a02ec07300c6 0x3d4079818b0412 0x2dfc02e819f02b6) (w 0xc040a984ad123e 0x7c006849b04a2 0x16c19c831b0002 0x4419a803f006a)) (q (w 0xec018800712ce 0x170a006c1bb002a 0x1f4410080970246 0x82405340359116) (w 0x71c3e487df0f9e 0xfcc3cc8537006a 0x20c0cf815b075a 0x11fc256891f09aa)))) (q (q (q (w 0x2be40dc821d02a6 0x400f800d0026 0xfc02d83390636 0x1c4b38011066a) (w 0x6ec00a803b0062 0x341a0814e801b 0x4419a803f00b6 0x1c4b380150376)) (q (w 0x4a006c03b0062 0x464b3817b02f2 0x44163806309b1 0x540dd8335007e) (w 0xec018800712ce 0x274c1b1405d801a 0x247c0a88041004a 0x44095803f0116))) (q (q (w 0x3402e81a1034e 0x1c4b380150376 0x4a006c03b0062 0x1f7a005c00b001e) (w 0x2d7a007c8d9038e 0x12b422e8305007a 0x11ec012839c8023 0x114025403d82ae)) (q (w 0x1174008800b007a 0xec0dd84ad060a 0x259c00a800d01fe 0x16a008c031000e) (w 0xbd201ec0150256 0x1ea40e3803f8c66 0x2020c63107f2 0x22f40b888cd006a))))) (q (q (q (q (w 0x6543b080411116 0x874119834f0636 0x104c1c98363008e 0x7c082847708f6) (w 0x4c0dd803d02ae 0x259c00a800d01fe 0x11ea01ac031000e 0x6ec0ab8035004a)) (q (w 0xb02012c03d002a 0xa6c01ac5f5063e 0x222c01183ef05d6 0xca020c837119a) (w 0xf7c4cb8281040a 0xce00082850152 0x11e1b285d90695 0x940a4803d0066))) (q (q (w 0xcd40dd834f0002 0xec00680ff0016 0x54018800712ce 0x12e1da80d68067) (w 0x71c020c0970081 0x18c400f804b05e6 0xcc0098001050a 0x6ec0058335069e)) (q (w 0x3407f80f90076 0x247c00884d512ce 0xc40038015004a 0x4e02087d08017) (w 0x8c1a882eb0069 0x79c14083ef0f92 0x8e1ef899704fe 0x14dc00980a9038e)))) (q (q (q (w 0x135414283ad0f32 0xa411d403388fe 0xa0401182050806 0xf7c3cc89970a6e) (w 0x7c0098397075a 0x9042f4813a8027 0x8e318854f100a 0x14f42f4813d17a5)) (q (w 0xc5c0fa40298482 0x15642db89530516 0x8f44a5851b0052 0x8c11d82050506) (w 0x1e643d38997142a 0xa243e987c105e6 0x71c1d683df07de 0x8740fe803d072e))) (q (q (w 0x4c3d2834f0636 0x18c407f82b10066 0x11fc0a4801f0076 0x3e400884d5004a) (w 0xc40038967001a 0x6ec00a800b0002 0x11fc26a80131732 0x2c00080330292)) (q (w 0x3e40088015004a 0x7c0188007001a 0x11ea005c0010152 0x40a5803d008e) (w 0x1c00a800d0016 0x204445400b8062 0x259c0c2801f027a 0x234c4668837007a))))))) (q (q (q (q (q (q (w 0xc4003800b0002 0x234403c888a8023 0x448380970027 0x3143e840238fa2) (w 0x7c0118011119e 0x401888d3000e 0x8e1d6877a8023 0x18140ae84f5123d)) (q (w 0xa142ec827c804b 0xa62c7814b069e 0xd9417a85031851 0xa423b847b0826) (w 0x1dec38e87a9004a 0xf432683ad07f2 0x6ec00687c90102 0x71c3e083970fa6))) (q (q (w 0x44000801f030a 0x2c00789670672 0x1e00a8031000e 0x3fc0cc80ed033d) (w 0x36013812e8017 0x23c426c88710a45 0x11fc0828195121a 0x2c0068157029e)) (q (w 0xce400380c901a6 0x2ce418082950086 0x2e0dd83350662 0x135c0c581131185) (w 0xe541b18453001f 0x134133800d019a 0xcc459c8295000e 0x36086847f066a)))) (q (q (q (w 0x3407780f1001d 0xc1c23f810d16fe 0x65c0438159029e 0xc04021800b0336) (w 0xce419883351672 0x2e003804d0376 0x43433a892b0341 0x30c000814f07f2)) (q (w 0x2ce417d8103069e 0x2c47981bb010a 0x2bbc25e8b38801b 0x3400588f30376) (w 0x340dd81a6801f 0x2fac3a940118016 0x68c1f2806506ca 0x6f41fc88e70e3a))) (q (q (w 0x24c1f488f115da 0x440a380b301a6 0xbec47a8b390526 0x6ec00782e7060a) (w 0x2c4798007009a 0x2c00680e7001a 0x7143fc400b8376 0x71c3eb400b8016)) (q (w 0x1df2005c6270016 0x2a40d288c302ba 0xfd4448800b0002 0xc1427388f711e2) (w 0x294c2a9400d895a 0x11440c400f87fe 0x4340948a7f0ea6 0x171c2098477005e))))) (q (q (q (q (w 0xfe433a8891054a 0xc144d085e7001a 0x3643d800b095a 0xbc09480450ea5) (w 0x2dbc47b401188ee 0x4420989eb0b8e 0x224415283f313ca 0x27a4126401590f6)) (q (w 0xca4134867b0d6e 0x82401c80510642 0x584091811d0272 0x9615289df185e) (w 0x224401280151031 0x21ec00588dd107e 0xf7c33b86dd127e 0x171a00ac00d11ea))) (q (q (w 0x1c441d740278826 0x5b40f78123000a 0x2a403b81d102d2 0x237441f800100ea) (w 0x11fc22f887b0016 0x14d400a891f077a 0x9440c40059122 0x19dc47b889115fe)) (q (w 0x179c2f4893f0dba 0x239c478849907be 0x2c46e883f000a 0x11fc00688f510f6) (w 0x169c14b4005802a 0x561d687450aee 0xe44008812902f9 0x230c0ae860509c2)))) (q (q (q (w 0x20fc23f8497002a 0x23d443d800b11ba 0x1c2c4488005001a 0x2002c8f10016) (w 0x46093800d80ee 0x2c43d80051166 0x5605282fe800b 0x2bf427f835f0b25)) (q (w 0x21ec00583a4804b 0x1600080050ff2 0x30d2014c16b07fd 0x118c17b402f844a) (w 0x4640964031823e 0x144684033891e 0xe63bc8800806b 0x170a01dc91b1179))) (q (q (w 0x1aac16a809f02da 0x2cc417282ef0426 0xf61ef86dd054a 0x25c2020ca3f0f91) (w 0x1c2c4744043824e 0x79c0f28282808b 0x12e0b18728808f 0x492028c4890551)) (q (w 0xc41a9405b824e 0x1da02fc71d00bb 0x2e0c4474061824e 0x5c46140639182) (w 0x20241ae887280cb 0x1c643b882710da 0x1ce24e83db099d 0xa5a038c07110e9)))))) (q (q (q (q (q (w 0x223444b886d152e 0x1e61fc89690b4e 0x854271819d1105 0x19d40da83ff00e6) (w 0x11fc20c407387f2 0x1f603c888a80f7 0x13203fc4090099 0x2060868127027a)) (q (w 0x364155831d0d9d 0x1fc48b40838572 0x7743f582d7162a 0x2162c7811080ff) (w 0x21e1f584f30565 0x10e449f871d00f5 0xd4a03dc3df07f2 0x2943a282ff010e))) (q (q (w 0xcb408d83ad07fe 0x93c2ff80e28117 0xfdc03d408d8692 0x14bc29889a680f7) (w 0xaec24883608123 0x6da049c087152e 0x138402640978246 0xffc0ad85c0814f)) (q (w 0xcb400a83fe815b 0x48c08e8286802b 0xc441724015802a 0xd1c45f867a8163) (w 0x27c0da40b382e2 0x1ea40b88072813f 0xb5c598407387f2 0x29e09380a6816f)))) (q (q (q (w 0x2e647d839b11ad 0x138c3bc847f001d 0x14cc29882ae801f 0x1d041d184fa817f) (w 0x8e01180908183 0x2262048c0a5012d 0x1c2c3c0847f0596 0x25e44488930de6)) (q (w 0x1c7c23b893f0709 0xfd431c83e508fe 0x30622580c0814b 0x7ac41f8bad109d) (w 0x21c02e40c383ce 0x220c0e98b2b0116 0x1d1443b886d104e 0x1761fc871d075a))) (q (q (w 0x21e25d85ff09ad 0x33c05b83d916a5 0x22e1f78671094e 0x144c09081df1365) (w 0x1b8c03f87c8816f 0x33c16b88971112 0x19d405b84a70116 0x144a03fc3f90e62)) (q (w 0x263c026408b83be 0x1fe1fc867500fe 0x21b4063cb4b0a25 0xfe433a807f00a6) (w 0x33c470800080ff 0xfe433a80b7094e 0x46008804c816f 0x87c00040b7816e))))) (q (q (q (q (w 0x2dc439886d10f6 0x14d403f80c98012 0x22e045800c80ff 0x22c25382d70019) (w 0x1aac03b8212819b 0x79400c822105aa 0x19c402781690086 0xdbc1f7832d07fe)) (q (w 0x19a027c127054a 0x1f240ee87eb15d2 0x225c093832d0132 0x14d4066804d009e) (w 0xfe433a80c6809f 0x13c029c05310da 0x135c0ad8074809f 0x13c04cc00102ba))) (q (q (w 0x784289404f80fe 0x13c030804c80ff 0x58403a404f8002 0x31e43680031012) (w 0x290a027c001009e 0x21b404d855b04e6 0x14d4064804f016e 0x5741cc80248137)) (q (w 0x8f404282ae804b 0x16c21a81350bce 0x5845f78325031e 0x30bc349899f12ea) (w 0x16e43688090152 0x2d34500826b0fd1 0x142c25c87c710fa 0x16c44182cb04e6)))) (q (q (q (w 0x9402680610056 0x9604d804f0002 0x4402784a50115 0xf22012c02500a6) (w 0x8ac24a85a30bb6 0x1bcc0af88928057 0x138c45c8892809f 0x222c01588991112)) (q (w 0x12b40274053804a 0x20408b80350fd6 0x222444c84e300a6 0x13e01580251116) (w 0x268457785430215 0xfc182845d02aa 0x22f45848a1100f6 0x13c423d84130c1a))) (q (q (w 0x1ea42da873f08ee 0xfe0868afb07f2 0x12b458480390fe5 0x45c01a803f08fe) (w 0xac027800d0102 0x2008c011004a 0xbfc04f402b9812 0x22fc4658093002a)) (q (w 0x1d1403988c91066 0xe61fc8675075a 0xce40ea88f3015d 0x2cfc58487cf050a) (w 0x4054826d129e 0xac002807b0072 0xfe433a81230102 0x4401283df132e)))))))) (q (q (q (q (q (w 0x1f44444005801a 0x9400680051056 0x181c08d40058022 0x222a015c577117a) (w 0x49c015867d0236 0x940088005009a 0x463ba81b2800b 0x19d45ab4005800a)) (q (w 0x3014000402b87f2 0x2c2460384ad08f6 0xfe438e802b117a 0x34093804d021a) (w 0x3ac22a4039804a 0x1cfc23b84f102aa 0x1fac23f8afb060a 0x49c08b81d1009a))) (q (q (w 0x222c444800d021a 0x9401c888d1056 0x6401e4039800a 0xb9452b81691066) (w 0xcb41ff85771632 0xfbc33883f90cea 0x18e41e14019854a 0xaec1b984910bd6)) (q (w 0xe8c17f870d0ed2 0x2a5c00080a900ea 0x232441988bf117a 0x6409381230056) (w 0x1e643a280250a6a 0x1601c8005075a 0xa415f83770689 0x169c04880ab00fa)))) (q (q (q (w 0x225c4458889152e 0xe4002888d1056 0xeb41fc87450cea 0x2342002c011004a) (w 0x11dc48f8a670112 0x233441b89eb0826 0x104c3104011854a 0x56c40984d70672)) (q (w 0x40548075185e 0x49c026801111b2 0x4644582a5021a 0xffc58c81690079) (w 0x19d43c480910022 0xa941fc83ef0bca 0x14d446b888b106e 0x13ea008c005004a))) (q (q (w 0x5c38583c50896 0x81c12e82910046 0xebc03789e7129e 0x1c4c3a086c703de) (w 0x30bc17f834702da 0x2a402380750746 0x19d44cb80198002 0xfe41ef807b0e8a)) (q (w 0x130c29a82a5075a 0x8e091811d024e 0xa61b28a9f0ccd 0xa423d847f0c39) (w 0x1c74000807502b6 0x8c086802507f2 0x140088127009a 0x11ec215879e8023))))) (q (q (q (w 0x44006402388ee 0x4404c80048023 0x460068127009a 0x11da014c4890159) (w 0xc1425689a114da 0xae44587f3054a 0x130c29a82a50031 0xf7c4cb83ad0e8a)) (q (w 0x1ec1fc86750122 0x1bcc6024019809a 0x1fac256847b0002 0x45c026802b0032) (w 0x940868127023a 0x1e241fc871d000a 0x66006801107de 0xd943f980a50ff5))) (q (q (w 0x574302847d095a 0x4340938117009a 0x1400080a9004a 0x2a419680190022) (w 0x2ccc0da40118002 0x2a4614871f127e 0x10dc41483b30002 0x8c23d847706ca)) (w 0xccb2b09e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,15100780598),(2,15503933472),(3,1761313),(4,1058472921126355058),(5,128649974784033),(6,262166),(7,7932662954980949622810),(8,15502598176),(9,8634085085592380891150),(10,15089702394911279808522),(11,309519165923802806174831992866),(12,571994494808431384183003594784),(13,20605366676720917908702815054700265506),(14,129207784521866),(15,442401),(16,1504264404861640721),(18,15503990816),(19,116006262300722),(20,8080218893171848118294),(22,14631010326),(23,1360118426701742121),(24,123624987881505272054956055),(25,74961443997391345747755033),(26,15705309290),(27,56630755123222),(29,123159932829723),(32,1288108662157738006),(33,11437499287489785290790),(34,1035883995898511392),(35,166029410197518),(36,4169428079252425007121),(37,1288149350664757270),(38,1753174),(40,2515318406800869481699318296141856),(44,1008894836948598843),(46,9298167872798297866272),(47,8701401337294158725885381560254487),(49,10552573557929771655190),(50,38884340751521551012092130160604995618),(51,4464630028179209642009),(52,247615514129584102970457473038),(53,118207701319704),(54,120410952581174),(56,123159933321270),(58,3154378778),(59,3154378774),(60,74956979894316762694680599),(63,15101264017),(65,282268767068293895154347204623),(67,8671010170416924344434),(70,1058472920723660914),(71,119850391568398),(74,139103321718941),(75,9187460396104796291104),(80,3154329622),(83,986372988440338455),(88,93693927983656080322551830),(89,539759690702924679678257225734),(90,58830449360938),(92,74961665943855805879287822),(93,247723820377620494),(94,123709554925713),(95,208915598712892),(96,8275530156739506932704017849221134),(97,138554169499683),(98,508963386433069073),(99,123698682388512),(101,503637012683250568798615480422418822086662),(111,2028471242300489109506482273075206),(112,12766687287315840819219),(116,6774572423133787505701353259548690),(125,124258908258418),(126,14630649883),(132,4464621029226359218201),(135,4243016879570935824406),(137,517963990832963606),(155,247605841542286926641138581510),(177,14631010331),(186,11585037196439035723823),(187,222846737750257574251306500102),(192,134155586650226),(199,129208120270962),(200,1414163272303001611),(201,104581233990652157318070354),(223,69521499201562003577888790),(229,124259512541298),(231,14563565622),(235,67133519155187911042231414372339908647),(238,15100747921),(239,123705863102487),(257,194621209362531),(260,517946946456313882),(263,931043344219167655751412285492),(264,1288077325875019790),(279,247614305093047990154204168202),(284,1414234190802993194),(297,264949393471234821048244518918),(300,120410684416114),(301,1414190210337841178),(308,1823976541990764550),(311,4612203994514123972650),(316,554652754681563242751472050272),(323,1841990940500246534),(342,34456525915544701768908806),(344,12081062034),(349,1837523629186318408),(363,123705259122711),(365,136904298438801),(383,1842004685469474822),(391,91276150149420264703877134),(398,1823983689890152463),(403,213014),(405,127008761258150),(406,2147663886),(413,15436898419),(427,29922832695026112912244742),(439,30790016974870),(444,309517352276634317415055220770),(445,126451353845782),(446,48384350666807),(447,123709487841433),(449,123709756276763),(451,1135036313881780394),(465,53331481591822),(470,413),(471,12175328519691929477130),(482,1585329197751697440),(495,432),(503,420),(505,416),(508,428),(511,2147696662),(516,123709487816849),(530,12470404365078758055954),(537,16980025458),(540,53332220182560),(544,8671010165468786425970),(545,8634112117636982063142),(551,1657386792259026961),(558,136904768684185),(563,1139547610090455154),(590,53332488618016),(610,183624683593798),(654,517973337956999210),(655,194620672491619),(656,194621209395299),(657,62128917282904),(659,15705358563),(661,26391433527334),(671,463901001410535438),(699,50031738748950),(706,463901001343385614),(720,981863887563653142),(724,1058470171004977307),(729,1139547610090717298),(736,986372986695770134),(737,1745010702),(739,63779392602162),(752,481917599077490714),(765,481918149437284378),(773,108203325485551235583762470),(775,108207494967626950399967279),(783,136904298463377),(790,11585037213481465954351),(794,4243233054552609906714),(819,183623408468015),(824,3449143),(826,3514655),(827,3547451),(830,1117015867252219962),(857,85765799551001),(869,12323411414226354053134),(878,3547447),(889,6510223418),(896,119861129461783),(910,3514703),(916,157233317101590),(920,3514711),(949,3416427),(954,14630174747),(964,3449203),(971,65288783422205408773849233),(978,79168729915439),(980,3514715),(994,11437499272096421175334),(1005,1121514518004048022),(1053,1035951066040360999),(1058,11585118260682304167978),(1117,85768417001505),(1123,1504264402646474766),(1145,103365435662481),(1152,563013732679901276),(1167,119311441690777),(1168,1540279456911474743),(1169,126458467762203),(1185,11142297321521979711530),(1191,11142315338119512449038),(1199,123709756276890),(1202,103914385932346),(1206,10469900315),(1214,1396163716999209010),(1221,1504264404458881038),(1227,3547439),(1228,83569393745953),(1250,98967590600762),(1258,1035947767102824487),(1264,767614100285683728870908674075),(1267,11142315338119445266446),(1280,14362542103),(1284,224308023312483),(1286,1504261105521393678),(1290,3449191),(1301,9150598488137598763160),(1303,15101141152),(1306,1053968764360220726),(1308,129207314784410),(1323,136354072559643),(1343,1288061931168702486),(1345,85772108693537),(1357,13355929156955920621615),(1359,14698102859),(1374,1288077325875019802),(1377,199018785882147),(1383,127000640020519),(1395,127008761233547),(1399,101166680875153),(1403,16980476061),(1412,119856968712215),(1422,157233317150746),(1429,6510223414),(1446,128646484713515),(1453,138553095847963),(1456,1630433370859986986),(1462,1396163716999208998),(1465,103365905481785),(1468,129207314391179),(1469,91277847448039477437923375),(1472,123705595469969),(1494,563012083009732650),(1498,123709756252314),(1518,12322934004627232448526),(1524,6912663591),(1535,15),(1539,119853277724753),(1552,126451353772071),(1553,14905446625006609326090),(1556,183623811121199),(1559,1288061931168702478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2209313 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x118c01884c50575 0x10e438e8481090e 0x6402683f9093a 0x209c43b8005021a) (w 0x9443a8b2b039e 0x17a00cc00d0022 0xfe421c80770746 0x13459580010152)) (q (w 0x21dc413801900da 0x94002801110ea 0x2d41438a08800b 0xfcc3b582451586) (w 0x66256845c8023 0x4e4a7800b0025 0x9fc4a7851f0195 0xf7c4cb83ef0f12))) (q (q (w 0x9dc11c834e8047 0xaf42e74025850a 0x944a780230a3e 0x82c10382ff0eb6) (w 0x19dc17380bb0086 0x5a43388789132e 0xfbc1ef836f0356 0x6ec29a82a50142)) (q (w 0x1c026801f024e 0xf0406f4023800a 0x148c1b3836d1242 0x15c1fc873106fa) (w 0xa9c2f385c68057 0xdb418281770c56 0x30a423f867d08c2 0x1c744c580570056)))) (q (q (q (w 0x7044cc80a107f2 0x224c054888b07ea 0x49c011888d1056 0x14003804d003e) (w 0x5ac24080688063 0x2a444586f30226 0xc4050888d1056 0x13400f81270046)) (q (w 0xc60008005000e 0x77423f80670fd5 0x7c003804d00fe 0x113c56788c68073) (w 0xf63d287c90502 0x2a444980310072 0x1c741d6877b0046 0x141ef899707f2))) (q (q (w 0x224a01cc023112e 0x1c744cb861f007a 0xeb41fc83df0ef6 0x6ec01180a90072) (w 0x102a011c031000a 0x2018c515145e 0x1d6c0eb40238046 0x5a417f823f04d2)) (q (w 0x8240ba81910626 0x19dc1f78789054a 0xe610581e507be 0xe408781ab061d) (w 0x19dc4cb81bb004a 0x49c1b782e707be 0xfbc3388043054a 0x9600f8007009a))))) (q (q (q (q (w 0x192005c00b11a1 0x3f45ad80bb117e 0x13409381ab02e2 0xb9c4be4039800e) (w 0xa24105834f026e 0x22fc19c8285051a 0x3f401c801313ce 0x6ec0d5817102da)) (q (w 0xf7c4cb83ef0ce2 0x2c00f8007009a 0x82c54f80108027 0x6ac0b6816913ce) (w 0x461ef899702b6 0x8c09385350e52 0xfe433a800b0002 0x1400f8007009a))) (q (q (w 0x49c01c87288017 0x1c02683f90cea 0x4e00981628073 0xfe433a800b0e52) (w 0x1c026801f024e 0xa0a005c001000a 0xcac10282e50622 0x6ac26c83b106c6)) (q (w 0xfbc338812702b6 0x1c02683df132e 0x63c00081270e52 0x1c02683f90cea) (w 0x2c002808d003e 0x2b9c00e403d8046 0x262c61483a106ca 0x5c407e803b180e)))) (q (q (q (w 0x1c7439480010356 0x7c09383f90cea 0x40028007009a 0xf4011800b031e) (w 0xfe438e86ca8017 0x170c0ad800b1116 0x1c026801f024e 0x2c44980a9000a)) (q (w 0x1204015403b8002 0x1c740b5898b01d2 0x1bcc09383f90b86 0x224c01d88890152) (w 0x2234003804d003e 0x14005888b1056 0xe0c193400b8002 0x1c02681270376))) (q (q (w 0xae002801f0016 0xac01c80950095 0x6ec00083f90cea 0x1c026801f024e) (w 0x16a2015c00b000a 0x14544af80310796 0xc6004818f03ba 0x2de404384d30039)) (q (w 0x26004818f12be 0x187c03f8a2b0881 0xac01880091506 0x8c00280070376) (w 0x6ec4af401d8016 0x1054490402b82b6 0x199c28b822f08fe 0xea40b783e907da)))))) (q (q (q (q (q (w 0xac44480e1141a 0x6ec00080a90e52 0x2244415888d024e 0x1cc438e8675003a) (w 0x13400583f90f52 0x224c002801f000e 0x1acc3f5402b803a 0x6ec01580310012)) (q (w 0x740058023000a 0x2d345d68882800b 0x2651a887b10fa 0x83446d837911dd) (w 0xa9431a89e103ca 0xfbc33882450012 0x2022004c3df132e 0x1474617858f15ee))) (q (q (w 0x2e12288790152 0x1141e280a90181 0x20ec610820d002a 0x27840b0816d03ca) (w 0x91400582a50c6a 0xfe433a83ad0e8a 0xf7c4cb83ef0ce2 0x1401a80090c62)) (q (w 0x834021400b8986 0x1c026801f004a 0xcbc13486f6802b 0x28c04e80d9053e) (w 0x15dc31685fb04b6 0x1dd4047851d030a 0x21e4413807110e6 0x541ef8677048a)))) (q (q (q (w 0x7600283ef0ce2 0x18d431689d513c1 0x54005801d054a 0x265c33b80090c62) (w 0x141f783df0ce2 0x132004c035048a 0x21d400481cb00ba 0x2e00285270002)) (q (w 0x16cc23382590561 0x18c421980511102 0x21dc43a887d0016 0x240e5804d10f2) (w 0x2e00285270002 0x5646d801711dd 0xc3409b80bf11c9 0x834146828905ca))) (q (q (w 0x5b4061801516f6 0x1b9424582f8803b 0x1704014802f108a 0x234c1bd88fd063a) (w 0xd4122801d1086 0xfbc33883ad0f4e 0x49c1ef8677132e 0x28c55e816902b6)) (q (w 0x41fc86750422 0x2bdc5b084d8803b 0xa3414481368047 0x834172896d004b) (w 0x8c40b881516f6 0x56c0b680a3003a 0x49c55e821114fe 0x13401a82450016))))) (q (q (q (q (w 0x19d400080090396 0x265c1f7867107f2 0x149c1f9876b07be 0x54474400b800a) (w 0x9142c280bb003b 0xa145b982e28047 0x74014cb7b041a 0x17842fd81e90636)) (q (w 0xfbc33880230356 0x7c0dd83df132e 0x6ac2c28010803b 0x7c0938729048a) (w 0x1341fc86750016 0xd400285270396 0x17ea005c0010012 0x23c2bb85e10106))) (q (q (w 0xd43ba8873104e 0x4600580010012 0x2d6c41988bf002d 0x14f200bc17101fa) (w 0x54012852f0a5a 0x14ac0f483ef142a 0x3c4624015848a 0x27400a88d311fa)) (q (w 0x6d4026812305ba 0x5c55e83ff0bc2 0x92007c3f90cea 0x161445f89e10146) (w 0x5b407e8b7b041a 0x19c4122892302e2 0x561ef899707de 0x83c2978227026d)))) (q (q (q (w 0x97419781850326 0x14ac37b87930826 0x27418e846701f6 0xa6414d82dd05b2) (w 0x6d408e812303d2 0x541ff85e10bf6 0x19d43d4800f0c62 0x441d683f90f32)) (q (w 0xd412280050a4e 0x3e00580010012 0x70454d8595065d 0x1bdc46788e90406) (w 0x18c418e80290eb2 0xc6c33889970ed6 0x170c0f4829b0546 0xfbc1ef83f3003a))) (q (q (w 0x4c09385e10bf6 0x6ec003804d003e 0x4004800b001e 0x1092004c035000a) (w 0x2e2e985cf0892 0x262c1b287db0ff5 0xbfc38983af0cce 0x48c08b80470746)) (q (w 0xfe438e810d035e 0x3e0b683df132e 0xbac15e80270171 0x1f1411f822506ae) (w 0x147c10685850a7e 0x3c3ad87270016 0x5a40d7804705fe 0x265c3c4857102da))))))) (q (q (q (q (q (q (w 0x13409184c307be 0xa940048077024e 0x1d400083ef0ce2 0xce41c3400b8002) (w 0x76c29f8285069e 0x6bc584823d05ce 0xb944f087c50f9e 0x3f40b189d5018a)) (q (w 0x19c400081711246 0xcec1ef899707de 0x1d4007c2a5000a 0x2e00080090016) (w 0x4618880251285 0x4e0ad80a700ed 0x153c00c401580ea 0x1484175853d14ae))) (q (q (w 0xa343ad82df0166 0x14fc17f8311047e 0x48c3808b090b0a 0xfbc50a8671035e) (w 0x20cc00289d51246 0x28c008401782e2 0x22fc00b832d05ca 0x5b449180fd13aa)) (q (w 0x265c1f7867102e2 0x1d4008c00507be 0x242b8800b002a 0x1e5c13c400b8002) (w 0x14fc51c8285123e 0x58400781af1026 0x1f4402c800902b6 0xb9c46788d3018a)))) (q (q (q (w 0x45c035810d0f8a 0x10c02682a5037e 0xfbc33880011076 0x40058075000a) (w 0x15c400980108017 0x4004800b00ea 0x1dd405486ca8013 0x1c7403a800102b6)) (q (w 0x21d443e800107f2 0x1b2c47440098012 0x56c00283f90e3a 0x2c42c2400b8356) (w 0x6ac005800f841a 0x400f804d024e 0x2400383ef0ce2 0x4609380a08017))) (q (q (w 0x1c02680010016 0x3a005c009003e 0x1c02681270356 0x19c400080a10027) (w 0x1400588cf07de 0x7c003804d024e 0x3c000400b8012 0x13409381ab1246)) (q (w 0xfbc338800b003e 0x2e0028009000e 0x13400580110001 0x26004801f000e) (w 0x2224415809700f1 0x9bc00d400b8396 0xa9c14e82528023 0x19c419682e50146))))) (q (q (q (q (w 0x643f5401587de 0x540938117009a 0x153c2aa88970022 0x223430784430c16) (w 0xfbc50a88911056 0x14447886d041a 0x49c005804c802b 0x21b400285271116)) (q (w 0x244498001002a 0x27415b82ac8017 0xcb417282e30146 0x83400a800b07fe) (w 0x19c4436888f0002 0x24449800507de 0x10cc47989c48017 0x240200ac89912ca))) (q (q (w 0x104c2f389210a02 0x2bbc00a80fb0302 0x2db417282e70532 0xfe439888910a4e) (w 0x224c00283ef0ce2 0x21b4003804d024e 0x71c3e489991176 0x2fa4004888b0016)) (q (w 0x24002886d111e 0x441b88252802b 0x110c2aa82a7053a 0x2234106860f05ca) (w 0x2244436888f1056 0x41f78a150ce2 0x1c0268127002a 0x2443688930016)))) (q (q (q (w 0x9a4611400b800a 0x161429f805504ae 0x2c7408e8123035e 0x2c2b8888f1056) (w 0x21b400283f90cea 0x2e00680010012 0x1c0268bff17b9 0x224c1fc871d0016)) (q (w 0x244458005111e 0x1fc401981088013 0x15dc07e892314ae 0xdfc026400b87fe) (w 0x49c16b81df001b 0x1fc3e440118012 0x224c01b802108fe 0x1340938009111e))) (q (q (w 0x1c1fc871d003e 0x2ed440b4015800a 0x170c0ad81610026 0x13409380090152) (w 0xf7c36e8015003e 0x18a009c005000e 0x49c05e847f006e 0x1f2200ac3f90cea)) (q (w 0x1da00bc88f0092 0x2406380010022 0x400980118002 0x1fac08488968027) (w 0x11fc005888f1126 0xb6c05e804d1402 0xc00984091702 0x32005c0050012)))))) (q (q (w 0x76400182d7024e 0x1684020400d8012 0x19d4009800b001a 0x54000400b87f2) (w 0x1c02680050026 0x3600480030016 0x1444980170001 0x248a00ac007009a)) (q (w 0x419380a9001e 0x3400a83df0dba 0x2c003804d024e 0x1400980090006) (w 0x134093802c8003 0x7c00380130002 0x22 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h15 h39 h55 h59 h61 h95 h96 h97 h110 h114 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2209313 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3939,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z910 82),Z2030,Z2997⟩,⟨⟨Z281,(R Z4048 u91 91),Z281,Z281⟩,(R (R Z1154 u31 31) u55 55),Z2224,Z3392⟩,⟨⟨Z489,Z4166,Z489,Z489⟩,(R u96 Z1437 96),Z2448,Z3635⟩,⟨(R (R Z668 u79 79) u93 93),(R u34 Z1800 34),Z2733,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),Z2080,(R Z3096 u59 59)⟩,⟨⟨(R u39 Z316 39),Z4093,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1245,Z2253,Z3489⟩,⟨Z528,Z1508,Z2512,Z3697⟩,⟨(R Z720 u110 110),Z1852,Z2778,Z3864⟩⟩,⟨⟨⟨Z176,Z4008,Z176,Z176⟩,Z1027,(R Z2115 u97 97),(R Z3200 u61 61)⟩,⟨⟨Z389,Z4127,Z389,Z389⟩,Z1311,Z2275,Z3540⟩,⟨Z595,(R u96 (R u95 Z1633 95) 96),(R (R Z2620 u55 55) u59 59),Z3749⟩,⟨(R u15 Z781 15),(R u34 Z1910 34),(R Z2881 u55 55),Z3898⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4028 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2172,Z3317⟩,⟨⟨(R u1 Z426 1),Z4147,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1364 u31 31) u59 59),Z2331,Z3582⟩,⟨(R u15 Z621 15),(R u98 Z1739 98),Z2673,Z3789⟩,⟨(R u96 Z823 96),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3944 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,(R (R Z2058 u103 103) u120 120),Z3004⟩,⟨⟨Z289,(R Z4055 u93 93),Z289,Z289⟩,Z1186,Z2229,Z3434⟩,⟨(R Z509 u66 66),(R Z1444 u91 91),(R Z2458 u47 47),Z3644⟩,⟨Z692,(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4101,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1254,Z2257,Z3496⟩,⟨Z542,Z1520,(R (R Z2538 u97 97) u114 114),Z3716⟩,⟨(R u15 Z725 15),(R u39 Z1866 39),Z2789,Z3874⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4012,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,(R u82 Z1323 82),Z2294,Z3547⟩,⟨Z606,(R u96 (R u95 Z1638 95) 96),(R Z2644 u123 123),Z3760⟩,⟨Z788,(R u34 Z1922 34),Z2920,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4032 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),Z3324⟩,⟨⟨(R u65 Z440 65),(R Z4154 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1397,Z2336,Z3591⟩,⟨(R u15 Z630 15),(R u39 Z1752 39),Z2693,Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z2966,(R Z3923 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,(R Z2063 u120 120),(R Z3016 u114 114)⟩,⟨⟨(R Z298 u66 66),(R Z4060 u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1208 u32 32),Z2235,Z3460⟩,⟨Z515,Z1464,(R (R Z2483 u110 110) u111 111),Z3665⟩,⟨Z700,(R u98 Z1828 98),Z2755,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1000 82),Z2096,Z3177⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R (R Z1282 u91 91) u93 93),Z2262,Z3506⟩,⟨Z565,(R u96 Z1538 96),(R u34 (R u18 Z2560 18) 34),Z3722⟩,⟨(R (R u15 Z745 15) u31 31),Z1886,(R (R Z2805 u114 114) u120 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4016,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1070 u87 87) u93 93),(R u34 Z2134 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3566⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),Z2652,Z3764⟩,⟨(R u96 Z815 96),(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3909⟩⟩,⟨⟨⟨Z244,(R Z4039 u91 91),Z244,Z244⟩,(R u82 Z1120 82),Z2211,Z3333⟩,⟨⟨(R u65 Z447 65),(R Z4158 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1404,Z2342,Z3596⟩,⟨(R u15 Z634 15),Z1766,Z2700,Z3810⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2016 39),Z2972,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3956,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z964 u87 87) u91 91),Z2070,Z3087⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4064 u93 93),(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1235,Z2242,Z3465⟩,⟨(R u15 Z519 15),(R (R Z1473 u31 31) u61 61),(R (R Z2487 u110 110) u128 128),Z3683⟩,⟨Z711,(R u98 Z1839 98),Z2762,Z3858⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,(R u82 Z1012 82),Z2106,Z3194⟩,⟨⟨Z376,Z4122,Z376,Z376⟩,(R u18 Z1293 18),Z2268,Z3525⟩,⟨Z590,(R u96 Z1542 96),Z2598,Z3738⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1900 u97 97) u103 103),Z2874,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4023 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),(R u98 Z2158 98),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1344,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3577⟩,⟨Z617,(R u34 Z1720 34),Z2664,Z3773⟩,⟨(R u96 Z819 96),(R u39 Z1959 39),Z2948,(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z262,(R Z4044 u91 91),Z262,Z262⟩,Z1132,(R Z2220 u123 123),Z3341⟩,⟨⟨Z459,(R Z4162 u120 120),Z459,Z459⟩,(R Z1420 u32 32),Z2348,Z3613⟩,⟨Z651,Z1792,(R (R Z2722 u55 55) u61 61),Z3823⟩,⟨(R u82 Z902 82),(R u39 Z2021 39),Z2991,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z2031,Z2998⟩,⟨⟨Z282,(R Z4049 u91 91),Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),Z2226,Z3395⟩,⟨⟨Z497,Z4167,Z497,Z497⟩,(R u96 Z1438 96),Z2450,Z3637⟩,⟨(R (R Z670 u79 79) u93 93),(R u34 Z1801 34),Z2736,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3981 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),Z2083,Z3111⟩,⟨⟨(R u15 Z317 15),(R Z4095 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1247,Z2254,Z3491⟩,⟨(R u15 Z529 15),Z1509,Z2513,Z3703⟩,⟨(R Z721 u110 110),(R u39 Z1854 39),Z2779,Z3866⟩⟩,⟨⟨⟨Z184,(R Z4009 u120 120),Z184,Z184⟩,Z1037,Z2117,(R Z3201 u61 61)⟩,⟨⟨Z391,Z4128,Z391,Z391⟩,(R u82 Z1316 82),Z2276,Z3542⟩,⟨Z599,(R u96 (R u95 Z1634 95) 96),Z2623,Z3756⟩,⟨(R u15 Z782 15),(R u34 Z1911 34),(R Z2883 u55 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4029 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z2179,Z3318⟩,⟨⟨Z429,Z4149,Z429,Z429⟩,(R (R Z1366 u31 31) u59 59),Z2332,Z3585⟩,⟨(R u15 Z622 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3791⟩,⟨Z830,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2963 u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3945 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z934,(R (R Z2060 u103 103) u120 120),Z3007⟩,⟨⟨Z293,(R Z4056 u93 93),Z293,Z293⟩,Z1188,Z2230,Z3445⟩,⟨(R Z510 u66 66),Z1452,(R Z2459 u47 47),Z3649⟩,⟨Z693,(R u34 Z1813 34),(R Z2751 u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3985 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z997 82),Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4114,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,Z1259,Z2258,Z3500⟩,⟨Z547,(R Z1521 u32 32),(R (R Z2539 u97 97) u114 114),Z3718⟩,⟨(R u15 Z726 15),(R u39 Z1867 39),Z2799,Z3875⟩⟩,⟨⟨⟨Z194,Z4013,Z194,Z194⟩,Z1044,(R u34 Z2128 34),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3553⟩,⟨Z607,(R u96 (R u95 Z1640 95) 96),(R (R Z2645 u119 119) u123 123),Z3761⟩,⟨Z790,(R u98 Z1932 98),Z2922,Z3904⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4033 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1398,Z2337,Z3593⟩,⟨(R u15 Z631 15),(R u39 Z1763 39),(R (R Z2694 u114 114) u120 120),Z3803⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2013 39),Z2968,(R Z3924 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3952,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z940,Z2064,(R Z3017 u114 114)⟩,⟨⟨Z300,(R (R Z4061 u93 93) u120 120),Z300,Z300⟩,(R u96 Z1222 96),Z2236,Z3462⟩,⟨Z516,(R (R Z1469 u31 31) u61 61),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3670⟩,⟨Z702,(R u98 Z1829 98),Z2756,Z3848⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,(R u82 Z1008 82),Z2100,Z3190⟩,⟨⟨Z361,Z4119,Z361,Z361⟩,(R (R Z1283 u91 91) u93 93),Z2265,Z3519⟩,⟨Z571,(R u96 Z1539 96),(R u34 (R u18 Z2561 18) 34),Z3724⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1887,Z2870,Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4017 u87 87) u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1071 u87 87) u93 93),(R u98 Z2145 98),(R u63 Z3265 63)⟩,⟨⟨Z405,(R Z4137 u120 120),Z405,Z405⟩,(R u82 Z1334 82),Z2320,Z3572⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),Z2653,Z3765⟩,⟨Z816,(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3910⟩⟩,⟨⟨⟨Z247,(R Z4040 u91 91),Z247,Z247⟩,(R u82 Z1121 82),(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1410,Z2343,Z3601⟩,⟨Z637,Z1770,Z2707,Z3813⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2017 39),Z2977,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3957 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z969 u87 87) u91 91),Z2074,(R Z3092 u59 59)⟩,⟨⟨(R u39 Z310 39),Z4081,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1236,Z2243,Z3467⟩,⟨Z522,Z1500,Z2488,Z3684⟩,⟨Z714,(R u98 Z1840 98),Z2763,Z3860⟩⟩,⟨⟨⟨Z172,Z4003,Z172,Z172⟩,Z1021,Z2109,Z3195⟩,⟨⟨Z377,Z4123,Z377,Z377⟩,(R u18 Z1299 18),Z2269,Z3536⟩,⟨Z592,Z1545,(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨Z777,(R (R Z1901 u97 97) u103 103),Z2877,Z3891⟩⟩,⟨⟨⟨Z218,(R Z4024 u87 87),Z218,Z218⟩,(R u18 Z1083 18),(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1349,(R (R Z2327 u110 110) u125 125),Z3578⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2665,Z3774⟩,⟨(R u96 Z820 96),(R u39 Z1962 39),Z2958,Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4045 u91 91),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1141,(R (R Z2221 u111 111) u123 123),Z3363⟩,⟨⟨Z460,(R Z4163 u120 120),Z460,Z460⟩,(R u96 Z1432 96),Z2354,Z3620⟩,⟨Z653,(R (R Z1794 u97 97) u103 103),(R (R Z2724 u55 55) u61 61),Z3826⟩,⟨(R u82 Z903 82),Z2025,Z2992,(R Z3936 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3942,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,Z2052,Z3001⟩,⟨⟨Z287,(R Z4051 u93 93),Z287,Z287⟩,Z1182,Z2227,Z3397⟩,⟨Z498,(R u96 Z1439 96),Z2453,Z3639⟩,⟨Z671,(R u34 Z1802 34),(R (R Z2747 u119 119) u125 125),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),Z2086,Z3112⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4097,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1248,Z2255,Z3493⟩,⟨(R u15 Z530 15),Z1510,Z2525,Z3704⟩,⟨(R Z722 u110 110),(R u39 Z1855 39),Z2787,Z3868⟩⟩,⟨⟨⟨Z187,(R Z4010 u120 120),Z187,Z187⟩,Z1038,(R u34 Z2119 34),Z3221⟩,⟨⟨Z395,(R Z4129 u120 120),Z395,Z395⟩,(R u82 Z1319 82),Z2281,Z3543⟩,⟨Z601,(R u96 (R u95 Z1635 95) 96),(R (R Z2641 u119 119) u123 123),Z3758⟩,⟨(R u15 Z784 15),(R u34 Z1916 34),(R Z2884 u55 55),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4030 u87 87) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z2185,Z3319⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3586⟩,⟨Z624,Z1746,Z2682,Z3793⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3947,(R u65 Z28 65),(R u65 Z28 65)⟩,Z935,(R (R Z2061 u103 103) u120 120),(R Z3012 u114 114)⟩,⟨⟨(R Z294 u66 66),(R Z4057 u93 93),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1189,Z2231,Z3452⟩,⟨Z512,Z1453,(R Z2460 u47 47),Z3651⟩,⟨Z694,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3986 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z2093,(R Z3121 u123 123)⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4115,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1260,Z2259,Z3501⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1522 u32 32),(R u34 (R u18 Z2551 18) 34),Z3719⟩,⟨(R u15 Z729 15),(R u39 Z1868 39),(R (R Z2800 u114 114) u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4014,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1046,(R u34 Z2131 34),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u82 Z1328 82),(R (R Z2299 u47 47) u61 61),Z3559⟩,⟨Z611,(R u96 Z1644 96),(R (R Z2646 u119 119) u123 123),Z3762⟩,⟨(R Z803 u32 32),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4034 u91 91) u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1402,Z2339,Z3594⟩,⟨(R u15 Z632 15),(R u39 Z1764 39),(R (R Z2696 u114 114) u120 120),Z3806⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2014 39),Z2969,Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,Z941,Z2065,Z3071⟩,⟨⟨Z303,(R Z4062 u93 93),Z303,Z303⟩,(R u96 Z1225 96),Z2239,Z3463⟩,⟨(R u15 Z517 15),(R (R Z1470 u31 31) u61 61),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3680⟩,⟨Z703,(R u98 Z1836 98),Z2757,Z3849⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u82 Z1009 82),Z2102,Z3192⟩,⟨⟨Z366,(R Z4120 u120 120),Z366,Z366⟩,Z1288,Z2266,Z3521⟩,⟨Z587,(R u96 Z1540 96),Z2594,Z3733⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1888,Z2871,Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4018 u87 87) u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,(R u98 Z2151 98),(R u63 Z3266 63)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1337,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3574⟩,⟨Z615,(R u34 (R u1 Z1668 1) 34),Z2654,Z3769⟩,⟨(R u96 Z817 96),(R u98 Z1950 98),Z2946,Z3912⟩⟩,⟨⟨⟨Z249,(R Z4041 u91 91),Z249,Z249⟩,Z1126,(R Z2218 u111 111),Z3337⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1414,Z2344,Z3602⟩,⟨Z638,Z1780,Z2719,Z3816⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2019 39),Z2978,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,Z2076,(R Z3093 u59 59)⟩,⟨⟨(R u15 Z314 15),Z4083,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1239,Z2250,Z3469⟩,⟨(R u15 Z524 15),Z1506,Z2499,Z3686⟩,⟨Z718,(R u98 Z1841 98),Z2767,Z3861⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,Z1023,(R Z2112 u97 97),(R Z3198 u61 61)⟩,⟨⟨Z378,Z4124,Z378,Z378⟩,(R u18 Z1303 18),Z2270,Z3538⟩,⟨Z593,Z1546,(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R u15 Z778 15),Z1905,Z2879,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4025 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),(R Z2166 u110 110),(R u63 Z3272 63)⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1355,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u15 Z619 15),(R u98 Z1735 98),Z2670,Z3784⟩,⟨Z821,(R u39 Z1965 39),(R (R Z2959 u123 123) u125 125),Z3916⟩⟩,⟨⟨⟨Z275,(R (R Z4046 u91 91) u120 120),Z275,Z275⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3366⟩,⟨⟨Z472,(R Z4164 u120 120),Z472,Z472⟩,(R u96 Z1433 96),Z2435,Z3632⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z1795 u97 97) u103 103),(R (R Z2726 u55 55) u61 61),Z3827⟩,⟨(R u82 Z906 82),Z2027,Z2994,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3943 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,Z2055,Z3003⟩,⟨⟨Z288,(R Z4054 u93 93),Z288,Z288⟩,Z1185,Z2228,Z3405⟩,⟨Z504,Z1440,(R Z2456 u47 47),Z3641⟩,⟨Z687,(R u34 Z1810 34),(R (R Z2748 u119 119) u125 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3983 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u39 Z319 39),Z4099,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1251,Z2256,Z3495⟩,⟨(R u15 Z531 15),Z1519,(R (R Z2537 u97 97) u114 114),Z3706⟩,⟨(R Z723 u110 110),Z1862,Z2788,Z3873⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4011,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1039,(R u34 Z2122 34),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z399,Z4130,Z399,Z399⟩,(R u82 Z1322 82),Z2285,Z3545⟩,⟨Z605,(R u96 (R u95 Z1637 95) 96),(R (R Z2642 u119 119) u123 123),Z3759⟩,⟨(R u15 Z786 15),(R u34 Z1918 34),Z2912,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4031 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1108 82),(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1394,Z2335,Z3589⟩,⟨Z628,(R u39 Z1751 39),Z2683,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,(R Z3922 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3950,(R u65 Z29 65),(R u65 Z29 65)⟩,Z937,(R (R Z2062 u103 103) u120 120),(R Z3015 u114 114)⟩,⟨⟨(R Z296 u66 66),(R Z4059 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1192,Z2233,Z3456⟩,⟨(R u15 Z513 15),Z1455,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3661⟩,⟨Z695,(R u98 Z1827 98),Z2753,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4116,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1271,Z2261,Z3505⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1526 u32 32),(R u34 (R u18 Z2557 18) 34),Z3721⟩,⟨(R u15 Z735 15),Z1877,(R (R Z2802 u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4015,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1048,(R u34 Z2132 34),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R u82 Z1329 82),(R (R Z2300 u47 47) u61 61),Z3560⟩,⟨Z612,(R (R u96 Z1658 96) u128 128),Z2647,Z3763⟩,⟨Z814,(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4036 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1119 82),Z2198,Z3328⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1403,Z2341,Z3595⟩,⟨(R u15 Z633 15),(R u39 Z1765 39),(R (R Z2699 u114 114) u120 120),Z3809⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2015 39),Z2971,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3955,(R u1 Z99 1),(R u1 Z99 1)⟩,Z953,Z2067,Z3085⟩,⟨⟨(R u15 Z308 15),(R Z4063 u93 93),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1231 u87 87) u120 120),Z2240,Z3464⟩,⟨(R u15 Z518 15),(R (R Z1471 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3682⟩,⟨Z705,(R u98 Z1837 98),Z2761,Z3854⟩⟩,⟨⟨⟨Z146,Z3999,Z146,Z146⟩,(R u82 Z1011 82),Z2103,Z3193⟩,⟨⟨Z372,Z4121,Z372,Z372⟩,(R u18 Z1290 18),Z2267,Z3524⟩,⟨Z588,(R u96 Z1541 96),Z2597,Z3735⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1898,Z2872,Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4020 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),(R u98 Z2157 98),(R u63 Z3267 63)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3575⟩,⟨Z616,(R u34 (R u1 Z1669 1) 34),Z2656,Z3771⟩,⟨Z818,(R Z1955 u110 110),Z2947,Z3913⟩⟩,⟨⟨⟨Z261,(R Z4042 u91 91),Z261,Z261⟩,Z1130,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨(R u65 Z452 65),Z4161,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1415 u32 32),Z2345,Z3603⟩,⟨Z643,Z1781,(R (R Z2721 u55 55) u61 61),Z3817⟩,⟨(R u82 Z901 82),(R u39 Z2020 39),Z2990,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),Z2077,(R Z3094 u59 59)⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4085,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1242,Z2252,Z3488⟩,⟨(R u15 Z525 15),Z1507,Z2511,Z3688⟩,⟨(R Z719 u110 110),Z1850,Z2768,Z3863⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,Z1025,(R Z2114 u97 97),(R Z3199 u61 61)⟩,⟨⟨Z382,Z4125,Z382,Z382⟩,(R u18 Z1306 18),Z2273,Z3539⟩,⟨Z594,(R Z1551 u93 93),(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨(R u15 Z779 15),(R u34 Z1906 34),(R Z2880 u55 55),Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4026 u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2170,(R Z3290 u32 32)⟩,⟨⟨(R u1 Z424 1),(R Z4145 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1363 u31 31) u59 59),Z2330,Z3581⟩,⟨(R u15 Z620 15),(R u98 Z1736 98),Z2671,Z3787⟩,⟨(R u96 Z822 96),(R u39 Z1971 39),(R (R Z2960 u123 123) u125 125),Z3917⟩⟩,⟨⟨⟨Z276,(R Z4047 u91 91),Z276,Z276⟩,(R (R Z1153 u31 31) u55 55),Z2223,Z3375⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,Z1436,Z2446,Z3633⟩,⟨(R (R Z667 u79 79) u93 93),Z1799,Z2732,Z3829⟩,⟨(R u82 Z907 82),Z2028,Z2995,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
