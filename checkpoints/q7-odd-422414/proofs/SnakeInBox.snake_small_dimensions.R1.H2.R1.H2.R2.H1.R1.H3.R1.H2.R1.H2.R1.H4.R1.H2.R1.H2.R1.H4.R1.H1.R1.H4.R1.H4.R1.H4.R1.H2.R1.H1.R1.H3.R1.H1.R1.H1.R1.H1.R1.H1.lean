import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 15906218125) (lf 133605361361107) (lf 1693419988130267224)) (node (lf 17044108140563) (lf 12685058197) (lf 119311441666201) (lf 3326245)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 6376087631) (lf 3440993)) (node (lf 30239724216359) (lf 13893214411) (lf 129207851638955) (lf 86871619387416))) (node (node (node (lf 1269901) (lf 136353267253326) (lf 1269901) (lf 1269901)) (lf 11745444006) (lf 14832804051) (lf 16980484317)) (node (lf 100066162573463) (lf 101167352135846) (lf 12765570287405265141786) (lf 3408183)) (node (lf 18144022454287) (lf 4228309023) (lf 63229100089443) (lf 3342697)) (node (lf 126456052433063) (lf 7315628109) (lf 132507057873069) (lf 102265050841116))) (node (node (node (lf 25840603750407) (lf 128657893703776) (lf 25840603750407) (lf 25840603750407)) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3227907)) (node (lf 6789122479188201341064) (lf 136901614297269) (lf 68725718605853) (lf 3227973)) (node (lf 10671571094) (lf 56630687883271) (lf 128108608413863) (lf 3277173)) (node (lf 15637881001) (lf 1695942) (lf 64329148424243) (lf 117658348077086))) (node (node (node (lf 792721505079361672) (lf 138554706460786) (lf 792721505079361672) (lf 792721505079361672)) (lf 133053122248883) (lf 66526963769431) (lf 3490077)) (node (lf 10671595675) (lf 11584834534455803985946) (lf 123709890928797) (lf 3424599)) (node (lf 123705863954589) (lf 598025) (lf 136905372803303) (lf 3473791)) (node (lf 12550791339) (lf 7583899665) (lf 66528306159701) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 1917034) (lf 4764852231) (lf 4764852231)) (lf 26941189316623) (lf 133055538430163) (lf 16712114393)) (node (lf 47832447000599) (lf 1499191) (lf 123709622395033) (lf 3326247)) (node (lf 121506840682637) (lf 139100906021037) (lf 6375989279) (lf 3162467)) (node (lf 56628540203047) (lf 129207314800843) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 1663131) (lf 128657222615126) (lf 1663131) (lf 1663131)) (lf 62125695688721) (lf 16443449557) (lf 778303)) (node (lf 1253401) (lf 100617260679318) (lf 990912328639266970) (lf 3211577)) (node (lf 34636696870927) (lf 696397) (lf 133606435250403) (lf 3539307)) (node (lf 7046766631) (lf 14832738445) (lf 1135037413930401964) (lf 119857237147676))) (node (node (node (lf 9961593097067841052678) (lf 138553498501216) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 32439284424723) (lf 119311441649815) (lf 3326211)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 68725987057693) (lf 3162439)) (node (lf 53328528793629) (lf 127007486189767) (lf 127558852591782) (lf 3408249)) (node (lf 32438747504683) (lf 5302231057) (lf 1666395641519685682) (lf 128653464518686))) (node (node (lf 3422740499) (lf 4094074931) (lf 66526426882073) (lf 3490079)) (node (lf 14698127515) (lf 102816351084699) (lf 139103053652125) (lf 3359067)) (node (lf 88521223381137) (lf 15638012103) (lf 136904835915945) (lf 85771570872336)) (node (lf 1417261) (lf 63227757764691) (lf 13724918087124272185396) (lf 1523770)))) (node (node (node (node (lf 13745036271623) (lf 2064508) (lf 13745036271623) (lf 13745036271623)) (lf 11142112670088899674126) (lf 6241820755) (lf 2072701)) (node (lf 30238650327047) (lf 30239992635415) (lf 1794139) (lf 3440943)) (node (lf 6936696433977169445004) (lf 1135011022429913260) (lf 6510321697) (lf 3342691)) (node (lf 10847144912192706764806) (lf 1053962173398221003) (lf 68726792478797) (lf 126454038577176))) (node (node (node (lf 13758505101) (lf 138552827412566) (lf 13758505101) (lf 13758505101)) (lf 97318524493969) (lf 9003002018649834406036) (lf 2072801)) (node (lf 84628054252200188107210760) (lf 31339772715033) (lf 1810525) (lf 3473723)) (node (lf 86441664369572614550798350) (lf 1745101) (lf 1892455) (lf 3375473)) (node (lf 11879653543) (lf 5302214727) (lf 62129722695729) (lf 131951865233436))) (node (node (node (lf 2214731791) (lf 136354877866086) (lf 2214731791) (lf 2214731791)) (lf 11289668611578937106450) (lf 972895731106496662) (lf 3514795)) (node (lf 32437673631771) (lf 1116994424494424216) (lf 123709890978005) (lf 3342667)) (node (lf 18143888220177) (lf 126457663258823) (lf 62129454243913) (lf 3219847)) (node (lf 1342104577880981547) (lf 7584096335) (lf 133605898215603) (lf 138549069316126))) (node (node (lf 5570453523) (lf 7852171285) (lf 66526963769369) (lf 3244321)) (node (lf 120409073901723) (lf 103366643761306) (lf 9298167940976811278492) (lf 3490139)) (node (lf 1008894837821505688) (lf 15638012041) (lf 1925227) (lf 113259361976336)) (node (lf 4094042157) (lf 50033618214931) (lf 139104664576213) (lf 123157785346106)))) (node (node (node (node (lf 110512261243017) (lf 126457662455886) (lf 110512261243017) (lf 110512261243017)) (lf 96768768688294) (lf 7852499029) (lf 1711436585663037500)) (node (lf 100615985504407) (lf 11437260579116744491030) (lf 50033349713947) (lf 3162419)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 15101304993) (lf 3506535)) (node (lf 127005875364007) (lf 7315497035) (lf 68726792233005) (lf 136349643374616))) (node (node (node (lf 43431850270727) (lf 131956025983066) (lf 43431850270727) (lf 43431850270727)) (lf 132503030800529) (lf 48934106488855) (lf 138555110064352)) (node (lf 101715094462601) (lf 66524279021593) (lf 53332555816989) (lf 3350935)) (node (lf 87971601793174) (lf 56630687899719) (lf 1612345848116068390) (lf 3391859)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 16175145137) (lf 100066161770526))) (node (node (node (lf 87970662154376) (lf 136355146301546) (lf 87970662154376) (lf 87970662154376)) (lf 133602945179827) (lf 53332287348821) (lf 3211535)) (node (lf 32437673615379) (lf 33539064422427) (lf 121510733455517) (lf 3162451)) (node (lf 10625473221738958618640) (lf 5973286983) (lf 66528037642313) (lf 3359103)) (node (lf 129204361732267) (lf 6510190609) (lf 1099011914909499570) (lf 117659958689846))) (node (node (lf 117108525703317) (lf 16443154611) (lf 119311441764505) (lf 3195173)) (node (lf 33537319477275) (lf 68723570860085) (lf 6510338135) (lf 3342685)) (node (lf 1482921) (lf 58829979639883) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 15906218155) (lf 12470512451469814947858) (lf 1135043461982617780) (lf 133053390143546))))) (node (node (node (node (node (lf 17314234374) (lf 1785946) (lf 17314234374) (lf 17314234374)) (lf 8707709976289488486540) (lf 133605361377491) (lf 1693419988130267192)) (node (lf 17044108140551) (lf 16443220149) (lf 136903762043033) (lf 3162407)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 6376087583) (lf 3490145)) (node (lf 56628003282983) (lf 129207314784459) (lf 129758144512202) (lf 100065759117336))) (node (node (node (lf 1400973) (lf 138552290541646) (lf 1400973) (lf 1400973)) (lf 1450033) (lf 16443416787) (lf 16980484285)) (node (lf 117658348617879) (lf 101167352135830) (lf 121510733439179) (lf 3424567)) (node (lf 18144022421519) (lf 4228243487) (lf 194620672491619) (lf 3359083)) (node (lf 1384489) (lf 14832738507) (lf 139104127639757) (lf 1277980))) (node (node (node (lf 43432789794823) (lf 131956428636256) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 12617996332616565440534) (lf 3260675)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 68725987057749) (lf 3260741)) (node (lf 1318945) (lf 12027664488512367419398) (lf 127008828350631) (lf 3309941)) (node (lf 15637749897) (lf 13893189830) (lf 63228563054643) (lf 119857371365406))) (node (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 133053390684339) (lf 53332287348761) (lf 3359007)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 123709890863261) (lf 3473751)) (node (lf 88521357598865) (lf 7047159881) (lf 132506789404873) (lf 3506559)) (node (lf 129205167055019) (lf 7584096273) (lf 68727329415253) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 1966192) (lf 2617434119) (lf 2617434119)) (lf 25841409253391) (lf 133055538446547) (lf 16712114361)) (node (lf 30238650327059) (lf 31339772796967) (lf 136903761928345) (lf 3162411)) (node (lf 121508719763613) (lf 139100906021021) (lf 1843297) (lf 3228003)) (node (lf 56628003266567) (lf 14698537163) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 1663147) (lf 131955757547606) (lf 1663147) (lf 1663147)) (lf 11216124826914660876304) (lf 16443482325) (lf 25636356158)) (node (lf 48932092846103) (lf 1515577) (lf 120960977617050) (lf 3277113)) (node (lf 34636696838159) (lf 178126521466952) (lf 15705358563) (lf 3244397)) (node (lf 3825606697) (lf 15906480269) (lf 1135039063399170220) (lf 123155772080156))) (node (node (node (lf 9961593105863934074886) (lf 128658296356966) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 63225878470707) (lf 118211661586583) (lf 3350935)) (node (lf 7969822190145161560200) (lf 136901614182553) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 18144022437905) (lf 127008023060679) (lf 127008761233574) (lf 3424633)) (node (lf 58827026571307) (lf 6510207049) (lf 1666395090623021106) (lf 131951999451166))) (node (node (lf 5570224147) (lf 4094107701) (lf 66526963769429) (lf 3522847)) (node (lf 120409073885339) (lf 846779546229620890) (lf 9298167940976811344076) (lf 3391835)) (node (lf 123705863938201) (lf 13490512009) (lf 1080992019110232232) (lf 86871082516496)) (node (lf 3288703019) (lf 63228026200147) (lf 13724936101522781667380) (lf 113262180548666)))) (node (node (node (node (lf 40133852274697) (lf 117661569302606) (lf 40133852274697) (lf 40133852274697)) (lf 11142112670088899641358) (lf 7852433491) (lf 68727329366077)) (node (lf 47830836371463) (lf 11437260579666835947558) (lf 51133398278219) (lf 3457327)) (node (lf 8117288054694580748428) (lf 1135011022429913244) (lf 6510288929) (lf 3408231)) (node (lf 100617059377319) (lf 1679437) (lf 68726792478765) (lf 128653061865496))) (node (node (node (lf 13758603405) (lf 123159932829786) (lf 13758603405) (lf 13758603405)) (lf 132503030849705) (lf 1761367) (lf 2040049)) (node (lf 84122774184073) (lf 66524279136297) (lf 53332555817045) (lf 3506491)) (node (lf 86441664369572614550765582) (lf 14228750536) (lf 57731273482279) (lf 3457393)) (node (lf 12416524455) (lf 5302214671) (lf 7584161841) (lf 133051376877596))) (node (node (node (lf 3288473615) (lf 138553901154406) (lf 3288473615) (lf 3288473615)) (lf 11289920813158069854226) (lf 118761685827734) (lf 3547567)) (node (lf 50029859676187) (lf 1531963) (lf 123709890977997) (lf 3408207)) (node (lf 53328528777241) (lf 126458200129735) (lf 62129454243881) (lf 3375485)) (node (lf 1342130966965354539) (lf 6510206993) (lf 134156727894226) (lf 1425454))) (node (node (lf 15944596496403) (lf 12416622771) (lf 66526426767385) (lf 3277089)) (node (lf 14698373275) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3539291)) (node (lf 1008894837687255184) (lf 1663051) (lf 59930565173323) (lf 119856431841296)) (node (lf 7315365933) (lf 63227757748243) (lf 139104664576181) (lf 126456320278586)))) (node (node (node (node (lf 109961364504713) (lf 128656685744206) (lf 109961364504713) (lf 109961364504713)) (lf 96768768688294) (lf 6241820693) (lf 1711436585662906428)) (node (lf 118208171548823) (lf 101717107957927) (lf 12765570287955625001034) (lf 3277107)) (node (lf 8117414157133615890572) (lf 4228341807) (lf 15101272225) (lf 3178857)) (node (lf 100067236446375) (lf 761933) (lf 13429734148749316948012) (lf 138548666662936))) (node (node (node (lf 25840603766799) (lf 136354072559706) (lf 25840603766799) (lf 25840603766799)) (lf 1080961229026328744) (lf 47834326425623) (lf 3162371)) (node (lf 119307280507017) (lf 11511025036863824265240) (lf 68725718605909) (lf 3547567)) (node (lf 87971601793174) (lf 56630687948871) (lf 1612345298024710182) (lf 3424627)) (node (lf 11879653513) (lf 13893189830) (lf 132506990739632) (lf 102265185058846))) (node (node (node (lf 96766755176584) (lf 138554169589866) (lf 96766755176584) (lf 96766755176584)) (lf 133603213615283) (lf 66526426882133) (lf 3244303)) (node (lf 50029859659795) (lf 32439015923739) (lf 139103053766861) (lf 3342675)) (node (lf 10625756950164750401552) (lf 7047028807) (lf 66528037642281) (lf 3383707)) (node (lf 12550774955) (lf 7583932433) (lf 133605831098546) (lf 119858981978166))) (node (node (lf 116560313385109) (lf 12685090997) (lf 123709622509769) (lf 3227941)) (node (lf 51129505521691) (lf 68723570860077) (lf 6510338127) (lf 3318163)) (node (lf 1482925) (lf 1486246156383649867) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 12685025453) (lf 12470512453668838203410) (lf 2039929) (lf 136351925076026))))) (node (node (node (node (node (lf 1543626759) (lf 1835104) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 119861130461395) (lf 1693419988130136120)) (node (lf 30238650343447) (lf 16443154581) (lf 123709622493337) (lf 3211559)) (node (lf 121506840682651) (lf 139100906021045) (lf 6376054863) (lf 3514795)) (node (lf 56628540153895) (lf 14698520779) (lf 129758144512170) (lf 102264782405656))) (node (node (node (lf 1663117) (lf 119861129461846) (lf 1663117) (lf 1663117)) (lf 62125695688749) (lf 14295916693) (lf 139104664395965)) (node (lf 117659959230615) (lf 828762948696850582) (lf 120410684874907) (lf 3473719)) (node (lf 17044242358287) (lf 11732412989545260630046) (lf 194621209362531) (lf 3391851)) (node (lf 3288670247) (lf 15906480331) (lf 139104127639725) (lf 113260167282716))) (node (node (node (lf 43433863536647) (lf 133055940280416) (lf 43433863536647) (lf 43433863536647)) (lf 32439284441139) (lf 119311441748167) (lf 3285391)) (node (lf 7969822190145161576596) (lf 136901614297257) (lf 53332555767837) (lf 3293509)) (node (lf 18144022470681) (lf 12027736546106405347334) (lf 127558852821190) (lf 3252619)) (node (lf 8560118009301034123400) (lf 6510207053) (lf 1666395641519816786) (lf 123155906297886))) (node (node (lf 1812111379) (lf 1482805) (lf 66526426882121) (lf 3408159)) (node (lf 120407194837147) (lf 103916399648939) (lf 139103322218653) (lf 3490135)) (node (lf 123705863954585) (lf 7047028745) (lf 132506789404841) (lf 3539327)) (node (lf 15772016811) (lf 1728595) (lf 68727597867093) (lf 136351656640566)))) (node (node (node (node (lf 4764917767) (lf 1982578) (lf 4764917767) (lf 4764917767)) (lf 34637770711055) (lf 1744981) (lf 136905641107641)) (node (lf 47830836371475) (lf 31339772796951) (lf 9150593986187843240136) (lf 3309867)) (node (lf 121508719730837) (lf 139100905971869) (lf 6510321753) (lf 3260771)) (node (lf 56628540137479) (lf 15772278987) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 111062084173964) (lf 133055269191766) (lf 111062084173964) (lf 111062084173964)) (lf 97318524526737) (lf 14832803989) (lf 2072825)) (node (lf 48932092911641) (lf 31339772813337) (lf 120960977551514) (lf 3359035)) (node (lf 86441664234464075638292494) (lf 1679561) (lf 16242229475) (lf 3309933)) (node (lf 7046832169) (lf 1062970472097464460) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 118761685926086) (lf 3449251)) (node (lf 1269787) (lf 833265998702641304) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 53328528793625) (lf 127008023109831) (lf 1908841) (lf 3449251)) (node (lf 58827831877675) (lf 7583948873) (lf 134706483716275) (lf 133051511095326))) (node (node (lf 3422773267) (lf 7852204085) (lf 66526426865689) (lf 3178785)) (node (lf 12550660251) (lf 103366643826858) (lf 8265136760400524181660) (lf 3440987)) (node (lf 123705863938193) (lf 15638143177) (lf 1117020816129196200) (lf 102264245534736)) (node (lf 4094009387) (lf 50033483997203) (lf 136905641320661) (lf 117660227125306)))) (node (node (node (node (lf 92919001391241) (lf 119860592590926) (lf 92919001391241) (lf 92919001391241)) (lf 11142112669538808283150) (lf 6241853525) (lf 68727329235005)) (node (lf 47832447049751) (lf 11437260579666835947542) (lf 51133398278171) (lf 3522863)) (node (lf 8117414157133615939732) (lf 1135011022429847708) (lf 12986944728738600517664) (lf 3424615)) (node (lf 127005338443943) (lf 630859) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 126458467762266) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 48934106587207) (lf 2040033)) (node (lf 119307280507029) (lf 66524279136281) (lf 53332555817037) (lf 3522875)) (node (lf 86441664369572064459407374) (lf 1630279) (lf 1612345848116297798) (lf 3482023)) (node (lf 11342766217) (lf 5302181903) (lf 1657386792527921200) (lf 136349911810076))) (node (node (node (lf 3288604689) (lf 131957099724906) (lf 3288604689) (lf 3288604689)) (lf 11289920815357093109778) (lf 118211594469526) (lf 3383707)) (node (lf 50029725442067) (lf 33539064487979) (lf 139103322218715) (lf 3457359)) (node (lf 53328528777233) (lf 1646665) (lf 66527500755017) (lf 3391869)) (node (lf 102816082665643) (lf 7583948817) (lf 134156727894194) (lf 1490998))) (node (node (lf 46731190542357) (lf 12685058227) (lf 123709622509781) (lf 3293473)) (node (lf 981886983952629915) (lf 102816283967642) (lf 9298167940976408625308) (lf 3244381)) (node (lf 160532187676712) (lf 50033081294923) (lf 59930564976683) (lf 123154966773776)) (node (lf 11879686315) (lf 63228026183699) (lf 134706483601589) (lf 128655343566906)))) (node (node (node (node (lf 109962438246537) (lf 131955220676686) (lf 109962438246537) (lf 109962438246537)) (lf 11812593834) (lf 7852433429) (lf 1711436585126035516)) (node (lf 118209782161559) (lf 101717107957911) (lf 12765570287955625000986) (lf 3309875)) (node (lf 1302559) (lf 4228341791) (lf 123709823844512) (lf 3211625)) (node (lf 126455515512999) (lf 893005) (lf 139104396091627) (lf 86871887822876))) (node (node (node (lf 43432789811215) (lf 138553095848026) (lf 43432789811215) (lf 43432789811215)) (lf 1080961229026328720) (lf 12617996333166656897094) (lf 3187075)) (node (lf 119307280490633) (lf 11511308765289616048152) (lf 51133398294557) (lf 3178821)) (node (lf 10738720922) (lf 47834057990151) (lf 128108608643271) (lf 3473779)) (node (lf 15637815465) (lf 13893189830) (lf 1990771) (lf 1294366))) (node (node (node (lf 96767761850508) (lf 136355548954736) (lf 96767761850508) (lf 96767761850508)) (lf 133603213631667) (lf 48934106603545) (lf 3522841)) (node (lf 50031738740763) (lf 11584834534455804051498) (lf 121510733389981) (lf 3359063)) (node (lf 88521357631641) (lf 729161) (lf 13282160193960348811304) (lf 3408255)) (node (lf 129205167038635) (lf 7584096329) (lf 2007157) (lf 123157516910646))) (node (node (lf 116560313417877) (lf 12416622741) (lf 123709622509721) (lf 3260709)) (node (lf 51131384569883) (lf 68723570860061) (lf 6510338079) (lf 3375457)) (node (lf 12081004712) (lf 120410416455883) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 15906250925) (lf 120410953392339) (lf 66528305946681) (lf 138550948364346))))) (node (node (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 26941189349391) (lf 133055269994707) (lf 1693419987324829752)) (node (lf 47830836387863) (lf 9002857885867424759956) (lf 136903762026649) (lf 3309863)) (node (lf 121508719730843) (lf 103916399599773) (lf 6376054815) (lf 3539297)) (node (lf 30239724199943) (lf 15772262603) (lf 129758144315562) (lf 1245208))) (node (node (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (lf 62125695688745) (lf 14832836821) (lf 1139544861982818492)) (node (lf 117659959279767) (lf 101167352037526) (lf 120960977617098) (lf 3522871)) (node (lf 34636696870935) (lf 630857) (lf 194621209395299) (lf 3457387)) (node (lf 3825541159) (lf 15906611405) (lf 1135039063399415980) (lf 117658213859356))) (node (node (node (lf 43433863667727) (lf 136354475212896) (lf 43433863667727) (lf 43433863667727)) (lf 63225610018867) (lf 119311441748119) (lf 3293443)) (node (lf 7969822186296669536392) (lf 136901614297241) (lf 68725987057741) (lf 3342661)) (node (lf 18144022470673) (lf 118211393167559) (lf 127558852821158) (lf 3375481)) (node (lf 1400875) (lf 7583948877) (lf 1666395641519816754) (lf 126454441230366))) (node (node (lf 1812127763) (lf 3825639475) (lf 48934106505241) (lf 3473695)) (node (lf 12550643867) (lf 103916399648923) (lf 139103053717661) (lf 3539287)) (node (lf 123705863954577) (lf 14564270279) (lf 136904835915977) (lf 83572547584016)) (node (lf 15772115115) (lf 50033618231379) (lf 68727597867061) (lf 138550679928886)))) (node (node (node (node (lf 4765048839) (lf 2031736) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899674150) (lf 5973385299) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 31339772698647) (lf 9150593986187708924056) (lf 3408175)) (node (lf 121508719730829) (lf 139100905906333) (lf 53332555800609) (lf 3309923)) (node (lf 10847144907794660253702) (lf 15772377291) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 10537279629) (lf 136353804124246) (lf 10537279629) (lf 10537279629)) (lf 132503030849709) (lf 16443416725) (lf 2072817)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 120410617757850) (lf 3391803)) (node (lf 86441664369572614550798358) (lf 1745097) (lf 16242262243) (lf 3285391)) (node (lf 7046897705) (lf 1695823) (lf 7584194665) (lf 128653330300956))) (node (node (node (lf 26940249612303) (lf 133056342933606) (lf 26940249612303) (lf 26940249612303)) (lf 63225878437907) (lf 118761685926038) (lf 3482023)) (node (lf 17044376608787) (lf 1116994424628740264) (lf 105181121531399715324264476) (lf 3162443)) (node (lf 53328528793617) (lf 117661570236615) (lf 66528037642343) (lf 3187075)) (node (lf 58827831894059) (lf 5302198289) (lf 134706483585203) (lf 136350046027806))) (node (node (lf 5570256915) (lf 7852236853) (lf 66526963769417) (lf 3211553)) (node (lf 14698143899) (lf 103366643826842) (lf 9298167940976811344028) (lf 3473755)) (node (lf 123705863905425) (lf 14564270217) (lf 1117024664621220008) (lf 1179664)) (node (lf 7315234859) (lf 63228026216531) (lf 136905641320629) (lf 119859250413626)))) (node (node (node (node (lf 110511187435657) (lf 123159127523406) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 7852466261) (lf 1711436585663037532)) (node (lf 47832446984199) (lf 11437260579666835849238) (lf 51133398212635) (lf 3244337)) (node (lf 8117414157133615939724) (lf 1135011022027194524) (lf 15101305049) (lf 3457383)) (node (lf 127005875314855) (lf 6241755211) (lf 68727060930605) (lf 133051108442136))) (node (node (node (lf 112710479126669) (lf 128657491050586) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 48934106587159) (lf 1974497)) (node (lf 101715631349911) (lf 66524279119897) (lf 68725987057755) (lf 3162431)) (node (lf 88521357615255) (lf 47834058006599) (lf 1612345848116297766) (lf 3359091)) (node (lf 15637749927) (lf 43435743043599) (lf 16175177905) (lf 138548935098396))) (node (node (node (lf 792721505079361672) (lf 133056611369066) (lf 792721505079361672) (lf 792721505079361672)) (lf 102816619602099) (lf 1777753) (lf 3162383)) (node (lf 50031738724379) (lf 33539064487963) (lf 123709890977949) (lf 3490127)) (node (lf 53328528744465) (lf 598087) (lf 66527500754985) (lf 3416479)) (node (lf 11745468587) (lf 7584096333) (lf 134156727763122) (lf 113261912113206))) (node (node (lf 99516339658901) (lf 12148170901) (lf 136903762043093) (lf 3178789)) (node (lf 1286173) (lf 1548349) (lf 6510338139) (lf 3277149)) (node (lf 1417385) (lf 58829979623499) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 12684992683) (lf 12470404365078758055954) (lf 1135041812513849524) (lf 131953878499386)))) (node (node (node (node (lf 109962438312073) (lf 133054732320846) (lf 109962438312073) (lf 109962438312073)) (lf 11812593830) (lf 14564368595) (lf 16980549869)) (node (lf 118209782210711) (lf 100617327796375) (lf 12765570287955624935450) (lf 3359031)) (node (lf 18144022454295) (lf 4228309039) (lf 1859683) (lf 3309929)) (node (lf 126456052383911) (lf 630797) (lf 132507057873101) (lf 100066027552796))) (node (node (node (lf 43433863553039) (lf 126458870415456) (lf 43433863553039) (lf 43433863553039)) (lf 1080961229026295952) (lf 12617996333166656897046) (lf 3195139)) (node (lf 119309428072601) (lf 101717107974297) (lf 68725718605901) (lf 3195205)) (node (lf 10738720918) (lf 56630151012359) (lf 128108608643239) (lf 3506547)) (node (lf 12416524425) (lf 1695946) (lf 64329148555315) (lf 113260301500446))) (node (node (node (lf 96767761850504) (lf 138554572243056) (lf 96767761850504) (lf 96767761850504)) (lf 102266796671155) (lf 53332287348809) (lf 3326235)) (node (lf 10404369013426366930962) (lf 11584834534455804051482) (lf 139103053766813) (lf 3408215)) (node (lf 88521357631633) (lf 860233) (lf 13282196226605859799080) (lf 3441023)) (node (lf 15772000427) (lf 6510157841) (lf 68727597867123) (lf 126456051843126))) (node (node (lf 1237015) (lf 16443187381) (lf 136903762043081) (lf 3309861)) (node (lf 51131384602653) (lf 68723570810909) (lf 6376087639) (lf 3408225)) (node (lf 1368103) (lf 129206509478091) (lf 130307900137643) (lf 85772107743256)) (node (lf 15906349229) (lf 133605092925651) (lf 66527500640313) (lf 1687630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4a432c4030899 0x1132433c76f0452 0x1d6c3314869866a 0x1a463a686908cc7) (w 0x1e523c8c4710f21 0x217642e884308e2 0x1e464288791107d 0x1fc2435c74d0e95)) (q (w 0x14a42a2486d81ba 0x21c6240833290df 0x1d2c439c74d0e01 0x21d62a786008e97) (w 0x18aa43bc6630df9 0x21ee32888798ec6 0x21fe099887d8cd2 0x220632a87590c55))) (q (q (w 0x1d6c3a348838e8e 0x1bf43ad8758910b 0x1d6c35647598c56 0x1b1437d867e8d5b) (w 0x1812443c32b02ea 0x193c38b48899106 0x21d2445c53b0e2f 0x1d1c30148839106)) (q (w 0x221434f488d8caa 0x223e1c484a6910b 0xeea448c3350775 0x6dc2b74893869a) (w 0x225e20184a6912b 0xefa44cc38b077d 0xdfc1df489b871a 0x19ae329866a913b)))) (q (q (q (w 0x83a44fc1e30441 0x97417648a18312 0x1a4c39a86669147 0x229e19a83c0914b) (w 0x1f4a454c3e30edd 0xc843de48ab8636 0x26c457c7d5115b 0x20043c3844f013a)) (q (w 0x22c622b846108e2 0xf0a459c0dd0261 0x70415048b58716 0x84245bc1970a92) (w 0x59c09f48b9839e 0x1a663a786989177 0x22f60ba82530cee 0x15b245fc09f0281))) (q (q (w 0x17e2460c3690a82 0xbe430c427f84fe 0x156c2da48c38bce 0x8bc10e48c5844e) (w 0x4ca464c1d9118f 0x232e190814d010a 0x2042466c16b1009 0x233e401880509aa)) (q (w 0x201c2b081990a8d 0x203c40587d30faa 0x204418587e88ac3 0x1d543ab86fe91a3) (w 0x235618582ee91a7 0x1c0a46bc09b027d 0x1cd436a47038e0a 0x1b5e38286d68dab))))) (q (q (q (q (w 0x1ba246cc64d0d45 0x237637e88db8eb6 0x1aba46fc6510d65 0x238e33288e18eae) (w 0x1d4a46fc8df0de1 0x1d7c31548e591b6 0x239e1c587fe8ebf 0x136e26d837d0959)) (q (w 0x1a4a438c47910e1 0x1d6c34f48e98c9e 0x23b612182de91d7 0x1b72477c74d0dc1) (w 0xc743de46dd8eb6 0x1a4c39a876091e3 0x23ce10986938c56 0xaa234ac6530d29))) (q (q (w 0x11843f248f58332 0x1d5247bc7dd0fb2 0x194433448f98eae 0x127407788028ca3) (w 0x1d4433c466987ca 0x1a6a47dc1750d52 0x191633e82550c8a 0x1a0247ec6bd0655)) (q (w 0x12b2325c1750c96 0x3b409e46818716 0xf0a480c7e911ff 0x241625789038896) (w 0x241e177802705d9 0x1f4a484c0ed0281 0x78c2c3490b863e 0xb7c47086a0921b)))) (q (q (q (w 0x14a42c2490f8532 0x244e3ab86ea9223 0x245e24e89158dbe 0x14e248cc34d0781) (w 0x1b8a326c64d0e2a 0x110429c891b8e2e 0x1a4634886a2923b 0xa04216810d00f9)) (q (w 0x134c07a802c8d47 0x6642a4491f8746 0x248e0cc82209243 0xf041df83530056) (w 0x213c1f7883486a7 0x203c2a7880a924b 0x2032493c6350c6e 0x1f4a494c80307de))) (q (q (w 0x14e2495c7bd0646 0x14843e4492d8a9e 0x1484420492f8f9a 0x24ce13b807c9263) (w 0x4ca49ac1e10439 0x24de1918213114a 0x1cca3b1c7050ec5 0x161c297464f8c9e)) (q (w 0x130441947338052 0x161a49cc7ab1092 0x1c8a49dc1f703fe 0x73c17047238eb6) (w 0xf94257493d85fa 0x1cee3a6873a927f 0x1cda4a0c02300ad 0xf8c3b947378eb6)))))) (q (q (q (q (q (w 0x250e39187528eb7 0x251639c87570d41 0xbba4a3c7470c0d 0x1d224a4c27304f6) (w 0x1a44149474991f2 0x18a412581cf042a 0x252e3a7863a8d23 0x25360ba80030cee)) (q (w 0x11c4302494f8396 0x254e2ef87ce92a3 0xa5239cc7570e71 0x251631485c7128a) (w 0x14ea4aac1cf0429 0x254c3e8495782fe 0x18f431d800292a7 0x18f62ef85c88c77))) (q (q (w 0x221614b88850c0d 0x2542329c6530d69 0x62429d46b5856a 0x2566356875292a3) (w 0x16224adc4c90c2d 0xefa4aec0270052 0xf8c40e495f8712 0x258e2ce858492c3)) (q (w 0xeea4b2c1e30439 0x6243484967868e 0x1c9e39a87268d23 0x7ec10e46b18d62) (w 0x8724b4c1f70e6b 0x25b60cf896b8362 0xb824b7c1cf0af5 0x1c92358c57b0d62)))) (q (q (q (w 0x194c16e47258eae 0x1b663a786d892e3 0x1d3c36749738d7a 0x25d60bf82968d9f) (w 0x12b24bbc58d0c39 0xeec3ff497981de 0x25f61df87fe92f7 0x1ffc1c588010a0a)) (q (w 0x200427f88030a0a 0x260615a880e92ff 0x200a4c1c3c10ffd 0x1ef428189858716) (w 0x113c1b38350930f 0x3bc0a0498988aa 0x200c4c6c09f1317 0x263e28485010f7a))) (q (q (w 0x114a4c8c97f0ffe 0x265623d8993868e 0x26444c38029117d 0xf54405498792fe) (w 0x265e20184ae9323 0x1c524c7c98f12fd 0x6cc15147158e9a 0x261c1df474d833a)) (q (w 0x12b24c3c98f0ffe 0x134c199498f89a6 0x266e26984a69333 0xcca4cec2fd0f45) (w 0x1484445499f884e 0x259e4b387fe9343 0x3bc4d1c5190279 0x200c28487bd12f2))))) (q (q (q (q (w 0x20424d2c97d0a02 0x26a62ef89a78c62 0x269440284fb12f9 0x26ae015821c934b) (w 0x6840cf81b1134a 0x26b64c3897f069a 0x12aa0d0c96d0341 0x6841a5833309a2)) (q (w 0x262c225802b070a 0x1ef4402880301de 0x1ffc28484fb0a02 0x26944c3897f135a) (w 0x26b61ea876e92db 0x202a4d7c367089d 0x14244c149b1935a 0x177c44649b392da))) (q (q (w 0x18c414b88110d3e 0x15342b3880f056a 0x5fc31481a10a8a 0x26c3c3807f0faa) (w 0x14bc40680290282 0x26cc3de844d0806 0x11ec4b689870056 0xe3c4bf84fb100a)) (q (w 0x260c4d285011006 0x239c40141a192da 0xf0234fc4f709f6 0x11d4226488d92da) (w 0x200c1c2833307fa 0x6844b6897f0a02 0x6864d2869f100a 0x6860d0888d0ffd)))) (q (q (q (w 0x223623a847b0665 0xaac15a82a70fa9 0x25fe0a087bc92db 0x260e47380290a12) (w 0x260c401850312fd 0x90c15449838052 0xb460bb82d0930f 0xcca4d9c1cf0fd1)) (q (w 0x260c1df49b58842 0x18dc45d89b09307 0x260c3ff85090f7a 0x26de26889989307) (w 0x26e62ef8635101d 0x8f24ddc2ef0fd1 0x1ef211ec23f02ee 0x13dc40184fd1316))) (q (q (w 0x240a11fc983100a 0x201427d87ff0d3e 0x1a7c07784af047e 0x13ee40284fd0f7a) (w 0xd1c22684a312cd 0x22342688333075e 0xbd234fc4fb09a6 0x2022481c7e90486)) (q (w 0x13ea4b3c8070a42 0x14243de80ef1346 0x12aa34fc69f0ffe 0x100c4c1c4a70052) (w 0x1a7c25549bd8d3e 0x26fc01484a6937f 0x14244bd49bf8d3e 0x270601480ef0f7a))))))) (q (q (q (q (q (q (w 0x14844a286911205 0x201c15a85df007e 0x152c40788110fa6 0x1dbc31a86310442) (w 0x1f543c3813d02ce 0x14243de809f0136 0xe3c3ff88090a5e 0x2704256838b0056)) (q (w 0x1a7c27d807f0342 0x8fc22589bd101a 0x23ac39844fb937e 0x6242da82970d23) (w 0x1f4c433858d124e 0xad41108809100e 0x2044015838d069a 0xefc1e0880f1016))) (q (q (w 0x59c31a86370c62 0x1fc0d086290a3a 0x140427b88050ffe 0x26c3c3809f0faa) (w 0x68611f85030f7a 0x268c34fc029077d 0x13dc40287ff0342 0x200c28187bd0a02)) (q (w 0xe041de41a189f6 0x1ffc0d08449111a 0x200c28084f7100a 0x8820d0c23f09f6) (w 0x1c9c2bd423f83ca 0x200c28288e689f7 0x26940d0880109fe 0x23ae3a682a88343)))) (q (q (q (w 0x195632a87530c39 0xcac001894b0d79 0x1cc00980110d7b 0x54405780b100ea) (w 0x914124894c8023 0x1ce14185f88027 0x97415440758c4a 0x251612e82f49207)) (q (w 0xd3a4a5c1670279 0xcc427849a586ce 0x100c22744ef89de 0x26f621585d289e3) (w 0x11524dfc4d70955 0x19140ba49af935e 0x27061d4805a8c8b 0x270e09788770a29))) (q (q (w 0x271625783a30955 0x14b24e3c25d0bb5 0x1d5c33249c98a86 0x27362ef88889397) (w 0x1d724e7c7590a29 0x18ac24d89d19226 0x275627b84b713a7 0x16a24ebc3750d79)) (q (w 0xb6c2e549d9874e 0x195437449db8afa 0x112421846558936 0x16342bb46e98896) (w 0x277e1b5801e93bb 0xc7409749e1837e 0x272c37549e381ba 0x37424f89e30dd7))))) (q (q (q (q (w 0xfc41f386bc9397 0x1224242833293cb 0xde4069849e890b 0x27a60eb817c93cf) (w 0x27ae13c828305d9 0x27b618e80d1025d 0x127a4f7c34d08a9 0x25ac11049f1896e)) (q (w 0x27ce318831692d7 0x27d624e88dd0a29 0xdec32486b90da1 0x168c2c146d18006) (w 0x58c09f437f86fe 0x27e612e85d493ef 0x14524fdc0e50279 0x2512370c6e110e6))) (q (q (w 0x11c428a487383ce 0x27fe017805893fb 0x1b92500c1b10339 0x11043b1c62b0ec6) (w 0x281643e89e29407 0x273a503c75d0c55 0x12dc4e74a098992 0x1d543ab875c9417)) (q (w 0x185c3aec62b0eab 0x1b1e363832a941b 0xbd2507c7530c31 0x147c2c44a118d3e) (w 0x21ee43d86f09427 0x18aa50ac69f05e1 0x1c1437247618ec2 0x2541908a028dcb)))) (q (q (q (w 0x18ac3aa861c9407 0xb8c32987648eab 0x1d4c30b4a178c56 0x1a9e35d86a69433) (w 0x286e31582950eca 0x147250ec089056a 0xbf416f4a1f82de 0x288e1a8844c9443)) (q (w 0x285a512c19d0541 0x5e40ce4a2781ba 0x9b42f54a298542 0x28b604a812e9457) (w 0x10fa517c54f0a69 0x151a518c70111de 0x28d62b48a33832e 0x28de2f782590ba9))) (q (q (w 0xcaa360c6c10655 0x1d0439786c307ae 0xd3c2a24a398bd2 0x151444a854a9477) (w 0x1abc3ab8a06912b 0xbba3abc2e10d5f 0x18341514a3d8506 0x28fe06e82e28c1b)) (q (w 0x15aa4cdc3831335 0x37424f4a41836e 0x1b16362832a9487 0x17e2522c51f0ba5) (w 0x291e2e985db04f2 0x1bc24b9c9730655 0x3cc25746f18e0a 0x292e04a82949493)))))) (q (q (q (q (q (w 0x288a218c0790861 0xac2c14a4d88ea 0x1abc16f4a4f8b0a 0x2946066849c8d5f) (w 0x274631589d10939 0x7a529c03d0261 0x10ac03a4a55836a 0x232e27e88ca80eb)) (q (w 0x27c24f1c50313c5 0xc8451649f189ee 0x295e48088ae945b 0x243a48fc4e3123d) (w 0x13dc505490f8632 0x27d627b89f49417 0xa334c1a10cd1 0x192400146478c8e))) (q (q (w 0x18fe31f80028c93 0xa320c6410005 0x19dc0ba40038c86 0x19de33c81748c87) (w 0x5d233cc67b02e9 0x19fc0ba467b8cfa 0xc9635b832482eb 0xcaa33ec6bf0655)) (q (w 0x1d94315432b8d86 0x198638286608c57 0x1c2232ec6bb0cb9 0x1d3c364467f8e9e) (w 0x195e3a786568d6f 0x1a2a341c74f0d05 0x1d3c192468b8e9e 0x18fe3a8863e864b)))) (q (q (q (w 0x19f233bc7510ced 0x1d14385467d8ea2 0x19063a286408d77 0x1b0233cc7450cf1) (w 0x1cbc38646bf8e8a 0xe39780028d83 0xcaa33dc72f0cf5 0x1bec33a432b8e5e)) (q (w 0x191e37d86468ceb 0x197a361c6fb0d89 0x1ae4344465f8d72 0x192635c86488d13) (w 0x28b235cc1b71181 0xc6c49e46c58a0e 0x1bee28189ca8d93 0x1cca382c3a9123d))) (q (q (w 0x141c5014709804e 0x19a606686688e17 0x1c36232845b0d85 0x128422181250771) (w 0x1d8448988ef0daa 0x1b4a397ca070ebe 0x35c51046d39226 0x1d161ae88868e67)) (q (w 0x1d3e2aa8557110d 0x1b123a8c6470d39 0x10844de476581a6 0x175421185da9183) (w 0x24c04686488847 0xefa49ec133123f 0x239424f49bd86e6 0x130406b861d1397))))) (q (q (q (q (w 0xcdc35e4a0385fa 0x13044f34a21867a 0x29161f28a44945b 0xa0608b828100f5) (w 0x19243884a598226 0x297632486da94b7 0x1d5252fc3e50bad 0x27422747558b1a)) (q (w 0x298e1f284aa94c3 0x19440974a65819a 0xfd44eb4a6790f2 0x29ae472849c94d3) (w 0x29b639f86f10939 0x186a537c6f10e31 0x29ae17e80d714d6 0x126c2e285730c2d))) (q (q (w 0x1b541dc457391f2 0x1ccc2e0849c94e3 0x7e42d54a738c36 0x160c53bc58914eb) (w 0x29ee044843e94f3 0x1c7a53ec33713ad 0x1ce42e24a7f8d86 0x166c361872c9503)) (q (w 0x296c291472d83e6 0x129625283be94b7 0x29aa541c16511ad 0x16544434a6b8982) (w 0x1b341a24a858b2e 0xf9422746cd8c92 0x130406b8a72950f 0x34c260849c94e7)))) (q (q (q (w 0x2a2e39d86ec9513 0x126a546c97307f1 0xde44e94a8f86f2 0x2a460d7855c93a7) (w 0xcca549c09b089d 0x126a54ac4e709d2 0x163430b4a9787ca 0x2a6e204844c9533)) (q (w 0x2a761a585630a89 0x2a7254fc34b0a89 0x26c2294a9d8a52 0x2a8e2948a469543) (w 0x181a552c5290b05 0xffc2e94a2b9456 0x28ac30045f18be2 0x2a9e04e84529457))) (q (q (w 0xfea554c5f30ba9 0x2aae21e844100d6 0x3a4556c38f0959 0x18045488604955f) (w 0x1afc37a84cc9523 0x1afe3878522899b 0x1bd62cf83830b05 0x15da558c33508a5)) (q (w 0x1132559c3a1072e 0x234c28a4ab58696 0x23045234ab78c36 0x2a662ef8a989573) (w 0x71255dc0f31559 0x24cc0634abd802a 0x12b40138588957f 0xda42a34ac1871e)))))))) (q (q (q (q (q (q (q (w 0x28c428a4ac38a96 0x17e413f8a289463 0x2b162948a4e9453 0x2b1e178827504c1) (w 0x39c1784ac985ea 0x266a566c1e71597 0x186a567c331080e 0x3344764ad18eba)) (q (w 0x2a5a476c4ab0bae 0x24c4eb4a9786e6 0x2b5619d843c95a7 0x147256bc3e50879) (w 0xd2c54d4ad988fa 0x9744834adb865e 0x2b7e03f8a8695bb 0x2b8612183e50b91))) (q (q (w 0x5f2571c25d0541 0x13641994ae58612 0xe9c53a4ae789ba 0x151a53ac5830b12) (w 0x9cc1314ae98336 0x110a575c2a9054e 0xcca576c3f3011a 0x2a7a577c47f08ee)) (q (w 0x121c1994a9f8ace 0x101c2534af18916 0x98613082ec95e7 0x1a2e321868b03a1) (w 0x2bd63af873b0b89 0x29a257bc0150191 0x237424f4a6987d6 0xfbc56a48dd8a2a)))) (q (q (q (w 0x2be6066813a95ab 0x1af23b1c76315a9 0x18342ea44bd897a 0x2bee12e82ee8c1b) (w 0x2bf62f7825b0bad 0x174a57fc03500ad 0x9745124b01880a 0x2a7e2948a9e9607)) (q (w 0x4f2539c2fd14e5 0xdcc1dd4b0582be 0xcd42908534960f 0x23f4367837a9613) (w 0x1b3e2318a7a86f7 0xd1253dcae70959 0x2c2e21f843d001a 0x12b2586c3490775))) (q (q (w 0x12961c4888f094a 0x186a447c8d30c35 0x1d2c28a48d38bbe 0x3c36583428e97) (w 0x1b2a587c5370cfa 0xcbc2764b118cfa 0x155c0c2853689db 0x2c4e04a8132830b)) (q (w 0x2c5636187430bd1 0x152258bc3a3133d 0x19ac4f14b198a9a 0x9bc20b8b149637) (w 0x187430b83d7163b 0x185a590c3dd163f 0x123258ec61d163a 0x4f2246c32d0662))))) (q (q (q (q (w 0x9d412f4b238052 0x26d61d189b4964b 0x1d0a128c69b04a1 0x12c4252469b8d86) (w 0x2ca620f8408964f 0x2cae2a2836d1129 0x10fa596c6e50e7d 0x21c45504b2f87de)) (q (w 0x2cc61f7843c9543 0x2cce24d89150885 0x113246fc8df05c1 0x2a0436f4b35868e) (w 0x2cde2648ab69503 0x14da59cc099027d 0x2a1259dc17f0a3e 0x127259ec5e70bca))) (q (q (w 0x14a444a4b3f81ae 0x17e40bd85aa9683 0x12c44e7461f8c3e 0x161c2db821c9687) (w 0x2d1e23e8452968b 0x2d263f183d10fb9 0x23dc238809b0f05 0x16225a5c50b0fca)) (q (w 0xbf430e4b4d8a52 0x15642ad8a84969f 0x2d460f382f48ab7 0x5f25a9c471139d) (w 0x19225aac3070606 0x9b430d4b5781b2 0x2d6e06d864696b3 0x2d7627184e10665)))) (q (q (q (w 0xbc45afc27505e9 0x2d8e2ef85c496c3 0x174a5b2c4b913e9 0x14a4214c429083e) (w 0x2da620f840496cf 0x2dae4b5819f0441 0x245e59883ef122d 0x26624e4c5bd1391)) (q (w 0x177c4474999884e 0x2db60ca8546911f 0x2dbe07181610279 0x245625089150879) (w 0x277a34dc69b1455 0x277e02c805d0376 0x29de552852914ed 0x2dc612d85ef0ba9))) (q (q (w 0x86a522ca4513b9 0x140c0984b73832a 0xd241994b7581a6 0x1b244ac897696ef) (w 0x109c25546c985fa 0x1c5429b4b798666 0x2df62ee860e96f7 0x152c2a6817f1109)) (q (w 0x1a541084b7f8a8a 0x7ec13a83169703 0x2e1614f82f49707 0x9e412f4b878442) (w 0x8825c4c5db0ba6 0xac1df4b8b804e 0x18625c7c221171b 0xf543ba4b918b26)))))) (q (q (q (q (q (w 0x2e4e20185da8eeb 0x100c2e982790bb5 0x2e5e0f6894c972b 0x100c5ca825f0bb5) (w 0x2e6e0f08ac89733 0x113c4e2836716f1 0x27145bc4b9d88aa 0x2e7e0cc82a696f3)) (q (w 0xefc1a6802b16d5 0x6dc0cd4ba18782 0x13d22a2c5450a96 0xe9c2d54ba3874e) (w 0x2e9e077813c974b 0xcca5d4c7270af9 0xd342a24bab8696 0x2ebe1f285ca975b))) (q (q (w 0x5e40d982630545 0x25325d8caeb033a 0x17220c1c18b0306 0x2c441a14bb38496) (w 0x24161c589049623 0x83a5dac7390b91 0x92c1494bb78d2a 0x111622283c09773)) (q (w 0x16aa2b5c56b0c1d 0x115c5584bbb83fe 0x113c1a58b789563 0xd2c2294b7988aa) (w 0x101c21084ac977b 0x1d2430c4bbf9492 0x2f0621084068e93 0xb725e1c189107d)))) (q (q (q (w 0x2f1618c824505f2 0x6424c3c17f130d 0x4f25e3c63f0d0a 0x14842e34bc981c2) (w 0x16141d285889797 0x2f3e1e887fe979b 0x11c3b54bd1900a 0xec3b84bd3807e)) (q (w 0x20125e9cbd30f7e 0x242c3ea4bd587a2 0x2f5e023887e9217 0x1f725ecc3d11015) (w 0x25421f4bc39786 0x2f765e8880a97b7 0x20143de814f0edd 0x2f7e1e887c4829f))) (q (q (w 0xe0c4c74be18f7e 0x2f8e071813a931f 0x14525a4cb490fad 0x16842c24be58992) (w 0x2f865f087ca97cf 0x2f342c28bbb05e1 0x25c64b8862a9777 0x2fa63ff80470f79)) (q (w 0x7445f5c6470d19 0x2fb607882f483a3 0x1db25efcbdf0f95 0xbc25f7c7eb07a6) (w 0xf543df4bf181da 0x2fd6210840897e7 0x25da5fbc67f0a4d 0x272e31483791396))))) (q (q (q (q (w 0x5f23a4c7490c05 0xf8c4024bf983aa 0xbb414d822097f7 0x24ac47887e917f2) (w 0x2ff645782bf0586 0x1d262c6854f0e91 0x9fe2ea842304fd 0x2fe40be873517f9)) (q (w 0x22bc15f82c30fd2 0x201239ac8f11256 0x7841104bfd87a6 0x242c3ea83190fd2) (w 0x300631b880497ff 0x87a601c0990551 0xf4c3ff4c05845e 0x1dbc604c805180f))) (q (q (w 0x303604c81409817 0x1e8c2e484c114d9 0x3c4071880d1006 0x29b606686291206) (w 0x202c46d858d1431 0x200c60284b7093a 0x2bac18d84030fa6 0x2a4c1f28a6d0fd2)) (q (w 0x18a422b84611002 0x267250cc0cd0132 0x202c09f874902ba 0x1d2618d87d3180a) (w 0x1fa44818bcb1019 0x18143a387370e92 0x1cde60680991432 0x4fc3a4c1631151)))) (q (q (q (w 0x1f4c6028a199016 0x203448187e90636 0x1cde04c87370bbe 0x200454980bf027d) (w 0x203440183e507de 0x26448180f114da 0x5944024a6d8e6a 0x300c1218737027e)) (q (w 0xb0c04c817d101e 0xaac5ff82bf058e 0x9fa39bc8070e6a 0x20342fd86110536) (w 0x9cc13f4bcb8bbe 0x177c4068bcb059e 0x6cc2b8852b0c22 0x67a5e5c5fb0e6e))) (q (q (w 0x1812601c7370366 0x2004230874b8e96 0x1e8c4028a930982 0x50c0ae8165017e) (w 0x2fe39a82ab0c52 0x155c1ec82ff110d 0x21ac3a986030c36 0x1bb446d846f08d6)) (q (w 0x504066849d13ea 0x1dbc40283e50982 0x58c0b280bf0f46 0x18a409f814302ba) (w 0x7a439a80990556 0x300c0d982bf02fa 0x2fe4038bcb0e6e 0x20024c5c0991315))))))) (q (q (q (q (q (q (w 0x262c4014bcb88c2 0x2fe39a8c03017e 0x203c4c5c2c7033d 0x2fe39b81b3017e) (w 0x26ea39bc3d30edd 0xb3c18c827304f6 0x7dc17749bb8faa 0x1f4c18d87e905ea)) (q (w 0xafc14d819902fa 0xb3a601c1b31376 0x30160d982730536 0x295e3ea831914ad) (w 0x1f4c076831b0fd1 0x3b43f44c0d8332 0x30343ea8319181f 0x295c05b8140981b))) (q (q (w 0x295e39a80bf181a 0x303452b82c71805 0x1fa205fc0bf0e6a 0x1a7c0a04a579156) (w 0x20141e987ff1807 0x58c0b280b70ede 0x2b0c1a740b78e6a 0x4fc04c8bfe9823)) (q (w 0x2de39a80bf016e 0x504154824314d9 0x1fa4481880d0bbe 0xb1c40787d30636) (w 0x1d3a05fc7351216 0x18742f385e5073a 0x1c5c3a985370c36 0x147c24f86ef11b6)))) (q (q (q (w 0x18a449d858506e6 0x7fc17b81e9101e 0x2fec3b74a6d900e 0x1e8c2608a6c97f7) (w 0x303407880e31006 0xa6c17a82ed019a 0xb1c39a80bf02fe 0xb0c15f817d03ba)) (q (w 0x242c3e9831b0fd2 0x152a05fc0b71012 0xcec400431b8a52 0xbc43f44a6d900e) (w 0x5f418c81d912d2 0xb1c16482cb0faa 0x304e294854697ff 0x1cd239bc7370ffd))) (q (q (w 0xafc3ea4c158282 0x305e3f4817d0632 0x87c0f181d90372 0xa42c34c198442) (w 0x202415f817d03fa 0x85c60a81b3016e 0xbb43f44c1b817e 0x1f54167831904f6)) (q (w 0x6cc05f82171836 0x76460b4217980a 0x262c10b4c0583c6 0x87439a8c15181a) (w 0x202460c81b3180a 0x202a05fc0bf016e 0x2ffc4dd421787c6 0x30643f481b301da))))) (q (q (q (q (w 0x26448587d50632 0x1cd405b8809017e 0x2fe13d82ec816f 0x86a4c5c62f1015) (w 0x20125ffc1b90366 0x264318862f1432 0x286605b88110e6a 0x2fe2602c3350a95)) (q (w 0x2fe6110821f0372 0xb3a130c30904c1 0xb3e5fc81b30c5a 0x26ea5fcc4210809) (w 0xb3c0bc82c901da 0xc643f4890b0e6a 0x2dc4088a190faa 0x1fc41e987ea816f))) (q (q (w 0x16942c242cf8eda 0xbc20ecc1d90e6b 0x2fa3b6c1d512d2 0xf4c4b040bf84e6) (w 0x12dc25c87b692c3 0x286607687f09377 0x23aa60ac165027d 0x2012606c09f181a)) (q (w 0x50c22b8b650a36 0x146e40187a307ca 0x269a60bc9270a71 0x1bc43348c198982) (w 0x1c664018c170e32 0x8b440782c102f9 0x5cc5b2805b08e2 0xcd44f08719100a)))) (q (q (q (w 0x200c403851b08a6 0x33405b87870f46 0x50c077802101c2 0xf940d9817f027e) (w 0xa6c60681991312 0x20e228dc69f013e 0x1dfa38cc81507a2 0x1e323dac7b508e2)) (q (w 0x295a4f0c83b08e2 0x22fc013851b0442 0x303618c87d48a37 0x12e43d04c178fd2) (w 0x1c442924c1b8fe2 0x146c60b4c1d8c96 0xbaa610c8ff183f 0x2ffc166827304f6))) (q (q (w 0x2dc04f813703c2 0x202a166cc21183e 0x18cc5ee4c21979e 0x30961e887789847) (w 0xb3660f82cd1211 0x126c19a8a710ddd 0x1ffc31b899094e3 0x3b445f49918ede)) (q (w 0xb344858c1f184f 0x307e07882f0859b 0x26ec3d484c91079 0x30a61e988149377) (w 0x1f7a370c6e1165d 0x18a45184c2b8a42 0x30b61ba89e49463 0x4f2617c2170edd)))))) (q (q (q (q (q (w 0x176c4064c3181c6 0x30d631888049867 0x210a52fc5dd14bd 0x1dc23bac8170eea) (w 0x1dc63ba8961184a 0x2586196832f09e5 0x24e2612c6371015 0x23fc45749399376)) (q (w 0x30e6050844e986f 0x8cc61dc22f02f9 0x9ac1cd8744987b 0x186430b81f10356) (w 0x3a425647458b6a 0x31062a785b4987f 0x310e11b823902f9 0x127a622c3d30ed5))) (q (q (w 0x3ac2554c4786f2 0x312e0e785789893 0x21ba626c4b70f85 0x151a627c36d06ce) (w 0x15942dd4c518ad2 0x15bc5744c5382fa 0x315e31b87c498ab 0xcca62cc2a704bd)) (q (w 0x190a62dc59f0ac6 0x5ec18a46998d32 0x222c3b043138626 0x11a43c743158a42) (w 0x118c423478f88c2 0x1e2a3c7c78f0f32 0x176a3ccc82708e2 0x27c09f4847880a)))) (q (q (q (w 0x9e42e782629117 0x1e3c3cc882e98bb 0x1e661bc885a8f1f 0x20be2278c5d0545) (w 0x288a5f9cbf30f95 0xa8262ec44d06d2 0xda45204c5f84c6 0xa9c41781990c1e)) (q (w 0xb34319809f08a6 0x11c4231880f1002 0x20be22b8787100a 0x14e42608a6f0939) (w 0x201c07789271006 0xf940bf81990f46 0xa9c0b080cd066a 0x222c45f8453089e))) (q (q (w 0x11a4400809f0a36 0x18d44088787101e 0x115c3de882f0c62 0x303418e862905a6) (w 0x183a28dc2d314ae 0x22c4463880f1482 0x10942178141004e 0x9dc499817d065e)) (q (w 0x18cc10b482f88ae 0x2a844008461101e 0x31c00e832d06d6 0x574402876f105e) (w 0x64c0cc813f02c6 0x1f5404c82a70546 0x146c52b80b708ae 0x305200ec2d30632))))) (q (q (q (q (w 0xb4c00e8c170132 0x7618e87bd0a36 0x87210bc09d0f81 0x2cb42e5431983ca) (w 0x87a28dc3ef165e 0x110a417c1bd036e 0x14841f7853b1236 0x78417848b18c52)) (q (w 0x266623d89989237 0x290a537c44716d1 0x141c5ed4a438a06 0x2cbe27f8b2e97b7) (w 0x2a224f3c50113cd 0x14245294a898a06 0x28b62808a2c94a7 0x2b52459c5031165))) (q (q (w 0x141c5764ad58a02 0x2c4e2838b1295db 0x24523b1c5010ec5 0x13fc599491589fe) (w 0x141e283893c9667 0x1b3a397c5090e5d 0xc7445946cf89f2 0x22ce27f8b30863b)) (q (w 0x274a49ec3211625 0x13fc48b49d38a02 0x190432d804a922f 0x108c2fc85d49627) (w 0x2d961f78b649663 0x21ba630c4b10955 0x148429b434f869e 0x208c1e9877c98c7)))) (q (q (q (w 0x1da41e987a498cb 0x26ae4d583be8ed3 0x2952501c3791405 0x16c02e832d02c6) (w 0x8740fc80230b52 0xc4c14345a9843e 0x26ac2d487368627 0x26ae011805a8b53)) (q (w 0x1dbc10e856d06e2 0x1ae41e087ff07a6 0x16ec10f81990326 0x18dc31988050b52) (w 0x295c4788c0d0c5e 0xb4c52b831905a6 0x16a638885268adb 0x1ae6411833b10a5))) (q (q (w 0x2cda52ac35108a5 0x57c4544b378c52 0x175418c852a98cf 0x27a2634c21f0332) (w 0x17bc4f44c6b84b2 0x64c10e8c6b18d2 0x30341698a57043e 0x20442c6857893d3)) (q (w 0x23c4013814098d3 0x1b8c4d0880898d7 0x31ac03f84410632 0x203400e86290676) (w 0x201c0bf821d13d2 0x295c606821f0332 0x9c45f49a185a6 0x87447889a11002))))))))) (q (q (q (q (q (q (q (q (w 0x26861698a57181a 0x26844f4cb8d0ffd 0x26861698a57043a 0x295c635c0270439) (w 0x54c3d14c6d85a6 0x2476314891c98df 0x247419a833b12f5 0x66401588070a9e)) (q (w 0x200410f821d02fe 0x303400e807f013e 0x203c1698a5711e2 0x5044d0856d1016) (w 0x15ba2b6c8f118da 0x1daa4bdc5471586 0xcd4490476b97e6 0xf4c41049a18a9a))) (q (q (w 0x19dc35482ba97e7 0x107c4c6840898db 0x66404f898908a6 0x31c62e8852c931b) (w 0x2792639c0990275 0x31de1a08c758672 0x35c46ec4b911b9 0x57c3d1838b1006)) (q (w 0x743148b230286 0xefc1b988f10ffe 0xf8c1e8876f0ffe 0x1474318896098f3) (w 0x8c402c801f06de 0xefc3ff83d50ede 0x3bc07080210132 0x31ee09e813f0052)))) (q (q (q (w 0x201c0bf89271239 0x248c110807f1002 0xcd40158141117e 0x1ffc1e083bf0d3e) (w 0x31ec0b3876f07aa 0x15b4606801d100a 0x247647888ab18f2 0x16aa63cc2fd11a5)) (q (w 0x152a63dc585179a 0x18d4402454b9822 0x20cc59788269823 0x31fe1bc84a098fb) (w 0x2e3a640c3bf0a95 0x320e4558c0d0332 0x12c440281431461 0x12b431b89fb07ca))) (q (q (w 0x4440187a3095e 0x15f42bc839906f2 0x1b9c371865d0e4e 0x7431483350882) (w 0x247440582350ede 0x22fc400856d1156 0x15f2008c7ff181a 0x16e449049fb86f2)) (q (w 0x71c11f88090022 0xaac0158c810a3e 0x320c03f80b70f0e 0x8bc0be82730552) (w 0x88401388bf0466 0x22ac48e880b0332 0x9641508c0d0ada 0x9c45f8c810a5e))))) (q (q (q (q (w 0x5f411f82210056 0x664405822f0466 0x2474455856d181a 0x16e631b8bfc8023) (w 0x247440582350ede 0x1ffc490c56d1156 0x28c2640c3bf1463 0xcbc4234a31871a)) (q (w 0x3034458880d06a6 0x229c40188011156 0xa7c49087ff0716 0x2024295822102fe) (w 0x50403f8a310056 0x201c60688bf1902 0x23721a9c8ab0022 0xb3415148478c52))) (q (q (w 0x22c634f87fe859b 0x18bc40848dd86a6 0x7448b84c11243 0x5ca48bc91d1016) (w 0xa8c05b813f0c6e 0x5f411a8c0d04b2 0x24744058233045e 0xd42518c56d1156)) (q (w 0x102c204898d065e 0x245a4c6c8ab181a 0x26244004c818676 0x20344c68c811907) (w 0x88440187a31462 0x22ac01380ef01c2 0xd4c0668011100e 0x17624c6c8dd075e)))) (q (q (q (w 0x130430d86690bba 0x147c554881105fa 0x1c5c48988f90a76 0x1b7c0bf829f101a) (w 0x200c3d189170dc6 0x38419d84410442 0x27c400802701de 0x33446e898d00fe)) (q (w 0x303400e862906a6 0x8bc0be8011100e 0x22ac48e880b0466 0x221a008c8f10ada) (w 0x274151401d8572 0x85e10b87808573 0x14aa1a9c25d04fd 0x9745718b31032e))) (q (q (w 0x1766271888c8adb 0x18a658181b115c5 0x1f92334c25702f9 0xa417848878bbe) (w 0x23762a786029157 0x12b2478c4030ba5 0xf94530491781d6 0x26361c78a48923b)) (q (w 0x14b2518c2350439 0xc1c3344a619246 0xbaa606c2f505e2 0x267a640c30304ae) (w 0x267e227845506ce 0x272a642c3c70d8d 0x11a459749cb8982 0x172659685c8990f)))))) (q (q (q (q (q (w 0x17de12e82570bed 0xbb2596c0e71901 0xc145724c8192d2 0x322639c85c695cb) (w 0x322e63d81fd0b09 0x3182646c1990541 0x65c3344c6187ca 0x152a647c2a3054e)) (q (w 0x1d744694c91832e 0x127452f861a9927 0x2204378875314bf 0x223c28a4c9590f2) (w 0x11a40448884911f 0x92c14a4885856a 0x2fc5ff817c992f 0x326e18282ee9933))) (q (q (w 0xee251eca3d13f1 0x265a64ec8790dae 0x1ea264fc0270056 0x4c418e8ca181a2) (w 0x440e786b09947 0x205c1bc88328d63 0x328606e8ca0994b 0x1e2e04a80850f15)) (q (w 0x1e12653c07f089d 0x2d4e0d087f116a6 0x1e725dcc0111771 0x1f62654c0d701ba) (w 0x1e0e3c58783010e 0x18aa3c5c91313cd 0x100c5ce47d9976e 0x2ede1cd86bc973b)))) (q (q (q (w 0xdb61b4836d10c9 0x219429e838b18b9 0xdb41998b171182 0x100c25589c5132e) (w 0x2716008876086db 0x317619d80470771 0x83a655c095052d 0x443574b97972e)) (q (w 0x162463882f48d5f 0x31c652480f303ce 0x1cd2656c25b1551 0x182c4fc473583ba) (w 0xdcc509460b86a6 0x16142db8c8a9427 0x32be12482988b6f 0x5d21d5c3ab0b55))) (q (q (w 0x205a658c1a704da 0x11c49b4cb3808e 0x44401b84ea926f 0xfbc5d94cb5822a) (w 0x32de19187bc9767 0x8ea433c8671015 0x16346254cb98372 0x1640dd823a9977)) (q (w 0x9742eb4cbd80ba 0xb460bd82d0997f 0x17246fc8df093d 0x1b0a660c20103fa) (w 0x166430e4cc38986 0x33161ae8a848b33 0x31ea663c02713d5 0x130c36341e983d2))))) (q (q (q (q (w 0xe3c2c44cc9898e 0x2cc40f389ea9997 0x330a666c9f904ba 0x1c3c2924cc3898e) (w 0x33461af8600999f 0x192a669c00b031d 0x20bc4bd4cd58392 0xabc325482f8a8e)) (q (w 0x7846404cd78566 0x336601781109903 0x15e2309c6130b69 0xe3c6384cdb8e4e) (w 0x28460f08a1098e3 0xb4616881e11931 0x2712628c19518a1 0x20aa66ec58d19b6))) (q (q (w 0x108c2024cdf87a2 0x15d424f45db8bb6 0x244c52f4ce18c3a 0x24431d4a5f91f2) (w 0x141ae86bc99c7 0x186c1cf841d00c6 0x404098812f0a2a 0x194438187530206)) (q (w 0xb7c35986ad0cc2 0x4417e80d10992 0x1bac4f3406389fa 0x40e25c8b3e8203) (w 0x157a1cfc87d14a5 0x13f629b853b06b6 0x157e15981810525 0x198610a81250531)))) (q (q (q (w 0x190c356c0d90c75 0x198417d81870302 0x1a5450b82dd178a 0x4431586530d4e) (w 0x21f60458ce28d67 0x25c600881cf12e1 0x338e321867f0a45 0x1f02672c0410c8d)) (q (w 0x22941084ce78f06 0x9fe13f82a299d3 0xb72675c3791485 0x14842e54ced839e) (w 0x28ce0e08a3299df 0x13f2554c2591551 0x9ec15044fd8e42 0x11c18e4cf184ea))) (q (q (w 0x33d6008888099e7 0x15ea4b7c37912dd 0x282c4014cf7937a 0x11845f94cf99022) (w 0x1d463a8825497e7 0x145267dc1e11595 0x7dc18b4bf397e6 0x1f4a67ec2ef05ea)) (q (w 0x88c0bf8209043e 0x1d4603687508413 0x4625c0cb810c55 0x12dc30d4cff8046) (w 0x340e1e888549a03 0xc5a682c33b12a1 0x2fa443f4d0784ae 0x1dea684c7bd0fa6))))))) (q (q (q (q (q (q (w 0x2fce5f9851508c2 0x2fcc3b484c918c9 0x270e06989c28ed3 0x1e1a5f9c42b0bed) (w 0x12dc6144d0b88c6 0x12dc5684c298a2a 0x754116821c95a3 0x26064c0878683ab)) (q (w 0x10cc3c180890f01 0x343e50588149a1b 0x87a688c0470265 0x34561188d138326) (w 0x345e37884370939 0x1af2479c18911e5 0xfd420783950082 0x19ac24e849f16ea))) (q (q (w 0x18ac4e7891306ba 0xfd606984b9140e 0x22ca42bc8570f5e 0x345c5334d19866a) (w 0x270a68bc9cf10f2 0x125421f49c38972 0x21e44e78a670dca 0x1df425b87729a37)) (q (w 0x313662687d08ee7 0x345a68ec3b313e1 0x90c3574d1781ba 0x317e0cb8c5e9a3f) (w 0x1272690c3790eed 0x2543ed450d8a1a 0x36c35e4d23904a 0x349e0cb8ae29a4b)))) (q (q (q (w 0x185c30d839d0e59 0x34a61ee86c68e5b 0xe5424f4d2b8966 0x12d450389131a5b) (w 0x34c60ed8c0c9a5f 0x45a699c1db05e1 0x5402c4d35806a 0x1e9c1fa882c9a6f)) (q (w 0x19a464d47a7904a 0x9e40be482d82fa 0x326e01b811284f3 0xeb269ac30f1a69) (w 0x1e40894d398052 0x1dc0604d3b89b2 0x2bde1618af69a7b 0x34fe15f82590571))) (q (q (w 0x299a6a0c3cb1991 0x1046728b5b011a 0x3041b78a949a87 0x168410140c1818a) (w 0x151a01ac03503ba 0x34e408b42038366 0x168612586ae86df 0x127269cc07f1435)) (q (w 0x2072534c49f14d2 0x3126a2c81b0b1a 0x35262438d4780f2 0x352e12583ef0b95) (w 0x353625a84b30d8d 0x20da0cec1b50339 0xaf26a7c85b096e 0x34bc36348fb91f6))))) (q (q (q (q (w 0x354602081250c92 0x9743f481cf144d 0x31d42204a278486 0x15545154c75887e) (w 0x192425987430d8e 0x23450589cf1a86 0x11840208c750246 0x1d7c47788810e8e)) (q (w 0x273c0908d2c8e87 0x281c4898743096a 0x5243d1474388c2 0x28fe0e78a3e9a5b) (w 0x202a6a1c4b90f45 0x12e44f34d5397aa 0x355e07982f49aab 0xfbc597811f0939))) (q (q (w 0x356e1b580c89ab3 0x318a0fac1f502f9 0x12642e54d5d8312 0x215446e88588933) (w 0x23743fd484b9096 0x25ea6afc7f30fee 0xc743e84d618336 0x2afc15c4d638ffa)) (q (w 0x5244f64abf813a 0x359e0a687869acb 0x346e23180871a35 0x2082186c30d02f9) (w 0xf446b4c78908e2 0x11c43fd4d6b90ba 0x1dec23887669adb 0x1d9e28a8d6907a6)))) (q (q (q (w 0x35a65a681f91549 0x1e6e3cd847110c5 0x208a3c2cd6d0f09 0x31926b6c7a50992) (w 0x1e6a632c515096e 0x35be6328767096e 0x1edc411804716e9 0x142c6b585149ae3)) (q (w 0x35ce6a288229ad7 0x35164118d450c39 0x1ea5bacb750f45 0x35d60888117085a) (w 0x33326bbc4190d35 0x27846144ccd8a52 0x1d9c6b78773107a 0x358e6b1883c8ecf))) (q (q (w 0x35be3fe80dd1079 0x1ed63c28d650f69 0x1726b2cb2b08a5 0xd346b24d79805e) (w 0x2b6c1c588929acb 0x22561a68b2b112a 0x162262fc17918bd 0x22044a34d7b83ce)) (q (w 0x1fba6bec54f128f 0x8940ba4c1b9836 0xf5c1ee8d769aff 0x22044e788830e8e) (w 0x11244d24d778a9e 0x1e8406987ee8893 0x3142128932934b 0x24ce04e82b9089e)))))) (q (q (q (q (q (w 0x27b64f689e30f51 0x151a6c0c58d1419 0x20aa6c1c197037a 0x169a415c79508c6) (w 0x2d4c3fd4cc19982 0x361e0778b9c9b0b 0x1d9a6c4c0111415 0x38409d4d8b8dfa)) (q (w 0x80610083aa9b1b 0x219a166c09f0599 0xa2468643ab840a 0xb7e00882de90cf) (w 0xb8a170c01105c1 0x4416e42e38022 0xc96008832485bb 0x22e2399c0110e65))) (q (q (w 0x13dc08148b98022 0x34360af8bc88207 0x24da282c50518b9 0x95c51e49378a12) (w 0xd611b8034947b 0x237a62ec0111945 0xc7c47948df8022 0x285e0088a1691e7)) (q (w 0x270a031c14900c5 0x14245eb49c389ee 0x1d5e008875697af 0x29ca370c4f70dc1) (w 0x5e42b64a738022 0x32762808c9c8adb 0x1da21cfc509073d 0x13fc6ac44f989f2)))) (q (q (q (w 0x1da600888ec8a13 0x31d2330c3230cc1 0x13dc1fa48ed89fe 0x31d629485d287eb) (w 0x325a651c3211955 0xc7c2af4c978022 0xc861908a4a8abf 0x311a01ac3070069)) (q (w 0x446764a4b8a02 0x28fe0088a3e988f 0x2b4227fc4ff0a35 0x5244e144f789ee) (w 0x270e1918bd68a37 0x289a280c50114d1 0x5241fa45038a06 0x1dde54c877687eb))) (q (q (w 0x21020fcc1f902f9 0x2a0421e4a278b1a 0x244c39c857294d3 0x2a0606b87b68ae7) (w 0x3072568c3e51891 0x163465d88c51186 0x1b2606b86c8918b 0x25ea5ebc1ff18f5)) (q (w 0x11843f84c1d8332 0xc12847ed8fda 0x214c35c831484a3 0x1ae6430883110b6) (w 0x288a63dc4b11925 0x32ae201899b111a 0x1e743e184c10d91 0x1b263e587bb0f92))))) (q (q (q (q (w 0xcca1cfc0dd073d 0x115c54347bb956a 0x2ad62608c78950f 0x2ae62018ab91305) (w 0x22f434280010321 0x9a40d280018cee 0x28fc170821503e2 0x23a4342c1cf1172)) (q (w 0x374332866711c2 0x199e0e78a168ccb 0x24b23f6c7ed0ff5 0x14ea45ec33502fe) (w 0xf9419a85cb130e 0x33ca4c3c44f08a6 0x199602380110cca 0x1ef263cc521130d))) (q (q (w 0xbc0b84ced9ace 0x1dba0b8c05f00b6 0x2fa410a415782ae 0x363e18382ea9ab3) (w 0x33b46c8c14311fd 0x365651e8b309b27 0x365e12e88730a56 0x1d3612e874d1205)) (q (w 0x23aa6ccc1431671 0x177c04e844f15c2 0x115c408880d1002 0x27463c4ae188c2) (w 0x366e07387a298f3 0x36763de81491b2e 0x1fc04e84411001 0x368628586389b3f)))) (q (q (q (w 0x20043708d0d1a85 0x24aa6d1c07f013e 0x239c5df4da58282 0x368c6d3c80307a2) (w 0x20346178da5013e 0x4f26d2c92b01da 0x3b46d28da98286 0x309c4004da59256)) (q (w 0x36964958da508c2 0x27e42ed86250959 0xbbc17a852b0056 0xb34076862590e6) (w 0x36844958da504ba 0xbc4184882c859b 0x36ae25c86e09b4b 0x25ac1df80291b49))) (q (q (w 0x36b61e881e10ffe 0xae26d7c30b19f5 0x11c44008787016e 0x36b41664db188c2) (w 0x202c00887e91b42 0x20346d58da6859b 0x9743124da79002 0x34343d18da70c4b)) (q (w 0x36b603f80ed013e 0x36ce0158b430959 0x3492482c905179d 0x178425a83dd0082) (w 0x220c4e7887f14ce 0x1fc3e989051006 0x36d63088d770f7a 0x3cc3d1851b1005)))))))) (q (q (q (q (q (q (q (w 0x28c6da851b81ce 0x1ef403f878708e2 0x201c1f1876f1b5a 0x5c26d6c78708e2) (w 0x35f44b68a01033a 0x201c1f1876f0a16 0x36b4484878708e2 0x1e8c1fa880282e3)) (q (w 0x5c24b6c0e701e6 0x1d2463941719b26 0x2d0c08b474981da 0x1e8c1858169005e) (w 0x18946d3cda71687 0x146e03f809d0a36 0x1c942f08ab31a51 0x14845038883139e))) (q (q (w 0x1ffc324889b1012 0x369c1e8808d0126 0x201c1f1876f1002 0xfd45a145e1901a) (w 0x21c435180c69567 0x2f3c1c584db095a 0xbc46d282c3002a 0x178455988031b66)) (q (w 0x20341f1876f0a36 0xf8c3b7851b0e9a 0x25b43e987490f7a 0x1dbc28d874d101a) (w 0x1f4c3a487bd07c6 0xc2c0b48cd8818f 0x10241fa84250f46 0x146e406896d1006)))) (q (q (q (w 0x17866d281db1059 0x5457b8169157d 0x146c1fe85e10586 0x1d34406896d1152) (w 0x1184400809d089e 0x1d243de80c708ae 0xf444be40c78fa6 0x1e8c18582f10056)) (q (w 0x50c63987bd0292 0x1ef40a48d9a8a37 0x146c3a4c0ed0d47 0xb346d08171018e) (w 0x1e341fa8796818f 0x213a0b8c7810efe 0x1f1c3d6883507ea 0xd1c26d833287eb))) (q (q (w 0x146e3d387c089b7 0x35da063c0c71015 0x201c1f1876f1b46 0x1ffc25886808e9b) (w 0x200c340c3d1139e 0x1e3c308874d0f2f 0xb346d0850b013e 0x281448288028e9b)) (q (w 0x28c03f87e90f7a 0x1d3606382cd0e9a 0x1fa43de8a050f2d 0x26404e880108c2) (w 0x31c166807f0e9a 0x14543248d2a8e9b 0x32f23cbc4710102 0x1e8c0b4802f1a6a))))) (q (q (q (q (w 0x1e9e28a84b10972 0x24b4034820b142d 0x11ac2378b111aa2 0x1e5c3c387a708c2) (w 0x1dbc18e8cf30082 0x34bc37e86510e2a 0x220443c875f07c6 0x1ef440180dd140a)) (q (w 0x1e5e3e988070fd2 0x5c3d3ca951a69 0x1e5a3e0c059197a 0x31c3a682cd0282) (w 0x136c5e747979b42 0x2004227845307fa 0x1e5c340845708c2 0x136e1668da10e9a))) (q (q (w 0x5243d1802f0f81 0x1dbc09e8ced0f7a 0x1e1a3a6c14307c6 0x1d3426d415782ae) (w 0x58c63944db9b42 0xef458488088e9b 0x35dc1e887ff1136 0xef63af87150a9e)) (q (w 0x143440184031761 0x1e1c04e844f07ca 0x115c23084711002 0x184443c86f1077a) (w 0xef60668029100e 0x11843cbc44f1001 0x54c3c347c188ae 0x38409f87a30132)))) (q (q (q (w 0x2a5431341538286 0x16465e81fb002e 0x1cc4620858b00ba 0x89463646279102) (w 0x9b42ee8627044e 0x153c14489471106 0x1f4c1f1876f0152 0x247424e426d900e)) (q (w 0x115c230850f1002 0x50c43c86f104da 0x3a440181490f46 0x33b43de81490f46) (w 0xef4066802102a6 0x9b669687bc8293 0xef6500819d00b5 0xb34063814909b5))) (q (q (w 0x2062063c80b1b42 0x2cbc19a8d770782 0x21e41e886e50882 0x200c531843e8293) (w 0x273c0a486e50962 0x1e3c400861110f2 0x50445f807f0132 0x5261668da10a16)) (q (w 0xc240f0896b02f9 0xc260f082f1060a 0xf74259865711f9 0xf444e783e30096) (w 0x1f041f2850c89b7 0x1fc0028d2f09b6 0x1fa4502831d01ba 0x136e43c86f10ca2)))))) (q (q (q (q (q (w 0x2e7422988bd15d5 0x11c44008787013a 0x200c340845708c2 0x1ef43af871509b6) (w 0x1ed43c044db900e 0x2782286c07f013a 0x2743c0878513c6 0x81426d462780fe)) (q (w 0x79466543098612 0x36840a4830889b7 0x22c20a4c0c7059a 0x299c10b430987a2) (w 0xc240a4421780fe 0xc260b481108293 0x9b232bcd431005 0x1a066c98d991b5e))) (q (q (w 0x50c09e8cd904d9 0x1e16131827504ee 0x1ed62308929087d 0xf94416c4df0955) (w 0xa8c03f843f0f6a 0x9b4285814f0f0a 0x1a6a458c80108c2 0x10fc19c841307ae)) (q (w 0x11842a7807f1b3e 0x2da46a348bd8b7a 0x5f2482c5d31602 0x241455484df1a6a) (w 0x5fc0c985370a3e 0x184445888bd054e 0x4f4136814f19da 0x1b9444087470286)))) (q (q (q (w 0x142c3af871510f2 0x17746be82ab0a9e 0x22c640084611106 0xaac29c8ab11af9) (w 0x1e1457582a302fe 0x24763af87150a9e 0x114c24087a702f9 0x5fc0c98539066a)) (q (w 0x9b4285814f0286 0x35f23d3cced013a 0xa9c155896d8a26 0x27448e8d3f0f4e) (w 0x153c3af87151162 0x4f40a78ced0d02 0x3684403850b0286 0x31e0a480c7059a))) (q (q (w 0x1a066c98d990d45 0x184403f88bd0f69 0x1b94440874719da 0x2004230888310f2) (w 0x9dc060811a8d47 0x50c151826304ea 0x2412060c26d19da 0x1a8c06082a71676)) (q (w 0x35f444182ab0bba 0x33b40a1880108c2 0x1d7c38a854f04da 0x200c63f87fe8183) (w 0x16241f282639012 0xcd428f84550786 0xa9c0bf85390a6e 0x25b4676809d0556))))) (q (q (q (q (w 0x1d7c37887150182 0x3a4403854f10f2 0x9c340815304da 0x31c06680290042) (w 0x3060a482cd1b42 0x196c1e583df0095 0x23432486410d8e 0x5c02c40c7800a)) (q (w 0x306060880a8293 0x2a3213ac2770231 0x26f437d427780d6 0x273c543849c859b) (w 0x365a1efc8790de2 0x1fc1ef46818c4a 0x115c65346a394ce 0x306060880e8df7))) (q (q (w 0x20346d5807f0281 0x234417547a79006 0x13fc3708243096e 0xefc0a0802b00fe) (w 0x201c2908c0705a6 0x1b86686876f1002 0x23441b984b70ca9 0x2b342c4858b05ee)) (q (w 0x195616981e70b0a 0x1e8c32a86e11011 0x20041f784610f4e 0x1956296880d1006) (w 0x31ca370c62f1375 0xac5c347a782ba 0x1a0432a47b58282 0x107c52a46558f7a)))) (q (q (q (w 0x1ef2458c409065e 0x341a32ac655117e 0x258c17a82f117ce 0x34c5b248bd83ce) (w 0x203440087a308c2 0xce46a649058d02 0x23445985150c92 0x20042308b2f0126)) (q (w 0x1c0c3728807101a 0x23419c86bc923b 0x25b659788b30126 0x1b944b6862f10c1) (w 0x145425a84b31416 0x1af2430c8790e06 0x22cc049808d06ae 0x1b94430884f165e))) (q (q (w 0x1c0c28a84b50966 0x18bc418486190f2 0x24ac5e58a0b10c2 0x1cfc5b14831823a) (w 0x24741f785211022 0x203440088091b5e 0x1a040608831100e 0x24ac48e88788e7f)) (q (w 0x8cc10e4831823a 0x2f9c596817d1062 0x304482873f03ce 0x200c340852d0caa) (w 0x5c463c87b28d03 0x1a8c22b847101a6 0x1c5439d86e1139e 0x1f4c3af83f510ae))))))) (q (q (q (q (q (q (w 0x25f20b8c11d1256 0x1e1a1fac37306f2 0x1cec4c386e1813a 0x1bb422b84710e2e) (w 0xfd424f88470dde 0x202429084b901a6 0x22f4403880d0f46 0x31e43d743f58a5a)) (q (w 0x34c3bf87ad0f66 0x273c351845708e2 0x1d7c38a873b1a86 0x30429688bd07ea) (w 0x24821fac6810caa 0x47449586819416 0x1e1c3088ae08e7f 0x1cec39f84711242))) (q (q (w 0x474060892b0ebe 0x31e43c346558caa 0x1cfe403880d1012 0x30449a896b1875) (w 0xfd432a81e1165a 0x11c4570878687eb 0xfd43178d968cab 0x16dc10e43f58182)) (q (w 0xfd61fa88028b6f 0x20223bfc3ef19dd 0x1eb6403880d062a 0x18bc6ca47b3866a) (w 0x97417a81e30a56 0x211e00887e89063 0x1e943df87a70f11 0x2b544b687be8f13)))) (q (q (q (w 0x2186505881090af 0x22f63f48a050f79 0x2ec4313c09f0c4d 0x10fa48ec471120b) (w 0x2cbc427844118ee 0x213c03f8bb0909f 0x21e44e786e5096a 0x1f424c3c80108c2)) (q (w 0x1ff403f809f140a 0x26224f0c62f1762 0x282c4f048b19162 0x30443c8651123a) (w 0x24761fa8847130e 0x1f3418a88a710ad 0x31c18e49878f92 0x19444b687f9018f))) (q (q (w 0x12d425988790dca 0x5fc5c747f9939e 0x1fe43e6898710ae 0x12cc43c86e5040a) (w 0x1fca3fcc9cf096a 0x5043fc87c7018e 0x12cc25a884f00fe 0x21e44e786510dca)) (q (w 0x1e4a063c461040a 0x20023f9c7c90f4e 0x1fc45e40c7818e 0x5fc3d983c08ff3) (w 0x22fc3fc88b115d6 0x24741fa8847018e 0x1d663ac8c64818f 0x1ece40084611136))))) (q (q (q (q (w 0x27443084710f0d 0x28c43d9889b1162 0x247406381e512c6 0xfd4060852d108e) (w 0x1f443a18d62818f 0x202428187bc8f67 0x216c51f87d08a07 0x295c34080c08ff3)) (q (w 0x274c3f987ae8d03 0x40c1ef80dd0f12 0x35423c4c8790de2 0x1f446b18a0500d2) (w 0x194c43c86510ff2 0x362440847f38c56 0x1e22427c4610ff3 0x1f041f289d5137a))) (q (q (w 0x4443c86510c4e 0x1fe440884b708e2 0x18bc3f4884f1002 0x25fa3c4c3f50182) (w 0x194431383df01ba 0x200423884b710f2 0x295c3f48a0b08c2 0x304317881107ea)) (q (w 0x213e5188bee8ff3 0x1d6242bc89b03ca 0x8cc68948bd8022 0x16de0f285b6923b) (w 0x1e6c06e84b70d45 0x200445f8d3f0f02 0x4445e846108e2 0x226c0f28a3110ae)))) (q (q (q (w 0x2474464862f02fa 0x30406387890ff2 0x64c10d40c787ea 0x31c40142338466) (w 0xfd60158bbe818f 0xcec4734781983e 0x312425683e514d2 0x2cdc55b87a30962)) (q (w 0x1484495878105ee 0x1e06400880d1012 0x8cc39e81c71751 0xf940be83730b8a) (w 0x31241838303095a 0x2cdc55b87a30962 0x14843c0891b05ee 0x2b42119c80d1012))) (q (q (w 0x273c57a87a30962 0x22fc49547819412 0xc0c48e817c8f13 0xbdc59b87a3060e) (w 0x1e0411987891236 0x201c06088090a42 0xe3c5df4233901a 0x31c63882328f03)) (q (w 0xa9a119c80d0bbe 0x1cf405b871712ae 0x202429085c515ea 0xf9463880b7900e) (w 0x274229844f066a 0x118423888010f0e 0x20442ef823308ae 0x2efa119c0c7101a)))))) (q (q (q (q (q (w 0xfd4178473d8f6a 0x304317823287eb 0x14841c788088467 0x12ac25683e515ea) (w 0x1e262ef89cf0962 0x1cec40688110caa 0x195652b88070ebe 0x19523dac38f095d)) (q (w 0x201a32ac0c70466 0x20443f480110f12 0xcd42db80b68f13 0x2743e0845307ca) (w 0x118423888010f0e 0x20442ef878908ae 0x8cc32a852d101a 0x2de060862f018e))) (q (q (w 0x1b9421e8a6d11cd 0x2004230823390f2 0xe2c427465594ae 0x1ffa3c4c0110056) (w 0x1e2411947f994da 0x19540608d971002 0x100c6cb880108c2 0x2dc25584ad07ca)) (q (w 0x13645234233818e 0x1ed404f850d0a56 0x19444008403089e 0x21e422b846108e2) (w 0x31c05b8d97139e 0x211a063c2330962 0x18bc05b80c71b2e 0x85c22740b78182)))) (q (q (q (w 0x115c23084710a36 0x24ac4dd87d3139e 0x31e06680ed01ce 0x102c3de81711005) (w 0x30407680e7018e 0x189c40040c7816e 0x5c623084710f82 0x118423889051001)) (q (w 0x295c43c865119f2 0xddc3a740c7818e 0x994300830107d6 0x177c46989f5093e) (w 0x2044404817d0f46 0x236c403880d1006 0x21ac37f88f90dfa 0x231c4dd85150e02))) (q (q (w 0x33401380e7123a 0x85e06080c7016e 0x115c5e586e1089d 0x200a119c21708e2) (w 0x19a43de8db10d46 0x39c48e88c71376 0x8cc205802701da 0x31c05b80cd042e)) (q (w 0x282c35c42178182 0x85c40183bf108e 0x31c110817f0052 0x1f0a119c0b7004e) (w 0x19ac423812f10c2 0x27c04e87670e0e 0x8cc34f88b100fe 0x31c5188217019a))))) (q (q (q (q (w 0x8ce06080b7004e 0x189c04e86631b15 0x11c4400869f1162 0x9c518823308c2) (w 0x85c06080c7016e 0x204426487a2818f 0x3a442389cf042f 0x1cfa132c0f30467)) (q (w 0x115c3af87150e76 0x211c230880108e2 0x2dc06380f304ca 0x31e05b852d12ba) (w 0x31a132c69f1161 0x2cc2063c0c10c5e 0x27e401389eb0c5e 0x31c05b80c104ba))) (q (q (w 0x3843d9440b8a56 0x1eba286c9bb10a6 0x143228dcc1b0cce 0x19ac50585bd0c5e) (w 0x1f4c40189cf0c56 0x1956400846114ae 0x9c518869f0eb1 0x118432a862f108e)) (q (w 0x2dc06088031002 0x146a32ac40b018e 0x27c47580e10486 0x200a28dc7d3019a) (w 0x1ff2331c40b0d02 0x12e428d862f0fe6 0x19ac31383df096e 0x2dc06680c10c56)))) (q (q (q (w 0x200c52b850b0caa 0x11ac238840b0fa6 0x20f228dc66308de 0x1dcc430869f1852) (w 0x198e44089cf0dfa 0x199e0be8d3f0f35 0x189c40184b707bd 0x11c4333862b0cd6)) (q (w 0x28c446388470cc6 0x2dc0668027123a 0x31c28d862f0caa 0x8ca1efc40b0182) (w 0x102c400862f08c2 0x8ce06080b707be 0x304119862f1571 0x8ce063852b07be))) (q (q (w 0xc5c0bc80bf1605 0x9c07389071276 0xf7e12e862f0052 0x18ac4e7866b0a19) (w 0x161c2ce88031416 0x20042308029004e 0x2dc1ef8a570fa6 0x31c11980c10b7a)) (q (w 0x189c2e888ea8817 0x2574315866b02e2 0x1674401886108e2 0x295c01480270b0e) (w 0x8cc060840b07be 0x2d120b8c0b7018e 0x5c4205c029004e 0x5c611980c1016e)))))))))) (q (q (q (q (w 0x35b42538a6d15ad 0x1d7c4e788ef0962 0x143644d880108c2 0xcbc213895f1445) (w 0x143420184a709ea 0x3a42c3859d0b3e 0xf7c52b8029004e 0x8cc06080b70a16)) (q (w 0x8cc2058171018e 0x24aa05bc0c1016e 0x292c3df40c79b52 0x12dc28441718f92) (w 0x1ef440688031022 0x1d7c50388ef1226 0x8ce40084610c5e 0x2dc0638da90182))) (q (q (w 0x142c621814e87bf 0xafc3c282a489eb 0x1741de84f5165a 0x50c458802f171a) (w 0x274136850b029e 0x3041ef8da919da 0x54c05b42a5816e 0x24ac11943bd854a)) (q (w 0x33b404e82648467 0x30415283bd0466 0x23546ce4233816e 0x176a132c26d04ba) (w 0xa96401852b0a06 0x10f428285551859 0x149c3fc87ff0a6a 0x1c3c15285711136)))) (q (q (q (w 0x4d404680930c8e 0x200c3de874301ba 0x1c5447785bd0fd2 0x1b54315866b0ebe) (w 0x201c40084610ec2 0xf941df8988854b 0x12dc4f8849d06e6 0x1ef406e83bd9242)) (q (w 0x281c48987e91006 0x33b406082a5013a 0x1f4c13280b71b52 0x8cc05b80c71b52) (w 0x3041de8802818f 0x33b406682a5013a 0x2dc3a48a071226 0x31c0a9892b0fa6))) (q (q (w 0x36a2063c0b70466 0x31ec468423382a6 0x101c1fa8c4905ee 0xe1453d426585a6) (w 0x5f2152c48110e2 0x95c1528af71a62 0x2034132809d11d6 0x53c495802f1a76)) (q (w 0x9b40a18ced0a16 0x22d43fc42658466 0xbe464942a5866a 0x6bc2aa82bb1992) (w 0x1d1c2ef89cd0c02 0x2bb99ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,26910801926),(8,516155),(9,2176963526717732093958),(14,299606879753503323454850826265),(26,8892389092256384262289),(49,4612122900030191558685),(57,1135043461982617789),(58,136355885326525),(91,74961887142606173998137376),(95,102816753819818),(96,9150666050926625431646),(99,614087780763781128062317109342),(128,86744375574962615928217629),(129,12765583798204147130397),(164,905311496300535948),(167,123155906691105),(169,824246153385877537),(171,83572548182049),(184,856725236946700783730016108570),(186,222104838832168),(193,3800263492206267260946),(194,13208413748962376736809),(206,126455515504777),(208,95),(232,2140029502325308669958),(234,102816082665617),(236,1139539913509036205),(244,9298240006267967193133),(250,98967926169768),(252,130304208887976),(256,138554573168781),(257,1044962122311082153),(260,3288653839),(267,138548934877277),(281,100615985045537),(286,131953275027600),(287,15772016806),(296,2140065535520911015942),(304,76473487157030168680571050),(305,104580717454789894455574554),(306,329431550926657997053077567442000238329889),(310,86871888371745),(314,66497856869826268782346380),(315,34457559077345613054541847),(316,134702188298408),(319,76171477315281164491440278),(320,544757696257672149703024877708),(338,126458535788615),(348,968375087236792473),(349,37271770838350285558041670778535120925326087471128),(358,62565305775826626180014102),(359,1008919578712080442),(360,1116995524341653656),(366,1414163272303001642),(367,1414163272303001626),(368,1414163272302936090),(369,1414162721943142426),(388,56825306493165181198278796),(390,1139514621117661341),(393,623995531137845708197954027668),(394,34760565381074805980643366),(396,15772025007),(397,1094503917571063974),(398,10551947470165694996494),(400,11437373169657520209951),(402,1751934893287653406),(405,220457719136328),(423,73450914556265487358607560),(425,76171477315281164759933111),(438,1094502817254269082),(439,71334740847996841953042572),(445,3911088088881178435656),(447,1139539913509298381),(463,27505977261052074471448593),(469,131951059410991),(506,8929210537654179291290),(517,132506923163803),(529,133605831123122),(532,133605831155925),(536,73752592536779443454320793),(546,119311441748175),(548,119310837670039),(578,123709622419609),(582,1117015867454570701),(588,111829881506892948152139803),(594,129207382008015),(606,28110882955774699495374854),(614,37480131907821365445066780),(621,129207784661167),(630,8265136760399987286172),(631,1135030266232520860),(632,1094495120471548054),(635,4612208489316584243260),(636,7140032177226189398194071995605024),(637,1914089222441615402),(638,1010267275345448851108805279782),(639,34760233285634986286137366),(640,856689267197407851383156326406),(642,100949106358957323512569887),(643,123623216985053249566662670),(674,1040455772025569454),(677,1040455773099507878),(685,37783396483989687744757812),(687,11437526291494759424041),(688,8338468814851498491950),(693,616567892894588971334980010152),(694,623996742166819330510323900585),(697,8458074324795659913752771180585042),(716,14020088496555383291949),(720,4243174508307478405146),(724,224308023345251),(731,138554237534383),(732,16173883409),(740,1544798451580682290),(748,1013431426757615773),(749,1094498968896454834),(752,1139513522344231066),(760,1139544311555875029),(763,9298262511619103187123),(773,9298253512116429856951),(774,75264598406563314047271062),(777,111225787617547597250011184),(783,9150688574425945243852),(786,76473524244190692732493978),(788,73450729886136926427553966),(789,28991799358),(797,26105495558),(798,13651153631026661179442),(799,26373931014),(800,26642366470),(801,213308745809960),(802,34456525915544702910005266),(803,27179237382),(804,27447672838),(805,224853617901608),(806,1896072624640409638),(807,3481969),(808,3514655),(809,3547451),(811,119857237205085),(814,3547417),(815,3350811),(816,6288294709540321106910483858055195),(818,18943669410329915909079727572120764447),(820,842273747646120104),(821,3547423),(826,3318049),(827,216057524879400),(828,218256548134952),(829,220455571390504),(830,216059672625224),(831,3187043),(833,3186983),(834,28685337200330487703264352724762619071974321897486),(836,3350823),(837,2140056525022651834408),(840,3023159),(841,20334755902),(842,3547439),(844,168778524885032),(845,7626493056676983223126425174900808),(847,1695899),(851,3547447),(854,1751932692720738310),(855,423371354281492506),(856,32644945066126123295170586),(857,309513421755069538678564274207),(858,13872496542762679066649),(859,3187015),(861,3252579),(862,378344154972962822),(863,222108463186019),(864,3285347),(865,222656742391880),(866,10551929453568162258970),(867,224306009833544),(868,4868357726708106529163214493966366),(870,3763487111394866905094),(871,12618009843415447429145),(872,3911061066183835009030),(873,2842959),(874,3481935),(875,3514703),(876,3187027),(878,3383639),(882,3514711),(884,73752592532275843088703636),(885,2842911),(888,3514715),(890,1085496717980950733),(893,118211593576471),(897,3514721),(898,8302030241399372595358),(900,133056746512539),(901,396364600662482975),(902,1824024375511933004),(906,3449191),(907,3481959),(908,1080983771161567322),(913,3383659),(914,3416427),(915,3481963),(918,940872213068901052624216424520),(919,225331384312137681361747558431),(921,11585118278274758623261),(922,1139539913509134509),(923,13825605729),(924,3416435),(925,3449203),(926,599229175598796691293556957338),(930,63145794036037720617211347521329856569),(932,102814739865633),(933,299616551934922590019721297952),(934,824246153319227537),(935,36573880323514957748928556),(936,4206118886174890352646),(938,37783101309054663417905212),(939,423371354281426970),(941,981863891188064346),(942,25569247294),(943,28186492990),(944,28454928446),(945,34760417753075723381891134),(946,86441553801710807428620317),(947,58491143595840572172175143682689450016),(948,777500098112323837167787278395),(949,1080977170870960158),(950,102816082665626),(952,131956429406352),(954,1080987069696835680),(955,7707895048851962056212470370631696),(959,111829881547431942942285874),(960,8929282597998741119130),(961,963870386016215063),(962,73146875081709490449162273),(965,126034464712438064106168349),(967,1117015867252736089),(968,9150621011629736509529),(971,118761349890134),(972,9298212923638247186507),(979,824246153520562329),(982,73148646198791157179727910),(989,8523368657785053659340),(992,945838393240854617),(1004,3468267135425726201894),(1014,9150593984536695742522),(1020,126458200178759),(1045,8855401009271242760281),(1046,1139531116342124698),(1047,9150666051479267565734),(1048,614091710621456779331247661210),(1059,1523775),(1061,931005871798913197877985361976),(1070,9150666047626010296409),(1074,1094495120471548102),(1075,711652309847171095),(1076,118761685925959),(1077,3449209),(1078,8264979067335235330075),(1079,1094503917638443206),(1080,119311441690777),(1081,1094503914618151066),(1082,13872496542763753201752),(1083,2892063),(1084,28723363902),(1085,23287545918),(1086,213858702843927),(1087,3468267126628559273998),(1088,27716730942),(1089,36574286196931022201487422),(1090,36573843357957120254591001),(1091,9150404784419448447030),(1092,4464634535077439062072),(1093,118209782218911),(1094,123709622509772),(1095,2535600816706162270679768838406176),(1096,13893189703),(1097,127008023109834),(1098,74962330121229603585056975),(1099,1094495670428688586),(1100,1794255),(1101,1925327),(1102,15772278989),(1103,129205167055014),(1104,91277699689437103546294314),(1105,1094478076094898346),(1106,2482463),(1107,1695815),(1108,9664602209),(1109,111613048217770),(1110,10603716663),(1111,12215107647),(1112,8929260079450915717270),(1113,12618090910408166268998),(1115,1040440377856114857),(1116,11142315338119512449038),(1117,123705729663121),(1119,118209782210714),(1120,133605831188693),(1121,14020088512500382261301),(1122,4237642543515028428393852329292736487647207468),(1123,132502896615594),(1125,10551974489564368805902),(1126,88521223381088),(1127,121504357154906),(1128,103914385932346),(1129,14020088512500852293692),(1130,1139513522008596634),(1131,118208238706841),(1132,3449143),(1134,13872496542763753201720),(1135,232760536037143348928926007322),(1136,3416379),(1137,2580767),(1138,3121499),(1140,3481903),(1141,1035928531555958934),(1142,846782120068758970748452913158),(1143,3449175),(1144,1099011914909573335),(1145,3800452647788931833870),(1146,1040432131183337622),(1147,9150593984536427307062),(1148,3416445),(1149,4427475311459307946008),(1150,213310893555784),(1151,12550668447),(1152,10738720826),(1153,1094477526070509718),(1155,12617998514),(1156,12550660246),(1157,12215238719),(1158,1062978718233223343),(1159,18136064257745605194104854),(1160,1094504467595583658),(1161,3416411),(1162,27506309415048039130251290),(1163,990912328102273181),(1164,15503909071),(1165,103366643802266),(1166,132503433502889),(1167,224855966605335),(1168,1974396),(1169,127005875364010),(1170,8929260079443331440723),(1171,15100354663),(1172,133055537406035),(1173,11678236735),(1174,13208413754460270542886),(1175,8929278060856559296542),(1176,8634085096041432768608),(1177,65289927187904618030137497),(1178,12550799535),(1179,23878056036510077672480790),(1180,1135030266030686301),(1181,129206173802669),(1182,10551929453568162258958),(1183,120410080493651),(1184,792727553399988360),(1185,3121515),(1186,1094477526070542490),(1187,4464580491881910616120),(1188,102816753819802),(1189,123705729695889),(1190,234211372563578886),(1191,32340684347767820887670790),(1192,13208332681418425950255),(1193,9298275992726473170974),(1194,91277847263391892178780174),(1195,1612380482732572742),(1196,3121467),(1197,14020088509751603503133),(1198,15772434587),(1199,15772377295),(1200,1135028616763613340),(1202,129205167063215),(1203,128658296430691),(1204,12685009069),(1205,11745444009),(1207,109411771653779054783848495),(1208,3948026603128125538351),(1209,186372858675272),(1210,11437733460926311882774),(1211,14020088508102268911676),(1212,120960977551519),(1213,9150666051479267508390),(1214,1654862),(1216,136349642858551),(1217,14765744338),(1218,13893197914),(1220,1035946125889749142),(1221,2072688),(1222,129207314825403),(1223,1058469622188712090),(1224,15101182096),(1225,972895730905194646),(1226,1013428127551529110),(1227,1094495120404332698),(1228,1013431426891849943),(1229,1058469622188753101),(1230,85770296074299),(1231,995413729243398294),(1232,1040432130981437511),(1233,123709890486426),(1234,8043618171433854951451),(1235,1843324),(1236,123703179255923),(1237,96768500048008),(1238,9664602191),(1239,118211594494102),(1240,16107307087),(1241,102261762416683),(1242,121510196502728),(1243,123709890977992),(1244,123703447691379),(1246,1695819),(1247,1013430326775750810),(1248,995408229403074696),(1249,355810211233259542),(1250,28454928443),(1251,1094498968359362743),(1252,124807925784691),(1253,2535581007247460636867288379924506),(1254,37783396492988639521259576),(1255,3579091739248066805792),(1256,3468402267056396288026),(1257,3948017612972844769342),(1259,27506161805062804009533446),(1260,1135037413930541228),(1261,7505387856700126030729720984199195),(1262,13356005721448725102666),(1263,896304296978686092),(1265,10551947470165694996502),(1266,3357699280217553043462),(1267,104576031414278396255133725),(1268,1400910),(1270,708167594684214036332414230550),(1271,1040449725517127830),(1272,12765709902292852490266),(1273,1013413832088191132),(1275,87421443293329),(1276,1099011914909311159),(1277,13355924648408021327914),(1278,106389936675054052161355801),(1279,87971467501704),(1280,126455716888743),(1281,309517654766501283884396142621),(1282,28413114347620815381717014),(1283,27918057534),(1284,37782510954694209008042013),(1285,4612122917624927993888),(1286,4612208495364099768382),(1287,1855551773738893372),(1288,113812004290735),(1289,129204025581643),(1290,113812071473322),(1291,423370803921633306),(1292,1008893738108059706),(1293,3468267139824309649430),(1294,36573474423075646063656985),(1295,1013430876934185105),(1296,3210111814629971255314),(1297,8486475169637500305608),(1298,8486331036855090659496),(1299,8634085101539662078048),(1300,623996742240588306150480822446),(1301,931043344219167655751412547668),(1302,104576695564619044209549341),(1303,13208413754460270772294),(1304,132502896590993),(1305,1040455771153162409),(1306,1121523315976364201),(1307,1121529913046130869),(1308,297140974715081602774772285492),(1309,8560329705974331457736),(1310,8966135536155247419546),(1311,94904624852840169098043423),(1312,1080992019110232231),(1313,12765561280205473407007),(1314,896342341883292443312474710090),(1315,9298276039463033012434),(1316,120410617757883),(1317,12765628834750780792858),(1318,69521536631065378811396296),(1319,15839617250),(1320,12765845008632473411666),(1321,86441110967250403264249873),(1323,12483674175),(1324,66498742218954119836795020),(1325,477437642238214150),(1326,22750052358),(1327,8458366497383650343857979038072858),(1328,1089995916675768490),(1330,120960976576539),(1331,3468267126628559306774),(1333,37783211930970660580843549),(1334,126458199138375),(1335,119861331779735),(1336,492728548786953075409384194062),(1337,7708172398800109287982643586490397),(1338,9298240006267967611082),(1339,76171292834334579537576138),(1340,9298240006267967471818),(1341,986399382491603098),(1342,225331384385924658206408327174),(1343,198467486580808),(1344,9297861642867312123931),(1345,123709487833241),(1346,37783101318056363772248104),(1348,12765709898993713274909),(1349,3039579),(1350,34457559077345613054541842),(1351,104576031423286146071412815),(1352,931039717331005828323848421448),(1353,972895731106177177),(1354,139103053611165),(1355,12766097270135124099163),(1356,114852565094406983399596124),(1357,8929206035155875692742),(1358,8966203116541158547657),(1359,9187573052624927908041),(1360,968386083359547545),(1361,76171477315286115515269330),(1362,1094504467595583690),(1363,972895730301067417),(1364,1139544311555612853),(1365,6937420966373282454330931436748870),(1366,129207382007962),(1367,129207382007965),(1368,118207567044679),(1370,114852565094406981922807837),(1373,129207382007995),(1374,70124486732194071539032209),(1376,129207784669403),(1377,127008761258150),(1378,133606502392039),(1379,8929066404873313271962),(1380,1089973926376063130),(1381,103366643761309),(1382,129205234262173),(1383,8929282601297611768013),(1385,1845914700889494800027447644577810),(1388,1013430876867133593),(1389,8929264583050610270409),(1390,133603280773303),(1391,118761684885527),(1393,1094477526137757862),(1394,139100906021032),(1395,121510733349021),(1396,8560329705972183711912),(1397,1089973376687325334),(1398,12618090908207934595091),(1399,136903762043084),(1400,136903761952921),(1401,8929215044004330766538),(1402,4280162592940142247998),(1403,65288746528717261354746001),(1404,87971601760283),(1405,1094478076094898330),(1406,1121529911972421813),(1407,6494033124652764766344),(1408,9003105606939157643476),(1410,87421711761553),(1411,13893156939),(1413,6937391252185562137352696987500616),(1414,127007486197961),(1415,59485062437019035034756677438475403335),(1416,25995004526041467670028294),(1417,2877899250978227609606),(1418,36272091640008665385730100),(1419,121510599155912),(1420,127006881923177),(1421,15975290227836303171606),(1422,7707625170669437038695704552898632),(1423,63140865398124028405534714427599429704),(1424,7707625170669437061222499319775321),(1425,13624410271),(1426,103916332564659),(1427,129207314800733),(1428,133055538471123),(1429,9150666051479267909830),(1430,842273747780321437),(1431,12618090910408166268950),(1432,9298276039463032750258),(1433,27808651550416138681237526),(1434,972895731106570441),(1436,100616052662425),(1438,37783396502006285545832488),(1439,104575551798932480008347677),(1440,74962367014719950362837190),(1443,1013428126947156118),(1444,1080987069697146934),(1445,74960116147105199498666038),(1446,1094503917571096746),(1447,14020088505352482938909),(1448,129205167079578),(1449,554653358258817627955743113248),(1450,103916399558813),(1451,1842004685268148230),(1452,14020088496554242416693),(1453,1824007878944710662),(1454,123709890822301),(1455,851283146058317978),(1456,102816485294234),(1458,284755528844466903997535723546),(1459,1094503917571219669),(1461,126456052441258),(1462,1044962122311000233),(1463,123707608785053),(1464,1121529913046163637),(1465,1040428282691272873),(1466,86443951896458636470509582),(1467,1040448076048335047),(1468,8523382168583801094294),(1469,1896072624640639014),(1470,1121523865061097589),(1471,4685796227187585439156907138277398),(1472,3468267135425726201870),(1473,1135011021960126620),(1474,6899906535768877908119),(1476,1094498968359354550),(1477,11745411227),(1478,1695915),(1480,14020088509751536091181),(1481,1094498968963571890),(1482,1094498968963571893),(1483,50179614501320403205255507223513284614),(1484,8966135553749580988598),(1485,1089973926376104090),(1486,1094495120403939478),(1487,1040432681274695830),(1488,118211393011887),(1489,9298226489421435928732),(1490,1135039063399309484),(1491,14698152095),(1493,1040449725651321031),(1494,8523413693780991590574),(1495,1666447868322136114),(1497,111829918476942290041921591),(1498,1878064824006098994),(1499,418880949665808390),(1500,11437499272096421175334),(1501,76171182131347188388020378),(1502,1040450275608436886),(1503,8929210537655118815386),(1504,133055739773139),(1505,8486511180284925698087),(1506,11585118260682304167978),(1507,3763379007409476485126),(1508,10738720925),(1510,129207784546474),(1511,13825351777),(1512,15034073201),(1513,927828394320977935),(1514,15033311311),(1515,76171182140359338062487722),(1516,16106922063),(1517,12617969311018801094687),(1518,16107962574),(1519,1080987066475077662),(1520,1080987069696950302),(1521,842261101920100502),(1522,106390084249006641569333277),(1523,1085496717980573866),(1524,113260301246479),(1525,20065697798),(1526,986391134678106271),(1528,103366643761311),(1529,9298262516566905512115),(1530,133055739805907),(1531,213862662881379),(1532,121510666354899),(1533,15033565297),(1534,15033032721),(1535,101716571013289),(1536,1974368),(1537,13892837526),(1538,127008760971335),(1540,15034073105),(1541,15034073232),(1542,6899906535768945041562),(1543,10671579194),(1544,2039904),(1545,1094503917638443174),(1546,123705729687702),(1547,12483739711),(1548,123701299994653),(1550,74962256293718160435437736),(1552,16107815009),(1553,16711942350),(1554,1843312),(1555,118210050842783),(1557,8486321992267675230262),(1558,27506272503543844001349638),(1559,16107307105),(1560,102815075917981),(1561,124258908258418),(1562,2072672),(1563,102816552321087),(1564,7969961829223346978968),(1566,132503232192687),(1567,120960977551517),(1568,13577348635934797389872),(1570,711647912471945246),(1571,11585037196439035723823),(1572,990912328639144093),(1573,13355929156955920621615),(1574,9298140884736309698590),(1575,1094503917571219657),(1576,1121523315976298665),(1577,8892393620045737361580),(1578,614090803558139179633424580776),(1579,132501755133982),(1580,6863017556719449718934),(1581,8892398125847945208020),(1582,708167594684214036332414230542),(1583,8929264565456276480169),(1584,120406858768467),(1585,13208386729564038815782),(1587,725166961718075489),(1588,13356577678601401155626),(1589,11812593819),(1590,2103172047373022330904),(1591,85768416796697),(1592,129208053096635),(1594,1099011915513651410),(1598,846818694760842776950768074774),(1600,102816284008621),(1601,1035943376841785430),(1602,1837530776011923528),(1603,103367622207080622914215958),(1604,1878064824006230066),(1605,9298240006267967250602),(1606,1040432681274720431),(1607,8523238036351483216022),(1608,8523413693231168676009),(1609,37783396492988639789695036),(1610,4929066278123741773621262914387994),(1611,11437499272096421175318),(1612,842274846889312426),(1613,66498483964537087903039633),(1614,3357663246472329019406),(1615,133605361377451),(1616,981870484633411611),(1617,11437373169657520111647),(1618,8265123242997524987979),(1619,118761685925911),(1620,711654509138894875),(1621,601709891971112877298493800648),(1622,1139544311555645621),(1623,93694038682141518159069203),(1624,1819518574713471015),(1625,8265069139324829949967),(1626,41875225666782005104206695762565955729),(1627,10603716655),(1628,1080965627274182828),(1629,109412398870107956040917039),(1630,8855220876284485836940),(1631,1099011913835569335),(1632,9298240007368015610001),(1633,1824026575072108616),(1634,37783101318059113356623912),(1635,134702725243035),(1636,1837537373954220104),(1638,76171477315286115515064503),(1639,222109000056931),(1640,1693419988130136137),(1641,10847144907794660253719),(1642,15089702393262884872232),(1643,1842038771873669164),(1645,1914089222441812010),(1646,37783101309056862575353898),(1647,1080981564823355471),(1648,63145347823023719496319548222385512474),(1649,3911169165217732329512),(1650,1823983689688825871),(1651,7896026205551489368087),(1652,10588710347877613125646),(1653,104576031414278396255363103),(1654,86871619936289),(1656,103916131229862),(1657,86441553765684210439553055),(1658,27716730939),(1659,1630416871810228266),(1660,9298140851200600817696),(1661,103366643802269),(1662,9298001285247925452954),(1663,8117414163180929892500),(1664,14020088509750865256508),(1665,1080992560543703119),(1666,108202661326189092844003375),(1668,62266099888711475753386006),(1669,83569393999959),(1670,10671595665),(1671,539804121420258869233504993312),(1672,708130115142863273691581767702),(1673,100617126535337),(1674,100617059377297),(1675,1967626492090249233019706968113183),(1676,12618469225971206258775),(1677,240188780735823985785763520537),(1678,104576695519583047935803407),(1679,806196014372839450),(1680,8633724794875492786192),(1681,8043744286519219970071),(1682,27506161791550353108590598),(1683,8966158054153451397289),(1687,3579091738697572794394),(1689,103366643785882),(1691,761196308224680076),(1692,5571340082713876422706),(1693,66196547657538609962229900),(1694,55617266144289887205113992),(1696,1837537373954220111),(1698,940910601039015841510602686524),(1699,65289853400915678606860438),(1700,75263491412736369298186390),(1701,111829881506892948957519927),(1703,9298212975316300472413),(1705,16107962447),(1706,104576031436796394391986205),(1707,120409074057386),(1708,91281500151065700165042214),(1709,65289410746625098329038998),(1710,108203104088588605979025455),(1711,931005871798895159290219675704),(1712,74962256293718160368320680),(1713,708177872841491411418101317646),(1714,74962256293718162583183510),(1715,83569393541151),(1716,1094503917571096749),(1717,7140022271288023457882377219178528),(1719,9298140900131283918875),(1720,47525012526609311545001972842673471519),(1721,9298240005716868702286),(1722,56826155070416369027842188),(1723,20605488388512722794067303033911885856),(1724,96767761948817),(1725,129207784521915),(1726,36574175471425635465281592),(1727,14905478146905801613352),(1728,37783212016547850399481918),(1729,1040455771018895529),(1730,614085966194320428728758779936),(1731,1094495120403980438),(1734,87971601817750),(1735,6899884019420209848474),(1736,12550660129),(1739,76171477315283363783172250),(1748,10671570977),(1749,284755528844466903997535723542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa415d882d1021 0x2bb4049863f0c92 0x101c23082a50882 0x20343af88ef1002) (w 0x27447542bb8fd2 0x2a414487bd0576 0xbc69d892b100e 0x1e14136814319da)) (q (w 0x31c119814f04ca 0x291a132c0b70a16 0x12bc26f838f0a56 0xa9421e42bb8956) (w 0x1184400875f11de 0xaec1f284031002 0x33b40a1802f1a76 0x994136850b029e))) (q (q (w 0x2dc06382331256 0x31c119826d01d2 0x14844fd40c7816e 0x99646084ea8467) (w 0x8d413681431af1 0x36a4285814f054b 0xaee06080c7016e 0xef63d181550edd)) (q (w 0x17944f883950e9d 0x22244a389130bce 0x8d463543df940e 0xaec0a9814f09eb) (w 0x30406380b70a16 0x31e11a8d78816f 0xbd20a9c0b7101d 0x8843e942bb83c2)))) (q (q (q (w 0x46603d81188a07 0x2efa284c69f117d 0x3cc256450d81e6 0x28cc62f451b870a) (w 0x189e1f2863c8b3b 0x224a32ac38b0a19 0x219c6734663871a 0x291c4da8a748ccf)) (q (w 0x3bc55646819182 0x1aa65d588648d47 0x1f235cc1e116d5 0x1f606180c904fa) (w 0x20f2061c9810fa9 0x1b8642d88231496 0xe42380ca811079 0x21ec52543918746))) (q (q (w 0x20442c68a028e7f 0x1e8c40188090ffe 0x1f223a1c1a11016 0x1d663e187bf13a6) (w 0x1dce0d080dd0939 0x1e8c3c381450f79 0x35c17e88de828b 0x25da3c2c3790342)) (q (w 0x1d4c2bd8a4b05b2 0x21e444087270de2 0x6842c68011138a 0x20e467587ca8f13) (w 0x1ece1e887f08f37 0x6840088d1f1929 0xe9c46084f28f6b 0x13aa3f9cac50a52))))) (q (q (q (q (w 0x274a3fec32d065e 0x34343b7484f87ca 0x18dc27787ff17fa 0xf4c582876e90af) (w 0x624349821490c3 0xe9c13246938342 0x1cfa132cac50a52 0x1ffc3de880901ba)) (q (w 0x1cfe0d080110962 0xf943de887b0ee5 0x12c439f82651446 0x18dc42b87fd0022) (w 0x1b8239fc8030342 0x292c404485790f6 0x44433ca071226 0xde43c448b58342))) (q (q (w 0x1ffc40588090f13 0x1ffa45ec4b10e7e 0x22f440148b5916a 0x236e38c88329193) (w 0x237e17e80d70f69 0x2102473c7730eb1 0xf4441949059a06 0x25b639f880a92c7)) (q (w 0x25fe25888df0f45 0x23f44c3cbf70309 0x201c5ae8355167a 0x16542f28ac50faa) (w 0x12c430e861b0b16 0x281c47c85710b7a 0x684008875f0e2a 0x2a8c54b8a769377)))) (q (q (q (w 0x356c55049d58342 0x278615580c30136 0x1b1c47e89870c95 0x27846be8603082e) (w 0x2754403854f078e 0xbec3ea8b5d06aa 0x16f425889bb05f2 0x244c46487ff0ae2)) (q (w 0x1c544408747140e 0x25b4008873f0ebe 0x25fc0b084e309c2 0x25fc0b0888b0342) (w 0x26ee06e87bc930f 0x147c51747b58f6a 0x113452389e1866a 0x27543b9880707ca))) (q (q (w 0x138427189870f7a 0x2324258896d12fe 0x1d7c38a8a071226 0x203c0d080110e7e) (w 0x2326401873f17ba 0x2a7c3f98b5d04c9 0x202a45ec8c9117a 0x4f40af896d97f6)) (q (w 0x288c1f2849d019a 0x6840088a071226 0x18d43fe84ef0962 0x25fe39f88c9117a) (w 0x12c41f2877317bd 0x1ff44bf87ff1446 0x22f450389130c6a 0x684464873f0022)))))) (q (q (q (q (q (w 0x232631a88c8917b 0x23964bb88e51495 0x20e440a88c912c5 0x215a45ec73f117a) (w 0x4425887f30e02 0x216a380c1a1117a 0x281c4e9891313aa 0x1eec1f286350342)) (q (w 0x12c438084e109c6 0x22f441e88230022 0xf4442447018e7e 0x217c411870110af) (w 0x2cfa380c73f117a 0x288c1f288c990f6 0x4425889610f6e 0x68445e8701107a))) (q (q (w 0x29d44f0844c92ff 0x290c37083e506e6 0x34343e880dd0ee6 0x244c38a83d50efa) (w 0x12c44318a070ebe 0x217c411883d0022 0x25fc31a81a110a6 0x215c45e87010e7e)) (q (w 0x1cfc45e885f1046 0x22d239fc5170e03 0x57404d813b019a 0x218e4dd88b48efb) (w 0x99427784b10efa 0x1cfc3fe8427091e 0x210a3bec8030e02 0x308c3be48bd944e)))) (q (q (q (w 0x57457c477d8e7e 0x29bc4018863116a 0x218e247852b148e 0x123c04d815d027d) (w 0xa2c29d48b5884e 0x290c15c83b10faa 0xaac48987150486 0xf7c503875f142e)) (q (w 0x20143de880701ba 0x68400887b505f6 0x160c2c3851f038e 0x12c43ff88b5101e) (w 0x123c1d183a708ae 0x12c44318803084e 0x109c27587fd09de 0x308c3be873f0e02))) (q (q (w 0x2a3c3e442b98e7e 0x1c062c6896e87bf 0xf443ca814d0f95 0x215239fc1a1139e) (w 0xde44ee477d8f36 0x14ac4278a468f37 0xae440847b590b6 0x274c59f87ae8573)) (q (w 0x2e22427c1a10022 0x213a431c44f013e 0x6840088a071226 0x113c03f89ec909f) (w 0x213c52583e50f92 0x194450389131952 0x1f260d0801110f2 0x1f52427c6310571))))) (q (q (q (q (w 0x22d60d080c31436 0x210442c89fd0f25 0x68443c89d30e06 0x25fe4e988088f27) (w 0xae24c3c4b11006 0xf443d549bb8c5e 0x244c52580d70f62 0x20240d08011140e)) (q (w 0x213c25887ff1006 0x274c48247b19376 0x139c3dd83e50962 0x200c00887ff09d2) (w 0xae43d889bb109e 0x444c387fe8f63 0x1ec4295886307ca 0x279c3e247b185a6))) (q (q (w 0x9b448988410f56 0x68400887c9140e 0x9b613688048f93 0x26ec46d87c90ffd) (w 0x1f263d8884f0962 0x21046528a430f89 0x113c04e8b8890c7 0x44473490587ca)) (q (w 0x2742958b8891cf 0x239c1f2844f0f76 0x244c38188631ad6 0xb4c0088a0710f2) (w 0x1dcc1ef49878342 0x12c44c343df8342 0x261e15c84e709d2 0x1eec1f2887b07bd)))) (q (q (q (w 0x139c27480110962 0x241467643df8342 0x281c489886311ce 0x14ac0d082d30022) (w 0x12c44c387ff07be 0x1f243d8884f0572 0x213c4dd88db1376 0x13a63108ac487bf)) (q (w 0x20ca310c4e51009 0xcb427647b18c62 0x1f261e8898a89db 0x23243d5484f8ffe) (w 0xf9431881a10022 0x13b23d5c4b11446 0xae427487ab0c62 0x1ec415c862107be))) (q (q (w 0xf7e15c884f0572 0xf7a0abc1571009 0x151215cc2b90c5a 0x13a629483df8696) (w 0xae428b89bb17b9 0x13b652b89d28573 0x18864fc825d1451 0x1e8c3de878b140d)) (q (w 0x1e2e0d087ff1012 0x20223d5c63709dd 0x684408880b0eaa 0x1f440808d708eab) (w 0x40641187b710b6 0x1e8c3de80d311c9 0x4043ff880b1012 0x4f406688668203))))))) (q (q (q (q (q (q (w 0x26c43ff47b18342 0x1e944e987ae8f6f 0x281c489849d01a6 0x1d660d088af0eb2) (w 0x1e2e2588c370f15 0x6646408cf113e5 0x24ac0804863920e 0x241c17b88630fa6)) (q (w 0x1fa447f878b04ba 0x146425882b90f56 0x33409e410189de 0x30dc5038913093a) (w 0x2cc23d5c88b0342 0x9746cb89f9198e 0x288c1f287ab0f16 0x1fa44b081010a56))) (q (q (w 0x145c28c84b10572 0xbdc3aa410189de 0x222c61b87b08eab 0x146408081450ffe) (w 0x12c415c87e909de 0x1eae28c84ee8203 0x1d760d0875d1a89 0xaa4229854304fd)) (q (w 0x11f43c5825d013a 0x24ca3c5c4ef1506 0x288c1f2875906a6 0x25843d5878b0a56) (w 0x1fa40808a8308fa 0x40625884ef0572 0x274c39285dd1489 0xd4e1bc8a071b02)))) (q (q (q (w 0x29323acc2b90fd1 0x79c2c3478b8842 0x1ec61d383a30f57 0x1fcc3c5875909e6) (w 0x200c4b084ef0202 0xd4e0d083528203 0x1dbc1bc803f0771 0xfe0d087ff1012)) (q (w 0x1e2e3d28a890f7d 0x2fa440386930fa9 0x18d408047a5996e 0x305c5a9410189de) (w 0xb40f088bf0ff6 0x34e40a044ef8c66 0x1f5448582431302 0xb3c613863305de))) (q (q (w 0x123a277c1a109de 0x123e3fe84270c66 0x12c40ae815f09dd 0x42c0a183910572) (w 0x40431b8109020a 0x13be67d82ce8213 0x5a467d88471b09 0x50c15c84b109de)) (q (w 0x18cc08086370216 0x1f4c1118b8089df 0x276462947bf8342 0x71c12d87bf03b6) (w 0x2f4c16782f105de 0x18dc082810b0572 0x42449587d30202 0x1ffc1f28792859f))))) (q (q (q (q (w 0x1fa4177825d1872 0xae425882cf02d2 0x18cc082810b0286 0x42449581010c6e) (w 0x302a082c80309de 0x18dc082848f02d2 0x2144e141058202 0xb3e31b8c0a8213)) (q (w 0xaa4571809d05a1 0x87a168c25d0332 0xc1c181817d032a 0x1d64167823519f6) (w 0x11ac54642cf8202 0x114c1f28a70891f 0x115c277c1a1089e 0xde44e7807f0f27))) (q (q (w 0x1ffc4048be91a12 0x1f4c31b84b1100a 0x4143ac8c311256 0x200c0d082cf0202) (w 0x4040828c308f7f 0x340417b8cb48fe7 0x115420685e5016a 0xf1419a8a8d089a)) (q (w 0xf2c1dc80cd00de 0x23e436a83e51496 0x281c3b089d31226 0x203c4048be906f2) (w 0x1fcc0a78ced1022 0x10cc48587d31802 0x1fa43ff85bd0962 0xb3c3df82b90c6e)))) (q (q (q (w 0x2d60d08101020a 0x6e40a781bf1281 0xbd40be8c270ada 0x2b740838303060e) (w 0x4143f480b504ba 0xae408086370f7e 0x33ea05ac6331006 0x20c2082cc310216)) (q (w 0x22bc4bf42cf81ce 0x1fa408282cf0ffe 0xf9408082b90962 0x2d429588c1148e) (w 0x1fac27687f4820b 0x242c4bf87fe859f 0xf9408282cf0c42 0x230415c84b1148e))) (q (q (w 0x210205ac0b50a56 0x29bc306410593a6 0x200c31980b4859f 0x138c2ec87ba816b) (w 0x244c528440d89c2 0x1d7417b8a0705de 0x1c9c3cd44ed8342 0x25fc276460d8dde)) (q (w 0x13b61f284b10ba2 0x2b0c0ca8b5519f5 0x30dc3dd84ed16ba 0x138416885190a2e) (w 0x242c27642d189c6 0x23e44d88d4489db 0xeac5e982110d1e 0x15b465c81bf1282)))))) (q (q (q (q (q (w 0x1f4c17a817d038e 0xbdc18183070216 0x27c56e892b01ce 0xd2c2e8845309da) (w 0x12c42ec8b5d081a 0xf7c5ae41bf85a2 0x2b72168c1bf05a2 0x6fc16889f900ea)) (q (w 0xb461a9880a837f 0x18e21a9c8111012 0x40405a87e9037e 0x274c68141bf8572) (w 0x1fac3d987f687bf 0x1e6c4a18976881b 0x13b642488411086 0xf4c3bc82311269))) (q (q (w 0xc1c0be84ed07a2 0x12c457e8cfb05ee 0xaea28bc51f0c6a 0x174467d82bb820e) (w 0x188428b87fe8c43 0xb228bc635081a 0x31440be462181c6 0x145c5b88cfb060e)) (q (w 0x18d405a82b9081a 0x26c228bc101037e 0x183c1658c391a1a 0x2bf40be89070b9a) (w 0x1ffc56e8acb03b6 0x18d4206844d0a7a 0x6fc15c80b50202 0x1c8c4fd88088b9b)))) (q (q (q (w 0x50c40285150dfa 0x39c1788d75038e 0x1ffc0d084570a3e 0x120c57e86350962) (w 0x10342e68aef0752 0x2d408081bf0c6a 0x39c17745cd8572 0x1c8e45e88488d1f)) (q (w 0x10342e685d10d1d 0x2d408081bf0c6a 0x2f6427645cd8572 0xbdc25887ff0a3e) (w 0x6fc05a86350b9a 0x4f40af877089db 0x5a465e45cd81c6 0xbc405081db0eea))) (q (q (w 0xde402384ef01ce 0x13be3e988410f8a 0x30e42e782030c1d 0x24dc62242038ad2) (w 0x270403f83ab029e 0x5fc0d881b5089e 0xb2c30785470b9e 0x76c0be85690406)) (q (w 0x18d407382ef05e2 0xea42e684ef16e2 0x12c431a840d0ffe 0x18d42068add0fa6) (w 0xc1c65e89b08407 0xea43ff82030216 0x3442101c635081a 0x1f8c3e58795010a))))) (q (q (q (q (w 0x19ac1e882cb8342 0x50c40285150e0e 0x1ffc5b880e71aea 0x2b7422b890b0fa6) (w 0x12c42e681a10906 0x2022277c3a90c6a 0x23e440882cb12ee 0x145438386ff0cd6)) (q (w 0x1f4c09e880519da 0x1ffc24184571216 0xb3c4e342cb8342 0x41c08582cb04ba) (w 0x103410184ef05ee 0x145c27688c109d6 0xae425881bf0c6a 0x6fe40180b50202))) (q (q (w 0xae40808cfb0fd1 0x216459e88548407 0xd540d1861d0c36 0x2d740be88f913a6) (w 0x30dc503875d0f6a 0xc1c085807513f2 0xf9425882f70606 0x68429588c1148e)) (q (w 0x24ac1a987fe80eb 0x1d45b784b10406 0xae405a81bf0fd2 0x2d431c40758202) (w 0x103203ac80300ea 0x18d403a42038c6a 0xb3e0f086208597 0x2102168c8af05a1)))) (q (q (q (w 0x215c42f43538e7e 0x115c241835305a2 0x22bc4e942d1915e 0x288c1f281051a06) (w 0xe4416788af05a2 0x13ac3ff83a90ffa 0x80c165852b1182 0x2d40df80750572)) (q (w 0xf7a082c4b10202 0xb4651182cf87ca 0xb4430482cf0ba5 0x41448588050a56) (w 0x1ff403a84b10ffe 0x41605a81bf0596 0xaee12e82bb15b9 0x67408580610f6d))) (q (q (w 0x182c571862915ba 0x80c082852b0576 0xae408080b500ea 0x230416584eb0752) (w 0x258a03ac1bf0a56 0x2d441c88150596 0x109c511407580ea 0x6406540b58842)) (q (w 0x326415d85d11872 0xc1c5dd82f502fa 0x33ec0838303021a 0x223419985191862) (w 0x40427084e30c6e 0x243200cc07503c6 0x13aa082c3a70746 0x1ff41328105016a)))))))) (q (q (q (q (q (q (q (w 0x663ac80750032 0x41629484e90d01 0x14dc28f80e71775 0x1f5449381c70312) (w 0x146461887a5100e 0x4143ac875f0e2a 0x1f4c08080750c6e 0x660d080191216)) (q (w 0x6466680e71b2d 0x663ac80750202 0x1d6405a87b109d5 0x1d400c82650ffa) (w 0x6203ac6350033 0x18c400cc0751846 0x66317801880eb 0x2f72080ca930f0d))) (q (q (w 0x201200cc01900ea 0x26c4fb4075909e 0x43635d872a820b 0x10220dfc1a113a1) (w 0x80e00c8a23016a 0x99655a89590e65 0xae65ae85d915b5 0x4ba15dc1a10e95)) (q (w 0x684099412f8342 0xb2e0d0843c8267 0x4c2167c1a10a29 0x68409641318342) (w 0x4d60d08134825b 0x1272168c1a1093d 0x68424d43538342 0xea60d084408723)))) (q (q (q (w 0x10fa1efc1a10885 0x684250440d8342 0xee60d083b8884f 0x273a21ec1a110fd) (w 0x6844e6443f8342 0x110e0d08a1a8883 0x220224dc1a11439 0x684535449d8342)) (q (w 0x12860d08888893f 0x1d7a274c1a10c55 0x68450344ed8342 0x14560d0887889df) (w 0x285a28bc1a10ec1 0x68455545cd8342 0x17460d08a668b9f 0x33d2304c1a114e5))) (q (q (w 0x68458546218342 0xc560d083148c53 0x220a315c1a115e9 0x68450646818342) (w 0x1aee0d08c5c8d1f 0x1aba37fc1a11925 0x6844e246af8342 0x1cae0d08cdc8e0f)) (q (w 0x25c239fc1a119c1 0x68452f474b8342 0x1ace0d086b28eb3 0x345a3aec1a10fb1) (w 0x684479475f8342 0x1dd60d08d088ec3 0x1d5a3bcc1a11a5d 0x68468d47578342))))) (q (q (q (q (w 0x16860d085a08f2b 0x35f23d8c1a11aed 0x6846c047b38342 0x1ede0d08be48f6b) (w 0x251a3b3c1a10ecd 0x68450447bb8342 0x15ce0d085728f7f 0x2da3e5c1a1111d)) (q (w 0x6843d640b78342 0x98e0d082628f5b 0x2812060c1a10181 0x68468847d98342) (w 0x54e0d081528fd7 0x80a0d0c6f10a29 0x1b941d447f3936e 0x1e0c33387b88fef))) (q (q (w 0x1e0e0b087a28ccf 0x311a418c2fd121d 0x20243d187e905fa 0xfbc3c548479022) (w 0x1e2e4098823102a 0x1622424c03d0265 0x44a427c1e31156 0x135c15c4855805e)) (q (w 0x3cc5c282188573 0x12c44bb485783c2 0x218e068813090bf 0x4ca433c0eb1819) (w 0x1bc35e487999d2 0x19435e487b8822 0xb0c55e40658836 0x4ea20dc1970aca)))) (q (q (q (w 0x1452071c0e302be 0x220609a887f8ca2 0x13ba441c0ed16a1 0x2f4030488991f2) (w 0x15ba447c0370226 0x73c2e648bd82f2 0x236e2518a749193 0x20023caccb70f29)) (q (w 0x239603f809f1b56 0x3346138b651001 0x239400887e90282 0x239665b87a3100a) (w 0x239e3d184b91009 0x4ac13186d30771 0x98a093c3af024e 0x1b5448983b90252))) (q (q (w 0x49c1ef86e30dbe 0x57c4734127875e 0x49c3de813d02ce 0x98c06683791666) (w 0xcec1ef86df1226 0x4a62b883af0922 0x2dbc3d180d50979 0xf4c1e78039100a)) (q (w 0xe6c13181290ede 0x1b7c36a89130772 0x1fa41ef8b330dc6 0x49c3de83af0022) (w 0xcec248857106f2 0x1b5401f83248073 0x22423386ef11fa 0x3343c38263122a)))))) (q (q (q (q (q (w 0x1fc2488141182a 0x5845f1403f8f7a 0x443f48c190f46 0x1fc24881270f7a) (w 0xcec2b8837917fa 0x22ec40240d58072 0x1dbc07187a30972 0x1ef400887e901aa)) (q (w 0x12442b88379024e 0x35601c807f0676 0x59c0b18d0b1009 0x15c409387bd027e) (w 0xb2c01c807f0922 0x3541c886ed11de 0x1e1a071c33b06f2 0x201460a803f08ba))) (q (q (w 0x38c3b783c907a6 0xe4437688ef0596 0x1ef401c807f01aa 0xebc2b88379024e) (w 0x13fa01cc4910676 0x21cc441880d0486 0x118c608880e807f 0x147c01f80d588d2)) (q (w 0x2643c3880100fe 0x3b443987811006 0x3543c3403f813e 0x27c40080e38132) (w 0x18dc3188bba824f 0x4a601f81e701da 0xdcc40884b70721 0x201452785890c46)))) (q (q (q (w 0x2cbc36f89130252 0x200c1f7803f024e 0x79c40682f10f02 0x27c40080ed10e6) (w 0xf2c616403f80fe 0x4a65978802824f 0x4ae405822d1359 0x24ac0f0896b1255)) (q (w 0x86a0afc0110fd2 0x303448d829f1706 0x78445782f50bc2 0x86e49580110fd2) (w 0x28c4096803d0edd 0x272c379880b0cd6 0x1fa40f087bd145a 0x2042096c92b0022))) (q (q (w 0x1fa417b812d15ca 0x231c095412d8022 0xbb414f86690432 0x39c3d18145025a) (w 0x784457821b019a 0x1fc49580110fd2 0xa7c5c1821e8257 0x219c17a85e11236)) (q (w 0x274095880301e6 0x1fa40f0815f115e 0x215a096c92b0022 0x219c17a85e11706) (w 0x8660f080f307ea 0xfbc01c8923100d 0x4b440082191006 0x1fa40f0815f115e))))) (q (q (q (q (w 0x4b6406892b0022 0x2cb40738d8f02f9 0xbb210cc0110fd2 0x86e00887e915ca) (w 0xc960f0829f0441 0xc9417a8a6112b9 0x784457812d1012 0x4b649580110fd2)) (q (w 0x320a1e4c60d1459 0x109a1e7c3e507de 0xde41e785cb1516 0x200c2c488090a42) (w 0xebc06680f30052 0x90c5cf852d100e 0x784406812d0546 0x22bc49580110fd2))) (q (q (w 0x1176319880e879f 0xa8c33483cf0ed9 0x57c457892b025a 0x176a096c0110fd2) (w 0x15c4095852b013a 0x97417a80f31006 0x1fa449581e1115e 0x249c5ea412b8022)) (q (w 0x102c28f880b0a6e 0x1c4c09588090b12 0x201c40184c10eb2 0x3cc01487a31022) (w 0x86c0bf8199019a 0xbd417b82a30432 0x4b456e825d15c6 0x24ac00887e903c2)))) (q (q (q (w 0xe2095c15f115e 0x2dc600403987de 0xf3e22e812d8bf6 0x24aa233c2f710bd) (w 0x443f487ff1422 0x1fa40f08221053e 0x4ac457892b0022 0x19a434f876c897b)) (q (w 0x57c00887e90546 0x24ac25e812b0ffe 0x177c408412b915e 0x14841e4897c82bf) (w 0x228c175880d0052 0x1ef446389691016 0x8643d18923100e 0x88414d821b1022))) (q (q (w 0x7840958bff115e 0x86649580110fd2 0x200c10c80bf02f9 0x1fa40f0812b17fe) (w 0xa6c6ab892b0022 0x78409588af0442 0x86649580110fd2 0x2fc14d8c8102f9)) (q (w 0x2ffc10c8809113e 0x24ac00887e903c2 0x1e0a095c12b115e 0x86625b88050982) (w 0x1ffc318862f1aa5 0xa6e3b6817c8437 0xbd412d82eb92d6 0x2e6c00887e903c2))))))) (q (q (q (q (q (q (w 0x30dc09b83c99216 0x12f609580110fd2 0x12b2175c1e105d5 0x18942ed83170216) (w 0x42e57d825d0a56 0x5d42f585970ab9 0x19f436187410e3a 0xd941cc841d0656)) (q (w 0x15e4303860504e2 0x1d1c05780b10afa 0x1b8c36e865d0e4e 0x147c23483a90dce) (w 0xaac1628a33101e 0x22dc0cb833515c6 0x5f40d1810b0a62 0x2643c3807f0866))) (q (q (w 0x16f40a1803f1012 0x7dc01581c704ba 0x4ac0768afb128a 0x42e25e80110fd2) (w 0x200c40289a30959 0x1c9c37e89fb0f6e 0x1fc20686e30dba 0x12f401f880901da)) (q (w 0x4ac0a180110fd2 0x11a4307880e8347 0xf943ff81a308ae 0x1e8c65f88110786) (w 0x289428f853f0a86 0x28f41818283060a 0x42c0bc8cf11292 0x2bec0e381e10056)))) (q (q (q (w 0x1fa4076825d128a 0x12f404c87870022 0x38c25e410b8256 0x143440140e38256) (w 0xfc40484330072 0x4ac00887e9097a 0x244c1c84039901a 0x8641f783790dbe)) (q (w 0xfc404807f165e 0x4ac00887e9097a 0x204464885e08347 0x1ffc01c81a3100e) (w 0xfc297880d01da 0x42c286880301c6 0x1fa4219812b097a 0x239201cc3bf0022))) (q (q (w 0x25ac46887d30c62 0x86440885e105e2 0x2cbc36f89130722 0x443f480ed00fe) (w 0xe401583730286 0x20341f7812b097a 0x2643c380d50216 0x14ea071c12b097a)) (q (w 0x1b5438b83b9041a 0x148406a83a90dc6 0xa7c2a588070ff2 0xe2c17a87d30ffe) (w 0xac07188030e7a 0x2034297803906e6 0x3b403f84330216 0xfc40480990f0e))))) (q (q (q (q (w 0x4ac00887e9097a 0x4ac00889008073 0x4460740398072 0xe40a0803f8256) (w 0x6cc0be40398256 0x2bec15181f704f6 0x38e12e8903128a 0xe4400803f117d)) (q (w 0x1fa401f83c90256 0x2e843ff40398022 0x42e1f781be807f 0x2162095c3ef084d) (w 0x2243ea41a38a42 0x7bc17041b38f0e 0xfbc1a941f383e6 0x83647182e083ef))) (q (q (w 0x13b210cc3ef07bd 0x1032138c5c70e76 0x237a18bc469010e 0x1b941ef43658982) (w 0x4d421d83b88733 0x2ed427743c98dae 0x109a25ec3ef083b 0x244c25f84bb1a4a)) (q (w 0x13bc4e9833d066e 0xcde1f783790e5e 0xf7a286c0470269 0x14ee2138135076e) (w 0x326a27dc4fb0a2d 0x12dc16745eb89c6 0x5260a483328c0b 0x8ee0bc817b0475)))) (q (q (q (w 0x283a303c7270a2d 0x2dda306c58d093a 0xdf61df83c106fa 0x13ea2e1c5c3084d) (w 0x24a413144fb86f2 0x18961bc84268c47 0x2f6c64b85fd1765 0x23bc37986a7012a)) (q (w 0x19f61f786ed0e76 0x1b1a369ca2f100d 0x321236ec45908be 0x177c24f46df879a) (w 0xcec3fb8514893f 0x1bbe2ef868e8ddb 0xefc1e08367162d 0xbfc180864286cf))) (q (q (w 0x1c4e01c84ee8de7 0x14745ae801713fd 0x1dc2f584850e3b 0xe2c4b045eb82fa) (w 0xc4e17a83128e7b 0xc4c14f8ba1014d 0x6841c84313818a 0x2004406880307de)) (q (w 0xafc1398ba10bae 0x5f401582210626 0x26d4199842b085a 0xe8c1b3873d136e) (w 0xefc1b986310962 0xc4e2f5813d0072 0x12121b3c6e50a29 0xefc189851d0702)))))) (q (q (q (q (q (w 0x216c26087ae8627 0x10b6303857c8747 0x1f0a2bec4850a39 0x17ae45983a91a46) (w 0x8c4116869f0625 0x181e36487d08627 0x1e743d48a430f41 0x1b2406982d08d93)) (q (w 0x181c27789131006 0xe465e81fb1156 0x14745ae84b10fa6 0x16424280170c6e) (w 0xac0128381071a 0xdcc18986311646 0x2dd2189c3bf0716 0x200c01c84e90cd6))) (q (q (w 0x1b266b388048c0f 0x1cf644181e7158d 0x78c10e81b1113d 0x1d6e3ad88328eb3) (w 0xee23c1c1e717e1 0x95c15147a9808e 0x2dec27647af857e 0x9c6290827090af)) (q (w 0x204a2e4c5c90819 0x207c40d88190efe 0x1b243e2481f902a 0x24c441f485999da) (w 0x209c27f883290bf 0x318420644ff908a 0x209e27688ef087e 0x200210cc33b0431)))) (q (q (q (w 0x21ce40681298252 0x227e5778af10145 0x22be37689250819 0x13fe422885f09fd) (w 0x210a422c0390a29 0x1fdc422482b9056 0x207c4578cde8fef 0x211427686e50e76)) (q (w 0x21ca27fc4ff0072 0x200442286e501aa 0x27c03f825d0f0e 0x1bb440e48438132) (w 0x152c5e8884d1056 0x1fc01c86351002 0x19542978099053e 0x97442187810c66))) (q (q (w 0x292232ac0ed013e 0xfd607983f5088e 0x205a223c9c31039 0x2f8422389c3179e) (w 0x1e0662687c4888f 0x20763de89c30ffd 0x1742415c65500fe 0x210e3de803900fe)) (q (w 0x9b40a780e710a9 0x2c5c01648738286 0x111c1368873021e 0x9b4223410f85e2) (w 0x11dc03d810f01ce 0x18d403f809d08fe 0x3cc4ae84fe821f 0x2c5c52448af8a5a))))) (q (q (q (q (w 0x22bc5dd84ff0956 0x28c243848b080e 0x11242a4852d021e 0x18b431a807f08ae) (w 0x10bc439410f8fa6 0x18d45f985f71056 0x195419287d30c5a 0x70c0de8056885f)) (q (w 0x53c0738c0d005e 0x1f4a224c14304da 0x1fc31a8449088e 0x111e32a83250c66) (w 0x90c223810f0c1d 0xa7c14e825704ba 0x10bc19286550c66 0x6c0e2817c821f))) (q (q (w 0x343c40b401b847a 0xe45f089c31046 0x50c65a826c838b 0x11dc03d801b038a) (w 0xfd427f809d08fe 0x1fc307854708ae 0x53a00dc52f0fa6 0x1daa02bc14300ae)) (q (w 0x26ac1d58bd310f2 0x5f40e181bd00ae 0x79c011802b0036 0x71c17282e903b6) (w 0xc943e9842f021e 0x90c31a862d0072 0xa7403f825704ba 0x6e32a8633053e)))) (q (q (q (w 0x22244bb407b971a 0x7161a68800821f 0xe434f875505e1 0x3cc0738938847b) (w 0x200c1c5891684af 0x201425b84b1042e 0x18b431a823d1022 0xc9629e83c2847b)) (q (w 0x8f41c68d7b0a5a 0x6c319825d00f6 0x8f60f38a1480f7 0x80411e82e70059) (w 0x18cc0f3838d0b0e 0x6a100c62d0036 0x163441c423d877e 0x18643918d4f096e))) (q (q (w 0x183c2ee88890c36 0x8f41c58381113e 0x1ec31a829d05ee 0x18b401c82011022) (w 0x1ee31986550036 0x6c34f8b8d05e1 0x3224389401b80f6 0x1ee3e687c7125e)) (q (w 0xb3a100c95d1775 0x21fc18e423d90ee 0xb9e25b875e853b 0x277218ec2c51a4d) (w 0x22b4440438b86e6 0x2241d443f5823a 0x2512223c463085f 0x344c0be4449971a))))))))) (q (q (q (q (q (q (q (q (w 0x11fe2a08a4088ef 0xb2a245c01b054d 0x1a7c22444ff87ca 0x9c440644498ffe) (w 0x982138c809100e 0x118443a426182f6 0x150623082ce8a7b 0x13fa150c48b0541)) (q (w 0x20b4136448b8676 0x1ef40a3876e89ff 0x2a436441478f46 0x19560ee8be68bef) (w 0x106a191c3230fd5 0xc7c45042398472 0x1b2600888628837 0xc4a391c4c10f09))) (q (q (w 0xe43d6431382de 0x1dae00887d88eab 0x1d7a05ac32f0169 0xe46ac475f8022) (w 0x1e5608e87948f0b 0x223a175c0ed05d5 0x10cc2f547ad82d2 0x9c601c82708bd7)) (q (w 0x31a3bac0390ee9 0x4434240c782d2 0x2de2fd80b68023 0x1e5218fc31f0d25) (w 0xe445a414d829a 0x4606e80108d0b 0x12e1e883e30095 0x1a4e1e0833507bd)))) (q (q (q (w 0x2e4215dc4610575 0x1a5c115479585f6 0x344106422b8cf2 0x177425046978d92) (w 0xda61b4847e8f8f 0x11fe1a986eb0261 0x1bae0a181150289 0x1f363e88d6f0dc1)) (q (w 0x3d607a80210235 0x2dca3ecc2b50941 0x18920decb6d037a 0x83435d462581ba) (w 0x2694098420d9942 0x3d437546bb8d76 0x1e6441e46eb8286 0x1d4613387508f33))) (q (q (w 0x1fae0a1811704d9 0x145202dc05b0ee1 0x2c6c394482b8e06 0x1dbc1cf87e88e53) (w 0xe43de88030ffe 0x20f665987c4873f 0x452431c4b71045 0x218c40a40f581ea)) (q (w 0x21ce19d82ca90c7 0x21de2568bc1095d 0x162243cc199047d 0x720fcc58303f2) (w 0x762368473056e 0x2f2215bc1531009 0x1e8c0a7846d8286 0x556402876f02aa))))) (q (q (q (q (w 0x174a1dec3bd1009 0xe3c44b447391b6 0x21fe6a082ce8b13 0x2206116823102f9) (w 0xb2a444c63104d9 0x2564170488f866a 0x92c13248978c3a 0x227e0d08a4a84cb)) (q (w 0x228628b86d50771 0x22b619d8521145d 0x1fbc0698ca90f41 0x68431147a19942) (w 0xf2632883c88343 0xe42311c1cf0ead 0x2d043fc48af8736 0x22b441a48b5866a))) (q (q (w 0x209641d8837104a 0x6241acb0f0a69 0x23c6574837932e 0xe541ce8576915b) (w 0x6bc0d38536873b 0x234631b814e918f 0x236e1ff8479089d 0x106a46fcc2b0fc1)) (q (w 0xe427448e3839e 0x1c1b0806491cb 0x4bc05880af052e 0x19ac32e86a71196) (w 0xe4167839b11ca 0x21428585f708e2 0x203c3c380391056 0x4f2032c0c30faa)))) (q (q (q (w 0x1b5c1dc40af89ea 0xb3e2de8ac88163 0x22821b0c7c91021 0x74a27ac03914da) (w 0x194442245f78d1a 0x1b22415c1310cbb 0xd9a364c4e90cd6 0xafc0be48a18072)) (q (w 0x1b2601c86c89197 0x335c3dd8439052d 0x1c5c29b85270e22 0x10e627486a70a2e) (w 0xf02473c54f1ab9 0x1dbc1ea87ff0692 0x5fc0c485028693 0x291c28f85810a6e))) (q (q (w 0x1c5c1b9839107ca 0x160628a86f10a2e 0x16041dd89e114e9 0x1c5c407854f0962) (w 0x17743da45818a2e 0x14ac40483471602 0x12c43ff85810782 0xd241ea88071022)) (q (w 0x1f5401c876f16ba 0x138427286371016 0x51c0a784d71006 0x2d9c62783328693) (w 0xa06017828089cb 0x160606682431191 0x23ce1f780dd084d 0x23fe1f789bd084d)))))) (q (q (q (q (q (w 0x34f2480c6e50819 0x10441fc4905857e 0x26dc5fa844e87f3 0x51423e851d013a) (w 0x62485c26d0286 0x26dc4da890b077e 0x11f404e844f0a3a 0x242e1368143028a)) (q (w 0x1084485836b00f9 0x2d1c23e851d089e 0x5141368143013a 0xc45c6802c80fb) (w 0xefa016c69f0702 0x50c189805d004a 0x242e0a3814504da 0x151e2a381c112f5))) (q (q (w 0x15ba486c0390a2d 0xf021b8c3710386 0x2f5c2c241c5838a 0x106c6728cce921f) (w 0x149220dc1cf1172 0x5d433f8ce5063e 0x106c11282270c86 0x2e2220dc1cf1976)) (q (w 0x2d7a48ac5450896 0xbae48d82eb03c2 0x9d2492c08513c5 0x18aa13ac25f164a) (w 0x275c38785e30a46 0x176a494c3790c8e 0x227c40b492b84b2 0x322c4b2492f9082)))) (q (q (q (w 0x11843db493183c6 0x174403584268f6f 0x24ce28a86f101b6 0x24d619d84610751) (w 0x10ba49bc2b5052d 0xb24143442f88d2 0x18c43b8428780ee 0xfc4046853a8593)) (q (w 0x9ce13988f48a77 0x1f4a4a1c0390f75 0x18d45ea487990f2 0x17ec2b083bf0ffe) (w 0x21e429785310512 0x21260a588488ac3 0x27433587bd0f0e 0x1ffc2a584e9117e))) (q (q (w 0x25ec11a876f077e 0xac575807f0ac2 0xe42ce821f004e 0x1f4c43c852f0332) (w 0xb94174891a8ac3 0x1ef2172c7d30ac2 0x13a445f866b1092 0xefc3c387ff0a96)) (q (w 0x7d411a82bf0ede 0xe42a3821f0056 0x23d46468a3300fe 0x66443c852f05ca) (w 0x7d410f42e98fa6 0x323451981990582 0x1f4c43c852f05ca 0xb9401382e885cb))))) (q (q (q (q (w 0xea2172c7d31246 0xf544f442e99342 0x1f4c491876f1016 0x2e342dc87fe8ac3) (w 0x1f4c49185610ede 0x16e60dc88ca8ac3 0x1ffc375872913f5 0x327c44988371006)) (q (w 0x248c0e380270056 0x27c56e87bd0fd2 0x1fc67888791012 0x147c13e85b911ea) (w 0x323416081990a8e 0x8c40be82e504b2 0x15843e98235045a 0x1eec37282e884fb))) (q (q (w 0x9f440084690a2a 0x16e41608787101e 0x23d4646807f0556 0x8b4118817d04b2) (w 0x158417287d30072 0x9f63e98199043e 0x1d2a174c0dd0269 0x1fda2b0c8c901f2)) (q (w 0x35c3d145b988d2 0x1ca61b989da8dd7 0x71c256846705e1 0x16344ee857906e6) (w 0x3ec07c88d288cf 0x1a0601c86808f77 0x1da640684030ed1 0x1832424c2fd0dfd)))) (q (q (q (w 0x134435448798bbe 0x1e6a465c9190032 0xbf435748f58a42 0x168424a841c9237) (w 0x12562ef824b0dfe 0xb4218dc31b1019 0x12d447e49478a22 0xdc4ef49598966)) (q (w 0x73c35949638782 0x914124841a8d67 0x1acc34a87270496 0x203220dc4e90a2e) (w 0xf441044e99726 0x11a441d477b8ef6 0xea41ef83ef0f1a 0x1e36042878687bf))) (q (q (w 0xb724b2c4d50955 0x11c17449698026 0x2d843ac829a85d3 0x21e4405429b83c6) (w 0x232a43cc8111012 0x28bc4c188070e0a 0x2194201851f066a 0x90c0e388031726)) (q (w 0x1abc3ab83650e2a 0x18dc407880b09da 0xb4c01c847d0c6a 0x204417e87bd01a2) (w 0x1e8c13681450c62 0x161c25185d68e0b 0x25dc2c585dd1012 0xbf42588b4f0c36))))))) (q (q (q (q (q (q (w 0x1774306880890cb 0x2022465c5d71336 0x1fe445a827d0c46 0xb2c5ed87d51216) (w 0x122424288cb07ca 0x23bc382880108ae 0x1abc121803909da 0x204417e87bd01a2)) (q (w 0x202c3d181450c62 0x219428e448984da 0x12743a981430912 0x71c35782430072) (w 0x18c440882fd0eae 0x202c3d187bd01a2 0x1226136863504da 0x204424483651005))) (q (q (w 0x18dc3d1826d0c62 0x18dc136448984da 0x2b3c258857c8e0b 0x18d4407887911a6) (w 0x1f54304807d1006 0x16843a988e11226 0x2034382849d09de 0x1ef406881430072)) (q (w 0x514318881105fa 0x122624487a304da 0xb42382c63504d9 0x70406548658766) (w 0x2792065c3710ade 0x1c2c1fa83570012 0x177465f87d5012a 0x156c30041c187ca)))) (q (q (q (w 0x21ac1f381c10d1e 0x184c30041c189da 0x18ec1f686c70ab2 0xacc00382090de6) (w 0x90c14a829919ae 0x1f5403f83f5120e 0x200423e807d089e 0x12243f481450382)) (q (w 0x1cc427688d910d6 0x3e417f82f7093a 0x244c54483e50602 0x20443d1803909de) (w 0xb441ca826d0c62 0x3e401c84ef1226 0x24fc5ed41c18f46 0x2b7417887d50056))) (q (q (w 0xbdc27688ef01e6 0x292464f88aa8603 0xc0440083958806 0x203c01c81c11006) (w 0x202c24487e90e0a 0xc843ea41c185ee 0x147c2ea89f90486 0x1ed42bc85dd0bfa)) (q (w 0x1c9c27688d90b1a 0x240c3ea43018a2e 0x4d40bf807f012a 0x1f4c4af8be90f0a) (w 0x71c180880903c6 0x1454328851711d2 0xacc54243ed8072 0xc842ff85fd0e8a))))) (q (q (q (q (w 0xbb445182430faa 0x119422d83ed0ab3 0x18c440883951002 0x236424487e904da) (w 0x12743a9873109da 0x11942ac43958072 0x1f4c1df8be887db 0x71c180880903c6)) (q (w 0x236421b813507da 0x12743a9873109da 0x103c01c85150ca2 0x1d141598cc48603) (w 0x90c14a85ff0bfa 0x113c3ea807f120e 0xdcc180880100fa 0x2a2416883e5081e))) (q (q (w 0x70422b83951006 0x203c17b82ff01f2 0x9b431888110e0a 0x13b446c84890fd2) (w 0x244c24e87530e62 0xe43d1880b09de 0xb441b987aa81f3 0x15f20e0c91301a6)) (q (w 0x14a455284730706 0x162c0e0880318e2 0x25dc30e85dd1012 0x5140a180f90c36) (w 0x1fa413686311022 0x12743a984ef0912 0x3e601c87a31016 0x50c28e851b0909)))) (q (q (q (w 0x3e425884c11006 0x9b43188811028a 0x1ef43d184890fd2 0x20aa07cc26d0c6e) (w 0x12243f441c1808e 0xfbc2ef862a8603 0x12fc2ca868e872b 0x11ce06d853a87db)) (q (w 0x31d2242c6d31015 0x2032244caa30bea 0x100c406451b9222 0x96612c880c8807) (w 0x203212dc25b1019 0x17cc406453b8bde 0x156e2ea880c8ab3 0x20322e9c5d31019))) (q (q (w 0x14a440645d58bae 0x14be2de852e8a53 0x2032204c5bd0811 0x100440643ff87fe) (w 0x101e2de84068803 0x203212ec25d1019 0x16f438445d78bda 0x17be4cb880c8bdb)) (q (w 0x2032296c5bd0a59 0x240c40645f3948e 0x17f6551880c8beb 0x20322ffc5bd1535) (w 0x2a7440645f18be2 0x1876437880c8c27 0x2032369c8c11019 0x2a9440644238846)))))) (q (q (q (q (q (w 0x1c262de8ada8de7 0x2b3a3a2c5bd15e5 0x2d0440647858b7a 0x10a6214880c8f57) (w 0x2032415cb991019 0x29dc406486b972a 0x22d65b8880c90df 0x2032460c5bd1735)) (q (w 0xd3c40648cb9662 0x23c6478880c869f 0x2032481c9f91019 0x2b8c40648a39146) (w 0x15b62b6880c9223 0x203249fcafd1019 0x327c40649719712 0x13c6278880c92ef))) (q (q (w 0x20321b6c36d1019 0x32b4406497d973a 0x182e305880c92ff 0x20324c0ca371019) (w 0x176c40649879552 0x265e5a6880c8bb7 0x203213fc27f1019 0x16f444a499b9ad2)) (q (w 0x268663a880c912b 0x20324d2ccab1019 0x16f43aa49ab9b0e 0x22c62de88b08eab) (w 0x20322cec5bd0b39 0x2b7440640198032 0x1aa6354880c936b 0x20321b2c3651019)))) (q (q (q (w 0x304c4064945928a 0x1cf62de873c9377 0x2032224c4491019 0x16f440f431d863a) (w 0x9c62de8270903f 0x2ca2071c0e31019 0x16f403d49c18b7a 0x9862de826080f7)) (q (w 0x68243bc5bd10ed 0x162440641a18b7a 0x20de41b880c8b13 0x2032495c92b1019) (w 0x245440644e589ca 0x236e46d880c922b 0xae21a4c3491019 0x16f417242b98b7a))) (q (q (w 0x3e607c880c85cb 0x20ca244c4891019 0x16f601c843f037e 0x227a280c3cb0a01) (w 0xbaa406c0390982 0x24643a142eb81da 0xbac3f482411a1a 0xb823a1c17b02f2)) (q (w 0x35c26082fd0e7e 0x20141e9803e85c3 0xb843d18bc902c2 0x13bc3a986f111c2) (w 0x1fa460b849d0a2a 0x8d43b7803f85d6 0x202440888030e86 0x92c319868489df))))) (q (q (q (q (w 0x30c4ba473f80fe 0x1cfc4bb86330442 0x236404d807f0fd2 0x1cfe1758c1709da) (w 0x9041e8894b1009 0x22643ff873f1016 0x5e40bd84ef01de 0xf5439f880a82f7)) (q (w 0x200a277c8990ffe 0x22043b784ef007e 0xfe404881102f6 0x200c405858d09f5) (w 0x92c06185ef0c66 0x13b446c8299052e 0xac0bf88930ffe 0x31ac10e821f038e))) (q (q (w 0x305c03f809b007e 0x202417587e91022 0x200c40687a2807f 0x33407780e10ffe) (w 0x204401f81411232 0xbf42d0403f9012 0x50406680e10f46 0x2e8a0bdc2eb0fd2)) (q (w 0x12bc2c384210a32 0x1ccc401838f095a 0xbac3f488110f46 0x198c3ff44ef83ca) (w 0x5843b7880507a6 0x4de09b84ef1a1a 0x2f2406688310f45 0x1a844708137027a)))) (q (q (q (w 0x92c0bd807f0532 0x5fc17587e91022 0x14a42db4137847e 0x305c01f813702f7) (w 0x7945b5403f85d6 0x13be0138cfe826f 0x13ee28b852119b5 0x145e01c88191036)) (q (w 0x146641984611075 0x20243ff87230f45 0x1c8e2a78c628bdf 0x1cfe3ea824b04e1) (w 0x201c4048d5d0fa9 0x20c612588c88e87 0x4d23e3c7c70ba9 0x1bc4280489f8086))) (q (q (w 0x35c08545018a2a 0x129c20f874481af 0xd9e1b38b2e883f 0xc424bac0bd00b1) (w 0x2f428e431183f6 0x15f24e2c01716ba 0x271e00b8b5d006e 0x174a4e5c2430ba9)) (q (w 0x24c457449cd87ca 0x245e1c18916939f 0x1d824e8c5291261 0x75c10e49d58076) (w 0x1bae375880283af 0xa5614a8cd30525 0x22e211bc23715fd 0x31bc40249d980a2)))))))) (q (q (q (q (q (q (q (w 0x278e31889e18f0e 0x66e0bc83190335 0x4ba27fc96509fd 0x17744e5412f8072) (w 0x272e38f8a9092cb 0xce61af83390a69 0x256435b83ef0c51 0xe661cc851486bf)) (q (w 0x2a4228ac879101d 0x4342cd487999a2 0x2674408410d8a46 0x267626081f68b37) (w 0x168408586150839 0x13ea30ac24b07de 0x11f454949e78b1a 0x27ae26b8c4893d3))) (q (q (w 0x27524f6c4d70a39 0x23bc34942298452 0xa4089469389da 0x5a442a49d5804a) (w 0x27ce01c839890ab 0xcd403f880107ca 0x1fa24fac3c10896 0x187c2ad459b8b36)) (q (w 0x50c4ea826c8c3f 0x1e1c2dc880e93ab 0x27e62518bf88b73 0x2f22349c0390d25) (w 0x27d459a49fd82ba 0x28164fa844c9407 0x1d12503c4090031 0x4421c1c3310706)))) (q (q (q (w 0x22449b474580ee 0x15e428f855a926f 0x1bc52e83fa9413 0xcec3768399081e) (w 0xfee21e85d10086 0x23c4199842b0b11 0x184e29486130dea 0x25fc39a81bd02f9)) (q (w 0x6f629489d103c6 0x16da39ac4050bf9 0x25fe29485450c62 0x18d43d5832f0bf9) (w 0x30cc13c8be70b4a 0x18740db85290ba6 0x1eaa13cc51b0636 0x24ac0be863517ce))) (q (q (w 0x6dc294832f07fe 0x25fc13c831b0c3a 0x159c14f861e8b4b 0x10141998c5b08a6) (w 0x2f3427282790b4a 0x187418d85290a36 0xcb4437427992fe 0x261c2118c5b0ade)) (q (w 0x1bcc0fc82591302 0x6dc29482790056 0x6de4bf831b0c3a 0x101431886350bf9) (w 0x14a45e683330696 0xe341a74279836e 0xc6e2d581770ade 0x265c28d83ff0c6e))))) (q (q (q (q (w 0x14a413c832f179a 0x273c4b8434f8c6a 0x113c4bd856f053e 0x18dc2d5831b02ee) (w 0x2f3427289970a36 0x14a413c8423065e 0x9e6318834f0c6a 0xc6e13c802b0de5)) (q (w 0xcc4197c63710dd 0x9e418d857f0c62 0x5e412c8ae8869f 0x65c12f45678a52) (w 0x14a44dd856703f2 0x151c0bc8c588acf 0x14a42b383690ade 0x9fc0bc8c5486d3))) (q (q (w 0x16dc0f383691196 0x18d42fe84050896 0x6dc29483330b3e 0x9e418d857f0c62) (w 0xcb419741b7869e 0x9e418d857f0c62 0x27c460041b7836e 0xe44b3842c84f3)) (q (w 0x18b4408427f8ae2 0xcbe3188bdc8637 0x73c2f7821b1021 0x20021a7c3af0ae2) (w 0x10844cf41a18342 0x21ec206436989d6 0x151e2b489ba880b 0x1e1c3b7814b0f79)))) (q (q (q (w 0x15a61da83a88297 0xcd41a6870b1001 0x15be29488ca869b 0x2ef22bfc0e5137d) (w 0x1bca2d2c33309ca 0x17c42d285a3070e 0x22f42b345ef8a52 0x5e46b045f184be)) (q (w 0xe940f285f11196 0xffc2d2832d179a 0x113a196c52912e2 0x169627285a507fe) (w 0x167c1d28d7b0659 0x16a196c5a50a52 0x5f42b38d830386 0x70e29481b71196))) (q (q (w 0x11c10a88a50d75 0xa143f584ef0ffe 0x25ec2ad817f00e6 0x1ef40e1817904b2) (w 0xe42cf832d117e 0x226c01188370fa6 0x7940ef81e70de6 0x71c19880270056)) (q (w 0x6dc29485a5179a 0x28d44c0817c8387 0x6d402d42858a52 0x6dc0be85470362) (w 0x83423f87ee80b7 0x1c142cd87a117d2 0x50413a87bd1272 0xf9402d853b0ab6)))))) (q (q (q (q (q (w 0xe42cf828512e2 0x246441b85830fa6 0xe1c0f281df03ce 0x2f340e3895d0046) (w 0x70c0db85290b4a 0x16945e689770bde 0x2c1c16840238a52 0x9a413784bc80b7)) (q (w 0x36c00486cc8363 0x10f42e8839908be 0x18020e1c3ef06ce 0x77e2aa853506b2) (w 0x83624485591341 0x9d612185dd0ab5 0x116c4eb8bb70721 0x215a142c3ef08ca))) (q (q (w 0xbf43e5432d8072 0x21f44ac43998992 0xe421f83a58796 0x5ae0b5851c88ff) (w 0x122636280cd0535 0x265c29480291775 0x79c10044ef83ce 0x14d610288ea8403)) (q (w 0xa64658818d0c8d 0x63601c80950642 0x4e224ec0390939 0xe421f413982c6) (w 0x42e01c810a887f 0x151e01c8189126d 0xc4c02f89c700b9 0x128601c84a080bf)))) (q (q (q (w 0x842109c0390425 0xe410742118072 0x85601c8214841f 0x4c2099c0390265) (w 0xe409a41318072 0xa5e01c8296826b 0xa62149c0390525 0xe421e42998072)) (q (w 0x110601c8440887b 0x110a2aac0391415 0xe424d44438072 0x156601c872e8937) (w 0x274a276c03909d9 0xe428345678072 0x169601c85d08a0f 0x1d8a2e8c03914a5))) (q (q (w 0xe45bf45ef8072 0xc5601c83148be3 0x221230fc0390c55 0xe4347462b8072) (w 0x1aee01c8b968d1f 0x327237fc0390dfd 0xe43ae472f8072 0x13de01c84f68ebb)) (q (w 0x1ec23b1c0390ef1 0xe43d947798072 0x1eae01c87b48f43 0x33e23d8c0390f7d) (w 0xe40df47b38072 0x1bbe01c86ee837f 0xcda376c0390dd9 0xe430643378072))))) (q (q (q (q (w 0x10b601c842c8c1b 0xb9a3dac039104d 0xe420e42e78072 0x1efe01c87d8883b) (w 0xa723e5c0391159 0xe41e4429d8072 0x1f6601c892e8793 0x24ca3f7c0391251)) (q (w 0xe421c48278072 0xba601c82e88873 0x125220dc0390835 0xe41f644958072) (w 0x70601c81c087db 0x11ca1cac0390729 0xe44f344738072 0x212601c8848906f))) (q (q (w 0x14321b3c03906cd 0xe444f450d8072 0x140601c850090af 0x43a06bc03901ad) (w 0xe427d410f8072 0x1f1e01c87c689f7 0x1452442c03912a9 0xe414a45158072)) (q (w 0x185601c8614852b 0xfea44fc039126d 0xe40d043fb8072 0x12f601c84bc8343) (w 0x70a0d8c0390361 0x39c4a240398072 0x12844b284428387 0x1f608e807c914b)))) (q (q (q (w 0x2fe2456c11d1215 0x4741a448bd940e 0xfe144803e8693 0x1b263f486c90f45) (w 0x232e3f485a10fa9 0x24b2475c4030955 0x742485c7a11562 0xde44fd857703de)) (q (w 0x21142e0890083a3 0xad404487bf0886 0x1cc429985b48113 0x1f4a0f7c49d0eba) (w 0x228420645338a1a 0x8822e0c4570aef 0x7942db851f12ae 0x21cc2ee89cc83cb))) (q (q (w 0x26cc40447bf90ea 0x240629489709143 0x42a494c6a711c9 0x334098492f8962) (w 0xcec05888449267 0x9ce1398b9e8163 0x191a49bc3dd12b1 0xcfc1dc40818102)) (q (w 0x3743f449458086 0x12dc37749559006 0x11fc23588fc92af 0x8b40a7496590fa) (w 0x25fe03c833292ef 0xa5a4c3c4b70dfd 0x176452c499f8312 0x72400949b388ea))))))) (q (q (q (q (q (w 0x239432982df0eae 0x1bfc26087a285bf 0x99613287a2937f 0x1b2a4e3cbc3052d) (w 0x1bec64b46cb8c7e 0x1fc14b46fb8882 0x242e0c4890b139b 0x273e2af8ce30b8d)) (q (w 0x270622989c108a9 0x1e8a1dbc3b7084d 0x7d20a8c76f02a2 0x7d610f82210372) (w 0x1624e8cc3f04d9 0x2b9c00b802f0286 0x9b44e8814f10b2 0x13fe27f881093a3))) (q (q (w 0x215408b80770621 0x34ec0a449d3805e 0x21640a1802f070a 0x2744074814f04da) (w 0x50c56c414984da 0x260a1c2c14909ae 0xbc0898281084a 0x135c07483850296)) (q (w 0x3a618081490286 0x3a40a4c143174d 0xe162cd85a081d3 0x235e0a188d713c1) (w 0x6ec00f49d19a1a 0x363200fc05900ba 0x27440ab809b0286 0x5443c341bb91ae)))) (q (q (q (w 0x13cc21089e902a3 0x18c4446851d08da 0xcc4d944218286 0x138c28e847d01c2) (w 0x2a0c0a840338286 0x544019842082a3 0x2042019c1bb01d2 0x546401880f137e)) (q (w 0x1e8c40788491021 0x26c45d44218fd2 0x2584010801e89c7 0x7a010c51d1346) (w 0x8423d888d0062 0x50c31884e31a1a 0x8607481bb0066 0x2152018c30f0619))) (q (q (w 0xffc226403380f2 0xc3650189948377 0x11f4187c51d16ba 0x50c0a5814f028e) (w 0xc345ae830087ff 0x138e01081430a3a 0x290a279ca310fa5 0x144442286f1137a)) (q (w 0x200c3f487bd100a 0x138e01084e301d2 0x120423c802d0665 0x138e01084e307fe) (w 0x5144b1888d061d 0x50c1ff84e310b2 0x249c403430f8042 0x1df2271c5df0c02))))) (q (q (q (q (w 0x212c25888030f12 0x115c056851d1abe 0x1274378874709c6 0x18dc0a185df108a) (w 0x223401b801e8a23 0x6428e801f88f6 0x1ffc0748511006f 0x50c31887871022)) (q (w 0xc3c42c814b028a 0x44a23dc021101e 0x3a401b42818502 0x52c0a28143061e) (w 0x1bba01bc02110b2 0x293c25885118b16 0x1d1c27184570a3a 0x11ec01b852d093a))) (q (q (w 0x21643188811101e 0xee201bc0210286 0x1dda1dcc3d51a42 0x1f341dc877b007a) (w 0xdcc3d487d2807b 0x1ef401e8a750b6e 0x27fc40187ff1016 0xdac36b86f111f2)) (q (w 0x17fc4228713066a 0x12c43f980b512c2 0x11f428e86370c62 0xc3c01080e90286) (w 0x201201ec52d006e 0x14b452740b592ae 0x203c40880b50b16 0xee601e80e91006)))) (q (w 0x171c16a84f71009 0x1c9440485210466 0x203c2ef87130e72 0x1ffc40388110772) (w 0x1fa40748803061e 0x233807a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,26910801926),(8,427444833521999235499864098696168592367630),(9,2176963526717732093958),(12,995415378846400626),(13,1121499123834839191),(14,4464512927989814886425),(15,68010084208612772374839441),(16,118209983537185),(17,1058472920454709362),(22,13893214353),(24,139100905865373),(25,8117526745474831425681),(26,8892389092256384262289),(27,9150621006684216295457),(28,2332729673507765141262236626706454),(30,74961887331809041367064609),(31,9298199462872781938743),(37,9961750759890451816454),(43,8264934065427111280673),(45,12766079252987701321754),(47,8301967166263631487121),(49,4612122900030191558685),(50,1116992773347352607),(57,1135043461982617789),(58,16980377806),(61,70730646661362233630933022),(62,968374535667851295),(64,1823974893193191430),(68,4464630028179209642009),(87,1085463728202440849),(88,463918595677175822),(90,8264704361503472320603),(91,126456119107681),(95,102816753819818),(96,1117024664419754081),(97,136351656902713),(99,1085463728001065105),(101,614090803631881119930512515220),(106,5973401625),(107,4243165518152532975645),(113,842273745968218226),(116,120410953170977),(122,544759510679549847462653173908),(124,86871888511009),(128,972895731106177048),(129,12765583798204147130397),(130,118208171548817),(132,2914833287466285522969),(133,517964540790104090),(134,33853944816855327812714540),(135,563012083009683516),(140,544757697290793402271590973580),(147,29319808824934975241019398),(148,12618554848791562485782),(149,12765664862997775466522),(150,132506587684985),(151,1288047087694594070),(152,1288047087694594062),(153,1288047087694561294),(154,1288046537603203086),(155,129208052793519),(156,716157013416132753),(162,86871888822305),(163,86871888756769),(164,14698143777),(165,86871620321313),(166,3579078225697653907481),(167,123155906691105),(168,9298276025714439249980),(169,136354878382177),(170,15033565217),(171,123155504037921),(175,138546586230899),(181,1013430876934217881),(184,856725236946700783730016108570),(186,222104838832168),(189,1135036314217209970),(193,3800263492206267260946),(194,13208413748962376736809),(198,6287836686234260446678971253514258),(205,1058445980138340519),(206,126455515504777),(208,8634058128876406464538),(209,9150638968851158327395),(216,517963990765641781),(217,100065759387671),(219,1058472921126355058),(221,972895731307823218),(222,8855495628299160641650),(223,50583642456090),(224,355810211233259546),(225,842273747042017394),(226,15503843414),(232,7342497225312352008643822783447046),(234,102816082665617),(235,11812593837),(236,1139539913509036205),(239,113652235457531251960594505),(242,13209003793086497480774),(244,9298240006267967193133),(247,34156139364758386114945066),(249,1414190210337841178),(250,101716906598566),(251,12765664863547799822362),(252,1058470170803470504),(256,1135039063265132731),(257,69521389070625237620080840),(260,3288653839),(262,9150643533480057020530),(263,1360113478899417126),(264,1360113478899417102),(265,1360113478899384334),(266,1360112928808026126),(267,138548934877277),(268,103367400792108542871592982),(269,2072782),(276,4169428061659701960721),(277,4132304886632550826000),(281,76171477256728322222481441),(283,8892109854235006476424),(284,8892371075658583056529),(285,131953543487662),(286,1292586425544015904),(287,15772016806),(296,2140065535520911015942),(299,1135030263950303325),(300,100617462112370),(301,102816485367922),(302,102816619585650),(304,9334894774494520754291),(305,12766200861180406939674),(306,47152719195987748139262007),(310,123155906789409),(312,1053968764427460658),(313,1040432131384664214),(314,124252666609715),(315,34457559077345613054541847),(316,12766232335242790256666),(318,15503646766),(319,1035891143395065898),(320,544757696257672149703024844940),(322,7018013339112960050922479337750534),(323,75264635128894884081279129),(329,1396146674501828646),(330,767611684168065468537604784168),(331,1396146674501730326),(332,1396146124410372118),(333,129205167055002),(334,409860003831472142),(336,1121499123901980838),(338,8892118860333943889953),(347,136354878718135),(348,8523409193480435769459),(349,36574286124867380379582496),(356,139104328728720),(357,1540279456911474758),(358,62565305775826626180014102),(359,842273197286178931),(360,1558296054712582170),(366,1414163272303001642),(367,18136064257743956060880902),(368,940939013525403961419945697309),(369,1414162721943142426),(370,127005874872366),(371,37782510941182860168790047),(372,86441553765684210439544854),(373,12550791327),(384,102265185861665),(388,56825306493165181198278796),(390,1013428677844263113),(391,118211393044513),(392,1135011022429913265),(393,1013423727491358865),(394,517972787932479526),(395,12618117929806504124441),(396,15772025007),(397,2039932),(398,9187518983037898793074),(399,463901001343385614),(400,11437373169657520209951),(401,10551893420373096783894),(402,1049465722005741770),(405,220457719136328),(406,57181517660198),(407,16980508878),(411,37783175096029308653264927),(412,1612345298024849481),(420,74961555096721893122908191),(422,8523328116583991533599),(423,5755866086190589894703),(425,1558296054712647706),(431,56826829549478661405584010258208637000),(432,8322293839),(434,563012631691485213),(435,517963990832963606),(436,76170591772482038731997334),(438,1049459124130234482),(439,71334740847996841953042572),(440,136355549880457),(445,3911088088881178435656),(446,127008291586255),(447,1139539913509298381),(449,8670960626972396986483),(450,76169189527141825707958298),(453,13356357008817132494946),(456,1558296054712647754),(458,4612231017210795745367),(460,309521584070576445756839034909),(462,199018786078797),(463,8043708259925788590112),(465,9298212941231439978587),(466,29319882629923467954479127),(468,1540279456911376406),(469,131951059410991),(475,104575441073425443669098511),(478,123155772473377),(484,1062178850905948235338357096462),(487,16175120567),(495,846825948315481241548315213846),(502,563013732679770189),(506,247715023680618510),(508,12470512455318239862802),(509,282281462117727569246406565910),(511,968387729942511649),(512,120410819158130),(513,120410953375858),(514,6936814367895756473024914393317382),(515,117661972979827),(516,119860996235379),(517,132506923163803),(518,1540279456911474710),(525,37783101309035419481268255),(526,63779392602162),(527,8117553800061971415155),(528,9298276008122253205596),(529,124259109585010),(531,1558295504352788506),(532,124259378307186),(534,58830449360938),(535,12618117929805699014681),(536,73752592536779443454320793),(540,20106885893416393068330141798646513702),(542,17594266599438),(543,53332488683552),(544,563016481593032760),(545,30790016974870),(546,119311441748175),(547,12618009843414642122777),(548,102816619053134),(558,1974392),(563,7708211984171665776226566818062434),(566,10671595553),(569,856757880895007686586643243027),(571,824257699667894444),(575,240187873930742777726315520023),(578,13208949747138566045766),(580,708172733763010338040922243103),(581,12618523262569463603279),(582,1117015867454570701),(583,2454453841690544221455374980022290),(586,37783396492986988374745143),(588,111829881506892948152139803),(589,544983387359035417),(590,413),(591,37783396492986989851140125),(592,66528238829624),(594,129207382008015),(606,522480784801194034),(614,37480131907821365445066780),(621,129207784661167),(626,1058472920589369458),(628,1017933926738837618),(630,420),(631,9298240006268302876786),(632,986407080079573106),(633,132502560841774),(634,1035945567341592590),(636,7140032177226189398194071995605024),(637,517973337956999210),(638,1010267275345448851108805279782),(639,8080619747078285787169),(640,34760196396652087224778758),(641,11409866798),(642,100949106358957323512569887),(643,15090724729618744729614),(644,118211393020063),(646,10551893420373029634070),(648,1067421839284658268),(650,9298276037814301646908),(651,70730646877534465519370282),(652,9150593986729276547159),(653,1062978720179241074),(660,129208120270962),(662,15436898419),(663,15705333875),(665,10552321279929815875606),(666,1035928531555762223),(669,136905640812658),(670,113643491678320666228826199),(672,12987052816778924843040),(674,1040455772025569454),(675,93696215596118192817561625),(677,1040455773099507878),(682,563003285842886688),(684,27506272499040244306853919),(685,134155586650226),(687,11437526291494759424041),(688,3947868971642803986461),(691,481935743771099215),(692,12617969311018599497743),(693,616567892894588971334980010152),(694,623996741834566266351730892914),(695,76171477279255116050219122),(697,1032479775976032704315389599826),(699,48384350765078),(702,1013430876128936089),(703,1013430326775767197),(704,806229552631603247),(708,1058466873409724530),(716,14020088496555383291949),(717,138550948626493),(718,8523413677836462268531),(720,517946946456313882),(722,17594266632214),(724,224308023345251),(731,138554237534383),(732,1116976276310638614),(734,67707889093214920880947226),(736,119302850756630),(737,104576326593708772664172570),(740,35063091916325800731099158),(742,32438948806682),(743,846853145309220565352855535686),(744,10551893412126692425745),(745,134155586912370),(746,134154512908402),(747,136905641074802),(748,1013431426757615773),(749,1017933376915914866),(752,1139513522344231066),(757,846816880043695580120248672326),(758,129757607059571),(759,4243215057748501389391),(760,571996609764109550677930729494),(761,9298276030116244635762),(762,842273746773524594),(763,1819512527466627115),(766,76171477279255118197964914),(767,8043753311868605218931),(770,12987070831177367224352),(771,981870482821472270),(772,940939013525403965817992208413),(773,9298176929482153582706),(774,563013732679901244),(777,8892389116448727556210),(778,37783175023969513712836634),(782,1058473471284658290),(783,63779392733266),(784,3383355),(785,481918149437284378),(786,104576031409769848825667615),(787,13651540942794041221170),(788,846849518089030855946956030024),(789,4464580488031405129753),(797,26105495558),(798,13651153631026661179442),(799,26373931014),(800,26642366470),(801,213308745809960),(802,34456525915544702910005266),(803,27179237382),(804,27447672838),(805,224853617901608),(806,1896072624640409638),(807,3481969),(808,3514655),(809,3547451),(810,1085496717980688557),(811,119857237205085),(814,287),(815,3350811),(816,6288294709540321106910483858055195),(817,129208120172751),(818,18943669410329915909079727572120764447),(819,963870386419859479),(820,842273747646120104),(821,3547423),(826,3318049),(827,216057524879400),(828,218256548134952),(829,220455571390504),(830,859166961513258265664530341919),(831,3187043),(832,544999334170386520),(833,3186983),(834,1116992773346967574),(836,3350823),(837,2140056525022651834408),(839,68727262249052),(840,3023159),(841,113805292617750),(842,3547439),(843,18136064199188913963900942),(844,168778524885032),(845,7626493056676983223126425174900808),(847,1695899),(849,129207382007967),(851,3547447),(852,69823546729544850863652978),(854,1751932692720738310),(855,32989308665882),(856,32644945066126123295170586),(857,37782879731931553494065183),(858,13872496542762679066649),(859,3187015),(860,126456388042927),(861,6125438744705404038538038238920710),(862,378344154972962822),(863,222108463186019),(864,3285347),(865,222656742391880),(866,10551929453568162258970),(867,224306009833544),(868,837755294745616398),(869,21944745990),(870,3763487111394866905094),(871,12618009843415447429145),(872,3911061066183835009030),(873,124259646742642),(874,3481935),(875,3514703),(876,3187027),(878,1837521980254511180),(879,224307956056143),(880,856730678146176996341057290266),(882,3514711),(884,73752592532275843088703636),(885,119857236893723),(886,463919145969901590),(887,563016481593196636),(888,3514715),(889,1062978720179503218),(890,1085496717980950733),(893,6288079354822128305727094372368439),(895,563016481593065532),(896,896306371543924372040243961903),(897,3514721),(898,136899802136609),(899,3473467),(900,8523377665534265466995),(901,396364600662482975),(902,1824024375511933004),(905,416),(906,3449191),(907,3481959),(908,1080983771161567322),(910,8302007698660277821585),(913,108203325485551235583762470),(914,3416427),(915,3481963),(916,7505387883296789250697935456788507),(917,4612194984015730008106),(918,940872213068901052624216424520),(919,409871001766641678),(921,11585118278274758623261),(922,623996741871657931576532697202),(923,13825605729),(924,3416435),(925,3449203),(926,8670811987840037240947),(927,8634112154473709068347),(929,108207494967663784778072111),(930,56826191963904516446953612),(932,102814739865633),(933,481918149437308975),(934,824246153319227537),(935,36573880323514957748928556),(936,4206118888923669422086),(938,1053968764359983142),(939,32989308600346),(940,129205167055017),(941,1008926172963020890),(942,26391433527334),(943,29319845736439718850330655),(944,463901001410535438),(945,53332421484570),(946,86441553801710807428620317),(947,7140032177226632345236223594078240),(948,777500097263769103972054827067),(949,409860003831472150),(950,102816082665626),(952,131956429406352),(953,12765561280206010277919),(954,927837191353401366),(956,307045703955184262902547415072),(959,111829881547431942942285874),(960,9298167939323516395550),(961,129205234262175),(962,8670983144970533838963),(965,7018337710537631101633530939990094),(966,83566574952471),(967,1117015867252736089),(968,9150621011629736509529),(969,532359555005559852862892752910),(970,14020088509751536082989),(971,118761349890134),(972,9298212975317508284491),(973,109412398870107956041179215),(976,544997684231733304),(978,8486430115495793778730),(979,824246153520562329),(980,12322780866295170981919),(981,563013732679901276),(982,544759209075239204665674637457),(983,842273747780182166),(984,563003285641101341),(985,1135026959375073312),(986,66194370657973198062354454),(987,106390084357094681826557981),(989,114852565094406978030247963),(991,62480652945560966867165760774480781391),(992,945838393240854617),(995,7748434218219788238904),(996,16979337295),(997,11437373171306787553299),(1004,70730425516595134570651674),(1013,67707963312575267686416417),(1014,9150593984536695742522),(1015,20771520163811004558456401839370944518),(1019,48384350666774),(1020,126458200178759),(1022,1135030266232520905),(1030,4612167953620597448730),(1038,927828387811295254),(1039,7505070978810781986970028349177906),(1042,59487983428382150590640564383324520527),(1043,409868250168680467),(1045,8338914727845095194738),(1046,1139531116342124698),(1047,9150666051479267565734),(1048,4243233054552609906714),(1050,7261360160768925175141195976376392),(1051,4612203994514123972650),(1054,8265069173412978876431),(1057,86871552294938),(1058,428),(1059,94909975052706117683920943),(1060,4612231017210392829981),(1063,1058470169864003759),(1066,8117274542246364086417),(1067,10551893411576601034759),(1068,123155906756641),(1070,9150666047626010296409),(1071,8634112177563386011744),(1072,716158662750249039),(1073,9298140911124588765262),(1074,12765561280205808680975),(1075,8080516178031825715357),(1076,118761685925959),(1077,1017933926738862194),(1078,8264979067335235330075),(1079,76171182131349938308202610),(1080,119311441690777),(1081,12618036865563303231567),(1082,13872496542763753201752),(1083,986405979695562867),(1084,113652309244507547402813528),(1085,3431468238265322266630),(1086,213858702843927),(1087,123323420671523352985853984),(1088,98967926202513),(1089,129205167079583),(1090,11142315338119445266446),(1091,9150404784419448447030),(1092,139098825392161),(1093,118209782218911),(1095,1540340479873966162),(1096,13893189703),(1097,127008023109834),(1098,74962256293718162583183475),(1099,37782916774041237999403034),(1100,1794255),(1101,1925327),(1102,15772278989),(1103,11437526309087280939033),(1104,128655343083563),(1105,846779546565165170),(1106,63473070155292609173970966),(1107,1695815),(1108,9664602209),(1109,111613048217770),(1110,113809922727967),(1111,1558295504352813130),(1112,8486484176836486152307),(1113,12618090910408166268998),(1114,1121520564580032626),(1115,1040440377856114857),(1116,11142315338119512449038),(1117,123705729663121),(1118,995415378645115086),(1119,118209782210714),(1120,842273197621723251),(1121,14020088512500382261301),(1122,4237642543515028428393852329292736487647207468),(1123,1612345298024603689),(1124,481917599077490714),(1125,837769593967050778),(1126,88521223381088),(1127,121504357154906),(1128,132501755527201),(1129,14020088512500852293692),(1130,1139513522008596634),(1132,3449143),(1133,968391028141899890),(1134,13872496542763753201720),(1135,8634112154473641828406),(1136,3416379),(1137,91277847448039477437923375),(1138,432),(1139,886401642377635721902182293551),(1140,3481903),(1141,990912328974418034),(1142,846782120068758970748452913158),(1143,3449175),(1144,1099002568590942322),(1145,104576326557677776622018591),(1146,896306371617738378730550288463),(1147,9150593984536427307062),(1148,3416445),(1149,4427475311459307946008),(1150,213310893555784),(1151,12766079207357901627418),(1152,8671010161618616500338),(1153,1099002566443196530),(1154,55315034689386229911437448),(1155,12617998514),(1156,12550660246),(1157,7261870225915882372859095769604143),(1158,424),(1159,9298240006267967348906),(1160,842274297670320242),(1161,3416411),(1162,571996610391591634844800704626),(1163,8670960626971792859293),(1164,15503909071),(1165,562982392370012186),(1166,132503433502889),(1167,224855966605335),(1168,1974396),(1169,127005875364010),(1170,86441553675610017862246425),(1172,311),(1173,8338910223695510675570),(1174,13208413754460270542886),(1175,995358745675096090),(1176,9298240006267967332527),(1177,1288114707726852110),(1178,103367622153040725921095702),(1179,1747458784337043547),(1180,1135030266030686301),(1181,129206173802669),(1182,10551929453568162258958),(1183,1121511768487010418),(1184,792727553399988360),(1185,66527433523256),(1186,12322888955435275247623),(1187,12765583798203610046490),(1188,102816753819802),(1189,123705729695889),(1190,234211372563578886),(1191,32340684347767820887670790),(1192,13208332681418425950255),(1193,9298275992726473170974),(1194,119859249930267),(1196,1747449987975569480),(1197,14020088509751603503133),(1198,15772434587),(1199,15772377295),(1202,20106541055307373028807192243696033815),(1203,128658296430691),(1204,777444480735476554943577784326),(1205,11745444009),(1206,16107962512),(1207,109411771653779054783848495),(1208,1017928976990388338),(1209,186372858675272),(1210,8006607588052964614284),(1211,8264938578374802260001),(1212,120960977551519),(1213,9150666051479267508390),(1214,986406526230118514),(1215,918844285683703957),(1216,1121520564311597170),(1217,14765744338),(1218,13893197914),(1219,4612231017210728636476),(1220,1035946125889749142),(1221,2072688),(1222,129207314825403),(1223,1058469622188712090),(1224,15101182096),(1225,972895730905194646),(1227,1058472919582457970),(1228,1013431426891849943),(1229,1058472919582482546),(1230,104576695600647841765367834),(1231,11437445227251558113302),(1232,1099007517198532722),(1234,581901340000777810079152406642),(1235,1843324),(1236,123703179255923),(1237,986406526565662834),(1238,9664602191),(1239,118211594494102),(1240,16107307087),(1242,103366643867762),(1243,123709890977992),(1244,123703447691379),(1245,1058473471284396146),(1248,981902929555538035),(1249,355810211233259542),(1250,68007981018575742270840969),(1251,6288116497256650051988519800659990),(1252,124807925784691),(1253,1000369195234265582234898202696),(1254,1396198901371297830),(1255,4126059831970073725397927969633190445918314540),(1257,5111711969959087994300275121922193),(1258,8265132248550935265313),(1260,91277847249875045982674961),(1261,7505387856700126030729720984199195),(1262,13356005721448725102666),(1263,896304296978686092),(1264,123155772538913),(1265,139098691141665),(1266,3357699280217553043462),(1269,1013430326775996573),(1270,1013430327178428573),(1271,1040449725517127830),(1272,12765709902292852490266),(1273,47834259308566),(1274,14161666199),(1275,87421443293329),(1276,121510397894859),(1278,10671595673),(1279,87971467501704),(1280,126455716888743),(1282,972895730905170071),(1284,109416789487935323655462954),(1289,129204025581643),(1292,1008893738108059706),(1295,1013430876934185105),(1296,3210111814629971255314),(1297,8486475169637500305608),(1301,931043344219167655751412547668),(1308,297140974715081602774772285492),(1309,8560329705974331457736),(1311,94904624852840169098043423),(1317,12765628834750780792858),(1319,15839617250),(1325,477437642238214150),(1330,120960976576539),(1338,9298240006267967611082),(1340,9298240006267967471818),(1341,986399382491603098),(1342,225331384385924658206408327174),(1343,198467486580808),(1350,34457559077345613054541842),(1352,931039717331005828323848421448),(1354,139103053611165),(1356,114852565094406983399596124),(1363,972895730301067417),(1367,129207382007965),(1373,129207382007995),(1376,129207784669403),(1377,127008761258150),(1382,129205234262173),(1385,1845914700889494800027447644577810),(1388,1013430876867133593),(1391,118761684885527),(1394,139100906021032),(1395,121510733349021),(1396,8560329705972183711912),(1398,12618090908207934595091),(1403,65288746528717261354746001),(1404,87971601760283),(1410,87421711761553),(1411,13893156939),(1414,127007486197961),(1416,25995004526041467670028294),(1417,2877899250978227609606),(1418,36272091640008665385730100),(1419,121510599155912),(1420,127006881923177),(1422,7707625170669437038695704552898632),(1423,63140865398124028405534714427599429704),(1424,7707625170669437061222499319775321),(1427,129207314800733),(1429,9150666051479267909830),(1436,100616052662425),(1443,1013428126947156118),(1444,1080987069697146934),(1445,74960116147105199498666038),(1447,14020088505352482938909),(1450,103916399558813),(1451,1842004685268148230),(1452,14020088496554242416693),(1453,1824007878944710662),(1454,123709890822301),(1456,102816485294234),(1461,126456052441258),(1467,1040448076048335047),(1468,8523382168583801094294),(1470,1121523865061097589),(1477,11745411227),(1478,1695915),(1487,1040432681274695830),(1490,1135039063399309484),(1491,14698152095),(1493,1040449725651321031),(1494,8523413693780991590574),(1495,1666447868322136114),(1500,11437499272096421175334),(1506,11585118260682304167978),(1507,3763379007409476485126),(1508,10738720925),(1511,13825351777),(1512,15034073201),(1514,15033311311),(1516,16106922063),(1517,12617969311018801094687),(1518,16107962574),(1520,1080987069696950302),(1523,1085496717980573866),(1524,113260301246479),(1525,20065697798),(1526,986391134678106271),(1531,213862662881379),(1536,1974368),(1537,13892837526),(1538,127008760971335),(1540,15034073105),(1541,15034073232),(1542,6899906535768945041562),(1544,2039904),(1550,74962256293718160435437736),(1552,16107815009),(1553,16711942350),(1554,1843312),(1555,118210050842783),(1558,27506272503543844001349638),(1559,16107307105),(1561,124258908258418),(1562,2072672),(1566,132503232192687),(1567,120960977551517),(1568,13577348635934797389872),(1572,990912328639144093),(1573,13355929156955920621615),(1579,132501755133982),(1581,8892398125847945208020),(1587,725166961718075489),(1588,13356577678601401155626),(1590,2103172047373022330904),(1592,129208053096635),(1598,846818694760842776950768074774),(1603,103367622207080622914215958),(1607,8523238036351483216022),(1611,11437499272096421175318),(1612,842274846889312426),(1617,11437373169657520111647),(1618,8265123242997524987979),(1619,118761685925911),(1629,109412398870107956040917039),(1630,8855220876284485836940),(1632,9298240007368015610001),(1633,1824026575072108616),(1636,1837537373954220104),(1642,15089702393262884872232),(1643,1842038771873669164),(1650,1823983689688825871),(1656,103916131229862),(1657,86441553765684210439553055),(1659,1630416871810228266),(1662,9298001285247925452954),(1666,108202661326189092844003375),(1670,10671595665),(1674,100617059377297),(1676,12618469225971206258775),(1678,104576695519583047935803407),(1681,8043744286519219970071),(1689,103366643785882),(1691,761196308224680076),(1698,940910601039015841510602686524),(1699,65289853400915678606860438),(1700,75263491412736369298186390),(1701,111829881506892948957519927),(1706,104576031436796394391986205),(1710,108203104088588605979025455),(1713,708177872841491411418101317646),(1714,74962256293718162583183510),(1715,83569393541151),(1719,9298140900131283918875),(1721,9298240005716868702286),(1724,96767761948817),(1725,129207784521915),(1727,14905478146905801613352),(1736,12550660129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c187803d17a1 0x18e201ec2330c5e 0xe1c1d685a30b3e 0x202431287bc8467) (w 0x211437888710466 0x162119c14f005e 0x8cc229835106d6 0x640a1898907ca)) (q (w 0x1ffc07488030fd2 0x3e41878037005e 0x8ce010814f007a 0xbc16ac0b300b1) (w 0x1e041d983f486d7 0x200c1f28427037e 0x288a1c3c8450de2 0x5c01883870176))) (q (q (w 0x46c0668059002a 0x2743ea836b0226 0x1ffc017823300fe 0x8407c8143029e) (w 0xdc01e80e90032 0xf400c8ad9061e 0x3a40a1830f006e 0xf6188805c806f)) (q (w 0x8ec119c02f01ea 0x114c0cf80b30442 0x1a7c0138351154e 0x5400b805d13a6) (w 0x216424180e913fe 0x9b4017862d0c66 0x50c01b8635029e 0x2e42b540b38042)))) (q (q (q (w 0xccc1b480150856 0x1ff4101802d13fe 0x53c13680e90166 0x50c31a88590906) (w 0xdc31686330042 0x180424e8746806f 0x8d422b85bb0a9a 0x203c40885df0c72)) (q (w 0x1bc44a3883c8167 0x18020cfc8450e5e 0xae418042038bbe 0x3a40a1851d0032) (w 0x88601b89190042 0x19441f28ca70269 0x140442281bf0086 0x308211dc8050f7a))) (q (q (w 0x255411d42b98c66 0x200c25880190f7a 0x246411087ff01d2 0x1f4a11dc021006e) (w 0xc4119430f9102 0x1e406280f504f6 0x27457b844f0812 0x53c13680e90286)) (q (w 0x27611d80210442 0x3d406682f70b41 0xb5422742338226 0xbc0a180790812) (w 0x84110814f04da 0x2743ea823301d2 0xbc3f480e90286 0x84110814f04da))))) (q (q (q (q (w 0x1ba40dd409d8476 0x8ce11a87d28377 0x162c66082358d62 0x3140dd8333075a) (w 0x5f41bc828304f6 0x5c0fd88090062 0x16402e8997002a 0x3d4066802705ee)) (q (w 0x1fa40a1811313aa 0x24643ff80e91006 0x53c136802f006e 0x27411d80210442) (w 0xbc0a182d4813b 0x884136809d029e 0x6e406441138042 0xf2030c01500c2))) (q (q (w 0x50c08980610062 0x27403b814f005e 0xf6010822104da 0x5f419981fd06dd) (w 0x16402e8015002e 0x27403b8079007a 0x9b40a7802f0476 0xf601081430442)) (q (w 0x9b40a189750235 0xf2c3964061829e 0x23e41f5880507a2 0x67c38981bf06f2) (w 0x2cc19a80cd0fa6 0x2ec05e84550222 0xe9c258814f0286 0x224c3ff84790666)))) (q (q (q (w 0x2a5440885df162e 0x120c407826d0902 0x6445e805908fa 0x50c0308b171126) (w 0x200c2408479006e 0x53c136802f01d2 0x186010803d08fa 0x12c454a88d31021)) (q (w 0x25bc404409d84da 0x1eb44e9858b0b46 0x1c9447c809d075a 0xbc3f481430e26) (w 0x169a04ec14f04da 0xeb41bc858b046a 0x21544ea8809019a 0xbc40180190046))) (q (q (w 0x44e3ff814f04da 0xeb208dc58b0169 0x53c136802f13aa 0x2cc04e87d2833f) (w 0x46c0cf8b17020e 0x7ec01888110226 0x1ffc00a80bb017a 0xbdc48c805900ba)) (q (w 0xccc407802f00c2 0x9b40a787e91006 0x11f423c84810906 0x840748143007a) (w 0x7c1104015806e 0x5442c81450296 0x44200ac1430042 0x5f200fc0770606)))))) (q (q (q (q (q (w 0x39c69940219a6e 0xc61368015060e 0x50c073801f0041 0x53c1368859002a) (w 0x9b40a7802f0062 0x8625886fe803f 0xbc23a85d90501 0x138418688bc8063)) (q (w 0xde28e8b5d09ae 0xc401b89df0899 0x540a180e7005e 0x7c05481450296) (w 0x11f40a1871c8063 0x14442f64037803e 0x20240f38201059e 0x203c40585df0f56))) (q (q (w 0x204400a86350c6e 0x3e43de807d0c62 0x7c0188787006e 0x1e1c23e8a1f0962) (w 0x7a018c01f0062 0xc41ff80311322 0x115200ac0151b22 0x13b200fc453088a)) (q (w 0x6fa018c4390c9a 0x259201bc5a515be 0xcaa01ec76b078a 0x23ec35582fb0b32) (w 0x9ac5ac4059857a 0x11642e4405980b2 0xea202ec3e90bc6 0x1c14c406186ae)))) (q (q (q (w 0x1f6230843e80ef 0x27647e86b70689 0xa62059c0cd0f69 0x10c5ab40bb8486) (w 0x3a606d85a4817b 0x83a083c24b0531 0x1f4a089c1ab034e 0x1db43e9411b845e)) (q (w 0x67e3ac87d28297 0x6e64aa810b1005 0x19640280650f79 0x15a20ddc4890fa5) (w 0x7f6422843d0dca 0xce2110c29b0fa5 0x8be61686490b52 0x10120dec1bd0fa5))) (q (q (w 0x1b941ab80090736 0x1fdc2d2843d087e 0xd9c4198235908a 0x9ee0bf82968477) (w 0x1b94459835706bd 0x173a140c845087e 0xe6c26183cb12e6 0xa6e276843f11de)) (q (w 0xaf60c786470d0d 0xaf216ac86d1065 0x92c64b82990566 0x4a2183c8e50d4e) (w 0x167460e430d91de 0x41e04a81068673 0x2c4a1a2c4610aa9 0x247c36e435187c6))))) (q (q (q (q (w 0xd7e14080390ec6 0x115c08f892f0a39 0x1b940a188b313e6 0x2e7a1b4c3ef108a) (w 0x11843bc41f583ea 0xdbe04a85a486d7 0x1f4a1c3c0950fa9 0x9cc0fa421d843a)) (q (w 0x169403f81f58332 0xe9e10282e484e7 0x1f9a1d6c3cb12c9 0x169443284b7074a) (w 0x201442286510262 0x244c3178955074b 0xe9e40183a70e26 0x2d41ca81f30219))) (q (q (w 0x109c1ba862f1022 0x203c1f780dd0c4a 0x5440088030fd2 0x23842d68531074e) (w 0x70205ac7131226 0x43605a87d312aa 0x1c4429183951241 0xba431280930c92)) (q (w 0x1fa440783ef08e6 0x14c408680151002 0x1b9432887131226 0x200c05a87d3108a) (w 0x2d4317817a816b 0xf2c2478566821b 0x18143fd87f50a82 0x36c6b783c5096e)))) (q (q (q (w 0xe9206dc2d501ba 0x2d408680db04e6 0x211438187131226 0x8c3f6410d8c5e) (w 0xb5406d807f0aaa 0x7044e18cf31ac6 0x1c0c08687d3008e 0x47431788450ca2)) (q (w 0x347440240b5816a 0x3743ea809507ea 0x5440087131226 0x6fa06dc20504fa) (w 0x244c25b89f1024e 0x201400a88010e26 0x36c3e982e90126 0x2114328862f1022))) (q (q (w 0x5440087e901ba 0x2d631b8803016a 0x1fc04a80231001 0x43647f880081b7) (w 0x37438989131232 0x34641dd41278fd2 0x94c672869c82f7 0x24ac4cd817c83e7)) (q (w 0x9e2129c529071a 0x211437883bf06e6 0x200c4aa862f1022 0xf0205ac0b50ffe) (w 0xb562308279869a 0x9ce0e082730fa5 0x11fa1d2c87d0c85 0x3d201ec03d08de))))))) (q (q (q (q (q (q (w 0x5a42278409084a 0x24641af880081eb 0xe9e06e83af0a62 0x2721d9c4610389) (w 0x4d41ac800908b6 0x19ac28689f306ce 0x1bc4213839711ca 0x2608583ef108a)) (q (w 0x1c242cd8b5d01e9 0x2004402863108fa 0x25401e82f70f0e 0x1fc3ea88cb124a) (w 0x1dac139839f0cd6 0x200c08e87ff11ca 0x71201ec7e912aa 0x1f543b5809d812a))) (q (q (w 0x200c093803c81eb 0x19cc1ea815a807b 0xf4417480930006 0x1bc4472866b08e6) (w 0x211437280151002 0x25442b83068007 0xc5c00182e50faa 0x19ac37286f108e6)) (q (w 0x14c43ff88e5108a 0x20041f787e912aa 0xc0407b8803002a 0x5ea001c11d007a) (w 0x2004407880508c2 0x22144044127802a 0x167415f817f03f2 0x90c28f82a30552)))) (q (q (q (w 0x18c4408863d072a 0x4ac3c38373024e 0x48c04386950e72 0x1c4c37286f100fe) (w 0xb94422800911ca 0xfbc3f489550a62 0x200c01e80151002 0x203c05a880b0006)) (q (w 0x1f5433e88fe8013 0x5440080030012 0x1fa4407880b007a 0xe05a880312aa) (w 0x199440481b717a9 0x200c298828904fa 0x1b6c1fc40098fd2 0x202432482631496))) (q (q (w 0x10c06d808b012a 0x211414e876b0de2 0xc3ff80090faa 0x202c3f489551006) (w 0x24dc3af4009816a 0x32ec408403d900a 0xf40db86311012 0x339431d870f0a4a)) (q (w 0x1dac3928041011a 0x24644008713053a 0x200c001853104fa 0x2405a880b0fd2) (w 0x200c3f4800901ea 0x28c67887448013 0x7d44408027005e 0xf60cc821f1246))))) (q (q (q (q (w 0x26ec561897f0195 0x1e6a065c4e50a52 0x18c438888110a4a 0xde41e480430c92) (w 0x20140db880904c6 0x1bc4392847307a2 0x2114389866b0dca 0xc29887ff11ca)) (q (w 0x2d440589551006 0x3d600480151002 0xb4065819704a5 0x216407c80150286) (w 0x1f52093c1b7029e 0x1184093817b84f2 0xc08e81b7100a 0x54400880f016a))) (q (q (w 0x7ca05ac0f50012 0x48c134840d07e2 0x9f400888c90c46 0x5440085310512) (w 0x1b9447286530d2a 0x11840bd8127908a 0x20044048803100a 0x17c3c3417b802a)) (q (w 0x4401d84690ede 0x14c4144827d024e 0x194c34a80f90286 0x54400811d11ca) (w 0x49e028876e8023 0x17c19a842f0f0d 0x2541fa81270782 0x1b940bd80110faa)))) (q (q (q (w 0x3d405a8809108a 0x200c4aa87e9101e 0x50c00a880101f2 0xe08e80030012) (w 0xdb2004ccc31395 0x13a414f89bb12ba 0x1cb2008c5290046 0x10fc408846b0bbe)) (q (w 0x12b41e584b109be 0x1b2431080cd0ea6 0x15c408e8be90382 0x2d63ff880f0fd2) (w 0xd2c22683e50839 0x18c3d18ae70902 0x92c31788110bbe 0x1e8a07ac7e90faa))) (q (q (w 0x18bc4088063155e 0x92c407800301ea 0x8d2031c7e90faa 0x18c4008461012a) (w 0x2d417287d500ca 0x20144078003023a 0x18e001838f0b5a 0xa6c06c84c31441)) (q (w 0x1ffc0e083c5087e 0x9f41c381fc80cb 0x2044400846100ca 0x1244031862f0c26) (w 0x201440787e90006 0x22644028c210ffe 0x2d631b80638006 0x134453a89f90bf9)))))) (q (q (q (q (q (w 0x18c456080f58a52 0xc0318011016a 0x100448040118a52 0x129458689b6816b) (w 0x26a430f41278712 0x345ab87110a46 0x12b41f283730f52 0x33426b86d70956)) (q (w 0x270c0e086c9108a 0x15c4298811d17d2 0x203c3f480630006 0x166c469417b8ffe) (w 0x12c426b84d5119e 0x260a0fac50b0922 0x18c4408863d07ca 0x13b43a9873b03ea))) (q (q (w 0x203c00180630c42 0xb943f487d50496 0x46008817b82f6 0x1f5406d84db0ee9) (w 0xc0bd85290022 0xc0318127023a 0x103422d8a208023 0x36425583e513e6)) (q (w 0x1b94328850d019a 0x36e1e38063908a 0x10320bdc4d70af9 0x1b94396807f07d2) (w 0x188442289050ea6 0x11841e8823902fa 0x1d4c39641f98bbe 0x17410fc5df0c42)))) (q (q (q (w 0x7e43ea80950496 0x5c408880b046e 0x2b9c26f83d106aa 0x53c42c81430962) (w 0x544008805023a 0x131c10f41f98ffe 0xf2210fc3270652 0x187c20f823586e6)) (q (w 0x28ec03c851f018a 0x5f2129c8450666 0x94c00b8905046e 0x87c031807f023e) (w 0x110430082ab0a9a 0x188440887470bbe 0xb9411c8be90c5e 0x11840a788590286))) (q (q (w 0xe0c3ff8801100a 0x203c08e830103f2 0x5400185710fd2 0xc1a00bc5ad0022) (w 0x87c19e83f300c6 0x254230870b083a 0x18bc40885df0496 0x14c42d680170faa)) (q (w 0x1ffc40280151002 0x203c08e830103f2 0xc2b880110fd2 0xc44c88051842) (w 0x1b94447861c802f 0x1bcc437884518b6 0x13742fe83e50946 0x200423084d909be))))) (q (q (q (q (w 0xc557880f002a 0x44402811d0602 0x135c5574017802e 0x4740088301002e) (w 0x2c5e340118006 0x36445c8885034a 0xb941398be91386 0x1ffc298811d0512)) (q (w 0x21fa00bc8e50d2a 0xf141e586c708d6 0x2ee40d4829480c7 0x18c3448cd70c06) (w 0x92c2ef87950d66 0x236400b87d51242 0x1bf43a3875309da 0x203c40487ff093a))) (q (q (w 0x308429880110fd2 0x5fc2a541a9900a 0x14bc1728be9110a 0x239434a88090fd2) (w 0x1acc06684fe83f3 0xfcc19e83071062 0x2545ed870b07ca 0x2114372811d0496)) (q (w 0x1f5210fc0151002 0x2004230821f03f2 0x20143ff81a9002a 0x4743f4880f1012) (w 0x6a600880030a62 0x20020c8c6870321 0x22640d441f985aa 0x131435e41a98006)))) (q (q (q (w 0xf1406780930796 0x33e13989c3087e 0x1fc22b823d0645 0x136426e89af0d52) (w 0x100c4c184b115ce 0x8de4be8800843f 0x1e542c985dd1411 0x2cc2d2423d839a)) (q (w 0x254129c4610167 0x166c34b87a284c7 0xc0d4862f043e 0x20243f481cf100a) (w 0x4745f487ff0022 0x1064548421f84fa 0x1d1c35684cd0e36 0xf2c032843f0126))) (q (q (w 0x7f424e83c50382 0x87c4008461019e 0xc24885310b5a 0x201440787e90352) (w 0x2014610827d0ffe 0x36419e8bc680cb 0x2067c50d0752 0x188c46481f104d2)) (q (w 0x8540d280cf023e 0x194437286950422 0x2004230884511ca 0x1ffc5f48065002a) (w 0x203c0d48531023a 0x9f40e78289100a 0x226400888090fd2 0x2f42d240018006)))))))) (q (q (q (q (q (q (q (w 0x22c3244065887a 0xd8205ec0650122 0x1f543f480bd00c6 0x33e24e86fd0ffe) (w 0x10b40bf82db0531 0xed42a4851f0792 0x13642b185f30762 0x25427688d915ce)) (q (w 0x21143728bdb07ca 0x14ca0f8c70b066a 0x7c425582a5019a 0x1ffc40487e90c5e) (w 0x2540a7826d0ca2 0x1b943ea8bdb07ca 0x544008461108a 0x6a408e8001019e))) (q (q (w 0x203c40280030022 0x33e40287ff17b2 0x203c48c82631001 0x43ea81a9900a) (w 0x7e20f8c003019e 0x1f544078805002a 0x600080cf03e2 0x5c40440cf8c6e)) (q (w 0x1aa200bc0110fd2 0x260c26884d31332 0x6940c841f18806 0x24c44282110c8e) (w 0x9cc4e1869501b2 0x2fa40f8880111ca 0x202413e87ff039e 0x14c408e80170fd2)))) (q (q (q (w 0xa2400080110006 0x5fc2ce897a802f 0x2fa43f48809110a 0xce447287d30d2a) (w 0x4408e852f0c6e 0xbec46241918002 0x193c39387530eae 0x36c383849d023e)) (q (w 0x1ffc4058811039e 0x1fa4407880904fa 0x3e426b86370c62 0x5c00a88010322) (w 0x440018531023a 0x226400140178002 0x11f42784017802e 0x1f543c6868481b7))) (q (q (w 0x69666b86de8323 0xc8403f84570f2d 0xf940d28c970882 0x2a6431e82fb0822) (w 0x92c31888110a2a 0x202440787e90002 0x12743a987d50ffe 0x44276873b11b2)) (q (w 0x696067880b002e 0x12c42ee87691001 0x3445a7860d0d8a 0x16343f487a30b36) (w 0x149439541f19022 0x169403282db0e22 0x6463ea878d0322 0x1c4425685250715))))) (q (q (q (q (w 0x1962d28065019a 0x1fc04a80db1001 0x7c426b819100ca 0x202c0d286311022) (w 0x19443298725019e 0x211447287130ea6 0x20243ff87d5093a 0x4400185310fd2)) (q (w 0xc44c80170002 0x33e22b8a1e80cb 0x15ec00382d907e9 0x132c3418397031e) (w 0x104437c81070c86 0x1c9c66b88d90566 0x13b422187ab083a 0x1c1c2c682f905f6))) (q (q (w 0x92c07b85df0836 0xc04408880b0a2a 0x18dc3f4880f1012 0x1244298811d0c62) (w 0x428580110006 0x1f5400a8801012a 0xe2a06dc01700ca 0xf9459584a70a3e)) (q (w 0x115c3858bdb066a 0x211439386e50a3a 0x2024408880b0e0e 0x135c31b86310fd2) (w 0x20043ea80db01f2 0x5c0328143002a 0x47400180110002 0xe3ec88328003)))) (q (q (q (w 0x1b4200bc3e50e51 0x42c479808d072e 0x11bc3964065800a 0x1d4c25b855508d6) (w 0x164c2bc40db893a 0xe94636418f839a 0x13ec16c81ed0b4a 0x9ac2768715118e)) (q (w 0x33425689548323 0x5d40418080834b 0x64416c81ed0b4a 0x13b438a88c709f6) (w 0x229c242408184d6 0x1ffc2768715101e 0x6464af89548107 0x200c4aa85c30b99))) (q (q (w 0x16141b98389038e 0x211437887e90b06 0x24b4104813083e3 0x31041e083350322) (w 0x1ffc04181f10b16 0x202c296880507a2 0x12743988807101e 0x13b438a88450ca2)) (q (w 0x204431880011242 0x20b400b81a48323 0x255406887a309be 0x13b439d87e9019a) (w 0x1f5200bc7130e4a 0xf2c4b281a5816e 0x73c1a841f98ffe 0xebc583827f104e)))))) (q (q (q (q (q (w 0x20241ce87e903f2 0x3c19a87130e4a 0x201c2a789670a6e 0x2f3a007c4ed0e2a) (w 0x121400788031132 0x169427687151016 0x259c40480170262 0x30d442286511022)) (q (w 0x203c40889210322 0x84255400f8002 0x187c2e383e505ae 0x334276873b0bbe) (w 0xb5c31384aa8043 0x177c37786190962 0x54c3ea4191819a 0x7f603180bd03f3))) (q (q (w 0x6442c581f10ffe 0x203c3f4852d0042 0x12743a986fd001e 0x8600084ed0e76) (w 0x1f043ff864910fd 0x187c1f2806b12be 0x1fc24e86fd0bbe 0xcd45534209800a)) (q (w 0x335c0d387d50a72 0x330c664878702ea 0x118423784711002 0x1d3c301860108ae) (w 0x230c26384c305f6 0x177c3f486ef0c32 0x1c5424e87530e8e 0x93c324421f89da)))) (q (q (q (w 0x71c3ff85cd00c6 0x87c2c5858503e2 0x169409880050412 0x14b406d88030042) (w 0x3c2ef88070fd2 0x194424e86fd101e 0x16b42b88001108a 0x335c0d240219802)) (q (w 0x11ac23785970d8e 0x1d1c46e821f07ae 0x201c4058681093a 0x203c00785df0002) (w 0x1e1c466851c834b 0x6442ca8597003a 0x255406881f50f46 0x1cec24e87530fd2))) (q (q (w 0x76402845709da 0x1dbc2e880650f2d 0x32403c89c50812 0x18243d188cd018a) (w 0x12743a987e91006 0x201447286530de2 0x1fc42286510262 0x287c3b740658b4a)) (q (w 0x7d44af87ff0ba2 0x1694055878700ca 0xaac0d28805003a 0x202c34088dd08ae) (w 0x177c40385710042 0x1d4c3a3880f001e 0x44228651093a 0x74096873e803b))))) (q (q (q (q (w 0x1fa4407800f0bbe 0x163404040218002 0x84405851511ba 0x1d1c00e89671012) (w 0x440387e9093a 0x203c00785df0c22 0x761e08820801f 0x86058812507f5)) (q (w 0x19603f8095046d 0x26240f283e5076d 0x13b438a88450de2 0x31620189888103) (w 0x24d2096c45b0dbd 0x2c9c2a04191812a 0xcec0f287d2834b 0x79627687150382))) (q (q (w 0x12dc2aa8457006d 0x21c44c9833283e3 0x9640c9817c83eb 0x9da104c2a3054e) (w 0x1d8c0df85e508de 0x1dac17380db0aaa 0x12dc166421f896e 0x200c10f87e8846f)) (q (w 0x30042d6857112aa 0x87e007880f1242 0x149c01b867f12b1 0x20c400845708de) (w 0x3c1e8836b0ef2 0x25544018807101e 0x410f880b0ae2 0x11ac1bd4037900a)))) (q (q (q (w 0x15544f883d108de 0x203c4028763006e 0x200c405857112aa 0xde10f88450de2) (w 0x1f4c0f280811001 0x201c08e87ff17d2 0x1dac03f829d12aa 0xdc31887e91006)) (q (w 0x6fa01bc89b0002 0xb9c237846b04ee 0x1dac40887b3096e 0x1f52040c8030ec6) (w 0x11ac05b88fd10fa 0x18bc405877908de 0x3c3b180810c22 0x1dac4aa8807101e))) (q (q (w 0x20600087e91006 0x14c3b7816d1af1 0x16343d18c410446 0x202c318881105c2) (w 0x194c04088050c6e 0x239439887530de2 0x202414e849d108a 0x203c3f48803006e)) (q (w 0x1f5201bc001100e 0x204403180b7017a 0x1bf43f4862f00a7 0x2014000880f093a) (w 0x257c4028c210ffe 0xdcc0104081806e 0x135c2c484ad1002 0x1fa406680d10f46))))))) (q (q (q (q (q (q (w 0x26bc4d240218922 0x79440040838806 0x842d2807f0106 0x201c00787ff0c62) (w 0x257c04080370002 0x11844394021806e 0x20b447583e51002 0x3443d1805309be)) (q (w 0x1bf440387e9019a 0x14e42286e5093a 0x115c31787791015 0x262a040c61109e2) (w 0x1844040880106d6 0x2040fe88108103 0x1fa402985a500fe 0x3c01b8807101e))) (q (q (w 0x14e000849d0dfa 0x14c040c8990ffd 0x135c3d14053806e 0x20e06680d10956) (w 0x20c2d2807f0189 0x1efa041c7e90806 0x18dc324880b025a 0x20041fd808d0126)) (q (w 0x124440387ff0106 0x2114372849d0e8e 0x14ac02988051132 0x3c40780370042) (w 0x24c142400f8002 0x19442f784730432 0x8642286f10dca 0x20ec410833b06d1)))) (q (q (q (w 0xde00a880110a2 0x10c376846513c9 0x200421380b10246 0x11945694043802a) (w 0x10c249887313e6 0x1b9423984bf0976 0xcec42286f10ca2 0x28aa029c0151002)) (q (w 0xb441f383750e1a 0x1bc424e8747037e 0x1b043a0870f108a 0x1c3424988728107) (w 0x1c3c041839b0086 0x200442286f10dca 0xe6c0214083802a 0x1bda021ca4b06f2))) (q (q (w 0x24b2046c4cf0656 0x10d409a89e5000e 0x8ba05ec43708ca 0x1bc402186ed0126) (w 0xfc42768715108a 0x149a062c0151002 0x211437880430106 0xf1c05e80c48087)) (q (w 0x1c5432880151002 0x1bc416881bf09da 0x115c4f64083908a 0xea2062c40d017b) (w 0x115c24540bd817a 0x2c41b989ed094e 0x50c19d80bd0246 0x211437280151002))))) (q (q (q (q (w 0x1c2c0fc40bd89ae 0x2004407880508c2 0x3c00080150ff2 0x48e453870a81a3) (w 0x2004407880508c2 0x34415b87d5002a 0x20a068c001001e 0x12142a7804300a6)) (q (w 0x13b431b87151016 0x200440189550042 0x1ffc0688807101e 0x400780150ff2) (w 0x14e4b384848087 0x1ffc02180bd100d 0x47400783010002 0x200c086804381a2))) (q (q (w 0x5442286f112aa 0x10a42f94083801e 0x12c4242851d0a3e 0x109c16883e5114e) (w 0x50c31883bf06e6 0x1c5442286f10086 0x203c041863709da 0x3c40180d112aa)) (q (w 0x3e02188990002 0x69c15e40438c66 0x114c1fe8baa8107 0x20c14c40bd889e) (w 0x20e1258c9701b2 0x3460bf8b191285 0x2f2086c3e50c51 0x123427240bd90e2)))) (q (q (q (w 0x2d437a8332823b 0x89400940b58a52 0x7c44004013844e 0x104c1fb412d85ce) (w 0x2c7a0f2c5cb0b8e 0x15ec1b984ad0962 0x1c4c392849d0ea6 0x63430641f98b1a)) (q (w 0x7e416d82d9039a 0x94c06c84ed11b2 0x33404a87b508be 0x190432d804a831b) (w 0x9a40f981308097 0x188c2d2865100d2 0x63a0e6c8451192 0x1b2c1a1418f8a4a))) (q (q (w 0x7ce04a80910116 0x1041268247129d 0x13b446c843d0532 0x2f6c28787aa83fb) (w 0xa5a10fc3e50bba 0x62402082990ea2 0x7ac1138698845f 0x1b418f876104aa)) (q (w 0x191c2fb406d8242 0x49418f876103d6 0x7d2090c08b0122 0xccc1a38871140a) (w 0x4bc117813283eb 0x1962097c66b0d4e 0x352a024c0490c7e 0x712099c09714b6)))))) (q (q (q (q (q (w 0x8be42287030a82 0x36a127c7b51001 0x1a7c09e40db8bbe 0x4f40138b6a84ab) (w 0x9664ae813c804f 0x3be077838f10ed 0x1bea131c4610731 0x2004291871119ae)) (q (w 0x12f42e382fb07ca 0x14c42ef84950c7a 0x1cec47286a70496 0x1a9c2a3426b89da) (w 0x149421642778dce 0x330c1d8833b0e1e 0xf2c23085410536 0xa6a13fc8450e06))) (q (q (w 0x13245a742858aaa 0x242a14dc58d052b 0x239427686a70e2a 0x2262348088853b) (w 0x2c52152c54f0c55 0x64c3e942bd85fe 0x78e0f187d28327 0x1f4a0f0c1e10fa5)) (q (w 0x6543e941998332 0x8c611887d2832b 0x1f4a116c22d0fa5 0x25ac3e9423f847e) (w 0xb361028ae8857f 0x1f4a16bcb6b0fa5 0x8142a242d99182 0xb9e1028bac85cb)))) (q (q (q (w 0x1f4a174cc3d0fa5 0x81465e43019246 0xc9e64c87d2860f 0x1f4a18cc3190fa5) (w 0x7543e943299a2a 0xcae20587d283ab 0x1f4a199c91d0fa5 0x31c3e943398b6e)) (q (w 0xd0e1028a00818f 0x1f4a0cec2050339 0x7643e94347909e 0xd2e23b87d283b3) (w 0x1f4a102c2051229 0x1ae43e940af815e 0xbae17587d286a3 0x1f4a1b0c9310fa5))) (q (q (w 0x75c3e9436d905e 0xfe01f87d283af 0x1f4a09bc1370fa5 0x25dc3e943759716) (w 0x82610487d286f7 0x1f4a013c0270fa5 0x54400403d807a 0x19b45fb832c8707)) (q (w 0x15402882128713 0x1aba1c5c15900a3 0xb7207dc0ff01f6 0xabc4e781c905f6) (w 0x110435386530e76 0x3fe12588e509da 0xbec11e82430e95 0x15602a89d8847b))))) (q (q (q (q (w 0x20021ccc23d1189 0x118c0e2439b83ee 0x34619a80d0838b 0x24b21cfc00f0f79) (w 0xe961e08189066a 0x18bc1d8c89b17b9 0x724112820e876b 0x153c47280310d2a)) (q (w 0x119435e40318312 0x7d646d81f4876f 0xa1209bc289026d 0xa1640087f908c2) (w 0x14e418f855719a9 0x914324833f000a 0x1a9c149829700d2 0x624276871511ca))) (q (q (w 0x1141248648848b 0x72417d831f05ba 0x18c09b824519ae 0x127447286fd0ca6) (w 0x2014408889b0ffe 0x1161da87e9100e 0x6cc1e989f70edd 0x226c3ff86ed00fe)) (q (w 0x91640383830512 0x19dc33783d902b1 0xb7c17d82fd0e9e 0x179c03f809715f2) (w 0x128414b85570bca 0x62423081431286 0xe0c47286a70a8e 0x19dc337838a8493)))) (q (q (q (w 0x239434a82fb05fa 0x1184122839e85bb 0x203c40280450706 0xa4a122c631008b) (w 0x23745dc827584ea 0x2394353849d0e8e 0x153c0c485370a3e 0x200216fc4ed0e2a)) (q (w 0x1fc21d845708a2 0x18f414c868107ca 0x2394353824b0bbe 0x1c5449683350e76) (w 0x26c5a3433f89da 0x30c19f80311002 0x624496833505be 0xa243f488071022))) (q (q (w 0x9141cf80450ae2 0xc609b84ed0e2a 0xc440586370089 0x15345be4031901e) (w 0xcd41f28539083a 0xa6403f8453089e 0x13b438a88e50d4e 0x1142418786808b)) (q (w 0x4de31a83b0808b 0x257c5ee42458062 0xcd42d78538867f 0xf741eb83c1163a) (w 0x1ecc4018189096e 0x1d4c403880b1022 0xe2e2768715093a 0xee6401895503e1))))))))) (q (q (q (q (q (q (q (q (w 0xc601886330489 0x143c22f81a700b1 0x1c2c083832100ba 0xe0c40287bd012a) (w 0x12743a988590152 0x16612588e50d4e 0xa0202ec163015d 0x203c402880308c2)) (q (w 0xebc0188531015f 0xc448c895f1002 0x9164fe8786834f 0x69c5ee43c98f46) (w 0xc400887bc834f 0x1fc45d89ac87b3 0xa640bf823e87d7 0x1a9c44d87ff07d6))) (q (q (w 0xf64405824b11ca 0x200a1f5c7e90762 0x177c15d84b701de 0x18bc01f88111002) (w 0x3bc4fe80c281df 0x2002077c80f0512 0x18bc01f881104c6 0x203c40280ef0f46)) (q (w 0xf643f483eb0062 0x27f40d9868481df 0x2782131c3830512 0x92c13183bd00ba) (w 0xf641f580ef0fd2 0x3bc31b83ea81df 0xf440d280ae81df 0x202c402880f17ba)))) (q (q (q (w 0x195c1178c20834b 0x200c1f2857e845f 0x18c4408826b0c7a 0x69c12587bd0ae2) (w 0x1fa4276873b101e 0x200a131c0310022 0x18f448d84b114ca 0x18c440882651092)) (q (w 0x13b439d82630f46 0x69c3f4824b101e 0x4a40478132834f 0x23e1c180151006) (w 0x4ce40885df01fd 0x2014230833f011d 0x211437283830ae2 0x191a047c4ed0e76))) (q (q (w 0x148c14c870f030e 0x3fc2e383f3086e 0x18c440885df0c7a 0x13b4353873b011e) (w 0x1fa4407824b11ca 0xc407785310ae2 0x402047c1a70706 0x3fc35a83e508ae)) (q (w 0x18bc40885df0c7a 0x92c01885310ae2 0x1cec3f486210e8e 0x18bc09940ff89da) (w 0x15c407f880108c2 0x1fa404780ef0a62 0xc400887bd101e 0x18dc04740ef900a))))) (q (q (q (q (w 0x39453d408f81de 0x25c0c3829881df 0xa5c34885b481ff 0x88c2c5854d10ba) (w 0x293c30e85f102fe 0x30c225823f0632 0x8c03f809b1202 0x23c3de85290512)) (q (w 0x292080c0310022 0x904099c14102c6 0x5f40cd895d04b2 0x18bc0ec836d032a) (w 0x40440741958a52 0x1ef4318862f032a 0x23c14480310022 0x14a410280228203))) (q (q (w 0x1adc08689a0832b 0x12844ac86e50bba 0x200c42283dd087e 0x118429883af12be) (w 0x2014317880b17ba 0x23c08081951002 0x83a086c2890062 0x5fc2d98cd70392)) (q (w 0x574065869b0d8e 0x12cc25a87470d2a 0x23941ee822f087e 0x257c1bf8803093a) (w 0x14a4317880b0c22 0x4040ca880108c2 0xc404780110f7a 0xb92065c2890186)))) (q (q (q (w 0x66e03f83a9066a 0x201408680cb17b9 0x18c440787e90c5e 0x43629483388197) (w 0x3940a0807f0f69 0x11843d887b30f46 0x65440088051022 0x5e412f856e834f)) (q (w 0x14a405a8563059a 0x69c08640b5821a 0xc404780110f7a 0x351a0bcc0cb0512) (w 0x90c39987a302ba 0x5e440741a78846 0x2d407a86a282f3 0x6540bc80f5836e))) (q (q (w 0x443de80cb021a 0x32e04782890062 0x239425086a704e9 0x5fc2a689ba82f3) (w 0x65629481791286 0xdc44dd81b50599 0x66c06441b58a52 0x65437282ab0186)) (q (w 0x203c4028461108a 0x18bc0da83830286 0x5408e81010a52 0x23c14480310196) (w 0x69c39a41018c62 0x3240da80b51006 0x65415580c30336 0x211423086530dca)))))) (q (q (q (q (q (w 0x203c402881111ca 0xe0c0a185290fd2 0x443de8101021a 0xc40658015023a) (w 0x40407a808f0512 0x23c3de80cb002a 0x4601882890022 0xc60ab89fd0779)) (q (w 0x1ef440284b70371 0x1bac3678244811f 0x2044401861507de 0xfc40080b5900a) (w 0x204411b88028197 0x4dc00840f5900a 0x2f72008c0110c66 0x229c18a41019132))) (q (q (w 0xa245c682d6821b 0x3941c2411d97ba 0x18c408e4137819a 0x20444dc873e82af) (w 0x474008828902ae 0x16c4625411d8fd2 0x20244b3874311c6 0x1fa414488071016)) (q (w 0x13b438a88e50d2a 0x47400887130e4a 0x22540578800823b 0x2f7429883af1132) (w 0x4408e852f0c62 0x1b14003808282af 0x1e0838095127a 0x200a041c62d02ad)))) (q (q (q (w 0x1e8c07d80d70292 0x1ef424d878713fa 0x1fa41258001101e 0x474041862d0706) (w 0x201448c8bce8107 0x200431a80d79016 0x14c43de800f000e 0x2394353866b023a)) (q (w 0x226461040078fd2 0x47440280cb01f7 0x1c42286e50106 0x9142cd40cb8fd2) (w 0x4440785150936 0x20040a4c6350106 0x1c041811d007e 0x1e06587e90496))) (q (q (w 0x17ec0bf8c0500b1 0x14bc3de800f020e 0x4447286a70706 0x1fa4041811d1022) (w 0x43de4059800e 0x602c8635023a 0x1fa409e81370169 0x211437283830286)) (q (w 0x1fa4125814880b3 0x1c00080590706 0xc6c00740018106 0x202c40487bd0836) (w 0x1e00880010fd2 0x125c1f284a91005 0x33454c863d0962 0x1094203405986e6))))) (q (q (q (q (w 0x2d626f882d022a 0x32e223867502b1 0x203c6088b05185d 0x211c066857b00b2) (w 0x92c0e788310b1a 0x202c40480071022 0x194c24e87530fd2 0x1c94276873b11ca)) (q (w 0x20c00880010e26 0x10fc20b85e88003 0x9ec1ba40078f56 0x40c3d1405980fe) (w 0x1e1c40183e513fa 0x2004238882b12e2 0x2014407836b0ef2 0xa243de8611100e))) (q (q (w 0x1bc429580010fd2 0x202c008800f108a 0x40e01387bc8107 0x41e0a1800f0512) (w 0x20a08ac53d1009 0xd044a6411d820e 0x1f2c15982af044a 0x62416f88e3125a)) (q (w 0x1a9c34a8807101e 0xe0c276871511ca 0x20c40487e9023a 0x35c041c80b0022) (w 0x27f42238786823b 0x22641e0822f066a 0x1b9408e880117ba 0x20c402880f108a)))) (q (q (q (w 0x16c610411d873e 0x200c2ed84b90a86 0x38440282430f46 0xdd40bf8ba70532) (w 0x4fc09e807f019a 0x50c00080830f7a 0x1bc447286a7002a 0x16e007811d108a)) (q (w 0x1802041c46d0f79 0x17743ae8c4b0b62 0x30cc2ea828b0a3e 0x1c9424e87470f8e) (w 0x38612181cf0e26 0x25c14880130eb9 0x158407083e5081a 0x201423080830f46))) (q (q (w 0x73c42286e50706 0x1fa402d880f1012 0x4408e8001001e 0x4f2009c62d1016) (w 0x18e202cc13f00b2 0x50c02c405b8026 0x20e41583b880b3 0x254362818d01e9)) (q (w 0xa245ee80831002 0x202440580010fd2 0x201c29588051022 0x4400988e50cd6) (w 0xa2463380268107 0xa6c3d180830f7a 0x202c3f4849d0ea6 0x4c40880111012))))))) (q (q (q (q (q (q (w 0x27407a4083900a 0x38604180130fd2 0x7e402582db00ed 0x9e406680d908be) (w 0x200404a86c5127a 0x1fa400080e11232 0x2024405805b0bf6 0x19ac04188051022)) (q (w 0x4400988e50d4e 0x12e402880b179e 0x200423180fb0f65 0x1ef44fe803f0f0e) (w 0x1d4c14d87a30096 0x202440587e9093a 0x201400988110022 0xf043fc404b8106))) (q (q (w 0x2014289870b066a 0x40c02580150706 0x1de144804b0286 0x136424384010861) (w 0xd32041c37d0bae 0xbe41e18b1508be 0x1eac1f3837306ee 0x12dc3b989f1021e)) (q (w 0x4041880312aa 0x1bc41c1805b0bf6 0x1d4c14d87a3108a 0x4440487e9093a) (w 0x1dc40580131022 0x308402588051ace 0x2f243de4077900a 0x1d4c14d87a300ee)))) (q (q (q (w 0x1fa40258143093a 0x204400888091016 0x1a025c8050026 0x5d433d8cc30e82) (w 0xf745e28227044a 0x2394395865303de 0x16c2fd8001100e 0x4c408858d100a)) (q (w 0x1fa402581cf1016 0x3ba03bc0111012 0x12dc661880306aa 0x1e8c1b98741000e) (w 0x2f142bd870f0d82 0x1c943de85250536 0x106c39587530ca6 0x163424e88e50e26))) (q (q (w 0x403b8531039e 0x202c02d85fb0fd2 0x4c40880111012 0x32a003c04b100a) (w 0x8944a681750682 0x6240f787cb044e 0x1b9447286a70706 0x104c58a4077908a)) (q (w 0xd5c66187ab07ae 0x19d40ac86cf088e 0x13403b85250e1e 0x1b94617829b178a) (w 0x106c39587530ca6 0xe0c24e88e5108a 0x163402581cf000e 0x202c4048811100a))))) (q (q (q (q (w 0x4400987e90002 0x18c4003c05b0bf6 0xa240b280268027 0x5845e44027800e) (w 0xb8402dc7a30097 0x11a4400882b1006 0x9c3c380c30f42 0x1fa4000852b100e)) (q (w 0x2044404880b000e 0x1d4c00787bd101e 0x1bc44728653093a 0x9e0088289108a) (w 0x1e8c1708ba71005 0x1ef4404816513fa 0x32e068842e80ef 0x1e1c061889f08d2))) (q (q (w 0xfc400807780ee 0x194c37286f1004e 0x239442287530d4e 0x3c40787bd093a) (w 0x4400387e90512 0x1c31a80131022 0x34631a839e804f 0x5945d340d9800e)) (q (w 0x30c16f839881c3 0x1ffc380880301c2 0x16342bd8373077e 0x1c000880f1022) (w 0x1c943a9873101b2 0x20240e7880b0e26 0xa240088013093a 0x1a000c0270fd2)))) (q (q (q (w 0x502000c0010c6a 0x6240bc400786ea 0xef2009c52b100e 0x18bc000402780ba) (w 0x203c0af827080bb 0x4402e87e90496 0x206cc0010c66 0x10c3de40e18c6e)) (q (w 0xf22077c0010087 0x1ecc401847105c2 0xa143ff40f59022 0xa2407a88991056) (w 0x12743a980d90a56 0x211437888e50ca6 0x4440480ef0fd2 0x201422e805d1022))) (q (q (w 0x12206cc0e10002 0xa3449a83a90682 0xacc16e804f0e96 0x11845e2831f0f96) (w 0x238c0c482490a8e 0x41c40787bd039e 0x194c3538695001e 0xe0c42286e511ca)) (q (w 0x1fa406c80111012 0x201402e8811100e 0x431b80010c66 0x1ffc07288608093) (w 0x3d42a08899042e 0x12743a986fd100a 0x211437888e50ca6 0xfc4008077101e)))))) (q (q (q (q (q (w 0x1fa440887bd101e 0x1a9c3a9800f0092 0x1bc437288e50ca6 0x17424e8809108a) (w 0x21e201fc2890022 0x1c8403187ff0766 0x177c2af87950c96 0x14c400085ad0496)) (q (w 0x1d4c3a386fd0092 0x73c5e286a7093a 0x20443f488e50ca6 0x22643d9404f80ba) (w 0x366024805d0766 0x335c4d581811399 0x9fc11e88010c96 0x1c9435387530922))) (q (q (w 0x194c0e78bc50e26 0x127437e806311ca 0x2a340378a4a81c3 0x12dc23584610ace) (w 0xf2c07088030f66 0x13c06c87ff078a 0x20443f488450de2 0x1ef44078c0100ba)) (q (w 0x440008809001e 0x27f4013403f807e 0x414480590186 0x203c03b800f0f7a) (w 0x12414487e91022 0x1a9c24e8753001e 0x1bc437288e50ca6 0xe0c008805d108a)))) (q (q (q (w 0x1e544a64027807e 0x18f4037855f01fe 0x1d4c418824b0bbe 0x13b439d86a7093a) (w 0x9c40481cf178a 0x1fa400888e50ca6 0xe0c407805d1022 0x6b43ae404f807e)) (q (w 0x16615981811286 0x19c433f818f0cf1 0x25c030406f8cda 0x25a42f281750d86) (w 0xa5430d85930b22 0x12743a982fd0992 0x194c5e288450dca 0x73c230805911ca))) (q (q (w 0xad4065889e80c3 0x211437288e50d4e 0x1dc02a815880ef 0x13c02c806f00c2) (w 0x124298880508c2 0xe0c38987250d2a 0x2f14407800f007e 0x194c0138809039e)) (q (w 0x20443f4801111ca 0x18cc000863700ba 0x30440240018002 0x1f52008c0010faa) (w 0x2e3418040278002 0x4b201fc011004e 0x1fa4408880312aa 0x13e316803e8093))))) (q (q (q (q (w 0x211437889db0255 0x1c4c39284ed0e76 0x124402405587de 0x20444b389dc8093) (w 0x17640580599012 0xefc1b987130e4a 0x1d52027c89b009e 0x1c00f817f066a)) (q (w 0x1243de4007813e 0x1260eb834a803f 0xfc3168899003d 0x175c2758118803f) (w 0x26414f85d502e6 0xc44187850313ea 0xac01283810282 0xefc34f813d0092))) (q (q (w 0x226444d852b1302 0x13c00f80270c5a 0x9f4013401f807e 0x261200fc01f004b) (w 0x14841df837300aa 0x95201fc383100e 0x2e3410e404f8286 0xfc4c0817d06f6)) (q (w 0x13c295814f0652 0x1fa444d88090022 0x46000801f0faa 0x50c0a7803d04d9) (w 0xf600087d5002a 0x66401e83750279 0x7c0a187d50022 0x7e31a80118002)))) (q (q (q (w 0x18c4008403d873e 0xfc2cd8514807f 0x4401e804b003e 0x1834408401f9136) (w 0x17542ee880b1012 0x50428189f5053e 0x166c1df869f0056 0x7c318803d0096)) (q (w 0x4644d8011004e 0x3c3e780b7004d 0x18cc008800f18ae 0x154420400f8022) (w 0x54c3f8885f1066 0x1c40083bf06e6 0x4444d86371132 0x44319800f004e))) (q (q (w 0x5f408d8048800f 0x24aa008c0110666 0x14ac44c80110a12 0x9c003800f1136) (w 0x14d2003c02704fa 0x27c45f800f8b02 0x3e00781408023 0x23b42c783770af5)) (q (w 0xd0444c84691006 0x1fc04c85b90f0e 0xe7c0088801001e 0x201c404880b0fd2) (w 0x1b9444d88a1101e 0x1c3898725108a 0x3e01383cf004e 0xe7c4b68d0d045d)))))))) (q (q (q (q (w 0x1eca008c00f1132 0x3c1d980110c5e 0x46402880f1132 0x20441f7849f00b5) (w 0x20043f4839f1006 0x443188663024e 0x257c0db401f801e 0x3e008800f003e)) (q (w 0x2284408858d19ed 0x7e003880b1012 0x18c400787130e4a 0x203c00886370022) (w 0x4659c89e0801f 0xf60a181551a1a 0x1c4c3928631003d 0x43ea889b007a))) (q (q (w 0xf431b839f001e 0x41cf800f0faa 0x200a00fc62d001f 0x1fa43de8805074e) (w 0x7c0478810807b 0x14d201fc8030706 0xb8c2d2824300fe 0x1c4c40888e1002e)) (q (w 0x20244508967106e 0x226c3f488070f7a 0x5e013880b000e 0x1fa440489550399) (w 0x12644c80070002 0x83c672822702e9 0x122027c183110a 0x5e3de80171136)))) (q (q (q (w 0x12400b88990079 0x49401c40179136 0xb45bb403d86be 0x5c3de402d8782) (w 0xfc00bc00f0c6a 0xfc4027403f9132 0x202c40284b7037e 0x28fc311826905f6)) (q (w 0x204444c880301ba 0x239447086950c5a 0x73c1c188070e26 0xa419240499012) (w 0x183c4fa83090ba6 0x175c2438d4900f2 0x53c0a1802f005a 0x3c00b8859058e))) (q (w 0x12dc4024029804e 0x73c2c68897009f 0x37401482f71016 0x18b440888991006) (w 0x1fa4404803f0092 0x22b444d800f000e 0x1ef40078635002e 0x3c00f0c66))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,70730425570698803507068954),(3,13893058718),(4,62476251402708054973642869016728633416),(7,16644694202),(8,8264965591725289734177),(9,579425456084811334407837638703),(10,1761313),(12,995415378846400626),(13,1121499123834839191),(14,136352730382414),(15,16980238522),(16,36574249258400280969076767),(17,1058472920454709362),(18,15503671342),(19,1523894),(22,127007821783185),(24,123155973799969),(25,8117526745474831425681),(26,8892389092256384262289),(27,5030607102133806601611902011580447),(28,2332729673507765141262236626706454),(30,2332729673507765141262236626706447),(33,16174760094),(34,5050852361140989566391968971669528),(37,15100797085),(39,123153691680859),(40,1360112928539549713),(41,108207716346633456483983430),(43,8264934065427111280673),(44,109417084888105854285258826),(46,109417084915129658790273098),(47,8301967166263631487121),(49,123323420671536547729367072),(50,8080367521303252688919),(54,155187536750620208121331455836306624733211),(57,1135043461982617789),(58,16980377806),(59,8522940745993075220505),(61,70730646661362233630933022),(62,544988887400505376),(64,1794126),(65,75264155653174848323264626),(68,544998782669348889),(70,37480242601796606584487964),(78,1040445317067300887),(87,614085967374745421759193399328),(88,463918595677175822),(89,66192267688615845080326166),(90,626463856463079548295373340787),(91,126456119107681),(93,1396214294466838550),(94,8523382168583398432918),(95,102816753819818),(96,1117024664419754081),(97,136351656902713),(98,846818997028947997464743002134),(99,1085453832127914030),(103,1013430872706261081),(104,15101018270),(106,5973401625),(107,131956899315927),(109,309521584070644009649404862496),(113,842273745968218226),(116,409845160357314579),(124,86871888511009),(128,16107962587),(130,118208171548817),(132,2914833287466285522969),(133,517964540790104090),(134,932308351965782054),(135,563012083009683516),(137,1360118426701742121),(138,113647291730119498471891031),(144,262474420308425731350280232983),(145,932293507216236575),(148,12618554848791562485782),(149,12765664862997775466522),(151,8782565639842110285384908540207126),(152,1288047087694594062),(153,7896026207201227128977),(154,1288046537603203086),(156,716157013416132753),(162,86871888822305),(163,86871888756769),(165,102815948292142),(166,3579078225697653907481),(167,123155906691105),(168,9298276025714439249980),(181,1013430876934217881),(184,856725236946700783730016108570),(186,222104838832168),(189,8302021233648617103513),(194,13208413748962376736809),(200,846787560677709626745616261151),(201,100616656707630),(206,126455045496879),(207,129205167005742),(208,8634058128876406464538),(209,9150638968851158327395),(210,7140022271289093693307721685327904),(212,614088083216759108328222883871),(216,517963990765641781),(217,100065759387671),(219,1058472921126355058),(221,708172733762614003680923615263),(222,8855495628299160141870),(224,355810211233259546),(225,842273747042017394),(226,1040445319886348313),(232,7342497225312352008643822783447046),(234,102815948218414),(239,113652235457531251960594505),(240,12550758446),(241,129205167022126),(242,916177787546131378791088799762),(244,9298240006267967193133),(248,64984374927203939310100506),(249,2878016373708214755351),(250,7933032308978427805810),(251,12765664863547799822362),(254,19109822793423367188100046196108943382),(256,1135039063265132731),(257,13872514559911175979096),(260,6789226072424991047726),(262,9150643533480057020530),(264,1360113478899417102),(265,1360113478899384334),(266,1360112928808026126),(267,138548934877277),(268,103367400792108542871592982),(269,2072782),(270,11812552750),(271,465546989835112676602930390821519132729375),(272,129205166882862),(276,4169428061659701960721),(277,4132304886632550826000),(278,97318390079534),(280,97318121644078),(281,132503030603822),(282,1062213909902309029321388539918),(284,8892371075658583056529),(285,554663028300166861996138160150),(287,15771942958),(295,66196584523972169838100502),(296,2140065535520911015942),(297,66193153172863779785138198),(299,1135030263950303325),(301,102816485367922),(302,102816619585650),(304,9334894774494520754291),(310,123155906789409),(313,8523219964218478682138),(315,103669853607938883508887577),(318,15503646766),(320,284757040223115862520848039968),(323,75264635128894884081279129),(329,1396146674501828646),(331,1396146674501730326),(332,1396146124410372118),(333,114852565058373787259985949),(334,64984227425315542352191535),(336,1121499123901980838),(338,36574175471421784959795225),(347,136354878718135),(348,16711794785),(350,2535598341431173753980246311804957),(351,11409891374),(356,139104328728720),(357,1540279456911474758),(359,842273197286178931),(360,1558296054712582170),(362,69823103579780237658349599),(364,842273196212117550),(370,1040455772025569327),(371,8523413693780991590447),(372,132503232192558),(373,12550660142),(387,8855211862487154655279),(390,15533140412437671641110),(393,1013423727491358865),(394,517972787932479526),(395,12618117929806504124441),(396,15772024878),(398,9187518983037898793074),(399,463901001343385614),(400,11437373169657520209951),(401,10551893420373096783894),(403,842274846687969326),(405,132506922999854),(406,57181517660198),(407,16980508878),(411,37783175096029308653264927),(417,126455716831279),(418,4612231007314721300512),(419,1058470169864003630),(420,74961555096721893122908191),(422,8523328116583991533599),(423,5755866086190589894703),(424,126456388042798),(425,1558296054712647706),(432,9298240006267967332398),(434,563012631691485213),(435,517963990832963606),(436,68006320514335243818508319),(439,391843406298734618),(449,704545),(451,100061396852759),(452,10662731543242737508390),(453,343044507361673531910620238909192190418976),(456,1558296054712647754),(458,4612231017210795745367),(461,12766110732555360362522),(462,199018786078797),(465,9298212941231439978587),(466,108206498352553511122034735),(468,1540279456911376406),(469,131951059410991),(470,2454411749915450809171218067087383),(472,16108052704),(474,16980467936),(475,36573289955647005005070342),(487,16175120567),(495,846825948315481241548315213846),(502,563013732679770189),(506,247715023680618510),(513,120410953375858),(516,119860996235379),(526,63779392602162),(528,9298276008122253205596),(529,124259109585010),(531,1558295504352788506),(534,58830449360938),(535,12618117929805699014681),(542,17594266599438),(543,53332488683552),(544,563016481593032760),(545,30790016974870),(548,102816619053134),(563,7708211984171665776226566818062434),(566,10671595553),(569,856757880895007686586643243027),(588,111829881506892948152139803),(590,413),(628,1017933926738837618),(630,420),(631,9298240006268302876786),(632,986407080079573106),(633,132502560841774),(634,1035945567341592590),(636,7140032177226189398194071995605024),(638,1010267275345448851108805279782),(641,11409866798),(642,100949106358957323512569887),(643,15090724729618744729614),(646,10551893420373029634070),(650,9298276037814301646908),(651,70730646877534465519370282),(652,9150593986729276547159),(653,1062978720179241074),(660,129208120270962),(662,15436898419),(663,15705333875),(666,1035928531555762223),(669,136905640812658),(672,12987052816778924843040),(675,93696215596118192817561625),(684,27506272499040244306853919),(685,134155586650226),(694,623996741834566266351730892914),(697,1032479775976032704315389599826),(699,48384350765078),(722,17594266632214),(734,67707889093214920880947226),(736,119302850756630),(746,134154512908402),(749,1017933376915914866),(752,1139513522344231066),(757,846816880043695580120248672326),(758,129757607059571),(759,4243215057748501389391),(761,9298276030116244635762),(762,842273746773524594),(767,8043753311868605218931),(771,981870482821472270),(772,940939013525403965817992208413),(773,9298176929482153582706),(783,63779392733266),(798,13651153631026661179442),(802,34456525915544702910005266),(803,27179237382),(804,27447672838),(808,3514655),(810,1085496717980688557),(814,287),(815,3350811),(816,6288294709540321106910483858055195),(819,963870386419859479),(820,842273747646120104),(821,3547423),(831,3187043),(837,2140056525022651834408),(839,68727262249052),(841,113805292617750),(842,3547439),(847,1695899),(851,3547447),(861,6125438744705404038538038238920710),(863,222108463186019),(866,10551929453568162258970),(867,224306009833544),(870,3763487111394866905094),(872,3911061066183835009030),(873,124259646742642),(874,3481935),(875,3514703),(876,3187027),(880,856730678146176996341057290266),(882,3514711),(887,563016481593196636),(888,3514715),(895,563016481593065532),(897,3514721),(898,136899802136609),(901,396364600662482975),(902,1824024375511933004),(905,416),(906,3449191),(907,3481959),(908,1080983771161567322),(913,108203325485551235583762470),(914,3416427),(915,3481963),(923,13825605729),(924,3416435),(925,3449203),(926,8670811987840037240947),(929,108207494967663784778072111),(932,102814739865633),(934,824246153319227537),(938,1053968764359983142),(941,1008926172963020890),(942,26391433527334),(944,463901001410535438),(946,86441553801710807428620317),(947,7140032177226632345236223594078240),(952,131956429406352),(956,307045703955184262902547415072),(959,111829881547431942942285874),(961,129205234262175),(962,8670983144970533838963),(965,7018337710537631101633530939990094),(966,83566574952471),(967,1117015867252736089),(968,9150621011629736509529),(969,532359555005559852862892752910),(972,9298212975317508284491),(973,109412398870107956041179215),(978,8486430115495793778730),(979,824246153520562329),(980,12322780866295170981919),(981,563013732679901276),(983,842273747780182166),(984,563003285641101341),(985,1135026959375073312),(986,66194370657973198062354454),(987,106390084357094681826557981),(989,114852565094406978030247963),(996,16979337295),(1013,67707963312575267686416417),(1015,20771520163811004558456401839370944518),(1020,126458200178759),(1030,4612167953620597448730),(1038,927828387811295254),(1039,7505070978810781986970028349177906),(1042,59487983428382150590640564383324520527),(1043,409868250168680467),(1050,7261360160768925175141195976376392),(1051,4612203994514123972650),(1057,86871552294938),(1058,428),(1068,123155906756641),(1071,8634112177563386011744),(1073,9298140911124588765262),(1075,8080516178031825715357),(1076,118761685925959),(1077,1017933926738862194),(1082,13872496542763753201752),(1083,986405979695562867),(1085,3431468238265322266630),(1086,213858702843927),(1089,129205167079583),(1091,9150404784419448447030),(1092,139098825392161),(1093,118209782218911),(1096,13893189703),(1098,74962256293718162583183475),(1100,1794255),(1101,1925327),(1102,15772278989),(1105,846779546565165170),(1106,63473070155292609173970966),(1107,1695815),(1108,9664602209),(1109,111613048217770),(1111,1558295504352813130),(1112,8486484176836486152307),(1114,1121520564580032626),(1115,1040440377856114857),(1119,118209782210714),(1128,132501755527201),(1130,1139513522008596634),(1132,3449143),(1134,13872496542763753201720),(1135,8634112154473641828406),(1136,3416379),(1138,432),(1139,886401642377635721902182293551),(1140,3481903),(1141,990912328974418034),(1143,3449175),(1144,1099002568590942322),(1146,896306371617738378730550288463),(1147,9150593984536427307062),(1148,3416445),(1150,213310893555784),(1151,12766079207357901627418),(1153,1099002566443196530),(1155,12617998514),(1156,12550660246),(1158,424),(1159,9298240006267967348906),(1160,842274297670320242),(1161,3416411),(1163,8670960626971792859293),(1164,15503909071),(1172,311),(1174,13208413754460270542886),(1177,1288114707726852110),(1180,1135030266030686301),(1181,129206173802669),(1182,10551929453568162258958),(1183,1121511768487010418),(1184,792727553399988360),(1186,12322888955435275247623),(1188,102816753819802),(1189,123705729695889),(1191,32340684347767820887670790),(1192,13208332681418425950255),(1193,9298275992726473170974),(1197,14020088509751603503133),(1198,15772434587),(1199,15772377295),(1203,128658296430691),(1206,16107962512),(1212,120960977551519),(1217,14765744338),(1219,4612231017210728636476),(1222,129207314825403),(1223,1058469622188712090),(1224,15101182096),(1230,104576695600647841765367834),(1231,11437445227251558113302),(1232,1099007517198532722),(1235,1843324),(1237,986406526565662834),(1238,9664602191),(1240,16107307087),(1242,103366643867762),(1245,1058473471284396146),(1248,981902929555538035),(1249,355810211233259542),(1251,6288116497256650051988519800659990),(1252,124807925784691),(1262,13356005721448725102666),(1264,123155772538913),(1265,139098691141665),(1266,3357699280217553043462),(1269,1013430326775996573),(1271,1040449725517127830),(1273,47834259308566),(1274,14161666199),(1289,129204025581643),(1292,1008893738108059706),(1296,3210111814629971255314),(1308,297140974715081602774772285492),(1340,9298240006267967471818),(1342,225331384385924658206408327174),(1343,198467486580808),(1352,931039717331005828323848421448),(1356,114852565094406983399596124),(1373,129207382007995),(1382,129205234262173),(1394,139100906021032),(1395,121510733349021),(1398,12618090908207934595091),(1414,127007486197961),(1416,25995004526041467670028294),(1424,7707625170669437061222499319775321),(1443,1013428126947156118),(1444,1080987069697146934),(1445,74960116147105199498666038),(1450,103916399558813),(1453,1824007878944710662),(1454,123709890822301),(1456,102816485294234),(1468,8523382168583801094294),(1478,1695915),(1490,1135039063399309484),(1491,14698152095),(1495,1666447868322136114),(1508,10738720925),(1512,15034073201),(1514,15033311311),(1517,12617969311018801094687),(1518,16107962574),(1520,1080987069696950302),(1523,1085496717980573866),(1524,113260301246479),(1525,20065697798),(1526,986391134678106271),(1536,1974368),(1537,13892837526),(1540,15034073105),(1541,15034073232),(1542,6899906535768945041562),(1544,2039904),(1552,16107815009),(1553,16711942350),(1554,1843312),(1555,118210050842783),(1559,16107307105),(1561,124258908258418),(1567,120960977551517),(1568,13577348635934797389872),(1572,990912328639144093),(1588,13356577678601401155626),(1592,129208053096635),(1598,846818694760842776950768074774),(1603,103367622207080622914215958),(1607,8523238036351483216022),(1617,11437373169657520111647),(1618,8265123242997524987979),(1636,1837537373954220104),(1643,1842038771873669164),(1650,1823983689688825871),(1662,9298001285247925452954),(1666,108202661326189092844003375),(1670,10671595665),(1681,8043744286519219970071),(1698,940910601039015841510602686524),(1700,75263491412736369298186390),(1706,104576031436796394391986205),(1710,108203104088588605979025455),(1714,74962256293718162583183510),(1721,9298240005716868702286),(1725,129207784521915),(1727,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c6178d0d0f45 0x1fa440588091022 0x12744028753000e 0x3c319889b003e) (w 0x2f74003c00f0c6a 0x222c0ae834e801f 0x11c427887871006 0x27c011880908ae)) (q (w 0x7e04f89aa802f 0x2e9a014c0d1001d 0x1ffc4d6803f82ce 0xa400780071016) (w 0x1fa430489a68093 0x1541b289a680ab 0x23e43b78d0d0f46 0x1c4c1ea86f111c2))) (q (q (w 0x202c3ff8803108a 0xa400780070fd2 0x90c2ed400f8092 0x6741a180568053) (w 0x156317800e8093 0x3a02dc637001d 0x85c21040438086 0x186007862f100a)) (q (w 0x1be4018c870f0d 0x34343b780071811 0x10c0078637011f 0x3c319805b00c2) (w 0x186047804280b7 0x16c021801f004d 0x20143db8810803f 0x2004047c7a3101e)))) (q (q (q (w 0x15424e86fd003e 0xadc013401f80c2 0x25e31784f880ab 0x156007863700a9) (w 0x85c03e4025804a 0x200203ec80f100a 0x20143d9807d002e 0x1c3f487ff101e)) (q (w 0x3c02a805b0c5e 0x18400f8043004e 0x1e0078637004a 0x10c0a180610021) (w 0x18dc00080070faa 0x60078633001e 0x3104407400785a6 0xb3c000400f9016))) (q (q (w 0x5e12d80008023 0x200fc3050001 0x77400040258606 0x10e0f38000804f) (w 0x202ac1e30001 0x3ac000405b81e6 0x1f6078800080c3 0x2065c0ed0001)) (q (w 0xbb400040d181ce 0x376178800081b3 0x2070c2f30001 0xc2c00040e585de) (w 0x3ae17a800081cf 0x37a076c00703a5 0x97400040df800e 0x3c60f0800081df))))) (q (q (q (q (w 0x2079c1db0001 0x17d400040f5920e 0x3fe55d800081f7 0x2081c8b50001) (w 0x1c50c410785b2 0x46e0a580008233 0x208ecc490001 0x2fc00041279292)) (q (w 0x4b63348000817f 0x209bcc0d0001 0x240c000413f931a 0x52e45580008293) (w 0x20a9c0070d15 0x244400041559146 0x5662b6800082af 0x20afc93f0001))) (q (q (w 0x323c000416198e2 0x5e6305800082e7 0x20c1c3270001 0x754000418d95ca) (w 0xd601a8000831f 0x20cacb550001 0x1d2400041998bc2 0x69e48480008337)) (q (w 0x20dac9b50001 0x35ec00041b999fa 0x7261a38000837f 0x20e6c8830001) (w 0x67c00041cf90ce 0x74e39e8000833f 0x20eac7830001 0xc7400041d78892)))) (q (q (q (w 0x76e150800083b3 0x200dc01b0001 0x1c32240e381c6 0x78612b800083bb) (w 0x20f1c6550001 0x98400041e78f5e 0x7e61a8800083df 0x942102c2eb0001)) (q (w 0xd84000420f800e 0x8de6138000845f 0x211ec4670001 0x2fb4000424196c2) (w 0x9264f58000848b 0x2125c9170001 0x70c00041bd837a 0x88611080008387))) (q (q (w 0x2128cacd0001 0x13bc00041bb8376 0x806100800084ab 0x20e8c00703a1) (w 0x1c090400191aa 0x4be003812e8243 0x5f2003c00700d9 0x237c2e5406d857e)) (q (w 0x1a6045806900d6 0x1ae120811b00d9 0x100c2fc86d31305 0x75a08dc86b11e2) (w 0x64c0ed425787a2 0x8cc39b4193858a 0x1f9c44385c48467 0x1b143de425991be)))))) (q (q (q (q (q (w 0x68e0d1885084b7 0x1f52119c2331009 0x4212dc66b04b6 0x239212ec0f100b6) (w 0x13a4066880104b6 0x87212dc52b01d6 0x97412d801705d2 0x96e08080f102c2)) (q (w 0x216413680c7029d 0xada063c10104b6 0x31c080825b8c66 0x97617b80d8818f) (w 0x97e40a88251071 0x1694378812b1a45 0x742130c801108a 0x35cc28b4263904e))) (q (q (w 0x54c2a9883484cb 0x14840f6826f0bc6 0x35cc40d8d450d1e 0x8bc1e883d71032) (w 0x1c5c24e87530a5a 0x201a0a9c4b7121a 0x203c3ea87ff0322 0x1e6429082628323)) (q (w 0x2434393885310b6 0x98e15b81f883db 0x9ae3168633045d 0x432137c52d1012) (w 0x5f416081db02fe 0x63e4548193031e 0x71c17b80cd01c1 0x9bc0c7880a8327)))) (q (q (q (w 0x7e41318633100e 0xf740a9418f900a 0xf44219882304ca 0x64c0fb41538e32) (w 0x218c13282431a8a 0x1cec1e88813103e 0x54c38c87530de2 0x18b424e884509da)) (q (w 0x9ac0c780c71016 0x7420a9c2630a5a 0x64e1bc8521128a 0x54e131863302a5) (w 0xcec1f783790ab1 0x201c40187ff0f7a 0x64a0e8c3831012 0x209c48686d70e4e))) (q (q (w 0x21046528817108a 0x54c3e2883f1066 0x14b4135818f03a2 0x202a063c263018e) (w 0x98c063863304ae 0x31e102880503f2 0x4620a9c78f087d 0x4f208cc13d0336)) (q (w 0x3c4035418f8196 0x1ce039855a80d7 0x1f520c9c631018d 0x21143288801127a) (w 0x95e02d806a83a3 0x2004131c3870b49 0x1ce03980d884cb 0x14e40787f900a5))))) (q (q (q (q (w 0x59409e426b802a 0x203c3fc842e84df 0xde41d142718f0e 0x204213ac10b0256) (w 0x1ffc40187a3101a 0x210c10442799012 0x3e418c81fb0306 0x257429680d102aa)) (q (w 0x884066805503f2 0x4c400285a480ab 0x1452002c8450ca2 0x3c402a819304ba) (w 0x60e34f806a82ab 0x20a203dc95300f5 0x1e2c0f68275101a 0x3443d188b104be))) (q (q (w 0x1694002807f00b6 0x1c5c42286f1019a 0x1ec0c1806b121a 0x1540c981550486) (w 0x243438b818304d6 0x108c039400580aa 0x64c00280ef00e7 0x3c402a852b03f2)) (q (w 0x31c31a80c70c6e 0x15607880ea800b 0x1540d3829f0a05 0x32c00281f901e2) (w 0x2544f94005800a 0x17ac28c88f707de 0x15642286e51002 0x1d94401407b914e)))) (q (q (q (w 0x31a440440c78faa 0x200a0c9c1c702ab 0x261c40141a781a6 0x9e20f6c811100a) (w 0x69e3de87a3034e 0x1f6c3cf80d31019 0x1ee43f087e70fae 0x200c19b87fe81a7)) (q (w 0x21a20fcc7bd1012 0x7e4408420988ae 0x1f7447b828083f3 0x18c4400836f0fb6) (w 0x14bc44a83af0a62 0x130408542218f7a 0x98c085c7c30fa2 0x184444425d8f46))) (q (q (w 0x68600a80cd0342 0x3c40f7801f00d9 0x140c4e483c283df 0x7bc0a5c1c90296) (w 0x27241e041c981e2 0x52c0e4890f0a06 0x2ebc22a414b81e2 0x1694389807f0e72)) (q (w 0x20040dd8b488393 0x211432887bd0392 0x90c11f89c90c62 0x147c066818d01b2) (w 0x3c40a5819f12ba 0x11f4050414b80d6 0xcc420485ff08aa 0x8740fd85ed0b56))))))) (q (q (q (q (q (q (w 0x257431c85031392 0x52c12b806b01e2 0x1ac06687bd04ca 0x98c0e488008143) (w 0x90c11f89c90f7a 0x3c406680a101b2 0x286035895d0a3e 0x33405082570441)) (q (w 0x1bba0a5c00500d6 0x1f9c3ed858d0982 0x42c1b787e30fc2 0x2004068814b0f46) (w 0x334002880f112a 0x95c050852f00d6 0x20146aa87188217 0x1e8c42286f10ffe))) (q (q (w 0x1ef4318880901a2 0x284085825700d6 0x6360ca82788297 0x3340cfc0d104f1) (w 0x284085825700d6 0xcac03540a18296 0x3c410e410b8142 0x67c31780a08297)) (q (w 0x334085818304ae 0xc4c10e40a180d6 0x3441368145028e 0x42e05080f100d6) (w 0xe540a3c05b1005 0x8bc408880f0a3e 0x1ac068826d0c62 0x51a0cfc0a10706)))) (q (q (q (w 0x3443d18811133a 0x1bc40d08383019a 0x1ac085819f108a 0x13cc468410b8142) (w 0x28607880a10216 0x5c06c801f0319 0x52c118822d02fa 0x33402d818301e2)) (q (w 0x1405081bd00d6 0x16c0d381830592 0x140de806b01a2 0x52a00fc0a10306) (w 0x60c00f86370466 0x200200fc00504fa 0x34402d891904ba 0x334002801f0c5a))) (q (q (w 0x13040b8406b820e 0x2863e887c30f3a 0x1fc11f89c91381 0x348a06cc0cd0b4a) (w 0x169406c89130736 0x8bc0668be10e26 0x36631686351272 0x1b8400181f10e31)) (q (w 0x18d442286f11272 0x2843628801019a 0x34c42286510de2 0x16c06880d9019a) (w 0x7c316810700d6 0x41c06887048007 0x1dc2001c01f0006 0x18d4036821d045a))))) (q (q (q (q (w 0x1ae0c180f1003e 0x243439381551015 0x18b412081c7037a 0x1ac081851f000a) (w 0x16f2036c003003e 0x140c29f860f08ae 0x3c402d81e1017e 0x40c00286350c5a)) (q (w 0x57c06683e50a76 0x2fe31a8bdc8143 0x7c03580a100d9 0x94143406d8006) (w 0x14ec03680f910b2 0xc31a806b002e 0x9f400f8633003e 0x6cc14c4003800a))) (q (q (w 0x81400140058faa 0x118404a830c8007 0x5e400880f0faa 0x203c3ea83a50f49) (w 0x243438b81c7100e 0x9b200fc80b0006 0x1e8a012c1430222 0x484098405f80be)) (q (w 0x203c1d287d480d7 0x202c4868717100e 0x1ac21e406d8f4a 0x16142c5800e80d7) (w 0x201c3ea806b040e 0x211432887bd0ae2 0x14b4036849d0e62 0x2022007c01f0006)))) (q (q (q (w 0x201c40787d511ce 0x202c486871700db 0x452007c003001e 0xa6419685bf0c62) (w 0x203c04a81890a9e 0x12743a387bd100e 0xe0c00184ed11b2 0x286007880b0faa)) (q (w 0xa64121890f01c1 0x201c03680950312 0x243438b852d0f7a 0x1f5427688d91016) (w 0x7c050800f0706 0x7e316800f8006 0xaac156804504c1 0x5d412382930cc2))) (q (q (w 0x23a43ae8227044a 0x62427688d9121a 0x71c0f480ec808b 0x209c672868d008a) (w 0x22744018a7906e6 0x201c0358be912be 0x211432885710a5a 0x792022c7bd0faa)) (q (w 0x192447a82470db6 0x24404a81f3129e 0x15442a981fd00d2 0x259c0c48837062a) (w 0x201c40888090e86 0x1c943ea890d0e2e 0x1143de87130e72 0x3c001801f1016)))))) (q (q (q (q (q (w 0x44c6728d7e801f 0x2434474831f0eba 0x71c075401f8312 0x90c1268247003e) (w 0x201c0c48ca30532 0xe0c04a84ed11b2 0x202c3de80030faa 0x39c05a400f801e)) (q (w 0x116317800e803f 0x1ae422865100d5 0x15c4035889b17d1 0x1f543de88070006) (w 0x91c15782928143 0x191c0c28174816b 0x1a404881cb0a42 0x1c5c21e831f00d6))) (q (q (w 0x62405a873b121a 0x13f2069c4ed11b2 0x1a404881ad0c92 0x13b439d843d0ec2) (w 0x243438b81890a6e 0x1b645ad83f680d3 0xd8c2ae871b0e3e 0x1104301841d081e)) (q (w 0x1d1c0c0828f0522 0x36604885df093a 0x253c15981ad0c05 0x36405a8213042a) (w 0x3c64538754816b 0x34e0c480d317d2 0x1a419a80470039 0x16b406981a312a2)))) (q (q (q (w 0xc403890d0e2e 0xe8443d401d8f7a 0x83c13486ff0c32 0x3418a406980e2) (w 0x10f409880690316 0x171c3a988450ca2 0x1c5c0ef84ed0e76 0x1a624e8747121a)) (q (w 0x1f741348cc90dfd 0x10431b820f0c92 0x171c0ef807100d2 0x237c3f288870fc2) (w 0x1f7c3dc82590fce 0x1d1c38b873b003a 0x28424e890d09da 0x76022800f0006))) (q (q (w 0x72022c3e50c3d 0x8aa00ec00f0c66 0x1d8418f81ab03d6 0x18dc4af807a80d3) (w 0x13403480470ffe 0xa5c00a85ad11a2 0x13b446c8299048e 0xc0c48383012a)) (q (w 0x3c00e86330faa 0x134034407b900e 0x1ffa034c5ad11a2 0x91c034804701e2) (w 0x2540c482970532 0x13b446c83830faa 0x3c03d88070006 0x7ca007c7bd003a))))) (q (q (q (q (w 0x23a4108401d86b6 0x2fac0764069921a 0x3c296895c80f7 0x357400e83148143) (w 0x1a7c40c401d9036 0x624086880881a7 0x3b40c4801c81db 0x3342d281c101a6)) (q (w 0x1ef400184ed0e2a 0x763ea80a1001e 0x1b1440089190ffd 0x286472866b008e) (w 0x161a069c0470ffd 0x72076c38f0086 0x10f2078c21b1232 0x18c40574103812a))) (q (q (w 0x741d785311132 0x3c4400862d0436 0x40e081880081e3 0x1e1c05e898f17a9) (w 0x4c406687ff1016 0x10f4335807f010a 0x2f600e810311ca 0x1c3c22785230089)) (q (w 0x2f742ef8b5b08fa 0x204440787871006 0x25404881311002 0x10f4335807f010a) (w 0x15c429880bd11ca 0x1ef400e80f1017e 0x8540f5807a808b 0x24406c86950426)))) (q (q (q (w 0x20744728067012a 0x203c40887ff0382 0x2f61e28a7e80f7 0x15c4298807b0005) (w 0x3c402286330b5a 0xa022c7bd003a 0x1163de804501a6 0x5a403dc02f022d)) (q (w 0xbdc25880fd0f46 0x1e1c4d885151532 0x33440788091016 0x12743a980d99022) (w 0x1944098843d010a 0x2fc06987ff108a 0x40e001804501e2 0x203c40485df0169))) (q (q (w 0x1a5424e87470d4e 0x2044048808b11ca 0x4c431985ad0a62 0x194449e843d0006) (w 0x7408180d3108a 0x1ef4022800301e2 0x22e04e843c808b 0x27600e89190089)) (q (w 0xe640180391821 0x31c037816f00bd 0xebc40780af0ede 0xe442286e50ca2) (w 0x2004001803b075e 0x284092895f013a 0x11404585310006 0x6bc2da4039803a)))))))) (q (q (q (q (q (q (q (w 0x82c10381fd052e 0x20241b9858d0af6 0x1cc447286a7077e 0xc3898725093a) (w 0xe405081251016 0x11440880030116 0x1b3201cc01d01e2 0x15428c835901d2)) (q (w 0x203a02ac8010476 0x1be4018805068a 0x25440782531009 0x18cc0d4408b9002) (w 0xebc02a409d8c6e 0x18dc0208801012a 0x18cc298843d013a 0x246440080950072))) (q (q (w 0x1ef4001801d008a 0x7fc5d2401d8faa 0x16c02180ed01ba 0x65c0ed403981fe) (w 0x9c0be4045858a 0xaa40758127032e 0x147c10040278546 0x1cec01382430b8e)) (q (w 0x177c276807f019a 0x1ffc407881d04e6 0x18d431880031022 0x1563de801d17ba) (w 0x1e1c0ce816f0191 0x115c15580ab054e 0x26c403f887511ba 0x1ffc407881d0bbe)))) (q (q (q (w 0x1d1c403880b1022 0x2f7431a832f093a 0x15602a8003003a 0x1ea04ec37314f1) (w 0x12c407e87a302da 0x204428a8a9905ee 0x12740668753065e 0x202440781c11362)) (q (w 0x2f7402a80030ffe 0x1563de880b017e 0xf945bc407b8c66 0x28601382430c7a) (w 0x200423080090a81 0x33440183cb0142 0x1c0c3a3873b00fe 0x13b44e181c101b6))) (q (q (w 0x20442ef8845093a 0x15c42988805101e 0x26001862f0b5a 0x1ecc1bc84b70f25) (w 0x852050c8111006 0x2c4ad87a90aea 0x124432480df001a 0x1d4c42286d70142)) (q (w 0x704033807f093a 0x11c47286951386 0x2e32f88111012 0x177c00585071001) (w 0x2014407881100c6 0x11c42287030ca2 0x154317807b0012 0x15431b8003003a))))) (q (q (q (q (w 0xf3c00e40098ffe 0x263de800900aa 0xe34021893b01b9 0x21c3c382c702e6) (w 0x1fc06689191002 0x2114328843d0262 0x3601e88028017 0x2c48c880112be)) (q (w 0x18d440283af0a62 0x2c29682008017 0x74004862d0c66 0x226409b86068017) (w 0x1e1c163817301e6 0x33448c8801010e 0x194421e813100fe 0x3201ec045108a))) (q (q (w 0x200431a88051132 0xebc298803d1232 0x90c24c8802801b 0x1fc0668535047a) (w 0x2114328843d0262 0x13b439d849d0ea6 0x1d5201ec7130e4a 0x20dc01e820b1122)) (q (w 0x174403896706e6 0x1c94001880b001a 0x18cc40488110e26 0x18b400e80090016) (w 0x147c1218bae8017 0x366b2802713de 0x9e42287030349 0x200c1ca8b5b0d7d)))) (q (q (q (w 0x18c402ac80f1022 0x20040498899004e 0x1fc09880cd001a 0x13b421e86510e76) (w 0x15c4298800b108a 0x23fa006c009003a 0x694401863100aa 0x211438186f10ae2)) (q (w 0x10448c88011132 0x14c40058003001a 0x6c4107400d8012 0x18c440885150c7a) (w 0x200c057809307de 0x19c1d7880f1002 0x10f442286510262 0xa2444c84ed0e76))) (q (q (w 0x27cc092812a804f 0xf041df833506e6 0x1bc4400880307de 0x22540138899108a) (w 0x24298800d0a5e 0xf2006c00b003a 0x204402c81550416 0x259c40287230c62)) (q (w 0x203c40488071016 0x1c4c39284ed0e2a 0x3444d80030182 0x3600e80090016) (w 0x9e40782031021 0x200444c8637015d 0x2c48c8531075e 0xada004c009001a)))))) (q (q (q (q (q (w 0x2c004800d0c6e 0x1bc4084009803a 0x2600487bc8017 0x1e8a006c061003d) (w 0x2243dd878702f6 0x1ffc40788110a1a 0x194404a81430006 0xe0c24e8753108a)) (q (w 0x2f743c286310012 0x2fc00487d5002a 0x5400b8804803b 0x27cc1e38a20802f) (w 0x200c22d83ef08e6 0x1ffc407880b061a 0x1bc43728651012a 0x7400fc4ed108a))) (q (q (w 0x241c187d5002a 0x34136401d817e 0x2400a81430c62 0x143404480d8801b) (w 0x2543ff880f001a 0x1d4c42286510faa 0xc0048383093a 0x7e201ec01d017e)) (q (w 0x2400e83830c5a 0x5401e801f007a 0x7600483830faa 0xacc1f480bd0ab9) (w 0x11045ed802706b6 0x18dc40284610e16 0x1b943a38633101e 0x344088845093a)))) (q (q (q (w 0x14c400483830ffe 0x18dc00b401f8b5a 0x7400f84ed0c66 0x22ba00ec0090faa) (w 0x7e19e8a2114fa 0x1f5404a8be907e9 0x33400180090706 0x21da00ec01d001e)) (q (w 0x6e4121863d046a 0x13b439d8845002a 0x1fc0f3805b0706 0x18d440787bb0a1a) (w 0x194400181450f46 0x204424e8753108a 0x652013c009001a 0x1ea40728335116e))) (q (q (w 0x30fc31e83730486 0x92426b880f07ca 0x2f74013863500c2 0x211427686d70e76) (w 0xc3ff8be91022 0x312013c01d001a 0x1b9412483e50286 0x1561c1803d908a)) (q (w 0x191c386809306cd 0xe5429183ed0e1e 0x18c440883370bbe 0x30844028635101e) (w 0x1ffc405880308e6 0x1bc437286510a62 0x240138383108a 0x16616381da804f))))) (q (q (q (q (w 0x7c3f784150721 0xd9c4f98359067a 0x7e1f788450de2 0x73c07280f30259) (w 0x21640308239032a 0x5f202dc63704da 0x202403f803503ce 0x204411c8337003e)) (q (w 0x18bc298826d10b2 0x200c3ff865108e6 0xe0c42286e50de2 0x9c31b88d100b6) (w 0x21da013c01d0012 0x11c01ac0b106e6 0x201c13687ff00c2 0x27202dc383002a))) (q (q (w 0x11c02984f50f0a 0x14b400a87ff0c6a 0x3402d84ed0e2a 0x3600180270012) (w 0xb1c02c819d0191 0x17bc407807f08ae 0x216440180210432 0x1b940a188070ffe)) (q (w 0x109a029c383108a 0xf3408f80930fde 0xdc010884d003e 0x200c1f784731022) (w 0x1b9432886310c6a 0xe0c02988450de2 0x2400e8027001a 0xd2006c7ff0006)))) (q (q (q (w 0xe0c00a826d00c2 0x201c0018637008e 0x2400687ff004e 0x200c1b48052801b) (w 0x201c3ff833b001a 0xe0c001801d004e 0x7644c800d8012 0x2541c183ef0d25)) (q (w 0xe0c401800d0faa 0x9200fc01d0012 0xb401780d100f2 0x3400f8045032a) (w 0x2442c826d029e 0x5e00b84ec8043 0x9b431c80e704a1 0x3442738032804b))) (q (q (w 0x2164136814f005a 0x20440278a98804f 0x1d4c0128809004e 0x84407880b093a) (w 0x3400e80091006 0xe0c19a83688043 0x7440183c10012 0x232010c00d0042)) (q (w 0xd642878415072e 0x3344f981f70256 0x1f54007809517b6 0x8442286f10dca) (w 0x3e004838307de 0x6741a1802f00ad 0x84001801f00b2 0x2442c826d029e))))))) (q (q (q (q (q (q (w 0x6640bb8306803f 0x184400780d1005e 0x200c0a781430006 0x2413680f7003a) (w 0x20442ef8114801f 0x202c00f880f001e 0x8424e8747100e 0xda2007c0090706)) (q (w 0x3c4018383114e 0x3e00e8009001a 0x3c00e8633002d 0x24c1db40178012) (w 0x1b944f98aed0596 0x12ec25f88a7108a 0xe0c1f787130ae6 0x202401388110bbe))) (q (q (w 0x203c00e88031136 0x24007800d0c66 0x90c0008810803f 0x202442f877f072a) (w 0x34400e88031136 0x1cec319880f016e 0x7c403801709da 0x3c006838304da)) (q (w 0x1ef400786370012 0x26099813c8003 0x202c4f983ef0eb5 0x1fc29782e5066a) (w 0x5040e988990012 0x2f7400189191002 0x8243d9400d8002 0x74c44c875513ea)))) (q (q (q (w 0x201c3ea81890282 0x2f740008003100a 0x22a2006c62d001a 0x3440588050012) (w 0x3600080cb0002 0x118c3b7874d0f0d 0x202c40287b307c6 0x18b444c88bf1002)) (q (w 0x32c0068bdd0002 0x4f4000400d8002 0x4065800d0286 0x14bc173806c801b) (w 0x13b438a81d3001f 0x2f7400680010006 0x4e44b640179016 0x2241b3878700fe))) (q (q (w 0x200423081011006 0x20143ea880f002e 0x4065800d0002 0xf4444c80ae802f) (w 0x2014400853117ba 0x411b880b056e 0x2006c017001a 0x3400bc1430232)) (q (w 0x1e4200ec633001b 0x1fc21f8b4b133e 0x1f7200fc8e50d4e 0x1a9c172801f138e) (w 0x1fc04d88e50186 0x504297844b0962 0x74c43b84af12f2 0x400180110056))))) (q (q (q (q (w 0x860e98000803f 0x3d417b81ed101d 0x26c06184430486 0x18bc3ea814100fe) (w 0x3400e801f0002 0x2940ae8096803f 0x40048141027a 0x744228703001a)) (q (w 0x7e402801f1002 0x7c012c8bf0001 0x58c49c8152804f 0x13e2019cd0d027a) (w 0x201201ac7670f4e 0x26400d878f049e 0xac0a0824500fe 0x7c000823710ee))) (q (q (w 0x31f401987668057 0x403f80990f1e 0xce42287030dca 0x1c0c40280351001) (w 0x54c4024035908a 0xd468681631272 0x9c00e80330276 0x7c015862f0002)) (q (w 0x2e34008401d801a 0x1b940944011803a 0x264319878f108a 0x34000807f013e) (w 0x504008801d1132 0x5c00080cb0002 0x135431b8038801b 0x32008c00d01fe)))) (q (q (q (w 0x6c0a840178c62 0x7340ea82f70282 0x440108001002e 0x1e1c044880e8023) (w 0x40258010802f 0x252c0004011801a 0x18d4006401b801a 0x3400d8990803b)) (q (w 0x18d40078c248037 0x4400184ed0e2a 0x1f52007c00d0036 0x3c400801d002e) (w 0x1fc45383de801f 0x211437288990282 0x3c012801d1002 0x32007c0010036))) (q (q (w 0x36007800104de 0x32007c3ab00d1 0x38a000c0010196 0xc8c098807f019a) (w 0x11c00081d70006 0x197400081d70006 0x4640e8002801b 0x21400bc12f11c9)) (q (w 0x201c13b82708037 0x2f9c0be401d8f0e 0x10c0cb8283121e 0x5240bc8157036a) (w 0x1ef200fc0010a52 0x4243de4021801a 0xc3c387ff0faa 0x1e3440e402590b2)))))) (q (q (q (q (q (w 0xc5a013c0030faa 0x211445286e507ca 0x203c000878708d2 0x1f5433386350186) (w 0x9401380150706 0x71c03940258f7a 0x16343cd857b0a3e 0x54006402786f2)) (q (w 0x38a015c7bd004a 0x1432019c0010146 0x1e1c40080870cba 0x40eb80030f7a) (w 0x940158033019a 0x1f425888ea804b 0x5400087b3087e 0x203c2388bdd0c5e))) (q (q (w 0x20143c380250572 0xce23689e08057 0x308c40780770039 0x2014015880108c6) (w 0x763ea87870006 0x944d88167031d 0x7431b801d0ffe 0x278403a808e803b)) (q (w 0xf4c381876f1a1a 0x308c11b8801108a 0x743ff8025100a 0x407781cc8057) (w 0xde318802a806b 0x26c4013803f1005 0x1ffc40580371022 0x1c4c392880901de)))) (q (q (q (w 0xac01a86350002 0xac31b801d004a 0x960008254803b 0xa92013c07d0f69) (w 0x202c403880f0312 0x72015c7870faa 0x6c40340359232 0xc3de87870faa)) (q (w 0x400e83af03ae 0x20140e280b28037 0x199c40087bd0f0e 0x741d781d7006a) (w 0x304201bc6350002 0x1ef43c38803029a 0xd440080370006 0x4840f840378036))) (q (q (w 0x200423480768073 0xdc4078035007f 0x741d781d70faa 0x6e00d87870002) (w 0xebc0eb80770fa9 0x1e1c2348001003a 0xe0c42c8635101e 0x18dc01540358036)) (q (w 0x75c1c18003006a 0x18d4000801d075e 0x151a00dc01b10b2 0x9c3d940359252) (w 0x1e1c06a88050366 0x18d431683af03ae 0x7400d89191002 0x246401f40278002))))) (q (q (q (q (w 0x1f540138787101e 0x400e83af03ae 0xde44c801c804f 0xc31a838b1009) (w 0xebc0eb87d50bf6 0x12dc590403f8002 0x12743a980010f66 0x2044404858d1006)) (q (w 0xdc316803e808b 0xde00e8633004e 0xac405829d1001 0xebc0eb87d50186) (w 0xdc4078001003a 0xae0018027100e 0x1a9c14982430399 0x75c3ea818911ca))) (q (q (w 0xfe0018001075e 0xac00984711801 0x1f544078807007e 0x30c00d80030f0e) (w 0xebc0eb8027006e 0x278a009c001003a 0x4c0a1801b1792 0x18d403b880e804f)) (q (w 0x1f541c180d50066 0x41d781d70026 0x6e00e801b0f0e 0x8942cb86bb0c31) (w 0xd042ea81dd0bba 0x15dc1d483e500e2 0x90c13380ad0562 0x18cc00282971016)))) (q (q (q (w 0x1d4c34a86a70dca 0x12744728845101e 0x6c4038189006a 0x1e1c0d980271022) (w 0x4c3ea83830006 0x400e83af03ae 0x4e1e283ac800b 0x5e00080170005)) (q (w 0x6e0008403027d 0x6fa00ec4dd0495 0x9e0008529071e 0x25400b402b82c2) (w 0x42019c7d5100e 0xe400b4011812a 0x2fa403540359002 0xd201bc7d5100e))) (q (q (w 0x201c40188110066 0xd600187d5100a 0x185a01cc6330761 0x1ea440b882310c6) (w 0x1a9435086d511f2 0x15944dd817f0532 0x17740be82430b16 0x834619851b06e6)) (q (w 0x112c02181bf1342 0x8c03f82e5066a 0x429481e30006 0x208c1a288208047) (w 0x2544e18817102a 0xac00180231002 0x1f5401c83b50762 0x15c401a40239136))))))))) (q (q (q (q (q (q (w 0x1ef401183b50056 0x18bc00f825a8047 0x1f5200fc0230762 0x257c00d88010022) (w 0x6dc2b880368023 0xc00f80010022 0x4601087bd1136 0x6e31983b50049)) (q (w 0xf141e5833d13c9 0x2543ff870b0aee 0x226c00fc38308c2 0x6c40780271006) (w 0x6e40280110faa 0x1b442ea85dd07d9 0xb4402083e507e2 0x99c003813506a6))) (q (q (w 0x236465182990486 0x211427686510de2 0xebc4af8803096e 0xed4408857117a2) (w 0x6244028383012a 0x443ea801b100e 0x202a003c0010006 0x284a003c0070c66)) (q (w 0x8542828d05038e 0x1b8c34a86d50e2e 0x1ffc0c88be90dce 0x443ea81890706) (w 0x203c23081230006 0x201400d8807000e 0x1ef400883830faa 0x402181c2800f)))) (q (q (q (w 0x6c31a80068037 0x86000801101f2 0x1c0a1801d02f5 0x4407c80050036) (w 0xe240ad401d8002 0x203c11481890a9e 0x4001880b100e 0x740db80050152)) (q (w 0x142c3ea80f70ae2 0x3e400d80070c6e 0x1ef401080010022 0x116417f8a38800f) (w 0x2cc3d5810f08be 0x308448c8801012a 0x202c3168811042e 0x1c40485fb0002))) (q (q (w 0x2f72008c6330f46 0x14000801b8106 0x4640280110c66 0xd741eb84170579) (w 0x85c3d887ab021e 0x4405862d1022 0x1e8c00388090bf6 0x19400b401d8c66)) (q (w 0x44403801d00c2 0x463ea8001100a 0x18b440280451015 0x18cc00380110bf6) (w 0xb545ee40118f7a 0x201440780d71002 0x207200ec7d50022 0x72009c7ff0026))))) (q (q (q (q (w 0x24cc032401d8c5e 0x1944000881d17d2 0x2464010c003108a 0x8e3ea80110116) (w 0x201440780131005 0x8c0088003004b 0xae3d98804804f 0x2002013c919004d)) (q (w 0x8c00880270016 0x20200ec7d5003a 0x2142011c8050f92 0x9e04a8253002e) (w 0x2540138017107d 0x8c08d88010faa 0x74003852b0002 0x11ac58840238022))) (q (q (w 0xe4c3bc83dd125a 0x200431781f51016 0x1c5403f80950122 0x4c2768017075e) (w 0x203c40388030312 0xc0028001100a 0x18440118011003a 0x21f447e40138faa)) (q (w 0x200403f81f50726 0x9400b846b08de 0x203c403802b0016 0xc0028001100a) (w 0x8c0098011003a 0x1ef400687bd0faa 0x14319801a8023 0x4e008800101f2)))) (q (q (q (w 0x156c619821f1015 0x62414c82430c66 0x2024009852b100e 0x23644088805012a) (w 0x431684ed11de 0xe0c3ea80070006 0x147c0c940138022 0x352200dc55b01c2)) (q (w 0xc84053802d0556 0x17740cd801b0486 0x2f7408787ab05ee 0x50c00286331016) (w 0x1c940a78809002a 0xe0c27688d90e26 0x20440098803096e 0x407c87d50c5a))) (q (q (w 0x6e4028011000e 0x201c0c480290531 0x2364009801b0a56 0x1c001801509da) (w 0x1f541c180950002 0x1faa009c7bd0022 0x53c07384df005e 0x400880f900c2)) (q (w 0x1b1c2f28a908037 0xe740e58cd70e42 0x17cc28f842d13ba 0x40018531114a) (w 0x2ea00ec49d0e8e 0x14ac4038c330312 0x2b9c1b98355003a 0xf9408e84af09b2)))))) (q (q (q (q (q (w 0x2024402846117b6 0x1c9404a8013101e 0x13b447788d90e26 0xe0c3ea80070006) (w 0x204400080f900c2 0x7a00dc0110036 0xcd400d88030782 0x203c40284610e16)) (q (w 0x443ea83830026 0x39c0da40138f7a 0x400880f90026 0x55c05c89408037) (w 0x1a40bf822301f6 0x140008003042a 0x7648688e9038e 0x40ec82c302b1))) (q (q (w 0x40da401f800a 0x7c02481568047 0x4c01780050586 0x407c80070006) (w 0x6e00d8011029e 0x4c00d81950045 0x46000801101f2 0x18d400840138c62)) (q (w 0x25401d843c8037 0x7e40087d50ede 0x863ea88990041 0x246400c816b034d) (w 0x44002800108fa 0x17c5f44019800e 0x7c0e8876502de 0x211432880191002)))) (q (q (q (w 0x1400187d51006 0x4e01080130022 0x2d1c19a892d1849 0x62400b880100fe) (w 0x1f54403880f0066 0x13b438a80050006 0x1ef400880130036 0x4c02a80f88027)) (q (w 0xd3200bc0110002 0x2c341dd8b5d019e 0x1e6c4ee87ff06e6 0x56c336867f0a4a) (w 0x142c0548001009a 0x204429880f70faa 0x1431b880b0c62 0x61c4f285c08033))) (q (q (w 0x1441f083db0a3a 0x202c00c83490ede 0x1c4c39288091006 0x6c00b890d11d2) (w 0xe0c0038143012a 0x4c07c86370faa 0x5e00180110002 0x3e43ea80950079)) (q (w 0x4c1c180110002 0xa640c488068033 0x6401484ed11b2 0x5404a80170a56) (w 0x400987d50706 0x1e3de80070006 0x74007400d801a 0x70c0e38003000e))))) (q (q (q (w 0x18dc006814301f2 0x75c00180470022 0xe3de8001000e 0xf8c3b78163031d) (w 0xc00288051016 0x260658008800f 0x2400281050005 0x3660580098006)) (q (w 0x300a007c62f000d 0x1400588010136 0x343198899001e 0x240188003000e) (w 0x5940c740078006 0x1e0028003000e 0x1c04c80cb01c5 0x280010006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h67 h71 h73 h95 h96 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4068 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1121 82),Z2096,(R (R Z3092 u59 59) u64 64)⟩,⟨Z513,(R u82 Z1331 82),Z2258,Z3496⟩,⟨Z694,Z1520,(R u63 Z2396 63),Z3760⟩,⟨Z922,(R u69 Z1882 69),Z2745,Z3919⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4112,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2148 98),(R u128 Z3217 128)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3574⟩,⟨Z726,(R u63 Z1572 63),Z2499,Z3800⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1922 34),Z2783,Z3945⟩⟩,⟨⟨⟨Z317,Z4136,Z317,Z317⟩,(R Z1234 u96 96),(R Z2195 u59 59),Z3321⟩,⟨Z612,Z1424,Z2339,Z3635⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1766,Z2630,Z3847⟩,⟨(R u82 Z1011 82),(R (R (R (R Z2009 u71 71) u104 104) u111 111) u119 119),Z2922,Z3970⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4166,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1285 u73 73) u81 81),Z2229,Z3456⟩,⟨(R u69 Z646 69),(R Z1471 u61 61),Z2368,Z3719⟩,⟨Z807,(R u40 (R u34 Z1812 34) 40),Z2678,Z3884⟩,⟨(R u69 Z1063 69),(R u40 Z2030 40),Z2968,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4074 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1135,(R (R Z2115 u73 73) u97 97),(R u128 Z3109 128)⟩,⟨Z522,Z1341,Z2267,Z3506⟩,⟨Z712,Z1535,(R u63 Z2402 63),Z3765⟩,⟨Z935,Z1892,(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4119,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1192,(R u98 Z2157 98),(R u63 Z3246 63)⟩,⟨Z565,(R (R Z1393 u95 95) u123 123),(R Z2324 u111 111),Z3582⟩,⟨Z738,(R u34 Z1723 34),Z2525,Z3809⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R Z2804 u114 114),Z3951⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4140,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1247,Z2205,Z3327⟩,⟨Z616,Z1436,Z2345,Z3642⟩,⟨Z781,Z1778,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨Z1025,(R u40 Z2015 40),(R (R Z2935 u59 59) u61 61),Z3976⟩⟩,⟨⟨(R u1 Z420 1),(R u18 Z1293 18),Z2233,Z3465⟩,⟨(R u69 Z653 69),Z1490,Z2375,Z3733⟩,⟨Z814,(R u98 Z1828 98),Z2682,Z3896⟩,⟨Z1076,Z2067,(R Z2989 u50 50),(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z4078 u32 32) u96 96),Z146,Z146⟩,(R Z1153 u55 55),(R u34 Z2122 34),Z3177⟩,⟨Z529,Z1355,Z2276,Z3539⟩,⟨Z718,(R Z1548 u96 96),(R u40 Z2450 40),Z3774⟩,⟨(R Z941 u17 17),(R Z1899 u97 97),Z2761,Z3934⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4123,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1214,Z2166,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z590,Z1402,Z2329,Z3594⟩,⟨Z748,(R u98 Z1739 98),Z2594,Z3826⟩,⟨(R u82 Z997 82),(R u40 Z1959 40),Z2872,Z3957⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4156,(R u40 Z362 40),(R u40 Z362 40)⟩,(R Z1256 u17 17),(R Z2220 u123 123),Z3337⟩,⟨Z621,(R Z1446 u96 96),Z2356,Z3670⟩,⟨Z788,(R (R Z1795 u67 67) u97 97),Z2653,Z3868⟩,⟨(R (R Z1044 u5 5) u17 17),(R u40 Z2019 40),Z2958,Z3980⟩⟩,⟨⟨(R u1 Z426 1),(R u18 Z1308 18),Z2242,Z3471⟩,⟨Z660,(R (R Z1497 u95 95) u125 125),Z2379,Z3739⟩,⟨(R Z826 u96 96),(R u98 Z1841 98),Z2700,Z3906⟩,⟨(R u18 Z1087 18),Z2077,Z2997,Z4056⟩⟩⟩,⟨⟨⟨⟨Z187,Z4108,Z187,Z187⟩,(R (R Z1176 u71 71) u95 95),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z544,(R Z1367 u59 59),Z2294,Z3553⟩,⟨Z722,(R u63 Z1566 63),(R u128 Z2477 128),Z3791⟩,⟨Z961,(R u34 Z1911 34),Z2773,Z3938⟩⟩,⟨⟨⟨Z307,Z4129,Z307,Z307⟩,Z1227,Z2179,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z599,Z1414,Z2333,Z3613⟩,⟨(R (R Z772 u71 71) u111 111),Z1754,(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),(R u128 Z2903 128),Z3964⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4160,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,Z1265,Z2224,Z3384⟩,⟨Z630,Z1455,Z2362,Z3697⟩,⟨(R Z798 u32 32),(R u34 Z1801 34),Z2664,Z3880⟩,⟨Z1053,(R u40 Z2026 40),(R Z2962 u123 123),Z4039⟩⟩,⟨⟨Z498,(R u82 Z1323 82),Z2253,Z3489⟩,⟨Z674,Z1507,(R u63 Z2388 63),Z3749⟩,⟨(R u82 Z907 82),Z1866,(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨(R u82 Z1109 82),(R Z2088 u33 33),(R Z3017 u114 114),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z4069 u32 32) u96 96),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,Z1126,Z2102,(R (R Z3093 u59 59) u64 64)⟩,⟨Z517,(R u82 Z1332 82),Z2259,Z3498⟩,⟨Z695,Z1532,(R u63 Z2398 63),Z3762⟩,⟨Z924,Z1886,(R (R Z2747 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4113,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1182,(R u98 Z2151 98),(R u128 Z3218 128)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1390 u95 95) u123 123),Z2307,Z3575⟩,⟨Z729,(R u63 Z1573 63),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3801⟩,⟨Z970,(R u98 Z1936 98),Z2787,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z318,Z4137,Z318,Z318⟩,Z1235,(R Z2196 u59 59),Z3323⟩,⟨Z613,Z1428,Z2341,Z3637⟩,⟨Z777,(R Z1768 u33 33),Z2636,Z3848⟩,⟨(R u82 Z1012 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2932,Z3971⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1286 u73 73) u81 81),Z2230,Z3460⟩,⟨Z647,(R Z1473 u61 61),Z2370,Z3721⟩,⟨Z808,(R u34 Z1813 34),Z2679,Z3885⟩,⟨Z1064,(R u40 Z2031 40),Z2971,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4075 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1141,(R (R Z2116 u73 73) u97 97),(R u128 Z3110 128)⟩,⟨Z524,Z1343,Z2269,Z3517⟩,⟨Z713,Z1536,Z2435,Z3769⟩,⟨Z936,(R u69 Z1893 69),Z2753,Z3929⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4120,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R Z1208 u32 32),(R u98 Z2160 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z575,Z1394,(R (R Z2325 u111 111) u125 125),Z3585⟩,⟨Z741,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R Z2805 u114 114),Z3952⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4153,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1248,Z2211,Z3328⟩,⟨Z617,Z1440,Z2351,Z3644⟩,⟨Z782,Z1780,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z1027,(R u40 Z2016 40),(R (R Z2938 u59 59) u61 61),Z3977⟩⟩,⟨⟨(R u1 Z421 1),(R u18 Z1299 18),Z2235,Z3467⟩,⟨Z654,(R Z1494 u95 95),Z2376,Z3735⟩,⟨Z816,(R u98 Z1829 98),(R Z2696 u114 114),Z3897⟩,⟨(R u18 Z1077 18),Z2070,(R Z2990 u50 50),Z4053⟩⟩⟩,⟨⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R Z1154 u55 55),(R u34 Z2125 34),Z3195⟩,⟨Z530,(R Z1363 u59 59),Z2281,Z3540⟩,⟨Z719,(R Z1549 u96 96),(R u40 Z2453 40),Z3786⟩,⟨Z948,Z1905,Z2762,Z3935⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4124,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1215,Z2170,(R u128 (R u127 Z3295 127) 128)⟩,⟨Z593,Z1403,Z2330,Z3595⟩,⟨Z749,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3829⟩,⟨(R u82 Z998 82),(R u40 Z1962 40),(R u40 Z2878 40),Z3958⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4157,(R u40 Z363 40),(R u40 Z363 40)⟩,(R Z1259 u17 17),(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨Z622,Z1447,Z2357,Z3682⟩,⟨Z790,(R (R Z1796 u67 67) u97 97),Z2654,Z3873⟩,⟨(R (R Z1048 u5 5) u17 17),(R u40 Z2020 40),(R (R Z2959 u123 123) u125 125),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z460,(R u82 Z1316 82),Z2243,Z3472⟩,⟨(R u69 Z664 69),(R Z1498 u125 125),Z2380,Z3741⟩,⟨(R Z829 u96 96),Z1852,Z2706,Z3908⟩,⟨(R u18 Z1094 18),Z2080,Z2998,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4109,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2135 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z545,Z1369,(R Z2297 u61 61),Z3559⟩,⟨Z723,(R u63 Z1568 63),(R u128 Z2480 128),Z3793⟩,⟨(R (R Z964 u67 67) u81 81),(R u40 (R u34 Z1916 34) 40),(R Z2776 u50 50),Z3939⟩⟩,⟨⟨⟨Z308,Z4131,Z308,Z308⟩,(R Z1230 u96 96),Z2185,Z3317⟩,⟨Z600,(R Z1415 u32 32),Z2335,Z3620⟩,⟨(R (R Z773 u95 95) u111 111),Z1763,(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u82 Z1008 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2908 u104 104) u119 119),Z3965⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),Z4161,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,Z1268,Z2226,Z3385⟩,⟨Z631,Z1464,Z2363,Z3706⟩,⟨(R Z803 u32 32),(R u34 Z1802 34),Z2665,Z3881⟩,⟨(R u69 Z1057 69),(R u40 Z2027 40),(R (R Z2964 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u82 Z1325 82),Z2254,Z3491⟩,⟨Z675,Z1509,(R u63 Z2390 63),Z3756⟩,⟨(R u82 Z910 82),(R (R Z1875 u5 5) u33 33),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u82 Z1113 82),(R Z2089 u33 33),Z3071,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4070 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,(R (R Z2112 u73 73) u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨Z518,(R u82 Z1334 82),Z2262,Z3500⟩,⟨Z701,Z1533,(R u63 Z2399 63),Z3763⟩,⟨Z926,(R u69 Z1887 69),(R (R Z2748 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4114,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1186,(R u98 Z2152 98),Z3222⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1391 u123 123),Z2320,Z3577⟩,⟨Z735,(R Z1574 u32 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2788,Z3949⟩⟩,⟨⟨⟨Z319,Z4138,Z319,Z319⟩,Z1236,Z2198,Z3324⟩,⟨Z614,Z1429,Z2342,Z3639⟩,⟨Z778,(R Z1769 u33 33),(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z1021,(R u40 Z2013 40),(R (R Z2933 u59 59) u61 61),Z3972⟩⟩,⟨⟨(R u1 Z411 1),Z1288,Z2231,Z3462⟩,⟨Z648,Z1478,Z2371,Z3722⟩,⟨Z810,(R u34 Z1815 34),Z2680,Z3886⟩,⟨(R u69 Z1065 69),Z2064,Z2977,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4076 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1146,Z2117,Z3113⟩,⟨Z525,Z1344,Z2270,Z3524⟩,⟨Z716,Z1545,(R u40 Z2446 40),Z3771⟩,⟨Z937,(R u69 Z1894 69),Z2755,Z3930⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),Z4121,(R (R u69 Z244 69) u71 71),(R (R u69 Z244 69) u71 71)⟩,Z1211,(R u98 Z2161 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z584,Z1397,(R (R Z2326 u111 111) u125 125),Z3589⟩,⟨Z746,(R u98 Z1735 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3816⟩,⟨(R u18 Z983 18),(R Z1955 u104 104),Z2859,Z3955⟩⟩,⟨⟨⟨Z353,Z4154,Z353,Z353⟩,Z1251,(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨Z618,(R Z1441 u96 96),Z2354,Z3651⟩,⟨Z784,Z1789,Z2647,Z3861⟩,⟨Z1032,(R u40 Z2017 40),Z2947,Z3978⟩⟩,⟨⟨(R u1 Z423 1),(R u18 Z1303 18),Z2239,Z3469⟩,⟨(R u69 Z658 69),(R (R Z1495 u95 95) u125 125),Z2377,Z3737⟩,⟨Z818,(R u98 Z1839 98),(R Z2697 u114 114),Z3902⟩,⟨(R u18 Z1081 18),Z2071,Z2994,Z4054⟩⟩⟩,⟨⟨⟨⟨Z184,Z4104,Z184,Z184⟩,(R Z1155 u55 55),(R u34 Z2128 34),Z3196⟩,⟨Z531,(R Z1364 u59 59),Z2283,Z3543⟩,⟨Z720,(R Z1550 u96 96),(R Z2458 u64 64),Z3787⟩,⟨Z950,(R u40 (R u34 Z1906 34) 40),Z2767,Z3936⟩⟩,⟨⟨⟨Z287,Z4127,Z287,Z287⟩,Z1218,Z2172,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z595,Z1404,Z2331,Z3596⟩,⟨Z750,Z1746,(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u82 Z999 82),(R u40 Z1965 40),(R (R Z2881 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨(R u40 Z373 40),Z4158,(R u40 Z373 40),(R u40 Z373 40)⟩,(R Z1260 u17 17),(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨Z625,Z1452,Z2358,Z3684⟩,⟨Z792,Z1799,Z2655,Z3874⟩,⟨Z1051,(R u40 Z2021 40),(R (R Z2960 u123 123) u125 125),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z472,(R u82 Z1319 82),Z2250,Z3473⟩,⟨(R Z667 u73 73),(R (R Z1499 u95 95) u125 125),Z2381,Z3745⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,Z2710,Z3909⟩,⟨(R u82 Z1103 82),Z2083,Z3001,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4110,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2137 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z548,Z1370,(R Z2299 u61 61),Z3560⟩,⟨Z724,(R u63 Z1569 63),(R (R Z2483 u104 104) u111 111),Z3794⟩,⟨(R (R Z966 u67 67) u81 81),(R u40 (R u34 Z1917 34) 40),Z2781,Z3940⟩⟩,⟨⟨⟨Z309,Z4132,Z309,Z309⟩,(R Z1232 u96 96),(R Z2191 u59 59),Z3318⟩,⟨Z606,(R Z1420 u32 32),Z2336,Z3632⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1764,Z2623,Z3839⟩,⟨(R u82 Z1009 82),(R (R (R Z2006 u71 71) u104 104) u111 111),Z2912,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),Z4163,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,Z1274,Z2227,Z3439⟩,⟨Z634,(R Z1469 u61 61),Z2364,Z3716⟩,⟨Z804,(R u40 (R u34 Z1810 34) 40),(R Z2670 u50 50),Z3882⟩,⟨Z1058,(R u40 Z2028 40),Z2965,Z4041⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u82 Z1328 82),Z2256,Z3493⟩,⟨Z681,Z1510,(R u63 Z2392 63),Z3758⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u82 Z1115 82),Z2091,Z3087,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4073 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1132,(R (R Z2114 u73 73) u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨Z519,Z1337,Z2265,Z3505⟩,⟨Z707,Z1534,(R u63 Z2401 63),Z3764⟩,⟨Z934,(R u69 Z1888 69),(R (R Z2750 u119 119) u125 125),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4115,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1189,(R u98 Z2154 98),(R Z3228 u125 125)⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1392 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨Z736,(R u34 Z1719 34),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R Z2801 u114 114),Z3950⟩⟩,⟨⟨⟨Z320,Z4139,Z320,Z320⟩,Z1239,Z2200,Z3325⟩,⟨Z615,Z1430,Z2343,Z3641⟩,⟨Z779,Z1777,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z1023,(R u40 Z2014 40),(R (R Z2934 u59 59) u61 61),Z3975⟩⟩,⟨⟨(R u1 Z417 1),(R u18 Z1290 18),Z2232,Z3464⟩,⟨(R u69 Z652 69),Z1479,Z2374,Z3724⟩,⟨Z812,(R u98 Z1827 98),Z2681,Z3895⟩,⟨(R u69 Z1069 69),Z2065,Z2978,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4077 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1151 u55 55),(R u34 Z2119 34),(R Z3121 u123 123)⟩,⟨Z528,Z1349,Z2275,Z3538⟩,⟨Z717,Z1546,Z2448,Z3773⟩,⟨(R Z940 u17 17),(R u69 Z1898 69),Z2756,Z3931⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4122,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1212,(R u98 Z2163 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z588,Z1398,(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨Z747,(R u98 Z1736 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3823⟩,⟨(R u18 Z985 18),Z1958,(R u40 Z2871 40),Z3956⟩⟩,⟨⟨⟨Z361,Z4155,Z361,Z361⟩,Z1254,(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨Z619,(R Z1442 u96 96),Z2355,Z3661⟩,⟨Z786,(R (R Z1794 u67 67) u97 97),Z2652,Z3866⟩,⟨Z1038,(R u40 Z2018 40),Z2948,Z3979⟩⟩,⟨⟨(R u1 Z424 1),(R u18 Z1306 18),Z2240,Z3470⟩,⟨(R u69 Z659 69),(R (R Z1496 u95 95) u125 125),Z2378,Z3738⟩,⟨Z821,(R u98 Z1840 98),(R Z2699 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z1083 18),Z2076,Z2995,Z4055⟩⟩⟩,⟨⟨⟨⟨Z185,Z4105,Z185,Z185⟩,Z1156,(R u34 Z2131 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z532,(R Z1366 u59 59),Z2285,Z3547⟩,⟨Z721,(R Z1552 u96 96),(R u128 Z2473 128),Z3789⟩,⟨Z952,(R u34 Z1910 34),Z2768,Z3937⟩⟩,⟨⟨⟨Z288,Z4128,Z288,Z288⟩,Z1224,Z2174,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z597,Z1410,Z2332,Z3606⟩,⟨Z751,Z1751,(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1000 82),Z1971,(R u128 Z2900 128),Z3960⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4159,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1262,Z2223,Z3382⟩,⟨Z628,Z1453,Z2359,Z3686⟩,⟨Z795,(R u40 (R u34 Z1800 34) 40),Z2656,Z3875⟩,⟨(R u69 Z1052 69),(R u40 Z2025 40),(R (R Z2961 u123 123) u125 125),Z4038⟩⟩,⟨⟨Z497,(R u82 Z1322 82),Z2252,Z3488⟩,⟨Z671,Z1500,(R u63 Z2385 63),Z3746⟩,⟨(R u82 Z906 82),Z1860,(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨(R u82 Z1107 82),(R Z2086 u33 33),(R Z3016 u114 114),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4111,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2145 98),(R u128 Z3214 128)⟩,⟨Z557,Z1381,(R Z2300 u61 61),Z3572⟩,⟨Z725,(R u63 Z1571 63),Z2488,Z3799⟩,⟨(R (R Z967 u67 67) u81 81),(R u40 (R u34 Z1918 34) 40),Z2782,Z3944⟩⟩,⟨⟨⟨Z310,Z4135,Z310,Z310⟩,(R Z1233 u96 96),(R Z2193 u59 59),Z3319⟩,⟨Z610,Z1423,Z2337,Z3633⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1765,Z2624,Z3840⟩,⟨(R u82 Z1010 82),(R (R (R (R Z2008 u71 71) u104 104) u111 111) u119 119),Z2921,Z3969⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z4164,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,(R (R Z1282 u73 73) u81 81),Z2228,Z3449⟩,⟨(R Z643 u5 5),(R Z1470 u61 61),Z2365,Z3718⟩,⟨Z805,(R u40 (R u34 Z1811 34) 40),(R Z2673 u50 50),Z3883⟩,⟨(R u69 Z1059 69),(R u40 Z2029 40),Z2966,Z4044⟩⟩,⟨⟨Z512,(R u82 Z1329 82),Z2257,Z3495⟩,⟨Z687,Z1519,(R u63 Z2394 63),Z3759⟩,⟨Z917,Z1881,Z2736,Z3918⟩,⟨(R u82 Z1120 82),Z2093,Z3091,(R (R Z4067 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
