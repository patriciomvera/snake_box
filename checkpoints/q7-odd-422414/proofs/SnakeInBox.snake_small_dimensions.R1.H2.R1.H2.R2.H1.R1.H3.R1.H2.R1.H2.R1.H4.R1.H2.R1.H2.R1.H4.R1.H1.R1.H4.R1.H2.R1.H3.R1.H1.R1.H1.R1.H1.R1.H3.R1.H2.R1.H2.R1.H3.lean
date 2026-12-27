import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704809578) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 15906480269) (lf 112434676543674628493180980)) (node (node (lf 82209907429036952849072140) (lf 133055269191766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852236853) (lf 12617996333166656798742) (lf 3514795)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 1810637) (lf 3539279)) (node (lf 417827) (lf 1679561) (lf 1630362445917274154) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 15704899690) (lf 10134560903) (lf 10134560903)) (lf 11745452175) (lf 114912656949392) (lf 66527500640313)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 101717107957927) (lf 136903762043093) (lf 3178789)) (node (lf 14698111123) (lf 1548349) (lf 14497218720) (lf 3260771)) (node (lf 1368103) (lf 127008023044231) (lf 110016824868412175078228012) (lf 10200834072))) (node (node (node (lf 1812045835) (lf 105565599039546) (lf 1812045835) (lf 1812045835)) (lf 106114751766673) (lf 133605361377491) (lf 14020102025498824900700)) (node (lf 47830433718291) (lf 66524279136297) (lf 1794139) (lf 3309875)) (node (lf 990879889287708812) (lf 139100906021037) (lf 1876195) (lf 3441009)) (node (lf 3825541159) (lf 14027399305) (lf 1657395038865129520) (lf 286750))) (node (node (node (lf 9731940491) (lf 128655746220096) (lf 9731940491) (lf 9731940491)) (lf 133603213615283) (lf 14832804051) (lf 8658067577)) (node (lf 118207768879239) (lf 136902151184567) (lf 1810525) (lf 3408193)) (node (lf 18144022437905) (lf 11806492703664571351072) (lf 7047274569) (lf 3539321)) (node (lf 8560118009301034123400) (lf 119860459298954) (lf 133605898215603) (lf 1425571)))) (node (node (node (node (lf 1204363) (lf 16644333688) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 6375956551) (lf 136905641320629)) (node (node (lf 114910844559501) (lf 15369715802) (lf 114910844559501) (lf 114910844559501)) (lf 12685090997) (lf 972895731106496662) (lf 3211543)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 778331) (lf 3424599)) (node (lf 1466531) (lf 1876173) (lf 15906726059) (lf 105562780467216))) (node (node (node (lf 13355835527) (lf 102266795671606) (lf 13355835527) (lf 13355835527)) (lf 35737416605713) (lf 63228026216531) (lf 13872528070709319761976)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 828762948696850582) (lf 14564384921) (lf 3309861)) (node (lf 120409073868947) (lf 68723570860085) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 10847144904496058220550) (lf 5436416071) (lf 1135037413930598604) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 15369453626) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 1089990970954121427) (lf 139104664527069)) (node (lf 47830433718279) (lf 35737953443865) (lf 12765570287955625001034) (lf 3506487)) (node (lf 990895282853150860) (lf 12953559213) (lf 1892455) (lf 3359091)) (node (lf 7046832169) (lf 8560262142083443769480) (lf 1990771) (lf 12482723870))) (node (node (node (lf 13758734477) (lf 14362001475) (lf 13758734477) (lf 13758734477)) (lf 133603213598867) (lf 14564368533) (lf 8658034753)) (node (lf 819738705199775878) (lf 106115288703129) (lf 1567320846287667276) (lf 3522881)) (node (lf 10805780625) (lf 106115557171361) (lf 8121032745) (lf 3391869)) (node (lf 10994520700901422022666) (lf 6241755211) (lf 1099011914909499570) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 12483674170) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 1504253957957533710) (lf 139104933028021)) (node (node (lf 7674638256168252833928) (lf 136354072559706) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154581) (lf 118211594469526) (lf 3277083)) (node (lf 50029859659795) (lf 103916399648923) (lf 778271) (lf 3490139)) (node (lf 1417379) (lf 5839069255) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 7305658333200028598407) (lf 119858981978166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362477609) (lf 102157552558725185994768402) (lf 136904835801273)) (node (node (lf 14161436819) (lf 133056611369066) (lf 14161436819) (lf 14161436819)) (lf 101167352037526) (lf 16711885013) (lf 3227943)) (node (lf 14832378011) (lf 11658900734477227950124) (lf 1053968771944571042) (lf 3359083)) (node (lf 100617059360903) (lf 7047094345) (lf 1892527) (lf 119856968712216))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 63225878437907) (lf 1744981) (lf 139104597410012)) (node (lf 47832446984211) (lf 94298575369917379513745432) (lf 121510733439179) (lf 3359035)) (node (lf 18144022421519) (lf 16980091053) (lf 1612345848116068390) (lf 3178869)) (node (lf 11342766217) (lf 7181393995) (lf 63228563054643) (lf 827422))) (node (node (node (lf 17043571204103) (lf 15704342595) (lf 17043571204103) (lf 17043571204103)) (lf 8929061900174174208146) (lf 9003002018649834406036) (lf 3195139)) (node (lf 1253401) (lf 136902151184553) (lf 1810651) (lf 3293509)) (node (lf 1319057) (lf 106115489988768) (lf 136904835670185) (lf 3408255)) (node (lf 129205167055019) (lf 14027432139) (lf 68727597867123) (lf 14362632278)))) (node (node (node (node (lf 4764852231) (lf 14631157850) (lf 4764852231) (lf 4764852231)) (lf 97318524510375) (lf 663625) (lf 9298262528114529304756)) (node (node (lf 3422740499) (lf 15704342629) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828646) (lf 66526426882121) (lf 3440927)) (node (lf 50031738707987) (lf 103366643826858) (lf 14765719760) (lf 3318163)) (node (lf 1482925) (lf 5839052807) (lf 7315742765) (lf 133050571571216))) (node (node (node (lf 92919001325703) (lf 128655075131446) (lf 92919001325703) (lf 92919001325703)) (lf 97318524526737) (lf 133605092925651) (lf 136904768684216)) (node (node (lf 14295441557) (lf 138554706460786) (lf 14295441557) (lf 14295441557)) (lf 66524279136309) (lf 14564270233) (lf 3244331)) (node (lf 14832607393) (lf 139101174472891) (lf 827491) (lf 3539307)) (node (lf 8486285992611741450374) (lf 15638012103) (lf 8657936465) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 119859653066816) (lf 13624270987) (lf 13624270987)) (lf 102816619602099) (lf 6241853525) (lf 1139544861982818492)) (node (lf 47832446984199) (lf 101717107974297) (lf 120960977617050) (lf 3522875)) (node (lf 10551960966121102983182) (lf 35738222010401) (lf 15504007335) (lf 3252619)) (node (lf 15637815465) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 16241279006))) (node (node (node (lf 96216999387275) (lf 14362124374) (lf 96216999387275) (lf 96216999387275)) (lf 7852171315) (lf 48934106488855) (lf 3326211)) (node (lf 101715631349911) (lf 9150418326558640242840) (lf 16980353243) (lf 3359055)) (node (lf 12953329817) (lf 680003) (lf 1925227) (lf 3539327)) (node (lf 3288703019) (lf 15906513101) (lf 68727329415221) (lf 1876131))))) (node (node (node (node (node (lf 1138823) (lf 16241279011) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 5436432455) (lf 112434676557187076642734132)) (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416622771) (lf 12617996332616565440534) (lf 3547567)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 2072797) (lf 3342675)) (node (lf 811043) (lf 1745097) (lf 1630361895557480490) (lf 11678122000))) (node (node (node (lf 13355786375) (lf 16241770610) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 1728595) (lf 13872528070710125199448)) (node (node (lf 12013707411) (lf 16644874360) (lf 12013707411) (lf 12013707411)) (lf 101717107957911) (lf 119311441764505) (lf 3195173)) (node (lf 12550627467) (lf 35738222026805) (lf 120960776274080) (lf 3309923)) (node (lf 56628540153895) (lf 126458200129735) (lf 139104127639757) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 106114751733905) (lf 120410953375891) (lf 14020102025498824900668)) (node (lf 17044108140551) (lf 66524279136281) (lf 51133398278219) (lf 3359031)) (node (lf 990895282853200020) (lf 16980091067) (lf 1908965) (lf 3457393)) (node (lf 7046766631) (lf 15638143177) (lf 1657384043480219696) (lf 1335326))) (node (node (node (lf 11610988683) (lf 133053792796736) (lf 11610988683) (lf 11610988683)) (lf 102816619585683) (lf 16443416787) (lf 1056893)) (node (lf 118209782161559) (lf 101717107875993) (lf 68725718605909) (lf 3440961)) (node (lf 35736342749209) (lf 11806492703664571285536) (lf 7047274537) (lf 3187075)) (node (lf 1400875) (lf 128656552321162) (lf 134156727894226) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 16912449571) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 5033746447) (lf 139104664576213)) (node (node (lf 6493974569610265067656) (lf 126458467762266) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622741) (lf 118761685926038) (lf 3375385)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 6376087583) (lf 3473751)) (node (lf 1859747) (lf 1876181) (lf 130307900334283) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 4362477613) (lf 50033618214931) (lf 136905641238745)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 101167352135846) (lf 136903762043081) (lf 3326245)) (node (lf 120409073868939) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 100617059377319) (lf 5973286983) (lf 1067481769849749676) (lf 105563317338136))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 981902380739747986) (lf 139104664527037)) (node (lf 47832447000599) (lf 66524816023593) (lf 12765570287955625000986) (lf 3522871)) (node (lf 18144022454295) (lf 139101174472877) (lf 57731273482311) (lf 3391859)) (node (lf 7046897705) (lf 1663051) (lf 64329148555347) (lf 12885426206))) (node (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 6863008549520194945170) (lf 16443482325) (lf 1056833)) (node (lf 963853893275631750) (lf 136902151184565) (lf 14832853205) (lf 3547567)) (node (lf 12953329817) (lf 106115288670369) (lf 108807751456828358694338600) (lf 3416479)) (node (lf 10994736873683535806474) (lf 6241787981) (lf 1099011914909499570) (lf 12885426211)))) (node (node (node (node (lf 1006706695) (lf 12886327360) (lf 1006706695) (lf 1006706695)) (lf 12684992653) (lf 1504253957554880526) (lf 9298276040563618513108)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 1777753) (lf 3293467)) (node (lf 32437673615371) (lf 103916399583387) (lf 14832836817) (lf 3539291)) (node (lf 1417385) (lf 6912811079) (lf 1941613) (lf 15369109520))) (node (node (node (lf 1122313) (lf 12214640694) (lf 1122313) (lf 1122313)) (lf 3288670225) (lf 102158438002440724053245970) (lf 136905574121688)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617260679318) (lf 14564368537) (lf 3309863)) (node (lf 12684845205) (lf 106115557187765) (lf 1089997568963535010) (lf 3391851)) (node (lf 127005875364007) (lf 7047159881) (lf 15705358510) (lf 10201374744))) (node (node (node (lf 13624254603) (lf 138550948364346) (lf 13624254603) (lf 13624254603)) (lf 92484965266054652776169490) (lf 5973385299) (lf 139104597409980)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 121510733439131) (lf 3391803)) (node (lf 17044242358287) (lf 9298023808194401697964) (lf 1612345298024710182) (lf 3277173)) (node (lf 15637749927) (lf 6107521035) (lf 1666395641519816786) (lf 1875998))) (node (node (node (lf 2080514063) (lf 16241279043) (lf 2080514063) (lf 2080514063)) (lf 8929061901273685835922) (lf 1761367) (lf 3227907)) (node (lf 48930482233367) (lf 136902151184537) (lf 139103053766869) (lf 3342661)) (node (lf 1581217) (lf 106115221553312) (lf 1117020816129425608) (lf 3441023)) (node (lf 8633859947400709554314) (lf 14832738507) (lf 66528306159701) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 1425509) (lf 2617434119) (lf 2617434119)) (lf 11879702699) (lf 663569) (lf 9298276040562678857908)) (node (node (lf 5570224147) (lf 15705350250) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 48934106505241) (lf 3473695)) (node (lf 10404368998033136959498) (lf 103366643826842) (lf 120960776274080) (lf 3514795)) (node (lf 1876141) (lf 6912794631) (lf 68726792478765) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783081) (lf 118211795902611) (lf 2072701)) (node (node (lf 954862087250813074) (lf 138555109113976) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737953558569) (lf 16711884953) (lf 3309867)) (node (lf 14832607381) (lf 12685107381) (lf 860261) (lf 3244397)) (node (lf 8486322021408760414342) (lf 13490512009) (lf 7315529777) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 12885729344) (lf 11476885643) (lf 11476885643)) (lf 100617462112403) (lf 7852466261) (lf 1139544861982818492)) (node (lf 84023517546404981246148614) (lf 136901614297269) (lf 120960977551514) (lf 3277117)) (node (lf 10551960966121102950414) (lf 35738221944865) (lf 1044962122311188646) (lf 3375481)) (node (lf 12416524425) (lf 129207314784459) (lf 134706483716307) (lf 16643981342))) (node (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 4094107701) (lf 47834326425623) (lf 3350935)) (node (lf 101715094462601) (lf 9150449853405299277976) (lf 16980353237) (lf 3440975)) (node (lf 12953329809) (lf 811075) (lf 58830516477995) (lf 83572547584016)) (node (lf 4094009387) (lf 14027432077) (lf 68727597867093) (lf 15435874339))))) (node (node (node (node (node (lf 1204359) (lf 16241680498) (lf 1204359) (lf 1204359)) (lf 11879686315) (lf 5436432399) (lf 139104933028083)) (node (node (lf 114908697059469) (lf 138552827412566) (lf 114908697059469) (lf 114908697059469)) (lf 12685058227) (lf 119311441748119) (lf 3383707)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 16980353237) (lf 3359063)) (node (lf 1368227) (lf 1876169) (lf 15906726115) (lf 100065222246416))) (node (node (node (lf 10134610055) (lf 16644423800) (lf 10134610055) (lf 10134610055)) (lf 792729753094504590) (lf 50033618231379) (lf 13872528070710125199416)) (node (node (lf 14161191059) (lf 16912449637) (lf 14161191059) (lf 14161191059)) (lf 101717107859607) (lf 14564384969) (lf 3227941)) (node (lf 14698111115) (lf 35738222026797) (lf 1859683) (lf 3342691)) (node (lf 56628540137479) (lf 126457260597382) (lf 139104127639725) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 1466419) (lf 133605092909203) (lf 14020102025498824769596)) (node (lf 30238650343447) (lf 35737953542169) (lf 51133398278171) (lf 3408183)) (node (lf 990895282853200012) (lf 12953559221) (lf 1941733) (lf 3482023)) (node (lf 3825606697) (lf 14564270217) (lf 1657395038864932912) (lf 1425438))) (node (node (node (lf 11611021453) (lf 136352327729216) (lf 11611021453) (lf 11611021453)) (lf 133603213631667) (lf 14832836821) (lf 8658067521)) (node (lf 118209782145171) (lf 136901614297257) (lf 68725718605901) (lf 3473729)) (node (lf 35736342749201) (lf 11806492703664302850080) (lf 66527500754985) (lf 3219847)) (node (lf 58827831877675) (lf 1679437) (lf 134156727894194) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1504253957957566534) (lf 139104664576181)) (node (node (lf 7674638247921714299016) (lf 128657491050586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443187381) (lf 972895731106496662) (lf 3522841)) (node (lf 1269787) (lf 1414162721943142426) (lf 778327) (lf 3490135)) (node (lf 10773348927599370633250) (lf 125358554317000) (lf 130307900137643) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 63227757748243) (lf 136905641238713)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 101167352135830) (lf 119311441666201) (lf 3162407)) (node (lf 981886983751221386) (lf 68723839311925) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 96218610196615) (lf 7047028807) (lf 1925351) (lf 10201096216))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 1089988771796639890) (lf 139104664395965)) (node (lf 30238650327059) (lf 66524816023577) (lf 12765570287955624935450) (lf 3178809)) (node (lf 18144022454287) (lf 16980123837) (lf 1612345848116297798) (lf 3424627)) (node (lf 11879653543) (lf 6107537483) (lf 64329148555315) (lf 14362001438))) (node (node (node (lf 1171471) (lf 1876035) (lf 1171471) (lf 1171471)) (lf 8929061901273753084066) (lf 14832803989) (lf 3162371)) (node (lf 963870386017198226) (lf 136901614280857) (lf 14832853197) (lf 3178821)) (node (lf 1319065) (lf 106115490054320) (lf 136904835915977) (lf 3359103)) (node (lf 102816082665643) (lf 7315529805) (lf 133605831098546) (lf 12886237248)))) (node (node (node (node (lf 1543626759) (lf 1425475) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 1712209) (lf 9298276040563618513076)) (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 31339772796951) (lf 66526426882133) (lf 3359007)) (node (lf 50029859659787) (lf 102816351084699) (lf 14832836769) (lf 3244381)) (node (lf 1482921) (lf 56630687899719) (lf 8389501035) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 15369420854) (lf 84122371432583) (lf 84122371432583)) (lf 4362477585) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 10268876947) (lf 138554169589866) (lf 10268876947) (lf 10268876947)) (lf 1515577) (lf 136903762026649) (lf 3326247)) (node (lf 12684845197) (lf 106115557187757) (lf 1089999767986790562) (lf 3441003)) (node (lf 127005875298439) (lf 14027399367) (lf 7315726417) (lf 15369175064))) (node (node (node (lf 10403045515) (lf 12885450816) (lf 10403045515) (lf 10403045515)) (lf 92487031301390908245950482) (lf 6241820755) (lf 139104597278908)) (node (lf 47830836371463) (lf 94300641436780481642561560) (lf 120410684874907) (lf 3440955)) (node (lf 86441664234464075638292494) (lf 1581121) (lf 15638257891) (lf 3309941)) (node (lf 12416589993) (lf 7181262859) (lf 1666395641519816754) (lf 15435874334))) (node (node (node (lf 2080497675) (lf 16643981379) (lf 2080497675) (lf 2080497675)) (lf 3825639475) (lf 48934106587207) (lf 3260675)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 14832853205) (lf 3244363)) (node (lf 106113677861009) (lf 581699) (lf 1049465172316979368) (lf 3473791)) (node (lf 8633913990596238000266) (lf 15906480331) (lf 66528306159669) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 1876142) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 14027432081) (lf 2039929)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 1396146674501730326) (lf 66526426882073) (lf 3490079)) (node (lf 10404369013426299748362) (lf 103366643761306) (lf 14765719712) (lf 3162467)) (node (lf 1876149) (lf 127008023060679) (lf 8389501005) (lf 138548129792016))) (node (node (node (lf 900812294115631238) (lf 136351656640566) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524493969) (lf 133605361361107) (lf 68727329366109)) (node (lf 1237015) (lf 35737953558553) (lf 136903761928345) (lf 3162419)) (node (lf 14832607373) (lf 139100906021045) (lf 893029) (lf 3285391)) (node (lf 1384489) (lf 14564335817) (lf 7047094321) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 15369502784) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 7852499029) (lf 1056863)) (node (lf 118207768879251) (lf 106115288719529) (lf 990912328639266970) (lf 3350935)) (node (lf 10551960965571011592206) (lf 35737953509409) (lf 1908841) (lf 3424633)) (node (lf 15637881001) (lf 120410282221707) (lf 134706483716275) (lf 16912449566))) (node (node (node (lf 79174434898054) (lf 126458199326806) (lf 79174434898054) (lf 79174434898054)) (lf 7852204085) (lf 12617996333166656897094) (lf 3449251)) (node (lf 119307280490633) (lf 1531963) (lf 1810645) (lf 3457359)) (node (lf 319523) (lf 630857) (lf 1630362445917470794) (lf 9663922192)) (node (lf 7315234859) (lf 15906611405) (lf 68727597867061) (lf 15436374118))))) (node (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 5436399631) (lf 136905641320661)) (node (node (lf 114908697043081) (lf 14630559834) (lf 114908697043081) (lf 114908697043081)) (lf 16443154611) (lf 118761685926086) (lf 3457297)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 6376087639) (lf 3408215)) (node (lf 1400995) (lf 1745101) (lf 15906726091) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 16912859260) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 63227757764691) (lf 13872528070710125068344)) (node (node (lf 10403111059) (lf 16913309820) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 16711885015) (lf 3260709)) (node (lf 14698373275) (lf 68723839311931) (lf 63229100089443) (lf 3359079)) (node (lf 10846928731713944436742) (lf 1646665) (lf 139104127393965) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 12483076154) (lf 5033287691) (lf 5033287691)) (lf 32439284441139) (lf 133605361344659) (lf 14020102025498287898684)) (node (lf 47830836387863) (lf 66524816023605) (lf 50033349713947) (lf 3424567)) (node (lf 990895282450497676) (lf 139101174472885) (lf 2007269) (lf 3539313)) (node (lf 3288670217) (lf 15638012041) (lf 1657395038596497456) (lf 12214255646))) (node (node (node (lf 13758505101) (lf 138551351017536) (lf 13758505101) (lf 13758505101)) (lf 133602945163411) (lf 16443449557) (lf 1056889)) (node (lf 118209782145159) (lf 136901614297241) (lf 1567303803656110156) (lf 3506497)) (node (lf 35736342700049) (lf 106115557171377) (lf 8121032777) (lf 3375485)) (node (lf 58827831861259) (lf 5436448843) (lf 134156727763122) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 12215238710) (lf 89070240874630) (lf 89070240874630)) (lf 11879686285) (lf 1504253957957566478) (lf 139104933028053)) (node (node (lf 7674638256168252850312) (lf 133055537627226) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443220149) (lf 118761685827734) (lf 3244315)) (node (lf 32437673615379) (lf 103916399648939) (lf 6376054815) (lf 3391835)) (node (lf 1384611) (lf 1630279) (lf 15772442795) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 63228026183699) (lf 136905641107641)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 828762948696850582) (lf 136903762043033) (lf 3211559)) (node (lf 12684894363) (lf 68723839311917) (lf 133606435250403) (lf 3342697)) (node (lf 100616656707719) (lf 5973352521) (lf 1925295) (lf 117657945423896))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 1089990970819895442) (lf 139104127525053)) (node (lf 47830836371475) (lf 66524279021593) (lf 12765570287405265141786) (lf 3211577)) (node (lf 52229017165851) (lf 16980091061) (lf 1612345848116297766) (lf 3539315)) (node (lf 12416524455) (lf 7181279307) (lf 64329148424243) (lf 14630469662))) (node (node (node (lf 17043571204107) (lf 15435874371) (lf 17043571204107) (lf 17043571204107)) (lf 8929043885775664726162) (lf 16443416725) (lf 3187075)) (node (lf 963870386017198214) (lf 106115288604825) (lf 16980353243) (lf 3227973)) (node (lf 12953329809) (lf 106115490054304) (lf 136904835915945) (lf 3383707)) (node (lf 102816082649227) (lf 7315628109) (lf 2007157) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 14362722390) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 663629) (lf 9150688575524852891828)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 48934106603545) (lf 3408159)) (node (lf 50031738740763) (lf 846779546229620890) (lf 14832771233) (lf 3342685)) (node (lf 1876137) (lf 6912925767) (lf 7315742797) (lf 128652524994576))) (node (node (node (lf 92918464454791) (lf 126456051843126) (lf 92918464454791) (lf 92918464454791)) (lf 106114751783085) (lf 120410953392339) (lf 136905573990584)) (node (node (lf 12147957909) (lf 136355683172466) (lf 12147957909) (lf 12147957909)) (lf 35737953558581) (lf 16711885001) (lf 3162411)) (node (lf 14832607387) (lf 12953559227) (lf 1876069) (lf 3457387)) (node (lf 6715398561535624495238) (lf 14564270279) (lf 7315726385) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 117660629778496) (lf 11476787339) (lf 11476787339)) (lf 92487031319405306755432466) (lf 7852433491) (lf 139104060407996)) (node (lf 47832447049751) (lf 106115288719541) (lf 120960977617098) (lf 3506491)) (node (lf 10551960966121102983190) (lf 35738222010417) (lf 128108608643271) (lf 3342709)) (node (lf 11879653513) (lf 58829979607051) (lf 1666395641519685682) (lf 15704342558))) (node (node (node (lf 2080497671) (lf 119861129461846) (lf 2080497671) (lf 2080497671)) (lf 4094074931) (lf 48934106587159) (lf 3293443)) (node (lf 84628054252200188107210760) (lf 7084382990303170461848) (lf 139103053766861) (lf 3342667)) (node (lf 10805780625) (lf 614467) (lf 1117020815994978472) (lf 3506559)) (node (lf 1417261) (lf 14832771277) (lf 68727329415253) (lf 1876003)))) (node (node (node (node (lf 4765048839) (lf 15436464230) (lf 4765048839) (lf 4765048839)) (lf 11745452199) (lf 14027399313) (lf 66528306077753)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 1396146124410372118) (lf 14564384981) (lf 3522847)) (node (lf 12550627475) (lf 102816283967642) (lf 14765654176) (lf 3228003)) (node (lf 1026919682631073954) (lf 118210990497927) (lf 8389500973) (lf 10200793112))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 106114751783057) (lf 120410819158163) (lf 68727329366077)) (node (lf 17044108140563) (lf 66524816023607) (lf 9150562459341049888920) (lf 3277107)) (node (lf 846764701211852940) (lf 12685107373) (lf 958565) (lf 3375473)) (node (lf 3288670247) (lf 15638077641) (lf 1657395038865129552) (lf 138548666662936))) (node (node (node (lf 13624500363) (lf 126456722931776) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 14564368595) (lf 25636634718)) (node (lf 100615582834823) (lf 106115288719513) (lf 120410617757850) (lf 3375425)) (node (lf 1318945) (lf 11806492703664571351088) (lf 8121032807) (lf 3449251)) (node (lf 15637749897) (lf 129207314768011) (lf 134706483585203) (lf 1425443))) (node (node (node (lf 44533509398543) (lf 128657222615126) (lf 44533509398543) (lf 44533509398543)) (lf 4094074901) (lf 12617996333166656897046) (lf 3482023)) (node (lf 119309428007061) (lf 33539064487979) (lf 16980353229) (lf 3490127)) (node (lf 352291) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 9663963152)) (node (lf 4094042157) (lf 14832738445) (lf 112434528969722038816768052) (lf 15704342563))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204a45ec441090d 0x153a45fc783046a 0xe32460c17d0306 0x8d43cd48c3877a) (w 0x231e45f85c6918b 0x1a52464c76f0e4d 0x232e36f86958ede 0x55a466c76f0dbd)) (q (w 0x1a0c37448cf822e 0xd9434086e68dd3 0x43418d48d18d3a 0x1d763af875c91a7) (w 0x1d7c3a048d58dc6 0x235e11a83648e83 0x207a256c4ad0719 0x157c31148d98abe))) (q (q (w 0x222c08b884a91b7 0x1a143b6865e91bb 0x23863b7875a91bf 0x1b42471c76f0ed9) (w 0x1c6435446d18ede 0x23961bf818d0de2 0x154c473c67f0e59 0x23ae0e782ac91d3)) (q (w 0x197c471c8e30eb5 0x1b0a477c8db11db 0xad415648e191c2 0x23ce1f888c291e3) (w 0x1a7a47ac76f0e7d 0x1d6439d48f78d06 0x16860c685a10d4a 0x197a39dc10d0639)))) (q (q (q (w 0x1a0c3bc48f98eee 0xab247dc69f0cbe 0x38424748fd817a 0x240608b815891ff) (w 0x3a463c55f118d 0x1af2481c18904d2 0x63412a86a10ec6 0x1af6193835e84ab)) (q (w 0x190a482c28d0c35 0x241e33085fd0652 0x24261da83bd091d 0x9aa469c32111a5) (w 0x82c329490b8506 0x13bc433490d840e 0x117c479490f90b2 0x136c26c851d0a3e))) (q (q (w 0x1c543ac86ee9223 0x18e2489c4e706fe 0x232c0ad4915895e 0xcdc429491786c6) (w 0xba40cf491990ce 0xd341a188409237 0xd0c18d49199232 0x247e3f8800e923b)) (q (w 0x402342c6850ecd 0xd343ee410185c6 0x1d1437e49218f96 0x1bfa492c7751247) (w 0x19f436346ff8e36 0x1da43b586e08cfb 0x1b4e3b586d28d8f 0x1fd400749278d2e))))) (q (q (q (q (w 0x24a6406800e8feb 0x3a3f6c7ed001d 0x19ec37947e98fd2 0x24b63b9865e9257) (w 0x24be27f84fb0719 0xd2c32b821106e1 0x246e177891a9263 0x21da256c4a30959)) (q (w 0x1f32499c5090a1a 0x3a49ac5110a1a 0x1b0a3fcc38d0ff2 0x238414e46c38ede) (w 0x235646a862691c3 0x194249bc6c30dbd 0x23cc49cc5450a8e 0x24ee277851f09ae))) (q (q (w 0x1a6449ec75f0e11 0x1c124a0c481127f 0x12043ad89438ede 0x251e33e8698928b) (w 0x1bea3f2c7e5001d 0x8dc1b846fb927a 0x220a4a5c34b1293 0x253642b882f057e)) (q (w 0x1da227bc4f70719 0x1a0434e494f8ed6 0x1a7646687048d03 0x63436787650d45) (w 0xccc11d819e8e0b 0x210c43d87f1102e 0x203448d4951841a 0x254e19a8339114e)))) (q (q (q (w 0x209c4aac237033d 0x5524abc8a7101a 0x8ec41341559282 0x1fc40cf495792ae) (w 0x1bb41bf47f190f6 0x61c0c4831892b3 0x15142a3865292b7 0x246e4ad891b12bb)) (q (w 0x2036453880d033d 0x246e17482ef1236 0x19ee0c6867b0d55 0x2552355c6050c6d) (w 0x151c2f249558476 0xc6a4afc54112b7 0x62415949618672 0x18142f24963830a))) (q (q (w 0x259e3b786f892cb 0x1c1c4b4c76b0e1d 0x25b633087dc92d7 0x25be332866110c9) (w 0x21924b8c6050c65 0x1a6a4b9c6670cd6 0x25de20889759246 0x25e60c281890555)) (q (w 0x25ee3e2850f102d 0x255410e82850555 0x25040ad421d92f2 0x25e628887c492ab) (w 0x25f645584291115 0x197c1b188cd0ed9 0x21642148862919b 0x26062af855092ff)))))) (q (q (q (q (q (w 0x56a4c1c5110fb5 0x1c1416948d191a2 0x1f8400742d39142 0x258e4b1800e930b) (w 0x1f644c3c5270fad 0x15042a385e29313 0x26360c281b89317 0x56a4c7c71b0eed)) (q (w 0x96418c499191f6 0x151c31a49938666 0x19fc3a149958a86 0x1cc63b78730932f) (w 0x66417c49998eb6 0x1d7c3a6499b8326 0x14402b808a8e9b 0x15e3b7874880a3))) (q (q (w 0x136426f83f307c5 0x1a163428748933b 0x1d2614182890635 0x1a844cfc7630cd9) (w 0x1f6a4d0c18d0002 0x1dac3a549a38be2 0x269e02b875a934b 0x1ca63a5876b0e51)) (q (w 0x1d2e45982bf10c1 0xaa24d1c9a30fb9 0x19b400049a9848a 0x17c42eb466d8cde) (w 0x26ae10281f48cdf 0x26b615e82bf0f79 0x14ca341c6830db1 0xd92299c18b0a82)))) (q (q (q (w 0x157c31449af857e 0x1be647a86f89363 0x194233fc67f0dc9 0x19fc3a148f58bde) (w 0x26ce2e283650cff 0x26d62f783210ca9 0x13da4dbc2bf0f95 0x26e626b84f789e6)) (q (w 0xa6a4ddc4670c2d 0x26f61b08937926e 0x23d62e9859311e9 0x19524dfc4d30639) (w 0x1d1439b49c18bde 0x194414786168e6f 0x93c18449c38cae 0x1cce3b58732938b))) (q (q (w 0x195a4e3c2430115 0x1a0c18349c98b26 0x273623586569397 0x235a4e7c55d0a99) (w 0xce432a48d78cba 0x274e11385c493a3 0x191a4eac65d1361 0xb0c43249d78b2a)) (q (w 0x122c1db83a493b3 0x14443e549db8922 0x277e22084de93bb 0x1caa4f0c5950b89) (w 0x23ac4c649e38ebe 0x2796276838c91d7 0x18924f3c4ed09ad 0x2386161855f11c2))))) (q (q (q (q (w 0xe324f4c4650719 0x12941c649eb88ce 0xed41c649ed893e 0x27be28c848f07e2) (w 0xbea4f8c4b70719 0xfcc26c41938326 0x189c4d385d685f7 0xa3430c49f38be2)) (q (w 0x27924fac6330c72 0x127431349f789d6 0x27ee2d7881293f3 0x27f642f852710c1) (w 0x18e247ac8f50af9 0x280615a89ff8aba 0x15d2501c28305ed 0x2816319863703ba))) (q (q (w 0x1602503c1d90c71 0x1e8c0074a098e6e 0x282e11383728f47 0x28361b9828906e1) (w 0x1bb2507c73f0b89 0x1bb61bf8001133e 0x267e2d885af0a61 0x936123824d1341)) (q (w 0x2846326828f0c35 0x284e24584610a39 0xbe20c7c18f001d 0x28561b8836f03aa) (w 0x285e319854713e9 0x147250cc2650565 0x12fc50dc52107ee 0x194250ec381070e)))) (q (q (q (w 0x287e1c684670b56 0xc72510c265063d 0xef428e4a23866a 0xc8432b4a258a3e) (w 0x28a62338650944f 0x2062515c45f09ad 0x14c2516c8170a0e 0x110424545318a82)) (q (w 0x23fe25688fe945f 0x1364518c46b0bc5 0x13bc32a4a33887a 0x15c42558632946b) (w 0x18cc0ee8636946f 0x12441db848a9473 0xfdc1ff808c9477 0xbee17d84de811b))) (q (q (w 0xffe28780c702ad 0x1a5a51ec2650bd9 0x249c0ac4a3f8ed6 0x290619381650612) (w 0x290e0bd841d0a3d 0x291632f88e30c4d 0x25a43b84a478be2 0x197c525c4c91493)) (q (w 0xf341e986ec949b 0x249e493830a949f 0xf8a528c4a70915 0x294e26c84d700ba) (w 0x295614d894702b5 0x295e14385df0c2d 0x235633488d506c1 0x146428e81710841))))))) (q (q (q (q (q (q (w 0x176252cc3870706 0x15f2182c583060a 0x5ac1b74a5b8b2a 0x28fe51f870e94bb) (w 0x33c52fc4250dd9 0x297a530c48108fa 0x158c0d34a5f8856 0x197a531c5530a9a)) (q (w 0x299e3a28a658eea 0x1acc5318a698e5a 0x35400086770e32 0x33c1e983970a22) (w 0x5c2b08a5f0906 0x1bf42a9854d0822 0x1d7c3a287090e56 0xe5c28887730eea))) (q (q (w 0xe32531c3cd07a6 0x27c2535c4b90966 0xa3c18c49f18962 0x22fc1b24a6d850e) (w 0x29c613285e494df 0xa6a539c31b1021 0x56a4a3c157128e 0x55a53ac47f127e)) (q (w 0xd341b749419282 0x197c4c7870c94ef 0x197a53cc481131f 0xb8c1584a7b8ee2) (w 0xcdc52e42e3835e 0x1da43b5877094fb 0x190453fc65f0ed3 0x1bce379837e9503)))) (q (q (q (w 0x157c534ca690a99 0x2a1620a85189507 0x1c32543c5850bc5 0x1da43234a898e36) (w 0x35c53c4a8b8cbe 0x2962546c7c514f3 0x2a1c2358a8f88ce 0x14740bb84209523)) (q (w 0x5dc2904a938a32 0x2a5e20a840c952b 0x1b2a54cc6830ef1 0xa6c3bc86cb8dd6) (w 0xb42454a9b8cbe 0x16142f64a9d890e 0x197c3b486428b0b 0x2a7e0af851e8ed3))) (q (q (w 0x2a8640e89f11409 0x2a8e54e83a5090d 0x2812552c2e50c71 0x129c28c4aa7894e) (w 0x2aae06387c49553 0x1dcc3af87090902 0x12ec1cb87a50cbe 0x2aa428c88170926)) (q (w 0x198c40e82870c36 0x207c5438509104e 0xe342d183fd07f2 0x16162c28a91103a) (w 0xfd42c284d71031 0x2074548838d07fa 0x118c50245858b5a 0x1d0e5338742950f))))) (q (q (q (q (w 0x35c0ab4a678b7e 0xff41fc85189523 0x10e4253838d155b 0x1ddc331865e955f) (w 0x124c23e870d0e36 0xff41fc88270a32 0x25ec40b84230b46 0xe344f88a868e1b)) (q (w 0x205c1cb870c8eef 0x2a1e1ff87c48e1b 0x1614557870d0eed 0x18a2386c81f103a) (w 0x290c409477791da 0x18a420d82cd0f06 0x1dbc39f875b0b7e 0x1e94284865f0eda))) (q (q (w 0x157c22084a91032 0x170a557c493104a 0x22fc384841b0e82 0x5e40bb847d0f06) (w 0x205c4bd84bf072e 0x147c28c8493155e 0x199c2c284230b26 0xff41c388250abe)) (q (w 0x5dc3d245c387f2 0x207c38685c28e83 0x207452c838c8b87 0x170c1c6845f08c2) (w 0x15322c2c585103a 0x5dc3c145c38abe 0x2ac605582ac8e1b 0x1612377c6ef06fd)))) (q (q (q (w 0x5e43d245858b5a 0x2ad630286509567 0xc3255bc4a71545 0x24bc55a430d822e) (w 0x2ae640e8663104e 0x2aee24985010a31 0x105440f8397151a 0x2afe0af8520957b)) (q (w 0x1e0c263841d02ae 0x1f1406b80730906 0x10442068a8d0926 0x1de4375869f072e) (w 0x1bf43b9875f0e12 0x207c32f87750e8a 0x2a3640e838d157a 0x2adc4bd880f102e))) (q (q (w 0x279a55ec5851572 0x2b0640c89e787b6 0x2af640e838d157a 0x18e4561c1d30ae9) (w 0x293c08a84cc958b 0x10ac21280d514c2 0x1dac387847d0902 0x1dcc3af87090ee2)) (q (w 0x205420a84191576 0xe5c1f2881b0fbe 0x78c186470f903e 0x28f42c882451022) (w 0xf2c53185250bda 0x1f7c40a870f081a 0x1b641cb82931036 0x1d1437e87790dd6)))))) (q (q (q (q (q (w 0x2ae440f865f0eea 0x1e0a186c7c50b0a 0x106c28f870f82e2 0x1cc3e2476b882a) (w 0x146420e87830ee3 0x1034261847d0926 0xc34270876b0822 0x1d7c3a287090dfa)) (q (w 0x2ae432f87730eea 0xe3440f83970b0a 0x205c40e897b157a 0x20741c68ac1156e) (w 0x1c2608b84cc861b 0x105420d870f0a45 0x2986378837e8e1f 0x197a531c2cd0f49))) (q (q (w 0x238c3144ab78a16 0x178a471c2c3156e 0x15342f78abb8a4a 0x1d7c3ad872b11b6) (w 0x199c3b687730ede 0xa1c30d4abd8abe 0x197a563c5e30bda 0x20943338abd957a)) (q (w 0x1ad2565c81f1593 0xb3c0d3837f1256 0x236c314854f0bf6 0x1dbc3af875b0e56) (w 0x238c55b876d0ee6 0x206c3ef88150f8a 0x1494412855f0cce 0xe6c40e863b158e)))) (q (q (q (w 0x207c2848acb0726 0x124c25487a51582 0x20741c683e51546 0xe5c53446b5861a) (w 0x20942af86670a0e 0x18ec5638525103e 0x1ad440b881d061a 0x1ad640e838d1582)) (q (w 0x142424988ed0c45 0x24bc32885ef1546 0x157c333881d0b0a 0x209c40f830d104a) (w 0xf6c4dc48e38d6a 0x5e43a188c69257 0x14743d28415083a 0x2b24249849d0a32))) (q (q (w 0xe5c40b88250cce 0x238c40b8a2d125e 0x1ad4413892b1032 0xc3440e838d103e) (w 0x1ad638d8710861b 0xc3430383871541 0x1c6e09584de8e23 0xa6a471ca990cbd)) (q (w 0x2a0c40f492b81ae 0x29a6477881e945b 0x127406389450c45 0x1e943e283970abe) (w 0x1cfc46349459526 0x1db43d2876f02f2 0x207c534865f093a 0x2a8c4a288169527))))) (q (q (q (q (w 0x207c3888825070e 0xc3423584670bde 0x2514551897a928b 0xc324a2c30d08ce) (w 0xe5c55e4a99893e 0x2a6440b8493103e 0x2a0a54cc711104a 0x2a0e40f8817072e)) (q (w 0x2a8c2f18525104a 0x251654c89450e22 0x2a8a238c0b908e1 0xc344a2897b093e) (w 0x238e4718308928b 0x146a54cc5c3103d 0x1c3620a841b0e1a 0x182c550c4fb0ca1))) (q (q (w 0xdb255bc661104e 0x2adc4a24abd8642 0x16141868711104a 0x197c52484ca861b) (w 0x147c23285208e23 0x292619b831a928b 0x103255bc92f0ca1 0x16b41864ac1872e)) (q (w 0x2b261cb8a2c861b 0x10f421c8933102e 0x209c3318525103e 0x161418685db156e) (w 0x14245414acb903a 0x6842a74a839032 0x2b3e280838c959b 0xc7a568c81d1596)))) (q (q (q (w 0x1f12569c319025e 0x1bac05e869f119e 0x197c1c78779091e 0x57c5698811145a) (w 0x206428486630a3a 0xb0c35981a68d3f 0x18a42a78719059e 0xdfc3ad872b0de2)) (q (w 0x1dcc2fd876f0ebe 0x197c53483930eda 0x124c25487a5145a 0x205400780110d3e) (w 0x157c40d87e10fbe 0x2b441c683e5103e 0x206454184450a12 0x2adc41386631596))) (q (q (w 0x163c40e85850bb6 0xb3e18685250bc2 0x1f141bfc0731321 0x10740af80bd0f06) (w 0x198c28c851d091e 0xab4407469f8a12 0x18a415a82c30de3 0x197c3b6876f0eb6)) (q (w 0x124c24284a90f4a 0xb3c00183a50d3e 0x149440c85091506 0x2adc41386630bc2) (w 0x157c2c2830d0bb6 0x2074565838d103e 0x5e446342cf95a2 0x14743d28415083a)))))))) (q (q (q (q (q (q (q (w 0x11f4249849d0a32 0x1dbc3a2873f0e16 0xe5c54c87270e5a 0xb3c220881712f6) (w 0x108c565838d15a2 0x209c3318525103e 0x161418685db156e 0x263c23e42cf903a)) (q (w 0x205c4bd83970d3f 0x20945028aa70926 0x2adc4138663059e 0x108c2c2881d0bb6) (w 0x197a167c81f061a 0x118452c4727924a 0x6e2395c30d08be 0x6e615682b3039e))) (q (q (w 0x203c39585091519 0x1405580b10372 0xc343f0872b0896 0x292a0dcc8171032) (w 0x2abc534865f0c7a 0x209424985090846 0x17bc534472b903e 0x124c3958827156e)) (q (w 0xfc45548519104a 0x16142c883cb07e6 0xe3440c8509059e 0x207418681b90872) (w 0x207421c8ace8e57 0x562396c30d0372 0x5cc463475f80e6 0x197c3b6876f0e7e)))) (q (q (q (w 0x146428e8415083a 0x18fc2df47738a12 0x1e0c408841b060e 0x204c4078a4304ca) (w 0x1b6431482cd0586 0x1dbc375873f0eb6 0x197c534876d0ef2 0x1dcc24984a90f4a)) (q (w 0x2a9c41388250abe 0x207c12285df156e 0x10e41c688190a12 0x104236cc1e3103a) (w 0x1d1424786fd071e 0x197c4c88775017a 0x1dbe15e83648edb 0x1db23b9c7710821))) (q (q (w 0x1f863e2876d80e6 0x28b63c1892582be 0x146428e8415083a 0x2092525c8190a12) (w 0x292c24984a714d2 0x1cb436c85e50bde 0x6e421c838d0e56 0x161440e88190a12)) (q (w 0x1dca0dcc2cf061a 0x197c3ba87450dfa 0x1e0c20a881f072e 0xb3e2768519083a) (w 0x1b66039897702b1 0xe5c16784930d3d 0x10f440b897b071a 0x108c40e81b90882))))) (q (q (q (q (w 0x20920dcc81f061a 0xc3655c82cf8cce 0x18da0dcc5850372 0x62c298458585c2) (w 0x9c60c482708a63 0x184a0dbc185036d 0x151c30b46138a8e 0x18662a386188c2f)) (q (w 0x9ba29ac18b0a69 0x61c0fa426f8312 0x7ce0c381f283eb 0x9ca0ddc1850375) (w 0x151c30a42738312 0x9b60c4826c8c2b 0x2412135c18904d5 0x151c30d469f8a8e))) (q (q (w 0x16ae2a285aa8c37 0x15d22b9c5430ae5 0x150c2bb45758a86 0x16a62a285a88aef) (w 0x22fa37ec1891215 0x151c4dd472b86aa 0x1dce0c389aa8e5b 0x295a3bac18b133d)) (q (w 0x11ac50849058a8e 0x7ae0bf81ea9217 0x180246dc66711b5 0xddc1ec46018a7e) (w 0x15ae29d856a87b3 0x17fa301c53f0c05 0x60412b45ff8a7e 0x94e0c0825284af)))) (q (q (q (w 0x10d20d3c17d034d 0xde4218443586f2 0x10ce1bc84328863 0x6a20f4c17f03d1) (w 0x60c29541a982fa 0x14a60c185288a57 0x233a296c1830a59 0x37c17148cf8a16)) (q (w 0x246e4a9891a85c7 0xb4a12ac18104a9 0x13f452c42d3900e 0x25de1bb8a4e92a7) (w 0x1b624cfc37914bd 0x58446746d98a22 0x19de33b80009357 0x233cc6790001))) (q (q (w 0x19cc00046718ce2 0x633a80008ce7 0x63233ac6a10319 0x1a940c646a18d46) (w 0x1a96353818c8d47 0x197a0c6c6a90319 0x1d14343465f8ef2 0x1a36375868c8d0f)) (q (w 0x1ab2353c7630e39 0x1d8c35b46a98ec6 0x19c63b286708d5b 0x1c7a350c7650d41) (w 0x1d6435846b78eb2 0x19ce3ac86728d63 0x1bba351c7590d45 0x1cf439046eb8eb2)))))) (q (q (q (q (q (w 0x639e80008ddf 0x1a4a352c73d0d49 0x1c6433b46938e32 0x1c6638c8a608cef) (w 0x3a33cc6dd0cf1 0x62c0074185830a 0x61e0c3800e8317 0x3a0c4c189001d)) (q (w 0x1f0c00741918322 0x1c763fe800e8dbb 0x3a38fc805001d 0x200400747219012) (w 0x3e3c0800e8e7b 0x67a003c007033d 0x340cf400b8016 0x67e1bd852a801b))) (q (q (w 0x14b2294c37b0a51 0x14e40cf452b86f6 0x14a629c8528833f 0x14d2295c5390a55) (w 0x15043ba452d8a82 0x1d1623189048a6b 0x16aa3acc5471215 0x199435e476387f2)) (q (w 0x1d962878a908d7b 0x231a10ec3670439 0x143c53c43678cce 0x126424a87188eeb) (w 0xabe157880e8ef3 0x133c24181530825 0x29944b4893d1246 0x6e23c0ca7b125a)))) (q (q (q (w 0xf4456041b98b5a 0x1ff60dc85b28f87 0x203a400c6d30611 0xa8c37e480585c2) (w 0x231e1ab86249013 0x253c3ad85c10c86 0x299453d88df132e 0x242e05885e4920b)) (q (w 0x26ee00580070311 0x242e2f1890b0895 0x284640c850b0f89 0x133a525c3f90a3d) (w 0x25a453d4a4f87a2 0x29361e88a4c94af 0x29a21d7c3af11c9 0xb341b24a598a12))) (q (q (w 0x298602d81f294bf 0xc7c18d820703e5 0x1b7a53cc009015e 0x234c2654a8391be) (w 0x1d0c2e248d38c8a 0x2a461818580951b 0x25a43998643099e 0x2a6646f8a7b0ece)) (q (w 0x1b02557c663104d 0x4bc32b46c18cee 0x23e43408a869573 0x2b2e0b684be9583) (w 0x11fa567c51f0a32 0xc32555c98f1556 0x8c40c64ad187f2 0x2006400869695a7))))) (q (q (q (q (w 0x17b2518c4611461 0x209256ac5e508c6 0x182c30388270cc2 0x2b664ba815895af) (w 0x2b6e532873714b5 0x2064292882707a2 0x28c440c85091042 0x287a56ec4eb09f6)) (q (w 0x4640f449319262 0x2a8452d88268233 0x299439b857d0b26 0x206454783d10a4a) (w 0xe3456e882114a6 0x208250fc1b9103a 0x2b745474adb95b6 0x20741c68a1f0bc6))) (q (q (w 0x4643364a1f8372 0xfbc38c89590d76 0x1141cc839103fa 0x15f42c184c9099e) (w 0x1cdc35a840f081a 0x206c53288f91246 0x4661e887df102a 0x1954547c2150b55)) (q (w 0x1f12550caa115bf 0xe6402186770222 0x103c20684cf0e46 0x46449186b5033e) (w 0x1f7c40a8a6511f2 0x152441085c907a2 0x146420a881708a2 0x10e422f881915ba)))) (q (q (q (w 0xe3450f8423087a 0x4660dc87fd103a 0x142421c8a531031 0x6e456e811912f6) (w 0x19ea08cc81d071a 0xe443764a1f865e 0xd241b84add8732 0x2aee2118aba95c3)) (q (w 0x22fc166841b1365 0x5b40b887a50f06 0x112a4d9c15f1026 0x31c1bf4ae38156) (w 0x103a573c78315cb 0x2ba603987278e4e 0x140420e81710a3d 0x2bac574878295d7))) (q (q (w 0x20841e885010ed6 0xdbc19086468ed7 0x2a6c53d82b5129e 0x914132880f0196) (w 0x4643b587c495d3 0x2a0c1b2476b8372 0x1a5436f836295db 0x3422585e295df)) (q (w 0x2bce33c870295e3 0x2c00680071309 0x2bde21185e695eb 0xf4437f8771081d) (w 0x105420e878311f2 0x5b428f47719042 0x15542b78af095f3 0x18141b483470c6a))))))) (q (q (q (q (q (q (w 0x2bc647d81568aab 0x291256ccad9081d 0x106c56c4afb8586 0x7944724ad980e6) (w 0x20842ca8a8a95fb 0x2bfe0b08ad89517 0x195a580c24511e1 0xad455e4b038672)) (q (w 0x1de42fd8a450c86 0x159c33d818d0de6 0x16fc113822d0392 0x253c2ca89070b8a) (w 0x241e46f873f14f6 0x26413a856904a9 0x11fc5228623052a 0x23e454488df0eb6))) (q (q (w 0x12745598a1a957b 0x79455e4ab38926 0x17bc190830b0612 0x241c4138ab70cae) (w 0x204453d86d31566 0x205440d881d024e 0x6e441085c90fbe 0x1dac40c84ed07ca)) (q (w 0x2af2483c10d0232 0xc84184835f0c42 0x209c55b86570bde 0x17142e385950b32) (w 0x237c36986df0e7e 0x22fc093881114f6 0x206c40e89071026 0x13b40dc88210b92)))) (q (q (q (w 0x1e0c08c876b1032 0x16545464907821a 0x11044838816951b 0xfe426b84db0846) (w 0x13b420a841d07e2 0x209408c876b1032 0x4341e58afe920f 0x12fc22082fb09ae)) (q (w 0x5e43c187c50f4a 0x146428f83871486 0xe1c5654ab389da 0x241c27685190a3e) (w 0x2af608c876b1032 0x209c563852515b5 0xc8446a4acb903a 0x2b2c55b86570bde))) (q (q (w 0x135c16683cb07ea 0x2af425484410f4a 0x57c2498ab31026 0x6e440e851f0a32) (w 0x1dac40c84ed070e 0x235648388250232 0xd8419381271021 0x2ace0b187c4920f)) (q (w 0xdca483c2cd120e 0x11fc3d280cb100a 0x2af650d84930976 0x5e43e283ff0f49) (w 0x17141138abd02be 0x23e439f88f71512 0x4342ca88df0cbe 0xfc426b84db0846))))) (q (q (q (q (w 0x2af62768821082a 0x5e43e28ae50f49 0x1e0c55e851f02be 0x2a1a55ec4ed1486) (w 0x286a543c10d02ce 0x2a1c3d284bb02da 0x16542e2874711ee 0xfc43c184db0e56)) (q (w 0x13b44108415083a 0x108c26c4a87904e 0x31c1ff847f021a 0x23e43408a890f8a) (w 0x1464249851f02be 0x146425d87a509da 0x13b455e8813150e 0xfc426b4a87904e))) (q (q (w 0x13b45548441157b 0x57c0868ac09597 0x147c28c84bb0f4a 0x2ad41fa83f909b6) (w 0x23545658817150e 0x6e43b5881909da 0xe8424841198232 0x4664bc81188ed7)) (q (w 0x209a46ac4fb155d 0x2b5c46a86631542 0x4640dc881d071a 0x6e41fe830c8373) (w 0x4bc26d48d58232 0x204c30286550aaa 0x19ac41383f50b4e 0xe1c40e8663061a)))) (q (q (q (w 0x147c3338825094e 0x2b4446a85190ffa 0xe3208cc1190372 0xc3640e81b989fa) (w 0x1556113832106e1 0xd823fec94f0c89 0x1b1c32248d58dd2 0x2a1e15a836e8d8f)) (q (w 0x207417582f115e9 0x2b5e541836095a3 0xcdc0a2808906e1 0x11fc34e83648113) (w 0x1f1424e82cd018e 0x5b445f88130f4a 0x1a760af817102e6 0x1952505ca0b0b89))) (q (q (w 0x254c1c64ae588c6 0x93c4a34aff903a 0x2c161a18654928f 0x1472583c171117d) (w 0x25a42674b09861a 0x2c36214869c9617 0x16fa587c0bd091d 0x91447e4b118b26)) (q (w 0x203c2eb847f1627 0x2bec4d28a89056a 0x17c453d88f9148e 0x16b446c85be95f7) (w 0x209c32889310b26 0x124c46f8afb0e7e 0x236640e838d08ce 0x24c640982cd148d)))))) (q (q (q (q (q (w 0x19b42078043099d 0x304064867512ee 0x11fc11582310ace 0x2a242fa835f0b7e) (w 0x1b7c39f89690dfe 0x237c53d88f9148a 0x10a43ef88151036 0x164c40982cd082a)) (q (w 0x209c32a86510642 0x147c20a88d91262 0x119c249830d08a2 0x205c21484b30f4a) (w 0x208c40e838d093e 0x2c3457f88250232 0xe3457f849f102e 0x4644118825103a))) (q (q (w 0xe641c889768193 0x24c62f785d291b3 0x1274063816114e9 0x2c2e5858a7a95f7) (w 0x1c2a586c07302b5 0x149c23e857d0e6e 0x2c5621483d1072e 0x296a58bc5ad103d)) (q (w 0x17c429388db1332 0x2c6621b8aa29333 0x5561cb807302a9 0x2612483ca83120d) (w 0x1742458a9d014e 0x10dc4c2c4d709b2 0x1da62ca87689637 0x1d7a58ec07315f5)))) (q (q (q (w 0x16b45344b1f91f6 0x644d04a698be2 0x94412581f9008a 0xc2c207840d0ad2) (w 0x1bfc2df85c50612 0x197c47c873f0d06 0xce42c9881111be 0x209c51a86510642)) (q (w 0x1f7c40a881b14d2 0xc845598ad69643 0xb344838827146a 0x2ace20a851e920f) (w 0x294c48388131642 0x136408684d70796 0x241c0af8ac0920f 0x241e26c810d0926))) (q (q (w 0x12cc23388170f4a 0x206457f849f08be 0xc3440e838d0192 0x32608c8823104a) (w 0x28465088b1b12f5 0x324508849f12f5 0x326186881d071a 0x25ee2cf859d11c9)) (q (w 0x187c1b982270b8d 0x1cfc3ad8629056a 0xdba508c75b0c46 0x2c22560c6430642) (w 0x20741c680c90962 0x2c26210851895ff 0x183c56fcadf0ca1 0x2bfc0b88b089637))))) (q (q (q (q (w 0x20741c684b1061a 0x43426c430d8192 0xf2c08684da95ff 0x2c8e2f786369643) (w 0x171a592c3271199 0xc32593c3650cfe 0x14041864b299436 0x22fc52f87a49657)) (q (w 0x57c0b9816d1026 0x107432f86e914bf 0x1e92596c825061a 0x5c40b68783163a) (w 0x2cbe1478616963b 0x2ca45958b2d0a31 0x2cae0b88a5e9653 0x434596c2450635))) (q (q (w 0x2cce1c784909663 0x1dc259ac0290921 0xc342498a590b5a 0x20842ca8ac08ee3) (w 0x1dc428f4a5994d2 0x208c18685010be2 0x195a3b8c8250232 0x292a560c651165e)) (q (w 0x20744e1830d09fe 0xc3427f8119070e 0x2ca440c8771104e 0x270e40e8af48ee3) (w 0x204a525c397162d 0x24bc32b4af586c2 0x182c21c8470965f 0x2b042328a2888e3)))) (q (q (q (w 0x171c0e286249453 0x2ac2274b378ad2 0x2c5a59cc48f090e 0xcbc0c64b3b8abe) (w 0x2cfe1b28812967b 0x2d06314827d0c01 0x2d0e30584390bc5 0x123a5a0cb410c45)) (q (w 0x18342f24b4581c6 0xfac1f4840c968f 0x11c00a86789693 0xf8a5a5c411081a) (w 0x5bc1b84b4d87ea 0x91414a86f0969f 0x1bc615a80bd0bae 0x1044206804707b1))) (q (q (w 0x2d46073876a87b3 0x15f25a9c38f091d 0x26121f4c3ef07d2 0x1bc423f49858882) (w 0x1cbe33d872e8de3 0x2d561ef812513bd 0x123a5abc28f0c35 0xa141374b598742)) (q (w 0x2d7618f831d16b7 0xe325afc39f091d 0xc4432b4b61873e 0x2d96091831c96c7) (w 0x11325b3c6df06c9 0x279c5b4c4db015e 0x2dae1c384ed07b6 0x190a534ca691049))))))))) (q (q (q (q (q (q (q (q (w 0x1de433d859d0656 0x14a412587230e4a 0xe5c23a85d30bae 0x1e94386840d166e) (w 0x205440d8493093a 0x29a4386c5f10fbe 0x1d744a786ff132e 0x29ec47c8a650e9a)) (q (w 0x205c26b83cb125a 0x2912534c579104a 0x1bfc4cb870d0de2 0x24f43a6875d129e) (w 0x24b453d88f914ca 0x113405784db0796 0xe0c2788a690846 0x17c440b8b6b0192))) (q (q (w 0x15e441288271046 0x209434e87708e1b 0x1a7640b88190852 0x1a72534cb1d0f89) (w 0x20642148a69144a 0x191258ec825102e 0x253c2eb84cb0602 0x24b453d874d12d2)) (q (w 0x20642148b1d09c2 0x208c2f888170e1a 0x135a386c825104e 0xfc40908387089a) (w 0x289428f8911061a 0x190c193881302e6 0x208c2f8881d0b2a 0x208453d894f104a)))) (q (q (q (w 0x165454c4b1d89e2 0x2c7440c842907a2 0x17c440b870d1042 0x1c3641288271046) (w 0x20424e9c9d306e1 0x1d04395470d8e1a 0xc9c1b08363059a 0x20940af81731026)) (q (w 0x8c416586bc8e57 0x1ba43958a248e83 0x207a54cc1190cbe 0x13c454c4ac99592) (w 0x2a663868811104e 0x11f426483cd0ef1 0x14ac3918ac70846 0x207c56483970a4a))) (q (q (w 0x206c40e85790b5a 0x172440b8825102a 0x206438681190706 0x25a4496893d1532) (w 0x2a442664ac994f6 0x208454583d10b2a 0x206440888271592 0x29ec39989691532)) (q (w 0x2a442708a249523 0x46432f86e90e56 0x1c3641388110e1a 0x2092395c0c71619) (w 0x29a640b842914d2 0x11f2548c0d512ed 0x4a42264a99872e 0x2b3c1f884d709b6))))) (q (q (q (q (w 0x1a74186838709da 0x241a34ec8230e1a 0x291c3d286f10846 0x24f428c84930972) (w 0xe042f8892d0e9a 0x29e2378c82709e2 0x16b4529844d0162 0x17c440b8a251526)) (q (w 0x13c41c183811046 0x205c3788415083e 0x234a378c8271046 0x9145348a2509c2) (w 0x1bc440c84290bae 0x205c34e83830c26 0x25a4496874d0e1a 0x208c2f88a7b129e))) (q (q (w 0x291a309c825104e 0x18fc4d9469d94c6 0x204c1668a4506c2 0x57c32f86e9104a) (w 0x5ec57387c48de3 0x124c25c87a50de2 0x297a378c15f102e 0x28943788519083e)) (q (w 0x197c3748827104a 0x2982378c6130232 0xc641b8831b040a 0x2a2c2ca832115d2) (w 0xc844e948d39042 0x265c4108a8b0b2a 0x13c4378490794ca 0x2b6c353819e9367)))) (q (q (q (w 0x208419783d10cea 0x207c4bd85ad0c8e 0x157c2b485fd0bf6 0x1e941668629148a) (w 0x205440d84930972 0x1d7441388250fbe 0x172453d894f125a 0x20824e9c119074e)) (q (w 0x207c2e285ad0b2a 0x105420f8367117e 0x204c4e9852106cf 0x29944cb8827104a) (w 0x2c5c46949d38232 0x12e431487a50abe 0x464496875d0926 0x241c59d85c691a7))) (q (q (w 0xad44698521082a 0xcdc1b8836f044e 0x205c413882513a6 0x138453289970e1a) (w 0x26cc40c86130de2 0x197c37488251656 0xd9e1b381188c27 0x25ec165823106bd)) (q (w 0x191c32285fd0bf6 0xe5c58b88208de3 0x1cc207841107a2 0x1c3620a841f0f06) (w 0x234e1b7813b0215 0x241e20b859d0b7d 0x1a7624984a90d39 0x1ba434e8b2b0a39)))))) (q (q (q (q (q (w 0x208c40986130cbe 0x13c44d9c825104e 0xe0c1da8b3893a7 0xe0c1ce8b3894bf) (w 0x298e52f852094c3 0x1ba459585010192 0x274c4d9865f0d3a 0x184c41388251046)) (q (w 0x1d0c1b340c99026 0x1a765418b2a86cf 0x209c41283670a41 0x184c0648119094a) (w 0x175a064c8250d3a 0x1d0e26c83678846 0x124c52382b514b1 0x29ec4a785f10a3a))) (q (q (w 0x274e1e584da9367 0x1cc3af8b21081d 0x3244d9815f0f8a 0x209447c86ff0d02) (w 0x26ce20d88271046 0x1e0c4d981730ee1 0x26ce18680c91486 0x13b43b885151651)) (q (w 0x28923b8c30d1366 0x13c43b880c902e6 0x26cc5958a629367 0x237c36f8771094a) (w 0x1f123b8c613104a 0xcdc1b849b3822e 0x89c4d9881114b3 0x25a44cb84cb0b8e)))) (q (q (q (w 0x13842af8a7b14ca 0x293441049b39032 0x20644d9881f0b5a 0xed424384230882) (w 0x147429084e1082a 0x46425280c9104a 0x3240b986130ee2 0xfe41c38ac08193)) (q (w 0x289428f830d0c27 0x20923b8c0c90a06 0x1e9234ec7710d3a 0x22fc0bc87c50e56) (w 0x23e44cb86810b8a 0x1cae3c1815f14ca 0x2bc3b8c3e309b5 0x26ce529844d0012))) (q (q (w 0x298e2f783211469 0x464534c5031449 0xaaa53cc0c90d3a 0x1c3408c4a8b84ca) (w 0x29144da83608e1b 0x5cc40982cd136b 0x164c51383629527 0x105420f872b117e)) (q (w 0x57c064869d0232 0x5cc409865f0dd2 0x1e0a395c51914f2 0x105420f8ac98fc2) (w 0x46439588170a32 0x1cae53c815f0d3a 0x1e9432f86e91525 0x209439584930972))))) (q (q (q (q (w 0x57c064869d0232 0x326064850314f2 0x7ae35186b903d5 0x1a7632282b51645) (w 0x136c21183cb11e9 0xa0c138472b89b2 0x120a47ac2b30562 0xe3253cc42d019e)) (q (w 0x2d62250c4ab0942 0x12d41c64a9381ce 0xbcc1b944b5897a 0x2b9e23589f4959f) (w 0x230e23283f71185 0x18e2574cb6909ad 0xc9c1b04b0d85e6 0x2c8e1938362963b))) (q (q (w 0xac0e782a5036d 0x26a20dbc48f0ab6 0xd3432b4b29856a 0x184416d86349657) (w 0x69c33b86b29677 0x16941a0865696b3 0x184419e865496d3 0x2dbe1e58ae896db)) (q (w 0xc6418e80ad04dd 0xe0c1df89f496e3 0x10341c18b6e96e7 0x205c5b58397061a) (w 0x1e0c20e830c96df 0x1bfc5b7876d16e6 0x1f142d6881f11f2 0x105428e815f103a)))) (q (q (q (w 0x1db640c80c90a32 0x1d1c47b875f0f89 0x136c2ae810d0b7e 0x10741f889f50f06) (w 0x20745b9830d070e 0x146420a851d02be 0x1db441085950192 0x20642788819104e)) (q (w 0x19d435681e88e8f 0x1db62ae8a168d5b 0x57c5b5841d1591 0x13bc28c84150a3a) (w 0x2c5a564c8190e8e 0x105447c86ff16de 0x20643a384ef0a32 0xc3420f87830fc2))) (q (q (w 0x105428e815f1592 0x20643a384ef0a32 0x1e0c3f08ae89593 0x57c1c3841d07e2) (w 0x13bc28c84150a3a 0x174a3f0c8190e8e 0x149c58bc92d0e9a 0x18e42f781b7103e)) (q (w 0xed421189b30c66 0xc345298383077e 0x2b24410852d0fc2 0x208c3a384ef0a32) (w 0x23423a3c8190192 0x108c17d47e180e6 0x31c0ab847f021a 0x23cc28f815f0f8a))))))) (q (q (q (q (q (q (w 0x13b4258849315d2 0x2a2434084bb0f4a 0x206440e89f111f2 0x3243a384a7102e) (w 0x39413182b28e8f 0x2dbe16d86369593 0x2bc25bac28f0c31 0xd4432b4b77821a)) (q (w 0x15bc5524b798b4a 0xe0c1c3830c96f7 0x120c04c8b4a96fb 0x1c8c39287190722) (w 0xa5c1e98b589697 0x103404c81bf0036 0x14a41cb84830aa2 0x18f42e985d71696))) (q (q (w 0x138c38785c70b7e 0x1f7c40a881b09c2 0x1e925a5c9070852 0x1484379816d092e) (w 0x205440d84150832 0x10440a987c496b3 0x25c00d867916b2 0xe5c23e84830aa2)) (q (w 0x132402585ad103e 0x1d344838b4b0996 0x1bfc54486b513c6 0x237c47c892d0e7e) (w 0x205440e89f50aba 0x2df406485790fbe 0x1d1c4118429104e 0xfc41f98aa89697)))) (q (q (q (w 0x15d40ca861896b3 0xee42d68aa716ff 0x2d2c40b89f51672 0x3243a384c1103a) (w 0x32c4074b4b96fa 0xbb416d8b818f4a 0x270a176c6110c6e 0x168c2d2830d0ae2)) (q (w 0x91414b82ae9707 0x2f42f7862d0bae 0xf2c2c842af8342 0x13844e184c9121a) (w 0x2e0c15786511472 0x15742a8842905da 0xb9417a8b80855f 0x270c2818b788c5b))) (q (q (w 0xabc17686390c5a 0x1ad44f1874d0906 0xe5c47c892d1512 0x10a42d6881f0a66) (w 0x2d2c06488230e8e 0x1e0c4928a1a855f 0x24bc5548415083a 0x2d2c40e83b9061a)) (q (w 0x2df43a384c11672 0xbb606482af102e 0x57c1b4832115e9 0x24bc2d18a1b0cae) (w 0x18b615a881d061a 0x2aa2492ca6f1025 0x18b452f8a6f8a06 0x1d1c26088df0dbe))))) (q (q (q (q (w 0x32415788170c72 0x1c3a157cb4b05da 0x172c32042ed89c2 0x1d9c2df82ed149a) (w 0x208c46f8adb0e7e 0x20842ca874707a2 0x20744fa855d055e 0xbb64138b7d0192)) (q (w 0xe3c1cb8b39102d 0x5cc20e88be8b97 0x2a142e3851d0a32 0x2074176892f061a) (w 0x15742b688df0e7e 0xc04539462d8192 0x5cc40983610642 0x434122851d02be))) (q (q (w 0x293426785d709c2 0xad431985ef0852 0x1ad446f86df0c72 0x208c47c892d0e9a) (w 0x20843a383d10c5a 0x2aa2387c0c9055e 0x6dc497838f152e 0x1bfc387881714c2)) (q (w 0x14b4260881d11f2 0x1d1c157882107a2 0x324316863905da 0x15342da857c85db) (w 0x1bfc4f18733081a 0x172c47c892d14f6 0x2df4176881f0a4e 0x1304157882107a2)))) (q (q (q (w 0x2a62157c8230e8e 0x18b64c782ed8852 0x205c3d284291555 0xabc24984a70976) (w 0xabe06488230e8e 0x17b2387c60916dd 0x85432a4747888e 0xff41fa84d6931f)) (q (w 0x2a5e1fb838c94e7 0x22a54cc2650635 0x270c01d816900ca 0x89c17982f5117e) (w 0x18141a18652917f 0x14840b98b069387 0x157446f873f0b8e 0xabc08c84b7077e))) (q (q (w 0x13c428c4aab8192 0x2bd60b8852095b7 0x2aac583c41b0f06 0xabc08c83bf096e) (w 0xcd41b64aab8192 0x204c54d88049697 0xc6c40883270602 0x108c2ef84cb021a)) (q (w 0x12dc2478487017a 0x206415a80c90232 0x191419088f90d6a 0xabc2f788df0ece) (w 0x2bd45168520900b 0x18cc31c8805076a 0xabc08c84b71556 0x19da402c8270192)))))) (q (q (q (q (q (w 0x267c39184830182 0x22fc00b852b0f4a 0x206c2e385510a9a 0x1b41d387df102a) (w 0x57c0b98b3e8183 0x148438687c49023 0xf4c06085b71022 0x205c525840d0822)) (q (w 0x20842d6881f100a 0x278c320859d0b2a 0x1cfc3b386ff1512 0x237c47c892d0dbe) (w 0x17bc41385c91032 0x18e415a86330c12 0xabc08c84b71556 0x13c44c240c18192))) (q (q (w 0x9dc0688a9a8e1b 0x5c35181a70cf2 0x14ac2a685530ac6 0x16b435b86b1103e) (w 0xf6402386f50dee 0x205c525840d0822 0x167c2ca88210e1a 0x278c32086450b3a)) (q (w 0x23e449687670dfe 0x206c06084c111be 0x209c2e487df102a 0x18e415a86330bde) (w 0xabc08c84b71556 0x105458340c18192 0xabc08c84b70182 0x5cc49240c18192)))) (q (q (q (w 0xefc28c43d982be 0x3241578119096e 0x147420f83d88d47 0xad446f86df0a32) (w 0x30427086a30c72 0x3241578119096e 0xf6628185188183 0x12dc3028633077e)) (q (w 0x30406482af0232 0xe0c3078a048183 0xabe2d286528193 0x18ca351cb1b0719) (w 0x168c56046b1877e 0x17c432246b7871a 0x8ac118867a8deb 0x15940d1854e8def))) (q (q (w 0x1c3606b815a8acb 0xdba3efc16f06dd 0x1d542ff480585c2 0xfcc4f447198e32) (w 0xa0422d87188eab 0x206e30385e29023 0x204632388110c81 0x9aa45fc0d7119d)) (q (w 0x9a418f4925850a 0x27a651f815c930b 0x160a516c6bf04a5 0x117c2274a4b83ce) (w 0x2c1e2f785d69557 0x195432883f9151d 0x2c6e1c385aa951f 0x11f259fc42908fd))))) (q (q (q (q (w 0x240c18d4b6f8852 0x31c2148a7496f3 0x13244b5848294eb 0x129c2768ae892d7) (w 0x24bc35b4b7d93e2 0x2e0630886368d6f 0x24ba5c1c6110ca9 0x2e16290851f096e)) (q (w 0x295253ac07314e9 0x198c0604b87818a 0x1e0c53a87c49713 0x204a3c1c15f02f6) (w 0x208c3c18a758cd6 0x12ec08c88170f4a 0x20745c284b7094e 0x124c5c488270182))) (q (q (w 0xf6440c80c1059e 0xc2a3c1cb89104e 0xfe45954b8b8d06 0x19ac412881313e2) (w 0x30440e88c30cce 0x1ac2595cb89104e 0x14725c6c1190c0a 0x19ac4098b8f82e6)) (q (w 0x2e4606087831656 0x172c2c883cb12d5 0x10a42d6881f0a66 0xa72299c8191046) (w 0x13240d087130d96 0x14b42d983d10ab6 0x81406585331042 0x1e942148371101e)))) (q (q (q (w 0x193415a82e115a2 0x18e458688170c92 0xed41df8a5f0c66 0x138427d892f0a2e) (w 0x204c5c688231722 0x2e24413881d0cd6 0x206406087831656 0x302299c0c1059e)) (q (w 0x5cc53a45cb955e 0x198c41384ef0a3e 0x2ba2324c0c10a66 0x27c425384b107e2) (w 0x19241de8119059e 0x2074331882709de 0x2e3a08cc5330182 0x172c335881309de))) (q (q (w 0x30606081190a66 0x2dd208cc2110ca5 0xb3e31b836f08d6 0x25ea299c4670c31) (w 0xc722e5c5fd0bf6 0x12a4247464983de 0x1e0e166883c8e27 0x25ea409c1f1063d)) (q (w 0x27822b4c5670ad2 0x44c33c467f8cfe 0xcb41b0481d821e 0x45433b481f858e) (w 0x14040dc48218222 0xc7a413c5190373 0x1f924b5c31d050a 0x29d641a800d0016)))))))) (q (q (q (q (q (q (q (w 0x29d2557c1270639 0x117c2f14a75800e 0x28412a4ad188ce 0x279623289e4961b) (w 0x2cae26d80af09ad 0x2b8a4aac0c712a9 0x98418c4ae388be 0x29d641a8a749713)) (q (w 0x2e361a282e906dd 0xdba5c8c2690635 0xd1453a4b93868a 0x240c3a34b958692) (w 0x18242f24b978fca 0xa42474b9984c2 0x2aee55d8a5a9737 0x2e7618e80ad0631))) (q (q (w 0x2e7e17482ef14e9 0x18ca5d0c4f709b1 0x93c2ea4ae795ce 0x27d45bf8a049747) (w 0x2dfe143826e93eb 0x174a394c7290ba9 0x13624d3c8db134e 0x26f25d2c38d08ca)) (q (w 0x123a4dec65d057a 0x2a40c44aab9556 0x136c2308a96974f 0xa1c1354a9789be) (w 0x190a5d4c5ed0bc6 0x110c4ed4bab8b36 0x2ebe22085ec975b 0x11042f182870bd9)))) (q (q (q (w 0x2ec413585ec9763 0x7bc5ae4bb38882 0xbec1db8ba4976b 0x2c8a5d2c4910916) (w 0xac233fc2350cfe 0xe741c64bb78366 0x2eee29385d29773 0x175a5dec9951145)) (q (w 0x93c14c4bbf934a 0xf0c1dc848e9783 0xa241b482f69787 0x2dd21b4c6371472) (w 0x124c5a94b758c9a 0x2f1630285e296a7 0x2e825e3c4610899 0x13ce1c184f315ca))) (q (q (w 0x2b961238329060d 0x190a5d0c5a70cad 0x149c2ea4bc98b2a 0x1644187826a9797) (w 0x194432983f3050a 0xc3c2c843f38b46 0x1346328865309a2 0x136a327c64f137d)) (q (w 0x162432786550622 0x18d437e84d10b0e 0xe3425083c31216 0x17942f180b107e6) (w 0x9aa1f9cad10c0a 0xfcc0ce85451386 0x18142f285e30162 0x16941a0865287e7))))) (q (q (q (q (w 0x1bf414185431376 0xfcc31b8a390c66 0x18142f285e30162 0x13464bc80c087e7) (w 0x10422c3c4a71269 0x106c2e34589872e 0x193e27684da8b4b 0x29524dfc5af09a1)) (q (w 0x198c2df49c381ae 0x1464098852094ab 0xc9c4e5865e8263 0x7a433b86ba9397) (w 0x2c003871e8d77 0x8dc0034bcd913e 0x8dc4dd4bcf8476 0x1f4c0064bd18476))) (q (q (w 0x2c00387e897a7 0x1c36e47e99092 0x2f4e5e987d30016 0x6ee11285b10375) (w 0x61a3f4c00d0fd1 0x2f5e18e8bd583de 0x1c005800d0fd9 0x37c1594bd990ba)) (q (w 0x2b5434f4bdb8362 0xe5c42b469f8bca 0xa2418c4bdd90be 0x2f861a08b7097bf) (w 0x185a5f1c4610895 0xff42d549cd939a 0x2f9e32a865317cb 0x82c2d5490d921a)))) (q (q (q (w 0x263e4c7865097d3 0x2fae2ad85ad0a59 0x2f7a5f6c5af1071 0x73c1124bdf8506) (w 0x273430a4bef83aa 0x273629a85e48c2b 0x2fc6245862f0bc5 0x2fce33d8725033d)) (q (w 0x103a5fac3d10819 0xfec0a44bf787a2 0xc721fdc5010a3e 0x6c41594bf98442) (w 0xbac178800697f7 0x2ffe5d3831e97fb 0x20da600c6050231 0xe5c41b4c038a4e))) (q (q (w 0x301e199836e980b 0x30261e983cd133d 0x2f92605c21b17bd 0x2f9632a865303e2) (w 0xdca57bc5ef15ed 0x2bc2f34c0d85e2 0x16543eb4c0f9722 0x304e249851c9823)) (q (w 0x30562458a9d01d1 0x8f40d6807b0449 0x107420f838c982f 0x18dc1e18ac29833) (w 0xe0c5624ac38c6a 0x2b16561861908ce 0x71413d83eb075d 0x190c32085bf03fe)))))) (q (q (q (q (q (w 0x136a1d7c6630b82 0x16c43e24c1b824a 0x30762af85c08f8b 0x307e23e86fb0819) (w 0xdb2557c343155d 0xf443934c218672 0xcf432947278a12 0xbc46104c238c22)) (q (w 0x309e1e887ce984b 0x1362614c3d10999 0x141d24c2b824e 0x299a616c44f1672) (w 0x1952533c6630b2a 0xf0c2bb4c2f869e 0x23a2bbc63103ba 0x2992318c3bb02de))) (q (q (w 0x1e9a474c52711d2 0x1c82618c83d093a 0xdba619c7a3093a 0xb741b94c35843a) (w 0x2c41384c378476 0x15d261cc2870bbe 0xe1c2104c3b877e 0xf4445a4c3d8706)) (q (w 0x1a163428642987f 0x310624383b91545 0xac415580a904e1 0x13ec2d5865a9887) (w 0xf0401e4c45870e 0xd241a28bd2988f 0xe407081089893 0x3136200806a9897)))) (q (q (q (w 0x313e17882eb17a5 0x314624383b90c71 0xc6c18e81ef174d 0x9041218a7498a7) (w 0x315e278891098ab 0x279262cc9ed0a41 0x8443b14c5b894a 0x2b8e2428ae28ec7)) (q (w 0x2e7a5bac46b16e9 0x5ac5c64b9f85be 0x2c8e3328b22971b 0x2782384c50b0e11) (w 0x344dd49e18cc6 0x1bd633086f49377 0x2cfa4ebc66313ad 0x39c5fd4b3f8a0e))) (q (q (w 0x11c6251847097f7 0x1d7a3e1c5090f85 0xef452f475f8a22 0x2406285890094bf) (w 0x29e2176c50905d9 0x198440f4a798a1e 0x1c36287870c903f 0x2b1a255c4ab18a1)) (q (w 0xe2c0644ac79316 0x1c6629f87188193 0x19fa316c5090c59 0x5fc35d467f8cd6) (w 0x13ce1c584f28d77 0x23ba561c9951585 0x198452348ef8cce 0x2b662888ad8948f))))) (q (q (q (q (w 0x2bea59bc667166d 0x14f44bd4afb8a1e 0x15a629d856892f7 0x25522e5c53d0b95) (w 0x143460f49558a1e 0x5562868154983f 0x1e025bec4b116f9 0x199c50847818a22)) (q (w 0x241633089049423 0x3b6076800501dd 0x241a077c50508e1 0x141c5b744718cc6) (w 0x2dbe1348c0e920f 0x2225dac0091769 0x1424526408982de 0x2c963328b24949b))) (q (q (w 0x2c524e5c6651395 0x266c5a54b158a1a 0x1fa642487e8981f 0x314656a861b0bc9) (w 0x23d259ac0251669 0x16c441b4c5d8362 0x16bc4074c5f901e 0x318e293854e98c3)) (q (w 0x22ba632c7250a55 0xe942474c67872e 0x31ae01282b098d3 0x1df20d9c1b31585) (w 0xb42636c41b02f6 0x2aca367c6a10d9e 0x157c45d4ab389c2 0x11845844c6f915e)))) (q (q (q (w 0x69a584c383070e 0x1cbc2b54c718d5e 0x11be23780ba8ad7 0x1cbe31a82870559) (w 0x31ce455855f116d 0x31d6454855f1165 0x2f3c005800d0e39 0xb5c63bc23b046e)) (q (w 0x1c8263cc89710be 0x228c003800b001a 0x8dc16b82e118f7 0xf442c14c7d83aa) (w 0x3206053831a98ff 0x1a7a641c0e30559 0x10a42e94c8584ca 0x32262778656990f))) (q (q (w 0x229a645c50113d9 0x3236451889f0be2 0x1c8449485f11799 0x3234003800b001a) (w 0x89415083189253 0x2c006818a991f 0x26ea648c541000e 0x340c24c9384b2)) (q (w 0x2d2e11b8b4a992b 0x1e6264bc4630c31 0x8641b64c998836 0x1ab24c9c3331326) (w 0x1a9436d4c9b83f6 0x32762f8883c8db7 0x327e178823b06d9 0x20ba650c5b10a61))))))) (q (q (q (q (q (q (w 0x157c3124ca39862 0x2fb62ca8bec994b 0x2a72653c4410bc5 0x49c26d4ca98882) (w 0x1c6e1ef871a9957 0xc7c18e833f1925 0x32be1328318995b 0x994545802b0559)) (q (w 0x6bc64982ac9963 0xa342f2402b8056 0x185630a86529967 0x2cfa329c7c50fa9) (w 0x134c22547c5893a 0x185458d8616996b 0x32de1468b1b97ce 0x31aa65cc5af17cd))) (q (q (w 0xef431c4027804e 0x96430c4c6b877e 0x1ca42a7461984ca 0x32ee053831e8e53) (w 0x153a65ec0e30f3d 0x26942ea4cbf8abe 0x2c6c10886149983 0x330e3508c708c2b)) (q (w 0x137a662c0a70db9 0x3941564cc78796 0x332e187836c9993 0x33363308a7f0de9) (w 0x1d9c2658af70c89 0x2bde47c88df0d6a 0x18e265fc989197d 0x234a667c6350a66)))) (q (q (q (w 0x5e41b9851d03ae 0x15a424c862283af 0xdca469c66112f6 0x334e1778cd182f2) (w 0x175266ac24f0535 0xcf418d46858d0a 0x23e437f841299af 0x336e288879e99b3)) (q (w 0x1ed4005800d0f45 0x1cf266ec7b5000e 0x226c006800b000e 0x1cc47d89008e7b) (w 0x34003818691f7 0x18d6302863499bf 0xc62670c5271115 0x3143d74ce38672))) (q (q (w 0x13c0354ce581ae 0x210a027c1490286 0x1ae3d487c9018e 0x33943d380c7105d) (w 0x2fde5fb883899cf 0x1c72007c00b001d 0x33a6005800d000e 0xd1c1b74ceb912e)) (q (w 0x2f360068bcc99db 0x22f25d2c4411749 0x22f2677c3b90786 0x3102678c3b5077a) (w 0x1d5451888bd0aae 0xbec4ef8cef071a 0x29922abc44109b2 0x35c14e47558cc6))))) (q (q (q (q (w 0x2d1e1308b4699df 0xd82679c38f0061 0x63267ac2bd02c6 0x33de29f81c104fa) (w 0x33e606e80e1030d 0x33ee2a385430c65 0x103c1cb83d11151 0x19ac1af4cfd8822)) (q (w 0x1edc0b187d499ff 0x2bb615f8aec9a03 0x7ca681c23f06e1 0xdc20f9c5350b1e) (w 0x6640c942418482 0x198c20d8a8c8327 0x20bc67389468b1f 0x23b64768624928f))) (q (q (w 0x205a50fc32d143d 0x1bdc3ab4d05847e 0x310a683c27d0bfe 0x17f45f94d098b92) (w 0x6c0d44bf38be2 0x34360d587f09a17 0x187e2e0861f0c85 0x343e312863f0b81)) (q (w 0x19b2688c7370afd 0x12ec31b4d138226 0x345e2d7887e9a2b 0x34662ca8d110ea9) (w 0x1da25c5cb8b0cbd 0x13f460c4769926a 0x29ac68dc5210a3a 0x347e3c68d1d95d6)))) (q (q (q (w 0x17943b4c5ef0ed1 0x215c19386650a62 0x348668b85b10af2 0x2a6c36f814b06c1) (w 0x24d4691c8df11c6 0x1f3442b83270cca 0x34964178881049e 0x1ebc25d87690c6d)) (q (w 0x349415a894d057a 0x19944178d171a42 0x1da64218857064e 0x21ec0af81651a3d) (w 0x238a68fc1630f5e 0x1f3443b8933022e 0x169611a85a49a43 0x112a692c5ef1791))) (q (q (w 0xa7a693c5ed15aa 0x34ae05e8d298342 0x198c21183d11615 0x14d42d785ed10fe) (w 0xd243f84b0b822e 0x21dc4998b0a9a5b 0x349443f4b0b8f9a 0x1fc2692c5af139a)) (q (w 0xdcc1a48d2f85de 0x34c60b58b8d06e2 0x43427881731221 0x253c692491190f6) (w 0x13a692c66314f6 0x2e4e5c98a1d0516 0x13c40b98b8d068a 0x349649a8d249a67)))))) (q (q (q (q (q (w 0x1d7c1b8823f0f19 0x197c47b891102e6 0x24d419087690cc6 0x1f344218b0b1a4a) (w 0x28346068d2c9617 0x1fc2692c17306e2 0x34c45c6823b046e 0x339c3318af09a6b)) (q (w 0x21dc49981171a6a 0x24d44714d378f9a 0x34dc12786631222 0x34e64218881105e) (w 0x1b469dc1a10449 0x34ca69fc29f1a7b 0x1fc40b9836f05d6 0xc8411d823f046e))) (q (q (w 0x35060b983709a67 0x34dc69c83211a66 0xd146964d339086 0x34de0b9836e9a5b) (w 0x2c2e3b48b0b1a65 0x1fc40b08b8d0f5d 0x8ec11f82370f1a 0x18ec29a8c509a67)) (q (w 0x45c48888769a73 0x28346928d389223 0x57c3b487cd1a66 0x53c54d4d399616) (w 0x1b4c44183090cc2 0x339c66a86c51a4a 0x34e4440824f1a62 0xdc41b98321056a)))) (q (q (q (w 0x1f34585815f1a66 0x53e3b48843105e 0x18da3b4c9970ea9 0x33d2585c60905d6) (w 0x339c15e8937926e 0x2682698c82f0f5e 0x33415d82b70452 0x1b7c0ab836106c6)) (q (w 0x1b44038806f0d02 0x19941848a410dae 0x315c43b4a41864e 0x1e34520810d022e) (w 0x21ec43c88691a3a 0x30642904a418fde 0x350e069866c9a73 0x34c619386651a61))) (q (q (w 0x215c0a7824502da 0x29026a2c8430f9a 0x91441787cd126a 0x35144218857029e) (w 0x34c43e688571a3e 0x215c0a782451086 0x8fc5a74a418f9a 0x24444008156969f)) (q (w 0x8dc14187f09003 0x34c61b8836f0476 0x9ac49980ad18ad 0x34c419083451002) (w 0x21ec69a817319ce 0x29040a782451086 0x339c14d48018f9a 0x1b5433e882f1a6a))))) (q (q (q (q (w 0xc8415a89110612 0x57c6998d3106e6 0x91442187cd1002 0x1fc20a7ca41029e) (w 0x4fa36ac34f06a2 0x16c443e420f841e 0x2446312855f1003 0x2442520ca6b0a39)) (q (w 0x25341b086e30eba 0x194455a85ef1106 0x215c335814f110a 0x244432589cc9223) (w 0x192e0a788850642 0x2214325864d1399 0x157c476464b829e 0x25342d8887d126a))) (q (q (w 0x19542f786051106 0x215c335814f110a 0x53c442864b0a06 0x2bc41808a9a8c97) (w 0x23b63358cf48c9b 0x14c2488c3f914d5 0x2a0c67a4d338b46 0x1ebc15e8ce70c9a)) (q (w 0x115c301464d905e 0x1aa635486749507 0x19b40d280d3053d 0x7e42d8867510fa) (w 0xadc0878113060e 0x348c47186d30d96 0x21a453d865f119a 0x220412787ef10f2)))) (q (q (w 0x19526a2c66b037a 0x1d0a6a2cd450daa 0x29ec47189a5021a 0x20bc440824f1a42) (w 0x1f346a2866b0bde 0x53c4428857126a 0x20023a1c843105e 0x175468b88018a4e)) (q (w 0x19542f78a7b134a 0xc844178881049e 0x215c0a788850cd6 0x192c49a87431086) (w 0x1a43 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,564555065922452710034360025104),(19,101167351849095),(21,68915671629080378624761991),(39,66498447197157976790171792),(40,6494024117452704669832),(43,3383667),(53,963872585039691799),(68,8117508750869745844369),(70,8154384215269987958920),(96,1425502),(100,1139547610359202005),(118,117659959230615),(119,1139544310817661081),(128,55314591967526261657600136),(140,1139544858761240749),(152,14497218715),(167,7896044233145682206806),(170,255042247670697459528776204305),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,1116998273120706712),(207,194621209362531),(211,1324087979945549830),(212,1324114368224616454),(217,9187577528183787217063),(219,574474002033400409435051335854),(220,15302631624),(221,55012618834602977764950150),(235,972883634733523097),(244,1342104577746755594),(245,262473513392650549699564290058),(249,124806113878154),(250,1053944578930204810),(263,6936773003967330467988),(270,8412584596255769239727),(288,869298093786661009),(294,16616688732438838669006218255830958086),(297,11289668611578937106450),(298,282280554095039643588122443794),(299,11289920815357093109778),(309,837769598330101906),(310,1089973376620331187),(311,1089971177462849682),(312,1089973376486105234),(313,1089973376620322962),(343,1139544861915447469),(359,623997044361322215168565248160),(361,614054529363309102598229131288),(369,100616656593031),(374,12618090917005437370455),(381,120410617782426),(386,7505387856700126030729720984199195),(390,112163609231488),(435,1666447868389384242),(436,75264635255000071962632344),(447,4722789838828884639761),(471,4237642504136466479389822913818292476390613026),(492,16980312272),(500,1630361895557636173),(505,9335174031210683580598),(509,112712559624340),(511,10551929440923711389721),(536,12470404365078758055954),(537,12470512451469814947858),(538,12470512453668838203410),(567,1103480874954039442),(568,202318528970829),(592,1121521666105204940),(597,1121514518809747640),(598,1026940026482163865),(602,1121521666105114777),(616,174),(633,1139531116543705242),(635,1139536064883155144),(660,194620672491619),(661,194621209395299),(662,16242262243),(664,15705358563),(665,1135041812513890484),(666,1859759),(682,106113609998385),(683,8966167083895043580058),(690,13208413748962376736809),(692,309521583849251543470790049826),(693,2434149150677748454006948261855266),(697,136355080093896),(698,128108541313192),(699,15638143161),(706,1121530462130938039),(707,16711884895),(708,12322888963682485272590),(711,563008783602024465),(720,2515288693821595256373964144181282),(722,1657395038596374545),(724,138554371817676),(725,130307833036972),(737,1612355193965133894),(741,309521584144417456451582492706),(767,13724918087124272185396),(768,13724936101522781667380),(769,13724936103172250435636),(777,9335169527060293624013),(778,76473708765685620539818161),(779,1117027414004367540),(780,9298262511619103187123),(781,1135043461982617780),(783,7708226811946787259663774789345328),(790,4722884453457749278807),(792,62871559107400788855627918),(794,1139547611231748280),(804,846779546028163211),(805,4929155430059472405827459687825440),(806,35560540662166825241552500128594788383),(807,120410282213530),(809,835614),(815,28992077918),(822,14351864145614343323654),(823,13651153631026661179442),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,37782879826512643830841361),(832,3514655),(833,3547451),(834,316950433269082905973854011442),(835,3481873),(838,3547417),(841,3318043),(842,3383583),(846,940909693458729988909940834361),(847,9298276039463032791218),(848,14499591230488700059682),(849,76473745623141674552754376),(850,14794739135668052885538),(851,3187043),(852,10884029392041627942946),(853,1139547611231617208),(854,247605539200120032794440384522),(856,1121530462131069129),(858,3514715),(859,76473708765686172980248776),(861,19949416044135956002979846),(862,11806479192865622130736),(864,11326598117525976858630),(865,3383607),(867,11843386224801097678908),(869,3547447),(871,2028399433919380983149711151349784),(872,3383611),(873,3416379),(874,1139528366153859158),(876,2951794321361710825489),(877,11695686131284848214050),(878,80273610948638),(884,3547457),(885,14647165200672710262850),(886,2028448957264014187361744988487686),(887,3285347),(888,4237577170420660731495846063642204999273381922),(889,15052993570294320398402),(890,14020088512500852293692),(891,15089887047994768236578),(892,3023183),(893,2810191),(894,837771247731761298),(895,3514703),(898,11548112178695171801122),(900,12765561280205473407007),(902,10551929453568162258958),(903,1121529912375042229),(904,4722789871818260496410),(905,118210788794518),(908,297140974714950986839901093940),(909,1058466323049701515),(910,1035908187906162790),(911,1089951383434608754),(912,1116972981198831736),(915,576519582283071502),(916,35063091988392191935791142),(917,7505387898412236316570225952514146),(918,1117027414004408500),(919,9187523484988258820246),(920,3383659),(921,3416427),(923,3481963),(925,103366643761179),(926,1053941280395296874),(928,11806479223652350386217),(929,40213609532502880639326238591148326944),(930,136355885244595),(931,1094498968963268755),(932,102816753819802),(933,9150639008432972570679),(934,3449203),(938,28455182430),(940,136355885326525),(942,3449209),(943,1288047087694594065),(945,130307833077937),(946,10551929453568162258970),(948,24764194910),(949,1040449725516660871),(950,9298280542512233480297),(951,96718788228417419192041497),(952,8634067138824306376842),(953,1053944579265749130),(954,4722762847470307696671),(955,4722911475605470642232),(956,122408203798455938494070850),(960,38688983926947801253593119),(961,9150404751430072582169),(977,684627416971264024),(993,12322906983029065572432),(994,103367622207080622914215958),(1007,106115490054289),(1008,2596381181641910286021285139103761),(1010,819735405792378934),(1012,837768498281513018),(1014,864771402066083904),(1016,963869287847886934),(1018,981864992377716826),(1020,7822338331537795268742),(1022,15385161086953331589180),(1024,7895994656711577985110),(1026,1121502422705299616),(1028,837771247530205330),(1030,1135006073687965820),(1032,4237315833064303522959802078134545244209348674),(1033,1058448728716075162),(1037,1121529913046376658),(1038,123615100291544634567647238),(1039,11806479223652350337056),(1040,122407096840658888262115334),(1043,125358822785224),(1118,1094495120471548102),(1119,86441553801713007995387935),(1120,196819561537571),(1121,125359158403281),(1122,1116971880478679089),(1123,930969599633468175431185702961),(1124,3383655),(1125,2629919),(1126,4722789856972772868128),(1127,10551947470165694996502),(1128,2596381181641910286021285139103758),(1129,511805451490984385436834557390216818393122),(1130,15975456864322930016288),(1131,11806344084876599492625),(1132,247615514129584100224161562642),(1133,1693419988130259032),(1134,8486484160886587252763),(1135,27717009502),(1136,316949224343209219008065904662),(1137,4722789854223926706202),(1138,2028448957264014187371642338213922),(1139,3481959),(1140,38689869460746878073749542),(1141,69519986937908557633470598),(1142,11806208974138932191257),(1143,544999333499224152),(1144,100617260548153),(1145,1026940026280878283),(1146,8929061901822569136274),(1147,3547423),(1148,28723642462),(1149,38689094625413994817773585),(1150,101167352135703),(1151,8412683683694915035271),(1152,10551947470165694996494),(1153,1094477525801844870),(1154,37783396497499936804028481),(1155,12618090910408166268998),(1156,118211527385238),(1157,9003105606939157643476),(1158,1139544861848338603),(1159,995401079087382592),(1160,1067478470576709785),(1161,30226576990133590396829762),(1162,1121523864993988761),(1163,2596381181642057859973874815516686),(1164,103912170848314),(1165,7121285487298574753916),(1166,139100771729562),(1167,963850593868234838),(1168,103912170848286),(1169,3481935),(1170,851282596369686674),(1171,1292566082363932698),(1172,76171477310752275358351477),(1173,11437373169657520209951),(1174,28186771550),(1175,139103523545288),(1176,1666466560019808338),(1177,14631485535),(1178,1753183),(1179,2596309379608474490982147517784086),(1180,16980418780),(1181,9335038908926667669664),(1182,3449175),(1183,2810143),(1184,232759326963731751916523438102),(1185,3383639),(1186,14295892128),(1187,291311949104438445937776634143054097539098),(1188,869298093920985248),(1189,1139516820342284448),(1190,9150548936445525671993),(1191,3416445),(1192,7896075762191498395706),(1193,1769685),(1194,26599578080260235488075790),(1195,1135013221050491004),(1196,14315123807345938333762),(1197,133606032556210),(1198,16980418748),(1199,16309330098),(1200,1139516821147631770),(1201,824241204979908742),(1202,1139547611231699122),(1203,3383631),(1204,3416411),(1205,102816485294234),(1206,138547123134494),(1207,136352327803005),(1208,1139547611231748312),(1209,16644571265),(1210,2744607),(1211,247615514018863101733507317766),(1212,1425503),(1213,309517956149306867213540851746),(1214,8929260079443331440723),(1215,8929206021953145167936),(1216,1612355193964904486),(1217,16643981407),(1218,1094477525197996179),(1219,1053905541636317214),(1220,1089999759597133854),(1221,16309330130),(1222,1035923583082487942),(1223,139104597278893),(1224,4722789838828884639758),(1225,58337570707452373950128295),(1226,16711983288),(1227,3481969),(1228,37783396492995787353686090),(1229,1116994424628682904),(1230,1053962723422060682),(1231,2028466291749516060052333485178886),(1232,2028404384168011861222355525255174),(1233,1135043453391888414),(1234,3416435),(1235,36574286205938221724663890),(1236,828762947891413043),(1237,86441553675596823252877329),(1238,1116976274834137143),(1239,96718788480624496352821280),(1240,13872528070709252653112),(1241,73148646153823890047664332),(1242,53174251825758666165099982740552876064),(1243,864757652734271518),(1244,9335079442422691348680),(1245,1026919683100868776),(1246,235228254722648004269512531990),(1247,235),(1248,139102986403957),(1249,232759023588511171590498803726),(1250,11585073225236054728730),(1251,58336906516558436010918024),(1252,139102986403949),(1253,4612109392530448465962),(1254,134156727500975),(1255,1612416766616289350),(1256,1139544860908855483),(1257,120960977158219),(1258,13872496535615719538744),(1259,1711436585058926652),(1260,9150449786876590481433),(1261,1035946125889290374),(1262,12885680192),(1263,1094495120404332698),(1264,1657393389530382384),(1265,3449191),(1266,1026942225773961416),(1267,129207314825421),(1268,12802463742563576889358),(1269,1103507267595632840),(1270,125358889951436),(1271,68916889258322026401718422),(1272,136904500256972),(1273,316950433453550335714759475250),(1274,623997044361362754163825082568),(1275,125359158419656),(1276,113643749955257344492765209),(1277,15772155968),(1278,8634112159971199967296),(1279,136903694680169),(1280,136903694032953),(1281,7084382990303103352984),(1282,9187577553475574890696),(1283,1121515066820534441),(1284,1914089222441615402),(1285,111228296676508636917104720),(1286,106115020226720),(1287,1855553422469234736),(1288,124526480584161724694462544),(1289,972895731307511958),(1290,74960522106096258303393944),(1291,9298280542513307254996),(1292,1094477526070509718),(1293,14497194144),(1294,1117010369090683032),(1295,123617277192009961460531234),(1296,1094477526070542490),(1297,869297544030929050),(1298,14765596832),(1299,139104060407869),(1300,9335169527061367455961),(1301,990912329109119178),(1302,14757656497436332810258),(1303,1094495120471548054),(1304,133605831188693),(1305,1094498968963555482),(1306,139104597270716),(1307,1121530462063894697),(1308,136905573990569),(1309,118211594494102),(1310,1094498968359362743),(1311,2842911),(1312,1026941675011047577),(1313,120960037953681),(1314,4722911482202540408888),(1315,4612231017210527285304),(1316,106115422896282),(1317,13355924648406880313355),(1318,576519582350270546),(1319,12765628835850292445210),(1320,136903627784342),(1321,1053963273782313164),(1322,1657393389597687888),(1323,23287824478),(1324,106115422879904),(1325,1630371791766306890),(1326,106115490054297),(1327,1089990971021205705),(1328,8929264583050610270409),(1329,139102918713405),(1330,28455207006),(1331,563008784273490000),(1332,16980189344),(1333,125358889861273),(1334,134702725243050),(1335,139104932782288),(1336,1099011914909311159),(1337,130306826453197),(1338,819754099772031030),(1339,139101174431904),(1340,12618090908207934595091),(1341,27918336094),(1342,106115422945433),(1343,25569525854),(1344,4722929496601989464156),(1345,13724936103172250427444),(1346,14765719633),(1347,106115489857593),(1348,3514711),(1349,1094477526137757862),(1350,4722929491653247500336),(1351,1139544861848600785),(1352,16617195862012337758510131421869432850),(1353,1040450275608289415),(1354,118761215697041),(1355,8412701700842472407194),(1356,1094478076094898330),(1357,4722789852024635015190),(1358,118761685926023),(1359,14765654049),(1360,9335151508263737663692),(1361,1035946675981140168),(1362,1121523865061089449),(1363,9187577553475574882504),(1364,136903963369680),(1365,73148055835491134084399250),(1366,15906570445),(1367,139102919286954),(1368,950360688727310483),(1369,10738180177),(1370,1139547611231781084),(1371,1139544861982884040),(1372,1139540462862082203),(1373,109416789780675346681192522),(1374,990912328639324365),(1375,14497218593),(1376,9335169527061367455956),(1377,1121530463070388391),(1378,623997044361362754161677336743),(1379,9298276039463033012434),(1380,968376736504135827),(1381,1121529912576630989),(1382,1612380482799722594),(1383,1121502421899804825),(1384,133605831155925),(1385,122105197422654854925746210),(1386,133605831123122),(1387,4722789856972772933664),(1388,333283966692048913),(1389,14698610896),(1390,2028456387322249135360833805762570),(1391,1139544861848600780),(1392,106114684657824),(1393,119861331779735),(1394,11585118260682304167978),(1395,76171514204269013838307544),(1396,8929215044004330766538),(1397,1679505),(1398,38690090763108074094198816),(1399,10589007594799740878880),(1400,4722789838828884672534),(1401,12507189738243388162054),(1402,14497218705),(1403,4929066279031579845472555744329754),(1404,14765654169),(1405,36573216146123571549315086),(1406,145657470096019569166547312004427082432546),(1407,120960977616923),(1408,100615380738099),(1409,1139540462862344379),(1410,139104597278907),(1411,1666466560019677234),(1412,118761551716496),(1413,1121529912375124149),(1414,282280555164959807612756787240),(1415,118761685827607),(1416,1657454963591020624),(1417,101167351095319),(1418,34760602292582301121052759),(1419,4722888963654916227154),(1420,8486488680986473832648),(1421,76473708765685620539818156),(1422,96718788498638895130804256),(1423,4722789838828884672529),(1424,120960976511003),(1425,11806479192865622065184),(1426,4612109392530448449568),(1427,38689463510759173253365792),(1428,824250001340702771),(1429,120960977551507),(1430,103366643630131),(1431,1139540463399272636),(1432,103366642786331),(1433,118211594076231),(1434,118211594018951),(1435,13873608934620693921833),(1436,8929206035155875692742),(1437,1139547610493149365),(1438,1000293334364091801536485982242),(1439,12618090910408166268950),(1440,7627107077052457967525339046019156),(1441,1139544311555875029),(1442,972895730301067417),(1443,1139544311555645621),(1444,1504253958830006342),(1445,869297544769167533),(1446,130307833028746),(1447,106115489980561),(1448,1040449725516931207),(1449,118207567044679),(1450,1094503916765896843),(1451,1135043461982617789),(1452,136903627743435),(1453,1089975025887764626),(1454,8929066404872709161106),(1455,972895730502123655),(1456,8412683688093364576391),(1457,9335115471767922434203),(1458,103366643761291),(1459,15200693613226860347424),(1460,1139539913106481325),(1461,1090000317138518221),(1462,1139547609687875765),(1463,1099011912359174291),(1464,8929070911221921120426),(1465,76171514204266814009647305),(1466,134706416558269),(1467,5719067175281458667542),(1468,8965964399367460831366),(1469,1121523315305275561),(1470,9187568545176204550346),(1471,1103514961828012178),(1472,1139547609419415733),(1473,1139547609687883957),(1474,1139547610224918688),(1475,232749654376493142173167067150),(1476,1094478076094881962),(1477,4722789854223926640666),(1478,12953493657),(1479,14765719745),(1480,1094478076094660755),(1481,41210530529341869849241468594562465936),(1482,869298644146520118),(1483,601707171482019217629267410998),(1484,1121529913046163637),(1485,972895727079514247),(1486,103366643761299),(1487,869296444452053046),(1488,1139531665762648237),(1489,13651113095330338922551),(1490,8966144560948835467414),(1491,98416425255046),(1492,8966135548799832473746),(1493,114852675792886373519163437),(1494,8486488680432355401862),(1495,1094498968963571890),(1496,1094498968963571893),(1497,73450582456316567458594962),(1498,8929066404873044705419),(1499,1040432681274695830),(1500,8523422700980582056135),(1501,13651113095330943262802),(1502,15369437304),(1503,1878064824006098994),(1504,11437499272096421175334),(1505,128107534688406),(1506,1139547611231699154),(1507,1089992620221554834),(1508,14020102025498824892476),(1509,13651113095330943262770),(1510,8929251051358054056050),(1511,8412584591307564245127),(1512,68915892971992665942253714),(1513,98967590600734),(1514,842269349062525062),(1515,6936818041062713081990),(1516,864790096045736000),(1517,824256600088977543),(1518,1035945574924869696),(1519,102816753819818),(1520,76473487157030168680571050),(1521,995415378779332754),(1522,76473560948512811589664939),(1523,1139544861848338604),(1524,130307833036971),(1525,1089998668676251814),(1526,819751347838361654),(1527,833262149740863630),(1528,75264598406562216347639958),(1529,2535600817310809674953263623241762),(1530,12322906978081263190086),(1531,827014675118119710667733123086),(1532,846779546028163215),(1533,968374537145409671),(1534,9187505475537685807239),(1535,6899847980176555196550),(1536,9335174031207529062573),(1537,8486321992267675230262),(1538,1035927975692394550),(1539,869297544769216672),(1540,247615514129579596624601300998),(1541,842274847292006575),(1542,1121502421899878560),(1543,74960522101592658407694488),(1544,128651249950750),(1545,14765260889),(1546,7969961829223346929810),(1547,788223404620783751),(1548,125358554357905),(1549,120960977551499),(1550,13577380165530235494448),(1551,3247018815225808371782),(1552,1139516821147680944),(1553,1139547610761617589),(1554,9335174003719671251113),(1555,119853948690462),(1556,12765628835850359627802),(1557,120960977617083),(1558,599232500292505206097327055048),(1559,139104597278901),(1560,9150404799260976144438),(1561,74959009283906837427200087),(1562,68915892990009263474991264),(1563,869295345141883040),(1564,134704335896755),(1565,128108541386920),(1566,14295900304),(1567,1135035757280059467),(1568,1049465171511795922),(1569,8929061902373466046630),(1570,9335151508263267696812),(1571,941344690761965702),(1572,106115557031966),(1573,65289927187896921448718471),(1574,1067447679351627914),(1575,1121502422503882782),(1576,9298276039463032750258),(1577,6936818041062713122950),(1578,7121262966551994310710),(1579,125359023718554),(1580,1026938926500774048),(1581,1026942225773961431),(1582,73146875099735434166681735),(1583,12214648886),(1584,15772074038),(1585,13208386729564038815782),(1586,224308023345251),(1587,1135033558256771143),(1588,8486475169636828758150),(1589,136903225057464),(1590,106113677271070),(1591,1135043460975263849),(1592,1765440743427858438),(1593,1117025763930816617),(1594,1117021365884239977),(1595,69521647212432485109850214),(1596,69520060747404500412448832),(1597,1116991675178483832),(1598,7121276479000144109688),(1599,1630361895557619754),(1600,846779546229465235),(1601,968375087236792473),(1602,76171477315281164759933111),(1603,13651113095330339184727),(1604,139104060399804),(1605,125359158403287),(1606,1135043461781430389),(1607,465521978879489530049099808910),(1608,124806650757288),(1609,8412557571359201657000),(1610,68915413320611904489603206),(1611,1135041812513841332),(1612,133050571571281),(1613,247606446115881701447854997514),(1614,9150404784419448447030),(1615,1121502422705234089),(1616,15705333935),(1617,9150548930945954291766),(1618,13872528070710125191224),(1619,1099011914909573335),(1620,1094495120471548039),(1621,120960977551547),(1622,8412557571358597644442),(1623,1094478076094898346),(1624,1094477526137757831),(1625,1094498966681591986),(1626,8154424767462272884882),(1627,626472622319213121990771024044),(1628,1139544858761224364),(1629,842270998262898835),(1630,968374535332282392),(1631,108207790133549826729885726),(1632,1878064824006230066),(1633,247604330274300416515931127814),(1634,698140964632444958),(1635,120410617364555),(1636,968375087236792467),(1637,7121285486749288890539),(1638,4612231017210527318076),(1639,9298280542513306992820),(1640,106115221553305),(1641,106114684625049),(1642,11437499272096421175318),(1643,1139513522210095258),(1644,576512434316558350),(1645,10201325592),(1646,810742502202212376),(1647,8412526040113959207050),(1648,8486484121854260568154),(1649,1139516821147631786),(1650,963853886832238615),(1651,963870386016215063),(1652,8486529193589024817254),(1653,1035926881885814886),(1654,1139516820946329760),(1655,11437373169657520111647),(1656,1094495120404390089),(1657,6124994650490130194503),(1658,96718788228420168440864793),(1659,14905496164052754554914),(1660,968367938397724810),(1661,16711983320),(1662,827014676889007141744320053262),(1663,1441187618913452080),(1664,1035911484024561697),(1665,869298093920878737),(1666,963876435008823382),(1667,2434178864865468816027776591470626),(1668,6863017558368784269427),(1669,1324114368224616471),(1670,64684283668457790280884310),(1671,7627097173532180577965786828046384),(1672,1914089222441812010),(1673,963137300016918435382201303046),(1674,136905573728409),(1675,117659489091670),(1676,563008783870836778),(1677,125358822391953),(1678,125355064238225),(1679,963817603619627039),(1680,4462660009175483986076672908247072),(1681,2596381181642057909526666466967583),(1682,1121513967912878166),(1683,8966135553199758000274),(1684,1396207697397170198),(1685,1396207703839662130),(1686,963876435814318166),(1687,64684652625860011387723862),(1688,64684652639370260715405398),(1689,1139541013289525453),(1690,963876434874671190),(1691,12953551032),(1692,1026939476524662929),(1693,792729753094307879),(1694,792729753093464079),(1695,767576023550124882096065527823),(1696,12953551024),(1697,963137299869344482792256454666)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc421894d1a45 0x34ca691c24510ae 0x18d425a85e30ade 0x9ac17a8a390162) (w 0x2ad432a834f0daa 0x24d43a18d230c0a 0x34843e6888510f6 0xbd642b866b029e)) (q (w 0x51c32d81691899 0x28c0cc82870286 0x9cc1368009015a 0xd3e10b8c4c84e7) (w 0x28c0a1814702d2 0x30e45d48009015a 0x9cc32a86570bba 0x221469082f50642))) (q (q (w 0x192c4404273829e 0x20bc4218245049e 0x339c4de864c85eb 0x1f3433587af105e) (w 0xd9e2f78366896b 0x50c0a38171069d 0x2ea400480ad0146 0x195432b85dd1872)) (q (w 0x12d419088850c96 0x53c17a827310ae 0x2bfc4a3434f9086 0x17bc2eb8423126a) (w 0x269446788770caa 0x335436486c50d02 0x12d4190834f1102 0x9cc3d78ce7057a)))) (q (q (q (w 0x53c442882f1086 0x140c17a87cd10ae 0x148a139c14f110a 0x347c13942f59832) (w 0x522139c8570f9a 0x12cc60c434f88d2 0x195225ac51d0a3e 0x24cc46f45dd8c0a)) (q (w 0x34d40b98b928c6b 0x8ec3f88347047e 0xba452e464b846e 0x2214281864a8c9b) (w 0x2c42325c273029e 0xd3444246c5882a 0x329236ac273029e 0x1b546a047438cce))) (q (q (w 0x2e0a325c2730c96 0x8ec11b87f1068e 0x53c442864b1a4a 0x140c442427384e6) (w 0x344a0a7c273029e 0x192e33a8273821e 0x27c236ac0cd1a85 0xbac1b7494789da)) (q (w 0x297615a829a937b 0x27c42904aff817a 0x148428089f09623 0x1a9c2944b838a3e) (w 0x53e0a788169727 0x2a0e2ea8a830bb1 0x18021f9c52f07e5 0x28c43514c3988ba))))) (q (q (q (q (w 0x9aa626c383070e 0x339c3e64d138162 0x14744888a289a43 0x1772488c4ef0a3e) (w 0x3452691c3210a06 0xb943f84d2585e6 0xa1c5624d3385b6 0x2c4c1844ac39586)) (q (w 0x1b7c34a86d1119e 0x1762368c11706c6 0x34346214ac58a4e 0x15d41e186369a1b) (w 0x18026a1cb3b0c22 0x1806312862908b6 0xb9c2b684bd0c71 0x29ec3998582897b))) (q (q (w 0x16bc40b4d458a4e 0xa1414482aa9a8f 0x2c3613a8b0c9a93 0x30723a3c2670e8d) (w 0x231e334855f118e 0x181443d8c4d1215 0x352e0d58c42989b 0x34360a78d331a19)) (q (w 0x205a699c46314a5 0x5dc5594d4d8b62 0x21fc3d789d714ce 0x1e341b085af059a) (w 0x8d436f8767102e 0x21f42af8b2511be 0x210c19386651a9a 0x221449a888310ae)))) (q (q (q (w 0x353e4a98c189567 0x35465758b8313e2 0x2c9411a878d02e2 0x27c428e4d5390f6) (w 0x210c6a988849aab 0xac2421cab310ae 0x251c2904ab3817a 0x13ac28e49478a3e)) (q (w 0x251c20e8c1913e2 0x354e20e89f0928f 0x195a421c9351085 0x35662c98d578a06) (w 0x233439f85c10642 0x16c443e86350abe 0x215c40b88830cd2 0x35642be4d5b9086))) (q (q (w 0x29ec46687330642 0x19ac44083d11002 0x14d42d78c4d10fe 0x107c4974d5990ee) (w 0x356c6ac88169abb 0x34726acc84310ae 0xb343d78d1d82ee 0x8d43c6887b06c2)) (q (w 0x356e42b86691ab2 0xd5c31285031381 0x1b7c3ad8d5b0642 0x16c443e86350abe) (w 0x220c3348d591086 0x153a31ac81710ae 0x16ec2db840f1a7a 0x1ccc4f181e30afa)))))) (q (q (q (q (q (w 0x29ec4968d450dfe 0x22041e8880111f2 0x313443e887f0cd6 0x21dc29a85b10b5e) (w 0x356431a8817044e 0x30722ddc84310ae 0x233439f83211392 0x19a42d8887d11be)) (q (w 0x16ec27788171106 0x12d231ac8571086 0x298c31244b582ee 0x12d43d782cd06c2) (w 0x237c3c686df0eb6 0x16c443e82350abe 0x220c33484ef10f6 0x16ec42b8635102e))) (q (q (w 0x19ac46646359086 0x26cc2d38d0c9383 0x28d432b860f0c22 0x16bc4e083211a46) (w 0x16ec31a84ef10ae 0x251a421c8171086 0x210c11a878d02e2 0x215c43d85bb0c6a)) (q (w 0x347c3e645bb926a 0x16ee42b85bb0c6b 0xb7469682410fe1 0x210e0a785bb05ae) (w 0xdbc1b982431a59 0x95a421c5bb1086 0x1cc38642578d82 0x251e0f78b648d83)))) (q (q (q (w 0x1a3e339868f0239 0x95e0c0809d04ad 0xcc24e0c22f06c9 0xadc33a43318db6) (w 0x1d403b868e8db7 0x29ec2f787fc94c7 0xf1e1e3803c8ffb 0x1e9a5b2cb750c6d)) (q (w 0x1eaa3c1c9ad0f06 0x1e7a4d6c9ad13b2 0x27662398ce70196 0x242a5bac00b19bd) (w 0x227c5e64c4d8c0a 0x1e6c15f8784979b 0x17c2c68b4c99bf 0x16360c282aa80bf))) (q (q (w 0xde44358a4d10e1 0x343615a8638969b 0x238a68fc11715e1 0xf443cb4d23848a) (w 0x1f1c15f8ad69a5b 0x35c4184ad78fb6 0x4443764d3d90ee 0x1c006800e9a8b)) (q (w 0xc002812c801f 0x356608b8828825b 0x18da033c0670281 0x6242c64d5b8c1e) (w 0x36e34480da8b1b 0xb6616c825d1905 0x18da344c3b10e31 0x93c47146198c32))))) (q (q (q (q (w 0x154e1cb85528e33 0x18e26afc2610635 0xcec5e949cf939e 0xafc63d4d61867e) (w 0x10a42ec4a7594ea 0x21ac4724d63849e 0x5026b2c8870fe6 0x1bf2109c3530426)) (q (w 0x1bf62f185e50162 0x137216ac70505a9 0x1bb226ec3cb09c2 0xf5c2674705884e) (w 0x8145ba43d7822a 0x26ec0068d26840b 0x22a465288b29acf 0x212c65288509ad3))) (q (q (w 0x6641a38be69ad7 0x214c48087dc9adb 0x90619a82409adf 0x3400580070fe9) (w 0x224408b88508feb 0x1fd644487f49ae3 0x3a6b9cb7519c5 0x3524621400f8f26)) (q (w 0x51423680ba9aeb 0x2ef44dd413f827e 0x35de1a28bcc88db 0x25923efc34d0fbd) (w 0xbc4ed4d799376 0x2b1a6bdc2b10922 0x5bc4214d7d95a2 0x85c1f085909087)))) (q (q (q (w 0x224a10bc20900d2 0xdac10743e19ade 0x45c449420f8692 0x18c0a3459190a6) (w 0x2c0038c9480c7 0x46608c8be6992b 0x1dda157c34b055d 0x169c699434b8abe)) (q (w 0x169e32a86570c2e 0x26420b7c16f0285 0x165460e4d3380da 0x17c45e44d6f8f2e) (w 0x2f2645788ab1152 0x2a02395c5270e55 0xd2c3904d7f8b2a 0x150c2ab471d8e3a))) (q (q (w 0x33de0be8cf68aaf 0x16ea4ecc29313b1 0x225c63b48439086 0x1436286858898ef) (w 0x16922c4c50917e9 0x142c1eb45a58cd6 0x142e16d872e87af 0x75a397c0a91901)) (q (w 0x199c60e41d785de 0x13ee27d8aa097eb 0x18c2550c38516e5 0x14ec2b54631876a) (w 0x2c2622f8b088ad7 0x326a356c17f0d59 0x60c5f94b7382fe 0x143e28789c297e7))))))) (q (q (q (q (q (q (w 0x932283c50719f9 0x142466c424d8302 0x2b0e4ca8ac29387 0x1bc258fc511163d) (w 0x14bc2f146f18cd6 0x30762848c288a5f 0x2a8227dc60b09f5 0x14fc5f94aa1877a)) (q (w 0x264e16b899297e7 0x2a32576c66915d9 0x142447d4a8d8cc6 0x11841c3877091f7) (w 0x2aaa3b8c99d089a 0x35ca555cb350052 0xe3c1e44b359376 0x30a616b8cec8793))) (q (q (w 0x242a640c3970fa9 0x248c2864c9b89de 0x14844a284be99b3 0x33b650e8421128b) (w 0x31ba38ecc330e39 0x1472619c777148e 0x1ec21a7c4fd069e 0x33f63e7878f02c2)) (q (w 0x35ce19a833318f5 0x360628f88f315d1 0x14826c1c34518f5 0xe5c4454d8594d6) (w 0x36262408b3f1b0f 0x2fd26c5c4151519 0x106c2864d8d8b2a 0x21fc24e87b89b1f)))) (q (q (q (w 0x2c006871c9b23 0x147a006c7f1000e 0x326c49c471d89de 0x30264dc5470716) (w 0x98c0c44d938b62 0x365e10d83189b2b 0x28b24d3c527134d 0x363463b4a2d8002)) (q (w 0x1ddc6198c729b33 0x21f424e87b69867 0x36762d780c09b37 0x2a2a10ec19d0439) (w 0x324c9cc511326 0x225c63c800d95c2 0x31e66cc873c9517 0x89c11d8237068a))) (q (q (w 0x2a2a6ccc37306de 0xb7416b82b506aa 0x148420a8a669517 0x157c1a584931b22) (w 0x3046cc82b51516 0x360a545c8df0e7e 0xdcc1b7823b046e 0xb7463e800c9b07)) (q (w 0x228c6c182b505ae 0xdbc1a28956801b 0x12743bb82b506e6 0x2a2c44287bf18de) (w 0x5cc06085af001a 0x25261a48948801b 0xb7c1b9821d06dd 0x1d544cb8d98843b))))) (q (q (q (q (w 0x8dc10e895718f6 0x3416f83730476 0x3042d781730b62 0x87656682aa801b) (w 0x32344538d7f1135 0x13f42788a5f071a 0x286c290851d09c2 0x17c429386849517)) (q (w 0x8ec1138c78959b 0x323665f87d498f3 0xdbc086815f15e1 0x8646468333062e) (w 0xab415580bd0342 0x237c39f8c7904b2 0x8665a5892d13c6 0xdb265fc0790449))) (q (q (w 0x86610c8d91866e 0x7bc0af8d330449 0x2f4073818906e6 0xac4131825917a2) (w 0x149c2a781a10556 0x22d44578c6f0fba 0x24b44f188b9114e 0x58405e8b769a67)) (q (w 0x35cc3cd82ad062e 0x228c11d823f1926 0x16542bf81e31b22 0x1ef445987db0a4e) (w 0x34cc10c88b7115a 0x1ccc060800d1696 0x8dc63c421994f6 0x18942af8cea96ef)))) (q (q (q (w 0x2e6c03e4c799252 0x288c18c80550546 0x323c0bd81ed066a 0x1cfc0068b7706e2) (w 0x7b419a8c330926 0xad416b82dd18f2 0x30446f875b0432 0x2c3e1c78b0e80fb)) (q (w 0x1b4293854d02b6 0x22bc63787dd02be 0xdc464788b9116a 0xcd40f6807d046e) (w 0x34619849318f2 0x1d6c32f88f70182 0xad449689e311be 0x1f610c82dd05ae))) (q (q (w 0x56c04b80c30ce5 0x7a403686b902b2 0x15fc647815f009a 0x7dc0f6837114b6) (w 0x31ec6b985270b2a 0x1ef44598c7d0fb6 0x201c43a88bb115a 0xb5c16e807d116e)) (q (w 0x29ec47b87330432 0x1f606082fd0cbe 0x1f464282651325 0x1f606085af0a62) (w 0x225c2af85270e51 0x1cf45e689291926 0x3045a581ab18f6 0xac40d08259048a)))))) (q (q (q (q (q (w 0xb7c641826501c6 0x1c4a0f4c00d00fa 0x7344c68219805e 0x334416f80e30562) (w 0x1f416f81e90b5e 0x1da45bb407d801a 0x149c45a41cd92ae 0x6740b98c3483d3)) (q (w 0x1e6a16fc0c1039a 0xb7c45d88b30b1e 0xb7e0608227047e 0xa9c0588b330aa1) (w 0xa1462182710342 0x1ae61a4873c8ce7 0x1ae2394c40714cd 0x15444c88729068a))) (q (q (w 0x2f40d081ab191a 0x157c33982ad0556 0x1d9c5e4892d13c6 0x8722a8c32111be) (w 0x149c49689e30ce6 0x22e445a88af18de 0x158c2b088e4843b 0x7946ba81a10a9e)) (q (w 0x15fc2fc85f707d2 0x239c39b86430c8e 0x1d542ca85270ece 0x22b442888b311be) (w 0x22dc40388751142 0x57c190821d0aa2 0x1f4060837306da 0x30210ec2df001a)))) (q (q (q (w 0x87416fc2d7039a 0x154463e88248aa3 0x5cc5454551843a 0x19ce02686ac8ac7) (w 0x105435cc1730a41 0x124c2b1800c8e53 0x158e10e82b51866 0x31ec3b4c3491a81)) (q (w 0xb5c16e85510ac6 0xd1469b421d843a 0x158e0b983728aa3 0x20962ca8bf5044e) (w 0x1efc05e89ab0fb9 0xb643ce82ad1126 0x73411f825d1762 0x23dc2b188530a62))) (q (q (w 0x26ac3eb48e58cbe 0xab444687b9017a 0x9745d882d91ade 0x14c411381cd047e) (w 0x23944128563109a 0x237c47b873f0182 0x87403e800d0cbe 0x2f44d587d4839b)) (q (w 0x1e54156888b0f6e 0x8fc12e8bb105b2 0x158c47b80c118ee 0x340e6884b0cbe) (w 0x73610e807d0a62 0x124c39442d985be 0x73415a834b14ce 0x1da439e42df8abe))))) (q (q (q (q (w 0x73416e82d705be 0x1cc3ce42df85b2 0x5ec1f087298fba 0x17bc6538ae102be) (w 0x237c47b875b0c4a 0x157c16f880d0cbe 0x87403e8531001a 0x73416e82d7056a)) (q (w 0xd24674400d85b2 0x3444b817306e2 0xb640e682dd05ae 0xdc411b80c0801b) (w 0x5cc6c180c080fb 0xd240b9807c839b 0x73416b82dd18f6 0x352a006cd9d001a))) (q (q (w 0x25ec1d7407d832a 0x366c9800c839b 0x284a10ec44109ad 0xb6620e8c1913da) (w 0x29da16ec23b06e5 0xdb216fc34b056a 0x140c28e43af869a 0x31ec16f849307c3)) (q (w 0x30a44a58c3719d6 0x3600680c102e6 0x147c1b887630cad 0x3216fc503069a) (w 0x98c664400d9b26 0x20960f68b748ed3 0x239613288eb1431 0x23ae0c58c850b19)))) (q (q (q (w 0x255e15980b111e9 0xc7418d8263030d 0x7c4131831e931b 0x26ae27c84d89327) (w 0x2162509c9090749 0x31a2527c861149e 0x29de227838308be 0x2a2e0c081830bb1)) (q (w 0x1f2a562c4291589 0x276a599c8411a3e 0xb2c4e04a7794ee 0x27e616689f89383) (w 0x26d25a5c1e70615 0x26324dac8df0dbe 0x1cac43046498c92 0x2ac60588ab08e57))) (q (q (w 0x1cae42f872b10c5 0xede1db83bb020d 0xeee05680af0bd9 0x31fa5bbcc1d0fad) (w 0x10b43824b9b8a4e 0x2f260728ba48e0b 0x1b5c1b08b010611 0x129c54946d78dce)) (q (w 0x2ab459746e7926a 0x23d2580c38d13ea 0xc441594c35800a 0xe7c67d8b01186a) (w 0x32a42478437005e 0x24d407384a70916 0x24ce4998c358dce 0x28642278463154d)))))))) (q (q (q (q (q (q (q (w 0x33ec017839f025a 0x39c253848b091e 0x143738c351266 0xe345ac864e8dcf) (w 0x123c67d8437073e 0x24d407384a70916 0x14443e7464f8dce 0x193e32785098a12)) (q (w 0x32c216fc17305bd 0x4bc49d46e7990a 0x186c4ce8a730cae 0x127c25289ed13ca) (w 0x32a45d88ca71316 0x24d432780030882 0x24ce28887d28c37 0x2a74247843716c1))) (q (q (w 0x14443ea493b93da 0x1462e897893cb 0x14c430d893501ce 0x2b041fa8caa96b3) (w 0x13bc49c893b070e 0x186c49a80e70c9e 0x2f2a5b0cb590a62 0x14443ec87d71346)) (q (w 0xad44ea875b00ae 0x6c45fd82b1048a 0x260c073849312f2 0x2a5a5d8c9e50c9e) (w 0x57c28d83f1024e 0x277228dc4ed0702 0x894113836b164e 0x146426d8415062a)))) (q (q (q (w 0x146c4bc8a1b13de 0xacc15882b50abe 0x2ec4247802f0052 0x279449d838709da) (w 0x2d645b089831266 0x24d4073864f0cba 0xac21b5c5310c36 0x1104296855b0aee)) (q (w 0x6d45a88a930742 0x6d649a80e706d6 0x14240da85af12f1 0xdae0028aaa836b) (w 0x1b721d0c1ef063d 0x18e4563451b8a22 0x136451989ed09de 0x11044c5855705f6))) (q (q (w 0x276c151851b024a 0x11040da87470bda 0x186e28887dc8aef 0x15dc327c9bf0a61) (w 0x2a9a2bbc509126a 0x11142f647478c0e 0x6d428d426784ce 0x2a4e0728bac9277)) (q (w 0x142449a81b51276 0x27b45398a289277 0x2a5e2778939090a 0x16ac0cc82150b4d) (w 0x13bc52984371582 0x2a5c28c86130b4f 0xd44031461389de 0x2a9405d800b024a))))) (q (q (q (q (w 0x306a031c0091676 0xefc351835187ba 0x161c0648aa900c6 0x13bc49c80e30c26) (w 0x18e2bb89351276 0x24ec27783510b4d 0x123a309c9350aee 0x184c2c38aa91426)) (q (w 0x24d40da84ef00c6 0x161e2538cfa80c7 0x12144f683dd09ad 0x296c288898887bb) (w 0x16542df873f0e62 0x14443eb46138cba 0x2a5e28887d89427 0x135c02b84231775))) (q (q (w 0x184c2df83cb0e7e 0x165432e855f0be2 0x27d202bca971426 0x15c4c18aa11632) (w 0x27944998519082a 0x24d41ee86138c36 0x15dc03189331276 0x260c2f889a687bb)) (q (w 0x184c49dc493094e 0x6d41ee89db0846 0x2a5c031861b126a 0x13c44f28a130aee) (w 0x2ba2031c509137e 0x10820dac38707ea 0x16c44bc43dd9542 0x1f22031c0630aef)))) (q (q (q (w 0x14443be49798a22 0x294c1ef84d6934f 0x27b41fc8a28954b 0x14443e34aab894e) (w 0x107c553451180c6 0x1a144d389830bde 0x2774193867f159a 0x24d432e815f02e6)) (q (w 0x25e4288824f1266 0x27942938595082a 0x100c4cc46859426 0x1d6c46485c300ae) (w 0x336c161849313aa 0x149c28889350952 0x15f202bca971426 0x186c56085930812))) (q (q (w 0x232439885c300ae 0x284c29389d50eb6 0xb0c24f8493152e 0x260c28c84a919b6) (w 0x279428889351552 0x186a02bc9bf0aee 0x135c514842313e6 0x336c47983f90586)) (q (w 0x12a424f89ed1306 0x24d432e8493094e 0x100e2888a971266 0x1342204cabd14a5) (w 0xbf434287318b62 0x2b0455685a68d0b 0xc8408689c48b4f 0xe041f88b0109b6)))))) (q (q (q (q (q (w 0x2f415a8cd49193 0x23241c6890918d6 0x17643a786cb0d06 0x13442d889e50a4e) (w 0x1474342861b0b4e 0x144454b824f0806 0x102421b84231426 0x100e4998057126a)) (q (w 0x24d449d857713c9 0x15dc30946858846 0x284c54b863b0d0a 0x15de02b89350812) (w 0x31aa309c3f11955 0xe341ce83bf036e 0x24cc49a85b10c26 0xe041a18b00836f))) (q (q (w 0x24d449980571556 0x2c0c5f48ce2873b 0x1d3c37488d713ba 0x18cc15a85ef1776) (w 0xe741c683bf18d6 0x2db413781b713ca 0x2aac28e85a702be 0x100c4bc85770c36)) (q (w 0x14b45098a9700c6 0x30644d384430846 0x24cc49a8409086e 0x29c28d405780ae) (w 0x122c4f384d9154a 0x15a0dbc935153a 0x29c60a4057937e 0x18e03184d90916)))) (q (q (q (w 0x1daa02bc0570a11 0x2b414d851b017a 0x189c2f785e7048a 0x1ce439a86cb0eba) (w 0x336c16184930cba 0xf2c52d85110952 0x110426c84d700ba 0x37428d439d80ae)) (q (w 0xe7465480630916 0xe1c56385250a62 0x284c4c1861b14a6 0x110426c84d700ba) (w 0x147a031c93500ae 0x294c2048a731572 0x15c22084d900c6 0xe764ec8d2080c7))) (q (q (w 0x2aa2031c0631269 0x15c49a84410812 0x27b40db406380c6 0x15c220898b13ce) (w 0x13c4284893500c6 0x18e07c8c1480af 0x142207cc53509a1 0x10f4529405780ae)) (q (w 0xe7c24441b7870e 0x10265dc88bc8807 0x18dc51c8a030bc9 0x65c17b89948a13) (w 0x16943c242f7833a 0x146e2ca85808a23 0x17a22bbc4a90a39 0x121a235c46108d6))))) (q (q (q (q (w 0xfc41f145a7876a 0x186e4d6882a8c27 0x197645a8c1d1125 0x1e3a342c9d71119) (w 0x15c68f899100e6 0x20d406287b48e6b 0x1f3c52687d68e73 0x15c08b84ca8e9f)) (q (w 0x31415e87e08ed7 0x21043d48787046a 0x57c0b9816d02e2 0x108c52647e180ae) (w 0x23262aa89d6917b 0x275a46bc05714ad 0x1d9c2c08c1d0606 0x23e446f87370d6a))) (q (q (w 0x15c2ca86630eaa 0xc9c34248f387a2 0x23244f0493390b2 0x15c6918af69193) (w 0x24ee02b8b24926b 0x226a4bcc8f310c1 0x1bc2479cc1911e6 0x22cc19381b9074e)) (q (w 0x25e444d87ff1132 0x253c264837707a2 0x197c53d86e912d2 0x108c02b866309c2) (w 0x1cc42988a31158e 0x25e453f893292f3 0x24ce02b866309c2 0x121c211876b0e9d)))) (q (q (q (w 0x14844798421076a 0x25a427e850102e6 0x24cc33184e114f6 0xf3c52d48f380ae) (w 0x8cc2af8d6517e6 0x1e3c1958a67151a 0xe9c20f8685082a 0x253c2fe85fb0a42)) (q (w 0x35fc0b981b90e66 0x222433184e114f6 0x23cc02b888d1122 0x107c29042339266) (w 0x6742a08c5091e7 0x25e6222826a9267 0x8ce02b8d9d0465 0x260e16081a30539))) (q (q (w 0x2c744ccc15f1705 0x18cc3e582b5077e 0x24d42f781170c6e 0x253c32f86e90c8a) (w 0x24d602b8cfb14f6 0x2f41da89991665 0x1dac211848b090e 0x6e449a83270f96)) (q (w 0x29ec4b484e119f6 0x24d6119805705fa 0x12ac2f680a91011 0xb9c64148098916) (w 0x26b667d8a04934f 0x237a49ac6631269 0xbac4bc49d580ae 0x161431b85e30bca))))))) (q (q (q (q (q (q (w 0x2ff41078ae08b0b 0x111407480bb025a 0x202448482e105e6 0x5cc0dc852118d6) (w 0x14c451885850c12 0x8cc49a8cfb05fa 0x5cc5c140bb8e62 0x2a9c31983bf041f)) (q (w 0xd2409f458599f6 0xc0968bfd042e 0x121c22285db01d2 0xed448482e105e6) (w 0x5cc0dc852118d6 0xbf405d85850c12 0x1cc4119893519f6 0xbc45038c0c8177))) (q (q (w 0x1e3c11a8b2481d3 0x4b602b815f02e2 0x8d42f786c719fd 0x31ac3c78633056a) (w 0x4b42908c19077e 0x8cc27084fd0372 0x216419386631112 0x3674446412d8176)) (q (w 0x1cc42c285ef1afe 0x4b405d866309c2 0x1e7205dc0570466 0x19ac0af817111f6) (w 0x1e740b288fa825b 0x1f7409685211832 0x19ac44988a709fa 0x22ea096c0bb10ce)))) (q (q (q (w 0x27a43b5413f8cce 0x108c3ee811700e6 0x24243ce8487017a 0x6e42908c19076a) (w 0x229c27084fd02e6 0x15c09680bb1126 0x1ed4166834a8177 0x322c451885d112e)) (q (w 0x129c249896f0e62 0x4b602b80bb0952 0x1114330800d04d5 0x6744c588a31266) (w 0x129c0968c8b00ae 0x3032096c0bb05fa 0xbbc16e42178476 0xb761e88a5a8467))) (q (q (w 0x4b44538c8b0175 0x14c445e8ac68177 0x107c54a412d916a 0x2ee28180ba8b0b) (w 0x20aa2edc39f11fd 0x198602b861b1536 0x122c5d480a90bd9 0x2d406e81028d8f)) (q (w 0x24ce16386749013 0x22ca49ac0e716bd 0x199c3ed49798cce 0x23ce0bd88f293b3) (w 0x226a4eec5c30fa9 0xd9245ec98b117a 0x19a4433498b8f06 0x2aea4b7c96f1176))))) (q (q (q (q (w 0x35fc52687330bde 0x279602b83d114f6 0x29ea09fc663027d 0x19024f4c0570cc6) (w 0x7b44dd46418cc6 0x251c5bc49f384c2 0xc744f9831a9407 0x16c08f818693e7)) (q (w 0x62a02dccaf1532 0x27944304a05823e 0xc624b7c96f10ce 0x280c481811f030e) (w 0x48c5024a03928e 0x1f7416e87d6940b 0x14841138d8a940f 0x22240b98c8b06e2))) (q (q (w 0x2132509c057066e 0x295e09f84e1149a 0x2084197832d15a5 0xe9c26586f11a1e) (w 0x1cfc3ad855f057e 0x6e44b4894f0dbe 0x226445988a91072 0x237c0968b4d0ffe)) (q (w 0x29344b788bd14f6 0x280c00886e70e9e 0x108c52b813f09c2 0x1cc42988a31158e) (w 0x22ca3a7c0570176 0x191c32287ff0b96 0x253c52683a7037a 0x4b45a681b91376)))) (q (q (q (w 0xcfc62888bd14f6 0x4fc27083210676 0x14c45188ac70846 0x1d3c060412d80ae) (w 0x2b1c2118a57025a 0x2ec39885311462 0x302c5e8474f80ae 0xdbc2d9869f117a)) (q (w 0x4b43a7817306e2 0x295c222813f09c2 0x14c45188ac70846 0x287a096c0bb0e62) (w 0x2f434286f31306 0x253c33e85fb082e 0x2a045338831091e 0x1b9c1cf8a7b125a))) (q (q (w 0x221c435813f1406 0x223444985950fe6 0x15c1d388910abe 0xc8453f86848e9f) (w 0x2062435c05709c2 0x284c42c886b0e9e 0x14c42708c8b0372 0x22344498889027e)) (q (w 0x2ec09688451116 0x13844f2412d8e62 0x1d3e4298663109a 0x434265896913d1) (w 0x108c28485df0636 0x280c1cf8a9d11fe 0xe7e02b8cfb0a62 0x2e0c1df87fd0c65)))))) (q (q (q (q (q (w 0x13841cf83210272 0x129c67d81b90a02 0x91457f439f80ae 0x19f42f6848b0956) (w 0x20fc526892d0846 0x14c4270839f116a 0x15c2538cfb0372 0x4b405d874f0182)) (q (w 0x219a1cfc0570e62 0x2882284c6630cd6 0x16c2d9813717aa 0x16e298893504ce) (w 0x6e402d8509073d 0x4b43a784a719f6 0x280a02dc7310176 0x5cc1b885b3179e))) (q (q (w 0x129c67d805b066e 0x4b405d874f1732 0x4c202dc7310a62 0x18cc19089f3077e) (w 0x253c2f78685146e 0x129c0dc8a7b1afe 0x224c331888d09c2 0x2ec02d88451112)) (q (w 0x16c40c8057025a 0x16e02b80c10b5e 0x2ee23084651545 0x2bb2060c1650ebd) (w 0x140c02d412d80ae 0x2f9c08c8c0e80b7 0x15c38841198672 0x4de61387d68263)))) (q (q (q (w 0xab2133cc911af1 0x2ec616439f95c6 0x2982232c05b1546 0x61a342c1b91916) (w 0x1c461598bfb01ca 0x56a0abc05702ad 0x15c23e415b80ae 0x56602b815888fb)) (q (w 0x13320aec05702b9 0x15c26544cd80ae 0x132602b84c88997 0x120a240c0570901) (w 0x15c23f448380ae 0x133e02b84ce88ff 0x1042207c057081d 0x15c206441180ae))) (q (q (w 0x104e02b8412881b 0x26423a7c057122d 0x15c46847fd80ae 0x21ae02b8a469033) (w 0x291245ec0571535 0x15c48248d180ae 0x197e02b865e91bf 0x29ea47fc0571259)) (q (w 0x15c47c490580ae 0x245e02b8a6491f3 0x2d22496c05715e1 0x15c4e5496f80ae) (w 0x272e02b8a669323 0x2c5a474c05711d1 0x15c47749e580ae 0x27a602b8bf691df))))) (q (q (q (q (w 0x238a509c0571999 0x15c2c748e380ae 0x1d5602b87548b1f 0x2a3251bc0571a31) (w 0x15c4664a4580ae 0x291e02b8ad6919b 0xdfa52bc0571715 0x15c5c3437f80ae)) (q (w 0x1c6602b871894c3 0xd2a532c0571865 0x15c6bf434b80ae 0x29ee02b8d8894cf) (w 0x323bbc0570eed 0x15c527400d80ae 0x250602b8940949f 0x26d253fc0571a3d))) (q (q (w 0x23dc0ab405780ae 0x25060638940936b 0x1202540c9f708c9 0xe743e34a8d9512) (w 0xe7c2f4439d99ce 0x242c3048d66873f 0x1f5428788368bd3 0x143c3d34a9590fa)) (q (w 0x25d40ad450f8f3e 0xf44283887e952f 0x2a6e5b285188a0f 0xbac552c6631019) (w 0xbac5b842f185e2 0x143255ccc210672 0x22ac64c8073152e 0x2a5e3ec87991102)))) (q (q (q (w 0x2ae417581ed0fe1 0x2aee4428c21184a 0x2ae4175895d1049 0x20966108339184a) (w 0x112a55cc07302b5 0x178c5b78a351612 0x2af629a86050672 0x171c2e282030ad5)) (q (w 0xdae012836a959b 0x1042569c8f71571 0x8d43a74ad7961e 0x13bc52f474f80e6) (w 0x1a16278868495c3 0x2aa2571c5af1045 0x96c6644aed89de 0x2bc64ff85c084b7))) (q (q (w 0x104257bc4e113ad 0x2f0c2ba4aff92ea 0x2c3e11a87989603 0x1bb258bc1271959) (w 0x55a58cc455013e 0x25605f80f5012a 0xd1409a89c71799 0x8fc41141358692)) (q (w 0xbbc1748bcc938f 0x2c96681882285df 0x2cce28e88f30371 0x2f3259dc15f1649) (w 0x2cec1a2813503b6 0x33cc38f413582be 0x9b40e780b30eea 0x1840438345179a))))))))) (q (q (q (q (q (q (q (q (w 0x11a422f814102de 0x124c28f8c190112 0x3441d89ed1102 0x2ccc4f888b70cce) (w 0x18644f8aeb02be 0x6e41e289c7011d 0x266c09a80610a26 0x27b4333800d01da)) (q (w 0x2ccc4f888b70fb2 0x18644f8aeb02be 0x271c048813d1649 0x21e4a2851f078a) (w 0x57c59989f113da 0x197a044c89f15d6 0x4d60ae80b391ee 0x230c2348141021a))) (q (q (w 0x1b40448c19010a 0x1eec44080c700c2 0x27c445b89ed0cce 0x57c44f8aeb1666) (w 0x15a450540618fb2 0x23443bb873f04f2 0x200c43989d5117a 0x20ec45c88b70cce)) (q (w 0x1f7c45b8667001a 0x124c20a8c1908a2 0x2bac0af8b3313e2 0x1841618087113e) (w 0x22dc333800d1076 0x27b444089f1018e 0x227c57587d91666 0x208a030c7bb02be)))) (q (q (q (w 0x5843ec40858476 0x1863dd80610f32 0x21e1b882371045 0x35dc0af808506e5) (w 0x57c1b9836f041a 0xbbc1a48086810b 0x186030815f010a 0x275437487670de1)) (q (w 0x21633283270cbe 0x18443181650fb1 0x227c68e40878f32 0x253c4824087810e) (w 0x5064ea8a0e8113 0x21c3dd81630fb1 0x2182030c06110c6 0x98c65d408793f6))) (q (q (w 0x4a4055899c82df 0xbbe1e58a5a84db 0x1146094899304d9 0x612234c32115ed) (w 0xac415681b104c6 0x1f7e2f888668ad3 0xbb237cc6f9081d 0x4c2176c50d0df6)) (q (w 0x45c48c46fb8852 0x264e20a840c9233 0x20aa4e3c429099d 0x22ca4fdc7ab05ce) (w 0x28fc2674a0b8a4e 0x1c0447b8158941f 0x1cc57f8ab8947f 0x2c96335886295ff))))) (q (q (q (q (w 0x2f62599cbdf16e1 0x25ca59dc2890cd6 0x21741c64b49896e 0x19ac4204b4d8cd6) (w 0x2d7e335885896b3 0x1eaa5b0c66b0f95 0x19ac42b4b658cd6 0x186e3c1861a96db)) (q (w 0x31325b7c4ef1365 0x25cc25884a71942 0x2de626085790a12 0x124c60f866b17b9) (w 0xf444b984a716da 0x16e458a885e970f 0x124c2d88b870cd6 0x2db45bc8b250852))) (q (q (w 0x217a2dcc973094e 0x2de62d88b158cd6 0x55a2dcc5b909a1 0x108c086847f127e) (w 0x24fe1fa8a7309b6 0x174c268852716f1 0x108c23f8707134a 0x19442f78ab5164a)) (q (w 0x2d940638163127e 0x129c5b68b610976 0x13fc2dc8b5f0926 0x14245a484b1169a) (w 0x1cc458a4b7992e6 0xbec0868941072e 0x124c5b0816316f2 0x12ec5b284a716da)))) (q (q (q (w 0x2d244b984b1169a 0x2f725bcc5b916be 0x2d9424989410e62 0x36040af8b790976) (w 0x13fc2dc8b5f0712 0x14245a484b1169a 0x2d844b984a716da 0x2d245a682fb021a)) (q (w 0x25cc2dc8b5f0962 0x2694398872a9283 0x11fc38587070e6e 0x2d945b68493018e) (w 0x2d3427f84a70976 0x25cc2848b490962 0x250421184d516c2 0x2d3427f84a715d2))) (q (q (w 0x15e45a489730962 0x2de428485b916be 0x2d84063893e8e0f 0x2ad41fc8b8502be) (w 0x124c2dc8b5f0e0e 0x12ec5b284a716da 0x12c45a684ff0712 0x21c2848b4912e6)) (q (w 0x5c428e40878cd6 0x21c28485b98a06 0x11fc604840e8e0f 0xe641c8893d1246) (w 0x56c57f86990d36 0x57c1f0470b80e6 0x1e2420d870b0e57 0x216c04385090e0e)))))) (q (q (q (q (q (w 0x16b4430470b8fd6 0x25060b6851c927f 0xbb458a84bd125e 0x2c9442e841b00e6) (w 0x31c3d582e70d56 0x1c2c06b882b010e 0x24ba176c9730a12 0xbb43c484b50b0a)) (q (w 0x142438580c70f56 0x132a176c85d010e 0x1bac088871509d2 0x248c20783cd12ee) (w 0x1a6c23a839912d2 0x125c0ad8aff0d2e 0x5b45b280c70936 0x142431d851d02be))) (q (q (w 0x21543f5885b010e 0x1e24039841b05da 0xbb628485030e0e 0x30ea24bc5030a11) (w 0x1aac4b885ad03ba 0xf441c788611672 0x13042848ad90db2 0x10544b982ed16da)) (q (w 0x1e244a9815f0a32 0x21c24b851d02e2 0x195c5568b4c83bb 0x77448c85dd14be) (w 0x2db424b851912a6 0x142431d84c105da 0x103a0eec973010e 0x2f40398ab912ea)))) (q (q (q (w 0x10dc60c89ef0f12 0x57c28c841510ba 0xf2c26c80870a3a 0x31c4fd42ed89b6) (w 0x1c0447b8ab90e1a 0x1e246358073081e 0x21744b98c19169a 0xf2c28e815f082a)) (q (w 0x774487851907e2 0x125e04385090c76 0x263c31b8a391675 0x2db424b860f09e6) (w 0x136c4b9808705da 0x7745af863b121e 0x16b435142ed8a12 0x25cc284841f083a))) (q (q (w 0x126e043851910ba 0xfcc1df8aad0d45 0x30f42268971156a 0x2bc2418bdd0936) (w 0x142442e89730846 0xfce5b680870a32 0x30f451a817706d1 0xfcc26b84970c1e)) (q (w 0x2db428c8b5f12e6 0x57c0ab8699127a 0x18ec0ee890f0a3a 0xbb408680870a12) (w 0xf8c2d680c882ef 0x25cc02e83f1092e 0x18ec0ee890f0a32 0xda617680870a12))))) (q (q (q (q (w 0x1814387898f17b1 0x126c5bd8c3d089a 0x2cac211848317ba 0x24f40bb836909ae) (w 0x2d7c4b981570d32 0x243c28e815f0a32 0x21c284863b03ba 0x5de5b682ed021a)) (q (w 0x30f4355849715d1 0x1eac41584b505ce 0x2db40bb80c701ae 0x14645af885d12e6) (w 0x142431d81dd121e 0x4943f64177810e 0x93c583436981ce 0x32ac0978b590caa))) (q (q (w 0x135c21180870a3a 0x123c1b4882b0a12 0x1b6434b838f134a 0x2c9460c87890ebe) (w 0x135c595821d086e 0x146420a8b5f10ba 0x774487851d02be 0x43404385090c76)) (q (w 0x1fb2097c17705da 0x13542458a9d014e 0xbb40bb812f00ba 0x2d8404381dd16be) (w 0x2b4c38040878cd6 0x5de6208632825f 0x1d7a0eecc2d0891 0x103a176c40f12ea)))) (q (q (q (w 0x27545b34369947e 0x1126214848287e7 0x125e2ea874d11fd 0x126e3088bdf0c6d) (w 0x153225ec997122d 0x31c23f4395872a 0x8d42e244cb893a 0x13a60b183fe89ab)) (q (w 0x190a279ca890905 0xd045d045098112 0x141e283840e8c67 0x10a434ccbbf1209) (w 0x133c1eb8d448db3 0xe444b484e509c6 0x1e044828a4d0732 0x14e44f243d787a2))) (q (q (w 0x60c2c146eb8a7e 0xdd41eb470182fe 0x1c0421487810dd6 0xf5e1e889050e66) (w 0x133c0ae840b0905 0x2f45db84d08817 0x6ce0d984d08dd7 0x197a380c337169d)) (q (w 0x18d442b470791aa 0x57c6828a0c8c6b 0x1fc41218a588e17 0x57c42182410e16) (w 0x1c2e50489168487 0x18d2033c50100cd 0xcdc18e42438486 0x215c69a88168c6b))))))) (q (q (q (q (q (q (w 0x90c3c687cd02ca 0x1ebc0b087cc8e2b 0x90e121878d0e2a 0x1fc41028c0116e1) (w 0x198c441888505d6 0x7540a7887b0cce 0xe406f81008e2b 0x210e43d8d1c8203)) (q (w 0x142242ac737122d 0x15fa284c5950cc6 0x2e0a339ca5b0ce6 0x2c4137485d82da) (w 0x161625c858491ab 0x34ba4b9c4b5125e 0x21c4ea42e985d2 0x18e42ae85a493df))) (q (q (w 0x12ec421878d13f7 0xaf43d789ef0e7e 0x215c41782b5129a 0xa74421839c93df) (w 0x197c11a86cb0f1a 0x21c42b89ef07e6 0xe724f7c82f0486 0x20bc14e8a099a6a)) (q (w 0x23fc33e89ef102e 0x2b4e598829e947f 0x53c17e89511a6d 0x27bc51f82b50ac6) (w 0x5cc38a836e8ac7 0x221444183391576 0x53c40b86630cce 0x27bc2e485630e2b)))) (q (q (q (w 0x6dc512838c8ac7 0x53a4a8c17b1486 0x2b4a51fc9ef066e 0x198c47f892d0cfa) (w 0x17bc33388e09577 0x353443e81191106 0xe7455d88850f5e 0x27bc51f87cd02f2)) (q (w 0x2af40a78243105e 0x1f341ce8abb110a 0x20bc121817902f6 0x158c40b814f1102) (w 0x812470ca3f13de 0xdc418c81d51966 0x28fc4708d3106de 0x158c4408d4d0a62))) (q (q (w 0x27bc0a7881710f6 0x21da2b1c8170b5e 0x1e3456c83d1024e 0x205c056891f00f6) (w 0x1546a3887f029e 0x238612187cd021a 0x205c47082210631 0x26d43b048e1829e)) (q (w 0xad41748625073a 0x157c5ba823b06da 0x220c2f7860d0cce 0x21ec121896517ce) (w 0x3534298887d0f9a 0x53c18c81ed1a8e 0x28244964761902e 0x1d844428663123f))))) (q (q (q (q (w 0x1d863e688170486 0x2b41308bd10449 0x205c43d8761062a 0x4342b181a1029e) (w 0x1c5448f40ad91c2 0x205c12187cd015a 0xe7445e40ad821a 0xad417486670ec3)) (q (w 0x8ec64f836d1106 0x91443d882f13e6 0x2b418e81ed0636 0x2dd2174c14f102e) (w 0x2f9c1438b1b193e 0x20042bf48e183da 0x1cdc47088850b2a 0xba44408715122e))) (q (q (w 0x2b418d831d03c6 0x21fc0a7881710f6 0x2b60a783371a8e 0xba60cc861117cd) (w 0x9de19882770ec1 0x27441080430239 0x56c14d892d002e 0x63434987cd073a)) (q (w 0x1ebc15e8361065a 0x90c43487ef10f2 0x158c0a782fd105e 0x197c36588f90d02) (w 0x215c1158231010e 0x210c3d7876f015a 0x215c043882f0486 0x27644286df015a)))) (q (q (q (w 0xaf420a885d0f5d 0x8d41b289e1129a 0x90c442809d0f1a 0x215c043887b105e) (w 0x27639f86df015a 0xaf43d784bb13f5 0x8d41b282b5129a 0x1b7c42b882f0486)) (q (w 0x47605680870e7e 0x20bc15e88430f5d 0x25ca198c0ad10ae 0x8c4115827710f6) (w 0x1e3419883f306c2 0x21e404e863b023a 0xbf441782430fde 0x2b442b8087029e))) (q (q (w 0x164c463409d8dbe 0x275404e411d8bde 0x205c68b80ad010e 0x2b637f88f8813b) (w 0x1c2a020c0410d1d 0xeec65a414f87a2 0x112a13bc31b0bda 0xcc623084d3015e)) (q (w 0x20aa230c96d0fb5 0x25fc52745118a22 0x1a4e1e884ce8ac7 0x20c441c870b8852) (w 0x1f5c38587d88e2b 0x224323470b8f9e 0x1dbe0af88cc8113 0x26823d7c5c310bd)))))) (q (q (q (q (q (w 0xc2c022801503ca 0x23e4340892d02b2 0xbb23f7c9050da6 0x26c441b42ed80e6) (w 0x1f0a400c83d0cce 0x105c3794817815a 0x1104137482f8832 0x75410248438886)) (q (w 0x23e242ec37106de 0x23861cb8869951a 0x4c0ff827f1341 0xd9404a80f5038e) (w 0x22204ac15b01ee 0xe7440c4089864e 0x8bc49941c78c36 0x7fe1b183610452))) (q (q (w 0x8a655484a71501 0xc7a04ac09506c1 0x8be0f78bef00aa 0x23844f18493139d) (w 0x20661cb852711fe 0x160a48fc0871209 0x34f43e7458390aa 0x210242ac9070902)) (q (w 0x1f2a499c851057e 0x1c324a6c08707e6 0x25b641d87d900c2 0x1e6a3acc75909b1) (w 0x23e24bfc77b0586 0x15f443849a18cc6 0x10d24d8c37706f6 0x26d6240848308a6)))) (q (q (q (w 0x190c2ffc45d0bfd 0x27543b383270112 0x27be191818c939f 0xaec192864b02b1) (w 0x233447b80d3056e 0x21c32f87fd07e6 0xc8c33a464b86aa 0x27ee0a986d50612)) (q (w 0x24b445e82730db5 0x197c341824d13f6 0x1dc126c355010e 0x192c19282bb00ea) (w 0x275436f836306ca 0x1712325c355010e 0x31453f46db8df2 0x27ee0b68a248df3))) (q (q (w 0x2be22edc3810bb5 0xa0c42e4a098a06 0x12e435b4a3f86de 0x2bbc3af46b78966) (w 0x5943a74a8d846a 0x3454075474f8cd6 0xac42998025094e 0xa8c1318ccf03a6)) (q (w 0x2a6a075c26504b2 0x3ac32489f5187a 0x9641328ccf0ae2 0x1540cb80250546) (w 0xf0c30c402580f2 0x99466785750706 0x16c415180eb84b2 0x74c2d8802483a7))))) (q (q (q (q (w 0x74e2938496804b 0x1f343ea88190fad 0x18da1e1c0870fb2 0x113664b844d08be) (w 0x13445e88ccb0449 0x9641518027132a 0x125e1538d9504c6 0x6e457581711aa9)) (q (w 0x1f7460885c08a67 0x76439880ea8c33 0x9641518265199e 0x175c04f867681d7) (w 0xb244d28043031a 0x24b43fe832d0c7e 0x58c46683f3123e 0x1ffc43888610f72))) (q (q (w 0x14f42ca859f1162 0x21c25e463f810e 0x21c31f85c090e3 0x1e340b8808e8c7f) (w 0x22c4214888c93eb 0x101420385810906 0x1344112899d03c6 0x1ff4086807f13ea)) (q (w 0x24f448f8733125a 0x266420a808711fe 0x101e04385bf082a 0x22344ccc3970891) (w 0x4342d8899d1152 0x21843dc84e909a2 0x101c2ca88b110fe 0x197c47f88f7127a)))) (q (q (q (w 0x21c404389950c7e 0x16c440c88ae880f 0x22e444288b509a2 0xa9c05e8245080e) (w 0x8406f80270022 0x39c2268497010e 0x333c2ae82631b2a 0x3ac12c82a304ca)) (q (w 0x13442d883c2804f 0x125c07380bd004e 0x9e15182651b2a 0x1c49786330d45) (w 0x3ae5f5856f0ada 0x1cea203c4ff0c65 0x57c0f0892d0436 0xfe45568b850c56))) (q (q (w 0x101c27f8be70cae 0x21c20389bb0686 0xe3463583d8889b 0xf0c22689f10192) (w 0x99401380eb0b66 0x39c15380bd04b2 0xa8c4ca802d0042 0x864df8d95092e)) (q (w 0x10a44478bcb1119 0xd0c66740278bae 0x99410689bb03b2 0x89412c82a3132a) (w 0x251c153802103de 0xd0c324402d8042 0xc0168055004a 0x118c22740258042)))))))) (q (q (q (q (q (q (q (w 0x9601284d0805b 0x247a075c4b11ab5 0x1f643ea89891982 0x2ce05989008787) (w 0x1342226ccfb1a71 0x106c20844978472 0x73c3a48b748adf 0x18241cf870e8baf)) (q (w 0xdca1cfc2db04ba 0x16fa304c17b047e 0x18e21d4c3a9075a 0x6ac268462b93e2) (w 0x18fe3338c7a8c67 0x35b2387cc9f09a1 0x35241b746118c22 0x198c45c42d785ae))) (q (q (w 0x24b458988e28e77 0x206601282b08e93 0x1cba438c42308f9 0x256a397c16f040e) (w 0x288410385d71922 0x175e14481cf04ca 0x2ac39781f31479 0x2a620b7c00902de)) (q (w 0x99415682b30bae 0x14d42ac88e483e7 0x5bc15981f30776 0x13420b7c265000a) (w 0x61e0c3855983de 0x215c4318ac510b1 0x218a2ebc86110be 0x21c430885f03a6)))) (q (q (q (w 0x1cbe0cc8be083a7 0x2092442cbe90b56 0x35402048e58436 0x1cc55c8081012e) (w 0x206415540418ebe 0x20661cb88708103 0x6be0d782e50101 0x1c742338aab1b01)) (q (w 0x1cc3cd48718a3a 0x27d62118a5292b7 0x2a4a27dc38709f5 0x199458e4a93800a) (w 0xbc617880869537 0x326a033c17100cd 0xff40da4abb8a82 0x9b6004826c836b))) (q (q (w 0x2b9a1fec6691381 0x257459749c199f6 0x1d1e1c18746957b 0x21a05dc3830175) (w 0x5fc0f54ad382e6 0x1146004845083d7 0x16a235bc4bb0d6d 0x198c53345a9910a)) (q (w 0x299e3358b26910b 0x215256cc3791631 0xde4382485588e6 0x9de235827686f3) (w 0x343a235c0870cc1 0x199c53246618cce 0x15e33480568e0b 0x19a61aa808706c5))))) (q (q (q (q (w 0x176a178c2f1027d 0x199c1a545db870a 0x1d1e1c587468697 0x350a044c6650111) (w 0x25e46b4466585b6 0x144e2898aaa92f3 0x1342382c61d0e09 0x8ec2684a658466)) (q (w 0xe8609583a09557 0x8124dbc9b70f8d 0x22c0a4823d016e 0x5ac42e408b82d2) (w 0xcac5d540b7971a 0x8161e5899282d3 0x141c2088d8710ed 0x3c0398bd28657))) (q (q (w 0x1f5464089809327 0x2cd2573c7cd0fb6 0x19ba4aec33912ba 0x1f3c3ed8aef8852) (w 0x2c1e61b84d095ff 0x252c2684b1582e6 0x30a458a863f1633 0x360b9800d027e)) (q (w 0x2ef42368c950555 0x4fe00682e10c3a 0x6ca236c2250b65 0x83409f82d7051e) (w 0x3440282e106e6 0x363a006c173160e 0x2b4195413f815a 0xa3e66c89168367)))) (q (q (q (w 0x1a644d2802712f9 0xb5e0af8142804f 0xb863ee85910cb9 0x21420a1c2130285) (w 0x2522109c7a9059a 0xb0c46845b382d6 0x20161a18a028c7f 0x17b2349c1170d25)) (q (w 0x224a4bec44504d2 0x5342074a03987e 0x2c5613a8256960f 0x177455a82151375) (w 0x26dc3ed4b1d92ca 0x24ce4998828964b 0x2c9e3ea8ca50fb5 0x8562ee82151569))) (q (q (w 0x2244595c2bf1535 0x2cc611a877c965f 0x23ec4204b358f96 0x1f2c04388590f12) (w 0x2cee3068c2e91f7 0x137a5a4c39708f9 0x1f5226fc4db178e 0x6425a6c83701ae)) (q (w 0x3404e4935926a 0x62c2f645bb8b76 0x122c26c8ba7014e 0x8742208a9d07be) (w 0x11f41cb8b4c8317 0x7e40f54b4d88fe 0x7ae18483070092 0x2d663cf82cd0fb5)))))) (q (q (q (q (q (w 0x122a5afc2b51906 0x2f4a5b0ca9d198a 0x315a5b2c239047a 0x1f4c68e4b67824e) (w 0x306462c876096db 0xb5c03382bd09fa 0x263412280a30f8e 0x243cf87d30636)) (q (w 0x340c08f87cb010e 0x23a004c00502be 0x2f41ce822305b2 0xaf447f867d053a) (w 0x6840d581d10f8e 0x358419d8b650fa6 0x1e7c19b80870f96 0x1e448185e480cf))) (q (q (w 0xb7460b82251312 0x53c39985ef03c6 0x1f3c3eb89050a12 0x16c45b38c110faa) (w 0x244a047c7d30a6a 0x127447040a387de 0x1f3a0e8c7cd073a 0x19c0474223829e)) (q (w 0xcec6b08b650b5e 0xd0c3ee8337010e 0x3542033c15f0642 0x3cc1a5408f8fa6) (w 0x6c43e382c3053a 0x304411142d78342 0xb5c11281e316ce 0x1f6c23088ff0cfa)))) (q (q (q (w 0x2436e807b011e 0x1f5c3cf87d302be 0x1f7403389470faa 0x88e1a587da8013) (w 0x234416bc4930b71 0x23c2f787db059a 0x21c3e58503160a 0x1e7c0af80091a06)) (q (w 0x1f52004c5b100ce 0x3cc2d88d510446 0x9643e382bd117a 0x21c3cf87d3048a) (w 0x245b2823f0f96 0x19c0048d9702be 0x1e7a004cb6d0b5e 0x28944f5406783a2))) (q (q (w 0x353a047c5030b72 0x7465758c5913da 0x3452111c7d30371 0x19c3ed42d985ce) (w 0xd1c326446193b2 0x20e44d788b28c9b 0x2ce4440476190c2 0x26361e8840e9313)) (q (w 0x26be1cb85270b85 0x1024f5c59514a9 0x245c47c86870d02 0x157401983c88083) (w 0x248c2d280830ade 0x8d420d89970d0e 0x20e55d889e8067 0x28e21e4c56d125d))))) (q (q (q (q (w 0x10a4349456d8c0a 0x21c46b85628d0f 0x1a043af87848ac7 0x235e49688f901ae) (w 0x2a3251cc077133d 0x5943c24a5582ca 0x5943c74a8d9056 0x35644184abb90b2)) (q (w 0x2de62b6826696cb 0x2dee43185a50f31 0x1f3c3ec8c810891 0xe0c30b8ade8893) (w 0x1b644584b878702 0x1ec236cc14f10fe 0x21dc42c889113f2 0x1cdc2be49f9810e))) (q (q (w 0x216443083d1122e 0x32044ee4b8b810e 0x106c26a49dd8fb6 0x156c036846c89ab) (w 0xed41df81590542 0x289428c815f18d6 0x1a0429686a313e2 0x11b6006808711f2)) (q (w 0x25a4236870b0f99 0xb4528800d123e 0x2da44c784070336 0xc740868b9d0422) (w 0x195c1058319004a 0x27c449a446d8682 0x11b40958b6f0d46 0x263c203819b0c1e)))) (q (q (q (w 0x82c18e8b9d16d2 0x294a236c3410cae 0xc643a28b69080e 0x11b41a086570416) (w 0x1ec61e452d931e 0x21c18681b1044a 0x21c186460f801a 0x10bc35d86d88d47)) (q (w 0x25cc03b869913f2 0x16fc61e815918e6 0x26c435185b10786 0x1ccc340875d132e) (w 0x247c47c88ff122e 0x66c3078191007e 0xbf4006808703ee 0x8442c985ef080e))) (q (q (w 0x43418c8245173a 0x2da45c3820b063a 0x105430b83410cae 0x1cb428e815f0a32) (w 0x14b40cc898f08da 0xe942d8830c8323 0x2e1c0c88a9d090e 0x66423687450e5a)) (q (w 0x263c203800d010e 0x195c105831916d2 0x26bc44541918682 0x846448888d10ee) (w 0x355a0c8c5030321 0xd040c88caf0416 0x1f6c24e879e8323 0x32e06588e08417))))))) (q (q (q (q (q (w 0xc6c18e826110b9 0x10be1758c06861b 0xf9e1f383ed0af9 0x11b60e581c10a9d) (w 0x15b467d828904cd 0x122a133c5dd0d56 0x18da144c4390946 0x149c42544a38dfa)) (q (w 0x300c41c452d909a 0x183e37f84128adb 0x27da351c9031025 0x85413346ab8b0a) (w 0x99e1998d5e842b 0xf1a36cc3331711 0x2a343e343c783be 0x1bc41ad86608dfb))) (q (q (w 0x1b7c39f875b0ece 0x1e52330c55f13aa 0x6e41d386610e62 0x1dfc3cd8cdf0f3a) (w 0x5943c887930f16 0x198628184e1010e 0x245c491898d127d 0x1e2404380730836)) (q (w 0x16c5ee856e8de3 0x1bc448b892300e6 0x2aec04386610f12 0x1654457466189e2) (w 0x1cb6166834a8de3 0x21fc3eb84e90f71 0x227464388788eff 0x1e2e29f8539110e)))) (q (q (q (w 0x1e3c3cd8aef0f39 0x21de57f87dc9027 0x2c9a43ccabb0f9d 0x9c48249359346) (w 0x22e46c688b0804f 0x1f5a49fc8ab116e 0x263e3ea87cf158a 0x27e63de81630fb5)) (q (w 0x2a3654d88cb119d 0x7ca55dc00518b9 0x28f469380af0156 0x2c1c26641f384ca) (w 0x10611a8040947b 0x190a577cd7d1539 0x73257fc35f0b6e 0x188616382cb0c42))) (q (q (w 0x68c3bb84791301 0x1b2c2af82c11306 0x1f72160c6670cbe 0x105455444799396) (w 0x1e5c11a88609307 0x2da62538520960f 0x24922d3c5a71545 0x14a44f24925888a)) (q (w 0x19dc4bb87230bee 0x1fa25c3c3d307a2 0x31fc3ff47e99292 0x273a5c4c17f0306) (w 0x1bdc2e689cf8eae 0x1654572857f1322 0x197c34187550e6e 0x273a5d0c3270a12))))) (q (w 0x52c14d49cf8dee 0xadc1238a9b11c6 0xc9c32f86cb0dd2 0x173434485c09757) (w 0x2b942bf89911742 0x1a0c3aa8737132e 0xc9c284845d0cbe 0x17362ca808907d6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(4,842269347316768798),(5,1026919682631073931),(6,1581239),(7,810742502202146832),(16,9187320822455002652810),(18,1121499123834839191),(19,4908922549543367785345734207529010),(21,68915671629080378624761991),(22,1103514964244193426),(25,1052314323061583217564240191502),(32,174239527443240799470473316160324057161745),(39,66498447197157976790171792),(40,6494024117452704669832),(43,76472675203001665288863776),(45,133605495619799),(47,15906463915),(48,16241279009),(49,534855084482554342030001234066),(51,64684246648843011349078046),(53,963872585039691799),(62,8929061902373466005673),(64,1121499123901980838),(65,139103590596722),(66,2535600812172505880590685340917794),(67,1572993),(68,563009333223759931),(69,37887460475501257330638496677514805384),(70,8154384215269987958920),(71,9335156008563755974801),(74,1961808328493801414585879240304365356576652273703064879114),(78,14362787926),(81,32946918352197635927507010),(86,2744448),(89,4722776342873476685838),(91,1026926830530420889),(93,126458670014677),(96,1288065229636452369),(100,1139547610359202005),(101,4722830402015614918681),(109,118477903405421912725274630),(116,1121515067424448672),(117,139104932765880),(118,117659959230615),(119,1139544310817661081),(124,227),(128,6752269527285920596103),(140,626472622282283582506277453976),(142,931042139757982528364947710013),(150,544971292731113504),(151,1508723469435715601),(152,576511335945879578),(154,576477796478664718),(155,128657490796574),(159,576517382990864398),(160,70375992590384),(161,623988277804297955955711361172),(167,576520133112717354),(170,255042247670697459528776204305),(171,1288047087694594070),(172,1288047087694594062),(173,1288047087694561294),(174,1288046537603203086),(180,114852675792886373519155245),(183,133603213631635),(187,9187577553474769576146),(194,91819019944070),(195,102815814008966),(196,98416089710726),(197,8966176086696251818199),(198,14905419600110310195234),(199,92918531571846),(200,139100771770541),(201,1116998273120706712),(207,194621209362531),(211,1324087979945549830),(212,1324114368224616454),(215,1121499123834757255),(217,70730646931632088215584782),(218,1090001416650145997),(219,1094503367077224661),(220,15302631624),(221,55012618834602977764950150),(227,337595668729131502274592191828256583049230),(230,284383374490713565741235274140450503101979439223078946),(232,125358755283089),(233,73148646198845036336513074),(235,118760209195161),(238,73148498570862451714842824),(244,9298212923639857995875),(245,6368939089060312379133258705018920),(249,8966135553199758074039),(250,1053944578930204810),(255,64474048483590812123112580156039102481),(258,183632469254214),(261,1116976276444995614),(263,136904500183233),(264,886440030163260558108099764314),(265,9150422813657874776121),(266,1139547611231650008),(267,1121502421832769696),(268,968365739374461063),(270,1094495670428688586),(273,14832697374),(276,9187514501980407595208),(279,6899915547366716153995),(281,869290946692645017),(288,869297544030847121),(289,14362001441),(294,9135121246392914320891094153031535434934031302662),(297,11289668611578937106450),(298,282280554095039643588122443794),(299,282270278373146871828672757766),(301,968375087236817043),(307,1094480824873951386),(309,837769598330101906),(310,1053962721878532243),(311,1089971177462849682),(312,1089973376486105234),(313,117570471193471488694116358),(315,73450582465323217091780786),(324,1094492921246458006),(327,576517382991380494),(343,1139544861915488429),(352,13208413748961638539305),(359,623997044361322215168565248160),(361,614054529363309102598229131288),(362,2434136759790973803798492227059736),(363,16979730521),(364,136905573720217),(366,1630371791766306907),(367,16980459713),(368,104581381609640745281486940),(369,100616656593031),(372,1139547610627408053),(374,2951812335760220307473),(375,1630414673927823458),(376,138550881648769),(378,8412706208291061235857),(379,1121522214183026840),(381,120410617782426),(386,7505387856700126030729720984199195),(390,73450656126184428645122202),(405,100953940049995807582715918),(408,121510397894811),(421,66527366414392),(423,117110606135436),(424,120960977576075),(435,1666466566462398514),(436,2951812335760220307470),(437,1089990971020664967),(444,2332724718724998253256490438705158),(447,576478346570022929),(458,13208337187768711700553),(462,117659959230487),(463,9187573047676252905653),(464,986391134678147211),(468,1657395038864875591),(471,139101174431920),(475,7416487435122425118868),(477,133605830647955),(481,73148646198845036336398366),(483,128102769434758),(484,9335174025712857022685),(491,38690238431659348105814047),(492,16980312272),(494,9298280542511763652752),(496,16980312224),(499,1630361895557537869),(500,1630361895557636173),(505,576496490189815840),(509,112712559624340),(510,11806461178465904492561),(511,10551929440923711389721),(513,7969961829224621981831),(515,139101979762861),(516,601708682971479263127449272524),(517,7018560560291902968519430714376214),(518,183623811153990),(519,183623811153934),(520,183623811121166),(521,183623408467982),(535,1121502422638174368),(536,12470404365078758055954),(537,12470512451469814947858),(538,12470512453668838203410),(548,103372086837130236761718806),(550,1121515068699443345),(552,8080516178032161120403),(560,9150548930945954406430),(562,8486497689285307326664),(564,1711489367120257131),(565,74960485185570012660121622),(566,1612345298024603689),(567,1103480874954039442),(568,202318528970829),(572,1134965936949428254),(574,1540279456911474758),(575,1540279456911474710),(576,1540279456911376406),(577,1540278906820018198),(587,11879686289),(589,9335174016364055011498),(592,1121521666105204940),(593,75264635376617605148655798),(597,1121514518809747640),(598,1026940026482163865),(602,125359090770065),(606,3022976),(612,1558296054712647754),(613,12618117929806504124441),(614,1558296054712582170),(615,1558295504352788506),(616,174),(618,1657395038864810001),(622,986403777450582091),(623,8929210537655118545042),(628,10551929459065653248025),(633,1932092074401251350),(635,1139536064883155144),(637,139104530284757),(643,100953940049993600305070094),(644,68727262240828),(645,1121523862846480534),(646,1504258906229702670),(647,450656116691009473866453155854),(648,13577668429443907780662),(649,9335142497765746729169),(653,1630371791766110250),(660,194620672491619),(661,194621209395299),(662,8634112156672665083962),(663,1099011915513651410),(664,15705358563),(665,136904500117649),(666,1859759),(680,12953518261),(681,1612345298024849446),(682,106113609998385),(683,1094502817254269082),(684,12550758539),(689,73148646144801838861910042),(690,13208413748962376736809),(692,6899911046515867697290),(693,297137347494716228791800496162),(694,8634112154473641828406),(695,183623139598350),(697,136355080093896),(698,128108541313192),(699,120960708771993),(705,576519582752784426),(706,13490135185),(707,16711983319),(708,1504261105521393734),(710,828762946549137542),(711,68726657777681),(712,9298140900131283918875),(720,2515288693821595256373964144181282),(722,202317119365137),(723,1035946675981140177),(724,8929291613443661979830),(725,130307833036972),(729,106114617548953),(732,16980312209),(733,14362820694),(737,1612355193965133894),(741,309521584144417456451582492706),(742,1427417853830010752503837519231914645918138402),(747,7505090787060779112545626662371378),(749,118210990121095),(750,1139547611231649980),(756,5050921699085469258634026959601832),(767,13724918087124272259124),(768,7627107077052457967525339045756980),(769,13724936103172250435636),(772,106115221545105),(775,235850210787342),(776,1139547610627449013),(777,128656887865482),(778,76473708765685620539818161),(779,1117027414004367540),(780,111230473617471722215571486),(781,1116998272919207993),(783,7708226811946787259663774789345328),(784,34714767393886764328908164866588571771221077073954),(789,1121523865866567864),(790,4722884453457749278807),(792,7416487440071770906766),(793,12282306727),(794,106115422830746),(799,4722911482202137485337),(800,1711436585663037532),(804,6936818045462168944774),(805,2028404388097574244853803695472671),(806,139101174407321),(807,1884387),(809,835614),(814,104581381609640741120475162),(815,3539072),(816,614091709883415876845628039199),(818,9335174024060367970472),(820,1441187618913386528),(822,14351864145614343323654),(823,13651153631026661179442),(824,14499438098204019736582),(825,60150102377895290648807292987450425384),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,37782879826512643830841361),(832,3514655),(833,3547451),(834,1089998118719299799),(835,104576326629737570555617311),(838,3547417),(839,222849156487367540645478612998),(841,12765628834200420835359),(842,3383583),(844,576524531696025650),(846,940909693458729988909940834361),(847,9298276039463032791218),(848,14499591230488700059682),(849,73450914353572713774268550),(850,14794739135668052885538),(851,3187043),(852,10884029392041627942946),(853,1026942225773437073),(854,30225285546889652440727562),(856,1121530462131069129),(858,3514715),(859,9335142501614775640217),(860,14497218753),(861,19949416044135956002979846),(862,11806479192865622130736),(864,10551929453568162258961),(865,3383607),(866,1657454969027035240),(867,73450582442805770187129014),(869,3547447),(871,2028399433919380983149711151349784),(872,30575955900950688850275705920032079903),(873,3416379),(874,117570471175457090184601610),(875,8681324441756734285428465414176794),(876,1094480824873951402),(877,4722852915614832787470),(878,80273610948638),(883,76171477315281164759916679),(884,3547457),(885,127005942538263),(886,2028448957264014187361744988487686),(887,3285347),(888,1135033557250302054),(889,15052993570294320398402),(890,14020088512500852293692),(891,15089887047994768236578),(892,38688983800832165461352473),(893,4722884447410435317786),(894,864791193677381665),(895,3514703),(896,106115422871697),(898,9298249010711395762232),(899,576496490458316832),(900,12765561280205473407007),(901,104581012674759264445906970),(902,10551929453568162258958),(903,136902151209129),(904,64986515114354248252702858),(905,118210788794518),(906,856725237389530740534217719834),(908,4722884429816101527578),(909,1058466323049701515),(910,139102919458976),(911,1089951383434608754),(912,1116972981198831736),(915,576519582283071502),(916,138548129792015),(917,16980312097),(918,544992185666773017),(919,9335142475223409205418),(920,231),(921,3416427),(922,65891770407783708416532502),(923,3481963),(924,1031424380426772503),(925,138554706501746),(926,1053941280395296874),(928,11806479223652350386217),(929,1693419988130259000),(930,136355885244595),(931,1121529913314828501),(932,455617247535904041732648722458),(933,9150639008432972570679),(934,3449203),(935,292766963208470545),(938,3473533),(940,9150688562879261024410),(942,3449209),(943,1288047087694594065),(944,6490985162157264901185089604812832),(945,130307833077937),(946,10551929453568162258970),(948,968376736571383955),(949,12765561280206010277919),(950,9298280542512233480297),(951,725149913113395248),(952,73148646149317537614151818),(953,1053944579265749130),(954,4722762847470307696671),(955,576527279736946744),(956,122408203798455938494070850),(959,86446830142526372316717082),(960,38688983926947801253593119),(961,1116992773347090489),(965,1666464917665529957),(977,684627416971264024),(983,108207347222540873015803968),(993,12322906983029065572432),(994,103367622207080622914215958),(1007,9298023770806375309376),(1008,6862913945332596793375),(1010,819735405792378934),(1012,58337533795945429102493754),(1014,864771402066083904),(1015,11693206324639258850398830625206598190873434079250),(1016,963869287847886934),(1018,981883686357368922),(1020,7822338331537795268742),(1022,576478346570022926),(1024,113648177664763678119362614),(1026,1139544308938301574),(1028,7969961801733610037384),(1030,1135006073687965820),(1032,4237315833064303522959802078134545244209348674),(1033,7505115550092362133623752429551632),(1035,4722848424660730306640),(1036,1540347077950373975),(1037,1121529913046376658),(1038,123615100291544634567647238),(1039,11806479223652350337056),(1040,122407096840658888262115334),(1042,626472924439766858985140256943),(1043,125358822785224),(1047,1837523629186359362),(1057,8080642294215360282803),(1066,103371201177185291808202822),(1070,8412584595705812050080),(1076,576509136654090262),(1077,563016481593032760),(1080,76473598085217881895428256),(1083,916151800548384033569820262430),(1084,981890281547448353),(1090,68727262240860),(1118,576491542320398358),(1119,86441553801713007995387935),(1120,196819561537571),(1121,125359158403281),(1122,1116971880478679089),(1123,931042135182645055383241498685),(1124,940945658153457411926331719760),(1125,2629919),(1126,576496490458251296),(1127,10551947470165694996502),(1128,576527280542253112),(1129,511805451490984385436834557390216818393122),(1130,1089987120515678387),(1131,55011438031267439006965786),(1132,247615514129584100224161562642),(1133,1693419988130259032),(1134,8486484160886587252763),(1135,4612231017761222754369),(1136,576517383058546710),(1137,576493741612089370),(1138,626472924439766858985140248747),(1139,3481959),(1140,4722884455657577693222),(1141,623996742166607659126263726214),(1142,11806208974138932191257),(1143,66528238952536),(1144,100617260548153),(1145,118760746262673),(1146,8929061901822569136274),(1147,3547423),(1148,3506304),(1149,8043645209530065223712),(1150,101167352135703),(1151,3440768),(1152,10551947470165694996494),(1153,1094477525801844870),(1154,3408000),(1155,12618090910408166268998),(1156,118211527385238),(1157,9003105606939157643476),(1158,1139544861848338603),(1159,995401079087382592),(1160,76473708765682324085145753),(1161,30226576990133590396829762),(1162,1121523864993988761),(1163,3473536),(1164,6973427756248078737435),(1165,7121285487298574753916),(1166,139100771729562),(1167,3408064),(1168,103912170848286),(1169,3481935),(1170,73450176591903855178334387),(1171,1292566082363932698),(1172,76171477310752275358351477),(1173,11437373169657520209951),(1174,576478346570055702),(1175,139103523545288),(1176,1666466560019808338),(1177,9150449853955188408377),(1178,931007081019862647212842876958),(1179,2596309379608474490982147517784086),(1180,16980418780),(1181,562985691509030944),(1182,3449175),(1183,911200040391350664291819601968),(1184,14765719705),(1185,3383639),(1186,9150548945242827260056),(1187,103366643802251),(1188,106114617548960),(1189,1139516820342284448),(1190,864721918002200606),(1191,3416445),(1192,73450877644756894451507345),(1193,1769685),(1194,26599578080260235488075790),(1195,8929174493463661822102),(1196,14315123807345938333762),(1197,1116971880478400527),(1198,9334921798841533825192),(1199,16309330098),(1200,1139516821147631770),(1201,824241204979908742),(1202,1139547611231699122),(1203,3383631),(1204,3416411),(1205,102816485294234),(1206,10552627581334896435214),(1207,183624683593798),(1208,1139547611231748312),(1209,139103522988177),(1210,2744607),(1211,247615514018863101733507317766),(1212,113648177682804466787369016),(1213,309517956149306867213540851746),(1214,1094498968694907027),(1215,9150269686871960772624),(1216,1612355193964904486),(1217,136903963369553),(1218,1094477525197996179),(1219,1053905541636317214),(1220,73148055839995283467288662),(1221,792356585258758943291015036960),(1222,1504261105521393678),(1223,916146359718112981084990226462),(1225,810742502202146831),(1226,16711983288),(1227,3481969),(1228,12618090917005437362198),(1229,1116994424628682904),(1230,1053962723422060682),(1231,2028466291749516060052333485178886),(1232,3506301),(1233,1135043453391888414),(1234,3416435),(1235,1121514516997619865),(1236,828762947891413043),(1237,139102919475354),(1238,1121530463070650568),(1239,13208413755560050876503),(1240,199027308986435),(1241,73148646153823890047664332),(1242,846853145309220564801958363154),(1243,864791192133902366),(1244,9335079442422691348680),(1245,1026919683100868776),(1246,1121502422705283232),(1247,235),(1248,9298280542513307295960),(1249,576510785049116686),(1250,11585073225236054728730),(1251,12765664862997775466522),(1252,139102986403949),(1253,68726658236496),(1254,134156727500975),(1255,174245343485126068015606209742873848848418),(1256,1139544860908855483),(1257,120960977158219),(1258,3383424),(1259,1711436585058926652),(1260,16644055070),(1261,1035946125889290374),(1262,13208985775934041415710),(1263,1094495120404332698),(1264,1657393389530382384),(1265,3449191),(1266,576524531696156754),(1267,129207314825421),(1268,100953939833753197487767566),(1269,1657393389530579024),(1270,125358889951436),(1271,1000285777286429109445917474850),(1272,136904500256972),(1273,73450656103665879947215002),(1274,1053963273782263891),(1275,125359158419656),(1276,1116976278525190177),(1277,14765596825),(1278,8634112159971199967296),(1279,136903694680169),(1280,136903694032953),(1281,1135035763588563019),(1282,124807120380038),(1283,13356577745121250598942),(1284,16980246681),(1285,9150638968851158327395),(1286,106115020226720),(1287,1292583126337929242),(1288,124526480584161724694462544),(1289,563016481593065532),(1290,74960522106096258303393944),(1291,9298280542513307254996),(1292,1094477526070509718),(1293,14497194144),(1294,1117010369090683032),(1295,123617277192009961460531234),(1296,1094477526070542490),(1297,869297544030929050),(1298,14765596832),(1299,139104060407869),(1300,9335169527061367455961),(1301,990912329109119178),(1302,1338782651207984607975840436797446),(1303,1094495120471548054),(1304,133605831188693),(1305,1094498968963555482),(1306,139104597270716),(1307,68726658187306),(1308,16617195862012035563948715911994793994),(1309,118211594494102),(1310,856755455886031752880361578527),(1311,8412584595705744941216),(1312,1026941675011047577),(1313,120960037953681),(1314,68726658039856),(1315,74960116007446329566691358),(1316,106115422896282),(1317,13355924648406880313355),(1318,576519582350270546),(1319,104580717454782197068726298),(1320,136903627784342),(1321,1053963273782313164),(1322,4722659249832853717009),(1323,576493741612023834),(1324,106115422879904),(1325,1630371791766306890),(1326,1396217593001820182),(1327,1089990971021205705),(1328,16926990841650492131713038),(1329,222849156487367542845105913871),(1330,106114214789273),(1331,3837283091039662768160),(1332,16980189344),(1333,125358889861273),(1334,134702725243050),(1335,139104932782288),(1336,1099011914909311159),(1337,130306826453197),(1338,74960116241692341310070841),(1339,73148498570861897797746822),(1340,12618090908207934595091),(1341,103371644061172647422779414),(1342,106115422945433),(1343,4722776342873476685846),(1344,8486529216131966361800),(1345,921139219441970303187357696050),(1346,14765719633),(1347,106115489857593),(1348,3514711),(1349,203417369329699),(1350,309512515282083774287235506198),(1351,1139544861848600785),(1352,16617195862012337758510131421869432850),(1353,1035948325248360595),(1354,569517102317698549896393785358),(1355,73148498552808464208625686),(1356,1094478076094898330),(1357,11806479192865622130720),(1358,118761685926023),(1359,14765654049),(1360,1135044011537080521),(1361,1035946675981140168),(1362,1135006073687965825),(1363,9187577553475574882504),(1364,136903963369680),(1365,12953460905),(1366,15906570445),(1367,139102919286954),(1368,116010826260627),(1369,101167352037399),(1370,1139547611231781084),(1371,1139544861982884040),(1372,1288047087694561297),(1373,8929061901823173116039),(1374,139104060244156),(1375,14497218593),(1376,9335169527061367455956),(1377,76171514204267911373545639),(1378,111829881547431942942285874),(1379,9298276039463033012434),(1380,968376736504135827),(1381,1121529912576630989),(1382,500916914189695693259441549689642331471906),(1383,1121502421899804825),(1384,133605831155925),(1385,1319041),(1386,133605831123122),(1387,12323397936960361390094),(1388,2028471242300489109506482273075206),(1389,14698610896),(1390,2028456387322249135360833805762570),(1391,1139544861848600780),(1392,9335142493917321765065),(1393,16242270322),(1395,13208985775941825642526),(1396,8929215044004330766538),(1397,1679505),(1398,1139547609620996304),(1399,76171477315281166639186055),(1400,111230362855973274602274864),(1401,12507189738243388162054),(1402,14497218705),(1403,1711489362825142332),(1404,14765654169),(1405,36573216146123571549315086),(1406,145657470096019569166547312004427082432546),(1407,7708107969703015840637737404694584),(1408,1049465171444301974),(1409,1139540462862344379),(1410,139104597278907),(1411,1053947875585507377),(1412,14295916688),(1413,1121529912375124149),(1414,282280555164973319511150526504),(1415,1089950282311802929),(1416,1121521665501135008),(1417,101167351095319),(1418,282270278373169389826809610246),(1419,8412701688746569187496),(1420,139101174341792),(1421,76473708765685620539818156),(1422,626472924476817994562544238760),(1423,576478346570055697),(1424,120960976511003),(1425,11806479192865622065184),(1426,1116998272918429726),(1427,113648177664733993184460830),(1428,824250001340702771),(1429,96718677800160054364004384),(1430,103366643630131),(1431,6490985157319089344654892337651744),(1432,79169199677470),(1433,8929070911222122463402),(1434,105562780344350),(1435,13873608934620693921833),(1436,8929206035155875692742),(1437,139104530170037),(1438,1000293334364091801536485982242),(1439,12618090910408166268950),(1440,7627107077052457967525339046019156),(1441,1139544311555875029),(1442,972895730301067417),(1443,1139544311555645621),(1444,1540287703315832914),(1445,11585037196439035527179),(1446,12618608874393092939858),(1447,106115489980561),(1448,1040449725516931207),(1449,118207567044679),(1450,1094503916765896843),(1451,1135043461982617789),(1452,1116976274834137118),(1453,1089975025887764626),(1454,8929066404872709161106),(1455,74961333740315296645193758),(1456,7969961829221534875678),(1457,9335115471767922434203),(1458,8043618185727237677083),(1459,125359023939744),(1460,136903627767968),(1461,1090000317138518221),(1462,10268844062),(1463,76473487368719694414119116),(1464,8929070911221921120426),(1465,30225396254380090508771338),(1466,1026919682631098536),(1467,12766200791903456444442),(1468,76473745663674070930456748),(1469,13577893614922834526312),(1470,9187568545176204550346),(1471,1103514961828012178),(1472,1139547609419415733),(1473,136904500183200),(1474,1139547610224918688),(1475,11693407051768969978620065752717767249644155453446),(1476,199027308847139),(1477,8634058116775201751104),(1478,12953493657),(1479,14765719745),(1480,1094478076094660755),(1481,213862125977699),(1482,869298644146520118),(1483,601707171482019217629267410998),(1484,1121529913046163637),(1485,13355960682153648021546),(1486,103366643761299),(1487,869296444452053046),(1488,174245343485108734435913276080810254221346),(1489,13651113095330338922551),(1490,8966144560948835467414),(1491,98416425255046),(1492,8966135548799832473746),(1493,38690238206452976042024991),(1495,1094498968963571890),(1497,73450582456316567458594962),(1498,8929066404873044705419),(1502,15369437304),(1504,11437499272096421175334),(1506,1139547611231699154),(1508,73450656243292862095245459),(1510,1089970077414260850),(1512,68915892971992665942253714),(1513,98967590600734),(1515,6936818041062713081990),(1516,864790096045736000),(1517,824256600088977543),(1518,1035945574924869696),(1521,995415378779332754),(1522,76473560948512811589664939),(1523,1139544861848338604),(1524,130307833036971),(1525,1089998668676251814),(1526,819751347838361654),(1527,833262149740863630),(1528,75264598406562216347639958),(1529,37783396502000237560561704),(1530,1657391190574424112),(1532,846779546028163215),(1533,968374537145409671),(1535,6899847980176555196550),(1538,1035927975692394550),(1540,247615514129579596624601300998),(1542,1121502421899878560),(1544,128651249950750),(1545,14765260889),(1547,788223404620783751),(1548,125358554357905),(1550,1558304301117038618),(1553,1139547610761617589),(1557,120960977617083),(1560,9150404799260976144438),(1564,13724936101522781741108),(1566,14295900304),(1568,1049465171511795922),(1570,9335151508263267696812),(1571,941344690761965702),(1572,106115557031966),(1573,65289927187896921448718471),(1574,76473745663672971553325268),(1575,1121502422503882782),(1576,9298276039463032750258),(1577,6936818041062713122950),(1578,7121262966551994310710),(1579,125359023718554),(1580,1026938926500774048),(1581,1026942225773961431),(1583,12214648886),(1584,15772074038),(1585,13208386729564038815782),(1586,224308023345251),(1587,1135033558256771143),(1589,136903225057464),(1590,106113677271070),(1591,1135043460975263849),(1592,1765440743427858438),(1593,1117025763930816617),(1594,1117021365884239977),(1597,1116991675178483832),(1599,1630361895557619754),(1600,126449676247070),(1601,968375087236792473),(1602,76171477315281164759933111),(1604,139104060399804),(1609,8412557571359201657000),(1610,1026919682631073959),(1612,133050571571281),(1614,9150404784419448447030),(1616,15705333935),(1617,9150548930945954291766),(1618,13872528070710125191224),(1619,1099011914909573335),(1620,1094495120471548039),(1621,120960977551547),(1622,8412557571358597644442),(1623,1094478076094898346),(1624,1094477526137757831),(1627,626472622319213121990771024044),(1628,1139544858761224364),(1630,968374535332282392),(1631,6494042137350181625995),(1633,247604330274300416515931127814),(1635,120410617364555),(1636,968375087236792467),(1639,9298280542513306992820),(1641,106114684625049),(1642,11437499272096421175318),(1643,1139513522210095258),(1646,810742502202212376),(1647,9150404794861318774800),(1648,8486484121854260568154),(1650,963853886832238615),(1651,963870386016215063),(1653,1035926881885814886),(1654,9150548940842096328848),(1655,11437373169657520111647),(1656,1094495120404390089),(1658,96718788228420168440864793),(1659,1819518574713471015),(1660,968367938397724810),(1661,16711983320),(1662,981868291314892833),(1663,1441187618913452080),(1664,1035911484024561697),(1665,869298093920878737),(1667,2434178864865468816027776591470626),(1668,6863017558368784269427),(1669,1324114368224616471),(1670,136904768684089),(1672,1914089222441812010),(1673,950361788171845811),(1677,125358822391953),(1678,15302074513),(1682,136905573802137),(1683,8966135553199758000274),(1684,1396207697397170198),(1685,1396207703839662130),(1686,1053921483749416976),(1693,792729753094307879),(1695,767576023550124882096065527823),(1703,125358822793361),(1704,136904499789969),(1705,1121521666105155729),(1710,1139536064883073169),(1713,111829881506892948957519927),(1717,931005871429762087546587136056),(1718,1139544861848379573),(1720,9150566947541339070491),(1721,9150454359204419666040),(1725,8486470663287348846742),(1730,1026935077941280921),(1734,13577366654731286274096),(1735,1504258906229186574),(1738,842273747645841542),(1741,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfac2e683b115f9 0x1af452285c10576 0x197c3748755132e 0x224193850908ba) (w 0x15ec20645cd8b2a 0x54240457b8dfe 0x27c21886770822 0x15ec2ec8a5b0986)) (q (w 0x201c37983ad0766 0x2a2437f88a110ea 0x26943aa873711f2 0x142422e8663120a) (w 0x79c2ca8089064e 0x15aa0f3c70310a2 0x79c1be83e90a4e 0x2243aa87370b7a))) (q (q (w 0x198c2ca89cf0dee 0x201c115818d10a2 0x272a0f3c8a10462 0x93c4e281e7105e) (w 0x17345d086f7139e 0x1a0c4508875100e 0x142422e86630cbe 0x22cc2ca8089064e)) (q (w 0x2eac3ed41e790a2 0x79e428866303ce 0x56c0ab807104e5 0xdf61a18cae80e3) (w 0xfca0e8c17103a1 0x26ec11c879b02ca 0x228c1128bef044e 0xa0c3ed8865010e)))) (q (q (q (w 0x8d41f94239856a 0x1f6c432808702ca 0xd4046808a8767 0xa241c683b30f36) (w 0x81c10481930bb6 0xad411c877303ea 0x39c5fd82b11432 0x3445180030362)) (q (w 0x22e3498890806b 0x71412a8baf0142 0xd840f2824504ea 0x1b7c185830906c6) (w 0x1a5c34a86d312d2 0x21c14988b71142 0x343ed853110ca 0x1104045408d9166))) (q (q (w 0x1b5c4ed86b50846 0x219404384d1006a 0x1b4459800d0fb6 0x2340ac8157017a) (w 0x1fba01ac7db0b92 0x1c1c1258251038a 0xd445b88e3119a 0x21c4508875100e)) (q (w 0x22cc00687db10ca 0x22e0e8895a806b 0x26ac563408d9146 0x45c44884411466) (w 0x34743cd40a1821a 0x1e6c2c984d48327 0x265c28181d10cae 0x228c04681590d36))))) (q (q (q (q (w 0x22ec19087db010e 0xd40068865064e 0xd63ed85310142 0x23c1a780651889) (w 0x140c28f8aeb1832 0x105411a8a4480cb 0x227c6a88b830f32 0x138c2128a4c811b)) (q (w 0x5c458788628143 0x31c470420782e6 0xcdc05b83168413 0x147452189f08473) (w 0xc2e4de885c8513 0x133a1a7c321150d 0x1ad4088892d0136 0xc0412b43b391f2))) (q (q (w 0xa6c021827f0026 0x25b43b280f501ee 0x21cc47b868d0d96 0x1f6441d80d700c2) (w 0x3d62d888228027 0x1682009c49d0025 0xc0414d40f787da 0x197c36580c5125a)) (q (w 0x89c65f8b7a84ff 0x31cc4ea88cd0e7e 0xa9c190808710c6 0xc7c18e800d004a) (w 0x208c0f785b1176a 0x2ffa153c0610246 0xfb6153871f014e 0x10c604389610e75)))) (q (q (q (w 0x53c1a185951171 0x2b8c458826d111e 0x208c62983ed03c6 0x2e9c38f80a70862) (w 0x1c043cc42a7854e 0x2f41bf43ed9046 0xfb4218c0610fb2 0x23941748b7087db)) (q (w 0x1cec19c8667116e 0x2b8c411800d07da 0xa1c0108b1a87db 0xc740f6890d16fe) (w 0x6bc45b42878636 0x33d45e682cd1076 0xc8419e83410e0e 0x1e644b987bb050e))) (q (q (w 0xc411889f06fe 0x4344ea86df000a 0x218c3ec80bd125a 0x2b8c15383ed010e) (w 0x37c3dd428780c2 0xd0615f82cd1076 0x1db22b5c16d0119 0x26745be89eb086e)) (q (w 0x223c1e584050ee2 0x1cfc44f814f0b02 0x22c445c859513aa 0x2d74010831e880b) (w 0x14001840503c6 0x43448f87330ffa 0x2f41f68087125a 0x18457182a70fb2)))))) (q (q (q (q (q (w 0x116c4174021850e 0x1c144e588df0dee 0x24fc639881f0682 0x16c42ca8021116e) (w 0x1b7c39f82871172 0xfb4043886313aa 0x200c57188b1054e 0x184411889d10e6)) (q (w 0xa1e2d788b08043 0x192153c2e70559 0x1cba1a0c89f040e 0x1e621f6c1ed0322) (w 0x2b8c1f982350682 0x102a1a0c3210cd6 0x892202c42b019e 0x9f4383440b83c6))) (q (q (w 0x15ee37b8a1f0a12 0x25042d0c89f0371 0xfcc15e87bb0976 0xd540968087116e) (w 0xd1c55e45bd80c2 0x8dc5e68a451172 0x1d8c2de88630476 0x10544588823044e)) (q (w 0x19ae030837e868f 0x3034249834b116d 0x252c4978bcd0a3a 0x283407a88ab113e) (w 0x1a264118373056a 0x129c3dd80cb1101 0x124c38288b7159e 0xdcc15a80f51156)))) (q (q (q (w 0x2bdc28e40cb8e76 0x1cec4ea87670196 0xdc419086891172 0x32e1a388b102e6) (w 0x1e621a3c5a10a39 0x27ac11a8c731aa6 0x105407a889f148a 0x218c45883470d13)) (q (w 0x32c04389d50e7e 0x31cc30d8776868f 0x3d425884b3116e 0x16f2259c493010e) (w 0x16f660c8799046a 0x22e4497851d0966 0x218c149889f068e 0x227c2de43478196))) (q (q (w 0x5c40658863187a 0x12ec3dd40cb868e 0xfcc09682bd116e 0xd1e1aa808700c2) (w 0x12ce065889f104d 0x199c45b84a7152d 0x1eec3cc80c50cd6 0x1840bc817b0fb2)) (q (w 0x168428f84b301ea 0x81c1a345bd8196 0x168428f85bd10c6 0x22da065c0cb0966) (w 0x5c404688810026 0x1c1c1a088b903a2 0x227c2c287bb057a 0x32c458829300c2))))) (q (q (q (q (w 0x140c4fd40138cbe 0x22dc3dd856b1172 0x8d41f9812d057a 0x22c403080130f32) (w 0x31433540138196 0x124c47987990fb2 0x3d445582c30696 0x23600988630196)) (q (w 0x22da1a3c1791b09 0x218c1a387bb011a 0x227c06583810026 0x2344f886b8811b) (w 0x32c00988630702 0x2a84639408d913e 0x22e404684151396 0x23606588b101ea))) (q (q (w 0x22ac44787c31311 0x10c448444b381ea 0xe0445884b316de 0x23447c86ff0706) (w 0x1e641da83bd082a 0x1e621dec0cb083e 0x5ec1ce87d90cd6 0xa4c28c851f094a)) (q (w 0x4c43183bd068e 0x140c44f80cb0702 0x29a45698013811a 0x2b8c06580130e76) (w 0x22dc39687ba8027 0x22ac44f89f114d6 0x20ec006886301ea 0x2af2046c4930026)))) (q (q (q (w 0xad4190859318d6 0x1841f988cd0b8a 0x275439f841510c6 0x4c41d800d010e) (w 0x306425880c88197 0x227c06582350f32 0x20ec006886301ea 0xd0438340cb8026)) (q (w 0x25cc3dd82cd0683 0x32c45b8c7316f6 0x1cfc4318061113e 0x20ec006808713aa) (w 0xd02065c0f50026 0x34431808700c2 0x1eea1a0c0131076 0x157c1668b7b12e6))) (q (q (w 0x218c07a88ab113e 0xef6009883b001a 0x103444783cb16f9 0x129c44083970f86) (w 0x22c407a88ab113e 0x12ca218c8230b5e 0x18e449784ef0772 0x16bc45884310a32)) (q (w 0xad41de88b701d6 0x32c411889f0682 0x23e437f89d50e7e 0x4c41d800d010e) (w 0xf6606583d881d7 0x8a444082090fb1 0x25cc1c088b70f76 0xd0464c808d077a))))))) (q (q (q (q (q (q (w 0x275439f80cb113e 0x4c41d800d010e 0x124c07580f51156 0x12d43dd40cb87b2) (w 0x1c1411a82cd0f32 0x218c44f88b7127e 0x275439f84930196 0x20ec006808701ea)) (q (w 0x17fc28440eb8026 0x15ec1ab875713ae 0x218c030889d1006 0x27543b380cb1172) (w 0x4c41d800d010e 0x842858cce8413 0x24ec2e0884f0aba 0xad416282c90412))) (q (q (w 0x275439f886300c2 0x4c41d800d010e 0x187406588b90b2a 0x8410383648043) (w 0x22c407584bb0f76 0x1844ea8ae30dbe 0x20ec0068863010e 0x1682010c51f0026)) (q (w 0x86010808d0702 0x275439f8689050d 0x3443180871046 0x32c45c80131076) (w 0x165457840218042 0xad42d788b1127e 0x218c030882307e6 0x1cfc01080cb1172)))) (q (q (q (w 0x3404380f513aa 0x1472030c0131076 0x8457a408d89e2 0x218c03082350f32) (w 0x353c009883b001a 0x8403082350f32 0x4c41d800d10c6 0x58455c4013913e)) (q (w 0x1864ba898c8043 0xc72065c3cb0609 0xf2c0f184db08d2 0x3ae2ca8a5b0afe) (w 0x1e9207ac00d0231 0x16c43d242078b5e 0xa1e0e8877a8413 0x1eaa1a0c5f10a11))) (q (q (w 0x329c37b805b1486 0x17ec3bd86f317ea 0x106439f827d0bde 0x27543bb88ef0836) (w 0x1eb43d085951396 0x27b41f284930f66 0x81c29887b90f6a 0x129c3de855f0cce)) (q (w 0x24921dec2090f6e 0x19542f185e50232 0x17bc4774119801a 0x1ef4249811907b3) (w 0x82429887b7094e 0x12943da892f040e 0x1dea08cc3bd0f7e 0x275439f85a515d6))))) (q (q (q (q (w 0x1ed44f681190f56 0x129c3de855f0cce 0x1dba08cc2090f6e 0xc843d5851f0dee) (w 0x2f9c4e885130de6 0x1efc1c9892f080e 0x17bc2f885f30b86 0x1ddc47789e304fa)) (q (w 0x1ecc3d687a111fe 0x27b41f284a50926 0x1ef42af86670f6a 0x4640098527094e) (w 0x81c3dc82090f6e 0x16640f2857e877b 0x170c1c986f30cf6 0x9f423685f30e6e))) (q (q (w 0x1ddc477891713c6 0x149c1de87a911fe 0x199c2af81190026 0x124c3d987ad0f42) (w 0x1ee43da89ed07ca 0x1ef410487b7040e 0x2b42c44119894e 0x8541e48970815b)) (q (w 0xef667889f68413 0xd8c1e4c235050d 0x1eac04387b506c7 0x171c2818a84880f) (w 0x1eac043811906ae 0x18e42ae83630863 0x1eac08c87b5056a 0x21c4ea873f0dbe)))) (q (q (q (w 0x1ed41e483f286c7 0x1c21e4c7ab010e 0x1edc0e8877b0dd6 0x10c4192855f0cea) (w 0x186c16382cb080e 0xf2415a83630f7a 0x1ed43d987ad0f42 0x1cfc36f879f0f56)) (q (w 0x21c32f88f713aa 0x24ea038c1190e56 0xa1c1b1c23502ca 0x1eac3da80710f7e) (w 0xd742e340718f3e 0x1c43d443c98c4a 0xc9c34e8a9a80e3 0x10c64df87b8880f))) (q (q (w 0xb72234c4f100b5 0x1ccc21884b38a4e 0x4c34287b7123e 0x1efc27887b108d2) (w 0x1eda234c5030f6a 0x2b7a285c55f0b5a 0x16c42d785a708c6 0x1ed460c841d09a2)) (q (w 0x107608c84690a32 0x27220a0c2350281 0x1dec20a81410686 0x1eac043841d0a32) (w 0x1c608c807108d2 0xa1c11a8a450861 0x1c43df87ab0f6a 0x11a408c8519082a)))))) (q (q (q (q (q (w 0x171c28587b880e3 0x1efa0a0c667148a 0x157c20d89cb05be 0x1c426885b10f6e) (w 0x81e3de82070f72 0x1cfc50985550281 0x16c3df89d50026 0x27dc270892f082a)) (q (w 0x5ec479851d0a42 0x1c433381190f6a 0x504103877a8283 0x126c4ae41418f7a) (w 0xce418580e91632 0x1c408c87b502e6 0x5cc03842078282 0xc2e1de805a850f))) (q (q (w 0xf74175824119b9 0x286c074830b059e 0x4643da82870a42 0x506103814100e2) (w 0x9060398ad71571 0x197c47c88f70dfe 0x57c10387bf0cc6 0x5ec3bd8519082a)) (q (w 0x4640a0851d0f3e 0xc2c5c7414180e2 0x81e03881190f6a 0xa1e0388119171d) (w 0xfdc1ee8ae10841 0x81c14381d1059f 0x1c43da820f0f6a 0x128c1578530850f)))) (q (q (q (w 0x34104860516f2 0x4644a942099616 0x24246958bea855f 0x1e7a1dec3b5077e) (w 0x286c0af83bf8482 0x30643bd83bd0842 0x23dc36586ff055e 0x4c127865f11f2)) (q (w 0x5043d481190f6a 0x1e9c14387bd0cce 0xabe20a8071001a 0x57c0bd83bf0ef5) (w 0x23e428e88f70dfe 0x1ed4157830b0cbe 0xa1c3de86670232 0x1efa157c41500e2))) (q (q (w 0x297c21184ef0cde 0x93c3da8a810b4e 0x23fc3a687a90026 0x343d38141040e) (w 0xabc14387bd0cce 0x5cc03881190a3a 0x46403886b900e2 0x5065d780128233)) (q (w 0x19a103ccb717cd 0x5543c2428793b2 0x1ec2308a611862 0x240c1ce850f152a) (w 0xc640868055048a 0x274036822117f2 0xe8a02ac5b102be 0x2c0c01885ab0702))))) (q (q (q (q (w 0xc541dd8277031e 0x5565a3895d0672 0x143c5308c3112a9 0x1cc3c24221813a) (w 0x199c6528d9a84ef 0x2a243ad848112b6 0x9dc49586c90d86 0xe740af809d0442)) (q (w 0xa1c3ea4221801a 0xe8c31882210fb6 0x9144818031071e 0xad4076815512c2) (w 0x18ec48d800d06e2 0x73c5f386050bde 0xdb45a3895d03b6 0x15411281ef0672))) (q (q (w 0x2f9c4ae8605039e 0xdb415a863b1236 0x2d1c19c85af06e2 0x15600685b10a6a) (w 0x5562ee83311789 0x288c0aa81791335 0x3429a805503da 0x15619c837106da)) (q (w 0x257436c860d17c9 0xce402a823b046e 0x55619c8cb880ab 0x25740aa821b14d9) (w 0x7c410341558476 0x5541b688251666 0x55602a8339001a 0x1540aa81ed0e5d)))) (q (q (q (w 0x224202ac4d1001a 0x120c21487b1093a 0x8c01e41558902 0xf62448107076e) (w 0x4a083c0c50231 0x357414441cf8bda 0x35b20f7c17b170a 0x35c04e42218c1a)) (q (w 0x13442d782de850f 0x41c67242af810e 0xcc62508b80820f 0xbc21dbc0731b1d) (w 0x21c26883731292 0xef60438173055e 0x8dc55282f10aa1 0x21c1de823b055e))) (q (q (w 0x1c9c448408789a2 0x1d6211bc0871166 0x8da157cca71086 0x22e2d788a30116) (w 0x22c20d81d10f35 0x22e29a88a3055e 0x1ff420c84171471 0x22441e888170f02)) (q (w 0xe5c45988071142 0x108c2794237810e 0x2abc0438ac711f2 0x35c1cb82371466) (w 0xc7c456808b1106 0xc74510883d12d6 0x1f6c2d78535007e 0x22e1198d72807f)))))))) (q (q (q (q (q (q (q (w 0x22c43281650325 0x22e3ed815f1146 0x22c4fc833710c9 0x24da01fc31d007e) (w 0x31419b88650c36 0x20f43ed83210f7a 0x34fc3fe408b810e 0x64e043865f0d96)) (q (w 0x89c112807b1189 0x2f406b88830432 0x21c46682270326 0x22c41e87db0642) (w 0x288418e831f048a 0x1e6c60b8c7a8117 0x21940458165067e 0xcdc3ed831d12d6))) (q (q (w 0xc7c01f8903063a 0x245c39b84b2807f 0x16bc459408b810e 0xd0c44888bb0116) (w 0xfc4568013063a 0x275c26e8a5a8117 0x176421189ab1176 0x245c3a687670e6e)) (q (w 0x22cc29388ff13aa 0xc74190808b0b5e 0xfc00988ad048a 0x18f44f2403f810e) (w 0x245c39b857d149a 0xc7a045c08707a2 0x2b444a9403f807e 0x334c3de4193958e)))) (q (q (q (w 0x8de4c280128433 0x5940b0821910c9 0x218210cc79b0fb6 0x2532157c8670682) (w 0x2c94178c7cb1662 0xefe1e88a3c877b 0xb1c165897b0c3d 0x1bcc37b808706be)) (q (w 0xf7611f8ace86bf 0x105e3ca816510bd 0x1f2c3ee86bd0f91 0x840398060883b) (w 0x10c604388f880c3 0x118604384bd0b8d 0x11a63be81630ef5 0x11a40b381650f3d))) (q (q (w 0x235c3868b6482cf 0x11a604388f90d02 0x102147c087051d 0x17c44f24041810e) (w 0xc2224dc0870852 0x103a251c117064e 0xe44604899f00ea 0x44420243918732)) (q (w 0x12f62e1884a880b 0x7aa26ec8d9081d 0x142e0e2824f056e 0x308c02a85a30661) (w 0xcc6175819d0c22 0x9c2220c4410025 0x97400942718b92 0x986130801284bb))))) (q (q (q (q (w 0x4a287c5e50025 0x179c00945518bc6 0x15ae2f580128aab 0x4a2d0c5c90c2d) (w 0x178400945bd9206 0xd9604383648b8b 0x113a137c5c904dd 0x1814009444f8b92)) (q (w 0x178e30580128bc3 0x18a22f2c0870c4d 0x21c31145e7810e 0x17b604386248bd7) (w 0x4a21cc4390025 0x111c009443d887a 0x11162228012888f 0x16fa2efc5df0025))) (q (q (w 0x21c32345bf810e 0x170604385c08bff 0x1912302c0870c85 0x994009460b810e) (w 0x181e303801284cb 0xd82134c2690025 0x21c2e34361810e 0x183604387fc8b8f)) (q (w 0x285a30bc9df0025 0x28cc009461f8b92 0x189656380128c47 0x4a313c0871179) (w 0x21c3ba4629956a 0x13ee27d80128c63 0x2b0231ecacb0025 0x172459c46438b92)))) (q (q (q (w 0x191e5a180128c8b 0x2342331c08713a9 0x3bc0094667810e 0x197e043865e81df) (w 0x2412335c08711fd 0x21c48b4689810e 0x1a760438a4c8d1b 0x4a35cc0871681)) (q (w 0x2b5400946bd9462 0x1b26043892c8d87 0x26ca375c0871021 0x1724574471f8b92) (w 0x1cb62e48aa08e4f 0x4a39dc5c914bd 0x17245b547599216 0x18b6043862c8ec7))) (q (q (w 0x4a3b6c5c91451 0x2ecc009476f95a2 0x1dd62e488f48ee7 0x2ed23c0cb990025) (w 0x2e5c00947998b92 0x1eb62e489c08f4b 0x23a23ddcbf10025 0x2e4400947c3810e)) (q (w 0x1ff604389e48fb3 0x4a34fc69f0025 0x2734009480392ca 0x208e64280129023) (w 0x4a412cc510025 0x329c009483b9952 0x213e65880129087 0x4a431c5c91251)))))) (q (q (q (q (q (w 0x32bc009487394e2 0x22062e48b1a90eb 0x4a30ac5c90c29 0x21c471488f9752) (w 0x155e2ab8012913b 0x4a44fccf10025 0x21c4e148ab974a 0x22de2e489109163)) (q (w 0x2332368c0870da1 0x177400948b9810e 0x22f669380128bbb 0x2b0a300c0870c01) (w 0x21c58f48c58b92 0x23460438a46919b 0xdfa46cc08714ad 0x21c6b5437f810e))) (q (q (w 0x1c66043871891c7 0x4a382c5c90e09 0x21c3bb452f8a5e 0x1f62e4807c8eef) (w 0x1b5a3a3c7470025 0x21c53f46d7810e 0x6d62e481b491cb 0x255a1b5c5c906d5)) (q (w 0x172453b48e98b92 0x1b9e373801291eb 0x144a475c8eb0025 0x2f2400945138b92) (w 0xeee1dd801291f3 0x262a02dc05b0025 0x1b1c00948ff810e 0x6de0db80128d8f)))) (q (q (q (w 0x4a10ec21d0025 0x17245ad490393e6 0x10262048012920b 0x1cd2098c0870261) (w 0x21c3f04735810e 0x1bee04386fa8fc3 0x4a485c0871599 0x17243b849119442)) (q (w 0x245e2e48b6e8ee3 0x7721f9c08707e5 0x313400941dd8b92 0x17a62f480129237) (w 0x2dfa492cbc50025 0x254400949298b92 0x1fbe04387ee925b 0x25237cc0870df1))) (q (q (w 0x21c0e34095810e 0x7fe04381fe838f 0x1b6a470c08711c1 0x21c1eb46db810e) (w 0x160e043858287af 0x53a497ca990025 0x1724385414f810e 0x205e04388168e17)) (q (w 0x4d22d4c5c90b51 0x21c4344135810e 0x175e2e485d690d3 0x74a3a4c0870e91) (w 0x21c1d441d38b92 0x186604386188753 0x21c249bc5c916b9 0x172435b48718b92))))) (q (q (q (q (w 0xf0e2e483c28d6f 0x1a620b7c16f0025 0x21c09f4699810e 0x24fe0438a54827f) (w 0xb24a0c95f0025 0x21c0b4402d8b92 0xe7e1cf801282d3 0x4a397c5c90e5d)) (q (w 0x172426f481b9036 0x6ce04381b289bf 0x158a46bc08711ad 0x201400945638b92) (w 0x62e0c58012900b 0x4a4a6cb3b0025 0xc340094951963a 0x1c1e0438706861b))) (q (q (w 0x1352033c08700cd 0x21c59344d5810e 0x18fe043863e92af 0x4a059c0870165) (w 0x25f4009495f96aa 0x11262e4844892cb 0x1b123b0c0870ec1 0xdf400946c5810e)) (q (w 0x99e133801286fb 0x173236cc6d90025 0xd400945cd810e 0x17240438026806b) (w 0x1e2e2e4878a804f 0x24d24b6c5c91575 0x21c57f4935810e 0x85610a801292e3)))) (q (q (q (w 0x4a351c6a30025 0x21c5c34975945e 0x23562e488d492f7 0x273a4becaef0025) (w 0x19840094985810e 0x7ce0f980128cc3 0x9fa050c0870141 0x21c1d9427f810e)) (q (w 0xfb62e483ec8767 0x1a122bdc0870af5 0x21c05646858b92 0xf2604383c8815b) (w 0x4a043c087080d 0x1724167430b8616 0x8261048012859f 0x4a103c5c9040d))) (q (q (w 0x64c00942218442 0x64e66f87888027 0x113a203c6ab0969 0x2e6c42c45c99612) (w 0x1f645eb46ab90be 0x262633187668fb3 0x1c1a4c5c5f10bd9 0x110c4ce4991857a)) (q (w 0x1e0e3c183f29337 0x26ce34685271a21 0x1cdc0a78ce10afd 0x53c41c49bd8d1a) (w 0x21343e1884a9383 0x27160bc81069387 0x19924e4c55f18c5 0x93c0e94665832a))))))) (q (q (q (q (q (q (w 0x93c31349cd9056 0x274603b815c939f 0x3012393ca2b0e4d 0x12ec1ce49d58b5a) (w 0x9cc03a815c93b3 0xe64213895906f2 0x1a04434847f075a 0x15ba1bcc4311512)) (q (w 0x1f1c575878504ee 0x5a45c949df8dfe 0x92c16886cf0d9a 0x11ec1cb866f0ffa) (w 0x29f4414837913be 0x20b43f1883306aa 0x1d9c15a84310f8e 0x17ac0e5866b0e9a))) (q (q (w 0x21ac2f886630eb6 0x12a404e80f10926 0x5a641a8a6b07ca 0x19b41398b4b0a51) (w 0x167c33a42d18d4e 0xb46193860505a2 0x1a94294832f0681 0xb4412986bf0dde)) (q (w 0x11ec33787fd0a96 0x1d9c41687e31066 0x197c341866b0e9a 0x198c3ad85eb0396) (w 0x124c43582c70be2 0x1422129c0cf01aa 0x30ac41c8829064e 0x215423e87630846)))) (q (q (q (w 0x287c50942d1813a 0x11fc21386f31226 0xb441d68253167e 0x6e41f281691056) (w 0x12a425c8a6b013a 0x20d441687e31066 0x72c2188a890f8e 0x17c4331875b0bd6)) (q (w 0x18120b4c49310d6 0x28e2f886f50146 0x2e541b9823b101d 0x5a430d817306de) (w 0x124c30e886b056a 0x14cc010878482d3 0x339c3d384310d02 0x20f425384b70976))) (q (q (w 0x863e3883502d2 0x14cc3e382770c19 0x1e140b084b7106a 0x129c25b853319ce) (w 0x5a63d387c7106a 0x20ac438834d1469 0x43436484e902be 0x2cfc211883109b2)) (q (w 0x10c43408a890996 0x124c41a809d19ce 0x20f43d385030f8e 0x94e010883f02d2) (w 0x5cc415861b00ad 0x140c24985130a3e 0x1e140b08169107a 0x20fc41a825303a2))))) (q (q (q (q (w 0x5a63d387c70042 0x105437f898d1061 0x10c445b883904ee 0x5b435b89731412) (w 0x8441f81690976 0x19aa010c8350f8e 0x94e59f8169927a 0x294c1c6849f0315)) (q (w 0x87444f844107e2 0xde65a7880e85a3 0x195223dc83512e5 0x20ac575834d011e) (w 0x11ec3d387c702c6 0x23e281815f106a 0xdbc53580ff07f5 0x5841a687a70a3a))) (q (q (w 0x57c41a87c70dfa 0x23e04787850a06 0x20da23dc233101d 0x26fc41c447d8b5a) (w 0x33fc33186de893f 0x1a9641a8d1c8a27 0x6e405c80fd05e9 0x11ec5ca403b8076)) (q (w 0xbd60af80fd86de 0xd240a480691481 0x57c41a82f5173e 0x1b6a034c6a50dfa) (w 0x1bf20a4c59507a2 0x16cc40742f58d4a 0xf04085847b973e 0x1a9417a815f0842)))) (q (q (q (w 0x1a41fb88351186 0x42c28083468217 0x1a641a806905ea 0x147409d847b06dd) (w 0x1a435286fd02be 0x42c07f80fc8217 0x1a4352815f0dfa 0x186c1a58c5e80d3)) (q (w 0x354441e849300d2 0xe4207ec83502be 0x24b441883bf09ca 0x120441b852f1072) (w 0x1f1c1ce84cb11c2 0x10c437f8a890d6a 0x23c41f87e31066 0x8424980690f4e))) (q (q (w 0x306422f8467082a 0x2740af8d51107a 0x2a7c07e883503a2 0x1e9c0b187c6811f) (w 0x285207ec82b00d2 0x3f462a8091027a 0x6e446184b7078a 0x1a40af8835011e)) (q (w 0x1e140b087c6811f 0x23c03487a70123 0x6e420f8090811f 0x57c41a851d0a42) (w 0x23e04780690f4e 0xde2048c4230aa1 0x5844158785068a 0x1e9c04787c702c6)))))) (q (q (q (q (q (w 0x186c04a406980d2 0x45441487011056 0x12741ff88cf09a2 0x1f8c41980f1018e) (w 0x23e41e8069105a 0x186a04ac1711a35 0x20dc400855f1422 0x1cc4331875b107a)) (q (w 0x354468e8ca3082a 0x3f641a81d102e2 0x1b7c3d3808f0f8d 0x10c434086630d16) (w 0x3fe1ce860c811f 0x13c4418808f0139 0x7446a880fd0a3e 0x23e41a81711a3a))) (q (q (w 0x20fc07ec3270e0d 0x1f1a085c82900d2 0x275404e806912aa 0x87209dc493013a) (w 0x4ec4f6813d87b6 0x197a09dc021106a 0x4340ac82f591ee 0x20d44f6844105f6)) (q (w 0x27d21a3c02100d2 0x27425f8afb0702 0x1e9c09d81b7068e 0x1f1c01084f1107a) (w 0x1bfc20d89e88277 0x23c3c28c610862 0x23c3c2813b1062 0x4ec03987c68277)))) (q (q (q (w 0x11f209dc08f0f0a 0x27a20dbc9e9027e 0x19121a3c8370b5a 0x106c208809d071e) (w 0x13c427e8277076e 0x1f1c047851d0f0a 0x23c3c243798042 0x268437f83788723)) (q (w 0x16543394379906e 0xcbc2d788390ada 0xb24162880f0cd2 0x1e1411a836306ca) (w 0x5b40b8882b0f4e 0x1b7c39b837902e6 0x20cc41f86630d1a 0x171a164c7c700d2))) (q (q (w 0xfcc39f82b513fe 0x105411a86630f06 0x14643c2882b02da 0x140c2dc8b8f0a3a) (w 0xb2601080690592 0x174c2ec82791459 0x131c41087230a52 0x103c04b8115003a)) (q (w 0x1d7c2b780b3131a 0x1f8c3c282771572 0x1bfc3408069105a 0x106c335874d0862) (w 0x1f1c418808f0f0a 0x146200ec2c90a92 0x9e600e84f10042 0x9dc3af8b21081d))))) (q (q (q (q (w 0x13c43e380690f0a 0x10c404786ff0d02 0x7613c8415003a 0x9e634a89670481) (w 0x2aa4190839d0e9d 0xb2628185dd1412 0x20c420784f113a5 0x1b7c086811712ce)) (q (w 0x1a41938b23127e 0xde611a841b0f8e 0x18a416483f913e1 0xde441f8503042a) (w 0x1e1400e87c7106a 0x4fc62f42c9811e 0x1e1428e84a7013a 0x9dc164882b02e6))) (q (q (w 0x20c2164c7c7011e 0x9dc16484f10166 0x23c41487c700d2 0xde6278805a8593) (w 0x9da1dfc22b04a9 0x1a448083c5811e 0xe421ffc8290f8e 0x110426c810d0ebe)) (q (w 0x13c43e38069013a 0xf143e34391803a 0xb1c1158674878b 0x9cc085893b0596) (w 0xf140ad815901aa 0x20cc1ff88310722 0x1f1c034882d0fc6 0x18ec164883d1052)))) (q (q (q (w 0x4ea085c2f51056 0x741bc8b8f0952 0x43462b42f58592 0x2741c8c8cd08d2) (w 0x23c3c2827705ea 0x1a441a810b02e6 0x168c535410b8f8e 0x2e3c16f8a150cae)) (q (w 0xb7e2818173069a 0x1e1403488350721 0xbd63e3808f04ee 0xbd40b6839d06fd) (w 0x23c3c2806908e6 0x8d447f42f58f8e 0x20c448086950dbe 0x1a409d851905a2))) (q (q (w 0x23c13b87851052 0x253416f882b0f8e 0x42c41f801d0a06 0xbd404e88350592) (w 0xb460b685768593 0x140c17a809d0592 0x195a085c10b107e 0xb261a18a0907f2)) (q (w 0x1e1428f8415036d 0x1f1c13b84a9013a 0x2d9c418868d1246 0x23c28e810b106a) (w 0xa3c4918346836f 0xde420d809d0d1a 0x1e143e381b704ee 0x20d45b38831011e))))))))) (q (q (q (q (q (q (q (q (w 0x3fa0dbc01d0216 0x9dc28e80ff86f2 0x23c3e380690276 0x3fa147c1b7003a) (w 0x743e3806904ee 0x20e46c7847c81ff 0x106c34d80611246 0x2741ce8ab900e6)) (q (w 0xa3c07f851d094e 0x23c3c287c700d2 0x42c41a8b671062 0x1b7a030c1b70f4e) (w 0xe7409740ff84f2 0x30ac1e58441081e 0x3fc0e3412f9956 0x2c142f0813b11fe))) (q (q (w 0x5b400e810b00d2 0x1840b9882b046a 0x1e1420d87c704ee 0x3fc47f41b7811e) (w 0x5b43e380690276 0x1840b9882b046a 0x4ee04787850836 0x1cfc1b28a010a21)) (q (w 0x4ec25382790dbe 0x20ac11a87c700d2 0x1e1420d806102e6 0x52424f413b811e) (w 0x4bc41881b7107e 0x8d4085801d00d2 0x1f1c13b81731056 0x5b404787850836)))) (q (q (q (w 0x145c019401d80c2 0x7434d81b90a2a 0x9dc09d839d1572 0x1840b9816d1056) (w 0x1a441a808f0f0a 0xcdc186401d8f8e 0x186281865a8067 0xa62047c7071081)) (q (w 0x197a085c29b1a16 0x2a4455412f8d96 0x2a63b981410776 0x110417d883513d9) (w 0x18ac0318b108277 0x227c09d84ef0c4a 0x188c26c82fb071a 0x50413484410aae))) (q (q (w 0x18e41a85310152 0x13b45398b6305f5 0x110425389ed0c4a 0x30aa09dc76f0282) (w 0x6de41a80a90882 0x10243f2871b00c5 0x22ac17d84a11076 0x2a40a082690882)) (q (w 0x4ec41d4063906a 0x20d4054812b0f4a 0x18c27786248277 0x6dc09d84410d7a) (w 0x18c29a880e80c7 0x4ee1d8839480c7 0xdb20dbc2bf06c1 0xd0440641c78506))))) (q (q (q (q (w 0xa0e157886484f3 0x2222147c98913ad 0x13bc49c425384a6 0x126415c81cc8533) (w 0x14dc4778743092a 0x1d742af886d0fee 0x1a344cb8689129e 0x73633589e30582)) (q (w 0x1a7215cc5951365 0x16bc44d893909c2 0xc9c03088a68583 0x1862a285470642) (w 0x212216fc5031271 0x250c4678b3f10e6 0xbd62a385410d2a 0x184424825310e5))) (q (q (w 0x31c17a86df06c2 0x124c15a87f102c6 0x33ec4ca85870f6a 0x2f642a3854105b2) (w 0x66c0cb8bd31112 0x149c24d4253833a 0x16bc160889b101a 0x10a40cd8197033a)) (q (w 0x13442a0854710e6 0x33ac12988a31112 0x65c0ce819b0fe2 0x16bc349889a8583) (w 0x2124344896909a2 0x6740cd87f10852 0x5b40a142d9832e 0x29409880af09c2)))) (q (q (q (w 0x15ac3da84230896 0x1a04122808309d2 0x45c218889d05b2 0x1fc4160884900c2) (w 0x2f641c585470a82 0x65c0cd8bd31112 0x91428740a5833a 0x151c2a0889d0287)) (q (w 0x9e444d42c1822e 0x212403089bf05be 0x66c0ce819717b2 0x2f6403088a30582) (w 0x21240cd819d032e 0xb061a0889a84f3 0x94c5e982791111 0x9e60ce81970336))) (q (q (w 0x12a42f382cd0f69 0x170c1c786450926 0x157c4df889b0a4e 0x94c4518bd90716) (w 0x19ac4f1875d014a 0x15042a3827910e6 0x6740cb819b19d6 0x1c4c39c40a58e62)) (q (w 0x161c53a829d017a 0x66c0ce819717b2 0x265453a4253906a 0x66c0cb819d056a) (w 0xbdc25d8cfa84f3 0xb663988896853b 0xe3c33589e31302 0x4bc677887b04a6)))))) (q (q (q (q (q (w 0x6740cb8bd904f2 0x20d414e88a30336 0xe5c675412f814a 0x10a4241838f0ab6) (w 0x66c0cb8541033a 0x1d6449e81a10a86 0x22241c585470a82 0x6740cd87f101ae)) (q (w 0x29441a866b032e 0x16c28e412f825e 0x12a417ac16d04a7 0x4be052812f0e72) (w 0x150409781430535 0x65c5ec82790a8e 0x29441a819b033a 0x218c3a182d8825f))) (q (q (w 0x65c5ec8279025e 0x19ac3ae819b033a 0xb7c052829d1146 0x2963e9866b0cfa) (w 0x4be42480610e0d 0x2f642c388a3057e 0x50e0cd819d032e 0x1364641844304e1)) (q (w 0xad416684e10f6a 0x161c45187071426 0x1842a085471086 0xa644068bd91092) (w 0x6740cd8197014a 0xb6615a874884e3 0x2f4c1388707021a 0x65c5ec884900c2)))) (q (q (q (w 0xb02138c19b033a 0x161c45184d10b5e 0x151c4218299101a 0x65c0ce8541014a) (w 0x91434c42c18336 0x49c615831b0846 0x218c160832109e2 0x6740cb82710532)) (q (w 0x151c42185870336 0x32aa138c541014a 0x16bc4a384f107c6 0xe24383832109a2) (w 0x20d40a18bd904f2 0x65c0ce80a504e2 0x9e409741438336 0x6740cb8bd90526))) (q (q (w 0x1c1c5ec412f8336 0x9c60ce819b032e 0x2f4c06b8b2d0c4d 0x4bc1388321024e) (w 0x2945ec829304f2 0x6740cd81430fe2 0x49c075412f832e 0x198c34487670e66)) (q (w 0x16bc675889b0a4e 0x29414c880d0b62 0x20d42a0854710e6 0x66c0cb819d025e) (w 0xe5c4c040eb89a2 0x278c68481a1177a 0x33ac383866b056a 0x18409788350b62))))) (q (q (q (q (w 0x50c3f88bd91092 0x3ac0cb819d0336 0x18445c412f89a2 0x6740cd8bd91092) (w 0x139a138c19701d6 0x142438b83eb0bf6 0x226c37b89eb051e 0x2ef42d782c70abe)) (q (w 0x1c1c34682b5132e 0x9c426885b119d6 0x1840978083101a 0x14dc0a180eb1092) (w 0x6740cb8bd90fee 0x20e05284c10336 0x136c0a2805307c5 0x4340af838909c2))) (q (q (w 0x9140308089113a 0x21cc4a0884906a6 0x20c5ec85470a82 0xa64406889b0b2a) (w 0x2940ce819b032e 0x14c278871e80a7 0x2941c583890b5e 0x1862f881cc80a7)) (q (w 0x2504122892b0fa5 0x22641a866b0cfa 0x9e414e88a300c2 0x20345ec8053106a) (w 0x66c3f880a50532 0x225a029c197033a 0x148a029c0530b62 0x157c25483c9082a)))) (q (q (q (w 0x2f4c0b184f10f6a 0x218c45185b119d6 0x265c02988430b0e 0x1504335868d0eba) (w 0x6740cb8bd90a8e 0xa64041815f0336 0x25b2029c4d1014a 0x16bc44d406181ce)) (q (w 0x2962e188a28107 0x340c112833703e9 0x14c268819b047e 0x259c2498a1081d7) (w 0x108420d856f0a42 0xbc01480eb0f26 0xe141c783a50006 0x157c2bc80530712))) (q (q (w 0x1cc467585871146 0xa60ce81970336 0x148424986631421 0xe143c984210836) (w 0x161c45180530712 0x1e402881ba805f 0x37407080fb0ff2 0x182411f82f90e26)) (q (w 0xe142af8029005e 0x1344006838b0712 0x33ac2c388a300a6 0x6740cb819b0e62) (w 0x2f4c083860c8053 0x674014815f02f2 0x3441a819b032e 0xa6268808300a6))))))) (q (q (q (q (q (q (w 0xe1414c85b108c9 0xa3c406402f89a2 0x340c2708321005e 0x67425489930a3a) (w 0x1344029819b032e 0xbe4df889b0052 0xbc17c86091325 0x340cd8197033a)) (q (w 0xa42c3805309a2 0x1460bd8992805f 0x65c0ce8029005e 0x1f4a014c0530336) (w 0x5ec29084930c62 0xe5c41a8d8f001e 0x1cc4675850d082a 0x65c0ce819b0fe2))) (q (q (w 0x14c006868d1246 0xad4044402f8052 0x14c268800d0c12 0x65c0ce819b0fe2) (w 0x65c0ce89930052 0x142041c02f0336 0x14c0cd8197033a 0x66c4c94051805e)) (q (w 0xbe017819d032e 0x124c2e8844d0149 0x35c318892b0906 0xbc30482b517a6) (w 0x33ac1cb80510106 0x1b2c49e89e30e62 0xa43f8865f0cd6 0x14c006883509a2)))) (q (q (q (w 0x6740cb819b0716 0x232017c9730053 0x45c507405182e2 0x13cc2184053919e) (w 0xce01480328107 0x1f2a044c2b50555 0x89426840a591a2 0x3ee227805a81d7)) (q (w 0xe32097c02903a1 0xa425641438052 0x66e01484f6832f 0x2a9a0cec02913d9) (w 0xa44f841bb8052 0x2e014800a839b 0x2ada003c029000d 0xa44fb41d18052))) (q (q (w 0x896014882683eb 0x26e211fc0291375 0xa45e842718052 0xa660148c1884f3) (w 0x32b214ec0291925 0xa401542ab8052 0xb0601488aa8057 0x2e0a16fc0290969)) (q (w 0xa468e42f78052 0xc360148b7485f3 0x240a1a3c02911f1 0xa40dc43538052) (w 0xe1601485e88373 0x83a1c4c029162d 0xa462c420f8052 0xe36014885c8717))))) (q (q (q (q (w 0x14ca114c0290451 0xa464a43918052 0x2de01480b6872b 0x21c21d8c02918ad) (w 0xa44a843c58052 0xffe0148b668793 0x3542204c0290c55 0xa411c440f8052)) (q (w 0x19601480648473 0xa22221c029147d 0xa410442898052 0x7be01481ee8413) (w 0x1a12203c029080d 0xa4185444b8052 0xee014803a8617 0x2a204ac0290129))) (q (q (w 0xa462d40a98052 0x27c57984348053 0xe5c470808308a6 0x1834364804300ee) (w 0x22e422e8d06886b 0x1136284828f0e0e 0x19a2208c4dd0821 0x202229c7cb166a)) (q (w 0xae0cc82db0056 0x10342da85af1361 0x278c49187370a9a 0xddc1ba866b0d1a) (w 0x16c4437881506f6 0x14d44114199902a 0xac0d7830c86eb 0xb24210851e8057)))) (q (q (q (w 0xb262818a25005e 0x5140a3816d08dd 0x1d408a8158828b 0xdde14c8aa8828f) (w 0xdee23385050cb1 0x1342003c1af000d 0x1e427800706ea 0x2f40ab88cb06c1)) (q (w 0x6144b181630112 0x23ac45e89a70f46 0x43450286dd0fda 0x340918127023e) (w 0xcec19f800704ca 0x1e43a837d0642 0x1e520c2c56310ad 0x5941f940c18182))) (q (q (w 0x108c24641af846a 0xdd62a685d9071e 0x13621bec4f10a45 0x55a05dc4370176) (w 0x10c58a4465924e 0x1d94386829f19de 0x119e0cc88f70d96 0x1f2a234c21709a1)) (q (w 0x59c3d5878902c2 0x62c4f3819c82cf 0x17c321418b8882 0x10c4b786ec88df) (w 0x25dc45884c9099e 0x6642148499092a 0x60c2a987fa88f7 0x5d41ee447d82fa)))))) (q (q (q (q (q (w 0xf760cc8adc82eb 0x5b440481db0209 0x19da05ac0b50952 0x24ac14f8cf7034a) (w 0x2d22246c19901ae 0x1bfc208449b8986 0x147a208c4150862 0x108224fc38b09fe)) (q (w 0x286c63586070532 0x12ec1798d250a42 0x6643bc44a182f2 0x60cc8000895b) (w 0x19e225ac1990ced 0x6644ac44c98332 0x139e0cc86f289bb 0x19c2274c1990cd9))) (q (q (w 0x66437544ed8332 0x13de0cc882089e7 0x207227fc1990b95 0x66435d45018332) (w 0x14460cc88d28a0b 0x9ca28ac1990da9 0x66434742738332 0x95e0cc82568a2f)) (q (w 0x212294c19914c5 0x6643f740858332 0x9360cc824c8a5f 0x20ba299c1990c95) (w 0x6642e645378332 0x150e0cc86208a83 0xd7a2a2c19912f5 0x664020435f8332)))) (q (q (q (w 0x28e0cc80a28083 0x24420ccc1990869 0x1f642684007800e 0x151e08686c8886b) (w 0x2f8a2a9c80509a1 0xad41b240fb81f6 0x156e22084d88aaf 0x13422b1c5310c49)) (q (w 0x2d4c4c0407b80f6 0x7f4282456b8696 0x7f61e88c7f0afa 0x161e29885c516a1) (w 0x168e63188e70d19 0x13420f8c1f109a1 0x328426841b18362 0x72c191890a8b5b))) (q (q (w 0x11841f988b90e7e 0x173c14d41cb8cc6 0xf722d8c2bf0bca 0xf94306886900ea) (w 0x109c249880b114a 0x5a423f43dd885a 0x1efc0b181cd07ba 0x1e221eec4bb0926)) (q (w 0xf9642f87cb076e 0x1f32213c8e51121 0x2a6c3ce44498892 0xd8459483088b6b) (w 0xe5c53c85288b8b 0x17bc04845299332 0x292a048c8db1692 0x12418443d587aa))))) (q (q (q (q (w 0xa543644049860e 0x13a433a4295913a 0x2524119800e860f 0xd1400745cb971a) (w 0x1d7433543458692 0x173627086fa8693 0x10c22e8c261039d 0xd822f2c3970c1e)) (q (w 0xa0630182c50502 0x104a05fc0bf0969 0x2102162c0770736 0x36a1cdc859022e) (w 0x2404467807709da 0x204426840db828e 0x1c641a786268bd3 0x2f409a434f849e))) (q (q (w 0x129c07483448bf7 0x3a615a897f06de 0x4a301c2c30695 0x1a7a009c535139e) (w 0x14d44e78627048a 0x8ec606878706e6 0xd161a28337069a 0x112c3ca855f08c1)) (q (w 0xe2c027841506f2 0xbac145879b07f6 0xdbc113823b001e 0x314074834506e2) (w 0x2524006806902c2 0x3e097811902be 0x112c28183491269 0xa2c1fd804f06f2)))) (q (q (q (w 0x8ec15a8c4f17a6 0x13e4a4837106de 0x3a643580f3139d 0x1474249834b0ca5) (w 0x86415a80e906f2 0x1f2411d8c0d06e6 0x13c19b89211892 0xd540af812f001e)) (q (w 0x3e08c800d00d2 0x12940ce82231485 0x14744798222809f 0x3c268404f809e) (w 0x6e439d8378801f 0x1474278852101d3 0x57c00780f38952 0x1484185851c801f))) (q (q (w 0x1e426842198952 0x123c01183c680f3 0x7d409e40238212 0x8ee2548abe827b) (w 0x8ec145c12f02cd 0x6e428e42eb801e 0x3c0af81670952 0xbae09782eb0782)) (q (w 0x100a1a2c00f0515 0x147427881b901f6 0x38408180050172 0xbac0af83450952) (w 0x40e11e84d08173 0xa2c278815f0aed 0x28ec0a141b9801e 0x674074851c847b)))))))) (q (q (q (q (q (q (w 0x6760f388ba81d3 0x37440480b5188d 0x2d625480b902be 0x57c05cca1b0841) (w 0x273a0f3c9090952 0x94c175c71906b2 0x1e1c08b81e7017a 0x6e443c815f02ca)) (q (w 0x3c09781670952 0x1f7404287da83cf 0x140c02d82cf074e 0x286c28e842109c2) (w 0x79c3e887c10f92 0x59c25481b902be 0x12220f3c00f025e 0x108407d83b50bf6))) (q (q (w 0x1cc61e8a1b0a3a 0x79c3e5839b0f12 0x2d425481b902be 0x2d6007812f02ce) (w 0x1a407189090171 0x4bc0b384a9016a 0x113a05ac00f02be 0x27e443240b9815e)) (q (w 0x15bc69684128373 0xd1405a823a83cf 0x8ee33d84e6816b 0x17b2117c22f09a1) (w 0x3c4145425392e2 0xffc074428b801e 0x1c425485211436 0x3c0af80b50516)))) (q (q (q (w 0x2d63cc84d0801f 0x1402004c00909a1 0x93c14f40e980ee 0xb3e05e86d68517) (w 0x13421a2c94909a1 0xd4c26841ed83da 0x127406384268693 0x1fcc0cc888a86a7)) (q (w 0xd6626a877c86ab 0x22421bcc3271321 0x238442f438b967e 0xf044708d008783) (w 0x1324632813a878f 0x16c423f413b9812 0xfee3ae867d127a 0x1f3a201c43d1035))) (q (q (w 0x104e3e687d50c5a 0x1aca213cc8110d1 0x142a0d4c1a9096a 0x2ae43c3444b86ae) (w 0x24f41fd838a88c3 0xa2e06b828a8717 0xfee41b86c10f29 0x9e2f78245004d)) (q (w 0x224c3c783631089 0x106c020447f8f9e 0x1f5c214808a8083 0x1f344c387cf0fba) (w 0x24ec2258a9a8117 0x1a2436986630dbe 0x20fc45f88528897 0x173429144899126))))) (q (q (q (q (w 0x241c04184930296 0x10a42188a8902be 0x12963b28714893b 0x22e2280c3270899) (w 0x1424583450b844e 0x14d64c285408a47 0x19a41b082350325 0x42e354810a8327)) (q (w 0x13741e883b309d1 0x1a040a388331072 0x4bc2dd44dd8862 0x256c01781068aef) (w 0xbc3c345b1907a 0xff419289ee8b9b 0x7fe27484b503fe 0x15da1fec5150ce9))) (q (q (w 0xbc3d481070f8a 0x21e417c87b089d3 0x14ec29e85c08a2b 0x6e417c879a8a77) (w 0xc8c118810a8373 0x1dc1264577864a 0x1834115823100ea 0x15dc0db45c18a66)) (q (w 0x56e069815a8aef 0x3a630680e90d91 0x3a406980cd0991 0xf14547871c8bf7) (w 0x49430943c589de 0x147c28e83b10e4e 0x41c235412589e2 0x67c177446b9056)))) (q (q (q (w 0x3a4086872509b6 0xafc0ce40e98d92 0x4d41cc827285df 0x8b4039856f0cea) (w 0x272c4f087890392 0x1fac06b84150532 0x1d54491899710b6 0x8b620584d08393)) (q (w 0xe6608684f909b5 0x1342065c4230195 0xad42b5440b9a76 0x23d44748ab10342) (w 0x19d2307c06113b6 0x188608b8273110e 0x93c09682bf0aed 0x1b7c44a87fb106e))) (q (q (w 0x15de335867d0cc6 0x16ea311c2730ce9 0x166c2bf462b9906 0x26ac448459b83ca) (w 0x92c297810d022e 0x1ff42ea842304a2 0x19ac3a688071142 0x794100857e8c63)) (q (w 0x5402384b48c97 0xbfc36481590b06 0x1d5c54182510602 0xc8c192867b031a) (w 0x19ac3a684310d02 0xf2c1cc8890808f 0x117429783050ed6 0x2a0c14082510b9e)))))) (q (q (q (q (q (w 0x1bdc01787570f7a 0x18c411a827d0f36 0x228423680471172 0x198c36f88bb100e) (w 0x1d344f184310d6a 0x11a140c5270cd6 0xa0438383f30462 0x1ccc4df88b30a4e)) (q (w 0x201c4568851123e 0x252023c7311142 0x26aa140c79d0926 0x80c07b42ff8846) (w 0xb2c1ab8bf50b8e 0x1e1a07bc55f058e 0xd2c0d784930b72 0x211c331873f01ee))) (q (q (w 0x1cc442580470fce 0x8d42e642038af2 0xc0638388b90426 0xd5c5fa85991985) (w 0x1cfc15f82c70596 0xc043f388470cc6 0x211427481a6860b 0x1e1c3508a350d5e)) (q (w 0x8ac11885ef0bea 0xc141f988e3035e 0x14b44e484bd003e 0xc041908203109a) (w 0x11c42387e71096 0x10c454486630eb6 0x80e398866b13c6 0x165c32d84ad07b1)))) (q (q (q (w 0x16ec0c685030b26 0x1ecc3d087b717ea 0x31c2182c7b900e2 0xe6635085c3003e) (w 0x222c01781170181 0xf642af85c687b3 0x5b450483c5082a 0xb341658357060a)) (q (w 0x10c434086630e7e 0xc1619283230642 0x1e54032c17100c9 0x1464362865a86af) (w 0xd2c3a184930bde 0x140c0d783570abe 0xc84331875b0e7e 0x124c1a54305860a))) (q (q (w 0x2724325839886af 0x1ecc3d087b70a4e 0x1b143b643998f72 0xf1428e83d90abe) (w 0xe64281816d1412 0x6dc16382cd0596 0x26fc18287071172 0x1cfc36f80470406)) (q (w 0x278c21886810cc6 0x1cc448f87330cd6 0x1c140d782808407 0x22bc331873f01ee) (w 0x3de2bc880b114a 0x8d43df82f90f39 0x3dc38388b9059a 0x3de1018731008e))))) (q (q (q (q (w 0x229415f82cb1985 0xc94191801f1016 0x165c2df428190a6 0xeac273430587ce) (w 0x1c143a186f708b6 0x1d6c191828107e6 0x202c45288530cc6 0x22d429385c31392)) (q (w 0xa0633589e3115e 0xb1c165822b1985 0xa0438388b9036e 0x27242e1801f060a) (w 0x31bc07b88b50a4e 0x80c45788a51016 0x1b7c39f89e30e66 0x1cc4331866b123e))) (q (q (w 0x1b1428c4047808e 0x179c2f784930ca2 0x1b943ae89970e86 0x3de2af83610dc6) (w 0x139c2b083a90a99 0x14242bd83e90bee 0x22cc2ca8527051e 0x239c39b81c5137e)) (q (w 0x1d5449d8707132e 0x201c4568851064e 0x6844d442039142 0xe3c21189810cde) (w 0x16ec0718b450916 0x16742cf818d095a 0xad449982130596 0x1d342f688df103e)))) (q (q (q (w 0x124c36f875b13c6 0x23bc331866b0abe 0x17c442387e71096 0x63425685ba8427) (w 0x1e843db807111b6 0x914256862a8503 0x16dc0c681eb0bd6 0x80429e83270ff6)) (q (w 0x914288862a8733 0x236c0f588c108b2 0x1d6c00e83990abe 0x197c341866b13c6) (w 0xb1c15f82b5038a 0x284c1f7853d0e0e 0xc9c33187670c0a 0x165449d82030be2))) (q (q (w 0x14f41f782010502 0x71416382cd0c0a 0x1c1c509875b0ece 0xc9c2f886631276) (w 0x11c39882030426 0x1b241fe86ce808f 0x26cc026830303f6 0x19ac4f1846d0afa)) (w 0x20184f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,102816619511922),(4,102814068252702),(5,98967590600843),(6,1581239),(7,1761313),(9,623996740949068438890143473686),(14,1490998),(16,119309226369078),(17,576945348234175100076168495248),(18,1121499123834839191),(19,74055340563570306096980055),(20,121510733488343),(21,9187320822454533054599),(22,1103501769634365555),(23,16979796113),(25,869297543158382706),(26,5030617007165167375125153919229984),(29,720660063019212937),(30,4381532852081048213366829793575056),(31,74961887160650264221007992),(32,222855503606283024720866828305),(35,74960485203564070271451167),(36,1414163272303001611),(39,968380033495343134),(40,14698610833),(41,27506087995559712257204246),(42,139102583791803),(43,76472675203001665288863776),(45,121510666362994),(47,15906463915),(48,7932937721842857205875),(49,986406528108871734),(50,139103925928081),(51,7896026202250874249246),(52,12214255649),(53,963872585039691799),(56,118210386133016),(60,9731956875),(61,9731956871),(62,6863017558368448749683),(64,1121499123901980838),(65,47834259308566),(66,309521583517151596751725486114),(67,7708108006276379231926934898696224),(68,100617260679225),(69,76170960693850508305948702),(70,14698610848),(71,7084387426824400338976),(72,931034281038656337069283672151),(74,1769617),(78,14362787926),(80,563008783401017429),(81,7707625170971705351057612399509564),(82,9150449851747977658398),(84,8338914727845095194738),(86,58829979648070),(89,409860003831472142),(90,842273196212314227),(91,106115489947801),(92,981901281160552563),(93,1035948325248606362),(95,122404993754203550075928582),(96,86446682253294318181933082),(100,1139547610359202005),(101,7505387885717887552917912582316059),(109,47521746761528195163645904610094415890),(116,4036734365807085182561012742691521186226233366),(117,96768433111182),(118,117659959230615),(119,1139528917520162930),(121,14429716633),(122,76473708774692820130160792),(123,626464155263057196041051242528),(124,227),(125,995415378645115026),(126,562985691509096480),(127,97024266985831736293974033),(128,6752269527285920596103),(129,11879653521),(131,83566574952471),(133,51509653890049997393332488773183012898),(140,14429650968),(142,931042139757982528364947710013),(146,1053962723690545267),(150,544971292731113504),(151,1761425),(152,50583642456090),(154,17044175241230),(155,128657490796574),(157,267897818497450872452845131512372643105661355336744966),(158,8670956121173142339698),(159,56630687440910),(160,1017933926738837618),(161,14228750536),(162,74054823865564165481578636),(163,1288079523354763275),(164,4612167953620664713230),(167,59380809293866),(170,846825948315481241548315213846),(171,1288047087694594070),(172,1288047087694594062),(173,10551785325735635435527),(174,1288046537603203086),(179,105563317993505),(180,343),(183,102816619323506),(186,1121502421832638609),(187,9187577553474769576146),(194,70730204191747825176412186),(195,102815814008966),(196,98416089710726),(197,1058466873409724530),(198,14905419600110310195234),(199,92918531571846),(200,139100771770541),(201,792356585627828941550120304672),(203,119311441690777),(204,282281462117727544507394940950),(205,139103053766856),(206,76171477274726773383766071),(207,194621209362531),(211,1324087979945549830),(212,30829084315358019092299782),(215,35737886253073),(216,12282290311),(217,8634112174271494750222),(218,1067473522573025395),(219,11806461178467179749408),(220,1116998268757483536),(221,1121530463070642376),(227,869298094323687600),(228,288594177124877859197039041951157616803871),(229,2434141716387387684655361838825504),(230,16711885004),(231,124258908258418),(232,139104597409992),(233,70730646814484620961644594),(235,118760209195161),(238,69521278381151396816289907),(243,12323478962721729855502),(244,9298212923639857995875),(245,6368939089060312379133258705018920),(246,12550774955),(247,139104932602001),(248,15772115115),(249,8338910223695779127410),(250,14832853192),(254,896300930824261708257597407238),(255,435581536260639390488881671462789463490566),(256,2219139606256542392531378923698117130896216380073069240344),(258,183632469254214),(259,76473708729631534552023155),(260,9335174016364457705586),(261,1116976276444995614),(263,16711811265),(264,886440030163260558108099764314),(266,1139547609688113266),(267,1121502421832769696),(268,118208238657650),(270,990912328974811250),(272,1139539361538678898),(273,14832697374),(274,14497218760),(276,1121522765482557640),(278,96768164479019),(279,842274847090614411),(281,869290946692645017),(283,842266599142613106),(284,869297544366342297),(285,247613398103517349159771635746),(286,968390482211733654),(287,98968060395688),(288,827030392408698227363630276625),(289,14362001441),(294,1115125743146102711470055765401584230054576134),(297,7708246677015855167254771943309368),(298,282280554095039643588122443794),(299,34456525915544701768908806),(301,968375087236817043),(302,100617462112370),(304,102816485367922),(306,102816619585650),(307,869297544567668850),(308,102816350888050),(309,837769598330101906),(310,1053962721878532243),(311,819754100241612915),(312,1139531116342493384),(313,14351832620417824284678),(315,819734300642762767),(316,7121253958802984001682),(319,18438295717155610491609113),(321,76171477274730071583096892),(323,963870379506655255),(324,1121517266447630481),(325,93695994163116321102151711),(327,68726658138172),(330,18136064266755552825303066),(332,14228791441),(334,842273747646120104),(339,1121496924475826326),(341,842273747042107546),(343,76170960576705790703304764),(348,563013182521401386),(352,986406526230118514),(354,1504258905356886023),(356,139100771582105),(359,1059731984382879862596017799191),(360,14765711513),(361,614054529363309102598229131288),(362,2434136759790973803798492227059736),(363,16979730521),(364,55310570122401846132989978),(366,1630371791766306907),(367,14765203601),(368,104581381609640745281486940),(369,100616656593031),(372,1139547610627408053),(373,34759015656392787813941270),(374,2951812335760220307473),(375,76171477274726769692713015),(376,864770297050693662),(378,981903480452227186),(379,16711811232),(380,1253521),(381,120410617782426),(383,139102919016531),(384,76473708513391124083589152),(386,13578434000146190319693),(387,247603725516224686323537100806),(389,121510464987250),(390,98967590625448),(405,100953940049995807582715918),(408,1139547607875936437),(416,563016481593188412),(418,12953428128),(419,8080642278820318175346),(420,846779545558401138),(421,66527366414392),(423,58336574272455841167917078),(424,120960977576075),(425,614084149226629904365609279513),(426,569518308734706944346763288598),(427,119305132630072),(428,1657403834957832222),(431,34714767659307675242650105332763147167250766004258),(432,1441187618913452064),(433,562985691508891665),(434,1441187618644951072),(435,1666466566462398514),(436,2951812335760220307470),(437,981902925864427635),(442,61484056442545548688442607980019204146),(443,1121517267924451473),(444,4611978784842451255321),(445,1139540462661181628),(446,120411020460192),(447,17594266599441),(450,616562451916671906465533198450),(452,986391135013650600),(453,8539508527287539113596986302324758),(454,869298094256513184),(456,16711745681),(458,98967590600871),(461,8043645209524696244251),(462,117659959230487),(463,9187496482082192269426),(464,986391134678147211),(471,139101174431920),(472,14698152090),(473,409868250168680467),(475,1504258906229301265),(477,124255217016946),(478,9150449851753614802974),(479,2312442302471184555697872650436626),(480,8486367013419199496214),(481,70730646814484620961529886),(482,1139539363283337331),(483,69520318862161009724104726),(484,76473745587108476802629746),(490,1630361895557357579),(491,4612203991214515216415),(494,5111783779848586090797310050295830),(496,16980312224),(498,12323460974715056349248),(500,1630361895557636173),(502,1139513521807401075),(505,35737886392352),(509,708171222421128775677394550815),(511,14698373280),(513,1121520566727778418),(514,104584702257691367991140371),(515,14698094737),(516,136904768585912),(517,96768432914471),(518,183623811153990),(519,16711418001),(520,517489162924478601401691422734),(521,8486484176280622923806),(523,8486367044206531452959),(526,96723363592976870385516574),(531,1035876298645553174),(535,1121502422638174368),(536,428),(537,12470512451469814947858),(538,846779544618713202),(540,118211795902578),(542,120410819158130),(544,120410953375858),(545,869298094189404320),(546,118211661160562),(547,120410684416114),(548,103371644061227075059826710),(549,309519770349819128640803627040),(550,2535598340524221206903788415500320),(551,981901281160478835),(552,8080516178032161120403),(553,11806780977471432163358),(560,86445058939791640270987286),(562,18136064199188913963876374),(563,71946777681972486200700469567958466566),(564,136902151053472),(565,74960485185570012660121631),(566,1612345298024603689),(567,76473708666594335116320883),(568,202318528970829),(572,1134965936949428254),(573,3858483556694910338239653052797115670122872838),(574,196828017123363),(575,9298140900132626579521),(576,1540279456911376406),(577,1540278906820018198),(580,5801393134317497750423480742182943),(582,421969577030705656456758333513648002187274),(587,11879686289),(589,103366958025214777635823691),(590,62868385780973069826007071),(591,139102651023520),(592,136902150922354),(593,94905288935630121780789279),(594,57494912166266087438690674832132268058),(597,1121514518809747640),(598,14942407690241203429452),(601,13356005722548236771419),(612,1841990940500246534),(613,12618117929806504124441),(614,1558296054712582170),(615,1558295504352788506),(616,174),(618,202317387800593),(622,318534537220809779468976293669781561925638),(623,8080637785666051260531),(627,1837523629186318408),(630,1769933346462318598),(633,63140865398124028221031242144504447048),(635,14942272545964605792262),(637,139103926132850),(639,37783396502004084039286818),(640,2535598340524221206903788348391456),(642,2140020494574620327942),(643,100953940049993600305070094),(644,68727262240828),(645,97311141625888),(646,1504258906229702670),(647,134155586650226),(648,62476251402708054862894843430483329058),(649,35738154893360),(650,981890277923102744),(651,27202970916778938684489734),(653,1630371791766110250),(657,70729244645767184791339057),(660,56826829551951517878076912556533006351),(661,194621209395299),(662,8634112156672665083962),(663,145657469609199642671983077534381105168402),(664,15705358563),(665,247607655078608317771707318303),(666,170161124192868127677012247563640565563426),(667,224307083640913),(669,24696889392),(672,20771621588241142665477075745131331618),(673,4237642504136567911243672469065987764974460962),(674,170160293181962034983775755310433935966214),(675,85214298890262),(680,134155586912370),(681,139100771369074),(682,134154512908402),(683,1441253589946597408),(684,12550758539),(685,990912328974418034),(689,76171477274750968814780530),(690,13208413748962376736809),(692,6899911046515867697290),(693,108206793631067477715124262),(694,8634112154473641828406),(695,183623139598350),(697,136355080093896),(698,128108541313192),(699,569507428660697427955360948256),(705,58830449360938),(706,13490135185),(707,70730536237639808068935794),(708,1504261105521393734),(710,828762946549137542),(711,68726657777681),(712,9298140900131283918875),(717,13356005718149585920045),(720,1117027411990839411),(721,517972787999858726),(722,202317119365137),(723,1035946675981140177),(724,8744810645413869043827),(725,130307833036972),(726,1917155),(728,76473708495406960197427215),(729,106114617548953),(730,792357792782234157216927318032),(733,14362820694),(734,842271545871089778),(735,202317388120144),(736,247607655078608310074991697942),(737,1612355193965133894),(738,53175488961148411874944578649900449818),(739,202317119488048),(740,981900727042572403),(741,7121231430357875818512),(742,1139512970574250000),(744,1017928977057489010),(747,7505070978810781986962331767668786),(749,118210990121095),(750,1139547609687883890),(751,134704335839346),(752,139104933027954),(753,139104664330354),(754,56630687907854),(756,16376021106),(758,1693419988130267192),(765,123614842019113204191584266),(767,1711436585126035516),(768,931043344219167655751412285492),(769,544992185666691097),(770,1711436585663037500),(771,136905641074802),(772,106115221545105),(773,1711436585662906428),(774,17594266599438),(775,487322569157760360045658196857623145242727),(776,1139547610627449013),(777,128656887865482),(778,76473708729631534216519795),(779,986406529451376754),(780,13577938674006167519262),(781,1116998272919207993),(783,9298280537014675341427),(784,4421711386238358975924283461820422),(785,2028387053007461865898507810070534),(786,9298276030116244635762),(787,30790016974870),(788,1139547610761887858),(790,517970588104065111),(793,12282306727),(794,106115422830746),(798,1121516718168580210),(799,544999332492271641),(800,1711436585663037532),(801,9335169523761758765171),(802,8043753311868605218931),(803,1139534964968824946),(804,6936818045462168944774),(806,139101174407321),(807,1884387),(814,104581381609640741120475162),(815,432),(816,614085059721451783221005262879),(817,413),(818,1139547610358931637),(819,66528238829624),(820,1441187618913386528),(821,420),(823,13651153631026661179442),(826,14315123789751604543522),(829,15089887040847405711394),(830,3449143),(831,37782879826512643830841361),(832,3514655),(833,3547451),(835,104576326629737570555617311),(836,416),(838,424),(841,12765628834200420835359),(844,63779392602162),(849,71031291772857637833588850),(853,896338109720888330699430953002),(854,30225285546889652440727562),(856,1121530462131069129),(858,3514715),(860,931043344219167655751412547668),(862,124259646742642),(865,124259109585010),(867,68312278770055771986509938),(868,17594266632214),(869,3547447),(872,3732416480631746550397719739105311),(873,3416379),(876,869297544567799922),(878,80273610948638),(883,76171477238698530349047922),(884,3547457),(887,3285347),(888,1135033557250302054),(891,15089887047994768236578),(892,3357573164031870754841),(893,517964540790104090),(895,3514703),(898,9298194907592080949304),(899,35738154893344),(900,12765561280205473407007),(901,104580717454739866206322714),(902,10551929453568162258958),(903,136902151209129),(904,64986515114354248252702858),(905,118210788794518),(908,517946946456313882),(909,1058466323049701515),(912,1116972981198831736),(916,138548129792015),(917,16980312097),(918,1135044009322422387),(919,9334894774494520754291),(920,231),(921,3416427),(922,8043428966921446613014),(923,3481963),(925,981902930294153331),(926,1053941280395296874),(928,11806479223652350386217),(929,1693419988130259000),(930,136355885244595),(931,1121522765482598514),(933,9150639008432972570679),(934,3449203),(938,3473533),(940,9003029041347177382002),(943,1288047087694594065),(944,792356587177400500631468638240),(946,10551929453568162258970),(948,968376736571383955),(950,9335169523761758806131),(952,70730241085215083955568755),(954,6863013045421294633075),(955,66527433523256),(959,86446830142526372316717082),(960,1121520564580032626),(965,1666451723256750181),(982,9298280537015010918515),(983,108207347222540873015803968),(989,75263971167721363864731762),(993,517972787932479526),(994,103367622207080622914215958),(1007,9298023770806375309376),(1008,837758045269712927),(1012,58337533795945429102493754),(1018,981883686357368922),(1025,1139547610090455154),(1030,1135006073687965820),(1033,7505115550092362133623752429551632),(1035,481941791085092944),(1036,1540347077950373975),(1039,11806479223652350337056),(1042,9298276030114096889970),(1053,986407080079450226),(1083,916151800548384033569820262430),(1084,981890281547448353),(1088,76473708729631534216478835),(1090,68727262240860),(1095,8338874179505261527154),(1102,32989308665882),(1116,35738154827808),(1118,8338910223695174844530),(1120,196819561537571),(1122,76171514150199426742018163),(1123,931042135182645055383241498685),(1124,940945658153457411926331719760),(1127,10551947470165694996502),(1130,950359589014364275),(1131,6715263409007521685530),(1132,32989308600346),(1134,8486484160886587252763),(1136,56630755123222),(1137,113648177664765879021682744),(1138,409860003831472150),(1139,3481959),(1140,7785363769252576936051),(1141,623996740100554288130782445682),(1142,11806208974138932191257),(1143,66528238952536),(1144,100617260548153),(1145,118760746262673),(1146,69521278376613707965841523),(1147,3547423),(1149,8043645209530065223712),(1150,101167352135703),(1151,96723215973969593341706272),(1154,851280397144834163),(1158,1139544861848338603),(1159,995401079087382592),(1160,842273747041992818),(1162,1121523864993988761),(1163,76473192153257771737383027),(1164,6973427756248078737435),(1165,76473745587107379573063794),(1166,139100771729562),(1167,3408064),(1169,3481935),(1170,1139547610090717298),(1172,1103481976277581939),(1173,11437373169657520209951),(1175,846779546565034098),(1176,1666466560019808338),(1177,9150449853955188408377),(1178,113648325319807451179450398),(1179,6899902032168378056819),(1181,562985691509030944),(1186,9150548945242827260056),(1188,106114617548960),(1189,1139516820342284448),(1191,3416445),(1193,1769685),(1195,13873068562588792979486),(1197,1116971880478400527),(1198,9334921798841533825192),(1199,1058466323384852594),(1200,1139516821147631770),(1202,1017931725836279922),(1204,3416411),(1205,102816485294234),(1207,183624683593798),(1210,986407080079573106),(1211,247615514018863101733507317766),(1212,113648177682804466787369016),(1214,76171477238713925323776114),(1216,1612355193964904486),(1217,136903963369553),(1219,1053905541636317214),(1221,13872514559911175979064),(1223,916146359718112981084990226462),(1224,292766964819165209),(1225,810742502202146831),(1227,3481969),(1228,12618090917005437362198),(1229,8634062633022300250250),(1230,1053962723422060682),(1231,2028466291749516060052333485178886),(1233,1135043453391888414),(1234,3416435),(1237,139102919475354),(1238,1121530463070650568),(1239,13208413755560050876503),(1241,517973337956999210),(1242,846853145309220564801958363154),(1243,864791192133902366),(1246,8486484121854327742506),(1247,235),(1248,8633895941007986835498),(1249,70730646787462470421659686),(1250,869283242459783191),(1251,12765664862997775466522),(1252,13208413755560050876454),(1253,68726658236496),(1254,579425458704555253046377447483),(1256,1288046537603203079),(1259,1711436585058926652),(1260,1121515618589655063),(1261,1035946125889290374),(1262,13208985775934041415710),(1265,3449191),(1278,8634112159971199967296),(1281,1135035763588563019),(1283,13356577745121250598942),(1285,9150638968851158327395),(1288,124526480584161724694462544),(1293,14497194144),(1294,1117010369090683032),(1295,123617277192009961460531234),(1297,869297544030929050),(1298,14765596832),(1299,139104060407869),(1306,139104597270716),(1307,68726658187306),(1309,118211594494102),(1314,68726658039856),(1316,106115422896282),(1319,104580717454782197068726298),(1320,136903627784342),(1324,106115422879904),(1325,1630371791766306890),(1326,1396217593001820182),(1330,106114214789273),(1331,3837283091039662768160),(1335,139104932782288),(1337,130306826453197),(1341,103371644061172647422779414),(1345,921139219441970303187357696050),(1348,3514711),(1349,203417369329699),(1350,309512515282083774287235506198),(1352,16617195862012337758510131421869432850),(1353,1035948325248360595),(1357,11806479192865622130720),(1358,118761685926023),(1361,1035946675981140168),(1364,136903963369680),(1365,12953460905),(1366,15906570445),(1369,101167352037399),(1372,1288047087694561297),(1378,111829881547431942942285874),(1380,968376736504135827),(1388,2028471242300489109506482273075206),(1389,14698610896),(1391,1139544861848600780),(1395,13208985775941825642526),(1397,1679505),(1398,1139547609620996304),(1404,14765654169),(1408,1049465171444301974),(1411,1053947875585507377),(1414,282280555164973319511150526504),(1417,101167351095319),(1425,11806479192865622065184),(1426,1116998272918429726),(1429,96718677800160054364004384),(1431,6490985157319089344654892337651744),(1432,79169199677470),(1434,105562780344350),(1435,13873608934620693921833),(1438,1000293334364091801536485982242),(1444,1540287703315832914),(1446,12618608874393092939858),(1451,1135043461982617789),(1452,1116976274834137118),(1455,74961333740315296645193758),(1456,7969961829221534875678),(1458,8043618185727237677083),(1460,136903627767968),(1462,10268844062),(1465,30225396254380090508771338),(1467,12766200791903456444442),(1476,199027308847139),(1477,8634058116775201751104),(1478,12953493657),(1485,13355960682153648021546),(1486,103366643761299),(1489,13651113095330338922551),(1491,98416425255046),(1504,11437499272096421175334),(1513,98967590600734),(1516,864790096045736000),(1517,824256600088977543),(1518,1035945574924869696),(1523,1139544861848338604),(1524,130307833036971),(1526,819751347838361654),(1529,37783396502000237560561704),(1530,1657391190574424112),(1533,968374537145409671),(1542,1121502421899878560),(1544,128651249950750),(1545,14765260889),(1547,788223404620783751),(1550,1558304301117038618),(1553,1139547610761617589),(1564,13724936101522781741108),(1566,14295900304),(1568,1049465171511795922),(1572,106115557031966),(1573,65289927187896921448718471),(1587,1135033558256771143),(1589,136903225057464),(1590,106113677271070),(1591,1135043460975263849),(1594,1117021365884239977),(1600,126449676247070),(1601,968375087236792473),(1604,139104060399804),(1614,9150404784419448447030),(1617,9150548930945954291766),(1630,968374535332282392),(1635,120410617364555),(1636,968375087236792467),(1641,106114684625049),(1642,11437499272096421175318),(1643,1139513522210095258),(1653,1035926881885814886),(1654,9150548940842096328848),(1655,11437373169657520111647),(1660,968367938397724810),(1662,981868291314892833),(1664,1035911484024561697),(1665,869298093920878737),(1668,6863017558368784269427),(1670,136904768684089),(1673,950361788171845811),(1684,1396207697397170198),(1713,111829881506892948957519927),(1720,9150566947541339070491),(1725,8486470663287348846742),(1734,13577366654731286274096),(1738,842273747645841542),(1741,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80e08684db0735 0x1b240c680c3017d 0x804026830303f6 0x278c236857d1366) (w 0x195a05fc27b0cd6 0x92c29740c3921e 0x7ee364889d0132 0x80a061c0c310cd)) (q (w 0xe6c27c89ab0196 0x19ac3a68841021a 0x8b2065c91f0e66 0x8065fa89b3044e) (w 0x1154307810709b9 0xe4c60e84d1005e 0x1fac5ee88fb149e 0x247c39983050d6a))) (q (q (w 0x153c00f86630e7e 0x19ac4f1885f0abe 0x32c36480bd0862 0x7e42c89fd10c2) (w 0x17bc0fd846d0bd9 0x13bc06186510642 0x8042c9801f0982 0x684065815900da)) (q (w 0x27f443087af0a9e 0x1d6c34089e3137e 0x10c4335855f0e7e 0x216c3f588670cc6) (w 0x11c42f88651082 0x165405f401f8e62 0x27f443082830e86 0x247c3ad8733137e)))) (q (q (q (w 0x210442d87eb0cc6 0x17c431d873110be 0x7e0238865003e 0xc8432b811d0ca9) (w 0x140c05fc301008f 0x212c331873f0eb6 0x30e2c8873110a2 0x5c414c8a251289)) (q (w 0x32e281802f025e 0x13ec06585a50f1d 0x198c39f855f137e 0x30c08b88911116) (w 0x30e00f87310b22 0x1bfc06583b70f35 0x156c21e85bb0862 0x22b445d84f91356))) (q (q (w 0xedc3db411d821a 0xec4065816d0ef6 0x132c21e86ff0e62 0x108c00f84410b76) (w 0x10c4544810d1356 0x1cc400f80c3023a 0x17940a98198823b 0x156c1e585bb03f7)) (q (w 0x22bc40584f109b6 0x1cc406184c1023a 0x2b7a061c10d003e 0x16c05f411d87ea) (w 0x1d6c39f88531096 0x173205fc8510cc6 0x2fc03588530ebe 0x7c36484310d02))))) (q (q (q (q (w 0x180205fc7310186 0xd2100c67b0eae 0x256a01ac4d10b5e 0x31c101c7bd005e) (w 0xd42dd86c90166 0x8ac12640359122 0x84e29980750462 0x20f436480b301a6)) (q (w 0x201c45d8891006a 0x30c00f87311142 0xbc3ca4035817e 0x1bc0ff422d8f6e) (w 0x11c16c80f680df 0x198c3ad873f0182 0x15a0ffc4310d02 0x46428c82cd0926))) (q (q (w 0x16c0ff802f0532 0x1cc400f85310c8e 0x30c05f8035137e 0x7fe23b809080af) (w 0xe5c16581a71301 0x1abc11681a78e86 0x11f43af807509da 0x198c3ad82930e62)) (q (w 0x354063866b13c6 0x1a040ac86c9019e 0x13ec3ac85ef0862 0x15c2dd89bf0a62) (w 0x30c01a801f0e62 0x1d7c023822c80af 0x10c4340875b0e7e 0x1b7c0db86c9018a)))) (q (q (q (w 0x92e02d801d0cc6 0x16ec13dc7650039 0x15c21886810496 0x30c01a801f0e62) (w 0x92e017861a80af 0xa0621984c90e05 0x280c34983b308aa 0x1d42d788b505c2)) (q (w 0x2cc00a880b09a2 0x1b2421886b51126 0x7c06180bf08e6 0x30e460e42e180ae) (w 0x171429581a70646 0x68439287570d5e 0x26042e184c909da 0x224c4058c6700ea))) (q (q (w 0x16ec0678293115e 0x2cc00a801f05c2 0x1d6c36f80bf1126 0x278c21886b50cc6) (w 0x2f432f86830cd6 0xd439880570d92 0x229410940358186 0x20fc44980b31016)) (q (w 0x2cc3648015006a 0x2fc06180571126 0x124c15a834a806b 0x15e22089751af6) (w 0x1e1c02b802f00d5 0x2f4425885100e6 0x10c4364868102b2 0xd4061873110a6)))))) (q (q (q (q (q (w 0x289c44e40bf803e 0xf8c0a08a73048a 0x1740cd89bf0a62 0xb042208a3b04e2) (w 0x139a02ec6c9017a 0x10343cb8791079e 0x125428c84150532 0xe5c5a484930932)) (q (w 0x1d7c03a822d0992 0x8b20cdc15908fa 0x543af819b03fe 0x14c406780c702b2) (w 0x26fc10184fb09de 0x2a2437f86630eb6 0x1a040ac866b13c6 0x1742dd80c70862))) (q (q (w 0x101c3df405d8d92 0x1ca402b85bb018e 0x1a040ac80bd115e 0x17445d84310d92) (w 0x30c00f8731017e 0xd5c4ba405d806a 0x20a449980d70b76 0x7c39888511096)) (q (w 0xf6c29840bf817a 0x1104054821d047a 0x16ec3de84f901de 0x2f441e80d7018a) (w 0x162c1bd823c81df 0x14c4138832107b6 0x2a44ba8a3b036e 0x1e120cdc44100c6)))) (q (q (q (w 0x20cc3f1806f005e 0x16ec1ce8765019e 0xd405f80ef0336 0x2f433186df003e) (w 0x10c43408159002a 0x30c398805d0d92 0x14c409e819680df 0x110405489751476)) (q (w 0x35c06285bb0f7e 0x1b2405e806f107e 0x30c00f873100ba 0xb643834035806a) (w 0x4540d2825680bb 0x24cc3b28cef1256 0x1cc442588451052 0x8c4356406f803e))) (q (q (w 0x16545fa814f0456 0x1cfc426884b108e 0x214433186df103e 0x1e1a05fc845022a) (w 0x138c14040c3825e 0xf4460e83b3099e 0x56400a86b500ea 0x2fc36484310d02)) (q (w 0x1cc43f38845109a 0x11cc00f89bf006a 0x42401d847e817f 0x38c254816d020a) (w 0x1c1c15a82cd0f62 0xc9c31d81171122 0xd405f832700ba 0x31626485368077))))) (q (q (q (q (w 0xf4405085e500ee 0x4543f38847102e 0x312077c8450222 0x211c40b81470142) (w 0x1b2406780d50fce 0x212c422884d01de 0x28621886810b76 0x66406a822b0c41)) (q (w 0x1fcc445893b038a 0x198c36f8a9b103e 0x17408b8891022e 0xec2dd80a1064e) (w 0x26fc01a801f0e62 0x2d9408b8b2e8077 0x26406d883080bb 0x1b2444e82950302))) (q (q (w 0x2a6c30d80f100ba 0x1a0423980bf064e 0xd433186df0862 0x207c03740a18076) (w 0x17413d406f90a2 0x19f405085bb00de 0x10c433586df0d02 0xee01a803b0cc6)) (q (w 0x145a02ec4f10ab5 0x664025809701aa 0x1742dd84c103f6 0x1f9c00f803b021a) (w 0x25f202ec7311096 0x28ec24883a50c9e 0x101c3c3406f8882 0x157c5fa89cb00fe)))) (q (q (q (w 0x1ac4df884d0b2a 0x1b240ac80bd00de 0x10c439f868100ba 0x7c01a863b0cc6) (w 0x1cc442588510076 0x13d41ef856280bb 0xb34383406f8e42 0x38c073806f0232)) (q (w 0xd1c16086170ab6 0x7ea037c10d0882 0x1fe27884db0796 0x4342608807115a) (w 0x18ec193806f0b76 0x22541df81ea812f 0x1a0c38381c50332 0x19ac4f1847d0cbe))) (q (q (w 0x14fc29e86048143 0x28458981ea817f 0x197c34181c50526 0x3a2050c707056a) (w 0x11f4260819909e2 0x8fa062c66b13c6 0x6ac12e867503ee 0x35415882ad04e6)) (q (w 0x134405080c5017a 0x71408784c108fa 0x1ccc33589e31276 0x1c1c16382b5123e) (w 0xc9c3318767017e 0x1cc403785bb012e 0xc9c01d801f0c76 0x182a037c03500ba))))))) (q (q (q (q (q (q (w 0x14c42f7818b09c2 0xc2412281410aaa 0x25e22086d3129e 0x55c15a80bd1af5) (w 0x25c37086971536 0x95204bc441064e 0x33c13a81f9017e 0x227446c81c50ece)) (q (w 0x24ec33187070d92 0xc9c03780970b76 0x7c398829300ba 0x1c82037c03b006a) (w 0x257c16080e101ba 0x2cac14a8531021a 0xc9c38380630152 0x66204bc6630dbe))) (q (q (w 0x201c456883d01ae 0x186c04b85bb0982 0x1bc02e83270e0e 0x7c01d8731006a) (w 0xec595801c8077 0x1bc02e86630dbe 0xb7c3d54035806a 0x13243818433018e)) (q (w 0x1d404d845509c2 0x1fac47d8a4f183a 0x2cc00a88610736 0x1ad4420885911ca) (w 0x7c4df80158862 0x13c426c403b806a 0x2f402b405d821a 0x1104054805d0d92)))) (q (q (q (w 0x43403f405d90be 0x1e22037c4c10fd6 0x1eac037875f080e 0x1742dd8199018e) (w 0x1a04260885f0fd6 0xec4df85310862 0x1cc400f803510ca 0x266406a847a803f)) (q (w 0x1a043168397080a 0x10c435a8a890dfe 0x22b44cc8890806b 0x211419380a28077) (w 0x126424a88dd1332 0x124c1f085910076 0x90c0af814b14f6 0x10c454486630ece))) (q (q (w 0x3c335874d0f16 0x11640a8841080bb 0x2664202862d093a 0x22b444883970df6) (w 0x2a243408243100e 0x1d343c584310d6a 0x3402037c00f0cd6 0x7c03fc41705f2)) (q (w 0x12542a140978e62 0x17c447787430932 0x21e43d8802f1126 0x90c23e8097006a) (w 0x1d9c3ad873f02c6 0x1d343c589e30cc6 0x174037800f0cd6 0x267a02ec731003e))))) (q (q (q (q (w 0x1dc03a88e10932 0x90c26785e502a2 0x12645484075801e 0x1d42618b490106) (w 0x2a2420284e509c6 0xe5c21886b50d02 0x1ae2050c00f0486 0x133421283cd095a)) (q (w 0x1ad4331875b0262 0x1bbc3a987230862 0x1d4256849a8147 0x1bfc39180a312de) (w 0xe5c21886b51512 0x1d2051c00f0486 0xe5c60e83d112de 0x16fa03ac00f0486))) (q (q (w 0x5c4c040b387d6 0x126423a815d133e 0x17f412940c588ee 0x5940dc40cf858e) (w 0x131c24140db803e 0x52c0a683970bca 0x10c454480970486 0x143206ec01f001e)) (q (w 0xf4c0a880d50276 0x1bfc23e807511c2 0x19ac4f184310d6a 0x38600782430856) (w 0x10541a5835d0b8d 0x140c1f0851f0926 0x14aa074c55f02be 0x1ad437f80750146)))) (q (q (q (w 0x19ac4f188c10862 0x319c2e188a500eb 0x3c121855f01d2 0x19ac4f186630e7e) (w 0xf4c06280e08147 0x1cfc007824308e2 0x157c46086810cc6 0x1334098866b13c6)) (q (w 0x28c062c4310d6a 0x17404b80db01ba 0x28c0508731003e 0x157c460805d01ba) (w 0x19ac4f1809701b6 0x2fa070c731003e 0x38429f853d118e 0x1d9c3ad873f0146))) (q (q (w 0x25c06d80dd0cc6 0x1454398801f00ba 0x135a02ec01f02c6 0x124c211837d040a) (w 0x28e27884810906 0xdf426b84931031 0x14342f284150796 0x57c1cb80a302a2)) (q (w 0x2a2437f800f0486 0x25c051c4f10862 0x31202ec05d003e 0x1ebc2af80750142) (w 0xe6c01a866b13c6 0x216c3f5824310b2 0x1745ee885f10ca 0x1d6398801f001e)))))) (q (q (q (q (q (w 0x1cc403a80a310bd 0x1e3a00fc01f00ba 0x171c11a8b07015a 0xd9202ec6630e7e) (w 0x56a03ac2bb0462 0xb6c12d407780ee 0x6ac24282b0812f 0x8541e4892505ca)) (q (w 0x8c458640a189a2 0x79436986d10946 0x11940298697056a 0xc9c14988cf151a) (w 0x1f6172807c80a7 0x28e44c844b1169 0x26b4062c4231261 0x29cc32840db9546))) (q (q (w 0x17642f7842315be 0x28dc40540dd8baa 0x3860bf81830ffe 0x3be0e0817d0351) (w 0x41628e88f303e9 0x412084c1730761 0x103c3c3410582f6 0x1dec0b585ca8223)) (q (w 0x43c077829e822b 0x7d2077c24f19aa 0x43e0828289096e 0x4ee28f8a250841) (w 0x1ea41198b8d0fd1 0x245209ec15f02c2 0xbcc0ba84af0046 0x5ac1198cea8047)))) (q (q (q (w 0xd3a0abcb8d0b66 0x644c0415b81ae 0x278c06981a50c1a 0xd4c30140198cd6) (w 0x239446e8d710f62 0x3cc2dd40d38d92 0x35c08389c501e7 0x212c4cc884482bb)) (q (w 0x1e1a0b5c16902c3 0x1e444bb413d827a 0x4c43848073084a 0xe9c270813513a2) (w 0x4ec08b840508fa 0x57c50e8cfd19da 0x1a04007824301ae 0x278c21886b51512))) (q (q (w 0x5742a341318cd6 0x4d6006801d0212 0x124c44784231699 0x424092851d0242) (w 0x14c42188a8909e2 0x57c00689bf0e62 0x4d609a800f0486 0x212c3d4860310a1)) (q (w 0xe7424980d302bb 0xbe420780950b76 0x740b98135025e 0x3ca069c731001a) (w 0x3400e810701ae 0x1cd423040f382e6 0x1a0409a80d301e6 0xd3400940d38862))))) (q (q (q (q (w 0x18246818423056a 0x124c2688b4d02ba 0x5cc17c840f012a 0x35c39884311512) (w 0x74069800f0486 0x4f42684013801a 0x2e344c9813e81e7 0x2524119811502ae)) (q (w 0x85c1c2411581e2 0x45c107815b187a 0x252408a8cfd0262 0x90c00980f309a2) (w 0x740b980d3001e 0x1cc409a800d0a62 0x252c4c94013937e 0x1f1a069c2330c9a))) (q (q (w 0x2492079c00d0026 0x160a08ac8031a26 0x1d342ec8423198e 0xeac11d41318cd6) (w 0x10542df8a110b32 0x17cc2fa85bb093e 0x170c18285d5131e 0x261c12783c50346)) (q (w 0x1f243e087d11392 0x198c39f87d70abe 0x1ccc335874d13c6 0x4d600987d50d12) (w 0x16ec26880d3027d 0x4c017877d0432 0xd2c1858c1281a7 0x1e7c03382c3093e)))) (q (q (q (w 0x4c3ea813501a6 0x2f41ba40d3801a 0x1b2c4c3824f19aa 0x19ac3a689e30cbe) (w 0x1114135850e826b 0x16ec09a82210d8e 0x255c249820b0bde 0x5e43cf82c30696)) (q (w 0x14c4331875b01a6 0x1f543ed855f137e 0x34e009800d0f92 0x4544c3824f01b9) (w 0x1f2400684ef0c22 0x2ac2e441358026 0x129c24784870412 0x205c2c485bb071e))) (q (q (w 0x1df409a87cf0836 0x4c3ea87d703de 0x1d3421886ff0a62 0x2e8a055c9bf0cd6) (w 0x1f243ea89871346 0x13c25c8066826b 0x147c290877d0446 0x11e420a8c6d0836)) (q (w 0x1f543ed87d70abe 0x106c4e5404f801a 0x4fe009804e827b 0x4f6429813d0f0d) (w 0x319c449841b0159 0x303462440ad8f3a 0x1df42c7822706e2 0x1f743eb840f02af)))))))) (q (q (q (q (q (q (q (w 0x4e4df801302e6 0x10320adc49311c1 0xf4416e854b0836 0x2114426813d0f0e) (w 0x6b4268413d90a6 0x5d610f84d082bb 0x13420bcc21b09a1 0x305c268417f84f2)) (q (w 0x62e5ed84d08303 0x13420cbcbfb09a1 0x1924268419b97da 0x69e38884d08347) (w 0x13420d4c56909a1 0xe8426841ab88a2 0x6e635184d0835b 0x13420e2c3ed09a1))) (q (q (w 0x8c268403f807e 0x1f603e84d08047 0x13420f2c60f09a1 0x3c121406180c2) (w 0x34c4df813e83d7 0x1cc405540d38e62 0x3cc069801301a6 0x8ac19182008027)) (q (w 0x4b4383875b0462 0xbc2055c2bf0cc6 0x299a069c34b05ae 0x32c3be8b310836) (w 0x3dc1908a350bc6 0xd7a079c4ef0abe 0x255c06784ff0166 0x1b7c3ad8231010a)))) (q (q (q (w 0x125424c8997129e 0x1d5448f86630a26 0x1f443e0855f0696 0x2163e583270faa) (w 0x2ce42985f111c5 0x18e431b83671881 0x14fc29c85d481ef 0x7be20d8240827f)) (q (w 0x30e25387c90186 0x5ac041810d05fd 0x197c47b80d70eca 0x188a0fac84b072e) (w 0xa2c3b2801702fa 0x164c26a41f78e1a 0x734575816683f7 0x3da0ffc72b0976))) (q (q (w 0x7bc3c440f7894e 0x103a0f7c4a7025e 0x2543ce420182e2 0x1f240b281108407) (w 0x446009884102be 0x1efc15e827f11d9 0x81633186df0fba 0x36408d80010d21)) (q (w 0x189c44e804901a2 0x1f72000c65f0d06 0x5f408540498912 0x2f041928323037e) (w 0x197c365870707e6 0x93c335874d027e 0x149c2cd8a8281a3 0x3bc15b8751049a))))) (q (q (q (q (w 0x1d9449582730226 0x1b2c47b80d70e1a 0x4fc34487330cbe 0x366335874d049e) (w 0x123416a811305d5 0xa2c495817d0382 0x7ac32f86cb01ae 0x19ac3a6824f027e)) (q (w 0x15041ae800081df 0x3bc3e587c1064e 0x1ccc2f8859b0bf2 0x4fc2ea8d630d12) (w 0x1d3429385d9085a 0x60f5824f0cd6 0x272077c5771159 0x1f2400f81f50186))) (q (q (w 0x197c47b82930026 0x2dca061c4310dfe 0x8ac356410b865a 0x42c04788b9056e) (w 0x214c15c8a5b009a 0x213442080750186 0x4c423884b0a5a 0x1a2439986630dbe)) (q (w 0xbe4083404d937e 0x1f5c29985c1160e 0xaf40b687b6811f 0x4fc047852701a2) (w 0x60c335874d049e 0x3744df801313fa 0x19ac3a683c509de 0x30e026824f137e)))) (q (q (q (w 0x1e7c03881f70139 0x8141bc859b0bf2 0x197c36588f70526 0x175409f86890e66) (w 0x1c6127866b0e9a 0x376009801f1345 0x139c29b85611395 0xf542fb83cf0bf6)) (q (w 0x21844fe89cd14b6 0x1fac42f88670f96 0x4fc34487330526 0x44e335874d049e) (w 0xad42e080f7050d 0x149c06887d501de 0x93c09f82930306 0x114a068c66b0e9a))) (q (q (w 0x36207bc7dd064e 0x3dc386828b002e 0x101c25d8177013a 0xa4c070807500e2) (w 0x1b2c47b86630dbe 0x17bc2ec84230cbe 0x44c05180d10baa 0x1874127866b0e9a)) (q (w 0x28c06885d501ba 0x19ac3a680130226 0x30c026824f137e 0x1c62538176802f) (w 0x15942fa83930475 0x115c03888650b86 0x17bc2cc85970846 0x27345c585d70bb2)))))) (q (q (q (q (q (w 0x1fac42f886113fa 0x93c09f89e30526 0x23a061c66b0e9a 0x2c94069408f8ffe) (w 0xa4c009801f0fb6 0x35c23e85c081a7 0x278c149809d131e 0x19ac3a6824f027e)) (q (w 0xa4c06980ee81b3 0x34c03880d881a7 0x17642ea84230bde 0x93c09f808f01a2) (w 0x134061866b0e9a 0x23e00989bf002e 0x219c42c84b310c1 0x1c406e40c390be))) (q (q (w 0x17642ea84230bde 0x19ac3a680d101b2 0x5c06180a3049e 0x23c00986890e66) (w 0x270a00bc04d137e 0x5ac1cb8ac5052e 0x26fc425884d108a 0x4c00f898e809b)) (q (w 0x26fc335874d03d6 0xf1402681ff049e 0x26fc335874d0026 0x13600b81eb02be) (w 0x4c42889330165 0x198c3ad82930222 0xc1a038c04d002e 0x153421681c3034a)))) (q (q (q (w 0xf542ec85f90f86 0x27f44e68bdd0b36 0x1fac42f886710c2 0x1a2439989e30526) (w 0x19ac3a6824f027e 0x1d3400f8134811f 0x4c4df804d0cd6 0x59420787968147)) (q (w 0x80a059c15f0fae 0x58c06b800107ba 0x2b62000c1eb02ca 0x275c1e781a50ac2) (w 0x296c3e1854d0e32 0x1f7464083d5064e 0x1d9c29385d90002 0x1a2439989e30cc6))) (q (q (w 0x1d34127813f03d6 0x1fc3ea40018cd6 0x23c07080b30002 0x1c4051800f03d6) (w 0x4c4df8017009a 0x1e1c27e82988003 0x1f8426a8b690a3a 0x2104331873f094e)) (q (w 0x26fc42688530b2a 0x7a00bc013003e 0x13600987c90222 0x1f740b2840f0f39) (w 0x1cc4000407182be 0x4c00f87c88003 0x45414282e880ff 0x44df82931006))))) (q (q (q (q (w 0x1fc051c0f9011f 0x23e2d6808e81a3 0xa4c09780a90279 0x1a2439984310dfe) (w 0x212c4df85310002 0x16041e8819881a7 0x1c343b280430d5a 0x212c069809d01ae)) (q (w 0x1ccc21886810b2a 0x198c36f80750d12 0x1134197832d0526 0x211c3f3807f0c3a) (w 0x214c4df884d0002 0x1f24009884101a2 0x1d94025810a81a7 0x67c04e8a5b0afe))) (q (q (w 0x1f240698549002e 0x1ccc21886810b2a 0x287c39282930d12 0x403f861d089a) (w 0x1d43f38847109a 0x21044df86630dbe 0x13406888530026 0x4c00f87ca802f)) (q (w 0x229463780aa8097 0x4177819d1536 0x26fc33186df01c2 0x23447d404d802e) (w 0x12c25d809502da 0x5c41f2404b8026 0x43405483b1013a 0x41c37c86c910b2)))) (q (q (q (w 0x5c00082930f96 0x26fc29884310dfe 0x1cc402580130f56 0x7c06583bc8097) (w 0x26fc00084fb0026 0x1fe4df808f0526 0x132046c0fd0fb9 0x13603f804b0e62)) (q (w 0x13c404380490139 0xbdc28e84e10616 0x414984bb02da 0x1b7c026804b002e) (w 0x197c47b86630ece 0x1f44280404980fe 0x21e3ee87d70f82 0x2fc3dc87a10a01))) (q (q (w 0x124102832706f2 0x13430e86630ece 0x400b804b00fe 0x280c1764049937e) (w 0x1f742c887dd0f3a 0x17bc1fc81d08097 0x199c512851f0276 0x1f6c24985030196)) (q (w 0x1240af872b164a 0xa4c4df800109f6 0x13600980a3003e 0x12b427385670eed) (w 0x63422e8bf307d2 0x152411585090dee 0x1d0419380cf13ae 0x1f443ee8085083a))))))) (q (q (q (q (q (q (w 0x1f6c3e587d70f82 0x5c149801f164a 0x4c48f894f0e66 0x7ac331875b0dbe) (w 0x17fa03fc9bf0092 0x72428e832909c2 0x16540b38c3d0976 0x219c3e582f7081e)) (q (w 0x2160f5815f10c2 0x91c28e89d90c4d 0x142429a84e104fa 0xc9c2ca80bf0bfe) (w 0x38404280710166 0x247c4a7807f0c3a 0x5c00082930026 0x134024800f02be))) (q (q (w 0x1f7c0e94001937e 0x2c1c49d401790ca 0x3a430c4049916a 0x1362af87cb166a) (w 0xe6c42c83d106d1 0x684684407f8026 0x26fc2c38196810b 0x11046bd89db0f76)) (q (w 0x7c00087c6811f 0x2a4c3ba40a38026 0x26bc2d185bb0342 0x1f6c2af89bf0fae) (w 0x239c009801f0faa 0x21da054c0a30d1a 0x82c23d802f04a2 0x2b9c209801b072e)))) (q (q (q (w 0x1f3c0f284490b76 0x25a43e887c10152 0x239c491891f134a 0x28c2188a890d1a) (w 0x1f6c2af85a50efa 0x1f243ea86630e7e 0x6e009801f0f96 0x24d438384f9008d)) (q (w 0x26bc2dd8cbd059a 0x1f2c3ed89bf0fae 0x1f54331875b0e7e 0x1a344738013003e) (w 0x1122051c01b0146 0x6c05e80a3025e 0x1cfc54485a50efa 0x1f2c33184310abe))) (q (q (w 0x4c00f87d50fb6 0x1a3447389ae8037 0xec6cd8a7a8147 0x72054c155072e) (w 0x2bb430f40ab8002 0x123c21b83a5076a 0x2fe2538a511602 0x32e3eb8ab90f2d)) (q (w 0x1cb42d380c515bd 0x129c06d83810a32 0x149c278866b0e9a 0x197c47b812f0196) (w 0x1f403080bf017a 0x31600d80ab137e 0x1f541bf812f0f29 0x1f405f80bd018a))))) (q (q (q (q (w 0x2fe00d80ab00c2 0x77430f83b514dd 0x2c0447a848f0876 0x184253807d14a2) (w 0x18605f801b0156 0x254c2e48c410c3d 0x29ba03ec4a7025e 0x1f4064844f0b4e)) (q (w 0x129c055806101ca 0x142030c0bf0036 0x1eac06388e10926 0x4c3e583e5080e) (w 0x1b24294860c80a3 0x1043c3840700d6 0x2a242dd87e70f92 0x16d203ec4c10862))) (q (q (w 0x23a409082b51356 0x1f0c0d087750562 0x248c1cb83b70f2e 0x2fe32f86e90d1a) (w 0x1f0c33282b50109 0x1f5c07b82f11902 0x21632f86e90026 0x4344a989ab0c3d)) (q (w 0x20c36484930846 0x157405f80bd11c2 0xedc3cb85270a9a 0xe5c34688e71246) (w 0x14403e8201010a 0x18434689230b76 0x1f600d80ab137e 0x16942b783ad0395)))) (q (q (q (w 0x1e5411a80730836 0x217c42587fb0402 0x1874009807d0faa 0x6c3468923132e) (w 0xa9c46282b080fb 0x1ac3c382e7005e 0x1f240b083b7017a 0x2a2434689230b76)) (q (w 0x80400d406b8862 0x1e3c3438796817f 0x1a3449189bf076e 0x212062c4310d6a) (w 0x2fc47d80c5137e 0x16ec055801300d6 0x18603e801b00c2 0x217c46e82010181))) (q (q (w 0x23dc03e80610faa 0x6e00d80130cbe 0x38c5ac80f30119 0x82a02bc7db00ae) (w 0x27742928091080e 0x16943be80570b76 0x265c473875b1512 0x1a3433184310abe)) (q (w 0x7c3ed87c90f96 0x15e00d80ab0026 0x50462082a30811 0x129c04784410c7a) (w 0x1043c3406181f2 0x852020c7e70f92 0x31c3ce877b0976 0x1e443cb81990a02)))))) (q (q (q (q (q (w 0x18a2035c61d0efa 0xedc26a80870b26 0x248c4cb861d00d6 0x10423e84f10d1a) (w 0x248c47380510402 0x1842dd84c10d1a 0x6c0558057137e 0x18a40fd87948083)) (q (w 0x265c457820109de 0x212c42f868d0a02 0x7c30e88950ff6 0x26fc45480130faa) (w 0xdda020c01b0082 0xd2a028c74700b6 0x2db43ed8b590416 0x16943be812f0b76))) (q (q (w 0x1f2c346855f132e 0x4c00f80578fb6 0x2184039807e80c3 0x1ae00987cb0f12) (w 0x213411a80730291 0x1f63e488450f0e 0xf4435a82cf00a5 0x1e443cb81170d26)) (q (w 0x14e193877d0f1e 0x19fc59180ff0fad 0x1ac03e8053046a 0x260c02585a70846) (w 0x16c02880a11552 0x26fc298839f094e 0x12e05580410036 0x5600980150f95)))) (q (q (q (w 0x182029c4fb1235 0x1e44280406b8402 0x3dc07080ad06c6 0x14c035813d0092) (w 0x248c39b86e9002a 0x12c2dd868d0cbe 0x14c430e80410026 0x5600d8061137e)) (q (w 0x22a40298501115d 0x12c30e89bf0a62 0x212c3fd8895003e 0x10400a87d510be) (w 0x2aa200ac01b0026 0x6e25384410b4e 0x1f5200ac7310029 0x1cc4009801f00ae))) (q (q (w 0x37c0d882b0803f 0x7c0af840e8083 0x286c0a14049802a 0x12ec1738c3d18d6) (w 0x57c009816705ee 0x400a8069003e 0xe5c6cd40018092 0x1eda009c15514f6)) (q (w 0x29ea00ac7b11332 0x200fc4311512 0x24a45f3404985fa 0x22b415c88ba8097) (w 0x31d43a5898a80af 0x1d6c41c88b3116a 0x6dc41f40618cc6 0x2572035c341055e))))) (q (q (q (q (w 0x419883390e1e 0x1fe000872f00fb 0xc7c05a88d51339 0x1f72042c00112d6) (w 0x149c45740878572 0x23e12c8000811b 0x2048c25f0001 0xccc00040a184c2)) (q (w 0x2b619e80008157 0x205fc33b0001 0x16f400040c583e2 0x32e0958000818f) (w 0x2067c1290001 0xc5400040d1824e 0x366188800081a7 0x206dc1230001))) (q (q (w 0x47c00040dd866e 0x38618c800081bf 0x2074c31d0001 0xd0c00040ef8636) (w 0x3de18f800081e7 0x207ec3170001 0x7b400040ff84ca 0x4462ac80008217)) (q (w 0x2089c3390001 0x9a40004115866a 0x46e1318000822f 0x208fc30f0001) (w 0xc4c0004121867e 0x49e51180008247 0x2094c2370001 0x1e04000412b973a)))) (q (q (q (w 0x2d605a8000826b 0x209dc0490a09 0xa74000413d9846 0x5061558000827f) (w 0x20a1c71b0001 0x1da4000414999ae 0x586373800082ab 0x20b5c8eb0001)) (q (w 0x3d400041718346 0x5de1a4800081eb 0x20c1cac90001 0x6a400041999222) (w 0x67e1368000833b 0x20d1c3890001 0x18d400041a58356 0x6ae52480008353))) (q (q (w 0x20dfc92f0001 0x16a400041c1845e 0x6b60d680008387 0x2040c0810001) (w 0x24dc0004025804a 0x2600480008393 0x20c8c1910001 0x259400041cb87fe)) (q (w 0x74e133800083a3 0x20f2c6d90001 0x258400041ed8472 0x6e60dc800083e3) (w 0x20f9c1f30001 0x714000405580aa 0x7d62178000838b 0x201fc03f0001))))))))) (q (q (q (q (q (q (q (q (w 0x154c00041f792d6 0x61e0c3800083f7 0x2019c0330001 0x29640004203886a) (w 0x8266ca8000840b 0x2015c02b0001 0x1c000420b8592 0x83e0248466800f)) (q (w 0x7f20b7c16f0001 0x247400040498092 0x62e8800083fb 0x26404d856d0bb1) (w 0x111c0e74099819a 0x22ea04dc187018e 0x2f9a066c8b30a36 0x84e2f08803023e))) (q (q (w 0x177208ec11d09b5 0x102a10bc0d909a6 0x35c386829f00da 0xaa210cc6cb11ee) (w 0x1854075421b840e 0x1ec0ac82f0843b 0x87e32f88f700da 0x8741138365002d)) (q (w 0x198c36f821f01d6 0xb943198080843b 0x2064628080843f 0x15b441f8c9d0ba5) (w 0x88e50588ac8443 0x88c2f881e9115d 0x8b619080e083d3 0x24608f80911101)))) (q (q (q (w 0x20fa117c0f301d1 0x3a2118c8370572 0x8de03582338642 0x8e608f8b570bd1) (w 0x8ee41b8b9b1061 0x8f6095804b01c1 0x124c245424181e6 0x10a44df82108487)) (q (w 0x122c06480b8848f 0x149c1d980488173 0x1cdc45788b51406 0x197c47b81470d1a) (w 0x42c0158186849b 0x1b2408680f68057 0x122127c0bd004a 0x1261e88527058a))) (q (q (w 0x42c1094251828e 0x2fc090830c8427 0x26dc49a41a38346 0x3144cd818684a7) (w 0x2164df808484ab 0x190a12bc0b504aa 0x9662778917155a 0xedc4ad89af0f2d)) (q (w 0x13c082870d07f6 0x239c21886ff0d02 0x6dc02b41058d1a 0x884082828300c2) (w 0x3bc249832104b2 0x1b7c544874d169a 0x19ac21180b1087e 0x61c4ce86630862))))) (q (q (q (q (w 0x27405a81e3018a 0x136a042c08504ae 0x232082c4ef08de 0x3bc12281310cde) (w 0x18402b806b0642 0x19ac3a686630dbe 0x108c21b81050212 0x78c062899d0ee2)) (q (w 0x2d404280050392 0x13ac21e84d880d7 0x14c40a181b8810b 0x26ac0148a9d0c4a) (w 0xa604284410ab6 0x2b7a046c1110135 0x13bc4d583510e8a 0x8646518b4c8137))) (q (q (w 0x10c432f804f1512 0x5fc0058cd3013a 0x9140fb8029024e 0x4a40c4809b0846) (w 0x26fc298808d01ee 0xe74313400b80d6 0x740e5816d0c36 0x3dc12280290016)) (q (w 0x1ac4df8531011a 0x62404d8b570aa2 0x80c046812901ee 0x1ac4df8531010a) (w 0x136c30985188017 0x124c04dc4f1010b 0x2742188a89169a 0xa4001899d0846)))) (q (q (q (w 0xe03589bf0016 0x2e277811d0ca1 0x2182035c11f1101 0x92c1b041098d56) (w 0xc84084811d8326 0x198c36f80ef03e2 0x244093c68d0e6e 0x42c4df818703c6)) (q (w 0x49c482804a8123 0xc4df8091000a 0x1f5a025c10b03c6 0x2232043c7d5010e) (w 0x24644588930572 0x6ac0588ba713b5 0x52058c1870222 0x37405b803b0f8a))) (q (q (w 0x274214822101ae 0x1d342188a890162 0x12c04880870cd6 0x5600189bf03c6) (w 0x1844de8b9b0de1 0x78c04880150077 0x26fc34687370096 0x71c13740158006)) (q (w 0x5e400281ab120a 0x1cdc0f180910076 0x1f3a01dc9bf0d1a 0x2c63ea87d71736) (w 0xc025803b0029 0x47201dc1a9002b 0x2182025c6630dbe 0x216442f87cb04a2)))))) (q (q (q (q (q (w 0x3a404983210096 0x1bfc34080150392 0x26fc34687370862 0x18205bc03b0006) (w 0x1b7c01d80b7046e 0x5401f89bf0cc6 0xee0968866802b 0x124c0a786671121)) (q (w 0x195c4bc8a9d0b26 0x80c15a85ef0bbe 0x7c41d780f500b6 0x1d6c0f180550226) (w 0x2aac66980c50cc6 0x2de08581d3061a 0x270207ac9c50c4d 0x476418883f0336))) (q (q (w 0x110c1b682b501ea 0x13c4128245023e 0x74c1868aab016e 0x42c0f180150006) (w 0x52205bc0c50a62 0x1c3400e40f58142 0x108c48c8a4e824f 0x47c02581cf10b2)) (q (w 0x10c435a863b0642 0x2fa42008144825b 0x16c096890d0cae 0x49a096c0050a62) (w 0x49e04e84310d02 0x256c49582bf07c9 0x10c437f812704ee 0x4c604e865f0d96)))) (q (q (q (w 0xbc30d892b0039 0x27445e82450262 0x1432f86cb025a 0x31429880b703f6) (w 0x3d600a80f50006 0x11c017805b00cd 0xef44db87cb0e0e 0x1d6c39f87d50fb6)) (q (w 0x2dc00180f50cc6 0x165401d4047802a 0x26d42638581019a 0x5f404f84c90e06) (w 0x1c3410780830086 0x1a0432f80d70eca 0x1a3439b84311512 0xee33186df0ec2))) (q (q (w 0x10e06b8077041d 0x31c03bc6c30471 0x143a04fc1110406 0x3d608f80cd96ae) (w 0x1834096c2d1020d 0x3042af805c8287 0xad43138153149e 0x256c1c781e1082a)) (q (w 0x1c4c01c85730a32 0x176c25482df19f2 0xe621886b50d02 0xe430d81070c4d) (w 0x57406281110286 0x5dc0778245023a 0x25f4211843901ea 0x11c04f81e300b6))))) (q (q (q (q (w 0x540628531016e 0x16142b940398006 0xdc15a861b03c2 0x284098892b061a) (w 0x10c0d088bd048a 0x10c434085310216 0x14062865f0d96 0x27c01c811d013a)) (q (w 0x2dc29881e3002a 0xde0628003008e 0x1f743e78c11029d 0x363443340398fae) (w 0xc8445c886510be 0x176331873f0406 0x27e254816d1895 0x91404f88ff08d5))) (q (q (w 0x3d40bb80ef03aa 0x27e113897d0872 0x19a41f982b71679 0x2f7463384f700ea) (w 0xec29d835502fa 0x27406b87650086 0x7402e8011013e 0xe401b82270ec2)) (q (w 0x197c36f873f0d02 0x2dc02386630862 0x14c40f180150006 0x7e409d4015818a) (w 0xf440a78bf50766 0x21840a380190b2a 0x6dc42c885f10ce 0x1a04331873f0dbe)))) (q (q (q (w 0xc8400e81a90862 0x13c052401981d2 0xc4df80f30032 0x540748321007e) (w 0x5611888388007 0x174c08c863f0445 0x108c24980210952 0x70c0da8a73155a)) (q (w 0x13bc5f386570bde 0x1e5200cc66b0e9a 0x8639487970572 0x1b243af8107080e) (w 0x21c218868102b2 0x78c0868019002a 0x31400181230216 0xb6057802c8033))) (q (q (w 0xf201bc23b1071 0xbc148802d032a 0x12a45f382071102 0x1d7c0978020805b) (w 0x129404e8159005a 0x2f421886b50d02 0x4343648037020e 0x6434687370162)) (q (w 0x78c062810b0246 0x12c41540198006 0xbe0688002805b 0xa0c0eb80ab1325) (w 0xde190895b036e 0xee02782530fb5 0x217c43080450091 0xb40db810910b2))))))) (q (q (q (q (q (q (w 0x198c36f83210226 0x1a3439b84310dfe 0x56404c85b1137e 0x1d3421886810d92) (w 0x44c05289bf0cd6 0x4340e2823d0642 0xbc4df80190006 0x6dc08a8282805b)) (q (w 0xde4ad8321006e 0xdc09585c90915 0x2f408384a9025e 0x743648159013a) (w 0x64001810d094a 0x1ad434086630dbe 0xb401789bf0862 0x198c3ad802d0076))) (q (q (w 0x101c1ce4019937e 0xb604e88d70d92 0x274218868104f5 0xee06680e0806f) (w 0x434364812d0039 0x64017805b0006 0x2c940bf836c807b 0x3642f78957056a)) (q (w 0x108c0e780010aa2 0xf43e78137099e 0x1ad4298801903a2 0xbc331875b0862) (w 0x64df8003021a 0x19c270841515f1 0x1f5c3e78b77102e 0x27401b87d50fb6)))) (q (q (q (w 0xbc21886b50002 0x6001810d137e 0xe007815f0249 0x244195814d0df5) (w 0x8fa00cc1eb001e 0x29941a281ed171a 0x640f1803f0026 0x147429084e1082a)) (q (w 0x35c001801f0926 0x7ac0af8055009e 0x1bfc000800f00d2 0x4e4df84311512) (w 0xe4df80030001 0x2e6c00cc3d7115d 0x124c39580610122 0x42405880d70716))) (q (q (w 0x19ac000806903d6 0x4c4df868d0e6e 0x714120402f8006 0xf601781e3137e) (w 0x28c49a80191115 0x7ac03080c3057e 0x1cdc331875b00d2 0x26fc01e80438d1a)) (q (w 0xbc0f1803f0006 0x1442009c0010026 0x10543208b370492 0x14842f8866f09c2) (w 0x124c24a8c670a3a 0x91c00f8a8b0106 0x13c06b800300de 0x7ac007815f00aa))))) (q (q (q (q (w 0x1d6c39f800100d2 0x1a3447386630ece 0x4344df866b0e9a 0x1cac02140038026) (w 0x91c0378b4d0926 0x43400180d10e16 0x2a2435a88e70026 0x7ac00784310d1a)) (q (w 0xca001c9bf0002 0x1940b3401382be 0xbe0af820b01e6 0x25417c8493078d) (w 0x56c28e403383d6 0x35c0198661082e 0xce03481eb02be 0x1f543ed80090099))) (q (q (w 0x26331873f0066 0xc4df80010026 0xdbc146850e8027 0x57c0698123071a) (w 0x8140bf80e08067 0xcc0f280df01ba 0x26fc298800102be 0xc00480130006)) (q (w 0xc32000c001137e 0xe08581f508d2 0x27143068ab90041 0x21c00a800302f6) (w 0x42c218868100fa 0x264df800103c6 0x4e00081730005 0x281a00ac08b0fa9)))) (q (q (q (w 0xce3ea87cf130e 0x3aa009c0130351 0x183403682771a52 0x74083865f0d96) (w 0x11e42a58588807b 0x1f5c3e78a0718da 0x1bfc39b803d0faa 0x9da021c4310d1a)) (q (w 0x1a043648159020e 0x34400940458862 0x41c4e28022808f 0x743648037017a) (w 0x1fc34687370066 0x2402389bf021a 0xc32004c0010026 0x8e08581230e1e))) (q (q (w 0xce40182171249 0x1b24016810700c5 0x1260878156808f 0x2f41ce84a712e9) (w 0x136253883a8097 0xf3c26b84e109e5 0x20c20684230796 0x13404e8c8111c2)) (q (w 0x12463689cb0ac2 0x1f5c3ee8c110dba 0x1bfc3b387d10faa 0x18742188663008e) (w 0x26fc08684a10096 0x3e401980cb0776 0x11e00080090026 0x11601b80510089)))))) (q (q (q (q (q (w 0x5fc1b8817b0085 0x73c492824501b2 0x1f3c09b84cf0846 0x43421886b5008a) (w 0x4d401183bb0942 0x26fc023801301f2 0x272004c0010012 0x4e24984a7169a)) (q (w 0x2a244ce84230136 0x44df80b50862 0x7742d3402381a2 0x32453780438e76) (w 0x2ab40e14047894e 0x3bc0138be68093 0x4023809d01e6 0x9e0e28023137e))) (q (q (w 0x169c02184630375 0x1912021c4a70e76 0x2aa41c187ad0772 0x11e25380430452) (w 0x2444cc80191151 0xc8428582188033 0x197c07b80e9048a 0x7406b801903c6)) (q (w 0x1ccc06184311512 0x40138047013a 0x8c00489bf123e 0x40138047002a) (w 0x2d82013c023137e 0x9bc2558bd30382 0x8a409e86c9089e 0x12406480bd014e)))) (q (q (q (w 0x43425380b90086 0xdc3854043838a 0x40218049813a 0x244df891f12d2) (w 0x10e013810d0046 0x43402180470091 0x26fc48f8969004e 0x8e01180090002)) (q (w 0x26fc2f080330015 0x177c358402781f2 0x2141f881ad0842 0x13c44df84d909b6) (w 0x2b6c07c84030532 0x4a019c0010046 0x73417d842302d2 0x2912019c0010066))) (q (q (w 0x235c3eb87dd166a 0x146404e84150532 0x134016401b8036 0x6c26981cf018e) (w 0x26fc2018027021a 0xcc06580f90012 0x1f72021c0010046 0x17bc02187d7110a)) (q (w 0x6c27084d30aa2 0x3e420189bf0012 0x4340008023004e 0xb4213401b8066) (w 0x129c25d809d0096 0xcc086801b0926 0x3ea00dc0010046 0x249427d82150252))))) (q (q (q (q (w 0x9e07c89bf0426 0x5b408c899103dd 0x1bfc34080ef0642 0x1ac40dd402d8862) (w 0x177c016801c8067 0x147455485a70066 0x181c4d6402d80b6 0x22e2019c299083e)) (q (w 0x20c5ee8c670a46 0x73c07784230642 0xf401881868087 0x5b41d181d901da) (w 0x18e4635857503be 0xa7c14d81a1056a 0x17bc0218245022e 0x14640198c3d0eb2))) (q (q (w 0x197c365806d0a3a 0x49c01b8153003a 0x26fc013802d013a 0x2401180f90036) (w 0x2974635403d8002 0xfdc0218421048a 0x17bc32f86cb0066 0xa6a024c6bd0eb2)) (q (w 0x5dc12285711a1a 0x80411281390086 0x1d642f780490a42 0x1b2c00e803d0d7a) (w 0x49c01b865f02a6 0x3e4004802d013a 0x8c00d8027137e 0x78c074402d8002)))) (q (q (q (w 0x1f7422680390642 0x1f043e887d70f96 0x2430e8027005a 0x401189bf0036) (w 0x221415e87b8804f 0xd5412284c50536 0x319c0e78037003a 0x4c24084231902)) (q (w 0x17bc1e08a890d96 0x1d641ce84310cbe 0x12c425d809d00a6 0x85200ec493094e) (w 0xb649284fb01f6 0x43401b82f50089 0x1cfc1008358806f 0x1f2c3ee85950cc6))) (q (q (w 0xeec01680370fae 0x3e400d801d004e 0x40048023137e 0x6e0af81ca8013) (w 0xa3a001c0030351 0x2cc0388a4506b6 0x1a3439b81ff0186 0x1974464888c803b)) (q (w 0x154001810d0df6 0x10540f5800f003a 0x57c28e84e10a42 0x1d9c39f84310d6a) (w 0x6c4df80038cc6 0x7a00ec0010012 0x6c24984bb073a 0x3c0f58001003a)))))))) (q (q (q (q (q (w 0xd141c2401d8012 0x2214059401f88d2 0x21e428383e50e52 0x1af43ac85ef003e) (w 0x147420a803309c2 0x14c0f5815f0a42 0x6c21886ff001e 0xdca00fc9bf01f2)) (q (w 0x8040b3402382fe 0x18bc0e781170046 0x12ec00987590846 0x10c4544801f0962) (w 0x7407c81350036 0x4004815f001e 0x1cf4259880c8003 0x462004c7f519d6))) (q (q (w 0x1c1c15a82cd1906 0x3407e83210506 0x7615088c48027 0x9142ec81e90d31) (w 0x4144ce81970846 0x1d3405d811104aa 0x7e00080290cd6 0xac4011c6330345)) (q (w 0xad4166811901c6 0x91400580170e0e 0x7dc07b83210b42 0x2ec00f803f01d2) (w 0x4006800f0052 0x7e0c584be802f 0x1db41c0811f011a 0x17c1f1845f0cae)))) (q (q (q (w 0x427784db010a 0x4444ce80170a62 0x1e741a08796804f 0xa6078840705a6) (w 0x1c1c15a80230551 0x4440c3819f0412 0x340b883210506 0x14c404680270002)) (q (w 0x582011c9bf0036 0x9c01180050ee2 0x5c29880010222 0x1d140054005937e) (w 0xd043dc400b9356 0x8ac11a80290f7e 0x22e416582cd058e 0x2c141801b0e0e))) (q (q (w 0xfc07480f70642 0x3414980050332 0x3fa002c001137e 0x1c1a005c08f00d6) (w 0x2c0fe40178112 0x2e08589bf0002 0xe3c097802103cd 0xad40ed81af0062)) (q (w 0x65c073813f033a 0x21c04881b106d6 0x44df84310dfe 0x1e6c2b587948043) (w 0x68415a81af025e 0x61c0c1815501ca 0x239c39b81090042 0x26fc00680870d1a))))) (q (q (w 0x44408581e3000a 0x6fa010c0010016 0x401080ff00ee 0x8600589bf0a62) (w 0x106450180350a89 0x3540d984cf00de 0x6421481510296 0x10c435a8a8903d6)) (w 0x24434687371712 0x8e335874d0f16 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1884342),(1,75264266383184937754714145),(2,136354878677146),(3,12282314866),(4,7342856269032351456740853595570291),(5,1139547060603019418),(6,1581239),(7,1761313),(9,343045836670791520349449268988086984794144),(10,76170960747895909501526046),(11,6752310062975195512864),(12,56829608566450733451068774290731294742),(13,1794081),(14,76171514150198876986204275),(15,614083851607424046614829219975),(16,1117019165854883994),(17,343045836670828669130056669838088262115346),(18,136901480046743),(21,136901479981202),(23,139103925960737),(29,76171477238712273909137522),(31,1117019162834845816),(32,101167351931015),(35,9298280535915297955955),(43,76171477256676090655367210),(55,614087780763497368844293627930),(60,9731956875),(61,9731956871),(64,76171514150199427010551923),(67,9298212981913973768222),(71,12282405043),(72,76170960747895902857543722),(75,1121514516997644435),(84,6937198172229635205717515674771478),(86,16980091061),(88,109416420787298205161570334),(93,1035948325248606362),(95,1548469),(97,896344759403363214934991069248),(103,14698111123),(104,1794203),(105,12013887643),(108,12685041819),(109,1269899),(111,1269907),(112,12617924778),(116,12617859226),(117,96768433111182),(119,12617924762),(121,2072765),(123,11946770586),(127,12282388594),(128,6752269527285920596103),(129,11879653521),(132,896339319089546939019681071146),(133,1417387),(136,1400971),(140,14429650968),(141,12282388627),(144,1548461),(145,12684976283),(159,100617327837352),(160,100616723824794),(172,1288047087694594062),(176,9298276030114297864306),(179,105563317993505),(181,76171477045021203363840114),(183,12282126450),(186,1400999),(192,93469830946951),(194,70730204191747825176412186),(195,11476811910),(198,14905419600110310195234),(199,92918531571846),(200,16980041901),(203,118209782366343),(204,100616723710066),(206,101167351906442),(210,120408805400723),(211,7932924208294927843466),(216,12282290311),(217,8634112174271494750222),(245,704545),(249,1017933376915955826),(255,139104932593697),(260,100617327558790),(264,886440030163260558108099764314),(269,42041865983692434746237959704195285107),(270,185597008928021759326335911850177774993984976444456986),(271,16711606441),(278,11946770493),(279,16979935386),(281,11409768509),(289,118211594076249),(291,886440030015632560117227642963),(294,41875428520590413591103544066293620742),(295,9187302800907787567135),(296,60154341842211525943437458256076988434),(369,100616656593031),(390,98967590625448),(416,563016481593188412),(432,1441187618913452064),(456,16711745681),(458,98967590600871),(477,124255217016946),(481,70730646814484620961529886),(514,104584702257691367991140371),(536,428),(587,11879686289),(623,8080637785666051260531),(635,14942272545964605792262),(664,15705358563),(683,1441253589946597408),(710,828762946549137542),(725,130307833036972),(783,9298280537014675341427),(793,12282306727),(815,432),(818,1139547610358931637),(821,420),(823,13651153631026661179442),(832,3514655),(838,424),(858,3514715),(865,124259109585010),(868,17594266632214),(884,3547457),(895,3514703),(898,9298194907592080949304),(899,35738154893344),(920,231),(923,3481963),(934,3449203),(952,70730241085215083955568755),(959,86446830142526372316717082),(965,1666451723256750181),(1033,7505115550092362133623752429551632),(1088,76473708729631534216478835),(1139,3481959),(1144,100617260548153),(1146,69521278376613707965841523),(1150,101167352135703),(1233,1135043453391888414),(1246,8486484121854327742506),(1247,235),(1251,12765664862997775466522),(1281,1135035763588563019),(1348,3514711),(1366,15906570445),(1369,101167352037399),(1408,1049465171444301974),(1455,74961333740315296645193758),(1476,199027308847139),(1516,864790096045736000),(1604,139104060399804),(1636,968375087236792467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4240118175002d 0x340f1868d0e6e 0x9e190853103e6 0x61c0f581b1002d) (w 0xc840138093080a 0x2a24340809101de 0x1cdc08484310d6a 0x7cc00681e30d1a)) (q (w 0x1e32013c5310002 0x106c0d940299026 0xd04441402d80e6 0x67405e80a910fe) (w 0x14c40f98707056a 0xc600084311512 0x13dc3bf85951379 0xc4196832f031a))) (q (q (w 0x10c43408015049a 0x1cdc5c4800d0212 0x19ac3a6878b0d1a 0x26fc298800103e6) (w 0x7ac20280228063 0x1ad454486810122 0x9c00a40238862 0x2c010853103e6)) (q (w 0x9e4df8001000a 0x6f400882e30061 0x8c013813f0412 0x840f980150122) (w 0x78c08581110016 0x1400089bf0a62 0x23d2008c22f0017 0xb3408c804101c6)))) (q (q (q (w 0x8cc3834021856a 0x4c08d8021004f 0x1cdc061803f001e 0x4e00681990d1a) (w 0x4fa010c6330281 0x822018c103092e 0x84075807b00f2 0x91401680290062)) (q (w 0x44009801501ee 0x2c0cc866b0e9a 0x1600089bf000a 0x7ac43f825110f9) (w 0x2a2439b80190122 0x2f40d286810dfe 0xab404384310d1a 0x5bc16d8665012e))) (q (q (w 0xac186813f0126 0x87c4df81e30216 0x2c0430f400b8002 0x3aa008c4a70176) (w 0x137c3b88059003a 0x4fc0c8820d0022 0x3a407b811b004a 0x3da008c199043e)) (q (w 0x1dea009c191027e 0x59425b84bb0722 0xe4df800302c6 0x3dc04082b5004d) (w 0x5439b80c30006 0x4400980470d1a 0x1410f800b0332 0x164df8001001a))))) (q (q (q (q (w 0xe041c3801f1559 0x32240c385ab032e 0x42c4df8001019e 0x46002812301a6) (w 0x4e0cb8cc90b19 0x43405e802f0d91 0x640ba821a8033 0x3434687370162)) (q (w 0x26fc00080d303c6 0x4400281230216 0x7cc0ba81a68033 0x14c400080110032) (w 0x140698111137e 0x6606880048023 0x1c1200ec0571165 0xad415280af0486))) (q (q (w 0x65c0d38013030e 0x1406981110002 0x7e11385568027 0x37c0c381b10565) (w 0x4c01186c9017a 0x4340438019003a 0x400280d303c6 0x5aa009c011137e)) (q (w 0x4400981610776 0x4444df85310002 0x3644404011800a 0x3cc0704013811e) (w 0x26fc00880050026 0x4400380010322 0x2d7c00a40138002 0x7447e86c8803b)))) (q (q (q (w 0x197c3748361056a 0x44002810d045a 0x1cdc00980190186 0x400689bf0d1a) (w 0x6040808166803b 0x2fc0908009031e 0x26fc000800d0266 0x1406d80df02be)) (q (w 0x4400c801d01c2 0x2634687370026 0xf0a00ecab30d91 0xad400e40219346) (w 0x8e00681b1043a 0x1ba400e801f01d5 0x1a040ac806d0cbe 0x36c104401d8862))) (q (q (w 0x23c008810d0046 0x914010800501b2 0x344df80130012 0x19bc501401f8002) (w 0x84412389c700de 0x7c00781eb01a2 0x1d3400482450042 0x1a3433586b511ce)) (q (w 0x434000800d0862 0x2600989bf000a 0x2407f86c30075 0x26fc29880010026) (w 0xe5400b40098022 0x38419080ad17b2 0x22008c00d0322 0x7fc008400b8016)))))) (q (q (q (w 0x23c2008c21f001a 0x30c00a8707049e 0x3419080d1008e 0x240058011000a) (w 0x26fc000868d0e6e 0x612009c00b01c2 0x3c00d80150006 0x400680110026)) (q (w 0x24002810d137e 0x2c00080070016 0x614001801c800f 0xa8400c8047002a) (w 0x3fc09f81910102 0x26fc006800b000e 0x2410f8005021a 0x7310002))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  intro h23 h31 h39 h56 h59 h61 h78 h79 h95 h97 h112 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4008,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),(R u98 Z1950 98),Z2990⟩,⟨⟨Z377,Z4121,Z377,Z377⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3337⟩,⟨Z612,Z1453,(R u112 (R u78 Z2370 78) 112),Z3688⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4029 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u119 Z1171 119),(R (R Z2060 u103 103) u120 120),Z3091⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1369,Z2252,Z3488⟩,⟨(R u78 Z651 78),Z1500,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3771⟩,⟨Z917,Z1792,Z2778,Z3920⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4050,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1222,Z2102,(R Z3198 u61 61)⟩,⟨Z516,Z1403,Z2276,Z3560⟩,⟨(R u78 Z719 78),Z1535,(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u18 Z972 18),(R u98 Z1838 98),(R u56 (R Z2881 u55 55) 56),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4074,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1268,(R u98 Z2148 98),(R u63 Z3265 63)⟩,⟨Z547,Z1427,Z2329,Z3615⟩,⟨Z782,(R Z1629 u31 31),(R u56 Z2653 56),Z3864⟩,⟨Z1021,(R (R Z1900 u97 97) u103 103),Z2958,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4014,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),(R u39 Z1969 39),Z2995⟩,⟨⟨Z395,Z4126,Z395,Z395⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3424⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R u63 (R u39 Z2396 39) 63),Z3719⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R u119 Z2730 119),Z3903⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1196,Z2076,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1388 u95 95),(R u112 Z2256 112),Z3495⟩,⟨Z663,Z1507,Z2511,Z3786⟩,⟨(R Z940 u23 23),(R u34 Z1800 34),(R Z2800 u120 120),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4058,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,(R Z2111 u97 97),Z3220⟩,⟨Z521,Z1411,(R Z2297 u61 61),Z3578⟩,⟨(R u78 Z723 78),(R u78 Z1540 78),Z2594,Z3833⟩,⟨(R u18 Z983 18),Z1850,Z2912,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4081,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1280,(R u98 Z2158 98),(R u63 Z3271 63)⟩,⟨(R Z559 u79 79),Z1432,(R (R Z2355 u14 14) u48 48),Z3619⟩,⟨(R u78 Z814 78),Z1644,(R u56 Z2665 56),Z3874⟩,⟨(R Z1044 u23 23),(R u34 Z1910 34),(R Z2962 u123 123),Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4018 u23 23),Z88,Z88⟩,(R u82 Z1115 82),(R (R u39 Z1983 39) u55 55),Z3004⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,(R u82 Z1334 82),(R (R Z2222 u111 111) u123 123),Z3446⟩,⟨Z631,Z1479,(R u63 (R u39 Z2402 39) 63),Z3739⟩,⟨(R u82 Z902 82),(R u39 Z1751 39),(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u56 Z1200 56),Z2086,Z3117⟩,⟨⟨(R u65 Z452 65),Z4159,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1392 u95 95) u123 123),(R u112 Z2261 112),Z3501⟩,⟨(R u78 Z701 78),(R Z1525 u14 14),(R Z2537 u97 97),Z3801⟩,⟨Z960,(R u34 Z1811 34),(R u127 (R u119 Z2850 119) 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1254,Z2117,(R (R Z3224 u125 125) u128 128)⟩,⟨Z528,Z1415,Z2307,Z3589⟩,⟨Z729,(R u78 Z1546 78),(R (R Z2619 u55 55) u59 59),Z3842⟩,⟨(R u82 Z999 82),(R u39 Z1866 39),Z2932,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z305,Z4093,Z305,Z305⟩,Z1286,Z2166,Z3319⟩,⟨Z565,Z1438,(R u112 (R u78 Z2359 78) 112),Z3639⟩,⟨(R u112 (R u78 Z818 78) 112),(R (R Z1656 u95 95) u128 128),Z2693,Z3882⟩,⟨Z1064,(R u98 Z1932 98),Z2966,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4024 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1156,(R u56 (R u39 Z2017 39) 56),Z3016⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1363 u31 31) u59 59),Z2231,Z3463⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3756⟩,⟨(R u82 Z910 82),(R u39 Z1764 39),(R u56 Z2757 56),Z3915⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,Z1211,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u78 Z498 78),Z4166,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1398,(R u112 Z2267 112),Z3521⟩,⟨(R u78 Z713 78),Z1530,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z966,(R u98 Z1828 98),(R u56 Z2873 56),Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4069,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1262,(R u34 Z2128 34),(R Z3228 u125 125)⟩,⟨Z532,Z1423,(R (R Z2325 u111 111) u125 125),Z3596⟩,⟨(R Z748 u31 31),Z1618,(R u119 Z2633 119),Z3854⟩,⟨(R u82 Z1009 82),Z1877,(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z329,Z4116,Z329,Z329⟩,(R u18 Z1297 18),Z2179,Z3327⟩,⟨Z597,Z1444,(R u78 Z2365 78),Z3680⟩,⟨(R u112 Z822 112),(R u34 (R u1 Z1668 1) 34),Z2700,Z3886⟩,⟨(R u18 Z1077 18),(R u98 Z1943 98),Z2972,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4011,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),(R u39 Z1959 39),Z2991⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3339⟩,⟨Z613,Z1455,(R u112 (R u78 Z2371 78) 112),Z3706⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u119 Z1174 119),Z2064,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4150,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1370,Z2253,Z3489⟩,⟨(R u78 Z652 78),Z1501,(R (R u112 Z2487 112) u128 128),Z3773⟩,⟨Z926,(R (R Z1793 u97 97) u103 103),Z2787,Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1225,Z2103,(R Z3199 u61 61)⟩,⟨Z517,Z1404,Z2281,Z3572⟩,⟨(R u78 Z720 78),(R u78 Z1536 78),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u18 Z974 18),(R u98 Z1839 98),(R u56 (R Z2882 u55 55) 56),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4076,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1273,(R u98 Z2151 98),(R u63 (R u56 Z3266 56) 63)⟩,⟨Z548,Z1428,Z2335,Z3616⟩,⟨Z783,(R Z1630 u31 31),(R u56 Z2654 56),Z3866⟩,⟨Z1023,(R (R Z1901 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4015,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R u39 Z1971 39),Z2997⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R u63 Z2398 63),Z3721⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2732,Z3904⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1197 56),Z2077,Z3111⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1389 u95 95) u123 123),Z2257,Z3496⟩,⟨Z664,Z1509,Z2512,Z3787⟩,⟨Z948,(R u34 Z1801 34),(R Z2802 u120 120),Z3925⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,(R Z2112 u97 97),Z3221⟩,⟨Z522,Z1412,(R Z2299 u61 61),Z3579⟩,⟨Z725,Z1541,Z2597,Z3835⟩,⟨(R u18 Z985 18),Z1852,Z2920,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1282,(R u98 Z2160 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨(R Z560 u79 79),Z1433,(R u112 Z2356 112),Z3620⟩,⟨(R u78 Z815 78),Z1649,Z2671,Z3875⟩,⟨(R Z1046 u23 23),(R u34 Z1916 34),(R Z2963 u125 125),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4019 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1119 82),(R (R u39 Z1984 39) u55 55),Z3012⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,Z1341,Z2223,Z3447⟩,⟨Z632,Z1481,(R u112 Z2472 112),Z3741⟩,⟨(R u82 Z906 82),(R u39 Z1752 39),Z2753,Z3911⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u56 Z1201 56),Z2088,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2262 112),Z3505⟩,⟨(R u78 Z703 78),Z1527,(R Z2538 u97 97),Z3803⟩,⟨Z961,(R u34 Z1813 34),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1256,(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z529,Z1418,Z2309,Z3591⟩,⟨Z735,Z1548,(R (R Z2620 u55 55) u59 59),Z3847⟩,⟨(R u82 Z1000 82),(R u39 Z1867 39),(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4097,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1287,Z2170,Z3321⟩,⟨Z572,Z1439,Z2361,Z3641⟩,⟨(R u112 (R u78 Z819 78) 112),(R (R Z1657 u95 95) u128 128),(R Z2694 u120 120),Z3883⟩,⟨Z1072,(R u98 Z1936 98),Z2968,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4026 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u119 Z1159 119),(R u56 (R u39 Z2021 39) 56),Z3017⟩,⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),Z2232,Z3464⟩,⟨(R Z640 u14 14),(R (R Z1496 u95 95) u125 125),(R u112 (R Z2483 u111 111) 112),Z3763⟩,⟨(R u82 Z912 82),(R u39 Z1765 39),Z2762,Z3916⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z1213,Z2094,Z3177⟩,⟨⟨(R Z509 u66 66),Z4167,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1399,(R u112 Z2268 112),Z3524⟩,⟨(R u78 Z716 78),(R u78 Z1532 78),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z967,(R u98 Z1829 98),(R u56 Z2875 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4071,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1264,(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨Z536,Z1424,(R (R Z2326 u111 111) u125 125),Z3602⟩,⟨(R Z749 u31 31),Z1620,(R Z2644 u123 123),Z3858⟩,⟨(R u82 Z1010 82),Z1886,Z2946,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z332,Z4117,Z332,Z332⟩,(R u18 Z1299 18),Z2185,Z3328⟩,⟨Z599,Z1446,(R u112 Z2367 112),Z3683⟩,⟨(R u112 Z823 112),(R u34 (R u1 Z1669 1) 34),Z2719,Z3895⟩,⟨(R u18 Z1081 18),(R u98 Z1944 98),Z2977,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1103 82),(R u39 Z1962 39),Z2992⟩,⟨⟨Z383,Z4123,Z383,Z383⟩,(R u82 Z1319 82),Z2200,Z3341⟩,⟨Z614,Z1464,(R u78 Z2374 78),Z3716⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),(R u119 Z2727 119),Z3901⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4032 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1176 u95 95),Z2065,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1375,(R u112 Z2254 112),Z3491⟩,⟨(R u78 Z653 78),Z1502,Z2488,Z3774⟩,⟨Z937,(R (R Z1795 u97 97) u103 103),Z2788,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1235,Z2106,(R Z3200 u61 61)⟩,⟨Z518,Z1406,Z2283,Z3574⟩,⟨(R u78 Z721 78),(R u78 Z1538 78),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u18 Z981 18),(R u98 Z1840 98),(R u56 (R Z2883 u55 55) 56),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4077,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1274,(R u98 Z2154 98),(R u63 Z3268 63)⟩,⟨Z554,Z1429,Z2337,Z3617⟩,⟨Z785,(R Z1631 u31 31),Z2656,Z3868⟩,⟨Z1032,Z1905,(R (R Z2960 u123 123) u125 125),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1113 82),(R (R u39 Z1979 39) u55 55),Z2998⟩,⟨⟨Z402,Z4128,Z402,Z402⟩,(R u82 Z1329 82),(R Z2220 u123 123),Z3439⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1198 56),Z2080,Z3112⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1390 u95 95) u123 123),Z2258,Z3498⟩,⟨(R Z670 u79 79),Z1513,Z2513,Z3789⟩,⟨Z949,(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3926⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R Z2114 u97 97),Z3222⟩,⟨Z524,Z1413,(R Z2300 u61 61),Z3581⟩,⟨Z726,(R u78 Z1542 78),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u82 Z997 82),(R u39 Z1854 39),Z2921,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,Z1283,(R u98 Z2161 98),Z3317⟩,⟨(R Z561 u79 79),Z1436,(R u112 Z2357 112),Z3632⟩,⟨(R u112 (R u78 Z816 78) 112),(R (R Z1654 u95 95) u128 128),Z2681,Z3880⟩,⟨Z1051,(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4020 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2011,Z3013⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1344,Z2226,Z3460⟩,⟨Z633,Z1490,(R u112 Z2474 112),Z3745⟩,⟨(R u82 Z907 82),Z1754,(R u56 Z2755 56),Z3912⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,(R u56 Z1202 56),Z2089,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u78 Z486 78),Z4161,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1394,Z2265,Z3506⟩,⟨(R u78 Z705 78),Z1528,(R Z2539 u97 97),Z3805⟩,⟨Z963,(R u98 Z1826 98),(R u56 Z2871 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4065,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1259,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z530,Z1420,Z2320,Z3593⟩,⟨Z746,Z1606,(R u119 Z2621 119),Z3848⟩,⟨(R u82 Z1007 82),(R u39 Z1868 39),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4099,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u18 Z1290 18),Z2172,Z3323⟩,⟨Z588,Z1440,(R u78 Z2362 78),Z3665⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),(R Z2696 u120 120),Z3884⟩,⟨Z1074,(R u98 Z1937 98),Z2969,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4027 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u119 Z1162 119),(R u112 Z2052 112),Z3071⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1366 u31 31) u59 59),Z2233,Z3465⟩,⟨(R Z643 u14 14),(R (R Z1497 u95 95) u125 125),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3765⟩,⟨(R u82 Z914 82),Z1780,(R u56 Z2767 56),Z3917⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4048,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1214,Z2096,Z3194⟩,⟨Z512,Z1400,Z2269,Z3553⟩,⟨(R u78 Z717 78),Z1533,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z970,(R u98 Z1836 98),(R u56 Z2878 56),Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4072,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,(R u34 Z2134 34),(R u63 Z3235 63)⟩,⟨Z542,Z1425,(R Z2327 u125 125),Z3613⟩,⟨(R Z750 u31 31),Z1623,Z2647,Z3860⟩,⟨(R u82 Z1011 82),Z1887,Z2947,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4118,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3333⟩,⟨Z606,Z1447,(R u112 (R u78 Z2368 78) 112),Z3684⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u18 Z1083 18),(R u98 Z1948 98),Z2978,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1107 82),(R u39 Z1965 39),Z2994⟩,⟨⟨Z392,Z4125,Z392,Z392⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R u63 Z2394 63),Z3718⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R u119 Z2729 119),Z3902⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4033 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2067,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1381,(R u112 Z2255 112),Z3493⟩,⟨(R u78 Z654 78),Z1504,Z2499,Z3784⟩,⟨(R Z938 u23 23),Z1799,Z2799,Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4057,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1236,Z2109,(R Z3201 u61 61)⟩,⟨Z519,Z1407,Z2294,Z3575⟩,⟨(R u78 Z722 78),Z1539,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u18 Z982 18),(R u98 Z1841 98),(R u56 (R Z2884 u55 55) 56),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4078,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1277,(R u98 Z2157 98),(R u63 (R u56 Z3269 56) 63)⟩,⟨Z558,Z1430,(R (R Z2351 u14 14) u48 48),Z3618⟩,⟨Z794,Z1643,(R u56 Z2664 56),Z3873⟩,⟨Z1043,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4017 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1114 82),(R (R u39 Z1982 39) u55 55),Z3003⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,(R u82 Z1332 82),(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨Z630,Z1478,(R u63 Z2401 63),Z3735⟩,⟨(R u82 Z901 82),Z1746,(R u119 Z2739 119),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,Z2083,Z3113⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1391 u123 123),Z2259,Z3500⟩,⟨(R u78 Z700 78),Z1515,Z2525,Z3800⟩,⟨Z951,(R u34 Z1810 34),(R u127 (R u119 Z2847 119) 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R Z2115 u97 97),Z3223⟩,⟨Z525,Z1414,(R Z2302 u61 61),Z3582⟩,⟨Z728,(R u78 Z1545 78),(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R u82 Z998 82),(R u39 Z1855 39),Z2922,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z302,Z4091,Z302,Z302⟩,Z1285,(R u98 Z2163 98),Z3318⟩,⟨(R Z563 u79 79),Z1437,(R u112 Z2358 112),Z3635⟩,⟨(R u78 Z817 78),(R (R Z1655 u95 95) u128 128),Z2682,Z3881⟩,⟨Z1063,(R u34 Z1922 34),Z2965,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4023 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R u56 (R u39 Z2014 39) 56),Z3015⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,Z2227,Z3462⟩,⟨Z634,(R Z1494 u95 95),(R u112 Z2476 112),Z3749⟩,⟨(R u82 Z909 82),(R u39 Z1763 39),(R u56 Z2756 56),Z3913⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,Z1210,Z2091,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u78 Z497 78),Z4165,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1395,(R u112 Z2266 112),Z3517⟩,⟨(R u78 Z707 78),(R u78 Z1529 78),Z2541,Z3806⟩,⟨Z964,(R u98 Z1827 98),(R u56 Z2872 56),Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1260,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨Z531,Z1421,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R Z747 u31 31),Z1617,Z2623,Z3849⟩,⟨(R u82 Z1008 82),Z1872,(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4114,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u18 Z1293 18),Z2174,Z3325⟩,⟨Z590,Z1441,Z2363,Z3670⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1666 1) 34),(R Z2699 u120 120),Z3885⟩,⟨Z1076,(R u98 Z1942 98),Z2971,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4028 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u119 Z1168 119),(R u112 Z2055 112),Z3086⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2250 112),Z3467⟩,⟨(R u78 Z650 78),(R (R Z1499 u95 95) u125 125),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3769⟩,⟨(R u82 (R Z916 u66 66) 82),Z1781,(R u56 Z2768 56),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,Z1216,Z2097,Z3195⟩,⟨Z513,Z1401,Z2273,Z3559⟩,⟨(R u78 Z718 78),(R u78 Z1534 78),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u18 Z971 18),(R u98 Z1837 98),(R u56 (R Z2880 u55 55) 56),Z3939⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4073,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,(R u98 Z2145 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z546,Z1426,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z777,(R Z1628 u31 31),(R u56 Z2652 56),Z3861⟩,⟨(R u82 Z1012 82),Z1898,Z2948,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z363,Z4119,Z363,Z363⟩,(R u18 Z1305 18),(R Z2193 u59 59),Z3335⟩,⟨Z607,Z1452,(R u112 Z2369 112),Z3686⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3898⟩,⟨(R u18 Z1087 18),(R u98 Z1949 98),Z2989,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
