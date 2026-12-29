import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 113261375242286) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 128654538801323) (lf 14832738445) (lf 206715971371064)) (node (lf 5570453523) (lf 102266796671155) (lf 16443449557) (lf 3178801)) (node (lf 85231410240267290920763402) (lf 11584834534455804051498) (lf 6241755165) (lf 3375457)) (node (lf 10805780625) (lf 127007486189767) (lf 7047274537) (lf 9664225296))) (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 5436465229) (lf 3260675)) (node (lf 47830836387863) (lf 16443154611) (lf 118761685926086) (lf 3326265)) (node (lf 85837127663781805736230924) (lf 4094124061) (lf 6376054815) (lf 3391851)) (node (lf 30239724216359) (lf 5436416009) (lf 129758144512202) (lf 113259898847256))) (node (node (node (lf 112161730035853) (lf 15704342595) (lf 112161730035853) (lf 112161730035853)) (lf 96768768688294) (lf 63228026200147) (lf 3211543)) (node (lf 14429905047) (lf 11437260579666835947558) (lf 5973286937) (lf 3227973)) (node (lf 1302559) (lf 4228309023) (lf 106994141370980030466244642) (lf 3473779)) (node (lf 15503646887) (lf 50032947060747) (lf 7315529777) (lf 119857237147676))) (node (node (node (lf 114910844559497) (lf 15369715802) (lf 114910844559497) (lf 114910844559497)) (lf 11879653521) (lf 133055538430163) (lf 3309861)) (node (lf 7969822186296669536392) (lf 3825655833) (lf 120410684874907) (lf 3457359)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3473789)) (node (lf 15637749897) (lf 5436448843) (lf 134156727763122) (lf 126454441230366)))) (node (node (node (node (lf 1368215) (lf 15369355310) (lf 1368215) (lf 1368215)) (lf 4094009387) (lf 5436465227) (lf 7852499005)) (node (lf 46731190542357) (lf 1482805) (lf 16443416725) (lf 3162419)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 121510666338508) (lf 3490145)) (node (lf 417827) (lf 15503794375) (lf 1049465172316979368) (lf 9664503824))) (node (node (node (lf 614411) (lf 117660227125306) (lf 614411) (lf 614411)) (lf 15906218125) (lf 5436465169) (lf 3350935)) (node (lf 47832446984211) (lf 16443220149) (lf 1777753) (lf 3473723)) (node (lf 121506572230805) (lf 12685107381) (lf 6241787937) (lf 3539307)) (node (lf 10846928735012546469922) (lf 14027399367) (lf 1941613) (lf 15369175064))) (node (node (node (lf 5301854225) (lf 13825253454) (lf 5301854225) (lf 5301854225)) (lf 1450033) (lf 50033618214931) (lf 3244315)) (node (lf 84628054252200188107210772) (lf 101717107957927) (lf 119311441666201) (lf 3162439)) (node (lf 2214846487) (lf 12685025441) (lf 133056612303075) (lf 3408249)) (node (lf 7046766631) (lf 58829979607051) (lf 202317387923504) (lf 128653330300956))) (node (node (node (lf 936845489248239752) (lf 15435874405) (lf 936845489248239752) (lf 936845489248239752)) (lf 63225610018867) (lf 7852433491) (lf 3309863)) (node (lf 32437673631771) (lf 12416639157) (lf 990912328639266970) (lf 3342675)) (node (lf 2214830105) (lf 1745101) (lf 128108608643271) (lf 3408255)) (node (lf 58827831877675) (lf 7315529805) (lf 7852679221) (lf 12214255651)))) (node (node (node (node (lf 22541666230281) (lf 102266795671606) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 114912858300615) (lf 208914994659388)) (node (lf 117110136316053) (lf 7852171315) (lf 48934106488855) (lf 3408183)) (node (lf 119859250954395) (lf 102816351084699) (lf 778331) (lf 3309923)) (node (lf 1417385) (lf 15503909063) (lf 59930565173291) (lf 133050571571216))) (node (node (node (lf 15944059559947) (lf 126456320278586) (lf 15944059559947) (lf 15944059559947)) (lf 34637904994347) (lf 663569) (lf 3547567)) (node (lf 100615985504407) (lf 34638441930803) (lf 729175) (lf 3277117)) (node (lf 103914386137229) (lf 103916399599773) (lf 1585318752055656480) (lf 3441009)) (node (lf 11745435815) (lf 15638077641) (lf 7315742765) (lf 86871887822876))) (node (node (node (lf 5301985311) (lf 133054732320846) (lf 5301985311) (lf 5301985311)) (lf 3288702993) (lf 102158438002440724053245970) (lf 3408159)) (node (lf 101715094462613) (lf 101167352135830) (lf 1794139) (lf 3162443)) (node (lf 87971601793174) (lf 1515681) (lf 893029) (lf 3506553)) (node (lf 89464347826477860678582280) (lf 120410416455883) (lf 64329148424243) (lf 100066161770526))) (node (node (node (lf 1543675923) (lf 16241279077) (lf 1543675923) (lf 1543675923)) (lf 63225610002451) (lf 7852499029) (lf 3244331)) (node (lf 50031738724379) (lf 12416622745) (lf 6241869901) (lf 3473751)) (node (lf 88521357631633) (lf 1630279) (lf 127558852821158) (lf 3539327)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 134706416615636) (lf 14630469667)))) (node (node (node (node (lf 11342585993) (lf 119858981978166) (lf 11342585993) (lf 11342585993)) (lf 12684992683) (lf 13960339654) (lf 3162371)) (node (lf 1237015) (lf 7852171285) (lf 12617996332616565440534) (lf 3522871)) (node (lf 51129505521691) (lf 102816283967642) (lf 6376087639) (lf 3424615)) (node (lf 1876141) (lf 7047028807) (lf 1630362445917274154) (lf 95667712540696))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 3154468903) (lf 114912656949392) (lf 3211535)) (node (lf 118209782161559) (lf 34638441930775) (lf 729173) (lf 3350935)) (node (lf 8117414157133615939732) (lf 4228341815) (lf 1859683) (lf 3539313)) (node (lf 15503532199) (lf 1663051) (lf 130307900154029) (lf 102265050841116))) (node (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 11879702697) (lf 133605361361107) (lf 3178789)) (node (lf 119309428007049) (lf 31339772813337) (lf 12765570287955625000986) (lf 3457357)) (node (lf 10738720918) (lf 614467) (lf 1941733) (lf 3375485)) (node (lf 12416589993) (lf 119860593524939) (lf 1666395090623021106) (lf 117658348077086))) (node (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 102816619602099) (lf 14832804051) (lf 3408175)) (node (lf 50029859659787) (lf 34638710399019) (lf 6241869853) (lf 3440987)) (node (lf 10805829777) (lf 56630687948871) (lf 860263) (lf 9663963152)) (node (lf 129204361732267) (lf 14832771277) (lf 7852597305) (lf 16241279011))))) (node (node (node (node (node (lf 1237129) (lf 117659421818926) (lf 1237129) (lf 1237129)) (lf 128655344107691) (lf 15906480269) (lf 206715166064696)) (node (lf 1220629) (lf 133053122248883) (lf 14564368533) (lf 3211569)) (node (lf 85232590957988797898440714) (lf 11584834534455804051482) (lf 761885) (lf 3408225)) (node (lf 725166411895472272) (lf 13893181639) (lf 860233) (lf 113259361976336))) (node (node (node (lf 106507) (lf 133053121708086) (lf 106507) (lf 106507)) (lf 15906250925) (lf 5436465225) (lf 3285391)) (node (lf 47832447000599) (lf 12685090997) (lf 118761685926038) (lf 3359035)) (node (lf 121506840682651) (lf 4094074909) (lf 6375989279) (lf 3441003)) (node (lf 56628003282983) (lf 7047159881) (lf 129758144512170) (lf 117657945423896))) (node (node (node (lf 3154255883) (lf 16241279043) (lf 3154255883) (lf 3154255883)) (lf 11812593834) (lf 50033483997203) (lf 3375385)) (node (lf 1253401) (lf 11437260579666835947542) (lf 729113) (lf 3260741)) (node (lf 18144022454295) (lf 4228243487) (lf 133606435250403) (lf 3506547)) (node (lf 1384489) (lf 58829979639883) (lf 7047094321) (lf 10469810204))) (node (node (node (lf 114910844690577) (lf 126458467762266) (lf 114910844690577) (lf 114910844690577)) (lf 797232803100295312) (lf 1744981) (lf 3326245)) (node (lf 7969822190145161576584) (lf 3825639449) (lf 120960977617098) (lf 3490127)) (node (lf 2214846489) (lf 1679561) (lf 1612345848116297766) (lf 3506557)) (node (lf 1400875) (lf 6241755211) (lf 133605831098546) (lf 128653464518686)))) (node (node (node (node (lf 1630359) (lf 126455514972206) (lf 1630359) (lf 1630359)) (lf 7315234859) (lf 5436465223) (lf 7315628093)) (node (lf 10182981059645553156114) (lf 3825639475) (lf 9003002018649834406036) (lf 3277107)) (node (lf 120409073901723) (lf 103916399648939) (lf 121510666338460) (lf 3514795)) (node (lf 811043) (lf 127008023109831) (lf 128108407095464) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 119859250413626) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 663629) (lf 3449251)) (node (lf 47832447049751) (lf 16443154581) (lf 5973401685) (lf 3506491)) (node (lf 103914386186381) (lf 12685107373) (lf 5973352481) (lf 3285391)) (node (lf 10847144907794660253730) (lf 14564270279) (lf 893035) (lf 126454038577176))) (node (node (node (lf 5301985297) (lf 15369617486) (lf 5301985297) (lf 5301985297)) (lf 3288719405) (lf 63227757748243) (lf 3490077)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 119311374647496) (lf 3211591)) (node (lf 2080595991) (lf 1548465) (lf 1876069) (lf 3424633)) (node (lf 3825606697) (lf 99739700883462732043010058) (lf 202317119488048) (lf 133051376877596))) (node (node (node (lf 936845490254913676) (lf 15436914790) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225878454323) (lf 5704933397) (lf 3326247)) (node (lf 50029859676187) (lf 12416639145) (lf 120410617757850) (lf 3359063)) (node (lf 2214830097) (lf 1876173) (lf 128108608413863) (lf 3441023)) (node (lf 32438747488267) (lf 5436448781) (lf 958549) (lf 12482723875)))) (node (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 7315234829) (lf 114363102478534) (lf 208914457788476)) (node (lf 98966516727957) (lf 4094107701) (lf 12617996333166656897094) (lf 3424567)) (node (lf 119859250970779) (lf 103366643826858) (lf 778327) (lf 3342691)) (node (lf 1482921) (lf 1646665) (lf 59930564976683) (lf 85772107743256))) (node (node (node (lf 42332338626571) (lf 128655343566906) (lf 42332338626571) (lf 42332338626571)) (lf 3288719403) (lf 114912858316945) (lf 3383707)) (node (lf 118208171548823) (lf 31339772796967) (lf 5973401625) (lf 3309885)) (node (lf 121506572181645) (lf 12685058205) (lf 1585318752055590944) (lf 3457393)) (node (lf 127005338443943) (lf 15638143177) (lf 893005) (lf 10469269532))) (node (node (node (lf 1216014782356914186) (lf 119861129461846) (lf 1216014782356914186) (lf 1216014782356914186)) (lf 3288670225) (lf 102158438020455122562727954) (lf 3440927)) (node (lf 119307280507017) (lf 101167352037526) (lf 51133398278171) (lf 3244363)) (node (lf 87971601793174) (lf 1450145) (lf 958565) (lf 3539321)) (node (lf 11879653543) (lf 129206509478091) (lf 1666395641519816786) (lf 102265185058846))) (node (node (node (lf 1812111379) (lf 16242221170) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 6241820693) (lf 3309867)) (node (lf 32437673615379) (lf 12416524441) (lf 761947) (lf 3490135)) (node (lf 10805829789) (lf 47834058006599) (lf 127558852591782) (lf 83572547584016)) (node (lf 90068884478223274941366282) (lf 14832738507) (lf 134706416615604) (lf 1876003)))) (node (node (node (node (lf 11342651529) (lf 12214640694) (lf 11342651529) (lf 11342651529)) (lf 11611234445) (lf 13893189830) (lf 3187075)) (node (lf 17044108140563) (lf 12416622771) (lf 119311441748167) (lf 3211577)) (node (lf 51131384569883) (lf 1548349) (lf 6376087631) (lf 3457383)) (node (lf 1876149) (lf 4899528713) (lf 1630361895557480490) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 11142112670088899674150) (lf 1728595) (lf 3244303)) (node (lf 12282224791) (lf 31339772698647) (lf 5973385241) (lf 3547567)) (node (lf 8117414157133615939724) (lf 4228341807) (lf 63229100089443) (lf 3359091)) (node (lf 12282355879) (lf 50033081294923) (lf 130307430383788) (lf 10469531676))) (node (node (node (lf 26939175837705) (lf 128657222615126) (lf 26939175837705) (lf 26939175837705)) (lf 97318524493969) (lf 133605361377491) (lf 3195173)) (node (lf 6789122479188201341064) (lf 3825655861) (lf 12765570287955624935450) (lf 3359055)) (node (lf 10671571094) (lf 680003) (lf 2007269) (lf 3391869)) (node (lf 15637815465) (lf 128656686547147) (lf 133605898215603) (lf 119857371365406))) (node (node (lf 5570224147) (lf 133602945179827) (lf 16443416787) (lf 3440943)) (node (lf 50031738740763) (lf 33539064487963) (lf 761941) (lf 3473755)) (node (lf 88521223381137) (lf 12027664488512367419458) (lf 7047274569) (lf 95667175669776)) (node (lf 129205167038635) (lf 15906513101) (lf 7047159865) (lf 100067235512366))))) (node (node (node (node (node (lf 1368201) (lf 119858445107246) (lf 1368201) (lf 1368201)) (lf 1417261) (lf 1695823) (lf 7852630109)) (node (lf 15944596496403) (lf 133053390684339) (lf 16443482325) (lf 3244337)) (node (lf 102815008792731) (lf 11584834534455803985946) (lf 121510733455517) (lf 3440993)) (node (lf 319523) (lf 127008023060679) (lf 860201) (lf 117657408552976))) (node (node (node (lf 221195) (lf 12482797626) (lf 221195) (lf 221195)) (lf 12684992653) (lf 663631) (lf 3293443)) (node (lf 30238650327059) (lf 12416622741) (lf 118761685827734) (lf 3391803)) (node (lf 86322065875085) (lf 4094009373) (lf 6241853521) (lf 3457387)) (node (lf 56628540153895) (lf 7047028745) (lf 129758144315562) (lf 119856968712216))) (node (node (node (lf 5301739531) (lf 117661569302606) (lf 5301739531) (lf 5301739531)) (lf 11812593830) (lf 63227623530515) (lf 3490073)) (node (lf 31338296188951) (lf 11437260579666835849238) (lf 5973286937) (lf 3293509)) (node (lf 2214846491) (lf 11732412989545260630046) (lf 128658297356515) (lf 3252619)) (node (lf 3288670247) (lf 50033081278475) (lf 202317388120144) (lf 15369207836))) (node (node (node (lf 792721505079361672) (lf 128657491050586) (lf 792721505079361672) (lf 792721505079361672)) (lf 1466419) (lf 5973385299) (lf 3162407)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 120960977617050) (lf 3162451)) (node (lf 2214846481) (lf 1745097) (lf 1612345848116068390) (lf 3359103)) (node (lf 32438747504683) (lf 7315497035) (lf 2007157) (lf 133051511095326)))) (node (node (node (node (lf 1630375) (lf 128654538260526) (lf 1630375) (lf 1630375)) (lf 4094042157) (lf 5302214727) (lf 208914994790492)) (node (lf 99516339658901) (lf 4094074931) (lf 1761367) (lf 3309875)) (node (lf 102265185861787) (lf 103916399648923) (lf 121510666272924) (lf 3539297)) (node (lf 434221) (lf 14430101703) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 12483076154) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 663625) (lf 3482023)) (node (lf 10256777044238889312274) (lf 9002857885867424759956) (lf 5973401685) (lf 3522875)) (node (lf 121506572230797) (lf 12685107357) (lf 1585318752055656528) (lf 3375473)) (node (lf 10847144912192706764834) (lf 15638012103) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 3154370571) (lf 126457662455886) (lf 3154370571) (lf 3154370571)) (lf 3288719401) (lf 63228026183699) (lf 3522845)) (node (lf 84628054252200188107194376) (lf 100617327796375) (lf 119311374549144) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 1548449) (lf 827491) (lf 3449251)) (node (lf 7046832169) (lf 99740291179273090748661770) (lf 1657384043480219696) (lf 10603487262))) (node (node (node (lf 936845490254913672) (lf 15704342629) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284424723) (lf 6241853525) (lf 3424553)) (node (lf 50029725442067) (lf 12416639129) (lf 1810525) (lf 3408215)) (node (lf 2214797329) (lf 1876181) (lf 127008828350631) (lf 3473791)) (node (lf 58827831894059) (lf 7315628109) (lf 958517) (lf 13825064995)))) (node (node (node (node (lf 1188989885655154697) (lf 113261912113206) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 90673421238059478307651596) (lf 114363102478534) (lf 778303)) (node (lf 116560313385109) (lf 7852204085) (lf 12617996333166656897046) (lf 3473719)) (node (lf 1286173) (lf 103366643826842) (lf 778319) (lf 3359079)) (node (lf 1876137) (lf 5436416071) (lf 1630362445917470794) (lf 86871619387416))) (node (node (node (lf 42333143965709) (lf 133053390143546) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 114912858284177) (lf 3211529)) (node (lf 12282175639) (lf 31339772796951) (lf 5973401673) (lf 3244351)) (node (lf 121508719730829) (lf 12684992669) (lf 1585318751787155488) (lf 3482023)) (node (lf 12282306727) (lf 14564270217) (lf 892973) (lf 95667980976156))) (node (node (node (lf 1216014783430656010) (lf 14362124374) (lf 1216014783430656010) (lf 1216014783430656010)) (lf 11215841098488869093392) (lf 120410953392339) (lf 3490079)) (node (lf 101715094446217) (lf 100617260679318) (lf 51133398212635) (lf 3342667)) (node (lf 87971601793174) (lf 103366442483872) (lf 1876195) (lf 3187075)) (node (lf 12416524455) (lf 129207314784459) (lf 1666395641519816754) (lf 10603749406))) (node (node (node (lf 5570207763) (lf 128658296356966) (lf 5570207763) (lf 5570207763)) (lf 92487031301390908245950482) (lf 7852433429) (lf 3326251)) (node (lf 50029859659795) (lf 833265998702641304) (lf 6241869853) (lf 3359067)) (node (lf 88521357598865) (lf 56630151028807) (lf 127008761233574) (lf 85771570872336)) (node (lf 90068884532266470469812234) (lf 15906480331) (lf 134705476960436) (lf 15435874339)))) (node (node (node (node (lf 13490135177) (lf 15369420854) (lf 13490135177) (lf 13490135177)) (lf 15906218155) (lf 1712209) (lf 3195139)) (node (lf 30238247673875) (lf 12685058227) (lf 119311441649815) (lf 3277113)) (node (lf 85837127663781805736280084) (lf 4094124085) (lf 6376087583) (lf 3506535)) (node (lf 125356406571176) (lf 5973352521) (lf 130307900334283) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 1876035) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510375) (lf 50033618231379) (lf 3178773)) (node (lf 14429708439) (lf 30239992635415) (lf 5973385241) (lf 3178821)) (node (lf 8117414155484147122316) (lf 4228341791) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 127005875364007) (lf 58829174317131) (lf 7315726417) (lf 113260167282716))) (node (node (node (lf 97316510998665) (lf 133055269191766) (lf 97316510998665) (lf 97316510998665)) (lf 11879702673) (lf 119861130461395) (lf 3227941)) (node (lf 7969714099905612644488) (lf 31339772715033) (lf 12765570287405265141786) (lf 3408207)) (node (lf 1318945) (lf 811075) (lf 1892455) (lf 3416479)) (node (lf 12416524425) (lf 128657491853515) (lf 134156727894226) (lf 10604027934))) (node (node (lf 3422773267) (lf 133603213615283) (lf 14295916693) (lf 3457327)) (node (lf 50031738707987) (lf 33539064422427) (lf 6241820701) (lf 3490139)) (node (lf 10805813401) (lf 12027736546106405347394) (lf 7047274537) (lf 100065222246416)) (node (lf 129205167055019) (lf 14027432077) (lf 206715971502168) (lf 102266258800686))))) (node (node (node (node (node (lf 1630345) (lf 11677769774) (lf 1630345) (lf 1630345)) (lf 3288703019) (lf 44535523139655) (lf 7852630077)) (node (lf 29139004497941) (lf 133053390700723) (lf 14832803989) (lf 3326257)) (node (lf 120407194837147) (lf 11584825526706189451290) (lf 121510733389981) (lf 3473761)) (node (lf 352291) (lf 14430052551) (lf 7047028777) (lf 119856431841296))) (node (node (node (lf 352267) (lf 113262180548666) (lf 352267) (lf 352267)) (lf 15906349229) (lf 5436465169) (lf 3326211)) (node (lf 47830836371475) (lf 16443187381) (lf 118211594469526) (lf 3440955)) (node (lf 103914386186389) (lf 11658617006051033448476) (lf 6241853473) (lf 3506539)) (node (lf 56628540203047) (lf 99135754527527676485877768) (lf 129207784521898) (lf 10201374744))) (node (node (node (lf 3154370577) (lf 119860592590926) (lf 3154370577) (lf 3154370577)) (lf 11745444006) (lf 63228026216531) (lf 3522841)) (node (lf 84628054144109948558278664) (lf 11437260579116744491030) (lf 119311441764505) (lf 3342661)) (node (lf 34636831121435) (lf 1548473) (lf 133056343867619) (lf 3375481)) (node (lf 3825541159) (lf 58829174300683) (lf 202317388120112) (lf 126454307012636))) (node (node (node (lf 936836693155217544) (lf 133055537627226) (lf 936836693155217544) (lf 936836693155217544)) (lf 32439284441139) (lf 6241820755) (lf 3211559)) (node (lf 1269787) (lf 11511025036863824265240) (lf 120960977551514) (lf 3277139)) (node (lf 18143888220177) (lf 1876169) (lf 1612345298024710182) (lf 3383707)) (node (lf 58827026571307) (lf 6241787981) (lf 958579) (lf 11677319203)))) (node (node (node (node (lf 108862792450184) (lf 133052584837166) (lf 108862792450184) (lf 108862792450184)) (lf 7315267629) (lf 12322848423588720623686) (lf 208914994790460)) (node (lf 117108525703317) (lf 3557187605) (lf 48934106587159) (lf 3359031)) (node (lf 119857371906203) (lf 103916399583387) (lf 121510263619740) (lf 3162467)) (node (lf 10773348927599370633250) (lf 15503843527) (lf 59930565173323) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 15369453626) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 5436416017) (lf 3514795)) (node (lf 10671562903) (lf 1499191) (lf 5973401673) (lf 3244349)) (node (lf 103914654638221) (lf 103916399665309) (lf 12986931216839938277408) (lf 3408241)) (node (lf 100617059377319) (lf 14564335817) (lf 7315742797) (lf 133051108442136))) (node (node (node (lf 5301854219) (lf 128656685744206) (lf 5301854219) (lf 5301854219)) (lf 3288719377) (lf 102157552558725185994768402) (lf 3359007)) (node (lf 84122774184073) (lf 101167352135846) (lf 119311240331416) (lf 3424585)) (node (lf 88521357615255) (lf 1515697) (lf 860261) (lf 3473785)) (node (lf 7046897705) (lf 99740291233316286277107722) (lf 1990771) (lf 95668115193886))) (node (node (node (lf 7674638256168252833928) (lf 15705350250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878470707) (lf 7852466261) (lf 3162411)) (node (lf 50029725442059) (lf 101717107875993) (lf 6241869909) (lf 3424599)) (node (lf 88521357631641) (lf 125358554317000) (lf 127558852821190) (lf 3506559)) (node (lf 58827831861259) (lf 100344827939109294114947084) (lf 134706483601589) (lf 14362001443)))) (node (node (node (node (lf 10268844169) (lf 117659958689846) (lf 10268844169) (lf 10268844169)) (lf 11879686315) (lf 13960339658) (lf 25636356158)) (node (lf 116560313417877) (lf 7852236853) (lf 12617996333166656798742) (lf 3506487)) (node (lf 33537319477275) (lf 103366643761306) (lf 778271) (lf 3408231)) (node (lf 1482925) (lf 5973286983) (lf 1630362445917470762) (lf 10200834072))) (node (node (node (lf 9887797112474236461066) (lf 13825065027) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 4228259887) (lf 114912791199944) (lf 3326221)) (node (lf 14429659287) (lf 34638441930791) (lf 5973401625) (lf 3326271)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1585317652275527712) (lf 3506545)) (node (lf 127005875314855) (lf 15638012041) (lf 7315497005) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 15369683030) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 133605092925651) (lf 3522847)) (node (lf 119309428007061) (lf 1515577) (lf 12765570287955625001034) (lf 3391821)) (node (lf 10738720922) (lf 581699) (lf 1908965) (lf 3219847)) (node (lf 15637749927) (lf 129207314800843) (lf 1666395641519685682) (lf 113260301500446))) (node (node (node (lf 1812127763) (lf 133056342933606) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 14564368595) (lf 3457325)) (node (lf 32437673615371) (lf 1531963) (lf 6241869901) (lf 3391835)) (node (lf 10805829785) (lf 56630687899719) (lf 1908841) (lf 86871082516496)) (node (lf 102816082665643) (lf 13758980237) (lf 7852597337) (lf 15704342563)))) (node (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 5436465229) (lf 3227907)) (node (lf 30238650343447) (lf 12148170901) (lf 118211661586583) (lf 3309881)) (node (lf 85837127663781805736280076) (lf 4094124077) (lf 6376054863) (lf 3359083)) (node (lf 1368103) (lf 7047094345) (lf 129207851638955) (lf 10201096216))) (node (node (node (lf 112161729937549) (lf 15435874371) (lf 112161729937549) (lf 112161729937549)) (lf 96768768688294) (lf 63227757764691) (lf 3277077)) (node (lf 118209782210711) (lf 34638307581975) (lf 729161) (lf 3195205)) (node (lf 8117414157133615890572) (lf 4228309039) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 15503581351) (lf 58829979623499) (lf 7315726385) (lf 117658213859356))) (node (node (node (lf 114910844559501) (lf 14630559834) (lf 114910844559501) (lf 114910844559501)) (lf 11879686289) (lf 133055269994707) (lf 3260709)) (node (lf 7969822190145161576596) (lf 3825655849) (lf 121510733439131) (lf 3440975)) (node (lf 18144022470681) (lf 630857) (lf 57731273482279) (lf 3441021)) (node (lf 15637881001) (lf 1679437) (lf 134156727894194) (lf 15369224222))) (node (node (lf 5570256915) (lf 133603213631667) (lf 14832836821) (lf 3522863)) (node (lf 50031738707979) (lf 32439015923739) (lf 761933) (lf 3318163)) (node (lf 10805813393) (lf 118211393167559) (lf 7047274569) (lf 102264245534736)) (node (lf 102266259734699) (lf 15906611405) (lf 206715971502136) (lf 11677491246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a43dc45b0941 0x21fe212887d8a2a 0x22061ab835d0ac1 0x220e0c2818b0ac5) (w 0x105a442c3af06dd 0xea420b4887883a 0x11c3c648898836 0x22363b387149117)) (q (w 0x19ea327c7670c9d 0x130c3d5488f8e9a 0x105a449c5791123 0x39c18a48958866) (w 0x22663a6874a912f 0x226e3a5874d0e61 0x15ba44ec3af099d 0x13241b7489f8a86))) (q (q (w 0x228e3a687049143 0x229e29a88a58e96 0x15e42fe48a98c02 0x218c07d88309157) (w 0x22be3278700915b 0x22c631987650c2d 0x1c02459c7670e8d 0x1d9c3b248b58ece)) (q (w 0x22e630b88b78e02 0x22343a348bb8a6a 0x15e44558561117b 0x1a8e3b386a2917f) (w 0x1dda460c4310f19 0x1bfc33048c38862 0x23161b0818f0d8a 0x1804463c8b10e8d)))) (q (q (q (w 0x232e316871a9193 0x231c45548cd8ace 0x2346459868e919f 0x17fa469c3d709c5) (w 0xdc420d48c7918e 0x235e24f841a91ab 0x106a46cc1d70b15 0x116c27148db871a)) (q (w 0x237e1f8888491bb 0x1d9c39648e18832 0x172c472c76511c7 0xdba473c5790c2e) (w 0x1d42474c433086a 0x18c432b48eb8c5e 0x23b60fe82468caf 0xb42477c1a70475))) (q (q (w 0x107420c48f184fe 0x23d613f831291e7 0x18bc47bc76f0c2d 0x144c30b48f98caa) (w 0x23f61b8841891f7 0x1d9447d48ff8926 0x12c430087470c66 0x1f3c0fe87d291f7)) (q (w 0x240e21a84189203 0x562482c09905a1 0x5b429a4907815e 0x2dc25249098862) (w 0x144428988529217 0x2386470841a921b 0x243e28885170fb5 0x1a22488c1bf0ae5))))) (q (q (q (q (w 0x9d432c86898eaa 0x2fc0ad4275831e 0x128c24085dc9227 0x15ac2c4491588ae) (w 0xa9c2fa456b875a 0x17b418e860e8b13 0x9342c285c6922f 0xea41d784a49233)) (q (w 0x247647187149237 0x15e42b2891f8b8a 0x226c2e349218b56 0x248e2d585790c06) (w 0x562492c29b0501 0xf5c3e4492786a2 0x15c2494c7c10f7a 0xbc40ce492b837a))) (q (q (w 0x1d6c3ae8702925b 0x24c60598158925f 0x1f3c40180b302a9 0x24d631987589267) (w 0x1b8249bc70b0e11 0x1c2c37146e18e6a 0x24e631586928dc7 0x1f4a49dc8af0a65)) (q (w 0x1d9c37a493d8672 0x1aaa4a0c701127f 0x1d7435249438c5e 0x1bf24a3c651128b) (w 0x18a436349439286 0x252e1c584129293 0x24b23b5c76b0c2d 0x131c450492d85e6)))) (q (q (q (w 0x2536316867c9143 0x21124a7c5131005 0x1f624a8c7d70a42 0x148e4a885230a3e) (w 0x18024a8c51110c1 0x99418148eb91d6 0xb14317869692a7 0x1d3437749558caa)) (q (w 0x25663b386ea92af 0x24e4329495b8e8e 0x257e39a876c92bb 0x19fa33ec6170cfa) (w 0x23ac379467f8c62 0x2586258881691d7 0x1d6a4b1c9590e01 0x18bc32a49658eba))) (q (q (w 0x9dc311868a8c5f 0x215c0ce46238cbe 0x259e35e83608cab 0x18a60c786290cc5) (w 0x198e2aa855b0bbd 0x16924b4c5131051 0x2fc0ac496b83fa 0x1a464a2869092db)) (q (w 0x168a4b7c92f0a6d 0x6f412249718a86 0x25d6289853292e7 0x1c044bbc7670db5) (w 0x1bde3ae86f692f3 0xe2c20c497b8dda 0x25fe1bf841892fb 0x1ff2447c88f0d25)))))) (q (q (q (q (q (w 0x1f4a4c0c7cf067a 0x26064c083430676 0x15ca36fc74d0dbd 0x6f41234983837a) (w 0x261e2238862930b 0x15e42b2498990ee 0x172a4c6c7e11317 0x15e44c6891d923a)) (q (w 0x145c3ec498d8fc2 0x14ec3f1498f8a26 0x145c4c9c7e51323 0x265e14f8096932b) (w 0x17724ccc5170fbd 0x1dba4cdc5550ab6 0x9e4189499d8e16 0xfc421c499f8652))) (q (q (w 0x268620c841b075e 0x200a4d1c62d0e65 0x89c2d249a58962 0xfec2dd49a78432) (w 0x1d9c38f49a98ab2 0x10624d6c7471357 0x7b418249af871e 0x65c17a49b18642)) (q (w 0x92412249b38322 0x1cfe3a6873e936b 0x1cea4dbc8e30e3d 0xe3420c49b98ece) (w 0x2cc0b781549377 0x20640d38862937b 0x27064dc872c937f 0x14da39dc9350e75)))) (q (q (q (w 0x1d1c3014935914a 0x17244db85989387 0x1844315875e936f 0xa8c18a49c58e96) (w 0x25943a449c78536 0x272e0fb82429393 0x18624e6c10b02ad 0x432c89cf8eaa)) (q (w 0x130c30049d1831e 0x1cf63ae873c93a7 0x1d1a4eac8d10581 0x25a4ebc5d51372) (w 0x5dc3d049d98906 0x186c30c800093b7 0x186e0b981568c33 0x1c7e319871f0b2d))) (q (q (w 0x994319868f0585 0x259439749dd8e8e 0x2786005841893bf 0x80a4f1c5e70bad) (w 0x11e428749e5842e 0x27a628a885093cf 0x13924f5c5151029 0x145442349ed8216)) (q (w 0xb843ca49ef8a22 0x1854137830893e3 0x18c631886ac93e7 0x274a356c3d70b41) (w 0x130c49a89d385c2 0x27d60d38566926b 0x1d622a3c5550a8d 0x140c30649f78d46))))) (q (q (q (q (w 0x27ee316869493f3 0x21124fec3d70835 0x24341eb89ff8a26 0x22943014a018a2a) (w 0x180a502c5371407 0x238c36d4a078af2 0x145428b87d691c7 0x282e48783d71413)) (q (w 0x67c506c1e3048d 0x28460fe8242941f 0x1e52509c4310b95 0x145c3e84a158a2e) (w 0x286613785d8942f 0x19624ffc51513fd 0x286e0c786e50eaa 0x1f8a50ec5170f9d))) (q (q (w 0x1cd43924a1f8a2e 0x27cc2cd86a90e4b 0x87e10f82428d53 0x74c1214a218432) (w 0x27ee4fd871a9447 0x1e8a390c75d0e41 0x192512c2e102ee 0x18c41804a2784c2)) (q (w 0x28ae0d382c09453 0x276a516c5151099 0x1b924edc2e10a2a 0x28be35e86e58eaa) (w 0x281621885791409 0x1af4368c7550da1 0x13aa518c3610796 0x9242e44a3387ae)))) (q (q (q (w 0x28de2d58612946b 0x56a51cc9590e59 0x116c2754a3b8012 0x28fe2d585c8947b) (w 0x106a520c74d0e31 0x342534a438716 0xdba523c009148b 0x246c2518a4988fe)) (q (w 0x3420a4a4b87f2 0x22ce45986da949b 0x8ec2b185910b8d 0x1aa629d86a88b23) (w 0x8ea527c38d094d 0x2946162888f911e 0x1bb2529c47906dd 0x12dc3004a558eba))) (q (q (w 0x26d64da85ca94af 0x1642348c6910585 0x18b4396867b0e36 0x1a4c34a86330c56) (w 0xb842bc82c50d1e 0x16622c8c1a70c2a 0x9bc348462b8e4a 0x1af2316c61513e6)) (q (w 0x18ce1b08001139e 0x32c04480850026 0x274233dc1670192 0x158a348c26704da) (w 0x1a4e2bc81a7123a 0xb5248ec2a90be9 0xcac18b49cf84fe 0x200428f880294b3))))))) (q (q (q (q (q (q (w 0x185444782c68a3f 0x1464402488f834e 0x15542a24a5b9006 0x297628a884e8a8b) (w 0x143252fc5151001 0x14d2285c50b06d2 0x1c2c39b4a618862 0x299622d84a294c7)) (q (w 0x1772533c8a11215 0x11642728a69890a 0x29b61eb841294d7 0x29be3fd80470ef9) (w 0x14c2311c623031d 0xfcc2724a71915e 0x2840a64a7389d6 0x179c4644a758a42))) (q (q (w 0x29e645c853094ef 0x135c53dc6f70ed1 0x14442798a7d8c2e 0x4417280ca94ff) (w 0xeec1e286329503 0xec41d485729507 0x2a1e1ed84e2950b 0x1762544c10b0629)) (q (w 0x17f2545c59b05fe 0x15bc2ee85770bca 0x2a3e2d58594951b 0x2a4624b89630a69) (w 0x2a4e07d833d0299 0x2a56224843d0c65 0x53254bc8af0a69 0x180a54cc33d01d2)))) (q (q (q (w 0x229e2bc84c3114e 0x136a54dc38b094d 0x288c1234a9d89e6 0x2a7e3b486169447) (w 0x14c2550c3b9082d 0x1b52551c4d91282 0x41e686270d72 0x5d60ba8158954b)) (q (w 0x5d2531ca630e11 0xf4444a4aa7815e 0x2aae13f85de9553 0x2ab62bd842d0b89) (w 0x5c4557c10502ad 0x2ace08381569563 0x25e42074ab582e2 0xa6c2f049798a6a))) (q (q (w 0x228c2984ab7854e 0x2a5c0a646ef8dde 0x2a5e21285c49147 0x14c255cc4230a69) (w 0x5e40a84abb8986 0x2afe04c8150957b 0x2b0638885410ac1 0x1bca561c1630f31)) (q (w 0x125c4cec617133a 0x23e647c8a92958b 0xb4a563c50314f1 0x29e2177c1b505de) (w 0x2b2e4c08ac989e6 0x2b363ad875d0ed1 0x2b463068acf8c2e 0x1e62363c6c706c1))))) (q (q (q (q (w 0x2b4e062815d01be 0x1804298849705ae 0x1d743a487030dda 0x1224279860d0eb6) (w 0x125a56ac5e50902 0x183404c875b14aa 0x29562f284f315aa 0x1bac2b382bf092d)) (q (w 0x1c0438587670e3a 0x5c06d42bf8e12 0x2b5e3ac860e95ab 0x15c256cc3410ff5) (w 0x2b762b78adb801a 0x150c2dd81910b16 0x257c38d4adf86d2 0x257e2bc85610c2e))) (q (q (w 0x15e42b088bd0c05 0x22d434748bd9016 0x27c0b182c30a62 0xdc445e468f8682) (w 0x1db430b4ae1894e 0x257e4af880a95c7 0x183248fc91f0ac1 0x1794279852d125e)) (q (w 0x1d9445a852c95cb 0x15e4212891e916b 0x1bce38586f295cf 0x2b1605583411589) (w 0x16a4574c37915cd 0x185c566861295d7 0x177429c8ae6959b 0x146c1bc8a5515db)))) (q (q (q (w 0x18c43b84aef8b52 0x1712184c6170612 0x202c2bc88ab1136 0x2bce0aa87ce95e3) (w 0x1f3c57ac15d02ad 0x1a6635d869895ef 0x2be630b82c30ee2 0x200257dc0a305c2)) (q (w 0x293c1b8848115da 0x16a406084a70946 0x128400584a295db 0x1f3c05e8ae095fb) (w 0x2bb43fd82e10d1e 0x13cc26387991016 0x178413285dd0a72 0x12a42888afd0902))) (q (q (w 0x1074209468f95fa 0x2004576c37115c3 0x16a45778a5515ca 0x10e2572c80b14ab) (w 0xb4c1aa8a4d0302 0x674111822705da 0x249a526c0b505de 0x58c1aa87cf0596)) (q (w 0x5cc0884aff82ba 0x2ec580c15902b6 0x88c1138aff1596 0x202452687990b76) (w 0x29364028a5b06d2 0x202c5268aef1001 0x2b942f0827f04f6 0x2014347880314b6)))))) (q (q (q (q (q (w 0x185c46a82be949b 0x14b4384870b0ede 0x2002565c417083a 0x177429c8acb15d6) (w 0x29343fd84f314aa 0x2014347880314b6 0x1a3c4d24a4d9016 0x247a347c805149a)) (q (w 0x105c20e841b06e2 0x1d24455491f8af2 0x13cc306875b0eba 0x26944058a4d8bca) (w 0x16742ee848115fa 0x1a3e2d488050d1e 0x1c2438587630c25 0x200252dc53114ab))) (q (q (w 0x16a448f8acb95d2 0x2b961908302923f 0x200248fc91f1015 0x14e448f4ae9882e) (w 0x121457e85dd1006 0x247e34784e308fe 0x17944d2842515e1 0x20042408afd0b52)) (q (w 0x247c2ce83d70bba 0x298c296468f8d1e 0x5e40ac491f8b8a 0x2c56287cf15d7) (w 0x10c43bd841906e2 0x1a2577c7fb083a 0xc440ff4af18032 0x21fc47185c495ff)))) (q (q (q (w 0x1a6416348e3884a 0x202456f868e9607 0x178c15085f48d1f 0x2c164048adf8bba) (w 0x247c1b884a90941 0x2004212857915ce 0x2b2a583c80b082e 0x202c5838803082e)) (q (w 0x2c1e00582d29597 0x14e427985111595 0xfec1fa85a9160a 0x2b2e404868f06de) (w 0x2c16167800905a1 0x26041a0827f0ff5 0x2b2c27188049613 0x1a3c1b783ff07ea))) (q (q (w 0x109448f4acb9012 0x2b7a585c4f3134a 0x1a3c5658b0d8a86 0x2504299468f9012) (w 0x2c3e1fd84169597 0xd04073815d1265 0x1c1c30b84d90a66 0x1cd43cc876d0df6)) (q (w 0x247c24687330986 0x20042128b0b0b8a 0x1a3c21d85a9161e 0x13cc40585790a22) (w 0x129400682d28edb 0x1e6405c892d1267 0x2c2c48f84a90986 0x1fec20b8801084a))))) (q (q (q (q (w 0xfec2dc84f30eda 0x15e428885a91012 0x28e4249476d9016 0x28e621283790b8a) (w 0x14d416b809915a5 0x1bc43838603092a 0x171439987350e9e 0x28e44008417083a)) (q (w 0x11f423b8803134a 0x15e43b6836f08ae 0x1a3c21d85a91012 0x1ed23b6c5111016) (w 0xc6c07381170272 0x5e40354ad382ba 0x2bbc3bd827f1302 0x88c114841d0862))) (q (q (w 0x13cc2dd8a7f123e 0x15e451c88011012 0x26942d4880b0a22 0x11ec2ef83b90876) (w 0xdbc22b88030b3a 0x1db4347880907ea 0x1db6055814c8b3b 0x26942bc8a3915d1)) (q (w 0xdbc28983f507f6 0x201422d84591006 0x10ec2d488090b3a 0x185a2cec80b0d1e) (w 0x1d5435e48e591ca 0x136235ec3610e1e 0x1bd430b8533028e 0x1d743b387690e06)))) (q (q (q (w 0x15820a3c75b0eb2 0x255c24a46f58af2 0xbac167475b8e0a 0x169c57f84e68ed3) (w 0xdbc1fa83ff0b72 0xd8251cc54308b2 0xe442b746c18d82 0x109448f857715d3)) (q (w 0x134422e894b1002 0x2bbe27985430a22 0x17144efc9df0c19 0x2c2e2c58ae895ff) (w 0x15d2574c54315d1 0x2c2c57481d70722 0xfd41fd8aef134a 0x1a3c2d4880906de))) (q (q (w 0x15ba574c59d0a86 0x2c2e2c58aef871e 0x2b72587c54315dd 0xe3c2ba4b118aee) (w 0x150c58781d71627 0x124a585c5431616 0x1ccc1b887350de2 0x162c0eb85c50aea)) (q (w 0x20042128add0aee 0x115c40189a51616 0x10ec2d4880915d2 0x14442ce85430d1e) (w 0x15bc46c85748e67 0x179458885fc91b3 0x1d1c2a18a390bbe 0x144c24986eb0ece)))))))) (q (q (q (q (q (q (q (w 0x201422d8803134a 0xdc4347843b0e66 0x20242ce854311b2 0x1a943ae8a9e8b3b) (w 0x2a82352c3050d1f 0x2b0c3e74733883a 0x2b0e1dc85a49473 0x562574c3d3082d)) (q (w 0x1bfc5604b0b82ee 0x454a86250af6 0x21fc24983c50892 0x1d9c38e86db0dd6) (w 0x14b438487010e16 0x15ee21283790a26 0x14b2375c0fb09b5 0x236a560c49712c6))) (q (q (w 0x2c3e404836f07a6 0xdd4362c6c506c1 0x14e433085610dfe 0x17b40e585dd031e) (w 0x180c2e585e50bd6 0x1d4438e87371156 0x14b42da87090e16 0x2c562128579123e)) (q (w 0x201458bc3d509c5 0x12a458a84ed09e6 0x2c3c4008a5f15fa 0x202c40387e70ffe) (w 0x2c3e404836f07be 0x177258cc51d0c2d 0x25243354b1b8a72 0xadc0e381a906c2)))) (q (q (q (w 0x15842b185eb06ee 0x1c7445586030c2e 0x1c2438587510ede 0xf4c20b841d0a5a) (w 0x26942798b151002 0xf7c40387e70ffe 0x200c28c880b0af2 0x202456f853906de)) (q (w 0x269458a42b7961e 0xfe420b88010a3e 0x20141ea84e309da 0x1f9c3ff8b0f056e) (w 0xdbc1ef880b100e 0x22942fe42b79012 0x147e0b0853086ef 0x185a384c6050a59))) (q (q (w 0x28bc1b0476f916a 0x1bf638586fc916b 0x39c18883090ff9 0x9942d284eb03c6) (w 0x28be05582c29293 0x15ee27985b30af5 0x22aa587c8cf1015 0x247a459c87f1166)) (q (w 0x23cc2964b1d8b66 0x1d943b38b1f8e02 0x13cc4af861706e2 0x26942bd8ae68ecb) (w 0xde440387e70ffe 0x2c243e7495f9006 0x2c8619c87fc9613 0x257e40585cf12bd))))) (q (q (q (q (w 0x1fec591c0bb02b1 0x5cc55787fd0672 0x143658483690a1a 0x2643bd81750f31) (w 0x14c424b8431018a 0x1cd438086f10a5a 0x158438a871b0ece 0x3164058579117a)) (q (w 0x24c05d81050501 0x5e4553815902ae 0x3141b884190872 0x2c24286848b053e) (w 0x134415b83690eca 0x257c40089a509e6 0x17842ee85390b1a 0xf642d040939006))) (q (q (w 0x143605881588917 0x1f9c3ff857b1001 0x18422bdc58d100e 0x1d7c2988a9d15a6) (w 0x1bc627987050df2 0x1be63a6874b1155 0x1c1437887330a59 0x29342bd86f909e6)) (q (w 0x17942448485134a 0x202c15b85cf0126 0xdc44d040939006 0x1d9458480c5154e) (w 0x200427984cd0952 0x1336401858d12be 0x13322bdc68f0605 0x12042ee85e10a72)))) (q (q (q (w 0x202a049c2b70126 0x109458e44cd8dea 0x293a347c579162a 0x22f417087fb017e) (w 0xdc405e84a68de3 0x58c56446f18de2 0x200437887cf1612 0x201c3f387ff0d1e)) (q (w 0x22843cc84f31016 0x178429c8afd0952 0xadc1b488090bba 0x2b643e746f18126) (w 0x1c562408afc8df3 0x24e04982b70de2 0x1a3c5738605117d 0x2354062468f86f2))) (q (q (w 0xf5c27689491612 0x1ffc347880111a6 0x202c2ce88070fce 0x26942ee85390bc2) (w 0x31604988051006 0x20041bc89a51165 0x121427188d30772 0x202c15b80c50bca)) (q (w 0x3164018093100a 0x133443f86df0e31 0x2c240b188a2899b 0x129c04c80bd0f9e) (w 0xee407384cd06e2 0x228427184e50f32 0x2bf421284a908fe 0x3141b488091002)))))) (q (q (q (q (q (w 0x178415b8093100a 0x236a266c5dd0a72 0x2014266868f87ae 0x31438a80c50126) (w 0x1a3c4024093856e 0x297c4a78511018b 0x22dc29940938126 0x136215bc4f31632)) (q (w 0xc52266c61714f6 0x15dc2fe46df865a 0x2bf4378cadd134a 0x21fc36d87670e8e) (w 0x23641b883b91002 0x202446c838f1012 0x1c6e1c584a08e33 0x17742f284810e31))) (q (q (w 0x24c2ce85430b42 0x1d1c1c886f08e33 0xdc443f86db0ece 0x1794400880911b2) (w 0x1c641b783d30bba 0x150c2d083b91012 0x158a049c59d0126 0x156c2f846db833e)) (q (w 0x15ae2ab856a8be3 0x16222f9c55b0be5 0x156c2fa45898ab6 0x162e2ab858a8beb) (w 0x24722ddc5590b75 0x61c0f94485890a 0xf3e1ac83ce83e7 0xf2a1e6c3590799)))) (q (q (q (w 0x61c0fa43cb86b2 0x9de0c4827683eb 0x6a2139c18904e5 0xd6c22941a9830a) (w 0x113e1ad844e88a7 0x7c2228c35b08a1 0x6140d641f1830e 0x6ae0c281aa835b)) (q (w 0xdea1bec35706f9 0x62c29f437b86ae 0x14f60c5853c8a7f 0x2a4a2a0c18b0a81) (w 0x2d417746f18a3a 0x1c662888a9c85df 0x1db23a5c9db1411 0x62413a47658682))) (q (q (w 0x1d9e1ac8aa484eb 0x2a0a3b6c5131521 0x14544bc48b386b2 0x22f62888ac8916f) (w 0x2b0245fc35b1529 0x145c451491d8a26 0x25262888aa29147 0xafa15bc517056d)) (q (w 0x189400042bf8c2a 0x189e31380008c4b 0x230ec61d0001 0x1884000461f8c3e) (w 0x188632c818e8003 0x63a32cc65b031d 0x197c0c7465b8cba 0x63e330818e8cbb))))) (q (q (q (q (w 0x8520e8c66d03a1 0x1adc1a242158cee 0xd1635a83448cbf 0xd82330c6bf06c1) (w 0x1b3c1d343618d86 0x19b636c83ee874f 0x185a1f7c6d707dd 0x1d741f746178ee2)) (q (w 0x7463a681d087df 0x8521d3c74d074d 0x1cd433642158e6a 0x191638586448cdb) (w 0x191a325c70b0c95 0x1aec32646478d76 0x19de3aa870e8c9b 0x199235ac7550d91))) (q (q (w 0x1d5433746658eaa 0x18763ab861c8cdf 0x198232cc7570cb1 0x1d1430f46618eae) (w 0x196e3a2865a8c3f 0x235bc7450d81 0x1cac32e40018e56 0xd8639583608cbb)) (q (w 0x1b12312c6ff0c49 0x1ae431b46bb8dfe 0x19ae35c866a8c6f 0x1a1a33ac6b90ce9) (w 0x1ae435046878d72 0x189e35c86268d43 0x14fa32fc6b90cbd 0xd7429e453f86ba)))) (q (q (q (w 0x15061ae85408a7b 0x14f229fc54d0a7d 0x15342a0453d8a9a 0x15262aa85488a83) (w 0x12122b5c1d70ad5 0x14843b244858ab6 0x1afe19d89b08d73 0x1712360c5211589)) (q (w 0xdc420946c38c0a 0x1b260e082808d8b 0x2b92367c39108b9 0xe7446246d781e2) (w 0x15fc2c088c48db3 0xc5410c82008dff 0x23942e4470b8632 0x1a36312868c8e1f))) (q (q (w 0x1cae300895b0929 0xb0a39ac0e702ad 0x11e453447458d32 0x177c23d85e28e9b) (w 0x1d563928ae288f7 0x189a3abc80d151e 0x2c0ac475d814e 0x1dc61b986328ecb)) (q (w 0xb4a4adc43b1635 0x2f40ac495f8382 0x26c62f28aaa92f3 0x1ba24edc97d1001) (w 0x10ec2f046e98c4e 0x29a60cf8572949b 0x29ee40685ab1599 0x1252387c5ab0e1d))))))) (q (q (q (q (q (q (w 0xbc1e54a838876 0x14e43ab4a918b2e 0x2a5621d84e49527 0x129a54ec49501ce) (w 0x18bc0a64aa38722 0x259438b4aa591ee 0x2b162d4860c9583 0x2b2626c897b0929)) (q (w 0x1832395c0a30e55 0x259426b85d30b1e 0x2b4e10e85ba959b 0x2b962d08ad98b4e) (w 0x2312573c0a30929 0x245c2c18585041a 0x1d642e285c90c1e 0x2640ac4b098e5a))) (q (q (w 0x24161328904962b 0x1802395c2e10e55 0x281c40549c5938a 0xdcc4594b199132) (w 0x2c762d486ac9637 0x2a3a592c3d709cd 0x179c29d88ab135a 0x2c9e08584e6935b)) (q (w 0x2ca64ab88fd092d 0x105a46ac8d50925 0x16cc4624b2b89c2 0x23942e24b2d8b6a) (w 0x2cbe2d585c491cb 0x2cc631386cd06f9 0x128a599c3d715c9 0x13e426c4b358876)))) (q (q (q (w 0x99418a4b3781d6 0x20240ce4b3981ce 0x22d645a84509677 0x15c253ec3c314f9) (w 0x2cfe2bb8b3d833e 0x128a5a0c4250edd 0x39c0a94b438166 0x2d0c0a287ce82a7)) (q (w 0x24dc21d84db0a66 0x2a7c47b8a7d0dee 0xee426b4b438786 0x24c2a1843b0b42) (w 0x203c2f38ad0968b 0x17fa5a3c5a90b3a 0x2d262c285cb0396 0x17542ff85790a79))) (q (q (w 0x2d240c7828d0526 0x16d42d986bb0e22 0x12fc25c860d0c22 0x1cfc44c89651346) (w 0x1dac54f8ae31682 0xb0a5a5c4250bce 0x63c03b807d05b6 0x16d40e281a91166)) (q (w 0x15042e285cb0ac6 0x202c33387110af2 0x2d1426c86610d76 0x268c25f84b90776) (w 0x29fc34c8a410dee 0x1dac54f8ae31682 0x10ec5a384250c2e 0x13cc5a5880f0126))))) (q (q (q (q (w 0x203440387ff0fce 0x2d162d5860c80ef 0x259427985e71696 0x201c3ff87e7153e) (w 0x1ed40be8798968f 0x14e42ea4b4d8986 0x2d4629e85d4969f 0x202c2a183850add)) (q (w 0x20342e285770af2 0x10945718b431346 0x17b416d85fe96a7 0x172c0e281a9031e) (w 0x201c40585790ac6 0x1dac44c8a410fce 0x150c3338ae31346 0x122c33086bb0a72))) (q (q (w 0x2d4c2d485b50b66 0x2d0c406807706c6 0x134420287ff100e 0x12e425f84a9084a) (w 0x1e645a3880f134a 0xe4448540778986 0x1de03b8b409687 0x16825a3c5eb0c19)) (q (w 0x13cc03b4b538a86 0xf9c1f1840e80ef 0x103c014862696ab 0x125c03d845296af) (w 0x2acc3e74b598926 0x24c1c9836096b7 0x124c5ac843b0dce 0x2d7640787ff100e)))) (q (q (q (w 0x20241b784590125 0x1724106860e96bf 0xa2c0c785b516c3 0x1aec388853d0baa) (w 0x29dc5a485fd0b06 0x1dac44c873f0bce 0x2b8c4d18a9f12ca 0x2d9630285fc96c7)) (q (w 0xdc444f4b678b8a 0x16345b1880f16ba 0x255c3f387ff100e 0xc9a5b4c80b0ed6) (w 0x183c5848293041a 0x7c2584c5e714ee 0x81c0c78b6b922e 0x14fc3ab8597078e))) (q (q (w 0x20342d585c91612 0x1f9c3ff880716d2 0x2a7c4b287211162 0x15e43888ae31346) (w 0x1adc35d86710d5e 0x2d9c2bb85850b06 0x201c28184ff09f6 0x268c3b588990ffe)) (q (w 0x200c4d2842515c6 0x20422743c780ee 0x14f25b3c5d50ba6 0x2dc2534b698e22) (w 0xf3a5b7c39116db 0x19a1e7c40f0052 0x1e640bd88a107ee 0x189c253809b000e)))))) (q (q (q (q (q (w 0x1b1c0a6804f0132 0x202420e84230a52 0x13fc3f387ff100e 0x2dc628187b509f6) (w 0x58c1b88b6d0f31 0x1dec5b88535081e 0x41c3e78afd0092 0x138c27283b901ce)) (q (w 0x140c3da84ed08b6 0x1abc58485c896db 0x160c5b186b70b56 0x179c2fe84251156) (w 0x13fc27d8b6d101e 0x1f9c3ff88070a06 0x22c41e38077100a 0x1dac44c86170cae))) (q (q (w 0x24dc3718a9f12ca 0x2c2657189a311ee 0x28e605e80b71471 0x202a5b1c0c11545) (w 0x12a426187991686 0xf3c1b8890a96db 0x1b4c2928b6d0a76 0x12e43ff88070d6e)) (q (w 0x12a42618799097e 0x1cfc3718b6709fe 0x259c372876b11ee 0x1ffc40384ff0bce) (w 0x242e25c84bf091a 0x16525b3c3710949 0xf1a1f6c3ed07c6 0x242e58480771216)))) (q (q (q (w 0x203a5b6c45b15f9 0x2c242548b6d1216 0xf1e03b8805078e 0x1004033490b9682) (w 0x24be49785309613 0xd940494b718c22 0x2d2a5b9c809161a 0x1f9c3ff88070b1a)) (q (w 0x2d125a5c80f078e 0x2d2c4068b458bce 0xf1c54f8965101e 0x116c51c84a29697) (w 0x23dc49b85331696 0x269425483c7084a 0x1de4858077100a 0x167410e83630b75))) (q (q (w 0xf1e2a18b530b4e 0x15c22cec5e50bbd 0x14c2485c575075a 0x1624582475b8eb6) (w 0xaa615485f49473 0x1ed43e785030a3d 0x122a28fc1090216 0x2d2e2a18b5307e6)) (q (w 0x12925bac099094d 0xa741414b778722 0x2dee18c831716f3 0x177a49dc93b0299) (w 0x39c4a94b7d84fa 0x124a5bfc4e50bc2 0x7ec18b4b8186f2 0x16cc2e24b838656))))) (q (q (q (q (w 0x2cd2210c421170b 0x10ec2eb4b358132 0xee42734b8784ca 0x2e2e29e85d29713) (w 0xb3a5c6c3db09cd 0x14e42ce4b8f84fe 0x2e4628185328b3b 0xdba5c9c4ff0d8d)) (q (w 0x2b4a283c5070a0a 0x2b4e2d085a707fe 0x12925cac0bd16ed 0x22e42994b97817a) (w 0xf3c36889669733 0xc8452a85329737 0x41c57b4a558a06 0xa6c1424b9d8f6a))) (q (q (w 0x7045cfc2d505a6 0x11dc46f4ba18176 0x2e9621d84e29747 0x16842d385b903fd) (w 0x2ea60608b76974f 0x2eae27d84ab0a59 0x221623f83f91109 0xc4a5d6c45f09c5)) (q (w 0x2843b64baf8506 0x19bc0f84bb182c6 0x1cfc2e94bb38c42 0x15dc2b74bb58ed6) (w 0x2e062238b80976f 0x7ec189499d933a 0x16ac48f4bb984fe 0x27c0a64bbb884a)))) (q (q (q (w 0x2efe35e853e977b 0x1c9a5e0c0b512bd 0xfe41b74bc3926e 0x2f1e0e082ce978b) (w 0x1502597c425165d 0xe40324bc98d7a 0x2f3622e85dc9797 0x13625e7c27f1609)) (q (w 0x19dc3104bd18296 0xee43624bd38a82 0x256449f849309ae 0x2b4c1b48bac8d8b) (w 0xf5c20b4bd59666 0x50c0738af297af 0x1bf424a84d90132 0x1f3a0a1c15d0de6))) (q (q (w 0x2bce0b18169173a 0x28c25cec38b0add 0x50c53c4a31805e 0x2f66223814391ee) (w 0x7fa1afc35f06f9 0x19643414bdb843a 0x259c36883cc97bb 0x2b9e2598ae6879b)) (q (w 0x2f7e218816b0a65 0x2f525f0caa114fd 0x298c2e44bd587ae 0x139a5f2c53317c7) (w 0x1dc4ed4be78a0e 0x234c21d88d493b7 0x129405b879891ab 0x1dbc5f4c4a90986))))))))) (q (q (q (q (q (q (q (q (w 0x20041c589db083a 0x71c2b24beb80ee 0x2fa41498371165a 0x17fc30684bf0972) (w 0x201c2f38b0f0c22 0x202c2bc87e70ffe 0x290445887590e8e 0x2fa65f5880f0ed6)) (q (w 0x169c10e89a917ad 0x2cac27349a98b42 0x2012595c3d711a6 0x20044078bd917ae) (w 0x23525ecc80300ee 0x10743b748d587ae 0x1dbe5f489a517b2 0x138a5ecc5e70c21))) (q (q (w 0xec446c4be98822 0x22c43ac8b4497d7 0x22942984bed901a 0x203c3b78bec914b) (w 0x2fb633086ca8edf 0x16062c081a50ac5 0x1b125f7c3d7110d 0x10ec5f046c5888e)) (q (w 0x2f8620c837f0126 0x135a049c37f0125 0xdfe5508a8f12b6 0x276a550c3f31491) (w 0x20242a1889f17d6 0x276e03b88010716 0x20041c588b1163d 0x10742964b1f80ee)))) (q (q (q (w 0x2dcc21d814297e3 0x17941bf4b739006 0x1c84296860d083a 0x2a7c38087590dfa) (w 0x20342d588b111ee 0xdfe03b880116e6 0x1d5a1e3c3d7078d 0x19dc368853f1522)) (q (w 0x10ac21685eb12ce 0x1d64390852d0c1a 0x16ac4588a9f0e02 0xdfc40283c7101a) (w 0x1ffc403855d163e 0x1dbc2e780771002 0x8340e5825486ff 0x203453d85ab0b8e))) (q (q (w 0x10b43638be10d0e 0x180c20e84310856 0x1c0439687470a5a 0x201c58788b10bd6) (w 0x15e403b88010ffe 0x179458746d19016 0x116c34785450bba 0x1dc40086d1100a)) (q (w 0x171a368c37f0ede 0x2cb40c78613041a 0x10b42b186bb038e 0x14b430185390856) (w 0x1d1c3ac8a410bba 0x17942f687010e5a 0x22c43b5843b087a 0x1ffc4038143161e))))) (q (q (q (q (w 0x50e40585790fce 0x10ac209837116b9 0x1c04379852d083a 0x2c3c45888f70bd6) (w 0x1dc400880507ae 0x72c3144a918b9e 0x1b1c2e38603041a 0x1cb43a3842b085a)) (q (w 0x29ec48f85ed0bd6 0x20342d58b0f1162 0x1b4440181431522 0x201c1bf880b0af2) (w 0x50e3b787e70ffe 0x136a1bfc5770ae5 0x26ea368c8f70dfa 0x24c2504a91883a))) (q (q (w 0x20244748be08127 0x1dec0b28af6961f 0x39c5488533161e 0x24c21d845709b2) (w 0x1a3c40288f70dfa 0x1dbc03b88011006 0x1062049c1430952 0x2d7a57bc4350706)) (q (w 0xf5c57b84170866 0x1cb42fb85c4961f 0x16ac0a388b10c1a 0x1c6c21d89db101a) (w 0x21ec402897d083a 0xe2c25280b30f9e 0x1e6425480771002 0x24a0a3c9a50986)))) (q (q (q (w 0x24e0a184b11172 0x1b2c0e2837b0ac9 0x17b435d8661031e 0x171c306842b041a) (w 0x1cb43ac8a410b8a 0x16ac458876b14f6 0x1ffc4038093101a 0x12e425884bf0fce)) (q (w 0x51c405857900ee 0x2252049c76f0286 0xda4265414387a6 0xa74140414786c6) (w 0x1dbe0b987b487a7 0x294a44ac5e50bc1 0x1a2c13949db87e6 0x171453185348d17))) (q (q (w 0x15dc4be841d14f7 0x2ab45184b1f973a 0x1d5c39089a30b2e 0x201c29d8a9f15c6) (w 0x20342d580770ffe 0x255c1be84969463 0xa42cc4b5d8ed6 0x1d745ae4b5f83de)) (q (w 0x10b436389670d6a 0x1d7627f84fb0a4a 0x200404984f30189 0x2c7c40540c580ee) (w 0x20342a48a310b56 0x13ec03b8801018a 0x203c04984f309fe 0x12940048574818b)))))) (q (q (q (q (q (w 0x1524518880b0716 0x13ec06284a90d1e 0x24c279880509fe 0x31640780771002) (w 0x151c58fc38f0835 0x2a525aec3d717aa 0xdf43fe84930a3e 0x1d744b38b5f0d6a)) (q (w 0x1ffc4038535085a 0x13fc27d84ed0fce 0x1dc04984f3100a 0x1bcc45887010b56) (w 0x269454f872111ee 0x200c5ae880d1462 0x13ec03b8801018a 0x24c279880509fe))) (q (q (w 0x256446a437d901e 0x2cac20e85350e02 0x1dc400809309da 0x1c042588a608a3f) (w 0x2afc24a46b59162 0x23dc3bd86f302e2 0x200c40281070d6a 0x41c272843b018a)) (q (w 0xdf43e7880509da 0x24c27985030f6a 0x228a062c0c5134a 0xe34527809911e6) (w 0x139407381070f9e 0x13b45b6845b0952 0x1dc40085030f6a 0x24c2798805018a)))) (q (q (q (w 0x105c1dc875686fb 0x1dc400855d0a7e 0x14d420e842d0d7a 0x1ffc40388b10e02) (w 0x173c27f84fb0a3e 0x2014062837d1006 0xc2235ac09309e6 0x11ec0008265004e)) (q (w 0x1ec5ac836f0dce 0x10640a683710706 0x42408387fd0f9e 0x23fc21d84e501ce) (w 0x14d420e841707a2 0x23dc380862f0de6 0x1ad428f85451162 0x13ec3f387ff1012))) (q (q (w 0x3141be88030b9e 0x140c3da80771002 0x24c27684f3100a 0x1182062c37d134a) (w 0xecc46c437d88ee 0xddc29a451f8ade 0x1ad6379874286ef 0x172a35ec41d1145)) (q (w 0x10c4530875794c6 0x2aa457b836e8ebb 0x2d6a451c80908b2 0x1a3c5ae48d582ca) (w 0x17142bb8aee91ff 0x14a42d588b10e5a 0x13b4595880d018a 0x200404984f3100a))))) (q (q (q (q (w 0x28c44054a9580ee 0x2cac2a48a951463 0x201427f84fb09da 0x1dc400809309e6) (w 0x2e942494a95901e 0x2e741b884111006 0x1cb42e285770ade 0x16ac47b88b10de6)) (q (w 0x13b447f880d0a92 0x201406285290a4e 0x1dc400809309e6 0x200447f8a31152a) (w 0x201427f84fb00ee 0x23fe407809309e6 0x104444c8a931519 0x228c271876b0772))) (q (q (w 0x2acc3e781650ef6 0x26bc293815d078e 0x140c3da88ff018a 0x24c279880509da) (w 0x281a1e3c0771002 0x36c3b582d71132 0x1c005836f011e 0x105c20c83d10706)) (q (w 0x1e64293815d1012 0x201428187b515e6 0x2004062809309e6 0x228e1e3880b00ee) (w 0x1b1c103868704a9 0x172455685990afa 0x2a7c39687210b8a 0x116427183b91162)))) (q (q (q (w 0x10d4406836f0b56 0x20243bd8b0f0866 0x13ec29487ff100e 0x200447f80c509fe) (w 0x13b4279880500ee 0x57446a40778126 0x15f403b88a28afb 0x201428187b5018a)) (q (w 0xf1c405809309e6 0x24e223849480ef 0x172a062c4470925 0x111c39543c78af2) (w 0x1a64162457d8bce 0x1cae0bf87b48d0f 0x2982451c50314b5 0x2dc246ac43117c6))) (q (q (w 0xac413948ff8a06 0x14f42e985d5088a 0x18a431087130d12 0x179c4e24273965a) (w 0x17062e0852c888b 0x4242728b870629 0x17b42f58b2c8d13 0x296e1fb803e9463)) (q (w 0xc842c2858304e5 0x17f445583250646 0x18445a2860d0c02 0x259438089b90bce) (w 0x9ce38288990e06 0x2cb433b828b16a1 0x13fc2c185ab12ce 0x17f4455860f09f6))))))) (q (q (q (q (q (q (w 0x26e42f386110c02 0x226438189650e02 0xb943014a8d8e0a 0x160c2e54a938b0a) (w 0x3c426c4a95885a 0x2afe2a188d89553 0x7f412281bf0a89 0x2bde05e815a95e7)) (q (w 0x15dc2bc8573103d 0x14d438389a30b96 0x2c3e40b851312c2 0x208a5a8c2430ff5) (w 0xa4c0c74b5b8bc2 0x2d7e059879a96bb 0x22f25b9c04b0ff5 0x41c40c4b878986))) (q (q (w 0x241224ba58f6e 0x92412787fb17c3 0x25842618b5e97e7 0x140c55987b696bf) (w 0x2fd645e8a791032 0x20525fbc25d0489 0xee45a08bf98836 0x41c40c871909e6)) (q (w 0x2a7c0b486f70f6e 0x39c5af851317ea 0x2f440b800b029e 0x20525fac0af0f36) (w 0x2c3c20e84250832 0x204408287b702d2 0x2fee5fb87fb0676 0x2fe61dc83c317f1)))) (q (q (q (w 0x2ff620d843307b9 0x2c3cd8bfb17e9 0x1df405e80af0012 0x2d7e5af852c97eb) (w 0x20525fdc00300d9 0x112421e841b1636 0x1c6448e84950772 0x2c40b879b0966)) (q (w 0x206c3f480bd015e 0x24fc4ac809901ce 0x10742798b5f0e02 0x10f60a7824917f6) (w 0x10f258dc3210c25 0x26cc1aa443d8a22 0x1941fe8041044a 0x206455980af0006))) (q (q (w 0x2fd41248bfb087a 0x90a21ec77d029e 0x138420d4b5f83c6 0x23825faca4f071a) (w 0x293c1c684a508ee 0x1df421e8aea97f7 0x140c2798ba4887b 0x160c2c28b2c974b)) (q (w 0x1894042879a97ff 0x94c0ac818f02ee 0xa645ff85cb17e6 0x1844109803108ea) (w 0xc8452a811f023a 0x42c08388110f6e 0x39c40d87e91026 0x1c1c4d1870d0c9a))))) (q (q (q (q (w 0x2e94299870312ca 0x9d2018c43d0862 0x1844040828f0ba2 0x84e1908307023a) (w 0x7f4410800d17f1 0x90c0f182131022 0x94412987fb048a 0x193440d8249049e)) (q (w 0x1c0c4b2870d0c62 0xc440c84d909b6 0x14cc380893f01ce 0x84e5d2843d0862) (w 0xc8c411844117fd 0x28c440f861116a6 0x172c2d485830af2 0x206c3f488130b92))) (q (q (w 0x172c2c28a3f1042 0x259438389a30426 0x136426d83b90e06 0x24fc07380311032) (w 0x10f421885330e02 0x2c5874031974a 0x5645f980bd0012 0x10c401887b702e6)) (q (w 0x2f45fd4031887a 0x27ac28988170427 0x1e6a018c81d0062 0x5740ac816d015e) (w 0x2d6a018c43d0062 0x2c3a13ac5e50bce 0x2c12287fb049e 0x1df421880bd0012)))) (q (q (q (w 0x5740ad817906a6 0xfba018c03102ae 0x13dc1e080330b6e 0x18641b0865d08a6) (w 0x22c31e863f0dca 0xa6423580750bce 0x32424a86010736 0x256444c8a810196)) (q (w 0x1c0438187050c8e 0x144c29a876d0e1a 0x14440a40338966 0xa3e02887fa80eb) (w 0xa6607980f70c4d 0x6fc2ba859f048d 0x3d407c8624860f 0xc5c14e83188737))) (q (q (w 0xf06024877c8633 0x1f421f7c109062d 0x13d44a4443d8092 0x16de29c8bb688d7) (w 0x174624084770bb9 0x179c2fe463f8a86 0x2a0601887d094ab 0xa43b34b0f82ca)) (q (w 0x2e96006824696b7 0x279612289e5048d 0x270a5f9c1b30ae1 0xfc41ee4bf992b2) (w 0x14c44a084d69803 0x301613e83129807 0x169c2d183f507b1 0x14d41d38704980f)))))) (q (q (q (q (q (w 0x672009c01302da 0x150c56c43a7903a 0xecc1b74ad996a6 0x30262a1863f15ba) (w 0x2a3a605c5f70c19 0x6cc120495b92b6 0xcac19483a6981b 0xc6c5a48a8c981f)) (q (w 0x179c2ea82650626 0x204c29c85431046 0x1c044dc881b0fd2 0x24dc39b87051132) (w 0x42c21e88149823 0x39c38c881907ae 0x1eda21ec93f0772 0x13cc28188190212))) (q (q (w 0x185421e87010a66 0x9241278b50887b 0xbc417983a696a3 0x30561c0836e9827) (w 0x78c0f682471439 0x291c52780990c5a 0x285417084e101ce 0x243c50483d11142)) (q (w 0x282c50f8999131e 0x140c47989348c5b 0x1ec41c681690bce 0x285431687d30212) (w 0x243c50483d11142 0x18b628b8999131e 0x293c3a980990e89 0x177413285e513a6)))) (q (q (q (w 0x151431687e50bc6 0x138450586150aba 0xf444508a1505c2 0x26644c7890f1412) (w 0x27742f0462d8a2e 0x15242bb84810c06 0x291c2ba857311c2 0x1f8454d838b0132)) (q (w 0x228450a82e10c5a 0x185450583d109c2 0x243c504898f1332 0x1ec2316c4a90a2e) (w 0x292c5f4474582d6 0x11fc57e49dd894e 0xdbc22a84e3143b 0x292e4cc898f121e))) (q (q (w 0x139431680c1142d 0x292c20884a1110a 0xdbc22a8a0913ba 0x10d4487898f1332) (w 0x1ec2208ca090866 0x27dc51b49dd8642 0x263a525c3210d7e 0x18b450b8be98182)) (q (w 0x18b64c784a1094e 0x305e504838d131d 0x282260cca410ac5 0x104460b8c1b8832) (w 0x282446d898e8823 0x305c31684e4982f 0x12844878c1b110a 0x28da250c999131e))))) (q (q (q (q (w 0x12824b7c43112de 0x1286504898f071a 0x171260bc26f0ba9 0x179c2bc85d31382) (w 0x307624d88e09837 0x306a60fc50312dd 0x1f944ca84310b56 0x287c250843b08b6)) (q (w 0x10443bb890f131e 0x104450588da8823 0x1722208ca09131e 0x152428f44a18b52) (w 0x1f841c589991416 0x263c22d8a090822 0x290c3f048db921e 0x12924caca090822))) (q (q (w 0xb843434a1f8012 0x2fa42fe8a170ea6 0x2a6c2f38a150132 0x287c25488db1142) (w 0x15bc2ba8577033e 0x266430a87e50a92 0x263c20887e10716 0x282448783d11416)) (q (w 0x139423f88e08d0f 0x1a1c22d887b0c5a 0x1f841c5890f1332 0x26544c78a090822) (w 0x912208c517131e 0x1d2c160462d86a6 0x78c4f986a71272 0x1a1e13783530486)))) (q (q (q (w 0x1292353c3530485 0x11e45e248db86fa 0xea4487c4eb09ce 0x27924c7c41b082e) (w 0x2c004841b1402 0xa024cac411017a 0x26662f185dd0542 0x27ce20d8c010831)) (q (w 0x282620c8ba30949 0x1042505c5b10c1d 0x285e4ff8a1592f2 0x178a5d1c45b0bc5) (w 0x2f1622d85dd0542 0x178a5f4c20913a1 0x2f1622d8bc50502 0x291c22d868713d1))) (q (q (w 0x285c30a862d033e 0x56c085882701ce 0x27bc2898845017a 0x2812343c5150822) (w 0x6ec3164a058986 0x1a1c4f58a171803 0x285e0de82d28d0f 0x56c60dc0090c59)) (q (w 0x2172610c41102ae 0x65c14085e30d52 0x216c40b81e30406 0xf5c27085450d4e) (w 0x6fc20d88590772 0x25a431681bb001a 0x26540ac80e70a26 0x10443438c210216)))))))) (q (q (q (q (q (q (q (w 0x3084085899517ea 0xb42101c4110d0e 0x12042fa46a9924e 0x21841098852932b) (w 0x144c28886870406 0x285448642038822 0x293c23b84a48d0f 0x18545284a15871a)) (q (w 0x169c5ed85a094a3 0x30861c5857497b7 0xd8c1e8890f0825 0x308e1b885668827) (w 0x25a2612c1590821 0x39c08585031496 0x106c1eb885b02ae 0x200c4ff86870822))) (q (q (w 0x1efa613c5130406 0x2c6138c299566 0x309428986870822 0x309e1c2836e8d0f) (w 0x104461280bd0d0d 0x30961a882d28d0f 0x14de51f8a630a6d 0x10440a7895117f5)) (q (w 0x140c52549518d0e 0x30b613785d69857 0x10440a78bf512a1 0xb8450249518d0e) (w 0x2fd63378620940b 0x2fb61ab8bed06f5 0x2546208895115ed 0x8ea617c73d0bad)))) (q (q (q (w 0x9bc1604c318cfe 0x155c5ce886a9867 0x282454d4c358aaa 0x3072504c38b1486) (w 0x15344e84c1d88ee 0xe2c2b949d186ba 0xecc1d684a4986f 0x30e60d3853c875b)) (q (w 0x69c00783911459 0x80c4a88a5f033e 0x169427084a69877 0x1c8438b4c3d8722) (w 0x309661286868e2f 0x80c52f8c2b14b9 0x151c1018bdb187f 0x30940e08a4708b6))) (q (q (w 0x13844f78515104e 0x42c0738c25148e 0x56c08385150f7a 0x3096208895113de) (w 0x18543a589d5140d 0x209c4f4826f0d0e 0x27564a88a2d0952 0x1e0c12784310d25)) (q (w 0x27545e2853902f2 0xe440038a2d1876 0x297c34384a70946 0x42c61289eb0406) (w 0x1454208815b13de 0x151c5ed469392a2 0x41c3de8c3f08b6 0x209c34984e101ce))))) (q (q (q (q (w 0x10440ad810b0a2a 0x1574101895113de 0x7b461e8a5c93ab 0x172411d85a903c6) (w 0xb0434a89a3129a 0xed412784311876 0x5dc0bc84cf0f06 0x297c34386150e96)) (q (w 0x27a413784550406 0x1454413869308b6 0x30944f589ef0216 0x56c4ea8a2d16ee) (w 0x104405e89510822 0x1a5639e89e28d27 0x16ea3a5c6070601 0x12a45b34951844e))) (q (q (w 0x27a648d897e93ab 0x80e3498203129d 0x263a4a7c00b0ae9 0x215c4ff89eb9402) (w 0x1a4c48684110216 0x28b6542843893df 0x244ff89af0826 0x1044085815b0016)) (q (w 0x216a209c693121a 0xd3418a45918b22 0x1644209885894bb 0x5e43d180bb102e) (w 0x215c101868702ee 0x56c04c851313de 0x1a4c48684110216 0x93c0bc87848827)))) (q (q (q (w 0x27be05d815a8b23 0x2c20d4a5f8822 0x10440ad89ff150b 0x28b44d74b678d26) (w 0x1662516c69313fe 0x1894390818f0b5a 0x9b4133867905ba 0x69c447823b14a2)) (q (w 0xf440048a2d10b2 0x297c40b8b670772 0x24344ff861503da 0x25a442a88390fde) (w 0x5dc3d185910826 0x1a1c0bc87850086 0x26410186930a26 0x216a021c41102b6))) (q (q (w 0x24344ff804313d6 0x10e349851310ae 0x140c42c8a05102d 0xd441c7800d05a6) (w 0x30ac42d8a010836 0x1e1402180e7029e 0x5dc0bc87bf0f46 0x25a44ff815d02e6)) (q (w 0x80c28985910826 0x10e34984110d0e 0xb4a101cba71665 0x272430744118176) (w 0x164623c845e8827 0xc0233cc19f0475 0x1a1e19c8267063a 0x183a349c0070831)))))) (q (q (q (q (q (w 0xc4416a488f8b56 0x21408e42d5848e 0x14ec2ea490d81da 0x168c1fa85a692d3) (w 0x12c028877687eb 0x1f5c02387829393 0x10a42e549c99392 0x27fe2128a7a93d7)) (q (w 0x28061a1833f0fa1 0x1ba516c0ab0929 0x55c3ec4a518076 0x28ae515807694bf) (w 0x209c3eb80e90f79 0x2d9e281853094f7 0xfd42d18951062d 0x28a6514861692a3))) (q (q (w 0x185427a8acb09b5 0x7c431286729597 0x2e9e12e879083e3 0x672612c8730339) (w 0x672615c25904ae 0xce440c4c3b905e 0x24f43e84c3d9056 0x2c8619f8b20927b)) (q (w 0x303c195833f1675 0xd0419e8810987f 0x1be650086f89883 0x672621cc411279) (w 0x304a622c7df1396 0x310c62283411396 0xd3c1a889070df2 0x311e17682f105e6)))) (q (q (q (w 0x312626f847908c1 0x17fa625c7df0339 0x264c2f389d793ae 0x3136132827f0fca) (w 0x1f92209c4130bfd 0x104c2f285e70bbe 0x16ac62683130636 0x1622209c5790fc6)) (q (w 0x2f62626c5df08f6 0x31462ea8c4f8e76 0x764629c1d50489 0xf0c2138aca83b3) (w 0x2296452860098ab 0x15d2510ca21062d 0x150c2b84c578a86 0xa8e151831298b3))) (q (q (w 0x117262dc88d0ac5 0x7406e4c5d88f2 0x28860fb8a2098bf 0x912151c29b0545) (w 0x5a43cc4c618376 0x5a43dc4c638f6a 0x130c2354c658f3a 0x31a6261879298cf)) (q (w 0x1e62635c4c30f49 0x319e40287b518ce 0x31b60b68431114d 0x31be3cc877b1016) (w 0x31c661d8339074d 0x14fa639c4f50f71 0x31de3148c758e26 0x25e2207c3c3081d))))) (q (q (q (q (w 0x3446d4c7982f2 0x29cc1ed48db948e 0x42c57b4c7b89d6 0x31fe2f3893498fb) (w 0x25e2640cc550f89 0x42c18b4c8386a2 0x201419f8818990b 0x13cc28187c0990f)) (q (w 0x1e1c02588469913 0x32362f388509917 0x1e42647c5e710f1 0x18544524c918bce) (w 0x319e6318c66914b 0x203c222c4f90889 0x11144114c938f6a 0x1116649833f0f6e))) (q (q (w 0x15f625b86150af9 0x200a564c6151591 0x203a649c817067e 0x324c21d84470bc2) (w 0xc264acc67190e 0x39c64a8c97867e 0xa9c4e3810b020a 0x32566418c470536)) (q (w 0x14c42b98b190e09 0xbd44d28c6303be 0x311c16b861509f2 0x41400580090f6a) (w 0x2c6664a8c8302ae 0x325c58c89cd190d 0x32561bc88149633 0x2c62377c6ef0125)))) (q (q (q (w 0x14ec40f4b1986a2 0x1b41fe8040992f 0x2c640ac4c9980ca 0x55c37c4b198df2) (w 0x327630a875a9937 0x1df261fc329187d 0x200264fc77b067e 0x36a650c815067e)) (q (w 0x2bc00d80e313b2 0x271444a844493b3 0x1e6421d82e10986 0xcfc27989d918ce) (w 0xc341948c3f0062 0x4140738b190636 0x1be464d810b190e 0x10944d78ca0888b))) (q (q (w 0x15e42e4880b083a 0x2a543018a931462 0x1c1c38289a31132 0xb8426188a50a62) (w 0x1ffc403861502d2 0x1e6244ac33f0fce 0x13cc3da8895120e 0xd541248031067e)) (q (w 0x4140858c87088a 0x111637c8b191936 0x5ac44ac5ab11a9 0x1dcc25882490f5a) (w 0x2fdc3d1824503fa 0x1e4c05e8009048e 0x111430a890702b2 0xf141dd88be938b))))))) (q (q (q (q (q (q (w 0x36c14f831293b3 0x91258cc005047a 0xd546078c3f8362 0x12e46084c0f888a) (w 0x16a40fe85a3103e 0x1724410857917fe 0x1c1c4d18a3f0b96 0x1df414484310a66)) (q (w 0x303c124825d1856 0x1f4462381610a06 0x1fa440d87b70f36 0x111430a881d1026) (w 0x6fc1234c0f938a 0x15e448087e11823 0x268c51f85cb0fc6 0x5ac21885330e0e))) (q (q (w 0x92412e87770a06 0x312a633c22d05ee 0xcac1948c9b987e 0x1e546238c6706aa) (w 0x271460783410f62 0x1e524e2c4450c2a 0x27143cd8341155e 0x312c1a083a6981f)) (q (w 0x2c660048b1898cf 0x16ac51f85e513bd 0x240418887e3055a 0x13cc0468b19048e) (w 0x1ddc62587db0862 0x424124822d05ee 0x268c51f882093bf 0x14cc123870703fa)))) (q (q (q (w 0x59421884f31632 0xd043be8819074e 0x92430a810913be 0xd5412c825704ba) (w 0x303c62389c5065a 0x100401f49df888a 0x9744ef81370272 0x95c12c8c67011a)) (q (w 0x1114623832d06aa 0x271455789c5181e 0x277e0fe8c06938b 0x12c40b484270a6d) (w 0x240ac45378a06 0x23b2603c8ed1633 0x17945264c0f8012 0x24d44a48879149b))) (q (q (w 0x10a425b85030afa 0x213c12e878f02ce 0x91c18889f3048a 0x2f4005800910b6) (w 0x1f24410886502b2 0x2abc4e28445180e 0x301e0ab810b01ce 0x179406480830559)) (q (w 0xb8438688a50c8e 0x12cc0b484f50a62 0xb8401940838c2a 0x1ef43ba842902da) (w 0x20c3d987bb0f86 0x1e140b48c548067 0xce01988450f7e 0x1e1c4298537108d))))) (q (q (q (q (w 0x91c18880330f82 0x2f4005800913e6 0xc41a781590132 0x42c0738aaf138a) (w 0x924603858d02ae 0x1114615832904ba 0xf0c21489b68067 0x14de051876c8107)) (q (w 0x10e464084171095 0x59c3c5836b06ce 0x1f143c5886107ba 0x271412e803306d6) (w 0x55c08580e7155e 0xce2228c070b1a 0xc3c004892706a9 0x55c0198243048a))) (q (q (w 0x12cc48e4033888a 0x10e62d4896a82cf 0x130c0b485e71149 0x1f8a493c7b10fca) (w 0x16ac3f144398872 0x25ac21e8316936f 0x16a42d5882103fa 0x58c261843111aa)) (q (w 0xd54124825d0efa 0xd044e284450c2a 0x301e194834f155f 0x10ec26f89491031) (w 0x39c27688a504ea 0x1edc344881884eb 0x1d1c28184f31372 0x208c2f38601114a)))) (q (q (q (w 0x130c13a8af30bbe 0x301c18a824302c6 0x2abc16b829b054e 0xd044e284450652) (w 0x30c62982f484eb 0x137e13a89c5088a 0x28dc557ca111041 0x140c298870312ca)) (q (w 0xcb43db81630986 0x185426f83550636 0x137e1a089c5088a 0x137c12b825918cd) (w 0x9d6019844504ea 0x137e261816d11a9 0x2a543008a931461 0x1c1c38289a31132))) (q (q (w 0xb8426184df1212 0x1854124825d0eee 0x1f343e889c5088a 0xcc13a87dd0faa) (w 0x301e0df8244938b 0x15e42b187170b2d 0x6fc2ef87e11326 0x16ac1228af3033e)) (q (w 0xa8c0f181fd0fc6 0xca41aa829b054e 0x90c0fb8c9a8547 0xcc13a84450546) (w 0x6c411f4033938a 0x1c84547425b84b6 0x28fc21c85c88547 0x6440cb8c448873)))))) (q (q (q (q (w 0x87c18944458446 0xf9c36c421f84fe 0x171410681cb0526 0x1b662e3860f0c1a) (w 0x2f0c38bc4250a65 0x15e42e349c5951e 0x314e01080dc9787 0x315654f87210b2d)) (q (w 0x1392640c3c309b5 0x16ac4724ca18212 0x328e1d9858a91cb 0x1f6a652c1ed0b2d) (w 0xeac44f4ca789e6 0x77c16943b38766 0xda43678ade9953 0xe3c3ef86cf87b2))) (q (q (w 0x4f44ee4cab8a86 0xc244a280e70602 0x8640fc8981153e 0xa046548c4b0436) (w 0x11642ee85ef0912 0x32ac1ea836f0e9a 0x340058add0a46 0x1f7c3e983910712)) (q (w 0x9940f1838f0a86 0xf54535836e8913 0x1b3c2a187df0bdf 0x1f7c24483110712) (w 0x1172244c38f0a86 0xe441c4836f07aa 0x1f7c24485e308f6 0x6442c544898a86)))) (w 0xe242d185bb15ba 0x12262a1848907ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(9,257519941175107326044566396945),(24,12215115830),(25,102816552321087),(33,95),(58,927841582420713503),(59,95663820357678),(65,32644945142697761582694417),(73,103367400751576146292432918),(98,103367400751576146292432966),(161,129206509478033),(163,14564376781),(169,87971601760283),(179,3394592766715301666838),(186,87421443293329),(199,14905419600110310195234),(212,1324087980348211239),(213,1324114368627277863),(214,1324114369164148775),(232,127243279689435022388150280),(236,12416573609),(248,163425616307353245216382533642),(249,10994736874783114616842),(250,10994736881380184383498),(257,71032730817082912136446126),(265,125358755668127),(266,128452353101016640017219596),(271,8965959893570219778218),(301,96218677321873),(313,7159975346524615384744953748144157),(314,842273196614344735),(315,11289920815357093109778),(327,819750794995089439),(332,15089733922307694649371),(337,229255355842634),(340,16443408573),(347,409871550716837919),(351,874016801191291753827765051447),(362,6899906538517589876886),(375,12282306713),(387,1058472919649796271),(388,3468267141473241481242),(396,102816485294234),(418,14610105065043950682142),(431,1468229558850920519),(432,14794739153262386675778),(443,4280113051144815247392),(445,1468220762757857351),(446,133055538471123),(447,127006881923177),(461,14942272563556993196059),(467,819754099772031030),(470,128107534688406),(473,1094503917571219657),(480,819734302320672799),(483,202317052379184),(485,12175256455500821782538),(486,2150183031385254387290908018622474),(487,6775141880085588885621298107613254),(489,103916332564659),(502,1630361895557636173),(503,986391685037899933),(506,129207784546474),(519,100949253964441708053258310),(520,101167352037535),(521,4746643452676282212101607802732574),(528,202317119479885),(540,911184926567800921468027928606),(542,39050190168376031592021067585858830353),(546,8744598960287524306974),(551,12470404365078758055954),(552,12470512451469814947858),(553,12470512453668838203410),(565,3357703783264471457818),(573,133605831123122),(578,16443482301),(580,73450914551746493561421854),(581,8707921672962785788108),(592,202326044966960),(614,3468402267056396288026),(623,486440440023949329),(643,1026942225773822109),(645,14832844956),(646,100616052662425),(655,1040456873416532166),(657,117661569892447),(667,26599578125317124093378585),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(693,15637995687),(701,3468267142023601340442),(702,4243161012352271704089),(704,1612345298024587305),(708,16443408569),(709,15638003880),(712,133055739773139),(718,133602609111139),(731,127006881423459),(733,15906472108),(736,12986998771934128963633),(744,133605831155925),(759,601709891897330404602477609114),(760,16443654356),(761,16443654324),(762,16443408564),(779,28991799358),(780,1751936541212688394),(781,10671595674),(782,1769950939722170378),(783,1787965338231652362),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,1823994135250616330),(787,1842008533760098314),(788,15089887040847405711394),(789,1914089222441615402),(790,11745411233),(791,3514655),(792,3547451),(793,247613398103517356855681761290),(795,3350797),(799,1094503917571219669),(802,3514649),(803,3547417),(805,3514653),(806,3547421),(807,3383583),(810,963869287847886934),(811,3547423),(812,14499591230488700059682),(813,14647165183078376472610),(814,14794739135668052885538),(815,15089720410960399024158),(816,14499591248083033849922),(817,16309330098),(818,3186983),(821,3350823),(822,128452353245149422426865676),(823,3186987),(826,3350827),(827,3187043),(828,11142585555746422120490),(829,3122240455364105195389349438561857214248787978),(830,20334755902),(831,3547439),(835,1414162722278776874),(836,916142128071780891859564265587),(837,14757656497436332810258),(838,1382641371768307722),(839,129207314866383),(840,2028404386284037923462673126932490),(841,13960339593),(842,229255892582450),(844,3547447),(848,3350841),(849,3383611),(850,3468267142023601274906),(851,11745444001),(852,100617260621974),(854,1062978719844098255),(858,3039575),(859,14647165200672710262850),(860,10551929453568162258970),(861,14942313105852063088706),(862,63169620981062118423085078),(863,11585037195888474431514),(864,396364600662482975),(865,1657388991282651216),(866,8377150211930636942867534420050007),(867,15052993570294320398402),(868,1040433780585029799),(872,3468402267055859417114),(875,11584965139944509423645),(876,517290344560659511102323449399971143950370),(877,1612380482799722594),(879,102816283861146),(880,3481935),(881,3514703),(882,3187027),(884,1526756559844163594),(885,104575551798932479471476767),(887,284754622187009192525402734614),(888,10551947470165694996502),(889,3514711),(890,196819494387782),(891,3416411),(892,100067236364351),(894,3514715),(895,2129908054257763068531062230843426),(900,12987034808977619353680),(901,1053945129088696474),(903,481936842544365616),(906,134704604553426),(907,1585318752055582752),(908,190221619118106),(909,1040450275608510671),(911,1860046026913366058),(912,3416427),(914,3481963),(917,783714855579664412),(921,13892198475),(922,10738720795),(925,3121523),(926,3416435),(927,3449203),(930,711654505246343185),(933,94904993868788086453190698),(934,133605831188693),(938,24361287742),(939,194070782279728),(941,28413151358217949630693398),(942,3837346154078292672529),(946,13355974815),(947,32039412254177977467813898),(948,100617260703910),(949,28186492990),(950,3247018814125625311254),(951,783714856519188508),(952,16617114724944771795730637837180223498),(1085,1094495120471548102),(1086,1504246261309063238),(1087,183623744045126),(1088,196819561537603),(1089,196819561537571),(1090,125359158403281),(1091,13893189713),(1092,13893189833),(1093,1035907085977903135),(1094,3383655),(1095,208914994782268),(1096,126454038577241),(1097,126454038601817),(1098,3948026618520549982225),(1099,103366643826715),(1100,3449209),(1101,3088753),(1102,119311240405144),(1103,1094503917638443206),(1104,1026940026482163865),(1105,3984920106668774391837),(1106,4280059004649073999904),(1107,3800452661533363929113),(1108,4280068011849469591584),(1109,206715971493976),(1110,8486484160886587252763),(1111,2892063),(1112,27716730942),(1113,247615514018881117783834509330),(1114,2312442308819152052944432278290450),(1115,3246987288378746650656),(1116,23690199102),(1117,423386748853665824),(1118,50033685151776),(1119,247615514129579597174357114890),(1120,126453501706321),(1121,86871082934302),(1122,2028448957264014187371642338213922),(1123,522474737688363064),(1124,522469239727571000),(1125,3481959),(1126,1914086473058533414),(1127,522474187932762174),(1128,3088695),(1129,1058466873409683663),(1130,3984920106667969085457),(1131,968389932254576791),(1132,1040456873416392902),(1133,1089990971020861590),(1134,1094495670428688586),(1135,1026940026280878283),(1136,1026940026280861894),(1137,486445939662864454),(1138,481942341042176062),(1139,463922444034883632),(1140,1026937277300465809),(1141,188574029512760),(1142,129205167055014),(1143,91277699689437103546294314),(1144,1094477526137757846),(1145,13893156945),(1146,1094478076094898346),(1147,28723363902),(1148,28413114347620815381717014),(1149,63777513390136),(1150,13960339527),(1151,4280068011848127217693),(1152,8670739917045080899614),(1153,113812943978641),(1154,101167351095319),(1155,10738720921),(1156,1585318751786704913),(1157,127008761258150),(1158,703177750965524787600633831443),(1159,8412701700842472407194),(1160,127558852591791),(1161,118209782210714),(1162,1094498968695120022),(1163,208914457518133),(1164,202317387653161),(1165,118211527385238),(1166,3394597274163891191830),(1167,3984965145965730922576),(1168,481941790346756134),(1169,481941790883512368),(1170,102266998014131),(1171,599210737339797347705049825305),(1172,7490080713748104462364),(1173,1044962122311065775),(1174,125356742115481),(1175,1715923141249400864),(1176,118208238706841),(1177,972895729361543318),(1178,4280059000250490421273),(1179,3514721),(1180,3449143),(1181,232760535631260920716745457686),(1182,837769596852756510),(1183,3383643),(1184,2892123),(1185,2842939),(1186,3416379),(1187,2580767),(1188,3394610785512663023642),(1189,1040449725382910154),(1190,3481903),(1191,127008760971415),(1192,1058470169796755610),(1193,11585361456711785209882),(1194,10588710352276196474902),(1195,3449175),(1196,3383639),(1197,13356541721272637874250),(1198,2547999),(1199,127005942538390),(1200,117659958714422),(1201,2892119),(1202,3416445),(1203,14315123807345938333762),(1204,13651113095330943262770),(1205,1062978718233223343),(1206,118209782218911),(1207,3948017611322100547601),(1208,1094504467595583658),(1209,127005875372207),(1210,1585317652208418848),(1211,3383631),(1212,14429716639),(1213,2842967),(1214,127008023118031),(1215,118211460325577),(1216,102266259619903),(1217,1044962120432017583),(1218,127005875364010),(1219,8486484121853924925523),(1220,8929260079443331440723),(1221,196819494158374),(1222,69519064159294926082064414),(1223,1026941125456904346),(1224,8633787858466026315806),(1225,8929278060856559296542),(1226,16443449524),(1227,116560246309013),(1228,1094498968359354550),(1229,16309330130),(1230,284757342343890301735884415038),(1231,102816619602090),(1232,119310904770704),(1233,3481969),(1234,117659421843502),(1235,129206173802669),(1236,1058470171944542410),(1237,3383659),(1238,517972787932627018),(1239,15503851727),(1240,1094498966815826037),(1241,101717040799896),(1242,1657420881280696400),(1243,128653464543262),(1244,3383667),(1245,14430109903),(1246,968361341596418201),(1247,8486484158686758821927),(1248,3039601),(1249,226506375364664),(1250,32342381659918725305417760),(1251,102816753819802),(1252,113260302041135),(1253,102816149790893),(1254,120409073909919),(1255,1094477526070509718),(1256,29922832695026113986052106),(1257,206715971100697),(1258,118207567044679),(1259,4280162596238945353778),(1260,247615514129579598823826194466),(1261,1026942225236975816),(1263,8670987648019868377263),(1264,13960339607),(1265,203417369329714),(1266,128655344132262),(1267,121510196510876),(1268,118211393167510),(1269,1657381842778980369),(1270,990912328639144095),(1271,12282224794),(1272,711652307833905182),(1273,128657491878086),(1274,13208332681418425950255),(1275,3121467),(1276,208914994790429),(1277,2941239),(1278,129207314800838),(1279,3984965145965462413344),(1280,100066161844271),(1281,194070782345272),(1282,3800443640588603170833),(1283,206715098955832),(1284,1040456872678252694),(1285,1711431637256339501),(1286,11745411115),(1287,11744403495),(1288,129205167063215),(1289,202317119225873),(1290,118211795869846),(1291,1040432681274695830),(1292,13651108582383788974135),(1293,12507342870528068485154),(1294,121510465020114),(1295,118761685827751),(1296,102816082665626),(1297,11745444009),(1298,7895931630504640978999),(1299,761196307687768200),(1300,3468267142023601340458),(1301,767575416430541658444316205106),(1302,103366625961301253300871199),(1303,93694961032856553415655455),(1304,35365102064335521627570210),(1305,1058466323049865370),(1306,202322018664528),(1307,208914390679612),(1308,134704402981042),(1309,11208482970),(1310,1094495120404332698),(1311,202317320814640),(1312,3449191),(1313,127008023109834),(1314,118211594215574),(1315,14430126247),(1316,1026942225639637192),(1317,3948017595378309505050),(1318,133602609111123),(1319,118211594543254),(1320,62871706577752443885592712),(1321,1026942225236984008),(1322,206715904393304),(1323,1693417237404647449),(1324,102815948423322),(1325,111611974123661),(1326,102816283893914),(1327,963858291522977822),(1328,1585318751786762257),(1329,3023201),(1330,1094495120471548054),(1331,1026938926232289433),(1332,127558852591655),(1333,1094498968963555482),(1334,1058466322915647686),(1335,819750799357165599),(1336,1292584776276574240),(1337,120410617782426),(1338,86441406115155582617075737),(1339,517965640100200504),(1340,423388948413792288),(1341,7600896314770914394139),(1342,32342234076958386819817534),(1343,50033282596926),(1344,12214255646),(1345,12618523257621661278230),(1346,13893189783),(1347,8634067138824709456076),(1348,986391685037965471),(1349,7505387856700126030729720984199195),(1350,874020428042537562464584007714),(1351,199018786078794),(1352,14430101585),(1353,206714091937817),(1354,24696660016),(1355,202317388120143),(1356,86441664356061815668711446),(1357,1040449725517127830),(1358,846817485871376203669716557846),(1359,27918057534),(1360,1026942225639629000),(1361,127008023134358),(1362,3468267126628559306774),(1363,10671562897),(1364,104575551798932480008347677),(1365,1099011914909311159),(1366,202317388111945),(1367,6899902035468321898550),(1368,102815008792721),(1369,120407261962397),(1370,120407194837137),(1371,133604757151925),(1372,12986931214640310984736),(1373,1585318752055197721),(1374,87421510402193),(1375,8966176092744169619654),(1376,3121511),(1377,129758144053323),(1378,208923115028572),(1379,423386747645460509),(1380,227808473537925018619830550550),(1381,27506014208585616442236954),(1382,69293514628531661270652851772896010322),(1383,25569247294),(1384,522476936711864382),(1385,129207784677578),(1386,6789122479188201341073),(1387,226507180834876),(1388,1094503917571113162),(1389,127558852821191),(1390,15571149026),(1391,1094500068944937170),(1392,113813011087441),(1393,28454928446),(1394,129207784538314),(1395,12617996332616565317657),(1396,129206576603341),(1397,10671538321),(1398,113813010128967),(1399,127558852821199),(1400,936845490858893452),(1401,1022419931562893483),(1402,10671570977),(1403,14429708442),(1404,3468267139824309649430),(1405,3468379733113528795161),(1406,14497276114),(1407,522476937382953040),(1408,119859250978966),(1409,15975159621249294188566),(1410,12349530290),(1411,109413756493990),(1412,8154397742012795330696),(1413,10671562902),(1414,8966176092744169717970),(1415,100059182276625),(1416,15503999081),(1417,127008761307302),(1418,10738720791),(1419,1058466873409683661),(1420,11208491167),(1421,1711427238203187229),(1422,1058470171944542317),(1423,15503843530),(1424,102266258841655),(1425,12282232991),(1426,1058466873409659034),(1427,990912328102273183),(1428,127247117292271189629788182),(1429,1058466873409667279),(1430,269901154809080565501125787682),(1431,202317321011279),(1432,252563344724350999822212415498),(1433,1058470171944542412),(1434,118761684885527),(1435,12765570287405264789533),(1436,103366642786331),(1437,810743601982406702),(1438,127558852821031),(1439,127008760471591),(1440,423388948413931582),(1441,127008090284185),(1442,208914927673436),(1443,208914457788501),(1444,1693555777816100905),(1445,73450951463264434129682638),(1446,783714851821568028),(1447,1666456664482406450),(1448,819748594294071313),(1449,1094504467595583690),(1450,12322848430735546228806),(1451,8296332500252484433236495423520786),(1452,6937420966373282454330931436748870),(1453,3911061066183835140114),(1454,122105197404643204859756578),(1455,11812593707),(1456,14021182884461054394413),(1457,127008023134391),(1458,1693413390255104088),(1459,1585318751786762269),(1460,222108463186019),(1461,940924498815185734790084386826),(1462,133605361385687),(1463,127008023134361),(1464,4280068014049029750816),(1465,819750794995089425),(1466,118211594469399),(1467,127008090284182),(1468,133053592027315),(1469,1089973926376063130),(1470,1099011914909311157),(1471,6369280803736156874078513518837819),(1472,846785747288966696202599587919),(1473,129205167038618),(1474,202317119488077),(1475,50031940075545),(1476,120960977158219),(1477,111838699131638170830815314),(1478,8634067138824441004186),(1479,1094477526137757862),(1480,1585318751249891357),(1481,15052993575242659594306),(1482,127008090284191),(1483,118761685827743),(1484,423388947876921376),(1485,3724368744495445259213762556098501381221564482),(1486,1044962122311327951),(1487,1089973376687325334),(1488,1089998115900416159),(1489,1094498968963571890),(1490,13356097706),(1491,1089968428347703312),(1492,127008090284215),(1493,1585318751720087632),(1494,8929215044004330766538),(1495,8929070911221921120426),(1496,3247018814125625303065),(1497,2028384577127457100133599765872650),(1498,4280162592940142247998),(1499,127008761233513),(1500,8966176069101918019757),(1501,3948071657818311819343),(1502,708130114515642441741661061145),(1503,282281160255261593010564563010),(1504,127005942538393),(1505,202317388111920),(1506,8966135553749580988598),(1507,127005942538418),(1508,282282369181081207639739269186),(1509,6494033124652764766344),(1510,9003105606939157643476),(1511,133603213639863),(1512,104575551798932480008118295),(1513,282282369181081190045405478946),(1514,8929282601847367581903),(1515,129207314809039),(1516,208914927550524),(1517,1058470170803519662),(1518,11252964273515818975266),(1519,1585318752055173137),(1520,11812593815),(1521,194071050715184),(1522,3984920108869139955744),(1523,8412701696994047139994),(1524,2028404386888390116774549011972106),(1525,8597223195222067519686),(1526,30226318708691662164000839),(1527,129207314800721),(1528,1585381974108504152),(1529,1044962122311000233),(1530,11031603344631304355874),(1531,11745411217),(1532,188573224206392),(1533,125358755668118),(1534,8634058126127695184017),(1535,32947102851160270671609890),(1536,12282355873),(1537,28413151371729298268962848),(1538,1094478076094881962),(1539,15503589551),(1540,8966176092744169758924),(1541,1711427239075872857),(1542,1040428282691272873),(1543,129205167054999),(1544,15503581354),(1545,833265998165647414),(1546,8523422699330979070151),(1547,13651113095330338922551),(1548,1896072624640639014),(1549,11745370263),(1550,1026940026482221263),(1551,3947999581528549203985),(1552,1040455773166624934),(1553,1612398074918617126),(1554,1089970077414260850),(1555,8523422700980582056135),(1556,8080637762576642129948),(1557,125356406612143),(1558,13651113095329265180727),(1559,1878064824006098994),(1560,15975159617400802197542),(1561,93695994050526330485137446),(1562,125908511481958),(1563,1044962121573064870),(1564,13060772240176380764199),(1565,837768498281513018),(1566,981886985562701887),(1567,11812593833),(1568,102266795712543),(1569,102266796490815),(1570,56523923687580202316316702),(1571,12416393279),(1572,133055739748507),(1573,810742502202261534),(1574,133605830893746),(1575,203967125225532),(1576,4280162592940007850034),(1577,65289410570967669760229521),(1578,3984978658963770294314),(1579,1094503917571063974),(1580,1094503917638443174),(1581,1860043827621675046),(1582,121510666354899),(1583,7969898751338826875028),(1584,12282364079),(1585,783712107270357025),(1586,837755302798901281),(1587,6715425585332479049791),(1588,85772108242972),(1589,119856968712281),(1590,463922442423967761),(1591,69519654779405142975774766),(1592,6863008549519725232191),(1593,837755298839748666),(1594,224308023312483),(1595,282281160255261575416230772770),(1596,14429708433),(1597,1053962723422486682),(1598,120410953179295),(1599,4243165512103071318041),(1600,104576031423286146071388186),(1601,14429921439),(1602,986391685037899935),(1603,981884786002575423),(1604,14631010397),(1605,981897978128842799),(1606,133054732345422),(1607,133056611393642),(1608,133050571595792),(1609,963870387493060671),(1610,7600878270131204579382),(1611,8486321992267675230262),(1612,6494028621053070286984),(1613,6641620596288667238430),(1614,27808540869951695685419030),(1615,819750799357239312),(1616,990912328639144093),(1617,15638143144),(1618,13355929156955920621615),(1619,119857371389982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a367c36915b1 0xe44367854308ba 0x16ea367c4890fbe 0x12d435b49dd86d2) (w 0xf3c24986d3095a 0x1714396897712b2 0x10ec03487770852 0xfec2c58adf03b6)) (q (w 0x27741b783df0806 0x148c56e8577000e 0x1f743ea87df0fb2 0xe3c3eb83710b1a) (w 0x169c5a9821d0b52 0x1b3c26885430912 0x7fa10ec3890722 0xf3e2ef827d037e))) (q (q (w 0x92c126809d0c45 0x1a6411d82c50582 0xbdc2ff87530cfe 0x1f3c0ff86f905c2) (w 0x1f340e081bf0fa2 0xfee0f1819f0fba 0x147c1fd80e10f29 0x227c2bb85cf000a)) (q (w 0x2415585e50512 0x65c1e782a70fbe 0x3862a1821d0aea 0xf3e2ef847b0be9) (w 0x38462581fb0d92 0x227c2a1857503ae 0x1b242ba40e1843a 0x6f4222828087f7)))) (q (q (q (w 0x8741fd4429832e 0xb7c5fa43fb8a86 0xb0401381f505b6 0x1ce433f86990476) (w 0x1a43bb824f0b8e 0xbdc13f87d10df2 0x99421487cf07f6 0xec41db85f50bbe)) (q (w 0x1f743e6858b06ca 0x75c0cf85770b1a 0x16a410e889f0aea 0x8a41118205032e) (w 0x3842d183f50b76 0x233457140e18a86 0x95c121421d8a76 0xcec07886d087f7))) (q (q (w 0x122662380de8853 0x310a256c3b10b15 0x148e19c82f70062 0x1ade25884c30f45) (w 0x1b263d084b31089 0x183a367c72d0b89 0x2b042b146d18e76 0x1cee25987ac8e73)) (q (w 0x1ada3a9c4b30f5d 0xa1416748cd9906 0x2b060f1823e93bb 0xb4a5a9c4c30f29) (w 0x1adc05f8bf58376 0x148c19e8b53119a 0x23342618798919b 0x5dc28648cd8676))))) (q (q (q (q (w 0xce446680311953 0x32b60fc82429957 0x1ddc3d884311721 0x2e460ae818102fa) (w 0x312c615833506a9 0x122423e829f132e 0x159438e89371722 0x6bc0de87e10af2)) (q (w 0x12941698371033e 0x1f6405c84a305a2 0x24f44c087df0962 0xcf44668c471956) (w 0x122617b84a90c2a 0x1f64466c0b91265 0x24f625482ed0962 0x32ae19a83331895))) (q (q (w 0x912657c0e10fc9 0x2ef2658c1db03ae 0x6cc0ce415f82be 0x32225dec5550a8a) (w 0x180a659c4ed09ca 0x10b42de8a3105be 0x32d629686110c26 0x1eda65bc4251029)) (q (w 0x9841d34cb981d2 0x23407243a784be 0x1b1c02686269977 0x9d613a8c40997b) (w 0x1baa609c2ed1825 0x148451646eb8a3a 0x24e28c80928a43 0x2eaa28ec51d166d)))) (q (q (q (w 0x146c5c04a2d8a26 0x27fe28a89fe966f 0x2b7a4e8c18b13a1 0xd6c45a4adf9336) (w 0x2e062598bb0916b 0x26721e6c3590799 0x5b4502499d8a36 0x7c60c381f0940b)) (q (w 0x2cb25d5c5151775 0x153c5ff4b2d8aa2 0x28c62a88a309763 0x1bfa009c42f0025) (w 0x10c637442f8a9e 0x2b9e2898ae68dff 0x1c5a062c5190189 0x14545a047178a2a))) (q (q (w 0x29f628d8a7c9683 0x2712009c4c10025 0x5dc5c849c58a2a 0x146628c86c49723) (w 0x1b1630f863b00a9 0x23ae06285e711d5 0x13925ddc44708d5 0x14ec2b14bff89da)) (q (w 0x31be1eb898e9883 0x1ef2451c6151145 0x228a65fc775084e 0x672660c4890642) (w 0x912661c2eb05d2 0x15642454cc5833e 0x2cea663c55506d6 0x23fa664c2eb05d2)))))) (q (q (q (q (q (w 0x259451b48ff8c2a 0x15c4485858a9997 0x15e45fc8496999b 0xb9a5fcc61506f2) (w 0x102667c6590d36 0xa545e94cd187ee 0x1c1444c88ab151a 0x334e6308522951b)) (q (w 0x16d43808a8d18b5 0x140c66085310b56 0x15e424486150642 0x14c40ae8b2298b7) (w 0x260429184890c2a 0x201266accd305ee 0x140c27987b5156a 0x41c058815499af))) (q (q (w 0x1ed440286ff02e6 0x335428184f319ae 0x15e43018751126e 0x260429184890aba) (w 0x335e19d8cd305ee 0x201466cc1731565 0x336e28184f30f6a 0x1ed4164817306a9)) (q (w 0xc6c19085710bbe 0x28c440786130a86 0x16142c185e50bce 0x226430186010aee) (w 0x3354381870512ca 0x202c3ff87e70912 0xbdc4c08cdb19ae 0x337619d852319a6)))) (q (q (q (w 0x22642cb8a9318ed 0x337e38087051356 0x1dec20e803900d5 0x1e6466f89090a5a) (w 0xc7c1aa8c471992 0x28dc48b831b05f2 0x148c2448615168a 0xcec2d588070fce)) (q (w 0xbdc669898102e6 0x10944d7880085f3 0x24dc2968ce1883a 0x122430a82f90ec6) (w 0xbdc4c08cdb1016 0x318a17cc33b19a6 0x1ed4660815d0a1a 0x337440685ab05f2))) (q (q (w 0xcec66b82f71302 0x48217cc52319a6 0x168a02dc0cd00b6 0x199c0d4412183fe) (w 0x16d462d86590353 0x1e6466082e505c6 0x5740b981770f6a 0x1ffc40387e70672)) (q (w 0x334c17b898105f2 0x6a42b14c5b8676 0xce42448a8d0cb2 0x15e43ff88070fce) (w 0xa54380888d0b6a 0x335438189650c22 0x316c1aa831b0b56 0x260416b8cdb1016))))) (q (q (q (q (w 0xbe419d8cd305ee 0x158c54a8bc88353 0x17ac0d481c70396 0x268c4b28bd90c22) (w 0x1c043838703111a 0x201c2d985ab19aa 0xbdc4c08cdb0ffe 0x316c1aa831b0af2)) (q (w 0xb5c669833b1016 0x89402041a985f2 0x55c03583f70256 0x10c4400877b082e) (w 0x6a448f841d084a 0x202c2bc8c5b06aa 0xb5c66d84890c2a 0x334c17b898105f2))) (q (q (w 0xdc400940418676 0x1a6c55f825505ce 0x196440783930d06 0x72c14a85e71462) (w 0x16d440685cb0bfa 0x202419c891f0b56 0x268c3ff88070fce 0x14b438288990e0e)) (q (w 0x185466d804119c2 0xcec17b898105f2 0xd52009c48919a6 0x184418d83210ede) (w 0x1c0c4b280130bf2 0x336c0208ce10a5a 0x334c4c082f905ae 0x122419d82f70c2a)))) (q (q (q (w 0x26041a98b228027 0x106009852305ee 0x9741a98b230eed 0xbe60dd84108353) (w 0x4c291833d0351 0x26320d4c4310082 0x924169819f037a 0x95c62582e90352)) (q (w 0xcf4009804104b2 0x10641b883398a46 0x260c3f0433b93c2 0xce21fbc37106f2) (w 0xba450b87e106f2 0x10412c82571896 0xce6291833d0026 0x5b432cc0b50f29))) (q (q (w 0x1ddc29184890eda 0xcf4009804104ba 0x179c2ea469b8132 0x9ec4dc87e50edb) (w 0xb3c29c872d04ca 0x15dc0de85750b96 0xdc41bc83f70fc2 0x6a412483390d36)) (q (w 0x96412b8c4b05d2 0x148c19e80130082 0x312c1748bf48673 0x4c020825904ae) (w 0x3041fbc523067a 0x148c19e83390fb2 0xce619e833b0fae 0x122430a89090cb1))))))) (q (q (q (q (q (q (w 0x97419e85230eee 0x260a19dc0410026 0x172c2bc87e10016 0x92419d87071346) (w 0x96425685230352 0xcf402083390026 0xf5c444404187ee 0x168c1fa85ba8353)) (q (w 0xcee2bc88768673 0x56219ec57910e9 0x10400983f786a6 0x184451886128027) (w 0x19662f3885c8913 0x148c02080bb0025 0x1061e1859a8027 0x267a291c4c31149))) (q (q (w 0x231234dc1970402 0x2e4168476f85ca 0x231613f8c4c9113 0x26061e781b70a89) (w 0x13924c6c4470ba5 0x5fc3d84a8d910a 0x130c28188a4952b 0x14ec39c860e914b)) (q (w 0x155466147398b56 0x318e2f3887298b7 0x15540ce4cc1833a 0x335613c819c99a7) (w 0x15e42ea89c10b8d 0x8245d949c18a76 0x196c35783269767 0x1ec41a087b68d5f)))) (q (q (q (w 0x1ddc5a988d499af 0x5f40bf815d0c2a 0x1e6a66ecc430066 0x33741a0877d09be) (w 0xc9466b817f02fa 0xcc30a820d0b6a 0xa241414ce39886 0x1acc18a845b064e)) (q (w 0x206435d81091942 0x13b427984ff102e 0x14cc25984c10976 0x57400986151212) (w 0x206c409831b0066 0x13b45a244bb8862 0xee451e84e71046 0x7f441085ab0b32))) (q (q (w 0x1306084831703c6 0x183412982970d5d 0xa5e00985ab147e 0x10f45a884a112d5) (w 0xa5c41081fd062e 0x130440c84f3087b 0x1fa418d815d0df2 0x1c044d584311036)) (q (w 0x1c0c4b287071346 0x1df40be879b0976 0x338c66b803302fe 0x166441044a19886) (w 0x13a40f181fd0772 0x182c40c8109062e 0x10f418d84ed09e6 0x12cc05084950876))))) (q (q (q (q (w 0x268c4b284a1102e 0x1c1c38189591356 0x1e6c21884bb0e02 0x1f443f4881b0efa) (w 0xc6c0ae86f90c2a 0x335c0be817f19c6 0x136a21ecc430066 0x10e43ed84a18772)) (q (w 0xc5c12480e70212 0xa5c3f181fd1422 0x1c0c49f89a312ca 0x185429987010e0e) (w 0x338c18d815d0df2 0x1ddc21887dd0f9a 0x335c0bf843d0682 0x326a14bcc430066))) (q (q (w 0x139c52d813d053e 0xc540fb8cdd0492 0x182c3ed8109062e 0xd0414b84ed09e6) (w 0x1be466b817f087a 0x4f618d8c430066 0xa5e3ed83411031 0x208a21cc5030279)) (q (w 0x179c3f2443d8bce 0xc5a21ec43d0682 0xd043eb44bb821e 0xd041e04b51902a) (w 0x326e2bc85fe8783 0x2f760e68bdd04a9 0x33762128a970b92 0x97466e85ab155d)))) (q (q (q (w 0x1fa440d83c100ae 0x338c50086f90682 0x1c1c4d1813d0646 0x310c019815d0e2e) (w 0x9f43f243c18872 0x99429c8c2b0baa 0x7f418985a31422 0x16a42d586070fc6)) (q (w 0x1c044dc831b0df2 0x310c019815d0e2e 0x2abe1e087df0872 0x160c4e283bd0d75) (w 0x179c29f87e30bd6 0x18a438985791422 0x183412481cd031e 0x1f745578a970b92))) (q (q (w 0x25941e087d50f9a 0x1c5c38387031346 0xcc0ae86f9084a 0x4f41918ce31886) (w 0x2df463343bd8872 0x91457981f70362 0x10f437c8c430486 0x274c3ca41b18bca)) (q (w 0x1d7c49b88991722 0x18540d8860d0ec6 0x1f4421c8c430066 0x2e442188be28363) (w 0x92412e81830eee 0xcc37c86150362 0x60e09e81151886 0x9743be843117c9)))))) (q (q (q (q (q (w 0x24420d8c6150492 0x15dc2bc881f071e 0xd043be84310b8a 0xef45a886f90306) (w 0x17121e0c7071346 0xee444385c917ba 0x78c0fe88210b32 0x268c1e080570486)) (q (w 0x280438087071356 0x1fa409e832319c6 0x60c1a081b11036 0x1be4019815d0872) (w 0x6c61de8b511886 0x1df40c084c30f35 0x6c429885330862 0x57430a81830682))) (q (q (w 0x60e21c8c430066 0x6c63f183411041 0x7f44b583d70975 0x60c2d485ab0362) (w 0x4f408a83bd16a2 0x4f637c8c430636 0x9f412381bf0a8d 0xd2412141839856)) (q (w 0x1be462181fd0066 0xc4c0c182428693 0x7f42d185550692 0x1be42d485ab0362) (w 0xd4c01941839886 0x90c37c43499886 0x3420c43498692 0xf0622d85dc877b)))) (q (q (q (w 0xee421cc88716a1 0x24dc2cc87170a66 0x28dc3ac87631356 0x4f4019815d0c2a) (w 0x7f40d881e30306 0x10f637c8c430692 0x1d644d58b890b31 0x13a40508a828977)) (q (w 0x166426083b9102e 0x14d438089591356 0x1e6c21884bb0986 0x5fc0be81090efa) (w 0x13cc66b8297065a 0x185421e84ed0a06 0x78c0c1803302ba 0x310c1a481fd0362))) (q (q (w 0x139a21ec7d10df2 0x13cc14b84bb8212 0x1306276850319ae 0x310c01986151721) (w 0x10e2443c43d0682 0x57430a85330e2e 0x16641dc8c430066 0x4f451b87591356)) (q (w 0x7f40d881e30306 0x10e637c8c430692 0x5fc3bb8b5314c1 0x310c019815d0c2a) (w 0x2716061843d0682 0x271466b85030871 0x28dc1dc84c08873 0x1c0c4d589650b32))))) (q (q (q (q (w 0x60c09e84390e02 0xd240fe81b103c6 0x332a0c1c6f91886 0x221c66b87030a06) (w 0xd040c1879502fa 0xd240fe81b1087a 0x310c37c8033027a 0x93c32d8344827b)) (q (w 0x10c42e285c9039a 0x1a6c62541838026 0x6c612e826104be 0x60c3bb818106aa) (w 0x28dc18d8323064a 0x1c1c38189a312ca 0x4c3e9813d055e 0x163462387dd0f9a))) (q (q (w 0x18545ef41838b56 0x1f6405c80e2868b 0xca462584b1003e 0x6c425483550656) (w 0x14cc296815d0693 0x311c00987d30c2a 0x1b400f8c4a8873 0x6c41aa832b0652)) (q (w 0x2e441a441b182ba 0x4c3e9813d0c2a 0x10740d88531188e 0x60c1a287770872) (w 0x1f4c09e86150b1a 0x2e0a0c1cc470026 0x3466a89fd021e 0x4c3e987df05de)))) (q (q (q (w 0x6c625887d8821f 0xb34254800d094a 0x2e40d842cd827a 0x311c09e82cd05a6) (w 0x22240d842cd8f2a 0x1e54623813d059a 0x4f405a82d08363 0x14b2166c795188e)) (q (w 0x43c3eb842504e6 0x1f5430a80b505a6 0x45462387dd0f9a 0x1f943ca81830fc6) (w 0x1f4c09e82cd04fe 0x91a087c1b10026 0x26142a34183835e 0x1f8c5d587d68363))) (q (q (w 0x38c2d185791342 0x88c10b85470fc2 0x340e0800504be 0xb441698cd504fe) (w 0xd5449e80b505de 0x43c3d8832d02fa 0x1f4c09e8795188e 0x1c62087c7df0026)) (q (w 0x39c08487db1586 0x17243f185a9062e 0x1c1c49f89a3147e 0x10c40b685330e02) (w 0xcb43e78615049e 0x3352166c0130fa6 0xd541a4c25f04c2 0xcb4166877702fe)))))))) (q (q (q (q (q (q (q (w 0x4c3e9813d0fbe 0x10f613985308873 0x1f343ea861516a6 0x9fc3f280c30fba) (w 0x5a400987d3027a 0x43c21c810f0f62 0x2594562822a8873 0x1ddc3a483490072)) (q (w 0x335416684c30c02 0xbac49385e71956 0x9fc3f2843905ae 0x1f7c00987d3027a) (w 0x6d416742cd821e 0xca4195819d05d6 0x4c3e9813d0626 0xb3616684398fbe))) (q (q (w 0x1854261892f1689 0x14e446287e48983 0x26ac4b28597168a 0x1f4c09e87010e06) (w 0x1aa443c5ab0026 0x221c2968927883a 0x85c0fd821b0fc6 0xba41758c4b0986)) (q (w 0x5740f1813d0c2a 0x4c3e9816d0eee 0x26861a48b04927b 0xcb449e89c586aa) (w 0x5b40b487770f62 0x4c3e9813d02ba 0x3354582493d8fbe 0x14e42ba87e09403)))) (q (q (q (w 0x2c2f385d51156 0xb3c16987e504ca 0x7ec50081b5171e 0x1f7c00987d3027a) (w 0x1f9429c89b09507 0x16ac26085970c1a 0x259444c8a830fc6 0x1c0c38289ab1372)) (q (w 0x18545a985310e02 0x30c00987d3027a 0x15ca260c93d03c6 0x1f842bb81c1160e) (w 0xb424d8c8ab0bfa 0x2a0e00481b519aa 0x130608784c10599 0x7ec29888870fc5))) (q (q (w 0xba41758c4b0986 0xb340f1893d0982 0x4c3e9813d0c2a 0x87c0d8410f821e) (w 0x1f4c0fe84450b46 0x267c62541b18026 0x1f4c0fe813d0362 0x7f40c1810f0026)) (q (w 0x43c00987d3027a 0x174c23286d88307 0x1cb43ac85fd0bfe 0x1c8c4d588990e7e) (w 0x1f544c985790b2e 0x1f8c2d587dd0f9a 0x2f84169421f8fca 0x333420987e0859b))))) (q (q (q (q (w 0xb2447a82d70a92 0xba4625832b0626 0x171a209c0130fa6 0x17fc3a789a3046e) (w 0x151c2d185a90bce 0x1f3c3f2855d0af2 0x33342d187e1088a 0x1d1c4dc85d50a72)) (q (w 0x104c2f38b530c02 0xb5c18982650592 0xcac47a87e5188e 0x4c3e982e91896) (w 0x43c3148b92846f 0x2a4c2c185eb0bda 0x1f343ea86010c06 0x8143ca82d70fba))) (q (q (w 0x4c3e981f716a6 0x12ec3d84413988e 0x13cc28183b90fb6 0x16ac087859909da) (w 0x26ac222c0130fa6 0x7ec3f184130e8e 0x312c11b81e303ee 0x8de00987d305d2)) (q (w 0x2922209c6151575 0x130625184a70756 0x174e0bf85030f61 0x8da443c4b70125) (w 0xe442b9423785d6 0x10c4454493d8a8a 0xd440194aaf8986 0x8de00987d3046e)))) (q (q (q (w 0x1052557c615155d 0x2c1409e43838706 0x16ac4e04ac3846e 0x1f8412487e3158b) (w 0x9944c2823f11da 0x2b0c13f87e50bce 0x8fe00987d3027a 0x232c4c2c5790ac5)) (q (w 0x6c44c985d50e82 0x6bc0de8cd50fc2 0x1f7c2f3823f033e 0x2b0c13f87e504ca) (w 0x6be00987d3027a 0x2f620d8c1b50279 0x17544dc87590a06 0x4c3e989510a72))) (q (q (w 0x8fe3d887e50bce 0x15dc2e382310889 0x1f842d587cf0ae2 0x26e44d185d51326) (w 0x183c3ac87611356 0x8fc3f185490b56 0xcac2f38cd50362 0xc343f281af065a)) (q (w 0x1f7c561826504fe 0xc6c09e80130fa6 0x179c2bc8738835f 0x2d1423686d88363) (w 0x1d1c3ac88ab0b56 0x275c3a089b91346 0x1f543f189930baa 0x23d43f287dd0f9a)))))) (q (q (q (q (q (w 0x4c3e9813d035e 0x8c62bc843904ca 0x8fe19c82230b45 0x8fc1aa8b9116a5) (w 0x1cc449b88991156 0x151c11b86150e6e 0x4f40d788f50aba 0xc3611880130fa6)) (q (w 0x171c21cc24f0eed 0x43c2d487cf0ba6 0x8dc1aa85a30486 0x8c4186823f035e) (w 0x6bc47a855d0a8e 0x15e400987d3027a 0x8c64a782d2821f 0x43c3f082370382))) (q (q (w 0x76c666430d827a 0x2d45a989b0888b 0xb4c2e9c13d046e 0x17544dc87470382) (w 0xc4c132830d0a72 0x1f9411b810f0fc2 0x1f4c09e81af11ea 0x23d43f285e70026)) (q (w 0x4c3e9813d035e 0xca40da8c4a821f 0xc3621d8bfe835f 0x1f8439bc1c11999) (w 0x2e0c2a485e7043e 0xc440f187df19aa 0x2b0c13f87e5021e 0x87e00987d3027a)))) (q (q (q (w 0x8dc3ef8c2b0599 0x2b0c10f81b504f2 0xb3600987d3027a 0x1f6c3a389b90d11) (w 0x140c27985d30f62 0x179c0c182d309da 0x9fc3f2830b046e 0x1f4c09e8ac3036a)) (q (w 0x43c16682010026 0x3352087c21f0322 0x60e16882d3036e 0x6ba10fcacf17b1) (w 0x293430841af8656 0x1bf43ac823789b2 0x87a166c8f71162 0x6bc16745d38086))) (q (q (w 0xcac1948c4b05d6 0x10c281821e835f 0x43c0d7827f0fca 0x6be19687b10636) (w 0x1f5a39cc2591819 0x1d6465a495186f2 0x1f5445887010e8e 0x264e08787dd0f9a)) (q (w 0x12fc45887590911 0x70c3e687d51326 0x1f4419583291896 0xc6c19687b10a06) (w 0x6be02181af021e 0x12263f280e10fc5 0x17f239cc1fd0e71 0x12d65968bb1096a))))) (q (q (q (q (w 0x17524c9c26f0585 0x2c0c146d18da2 0x6dc2b8857503be 0x4c019879c9363) (w 0x25fe4bf836e93af 0x672526c7a90339 0x334c1e74ac390de 0x212c0ce4acf85d6)) (q (w 0x21340d38814960f 0x1dc00987fc96a3 0x2e2629d886296fb 0x2e3e009833f1021) (w 0x14ba560c19f1581 0x28c259809312c6 0x294e5298afc8a5f 0x2e4e055809f0f45))) (q (q (w 0x2f7640881ed1041 0x29e25efc0990945 0x10c3ce8be38986 0x10c5f187ae97cb) (w 0x5ac0b4877297c7 0x303601f813e97ff 0x1ec2619c0131865 0x1ee265ac0f101f6)) (q (w 0x2844144ccb81d6 0x205a66ec79d0fa6 0x2e4e5c9879b0142 0x672671c4c30a59) (w 0xee42cc4ce590d6 0x30c6618861699cf 0x33a63c880470fc9 0x116c53984c109c9)))) (q (q (q (w 0xea41d7887a8983 0x33ae0098ae28753 0x2fa2676c0ab0589 0xd525f4c23b004e) (w 0x4c2bd4cef85ae 0x33c60fe8a228af7 0xd1c1748bb9159d 0xc4c1a5824299e7)) (q (w 0x2ec3544cf583fa 0x2a0e54182d28d53 0x90a67bc26d058d 0x16d43074cf9847e) (w 0x1c4c2f2862919f7 0x33f629c85410bbe 0xc04181802b03e5 0x100c2dd4cff8026))) (q (q (w 0x71c14a818e9a03 0x12042f84d038aa6 0x4dc01d85088903 0x111c6164d058272) (w 0x341e1a1810e985b 0x902684c5ab1949 0x209a685c3130592 0x2f3a686c0130066)) (q (w 0x324c4148d0f918a 0x22c2688c22d0026 0x105c4224d138086 0x171454b841d1a2b) (w 0x3444689872d0af2 0x14ec42e85390772 0x163c2d0885a9a2f 0x163e1dc85390b52))))))) (q (q (q (q (q (q (w 0x345620e84251a29 0x10944228ae91665 0x16a45684ae9883a 0x179c2f68bd29a33) (w 0x1844309820f17a7 0x347627d86ba9a37 0x33e268fc3d710a5 0xbbc5004d2183fa)) (q (w 0x280642b85a303f6 0x87c30885eb1169 0x97411d88029a47 0x6045968355038e) (w 0xb5c14986b70972 0xc6c30385ff119e 0x1c640f1807f1a46 0x1e142d184f314fe))) (q (q (w 0x10c42d4858f10a6 0x171c216842b15d2 0x1fbc42a88390b96 0x268c2bc885b0a72) (w 0x23dc37e8ae3129a 0x1dac44c8a9f12ca 0x10ac5c2458f8086 0x12fc2f38bc88c0f)) (q (w 0x2e1630185ff0972 0xa2c19683011051 0x12fc0be8b2d06aa 0x168c46781e30d6e) (w 0x2ba42e285a90c0a 0x140c27d88530f7e 0x14e43f78d1b09e6 0x259430b863110b6)))) (q (q (q (w 0x72c16b8249153e 0x2b8c4d18607170a 0x15e4021876b1132 0x2ba62c7883910aa) (w 0x233c25c84bf0d75 0xa4c106818f17a6 0x181c5c281cb15d2 0x1dac4d188990b1e)) (q (w 0x1fbc42a883915c6 0x7d22c7c0430af2 0x5e459141f5804e 0x172c218878515d3) (w 0x179455586589793 0x22ac65486b697a7 0x140c61488529a47 0x17043064c2989e6))) (q (q (w 0x5e428686b71852 0x24dc5e4824f0f0a 0x1d3c3a889651346 0x341c5e98d230e92) (w 0x15e469088031926 0x163c00988290c2a 0x205a2c7c53910b6 0xbb40e285c18582)) (q (w 0x8341328355031e 0x1aec51b85df0636 0x14942f285ed0302 0x180c2ff86b70972) (w 0x10b43f788551072 0x239421887850856 0x339a691c2490086 0x90c20b8ce783c6))))) (q (q (q (q (w 0x8bc47e85649a4b 0x34944018d170b32 0x1c9442285c70492 0x107421289a31196) (w 0x16ac02188e515c6 0x211247ec5790b1e 0x5dc0194d179a4a 0x349e5e986b7027a)) (q (w 0x4c41485ff1246 0x15e42e387311132 0x289401949238b56 0xb5c5e78817027a) (w 0x180a694c0131052 0x4c41485ff1a4e 0x2a5c20e8d169a4f 0x1d3c4d589a30b8a))) (q (q (w 0x248c1248d270e8e 0x16ac40185791a52 0x14ec42e88fd1a22 0x8ea2c7c5390b1e) (w 0x1c6468f41f583ea 0x13fc27d86c68e9f 0x8140f1833891fb 0x344667f83011247)) (q (w 0x347255cc4bf1571 0x25cc42c4d1d89fe 0x1c4429f4d1f8b1e 0x11c42f38bbe9a53) (w 0x183c2e3839f07ce 0x11c62d58a3f146e 0x34ae2f385ed18ed 0x1112696c1bf1625)))) (q (q (q (w 0x11164b9892b037a 0x2efa0d6c1ad0475 0x339c18b492b885a 0x34a25dfc10909ce) (w 0x2cfc11d4ce79a3a 0x333412c8d1e967f 0x163c42c8539037a 0x2e1421585cc9a3f)) (q (w 0x15c46588ccc9a5f 0x34bc2d98b849a63 0x302e605852c9a5f 0xc7c3144d339a3a) (w 0x994133885d19fa 0x15c40cf82c11866 0x34bc38985770b0a 0x216429c87ef0a7a))) (q (q (w 0x1d1c3ac86170d32 0x21542c78d130e5a 0x349269ac0431072 0x21143c28d2584ba) (w 0x10742128d378862 0x205c69a85ab147e 0x1cb467587251a3e 0x346268fc0431a26)) (q (w 0x78c0f285a31a56 0x161468e866b035a 0x34d438887130b06 0x1fbc42d853d1a5e) (w 0x1d1c675894d0a72 0x21542c78d130e5a 0x347c40180431072 0x7b459f85c69a33)))))) (q (q (q (q (q (w 0x347c4018d190b56 0x216429c8ceb129a 0x344c39680430b1e 0x17e421685cc967f) (w 0x16d4309860f1a3a 0xb6c31445cd863e 0x24643144d1985be 0x78c2d185a9122e)) (q (w 0x200c118819f0476 0x205c675894d088a 0x1c4438985cd1a32 0x215441c885b0a7a) (w 0x163c42c85390fde 0x344c3ac872d0086 0x2b422e6cb3f05ae 0x16142fc818f1a3a))) (q (q (w 0x245c2e3842d063e 0x17342d58a3f08e2 0x344c3968759167e 0x163c3f788551072) (w 0x2c4469744718086 0x20e4689872d0e8e 0x163c42c853910aa 0x15dc57788448b9b)) (q (w 0x1cb451f85c7084a 0x216429c85ab1162 0x3462577c0430b1e 0x15dc40b85c70b6a) (w 0x1fbc42a85710462 0xb5c2c788590a72 0x8ec49181f4967f 0x1cb459f819f0cfa)))) (q (q (q (w 0x1c4c40186751a26 0x216c29e85cd1a42 0x14e4238882915de 0x8c2238c0430b1e) (w 0x17362b88ccd03be 0x2e1233ecd1d0c19 0x17dc56849238c0e 0x16fc2e18d1d0a5a)) (q (w 0x14f438889230b06 0x10c2c788551072 0x1d1c396870108e2 0x19642ff49239a26) (w 0x6fc2b84aef9a46 0x185c34c8aef0aee 0x1d1c3ac89230086 0x216429c84711a26))) (q (q (w 0xbb42e04b3f8b1e 0x6040c78355051a 0x183c35b8d1d0636 0x34ac3c288c915a2) (w 0x2cfc401824b049e 0x160c2c28571033e 0x185c34c8aef0aee 0x215441c89230b56)) (q (w 0x163c42c85390fde 0x1d1c23882490086 0x19622e0cd130eb2 0x183c132826f19fa) (w 0x346410685b51a22 0x185c40b863105b6 0x8b469084451052 0x216429c87ef10aa))))) (q (q (q (q (w 0x72c68987590086 0x19d442d84710b82 0x248e2c7853d0e26 0x2bbe68e84bf0bf9) (w 0x2cfe48b8d1b0b7e 0x20a450085a90c1d 0xa4c17187a3167e 0x34646958629102e)) (q (w 0x1c4c49188030496 0x20e442d853d0e22 0x163c29c87ef10aa 0xb5c68987590e8e) (w 0x248e23885c10396 0x2394597841d1a6d 0x10c57187250b56 0x34741068b5c9403))) (q (q (w 0x160c2fc8ad10c1e 0x14942fe4b3f8396 0x200c1258d2b15a2 0x16ac59f88e51402) (w 0x1fbc42a88391246 0x1d1c39680430b1e 0x17040e58d130eb2 0xba40c1447188e2)) (q (w 0x7ec4d880bb0caa 0x216429c88570b46 0x324c00988290b1e 0x170623888031a0e) (w 0x14e4693889b1791 0x11c44018d071926 0x10ac25c86ba9137 0x268c44c85c90c02)))) (q (q (q (w 0x347430687610ebe 0x17042d4889b0b06 0x20e46908c9317a6 0x4c414853910aa) (w 0x14f4388885b08e2 0x143435b489b8b1e 0x18343af88990c02 0x93c3c281791852)) (q (w 0x17042d48d071136 0x3484649880317a6 0x11c4009882910b6 0x2bbc306450d8a72) (w 0x1cbc39889651132 0x1c4442a88391792 0x16a4683858f0a7a 0x324c4018bd30b82))) (q (q (w 0x4c414885b1a42 0x15c22e0c53908e2 0x21642e085770382 0x216c6908c930b1e) (w 0x14e423880131052 0x2c419581828b83 0xb8c0bc87a306aa 0x92c12786290f0a)) (q (w 0xb5c2e08249049a 0x200c6498d070a1a 0x216c29e8d210e26 0x14e43f7885710aa) (w 0x4c414858f10b2 0x137c3c240b188e2 0xcc0bb81790f46 0x4c4148615027a))))))))) (q (q (q (q (q (q (q (q (w 0x5a455887be8a1b 0x18343b189370a62 0x137c3c281791852 0x341c65487a30d6e) (w 0x14342228bd31006 0x18542c788590a72 0x16ac23880131052 0x944695450d8162)) (q (w 0x1e8c3c28aaf04a6 0x574512817702f2 0x215440b813d0066 0x170600988290fde) (w 0x226429685c30bf9 0x18343b1875f126e 0x1e1435b81791852 0x200c683824f1952))) (q (q (w 0x14342e0844517a6 0x216429c80b10b56 0x4c41486150b1e 0x1fc45a40b188e2) (w 0x14360848b2488e3 0x170631086650359 0x140c429850d0f7d 0x305a286c4ed09e6)) (q (w 0x1efa332c85d0cb2 0x39c3a747638212 0x105c1dc859f062e 0x226e2b684188e9f) (w 0x2b8c4658cc50ac5 0x26c64b988169247 0x1d1a500c4f51731 0xc6c1aa471f8e3e)))) (q (q (q (w 0x2bbe39285969563 0x2c962d581e318a9 0x211259fc85b0486 0x1bd4212837111e6) (w 0x2c44d188cb0b96 0x2d760218ae30af2 0x21625c2c4f30a65 0x216a5e4cb5d180e)) (q (w 0x8f4218823f0e1e 0x96412e8ccd0f0a 0x10c5ae88591792 0x1cf433289b09793) (w 0x150c0588043153e 0x26c650888291792 0x107421287251a2d 0x216c2d5870f15c6))) (q (q (w 0x14b24d8c0431362 0x17245d884b909f6 0x23dc4d189370b96 0x10c3f7883915c6) (w 0xa2412e87850862 0x26c412c82570caa 0x26c45ae88589363 0x2d760df8d309363)) (q (w 0xb3c12081f91985 0x175440b8265037a 0x196454f873d0cca 0x20a45ae854310ba) (w 0x10c05888571422 0x23f25e4c9b10492 0x2f2459f4c178c4e 0x26c412480430162))))) (q (q (q (q (w 0x15e40218922967f 0x92459f88590162 0x12e459649239362 0x28c42ff85fd05b6) (w 0x70c2e585c7085a 0x15c466688170aee 0x17363f788390b9a 0x15bc4d8c00700d1)) (q (w 0x107421885770f0a 0x16a411485c90b8e 0x8ec0f185a30672 0x185c33f85cd033e) (w 0x1dac44c8ae31346 0x2cfe02189231006 0xb5c17686b70c01 0x12e42964bc9859e))) (q (q (w 0x17245a48583165a 0x10743a74c298b96 0x14343088c290636 0x2b8c4d187ef1072) (w 0x1dac44c89650dee 0x175413488f7126e 0x1994414885d0cb2 0x2c40218a9f0e7a)) (q (w 0x30a427d8bb08ccb 0x211421285cb0b92 0x1fbc41c82690cca 0x1dac44c8ae31346) (w 0x21742ea88f7126e 0x19640218a9f0e7a 0xa3461446658162 0x107442984f30c22)))) (q (q (q (w 0x1fbc41c889b13fa 0x24dc4b28ae31346 0x205c5e4856d11ee 0x21742ea82650cca) (w 0x19640588a9f0e7a 0x10c3b588990a86 0x1e1457487d88e9f 0x1d3c422804b00a2)) (q (w 0x2cfc2a18665102e 0x297a44dc9231006 0x2e64073815d028a 0xf5c42984f30e32) (w 0x2a7c37b85a10772 0x245c3144a5f8086 0x302c28688fd1052 0x297c2d485c50b06))) (q (q (w 0x268c3f788551072 0x24dc54f896515c6 0x26ba286c04311ee 0x9342868a5f883a) (w 0x143649188030496 0x5e45f583b700d9 0xdc43ec856f11b2 0x2cfe42b887f00a2)) (q (w 0x16842d48b110b89 0x21142128b3f0772 0x2b8c37089a30a1a 0x226c12787850086) (w 0x2cb2286c9231006 0x17f414584b9097e 0x113a588c5bf0bfe 0x13cc27d828d1436)))))) (q (q (q (q (q (w 0x2045888ad10c1e 0x217432c8bb50baa 0x934125850d0a86 0x1cf44b288991136) (w 0x215441c8a9f0ed6 0x200c02180b10fde 0xf5c4d4450d9246 0x2fb425c88ce9137)) (q (w 0x172c2e3842d1462 0x2fb24d4c5790c0e 0x2ab250dc4b9097e 0x2fb441482650e96) (w 0x19642f58bd30bbe 0x8bc50d88cf0bca 0x1fbc42a88391352 0x68c2bc86070086))) (q (q (w 0x248c40181a7102e 0x109411a85ca8e97 0x232c37a85630e96 0x185c57186311346) (w 0x248c40180430162 0x3464363474b8af2 0x1d2e3a58858967f 0x15e42e584251351)) (q (w 0x10b43848aac9353 0x286c46785eb17da 0x20a414983008e13 0x2c4425c827f165a) (w 0x28c446785ff1792 0x8bc3848a9706ea 0x69c0d188171352 0x181c37a8563033e)))) (q (q (q (w 0x268c4658899126e 0x2b8c3b588f70c62 0x1fbc42a88390c2e 0x248c40180430162) (w 0x21643a585470af2 0x1efa1bac50d045f 0xc6c1968a370a06 0x140c3b188528a1b)) (q (w 0x2394605870989e6 0x78c28683171a2a 0x2a3c2cb88290772 0x1c944b289371a12) (w 0x16ac5718a9f11ee 0x248c40180430162 0x10944d788448e97 0x78c33c4763883a))) (q (q (w 0xdd4124823f0b9a 0x185c33f874b10b6 0x1dac44c8ae31346 0x173602189231006) (w 0xb4402880bb0fb1 0x21142ea881704ca 0x150c3a7885d0cca 0x16142c18a310b9a)) (q (w 0x20e43b185cb0b92 0xd3c12480b10fde 0x268c3a5885b06ea 0x200c54f873d15c6) (w 0x8be11780431246 0x10b435d8d1d168d 0x1d6439685c50c0e 0x170c2c18d3286eb))))) (q (q (q (q (w 0x63a1bac75906ea 0x24dc3ac8375122e 0x16ac68487271356 0x6fc4f243758496) (w 0x199613f8cf48b9b 0x284439c825719a5 0xcc4cf86650a8e 0x19960fe8d210d4e)) (q (w 0x9fc67980bb11e1 0x1ce60b488fe8cf3 0x1efc3a5c1050c35 0x19e432c87390e9f) (w 0x341c65487a30d6e 0x20a433288031926 0x307a33cc22f0026 0x5dc3c287bf0d6e))) (q (q (w 0xcc0ae817902e6 0x1ce60098829027a 0xd2c1958bbd0481 0x9fc4cf88f5079e) (w 0x184c38483148ec7 0x165c4d587590a1a 0x2c413f876303c6 0x1ce42d580131052)) (q (w 0x1436117867910b6 0x6c444c819f1791 0x1b4442c875f04ca 0x152432c84450c1e) (w 0x16ac058850d10ba 0x8bc33c885b0e72 0x1d3c0b488a28363 0x341c65487a30d6e)))) (q (q (q (w 0x16ac39c81b11006 0x4c414867910b6 0x179c66f41b1845e 0x2abc192832318da) (w 0x1adc0f185ab1212 0x216c3c287bf0f46 0x5cc0bb8a250d4e 0xcc332815d02f2)) (q (w 0x215440b8c93027a 0x4c41486150fde 0xb3a286c1b1045e 0x7dc66186798376) (w 0x4c41488570626 0x14340d8831b045e 0x1d040f18aee8da3 0x196461585d50486))) (q (q (w 0x99413f827910ba 0x199442d85ab0da2 0x4c41480b110ae 0x1432368c50d045e) (w 0x1b444018d070d52 0x5e41aa46a9845e 0x18043c282d70692 0x26e449b87471212)) (q (w 0x217432c85d50e86 0x1adc354826504fe 0x200c6838ca90f46 0x6c418d850d0da2) (w 0x8bc00986151052 0x1862058c8570162 0x2bbc67541b181ee 0x344f9450d8b56))))))) (q (q (q (q (q (q (w 0x1172354c2470cb3 0x136a23dc5e308f6 0x8da2c9c6130b26 0x63a11bc9650dee) (w 0x10c45c246d19a3a 0x10c42818b988e13 0xe7431947398086 0xfac011847500e2)) (q (w 0x53429885330c22 0x24dc3ac811f023a 0x1aac351864b0c5e 0xc8407485030606) (w 0x2aa2011c5170026 0x5bc559407189ea 0x10c35b88c8823b 0xfae0098a00823f))) (q (q (w 0xb0223ac0511089 0xb1a325c2df0342 0x167430746a38296 0x3cc0d8459d994a) (w 0xc7c0d086210363 0xc2418086870d46 0x4c30b86310d32 0x1aae05286188d0f)) (q (w 0x7940f581a10d21 0x1d0e25f852c8e83 0x28a23a7c93f0e31 0x28c23afc01303da) (w 0xc0324763849a 0x188433b853c8f47 0x200e132875e8fdf 0x63c29e85e90ba9)))) (q (q (q (w 0x13431248178e22 0x215e5c987d8908b 0x8da42cc845031d 0x3ec4a984f301f6) (w 0x88c2d242378026 0x1c842cd4223842e 0x22c22d2c53b153e 0x34c03348f18026)) (q (w 0x23fe2f387ca81a7 0x40a13bc68d04ed 0x1262081c61f0c92 0x1da346c35706b6) (w 0x9240cf8235048a 0x62403e8276846b 0x248e279861084ef 0x1e0a4a9c0510f61))) (q (q (w 0x14724cfc431084a 0x9cc1a2451d888e 0x14442849a98a06 0x13cc21388469403) (w 0x1e5250dc5310a6a 0x1d43e84a2580a2 0x2e4c05187949453 0x1443d04aa9891a)) (q (w 0x2c4602887e4955f 0x123e37e848f09b1 0x113423283e11979 0x1bdc1ce84d909b6) (w 0x13d454f8b9914f2 0x123c552444d81d6 0x21ca247ca7911ee 0x2cdc4054b479336))))) (q (q (q (q (w 0x2e164028801101e 0x2f2638b8a63152d 0x1d5e21287570e2d 0x1b1a5e9c4f30f0d) (w 0x210227ec50109fa 0x14061ad883b14fa 0x2f4a247c0fb091d 0x1443e94beb808e)) (q (w 0x9942bd4c1f904e 0x31560db89dc9853 0x324e2a9854f0bf9 0x214e42980ab1031) (w 0x2e6437b83e109b5 0x38a65ec4f1153e 0x3ec4084cc38952 0x2b632080ac99e7))) (q (q (w 0x15ea320c56d0a89 0x1924080457b84de 0x67c61841018c3e 0x1d0e21187428c93) (w 0x33d623f848701b9 0xc5267ec3790acd 0x12c452a4d1184fa 0xcbc6254a5590a2)) (q (w 0x16ac427432f8662 0x345e27988649a2b 0x13a268dc5430915 0x10fc31944e989da) (w 0x348e10b819c9a3f 0x1f6a693c1610f71 0x20c2697c84700a2 0x5943ba4d319936)))) (q (q (q (w 0x5943bf4d3382c2 0x64c0cb82629a6b 0x34cc3a287769a6f 0xcc5c78b7c8e8b) (w 0x672699c6f902ee 0x58454c4d398ab2 0xfc401084369a77 0x32921f8c06b00ca)) (q (w 0x2fac3754d3d8a76 0x22f440c4d3f8dfa 0x350e02387729a83 0x58c3b9825f1499) (w 0x5843c94d4582ca 0x5a43d84d4782c6 0x1e826a4cd470f2a 0x35360288d4b8986))) (q (q (w 0x1dca6a7c8610339 0x14cc6a584270986 0x1e2c0ce4d518a62 0x1e4c0b687749aa7) (w 0x130c3ce4bff97fe 0x355e28187bc9aab 0x13cc6a84d5980a2 0x3576023878a9ab7)) (q (w 0x352a6afc051108d 0x35862988533084a 0x358e0b2816d0f29 0x358c3bb81630ee5) (w 0xb261648ccc9acb 0x1ef26b3c4f31681 0x1e926b4c7a102d2 0x2f4c0b68d6b89e6)))))) (q (q (q (q (q (w 0x35be53b8c249adb 0x1f043f8827310cd 0x31b44264d719076 0x184a6b9c7a10f06) (w 0x121c04a4d759a2a 0x1bc26bbc1370276 0x305a538c4f314e2 0x2a94216804d01e6)) (q (w 0x35e641b87ed1092 0x35ee3808d071161 0x5fc6bec25f06a9 0x36061998c249aff) (w 0x1dac55289571539 0x2ca43b54a9d8142 0x172c5d885c89653 0x361612f8bca9b07))) (q (q (w 0x226456885bd0bf9 0x10745944d878ed6 0xccc6a74b299176 0x29c44234d89866a) (w 0x93c44a4a71904e 0x29e42768a9c912b 0x343a54ec4b302c6 0xcac5dc4d8b8a86)) (q (w 0x2a766838a9c9b1b 0x12cc0b188bd1abd 0x58c6838a9d1652 0x8c254ec0a10966) (w 0x2b4a118c1b70a86 0x2ca627384eb0bb6 0x304522ca4505a5 0x341c1178d5f88b6)))) (q (q (q (w 0x116c5b14d8f953a 0x36462e88ade96c7 0x15141e0871515bd 0x1c542c44b6396c6) (w 0x4fc01c89c89b27 0xe1c26785070906 0x299426084a7021a 0x17742f08cd30596)) (q (w 0xd1c22d899b1b26 0x363c174822f06a2 0x120e54e80c31a0e 0x11d26c7c4251175) (w 0x120c1758d5f153a 0x116c3478b628907 0x120e54e84830162 0x2d8e60f86f11a5d))) (q (q (w 0x32246b0870d0cae 0x24fc5e88d2e9abf 0x32246af8d610e02 0x2f4c6358a1a97a3) (w 0x252250dcd511ab6 0x30ec27980fb0986 0x29c2697c1631a9e 0x29c604c80511a96)) (q (w 0x27246a7c3351afd 0x27226adcd5f1aa3 0x133c1b4843700da 0x2f446a88d2e886f) (w 0x356a6a8c1630186 0x266c522819d0132 0x2c1413d8d510876 0x2a7424184750186))))) (q (q (q (q (w 0x44c6824d5182c6 0x115c5e880951392 0x120c23a80c30876 0xd441748163153a) (w 0x10da5e8cd51068e 0x129c2518007070e 0x2f446c985e10596 0x30c6a88351069e)) (q (w 0xb4a165ca9d08ea 0xbac53881b5836a 0x120c0b180c30596 0x10de25684188597) (w 0x11d654e80c10161 0x1062538c51f0949 0xe3450a8a1f113a 0x30c058847505a6))) (q (q (w 0x266a50ac2cb153a 0x266e0ce8d2f0876 0xba44cd819917f5 0x285454e822f0182) (w 0xb2e68384830596 0x11c3c380fb0efd 0x3041174483829a 0xbac23a81b49337)) (q (w 0x26043b441b58596 0xba456742cb8326 0x9fc6c68bcf0ed3 0x3040e089ce9303) (w 0x8bc1e78545142b 0x2b3e13f89810d36 0x2a74683822d036a 0x140c0748a4a836b)))) (q (q (q (w 0x2f460618d4c9497 0x14c2697c4c31add 0x10946ab4beb97d6 0x354629885351a9b) (w 0x29c26adca7710a1 0x1f1a538c38b186a 0x209a6afc8ff1156 0x14c429a84251af2)) (q (w 0x33326b7cd071af6 0xf5c1014d798012 0x1fb441b8c168407 0x14d4212842d1092) (w 0x26c02688b90a62 0x305e68381631ade 0x22ea538c55d14e1 0xef45cf4a919522))) (q (q (w 0x58c5488c16877b 0x2a4654e8d07045e 0x12a4252800d173d 0x341c11784751522) (w 0x315223ac1b5153a 0x16ac69e4a918326 0x2e7e3c787910efe 0x7fc19c4c17808e)) (q (w 0xb5c0288d5a98ab 0x356e2ab856e9a7b 0x257a583cd8f160d 0x341c11780c11a7a) (w 0x11826b7ca9d036a 0x152423b889d14da 0xe2c5388a9b094a 0x341c6b7899b045e)))))))) (q (q (q (q (q (q (w 0x22760da8a9d0186 0x29e44cf8d4f1ab1 0x2c1413c8b071176 0x11d46838d3d02c6) (w 0x22ac435499b836a 0x2c1e13c8cd51982 0x34f64608c911155 0x335466088cf10d5)) (q (w 0x3045fd4d5984f2 0x2c146ac8d6f8332 0xba46b78d2e9af7 0x266c1178d7b05ae) (w 0x6d454e8d07113a 0x5fc1aa489d88ea 0x22e46a8499b865a 0x341c4e482611336))) (q (q (w 0x64406081829173 0x22e2697c2eb032a 0x58c23a889d05d6 0x9844cd8cb29173) (w 0x11c20c8d3d093e 0x2a9420e874701ce 0x26445d8a791162 0x34bc45c8a8305d6)) (q (w 0x6440ca82eb045e 0x2a740b18d07113a 0x12920dac475036a 0xe3425244758716) (w 0x30c35b8bd10182 0x270a0dac1b50952 0xeac267489d9162 0x227245cc4a3094e)))) (q (q (q (w 0x9242e549c38af2 0x2f461c588e0953b 0x4e2639cc731055 0x341c6c74cb382fe) (w 0x339a697c1b50fae 0x23945a0850d0b06 0x3843f181ed084a 0x1f743ea8d070aba)) (q (w 0x18143674ce78b9e 0x15e44678b411162 0x339c3f046cf884a 0x6d468387d30d9e) (w 0xb261648c4c99cf 0x32ac5d88a3506a9 0x1cb43a38a910bfa 0x22c416b82e309f6))) (q (q (w 0x1f942f38a771682 0x109436787e119ce 0x341c697815d1a92 0x1f5c3e687d50186) (w 0x34aa51ac4c3036a 0x246451b860d063e 0x26ac4d189651a12 0x14c438087070e06)) (q (w 0x24ac2864c4d8b56 0x313427f84fb1176 0x173c07087e303da 0x1f743e687d51a0e) (w 0xc7c0c7492b8aba 0x1d6468e8b2d0c1e 0xb94171842d09f6 0x29dc45d8a791162))))) (q (q (q (q (w 0x1f743e687d50bce 0x92c0c74c4d8986 0xb945e18d1d19cf 0x17b4302842d0e5a) (w 0x22ec53c88b1113a 0x24ac3f08579119e 0x1f546838c4d0fca 0x24ae26187dd0f9a)) (q (w 0x19ac314824b0359 0x14fc48c89170e26 0x143433f872d0eb2 0x16ac0f686171162) (w 0xabc2e780e10fc6 0x15743ee87cd1a0e 0x24dc6c3852c81c3 0x2cb42e44c4d91ee))) (q (q (w 0x92462684fb0a52 0x17f4655858306aa 0xb8c39687471522 0x29dc45882d705ca) (w 0x341c07087e50bce 0x352426187cd0faa 0x6d43e9892b02ba 0x9ec62540e18186)) (q (w 0x329c5f84a91960a 0x1bd41b889fd0832 0x50c2dd81210a72 0x1f8c40182ca97e3) (w 0x9841aa831b17e2 0xb5c3f28d4f1522 0x22742f389371482 0x15e446788f70ed6)))) (q (q (q (w 0x358c3bb80e10fc2 0x130c495815d1a92 0x30c683822d146a 0x6b2070c1b50fa6) (w 0x183c334824b0412 0x13ec68e8b2d031e 0xb8c33f8759085a 0x22c445d8a7905ca)) (q (w 0x2d4c2f38a770c2e 0x1f540618d07055e 0x2f3c3f287dd0f9a 0x6b62ae81b501c2) (w 0x1ddc1aa8349178d 0x5746a48d63065a 0x6d43ef80c3035a 0x179c46740c381c2))) (q (q (w 0x1f9406187e10986 0x6d40708d07179e 0x14e459287e28187 0x1f944628d8b11ea) (w 0xcac16b8d0714ee 0x38417582e91896 0x6b60da80c30986 0xb965dc85451189)) (q (w 0x130c0d68a770fca 0xba41758c4b0656 0x6d468380c305ae 0xccc6a440c381c2) (w 0x150c39b40e1949a 0x293413d8b04835b 0x1dcc3c98d4f036b 0x6b43d680471496)))))) (q (q (q (w 0x1d7a334c0c30f3a 0x9840bf83550636 0x8c43d680470ee6 0xb3c13280230f26) (w 0x1e5c3d38669036e 0x19a6061879d0f3e 0x92416781ed0c91 0x6b41aa827b0f5a)) (q (w 0x1e7468380e1149a 0x35246a7815d0186 0x8c43af87ac81c3 0xb3c1aa82650636) (w 0x1dcc07081b704c2 0x1e74334815d02ca 0x35740ce40e18186 0x341c49388ba835b))) (w 0x1c84132859c836f 0x22c454f875f0eb2 0x118c3550636 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979736741134346),(9,516155),(17,247607957310040695734148522013),(24,12215115830),(25,102816552321087),(32,13355924648408021327914),(33,95),(45,3167086949730206889318536343312767618132377617),(56,12765570287405265018909),(58,927841582420713503),(59,95663820357678),(65,32644945142697761582694417),(73,12618090910408166268950),(86,14462634693044667080722),(88,1753174),(97,824245599536013337),(98,12618090910408166268998),(105,65591900280288359054712972),(112,40379986069154575129404789763585990687),(128,163425615864568328805763137546),(129,222849156487367541195838472202),(135,10603716638),(142,120407194837145),(143,963853890926133304),(144,8707921672960638042284),(158,12215107647),(161,129206509478033),(163,14564376781),(169,87971601760283),(175,708130114515642441191771029529),(179,3394592766715301666838),(186,87421443293329),(193,69823878640316744065187990),(199,14905419600110310195234),(212,129207314800841),(213,1324114368627277863),(214,6641602578039987101727),(215,103916399476766),(216,14351864159359312584731),(218,73449032767661148562718744),(219,3570100278813185377417542901293088),(232,127243279689435022388150280),(236,12416573609),(248,19949416053143706691321866),(249,10994736874783114616842),(250,6126025544605040431963892701560870),(257,8670987648569691291822),(265,125358755668127),(266,128452353101016640017219596),(270,34760565381074805980643366),(271,517965640368635964),(273,129206173704365),(279,14362001470),(280,40379032771137146393028244444331597871),(282,51681207656487),(283,1032536902406387905875705028639),(287,129207784317098),(301,96218677321873),(313,7159975346524615384744953748144157),(314,100066296061983),(315,34456821090472030252523530),(327,819750794995089439),(331,981884784928833599),(332,15089733922307694649371),(337,229255355842634),(340,16443408573),(347,409871550716837919),(351,874016801191291753827765051447),(356,8966158075593995247784),(357,1094503364593860777),(358,601692659760069931654302892058),(362,6899906538517589876886),(370,73450729890642175456633005),(375,12282306713),(380,101167352111263),(387,1058472919649796271),(388,3468267141473241481242),(390,120406858768467),(396,102816485294234),(407,6973711525362110013470),(412,129207784276138),(413,133056342933609),(414,128658296356969),(418,1585317650597388305),(420,8412557571359201697937),(431,1468229558850920519),(432,14794739153262386675778),(442,17780452927248274859062248871077150754),(443,4280113051144815247392),(445,1468220762757857351),(446,133055538471123),(447,127006881923177),(449,114363102478537),(461,14942272563556993196059),(467,819754100107386934),(468,1094495120404390089),(470,128107534688406),(473,1094503917571219657),(478,8929160994209853268118),(480,1099011914909573335),(483,202317052379184),(485,12175256455500821782538),(486,262473514573395310948597170186),(487,133605830852786),(489,103916332564659),(501,3468397757407911215133),(502,1630361895557636173),(503,986391685037899933),(504,62267169880968834191597708),(506,129207784546474),(507,11879571606),(509,11745468586),(519,100949253964441708053258310),(520,101167352037535),(521,1585317650597412889),(528,202317119479885),(532,28413151371721600143843357),(535,259998541189180248672323338274),(539,128106997792936),(540,711647909250457630),(542,19109680913129066766461478553897926685),(546,127008761110703),(550,156546506040350832421534207662337841946653),(551,12470404365078758055954),(552,12470512451469814947858),(553,12470512453668838203410),(565,3357703783264471457818),(568,282280555275775397087943393307),(570,1040450275608486038),(573,1094498968896454834),(576,16443654361),(577,47524322875161557932398246693529968662),(578,16443482301),(580,1040418382992457758),(581,8707921672962785788108),(583,232760536037201896823593369631),(592,12766061181414587195418),(598,15638077608),(602,7626473246008580983934069625913378),(605,990912328102273181),(608,8966144560948835467414),(614,3468402267056396288026),(623,486440440023949329),(628,986403780672307293),(638,15052993575241854238749),(640,8634058061797673951294),(643,1026942225773822109),(645,14832844956),(646,481939042507120682),(652,1022601344229814078840305811543),(654,12765664862997775114269),(655,1040456873416532166),(656,12617969311018801094687),(657,4280058990904708694041),(663,2332709864955979300660652827475993),(667,26599578125317124093378585),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(693,15637995687),(701,4243174508307478405146),(702,4243161012352271704089),(704,1612345298024587305),(708,16443408569),(709,15638003880),(711,117654657196118),(712,133055739773139),(713,7708172336237054321208571025776666),(722,34760565381074806249078826),(731,127006881423459),(733,15906472108),(736,3367551376800435427685103380448792050972033058),(742,128658364121263),(744,133605831155925),(745,63228093120572),(759,601709891897330404602477609114),(760,16443654356),(761,16443654324),(762,16443408564),(771,24696913997),(779,28991799358),(780,1751936541212688394),(781,10671595674),(782,1769950939722170378),(783,1787965338231652362),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,1823994135250616330),(787,1842008533760098314),(788,15089887040847405711394),(789,1914089222441615402),(790,11745411233),(791,3514655),(792,3547451),(793,247613398103517356855681761290),(795,3350797),(799,1094503917571219669),(800,128658095792295),(802,3514649),(803,3547417),(805,11437260579116744564777),(806,3547421),(807,3383583),(810,963869287847886934),(811,3547423),(812,128657491878055),(813,14647165183078376472610),(814,14794739135668052885538),(815,15089720410960399024158),(816,14499591248083033849922),(817,16309330098),(818,129205167054911),(821,3350823),(822,128452353245149422426865676),(823,3186987),(826,3350827),(827,3187043),(828,101167352135855),(829,3122240455364105195389349438561857214248787978),(830,122417759283954160312582210),(831,3547439),(835,16617256657240110539194005292897812511),(836,916142128071780891859564265587),(837,14757656497436332810258),(838,1540282755446235158),(839,129207314866383),(840,2028404386284037923462673126932490),(841,13960339593),(842,229255892582450),(844,3547447),(845,1053945129424298158),(848,3350841),(849,93694038664124370870591515),(850,3468267142023601274906),(851,11745444001),(852,1053962173465092266),(853,117570471175457090184601610),(854,1062978719844098255),(855,247606446115881701997610811420),(858,3039575),(859,14362542169),(860,10551929453568162258970),(861,14942313105852063088706),(862,63169620981062118423085078),(863,11585037195888474431514),(864,396364600662482975),(865,1657388991282651216),(866,23576488659887274332389386),(867,15052993570294320398402),(868,963883580156223566),(871,463922444571893822),(872,247616118039010507887974088738),(875,11584965139944509423645),(876,517290344560659511102323449399971143950370),(877,1612380482799722594),(879,102816283861146),(880,3481935),(881,3514703),(882,3187027),(884,1526756559844163594),(885,12765561280205473407007),(887,284754622187009192525402734614),(888,10551947470165694996502),(889,3514711),(890,196819494387782),(891,3416411),(892,100067236364351),(894,3514715),(895,8486285983814104055854),(900,1585318751988088849),(901,1053945129088696474),(903,481936842544365616),(906,134704604553426),(907,193520221151264),(908,190221619118106),(909,1040450275608510671),(911,1697916440328028202),(912,3416427),(914,3481963),(917,783714855579664412),(921,13892198475),(922,10738720795),(923,127008761110696),(924,34087008182289),(925,1053925882802675799),(926,3416435),(927,3449203),(928,2028404386284037923464322595741730),(929,1585318752055582793),(930,86871888756769),(933,12550660253),(934,133605831188693),(935,227055258648602),(937,1089954680358510679),(938,24361287742),(939,468424944083402784),(941,28413151358217949630693398),(942,3837346154078292672529),(943,3948026603128125538351),(945,35365101938231432385519650),(946,13355974815),(947,32039412254177977467813898),(948,1094476426558980268),(949,28186492990),(950,203417369460786),(951,16617053857906804222971016431100248089),(952,16617114724944771795730637837180223498),(977,792721505482055820),(1015,262474119626695491017844785186),(1035,67133518563449852033142546417290903586),(1058,14942159963120948469778),(1065,8043744286519219970071),(1067,7896026205551489368087),(1068,2028404384168122559704495900844050),(1085,1094495120471548102),(1086,1504246261309063238),(1087,183623744045126),(1088,196819561537603),(1089,196819561537571),(1090,125359158403281),(1091,12618090910408098652182),(1092,968375087236792473),(1093,1035907085977903135),(1094,3383655),(1095,208914994782268),(1096,126454038577241),(1097,126454038601817),(1098,3948026618520482873361),(1099,103366643826715),(1100,3449209),(1101,129207784661199),(1102,468426044199125048),(1103,1094503917638443206),(1104,1026940026482163865),(1105,3984893071327114821661),(1106,4279928382665613615129),(1107,3800452661533363929113),(1108,4280068011849469591584),(1109,206715971493976),(1110,8486484160886587252763),(1111,2892063),(1112,27716730942),(1113,247615514018881117783834509330),(1114,282280555275775397087943393298),(1115,3246987288378746650656),(1116,968390482211307670),(1117,423386748853665824),(1118,50033685151776),(1119,247615514129579597174357114890),(1120,126453501706321),(1121,86871082934302),(1123,522474737688363064),(1124,522469239727571000),(1125,3481959),(1126,972895729361543321),(1127,522474187932762174),(1128,3088695),(1129,1058466873409683663),(1130,3984920106667969085457),(1131,968389932254576791),(1132,1040456873416392902),(1133,1089990971020861590),(1134,1094495670428688586),(1135,1026940026280878283),(1136,1026940026280861894),(1137,486445939662864454),(1138,481942341042176062),(1139,463922444034883632),(1140,1026937277300465809),(1141,4243161012903638253624),(1142,129205167055014),(1143,91277699689437103546294314),(1144,27716730939),(1145,13893156945),(1146,1094478076094898346),(1147,28723363902),(1148,28413114347620815381717014),(1149,63777513390136),(1150,1837523629790265410),(1151,133051376902172),(1152,8670739917045080899614),(1153,113812943978641),(1154,101167351095319),(1155,10738720921),(1156,1585318751786704913),(1157,127008761258150),(1158,703177750965524787600633831443),(1159,8412701700842472407194),(1160,127558852591791),(1161,118209782210714),(1162,1094498968695120022),(1163,208914457518133),(1164,202317387653161),(1165,118211527385238),(1166,3394597274163891191830),(1167,3984965145965730922576),(1168,481941790346756134),(1169,208914994651196),(1170,102266998014131),(1172,7490080713748104462364),(1174,125356742115481),(1175,1715923141249400864),(1176,118208238706841),(1177,972895729361543318),(1178,4280059000250490421273),(1179,3514721),(1180,3449143),(1181,232760535631260920716745457686),(1182,1053969871388991654),(1183,3383643),(1184,2892123),(1185,2842939),(1186,3416379),(1187,2580767),(1188,3394610785512663023642),(1189,1040449725382910154),(1190,3481903),(1191,127008760971415),(1192,7600770183740147687454),(1193,711654508333490204),(1194,10588710352276196474902),(1195,3449175),(1196,3383639),(1197,13356541721272637874250),(1198,2547999),(1199,127005942538390),(1200,117659958714422),(1201,2892119),(1202,3416445),(1203,14315123807345938333762),(1204,13651113095330943262770),(1205,1062978718233223343),(1206,118209782218911),(1207,3948017611322100547601),(1208,1094504467595583658),(1209,127005875372207),(1210,1585317652208418848),(1211,3383631),(1212,14429716639),(1213,2842967),(1214,127008023118031),(1215,8412683688093633077452),(1216,133606434889911),(1217,1044962120432017583),(1218,196819494387750),(1219,8486484121853924925523),(1220,8929260079443331440723),(1221,196819494158374),(1222,13651113095330339184727),(1223,1026941125456904346),(1224,8633787858466026315806),(1225,93695994050526330485137430),(1226,16443449524),(1227,116560246309013),(1228,1094498968359354550),(1229,842274297200484497),(1230,34760417753075723381891134),(1231,13825605713),(1232,8412557571909225947281),(1233,3481969),(1234,117659421843502),(1235,129206173802669),(1236,284756435428052058141351976977),(1237,3383659),(1238,517972787932627018),(1239,15503851727),(1240,936858135712374924),(1241,101717040799896),(1242,1657420881280696400),(1243,128653464543262),(1244,3383667),(1245,14430109903),(1246,968361341596418201),(1247,8486484158686758821927),(1248,35063092006408789804073008),(1249,463922444571754552),(1250,68915708536079875419930769),(1251,102816753819802),(1252,113260302041135),(1253,102816149790893),(1254,120409073909919),(1255,1094477526070509718),(1256,3652689537967054798858),(1257,206715971100697),(1258,118207567044679),(1259,819743103312715800),(1260,247615514129579598823826194466),(1261,1026942225236975816),(1262,8929061902373466046630),(1263,8670987648019868377263),(1264,13960339607),(1265,203417369329714),(1266,128655344132262),(1267,121510196510876),(1268,118211393167510),(1269,1657381842778980369),(1270,990912328639144095),(1271,12282224794),(1272,711652307833905182),(1273,128657491878086),(1274,13208332681418425950255),(1275,3121467),(1276,208914994790429),(1277,2941239),(1278,129207314800838),(1279,486445940266885152),(1280,1089984367172116511),(1281,194070782345272),(1282,463921342845231121),(1283,206715098955832),(1284,1040456872678252694),(1285,1711431637256339501),(1286,11745411115),(1287,11744403495),(1288,129205167063215),(1289,202317119225873),(1290,1094501717473976503),(1291,1040432681274695830),(1292,13651108582383788974135),(1293,106393515834328600525127712),(1294,121510465020114),(1295,118761685827751),(1296,102816082665626),(1297,11745444009),(1298,711652309310234648),(1299,761196307687768200),(1300,927841589400092719),(1301,767575416430541658444316205106),(1302,193519885656144),(1303,93694961032856553415655455),(1304,4317029045194266574882),(1305,1058466323049865370),(1307,208914390679612),(1308,134704402981042),(1309,11208482970),(1310,1094495120404332698),(1311,202317320814640),(1312,3449191),(1313,127008023109834),(1314,968389380955103382),(1315,14430126247),(1316,1026942225639637192),(1317,481917598876033053),(1318,810742502202212376),(1319,118211594543254),(1320,62871706577752443885592712),(1321,8412710711890890293448),(1322,13873041527796084170830),(1323,1693417237404647449),(1324,102815948423322),(1325,111611974123661),(1326,102816283893914),(1327,15503843409),(1328,1585318751786762257),(1329,3023201),(1330,1094495120471548054),(1331,1026938926232289433),(1332,127558852591655),(1333,1094498968963555482),(1334,1058466322915647686),(1335,819750799357165599),(1336,1040455773166624918),(1337,120410617782426),(1338,86441406115155582617075737),(1339,517965640100200504),(1340,423388948413792288),(1341,7600896314770914394139),(1342,3948017612972844769342),(1343,50033282596926),(1344,12214255646),(1345,8412557571909225906326),(1346,13893189783),(1347,8634067138824709456076),(1348,986391685037965471),(1349,7505387856700126030729720984199195),(1350,8412701705241055862938),(1351,199018786078794),(1352,73449032767661148562767902),(1353,206714091937817),(1354,725166411156275228),(1355,202317388120143),(1356,86441664356061815668711446),(1357,1040449725517127830),(1358,202322018631760),(1359,27918057534),(1360,1026942225639629000),(1361,127008023134358),(1362,3468267126628559306774),(1363,10671562897),(1364,6715326495140123959319),(1365,1099011914909311159),(1366,202317388111945),(1367,927825089276403736),(1368,101166882226237),(1369,120407261962397),(1370,120407194837137),(1371,133604757151925),(1372,1585318751183118368),(1373,1585318752055197721),(1374,87421510402193),(1375,8966176092744169619654),(1376,96768767647783),(1377,1053941280395296874),(1378,4280162597888548290608),(1379,423386747645460509),(1380,227808473537925018619830550550),(1381,27506014208585616442236954),(1382,69293514628531661270652851772896010322),(1383,8965959893570151956542),(1384,522476936711864382),(1385,129207784677578),(1386,6789122479188201341073),(1387,226507180834876),(1388,1094503917571113162),(1389,127558852821191),(1390,15571149026),(1391,133605831114962),(1392,113813011087441),(1393,28454928446),(1394,129207784538314),(1395,1540278906819895321),(1396,12282224785),(1397,10671538321),(1398,113813010128967),(1399,1914089222441812010),(1400,936845490858893452),(1401,1022419931562893483),(1402,10671570977),(1403,14429708442),(1404,3468267139824309649430),(1405,3468379733113528795161),(1406,14497276114),(1407,522476937382953040),(1408,119859250978966),(1409,15975159621249294188566),(1410,12349530290),(1411,7626785243472176737839112221163608),(1412,8154397742012795330696),(1413,10671562902),(1414,8966176092744169717970),(1415,100059182276625),(1416,1089957978893312047),(1417,127008761307302),(1418,10738720791),(1419,1058466873409683661),(1420,11208491167),(1421,1711427238203187229),(1422,1058470171944542317),(1423,15503843530),(1424,102266258841655),(1425,12282232991),(1427,990912328102273183),(1428,8966176086145354850458),(1429,1058466873409667279),(1430,32946327961798488759795746),(1431,202317321011279),(1432,252563344724350999822212415498),(1433,1058470171944542412),(1434,118761684885527),(1435,103367400792108542938767439),(1436,103366642786331),(1437,810743601982406702),(1438,127558852821031),(1439,2028448957264014187374391855513634),(1440,50583441104958),(1441,127008090284185),(1442,208914927673436),(1443,15369650290),(1444,1693555777816100905),(1445,73450951463264434129682638),(1446,783714851821568028),(1447,1666456664482406450),(1448,8486430115490425069607),(1449,86871619870750),(1450,12322848430735546228806),(1451,8296332500252484433236495423520786),(1452,6937420966373282454330931436748870),(1453,3911061066183835140114),(1454,15503999151),(1455,11812593707),(1456,14021182884461054394413),(1457,5801308950768048777592174132060182),(1458,1693413390255104088),(1459,1585318751786762269),(1460,222108463186019),(1461,940924498815185734790084386826),(1462,133605361385687),(1463,127008023134361),(1464,4280068014049029750816),(1465,819750794995089425),(1466,118211594469399),(1467,127008090284182),(1468,133053592027315),(1469,1089973926376063130),(1470,102266259095598),(1471,6369280803736156874078513518837819),(1472,391857152744218649),(1473,129205167038618),(1474,6937183316949163745137512682283054),(1475,50031940075545),(1476,8486484121854260568154),(1477,111838699131638170830815314),(1478,8634067138824441004186),(1479,102266795712559),(1480,1585355589788876830),(1481,963870386016215063),(1482,127008090284191),(1483,118761685827743),(1484,423388947876921376),(1485,3724368744495445259213762556098501381221564482),(1486,1044962122311327951),(1487,896341737088615979290546528272),(1488,1089998115900416159),(1489,1094498968963571890),(1490,13356097706),(1491,1089968428347703312),(1492,127008090284215),(1493,481942340908023887),(1494,8929215044004330766538),(1495,8929070911221921120426),(1496,4021863132213474132002),(1497,2028392006581302911773276692037642),(1498,4280162592940142247998),(1499,127008761233513),(1501,34759975017706602023329818),(1502,8634098642579275219111),(1503,896335087443214807461178212459),(1504,127005942538393),(1505,202317388111920),(1506,8966135553749580988598),(1508,486445940535320608),(1509,6494033124652764766344),(1510,9003105606939157643476),(1511,133603213639863),(1512,8523422702080295076047),(1513,119856431865872),(1514,8929282601847367581903),(1515,129207314809039),(1516,208914927550524),(1517,1058470170803519662),(1518,8633913996085943459883),(1519,118761685925911),(1520,11812593815),(1521,8928908741497120604192),(1522,6862873393145009618976),(1523,8412701696994047139994),(1524,3367548648892281095422663763606074239930875922),(1525,871575679427162390793994633247),(1526,30226318708691662164000839),(1527,129207314800721),(1529,1044962122311000233),(1530,101167352111254),(1531,11745411217),(1532,31133086873890276648615958),(1533,125358755668118),(1534,8634058126127695184017),(1535,85772108693537),(1536,12282355873),(1537,28413151371729298268962848),(1538,1094478076094881962),(1539,15503589551),(1540,8966176092744169758924),(1541,114860939857664153546883152),(1542,544755279439118145865691332752),(1543,129205167054999),(1544,15503581354),(1545,101716369547318),(1546,8523422699330979070151),(1547,896341737088615979290546528287),(1548,1896072624640639014),(1549,11745370263),(1550,1026940026482221263),(1551,927843788423381039),(1552,1040455773166624934),(1553,1612398074918617126),(1554,1089970077414260850),(1555,8523422700980582056135),(1556,806196014372839450),(1557,125356406612143),(1558,111829918476942290041921591),(1559,1878064824006098994),(1560,3468267135425726201894),(1561,11437499272096421175334),(1562,125908511481958),(1563,1044962121573064870),(1564,13060772240176380764199),(1565,837768498281513018),(1566,981886985562701887),(1567,11812593833),(1568,13208386729564038815782),(1569,102266796490815),(1570,56523923687580202316316702),(1571,12416393279),(1572,133055739748507),(1573,810742502202261534),(1574,522469239996219454),(1575,203967125225532),(1576,4280162592940007850034),(1577,65289410570967669760229521),(1578,1058470169729679532),(1579,1094503917571063974),(1580,1094503917638443174),(1581,124806986391724),(1582,121510666354899),(1583,7969898751338826875028),(1584,12282364079),(1585,16242221173),(1586,837755302798901281),(1587,6715425585332479049791),(1588,85772108242972),(1589,119856968712281),(1590,463922442423967761),(1591,1058471271456170138),(1592,6863008549519725232191),(1593,981886983817895994),(1594,224308023312483),(1595,282281160255261575416230772770),(1596,14429708433),(1597,1053962723422486682),(1598,120410953179295),(1599,4243165512103071318041),(1600,104576031423286146071388186),(1601,14429921439),(1602,986391685037899935),(1603,981884786002575423),(1604,14631010397),(1605,981897978128842799),(1606,133054732345422),(1607,133056611393642),(1608,133050571595792),(1609,25233760344),(1610,7600878270131204579382),(1611,8486321992267675230262),(1612,6494028621053070286984),(1613,206715971493944),(1614,27808540869951695685419030),(1615,819750799357239312),(1616,990912328639144093),(1617,15638143144),(1618,13355929156955920621615),(1619,119857371389982),(1620,12282224793),(1621,851272699154243614),(1622,129204428857517),(1623,1058472916629209118),(1624,15637799081),(1625,8117414155484147122321),(1626,711654509138894875),(1627,113261912137782),(1628,6715317436811363737627),(1629,65288783476248604570755208),(1630,3468397755758845100058),(1631,927827294809628700),(1632,1089970077414260853),(1633,6789122479188201242713),(1634,11812593703),(1635,129207985979598),(1636,833266548055834670),(1637,6862891406993494630427),(1638,127008760987814),(1639,247605237042488134778759692312),(1640,111611974221965),(1641,124806650757288),(1642,8412557571359201657000),(1643,819742004069523484),(1644,14698143901),(1645,95668182687790),(1646,7896044219949998620695),(1647,3936236714246719345914342993449292516150231065),(1648,127005270614062),(1649,1585318752055590937),(1650,1035926881885814886),(1651,122105197364106410368237602),(1652,1089957980906864687),(1653,28454928443),(1654,93694961032856553415557151),(1655,103365905481785),(1656,129205167055017),(1657,6863008500583537827867),(1658,8154420235271450837128),(1659,93694038682141518159069203),(1660,129207784300714),(1661,208914994397229),(1662,13208332681419566997542),(1663,777516413555760094553181634604),(1664,15906209933),(1665,14905496164052754554914),(1666,539805937133561809179447034001),(1667,10603716655),(1668,1630361895557357615),(1669,56826413437437686773571754),(1670,927841589534507071),(1671,133605830910135),(1672,1094478076094881946),(1673,3383358),(1674,128656685768782),(1675,128657491050589),(1676,15089887043596923011106),(1677,73450951463264433928257740),(1678,1824012830908153922),(1679,19109680895795185690677187267669409802),(1680,129207784399023),(1681,1026919682966642856),(1682,109415461452999943349174379),(1683,837755296490463263),(1684,222109000056931),(1685,35364843809933331624427554),(1686,127008761307311),(1688,13872987473606244515896),(1689,819750799961473087),(1690,837748699420696607),(1691,99517682008208),(1692,130304208896168),(1693,10551960980964509982742),(1694,113647956303813902884020240),(1695,1062218445477097434633801687071),(1696,8043600119652218748960),(1697,684626311351885848),(1698,6641625096038660710431),(1699,85772107784223),(1700,86871888822305),(1701,113259898937422),(1702,113260167405649),(1703,101166680875153),(1705,810742502202146832),(1706,102264782659642),(1707,113260167405646),(1708,40213812289747434693226353427504365630),(1709,127008962789574),(1711,13873041540993713373212),(1712,12987435652983955357728),(1713,86871619411985),(1714,86871620321313),(1715,50033685291070),(1716,927827295346475041),(1717,119856968736792),(1718,981868291314917409),(1720,7160289818960266787265264594124863),(1721,69520835371025860387258424),(1722,14020579451587936239676),(1723,56826155070416369027842188),(1724,127008760987799),(1726,846777896626552977),(1728,8929075406574271570034),(1729,111224274817874524841050146),(1730,779210707002597512),(1732,981888633891168346),(1733,1094503917570973879),(1735,423386748786556960),(1736,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3822cec33706a9 0x16ac40b40e19782 0xb9c0c6891704d6 0x161468e869f031b) (w 0x1d6439e85fd0b06 0x22c454f8c4d0e8e 0x1e743d785e714ee 0x19263d387970f3e)) (q (w 0x39c06d80991549 0x19a609f813900ba 0x1a7e6698d390241 0x1922401c333066a) (w 0x30c2ae80e11782 0x3132070c2af1a0e 0x11c3ba8c910a06 0x9ac40b48c59a0e))) (q (q (w 0x19444a286be84d7 0x12a45d486b68ca3 0x12c405840e181c2 0x3865e080e08d7f) (w 0x128c06f847d132d 0x289a23ec0b91112 0x9241aa4927803e 0x265e0618d429257)) (q (w 0x15e4218824f0b95 0x2c9605c8a44946b 0x267c38083d717d5 0x98c11188bb1162) (w 0x5f4116880306aa 0x34fc3c34bb985de 0x6725e3c3b907ae 0x200c13d83550446)))) (q (q (q (w 0x1e0c5e382ef160a 0x1e2c3bf88f70d9e 0x341c5dc81650f1a 0x3844cb817d045a) (w 0x176c59286be8447 0xd541318217047e 0x5f41168b051006 0x88e4cb822305de)) (q (w 0x11c53c85030ee9 0x88c68387451773 0x12c4466822e8447 0x341c1118bc78952) (w 0x85c11f4223932e 0x200e401835504c6 0x200e401819118a9 0x151c4cb88c502fa))) (q (q (w 0x88e11680e10446 0x1afe25488cd0d7d 0x2ab2111c9970446 0x1a7432e83610b6a) (w 0x22742f585ed05ce 0x15e430387471156 0x1ada1b0c8b10e5a 0xd843d284a916da)) (q (w 0x9841aa831b046e 0x353c0bf81b50386 0x1e7c3cb87a7055e 0x1eac30b8631153e) (w 0x8c4828d3a8d3b 0x1e5c3d38d470f26 0x16a409040238f3e 0x233c2ff84b90db2))))) (q (q (q (q (w 0x151c3d785790bce 0x18bc0118d4f0d3a 0x23dc39687470eb2 0x1e7c3ce87ab1162) (w 0x341c11687a70f2e 0x1a7611180e10186 0x1a7e582827b0d3d 0x23161168d4f05de)) (q (w 0x1ee436782371251 0x18c40db81610f8e 0x8944d38617153e 0x1a7c12f83550636) (w 0x60468388c50b1a 0x1a7411680e10446 0x644130859c836f 0xf5c1f8459d8326))) (q (q (w 0x6da112c225134e 0x176c59280b10962 0xd5410c82270b46 0x1674582869f04be) (w 0x1a740c0822d118a 0xa1458241b78446 0xd540ff823e87e3 0x2c141f88197053a)) (q (w 0x1a740c081b70a8e 0x6de11180e1045a 0x88e2d582610461 0x265c6a7817f036a) (w 0x6dc3d6879d1a0e 0x3a432841b58186 0x1432011c7930046 0x8c0da87af0a76)))) (q (q (q (w 0x1e743d687ab03da 0x8e07081b70186 0x1e3c0dac5ab1785 0x1cb4328c0470463) (w 0xd54124888b1162 0x2c1413d81ad066a 0x1d7c3c741ad82fa 0x194234ec0470efe)) (q (w 0x1a7e458872d0492 0x1a7c1aa831b0d39 0x6b444582cb04ca 0x24ac5e141ad82fa) (w 0x22c43af872d0636 0x2b0c61d886b0b56 0x2c14132827b033a 0x6b46a782ef0d3b))) (q (q (w 0x6dc0708d0702fa 0x2f1c5dc41ad8046 0x6b43a280231a0e 0x21d452587c68d3f) (w 0x181448c48cd9062 0x324c441888106c2 0x2f1c2bc88ab14f2 0x1d1c39680c3055e)) (q (w 0x23343b58a411162 0x6dc68381ad0046 0x1d7c3dc490581c2 0xc6c48281610f92) (w 0x99434e825f06aa 0x1a7c0c0859d160a 0x6dc0708d07035a 0x14a433441ad8046)))))) (q (q (q (q (q (w 0x21d45a28a3f09da 0x22c43ac872d10ee 0x16ac64746698492 0x19a435f8bc31156) (w 0x2341aa824904c6 0x8b41f881970666 0x22c43a3872d02fa 0x1a7660b888a8cd3)) (q (w 0x21dc43a85e7111d 0x15e444183608d3f 0x1d1c649876b1482 0x264058868d1162) (w 0x1bcc15782d11112 0x1afc34f828511ee 0x27740e983550636 0x1d6433481930386))) (q (q (w 0x30c683817d1162 0x6b401180e1036e 0x2a7c390869c850b 0x6b407081b71a0e) (w 0x29e42818d5e86c3 0x19a64588747178e 0x19a40b0852b1abd 0x1cb43a385790b96)) (q (w 0xd5446682491162 0x60458283f1053a 0x8c0d6828506c2 0x8e07081b71a0e) (w 0x1e52070c6511115 0x6b601180c31782 0x231454882230fc5 0x1cb451a87771a9e)))) (q (q (q (w 0x1e54683817d1162 0x6b43f087d30186 0x8943ed41b78046 0x97c13283550dae) (w 0x1f8c2ce8a91160a 0x2e4451a8a370eee 0x1c0439687590c62 0x140c19088b10c2e)) (q (w 0x1e5468381b70f62 0x6b43f087d30186 0x1afc46741b78046 0x1f9406187950bce) (w 0x6b43f08d07036e 0xdd42e040238046 0x1cb43ac8919122e 0x342439489ab0cfe))) (q (q (w 0x150c3d681ed0b56 0xabc2ae82c90a72 0x1e7c3cb87a71a0e 0xbac1748a4d040a) (w 0x30c01182ed0f3a 0x93400a81d0835b 0x17b431a818f0346 0x181c2ff86610d76)) (q (w 0x1d1c25c84bf146a 0x22c43b5889d0e5a 0x341c0d687ab0af2 0x1e7c3cb87a705ae) (w 0xbac1748a4d040a 0x56061802305da 0x183c68e826b1659 0x22c43ac85e7043e))))) (q (q (q (q (w 0x19f20d1ca9f0e7a 0x68a0d6c18f165a 0x6b418e89170b56 0x1d642ff85790b0a) (w 0x22c425c84bf0e8e 0x543d785e714ee 0x1e5c3d382d71a0e 0xba452682050f3e)) (q (w 0x8c176879d05d6 0x93c3ae40158186 0x2a6437887c08047 0x6b62d58ad08347) (w 0x2f3a0dbc2ed1781 0x26844cd41d185da 0x60c00482ce843f 0x266c0c1cd4f0692))) (q (q (w 0x543d480470ee6 0x12c453c42238186 0x54683822d159e 0x35841eb894a844b) (w 0x1c0420e86b70f5a 0x2e6453c81ad0f4a 0x1ebc2f3844d1162 0x88c3c98503044a)) (q (w 0x1e7c3cb87a71a0e 0x87c3b942238186 0x341c458872d146a 0x30c3d587a9002a) (w 0x1eb43568d60843f 0x6b43d287010b52 0x179c22688b115a2 0x140c5e787af0a8e)))) (q (q (q (w 0x341c111821f0f26 0x1e7c3cb87a7002a 0x4243c942238186 0xc5427985030f4a) (w 0x2934195827f044a 0x30c11182e905d6 0x12a45d44225802a 0x47e53b811f04d7)) (q (w 0x341c11287af0bce 0x896061822305ae 0xb943d785e7118d 0x8943d58579050b) (w 0xba41758a4d0656 0x54683822305ae 0x1e8c4e742238186 0x351452680390382))) (q (q (w 0x9fc6c5869b0596 0x351c0b2877302ba 0xcb40c18354844b 0x60c16b811e8307) (w 0x1ea411287af0bce 0x351c0ae81650ee6 0xbac1428a4c823f 0x15e410f82d705d2)) (q (w 0x351c196811f0f56 0x30c683822d0446 0x140c3e2411f802a 0x88e0db811e843f) (w 0x2b0c0ce821f1689 0x8c43c6421f984a 0x38612480e0844b 0x34f2142c7c50339))))))) (q (q (q (q (q (q (w 0x22c43a388bb0862 0x1e1439c87be853b 0x2eb2164c29d0962 0xd861b483d515a6) (w 0x98e11f81fb04c5 0xdd6196817d06a9 0xa7405c84a91265 0x98c1ba82c98592)) (q (w 0xfc6177854705da 0xb2417680e106e9 0xfc4458872d05da 0x5408f822303a2) (w 0x28fa070c22d1a0e 0x5c66142c99182 0xbb46a78b07016a 0x11f42c743f18302))) (q (q (w 0x21ac2ea84a90962 0xd246128cc1160e 0x9940c082ed04be 0xc2c19c444d84f2) (w 0xfc422683550656 0xc2e0c0854705da 0x3304561896910d5 0x266c6a78349184a)) (q (w 0xd521a4c27904ca 0xd2410f844d0656 0xbb458282790616 0x1074036421f8302) (w 0x11f4117430b9176 0xdd418584a90962 0x60410f8261003e 0x1d1c3ac873d01c2)))) (q (q (q (w 0x74417688b1153e 0x88c6838015023e 0x87e1958d7c81c3 0x1e3411882ef04c5) (w 0x22c439681b70a8e 0x341c3a283750492 0x3840e8816505da 0x6de1168015023e)) (q (w 0x15e44cd872d1539 0x21ac3e2852b1162 0x341c5828cd51ab2 0xbbc00a815d043e) (w 0x5840e881b70446 0x5408f82ed01c2 0x28d45e087e081c3 0x341c3bb88b10e5a))) (q (q (w 0x384061879505da 0x6040d789c4823f 0x1e5408f82ed0fbe 0x56061801501c2) (w 0xef2061c503197d 0x16ac26f40e18176 0x6de2188774823f 0x74620e8419133d)) (q (w 0x20a2111c73b10b5 0x6da117c79d0966 0x1efa131c8bb158e 0x47a177c7930966) (w 0x1e743bf8833049e 0x1c44a186d6823f 0x28d43b9430b98d6 0x2ffc13143498986))))) (q (q (q (q (w 0xfc60b98802877b 0x113600a81731645 0xef223ec0bf1489 0x99418543bd889a) (w 0x11f41688a650876 0x31a46aa86b7017e 0x113400a83bd0952 0x150c56d889e8617)) (q (w 0x15dc2bc8831077b 0x355408f816d0046 0xc2c009879d0efe 0x47c5d08014823f) (w 0x1074070899e8617 0x1922070c0150a6a 0x1e32226c16d146a 0x1adc070844d173e))) (q (q (w 0xabc0b983f112da 0x1c944d18547002a 0xc2c458870115c6 0x2242070c11f045a) (w 0x3845ff829d0692 0x47c1858ae31346 0x15e45d0883081c3 0x1dfc6aa816d0046)) (q (w 0x47c07080130f3a 0x70420840e1802a 0x5457480e0823f 0x29e45a08d6881c3) (w 0x5465480e0853b 0x179c45240e186a2 0x4c3ce88350f72 0x540708b228617)))) (q (q (q (w 0x4c632830a81c3 0x8a61148d008617 0x2aa21a4c1851a05 0x4c18143f1855e) (w 0xc1600983048607 0x197a180c0130601 0x4c36b44118026 0x11f64358c2a889b)) (q (w 0x1c2207c51b081d 0xd040af40718a22 0x137e28a8ab882bf 0x2eca2c7c5110e11) (w 0x5a4452459d830e 0x18d60c58d2a8b83 0xc22324c1890e81 0x145c49d43098026))) (q (q (w 0x144e289852e8a2f 0x1a92297c1890d21 0x144437746518026 0x19a60098b7e8cbf) (w 0x35c233ec3430d45 0x144411b468d90be 0x14462a185dc846f 0x34ca348c1771261)) (q (w 0xd0467646158c2a 0x1a7e00989928d3b 0x1d0a325c33f0c95 0xd0451745158a2a) (w 0x146e28d8c808d47 0x297231ac5530c69 0xd4413f82d1029e 0x1afe4f780148d4b)))))) (q (q (q (q (q (w 0x117c23c83691719 0x225443c445f98f6 0x1a344a484470f22 0x2c435b82630a62) (w 0x39c0bb817902ba 0x1afc0858c890d4a 0x1b5e00a817301c2 0x169c49f84a10d19)) (q (w 0x14c42a3870104c6 0xb4435b8311023e 0x53c0858c890dae 0x5cc0ae86bf01ce) (w 0x384352817702f2 0x545918351002a 0x2fc08588da823f 0xd4405f82d31226))) (q (q (w 0x56408f80e1002a 0x53e00a811f017e 0x1da419581c105c9 0x53c13f89cf05a2) (w 0x54070811f017e 0x2fe2bc875c802b 0x3863bf816d0f39 0x1e1a08fc2170401)) (q (w 0x2b320a7c863146a 0x1f82131c6f70e7a 0x107428c42d192a2 0xcac1948c248943) (w 0x1a9619683ee8a33 0x218a35fc33306a9 0x1b5e24b809306f2 0x246448b854d18ed)))) (q (q (q (w 0xce2377c5ab1a12 0x221c4024709844e 0x2b14435472992b2 0x99466a8c6310e6) (w 0x1dfa39dccd510de 0x2fe0098831017e 0x1c7a3a0c4b11051 0x1a2a38fc5ab0a76)) (q (w 0x2f54413468b8002 0x24c24b882b06f2 0x179c455874712b2 0x20d44188cdd096e) (w 0x1d0e2a3879d1052 0x1d7619581fd0671 0x2df4194832b1675 0x1e8e18d8bd88f0b))) (q (q (w 0x200e11885791425 0x99444686db059d 0xa4c2ce46db8e5a 0x183c2ff81c7005e) (w 0x22642b185950b2e 0x1cc444689ab12ca 0x179c2e3872d0e5e 0x20342bc85ab0a76)) (q (w 0x1cbe403880b101e 0x9fc2a2869b079d 0x93e127878c8e63 0x33042ff857919c9) (w 0x270436d8bc29053 0x179c29d85790b56 0x4c41a88331062 0x221e2188bd28db7))))) (q (q (q (q (w 0x17fc2e587630b89 0x1d8e2bc88811106 0x35e2444c2571959 0x2e746108a7103ae) (w 0x225602487e4911f 0x233a452c25912e5 0xc02462c7e1021e 0x1952463c31b03c6)) (q (w 0x97405f48cd8962 0x67c4f240bf8492 0x1dec5b3872a91b7 0xddc3a88431126e) (w 0x203c2bc85e70bfa 0x57400a89a51016 0xddc2818b4c8e57 0x104a482c15d15fe))) (q (q (w 0x1e6428184c304e6 0x1dec0bf81810f6a 0x179c2d589050862 0x202c407880d0af2) (w 0x1dc40387e70ffe 0x2a0a489c15d002a 0x1e642d180b903f6 0xddc48284c30b52)) (q (w 0x2416404835102ba 0x107421289bb1001 0x203c2bc85e7120a 0x1cac48980151016) (w 0x9cc4ba472b8a8e 0x5cc66d8ce10f6a 0x1ffc3f3880702ba 0x10f6281843c920b)))) (q (q (q (w 0x15dc1b881c10ae5 0x1e6421883771702 0x1ed40bf817d0ef6 0x179c48287cf087a) (w 0x201c3f387ff101e 0x2c400a89a500ee 0x257a0e0c72b02ba 0x7041a889058182)) (q (w 0x7061a88bcf0e56 0x14b45c284a11009 0x25644078cdb139a 0x12860b28a6086a3) (w 0x167221ec1610879 0x165c017828d038a 0x26b430785d50ac6 0x1cbc40685ab0a76))) (q (q (w 0x26ac4468579100e 0x1d244b287471372 0x203c2f3880b1156 0x200459588048e57) (w 0x107421284ed09e6 0xdd2397c3770a62 0x58c3cc82ed1342 0x1ed4395872f0e93)) (q (w 0x1f3c250877b087a 0x1d1c3a8893706a2 0xbdc40585791156 0x201c4d280b10382) (w 0x1dc3ff87e71012 0xd4600a880f0bce 0x111c4dc82631715 0x201438987010e06)))))))) (q (q (q (q (q (q (q (w 0x33844e684110a5a 0x2c4157814119b6 0x98e2ae8077101e 0x22a446a82d71255) (w 0x1cda208c1650862 0x10443bd818305d6 0x20242a4880d0b56 0x10f43da832d0bce)) (q (w 0x201c3f387ff101e 0x10fc5d8473780ee 0x10fe05082e3092a 0x256421f8bc10f31) (w 0x22a41bb870105ae 0x59421884a10822 0x10462f387ff0fce 0x1d1c05081090e51))) (q (q (w 0x332430087991706 0x1dec0c182d705da 0x1ed419687370822 0xd4413187cf087a) (w 0x1f9c3ff880f0bce 0x269403b88071012 0x60e0e080b1002a 0x128439787490ef5)) (q (w 0x10f43a887b5126e 0x201c17b85fd0e56 0x1dc3ff87e71012 0x202c2bc880f0bce) (w 0x2e4176893284c7 0x98c25484c30f32 0x70400a896d0f9e 0x1a2440240b98306)))) (q (q (q (w 0x148c4dc84ed09e6 0x18043cc874702c6 0xcb448282d705da 0x1f9c403843d0f6a) (w 0x1f3c40785e70ffe 0x54135807712da 0x2e60e081830172 0x302a0c1c9810e61)) (q (w 0x63c68e86bb0856 0x180c2f585ed0b06 0x1d643cc8a930c02 0xb5c1768899126e) (w 0xd5439187271356 0x8140f182170b2e 0x2cec2d588f50a72 0x1a6c4068785079e))) (q (q (w 0x1ffc0c18d8b0596 0x544d288070fce 0x70605c827f0382 0x70450a81830171) (w 0x9841aa40b98172 0x2e400a8b7c8307 0x179c25888c48173 0x1cec16741c18fca)) (q (w 0x6ec124825704b2 0x8fc1aa426397c2 0x3004131875d03fa 0x2e45fa80b90a8e) (w 0x339438f882884c7 0x78c0fb8c251586 0xbac1a38a111a16 0x98c16b82e9069e))))) (q (q (q (q (w 0xb943b442638172 0x98c13f8bcf068e 0x25cc13c8c2a84c7 0x342a135c1bd059e) (w 0xd3c1a38c5b03ee 0x98c222855504d6 0x128411242638172 0xbe40e042258962)) (q (w 0x2b8c49b89a3044a 0x97412486db11ee 0x9ae05882630172 0x22ec0b18d630ee5) (w 0x1d0c35b81d10026 0x2ec0e080b50016 0x98c05c825d04d6 0x268c112426b8162))) (q (q (w 0x1b6c47b8ae3126e 0x8f40ac83390382 0x95c1a9824905a6 0x151c13180b904ba) (w 0x21d20e0c0b104d6 0x8964d188030592 0xb4a135c6db15c6 0x9ac11f823d0182)) (q (w 0x98c0e085470492 0x284a0e0c0b904ba 0x15e4675878b1346 0x9ec61d847d033a) (w 0x96412e82570492 0x70405c82630cf2 0x32420e0c0b918c2 0x1c1c4d1837713d6)))) (q (q (q (w 0x1c1444c8a550a6a 0x14d42bb84ad082e 0x2c44c1830703a2 0x3040058d650d6e) (w 0x22941318ba11782 0x9ec2a4825d0492 0x25cc50b85551856 0x2e40de8445059e)) (q (w 0x318405c40c18382 0x1a2060c0c1069e 0x2cb2034c06d025e 0x2cb2097c7f71082) (w 0x24bc49141c18526 0x10b4518423d89e6 0x220c4678bc30b96 0x22c439685791102))) (q (q (w 0x103a11fc76b1482 0x13d432f4263884a 0x10ec276875a84d7 0x2c213cc4eb09ce) (w 0xb2e25484b10946 0x2b82167c4a917bd 0xe542b242d38772 0x1f8c28d87d685cb)) (q (w 0xbae3ed8ca705d3 0x10ba176c74d0a11 0x17ac296871907c2 0x227438086f70bda) (w 0x13cc4588a9f1192 0xd1e2258d1e85f3 0x63a1a8cd5b0a3d 0x20dc42786bb03ce)))))) (q (q (q (q (q (w 0xdde21d89e283cf 0x1a7a1f8c3f110ad 0x276c569441191a2 0x4ba217c74d15be) (w 0x1164543412f8b56 0x12dc3d0443d86d2 0x1116613887a887f 0x25a250c38d172d)) (q (w 0x25e06e80e3054a 0x1eb228fca3710c9 0x29f43f1452385c2 0x136232fc7db0fae) (w 0x28da33cc04301f6 0x1d642cc851b05fa 0x23dc45887250dfa 0x10c2d5801319d6))) (q (q (w 0x4c61482cc8d13 0xd9428442cd8086 0xffc176469b86c6 0x19e2176cb4b0a86) (w 0x2941ce84b9116a 0xadc45e8cbd0dee 0x3ec0098a9f11f2 0xf0c34446db8086)) (q (w 0xc8407882cc8d13 0x1c8e0b989788e3f 0x1e0c12e892506a9 0x205436d815d02ca) (w 0x1b6e42482f7091a 0x9ec0de8c2b0481 0x14345be81e30db6 0x178429c8545194a)))) (q (q (q (w 0x1f5c33c843b0bba 0x2b4418d85e50e46 0x212c68a884f1aea 0x1c8437b82f70b9e) (w 0x10c0098a9f12ca 0x338c34887ac837b 0x23dc49b8689084a 0x7ca13dc0430026)) (q (w 0x20433a830900a2 0xeec18f88b50d8e 0x19e411b84b9078a 0x2d0428a80fb0dd6) (w 0x9ec344886d0fc6 0x1bdc49b81bd0a02 0x185c54f88f70c62 0x10c00985cf091a))) (q (q (w 0x2392040c4ed0a16 0x10945a081ad0bee 0x211c43281bd8086 0x20600984ed0102) (w 0x10ec26c80e70c35 0x4c54f86f715fa 0x12e4459427b8086 0x1f5c3e686cf0a2a)) (q (w 0x3f413d87dd0fc2 0x10ec33c84d909ae 0x1bdc28584ed15fa 0xbb447b8937153e) (w 0x9ee02180130102 0x1f5c3d081631ac1 0x103437a45018086 0x184414985fe8c37))))) (q (q (q (q (w 0x158c0e28a31165a 0x12e44b386770a82 0x1b3c54b85150b96 0x1d1c5208421084a) (w 0x1dac4b289370e5a 0x13b454f88f71162 0x20ec2c680130b9e 0x15e442387f110be)) (q (w 0x9ec04082ed10c6 0xdc42db41c58086 0x268c2078595165e 0x1d643b089771356) (w 0xf0c51b85ab084a 0x8de4a2823684f7 0x211a2dbcb41108d 0x92411f4675884a))) (q (q (w 0xbe416b82df06aa 0x4c166831b063e 0x10c07d87ed106e 0x2d043eb884d102a) (w 0x5f434885b70026 0x12a400984cf0182 0x1a6c04082ed0086 0x71423f84ed0a16)) (q (w 0x7161e18a8e8103 0x1eb211fc38714cd 0x23dc53e89371576 0x155c56e42cd8086) (w 0x25540a642f98aaa 0x10943eb43878086 0x2aac13f8a388b6f 0x1c842f2895a84ff)))) (q (q (q (w 0xf0c54f81ad14fa 0x69c3be46898086 0x7dc0ce46db8f1a 0x10c5cc46eb84fa) (w 0xc5c37583148e53 0xbac25c84708dd7 0x2a7c37b87dd0cbe 0x1ca420f842314f2)) (q (w 0x12e445a42eb8086 0x1cae01c820088e3 0x2cba397c1051379 0x24dc39687591816) (w 0x10942d587271356 0x32c42c547278086 0x123402882ea8e63 0xe4448842eb8b9e))) (q (q (w 0x213c68a85968e6f 0x1d0e0df85748e77 0x19c4e447498722 0x2df45c786888eb7) (w 0x1a2602188271066 0x15ca3aec5390e91 0x1cc61c881bf0e62 0x10c5be80150d11)) (q (w 0x10c3aa873a8d13 0x1c441cd84d88eab 0x1d5454f853f0dee 0x10c41b87ed0fae) (w 0x10ec296842d03ce 0xf7c5bb84a70952 0x140448c8a67016e 0x1c0439685ed0bd6))))))) (q (q (q (q (q (q (w 0x212c68a88b115a2 0xe442ae88490fda 0x19c6b241e78086 0xfe405b800305d6) (w 0x13b434d8a5316ee 0x129c21d84cc85d7 0xbac23f84cf016e 0x1a6c0738123025a)) (q (w 0x13b42e781e70722 0x2dc267412d8086 0x2bf4253847f03cf 0xc542ed88d885d7) (w 0x1be403b832d025a 0x13b40408689142a 0x10c34d839105d6 0xbac23c850906d6))) (q (q (w 0x1a6c39886890e96 0xe4427680810a16 0x165c12c8b5e825b 0x1d2449e85390b16) (w 0x321c0de439b837e 0x1c9c1cd8805002a 0x211c43285ab0d36 0x4b602184ed025a)) (q (w 0x1bec1cdc9a3165d 0x20c41e1857909ae 0x10c27688271066 0x1bee0828af68d13) (w 0xb32398c2f306e9 0x1cc46bb850102ba 0xc54375827d1856 0x1bdc38084d901ce)))) (q (q (q (w 0x343c09e8a9f1162 0xb36021832d0a8a 0x1445a8867d1029 0x1364073831504ca) (w 0x2a7c3b586f71272 0x9fc09e865f00ee 0x1004196874b059a 0x13b4344850906d6)) (q (w 0x2b7c21d850b0102 0x10c09685450e9a 0xb36028880484ff 0x17943978aab052d) (w 0x10945d58aff18d6 0x218c2d58579037a 0x9fc423882b10ca 0x1514285808109da))) (q (q (w 0x1a0c12a412d825a 0x172c2c086610b6a 0x12e425f84210b8a 0x2d040b2872d1482) (w 0x4f415b88b10ed6 0x20b440887230fa6 0x15e4212822d104a 0x20c429c80c10086)) (q (w 0x13b434d82ed085e 0x209c417812d0a16 0x287213fc0430102 0x92c59f429788f2) (w 0x239c3b184b90843 0x14241ef84251682 0x1d1c5208515052e 0x22c43b589370e5a))))) (q (q (q (q (w 0x544088b8f11ee 0x9fc5be82ed1062 0x1fac413882d104a 0x10c096808109da) (w 0xffc1f9896a802b 0x9fc14b850884ff 0x36a176c015025a 0x133c2c48007093a)) (q (w 0x10ec57e85e105d6 0x39c091812909b2 0xa5c19684ed062a 0x5f43ad41238086) (w 0x2bf417584cf000e 0xa5c3a5842f0bb6 0x1bdc091840107f2 0x1d2c37c8077153e))) (q (q (w 0x1a6c14b85090086 0xbb42858015025a 0xdac1b68508802b 0x48c05c80148247) (w 0xb3200ac04305da 0x1f6c14b850904fe 0x211c096850b0e96 0x5600a80811056)) (q (w 0x1332040c0431ae5 0x27dc5ec41238086 0x10c0a641298606 0x5360218492825b) (w 0x14c213fc0430a69 0x10c48442978086 0xbae02184da859b 0x135a176c04309b1)))) (q (q (q (w 0x10c29943f38086 0x1006021852c87ff 0x1262217c043092d 0x10c24a44938086) (w 0x125e02184dc892b 0x298224cc04314f1 0x10c53b44cd8086 0x135e02188a6899f)) (q (w 0x2bea26cc04315f1 0x10c48f44db8086 0x140602188c889bb 0x1daa284c0430c2d) (w 0x10c54f450b8086 0x14c602188f68a5b 0x2d5a299c04315c5 0x10c18445358086))) (q (q (w 0x185e0218b588613 0x2d5232fc0431549 0x10c5cd46838086 0x1cbe02188f08d13) (w 0x235203bc04300ed 0x10c45d47558086 0x1d860218a2a8eb7 0x2392214c0430851)) (q (w 0x10c10e47698086 0x1dae0218bb4843b 0x31b23c2c0431151 0x10c467478b8086) (w 0x57e021815e8f9f 0x2b42401c0431721 0x10c5be48298086 0x215e0218ce29077)))))) (q (q (q (q (q (w 0x1432440c04319d5 0x10c2c9450d8086 0x1d7e021875e8b27 0x1a1a387c0430e1d) (w 0x10c60546878086 0xfae02183ea914b 0x30c22d2c0430b49 0x10c24748a78086)) (q (w 0x8d60218234891f 0x1942454c0431979 0x10c6b046518086 0x15ee021857a9163) (w 0x270a011c0430045 0x10c0d648b58086 0x1b3e02186ce835b 0x68a36bc0430dad))) (q (q (w 0x10c24141a38086 0x22ee0218b668907 0x2272462c0431435 0x10c563489d8086) (w 0xa76021829c9193 0x8f2060c0430181 0x10c5b8423d8086 0x23460218d8e919f)) (q (w 0x2e246ac04311cd 0x10c47c40b98086 0x9e6021827891cb 0x2fa473c0431805) (w 0x1bcc21740438086 0x2e4c1f887d0817f 0x23c6028807687e3 0x1bc609686f11995)))) (q (q (q (w 0x19247ac3b907e5 0x2ad443348f781aa 0x23e628184f30f96 0x241620f84f107fd) (w 0x2426233807f0c65 0x11ce23980730c65 0x26c06480730259 0x26e49b840080e7)) (q (w 0x1e42489c4b10a62 0x5b63d7816d11f2 0x215c1dc874f0e01 0x21dc4d7841d0836) (w 0x2d0442882e1116a 0x208c07388670f5e 0x1c8c42e87531566 0x55c08288350026))) (q (q (w 0x4ac5138c248e9f 0x1d3a42bc3350666 0x57405d800b02da 0x107448940bb815e) (w 0x2bc3d7406b80d6 0x2ee05d87cb02d2 0x1946a782611849 0x33e06780d1011a)) (q (w 0x394068c2f11849 0x4fc442825f04c2 0x21cc067806700ca 0x1d3e6b3885082db) (w 0x120415648f98832 0x23e44338109050e 0x309417880e50952 0x1f9413a826100be))))) (q (q (q (q (w 0x1f2c092803910ae 0x34617980d0850f 0x5b401c828706aa 0x2d4001800b10ae) (w 0x5b63e587910f5e 0x184c014820b0a5d 0x2594181830505d6 0x1c043818631127e)) (q (w 0x3ec27984010e1a 0x132c23b84e510ce 0x107407284a9075e 0xc05b882300da) (w 0x70c4218871016a 0xccc0988135184a 0x266c1aa88350636 0x280205ac03901a2))) (q (q (w 0x11fc1b783ab11c2 0x2341998cbb1966 0x98402e880f184a 0xec06880b504ba) (w 0x1f2c3f288730072 0xccc4938c24816b 0x2d40678137066a 0x1ebc3c8816d0f96)) (q (w 0x1f940b1816502c2 0x217205ac15d0176 0xfe41b7891b1226 0x121c06a806f083a) (w 0x4ec09b8c4709da 0x97c01c83351a9e 0x1d3c43340bb90e6 0x237c1b7890f0866)))) (q (q (q (w 0x1bc00984a9075e 0x1cc400f883501c6 0x23c0468c2504c2 0x33e05d80d110e6) (w 0x36c09b801f1b01 0x33e05d80d1019e 0x4c40b6c1831849 0x30920c1c0d1011a)) (q (w 0x36c00f805d0d7e 0x2ec06880cf0306 0x5940b087910f96 0x2d40ae81550fca) (w 0xd5402e80da8177 0x2d02067c12b024a 0x105c05c885104ea 0x97403084ed1542))) (q (q (w 0x30941998355027e 0x37c00f80210952 0x186068887301b6 0x184093808d02d9) (w 0x1ba030c0d1019e 0x217205cc0dd110a 0x2e406c84a300d6 0x23dc09f84ed1892)) (q (w 0xe419a8d4f188e 0x1f2c439806104be 0x5740b281610f22 0x1f92030c0bb016a) (w 0x574030806b82b2 0x58c0354061816a 0x57405a80610f5e 0x1ae02f813e80c3))))))))) (q (q (q (q (q (q (q (q (w 0xc2205ac9650a59 0xeac53640b983da 0x256424a40bb875e 0x295a067c7470876) (w 0x111c09140d18bce 0x49e2238496824b 0xbb20aac26f058d 0x251c182416d888e)) (q (w 0x68c378882a8307 0x9d639f850a8347 0x268c29942878baa 0x12dc0508494855b) (w 0x10ce27c871e8143 0x166a240cc2f0a59 0x57a25bc1870316 0x18ac299415f81d6))) (q (q (w 0x18ae27982968997 0xfea35fc32d062d 0x1c9429943fb83ee 0x16ac6898ad68de3) (w 0x10641e88c148e3f 0xffa3a7c8e9082e 0x109413f48578862 0x23de27a82ea91bf)) (q (w 0x132a47cc6e30a61 0x80418944cb8786 0x246e50188ba921f 0x204248fc4f30e51) (w 0xf2a494c0130066 0x12bc363492b87c2 0x12cc13f492f8956 0x9fc4b180929267)))) (q (q (q (w 0x140c394493b8966 0x23de07888f6927b 0xde405fc0bf0a61 0x251e009875a9287) (w 0x2a824a8c5e71051 0xeae20b84190756 0x255619183250c41 0x5344adc6f30a61)) (q (w 0x1bc6378859a92bf 0x31421788530fb5 0x3041a68032818b 0x25ce581850892db) (w 0x1dca4bac26f0611 0x1654420498185c2 0x114a4c1c35906ba 0x264e217849308ca))) (q (q (w 0x2640558a0910b9 0xe5c1bd499790e6 0x26961a0810e9343 0x314a44ac89510a1) (w 0xed4524417b82f6 0x135a1dac0db01be 0x22bc09649a7884a 0x18e031806a935b)) (q (w 0x1ae27389e709d5 0x1c3a4e0cc190a15 0x58c3d549c3884a 0x2cbc3eb49c58fc2) (w 0x12cc3b949cf8fc6 0x1264186849493b7 0x1ca24eec50b12ae 0x2d451b49e7994e))))) (q (q (q (q (w 0x27ae0fe85a2816b 0x14ca4f7ca6307fd 0x13cc2474225844a 0x27de1dc8a8e891f) (w 0x28061ca83990b89 0x5dc3ce822f0a6d 0x2c058815902ba 0x14de1b88013071a)) (q (w 0x2c9c08583f900d5 0x105c20e841b0a6e 0x1d9420d453799b2 0x12cc051842e9407) (w 0x284c1c680b09427 0x1e741ff870112b2 0x5740b9817718e6 0x106c1b880131406))) (q (q (w 0x43c29b8417083a 0x280e006862c8a6f 0x14dc15780330836 0xabc60d80328a6f) (w 0xabc5018032942b 0x1a9e0fe86a69407 0x56c0858a0313e6 0x280e1578033142a)) (q (w 0x24088817302b1 0x10a50ac3d71476 0x279411780e1060e 0x2410989070016) (w 0x4c417835302b2 0x16ac2cc404384ba 0x140c1ff87011356 0x5740b9841d0f72)))) (q (q (q (w 0x2400681590832 0xee40098a151066 0x10c12181e3048a 0x10e08785371406) (w 0xc1e6ab89ef147d 0x209c29bc1bf11d9 0x78c66f49ef8026 0x17b412482510486)) (q (w 0x212418385ab1352 0x9fc3de87ed106e 0x1e8417087850f16 0x352c1578d0d02ba) (w 0xb8404089ef109e 0x5e43c18173133e 0xabc68681770f42 0x2c9a021c10f0086))) (q (q (w 0x13b427a8c8707ae 0x203c2bb83bc8103 0x130c139891b0dfe 0x1f9c040885705c2) (w 0x18543cc88070ffe 0x1ed40bc877b02ba 0x4c3fe803302e6 0x2a3a040c33f055e)) (q (w 0x337c31a859d005e 0x28144b78585064a 0x246c19f80130b56 0x17042f685e70986) (w 0x104c38089ab05c2 0x1e6440387e70a06 0x5e43bd815d0c2a 0x1ff401981730f6a)))))) (q (q (q (q (q (w 0x20440682af0026 0x10c19f8801067e 0x3040184043821e 0x4f2021c043021e) (w 0x10c0a080818182 0xc1e0a0813c8087 0xa5a1dec8e90831 0x12c413f44138962)) (q (w 0x178c0678a568dff 0x5d2067c5df0bca 0xbcc1aa477b8132 0x23ba3fec18104c2) (w 0xd8c11f4801867e 0x20e0418042847f 0x120a477cbf90085 0x5045b143438686))) (q (q (w 0x239600988e48907 0x24221a0c341070d 0x1234062438786b6 0xd1e1ad8346818b) (w 0x9ea11fc367047d 0x12142f0427b89e6 0x301c0ed843686cf 0x2a8a21bc38f1222)) (q (w 0xe441a8490988b6 0x2f4450f4911972a 0x282a48dcc210716 0x24f4177496f863e) (w 0x30c24c42ef8eb6 0x12cc6b540c38eb6 0x122a4d4c27f07fe 0x2e1c3ed448b8b76)))) (q (q (q (w 0x27c40c49ef8f2a 0xb842804a038f4a 0x211c07d8826940b 0x4f44f34a0b8fae) (w 0x1e0c0b282b693cf 0x17fa3c1c7d7108e 0x142c44c85011126 0x285664d87e09127)) (q (w 0x285e45889370a61 0x4e250dc2e1134d 0x13cc4234a1d8226 0x28ae1bc814c944f) (w 0x13aa517c38d13e5 0x1d9a2c8c4e70b22 0x1e41f0802d080e 0x12541f982ed13c6))) (q (q (w 0x111c4ac893f1372 0x1dba1f0c4b109e6 0x12f625e84c505c6 0x12e425f81c11245) (w 0x207c05587e08383 0x59e0518166898b 0x125440f80a30f55 0x22141d5476f9456)) (q (w 0xf8c1ac86888757 0x3254262492390fa 0x26e624a814d0a42 0xb42515cbc3103d) (w 0x23f20a6c14d1372 0x26e614b827f0846 0x1ff251cc88500d9 0xcb46a44a3b835e))))) (q (q (q (q (w 0x2d4c16b88b4948b 0x2914087815d06aa 0x291612e8c070fc2 0x29261aa82f11889) (w 0x2924194832b1895 0x574522825d1476 0x291600b8bca9477 0x2062524c1ed0ca1)) (q (w 0x1f3c3e34a4b99e6 0x49459c848094a7 0x2fb42b04a55888e 0xb8406087b694af) (w 0x298651e801494bb 0x298e0b98179197d 0x33da52eca5d0f25 0x71c2b14a678152))) (q (q (w 0x131c2514a6d839e 0x287c4854a7188ae 0xe162a183850766 0xece419853b1061) (w 0x1d6a53bcc971041 0x7b44004a798962 0xe861d084729507 0x3012239c3291a21)) (q (w 0x179c6164a918652 0x2a7627989129533 0x2a7e22380fb092d 0x217c438898d10a9) (w 0x285242ac5530a9a 0x6d443c498d8bce 0x8a42d041b590ee 0x27f42a4422994b6)))) (q (q (q (w 0xbac23384509547 0x14c43b386fd092e 0x1ef2228c0431152 0x26ec3de4aa58832) (w 0x1ef2554c41d084a 0x2aae20e8425135e 0x2d02249c95b0925 0x280255ac4fb0972)) (q (w 0x145425f858316ca 0x2ae657e80b09403 0x253a55dcd9115f9 0x17bc5944ac58012) (w 0xce43e082810622 0x64c0c88a9d079e 0xe441c48ccd0f7e 0xcfc55587c5001a))) (q (q (w 0x2d743da80c10f6e 0x1ef40ad89528713 0x2b7c22e89af09c2 0xd941d883ad15b2) (w 0x1f241c488d906c6 0x2b143e285770ed2 0x2d743da833f1556 0xd9656e80c10f6e)) (q (w 0x2ac3c98b0b0f61 0x1edc258842f1426 0x25c63443898182 0x32243948b4102ba) (w 0x245424d845b0f7a 0x2c45548abb17f6 0xdc43e2895b0712 0x18b43da40978016))))))) (q (q (q (q (q (q (w 0x25c040833f02b2 0x3043db800d0016 0x1ed43168032812f 0x1edc009833f0f72) (w 0x352426b43898182 0x2aa405b8a5d0f26 0x10742128aa4875b 0x27f44a187bc8763)) (q (w 0x1f242588a9d0f82 0x126e2bc83b10ed2 0x126c05880bd0759 0x1b0a1d6c00f0132) (w 0x14cc4898a531346 0x126e25887c70af2 0xd943e383890759 0x19943e443ad812e))) (q (q (w 0x1ee41bc87b51242 0x126c0098043067e 0x135e3e380c10f6e 0x16a449f88f50b41) (w 0x100426e87c90e02 0x12a43e08c891756 0x129421d845b0f7a 0x135c0588abb17f6)) (q (w 0xeb40cf80090762 0xd943e38579012e 0x12a436740978f8a 0x2c45fd84a50f7a) (w 0x15d41c487c70936 0x1c00280030762 0x162a04bc7c5012e 0x22720f0c3b703c2)))) (q (q (q (w 0x2c7a1b2c5790962 0x14cc3928a8f0772 0xeb629c858d0a8a 0xec4689872d1369) (w 0xdc40cf81a70f6a 0x142c52086f50ac6 0x15e406087b70a72 0xeb43e485430f8e)) (q (w 0x326a1d6c0970f7a 0x1b1c51885b51a32 0x12fc30385c50b02 0x2ad439687471482) (w 0x15e4689850b0d9e 0x1ecc3e185430f8e 0x1edc04b85390f76 0xec61d684250182))) (q (q (w 0x18a43df85ed11f5 0xee410388dd1a32 0x322447e8a8f0b2e 0x7342c1872509da) (w 0x1c3c3b48533037a 0x10941d887c90b56 0x1f0c06087b7075a 0x25c29c87bb0f66)) (q (w 0xcc0bb8cd6812f 0x1ee452e82078182 0x81c3dc43ad8026 0x6fc3e342078026) (w 0x5743da89a70712 0x3043db8033067e 0x1ee41d682070f26 0x25c1c4c0130086))))) (q (q (q (q (w 0x12a42588ab8812f 0x1b8c27f8688875b 0xadc1d8c5310e52 0x81c34887690f62) (w 0x15e421287bb0f86 0x2ddc1c687c70f7a 0x2c405b84a506e2 0x12c463484b9097e)) (q (w 0x10ec24043b78952 0xa345a48b2c8937 0x2544240872d0e8e 0x128c21d8d130ba6) (w 0x14ac29380b1016e 0x23fc25884b9097e 0x1f2c3dd87b318d2 0xa361db84a9012e))) (q (q (w 0x81e146820718d1 0x6ee0dd82d502b5 0x23f45d88b611a31 0xb6c2128b41156a) (w 0x17f42c187590e5a 0x2542146cd130e8e 0x344c38084010b7a 0x83455585c885ab)) (q (w 0x23f45d88d190c1e 0x17f42c182d509f6 0xb6c39687470eb2 0x23fc52984cf1a26) (w 0x81c1c480c10f6e 0x1ecc3e180970f96 0x1c242d140978f76 0xe264bd82ec840f)))) (q (q (q (w 0x7b440088451a51 0x92c1268858876f 0xd9a1dbcd09076e 0x25041f9436787a6) (w 0x7e60fc8c3a89af 0x24a226ec963166d 0x20ea2bac0331642 0x12c64f45ef971e)) (q (w 0x15d4040804302f2 0x286c3fd46898182 0x1a2430a87990182 0x3042ba815d0086) (w 0x146c0738af68e13 0xffc380893f101a 0x10c0bc8c9f084e 0x57426881731912))) (q (q (w 0x30405880810aea 0x150c48847b38d12 0x1ecc2618273101e 0xffc05887091016) (w 0x10c0bc8c9f084e 0x201c0ae84d11912 0x18543cc87e70ffe 0x15d40b986890f6a)) (q (w 0x2032139c0810182 0x19b42d485af1a36 0x3bc45f83df006a 0x203c40589d91596) (w 0x2b9c289837906e6 0x1e643da82731426 0x1a243fd88070fce 0xffc380870712b2)))))) (q (q (q (q (q (w 0x5e46448c9f084e 0x18542ba815d02e6 0x10c202808109a2 0x7e44b840358182) (w 0x315c2d481b313d6 0x179415083710c1a 0x259428885e31426 0x1c04381843b12b2)) (q (w 0x12cc0518297193a 0x7e62a1801302d2 0x5dc057811102a1 0x54626880130f3a) (w 0x150c021840513bd 0x20440fc815084e7 0x20400984d104e6 0x45427980350182))) (q (q (w 0x12cc0518c9c82a3 0x25945ec41f982d2 0x9ac56486ed022e 0x9ae27984470126) (w 0x1dfc0b581531775 0x5dc135809902ea 0x204422381f90f3a 0x20400984f30182)) (q (w 0x123400988350e82 0x54601a81510a6e 0x2624548847d1421 0x7f40bb87ab03f2) (w 0x54440f88310066 0x304040801309a2 0xd20a8c4f3006a 0x24d43ce41538cca)))) (q (q (q (w 0x304408815d02ee 0x275c170830a82eb 0x5d434880131022 0x30402185e7084a) (w 0x4c41a8081022a 0x150c3a4426b89e6 0x2c40a9883104d6 0x54601a801302a2)) (q (w 0x1e4c13985130f95 0x5dc53187c70f6e 0x1344019815d02e6 0x30402184050102) (w 0x24c35a89e284d7 0x9ce22382b90562 0x1d1c3a883e10135 0x179c139860111d6))) (q (q (w 0x1fac05884f30e82 0x20d400980c11022 0x150c5ae409b8026 0x2c413588310136) (w 0x13cc01a858d0026 0x1c8c3dc409b82a2 0x4c0a8809b02a6 0x2f4580409b8102)) (q (w 0x54e04084d102a3 0x1c041f98a2d1165 0x13cc36e89770dee 0x24bc26e8a2c84d7) (w 0x9ac43e83bb1166 0x9ae223804306f2 0x12bc59b89630801 0x109c022862704d6))))) (q (q (q (q (w 0x1c4a135c4f30086 0x1c042a089770a6a 0x10c1bc8401057e 0x1d0448e80a904d6) (w 0x1fac279858d084e 0x4c4088825105a 0x26c0a980b106f2 0x562054c0c10086)) (q (w 0x1dfc12e817917c2 0xd404080130152 0x33e454885468153 0x54e0fe8a111856) (w 0x26c2ae80a9198e 0xd4021840509a2 0x1d041b88b968137 0x13cc5d588e30952))) (q (q (w 0x16ac02183c30102 0x2a6009809b1066 0x8241aa863502e9 0x2a3c2cc827b0636) (w 0x13cc39384251062 0x20405485790b0a 0x20cc2d580430786 0x91a054c0130136)) (q (w 0x20c0f183531632 0x2a4124825d0efe 0x20cc01a80810b56 0x712041c0130136) (w 0x33c29c84f30e4e 0xa6c2be88351066 0xb5c02181d905ea 0x20443ce80a3045e)))) (q (q (q (w 0x4c0408c830162 0x30462380350136 0x22431940838106 0x32c0668045013a) (w 0x462a780110b0e 0x4040e683230b39 0x1724309802700fe 0xfcc25b89830b32)) (q (w 0x26ac4d189650a36 0x1c043838703127e 0xd411681410026 0x13440b98c890136) (w 0xcc2028179133e 0x153c04080c10106 0xd62d580430786 0x16ac5e440458e2e))) (q (q (w 0x13440b98c8902ba 0x30404180330086 0xffc01a80898102 0x5dc0ae809b0f5a) (w 0x267c26881731912 0xcc021840502f2 0xd604080c10106 0x32240ae80450085)) (q (w 0x304041803302e6 0x1862022c4d10102 0x2b2c473807f01de 0x11a42c186c68153) (w 0x3b430c40cd8a9e 0xeec1e280cd08d6 0x73431086290152 0x1d5430683250646)))))))) (q (q (q (q (q (q (w 0x10144cf815d1146 0x153c01a84c30086 0x1c0c4b288410fee 0x5e43c787c9068a) (w 0x5cc644809b008a 0x20406080830066 0x17b411e40a989a2 0x153c30c862112aa)) (q (w 0x110c1d28b2c819b 0x2741768323018e 0x574076890d010a 0x1fdc41080350986) (w 0x1c3432686471082 0x1f241a28701127e 0x26c02281790f1e 0x20c01981731912))) (q (q (w 0x2a426880810182 0xf140778aca810b 0x21406640c78086 0x16d442087f70986) (w 0x1f2406380350152 0x267c04d8173008a 0x204021840502f2 0x304041803302ba)) (q (w 0x21416e8010810b 0x1c3432380a90b66 0x21043e4878f068a 0x26c02288210fee) (w 0x13440b98c8902ba 0x20c019804302f2 0xd426180810182 0x2554043805a8023)))) (q (q (q (w 0x19ec04e86190c42 0x94c323864d05c2 0x1d5c38685b50b66 0x1e3c1a289ff018e) (w 0x1fdc420886d0f92 0x130c00880891042 0x10c202899f006a 0x32240bc815d0136)) (q (w 0x304041803302e6 0x55a008c4d10102 0x2dac32d403582f2 0x165c2ca8187005e) (w 0x1a1433b866f0a7e 0x153c2bc82550d02 0x1c944b2820d039a 0x14cc296870f0ed2))) (q (q (w 0x62c2cb40458b56 0x10b447e405b830e 0x360a042c4990eb6 0x14dc2a34087855a) (w 0x31f422f40899a42 0x208c19f880f0112 0x20400888670182 0x4c41a8043080a)) (q (w 0x42c00888668137 0x26c0608823134a 0x1e4204dc013106a 0x1d2c0bc87cb0e72) (w 0x276030809b139a 0x1e4429889370b1d 0x219c01a80a98136 0xd5204ec061013a))))) (q (q (q (q (w 0x2a669b80a902ba 0x2a9c42e84db0f5d 0x219c054817912f2 0xa0c14d809d0216) (w 0x304411809b16f2 0x26c26c409d84ca 0x30441182e1013e 0x2a6132809d0fca)) (q (w 0x33a2063c4b11175 0x2c7c42840cd8302 0x333402885490b3e 0x229c0cf81a710ee) (w 0xd541248b7b03c6 0x26c05487af019a 0x2743f28823101e 0xa0c14d819316f2))) (q (q (w 0x2fec42840a98182 0x2ac42e8051019b 0x26c439865f0132 0x18407380c11046) (w 0x2a404e87e5101e 0x195c04d8508813b 0x217404c80cc8153 0x18435c812d00a2)) (q (w 0x208c407809b10e6 0x3262054c0a90182 0xd2c0238791003e 0xc541958519069a) (w 0x203c05480e70dbe 0x5dc48340a9813a 0x2a605487e5019b 0x1d4c3c88c7910b9)))) (q (q (q (w 0x14c449b849910ae 0x1d2c3e540cf8136 0x2a403080cf0a06 0xcb444b865e819f) (w 0x142432b815f0f96 0x208c04f809d0136 0x33c3f280610182 0x3b643380a90f5e)) (q (w 0x3be04d80e70cbd 0x3b40778c6f0e15 0x208c04f809d10e6 0x14403088510182) (w 0x1ebc40780cf0fca 0x42436f409d8152 0x12fc2378bec8153 0x114427985ab0c1a))) (q (q (w 0x1b9c0d380851316 0x265c000862710ee 0x259402680ab014a 0x14b432f88a91482) (w 0x210c3fc80610a16 0x304411809b10e2 0x1f9440780fb10a2 0x33e433809d106a)) (q (w 0x3b604d84b11179 0x284c162837114d1 0x219a077c0a305c2 0x2e1a080c06101da) (w 0x1a443d780610136 0x33c080886710ba 0x10a420483ea819f 0x18439187cb09ea)))))) (q (q (q (q (w 0x144067410190ba 0x102c3ad415f901e 0x40403080ec82eb 0x219c067815f0fca) (w 0x33e04e8835101e 0x33c281811d0f95 0x3b426187ae81db 0x26c03087290eb6)) (q (w 0x3b64078b11084a 0x1f9442e81071379 0x24f402384b10f96 0x40604d8431099a) (w 0x2174447838b1545 0x297c3ad411d8962 0x476030809b023a 0x934343804d0a5d))) (q (q (w 0x21e40da81ed0496 0x1f9408e85470406 0x4043c88181120e 0x208c43888430ff2) (w 0x3b442880610182 0x20d444089a3019e 0x2744078531126e 0x9401b40cf8136)) (q (w 0x18a40f28651042a 0x227448c86370b86 0x1824166875b010a 0x140c27f85ed0c0a) (w 0x2f8c4e984c305c2 0x24dc44c80cf0f5e 0x2204298850b1346 0x208c04e883500c2)))) (q (q (q (w 0x21c442187f90182 0x27f201bc80f0136 0x1ec24b409d8016 0x14c437e80f50cbe) (w 0xde4258842e80f7 0x3b60b78906819f 0x24f2080c2e10589 0x10c45d3411d884a)) (q (w 0x2254022415f806e 0x1ebc38f8b9d01da 0x12c426185f710ba 0x1da43e585770676) (w 0x8b42a48879127a 0x18404d875b006e 0x63c18e8834808b 0x16fc307820d1422))) (q (w 0xdc43887f9039a 0x33fc1338bb081db 0x3040448823106a 0x1fe42e4860b0b6a) (w 0x1cb401b822d1086 0x26c29689451a26 0x16f8b1a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979736741134346),(8,745535),(9,516155),(10,1094496220117393614),(17,468422742912532497),(24,12215115830),(25,102816552321087),(26,10671571089),(27,16241770610),(32,13355924648408021327914),(33,639039),(34,133056611369040),(45,199018853261347),(48,16241279009),(49,66498631664601462463430801),(52,7674696811760307019912),(53,986400482137440410),(56,1558295504352665629),(57,5801462419665033234209012604674067),(58,927841582420713503),(59,11677450286),(61,3357640721874572009491),(64,1294399),(65,12482994239),(66,15052993572492672483360),(67,25390393988230669954056226),(68,133056679076015),(73,12618090910408166268950),(75,1277980),(77,16241279039),(78,129207314800791),(80,1540278906819698713),(84,120409074057373),(86,14462634693044667080722),(88,1753174),(90,58830046609468),(92,481917599077490714),(93,1058466323519627465),(95,396364600662540310),(96,183),(97,7600761199080948351008),(98,846816880043695580120248672326),(99,193519885221917),(102,1302681),(103,1540287703248658454),(104,1693416687648833561),(105,65591900280288359054712972),(112,837753103238774817),(118,8195034387453814589380635155832881),(119,846844687182549871340112240665),(128,11437260579115939078166),(129,222849156487367541195838472202),(135,10603716638),(142,43434870308893),(143,128654740144299),(144,8707921672960638042284),(145,414381199000584218),(146,4243165518152533000218),(147,12765664862997775466522),(148,4243165501108223623194),(150,10551816850933027127318),(151,8633567165039774171176),(158,12215107647),(161,129206509478033),(163,14564376781),(166,846820507706706249576388157522),(167,13577839586020957044783),(168,119861197357215),(169,1058472371571613871),(170,93695994050526330417889302),(175,133052786163793),(179,3394592766715301912601),(182,12765664863547799822362),(183,6044757295895810143326695653507120),(186,396360202683138080),(189,65289410557456870878118033),(193,1292566082363932698),(198,36907153987862764770594145870674396140674992062488),(199,14905419600110310195234),(209,708167595791297905581151739926),(212,129207314800841),(213,1324114368627277863),(214,63778855813182),(215,103916399476766),(216,14351864159359312584731),(219,85771571306524),(221,842273747377578134),(222,58830046748734),(224,7707602884423335262100446779867170),(232,13288734801),(236,12416573609),(240,1908873),(243,977399330868101271),(248,19949416053143706691321866),(249,10994736874783114616842),(250,6126025544605040431963892701560870),(252,27808503953935104232103961),(257,8670987648569691291822),(259,129207784415402),(265,125358755668127),(270,4243233078742872473638),(271,842274296999182481),(273,1053959970750283865),(274,1053968766306074672),(276,1058470168789909645),(279,963872585039945786),(280,13577857559734784491536),(282,4161151015),(283,15385678982215023157279),(287,14430052505),(295,1035907085977919535),(301,96218677321873),(305,1504261105521385542),(314,3039294),(315,34456821090472030252523530),(316,66196141802109452939427862),(319,193519952724000),(322,810742502202245148),(323,522480785270751282),(326,2353007128630733759590013019283490),(327,819750794995089439),(331,193520221224992),(332,15089733922307694649371),(334,7600761203479263510590),(337,229255355842634),(340,16443408573),(347,409871550716837919),(356,13577839545336543887408),(357,14094090329),(359,118211593576471),(360,8486430102296889712670),(361,113812741693515),(362,517971687682801726),(370,13208337187767570735142),(372,856725236946700783730016108570),(373,1558296054712582170),(374,1558296054712647706),(375,7895909108657810817056),(380,1892581),(384,1414163272303001642),(385,1414163272303001626),(386,1414163272302936090),(387,12214329375),(388,32438948806682),(390,120406858768467),(396,102816485294234),(407,6973711525362110013470),(412,129207784276138),(414,128658296356969),(416,16926990787607296603275286),(417,708167595791243854139286085654),(419,284756435391235138336973930506),(420,1819518574713471015),(424,127008761389254),(431,1468229558850920519),(432,8929282601847367581901),(434,56630687809592),(435,8966113030801896980662),(442,842274297200484505),(443,203423812050994),(445,1468220762757857351),(446,133055538471123),(447,127006881923177),(449,114363102478537),(450,1094503917571203273),(451,247616118444883924500303011850),(452,1544785255830536218),(461,233653402402895),(464,16617236411973846406574652797659201545),(467,819754100107386934),(468,1094495120404390089),(469,125359158403279),(470,1720409),(472,144296340750050082393563715334649005195296),(473,8634112156672665083962),(474,564567458592767445992035500180),(475,33069842112323196417248690106801910598542049927186),(478,1026937277166174353),(480,1099011914909573335),(483,202317052379184),(485,12175256455500821782538),(486,262473514573395310948597170186),(487,133605830852786),(489,103916332564659),(501,409871550515511325),(502,1630361895557636173),(503,986391685037899933),(504,963870386419859479),(505,1558296054712647754),(506,129207784546474),(507,11879571606),(509,12550791341),(511,193520221159456),(512,193520221225040),(519,12322906976431257542726),(520,13909362977973501091862),(521,193520221216800),(528,16617053857906804222971018080703340578),(535,1540279456911376406),(537,133596770164765),(539,15503843503),(540,711647909250457630),(542,8966171583096624423118),(543,927825092095434830),(546,601708682971479263127449272524),(550,1414180314733232157),(551,12470404365078758055954),(553,12470512453668838203410),(559,8929278094399113904282),(568,282280555386464868729455443986),(569,133603213615258),(570,1040450275608486038),(573,1094498968896454834),(576,522480784197009458),(577,708167596529302768272017711126),(578,16443482301),(580,1040418382992457758),(581,8670987648019868516524),(583,3357699268671539773471),(585,391858252256100374),(586,1540279456911474710),(588,50583440965664),(589,950323300767612978),(592,118761685901471),(598,15638077608),(602,7626473246008580983934069625913378),(603,199018785882147),(605,990912328102273181),(606,247614909260764848597254815769),(608,8966144560948835467414),(610,8486322015906839584791),(613,3984978655114472964138),(614,193519952330769),(615,63227824685112),(619,1589821252104241226),(620,279253966913945622),(623,193519348686880),(628,986403780672307293),(638,15052993575241854238749),(640,63777580499000),(643,1026942225773822109),(644,3539006),(645,3440702),(646,58830449238058),(650,193520221151305),(651,27808245609429035710103574),(654,12765664862997775114269),(655,14020579458185006104636),(656,12617969311018801094687),(657,1053925882802413623),(662,3407934),(663,247607957310063223078939590666),(664,3506238),(665,3473470),(666,1012735900393213761054998544402),(667,129208119943343),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(693,15637995687),(698,100067236380735),(701,517946946456313882),(704,1612345298024587305),(708,16443408569),(709,15638003880),(711,193520153657361),(712,1089991520709853338),(713,940939005888303287318314573850),(722,4243233078743140909098),(731,113260301525022),(733,15906472108),(736,522452195149586457),(742,128658364121263),(744,133605831155925),(745,63228093120572),(759,102266796621887),(760,16443654356),(761,16443654324),(762,16443408564),(771,24696913997),(778,100067236323391),(779,846853145309220565352855535686),(780,1751936541212688394),(781,1612345298024783947),(782,1769950939722170378),(783,1787965338231652362),(784,14315123789751604543522),(785,2312442300355490579888528234397714),(786,1823994135250616330),(787,1842008533760098314),(788,15089887040847405711394),(789,193520154116128),(790,11745411233),(791,3514655),(792,3547451),(794,526977238139502632),(799,1094503917571219669),(800,128658095792295),(802,3514649),(804,247607957310063223079140941863),(805,1396146124410445865),(807,3383583),(808,32989308600346),(810,963869287847886934),(811,3547423),(812,128657491878055),(814,14794739135668052885538),(815,279240771163602966),(816,14499591248083033849922),(817,16309330098),(820,777500098112323837167787278395),(821,3350823),(823,3186987),(826,119860592590929),(827,3187043),(828,12765561280206010277919),(830,93693780387187691532574747),(831,3547439),(833,1504253408134668358),(835,2028404386284037918960722901221407),(837,163425616602537183590800834570),(838,874058815791048187406661124159),(839,129207314866383),(840,14429708441),(841,13960339593),(842,229255892582450),(844,3547447),(845,14832845001),(846,11437373169657520111647),(847,11437499272096421175318),(848,3350841),(849,11437373169657520209951),(850,120409073991837),(851,129205167055009),(852,1053962173465092266),(853,117570471175457090184601610),(854,1062978719844098255),(855,247606446115881701997610811420),(859,14362542169),(860,10551929453568162258970),(861,14942313105852063088706),(862,63169620981062118423085078),(863,102815746990234),(864,396364600662482975),(865,1657388991282651216),(866,23576488659887274332389386),(867,15052993570294320398402),(868,963883580156223566),(871,56630755057726),(872,247616118039010507887974088738),(875,846820508149126327687409426454),(876,517290344560659511102323449399971143950370),(877,8486322008206566809616),(879,102816283861146),(880,3481935),(881,3514703),(882,3187027),(884,1526756559844163594),(885,73450656103665879947215002),(887,63145794622820694554183815284818018338),(888,481939041164967978),(889,3514711),(890,196819494387782),(891,3416411),(892,100067236364351),(893,118210050646173),(894,3514715),(895,193519885615136),(901,1053945129088696474),(903,58829241303088),(906,134704604553426),(907,193520221151264),(908,190221619118106),(909,1040450275608510671),(911,63778855567420),(912,3416427),(914,3481963),(916,50582904094752),(917,8633859946850014077069),(919,3383355),(920,842269898684211353),(921,13892198475),(922,10738720795),(923,127558852731055),(925,13356496664934795034666),(926,3416435),(927,3449203),(928,117660227149882),(929,127008761233583),(930,86871888756769),(933,12550660253),(934,133605831188693),(935,8523422703179605336209),(941,48383880839200),(942,127008022847587),(943,481918149437308975),(944,93698170950976262201860146),(945,931042143926343184131169910831),(946,13355974815),(947,32039412254177977467813898),(948,58830852063294),(949,522480785270915134),(950,203417369460786),(951,846820506821127387566534443087),(952,16617114724944771795730637837180223498),(957,87421443252247),(961,65894057939203569687838782),(962,522465940655767584),(965,56628607131665),(977,208919893794908),(999,63778587344958),(1015,262474119626695491017844785186),(1022,103365435662481),(1024,11142297321521979711530),(1025,193524852269086),(1035,67133518563449852033142546417290903586),(1044,63778922922046),(1058,14942159963120948469778),(1065,8043744286519219970071),(1066,1666464917665529957),(1067,193520220766225),(1085,1094495120471548102),(1086,1504246261309063238),(1087,183623744045126),(1088,3473467),(1089,196819561537571),(1090,125359158403281),(1091,119856431865937),(1092,15772016813),(1093,1035907085977903135),(1094,3383655),(1095,127008761372879),(1096,126454038577241),(1097,1035911484964061240),(1100,3449209),(1101,129207784661199),(1102,57180510732344),(1103,1094503917638443206),(1104,1026940026482163865),(1106,14021110822468768727120),(1107,279249568330498086),(1108,409869901449396250),(1109,206715971493976),(1110,8486484160886587252763),(1111,2892063),(1112,1585380328733376544),(1114,56630754918456),(1115,3246987288378746650656),(1116,968390482211307670),(1117,193519952330781),(1118,50033685151776),(1119,247615514129579597174357114890),(1120,126453501706321),(1121,86871082934302),(1122,12987489725870190493728),(1123,1414234198319259698),(1124,48382672633885),(1125,3481959),(1126,963869287847886937),(1127,522468140215926816),(1128,48383813730336),(1129,1058466873409683663),(1130,56630218047536),(1131,968389932254576791),(1132,1040456873416392902),(1133,128655344132135),(1134,1094495670428688586),(1135,193519952715808),(1136,1026940026280861894),(1138,409860003831472150),(1140,1026937277300465809),(1142,129205167055014),(1143,3800425643784360362006),(1144,95662813724703),(1145,13893156945),(1147,1558295503815794717),(1148,2744382),(1150,1837523629790265410),(1152,8670739917045080899614),(1153,113812943978641),(1154,1585317101915709472),(1155,10738720921),(1156,1094501717742641302),(1157,127008761258150),(1159,8633923006042299809964),(1160,127008761372831),(1161,50583374004286),(1163,208914457518133),(1164,202317387653161),(1165,8523422707028097401039),(1167,50033148280864),(1169,55497419007054343473973257905663180870),(1170,102266998014131),(1171,761196308224680076),(1172,100066296062006),(1173,12175256457150223441930),(1174,125356742115481),(1175,15052993573043837698114),(1176,118208238706841),(1177,1585314902959194137),(1179,3514721),(1180,3449143),(1181,34759975013199154105229334),(1182,43984626122781),(1183,3383643),(1185,3800425643785434152982),(1186,3416379),(1187,48383880814624),(1188,3394610785512663023642),(1189,1040449725382910154),(1190,3481903),(1191,127008760971415),(1192,63229167108158),(1195,3449175),(1196,3383639),(1197,2809918),(1198,2547999),(1199,396364601467912254),(1200,117659958714422),(1201,2892119),(1202,3416445),(1203,14315123807345938333762),(1204,13651113095330943262770),(1205,1062978718233223343),(1206,12685107263),(1207,1711431637256331309),(1209,279253416822489110),(1210,517946396431958042),(1212,14429716639),(1214,127008023118031),(1215,8412683688093633077452),(1216,684626312023171088),(1217,199027308986435),(1218,196819494387750),(1219,8486484121853924925523),(1221,196819494158374),(1222,13872987458213014601758),(1223,1026941125456904346),(1224,8633787858466026315806),(1225,846853145309220564801958363154),(1226,16443449524),(1228,1094498968359354550),(1229,842274297200484497),(1230,34760417753075723381891134),(1231,13825605713),(1232,1468222412562219079),(1233,3481969),(1234,10603716663),(1236,12987489696179013943328),(1237,3383659),(1238,13023680556810107043862),(1239,15503851727),(1240,936858135712374924),(1241,101717040799896),(1243,128653464543262),(1244,123323420558928413895180320),(1245,14430109903),(1247,8486484158686758821927),(1248,468430992672538662),(1249,58829174194224),(1250,1035914785915191329),(1251,102816753819802),(1252,113260302041135),(1253,102816149790893),(1254,120409073909919),(1255,13577857593823336398878),(1256,3652689537967054798858),(1257,206715971100697),(1258,118207567044679),(1259,819743103312715800),(1261,684626314170916880),(1262,66194370617440249982484502),(1264,13960339607),(1265,203417369329714),(1266,128655344132262),(1267,8043600158136333500446),(1268,118211393167510),(1269,1062978719843836079),(1270,990912328639144095),(1271,8043492068445533765662),(1272,711652307833905182),(1273,128657491878086),(1274,13208332681418425950255),(1275,199025228603490),(1276,208914994790429),(1277,2941239),(1278,129207314800838),(1280,13873609061611803844679),(1281,8043600154838469697559),(1282,522465939447799833),(1283,206715098955832),(1284,1040456872678252694),(1285,8043708259925788049435),(1286,11745411115),(1287,11744403495),(1288,129205167063215),(1289,1540278906014588953),(1290,13872987458213081710622),(1291,927825092296556576),(1292,13651108582383788974135),(1293,463914196019707929),(1294,544759510679549847462653173908),(1295,118761685827751),(1296,102816082665626),(1297,11745444009),(1298,711652309310234648),(1299,119860592615502),(1300,927841589400092719),(1301,13577839566227331530800),(1303,128657491943631),(1304,4317029045194266574882),(1305,1058466323049865370),(1306,202317052108817),(1307,208914390679612),(1308,68916926156292329481314440),(1309,6899870500373311791134),(1310,1094495120404332698),(1311,202317320814640),(1312,3449191),(1313,127008023109834),(1314,6494033124652764831889),(1315,14430126247),(1316,481918149437284378),(1317,8043618185727237677083),(1318,810742502202212376),(1319,118211594543254),(1320,62871706577752443885592712),(1322,465521976333532556917394300990),(1323,59485062437019639940397353020015870024),(1324,102815948423322),(1325,111611974123661),(1326,85772107980828),(1327,15503843409),(1328,8966113033551817031834),(1330,1094495120471548054),(1331,93694961032858202682998803),(1332,127558852591655),(1333,1094498968963555482),(1334,1612345298024603689),(1335,819750799357165599),(1336,1094492921246458006),(1337,120410617782426),(1338,86441406115155582617075737),(1339,8634112154473641828406),(1340,47834125025312),(1341,7600896314770914394139),(1342,3948017612972844769342),(1343,50033282596926),(1344,12214255646),(1345,91277847448039477437923375),(1346,13893189783),(1347,8634067138824709456076),(1348,986391685037965471),(1349,7505387856700126030729720984199195),(1350,8412701705241055862938),(1351,199018786078794),(1352,133603213615274),(1353,206714091937817),(1354,725166411156275228),(1355,202317388120143),(1356,13651108578535833821239),(1357,1040449725517127830),(1358,50033618190398),(1359,104576326557677776622018591),(1360,1026942225639629000),(1363,10671562897),(1366,202317388111945),(1367,927825089276403736),(1368,101166882226237),(1369,120407261962397),(1370,5704900670),(1371,133604757151925),(1373,133605831139538),(1374,87421510402193),(1375,8966176092744169619654),(1376,96768767647783),(1377,1053941280395296874),(1378,15503999127),(1385,129207784677578),(1386,6789122479188201341073),(1388,1094503917571113162),(1390,15571149026),(1391,133605831114962),(1394,129207784538314),(1395,1540278906819895321),(1397,10671538321),(1398,113813010128967),(1399,1914089222441812010),(1400,936845490858893452),(1401,1022419931562893483),(1402,10671570977),(1403,14429708442),(1406,14497276114),(1412,8154397742012795330696),(1414,8966176092744169717970),(1415,100059182276625),(1417,127008761307302),(1418,10738720791),(1419,1058466873409683661),(1420,11208491167),(1421,1711427238203187229),(1422,1058470171944542317),(1423,15503843530),(1428,8966176086145354850458),(1430,32946327961798488759795746),(1431,202317321011279),(1432,252563344724350999822212415498),(1433,1058470171944542412),(1434,118761684885527),(1438,127558852821031),(1440,50583441104958),(1441,127008090284185),(1442,208914927673436),(1443,15369650290),(1444,1693555777816100905),(1447,1666456664482406450),(1448,8486430115490425069607),(1449,86871619870750),(1453,3911061066183835140114),(1454,15503999151),(1460,222108463186019),(1462,133605361385687),(1463,127008023134361),(1465,819750794995089425),(1466,118211594469399),(1467,127008090284182),(1469,1089973926376063130),(1473,129205167038618),(1476,8486484121854260568154),(1481,963870386016215063),(1483,118761685827743),(1489,1094498968963571890),(1490,13356097706),(1495,8929070911221921120426),(1496,4021863132213474132002),(1499,127008761233513),(1502,8634098642579275219111),(1503,896335087443214807461178212459),(1505,202317388111920),(1506,8966135553749580988598),(1509,6494033124652764766344),(1510,9003105606939157643476),(1513,119856431865872),(1514,8929282601847367581903),(1515,129207314809039),(1516,208914927550524),(1517,1058470170803519662),(1518,8633913996085943459883),(1520,11812593815),(1522,6862873393145009618976),(1523,8412701696994047139994),(1524,3367548648892281095422663763606074239930875922),(1526,30226318708691662164000839),(1527,129207314800721),(1529,1044962122311000233),(1531,11745411217),(1533,125358755668118),(1534,8634058126127695184017),(1535,85772108693537),(1539,15503589551),(1540,8966176092744169758924),(1542,544755279439118145865691332752),(1543,129205167054999),(1544,15503581354),(1545,101716369547318),(1550,1026940026482221263),(1551,927843788423381039),(1552,1040455773166624934),(1553,1612398074918617126),(1554,1089970077414260850),(1557,125356406612143),(1561,11437499272096421175334),(1562,125908511481958),(1563,1044962121573064870),(1564,13060772240176380764199),(1565,837768498281513018),(1566,981886985562701887),(1567,11812593833),(1568,13208386729564038815782),(1569,102266796490815),(1570,56523923687580202316316702),(1573,810742502202261534),(1575,203967125225532),(1576,4280162592940007850034),(1579,1094503917571063974),(1580,1094503917638443174),(1582,121510666354899),(1583,7969898751338826875028),(1585,16242221173),(1587,6715425585332479049791),(1588,85772108242972),(1589,119856968712281),(1591,1058471271456170138),(1592,6863008549519725232191),(1594,224308023312483),(1596,14429708433),(1597,1053962723422486682),(1599,4243165512103071318041),(1602,986391685037899935),(1604,14631010397),(1605,981897978128842799),(1606,133054732345422),(1609,25233760344),(1612,6494028621053070286984),(1613,206715971493944),(1615,819750799357239312),(1616,990912328639144093),(1617,15638143144),(1618,13355929156955920621615),(1619,119857371389982),(1621,851272699154243614),(1622,129204428857517),(1623,1058472916629209118),(1624,15637799081),(1626,711654509138894875),(1627,113261912137782),(1628,6715317436811363737627),(1629,65288783476248604570755208),(1632,1089970077414260853),(1634,11812593703),(1638,127008760987814),(1639,247605237042488134778759692312),(1640,111611974221965),(1641,124806650757288),(1644,14698143901),(1650,1035926881885814886),(1651,122105197364106410368237602),(1655,103365905481785),(1656,129205167055017),(1658,8154420235271450837128),(1661,208914994397229),(1662,13208332681419566997542),(1663,777516413555760094553181634604),(1666,539805937133561809179447034001),(1668,1630361895557357615),(1673,3383358),(1674,128656685768782),(1675,128657491050589),(1676,15089887043596923011106),(1678,1824012830908153922),(1680,129207784399023),(1681,1026919682966642856),(1682,109415461452999943349174379),(1683,837755296490463263),(1686,127008761307311),(1688,13872987473606244515896),(1690,837748699420696607),(1691,99517682008208),(1696,8043600119652218748960),(1698,6641625096038660710431),(1700,86871888822305),(1702,113260167405649),(1703,101166680875153),(1705,810742502202146832),(1706,102264782659642),(1707,113260167405646),(1714,86871620321313),(1718,981868291314917409),(1730,779210707002597512),(1732,981888633891168346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573322 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d640b785f701d9 0x1143ad846d1a26 0x1ca44218d1d0ce6 0x3b643880610136) (w 0x208c41a826719fd 0xdc11680c10112 0x26c29689450b1a 0x2245a486288113)) (q (w 0x172c305820f0c0a 0x23f433980ed0b8a 0x21c442187f91a3a 0x344c396850b1132) (w 0x114030809b0e52 0x18404d875b097e 0x17241448bb0808b 0x95c12c8c250b96))) (q (q (w 0x92401b88430ff2 0x1ca42368d130e5a 0x18404d875b008a 0x1142128850808b) (w 0x1ebc3bd87e480c3 0x12c407786c1017e 0x262c43b838b10ba 0x10640cf83710ad6)) (q (w 0x255c49c8037048a 0x107404d850b1482 0x114060882302be 0x10c43c8403780c2) (w 0x15ca01bc045006e 0x2f62022c1db03a6 0x1e92030c119022e 0x116c33440898022)))) (q (q (q (w 0x174a076c0370137 0x179c38f40ef8642 0x57e47c840e8233 0x174c2bd84d30901) (w 0xc020b7c5e704de 0xda0dacc331582 0x13c44b341c598ae 0x23a44bf41d389de)) (q (w 0x83e0ae8ab283b7 0x2aba10ac1ed0d0d 0x69c2b3837113fa 0x2f1429c85430f56) (w 0x30429988cb0f36 0x99c13683b6847b 0x85433f872504de 0xda129c5090a66))) (q (q (w 0x80c55742559746 0x142c39f85d50a72 0xbd41aa426b8f32 0x9ce060815d1a8a) (w 0x9743cc89bb155d 0xa9c155835500c6 0xaae22d871484f7 0x1e5413d85f30bea)) (q (w 0x17ca13dc15d12f2 0x9ec19982a90556 0x6b411e87ac84f7 0xd54054825d0f32) (w 0x17d42c485f10542 0x9ec2768505090a 0x1e5406089d70bca 0x1e8213dc15d12f2))))) (q (q (q (q (w 0x2bf42548b411376 0x3044eb845b0752 0x2d043d042a189da 0x2bf205dc4a90176) (w 0x1e7413782a98936 0x1ea428380bb006e 0xaa2155c79b09da 0xaac084831504ca)) (q (w 0x179c0d687ad0176 0x3044eb82a1006e 0x2ee3d4850709da 0x149c25c8bb11149) (w 0x179c26785ff0a56 0x344c3ac87470e02 0xbdc137826a8543 0x84432e86b1064e))) (q (q (w 0x6b42e988290f5a 0x1e6c08a87a70f2e 0x21a108c5e70182 0x974108852909f6) (w 0xb5c16f83550492 0x275c3cf87970542 0xdc060879b02ba 0x1e6411e8a86810f)) (q (w 0x18c12e89bb0076 0x249414f8355027e 0x21c22d85e11942 0x1e5406089d70176) (w 0xa240ae827b12f2 0x28e46508924810f 0x1ea422d85e115fa 0x9a45a785708177)))) (q (q (q (w 0x142c15088930e7e 0x77405d80370bce 0xd5416b81d503be 0x1e5c043827304c2) (w 0x3044eb879b0f3e 0x9ec0ae89790f2a 0x116c1b3809a810f 0x39c186409b8636)) (q (w 0x9bc2bd85d30bae 0x1cfc04d80370bce 0x1e74284850b0c62 0x9ec043831b065a) (w 0x57406089d70f36 0x21c66c8d64810f 0x21c4bc8d48810f 0xdc44c5408782ba))) (q (q (w 0x1eac0d3841b0137 0x1bf417583b91486 0x1e6c28585311482 0x3ec0ae80c113ae) (w 0x28943d080870f4a 0x2ee0ae89790f2a 0x15ec0eec237006d 0x7643cc421181f6)) (q (w 0x76455b8a4c83b3 0xb5c4d982a1006e 0x84418d831d06aa 0x97427981230876) (w 0x3ec3cf87970f32 0x1e9429689790f2a 0x3044eb879b010e 0x13cc05d41d982ba)))))) (q (q (q (q (q (w 0x2ee04387a503b2 0x2bc20ecc10f0eb5 0xcfc40f421184c2 0x178c01b42379016) (w 0x9ae5238246847b 0x1daa041c0831879 0x16cc41442738bce 0x8e44b9427b89ee)) (q (w 0xaa619f897504de 0xda155c5cf175d 0x9f401b42ad88b6 0xac62ef803684fb) (w 0xda15cc5dd006d 0x150c01b42bf8bc2 0xb762e78548859b 0xa0a180c5db006d))) (q (q (w 0x173c23042838b9e 0xc3622b80368617 0xda19dc459006d 0x173c2a34345947a) (w 0xd9e5358036869b 0xda1b9cadf006d 0x227c01b43a5961a 0xede3a680368753)) (q (w 0xda1ddc87b006d 0x2afc01b43c5979a 0x103e2e8803687c3 0x2f52214c63f006d) (w 0x2f1401b44438b9e 0x115e56c803688a3 0xda22cc5cf16f5 0xf3c01b445b9812)))) (q (q (q (w 0x11865b68036879f 0x318a1e0c3c1006d 0x173c660446b8b9e 0x12164cc803688fb) (w 0xda24bca65006d 0x11ec01b449b8982 0x13062e7868c88f7 0xd82269cb29006d)) (q (w 0x5401b43618b9e 0x10f621e8036802b 0xda26dc8dd006d 0x111401b44dd8dd6) (w 0x10ce2198036888b 0x117a277c5cf1919 0x316401b445f8b9e 0xdf62e7837c89eb))) (q (q (w 0x164227bc663006d 0x298401b45118b9e 0xe161c280368a27 0xda239c473006d) (w 0x242401b45199522 0x150e2e788548a37 0xda2a3ca71006d 0x286c43140379576)) (q (w 0x24fc17688190f4a 0x6ea2a4c8b10e02 0xdf452341bb817a 0xdf6006810b172e) (w 0x12a44a48549108d 0x8f450f843b1912 0x39c121831106fa 0x1bec34881bb02ba))))) (q (q (q (q (w 0x56400681bf0a8a 0x2f457b810b145e 0x18b405e815906a6 0x56435380bd02b2) (w 0x4440c41bb817a 0x1526008886486fb 0x13e419085930609 0x14ec57740f181e2)) (q (w 0x2134427856b8a66 0x2e242cb457d8086 0x161e29987250996 0x162603b80111009) (w 0x1646419821d1061 0x31022c9c8c30b91 0x2344413459d8af2 0x1f240b087e28b53))) (q (q (w 0x16fe13780b88b5f 0x4f22e1c1691191 0x12a424c45cb8062 0x173e3db85030b96) (w 0x5740b089790fa1 0x3ba2e7c7b70b9e 0x273440c40ef8a06 0x18409288110fa2)) (q (w 0x140c077815d02c2 0x1d643db84a91192 0x173c05885cb1a26 0x173e4ad809280c3) (w 0x10ec16a84ed1941 0x9942f389e30bfa 0x1d1c03084a90152 0x24a4285873f1a26)))) (q (q (q (w 0x175e16a85fc8ba3 0x24a425484f30bce 0x20644948d130e8e 0xc7466745d18ba2) (w 0x174c2fe81cf063e 0x1fa440d85e7099e 0x12a424c81630952 0x176e4948d130e8e)) (q (w 0x1b1c314831f19f5 0x58c171875b073e 0x1d6440987e91036 0x344c3a385fd039e) (w 0x1a840c642e38952 0x1f3c2c186c70d76 0x13ec2fe81cf05c6 0x176c2f384cf09fe))) (q (q (w 0x12a440987e91036 0x1cfc68987590e8e 0x20443e889290a16 0x58c540418d8ba2) (w 0xb8e0988064839f 0x1edc01881610fa1 0xda424383b48063 0x1fec4f08a28873f)) (q (w 0x57406d80af04ba 0x121e04683a6876b 0xc40ae806d076a 0x5740988354876b) (w 0x4ac54645d18062 0x2a7423b881906aa 0x22841d780b106de 0x24a440e85d101ca))))))) (q (q (q (q (q (q (w 0xc41fe841d02ba 0xccc1d343fd80be 0x2074072888500c6 0x194243803102ba) (w 0xc40ae83b507fa 0xff651487fa876b 0xed401880391825 0xbc41d380648063)) (q (w 0x5c01883b502ba 0xc4587877c8063 0xe9e13282be8063 0xc601881cf0f35) (w 0x73e04c847507e1 0x1ca21dac2cd1a41 0x39c2bd44878c0a 0x1e414886228ba3))) (q (q (w 0xb022edc2c1058a 0x5c07245dd8356 0xe2404945df925a 0x5843e04389888e) (w 0x178e0a282a88bc3 0x178a2f8cc390ba9 0x26b445d45e38292 0x1edc07387d10102)) (q (w 0xc465084e513da 0x12a415684a70132 0xdca2f9c4510776 0x22da1b9c3b7055a) (w 0x12a41dbc815084a 0xee41b88461071a 0xc41b984db0be6 0xe440f384a686e7)))) (q (q (q (w 0xd8c1b483d50a8a 0xab423084db06e6 0xc1c35e89ae83cf 0x139407382cd150e) (w 0x303c1478814860f 0x264183854507ae 0x12a426d83730062 0x79c15689ed0fa2)) (q (w 0x23b41fe428f88c2 0x79c1478a4f150e 0x79e1568a4713da 0x129c5278371076d) (w 0x136c1dc82ad0062 0x1f42147c4610952 0x204400980bd0cbe 0xa3c04c803103ce))) (q (q (w 0x79e15684e501ce 0xc0c147c5e5074d 0xc44088321119e 0x1fec4768544860f) (w 0x145c5ba8a290722 0x42c3e88081148e 0x1edc28980e7060e 0xdcc15685071542)) (q (w 0x1c34318842509da 0x205440e81e711be 0x143a183c0310952 0xc1c1b1847f022a) (w 0x167c35f436383ce 0xd141dc8a8f1042 0x14e41b187b70212 0x237c38089ab06e6))))) (q (q (q (q (w 0xd8e01884a9102a 0x20440098031142d 0x79c18384c909da 0x20741d5430786c6) (w 0x79e230830703ce 0x251c25584af0761 0x134401888131036 0x204400981e70162)) (q (w 0x2342183c58d084a 0x124440880130062 0xc1e18381e70162 0x12a440c837d1179) (w 0x10c43be43638062 0x1d6c030818d02fe 0x18466c80310952 0xa0a030c5cb06c6))) (q (q (w 0x63618a8139053e 0x205214fc33f06f9 0x133a1b1c03111a2 0xad4240437385c2) (w 0x111c2e785e7099e 0x2a621d3c79b0f4a 0x9bc0da43ab989e 0x6e00d80da836b)) (q (w 0x56416e81bf129d 0x301c1a98159181e 0xede22384808763 0xb842e08cd90f71) (w 0xff600985e70f3a 0x1ab2287c5ab0ad5 0x13da289c5590aaa 0x98a140c19b0502)))) (q (q (q (w 0x30d42b7884b06e2 0x98e2ab855510d6 0x145e3638d190ec5 0x83435d86b3064d) (w 0x2f0c55683bf01d6 0x98c53f81231896 0x2d1c1e2843b0376 0x2d45a285ed0bd6)) (q (w 0x155443084f3035a 0x20f42a5836d0ab6 0x344c3ac872d05ee 0x6542d585330dc2) (w 0x1f7a131c19b0332 0x104c290815d139a 0xf0421d8655119a 0x156c2aa8b45168e))) (q (q (w 0x6640ca80c1103a 0x344c3ac87010336 0x2efa193c50b12ae 0x13b428187c5065a) (w 0x16ac2968721064e 0x181c21082c0864f 0x69c5e18aad04ca 0x33942f584f70af2)) (q (w 0x1dc56e81ad168a 0xc9c430826309e6 0x155c2a585550b56 0x30440e883d0fe6) (w 0x1cb40cd8199032a 0x142434c8d130eb2 0x110425f86c684c7 0x107415c86270802)))))) (q (q (q (q (q (w 0x106421d807f004a 0x122c2798a7f0e32 0xdac2ad855510c2 0x66441e87f30a96) (w 0x2ad450085168573 0xae4289884b084a 0x92c303898b06e2 0x33944008579034e)) (q (w 0x1dc17c81e30772 0x21bc4f585a30b42 0x19fc52086f704c6 0x14b4380872d0e8e) (w 0x155468985090a16 0x20f43f985590a96 0x6640ca80c1103a 0xf6c03542638336))) (q (q (w 0x21840b989eb0216 0x4401984051012 0x15540218c67067e 0x30440e855906d6) (w 0x98c0cd8199032a 0x14ec23e85d480d7 0x2074140826f186a 0x31c4285873f105e)) (q (w 0x66c060819900d6 0x160c47e4263832a 0x2d144b785fd1a32 0x152c466846b099e) (w 0x31c440e883d0fe6 0x1d1c0ca819b0332 0xa04417872f0eb2 0x1b4215cc0c100d6)))) (q (q (q (w 0x6f448b858312de 0x20f43f9854b08d6 0x31c44e181cd0eb2 0xae4131884b152e) (w 0xa04417872f0e5a 0x6542d580c100d6 0x702131c19b0332 0x1d1c3ac85ff05be)) (q (w 0x1cbc2bc87cf12a2 0x207441e87f3186a 0xa042358c71105e 0x218427980c100d6) (w 0xdac131886f1666 0x66c0cc81950aaa 0xae41db86548573 0xdac2aa8b3310c2))) (q (q (w 0x6540cd819918e2 0x21bc417881d04de 0x1ac140846b04c6 0xa3426742638182) (w 0x207441e87f30a96 0x6540cd819918e2 0x304035828108d6 0x2a5a15cc2631096)) (q (w 0x1fcc16d85fb165a 0x31c455a881d107a 0x2d240ca819b0332 0x20bc397872d0e8e) (w 0x304035828108d6 0x12fc131884b084a 0x2cf443542638572 0x1a641318c9b1866))))) (q (q (q (q (w 0x11ac39785090e8e 0x1ac4178c710502 0x6640ca85550336 0x1ae060881d0aae) (w 0xffa0cac95b0929 0x12c40ca419989ae 0x10ec04c84050086 0x10c43b4419b8162)) (q (w 0x662131c7e30eee 0x278420d841d0772 0x5943c341998016 0x1f6c65381988503) (w 0xae605b819a8333 0x10140218c6b0eb5 0x10742028043056e 0x66c15c81991376))) (q (q (w 0x58c3ce41998876 0xee453f42b78fa6 0x1f6c0b187a485f3 0x106c202804305f2) (w 0x66c24f81990572 0x66c24f89fd0876 0xae646b819a8333 0x2904023859d0f1d)) (q (w 0x222c53781a70a16 0x1f434542f980ee 0x176454580250522 0x208453b865f0ed6) (w 0x1cfc3f488130062 0x1f629687210a16 0x215a148ca0d0b35 0x1e3c081862709fa)))) (q (q (q (w 0x9c413782911082 0x1dac2ec85530312 0x142c39f8d130e02 0x1eb2148c52d0e42) (w 0x14ec44843278986 0x94148827f064e 0x26405b8d650cbe 0xb746108d130e02)) (q (w 0x107403e84050086 0x101402182f90832 0x134424f843b0132 0xf441b783930772) (w 0xae40048c2108aa 0xab4060819905ba 0x127c1de806b0336 0x1f6035819b08aa))) (q (q (w 0x9bc0f184590fa5 0x1cfc39085d90b36 0x1f84285852d1322 0x308403e87d10fc6) (w 0xae41dc84e10012 0x101402182ad05ba 0x6640cd80c10876 0xa4665381ac80fb)) (q (w 0x1e3a15cc49f13e5 0x1e043c4877904a6 0x19e43c342f98efe 0x66415c436b8efe) (w 0x117203ec19b00fa 0x6520ccc36907a2 0x26420280430d6e 0x1f405e80b10876)))))))) (q (q (q (q (q (q (q (w 0x278a03ec07d015e 0x131c470419584de 0x34d20cdc06b093a 0xc40d382c704de) (w 0x14c4317888b0686 0x55215cc50b1272 0x1f843e887d3034e 0x55628589390572)) (q (w 0x350215cc30b0029 0xa7c1d383730062 0xd0e035836e8617 0x23621b6c06b1141) (w 0x1ac470436f80d6 0xe9603583a4874f 0x22120cec06b0339 0x1ac28343bd80d6))) (q (q (w 0xf1603583e08783 0x84a1e8c06b17f5 0x1ac504421380d6 0xf86035898e87b7) (w 0x116a210c06b1855 0x1ac60e445580d6 0x11ae035849a88b7 0x137224dc06b17cd)) (q (w 0x1ac222449d80d6 0x127e0358d22888b 0x246a263c06b11d1 0x1ac49644d780d6) (w 0x1386035874e89bb 0x54a27bc06b18dd 0x1ac1cf415380d6 0x141e03585de873f)))) (q (q (q (w 0x4da035c06b03b5 0x28c08041db811a 0x165c29c82b08203 0x1fc37484528a27) (w 0xde44a1849308ca 0x32a03fc65f004a 0x32e1f380c90742 0x14e42f38265050d)) (q (w 0x240469085190626 0x43c116870f0fc6 0x230c62587d30652 0x92412c825d04ae) (w 0x14e45f987e0850f 0x273c2cb85770af2 0x344c39687e3136e 0x78c087852d0e42))) (q (q (w 0x28444e58c4b0486 0x83408c849c8743 0x1ec40c7832f0212 0x16142818ca71a3a) (w 0x1da438781bd0b06 0x1f543ee810f0f9a 0xe8414481930fc6 0x11d2087c5b70fae)) (q (w 0x2862197c71b00fa 0xd0a1d0c35b06ba 0xd7413944539216 0x12c44af427386b6) (w 0x1eec28181f888eb 0x5dc0b988390f3e 0x145e1ad89a50376 0x152e1ae835713e9))))) (q (q (q (q (w 0xe2c1a882730599 0x2a3c41f8841065e 0x14cc52087250a96 0xcfc1ae83590a16) (w 0xd6c1ab847484e7 0x1ffc1398839067e 0xd5c47c887e84e7 0x9cc41b833f06b2)) (q (w 0x9d41d042738ffe 0xd46166820284eb 0xb34197840f09ad 0x142c52086f486b7) (w 0x20fc1d0c35d06ae 0x9d2207c4050086 0x4c1d042758026 0x260a1d0c825107e))) (q (q (w 0x21f40cf85bd11da 0x1b8439285610ace 0xd5c28585331482 0x20fc139835d06b2) (w 0x103e1d0840f106e 0x9cc15785170065 0xe861d0840f055f 0xabe00982af1049)) (q (w 0x1c94547440f8a62 0x14dc23ac8410a66 0xe84157835d06b2 0x9d441244d784e6) (w 0x21fc41b427589ae 0xb34696827289af 0xd5c26b83a104ea 0x11d420786e306b2)))) (q (q (q (w 0x9ce157835d06b2 0x9d616683b508a1 0x9ce13980c11025 0xabe19783bd1295) (w 0x139a1abc45d0749 0xc640ce4359821a 0xd760fe8cf11442 0xdca1a2c3d70689)) (q (w 0x30401843a18986 0x7042eb43a18742 0xc7401882a105be 0x179c2e989510182) (w 0xe843ce87a50f2e 0x9cc68987470eb2 0xe864bc80b08383 0xe96251847f1171))) (q (q (w 0x20443ce8a1b1061 0x4b2207c0130086 0xe1c24a41838306 0xe2c36080b088bb) (w 0xe141e2447586e2 0x2641ed43858722 0xb4c17543c58162 0x9407a8b3085a7)) (q (w 0x173c32f8493095e 0x162223fc273088e 0xcfc3cd429f853e 0x10a26bc6150f32) (w 0x140c63f404b8096 0x135c02587fb0f6a 0x10144cf817302ba 0x15d40bc8c9f0086)))))) (q (q (q (q (q (w 0x202025c0c10df2 0x310a28bc04b0376 0x25e229bc0c10d22 0xb843c2854b82ba) (w 0x1e742128d550bce 0x145c4088c430a6e 0x145e06080430026 0x204404083fd0105)) (q (w 0x20406680130182 0x10c202845e8107 0x145c04080830216 0x20c040810b06ba) (w 0x13044d4404b8096 0x322405184b31276 0x267c025837d0112 0x5740bc817702e6))) (q (q (w 0x20405880830066 0x30402184050a2e 0x22464481668097 0xc04544408186fa) (w 0x20e0858c7b12da 0x15c42b983710102 0x10144cf817302ee 0x6ec05881790086)) (q (w 0x304019804b076a 0x15a45ae4089837e 0x59c041874282cf 0x10c20283b50112) (w 0xe6c38340838096 0x15dc04185491352 0x57402583b50112 0x10c202899f02ee)))) (q (q (q (w 0x6ec058803302f2 0x42c63d40838182 0x140c0fc88630876 0x207c3e387ab0022) (w 0x5dc021840506f2 0x6ec058803302e6 0x1dba008c0830182 0x1adc021827f12c6)) (q (w 0x2040858c7b0876 0x5cc0bb815d0022 0x5e40218405133e 0x3040dd80b10066) (w 0x4f404181530106 0x8c3fd40118182 0x8dc2bc84c31436 0x10c64f84d702ba))) (q (q (w 0x30401986f902f2 0x2dcc64f40238022 0x4437c81790086 0x20619f80c10066) (w 0x20e1d4800d09e9 0xc9431a8597101a 0x28c4642861303c6 0x160c14f896d0a06)) (q (w 0x274c17086030aee 0x2043fd87b50fce 0x26ac4b288991526 0x9fc38087030e0a) (w 0x267c011855d0986 0x1be426b817902e6 0x1014019815d0022 0x9cc02580c10086))))) (q (q (q (q (w 0x8e1668b5c8023 0x304008804b0bde 0x30400885ef0b9a 0x2c411788ee8067) (w 0x1e7404c80bd05c2 0x20c4408890702b2 0x4462180130066 0x5dc20740138182)) (q (w 0x310c019801302ba 0x1fd2008c0c10022 0x4e0c2818b19fa 0x276a019c0111381) (w 0x4417780c3084e 0x12e0088a788087 0x74a040c0110eb5 0x1264211804f0d56))) (q (q (w 0x22600882730eb6 0x14940e9839702bd 0x1dc209ec2730022 0x2574096415384e6) (w 0x29fa0afc0110586 0x4445e41678022 0xcc40fd82aa83f3 0x440ba80be845f)) (q (w 0xb1c312834882eb 0x4413980ab0d46 0xa7e00888f0846f 0x90612088c706a9) (w 0x402198c0110931 0x140219fc011034e 0x4411d43498022 0x4b6008812c8477)))) (q (q (q (w 0xb12161c0110585 0x4416042c58022 0xb1e00882c68583 0x133a1aec01114e9) (w 0x4426c437d8022 0xed60088d128737 0x14221fec0111681 0x44285440f8022)) (q (w 0x1266008852c884f 0x14ca260c0110a61 0x4453e44cf8022 0x1366139861e89af) (w 0x1892000c2730001 0x9cc31344f584e6 0x142613986ba8a03 0x1b1a285c27312cd))) (q (q (w 0x9cc330451784e6 0x14b613986188a4b 0x14d2298c2730c39 0x4432f453384e6) (w 0x14de1398b2c8a6b 0x1da2a4c0111339 0x9cc5d840778022 0x155e1398a308aab)) (q (w 0x1d8214cc2730531 0x9cc0f845598022 0x876008821c83e3 0x1ca22adc2730db1) (w 0x443e745618022 0x7d600881f48ad3 0x347225ac2730969 0x44414456b84e6))))))) (q (q (q (q (q (q (w 0x441398be88aeb 0x166e00885d28b13 0x1c3a2d0c27311f9 0x9cc34345bd8022) (w 0x172e13988448b83 0x14ba2e6c2730d55 0x9cc0d8452f84e6 0x169600885a48363)) (q (w 0x229a2e9c2730c91 0x9cc27e45d78022 0x40e139810289fb 0x22a211ac0110469) (w 0x9cc13b45df8022 0x17be00888b484ef 0x1b3a0d6c0110359 0x4444e45f38022))) (q (q (w 0x17ee00888c88beb 0x234214ec0110539 0x4446a46018022 0x48e00881228c07) (w 0x68a0dec0110379 0x4409241a38022 0x18160088912824b 0x2542039c01100e5)) (q (w 0x444a1460b8022 0x1866139892e8c2b 0x132a30ec0110de1 0x4449e44cb8022) (w 0x188e00889dc8c3f 0x123a05fc011017d 0x9cc362448f8022 0xbbe00882ee8c4b)))) (q (q (q (w 0x1202061c0110185 0x4411244818022 0x189e0088782844b 0x12f2316c011142d) (w 0x4450244bd84e6 0x18d60088a668c67 0x26e231bc01113dd 0x445f2463f84e6)) (q (w 0x19260088a548c8f 0x2ad216ac01105a9 0x4454e464d8022 0x44139828c8cab) (w 0x196e139868a851b 0x21613980110109 0x47203dc01100f5 0x44129411d8022))) (q (q (w 0x440b7425384e6 0x9ee008827a82df 0xa820e9c27303a5 0x462150c2730022) (w 0x9cc10a41198022 0x98e0088262842b 0x3ba0aac01102a9 0x441b240ef8022)) (q (w 0x143e008850e86cb 0x170a148c0110521 0x4424945c38022 0x16a600885a88927) (w 0x2d232ec011123d 0x442c340b58022 0x164600885908b0f 0x17722edc0110bb5))))) (q (q (q (q (w 0x441b145dd8022 0xdce008837286c7 0xbe2243c011090d 0x4408042f98022) (w 0x9cc008807e8203 0x32e13980ca80ff 0x60a0e0c0110381 0x442e741838022)) (q (w 0xede00883b684e7 0x2c22008c01108fd 0x39c29a43f987f2 0xd24147839a88ff) (w 0xae615c8c5c851f 0x8ba2e7c1bb02a1 0x10742de422f832e 0x198642b877c8cbf))) (q (q (w 0x1f8217cc2f90eed 0x28fa331c777146a 0x19963f184391186 0x1ec2334c41d0ac1) (w 0xc84328466d8c3e 0x1dc5ee87b71022 0x19ee02785008cf3 0x142a340c2ad09c9)) (q (w 0x15fc17246858a5a 0x17bc4ea898a85cb 0x262c4fd82c48aff 0xeec24b83710132) (w 0x7c610581f08777 0xe1a105c6830c31 0x171a343c39507ce 0xed42eb872d0abe)))) (q (q (q (w 0x1ce03981028abf 0x3e40654689804a 0x24dc096829704fe 0x27c0b186450c5e) (w 0x1a2e17087a08197 0x1a363d284f307f9 0x2ffa353c52d0c41 0x1aae12e8d6519b2)) (q (w 0x2c41aa82d706c9 0x35946a480bb0666 0x2f840df8159138a 0x5741228a110f3a) (w 0x10ec1e088d28d5b 0xcd41998d528d63 0x1ad616684848d67 0x25d235dc699081d))) (q (q (w 0x149c09246bd81ce 0x24e0a481450126 0x526170809f02bd 0x74a293c0e70245) (w 0x135443e83970a5a 0x182a26ac04f01ea 0x12e419846c589e6 0x142a367c50b0d8f)) (q (w 0x13c2e680890972 0x1b4669387d28113 0x1b6606083730061 0xe944e284290879) (w 0x2bf404c85591172 0xab415f828f04ca 0xe9620786990062 0xe94124810f0fa5)))))) (q (q (q (q (q (w 0x329c2e48caf01da 0x15544e284ed0c12 0x1cb431885e50bda 0x17d42f983fd0c9a) (w 0x1f5c1da840f0c66 0xc41708b530f9a 0x2d4c36c81630b6e 0x17d2076c0c102c6)) (q (w 0xb02087c9810986 0x152c07643a5834e 0xf6c2f787e081db 0x152c170816316a6) (w 0x10a6060803101da 0x30da21ecbf700ed 0x15dc4e282c5033e 0x103c2fa85ef0d32))) (q (q (w 0x58c5a984290132 0xc4076854b05c2 0x178c01840ed8182 0x26cc6a744298182) (w 0x77424c45598182 0x266c1aa879d0636 0x48a0eec7a504c2 0x2fb40a288ab08d2)) (q (w 0x14ac29484250856 0x15e4301856505ca 0x29041da8747034e 0x197c4be42e5884e) (w 0x1eac557835b0f5a 0x1e943d3848d05ca 0xd5412e80770492 0xc40ee8a4d0666)))) (q (q (q (w 0x57404387950182 0x3b46a48d650ab2 0xa9c14d82be83bb 0x2ee05d879c86b7) (w 0x176a295c0ed1aca 0x69c1728c9b0496 0x77c0ea8c370f56 0x1e5c3d3848d0386)) (q (w 0x77e16b80870f4a 0x271c172c43b0a4d 0xbdc0ef82f506b6 0x103c3a386990a56) (w 0xc43ca8077076a 0x1e9427981dd0182 0x27ca0efc0ed010e 0xa6c35682b10c82))) (q (q (w 0x9140ea82f5054e 0x21c06081df04ba 0x7560ee8d6501da 0xa941ad82e50271) (w 0x48c0738d0483bf 0x2bf421d830d012a 0x5434684a903be 0x35240ae81d50f42)) (q (w 0x1e9427981dd1aca 0x2ea04ac0ed010e 0x35240768095065a 0x13cc09440959aca) (w 0xcb43ce80fb04de 0x142440b40bb8636 0x9a425f84b91936 0xdf43a3873f0b6a))))) (q (q (q (q (w 0x109c36282a104f6 0x13cc2f381ad076a 0x2543cb87a705ae 0x30401880870f4a) (w 0x35242ac8a4d0386 0x9841aa8d6501da 0x35942ac815d149a 0x35243ca80950176)) (q (w 0xc407680870f4a 0x16d435741c38182 0xa842cd86c505be 0x4543cb87a709e6) (w 0x10a406080311a92 0x5741aa825d00ee 0x35243ca80bb1aca 0x1da05dc0c10062))) (q (q (w 0x1e5c15041d5886e 0x25414480bb05ae 0x3b40e180870f4a 0x154c31040878a96) (w 0x7940f585d50a5a 0x274404ac18704de 0x7940f5852e8177 0x103c31883030ca2)) (q (w 0x70e29886ca81db 0x36a0eec2a9183d 0x7c17980b705c6 0x57404382610ffa) (w 0x3545e584dc83bf 0x3624134c355143a 0x77c0ae808709e6 0x10a403b427b89da)))) (q (q (q (w 0x21c178819c8537 0x5741aa81df148a 0x11f424042a5810e 0x1392153c43b04de) (w 0x30ec22882a70ba2 0xc6c199833519a6 0xc4276827b054a 0x114213dc1df0182)) (q (w 0xccc19a8cd30b36 0x9ec0ef80c10636 0x12042548b34854b 0x9bc2f383490736) (w 0xc466984511876 0xbc416b81df0182 0x21c0ae82a506aa 0xa960ae8087148a))) (q (q (w 0xd0c263803b1361 0x12940bd84790572 0x29420bdca1d0946 0x5ec1b680d9077a) (w 0x131c03740d9943a 0x128c13481330572 0x36404780d701aa 0x57404380b706aa)) (q (w 0x9bc094406f854a 0x30ec66983cf01f6 0xcd46558d8907a6 0xa94037831b0666) (w 0x77c060803104f6 0xbc4522819c80df 0x574043806f06ea 0x97c0ce406f83be))))))))) (q (q (q (q (q (q (q (q (w 0x23405b8ad481ab 0x77c0ae80d505e2 0x8f2037c08700de 0x58462540d58876) (w 0xb3c34f40d9850a 0x1bc04b412986fa 0x32b43f1413382c2 0x31143688321016a)) (q (w 0xeea0bdc7b10a06 0x10cc2f787db0952 0x99435d82c083bf 0x77c3e981fb0626) (w 0x8f665787e1034e 0xa84134c3230b35 0x27dc521427b8a06 0x1c4c0d3853f0fc2))) (q (q (w 0x1c9448c86290bb6 0x1cb43eb83210d32 0x2d420784cf0bda 0x26dc0d683b5037a) (w 0x1dc13d823d0b5e 0xb5c102850302f6 0xc43d887cd0fba 0x4cc12f83550182)) (q (w 0x21c3fe80d902ba 0x69c0ef413380de 0xc8405a84890fc2 0x5ee3e6850304f6) (w 0x69c2bf80990589 0x8162f38c5083bf 0x2d429c85a30fc5 0xafa102c26f040a)))) (q (q (q (w 0x184415685e507a6 0xed421987590fb6 0x140c102823d8636 0xcac10c82270da2) (w 0x4cc18d80c10062 0xcda102c06f0f62 0x4cc0378205035e 0x8160b080968267)) (q (w 0x182a099c06f0266 0x10b429b42278a06 0x17ac0bd860305be 0x122430986110fc2) (w 0xed405a80ef0eb2 0x1dc28183210f9a 0x8f41aa824904ba 0x5743e9850301de))) (q (q (w 0xbc414480c10062 0x1bc04b80870266 0x3be037809702c2 0x78c65788010fc1) (w 0x65c13e8519121e 0x17c20bdc0770652 0x1c4c33781f50566 0xc9416f8d190c42)) (q (w 0x179c2cd82a1168a 0x1d6433f873f02f6 0x140c1da840f084e 0x30401887dd0f9a) (w 0x25c12482f70512 0xca41aa825d00ee 0x4cc17880ef02ba 0x1752077c06f010e))))) (q (q (q (q (w 0x3ba099c64b0fde 0x1be037809702c2 0x3be1ed819b065d 0xbc41998d3706a9) (w 0x574043806f0e8a 0xae400384a682f7 0xf4406d839f0782 0x1e3a0cdc0b7047e)) (q (w 0xa1c2de81f582ca 0xd5412482f712d6 0x296c05b83d1133e 0x66c606813f0806) (w 0x21c04682f102f6 0x1d14199815d032e 0xd34114423d80de 0x8f408989e509b6))) (q (q (w 0x4fc002873714b6 0x66c06d858b0272 0xccc0bd80b7047e 0x64c0cb82f1011a) (w 0x1bc3a2808702ba 0x5ee10d8242800b 0x2dc26e801b0339 0x1e00384a48037)) (q (w 0x6c01e836d01ba 0x21c0ae813f016e 0xf6002806f0e8a 0x1d1401e83350035) (w 0x574043800500de 0x132405b8c5e807b 0x1d14043815d0782 0x26da06ec03d00de)))) (q (q (q (w 0x182c11785bd03ea 0x13b43a28015133e 0x12941de89ba8327 0x64c0cdc0b7071a) (w 0x92411081370226 0x6c19a80dd0182 0x1d1401e815d000a 0x1e32089c08700de)) (q (w 0x2ddc50a8c9b02ca 0xff41da84a90e8e 0xb5c276899f0c4e 0x3740cd80150bce) (w 0x44c1aa80b7007a 0x1d14002801b066a 0x6e037808702ba 0xf6653816517a5))) (q (q (w 0xdaa06ec0b7010d 0x38a089c16517a6 0x374043815d000e 0x1bc1c689c8800f) (w 0xe9c4e4413780ee 0x1dc003808f026e 0xcd40ae835504ae 0x1d14002801b033a)) (q (w 0x63a002c08700de 0xf444e440078ad6 0x30fa037c06f01ba 0x1bc09bc07704b2) (w 0x1bc03b4005800a 0x34002834f048a 0x1406b80dd094a 0x21c49880870036)))))) (q (q (q (q (q (w 0x12a4197400582ba 0x1f4c52487e28037 0x21e0b8897880df 0x35e252845b094d) (w 0x63c294820d0c25 0x155c28485c50b8e 0x181206ec5eb0c0e 0x17f406e842d0d86)) (q (w 0x1cb43a382df05b6 0x12641da85f512ca 0xe3c5fe40dd8962 0x249c5614171935e) (w 0x64e0ae83350666 0xafc4328d170755 0xebc1a1847709ca 0x1405883d300d2))) (q (q (w 0x20cc18d80c11042 0xccc5618261065a 0xec0728995066a 0x64c09a81310256) (w 0xcd456182f3003e 0x213a00fc15d0666 0x1f8c02880698832 0x1bcc2178371015e)) (q (w 0x36c26084a90132 0x17c02e80771976 0xbc4046835504ba 0x2c40ae80391586) (w 0xe600f87fd000a 0x141a02ec0d315a9 0xef402e405f9a9e 0x2b0c046813f00be)))) (q (q (q (w 0x7c3fe815d1a9e 0x57452240398072 0xe41788ac304be 0x19a00fc01f0ffa) (w 0x100420e8aeb0006 0x88c0ae8ab31a2e 0x130449b81630fc6 0xe002801f0f5a)) (q (w 0xff420e8415109d 0x24dc1118d170802 0x13043798a1306e2 0x1405880c11042) (w 0xec0ae8ab307ba 0x1eb40b187e30006 0x336468b4003803e 0x130449b84310802))) (q (q (w 0xc3c781650fc6 0xe00280b10962 0x1e3c0b48aa70f59 0xc3e485af02d6) (w 0xc21880808007 0x216a00fcaa70f1e 0x1f40ac40398962 0x17e348803880bb)) (q (w 0x16842da8d190bfd 0xcf425f85c5090e 0x19e001886d0fee 0x48a00fc05f003d) (w 0x2bf202fc535166a 0x9bc24c873d06ee 0x34e06088211066 0x39621d86950931))))) (q (q (q (q (w 0xfa401687170799 0x59c02f84bf0972 0x179c0fc865d0c1a 0x99405488651a2e) (w 0x21b457e843b01ca 0x1c0400f87e30006 0x34e06983b50eb2 0x1554072c2df0bfd)) (q (w 0x27e425f84b9025e 0xc3fb85e70bf6 0x9a41da87590e8e 0x208406987c90a06) (w 0x180442740d38182 0xb74001888f025f 0x15a2098c0d30952 0x12a409888750bce))) (q (q (w 0x42434040d381a6 0x13b468b87c908a2 0x4c600183310bf6 0x295c21280670e2d) (w 0x12e428586770a82 0x21b40988607097e 0x151424688210006 0x1d1c3968701067a)) (q (w 0x21d42138a41076a 0x4ba033c0d30182 0x2dc24b8a9b0952 0x19c0698003055a) (w 0x1354044853481a7 0x12fc2b086e309e2 0x213c30084250982 0x4be001886d0fee)))) (q (q (q (w 0x19c069886501de 0x7c3f180c11042 0x34e1b889f280cf 0x18ac3808959085e) (w 0x216c05588650006 0x1f8c060882100ce 0x19c42d84b1003e 0x345c212856081df)) (q (w 0x3be00180ef109e 0x1ae432787010825 0x4d61da87588263 0xb6c5ec831f0d4d) (w 0x3cc07b813505be 0x19c42d88330262 0x304410801f0fc6 0x4c63fb886d0006))) (q (q (w 0x1a8c34b89370825 0x20cc13780030262 0x7c3f180c11042 0xe1a098c06710b6) (w 0xe209ac27f072a 0x1074034403980ce 0x10bc13f83710816 0x194c32789570e02)) (q (w 0x4d421740698006 0x130437989370a42 0xe403486b901ee 0x19c42d80ab0006) (w 0x21b43fb801f0fc6 0x13fc06088211066 0x13b420940398262 0xcb4084818d0263))))))) (q (q (q (q (q (q (w 0x216c060800302fa 0x4d6077803900ce 0x1c0409a80c70f91 0x216c00186b90c9e) (w 0x7c3f180c11042 0x12c4198413580ce 0x19c42d800302cf 0x5f4196818c8327)) (q (w 0x64c27685030f92 0x30401c813501ce 0x80412c87308073 0xc5c09d821b1586) (w 0x2a4196810904fa 0x9641aa413582fa 0x95c0bd419385e6 0x5ee0be81931586))) (q (q (w 0x16840c9c2990a69 0x213c0cc83430726 0x1dc02884e509ce 0x4ec046808f02f6) (w 0xc43687f70272 0x2084033885b0156 0x5f400f87e30182 0x140c3e481351066)) (q (w 0x4e6077803909da 0x12a414c80690d71 0x741c980e30b42 0xcec03e81990686) (w 0x14427284e7109e 0xc43687f700ee 0x76276885b0156 0x9145de83d3079d)))) (q (q (q (w 0x2b0c179801d04b2 0x208409c83350666 0x19c00f87e30182 0x1f2409a883302fa) (w 0x3bc01c84ed0a06 0x216c055800308fe 0x1f8c060882100ce 0x39c311401d803e)) (q (w 0x1c3432b86b90073 0x74001829701de 0x1f8c06088210156 0x12c4033885b003e) (w 0xb1a00ec06710b6 0x7e207869911b6 0x21d2033c01d064d 0x18042f7884f086e))) (q (q (w 0x1eb417080670006 0x19e0608821003a 0xf32034c00303f1 0x130c03440ef81f2) (w 0xa5a034c01d0f5a 0x226438089d30c12 0x174c329864f0306 0xb840af8341025a)) (q (w 0x18ca09ac09f0986 0x1eb406088210986 0xed43214139803a 0x6c431e808b0192) (w 0x130c17080030fee 0x1eb40608821013e 0x17b42f580f3003a 0x19c03b81350272))))) (q (q (q (q (w 0x30441087e310da 0x19e001801d0f5a 0x94322862f00e5 0x9940a482c30d2e) (w 0x27c03388330152 0xb8400187f70fc6 0x1eb426180c11042 0x1a443287c9003a)) (q (w 0x1f24034886519b2 0x130c00185fa80cf 0x7600e87ad00ce 0x14d2033c24500ed) (w 0xb430e406981ea 0x9bc163402b8056 0x72c0e3823a805b 0x29c248853280e7))) (q (q (w 0x3261fd80768117 0x1da09ac1f700ed 0x2d7403b41399442 0x57e146837c8293) (w 0xe5401283e708b9 0x2fc29a83310de6 0x1fc442f80810982 0x1fb434340bf84e6)) (q (w 0x5d419880811092 0x1bcc24a8535004a 0x1304379842f0982 0x1f5c2a487da82f7) (w 0xcc20c1c7d90fc2 0x1b94285419989da 0x1a0c27d84230c2e 0xcc404089570dc2)))) (q (q (q (w 0x211a0cdc427099e 0x2a3a0d8c2730dae 0x13c29841c7881a 0xb1c16f81ab0cce) (w 0x103c34c826f0d3e 0xb6055802c83eb 0x7de415874103f1 0x215a110c4b103f1)) (q (w 0x88e296862503a6 0x1c5a114c6011099 0x202105c08b0416 0x25841b1422f885a) (w 0x8f63a085a88477 0x95e25884cd0f0d 0x2052134c57901b9 0x5ea13dc0ab060e))) (q (q (w 0x99406a417b8962 0x22c30c42858926 0xa1e28087128117 0x90c03b428d8a82) (w 0x158420482ea8543 0x204426f8088854b 0x130449b8905105a 0xa9627982a48113)) (q (w 0x135a153c4b90a2d 0x20cc209851508e2 0x2414279862b105a 0x195207ac0fb01ea) (w 0x2c2154c7190812 0x1d04315401b8036 0x12a419787408563 0x11d4481836e8567)))))) (q (q (q (q (q (w 0x107c27f83fe8573 0x7cc27a8672857f 0x1764143853c859f 0x163427684e50876) (w 0xa6415f861885c7 0x5d41da85350e02 0xbae19d86b485cb 0xbd62a78551152d)) (q (w 0xc0e21d84b10a41 0x137c28b84b90c7d 0x7242ee430d857e 0x19ac68c85ff1866) (w 0x179c4b78215061a 0x39c34041c984de 0xc86198853509da 0x2c2191c41d13c1))) (q (q (w 0x1794289432588d6 0xc9e0f4896f0b62 0x12c401cc0390a69 0x140219ac0ab0667) (w 0x2c219bc193014a 0x1a04058433d866a 0x29c1f18b5a8683 0xa92053c125153e)) (q (w 0xa9626086fd01f6 0xd260f485b10b2d 0x13b417d837709c9 0x39c2f3860b0c1e) (w 0x109426a871685f7 0x10ec05080b086b7 0x26405583248143 0x1eac2a3806a864b)))) (q (q (q (w 0x207c3c6809f0286 0x12a4230436b8132 0x12c446f437791be 0xe365f786fe870f) (w 0x13cc0fc84a900bd 0x4b407382788727 0xb4e169860484f3 0x209a1cac65d1055)) (q (w 0x13c296439f884a 0x15841e1813d00f6 0x209c1cf88330102 0x139a09ec82d0fd6) (w 0x82c30043a795a6 0x20c41cf837900fe 0x1b8c1da8701105a 0x109c52080130982))) (q (q (w 0x62c28687f68027 0xafc045407f830e 0x1fa41b18cb705ca 0x1c0440a881b1022) (w 0x22e26086e3076a 0x3c642780f10f79 0x82e13f862b0ce9 0xed40c987010619)) (q (w 0x211c472885f0fe2 0x1c0407a427f91ca 0x209c1c283b50a6a 0xcda07ac27f1056) (w 0x1fc442f830d009e 0x9fe1da8701054a 0x9fc4238a0b0725 0x22441343378282))))) (q (q (q (q (w 0xcdc1d5c7eb1056 0x211a07ac0c101ea 0x23943f8885f05ca 0x1d040ba882685cb) (w 0x3d405880ab05ca 0x2054152881081eb 0x30407a82a59032 0x3cc3f881f481eb)) (q (w 0x14d447284831416 0xb96260862f0282 0x211a19bc0fb0725 0x2ac058833704fe) (w 0x3d607a855d05ca 0x1a429681d30d9d 0x137c482804f0112 0x20b43f5882b104e))) (q (q (w 0x3041da870101ea 0x22406082a48113 0x7cc3c481c88113 0x1364121867104ba) (w 0x61c0f18209004e 0x1c0405289750af6 0x24e439787590e8e 0x15740a58077084e)) (q (w 0xc3207ac0510092 0x1fac41681c98cf6 0x3d405283b50e02 0xb1c0c281f481eb) (w 0x14d4028893901e6 0x74e2ae826f084e 0x7ce13885010619 0x974122819f058e)))) (q (q (q (w 0x13c02480770efe 0x109c02887011272 0x74c3f5882d076a 0x1d742ea40f581ea) (w 0x1cfc413826f09de 0x7ac14341d3884e 0x8542e085d50a7a 0x9bc3f6884909de)) (q (w 0x1dc0f5c4270e7e 0x2ac05280b103a6 0x74e07a88270aba 0x14c433381eb0355) (w 0xb1c01280f305be 0x24e40e985350736 0x209c3f6826f084e 0xcc207ac55d01ea))) (q (q (w 0x146c05841ab9aae 0x22407a80990156 0xab413a8c7a83a7 0x12c40ba41eb8182) (w 0x14d407381eb0162 0x74c07a829f0112 0x12a4282844482eb 0xab4190868114e6)) (q (w 0x39c53d83330162 0x74c0ba81410a6a 0x2dda07ac08901ea 0x8ec04c80c100c2) (w 0xc320bac0f50182 0xed438081750326 0x1fa4408881b102a 0x8ea0bac0c101ea)))))))) (q (q (q (q (q (q (w 0x22407a817503ce 0x107404040898182 0xe2c25480f58832 0x12c405f4175865e) (w 0x11d407a41938162 0x74e457827881eb 0x1eda0f5ca5f0095 0x7ac04441f5818e)) (q (w 0xccc52542758162 0x17d213cc0b10a6a 0x9d2143c19f06fe 0x31d2044c08902ea) (w 0x7b425b861d0a02 0x74a0bac4990e42 0x74e1eb838d0962 0x115213ac09916ed))) (q (q (w 0x10444e94147828e 0xa7e3d285e705c2 0x251407842a59406 0x2c4a078c9650dee) (w 0x24e416e802d033e 0xc400280b1084e 0x372172c0c10112 0x1fac1598475176e)) (q (w 0x1405882e5105a 0xb7406080890062 0x20ac159827285cb 0x28cc04a86bc84e7) (w 0x68421d844b052a 0x1cfc01685d90baa 0x9bc213839b1272 0x11d44fe40958156)))) (q (q (q (w 0x2c404a80310566 0x80c29c8031000a 0xb9403b80890182 0x9cc2148088812b) (w 0x2c406080310156 0x1dc04a8089000a 0xf5c58f4095886e 0x772139c2dd0343)) (q (w 0xc40558141028a 0x22400280b10182 0x14e43b641dd812a 0x67c1208259199a) (w 0x1cfc31882d7005a 0x109c207839b1272 0xc4055815d04de 0xa5600280b10182))) (q (q (w 0x209c3a085e702bd 0x1414a882d0fd6 0x25406080890062 0x138204ac1dd00ee) (w 0xd520afc4e50676 0x1945e5812b09ba 0x2a3c291412b802e 0x126439086b7051e)) (q (w 0x4ac1a5806283bb 0x14e44d781dd011e 0x139427184850772 0xd44270833b0a0a) (w 0x2c404a80ab02ba 0x3040448031000a 0x8140444063886e 0xd4402382f8811f))))) (q (q (q (q (w 0x18c21b814100ee 0x3040448031011e 0xf9430c4063812a 0x106c65284750aa2) (w 0x5d438883b90a7e 0x62413685cb0a02 0x1264390855d0172 0xb5c351408f809a)) (q (w 0xa0607d828083bb 0xee43b383df08ad 0x2c408987190892 0x23a089c58d000a) (w 0x140588003028a 0x12c415c408f8062 0x1de40894295859a 0x13414a80470f0e))) (q (q (w 0x130437e808f028a 0x2c4060803100ee 0x101404a8089000a 0x15b4142408f80c6) (w 0x67c4f982c706e2 0x109c49c825d048a 0x12c423a81d08227 0x59408987870caa)) (q (w 0x2c406080310156 0x2540478089000a 0xb34696406380c6 0x18e04a808f00c6) (w 0x14403f884904a5 0xc403b80630006 0x38a047c0c10112 0x67c16282d70012)))) (q (q (q (w 0x11541a1890b0042 0x1e845ed82cd07aa 0x50402889c902c6 0xb3403b80ab02ba) (w 0x1405884271272 0x18c04482eb0062 0x860608095011e 0xb3438c83b917b5)) (q (w 0x14442384c10dfa 0x1dc0318089028a 0x860108095011e 0xb1c16b819f0481) (w 0x18c421389390736 0x267c51f408f881e 0x2ac2089c24904ba 0xb14182816385ae))) (q (q (w 0x914121819f03c6 0x109c49c80ab02ba 0x14058840f0c62 0x5140e8c0c10062) (w 0xc1da872d0226 0x8c01080630112 0x1382010c0950042 0x16f2011c15f0a0a)) (q (w 0x26bc095841d0492 0x57460f88330046 0x50415b86d1012a 0x1dc01081650efe) (w 0x10ec14740238112 0x37429085f900c7 0x1fac41680ab0e82 0x1405884c10de6)))))) (q (q (q (q (q (w 0x2542d584f30aea 0x30404480310042 0x8441980231056 0x44e16b839a8047) (w 0x1ad421d87410a41 0x30401884c10de6 0x8404480050162 0x301a011c0950046)) (q (w 0x5943bf802304ba 0x1432010c0890042 0x8e53b882117ba 0x6140d388690429) (w 0x8c13785bf0cfa 0x30401084271272 0x1445a84023803a 0x26fc33e40898cfa))) (q (q (w 0x126c21a8382812b 0x14d409583f082bf 0x3040bf815f01ce 0x32e433c412b8282) (w 0x157c1dc82490256 0x22c2d58d090b32 0x1c8401184510162 0x11c3be881f0932)) (q (w 0x151403b801d03da 0x94a095c0c10042 0x92c297421590d2 0xcd40954241849a) (w 0x1dc01184510162 0x4ae01080c10a8a 0x69c1248cef0589 0xc6c10a824d9506)))) (q (q (q (w 0x51405c8a490312 0x103c33f84271272 0xa16060803102ba 0x5d44c9835f0795) (w 0x93437386d30d96 0xc6c00084d90a62 0x2924026818904da 0x2ac0a280510172)) (q (w 0x19fc095815d0062 0x109c20786f31272 0x134422880b10982 0x7401085450182) (w 0x2c2011c0770046 0x4ae40c848f0726 0x30401181759496 0x1fc442f8252852b))) (q (q (w 0x15342b1425381f6 0x290410a82410a9e 0x7b42eb8189084e 0x14d405c82bd009a) (w 0x74010829504a6 0xa12011c02300ee 0x1405880310156 0x8406080770046)) (q (w 0x10ec2744023803a 0xbf41dc85d9146e 0x29dc2878a8f05fe 0x9e210ac0e7103e) (w 0x7410a84510296 0x109c39f83b50eb2 0x842a284990e42 0x2e9420d42158182))))) (q (q (q (w 0x20542bc8b2e84a7 0x2a3c0f183b904a6 0x8c00e8a770a1e 0xed439680c1103e) (w 0x94e01084990e42 0x2140e586a105cd 0x25845158365122e 0x94c22880b106ba)) (q (w 0x207c00e85ab042a 0xed43ac872d1036 0x3042a284c10c5e 0x5d606081750042) (w 0xed43ac85ab05f5 0x113a0e5c4270e7e 0x8562ec85d508d2 0x3040e584510679))) (q (q (w 0x840ba801d0a8a 0xbf449585988397 0x168428f85610e2e 0xed43ac87010daa) (w 0x16ac42f84990e42 0x1fc42d58aad0532 0x3ec07b81cb115a 0x841da872d003a)) (w 0x397 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,220454363217930),(1,15704342561),(2,1761313),(3,30226576909051202770370594),(8,2332729671694228797331117286088726),(9,38219483515742835910918055180680560671),(10,995415378846400626),(13,127007485272150),(14,1917034),(15,8633913992237719896086),(16,15503671327),(17,1053944579063504927),(21,58830448975883),(22,93695994163116321102151711),(24,12214255649),(25,57181517660198),(26,10671571089),(27,124259244064882),(28,8080070268882895757334),(30,981871589849800737),(32,13355924648408021327914),(33,529900602249921688370739273760),(34,127006882013353),(37,5839126560),(45,199018853261347),(46,116012369576095),(47,65289926773522866186215450),(48,119309226369078),(49,4206254011206477471766),(51,11812519982),(52,409845160357314579),(53,968390482010407057),(55,70729023347852956301246490),(56,1558295504352665629),(57,1360118426701742121),(58,927841582420713503),(59,1425454),(61,409868250168680467),(62,14161666199),(63,15703957539),(64,5906235424),(65,129208187412594),(66,224307083673632),(67,118208171581585),(68,6288116491816483679071804720406555),(69,62266542718651787011948575),(71,53199193144077861693833238),(73,12618090910408098717727),(74,51512250330671196533099955675296161819),(75,1277980),(77,196825936879654),(78,129207314800791),(80,1540348734465105945),(83,470969905621178990970224987485254044565527),(84,120409074057373),(86,14462634693044667080722),(88,1753174),(90,7181402172),(92,481917599077490714),(93,503637011892226689829007205183768970280970),(95,65890700316498841330507798),(96,183),(97,927827294809686048),(98,846816880043695580120248672326),(99,193519885221917),(100,12550774830),(101,8701401335480732963349955216662553),(102,1302681),(103,1540287703248658454),(104,1693416687648833561),(105,128657491877959),(106,124256760250451),(107,118211393142934),(108,6641602578040927518753),(110,3837373175126770860065),(112,837753103238774817),(114,1693417238545489961),(118,30225359365397192252915738),(119,17614299410440977953203345825040949275),(120,126039150698878878786109499),(122,8523328055558881411103),(128,1396163716931960857),(129,27202970916779489044348938),(135,5608458773932340879376),(137,101708516966422),(140,7718395964),(142,5301862429),(143,128654740144299),(144,8707921672960638042284),(145,50583642456090),(146,517964540790104090),(147,12765664862997775466522),(148,93699684065904603773206583),(149,65893172049582187274821658),(150,1288047087694594070),(151,8634004026299532107807),(152,193528878260256),(153,33800682136693030283989992985841264343405891518498),(154,102815948431406),(155,1384494),(156,102815948292142),(158,70729761343733737418129439),(161,129206509478033),(163,1058472920589451378),(164,15503999022),(166,846820507706706249576388157522),(167,13577839586020957044783),(168,119861197357215),(169,2028456387322359838346022978994186),(170,4665494006918778561878724394213398),(175,8080606260468861059217),(177,96767761162297),(179,6174728224),(182,12765664863547799822362),(183,517963988953686071),(184,1053969321029132433),(186,8633913928465978228767),(189,927789354141868054),(193,569518312424578215683681878046),(198,544750443698991235197847158899),(199,14905419600110310195234),(201,8043744249681688125462),(202,1666395089549090871),(204,14831779872),(205,282280555423367366275353853984),(206,12081004712),(208,129208120205519),(209,86446239720617418101612566),(212,129207314800841),(213,927827291051507744),(214,7785504860),(215,103916399476766),(216,846820508149536170096974290966),(218,6369444191570174390306302847287351),(219,85771571306524),(221,118210050777247),(222,7181402191),(224,8043618169238657400865),(225,179772432990218),(226,1058472919313989746),(227,1630361895557521479),(228,106389161830705173692145682),(229,8633913928464501825563),(231,69823436008529866393845783),(232,6494042076318359871514),(233,71032472508556702566834198),(234,15503843374),(236,711617125005131806),(237,56826191963904516446953612),(238,11437814539463432749087),(239,108210298805165559550238767),(240,1908873),(243,986406528108871734),(245,127007485255712),(248,4021651442138723008522),(249,7139692936920483950348054061907978),(250,12987327568791451648032),(251,981902378993664032),(252,6107627552),(257,8670987648569691291822),(258,10469253151),(259,129207784415402),(261,1585386929426989088),(263,120407194837025),(264,114360551874700),(265,14430101663),(266,916177787546131378791088799762),(270,517972787932479526),(271,842274296999182481),(272,6107619360),(273,58488060280825327434769931568890920970),(274,128658296668208),(275,7718404125),(276,1035941170838700064),(279,5906178080),(280,13577857559734784491536),(282,401447),(283,51509958094007308731010578846201298954),(285,117661570089014),(286,963883582437670944),(287,14430052505),(288,30225322453892447435350026),(294,51513710589879608631645259159558283286),(295,1035907085977919535),(298,1017933926738837618),(299,12987489691781168816160),(301,96218677321873),(305,1053929183887818782),(308,3800479686979351756833),(309,118211594281130),(313,1040456323190874227),(314,127008090284055),(315,4206118886174890352650),(317,4766908536861892264854642502131735),(318,102816485367922),(319,8043136232947211042847),(320,8043428966921513721883),(321,100067639189619),(323,1040440371479773223),(326,4206335084794386464778),(327,7748145969697802084374),(328,981871587970867230),(331,193520221224992),(332,1842004685469507611),(333,783689561040756767),(334,927827295346589784),(335,65892065497159136855908374),(336,11812552750),(337,229255355842634),(338,539796868861546427330301714463),(339,1837523629521862728),(340,1558295504688373786),(341,6936818044912748806259),(342,120410953375858),(343,1040453024387555530),(344,12987471700472470388768),(351,193519348719648),(352,1396146674501828646),(353,1396146674501828630),(354,1396146674501730326),(355,1396146124410372118),(356,13577839545336543887408),(357,14094090329),(358,129208120270962),(359,32038231518424479794610186),(360,8486430102296889712670),(361,104579721240475249228308506),(362,63228965781592),(366,15705333875),(369,503656953557594131321757556874410589306890),(372,856725236946700783730016108570),(374,1558296054712647706),(375,963856092365455392),(378,24696889423),(381,114861604440355864226258971),(384,124808731189362),(385,1540347076876361759),(387,581898014015761143379503005719),(388,32438948806682),(389,65893172468450491483480111),(396,102816485294234),(401,13892771921),(402,8080367521303252688919),(403,114861309107802550328320045),(407,127008090284239),(408,6174736416),(409,986336149297684502),(410,986336150841196575),(412,129207784276138),(413,120410819158130),(414,986405969829560351),(415,11437445244293988343833),(416,990912324880449622),(417,14228750536),(418,8670956121173276180594),(419,284756435391235138336973930506),(420,1630361895557357613),(422,15436898419),(427,8671010166018542305394),(428,8117553791813754798236),(429,58492806386959432269037645012521967643),(432,8670987648570161209459),(433,113261912195126),(434,6912925752),(435,1017933926604423282),(437,39050737862767529169753724794915971088),(438,119311441690777),(439,127008761249990),(441,63227824627737),(442,842274297200484505),(443,12987494234415069519904),(445,1468220762757857351),(446,7718240312),(450,129208120172658),(451,193519885606944),(452,34760011924706101771321366),(454,12987566294214371893280),(457,968323949811458074),(458,981886978717335584),(461,30790016974870),(463,113262180573242),(464,10738720854),(466,11437445227251558137903),(467,1058470171944501402),(468,1058473471284658290),(469,539804123671144435698635104279),(470,1720409),(472,1040434330005135475),(473,8634112156672665083962),(474,413),(475,522480784801194034),(480,121510733349021),(482,127007485247511),(483,202317052379184),(486,262473514573395310948597170186),(487,124256894992498),(488,14430101654),(496,120410416431258),(501,409871550515511325),(502,1630361895557636173),(503,986391685037899933),(504,963870386419859479),(505,1558296054712647754),(506,129207784546474),(507,11879571606),(508,995408228329332872),(510,6174736463),(512,193520221225040),(519,432),(521,193520221216800),(528,12081045679),(531,420),(532,517946395895013407),(540,711647909250457630),(542,11141259310),(543,927825092095434830),(545,8670987648570161225843),(550,1414180314733232157),(552,8338914727845095194738),(553,1040455772965273766),(556,842273197286178931),(559,8634062632476034154611),(560,120411020517490),(565,986406526230118514),(569,102816485163122),(570,8523328116583991533599),(573,1017933376915914866),(578,1017928976990388338),(580,1040418382992457758),(581,8670987648019868516524),(583,409875398806208543),(585,47834259308566),(586,1540279456911474710),(587,986407080079573106),(588,416),(590,6936818041063652671602),(591,98967926169768),(592,118761685901471),(598,15638077608),(602,930965972413156858389449736226),(605,990912328102273181),(606,30226429353115760382459929),(608,428),(610,8486322015906839584791),(611,116562259992721),(613,486447589735653418),(614,193519952330769),(615,424),(617,8670956114024571551858),(620,218255339962378),(621,990912328974811250),(622,12416549017),(623,193519348686880),(631,113257550340174),(635,129207314800794),(638,1837523629790265373),(640,224852409729034),(644,1824012830304206920),(645,1747451636638908488),(646,58830449238058),(647,63229100089386),(648,986405979695562867),(651,1837523629186318408),(652,102816485294194),(653,1040451924875460722),(654,12765664862997775114269),(656,12617969311018801094687),(658,1769969634775760968),(662,213857293451274),(663,30225322453892447099748362),(664,216056316706826),(666,17594266632214),(667,4021768550023289962530),(670,194620672491619),(671,194621209362531),(672,194621209395299),(673,1666451723256750181),(674,15705358563),(675,968391028141899890),(676,4243215057748501389391),(683,526981084618227746),(684,95118293139601),(685,63145794013752381726357842944332341282),(688,6174670880),(692,7785472088),(693,222657816272968),(701,517946946456313882),(702,70730646877534465519370282),(704,1612345298024587305),(707,69521277926230652866912298),(708,50180385232885341968731617219062284306),(709,15638003880),(711,193520153657361),(712,70730646787462470421659686),(713,13577515286163439878174),(718,1612351895698726950),(720,224307083714632),(722,517972787932512298),(724,927843783725760544),(731,113260301525022),(733,15906472108),(735,4243233054552609906714),(737,5905817625),(741,1823983689890258962),(742,14351814606019314769930),(743,119861197267103),(747,26391433527334),(751,50032946708506),(752,981870486713802783),(759,6912933944),(762,6980042808),(765,5905842205),(768,5906227232),(770,6174728272),(771,24696913997),(773,7718404188),(778,463919145969901590),(780,1837523629521952844),(781,1612345298024783947),(782,58830449360938),(783,5368971293),(784,14315123789751604543522),(785,8080367507011749019670),(786,2877899259774454857738),(788,15089887040847405711394),(790,113259898961952),(791,3514655),(792,3547451),(794,11437373171306787553299),(795,981871590386171934),(803,837753099749113888),(804,56826413126651923451830359),(805,1396146124410445865),(808,32989308600346),(810,6107619408),(811,3547423),(812,128657491878055),(813,17531416866987304116437002),(814,6107562016),(815,14026629168),(816,12987327562194717425696),(817,13577839553035607859230),(818,13577857567434117341214),(820,14026506272),(822,711654508400476190),(826,119860592590929),(831,3547439),(832,990912328974418034),(834,30226244885683268952932362),(836,3189387694596430508562082382815622003398238233),(837,927825091356991543),(838,981868287556706328),(839,129207314866383),(840,14429708441),(841,13960339593),(844,3547447),(845,14832845001),(846,11437373169657520111647),(849,11437373169657520209951),(850,120409073991837),(852,1053962173465092266),(853,986385636918493217),(856,8670956116774759931987),(857,851272699087028240),(858,8671010161618616500338),(859,14362542169),(860,10551929453568162258970),(861,311),(863,102815746990234),(864,396364600662482975),(866,7718404187),(867,6174711840),(868,963883580156223566),(877,8486322008206566809616),(879,102816283861146),(881,3514703),(887,63145794622820694554183815284818018338),(889,3514711),(894,3514715),(895,193519885615136),(901,1053945129088696474),(907,193520221151264),(908,190221619118106),(912,3416427),(914,3481963),(917,8633859946850014077069),(919,3383355),(921,13892198475),(922,10738720795),(923,127558852731055),(925,13356496664934795034666),(927,3449203),(928,117660227149882),(930,86871888756769),(933,12550660253),(943,481918149437308975),(946,13355974815),(950,203417369460786),(965,56628607131665),(977,208919893794908),(1022,103365435662481),(1024,11142297321521979711530),(1025,193524852269086),(1065,8043744286519219970071),(1067,193520220766225),(1087,183623744045126),(1088,3473467),(1089,196819561537571),(1091,119856431865937),(1092,15772016813),(1094,3383655),(1095,127008761372879),(1096,126454038577241),(1100,3449209),(1101,129207784661199),(1109,206715971493976),(1110,8486484160886587252763),(1112,1585380328733376544),(1119,247615514129579597174357114890),(1120,126453501706321),(1121,86871082934302),(1122,12987489725870190493728),(1125,3481959),(1129,1058466873409683663),(1133,128655344132135),(1135,193519952715808),(1145,13893156945),(1147,1558295503815794717),(1155,10738720921),(1157,127008761258150),(1159,8633923006042299809964),(1160,127008761372831),(1163,208914457518133),(1169,55497419007054343473973257905663180870),(1176,118208238706841),(1177,1585314902959194137),(1179,3514721),(1180,3449143),(1183,3383643),(1190,3481903),(1195,3449175),(1202,3416445),(1204,13651113095330943262770),(1207,1711431637256331309),(1210,517946396431958042),(1212,14429716639),(1218,196819494387750),(1219,8486484121853924925523),(1221,196819494158374),(1222,13872987458213014601758),(1224,8633787858466026315806),(1229,842274297200484497),(1231,13825605713),(1232,1468222412562219079),(1233,3481969),(1236,12987489696179013943328),(1239,15503851727),(1241,101717040799896),(1243,128653464543262),(1245,14430109903),(1247,8486484158686758821927),(1250,1035914785915191329),(1251,102816753819802),(1252,113260302041135),(1254,120409073909919),(1255,13577857593823336398878),(1264,13960339607),(1265,203417369329714),(1266,128655344132262),(1267,8043600158136333500446),(1268,118211393167510),(1270,990912328639144095),(1272,711652307833905182),(1273,128657491878086),(1274,13208332681418425950255),(1276,208914994790429),(1278,129207314800838),(1281,8043600154838469697559),(1283,206715098955832),(1287,11744403495),(1289,1540278906014588953),(1297,11745444009),(1299,119860592615502),(1300,927841589400092719),(1307,208914390679612),(1309,6899870500373311791134),(1312,3449191),(1314,6494033124652764831889),(1316,481918149437284378),(1317,8043618185727237677083),(1323,59485062437019639940397353020015870024),(1324,102815948423322),(1326,85772107980828),(1327,15503843409),(1332,127558852591655),(1334,1612345298024603689),(1339,8634112154473641828406),(1344,12214255646),(1346,13893189783),(1351,199018786078794),(1354,725166411156275228),(1355,202317388120143),(1357,1040449725517127830),(1363,10671562897),(1366,202317388111945),(1369,120407261962397),(1374,87421510402193),(1378,15503999127),(1385,129207784677578),(1390,15571149026),(1394,129207784538314),(1395,1540278906819895321),(1397,10671538321),(1398,113813010128967),(1401,1022419931562893483),(1402,10671570977),(1418,10738720791),(1419,1058466873409683661),(1420,11208491167),(1421,1711427238203187229),(1422,1058470171944542317),(1441,127008090284185),(1442,208914927673436),(1448,8486430115490425069607),(1449,86871619870750),(1460,222108463186019),(1463,127008023134361),(1473,129205167038618),(1481,963870386016215063),(1505,202317388111920),(1515,129207314809039),(1517,1058470170803519662),(1531,11745411217),(1535,85772108693537),(1543,129205167054999),(1544,15503581354),(1551,927843788423381039),(1553,1612398074918617126),(1561,11437499272096421175334),(1567,11812593833),(1568,13208386729564038815782),(1588,85772108242972),(1596,14429708433),(1604,14631010397),(1605,981897978128842799),(1609,25233760344),(1612,6494028621053070286984),(1613,206715971493944),(1616,990912328639144093),(1617,15638143144),(1619,119857371389982),(1623,1058472916629209118),(1624,15637799081),(1626,711654509138894875),(1627,113261912137782),(1634,11812593703),(1639,247605237042488134778759692312),(1640,111611974221965),(1641,124806650757288),(1644,14698143901),(1651,122105197364106410368237602),(1658,8154420235271450837128),(1668,1630361895557357615),(1674,128656685768782),(1676,15089887043596923011106),(1680,129207784399023),(1682,109415461452999943349174379),(1688,13872987473606244515896),(1700,86871888822305),(1702,113260167405649),(1703,101166680875153),(1707,113260167405646),(1714,86871620321313),(1718,981868291314917409),(1730,779210707002597512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573322 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18842f3858501c9 0x85429d8869063a 0x7bc29680010dce 0x9bc4ba8209030e) (w 0x30426884510af6 0x109c39f83b50e8e 0xe4c43140018162 0x1c5c42b805481cb)) (q (w 0x1364280863b0b42 0xa4013859880ab 0xe4c556885f00aa 0xed439687010b56) (w 0x1fc0f7c4990e42 0x14d4052822d003a 0x2c4052800101ca 0x15140e586b90a6a))) (q (q (w 0x13043178023003a 0x1482000c02102ea 0x12c417d826501aa 0x1e342d5825d011e) (w 0x57400e854510c6 0x2c4055802302ca 0x1bcc1da87590062 0x14213873f0982)) (q (w 0x3ec01080c10002 0x7a41dc85a480ff 0x61421d823709d6 0x14ec01685d90baa) (w 0xc400280b104de 0x3cc07b80e70182 0x2c4181848481ab 0x1bcc06080050062)))) (q (q (q (w 0x24e439f80d50982 0x400e8545084e 0x9a206ac07f0042 0x1fc06a87f110be) (w 0x400280310162 0x74203fc0fb0182 0xb206ac78d04ba 0x109c49c8975141e)) (q (w 0x92412e8230805b 0x3541da872d03a2 0x8c000807f02ca 0xb8c38b40018042) (w 0x9bc1d383d7109a 0x3cc07b80e7069a 0x1cfc1da87010fea 0xddc4264023884e))) (q (q (w 0xed4380833d068a 0x8c01080c1103e 0x22b4060881f01ce 0xf1a011c0010042) (w 0x67c11a8bf7133e 0x1cbc396814b058e 0x8c13784271272 0xd3407383a707ae)) (q (w 0x17f203fc0010042 0x179c05b843b0596 0x8c152857913c6 0x109c39f872f0e8e) (w 0x3ec03f826f0182 0x2fc257805481ab 0x217c06a80b110a6 0x3ec116807f0fe2))))) (q (q (q (q (w 0x1cbc38080f301ee 0xe5c02a407f8182 0xf5c40a836310fe 0x1fa452583a70772) (w 0x1c04371807f1036 0x3041a6872f0982 0x39c000822d0042 0x18b202ac0f301ee)) (q (w 0x25c27683c1047e 0x5ea03fc3450d02 0x1fc05880ab09ee 0x12fc25c8a5680ff) (w 0xa6438980850a82 0x1fc42138a4104fe 0x15e430380fb10be 0x21205fc3b50e5a))) (q (q (w 0x181c14c80bf0c32 0x1fc3f8885f0af2 0x3ec07480e70b1a 0x1541da872d0046) (w 0xe3411d40238002 0x8c52581e70162 0x30402a83b50e02 0x82416740238002)) (q (w 0x25d40528187004e 0x149405640278af6 0x181c25c84bd097e 0x179c2bc85fd1936) (w 0x15606087e91036 0x15424684430115 0xc243288079063e 0xd34444833903c6)))) (q (q (q (w 0x207c39787470e5a 0x8c0108535004e 0x304000858d045a 0x136c2cf826a804f) (w 0x125c254833109da 0x9ea02ac451055a 0x26402a80b1071a 0x9c1da85350e02)) (q (w 0x9e00080230182 0xe4c04c83d1108d 0x2c413f80558a6a 0x8c29a80270156) (w 0x9c01180c10256 0x1445a882c68047 0xd341018088804f 0x109c49c826f0002))) (q (q (w 0x304010802300ee 0xa4c325862080f3 0x1340f285cd1866 0x25d43f6884916a2) (w 0x9c03c80510af6 0x1dc00080c10406 0xd3401184271272 0x25203cc26f0042)) (q (w 0x24e403b80c101f6 0x1fe1378021084e 0x30cc149864b0175 0x29402681e50472) (w 0x1fc29a857b12ea 0x24e403b826f00f2 0x1e601184270e7e 0x1fe17f82411001)))))) (q (q (q (q (q (w 0x13dc013884d1092 0x39c07b832500a2 0x103c33f84271272 0x2c5c1b687a0804f) (w 0x12a419884ed11a6 0x27c0588497055a 0x14429a86b90132 0x9e260862f004e)) (q (w 0x217c0a5807f058d 0x3ec07b88ad137e 0x19fc21389390182 0xa3203fc021081e) (w 0x2d444c240858316 0x1442138a41109a 0x35c0d38c228113 0x2c4042808906d6))) (q (q (w 0x1ae404c80a5009a 0x9c03f80470a6a 0x42c680c100f2 0x2904260862f00ee) (w 0x9e0108023084e 0x50452582031451 0x12fc117407980ee 0xf3403d850080ff)) (q (w 0x1ac231807f0a2e 0x20642ef80a70162 0x1df402681430406 0x1440238535102a) (w 0xd3426086fd00f2 0x206c01080770b1a 0x198203cc0c10fd2 0xf5c0af84e709da)))) (q (q (q (w 0x1edc1da870100ea 0x1d607380e91496 0x2261da87010719 0x79c18380b1102a) (w 0xe4c40c408b8182 0x1dc03a808b0182 0x9c000802300f2 0x123c05840958182)) (q (w 0x1e40458819012a 0x3040008023004e 0x30401380750a6a 0x8e01180770002) (w 0x1acc0ce803f03b5 0x96412e86ab0e8a 0xc40ae808f02ba 0xb2013c8890182))) (q (q (w 0x5041b0802701ce 0x59400280b10156 0x304018826f069a 0x13fc0a940278536) (w 0x1254047846704da 0xff4027825d0d82 0x1fd4426878d0962 0x2c4055815d10d2)) (q (w 0x130437981650062 0x2c201fc0c1000a 0x14018807584d2 0x33c64987ed0182) (w 0xed43a3803f0962 0x2c405584c10de6 0xfe0608031000a 0xdc408686b10925))))) (q (q (q (q (w 0x1e627b81a913fa 0x2c40558141007e 0x8c0608031000a 0x8a045c0010042) (w 0x2144c24095828a 0x3044268b510c6a 0x1442138a411272 0x1dc03c80a7809a)) (q (w 0x16340a080270116 0x2c405580210002 0x3040118031000a 0x23c12e8280804f) (w 0x9bc2148077005a 0xc405880ab02ba 0x3040118005004e 0x13cc1b882d2805b))) (q (q (w 0x1bf443184b10d82 0xc400280b10982 0x58c16240798182 0x9140f1819f0ca2) (w 0x22e21389390486 0x1de403ac00500e9 0x22c12e8789011f 0x5940ae803f00f2)) (q (w 0xc400280b10156 0x8342c4403f8182 0x29b42a780ed0a5e 0x62413380850066) (w 0x69c16382c50c6a 0x1dc053804d00f2 0x19fc0168095007e 0x109c20789391482)))) (q (q (q (w 0x2ac01080010b1a 0x30401880050162 0xb1a000c023004e 0x8e2138939198a) (w 0x18742ca827103e1 0x139c21d83b90bb2 0x1c5c41584ed09ca 0x1c044088827027a)) (q (w 0x1c84213873f076a 0x20cc06083b30932 0x13f2013c0210002 0x164462088570732) (w 0x67c31285010206 0x134400f89e504e2 0xed438087eb105a 0xac11684271482))) (q (q (w 0x101441888330766 0xb62c78624803f 0x101400f882b00d2 0xecc015814b004e) (w 0x1c0441988110fd6 0x401080c1076a 0xa9a00fc0e7045a 0x20b42d581f9155a)) (q (w 0x441580211062 0xeac4f4834307be 0x20ac2a380f90a02 0xc9405280b10f3a) (w 0x1fac04c80ab013e 0xed439688331022 0x7c07380010182 0x20ac0098340804f))))))) (q (q (q (q (q (q (w 0x180438b835b09da 0x1c043f5882d104e 0x39c26086e3076a 0x114419980b08027) (w 0xae01085450182 0x1a41da87010059 0x4c202802b1056 0x1fac00f8027004a)) (q (w 0x7e11680010042 0xfb42e684df0a15 0x16a438b804f08da 0x20cc3f5882d104e) (w 0x126439083b50e02 0x304408801f0a6a 0x9e00080210766 0x1644015c37101ad))) (q (q (w 0x14d404c802711b6 0x7c40886b90162 0x30400084c10c5e 0x11440f740278042) (w 0x1ae405280b1004e 0x1fac116801f0a6a 0x20cc2a288111062 0x8406084c10c5e)) (q (w 0x70c1bd401f8002 0x20ca013c0ab014a 0x69c2138a410b3a 0x8441880c11022) (w 0x13e0a58392807f 0x2ac05884511056 0x30440880210a8a 0x400f8077007e)))) (q (q (q (w 0x256145827680f3 0x14d416382c5009a 0x1dc0d3803f00f2 0x24e44088831003e) (w 0x401080c1084e 0xefc45f8122803f 0x16ac38c84f3155a 0x130437e83b50e5a)) (q (w 0x1fac4168074807f 0x30440880799062 0x400f80a78042 0x25604a82c4803f) (w 0xe4a056c09b094d 0xab4042882b01f2 0x109c52080ad0ac6 0x15407c882a810b))) (q (q (w 0x145c54b84970a02 0x17d423785570952 0x2140d282bb1936 0x2c403f85790c0e) (w 0x20b404c80ab014a 0x163440888310fd6 0xed43a3872d003e 0x15601080c10002)) (q (w 0x940d38095058d 0x21403f8222810b 0x101427b882b00d2 0x14d40738013004a) (w 0x109c380893900aa 0x20c43f5882d076a 0x406088110042 0x4e00080a7003e))))) (q (q (q (q (w 0x2904418802b1315 0x2ac0588099084e 0x8406080011022 0xac0e488268057) (w 0xed438087eb105a 0x40608811014a 0x4c2f38d308057 0xaec01083b50e8e)) (q (w 0x30400088110056 0x1c043f5802c8057 0x13dc4158069045a 0x94202801f01ce) (w 0xac00083b50a6a 0x353c2dd8120805b 0x554162814305ae 0x68c0168077034e))) (q (q (w 0x2044418814109ee 0x18bc009834d003e 0x39c21389390982 0x304000802b0a6a) (w 0x7cc011401f8042 0x12403b877f04ba 0x9400f8827183e 0x20b40a0802b0a6a)) (q (w 0x1c0400988110fd6 0x29c0608001076a 0x21409640018002 0x281a009c6570d32) (w 0x7e426868b087e 0x18e2010c0f1108d 0x1f4a011c0530a62 0x2c2012c00102ae)))) (q (q (q (w 0x1974209841d1376 0x39c27b87db194e 0x131c349806c8057 0x15145e183670492) (w 0x12a40cc402d8fc2 0x7ac058832f0d02 0x1d6439682fb005a 0x39c213873f076a)) (q (w 0x17ac2158684805b 0xa4407e80ff0cba 0x1f8c4db802d0fb6 0x1f743e6807f0056) (w 0x4073802502ae 0x2c2012c4c1126e 0x27d43f0838b071a 0x24dc03b82030a72))) (q (q (w 0x42138a410982 0x34122402b86e2 0x364fe802b04ba 0x36006809d15d5) (w 0x1f6c38c87330cb9 0x130437e80010057 0x191a016c00d004a 0x20ac27982b10d22)) (q (w 0x15612e808a80a7 0x21c05789a90161 0x2c20c841d0222 0x2bac00684c1126e) (w 0x2c2006c02d02ae 0x93422882b506ca 0x19fc06087e10a8a 0x43e9840f0d32)))))) (q (q (q (q (q (w 0xcec29c8484805b 0x78c26389750a1a 0x30412e82431a4a 0x43e984990e42) (w 0x1bbc2ae802c80d3 0x16fc05c831b063e 0x26dc034807700de 0x1cb400087cd0fa6)) (q (w 0x126439083b50eb2 0xb6006801d004a 0x336404b83ad0bf5 0xb60168aeb00fa) (w 0xae26086fd0055 0x14e260893700a5 0x16fc24281710a89 0x1f4029805500ee))) (q (q (w 0xb40158aeb0132 0x304012800d003a 0x230c2b0400d8002 0x176421d88d309da) (w 0x25d40f185a70a72 0x1f4c213873f04de 0x104c00d402587ae 0x6e26089370662)) (q (w 0x24ca015cb1913c9 0x2f43ce80b111e6 0xb648381590016 0xb2029c7350b7d) (w 0x2c2016c4c1126e 0x2c5416340558966 0x1be2c786da80d3 0x95a042cc890cd1)))) (q (q (q (w 0x22e26089370442 0x256415858f0efd 0x98c2e285391639 0xcbc3f0857914ae) (w 0x12a425c84ff0162 0x7642b0804b00fe 0x1cb420287dd1186 0x29e2138a41076a)) (q (w 0xb204ec09d02b1 0x14e00e802d80a6 0x1514029805d0909 0x27401580770182) (w 0x14e000800d014e 0xb6015802d00ed 0x1ada056c0bd0a35 0x297c04040af920e))) (q (q (w 0x14c01680ad015e 0x4053809d003a 0x163c3bb402d801a 0x22c05840538fb6) (w 0x402981510117 0xb400684c1126e 0x3600080c11502 0xb6c16f8537152d)) (q (w 0x11b44c684df0af2 0x1c0439687470ac2 0x1f8439785b70c02 0x43e687d30fae) (w 0xde417a8922805b 0x12bc25584250e2e 0x2e655987c6815b 0x355c05dc4b10c01))))) (q (q (q (q (w 0x2c405fc4131566 0x24dc01680cf92f2 0x279a016c00d0982 0x35e06080d58b6e) (w 0x24c44d940e98002 0x7fc10b821906aa 0x173c5ed83d907ea 0xb4074834d0182)) (q (w 0xe7c1ca40e9801a 0x19d42a4822881db 0x104c513804b0962 0x3a405884c1126e) (w 0x1752016c00d005a 0x1cfc2f3856b16d2 0x9bc213807f0ac2 0x43ee87d30b6e))) (q (q (w 0x2bc04040e98aba 0x33a057cbf7133e 0x163407484c1126e 0x12a016c00d005a) (w 0x13cc45840cf8b6e 0x56404c80b3053e 0x35c07684c1126e 0x2ce0168001001a)) (q (w 0x1c02074c4b10415 0x2c40fb80e90e5e 0xb6006802d0166 0x14f43898d190251) (w 0x175418f843b0162 0x179c0b789e3076e 0x103c34c826f0aba 0x1db2059c4270e7e)))) (q (q (q (w 0x119419840ed84de 0x14f4388856b0a12 0x137c2f389e30baa 0xafc213873f0fba) (w 0x18a2078c4c1126e 0x2a5c28b85e90b5a 0x16041f685d508da 0x180438b857900fe)) (q (w 0x1f5c3f0826f1322 0x24dc3ee87cd0fa6 0x29041da872d0982 0x126439084270e7e) (w 0x21342f3896881e7 0x744bc80f281ef 0x2ec07b40f38002 0x3cc058823d04de))) (q (q (w 0x3400e84270e7e 0x2d0c5a940f3805a 0x24443eb86010952 0xb407982dd0002) (w 0x2fc074402d801a 0x401680b1019e 0xb600684c1126e 0x13cc05883770fb5)) (q (w 0x13042b0804b126e 0x3400085b70fae 0x2c6405740bf805a 0x2be05f800d12f2) (w 0x181c2b586c70a11 0x69c2b185410e22 0x1fc2bc80af00ee 0xb4006884d1092)))))))) (q (q (q (q (q (q (q (w 0x29041da872d0b1a 0x2ec1d040af884e 0x2be05780bf0177 0xb34067cac502b1) (w 0xb605f802d015e 0x15ac48b896f031d 0x1c5c2d585850bee 0x1f5c4e7860109be)) (q (w 0x24dc3ee87cd0fa6 0xed43ac872d0982 0x355c58d87bc815f 0x344138d151566) (w 0xed43ac80af0176 0xb4006801d0002 0x1974043899e8177 0x126441388470042))) (q (q (w 0x21c49888c48043 0x130449b87171912 0x24dc07480b10042 0x7400084c1015e) (w 0x36016800d0176 0xde4388853f0c39 0x104c0cd856b080e 0x24dc26f804b0962)) (q (w 0x3454040218982 0x92006c0010182 0x139c1ac80e702fe 0x152012c3d70002) (w 0xcc41a68795055e 0x24dc2768ad31006 0x41eb84c1004a 0x11041e64025801a)))) (q (q (q (w 0x25d42ef842d005e 0x32d41f588f700e2 0x130437e87dd0f62 0x1ddc5a984cc805b) (w 0x24dc016817d02fe 0x1634202800d0982 0x9400087db0fa6 0xb635b85fa804b)) (q (w 0xbe44d81a10699 0x9bc218844d0f0d 0x24dc31881b7012a 0x3224260840f0ac2) (w 0x12a419788908097 0x5e4017804a80ab 0x96006802502e6 0x6d2017c5031635))) (q (q (w 0x1dc314831d05b2 0x10e40e682510b42 0x215c26683a30492 0x5fc3bb82630b26) (w 0x200c3ca802f0f62 0x18c43968759136e 0x103c1da89370d32 0x1f743e687d30982)) (q (w 0x12e012800d0002 0x187a017c5ab005d 0x1c63bf87b90862 0x2041988503036d) (w 0x6da043c4a10952 0x1c404382ef005e 0x9400e83b50eb2 0x12c0b9817902ee))))) (q (q (q (q (w 0x200c5a94025801a 0x18042608937001a 0x12e01280010fae 0x15846ab811d012d) (w 0x12c0bc899f02e6 0x17ba012c025001a 0x2d4c3ca87e105c2 0x29743c5404b995e)) (q (w 0x21e3ba87930f8e 0x130449b88030095 0x12e0008025001a 0x10c43b98579021d) (w 0x5cc043861f1182 0x12c043c17702f2 0x223c4cf404b801a 0x5cc04b802d0c3e))) (q (q (w 0x32bc166817702f2 0x4012800d0096 0x98c0178a94804b 0x1f841da85790eb2) (w 0x400e800d0fa6 0xb60068087004a 0x329c3d8817f014d 0x1f4c057801b005e)) (q (w 0xed43ac801d0002 0xed43ac802e8037 0x31a40db80808097 0x5e40b980710096) (w 0x74006801b02ee 0xdca006c02d004a 0x1b2200dc79516a6 0x1ada012c0c30086)))) (q (q (q (w 0x261c0ca402d80aa 0x97403b40439062 0x1560fe80768097 0x802038c1bf00ed) (w 0x91c03b4087845a 0x29e12c8076812b 0x1da057c1b300ed 0x2bcc03b40bb9446)) (q (w 0x30e2108076817f 0x1da079c25b00ed 0x349403b40fb9962 0x3fe61f807681fb) (w 0x1c2a081c49d00ed 0x8b4395410d845a 0x44639b8076821f 0x47a090c22d121d))) (q (q (w 0x304403b411f845a 0x4a651d80768247 0x1da095c6a900ed 0x303c03b413d9a42) (w 0x5160dd80768283 0x1da0a8c3b100ed 0x14058402b8056 0x1f743e6807480ef)) (q (w 0x3400081538fc2 0x167c4ba848482ab 0x25420d80e103c6 0x241c004800b087a) (w 0x55c02e815901ce 0x554006815d0182 0x1763f580748013 0x150c02e826f00d1)))))) (q (q (q (q (q (w 0x103c34c800502ba 0x69c00684270e7e 0x14e42bc803280bb 0x304575807d090a) (w 0x57404e805d034e 0x260aa8009001a 0x324c2008059011d 0x2448386b71ada)) (q (w 0xed43a38701000a 0x340ae8155013a 0x10640058aea8013 0x218c32a841d1182) (w 0x1dc0ae809d0012 0x1852004c155001a 0x5740ac80990962 0xed43a3801f00ee))) (q (q (w 0x7e0ae890700ee 0x12c41fe85030171 0x1fb403a4033909a 0x109432a405d9092) (w 0x262a034c863109a 0x109c02e8a4106f2 0x3205cc1a700ee 0x7e0048155003e)) (q (w 0x3403b815d0066 0x1a2019c00902aa 0x1dc0048033003e 0x5540158009801a) (w 0xb2200fc00d02ba 0x5a43ce4033849e 0x1a60ae87b9120e 0x3860ae890701c1)))) (q (q (q (w 0x264524831b0499 0x19fc0ab815901ce 0x12120afc40f0d32 0x2bac03e8ab30086) (w 0x41c27340438182 0x132c0de886309da 0x10c01941078b56 0x25c1dc8107109a)) (q (w 0x57c2d5802f0b32 0x1cfc390807903da 0x109c24c872d0eb2 0x742a2801f076a) (w 0x1dc0ae81550012 0x1a343d04009801a 0xc9c132875e803f 0x12cc1b94033863e))) (q (q (w 0x1adc6b684008087 0x1224139844280f3 0x1812083c005003a 0x230c2c98251000e) (w 0x1e3ee87cd0eee 0x67c31a80290045 0x7b429c85990ae2 0x220439285ab1a12)) (q (w 0x15c0ea840f0d32 0x16143ac8917000e 0xed44d185770b06 0x41c2d5888101ba) (w 0x1dc3ee87cd080a 0x122429e80ec800f 0x179c29f40238aba 0x245c0c7834912de))))) (q (q (q (q (w 0x15ac38880230b56 0x160c2c287590e7e 0x3741da84270e4a 0x15743eb83fd1102) (w 0x1dc25887dd0f9a 0x1f4c05984888047 0x3f2014c7dd0f9a 0x107446187590dde)) (q (w 0x179c18f89a30e4a 0x2d44408655076a 0x329c01482910b56 0x1f3401180070fb6) (w 0x3403b80010fa6 0x1a2003c0090aba 0x1c006815d1566 0x3742fc828e8047))) (q (q (w 0xe2435a801d035a 0x2bac073809900fa 0xff441380e102ae 0x1d04011882b09e6) (w 0x57406087eb105a 0x240068077000a 0x2acc0034023800e 0x25a014c00d02ba)) (q (w 0xed43ac8029005e 0x340ae809d003a 0xa72014c023000e 0x267c302402f8d6e) (w 0x140c0178aa700af 0x1dc002820f012e 0xa60148007001a 0x26416684f3053d)))) (q (q (q (w 0x10740ac80cf0802 0x57448386b7135e 0x8c0038009000a 0x3401483b50e02) (w 0x1de43774069803a 0x10040e080590066 0xac35b81711ada 0x1574002815d120e)) (q (w 0x163401180070012 0x1d64396870100d2 0xa424c8721076a 0x14e4067402b801a) (w 0x1c004815d01da 0x34213873f0046 0x10ec170828e8013 0x1adc00f80a315ce))) (q (q (w 0x1dc2138957154e 0x1403c4023800a 0x24011899f120e 0xed4380800702ba) (w 0x1e00680290056 0x1c06080011501 0x1e1b882868003 0x1752004c19f0129)) (q (w 0xb1a006c5530a9a 0xf5c28840238472 0xb340f08adc8053 0xce25483308057) (w 0xb8408080071425 0x1304379840f0d32 0x1666448560800f 0x6c2034c4a90101))))))) (q (q (q (q (q (q (w 0x203cc4c10de6 0xd3409e408185ee 0x2ec66940958002 0x4f402a80c90a32) (w 0x167204ec0950002 0xee425d40098012 0x16ac305859909da 0x28e00084cf0e4a)) (q (w 0x28c04b85ab044d 0x4a2051c1e3003a 0x186c30e40b382c2 0x1c94465853b0e76) (w 0x47442640b5899e 0x2cc3a240b5816a 0xc6c1f780968167 0x16ac2f3811913f2))) (q (q (w 0x3261da87590002 0x2067c6a50001 0x32400e40b38166 0xa82051c09d0146) (w 0x9f400040c98186 0x3b6194800081c3 0x207ec1fb0001 0x424000405580aa)) (q (w 0x41e08580008203 0x2084c3110001 0xcb40004105820a 0x47618980008217) (w 0x2094c3170001 0x4d40004155862a 0x57e1958000826b 0x20b1c30f0001)))) (q (q (q (w 0x2fc00041699706 0x5be52c8000817f 0x209cc1390001 0x271c00041739942) (w 0x5e60d7800082eb 0x20bdc3750001 0x87c00041859336 0x40e0818000830f)) (q (w 0x20c4c74b0001 0xaac000410d821a 0x63e4f680008317 0x20cac9cd0001) (w 0x1b7c00041998d7e 0x48609080008337 0x20d0c4590001 0x11cc00041a38c92))) (q (q (w 0x6a628c8000834b 0x20d7c0810cb5 0x2a4000413d827a 0x5060a080008153) (w 0x20d8c3190001 0x514000418d831a 0x60a88000828b 0x4a0a8c0810d11)) (q (w 0x2ec0ce40138102 0x3fa040c1b10272 0x42c0d281030186 0x4dc0ce40bb8202) (w 0x3fe09a80c3834a 0x7d435c80c70f61 0x39c08482550162 0x1c0432b80bb01fe))))) (q (q (q (q (w 0x2742a283b5081e 0x843f140c78146 0x134419a87dd0fae 0xab401b402183c6) (w 0x3260d480c8806f 0x25a063c0c70146 0x28c05d81038166 0x45405940a3818e)) (q (w 0x28e06080a28167 0x2ee05884b10299 0x4f4063c65900cd 0x12c1124115869a) (w 0x4f405181150492 0x16ac3624115869a 0x143c40f413790c6 0x3dc2d585868273))) (q (q (w 0x55207bc4270e7e 0x25c08580f704ca 0x2d61a6813d016a 0x111c0c1885300f1) (w 0x1403b80bb0962 0x1304379801d016a 0x78c08a834d027a 0x2409b40798146)) (q (w 0x232c1a6813d003a 0x66404b4009899e 0x28c03c8008816b 0x67405380c68013) (w 0x15409a80a3034a 0x206203cc0810012 0x3fa05dccb70cba 0x3cc4cf40098012)))) (q (q (q (w 0x5bc644819d0ac2 0x6c403c80a30332 0x2cc05a40798012 0xa42004c00900f2) (w 0xfc26240798bce 0x2c442983c90a9a 0xf4402d85990b2e 0x78c29a80990b56)) (q (w 0xd5201fc4cf0e4a 0x230c40184dd0096 0x28c01f863713ce 0x1c040b1813501ce) (w 0x15400e8009076a 0x15406986c0807f 0x1f3403a87e08097 0x1d1c2588c930096))) (q (q (w 0xfc0188077076a 0x28c095403f8146 0x7ba01fc03f013a 0x133c46585791106) (w 0x2192025c535014a 0x2c4072804b025e 0x1c0406b80bb01d2 0x39c051809d076a)) (q (w 0x2132025c03f0012 0x16c03a88630552 0x1c9426086fd0b56 0x12c46498077099e) (w 0xed43a3809d0006 0x12c018807701ce 0x2600480a3007e 0x237a01fcd150af9)))))) (q (q (q (q (q (w 0x52c092404b815a 0x22008c4f30022 0x5dc35b40098182 0x55c04c81070c46) (w 0x51408380b102b6 0x240838af50012 0x31c00583f68147 0x24051809513e6)) (q (w 0x1c0407480b0815b 0x2d60a280b3876a 0x2b600480a3015a 0x7a063c76513e5) (w 0x2c40188043120e 0x51404a815d018e 0x51405680b10962 0x20200fc0090146))) (q (q (w 0x2400f810701fe 0x1514084847a8087 0x27cc0a2800b02b6 0x7c021809d0256) (w 0x2402180b50012 0x2560048af5003f 0xba04ec141018d 0x32240a280a3920e)) (q (w 0x2540ac809d020a 0x2400f815d0086 0x143c3f140098182 0x143c432401f8fc2) (w 0x26dc265404390c6 0x2563f187d70fb6 0x208204ec1391041 0x29c03340ad8232)))) (q (q (q (w 0x312033c19d015e 0x130437980b10962 0xb740a48008814f 0x4d406180af80aa) (w 0x75400440818102 0x44407d8ca2816b 0x26400740c388c2 0x30c004400f8a6a)) (q (w 0x78400780948187 0x78c03881110722 0x20407380c300aa 0x3e05780b50012) (w 0x52429c83870e75 0x24dc058800903c6 0x3c26787250982 0x40a007c055016a))) (q (q (w 0x1043c340c38202 0x1cec0248003087a 0x78c23d80710a72 0x133c39280050012) (w 0x2d404a80550212 0x3c04080c303c6 0x162a001c055015e 0x48c004400f808a)) (q (w 0x3ac02f40038006 0x13e417440418952 0x19a022c7db0f62 0x322024c009026a) (w 0x692024c0490342 0xc00480490002 0x12603e815a8003 0x5141a98c890145))))) (q (q (q (q (w 0x48c0ea8149017e 0x240008107020a 0x1c62000c0c10006 0x3344108814f01d6) (w 0x158420e84170772 0x25c0bc8c8902c2 0xed439684c10dfa 0x226c0cd8155033a)) (q (w 0xa0c000834d01fa 0xe0008283021a 0x156a004c06f137d 0x353430f40558a6e) (w 0x25c64c81810c5a 0x6404b817902c2 0x3f40ce800304c2 0xc4e481550336))) (q (q (w 0xfa00cc2830002 0x400c801f00a2 0xe0d0800303c6 0x175c03985cb19cd) (w 0x1fb40d384cf129a 0x29405580b107a2 0x14416082c70132 0x662138939034e)) (q (w 0x160c23383e70a11 0x17242e3860b0e22 0x175412585b50a7a 0x1cb42f389e30266) (w 0x1cfc0068939076a 0x643fa803f884e 0x109c39f800d0512 0xd540c0801a801b)))) (q (q (q (w 0x1f8440082490872 0x5540f18265001a 0xc07681b102ea 0x163400084cf129a) (w 0x660f181b0801b 0x16cc2da84bd199d 0x15a403984650ab6 0x179c2bc89e31936)) (q (w 0x99402fc81b0fd2 0x3b40d8815503c6 0x1d643a3872d0512 0x1cfc267894d076a) (w 0xc006881f084e 0x143c00e400d8002 0x1b1402140678032 0x1c942cc83b909ce))) (q (q (w 0x2d1427685ab099e 0x641da875910ea 0xe001800d00ce 0x37a006c1a70bad) (w 0xbc40c0836d0122 0x1e343d5814300d6 0xe5c0134019909a 0x1fb42b480279316)) (q (w 0x640d383d109de 0x232c35c809f0162 0x2640238051099e 0x1304317804d0a6a) (w 0x66000800301ce 0xee403d81af00bd 0xce440c8ae503c6 0x20543be889b0286))))))))) (q (q (q (q (q (q (q (w 0x13400c87e9103e 0x65c1a68051008e 0x1d643a3872d0512 0x1cfc267894d076a) (w 0x15200cc001084e 0xb7c2b483970972 0x179c4c685791316 0x1f743f087d1034e)) (q (w 0x1d6446580190f9a 0xed4267872d0e8e 0x1c6200cc2890002 0x218c021cae50772) (w 0x21343c6889b0286 0x22ac4d0898a80ab 0x1fb428086cd09de 0x2c402a81a707a2))) (q (q (w 0x1441a686b9014a 0x232c1da87470dfa 0x11c29a8099099e 0x39c260862f009a) (w 0x206202ac0010006 0x1df444d81430086 0x1bf40238055102a 0x39c1a684c100a2)) (q (w 0x62a021c0010006 0x27c44c64047840e 0x340ce84390ffa 0x1f840f1816301fa) (w 0x1f4402383b50e8e 0xd3400080190086 0x1cb402540198006 0x2132021c6e3126e)))) (q (q (q (w 0x14d404c805107a2 0x130431786b90162 0x72023c0e70002 0x69c26788cb0b3a) (w 0x40018019008e 0x8cc32f8414808f 0x1c9400f8a8f0772 0x8741b88991099e)) (q (w 0x1f840d380190fc6 0x1f5a00fc001008e 0x133c392801f038e 0x643f1821d1322) (w 0x402387e1034e 0xee45768566803f 0x2a3c11c82330b92 0xed4396809d0b56))) (q (q (w 0x126439084271482 0x2054410881f14ee 0x6400f87d100a2 0x1ae41e240198002) (w 0x7e20786570a6a 0x2023c5b70dfd 0xad401f404b9452 0x2a202ac37d05b6)) (q (w 0x16dc078866d04ca 0x1e8a02fc7d701ae 0x19e0cd81551aae 0x9941cd82db007d) (w 0x163409680e700ce 0x1d64260862f0fda 0x12a413a403f876a 0x16342ae803f00aa))))) (q (q (q (q (w 0xfa02ac0510fda 0x157402a80b10156 0xfe00080510032 0x642c6855d00bd) (w 0x5fc0c6403f807e 0x2724073811b0f7a 0x15618d84ed0002 0x294280807f0b41)) (q (w 0x212402680550a6a 0x1d64277860f0fda 0x14468a860b076a 0x63201fc001007e) (w 0x42c0bf80558202 0x1c5c06b866d09da 0x130449b87d70b6e 0xfe000803f1392))) (q (q (w 0x64c19784a901e9 0x7c073814b09ee 0x166202fc019007e 0x4341dc82650046) (w 0x103c34c800107c2 0x16ac0c984990e42 0x7c0a5801d01ce 0xfc02f82dd111e)) (q (w 0x27f43ed401f8032 0xe2c19784a903f2 0x8c04487d88047 0x17e00f8019007e) (w 0x1f6402f82210fb5 0x7c00c803f0046 0x200c02a87b08047 0x6e0bc801b13f2)))) (q (q (q (w 0x1c042f381ad09da 0x26dc03c83b50eb2 0x7e00f80230fc6 0x3bc1f940238096) (w 0xe7421581250956 0x197427981f9088e 0x206c3e880891032 0x2c426086fd080a)) (q (w 0x18400c8023065e 0x63201fc58d003e 0x4040e784ed02fa 0x7d418d83330826) (w 0x130449b87d1015a 0x12e030832f0162 0x157402580111031 0x2c420287e90fa2))) (q (q (w 0x8c01f8061065e 0x2008c01f0032 0x304008401980a2 0x242c2cf85108023) (w 0x63416383c1033e 0x2a4067810b04ca 0xc4002815d0202 0x1a6401880ab040a)) (q (w 0x7e0088077081e 0x1dc2f0851d012d 0x211c51381a28047 0x42c03b805109de) (w 0x8e26086fd0046 0x7e0008011003e 0x14102810108bd 0x440118011003e)))))) (q (q (q (q (q (w 0x174426401f8002 0x4401880510047 0x7e060801f0002 0xa201fc2050021) (w 0x12e0808011000a 0x15bc0c884ad135d 0xe0402582dd010e 0x33c085818d0782)) (q (w 0x574000803f0202 0xfe00f80c10022 0xfc00181010409 0x492001c0110182) (w 0x1784644809701d6 0x3c2b9403f80ee 0xb1c16b819f06aa 0x634132869b0736))) (q (q (w 0x304018815d0336 0x3e20786990216 0x10042c184ff068d 0x1fc425880dd0a42) (w 0x106c20e83b9024e 0x3c073804d135e 0x1bcc49b86fd0002 0x30401880ab0982)) (q (w 0x1dc213873f0a86 0x7c0538371000a 0xc002803f0182 0x1d4431400f8022) (w 0x130437980930fe2 0x14213873f0a86 0x3c03b80c10062 0x6a001c0110006)))) (q (q (q (w 0x13b465384fb096a 0xdf416a858505b6 0x24dc3a3875901ba 0x1f743e684c1076a) (w 0x12c42f380c10062 0xe008800300ee 0x6841418197010d 0x55c001400f821a)) (q (w 0x1adc185401182ba 0x267c02c401b8162 0xfe30f8096803f 0xc01a8189133e) (w 0x41c082801e806b 0x7e0018c79006a 0x6c553899f0ac1 0x41c082801f1912))) (q (q (w 0x3040018001006a 0xd60018213003f 0x56c014808513c1 0xd400f80030312) (w 0x3e0608001001e 0x20643d282e101a1 0x1c1449f889902da 0x2c435b82970e02)) (q (w 0x4140668c890182 0xd400780e7020e 0x46008800f8006 0x1e1a00dc0c10035) (w 0x1dc09287c102d6 0x3224073801b154e 0x440028107020a 0xe0008003001e))))) (q (q (q (q (w 0x103a007c1010d01 0x13b400740118026 0x41c05e846a801f 0x7e0ae81948037) (w 0xcfa014c04f1405 0x75c25640358d76 0x26bc1c783a9038a 0x4c426404b8006)) (q (w 0x4001840f00a2 0x190c3178150809b 0x130c06585350bf6 0x1a2c04f83b50982) (w 0x6442487ed0f42 0x13e00080c11452 0xed43808b5311bd 0x3d2027c04f0fae))) (q (q (w 0x156027855d005a 0xcc43ec800f0f61 0x1e5431b80070b86 0x13c2ae802d00aa) (w 0xfc431140078006 0x1edc0f381010162 0x1e6c0fc85c31032 0xc2ae802d000e)) (q (w 0x13a003c04f0182 0x3041f880b103a6 0xb40fc8862801f 0xb40148012805b) (w 0xc000868f081e 0xa60608007009e 0x420780130059 0xfc4003804f0006)))) (q (q (q (w 0x3e014800f0182 0x2c41f886b70071 0x3c2a28003006e 0x9a007c0c1000e) (w 0x1e5c1c981f901f2 0x4c5c9809f1406 0x2904007802d034e 0xc0008427081e)) (q (w 0x304003804f080a 0xc0088000801f 0x29040ef87d88023 0x109c01a82e11272) (w 0x400787950fc2 0x79c0504007800e 0x13b43db881902e6 0x130c19885fb03f2))) (q (q (w 0x1f443cd842712ae 0x1e0608003000e 0x22c2007c0991579 0x4e1da87011912) (w 0x6c0098213000d 0x4e00380030312 0x624012800f0c45 0x12400381070162)) (q (w 0x13b4644818f020e 0x62400986b70662 0x98464c4007800e 0xf540dc8452801f) (w 0x384269819d06ce 0xc16680a90202 0x122c1b483568027 0x1400182cd0026))))))) (q (q (q (q (q (q (w 0x2e44e24013800e 0x30401880010026 0x1c6a48d650ab2 0x98408981848027) (w 0x48413280e1033a 0xc00080130037 0x30400283f10062 0x35246b285590216)) (q (w 0x1e5c1344013800e 0x12c4e280350f4e 0x30401880770002 0x156400d8013000e) (w 0x46b28d490216 0x141f880310006 0xba009c0c1000e 0x1a00dc0051912))) (q (q (w 0x2baa00fc013003e 0x1adc00d84010646 0x32241da870117fe 0x4c0c48007000a) (w 0xc1c24007803e 0x1c7444680428027 0x7e00184608037 0x2c4012c0ab0099)) (q (w 0xa61c98846804f 0x1dc06e85f90359 0x1dd40208330805b 0xbe00287770f0e) (w 0x20c01ac4ad00d9 0x60407182f3069e 0xae001802b000e 0xc1668ac51392)))) (q (q (q (w 0xc00981470002 0xc1568b6e8073 0x86c0324043800e 0x1c00b818102de) (w 0x1ae4023404984be 0x9840678c98808f 0x694024819d010e 0x5c0c080030002)) (q (w 0x1c040234049800e 0x8ec20783b50cae 0x10c058804901ce 0x1812026c0390182) (w 0x138c3eb84ed084a 0x47413283010d46 0x165c54781e30772 0x24e42d580310a72))) (q (q (w 0x13424c8721084e 0x30400180b1003a 0xb5c0af80390086 0x10e0038181030e) (w 0x97c021803515b9 0x1c00b81810322 0x6a400780d8806b 0x4040268035010e)) (q (w 0x1c0c080170092 0x272400080390006 0xfe458b400f8002 0xab400f801706da) (w 0x7e00381810006 0x67413081851931 0x1c0c0801709ba 0xc0b481a5006b))))) (q (q (q (q (w 0x15e400d85648073 0x1f5c3f082d1034e 0x3c00084d10fa2 0x9411d401b8182) (w 0x2c4007858d0036 0x131200dc0c1003e 0xe6c34c8025874a 0xb5c08e8265081e)) (q (w 0x40af818701fa 0x30401880070302 0x340b087e08087 0x6a41aa81e30492) (w 0x25c26e803501da 0xc01c81010086 0x3c00381810002 0x6c018801f0162))) (q (q (w 0x840b7400d8182 0x18bc49b804701ce 0xdc058823b0982 0x34001800f0a8a) (w 0x39c0d280350182 0x8ec3178937008e 0x151401b80b10982 0x3040068003001e)) (q (w 0x99401282c28037 0x65c0c383cf05ae 0x1c0c080030002 0x21c0d4401f8182) (w 0x1a6400fc01f006a 0x400d8031081e 0x3c2a280370162 0x2724060800d0006)))) (q (q (q (w 0x2b14015400d8002 0xc1668013028e 0x6ac0208846801f 0x25c009c0511912) (w 0x8aa00dc00d0002 0xd412f80fd0b72 0xd0c01d813f011a 0x42c05b823f0a8e)) (q (w 0x60400180150036 0x30400680d5000e 0x3406a80bb004e 0x54a00dc0c1001e) (w 0x6c01880230032 0x44e480c1001e 0x340098000801f 0x660b380b08027))) (q (q (w 0x35c64480970026 0x43c09d4013801a 0x1c0c080010252 0x144014401b8216) (w 0x400a801b01ce 0x3c06b80b30006 0x112009c013001a 0x28dc04b811702c2)) (q (w 0x130437e801d1912 0x3c009849912ca 0x7740c34015801a 0x6940aa819d04ca) (w 0x1c3fe81810006 0xb403182ec8043 0x1bf403b8a270962 0x211c3f688490982)))))) (q (q (q (q (q (w 0x2ac01080e700a2 0xc403b801d0006 0x304009840f0d32 0x42c006800f0002) (w 0x329c0de4013802a 0x3c00e80130fae 0x3600089c9001a 0x3400381770329)) (q (w 0x4e5538006801f 0x19746454015801a 0x40078015133e 0x32240098056802b) (w 0x62400a8077001e 0x2dc54d400d801a 0xab434780370a8a 0x34007c0070006))) (q (q (w 0x26bc20e803e8027 0x14140b94015801a 0x8e15184988043 0x131c19d80210029) (w 0x560068003135e 0xcec0058cf511a5 0x2f5c00b84c713fa 0x3400381810006)) (q (w 0x2c4001801e8017 0x103c34c800b0a8a 0x560098001002a 0x104c08084ed0035) (w 0x130449b801503ea 0x2c00980c10162 0xdbc29c80228027 0x26bc20d84350772)))) (q (q (q (w 0x2c00e800d071e 0x6e0b08152802b 0x3040098031012e 0x127c5224013802a) (w 0x33c3fe80e1010e 0xc000810b0152 0x2c00980070302 0x4e02581708017)) (q (w 0x3400380b707a1 0x2c6448019002b 0x167c54280da803f 0x6a4046847b0242) (w 0x361401a84dd01c2 0x7c00bc10b002e 0x340018001002a 0x5600580070302))) (q (q (w 0x4c060801b0061 0x2c00a800d012e 0x2c00a8005002e 0x1c00180010302) (w 0x140c00c4005801a 0x2e006800f012e 0x1304017893710ad 0x22c0058c89000a)) (q (w 0x4ea005c0050016 0x130410d89370262 0x5f40858001010e 0x3c0588101019e) (w 0x3e0058007001a 0x3c009c3d709a5 0x3400180a90202 0x221c034400b8016))))) (q (q (q (q (w 0x3e045800d065e 0x3c0068033065d 0x3e00580050116 0x2ac058809b0949) (w 0x230400480110132 0x12a4279865d0cc2 0x2c029814f03f2 0x109c52084c1126e)) (q (w 0x406084cf1346 0x1992004c005001e 0x1cb416b86990d46 0x47c1da817b081e) (w 0xc403b80070002 0x2a413280cf0182 0x4c00280090e8a 0x3400180a90202))) (q (q (w 0xe00280090e8a 0x230c34e847514d1 0x15dc01e8605005a 0x16ac649805b01ba) (w 0x1a6401880770962 0x1d1c24c8721081e 0x34025801d076a 0xc00480c1000a)) (q (w 0x324c04788c08017 0x198c258865502ca 0x109c44c8077029e 0xc00584cf1346) (w 0x400280090062 0x380cd0182 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h7 h48 h55 h56 h59 h60 h61 h62 h67 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4022,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1072 u69 69) u81 81),(R u98 Z1949 98),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨(R u1 Z426 1),(R (R Z1282 u73 73) u81 81),(R u98 Z2157 98),Z3545⟩,⟨Z639,(R Z1469 u61 61),(R u48 Z2344 48),Z3758⟩,⟨(R u96 Z820 96),Z1778,(R u60 Z2656 60),Z3904⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,(R u82 Z1114 82),(R u56 Z2014 56),Z3323⟩,⟨Z519,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3587⟩,⟨Z697,(R u62 Z1510 62),(R u63 Z2401 63),Z3803⟩,⟨Z922,(R u34 Z1812 34),(R (R Z2747 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4093,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1177 u95 95) u119 119),Z2070,Z3424⟩,⟨(R u67 Z558 67),(R Z1363 u59 59),(R u48 Z2241 48),Z3635⟩,⟨Z724,(R u63 Z1572 63),Z2513,Z3839⟩,⟨(R u67 Z963 67),Z1861,(R u56 Z2875 56),Z3951⟩⟩,⟨⟨⟨Z398,Z4126,Z398,Z398⟩,(R u96 Z1225 96),(R (R Z2115 u73 73) u97 97),Z3495⟩,⟨Z615,(R u60 Z1404 60),Z2320,Z3684⟩,⟨(R u48 Z781 48),(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3877⟩,⟨(R u82 Z1012 82),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4027,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u18 Z1081 18),(R u7 Z1962 7),(R u62 Z3196 62)⟩,⟨Z472,Z1288,(R u98 Z2163 98),Z3553⟩,⟨Z654,(R Z1473 u61 61),(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),(R u67 Z1782 67),(R Z2697 u124 124),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4054,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1121 82),(R u56 Z2021 56),Z3328⟩,⟨Z528,(R u82 Z1332 82),Z2223,Z3594⟩,⟨Z704,(R u96 Z1527 96),(R u48 Z2450 48),Z3809⟩,⟨(R Z938 u3 3),(R u98 Z1826 98),Z2753,Z3933⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4106,(R u7 Z309 7),(R u7 Z309 7)⟩,Z1182,Z2077,Z3445⟩,⟨Z588,Z1369,Z2258,Z3642⟩,⟨(R u7 Z729 7),(R u96 Z1646 96),(R (R Z2539 u81 81) u97 97),Z3859⟩,⟨(R u18 Z974 18),Z1872,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4141,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1239,(R u34 Z2125 34),Z3505⟩,⟨Z621,(R u96 Z1421 96),(R Z2327 u125 125),Z3706⟩,⟨(R u48 Z790 48),(R u98 Z1739 98),Z2623,Z3882⟩,⟨Z1032,(R u34 Z1917 34),(R u60 Z2969 60),Z3983⟩⟩⟩,⟨⟨⟨⟨Z158,Z4034,Z158,Z158⟩,(R u18 Z1094 18),Z1985,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z501,(R u18 Z1297 18),Z2179,Z3574⟩,⟨(R (R Z669 u69 69) u73 73),Z1490,(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨(R u82 Z906 82),(R u67 Z1792 67),Z2707,Z3915⟩⟩,⟨⟨⟨Z249,Z4059,Z249,Z249⟩,Z1131,(R u56 (R u48 Z2031 48) 56),Z3339⟩,⟨Z544,Z1342,(R u60 (R u48 Z2229 48) 60),Z3602⟩,⟨Z714,Z1534,(R (R u48 Z2458 48) u64 64),Z3828⟩,⟨(R u67 Z949 67),(R u98 Z1837 98),(R u62 Z2762 62),Z3940⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4111,(R u7 Z320 7),(R u7 Z320 7)⟩,(R u56 Z1198 56),Z2088,Z3462⟩,⟨Z594,(R (R Z1390 u95 95) u123 123),Z2276,Z3661⟩,⟨(R (R Z771 u71 71) u95 95),(R u128 (R u96 Z1651 96) 128),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z995,Z1880,Z2922,Z3964⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4147,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1251,(R u34 Z2134 34),Z3521⟩,⟨Z628,(R u96 Z1432 96),(R u48 Z2331 48),Z3721⟩,⟨Z805,Z1746,(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨Z1044,(R u98 Z1932 98),(R (R Z3012 u124 124) u126 126),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4040,(R u67 Z173 67),(R u67 Z173 67)⟩,(R u82 Z1107 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3317⟩,⟨Z512,(R u18 Z1308 18),(R Z2196 u59 59),Z3579⟩,⟨Z675,(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3787⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R (R Z2724 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,(R u7 Z1141 7),(R (R Z2063 u112 112) u120 120),Z3384⟩,⟨Z548,Z1347,(R u60 (R u48 Z2235 48) 60),Z3613⟩,⟨Z720,(R u63 Z1566 63),Z2488,Z3832⟩,⟨(R u67 Z953 67),Z1852,Z2789,Z3945⟩⟩,⟨⟨⟨(R u7 Z362 7),Z4118,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u96 Z1213 96),Z2096,Z3488⟩,⟨Z611,Z1397,(R Z2299 u61 61),Z3675⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u82 Z1007 82),(R (R Z1900 u69 69) u97 97),(R (R Z2938 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1262,(R u98 Z2148 98),Z3538⟩,⟨Z633,Z1449,(R u62 Z2339 62),Z3737⟩,⟨(R u96 Z811 96),Z1763,(R u60 (R u56 Z2652 56) 60),Z3898⟩,⟨Z1053,(R u98 Z1942 98),(R u60 Z3086 60),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4023,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R (R Z1074 u69 69) u81 81),(R u98 Z1950 98),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨Z459,(R (R Z1285 u73 73) u81 81),(R u98 Z2158 98),Z3546⟩,⟨Z643,(R Z1470 u61 61),(R u62 (R u48 Z2345 48) 62),Z3759⟩,⟨(R Z825 u112 112),(R u67 Z1779 67),(R u60 (R u56 Z2664 56) 60),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4047,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u82 Z1115 82),(R u48 Z2016 48),Z3324⟩,⟨Z522,(R u82 Z1325 82),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z701,(R u62 Z1519 62),(R u63 Z2402 63),Z3805⟩,⟨Z924,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4097,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2071,Z3432⟩,⟨Z565,(R Z1364 u59 59),(R u60 (R u48 Z2242 48) 60),Z3637⟩,⟨Z725,(R u63 Z1573 63),Z2525,Z3840⟩,⟨Z970,Z1866,(R u56 Z2878 56),Z3953⟩⟩,⟨⟨⟨Z399,Z4127,Z399,Z399⟩,(R Z1231 u120 120),Z2117,Z3496⟩,⟨Z616,(R u60 Z1410 60),(R (R Z2323 u111 111) u125 125),Z3686⟩,⟨(R u48 Z784 48),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3878⟩,⟨Z1023,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4028,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R u18 Z1083 18),(R u7 Z1965 7),(R u62 Z3197 62)⟩,⟨(R Z484 u2 2),(R u18 Z1290 18),Z2166,Z3559⟩,⟨Z660,Z1478,(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,(R (R Z2699 u120 120) u124 124),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4055,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u56 (R u48 Z2025 48) 56),Z3333⟩,⟨Z531,(R u82 Z1334 82),(R u48 Z2224 48),Z3595⟩,⟨Z705,(R u96 Z1528 96),(R u48 Z2453 48),Z3823⟩,⟨(R Z940 u3 3),(R u98 Z1827 98),(R u62 (R u56 Z2755 56) 62),Z3934⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4107,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u56 Z1186 56),Z2080,Z3456⟩,⟨Z590,Z1370,(R (R Z2270 u112 112) u124 124),Z3644⟩,⟨(R u7 Z735 7),(R u128 (R u96 Z1647 96) 128),Z2541,Z3860⟩,⟨(R u18 Z981 18),Z1874,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4142,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1242,(R u34 Z2126 34),Z3506⟩,⟨Z622,(R u96 Z1425 96),(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),Z2630,Z3883⟩,⟨Z1037,(R u34 Z1918 34),(R u62 (R u60 Z2977 60) 62),Z3985⟩⟩⟩,⟨⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u18 Z1095 18),(R (R Z2005 u111 111) u119 119),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R (R Z506 u66 66) u73 73),(R u18 Z1299 18),(R Z2191 u59 59),Z3575⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u82 Z907 82),Z1799,Z2710,Z3918⟩⟩,⟨⟨⟨Z251,Z4060,Z251,Z251⟩,(R u7 Z1132 7),Z2041,Z3341⟩,⟨Z545,Z1343,(R u48 Z2230 48),Z3603⟩,⟨Z715,(R u96 Z1538 96),(R (R u48 Z2459 48) u64 64),Z3829⟩,⟨Z950,(R u98 Z1839 98),(R u62 (R u56 Z2767 56) 62),Z3941⟩⟩,⟨⟨⟨(R u7 (R Z322 u3 3) 7),Z4114,(R u7 (R Z322 u3 3) 7),(R u7 (R Z322 u3 3) 7)⟩,(R u56 Z1201 56),Z2089,Z3463⟩,⟨Z600,(R (R Z1392 u95 95) u123 123),Z2283,Z3665⟩,⟨(R (R Z772 u71 71) u111 111),(R u128 (R u96 Z1652 96) 128),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨(R u82 Z997 82),Z1881,(R (R Z2933 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u34 Z2135 34),Z3524⟩,⟨Z630,(R u96 Z1437 96),(R u62 (R u48 Z2332 48) 62),Z3722⟩,⟨(R u96 Z806 96),Z1751,(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z1046,(R u98 Z1936 98),(R (R Z3013 u124 124) u126 126),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4042,(R u67 Z175 67),(R u67 Z175 67)⟩,(R u82 Z1108 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3318⟩,⟨Z513,(R u82 Z1316 82),Z2198,Z3582⟩,⟨Z681,Z1500,(R u63 Z2396 63),Z3789⟩,⟨(R u82 Z914 82),(R u34 Z1803 34),(R (R Z2726 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,(R Z1151 u55 55),Z2064,Z3385⟩,⟨(R u67 Z555 67),Z1349,(R u48 Z2236 48),Z3620⟩,⟨Z721,(R u63 Z1568 63),Z2499,Z3833⟩,⟨(R u67 Z960 67),Z1854,(R (R Z2805 u120 120) u126 126),Z3947⟩⟩,⟨⟨⟨Z365,Z4119,Z365,Z365⟩,Z1214,Z2102,Z3489⟩,⟨Z612,(R u60 Z1398 60),(R Z2300 u61 61),Z3680⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨(R u82 Z1009 82),(R (R Z1901 u69 69) u97 97),Z2958,Z3971⟩⟩,⟨⟨(R u1 Z421 1),Z1265,(R u98 Z2151 98),Z3539⟩,⟨Z634,Z1453,(R u62 (R u48 Z2341 48) 62),Z3738⟩,⟨Z814,(R Z1768 u3 3),(R u56 Z2653 56),Z3900⟩,⟨Z1058,(R u98 Z1943 98),(R u60 Z3091 60),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4024,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1076,Z1958,(R u62 Z3194 62)⟩,⟨Z460,(R (R Z1286 u73 73) u81 81),(R u98 Z2160 98),Z3547⟩,⟨Z647,(R Z1471 u61 61),Z2362,Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),Z1780,(R u60 (R u56 Z2665 56) 60),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4051,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1119 82),(R u56 (R u48 Z2019 48) 56),Z3325⟩,⟨Z524,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z702,(R u62 Z1520 62),(R u48 Z2446 48),Z3806⟩,⟨Z926,(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4103,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2074,Z3437⟩,⟨Z571,(R Z1366 u59 59),(R u60 Z2243 60),Z3639⟩,⟨(R u7 Z726 7),(R Z1574 u32 32),(R (R Z2537 u81 81) u97 97),Z3854⟩,⟨(R u18 Z971 18),Z1867,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3954⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4128,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1235,(R u34 Z2119 34),Z3498⟩,⟨Z617,(R u60 Z1414 60),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨(R u48 Z786 48),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨Z1025,(R u34 Z1911 34),Z2965,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4029,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R u18 Z1087 18),(R u7 Z1971 7),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z497,(R u18 Z1293 18),Z2170,Z3560⟩,⟨(R (R Z665 u69 69) u73 73),Z1479,(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u18 Z894 18),(R u67 Z1790 67),Z2700,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4057,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u56 (R u48 Z2028 48) 56),Z3335⟩,⟨(R Z536 u3 3),Z1337,(R u60 Z2226 60),Z3596⟩,⟨Z706,(R u96 Z1529 96),(R (R u48 Z2456 48) u64 64),Z3826⟩,⟨(R Z941 u3 3),(R u98 Z1828 98),(R u56 Z2757 56),Z3935⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4108,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u56 Z1189 56),Z2083,Z3458⟩,⟨Z591,Z1381,(R (R Z2274 u112 112) u124 124),Z3651⟩,⟨Z747,(R u128 (R u96 Z1648 96) 128),(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨(R u18 Z983 18),Z1875,(R (R u56 Z2885 56) u64 64),Z3961⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4143,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1247,(R u34 Z2128 34),Z3510⟩,⟨Z625,(R u96 Z1426 96),Z2329,Z3718⟩,⟨(R u48 Z795 48),(R u98 Z1742 98),Z2636,Z3884⟩,⟨Z1038,(R u34 Z1922 34),(R u62 (R u60 Z2978 60) 62),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4038,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1100,(R (R Z2006 u71 71) u111 111),(R u63 Z3246 63)⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1303 18),(R Z2193 u59 59),Z3577⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨(R u82 Z909 82),(R u34 Z1800 34),(R (R Z2721 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨Z262,Z4062,Z262,Z262⟩,(R u7 Z1135 7),Z2044,Z3352⟩,⟨(R u67 Z546 67),Z1344,(R u60 Z2231 60),Z3609⟩,⟨Z717,(R u96 Z1540 96),(R (R u48 Z2460 48) u64 64),Z3830⟩,⟨(R u67 Z951 67),(R u98 Z1840 98),(R u62 (R u56 Z2768 56) 62),Z3943⟩⟩,⟨⟨⟨(R u7 (R Z323 u3 3) 7),Z4116,(R u7 (R Z323 u3 3) 7),(R u7 (R Z323 u3 3) 7)⟩,(R Z1203 u32 32),Z2091,Z3465⟩,⟨Z605,(R (R Z1393 u95 95) u123 123),Z2285,Z3670⟩,⟨(R (R Z773 u95 95) u111 111),(R u96 (R Z1653 u95 95) 96),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u82 Z998 82),Z1886,(R (R Z2934 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4153,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1259,(R u34 Z2137 34),Z3525⟩,⟨Z631,(R Z1444 u124 124),(R u48 Z2333 48),Z3733⟩,⟨Z808,Z1752,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨Z1048,(R u98 Z1937 98),(R (R Z3017 u124 124) u126 126),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z4043,(R u67 Z176 67),(R u67 Z176 67)⟩,(R u82 Z1109 82),Z2011,Z3319⟩,⟨Z515,(R u82 Z1319 82),Z2205,Z3585⟩,⟨Z694,(R u62 Z1507 62),(R u63 Z2398 63),Z3791⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1810 34),Z2732,Z3924⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,Z1156,Z2065,Z3412⟩,⟨(R u67 Z556 67),Z1355,(R u60 Z2239 60),Z3632⟩,⟨Z722,(R u63 Z1569 63),Z2511,Z3835⟩,⟨Z961,Z1855,(R u56 Z2871 56),Z3949⟩⟩,⟨⟨⟨Z391,Z4121,Z391,Z391⟩,(R u96 Z1216 96),(R (R Z2112 u73 73) u97 97),Z3491⟩,⟨Z613,Z1402,(R Z2302 u61 61),Z3682⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),Z2594,Z3875⟩,⟨(R u82 Z1010 82),(R (R Z1903 u69 69) u97 97),(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨(R u1 Z423 1),Z1268,(R u98 Z2152 98),Z3540⟩,⟨Z637,Z1455,(R u48 Z2342 48),Z3739⟩,⟨(R u96 Z815 96),(R Z1769 u3 3),(R u56 Z2654 56),Z3901⟩,⟨Z1064,(R u98 Z1944 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4026,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u18 Z1077 18),Z1959,(R u62 Z3195 62)⟩,⟨Z471,(R (R Z1287 u73 73) u81 81),(R u98 Z2161 98),Z3551⟩,⟨Z648,(R Z1472 u61 61),Z2364,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R u67 Z1781 67),(R u56 Z2666 56),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4053,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1120 82),(R u48 Z2020 48),Z3327⟩,⟨Z525,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨Z703,(R Z1521 u32 32),(R u48 Z2448 48),Z3808⟩,⟨Z935,Z1824,(R (R Z2752 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4104,(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2076,Z3439⟩,⟨Z587,(R Z1367 u59 59),Z2253,Z3641⟩,⟨Z727,(R u128 (R u96 Z1645 96) 128),(R (R Z2538 u81 81) u97 97),Z3858⟩,⟨(R u18 Z972 18),Z1868,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4130,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1236,(R u34 Z2122 34),Z3500⟩,⟨Z618,(R Z1415 u32 32),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z788,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨Z1027,(R u34 Z1916 34),(R u62 (R u60 Z2966 60) 62),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u71 71),Z4031,(R (R u67 Z139 67) u71 71),(R (R u67 Z139 67) u71 71)⟩,(R u18 Z1089 18),(R Z1979 u55 55),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z498,(R u18 Z1296 18),Z2174,Z3572⟩,⟨(R (R Z666 u69 69) u73 73),Z1481,(R (R Z2381 u112 112) u126 126),Z3765⟩,⟨(R u18 (R Z900 u2 2) 18),(R u67 Z1791 67),Z2706,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4058,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,(R u48 Z2029 48),Z3337⟩,⟨(R u67 Z543 67),Z1341,(R u48 Z2228 48),Z3601⟩,⟨Z711,Z1532,(R u48 Z2457 48),Z3827⟩,⟨Z948,(R u98 Z1836 98),(R u62 Z2761 62),Z3937⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4109,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u56 Z1192 56),Z2086,Z3460⟩,⟨Z593,(R (R Z1389 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3654⟩,⟨Z751,(R u128 (R u96 Z1650 96) 128),(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨(R u18 Z985 18),Z1877,Z2912,Z3963⟩⟩,⟨⟨⟨Z405,Z4144,Z405,Z405⟩,Z1248,(R u34 Z2131 34),Z3517⟩,⟨Z627,Z1428,(R u48 Z2330 48),Z3719⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z1043,Z1929,Z3001,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4039,(R u67 Z172 67),(R u67 Z172 67)⟩,(R u82 Z1103 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1306 18),(R Z2195 u59 59),Z3578⟩,⟨Z674,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2392 48) 63),Z3786⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R (R Z2722 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4079,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u7 Z1137 7),(R (R Z2058 u112 112) u120 120),Z3380⟩,⟨(R u67 Z547 67),Z1346,(R u60 Z2233 60),Z3612⟩,⟨Z718,(R Z1551 u126 126),(R (R u48 Z2461 48) u64 64),Z3831⟩,⟨Z952,(R u98 Z1841 98),(R u62 Z2773 62),Z3944⟩⟩,⟨⟨⟨Z353,Z4117,Z353,Z353⟩,(R u96 Z1210 96),Z2093,Z3467⟩,⟨Z607,Z1394,(R Z2297 u61 61),Z3672⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u82 Z1000 82),Z1892,(R (R Z2935 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4155,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u98 Z2145 98),Z3531⟩,⟨Z632,Z1447,(R u62 Z2337 62),Z3735⟩,⟨(R u96 Z809 96),Z1754,Z2647,Z3897⟩,⟨Z1051,(R u98 Z1938 98),(R u60 Z3085 60),Z4007⟩⟩⟩,⟨⟨⟨⟨Z184,Z4044,Z184,Z184⟩,(R u82 Z1113 82),(R u48 Z2013 48),Z3321⟩,⟨Z518,(R u82 Z1322 82),Z2211,Z3586⟩,⟨Z695,(R u62 Z1509 62),(R u63 Z2399 63),Z3801⟩,⟨Z917,(R u34 Z1811 34),Z2745,Z3926⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4091,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1176 u71 71) u95 95),Z2067,Z3417⟩,⟨Z557,Z1358,(R u60 (R u48 Z2240 48) 60),Z3633⟩,⟨Z723,(R u63 Z1571 63),Z2512,Z3837⟩,⟨(R u67 Z962 67),Z1860,(R u56 Z2872 56),Z3950⟩⟩,⟨⟨⟨Z395,Z4125,Z395,Z395⟩,(R u96 Z1222 96),(R (R Z2114 u73 73) u97 97),Z3493⟩,⟨Z614,(R u60 Z1403 60),Z2309,Z3683⟩,⟨Z778,(R u34 Z1719 34),Z2598,Z3876⟩,⟨(R u82 Z1011 82),Z1905,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨(R u1 Z424 1),Z1274,(R u98 Z2154 98),Z3543⟩,⟨Z638,Z1464,(R u62 (R u48 Z2343 48) 62),Z3756⟩,⟨(R u96 Z817 96),Z1777,(R u60 Z2655 60),Z3902⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1948 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z4020⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
