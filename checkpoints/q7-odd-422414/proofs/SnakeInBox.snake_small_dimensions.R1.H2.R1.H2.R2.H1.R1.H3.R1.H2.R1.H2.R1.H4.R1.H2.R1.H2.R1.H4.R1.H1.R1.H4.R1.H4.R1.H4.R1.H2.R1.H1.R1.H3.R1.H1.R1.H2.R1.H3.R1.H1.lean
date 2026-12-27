import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 126456320278586) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 12684992683) (lf 113813011087502) (lf 3187075)) (node (node (lf 3422773267) (lf 16913399932) (lf 3422773267) (lf 3422773267)) (lf 133053390684339) (lf 123709622509769) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 103916399648939) (lf 133056343867619) (lf 3473779)) (node (lf 1482925) (lf 56630687899719) (lf 8855504637150434525356) (lf 16107405340))) (node (node (node (lf 13490135177) (lf 126457662455886) (lf 13490135177) (lf 13490135177)) (lf 11142112670088899674126) (lf 133605092925651) (lf 3375385)) (node (lf 47832446984211) (lf 12685058197) (lf 121510733439131) (lf 3211601)) (node (lf 18144022454287) (lf 4094074909) (lf 1612345298024710182) (lf 3408255)) (node (lf 15503532199) (lf 860233) (lf 134156727894226) (lf 128653464518686))) (node (node (node (lf 1171471) (lf 136354072559706) (lf 1171471) (lf 1171471)) (lf 3288670225) (lf 16443449557) (lf 3309861)) (node (lf 119309428007061) (lf 828762948696850582) (lf 139103322218715) (lf 3539291)) (node (lf 1318945) (lf 516151) (lf 136904835915977) (lf 126453501706256)) (node (lf 11879653513) (lf 99740291233316286277107722) (lf 9150688575524852891828) (lf 16912449571))) (node (node (node (lf 11745353871) (lf 16241279077) (lf 11745353871) (lf 11745353871)) (lf 63225610018867) (lf 119311441748119) (lf 3309875)) (node (lf 50029859659787) (lf 101717107974297) (lf 6376087631) (lf 3228009)) (node (lf 123705863954577) (lf 1441185969377509408) (lf 129758144315562) (lf 15369175064)) (node (lf 102816082665643) (lf 14832738507) (lf 1711436585663037532) (lf 12214362166)))) (node (node (node (node (lf 1630345) (lf 136351925076026) (lf 1630345) (lf 1630345)) (lf 11879686285) (lf 184723054329872) (lf 3285391)) (node (lf 29139004497941) (lf 7852171315) (lf 119311441666201) (lf 3522881)) (node (lf 103914386186381) (lf 103366643826858) (lf 893029) (lf 3252619)) (node (lf 1368103) (lf 127007486189767) (lf 132507057856689) (lf 10603487262))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 133055269994707) (lf 3522845)) (node (lf 100615985504407) (lf 31339772796967) (lf 120960977617050) (lf 3293523)) (node (lf 86441664369572614550798350) (lf 8389107741) (lf 127558852821158) (lf 3539327)) (node (lf 15503646887) (lf 15638143177) (lf 2007157) (lf 138549069316126))) (node (node (node (lf 43433863553039) (lf 15436873830) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 16443416725) (lf 3309863)) (node (lf 7969822190145161576596) (lf 3825655861) (lf 139103053766861) (lf 3318163)) (node (lf 2214846489) (lf 4228341807) (lf 1925227) (lf 136349106503696)) (node (lf 15637749897) (lf 129207314800843) (lf 1693419988130267224) (lf 117659421818926))) (node (node (node (lf 2214731791) (lf 16912449637) (lf 2214731791) (lf 2214731791)) (lf 63225878470707) (lf 972895731106496662) (lf 3473719)) (node (lf 85232590957988797898440714) (lf 136901614297241) (lf 6375989279) (lf 3391851)) (node (lf 123705863905425) (lf 680003) (lf 68726792478797) (lf 136349643374616)) (node (lf 102266259734699) (lf 14832738445) (lf 16980549821) (lf 15033876534)))) (node (node (node (node (lf 1368215) (lf 15704342595) (lf 1368215) (lf 1368215)) (lf 15906218125) (lf 63227623530515) (lf 3416479)) (node (lf 116560313417877) (lf 7852236853) (lf 9150593986187843240136) (lf 3227973)) (node (lf 6936696433977169445004) (lf 1548349) (lf 1941733) (lf 3539321)) (node (lf 56628540203047) (lf 15503794375) (lf 64329148424243) (lf 10603749406))) (node (node (node (lf 5033517067) (lf 126458199326806) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 7852433491) (lf 3473695)) (node (lf 118209782161559) (lf 11437260579666835947558) (lf 68725718605909) (lf 3424599)) (node (lf 88521357615247) (lf 103916399599773) (lf 1908841) (lf 100065222246416)) (node (lf 3825606697) (lf 1663051) (lf 68727329415221) (lf 13825064995))) (node (node (node (lf 43433863667727) (lf 16644833400) (lf 43433863667727) (lf 43433863667727)) (lf 132503030800529) (lf 52232641470487) (lf 3359023)) (node (lf 1269787) (lf 8120639543) (lf 123709890863261) (lf 3309923)) (node (lf 2214830097) (lf 4228243487) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 58827026571307) (lf 128657491869899) (lf 16712114361) (lf 15369355310))) (node (node (node (lf 792713258540826760) (lf 133056342933606) (lf 792713258540826760) (lf 792713258540826760)) (lf 92487031301390908245950482) (lf 66526426882133) (lf 3391803)) (node (lf 120409073901723) (lf 33539064487979) (lf 123709823844512) (lf 3244397)) (node (lf 319523) (lf 1679561) (lf 139104396091627) (lf 100066027552796)) (node (lf 1417261) (lf 5302181903) (lf 2072825) (lf 16107618358)))) (node (node (node (node (lf 10268844169) (lf 119860592590926) (lf 10268844169) (lf 10268844169)) (lf 26941189349391) (lf 102157552558725185994768402) (lf 3547567)) (node (lf 47830836387863) (lf 16443154611) (lf 12765570287955625001034) (lf 3244363)) (node (lf 8117414155484147122316) (lf 8389107771) (lf 56631493189671) (lf 3391869)) (node (lf 11745435815) (lf 15503909063) (lf 1666395090623021106) (lf 15033679902))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 14832804051) (lf 3178789)) (node (lf 14429905047) (lf 100617327796375) (lf 12839352759550854397980) (lf 3391835)) (node (lf 87971601793174) (lf 139100905906333) (lf 13282196222757233557544) (lf 117657408552976)) (node (lf 11879653543) (lf 50033081278475) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 13892722831) (lf 15704342629) (lf 13892722831) (lf 13892722831)) (lf 1080961229026295952) (lf 12617996333166656897046) (lf 3522863)) (node (lf 50031738724379) (lf 8120639541) (lf 9298167940976811278492) (lf 3424615)) (node (lf 88521357631633) (lf 3825606689) (lf 129207851638955) (lf 117657945423896)) (node (lf 58827026554891) (lf 7315497035) (lf 136904835801273) (lf 133052584837166))) (node (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 133603213615283) (lf 66526426767385) (lf 3522875)) (node (lf 1286173) (lf 11584834534455804051498) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 10773348927599370633250) (lf 1876173) (lf 139104127639725) (lf 15033663516)) (node (lf 4094042157) (lf 52232104501263) (lf 2040033) (lf 119859250413626))))) (node (node (node (node (node (lf 1171593) (lf 128655343566906) (lf 1171593) (lf 1171593)) (lf 11611234445) (lf 13893189774) (lf 3195139)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 136904298930391) (lf 3440961)) (node (lf 103914654638235) (lf 103916399648923) (lf 133056612303075) (lf 3539315)) (node (lf 1876141) (lf 56630687948871) (lf 9298226494919463764140) (lf 133051376877596))) (node (node (node (lf 92919001391241) (lf 128656685744206) (lf 92919001391241) (lf 92919001391241)) (lf 11142112670088899641358) (lf 133605361361107) (lf 3490073)) (node (lf 47832447049751) (lf 16443220149) (lf 121510733373595) (lf 3342673)) (node (lf 18144022421519) (lf 8389107765) (lf 128108608413863) (lf 3441023)) (node (lf 12282355879) (lf 7047159881) (lf 134156727894194) (lf 16107421726))) (node (node (node (lf 17043571204107) (lf 138553095848026) (lf 17043571204107) (lf 17043571204107)) (lf 11215841098488869093392) (lf 14564368533) (lf 3326245)) (node (lf 119309428072601) (lf 101167352037526) (lf 123709890977949) (lf 3178845)) (node (lf 18144022470681) (lf 516143) (lf 136904835915945) (lf 128652524994576)) (node (lf 15637815465) (lf 120410416455883) (lf 9298276040562678857908) (lf 100067235512366))) (node (node (node (lf 13892837519) (lf 16242221170) (lf 13892837519) (lf 13892837519)) (lf 63225878454323) (lf 119311441649815) (lf 3359031)) (node (lf 50031738740763) (lf 136901614297269) (lf 6376087583) (lf 3309929)) (node (lf 88521223381137) (lf 1441184869865881632) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 129204361732267) (lf 15906480331) (lf 1711436585663037500) (lf 113261912113206)))) (node (node (node (node (lf 1237135) (lf 138550948364346) (lf 1237135) (lf 1237135)) (lf 15906250925) (lf 1728595) (lf 3293443)) (node (lf 99516339658901) (lf 4094107701) (lf 136903762043033) (lf 3547567)) (node (lf 121508719730843) (lf 103366643826842) (lf 958565) (lf 3375481)) (node (lf 30239724216359) (lf 13893181639) (lf 16175145137) (lf 95668115193886))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 133055538430163) (lf 3359007)) (node (lf 118208171548823) (lf 31339772796951) (lf 120960977551514) (lf 3342675)) (node (lf 86441664369572614550765582) (lf 95509714816837451367415836) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 1384489) (lf 14564270217) (lf 68727597867123) (lf 11677319203))) (node (node (node (lf 25840603750411) (lf 15705309290) (lf 25840603750411) (lf 25840603750411)) (lf 132503030849705) (lf 1761367) (lf 3162411)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 121510733389981) (lf 3514795)) (node (lf 2214846481) (lf 4228341791) (lf 59930564976683) (lf 138548129792016)) (node (lf 8560118009301034123400) (lf 119860593524939) (lf 1693419988130267192) (lf 119858445107246))) (node (node (node (lf 3288473615) (lf 16913309820) (lf 3288473615) (lf 3288473615)) (lf 63225610002451) (lf 118761685827734) (lf 3506487)) (node (lf 102815008792731) (lf 1116994424628740264) (lf 15101305049) (lf 3441003)) (node (lf 1008894837821505688) (lf 811075) (lf 68726792478765) (lf 138548666662936)) (node (lf 128654538801323) (lf 15906480269) (lf 1139544861982818492) (lf 12214640694)))) (node (node (node (node (lf 1630359) (lf 1966147) (lf 1630359) (lf 1630359)) (lf 8707709976289488486540) (lf 63228026216531) (lf 3449251)) (node (lf 1237015) (lf 12416622771) (lf 9150593986187708924056) (lf 3293509)) (node (lf 8117288054694580748428) (lf 4094124085) (lf 2007269) (lf 3187075)) (node (lf 10847144907794660253730) (lf 127008023109831) (lf 1666395641519816786) (lf 113260301500446))) (node (node (node (lf 15944059559947) (lf 16107880534) (lf 15944059559947) (lf 15944059559947)) (lf 96768768655502) (lf 6241853525) (lf 3490079)) (node (lf 12282224791) (lf 11437260579666835947542) (lf 68725718605901) (lf 3490135)) (node (lf 88521357582479) (lf 139100906021037) (lf 66527500755017) (lf 102264245534736)) (node (lf 3288670217) (lf 50033081294923) (lf 68727597867093) (lf 14630469667))) (node (node (node (lf 9961593105863934074890) (lf 16913268860) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 797232803100295312) (lf 47834326425623) (lf 3408175)) (node (lf 32437673631771) (lf 66524279136297) (lf 139103322218653) (lf 3342691)) (node (lf 2214797329) (lf 4094107697) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 58827831877675) (lf 1679437) (lf 136905641238745) (lf 126455514972206))) (node (node (node (lf 792721505079378060) (lf 136354877866086) (lf 792721505079378060) (lf 792721505079378060)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3440955)) (node (lf 119857371906203) (lf 33539064487963) (lf 1859683) (lf 3309933)) (node (lf 352291) (lf 1745097) (lf 132507057873101) (lf 102265050841116)) (node (lf 3288703019) (lf 52232104534087) (lf 2072817) (lf 136351656640566)))) (node (node (node (node (lf 11342585993) (lf 15034073166) (lf 11342585993) (lf 11342585993)) (lf 26941189316623) (lf 102158438002440724053245970) (lf 3383707)) (node (lf 47832447000599) (lf 12685090997) (lf 12765570287955625000986) (lf 3342667)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 1612345848116297798) (lf 3416479)) (node (lf 127005338443943) (lf 1646665) (lf 134706483716307) (lf 10604027934))) (node (node (node (lf 112711552966797) (lf 15369715802) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 16443416787) (lf 3195173)) (node (lf 1253401) (lf 828762948696850582) (lf 12839492372788570325020) (lf 3440987)) (node (lf 87971601793166) (lf 1135011022429913260) (lf 136905372803303) (lf 119856431841296)) (node (lf 12416524455) (lf 58829174300683) (lf 139104664576213) (lf 1966115))) (node (node (node (lf 96217938927759) (lf 15705350250) (lf 96217938927759) (lf 96217938927759)) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3211569)) (node (lf 32437673615379) (lf 3825541145) (lf 9298154428528259072156) (lf 3457383)) (node (lf 123705863954589) (lf 1441185969646010416) (lf 129758144512202) (lf 119856968712216)) (node (lf 90067113590792198824411146) (lf 761933) (lf 2072701) (lf 136351119769646))) (node (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 123709622509781) (lf 3277117)) (node (lf 33537319477275) (lf 11584834534455804051482) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 1417385) (lf 125358554317000) (lf 130307900154029) (lf 15369207836)) (node (lf 7315267629) (lf 12322848423038629232654) (lf 1974497) (lf 15033909306))))) (node (node (node (node (node (lf 1237129) (lf 16107651130) (lf 1237129) (lf 1237129)) (lf 15906218155) (lf 13893157006) (lf 3227907)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 3825639475) (lf 123709622509721) (lf 3473729)) (node (lf 121506840682651) (lf 103916399583387) (lf 827491) (lf 3277173)) (node (lf 1876149) (lf 12027664488512367419458) (lf 9298240007367613317292) (lf 136349911810076))) (node (node (node (lf 110511187435657) (lf 16107814990) (lf 110511187435657) (lf 110511187435657)) (lf 11142112669538808283150) (lf 133605361377491) (lf 3522841)) (node (lf 10256777044238889312274) (lf 9002857885867424759956) (lf 120410684874907) (lf 3162451)) (node (lf 17044242358287) (lf 4094009373) (lf 127008828350631) (lf 3473791)) (node (lf 127005875364007) (lf 14564270279) (lf 134156727763122) (lf 133051511095326))) (node (node (node (lf 25840603766799) (lf 1835109) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 16443482325) (lf 3162407)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 139103053766869) (lf 3244381)) (node (lf 2214846493) (lf 516127) (lf 9150634525732254580904) (lf 16107307024)) (node (lf 12416524425) (lf 129206509478091) (lf 2039929) (lf 102266258800686))) (node (node (node (lf 13892968591) (lf 16643981413) (lf 13892968591) (lf 13892968591)) (lf 63225475784723) (lf 118761685926086) (lf 3408183)) (node (lf 50031738707987) (lf 101717107875993) (lf 6376054863) (lf 3342697)) (node (lf 123705863938201) (lf 581699) (lf 129207784521898) (lf 128653061865496)) (node (lf 129205167038635) (lf 13758980237) (lf 1711436585662906428) (lf 117659958689846)))) (node (node (node (node (lf 1368207) (lf 14630469699) (lf 1368207) (lf 1368207)) (lf 12684992653) (lf 50033618231379) (lf 3326211)) (node (lf 117108525703317) (lf 7852204085) (lf 123709622493337) (lf 3178821)) (node (lf 121508719763613) (lf 103366643761306) (lf 1876195) (lf 3424633)) (node (lf 56628003282983) (lf 127008023060679) (lf 132506990739632) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 15034138710) (lf 2885902347) (lf 2885902347)) (lf 792729753094504590) (lf 5973385299) (lf 3408159)) (node (lf 12282175639) (lf 31339772698647) (lf 120410617757850) (lf 3359063)) (node (lf 86441664369572064459407374) (lf 103916399665309) (lf 127558852591782) (lf 85771570872336)) (node (lf 3288670247) (lf 15638012041) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 1966304) (lf 43432789794827) (lf 43432789794827)) (lf 132503030849681) (lf 48934106587159) (lf 3244331)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 139103053766813) (lf 3162467)) (node (lf 18143888220177) (lf 4228309039) (lf 58830516477995) (lf 85772107743256)) (node (lf 1400875) (lf 128656686547147) (lf 1693419988130136120) (lf 15033810990))) (node (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878437907) (lf 118211594469526) (lf 3522871)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 15101304993) (lf 3457387)) (node (lf 1008894837821472912) (lf 696397) (lf 13429720636300764741676) (lf 86871887822876)) (node (lf 128655344107691) (lf 1062970472097464460) (lf 778303) (lf 126456051843126)))) (node (node (node (node (lf 1630375) (lf 16241279043) (lf 1630375) (lf 1630375)) (lf 1433647) (lf 50033618214931) (lf 3482023)) (node (lf 17044108140563) (lf 12685058227) (lf 1794139) (lf 3342661)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 1892455) (lf 3219847)) (node (lf 10847144912192706764834) (lf 14430101703) (lf 1666395641519816754) (lf 117658348077086))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 96218677297294) (lf 7852499029) (lf 3522847)) (node (lf 14429708439) (lf 11437260579666835849238) (lf 68725718605853) (lf 3539287)) (node (lf 87421577519247) (lf 139100906021021) (lf 66527500754985) (lf 9664225296)) (node (lf 7046832169) (lf 58829174317131) (lf 68727597867061) (lf 1835043))) (node (node (node (lf 10671497359) (lf 15435874405) (lf 10671497359) (lf 10671497359)) (lf 1080961229026328744) (lf 52232641372183) (lf 3440943)) (node (lf 50029859676187) (lf 66524279136281) (lf 9298167940976811344076) (lf 3359079)) (node (lf 10625473221738958618640) (lf 4094107681) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 32438747488267) (lf 630859) (lf 16712016089) (lf 128654538260526))) (node (node (node (lf 792721505079378056) (lf 138553901154406) (lf 792721505079378056) (lf 792721505079378056)) (lf 102816619602099) (lf 66526426882073) (lf 3473723)) (node (lf 119859250954395) (lf 33539064422427) (lf 63229100089443) (lf 3342701)) (node (lf 417827) (lf 1876169) (lf 132507057873069) (lf 113260167282716)) (node (lf 4094009387) (lf 43435743043599) (lf 2072801) (lf 138550679928886)))) (node (node (node (node (lf 13490069641) (lf 13825253454) (lf 13490069641) (lf 13490069641)) (lf 25841409253391) (lf 102158438020455122562727954) (lf 3244303)) (node (lf 30238650327059) (lf 12416622741) (lf 12765570287955624935450) (lf 3457359)) (node (lf 1302559) (lf 68723570860077) (lf 1612345848116297766) (lf 3359103)) (node (lf 12282306727) (lf 5973286983) (lf 134706483585203) (lf 15369224222))) (node (node (node (lf 112161729937549) (lf 126458467762266) (lf 112161729937549) (lf 112161729937549)) (lf 3288719377) (lf 14295916693) (lf 3227941)) (node (lf 84628054252200188107210772) (lf 101167352135846) (lf 123709890978005) (lf 3473755)) (node (lf 87971601760398) (lf 1135011022027194524) (lf 132506789404873) (lf 15033565200)) (node (lf 15637749927) (lf 58829979607051) (lf 139104664576181) (lf 16241279011))) (node (node (node (lf 113810124972175) (lf 1966181) (lf 113810124972175) (lf 113810124972175)) (lf 1466419) (lf 12617996332616565440534) (lf 3162419)) (node (lf 50029859659795) (lf 8120639529) (lf 9298167940976408625308) (lf 3539303)) (node (lf 88521357598865) (lf 1441185969646010400) (lf 129758144512170) (lf 15033630744)) (node (lf 90068884478223274941366282) (lf 893005) (lf 68727329366109) (lf 138550143057966))) (node (node (node (lf 3422740499) (lf 16242311282) (lf 3422740499) (lf 3422740499)) (lf 102266796671155) (lf 136903762043093) (lf 3350935)) (node (lf 51129505521691) (lf 11584834534455803985946) (lf 133606435250403) (lf 3391859)) (node (lf 1482921) (lf 1630279) (lf 132507057627309) (lf 126454307012636)) (node (lf 7315365933) (lf 13893189830) (lf 138555110064352) (lf 12483076154))))) (node (node (node (node (node (lf 1368201) (lf 133053390143546) (lf 1368201) (lf 1368201)) (lf 12685025453) (lf 113813011087502) (lf 3260675)) (node (node (lf 15944596496403) (lf 138555109113976) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 136903762043081) (lf 3506497)) (node (lf 103914386186389) (lf 102816351084699) (lf 860261) (lf 3342709)) (node (lf 125356406571176) (lf 118211393167559) (lf 16175177961) (lf 138548935098396))) (node (node (node (lf 1812062219) (lf 133054732320846) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 119861130461395) (lf 3244315)) (node (lf 10671562903) (lf 1499191) (lf 120960977617098) (lf 3277139)) (node (lf 86441664369572614550798358) (lf 8389107757) (lf 127558852821190) (lf 3506559)) (node (lf 15503581351) (lf 15638012103) (lf 133605831098546) (lf 136350046027806))) (node (node (node (lf 43432789811215) (lf 1876192) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849709) (lf 14832803989) (lf 3211559)) (node (lf 7969714099905612644488) (lf 1515577) (lf 121510733455517) (lf 3342685)) (node (lf 18144022437905) (lf 4228341815) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 15637881001) (lf 129207314784459) (lf 66528305946681) (lf 113261375242286))) (node (node (node (lf 113811198828687) (lf 16644874360) (lf 113811198828687) (lf 113811198828687)) (lf 32439284424723) (lf 118761685926038) (lf 3424567)) (node (lf 50031738707979) (lf 136901614297257) (lf 6376054815) (lf 3359083)) (node (lf 123705863938193) (lf 614467) (lf 1941613) (lf 16107372568)) (node (lf 129205167055019) (lf 15906611405) (lf 1711436585126035516) (lf 119858981978166)))) (node (node (node (node (lf 1630351) (lf 1835075) (lf 1630351) (lf 1630351)) (lf 15906349229) (lf 63227757764691) (lf 3350935)) (node (lf 116560313385109) (lf 4094074901) (lf 123709622395033) (lf 3195205)) (node (lf 121506572181645) (lf 102816283967642) (lf 1908965) (lf 3449251)) (node (lf 56628540153895) (lf 14430052551) (lf 1990771) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 14362124374) (lf 5033385995) (lf 5033385995)) (lf 96768768688294) (lf 6241820755) (lf 3440927)) (node (lf 14429659287) (lf 30239992635415) (lf 1810525) (lf 3408215)) (node (lf 88521357615255) (lf 139100906021045) (lf 127008761233574) (lf 86871082516496)) (node (lf 3825541159) (lf 1044953874296258696) (lf 68727329415253) (lf 12482723875))) (node (node (node (lf 43433863536651) (lf 16242180210) (lf 43433863536651) (lf 43433863536651)) (lf 132503030833297) (lf 52232775721031) (lf 3309867)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 123709890928797) (lf 3228003)) (node (lf 2214830105) (lf 4228309023) (lf 1630362445917470794) (lf 86871619387416)) (node (lf 32438747504683) (lf 128657491853515) (lf 1693419987324829752) (lf 11677769774))) (node (node (node (lf 720655664502898824) (lf 16108011622) (lf 720655664502898824) (lf 720655664502898824)) (lf 92484965266054652776169490) (lf 1777753) (lf 3359035)) (node (lf 120409073885339) (lf 1531963) (lf 15101272225) (lf 3178861)) (node (lf 1008894837687255184) (lf 11953940565911115726914) (lf 13429788191944442740780) (lf 95667980976156)) (node (lf 128655344124075) (lf 1695823) (lf 25636356158) (lf 128655075131446)))) (node (node (node (node (lf 891803995751956616) (lf 117661569302606) (lf 891803995751956616) (lf 891803995751956616)) (lf 26941189349415) (lf 63227757748243) (lf 3514795)) (node (lf 30238650343447) (lf 12148170901) (lf 51133398278219) (lf 3211591)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 57731273482279) (lf 3375485)) (node (lf 100617059377319) (lf 15503843527) (lf 1666395641519685682) (lf 119857371365406))) (node (node (node (lf 95118293082253) (lf 15034171482) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 14564368595) (lf 3244321)) (node (lf 118209782210711) (lf 11437260579116744491030) (lf 68725718491165) (lf 3359067)) (node (lf 720663361889681550) (lf 139100905971869) (lf 13282128667113555558440) (lf 113259361976336)) (node (lf 7046897705) (lf 58829979639883) (lf 112434676557187076642734132) (lf 15435874339))) (node (node (node (lf 11745239183) (lf 15436914790) (lf 11745239183) (lf 11745239183)) (lf 1080961229026328720) (lf 12617996333166656897094) (lf 3457327)) (node (lf 50029725442067) (lf 3825639449) (lf 9298167940976811344028) (lf 3408231)) (node (lf 88521357631641) (lf 4094042145) (lf 130307900137643) (lf 113259898847256)) (node (lf 58827831894059) (lf 6241755211) (lf 16711884985) (lf 16107552814))) (node (node (node (lf 792721505079361672) (lf 16108044394) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602945179827) (lf 66526426865689) (lf 3506491)) (node (lf 119859250970779) (lf 32439015923739) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 811043) (lf 1745101) (lf 139104127639757) (lf 119857237147676)) (node (lf 7315234859) (lf 52232104534031) (lf 2040049) (lf 113262180548666)))) (node (node (node (node (lf 11342651529) (lf 15369617486) (lf 11342651529) (lf 11342651529)) (lf 11142112670088899674150) (lf 120410953392339) (lf 3211543)) (node (lf 47830836371475) (lf 16443187381) (lf 12765570287405265141786) (lf 3490127)) (node (lf 18144022454295) (lf 68723570860061) (lf 1612345848116068390) (lf 3383707)) (node (lf 127005875314855) (lf 7047028807) (lf 133605898215603) (lf 126454441230366))) (node (node (node (lf 112161730035853) (lf 16107913306) (lf 112161730035853) (lf 112161730035853)) (lf 3288702993) (lf 14832836821) (lf 3260709)) (node (lf 84628054252200188107210760) (lf 101167352135830) (lf 123709890977997) (lf 3490139)) (node (lf 87421510402190) (lf 516155) (lf 132506789404841) (lf 15369109520)) (node (lf 12416589993) (lf 99739700883462732043010058) (lf 134706483601589) (lf 16643981347))) (node (node (node (lf 113811198713999) (lf 1966309) (lf 113811198713999) (lf 113811198713999)) (lf 32439284441139) (lf 119311441748167) (lf 3277107)) (node (lf 32437673615371) (lf 8120639513) (lf 6376087639) (lf 3211625)) (node (lf 123705863954585) (lf 1441185969645944864) (lf 1062978719843958954) (lf 10201374744)) (node (lf 90068884532266470469812234) (lf 7315628109) (lf 68727329366077) (lf 102266795671606))) (node (node (node (lf 5570224147) (lf 16644964472) (lf 5570224147) (lf 5570224147)) (lf 133053122248883) (lf 119311441764505) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 11584834533905444192282) (lf 128658297356515) (lf 3424627)) (node (lf 1876137) (lf 47834058006599) (lf 9298240007368016167084) (lf 128653330300956)) (node (lf 11879686315) (lf 113813011087502) (lf 3162371) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa444c42508c9 0x1c7c36a488b815e 0x18ae38f862a8dab 0x1c3c32a488d8cfe) (w 0x224638f867e911f 0x224e1a280e3024d 0x1a2244ac05f0805 0x1c3c31746898c32)) (q (w 0x185c34348978db2 0xc2a343c63306c2 0x1c3c386489981a2 0x101244dc6830e1b) (w 0xe54235889d8016 0x1fea450c46f113f 0x13f429348a381c6 0x229e005846a914b))) (q (q (w 0xdea454c89d08d9 0x1c7c32848ab8912 0xd0c1a087c2915b 0x20f40718800915f) (w 0x22ce39385ee9163 0x22de31988b58c2e 0x1c742f748b98256 0x1c2c45ec61b1177)) (q (w 0x230638f870a917f 0x1902337c71f0cdd 0xdbc0bc86930d92 0x22fe45f85cc9187) (w 0x1484462c6150db5 0x23260068404918f 0x224432848cb8a5e 0x230646086628ca3)))) (q (q (q (w 0xff2466c3c9094d 0xe4c1fe48cf86fa 0x234e0de854691a3 0x100a46ac425094d) (w 0xdea46bc3fd001e 0xcfc45d48d98716 0xf14201461b8c36 0x18d630c86349177)) (q (w 0x8d246dc0590809 0x237e0d188dd83ce 0xafa470c191043d 0x68c16148e384f6) (w 0x239e03288de91cb 0xc22474c0d10619 0x1be431848eb84f6 0xc5c3c048ed8cae))) (q (q (w 0x23c61be840491df 0xafa479c05d0809 0xd043ef48f58126 0x137c41b48f7867e) (w 0x38c09448f9905a 0x20dc271879891f7 0x23fe0eb822091fb 0x1f12480c14b0e79)) (q (w 0x14b2481c343067e 0x58409e4905834e 0x1976389865c920f 0x24260bc82710c72) (w 0xac2485c0b7027d 0xc641ad490d85a2 0x244614f85c2921f 0x2262489c8ed0251))))) (q (q (q (q (w 0xa4c13e48998622 0x245e337867e922b 0xdbc36287090d21 0x69429444b98972) (w 0x2466055813c8d8b 0xd7a48dc2e50189 0x1be434e491d867e 0x1a7e365869e8d3b)) (q (w 0x1a0248fc6130ccd 0x1ada490c7190e36 0x185c33b46b78e3e 0x248e38d86708cef) (w 0x19dc35f49258c5a 0x1c8e39185ee8cef 0x195a455c47f1155 0x1a1411189278c2a))) (q (q (w 0x24a6272882c8d0b 0x205e3c984e7102d 0x205c27484e50f29 0x198e38f8662902f) (w 0x19fa495c89b0b99 0x14242a7492d8cc6 0x185c335492f8a0a 0x24c631982b50cd7)) (q (w 0x18bc358c70f0d61 0x1ab638f86ac9267 0x1c9249ac91f0c5d 0x195e2f786570df2) (w 0x186432c49378446 0x24e60d282c48cb3 0x1c6249dc4c906f5 0x185c319493d8e36)))) (q (q (q (w 0x18ce16888508c2f 0x182432f493f8fd2 0xdba304c63f04e6 0x183c32149418d1a) (w 0xd043c6460f82f2 0x250e27387988c87 0x4fa4a2c5130b45 0x79c2b0494781e2)) (q (w 0x252e033813e9293 0x15724a6c9230cc9 0x1c6c35c494f89fa 0x1012357c6af12a3) (w 0x14fc29649538726 0x223c33349558336 0x1e2c1a587c48ccf 0xd441a4878e911f))) (q (q (w 0x6942964349911e 0x255e0d28234911f 0x1e1a4acc4131079 0x1c724adc319062e) (w 0x1c762f7835f1122 0xc5c3be48918652 0xca43ee495d9002 0xd0c3c5495f8ede)) (q (w 0x1a1c0954961868a 0x250c4164963868a 0x259627a87a09287 0x13d442549678f4a) (w 0x2424b5c84f12d3 0x132c089496d852e 0x1de406a883692df 0x143428985a092e3)))))) (q (q (q (q (q (w 0x88c476812a92e7 0x1b2c393497586a2 0x214c25a88368e4f 0x14f41d749778ef2) (w 0x25ee2d585cc92f3 0x1012373c71f0dcd 0x8f41b0497d872e 0x8f4342836092ff)) (q (w 0x102c25646858bda 0x1c3c37f49818762 0x1bee38f86fa8dff 0x101238fc3950809) (w 0x26161ca898380ca 0x2ac4c3c1570271 0x5ec0c082ea9313 0x94e0df82529317))) (q (q (w 0x1794490c92106b9 0x263e0c88684931b 0x19924c8c41f06f5 0xeba4c9c6fd0e36) (w 0x1c2c2e74995838e 0x160e2888582932f 0xc2a4ccc0130809 0xbea4cdc2930536)) (q (w 0x267e1ae899d922e 0x20da333c6670449 0x17fa4d0c81b09c2 0x431c89a38e26) (w 0x7440ec89a582f2 0x26a62d587a6934f 0x1c2a4d5c71b0df9 0x75c11249ad8df6)))) (q (q (q (w 0x1bf438d86d6935f 0x114422a85990a42 0x1156168887888a3 0xaea37ec9a90f51) (w 0x17fc00049a984ba 0x5420245ff8c02 0x26c62d585968c03 0xada4d9c999027d)) (q (w 0x7fc0f6494d929a 0x19c438d8652936b 0x26e63008234936f 0x26ee16782d10ed1) (w 0xd744dec91705f9 0x20240eb87da937f 0x17b413482fe9383 0x27160c882249387))) (q (q (w 0x148230cc6190cf1 0x143428046798322 0x271e031813c8a03 0x157230ac6150cd1) (w 0xf2420346698ace 0x272e1e484029393 0x273615889930b2d 0x24a447c83c91035)) (q (w 0x27461688360939f 0x1e624e9c5710ab9 0xf244eac81b09d2 0x5411949d791fa) (w 0x17b418b899e93b3 0x73433889c293b7 0x199633282310c22 0x276a4eec1e70461))))) (q (q (q (q (w 0x4c420149df84d2 0x129c262893a93c3 0x24a6494881a898b 0xaca49dc5ed1389) (w 0x1bb2496c35d125a 0x81c11846ed8df2 0x6e411846f98402 0xac430a86da938b)) (q (w 0xbea30ac5ed0a42 0x1c6c37446db84d2 0x279630c82f893c7 0xac24f3c0631341) (w 0x1c4c35249e98322 0x27ae2d5882a8d4b 0x1d124f6c3c90959 0x27c63eb89ef847a))) (q (q (w 0x11aa4f9c011027d 0xfcc29049f5870e 0x184c37486d90aaa 0x89432986550c22) (w 0xfce2f684f503ae 0x12b2308c4ef0279 0x1c3c36c4613884a 0x1ba627781388db3)) (q (w 0xdea387c4bf0955 0x12fc25349f7897e 0x27ee00a846c93f3 0x10fc1bd49fd8022) (w 0x2806033840293ff 0x280e006801507fd 0x96a502c01508d5 0x12041bd4a078302)))) (q (q (q (w 0xe542364a0988f6 0x28364d685cc9417 0x165a507c17b05d9 0x28462d585cd135a) (w 0x27da509c43906f5 0x11d42e64a15897a 0x9640bd8256942f 0x966276813a84af)) (q (w 0x20ea50cc067080d 0x1a3250dc81f09c2 0x1a361b780011346 0x268e12f82671349) (w 0x287641484e11081 0x287e3ab84e10eb5 0xb12510c4f30b45 0x9ec1874a2384f6))) (q (q (w 0x20cc2728824944b 0x20cc26f883e89cb 0x13fe28684fe944f 0x135e26b837709b1) (w 0x12aa26cc42508cd 0x222a514c4c9078e 0x11142d04a2b9156 0x28b621184a9088b)) (q (w 0xc5c4cec99d1239 0x28c61e483fc945f 0x27c2304c60902f1 0x12a2519c2370462) (w 0x49a51ac4ad07c2 0x18b251bc4e70132 0x16ac45f4a398e36 0x28f64a887209477))))))) (q (q (q (q (q (q (w 0x1a3251fc5ef0932 0x129a520c3b30772 0xca41ae4a43879a 0xa642ce85c0948b) (w 0x24ae495835c8b3b 0x1ae2523c0f10615 0x103434646b99472 0x12341bd4a39882a)) (q (w 0x34c093448f891e 0xc0394a498696 0xe4c2364a4b80ee 0x27164e28234949b) (w 0x168a527c5770ab5 0x3ac09d4a5184f6 0x1aca529c05d02b2 0xc44186466b8cd6))) (q (q (w 0x24d649a82b294ab 0x14a2200c0410801 0x1c9c3594a578a7e 0x296622d87278bde) (w 0x17ba52dc8b71125 0xb941614a5d8e42 0x1c6c3904a5f833a 0x178438cc5ef0e32)) (q (w 0x1a5634a836e8bc3 0x312390c19d030d 0xd3c3e14a618032 0x16140d08a5694c7) (w 0x542944a57830e 0x1afa533c52714cb 0x1c942f748b5916a 0x29a60a081388e4b)))) (q (q (q (w 0x2962359c6cb0d65 0x1f5a52cc0a3069e 0x18643944a6b8bf6 0x2912536c5ef05fe) (w 0x1a2c3364a6f8d12 0x17bc15987290cdb 0x29ce04d82d514e3 0x29d6232801308cd)) (q (w 0xada53bc16909e1 0x4415f4a798cda 0x28c0934a7b857a 0x29fe02a813c94fb) (w 0xb12540c1bf0585 0x67c2944a838026 0x1a46348836e950b 0x14ba543c3970a5d))) (q (q (w 0x2972469c52711a6 0xbf4338c6710e36 0x2a26151830a8e37 0xbfa545c3b111ad) (w 0xf1446b42ff81c6 0x27e61e389f8951b 0x170a349c69306dd 0x2a3e2d085a70532)) (q (w 0x29fa548c5f50f99 0x1b2c35f4a93816a 0x2a5605182b28d7f 0x156a54bc47b14e9) (w 0x3409e4a998796 0x19c633882fa9537 0xd72531ca630f15 0xf2446b489b9136))))) (q (q (q (q (w 0x2a7e21f8a74953b 0x28f62f78a3d0935 0x24aa550c0630809 0x11c0944aa385be) (w 0x2a9e00a82c4954b 0x24422e0c5130b81 0x144c2e149118a26 0x160628885808b87)) (q (w 0x16122a3c50f0a8d 0x14442bf45858a22 0x151628785448aff 0x16724f3c9e711f9) (w 0x5cc0ee459d8a26 0x14de283853683bb 0xefa1e0c3670781 0x5cc0ef43bf86ce))) (q (q (w 0x14e6283853883bf 0x9ca2dbc50b0b6d 0x5d4138427382ea 0x9be0ba826e84e3) (w 0x15b22b7c5090add 0xda420e456d8a12 0x10661b48418883b 0x76a20dc3690835)) (q (w 0x5c40ca41db82e6 0x64e0b88192832b 0x13e21c2c3650709 0x5dc27b44f982ee) (w 0x13ee0bb84fa89ef 0x297a449c4e31125 0xcfc4874a5f815a 0x24361a0890c921f)))) (q (q (q (w 0x242253ec34f14f9 0x5cc4d3490982ea 0x29061b38a40934f 0x251cc3691471) (w 0x1834000460b8c16 0x180e30180008c1b 0x2302c6050001 0x18e40bc40018c0e)) (q (w 0x18e631d81788c0f 0x5e231dc63d02f1 0x19040bc463d8c7e 0xdbe347836e82f3) (w 0x188a2f7c7290bdd 0x1a2c31246238d96 0x18a634586288c4b 0x191231fc7130d99))) (q (q (w 0x1c4c32546418e26 0x180e38a86028c8b 0xdba31cc7150c71 0x1c24367436f8e2a) (w 0x1a2e38486e08c97 0x18ea302c7090c09 0x1c24348463b8e12 0x637b80008d1f)) (q (w 0x1aa231ec6f70c79 0x1b2430546918d92 0x1a4e36486928c17 0x13e2306c67d0c19) (w 0xdac27b44f986d6 0x13ee1b584fa89ef 0x13da27cc50509f1 0x141427d44f78a0a)))))) (q (q (q (q (q (w 0x140e286850289f7 0x29f22cec43b0b39 0x139c52c467d89ce 0x1b262888a568d53) (w 0x127c22e812507f5 0x1c944a886b10d3a 0x9f2365ca5d0e46 0xe6421346cd8352)) (q (w 0x1b8600682c48d9f 0x230a37bc31706b9 0x7aa384c5330a6a 0x1c4e187830b0402) (w 0x198238ac8bd0cfd 0xf0c46b47298c16 0x111621c844494af 0x29662d1843b0b4d))) (q (q (w 0x183a53ec3cf07f9 0xec42014aa9864e 0x2ab6031897c9557 0x254a557c37f0d19) (w 0x1c541b04ab180c6 0x2ad627985a69567 0x169255bc60d0d55 0x102c55a4ab98816)) (q (w 0x9745104ab584ba 0x2aee1cc846c9443 0x2af64598617024d 0xd7255fc68906b9) (w 0x8142c24ac18e2a 0x156c562c5651587 0x23d612e88f4958f 0x1bca564c37f1481)))) (q (q (q (w 0x14da379c56d0d26 0x246236fc6390dbe 0x2d409e491982be 0x2b36059813c9597) (w 0x2b1a567c9990279 0x102c2334ad18792 0x2b561c1851a95a7 0x46a56bc6ff0d75)) (q (w 0x3c2364ad9811e 0x1f463e8818695b7 0x119a51fc3b7147d 0x183c37a4add8156) (w 0x2b7e378856c8deb 0x2b861c6853d0a4d 0x14ba571c2e1057d 0x222a572c3990352))) (q (q (w 0x13f4547488b8732 0x2ba627e855a95cf 0x168a575c0b108d5 0xaac1374aed8b7a) (w 0x2bc602a813a95df 0x16542c980850831 0x15cc1e3855a95e7 0x2bde1f2806e95eb)) (q (w 0x153a57cc0b91575 0x29d257dc3df07ae 0x183c3724afd884a 0x2c061c6846495ff) (w 0x17020e5c0230395 0xe4429745c18532 0x2c1635684589607 0x2c1e187833303d5))))) (q (q (q (q (w 0xc2a584c91114f5 0xa8c2e14b0b81de 0x2c3e11b8074961b 0x13f457483e11531) (w 0x2c4e1cc846a9623 0xc3458ac29504fd 0xe3c1bd4b17861e 0x2c6e33f83609633)) (q (w 0x2c761bb842913f1 0x247258fc3190bc5 0x2c8e18c8b218e2a 0x11aa592c38308ad) (w 0xf342554b27871e 0x2cae163835c9653 0x131e26584c706f5 0x156c2b283e71585))) (q (q (w 0x18ec32681dc9587 0x2cb605a8b1283bb 0x153a597c0b508d5 0xa4c14045dd8bba) (w 0x6a4598c2c50586 0x27c22e4b338166 0x15cc2ad4b35882e 0x121c23e837a966f)) (q (w 0x15942bd81e888fb 0x2e45894b398ab6 0x2cf621484a69677 0x247259fc31906b9) (w 0xf1c5274b418632 0x2d0e3238192949f 0x164a5a2c27f0611 0x3325a3c7230dfe)))) (q (q (q (w 0x104c5924b498046 0xc22393c727164b 0x49a5a5c27b03ca 0xf8c2534b4d812e) (w 0x9ec1854b4f87ce 0x2d4e01b806c96a3 0x29ea5aac4270b41 0x18fc3034b5784f6)) (q (w 0x2d6e1e283fc96b3 0x2d7602e81590275 0x23325afc3930a4d 0xf0c4684b61886e) (w 0x2d961e18b3c96c7 0x196a5b3c20503d1 0x100a121c2430c72 0xddc5b2465b80b2))) (q (q (w 0x2dae26384aa96d3 0x2db62d882610b29 0xff25b0c43f16c1 0xf244684b6f8712) (w 0x2cde1e28b3696e3 0x232a5b9c5ab0bc9 0x102c2364b758726 0x14d40c7851c96ef)) (q (w 0x2dee051812a96f3 0x10125bec2851211 0x18c09f4b7f8716 0x2e0e02084049703) (w 0x25f25c2c5310a59 0x117c1fe497d80b2 0xdc41bb8490970f 0x2d0e0d68b429713)))))))) (q (q (q (q (q (q (q (w 0x29f61b8838714f9 0x284a5c5c0a9057d 0x197c1374a1387c2 0x2e3e0e68554971b) (w 0x168a5c8c25d0b31 0x9a44964b9384ba 0x2e5e0d48a86972b 0x1c7a5ccc4370855)) (q (w 0xea44694b9b80b2 0x1645bf4b9d8a4e 0x2e862098458973f 0x1f325d1c41308ad) (w 0x16ac4954ba594d6 0x19de33b82fc974f 0xad25d4c25d0579 0x2a409e4bab8cda))) (q (q (w 0xea40e18546975b 0x2ec61f2803c975f 0x234a5d9c0d90935 0x69c27f4bb589fa) (w 0x4fa5dbc1e70466 0xe542354bb9816a 0x2ef62fd87f09777 0x1fa25dfc48508d5)) (q (w 0x17cc3f84bc1977a 0x2c8618b8b209787 0x1fc25e2c2df0fe5 0x1ba42354bc78bee) (w 0xc3a374c00b001e 0x441194bc983ce 0x2f360e682309797 0x101a5e3cbc70fe5)))) (q (q (q (w 0xc8c1ae4bcf894a 0xa342f24bd185b2 0x181a146c32306ba 0x2d025e9c2390476) (w 0x182a5eac319137a 0xdea5ebc0dd01c2 0xd725ecc4d1099e 0x5e216bc31305ae)) (q (w 0xc3a5edc2390476 0xc325eec30d052a 0xec42004bdf81de 0x110421b85a08803) (w 0x2f8e02b823297c3 0x2dca5f2c5fb0fd1 0x79c1864be78632 0x2fae27e8be097d3))) (q (q (w 0x109a5f6c2470461 0x2144844bef886e 0x2fce00a823497e3 0x27da5fac2df0b99) (w 0x26d411a49f7887e 0x66c29449b58466 0x2fe60ad813a97ef 0x115a5fdc0670809)) (q (w 0xf2a357c49f0d5e 0x2ff62b2855d07c6 0x2b125ffc00900dd 0xdea562cae909fa) (w 0x13f45f58a670752 0x9e42dc85a297d7 0x3006007846a8b73 0x66c1174c03827a))))) (q (q (q (q (w 0x454106803c980b 0x175c235403d8226 0x17cc3d14c078586 0x275446889429813) (w 0x302e18f876c91a3 0x30361ca805907fd 0x12a2607c5310b19 0x250a608c37b087e)) (q (w 0xe544a14c138172 0x22a44a14c1593aa 0x27544a1839513aa 0x305e13485949153) (w 0x11bc37d870b17e9 0x28ac44f85930eba 0xf0c2fb87a70dfa 0x23f44a1884707fa))) (q (q (w 0x1e942058c1513aa 0x23f4454842512d6 0x28c25fac7a31286 0x2fd447e89d5182a) (w 0x305631d869897eb 0x2e725facc0917e9 0x140c23e837b15c2 0xe4c42389d70786)) (q (w 0x10944ea8bf50f3e 0x306647e8943083e 0x2eaa60dc01108d5 0x17243f4871105aa) (w 0x1bf43ae80931826 0x11f44558a4d0f4e 0x62460d846f1832 0x140c293852f0a62)))) (q (q (q (w 0xe4c42385ed0f4a 0x30244a18bf50f3e 0x275447e83c313ae 0x109444e8a4c9757) (w 0x1e7c1c988fd1756 0x23444a189d517ea 0x214a468cbf50f3e 0x2fd62d58bab8be6)) (q (w 0x198c38585cd109a 0x26b64d685928cc7 0x882609c2170aa1 0x260c4ea4c198cb2) (w 0x3076454894308be 0xc34161820704a5 0x7340eb858d0ff6 0x94e2a785550ace))) (q (q (w 0x1bac37f8bf50b25 0x11f4428884f0816 0xdec570884912d6 0x211c20f89d50786) (w 0x22a42128503109a 0x1bae4eb894311fa 0xb5404b86630569 0x1bac12987e90322)) (q (w 0x2144006884912d6 0x2e6c3ae8ae10752 0x140c455837b08fa 0x275c1e184a51096) (w 0x109442785ed0762 0x30743e6846108de 0x23f420f884d080a 0x117c46889d5108e)))))) (q (q (q (q (q (w 0x117c1fe88a91286 0x94e4a188a913aa 0x94c4a1889f13a9 0x27f2331c06104a7) (w 0x4fc07889b5094a 0x268449483c7016a 0x7345ea46eb84a6 0x214c1198235046e)) (q (w 0x211c2f684c513fa 0x50407887fb01a2 0x24a44d080b5027a 0x2472262c66304a6) (w 0x8dc0e68317137a 0x5042f68233046a 0x17b411b8a2e9153 0xb3c3ae48d18282))) (q (q (w 0xac4319848b11fb 0x7344e18673123e 0x1fa413488d10462 0x62400a81a308d6) (w 0x1314212884f1152 0x1fec3bc80b5027a 0x17b406880f101da 0x94c33189a11252)) (q (w 0x17b4167892c898b 0x1bac2628bb8925b 0x131612986631252 0x2ee214ac2950679) (w 0x1bae12989290cc6 0x2d44fe88a90279 0x3c407687fb0ef2 0xdec20f86eb01a2)))) (q (q (q (w 0x26844948847098a 0x1992262c2530cc6 0x18cc13482b111a2 0x5c0c481a30fd2) (w 0x109424383ab109e 0xe3c09e846d08d6 0x3b43fd8779016a 0x24a42f680d101e2)) (q (w 0x131412986631342 0x23445e689c28757 0xeac5dc448784d2 0xeae33182531252) (w 0xeac3fd80f11365 0x23e2262c2530cc6 0xeac33184c50e3e 0xeac331871e898b))) (q (q (w 0x1bae5cc846a8ccb 0x4450c89cf1369 0xbbc12980b50026 0x234633183ab098a) (w 0x13d424384511299 0x9f2228c5ed04d2 0x121e2d385a10532 0x27f44168451109e)) (q (w 0xf24252884b09fe 0x5442487e91432 0x22a40c481a70346 0x4f406880ed0ef2) (w 0x198c12988d1027e 0xeae26282ef0756 0xeae1d5866511f1 0x94a228c56b0bc5))))) (q (q (q (q (w 0x169a262c9291596 0xa642d34663884a 0x2692332c4250b42 0x9f42d348a983ea) (w 0x3042468c4250cca 0x18cc4bd4943946a 0x694161494d90a2 0x25ee033871e92d7)) (q (w 0x94c05a89e70279 0x54448e49b391f2 0x10dc23549bd862e 0x2b324e1c3951416) (w 0x18c56749d580c6 0x182a4f3c25313af 0xd6c17e8bdb03aa 0x99c12f86890c32))) (q (q (w 0x17b429086150dba 0xb143f446158322 0xbec36ec25d04d2 0x26f4427867f0cde) (w 0x1cf4236823d084a 0x154006800f062e 0x3b409a87fb0ef2 0x94c2f680d101e2)) (q (w 0x4d649483ab0f9a 0x4d450cc0b50271 0x94c4f38929098a 0x26dc17c41359366) (w 0x15945b3855a898b 0x26de1d4852c9367 0x21224f3c3930a5d 0x13cc1be83990c2a)))) (q (q (q (w 0x213c21288d108da 0x185618b87e913be 0x1fec0eb8317137d 0x94c2f680d101e2) (w 0x28be2058598937f 0x15820c6c18d1349 0x181a5b3c3b10ace 0x26ac2cb4bcd8c8a)) (q (w 0x304632c821e97eb 0x215a60ec2690561 0x307e286850f16be 0x87a22fc45f0809) (w 0x14144d246518ca2 0x118c2024c2186d6 0xea41d3846a88c7 0x17dc31986149847))) (q (q (w 0x4d40a082a7109a 0x203c06883ab0f9a 0x3c43fd87b5108a 0x268409f80ed0ef2) (w 0x1d7230ac2530e3e 0x8f416f873d02ba 0x15544f186d6984b 0x13d41fc83f70a42)) (q (w 0x27f4212884f07e6 0xeac3e689a10312 0x97416389da87e7 0x4d40a082c50586) (w 0x14041d589b287ef 0xfdc0d489fd084a 0xfca1fcc9a10ff6 0x12941fc884b03ae))))))) (q (q (q (q (q (q (w 0xfdc0d489fd1092 0x206c3bc86150fd2 0x3441d587cd0ff6 0x94c09f80ed01e2) (w 0x94c05a871f1342 0x119c2eb885087e7 0x62420585ab0586 0x1bfc11285990b2a)) (q (w 0xbe433a8673124e 0xfcc09980410bda 0x1f340eb8253026a 0x1b721fbc3190756) (w 0xfcc09983f7001a 0x212427a8253026a 0x24ec13484c487ef 0x75c18c83f70fd2))) (q (q (w 0x1f341f980410bda 0x16621fbc8490756 0x278c4d585551302 0xfe627a893b0ca6) (w 0x1fa41fc81cd162d 0x4d41f981310082 0x213c1d587cd04a6 0x2cac16143f99342)) (q (w 0x17b41868311001a 0x1fec1fc81310282 0x1c0c344885307ee 0x4cc56d840b0b32) (w 0x13d41f9813504a6 0xd722ebc84f1092 0xb1c09a81410bda 0x173460388508c2b)))) (q (q (q (w 0xb1c23786150bbe 0x62400782c308d6 0x175c0e682250aa2 0x1a2432c86ed0e16) (w 0x166438187010df6 0x1f3402085ed07f2 0x4cc56d840b0756 0x13d41f9813504a6)) (q (w 0x213c1fb87fb1092 0x97438943f990a6 0x213c1fb87fb07f2 0x4d41f981310756) (w 0xfde2a4885304a6 0x17dc1e38ac30955 0x1954386894d08fa 0x1fa423783f99276))) (q (q (w 0x3400782c508d6 0x10412e830f039a 0x211c1d587cd0262 0x214c280884f1092) (w 0x2b6c21283f71096 0xfcc09a82530266 0x17dc42645d79342 0x1954386894d0c2b)) (q (w 0x10416287e91276 0x213c42483ab0f9a 0x340e6842510a6 0x2b6c007846b08de) (w 0x94c1f981331342 0xfe43f44653826a 0xeac3e681310082 0x14044278849108e))))) (q (q (q (q (w 0x10941fb884b10a6 0x4d4129813315b6 0xfe623789a107e6 0x61c1738a1110a1) (w 0xfe41618275058e 0x3c235846f0ca6 0x211c0e681e5001a 0x212c429884f0816)) (q (w 0x4cc56d842507ee 0x26841f9813504a6 0x19a42f143f98bae 0x16ac2cb86fb0e2e) (w 0x214c280884f0816 0xfe418683110bae 0x2b6c21283f71096 0xfcc09889a10266))) (q (q (w 0x158a2ebc253026a 0x158e1e384ab07ce 0x1574107c20f0b09 0x175c42885f70ac6) (w 0x140409883f9061a 0x2b6c21283f71096 0xfcc09a82530266 0x11f460043f99342)) (q (w 0x14041fb884b0ac6 0x2b6c4238131084a 0x94c1f981331342 0x18cc4e643f7826a) (w 0x1f342f6819104d2 0x34598447d8756 0x21442d5847c8ac7 0x734262822488fb)))) (q (q (q (w 0x644134847d07ee 0x1fec18c85630fd2 0x1042f6885307f2 0x102c42483ab0f9a) (w 0x4cc56d8425109e 0x26841f9813504a6 0xfe62f9884c87ef 0x3c29743f787ee)) (q (w 0x1094281447d801a 0x1316007847d08da 0x11b4233838d1285 0x14c44d685c88baf) (w 0x11f4296846f09e6 0x16ac006800f1626 0x175c2058425109e 0x214c42381330262))) (q (q (w 0x17dc42883f70be6 0x94c09a83f31342 0x14b42ea85fc8ca7 0x2c4c007800d0ca6) (w 0x94c1f9813307ee 0x308c1bd4653826a 0x194c2628a290a5a 0x175c20f800d001e)) (q (w 0x4c44d0884707ee 0x4d412983f30266 0xfde237846a8267 0x94c1f980630265) (w 0xeae1d587cc8267 0xfce07684cd0955 0xc2a262c0130a5d 0x273c20145d7960e)))))) (q (q (q (q (q (w 0x4fa329c1331252 0x194c42546558166 0x19a605982c28ca7 0x24a2339c4390851) (w 0x4fc0098133080a 0x644424467584a6 0x94c03186748daf 0x2f5233ac1331252)) (q (w 0x17b40eb89bf184a 0x3441d581350282 0x3b43bc80f10ff6 0x194c129813311f2) (w 0x214c42886750262 0x17dc2f9813504a6 0x14ec2944131909a 0x97c18d82f88267))) (q (q (w 0x242024135868e 0x4c42fd8a2684a7 0xeae1c489b6868f 0x4c229dc5f50261) (w 0xc1c16246538bf2 0x269236ec2350ceb 0x3fa019c033006a 0x165201ac0d7010e)) (q (w 0xf8c2b240d789ea 0x14439743e38aba 0x11439b47018092 0x1e32380c7010f26) (w 0x22e2381c351069a 0x1b5c3f448f980a2 0x24a605184588daf 0x214c49dc3290ef1)))) (q (q (q (w 0x1c3e1e3870e929b 0x4e24c0c9e91749 0x34c3c049a181d6 0x15724d6c8050f46) (w 0x83c18649bf8aea 0x17ba107c3e30aba 0x273e18c89cd93ca 0x76e0ed860b0c9d)) (q (w 0x4f24f2c7ff030d 0x289e05389e980c2 0x28a6118800d045d 0x28a2381c70314c5) (w 0x1e740c38a6383c2 0x190e1a28642960f 0xb941708b0712c1 0x2cae321833f0f1e))) (q (q (w 0x2f5625084390855 0x258459582470f45 0x30063ce81869657 0x190c17282e11656) (w 0x168c52c89109657 0x2cae1a28b2a9223 0x8ca612c0610df1 0x30a61238c2780c2)) (q (w 0x14ba615c397002d 0x13f42944c2d89fa 0x30c614d8308985f 0x30ce0df81bb045d) (w 0x14ba0aec15d14fd 0x840634c3586fa 0x8d40f189b4986f 0x15e62bc855c9873))))) (q (q (q (q (w 0xc3261dc061027d 0x30c261ec1e10df2 0xd045e04c318526 0x6fc0dd822c987f) (w 0x30fc0d182349883 0x31160af813c9887 0x310e59580611885 0x310c623c3431749)) (q (w 0x61c62288469887 0xd0c3e880a900c2 0x312e0f08ba49893 0xb946218c490686) (w 0x31365958c3f05c2 0x313448181a3184d 0xb841728c4903fe 0x2cae6218b2b187e))) (q (q (w 0x1512621c42501e9 0xa4c1624c239846 0x240c17681a31893 0x309c4814c4d9656) (w 0x3134613c1bf0376 0xcfc4f24c4d816e 0x240c0d180611872 0x27966138c4d05c6)) (q (w 0x309e30786d309f1 0x1baa4f2c9e511ed 0x1b72626c9fd002a 0x4fc61f8c4f8346) (w 0x27964f28061016a 0xf32628c37d07f5 0x30ea1e6c4ad146a 0x68c1624c53816a)))) (q (q (q (w 0x315e0758c5298ab 0x1f4262cc0b713d1 0xd0c3e647d18686 0x3c3758ada8f9b) (w 0x27941a18a6a8dd7 0x316c4f287cc98b7 0x2796078830c8f9b 0xc2a62dc6fb0b2d)) (q (w 0x209a62ec99b04fe 0x16ac3a349eb93d6 0xe0c3f14c5f8e96 0x318e27a87ec98c3) (w 0x2ff2632c5310a51 0x16a455c4bfd83ce 0x319e0d382329573 0x6645f14c6988fa))) (q (q (w 0x66402b822c98d7 0x2c5e5422d8492 0x92c1238c009797 0x31be1038a2898db) (w 0x2f7a638c51d0f3d 0x1f45774bdf866a 0xedc24e4aef850a 0x31d607784a898e7)) (q (w 0xc643b680ef0f1d 0xea42a34c778652 0x15422ecc5d9038e 0x150c2944c7983ae) (w 0x31f60e382c298f7 0x16f413e85f30a8e 0xddc3678a8f16aa 0x4c00a879d0796))))))))) (q (q (q (q (q (q (q (q (w 0xe5c1c8839914ce 0x4646054b5589fa 0x29b449180d105f2 0x8040f1834914ba) (w 0x1ea463e8c010406 0x16fc22485bb04fa 0xdec22284230b42 0x299c40b8b55078e)) (q (w 0xe641c880150026 0xe5c27e879d0f1e 0x1e8a08cc25d039a 0x7946008a670a7e) (w 0x46627e811904f2 0xe441bd83c7084d 0x4642d38a590732 0x151a08cc4fd0f3a))) (q (q (w 0x1b24533817b137e 0x108c2d085bf0b76 0xf8c1c8837b0aba 0xf2c27e879d0232) (w 0xe5c27e811907c6 0xd2663e85288233 0xdec2138577151d 0x8cc0f4481789fa)) (q (w 0x2b14364858904f2 0x11f42b28ae9040a 0x2d5627e8a5906ee 0x205c5aa85710f45) (w 0x1e741cc8a670a46 0x148e08c8ae909fa 0x16842df85bb0d91 0x1e8a2b8c3770846)))) (q (q (q (w 0x1e742b8837b15ea 0x4642b28ae9040a 0x1c208cc52309fa 0x89410f8701046e) (w 0x15962fd87988a47 0x1e8a08cc3910231 0xdea08cc1190bee 0x2b122b8c5730a7a)) (q (w 0x16f42b8854706e2 0x1b260d381e88ae3 0x9e436445b98b72 0x16fc2b846c98b46) (w 0x155c60085b90d92 0x14bc0de879d040a 0x15c608c88a509fa 0x195a40bc65d0c0d))) (q (q (w 0xf943c9852309c2 0x1e7429e837b166e 0xc2c25287970f46 0x7a4381847d000e) (w 0x7340c488a50f16 0xafc151857115d2 0x1e742df8a8f0022 0x1b2414c829f0b7a)) (q (w 0x46429781810b72 0x13f429781a709fa 0x10ec21342998232 0x174c1bd83c71836) (w 0x168c52c85c30a82 0x15c4574879d0d9a 0xa6460085db03ca 0x229427e852f037a))))) (q (q (q (q (w 0x1b3429742a38232 0x150660487a88a47 0x79429185a70546 0x14bc0de82991802) (w 0xa6608c88a509fa 0x46445285870f45 0x46627e82990aba 0xa6627a88c70e49)) (q (w 0xa8e3f984750ea5 0x2144291c4750eb9 0xa0415e4571905a 0x7c05780cc8b0f) (w 0x174e08c87a48b73 0x1b260e181bd0465 0x1b361b883cf0805 0x4e20a1c1431699))) (q (q (w 0x1e62381c13b0016 0x22c067478b9202 0x240602887e2918f 0x2ba6221808b0925) (w 0xd1a4fbc48113ed 0x11845f74b4d8896 0x148e291882c96ab 0x2e82494c4e71251)) (q (w 0x29c0ae4ba189be 0x2fbe05c8c5482bb 0x23ea552c4e91549 0x138459248fb89c6) (w 0x2cd62738b34964b 0x2dea16bc33f05ad 0x5dc6104b7b89ce 0x2a3e4b98a8e9817)))) (q (q (q (w 0x76a393c4e10e4d 0x2c56d41db82e6 0x1abe26f86ae95b7 0x273a591c33f1645) (w 0x5c40c649cf867e 0x1c262838708831b 0x23ea365c4e90d95 0x137c5d1434b8696)) (q (w 0x23ee1a78b7a89bf 0x160251fc4e1147d 0x18740294205840a 0x128c1e740538c0a) (w 0x29642e185a28b03 0x2dee0d18b308c3b 0x29925d1c5fb1009 0x1472532c8a509fa))) (q (q (w 0x144454c4c2189ea 0x20ac1c1887498ab 0x31fe00582c298fb 0x32062948b030a8d) (w 0x1572641c0a90271 0x68c33441e983d2 0x321e02d8906990b 0x1e7a644c0651331)) (q (w 0x322e1be8383111e 0x32362ae83e30b09 0x323e0d180b30575 0x1552648c867030d) (w 0xfac01f4c93876e 0x325605882be87d7 0x164a64bc27b1221 0x13445044c998826)))))) (q (q (q (q (q (w 0x218c2d5886a9937 0x14340c34c9d90ce 0x328613a8186993f 0x328e44085ab10f9) (w 0x1fca33dc63d0cf5 0x3cc1864ca58b56 0x32a604c8ba0994f 0x100a151c2a30fc9)) (q (w 0x79c51442298452 0x32b603289b89957 0x3fc04380890065 0x10942d040338202) (w 0x22607784aa810f 0x328207fc24d0461 0x406187830d0662 0x29ea657c0570469))) (q (q (w 0x4c1614cb19942 0x67465082be9967 0xb8c15e4cb58022 0x32de3ce8c011942) (w 0x258265cc0650469 0x2f2c5114c6d98da 0xcfc3c789610c86 0x32845e582c49977)) (q (w 0x1e3c32181e10f3a 0x1bf265ec961067e 0x1c2c65fc5cd1812 0x330e3d386ad1983) (w 0x115c3cb840b0799 0x190c2f68c8b164a 0xcfc3c7896103ce 0x1bec6604b258f26)))) (q (q (q (w 0x9740078b770b32 0x2f2c0d18bef0466 0x190c3d382c712c2 0x1e9c1638cbe96ef) (w 0x33062038792997f 0x6240d286d518e1 0x71c2e78cbd0e16 0xb1c4b086430a62)) (q (w 0xa7c2d14c718f4e 0x65c0d28c0109fe 0x79c321827b1976 0xcfc3c7896103c2) (w 0x190c0d189609977 0x2f2c00783f6998b 0x11f43cf896716ee 0x79c66285030466))) (q (q (w 0x163c4b0833f0f1e 0x2dde1738cb687ef 0x7843218cc507ee 0xfde19f878f12c2) (w 0x2dde19f8b770f1d 0x2f2c16283071649 0x11d40e380651986 0x1e7c5bb87a7197a)) (q (w 0x784321823308fa 0x140c595874f058e 0xcfc3c781e70b1e 0x2c961fb879512c2) (w 0xdf464583b11981 0x1b5437385210aaa 0x11d46388cbf0e16 0x1e7c17189670f4e))))) (q (q (q (q (w 0x65c0d2822b1802 0x7343218b250312 0x1e3c0f387a103c2 0x2cac3a78961067e) (w 0x8ae1fb87950b1e 0x119c23683a513fd 0x30040f08c6e87ef 0x258419f878f0536)) (q (w 0x27fe63687a292cf 0xcfc3c78181160e 0x31dc3cb4b0792c2 0x1a2435683631742) (w 0x11d42e687110e16 0x1cbc5f781530f2a 0xb143d18093049a 0x8ac37e8237044e))) (q (q (w 0xb1c27f8c970f4a 0x1e9c2ed8b2b0e9e 0x258419f878f03ce 0x1c2c2058b048d5b) (w 0x14c428185cf0b4a 0x1e54447852f08ea 0xb140498bef0026 0xc2c0f386ad034a)) (q (w 0xcfc3c785ed0612 0x2584595874f058e 0x3004171829f0f4e 0x1e744b38b071942) (w 0x1e9214fc33f0f1e 0x1502115ccbb0456 0x8ac117429f853e 0xa7c4b081bf0376)))) (q (q (q (w 0xa7e1cc852c8457 0x31fa115c22b0c85 0x82c2ae4541801a 0x9d44ff46ad991a) (w 0x68c2a082bd0466 0x1e3c4b086430456 0xec4256422b867e 0x259e0d282bc911f)) (q (w 0xafc161819f1941 0x1c6638c8b7293ff 0x2ae624d8ab90bc9 0x22cc45e86bf0e2e) (w 0x2c1e1c18792960b 0x4663d281190f41 0xaca592c0b712d5 0x30cc64f4b7784d2))) (q (q (w 0xb9c64f4c6d9862 0x2a245284c6f85c6 0x31c62fd81309513 0x31de459869f07f5) (w 0x4c463fc5fb0ecd 0x32363b081869917 0x32de41081910fc5 0x32ee40d83b7106d)) (q (w 0x1d6605180970eb1 0x1db260ec33f1839 0x1e4a65ec0d901c6 0x1f9265fc4e109c6) (w 0x1d663ac87530132 0x61a3f2c847030d 0x30442f74cc190ae 0x1fcc0c888729823))))))) (q (q (q (q (q (q (w 0x28d41fb84a89987 0xf6c34643f7884a 0xe9c1d48888998b 0x222605182b4874f) (w 0x88c10f80291151 0x19c619f8670998f 0x243428e85a91441 0x1c3448f86d90b96)) (q (w 0x332613c8aec9443 0x29422bcc1e50af1 0x196a2e8cc970ba2 0xf1c2b0465b8792) (w 0x32d665a82c29997 0x206a666c267056d 0x1444ba4ccf80a2 0x334e1a2822a99a3))) (q (q (w 0x23fc3f7819110d9 0x70412a4cd58446 0x1e7a66bc07300de 0x2aca66cc7630292) (w 0x9ec2d24ab385a2 0x283e0c08a0e99b7 0x1ca33bc6770939 0x8ca66ec2110416)) (q (w 0x1143ca4cdf8332 0x9ec4888a7a99c3 0x2aa61918aa894f7 0x1c0a671c0ad0585) (w 0x2a6c1614ce581d6 0x32c652f8cb09537 0x276602c89d90809 0x77a673c1a3045d)))) (q (q (q (w 0x16a45c94ce98052 0x87c67482229727 0x694262896a99d3 0x16ac2da8c26898b) (w 0x2a1e0d38a86984f 0x87a675cbcb12d5 0x12bc2784ced832a 0x70c0e38cea99df)) (q (w 0x1b1636281a51902 0x33c629486c91901 0x32040e38cb30a5d 0x56c3814cf38a52) (w 0x2c0c1bd4cf581d6 0x181c3208cec99ef 0x205e40b826e99db 0x154267cc05b0275))) (q (q (w 0x1944da4cfb8dda 0x2ea61638ba899fb 0x68c1194cff834a 0x3402681c0651a03) (w 0x17ec4164d058a82 0x92c6734d079066 0x34260068a2299cf 0x17fa685c0610ca9)) (q (w 0x66c63d4d0d81be 0x2b7e31d8ade98f7 0x109a2b9c5731995 0x2ae252cc5a714b2) (w 0x8ca55cc93d12a2 0x12fc5b24ccb8082 0x10c42db4b6586ee 0x343e32086068b6f))))) (q (q (q (q (w 0x2a9236dc33f0db5 0xe7c29c48b7916e 0x3432688c51d0a42 0x344e3038d0d81b6) (w 0x268a68ac09d0bfd 0x345e0e781d50316 0x273619f81d71399 0xd6a68cc63f09ed)) (q (w 0x16dc2cc4d1b8cfe 0x1c1c27b85b78b2a 0x1c1e303860f0c7e 0x5e427b85ad0b29) (w 0x12c30545ad8da2 0x13f42dd8cf69a3b 0x33de3ac87948b77 0x1582488c911057d))) (q (q (w 0xbe268fc1ff0416 0x2045be4d2183ae 0x2df619f82fd05f2 0x1662691c1cd12ad) (w 0x71c5424d2589ea 0x349e0c482c0950b 0x15ba2bbc5770b75 0x278c2aa45bb8dea)) (q (w 0x344237ac4f514ba 0x34ae3078d298dca 0x231a696cd1d17b5 0xb443b84d2f85c2) (w 0x1ca639482729a63 0x3a2699cbd702f1 0x892074c6050c4e 0x2f6a313c12b11da)))) (q (q (q (w 0x19411948ed8c16 0x34de1198ba49a6b 0x8dc02081890436 0x5d404087289a73) (w 0x306660c85ee8e53 0x19f269dc24106c1 0xcaa49ac0a3126a 0x15ec2b0432b8cf6)) (q (w 0x19ee19487748af7 0x181a69ec3830cf1 0x1340744d3f8592 0x32be0f38cae9a83) (w 0x22e22bdc1e50af5 0x9141184d43808e 0x24043c64d4583c2 0x26ec5e287529203))) (q (q (w 0x351e3d980e8978b 0x112c3ac809b0e9d 0x352e028812a9a93 0x353612481970465) (w 0x61a49bc191126d 0x1cc26a7c24f04a2 0x8f46a8c74905a2 0x22026a9c35f06ba)) (q (w 0x20fa6aac7810652 0x11a26abc78101aa 0x974338446998a2 0x161e0cf858698a3) (w 0x1c6c30b82190695 0x38c18c88b31646 0x142c28385c89ab3 0x62416382c29ab7)))))) (q (q (q (q (q (w 0x2b026aec22306c2 0x357e3d3878d05a2 0x1ba6b0c0dd0d19 0x6a46154d63806e) (w 0x30ae00c80ad00b2 0xd726b2c037022d 0x7942ae4d679aaa 0x35ae18882129ad3)) (q (w 0x44a6b6c0e30fbd 0xce46b241138072 0x359604580c48673 0xcde04583370229) (w 0x2d2a4e0c9c110f1 0xb945a44d6f8666 0x29630f80a49693 0x187e17082771929))) (q (q (w 0x35c65e986410329 0x3562333c667056d 0x13cc61a4d59868a 0x7942ba82129ae7) (w 0x9a43384213806e 0x35de1c185209aeb 0x3006198832d1801 0x20a2698cd310f09)) (q (w 0x16626bcc7e305a2 0x230a6bdc2690826 0x230e3dd885d1026 0x182a6bec04100e5) (w 0xbac06640e781ce 0x39607280e69aff 0x1a32073c1a10a5d 0x75c17f4d81881e)))) (q (q (q (w 0x3841de849e85ff 0x360e0ff8186877b 0x21e26c2c1911841 0x21da6c3c80903ae) (w 0x61a6c4c80503ae 0xe0c4374d8b90be 0x45c223808e9b1b 0x2c51141118222)) (q (w 0x27ee4fd82c2888f 0x210a6c7cbe1151d 0x11aa6c8c80b01c6 0x28ec43e4d93973a) (w 0x307c6c94d959102 0x446404c1f8726 0x307e28a8c1e9b27 0x161a6cbc0151661))) (q (q (w 0x143c293458782fa 0x36566ca887e9b33 0x25b24cbc8bd132d 0x325423380c9087a) (w 0x328c06b40c98162 0x88206bc87d10ee 0x2cc54d49139226 0x19a60d486689537)) (q (w 0x29fa2bfccdd0afd 0x2dc09e4a7f8166 0x167c2954c9580aa 0x33762128ada8a57) (w 0xfaa2c0c3e10b01 0xa9c6a442118422 0xbee19f82fa87d7 0xbe217ec33f05f9))))) (q (q (q (q (w 0xcfc47f42f9867e 0xef627183bc91ff 0x33420a1c34f0285 0x9d45444cd189d2) (w 0x25fe1a1897e9513 0x1bca109c24f0425 0x5dc61346f38a12 0x19de19f8676984f)) (q (w 0x345a56fc50915bd 0x144c2bb4d1782ea 0x24d61a789348aef 0x24da406c80d1a8d) (w 0x14242dd4937869a 0x29b619f8a6c8b77 0x2aca66ac33f19a9 0x5d44d14ab38682))) (q (q (w 0x23e627488f89347 0x199a38dc33f0e35 0xcfc5904667869a 0x31de2708c769643) (w 0x357a45bc4e9116d 0x5340194d478456 0x53627e85a08067 0x2dda444c34f1111)) (q (w 0xd3c54a4b77867e 0x84e1988212952b 0x3482639c4e118e5 0x142c6134d21867e) (w 0xbfe19f82fe984f 0x21ba47cc35111f1 0x2ca26a4c87f01ae 0xf34214843906ee)))) (q (q (q (w 0x20cc6518a169653 0x31326afc76710fe 0x7aa626c0b701e2 0x2c1c3cf4d9b83fe) (w 0x292604c8a48960f 0x213c42989770e31 0xe0c41e4d9d90a2 0x32026cfc45b1742)) (q (w 0x45c64da1834a 0x368e23a8766971b 0x20c641884750ec5 0x21ea3e6c7cd1909) (w 0x282453a4da589ea 0x364a6d3c42513f2 0x2d7c4f38c1f037a 0x310e6218ada9b27))) (q (q (w 0xb126d4c65911fd 0xdea295c5d90a56 0x191c0ca4b019602 0x31e231cc1750c72) (w 0x6b431c85050a12 0xbf411281f9050e 0x249c0eb88ff05fe 0x18b4318892313c6)) (q (w 0x7840c342ff81c6 0x36ae01b80768c8f 0x1aba328c65106bd 0x1abe20183b111e2) (w 0x320a6d6c4cd0951 0xe0c4134c8382ae 0xd0c38a897e904f 0x34962098d2492ff)))))))) (q (q (q (q (q (q (q (w 0x2e8422d882710e1 0x21c616e8d3a904f 0x324a69dc1f31211 0x111426a4daf89ea) (w 0x36ce2a2858c9b63 0x36026dac05f01fd 0x17b44ce4d81882e 0x36de0b08a7e933b)) (q (w 0x56c09e4db98262 0x4c407a80f71b77 0x19bc12e8d209b7b 0xd7c0c4867f058a) (w 0x19460eb85ed0ca2 0x32fc3cb84e91031 0x4c42fd84e4997f 0x173c227851e89cb))) (q (q (w 0x6340bc853505ba 0xbf40ea81cf0c16 0x9b433786d50e1a 0x267433f868304c6) (w 0x54418b823d137a 0x26f448b82fc889f 0x201447786508a6b 0x3c46388a3310ee)) (q (w 0x272c0f78a6b027e 0x271c0ad81411b72 0x1394031813f01e2 0x96a0f7c1310166) (w 0x8cc61c85fb037e 0x4c46dc81a3190a 0x2cc031813f01e2 0x21f20f7c4e503de)))) (q (q (q (w 0x21fc3c08745089e 0x20143dd881310ba 0x25740eb8534889f 0x113c40087410efa) (w 0x113e4f888770fae 0x1e8a29ac29b0575 0x139e68384e718e2 0x10dc21441ef83de)) (q (w 0x11ec2fa85c28ca3 0x4c457e8665010e 0x2822332c1ef0ca6 0x257609886d590be) (w 0x207a4dec1a319f9 0x2c6240fc79d09d2 0x282453a846b083e 0x13a44124a338262))) (q (q (w 0x5243ab44e98f46 0x328c5068d4899fb 0xb14163825d10fe 0xf0c1ff8a030a82) (w 0x13fc332865312ba 0xe54235846f0a76 0x13c24aec1ef0172 0x6fc3234a038282)) (q (w 0x13a2506c233046a 0x2f3c485495d92ba 0x2e41ca8a0b00c6 0x3c44854bcf83de) (w 0x2e40d180611662 0x4c42b186109b7f 0x4fa308c1ef0172 0x370609880f10dd2))))) (q (q (q (q (w 0x370459886111409 0x19940f780b912ba 0x276c3c1461189fe 0x276c3c34665900e) (w 0x19963328a111016 0x1f643ee895f174d 0x4c42fd86108f07 0x1094281852e8c23)) (q (w 0x18440d48af90732 0x25cc519461183de 0x201e098842513f2 0x2b424aec3c71671) (w 0x4c4519881f0bea 0xf1c46b84e8903f 0x18444038501103e 0x267240fc1ef0172))) (q (q (w 0xb7c332499d92b6 0x19964ce88090eaa 0x1734111804918bd 0x19fc4568783104a) (w 0x17b41b086830e1a 0x124342468393e2 0x1a0c3a488290fb6 0x199412e82bf058e)) (q (w 0x62409e846f0282 0x2cc42b18bbf08d6 0x3c4076840b1b2e 0x1c3c4fc85f501a2) (w 0x36fc4f8885f1466 0x4c440f8db9179e 0x2e430888070ca6 0xa02332cc7103de)))) (q (q (q (w 0x5f40bd82c113fe 0xa0628785470bb2 0xe6429684810bf6 0x201c33281a91676) (w 0x4c40f780b90c22 0xd1e1a381ef8ca6 0x29d423584211631 0x20fa308c1311412)) (q (w 0x7bc332c7a309c6 0x283c57687208d07 0x2d5c13d8a7b1446 0x18c5df890b1b7a) (w 0x7bc3298131072a 0x242a342c3470172 0xd1c05c81ef1b7a 0x20fc27088248e43))) (q (q (w 0x13fc34281ef09c3 0x10ac50546858d06 0x158c39047839386 0x3522403c3470172) (w 0x97433f86fb0bea 0x50416282df06c2 0x311409e8c4d143e 0x287409885ed1216)) (q (w 0xd1c05c87830ca6 0x201c6dc89f103de 0x31040c348078d06 0x2fbc5078275060e) (w 0x31143908807190a 0x4c434286eb1216 0xd1c05c81ef0ca6 0x294439046538d06)))))) (q (q (q (q (q (w 0x144c50d80630f06 0x7bc27f86830ca6 0x1382329c3470172 0xd1c05c8611151a) (w 0x1c82308c65303de 0x138c0f4879d00c2 0x60c288883b14a2 0x7bc308850d0a26)) (q (w 0x1e0c27041838ca6 0xd1c05c81ef0306 0xb020c1c1310bf6 0x279c2cf852d0bb2) (w 0x32fc29586688583 0xe640d480b90582 0x4c459d847b0856 0xd1c0c18af903de))) (q (q (w 0x2a3a0c1c1310bf6 0x7be241847b16aa 0x2e72160c43d018d 0x2a142c343479b32) (w 0x14ae2f68b9489c7 0x178a2c3c39911a5 0x2c0a2ecc5ed1242 0x316a308c38d1836)) (q (w 0x17344fc870b0816 0x194e098846f1412 0x119c37d840b1361 0x14ac1ae80930cfe) (w 0xc6432984f10282 0x16ac09885ed04d2 0x17ec274452b85a2 0xf0c50444e98262)))) (q (q (q (w 0x19a6098885f0ca7 0x19a4341cb87094d 0x13a444f84e918e2 0x31c4332466989ce) (w 0xf1450446658cd2 0x24c55d43c591ae 0xfae1f58cf68cd3 0x13a409884eb113d)) (q (w 0x2b0a273c4e70cca 0x13a62228a8f1426 0x24aa240c481113d 0x5042f68ca31aaa) (w 0x199609884e702b6 0x2e9a342c1911219 0x1d9c4408d55029e 0x544395472190fa))) (q (q (w 0x1e042f68720900f 0x1c86098848508de 0x3b409c84611469 0x4c436a84e70e42) (w 0x3b46218aca8dab 0x10944b9894301e2 0x1b56273887f0daa 0x138609885fb09c1)) (q (w 0x2f0427789bb0daa 0x12140c185f50bf6 0xb445e046d58262 0x161c43747218306) (w 0x25043528af309ea 0x328c5b985d907be 0x21f4409885d10ee 0x140c24a844b10be))))) (q (q (q (q (w 0x19fc34086fb127a 0x22042f68a450652 0x504332847708f2 0x4c4273815f0ece) (w 0x4be09784a888ef 0x1e0423b842509b2 0x4c427885fb02b6 0x11de36a872109ce)) (q (w 0x2ac56e84a10271 0x26340a0814f0ec2 0x1dec0438329193a 0xdec286851310d6) (w 0x12bc25f84bd0986 0x139c09885ed08ee 0x4c42fa86d50e42 0x11de2fd887e810f))) (q (q (w 0x21e04384798262 0x3c438789910951 0x217c43e852b100a 0x119a250c4e70262) (w 0x2f02097c4e7025e 0x4c42fd81830942 0x277c40544a1810e 0xdec38780d101e2)) (q (w 0x128443588850f0e 0x5040c18bc10e42 0x4bc20f84e702b6 0x1b54043813109e2) (w 0x4c4278812f084a 0x57439f40878daa 0x26340a781510ec2 0x21ac3bd8c9d0652)))) (q (q (q (w 0x2bf41bd84e70bda 0x12bc25f84bd0986 0x1b543908131010e 0x21e270853b08f2) (w 0x2ac56e8bd50271 0xddc2118a42825f 0x21e04384e488f3 0x1d5a250c0ed0e05)) (q (w 0x54c39644bf88ea 0x1a14437452b829e 0x35544c6453b8fe2 0x139a2c3c5ed1946) (w 0x12d42c345d992f6 0x17ec3c08881107e 0x227a2c3c1310bea 0x1a16098808709de))) (q (q (w 0x271a352caad09cd 0x227c35284ff03de 0x139c09885f5010e 0x4bc27341ef8d0a) (w 0xb442958586825f 0x100a2c3c1831782 0x1606273813b0b02 0x160402e858710fd)) (q (w 0x13c45ec812f1916 0x17ec043868509ce 0x1d32097c1ef0262 0x328c2e64587900e) (w 0x1a9609885fb0bea 0x1b563a281530ecd 0x17ec2f689f106c2 0x118c09e46fb8262))))))) (q (q (q (q (q (q (w 0x1a2437d446389ce 0x2f044dd86a50e22 0x54c4c746a58306 0x1da43a488730fb6) (w 0x118c020805d0d4a 0x11bc24285d91376 0x7bc2818d93025e 0x139c5e085fb010e)) (q (w 0x217c34281310306 0x227a097c1310bf6 0x4c4043812f078a 0x4be09885fb10be) (w 0x1a0a0f7c89f010d 0x217c50a81ef0ca6 0x21c098812f0bf6 0x139c4f084aa825f))) (q (q (w 0xf1655684fe83df 0x108c51680f1090d 0x113a231c4e70306 0x4fc06880f1136a) (w 0x18c2028013002a 0xdec1e28463155a 0x5840f783c90786 0x4c450a85fb02b6)) (q (w 0x21c0978d07169a 0x21c27389d709ce 0x21e09885fb10be 0x21c09884811a0d) (w 0x139a097c4e1169a 0xdd41b88a33016a 0x1394227c087025e 0x1d4104803e88c7)))) (q (q (q (w 0x56c6aa44e180de 0x24aa272c13109ce 0x11d4272892d1726 0x17d40a085ed0136) (w 0x2f0468381310bf6 0x2f1422787670306 0xf241e2818302be 0x17ec09784ed03de)) (q (w 0x21fc27384630262 0x19920f7c1310bf6 0x139c0af876708ea 0x341c0f7887f0262) (w 0x2f1422785f50bf6 0x60c09884e702be 0x7be29d87d68307 0x118c27380630b01))) (q (q (w 0x118c0978a9d0306 0x13c41d28aa0825f 0x118c04384e70262 0x4c42fc812f0306) (w 0x4be05a8c02810f 0x31c066829d0121 0x4c629585868123 0x60e3aa814f0ee5)) (q (w 0x21c4a8849b107d 0x113e0438d46878b 0x142c35381b10c79 0x106c5a0828d03e6) (w 0x10c61ae85e50862 0x10c2231c00f114d 0xf1417d8173010a 0x24f4491895b05fa))))) (q (q (q (q (w 0x52c0a2872c8863 0x1fc44dd835c89cb 0x28fc3d044e78632 0x126a295c7970f26) (w 0x242a2c0c08701c6 0x14449b458788c6 0x17b619f8b3e8bb3 0xf160498ad30789)) (q (w 0x1cca329c1490e99 0x3144582466582ba 0x3152341c087067e 0x21c59146858a1a) (w 0xdc41b984d48d4b 0x55c0558c028d4f 0x1c462fd881a8df7 0x34842aa8ab50931))) (q (q (w 0x1adc33783b703ae 0x17b2337c0870dce 0x21c19f8bc50e2a 0x1c560828c528dcf) (w 0x1c545138c590dcd 0x1c562fb85fb09ae 0x17b409c80ab1789 0x19bc33b867f01a2)) (q (w 0x21c18c83b703ae 0x1cf40ac8c951096 0x1c545d286a5047a 0x1c442fd84d7095e) (w 0x19be2fd88370bee 0x19de3ae81530e79 0x20da38ac1410e05 0x19bc38a80d10d06)))) (q (q (q (w 0x19be2fd84af0632 0xf842ad859f154d 0x11ac21c84d507ce 0x1b9a390c0b708ce) (w 0x17dc39084d70df6 0x4ba337c66f0bf6 0x214a337c66f0282 0x19be33786e78bf6)) (q (w 0x89235cc6b918e5 0x1bee04381910cae 0x2c4427e83e71b61 0x1e6407186828e43) (w 0x19bc25787618632 0x1b9c2fd88370bf6 0xb1c5928d308cdf 0x10c42f689f101b2))) (q (q (w 0x1a2452e844b1646 0x10c6043833f0bde 0x139a3ebc3190d05 0x56c59281390156) (w 0xb1c591843113e2 0xcfc2f786890bda 0x2ac5894431810e 0x10c40b08c95178a)) (q (w 0x17bc344858f0bda 0x19bc19f87d701a2 0x34438a8087095e 0x19bc3d184af0fae) (w 0x139e4b98b008863 0x1f5a403c2830b85 0x10c6257843101c6 0x126441283b710ed)))))) (q (q (q (q (q (w 0xcfc2578a5d12a2 0x3d42c3481f810e 0x20ec0ad8c029077 0x102c40f483b816e) (w 0x10c427f8445151e 0xb7c2f644318cde 0x19bc218883e903f 0x1a0a218c66f109a)) (q (w 0x1bca435c31f01b2 0xb4448781fb07ba 0x16cc3d1883b0fe2 0x179c2f2839b01c6) (w 0x1e0418c8bd90d06 0x10c42a4885f1026 0x17bc34484af10d6 0xbbc3378a5d127a))) (q (q (w 0x9621cdc087067e 0x34407187a70dd2 0x12bc1cd83190d06 0x187212cc66f109a) (w 0xad20c2c1850a1a 0x20fa169c2d3031e 0x17b212cc2590cde 0x1a240a0815711fa)) (q (w 0x1c0c043833f0bde 0x126c06885871782 0x29744a88a750816 0x135c2578087067e) (w 0x1e8a12cc2590bf2 0x29d4257840b0b02 0xcfc52e895104b2 0x19bc41f80870cde)))) (q (q (q (w 0xe6e45a8bb284b3 0x96633782591101 0x962218c1450ca5 0x3443eb458189d6) (w 0x1d840ab80ab0272 0x10fc24984d7095e 0x20dc12c85810d4e 0x214c2c086150b02)) (q (w 0x17dc44040ab8b02 0x1e4c0a5873684b3 0x161e1c78a2a8b03 0x299a329ca3f1095) (w 0x2aa337c50d0a1e 0x28fc43b46838be6 0x1de40a287988dd3 0x1d8612682328e6f))) (q (q (w 0x20da269c4d307f1 0xb6430347d78bea 0x221605c8b269077 0x21c19f839b0ef1) (w 0x12bc53a840b0bea 0xe6e05584d30156 0x1f5a269c1510e75 0x1842055c0ab0736)) (q (w 0x2454463439b89fa 0x32f417d47d784fa 0x13ac341884c914f 0x2f141b040ab8156) (w 0x22d64818a3e8d07 0x231e528827b1611 0x2b02469c5fb09ad 0x1db247ec087178a))))) (q (q (q (q (w 0x4c2481c74f029e 0x242e05a813d00aa 0x1dfa218c4311205 0x126c06a8775147e) (w 0x190c2958a5d12a2 0x19ec415452b810e 0x30fc6aa88fc8cf7 0x13ac4698b3b0eff)) (q (w 0x29ec3bf48fd89ae 0x234c40288fd09fe 0x242c21848fd8156 0x23f626b84ed11fa) (w 0x240e24284631231 0x2af248ac4ed09ad 0x355c0438a5d078a 0x12bc61f8d55089e))) (q (q (w 0x11ac2928910878b 0xf1413d80b1058a 0xf1626b8903090a 0x102c2958c970191) (w 0x24541e284ff14ea 0x201447e8903090a 0x12bc26b88d30156 0x1e040a287a28193)) (q (w 0x23f448180c9078b 0x2a5a064c8d309ae 0xb4453745258872 0x21c47b87df0bde) (w 0x2dc07a81388a57 0x1ccc6be812891ef 0x1c7445b8635046e 0x1e3c66980d50bde)))) (q (q (q (w 0xca43fb852b11ee 0x1e3a295c0870ee6 0x60c0a281510cca 0x202c26d83e90a56) (w 0x202448a80ab0ee6 0x60e26b85250156 0x4f2295ca051445 0x12143bf80b71a12)) (q (w 0x3062332c4d7025e 0x118c66b870113de 0x17ec2b0857b039a 0x258448a8a6b07d2) (w 0xf9c1f081831292 0x32426b852509b6 0x199427580c9810e 0x245426b81830bf6))) (q (q (w 0x4bc242890a8307 0x10c424280c8825f 0x135c48a8183025e 0x324469883e8193) (w 0x4be2fd883e8193 0x3220c1c0510df5 0x124a064c4d70bf2 0x135e353843f0bee)) (q (w 0x3242fd8157165a 0x149613c864689b7 0x2c4a323c88b02d9 0x191c12686659796) (w 0x61a323c4db0bf6 0x78413c839912aa 0x194a3bfc30d0616 0x12bc53a881b0816)))))))))) (q (q (q (q (q (w 0x191c26d89610bf6 0x1fea323c5fb106e 0x41408680ab0efe 0x17ec21f84d506f2) (w 0x195a3bfc6470192 0x8f439e4657810e 0xc340e68221116f 0x1c045d287fb0cae)) (q (w 0x58c3bf8961174a 0x434055864709ae 0x136c06485fb020a 0x135e2fd87fa820b) (w 0x24c23444db8156 0x1c946a1840b0d3a 0x1cf41db8047147e 0x21c40d884b0f32))) (q (q (w 0x16d46998c7288d3 0x22fc11f824112a2 0x11a45598a5d08de 0x1e6439e87e9127e) (w 0x203c3da881b1096 0x21c3218851108a 0xc34292830a88d3 0x339425784688a4b)) (q (w 0x3242fd810509b6 0x191e13d8bee88d3 0x17ec323846910a5 0x2f8a234c5f709b6) (w 0x1dfe1268657834e 0x1dfc3c5446988d2 0x41426d8ce508d2 0x17ec41b80c90bf6)))) (q (q (q (w 0x21c35c812888d3 0x38414688ec8d73 0x1ae449e867f0106 0x2acc52e88bd147e) (w 0x21443cc87e900a2 0x203c3da881b1096 0x25845d28087108a 0x136c2fd810519ca)) (q (w 0x214c25780c908d2 0x2e4511428d8bf6 0x136c14686b98352 0x17ec41b428d8bee) (w 0x201a146c28d11a7 0x11942d28729087e 0xfec538837d04ba 0x1e64028811f01c2))) (q (q (w 0x1a742058c7319ca 0x29743928a3f12a2 0x212c3f4893f076e 0x163c257880f1036) (w 0x22bc5d285fb0ff6 0x11a414680ab010e 0x1fec35c80c9020a 0x17dc41b80ab0bf6)) (q (w 0x92c66f41058bf6 0x3394086852500c2 0x334c51f428d81d6 0x1fec146881b1096) (w 0x17ec06484d506f2 0x1114547840b0156 0xa36257810509fe 0x10fe3fb88b51005))))) (q (q (q (w 0x231c45786531035 0x13fc547840b09fe 0x102c146843f0bf6 0x111405584af151e) (w 0x1e62082c10509fe 0x21c42487e90bb2 0x4162fb8104851b 0x234a21fc0eb1311)) (q (w 0x326c2734105820a 0x2092232c4cf09a2 0x11a620584af0dd2 0x217c275861117b1) (w 0x30fc23484e68bb3 0x1344267864709d6 0x1ae4457846889cf 0x1764273850d08ca))) (q (q (w 0x32408288050bfa 0xe6448244658156 0x139e2fc884c88d3 0x352a232c10508ca) (w 0x1fc43d18767012e 0x119441f44eb810e 0x190c3744465820a 0x12bc53d882519ea)) (q (w 0x1114547840b100a 0x324082846509fe 0x3ac5dc44458156 0x111408285fc88cb) (w 0x21342fc8105107e 0x136c4024105820a 0x10e454f44458156 0x873))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(25,386577386038278515699307387713842374189073),(26,703177750965524787600633831443),(30,66498447071048940483936400),(41,193138595101796551330933891082),(67,95),(68,990912328102273181),(72,65289816399338940839149704),(82,14462634693044667080722),(85,8966113035201688485947),(100,76171292748756839694975132),(107,916151800327122249300331782194),(114,14942272563558670942235),(115,127008761233577),(116,222849156487367541195838472202),(127,1085463728873414798),(128,68915671624569631903293594),(130,76171292807305284319633614),(136,56826155070416369027842188),(137,66498483964537087903039633),(140,1040418382992457758),(151,15101280346),(152,85772108693537),(153,1121528813870399654),(154,11585118260682304167978),(161,86441664338046867269173273),(166,1099011915513651410),(174,10671562897),(188,14905419600110310195234),(193,31132754719893763979034655),(194,1135043461848539314),(198,2089335797133173826439968242941962),(201,1324114368627277863),(202,1324114369164148775),(229,70124486732194071539032209),(237,19949416053143706691321866),(238,2150183021712667094620374800023562),(239,10994736881380184383498),(244,8707921672960638042284),(247,93700606493217123155779634),(258,1080994218401956011),(263,76171182131347188388020378),(264,15906078861),(265,8892389092256384262289),(276,932356185419800747),(277,10603716638),(278,96218677321873),(289,247603725700719154157431570448),(297,13892698249),(299,131953275027600),(300,16913473660),(311,11289668611578937106450),(312,11289920813158069854226),(313,11289920815357093109778),(320,41210976806738123073608851340905463958),(326,69521499588928198326747183),(330,1135011021960085660),(332,34760565381074805980643366),(335,127558852731046),(337,9150548930945954291766),(352,65289853522512868277403784),(361,93696215596104448922165270),(363,1441184319908610073),(380,1414163272303001642),(381,1414163272303001626),(382,1414163272302936090),(383,47688224819178721033435256744558452750),(405,2515266397298923014271456770277404),(411,76472675473257231524511897),(412,76472675437228434505547921),(419,9150666051479267909830),(420,8523413676186255278230),(421,10551947470165694996494),(439,14499591248083033849922),(450,1468220762757857351),(461,8966176092743364436169),(467,1094502817254269129),(469,1040450824827379878),(478,12765628834200420605963),(479,12175256455500821782538),(480,12175328519691929477130),(482,131951999811617),(486,1053962723422486682),(497,129207784546474),(501,7896026205551489114135),(505,1139531115805270173),(507,8966144560948835467414),(508,2072800),(512,113812741644303),(524,12470404365078758055954),(525,12470512451469814947858),(526,12470512453668838203410),(536,86871888822305),(540,14832820437),(543,968376734893449369),(546,8966113035201688486074),(547,1094477526070509711),(551,9150404802557564420126),(552,14020088509751536091181),(554,1117021357562339383),(559,977399330801049742),(561,14497276047),(562,968376734893449358),(564,127558852731055),(571,16644841592),(572,8966171583096624423118),(574,15503999119),(576,123709488226505),(579,1094498968359354550),(583,1026944424662892697),(592,120407261962397),(604,247616118703174372530829410332),(607,7600743172038122463310),(610,1040455771086053551),(611,1026942225773822109),(617,981863889644036125),(619,16174759994),(620,1094495120471548054),(623,12618090910408166268998),(624,7526992243785515253896),(625,8929264587446643253417),(626,85771570913311),(627,2040048),(628,5111781311830805532666432163913928),(629,5801363412875189371964363345616928),(635,194620672491619),(636,194621209362531),(637,194621209395299),(639,15705358563),(640,16242229475),(641,16242262243),(657,1008923974476701785),(658,73450656103665879947215002),(661,8966090515552404955286),(666,6973693518111768363158),(667,1621353597059530792),(668,1621361843598065704),(669,93700606493217119598428207),(672,12349530255),(674,1117020816129196200),(675,1117024664621220008),(689,1089973376687194255),(690,16174530590),(694,1639370194860736556),(695,1639378441399271468),(696,1117015867252736089),(697,1085496717511073962),(699,76473598089726430331855014),(700,1139539913509134509),(701,1058458625931436205),(703,76171182140358783877128334),(704,927828394321231905),(705,1135037413930401964),(706,1135039063399170220),(707,1026938926232314009),(718,136355885244595),(726,549957784193497929607120731413282958934050),(731,921139219441970303187357696050),(732,7969961814928823419033),(733,37480722140563735033741346),(736,1117027414004367539),(737,1135043461982617780),(744,9298253512116429856951),(745,1058472916629209118),(747,9335106446426121814170),(750,109412398888122354550677578),(752,4612208495364099768382),(758,1441220604195176480),(759,28991799358),(767,1751936541212688394),(768,13892903054),(769,1769950939722170378),(770,1787965338231652362),(771,14315123789751604543522),(772,2312442300355490579888528234397714),(773,1823994135250616330),(774,1842008533760098314),(775,15089887040847405711394),(777,1094495120404332698),(778,2040032),(779,3514655),(780,3547451),(781,27716730939),(782,9298276039463032750258),(783,1094492919233421465),(785,3514649),(786,3547417),(787,1906700021514556485133593624100878),(788,3547421),(789,3383583),(793,136354474696759),(794,3547423),(796,252569993152190516990543462439),(797,14647165183078376472610),(798,14794739135668052885538),(799,3187043),(800,3186983),(802,3186987),(805,3252579),(808,133055471337683),(810,100615985512590),(811,127005405601937),(812,3547439),(813,129207314800785),(814,3186995),(817,1094498968963571890),(818,1040450275608232111),(819,16624574905800796888285198),(820,127008023134231),(821,2810167),(822,3547447),(823,1892581),(824,423371354281492506),(825,133055739773139),(826,6899906536318566621334),(827,123155504037921),(828,13208332681418425950255),(829,1135020366264647741),(830,10551929453568162258970),(833,96723215973969593140379680),(834,1058471821144867020),(835,1292567181674283040),(836,3547457),(837,3252585),(838,247613398103517356855681761290),(839,14647165200672710262850),(840,3318099),(841,14942313105852063088706),(842,15052993570294320398402),(846,3481935),(847,3514703),(850,68723436552224),(851,1135030266232520905),(852,396364600662482975),(854,9298240006267967250602),(855,62567150450249943745183770),(856,3449175),(857,3514711),(859,3383643),(860,1094501717473976503),(863,3514715),(866,9150666051479267631279),(868,128104850071694),(869,225331384312137681361747558431),(870,1053962173465305230),(871,1040451374918820039),(874,131951597060129),(875,1035951071811723303),(876,3449191),(877,11585073225236054728730),(878,56524034363536096271450254),(879,259998239548003133278107533346),(880,100617260548239),(883,16913408124),(885,1089990971020722319),(886,3481963),(889,32947139672586426409041964),(890,34760565381074806249078826),(891,11806195462790361382941),(892,103915594293390),(893,3800308532600788828174),(894,9298275992726473170974),(895,3449203),(896,927828394320977935),(897,10738720922),(899,4125806661722910743014263376384913609589063714),(900,2454431560583041301546289728946210),(902,3449209),(903,1058469622188712090),(904,16174923854),(905,1053945129088696474),(906,10671570977),(908,37783396492988639789695036),(909,423371354281426970),(910,423372453860212768),(911,14430101646),(912,623995230714383416589069009102),(913,28186492990),(914,28454928446),(915,34760417753075723381891134),(916,34456821090472030252523530),(923,123155906789409),(940,963870386016215063),(944,1085463728604979342),(959,132506654728337),(961,1089990971021189270),(965,123155906691105),(998,968374536943951935),(1000,810743601982406719),(1003,534846318737317434148089176200),(1010,123157383315624),(1030,65889777844154731103141898),(1035,2028384577732141402395546015252498),(1039,11806479223651947511833),(1043,6937183316948720518830955654995990),(1048,8486466127797655748697),(1053,117270269065076169429549090),(1077,8965680620359905665053),(1080,11806461176816637050897),(1090,118761685852343),(1092,11437373169657520111647),(1093,127008090284185),(1094,2629919),(1095,120410617364555),(1096,4612109390880442679325),(1097,10551947470165694996502),(1098,113813010899089),(1099,2941215),(1100,102816283074587),(1101,1697891148406128672),(1102,13893157015),(1103,14497276111),(1104,14430101593),(1105,1008908577219534875),(1106,1094503917638443206),(1107,94906506713487256108621874),(1108,2028404386888390116774549011972106),(1109,1026940026482163865),(1110,3383599),(1111,12215238719),(1112,8486484160886587252763),(1113,28723363902),(1115,123154966388783),(1116,3468267126628559273998),(1117,129206509478030),(1118,27716730942),(1119,4464634535077439062072),(1120,3088695),(1121,72538648572195291275821096),(1122,3481959),(1123,76171477315281166437671095),(1124,13893157031),(1125,127008761307334),(1126,1058466873409683663),(1127,13893189703),(1128,8966135553749580988598),(1129,16175022170),(1130,1094495670428688586),(1131,1695946),(1132,1026937277166223559),(1133,13893157009),(1134,1058448728514674830),(1135,1058448729051619470),(1136,91277699689437103546294314),(1137,1094477526137757846),(1138,101167352111254),(1139,1058459724436398255),(1140,103366643761179),(1141,1094478076094898346),(1143,131951864815675),(1144,13892698183),(1145,113812742332561),(1146,101167351095319),(1148,355810211233259542),(1149,10551929453568162258958),(1151,11142315338119512449038),(1152,7600878300365559554063),(1154,127558852591791),(1155,1013397337400287374),(1156,282280554095039643588122443794),(1158,1396182408629731366),(1159,1441220604195176496),(1161,1906700021816972425492386522808334),(1163,2629947),(1164,1013428124329910414),(1165,55314591967526261657600136),(1166,1441184870067208224),(1167,3449143),(1169,3416379),(1170,2580767),(1171,3481903),(1172,12617969311018801094687),(1175,199018786103370),(1176,10588710352276196474902),(1177,2810143),(1178,26296202859679909463449626),(1179,3800452647788931833870),(1180,1040432131183337622),(1181,123155772317757),(1182,3416445),(1183,136354475720761),(1186,133606032556210),(1187,986391133402873998),(1188,1062978718233223343),(1189,932341340804694166),(1190,138553498763325),(1191,1094504467595583658),(1192,3416411),(1193,127008023109774),(1194,1085494517078286505),(1195,1040432130981970062),(1196,8486484121853924925523),(1197,138548934582331),(1198,8670987648569557074094),(1199,1135002774078464046),(1201,28411823012470417455759374),(1202,8633787858466026315806),(1203,1040432681274720431),(1204,1053965465825370211),(1205,1040432681274695830),(1206,116560246309013),(1207,66196252509633430609363084),(1208,1008926173767655451),(1210,232747236229651964539936358414),(1211,1135030266030686301),(1212,8892371093802672767112),(1214,15503843473),(1215,423369154452783121),(1216,93698170950976262201860146),(1217,13893157039),(1218,14430101679),(1219,716158662750707862),(1221,136351858475181),(1222,37783211921947516931080224),(1225,3039543),(1226,7969898772231695442056),(1227,4464580491881910616120),(1228,13892771982),(1229,102816753819802),(1231,18740564079058765050282010),(1232,842261101920100502),(1233,247607957310063223078939590666),(1234,247607957051759260403119570954),(1235,264949393987766175309473579026),(1236,828762947891413043),(1237,3416435),(1238,1080966175754780699),(1239,91277847263391892178780174),(1240,13651153631026661179442),(1241,1058470170803519662),(1242,1053944579131490446),(1243,1040450824424702118),(1244,113811198918798),(1245,136349642858551),(1246,1053956124741918895),(1247,1085496717980573866),(1248,9150639005139001606187),(1250,96218677321870),(1251,113810192195734),(1252,1058466322848465038),(1253,129207314800782),(1254,3948026603128125538351),(1255,563001634427650090),(1256,11806461176817576706080),(1257,1139543212648317098),(1258,113811735707807),(1260,113811266068625),(1262,1058448728581857422),(1265,3416427),(1266,986391685037899935),(1267,1040455773166624934),(1268,96218006151318),(1269,9298248997517256466510),(1270,1058466323049865370),(1271,131951059410991),(1272,131953073455153),(1273,91819892490382),(1274,972895730905194646),(1275,8412728729038447386839),(1277,968389380955103382),(1278,14430126247),(1280,113813010899103),(1281,123709823844385),(1283,1080963428250878096),(1284,1026944424662982860),(1285,118211594543254),(1286,68915671633582329186009230),(1290,1026944424931451080),(1291,13872496542762007986201),(1292,118208238706842),(1296,1042418959786412277014991396902),(1297,1094477526070509718),(1298,1094477526070542490),(1299,96218006151321),(1300,11812593834),(1301,1026938926232289433),(1302,1094498968963555482),(1303,1666447868322136114),(1304,129207314800838),(1306,120410617782426),(1307,86441406115155582617075737),(1308,247615514129579597174357114890),(1309,37783396492988639521259576),(1310,3468402267056396288026),(1311,3948017612972844769342),(1312,247615514018881117783834509330),(1314,11806479191216153165853),(1315,986391685037965471),(1316,708130115437997659825648148505),(1317,96767761850508),(1318,1040449725517127830),(1319,1139539913509396685),(1320,1099011914909311159),(1321,932347937874485393),(1322,102815746965565),(1323,14698537165),(1324,1094498968896454834),(1325,28413114347620815381717014),(1326,27918057534),(1327,12282306713),(1328,6789122479188201341073),(1329,102816149790893),(1330,133606435258599),(1331,15571149026),(1332,87421510402081),(1334,423370803921633306),(1336,3468267139824309649430),(1337,36573474423075646063656985),(1338,14497276114),(1339,1013430876934185105),(1340,15975159621249294188566),(1341,9298276039463032807607),(1342,1053962174002225353),(1343,100616052662417),(1344,824256049930616982),(1345,109413689344166),(1347,127008761307311),(1348,8966135536155247419546),(1349,1695819),(1351,9298276039463033012434),(1352,16979968046),(1353,118208238706833),(1354,11437373169657520209951),(1356,8707921672962785788108),(1357,101167351988383),(1358,15772377295),(1361,36574286084318489246695449),(1362,86441110967250403264249873),(1364,15089999657227509891106),(1365,13892698187),(1366,15503843487),(1367,16617114724944771795730637837180223498),(1368,127008023109791),(1369,544987235649716256),(1371,1526756559844163594),(1372,8458366497383650343857979038072858),(1374,3468267126628559306774),(1375,1950092727538876448),(1378,76171292834334579537576138),(1379,9298240006267967471818),(1380,2028466291749552967052931537059858),(1382,100616052662414),(1383,113810192195726),(1386,13208337187768711700559),(1387,3039579),(1388,544757697290793403921059741836),(1389,14430126223),(1391,32947139636544433371283490),(1392,1085494518957662409),(1393,824258249557745814),(1394,127008761372855),(1395,623996742166823858302160109778),(1396,74961665934843113161072789),(1397,972895730301067417),(1398,1139544311555596466),(1399,1378133375638200343),(1400,87971601793169),(1402,1085496717980950733),(1403,7564079388915934544008),(1405,1630361895557636173),(1406,133605361385687),(1407,13318999609771288756258),(1409,127008761258150),(1410,4929066278123741773621262914387994),(1411,8486430102296889712670),(1413,986391685037965469),(1414,1135043461982617789),(1415,720655664502865969),(1417,127008090284182),(1418,133053592027315),(1419,1089973926376063130),(1421,1855517135095595040),(1422,8929282601297611768013),(1423,1711436585663037499),(1424,423370803787333661),(1428,8929278094399113904282),(1429,12416393279),(1431,118761685827743),(1432,1089973376687325334),(1433,1089998115900416159),(1434,12618090908207934595091),(1435,1085496717980852429),(1436,8670987640872774353070),(1437,127008090284215),(1438,8929215044004330766538),(1440,1441220604195110944),(1441,1765467132310962215),(1442,8929070911221921120426),(1443,4280162592940142247998),(1444,65288746528717261354746001),(1445,8966176069101918019757),(1447,130306826453197),(1448,1094478076094898330),(1449,53199119357155448965939336),(1451,133603213639863),(1452,13097638680886774136866),(1453,129206509478086),(1454,932332544577454225),(1455,1044962122311327951),(1456,1058466323519676623),(1457,1040451924875927757),(1458,8929237562002467578061),(1459,129204025663563),(1460,8929215044004330725581),(1461,8412701696994047139994),(1462,13651153627726985224245),(1463,127007486197961),(1464,1058472920723677391),(1465,14020088512500852293692),(1466,127008761372879),(1467,11437499272096421175318),(1468,13208413748962376736809),(1469,1089973376687399062),(1470,52174511276858908223245567086349860904),(1471,13893181582),(1472,113810125045910),(1473,13893156879),(1474,127006881923177),(1476,1117015867454570701),(1477,828762948696793241),(1478,163425616602537183590800834570),(1479,1630397080533745738),(1480,1666430276136091730),(1483,127008761307319),(1484,133055538471123),(1485,14430101649),(1487,13893181585),(1488,12618090910408166268950),(1489,15101018170),(1490,1425454),(1491,309521584070535899066608844832),(1492,100616454479923),(1493,16175071356),(1494,824246703410585742),(1495,1117024664621359281),(1496,111611974123661),(1498,614091710584585833374241325254),(1499,8375664079363223412878),(1501,118761685901462),(1502,15100985398),(1503,1013428126947156118),(1504,1490998),(1505,16980033590),(1506,136351656902713),(1507,12214796342),(1508,1058448728716075162),(1509,11812593815),(1510,11031603344631304355874),(1512,11806479223652149010464),(1513,14315123789751940145186),(1515,14942272563556993196059),(1516,1026944424931295389),(1517,14905419600110645796898),(1518,102816485294234),(1519,1139531114798727325),(1520,133605831155925),(1522,16174727222),(1523,14020088512500852293691),(1524,1058449279075868826),(1525,8966176092744169758924),(1526,1085463729074946190),(1527,118209782366383),(1528,282280555164959807612756787240),(1529,109413152407694),(1530,1878064824006098994),(1531,1044962122311000233),(1532,1013397337870123150),(1533,113812742463647),(1534,8670987648019868377263),(1535,896304296508899468),(1536,6973711525362110013470),(1538,1040428282691272873),(1539,9187446931491174793366),(1540,16979836958),(1541,3652689537967054798858),(1542,118211393175697),(1543,132506990280809),(1544,3468267135425726201894),(1545,109411771653782901061181479),(1546,12212194965348715659298),(1547,13651113095330338922551),(1549,118761685827751),(1550,11437499272096421175334),(1551,74962256293718162583183510),(1552,13208386729564038815782),(1553,9150634525731381903510),(1554,103915594293407),(1555,37783396502000237560561704),(1556,1085463729074913439),(1557,1040445325658235025),(1558,1094503917571063974),(1559,1094503917638443174),(1560,102816753819818),(1561,101716571013289),(1562,127008760971335),(1563,7969898751338826875028),(1564,837765749569536142),(1565,96217939001494),(1566,842269349196808334),(1567,1491007),(1570,1013397337601654926),(1571,1425471),(1572,833266548525547670),(1573,102815948431406),(1575,6899906538516851638414),(1577,118209245339802),(1579,968376735967207581),(1582,8929070911222122463386),(1583,9298248963432396005392),(1584,7600878270131204579382),(1585,8486321992267675230262),(1586,127008760971369),(1587,127005405601934),(1588,127008761053359),(1589,96768768680081),(1590,8375664084311025746090),(1591,1121521114201645228),(1593,12765628834750780792858),(1594,990912328639144093),(1595,3357663246472329019406),(1596,13355929156955920621615),(1597,1121523315976298665),(1598,9298194954321929101383),(1599,15100739608),(1600,9150666051479267508390),(1601,824246153520562329),(1602,101167352111263),(1603,1013406134097330321),(1604,13892968599),(1606,810742502202212376),(1607,828762948696924319),(1608,1116991675178483832),(1609,13355924648408021327914),(1612,13651113095330339184727),(1613,8412728729038313152669),(1615,124806650757288),(1616,8412557571359201657000),(1617,1135040163111444597),(1618,9150404784419448447030),(1619,8043627195683057156252),(1620,103367400738063698075312153),(1621,129205167063215),(1622,13892968618),(1623,1058448728514674833),(1624,8412557571909225906329),(1625,109413756493990),(1626,8412557571909225906326),(1627,8486430115490425069607),(1628,113811198918822),(1629,1008926177123721291),(1632,1035926881885814886),(1633,9150620988537844391975),(1634,247616118481759394950677676042),(1635,3367548648892281095422663763606074239930875922),(1636,1139544311555645621),(1637,96768768655375),(1638,93694038682141518159069203),(1639,1008919569383022607),(1640,23878056036510077672480790),(1641,1294399),(1642,747786514375139103323181146126),(1643,72541969418522507976229004),(1644,1035914785915191329),(1645,1099011913835569335),(1646,133605361377423),(1647,96768768680078),(1648,7895918079570966880271),(1649,101167352037529),(1650,102815075917981),(1651,1085468127255675049),(1652,6126025544605040431963892701560870),(1653,1040432681274704047),(1654,3367551376800435427685103380448792050972033058),(1655,123709554950237),(1656,74962256293718159898493070),(1657,9150666051479267631270),(1658,123707608785053),(1660,788217906391629969),(1661,1914089222441812010),(1662,927825091356794911),(1663,1040432130981044275),(1664,100617126535310),(1665,113811735838895),(1666,101167352119471),(1667,1753174),(1669,100617059295386),(1670,14351864159359312584731),(1671,10884029392041627942946),(1672,108816532174561988472799270),(1673,2028404386283927211470834052096027),(1674,117570471175457090184601610),(1675,247607957310063223079140941863),(1676,213862125977699),(1677,1855517135364096048),(1678,122406174417886809864421391),(1679,129206173704365),(1681,1040432130981740587),(1682,111829881547431942942285874),(1683,828762948696719399),(1684,123323642009937538569273382),(1685,59485386955573298366970991795922845730),(1686,2028404384168196360188290884845583),(1687,65288746582760457151651976),(1688,1116992773615460380),(1690,113811266068646),(1691,96768164479022),(1692,3288653839),(1693,2312442299146564760276648040136722),(1694,108202661326189092844003375),(1695,117269494108169190139822114),(1696,14955417426364607916704153666395979791),(1697,28412671625748202878320657),(1698,842269349196734606),(1701,708130115142863273691581767702),(1702,824254950418817166),(1703,1085492866602901649),(1704,1116992772810154000),(1705,792356585258722878209776803872),(1706,138554572505149),(1708,37782400260703023943385119),(1709,206716307021912),(1710,6491118844266153455190125421264910),(1711,931007081019916751987667042360),(1712,16617195854582279560451134474103775242),(1713,6383294111765278867592),(1714,55617266144289887205113992),(1715,96723363809133160227602464),(1716,1062978719843836077),(1717,8707655931444491026493),(1718,6863008500583537827867),(1719,9335147005211651268781),(1720,2069053383902744706180982057000994),(1721,127004733890631),(1722,4243174508307478405146),(1723,13208332681419566997542),(1724,1117005969499996217),(1725,111829881506892948957519927),(1727,5030572426815351926442546225660040),(1728,2332724718724998253256492586385418),(1729,1026919682966642856),(1730,108203104088588605979025455),(1731,9150639005135377129515),(1732,1080992565912002603),(1733,131953476337832),(1734,1080990360245231687),(1735,9298276039463033053394),(1736,9298140900131283918875),(1738,623996742129952812826934886456),(1741,128654740144299),(1742,5111781311527983705351631221014588),(1743,6937153602757642903437406078885910),(1744,74962256293718160435437736),(1745,1080947481573531735),(1746,9298212923639857995875),(1747,8966176091094701007063),(1748,15975362285431414972430),(1749,6494033124652764766344),(1750,1139531116342124698),(1751,109412029908202684592807978),(1753,74962293209726506155507880),(1754,1085481321395208337),(1755,123707340349585),(1757,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ff226dc2371451 0x79c1848a750b3e 0xc3c2cf8a748a1b 0x2824286810b041e) (w 0x32426885fb0d0a 0x2522107c10503ce 0x1352286c3e707c2 0x414107850d0872)) (q (w 0x326c1cd420f888a 0xe6e27e866f09d2 0x734187810b0611 0x644028825d044a) (w 0x21bc3f887a30a76 0x247c5d28445104a 0xe6c39289270e46 0x324082820f0bf6))) (q (q (w 0x33942fd887f010e 0x22bc064844509da 0xb44510410b841e 0x326c4428bd88737) (w 0x324085827b030a 0x1cc3c5410b888a 0x6161ad835d046e 0x61416385b91789)) (q (w 0xc44196810d193e 0x344231830b08ca 0x29d4205859f0936 0x19fc52e8951095e) (w 0x32da0c2c087117a 0x163411b8c11051a 0x21c16889970a62 0x124c21f87e910a2)))) (q (q (q (w 0x73421c818508de 0xf842bd85610ab6 0x10e426a83e707d2 0x2e9435384450192) (w 0x42c390820f115e 0x61608585fd020a 0x124c0ce861f193d 0x15ec05c852b1446)) (q (w 0x10e426a88c707c2 0x42c0c281050d4e 0x6162fc810b888a 0x42c05585f71009) (w 0xc340868a188157 0x6443f8410d81d6 0x104112820f90de 0x2e9408681cd08ca))) (q (q (w 0x22bc04385ef0cb2 0x1fc40c187a2821b 0x2e94412810d10de 0x17dc2b081cd115e) (w 0x42c06480ab0a1a 0x10e426a83e107ce 0x3260c281050e42 0x15ec63780b911c5)) (q (w 0xf9c1f0855b0156 0x614085843909aa 0x4bc055c0c9020a 0x17d4055c0ab106e) (w 0x4162f988048193 0x42e04389311a95 0x2132055c5f30155 0x1cba055c0ab0192))))) (q (q (q (q (w 0xd82064c76d02a2 0x57439e410d89b6 0x61632586f08307 0x322146c0871479) (w 0x27ac41440c989ca 0xb1c12e899e87cf 0xfa60d2896b058a 0x4aa093c087024d)) (q (w 0x21c22b412b810e 0x4a60438128888b 0x1272096c0870259 0x21c24d4457810e) (w 0x1266043849888cb 0x117222dc08708b5 0x21c22c445d810e 0x126e043849e88b3))) (q (q (w 0x22e21fdc08707f5 0x21c4ba449d810e 0x13560438962893f 0x28ea26dc0871121) (w 0x21c53844e5810e 0x13b60438a7289d3 0x22fa286c0871179 0x21c2f7452b810e)) (q (w 0x156e04387228a77 0x22ca2bdc08714b9 0x21c39245b9810e 0x17be0438a6c8bb3) (w 0x186a308c0871579 0x21c4e7461b810e 0xa6604382988c3f 0x2c82321c087168d)))) (q (q (q (w 0x21c0a14647810e 0x178604385e08287 0x19c2325c0870e31 0x21c5824653810e) (w 0x19c60438ab28cdf 0x1c72342c0871399 0x21c55c46a7810e 0x1bd604386f48dd3)) (q (w 0x24da38cc0871821 0x21c38d471d810e 0x1c860438d428e37 0x35d2391c0871ab1) (w 0x21c4894725810e 0x22460438d94900f 0x189a457c0871b39 0x21c6cf4627810e))) (q (q (w 0x22d60438a489167 0x25fa45cc087132d 0x21c41348bd810e 0x22fe0438a5a904f) (w 0x8d2043c0871a95 0x16e215cc2b90016 0x1acc22d48c78d7e 0x1d641f5878c91c7)) (q (w 0x1d6600a8cb287d7 0x23de2a088ed880a 0x1ce247ec93308b9 0x11c095473999c2) (w 0x1bae00586ea9207 0x242e1a5888d0bd9 0x21f232bc2450cad 0x2e45dd49118bf6)))))) (q (q (q (q (q (w 0x40607781009227 0x1a3621780830d19 0x22a248ac1af043d 0x88403d802d035e) (w 0x196409581290446 0x72a454c28b0c6a 0x72e0cf853f05ca 0x248607581590271)) (q (w 0xd7a48ac91519d9 0x22a634483611152 0x25405e8079024d 0x1a2432c8d5c80f3) (w 0xb24189835a812b 0x73c0ea860b02f2 0x196411182210316 0x16e2495c3410d12))) (q (q (w 0x24c6096892d8c2e 0x346a488c911109d 0x17c42e049378a1a 0x75c2f745c18bd6) (w 0x250e1d28a309283 0x126a4a4c15b1341 0x2b5c24d496192a2 0xa2440b49638b32)) (q (w 0x205e19f85990b26 0x14ba4b9c3010589 0x18045114975834a 0x25fe2d58a1692f7) (w 0x126a4c4c4130519 0x13d443c498f8826 0x84610880709323 0x7fc1e7822903d5)))) (q (q (q (w 0xf3e13488048453 0xbf2499c93308b1 0x2c6a4cbc1fd03ee 0x114094499d8a1a) (w 0x200438e87de933f 0x104c23249a199aa 0x2736209845c9387 0x273e3fd86f70ef1)) (q (w 0x2a524ebc24714c5 0x79c08649db84ba 0x21ae25a886a821b 0x11724efc149146d) (w 0x114c1fd49e18d66 0x15ea229c69f025a 0xef46b049eb97ea 0x254425984b10936))) (q (q (w 0x1b2c2bd8a3f06fe 0x141432149f9876e 0x5dc2aa49ff8a16 0xd944fc4a0582e6) (w 0x281420986cb13fe 0xd961db857b13c6 0x1172365c0510259 0x27e624d812d07ea)) (q (w 0x14ea0a1c0d50285 0x134408949ff957e 0x7c056891a8227 0x13464468126803f) (w 0x952343c6870251 0x176248dc17d0302 0x1f43044a0f8dda 0x182614386089423))))) (q (q (q (q (w 0x1b7a509c1a71971 0xaa468846df836a 0xcc41968186942f 0x286e1db849a9433) (w 0x1f8c3f78a1d8826 0x28743d24a1f8fce 0x28763c987970f42 0x2692510c3d5077d)) (q (w 0x4a417e802903a6 0x15ec49185b90c2e 0xb6c0194a33867e 0x28de25a832906c6) (w 0x28ee0a883170d4d 0xe0c51ec8e30b71 0x7e414789a49487 0xd8403c80bd0366))) (q (q (w 0x16ac2f04079817e 0x8fc120883a817b 0x362a05fc35f06ba 0xa6c1178c33040e) (w 0x68c4b981a30367 0x13d44b1428f91ca 0x21bc0688877076e 0x255c09f88dd104a)) (q (w 0x104c12e80611972 0x20cc14789e5107e 0x68c511887d0f9a 0x30ea147c1a3058a) (w 0x334c14782c5060e 0x23a4552428f8346 0x8dc1b0867f0c56 0xb1c147822f0366)))) (q (q (q (w 0x1e8c0a58065104a 0x283402b874500c2 0x217c47282750346 0xa441ec85ba8367) (w 0x15442aa85db0b2a 0x8fc06b84f506ba 0x21bc37f86890dda 0x156c29d85d9133a)) (q (w 0x140c650847d0356 0x7340f381e110ee 0x1d143d1814b0366 0x1eec506805700c2) (w 0x974147887d10be 0x21fc47282c704ea 0x6ca06bc1a31446 0x35c1738d8b03c2))) (q (q (w 0x68c162827511ca 0x1e603c835c81af 0x9c31186170cfe 0x12742dc850d0c22) (w 0x204c3d18cd30292 0xd720d9c85d0f76 0xb7c0d9428f89a2 0x2e43b3883308ea)) (q (w 0x2cc43f8093015a 0x15ea06bc4e701ae 0x51426d41b399a6 0xb9e35985b88523) (w 0x13c2268ca0f0aa9 0xb4440445e1891e 0x1645ff84048c47 0xfa3e6c48f07ca))))))) (q (q (q (q (q (q (w 0x1bc1c5820917b2 0xf8402c8019080a 0xf8646b87cd09e2 0x20123e6c1450f09) (w 0x2b7a41dc83f01c6 0x258e2f188e987be 0x17ba4b9ca790a75 0x10b420e45ef84d2)) (q (w 0x5e24d2c45b08ba 0xc4c30349e58626 0x283e0928d1505f6 0x18442748d0d1a7d) (w 0x14ec30c89a3141e 0x29260fd88e8941f 0x17aa52dc34f0455 0x133463a85c10876))) (q (q (w 0x6e446e443b866a 0xfea2e0c1e70462 0x9d415f4a5d80a2 0x14442f54a6385c2) (w 0x23f447d45118a26 0x91c0c345138146 0x9d4673822f14d7 0x1d740a4879894db)) (q (w 0x25a64b4884894df 0x2732538c8f91035 0xf9401f49cd8706 0x1c410181ea87cb) (w 0x29e62fc861494e7 0x238c542c3430b71 0x2a366aa835e91c7 0x1cb254bc3931a0d)))) (q (q (q (w 0x10f4214472d8652 0x2a86496834a953f 0x20dc45a8925114d 0x1d7441687790f32) (w 0x49c3d1482d8ff6 0x266c0c348a78c6a 0x296c49848b58376 0x26c22d4925823a)) (q (w 0x195603186549263 0x13d428e81b5102d 0xd8c2b38d690faa 0x257c0f885e7006a) (w 0x25fc3ed82e30fa2 0x2cac0dd81890ea2 0x1eac15f82c5058e 0x1f3c3e1833f0f8a))) (q (q (w 0x104c3b787dd096a 0x159c4af85e6806b 0x166427a87d50aba 0x1c5c01a825d060e) (w 0x18a4462870d0dfe 0x1af435d86b70d12 0x1f2420984650d82 0x5043ee84b50f06)) (q (w 0x14043e987d9027a 0x18c075876f12f6 0x34407887cb0166 0x8ac19f87c50f86) (w 0x1f0a01ac22b155a 0x2a4401a8b810166 0xd0c1a0822b0f8e 0x68c33a8cb8806b))))) (q (q (q (q (w 0x68c4da43639296 0xd8e059806706c6 0x237c3fc44658a92 0x19c19f83631396) (w 0x252c46f80f486c7 0x125407c80670166 0xcc1208a368abb 0x115c36086890c52)) (q (w 0x252c62280d10eca 0x21643dc88110166 0xca403381510aba 0x11941b18a010762) (w 0x1d0c46f87328067 0x19c19f84650066 0x96c0df8c8e8067 0x8cc4da81e1060e))) (q (q (w 0x2cc4a581a31972 0xcc61f446580ce 0xd8a019c0350456 0x8ac61f8033096a) (w 0x2cc1154033806a 0x17ec2324363987e 0x56c3b9846591be 0xcfc0198363027a)) (q (w 0xd461f822b00ce 0x119603384648067 0xcfc23285f51015 0xd41158c3f0066) (w 0x6fc14981868067 0x68c1198c39058a 0xcfc3ff8067190a 0x2cac1838c8e88cb)))) (q (q (q (w 0x3ac0b781a31972 0xd8c4a5813d08ca 0xd41158067187e 0xf2407a40338066) (w 0x68c11a867503da 0x91450080671296 0x2cc033813d02b2 0x8ac03380331a02)) (q (w 0x1fda019cc3f006a 0xd461f833f189e 0x184115813f0066 0x30fc05980350456) (w 0x47466940338456 0x5446440338066 0x184447a8652806b 0x7b6205844482df))) (q (q (w 0x8ae00a80131445 0xd41624363913a 0x1c441b1c27b06c6 0x111e006844688cb) (w 0x119623283631049 0x25122aeccfd0f25 0x80445a8629993e 0xa6c0dd827b144a)) (q (w 0x9ec15f82c516a2 0x13262648b688403 0x7b233ac3051451 0x3c468541ed8706) (w 0x1c400c816a8d6f 0x18a40c346bb80e6 0x1af66d687368c53 0x26fa360c3351615)))))) (q (q (q (q (q (w 0xd44043475183ca 0x72e12881ca810f 0x277a3b7c34d11c1 0x59c08947ab868a) (w 0x161e1b885868227 0x1bda1f0c16907c1 0xd4440346f7867e 0xd461a886268f87)) (q (w 0x772313c33f117d 0xcfc51d41dd82e6 0xa461a282908f8b 0xae236fc5070dbd) (w 0x334c27542b9860e 0x42e1a7810a89d7 0x354a1a7c3690d19 0xda46c0468d8686))) (q (q (w 0x1f1e1a18d6686d3 0xbfa3e4c343114d 0xcfc1f442ff867e 0xd161a288a887d3) (w 0x161a04ac3430129 0xd3437d437586ea 0xa061d482808b0f 0x2bf21d4c5c51121)) (q (w 0x19f468346fb890a 0xe0c02385128f97 0x1f3e0328cde8a27 0x261a3e8c0a71875) (w 0xcbc64f47d381da 0xe5c4c1432f8666 0x1f56168878c8667 0x332a3eccd391111)))) (q (q (q (w 0x10438f47db846e 0x1ffe02089528fbb 0x1de218ec31d08a1 0x104c4d8445181b2) (w 0x1260248744900f 0x205e3aa82df1011 0x95a448c2d50a55 0x70c602425780de)) (q (w 0x38c3fb489d97ee 0x286a453c7931032 0x78c51448a981c6 0x22fe0dc8a80916b) (w 0x1e9a464c2850e51 0x188c3ef48df8faa 0x1fc4168887e8c47 0x110622085c291c3))) (q (q (w 0x210447ac2d10bd9 0x257e0eb8c92928b 0x20924bdcccf0f31 0x261e3d1898380a2) (w 0x256c3b983291015 0x256e33888868ee7 0x11124dfc24b14d5 0xe408b49df8706)) (q (w 0x286e0ac8a7e9403 0x12b625586730959 0x2372339c0410b0d 0x36344124a37802a) (w 0x1fb4051879e9477 0x1de40a8873c94d7 0x24a46308a6a9503 0x11145838459088a))))) (q (q (q (q (w 0x29ae4f886a6888b 0xb40eec1f303b9 0x1e9a553c2fb05f2 0x23aa556c74f05be) (w 0x17d45374ab383d6 0x2ae66138550956b 0x1d255dc3df0971 0x8cc02b8141000e)) (q (w 0x9343d14abd80ae 0x17ec3d14abd957a 0x2b060d38234957f 0x2d4a561c09309d1) (w 0x274443c4acb8032 0x231c63949d18fde 0x33414e80c6918f 0x2b460eb8822853b))) (q (q (w 0x1cc2229c61708a5 0x28c30b87e3154a 0x1c6a569c6110b72 0xf6c24c4ad783ae) (w 0x2bce0a5873a95bb 0x258257ccd6d0fcd 0xedc0d98a8508a6 0x21ba4b0c05119a6)) (q (w 0x21f441f88771a4a 0x82412b4b019066 0x1e9c23a874e84af 0x83410188ea960b) (w 0x2c262fa8850960f 0x2c2e06c83170e35 0x3332588c2df0e99 0xf742a74b198142)))) (q (q (q (w 0x6bc28e43dd87aa 0x17ec3c54b1b836e 0xd261a48c809643 0x11fe210847f08cd) (w 0x1c6433f82a9121d 0xc640eb850d0d0a 0x2c8e0a787788553 0x26e2592cc630fdd)) (q (w 0x250c1bd49b980ce 0x1b9429c494396c2 0x2cae34f83fa964f 0x34f2596c69d0bb1) (w 0x161c2ad854d0db2 0x2cb61c18b2d07f6 0x4a259fc64f03bd 0x345c38d4b47925a))) (q (q (w 0x32841624b4d8ca6 0x1d140a587a296a3 0x2d861748ce296ab 0xd1e29385d5068d) (w 0x29ba150c2a1022d 0x2672293c14113aa 0x28344cd80ef0192 0x2da61198237058e)) (q (w 0x101c18380130575 0x1941f78465095a 0x32d25c3c1a31972 0x68c65c81e11912) (w 0x68c35b803316d2 0x2e1a5b4c3ef00ca 0x52c1d8899d058e 0x215c42d879d0dea)))))))) (q (q (q (q (q (q (q (w 0x1adc019873f10c6 0x8cc11b8cb9039a 0x140c5cb80650346 0x2da41f7846511ce) (w 0x7f460a83be8d6f 0x1df20fec50907b2 0x141427a8915064a 0x5c40d781fd0aa2)) (q (w 0x196411087190056 0xcc2ec86ed0a76 0x1a6c51041af8516 0x9742cc84170c1a) (w 0x7342a681d90612 0x15ec4d581af02e6 0xcc3538311133a 0x1141a241af86ce))) (q (q (w 0xefe3d2874703fb 0xd9c0d788610f7a 0x6be06480330a76 0x2e421b3c815077d) (w 0x7344d38309082e 0x231427a86f51636 0xefe2bd89ab0bb2 0x14ec1df81fd0f3d)) (q (w 0x1a9c188899d0516 0x1cfe2ec86ed140a 0x1cfe39f899f0f21 0x1cfc39a83bf0e81) (w 0xa2c683853b06ce 0x28143538311133a 0x6bc49785d90dda 0x3bc0788d070192)))) (q (q (q (w 0x1764376849501a2 0xefc1b341af8066 0x1ce4284836b122a 0x8842a984d103e2) (w 0xc4418681cd03d6 0xa9c4ce86a70516 0x281429d8659174a 0xf20f5c5d90dda)) (q (w 0x32426184a9153e 0xf0c0f581410f16 0x6bc25686550762 0x2e5c5428617054e) (w 0xcc35b8ba50a06 0x147201ec3ef08ca 0x153c10b8567181e 0x13d446b83b10dea))) (q (q (w 0x27bc11e87470e82 0x1bb4462803d046e 0x2e942818b970bb2 0xfbc23280330d6e) (w 0x6be11e81fc807b 0x6ba0f5c0f10ca9 0x1ee43a187a10296 0x14ec01e881110b2)) (q (w 0xcc35b8ba503d6 0x31a01eca9d07de 0x194425441fd886e 0x2132145c4c309e2) (w 0x734080836784a2 0x212400c86f500ea 0xa2c29388471096 0xcc07784ad0762))))) (q (q (q (q (w 0x196c2818b9700b2 0xfbc23289110282 0x2d9400c84e086d7 0x5041b587370862) (w 0xfbc232805903d6 0x164129436b807a 0xefe6cd8a7284a7 0x1bd404c82190255)) (q (w 0x21bc41988770ece 0xec4546887d0f46 0x1a242dc861711ae 0x11942818b970a76) (w 0x5a45d283ef0066 0x154e02c825309c2 0x9d464682df1921 0x26741638a790576))) (q (q (w 0x35146448249046e 0xcc2a981a30466 0xfbc12984e102d2 0x59c145455380b2) (w 0x2d942fd855301de 0xfbc232865b03d6 0xc322a9c36b007a 0x8dc1888233077e)) (q (w 0xb0c163899d13fe 0x101400a80090026 0x3bc1f780590066 0xefe1b5803d0cb6) (w 0x267411b82110b19 0xb0c52f82c70a8a 0x138400a801302d6 0x2e7c2fb8a57080a)))) (q (q (q (w 0x2e5c02c81eb0066 0xfbc23282530a06 0x1014163875882d7 0x2e92108c03d00b2) (w 0x1a2411b87c71a02 0xefc0b5853b133a 0x164019836b0aa6 0x5ae1f7865b0422)) (q (w 0x27c09483211a59 0x1eec3d188330f02 0x3443e4881310ba 0x80c65c830d174a) (w 0x8dc18886bb007e 0x7ac39b899d13fe 0x5ac264821100b2 0xcc29d85b90c2e))) (q (q (w 0x10ea01fc3ef08ca 0xfc3608bdf040a 0x11940b584c90cb6 0x17d40b585f307de) (w 0xf601e803502d6 0x20e44308c99105d 0x1d2a01fc50b0a0a 0x5ae39d8749100e)) (q (w 0x263c42184db0eed 0x101413a8a8283d7 0x81603281a3141a 0x8460a089d50f15) (w 0x2e9410888bd0e79 0xb1c2fd8847040a 0x9d6579879684a7 0x26740a089d516a9)))))) (q (q (q (q (q (w 0xdae1f7803313de 0x8cc0f0817f04b5 0x1940d18cb9040a 0x8141b58ba4840b) (w 0x81647b82c704a6 0x1e7c3cb8d250f41 0x1d1402287a284a7 0xefe005899886d7)) (q (w 0xb0c16281c71941 0x27c44ce443b8a1e 0xb7c2fa8d5e8993 0xcc426850d0e16) (w 0x5844ea44e187de 0x1da465487a68a1f 0x154e41a88831082 0x1acc2a984e10ecd))) (q (q (w 0x814426850f150a 0x11d441944e1807a 0x1386270887f0ece 0x143e3b481490f4d) (w 0x154e3b381490f45 0x13861b184e11749 0x137a328c5fb0eb9 0xfbc01982e711e2)) (q (w 0x15c441b8d07109e 0x17ec01e820500b2 0x2c3a270c36309c2 0x25c408f834502c6) (w 0x104c4c7845d024a 0x203c3da884f0f32 0x1acc35f89ab007e 0xec4542853b0af6)))) (q (q (q (w 0xfbc019840506fa 0x57402c88d70032 0xf441b803d040a 0x13841b18ba51a0e) (w 0x5fc12a43638bf6 0x5a403a83e104ae 0x2e2422188d88cab 0x6e400f8b49002e)) (q (w 0x1d412b825502fe 0x16400c8655015a 0xd841638cb084af 0xcc29d8689046e) (w 0xd8c12b814107de 0x329a221c4e1040a 0x5fc22141ff83fe 0x1a9c18881ff04aa))) (q (q (w 0xfbc019803d046e 0x95c0b1814102ba 0x5fe270820506c6 0xc320ffc3e511ad) (w 0x1c40ff820d0406 0x95c0b180f302fe 0x641b1815d007a 0x1c6270820500b2)) (q (w 0x8a4644837916a1 0x8cc6a68caf1972 0xf402c8d450346 0xf653c8071040a) (w 0x68c01e8c390fc9 0x1dcc416407180ca 0x4445d883fe82ff 0x272419d80f702fe))))) (q (q (q (q (w 0x1d642f8816d04ba 0x6fc6a68c85057a 0xf44da8c3900e2 0x149c03281a30466) (w 0x1c417188ec80e3 0x1c60d18b6100ca 0x2d82088c1af0a75 0x34343d54035806a)) (q (w 0xb5c50d8bd30f46 0x21743dd880511de 0x185c34487671026 0x14ec26489ff133a) (w 0x22020b6cba5150a 0x1eac3b3417f8c3e 0x5b20d7c7a31076 0xd468388f7058e))) (q (q (w 0xf41f7803300e2 0x17b444688928067 0xd7411b8d6a80e3 0x34603416d86c2) (w 0xcc05c83950e3e 0x149a019c5f70bf2 0xce2fc8033006a 0xe545158af71819)) (q (w 0x504423801900b2 0x7fe1708d64806b 0x5c046838b0921 0x61c0ce801f1692) (w 0x1cdc42381ff1ac6 0x16400c803513aa 0x2b401981410422 0xd621e81fc803f)))) (q (q (q (w 0x861c58021075d 0x149a0cec0b91415 0x9ec52c401f803e 0x80e2918aa283fb) (w 0x68c0f08247045d 0x1e740a2877a840b 0x641f08074841b 0x1cdc0a0821180b2)) (q (w 0x83610680c90862 0x1dd2114c5fb0f01 0xa545f4420d841a 0x5f450342579792) (w 0xc441868772852b 0xd8e2c5852885c7 0xde60d3847d0466 0x33c21c5cd8f14e9))) (q (q (w 0xd221f2c47d034e 0x7242a343498352 0x8a43bc41c9875a 0xd843ec88fa8453) (w 0xeb634486350cda 0x1840d186dd027d 0x1012221c0b307ff 0x25fc3a64491952e)) (q (w 0xb4454a44e19622 0x1fac3f08a328a4f 0xa140b9807d0556 0x1c6c32986110482) (w 0xc6419f86a513fe 0x19562fd88508483 0xfb2249c5fb0925 0x13dc321457f8afe))))))) (q (q (q (q (q (q (w 0x182c52086d10b5e 0x2cca2d7c3b9076e 0x196e4ba801307fe 0x360a35bc0b319a5) (w 0x321416288bf0526 0x1b060b08cf88d77 0x334c35b8061189d 0x1adc6698061027e)) (q (w 0x205a35bc3411782 0x89c35d46dd8bf2 0xcfc35b8ba28d77 0x1ade19f86b70ff6) (w 0x311a39acba30ff5 0x324c3dc46b78d6e 0x206a39cc17302ee 0x8c239dc84b118e))) (q (q (w 0x8c63d381cd00b6 0x33e419f81410d4d 0x3443a48231046e 0x27043d3880905ea) (w 0x1e145fc88508463 0x1e9c11b80610f8a 0x27040e682311452 0x28fa118c80901a2)) (q (w 0xcfe35b84b1081a 0x32aa16bc2d71a25 0x2672206c1e70d5a 0x126a356c23b05b6) (w 0x1afc06e861100fe 0x29c09c473f8b72 0x4400588dc8e8f 0x1dd616789fe8e9b)))) (q (q (q (w 0x24c23bdc2d50569 0x17d4426477d88ea 0x1e7617482be8f23 0x105620a809f13f1) (w 0x27fa149c2931271 0x17545d747a585a2 0x1ef6023890a8f57 0x6e60e181b90a59)) (q (w 0x18444ff82f309d1 0x1f1635589a48387 0x4b20a3c1471205 0x185c54247c981c6) (w 0x1f8623a88e28fb3 0x1a3c13284110b31 0x16ec37786f10bfe 0xac0fd81b50ade))) (q (q (w 0x30841128719073e 0x1764462853b0cb2 0x13441ec857b1356 0x3ec5b9426589ea) (w 0xc7c32540fb81fa 0xc7e05b83fe81fb 0x2faa1ffc42b14e9 0x2442208c4fd15ea)) (q (w 0xd5c38c456f985a 0x504549468f8e36 0x307410b82f88ddf 0x198c48846f184d2) (w 0x1cc402387e28cc7 0x1d9c04d87f0808f 0x1d6c23a88408e63 0x201e22d845d0826))))) (q (q (q (q (w 0x62c44481b10445 0x18c4493862f123e 0x204604b8c7e8c63 0x244240ac4c10951) (w 0x268c17c45a78b4e 0x2ac1d38a14902f 0x1f2602887c8874f 0x21fa416c237045d)) (q (w 0x6640068c9117da 0x296c18886a7105a 0x28945ee830d0fe6 0x1d241168c90905b) (w 0x20b43e6814b0662 0x8b63d3830d17ba 0x18461289c51921 0x8b65ee830d045a))) (q (q (w 0x2c540d18a6d10fd 0xc3c186822d10ce 0x21fa3e6c1e7045b 0x514114482d8caa) (w 0x151c0e380ce905f 0x17ec1e240cf8392 0x1445a343c58e6e 0x206439187f69073)) (q (w 0x1d72427c8391056 0x243c3c748578136 0xd9441f485b8f52 0x334c3d188771102) (w 0x8241038ad890c3 0x1ef63de87448413 0x1cae39781490e55 0x1cac0a9814b0e9d)))) (q (q (q (w 0x5d40b8866682a7 0x16ac321466782e6 0xc6417d472b8826 0xee424d472f81c6) (w 0x37420a43b981c2 0x2b9c2df814c882b 0x9a41648aa68b7f 0x8744b948638362)) (q (w 0xd361a685ef04d2 0x2442024c0491049 0x10944884867929e 0x9de13b8910884b) (w 0x244213cc2791221 0x168c48845bd8b7a 0x16862d089108b47 0x24422d2c5a51221))) (q (q (w 0x163c28144fd89fa 0x167e2cf89108a07 0x9fa2cdc59b1221 0x163c215427f8b1e) (w 0x108621089108857 0x10a2211c4231221 0x9ec48844298b1e 0x184e309891084f7)) (q (w 0x2442280c58f0a01 0x2a3c488487d945a 0x235e51189109107 0x244246ccae71221) (w 0x163c59948a5914a 0x239e2c78b3c91c7 0x2c72476cb571221 0x2ed448848f78b1e)))))) (q (q (q (q (q (w 0x242e5f089109207 0x2cc2468c8d11221 0x2b1448849158b1e 0x158e2c78562925f) (w 0x3172498cbeb1221 0x163c62f494f8b1e 0x187630e891092e3 0x24424b9ca651221)) (q (w 0x163c651497f95fa 0x269652889109333 0x2442475c8eb1221 0x336c48849c995da) (w 0x121e243891093f3 0x2442337c66f1221 0x2d2c4884a079512 0x136626c89109417))) (q (q (w 0x24421fbc3f71221 0x17444884a0d9992 0x288652c89108ba3 0x2442374c6e91221) (w 0x163c1d445778aee 0x22be2c788ae8753 0x24420a6c14d1221 0x163c4134a239b4e)) (q (w 0x1bae2c786ea904f 0xa023c1c58f0f05 0x29ec48842818b1e 0x138e2c784e2945b) (w 0x2442055c0ab1221 0x11e448846b98d72 0x235646a891088f3 0x2442292c5251221)))) (q (q (q (w 0xe6c4884a339ade 0x21ae43589108737 0x24421f3c58f07cd 0x163c5944a25944a) (w 0x29662c78b4494a3 0x287252dcc2f1221 0x11944884a1d8b1e 0x18a6314891088cb)) (q (w 0x2c5a100c2011221 0x163c5cc4a658b1e 0x111e223891094e7 0x12b2115c22b1221) (w 0x163c58044ad8b1e 0x29ee559891094eb 0xfa541cb071221 0x163c5bd403f8b1e))) (q (q (w 0xa2e2c7828a9513 0x244232dc58f0cb5 0x11fc48846fb8df6 0xe2e1c5891088ff) (w 0x24420fec1fd1221 0x163c1ff4a8d99ba 0x1046208891087ff 0x24421d3c3a71221)) (q (w 0x23bc402458f8b7e 0x23be0b1896e8b7f 0x18a2146c28d106d 0x13fc0f08307141a) (w 0x168a0f0c9dd1452 0x17a6184832f0bd2 0x34420583410519 0x4f4277831f1782))))) (q (q (q (q (w 0x3c44fe8061016a 0xa3600a8c1b18a6 0x14440c3820b0bd5 0x17a418182790b3a) (w 0x12bc4bb81e1044e 0x27f42778a73051a 0x69c00a81991836 0x4f462980f118ae)) (q (w 0x66653c8061016a 0x2eba0f0c67110a1 0x2464341420b8b16 0x8dc286867f03c2) (w 0x29e41a081990466 0x2d409e81411782 0x22ba0ccc31f00c2 0x12d446341e18d6e))) (q (q (w 0x10941e642278d6e 0xc0e1a087a4851b 0x33ea18fcbc51339 0x16da1a0c5d909ea) (w 0x9a427444ef8e0a 0x16761c988da8a23 0x178a2f4c15f1789 0x17ae2d58b731576)) (q (w 0x10a2173c2e71741 0xa6c1754629886e 0x2f6401c85e08537 0x9742d245e1804a) (w 0x22be1e380888f4b 0xbe2463c4fd0819 0x10438e42318462 0x1b9450b85b691b7)))) (q (q (q (w 0xb3431e860f0e0a 0x8ec69545b78592 0x114622888368e0b 0x226e168889b0b95) (w 0x24460a280d51071 0x36aa0c9c1930561 0xe944db424f849e 0xd361a68924874b)) (q (w 0x1e1248ccb230eb9 0x17e44dbc74902a2 0x3ac168815d1502 0x1af24eec1410272) (w 0x24cc09546bd902a 0x120c2fa8882902b 0x1e92485c90b084a 0x10d432147a58b52))) (q (q (w 0xe0428d440f881e 0x1b240c343818742 0x45414b827e8743 0x79c28144358616) (w 0x61c0d38c289267 0x2a3e46e8502942f 0x2b02383c3150e0d 0xb7c45e4a9780c2)) (q (w 0x1cf416788bc953f 0x2a8e33b875d0fd2 0x2a5a04ac0930129 0x140c1f24aa783ce) (w 0x2a442f885f3154e 0x2ace168835c9523 0x2a1a4f0c9e10b71 0x2772499ca131266))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c5e28bc1014e 0x27766338237126e 0x2772509cc3f0622 0x6142b649dd987e) (w 0x11cc36f418589ee 0x1b7e61a8a3c8adb 0x9745238c35100d 0x2f1436f82a309d2)) (q (w 0x29c683855b0d62 0x1b7e5538503187e 0x7ac33d83b71081 0x50450f89d10ce2) (w 0x4f406880f101d6 0x1a242bd8951027e 0x24c36f41eb8a76 0x2a9c61f8d0703d6))) (q (q (w 0x27740d38233046e 0x2a4403089331426 0x4c643884c83d7 0x8cc099852f04b6) (w 0x2a9c0d3850318f6 0x196a099c06103d6 0x18409981a5151e 0x12d44e14133974a)) (q (w 0x196e2fd885e8a5f 0x19ee4878d391249 0x31d236fc09314d1 0x130c278485f8986) (w 0x196e32d88469267 0x1e0a423c0b91511 0x17dc5e249c38172 0x10ae21580aa93a3)))) (q (q (q (w 0x27762e585ab10a5 0x10ae1bb84cb0855 0x22aa1bdc65b06f5 0x196c51548ab8cb6) (w 0x282632d8a089427 0x2362247c65b091d 0x196c0c348d98cb6 0x131e32d84c6830f)) (q (w 0x24c2481c65b1205 0x196c65049318cb6 0xfde32d83f69457 0x2daa511c65b1445) (w 0x196c2924a3d8cb6 0x291e32d8d4e8a4b 0x326a50ac65b1429 0x196c5ec4a878cb6))) (q (q (w 0x40632d81009513 0xf8250cc65b1431 0x196c6c143e18cb6 0x29b632d8a6c951f) (w 0x1aea4dfc65b137d 0x196c10846bb8cb6 0x250e32d89428423 0x163a1d3c65b074d)) (q (w 0x196c208458f8cb6 0x178632d85e08823 0xe824fbc65b13ed 0x196c50b43a18cb6) (w 0x1dee04d877a8cb7 0x285e2a884f30b45 0x10b40418ab70839 0x9c1c18a4313c2))))) (q (q (q (q (w 0xc2a20ec49d0c22 0x10b6188835513b6 0x26724edc93f1529 0x2a344a94a91855a) (w 0x203e2fd880e954f 0xe2a55bc3191565 0x203c409438b884a 0x204e27e8b74901f)) (q (w 0x28342bc889d030d 0x15e627e88c703ce 0x1b1244ec24b0465 0x2dbc51e48c789fa) (w 0xd843ed812a941b 0x23623edc6890c6a 0x240c60d8373084e 0x13f42fd85f9068e))) (q (q (w 0x3202481c5f50ade 0x13f42c2817b002a 0xf8c43385fb0b0b 0x17d42fc84fd1206) (w 0x17e436788d890cf 0x2a62367c5f51206 0x13f43678377072e 0x17ec49749039206)) (q (w 0x240c2ab85f506ee 0x170a2abc6cf10ce 0x4a22a1c17d0a86 0x2272367c04d01c2) (w 0xcb4292419b8336 0x9521d0c6c90742 0x24da364ca4b040e 0x111c03b8bc5046e)))) (q (q (q (w 0x335c07786eb0006 0x1b240be817b0676 0xe41a182150622 0x17ec2fa81670906) (w 0x2b6448d8a4a8677 0x8540b385fb0676 0x61a0b3c03906ee 0x54c4ff433b85c2)) (q (w 0xb940df81c500da 0x111c4768187058e 0x40c084832d0662 0x3ac66988eb0622) (w 0x40e06b880480db 0xb0c1af82b914a9 0x18ac163867f057a 0x10411b81290d0e))) (q (q (w 0x6940f388dd045e 0x71629a83088213 0xae620f84390951 0x2d415ec055027d) (w 0x30f45ee818686ef 0x184a21cc1e70b82 0x9c46445358792 0x19f447d82b71112)) (q (w 0x184e40786350cda 0xdf41c986a91a0d 0x7ec11d85ba8d0f 0x1bde0a786f68d93) (w 0x1adc49f88b910a1 0x17542ab88a50a62 0x15bc23681a9084a 0x2c4c1cc846f114a)))))) (q (q (q (q (q (w 0x21fc55b88048bab 0x11b2433c8810fe2 0x2c4c1cc83470b3e 0xd0c47089fe913b) (w 0x2a443f583449193 0x23e4028822302e2 0x203c2ec89270a76 0x203c02785fe91d7)) (q (w 0xbc41848804809f 0x2f4c0278225039a 0x19c412e807d050e 0x21fc47082b50562) (w 0x21743dd87f1041e 0x249c2ad891f104a 0x13e46483110bb2 0x17409e81611099))) (q (q (w 0x238415a80930992 0x8542ad891f041e 0xb409449038fe2 0x1e8c68a8d1d044a) (w 0xa1c5e98bdb1206 0x185c0f782b500fa 0x2324338891f124e 0x83c2ad85d90b72)) (q (w 0x1fc43dd885d042a 0x7be40788e110fe 0x1fc447d859d1a0d 0x181a2cec5b90c2e) (w 0xad41588d15050e 0x8ec2ce821b0096 0x19c448f823913de 0x1eec42e855b1192)))) (q (q (q (w 0x7bc470887f0fe2 0x86c30941ef901e 0xd0c24e853b133a 0xe742e443438146) (w 0x532299c5330a36 0x168a0a6c58f0b7a 0xd822c7c25d0b52 0xedc1fd806900d6)) (q (w 0x14ec34485d90d3a 0x9c66240698d6e 0x290463b84990936 0x203c209847308e2) (w 0x35dc3db406b8d6e 0x24b22cec17102ee 0x203c55745bd8d6e 0x441cc856e8c27))) (q (q (w 0x52427549038baa 0x13ae41287a30ece 0xe840688149024d 0x14b42758ba51a8a) (w 0x51c0a187450f02 0x1d9c35c87f10732 0x24b435b88250f46 0x2bc05a8011080a)) (q (w 0xe6441f80930016 0x1bb42ee41438d6e 0x21fc29585d9147e 0x17d424188e11102) (w 0xedc1a384f3109a 0x240c43b86b9107e 0x11b42058b1308de 0x51e35b83990286))))) (q (q (q (q (w 0x21fc3b382d51171 0x11bc3f88483090a 0x14b4298884d0d6e 0x51c4128953001a) (w 0x1ae41cc81431626 0xcc40f28a588287 0x1adc2df89fe828f 0xd740d88b7c868f)) (q (w 0x1adc3448619123a 0x13ae37285368743 0x11722eec0970f45 0x1ae635b8299055e) (w 0x249c4d78d2d0e31 0x1b9635b880f0bb2 0x1dd22bdc6b70af5 0x13d443b47758d6e))) (q (q (w 0x24be2fa8880925b 0x262251ec6b70a19 0x6443bd49898d6e 0x20ec33d4a3f8d6e) (w 0x1adc286867f100a 0x2acc44688fa8a1b 0x1784039467b8d6e 0x14aa039c3e100ea)) (q (w 0x11bc35440758d6e 0x88e35b822287c3 0x87a110c6b70441 0x1adc112421f8d6e) (w 0xd8635b8360844b 0xd6a1afc6b706bd 0x1adc093435b8d6e 0x4ae35b812a824f)))) (q (q (q (w 0x4b2094c6b70251 0x1adc159412d8d6e 0xad635b82b48567 0xac21aec6b706b9) (w 0x1adc15b42b18d6e 0x127635b849c856f 0x269a26dc6b709b5 0x1adc522452b901e)) (q (w 0x139635b84e48bc3 0x13b2274c6b709d1 0x1adc29d44ed8d6e 0x156e35b855a8a77) (w 0x17622dcc6b70b71 0x203c30245d98d6e 0x640780008c0b 0x1832305c80f0c15))) (q (q (w 0x203c349460d901e 0x1a5640786948d27 0x17fa1b7c80f06dd 0x203c30145ff901e) (w 0x184635b86108c07 0x2632446c6b71549 0x203c25c498d8d6e 0x1c9e35b87268973)) (q (w 0x2f424d3c80f17ad 0x1adc5d34a458d6e 0x260635b898094ab 0x6320edc80f03b5) (w 0x203c384418d901e 0xa6635b82988e13 0x33a2321c6b70c85 0x203c3794a598d6e))))))) (q (q (q (q (q (q (w 0x1adc4078cc68de7 0x192e35b864a954b 0x1a9a337c6b70cdd 0x203c68e46a78d6e) (w 0x2ade4078d14955f 0x34324d1c80f1345 0x1adc37a4abb901e 0x2b064078d168deb)) (q (w 0x3a238cc6b70e31 0x203c39440e9901e 0x2b164078d408e53 0x392390c6b70e41) (w 0x1adc1d440e5901e 0x22e635b88b88753 0xb4a341c6b70d05 0x203c1a242d38d6e))) (q (q (w 0x267635b899c868b 0x273a495c80f1255 0x203c50749cf8d6e 0x203c03c4a0f8d6e) (w 0x1adc05e40798d6e 0x21c635b8870817b 0x290a05fc6b7017d 0x1adc1b24a438d6e)) (q (w 0x134635b84d086cb 0x14a086c6b70219 0x1adc0b74053901e 0x27ae35b89ea82df) (w 0x29aa569c6b715a5 0x1adc4ff4a6b8d6e 0x224635b889093ff 0x2a8256cc6b71631)))) (q (q (q (w 0x1adc2294aa18d6e 0x1ab635b86ac88a7 0x44635b880f0221 0x1cea573c80f1699) (w 0x1adc264473b8d6e 0x2bb635b8b2c8993 0xb5a4cfc6b7133d 0x1adc0b642d7901e)) (q (w 0x203c35b85ae82db 0x80e35b82028b5f 0xaa257ec80f1719 0x1adc1d642a98d6e) (w 0x1cfe35b873e875b 0x1f22427c6b7109d 0x1adc34747c98d6e 0x203c35b82648d1f))) (q (q (w 0x20e635b883884cb 0x70a40bc80f102d 0x1adc56141c38d6e 0x1cae35b872a9587) (w 0x18c220ac6b70829 0x1adc18f46318d6e 0x226e35b889a863f 0x3f2559c6b71565)) (q (w 0x203c2f540fd8d6e 0x278635b89e08bd7 0xb9a288c6b70a21 0x1adc36542e78d6e) (w 0xd0635b83408d97 0x24da4d7c6b7135d 0x1adc0c949378d6e 0x244635b89108327))))) (q (q (q (q (w 0x103a40ac6b71029 0x1adc3bd440f8d6e 0x203c35b841c8ef7 0x203e35b8a90883b) (w 0x1b3a3edc6b70fb5 0x1adc14746cf8d6e 0x42635b8108851f 0x23aa433c6b710cd)) (q (w 0x1adc02748eb8d6e 0x7be35b81ee809f 0x83c29d866d0569 0x289235bc7f1174a) (w 0x974274406d80da 0x12a44fb897e9523 0x2c1e212884d1603 0x51458380d10c21))) (q (q (w 0x1094426885f0f02 0x2d43d14b078126 0x288c27f4b07960e 0x11b44858399161f) (w 0x10944268b0709b2 0xacc0cc85dc9217 0x168c3f8825d1302 0x1d448f85a9134a)) (q (w 0xb7c23784ff0ab6 0x24843c045dd90de 0x5240a786d50f46 0xc9c38449218ece) (w 0x1d44ff85b50b66 0x21bc2fa88811172 0xf4c23787bb0baa 0x120c43f82df1412)))) (q (q (q (w 0xf4e24289210ece 0x242c0a185dd10fd 0xf4c24287670906 0x2e9411b823287a7) (w 0x17e443f804f0ce2 0x8ac1ca80150fe2 0x11ac485814308c6 0xe5405545b387a6)) (q (w 0xf4c23585b31406 0x26145d243d39216 0xf4e1e9884c8b67 0x1e9427445d5877e) (w 0x11bc23085dd80ea 0x13c442644618126 0x242c2ea80ab0282 0x49c44c89fe8157))) (q (q (w 0x185c055c25d0156 0x238423085b909d2 0x1fc41e9809310fe 0x13a2230c1990f46) (w 0x1e8c1e980930156 0x2ae2dc86170332 0x1d9a3d2c0af07a5 0x2ac3d28899859e)) (q (w 0x120c42640ab8fe2 0x1ada055c4610156 0xf4c049890b0286 0x2ae27380ab11c2) (w 0x1e8c4c381490939 0x2c405b8ba50ece 0x24c2ea80ab01ae 0x60410440ab87a6)))))) (q (q (q (q (q (w 0x2de0c081468163 0x8820a1c19903d5 0x4a40a3c35f05ea 0x14ec30b86890cb2) (w 0x102c4f041eb950a 0x28c47e867c8413 0x200c47a887885eb 0x16e21e9c87b0fde)) (q (w 0x9ac15b44618d66 0x175621284a88907 0x13c23d2c01915ed 0x7dc0ed48039512) (w 0x7de1db8c930a9e 0x17622a7c9b51749 0x14ea47ecc21118a 0xc444ff490b868a))) (q (q (w 0x214c2fd88809243 0x17342c882b29303 0xedc415459185a2 0x1e8c3de883e930b) (w 0x2d543dec881100a 0xc9c16e86069407 0x19fc52286a7133a 0x15c3b04af7947a)) (q (w 0x151c1b883ca8ec3 0x22fc21d85f91a3e 0x8bc280852d0bf6 0x68c5fe81e7088e) (w 0xdc6032800b001e 0x20921e5ca030b01 0x17d416383cb0f7a 0x15c1b885fb0a82)))) (q (q (q (w 0x40a1b8c06500c2 0xbb461981cd02fe 0x8bc11b899c8207 0x297c08142ed83c6) (w 0xb1c0d182ed030e 0x123c278410384ba 0x8bc68f83c705db 0x297c261818703c6)) (q (w 0x40c0a081530192 0x150416285f504ee 0x2c0d185f90bf6 0x40e1b8806100ae) (w 0x26a20f1c5ed0e95 0xf2e1ae82fb058e 0x2c0d189150205 0x29b40e281868207))) (q (q (w 0x7160d1820519ce 0x140406881090f45 0x81c064840d061a 0x30cc0c381010bea) (w 0x71414a844700c2 0x8bc02b800b06e2 0x15040d1810303ce 0xb0c0df81868207)) (q (w 0x30e462481098466 0x40c46e82c30346 0xb6c16b41c58346 0x1dac43487c1024e) (w 0x1b7435283150f52 0x19fc31a86a7133a 0x221a102ca3d0a76 0x81216bc76b05be))))) (q (q (q (q (w 0x2cc0498233046e 0x40c46e81c5015a 0x2ea430f42058346 0x5243aa876b121e) (w 0x216a16dca3d0cfe 0x28f433f82db155a 0x8d40e682050bf2 0x2b40598233046e)) (q (w 0x68c08188dd038a 0x5a410841038bea 0xbe401682fa838b 0x194c1558610840b) (w 0x9a449a84908557 0x181a16dc83b100a 0x13f424343718bfe 0x160612e86e8890f))) (q (q (w 0x262236ec66d0a75 0x9941a046e9895e 0xdbc350840884cb 0xe0c59585b886df) (w 0x1d9c51d877c8d43 0xf3e1e787f08f7b 0x14a149c29312d5 0x245c559485b8052)) (q (w 0x33ac5d248bf8db6 0x29630180a4922f 0xa7249ac6cf1126 0xdea4d4c0af0032) (w 0x16ac4484a03811a 0xcce1998ba49123 0x16542ff850b0c0d 0x5cc13481cf03aa)))) (q (q (q (w 0x2024448880a960f 0x73c0ea89a29123 0x14ec30c82fb0e36 0x1a5e30186969627) (w 0x119a530c0af14c1 0xac2048c0910582 0x30da160c25d0dba 0xdea58ac489015e)) (q (w 0x36a429d4b17871a 0x136258cc84b0ff6 0x2d3c4554b1d9156 0x118a591c4d9084a) (w 0x81c2c64b298916 0x15f423e811b1846 0x61c2cf80c10076 0x297c0ff82c50586))) (q (q (w 0x284c00680030282 0x17f43758adb1502 0xee0078bbf1652 0x8ec1ab8b130e65) (w 0x243c40040c1847a 0x14c429680c10e3a 0x1c2c6ad82d11172 0xec5e08a3d0cfe)) (q (w 0x1f4c21f83f910a6 0x2a04428846f0856 0x2efc5978a1315b6 0x2e9405a813901a2) (w 0x1540208141144e 0x2ca4031800f001a 0xee05a8141027a 0x1bbc33b85fb0da9)))))))) (q (q (q (q (q (q (q (w 0x59c2a7403b8076 0x12145048a2302a6 0x17544fe8a8d12fe 0x109401d83c518ea) (w 0x1e2c3d288aa80ab 0x50446a805514de 0x156546897f0076 0x2a1c263848914dd)) (q (w 0xec1e2897f00aa 0x1cdc1ba84c680ab 0x2efa05ac03b14de 0x2854218838f015e) (w 0x2d601d80b50986 0x2e94047816712dd 0x1bc03b80571236 0x282401c847b0bf6))) (q (q (w 0x13c4242843102a6 0x30601d8141016a 0x4e601c82a10225 0x24545e085ef1121) (w 0x4e406880ef000a 0x9540c38235039a 0x1c0018a4b0162 0x54c01c80c10036)) (q (w 0x31fc23d8a090862 0x17e4278846f090a 0xec0a085f50bf6 0x2ce2002c0b500aa) (w 0x14b425289a10a02 0x340208adb122a 0x19640578ba5001e 0x15c07780550a76)))) (q (q (q (w 0xe403b806f046e 0x640a087371156 0xec002878b14de 0x1542c48bae80ab) (w 0x2d456d84a507da 0xe403780770916 0x640a087371156 0xec002878b14de)) (q (w 0x81c1b3818680ab 0x15447781170116 0x504455803900ee 0x1e2c00c8737016a) (w 0x15601d800514de 0x45c0df8207030d 0xe3c4ca40b580ee 0xe401b837b030e))) (q (q (w 0x306231806e806f 0x31c066808d006e 0x2bc00c80551352 0x1453787370f16) (w 0x302002c03b0282 0x2a2202ac1410032 0x1543c584f106ea 0x30202ac03b0282)) (q (w 0x54c2788a89003a 0xec0a0805514de 0x227c1ff83a680ab 0x2a241c7801d075e) (w 0x29bc0a984f1099e 0x76002803b0282 0x13c4544810f1629 0x31c04680368183))))) (q (q (q (q (w 0x1e2c00c89a9019a 0x15400e80af0182 0x24200ec03b0282 0x10c406480af0032) (w 0x7601d8141003a 0x8dc020871d1091 0xec3c58057174a 0x298414d811a806f)) (q (w 0x9440c3808b03fe 0x1dc24580af049e 0x22ac01c81410032 0x74242878b0e6e) (w 0x3dc05a40558076 0xdc5e084470586 0x122c057820b0a5a 0x14375800f001a))) (q (q (w 0x2b6c21580551236 0x1bc02b807700b2 0x22ac01c81410032 0x74242878b0e6e) (w 0x23c08940378076 0x15c5d2891b02ce 0x2a1c23d806f00ee 0x28242fd81530072)) (q (w 0x10c40a08a6f003a 0x15fa02ac03b006e 0x4e407b88dd07a2 0x292c0588255030e) (w 0x15400d80070006 0x2a1c01c85fb1736 0x54c2fa847b1412 0x7401b8a6f0862)))) (q (q (q (w 0x1601d8141000a 0x8cc11a81bf151d 0x763b987248037 0xde39283550a21) (w 0xe627884811511 0x1a5201dc5ab163d 0x9345d240558c1e 0x1be2b38a9880b3)) (q (w 0x1de6a8814b11bd 0x11b2045c1591525 0x26f2046c46b08be 0xd4213408f807a) (w 0x2b3a058c0050282 0x1a641e040b580ce 0x37430840c18c0a 0xb401784d0818f))) (q (q (w 0x43e4d38bda81ef 0x2e92089c2471749 0x17045d24117987a 0x4e65d088408237) (w 0x2e920b3c31914a9 0x13343bc41bf87ca 0x82e21c8ba483ff 0x1e9c44383651051)) (q (w 0x1162123c84110f2 0x1c3448f86b10b22 0x9462bc8ba4849f 0xad2086c10d1749) (w 0x182c32442558312 0xa8645188368537 0x4e21b3c35310c5 0x368209cc6b1049e)))))) (q (q (q (q (q (w 0x1c1c1af438f89c6 0x173c4608c1c86bf 0xf3c53a43a78a62 0x17b21d7c57b1356) (w 0x28f433f86a506ce 0x13c21e7c57b1246 0x2784237811f0dd2 0x16e4359814109be)) (q (w 0x5c411243d18826 0x3ec29743ed82e6 0x1fa4150867c81f7 0xffe68385b90c2e) (w 0x25aa213c67d143d 0x91445a442b8036 0x212456a881a848b 0x267422a87ee8873))) (q (q (w 0x28c308443f89a2 0x118e0518bc088bf 0xe820c9cd0f0325 0x1834369446d8472) (w 0x29145e9447b89f6 0x12266c482248903 0x2222267c31915ad 0x356c43244df86b2)) (q (w 0x694149842a89c7 0x10ae16f86f68527 0xa4a297c77313fd 0x184409480930082) (w 0xa842bcc5b90c2e 0x15fe47a88528afb 0x17cc3fd88510fd2 0x15f42c4c53b0d12)))) (q (q (q (w 0x1cac4cb81848afb 0xecc2f988530076 0x104c07188a90936 0x341c41b87fb10a2) (w 0x248c28a857d000a 0x4740d9893d12a2 0x2e941508838830b 0x2eaa2c8c1850767)) (q (w 0x183436984f70e56 0x104c20a88a90772 0x1468387fb10a2 0x6cc4a885150b22) (w 0x16e43598617023a 0x6145d2805107da 0x61641b853b0cb2 0xeca2c8c4fd06f1))) (q (q (w 0x2d0c15a43b38afa 0x24fc3018319126e 0x28c492804d0f6a 0x14ec33680e31782) (w 0x185c0d98951082a 0x341c08e85b90d66 0x73438d457d800a 0x15f40d2822f0632)) (q (w 0x2c8428a8215049a 0x28822e0c11d01c6 0x13f439785cf84ba 0x17045d289611096) (w 0x6cc49185f310a6 0x1468387fb01c6 0x20dc0c2811d0766 0x221c18c86da830b))))) (q (q (q (q (w 0x1fac0ee43b38fe6 0xfa604983e883bb 0x1cba0c2c5fb0309 0x18b4491807119fe) (w 0xc6445f45c19126 0x33ac32b833a8c07 0x170232bc24d0396 0xfa6071831907d2)) (q (w 0x254c6838aab131d 0x6cc55089510082 0x2e922e0c0e3023a 0x4744538579109e) (w 0x17043fd4695830a 0x17062fd85f30d2a 0x20a43f188f51055 0x139440546958fee))) (q (q (w 0x2a8234cc8090c46 0x11bc34c86db8ffe 0x17ec1ff46e9913e 0x14ec34486950dd2) (w 0xffe0c285f30b82 0x2fc438831513c9 0x2e9205fc5ff0c16 0x21ec1f4c72307d2)) (q (w 0x9c455786608b83 0xfa441546e9850e 0x1bac6bc89fe8dd7 0x6143fb882b0632) (w 0x13f45cb46eb8be6 0xbfe17f834a8ddf 0x250439f86e915ad 0xec41f480e30f82)))) (q (q (q (w 0xa9c17f80410806 0x26f45d285c10a2a 0x17cc37586ef09ae 0x28c03842ff87fe) (w 0x214c42887e905a2 0x1b6c26b40718bf6 0x1c426b434b8dd6 0xbfc2f9834b1a0e)) (q (w 0xbfe55d8bd280e3 0xe9a038c07111a5 0x279c5af846f0312 0xc644ff434b913e) (w 0xffe4be8b20874f 0x1c40c28711023a 0x214c267884a80e3 0x2762267cba5030b))) (q (q (w 0x38c2bc424d849a 0x135c41c8ba489af 0x15e45d244d781c6 0x2adc30345c19072) (w 0x1ba6038884c8db7 0x20aa375c0711009 0x1bac26b83e90bea 0x180c49744d78dd2)) (q (w 0x135c40280e30fe2 0x1c443f80710dd2 0x255a26bc071107e 0xfa449746ef8ab2) (w 0x20fc03886eb0dd2 0x10455043e980e2 0x1fc440288e105b6 0x20fc1f484d700e2))))))) (q (q (q (q (q (q (w 0xf8c03742db80e2 0x1c5c27981cd0bc6 0x1be51e872b0e36 0x22044cc88610632) (w 0x20ec41f887f0bea 0x4744268825100a 0xb6c0028d0700e2 0x88c0498d2687c7)) (q (w 0x259c5d2897b0d96 0xd541ac865304ba 0x18d432c811d058e 0xb4428844d78a76) (w 0x2d5461587668def 0x1ccc61587548e0f 0xec446783d08e47 0x104c2dc86bf0936))) (q (q (w 0x1c8c07180051a0e 0x52c0a483e30dd2 0x8443aa47a585b6 0x264c0b547d38e66) (w 0x341c03b85f516ee 0x5ae5e08269000a 0x101423783891005 0x2e940b5805f0d5e)) (q (w 0x8343e980e3069a 0x104c3d28bc10146 0x52c6838141023a 0xb6c0028149028a) (w 0x5ae37483e307de 0x5ac13a82110eb5 0x5040a483e30dd2 0x12420b5c11d05b6)))) (q (q (q (w 0x2a8431380410146 0xb6e2fa8866841b 0x1ba42e0853b0d12 0xd3603888251076) (w 0x2ef2149c2931749 0xd3437586e9041a 0x836038883f07d2 0x1c6a1a6c5571099)) (q (w 0x114c18c80411a46 0x25844548881174a 0x213443b85f5076e 0x14683811d104a) (w 0xf8e2dc86bf01c6 0xfa602b81a51369 0x1c4375834d07c5 0x1c441f820d02d6))) (q (q (w 0x24fc2e784e887c7 0x28c0b5855709fa 0x8340028d071782 0x12ec27c8afa88a7) (w 0x183421786d10d8e 0x22a42be804d0c16 0x1cec20a87c9124a 0x1fec15087b51096)) (q (w 0x28c1e280f91036 0x14ec31a8d071782 0x278c2dc86bf0d66 0x15f6002811d0366) (w 0x2202313c4f31441 0x23842fa88890a1a 0x19b46838bc10146 0x15f4286c0050a76))))) (q (q (q (q (w 0xf8c229816b0a2a 0x1c441f8071041a 0x2c0c50180ce87c7 0x33e49884fd14b6) (w 0x5ae0b580710699 0x2e9412e83bf1271 0x1d2c18c8ad70ca6 0x9d43a185f501c6)) (q (w 0x1c8c4be814b023a 0x5240a5816b0dd2 0x21320b5c3e3041a 0x1c4106816b0a1a) (w 0x5ae0d2891480e3 0x8cc2c587591209 0x12743ed8041058e 0x14ec0d2816b0126))) (q (q (w 0x1c0445b81ea82d7 0x4743fd816b174a 0x8360d2876082d7 0x1a92119c2190e35) (w 0x1ec44158abb0902 0x192a13ac051103a 0xc642d58a4512c6 0x51c11d823910a6)) (q (w 0x1964344827507da 0x9d651e87170a76 0x20ac18c82330d49 0x17cc13a85c10252) (w 0x1fec428820d174a 0x15240b5853b0c6a 0x1a9433887f482d7 0x8ce305864e841b)))) (q (q (q (w 0x10cc1d1893d0bd5 0x9d441c434d8d02 0x2634069834c84eb 0x180c47a8a551136) (w 0x1fa449f83190b56 0x17cc422885110a6 0x1c424a816b0ff6 0x2e94377838e82d7)) (q (w 0x21321a6c04100a2 0xb4112416b82d6 0x3442e043e3832a 0x2aec16c8bd288a7) (w 0x14441c81eb13fe 0x143649f89fe8903 0x12042bec5911749 0x5ac2f988530632))) (q (q (w 0x214442287b50ff6 0x1c20b5c81b109a 0x93a0b5c16b153a 0x11dc0b5424f8146) (w 0x1dcc325880a8b23 0x180e25784c30982 0x1fdc30184530955 0x24c16f828e88a7)) (q (w 0x2bac23580d318fe 0x27dc1c682290ee6 0x1c450a84c30982 0x59c2e0882a851f) (w 0x17d42428c7f05be 0x12ac0688b3b08de 0x5ac2c88453051e 0x282459d416780e2)))))) (q (q (q (q (q (w 0x1c40b58167078e 0xa3e2fd816a82cf 0x209411480d30b81 0x20921c6c0710986) (w 0x3440818ba51072 0x21fc229838d0956 0xe36038816b051e 0x2672229c28f1009)) (q (w 0x58c1454591858e 0x2644f887810ece 0x23e40f580d101a6 0xd340818ba51072) (w 0xa3c0b38d0702d6 0x20942298071071a 0xe645df4167851e 0xb4428880931022))) (q (q (w 0x21fc229816b177a 0x2b12145c167051e 0x127427480f904d6 0x28c2fa852f0c22) (w 0x1ebc3fb87df0c46 0x28c37b434d892a 0xa2c683834d177a 0x1c40b3828f10fe)) (q (w 0x5ec0f4416782d6 0x6a42b78c810b0a 0x231c27e89b3078e 0x5ac14785f50517) (w 0x121a147c16700e2 0xb440e1434d8846 0x201443f8bbd071b 0x234468384630bf6)))) (q (q (q (w 0x1c40b3828f09fa 0x59e0388a9d02d6 0x12bc2f98be710a5 0x1164238861282d7) (w 0x36c254840b13c2 0x185c36580d101be 0x15b2147c5b90d66 0x13941ad85cb04c6)) (q (w 0x47c26b82fb132e 0x192c2f183df051e 0x17cc42983190b56 0x1c2c38b861902d6) (w 0x2e9430d853b0cfe 0x341c03885150cae 0x1e2c42887fb14de 0x206c42287b5000a))) (q (q (w 0x5ae4268167023a 0x2f0449f80a30a21 0x1fec683816b08a7 0xd20b5c167000a) (w 0x239c231c3bf0032 0xf245b784c7119a 0x140a0807102d6 0x59c3c5873714de)) (q (w 0x291c5a9416b823a 0x640e58d2f0fca 0x25e2243c4fd08fa 0x121c1a6837b0722) (w 0x6427e841115ea 0x6a452780ce8723 0x35fa145c4fd0516 0x1f5c00881a11392))))) (q (w 0x13f45278931019e 0x641c885fd0516 0x1cdc537814100e2 0x5ac0b3811d0f16) (w 0x19f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217930),(2,1761313),(13,833264898855452814),(14,76169189527141825707958298),(15,123159195344929),(16,1044953874698936473),(25,16711803063),(26,7859263322892843270280),(27,4243016879569996300310),(28,8302007728900203085981),(29,14020088512500852424763),(30,117661637238967),(31,1666451723256750181),(35,7600878292668978028559),(36,1080977169930641423),(39,74962256289203565623631904),(41,23575750736072334194630666),(42,247613398103517349159771635746),(44,132503030603822),(52,3948013102775342137361),(53,470970902724739800220033610110804680785938),(54,842273747042017394),(55,2620634321281459769749179744761751311187664922),(56,1117019715812147231),(57,68009715026031669142495374),(58,66528238829624),(59,9150404802563201769505),(60,3568508561317665567574710873074544053856681994),(67,10551893420373096783894),(68,990912328102273181),(69,118208171581585),(70,968387732626915470),(71,1053959974441902255),(72,65289927079803383096459400),(74,130872971697813208642543630),(82,25993897523210070901538826),(85,131955825270898),(88,8043730759781446647841),(90,113811198836895),(91,8670811987840976789619),(94,563016481593196636),(95,6490670684883363956996053819072522),(96,32039854976035746497052682),(99,409845160357314579),(100,86871888756769),(103,9150643533480996585503),(107,131953946189999),(114,1824007880823816219),(115,127008761233577),(116,27202970916779489044348938),(123,58830448975883),(125,7708172341678216737237175869120541),(126,4612231017210392829981),(127,1085463728873414798),(128,8080516178031825715357),(129,129207717257391),(130,16980066362),(132,55314997863460324112515214),(133,195611453197918226425913270294),(134,11806974655894640771104),(135,247615512838154373681889140763),(136,3689560502618242146321),(137,132503030833198),(139,842268248410013742),(140,1040418382992457758),(141,1058448728111824942),(147,1288047087694594070),(148,1288047087694594062),(149,1288047087694561294),(150,1288046537603203086),(151,15101280346),(152,85772108693537),(153,69823362131476081516896302),(154,11585118260682304167978),(156,1042420474522404676952757035030),(161,614088081851533396102297313326),(163,792372901218956279758641651726),(166,9150643533480057020530),(169,86871620321313),(174,10671562897),(179,9150643533478445187103),(182,96722773211589328304013344),(183,55617339480852335115362330),(188,14905419600110310195234),(191,1135039051452530730),(193,123155973873680),(194,9298212978611680829466),(195,12081004712),(198,255045873156951779398740230154),(201,421967084667289578646179748031015021772834),(202,1324114369164148775),(204,118210050777247),(205,1085494515534733454),(206,118211594543287),(215,86447051521488350528864343),(217,3408030),(220,127006882013353),(223,1117024664487215150),(225,2176968032515577339926),(226,123708950913169),(228,136355549880457),(229,8892371075658583056529),(237,2140029502325308669962),(238,3691661007475349764659511394893834),(239,10994736881380184383498),(240,76171477229708371712434236),(241,96723363376734269283237904),(244,8707921672960638042284),(245,2176931999320511864846),(246,12618523262569463603279),(247,74962256185607570994757663),(251,7342497225312352008643822783447050),(254,8338910223695779127410),(255,1139533865859899420),(256,842273745968218226),(257,554661820739554943553971159065),(258,1414163272303001611),(260,116004315774998),(261,1058448727105191982),(262,9297978734806208741408),(263,1080990366620311591),(264,1013423726350508177),(265,8892389092256384262289),(271,1360113478899417126),(272,1360113478899417102),(273,1360113478899384334),(274,1360112928808026126),(275,4612167953620597448730),(276,1277980),(277,109413957820530),(278,9150427329908933083256),(280,52177229451551811489398441050619756571),(281,164379270201354),(288,450647957179610338971116322833),(289,247603725700719154157431570448),(290,129204361732241),(291,5111781309109910651151394085429335),(294,132505044115601),(295,127243907144467899847467039),(296,8855495628299160141870),(297,7505070978810781734718419558088734),(298,1396207697464320022),(299,76170997447705630625464474),(300,16913473660),(306,20605366676720917908702815054700265506),(311,11289668611578937106450),(312,11289920813158069854226),(313,11289920815357093109778),(314,343041848418663943417802459729594067189791),(315,100617462112370),(316,102816485367922),(317,102816619585650),(319,100067639189619),(320,5030631863352923613366808732680307),(326,8634062633025789968498),(327,2453380079298393180295586595624300687799869462),(328,68722698215453),(329,1040432129304018990),(330,131953543487632),(332,517972787932479526),(333,162180246945802),(334,7969808679346279465096),(335,127558852731046),(336,1008926175780921371),(337,9150548930945954291766),(340,4612167936026800947247),(341,18136064266755552825303066),(344,1396146674501828646),(345,1396146674501828630),(346,1396146674501730326),(347,1396146124410372118),(348,120410953392282),(350,87421510402193),(352,98410049232934),(361,11437526317883373985814),(363,1135043455740772409),(365,96723216235218512024879136),(369,1135000575055970365),(371,517963990832963606),(374,1013430876128936089),(378,26297162157928485549760538),(380,1414163272303001642),(381,1414163272303001626),(382,1414163272302936090),(383,247605841431597456648491491355),(385,66524480462880),(398,14020088509751536082989),(399,1116992773346951200),(405,2515266397298923014271456770277404),(407,1139535512979595432),(409,15503843374),(411,76472675473257231524511897),(412,76472675437228434505547921),(413,833266547921584281),(415,4612167953621134778447),(416,517973337956999210),(417,282276625233717865230715060255),(418,1072086298937728802744458010638),(419,1080966175619743776),(420,9150666051479267631254),(421,4685796232328693161147684136353847),(422,71032915284526946693070962),(423,247616118444883924500303011850),(424,14206428078128464511811598),(429,175925887434800),(430,175925887434784),(431,2268332864237751696078384669001728166583506698423408803872),(432,175925618933792),(433,1085494518957351078),(434,37783175096029308653264927),(435,6368961373795883984928796530057262),(436,284756435391235138336973930506),(437,1080950781651574799),(439,450406147326279696),(440,30225064149929771279728650),(442,14430052505),(443,118208171557009),(444,132506655146159),(445,14228750536),(448,1612345298024849481),(450,1468220762757857351),(453,9298276030116714438770),(454,4464377808454443851798),(455,614090803558139171936910303347),(461,127243907139973097386860582),(464,8782565638935489725668479102959648),(466,127008157278374),(467,68723436617760),(468,9298239943588354654264),(469,1040450824827379878),(470,15975272211790069760031),(471,594281949503914164043688362099),(473,777502516148259315945191202842),(476,12765556771658379026443),(478,12765628834200420605963),(479,1695895),(480,12175328519691929477130),(482,10604478497),(485,6491148554827686996450446789574682),(486,1053962723422486682),(487,309519770349819125342000234528),(488,68006320514335243818508319),(489,792357796619918102712984354848),(494,199018786078797),(496,977328952593276959),(497,6126015639875505131857889691025419),(498,1117024664487215279),(499,9298276019114752237646),(500,8634116660276856479889),(501,963870386419859479),(502,166029410197518),(505,1139531115805270173),(507,986406526230118514),(508,2072800),(509,1504245711217672206),(511,1085494517682126881),(512,113812741644303),(518,9298240006267967332527),(519,517967839459205205),(522,856757880895007686586643243027),(524,12470404365078758055954),(525,12470512451469814947858),(526,2312449737668424247267662166745110),(528,118211795902578),(529,120410819158130),(530,120410953375858),(531,470998320466051795553780915749505871372314),(532,117661972979827),(533,1441218405171699737),(534,767579347320991775760293568543),(536,86871888822305),(538,544750443698991235197847158899),(540,108207347366702790738722903),(541,8597025012095827361942),(543,614088988361052308435596820512),(544,1135043461982658740),(545,102816619552927),(546,846820507706706249576388157522),(547,102816619290738),(551,9150404802557564420126),(552,1008926173767884827),(553,74961665777170390649888799),(554,1117021357562339383),(555,1558296054712582170),(556,1540279456911474710),(557,1540279456911376406),(558,1540278906820018198),(559,391843406298734618),(560,343),(561,7859263348731836309649),(562,102816619053134),(564,127558852731055),(566,71946777714159531832676183560560132128),(571,16644841592),(572,8634067138824910782578),(573,4206335084794386464778),(574,15503999119),(575,968391028141899890),(576,2454419173928208009768587397169183),(577,11437499269896189689875),(580,91282754872004453815599118),(583,123709622419609),(584,127007485706326),(585,9150670547381374222488),(588,1558296054712647754),(589,1558295504352788506),(590,17594266599438),(591,14508844000472858901004302),(592,120407261962397),(598,986405979695562867),(604,30226576990133590396829724),(607,7600743172038122463310),(610,1040455771086053551),(611,121510733349021),(612,1080959577744670752),(615,9298212978619398447130),(616,58830449360938),(617,981863889644036125),(618,2066251526631850164238),(620,986407080079573106),(621,68722698223645),(623,93694961001327506592374815),(624,930978063257944152151251673116),(625,206724829847640),(626,563016481593032760),(627,2040048),(628,30790016974870),(629,1837526379173314600),(630,544983387359035417),(631,990463861641951598581708652594),(635,194620672491619),(636,194621209362531),(637,194621209395299),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(646,1117015865104498720),(647,1116979579208007713),(648,517946396499173398),(649,255041945254986797511415685137),(657,1008923974476701785),(658,6936818041063652671602),(659,11437526309087281037343),(661,32342455257719094366240786),(665,113652235457531251960594505),(666,8670956121173276180594),(667,1621353597059530792),(668,1621361843598065704),(669,432),(672,12349530255),(673,9298262523166928306345),(674,1117020816129196200),(675,1117024664621220008),(679,1053944578527313966),(681,131951999778849),(683,1058472921126355058),(685,420),(686,927828394858102817),(689,837770146072354931),(690,16174530590),(695,1058472919313989746),(696,1117015867252736089),(697,1085496717511073962),(699,76473598062703732787036274),(700,8523220016995036815386),(701,416),(702,1085496718315634734),(703,96723363737056324534853664),(704,1032479775902142136430881038362),(705,1135037413930401964),(707,463901001343385614),(708,9150670551227919941664),(711,124252666609715),(712,12415533088),(717,134705409843314),(718,1612415116274950179),(719,124808731189362),(720,134155586912370),(721,134155586650226),(722,134154512908402),(723,124258908258418),(726,549957784193497929607120731413282958934050),(727,170160293181962034983775773326484263157778),(729,14430101550),(731,4126125166683064173639764228620411048397471778),(732,428),(733,37480722140563735033741346),(734,287),(735,131953878859837),(736,8523219964218478682138),(737,1135043461982617780),(743,1017933376915390515),(744,9298176929482153582706),(745,1058472916629209118),(746,990912328974418034),(747,9335106446426121814170),(748,424),(750,63473070155292609173970966),(752,1441220603993653277),(756,9150598470542459920441),(757,63140865400600210235863960776782348316),(758,1441220604195176480),(759,517946396431958042),(767,213857293451274),(768,13892903054),(770,218255339962378),(771,14315123789751604543522),(772,2312442301262406305528384630046738),(773,222653386473482),(774,224852409729034),(775,15089887040847405711394),(776,17594266632214),(777,2028456387322359838346022978994186),(778,2040032),(779,3514655),(780,3547451),(781,3383355),(782,9298276030114096889970),(783,68723436568618),(785,1116994974383554617),(786,3547417),(787,981902378457251939),(788,119311374639219),(789,3383583),(792,86743637538542289527496718),(793,136354474696759),(794,3547423),(796,252569993152190516990543462439),(797,14647165183078376472610),(798,14794739135668052885538),(799,3187043),(800,3186983),(801,63779392733266),(802,3186987),(803,32438814507037),(805,563016481593065532),(808,16174481432),(809,32989308665882),(810,16644972664),(811,8892371075658985709713),(812,3547439),(813,8892371074009718390943),(814,3186995),(817,1017933926738837618),(818,1040450275608232111),(819,247723820377620494),(820,127008023134231),(821,2810167),(822,3547447),(823,53801811172330366824841242),(824,66524144861216),(825,644071375254183978),(826,851283145722814619),(827,123155504037921),(828,13208332681418425950255),(829,36573216047057574356574222),(830,10551929453568162258970),(833,11807033199947459985440),(834,481918149437308975),(835,8523328116583991533599),(836,3547457),(837,3252585),(838,96723215973965194959642656),(839,2176927492972508094490),(840,3318099),(841,1824012830304206920),(842,792357796619792001923417751584),(843,179772432990218),(844,76171477058551791911370810),(846,3481935),(847,3514703),(848,463918595677175822),(850,68723436552224),(851,4026925088),(852,396364600662482975),(854,25841274978329),(856,3449175),(857,3514711),(859,8855473083362115518486),(860,6936868843000473018281953585455155),(861,6752305564330484818070),(862,9335038905074752634913),(863,3514715),(864,1013406134097363089),(866,9150666051479267631279),(868,37480722140563735369343010),(869,10551893420373029634070),(870,1053962173465305230),(871,10551947481160811274251),(874,131951597060129),(875,1035951071811723303),(876,3449191),(877,2028377149487147582856308617043978),(878,311),(879,87421509443607),(880,100617260548239),(882,17780452830676257372643791779796344850),(883,16913408124),(886,3481963),(888,6369444173129812637842476311650351),(889,4021867635813772754988),(890,517972787932512298),(892,103915594293390),(893,1013430327111262322),(894,9298275992726473170974),(895,3449203),(897,10738720922),(898,487304289940056460222226387314046782455842),(899,72544072504985543078322200),(900,299613227610234533879222730786),(902,3449209),(903,1058469622188712090),(904,16174923854),(905,1053945129088696474),(906,10671570977),(908,26391433527334),(909,32989308600346),(910,463901001410535438),(911,14430101646),(912,355801964828868625),(914,517946946456313882),(915,4243215057748501389391),(916,4206118886174890352650),(917,4612231017210795745367),(918,702640715096104976),(919,11585118278274758623263),(920,1080963976328306711),(922,1523770),(923,123155906789409),(924,1630431714076123171),(925,8634085146068473569306),(927,409868250168680467),(931,87971601793177),(934,129205167054999),(936,1085496717980688557),(944,132502896558225),(951,11142297321521979711530),(953,138550948626493),(954,32989040082969),(957,11437526309087280939033),(958,12618117929805699014681),(959,132506654728337),(961,981902930159517811),(965,123155906691105),(968,2072816),(974,1121496924475826326),(981,131957033476273),(990,846823530906807084782120001591),(993,14508844018487257410519054),(994,1010262439420710375717817466898),(995,96723363809133159824875552),(997,10552501410720838311962),(998,9150643509288452178040),(999,113811266068649),(1000,96217939001497),(1002,819742001720664094),(1004,2351151),(1006,14430101519),(1008,4464503917491354017814),(1010,123157383315624),(1027,846825948315481241548315213846),(1030,65889777844154731103141898),(1031,247724370401951767),(1032,1013393482733314071),(1033,1058472920455176306),(1034,26599578134303431016497166),(1035,6368924221690545846916723656425482),(1039,11806479223651947511833),(1043,846820507706404471567714803734),(1046,2031736),(1047,10469253151),(1048,8486466127797655748697),(1052,355810211233259546),(1053,1080983769818849307),(1059,968376186748395635),(1067,1008889885253623831),(1069,23575750776613527068213263),(1071,1013430326775996573),(1075,96723363845208145057464352),(1077,563012631691485213),(1086,1017933926604423282),(1089,9298276030116244635762),(1090,118761685852343),(1092,11437373169657520111647),(1093,127008090284185),(1094,10551893412126692425745),(1095,120410617364555),(1098,113813010899089),(1099,2941215),(1100,131951596347447),(1102,8855477605104021061746),(1103,14497276111),(1104,14430101593),(1106,1058473471284658290),(1107,8043708259925788049435),(1108,104576031409769848825667615),(1109,119311441690777),(1110,3383599),(1111,8670960626971792859293),(1112,8486484160886587252763),(1113,846820508149126327687409426454),(1115,123154966388783),(1116,66527433523256),(1117,129206509478030),(1118,30789479956497),(1121,72538648572195291275821096),(1122,3481959),(1124,9150666024530091565088),(1125,127008761307334),(1128,8338914727845095194738),(1129,16175022170),(1131,842273746773524594),(1132,76171477279255118197964914),(1133,644071375254192175),(1134,1058448728514674830),(1135,1116992773749678110),(1136,136355549462585),(1137,1040433780786192499),(1138,101167352111254),(1140,32947139713105627036581922),(1141,6714970653592272502815),(1142,102816686727282),(1144,13892698183),(1145,113812742332561),(1146,11806479223651947700256),(1147,8670983144970533838963),(1148,355810211233259542),(1149,10551929453568162258958),(1150,517972787999858726),(1151,11142315338119512449038),(1152,7600878300365559554063),(1153,129208120172658),(1154,127558852591791),(1155,1013397337400287374),(1156,282280554095039643588122443794),(1157,30224916589484681816432654),(1158,1396182408629731366),(1159,1441220604195176496),(1160,409870999954382877),(1161,118761685901495),(1163,1040432681274703918),(1164,123155772538913),(1166,1441184870067208224),(1167,3449143),(1168,12684034080),(1169,3416379),(1170,247715023680618510),(1171,3481903),(1172,12617969311018801094687),(1173,8782530964222715566986650928168974),(1174,1080992561147732067),(1175,16107970684),(1176,1058472920589369458),(1177,1013430327178428573),(1178,389298149470488493894053819065873750753298),(1179,4026990640),(1180,1040432131183337622),(1181,123155772317757),(1183,136354475720761),(1185,1058466323519627468),(1186,792356586586802898517040226336),(1187,986391133402873998),(1188,1013412731167154326),(1189,932341340804694166),(1190,138553498763325),(1191,6936818046562150334579),(1192,3416411),(1193,127008023109774),(1194,1085494517078286505),(1196,8486484121853924925523),(1197,9298275974030614200352),(1198,8670987648569557074094),(1199,109411734719758510718410799),(1200,391221394537554136215129939994),(1202,8633787858466026315806),(1203,1040432681274720431),(1204,1053968771675218019),(1206,116560246309013),(1208,9297807598024261525520),(1209,129208187412594),(1210,1040455772025577647),(1211,1135030266030686301),(1213,1008919576832237583),(1214,15503843473),(1216,2064508),(1217,1080977163420950543),(1218,9298086822849754652747),(1219,1080977170870165519),(1220,517964540790104090),(1221,136351858475181),(1223,12765664862997775466522),(1224,9150638968851158327395),(1227,1414190210337841178),(1228,1135039055613829235),(1229,102816753819802),(1230,3758489632),(1231,10551749296938616569873),(1233,30225322453892447099748362),(1234,1099002566443196530),(1235,1824007879146070043),(1238,1080966175754780699),(1239,11142315338119445266446),(1240,13651153631026661179442),(1241,1058470170803519662),(1242,1053944579131490446),(1243,1116978479159509025),(1244,113811198918815),(1245,136349642858551),(1246,1053956124741918895),(1247,132503232192687),(1248,9150639005139001606187),(1249,981902930159788147),(1250,96218677321870),(1251,113810192195734),(1253,129207314800782),(1254,103367400792108542871592982),(1255,11806925115755694850080),(1256,132503366205497),(1257,1139543212648317098),(1258,113811735707807),(1259,132503701938349),(1261,767597786022712925432796561439),(1262,113648325211661136739237944),(1263,12618036865563303231567),(1264,47834259308566),(1265,3416427),(1268,96218006151318),(1269,63779392602162),(1270,1058466323049865370),(1271,131951059410991),(1273,91819892490382),(1274,972895730905194646),(1276,1098993770350174322),(1277,968389380955103382),(1278,14430126247),(1279,4026990624),(1280,66498484090639526938230929),(1282,199018785882147),(1283,8338770595064497520754),(1284,123709622509772),(1285,8670816494190054449266),(1286,8523382164185217736858),(1287,16616546745664767841152858179516882954),(1288,2312442300355490579888528234397719),(1290,123709890977992),(1291,109416789487935323655462954),(1292,103916399558813),(1293,100615985537169),(1294,7018293144695921463842028973703194),(1296,1017933376915914866),(1298,842273747041992818),(1299,96218006151321),(1300,11812593834),(1301,842273747646120104),(1302,9298276030114566692978),(1303,1666447868322136114),(1304,129207314800838),(1305,9335110950026084720754),(1306,120410617782426),(1307,1058455326389821582),(1308,247615514129579597174357114890),(1309,1080990368231252039),(1310,413),(1311,93696215596118192817561625),(1312,247615514018881117783834509330),(1313,463919145969901590),(1314,1441220608355901472),(1316,32947139713105627372126242),(1318,1040449725517127830),(1320,8634062632476034154611),(1321,932347937874485393),(1323,14698537165),(1324,747805852612901954708832616486),(1325,1058473471284396146),(1326,12322780866295170981919),(1327,12282306713),(1329,842273747780182166),(1330,842273197286178931),(1331,15571149026),(1332,87421510402081),(1333,1080959577744703520),(1334,72844680538322124993282214),(1335,123155906756641),(1336,8265069112385788436502),(1337,119861331779699),(1339,1013430876934185105),(1340,249),(1341,70729097265501268822294642),(1342,1053962174002225353),(1343,100616052662417),(1344,123155772473377),(1345,842273747243212914),(1346,3506223),(1348,123709890822301),(1349,1695819),(1350,120410952818802),(1352,98410049232918),(1354,11437373169657520209951),(1355,127005338452127),(1357,101167351988383),(1358,15772377295),(1359,544961395582771217),(1361,1008906382290845743),(1362,50180385232885341968731617219062284306),(1363,1040451924875927666),(1364,15089999657227509891106),(1366,1116979579207491614),(1367,14942074387581001416719),(1368,127008023109791),(1369,1441218405239021600),(1370,139098825359393),(1371,14351814606019314769930),(1372,60150102410084754279964678472482504744),(1373,1751932692922097691),(1374,788216805939486750),(1375,15100788766),(1376,30225322453892447301099559),(1377,83016886444082),(1378,1825612476385536330874805383479311),(1379,9298240006267967471818),(1380,2028466291749552967052931537059858),(1381,53199119357155449502834830),(1382,100616052662414),(1384,8634004010904221769771),(1385,62266394973562410019053594),(1387,481918149437284378),(1388,11437373171306787553299),(1389,14430126223),(1390,1558295504352813130),(1391,32947139636544433371283490),(1392,1085494518957662409),(1393,824258249557745814),(1394,127008761372855),(1395,30225359365397192252907546),(1396,74961665934843113161072789),(1397,972895730301067417),(1398,32342566095827116572925966),(1399,1378133375638200343),(1400,87971601793169),(1401,981863889644036127),(1402,1085496717980950733),(1403,117270416733627991049125920),(1404,8043618185727237677083),(1405,1630361895557636173),(1406,17531416866987304116437002),(1407,13318999609771288756258),(1408,8302021239699286474866),(1409,127008761258150),(1410,9150296712869919252510),(1411,61479127524810860449049741262502297618),(1412,16980574328),(1413,50031738830877),(1414,1135043461982617789),(1415,8486524714731563573362),(1416,702645112874147868),(1417,30225359365397192252915738),(1419,1040449725651321031),(1420,8634085135070404141070),(1421,1612345298024603689),(1422,8080642290365123182706),(1424,132501755527201),(1425,8744743097464490475634),(1426,8634112154473641828406),(1427,1837534625711849512),(1434,12618090908207934595091),(1435,1085496717980852429),(1437,127008090284215),(1439,14905446625006609326090),(1440,1441220604195110944),(1450,131951999713313),(1452,13097638680886774136866),(1453,129206509478086),(1454,932332544577454225),(1456,136901479940249),(1457,1040451924875927757),(1459,129204025663563),(1462,13651153627726985224245),(1464,1058472920723677391),(1465,14020088512500852293692),(1466,127008761372879),(1467,11437499272096421175318),(1468,13208413748962376736809),(1471,13893181582),(1472,113810125045910),(1473,13893156879),(1474,127006881923177),(1476,1117015867454570701),(1477,828762948696793241),(1479,1630397080533745738),(1483,127008761307319),(1485,14430101649),(1487,13893181585),(1489,15101018170),(1490,1425454),(1494,824246703410585742),(1499,8375664079363223412878),(1502,15100985398),(1504,1490998),(1505,16980033590),(1506,136351656902713),(1507,12214796342),(1508,1058448728716075162),(1509,11812593815),(1510,11031603344631304355874),(1513,14315123789751940145186),(1517,14905419600110645796898),(1518,102816485294234),(1522,16174727222),(1524,1058449279075868826),(1527,118209782366383),(1528,282280555164959807612756787240),(1529,109413152407694),(1533,113812742463647),(1534,8670987648019868377263),(1536,6973711525362110013470),(1538,1040428282691272873),(1540,16979836958),(1541,3652689537967054798858),(1542,118211393175697),(1545,109411771653782901061181479),(1547,13651113095330338922551),(1549,118761685827751),(1550,11437499272096421175334),(1551,74962256293718162583183510),(1555,37783396502000237560561704),(1560,102816753819818),(1564,837765749569536142),(1570,1013397337601654926),(1573,102815948431406),(1586,127008760971369),(1588,127008761053359),(1589,96768768680081),(1590,8375664084311025746090),(1593,12765628834750780792858),(1594,990912328639144093),(1596,13355929156955920621615),(1598,9298194954321929101383),(1600,9150666051479267508390),(1601,824246153520562329),(1602,101167352111263),(1603,1013406134097330321),(1604,13892968599),(1608,1116991675178483832),(1609,13355924648408021327914),(1615,124806650757288),(1618,9150404784419448447030),(1622,13892968618),(1627,8486430115490425069607),(1628,113811198918822),(1629,1008926177123721291),(1632,1035926881885814886),(1633,9150620988537844391975),(1640,23878056036510077672480790),(1644,1035914785915191329),(1650,102815075917981),(1651,1085468127255675049),(1655,123709554950237),(1657,9150666051479267631270),(1658,123707608785053),(1660,788217906391629969),(1665,113811735838895),(1666,101167352119471),(1667,1753174),(1672,108816532174561988472799270),(1676,213862125977699),(1679,129206173704365),(1682,111829881547431942942285874),(1684,123323642009937538569273382),(1685,59485386955573298366970991795922845730),(1688,1116992773615460380),(1690,113811266068646),(1691,96768164479022),(1693,2312442299146564760276648040136722),(1694,108202661326189092844003375),(1704,1116992772810154000),(1706,138554572505149),(1720,2069053383902744706180982057000994),(1721,127004733890631),(1724,1117005969499996217),(1725,111829881506892948957519927),(1730,108203104088588605979025455),(1731,9150639005135377129515),(1732,1080992565912002603),(1736,9298140900131283918875),(1741,128654740144299),(1745,1080947481573531735),(1746,9298212923639857995875),(1750,1139531116342124698),(1751,109412029908202684592807978),(1753,74962293209726506155507880),(1754,1085481321395208337),(1755,123707340349585),(1757,1013397337870090382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c2fd81490ecd 0x130c176416b82ce 0x8a40a0816b0343 0x59c00288f7028a) (w 0x25720b5c0cf00e2 0x504278893107ca 0x33c11484c30bf6 0x13f40388167028a)) (q (w 0x26b42e040cf82d6 0x5ae4ba8ba482cf 0xfb40d6829b0329 0x26bc06f80db11fe) (w 0x145413a85c100a2 0x9d629d8659054e 0x1a9452282ff0e35 0x208c41581d70632))) (q (q (w 0x19fc13a881d0f62 0xb1c2624275947a 0x214413a89dd174a 0x28f43858a670a62) (w 0x33c3fd85030be6 0x277213ac84d0b12 0x26bc1ac818918ca 0x17cc5d280511632)) (q (w 0x28f438585030cae 0x341a145c53b0cb2 0x143fd829b88a6 0xbb4145884c85db) (w 0x21443c5884b1036 0x47413a8a6f0ff6 0x140c5cb4275819e 0xbe2176c0cf0517)))) (q (q (q (w 0xb34507831503a6 0x19f447d8a9501be 0x247c30c8b751a0e 0x156c29d82690c2e) (w 0x21e417687f30b72 0x140c43287bf1012 0x19240ca42ed819e 0x7ac3538aaf154a)) (q (w 0xe446b886e48723 0xe460eb82dd05b2 0xf96067828b04e9 0xa6c5e082d10695) (w 0x140c17683e50ff6 0x1e2a14dc275019e 0x47413a82ed92fa 0x2d8c45542758536))) (q (q (w 0xd2e3bf8ba48537 0x120411b82c7122d 0x214c18c86a50bda 0x206c51e867f0be6) (w 0x1fec42887b5108a 0x2bec25c43e5909a 0x214c30e85e509e6 0x1d42f9847108e6)) (q (w 0x97431c82830512 0xd6411d82390d0a 0x25ec58c89af06ae 0xa9c28a877f174a) (w 0x28f438b88451a0e 0x2134002853b0cb2 0x212c0a281b313c6 0x4741f287fb0f16))))) (q (q (q (q (w 0x1c413a80cf092a 0x28c1c6428990a2 0xf961fb8d06871b 0x2014208c2890b11) (w 0x109433481c288a7 0x1fc2243cbc105a2 0x114c2438d07071a 0xa24428827500e2)) (q (w 0x16a450b44118822 0x114e0e9831d0ad6 0x90c3038abb15cd 0xc6448781ad08a6) (w 0x1ed40a585f310a6 0x28f438b867f108a 0x97c12e81b313c6 0x247c44480a309d2))) (q (q (w 0x341c08e87fb0ab6 0x24fc4268bc1000a 0x33c14484111096 0x75c1d0424384ea) (w 0xc643528ba50472 0x14ec2f98853137a 0x1fec067884b054e 0x213413a8243108a)) (q (w 0x177212fc243003e 0x11bc1688a4d0126 0xa2644f8bc1084a 0x1fa4144838d1a0d) (w 0x214412f82430ff6 0x90c176807104ea 0x97e2fd8243823a 0x4a40a383ed05fd)))) (q (q (q (w 0x9d62fa8242828f 0x217443b83910bd9 0x4a41f680db1102 0x21fc40282751306) (w 0x196412f838f174a 0x16e429d867f0c2e 0x140c1538515147a 0x59c4124289819e)) (q (w 0x12720b3c11d0986 0x167c02089390126 0x1b1406884a9136a 0xe82176c1a50af2) (w 0x8e442e8d890632 0x20144c181eb1102 0x17ec0b382ed174a 0x90c06782750a76))) (q (q (w 0x59e0388289054e 0x4840288ad10d1d 0x14ec32c88050912 0xa261f48b5483d7) (w 0xbf42b4811f051d 0x22046c48c790632 0x341c412885d10ee 0x21fc0f58171000a)) (q (w 0x6cc4f1853b0c32 0x17d41448ba5100a 0x4741e284c30bf6 0x33c0b3824300e2) (w 0xa3c2798cf2851f 0xa245d281eb0312 0x47412181670bf6 0x33c1458167819e)))))) (q (q (q (q (q (w 0x185c4d6812883d7 0x1014020811d0b72 0x90c2618a150712 0xa2612f807102ce) (w 0x3624352831908d9 0x14ec402885d1102 0xa2415382ed174a 0x97c03881eb019e)) (q (w 0x52438341eb84ea 0x4740b381eb0bf6 0x9d443341678486 0x59c12f8a3d0cfe) (w 0x97e1d6853a83d7 0x1d5434c846f14ed 0x8a426185110e66 0x52c0a2814911c2))) (q (q (w 0x2f040028d070146 0x7ac2fa85fb02ce 0x151a13ac0710486 0x102c29685a50a86) (w 0xe94354892906fa 0x22240c4893308de 0x13a4359891f04ba 0x28c23c85b90ab6)) (q (w 0x130c2fd85f511c2 0x2f0413a811d078a 0x7ac0a080051a0e 0x33c0b380710486) (w 0x47449983c48513 0x1c40f582430282 0x16940be844080e3 0x24a4296840b0a8e)))) (q (q (q (w 0x22240c483ab0d0e 0x13a4359891f04ba 0x11bc05185b90ab6 0x17d4470828900e2) (w 0x341c5e082750bf6 0x90c0b381eb000a 0x59e39d883680e3 0x341a0f5c2370d4d)) (q (w 0x164416142438e3e 0x278409286a084eb 0x36b4255840b0762 0x3440698779099a) (w 0x211c5d242898706 0x19f40208242851f 0x2922121c0d10252 0x29142f285e305ba))) (q (q (w 0x16ac18c85ed0d4a 0x1fec3da885110a6 0xfe451e867f0e2e 0x15ac2a842ed8a92) (w 0x26f45d242fd83a6 0x2bec217805485ff 0x2914299831d0362 0x1b644f189ff0c96)) (q (w 0x190c33f870b0e2e 0x156c0d983190d4a 0x212442985ab0c36 0x1fec3da884510a2) (w 0xfe417689691096 0x17ec02ac071023a 0x1562fa805485db 0x2202081c1031749))))) (q (q (q (q (w 0x2b7a02ac2ed00aa 0x27fc16c81b10f76 0x178c0fd864b07be 0x16ac18c8a3d0e2e) (w 0x230a18ec6a510fe 0x13d43218533085e 0xf7c0fd831d10de 0x1b640d882d90bc6)) (q (w 0x27fc325870b0e2e 0x16ac51e855b0d4a 0xbb443f88050632 0x17aa02ac05500e2) (w 0x34c179864b085e 0x63c48641fb81c6 0xbb62028828831f 0x7fa179c5fb1091))) (q (q (w 0x28c0e141ff8982 0x70e2fd893f0fd2 0x1e4418ec5f30dcd 0x1a84092841c8713) (w 0xc741c48880871b 0xe3e05c83f68713 0xe4604980a307c9 0x21221d0c8bb06f5)) (q (w 0x10c05f43a58bea 0x23940d1801a8087 0x1d9c16f83468037 0x5be163816e817f) (w 0x68c00d82770589 0xeae2f987908037 0x16e430b87dd0251 0xf9613b8ae2875b)))) (q (q (q (w 0xfa620d860d0d55 0xa84208c5fb1075 0x4a4020801a8837 0x20e430b8093174a) (w 0x2e9200dc5b90c22 0x5bc4ff405780ae 0x106c00d416f8632 0xeb43fb401b80aa)) (q (w 0x106c00d816f0836 0xb740ee401b8712 0x8342f688f50e36 0x20e402687350632) (w 0x28f433f8a450a92 0x185c416841b0252 0xe242ed801b0b72 0x1d5423f83a083bb))) (q (q (w 0x2341c387df012e 0xa405243878126 0x1c6c16f87ad00fa 0xc642f688f50ca6) (w 0x1040ee8695070e 0x185c20d86110252 0x6c51e85b90cfe 0x1541c485db0896)) (q (w 0xc9c353401b905a 0x7766818ba4814b 0xe2420d816f0e69 0x2a54070872882df) (w 0x1fe43ef86230cfa 0x27c69d438780aa 0x1fac30886530e36 0x17b447a82dd15f2))))))) (q (q (q (q (q (q (w 0x5bc1c38319041a 0x19fc30b891f148a 0x341c51e85b90ab6 0x176c02a882d0036) (w 0x12c41f4401b8712 0xedc639873f0936 0x185c09486bf009a 0x1824159420d8b72)) (q (w 0x63c30343a185a6 0x3741d08ab70e52 0x59401c418f81c2 0x1a543aa87fb090a) (w 0x63c308820d012e 0x29145598773064e 0x20043fc87df0c46 0x247c3fe87af1012))) (q (q (w 0x28f433f83d30ab6 0x6c1c485db00e2 0xe602a844b02de 0x59657c80e31289) (w 0xa402989350fcd 0x2b5c155817500fa 0x1844329871b0252 0x2f1405d81650482)) (q (w 0x112c01c83190bda 0x19fc1e985b90c2e 0x6c1c485db147a 0x29141c3401b82de) (w 0x19f45e040299012 0x6c683802902ca 0x156c33f8617123e 0xe240b78a3d0b72)))) (q (q (q (w 0x17fc5ed8af68037 0x19fc522804b155e 0xbc0604029947a 0xe3a01cc3fb07aa) (w 0x270423640bb81a2 0x20a41e4808f174a 0x130c25583b1071a 0x1efc439878510a2)) (q (w 0x344153849510ca 0x2ec29d86a51a0e 0x5e2060c31901a6 0x9c430f81f3108a) (w 0x1674000860b0cbe 0x156c36c86a50362 0x206c18c89ff05b2 0x37c54e8165854e))) (q (q (w 0xa4029416f81b6 0x12743da88450086 0x2e92021ca3d0cfe 0x4944228147011e) (w 0x5bc0b283ef0086 0x19fc68380db01be 0x19642dc8617147a 0x27fc06082d90a76)) (q (w 0x178a021c3190176 0x21ba029c50b0a12 0x1b642ce8495083a 0x7c40c3408f8ab6) (w 0x2aec0cb82770c0e 0x23c04982c3057e 0x16742408ba50bf6 0x156c36c86a50362))))) (q (q (q (q (w 0x14c4ff82d9058e 0x23e18c8a3d0e2e 0x12e206dc5fb1049 0x171c2f185e507be) (w 0x278422c839d08e2 0x13fc43e88830816 0x176c24e80411396 0x14c2dc86b3092a)) (q (w 0x77206fca3d0e2e 0x36c06f8125028e 0xb640218053011e 0x1c5c30b86590182) (w 0x14ec4ff82370cfe 0x341c3528a3d0b72 0x1c406880d30176 0x1cd418c801b00aa))) (q (q (w 0x2c3c33140438712 0x23e49182fb04ba 0x49c163809313f5 0x23c340862d0bda) (w 0x23e212831910a2 0x2ee0f980531211 0x6c438b82d900fa 0x27fc30886530e36)) (q (w 0xa9c04786a5147a 0xa1405d408f8632 0x1c6c0d88717013e 0x28f44ff86110ca6) (w 0x10c0478d070d4a 0x1c415387350632 0x10e00d838900aa 0x13a424e80811589)))) (q (q (q (w 0x1ebc2ed84dd01f2 0x2e8c3fb80930fbe 0x28d427f85350572 0x109446883f70baa) (w 0x6c24a838900e2 0x344021862300aa 0x2041698608811f 0x27fc274891f064e)) (q (w 0x341c05180bb8ab6 0x1ff402a8389011e 0x1c440088090f5e 0x23e02186230fbe) (w 0x12143fd40c18c22 0x24c04b84d90eaa 0x1f7c00d80550182 0x117c68340c18086))) (q (q (w 0x10c3ef808f0182 0x34405783f6811f 0xc644ff8bc10556 0x341c0e188e08183) (w 0xc644ff8bc50182 0x6c1c48043011e 0x27d41bd401b80aa 0x105403540439156)) (q (w 0x1acc30b87270706 0x26ca02ac5b90d7e 0x17e3c5840300be 0x9b425d85ff0d85) (w 0x34941de872b081e 0x206c02f884b12d2 0x263c1d883d700aa 0x156c4c486bf0dfe)))))) (q (q (q (q (q (w 0x212428081450b72 0x47442887fb00e2 0x341c20988450f6a 0x20dc150801b000a) (w 0x21cc4e6884080bf 0x1fe418c85ea80d7 0x11cc23888b1139a 0x22cc2fa8d9100d6)) (q (w 0x341c08e811f114e 0x1acc51e8717028a 0x156c37f803f0b72 0xe0c1e8408f800a) (w 0x341c43988411052 0x16ac03740c1800a 0x22a443a886d0632 0x200441e8959074a))) (q (q (w 0x142dc86bf1a0e 0x6c02f808f0182 0x154097406f80e2 0x1b64683859d00de) (w 0x142ad86ff007e 0x1c400d805f0182 0x1bc388882480df 0x23e208805e80df)) (q (w 0x146838a8b131d 0x23c09785b90d7e 0x17e02f801b00de 0x1be22b8b670bcd) (w 0x13452184731471 0x341c24d86a10246 0x11cc520408f800a 0x12c4047849713be)))) (q (q (q (w 0x185c35984150966 0x1468385b90d7e 0x34c037816681a7 0x214c18c871b039a) (w 0x21143da88370be6 0x16e435f8a3d0e2e 0xf6c04740df9036 0x2132047cc73076e)) (q (w 0x265c37940df81be 0x16a427985e30a66 0x1c2c20585a50b4e 0x14ec30c855b0db2) (w 0x1bc25884b30a92 0x16e435f871b039a 0x126a037ca3d0e2e 0x16e435f806f1516))) (q (q (w 0x1bc6da84ce80df 0x1cbc38d825d039a 0x20dc2f988530632 0x37c29d86190f16) (w 0x213408e884910a2 0xa843fd807100be 0x17ec437406f8036 0x51e03780df80e2)) (q (w 0x1cd20b2c47700dd 0x160439740e381c6 0x1eec42e80d30632 0x4740d98825100a) (w 0x17ec497853b0c32 0x1bc0a3816501c6 0x2d5202fc01b00be 0x341c0a081af0422))))) (q (q (q (q (w 0x4742fd805f000a 0x6c2dc861700de 0xdea02fc06f025e 0x33401a81c70042) (w 0x116401183bf08de 0x102c3f2881b0786 0xcdc19c82890956 0x341c0a081ff0d7a)) (q (w 0x29bc2dc86b3000a 0x34408e878b0e6e 0xf541b74021823e 0x290c350847308e2) (w 0x7ea011c0051a0e 0x25a432185950a66 0x1c5c38585ab153a 0x156c37f86d9147a))) (q (q (w 0x8442980231036 0x2124422811f0242 0x168201ac14b028a 0xdea037c9ed09fe) (w 0x34e3c58423173e 0x1c5c2f285a900dd 0x12a42578319147a 0x34452b803501a6)) (q (w 0x8442980231036 0x2144422811f0242 0x4740a581451092 0x8e1fc88528043) (w 0x1174026847306d1 0xd61c1812d1486 0xec42a5855f1095 0x159c01a81230d42)))) (q (q (q (w 0x16ac32585e307be 0x1c5c0028d070a02 0x16e43598617147a 0x1f1201ac1cd1092) (w 0x117402680850c1a 0x1be3598617025a 0xf04204854d0701 0xc4306869b0d46)) (q (w 0x48c04f86a107aa 0x341c1c1803500de 0x1b642dc814b000a 0x21143da88490ab6) (w 0xc618c871b0ca6 0x99c560885b0259 0x1fa449f80a31112 0x1c6c018881b003e))) (q (q (w 0x8401183190ca6 0x1fec42887b5108a 0x17c24a814b1a0e 0x156c48f85b90c2e) (w 0x86038801b000a 0x82011c46f1265 0x8c22c403181be 0x47c254840b006b)) (q (w 0x14683814101a2 0x8c22d406f8986 0x129c23781ec8047 0x48c35083b11266) (w 0x341c0a083830046 0x130c2dc86b3000a 0x8a42fd8031104a 0x17c00d8021028a)))))))) (q (q (q (q (q (q (q (w 0x24cc24787668047 0x8a42fd802314ae 0x5240a281410042 0xd1200dc05f0036) (w 0xa7a010c65907da 0x140c57240238352 0x11ac20f8b168063 0x2e1445c405f88ce)) (q (w 0x12fc41440d38312 0x38e455805e81bf 0xdea08ecb891261 0x48e27e834d15ea) (w 0x1bd2096cbf3080d 0x5dc23d412f8762 0x98c18d8684828f 0x27434b838482cb))) (q (q (w 0x984295416f8146 0x156c48f82b704d6 0xad41428728832f 0x9e0138191056e) (w 0xb40f9860b167d 0x27409285870e3a 0x10e1df8042835f 0x19b409380270255)) (q (w 0x15cc58e40278c6a 0x4ae27b8598824f 0x13420e1c4e10f09 0x1bfc2cc840b111e) (w 0x22842b841c78ab6 0x7c613e85a283db 0x305a0fdca3f0ecd 0x1e3c3cf89650dfa)))) (q (q (q (w 0x79e0f38ba483ff 0x2e920d1c1a31749 0x69c5d2406580ca 0x9064828ba4834f) (w 0x2e92030c0611749 0x92c5d2422f845e 0x8d611a8ba48497 0x2e920d2c1a51749)) (q (w 0x19c5d2405b80b6 0x9261248ba480cf 0x2e92131c6f91749 0x27145d24267912a) (w 0x9c64aa8ba484db 0x26ca13bcbb71749 0x2fec5d2427d842a 0xa2610a85d6850b))) (q (q (w 0x2e9214fcc051749 0x28a45d242a1944e 0xb4e61c8ba48557 0x2e9217dcbfd1749) (w 0x2fbc5d2431b91ba 0xce64a58ba4866f 0x2e921b4cc851749 0x2f2c5d240ff81fe)) (q (w 0xe066448ba486df 0x2e921c2cc871749 0x34145d2438798da 0x7a610a81e88713) (w 0x2e921c6ccb91749 0x14945d2438f99ce 0xeb610a8712874b 0x2e921dec6651749))))) (q (q (q (q (w 0x33e45d243c188d2 0xf565f48ba487a7 0x2e921ebcbc91749 0x8546cd40d781ae) (w 0xfa633a8ba487b7 0x2e92204c9671749 0x1f445d2441194da 0x10763e78ba48837)) (q (w 0x29ea20fcabd1749 0x8545354441842a 0x115e4df8ba488a7 0x2e9222dcc6b1749) (w 0x8542644467946e 0x11b66348ba488d3 0x2e9223bc9b91749 0x10345d244798d76))) (q (q (w 0x95e12b8ba4881b 0x2e92221c4431749 0x34d45d2437986f2 0x12063a68ba488f7) (w 0x2e92243c6c11749 0x8b45d244898f9a 0x125e6568ba4845b 0x2e92253c9d71749)) (q (w 0x2a5c5d244ab8cb6 0x6660cc8ba4895f 0x2e920a1c1431749 0x85435b419b8336) (w 0x4260848ba4842b 0x2e92258c7611749 0x2d45d244b393d2 0x4b60968ba4816b)))) (q (q (q (w 0x2e92122c2451749 0x14683424d849a 0x34e1be80d28973 0x1e6225dc01b0f45) (w 0xc5c11444bf8036 0x1316150875c8983 0x21bc0fd866b0f79 0x2b640a38d3c83f7)) (q (w 0x14ec2ad866d0db2 0x13261fc85fc828f 0x214a021c47f0085 0xfe416887fb074e) (w 0xbdc3398136874f 0x24c589813781a2 0x19b40c8890d056a 0xb4449b823b0a76))) (q (q (w 0x133e0a082a085ef 0x206c69b801511e5 0x148c521805900b6 0x1426788570cee) (w 0xc6417b88490972 0x1fec422884910a6 0xfe425f83a70282 0x55c15044bf8992)) (q (w 0x12fe25f885089af 0x12fa26cc01b157e 0x62411a44dd8bea 0x14262c782b089c3) (w 0x12fa288c15f0541 0x28f433f88670bf6 0x2d2291c4dd054e 0x149626c85230282)))))) (q (q (q (q (q (w 0x12e40a082a10f79 0x16e435984d90a46 0x149625f85fb0a4a 0x64422689b110e9) (w 0x201460e826916ee 0x1bfc29d866d0752 0xbc410f43a98ab6 0x19644f78805126e)) (q (w 0x14ec33681910562 0x17602e8906843f 0x1a3c0ea81471049 0x87c02e8805026e) (w 0x64415882b50126 0x19b40a084d9097e 0x152416883a90a76 0x148c25c84dd0a4a))) (q (q (w 0x21fc25f85fb10de 0x165209bc4bf0bf6 0x4ea0a3c50b0a0a 0x105c09541d580c2) (w 0x183c30385ff0da6 0x17dc27381368257 0x3d45c04137826e 0x22f40f1421f877e)) (q (w 0xbc60ad84a083c7 0xc4c0d681710325 0x27fc4ce8c1d062a 0x1bfc0a3853b0cda) (w 0xd7a0c9c2690ab6 0xb3416483670f7e 0x51c1e7819305a2 0x156c33f86190dfe)))) (q (q (q (w 0x6b6134861b0a76 0x4dc28a8549100a 0x4dc06787a28627 0x50427684c4862b) (w 0x1fec42882690972 0x12ca1afc313062a 0xb4427483678126 0xd9a1d4c14104d2)) (q (w 0x39401b43678282 0x35ec27b86d106ce 0xbc41d487bf1082 0x1bfc25c85150a92) (w 0x130432940e58ab6 0xb4427486df01a2 0x344243436784d2 0xd9c58489b70766))) (q (q (w 0xa9c29d861901ca 0xd7c18a8313026e 0x33c2b240e5900a 0x1fea189c0e5026e) (w 0x4dc28a8549035a 0x133c1a58676835b 0xc4c0728137035a 0x6b42fd80e4835b)) (q (w 0x1e1c0a8874a81cb 0x6b6269877682a3 0xa9c30d867f05b5 0x24aa16dc84d100a) (w 0x194c2f78357043a 0x51c0b88a6901a2 0x1bfc04980a1183a 0x14ec2ad84e90cda))))) (q (q (q (q (w 0x243a050c2690972 0x1a2433686190de2 0x28440241718632 0x33c07287a305a2) (w 0x4aa189c2db026e 0xbe4095c205039e 0xb3416486190dfe 0x28429d855b06aa)) (q (w 0x20243df886504d2 0x1e8c16d84b90626 0x4dc06785150a92 0x8162fd81cf81ca) (w 0x186c33f85f30afd 0x13dc58342db8ff6 0x183c15b86d300f6 0x8e411d82c9042e))) (q (q (w 0xecc5a085ed0c3e 0xb6c3df85f3110e 0x19b430c86ff028e 0x186c29d855b0cfe) (w 0x152415387fb04d2 0x73c07281370a2a 0xbe62f981ce85b7 0x1e62102c20505b5)) (q (w 0x4aa16dc2d10142 0xc6430f82cd0592 0x1e9c3df88870142 0x186437f814705b6) (w 0x12e42a4853b0ab6 0x14543fd82f904d2 0x8140728137019e 0x2840b887a881cb)))) (q (q (q (w 0x17ec072412b8a76 0x17cc0df40e5839e 0x5c6072813709fa 0x73e27e857d037d) (w 0x13f4091853d14cd 0x8161d388508247 0x11f41bd89f31605 0x236413e84a5078e)) (q (w 0x73c1028557069a 0x13f406785d30756 0xb6e07282a7026e 0x14ec03a866d0a11) (w 0x6242988a5a85f3 0xbe627e82f91172 0xc4e27e81c914cd 0x262c0ddc1bb030d))) (q (q (w 0x29c14ec0cd053a 0xb6c0a080cf0ba6 0x4dc07285f30626 0x15dc0f84313854e) (w 0x32040be817b03d2 0x5c427e85f30626 0x5c6153813701ca 0xb440b8857105f1)) (q (w 0x4dc16d8005023a 0x5c62fa885101ca 0x18ec29b85b50b95 0x8ec0aa86370d16) (w 0x24dc385823d0472 0x11cc18c8a3d10d6 0x1fec28a84b908ea 0x20dc17c88450f6a))))))) (q (q (q (q (q (q (w 0x33c0e782d110a6 0x394426812305b6 0x21440b882a7026e 0x9f425287028247) (w 0x48c2ab834d11b2 0xb6c0a08171039e 0x33c07285d309fa 0xada067c137054e)) (q (w 0x185406740e589c2 0x4de1be89e08247 0x33e06785f90245 0x2204352823708d9) (w 0x344076801c8247 0x3440498036803b 0xde0a0813d0276 0x219a09dc92d10dd))) (q (q (w 0x8c439241558bf2 0x186451e867f1566 0x5c613480cf0a76 0x19fc153879102a9) (w 0x1b7a0aac84d147a 0x23840ff8b77003a 0x14ec33682a70036 0x1e44402855b0dfe)) (q (w 0x21342fc80cf02aa 0x1415383ae803b 0x760678155003a 0x14ac31e826b09dd) (w 0xc5c26b878483d3 0x1c40b889bb11be 0x14540c982d1054e 0x5c600e88050be2)))) (q (q (q (w 0x1c600e80710f45 0x18401b41938be2 0x5c40828193006f 0x742818122820b) (w 0x7640280cf020a 0xdc42685f900e1 0x5fa00ec805003a 0x9a43c8887703ae)) (q (w 0x76067801d100a 0x36b408a843d0851 0x9542a74037899a 0xe1402d80718126) (w 0x184038813c820b 0x1df2038c141019e 0x17e425d40d381a6 0x4144264123909a))) (q (q (w 0x33c29d866d0246 0x50415086d4820b 0xa9c470810502e3 0x21342fc812302aa) (w 0x1d9c0a78780820b 0x13e407b89a282ff 0x8e411d8bd30c7e 0x4d430f82f715ae)) (q (w 0x362443f83190552 0x12ec42e888110ee 0x18640a08805003a 0x5543c8853b0f76) (w 0x21342fc8105019e 0x9a41aa8684803b 0x2bfc29c40a18142 0x74411c876e820b))))) (q (q (q (q (w 0x64e2f9801c82ab 0xd744ce83230e09 0x156c36c8a3d0cfe 0x7fe1668d2a83e3) (w 0x2842118c5fb0039 0xac415a83230476 0x28f433f835d133a 0x1c212ac53b0cda)) (q (w 0x17dc25f40718c66 0x9a600e85fb003a 0x81600e85fb0409 0x7416dc01b0ac9) (w 0x19b42fd807085ef 0xbdc00e853b040a 0xb54069877a80e3 0x16e4359853b0cda))) (q (q (w 0xb5655484ea81a7 0xbde27c80f7102d 0x14c0ba860f0da6 0x4d411c823b15ae) (w 0x214c15483190c3e 0xb443fd81d70256 0x1c5c00d82690a2a 0x64c29d8619147a)) (q (w 0x814067884b00e2 0x2b5c31f82f68257 0x2845e982390476 0x361c1548319026a) (w 0x219444387a70f7e 0x1454425812b1012 0x14ec30c801b04d2 0x1c410280cf0326)))) (q (q (q (w 0x7600e85f70462 0xa5408440718fe2 0x5640d181dd05a6 0xce407a8067027a) (w 0x2a743d180710166 0xbfc03840a18036 0x11e41c640a18142 0x33e05981a303ba)) (q (w 0x1c2084c01d1781 0x2b32050c0a10066 0xb6c050412b80c2 0x42406780a10bee) (w 0x33e2fd801e8143 0x2cc15e8a1b01e9 0x11a43238b1081eb 0x31140b0880513de))) (q (q (w 0x284426813d1b76 0x12ec03880b300c6 0x27543d1413590fe 0x6c03881350282) (w 0x56600d8565026b 0x192c16e823911d1 0x17b45a08a450076 0x17cc01dc8530632)) (q (w 0x64e3da88510a92 0x2c620eec5fb0269 0x2a7c3b54205916e 0x55c18c88870e96) (w 0x5410f83cb1436 0x2842028a9d0be6 0x1fec06889c700c6 0x5640598b810bf6)))))) (q (q (q (q (q (w 0x186451e867f026a 0x4d2031c1090a76 0x7743fd421f8be6 0x87c2fd818483bb) (w 0x2cc5c080d103ba 0x4d40ac80a100c6 0x33c09a40638212 0x18e00e80631782)) (q (w 0x6c050c5650f45 0x1c42fb8062819f 0xda2031c0630066 0x1841494135858e) (w 0x616081884c82b3 0x37e40c80df104d 0xe0c03588311165 0x34da035c80701be))) (q (q (w 0x8dc13a40df80c2 0x368c52140df81be 0x62406f80930152 0x28ec08188770532) (w 0x424426828f1a0e 0x21bc03188250976 0x37e42685f910fe 0x1fc41788135068d)) (q (w 0x40e091884d003a 0x2fc209ac15b0255 0xb6424d865303a6 0x6c41db80d91616) (w 0x20fc43f8877123a 0xd1c42e8805104a 0x7409a85bf0f02 0x16e435f853b0d12)))) (q (q (q (w 0x40c0848063030a 0x17e442680df0246 0x36dc09140d9909a 0x24ba06fc84d00e2) (w 0x27bc40281038d4a 0x36606c884d01be 0x21fc0ac80a9017d 0x213425d8109026a)) (q (w 0x2fe42685f901b2 0x201442689ef0205 0x6c3d1884d1b6e 0x1c62738071017e) (w 0x6c3d1814114fd 0x2fe00e80711782 0x19fc163890f125d 0x21340068a3d0586))) (q (q (w 0x1b544f780a9175a 0x20140a080bf02e2 0x1c45e0801b0f46 0x17cc00dc4e7003a) (w 0x2fe2fd801a80e3 0x33e00d85f7019d 0x16469b81a30211 0x16600d80cf00b6)) (q (w 0x178a02dc01d0fd1 0x291416e823f15be 0x247407e84b70b56 0x1de442989cf0e7a) (w 0x1c5c3fd87b510a2 0x135c3b98a3d0cfe 0xc642d5820281b3 0x1fec42888530eba))))) (q (q (q (q (w 0x36606c805b051e 0x2144429881f0eb9 0x3f633f80df8ff6 0x1642a4807101b1) (w 0x1c2428d4059819e 0x2dcc17e8afb081e 0x212c18c8a450706 0x2144424885312d2)) (q (w 0x341c3fd87b51036 0x1c5c33f805b051e 0x176437688c5147a 0x16602c807100c6) (w 0x214202dc2d90d91 0x19fc3fd87b50076 0x15242f98a3d0e2e 0x191a01dc0590036))) (q (q (w 0xfcc3bc89cf00b6 0x16e3da87fb0bb6 0x14cc5ed842f0d25 0x1a9418c85e50b26) (w 0x16c42981650b56 0x75c2aa83b1076a 0x21244b4884b18f2 0x21143da881b10a2)) (q (w 0x1c5c385867f0ff6 0x176437688c5147a 0xec031855b0dfe 0x212a01dc0cf00b2) (w 0x20dc0c9896912be 0x19fc00d87fb1036 0x17643768a3d0e2e 0x158c5d6405b80c6)))) (q (q (q (w 0x16401d805a81b3 0xee067810911c6 0x16651e867f03c5 0xee00d85fb0075) (w 0x33c00e812b1781 0x504250405b8282 0x50405480d88207 0x19da06cc01d1782)) (q (w 0x33c06c814114fe 0x2fc00e803b1782 0x37a01dc01b0bee 0x28f433f80ed1906) (w 0x2fe03880cf0212 0x27fc11b82c70711 0x1c43b981090d4e 0x5743ae40d9817e))) (q (q (w 0x1de439e842b01bf 0x1a9c11e88510ff6 0x19fc038877301b2 0x2fe05f80cf147a) (w 0x55c02c82c71535 0x1fec07a80fd09ae 0x42451e80bf00e2 0x3d40674059819e)) (q (w 0x1d7412e8b8a80e3 0xc5c21582c70ca6 0x1643bc89cf08a2 0x28f433f88510ff6) (w 0x17ec05f80cf0212 0x40c06740598036 0x57448c40bf80b2 0x33c05f80d99502))))))))) (q (q (q (q (q (q (q (q (w 0x2fe00d85fb00b2 0x13cc2c685310871 0x1a841d8827d1a3e 0x6c2b785751092) (w 0x206c2ec88c50972 0x61c007820500c6 0x2eb40208a5f001a 0x1c433b80a907ca)) (q (w 0xec06780bf0282 0x16402d801d1782 0x6c2fb801b0bf6 0x125a00ec2ef0037) (w 0x4b201dc01b03ce 0x6c0f383c900ca 0xf6419085ba80b3 0x6a02dc32509a2))) (q (q (w 0x4bc256406394ca 0x13d443a407190de 0x33e13c801a817f 0x6a076c32d0035) (w 0x79c00d40f583ca 0x3be077801a81fb 0x6a078c0f10035 0x3ac00d4103860e)) (q (w 0x426184801a81d7 0x6a091c30d0035 0xcd400d412b8616 0x4be187801a825b) (w 0x9ca09ac01d03bd 0x741374159803a 0x5c613d801a82cb 0x6a0c2cc4b0035)))) (q (q (q (w 0xcc400d41938602 0x74e182801a8363 0x6a0ebc8d70035 0x9dc00d41dd91da) (w 0x78e144801a83bf 0x6a0edc01d03b5 0xbec00d41e5929e 0x80e00e8aee83cf)) (q (w 0x6a102c31b0035 0x31d400d4117822e 0x8c64cd801a843f 0x6a11fcc310035) (w 0x269400d42699456 0x9ce00e8a5884df 0x6a13ac9f90035 0x282c00d4277940e))) (q (q (w 0x9ee2e8801a84f3 0xcaa13ec3870035 0x744064289803a 0x3a600e80e8851f) (w 0x6a109c2130035 0x28b400d42939802 0xb4e67a801a8553 0x6a16cc3a50035)) (q (w 0xeb400d42db99ca 0x226044801a85bb 0x6a177ca250035 0xf5c00d42f187aa) (w 0x406080801a85ef 0x6a17cca190035 0x46c00d40d781ae 0x436086801a8237))))) (q (q (q (q (w 0x6a17dc4650035 0xfa400d42fd865e 0xc06208801a85ff 0x6a100c2010035) (w 0x298c00d43058ea2 0xc26223801a860f 0x6a115c22b0035 0x2a0c00d430b8882)) (q (w 0xc3e233801a861b 0x2bf2189c43b0035 0x103400d4315803a 0x95e12b801a862f) (w 0x6a18cc4430035 0xf400d41fd83fa 0xc6e240801a807b 0x6a190c4890035))) (q (q (w 0x2f7400d422d845a 0xcae519801a864b 0x6a196c4350035 0x217c00d432f894e) (w 0xcd6529801a8663 0x6a0ccc1990035 0x4cc00d41438286 0xd1e457801a8267)) (q (w 0x6a1a5c9490035 0x94400d434d885a 0x1b6036801a84a3 0x6a1aac9470035) (w 0x741a1420b8416 0x2de05b801a8687 0x7da00dc0ab0035 0x7405d40ab803a)))) (q (q (q (w 0x7de00e83a08177 0x63a0d7c01d035d 0x74304418f803a 0x9e00e802686af) (w 0x61a00ec01d04a9 0x2c942cc425584da 0x9b604e807d00fe 0x45e192811704a9)) (q (w 0x238433e80a30175 0x2174437887f1102 0x14ec31a87f10f76 0x198c081828c8177) (w 0xd7e124845a84ab 0x45a1b3ca3b13c1 0x3bc114436980ca 0xe2616884e8870f))) (q (q (w 0x125a1c6c5b30079 0x92c20e43a1839a 0x1fd465285928497 0xc4428643a5964a) (w 0x14321d4c12b074f 0xeb642685f3129a 0xd042f08b7900b5 0x24fc4b4850d0ef2)) (q (w 0x214442487b51096 0x176433f88c50fd2 0x7341d480ef147a 0x295c1bd405b81fa) (w 0x1e621d7c06516fe 0x14ec31a87e90cfa 0x198c68383a901a2 0x16e07e84ff00b6)))))) (q (q (q (q (q (w 0x32c46f83e11649 0x2418f8361087e 0x1634202823706fa 0x73451e867f0702) (w 0x1c7c683806501fa 0x5f42a2829703ca 0x2dfc2f985830762 0xf0c07e827f0326)) (q (w 0x16c08180650806 0x21ca004c84d065e 0x369443a40cb9322 0x16642f980cb0b56) (w 0x102c2ad89eb0dfe 0x3f44268009079a 0x2602d810304ba 0x212440d85130e79))) (q (q (w 0x102c68387e90f32 0xd7c12583cd04aa 0x40c0c9800905b2 0x213407e84ff00b6) (w 0x16e17e89d28013 0x2403180ef0759 0xc440f582fe83cb 0xaaa0f5c109025e)) (q (w 0x7940f580cf08ae 0x3fa004c84d0012 0x3f407fc78b00ae 0xe0c10441e5909a) (w 0x28c126881b079a 0x1e2c42480ef083e 0x12e45e081e50e6e 0x2630a884d0012)))) (q (q (q (w 0x8fc18d81a30575 0x9a4084805b067a 0xe3c08082ab0226 0xe34004405b81fa) (w 0x5c413b861c83cb 0x190a0f5c5f70be6 0x17cc20588530b56 0x212c42484f5079a)) (q (w 0x17dc0f281eb10a2 0x24426805b09fe 0x68c1b782c480b7 0x2402d82ab0206) (w 0x1e6414887788013 0x2411b83f910a6 0x11ea004c05b01de 0x27f202dc0650c02))) (q (q (w 0x5600a8c1b14e6 0x1fc20d1c8e106b9 0x97409541e59566 0x19c411b805a83d7) (w 0x1fc400d87ca8413 0x36bc412423f8f46 0x92e43b886f107e 0x341c02080150469)) (q (w 0x14ec31a84270252 0x1e3200ac5b90d7e 0x104c41f42558ce2 0xa4607e806284ef) (w 0x43214bc50103cd 0x43649f853b0d12 0x3f407f884d0bee 0x82442840ff909a))))) (q (q (q (q (w 0x21342fb82098fd2 0x936426824d0f16 0x214c191818f0419 0x36bc0fb80a30be6) (w 0x19c436781f903b6 0x1cfc31a866d0dda 0x32ec29d85d9127e 0x206c42588510a1a)) (q (w 0x212442287b5106e 0x213400487e90f32 0x21342fb80ff049a 0x21140478850831f) (w 0x2314090859d0bee 0x16e42ec86a10d7e 0x1e2c40d841f076e 0x12e44258849106e))) (q (q (w 0x213407f824d031e 0x3fe1c6808f8012 0x486004850103ce 0x484177806d01e5) (w 0x486047800901fa 0x12e439f86cf0155 0x25a465d881b00aa 0x1ed441b884b10a2)) (q (w 0x1bb43cc8849108a 0x3fc29d85d90c6a 0x7f2055c0090242 0x13fc0558171066e) (w 0x2604780090242 0x242fb80d7011d 0x23e07882908013 0x2ae07883bf0671)))) (q (q (q (w 0x23c0788a510012 0xa12047c0090332 0x19e14b8067061e 0xe0c69284130d71) (w 0x20dc42580ff9036 0x1ac437f87e91092 0x19c68382090ab6 0x4860048199011e)) (q (w 0x1bfc42480ff106d 0x2f0405a855b0d62 0x19c090884b0282 0x240cc8d07011e) (w 0x3fe11b831e811f 0x3c419c836f0836 0x1841aa41218012 0x106c3ae418f8126))) (q (q (w 0x341c2ad86b10efa 0x21443f480090332 0x484424881b0706 0x2407881991a0e) (w 0x76e0a081d48243 0x48600480f10242 0xce427f81031441 0x11dc14281990026)) (q (w 0x240478121021a 0x1cf43be80de811f 0xe0c2dc80690d66 0x2144425881b127e) (w 0x341c3f48849106e 0x23c09080090332 0xa8448c4069821a 0x24034814105b6))))))) (q (q (q (q (q (q (w 0x1a418c800880d3 0x3c40ea40098c2a 0x23e10382aa80d3 0x17ec38f807110ed) (w 0x1640328063039a 0x26c405f40598012 0xc44095825d038e 0x19fc43b887f03ca)) (q (w 0x17ec2ad86ff147a 0xf3420585f5017f 0x16403181cd01fa 0x108c25440598012) (w 0x241d780df897a 0x242128b00821b 0xc5c2cf83308243 0x8bc103845704ae))) (q (q (w 0xbc419285f5001a 0x2407e820b05ee 0x75658685a2838f 0x17d42fd80bb0f45) (w 0x2402c81211a0e 0x48647d87f080b3 0x14042fa85fb062d 0x7e62fa800883ef)) (q (w 0x21fc104c6711779 0x17ec004805b046e 0x734125420b8012 0x9360fb85d90dda) (w 0x1e843c98daf0f2d 0x17ec12642578f3e 0x16600480590416 0x8b40f283110245)))) (q (q (q (w 0x17ec02c8a3d0cfe 0x185c09040598012 0x1e9a090cd070b72 0x64c0ea41e584aa) (w 0x82e02c801a83ab 0x16410580bb1a0d 0x2ef202cc7a303f2 0x16e430b8d0711f6)) (q (w 0x242fd80588177 0x16e430b824280b3 0x17ec02c87a30fe2 0x5a404841f98012) (w 0x204424287450032 0x185c308888d0126 0x1e8c33e8d070b72 0x16e430b87f1104a))) (q (q (w 0x2407785fb0033 0x2460fc805901a2 0x17ec2ec86ed0495 0x73407e81f90122) (w 0x5a624b80918012 0x5a406880190011 0x242fd805901de 0x7de0fb80088033)) (q (w 0x16406882970029 0x1e8c00c81690122 0x61a00ac0090bf6 0x81200cc2450492) (w 0x1db2048c003000e 0x1e9c3ea87a90bc2 0x18440518bbc82d3 0x17ec11f41f99a0e))))) (q (q (q (q (w 0x16e430b80150012 0xf1200ac05901a2 0x7dc0e3805981de 0xe245e0420b802a) (w 0x28c3d1423f84ba 0xc8417b85fb047e 0x545e084b90012 0x3141248152847f)) (q (w 0x41c0d8827d193e 0x2d52083c14101da 0x424067801908ae 0xc6c04882ab020e) (w 0x8fc01d81e7078a 0x5407e820b03ee 0xe8400280708033 0x101201dc5fb10ee))) (q (q (w 0x1acc22e837d00ca 0x20fc2dc80a30826 0x17ec5e084b90f46 0x5400c803b00e3) (w 0x149c129403b8012 0x99c2518a768123 0x3bc21880c9091e 0xec038800914ae)) (q (w 0x220a01dc009002a 0x2c408a85a10892 0x9240098a8902a6 0x61c20286cd0382) (w 0x33c0c9806500b6 0x4340c283c51442 0x13fc002814106d2 0x2400a85f50032)))) (q (q (q (w 0x40c24b40658076 0x1941e280ef1442 0x13fc00a80050076 0x14528403b8032) (w 0x19600c803b002a 0x20fc6d7836510e9 0x17d42fd8877104a 0x5425c800904ae)) (q (w 0x6401d85d90dda 0x974048407180ca 0x1c40e6822d025e 0x545e084b900ca) (w 0x156c37f853b0cda 0x51420f40658032 0x1c607782290192 0x287413b80a306cd))) (q (q (w 0x19406885fb00e2 0x12e400485b90d7e 0x6401d80151782 0x11bc230844480cb) (w 0x130c198840b09e2 0xf1425c81410012 0x61a01dc0150076 0x8b2038c18506be)) (q (w 0x2a5403b807105a2 0x1e8c510825d019e 0x17ec01d853b0cda 0x2f0425c80050012) (w 0x19400c84ff002a 0x97408180e48077 0x28c49280411442 0x3bc29d866d0f46)))))) (q (q (q (q (q (w 0xec06883c50bf6 0x2f0400c84ff00ca 0x2400a80050972 0x2fa00ac0090bf2) (w 0x18c1e681cd0816 0x3c40fb85f50156 0x16a00cc0150012 0xee05a815f01fe)) (q (w 0x261202dc7030029 0x26244c78229096a 0x70a032c0d101d6 0x57c0ad85e90bc2) (w 0x20fc032805b1102 0x19fc38586bf0076 0x17d443b8a3d0b72 0x2400c80670bf6))) (q (q (w 0x6600a81991a0e 0x278434485e118f9 0x102c0c782290a76 0x1a4441815b0bd2) (w 0x71c06f84ff0bea 0x341c00480f1021a 0xee00c80150332 0x96c13182c10211)) (q (w 0x8140c4811b01fa 0xe146228bc50bf6 0x2f0415580610636 0x19600a800901fa) (w 0x19e00a85110011 0x341c39885cf0565 0x2f143f8853b0cda 0x2462e78ac280d3)))) (q (q (q (w 0x640cc806700d1 0x5403284ff0076 0x16a00cc0090bf6 0x12ca01dc0190282) (w 0x2f14048405b8636 0x12cc049806b09fe 0x16c2dc86b31782 0x3c400c8141016a)) (q (w 0x66468380670076 0x35c00485f9002a 0x2782004c0090bf6 0x20dc3f484130146) (w 0x2200ac8f11a0e 0x6fc00440198666 0x6c683403b8a06 0x14ec34481a280b7))) (q (q (w 0x2d52032c12b0622 0x1941e280ed00e2 0xea032c12f0256 0x276c3f4403b81fa) (w 0xe640dc836e80cf 0x1c846a84069913a 0x11c0928a95104a 0x7e429d81210cda)) (q (w 0x11e683884d0f46 0x1e8c03b80a309d1 0x1a468380471782 0x33c16c833300e2) (w 0x97400481930076 0x1a6031804780ca 0x48a035c1a7045d 0x17f2047c047011e))))) (q (q (q (q (w 0xa7c11b87910412 0x194067808f030e 0x240238069105a 0xa7c00781b8811f) (w 0x23c1e281b1030e 0x1a40678123022e 0x11e0048065008e 0x28c24e83f113c1)) (q (w 0x89a032c7a71052 0x1f8c3f3877101aa 0x1a63c687ef0fea 0x11c047c50306f1) (w 0x18e03180fd0012 0x77c2c581370481 0x1fa4051867b0082 0x4ac188844f0bf6))) (q (q (w 0x3c13840919a0e 0x1943f940ab8336 0x108c68381d50122 0x17cc1e6828d0816) (w 0x3f400c80470012 0x61a032c0630256 0xc0c42840918156 0x3b4048406980d2)) (q (w 0x4ac188806500d2 0x11c00485f30bf6 0x19600c818501fa 0x240c980ab05b1) (w 0x1e2c076807080d3 0x1a40958065078a 0x18e02380630bf6 0x18c192845700d5)))) (q (q (q (w 0x23a023c009008e 0xee004803b01fa 0x24c0948041002d 0x1e8c2dc86110c2e) (w 0x69c1e083990392 0x5e004804701a2 0x341c3f8845f0f45 0x5e02380d1002e)) (q (w 0x2a341e0858b03bd 0x2b4c3cc406386f2 0x12c40318d0700cb 0x6402380d1034e) (w 0x2401d80170bf6 0xa9416388b880c7 0x2ba44168adb0b36 0x162c1de81df08de))) (q (q (w 0xf040c385310a7a 0x74c0c283790156 0x5c2fd80470206 0x11c07980090076) (w 0x12c4032406380c6 0x6402380d1034e 0x341c00480170bf6 0x189c649406380c6)) (q (w 0x212c41b881b00cb 0x562034c0050bea 0x197c159835b0646 0x324c000845510f6) (w 0x13441f84150e72 0x77c2798237104a 0x185c00281cd1442 0x1a242dc86bf0d66)))))))) (q (q (q (q (q (q (w 0x1764376853b0cda 0x12e405189250082 0x1e8c06880fd0206 0x642ec86ed00d2) (w 0x1645e08103039a 0x3f401d8063008e 0x17ec258878a8003 0x2403181a70002)) (q (w 0x662c582408003 0xaac0d38235001e 0xbac3d580cc8077 0x54c14a81b90a5a) (w 0x15c005800f0006 0x50415581a7046a 0x2e0008009002e 0x4005803b0011))) (q (q (w 0xc4a005c0d70003 0x140c294816b0026 0x40d280fd030a 0x9f41b1400f8012) (w 0x8bc18081130812 0x400581a5001e 0x641b7400f8012 0x2c00781d70456)) (q (w 0x60048001034a 0x600085f709ce 0x4fc0ef80130371 0x6140c38061037e) (w 0x782005c0010012 0x12ba007c8531276 0x2e00080090016 0x28f433f81db0345)))) (q (q (q (w 0x5f40a182d90622 0x2e00080090016 0x40048185095d 0x21346228682802f) (w 0x6e400984b30282 0x1840ef8237030e 0x12bc51e867f037e 0x4e0008009002e)) (q (w 0x26740a78c930ec9 0x5745e28825107e 0x17643768013052a 0x7340ef84f3046e) (w 0x12bc0308333037e 0x3ac0a182510452 0x4004800b01e2 0x5041e98a808017))) (q (q (w 0x2e273800a8027 0x4cc0c0817b0955 0x2c00081990012 0x240c28090802f) (w 0x2400084af0016 0xb642fd83a68033 0x5c2fb801902fa 0xb6407680130016)) (q (w 0x2c00080170bf6 0x59a009c01902fa 0x3ac2fd89770666 0x73c00980d101e2) (w 0x2c00b85f30bee 0x418c80010012 0x83c47088888003 0x7bc02740098f46))))) (q (q (q (q (w 0x2f02009c7a30017 0x247c00984b90012 0x4a200bc0010ab6 0x2200cc49d035e) (w 0x2f042ad8009923e 0x11e5e682728077 0x13613082c90561 0x2f6c353832704e5)) (q (w 0x1cfc3028aaf0c9a 0x22ec41f8ac70762 0x1044c3804b153a 0x1eec44085490032) (w 0x1764493885d0f46 0x5540ff81f080af 0x212a02cc13b10ee 0x139c00b40618bf2))) (q (q (w 0xde0968036802f 0x2f6c486826b155d 0x18e3dc887910b2 0xec413284070f61) (w 0x23f4268837d0a0e 0x14403184f50532 0x249c2c3876f0082 0x156c48f804d0bb2)) (q (w 0x23f4283852a80c7 0x1c7400c826d0476 0x1bfc2dc8617093a 0x5cc2ad891f009a) (w 0x219406585b680d3 0x2674353867103ea 0x18c0b980690432 0x156c37f85d9118a)))) (q (q (q (w 0x87410b802080c7 0x1ae2f9801680d3 0xad40258ab717a5 0xb443388019009a) (w 0x185c44387c110d2 0x6442ad891f0b72 0x185c1f6801880e3 0x662ec89270b72)) (q (w 0x148428381770051 0x274046837d0a3e 0x6442ec88c50126 0x6416882b50082) (w 0x156c48f81910a92 0x2adc15a408d8002 0x1ec4026867117a6 0x156c48f8d79103a))) (q (q (w 0x2222047c04b00a2 0x23c0468d0705a2 0x1c40c8855b123e 0x42a4801900d6) (w 0x302c5ed80a4811b 0xdf439f8521155e 0x210420184050762 0x20a402681ab1396)) (q (w 0x23443287bf1922 0x6402080510096 0x1ac000819100e2 0x5c28083050a92) (w 0x156c48f85d9118a 0x2461d182d4811b 0x2acc0d584e50b96 0x21d466085ab05a2)))))) (q (q (q (q (w 0x2343db885510e6 0x1ac51e867f0e16 0x2362808017060a 0x2acc2e580910b99) (w 0x246168867f0e16 0xc4448f81eb1219 0x1f540c889ff0ab6 0x4046879f0f4e)) (q (w 0x29744f68d78811b 0x269c01785cb0fce 0x1eb40c685170a32 0x4d2017c7f30fd6) (w 0x102c0178225005a 0x19740b289eb0b2a 0x8e45ed8bd30c8a 0x1274094802100f6))) (q (q (w 0x14ec3f587ad0a92 0x1c2c2dc869f0c2e 0x1bfc2ec8927147a 0xec439f40218ab6) (w 0xa44e587e70806 0x291401080411202 0x1fcc6528a3d0cfe 0x1fac3f6878d0fea)) (q (w 0x1ac000808d0f5a 0x98416582b08043 0x74436d8196805f 0xa645bc826503b2) (w 0x1f04434887b09ea 0x64401785d9118a 0x5e2046c55b123e 0x36143058b790a0e)))) (q (q (w 0x9b40ec81d109ea 0x12741f685870032 0x1bfc2ec88c5124e 0x156c48f8191005e) (w 0x7643068d28814b 0x1c742c3826d036a 0x14742ad86ff093a 0x2ae2ec88c50322)) (q (w 0xa4058c5070b95 0x28f4385826d05a2 0x2942d5855b0dfe 0xb4415a82b102ea) (w 0x6442ad891f011a 0x11b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(2,1761313),(4,8539508533940874295991799072088111),(5,74962256289190362424279071),(7,9298276029017135218803),(9,74962256289190369873485856),(10,554663031953158169180471451679),(11,131956831862942),(12,32040334496790677473714190),(13,16107888754),(14,20771499876439061652454516574141038624),(15,123159195344929),(16,5030619483044028447286933410701344),(17,127558852731063),(19,1072090532207275337998464704534),(20,2535600812170845502468571661484047),(23,11437526324480443850790),(24,1053969320827609203),(25,16711803063),(26,846818997028947997464743002134),(27,76472638728387871808634995),(28,6774587278111732264380130509602830),(29,74962256289190369873813551),(30,14362992823),(31,1666451723256750181),(33,7933032308978427805810),(35,50180507023902286943013824543859195938),(36,1080977169930641423),(38,1396179110094872614),(39,74962256289203565623631904),(41,208915598712892),(42,2454456319384417372527687511588895),(43,3189349607897342214611767251400514191109701664),(44,17979470804371517922789771790557874756436882493188835262087200),(45,16107061334),(46,1013423726283374737),(47,8523382169133892862102),(48,16712024170),(49,2765610947132231852360316894807796113083727903),(50,7342772083063132023010849930731562),(51,93700901614100698905329695),(52,130869909533791174676185119),(53,139103657443486),(54,100616723734642),(55,103371459598258596007370779),(56,41875712211850445881996934708673642527),(57,68009715026031669142495374),(58,66528238829624),(59,9150404802563201769505),(60,3568508561317665567574710873074544053856681994),(67,10551893420373096783894),(68,120960977551517),(69,118208171581585),(70,343043510440587535548797374956153709264927),(71,337594339298160581452152630247813785313295),(72,68457777383740176032766089021243015200),(74,130872971697813208642543630),(80,1294366),(85,175120599280908616265827919030780721659933541724839950),(88,1693419988130242616),(91,1058445979601313907),(93,8301998703547261378574),(94,563016481593196636),(96,5030607102133806601611902011580447),(99,409845160357314579),(101,9150639029324633497699),(103,12148170866),(105,8522940745993075220505),(108,123155973898273),(109,15101182030),(113,8523382168583398432918),(115,127008761233577),(116,3320567071050024763402),(117,10671595675),(118,12685058205),(119,14698127515),(120,14698143899),(122,15772000427),(123,58830448975883),(125,7708172341678216737237175869120541),(128,986388935117963421),(129,12013887643),(130,297137347420929252496962289698),(133,195611453197918226425913270294),(135,247615512838154373681889140763),(136,3689560502618242146321),(140,1040418382992457758),(142,74962071826276326110314610),(147,596758131408097923638817374322),(148,1288047087694594062),(149,12617924762),(151,11946770586),(152,85772108693537),(154,1342130966025822218),(156,1042420474522404676952757035030),(157,1080992568865349731),(163,203417369485362),(166,9150643533480057020530),(168,1134992877669023777),(169,86871620321313),(174,10671562897),(178,1378131176279400466),(180,792357796619683900137452863518),(182,96722773211589328304013344),(183,193140409412957761349448032266),(184,12282388594),(191,131951865561121),(193,123155973873680),(195,12081004712),(198,255045873156951779398740230154),(202,1324114369164148775),(206,118211594543287),(208,8302021233648617103513),(214,981870490338148385),(217,3408030),(221,101716906573991),(226,123708950913169),(229,8892371075658583056529),(235,100616455241842),(238,12349530226),(241,1139539360531824687),(242,9150404802556759113758),(244,276878198151856822903196080689049770873468726335045666),(245,12617728051),(246,1117015866782974041),(247,74962256185607570994757663),(253,594280739692353545167113216047),(254,1017933376915955826),(256,100615649935474),(257,168229104672791),(262,20771499893780801447213710688114696218),(263,1080990366620311591),(264,1013423726350508177),(265,1085496714423672977),(266,8855473083354196598806),(271,120960977617053),(272,1360113478899417102),(273,1360113478899384334),(274,1360112928808026126),(276,1277980),(277,13356163186),(280,12416622746),(281,164379270201354),(291,5111781309109910651151394085429335),(295,127243907144467899847467039),(298,6715326478095076294686),(300,16913473660),(303,391843957598060575),(306,20605366676720917908702815054700265506),(308,100617327837352),(310,916146359717950851494646571027),(311,134155586691186),(314,134154512949362),(316,1058449278807416946),(317,1135031363327942770),(319,100067639189619),(320,5030631863352923613366808732680307),(324,307039355139001662269479469084),(325,1053969320290738291),(327,8043185755498802724874),(329,851272699154243614),(332,517972787932479526),(333,8523382169683648700569),(334,614083548195174838264646516872),(337,9150548930945954291766),(340,1135043460707311730),(346,1396146674501730326),(347,1396146124410372118),(348,120410953392282),(350,87421510402193),(361,15100797085),(362,309516747887696143326615240738),(363,1135043455740772409),(365,10738720925),(366,128654807089199),(369,1135000575055970365),(371,517963990832963606),(374,1117001568769474638),(377,16175120486),(378,26297162157928485549760538),(380,12684951709),(381,12281856078),(386,132506923581613),(387,100617461899414),(388,12282093682),(389,8633923003842873409583),(390,100616924930162),(394,1992482575181083197450),(398,1974396),(402,12148097178),(405,1139539910623338610),(406,66497856874319423049252979),(408,123709756686493),(410,113810125070481),(413,833266547921584281),(415,4612167953621134778447),(416,517973337956999210),(417,34457595844717575797997599),(418,1072086298937728802744458010638),(419,1058466873409642653),(420,9150666051479267631254),(421,123705729720470),(422,93697433009155169958764575),(423,247616118444883924500303011850),(424,14206428078128464511811598),(427,282280554353289553171869614098),(432,175925618933792),(434,37783175096029308653264927),(437,1080950781651574799),(440,30225064149929771279728650),(442,14430052505),(443,118208171557009),(445,14228750536),(451,14698111004),(453,9298276030116714438770),(456,8080367521303252688919),(461,127243907139973097386860582),(466,7505115550092952816780514607906870),(469,253),(476,12765556771658379026443),(479,1695895),(482,10604478497),(486,1053962723422486682),(488,68006320514335243818508319),(493,128654740119599),(494,199018786078797),(497,6126015639875505131857889691025419),(498,824258247879999602),(499,9298276019114752237646),(501,963870386419859479),(502,166029410197518),(507,986406526230118514),(508,2072800),(509,1504245711217672206),(511,1085494517682126881),(512,113812741644303),(522,856757880895007686586643243027),(524,12470404365078758055954),(528,118211795902578),(530,120410953375858),(532,117661972979827),(551,9150404802557564420126),(553,1080943079433035808),(554,1117021357562339383),(556,1540279456911474710),(558,1540278906820018198),(561,7859263348731836309649),(564,1080943079164600352),(575,968391028141899890),(577,11437499269896189689875),(584,127007485706326),(585,9150670547381374222488),(588,1558296054712647754),(589,1558295504352788506),(590,17594266599438),(591,14508844000472858901004302),(598,986405979695562867),(604,704545),(611,121510733349021),(612,16644964576),(616,58830449360938),(618,2066251526631850164238),(621,68722698223645),(623,93694961001327506592374815),(625,206724829847640),(626,563016481593032760),(627,2040048),(628,30790016974870),(635,194620672491619),(636,194621209362531),(637,194621209395299),(638,129208120270962),(639,15705358563),(640,15436898419),(641,15705333875),(647,1116979579208007713),(661,32342455257719094366240786),(665,113652235457531251960594505),(669,432),(672,12349530255),(674,1117020816129196200),(681,131951999778849),(683,1058472921126355058),(685,420),(686,927828394858102817),(690,16174530590),(695,1058472919313989746),(696,1117015867252736089),(697,1085496717511073962),(701,416),(707,463901001343385614),(722,134154512908402),(726,549957784193497929607120731413282958934050),(727,170160293181962034983775773326484263157778),(732,428),(734,287),(736,8523219964218478682138),(737,1135043461982617780),(745,1058472916629209118),(748,424),(752,1441220603993653277),(757,63140865400600210235863960776782348316),(767,213857293451274),(773,222653386473482),(774,224852409729034),(776,17594266632214),(777,2028456387322359838346022978994186),(778,2040032),(779,3514655),(786,3547417),(788,119311374639219),(789,3383583),(792,86743637538542289527496718),(794,3547423),(800,3186983),(801,63779392733266),(802,3186987),(805,563016481593065532),(808,16174481432),(810,16644972664),(812,3547439),(814,3186995),(819,247723820377620494),(822,3547447),(823,53801811172330366824841242),(824,66524144861216),(828,13208332681418425950255),(830,10551929453568162258970),(836,3547457),(838,96723215973965194959642656),(840,3318099),(846,3481935),(847,3514703),(848,463918595677175822),(851,4026925088),(854,25841274978329),(856,3449175),(857,3514711),(863,3514715),(869,10551893420373029634070),(871,10551947481160811274251),(875,1035951071811723303),(876,3449191),(878,311),(880,100617260548239),(883,16913408124),(886,3481963),(893,1013430327111262322),(894,9298275992726473170974),(895,3449203),(897,10738720922),(902,3449209),(903,1058469622188712090),(904,16174923854),(906,10671570977),(908,26391433527334),(910,463901001410535438),(911,14430101646),(915,4243215057748501389391),(918,702640715096104976),(920,1080963976328306711),(923,123155906789409),(931,87971601793177),(954,32989040082969),(961,981902930159517811),(965,123155906691105),(968,2072816),(974,1121496924475826326),(993,14508844018487257410519054),(995,96723363809133159824875552),(1004,2351151),(1008,4464503917491354017814),(1031,247724370401951767),(1032,1013393482733314071),(1033,1058472920455176306),(1034,26599578134303431016497166),(1047,10469253151),(1052,355810211233259546),(1086,1017933926604423282),(1090,118761685852343),(1092,11437373169657520111647),(1093,127008090284185),(1099,2941215),(1100,131951596347447),(1103,14497276111),(1106,1058473471284658290),(1110,3383599),(1116,66527433523256),(1118,30789479956497),(1122,3481959),(1124,9150666024530091565088),(1125,127008761307334),(1129,16175022170),(1133,644071375254192175),(1135,1116992773749678110),(1136,136355549462585),(1141,6714970653592272502815),(1148,355810211233259542),(1149,10551929453568162258958),(1150,517972787999858726),(1152,7600878300365559554063),(1153,129208120172658),(1157,30224916589484681816432654),(1158,1396182408629731366),(1160,409870999954382877),(1161,118761685901495),(1164,123155772538913),(1167,3449143),(1168,12684034080),(1170,247715023680618510),(1171,3481903),(1176,1058472920589369458),(1177,1013430327178428573),(1179,4026990640),(1181,123155772317757),(1183,136354475720761),(1185,1058466323519627468),(1190,138553498763325),(1192,3416411),(1193,127008023109774),(1196,8486484121853924925523),(1197,9298275974030614200352),(1200,391221394537554136215129939994),(1202,8633787858466026315806),(1206,116560246309013),(1208,9297807598024261525520),(1209,129208187412594),(1211,1135030266030686301),(1213,1008919576832237583),(1214,15503843473),(1216,2064508),(1219,1080977170870165519),(1228,1135039055613829235),(1230,3758489632),(1231,10551749296938616569873),(1235,1824007879146070043),(1240,13651153631026661179442),(1243,1116978479159509025),(1245,136349642858551),(1249,981902930159788147),(1253,129207314800782),(1254,103367400792108542871592982),(1256,132503366205497),(1262,113648325211661136739237944),(1264,47834259308566),(1265,3416427),(1269,63779392602162),(1271,131951059410991),(1279,4026990624),(1280,66498484090639526938230929),(1282,199018785882147),(1284,123709622509772),(1286,8523382164185217736858),(1296,1017933376915914866),(1303,1666447868322136114),(1304,129207314800838),(1306,120410617782426),(1309,1080990368231252039),(1310,413),(1311,93696215596118192817561625),(1314,1441220608355901472),(1318,1040449725517127830),(1320,8634062632476034154611),(1326,12322780866295170981919),(1327,12282306713),(1335,123155906756641),(1336,8265069112385788436502),(1340,249),(1342,1053962174002225353),(1343,100616052662417),(1344,123155772473377),(1346,3506223),(1352,98410049232918),(1358,15772377295),(1361,1008906382290845743),(1363,1040451924875927666),(1366,1116979579207491614),(1367,14942074387581001416719),(1368,127008023109791),(1369,1441218405239021600),(1370,139098825359393),(1371,14351814606019314769930),(1372,60150102410084754279964678472482504744),(1375,15100788766),(1380,2028466291749552967052931537059858),(1381,53199119357155449502834830),(1390,1558295504352813130),(1391,32947139636544433371283490),(1392,1085494518957662409),(1397,972895730301067417),(1398,32342566095827116572925966),(1400,87971601793169),(1401,981863889644036127),(1402,1085496717980950733),(1409,127008761258150),(1410,9150296712869919252510),(1414,1135043461982617789),(1421,1612345298024603689),(1424,132501755527201),(1425,8744743097464490475634),(1426,8634112154473641828406),(1427,1837534625711849512),(1434,12618090908207934595091),(1435,1085496717980852429),(1437,127008090284215),(1450,131951999713313),(1452,13097638680886774136866),(1453,129206509478086),(1454,932332544577454225),(1456,136901479940249),(1462,13651153627726985224245),(1464,1058472920723677391),(1466,127008761372879),(1468,13208413748962376736809),(1473,13893156879),(1479,1630397080533745738),(1485,14430101649),(1487,13893181585),(1494,824246703410585742),(1502,15100985398),(1504,1490998),(1505,16980033590),(1506,136351656902713),(1507,12214796342),(1513,14315123789751940145186),(1517,14905419600110645796898),(1522,16174727222),(1540,16979836958),(1541,3652689537967054798858),(1542,118211393175697),(1545,109411771653782901061181479),(1551,74962256293718162583183510),(1555,37783396502000237560561704),(1570,1013397337601654926),(1601,824246153520562329),(1615,124806650757288),(1618,9150404784419448447030),(1627,8486430115490425069607),(1629,1008926177123721291),(1633,9150620988537844391975),(1640,23878056036510077672480790),(1644,1035914785915191329),(1655,123709554950237),(1667,1753174),(1672,108816532174561988472799270),(1676,213862125977699),(1688,1116992773615460380),(1706,138554572505149),(1721,127004733890631),(1724,1117005969499996217),(1730,108203104088588605979025455),(1753,74962293209726506155507880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf4020805105d9 0x32c43c86790156 0x1764462808d0f7e 0x19c411d8090811b) (w 0x215443988750b56 0x451e808d0f6e 0x15ac0158370814b 0x14ac2c3834109a2)) (q (w 0x2de42ca802f04d6 0x1e843d489650322 0x1e6c3cf86fd0f4e 0x176446280a50f12) (w 0x42ad86ff123e 0x178c1ef834e8057 0x21418a82870c96 0x16e430b812901ee))) (q (q (w 0x156c37f85950e2e 0x1c2c2ec88c50a66 0xac5f2402f947a 0x8603580170042) (w 0x161c0da81d10209 0x1834593406b8e3a 0x23f4111839f036a 0x17dc01040858532)) (q (w 0xd6438e4021802e 0x17ec4e58014814b 0x29402080510e22 0x156c48f82b5000a) (w 0x40c884b90146 0xbcc00b80211782 0x2c6c6884015802e 0x17dc22a84f505a2)))) (q (q (q (w 0x9ac0528aaf0dc6 0x64415a82b702ea 0x231425c8bc10146 0x42ad891f0bb2) (w 0x8400b801505e6 0x200ac0170aca 0x73419240178016 0x5e2f880168043)) (q (w 0x16e430b819100ad 0xa0c280801710de 0x1fc43d18001002a 0x15e1cf816e802f) (w 0x2202005c5f10015 0x17143dd885d00b2 0xa0c0c8800b0026 0x21bc2ec88c5124e))) (q (q (w 0x400b87f10f46 0x64438c400b802a 0x176449382208027 0x1662fb800a802f) (w 0x29601682330269 0x2ae02c867110e5 0x2ac11d8a3d0121 0x1edc00088750b56)) (q (w 0x17cc02c887310aa 0x219402340ab8016 0x1a9c33882cd064e 0x6440098173133a) (w 0x152403885d9124e 0x27424140478002 0x2e0c047882880e3 0x1c4605852106fa))))) (q (q (q (q (w 0x164023823b0472 0xa0c00c80510096 0x23140c88549002a 0x2ac2ad891f0bb2) (w 0x8400940478002 0x243407681ea8027 0x11c02c87a702d2 0x28f433f8191002a)) (q (w 0x4055855b123e 0x865e0800b0be6 0x8400585f70055 0x632015c00b0be6) (w 0x12740ec81d104da 0x176449380170446 0xc92023c55b0dfe 0x240420183b1171e))) (q (q (w 0x1fbc2ec86ed0082 0xe94652802e80b3 0x1fd402c85f70fe6 0x1fac3d6855b0dfe) (w 0x1fbc592878d0fda 0x1554034829880b3 0x100c20283b106fa 0xa0c02380411202)) (q (w 0x1fac2ec86ed0a76 0x1fbc592878d0fda 0x9b407b860a808f 0x16e430b849d0252) (w 0x1482034c55b0dfe 0x1a410d821904ca 0x1642ed804717b6 0x1fb43c68b250fde)))) (q (q (q (w 0x231401587ad0fd6 0x400580210bb2 0xbca005c0150506 0x545e080010026) (w 0x5648f84de8027 0x417981910ab6 0x15940058bc10972 0x139c00440138026)) (q (w 0x2c5e084b90ab6 0xd82004c0010026 0xb442e58091036a 0x19fc2fb88730b56) (w 0x4a4317862b0e1a 0x34443a88550f6e 0x256417a400b8012 0x845cd8d068043))) (q (q (w 0x1d044e5840506fa 0x20840058041008a 0x2406880011072 0x862d580908017) (w 0x1ec401485f71051 0x24fa015c82b103a 0x2adc5e9899d0bf6 0xdf433c81770a0a)) (q (w 0x6442fb804d080a 0x152400c804b0082 0x156c48f85d9118a 0x27401580010c22) (w 0x20e400580190c22 0x152400480d10002 0x9ac305400b8aca 0x2e0058be48057)))))) (q (q (q (q (q (w 0x18440498a9d0f05 0x2a1430b867d1a0e 0x4a44c3800101a2 0x2a1430b800901a2) (w 0x2c3d180010016 0x7ba005c00b0fe2 0x400585f30be2 0x16e430b8129130e)) (q (w 0x2406880010be6 0x2e0058c090016 0x4ec33c80570a39 0x6442ec88c50f76) (w 0x20845cd8740808f 0x44cf883900af 0x16606885b90c2e 0x341c02c85f70119))) (q (q (w 0x3442dc86170cfa 0x11c00480010016 0x19f40258d0700b2 0x34441c86110252) (w 0x2c2dc86170012 0x9ac29540478002 0x1ac2d58b790b2a 0x156c37f8b6d0b0e)) (q (w 0x36140c88299073e 0x1e6c3c485d9118a 0x8642fb81e480b3 0x10143c983f50aaa) (w 0x259437680590082 0xa641be85d90f52 0x1e8c3cf81910f42 0x11e000800b008e)))) (q (q (q (w 0x18a02cc2650531 0x15c0c885db0be2 0x19f44cf88391a0e 0x429d863501a2) (w 0x26740db81e880af 0x361437f82190ce2 0x1640e8855b0db2 0x14ec3368191009a)) (q (w 0x1ac015890c80c7 0x134031822317b6 0x76429d866d0cb2 0x1b646c2839f00b2) (w 0x25940c882990ab6 0x1e7c3c4879b0f42 0x2402385db00ae 0x2f0c015c00b0002))) (q (q (w 0x1eb40148bc6808f 0x9b402387f50fd6 0xac3c686110252 0x14ec2ad86350dfe) (w 0x4004800b01a2 0x18d433e84908017 0x86c338402b8a76 0x11e0288829011e)) (q (w 0x88a026c21b0569 0x28c24e4057901e 0x132031cd0700b3 0x122c44540698cda) (w 0x1ae24e80970ece 0x1b445ed84f716d9 0x1ac6834071934e 0x8443f405980b2))))) (q (q (q (q (w 0x220411d87bb10ba 0x1ae4128a3d11d6 0x2c28a800100b2 0x29202cc7a30756) (w 0x236111822503e6 0x102c11282af0b31 0x15cc51a84f3039a 0x1bfc29d865915ea)) (q (w 0x13943b4408f8ab6 0x38c237876b1376 0x24c000808f00be 0xa2413085ac80bf) (w 0x221c48889a71566 0x2102047c8691086 0x82038c86500e2 0x29616885ab0162))) (q (q (w 0x1c611d870b00e2 0x17c038808f1055 0xfb406882390476 0x196437f812900ae) (w 0x156c04b86170d12 0x12742dc853b147a 0x18c2a485150002 0x8ec010405f8bee)) (q (w 0xeac02f800a8043 0x17dc02c405f80b2 0x1e2401081e480b3 0x863d38a3d0f36) (w 0x402f87a900b2 0x1661d5800b0a2a 0x16400085f7130d 0x164000804700bf)))) (q (q (q (w 0x1ea402f802080b3 0x2c28a800100b2 0xb242f040598756 0x2adc074805f97a6) (w 0xdf452e83bb076e 0x21dc3b3848b08d6 0x24c1f6805710ba 0x1a2434f8097013a)) (q (w 0x23ec68388810252 0x196424e85b90c2e 0x41d580590a76 0x1c60008987104a) (w 0x1c4000851500d5 0x2802035c3ab0016 0xc443c28163098e 0x14ec34489ff0bc2))) (q (q (w 0x23e295822480e3 0x38a055c2c9055a 0x2f6c4d3884100e2 0x1d2405589ff0646) (w 0xfb443c88650ed2 0x34404b809d0126 0x8f42dc86170252 0x196424e80570476)) (q (w 0x8ec05280010a76 0x28f4385851500ae 0x196400083ed093a 0x2b842fb86e70a76) (w 0x16e430b88fb1a0e 0x1ac2fb80470a06 0x16400083ab0016 0x8202bc7a3008f))))))) (q (q (q (q (q (q (w 0x145402b80218bee 0xeac3d480010016 0xabc0464047808e 0x2934279840b0b32) (w 0x4a43dd8d0716ea 0x1bfc049809d0146 0x156c24e86170cb2 0x152400085b90a76)) (q (w 0x140c5ba806280af 0x254c023405780ae 0xdaa02cc0410016 0x11c000805712fa) (w 0x2dc43c140578016 0x127404980a31a0e 0x136a031c00b008e 0x210c14785ff00be))) (q (q (w 0x2cd422e84130f66 0x1641be803f1a0e 0x1bfc0928b831396 0x156c01586b30d12) (w 0xeac02385b90a76 0x18c02580410016 0x25f43a4402b8002 0x19c135802880b3)) (q (w 0x212c5028059108a 0x19b44f184030762 0x114020853b0af6 0x2dd468380a3093a) (w 0x17dc42980010a06 0xac1d580570bf6 0x1e8c015c00b008e 0x401587a90042)))) (q (q (q (w 0x2f041d5800b0a2a 0x2cec14080228017 0x23e2010c1a90172 0x8e028853b012a) (w 0x1f1a010c5f90041 0xb1c17285590202 0xb0c1a48767095a 0x1a24049809901a2)) (q (w 0x14ec0d4849d0b82 0x846838987104a 0x21342fc85f50002 0x3d40c3402b8016) (w 0xb140978231033e 0x844264047857e 0x291408740218016 0x220443f883f00af))) (q (q (w 0x1eec34480230b82 0xfc412805f8a76 0xac010855b0dfe 0x442685f50bf2) (w 0xdea010c7a30016 0x1c3c15c8a09110a 0x185c4c3812901a2 0x4005884d0b72)) (q (w 0x4a402b890a8057 0x261c440887f107e 0x1a243dd802b10ba 0x1e442dc853b0c2e) (w 0xae000884d0bf2 0x21bc02a8a3b0071 0x1ec42e887f1066 0x1a7c02888f91072))))) (q (q (q (q (w 0x139c3dd88250b72 0x842a480010056 0xf3402f40218f46 0x19740b289b10816) (w 0x17d44408a4517a6 0x1a2437f80d100f6 0x156c485849d1072 0xa9c2fc887f0a76)) (q (w 0x20943dd885d0002 0xbe01786428057 0x21fc2fa89991102 0xac09d886f0bf2) (w 0x21743dd898710ee 0x400582a7109a 0x23a010c7a30042 0x8ec5e98641032a))) (q (q (w 0x17e2fb80208057 0x16ac5e98d190b29 0x51c4298851148a 0x3441f6804704ba) (w 0x1a2432c86ff0126 0x156c47c88390046 0x152402885150a76 0x19041f140638be6)) (q (w 0x8ec5ed8bd30c16 0x18c000406b87da 0x91a018c03100c7 0x1c6068883514a2) (w 0x2914422802b1095 0x8c018885300e2 0x1a2432c807b07da 0x18c29d88f91072)))) (q (q (q (w 0x17cc28a805f054e 0x4028800b0042 0x18e09a82248063 0xaa035c07b00d5) (w 0x14429d865907da 0x842fd80308057 0x20c04089b08063 0x1bfc308849d0052)) (q (w 0x1fc4f540718ab6 0xc4388407d80fa 0xc7401040318042 0xd14522806a80ff) (w 0xfb4344885510e6 0xe0c01c406b8cb2 0x2b7c05e403980f6 0x26c420c836d085e))) (q (q (w 0x2f4c348865d02ca 0xd1411c823b17b6 0x1a24522865907da 0x172c1a980228107) (w 0xe4041850700a6 0x1c2c2dc869f054e 0x156c37f8a3d0e2e 0x14ec32c805107da)) (q (w 0x16ac47c883900f6 0x63432280628047 0xfb41a2823917a6 0xc540a340398cb2) (w 0x291401186cf0072 0xfb403d806b0caa 0xa9c02888f91072 0x196434485b90c2e)))))) (q (q (q (q (q (w 0x42ad86ff0a76 0x145c2e440238a92 0x5944d88595089a 0xb432e8083044a) (w 0xd1401c8bd301c2 0x19642dc86170252 0x156c37f8a3d0e16 0x1f429d8689148a)) (q (w 0x1f4014802d80e2 0x1ec441483e700e2 0x15240118821103a 0x8e2ed8001054e) (w 0x19842ca820313fd 0x63430585b10646 0xd1407b8239010a 0x219443c88730196))) (q (q (w 0x1441f6855b0dfe 0x20e403d853b0cb2 0xac1a2403991f2 0x1441f6885510da) (w 0x20e403d853b0cb2 0x13d4017402b91f2 0x14ec32c83ed005a 0x3dc18a402d8b56)) (q (w 0xb42828859028e 0x1ec01c8a450056 0x14447c883907da 0x1bfc29d86590d12) (w 0x1f4014402b8ab6 0x20a41f3802d00e2 0xac410881d0f62 0xc403f85db0046)))) (q (q (q (w 0x2c153800100be 0x159401040238042 0x2c01980218046 0xae04f80c68047) (w 0x2934279825d145d 0x34401e8c1f008e 0x185c37f80930252 0x8c2dc855b093a)) (q (w 0xf2016c0210016 0x2c016804112a6 0x2c010828b0042 0xf454e89c2805b) (w 0x97425281e2805f 0x190c2cc8c0d1332 0x44443f87450276 0x270c205846f09c6))) (q (q (w 0xbc01e819d1226 0x156c38586ff0f76 0x84000802d147a 0x270a016c0230016) (w 0xa2c1cb803d1462 0x270a017c0210016 0x2cdc01e89131286 0x2c010802f0a02)) (q (w 0x25c40654031805a 0xb1c2cc8597117a 0x102c370854104ba 0x2e6c0ce80b90e3e) (w 0x1bfc01680010be6 0x84011802f0ab6 0x2c01e80310016 0x15943d1800b8042))))) (q (q (q (q (w 0x3bc01b400b8016 0x140a085f50e6e 0x39c0c340218016 0xdf413f812f0ab2) (w 0xcb44f080b701da 0xcc4261840b0112 0x8411480ef0bfa 0x12e45e080a30282)) (q (w 0x8e005814509ce 0xe742d78cef0931 0x20fc209841513c2 0x1afc35986170282) (w 0x11bc42e87bb0b72 0x12e4051855b0272 0x1e4444084c9104a 0x2f042738023005b))) (q (q (w 0x2942011c5150016 0x8c002822901de 0x20da017c00b028a 0x9642fc881b06ca) (w 0x2c25c80610be2 0x2f04011802f005a 0x17aa011c5150016 0x11c4239818b05aa)) (q (w 0x24fc12789dd1112 0x214c42285f710a2 0x28c33381450a2a 0x1c4402884b91782) (w 0x19b438587170bf6 0x8429d8a3d0ab6 0x4011800b092a 0x184c5648adc8043)))) (q (q (q (w 0xb42388654805b 0x3844f0803f0bee 0xb9c35f86ff01ba 0x16e42ad89250826) (w 0x144333802111a6 0x1400080230e22 0x2c25c8bc10146 0x22242fc8d788043)) (q (w 0x19b4028897b196e 0x2f04051853b124a 0x344000800b0972 0xd2010c0210012) (w 0x1acc198840b0282 0x13c2011c4b90b72 0x130c00281410c52 0x51442682290662))) (q (q (w 0x20bc005402f8016 0x16bc21984988063 0xb9c4f0839d005a 0xb620985b90d7e) (w 0x126c2d7837f07a1 0x10541dc802d023e 0x1454440883f0826 0x16e435f86b30c2e)) (q (w 0x156c37f803f0f76 0x21342fa80050972 0xce412800b005e 0x4ac13480f514a1) (w 0x3bc0e582f90202 0x142fd873714de 0x84c1838186806b 0xd94016884b0126)))))))) (q (q (q (q (q (q (q (w 0x1cdc53788530396 0x104c1dc85f30a2a 0x234c3888617082a 0xfc2dc86b30d7e) (w 0xd425c855b0dfe 0xfb42fd80051642 0x1c44028853b0cb2 0x8400580010066)) (q (w 0x1a841d884ac805b 0x1cdc40d80ef00a2 0xce25c80051092 0xcc421484371265) (w 0x140a080330062 0xc6000802d0016 0xba45b080070199 0x1c9c428809308de))) (q (q (w 0x29bc41b8055139a 0x1acc0a088491036 0x156c37f803f0b72 0x21ba003c0050972) (w 0x17e441f80c100aa 0x142ad86ff007e 0xc425c87bb000e 0x20940058021005a)) (q (w 0xfb41e880068067 0xc4469853b0cb2 0xbcc388838300a2 0x4010802d0066) (w 0x2832003c00b0972 0x118c10f402181de 0x1e2c0a084c706f6 0x126a016ca6f0e6e)))) (q (q (q (w 0x16e435f89250802 0xce4be8af28063 0x974097855907f9 0x156c37f84f30b32) (w 0xc406888cb0a06 0xcc20989e106fa 0xbc25c8bc10146 0xf2019c00b000e)) (q (w 0xf40194035800a 0xce0058005000e 0xc64f0837d0061 0x2f0400480a301a2) (w 0x20dc2098033000e 0x7c00584b9005e 0xea004c00b000e 0x17e425c80010066))) (q (q (w 0x1c01a80090016 0xffc00340098016 0xc2017c00b0012 0x34407788d30826) (w 0x12e45e080130146 0x2c0178737000e 0x2c003801f0012 0x1e8c003c0090bf6)) (q (w 0x1e00387988013 0x1e00385fb0011 0x1a004c8990f8d 0x3ac06c400b8e2a) (w 0x22c49d400b8016 0x214411e86708027 0x41bb85f70e7a 0x7e00387e9109a))))) (q (q (q (q (w 0x139445e81830ae1 0x214449f83f910a6 0x2134000801f0bee 0x320c3ae401f800e) (w 0x136c45e877905be 0x1cf411e83f910a6 0x214400080b3057a 0x7c42680070bee)) (q (w 0x17dc2f9800e803f 0x213400f80f101d6 0x2c003400f800e 0x3e2fa800b801e) (w 0x7e4ff872d0e95 0x7a017c5f90015 0xc65e2801f917a 0xc2019c16115e1))) (q (q (w 0x4381815b001e 0x1c017800b0066 0x5c0e682e28063 0x17d42fd89ef08a6) (w 0x4fc020834b0066 0x1c00580310166 0x57c3a340178002 0x1c5400b80070016)) (q (w 0x35544644017800e 0x29fc00785fb0063 0x58400b80eb0002 0xd601780070016) (w 0x2c01a85fb02fd 0xd6003801701d6 0x8a400f84db05ad 0x17ec075813113de)))) (q (q (q (w 0x401a802f001e 0xd600380170016 0xd4c194895b1779 0x1a2400f868d1a62) (w 0x3ec11440378a76 0x12e44db8151035a 0xdc35f87170073 0x25b201bca85147a)) (q (w 0x33406282bb091a 0xb1c01c801e8077 0x28f435f87170076 0xc0068037150a) (w 0x3c053815d188a 0x3c40758001005e 0x1c01a815f002e 0x23844ce40038016))) (q (q (w 0xefc02e400793de 0x24c06882008017 0xbec00080870252 0xbec00080510006) (w 0x3e2de800d8006 0x5e3ab82cf0fc5 0x5340c3853f12e5 0x1d5a017c4fd060a)) (q (w 0x189440e87b100f2 0x12c02886890c6a 0x102c22c88150d6a 0x2f142b8884d005e) (w 0x174c0008a6f0c2a 0xc48183eb1a0e 0xd647c8000805f 0xde00185d3104a)))))) (q (q (q (q (q (w 0x130c1a3893109e1 0xc2ab8141078a 0xe42fd80368073 0xc48183eb005e) (w 0xe6001801a805f 0xee3a782cf0f19 0xf63f486d70215 0x404b80190ec5)) (q (w 0x401e80510fd2 0x9c29d40198a92 0x1f8c4108097007f 0x400180190eae) (w 0x29bc01c89d10f32 0xd0c3f14019805e 0x1e640008003007a 0x5c01a803a807b))) (q (q (w 0x6468383eb007a 0x83a00cc02f14de 0xee5de810b0bf6 0x401d88111779) (w 0xee017801901b6 0x267401ec2390039 0x1e7c3d48191008f 0xec3c4879b0f1a)) (q (w 0xbc00083ab0006 0xec2fc8bc48077 0x17ec0fd403b8032 0x12e45e085f90a1e) (w 0x401780190076 0x13f413d81dc8033 0xc0ee402f8006 0x14e00787988077)))) (q (q (q (w 0x2afa02ac01914de 0x6402a800f801e 0x6602a85fb0aa6 0x209202ac5f30071) (w 0x1541f580350be6 0x23ac000403594de 0x25c3ae405d9036 0x17e00088f90fd2)) (q (w 0x25c00e821b0939 0x1ec43ab87e31056 0x17dc5e2805f103a 0xc02e82390036) (w 0xd601a8a6f0002 0x23e43f180170685 0x341c1f580010006 0xd65378035002f))) (q (q (w 0x1763ba83270039 0x6a01ac0350f31 0xd402fc0030bf6 0x13e41ee4017802e) (w 0xfec030c6d10c26 0xcfc1db89a701c2 0x278c040806f0eb6 0x2494274869f0d66)) (q (w 0x1d942dc81b315da 0x199c0a4875f0ed6 0x17e40288bc50bea 0xf145e0855d07d6) (w 0xc00b80050972 0x2afc01a80010032 0x29bc0298017806a 0x14e3ec800c806b))))) (q (q (q (q (w 0xd2031c05f0069 0xb7400040358bf2 0x2035c00302e2 0x1be00182fb1072) (w 0xe1c3b289610eb5 0x1bc25c8149028a 0x34400182fb0002 0x1ae00c801700d6)) (q (w 0x116404981a903ad 0x1694137840b09fe 0x1d42dc85a90d66 0xd43d38aad160a) (w 0x5c4031806b0f2a 0x5e0018019002e 0x1c5200cc0031205 0x18e48c803581d6))) (q (q (w 0xc07880b30401 0x214c167805c80d7 0x21143ae87e90dae 0x17600180010f6a) (w 0x27fc551801310a5 0x18545e280050be6 0x4e0008017109a 0x17442880d30eb9)) (q (w 0x15c40318bc10be6 0x213430a80131a0e 0x1cc410a4013802e 0x1c62fc801280df) (w 0xca03ac5f50025 0x1d4003803101d6 0x1c400980170002 0xc401a817e8063)))) (q (q (q (w 0x4e00985fb002e 0x8a4194866f106d 0x80406880eb12ee 0x26040b8806b0166) (w 0x21342f980170006 0xce2fa80318026 0x27bc45680490445 0x4f43e381610cfe)) (q (w 0xafc3708189058e 0x5c405981d70696 0x5c01980030002 0xc2019c0310026) (w 0xc2409e40318bf6 0xcc0a080030166 0x4e00b80130062 0x1e8a00bc003154d))) (q (q (w 0x468387f10686 0xbec02a85f1178a 0x17cc001801307de 0xb3c1a14031956a) (w 0x1fc43b380010006 0xbec01c8d070f46 0x17dc001801307de 0x5e00b80128067)) (q (w 0x1f844ff839f05a9 0xa8c3fa88b90d5a 0x1eb43f587530fe6 0x5c68383eb04be) (w 0xcc5e280310002 0xc00983ef05f6 0x108424940178a2a 0x12740498a4d14fa))))))) (q (q (q (q (q (q (w 0x227c1c9801b1706 0x61a00dc0031026 0x22942b780cf037a 0x1e201ac3971442) (w 0x19fc31086350096 0x1eb43f587530546 0xd0c51e853b093a 0x5c00d8d0707d6)) (q (w 0xbec0198bc50002 0x5e001801307de 0x742ef8c271825 0x6cc11c809113c6) (w 0x79422786ad147a 0x1e3408c87a70f52 0x5c3c4879b0e9e 0x2f1401880010a2a))) (q (q (w 0x4c1f782fb0066 0x1a424e40178006 0x6e000853b133a 0x7bc00ec5fb00b9) (w 0xc1f782fb0002 0x4c01980170062 0x1e2401e82548093 0x1e3400180010f36)) (q (w 0x1e9c3d48191007b 0x1243c6804b8f3e 0x40198bc5002e 0xc00983ef05f6) (w 0x25f40a940178062 0x2222018c0170026 0x33640c880338dba 0x2f0425c80010062)))) (q (q (q (w 0x5c53785f9178a 0xc00983ef05f6 0x336436e8a3e8063 0xc43a78b0501a6) (w 0x29bc5e085f90a1e 0xbec00080170972 0x5e001801307de 0x17d40f680d310fd)) (q (w 0x29e42f980391a0e 0x4c1f782fb1782 0xc62f987670006 0x4ac075897d003d) (w 0x7e4ff83110002 0x13a4398809b0ca1 0x2ac4683801f04ba 0xbec5e08bc50062))) (q (q (w 0x5c53c800307de 0x2264234401f8026 0x19fc00480eb16ba 0xfbc17d8bc1147a) (w 0x4c00b80010006 0x16a004c5f10bee 0x2f1400085f300de 0xfbc17d801f0012)) (q (w 0x3552018c0030026 0x744648469066a 0x7c0048bc50062 0xc1f782fb002e) (w 0x4c2004c0130002 0x18c0a082db0016 0x2600980170012 0x14ec47c80271041))))) (q (q (q (q (w 0x2005c0010006 0x19e2009c003007e 0x28ec43788fb112e 0x2d6200bc7a3130e) (w 0x42c27d81f30592 0x23ec318835119a2 0x83c42e80170146 0x1e8c4c387bb104a)) (q (w 0xd1a00bc0010006 0x28c005401d8996 0x25ec24e401f9a0e 0xc2e980010146) (w 0x9e3f480191a0e 0x163411b897b0f85 0x16942e1817d0a8a 0x49c06881cd0206))) (q (q (w 0xdd41fb847f1646 0x240018425015e 0xc600085f70be6 0x9c018801f0fd1) (w 0x237c025401f909a 0x4013801f0f1a 0x2a7442685f70be6 0x24056879c803f)) (q (w 0xcea013c00302e2 0x17f419581dd14be 0x9e0048003004e 0x9d458683731b65) (w 0x9e42b08207094a 0x80464f80f50aea 0x2b452f82a905c2 0x17cc2fb802f03ba)))) (q (q (q (w 0x24001801f004e 0x9e0518036803f 0xbe47083431a0d 0x6468380a314e1) (w 0xd2018c7e90002 0x13f4182803116ea 0x7e426801f0006 0x2434283817506ad)) (q (w 0x2124018c1910736 0x247c04e82390476 0x156c005867113fe 0xc000885105a2) (w 0x2e30a801f0fd2 0x24c021839516b5 0x2442882d10036 0x2c30a87e90006))) (q (q (w 0x28c00988488017 0x7c0058d070fd2 0x237c2e9804a8017 0xfe430a800b0f1a) (w 0x5b2005c0030002 0x327c18680f50aea 0xb1c17282e104f6 0x34315867f0076)) (q (w 0x213400185f30012 0x17e4005c7990016 0x6e2fa800a801b 0x17ec54e80270fe1) (w 0x6600580191a0e 0x7e00480030df5 0x2a745de85fb002d 0x152400c801f1a0e)))))) (q (q (q (q (q (w 0x17ec02740178016 0xc00b85570002 0x330a00cc00d0016 0x7e26a849f05a2) (w 0x22013c05f0015 0xdac00f4035838a 0x155c000803513de 0x3400b80190006)) (q (w 0x9c68380a30016 0x2c5de800b0bf6 0x11c2fc88de801b 0x1e7c0c8801b0f52) (w 0x1e243cd878d0ba6 0x2c0018001001a 0xa72005c00b001e 0xdec58180250022))) (q (q (w 0x24077801d10fa 0x13f43c583c50282 0xc0058005023a 0xc27e8a20801b) (w 0x29e449f800d1522 0x2f0425c80a3000a 0x24fc019400d8016 0x400686d70c2a)) (q (w 0x1e6400584b91782 0x3e0568008801b 0x75c15f83e50375 0x5c403680f5001e) (w 0x682008c0090006 0x440068141003a 0x5e00583c50012 0x17ec00b855710dd)))) (q (q (q (w 0xc1e28011001a 0x5438e40198016 0x64425c80510ab6 0x17ec0008019104a) (w 0xf140088bc1001a 0x8443a040158016 0x52c00185570282 0x236c03940198012)) (q (w 0x247c444807706b2 0x5400c81910ab6 0x12e45e08001002e 0xf140a08011001a) (w 0x1e8c53c80090016 0xf14008800d0bf6 0x23841a1400b8016 0x401c802e801b))) (q (q (w 0x17cc3f886150006 0x35e402686708023 0x247c47c849d1052 0x20e440d40158ab6) (w 0xc00a839101a2 0x227a00bc0010c2a 0x5e00480170536 0xd0a00ac0150001)) (q (w 0x11400a805905a2 0x5c68380a3093a 0x1fa430a80030002 0x206c02b820c802b) (w 0x1ed4429884b106e 0x19fc4288671108a 0xc30a8001147a 0x112c0058011002a))))) (q (q (q (q (w 0x1ed4088873c8023 0x40088b9b108a 0x341c49f83428023 0x185400180010022) (w 0xb4443940118fd2 0x1272009c0130686 0xc40004015809a 0x274424891f0006)) (q (w 0x2acc11c823b002a 0x19fc42882d10ce2 0x42ad891f147a 0x463f486150022) (w 0x278c04885df1571 0x62c0c882170472 0x95422781b3147a 0x1e6c3c487a9007a))) (q (q (w 0x1e9c46f878d0002 0x302400ac00b0f42 0x402986150022 0x35cc52e40118f32) (w 0x20407483bb01ee 0x5e2ec869d0d96 0x841e18b9f0059 0x62436b80171036)) (q (w 0xb443da80671112 0x3e43c5884b092a 0x28c30a8851078a 0x2a1430b855b123e) (w 0x12e45e0800b0002 0x269c03040178022 0xcfc20a8a5d01c2 0xc40d8cbb12c2)))) (q (q (q (w 0x278c4a8884b0972 0x1a742ad86b10366 0x454286170bb2 0x211400888370016) (w 0x64436b897d0f6a 0xfe442982d11112 0x1e2c2ad891f002e 0x214425c8bc10002)) (q (w 0x5e3cc80110c2a 0x8940c4800f03ad 0x249c0e680030002 0xf6c565400f8bb2) (w 0x1b400480010616 0x297c00440198006 0xa4c00c401b802e 0x6c007804100a2))) (q (q (w 0x1e2c00b82fb00da 0x40088141078a 0x17d4008c00b0006 0x662fc8010802f) (w 0x6e00484851115 0x17ec00080030019 0x341c0088bbd0022 0x64008801b001b)) (q (w 0xc1c5800c8037 0x6400584ff002e 0x17c008400d8036 0x40518012803b) (w 0xac01440138006 0x1fac3f987e70fea 0x341c05d80130f5a 0x6c00c800d003a))))))))) (q (q (q (q (w 0x3600b80110002 0x5c00685f90029 0x8c1e2400d8022 0x192009c011001a) (w 0x222449b825d042e 0x238443b882509d2 0x247c0d989e3000a 0x2c00085fb0ab6)) (q (w 0x2f0405180190026 0xc008800d0972 0x2494068834d107e 0x28c009855b123e) (w 0x342fd8bc10972 0x442fd89870022 0x340a082110002 0x17ec5aa80110012))) (q (q (w 0x17ec3d1800d0022 0x402980058022 0x1b400780048017 0x4028800b078a) (w 0x284001800505f6 0x2e0ae8008800b 0x12006c15705b5 0x344a6400f8016)) (q (w 0x28f433f800b0d1a 0x17cc2fb80090002 0x2a02006c005109a 0x340a082db02ba) (w 0x17d4006c0050012 0x4e2fc800c8023 0x4c000800f000d 0x24da003c00d0bf6)))) (q (q (w 0xb4c4db82d11aaa 0x2f0400589ef0bf2 0x340008011000e 0x600685fb000a) (w 0x7f427f892104f1 0x2eb454080c315d6 0x8ac0ae81a9188a 0xb1c17281870612)) (w 0xafc1f280f101d6 0x5c405481d70402 0x2400180050002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h56 h59 h61 h67 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4059,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u82 Z1107 82),(R (R Z2007 u104 104) u119 119),Z3318⟩,⟨⟨(R u1 Z423 1),(R Z4164 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1286 u73 73) u81 81),Z2254,Z3615⟩,⟨Z695,Z1478,(R (R Z2538 u81 81) u97 97),Z3839⟩,⟨(R u82 Z910 82),Z1754,Z2802,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4108,(R u67 Z176 67),(R u67 Z176 67)⟩,(R Z1153 u55 55),Z2093,Z3432⟩,⟨Z528,(R u82 Z1331 82),Z2309,Z3690⟩,⟨Z726,(R u32 Z1512 32),(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R u67 Z953 67),(R u40 (R u34 Z1811 34) 40),(R (R Z2959 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨Z300,Z4131,Z300,Z300⟩,(R u32 Z1199 32),(R u98 Z2157 98),Z3495⟩,⟨Z607,(R Z1391 u123 123),Z2358,Z3741⟩,⟨Z777,(R u63 (R u32 Z1560 32) 63),Z2681,Z3912⟩,⟨(R u82 Z1008 82),Z1877,Z3015,Z4015⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4147,(R u67 Z343 67),(R u67 Z343 67)⟩,Z1239,Z2200,Z3560⟩,⟨Z633,Z1423,(R u63 Z2396 63),Z3795⟩,⟨Z812,(R (R u32 Z1631 32) u64 64),(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨Z1051,(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4063,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u82 Z1114 82),(R (R (R u40 Z2037 40) u48 48) u56 56),Z3324⟩,⟨Z471,(R u18 Z1297 18),Z2258,Z3619⟩,⟨Z705,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3854⟩,⟨Z917,Z1778,Z2898,Z3961⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,(R (R Z2114 u73 73) u97 97),Z3458⟩,⟨Z544,Z1343,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z748,(R u32 Z1516 32),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u67 Z963 67),(R u98 Z1839 98),Z2965,Z3980⟩⟩,⟨⟨⟨Z310,(R Z4135 u48 48),Z310,Z310⟩,Z1214,(R u98 Z2163 98),Z3505⟩,⟨Z614,(R u32 Z1395 32),Z2363,Z3756⟩,⟨(R u32 Z783 32),(R u63 Z1568 63),Z2700,Z3916⟩,⟨(R u82 Z1012 82),Z1892,(R (R Z3092 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4151,(R u40 Z362 40),(R u40 Z362 40)⟩,Z1248,(R Z2220 u123 123),Z3577⟩,⟨Z643,Z1430,(R u63 Z2402 63),Z3803⟩,⟨Z821,(R u34 (R u1 Z1668 1) 34),Z2761,Z3938⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z1949 98),(R u128 Z3216 128),(R Z4041 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4093,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R u82 Z1121 82),Z2074,Z3331⟩,⟨(R (R Z510 u66 66) u73 73),(R u18 Z1306 18),Z2270,Z3635⟩,⟨Z718,Z1500,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨Z935,(R u67 Z1782 67),Z2922,Z3967⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3464⟩,⟨Z548,(R Z1363 u59 59),Z2335,Z3719⟩,⟨Z752,Z1534,Z2647,Z3901⟩,⟨(R u18 Z981 18),Z1852,Z2972,Z3993⟩⟩,⟨⟨⟨Z320,(R Z4139 u48 48),Z320,Z320⟩,Z1227,Z2183,Z3536⟩,⟨Z618,(R u32 Z1401 32),Z2370,Z3773⟩,⟨(R u32 Z791 32),(R u63 Z1573 63),(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨Z1027,(R (R Z1904 u69 69) u97 97),(R u128 Z3110 128),Z4027⟩⟩,⟨⟨⟨(R Z402 u104 104),Z4155,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1259,Z2226,Z3591⟩,⟨Z660,Z1452,(R (R Z2483 u104 104) u111 111),Z3813⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2781,Z3944⟩,⟨Z1076,(R u40 Z1965 40),(R u128 (R u127 Z3291 127) 128),(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4104,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1132,Z2086,Z3339⟩,⟨Z519,(R u82 Z1323 82),(R Z2297 u61 61),Z3665⟩,⟨Z722,(R u32 Z1504 32),Z2610,Z3874⟩,⟨(R u67 Z949 67),(R u67 Z1792 67),(R (R Z2938 u59 59) u61 61),(R Z3972 u48 48)⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u32 Z1184 32),(R u98 Z2148 98),Z3488⟩,⟨(R u67 Z558 67),Z1381,(R Z2351 u48 48),Z3735⟩,⟨(R (R Z773 u95 95) u111 111),Z1546,(R Z2673 u56 56),Z3907⟩,⟨(R u82 Z997 82),Z1867,Z2995,Z4007⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4143,(R u67 Z333 67),(R u67 Z333 67)⟩,(R Z1233 u96 96),(R Z2193 u59 59),Z3543⟩,⟨Z628,(R u32 Z1407 32),Z2379,Z3787⟩,⟨Z805,(R u32 Z1623 32),Z2745,Z3929⟩,⟨Z1039,(R u34 Z1911 34),Z3117,Z4031⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1268,Z2243,Z3596⟩,⟨Z671,(R Z1469 u61 61),Z2512,Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z2788,(R Z3952 u48 48)⟩,⟨(R u18 Z1087 18),Z1976,(R u128 (R u127 Z3296 127) 128),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4060,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u82 Z1108 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3319⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2255,Z3616⟩,⟨Z700,Z1479,(R (R Z2539 u81 81) u97 97),Z3841⟩,⟨(R u82 Z912 82),Z1763,Z2804,Z3958⟩⟩,⟨⟨⟨Z184,Z4109,Z184,Z184⟩,(R Z1154 u55 55),Z2096,Z3437⟩,⟨Z531,(R u82 Z1332 82),Z2311,Z3696⟩,⟨Z729,(R u32 Z1513 32),Z2630,Z3883⟩,⟨(R u67 Z960 67),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z302,Z4132,Z302,Z302⟩,(R Z1205 u56 56),(R u98 Z2158 98),Z3496⟩,⟨Z610,(R (R Z1392 u95 95) u123 123),Z2359,Z3742⟩,⟨Z778,(R u63 (R u32 Z1562 32) 63),Z2682,Z3913⟩,⟨(R u82 Z1009 82),Z1880,Z3017,Z4017⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4148,(R u67 Z344 67),(R u67 Z344 67)⟩,Z1242,Z2205,Z3572⟩,⟨Z634,Z1424,(R u63 Z2398 63),Z3799⟩,⟨Z814,(R (R u32 Z1632 32) u64 64),(R Z2751 u125 125),Z3934⟩,⟨Z1053,(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4064,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u82 Z1115 82),Z2064,Z3325⟩,⟨Z497,(R u18 Z1299 18),Z2259,Z3620⟩,⟨Z707,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨Z922,(R u67 Z1779 67),(R u128 Z2903 128),Z3963⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,(R (R Z2115 u73 73) u97 97),Z3460⟩,⟨Z545,Z1344,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z749,Z1525,(R Z2644 u123 123),Z3895⟩,⟨Z970,(R u98 Z1840 98),Z2966,Z3981⟩⟩,⟨⟨⟨Z314,(R Z4136 u48 48),Z314,Z314⟩,Z1215,Z2170,Z3517⟩,⟨Z615,Z1398,Z2364,Z3763⟩,⟨(R u32 Z785 32),(R u63 Z1569 63),Z2710,Z3917⟩,⟨Z1021,(R (R Z1900 u69 69) u97 97),(R (R Z3093 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4152,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1251,(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z647,(R Z1442 u96 96),(R u128 Z2473 128),Z3805⟩,⟨(R Z826 u96 96),(R u34 (R u1 Z1669 1) 34),Z2762,Z3939⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z1950 98),(R Z3228 u125 125),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R Z4095 u56 56),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,Z1126,Z2076,Z3333⟩,⟨Z512,(R u82 Z1316 82),Z2275,Z3639⟩,⟨Z719,(R u32 Z1501 32),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R Z940 u3 3),Z1789,(R (R Z2933 u59 59) u61 61),Z3969⟩⟩,⟨⟨⟨Z249,(R Z4120 u56 56),Z249,Z249⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3465⟩,⟨(R u67 Z555 67),(R Z1364 u59 59),Z2337,Z3722⟩,⟨Z755,Z1535,Z2655,Z3902⟩,⟨(R u18 Z982 18),Z1854,Z2977,Z3997⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4140 u48 48),(R Z323 u3 3),(R Z323 u3 3)⟩,(R Z1229 u96 96),Z2185,Z3538⟩,⟨Z621,Z1403,Z2371,Z3774⟩,⟨(R u32 Z794 32),(R u32 Z1617 32),(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨Z1032,Z1905,Z3111,Z4028⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4156,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1260,Z2231,Z3593⟩,⟨(R (R Z666 u69 69) u73 73),Z1453,Z2488,Z3816⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2782,Z3945⟩,⟨(R u18 Z1077 18),Z1969,(R u128 (R u127 Z3292 127) 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),(R Z4105 u48 48),(R u67 Z173 67),(R u67 Z173 67)⟩,Z1135,Z2088,Z3341⟩,⟨Z522,(R u82 Z1325 82),(R Z2299 u61 61),Z3670⟩,⟨Z723,Z1507,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z950,Z1799,Z2946,Z3973⟩⟩,⟨⟨⟨Z293,Z4126,Z293,Z293⟩,(R u32 Z1187 32),(R u98 Z2151 98),Z3489⟩,⟨Z565,(R Z1388 u95 95),(R Z2355 u48 48),Z3737⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1548 u96 96),Z2678,Z3908⟩,⟨(R u82 Z998 82),Z1868,Z2997,(R Z4009 u56 56)⟩⟩,⟨⟨⟨Z334,Z4144,Z334,Z334⟩,(R Z1234 u96 96),(R Z2195 u59 59),Z3546⟩,⟨Z630,(R u32 Z1411 32),Z2380,Z3789⟩,⟨Z807,(R (R u32 Z1628 32) u64 64),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z1044,(R u40 (R u34 Z1916 34) 40),Z3177,Z4032⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,Z2250,Z3602⟩,⟨Z674,(R Z1470 u61 61),Z2513,Z3833⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3954⟩,⟨(R u18 Z1089 18),(R Z1984 u55 55),(R u128 (R u127 Z3298 127) 128),(R Z4056 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4061 u56 56),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u82 Z1109 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3321⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1290 18),Z2256,Z3617⟩,⟨Z701,Z1481,(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u82 Z914 82),(R Z1768 u3 3),Z2805,Z3959⟩⟩,⟨⟨⟨Z185,(R Z4110 u56 56),Z185,Z185⟩,(R Z1155 u55 55),Z2102,Z3439⟩,⟨(R Z536 u3 3),Z1337,Z2320,Z3697⟩,⟨Z735,(R u32 Z1514 32),Z2636,Z3884⟩,⟨Z961,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z3978⟩⟩,⟨⟨⟨Z308,(R Z4133 u48 48),Z308,Z308⟩,Z1211,(R u98 Z2160 98),Z3498⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),Z2361,Z3745⟩,⟨(R u32 Z780 32),(R u63 (R u32 Z1563 32) 63),Z2697,(R Z3914 u56 56)⟩,⟨(R u82 Z1010 82),Z1881,Z3071,Z4018⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4149,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1245,(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z637,Z1428,(R u63 Z2399 63),Z3800⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z1058,(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4083,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R u82 Z1119 82),Z2065,Z3327⟩,⟨Z498,(R u18 Z1303 18),Z2262,Z3632⟩,⟨Z713,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z924,Z1780,(R (R Z2908 u104 104) u119 119),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4115 u48 48),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3462⟩,⟨(R u67 Z546 67),Z1349,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z750,Z1532,(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u18 Z971 18),(R u98 Z1841 98),Z2969,Z3983⟩⟩,⟨⟨⟨Z315,(R (R Z4137 u48 48) u56 56),Z315,Z315⟩,Z1218,Z2174,Z3521⟩,⟨Z616,(R u32 Z1399 32),Z2365,Z3765⟩,⟨Z788,(R u63 Z1571 63),Z2719,Z3918⟩,⟨Z1023,(R (R Z1901 u69 69) u97 97),(R (R Z3094 u59 59) u64 64),(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z400,Z4153,Z400,Z400⟩,Z1254,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z648,(R Z1446 u96 96),(R u128 Z2477 128),Z3806⟩,⟨(R Z828 u96 96),(R u34 Z1723 34),(R Z2776 u56 56),Z3940⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z1955 u104 104),(R u63 Z3246 63),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4097,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1129,Z2077,Z3335⟩,⟨Z513,(R u82 Z1319 82),Z2276,Z3641⟩,⟨Z720,(R u32 Z1502 32),Z2594,Z3868⟩,⟨(R Z941 u3 3),(R u67 Z1790 67),(R (R Z2934 u59 59) u61 61),Z3970⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3467⟩,⟨(R u67 Z556 67),(R Z1366 u59 59),Z2339,Z3724⟩,⟨Z761,Z1536,Z2656,Z3904⟩,⟨(R u18 Z983 18),Z1855,Z2978,(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4141,(R u67 Z331 67),(R u67 Z331 67)⟩,(R Z1230 u96 96),Z2188,Z3539⟩,⟨Z622,Z1404,Z2376,Z3784⟩,⟨(R Z799 u48 48),(R u32 Z1618 32),(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z1037,(R u40 (R u34 Z1906 34) 40),(R u128 Z3114 128),Z4029⟩⟩,⟨⟨⟨(R Z404 u104 104),Z4157,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1262,Z2233,Z3594⟩,⟨(R (R Z669 u69 69) u73 73),Z1455,Z2499,Z3817⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2783,Z3949⟩,⟨(R u18 Z1081 18),Z1971,(R u128 (R u127 Z3293 127) 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z4106,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1141,Z2089,Z3385⟩,⟨Z524,(R u82 Z1328 82),(R Z2300 u61 61),Z3684⟩,⟨Z724,Z1509,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨(R u67 Z951 67),(R u34 Z1801 34),Z2948,Z3974⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4127,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1190 32),(R u98 Z2152 98),Z3491⟩,⟨Z588,(R (R Z1389 u95 95) u123 123),Z2356,Z3738⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1552 u96 96),Z2679,(R Z3909 u48 48)⟩,⟨(R u82 Z1000 82),Z1872,Z2998,Z4011⟩⟩,⟨⟨⟨Z335,(R Z4145 u56 56),Z335,Z335⟩,Z1235,(R Z2196 u59 59),Z3553⟩,⟨Z631,(R u32 Z1412 32),Z2381,Z3792⟩,⟨Z808,(R (R u32 Z1629 32) u64 64),(R (R Z2748 u119 119) u125 125),(R Z3931 u48 48)⟩,⟨Z1046,(R u40 (R u34 Z1917 34) 40),Z3194,Z4033⟩⟩,⟨⟨⟨(R u1 Z420 1),(R Z4162 u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1282 u73 73) u81 81),Z2252,Z3613⟩,⟨Z675,(R Z1471 u61 61),Z2525,Z3835⟩,⟨(R u82 Z907 82),Z1746,Z2795,Z3955⟩,⟨(R u18 Z1094 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 (R Z3316 u96 96) 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4062,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u82 Z1113 82),(R (R Z2010 u111 111) u119 119),Z3323⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R u18 Z1293 18),Z2257,Z3618⟩,⟨Z703,Z1490,(R u34 (R u18 Z2557 18) 34),Z3849⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1777,(R u128 Z2896 128),Z3960⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4111,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,(R (R Z2112 u73 73) u97 97),Z3445⟩,⟨(R u67 Z543 67),Z1341,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨Z747,(R u32 Z1515 32),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨(R u67 Z962 67),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨Z309,(R Z4134 u48 48),Z309,Z309⟩,Z1212,(R u98 Z2161 98),Z3500⟩,⟨Z613,Z1394,Z2362,Z3749⟩,⟨Z782,(R u63 Z1566 63),Z2699,Z3915⟩,⟨(R u82 Z1011 82),Z1886,Z3087,Z4022⟩⟩,⟨⟨⟨Z346,Z4150,Z346,Z346⟩,Z1247,(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z638,Z1429,(R u63 Z2401 63),Z3801⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z3936 u56 56)⟩,⟨Z1064,(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4085 u48 48),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R u82 Z1120 82),Z2067,Z3328⟩,⟨(R (R Z509 u66 66) u73 73),(R u18 Z1305 18),Z2267,Z3633⟩,⟨Z715,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z926,(R u67 Z1781 67),Z2912,Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3463⟩,⟨(R u67 Z547 67),Z1355,Z2329,Z3718⟩,⟨Z751,Z1533,(R (R Z2646 u119 119) u123 123),Z3897⟩,⟨(R u18 Z972 18),(R Z1850 u104 104),Z2971,Z3985⟩⟩,⟨⟨⟨Z316,(R Z4138 u48 48),Z316,Z316⟩,Z1224,Z2175,Z3524⟩,⟨Z617,(R u32 Z1400 32),Z2368,Z3769⟩,⟨(R u32 Z789 32),(R u63 Z1572 63),(R (R Z2721 u55 55) u61 61),Z3919⟩,⟨Z1025,(R (R Z1903 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R Z401 u104 104),(R Z4154 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1256,Z2223,Z3589⟩,⟨Z654,Z1447,(R u128 Z2480 128),Z3810⟩,⟨(R Z829 u96 96),(R u34 (R Z1729 u2 2) 34),(R Z2779 u56 56),Z3943⟩,⟨(R (R Z1075 u69 69) u81 81),Z1958,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4103,(R u67 Z139 67),(R u67 Z139 67)⟩,Z1130,Z2080,Z3337⟩,⟨Z518,(R u82 Z1322 82),Z2281,Z3644⟩,⟨Z721,(R u32 Z1503 32),Z2598,Z3873⟩,⟨Z948,(R u67 Z1791 67),(R (R Z2935 u59 59) u61 61),Z3971⟩⟩,⟨⟨⟨Z287,(R Z4124 u48 48),Z287,Z287⟩,Z1182,(R u98 Z2145 98),Z3471⟩,⟨Z557,(R Z1367 u59 59),Z2349,Z3733⟩,⟨(R Z772 u111 111),Z1545,(R Z2670 u56 56),Z3906⟩,⟨(R u18 Z985 18),Z1866,Z2991,Z4005⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4142,(R u67 Z332 67),(R u67 Z332 67)⟩,(R Z1232 u96 96),(R Z2191 u59 59),Z3540⟩,⟨Z625,(R u32 Z1406 32),Z2378,Z3786⟩,⟨Z804,(R u32 Z1620 32),Z2736,Z3928⟩,⟨Z1038,(R u34 Z1910 34),(R u128 Z3116 128),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R Z405 u104 104),(R Z4158 u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1265,Z2239,Z3595⟩,⟨(R (R Z670 u69 69) u73 73),Z1464,Z2511,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2787,Z3951⟩,⟨(R u18 Z1083 18),Z1973,(R u128 (R u127 Z3295 127) 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z4107,(R u67 Z175 67),(R u67 Z175 67)⟩,(R Z1151 u55 55),Z2091,Z3424⟩,⟨Z525,(R u82 Z1329 82),(R Z2302 u61 61),Z3686⟩,⟨Z725,Z1510,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z952,(R u34 Z1802 34),Z2958,Z3975⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4129 u56 56),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1196 32),(R u98 Z2154 98),Z3493⟩,⟨Z590,(R (R Z1390 u95 95) u123 123),Z2357,Z3739⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 (R u32 Z1557 32) 63),Z2680,Z3911⟩,⟨(R u82 Z1007 82),Z1874,Z3001,Z4013⟩⟩,⟨⟨⟨Z336,(R Z4146 u56 56),Z336,Z336⟩,Z1236,Z2198,Z3559⟩,⟨Z632,(R u32 Z1413 32),(R u63 Z2394 63),Z3794⟩,⟨Z810,(R (R u32 Z1630 32) u64 64),(R Z2749 u119 119),Z3932⟩,⟨Z1048,(R u34 Z1922 34),Z3195,Z4034⟩⟩,⟨⟨⟨(R u1 Z421 1),(R Z4163 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1285 u73 73) u81 81),Z2253,Z3614⟩,⟨Z694,(R Z1473 u61 61),(R (R Z2537 u81 81) u97 97),Z3837⟩,⟨(R u82 Z909 82),Z1751,Z2801,Z3956⟩,⟨(R u82 Z1103 82),(R (R Z2006 u104 104) u111 111),Z3317,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
