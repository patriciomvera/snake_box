import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2533051 : Store4 := (node (node (node (node (node (lf 155655) (lf 16308936883) (lf 123709890977949) (lf 3506497)) (node (lf 3422773267) (lf 139100906021045) (lf 16712016073) (lf 3211639)) (node (lf 2214797329) (lf 129206509478091) (lf 7852679219) (lf 12482723870)) (node (lf 102815948431499) (lf 123709085524113) (lf 1139544861982818492) (lf 16241279043))) (node (node (lf 2885902347) (lf 16443187381) (lf 9298167940976811278492) (lf 3342667)) (node (lf 50031738724379) (lf 175925618933792) (lf 1071986469458493610) (lf 9663873040)) (node (lf 368681) (lf 7315628109) (lf 68727329415221) (lf 548899)) (node (lf 7315267629) (lf 5973385299) (lf 3457297) (lf 131956025983066))) (node (node (lf 95118293082253) (lf 8120639529) (lf 13060808269526108487714) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 125358554317000) (lf 139104396091597) (lf 10469212184)) (node (lf 11745435815) (lf 131405666967751) (lf 9298276040562678857908) (lf 16644333688)) (node (lf 1360112928808026126) (lf 66526963769417) (lf 3178789) (lf 16242221170))) (node (node (lf 95667176464522) (lf 855787295844221082) (lf 15637995687) (lf 3391851)) (node (lf 157232243359758) (lf 14027399367) (lf 1958095) (lf 10940022812)) (node (lf 12416589993) (lf 62128917192777) (lf 16712106168) (lf 113262180548666)) (node (lf 132503030849709) (lf 1810525) (lf 3457327) (lf 132503030849709)))) (node (node (node (lf 1335435) (lf 1482805) (lf 121510733389981) (lf 3195205)) (node (lf 29138736029715) (lf 139100905971869) (lf 136905372803241) (lf 3342711)) (node (lf 10805805200) (lf 129207314800843) (lf 7718199347) (lf 15033171998)) (node (lf 129204361715851) (lf 8855378520966094717072) (lf 3187075) (lf 123159127523406))) (node (node (lf 10403045515) (lf 12416606375) (lf 53332287299617) (lf 3490127)) (node (lf 50029859659787) (lf 811075) (lf 62129722712141) (lf 95667175669776)) (node (lf 1417379) (lf 15906480331) (lf 139104933028083) (lf 14630469667)) (node (lf 15906218155) (lf 5973385237) (lf 3375385) (lf 15033213024))) (node (node (lf 43431850270727) (lf 16711622825) (lf 827491) (lf 3473761)) (node (lf 121508719730843) (lf 13893181639) (lf 9298240007368016167116) (lf 12482723864)) (node (lf 3288670247) (lf 1071971074416623758) (lf 8121131113) (lf 11677491246)) (node (lf 8781505959783715618958) (lf 51133398212635) (lf 3309861) (lf 16913309820))) (node (node (lf 82209907429036952849072140) (lf 4094124085) (lf 130857454813382) (lf 3244397)) (node (lf 2214846493) (lf 14027399305) (lf 1657386792527921200) (lf 113260167282716)) (node (lf 15637881001) (lf 132505178595533) (lf 1711436585663037532) (lf 15369453626)) (node (lf 132503030833297) (lf 53332555816989) (lf 3309875) (lf 132503030833297)))) (node (node (node (lf 2617368583) (lf 4094107701) (lf 139103322218701) (lf 3342661)) (node (lf 48932092846089) (lf 1135011022027194524) (lf 1630362445917470794) (lf 3219847)) (node (lf 352291) (lf 1053962173398221003) (lf 133605898215603) (lf 16107044894)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 3293443) (lf 131955220676686))) (node (node (lf 13624369291) (lf 1515687) (lf 1585320401054597152) (lf 3293523)) (node (lf 120407060603019) (lf 696397) (lf 110016382146554406048989228) (lf 119856431841296)) (node (lf 1876137) (lf 14832738445) (lf 139104664576181) (lf 1876131)) (node (lf 12684992653) (lf 14295916693) (lf 3391773) (lf 133055940280416))) (node (node (lf 25840603750411) (lf 1414163272303001642) (lf 1876195) (lf 3195235)) (node (lf 8117288054694580748428) (lf 1646665) (lf 9298240007367613317292) (lf 15033171992)) (node (lf 3288670217) (lf 62127843434573) (lf 8121032761) (lf 11677769774)) (node (lf 3288719401) (lf 1558295504352788506) (lf 3309863) (lf 138554169589866))) (node (node (lf 114910844690577) (lf 33539064504349) (lf 130857051930790) (lf 3408241)) (node (lf 53328528793625) (lf 50033081294923) (lf 1085498367919587536) (lf 128653330300956)) (node (lf 32438747488267) (lf 114912858284177) (lf 139104664527069) (lf 136351925076026)) (node (lf 1080961229026328720) (lf 53332555767837) (lf 3506491) (lf 1080961229026328720)))) (node (node (node (lf 13423149193) (lf 12416622771) (lf 139103053652125) (lf 3162443)) (node (lf 17044376608787) (lf 4094042145) (lf 131407546245291) (lf 3473789)) (node (lf 1400995) (lf 1679437) (lf 133605831098546) (lf 11677319203)) (node (lf 3020251149) (lf 133605361361107) (lf 3514795) (lf 123159932829786))) (node (node (lf 95117487743115) (lf 104465954128038) (lf 15101296800) (lf 3473755)) (node (lf 119857237680266) (lf 1876169) (lf 132507057873069) (lf 131951059927056)) (node (lf 1026919682631073954) (lf 1504246261309063182) (lf 136905641074869) (lf 16107462768)) (node (lf 1433647) (lf 1098999269653364884) (lf 3440927) (lf 15705350250))) (node (node (lf 43433863667727) (lf 103916399648923) (lf 16040927459) (lf 3211625)) (node (lf 1288047087694594062) (lf 7047094345) (lf 16175194287) (lf 16241279000)) (node (lf 11879653543) (lf 53331750412305) (lf 13872496542763149099064) (lf 133052584837166)) (node (lf 7583703085) (lf 120960977617050) (lf 3244331) (lf 136355683172466))) (node (node (lf 7674638256168252850316) (lf 8389107757) (lf 13282196222757233557544) (lf 3539313)) (node (lf 18143888220177) (lf 99739700883462732043010058) (lf 1085497268139327664) (lf 138548935098396)) (node (lf 90068884532266470469812234) (lf 132506252353741) (lf 139104597409980) (lf 15033172035)) (node (lf 63225878454323) (lf 105181121517887267174711324) (lf 3350935) (lf 63225878454323))))) (node (node (node (node (lf 286727) (lf 133603213615283) (lf 139103053766869) (lf 3522881)) (node (lf 5570256915) (lf 103916399599773) (lf 16712016041) (lf 3252619)) (node (lf 6509830169) (lf 113813212455051) (lf 64329148424243) (lf 548894)) (node (lf 129204227498123) (lf 132505178546321) (lf 1958079) (lf 16643981379))) (node (node (lf 9597722763) (lf 16443220149) (lf 9298154428528259072156) (lf 3359055)) (node (lf 32437673615379) (lf 581699) (lf 1071985919098699946) (lf 85771570872336)) (node (lf 434217) (lf 7315496973) (lf 68727597867093) (lf 1335363)) (node (lf 7315365933) (lf 7852433491) (lf 3490065) (lf 133055537627226))) (node (node (lf 112710479126669) (lf 8120639513) (lf 16309379299) (lf 3375457)) (node (lf 103914654638235) (lf 1630279) (lf 139104396091565) (lf 245784)) (node (lf 1384615) (lf 1071971074416656582) (lf 991347) (lf 16912449571)) (node (lf 105015240155307) (lf 53332287234073) (lf 3195173) (lf 16643981413))) (node (node (lf 113259362508938) (lf 855787295844155546) (lf 16040878279) (lf 3457387)) (node (lf 1318945) (lf 15638012103) (lf 1958063) (lf 95667980976156)) (node (lf 11879653513) (lf 53331750363153) (lf 136905574121656) (lf 119859250413626)) (node (lf 97318524493969) (lf 53332555817045) (lf 3506479) (lf 97318524493969)))) (node (node (node (lf 1327242) (lf 3825639475) (lf 139103053766813) (lf 3227973)) (node (lf 10182981059645284720658) (lf 139100905906333) (lf 136904835670185) (lf 3424633)) (node (lf 15033704604) (lf 120410416439435) (lf 63228563054643) (lf 827422)) (node (lf 129205167022219) (lf 8855446076609772716176) (lf 3195139) (lf 13825253454))) (node (node (lf 11476787339) (lf 1515699) (lf 1585320401323098192) (lf 3539279)) (node (lf 50031738740763) (lf 598083) (lf 68726792478797) (lf 102264245534736)) (node (lf 1482915) (lf 14832771277) (lf 136905641320661) (lf 14631067738)) (node (lf 12685025453) (lf 6241820693) (lf 3424537) (lf 15369764960))) (node (node (lf 25840603766799) (lf 136351858458792) (lf 860261) (lf 3490145)) (node (lf 121508719763613) (lf 13893181639) (lf 9298240007368016167084) (lf 548888)) (node (lf 3825541159) (lf 1071970524325265550) (lf 8121131097) (lf 113261375242286)) (node (lf 8781505959233624260750) (lf 1558296054712647754) (lf 3326245) (lf 131957099724906))) (node (node (lf 82209907429036952849072136) (lf 4094124077) (lf 130857454813350) (lf 3309933)) (node (lf 53328528793629) (lf 15638012041) (lf 1657386792527724592) (lf 119857237147676)) (node (lf 15637749897) (lf 114912858316945) (lf 1711436585663037500) (lf 128655343566906)) (node (lf 132503030800529) (lf 51133398229021) (lf 3211577) (lf 132503030800529)))) (node (node (node (lf 4764852231) (lf 3825639445) (lf 123709890863261) (lf 3162439)) (node (lf 10330573028833030774804) (lf 1564859) (lf 1630362445917470762) (lf 3375485)) (node (lf 417827) (lf 981897982156300426) (lf 134156727894226) (lf 16241279006)) (node (lf 1417261) (lf 12470512450370236071954) (lf 3326211) (lf 133054732320846))) (node (node (lf 13624500363) (lf 1564851) (lf 123709890896033) (lf 3342675)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 1482925) (lf 15906480269) (lf 134706483601589) (lf 15704342563)) (node (lf 15906349229) (lf 16443482325) (lf 3522845) (lf 136354475212896))) (node (node (lf 43432789794827) (lf 1414163272303001626) (lf 1908965) (lf 3309923)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 16175194347) (lf 1875992)) (node (lf 7046832169) (lf 53331750412361) (lf 8120901689) (lf 15369355310)) (node (lf 3288719377) (lf 121510733439179) (lf 3326247) (lf 133057014022256))) (node (node (lf 6493974569610265067656) (lf 68723570860061) (lf 1908841) (lf 3457393)) (node (lf 2214846481) (lf 58829979639883) (lf 1085498367919587504) (lf 131951865233436)) (node (lf 58827831894059) (lf 132506252353743) (lf 139104664395965) (lf 138550948364346)) (node (lf 1080961229026295952) (lf 68725987057741) (lf 3522875) (lf 1080961229026295952)))) (node (node (node (lf 1138699) (lf 12685058227) (lf 9298167940976811344076) (lf 3195211)) (node (lf 17044376608779) (lf 175925887434800) (lf 130307900334251) (lf 3506557)) (node (lf 1466531) (lf 6241755211) (lf 2007157) (lf 11678277678)) (node (lf 7315234859) (lf 16309248211) (lf 3547567) (lf 14630559834))) (node (node (lf 112709673787531) (lf 1515577) (lf 15101198496) (lf 3490139)) (node (lf 119859250954395) (lf 1745101) (lf 139104127639757) (lf 133050571571216)) (node (lf 1368103) (lf 1504246261309030414) (lf 9298276040563618513076) (lf 16241279011)) (node (lf 1360113478899417126) (lf 1728711) (lf 3473695) (lf 16107044965))) (node (node (lf 96216999387275) (lf 102816351084699) (lf 15638225095) (lf 3309929)) (node (lf 157232310509594) (lf 5436416009) (lf 1958123) (lf 16643981336)) (node (lf 12416524455) (lf 62127843434513) (lf 136905641238713) (lf 136351119769646)) (node (lf 7583703081) (lf 120960977551514) (lf 3326251) (lf 138554706460786))) (node (node (lf 7674638256168252850312) (lf 8389107741) (lf 16712081641) (lf 3309941)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 1990771) (lf 286750)) (node (lf 102816082665643) (lf 123709085556881) (lf 139104597278908) (lf 1876035)) (node (lf 63225878437907) (lf 123709890978005) (lf 3375425) (lf 63225878437907))))) (node (node (node (node (lf 548871) (lf 16308986035) (lf 121510733455517) (lf 3547567)) (node (lf 5570453523) (lf 139100906021037) (lf 15638012073) (lf 3277175)) (node (lf 6509830161) (lf 129207314784459) (lf 7718330451) (lf 13825064990)) (node (lf 102816082649227) (lf 132506252353681) (lf 1949886) (lf 16912449603))) (node (node (lf 10403029131) (lf 16443154581) (lf 1843297) (lf 3408207)) (node (lf 50029859659795) (lf 614467) (lf 1941613) (lf 9663922192)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 68727597867061) (lf 13825064995)) (node (lf 11879686315) (lf 6241853525) (lf 3424531) (lf 136354072559706))) (node (node (lf 112711552868493) (lf 11511308765289616048152) (lf 1089999767986790562) (lf 3408225)) (node (lf 121506840682651) (lf 43435608825863) (lf 132507057627309) (lf 1335320)) (node (lf 1433767) (lf 936862535504150670) (lf 25099698290) (lf 16912769148)) (node (lf 8781505959783715651750) (lf 66526963769369) (lf 3227941) (lf 16644874360))) (node (node (lf 113261375783055) (lf 855786745484361882) (lf 16040878247) (lf 3506539)) (node (lf 18144022470681) (lf 13490512009) (lf 16040714415) (lf 102265050841116)) (node (lf 15637815465) (lf 62128917192721) (lf 16712007864) (lf 123157785346106)) (node (lf 132503030849705) (lf 53332555817037) (lf 3522863) (lf 132503030849705)))) (node (node (node (lf 2617319431) (lf 4094074931) (lf 139103322218709) (lf 3260741)) (node (lf 14228553877) (lf 851282596235411612) (lf 9150666052578913616040) (lf 3449251)) (node (lf 15033704592) (lf 129206509461643) (lf 134706483716307) (lf 1875998)) (node (lf 6862972516324592599178) (lf 1728595) (lf 3227907) (lf 15369617486))) (node (node (lf 13624270987) (lf 12819308711) (lf 1585320401323098144) (lf 3162451)) (node (lf 85231410240267290920763402) (lf 630857) (lf 68726792478765) (lf 9664225296)) (node (lf 1417385) (lf 15906513101) (lf 136905641320629) (lf 15033172003)) (node (lf 11879686285) (lf 14832804051) (lf 3490073) (lf 128657893703776))) (node (node (lf 43432789811215) (lf 1531963) (lf 893029) (lf 3514795)) (node (lf 121508719730829) (lf 1646791) (lf 8855504637150434525356) (lf 13825064984)) (node (lf 7046766631) (lf 1712209) (lf 8121131065) (lf 119858445107246)) (node (lf 1450033) (lf 1558296054712647706) (lf 3162407) (lf 133056611369066))) (node (node (lf 114909770817679) (lf 4094124061) (lf 127558517047462) (lf 3285391)) (node (lf 18144022437905) (lf 1044949476249747592) (lf 1657386792259289136) (lf 123155772080156)) (node (lf 1400875) (lf 123709085573321) (lf 1711436585662906428) (lf 131953878499386)) (node (lf 797232803100295312) (lf 68725718605853) (lf 3359035) (lf 797232803100295312)))) (node (node (node (lf 9740205152083657170950) (lf 7852204085) (lf 139103322218653) (lf 3211591)) (node (lf 10330573028833030774792) (lf 12819325103) (lf 1630362445917274154) (lf 3391869)) (node (lf 811043) (lf 1053955576194228362) (lf 134156727894194) (lf 16643981342)) (node (lf 3288703019) (lf 14698586323) (lf 3350935) (lf 136353267253326))) (node (node (lf 7453250302387237781643) (lf 1466535) (lf 15101296848) (lf 3359067)) (node (lf 120409073868939) (lf 1679561) (lf 139104396091627) (lf 15369109520)) (node (lf 1876141) (lf 1695823) (lf 139104933028053) (lf 15704809578)) (node (lf 15906218125) (lf 14832803989) (lf 3359007) (lf 138553498501216))) (node (node (lf 25840603750407) (lf 1414163272302936090) (lf 1941733) (lf 3342691)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 1974511) (lf 15704342552)) (node (lf 3825541129) (lf 62127843434569) (lf 66528306077785) (lf 128654538260526)) (node (lf 7583703087) (lf 120960977617098) (lf 3162411) (lf 136355548954736))) (node (node (lf 7674566190327676371080) (lf 8389107765) (lf 66528037642313) (lf 3482023)) (node (lf 53328528793617) (lf 50033081278475) (lf 1085498367919390896) (lf 133051376877596)) (node (lf 58827831861259) (lf 123709085573265) (lf 139104127525053) (lf 13825065027)) (node (lf 1080961228892078224) (lf 53332555702301) (lf 3277117) (lf 1080961228892078224)))) (node (node (node (lf 1812062219) (lf 16443154611) (lf 8265136760400524181660) (lf 3244363)) (node (lf 32437673631771) (lf 175925887434784) (lf 1071986469458690250) (lf 3539325)) (node (lf 1859747) (lf 7315529805) (lf 68727597867123) (lf 12482723875)) (node (lf 4094042157) (lf 133055538430163) (lf 3383707) (lf 15369715802))) (node (node (lf 95118293049483) (lf 3825639449) (lf 123709823778976) (lf 3539291)) (node (lf 1286173) (lf 1876173) (lf 139104127639725) (lf 136349106503696)) (node (lf 1324080283297005574) (lf 1504245711217672206) (lf 9150688575524852891828) (lf 16241680498)) (node (lf 1360113478899417102) (lf 1720518) (lf 3490079) (lf 16108003440))) (node (node (lf 113809185431691) (lf 7010609527555859234970) (lf 16040927431) (lf 3342697)) (node (lf 1288047087694594062) (lf 7047159881) (lf 16040943823) (lf 16912449560)) (node (lf 11342766217) (lf 62128917192781) (lf 16712106216) (lf 138550143057966)) (node (lf 7583703057) (lf 990912328639266970) (lf 3359023) (lf 138555109113976))) (node (node (lf 7674638256168252833928) (lf 95509714816837451367415836) (lf 16175145161) (lf 3342709)) (node (lf 2214830097) (lf 99740291233316286277107722) (lf 7852679267) (lf 1335326)) (node (lf 96218878664843) (lf 132505178579089) (lf 139104060407996) (lf 15704342595)) (node (lf 11289920812058490978322) (lf 123709890977997) (lf 3408193) (lf 11289920812058490978322))))) (node (node (node (node (lf 9518817198302440800262) (lf 1089973376486105250) (lf 139103053766861) (lf 3178821)) (node (lf 10109185075051814354963) (lf 139100906021021) (lf 136905372803273) (lf 3309943)) (node (lf 123705863938193) (lf 120410282221707) (lf 7718330419) (lf 14630469662)) (node (lf 129205167055019) (lf 8265082710607389065360) (lf 3162371) (lf 119860592590926))) (node (node (lf 11476770955) (lf 12819308723) (lf 53332555735073) (lf 3457359)) (node (lf 32437673615371) (lf 680003) (lf 68727060930667) (lf 10939924496)) (node (lf 1384611) (lf 14832738507) (lf 112434528969722038816768052) (lf 13825761358)) (node (lf 12684992683) (lf 7852466261) (lf 3277077) (lf 138553095848026))) (node (node (lf 1171471) (lf 16711622837) (lf 1876069) (lf 3440993)) (node (lf 103914386186389) (lf 1468213065706651654) (lf 139104127393965) (lf 11677319192)) (node (lf 1384489) (lf 1071971074416656526) (lf 2039929) (lf 102266258800686)) (node (lf 8781505959783715651726) (lf 1794139) (lf 3260709) (lf 16912449637))) (node (node (lf 1187857) (lf 1548349) (lf 16040648871) (lf 3539307)) (node (lf 18144022470673) (lf 15638077641) (lf 1657386792527921232) (lf 10469531676)) (node (lf 12416524425) (lf 123709085573325) (lf 2072701) (lf 12483076154)) (node (lf 132503030849681) (lf 68725987057755) (lf 3162419) (lf 132503030849681)))) (node (node (node (lf 4764803079) (lf 7852171315) (lf 123709890928797) (lf 3293509)) (node (lf 48932092846101) (lf 1135011022429913260) (lf 1925227) (lf 3187075)) (node (lf 319523) (lf 129207314768011) (lf 134706483585203) (lf 15704342558)) (node (lf 8633859947400709554314) (lf 63228026200147) (lf 3260675) (lf 128656685744206))) (node (node (lf 11476885643) (lf 1564857) (lf 1585320401323032608) (lf 3277139)) (node (lf 102814874558603) (lf 696393) (lf 68727060930637) (lf 113259361976336)) (node (lf 1482921) (lf 15906611405) (lf 139104664576213) (lf 15033720928)) (node (lf 15906250925) (lf 16443416787) (lf 3244315) (lf 131956428636256))) (node (node (lf 43433863553039) (lf 33539064422427) (lf 958565) (lf 3539297)) (node (lf 6936696433977169445004) (lf 1695943) (lf 9298226494919463764140) (lf 14630469656)) (node (lf 3825606697) (lf 53331750412365) (lf 8121032793) (lf 123156980039726)) (node (lf 3288719405) (lf 1558296054712582170) (lf 3211559) (lf 136355146301546))) (node (node (lf 114910844559501) (lf 8389107771) (lf 130857454583974) (lf 3375473)) (node (lf 2214846489) (lf 1663051) (lf 132507057856721) (lf 15369207836)) (node (lf 58827831877675) (lf 132505178595529) (lf 1711436585126035516) (lf 133053390143546)) (node (lf 1080961229026328744) (lf 68725987057749) (lf 3391803) (lf 1080961229026328744)))) (node (node (node (lf 110512261177481) (lf 4094074901) (lf 139103053717661) (lf 3342663)) (node (lf 1269787) (lf 1564847) (lf 1630361895557480490) (lf 3416479)) (node (lf 1368227) (lf 1053962173263995018) (lf 134156727763122) (lf 16912449566)) (node (lf 4094009387) (lf 16309199059) (lf 3482023) (lf 138552290541646))) (node (node (lf 86321394720907) (lf 1564839) (lf 123709823778976) (lf 3391835)) (node (lf 102265051635850) (lf 1745097) (lf 132507057873101) (lf 128652524994576)) (node (lf 1876149) (lf 1504246261309063238) (lf 139104933028021) (lf 16107044899)) (node (lf 8707709976289488486540) (lf 16443416725) (lf 3408159) (lf 15704342629))) (node (node (lf 43432789794823) (lf 1414162721943142426) (lf 2007269) (lf 3178857)) (node (lf 8117414157133615890572) (lf 5973352521) (lf 16175194319) (lf 16107044888)) (node (lf 7046897705) (lf 62128917192783) (lf 66527500640313) (lf 131953073193006)) (node (lf 62125695688721) (lf 990912328639266970) (lf 3195179) (lf 138554572243056))) (node (node (lf 7674638247921714299016) (lf 4094009373) (lf 66528037642281) (lf 3506545)) (node (lf 6509830175) (lf 58829174300683) (lf 1085498367650955440) (lf 136349911810076)) (node (lf 90067113590792198824411146) (lf 132505178595473) (lf 139104597410012) (lf 14630469699)) (node (lf 1466419) (lf 68725987057693) (lf 3326269) (lf 1466419)))) (node (node (node (lf 5033287691) (lf 12685090997) (lf 9298167940976811344028) (lf 3293515)) (node (lf 50029859676187) (lf 175925887369248) (lf 1071986469458690218) (lf 3383707)) (node (lf 368675) (lf 5436448781) (lf 68727329415253) (lf 12483584058)) (node (lf 3288702989) (lf 1744981) (lf 3293449) (lf 128657491050586))) (node (node (lf 112710479093899) (lf 3825541145) (lf 1859683) (lf 3244381)) (node (lf 85837127663781805736280084) (lf 1876181) (lf 130307900154029) (lf 138548129792016)) (node (lf 11745435815) (lf 114912858300615) (lf 9298262528114529304756) (lf 16643981347)) (node (lf 1360113478899384334) (lf 53332287332377) (lf 3522847) (lf 16241279077))) (node (node (lf 113811198697611) (lf 855787295844221098) (lf 16040927399) (lf 3359083)) (node (lf 157232310509582) (lf 5973286921) (lf 16040943791) (lf 10469228572)) (node (lf 15637749927) (lf 53331750395921) (lf 136905574121656) (lf 12482797626)) (node (lf 97318524526737) (lf 120410617757850) (lf 3408175) (lf 97318524526737))) (node (node (lf 5570207763) (lf 103916399665309) (lf 16175145129) (lf 3162487)) (node (lf 6509830173) (lf 120410416455883) (lf 7852679251) (lf 11677319198)) (node (lf 129204361732267) (lf 132506252353737) (lf 1139544861982818492) (lf 16107044931)) (node (lf 12550840499) (lf 139103322218715) (lf 3473729) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca3efc39b0779 0x75435447e1889a 0xd5c19b47e383ba 0x1f9e16183bc8fcb) (w 0x16d23f4c7e309d9 0x1fb62fd87eb8d3e 0xa7a3f7c69f0bf5 0xf1436b47f18fda)) (q (w 0x36a3f9c7d50f5e 0x1dc407b87f58156 0x1823fbc7a50e2a 0x166c30147f98056) (w 0x18023fec2a10ff7 0x1ffe2de82a10b32 0x1d92345c68d0d15 0x110c23448018156))) (q (q (w 0x201634f85dc9007 0x190a403c0f70861 0x202e06f88098fd6 0x1a922f6c69f0bd9) (w 0x1722406c71106ca 0x203e092860f0c82 0x41421848118566 0x20563f785dc9027)) (q (w 0x123240bc30907a9 0x1a7c337481982be 0xdac1b882c09037 0x207e18182c0903b) (w 0x19a2410c59b0b7d 0xacc259860b0d06 0x168e32685a28967 0x19ba411c1870395)))) (q (q (q (w 0x7541504825900a 0x178433a85ba904f 0x20ae13686f29053 0x20b614e826d0dd5) (w 0x3dc417c0ab01b9 0x20ce0b981bc9063 0x1aca41ac6ff0e02 0x13b241bc0f701e6)) (q (w 0x19bc15084310aae 0x2a2abc5fb0c86 0xdd41a448398236 0x150c22187a29077) (w 0x170434785e6907b 0xa6a2f3c12503fa 0x8842a0483f84de 0x210e41480dc9083))) (q (q (w 0x21160d381a90af1 0x13c2423c5ed0bf5 0x17840df4849896a 0x212e06f85bb0b2e) (w 0x37a426c14508d5 0x214614f884f8fda 0x1912429c80b085d 0x1a4a42ac6950d2e)) (q (w 0x193432548578b3a 0x10bc42dc60110b3 0x189a42fc29f10bb 0x17740df46278cea) (w 0xa7c2eec5fb0b3a 0x1674311833a90c3 0x10ea432c64310c7 0x1934314486786fe))))) (q (q (q (q (w 0x16d2434c5e30c53 0x2024217486b90ae 0x1a5434b85fc90db 0x1664325842e90df) (w 0x1664300829e90e3 0x2c400548738c96 0x21de34f863490eb 0x16642f848798c86)) (q (w 0x21f634b85ee90f7 0x21ec31d487f8b6e 0x1c7c43a876290f7 0x1cae395800a90eb) (w 0x21d643a80b3015e 0x2a440c8770d25 0x1cbc00548838e8a 0x1c7e38f800a8e5f))) (q (q (w 0x4942d3866d0b8d 0xdb4160408b8116 0x10e421d8411081a 0x221616783428b4f) (w 0x221e208840d0581 0x222620382ff07b5 0x1c22445c1450389 0x165c2f0488d90be)) (q (w 0x115c14685788bc3 0x223e09a813708aa 0x2a448c3670581 0x94a398c2c10e62) (w 0x115c2bb489383ee 0x206c2da489588aa 0x13b42cd86788b6b 0x1792301c603112f)))) (q (q (q (w 0x138c2c248998b36 0x227620382c09137 0x16f234ac6970d29 0x1a442e145998b32) (w 0xaca2dec1250bd6 0x115c2bc45eb8c0e 0x1d1409c489f88aa 0x16542e547458f92)) (q (w 0x84c4074595824a 0xa40e545cb8566 0x98c12f82290016 0x1582114c29302f6) (w 0x115c28a480f8a52 0x130427848a188a2 0x218e43185fa9147 0x188a452c5290a29))) (q (q (w 0x110c24f485790ae 0x22a60a281c8914f 0x190c455c69f0c45 0x22be34b8636915b) (w 0xd22458c47b0fad 0x14a42ae48b3859e 0x22de31385ba916b 0x130427a48b98676)) (q (w 0x22f645c80de9177 0x18245fc6ff0e96 0x23061a48343005a 0x11ba461c30b07a9) (w 0x72a462c14509c6 0x9b437c48c7828a 0x9b43b748c984de 0x9ec3ae48cb8dea)))))) (q (q (q (q (q (w 0x1ffc06f48cd8dc6 0x1f0c2de8244919f 0x16f638d800a848b 0x144a393c7270015) (w 0x13da468c45108ae 0x234e2c1815902be 0x235622984570abd 0x111246bc5970ce5)) (q (w 0x1e6246cc0310942 0x236e37687b507da 0x23760d381b30941 0x237e15b82bb0715) (w 0x95232fc69f0cbd 0xa82470c27302e6 0x177415048e383a6 0x239e41284e891cb))) (q (q (w 0x23a6013802b00e5 0xf641ef83270629 0x23b60b081ec91d7 0x1a4a477c86f0539) (w 0x115426748f18cbe 0x23d6347858691e7 0x23de0de8815053d 0x161e2c48587000d)) (q (w 0x6422c4c6950ce1 0x1a5c2ef48f9834a 0x211c12a45df8bde 0x1dc40b9875a8bdf) (w 0x23ee1b782c0908f 0x1a4a2cdc59b0be5 0xc425145f38bda 0x12942b548fd805e)))) (q (q (q (w 0xac01684a291ff 0x240e25a849e9203 0x17fa311c81b0c45 0xa842cbc6730b2e) (w 0x15ea40dc4eb0ce7 0x12d42bb490584ce 0x100e201889c920f 0x198a44ec8e70379)) (q (w 0x88c2bb46638cea 0x5cc24a49098afa 0x198634b86609217 0x13c2486c4a50af9) (w 0x20940de490f88fa 0x24461d9857c904b 0x18b6303868f0c59 0x181c30cc68f0c31))) (q (q (w 0x10d2489c2b305f2 0x74c35c491586e6 0x6e40ea89178eae 0x245e3f189169233) (w 0x157248dc4a70add 0xe6c1ef491d88e6 0x248625384ea923f 0xd2a473c8e7037d)) (q (w 0x2212491c4e1059e 0xff4160488589c2 0x249e1648342924b 0xa32494c13303e9) (w 0x4b4125492b8356 0x24be1d682c0925b 0x15742b282210a7d 0x24961fd89249263))))) (q (q (q (q (w 0x7c60f9812d03e1 0x7ce239851b0ab9 0x8ec499c4730ac9 0x22461b68890926b) (w 0xd0a412c82509d5 0x179249bc4d706e6 0x1b1400545e5912e 0x1674349856e8d8b)) (q (w 0x1c47a86068b3b 0x88c2a046078566 0x49c00548978ae6 0x23d61bf82c0824f) (w 0x24e62ae84571261 0x24ee21d832b0871 0x15f249ec20504c9 0x74c3a5493f84ce))) (q (q (w 0x250648b84d70d5e 0x1082439c8730859 0x10c220fc41f0576 0x193433b442186ca) (w 0x101c18283da9287 0x251e1d98512928b 0x252626e83090685 0x1582245c48b0ab9)) (q (w 0x1da4a5c55d02d2 0x229a4a6c32b0662 0xc9c1ec48a789b6 0x1a5c2db494f87be) (w 0x254e43f80dc92a3 0xbc617882f50c0d 0xbd617382e108dd 0x952303c4430a25)))) (q (q (q (w 0x6cc2bb495590fe 0xf54018831492af 0x9ec14e431587b2 0x874287853c92b3) (w 0x10e408383888a1f 0x256e15d82b7086a 0x18d2267c32f099d 0x25761e5859d8b3a)) (q (w 0xd5c19c88ad0855 0x2586253849092bf 0x13da172c2e50031 0x254431b496388f6) (w 0x2ac1e787f50c6f 0x23d61bc88f492a3 0x2596179809f079d 0x13dc27881af099d))) (q (q (w 0x2026404843092cf 0x27406d496981ba 0x25b6149858492d7 0x25be16083950625) (w 0x25c635080e70d81 0xf3a4b9c01900f9 0xa41a3497587ce 0x21e421649778062)) (q (w 0x1f8c1504979879a 0x164c2fc862092f7 0x127217dc00705f6 0x250c32546218976) (w 0x250e0ed84e88c97 0x250a4bec2050a29 0xe6c3a6447788ee 0x10c445683369287))))))) (q (q (q (q (q (q (w 0x260608286a892ff 0xce44c1c8b701bd 0x202640480da930b 0x1b8a4c3c35709cd) (w 0x11fc235498981fe 0xd4c218498b8286 0x263e1c286a8931b 0x1d744c8c2870dc5)) (q (w 0x1bfa4c9c3e707d2 0x1844159499581ee 0x265e437856e8c23 0x15724ccc34d085d) (w 0x9cc12944ef89de 0x139c325842a9337 0x1f9431184e6933b 0x8cc2c2499f86ae))) (q (q (w 0x110c28c84db1343 0x269612485649347 0x11aa4d3c35709d5 0x26ae24189a98286) (w 0xf344d6c879085d 0x1d1c37f80ab01ee 0xcb421a49af92da 0xb044d9c32f1363)) (q (w 0x26ba4dbc397136b 0x26be442874b06ae 0x1452113c2270a29 0xb024dcc52d0402) (w 0x182c15949bb872e 0x26f62a485688c17 0x26fe27385890ad1 0x26ba4e0c54f0a96)))) (q (q (q (w 0x12ec196875d07ce 0xe343a982c10652 0xe5c3ab84db1346 0x206423849af9346) (w 0x11cc273481988d2 0x268c4d789429387 0x268c3a989b6935f 0x15724d7c9af0e9e)) (q (w 0x12dc4dd49b788f6 0x26be4d18753135e 0x95a4ddc5290aed 0x23342b642578156) (w 0x271e08386a8938b 0xaca4e4c0ab079d 0x8742a0460f8c1e 0xa724e5c5130a32))) (q (q (w 0x37a4e6c24301f6 0x10ba2dfc6050b7e 0x274619c89cf915a 0x26443a349d3809a) (w 0xaca4c8c0ab013e 0x2194218462d8c5a 0x18ee326863a90cb 0x18d24eac0b507bd)) (q (w 0x27c37f47ef8fde 0x1274019831293af 0x90c36349d9893e 0x2776206857693b7) (w 0xf841f385770eb9 0x2786443857693bf 0x1c6e38d80330015 0x278e19383250869))))) (q (q (q (q (w 0x110c26d871b0939 0xef238dc9af114e 0x17cc2b648a7859e 0x279623d84f08be7) (w 0x18d434f86931389 0x1d74371809f079a 0x1a7e02680dc8c6b 0x22e602688b901b9)) (q (w 0x624e2c04d0d51 0x46c103415d82ba 0x81e22b853c8237 0x111229ec4570a7d) (w 0x4640c64445823a 0x64608c8190831b 0x14ea0c7c119031d 0x115c420453b88ae))) (q (q (w 0x150622b85408a7f 0x1232266c4550999 0x1154268448d88a6 0x132622a84c889a3) (w 0x23e2265c4550995 0x115c28748418232 0x225e1d988968a1f 0xbf2163c2a3058d)) (q (w 0xa9417c42fd854a 0x5e6088817885f3 0x149a23cc44b08f1 0x44c0fe4527889e) (w 0x12c622684b083fb 0x5da1c9c2a70725 0x43c09e41778222 0x110608a8440827b)))) (q (q (q (w 0x9122f3c1130bcd 0x103c4ad42458e7e 0xbee15282fa91f3 0xbc246cc11d11b1) (w 0x4a411442f1854a 0x16462c880068453 0x1a2c9c593000d 0x1634003458b8b16)) (q (w 0x1e2c780068b1b 0x492043c5a5010d 0x170c092458f8b82 0x17062e281248b4b) (w 0x4922e1c5c70249 0x182415941258b92 0xace30682b28b8b 0x15122e3c6850a89))) (q (q (w 0x1a1c2a245c98d02 0x183634485448c13 0x16c22a2c67f0a89 0x1a342d545b18d2e) (w 0x21e34680868b57 0x16b22d0c6750b41 0x18142d945ad8c9a 0x181634786128b67)) (q (w 0x17522e6c68f0b99 0x1a3c2a245d58d1e 0x184e34886508a8b 0x186a2ebc6910bad) (w 0x1a442c5461b8d22 0x169634885a48b17 0x16322e2c6910b89 0x1a0c2e0458d8d06)))))) (q (q (q (q (q (w 0x182e341860a8b83 0x170a003c66d000d 0x19b415945c38cda 0x167e320859e8567) (w 0x18c230fc6410c3d 0x19042c846318c82 0x183e320860e8b23 0x176a2e9c5f90ba5)) (q (w 0x17e42fb45db8bf2 0x164e2fc85928bef 0x2a08bc1170015 0x474005412b8256) (w 0x46608c800a823b 0x2a094c1290015 0x1bf400545f98e46 0x193639e800a8c83))) (q (q (w 0x2a328c7390015 0x1d04005466d8dc2 0x19fe39a800a8ceb 0x4e2005c6a70015) (w 0xaa422040098012 0x114422241398892 0x11161d7850e8883 0x2362287c457112d)) (q (w 0x22bc3124681805e 0x1a16050899a8d07 0xa72343c0091071 0xcbc27a468984da) (w 0x1a3e12182a08d1b 0xa42348c02f031d 0x69c0c74291834e 0xa7a0c7c26504c2)))) (q (q (q (w 0x165c27546978ff6 0x18dc06e46a7853e 0x1bf61d689468dc3 0x1c8e28a83af0a31) (w 0xcf439ac8b701b9 0x19bc0ee84ea8e73 0x1d0626a85848e7b 0xc5a44bc0dd0dfd)) (q (w 0xc5e1a48343005a 0x145c1de84631341 0xeb41d986fd08c7 0x1344c7875691b3) (w 0x198437f88bf12c2 0xef416183370c4a 0x10e43ae834d01c6 0xbcc231852f086a))) (q (q (w 0x1d5419a83150e9a 0x1c6c3a982c111b2 0x6bc4794463887e 0x1d2a45fc4f109ee) (w 0x1bfa231c463114e 0x208410287470fea 0xef416183370c56 0x1d2c18a874d05e6)) (q (w 0x10e40718435069a 0xb04231872311b2 0x229c38d87550ea6 0x236631b83d088c7) (w 0x15ec4a3c1b30999 0x118a4c7c9dd12b7 0x118e3a982c1072e 0xdd44cdc7e309d5))))) (q (q (q (q (w 0x9e42ca49a1869a 0x15bc44083ce93bb 0x279e13983ed0142 0x15ba4f4c52b136d) (w 0x165c14f49eb90d6 0x1f8c4d089ed84de 0xe5c45349a186ea 0xe144e2833893df)) (q (w 0xfb44b249c5869a 0x1a4c13d856e93e3 0x129c37f896510ee 0x27ce20986e307c2) (w 0xf3c46686970c79 0x135427a81cd13ae 0xcac37189f30eae 0x159c1f0832f0826))) (q (q (w 0x1a5e49d80e305e6 0x13419c88ab0e79 0x1aa43ab84a70dfe 0x10d41a6837b06f2) (w 0x124234bc2f30d2e 0x272c39ec65f087e 0xfb42ce896493af 0x16762b386e3119a)) (q (w 0x1f8c121835b1035 0x38c08386c70d52 0x1d5434b84629037 0xc9c44246978e36) (w 0xa7a4fac367086a 0x27d43a54997932e 0x195234bc4630d2e 0x15aa4fac1390b26)))) (q (q (q (w 0x167437f49f78b12 0x15bc43580dc8b3b 0x254e4a9825490d7 0x16f24fcc5930c65) (w 0xe3428b49fb8012 0xce24ffc1f713fb 0x280602687358e6a 0x24ec07186ff1322)) (q (w 0x15f43a582f30d52 0xd341bd832d06ce 0x1d74208871b0eaa 0x1cd21b3c4630d2e) (w 0x10d2501c04d06b6 0x1a5c3ae841106ce 0x3b4501436788c6 0x281623d89668d2f))) (q (q (w 0x13dc25281cd132d 0x12424cbc47b09e2 0xe6c1ea4a078cc2 0xff4505c3251413) (w 0x283623183670e9a 0xd9c3a683fd0869 0x10d21b3ca0d08c6 0x15b2231c3fd1416)) (q (w 0xe441784a0b8d2a 0x2836161833685e3 0xf32507c7fb0539 0x215c19b4a119102) (w 0x215e25382f30ad2 0x1d64509c5430eb5 0x189250bc367142b 0xbcc4ae4a07940e)))))))) (q (q (q (q (q (q (q (w 0x8bc2c24a19894e 0x15842ae83bd08ba 0x1d4c16083b3075a 0x18dc1e64a1b942e) (w 0x284508856c943b 0x140c1e64a1184e6 0xa7250fc56d0d0a 0x288e06d8a218fda)) (q (w 0x28962738623066d 0xef2513c2930e8d 0x6a42684a29941a 0x2762516c4a31457) (w 0x183c3354a2f896a 0x16f2335c1a30962 0xc42de4a31805a 0xe54519c3d507b2))) (q (q (w 0x271445b869e946b 0x28424e2c3850d52 0x1a542b54a1187da 0x28e625384e6946f) (w 0x161251dca1b0871 0x136c2c24a3d89ba 0x13fc2f98684947f 0x1a12520c3ed0a12)) (q (w 0xf34280863d0b36 0xa4c3a38a410c6a 0x1bfc13d83ed013e 0xd9c3ac88f90dc6) (w 0x18d62b387530582 0x11ec521c22f0ac9 0x1d3451f8a170c6a 0x12f410f89fa8c6b)))) (q (q (q (w 0x252c2b085770af6 0x1d72522c7530a6a 0x285c50d8a450c6a 0x167231ac7530582) (w 0x1d2c3ab88f9094e 0x1d042cec7530582 0x27140558a26948f 0x38c2ce8a470dfe)) (q (w 0x10d43a582f31476 0x13bc4a3459d9436 0x1d7429a85770af6 0x285c50d84350b3a) (w 0x18d43aa87530582 0x8bc2b044ef8e9a 0x167651e88a7075e 0x289a31ac4e109dd))) (q (q (w 0x129c31a85851342 0x1d5421a875701c6 0x13bc48a8a3b0b3a 0x1d4c1608a171436) (w 0x256e4ad85768c6b 0x18d43ae89a18a6a 0x286c27789150b3a 0x13be3a982c1142e)) (q (w 0x1676177809707b5 0x13ba31ac5350aed 0x1d4c1608a1b146a 0x271628d856089df) (w 0x146c4df4a1b8476 0xfb40508a1e944f 0x180e30182a0943f 0x28ee04f83ed0799))))) (q (q (q (q (w 0x1f8c347c68f0d8d 0x88c2be4a4781c6 0x292e11182069493 0x15f2523c107148d) (w 0x251a525c5771496 0xf844ef857b135e 0x251e3a982c10a5e 0x20c1c9801313f1)) (q (w 0xf2c1e7833902ea 0xbcc24b83370e8e 0x145c3aa843f040a 0x197c1cb871b0a26) (w 0x10ac32188ab10ee 0xb041cf852f128e 0x1d6438c87490ea6 0x25fa0bac75706ae))) (q (q (w 0xd5c1de82c3132a 0x201c43c83d0928f 0x25b43a386ff0156 0x264401f80d293f3) (w 0x21dc1e885bd012e 0x1bfc07b84310c86 0xfa43718947071a 0xbcc3ab835707c2)) (q (w 0xabc1c949478e9a 0x164c30b8633058e 0xf3c009801d0106 0x21dc319c7e50796) (w 0x10ac4af86431156 0x1c643a482f3128e 0x1d340ba875706ae 0x251e38d875482eb)))) (q (q (q (w 0x5d63a5875902ea 0xf2c161838d0779 0x293e193849c949b 0x7341be8981053d) (w 0x204a4c0c4f309e2 0xdf430086a910b2 0x27ea409c4f11302 0xd3440949818ea6)) (q (w 0xa2c4c0847f09e2 0x277c2be853104ce 0x1b8c1f084d50982 0x90c507481387d2) (w 0x124436386670206 0x144c2528267087e 0x14bc1cb89df0af6 0x1d4c1f088130582))) (q (q (w 0x73407f887293f7 0x106413384f50dc6 0x13542bb85790656 0x293419b4a0f8982) (w 0x10ac32188ab10ee 0x11fc0d5898094a3 0x29441a684f109ea 0x25b43a34a5189aa)) (q (w 0x73407f887304da 0xcac20c84f50dc6 0x283c2988a510afa 0x294e26a82f30982) (w 0xe4a528ca510af1 0xd4c1a7862d8c5a 0xf2c1e7842b0106 0x1244332863b10b2)))))) (q (q (q (q (q (w 0x10fc1008a51094a 0x14bc1cb85130a2e 0x27ec52982c1073e 0x1d243a8875305e6) (w 0x1d643ad89470eb2 0x251e17983ca8c77 0x1d343a5863b02e9 0x264c2be41758eba)) (q (w 0x4c163463b87c2 0xd5c19c87e51327 0x294e42c842a94a3 0x5d252ac9950859) (w 0x5d63ad874f0a86 0x7400985930c2d 0x1f9419c8a510722 0x295e1ab83cb079e))) (q (q (w 0x296620b84190581 0x26443718a5b8afa 0xf2a4c8c753013e 0x264c19b4a5d871a) (w 0xf1436349938672 0x1d6c3a7817514bf 0x185c041859282eb 0xf3c30bc0210026)) (q (w 0x257c52887e50796 0x1d5423a82f3092a 0x1d2425289af133a 0x281a530c3570e32) (w 0x18543298a510272 0x2602503c5c50c1e 0x40c14e4a5183d2 0x2996253856894c7)))) (q (q (q (w 0xef2526ca4d0fc9 0x19a42584a67873a 0x135423e84688963 0xb342344a69859a) (w 0x29b652f875a94d7 0x2762537c4db13b1 0x110c5344a71856a 0x29d6041839294e7)) (q (w 0x29de27a82e709e5 0x194a53cca73135d 0x20c09c83930c62 0x197c4ba83cb0922) (w 0x18c62b4869310ee 0xa8253dca730e35 0x29d41e54a7d839a 0x29f427a4a7592ea))) (q (q (w 0x189c4c9834d0852 0x29d431e86390ff6 0x171415986150c5e 0x1d243a886310956) (w 0x200a214c2f309aa 0x185c4c944ab89b6 0x257c1e583cf0fca 0x12ac3aa82f3092a)) (q (w 0x267416882cd08e6 0x1c643a484a514c2 0x29c438d461786ae 0x200e1e384db0886) (w 0x1d54179863312bd 0x21dc32f86171006 0xd5c21586431156 0x1d6c19a87190e92))))) (q (q (q (q (w 0x185e5368a130eb2 0xb042b484c10eb9 0x12943a9839f0746 0x200e22189ca8c67) (w 0x74009808313e9 0xce41e783cb0922 0x21dc32f833712bf 0xbcc21586431156)) (q (w 0x1a4c26089d693eb 0x18b41cf86330582 0xf3c1e58083071a 0x1d643a487510ea6) (w 0x148c2b44633894a 0x38c32981750c1e 0x1a4c248842d0272 0x22bc43b86630c8a))) (q (q (w 0x1d243a886330c72 0x29ec3aa84250eb6 0x148e25283c70eb2 0x1244332885914a9) (w 0xd3c2918a69087e 0x1d2425289f506a6 0x1d541798a6d0e32 0x1d6430b875714f6)) (q (w 0x264a291c3351426 0x18bc30a8393055e 0x4c04180070b16 0xce41e783cb003a) (w 0x190c4558877066e 0x276c2ac40078856 0x13543ad84f108e6 0x2954323868b0027)))) (q (q (q (w 0xf2c041862d0746 0xbcc3a48751079e 0x21dc3ac8a7b0eaa 0xd3c4ca842d0c86) (w 0x148c003834d06a6 0x1d5c53d875505e6 0x1c643a48a6d0c2e 0x1272157ca130eb2)) (q (w 0x156626d85238886 0x27ea2c5c3970a25 0xbcc248843f14d2 0x1d742528a790eaa) (w 0x50c237461787ce 0x162a319c2cd0c5b 0x734347458b8a5e 0x27ec26a847d09ee))) (q (q (w 0xf9c3ae834d084e 0x1fec53d875505e6 0xabc53686170cce 0x109e3ad8a130eb2) (w 0x216421389950861 0xabc53686170cca 0x109e50987590eb6 0x2604160847f0c65)) (q (w 0x277c14582890a5e 0x204c26a84270afa 0xfa437183e10ea6 0x1d6415783e70eba) (w 0x270a213ca6d1426 0x1d5445584ab0cde 0xd5c3ac8a071326 0x1d243a885c50c2a))))))) (q (q (q (q (q (q (w 0x80429885148c2f 0x12f424289810c67 0xbcc3aa84430956 0x1d6416882cd0c2e) (w 0x38c0ba4617894a 0x139c33b88590862 0x1d541798a0708ea 0x1d442528617135e)) (q (w 0xf1c21283350e92 0xf8c1f28a130eb2 0x29b415783e70eba 0x109c3ab83570eb6) (w 0x10c4456899288eb 0x12ac3aa899505e6 0xa2c1448981090a 0x18542be82cd05a2))) (q (q (w 0x1d243a882d10b8a 0xa7230bc75706ae 0x10c432787fb13b6 0x5d42be80e304ce) (w 0xf841e384250eb6 0x11d430b83e70eba 0x29b4213875706ae 0xf8c1f4875d0dc6)) (q (w 0xabc1f083e507ce 0x5d619a8a130eb2 0xfe2157c2891301 0x16f21fcc60b0c7e) (w 0xbf2213c3db0162 0x7e19d8337003e 0x28ca23ac4d31091 0x150c3ac86178736)))) (q (q (q (w 0x1d341f0863f8eb6 0x165432e467782ea 0x204e16683bc8d1f 0x3dc2b688550859) (w 0x25b43a386ff04de 0x216c216484989aa 0x9bc07b88ad853a 0x145c10287470dfe)) (q (w 0xe6c424851b0a9a 0x139a424c5430eb2 0x268c3aa84a7137a 0x192432288d70d2a) (w 0x21243ab83570856 0x150c3ac839b0cee 0x21260ba874d0eb6 0x11ba009c4c10025))) (q (q (w 0xb3423e89bd846e 0x4a4ebc4d51387 0xf5450783250a36 0x1a2c4eb8403062a) (w 0x1bfc07b842d0c8e 0xe6c3a98a7b0e82 0x191e409871a8027 0x1a2e1ea82ef1451)) (q (w 0x1c6e102829304c9 0x22ac34588130805 0x1d5c1ab842b0c86 0xe6c424875d0026) (w 0xcd43a985430eb2 0x19dc0ba874d0eb6 0xb042398a6a8027 0x127425284bb09ce))))) (q (q (q (q (w 0x297c009417589b6 0xc3c1ee40138eb6 0xad426843dd816a 0x148c25189af0352) (w 0x11aa33bc4db0886 0x2762345c47105c6 0x21262218523064e 0x98a4efc86d01b5)) (q (w 0x27ee0c589f5815e 0x20fe0ed8241107d 0x19dc4d182ef14b9 0x1b8c46689cc8cef) (w 0x129c3aa49a38d8e 0xb843f184eb0956 0xd9c1a6838105ce 0x268e52389a2939b))) (q (q (w 0x12be1a884af09cd 0x10d41bf837909dd 0xadc1708a66940f 0x285e4338a16941f) (w 0x28ce15b82cd14cd 0x1fec15081010d8d 0x19e435487e313b6 0x27361b389cd0702)) (q (w 0x37c371804d138d 0xef41c686ff1476 0x17ec3f58877059a 0x273421b80e31346) (w 0x185c503874d0eae 0x28541b3875d0eb6 0x10ea21bc0130e9e 0x1d6c4338757139a)))) (q (q (q (w 0x1d3c50a83670eba 0xe6c40949c78026 0x135423e88be939b 0xd9c53989db856a) (w 0x10dc4e38433142a 0x1d52523c0130e9e 0x108c40d84a70cee 0x17ec43b89cd0e9a)) (q (w 0x271c52387571346 0xad415b843707c2 0x1d743ad8a1506ce 0x266a21bc0130e9e) (w 0x11f423a467791ae 0x4c50b874e9037 0x268e10282389337 0xbcc34b49c78526))) (q (q (w 0x1b1c37f8755013e 0xb9c1c084ab0d52 0x266c3ab82cd0876 0x10541ff86e30e9a) (w 0x28541b384370872 0xce234bc0130e9e 0xbcc4c2499b916e 0x1aa437f8755009a)) (q (w 0xd3417383810956 0x28541b382cd086a 0x1a5c07180130e9e 0x36a31fc63f0e9a) (w 0xe3437f809f143a 0x28541b382cd077a 0x1b8c34b83e101c6 0x18fc1ff874d082a)))))) (q (q (q (q (q (w 0x4e21b80130e9e 0xb0221bc5950cf9 0x24c231fc409080a 0xcbc515467d8902) (w 0x157a34bc49d0946 0xa742b6823b0a36 0x193c32287fb0d2a 0x11ec4cb834d085e)) (q (w 0xce431184ea930b 0x10bc42a856e932f 0x281250ac3f704e6 0xd5c3ab8a0589aa) (w 0x1b8a50bc753069a 0x5dc1688a150c7e 0x19742ec82f708f2 0x16542e089610926))) (q (q (w 0x54c0ce852109fa 0x139c27585690ade 0x1c643a88753094e 0x192446b86430cbe) (w 0xf8421786450d2a 0xbde11d82a082a7 0x160c235822d0ac9 0x5845288386845b)) (q (w 0xb022ecc4f309e2 0xbc0c64a1d890e 0x12fe24e84a3097e 0x146c340869511fd) (w 0x36c2b085bd0b6e 0xf6c04b84bf045e 0x24c424082c1060a 0x9bc2c18753146a)))) (q (q (q (w 0x12fe3ae82930e8e 0x1bfc3a7801301ee 0x120423448ff8e9a 0x291e2408a6a9457) (w 0xf6c251802f0b79 0x1d4c52382c1060a 0xc3c2de4a5189b6 0x23fe47f8a3e94ab)) (q (w 0x161217bc7fb05ed 0xecc4984a5d89a6 0x298623d89b714bf 0xa72535c0130ea6) (w 0x1d1c137856d1436 0x28a250dca3f0526 0x286a514c2ef07a6 0x193c32287fb0d2a))) (q (q (w 0x1d7407b8a1b885e 0x29ac3ab835707c2 0x1bfc47f874f0026 0x29ae0b0898091ff) (w 0x13cc29b85650356 0x12d4483847b0afa 0x23742be4a7189b6 0x12045214a75897a)) (q (w 0x2dc34084bb0582 0xf6c52884270526 0x1d4c5228a55147e 0x23fc3a684db0026) (w 0x8ec53e8a769487 0x15941178a3e948b 0x1d4c201848114a3 0x1d3447f8a430026))))) (q (q (q (q (w 0x290e118846a91ff 0x295626a847b0aca 0xb0453cc3070b79 0x28d421389310902) (w 0x9bc14e4a7b8ea6 0xfdc53d86e294fb 0x4c3ae8357085e 0x11cc51a893094f7)) (q (w 0x29ec32488d709ce 0x29543ab835701ee 0x109a53dc0130ea6 0x129c53d4a7f94f2) (w 0x4c3ae8a550eae 0x2a06137829e94f7 0x1d343aa844114f5 0x29ee47f86ff0e9e))) (q (q (w 0xf52541c23108d9 0x640394a7994f2 0x26040d887e30216 0x7342bb857d0a6e) (w 0x4c27384ed094a 0x25aa0d8c74f06ae 0x2d433c87471042 0xc1c1ed80290362)) (q (w 0xb0453f86e30b7a 0x1d4c23984810906 0x4c3a780f7146a 0xb041dd8a788363) (w 0x6c42b28a83059a 0x1d4c51a8a550eae 0x4c47f84410dfe 0x157a0d8c74d14f6)))) (q (q (q (w 0x1d5a53cc537048e 0x285c52a80f702a6 0x11043ac80130a8e 0x15920a9c75d0eaa) (w 0x2a161668a7b9506 0x54c2018a878902 0x1d4c47f84410362 0x1bfc3a7874d0026)) (q (w 0x6c6182862082a7 0x188625e82850af9 0x23fe15b82e71261 0x1bfc07184bf147d) (w 0x4c0a9874d0872 0x208434f86fe897f 0x11cc04b84e70cf2 0xc9449886a907b6))) (q (q (w 0x23fc27782bb06f6 0xd3421c80e30ea6 0x1d542538013086a 0x281c3ab875d097e) (w 0x13ba25fc1530e9a 0x12fc1fd83fd0cfa 0x1d4c00981530e9a 0x136c34085bc897f)) (q (w 0x1a7c2dd88d702ea 0x251435480970dfe 0xaec18284bb06f6 0xd3421c80e30ea6) (w 0xffc5038757086a 0x5d60a9874d097e 0x159426d823105e9 0x10d40ba84ef05ce))))))))) (q (q (q (q (q (q (q (q (w 0x1d3425f83ff0026 0x30c084417582a6 0xcb4192857d07b6 0xffc21a843906f6) (w 0x30e0a9874d097e 0x13bc17382e114f5 0x10d40ba84410186 0x54c00984bf07fe)) (q (w 0x11cc23440c38e9a 0x1d5c1ab8a1a82a7 0xa4c3a3826f130a 0x1bfc26d8a3f01ee) (w 0x5d63ae83e70026 0x139a25fc74f0186 0x192446b856903e6 0x15820f9c6450d2a))) (q (q (w 0x88c29e4681848e 0x2ac07b89de928b 0x12f4145857c9437 0x10bc42d8a449513) (w 0x17641c186a9020a 0x159429b834d0656 0x11ec4db84f107c2 0x1d3c19a84b514e2)) (q (w 0xaba522c4db0026 0x2692157c57b1296 0x14dc4c08a718906 0xfa43718a89055e) (w 0x286c3a342af87c2 0xabc51f82930dfe 0x30c522875706ae 0xabe25f80130e9e)))) (q (q (q (w 0x122427981610ac9 0x13ba25fc4b509a6 0xf323a3c2b70576 0x27b42764a1b90f6) (w 0x136c22d849c93db 0xb8c27789b313c6 0x1d1c06183c714ce 0xabe0098a51055e)) (q (w 0x19bc27e865f12c1 0xd5c25384e7137e 0x4c239847b0eae 0xf9c3aa82f30eb2) (w 0xd3443849bf8186 0x15a426a84f70d36 0x21c625284c9035e 0x10ba2ecc4d50bb1))) (q (q (w 0x1d5c1ab84a703e6 0x1b1c08188710bb2 0x146c29c8a711302 0x15742b282b70576) (w 0x4c19a87531262 0x26fc06183e70eaa 0x14e6157874f0eba 0x1766144828b1301)) (q (w 0x16f406a803d0999 0xef453383b10576 0x124428283d1012e 0xb0c33788770cbe) (w 0xf1c252899f09ce 0xd5c3ac875505e6 0x1b8c2ec857d0eae 0x11ec23983e107d2))))) (q (q (q (q (w 0x21dc52b45058906 0x267433782d31156 0xd5c179899f09ce 0x26464c886fe90e3) (w 0x189c3248995085d 0x17141cf8a66933b 0x10ac16989930c2a 0xb0c52688af0c8a)) (q (w 0x21c4254899d0fca 0x11ec3ab83570a0a 0x1c643a4875108e6 0x1d541798759078e) (w 0x14e43a780c3055e 0xd3450645058026 0x185626a84f108d2 0xb043a8c4c70af9))) (q (q (w 0x29c42ec89811466 0x1b8c2ae85350a6e 0xf1c3a983e107d2 0x4c29c874f0186) (w 0xd344ce48718a0a 0x131c26a84f10c2a 0xb0429b8a711302 0x18563a9855d0a6a)) (q (w 0x190c4c9c8771499 0x1d5c1ab842f133a 0x28cc36381030c2a 0x1d541798441078e) (w 0x14e43a780c3055e 0x141643885050026 0x10d4161834d1449 0x1d5c25389f314ce)))) (q (q (q (w 0x24c4277847308f6 0xbcc1e387530cfa 0x4c06182af0eaa 0x14e63ae85050e8e) (w 0xcdc455866f0fd1 0x299c1a6837b0586 0x1d5c2778887086a 0x1d4c239847b0902)) (q (w 0xabc3aa82f3078e 0x14e428287470186 0x1ff431546158026 0xdec3ab83370fc6) (w 0x10d450380e3069a 0x13bc44382c31276 0x159411d8a331506 0x11041e387530c2a))) (q (q (w 0x30c157875505e6 0x30e29c80130a0a 0x21ca157c38f05e1 0x17642bd42f184de) (w 0xe3e1f083e90dc6 0x1b8a282c2c312fd 0x14e61f083e91512 0x1a0230ac2e30779)) (q (w 0x23bc2b6467d8a5a 0x1d341cd86468d03 0x5d6061874f02ea 0x12044d788491375) (w 0xcd41e3855d09b6 0x100c4dd46478a52 0x15723f4c753135e 0x1d343f487fd8902)))))) (q (q (q (q (q (w 0x30c0ba85290c8e 0x11ec3ab41758026 0x193c17b855e8c8f 0x40c4c0842d0a5a) (w 0x13dc0e681e903d6 0xd643ab86a909aa 0x1d24003834d06ae 0x4c06184fb0e32)) (q (w 0xbde1378984800f 0x264a3f4c85b0861 0x21ce33788719156 0xbcc1ab84a709ce) (w 0x1d54009864707ce 0xe841e548ef88e6 0x10ac349863110ee 0xd5c25381f30ad2))) (q (q (w 0x1b1a1d0c3e705e6 0xf9c3aa82f3000e 0x129421440078eba 0x13ec1e183bf0c62) (w 0x1b1c1f382f30186 0x1d5c2b2823b000e 0x23bc2ae851b0742 0x30c27d87550eba)) (q (w 0x21c432140078026 0x10a62ec89888743 0xb04337873d0df9 0x15e4252832f09ce) (w 0xe8421784290af6 0xbcc3a983570902 0x14a42ae84731296 0x1d5432380130186)))) (q (q (q (w 0x30c00385290aba 0x14a44a5838f0026 0x1d3c00980c3000e 0xca41ea400782ea) (w 0x129c5134429865e 0x11ec22d87570a26 0x1d743aa8473142e 0x26222ecc3bd07c2)) (q (w 0x22ac514891f0162 0x10bc2b485bd0d26 0xf842ae81f30a36 0x1d7425383570c2e) (w 0x18c619582c083e7 0x157429582cd140a 0xef42ec81f30eae 0x1d543a986170736))) (q (q (w 0x814149826083e7 0x4c0f980c28bb3 0xe6c30a840283e7 0x14a42ae87530c2e) (w 0x5d4003874d03e6 0x1e3a780130186 0x29aa0bac3571471 0x134c27884f70972)) (q (w 0x1856261857883e7 0x30c003848106cd 0x136c52346478026 0x8b451f473d8886) (w 0x4c061822d8886 0x21dc32f895e91df 0x215c2b486931156 0x23bc3aa84a705e6))))) (q (q (q (q (w 0x1d7427d87190e92 0x30c323855d0a36 0x1a0238cc74d0026 0x27341b34857919a) (w 0x1c6600387190186 0x10ec071810710ad 0x1c641a6835b0d52 0x8ec2ae851b0eba)) (q (w 0x4c00386470aca 0x1c66071897a8c8f 0x159429681f313b5 0x1d5c47a84870aba) (w 0xd9c3a387530c8e 0x7ce00980070186 0x10d421c83810e31 0xe0433b85fe8c8f))) (q (q (w 0x1d5425384350c8e 0x10d4173822c8c8f 0x30c1b381f307c2 0x8ec3238013000e) (w 0x10d41a682e70aca 0x7cc1f08a070eae 0x1c06183670eba 0x14a43fe41f38026)) (q (w 0x30c003836703e6 0x9cc50f40078026 0x138416784688027 0x7ce02388968187) (w 0xd0c1a5805d11bd 0x8c42388441061a 0xebc2de8561136e 0x138445382cf14ce)))) (q (q (q (w 0x19de10f828c8c8f 0x1c3a583c70c8d 0xd3402388528e33 0x1bfc1a1834b0206) (w 0xb3c2de830b0d8e 0x1d56003874b09c2 0xb023abc9a10581 0x1d3231ac4030c6a)) (q (w 0x1c663a787190eaa 0xb3c4428a310691 0x215e06f86fe8eab 0x215a44bc63f07b5) (w 0xb245334857808e 0xac1a348cd856e 0x1d2c26e875491bf 0x13843aa48ef800e))) (q (q (w 0x25ee173881892bf 0x25fe0ec81db0b29 0x1c663ac87191425 0x1d524c0c20b0bcd) (w 0x19ec2934989869a 0xc042ac467b8c1e 0x1cf42c589af0582 0xd2a4c9c4430ea6)) (q (w 0xf2c177885790ae 0x190c43b864f1042 0xe344a184e1059e 0x27bc1604943914e) (w 0x257c354836b06e2 0x250c1b5c753020a 0x25ec47746a98e9e 0x13843a984430956))))))) (q (q (q (q (q (q (w 0xdac21748ef859e 0xdae2708755069a 0x144a21bc4370a4d 0xdaa293c3970a56) (w 0x1d3c003874b0d52 0xda447d436b8e32 0xdbe1b7892686d3 0x13da116c47b0459)) (q (w 0xb3c18b46a982c2 0x1c66193892e862f 0x124247dc47b0185 0xc2421342f985f2) (w 0xb9c53f82c0884f 0x13840618a350eaa 0xf843a984270882 0xf9c3a683f70dc6))) (q (q (w 0x1d2c3a7836b0eba 0xf8430b4427800e 0xf9c3a684270c2f 0x109e3a7836b0eba) (w 0x1d642a186470eb5 0x127c186818c8c8f 0x12d429c863b093a 0x191c3a5453989ae)) (q (w 0x1304525463b800e 0xa42de46478576 0xc241ed85bd8696 0xb3c270836b07c2) (w 0x2222371c0070e96 0x28d416082ff0b7a 0x1104061895f05ce 0xf843a982cf0dc6)))) (q (q (q (w 0x1384213863b06d6 0x28aa17fc0070e96 0x23ba2dec4e10596 0x1d2c22185391326) (w 0x1d3c3a6836b000e 0x229a29cc42705fe 0x18ee003874b071a 0xad4194899103e5)) (q (w 0x1d3418b88850692 0xbbc4fc41f3859e 0x7cc42b834d0e9a 0x262421841f3859e) (w 0x18ec0f987eb0c86 0x14e43a780070e96 0x252c1c741f3884e 0xbfc2138a6d0a52))) (q (q (w 0x7cc3a7836b0e9a 0xe3e15d84cc83e7 0x1c3a584e103e5 0xbfc30b836a83e7) (w 0x192c27641f383e6 0x1d3c4ca81f285ff 0xdae448843a83e7 0x10d2213c83904c1)) (q (w 0x21ec12a45399122 0xe6c16483bc8c2f 0x1d1c44887548c77 0x1c3a581f30ea6) (w 0x1e003874b09c2 0x10c20f9c5370ac1 0x5b424946e385fe 0x1d3e05083cc8e8f))))) (q (q (q (q (w 0xbc23a9c47309d9 0x1fc04542f187ce 0x67c04783a90426 0x30405f83cd029e) (w 0x16cc43b829d053e 0x9b432786430ff6 0xc7c1d485ca8117 0x30405f814f033e)) (q (w 0xc7e0c38264833f 0x4621d4c2c310c5 0x217454045cb805e 0x110c251475587ce) (w 0x1d762cb89208eb7 0x215e1e282431159 0x164a42ec8150379 0x15b2051c0a3014e))) (q (q (w 0x29e13a829d042a 0x85613785ef1501 0x218e05280a90b21 0x21ee209840f0581) (w 0x8f414e48ef886a 0xdf445d492784d2 0x74409248bb8b06 0x10fc0a9492f839e)) (q (w 0x250e02f834a82a7 0x21060e488410395 0x1d403c816305c9 0x5ac175897282c7) (w 0x6bc2be42e580fa 0x110c516495f8356 0x14b428a45238a46 0x15542b442038406)))) (q (q (q (w 0x25ee0a081c48aab 0x16124c4c09f01b9 0x100c1ec4991852a 0x265652f855c9327) (w 0xe1a2f2c5e5037d 0x17bc14f499d864a 0xf6c1d68630933f 0xe6c28c463187be)) (q (w 0x7743ae8a809343 0x46408b81ca8ebb 0x9b407e829e935f 0x1ebc1bb86b2937f) (w 0x11c24e6c1d503a6 0xb3416049e3859e 0x15e4197841c93e7 0x75c35549f98af6))) (q (q (w 0x146c4fb84e8940f 0x27de2b2856108e6 0x163a506c8d50f89 0x114c06145d58baa) (w 0x20540dd4a1388a2 0x285e167846e902b 0x23da4a2c5731289 0x11ec2354a1f84ce)) (q (w 0x289e1658886944b 0x128a514c52912f9 0x2272515c49f0652 0x164352489d83aa) (w 0x12c3574a2d809e 0x13b2518ca2d0e0a 0x7544674a3586b6 0x293646b84e8948b)))))) (q (q (q (q (q (w 0x1d84382809d0dd1 0x1c4404e86f294af 0x12e424f4a5f8eda 0x7543394a6b89a6) (w 0x149e29382c08ce7 0x13a2536c3570671 0x243264a7f83aa 0x2438f4a838f82)) (q (w 0x1a0c19c4a8b8ed2 0x46408b81c48d07 0xa408b4a8d8012 0x1902547c1c7038a) (w 0xce2548c70d0012 0x1c8c29f46238c46 0x13640e2453f8a2a 0x13dc19688f29527))) (q (q (w 0xbcc4e848f389e6 0x110c2384a9586b2 0x2a66221846a952f 0x71254dc21f04bd) (w 0x81a0adc16102b6 0x136c22049119222 0x2a6a54ec46f08da 0x244429d42198432)) (q (w 0xd641b287908a77 0xf9c1f486f89223 0x1bdc1e286c09537 0x1d941f486e4953f) (w 0x2a8e25a84f29543 0x2a962ca86550271 0xce2553c2f3066d 0xd642184aa985e6)))) (q (q (q (w 0x2ab626d846e9557 0x2a6c37583f70f4d 0x10e449d84229537 0x2abe29485789277) (w 0x208a558c32f0999 0x146c4fe482389be 0xad415b842293fb 0x236e54d88da9567)) (q (w 0x15ea54dc4a70e1d 0xb02558c5791562 0x107255ac37b0702 0x296419588870806) (w 0x2c41ed4ab78766 0x3400a4ab9861e 0x167c092400d85be 0x1a40358199001a))) (q (q (w 0x5615d8386801b 0x10ba034c02f04c1 0xac0c8419986ae 0x7ac54842df8392) (w 0x23d44ed459f83d2 0x56454849db856e 0x56627884f70986 0xb1c10886050b1d)) (q (w 0xa8414f8155001e 0x18a42fd806b0676 0x6fc2f188050b46 0xd341b487051462) (w 0xadc168847d02b2 0x4ec38586fb0e1a 0x241a007c4d50d4a 0x243a0aac4b51492))))) (q (q (q (q (w 0x168e261815989aa 0x7340f0800f0dfd 0x13542378a77020a 0xb9c17083830d4a) (w 0x130c0c981330b46 0x15e455b857c801f 0x1fc28485e6921f 0x2fc129814f0426)) (q (w 0x16cc2cd8979053a 0x2234327808b0ff6 0x1bec1f480a1085e 0x1fe38480ff0e16) (w 0x14bc1ea83250581 0x1354279408b8736 0x150c38a821388f6 0x1fe03f87069493))) (q (q (w 0x15cc297808b11ea 0x1c344878267069a 0x2784201807e8117 0x2924389808b0aee) (w 0xa2c0d587010dbe 0xd344878267050a 0x1fe26181930e1a 0x13d2045c0a11435)) (q (w 0x1fc26181ab09aa 0x1c145188a9493c3 0x128444280fd0e1e 0x7840d286a50dfe) (w 0x135419384f50b3e 0xb0438487070dbe 0xecc443840314b2 0x27842bc857d07c2)))) (q (q (q (w 0x130c099870d00fe 0x3c47a870880ff 0x1c3403f82b70b46 0x1fe01880b6801f) (w 0x13da05bc4891349 0x23d421a40fd89aa 0x269629b89b68b47 0x2a424f0c4b50af1)) (q (w 0x1c1a4d2c0b7134a 0xbcc1e74a1b85e6 0x2a561c182c09493 0x89a55bc2890af5) (w 0x48c0fe42278886 0x16442e885e9027a 0x94412a80110102 0x20142f681bb037a))) (q (q (w 0x48e0b9829b0bf6 0x17b40de801d04a9 0x48c2fd81fd900a 0x7f2091c1730536) (w 0x5cc24941fd82e6 0x2aee1f387068bd3 0x2a4255ec48308d5 0x128c29181a91316)) (q (w 0x2afe22184db0ab2 0x6d40d980d50dbd 0x1c5c25284d113ce 0x2b0e01986409583) (w 0x1c02562c30f0c81 0x2a445358ac1040a 0xb0439186fd093e 0x110c38684db1456)))))))) (q (q (q (q (q (q (q (w 0x4b44c584d09583 0x144c29983b71582 0xc4c01883970b16 0xb341608ac50e0e) (w 0xbbc561849f1456 0xb3c22184db0e1a 0x144c2998abe9583 0x110c15d83970b16)) (q (w 0x75407f888c957f 0x1c2446d827306ae 0x89406a89b30dbe 0x1bfc10085150446) (w 0x8963888717065e 0x5ac03b8a2d1139 0x50c235847302ca 0x12ec38882251522))) (q (q (w 0x2afc16084b7065a 0x62c01386ff0e02 0x1c344808189005e 0x6a425282cf0e0a) (w 0x2b04251816d0ab2 0x896320844309b6 0x89448f802f0c81 0x110c26d8ac10946)) (q (w 0x11f41604225859a 0xad4291488d896e 0x14b4298888d091a 0x2a4410085150e46) (w 0x1c3401981830ab2 0x110c26d847102be 0x15f244ec2250956 0x22743204abf87c2)))) (q (q (q (w 0x12f43198a90913b 0x894255847102be 0x136c221889d093e 0x28c40eb88e69583) (w 0x240418680770d4a 0x4ec25584730c82 0x1294251822508e2 0x136c221889d093e)) (q (w 0xb9c17581450dfe 0x12ac238815f091a 0x6d40d78711044a 0x127c5608a2b09a2) (w 0x1bfe26d8443113a 0x89425584810a4d 0x110c26d889d1456 0x1c8a293c6ff0e1a))) (q (q (w 0x29ac4468a910402 0x11c40af870d0a4e 0x227424f82250956 0xb02112c4db0886) (w 0x13842c245278902 0x296414585808dff 0x2276173848c911b 0xe22473c3c50d85)) (q (w 0x24c421a82b70576 0xbcc3e84901932a 0x87610e82389263 0x8e2560c02b0389) (w 0x137c2c24ac38236 0x2b0656081c8958b 0x2b1e1b983851461 0x1c4a564c2330e45))))) (q (q (q (q (w 0x2b362a18acb844a 0x2b3e1de82e30ac9 0x17342e280050279 0x53423c86570cb2) (w 0xa4c38040058896 0x1a9408287088caf 0x24342754837906e 0x2b461ab8430921b)) (q (w 0x2b4e13680ff10bd 0xccc021828d0af9 0x25161d989448087 0x2792267c455099d) (w 0xa5441149e589aa 0x25ee271897a9047 0x278a551c4d31545 0x23444e549e389c2))) (q (q (w 0x19ee227867a9397 0x10a446c1351119 0x13544c24043808a 0xdbe26b836e808b) (w 0x148a18bc4e1062d 0x9cc520452389b6 0x212626d8848930b 0x10a42bc10310ad)) (q (w 0x6a426640438662 0x1c8c2a085149483 0x138c14b88c695ab 0x2b5e42c842c918f) (w 0x71456081a90321 0x279e17989e695b3 0x13ca56dc45513b1 0x123256ec45308aa)))) (q (q (q (w 0x632246c46b0d16 0x63624f849d0066 0x1452347c68f08f1 0xd6c3c4451588ca) (w 0x17c3204adf8d66 0x2b8e0a2823895c3 0x2b9624f8a2b09a1 0x2b9e3e280090ce9)) (q (w 0x18a574c2f3092d 0x2a4a031c1c91582 0xbcc4cd4aeb82fe 0xbac00c40d981b2) (w 0x2bb6102853e9337 0x268a577c4c30af9 0x14ec30a49a38286 0x137424f46158986))) (q (q (w 0x1144004811c95e3 0x2bd60ff868695e7 0x1e9257bc3af0a79 0x17d257cc6f707da) (w 0xc405c45f58b86 0x13942c24afb84c6 0x2bfe1cd851295fb 0x26604d80990b25)) (q (w 0x275204dc0b307b5 0x16244904b01861e 0x79c0e345899236 0xa0c57a41c789b2) (w 0x1282581c26504c6 0x81412f44a189b6 0x2c1e4bf8610960b 0x28d2584c53b0af1)))))) (q (q (q (q (q (w 0xe3c1034b0b88e6 0x14f21c7cab11612 0x15b229ec20503fe 0x1c3a4fec3cd13fa) (w 0x2c363898b09844a 0xa5410c815b15e5 0x91c1248af282b7 0x2c3e14082608433)) (q (w 0x2c460178033123d 0x2c4e36980090d89 0x19fa4abc9570af5 0x1c9a58ac7b90012) (w 0x1baa58bc78d0012 0x3744178b19813a 0x5cc04e86f09637 0x16dc43e825104a6))) (q (q (w 0xbcc3cc4b1d9636 0x2ac58c4b1f8f12 0x254617989509633 0x712481c4d31205) (w 0x2b0438f4b2182da 0x2c8e02787928e3f 0x1b7a592c0090e5d 0x1b92593c0a10156)) (q (w 0x20a44174b29813e 0x240054b2b837a 0x2c963d58b248017 0x2cb60de88690671) (w 0x3d4597c04b1655 0x13542354b3182e6 0x2cd617187de9667 0xb0437e845b0fbd)))) (q (q (q (w 0xe6c1ec894f166a 0x2cd602c833c929f 0x134259bc1d5053d 0x53423c4b398666) (w 0x2cf602c87889677 0x291259fc0591095 0x12c4674b4181d2 0x114c2ae4b4383a6)) (q (w 0x5840f74b4588ae 0x2d261028516968f 0xf3a496c1331259 0x6bc03c4b4b8c2e) (w 0x12c06e4b4d836a 0x5cc5974b4f8156 0x2d461f7860e965f 0x27725a9c24314c5))) (q (q (w 0xfbc30849dd84ea 0xc3c2514b5587e6 0xf061e0898c96af 0x2b0a4c6c3f316a1) (w 0x14945524b5189f6 0x4409e451d8a3a 0x10c2008c1bb037a 0x139e1b084e705ba)) (q (w 0x244a215c5550855 0xf9c1f983ef06ae 0x216448d892109ce 0x17fc300869511ae) (w 0x1496253829f0bfa 0x421d3c3a70859 0x12ca2aac58f0b9a 0x28dc2fe44b38642))))) (q (q (q (q (w 0x244e18581168b9b 0x1a0434d855315ad 0x152c4564a378ada 0x125a2a5ca370a9a) (w 0x17b432f82550b3a 0x17418583468b3b 0x157e23d855e868f 0x12c2456c1411579)) (q (w 0xe1427b44b18b82 0x10e42078ab4946f 0x77451a4aa58876 0x2b5e4f488f4957b) (w 0x27f634a88af13f9 0x2d6612a887f01c1 0x94c2f8859901b5 0x277a2f8c273013a))) (q (q (w 0x2a8a5adc0ab07ce 0x129455f4b5d88fe 0x235c42c84eb085e 0x2c1a5afc5ff0c02) (w 0x18dc4b24b0786ba 0x29de53b840296c3 0x2b4a5b1c09d04a5 0x14a42bd4b6587d2)) (q (w 0x2da61a689e496cf 0x15925b5c05911ed 0xbd40ac4b6d8902 0x14bc2bd4b6f89aa) (w 0x13a416c847896e3 0x2dce0ce81a309d6 0x2dd625a84d309e9 0x6f25bbc8870871)))) (q (q (q (w 0x2ac4fe4b799052 0xa5c44d4b7b87ce 0x2ac4498b7a96fb 0x2dfe15985c696f7) (w 0x129c0fe85250929 0xa7c2fd865f02e6 0x28720fec26f03aa 0x131627a84f7098a)) (q (w 0x13141bec37d1529 0x1496051860c898b 0x260250ec17304a1 0x20612a82510102) (w 0x51411c8ac11071 0x12e41094981852e 0x5a60b489a8952b 0x5624d4c4430c65))) (q (q (w 0xd5c27641598706 0x11f41c184f69703 0x2e162a884e89707 0x296a5c3c5371561) (w 0x87c11c415982b2 0x164417421b8436 0x2e261f689fc94b7 0x2b0a485c2f31215)) (q (w 0x23d421d4b8b827e 0x177c12a4b8d881e 0x27d22efc1731066 0xa4413249f5830a) (w 0x20a40e0429184c2 0x27f42db4b8f81be 0x74c025884a9723 0x2e563f680dc9727))))))) (q (q (q (q (q (q (w 0x15b22fac5f504f9 0x12c4284b9787ce 0x2e6e13d86e89733 0x84a505c51b1415) (w 0x2e625cec1b30356 0xd5c35c4b9983a6 0x218a488c9110d5e 0xecc29e4b9f80aa)) (q (w 0x291602c8a449743 0x7225d1c05901bd 0x1b6209fc1e3027e 0x4620f1c6db0a86) (w 0x2405c4ba58012 0xa141408b24974f 0x74c02788f69753 0x269e0ea89a69757))) (q (q (w 0x6625d6c1170471 0x261a5d7c9a70c96 0x662325c1990c96 0x21425d8c35705fe) (w 0xbcc4ba4bb384f6 0x1afc1f386b092eb 0x2aee55d8716976b 0x2ede379827b0fad)) (q (w 0x2ee6379809f0f41 0x6645ddc85b104d 0x2efe5b08988977b 0x15925e0c3e1085d) (w 0xfdc2a54bc388f6 0x2f1e4108988978b 0x2bba007c00f1349 0x28437449a58516)))) (q (q (q (w 0x50c5614aef8f0e 0xa7c12781bc9587 0x21f41378b7a849f 0x15b418e866a9793) (w 0x29c4004431d8ad2 0x2457a8b0e8cd7 0x2f2e05a8726961f 0x1aec5e6c5430d79)) (q (w 0x2f4629a8560979f 0x1c9a5e9c1d3165d 0x20e45d64bd58162 0x211e42387ce975b) (w 0x7025ebc5430f25 0x2aba087c111021e 0x29625ecc4bd0516 0x150c3d94bdb8902))) (q (q (w 0x16342d780ac97bb 0x1fbc1e540838106 0x3fc08286a2815b 0xf3c15783cc8b1b) (w 0x12d4173890e855f 0x1e422d7caa316ea 0x1f525bac78f094e 0x243364bdf8332)) (q (w 0x2f8600486508cdb 0x1cdc3dd877f1021 0x1f441f3879e9023 0xf842528bae97c7) (w 0x95e0b9825697cb 0x2e925f3c3e912c9 0x5960b28be9834a 0x3ac5e3cbc70c79))))) (q (q (q (q (w 0x27c5014be797ce 0x2d3c3574a0385e6 0x21b44c44b4f8e0a 0x2744704beb87d2) (w 0x1dc43ee86f70e2a 0x1d84419878e97db 0x1db40b987ca97df 0x1dcc417871697e3)) (q (w 0x2f1e5e389f097e7 0x2fd63b080590e01 0x2092503ca070ed9 0x1b0a412c16d094a) (w 0x1b0a5fbc0f70206 0x1b3436786c914b6 0x1cae004872a97f3 0x1e525f0c7bd17c1))) (q (q (w 0x1caa5fdc6cd078a 0xf143b8472b8f3a 0x2ffe12381f297fb 0x2a600c2c31559) (w 0xf143ee400b8d6a 0x2ff43644c038dba 0x30161fb86f697fb 0x301e37483f70f2d)) (q (w 0x30263eb83f70de5 0x2622602cc050fb9 0x302e37c879700b2 0x10bc5fd83570fe5) (w 0x1ac23f9c425085a 0x6fa5fdc787009e 0x1e843588bfb03ae 0x30365ba879697f7)))) (q (q (q (w 0x303e3cb8b750add 0x304606e86371491 0x33c06983b50119 0x33e34388a4811b) (w 0xed626984b50319 0x1e9a452c4db12d9 0xeec2384bf397e6 0x1dcc05587a69827)) (q (w 0x305e195841a982b 0x12c35880ab0d55 0x1f3a60cc0df01b6 0xd6435d4bed97da) (w 0x2d3c3c34c1b8f26 0x17c437b4b4f8ec2 0x1e822f8c7710fba 0x1f4260ec76d105e))) (q (q (w 0x221260fc77302e6 0x206444e8a331226 0x12341678a130186 0x22760978ac29033) (w 0x1e52489c5430fa9 0xebc5334ac397ae 0x45a5ebc2cf114e 0x2ac3c34c218012)) (q (w 0x37c06d805917ea 0x2a8655087629847 0x1d8a479c47f11e5 0x1baa612c6e5013e) (w 0x229a613c96b0fea 0x210c0de4c29875e 0x19b6377866c9087 0x2d32615c91b0f41)))))) (q (q (q (q (q (w 0x132626584c9065a 0x1cc03c82e90031 0x1e659186ba80e7 0x2ce20b5c16b1335) (w 0xa4c58241b5836a 0x132e229894e85d3 0x1d6a4a7c4d51315 0xae44ed475b89b6)) (q (w 0x2136271884c9317 0x4fa4cdc4d51705 0x138c0ad413f852e 0x2606271898082b7) (w 0x23fa4c7c40d131d 0xa4c58148ff8572 0x1a3e225868e93b7 0x147230ac1330c29))) (q (q (w 0xa54547451d822a 0x12c622684b09607 0x2e62259c44d0965 0x3cc5a14b0581e6) (w 0x39e0738a029647 0x1312501c12116e5 0x44400644c5826a 0x263e297898e801b)) (q (w 0x131228ec44f0a39 0x3ac5f544c583d2 0xbde26a82f681d7 0x5259cc3590671) (w 0xfa43514015856e 0x6a45d24b438d62 0x2dce25387ac969b 0x1a8a5c1c0a10df1)))) (q (q (q (w 0x25c43614b9981da 0x25c40728b9892e3 0x2e6603c883281cb 0x2fae0a284e30919) (w 0x1d3a616c09f01b1 0x17b443b825313fe 0x27fe0978b8a8e9f 0x30c4f1815f1031)) (q (w 0x9cc5b1481989c2 0x204e40982c09717 0x4f2617c6fd1395 0x16942f385cf0002) (w 0x11342f440018226 0x8340a480010892 0x95c12a81c1033a 0x1784000c1731066))) (q (q (w 0x16dc2dd887d0cc2 0x20d438741138156 0x1b7c07c86a4827b 0x712072c0e512e2) (w 0x2c6438340f985be 0x8c438f4149964e 0x1640898a5a8383 0x83608c8ae48227)) (q (w 0x1ec03b80370215 0x11260ea81ba85bf 0x2eb22d2c1030d91 0x173e149811d15da) (w 0x2a9a38fc0b1112d 0xa14587483586ae 0xdc41a2497184c6 0x25c40c08b0e86e3))))) (q (q (q (q (w 0x15fe252857e92e3 0x222616488890581 0x994130816d143d 0x205640a829e943f) (w 0x2eea572c7fb104d 0x15445724b0f8486 0x75421886e30c9e 0x154c33984ec95cb)) (q (w 0x2d5a339c1d50a9e 0x15442764b578312 0xe5c28b4bbb8542 0x49c095824a9863) (w 0x3dc36f412b975a 0x3dc3824bad81fe 0x30d620583d89867 0x2bf261bc26d10ad))) (q (q (w 0xa5c5624afd852e 0x30e61db80d4958b 0x20ca46fc03311bd 0x9bc2a54c3b83a6) (w 0x161261fc3e7187b 0x1a82620c29709b2 0xed261dc6d51876 0x29da621c903034e)) (q (w 0xd6435545758aea 0x31161b4834294ef 0x106a623c297000d 0x3dc3864c498dfa) (w 0x135c1bb83469897 0x1bfe14986fe868f 0x252618486311291 0x30c2626c18504c9)))) (q (q (q (w 0xb41a4452f8a5e 0x313e0e68ac09863 0xe22628c30707a9 0x115427848ff91fe) (w 0x2d41ed4c5388a6 0x7542ee4c55860e 0x4744f145dd904e 0x314418a4c57822e)) (q (w 0x1ba45c5876098a3 0xc3c1ea4b8b8e0a 0xf5a62dc31518b3 0x227262ec841005e) (w 0x734590416982d2 0x2c860ee8602913b 0x317e4428327062d 0x1bf44e587190d2d))) (q (q (w 0xaec1cc831498c3 0x474094820c8733 0x318e13d891a841b 0x1dca632c9f30fbd) (w 0x1b943b5876d18c6 0x31a61d688a698cf 0xe62635c7bd0581 0x231c0034c6d924a)) (q (w 0x1b2407d86e498df 0x1e5c52487a698e3 0x2e0c3d34c738fa2 0xc4619383109707) (w 0x2cb2615cc2b0f3d 0x30aa596c2f302e6 0x1a544578c73079a 0x31de56c84f498eb)))))))))) (q (q (q (q (q (w 0x113c317814f0b85 0xe4c54080a7032a 0x65614e856d0746 0x1fac3cf8a5b0f1d) (w 0xa7c10a85fb02e6 0x1c4425389e68727 0x1c1c382870f0dbe 0x6560428194889f)) (q (w 0x18dc2e1c0ab0799 0x11f443d462f8fea 0x10cc31bcc5312ce 0x1343418a4892cf) (w 0x1ee435a80ab05e6 0xe143ce878d0e1a 0x18dc35ac34d11ea 0x248231bc40f07c2))) (q (q (w 0x305a311c35b0c46 0x233c38349e7802a 0x1e1c59886ae98f3 0x2cc63c487050f1e) (w 0x1eb2619cc330f11 0x4143574c7b81ee 0x20843fa4c7d8f12 0x9bc607869d18ff)) (q (w 0x246a640c7050f0e 0x1c2413789c91102 0x1ebc3cc87ad163e 0x321607b87069907) (w 0x2922643cc7b0e1d 0x2c9c5a54c8990ee 0x3a43754c8b85e6 0x5cc0034c8d8e0e)))) (q (q (q (w 0x324607786c0991f 0x1eec1d184ad086d 0x2e5c2b7814f0e6e 0x9bc0538a7d1236) (w 0x1fec17983cb05e2 0x1a5432188770c9e 0x30aa178c42d0c8a 0x294c34d43a384de)) (q (w 0x1e841d18357086f 0x1e5c6198c80895b 0xbc661f82f094a7 0x208417887f50e1d) (w 0x246a178c42d0c9e 0x3dc3888357086e 0x12b41788c8704de 0x22044f842f1884a))) (q (q (w 0x1dcc3b586e518ce 0x27a447a8a04886f 0xcbc37e84229903 0x2eaa643c8490886) (w 0x1e7c358817304de 0x32065a28c809927 0x1a042fd851b0e9d 0x1b32139c27314fa)) (q (w 0x8ec5e187950486 0x1ba457780e904e6 0x9ce3cb87870e0a 0x2e42340c1731915) (w 0x3a458e8a5b03ee 0x1a0438786f100b2 0x1a340c26f164e 0x9cc340874f9882))))) (w 0x21fc58d4b1d87c2 0x1d3c58c805911c2 0x1c1c3cf86eb01d2 0x2c761f08273163a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,492781045625923436016862688574027442896910),(2,4427691501835755520039),(3,1425454),(4,1026919682631073931),(5,810742502202146832),(6,24846642993039092099235815724867576661325478240270),(7,139104932995102),(8,11143157505202449629224),(9,940939013525403965817992208413),(10,1008923428546789520),(15,827043686533867342118183862342),(33,9334975841487306236045),(34,75264524164657480039104544),(49,71938687181409502199333008),(52,7010609527555859243147),(57,6494010606653822582924),(60,8929151952371149299727),(63,111612913746075),(64,6368958896100940945220405467365416),(65,1683603422718953213516427619811334),(67,15532527832722422530067),(69,11621863147636018077725),(70,6936786507619185672332),(76,123615100178952994481725446),(77,990912328102273181),(81,123615100291544634567647238),(83,14020966716625668972576),(86,1445706064028385354),(91,16712081577),(97,15571108047),(103,626472924476817994559859818664),(108,264946674421302465400494309390),(114,10470162465),(115,34156102417216046910119953),(117,3579078221848289452046),(124,589330187870888980967792672934),(126,132506722107568),(135,166029410197518),(137,282282671080404632231871774751),(139,1368202),(140,1400970),(141,133053390684339),(142,1859722),(145,2312459633934187398382209150083106),(146,14905419600110310195234),(147,1384586),(148,1417354),(149,16644554890),(156,23757471843),(158,91282533294896190184472590),(159,1071952929924194446),(164,119857236893723),(169,130855172120675),(170,1139543212648267957),(172,76473450484243692306800785),(173,8375664084311025746090),(174,13423141001),(177,7674741838959682371724),(178,1049464069583937707),(180,8929296112644303306921),(181,1908873),(186,111225787599529900205940815),(187,10994520702001000833034),(188,10994736881380184383498),(198,71939794188743396533059756),(199,70729171052474814881284234),(200,1053944578930204810),(202,4237577169921977054765201048993020053381464096),(204,12987016787981905813536),(207,212523165492200682788326650029407069528578917757329434),(216,9335124487216131956941),(218,138554573168781),(224,71938096867589692853706810),(227,8892186423675881398414),(241,16644980760),(248,131953275027600),(249,139104932528309),(254,2535581007247792759327057645002784),(257,1121529913046163637),(259,1117027414004367540),(262,1135039063466533002),(265,136905372827824),(266,4611951757196500664346),(268,136904432885932),(269,104466289696934),(270,1103486374659924134),(274,16309379102),(275,1099011915513323705),(276,8781496958632445993133),(278,136905507086571),(290,74957828291418468139728920),(295,792372901218956279758641651726),(299,94904624852840169098043423),(313,5111768931825137981673144758943803),(328,76169337240741745947541658),(343,57491443542417847953778846112267059206),(345,14794739153262386675778),(355,179225227747334),(367,67707520536667155497836680),(370,8597119583838905966732),(372,133603280773290),(376,39881586497174370944576721036012806203),(378,130855911104678),(379,75264524164657480039096352),(380,7343049349592778218679346689310730),(381,262466865186225991416331452422),(382,12175328519691929477130),(383,1589832797848731696),(392,1053963823470985419),(394,8634067138824709456076),(395,1053962173532463308),(398,517249969260297448407461202620828797698114),(399,8670825501388973662362),(419,1085487920612253835),(435,1094498417932353582),(436,1085492868750647503),(437,1026944424327372960),(439,132505044336841),(440,7637861884154690543758),(446,1085492868750647441),(455,626472622208523650349258932396),(457,318540521079369422257384939919144363745306),(460,8966171583096624423118),(464,106691872982051430523854922),(465,940906974040123966614305194043),(467,12987034802380415344672),(468,1445764887162249230),(474,76473450479738993033724076),(480,12987052816778052313120),(494,8670960626972128403595),(508,2515266406971510306941989988876316),(513,1139536064883155144),(527,1135030266232520860),(528,12987016787981636993041),(531,855787295844024458),(532,130306826453197),(533,7708187196958688130282974519984208),(539,41875550224941885589340250844732801055),(544,16242262243),(546,136355885244595),(548,1360149213027319846),(551,594281949061138231189198823454),(561,133605764063437),(570,1139543212648366288),(571,1657391190910009385),(572,1621361843598065704),(581,136905573867689),(582,9150666055327558205606),(592,129758144315562),(597,133606435258566),(598,39881586497174370317364903432239571003),(599,13577366650333038239821),(600,277331515939561726010775109666),(601,307042076882487431396084695084),(607,1139547611097555113),(610,9187564047073665196177),(612,76171182140358783877128334),(613,133606300934298),(614,1080994218401956012),(615,1135037413930541228),(616,1135039063399170220),(627,111234162421339913628229664),(631,1013422079767593006),(642,60147638590538854070566944),(647,136355885326525),(650,1099011915781652647),(654,4612231018310374096936),(657,9298253519816232632522),(658,297140066249586231708722880518),(659,1121524415622447308),(663,139104530112690),(668,1026944424864284879),(669,9150688575525389566132),(670,1135041810500378803),(671,9298276039463032791218),(672,1135043461982617780),(674,26106331250),(677,4612231007314788188192),(682,6125535304028468298201679662481442),(683,124523824041332732282142752),(684,133606502392010),(687,136905574195384),(698,626470506440711321818253205680),(703,1139544860908814445),(707,14351864145614343323654),(708,37783101309053563100954672),(709,139104530219221),(710,85771571437601),(711,14315123789751604543522),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,3023169),(716,3514655),(717,3547451),(718,1022604971449958754996294475818),(719,1085466478122246174),(720,3481873),(721,1085492869623152852),(722,102261091418145),(723,1139536065151492256),(725,3449113),(726,3514649),(727,9335137998015148032176),(728,3416349),(729,3547421),(730,3023135),(734,136904365957321),(735,238046415151118),(736,14647165183078376472610),(737,12765561280206010277919),(738,14499591248083033849922),(739,26844528754),(740,26307657842),(741,1400987),(742,1445724207648178236),(743,1135043461848195210),(745,3350823),(746,11031603344631304355874),(747,3219755),(748,133603280773274),(749,3350827),(750,4169216388078565064718),(751,32340979549718945017839630),(752,3481903),(754,34155991687194967395319822),(755,34458075442046894512341010),(756,13355929156955920621615),(757,14315123807345938333762),(758,3383611),(759,1445688469694529562),(760,623996740063539188493866762271),(761,1418702609883824188),(762,2515266397298923014271456770277404),(763,3350845),(764,1130563),(769,4169432579003828797472),(770,3187015),(771,134156727967954),(772,27112964210),(773,14647165200672710262850),(774,27381399666),(775,14942313105852063088706),(776,15052993570294320398402),(777,3219811),(778,9335169527061702738093),(779,1562782060006162458),(780,3187019),(781,3219787),(783,3318091),(784,1139539913106481325),(785,309519165923708238828524412942),(787,3481935),(788,3514703),(790,130857454583977),(791,3394610782212584636447),(792,8412701700842472407194),(793,139104530219189),(794,76473745632148873740386504),(795,41875570517269519211360808892634472507),(797,133605361311945),(799,1026942225773822109),(800,1130526),(803,9335169527061703000269),(805,34156139369260889183739936),(806,16241475698),(808,16107257968),(811,12818268190),(815,3383659),(816,3416427),(817,3481963),(821,1121521663621824651),(822,810742502202245148),(825,4464621021529240887328),(826,16644128888),(827,851282596570955932),(829,297140974714950986839901093940),(830,16712097973),(831,15704604778),(832,40380046995603083977823513132835233839),(833,1562793056464879630),(834,11585118278274758623261),(835,1026919683100868776),(836,1441184320109936669),(837,130857051955366),(838,8892402621749313249456),(839,36271648728982117673140258),(840,1053937981860438171),(842,3416445),(843,76171182144862937690120394),(847,10551893412126692425745),(851,4169450593402606714912),(852,8892402627796627038377),(858,4888640138428559218757002584621115),(866,1130520),(880,1562766664964194318),(881,34155991763778153507848224),(894,133605831188693),(895,1695931),(908,1026942225236975816),(909,133603213525146),(911,8412701696994047139979),(913,133605831123122),(915,13825556558),(917,981883686357368922),(919,15033516128),(920,116561924391050),(922,24181431311140196295327758),(924,23879015370781403396653070),(926,136905507037385),(928,1974462),(930,1135006073687965820),(931,1630397080600928354),(935,1974318),(936,1139531665762648237),(937,1657452763560935472),(938,37782510941179011878223904),(939,626472924366164552817562976456),(941,133606435012778),(942,37783101309046964621672465),(1007,16309248198),(1008,13429788191944845393964),(1009,95667176218673),(1010,12322934001327489499206),(1011,1720391),(1012,1445708812606111776),(1013,3383583),(1014,2629919),(1015,2842945),(1016,157783945510944),(1017,106394622792125094088638496),(1018,1288079525166710815),(1019,10552654622728702066785),(1020,95668988412047),(1021,3547457),(1022,16712106185),(1023,157783677075488),(1024,8264979067335235330075),(1025,76171477315286115313942738),(1026,3383599),(1027,1585320401054597151),(1028,3579064711049474465818),(1029,194065950040078),(1030,1080943081916342302),(1031,139104933011640),(1032,594245071879327059109264850984),(1033,125358554366156),(1034,2213825487468602114080),(1035,1058466873409683663),(1036,1117025764602822863),(1037,1139543212648169673),(1038,1026937277300465809),(1039,8412670174545636294795),(1040,3547423),(1041,1058448728514674830),(1042,71635164107590728847581198),(1043,1441214006924009504),(1044,2482463),(1045,1080949679992578107),(1046,96722109052197495193927712),(1047,10551947470165694996494),(1048,10551974509357457203214),(1049,11142315338119512449038),(1050,100949475383920686996774982),(1051,15033565217),(1052,1466506),(1053,8781663602814647148686),(1054,1058470721632542810),(1055,11806479223655571611689),(1056,589330187870888980417432633482),(1057,14508844018487257410519054),(1058,139104596893867),(1059,9150639005139001606187),(1060,8966180598542350631118),(1061,1771099121151472033806),(1062,15571108015),(1063,176473763995662),(1064,270242368069033998),(1065,3579082725447983947790),(1066,3121505),(1067,544988887400284185),(1068,3514721),(1069,2892097),(1070,1445681871819456526),(1071,3579082725449863135264),(1072,2213825487468333629454),(1073,122407096840658888262115334),(1074,29319698112943135964528654),(1075,132506252288160),(1076,2744623),(1077,309517654212945806846964482062),(1078,1292586425543950368),(1079,3121473),(1080,124825760276270868144447562),(1081,111527576260509947222679626),(1082,86322065391674),(1083,3383643),(1084,2892123),(1085,1026944424931295389),(1086,3416379),(1087,2580767),(1088,3121499),(1089,16912564348),(1090,13960339658),(1091,1139536065151606984),(1092,76472970792327787375550618),(1093,1071961176731410602),(1094,9335151509361906786461),(1095,139103590367388),(1096,1026944424327389391),(1097,1414228693312036890),(1098,16980418780),(1099,8412701696994047139994),(1100,3547439),(1101,1556655),(1102,8781505959233354866731),(1103,16980418748),(1104,16309330098),(1105,9335137999664684073165),(1106,1925307),(1107,1720527),(1108,1071961176731410574),(1109,3383631),(1110,1121527164266995881),(1111,3416411),(1112,1135044010932404336),(1113,130855844044942),(1114,139104933011688),(1115,2744607),(1116,24181431293125797785845777),(1117,9335137981519990489233),(1118,2951834874649145237518),(1119,76171219038350535755956428),(1120,8781587041620982087824),(1121,990912328639307915),(1122,15570878639),(1123,11745443982),(1124,138548934582331),(1125,1089973374874959933),(1126,133055538389193),(1127,252227969559552014),(1128,16309330130),(1129,1085481872224755879),(1130,16711983288),(1131,3481969),(1132,1292583126337929242),(1133,1135030266030686301),(1134,1071985917487980717),(1135,1071971074416402571),(1136,94905289007684416478355482),(1137,1441182670238515217),(1138,2066251534878657216526),(1139,66526963769374),(1140,6494024117452704669832),(1141,8634062630277010899082),(1142,833263249520951440),(1143,1026944424058880157),(1144,3121515),(1145,76171219038350531997565097),(1146,1085492869623087313),(1147,2213825487468602064910),(1148,1080987619922919581),(1149,136905372745935),(1150,1071985919098314891),(1151,623997044361407779714067169424),(1152,5111783787408652635012525719142544),(1153,1139543212648317098),(1154,139104597278781),(1155,1139544862318485724),(1156,139104060407989),(1157,109411771653779054783848495),(1158,111230510447942460804562992),(1159,9335115476167445512380),(1160,1080977169931051089),(1161,136355548913776),(1162,132506252443855),(1163,131953073455153),(1164,131951059410991),(1165,14020088508102268911676),(1166,16712106089),(1167,133605361270938),(1168,13577366650333239574576),(1169,13893189774),(1170,1026944424931451080),(1171,1441184319908610073),(1172,1080963428250878096),(1173,851282596235452572),(1174,16644513965),(1175,14905419600110645796898),(1176,9298212923638247186507),(1177,16711614569),(1178,16710967353),(1179,1085491219147604166),(1180,1135044011537268948),(1181,9298172442926768193692),(1182,1094479175606419610),(1183,139104060407869),(1184,1076455978117480497),(1185,8781582535272575656075),(1186,134706416558269),(1187,12765628834750780817487),(1188,71032804604059206840533146),(1189,16712106153),(1190,8154384215269987958920),(1191,16175087785),(1192,32342160285471893740584991),(1193,18136064199188913963876366),(1194,1292566082363932698),(1195,139104597278893),(1196,1441220603993653277),(1197,9335151511563212128460),(1198,37782916774058281973399612),(1199,139102986313901),(1200,13356005721448725102666),(1201,1121528814340014256),(1202,104576031414278396255133725),(1203,623994626362167585065376424093),(1204,29319698112917294823981070),(1205,1288061931168718877),(1206,1949883),(1207,68916557171886655438127242),(1208,76472970661709651668844683),(1209,62871522110316105037914252),(1210,104576695564622343550132250),(1211,1071971074416271499),(1212,29319845736440270149648410),(1213,855780697969082537),(1214,134156727894203),(1215,15089945614031377539106),(1216,12349472943),(1217,184170345390094),(1218,4612203982417885093917),(1219,13577312604388730871887),(1220,10551947455322220896270),(1221,1135039612953829577),(1222,122408351372412926619615298),(1223,76473524289237686672859340),(1224,15973441711),(1225,9335079442422691332250),(1226,9298280542513307353309),(1227,34156139261164601313984526),(1228,1585381974309830688),(1229,132504641470609),(1230,8265082710607321956496),(1231,2213875027614258954266),(1232,133605831172274),(1233,1094479175606534313),(1234,1139543211641249949),(1235,13577312604388260962351),(1236,139104530292917),(1237,136905171419305),(1238,1562802403186180128),(1239,1071961176664031370),(1240,130307229188301),(1241,15906644173),(1242,1067478471113605320),(1243,16712106225),(1244,136905506963637),(1245,1139547611231781084),(1246,130857454583999),(1247,1441184319573041169),(1248,37783396483989137116569680),(1249,132507124703423),(1250,16711614581),(1251,133603213639846),(1252,12765561280205473407007),(1253,9298276039463033012434),(1254,8265082711149895884847),(1255,1508759207657734176),(1256,29319845686895725909377038),(1257,240188175867049786649616834577),(1258,986403780672577675),(1259,16174883007),(1260,71939794188743398680805580),(1261,8412557564211637756058),(1262,15089999657227509891106),(1263,3579082725447983947802),(1264,1139544862318485692),(1265,15168299174),(1266,136905372827856),(1267,76170591772482038329360528),(1268,136905507086549),(1269,1292601819780579388),(1270,37783101295536165739692064),(1271,16309199055),(1272,104576695564619044209549341),(1273,125358554316999),(1274,7010609527555657801867),(1275,75262421235841874316984368),(1276,76473561110659443088392348),(1277,8670825501939333308555),(1278,1032515441575152628765896966170),(1279,8929079917871554224297),(1280,24181431311140196295327761),(1281,13578425000094364835885),(1282,76171514199766513722564816),(1283,8855274904080005603375),(1284,133605428519114),(1285,1878135743177261116),(1286,15369437304),(1287,133055538405577),(1288,4612208486017445355549),(1289,1876175),(1290,37782916796570231252451357),(1291,130857454657702),(1292,309519165923766794971811274812),(1293,981843547941068830),(1294,11585037196439035723823),(1295,470473738778245959350233595918),(1296,157783945576480),(1297,270246766115545114),(1298,1121528814340161702),(1299,9335079445721964470471),(1300,1139547611231699131),(1301,1071985919098724522),(1302,79170139185167),(1303,626470506440742849764356899020),(1304,113259361722383),(1305,16242131145),(1306,13577312602188029493265),(1307,8892402627797767815313),(1308,13577366650333239771216),(1309,12765709898993713274909),(1310,15772278974),(1311,1925310),(1312,1080994218401956011),(1313,130857454813369),(1314,4169319975818400890911),(1315,136905171419337),(1316,12765628834750780792858),(1317,9335169527061367455956),(1318,1914091971288039472),(1319,8781713157805590683853),(1320,16712032488),(1321,5111761502069503500065462142222395),(1322,16712081634),(1323,927843788289327131),(1324,1139536064882999453),(1325,86441553765684210439553055),(1326,16175161534),(1327,1080966175620202523),(1328,9298280542513911333085),(1329,1441205211099496473),(1330,14020088509751939129436),(1331,133055538430150),(1332,16175087817),(1333,1085496717980573866),(1334,12322934001327489499150),(1335,8707921672962785788108),(1336,2039977),(1337,133606837936329),(1338,9335124487215729164461),(1339,6862837367098044964922),(1340,139104932921525),(1341,136904768766150),(1342,1441220604195176480),(1343,1657386792527921199),(1344,1441220604195110944),(1345,1089970077414260850),(1346,136904768766153),(1347,16711958729),(1348,1139539913106366621),(1349,837768498281513018),(1350,589328374482132537426266390696),(1351,8781505959783715651739),(1352,98967590600734),(1353,8892186424225972961446),(1354,1121528814138425517),(1355,1094505567106941094),(1356,1094505567107219622),(1357,1053911039865626654),(1358,133056477839526),(1359,1116978476005138460),(1360,8265123232005697019962),(1361,1139543212648366256),(1362,1026944420837302417),(1363,12322906976431257542726),(1364,12322906976431257542670),(1365,12986944725439192760337),(1366,129208187142310),(1367,1139547611231781052),(1368,9335151511563211866284),(1369,1135028616763613340),(1370,1026944424327389329),(1371,1139544860908757149),(1372,1058466873409249419),(1373,1135026959375114270),(1374,1657386792259280913),(1375,139104060145757),(1376,8781505959783715618955),(1377,136355683876942),(1378,1925295),(1379,1085491219280551951),(1380,133605831123135),(1381,15771516958),(1382,15771574302),(1383,136903292166328),(1384,12987016787981637378080),(1385,3579082725449796026397),(1386,9298276039463032750258),(1387,9187573055923261546705),(1388,589331096188585190322248999078),(1389,71939757268233653497479372),(1390,132507124932784),(1391,8265069165717538734161),(1392,113811198697502),(1393,104465954128047),(1394,36574175444400738629181472),(1395,1116991675178483832),(1396,13355924648408021327914),(1397,72846451457276749234413734),(1398,9298276039463032807609),(1399,8043708243427744768027),(1400,1062978719843999914),(1401,124806650757288),(1402,1026923531391565992),(1403,1135041812513841332),(1404,9150566931049000927325),(1405,65893947402878511943598236),(1406,1695919),(1407,134156727894235),(1408,1058466323049701515),(1409,8781492448984833540251),(1410,32988503203857),(1411,18777373921608059924081185396179214370),(1412,16308322334),(1413,13577853039091116277777),(1414,7651278878),(1415,13023946313719416619033),(1416,133605361016971),(1417,98967590600728),(1418,1053941280395296874),(1419,927840490828922958),(1420,981870484633411611),(1421,86446239585456102966550542),(1422,41875611089516366602826468447547793467),(1423,8265123242997524987979),(1424,4169432579003828666385),(1425,30789479948305),(1426,1008905284121591904),(1427,85768014356507),(1428,6862891406993494630427),(1429,225322920576877649162462814222),(1430,264946674421302480245042307086),(1431,264946673646399610962649014289),(1432,4746638510286148605683701219983407),(1433,132506722255014),(1434,12322780866295170981919),(1435,1441214007192444960),(1436,12322861933837510909966),(1437,1621361843598065703),(1438,8265069139324829949967),(1439,2914801762269296590879),(1440,4169216388078095278094),(1441,8043483056850581823504),(1442,2040037),(1443,1080965627274182828),(1444,134156727763131),(1445,27808651491857247890653210),(1446,1067478468093370536),(1447,708167596529302821601418797088),(1448,7010600518707471237235),(1449,1441218407722090521),(1450,123315045737123898500644930),(1451,8781708649257690849419),(1452,2213875024314985824270),(1453,37782510941179011878092831),(1454,1139543212647907497),(1455,794833976715789493584905240608),(1456,86744375574962615928217629),(1457,11584825526706189361181),(1458,3579078221850168655901),(1459,1139547611231649980),(1460,136905372827729),(1461,23878498762876394802511903),(1462,16711753912),(1463,132506990485670),(1464,1139544311153205436),(1465,8634085101539662078048),(1466,8855491110951476633678),(1467,1139536065151434912),(1468,1292559484488859662),(1469,8458542304514273450104985848602655),(1470,175),(1471,36271980896493828345233474),(1472,13577312602189237706800),(1473,9298140883638609731611),(1474,13577348635934797013040),(1475,76473745650166568704188588),(1476,1032515441575152628214060523546),(1477,94908277736062059536826418),(1478,8892357587952934846621),(1479,1734183115005916078094),(1481,211690075355078673),(1482,1445673074652561422),(1483,14020088509750865256508),(1484,6125886925546811478000937264873519),(1485,927827293534535741),(1486,136905372442797),(1487,1002758937318736161087940681743),(1488,1135041811104358579),(1489,1288072927291637791),(1490,1026919682631098536),(1491,68916815309192502525001883),(1492,9335061411529963667552),(1493,2914855805465093472273),(1494,10469777441),(1495,34156139337732942140399648),(1496,34155991763780352463994912),(1497,4611902208803768344590),(1498,9298140877039728304144),(1499,1135039057962598461),(1500,8855419025868774957083),(1501,111232981865750740873904160),(1502,34155733486838174024327200),(1503,264946977058585738679398146062),(1504,1585388571379499040),(1505,16712081592),(1506,4612231007312640475165),(1507,309517351944682983435171766286),(1508,126039482375448200147853343),(1509,986401580642426958),(1510,136349106462736),(1511,136355683368976),(1512,139104932765880),(1513,32342123247850964247633937),(1514,986401578629161038),(1515,134706416533711),(1516,9335174031210683146397),(1517,9335174025712655638685),(1518,136354475171936),(1519,871584749912701461206173081632),(1520,1080962878159519856),(1521,9298212975316300472413),(1522,71637008782007447731953696),(1523,32342344752912628957028366),(1524,1026919682966642856),(1525,1117024664151253160),(1526,777502516148493539412450148399),(1527,747786513489713412628992614414),(1528,8855491099955487432747),(1529,86447494243346117275418638),(1530,927843781712404495),(1531,794657),(1532,86446239810705904330080280),(1533,747788327321254800621033611302),(1534,1116994968679555130),(1535,16980582581),(1536,129208186880071),(1537,1135043453861503065),(1538,9298275991627162722397),(1539,9298086840441269624910),(1540,9298239962829606887517),(1541,5801393130689613225708247631265823),(1542,9298240005716868702286),(1543,940910601039015841510602686524),(1544,264946977058585738679398121486),(1545,130857052037286),(1546,9298140900131283918875),(1547,9298167940976811344081),(1548,86446239720610822038487071),(1549,8929151952371149709393),(1550,708174246064032542235635736590),(1551,9298212957725321977899),(1552,1026919682631073959),(1553,86446239810705904330080287),(1554,8043618171433854951451),(1555,10552519480646496944159),(1556,16443416783),(1557,940906974040123966614305194044),(1558,264946674421302465400494333966),(1559,9298276039463033086162),(1560,8781587041621317828747),(1561,123159127375905),(1562,1139531116342124698),(1563,4464548965583060967449),(1564,74054823978158554413744268),(1565,91282533105681783849156622),(1566,4612231007314788180000),(1567,4612231007314721071136),(1568,1974447),(1569,76473450479738993235148974),(1570,72846562308897770688823494),(1571,1564718),(1572,76171292771278136769462476),(1573,15368724513),(1574,7010605019008228081803),(1575,8781505959233355604017),(1576,8634067138824709456011),(1577,132507124932816),(1578,990912328303599755),(1579,1695882),(1580,1058466873409683595),(1581,8117553796213143863435),(1582,2654107219478794404028812678106017750018474126),(1583,1053963823471001807),(1584,41875712506517959034315403026279145672),(1585,14020088508102268911645),(1586,1094500068475175116),(1587,940910601039015830519781490746),(1588,14832804047),(1589,1080980472493310064),(1590,601709589665870997346227699912),(1591,11409670190),(1592,102265050841121),(1593,856730678146176996341057290266),(1594,69291121041790809157195973726378098714),(1595,4888650044668587561958805031215270),(1596,8043185770893374914574),(1597,1053965465220816927),(1598,1008919575892967457),(1599,1950108670390173727),(1600,76171514208777561670688989),(1601,4868357728522676066361613405093947),(1602,119853277724705),(1603,76171292811808883946930332),(1604,15237492540627860709402),(1606,119857237147681),(1607,95664692748331),(1608,85764121813020),(1609,4746623632637560902515991628865568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533051,get4 s2533051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be438b80e912a1 0x2c743d383e10fa2 0x9ce64383e104e6 0x2ac0b989410429) (w 0x1e5c3c387050f1e 0x2ac3524215800e 0xbcc1378b4b1756 0x74c1c9494182e6)) (q (w 0x1c3c35b80ab04de 0x2caa1c9cc931282 0x1c5c60f86bf03a6 0x28c410a83930f4e) (w 0x10ec00380e3020e 0xf8431b86b509b2 0x2b6a10ac40f049a 0x224c4fe463788a2))) (q (q (w 0x18dc539887a8d6b 0x9cc209821509a6 0xad415b841a842b 0x14b629689b684e7) (w 0xe4c35781d31661 0xf8410a874f106e 0x1e242a587948727 0x1c2461f87148c6f)) (q (w 0x1eb45e485b69127 0x224c31b811314b6 0x31da31bc26f09f6 0x1c0f38297028a) (w 0xf846298a050c6e 0x8ac4c04893849a 0x145c31b800703ce 0x106c1d683b313d2)))) (q (q (q (w 0x8541f088930656 0x2daa31bc4d50726 0x7340f3800702e6 0x152c17b87a49127) (w 0xf8413786370f32 0x2fdc3844637842a 0x106a4a0c2150c6e 0x13d428b832b075a)) (q (w 0x79c0fb851b094a 0x1c129856d0ade 0x21dc0b9859b0d26 0xbcc5248b4b0c7a) (w 0x25041f08c7b0156 0x85431b8c330726 0x1e621c9c4d504de 0x18dc1c98941990a))) (q (q (w 0xcbc6244393842a 0x1ad231bc8490886 0x1ad62fd85fd0bda 0x1c2fd87eb14b5) (w 0xd64436869e95b7 0x1a36195868c963b 0xe4e10a86370725 0x2cc60a28ac10255)) (q (w 0x1a4a8c9510f59 0x185c2e14b6b80b2 0x10fc61746178156 0x28144f48c169723) (w 0x79c14b88a8982f 0x296c023800709b2 0x31cc31e882117e6 0x3dc58e86bf049a))))) (q (q (q (q (w 0x1e5c38b87a70156 0x85431b83e10f6a 0x9bc60742158726 0x204e46888128727) (w 0xef4207841313e5 0xe3440948a991a2 0x103c209826f1432 0x1c1422787110e1e)) (q (w 0x1502468c21507c2 0x145c2f383b30412 0x5bc0fb8085071a 0x20fc12a82530b86) (w 0x1a4c3fd859b10ee 0x1e541c9826f0d3a 0xf843c587910f1e 0x1a042c0ab09f6))) (q (q (w 0x1506340816f96fa 0x16463745e787c2 0x5b42db80e1008e 0x204c1c6861718ea) (w 0x9bc2f3840f0826 0x214055821507c2 0x29f2042c21511a2 0x1c1c36780ef0486)) (q (w 0xe8c3d2869d0ff6 0x21610a83e1010a 0xef445582c3154d 0x286448d838d0d26) (w 0xd5c4e045e786ae 0x1c3c3888715094e 0x152c3228bde8c2f 0xbc430b8bc901ee)))) (q (q (q (w 0x13ec1378a531906 0x153c0ba42f187c2 0x1e7c256869911ae 0x1e1c3d083a30f4a) (w 0xf8404282f10f32 0xbbc4ae4085842a 0xe0421d42f1871a 0x185e6438084895b)) (q (w 0x204c29184a505e1 0x103c20983e11092 0xbc610a80850c2e 0x1a2c099823515a9) (w 0x136c424844309a2 0x18dc13782f08a47 0x114456a42f1810a 0x3c43f94617826e))) (q (q (w 0x1a063c487050d9a 0x1c0d7807717f5 0xb9c44c8313005a 0x1344255869d05d6) (w 0xb3409d81450ade 0x1a2c252832f036a 0x136c4248c610d2e 0x1e741f0826f107a)) (q (w 0x85404282f10f4a 0x2d14293855c810b 0x29ea0dac40f0826 0x204c24082cd0a1a) (w 0xbae20981b510f6 0x3a463f42f1881e 0x113c1c986e90d3a 0x8541f08c870a82)))))) (q (q (q (q (q (w 0xbc60428b4505e2 0x31d412a819504a5 0x66432786450b36 0x1fd20cac19910aa) (w 0x1c445e480f70b6e 0x1ad40ca43138bce 0x1f2c38780ab01ee 0x54a0cac4fb0e66)) (q (w 0x2a9c24881750586 0x1a64455865f11ae 0x246c25383570d26 0xc4c0ca415385e6) (w 0x18dc1378c8314a6 0x65610a83e105e2 0x2922032c0650069 0x2dea178c91b1102))) (q (q (w 0xe4e2db831390fa 0x113e195833105c9 0x12462ae845b0a25 0x1a289ca9b0e21) (w 0x7340ea85419302 0x38c53e8a810476 0x124624883bc8bcf 0x179a35ac3ad0766)) (q (w 0x24ec1d1869d0ff6 0xbac3d083e1190e 0x1e7404282150d6a 0x32140cc4085832a) (w 0x18dc1d1869b10b2 0x1e1c1f080850f32 0x2160ca82150f42 0x231c02380e10e2d)))) (q (q (q (w 0x20840b68c1f000e 0x31cc179863d1696 0x321c5c188c90fa2 0x1e5c3d3824d07c2) (w 0x3bc31740e1810a 0x204c1c686dd0e2e 0xf84070840f0826 0x2722070c0850f4e)) (q (w 0xbcc38b80f7135a 0x1ed431b83570fa2 0x1e9c3cb83e101c2 0x21610a80850fae) (w 0x1eba070c0e91921 0x251c387419596e6 0x1e1c1ab87a0842b 0xe8e179896085d7))) (q (q (w 0x179e3cc8a5b0e11 0x221c34dc9d70e81 0x2141268415111e 0x1e1c3178704907b) (w 0x1fec1368b36907f 0x18bc31e86df0e22 0x291242acb27079a 0x1b3c38387a10486)) (q (w 0x2df400388550f4a 0x2156409838d107e 0x215407184ad01c9 0x103420883e1107a) (w 0x93420a888f110e 0x9b45a544ad810a 0x1bb458f81730142 0x19cc57240a18f5a))))) (q (q (q (q (w 0xe861d081988ce7 0x2fa050c0a10e9d 0x9b414e8bf9011e 0x2a7c3fd88210b66) (w 0x9341e689790c7a 0xcac278408f964e 0x145c20e845b0ae2 0xef4119852f0a32)) (q (w 0x23a05fc4d50e82 0x310400380bf071a 0x2845d683e10142 0xeb405f408f87c2) (w 0x1ac444988bb083a 0x3fc1368b19163a 0x1bac3cc879f0e0e 0xf843a0808f0f0e))) (q (q (w 0x1b32047c4ad010a 0x1e54374826d10ae 0x254438440a18f12 0x1f3c61b86d4817f) (w 0x190c43b8a490de2 0x16ce59380bf0fe6 0x2eb437680e90e11 0x20f42d980a0907b)) (q (w 0x2c641ab89de8143 0x1e1c3cc87070f42 0xf84047883d0142 0x1a6c52c408f895a) (w 0x29622d9c78d0143 0x215626a869b18a6 0x1c246208113000d 0x296c10a48578f5a)))) (q (q (q (w 0x193c321882110ee 0x21541c6834d085e 0x105c20c83e11026 0x13ec42b8c41000e) (w 0x214256808f0b66 0x29641c188548b67 0x16cc41b8bf70f56 0xe0e04784ad010a)) (q (w 0x2141c1879d0141 0x2fc3c440a1811e 0xf8441f40bf87c2 0x8562e182148707) (w 0x85443b86430fe5 0x204c1c680bf0706 0xf840428419082e 0x1c2407786d0817f))) (q (q (w 0x12b405f821597ee 0x2cc2047c0a1011e 0x75400384e3052e 0x1fec46b8bbb039a) (w 0xd5c0cc864f0c92 0x1e943cc87a1190a 0x12b4050808f0f0e 0x79c0e4408f87c2)) (q (w 0x204c1c6862e8143 0x110c197858b044a 0x23c04283e11092 0xcbc2c5841c817f) (w 0x2141c1c8490886 0x57c3198b248833 0xb3425e868b0956 0x57e04288490886))))))) (q (q (q (q (q (q (w 0x28fc256c2370d15 0x16ce44384db0886 0x21405f879d0f32 0x106404740bf811e) (w 0x161205fc0bf084a 0x110c22a8a59095a 0x1066042884909b6 0x109638283570e21)) (q (w 0x2fe0478419017d 0x221c17382e10955 0x21241c184550876 0x2fc071808f010a) (w 0x296426d815e8833 0x21420c84150f56 0x23e05f8bf7011e 0x2d1405fc481110d))) (q (q (w 0x4a20afc5290aba 0x42c5be844f00ca 0xa340d588450662 0xeb420e89f9043e) (w 0x157440783110922 0x23c0af80bb0a52 0x2d145ed824d010a 0x21404785290aba)) (q (w 0x14a41138a3e80cb 0x214047880f00ca 0x21dc4b2865680cb 0xf843a089590bf6) (w 0x1b943b886c90486 0x2163b0876b0ee6 0x214047c4d512d9 0x19420f893b01c6)))) (q (q (q (w 0x145c1198740810b 0x21604283ad0766 0x197c4e5843f0745 0x319c50c8693071a) (w 0x1dcc372876d04f6 0x226a05dc7610ed6 0x27f42fe4227852a 0x1c445dc824312b2)) (q (w 0xc463ea86f30dae 0x25c2898059143d 0x1a544fe8c0f0ade 0xc440ea829f0bfa) (w 0x1c5c5b08c0a8623 0x10663cb86f90fa2 0x1a417443118622 0x8142e7831104ce))) (q (q (w 0x24ec071896d0b06 0x19405d822706ce 0x1a6559841f07c2 0x38436180fb0dbd) (w 0x1a604280688177 0x318a070cb9b0f2d 0x1b943b683a311e2 0x2d243b0876b0ee6)) (q (w 0xeb41d986fd087e 0x1941f0808500d2 0x23c3b14069990e 0x2602042c06900ca) (w 0xa740e680fb8476 0x2acc59b8367053e 0x30ac34e87fb083e 0xf843d386eb04f6))))) (q (q (q (q (w 0x3a438343118f42 0x1a437580850622 0x13644c84069990e 0x107c6408068810b) (w 0x1ba44c487048623 0x1d8421b8700889f 0x1572256c227086f 0x146c35b87cb1616)) (q (w 0x235c1e5856d05e6 0x17f42ff88770d2a 0x15be13d829f0bf6 0x113a056c0ad104d) (w 0x113e5ba80e113d6 0xa7c2488a0b0bf9 0x15be2b7827b071a 0x1bcc35182f30c45))) (q (q (w 0x28c4227856f0de2 0xba220cc4191232 0xa4017894d0356 0xa4400c80b9174e) (w 0x29c433e8293040a 0x12b41b384370832 0x2d14559806507c2 0x1ad421180e30622)) (q (w 0x2cda00cc41f00d2 0x9ec631836710de 0x1bac3cf87a1044e 0xf8400c87a70ec6) (w 0xc4420f8ab300ca 0x1a435a893b01c6 0x259a00ccc87083e 0xd644e9406989aa)))) (q (q (q (w 0x1aac3b282f30173 0x2143b0876b0e02 0x23ca188c0e307c2 0x92a1b3c4d5025a) (w 0x145c1b389810402 0x1a3416083ad0766 0x135418881e715ba 0x109a125c06904e6)) (q (w 0x194125427393ea 0x2d1460b424b8032 0x1d8c14a82728623 0x31406580650496) (w 0x92e00c80690622 0xd9e32788211845 0x1c043b28bfd085a 0x1941f085d90833))) (q (q (w 0xc4406280cb01c6 0x92c003801900d2 0xb04042876880d3 0x21620784131316) (w 0x292400e80490105 0x22ac43b83390796 0xbcc1ac842f0c86 0xa5c0e08980803b)) (q (w 0x2e435581e709aa 0x2143b283e10e02 0x1d942d2876b05e6 0x19400c80850ec2) (w 0x1bec00e86a48093 0x56a00ec70f0e06 0x2bb42e7892d030a 0x124041c145138e)))))) (q (q (q (q (q (w 0x2e46298a048173 0x6404284d513ce 0x46454740b980ca 0x4620e0c295015e) (w 0xa540a0897b1582 0x2b9c2a58b248497 0x99c1f0824b0e8a 0x704139828304fe)) (q (w 0x133c109841f852a 0x79c0e082730506 0x19404284d50172 0x2e600c8049052a) (w 0x92c5468c4b1649 0x704139827f0506 0xa5405c883703ce 0x6404284d50092))) (q (q (w 0x2814041404980ca 0x1943b1879d13ce 0x9cc13380448173 0x2e40f381c1083e) (w 0x1d8c3cc8295190a 0xf8404280490f4e 0x12626a801900ca 0x2a2a042c98b10f5)) (q (w 0x106205cc1e903d6 0x214024800707c2 0xc4403280190ed2 0x640328769010a) (w 0x92e41c818e8383 0x9ce17485cb0bb1 0x152a0e0c08f0381 0x1d8c3d2827304ce)))) (q (q (q (w 0x23c3b480848833 0x107e2d28764810b 0x58441b816711d1 0x63c1328ba51346) (w 0x9cc064827f0506 0x107c14982050c2e 0x12404281c100d2 0x21418880650032)) (q (w 0x1472024c01900ca 0x1a4c1d1856908ee 0x18e443b88d70cc6 0xbcc50c83cb04f2) (w 0x10ac0ba4069894e 0x197c42c866f0d26 0x2161ab84a70cca 0x1d940428b910745))) (q (q (w 0x1dc4034838d1152 0x1d843b587730eda 0x17ec14d406987c2 0x246451881bd100a) (w 0x8ec5a3816711d2 0x994004816d1346 0x9fc14180cb000e 0x47413980af04ce)) (q (w 0x114445485110526 0x143c1394085844e 0x216042817592fa 0x23da0c7c22700d1) (w 0x246441b81c19462 0x59c0b688e9000e 0x271c38d8af3168e 0x9fc14180cb023a))))) (q (q (q (q (w 0x9cc23282670192 0x1a4042818f12da 0x21603280190092 0x5d20c7c3570f95) (w 0x640328069010a 0x2a1c43d40698092 0x6d44098b450a1a 0x2482042c40f0826)) (q (w 0x216433781990532 0x6d61ab86650cbe 0x24840108c890cdd 0x19542ed897f02ee) (w 0x6d44b084950272 0x129c1ab827904ea 0x1db43b282f302a6 0x1d843b587670ee6))) (q (q (w 0x54e27181b90e3a 0x1ebc1d188f11235 0x54a0bbc7b50f5a 0xf8427d8085044e) (w 0x1e3c5ba849282a7 0x46412f42658f2e 0xa6614a89f51072 0x54a188c4e31159)) (q (w 0x64034804900ca 0xd5c0da858882a7 0x1d9400383a303aa 0x1d843b587730eda) (w 0x54c21f8273036b 0x1940248019010a 0x63a211c06907c2 0x63e19e833b05e6)))) (q (q (q (w 0x2cda0cac1950f69 0x303c34e87fb1866 0x72213c7910e96 0x1f448c8a31119e) (w 0x2d1c0b3841b0656 0x252c2b283b30476 0x10fc0bb806517ee 0x120c05e800707c2)) (q (w 0x8e200ec3e1084e 0xa4c10282190286 0x334133801c817b 0xa0c13f8af30196) (w 0x21421f81b50846 0xf8403280490032 0x248200ec15300d2 0xbcc0ea835710e6))) (q (q (w 0x1dcc3b68765000e 0x1c9a065c7610ed6 0x9cc06540cd815e 0x92a0bbc3e1010a) (w 0xa0c10182930cd6 0x32c15e81770192 0x1bf420d83e1010a 0x1a40428153003a)) (q (w 0x76024801900ca 0x1214358801705d9 0x1624395834d06b6 0x9cc133827f0506) (w 0xb34041874d03aa 0x1e9c3ce83e110f6 0x106200bc7a10f3e 0xf8400b8799190a)))))))) (q (q (q (q (q (q (q (w 0x1d1a00bc7630f4e 0xc4432f81c5087e 0x1cac34981cd0282 0x9fc1418c2b0b12) (w 0x138c14a829904ce 0x1e841ab879f094e 0x1d346428bae80d3 0x5c042879900d2)) (q (w 0x1d8c3cf87a1094e 0xf8400e87870f4e 0x5e024801900ca 0x5a00ec1850231) (w 0x148c00b40498c6e 0x64209887b14e6 0x1240328769002e 0x12445280168093))) (q (q (w 0x1a651881bc8093 0x20e1d683b31691 0x18dc02480850031 0x2fd40de4017802e) (w 0x62408e401983aa 0x1c045fa8be68093 0x1ff452c40858ec2 0x1db4239864a8193)) (q (w 0x29cc2528bf70956 0x1d841f08849059a 0x5c032876914b2 0x1bc45a087ca8197) (w 0x1340ee88ce8283 0x1ecc07b871482a7 0x6d650d870e82ef 0x1ebc35980e70e11)))) (q (q (q (w 0x39e3cc86ed0f5a 0x33a101c5291295 0xe3405640cf95e6 0x90c5be8813000e) (w 0x1dc41798c710d92 0x1a6c3b687610ed6 0xf84208840d110e 0x21400340ad8ed2)) (q (w 0x1db2125cc41010b 0xbcc1f0824b0742 0x2b43b280ff0ec2 0x1dac3b180170dca) (w 0x169421740ad80ca 0x1db41ab88710c86 0x1dac17987650d36 0x1d84056841514b2))) (q (q (w 0x1941f087690ec6 0x233c38240ad802e 0xbcc34183ca8497 0x5060a0870e84ff) (w 0x92c0a0827f18f1 0xd3455a8a311232 0xa04579816705da 0x8ec49680bb1562)) (q (w 0xe3428689c7000e 0xb34409846508b2 0x114427184d5110e 0x5c1f0841102ea) (w 0x506056896d0106 0x1e443668b0f0d01 0xbc17441758f2a 0x246442f424b8bb2))))) (q (q (q (q (w 0x5d403e80e71222 0x5840b3883d0216 0xa1428a8009138e 0x92c13385730502) (w 0xf845be812b000e 0x25b41028293002e 0x1074198832b057a 0x2b40a0808f0106)) (q (w 0x1f4143827280fb 0x5a03ec017015a 0x19403e87690b66 0x20e03e80170706) (w 0x20c20a80cb0ec9 0x20e032807d002e 0x1f604188a500f9 0x1b943b18b7d0109))) (q (q (w 0x57c3b580650eca 0x324032801700fa 0x1da400b807d0a52 0x2fd4467408380ca) (w 0x31c43b681d50e02 0x203c2ae823b090e 0xe0c3b48529110e 0x20c562800700ca)) (q (w 0x2a2a042c01700fa 0x2f6452c848b0cfa 0x20c04287690a52 0x19600b807d00ca) (w 0xa0414280bd15e5 0x194514811d0496 0x21ea00bc01700fa 0x17c438a40659466)))) (q (q (q (w 0x1dac5df86e480fb 0x2ca2041c7630ec2 0x37a042c0db0fea 0x75c5cc40ad809a) (w 0x13843e987590f9a 0x19c26a84e309b6 0x248c02e8c5680cf 0x2f0c1108af6817b)) (q (w 0x77442840c9936e 0xffc50740cb809a 0x10e421d888701cf 0x1004032412b8f82) (w 0x18420a0c7c100cb 0x10e20afc3bf0786 0x26aa0b3c6f50282 0x5d626a84bf0882))) (q (q (w 0x6fc19d813b1801 0xa842fd88051156 0x1d6435d80790202 0x7340f081e9069a) (w 0x110425c821313ca 0x245436c87931486 0x298411d82211506 0x1f042b289b7016e)) (q (w 0x279203cc47b09aa 0x14d454188f50986 0x1e453c89b7016e 0x29f203cc7c108f6) (w 0x4220ebc82f0fda 0x42213fcc5700ba 0x1384167834906ea 0x1004466427f84fe)))))) (q (q (q (q (q (w 0xa663e0843511de 0x157411d84730c05 0x224445383af0ac2 0x1aec0ee8299069a) (w 0x1f04071827f020e 0x224213fc0790fa6 0x9fc21c843b18d2 0x7342a0427f8f82)) (q (w 0xa7c59b829d0476 0x38c07481668533 0x5045d986f482cf 0x16409584390fb6) (w 0x1f4c0ea827f0f26 0x4ae389816700f2 0x84413b823f0b29 0x1b6402c8851119e))) (q (q (w 0x1efc0a082ed8dea 0x75413f87930e76 0x151c30680790fa6 0xbb20a0c71302ce) (w 0x9fc3c9873b0f7e 0x183403c87d303aa 0xbb638981670a8e 0x16540088197053d)) (q (w 0x8f411f87fb1132 0x75455e86030cf2 0x8ec59143118ba6 0x1aec18884730aca) (w 0xd3417681070db2 0x59c0958141086a 0x151c39d87bf0c1a 0x1e4c38980790fa6)))) (q (q (q (w 0x158203cc16f04fe 0x2182095c247043a 0x1f320a0c4c7127e 0x11c4674167947a) (w 0x2b040c281cd118e 0x1c27181450c9a 0x1f6436c82431646 0x2f3c389807901e6)) (q (w 0x24b407c427f80f2 0x1c4c08145147e 0x19c15088e3039a 0x16ec3f585e10bf6) (w 0x90c3b7871301e6 0x19e03c87d90db2 0x11c3d1830b1245 0x37c3fa864d0f26))) (q (q (w 0x9fc3b78067015a 0x1c4c03c8bcf01e6 0x1b641218b2280cf 0xa5c3ac87130fb2) (w 0x19e03c8bcf00ce 0x9fe04e8b95137d 0x7340ea8a370fa5 0x11843c9805911ca)) (q (w 0x3bc03382cf08ce 0x4ec3ec82430e26 0xbb603c81450eb2 0x1643c984e11075) (w 0x9744654311808e 0x1ec03b8107004a 0x41c465433184ce 0xcc4014843b04ba))))) (q (q (q (q (w 0xe1414e815d04ce 0x5b43e985fb1336 0x2e3c0e681d50fd6 0x193418888e501be) (w 0x5143ac82ed046a 0x1c4c07780670276 0x1e43ec86d90486 0x3bc413816e82bb)) (q (w 0x1e43ec82430e26 0x1c4c36c80ef109e 0x11c12ec7410fa6 0xc44167879285db) (w 0x124220431180b2 0x231c0e481e7091a 0xc4400384e3027e 0x1e40ae82ed04ba))) (q (q (w 0x233a09fc0670e26 0x3bc14b87590622 0x4fc36c82430e26 0x57603c87d900ce) (w 0x232c04e8b950539 0xe1421d81070dea 0x90c0ae81d50fa6 0x1d6418886d901de)) (q (w 0x4fc14982970ede 0x1e43ec871300ce 0x164459879280cf 0xb7c3264079808e) (w 0x4fe27b806702d6 0x10603b80410215 0x16ec46b893309d9 0xc84275407781b6)))) (q (q (q (w 0xd74321866f085e 0x1cec3c0852482bb 0x1ec407b80db00aa 0xcc05e425d80ce) (w 0x2cdc133826285bf 0xbb614986790ff6 0xbb427584a902cd 0x19c3d8835d05be)) (q (w 0xeec1b841678526 0x1e8c18589d5112e 0x161c04c80a50dea 0x1dbc0b385eb0c22) (w 0x36c326809704ba 0x1e043df87c10fd6 0x19c3d880f70e76 0x14402a80470a8e))) (q (q (w 0x1643c9804b0d76 0x24cc27440998e26 0x8f411f81250346 0x209c59b860f0476) (w 0x1efc2fd866f02ba 0x19c3d8873b0f02 0x1fac04c80de82bb 0x1c4c07b86d902ba)) (q (w 0x1b6204cc0670f62 0x2640aec7d9078a 0x1ec204cc0670f62 0xcea0aec06702ba) (w 0xddc09f416780b2 0x1640f4879309ae 0x233c54186bb008e 0x3dc11d82471646))))))) (q (q (q (q (q (q (w 0x1c4c5e180670f62 0x2643e9815d016e 0xd3c1f2842e8133 0x1ac0488430827f) (w 0x7740a985a10c86 0x306c3c985bb0fd6 0x16c02f80df0d76 0x1ae03387b1008e)) (q (w 0x8e2048c3e11235 0x54e14b81451072 0x231c0c2812b0235 0x8e45e187d300d6) (w 0x1c4c07b8297028a 0x54c36c80670f62 0xa14271822880d7 0x1ac12482471506))) (q (q (w 0x1f4c60d8b5e8237 0x7340f081df0542 0x9241238a830476 0x1ec403586d90206) (w 0xa5c445415d80ce 0x9241238a8302fa 0x19340ae84e300d6 0x57402f88c682bb)) (q (w 0x91c541864d02fa 0x3720aec06b0492 0x11c38981df813a 0x1bd42fd87eb118e) (w 0x574133828b14c6 0x19340be811b0ede 0x9241238a830476 0x1ec403586d90206)))) (q (q (q (w 0x5f4463411b80ce 0x1ac12482471506 0x1bd4133808c82bb 0x1b640818959053a) (w 0x2b2046c0670f62 0x2342fd817d8fd6 0x1aec08687930e26 0x16c02f80290046)) (q (w 0x40c123823b02ba 0x19c3d8806b0db2 0x1ae326811b0fb6 0x27fa046c0b313b5) (w 0x233a059c29702c2 0x1c4c5fb86d90486 0x11c3ec80670f62 0x138c0e281cd118e))) (q (q (w 0x46e14b806b028a 0x1ec43898bf7119d 0x79c35d415d80ce 0x233c5f58793009a) (w 0x11040e689230486 0x1c4c36c8bf70166 0x6140c48ac10066 0x51408d864d0056)) (q (w 0xa5c03587d909c6 0x37a035c0670f62 0x626025811b96f2 0x876123821d0abd) (w 0x19c3d880f70e25 0x6ee0a581ba8453 0x8c4304886300ed 0x110440c89e30a8e))))) (q (q (q (q (w 0x248c185830d0f46 0x1934114873b0f02 0x1643c98055008e 0x1d643e981d50e26) (w 0x1e4c1a6837700d6 0x1c4c035875900b2 0xf0c1df809880ef 0x1ac3ac80670f62)) (q (w 0xb7e149826284bb 0x1e4c03b84e100f1 0x1c4c035875900b2 0x1f4c0ea825c80ef) (w 0xd241a683770862 0x1ec402e84e1059e 0x1934035875900ce 0x37c3f586430db2))) (q (q (w 0x1e6389822900ee 0xf0c176c3bf16fd 0x10c4217831b078a 0xf1417643118672) (w 0x24c10b892e85db 0x18241218b5302ba 0x16ac03587590e76 0xd3c17685fb0b72)) (q (w 0x1fac321831106a6 0x1c4c06f85bb0c4e 0x1e43c9822900ee 0x1e0403387b10db2) (w 0x2f0c3ec415d8f7e 0xeac049823b0486 0xbb4216815d0c1e 0xd5c1a9834f0fa6)))) (q (q (q (w 0x1efc03c87930622 0x1b6403387b10f02 0x16ec31385b90b56 0x1dc06f87eb0c86) (w 0x1e8a03bc7130452 0x25dc1cf83e31112 0x135c30887db1182 0xd3460d8363131a)) (q (w 0x1b6412e8431085a 0x1ec43c087c10c9a 0x844092859500ce 0x1cec591884b0296) (w 0x2c140e98189032e 0x37c3f586430f7e 0x1d6403b86bb0096 0x1e6389822900d6))) (q (q (w 0x10841b2825d0019 0x62403387b10f7e 0x212c0a58b050422 0x16ec2d08b2303a6) (w 0x12c06f87eb0c86 0x1ac3ac80770d76 0x10c2006c7130452 0xab4158835f0132)) (q (w 0x190c00687d300f2 0x74c02580df0fd6 0x8a438980770d76 0x1ac3ac80670f62) (w 0x19e26a8962801b 0x1ea035c7eb1745 0x14d44db40418082 0x27940d7806680ef)))))) (q (q (q (q (q (w 0x1ee3f488e280f3 0x2660b98a810fc1 0x1a3a0aec5450b1d 0x6ec2aa418982ae) (w 0x1be03780d6832f 0x219206bc32d0941 0x99c2bf41bb86ae 0x1fec46b829f134e)) (q (w 0x754218864f0c92 0x9ec59b422986ae 0xab61e2842c84bb 0x242158c3e70795) (w 0x514238409184ce 0xc46161816685db 0xd2198c1bf000d 0xc2c4bb88df00be))) (q (q (w 0x12840e18212806b 0x9520e1c441147e 0x10e21afc1a30336 0x2dda1b1c415020e) (w 0x115c47a437190ce 0x10cc40d438393ca 0x25c39c439f910e 0xe861ea899305de)) (q (w 0x5d624488b502e9 0xece05588d9105d 0xe0e4db80770705 0x189c21a834d0671) (w 0x37460885bb07c2 0x2afc21743cb85e6 0x1d2c471860110b2 0x1abc3c48c7d03c2)))) (q (q (q (w 0x2e741c18213069a 0x2c5c2618079098a 0x14dc0ba84d500ee 0x104e5e1823b136e) (w 0x2426085bd0e61 0xda403c89e515e6 0x5d422b85370826 0x15ea0bac9b700ee)) (q (w 0x2143b144138806 0x12d44874085984e 0x127419289d88833 0x10860ea86028837) (w 0x1d42211c1d50f21 0x5b42504427850a 0x10de18483de8857 0x372227c3e70859))) (q (q (w 0x11fc07e44598ffe 0x20e550808281fb 0x754413805910b9 0x119e0998b8688cb) (w 0x986130869104bd 0x11c61aa83510c21 0x1fe1ea807f07b1 0x1e4448882f31401)) (q (w 0x1a2223bc6b90f96 0xa145f0448581d2 0x99c51044878502 0x12360a289c68917) (w 0x12563b18c8d1059 0x12ae3d080ab0ed9 0x127a256c597134d 0x2cda0d3c57d034e))))) (q (q (q (q (w 0x7345ae44ad895a 0x1be038806e897f 0x1c60ee87f10d3d 0x1a1a065c0f30195) (w 0x31408544cf83c2 0x6b416f857d00ea 0xa140208be9035e 0x246403440c583fe)) (q (w 0x13de241856480d3 0x109a287c1d51241 0xc9406b44278822 0x144626a8a2481af) (w 0x276a28bc22b1785 0x30e429e451d815e 0x61446345239742 0x14961d7839c830b))) (q (q (w 0x29022aac227000d 0x15f406982df0666 0x2ec4fd8415015e 0xa4c07185171072) (w 0xdc47f843c8667 0x2bc43d80d3007e 0xccc2b284810176 0x145c46a8839040a)) (q (w 0xde10a822b01c6 0x2bc01fca7112e1 0x1a1a069c8d50526 0x23540ff84c714e2) (w 0x158429a85270456 0x15f411588d50aca 0x1f2c60887a08667 0x30443cc443d8e22)))) (q (q (q (w 0x10f45d887090f5a 0x1c445d88708887b 0x31221ec43d00b2 0x7c40ff868702d6) (w 0xcac5388687036e 0xa405a8025083a 0x15c42b2853504c6 0x34c19988d50ac2)) (q (w 0x8ac28b85550372 0x316149883903fe 0xa4c062825b007d 0xfe11588d51072) (w 0x1582062c181036d 0x8ac27b40d38a46 0x16ec46b8a7e836f 0x1e443cb80db16ea))) (q (q (w 0x132448c425b8e0a 0x10f40e680c50216 0x2d401288db04b6 0xa4c13180970052) (w 0x3162b2818108e6 0x314057803d01a5 0x20e40ff81b70d0e 0x155411588d50a2e)) (q (w 0xa4c51f803f006e 0xfe5db829e807b 0x1fac46b85fb09d2 0x3844fb40c58b76) (w 0x3145d187910f2e 0x2dd41ee8786818b 0x2e8c3748797013e 0xd3421a40d381b6))))))))) (q (q (q (q (q (q (q (q (w 0x235c2fd803f09da 0x31406985bb0fd6 0x34e0ea87d6818b 0x10d41de834d0621) (w 0x108c5d185bb0c4e 0x2bdc2b28473018a 0x2bec25040c58ac2 0x1294289818b07ba)) (q (w 0x1c5c13d81d513ee 0xa4c06287110dbe 0x2bdc01b85170aaa 0x20e401e85611742) (w 0xde115820503fe 0x2bc06a802705bd 0x14f45d08037076e 0x9e41c822b0ac2))) (q (q (w 0x145c0c589b11481 0x20e401e80270afa 0x149456789b4806f 0x14d401b8263016a) (w 0xa4c102857b0afa 0xf411588d51072 0x2db44434037804e 0x235401e8027006e)) (q (w 0x25142b040278456 0x15844b88af6806f 0x235414983d914e2 0x2be2928560807b) (w 0x1594057845d0779 0xdc01e82930b0a 0x7fc41c802704b2 0x1c22013c22b040a)))) (q (q (q (w 0x22dc59a40379576 0x312c3d5403d9746 0x244456f87ae818b 0x248c1868440836f) (w 0x1bfc01341ff93c6 0xe601c8072804f 0x1e206cc0d90f59 0xcea12cc13515ae)) (q (w 0xb640c4425b86b6 0xc941a442d989d2 0x140c5cb43338696 0x1a54129834b8b86) (w 0x2ac2db887d115e 0x31121eec3e7105e 0x229c1cb83691862 0x218c3c3441d859e))) (q (q (w 0x1dd438280db1622 0x2f2c3c3443d8e4a 0x3a406d85b71712 0x99c37487970e0a) (w 0x8141418291012e 0x13841498133050a 0x88c28a821a8993 0x10f42e880108437)) (q (w 0x15404b893d02da 0x1fac402885101b6 0xa6c36685fb01de 0x51c0a189c70476) (w 0x2c5c382872703aa 0x138c27080070f22 0x99c10282930436 0x9cc047896d0992))))) (q (q (q (q (w 0xadc29a8412828f 0xa4c01382388437 0xadc1ca89928473 0x10f626b8c448827) (w 0x2b8a264c4551699 0x137c5ab44f7852e 0xc7e14a831e8a07 0x263a28bc4db1531)) (q (w 0x13944a145238576 0x101e20386468a4f 0x27fa10dc2bf0435 0xa4c4b8453d852e) (w 0x15be4618c508abf 0xd22b8c8c318b5 0x4b401c403589ca 0x104e15f84128073))) (q (q (w 0x2c722b9cb451329 0x3a413f40f581ea 0x15fe26c8c7684ff 0x28ba04cc19b0131) (w 0x2ac000458989a6 0x74c3f880dc8003 0xa04579458f8096 0x2d46264597850a)) (q (w 0x15ec1978aae8b43 0x120c24085970582 0x14341de45978a52 0x11fc469846e8b4b) (w 0xf442858ae88b57 0x1e944f887ce8a17 0x15da2d9c7dd0dee 0x115c22a87c1002e)))) (q (q (q (w 0x172e2a187148b7b 0x28022e7c4a71429 0xcd43cc8b1f0156 0x176e43a86e48ba3) (w 0xf1c1f083f707b6 0x17462e886b28be3 0xab638482ad0e29 0x20c230bc6e10799)) (q (w 0x13c21c9c26f0726 0x12dc20d84f502ca 0x44c3b941659456 0x1e5c38b87d10f4e) (w 0x1b241218770896f 0x1afc3aa86b08c47 0x1d5438b462f8d56 0x1d8231bc7070e02))) (q (q (w 0x191e38287870156 0x2c6a23bc4770f41 0x372325cb1912aa 0x1d92326cb1b184a) (w 0x1c243c487ad0ba2 0x195649887a68ba3 0x269a0b2c1650b11 0x1e22331ca5b0b6a)) (q (w 0x366384879901b2 0x199651889191085 0x6ce5b381b31375 0x18be35989110c5d) (w 0x1c04584817315d1 0x113a335c7050e0e 0xd9e3b18bfd06ce 0x774352467d8a8e)))))) (q (q (q (q (q (w 0x18de31b86818e22 0x1e5a341cb3d0e11 0x1643c8468b87ce 0x1fbc4f8468d8e22) (w 0x9ec3b9469192b2 0x2ada34dc8c90dca 0x1a2c3c3469f8a62 0x133e0f284ce8d17)) (q (w 0x3032351ca270779 0x1ad627684e906ae 0x132624e84c90945 0x1db235dc30b0e3d) (w 0x26ac26446d986ae 0x20e408e85188dc3 0x1466504839b061e 0x10b4218835316a9))) (q (q (w 0x1b0c12187148deb 0x67e16b819e8e3f 0xb241b48c3106dd 0x2e1414d42d789ae) (w 0x1a7434c87fb11ae 0x224461888848537 0x138416788a7075a 0x1cc600b8c5706df)) (q (w 0xc5a39dc70d124a 0x1cec15a836d0c76 0xfec6324225844a 0x89400b83fd062f) (w 0x28fc38742258e1a 0x1a54009891b0cae 0x17ec2fe85ed10ee 0x298438880bb0532)))) (q (q (q (w 0x1c1c1f082250e26 0x21ec36f827b124a 0x18ee38688870e2e 0x18ec2e587310e25) (w 0x221231dc70d124a 0x195e1d687191122 0x4d444383ff1465 0x317a389c95f0e1b)) (q (w 0x2244351850d15e2 0x4d438980170af2 0x10340d281ab035e 0x221a0d7c95f07fe) (w 0x3092206c4150dde 0x2fc45a45799632 0x1a8e13686e8817f 0x1c2377c1730f1d))) (q (q (w 0x3cc2df407181e6 0x81c4ad47138d72 0x1bca103c2b5056e 0x97a38cc71101d2) (w 0xa142be81a9004e 0x1bfc18a47318526 0x97c2228621084e 0xa4c142857d0352)) (q (w 0x13aa37fc9570e62 0x164616473b83aa 0x1c543d287cf0dee 0x13bc0068ac30a86) (w 0x4a41a0851d09c6 0x38c37f8585077a 0x81c21a8439069a 0x4b40998731088a))))) (q (q (q (q (w 0x18844ab8427026a 0x15f40d4825f0986 0x221a096c293050a 0x1c3409642079466) (w 0x7c2096c28504e6 0x315a03ac1ad00ea 0x6b64428349005a 0xa74217819f0859)) (q (w 0x16c42fd8643053e 0x67e13685b70fd6 0x69e2c184bd034d 0x19a0f8c5830c59) (w 0x1d92109c213065a 0xd06376870904fe 0x80c5a2821f019d 0x1212067cb67101e))) (q (q (w 0x163a101c26d0bde 0x216c14c442781e6 0x105e20b8b70888b 0x2a5a242c5f304a9) (w 0x20e418f44ef89b6 0x33e0d980ce863f 0x134c25a8a4f0b11 0x126c46e82de8b13)) (q (w 0xcbe34b832f09a2 0xcbc250818b0239 0x128a0c5c4db0d2e 0x1a82197c49d104a) (w 0xf4224dc0ef01e6 0x12c2df44a38156 0x17be3f687f489a3 0x75437145f394fa)))) (q (q (q (w 0xbd411b8a3c8c43 0xb3c44280291292 0xc2618484dd1246 0x1282316c12f1251) (w 0xb7c34d44a18972 0x216c56842df84ce 0x1d7438844b9904e 0xd6c0278aa88dc7)) (q (w 0xd3421a81b6809f 0x1c36067800c8dff 0x29a2398c1dd0d6d 0x22fc16082e10b4a) (w 0x22d4160873d09aa 0x2b7410989e9136e 0x1442109c47b09aa 0xb02170cc2115e6))) (q (q (w 0xb3c0d643338666 0xda239ec0170b4b 0x135400b873d13de 0x1246295849086d3) (w 0x1aa42b24747872e 0x284c19944898912 0xcce4538397059e 0xbb2248c4910581)) (q (w 0x2ba439942ed89c6 0x10ba08ac111022a 0xa1c17442ff85fe 0x1aa60838aa485d3) (w 0x40c12183c500f5 0xbbc1f089d080f7 0xf521efc3df07b2 0x1fac17786431782))))))) (q (q (q (q (q (q (w 0xf7c04b80dd0e6a 0x12c1f3885287bf 0x1cce26c80a08097 0x75a3a5c87f03bd) (w 0x6ac0ad474d809a 0x2be41cc8ab482b7 0x1d461f083750f8a 0x256411d854d0ac2)) (q (w 0x123c51c86790ff6 0x9ec253856b0a36 0x318c1f0843901c6 0x15242ae87508a9b) (w 0x15ac28d854d08e6 0x9ec253848f18c6 0x1c7c1cc85b28a9b 0x2ad41ba87950866))) (q (q (w 0x249400b44338f8a 0x159c4ac84330872 0x1f1443b83750702 0x3a431d84388867) (w 0xe0421980e981c6 0x2d142958ab48867 0x3a44ac452b8aba 0x11cc29584330aa2)) (q (w 0x1a643fd88d71472 0xe042a6869d0d26 0x1fec14c40e9891e 0xf840718c630d3a) (w 0x9ec07484350876 0x13dc0ad825e81d3 0xa5c2718145038a 0x3b607680ac82b7)))) (q (q (q (w 0x133a0c8c1290321 0xe0627b89810402 0xa3a219c4e1142d 0x244131428f973a) (w 0x124c177816d07b6 0x1b6a048c4a712c2 0x152452644938a86 0xb5a267c56b0bfe)) (q (w 0xdcc2d242d7856e 0x1f7c1b4437389aa 0x262c4de8a3e8a57 0x14ac533892508fa) (w 0x10d426a83bd075a 0x3453084928a57 0x14ac16689250e7a 0x14ae26a86d3086a))) (q (q (w 0x1b2227bc1f709ed 0x1b0c3a68b230aaa 0xe1435083730d9a 0x10e407186dd0a56) (w 0x78c5e18a610476 0x15c436241e38da6 0x1b3c4928549872a 0xdfc36988f503c6)) (q (w 0x1b0a0f1c52b06f2 0x18ac0718821015a 0x1b3c00b8aa70872 0x1b3436986d518da) (w 0x110c5648a3e8a9b 0xe5c1de82c30a9a 0x23d41bf86a103c6 0xdcc295834d070a))))) (q (q (q (q (w 0xffc1b441e38da6 0x168c119852e86d3 0xda626a858506d2 0x15221b9c6d303c6) (w 0xffc21a85a306f2 0x124a1bcc1e30da6 0x28cc44385a300ee 0xde400681e30da6)) (q (w 0x2fc067407786e6 0xdbc18b8016817f 0x2ec0328438819f 0x24020f1c6d301c6) (w 0x11cc49c855d1852 0x10d40ee834d13da 0x1b0435480650d42 0xa642fd87eb12d6))) (q (q (w 0x1b5c36986dd04de 0x150c36d86c300ee 0x243218bc00d03c6 0xdbe03b86d703ba) (w 0x134415080fb000d 0xd341b786790ff6 0xa2c350843503ba 0x1b5c36986a9082a)) (q (w 0x6bc0f186c300ee 0x3ee5388bff1626 0xa642fd87eb12d5 0x1b041b7c26d035f) (w 0x1b6c0f1831701f6 0x1b0c03b86d70a86 0x1aa207dc6c9001a 0x1b0c07986a10da6)))) (q (q (q (w 0x110c2c541e38176 0x315c00b43178a46 0x33e20883ff019e 0x12942ac88051875) (w 0x2eec39d82ef0bf6 0x134431586790672 0x2ad436686a1145a 0x33c21a8539069a)) (q (w 0x1b4c05f83170db6 0x1b0c36480fb03c6 0x1b5c5be86c703aa 0x1fd436740cf80ee) (w 0x2e8c36688a70736 0x1b7454085fb0fd6 0x2df436381d5019e 0x3ec0f186c90d86))) (q (q (w 0xc7a067c0770dae 0x61c58084df1606 0xa7c36a8007039a 0x1a542fd891b166e) (w 0x2ec06d85b70fd6 0x1dc36b839b0802 0x3ee1f080cf0d86 0x61e00b8335028d)) (q (w 0x3ee36e80cf01f6 0x1b520f1c657114d 0x78c36682f1114a 0x1dc36b86d31466) (w 0x1b7436783e1019e 0x17ec14c40fb81f6 0x2ec0f1c0db0fd6 0x1dc36b80fb0802)))))) (q (q (q (q (q (w 0x62c36a40fb8d86 0xa642fe86951236 0x1b5c16683bd07a6 0x249405d86dd07c2) (w 0x33c03b86d30802 0x1b6a0c5c0fb012e 0x299c17185431272 0x27c360887b081e)) (q (w 0x1b4c006818b0d9e 0x1b120c5c0fb0d86 0x1c14a82050b42 0xb2417786cd007a) (w 0x1f7c492891f0586 0x1b0405d809f0d9e 0x25c06786c30da6 0x13841b6873c852b))) (q (q (w 0xb26200887b002e 0x1b4c07d818b052a 0x9ec16486c081f7 0x19436986dd01f6) (w 0x1b7407d827b0d82 0x1b4c10340fb8da6 0xffc0c380fb07fe 0x290207dc0cf01f6)) (q (w 0xba42be89b30932 0x14bc55a8109050e 0x1dc369896d040a 0x3ec21c8435019e) (w 0x26cc45284cc830f 0x2ad408482870afa 0x10e421a80770da6 0x62e067812d01f6)))) (q (q (q (w 0x1dc36987570925 0xadc0c3800d01f6 0x33c452818b0576 0x1b344f78890830f) (w 0x2294067418b8da6 0x1aa407486c0840f 0x1b7403b86d70da6 0x3ec21a834d030e)) (q (w 0x1b3a074c2070daa 0x265c17782f30136 0x1a8408481dd009a 0x81c36a84a701d2) (w 0x1b0c03b86d70316 0xd3421c86dd019e 0x26e07d8187086a 0x1c11d81450471))) (q (q (w 0x19e43fd84d10542 0x1a074c1dd1242 0x1b1435381d5030a 0x1aa403686c104f6) (w 0x1b5425380e90d42 0x342a186db114a 0x10e41a680e30136 0x33c36186d3086a)) (q (w 0x61c36e80770dae 0xa6c267406d81f6 0x39c1c44077853e 0x169204dc32b11fe) (w 0x13bc00640cf89c2 0xf8c1f285ea81cf 0x3ee3a382c081d3 0x616204840518c9))))) (q (q (q (q (w 0x320c3c9a10019 0x1343ca418b8626 0x7e412942078d7a 0x2124006427184e2) (w 0x1e429682e0850f 0x1c0408086e2852b 0xa6e36187170d4a 0xb2635280ef0d41)) (q (w 0xb2408080f30d85 0x2ac13782528203 0x200c29986068593 0xba60f08aea85c7) (w 0x2b2178c26f07b9 0x1c52189c35910da 0xe6c006431791ce 0x806100800c863f))) (q (q (w 0x32195c5310019 0x13ec220436d8886 0xde6286800c86e7 0x321bfc4fb0739) (w 0xe5c00643898a52 0x816102800c872f 0x24e21cdc91f0019 0x272c006439d89f6)) (q (w 0x10164dd800c87a7 0x32204c4630019 0x13ec525440f9006 0x110627d8a668823) (w 0x32221c9e90019 0x1bf400644638b16 0x1266391800c8927 0x32266c4fb14c1)))) (q (q (q (w 0x1564006422d845a 0x137e27d8a32899f 0x283a277c7df0019 0x28a4006450d89f6) (w 0x14a627d85728a47 0x32295c4fb0a75 0x2bb400645318a7e 0x14e656a800c8a67)) (q (w 0x185229dcaff0019 0x25f4006453f89f6 0x15364e3800c8a93 0x322aacaaf0019) (w 0x13ec1c745599592 0x15c6588800c871f 0x32265c4cb0019 0x203c006457396ce))) (q (q (w 0x16864d4800c8b17 0x322d2c6330019 0x1d6c00645b39372 0x18ce27d88188c2b) (w 0x3232bc4fb1585 0x13ec5eb46078c0e 0x145628a800c8d33 0x3229ec4fb0a79)) (q (w 0x13ec203452f8a5e 0x5a627d8168880f 0x3200bc0170019 0x282400643998732) (w 0x92e125800c8d43 0x32139c2730019 0x13ec0e146c198ca 0x32627d80c88387)))))))) (q (q (q (q (q (q (w 0x32362c4fb1539 0x13ec05946c78e36 0x1b8e45a800c8167 0x32246c48d0019) (w 0x176400645178a2e 0x51e0a3800c8bb3 0x2ba296c52d0019 0x96400640af89f6)) (q (w 0x107620e800c84b3 0x7fa2cbc5970019 0x228400641ff89f6 0x149627d85248dfb) (w 0x32112c2250019 0x19ac00641b38366 0x146628c800c8cd7 0x3234fc69f0019))) (q (q (w 0x105c00643938726 0x1246248800c882f 0x32199c3330019 0x13ec03242138426) (w 0xe061c0800c80cb 0x321b4c3690019 0x13ec04d40bf817e 0x3ee07d800c8137)) (q (w 0x320c2c1850019 0xb8c0064295852a 0xb8e3f18330801b 0x1592198c82b0ed9) (w 0xbcc28544fb88be 0x1c6e18f88ea8a17 0x712045c08b0d09 0x150c3d241f583ea)))) (q (q (q (w 0xb6616c84ea8d0b 0xc52391c361160d 0x1a8418f83250a32 0x6b41cb8890864b) (w 0x6b616784e1077a 0x15d239ec23b119d 0x4d40d985550356 0x10342c041b38986)) (q (w 0x2ec20a8214881b 0x6641df831c882b 0x190c349842f085a 0x55c10885f4863b) (w 0x209c59b86210346 0x193c3fd8357134e 0x15d6568864911ae 0x2f0c4db822105c1))) (q (q (w 0x15220f0c1e503c2 0x79622b84510a86 0x7960f28b450f89 0x9bc136840d0f91) (w 0x115422b82b904ce 0x13e41c2800a881b 0x4c409b81cd03a6 0x1ef422a8453026a)) (q (w 0x29bc3dc400b83aa 0x16420680ab0bbe 0x30c2a4878d0ed2 0x115c22887c50a86) (w 0x1e7422a8453057a 0x21340038b450016 0x4c4548845308a2 0x5e2005c137026a))))) (q (q (q (q (w 0x150c29d440d8336 0x1f14228800b08ae 0x2134003400b968a 0x1606205828c89f3) (w 0x177e22984511099 0xafc2a1839d0f89 0x11442a482bf88a6 0x284c1c3454988ae)) (q (w 0x13642788add03ce 0x114c15e82b909b3 0x2a02278c00b08aa 0x28742f685fb018a) (w 0x9bc00586fd03ee 0x6343dc82bf000e 0x11542288add039a 0x4c43a285490ed2))) (q (q (w 0x13542788137026a 0x4ec081881483ef 0x2b740e68b330da6 0xed43dc817309aa) (w 0x4d42298451000e 0x9340fb800b0f56 0x114c15e82b909b2 0x227a081c00b08aa)) (q (w 0x40e0fb810304ce 0x40e081808f0ed1 0x14ec3c688350f39 0x11242f186290186) (w 0x11ac234813b0586 0x1eac229845708a2 0x5cc08187bd0016 0x1154228818d0f72)))) (q (q (q (w 0x7de09a80070ed2 0xa3420584e10b79 0x4dc0fb8577113e 0x213422a813508ae) (w 0x22520fbc45308a2 0x4d409b889f0b02 0xaf61f081988573 0xd5c2248869154d)) (q (w 0x11a43c6813b0586 0x11443ce8a1308d6 0x1ef400587ab08a6 0xae400381730206) (w 0x11442ef818d0f72 0xae63b4813508aa 0x8ec3c684151779 0x1eac2a18a0d1426))) (q (q (w 0xf8408187bd0016 0x138c44a81f7000e 0x136c0c641f78572 0x213409a845508a2) (w 0x7f215cc45308a2 0x1ee42ef8007018a 0x1da40fb87450572 0x4dc098877b088e)) (q (w 0x1ef400587ab026a 0x1582005c1e50206 0x28fc184822f0d32 0x1b0c03d87150016) (w 0xb4442834d0d4a 0x31657080070c82 0x4ec38884730bc9 0x30e4f188fb0186)))))) (q (q (q (q (q (w 0x1c5406180c506e5 0x22141a686c300f6 0x1a940e98641005a 0x30e0238ae1000e) (w 0x18dc2c2822f0b15 0x30c18f8147083a 0x1b0c1a6807b0e2a 0x1a9408284e1110a)) (q (w 0xcd40038641005a 0x6b203dc00b15c2 0x224406740c38016 0x158438f40c58016) (w 0x247438a41038476 0x1a0408185430c06 0x10d41a683750202 0xebc1d689150e22))) (q (q (w 0x1582062c0c5072e 0x174081c1ff0462 0x1c5406789b70716 0xaec1cb83af0a86) (w 0x41632080c5056e 0x2c16b881f0879 0x2c40e80ce8263 0x1b8c3398714826b)) (q (w 0x33c46382e7000e 0x1b1c09a880d0536 0xc4160837f0e1e 0xc2c1868033005a) (w 0x31410a87090606 0x190408281310e22 0x248a018c00b0776 0xc4062870900f6)))) (q (q (q (w 0x17440e834480f7 0x1904082803100f6 0x7d2018c00b0776 0x45c08c81270252) (w 0x17e272829700be 0x2fc446b87530865 0x212c08d85bb0276 0x185410a834d01be)) (q (w 0x11c0a380c3019e 0x17c00389190ff2 0x10f401880bd066a 0xbd4318407b8016) (w 0x4ec00584e1019e 0xdac41b40c39096 0x1104061800b01c6 0x18448c807b0052))) (q (q (w 0x2f421e805f000e 0x1ee00580470062 0x1f72061c90705bd 0x1bdc3d285a71476) (w 0x8ec06a85610212 0xe3442888cf04ce 0xc406f85b7115e 0xa401185430016)) (q (w 0xe541d883af075a 0x1ec1cb8047017a 0x30c1b989e2818b 0x4341c580d110a2) (w 0x212c09d8397018a 0xeb4014802b0046 0xadc15d83b1075e 0x149c00380bd00f6))))) (q (q (w 0xae06780470062 0x30e07180d101c9 0x27340e98b43085d 0xd0c086834d01a2) (w 0x246432184d7126e 0x30c06f802b0fd6 0x149c0148023000e 0xe540238031017a)) (q (w 0x8e03d83ad0762 0x8ec015c1cd119d 0xa5c02f81531526 0x45c08c80610202) (w 0xc405e80470046 0x239246 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233633231935652183663821709326),(2,4427691501835755520039),(3,1425454),(4,1026919682631073931),(5,229),(6,76171477279253468796067954),(7,139104932995102),(8,11143157505202449629224),(9,940939013525403965817992208413),(10,1008923428546789520),(11,121510666289266),(12,91281500277194528016162858),(14,12550791339),(15,827043686533867342118183862342),(17,116012369920198),(19,16711639219),(21,797167922517893134),(24,14161666078),(26,8080610766818475344011),(27,1135030266030170142),(28,6494033124651959435403),(30,2914918868504595922975),(31,96723363809133163582980128),(32,67707520536682548861976712),(33,9334975841487306236045),(34,75264524164657480039104544),(36,129207851409579),(37,309514329630138458708266704913),(39,100949475383917387656323089),(49,71938687181409502199333008),(50,1026944424930943091),(51,136905372598448),(52,11142914397690499817514),(53,1860030079967690783),(54,1843224),(55,66498631664601462463430801),(56,4169319978016350355473),(57,6494010606653822582924),(58,594274089530533616215502471304),(59,37783396483989134968750112),(60,136905372598445),(62,76171477058537498595442720),(63,990912328639135900),(64,6368958896100940945220405467365416),(65,38884462676264130927638662805811617806),(66,10552519497145680920607),(67,15532527832722422530067),(69,37782326473739374294351901),(70,8412701688745696755869),(71,1974459),(72,63145672574335193950828466196945133666),(76,7383589410300383433029353218596896),(77,616566683415326498249984049267),(80,72846562137740641131700366),(81,123615100291544634567647238),(83,14020966716625668972576),(86,1288072926284996625),(87,1121516168144158835),(89,837766849215406195),(91,16712081577),(92,8892168412026620747834),(93,1277985),(95,1139547610225057906),(100,1135044011469987955),(101,508950192628949009),(102,927844338112880718),(105,1135039055814598703),(107,129206643695786),(108,4746638510286148389512016805707790),(112,1135020366264647741),(115,129205905178738),(116,117269494288334069109948482),(117,3579078221848289452046),(118,1288072926217838609),(122,3579082724898160984081),(124,589330187870888980967792672934),(125,1121521665232666738),(126,132505111232681),(128,1179681),(129,9187577540825419178099),(135,166029410197518),(137,282282671080404632231871774751),(138,1630431714076123171),(139,1368202),(140,1400970),(141,1771099123350495289358),(142,1859722),(145,2312459633934187398382209150083106),(146,14905419600110310195234),(147,1384586),(148,1417354),(149,136901949825190),(150,139103321940141),(156,23757471843),(158,91282533294896190184472590),(159,12986944727088460570656),(160,5131994385304989229477482086006798),(163,12550291534),(164,119857236893723),(169,12349464714),(170,1139543212648267957),(172,76473450484243692306800785),(173,1022419931697111210),(174,36271980896476234011443234),(175,123314123386405014953541657),(177,7674741838959682371724),(178,5132046388762565434281209823346868),(179,12322785372643577421855),(180,8781668097067620573299),(181,1908873),(183,46),(186,139104932995150),(187,136354475212833),(188,10994736881380184383498),(190,1860030078961049617),(194,1026942225773469810),(195,124259512238194),(196,36271648728984866989113378),(197,1032479775902164654429017956383),(198,71939794188743396533059756),(199,827016490425324027076103684110),(200,128655344099466),(202,9298240005718076661856),(203,6125535305539773151177804836323362),(204,12987016787981905813536),(207,47688082829932397457917331615655370778),(211,9335110971469044637869),(215,4169234409073741651997),(216,9335124487216131956941),(217,76473745654672369435123826),(218,1053962164874338334),(219,1080987069696835665),(221,34155733468823776454246414),(224,62264992642688999923990560),(225,75264524664628514315952243),(227,8892186423675881398414),(235,37782289436121743336136718),(239,10551803340134145040398),(240,1121528813668671663),(241,508939745389436954),(248,127556637941929),(249,139104932528309),(254,2535581007247792759327057645002784),(255,932336391861395571),(256,12148170866),(257,2176968025368684634138),(258,12550824050),(259,9150512881256066441231),(262,1135039063466533002),(265,136905372336242),(266,1835041),(268,136904432885932),(269,1139547609620979900),(270,1121528811118567590),(274,123709890117662),(275,1532079),(276,5132053810958133362695615984033824),(278,136905372819570),(284,136901748523174),(290,74957828291418468139728920),(293,103366643507314),(295,792372901218956279758641651726),(299,94904624852840169098043423),(300,1121528813467312242),(301,12322933991431280402446),(302,11806479219253095694365),(304,70729171056983362579579052),(306,896344759624742151614636867626),(312,11585073224685896048666),(313,12617998450),(319,2176931990524217401358),(323,8707921670214006718578),(327,9298280541960665514164),(328,76169337240741745947541658),(330,9187564041575838580850),(332,175929444237344),(342,106394622720004823525343257),(343,57491443542417847953778846112267059206),(344,12765709902292852555850),(345,14794739153262386675778),(350,12987503185538090393632),(355,179225227747334),(356,11585118278274758623263),(363,1085492868415037579),(364,7464223873909382364845528995692578),(368,9187564041573959565480),(369,11142617126028152455182),(370,8597119583838905966732),(372,8892389093905786052774),(373,8855419053355559501905),(374,15168225455),(376,309519770017737199617038344206),(378,130855911104678),(379,75264524164657480039096352),(380,7343049349592778218679346689310730),(381,262466865186225991416331452422),(382,12175328519691929477130),(383,34155991763780352531103776),(392,12323321301549594304543),(393,3579082724898228133905),(394,8634067138824709456076),(395,136345952133150),(398,4594123671356724958304684588397862394318290969),(399,14698569842),(402,990912328572190834),(405,139104664068210),(407,4827795385799323491411717003796494),(408,1080966175620202557),(409,1071970524190589042),(416,67706708789828975386042382),(419,1085487920612253835),(421,517286689366230118061172669833153459150879),(431,1414190210337841178),(433,139103321694353),(435,41210489944713503972482092364768477215),(436,1139543212178546802),(438,15772442738),(439,508939195633623069),(440,1139543212178546848),(441,15705333875),(444,134705409843314),(446,1085492868750647441),(448,1085492866871320690),(449,1139547611097563361),(452,139104933027954),(455,626472622134709627167352127603),(457,37783138157505163081015310),(459,14295916658),(460,8634067138824910782578),(461,120410080493682),(462,1135044010866016371),(463,76473450479740095162982561),(464,344403642784541989143871934271339628847118),(465,109412398870107956041179215),(467,12987034802380415344672),(468,1445764887162249230),(473,27506087995559712257204238),(474,76473450479738993033724076),(480,12987052816778052313120),(485,557105359801759038414996586510),(489,9298276030116244635762),(494,2535585955985303143781221217329166),(495,542281209391555010140188172302),(508,2515266406971510306941989988876316),(513,1139536064883155144),(514,1139547610761887858),(515,9335169526510470668403),(516,123709756645490),(518,10994750418568285085706),(519,76171477279253468930523250),(520,9335169523761758765171),(521,139102919499930),(523,1139527816330846322),(524,76473450479740094089068732),(525,71939794188743398680830158),(527,123157785034785),(528,4169432579003828789280),(529,1080977165501472815),(530,1080977166776803358),(531,270241818246070289),(532,130306826453197),(533,129758144315435),(539,1058466323049865370),(544,119860996128883),(545,136905372639346),(546,194071386095648),(548,1360149213027319846),(551,12987070831177367224352),(556,2066251526631850197006),(561,139103389261938),(562,34155069241904340769439775),(563,9335174029561348718773),(568,123314603015258981840576578),(570,1139543212648366288),(571,39881586497198852799296118438804840474),(572,1621361843598065704),(578,37783211921946417352228890),(579,9335133469124001595504),(580,1121528814340014249),(581,157792602619936),(582,102816686661746),(584,9187505484884809941106),(585,124259646742642),(586,11806898094157930905656),(588,124259109585010),(589,9663946783),(592,1085496716369961130),(593,12765556771658043711519),(597,8855419042361449373723),(598,34156139337725794039750688),(599,13577366650333038239821),(600,277331515939561726010775109666),(601,307042076882487431396084695084),(603,5111746641952664570096726533595168),(604,34155733468823775514845216),(607,1139543212647850033),(610,9187564047073665196177),(612,8781708649256550039720),(613,128107802738802),(614,9298280541963283046515),(615,129758144315506),(616,1950084479322415121),(623,14631379059),(627,111234162421339913628229664),(631,14698463346),(635,12349464627),(636,15571107886),(637,136905238184103),(641,1058470171944280203),(642,60147638590538854070566944),(645,7343088965789655503642497999257626),(646,119860794826867),(647,13577366650333239574575),(648,136905372745894),(649,1080992561818869790),(650,1099009712664666226),(651,129208186880114),(652,129207382007922),(654,8412557564211637756043),(657,1139547610090528882),(658,134704805863539),(660,1135044010866090099),(661,9150688572223633391731),(662,136905372377202),(663,139102516559986),(664,9298276030114432434290),(665,9298276030114566709362),(668,9298276030114096889970),(670,837770697506103411),(671,9335169526508390031475),(672,12349472814),(674,26106331250),(677,4612231007314788188192),(678,102816686588018),(682,1139547610761625714),(683,124523824041332732282142752),(684,124259109691506),(687,9335079424827686338699),(695,1053963273782313099),(696,120407999996018),(697,1139547609687883890),(698,168798831366707087146609856049046196846620),(700,981886983817388059),(703,596757828770702069166866030758),(707,14351864145614343323654),(708,76473450479738995382894798),(710,85771571437601),(711,2213820975621899239441),(712,14942159955973048975366),(713,15089733908562725388294),(714,15089887040847405711394),(715,626472924107883113637572206706),(716,3514655),(717,3547451),(718,1022604971449958754996294475818),(719,1085466478122246174),(720,139103992979570),(721,1085492869623152852),(722,139103388999794),(725,8892402614601816465577),(726,3514649),(727,9335137998015148032176),(728,3416349),(729,136904365744242),(730,3023135),(735,238046415151118),(736,14647165183078376472610),(737,12765561280206010277919),(738,14499591248083033849922),(739,26844528754),(740,26307657842),(741,16643940382),(742,1445724207648178236),(743,309519165923789306921090285597),(744,4746638510286148794871171936550944),(745,3350823),(746,11031603344631304355874),(747,3219755),(748,103366643630194),(749,837754748882337820),(750,4169216388078565064718),(752,3481903),(754,34155991687194967395319822),(755,708169410360348741612343779360),(756,13355929156955920621615),(757,14315123807345938333762),(758,3383611),(759,1445705512124678175),(760,66196141946244982651985978),(761,4612095878432829997087),(763,3350845),(764,1130563),(769,4169432579003828797472),(770,3187015),(771,134156190892146),(772,27112964210),(773,14647165200672710262850),(774,27381399666),(775,14942313105852063088706),(776,15052993570294320398402),(777,3219811),(778,129206173646962),(779,27808651527870649867649038),(780,3187019),(781,3219787),(783,3318091),(784,34155991763778153507840032),(785,136351924568121),(787,3481935),(790,131953543487632),(791,41875550200192758055287337251053502480),(793,1117024664151515251),(794,76473745632148873740386504),(797,123709890822174),(799,1026942225773822109),(800,1130526),(803,981897980947316763),(805,539789007449265794708884676622),(806,86446239720617418101612558),(808,16107257968),(810,9298212975317508284491),(811,136353267212366),(815,3383659),(816,3416427),(817,2292179709580933188938399540838431),(818,594273483849566670856806195226),(821,896334482500680606894753439774),(822,810742502202245148),(825,4464621025927287398432),(826,16644128888),(827,851282596570955932),(829,297140974714950986839901093940),(830,36225641522068787791309441841146101791),(831,15704604778),(833,1008919572671488015),(834,136354072518746),(835,1026919683100868776),(836,1441184320109936669),(837,9298140911124588765262),(838,1080977167783157775),(839,36271648728982117673140258),(840,309517351944682996629378424861),(842,3416445),(843,76171182144862937690120394),(845,138550948626493),(847,1139531664151781490),(848,120960977551474),(849,927827290380279867),(851,4169450593402606714912),(852,125359426347153),(858,7464550728467797728579036809797680),(861,8412701699742826209419),(864,1026941125792465010),(866,127556637737075),(867,102815746965618),(876,8855274878243026100282),(880,9187550534626455404724),(881,139104932921458),(887,8634004010904221769771),(890,8276094665860160089353458796740640),(895,1080984870673580113),(902,139104932823154),(905,15975961310915394265102),(908,131951865233441),(909,8634062628074497851506),(911,16643465246),(913,2292159902540046377448017102250018),(915,13825556558),(917,981883686357368922),(919,15033516128),(920,1053921485226065969),(921,8892186423675612962958),(922,24181431311140196295327758),(924,23879015370781403396653070),(925,1657386792527724591),(926,833192321490345998),(928,1974462),(930,1135006073687965820),(933,11621714496409299034126),(935,1974318),(938,37782510941179011878223904),(939,626472924366164552817562976456),(1010,12322934001327489499206),(1011,1720391),(1013,3383583),(1017,106394622792125094088638496),(1018,1288079525166710815),(1019,10552654622728702066785),(1021,3547457),(1024,8264979067335235330075),(1026,3383599),(1027,1585320401054597151),(1028,3579064711049474465818),(1029,194065950040078),(1032,594245071879327059109264850984),(1035,1058466873409683663),(1038,1026937277300465809),(1040,3547423),(1041,1058448728514674830),(1043,1441214006924009504),(1044,2482463),(1047,10551947470165694996494),(1049,11142315338119512449038),(1051,15033565217),(1052,1466506),(1054,15033663521),(1056,589330187870888980417432633482),(1057,14508844018487257410519054),(1059,9150639005139001606187),(1061,1771099121151472033806),(1062,15571108015),(1063,176473763995662),(1064,270242368069033998),(1068,3514721),(1072,2213825487468333629454),(1077,309517654212945806846964482062),(1078,1292586425543950368),(1082,86322065391674),(1083,3383643),(1084,2892123),(1086,3416379),(1089,16912564348),(1091,1139536065151606984),(1094,9335151509361906786461),(1096,1026944424327389391),(1099,8412701696994047139994),(1100,3547439),(1102,8781505959233354866731),(1105,9335137999664684073165),(1106,1925307),(1107,1720527),(1109,3383631),(1111,3416411),(1112,1135044010932404336),(1115,2744607),(1116,24181431293125797785845777),(1117,9335137981519990489233),(1118,2951834874649145237518),(1121,990912328639307915),(1122,15570878639),(1123,11745443982),(1127,252227969559552014),(1131,3481969),(1132,1292583126337929242),(1133,1135030266030686301),(1136,94905289007684416478355482),(1137,1441182670238515217),(1142,833263249520951440),(1143,1026944424058880157),(1146,1085492869623087313),(1147,2213825487468602064910),(1148,1080987619922919581),(1150,1071985919098314891),(1153,1139543212648317098),(1154,139104597278781),(1156,139104060407989),(1157,109411771653779054783848495),(1161,136355548913776),(1163,131953073455153),(1164,131951059410991),(1165,14020088508102268911676),(1170,1026944424931451080),(1171,1441184319908610073),(1173,851282596235452572),(1174,16644513965),(1175,14905419600110645796898),(1177,16711614569),(1178,16710967353),(1184,123159932780577),(1189,16712106153),(1191,16175087785),(1193,18136064199188913963876366),(1194,1292566082363932698),(1195,139104597278893),(1196,1441220603993653277),(1198,37782916774058281973399612),(1199,139102986313901),(1200,13356005721448725102666),(1204,29319698112917294823981070),(1205,1288061931168718877),(1206,1949883),(1207,68916557171886655438127242),(1209,62871522110316105037914252),(1210,104576695564622343550132250),(1211,1071971074416271499),(1215,15089945614031377539106),(1216,12349472943),(1217,184170345390094),(1218,4612203982417885093917),(1219,13577312604388730871887),(1222,122408351372412926619615298),(1228,1585381974309830688),(1229,132504641470609),(1230,8265082710607321956496),(1231,2213875027614258954266),(1234,1139543211641249949),(1235,13577312604388260962351),(1238,1562802403186180128),(1239,1071961176664031370),(1241,15906644173),(1243,16712106225),(1249,132507124703423),(1250,16711614581),(1255,1508759207657734176),(1259,16174883007),(1260,71939794188743398680805580),(1262,15089999657227509891106),(1263,3579082725447983947802),(1264,1139544862318485692),(1265,15168299174),(1270,37783101295536165739692064),(1281,13578425000094364835885),(1283,8855274904080005603375),(1288,4612208486017445355549),(1294,11585037196439035723823),(1297,270246766115545114),(1304,113259361722383),(1306,13577312602188029493265),(1308,13577366650333239771216),(1311,1925310),(1315,136905171419337),(1320,16712032488),(1322,16712081634),(1323,927843788289327131),(1324,1139536064882999453),(1325,86441553765684210439553055),(1326,16175161534),(1327,1080966175620202523),(1329,1441205211099496473),(1330,14020088509751939129436),(1332,16175087817),(1333,1085496717980573866),(1334,12322934001327489499150),(1336,2039977),(1338,9335124487215729164461),(1339,6862837367098044964922),(1340,139104932921525),(1341,136904768766150),(1342,1441220604195176480),(1343,1657386792527921199),(1344,1441220604195110944),(1346,136904768766153),(1347,16711958729),(1348,1139539913106366621),(1349,837768498281513018),(1352,98967590600734),(1353,8892186424225972961446),(1354,1121528814138425517),(1361,1139543212648366256),(1363,12322906976431257542726),(1364,12322906976431257542670),(1365,12986944725439192760337),(1366,129208187142310),(1370,1026944424327389329),(1372,1058466873409249419),(1374,1657386792259280913),(1376,8781505959783715618955),(1378,1925295),(1379,1085491219280551951),(1381,15771516958),(1382,15771574302),(1384,12987016787981637378080),(1385,3579082725449796026397),(1388,589331096188585190322248999078),(1389,97022716900882642953830431),(1395,1116991675178483832),(1399,8043708243427744768027),(1401,124806650757288),(1402,1026923531391565992),(1406,1695919),(1414,7651278878),(1418,1053941280395296874),(1419,927840490828922958),(1423,8265123242997524987979),(1424,4169432579003828666385),(1425,30789479948305),(1426,1008905284121591904),(1429,225322920576877649162462814222),(1430,264946674421302480245042307086),(1431,264946673646399610962649014289),(1434,12322780866295170981919),(1435,1441214007192444960),(1436,12322861933837510909966),(1437,1621361843598065703),(1439,2914801762269296590879),(1447,708167596529302821601418797088),(1448,7010600518707471237235),(1449,1441218407722090521),(1450,123315045737123898500644930),(1452,2213875024314985824270),(1453,37782510941179011878092831),(1457,11584825526706189361181),(1458,3579078221850168655901),(1460,136905372827729),(1461,95662813470735),(1463,132506990485670),(1466,8855491110951476633678),(1470,175),(1472,13577312602189237706800),(1477,94908277736062059536826418),(1478,8892357587952934846621),(1479,1734183115005916078094),(1481,211690075355078673),(1487,1002758937318736161087940681743),(1489,1288072927291637791),(1490,1026919682631098536),(1492,9335061411529963667552),(1493,2914855805465093472273),(1495,34156139337732942140399648),(1496,34155991763780352463994912),(1498,9298140877039728304144),(1499,1135039057962598461),(1505,16712081592),(1506,4612231007312640475165),(1507,309517351944682983435171766286),(1509,986401580642426958),(1510,136349106462736),(1512,139104932765880),(1513,32342123247850964247633937),(1514,986401578629161038),(1518,136354475171936),(1520,1080962878159519856),(1521,9298212975316300472413),(1522,71637008782007447731953696),(1523,32342344752912628957028366),(1524,1026919682966642856),(1525,1117024664151253160),(1526,777502516148493539412450148399),(1527,747786513489713412628992614414),(1528,8855491099955487432747),(1530,927843781712404495),(1534,1116994968679555130),(1535,16980582581),(1537,1135043453861503065),(1538,9298275991627162722397),(1539,9298086840441269624910),(1540,9298239962829606887517),(1542,9298240005716868702286),(1543,940910601039015841510602686524),(1545,130857052037286),(1546,9298140900131283918875),(1548,86446239720610822038487071),(1550,708174246064032542235635736590),(1552,1026919682631073959),(1553,86446239810705904330080287),(1562,1139531116342124698),(1566,4612231007314788180000),(1568,1974447),(1569,76473450479738993235148974),(1571,1564718),(1575,8781505959233355604017),(1578,990912328303599755),(1579,1695882),(1580,1058466873409683595),(1582,2654107219478794404028812678106017750018474126),(1589,1080980472493310064),(1607,95664692748331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aac60c80ab11b1 0xbd4199405f8d62 0x2bc5e6407b83fe 0x2e4c118805f028e) (w 0x315c185807b0276 0x404177838d066a 0xc401184e10692 0x26bc01988c680bf)) (q (w 0x17c003829709c2 0xac0e2405f8046 0x1840a982970476 0x11c01681170232) (w 0xc4270810100be 0x40c31940318046 0xddc1cb8373075e 0xc402e8349103a))) (q (q (w 0x13840058023061a 0x245c14f402398ae 0x8e1dd80228063 0x1763598bb5085d) (w 0x17e46d85790799 0x221a030c00b0581 0x2c201407b8016 0x2f60058890815f)) (q (w 0x23d2061c00b12dd 0x2c20740c58016 0x260058008819f 0x18d2068c00b0999) (w 0x2c3ab40d58016 0x40e005863e81cb 0x2962082c00b11dd 0x2c343410d8016)))) (q (q (q (w 0x4d60058ab48263 0x2bd209bc00b0b45 0x2c0ac41538016 0x6b60058ba482b3) (w 0x157a0f2c00b112d 0x2c36041f58016 0xa6e005892483ef 0xe8215cc00b06f9)) (q (w 0x2c20c42bf8016 0x236005808c8583 0x2fa216fc00b073d 0x2c28e42e78016) (w 0xc0e0058c2085eb 0x1aea184c00b0b2d 0x2c354430d8016 0x59600581648667))) (q (q (w 0xb821a1c00b0921 0x2c1b842e18016 0x2fe00580be868b 0x3ea1a4c00b06d1) (w 0x2c0c240fb8016 0x1960058064830b 0x16ba006c00b0019 0x2c1c043698016)) (q (w 0xa56005829486d7 0xb5a1b8c00b1719 0x2c0f042d78016 0x8e01188a68017) (w 0x78615382a50945 0xac615382a50561 0x1dd21bac0ef0d95 0x3fc4e743778046))))) (q (q (q (q (w 0x1de437387e506ae 0xa8c1f083ff0816 0x14642b740ff854a 0x13bc16685f90536) (w 0x9b44cf437d863e 0x2ec3af86e702e6 0x1df404b80b50162 0x3fc2b785f886ff)) (q (w 0x19843be89610f0a 0xdf43bc87e50c4a 0xaa43bf82a3054a 0xc3c30a40ff863e) (w 0x3fe07f85f90ae2 0xe061f0834d13bd 0x3dc1c089770bf1 0x205c21b80970e06))) (q (q (w 0xc7c1be877909ba 0xdfa1c5c0ff0eea 0xe0401a874903aa 0x940588703107a) (w 0xc2c2b7839b012e 0x3fc3ba838b0bf2 0xdf43bc877f063e 0x25dc1c08702806b)) (q (w 0xc341cd858d012e 0xb5c1a3830b1186 0xd41be877909ae 0xa5c0e340ff863e) (w 0x1ce402c81c78e92 0x25c01480f50d5a 0x3dc01a82a50546 0x3d61be87790e06)))) (q (q (q (w 0xc4c356803d038d 0x3dc07a839b005a 0x1de415282a30e06 0x1dd42b8803506fa) (w 0x31642b7403581fe 0x17e418f803507c2 0xac41f389ac806b 0x13141a68779106e)) (q (w 0x1e14170829504b2 0x14b422186e3016e 0x135401a877708f6 0x29ac0c185f881eb) (w 0xdb44a782010262 0xf9c09b877881ff 0x634252895d07c2 0x14c429c836b0266))) (q (q (w 0x1e1413780ff0932 0xd43bb82a7054a 0x3d4047875f09aa 0x16840b240f586da) (w 0x135401a836d01ea 0x1c0c1ba811281eb 0xd43bb8c410e92 0x23c3af80f50efa)) (q (w 0x231a07ac0230eea 0x1ab43a4805b003a 0x99c07780cb007a 0x9cc36585f90e06) (w 0x1dfc15282a3028e 0x2df43a440cb81ea 0x78431c8627166a 0x32c3af80350eee)))))) (q (q (q (q (q (w 0x1c0c15282a306ee 0x32e1368b62806b 0x3d618280c307b1 0xa8c011803d0ee9) (w 0x1de438180f7054a 0xa94151803c81ff 0x125c44e84ec807b 0x189445586610cde)) (q (w 0x1dfc3ba87e506ae 0x150c3c18511059e 0x1de415482a50546 0xbb42718145052e) (w 0x123c1b9884d08e6 0x4c607f8749006a 0x11c3bf80a10d59 0xcf43f2804d0307))) (q (q (w 0xa8c31580230eea 0xa5c3818779054a 0x3fc3a484e3028a 0x1f941ac8182831b) (w 0xa941518337067a 0x6245c04183852e 0x9ac15082090efe 0x73417380a1053e)) (q (w 0x724356875f0166 0x11c02688c71046 0x1c0c07b82ab0e42 0x1fec098877d052e) (w 0x150c455866f031a 0x1d240a284e30306 0x37c01a877901fe 0x20843bc870301ee)))) (q (q (q (w 0x7fc08e40a1831a 0x1dd406f804713c6 0x5140c688210142 0x3dc01a80ff0e92) (w 0x1c0a050c7790e06 0x2ea01ec377007a 0x38c01a843900ca 0x2df43a4803d0142)) (q (w 0x136c11b8584806b 0x2f420d403d81ce 0x2f614384348143 0x2f4165830100c1) (w 0xf41b684db0142 0xcfc21a40a1899e 0x28415d849313b2 0xf41b684db099e))) (q (q (w 0x136c2ac85848143 0x26cc03040bd86da 0xf2050c0bd0142 0x37201ec0a1059a) (w 0x10d2050c0530152 0x5c38640a9826a 0x25cc0d581ee817b 0x2dbc057857c81cf)) (q (w 0x6fc14f813b04ce 0x3fe1ca806081ef 0x10d403f83950269 0x60e15686c28263) (w 0x2ac0c6c95501b5 0x37c5cf80da8357 0x16240aa41c7806a 0x34195860682ab))))) (q (q (q (q (w 0x5600a839c801b 0x5540b241e180ce 0x1c645db886a82ab 0x12c20b2c7d70e22) (w 0x59406080a70646 0x1a542d88bb70e6e 0x1f5c4ac814f0b6e 0x1fac2fd803f0de6)) (q (w 0x5940d0871101ba 0x3743f585fb007e 0x53c040403f8e22 0x1fec2cd829f053a) (w 0x3060e688f68103 0x1f2a0b2ca5f007d 0x16420d0c7911552 0xd42c941ff806a))) (q (q (w 0x82601a83f88403 0xaca12cc0350c15 0xd43074287806a 0xa9601a85ea8547) (w 0x1712153c0350c21 0xd42c342a9806a 0xab601a867a8557 0x48a051c0350145)) (q (w 0xd44c64123806a 0xace01a8b548563 0x12ca0fec03503f9 0xd40af42bb806a) (w 0xb2e01a847082bf 0x1bd2167c0350e45 0xd40cf42d7806a 0x3a601a80e8833f)))) (q (q (q (w 0x2e8a01ac0350639 0x572180c2730916 0x53c0e7823d0486 0x99c07788510602) (w 0x1c36b87110d1a 0x8c3c8822704e6 0x10e20aec7370f76 0x74c09e422786e2)) (q (w 0x1ae209ec0070d4a 0x9fe3b686f304fe 0x97638b825d0dbd 0x872182c31f07b1) (w 0x1d1210ec297028a 0x2c40f2430b8492 0xc4e07786dc861b 0x76102801d02b5))) (q (q (w 0x740038301028d 0x1dcc299823b0e2e 0xa7c3a080d2803b 0x25c06d87eb0bf6) (w 0x81409982830522 0x34e13380070526 0x1d14111851512d9 0x4ce102854d0286)) (q (w 0x4cc00e821f0615 0x34e139824d01a6 0x25c5114133891a 0x5ec12f86c704ce) (w 0x7412382490e8a 0x81412681330476 0x7638b80d30526 0x7600e83130e2d))))))) (q (q (q (q (q (q (w 0x34e23c82a30cb5 0x4ce23d800b03c1 0x7401e84b70e9d 0x1f420a1c71701e6) (w 0x1c0e98b2f007a 0x1dcc079814315fa 0x3ce38b801d0f4e 0x1c5c00e8313096d)) (q (w 0x79c2bf4143807a 0x1a0adc297028a 0x741c2815b0286 0x3cc35f4143807a) (w 0x8412940f38286 0x150c2ec402184a2 0x298c04b84ab04ce 0x16b43f5860101b6))) (q (q (w 0x50e1e380f10b52 0x1c44255854302b9 0xf8c408415b878e 0x10b40ce815107ca) (w 0x85c2fd86430542 0x36c51182db0fd6 0x254049815b1012 0xf1438880f10286)) (q (w 0x3c657984c8812b 0x20ba0a1c35707bd 0x6220a8c3e710da 0xa84568821105ba) (w 0x56e2fd8643053e 0x5ee5e18221136d 0x8ec463804708b1 0x2cc0e68b5105ce)))) (q (q (q (w 0xdcc53440b3828a 0x74e0f580fc833b 0x76423c82bb130d 0x68c0ad41e183b6) (w 0x78414f84ed09d6 0xb1c3f580030bf6 0xf24302865901ba 0x10bc15282a907ce)) (q (w 0xcec19c8aa9027e 0x16fc315864f0cf2 0xe1ab83c3077e 0x19e455382bb09d5) (w 0x1fd413e41a38c56 0x208414f82a1047a 0x36a0d1c1a30ff6 0x11e405284ed0b6a))) (q (q (w 0x68c08f81210402 0x18142fb8659058e 0xf94074815f0552 0xf0c1df83e707d2) (w 0xc02b805306ae 0x10bc43c82ae823f 0x22404385b88243 0x7344978540810f)) (q (w 0xefc1e182ba8113 0x19e4568842f134e 0xd5c02c85bf0c9e 0x63c175833a8347) (w 0x7862a18176831f 0x1dc210bc06d0da1 0xc1c0f2421f8a86 0x9461ad8b2c8447))))) (q (q (q (q (w 0x85405d83330201 0x72c0b082e68177 0x22dc0b341018392 0x36634180d882c3) (w 0xd0c0e4c2b703ed 0x9f624080ae8397 0x1b8a05ac0b503e9 0x1a13ec70d04fa)) (q (w 0xa4641082839746 0xa8a157c26b053d 0x10b409f80890756 0x190c49382a10126) (w 0x1bb2049c5fb0b52 0xdb40aa413f8816 0xb1e0e680f8856f 0x1e6216dc4730c41))) (q (q (w 0x5a45f542e79002 0x1ebc13681e282d3 0x67c3fb41e38dda 0x1ecc3b886f707d2) (w 0x150c3e1873f0f4a 0xada180c579107a 0xfa40cf42b789aa 0x43db86f10f5a)) (q (w 0x198443e85790106 0x16ec2f0810f0b6e 0x1322000c83d0c9a 0xe344a782ef001a) (w 0xadc46d805f079e 0x15e426a800106da 0x19342db88af000e 0x22414f4001907a)))) (q (q (q (w 0x8ec10583f50546 0xf041f8826d0196 0x1e943758495033e 0x43cd87990ec6) (w 0x17842fd8643021e 0x16dc2dd87eb10fa 0x310400380590c9a 0xc042bc883d066a)) (q (w 0x11c39982068003 0xbcc1618738801b 0x17e1b987cf05da 0x17a041c2f10fb9) (w 0xa5c0a2800d14ba 0x226055805f866a 0x564295812f03d9 0x12d429f836913c2))) (q (q (w 0xa7c25f8ae682b3 0x56413382890516 0x211c285825682b3 0x1c3b880ab0f9e) (w 0x7b40ac808283db 0x21f445786610bf6 0x16452d85b70fd6 0x5dc3b88089000e)) (q (w 0x42a187a50f66 0x26944848af28107 0xdb411585308113 0xb0c4c18b348417) (w 0x2694545847f03e2 0x1dac00b82f30d3e 0x1c02c80010156 0x20c2c28335056e)))))) (q (q (q (q (q (w 0x16aa115cc4109aa 0x1ce41a68a8b0586 0xbcc554869f134a 0xcd415b876b002e) (w 0x16ec31384d50b0a 0x7ac35b428981ba 0x59c1a6835901fa 0x2c5423f81f10586)) (q (w 0x1eb400b869f134a 0x16ec31382890226 0xadc2c2822b01ba 0x20c000833509aa) (w 0x3f6620800700b2 0xb9c05583671829 0x19f43b941eb866a 0x1f72115c7650ee2))) (q (q (w 0x90c04942898726 0xe4c3e38c030dba 0xa2410586430782 0x82e12182168127) (w 0x24c3d987b503ae 0x24e02c83350456 0x8ae3b289750ed5 0x1eb43e78be31879)) (q (w 0x24c25b822b0226 0x1fac45785e1021e 0x7ac06e85b70b76 0x3104003805901fa) (w 0x24e05d8083066a 0x15f427982670181 0x99c5a986ce8183 0x18433384170ff6)))) (q (q (q (w 0x30425284c10bd2 0x1640f8843f059a 0x1c0b9847f129e 0x26945be879f0e56) (w 0x135415b85850d3e 0x37a060c335002e 0x28c51140fd80ae 0x21641e082b301fa)) (q (w 0xa742fd86010fd6 0x1e6c394836b0476 0x1e9c3b1826f0f4a 0x1fac2fd8b52821f) (w 0x43c0038c230d9e 0x3043d3826f0a96 0x25043d28763066a 0x404180930f32))) (q (q (w 0x17e2a1805e8003 0xebc1de845b1545 0x242420885771256 0x12d40aa82df0afa) (w 0x19842fd81ed02b2 0x16dc3f5887d115e 0xd1402f800714b6 0x419a84d50a86)) (q (w 0x19d202fc21f0156 0x5140068851189e 0x1bda006c4d5052e 0x22bc34a83330026) (w 0x109c2db8bcd10fa 0x9bc006800714b6 0x2ac19a85430fba 0x2ec000821f00be))))) (q (q (q (q (w 0x3e4026802a80bf 0x514199892d0d56 0xae26a82970476 0x8ec01586910dc9) (w 0x1aaa015c76b06d6 0x1b9419986231646 0xac0038059178e 0xf43b583490ee6)) (q (w 0x17ca015c00100be 0xd241b580f30476 0x90c036404d866a 0x1f3c1a484b703ae) (w 0x13400380590226 0x17c01e83350056 0xe1421d402b8002 0x401580e30936))) (q (q (w 0x13607786ce8057 0xccc36780ed0d61 0x29f42fd87eb010a 0x1e9c026836b0476) (w 0x43d285430692 0x1ac202fc02b0ec6 0x5cc3258bab0666 0x9bc02f800700b2)) (q (w 0x1343b183490f4e 0x1e942a1803d0f3e 0x13da000c02b0002 0x21f42f982c90476) (w 0x2a4a015c7f50b6e 0xa5c0a28ac10232 0x195a026c1e709aa 0x14ba02fc0230002)))) (q (q (q (w 0x24140d540838466 0x182049c3bd06f2 0x24c166845b1146 0x7a445d409389aa) (w 0x253c5348b1700c2 0x20c15c80930b4a 0x5cc00b84d50b0a 0x31040038bd30d5e)) (q (w 0x17c15b878f0ec2 0x11fc0f840838002 0x20e01180828127 0x3063cb868b0a95) (w 0x1b40b982430405 0xf4199878f0dd2 0x163c35780c10f12 0x9bc3ca802b000e))) (q (q (w 0x43b086470f2e 0x17e011808300be 0x20e2bc869b1445 0x402f80230f0d) (w 0x12446340018176 0x17e14b81688093 0x30602f8ac506e5 0x13b40de819b02b5)) (q (w 0x75433188d70bc2 0x16ec3f5873f06ae 0x16452d85431226 0x38e32b80c1000e) (w 0x1f3c1ab81d51659 0x195c02c85431226 0x38c26d84e3000e 0x410f868517ba)))))))) (q (q (q (q (q (q (q (w 0x2af416a818881c7 0x1164135826911ae 0xd6c45c80710b76 0x81c35e882f03ba) (w 0x212076c73f0156 0x9b414c85fb0fd6 0x1f5407683330dee 0x410f86570a86)) (q (w 0xaea042c68501c6 0x19e421682d907c6 0x25a42df83610c9e 0x8c04240e383aa) (w 0x3b61f582fa810b 0x252042c0bb0109 0x1ebc3d086d70486 0x5ba04ac0010faa))) (q (q (w 0x25401e87cb0226 0x43c8876d0f42 0x19cc0b74095810a 0x1dc43b2835701df) (w 0x56c27640f38ec2 0x25fc30640f986ae 0xa64135826901f2 0x16ec3f588d70bf6)) (q (w 0x1cfc3ca87b30fea 0x123c0c8410f8f86 0x51415d81c51582 0x7644c384e3052e) (w 0xf8c2a78007039a 0xf043398b5b0aae 0x235c1ab819915a2 0x1fd43f586430b76)))) (q (q (q (w 0x1c105882682b7 0x1fac2fd815b16fa 0x56e079810f0fea 0x10b409283e30545) (w 0xd741b085530482 0x2df40038673104e 0x190c14c826b04d2 0x5a6392878b0bf6)) (q (w 0x1e240b487eb0fe9 0x3ce079810f02b6 0x1e943cc82eb01dd 0x2b1400340ef81e6) (w 0x21400080ee81e7 0x188c4674001812a 0x2df40038bf503aa 0x90c36a40ef812a))) (q (q (w 0x1c08988270f9e 0x2543f585fb16fa 0x3bc0428001007a 0x1a077c0ef0fea) (w 0xd8c5be86af17a6 0x43e13786a30f2e 0x1e3c08785ef0531 0xf404a80ef0ec2)) (q (w 0x1ac2077c0850002 0x15443d38a3506c6 0x119433c826f0af2 0x5cc2df88f71086) (w 0x2df400381d500b2 0x1e1c3b187a50f3e 0x401e809501de 0x13a2000c023010a))))) (q (q (q (q (w 0x2042c44b089a 0x2ae433a40018176 0xd3c1f9842e812b 0x16540af82d681df) (w 0x1b6c087c0ef047a 0x7440e787dd14fa 0x17ec321824f02b2 0x1f0c2dd87eb0bc2)) (q (w 0x1bdc06f80070e7e 0x150c6208657013a 0xbf416287388227 0x5c430f81ff0546) (w 0x24bc0fd83f107ea 0x32c0cf8255053e 0x16dc43e826d04e2 0x32e06e87eb0bf6))) (q (q (w 0x73c0fc810f0489 0x2a0453e825303a2 0x1bdc0ac87dd04de 0x21f42fd86430196) (w 0x44c06e85b70fd6 0x1f0c32b848f078e 0x150c62080070e7e 0x1ecc620800700b2)) (q (w 0x42a186570ee2 0x2ae407a81e48197 0x3e633780f881eb 0x252060c0c1000d) (w 0x25613686f70816 0xaec104809d06bd 0x2b4416e83a50642 0x235c42c84ed0332)))) (q (q (q (w 0x17ec2ff86010bda 0xf1c04a82990d4e 0xd5c3e18567091e 0x75406040958faa) (w 0x150c26d87d5012a 0x195c10f80cb0002 0x4ec188846e812b 0x16fc43084730c56)) (q (w 0xd5c0ea826f13da 0x150c02c87d50fba 0x136c2c28297000e 0x195c04a821f0196) (w 0x18ac536409597ba 0x75419785bf05de 0x7da060c35717ea 0x41b681b108c6))) (q (q (w 0x156406740cb89b6 0x32c51f836d063e 0x25604a80cb8002 0x33e2fd82af01f1) (w 0x20e428b88fd0995 0xdb426d8187046a 0x256011809481f3 0xa6c09b839507a9)) (q (w 0x44e51f84db1386 0x6ba09bc30f0ce9 0x10041ff86f70d36 0x77a0acc7710002) (w 0xa6402c85fb0fd6 0x1bdc463826d000e 0xf6c55c802f0052 0x4dc3b8867502b2)))))) (q (q (q (q (q (w 0x44c3ea8001012a 0x404a8795026e 0x2ec01180cb0a86 0xdcc53480ae812b) (w 0x3442384848197 0x1bdc03e809d0a02 0x1a6c006c5430fba 0x254000821f0196)) (q (w 0xbb45b5407d87c2 0xb3404e819f03be 0x1f0c39f87b30dee 0x1f72065c5430cae) (w 0x1bdc1ab80af0b9e 0x244c06587b30f9e 0x1f410f85430cae 0x41f0809506e6))) (q (q (w 0x32e04a819c80fb 0xb340fe82ed000d 0x1f0c3d987cf0fba 0x87c1b985431226) (w 0x1f420581030196 0x1f60f080950002 0x182065c3950001 0x101c18a80cb14d2)) (q (w 0x32e04a83730002 0x150c0068c050f65 0x25410f80cb0d36 0x88c07f400d80fa) (w 0x19d4065c0b107b2 0x190c0878a7c8227 0x150c08941378bf6 0x231c01988408227)))) (q (q (q (w 0x44c0064159852e 0xdcc534800100fa 0x3fc18a400d812a 0xdbc3b8407d880e) (w 0x17e271805e8227 0x75406788050379 0x1ecc3ea884700b2 0x1c39f87950ee2)) (q (w 0xdcc02f854302b7 0x25aa006c00d012a 0x5a604e83f7033e 0x3601180bb0019) (w 0x2bc02c87e7057d 0x161462089d7000e 0xf7a0c8c31f09aa 0x1e5435e820706b2))) (q (q (w 0x15b41d38286833b 0x1a742e386090562 0xd3c0e780810c9e 0x1641ef88f706a6) (w 0x6740268007108e 0xc7c0c887dd04de 0x1e543d987710f86 0x2540bb8001001a)) (q (w 0x2045be815a8103 0x206011809502ee 0x6443b9869b1789 0x1d84040800d0002) (w 0x193a0adc6e50eca 0x2ff421688c70522 0x1c6c1f08571005a 0xf1c43a839b060a))))) (q (q (q (q (w 0x4006815b0ec2 0x2102016c0950eca 0x51414b88c70ae2 0x11c5fa800709c6) (w 0x56e3b0831f07be 0x56a0bbc0590b7d 0x1d94016876d06ae 0x400680950ec2)) (q (w 0xc5419484f4805b 0x154c21683e10d42 0x7342fd8643053a 0xf7c42887eb069a) (w 0x310400380591746 0x20404a81910d36 0x4006831f09aa 0x6346208c8e833b))) (q (q (w 0x6743c78a570d46 0xf4a0c6c02d012a 0x6761cc856f023a 0x6ae18f8191030a) (w 0x30d41f08c3d0f2d 0x6340d58bd5060a 0xc7c0168081012a 0x2382040c00d0002)) (q (w 0x310400386830e96 0x2e3a0c6c6ed013a 0xb3423781ab8276 0x40c341817308fa) (w 0x634620819d000e 0x1eb43c481910f6a 0x404a831f0102 0x20626a802d001a)))) (q (q (q (w 0x67a026c04d000d 0x297c03f81df07c2 0xd5c39b87bb0de6 0x267a03fc05907be) (w 0x1a8c3c8817303aa 0x1fe03f878f14ae 0x15bc41c811d030d 0x1fc0c8c31f0816)) (q (w 0x45be8007063e 0x9bc3cb407f812a 0x208434a8ba3181e 0xf843f9864f0c8a) (w 0x2df4003831f033a 0x34000809500fe 0x46a006c081005a 0x5bc341817303aa))) (q (q (w 0x20400687ad0f5e 0x8c05d8095005a 0x1bdc3a58bec801b 0x1645d58bcd020e) (w 0x9bc6208007108e 0xa6c03e84390fba 0x1dc432b837314d2 0x1294208402d8a86)) (q (w 0x25c16c87dd0826 0x19e4135826f04d2 0x1942df88f71086 0x1bdc02c81d508ca) (w 0x17c0898007108e 0x1cfc3b8802d0faa 0x41b985430cae 0x10d2016c095001a))))))) (q (q (q (q (q (q (w 0x3402fc3ff064a 0x7da03ec001005a 0x67403fc3fb07fa 0x25403e8081863e) (w 0x6000802d001a 0x2006c05f0101 0x552000c0230176 0xf94153402d89a6)) (q (w 0x1a541a582c880bf 0x17ec2fe85ed10ee 0x173414e407d84de 0x2561ff813e8103) (w 0x462089c3651641 0x67c06e41198a06 0x4cc4768bc2827f 0x1a099c07900ce))) (q (q (w 0x70c133816d0382 0x7344ce82c101ae 0x11d4551850d070e 0x4ca016c4b5005a) (w 0x423d802d002a 0x157429a82b8802b 0x5ec170402d88ea 0xb8206bc07903a6)) (q (w 0xa3c05b806f152a 0x8ec11083b70106 0xae40688bc3136e 0x423d802d01ae) (w 0xdcc52a4015802a 0x56000801500df 0xa52041c47b0dc5 0x40aac4d50912)))) (q (q (q (w 0x2d3c056805c82f7 0x17ec30087eb10b2 0x73400582a1000e 0x20c5e1823b0426) (w 0x400a817b069a 0x74c29682e08017 0x2c000801500f2 0x1e622182b880bb)) (q (w 0x400a800b00ba 0x108425584588017 0x2b1400389171462 0x2c0db85610476) (w 0x6b200ac00108e6 0x127424f8327034e 0x18422084bb08b6 0x136c00a85370a6a))) (q (q (w 0x42418481147e 0x2d4200ac00114a2 0x12ac23b405d852e 0x22ac0b38bee82f7) (w 0x13b433c866f1132 0x17400389171462 0x11cc22082c308c2 0x42b081f30a6a)) (q (w 0x51414b8100833f 0x11c0d7c4e317fe 0x1abc17980ab0e6a 0x245c39886ab0d62) (w 0x67c11d86030226 0x44e0bd800108e6 0x1c48b8a31119d 0x15941b9823b109a))))) (q (q (q (q (w 0x6dc00a85d10226 0x12aa00ac0010016 0x174059823b0c06 0x51403181cd0c5a) (w 0x12c3eb4113852e 0x5f4345404b8f42 0x12c27682ff0cde 0x6dc00389170c5e)) (q (w 0x6dc089817b8016 0x44e23980150016 0x1ed43d7826f00e1 0x1d943c482e70d66) (w 0x44c271817a80e3 0x2c00a807108e6 0x11c39e805c8227 0x18c02481cd0c5a))) (q (q (w 0x136c14b8145109a 0xe94002884a80c7 0x201c217832105ba 0x12c32786790e76) (w 0x5ec518862f0b7e 0x1c42a38007122e 0x12e000800b036e 0x18c038c3731099)) (q (w 0x54089804b00c7 0xd5c58b40158016 0x6bc02d86510252 0x12e5ff814500ba) (w 0x99c198810d0af9 0x20441f186168227 0xa7c129814f0a12 0x17ec4938113053a)))) (q (q (q (w 0x12f42db87eb10fa 0xd3c1a98a5b0326 0x1db45f086d70d1a 0x53e17584ab0f22) (w 0x8f42ca815f01c5 0x38e0ea8459047e 0x257c03a810d0215 0x64c07180470082)) (q (w 0x1c943238b170d9a 0x151c1ab835d0f16 0x120c240834d0ace 0x123c003800b05d6) (w 0x54005814f0002 0x1c00084830902 0x21f4284825680eb 0x296c17985b70766))) (q (q (w 0x1e443b687cb0d1a 0x104086895e81c7 0x210c4cf80470d46 0x191c58b878f02e6) (w 0xd341ab81d50ec2 0x5ac03a80070902 0x545ff84830096 0x1d407180010016)) (q (w 0x2ffc025816b000e 0x120c00a800b05d6 0x156c44640418002 0x78c059805d15b2) (w 0x138c5628297028a 0x120c59287650902 0x1704334809880eb 0x8fc11e85fb09d2)))))) (q (q (q (q (q (w 0x16fc22c87eb0cf2 0x1a0c2f381d51086 0x85c0c98075000e 0x120c2398bff164a) (w 0x1e243d4872d0eca 0x1ebc1a887af05ce 0x2c00080410f12 0xbac0a780e28083)) (q (w 0x209c2f7876080eb 0x12c003807506ae 0x453884df05d6 0x1c656280708097) (w 0x1c34181d508b1 0x12c17387af00e2 0x159411d80150016 0x4020855d0a6e))) (q (q (w 0x4a416388ce8083 0x40411d804700b6 0x2b1414b814500ba 0xc2ba404b89c6) (w 0x1d9c38e876d0d92 0x28fc0d0405d80b2 0x158411d822f0842 0xcec16184410a6a)) (q (w 0x17452d85bb0c4e 0x1642b3854701d6 0x1c60b9811a80bb 0x1e840c981d50346) (w 0x1743b1872b0d9e 0x2ffc538856700b2 0xbfc2ca805e80bb 0xf0c1df823f047a)))) (q (q (q (w 0x188421081d50326 0x1e4439286cd162e 0x29c402e87870f16 0x209c60e405d97fe) (w 0x59c31587fb1042 0x1fac611405f80b2 0x17c3c888270bf6 0x8ec29a84410586)) (q (w 0x17423985650aba 0xbbc2158b2a80bb 0x36439a81d5097a 0x1e6417387af164a) (w 0x17434187650f12 0x29c45ff804b000e 0xe440fd80868097 0xa9c15580db12fe))) (q (q (w 0x48408f83e501d2 0xc1df805300ae 0x5fc0d640038786 0x54020804a80a7) (w 0xf7200ac0010016 0x1db4137802b16d6 0xa62020c3570fae 0x1e5c345826f00fa)) (q (w 0x104025c7910ec2 0x2b6c14c404185d6 0x1ed43d7826f0056 0x15e3b287890f32) (w 0x12bc4bf815f0d91 0x17638e876709da 0x62434781db0541 0x1c742a3805d05ba))))) (q (q (q (q (w 0x14a02ec29904f2 0x1dac4c081c5048e 0x120c2768a39039a 0x51414b84e308e6) (w 0x12402381ba80a7 0x213446283730586 0x29c148805d00a6 0x19143fd88d70d2a)) (q (w 0xf9c217864f0c92 0x14e3b187730eda 0x1f5c0a8802b16d5 0xc36e405d8f42) (w 0xac3e387431012 0x33a001c0ab0a8e 0x296c3aa87eb0e86 0x151c001800703aa))) (q (q (w 0x36c07e80a28007 0x1e6c39486cf02be 0x1fac42c880701de 0x9bc14c85fb0c02) (w 0x14c02e80030f4e 0xc02587868007 0x400a80570082 0x1b643b040038016)) (q (w 0x1c3468392802b 0x17f2015c7d70056 0x1e5c13782990316 0xbac00a802b06ae) (w 0x1c239884c8057 0x25fc00c836d1762 0x29c13c81790ed6 0x1a5414c80a10746)))) (q (q (q (w 0x1fec44c88210cbe 0x193c32186450272 0x183421786130bae 0x1d843b683e70b92) (w 0x151c3b3871d0ee6 0xf0c07440198002 0x20244ef86dd0f8e 0x642a280ab16b6)) (q (w 0x7a00cc0010a8e 0xaa416982dd1472 0x3bc1f785c90c36 0x235c42c8807085e) (w 0x17ec2ff86011156 0x1e9c3d0826f0532 0x643b1879b0f0e 0x2f42a380570056))) (q (q (w 0xe000800b0006 0xf8453a809301e1 0x59c21782ef0586 0x16fc315864f1672) (w 0x11d453c86ab069a 0x1c23d84d5005a 0x3241ec400b9882 0x21d434d401981a2)) (q (w 0x176a00fc773008a 0xf1c00c801f07ee 0x28fc00587730002 0x1c5fa80f90002) (w 0x2005c7611882 0x29da00fc00b00de 0x1d84109815b0172 0x252c170402b8a5a))))))))) (q (q (q (q (q (q (q (q (w 0x14b426a83890366 0x2c00f802a8083 0x864499400b8002 0x68c33c819309da) (w 0x3040ea86c90b7e 0x159c562800717ea 0x123c00a876d0ec2 0x10bc17785f0803f)) (q (w 0x16fc315864f0672 0x12408c88c68057 0xac0238bf5000e 0x426d801f0ee6) (w 0xc00580150ec2 0xb0c2398a7a803f 0x18ac33c816709da 0x1c5fa81d50b7e))) (q (q (w 0x7c1b9876116fa 0x2c00a876d0002 0x3e40ad401f8006 0xc0058015003e) (w 0x5611b8aac8017 0x7e31581670586 0x7c3fd889901ed 0x2a8c23a81cd069a)) (q (w 0x16426a8585096a 0x11ec0378c41000e 0xd3406b81328057 0x16406e8821003e) (w 0x646208097000e 0xac037847b14ba 0x6200fc0010006 0x1e5c17b8c0717aa)))) (q (q (q (w 0x4001801f02ea 0x257c0f7401f8016 0x1161878a748057 0x136c5ff865117c2) (w 0x4740228af28097 0x120424180af17fe 0x2944000404589b6 0x24061814280a7)) (q (w 0x6c40d3804b0992 0x120c02280af17fe 0x136c51f80530902 0xc5be800700b2) (w 0x42c17240098002 0xac32880cb0076 0x6dc1ab80af16fa 0x2bc0728a71069a))) (q (q (w 0x199201dc0010902 0x42c014802500e6 0xc1c06583db14be 0x304a014cbf10ca2) (w 0xa40ea85e50276 0x29c45be80070056 0xc00080af01ca 0x209c4ab8be08057)) (q (w 0x2d442fd823b0ab6 0x117c5d1812b0fd6 0xec1ef802b0b06 0x1642398481015e) (w 0x29c40018b7d000e 0x400f800906e6 0xee09f86f28057 0x42c073404b94be))))) (q (q (q (q (w 0x10c263857d0516 0x6dc1ab8be101ca 0x24ac0144043869a 0x2f84263857d0516) (w 0x39453c8a71000e 0x45be8a85015e 0x4ec0a083028053 0xa40ea83bb08da)) (q (w 0x2bc072804307be 0x29c40158a79150a 0x1c02c800906e6 0x7c000800316fa) (w 0xf8408181648013 0x297c604803e8053 0xfe06586508057 0x120424780290056))) (q (q (w 0x16402480068053 0xf6a014c029008e 0x83418788fd0d2e 0x1112014c4db0052) (w 0xf8408181990d36 0x13b42df86788087 0x5bc029c05903aa 0x4239802906ae)) (q (w 0x194402d80488053 0x146c01a4057909a 0x8c45d185630fd6 0xf8408182cd155a) (w 0xac55c8035891e 0x15c00380590dae 0xd4c3dd87d70ca2 0x16e24781b706ae)))) (q (q (q (w 0xd202bc05700c5 0xac55c830d05a2 0x15c00380590dae 0x1eec3eb8651061e) (w 0xf7a015c001091e 0x231402483bb008e 0x18641524035909a 0xb4c18d82fd074a)) (q (w 0x59c19c8807085e 0x834315864f0036 0x164029844b0b7e 0x16c0158035000e) (w 0x7c00083c70052 0xc26d848f0012 0xf5c02381588053 0x734058810310a2))) (q (q (w 0x9bc0b48ac10de6 0x1cdc3dd88b10ca2 0x51414b84e30902 0xd61ab88bc8057) (w 0x11c463815918b9 0xeec0158043006a 0xa5c0a282ed0586 0x4240837309c6)) (q (w 0xf84081804a8057 0xea01ac7bb0e6e 0x1eec39b8a5f1812 0x42408035007e) (w 0xa4015800700b2 0xc005801f0012 0xd41ab8052806b 0xc239802b000e)))))) (q (q (q (q (q (w 0xa4004801f0016 0x2e8c3f581368057 0x9bc47b81d1039e 0x1eec5f887d70dae) (w 0x29ea01ac0590e6e 0x16fc31581670586 0x1c02c803506ae 0xa40158373109a)) (q (w 0x7c00580010012 0x69c5ff8b168013 0x12042418045015e 0x8642b24029947e) (w 0x136c1878a750057 0x136c393830f0dc2 0x5201ac02914f2 0xa401a80af059a))) (q (q (w 0x14045c54015947e 0xf8408180298ada 0x25c07a8a56806b 0x1fac240803501b6) (w 0x17f434a85fb0bda 0x543cb826f0532 0x2ab411885628077 0xd42b682cd0a36)) (q (w 0xd600a879707c2 0x83455c8c070051 0x17b434a803b006a 0x9bc14c85fb0bfa) (w 0x1e4426d80150f2e 0x15f42638b16802b 0x141c50e402988ce 0xa642fd85ed0b3a)))) (q (q (q (w 0x2bc072802904ce 0x1e3c0b98a710f22 0xdcc5be8007150e 0xfbc29082ce8053) (w 0x303c2b58a390d6a 0x213434a88d708e6 0xa6400385fd0bfe 0x1e5c13781fd094e)) (q (w 0x541b9878f0052 0x2439287910f16 0x2c0018001003e 0x10a45b483de8013) (w 0x275c00380fb00b2 0x5618f87411882 0x1cdc3dd81690fad 0x9f40c280430de6))) (q (q (w 0xad40e4401f8002 0x138c0a281588053 0x50c0238059000e 0x7c350856f0ca2) (w 0xa407c831f002a 0x8b410640158002 0x16cc264830f04fa 0x7e26d836d14e2)) (q (w 0xc00580090029 0x301c5ea8304802b 0x1043cb82f707c2 0x4e401082f88053) (w 0xab4329861d041e 0xfcc1f782b104b2 0x2164607856b09ce 0x17b432f869511ae))))) (q (q (q (q (w 0x17ec2fe85ff0c02 0x1e5c1378b750532 0x1e2c014879104fa 0x2400f80150f1e) (w 0xf1c00085470016 0x6941b440098006 0x2e6218903076a 0x49a00ac2490a79)) (q (w 0xd0420580891572 0xb425a81cd0d66 0x310423d800b1546 0x3104003868300de) (w 0x29741b9400b8002 0x8623d8297109a 0xc3c47e84a10055 0x135400c872f005e))) (q (q (w 0x6ac288401988f6 0x643d6837302e6 0x2c01080070d06 0x243b280010006) (w 0x25455c872e8017 0x159200cc09d0dda 0x6422c80218476 0x665be800703aa)) (q (w 0x13a40d884a501a9 0x642398481008a 0x7542df867909b6 0x1eb200ccb7d000e) (w 0x1a0c0ea801900e2 0x663d78b7d000e 0x28e4274897f0595 0x15ac239851f0a42)))) (q (q (q (w 0x1eb41b98195109a 0x1e243d4872d158a 0x17fc46b85fd0d2a 0x643da826f0532) (w 0x1ebc3b280010006 0x1fac14180090016 0x1ed413782990bf6 0x400587af0032)) (q (w 0x243c487650006 0xae408183988017 0x73435980671336 0x1a0c0b988f71756) (w 0x1ed4003826f031a 0x1eb43c480411882 0xf843504019803e 0x4e44b0891b05de))) (q (q (w 0x17f4309865f0d2a 0x9bc14c85c90bf6 0x1d942a3827d0f6a 0x643d7801f0f5a) (w 0x4004800b0eca 0x31c33b40038006 0xe541dc84bd0ac2 0x35429a821b0826)) (q (w 0x6c452380af00c2 0x1404045400989b6 0x72a005ca1107da 0xbaa00cc31f0812) (w 0x1b12014c431089e 0x4ec239802b8586 0x1aac0df8a3504b6 0x1a016c76d140e))))))) (q (q (q (q (q (q (w 0x6e4130402f828a 0xee1748006806b 0xc201fc1b905c5 0x6e409e40318372) (w 0x10e10e80068083 0x10e2003c015000d 0x26140054015802e 0x12600187008017)) (q (w 0x129416c404b883e 0xae09d802a80a7 0x15e253827905b1 0x129442c82bd0809) (w 0x16e59b84ad0c02 0x99c2b98be50aa9 0x1c24388870500b6 0x47408b851080b7))) (q (q (w 0x15e108805680bb 0xcea02fc10d1511 0x1902015c1bf0056 0x18e20580619572) (w 0x190449580390519 0x12b41f084a50afa 0x1b7c085826d15a6 0xac0238a3100c6)) (q (w 0xd5c004804514f2 0x12c0ea87090e0a 0x2a4201cc0230006 0x120c0868a8917fe) (w 0x17c54840458902 0x11453c8a7109be 0x1145b286de808b 0x201445580390e0e)))) (q (q (q (w 0x1c540ea86fb019e 0x1c2438283570ce6 0x3cc001804b0e22 0x18436f40398046) (w 0x21640cc83e107ee 0x2a043aa86010e0e 0xd5c0ea80390e2e 0xc38287110e12)) (q (w 0xe601180f30096 0x8c01c80031595 0x108411f80108073 0xf0c0af80050ba6) (w 0x11aa008c1d5077e 0x11cc29b8b510b06 0x12e431082290476 0x2bc07283190022))) (q (q (w 0x4ec1ab867306e6 0x11b400882da808b 0x2a9c48582c30952 0x112409d80450e0e) (w 0x2014455865f0d86 0x1c5438b80cf150e 0x5cc33981d503fa 0x1c24387835702de)) (q (w 0x1bec38587050e22 0xe41b980490006 0x8c00140118046 0x1c5c02d87148007) (w 0x1c3c1ab81fd0ce6 0x1c2c38287110e12 0x440b780030e02 0x1d82008c0230072))))) (q (q (q (q (w 0x267a01cc0230dde 0x1d8457780390d46 0x9b409140458046 0x1bec199871f0dbe) (w 0x28c412886a48093 0x75458687070092 0x1c142a18acd001a 0x8c38a87110e02)) (q (w 0x1260b780010022 0x1594240829b0261 0x12e1998a3f045e 0x9dc03d80530af9) (w 0x8f414c82670d36 0x19e43f584590bf6 0x1b942df864d0af2 0x8c38e870117ea))) (q (q (w 0x3b41e8405383aa 0x1543c386e90b86 0x17e011864d00b2 0xbbc5ff8a7501e1) (w 0x18ec00583d10e2e 0x142402f87070dbe 0x17b443b825303f6 0x17ec08881710fd6)) (q (w 0x123c0ea8b37133e 0x12f42be400b8292 0x1a6c5ff807b0cda 0x14c005826704da) (w 0x151c26d804b09be 0x2e199806d14e2 0x4d41bd83950629 0x44011829b086a)))) (q (q (q (w 0x1dac2bc83ca80a7 0x8c3808bf50ec6 0x1c3c52d879e80bf 0x267c2fd81730fd6) (w 0xf2a030c1d5166e 0x1b7c37886eb00b2 0x17c0a4806104da 0xdcc5438053008a)) (q (w 0x5bc19981d50016 0xb2005c0110092 0x18ac33c80ad1052 0x1c043b086ab0b7e) (w 0x22016c0231462 0x136c024820d023a 0x1160328ab88013 0x14e21d809b0871))) (q (q (w 0x2600880450011 0x19bc413893509d9 0xcec5a740458bf6 0x8c51884410586) (w 0x1adc0be878e80bf 0x17c41980090e1e 0x1143f588051156 0x42403288f90dfe)) (q (w 0x2464518802d00a6 0x5bc02480230016 0xe4132400b8022 0x11432f866b00d6) (w 0x10d409c81d5069a 0x2fc01e80170c26 0x151c01180190b92 0x2c008816f0092)))))) (q (q (q (q (q (w 0x7e00f803c8017 0x12c004891904fd 0x1a3438880490022 0x26011800b02de) (w 0xccc52f833116b1 0x1a34388876d0022 0x2c0048bf10046 0x1664056402d82de)) (q (w 0xb435c80690bc6 0x1c443c8800917e2 0x26011800b02de 0x254c35c833314bd) (w 0x2fc43eb826f1756 0x44004801f017e 0x1c443c8876d0092 0x8c005816f0d1a))) (q (q (w 0x2f4403d80a88013 0xa74009823b0fae 0x21f419983310de6 0x17ec2db8695115e) (w 0x137c3b68a5b0fd6 0x12ac1e587cb007a 0x8c0b7868d0f22 0x2c02487110f42)) (q (w 0x44a009c0090022 0x4143eb8c6b065a 0x9fc0188a8111f2 0xf426f80131232) (w 0xf2c3f587cb0bf6 0x243d084ab14b6 0x1e44388816f0d1a 0x44011800b0eda)))) (q (q (q (w 0xc7c0ce40098176 0x9bc2a583e1006e 0x1c2438087150e2e 0x1412005c0230002) (w 0x2a440e98093069a 0x5c0da869f134a 0x135400585850322 0x1c54005c543159a)) (q (w 0x1c141138709062e 0x4600080090046 0x24011800b0e09 0x41c38483170e2a) (w 0x2aaa005c0010022 0x20140204011862e 0x1c7c4718acd0bf6 0x2c352816f1462))) (q (q (w 0x2e01180010e2a 0x52009c04d0011 0x2b340088709001a 0x4c08486a50a86) (w 0x216401187050e2a 0x1c0438f86890c02 0x46000800b0dbe 0xc1400683e10305)) (q (w 0x5cc12a80970292 0x2b342f68859161a 0x1a242fd86010a86 0x1b7c13680110e3e) (w 0x438087150016 0x2bca000c0bb0046 0xbc00383730076 0x11ec27c8c470086))))) (q (q (q (q (w 0x130c17040078012 0x11ec53c80b70706 0x37c0b086ae8017 0x8ec1de82c31646) (w 0x3241a68385158e 0x8c06884351786 0x4001800b000e 0x3140aa400b8012)) (q (w 0x4001800b0886 0x3c00440038012 0x1b7c55c805c8017 0x1c2417b83f7006e) (w 0xea453e400d8e2e 0xd34563823b077a 0x3421a8bc30192 0x2c38b806f01a2))) (q (q (w 0x1c040008009000e 0x1e01180030e0a 0x1a942cf807900cd 0x20c38b826f1756) (w 0x2c34296874f02e6 0xc3808705000e 0x2ec00080090046 0x2001c24d0003)) (q (w 0x97c00040078502 0x2e13180008013 0x2006c2930001 0x604000400f840a) (w 0x4e14280008023 0x200ac96d0001 0x54c000401f8a46 0xbe2a68000805b)))) (q (q (q (w 0x2018cbcb0001 0x229400040399752 0xf60fa80008077 0x2020cc550001) (w 0x92c0004043819a 0x1261398000808b 0x2025c08f0001 0xd4000404d811a)) (q (w 0x14e17a8000806b 0x202ec1470001 0x9c000405f8472 0x1861848000804f) (w 0x2031c12d0001 0xc20640678122 0x1a624380008007 0x200ec01d0001))) (q (q (w 0x2d4000406d82ba 0x66c2ea80028003 0x196c50181248007 0x2014455802a80df) (w 0x209c21085fb08e6 0xc16c402b83aa 0x75413d86a68007 0x9e40a5800280e3)) (q (w 0x2cfc08d88cf04ea 0x7542df867910a2 0x28c401f400380b2 0x5bc02f83330276) (w 0x8ec27d805e807f 0x1cba039c3570056 0xeb42bd40758002 0x1e61de84410a4a)))))))) (q (q (q (q (q (w 0x2c7c59a807b8586 0x1cc3d6803900ea 0x16400a8a710c56 0xe60b7817702de) (w 0x82039c0010e4d 0x25c03c845908ba 0x1c9c58b803d0026 0x754039801517fe)) (q (w 0x58a00ac16f14e2 0x1ba408583e91332 0x94009804300f2 0x2ffc3938b17007a) (w 0x29c403987870f12 0x8fc0e3806e8043 0x235c14c88270422 0x193c32487fb1042))) (q (q (w 0x28c403987870042 0x1c943668015008e 0x29c42a380390f16 0x34a00ac03b02de) (w 0xe94254815705ba 0x10c4217873b09da 0xd5c32786790056 0x1f3c3e187b30b7e)) (q (w 0x195c0ea80590a86 0xec0b780150043 0x60008650802b 0x1e44315807b031d) (w 0x15f40d4800a804b 0x1bcc06e810d012e 0x1e840128be71042 0x1e440068a870002)))) (q (q (q (w 0x1a42338be10f96 0x1a3401d837314e2 0x244c00a87af02de 0x24cc2f24001802a) (w 0xac11d805f0276 0x2e0ea805906ae 0x75443080570bb9 0x8ec4ee8080802b)) (q (w 0x53402f851f0cba 0x5409d80051676 0x1cec53f835506a2 0x1eb43da85bf0cf2) (w 0x2c39687a9032a 0x15a2005c0590a8e 0xd74002851f07de 0x1ad439d84e7002a))) (q (q (w 0x16fc32786790d3a 0xf6c0198052804b 0x13f42b483e1180e 0x34393803100ce) (w 0xf32015c78f0f2e 0x299410084ff014a 0x1e1c014868b02be 0x1cec1ae86cd0056)) (q (w 0x193c33386790d3a 0x1540288a710c7a 0x1e2c3c48c0d004a 0x1c943cb84230f1e) (w 0x271453240258a8e 0x5b434a804d0d16 0x8ec02b81970ce2 0x209c13a80e104f2))))) (q (q (q (w 0x943fd88990532 0x1c943c58a710a8e 0x1e240b784230f2e 0xec0b7800b0f1e) (w 0xec0b780210002 0x86427829c8017 0x1eec16b815f0dad 0x82012c7af01de)) (q (w 0x1eec327802513ba 0x5bc0e887d70e6e 0x43a010c7910b7e 0x74401086d71016) (w 0x1cdc3dd816f039e 0x863d787d70f22 0xa844ee823f0dad 0x9403585fb053e))) (q (q (w 0x5bc01085bf0c9e 0x1f5c3c887370f76 0x5bc000800b0d1a 0x75402c88508003) (w 0xd41338007162e 0x2e0068063005a 0xa6c2b7804101fd 0x27c08286f88043)) (q (w 0x1e9c19c83cb069a 0x16fc31580210caa 0x5bc02c87d11106 0x19fc1a6850e804b) (w 0x5bc14d8021086a 0x53 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8855446074954531209247),(1,170161124172580764196808406963358129184778),(2,4427691501835755520039),(3,16980091061),(4,104466222563498),(5,5132029053671936343775429737578527),(6,191),(7,1466482),(8,11611234443),(9,16980091053),(10,61147023404446352143088419278615216142),(11,121510666289266),(12,136904298946674),(14,16912449650),(15,139104932872306),(16,1053966022561300619),(17,207),(18,623992510262214735625674031135),(19,2039987),(20,111229809494202706247524465),(23,12349390962),(27,1135030266030170142),(29,235),(31,91283086872876388252360817),(34,12617605234),(36,1540210),(37,241),(38,120407933124765),(39,100949475383917387656323089),(45,5132066196407250982662525256204318),(46,933966),(47,16711614630),(48,9335174025712588456050),(49,16980385965),(50,123709890470003),(52,1139542659805020272),(54,16107061360),(56,37783101313550563443736605),(59,37783396483989134968750112),(63,123709890977906),(65,139104932995186),(66,202317723639856),(84,123709823811729),(93,33),(112,1135020366264647741),(138,1630431714076123171),(139,1368202),(142,1859722),(183,46),(195,124259512238194),(203,6125535305539773151177804836323362),(204,12987016787981905813536),(266,1835041),(274,123709890117662),(302,96723363430807151021654046),(332,175929444237344),(395,136345952133150),(399,14698569842),(409,15100780689),(441,15705333875),(452,139104933027954),(455,626472622134709627167352127603),(530,1080977166776803358),(563,9335174029561348718773),(598,34156139337725794039750688),(604,34155733468823775514845216),(616,1950084479322415121),(647,13577366650333239574575),(649,1080992561818869790),(660,1135044010866090099),(663,139102516559986),(695,1053963273782313099),(735,238046415151118),(741,16643940382),(752,3481903),(800,1130526),(808,16107257968),(811,136353267212366),(825,4464621025927287398432),(831,15704604778),(838,1080977167783157775),(851,4169450593402606714912),(895,1080984870673580113),(905,15975961310915394265102),(911,16643465246),(1013,3383583),(1021,3547457),(1043,1441214006924009504),(1064,270242368069033998),(1100,3547439),(1109,3383631),(1161,136355548913776),(1235,13577312604388260962351),(1262,15089999657227509891106),(1336,2039977),(1343,1657386792527921199),(1347,16711958729),(1352,98967590600734),(1364,12322906976431257542670),(1437,1621361843598065703),(1489,1288072927291637791),(1495,34156139337732942140399648),(1507,309517351944682983435171766286),(1520,1080962878159519856),(1535,16980582581),(1542,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2533051 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x151c33f801b0005 0x11cc29484348007 0x6e2878a7f069a 0x16fc33c8003094e) (w 0xe0b7802500b2 0xa400181150e51 0x199c1b98a87004a 0x1642df8679010a)) (q (w 0x15aa001c16f03aa 0x1432e851f13ba 0xd541a88b3b029a 0x129c287801514fe) (w 0x29c40058002800b 0xe0b7803b0002 0xa64357833301c1 0x6c33c87fb09a2))) (q (q (w 0xc3cb878f181a 0xec0b78a710016 0x99c42840038002 0x18c005812f071e) (w 0x1f72005c1d500b2 0x1cfc3e1800b000a 0x150c33c869d0f9e 0x5bc32b80590b7e)) (q (w 0xe00180010076 0x18c034846717c1 0x1bfc3158aa8800b 0x1bcc19980650e26) (w 0x194401087a1178e 0x29c400287d7150e 0x244c3e5879106e6 0x5bc00080030d1a)))) (q (q (q (w 0x4c54840018076 0xf842528bff0afa 0x193c33c8199134e 0x4401380088007) (w 0x119c02f8a91022e 0xa6441382670476 0x340b780030ff6 0x65a001ca710e22)) (q (w 0x2264026882702da 0x9d413c86df0ff6 0x12b40388679006e 0x1c5c253850f175e) (w 0x19cc38a8a710006 0x1c2c37d8709084a 0x75401d870f0e0a 0xe0b780010e22))) (q (q (w 0x18c548800708cd 0x209c11d803e800b 0x19e43fd889904ba 0x1438b84a70036) (w 0x1c4401d870f14e2 0x172c001816f0002 0x2ec011804b0002 0x1c2418b84b88003)) (q (w 0x1745d1816e8007 0x20c02d40058002 0x1572003c00102de 0x14bc00f838900c2) (w 0xba004c001001e 0x209c0df823b0276 0x2e000816f03aa 0x2c000804b00d9))))) (q (q (q (q (w 0x16ec3f585e10bf6 0x1740b7800500b2 0x1c42006c2150002 0x1c38f80030096) (w 0x854000805d02de 0x99c0244003801a 0x144c03684ad000f 0x12c000805d02de)) (q (w 0x34000801d0e12 0xe01d82150006 0xc7c0c3856f0239 0x2a006c00100fe) (w 0x16ec3f585e10bf6 0x1740b7800500b2 0x2a435240058002 0x17ec38388ab009e))) (q (q (w 0x1c7c413800d044a 0x174007852f0012 0x12c03680050e1e 0x260b780bb0002) (w 0x1141a682670d4d 0x6400b8641086a 0x2400e84a703aa 0x12c03680050e1e)) (q (w 0x2e0b780bb0002 0x2c38a800700ed 0x1c3c004801d094e 0x12c03681d5000a) (w 0xec000816f0176 0x230006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h59 h75 h91 h96 h97 h107 h108 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2533051 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1265 91),Z2359,Z3618⟩,⟨(R u1 Z423 1),Z1533,(R u115 Z2681 115),Z3852⟩,⟨(R u32 Z794 32),Z1881,(R u59 Z2916 59),(R Z3965 u79 79)⟩,⟨Z1057,Z2055,(R Z3229 u128 128),Z4097⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1329 82),Z2379,Z3670⟩,⟨Z628,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2750 u125 125),(R Z3895 u76 76)⟩,⟨(R u18 Z890 18),(R u34 Z1922 34),Z2972,Z3989⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3395,Z4129⟩⟩,⟨⟨Z287,(R u32 Z1412 32),(R Z2512 u51 51),Z3756⟩,⟨Z695,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793,(R Z3918 u76 76)⟩,⟨(R u115 Z950 115),Z1990,Z3017,Z4014⟩,⟨(R (R Z1155 u31 31) u55 55),Z2240,Z3488,Z4148⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R Z1496 u125 125),(R u115 Z2630 115),Z3803⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u98 Z1826 98),(R u127 (R u115 Z2849 115) 127),Z3942⟩,⟨(R u82 Z1007 82),Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4053⟩,⟨Z1212,Z2329,Z3540,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1288,Z2364,Z3633⟩,⟨Z462,Z1545,Z2691,Z3857⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1892,(R u59 Z2928 59),(R Z3972 u79 79)⟩,⟨Z1065,Z2060,Z3318,Z4105⟩⟩,⟨⟨(R u65 Z231 65),(R u91 Z1369 91),Z2453,Z3686⟩,⟨Z633,(R u34 (R u1 Z1669 1) 34),Z2756,Z3900⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z2992,Z3997⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3432,Z4133⟩⟩,⟨⟨Z307,(R u91 Z1429 91),(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨Z707,(R u107 Z1777 107),Z2800,(R Z3924 u76 76)⟩,⟨(R u18 Z971 18),(R Z2009 u111 111),(R u59 Z3073 59),Z4020⟩,⟨Z1180,Z2285,Z3495,Z4152⟩⟩,⟨⟨Z377,(R u32 Z1501 32),(R (R u115 Z2641 115) u123 123),Z3813⟩,⟨(R u32 Z780 32),(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z3949⟩,⟨(R u82 Z1011 82),Z2040,(R (R Z3198 u61 61) u64 64),Z4058⟩,⟨Z1224,Z2333,Z3560,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),Z2369,Z3641⟩,⟨Z585,(R Z1552 u96 96),(R (R Z2721 u55 55) u61 61),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1899 u97 97),Z2958,(R Z3977 u79 79)⟩,⟨Z1074,Z2083,Z3325,Z4110⟩⟩,⟨⟨(R u65 Z238 65),(R u91 (R u75 Z1375 75) 91),(R (R Z2460 u47 47) u64 64),Z3704⟩,⟨Z653,(R u34 Z1723 34),Z2776,Z3908⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z2998,Z4004⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),Z3452,Z4138⟩⟩,⟨⟨Z314,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3767⟩,⟨Z719,Z1799,Z2805,(R Z3931 u76 76)⟩,⟨(R u18 Z982 18),Z2014,(R u59 Z3080 59),Z4026⟩,⟨(R u32 Z1187 32),(R (R Z2302 u47 47) u61 61),Z3505,Z4161⟩⟩,⟨⟨Z399,Z1506,(R (R u115 Z2646 115) u123 123),Z3827⟩,⟨Z784,Z1854,(R Z2906 u128 128),Z3956⟩,⟨Z1037,Z2044,Z3220,Z4063⟩,⟨(R Z1232 u96 96),Z2342,Z3595,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u82 Z1316 82),Z2375,Z3661⟩,⟨Z619,(R u32 Z1620 32),Z2730,Z3877⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z2964 u123 123) u125 125),Z3981⟩,⟨(R u18 Z1082 18),Z2096,Z3337,Z4124⟩⟩,⟨⟨Z276,(R (R u91 Z1389 91) u123 123),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3738⟩,⟨(R (R Z666 u73 73) u79 79),(R u98 Z1737 98),Z2783,Z3914⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1982 u47 47) u55 55),Z3007,Z4010⟩,⟨Z1129,(R Z2166 u108 108),Z3463,Z4144⟩⟩,⟨⟨Z320,Z1479,(R u115 Z2621 115),Z3794⟩,⟨(R (R Z746 u11 11) u47 47),(R u34 Z1811 34),(R u127 Z2841 127),(R Z3937 u76 76)⟩,⟨(R u82 Z997 82),Z2020,(R Z3097 u64 64),Z4031⟩,⟨(R u32 Z1197 32),(R (R Z2325 u111 111) u125 125),Z3521,Z4165⟩⟩,⟨⟨Z403,(R u32 Z1515 32),(R Z2671 u51 51),Z3832⟩,⟨Z788,Z1874,(R Z2911 u128 128),Z3960⟩,⟨Z1048,Z2051,(R (R Z3225 u125 125) u128 128),Z4085⟩,⟨Z1242,Z2354,Z3613,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1268,Z2361,Z3619⟩,⟨(R u1 Z424 1),Z1534,(R u115 Z2682 115),Z3854⟩,⟨(R u32 Z796 32),Z1882,Z2922,(R Z3967 u79 79)⟩,⟨Z1059,Z2056,(R u127 Z3261 127),Z4099⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),Z2380,Z3680⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R Z2752 u125 125),Z3896⟩,⟨(R u18 Z891 18),(R u34 Z1924 34),Z2977,Z3991⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3397,Z4130⟩⟩,⟨⟨Z288,(R u32 Z1413 32),(R u115 Z2525 115),Z3758⟩,⟨Z700,Z1746,Z2794,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u115 (R u91 Z952 91) 115),(R Z2005 u111 111),(R u63 (R u59 Z3019 59) 63),Z4015⟩,⟨Z1157,Z2241,Z3489,Z4149⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),(R Z1497 u125 125),(R u115 Z2632 115),Z3806⟩,⟨Z777,(R u98 Z1828 98),(R u127 (R u115 Z2850 115) 127),Z3943⟩,⟨(R u82 Z1008 82),Z2029,(R (R Z3121 u108 108) u123 123),Z4055⟩,⟨Z1214,Z2330,Z3542,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R u18 Z1290 18),Z2365,Z3635⟩,⟨(R Z483 u2 2),Z1546,Z2693,Z3860⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1893,Z2932,(R Z3973 u79 79)⟩,⟨Z1069,Z2063,Z3319,Z4106⟩⟩,⟨⟨(R u65 Z232 65),(R u91 (R u75 Z1370 75) 91),(R (R Z2456 u47 47) u64 64),Z3688⟩,⟨Z634,(R u34 Z1714 34),Z2761,Z3902⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z2994,Z3998⟩,⟨(R u82 Z1113 82),(R u34 Z2135 34),Z3434,Z4134⟩⟩,⟨⟨Z308,(R (R Z1446 u76 76) u96 96),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z713,(R u115 Z1778 115),Z2801,(R Z3926 u76 76)⟩,⟨(R u18 Z972 18),(R Z2010 u111 111),(R u59 Z3074 59),Z4022⟩,⟨Z1181,(R (R Z2297 u47 47) u61 61),Z3496,Z4158⟩⟩,⟨⟨Z378,(R u32 Z1502 32),(R (R u115 Z2642 115) u123 123),Z3816⟩,⟨Z781,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64),Z3951⟩,⟨(R u82 Z1012 82),Z2041,(R (R Z3199 u61 61) u64 64),Z4060⟩,⟨Z1227,Z2338,Z3582,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1302 18),Z2370,Z3642⟩,⟨(R Z588 u11 11),(R u127 (R u91 Z1592 91) 127),(R (R Z2722 u55 55) u61 61),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z1076,(R Z2088 u43 43),Z3327,Z4111⟩⟩,⟨⟨(R u65 Z239 65),(R u91 (R u75 Z1379 75) 91),Z2476,Z3706⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),Z2778,Z3909⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3001,Z4007⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3458,Z4139⟩⟩,⟨⟨Z315,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z721,(R u34 Z1801 34),(R u127 Z2834 127),(R Z3933 u76 76)⟩,⟨(R u18 Z983 18),Z2016,(R u59 Z3081 59),Z4027⟩,⟨(R u32 Z1190 32),Z2307,Z3506,Z4162⟩⟩,⟨⟨Z400,Z1510,Z2647,Z3829⟩,⟨(R u32 Z785 32),Z1866,(R Z2907 u128 128),Z3957⟩,⟨Z1038,Z2045,Z3222,Z4064⟩,⟨(R Z1233 u96 96),Z2343,Z3596,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨Z194,(R u82 Z1319 82),Z2376,Z3663⟩,⟨Z620,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2733,Z3878⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z2965,Z3982⟩,⟨(R u18 Z1083 18),(R u107 Z2102 107),Z3339,Z4125⟩⟩,⟨⟨Z277,Z1394,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3739⟩,⟨(R (R Z667 u73 73) u79 79),(R u98 Z1739 98),Z2787,Z3915⟩,⟨Z917,(R (R Z1983 u47 47) u55 55),Z3013,Z4011⟩,⟨(R (R Z1151 u31 31) u55 55),(R u107 (R u75 Z2211 75) 107),Z3464,Z4145⟩⟩,⟨⟨Z329,Z1490,(R u115 Z2623 115),Z3799⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u34 Z1812 34),(R u127 (R u115 Z2843 115) 127),(R Z3938 u76 76)⟩,⟨(R u82 Z998 82),Z2021,Z3112,Z4032⟩,⟨(R u32 Z1200 32),(R (R Z2326 u111 111) u125 125),Z3525,Z4166⟩⟩,⟨⟨Z404,(R u32 Z1516 32),(R u115 Z2678 115),Z3848⟩,⟨(R u32 Z789 32),Z1875,Z2912,(R Z3961 u79 79)⟩,⟨Z1051,Z2052,(R (R Z3226 u125 125) u128 128),Z4088⟩,⟨Z1254,Z2356,Z3614,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u91 Z1274 91),Z2362,Z3620⟩,⟨(R u1 Z426 1),Z1535,(R u115 Z2683 115),Z3855⟩,⟨(R u32 Z797 32),Z1886,(R u59 Z2926 59),(R Z3969 u79 79)⟩,⟨Z1063,Z2057,(R (R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127) u128 128),Z4101⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),Z2435,Z3682⟩,⟨Z631,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z3897 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2978,Z3993⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3405,Z4131⟩⟩,⟨⟨Z289,(R Z1418 u27 27),(R Z2539 u97 97),Z3759⟩,⟨Z701,Z1753,Z2795,(R Z3921 u76 76)⟩,⟨(R u115 (R u91 Z961 91) 115),(R Z2006 u111 111),(R u59 (R (R (R Z3042 u27 27) u43 43) u51 51) 59),Z4016⟩,⟨Z1177,Z2242,Z3491,Z4150⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R Z1499 u125 125),(R u115 Z2633 115),Z3808⟩,⟨Z778,(R u98 Z1829 98),(R u127 Z2852 127),Z3945⟩,⟨(R u82 Z1009 82),Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4056⟩,⟨Z1215,Z2331,Z3543,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z1293 18),Z2367,Z3637⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R Z1547 u96 96),Z2699,Z3861⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1894,Z2946,(R Z3974 u79 79)⟩,⟨Z1070,Z2064,Z3321,Z4107⟩⟩,⟨⟨(R u65 Z233 65),(R u91 Z1372 91),(R (R Z2458 u47 47) u64 64),Z3697⟩,⟨Z639,(R u34 Z1719 34),Z2762,Z3904⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z2995,Z3999⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3437,Z4136⟩⟩,⟨⟨Z309,Z1447,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z717,(R u115 (R u107 Z1780 107) 115),Z2802,(R Z3928 u76 76)⟩,⟨(R u18 Z974 18),Z2011,(R u59 Z3075 59),Z4024⟩,⟨Z1182,(R (R Z2299 u47 47) u61 61),Z3498,Z4159⟩⟩,⟨⟨Z388,(R u32 Z1503 32),(R (R u115 Z2644 115) u123 123),Z3823⟩,⟨Z782,(R Z1850 u108 108),(R (R Z2884 u55 55) u64 64),Z3952⟩,⟨Z1023,Z2042,(R (R Z3200 u61 61) u64 64),Z4061⟩,⟨(R Z1229 u96 96),Z2339,Z3589,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u18 Z1303 18),Z2371,Z3644⟩,⟨(R Z590 u11 11),(R u127 Z1594 127),(R (R Z2724 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u97 97),(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u18 Z1077 18),(R u107 Z2091 107),Z3328,Z4112⟩⟩,⟨⟨Z244,(R u91 (R u75 Z1381 75) 91),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3733⟩,⟨Z664,(R u98 Z1735 98),Z2781,Z3911⟩,⟨(R u82 Z912 82),Z1958,Z3003,Z4008⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3460,Z4140⟩⟩,⟨⟨Z317,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z722,(R u34 Z1802 34),(R u127 (R u115 Z2837 115) 127),(R Z3935 u76 76)⟩,⟨(R u18 Z984 18),Z2017,Z3085,Z4029⟩,⟨(R u32 Z1191 32),(R (R Z2323 u111 111) u125 125),Z3517,Z4163⟩⟩,⟨⟨Z401,(R u32 Z1513 32),Z2664,Z3830⟩,⟨Z786,Z1867,(R Z2909 u128 128),Z3958⟩,⟨Z1043,Z2046,Z3223,Z4079⟩,⟨(R Z1234 u96 96),Z2344,Z3602,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u82 Z1323 82),Z2377,Z3665⟩,⟨Z621,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2747 u125 125),Z3879⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2966,Z3985⟩,⟨(R u18 Z1087 18),(R (R Z2115 u73 73) u97 97),Z3341,Z4126⟩⟩,⟨⟨Z281,(R u32 Z1406 32),(R (R Z2487 u108 108) u128 128),Z3741⟩,⟨Z671,(R u98 Z1740 98),Z2788,Z3916⟩,⟨(R (R Z941 u27 27) u51 51),(R (R Z1984 u47 47) u55 55),Z3015,Z4012⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3465,Z4146⟩⟩,⟨⟨Z330,Z1494,(R u115 Z2626 115),Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),(R u127 Z2846 127),(R Z3939 u76 76)⟩,⟨(R u82 Z999 82),Z2025,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4033⟩,⟨(R u32 Z1202 32),(R Z2327 u125 125),Z3536,Z4167⟩⟩,⟨⟨Z405,Z1525,(R u115 Z2679 115),Z3849⟩,⟨(R u32 Z791 32),Z1877,(R u59 Z2914 59),(R Z3962 u79 79)⟩,⟨Z1052,Z2053,(R (R Z3227 u125 125) u128 128),Z4093⟩,⟨(R Z1259 u27 27),Z2357,Z3615,(R Z1259 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1286 u73 73),Z2363,Z3632⟩,⟨(R Z429 u11 11),Z1536,Z2690,Z3856⟩,⟨Z818,Z1887,(R u59 Z2927 59),(R Z3971 u79 79)⟩,⟨Z1064,Z2059,Z3317,Z4104⟩⟩,⟨⟨(R u65 Z226 65),(R u91 Z1368 91),Z2450,Z3684⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2755,Z3899⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2989,Z3994⟩,⟨(R u82 Z1107 82),(R u34 Z2131 34),Z3417,Z4132⟩⟩,⟨⟨Z300,(R u91 Z1424 91),Z2541,Z3760⟩,⟨Z703,(R (R Z1770 u43 43) u51 51),Z2799,(R Z3922 u76 76)⟩,⟨Z970,(R Z2008 u111 111),Z3071,Z4018⟩,⟨Z1179,Z2276,Z3493,Z4151⟩⟩,⟨⟨Z353,Z1500,(R u115 Z2639 115),Z3809⟩,⟨Z779,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),Z3947⟩,⟨(R u82 Z1010 82),Z2039,Z3177,Z4057⟩,⟨Z1218,Z2332,Z3553,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u18 Z1297 18),Z2368,Z3639⟩,⟨Z581,(R Z1548 u96 96),Z2700,Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2948,(R Z3976 u79 79)⟩,⟨Z1072,Z2070,Z3323,Z4109⟩⟩,⟨⟨(R u65 Z237 65),(R u91 (R u75 Z1373 75) 91),(R (R Z2459 u47 47) u64 64),Z3703⟩,⟨Z652,(R u34 Z1720 34),Z2767,Z3906⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2997,Z4000⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),Z3445,Z4137⟩⟩,⟨⟨Z310,Z1455,(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z718,(R u115 (R u107 Z1789 107) 115),Z2804,(R Z3930 u76 76)⟩,⟨(R u18 Z981 18),Z2013,(R u59 Z3079 59),Z4025⟩,⟨(R u32 Z1184 32),(R (R Z2300 u47 47) u61 61),Z3500,Z4160⟩⟩,⟨⟨Z395,(R u32 Z1504 32),(R (R u115 Z2645 115) u123 123),Z3826⟩,⟨(R u32 Z783 32),Z1852,Z2897,Z3954⟩,⟨Z1032,Z2043,(R (R Z3201 u61 61) u64 64),Z4062⟩,⟨(R Z1230 u96 96),Z2341,Z3591,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨Z186,(R u18 Z1305 18),Z2374,Z3651⟩,⟨Z618,(R u127 (R u91 Z1597 91) 127),(R (R Z2726 u55 55) u61 61),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R u18 Z1081 18),(R u107 Z2093 107),Z3335,Z4113⟩⟩,⟨⟨Z275,(R u91 (R u75 Z1384 75) 91),(R (R Z2483 u108 108) u111 111),Z3735⟩,⟨(R (R Z665 u73 73) u79 79),(R u98 Z1736 98),Z2782,Z3913⟩,⟨(R u82 Z914 82),(R (R Z1979 u47 47) u55 55),Z3004,Z4009⟩,⟨Z1126,(R u98 Z2163 98),Z3462,Z4143⟩⟩,⟨⟨Z318,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨Z723,(R u34 Z1810 34),(R u127 Z2840 127),(R Z3936 u76 76)⟩,⟨(R u18 Z985 18),Z2019,Z3091,Z4030⟩,⟨Z1192,(R Z2324 u111 111),Z3519,Z4164⟩⟩,⟨⟨Z402,(R u32 Z1514 32),Z2665,Z3831⟩,⟨(R u32 Z787 32),Z1868,(R Z2910 u128 128),Z3959⟩,⟨Z1044,Z2047,(R (R Z3224 u125 125) u128 128),Z4083⟩,⟨Z1235,Z2345,Z3604,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2378,Z3668⟩,⟨Z622,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2748 u125 125),Z3881⟩,⟨(R u18 Z886 18),(R u34 Z1918 34),Z2971,Z3986⟩,⟨(R u18 Z1088 18),Z2117,Z3357,Z4128⟩⟩,⟨⟨Z282,(R u32 Z1411 32),Z2488,Z3745⟩,⟨Z694,(R u98 Z1742 98),Z2789,Z3917⟩,⟨(R u91 Z948 91),Z1985,Z3016,Z4013⟩,⟨(R (R Z1154 u31 31) u55 55),Z2236,Z3467,Z4147⟩⟩,⟨⟨Z342,(R Z1495 u125 125),(R u115 Z2627 115),Z3801⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 Z1814 34),(R u127 Z2847 127),(R Z3940 u79 79)⟩,⟨(R u82 Z1000 82),Z2026,(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨Z1211,(R (R Z2328 u111 111) u125 125),Z3538,Z1211⟩⟩,⟨⟨(R u1 Z415 1),Z1532,(R u115 Z2680 115),Z3850⟩,⟨(R u32 Z793 32),Z1880,(R u59 Z2915 59),(R Z3963 u79 79)⟩,⟨Z1053,Z2054,(R Z3228 u125 125),Z4095⟩,⟨(R u91 Z1262 91),Z2358,Z3617,(R u91 Z1262 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
