import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2076050 : Store4 := (node (node (node (node (node (lf 548871) (lf 4353710855362368127014) (lf 66528037642343) (lf 11677581358)) (node (lf 44532435656719) (lf 35738222010417) (lf 134706483716307) (lf 16644595832)) (node (lf 3394471143134332141588) (lf 44535523139655) (lf 139104597278908) (lf 3394471143134332141588)) (node (lf 129205167055019) (lf 103972048106303450790821912) (lf 85771570872336) (lf 129205167055019))) (node (node (lf 4765048839) (lf 35737953558553) (lf 4501501009324950503466) (lf 12214550582)) (node (lf 14161207443) (lf 598083) (lf 136355885498580) (lf 16107044950)) (node (lf 1237135) (lf 5436448785) (lf 1056893) (lf 1237135)) (node (lf 26941189349391) (lf 1810525) (lf 85772107743256) (lf 26941189349391))) (node (node (lf 1812062219) (lf 4501284810151336230938) (lf 16175177963) (lf 128655343566906)) (node (lf 10268893331) (lf 98531217821732469624815622) (lf 4722911483303528562776) (lf 128658296356966)) (node (lf 319523) (lf 1744981) (lf 3260709) (lf 319523)) (node (lf 35737416622121) (lf 50583441113120) (lf 136349643374616) (lf 35737416622121))) (node (node (lf 10537279629) (lf 68723839311931) (lf 7449927727) (lf 639043)) (node (lf 7969822186296669536392) (lf 1663051) (lf 8255332459) (lf 7969822186296669536392)) (node (lf 126455515504774) (lf 65426915254343) (lf 3293529) (lf 126455515504774)) (node (lf 63225878470707) (lf 893029) (lf 11677319203) (lf 63225878470707)))) (node (node (node (lf 1204359) (lf 101717107957927) (lf 108807751488355205353373736) (lf 126455514972206)) (node (lf 7674566190327676371080) (lf 4722659250934311682080) (lf 134156727763122) (lf 737358)) (node (lf 6936696433977169445004) (lf 44535523106831) (lf 1056887) (lf 6936696433977169445004)) (node (lf 1548459) (lf 119311240331416) (lf 9664200720) (lf 1548459))) (node (node (lf 10134610055) (lf 35737953542169) (lf 129207851638955) (lf 131953610063926)) (node (lf 7748434236364146507923) (lf 1679555) (lf 8121147495) (lf 827482)) (node (lf 2214830105) (lf 132505178546321) (lf 8658034753) (lf 2214830105)) (node (lf 4058562945784431853582) (lf 6241869853) (lf 102264782405656) (lf 4058562945784431853582))) (node (node (lf 9597722763) (lf 103916399648923) (lf 139104396091597) (lf 138550948364346)) (node (lf 100615582834823) (lf 7047028807) (lf 136905641238745) (lf 138553901154406)) (node (lf 1368103) (lf 7852499029) (lf 3211559) (lf 1368103)) (node (lf 35737416572945) (lf 576511335744536608) (lf 102265050841116) (lf 35737416572945))) (node (node (lf 43431850270727) (lf 11658900734477227950108) (lf 132507057856721) (lf 737347)) (node (lf 50031738724379) (lf 129206375243915) (lf 8255266875) (lf 50031738724379)) (node (lf 1400875) (lf 531473140380385302) (lf 3342691) (lf 1400875)) (node (lf 133603213598867) (lf 4353927054535982596134) (lf 639011) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 101167352135846) (lf 136905372803273) (lf 136351119769646)) (node (lf 1812127763) (lf 581699) (lf 112434528969722038816768052) (lf 16107044942)) (node (lf 8117414155484147122316) (lf 495439394686681102) (lf 1007727) (lf 8117414155484147122316)) (node (lf 1450125) (lf 67626206978131) (lf 9664380944) (lf 1450125))) (node (node (lf 13355901063) (lf 66524816023577) (lf 129758144315562) (lf 12482773050)) (node (lf 116558702747794) (lf 1745101) (lf 7986896983) (lf 16241279066)) (node (lf 35736342700049) (lf 50033618231379) (lf 3162371) (lf 35736342700049)) (node (lf 97318524510351) (lf 8389369885) (lf 10201186328) (lf 97318524510351))) (node (node (lf 13624270987) (lf 103366643826858) (lf 7584211051) (lf 704576)) (node (lf 48932092846101) (lf 15638012103) (lf 136905574121688) (lf 138554169589866)) (node (lf 56628540203047) (lf 16443416787) (lf 3178821) (lf 56628540203047)) (node (lf 16174686383) (lf 106994141352965631956762658) (lf 10469687324) (lf 16174686383))) (node (node (lf 9731956875) (lf 16980091037) (lf 132506990543024) (lf 15436636262)) (node (lf 10537361547) (lf 7315497035) (lf 4722929499901061333084) (lf 10537361547)) (node (lf 10994736874783047434250) (lf 5973401673) (lf 3342701) (lf 10994736874783047434250)) (node (lf 133053390676114) (lf 128108608643239) (lf 16107044899) (lf 133053390676114)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 1925227) (lf 12214362166)) (node (lf 12013707411) (lf 1630403) (lf 136905641320661) (lf 737366)) (node (lf 1319063) (lf 7583965263) (lf 909375) (lf 1319063)) (node (lf 1941645) (lf 414381199000682522) (lf 131951059927056) (lf 1941645))) (node (node (lf 110511187435657) (lf 16644513944) (lf 68726792478797) (lf 12482953274)) (node (lf 47832447000599) (lf 56630687948871) (lf 7986667575) (lf 16107044965)) (node (lf 10805813401) (lf 63228026183699) (lf 3350935) (lf 10805813401)) (node (lf 96768768688270) (lf 121510263619740) (lf 126454038577176) (lf 96768768688270))) (node (node (lf 7453250302387237781643) (lf 102816283967642) (lf 7449960551) (lf 16107044928)) (node (lf 119307817394325) (lf 14027399305) (lf 8389615731) (lf 136355683172466)) (node (lf 127005875364007) (lf 16443482325) (lf 3342661) (lf 127005875364007)) (node (lf 1466419) (lf 133056343859394) (lf 131951865233436) (lf 1466419))) (node (node (lf 11745239183) (lf 4362592303) (lf 4501537042520553046098) (lf 16107724912)) (node (lf 12550627475) (lf 15906480331) (lf 139104664527037) (lf 12550627475)) (node (lf 12550758539) (lf 8120901717) (lf 3342709) (lf 12550758539)) (node (lf 1499191) (lf 127558852821158) (lf 102266258800686) (lf 1499191))))) (node (node (node (node (lf 548875) (lf 4353710855362368126998) (lf 62129454243913) (lf 11677646894)) (node (lf 2951695242168969052168) (lf 35738221944865) (lf 134706483716275) (lf 16912449603)) (node (lf 121506572230805) (lf 61028331806795) (lf 139104060407996) (lf 121506572230805)) (node (lf 129204361715851) (lf 136903762026649) (lf 95667175669776) (lf 129204361715851))) (node (node (lf 9597689991) (lf 66524816023607) (lf 4501501008774590709802) (lf 12214640694)) (node (lf 12013756563) (lf 630851) (lf 138554908754132) (lf 16241279062)) (node (lf 87971266216078) (lf 5436416017) (lf 8658067521) (lf 87971266216078)) (node (lf 61026184060971) (lf 6241869909) (lf 10200834072) (lf 61026184060971))) (node (node (lf 2885804043) (lf 4501284810151336165402) (lf 139104127639757) (lf 131953878499386)) (node (lf 100615582834835) (lf 109964519030918) (lf 4722911483303528562744) (lf 131956831289446)) (node (lf 352291) (lf 6241820755) (lf 3309861) (lf 352291)) (node (lf 35737416622097) (lf 70374918914080) (lf 138548666662936) (lf 35737416622097))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 7449731119) (lf 1597518)) (node (lf 7969822190145161576584) (lf 50033081294923) (lf 8255332443) (lf 7969822190145161576584)) (node (lf 126456052375686) (lf 65426781003847) (lf 3318163) (lf 126456052375686)) (node (lf 102816619585683) (lf 958565) (lf 12482723875) (lf 102816619585683)))) (node (node (node (lf 1597575) (lf 101717107957911) (lf 136905372803303) (lf 128654538260526)) (node (lf 7674638256168252850316) (lf 4722659250934043246624) (lf 133605831098546) (lf 827470)) (node (lf 8117288054694580748428) (lf 495439944778072134) (lf 1056879) (lf 8117288054694580748428)) (node (lf 1400973) (lf 136354006204568) (lf 9664225296) (lf 1400973))) (node (node (lf 11208351879) (lf 66524816023605) (lf 129758144512202) (lf 133053121708086)) (node (lf 86321931657363) (lf 1745091) (lf 8121147479) (lf 15435874394)) (node (lf 35736342732817) (lf 131955422757064) (lf 1056881) (lf 35736342732817)) (node (lf 4058562945784431820814) (lf 68725718605853) (lf 10201071640) (lf 4058562945784431820814))) (node (node (lf 10403029131) (lf 103916399583387) (lf 16980517101) (lf 548928)) (node (lf 12282159251) (lf 5973352521) (lf 136905641238713) (lf 131957099724906)) (node (lf 30239724216359) (lf 7852433429) (lf 3162411) (lf 30239724216359)) (node (lf 62126769446953) (lf 1859683) (lf 10469507100) (lf 62126769446953))) (node (node (lf 43433863553039) (lf 12685107357) (lf 132506789224625) (lf 1597530)) (node (lf 50031738707987) (lf 128656552321218) (lf 8255135803) (lf 50031738707987)) (node (lf 32438747488267) (lf 531472590289027094) (lf 3211625) (lf 32438747488267)) (node (lf 102266796662930) (lf 4353927054535982366758) (lf 704547) (lf 102266796662930)))) (node (node (node (lf 106662426919046) (lf 101167352135830) (lf 131957033582792) (lf 138550143057966)) (node (lf 5570224147) (lf 614467) (lf 112434676543674628493180980) (lf 16241279054)) (node (lf 8117414157133615890572) (lf 1712209) (lf 1007679) (lf 8117414157133615890572)) (node (lf 1941681) (lf 51133398278171) (lf 9664413712) (lf 1941681))) (node (node (lf 13356032135) (lf 136901614297241) (lf 129207784521898) (lf 12482797626)) (node (lf 1237015) (lf 116561924391106) (lf 7986896951) (lf 16643981402)) (node (lf 2214797329) (lf 63228026200147) (lf 3187075) (lf 2214797329)) (node (lf 97318524477583) (lf 139103053717661) (lf 10201251864) (lf 97318524477583))) (node (node (lf 11476885643) (lf 103366643826842) (lf 7584211047) (lf 737344)) (node (lf 48932092846089) (lf 13490512009) (lf 136905574121656) (lf 133057014022256)) (node (lf 88858040197222780681601030) (lf 14832836821) (lf 3195205) (lf 88858040197222780681601030)) (node (lf 132503030849681) (lf 106994141370980030466244642) (lf 10469720092) (lf 132503030849681))) (node (node (lf 96216999387275) (lf 138551150198940) (lf 132506722107568) (lf 15704342595)) (node (lf 12550643867) (lf 7315529805) (lf 4722929499901061201980) (lf 12550643867)) (node (lf 12550791339) (lf 8120901719) (lf 3285391) (lf 12550791339)) (node (lf 7852171315) (lf 128108608413863) (lf 16643981347) (lf 7852171315)))) (node (node (node (lf 4764852231) (lf 35737953558581) (lf 67627146371115) (lf 13087719478)) (node (lf 14161191059) (lf 1663171) (lf 139104664576213) (lf 827478)) (node (lf 1319055) (lf 5436465169) (lf 576527830432464958) (lf 1319055)) (node (lf 1062952877965000844) (lf 549489738181656602) (lf 133050571571216) (lf 1062952877965000844))) (node (node (lf 109960827576454) (lf 1531963) (lf 13429788193594314358860) (lf 12482986042)) (node (lf 47832446984211) (lf 47834057990151) (lf 2039929) (lf 16241279077)) (node (lf 10805813393) (lf 102158438020455122562727954) (lf 3293463) (lf 10805813393)) (node (lf 96768768655502) (lf 6241853473) (lf 128653061865496) (lf 96768768655502))) (node (node (lf 86321394720907) (lf 1548349) (lf 7449960527) (lf 16241279040)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 8389615723) (lf 138554706460786)) (node (lf 127005338427527) (lf 14832803989) (lf 3162439) (lf 127005338427527)) (node (lf 32439284441139) (lf 133056612294850) (lf 133051376877596) (lf 32439284441139))) (node (node (lf 11745222795) (lf 4228341815) (lf 4501537042520553046066) (lf 16241279043)) (node (lf 12550627467) (lf 14832771277) (lf 139104664395965) (lf 12550627467)) (node (lf 15772115115) (lf 5973385241) (lf 3187075) (lf 15772115115)) (node (lf 31339772796967) (lf 127558852591782) (lf 11677466670) (lf 31339772796967))))) (node (node (node (node (lf 9518817198302440800262) (lf 4353710855362368028694) (lf 62129454243881) (lf 11677679662)) (node (lf 114908697059465) (lf 4722659250934311747632) (lf 134156727894226) (lf 16913031292)) (node (lf 121506572230797) (lf 44535523139599) (lf 1139544861982818492) (lf 121506572230797)) (node (lf 129205167022219) (lf 136903761928345) (lf 100065222246416) (lf 129205167022219))) (node (node (lf 11208302727) (lf 31339772715033) (lf 130307900334283) (lf 126456051843126)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 138555110105300) (lf 16643981398)) (node (lf 1318945) (lf 7583965201) (lf 8658034801) (lf 1318945)) (node (lf 61026184060967) (lf 6241869901) (lf 95667712540696) (lf 61026184060967))) (node (node (lf 5033287691) (lf 4501284809600976371738) (lf 16980484331) (lf 133053390143546)) (node (lf 10268893319) (lf 1646665) (lf 4722911483303528431672) (lf 133056342933606)) (node (lf 811043) (lf 7852433491) (lf 3326245) (lf 811043)) (node (lf 62126769446959) (lf 70374918848544) (lf 95667980976156) (lf 62126769446959))) (node (node (lf 1171471) (lf 68723839311925) (lf 1974385) (lf 704579)) (node (lf 7969822190145161560200) (lf 58829979639883) (lf 8255332411) (lf 7969822190145161560200)) (node (lf 7046766631) (lf 531473140380483654) (lf 3162467) (lf 7046766631)) (node (lf 133603213631667) (lf 1892455) (lf 524323) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 101717107859607) (lf 132506789404873) (lf 131953073193006)) (node (lf 7674638256168252850312) (lf 4722659249834531618848) (lf 2007157) (lf 15435874382)) (node (lf 8117414157133615939732) (lf 495439944778072078) (lf 1056831) (lf 8117414157133615939732)) (node (lf 1941675) (lf 136354006106264) (lf 13087408144) (lf 1941675))) (node (node (lf 13355835527) (lf 35737953443865) (lf 129758144512170) (lf 136351656640566)) (node (lf 117108525703317) (lf 1679561) (lf 8121147447) (lf 15704342618)) (node (lf 2214830097) (lf 114912656949392) (lf 8657969217) (lf 2214830097)) (node (lf 4058562945234340462606) (lf 8389369941) (lf 10201096216) (lf 4058562945234340462606))) (node (node (lf 10403045515) (lf 102816351084699) (lf 16175177933) (lf 1597504)) (node (lf 12282159239) (lf 14027399367) (lf 136905641107641) (lf 133056611369066)) (node (lf 56628003282983) (lf 14564368595) (lf 3277117) (lf 56628003282983)) (node (lf 62126769446929) (lf 63229100089443) (lf 13087506460) (lf 62126769446929))) (node (node (lf 43433863536651) (lf 16980091067) (lf 132506990739664) (lf 827459)) (node (lf 50031738707979) (lf 112163810721930) (lf 2072701) (lf 50031738707979)) (node (lf 58827831894059) (lf 1777753) (lf 3309929) (lf 58827831894059)) (node (lf 133053390700723) (lf 4353927053985891008550) (lf 737315) (lf 133053390700723)))) (node (node (node (lf 1105927) (lf 101167352037526) (lf 136355080093896) (lf 102266795671606)) (node (lf 10134659219) (lf 680003) (lf 112434676557187076642734132) (lf 16643981390)) (node (lf 1319067) (lf 5436465229) (lf 974959) (lf 1319067)) (node (lf 1548429) (lf 50033349713947) (lf 126453501706256) (lf 1548429))) (node (node (lf 1122313) (lf 12416630936) (lf 1941613) (lf 13087752250)) (node (lf 47830433718291) (lf 1630279) (lf 7986798679) (lf 16912449626)) (node (lf 4362346521) (lf 63228026216531) (lf 3293443) (lf 4362346521)) (node (lf 96218744414351) (lf 139103053652125) (lf 10201284632) (lf 96218744414351))) (node (node (lf 13624369291) (lf 103366643761306) (lf 7584211023) (lf 15435874368)) (node (lf 84122774184073) (lf 14564335817) (lf 136905573990584) (lf 136355548954736)) (node (lf 88859811120682653817520134) (lf 16443449557) (lf 3260741) (lf 88859811120682653817520134)) (node (lf 16174686353) (lf 133606435250403) (lf 126454307012636) (lf 16174686353))) (node (node (lf 9731956871) (lf 4362592315) (lf 1085497268139327664) (lf 15705071722)) (node (lf 102814874558611) (lf 14027432139) (lf 4722929499900524331068) (lf 102814874558611)) (node (lf 11745452171) (lf 5973401625) (lf 3277173) (lf 11745452171)) (node (lf 7852204085) (lf 127008828350631) (lf 16912449571) (lf 7852204085)))) (node (node (node (lf 2617434119) (lf 31339772813337) (lf 4501501009324950700106) (lf 12214452278)) (node (lf 10403111059) (lf 1728707) (lf 139104933028053) (lf 15435874390)) (node (lf 1269911) (lf 62127843434513) (lf 8658067577) (lf 1269911)) (node (lf 1433647) (lf 549489738181591066) (lf 136349106503696) (lf 1433647))) (node (node (lf 109961364447366) (lf 33539064422427) (lf 139104396091627) (lf 12483076154)) (node (lf 47832446984199) (lf 56630151012359) (lf 66528440393785) (lf 16643981413)) (node (lf 10805780625) (lf 133055135768770) (lf 3178789) (lf 10805780625)) (node (lf 96218677297294) (lf 5973352481) (lf 131951596797976) (lf 96218677297294))) (node (node (lf 9731940491) (lf 35738222026805) (lf 7449960495) (lf 16643981376)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 8389615707) (lf 138555109113976)) (node (lf 127005875298439) (lf 16443416725) (lf 3211591) (lf 127005875298439)) (node (lf 63225878454323) (lf 827491) (lf 136349911810076) (lf 63225878454323))) (node (node (lf 11745222791) (lf 4228341807) (lf 4501537042520552914994) (lf 16241942642)) (node (lf 837755303000948874) (lf 15906513101) (lf 139104597410012) (lf 837755303000948874)) (node (lf 15771984011) (lf 5973286937) (lf 3219847) (lf 15771984011)) (node (lf 30239992635415) (lf 127008761233574) (lf 11677491246) (lf 30239992635415))))) (node (node (node (node (lf 1138823) (lf 4353710854812276670486) (lf 108807456308923179341512744) (lf 11677769774)) (node (lf 6493974569610265067656) (lf 4722659250934311747616) (lf 134156727894194) (lf 704590)) (node (lf 121508719763613) (lf 61028331806791) (lf 1056891) (lf 121508719763613)) (node (lf 1450155) (lf 136354006204616) (lf 102264245534736) (lf 1450155))) (node (node (lf 13355786375) (lf 66524279136281) (lf 130307900334251) (lf 128655075131446)) (node (lf 14161436819) (lf 1646787) (lf 8121147507) (lf 16912449622)) (node (lf 35736342732825) (lf 132505178579089) (lf 1056889) (lf 35736342732825)) (node (lf 4058562945784431853606) (lf 8389369947) (lf 100065759117336) (lf 4058562945784431853606))) (node (node (lf 2885902347) (lf 103916399648939) (lf 15906726093) (lf 136351925076026)) (node (lf 12282175639) (lf 5436416071) (lf 4722911483302723125304) (lf 136354877866086)) (node (lf 1315106070263562274) (lf 7852466261) (lf 3162407) (lf 1315106070263562274)) (node (lf 62125695688721) (lf 70374650413088) (lf 100066027552796) (lf 62125695688721))) (node (node (lf 43431850270731) (lf 68723839311901) (lf 62129856716849) (lf 1597526)) (node (lf 1269787) (lf 50033081278475) (lf 8255266907) (lf 1269787)) (node (lf 7046897705) (lf 531473140380483606) (lf 3309923) (lf 7046897705)) (node (lf 133602945163411) (lf 4353927054535982596166) (lf 548899) (lf 133602945163411)))) (node (node (node (lf 1597579) (lf 100617327796375) (lf 136904835915977) (lf 133052584837166)) (node (lf 1204243) (lf 1597507) (lf 68727597867123) (lf 15704342606)) (node (lf 8117414157133615939724) (lf 495439944778039310) (lf 1007735) (lf 8117414157133615939724)) (node (lf 1548465) (lf 51133398278219) (lf 9664315408) (lf 1548465))) (node (node (lf 11208417415) (lf 66524816023593) (lf 1062978719843958954) (lf 138550679928886)) (node (lf 116558434312338) (lf 1745097) (lf 7986896999) (lf 16107044954)) (node (lf 4362346525) (lf 1728595) (lf 1056833) (lf 4362346525)) (node (lf 97318524510375) (lf 8389369933) (lf 13087473688) (lf 97318524510375))) (node (node (lf 11476787339) (lf 846779546229620890) (lf 16980484301) (lf 639040)) (node (lf 1253401) (lf 14564270279) (lf 136904835801273) (lf 136355146301546)) (node (lf 30239724199943) (lf 14832804051) (lf 3350935) (lf 30239724199943)) (node (lf 11879702673) (lf 106993846205060452603936802) (lf 10469621788) (lf 11879702673))) (node (node (lf 43433863536647) (lf 139100906021021) (lf 132506990739632) (lf 15435874371)) (node (lf 10537361555) (lf 1679437) (lf 68727732084797) (lf 10537361555)) (node (lf 58827026554891) (lf 5973401685) (lf 3342697) (lf 58827026554891)) (node (lf 133053122240658) (lf 128108608643271) (lf 15704342563) (lf 133053122240658)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 136355549880520) (lf 12214337590)) (node (lf 10403094675) (lf 811075) (lf 139104933028083) (lf 16912449614)) (node (lf 10805764239) (lf 5436465225) (lf 974911) (lf 10805764239)) (node (lf 1941693) (lf 549489738181656650) (lf 128652524994576) (lf 1941693))) (node (node (lf 84122371432583) (lf 16644513974) (lf 68727060930667) (lf 12482887738)) (node (lf 47830433718279) (lf 47834058006599) (lf 7986798647) (lf 15704342629)) (node (lf 4362346513) (lf 50033618214931) (lf 3326211) (lf 4362346513)) (node (lf 96768768688294) (lf 138553297895628) (lf 10201374744) (lf 96768768688294))) (node (node (lf 13624500363) (lf 846779546229620890) (lf 7584210991) (lf 15704342592)) (node (lf 101715094462601) (lf 15638077641) (lf 136904768684216) (lf 138554572243056)) (node (lf 100617059360903) (lf 14564368533) (lf 3293509) (lf 100617059360903)) (node (lf 131953275027600) (lf 128658297348290) (lf 128653330300956) (lf 131953275027600))) (node (node (lf 96216999387271) (lf 4362592311) (lf 1990771) (lf 16107044931)) (node (lf 102814874558603) (lf 14832738507) (lf 139104664527069) (lf 102814874558603)) (node (lf 15772016811) (lf 66526426882073) (lf 3309941) (lf 15772016811)) (node (lf 7852236853) (lf 127558852821190) (lf 100067235512366) (lf 7852236853)))) (node (node (node (lf 4764917767) (lf 35737953558569) (lf 4501501009324950700074) (lf 12214517814)) (node (lf 12013723795) (lf 1859779) (lf 138555110105330) (lf 15704342614)) (node (lf 1269903) (lf 7583965261) (lf 8658067569) (lf 1269903)) (node (lf 26941189349415) (lf 549489187821797402) (lf 138548129792016) (lf 26941189349415))) (node (node (lf 1138699) (lf 4501284810151336230954) (lf 132507057873101) (lf 126456320278586)) (node (lf 10256777027746147745798) (lf 98531217785703672605851654) (lf 66528440164409) (lf 16912449637)) (node (lf 88521156264080) (lf 116562394103954) (lf 3195173) (lf 88521156264080)) (node (lf 1450033) (lf 70374918914128) (lf 133051108442136) (lf 1450033))) (node (node (lf 10537246859) (lf 35738222026781) (lf 7449927759) (lf 16912449600)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 8389615675) (lf 7969822190145161576596)) (node (lf 100067236438150) (lf 48934106587207) (lf 3342675) (lf 100067236438150)) (node (lf 32439284424723) (lf 860261) (lf 138548935098396) (lf 32439284424723))) (node (node (lf 1187857) (lf 4228309039) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 1286173) (lf 15906611405) (lf 139104597409980) (lf 1286173)) (node (lf 102816082649227) (lf 8120901657) (lf 83572547584016) (lf 102816082649227)) (node (lf 65424633258023) (lf 1908841) (lf 13087653934) (lf 65424633258023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71e0e381cd0bf5 0x71c2c181c50b11 0x1b7e22a830a838f 0x115434646e18632) (w 0xb5415946e388a6 0x1b9e25483e68dcb 0x1ba636184570c11 0x1ba422984610c19)) (q (w 0x1bae0e1828a8dd3 0xfda376c15107d9 0x12a426046ef87aa 0x9dc2fb46f18802) (w 0x13ac28d46f384f2 0x1b0c19285948deb 0x9dc11182008def 0x1bee0a483e88df3))) (q (q (w 0x1bf614d829f0855 0xf1a37fc2f50dc9 0x6040de4701826e 0x1c160a881a68e07) (w 0x852383c1e50425 0x69a384c0c902ae 0x714145470b82d2 0x1abc1d485d88e1b)) (q (w 0x1c4612f85d88e1f 0x85a389c0b30425 0xf1a38ac3ed0292 0x1c6619287178266) (w 0x18ea38dc27d0bf5 0x185238ec4e709d2 0x1a7238fc27504ee 0x1a92390c4a90956)))) (q (q (q (w 0x1c8e39086c7096a 0x1c9630884ab0c05 0x1c9e25584b90c59 0x1c9c35284ad0c3d) (w 0x1cae0b681a88e53 0x1cb613c82750bf1 0x1742397c373078d 0x1a642d983a90272)) (q (w 0xf1c1e2837306fe 0x7a40094731824a 0x1cd613082848e67 0x131a39bc0250079) (w 0x14421847398802 0x63427f473b8372 0x984143473d8312 0x1d0621e846c8e7f))) (q (q (w 0x18c23a1c4970911 0x4a3a2c65f04de 0x1ec00947478cce 0xa223a4c5f70c36) (w 0x1374324474b84ea 0x14bc329474d8c76 0x1d4633580128e9f 0x4a3a9c6850025)) (q (w 0x18d400947558c9a 0xa9429c85588eaf 0x5640db47598a8a 0x1d760ec82408eb7) (w 0x1d7e35384ab0db9 0x1d8632884b90c2d 0x1a923b1c61b0025 0x1d96328861f0446))))) (q (q (q (q (w 0x85a3b3c4b90c5d 0xdcc316476982b2 0x8cc109476b8c3e 0x1dbe26c84f28edb) (w 0x191a3b8c5510549 0x15123b9c6390956 0x6f229cc1470a72 0x8240098545809a)) (q (w 0x5cc12a82510146 0x1dde24b84d48eeb 0x1de6129805304a1 0x1d423bdc07b0c01) (w 0x17ea3bec0fb01f2 0x9dc30e477f84fe 0x129c32d47818c9e 0x12b432e47838cba))) (q (q (w 0x12c432d47858c2e 0x125c24347878ca2 0x1e2e1ea842c8f13 0x1e36364840b0dad) (w 0x13423c7c3350735 0x102c34e4791892e 0x112423847938d42 0x14bc293865c8f2b)) (q (w 0x1824205860c8f2f 0x190427586ac8f33 0x114c33c471d8e3a 0x5640de479b8ce2) (w 0x98412f85de8f3b 0x1e8626c851a8f3f 0x1e8e2fd84630c9d 0x1e9614c829f07f9)))) (q (q (q (w 0x15160bf854504a9 0x2c23d3c5ff0025 0x40e04b835b0206 0x1ea6343845f0d39) (w 0x10523d5c6630025 0x1eb6238846f05ae 0x1ebe25a84af0d45 0x30c3d8c1e30425)) (q (w 0xb5416d84728f67 0x15421883da8f6b 0xdcc30847b7801e 0x65c21847b98c06) (w 0x123c26247bb8312 0x1efe13382868f7b 0x3f23e0c1e10481 0x4dc37547c38012))) (q (q (w 0x1f1e0ec847a8f8b 0x14f43e4c57b0a61 0x5bc3e5c147000a 0x1f361ab80b082df) (w 0x36c06f82dd0075 0x1f3e133828885bb 0x14c629985310009 0xa1a299c43709e9)) (q (w 0x6fc14447d18eca 0x1f5612d82868fa7 0xa2a3ebc1490409 0x88c2e047d9837e) (w 0xf3421147db8442 0x191c0b686108fbb 0x17dc11185fa8fbf 0x14c02a84328fc3)))))) (q (q (q (q (q (w 0x11c416b832c8fc7 0x14421947e588de 0x5440d547e7809e 0x1fae111828a8fd3) (w 0xa1a3f6c43d0859 0x78410047ef84be 0x1fce21e84fc8fe3 0x14023fac0650351)) (q (w 0x6e23fbc3a1091a 0x11b23fcc189031e 0xc941e447fb881a 0x1ff612d82888793) (w 0x140a3ffc43508d9 0x2e4101480186b2 0x201624786969007 0x201e30681c30b31))) (q (q (w 0x201a404c19d038a 0x89c32e4807838e 0x203605982069017 0x130a407c2630b95) (w 0xd4c15948118802 0x205620a846c9027 0x134240bc34f0565 0x76412248198946)) (q (w 0x78423e481b842e 0x207e20984d0903b 0x1072410c1830379 0x58410b48238796) (w 0x209e2d78012904b 0x1224414c48d0989 0x143e485509057 0x77c3e54551854a)))) (q (q (q (w 0x13ec25247c983b6 0x1f2e0f2821689f7 0x51a416c1e504b1 0x123427947598eb2) (w 0x20c61aa84fc905f 0x20ce34c80e90ba1 0x20d6290852f0cbd 0xf1a41bc2cf0585)) (q (w 0xd642424839864a 0x20f612f874a9077 0x141c41fc3750785 0x210e28086129083) (w 0x1aba422c4eb0d5d 0x794245484789ce 0x212e253851a9093 0x1e3a426c5210a35))) (q (q (w 0xb9c2a8484f89d6 0xb341fd42e785c6 0x65c27e485185ae 0x1efe29187be90a7) (w 0x146a42ac529050d 0x216637988578a5a 0x187a42dc48d0981 0xc3242ec621066a)) (q (w 0x107242fc4550632 0x218626d8451086e 0x1542431c40b08e5 0x11b22a8c3370662) (w 0x108a432c4730326 0x5d4009486785ca 0xaca435c15b10d3 0x21b63da846f089a))))) (q (q (q (q (w 0x21be200837f098d 0x21c626e83a70739 0x146a439c4630a35 0x111425248758952) (w 0x57c10484d710ef 0xcfc1fc84850916 0xb0c41b82af05a2 0x105a43cc3d5085a)) (q (w 0x21f624c887b8882 0xd3410484d510f5 0xacc43e8485090e 0x21fe2ff833e90f7) (w 0x103c43f88770909 0xff40af887b055e 0x21de1ea85ff07ee 0x21ee1d384dd09e1))) (q (q (w 0x10b4174887910ed 0x341ea85ff0866 0x122c0c281ea85d3 0x21de00683d505d2) (w 0xc6443cc4410c19 0x220605c836890ff 0x4f409148838b4a 0xda2443c071110b)) (q (w 0xddc44048898166 0x169430182b91117 0x17dc25688770c12 0x223e18d830c911b) (w 0xc6c1e381370bf5 0x1ee444488870b06 0x182444686030572 0x12b425d860110ee)))) (q (q (q (w 0x10f4309488d8bee 0x224e220881e9123 0x22562fb84b706d1 0x22541c180b90b49) (w 0x224c1b686030572 0x182444ac5f70932 0x2246448860c912f 0x223444cc5250a3a)) (q (w 0x21dc30088970c22 0x14ac2908890911b 0xdb41c188829123 0x182425b84991126) (w 0xea41e148838bee 0x3c430285c51137 0x171409785fa913b 0x1ee444e80f1113f))) (q (q (w 0x228626e8612913b 0x180c15c88831139 0x21dc3048601111a 0x226444a86109107) (w 0x21dc30486011106 0x220e0c2882c90ef 0xf0a174c17d05d1 0x1cb42fd488d874e)) (q (w 0x117c25a851b112b 0x181444cc5f909d6 0x220c30186091147 0x220e43b82e90c02) (w 0x1802452c31b078d 0x226630286031132 0x126424481e51145 0x180444e82e90c12))))))) (q (q (q (q (q (q (w 0x224443b86031106 0x21de15c836885d3 0xe0c2d280b90c02 0x224c25c860906da) (w 0x1264242860307aa 0x122c21382589107 0x1bd4302489d8e66 0x17e413d860108be)) (q (w 0x184425685ff113a 0xe9c278489d8c12 0x229e1d883c29147 0x126c309887b0c09) (w 0x28c43dc489091a 0xba40098435113a 0x10ca441c8830bfe 0x79c43d489d831a))) (q (q (w 0xf5444888830bee 0xba40098435113a 0x117c28d487b8bfe 0xba4176887a9107) (w 0x1712174c2b10bfe 0xe9c1d4861304de 0x210e1d3884310f7 0x225c24481e51131)) (q (w 0x225e30484990c02 0x123424d88a30c25 0x227624d88a11133 0x942421c3a11085) (w 0x21240f284270f76 0x15662ac82a49143 0x12a41f3840110f1 0x13ac44c84850796)))) (q (q (q (w 0x10d430288a10bf2 0x180430182b908be 0x21fc1df48798bee 0x7ac21a889d1086) (w 0x10d4302889d0912 0x21e40fc86010012 0xba444b86110f72 0x17fc17648438c12)) (q (w 0x1c42182b110f3 0xcc1fc484385d2 0x121443e83f710ff 0x2244421487d87aa) (w 0x1832174c2e910fa 0x100437346f18de2 0x210e30686e90dcf 0x182206bc0d7010d))) (q (q (w 0x4d414348439086 0xf12448c26110fb 0xe9c1df48978626 0x227626e851a9133) (w 0x1cca450c40107cd 0xf2c42148a3830a 0x1bc637886089153 0x902455c2b90615)) (q (w 0xf0a131c26301d2 0xc4c1df48ad826a 0x22c611984d4915f 0xe72459c12f0785) (w 0xbc0b048b58756 0xefa45bc2110426 0x111c15948b98632 0x8fa174c5ff05d2))))) (q (q (q (q (w 0xae41b248bb84c2 0x22fe1708396917b 0x230630484b50c05 0x230e3dc88bd0c01) (w 0xacc1a68351103e 0xcbc2ff8603088e 0x2316460860905d2 0x17ec463c3751159)) (q (w 0xd3444948c98b4a 0x231421f82b306a2 0xcbc46182e90bfe 0x18241748603096a) (w 0x230e3dc83c29127 0x1802462c45f0c01 0xb8421948cb9172 0x1402466c397031a))) (q (q (w 0xacc1a7885390a6 0x2332467c443092e 0x137444983d5065e 0xba44678613074e) (w 0xb0a466c6050bfe 0x233e1fb83f90066 0xfda468c125078d 0x1ee41b248d3882e)) (q (w 0xba419786030e4a 0xf5446688d3056a 0x102c26842e99126 0xba622082e89127) (w 0xefa466c3a7072d 0x125c27e48d58742 0x2366170843091af 0x135a46dc1370b05)))) (q (q (q (w 0x237e11988dd8826 0x17ec46f84b510b1 0x22e41b683750b4a 0x1ba43068609074e) (w 0x1ba630084dd0c06 0x2166302860d0a56 0x207c1d0836d1195 0x2164309849711ae)) (q (w 0x216630682e90a56 0x1212465c5570549 0x216c24248df894a 0x100425485250796) (w 0xae4421860d0c12 0x149426048438c02 0x210a42dc4010952 0x180c30886090f72))) (q (q (w 0xc9c238484390b2 0xfb40b2840890b3 0xbdc3dd416587ce 0x238624b88d709fe) (w 0xefc18d81d50b05 0x1484471c8af08e2 0xacc4708613074e 0x1c1a470c2e90bfe)) (q (w 0x1bcc39680c70466 0x15b41e981648e0f 0xa942ab85630ace 0xae4470837106de) (w 0x180422f8603096a 0x11dc30385e10bfa 0x119417786090832 0x17fc15988430976)))))) (q (q (q (q (q (w 0x155e1d383c482cb 0x1f822b6c527077d 0x21541b482190e26 0x96c2fd872d026e) (w 0x13f4281826f0906 0xe9c1d486130b8a 0x180c3dc82b90ada 0xc9c300842b0b06)) (q (w 0x12a418982f505f6 0xba40b28611102a 0x210c2ff82b30c12 0x1c4e1b683c282cb) (w 0x17ea0b2c1650c09 0x238c1ba85a50e0e 0xba437486010a36 0x13743048603096a))) (q (q (w 0x1ba630488c5074e 0xe72383c2b907cd 0xb843f0c4eb01d2 0x171413687bb0bf2) (w 0x235c27f83a10766 0x126417486e90c26 0x14bc2fd46e982ca 0x210c37486049087)) (q (w 0x1bc445788148dd3 0x1cb40f286f28de3 0x23160b4823e915f 0x10b4215805705d9) (w 0xae4454848491c3 0x13f430948a98c12 0x15b4472c3a1074e 0x2054189860511cf)))) (q (q (q (w 0x184430087b91152 0x22a617486e90c06 0x1ee430283a70de1 0x22a4246849b0c26) (w 0x59437486110a4e 0xe841e2416585d2 0x1bc61ff846e8dd3 0x22a640a831311cd)) (q (w 0x1e2c158805710f1 0x59417483d50856 0x984457823e90f3 0x5a40bd85f90bf6) (w 0x140c30984dd03b2 0xbdc3c5848b0312 0x17fc43c82b30c0a 0x59417483d50856))) (q (q (w 0x21e6205846c82cb 0x22f2457c51f0a35 0x88414548e7896a 0x84c017821091d3) (w 0x23b612185f891d7 0x2c21ecc29f07b1 0xa7419f48ef8132 0xb0e14c82c2867f)) (q (w 0xcf2176c29b05d9 0xa6c175433d853a 0x1bfe14d86fe85d7 0x13ea41bc299106d) (w 0x50c0b844fb86b2 0x101e1ef840682e3 0xb02249c3e30925 0xf7c20442c18522))))) (q (q (q (q (w 0x10261f1849487bf 0x54a248c3e30921 0xf8421d41538282 0xcee14a833a8877) (w 0xafa0a0c14102a9 0x5141e841558522 0xf3e0a283ce857f 0x20820a2c14507a5)) (q (w 0x14ac38c43d180f6 0x125613a873487a7 0x213238cc52b1071 0x50c0b7473589ba) (w 0x5be14982e68287 0xf0a173c4dd072d 0xa542a848218a5e 0x20e629583be8aa3))) (q (q (w 0x21ba3d0c5230f41 0xdd4440484d8a4e 0x220625c851a90df 0x15b2448c2751121) (w 0x14ac1e4456d86e6 0x14d629a80048793 0x51a002c5370009 0x14fc0a345378a7a)) (q (w 0x14fe2a081468a7b 0xa920a3c543028d 0x155415245418aa6 0x150e2bd8564854b) (w 0x151a2a9c57b0ab5 0x15ec2a545478af6 0x14f62be853c8a97 0x14fa2a0c57d0a81)))) (q (q (q (w 0x15cc152453f8ae6 0x14ee2b1853a854b 0x14d22aac5630ac1 0x158c46545358ac6) (w 0x162a780048ab7 0xf3a15fc297057d 0xa5c0a243cf852e 0xafe1ee82be828b)) (q (w 0x5121e7c3dd079d 0xa7c1eb414587ba 0x158614f80128a9f 0x4a2b1c6710025) (w 0x19e400945658cfa 0x15ee2e680128ae7 0x4a2bec6810025 0x163400945cd8cea))) (q (q (w 0x125629184948b1b 0x1cc237cc4ad0df1 0x14c3db47318a4e 0x232e290888c8f6f) (w 0x21ba426c4a91099 0x29c19f486f8972 0x116417288aa91e3 0x23ce22c851a9157)) (q (w 0x146a47ac02502c1 0xb941cb48f789ce 0x23ee17f847091f3 0x23f612c818904a5) (w 0xe7a47fc2610e95 0x2e41b3490185ca 0x241626d851a9207 0x122a41dc34f1075)))))))) (q (q (q (q (q (q (q (w 0x23da1a8c48706a2 0x116c28d490788b6 0x242e255851a9213 0x1402486c231050d) (w 0x3cc129490f832e 0x244e24c88929223 0x245606680cb0ac1 0x43a48bc15d0429)) (q (w 0x1f64238491981ce 0x247619784889237 0x84a48fc31d0619 0x2192490c1e70196) (w 0x1f4c23949238816 0xaf418747d38816 0x5ba15ec45f00d2 0xb9417343398672))) (q (q (w 0x13d421a847085cf 0x249e074839a924b 0x1e9a494c4e30a35 0x432495c0cd0196) (w 0x115428d492d815a 0x24c62538601125f 0x4a469c8d30c11 0xadc0b749338056)) (q (w 0x22f430449358576 0x24e621e88e0926f 0x146a49dc3351179 0xae4469493d89c2) (w 0x24c430648d3856a 0x24fe10c828a9263 0x250630884a7125d 0xc2a4a1c4e50a35)))) (q (q (q (w 0x18324a2c45b05ca 0x241c3054947925e 0x252e19a84789293 0x214a4a6c93f09a9) (w 0x102c467494f893a 0x254e220846e92a3 0xe5a4aac9090c15 0x128427e495789c6)) (q (w 0x256e17b842a92b3 0x25763008725128d 0x6fc19388db0e95 0x180246dc46f08da) (w 0x9c42e2495f92aa 0xe841d4850312c3 0xf5424088a892c7 0x22a60b282e90c22))) (q (q (w 0x22a42158963117d 0x257c1748165065e 0x184c392860f0c0a 0x2596138850292bf) (w 0xea42e283a10892 0x25a6097882092cf 0x120440a82fb0fe5 0x22fc215496b87aa)) (q (w 0x25764af895c917f 0x21ee1d0887b0a05 0x10b24afc8b90c19 0x25be174896d82f6) (w 0x12044b588170fe5 0x59443d895f12de 0x139c2fc860b05d2 0x18042ff895d09d6))))) (q (q (q (q (w 0x257630786130c0a 0xe7c02380910009 0x24c24b5c2e50842 0x25ac2ac493189c6) (w 0xe5c15b82bb074a 0x116c172836506ce 0x10f4159860b0682 0x181c2ff84350892)) (q (w 0xcd44b185e10bfa 0x180430884a709c6 0xe5c18083be92e3 0x24c44b8897386ca) (w 0x129c3008603066a 0xb02498c4e30c22 0x59c203401b8036 0xb06271890882cf))) (q (q (w 0x25ca203c9310c25 0x101c4ae4931866a 0xed415944078c0a 0x25c6281895d8766) (w 0xe5a4bac3cb08fd 0xcbc45f4977865e 0x101a45fc16507aa 0x14e42b844078f72)) (q (w 0x25ee158838692f3 0x160c4bec1d508e1 0x20c24bfc3130636 0x10f4471483186a6) (w 0xffc3ff48e38c26 0x238c24784c109e2 0x25541df8313094e 0x183430884a70f72)))) (q (q (q (w 0x4941e247ff9282 0x26061e5847a91c7 0x10d421e896b0c15 0x25624b5c5e10bfa) (w 0x15644b58407055e 0xd9c1b282bb056e 0x17f43038603066a 0xe8430884a708ee)) (q (w 0xe9c30983a3074a 0x1ee44a0860d0ffe 0x182c21e8964880f 0x184c2e2840708b6) (w 0x1ffc1d083a70752 0x2382203c9410c1a 0xb3423647ff855a 0xb5c237494185a2))) (q (q (w 0x6c185495988e2 0x1ee445c401b861a 0x260e1ea88de92d7 0x14c41ce80410621) (w 0xda41f6801d02de 0x156c3b88567028a 0xcc419b83bf062a 0x7622f82b912e6)) (q (w 0xb144c189858c12 0x106421e82e9055e 0x183c2f085fd0c0e 0xcbc4b5860d080e) (w 0x25ae3dc860312e6 0xaec1b480170621 0xc5c18a85511307 0xe7421083bf008e)))))) (q (q (q (q (q (w 0x25ac305845b05ca 0x25cc2f08607086a 0x18224b5c7b90c06 0xb14470801d07aa) (w 0x17fc20c8165055a 0x183c2f085fd0c0e 0xafa00ec973065e 0x11c18884230572)) (q (w 0x159c4c185310082 0xc5c18a855b0ee2 0x116c172839d077e 0xcc44b5801d0c16) (w 0x181c3018973066e 0x1ee420385e10bfa 0x1bbc305401d8e4a 0x25ae1ea842a8083))) (q (q (w 0x124a4c3c1bf0e95 0x262626084c703ea 0x262e1b2838f0dc1 0x183c30489070081) (w 0x15d44c483ff0572 0x262c15a82b7054a 0xe9c1d285fd0c0e 0xf5449c40418746)) (q (w 0x259c28d845b0c16 0x183430785ff0c12 0x101c3dc86030082 0x741d386130c22) (w 0x10f4210860a9273 0x96c4764967886a 0x10c4b3850310f6 0xc2c18883170aa2)))) (q (q (q (w 0xd941c783931306 0x183449c845f0572 0x178430386030082 0x184c1d283a10c22) (w 0x1ee4203801d074e 0x5c002401d8e4a 0x157c187830b008a 0xd941b480930676)) (q (w 0x13040b384c48083 0xf1a021c5410ad6 0x7430240458f72 0xff416883f8803b) (w 0xb4618c883882cf 0x256219dc319078d 0x183421e8503031e 0x22a44b744078632))) (q (q (w 0x157e28783648983 0x1114302887b0ad9 0x25ba203c165080e 0x10f43f984810ffe) (w 0x111447044818bfe 0x18241ea88d3055a 0xcbc240855f0572 0x180c30885ff080e)) (q (w 0x183c27585f90f72 0x182c26e861309c6 0x101e00e860509ce 0xf544b582f711c1) (w 0x94c24184fe8903 0xee4470826f01e6 0x10f426082ad055e 0xe844af86050bfe))))) (q (q (q (q (w 0x183c309860b080e 0x138c26e84e70bf2 0x743dc860509d6 0x101e0f78258803b) (w 0x130616a82db0e81 0x9522b5c2e10dc1 0x1d72392c18501ee 0xcbc49b475d81ce)) (q (w 0x1ffe03a87a68f73 0x95241cc17b0865 0x103443248a982f6 0x238420683d890cb) (w 0x842469c43d0e82 0x25405848e183ca 0xc3204ac0e301ca 0x39c12048ed85ca))) (q (q (w 0x24e610c8286926f 0xf123e9c8970fa5 0x12bc44149678632 0x57a4b7c6091107) (w 0x260e1fc83f70066 0x5744c4c1f1042d 0xdb41e3498d819a 0x11b40ea832c931f)) (q (w 0x1044159499188de 0xfdc16788ce9327 0xe141c182b2932b 0xd4c17d86e4932f) (w 0xabc20888188dcb 0x140c0c7846e9333 0x140a4cdc43d0816 0x15624cec4450f76)))) (q (q (q (w 0x9b4281499f8686 0x28c0f749a1888a 0x26424d1c25104aa 0x183420589990882) (w 0x264622f84550c12 0x1834158840b1031 0x117c22a89910c12 0x12c4309801d0e6a)) (q (w 0x85a4c8c60f0c0a 0x264430149a583c6 0x220e27188829323 0xe844ab818711b1) (w 0x10f44cd840b08de 0x11144b2499b866a 0x12c44cd894692cb 0x183c30284e3003a))) (q (q (w 0x4dc1e249919322 0x26464c886029337 0x25ba4d3c3ff0e81 0x183c30284e31322) (w 0x117c22a879892df 0x264605c85f68f33 0x182c30782c10c09 0x12c430142c192de)) (q (w 0xb044d4c60f12df 0xcce19983388583 0x183c27189310c05 0x18141d382c106da) (w 0x26ae1f882148673 0x1e9a4afc40b12bd 0x25bc19c49ad83c6 0x4d41e343398c1e))))))) (q (q (q (q (q (q (w 0x133e26789aa92df 0x138c4d5c7990a35 0x26be00e860f0c0a 0x2cc4d8c0e70245) (w 0x17e446d85fa9367 0x20c443d825b0566 0x17fc260843d0a06 0x180c49889470742)) (q (w 0xdb4307860509c6 0x26bc19c86130582 0xce41ed89948673 0xb042ff89a9135e) (w 0xce6257893a8583 0x181416088830c11 0xba445f42c18c1e 0xe9c441c8c110f7))) (q (q (w 0x22fe30282db0a1e 0x236e2ff83d51329 0xb0445f89319182 0x143c207887a917f) (w 0x744608613074e 0x5ec128487b8582 0x17e44a3c1e51277 0x17ec279825b04c2)) (q (w 0x26be1ea89829353 0x26a42fb84b70c12 0x21ec28784d1091a 0x22fc160801d074e) (w 0x220a43dc6050c26 0x143c16d82e911ca 0x235a441c4971262 0x17fc20782e90902)))) (q (q (q (w 0x220c26888c105d3 0xb0443d8605092e 0x257c304487b803a 0x22fe4bb84849107) (w 0xb44306840b1181 0xb461d3836d003a 0x11d2460c1351041 0xe9c45c48e583aa)) (q (w 0x257e13087d29263 0x8cc2fd88ad0b49 0xe9c00e897789a6 0xe2416a8864936b) (w 0x13342418213018e 0x12e42fb89b50932 0xdb4498860d132a 0x182400e82c105a2))) (q (q (w 0x17fc3098603096a 0xea44b0850085a3 0x12d444188658742 0xb0424b836d12ee) (w 0x180c25c85f7003a 0xb4424b886505a2 0x1b7a168c01d0582 0x183418c88b906c2)) (q (w 0x18241d382e50816 0x8cc46446df896a 0x1b7c1d3801d09ae 0x184c30184b90bee) (w 0xf1236fc60b003a 0x8cc2d285fb026a 0x227e138889e9107 0xbfc15988231075))))) (q (q (q (q (w 0x227c28084ff086a 0x12dc304840f078a 0x17fc18c88830bee 0x1354172850f0a2a) (w 0x74160849709a2 0x102c1eb88be9047 0x143c2ff88230c1a 0x125c268860b05ca)) (q (w 0x219400e82c10dbe 0xb0416886df092e 0x245a168c87b003a 0x79412943d78192) (w 0xb4616886048bff 0xb4426e89ab0039 0x236c16289848dbf 0x17f4303841902ca))) (q (q (w 0xcbc16084770bc2 0x1786168836d12e6 0xe9c30186df12aa 0x184c30282d109ba) (w 0xba43dc81648c0f 0x1ee6301836d05b6 0xae41b6898b0bc1 0x181c3dc88db0c12)) (q (w 0x180c160801d05a2 0x16940f289909047 0xcbc0b28489070a 0x13ac2af85f906d2) (w 0x1fcc306416586da 0x5942f088230742 0x1ee446d86090572 0x181c00e849705a2)))) (q (q (q (w 0x252430286030582 0x146a0b2c60505a2 0x26a22afc4dd05a2 0xf544498983091a) (w 0x116c304860d0c16 0x1b7c2af845f08aa 0x7416084dd074e 0x157e302861302ca)) (q (w 0xee22f0c061010d 0x125c46b84ff04de 0x207c15682af088a 0x182c2fc82e90c0f) (w 0x134430284e709d6 0xb4428d8465092e 0x59424b84d10f32 0x59600e855f0582))) (q (q (w 0x227c174c44b09fd 0xb4616889548dbf 0xb423dcc43d12fd 0x1ee4305860509ce) (w 0x59430686df078a 0x74160855f092e 0xe8448788d682cb 0xb042af849702ca)) (q (w 0x23c4243401d803a 0x150c29b4165890a 0xcd41b242c1828a 0x157e246876e85a3) (w 0x1b7e157849d103d 0x10223dcc40b02c1 0x7ce23c847f03e6 0x7ca40fc44509fd)))))) (q (q (q (q (q (w 0x11044be41f3879e 0x21961ba89029047 0x21ee26b82331305 0x23ca441c94f0565) (w 0x7c0aa489f89c2 0xe1a00fc36706ca 0x55621e84c11062 0x157245fc48f0edd)) (q (w 0xabc1dc45418a82 0x23260e585388abb 0x12462ad85770921 0x12422adc2f71025) (w 0x13d427881f7068e 0x130441882b28aef 0xab44bd44c1887a 0x20c616d83869027))) (q (q (w 0x96246dc0c70425 0xbdc40b48f183d2 0x21ee205887a902f 0x11f2479c1d908fd) (w 0xcd41b3490f891a 0x7600e8600922f 0x1842498c7230a35 0x13dc268494986ee)) (q (w 0x2556170839c929f 0x258627e86e509a1 0x213a4bbc3a90739 0xcd41cb484f81d2) (w 0x25f6059820292f7 0x112427e84c908d9 0x76421801c92ff 0x128a421c19309fd)))) (q (q (q (w 0x32c0f8498586aa 0xfa24c5c211042a 0xdd430149918796 0xbc05080129353) (w 0x18bc13785c68143 0x189a4d5c3a70752 0x116c30e49b589ce 0xe9c41049b78c4e)) (q (w 0x26ee0bf82549373 0x6a24dec0ef0ec5 0xdd41e349bf82d2 0x20861d888209383) (w 0x18b24e1c88d0c41 0xea41e249c58462 0x27260c08258938f 0x26f24e5c3d50865))) (q (q (w 0x61412c49bd81e2 0x14ce26d8532939b 0x13ca4e7c1c50511 0x7d6132828703ea) (w 0x1e52132c3a912d1 0x12bc4a14795864e 0x274e18d858493a3 0xdb43da81d3077e)) (q (w 0x18a423185f70a16 0x4d445249d588aa 0x1ed40e986170b0a 0xdb430d89970b4e) (w 0x115431482ad0a16 0x10a4ebc4630bee 0x145428583af075a 0x188c30c845508be))))) (q (q (q (q (w 0x123c4ea82c506da 0x1d0431789d70c5a 0x18ac16a84550c52 0x189422d86270dde) (w 0x187416d82cf08be 0x18744b9861e8087 0x144428583a710ba 0x1884315836d0a2a)) (q (w 0xf644ad87f2858b 0x13040aa840b0992 0xb143178741087a 0x1872162c9b70c36) (w 0xd3424243ad88be 0xeb431244c186aa 0x6bc23185f6875b 0x10fc238878b0c3a))) (q (q (w 0xf541fe84c10566 0x10c30d82c5075a 0x115430e42c5936e 0x6ea162c2c50c52) (w 0x142c44c43ad80ee 0x25ce31083130c47 0x27561fd81af08dd 0x10c44ea840b070d)) (q (w 0x10c15882fd05ea 0x18a422f8625058a 0x275623185f708aa 0xdb43f989730c5d) (w 0x115431482c50dca 0x10c4ea82b306aa 0x74c0dc42c58c36 0x27560c0825492e7)))) (q (q (q (w 0x275e09b81c311fd 0x1302162c2c50c39 0x11ac0dd49d987aa 0x7440dc49db87e2) (w 0xb1616289b693bb 0x6f21a6c34d067d 0x6ea4efc1bb030e 0xc6c38049e183a6)) (q (w 0x74c30b85850e03 0x142c1b6847313c7 0x118c2fb84550c52 0xfd446749e58c3a) (w 0xcb40e980790376 0xb14021861b13ca 0x1154314845f0c4a 0x10e30e84630bee))) (q (q (w 0xfcc0dd802d106d 0x142c1b6804313c6 0x18a422f8625058a 0x187423185f708aa) (w 0x18a421f84708087 0x278c22d862708aa 0x18a423185f70a16 0xfbc21543f388aa)) (q (w 0xfcc17a89e308de 0x17dc021843f058a 0x189422a862908c6 0x187422d862708be) (w 0x1d8a021c36d0a16 0xbb2162c0fb01f2 0xfbe219842d05f2 0xe2e1c582af0719))))))))) (q (q (q (q (q (q (q (q (w 0x44a1c6c1e904a5 0x9421f9c10f012e 0x11c21fac2550146 0x1e44e949e3831e) (w 0x245a4e9c5f70c3a 0x65408649178962 0xb941ce49e58216 0x27a60b6841e93cf)) (q (w 0xfa24f5c3cb0845 0x1f5c1fe49ed87fe 0x27be0c681b88faf 0x85a4f8c1d10f59) (w 0xbd419649f391e6 0x27de110828693eb 0x4a4fcc20f04b1 0x7ac24549fb813e))) (q (q (w 0x27fe1e683ec93fb 0x852500c17f080d 0x5241034a0382b2 0x281e0c6846e940b) (w 0x16d2504c15f07f9 0x4ac41e4a0b826a 0x10cc0c6842a8257 0x283e16d83fa941b)) (q (w 0x1d2a508c2ff0771 0x7144744a13838a 0x285e0a883ea942b 0x6aa50cc3cd07d1) (w 0x5b411f4a1b80d6 0xac01683fc943b 0x28860e281a8943f 0x288e06680cb0e8d)))) (q (q (q (w 0x69a41ec83d0ba1 0x5a43fa4a258292 0x84406689fa8feb 0x3143a84a27842a) (w 0x113c2814a298182 0x6f412682169457 0x28be1e6847a945b 0x592518c41108d9)) (q (w 0x9b427f4a33892e 0x7ac51bc445146b 0x125c2438485014e 0x10b417c84329473) (w 0x28ee465868885f3 0x163a51ec2b9061d 0x1dfc30b4a3f8632 0x14ac19d477f8de6))) (q (q (w 0x219625c88649483 0x1a62521c4410859 0xbb2522c6210972 0x65c219825500aa) (w 0x7ac0bd82f9085a 0x291e2428487014e 0x25da45dc4df1175 0x9ec31049778a26)) (q (w 0x1ec0dc4a498c76 0xf12526c17f1497 0x1344994a4f8a1a 0x25da026c1b9036e) (w 0x3ec12a493385ca 0x132529c17914a3 0xfd40264a5582ea 0x29660b98a5784aa))))) (q (q (q (q (w 0x11f252dc18f0ee9 0xc744764a5d866a 0x13fc1ac84a094bf 0x145c286881094c3) (w 0x55c06482169023 0x297e28c8a5e94c7 0x1eb4408c8110cb1 0x121c1a884a494cb)) (q (w 0x29a603e875494cf 0x18c413e81b70bf5 0x85a535c0c70f96 0x31c28b85130f8e) (w 0x29ac32d83cd091e 0x63c0c4865d0caa 0x19542478a6494d7 0x196c0cb818f0cba))) (q (q (w 0x864535820914ce 0x8dc20c854f09da 0x29ae03e87f894cb 0x63c5358163036d) (w 0x2994119877f0312 0x196452f865294cb 0x74403287810b12 0x5cc0db81bd039e)) (q (w 0x185c13d86310efe 0x29b6499864e94bf 0x79c32d848f145d 0x195428b851303b2) (w 0x85c52f82330cba 0x29a2537ca5f018e 0x31c10b4a6980f6 0x29ce03e801294e3)))) (q (q (q (w 0x7440db81bb02ea 0x29de0c381ba94eb 0x194253cca6913bd 0x11f432d4a7b86e6) (w 0x29f628b85130f96 0x9f42fd8a751021 0xcd432848118c9a 0x29f432d865314ff)) (q (w 0x18c253ec0c70f96 0x197410c8a7d1022 0xcbc47348118466 0x29ec24286510c9e) (w 0x2044246848f0cb6 0x19745378a7103b2 0x153c32a8a5f0466 0x82453348118832))) (q (q (w 0x123c32d84bb09da 0x204420c854f046e 0x29ec26248118976 0x86428b850d11cf) (w 0x145c15c83ec94bf 0x3a44994a6f8a32 0x297a538c1390b96 0x29b42e548119022)) (q (w 0x95407380f30ca6 0x185c13d863102e6 0x204432e82330efe 0x3ec3aa481194ca) (w 0x223c2c44a5f81f2 0x9543fc806500f2 0x9ec318817314be 0x8cc3bf861702b6)))))) (q (q (q (q (q (w 0x23f4318488f8a32 0x8240ac85fb04fa 0x39c4384a65846e 0x194c172888f14ca) (w 0x18c2532c8110c9e 0x5742fd8a5f04fa 0x297c3184a6d82b2 0x1dfc30b815b04f6)) (q (w 0xc6c1e24a6d94da 0x23b618d88ec9503 0x1c6c3184a838a32 0x85c0f383da8e37) (w 0x185c2fd8a6907fa 0x2a16326827b04fa 0xec4543ca810c9d 0x4e409e85cb0b12))) (q (q (w 0x2a2e2868a89824a 0xb4546c1670585 0x1f2c1ed8a8f87fa 0x204453284190c9a) (w 0x2a4e54186529523 0x2a443bf80790b12 0x2a5632780650c62 0x85c04c883701b9)) (q (w 0x185c2fd802d14d2 0x2a5413d827d150a 0x20445328a8b0832 0xb4c03c803a805b) (w 0x8c13e8a850bf6 0xb7c16983fa952b 0x2a443bf80790076 0xb40118a950c62)))) (q (q (q (w 0xb653288110832 0x31c0608a690efd 0x5fc318402d805a 0x185c3aa81bd04f6) (w 0x31c06280c10efe 0x194c17288709023 0x204409180e70c9e 0xb65328a8b005a)) (q (w 0x123c10b81d914f9 0x9f431887cb0cb6 0x1dfc119865d0bf6 0x144c4aa87ba9023) (w 0x3cc32985cb0756 0x82412c825101ce 0x9f4318817b1022 0xb432b877f0bf6))) (q (q (w 0x194c18d88989023 0xff244cc50d14f6 0x2264327495587aa 0x226640880790b12) (w 0x299632a82b90ca1 0x6dc170888f02c5 0x18c41fa818f0f76 0x8cc30b827b02ee)) (q (w 0x29a432788990cba 0xb432b881100fa 0x1fe412a8630911f 0x8cc30b827b02ee) (w 0x29f61ea83f89133 0x14344478a890245 0x2a260bb81bc911f 0x196421684011321))))) (q (q (q (q (w 0x145c4c8c1d10326 0x52401686570a32 0x6bc4478a6d0caa 0x193a0d7c65d1022) (w 0x2a463288a8b8572 0xb8432988b50b95 0x64c318843101e6 0x6bc119861704f6)) (q (w 0x6e444780e70a26 0xb432b8a8902ee 0x6be447811f1022 0x297c408c899046d) (w 0x185c534827b0c62 0x31c06280c10efe 0xb60168657035e 0x94427f849703dd))) (q (q (w 0x3e411b826d0326 0x185c13d86311022 0x5dc0dc802d0cbe 0x19744c88654835f) (w 0x6e40d7823302b2 0x145c544814902ee 0x146448f41af8a32 0x27c2408c2e10c9e)) (q (w 0x19640e8888f8eb6 0x5dc22284311022 0x194016865f0466 0x20460d780790b12) (w 0x18c40c0826d07e9 0x29a4408861704f6 0x6be016865f035e 0x9b42228a611341)))) (q (q (q (w 0x9b4408c25103ca 0x8cc44cc63102f6 0x6bc2fd877f04fa 0x239a0d7c02d0cbe) (w 0x145c28684ff091a 0x9b4119865d0432 0xff245ac02d0cbe 0xcd448048e7856a)) (q (w 0x196c28986510c9e 0x94407381e50ca6 0x9b445a818d04aa 0x6bc32b802d0cbe) (w 0x19545468a84916b 0x29ec32886530672 0x19340f3865b07b6 0x193c00482330cba))) (q (q (w 0x6bc0638a7913be 0x22d4318827d0bf6 0xc4248fc0c7042e 0x122c32d49918a32) (w 0x39c1cf8339065e 0xb944c880650246 0x1944327865314e2 0x19542a78a7b1522)) (q (w 0x17ec48f820902b2 0x144c45a863104fa 0x197406381af0cae 0x144c3c748b58466) (w 0x1945418780923f 0x29860b981bc9323 0x5cc538c26d1345 0x1e04476858894f3))))))) (q (q (q (q (q (q (w 0x1dfc28c806500f2 0xb453c865e91db 0x185c13d86310efe 0x210c0dc4a79916a) (w 0x8dc0b9826d092e 0x195c3298a7911da 0x9ec318877f035e 0xb432f88b50c2e)) (q (w 0x6be40084a0805b 0x277c03c87010b0d 0x1cb431c863706e6 0x9d428681e30c8e) (w 0x128610b8233005a 0x82401688fd0e59 0x5cc12c48018942 0x23b622589f0916b))) (q (q (w 0x5dc4f8c4450859 0x191c18d873094f3 0x48c09e858704ea 0x2a2601682750c6e) (w 0x18e4380c3730e01 0x161c54ac2750a1a 0x191c31b8a8900f2 0x12841048801116a)) (q (w 0x1286119802d04ea 0xdcc1d483c90c85 0x18e431d85c903a2 0x161c09281390372) (w 0x1ec0ba88870246 0x200603e89de8793 0xf2445ac75702ae 0x1fe412a43c98c8e)))) (q (q (q (w 0x1c043a34a8982e6 0x1eac2be858d0a1a 0x2a2403e807b00f2 0x8cc01682750792) (w 0x143402243c98942 0x11601682790466 0x112380c8870ffd 0x1c042c1831b026e)) (q (w 0x128401682790c02 0xea454040458792 0x18142e285830943 0x49409c813d0c02) (w 0x14341e480450246 0x1612022c02d04f2 0x2a2403c89d31336 0x185437982790a1a))) (q (q (w 0xf26016827504ee 0x26ac380c17304a9 0x185437986210792 0xb413a8277008a) (w 0x18543a48a88808b 0x31c06280c10de6 0x9dc13c8275008a 0x23643134045805a)) (q (w 0x1340c9893312ee 0x3e430d86f301ce 0x188407985c70c3a 0x9dc02282750c2a) (w 0x279c31343c9805a 0x18741d483c90302 0x188437980e70a26 0x9d430a80f30b8e))))) (q (q (q (q (w 0xf260168277008a 0x1a420d7c1af093d 0x177a24fc31b064a 0x6f2379c3a70752) (w 0x18ea3ffc3c902ae 0x190431b85c91266 0x25de07380fb11b3 0x236607380f911b1)) (q (w 0x15ec3ab89330ef9 0x25dc46c85cd0f56 0x4dc4e348d981ce 0x161c2e4863b064a) (w 0x143407c80ef0c86 0x271c31d497784ea 0x4dc07889ab8b92 0x190c2c38757064a))) (q (q (w 0x9444bb82750a1a 0x1fe40e881cf0412 0xb43ff81b9037a 0x11408f83c9008a) (w 0x8cc28688c28fff 0xf2409786050752 0x11439680f30b8a 0x1ffc461c02d04f2)) (q (w 0x247e1d4891e8fff 0x230e3ff81731185 0x1cb40ab807d0375 0xb41e481871186) (w 0xea445948c38ffe 0x18e4323850d06e6 0x3bc2e483c90466 0x14c46187570c76)))) (q (q (q (w 0xb413a80450ffe 0x3e40b987a692ef 0xb413c88c312ee 0x1ffe02287ff00a6) (w 0x143438c8a3f078d 0x171409485a49187 0x1c6e396871a92ef 0x22924e9c31d061d)) (q (w 0x9ec30b48a58a1a 0x172213dc71f0c62 0x10f42374a3f8752 0x6dc03e8162952f) (w 0x163254dc1b91533 0x2a7603e807900f6 0x293a54fc50d1135 0x9dc3134a4f8636))) (q (q (w 0x9dc3a44aa18cae 0x2a8e0ce807d14d2 0x1ad2552c1ef04a5 0x2a9e37985d30762) (w 0xf0a402c8050d25 0x9fc3014aa992ee 0x125c27f4aab8c3e 0x2abe035830e955b)) (q (w 0x36a558c83f0b4d 0x37a3e6c0e30f9a 0xea44f348139026 0x172c329864f0cae) (w 0x2ace07381810a26 0x942d5802d0f99 0x2408e8ab3037a 0xb63bf827700fa)))))) (q (q (q (q (q (w 0xb409180c50b55 0xb63bf807d04ee 0x1f360de80250f99 0x244998aa10302) (w 0x187409180e70792 0x1f406285c70c42 0xb601685a70efe 0x1e42c289910c41)) (q (w 0x5fc3b149338efe 0x1dfc09180c10372 0x26416e4ab3858a 0x304550818104b2) (w 0x2acc03c87491266 0x1dfc0ce82c5008a 0x1d240c783f4808b 0x2a243bf819d0362))) (q (q (w 0x1dfc16285a7008a 0x3ec5444045805a 0x1d543a4c77f0363 0x3e406081229267) (w 0x1282499c9331567 0x194c3278589025a 0x143449980790b96 0x11413b85ab0efe)) (q (w 0x2a243bf402d805a 0x169c13b85aa808b 0x30405582dc9267 0x1f401689330792) (w 0x1dfc551877f00f2 0x2ad619285568793 0x1d8c00982770c99 0x2acc0918749018a)))) (q (q (q (w 0xb449983c901e6 0x1dfc5518a88805b 0x6041f743c981e6 0x171c13b85ca8e93) (w 0x226e1ba889a9267 0x185c0938aa38a1a 0x2ade016861f0c42 0x194432981291135)) (q (w 0x14344998ab704ee 0x10ca1e4c3c9005a 0x123448e44338302 0x188413b86529137) (w 0x197c13b862e956f 0x161413b85889573 0xf2407c80449577 0x14342ab8ab8957b))) (q (q (w 0x4cc3c0831b156e 0x24ca55fc0791576 0x60412a826f138e 0x2a82560cab70a1a) (w 0x4cc55f8ac11322 0x1e0455d8ab70636 0x1e41e480f9005a 0x6ea016c77f157a)) (q (w 0xcaa1e4ca1f02b6 0x11a617e82d708d2 0x27ec014802f0375 0x2a8610a82111323) (w 0xd644ae82fb0771 0x2afe0bb8a42957b 0x1354560c2db0825 0xabc46e4ac389a6))))) (q (q (q (q (w 0x237656184a306aa 0x6da562c2b10659 0xf62563c18d0326 0xe406e4ac98906) (w 0x2b36297828a9597 0x140a567c3510565 0x11ba55ec4ff157a 0x1940dc4ad18816)) (q (w 0x249e275892695a7 0x21f256ac52f0a35 0x10f427f487d8a5e 0x2b6619a847e95af) (w 0xaca56dc52f11d1 0x115c28d4add8652 0x2b861d0850295bf 0x1412571c40f0565))) (q (q (w 0x2b6a282c95d04e2 0x1ffc06f4adb826a 0x209c1bb857c95cb 0xdcc1ba85c095cf) (w 0xdfe1bf85b295d3 0x1942575cae90d4a 0xfaa576c5ab06ea 0x9d457643eb8572)) (q (w 0x249e1d4892695db 0xb943684aef8bba 0x16c41ba868695e3 0x2bd61ba85ba95e7) (w 0x6da57bc3750b7d 0x65c4474af9809e 0x29ec32e488f8312 0xec16f84d715f7)))) (q (q (q (w 0x31c1b6821502ae 0xd7426a8afa95fb 0x4e457e80e111de 0x31c109836d027a) (w 0x221c0e78a5495f7 0x38c04c8afd0eaa 0x84c0ab8afb15ca 0x9ec32680c7042a)) (q (w 0x8ec38d87ff06da 0x1cea576caed04ea 0x2be40dd473b8306 0x275e29089d695f3) (w 0x2a223d8c0cb0f61 0x23bc1094afb822a 0xdd42d787ff01be 0x212433e82d106da))) (q (q (w 0x1eac15c829d0556 0x158c00985610e8e 0x3cc07d877d01f2 0x145c016812302b2) (w 0x2bfe15c89fe95fb 0x240257dcafb15f9 0x1d2433a49018a26 0x212433e83351202)) (q (w 0x9dc14e8663058a 0x297c00985610e8e 0x39c07d877d01f2 0x187c13b8650858b) (w 0x1cae22e872a95fb 0x97c580c12f0511 0x30406287629607 0x2c1615883888ec7)))))))) (q (q (q (q (q (q (q (w 0x2821edc29f07b5 0x118c3cc40a1853a 0xdfe1b9837e8f33 0x205a2adc29b0ab5) (w 0x31c3b14817853a 0x23fe29188fe8ec7 0x14ca45fc51d117d 0x5dc4ee45338a3e)) (q (w 0x98e26e8262960f 0x259a168c4b105a1 0x13a44f449678a56 0x2246290889093d3) (w 0x12424c6c0091319 0x9dc50a449187c6 0x288613c8a20942b 0x212a410c12f1041))) (q (q (w 0x147c278484b8a3a 0x2c2e295892e9613 0x234a586c52309e5 0x149c48648d3854e) (w 0x2c3e2738422921b 0x6a20fac52303e9 0x9d445d4b1184f2 0x22be22888ae9177)) (q (w 0x2b6a589c527078d 0x9e43864adb84ee 0x2c5e294891a962b 0x257a3ebc4ad0fad) (w 0x15c176495f84ea 0x27a202bc42b085a 0x3450049e988ba 0x28562968a149403)))) (q (q (q (w 0x212a510c4571441 0x116c433484b89b2 0x234e15688d29633 0x22ba486c1351219) (w 0x12bc44f48af89b6 0x2c562968b14913f 0x1f4a4afc52f12bd 0x14ac28d47d38a5e)) (q (w 0xae418d8aae9637 0x1b9e22986e6955f 0x5ba58ec23b04f5 0x21fc16143318662) (w 0x1f0a377c6ef07aa 0x27bc23847c3800e 0x2c7e28688a690ff 0x167a010c02102a5))) (q (q (w 0x173a0a9c6970636 0x2c7a590c5810636 0x6340db4b1f95da 0x3c00887549647) (w 0x27be03c89ee964b 0x193c4f7831b0b11 0x8ec38d831308e2 0x110423849ef84ea)) (q (w 0x2ca61688652964f 0xbb2595c50d077d 0x5dc2188b2d85ea 0x3411d871b0882) (w 0xce43294b27964e 0x146428b89ec965f 0x195c1e6846f0caa 0x27b632a81bb0292))))) (q (q (q (q (w 0x8e423784cb090d 0x2cc649081e70ffe 0x63459889ed0cb5 0x6ec0dc81590a9e) (w 0x2c7411d871b04ea 0x28f432a49ed964e 0x193c03289ef0a32 0x59a598c27513da)) (q (w 0x85c16181e707b6 0x27b45988159150a 0x2411d871b04ea 0x19445938b1d0196) (w 0x234409149ed84ea 0x2224468caed0a1a 0x27bc57685170572 0x14c32881590caa))) (q (q (w 0x6e40dd81570eaa 0x1c6c4f68a69163a 0x9d432782750476 0x27b628b83689113) (w 0x6e24f7cb050659 0x240b04a8582ea 0xae43644b0583e2 0xa410a4b278d2e)) (q (w 0x28f651e86509663 0x2b0a599c2710b95 0x5d43aa4b3582b2 0x29a40dd81b902ae) (w 0xc944684b379242 0x172c077813b0b12 0x197c0928275163e 0x294245432584ea)))) (q (q (q (w 0x1d54192812311a3 0x6e40bb81750a9e 0x55c0ac84970cb2 0x1c6c59b820d0412) (w 0x2c7413a88890476 0x162415c89d2864b 0x2c7e03280790c9e 0x14640ac8655064a)) (q (w 0x8ec38d86510cb2 0xc9613a8b1d1112 0x2ce606581e7042d 0x2cf60dd8b3b94d2) (w 0x1c6c13a8519163d 0x153c2434b1f8476 0xc9458f81b902ee 0x196459b86510412))) (q (q (w 0x2cf40ac86551112 0x9d458e823b0e36 0x2c940f38868864b 0x5dc549865690d3) (w 0x16243278065036e 0x9d411d871b00f2 0x9d428c8a3c9527 0xc7403281590caa)) (q (w 0x2c7432780790b12 0x9d411d871b0cb2 0x194218ec8891526 0x56432a8a911652) (w 0x1c6c32d831d0376 0x2c7413a8aed0476 0x127c2cc431d864a 0xc9628683c71186)))))) (q (q (q (q (q (w 0x1d52461cb350429 0x6ec0dc815700a6 0x195251ec0a314d2 0x84c53682190e72) (w 0x2bb428b850d042e 0x222432c8a3d0cba 0x2c7411d871b063a 0x4a42e5473984ea)) (q (w 0x2c9452a8754947b 0x2c7439c80cd0196 0x1ce613a823b0e36 0x56432a8a8b13d9) (w 0x32c3288a690376 0x1c6c58e8aed0166 0xcea4f6c2750476 0x2bb42868123024a))) (q (q (w 0x27b432788890cb2 0xfaa39cc2750e72 0x5240ac86550802 0x2c7413a85190a2e) (w 0x22921f5c23b0e36 0x2a843ff85ab0266 0x2c74576865107d6 0x4403d831d0cba)) (q (w 0x1ce403c858914d2 0x196411d871b0c9e 0x105a18ec88904ea 0x4a1f5c3f902ce) (w 0x145c43b47398196 0x6e402981229113 0x20ec0b248a580f6 0x2a2e0c3878a93db)))) (q (q (q (w 0x17ea548caed1655 0x134a13ec27d04ea 0x55c0094a938816 0x9d43274aa1944e) (w 0xe7a592c319163f 0x2bb41e94b29866a 0x73c2c487ff0b56 0xf4e13a831d04fa)) (q (w 0x22aa546ca8d07f9 0x2c945484aed964a 0x172c4b2865e9523 0x2a441d083a9074e) (w 0x9d43288aed0cae 0x2a4613a8653163e 0x144c17289eb1519 0x9f458e81590a32))) (q (q (w 0x193c0b482750cae 0x33403d83d10f3a 0x5643d28a03144e 0x9d43298a910caa) (w 0xf4e1e9827d163a 0x1a9a548c7ff0471 0x2a32576c6a3091e 0x74432c4b1d87b6)) (q (w 0x9d418e827d07a6 0x9f6414850084eb 0x94a18ec2df0079 0x109c23743d3813a) (w 0x2c962258502963f 0x2cae22581af05d1 0x84a59bc18d04a1 0xddc44449ad935a))))) (q (q (q (q (w 0x2cfe1e6847e967b 0x245a29fc53f0a99 0x60452b454d8172 0xa7c14d88389683) (w 0x2d0e1d585329073 0x259a5a2c3a70a65 0x9ac12a4b478762 0x2d2e0f282509693)) (q (w 0x852127c0f5049d 0xbc1094b4d8062 0xf0a5a7c1e511c2 0x6bc27f4b5195d6) (w 0x20460bd881096a7 0x2cc25aac7c704a1 0xb5426b4b318056 0x79425142d585ae))) (q (q (w 0x2d660c78af896af 0x8425adc1930859 0x226c2794b5d82b2 0xae4020489b8736) (w 0x2d7e1b983c28083 0x2d86269898509ad 0x2d8e13a802d0b51 0x2d9606580cd104d)) (q (w 0x90a5b3c17307e9 0x11743604b6984ea 0x225400e4b6b88c2 0x2db613a872a912b) (w 0x260a5b7c3cd13d1 0x7845174b718816 0x287613a8a1c96e7 0x134a5bac3390c7d)))) (q (q (q (w 0x11742104b77892e 0x90a210c4e902da 0x13943e04b7989d2 0x12dc0a887f08f83) (w 0x58c57c4b7b84fe 0x5a40db4b7d8026 0x132c2374b7f8292 0x4b4094857e9703)) (q (w 0x9d425987f09707 0x1fc613a87f0970b 0x27c25c3c2750481 0x77c10349f182f6) (w 0x2a82048c2750122 0xcd440e4b898196 0x2e2e13a851a903b 0x2e3625984b90d45))) (q (q (w 0x21616c80850075 0x12602780490335 0x71e40481c70cb1 0x2026231845d0d1d) (w 0x6da5c7c00d03d5 0xaac46f4b918412 0x2a8246fc29f053a 0x289a526ca4d0f62)) (q (w 0x1e44b94b9395f2 0xae422f830e972b 0x2e66275839c972f 0x22a5cdc159158d) (w 0x43a5cec1990326 0x13941604b9f8742 0x2e8627186988583 0x2e8e115825d050d))))))) (q (q (q (q (q (q (w 0x15e25d2c19714ad 0xde40fb84931192 0x7de14384c70986 0x262a1bcc3a70d31) (w 0x114428d449388ee 0x2ea60ac83ea974f 0x69c0d480190281 0xa1200cc5370a8e)) (q (w 0xf5434e41418432 0x1a8a5d5c4b7171a 0x1a9439184a707aa 0x228401083e8975b) (w 0x14dc2a380218802 0x60c0dc45478456 0x151c20081f69143 0x28920e5c1cb038a))) (q (q (w 0x76456741f782d2 0x12f625e82868a8f 0x12f625e850f09e5 0x2bea46dc7ff11b5) (w 0x9d43e84a25836a 0x2ebe13a8286959f 0x2b425d8c2610a46 0x137c5c54bb3831a)) (q (w 0x148c1434bb58a46 0x12341d38b0c976f 0x1ea41ea84870d32 0x2ee6328826109be) (w 0x11541d387d30d41 0x2ebc3b286870d32 0x1944130852304ea 0x16444628b949777)))) (q (q (q (w 0x1a1c22a81370d42 0x78413084df04ea 0x2ee43d48bbb0d46 0x2ee6328861f0d3e) (w 0x2ee45ddc45b0d0d 0x122c1a8833e9773 0x1a7425b851a977b 0x148c26f861f04ea)) (q (w 0x2efe31c8bb90ca2 0x2f0606080ef0245 0x21840b489730d41 0xf5434f82e50846) (w 0x1e45e08bbd0796 0x16cc430c5910ba2 0x49409a8137025e 0x98426f8275176e))) (q (q (w 0x1a825e1c6990d0e 0x2f1e3e98bc592ce 0x2f261d3826104ea 0x49409b812f10c1) (w 0x1d9411085b31792 0x2efc34c86871786 0x2ee432884df0c3e 0x6fc0dc48618c72)) (q (w 0x22ec47f8169177f 0x2e345da86389787 0x28125e4c6510c3e 0x281609181bd0166) (w 0x18e45dc88611791 0x2ee622a868690c3 0xe9c3d487d30d42 0x2f2613082750d32))))) (q (q (q (q (w 0xbcc165834b0921 0x13d41e2810109e6 0x1a82179c3b10786 0x23140dc434b8a66) (w 0x147c55a449184ea 0x147e24183f689eb 0x23164cb89130565 0x2ad643183270652)) (q (w 0x1f420fac1f505e5 0x98429182751792 0x27dc2d942f38ca2 0x1e40e984908fa3) (w 0x76426f81370b22 0x2ee4350865104c2 0xbce31c886105e6 0x13cc16583470701))) (q (q (w 0xb941d388cb061a 0x2f0c343869900ca 0x51c2a5855502e2 0x88c10f821b0a6e) (w 0x2e1c45d8047050e 0x67413a85eb0d36 0x98429181d909be 0x11e328861f019e)) (q (w 0x11c2d9822110f9 0x1944130861f04ea 0x11e179863910c2 0x164403c8bc103d5) (w 0x4d409b85d10b66 0x4943288861025e 0x1ca428d4047808e 0xbce3c5869e82e3)))) (q (q (q (w 0x25721a3c52f130d 0xe06225850312b2 0x11ca2a5c2750ff9 0x1a622aac2df05b2) (w 0x14bc14447fd89d6 0x1a725e1c27510c3 0x199c39484b7156a 0x125c48e4bc98c3e)) (q (w 0x14b6296828a923b 0x2c0a567c25f159d 0xd142044bcb8a5e 0x2f361b68718868b) (w 0x2e345c54bcf8b22 0x1a725e8c6a309ca 0x2eec34f4bd388b2 0x187a5eac43d1777))) (q (q (w 0x2f543504bd197a2 0x14025eac50308aa 0x1d945ebc49704e2 0x11c3538275050e) (w 0x187c0f086a30ca2 0x2f5c3944bd98c72 0x4325edc0470d4e 0x1ec3a382710156)) (q (w 0x39c0b481b900fa 0x4e413a8241047e 0x261c353869909d6 0x18e4023865117b2) (w 0x187c31c82750fa2 0x73c2c847d18ca2 0x26cc1024987826e 0x2f5c5ed87650486)))))) (q (q (q (q (q (w 0x5a434c84eb04ea 0x4940dd81490372 0x261c09b859100f2 0x1a9c328852f0fa2) (w 0x26ce31c861f008e 0x78434c84eb0921 0x1e44c389b30d46 0x18e43e881370b22)) (q (w 0x1246328852f0c3e 0x146a3e8c1930a05 0x1944297827517b6 0x2f5434c863909d6) (w 0x1a9c343849104b6 0x1a1c5ea8bd1008e 0x96c29780470d4e 0x124632886390922))) (q (q (w 0x14bc4c3c2750fb1 0x2f462728b8a9367 0x14023e0c2750f81 0x14bc5674bd5892e) (w 0x235a567c651025e 0x7845c34bd7832e 0x2b3c5eb8bd98d46 0x97c02386a70c3e)) (q (w 0x13ac24888330ba2 0x2f6e32886390d32 0x2b3c5ed8bd517b1 0x97c34c883309d6) (w 0x187c31c84910ba2 0x124632880470d4e 0xa2a5ecc45913a1 0x1a825edc52f026e)))) (q (q (q (w 0x16440e98bdd9616 0x1a7a5edc1bf17b6 0x256421e8bdf9212 0x2f7431c84eb04ea) (w 0x9d4333895d17b6 0x2f6e297863909d6 0x1d945ed8acf0ba1 0x194402386a70e52)) (q (w 0x18e434c86870922 0x73c4cd8590959f 0xe840e886a10632 0x253c4ac499b8a5e) (w 0x17825edc4110f6a 0x16442d980790072 0xf140928137026a 0x25745ed86a10632))) (q (q (w 0x2f6e29783a10cce 0x249c35181d91239 0x13ac13a87c10482 0x2f6c2e8883304be) (w 0x1a1c34c8acf1336 0x187c31c86510922 0x1a62023c0470d4e 0x146a248c5d1138e)) (q (w 0x247613a84b708c2 0x8fa4cdc1c511fd 0x24e20ffc1a703fe 0xd544364acf84ea) (w 0x1a843c98a9309ae 0x7fa436c69d0cce 0xb9421041ff84ea 0x2ede1308bb68843))))) (q (q (q (q (w 0x180c5edc4630d0d 0x2f865da86a697bb 0x11c328872917ba 0xb241ef4be38c72) (w 0x2e1a164c3e907da 0x2ed2048c1df0122 0x21e20efc69d096e 0x135c4cb843f064e)) (q (w 0xf9433386a10f26 0x148c26f84f287bf 0x291c246837904c2 0x2f745f08b8d1756) (w 0x7fa1bcc61f0d4e 0x8d20ffc26109be 0x11cc17e8329118a 0x1a843c9859115a2))) (q (q (w 0x6fc0e281c310da 0xde434f816d03fe 0x77c1f28be1171a 0x18e43338be317ba) (w 0x1a9c02386030c3e 0xbfc15941df8ca2 0x8020ffc4710f6a 0x1fc4351437984ea)) (q (w 0x148e13a823e89e7 0x146a462c4df16d1 0x1940914bab97b6 0x76450e4be18356) (w 0x2f8e51c87890d3e 0x1ff430f852f1239 0x194402386030c72 0x2f960238bdc923b)))) (q (q (q (w 0x5b434f843d0f15 0x2fc00b81ad02d2 0x76c35081470a76 0x1be410281c50382) (w 0x2f94048890d050a 0x18e413a85eb0d36 0x77c02386030c3e 0x187c31c84f30a5e)) (q (w 0x1f2407686988123 0xa140cf823f0486 0x9d42f5869b0cca 0x52c0a7852f0c72) (w 0x2fe02386030c3e 0x2420a5c19f0509 0x1ca43fe869d017e 0x19443b2891d0d4a))) (q (w 0x2b4435040918c72 0x69c21a81bf038a 0xf5434f816d083e 0x1a745f182750796) (w 0x29f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(12,149741191130553662853720022738592315277346),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,48851583308845705665837686090501570600),(22,102816552321087),(32,1315899153751596966377522700900042364508717090),(33,119309226336310),(34,842273196212338751),(35,102266796630102),(36,1062952877964779659),(38,7158129430352400441490),(43,129758144512204),(66,114908562792582),(72,1116994974383783996),(74,65289816507427531120648328),(80,116009685147786),(95,460568705240346827181162692647),(107,458091013175300982749267083404),(129,14832328853),(149,4722659249284238778385),(160,6825871803763126665264),(161,2170465435547780508135207559380998),(162,194621209395299),(163,1819509228529057826),(165,316932297389292600005371453479),(167,23112771413856822515459530221687958306346557104166),(169,138548129792081),(170,1139547061341741273),(178,134156727894228),(179,127008761258150),(183,2028466290842674116885172300431366),(184,9150404786069051392062),(215,1117027414004564156),(216,102816082411659),(227,1080959577744613423),(229,6428512385377959864837309332134612997944034447855324468887584),(239,138550948839510),(249,506398982832490800655398712689931854708818),(250,11693407061299867299353064285535988140144779829274),(251,6309538634823738196015),(255,72845935070059668730036400),(295,6936818042713054355603),(305,4612095880082298912797),(306,50033685176349),(314,516155),(317,12483739711),(318,626464157735033522699033575480),(338,14794739153262386675778),(350,463914747386011655),(351,194621209362531),(352,304565289888218038842417283106),(353,13423403142),(354,842269347988684863),(356,7301964598591474088643648282755110),(360,517963990832963654),(362,136903225057464),(366,55616491349509745386061958),(371,4612167954171159003215),(372,139104597450940),(373,15705145547),(374,13691871370),(377,8966180596339903905878),(380,129207784546474),(398,128103306305670),(402,1080943081312215072),(408,16617195862012035674642712044056494086),(409,2332724719933924086383570313297926),(412,4243215057748501389391),(413,576522880616620064),(414,16242082003),(415,14228807826),(418,13724936103172250427444),(419,797172872199495712),(421,8855000164164052893756),(422,14564352146),(424,133605831123122),(444,4353697344563486015526),(447,10201538649),(448,9335137975472475209885),(453,16644776088),(454,1094478076094660755),(470,792729752825897095),(484,1040455770549117063),(487,194620672491619),(488,129204361674891),(489,846779546229465235),(491,1040432681274515591),(492,16242229475),(493,16242262243),(495,616565172479246244871398096982),(501,1117024664487215270),(503,129207784259722),(505,8117414157133615882380),(506,103366643761299),(515,8929066404872709161106),(516,13724936103172250435636),(528,3984978655114472939567),(537,1058470170803527855),(541,1639378441600868428),(564,15906709713),(576,8966180598543021744322),(584,702631916385992736),(585,837770698042949747),(586,562985691509096496),(591,16106790929),(592,4722776353868592947217),(606,2596457950851631942132952361041952),(608,133605831155925),(615,75264229494205337832972438),(634,563012081935450129),(637,136355885326525),(642,9335151509361906958493),(655,9039999098385983914163),(657,549472143847866410),(662,4169256928722756698144),(664,14351864145614343323654),(665,563012083009683516),(666,14942159955973048975366),(667,1747451634491129890),(668,1842027226665910306),(670,1769969632627982370),(671,1427696060947824674),(672,12064621030353373036610),(673,3187043),(674,846779546028261515),(675,8966135545502237212723),(677,6973445756352601653280),(678,4243161012903638130713),(679,15705358563),(680,2028466291749516060052333485178886),(681,3187015),(682,132504641470601),(683,576529477887721504),(684,15052993570294320398402),(685,121510599155912),(686,121509726724252),(687,9039481125597178724412),(688,124804368777350),(689,1035908187906162790),(690,1089951383434608754),(693,111608014168134),(694,66526628208720),(697,1080944184179867760),(699,1427417854162581457445396562946634865632149570),(701,702641815480746012),(702,1116972981198831736),(710,657604719695413264),(742,1053922586415644778),(752,6493974576207536177288),(767,1094478076094898330),(771,5132066197616877931740875460378811),(785,563010982424281168),(879,9335174029561080512725),(880,62127709175878),(881,15435964527),(882,121510599205058),(883,544997684231815238),(884,121504625459232),(885,38688024583651682209234961),(886,35667370426252419142180911),(887,1094503917638443208),(888,132506990280809),(889,138548934844507),(890,4722897968104921874491),(891,1080990364070625361),(892,544971292731129894),(893,6161744005855139651682),(894,15839617219),(895,119311240405195),(896,103366643802266),(897,1058448728514674830),(898,33249260347934903160397866),(899,35667370430758769427931215),(900,828762948495417479),(901,6309281903255759478822),(902,38689795484596856347287584),(903,131951865233501),(904,8855139778499468304443),(905,119305602301984),(906,453139857111976738960301637702),(907,576509136183959569),(908,62128312811537),(909,12483674175),(910,15704998011),(911,102266795728959),(912,15436030071),(913,16644882551),(914,1058449279075721355),(915,136351656632407),(916,16644489335),(917,3947882487389555646478),(918,102266258858047),(919,576527278596030496),(920,10805518416),(921,8965991420966902775942),(922,563014831990071358),(923,109962371203209),(924,873798943158386822),(925,1062978716488294539),(926,16980541611),(927,38690238206454625577926688),(928,1139543212648366288),(929,1139547611231568050),(930,851266649557827642),(931,80273610948694),(932,1058470169796796554),(933,4722659249834732945440),(934,138550948356154),(935,1056858),(936,80273610948698),(937,1134987379708313724),(938,80273610948672),(939,837749804301860922),(940,247613398103517356856889901090),(941,1040432131049119914),(942,6604632503404632440891),(943,138555109113975),(944,12214788160),(945,84122774093878),(946,136351656362041),(947,1135007169977966679),(948,1040432131183337622),(949,136351656386614),(950,1121496924475826326),(951,4722929496602459209788),(952,14315123807345938333762),(953,136351925067834),(954,58639839069356077190865030),(955,1139547611231617208),(956,103366643826827),(957,78624410157102),(958,102814740168794),(959,12215238719),(960,12214452287),(961,136355683164224),(962,136351656632384),(963,16241320000),(964,1139547611231699122),(965,1094504467595583658),(966,9298280537558256320614),(967,4501523518525920698394),(968,1139547611231748312),(969,1121524407836917846),(970,1139543210634641553),(971,2031745),(972,1121524411997741135),(973,131956831969391),(974,1040432130981970062),(975,1134992872366907451),(976,4612217506412718727230),(977,11677851712),(978,15503745190),(979,783706608773414958),(980,15435948118),(981,80273610948686),(982,1117025214578606256),(983,16241320039),(984,102816686727315),(985,842274297670213779),(986,132505715417264),(987,1090000867430719627),(988,9187564044322335940742),(989,15772238013),(990,38690238458686994794610744),(991,4611978786491785805853),(992,517946946456313882),(993,102265051635847),(994,4722659250934043238417),(995,6604483882421530288226),(997,1094477526070509718),(998,30575793745681680264998916001652392071),(999,38690238206454624839532573),(1000,139102986404017),(1001,616566985867561287265359986720),(1002,6973445756352803045408),(1003,571996609764109536384279568406),(1004,6530723898583773806624),(1005,1116976274834137143),(1006,36876480744837932821069866),(1007,9150422825756194070571),(1008,414381198463688733),(1009,129207784136843),(1010,1085497266260017296),(1011,129207784038539),(1012,33249260347934903160397838),(1013,38690090632502035633012768),(1014,1139543212648317098),(1015,38688024583653332080656413),(1016,4353949547791953354790),(1017,1139544862318485724),(1018,6309430548432681304111),(1019,139100838338653),(1020,12685009038),(1021,1085497268072218825),(1022,8255094843),(1023,12416393279),(1024,11745411207),(1025,35666521691354353029759001),(1026,1135040155125456974),(1027,1080959577744744497),(1028,15704383535),(1029,1116927895785627673),(1030,5571448169104866164774),(1031,702630265642000443),(1032,9335169523209855262903),(1033,74960964809927532383223956),(1034,9150670557827942711496),(1035,121510196502728),(1036,9298280542513307254996),(1037,453136230334535883080054685722),(1038,302093037177474007727421743159),(1039,139104597401788),(1040,68725382848541),(1041,132506923434129),(1042,8486326530506415587462),(1043,684627416971264024),(1044,9039481123398356762680),(1045,601702334265841999153923293240),(1046,1094477526070542490),(1047,9039481125597648486460),(1048,136355079987412),(1049,85767678812187),(1050,2064513),(1051,14564253830),(1052,15772180667),(1053,133605831188693),(1054,47152829718798713500336160),(1055,576511335677034521),(1056,553993337540182041),(1057,139104597016753),(1058,131949650640955),(1059,131949650641003),(1060,1094498968359362743),(1061,563016481593212990),(1062,544997684231471129),(1063,4243165518152532975645),(1064,127007620407462),(1065,16980541660),(1066,4464404833902378024992),(1067,4501537040870949789758),(1068,1085497266327126161),(1069,544999334170386520),(1070,100063276326966),(1071,62127709175822),(1072,292768064666468384),(1073,1121528813870252208),(1074,47834259185689),(1075,36876296263881448235851818),(1076,73448995856160252102754368),(1077,8523269556600267137170),(1078,9187307307803333148758),(1079,47833453879321),(1080,68725584248858),(1081,4722915986900672561199),(1082,4722915988552020713534),(1083,4353895520541424082966),(1084,1121528814205984976),(1085,75264524642109967362801817),(1086,292768064666533913),(1087,1085481871218172046),(1088,4722915982503162921015),(1089,9335174018564219273410),(1090,693638465322098830),(1091,693638465322098827),(1092,3800425643785434161174),(1093,4464643538427195088921),(1094,576529477887787040),(1095,9150670531986265079983),(1096,562985691509096473),(1097,1121530463808970968),(1098,12483674158),(1099,114907555790880),(1100,9335169523209518710842),(1101,4929066279031579971573345310703642),(1102,4722929497701635285054),(1103,576523981403512894),(1104,1058442681200525451),(1105,73450914385104509913620614),(1106,792729752423284875),(1107,576529477686001693),(1108,129205234262170),(1109,3948067152569081397327),(1110,576511335744413721),(1111,563014832191529022),(1112,1121530462130856089),(1113,576511335744413725),(1114,6863013050368828457018),(1115,1035929081647349934),(1116,576522880885129295),(1117,562985691509047338),(1118,4353895520541424107599),(1119,563016481593065532),(1120,50583440990233),(1121,75264635363083714307678358),(1122,562982942729912346),(1123,576511335677304857),(1124,123616834470152191827386402),(1125,68725584363552),(1126,563017029738184778),(1127,1044962122311205058),(1128,1094498966211616915),(1129,9335142504913780211913),(1130,121504625524816),(1131,1139547611231781084),(1132,8633778873259084210234),(1133,100617260572735),(1134,9298280542513844240568),(1135,138555110088899),(1136,1094477526137757862),(1137,88519276724304),(1138,1085497268139327633),(1139,127008760971335),(1140,38688024583651132520529945),(1141,101167352135815),(1142,1139547061341700271),(1143,116560246309013),(1144,1094477525197996179),(1145,6604483882421463040082),(1146,126455515504777),(1147,4722897968105995853886),(1148,4501487489728901693519),(1149,1085489020191482032),(1150,12550815898),(1151,562985691509030944),(1152,3948013104425213616154),(1153,4353827965996921970713),(1154,4722929497701635416126),(1155,4722897966455654572094),(1156,4722915986902551748670),(1157,4722915988552020582462),(1158,544971293200973849),(1159,9039454100151123722290),(1160,103366643826845),(1161,9187573055923462799573),(1162,124806851911818),(1163,517963990832963606),(1164,8117414157133615824923),(1165,596758433233332586776451547168),(1166,102266796040278),(1167,4243161012352271491098),(1168,133603012305043),(1169,136905372786896),(1170,596749969572003696644192960572),(1171,50033282474013),(1172,4722897970854976249918),(1173,824254399454986286),(1174,66498779238544706291056793),(1175,4722915986902954401854),(1176,9150620958851165175870),(1177,100066027626524),(1178,2028466291749552967052931537059858),(1179,5719040136093387677746),(1180,6825871803763126665248),(1181,129205234262194),(1182,4722897970854976380990),(1183,6825871803763126566944),(1184,132506990485703),(1185,4722897970854976012347),(1186,481935193277063238),(1187,1094503914685292727),(1188,9150368735829206351897),(1189,36876591452328370553708631),(1190,616567892008685805612539707424),(1191,9335174027911947329752),(1192,9187564043226314244290),(1193,132506923630768),(1194,1094503917571063974),(1195,517964540790063178),(1196,132506990485680),(1197,1062978719844114637),(1198,1139532215182966941),(1199,616566985867709920896671506464),(1200,76473745668182069678317762),(1201,9335115446472846041134),(1202,139103993299101),(1203,62128581632032),(1204,50583440990237),(1205,1094504467595583690),(1206,129758144512187),(1207,576509136184287257),(1208,9335115460773275992221),(1209,1085463728873414798),(1210,8375371313497579864114),(1211,783712107270357025),(1212,1643868843061608482),(1213,4501523518525920698442),(1214,5571448169104933314610),(1215,76473745654662473696542925),(1216,8375371313497647243314),(1217,1044962122311057582),(1218,138554908754137),(1219,6530723898583572480032),(1220,8929061901822569136274),(1221,1089973376754573478),(1222,1089998115900416135),(1223,119305602203680),(1224,7158142941701373878410),(1225,9187564044324886380738),(1226,1044962122311344322),(1227,1121515617918664857),(1228,9298280542513911234761),(1229,4612194960923368480800),(1230,139103993299146),(1231,123314123368387317909225538),(1232,139103993299131),(1233,1089974476467519658),(1234,842273746773524627),(1235,1139543212648169577),(1236,95663484682265),(1237,6862891427335936360480),(1238,463045192032726535539801505838),(1239,8966176093294126612654),(1240,87970997714971),(1241,797172872132362272),(1242,1053942376617959478),(1243,128655075172406),(1244,562999987106488352),(1245,846779546028163211),(1246,819741454247182390),(1247,6309281903255759478798),(1248,576508586428203033),(1249,6715191372307962970144),(1250,9150404751430072582169),(1251,576510785451458589),(1252,1058448728716075162),(1253,1094503917571096746),(1254,1058448728715903115),(1255,38689795484596856615723040),(1256,4722884457306845069371),(1257,4169459600052776476686),(1258,1058449279075868826),(1259,562985691509022737),(1260,1094503917571219669),(1261,72846377854976078946623630),(1262,132502896590990),(1263,11745411214),(1264,1085463728604979342),(1265,132506990543037),(1266,990879889489084564),(1267,4501487489728901668890),(1268,486447590205251631),(1269,8375371309098996416554),(1270,134156727894237),(1271,977396031527518352),(1272,139103993348283),(1273,453136230334535913870138818642),(1274,114912589840528),(1275,38688024583653881769361433),(1276,6899906535768877908119),(1277,873796744135131270),(1278,8966135548799832473746),(1279,35667554925223303646330918),(1280,8929066404873044705419),(1281,1040432681274695830),(1282,3549842628615114374820126641283122),(1283,132506721845419),(1284,8523413684433464967302),(1285,83568924041249),(1286,15772434634),(1287,1040450824424702118),(1288,130306960687260),(1289,38689795484595757036986400),(1290,4169256924873861890073),(1291,35667370430758767548620847),(1292,35667554925223303713710118),(1293,33248374904215516744040465),(1294,4501487472134567903279),(1295,127008760782983),(1296,508942495175229454),(1297,100615448510550),(1298,56523739197617067829280831),(1299,873799495061913738),(1300,84122774093914),(1301,139102986543292),(1302,56524034363536096271450254),(1303,36876591452328371157786674),(1304,1121528814205796553),(1305,1139547611231699156),(1306,139104597409979),(1307,139104597401787),(1308,9335174031210683580598),(1309,68725382955040),(1310,85766202204185),(1311,837755298839748666),(1312,62128313196576),(1313,132506923581610),(1314,12214788186),(1315,1099011915513610422),(1316,102266795933759),(1317,96768768688267),(1318,7158178974896976429231),(1319,414374600655503377),(1320,103366643761291),(1321,12617998475),(1322,7158129430351393734795),(1323,7158183480145401471146),(1324,873801694353686703),(1325,58639802166859630602739846),(1326,36876591452328370083913778),(1327,102814740168768),(1328,102816082608270),(1329,824256600088977543),(1330,126449139376192),(1331,1135043461848514738),(1332,96217066496064),(1333,12685009031),(1334,1040423333545902143),(1335,3800470679781707866150),(1336,1139543759182545066),(1337,873794544776372362),(1338,1085474174569595026),(1339,96218744406158),(1340,139103993348271),(1341,8120901696),(1342,1094503917638443174),(1343,63228026183744),(1344,576511335140163601),(1345,3948013102774872055822),(1346,96768768458891),(1347,576511334133530641),(1348,102816082509966),(1349,1094504467595583665),(1350,127008760971398),(1351,127008760971407),(1352,16644513855),(1353,1121530463808970936),(1354,6862733774409936920593),(1355,1139543212648366256),(1356,8486322025807343861903),(1357,1035927981665935530),(1358,96217066496016),(1359,409875948830457885),(1360,7158165463547801387146),(1361,3357699269219483623449),(1362,8929070911221920907410),(1363,16912711773),(1364,52594029222004884759052334),(1365,100067235774527),(1366,1139547611231781052),(1367,4058747614811778310161),(1368,55011733179175370830037024),(1369,842261101517365390),(1370,616567590700032047328494035089),(1371,12214550591),(1372,138550679928895),(1373,100065222320144),(1374,9335115465721481019580),(1375,132506923581615),(1376,131957033582809),(1377,1121530463741853880),(1378,117112015749264),(1379,15906234534),(1380,134705611301043),(1381,65289410570967669760229521),(1382,292768064398032928),(1383,6825871803762992439328),(1384,1121528814205984944),(1385,96768768688143),(1386,549504033107746878),(1387,1139544862318485692),(1388,36876591447815424607707186),(1389,35737819283481),(1390,8892285521561663324305),(1391,4722915986902954262575),(1392,139104060145757),(1393,9187528014428355788994),(1394,7969714099905612644415),(1395,74959009283906837427200087),(1396,136349643120727),(1397,16644243545),(1398,1135040155125456982),(1399,9150287688078612643899),(1400,9298212923638247186507),(1401,10201276494),(1402,1053925882802675799),(1403,1089954680358510679),(1404,96768768655499),(1405,56523739179593322934091839),(1406,12214517823),(1407,292188609947429303471884066854),(1408,4722659250934311682077),(1409,4722659250934244573213),(1410,8929260061856313491623),(1411,132506923163790),(1412,4612235521361185701980),(1413,549504033309188158),(1414,4612235521359776063548),(1415,4058765635258407272490),(1416,4058576456583313965070),(1417,66526359715872),(1418,508942495779250208),(1419,596758433233301061579059953696),(1420,4501487493027436552234),(1421,549504033309442110),(1422,1089999768187617414),(1423,8892389116999019921579),(1424,85771571306524),(1425,130303940485286),(1426,139104395952316),(1427,1135033558256771143),(1428,4501523517975896342554),(1429,1139547061408899260),(1430,14027415690),(1431,4243215056099166773312),(1432,101167351849095),(1433,139100905013276),(1434,75264635363083714307678375),(1435,130304745889970),(1436,133602945056915),(1437,8965941874773059559488),(1438,36573806464478319221088278),(1439,36876591447820373215297586),(1440,8670843516337842946223),(1441,4612194984015260254237),(1442,563012083009675324),(1443,563012081130143773),(1444,102815746990234),(1445,1094478076094898346),(1446,896317493198766215),(1447,1094477526137757831),(1448,1116976279062282272),(1449,1139547061408858300),(1450,465521978325812456370746581090),(1451,9298262511619103187123),(1452,103915594236043),(1453,129207784317098),(1454,1040432681274720431),(1455,576527278931632160),(1456,1135044011537268920),(1457,819743103312715800),(1458,824242304827080728),(1459,103366643802259),(1460,549472143847800858),(1461,128658296397871),(1462,481917598943272974),(1463,4243237584543737667631),(1464,9187564043226314096814),(1465,302093037177474016524588507191),(1466,569508637365048019613859307578),(1467,1139547611231748280),(1468,3947882487940049616922),(1469,4243215040154167599151),(1470,69520392784293677801554054),(1471,96768767647783),(1472,9187582063123052830896),(1473,83572547657757),(1474,517946396499173414),(1475,549472143847866394),(1476,7158165463547801428106),(1477,576527830432464955),(1478,16241319991),(1479,102266796662923),(1480,6826119564422446178474),(1481,7158165463547868733606),(1482,132502896590993),(1483,463918595744325646),(1484,414381198463688730),(1485,130307631538351),(1486,1067467471634702478),(1487,6936696433977169379421),(1488,8255332438),(1489,38690090632502035901489184),(1490,8744630492082187133098),(1491,4722915986902954631230),(1492,9150666051479267631279),(1493,4722915986901142323247),(1494,1117021915438833750),(1495,4722659249834733010976),(1496,562985691509096480),(1497,1121528813869990059),(1498,563014831989858363),(1499,4611978786491987329056),(1500,7584211030),(1501,15704383574),(1502,133605830836370),(1503,96218677100593),(1504,720662262310920334),(1505,292766965087731744),(1506,1080914493875806240),(1507,5050891947415882828187126878142496),(1508,601711703588734155495815700566),(1509,292768064599359517),(1510,119304595177489),(1511,977360291560603680),(1512,576525631207882811),(1513,126451287154774),(1514,1139547611231649980),(1515,1139547611231649981),(1516,4722884455657577627707),(1517,7449788463),(1518,11677851734),(1519,70726883363442707862773822),(1520,396187361749895503350904250406),(1522,102266796105814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076050,get4 s2076050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c34f84430f15 0x1ddc2d98a1d02d2 0x86411081fb047e 0x187c13a8667017e) (w 0x77c34e8be5029e 0x2fe31c80470c06 0xf3c23d834508fd 0x14dc29c85430af2)) (q (w 0x8020a7c21f0436 0x287411f814f0296 0x2fc3518b8d03c2 0x18e413a85eb0d36) (w 0x13b402386030c3e 0x2fe25d852f03be 0x1a8c0a5c3d51471 0x2fc27484e50d3e))) (q (q (w 0x18e448e869d0122 0x146a048c65103be 0x1ca4297827517ca 0x1be205fc6390ca2) (w 0x1ff405f414f82a2 0x2b6c2d940bf8c72 0x1a8426881c5132e 0x153c1f4843d07fe)) (q (w 0xecc1da81650796 0x199c24b8aad17aa 0x54423084b707ca 0x1a641a4839a833f) (w 0x14d4049847d0812 0x15e40b5823d002e 0x51c29c81a70356 0x1fc4103821f0502)))) (q (q (q (w 0x5440cf86a303c2 0x1a6c33284b708c2 0x96c27682750bd6 0x12ec12f85d104ba) (w 0xf544f4869e802f 0x10d41d981650796 0x1a7424b8aad17aa 0x24c5c68baa8127)) (q (w 0x96c2978275002e 0x2fc3fe825f0ba2 0x187c31c86510122 0x5e0ef80470c06) (w 0x220a023c8510ff5 0x24615782b11076 0x7aa05fcb8d0a35 0x126c2804147814e))) (q (q (w 0x67e21e847082d7 0x1a7a0edc35303fd 0xf5455f41df943a 0x146c5dc87a90d42) (w 0x18e413a84df0a5e 0x137c297827517be 0x6ea0fdc6870c72 0x8f603c81ff839e)) (q (w 0x12f40ac81370b22 0x1a641d381fb0e46 0x18e4130852f04ea 0x2e2a0fdc0170d4a) (w 0xb945cc42818a5e 0x221c03a8746868b 0x79c49b83498246 0x9d45d68a6703b2))))) (q (q (q (q (w 0x31c31c86a709be 0xf2c58c43cf802e 0xd24204c1e714ce 0x5b41728b9901ce) (w 0x4dc2c883cf0d3e 0x31c5da84bd024a 0x1a641d3890d0b66 0x7ec3018bdb0d0e)) (q (w 0x137c297801704ea 0x1a9431c86a704c2 0x1a641d388be83f7 0x7ec31c82610d46) (w 0x2a320fdc6a50d4e 0x64c21843cf87aa 0x11344c9441f830e 0x2b7225ec47108e6))) (q (q (w 0x14de25e84f3864e 0x1a9c130852f159d 0x14bc44b453b8c72 0xe9c47f81bf124a) (w 0x98426f852f0d32 0x14da2bcc6390d4e 0x38c06d81d506ae 0xd240788747006e)) (q (w 0x164411980c71242 0x4d409b85d10b66 0x199c2bc8125025e 0x2a122bcc01703f6) (w 0x7344908aa1153a 0xa1c47f8219037e 0x98429782750cce 0x5c2bc86a10c72)))) (q (q (q (w 0x266c30147c98d4e 0x1a8435386390f92 0x3c455045798af2 0x84c3ae83488f93) (w 0x164411980c71242 0x49409a81370b66 0x98426f82750af2 0x5c0fd86390d4e)) (q (w 0x1a9c13083468af3 0x2f6443643478c72 0x25644fa84308ebb 0x5dc2208b9508e2) (w 0x1d7241dc3470fe3 0x20ec34f83470a76 0x18e4297827508ca 0x180c2bc86a303f6))) (q (q (w 0x18e447f86a68ebb 0x2e4c2af8b349077 0xe9c29d883b037e 0x98429786670d32) (w 0x5c0fd86390d4e 0x1d7430185790d46 0x84457c89908abf 0x1a723aec1591406)) (q (w 0xd1c328483b93a2 0x21b423089d0868f 0x14bc13a83470a76 0x15e435181fb0c72) (w 0x14bc50986510abe 0x157c31c86a704c2 0x1f2409143478ca2 0x14ee06380791782)))))) (q (q (q (q (q (w 0x14bc13a83df1075 0x5c11986a30c72 0x18e413084df03be 0x8cc063821303b2) (w 0x1944d841df802e 0x9d41efc1ab0482 0x98426f81c50abf 0x14ec3018bdd03be)) (q (w 0x84c10a81d90292 0x16cc2c88233018e 0x4bc09a81370ba2 0x7ec2bc8347024a) (w 0x5c31c86670d4e 0x129c4a141df8ca2 0x1d7447641fb8d46 0x2b521a3c66703a2))) (q (q (w 0x26ca2bcc6a3094e 0x20ee31c87c98432 0x11c4428c9591579 0x199c225888f10db) (w 0x5a441c83b002e 0x77c3288883068e 0x1fbc2e843478d42 0x11bc4ac84cb0a0a)) (q (w 0x199c10c81d10896 0x1fbe297863904ea 0x1a82441c7af0a35 0x79c19f488f83a2) (w 0x121c3bb84850982 0x112c378433f892e 0x262c1e6814907d2 0x153c19f86a30f5e)))) (q (q (q (w 0x5c3ae869d08b2 0x1fc248ec69f0cce 0x223c48e47f183a2 0x1a841a387ef0fe2) (w 0x18e21a3c1df0ca2 0x146a3f7c52f130e 0x1c8c31c82750ffa 0x1a8a48ec52f0ffb)) (q (w 0x2eb428d4925894e 0x5640dd807d151a 0x1a6422a84eb1262 0x14bc31c82750d0e) (w 0x1d1a49bc83b002e 0x120c10b8a630186 0xf6c11c818909fe 0x2be40db8b2307d6))) (q (q (w 0x24c24a1c01702b2 0x13a4498c52f04ea 0x264622889878c72 0x1a7c4c8883b1285) (w 0x11940ef8651126e 0x8241dc603068e 0x8ac29e82c10a92 0x1a6c140828b045e)) (q (w 0x7e431c82750bd6 0x8620c852f002e 0x5142b48ba31191 0x8449884e50396) (w 0x17ac34d869d0e46 0x14bc0fc863904ea 0x8620c86a5002e 0x2eb435184e50501))))) (q (q (q (q (w 0x2ee40108ba907aa 0x119400b86030c72 0x13a45c5402189da 0x12fc38c41458d3e) (w 0x5140e785910516 0x9d4333875d037e 0x1144352852f0c72 0x1a7c4c880170d3e)) (q (w 0x77c328883b0042 0xbb2010c603068e 0x235c0c782f70e76 0x11140bb8431155a) (w 0x5643ec81b6828b 0x5dc216814507b2 0x18e413a8219088a 0x18e20e5c0170a5e))) (q (q (w 0x8ae5dc852f1716 0xb063bb8ac116ed 0x1a8c3d784e50455 0x1a7423286390582) (w 0x2f5416d895c8457 0x8aa25fc77716ee 0x25741dc422b8396 0x5640a2898a8a7b)) (q (w 0x51600b81cb0456 0x125c3c4873d1721 0x8ae4e886a28397 0x86400b87d90396) (w 0x18e413a852f08a2 0x72e34f869d0a9e 0x62455683db151d 0x1fbc0dd81b71646)))) (q (q (q (w 0x5c10c81cb02b2 0xf0c18f899e8397 0x7741b68539078e 0x101423d847909ae) (w 0xfa424683ff0806 0x19944c581491586 0x5c23285eb0d36 0x18e434e87af0d46)) (q (w 0x1a7416086a3079a 0x114431c84e908ca 0x1ddc0e78bce87d3 0xff401882c28807) (w 0x1d7420183db02ce 0x72c1f481591406 0xd1c01081450d3e 0x14bc00b86670c06))) (q (q (w 0x1eb2010c1df0ca2 0x2caa0a2c43d0f92 0x59e21e8a8b031e 0x67c4ac87d51579) (w 0x199c21e814502ce 0x864297863904ea 0x51438686a0828b 0x14bc31c82750432)) (q (w 0x14bc2a58638828b 0xba424188b682cf 0x6740c3818f0fda 0x1eb400b802103be) (w 0x77c21e8651028a 0x62459541458042 0x77c0a283d90fda 0x199c4ae883c828b))))))) (q (q (q (q (q (q (w 0xb0e19487fa8397 0x67c4ac81891579 0x10f43338a8b0f16 0x13942978baa868f) (w 0x5141a386a3094e 0x84352863904ea 0x59a0a2c65103be 0x115c48e4167838a)) (q (w 0x8432881450d42 0xfac0fb878a868f 0x18e413a83d5088a 0x7ec35081c508ae) (w 0x5143508457068e 0x1944297863904ea 0x516352802103be 0x10ea0fbc06b0d0d))) (q (q (w 0x11744c341fb92f2 0x10ea1f4c69f068f 0x100e4f4842305e2 0x7542c881f70351) (w 0x96c12f85d10702 0x14bc13a86670e96 0x101631c816d08ba 0x1526206832908e5)) (q (w 0x1a6441983a10689 0x1a1c159849b09fa 0x11c455e832704e2 0x152431c86670896) (w 0x6fc0e185910af2 0x13a43528275080a 0xfa431c869f08ba 0x117413a8018880b)))) (q (q (q (w 0x8bc145401982da 0x9740e282750032 0x1a8429783e51426 0x18e400b81f90d4a) (w 0xfa4202869b0bd6 0x77c32881450d3e 0x152c55640198042 0x8ac21e852f0c72)) (q (w 0x1a74297863904ea 0x2af41388490828b 0x6fc0cf89590626 0x14bc333843d028a) (w 0xba20a2c69d08c2 0x96c441822f892e 0x13a423082750e96 0x24e419f43e98c72))) (q (q (w 0xcfe00b863904ea 0x14e417885710875 0x28740ee89e90846 0x1a6c19f86a3079a) (w 0x118423284ed0bd6 0x70431c816d09d2 0xf3420141dd87d2 0x14e411785710d46)) (q (w 0x7040ee825b04ba 0x153c274816d07d2 0x1a7423081450d3e 0x14bc31c85eb0d36) (w 0x140a0a2c46509da 0x2a5c189818f0dd2 0x102c297843d0e82 0x112c56841dd828a))))) (q (q (q (q (w 0x8be31c874b037e 0xfdc2258941119d 0x97c2e8809307b6 0x102c0ee822f04b6) (w 0x18e4333814507ca 0x59c35041458a5e 0x843288019028a 0x2ab411541dd83be)) (q (w 0x18e413a869d088a 0x51435084570a5e 0x18e413a893e845f 0x135a12ec1c50a5e) (w 0x72c207825d0e26 0x8bc22285030742 0x714297863903ba 0x77c00c81450d42))) (q (q (w 0x8aa0e5c0210ca2 0x2440b241dd84ea 0x1a742a781dd092e 0x24635084570cce) (w 0x262a0eec1c51785 0x24c0d38149127e 0xf940ee825f0ba2 0x1a7c0b681670122)) (q (w 0x1a8422b81c50396 0x9d40108019028a 0x194429780170c72 0x55c0ff401983be) (w 0x2f0409180f10e8e 0x2562010c0c700f2 0x10f4281895d03aa 0x6ba049c6670123)))) (q (q (q (w 0x11144b284ff0902 0x9c429786670ffa 0x5c010860308c6 0x39c40d41458d0e) (w 0x69c03281490246 0x5b427482750e56 0x72e1a3860282cf 0xaca0eec2c312e1)) (q (w 0x39c224895d125a 0x1a845bc81dd0a92 0x59c0df81c50506 0x51434f816d0396) (w 0x31c31c82750cce 0x84301846304e2 0x16cc09b85910d0e 0x49409785d1026a))) (q (q (w 0x1ebc58d4145802e 0x12fc31c82750d3a 0x1a8433380170466 0x103c1c284d68397) (w 0x25744b241ff8466 0x24c0e581ff0457 0x1a1c23180170cce 0x1e4c0e281668127)) (q (w 0x1f7434e81ff119e 0x1a7c1ed816d05ca 0x8cc25f86a30126 0x118c34c814509d6) (w 0x1a1c13880210c06 0x17442d98591018e 0x4940978135026e 0x5c31c86670032)))))) (q (q (q (q (q (w 0x259a00cc1df0ca2 0x98446240218742 0x51621a84208127 0x1a4a0e5c06b1621) (w 0x1ab2117c6cd08b6 0x1a5212ec4db09ba 0xcfe1e183731502 0x1ac21a3caa7106a)) (q (w 0x12c436c43e989b2 0x118c44e44038956 0xd1e0928346880b 0x10ee36e83a70d65) (w 0x1faa2a5c153078d 0x223432945698386 0x2c0ab8b928ae3 0x17ae15a83fa8af3))) (q (q (w 0xf0a1a3c139068d 0x232c2c946e9954e 0x167c2ce8373024a 0xdcc4534347868e) (w 0xd1e09e83468e27 0x65c395c18d04a9 0x1f5626e889a8f93 0x72610f81c90515)) (q (w 0x1592134c53f04d1 0x12d425886c507ae 0x38424c88ee8a7f 0xf5417c47ef89aa) (w 0x111e22384308ffb 0x206e25c84b10c55 0x1b321f4c4dd07d1 0x173a419c4db09b2)))) (q (q (q (w 0xae4376483b84ce 0x132401887ee8ddb 0x132624183f907fa 0x116c36483d50da1) (w 0x99c0fa47ef88be 0x20f60bf857a83eb 0x220e2318a890039 0x12e408d85cf0a36)) (q (w 0x1f4c348488d84ee 0x226e23084570d1a 0x12e428d8a89003a 0x46c441826704ee) (w 0x20d425c82770a36 0x220e41a888d024a 0x1a22446c4631135 0x226e09285931502))) (q (q (w 0x226a462c99709a9 0x20d444184dd027a 0x220e08a8139068e 0x1bce37983b10ba5) (w 0x4f430e8a810b09 0x20d409286f31106 0x63c56848838272 0x54c1e2489b832e)) (q (w 0x2a9c41a8125027a 0x220e09c88831193 0x72487c90f09a9 0x1c2441e491d90e6) (w 0xdb4487483d8f66 0x24b60f288fc921f 0x24c636287d30da5 0x176c41e84b11239))))) (q (q (q (q (w 0x96c13382550b9e 0x13d42cd483d906a 0x12d425886b11262 0x2a2400e888d0a36) (w 0x20d4092811b0de6 0x8cc08a892d107a 0x2a042c144f5827a 0x4f43798a890c02)) (q (w 0x45427a82790236 0x1ac227ac835024a 0x137426c8115125a 0x138c35a44f589ea) (w 0x13d446446f38db6 0xd1e1a381391106 0x162227ac4dd0ca5 0xec441a8125150e))) (q (q (w 0x4f432f81390b96 0x120c1fc4347868e 0xdcc2ce483d9526 0x1a4219fc33f0786) (w 0x1cba441c45b08a2 0xea464c5dd1642 0xc642cc491d85be 0x1bca498c49f0b1e)) (q (w 0x118434643e987d2 0x20f249bc4630de7 0x88c101483d8816 0x24fe1ac8b569273) (w 0x7bc24c835709a9 0x62c0888099015e 0x12d4312494184aa 0x21cc37949438972)))) (q (q (q (w 0x12e431446f38a36 0x13742318ad492e3 0x16142c9858f0972 0x9ac4a049798b12) (w 0x1a224a0c347022a 0xf1c1d389878636 0xc6c2ab49918786 0xdd457985b51327)) (q (w 0x25e600e89791322 0xf141e1831b15e5 0xd4c16d83889337 0x2b6a4cfc4d509a6) (w 0x18bc2cf85c30386 0x5cc00e89790cbe 0x8d44a0810704aa 0xd1c08a8835024a))) (q (q (w 0x11608d8115008a 0x41e0b981cf0371 0x1124a0ca410c51 0x27142d340458276) (w 0x202c2d549798fb6 0x26442e147db8fb6 0x200e3ed88030afe 0x76440189c30c5d)) (q (w 0x264455d48038e4e 0x20d409288031572 0x4ec022834715d6 0x16e43e985bc808b) (w 0x99c28d845f08aa 0x16842e185ab09ba 0x200e1ba8af30b6a 0x2a9c41a81250786)))))))) (q (q (q (q (q (q (q (w 0x41c3bf480b868e 0xd1c08d813f1016 0x12e4558480b808a 0x2a9c41a81251016) (w 0x2a9c5a88045068e 0x20d41a38125008a 0x202e0bd8a42808b 0x16d42bf83a71335)) (q (w 0x4941ba85c30276 0x218a4c8c835068e 0xd545ab499b83aa 0x26c62058a9309ae) (w 0x232c1e3831b0b25 0x49409d89b39476 0x152a4e1c991106a 0x4944c889c30276))) (q (q (w 0x9e42d24991906a 0xdd440189c38b56 0x20842ed48038786 0x12c43c38af70db6) (w 0x4545538a891006 0xd1c09289910236 0x11602281e5106a 0x20d409d89b30a95)) (q (w 0x494374812515d6 0xd1c0228aeb106a 0x2f545088aac808b 0x138c27386cc8a97) (w 0xacc22485028dd3 0x11843f4444992ba 0x200e4df82548fd3 0x264636a843d0d9d)))) (q (q (q (w 0x6b24d9c26d166d 0x138434949bf80ca 0x9b445449c58d1e 0x1cae136872a93a3) (w 0x202422b843d0d21 0x12842e54a1188c6 0x128632786530b12 0xbec23889310789)) (q (w 0xe841ac81870772 0x9b428184ff04aa 0x11840a5868c9427 0x1a3a542c4631012) (w 0x1622543c68909ce 0x1cac5094ab19502 0x72e0e181ca9427 0x4e41a381251425))) (q (q (w 0x12f2509c13d022a 0xba40c3849d10a2 0x2146136872b04aa 0x1962560c36d0781) (w 0x14bc295864d10a2 0x284e5098347022a 0x2322567c26d1649 0x164a19fc33f0752)) (q (w 0xcfc35986210ad2 0x115c34848c9803a 0x88c2c24add88c6 0xa1c0e18b238b3a) (w 0x1e5c46442898512 0x232419f86529193 0x49409c813d0f2e 0x1ac2c448c99426))))) (q (q (q (q (w 0x1cac5a94b358c9e 0x9b459bc25303ca 0x23241a3811516a3 0x227c2e648c99426) (w 0xc9244fc5650ac6 0x4c01280e106da 0xee405882a910a2 0x140c27f817906b2)) (q (w 0x1ecc136872b04aa 0xc963bf87ff042a 0x1cae3d382790ea9 0x180430783390c11) (w 0xc945a84a138c0a 0x4e408a8119027a 0x4941a388c90efe 0x25c1ae80b0864b))) (q (q (w 0x167c1d38592868f 0x2e461ae88ee9193 0x2e8e2ec82670dad 0x2eb600e81c70515) (w 0x12425dac4d90d45 0x1a1c2c8831b0272 0x1942248c325024a 0xc9619284910a5e)) (q (w 0xd6423883270771 0x754174844b159e 0xc9609e83248923 0x2ee630182790ca1) (w 0x1f4a5e1c21909ad 0x1724321863f04ce 0x227431d4bcf8c92 0x18dc32484b908c6)))) (q (q (q (w 0x118c4404bd98c2a 0xc6c09c89aa97bb 0x26ae09286370b0e 0x4e40e18b030b9d) (w 0x174a5efc4630b1e 0x70c28d84eb0256 0x1bd42c9412b8972 0x4ae44a84b90256)) (q (w 0x16142e381c31605 0x2f7c44a81390256 0x225438d80191356 0xae450b412b864a) (w 0x4ae297812a942f 0x1a5c2e783b11119 0x1524377488d88c6 0x2f961e586ec97c7))) (q (q (w 0x194a095c13d0255 0xc6c09c85cb138e 0x196a4e3c1250c9e 0x2f9e2468497103a) (w 0x2b044498aaf0ca9 0x172c3a783a917ce 0x1964327831b0272 0x142c41a87970a56)) (q (w 0x4942c489c70a0e 0x185c3b08019112a 0x4f4192812b0c62 0x1d3e19289aa8257) (w 0xec413389cf179d 0x1d3a1d8c5c90c92 0xa7c0b2474f827a 0x1ddc24b84bf0706)))))) (q (q (q (q (q (w 0x271e3cf874a9357 0x1dda560c7b9152d 0x4f45ef4bcd979a 0x49409c89c6979f) (w 0x146c25a8594938f 0x137c09c8aa712be 0x271c40381c30b3e 0x271e09e8bcf024a)) (q (w 0x176a592c2711649 0x2f3428d8bdf8962 0x2f364e7825f0b02 0x2f365e68b030bb1) (w 0x97c2c08a1b0b9d 0x3a45c3474b8e96 0x70c2c0859304be 0x84c0a481d90e96))) (q (q (w 0x49409c8119042a 0x4ac3a78233179e 0x2f3e19288950e36 0x1ac418d898f0eed) (w 0x13ac27286890b26 0x8cc4e38125179e 0x1c6c00c812b0e9e 0x1d3e09e8325112a)) (q (w 0x9924c7c4df0d69 0x1c7428d49c786e6 0x173c1328688979f 0x2f9e34a83730272) (w 0x4e409e833f0c75 0x271c2c94be9824a 0x17724e3c59d0b02 0xc6c3988beb9606)))) (q (q (q (w 0x2fa45f38139138e 0xc9438d80190e9e 0xcfc2c94731827a 0x70c09e81250272) (w 0xc9400c88950e62 0x128219fc52f0e9e 0xcfc0928139027a 0x67c4ac89f48943)) (q (w 0x195a398c43d0862 0x5a40df873102da 0x52403581ad0356 0x4f432782150b12) (w 0x14ac11986590232 0x128428588350f2e 0x2254095833f0c62 0x852095c3250e36))) (q (q (w 0x6ac14581490432 0xc9620584d6835b 0x2d3c5de87790ac1 0x5a4588433f83ca) (w 0x1d3e25c8ad48943 0x189c1e1843d15c1 0xfda4e3c76b0c52 0x67a4fac29f0532)) (q (w 0x5ec4d14ae183aa 0x21a5f3c14b1623 0x5e40c38013006e 0x9ac0308255071a) (w 0xe0c2a54be98cce 0x1bbc4c24bed8eee 0x102c54984d7070a 0x223413386968ddf))))) (q (q (q (q (w 0x15845de488d8b9e 0x176a5f7c1e5169e 0x13843584bf18752 0x9525f9c6e90d5a) (w 0x2fde1368bf582f2 0x232a5fcc061021d 0x129c44e4bfb86e6 0x1a6435286a70d46)) (q (w 0xa1c3868ba2894f 0x25b63e4896c9747 0x38c06d835711dd 0x9540c5810891df) (w 0x9ac5fa4bfd84d6 0x94c392873297eb 0x85401288ee97ff 0x254a064c0c911d6))) (q (q (w 0x265c56548eb83aa 0x2ac1f983b512ba 0x2fe2477c06104e2 0x104426b4acb84e2) (w 0x227a5fcc9970566 0xa6c50689fd1412 0xa7414c800f0022 0x38a44fc29f0016)) (q (w 0x7fc16f88b7041e 0x135c26a849d0566 0x28aa600c233132e 0x262a515c271076a) (w 0x9c45158c01097e 0x12644c544bf8466 0xe0c26b84d50f72 0x263a601c2330a6e)))) (q (q (q (w 0x2fec323498f89d6 0x1b3a5fdc6490c76 0x52c30347df8fbe 0x1b5c36986cb092e) (w 0x301613689468c0f 0x15a248c3810921 0x9c45564c07853e 0xa0c4014c09888a)) (q (w 0x30c5de4c0b84b6 0x1fdc1cd40c38426 0x146a3fbc33508fa 0xf5c6014c0d8f2e) (w 0x2d5c26a4c038466 0x30461768430981f 0x1e9a609c4810a05 0x1ecc07980fb0192))) (q (q (w 0x2a0c3dd860a982b 0x13c028858304aa 0x194598872b00e2 0x18043028c150246) (w 0x1ffc3bf80c70f66 0x50a027c01d112a 0x50e10f821b0176 0x69c0ec8201040e)) (q (w 0x1aac2a78151177a 0x9e433486a90d32 0x4bc0fa4c158d5a 0x39c0798aa70ba6) (w 0x7d635a86690a5e 0x30545d3883d0d5d 0x228c10c81490d5a 0x3140ec8203040e))))))) (q (q (q (q (q (q (w 0x48c12982550166 0x118c13c852f03ea 0x2acc33584bb00de 0x1f3a41ec47700ca) (w 0x30562978ba7825e 0x3cc3928a290245 0x30665d385d2982f 0x20f426d86ad182e)) (q (w 0x1ad403282790a5e 0x306e4ca887a907b 0x1ad441e87a10d61 0x9e431d8a450c42) (w 0x1ab241ec68908c6 0x20842e98c17120a 0x18ec35a86b306e6 0x3076394852f0d32))) (q (q (w 0x118c13c8065107a 0x1e840fa483d8d12 0x1ad40d4816904aa 0x118c13c863b148a) (w 0x4ac027883d0d12 0x287c5ff41f58976 0xf5433580f3182e 0x1e843e785d28f43)) (q (w 0x4dc18d8b970d56 0x1e8635a82790a5e 0x3cc60b807517fd 0x164c60c87cf8cd6) (w 0xfa426d86ad0f42 0x14bc34c863b0d6a 0x20f434481f504f2 0x9520fac12b009e)))) (q (q (q (w 0x5a431d8c1d023e 0x1a2423182790352 0x4ac027883d03ea 0x80405e814283eb) (w 0x5a412881d9040e 0x50e13c84b9034e 0x1eaa3d0c27915a9 0x3cc3928123018a)) (q (w 0x4bc446483d9566 0x202431b883d0b9e 0x1d3c446c27908c6 0x3ec1764c1784f2) (w 0xcc41b883be9833 0xe6c4388337060a 0x19460b4331874e 0x21c62978906866f))) (q (q (w 0x17425f4c0f317d1 0x2e345f48c17974e 0x1a1c297869f10e2 0xd24062874697d3) (w 0x2fa460b80f30e4a 0xcdc343806b0b22 0x19455982790a5e 0xcdc44086a6866f)) (q (w 0x19444682790a5e 0x48c0bc8762866f 0x171a1a4c0f304aa 0x18bc2978349174e) (w 0x1c943b181228693 0xcdc1a44ba781e6 0x185219bc06504f2 0x223419b80190e9e))))) (q (q (q (q (w 0x7d4095804f04f2 0x20842e7433780ca 0x1a5c34a883d06e6 0xd2623188090d0e) (w 0x2b525f4c2790a35 0x21c43134c1d8692 0x308639487a0983f 0x1922611c0650692)) (q (w 0x1ca46118637080a 0x13c13c852f066e 0x1d4a19bc1f50256 0x1c940918405818a) (w 0xe62392cab301e6 0xdc418a83050aa2 0x208a182c3c3078a 0xdb430383998626))) (q (q (w 0x181e1e18967078a 0x2a9c34b86d10a5e 0x1012611c5df025e 0x2acc12a8123030a) (w 0x308c5af86dc880b 0x1c9455385df025e 0x1b4434b806b0b3e 0x138c27386a70c92)) (q (w 0x14bc032833709ba 0xcde0fa812b009e 0x200a612c4dd0f41 0x12e460b8c2781e6) (w 0x223413c852f184a 0x6a40bd8808982f 0x305c08f825502d2 0x2e9c2e34c1784f2)))) (q (q (q (w 0x30a62318c24974f 0x118c6134c2b8c3a 0xd841884c2d8c3a 0x9e461685c71042) (w 0x272a616c61d08c6 0xb8417286270942 0x30ac40d8943185a 0x200a615c61d08c6)) (q (w 0x30ac30f4803823e 0xd246124c17982e 0x287c45143498e52 0x1ef434948a387aa) (w 0x1a541b982231146 0x1a1c331861d0d1a 0x14bc23184611012 0x9540b481a90e52))) (q (q (w 0x305c1a4811f04a6 0x7d4095804f04f2 0x1e342f54349866e 0x524364885f0622) (w 0x9e417281430fd2 0x17ae23186830d7e 0xe741cd83330c0d 0xf0c1e2837102a6)) (q (w 0x1b4434b86bf0bea 0xd42644015802a 0x2ef452382190292 0xf5414581ab0106) (w 0x167c0a98b970d92 0x5427183e91846 0x39c07d812f0ea6 0x1c942028aa70bbe)))))) (q (q (q (q (q (w 0x118c13c852f1566 0x18bc34b85eb0da2 0x118c13c88030d4e 0x3cc60540158d2e) (w 0x1fac09782850bbe 0x1a5c23182790a5e 0x22cc2ef40358446 0x1b720a9c52f154e)) (q (w 0xd243178015006a 0xcdc0fa812b009e 0xd613c8870802b 0x18dc199c4630e69) (w 0x6430a86490972 0x13c13c81f5002a 0x4bc56640158256 0xcde23187a083eb))) (q (q (w 0x2e744cb846909a1 0xd2624b8aad089e 0xfba202cbf3066d 0x1aac1ec81510e16) (w 0x3ec5f3846304f2 0x48c0c28a288993 0xd2420284c904aa 0x164c3358a4500ca)) (q (w 0x7644be440580d6 0x174c07982530246 0x1acc1118acd025e 0x13c13c8a45080a) (w 0x101603286890256 0xc64510841b0619 0x2fcc24b82e90d5e 0x106e23186ad066e)))) (q (q (q (w 0x24ea264c4451559 0x27422f5cab303de 0x106c26485eb023e 0x309c2e9441b948a) (w 0x1acc1118acd025e 0x118c31084050836 0x4ac02782790d12 0x4bc09b8580880b)) (q (w 0xaac1a48bad0837 0x3cc5f6854b0432 0x9e429782e90f92 0x2ab424b812b009e) (w 0xaac08f87c88557 0x39c3fb42ab955a 0xc41b5812303fa 0x1a341fe8a8d056a))) (q (q (w 0x50c19a814902a2 0x1984345868f0d26 0x50e40486e907b6 0x175c09783a90609) (w 0xc1629786b70bde 0xe7c1ce833517e1 0x39c079830505ca 0x1b40378aa50dd2)) (q (w 0x1b60328ab30286 0xb9415a86e10f25 0x1a7434f83fd07f2 0x5440d4806d0d0e) (w 0x20241ed81a70292 0x2e340b4817b04f2 0x13c20282ab1346 0x20243d0406d8256))))) (q (q (q (q (w 0x175c11181f48287 0x139c0a143058d9e 0xc1613c80f3060a 0x1b3a1a4c80917d1) (w 0x2cc1a484e71272 0x9e429780650246 0x9540ec81690352 0x9e4404830504a6)) (q (w 0xfbc241881e860b 0xd26128825501f6 0x28443318c130d19 0x173a1cec46308c2) (w 0x1a5441e822303ea 0xd260bd83488a97 0x10140368729060a 0x27b22f5c12b009e))) (q (q (w 0x17be27f8501084e 0x245a2fac9290db1 0x176c1b987f703fa 0x69c3f5812f0ba2) (w 0x176a0fec2790a5e 0x88c0fe84e303ea 0x14bc07380f30bea 0x24a42b241f584f2)) (q (w 0x118c0fa8123018a 0x9e42978ab30a96 0xc144d1818502d2 0x28440d441f58e52) (w 0x5a40fa806516a6 0x9e403685eb1346 0x1b6202812b009e 0x5ec40d8c1f0c39)))) (q (q (q (w 0x101413c82ab1346 0x4ac027806d0c3e 0x187423188f683eb 0x4bc0328ba683fb) (w 0x5a458d89c70352 0xd2431589a309c6 0x7d439481fd0c4e 0x1014036861d08c6)) (q (w 0x4ac02782790a5e 0x1324494864480db 0x12e413c852f179e 0x6a6231863b0c2a) (w 0x7d631b8463179d 0xed431f8be500ad 0x118c22285030902 0x18dc13c852f113e))) (q (q (w 0x19120fec6150972 0x7d419b81fd09c6 0x88c566812f0b92 0x18dc31d81a90c8e) (w 0x1b400c86150972 0x13c13c852f002a 0x1e3c3a340158256 0x2a9c064877d0aca)) (q (w 0x95407380f301f6 0xfa40a481a702d2 0x31c404833f042a 0x1b611987b304f2) (w 0x8cc3d98a530a7d 0xf5c52980128353 0x1ebc0d486670d3a 0x6a611987b3067e))))))))) (q (q (q (q (q (q (q (q (w 0x118456e89b10d19 0x15841f741f588c6 0x3cc07d81fd8192 0x7d40d3816904aa) (w 0x31c10a82130292 0x9e411987b300da 0x3e40ae801280db 0x299c12987790a9e)) (q (w 0xc160f288df0f96 0xcfe12a87f50245 0x101620189250d49 0x31c18283e90286) (w 0x22a408f8c1c860b 0xc144a383e904f2 0x1b41828947080a 0xe844d9850280db))) (q (q (w 0xcd43fb839b03b2 0x1df42b28747060b 0x39c07980fb0192 0x6a43d98bf3067e) (w 0x1b413c82330556 0x4ac0278809018e 0x153c0ae8560867f 0x152e07c8bbd0a7f)) (q (w 0x7943e582530ef2 0x17d65f98ad48bd7 0x17ac303c80904f2 0xcfc2f58405018e) (w 0xcfe095804f018e 0x3cc07d824d03f9 0x7f606382130f66 0xcfc09582331152)))) (q (q (q (w 0x13c036833f1022 0x4bc1d8406d8256 0xcfe13c852f0b92 0xbec024892303ad) (w 0x221c05683b705fe 0x3c4084810f0246 0x31c490875700be 0x1912024c23307ae)) (q (w 0x18fc19f80490962 0x4ac0278035096a 0x190431d86370032 0x21c201ac01500da) (w 0x13c13c80350ee6 0x18dc31d86410256 0x2fb201ac01500da 0xcfe32280499356))) (q (q (w 0xec61198bcf0962 0xd41d88773120d 0x6413c852f0c82 0x1b431b84630c76) (w 0xd6095804f002a 0x1bc09180e70661 0x137423181ab00ca 0x14bc11982150292)) (q (w 0x31c31e85e304f2 0xcc631d86490c6e 0xefc2c383990c85 0x2fec1b981371616) (w 0x137419887730c8e 0x9e42978649074e 0xcfa198c6370c76 0x18ec119833709c6))))) (q (q (q (q (w 0xede19b86368733 0x944b2810301b5 0x31c10a80f10eae 0x172451f88b28207) (w 0x2f8431d852f0206 0x9e410a89210292 0x40e31b8463018e 0xf2c24182b90e29)) (q (w 0x28ac24080570c7e 0x11142e484ff0a06 0x40c10c8acd025e 0xdcc1db84e30c8a) (w 0x31c13c83990c8e 0x18d431b84630c76 0x8cc19f41038662 0xcc408187730962))) (q (q (w 0x540368019006a 0x2c2200ac12b009e 0x10fc42c4035886e 0xacc1a0804080db) (w 0xffc23983130652 0x12e44834103898e 0x1b2c35086910d5e 0x71413c852f0c52)) (q (w 0x2ad414f8b708663 0x2e345e48590867f 0xcfc4a143418972 0xd0430f85851036) (w 0x70c0df83310286 0x1ad427386d08663 0xcc6198833f84ba 0x2fe5f980bf0c51)))) (q (q (q (w 0xe6633184910b1d 0xede33a84910b2d 0xb945b887dd0d39 0x146a2f1c6990d46) (w 0x178c40d8bf31012 0x5a405f8399076e 0xaac4d183db17e6 0x6fc13c852f0662)) (q (w 0x13c40481c3038a 0xd0428d40bf8256 0x2fc30a86430e3a 0x7140df82790a5e) (w 0x13c40480150386 0x14bc0b840bf8256 0x50e39481428557 0x211c3654331867e))) (q (q (w 0x19ac24885928733 0x178c27383b68bc7 0x178e4da8620876f 0xcc40a183b70731) (w 0x13c0e181c5037e 0x2fc3948bcf0256 0x5413c852f1012 0x1bb205fc12b009e)) (q (w 0x12e439a41438972 0x18a436b86a10d5e 0xcc60e2827915ba 0x152412a8427119d) (w 0x1a3408f840b15a2 0x118444686630b1e 0x285c35543b788c6 0x95460c84308c7b)))))) (q (q (q (q (q (w 0x2f8a35bc17b0882 0x206c4a185850816 0x70c0df87a10682 0xd0456a46bf8662) (w 0xcc41db86bf0c3e 0xcc60e181bf04f2 0x1afe36b84dd0d5d 0x164c35bc06d0d6d)) (q (w 0x137435b859e8dd3 0x6fc19886bf0dd2 0x146a198c1c3038a 0x14bc56e86b78d7e) (w 0x1ba639481c504f2 0xcde39483370d11 0x1bb61ea844100ad 0x123c141c2830edd))) (q (q (w 0x1b437686931476 0x163c34683a706e6 0x118434386970d2a 0x1ba40e1852f08c6) (w 0xcdc155870b837e 0x4bc45342ab84f2 0x164c3e783730ba6 0x14bc35a86990d66)) (q (w 0x1bb603686ec8e2b 0x11bc21380f91779 0x7641ff825104a6 0x1bb4364814f098e) (w 0x167c36e822306e6 0x1c5426e86a70c5e 0x1ca437482ab07d2 0x70c0df852f0662)))) (q (q (q (w 0x2fc095804f002a 0xcc62648b108557 0x1b4a38acadd0f41 0x1abc38a84e30692) (w 0xcc60e283310e52 0x140c55e82fb180d 0x67c21e82d70693 0xaac1988725952e)) (q (w 0x540df812b009e 0xb5c55e42ab817e 0xb5e54b819f087a 0x18ec1a08c290c92) (w 0x185431a86430c6e 0x7140df80bf0556 0x4ac02780150386 0x1b4c2588906817f))) (q (q (w 0x1a4435086cb0bd6 0x1d400942ab8d5e 0x94c443812303c6 0x1b4c19a839b01ce) (w 0xe9c15589471072 0x1b5c35086af0d7e 0x9e42978643100e 0x48a198c0c7038a)) (q (w 0x5840648b3101e6 0x8cc10982151362 0x100c2fa4341818e 0x14bc2f58341094e) (w 0x942f044a7818e 0x8540b080c91662 0x146a2fac2331806 0x1c742fa86bf8ee6))))) (q (q (q (q (w 0x202425386350b0e 0x70c0df82790a5e 0x5405f8331018e 0x26fa253c12b009e) (w 0x954091814902d2 0x8cc1db81fd042a 0xf0a1dbc0c704f2 0xe9c24783730506)) (q (w 0x1a2434b86930d2a 0xa0e29784630d0e 0xfa413c852f0a36 0x251c1db8405128e) (w 0x37a1dbc1bf0386 0x265c5fc84d506ba 0x137435f848f8466 0x18ec324806d08c6))) (q (q (w 0xedc31a85870c6e 0x14bc0638331094e 0x540e181bf04f2 0xcc605f812b009e) (w 0x15ca155c0c70555 0x48c44381e300ea 0x138c18280e704a6 0xaac4a386d30962)) (q (w 0x190c40386a10d5e 0xaae06381c504f2 0xc1633384910b21 0xc1430381a90805) (w 0x31c0e181bf0bd6 0x1c741d886be8353 0x9e440481a90032 0x5405f83310556)))) (q (q (q (w 0x1c94095852f009e 0x14bc05f83310556 0x540df812b009e 0x2fe1118284802b) (w 0x137460a826b0ba5 0xaae02782790353 0xc161358b010bbd 0x9e429787150556)) (q (w 0x1a9a155c04f04b6 0x71435b4331913a 0x9e42978add0556 0x9ac2e742ab809e) (w 0x1a341d387d3025e 0x9e423184610d12 0x9e4297851b04b6 0xec443986968763))) (q (q (w 0xc121dbc2790a5e 0xedc0d4825b0a5e 0x225a0d4c04f04f2 0x177c182c471025e) (w 0x14bc1358197154e 0x13c0d481bf0762 0x221c03880d68763 0x126417684d501f6)) (q (w 0x265c0ca85370f76 0x19ac2c980d780da 0x1b421dbc4dd04ba 0x1a142cf84e701ae) (w 0xec41f483b70d6a 0xaac0d481bf0386 0x88c35940d7809e 0x88c34a41a98c42))))))) (q (q (q (q (q (q (w 0x30542e942ab8c3a 0xdcc0a943b189ba 0x54e1d886a70dba 0x14bc26e81a90509) (w 0x1c5413581528763 0xa120a9c2790dd2 0x9e429784630556 0x96c13c852f0a36)) (q (w 0x18bc05f86dc876f 0x100c12d83b08807 0x96c13c852f076e 0xede38588088763) (w 0xefc2ee83730ba1 0x11c418983c5025e 0x100e297826b032e 0x14bc19b83b70a35))) (q (q (w 0x40c355433784f2 0x164c376806d06e6 0x17b433486b30352 0x97446f86890d32) (w 0x14441f484dd09b2 0x6fc0e1852f066e 0x1ad41db87a08207 0x9640798aa684bb)) (q (w 0xacc1a884270ada 0x11bc23983130652 0x53c26381d907fe 0x1b44376806d0d92) (w 0xdcc12e83e909ce 0x1a1436e859f0446 0x40c353862f0d6a 0x54c1d881bf0386)))) (q (q (q (w 0x4ac027852f01ae 0x14cc31340d7802a 0x12e44a186290f16 0xbcc34e41039036) (w 0x187c5c684b70a66 0x65c0c481030d42 0x1a9a081c3a704b6 0x12dc30f414f8ece)) (q (w 0x1ca20a9c9430d3a 0x53c08181531136 0x35e00a80d7148a 0x14bc06b8bd90031) (w 0x35e095804f04f2 0x2182081c3a912cd 0x50c31f425d84f2 0x191451c814b0796))) (q (q (w 0x18ec30a871d09c6 0x9e4297851b08c6 0x2fc32342f388c6 0x96c13c852f05e6) (w 0x25a205fc6370c2a 0xc12179c5c9147e 0x9c40cb85c9147e 0x6fc0e286430a5e)) (q (w 0x9b400c863b017e 0x35c00a812b009e 0x6425c8614817f 0x5406b80bf04da) (w 0x201c4438572817f 0x6ac0e2834101af 0x52409180651662 0x84c10a81f50492))))) (q (q (q (q (w 0x9e411987b3018e 0x2fc00a812b009e 0x9240a48be08357 0x2b740a08213042a) (w 0x50612d82790a5e 0x504553818f0805 0x1c4a0a0c0c704d6 0x1b5c35086d5025e)) (q (w 0x100c0e2852f0bb2 0x5040df826b154e 0x54095804f0356 0x50600a826d017e) (w 0x18dc2318c250c75 0x1724097825c8357 0x192431a825b097e 0x504095804f0356))) (q (q (w 0x123a0fac015017e 0x190c2c382498f2a 0x7d40df81c50386 0x6ac32480c70c6a) (w 0x504095804f017e 0x18ec13882f283eb 0x19240fa864706e6 0x13c0a080190356)) (q (w 0x1b120d5c0150256 0x7d63d7869d0962 0x221a12ecbdf0ba1 0x17242c382f381e2) (w 0x190c4e7812f026e 0x24841eb87571136 0x12c4119863f0c8a 0x31c00c8773096a)))) (q (q (q (w 0x96c05f81ab0282 0x13c13c852f002a 0x2b406f40158256 0x23ac2c740bf8706) (w 0xe9c205895f026e 0x2b7434486970d1a 0x50623184611012 0x146a0d5c16d10cd)) (q (w 0x13c13c852f0282 0xc1600a898f0256 0xa1219bc12f0b9d 0xd4613083418a5e) (w 0xde403685490a8d 0xa0c0d2858f07aa 0x1a341a881bf0386 0x198c30e86970556))) (q (q (w 0x118c230880915ba 0x263c61041a584f2 0xec60f08ad886f3 0xde21dbc98f0a35) (w 0x13c00a8305034a 0x123440e43058256 0x187434984ff06f3 0x118c5428a110d12)) (q (w 0x19a43ac44038a22 0x13a213c6a90bda 0x129e09584918f42 0x139438e84c90d61) (w 0x13c20184a709d6 0x5411d80190256 0xdcc4144403860a 0x284434a82ab09fe)))))) (q (q (q (q (q (w 0x129e3d0852f08c6 0x14bc45c83a104f9 0x244357427d86e6 0x4dc2e9859304fa) (w 0x1a2413c8acd025e 0xb5c35740918cd6 0x24413ec1bf038a 0x1c7433586b30352)) (q (w 0xc1420184a709d6 0x8ec00c812b009e 0x1bbc34641a9802a 0x118c230880915ba) (w 0x14bc1db42d78466 0x4ac02782d704f2 0x23aa16bc1a9002a 0x5a444383ef07e2))) (q (q (w 0x764120823f01ce 0x8642c782150426 0x31c4dc8351026e 0x764533424184c2) (w 0xa0c0d183d5047e 0x1a341b982610482 0x2b7434486950d2e 0x9e423184611012)) (q (w 0x7641ef41a3931e 0x86410a82130292 0x68c28d423f850a 0x9e429782d7131e) (w 0x8ec00c812b009e 0xd92120c1a9002a 0xc6445c80410686 0x2af2020c2b906e6)))) (q (q (q (w 0x6bc141c87903fe 0x198c34684ff073a 0x1184508880915ba 0xb5e3d081af88c6) (w 0xc1633582490b25 0x92633a82490b2d 0x13ac27280490d61 0x8fa024c23305ae)) (q (w 0x5244df423f84f2 0x76407382170246 0x90e0b68a1d0486 0x22e41d084450a05) (w 0x120447a42d786e6 0x10f40aa850301c6 0x86410a82d70d5e 0x19ac344852f0122))) (q (q (w 0x19ac13e86b10d66 0x1e8427584e50e3a 0x90406381af0092 0x64095804f0352) (w 0x692024c0150476 0x1ab2048c1410346 0x146a0a0c6d1074e 0x9e4297898f0122)) (q (w 0x8ec00c812b009e 0xf2c0a14091802a 0xf2c246894a82ab 0x1a3444d8adc8347) (w 0x173a0d2c46308c2 0x1a541b9827104ca 0x642318689034a 0x110c46241a58476))))) (q (q (q (q (w 0x50c35541a989f2 0x1ac451c814b0796 0x139438e86890c42 0x8ec027849109d6) (w 0xe142ad87ba835f 0x1ac40d4877711ae 0x13ac272871d0cd6 0x6bc0638233047e)) (q (w 0x96c11d804f0a5e 0x6be31e86208353 0x6ba11fc1890859 0x10f454b8ad107fe) (w 0x13ac38e86890d5e 0x6fc11d852f17d2 0x92436541af838a 0x4425f85d88483))) (q (q (w 0x2b0435780d701d2 0x39c091802b0482 0x8ec13c8243170e 0x8540e181c5037e) (w 0x8cc063821303b2 0x13ac18286ae8483 0x70c0d780c70482 0x640d481bf038a)) (q (w 0x13c0d2825b0476 0x12140a384868353 0xf540c787ac828f 0x8fa0d7c43d047e) (w 0x10435583d5032e 0x1acc35881af0d5e 0x1c7434485ed0cd2 0x6a43d084eb09ca)))) (q (q (q (w 0x640248091034a 0x8ec095804f0a5e 0xd6429e4041802a 0x12627f850312b2) (w 0x206c2c2889f1569 0x582048c4b902a6 0x854138889b0192 0x69604880c70466)) (q (w 0x2484267834d0909 0x8cc24b8b770eee 0x18a436986c3018e 0x2b4455681f48353) (w 0x6a40d281af8896 0x69625884b50972 0xecc5cc80e90bb9 0x51427e42418742))) (q (q (w 0x1a54172849b0482 0x264424087f2828b 0x126c35981450d9e 0x16742a487950566) (w 0x1c8c20286810daa 0x12ac11d8279034a 0x5160e181c5037e 0x102c43d883707ed)) (q (w 0x9060fa83db131a 0x16540b0800b0be9 0x147a121c233042a 0xf5c54984d7106e) (w 0x84c12082430816 0x2832121c0c70466 0x1652124c29f0536 0x123c21f806d15a2)))))))) (q (q (q (q (q (q (w 0x24406382430492 0xbf40cd4243896a 0x3c404582730656 0x35c03880530096) (w 0x24840ff83d70ae6 0x1b4c36180c70466 0x9e412188070c52 0x6fc25884b50972)) (q (w 0x640a281c3038a 0x13c00a80410476 0x15f2025c12b0a5e 0x48c44380750812) (w 0x5b41728b9901ce 0x35e06386950d66 0xe9c06b86ed0d9d 0x101435986d50b3a))) (q (q (w 0x12c394875f0e46 0x7140df84ab0a1e 0x8ec00c81450386 0x14bc02780150082) (w 0x226c174404b8256 0x54c40d8145892e 0xd342a784848487 0x125c49087771526)) (q (w 0x2b82120c2330482 0x166a13ec595064e 0x9f45458879064e 0x119425884b5034a) (w 0x904124848f087a 0x8ac3a541a5818e 0xab40d2807f026e 0x5241208249091e)))) (q (q (q (w 0x90c0638233042a 0x145411d82790a5e 0xb944f58146834b 0x125c0a5862702da) (w 0x54c40d86210c3a 0x12e428785150476 0x9060b386cc8457 0x7c409788ef04b9)) (q (w 0x9e4297825b139e 0x972121c2330426 0x90c281895d1606 0x9e42978c010886) (w 0x8540fa81ff0476 0x166c120867d0466 0x1212120c0c70a2a 0x1ddc561834d07e2))) (q (q (w 0x90e24b892116ee 0x2f3406d80ab03e1 0x7fc03f81370076 0x90c0fa898d0482) (w 0x31c11982150426 0x14bc0d281a90456 0x143c28a823b04f2 0x1fe25884b50972)) (q (w 0x4dc2c281d50121 0x12e411d852f12be 0x20bc523409182a6 0x18a4299862707aa) (w 0x188413083a70122 0x14bc0a9814f1036 0x157a048c4b90a1e 0x52436481a584c2))))) (q (q (q (q (w 0x6960d286da8353 0x134c1c183f102c9 0xbe4159422b89aa 0x5a434286d10483) (w 0x59c2af81a704c2 0x8ac241849904f2 0x7640d481ff034a 0x8cc10a82130292)) (q (w 0x9e403f8091018e 0x12c425a850f0a2a 0x14bc1798bea80ff 0x24450d859c8123) (w 0xf5c49081490afa 0x31c34a8279042a 0x1241388bea8123 0x1a0429781d50f2a))) (q (q (w 0x1f142ce40498896 0x14bc04882190092 0x4dc010404984f2 0x3c4138859d021e) (w 0x24842be82f300be 0x1b54063869507ae 0xdc0c980868043 0x120c2be84ff00ea)) (q (w 0x31c10b83eb03ce 0x3bc05581088123 0xbcc048815d0afa 0x1c3409b859d00c2) (w 0x2fac010821904e2 0x9e429780490daa 0x12ac20287230a2a 0x12c03f8729018e)))) (q (q (q (w 0x13c00a823b0032 0x208a010c0410256 0xf5450682ed05ea 0x167417980d70d9e) (w 0x23fc09781370bba 0x12635983a7018e 0xbb417b89191731 0x28340c5818905c2)) (q (w 0x1b3c17983d507de 0x275c5f585330b3a 0x9841d380490daa 0x1acc06380210ebe) (w 0x1fc3948723080a 0x4ac02782790a5e 0x8ec00c84ab0a1e 0x560258041002a))) (q (q (w 0x140a010c0ed0a69 0x15c020c42b05ee 0x12e21e8049847e 0x102027c40b1835) (w 0x226c1414041847e 0x1ee44ae80c880ff 0x50a048cb7711ae 0x112c51a40c9879a)) (q (w 0x5ec3f640d7892e 0xab417a88148287 0x59e21e80570856 0x2cfa0d2c3d50285) (w 0x1f2421841a98962 0x10b211fc18500a2 0x7840d44243832e 0x51a124c4e7066a)))))) (q (w 0x92432d8797092e 0x185c31888f7106a 0x9f647b86528493 0x196406480d70cb5) (w 0x9f441a87970a56 0x185c32a854f0492 0x194c32787610ca2 0xc98cae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725388294),(10,11678195777),(11,12483739734),(12,1523798),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,1002758937318790204283200618502),(22,102816552321087),(26,4612235521361185693788),(32,1139540463869247693),(33,119309226336310),(34,1135009922448367703),(35,1085497268072161446),(36,139104060530914),(37,139104396075234),(38,7158129430352400441490),(39,75264524642109965886406809),(43,129758144512204),(54,1085496716571312273),(63,626472924403067049811759259801),(66,114908562792582),(72,23112771413866627884345995808522365125238145155225),(73,562985691508981786),(74,65289816507427531120648328),(80,116009685147786),(95,75263491412736369298186390),(97,8966135534505979953305),(100,70730646769445322730487855),(129,508956790973792285),(131,102816082436238),(149,11678261401),(160,138554169442397),(161,1139543212648317115),(162,1139547611231822055),(163,1099011914909302966),(165,9335174031210683621558),(167,138550679928951),(169,15436529783),(170,68610599010745017442951215),(178,134156727894228),(179,9335169526511544615138),(181,1139544311153205436),(183,2028466290842674116885172300431366),(184,9150404786069051392062),(207,1139543212648169648),(209,74055081822709534530691159),(210,9335147008513407770811),(212,36876480731324933842026546),(213,302090618993716823948098232367),(214,30409133081966396258690910418658131982),(215,9335174030108017426551),(216,102816082411659),(227,1080959577744613423),(228,38688024583651132050767889),(229,4058639516323945988113),(237,8892326058356624605360),(238,626470506366937841476809498769),(239,16912957526),(249,506398982832490800655398712689931854708818),(250,16242229367),(251,47282154250255),(253,307042983687564127608225726498),(254,71031291813405978875093145),(255,1121523314298642585),(277,75264635376620351780085913),(279,133056611369071),(286,11745411217),(287,1058448727105200267),(288,8670987644720930898090),(289,129207784415402),(295,6936818042713054355603),(302,133051376918556),(305,4612095880082298912797),(306,50033685176349),(308,307039355139028688265290203164),(314,516155),(317,12483739711),(318,4722897968105995632702),(320,549504033107746875),(324,5030488235405966308936566201245728),(338,14794739153262386675778),(341,1116992768381034553),(350,463914747386011655),(351,194621209362531),(352,9335174031211019157688),(353,1085497268072161425),(354,842269347988684863),(356,7301964598591474088643648282755110),(360,517963990832963654),(362,136903225057464),(366,55616491349509745386061958),(371,4612167954171159003215),(372,139104597450940),(373,15705145547),(374,13691871370),(377,707149264204210315),(398,128103306305670),(402,1121528813870317752),(408,76167049533689742928560190),(409,4612217493216498794543),(411,85767141990433),(412,4243215057748501389391),(413,576522880616620064),(414,16242082003),(415,16913350779),(416,292768064666533936),(418,3948017612972643278874),(419,134700644655253),(420,9335115480015736209596),(421,8855000164164052893756),(444,606627495841284146276619214903),(447,10201538649),(448,9335137975472475209885),(453,16644776088),(454,1094478076094660755),(460,131957099815024),(470,792729752825897095),(472,302093037140503958386337341495),(484,1040455770549117063),(487,1094503917570801798),(488,129204361674891),(489,846779546229465235),(491,1040432681274515591),(492,16242229475),(493,16242262243),(500,16913416315),(501,1117024664487215270),(503,129207784259722),(505,8117414157133615882380),(506,103366643761299),(514,16644980855),(515,8929066404872709161106),(525,85771571175457),(527,15772238001),(528,3984978655114472939567),(531,3320792277422692532264),(537,1058470170803527855),(541,138555109081181),(547,129206375235754),(548,76473450376141908490027165),(564,15906709713),(583,616566984871896539324799459478),(585,837770698042949747),(586,562985691509096496),(591,16106790929),(592,6309281904905026920462),(606,9187564032779745771696),(608,133605831155925),(612,1139547611231772860),(633,1085484072456175761),(634,8389615680),(637,136355885326525),(642,9335151509361906958493),(657,549472143847866410),(662,4169256928722756698144),(664,14351864145614343323654),(665,563012083009683516),(667,9187564032778806100113),(668,1842027226665910306),(669,480376352582726368486849978513),(671,8634098644228005576842),(672,12064621030353373036610),(673,3187043),(674,846779546028261515),(676,1085494517279621265),(677,601709588153048809574619111562),(678,4243161012903638130713),(679,15705358563),(680,2028466291749516060052333485178886),(681,3187015),(682,132504641470601),(683,576529477887721504),(684,15052993570294320398402),(685,121510599155912),(686,121509726724252),(688,124804368777350),(689,1035908187906162790),(690,1089951383434608754),(692,316949222461456675905573486609),(693,111608014168134),(696,576529477686263840),(697,1080944184179867760),(699,1427417854162581457445396562946634865632149570),(700,828762948562706567),(701,702641815480746012),(702,1116972981198831736),(710,657604719695413264),(742,1053922586415644778),(752,6493974576207536177288),(753,128655075270710),(759,9335151513212546416811),(767,1094478076094898330),(785,563010982424281168),(879,9335174029561080512725),(880,62127709175878),(881,15435964527),(882,121510599205058),(883,544997684231815238),(885,38688024583651682209234961),(888,132506990280809),(889,8486078801736825815087),(890,4722897968104921874491),(891,1080990364070625361),(892,544971292731129894),(893,6161744005855139651682),(894,15839617219),(895,119311240405195),(896,103366643802266),(897,1058448728514674830),(898,33249260347934903160397866),(899,35667370430758769427931215),(900,828762948495417479),(903,131951865233501),(904,8855139778499468304443),(907,576509136183959569),(908,62128312811537),(909,12483674175),(910,15704998011),(911,102266795728959),(912,15436030071),(913,16644882551),(914,1139543212648005808),(915,136351656632407),(916,16644489335),(917,783706608773414975),(918,102266258858047),(919,576527278596030496),(920,9335137998011658223760),(921,8965991420966902775942),(922,563014831990071358),(923,109962371203209),(924,873798943158386822),(925,1062978716488294539),(926,16980541611),(927,38690238206454625577926688),(928,1139543212648366288),(929,1139547611231568050),(930,851266649557827642),(931,80273610948694),(932,1058470169796796554),(934,138550948356154),(935,4501500997777259741239),(936,80273610948698),(937,1134987379708313724),(938,80273610948672),(939,837749804301860922),(941,1040432131049119914),(942,8523269561548874842287),(944,12214788160),(945,84122774093878),(946,136351656362041),(948,1040432131183337622),(949,136351656386614),(950,1121496924475826326),(952,14315123807345938333762),(953,136351925067834),(954,58639839069356077190865030),(955,1139547611231617208),(957,78624410157102),(958,102814740168794),(959,12215238719),(960,12214452287),(961,136355683164224),(962,136351656632384),(963,16241320000),(964,1139547611231699122),(965,1094504467595583658),(966,9298280537558256320614),(967,4501523518525920698394),(968,1139547611231748312),(969,1121524407836917846),(970,1139543210634641553),(971,2031745),(972,1121524411997741135),(973,131956831969391),(974,1040432130981970062),(975,1134992872366907451),(977,11677851712),(978,15503745190),(979,783706608773414958),(980,15435948118),(981,80273610948686),(982,1117025214578606256),(983,16241320039),(984,102816686727315),(985,842274297670213779),(986,132505715417264),(987,1090000867430719627),(989,15772238013),(991,4611978786491785805853),(992,517946946456313882),(993,102265051635847),(995,6604483882421530288226),(996,15906332826),(997,1094477526070509718),(998,30575793745681680264998916001652392071),(1000,139102986404017),(1002,601692661014597148005957599258),(1003,571996609764109536384279568406),(1004,6530723898583773806624),(1005,136349642858551),(1006,36876480744837932821069866),(1007,9150639005139001606187),(1008,414381198463688733),(1009,129207784136843),(1010,1085497266260017296),(1011,129207784038539),(1012,3800308532600855977998),(1013,38690090632502035633012768),(1014,1139543212648317098),(1015,9298253512661957206095),(1016,16175161519),(1017,1139544862318485724),(1020,12685009038),(1021,1085497268072218825),(1022,1094503917571121322),(1023,12416393279),(1024,11745411207),(1026,1135040155125456974),(1028,15704383535),(1029,132506923581627),(1030,5571448169104866164774),(1031,702630265642000443),(1033,74960964809927532383223956),(1035,121510196502728),(1036,9298280542513307254996),(1040,68725382848541),(1041,132506923434129),(1042,8486326530506415587462),(1043,684627416971264024),(1045,601702334265841999153923293240),(1046,1094477526070542490),(1048,136355079987412),(1049,133056611459195),(1050,2064513),(1051,14564253830),(1052,15772180667),(1053,702630266581557309),(1055,576511335677034521),(1056,553993337540182041),(1057,139104597016753),(1058,131949650640955),(1060,1094498968359362743),(1061,563016481593212990),(1062,544997684231471129),(1063,4243165518152532975645),(1064,9335174030108420169882),(1065,16980541660),(1066,4464404833902378024992),(1067,4501537040870949789758),(1069,544999334170386520),(1070,100063276326966),(1072,292768064666468384),(1073,1121528813870252208),(1074,47834259185689),(1076,73448995856160252102754368),(1077,8523269556600267137170),(1078,9335137998562622144688),(1079,47833453879321),(1081,4722915986900672561199),(1082,4722915988552020713534),(1083,4353895520541424082966),(1084,1121528814205984976),(1086,292768064666533913),(1087,1085481871218172046),(1088,4722915982503162921015),(1089,16107036779),(1090,693638465322098830),(1091,693638465322098827),(1092,3800425643785434161174),(1093,4464643538427195088921),(1095,97318524026966),(1096,562985691509096473),(1097,1121530463808970968),(1098,12483674158),(1099,114907555790880),(1100,9335169523209518710842),(1101,136905372786877),(1102,4722929497701635285054),(1104,1058442681200525451),(1106,792729752423284875),(1107,576529477686001693),(1109,3948067152569081397327),(1110,576511335744413721),(1111,563014832191529022),(1112,1121530462130856089),(1114,6863013050368828457018),(1115,1035929081647349934),(1117,562985691509047338),(1118,4353895520541424107599),(1119,563016481593065532),(1120,50583440990233),(1121,75264635363083714307678358),(1123,576511335677304857),(1124,138548129538064),(1125,68725584363552),(1126,563017029738184778),(1127,1044962122311205058),(1128,1094498966211616915),(1129,9335142504913780211913),(1130,121504625524816),(1131,1139547611231781084),(1132,8633778873259084210234),(1133,100617260572735),(1134,9298280542513844240568),(1135,138555110088899),(1136,1094477526137757862),(1137,88519276724304),(1138,1085497268139327633),(1139,127008760971335),(1140,38688024583651132520529945),(1142,1139547061341700271),(1144,1094477525197996179),(1145,6604483882421463040082),(1147,4722897968105995853886),(1148,4501487489728901693519),(1149,1085489020191482032),(1150,12550815898),(1152,3948013104425213616154),(1153,4353827965996921970713),(1154,4722929497701635416126),(1155,4722897966455654572094),(1156,4722915986902551748670),(1157,4722915988552020582462),(1158,544971293200973849),(1159,616549754653358691810852618290),(1160,103366643826845),(1161,9187573055923462799573),(1162,124806851911818),(1163,517963990832963606),(1165,596758433233332586776451547168),(1166,128102769434758),(1167,4243161012352271491098),(1168,133603012305043),(1169,136905372786896),(1171,50033282474013),(1172,4722897970854976249918),(1173,824254399454986286),(1174,133603213631642),(1175,4722915986902954401854),(1176,16107307089),(1177,100066027626524),(1178,2028466291749552967052931537059858),(1179,15435948079),(1182,4722897970854976380990),(1183,9298262516566905512115),(1184,8855256858896579870752),(1185,126456051982423),(1186,481935193277063238),(1187,1094503914685292727),(1188,9150368735829206351897),(1189,36876591452328370553708631),(1190,616567892008685805612539707424),(1191,9335174027911947329752),(1192,9187564043226314244290),(1193,132506923630768),(1194,1094503917571063974),(1195,517964540790063178),(1196,132506990485680),(1197,1062978719844114637),(1198,1139532215182966941),(1199,616566985867709920896671506464),(1200,76473745668182069678317762),(1201,9335115446472846041134),(1202,139103993299101),(1203,62128581632032),(1205,1094504467595583690),(1206,129207784399002),(1207,576509136184287257),(1208,1080963974113919063),(1209,1085463728873414798),(1210,8375371313497579864114),(1211,783712107270357025),(1212,1116992773347090489),(1213,4501523518525920698442),(1215,76473745654662473696542925),(1216,8375371313497647243314),(1217,1044962122311057582),(1218,138554908754137),(1219,6040461329),(1220,8929061901822569136274),(1221,1089973376754573478),(1222,1089998115900416135),(1223,16912441403),(1225,4722929482856147451921),(1226,1044962122311344322),(1227,1121515617918664857),(1228,9298280542513911234761),(1229,1121528813870252177),(1230,139103993299146),(1231,1121530462466408600),(1232,139103993299131),(1233,1089974476467519658),(1234,842273746773524627),(1235,1139543212648169577),(1236,95663484682265),(1238,463045192032726535539801505838),(1239,8966176093294126612654),(1243,128655075172406),(1245,846779546028163211),(1246,819741454247182390),(1248,576508586428203033),(1249,95667712679960),(1250,133056611442766),(1252,1058448728716075162),(1253,1094503917571096746),(1254,1058448728715903115),(1255,38689795484596856615723040),(1256,139103993028762),(1257,4169459600052776476686),(1258,1058449279075868826),(1260,1094503917571219669),(1261,72846377854976078946623630),(1262,132502896590990),(1263,11745411214),(1264,1085463728604979342),(1265,132506990543037),(1266,990879889489084564),(1267,4501487489728901668890),(1268,486447590205251631),(1270,134156727894237),(1271,977396031527518352),(1272,139103993348283),(1273,453136230334535913870138818642),(1274,15571148995),(1275,38688024583653881769361433),(1276,6899906535768877908119),(1277,873796744135131270),(1278,8966135548799832473746),(1279,35667554925223303646330918),(1280,8929066404873044705419),(1281,1040432681274695830),(1282,3549842628615114374820126641283122),(1283,132506721845419),(1284,8523413684433464967302),(1285,83568924041249),(1286,15772434634),(1287,1040450824424702118),(1288,139104126623791),(1289,8929260055253136105518),(1290,4169256924873861890073),(1291,292187098568775833105761493039),(1292,35667554925223303713710118),(1294,4501487472134567903279),(1295,127008760782983),(1297,100615448510550),(1298,56523739197617067829280831),(1299,873799495061913738),(1301,16980222109),(1302,56524034363536096271450254),(1303,36876591452328371157786674),(1304,1121528814205796553),(1305,1139547611231699156),(1307,139104597401787),(1308,9335174031210683580598),(1310,85766202204185),(1311,837755298839748666),(1312,62128313196576),(1313,132506923581610),(1314,12214788186),(1315,1099011915513610422),(1316,102266795933759),(1317,96768768688267),(1318,7158178974896976429231),(1319,414374600655503377),(1320,103366643761291),(1322,7158129430351393734795),(1323,7158183480145401471146),(1324,873801694353686703),(1325,58639802166859630602739846),(1326,36876591452328370083913778),(1327,102814740168768),(1328,102816082608270),(1329,824256600088977543),(1330,126449139376192),(1331,1135043461848514738),(1332,96217066496064),(1333,12685009031),(1334,1040423333545902143),(1335,3800470679781707866150),(1336,1139543759182545066),(1337,873794544776372362),(1338,1085474174569595026),(1339,96218744406158),(1340,139103993348271),(1341,8120901696),(1342,1094503917638443174),(1343,63228026183744),(1344,576511335140163601),(1345,3948013102774872055822),(1347,15704481870),(1348,102816082509966),(1350,127008760971398),(1351,127008760971407),(1352,16644513855),(1353,1121530463808970936),(1354,6862733774409936920593),(1356,8486322025807343861903),(1357,1035927981665935530),(1358,96217066496016),(1359,409875948830457885),(1360,7158165463547801387146),(1361,3357699269219483623449),(1363,16912711773),(1364,52594029222004884759052334),(1365,100067235774527),(1366,1139547611231781052),(1367,4058747614811778310161),(1368,5313238804563491291168),(1369,842261101517365390),(1371,12214550591),(1372,138550679928895),(1373,100065222320144),(1374,9335115465721481019580),(1375,132506923581615),(1378,117112015749264),(1379,15906234534),(1380,134705611301043),(1381,9335043381186522202257),(1382,292768064398032928),(1383,139104395952315),(1384,1121528814205984944),(1385,96768768688143),(1387,1139544862318485692),(1388,36876591447815424607707186),(1389,35737819283481),(1390,16107036719),(1391,4722915986902954262575),(1392,1139543212648169617),(1393,9187528014428355788994),(1394,7969714099905612644415),(1395,74959009283906837427200087),(1396,136349643120727),(1397,16644243545),(1398,1135040155125456982),(1399,9150287688078612643899),(1400,9298212923638247186507),(1401,10201276494),(1402,1053925882802675799),(1403,1089954680358510679),(1404,96768768655499),(1405,56523739179593322934091839),(1406,12214517823),(1407,292188609947429303471884066854),(1410,8929260061856313491623),(1411,132506923163790),(1413,549504033309188158),(1414,4612235521359776063548),(1415,4058765635258407272490),(1417,66526359715872),(1418,508942495779250208),(1419,596758433233301061579059953696),(1420,4501487493027436552234),(1422,1089999768187617414),(1423,8892389116999019921579),(1424,85771571306524),(1425,9150404794861318774800),(1426,139104395952285),(1427,1135033558256771143),(1428,4501523517975896342554),(1429,1139547061408899260),(1430,14027415690),(1431,4243215056099166773312),(1432,101167351849095),(1433,139100905013276),(1434,79169132552207),(1435,9335169497371264868506),(1436,133602945056915),(1437,8965941874773059559488),(1438,36573806464478319221088278),(1440,8670843516337842946223),(1441,4612194984015260254237),(1442,563012083009675324),(1443,563012081130143773),(1444,102815746990234),(1445,1094478076094898346),(1446,896317493198766215),(1447,1094477526137757831),(1448,1139547057717436570),(1449,1139547061408858300),(1450,465521978325812456370746581090),(1451,9298262511619103187123),(1452,103915594236043),(1453,129207784317098),(1454,1040432681274720431),(1455,576527278931632160),(1456,1135044011537268920),(1457,819743103312715800),(1458,824242304827080728),(1459,103366643802259),(1460,549472143847800858),(1461,128658296397871),(1462,481917598943272974),(1463,4243237584543737667631),(1464,9187564043226314096814),(1465,302093037177474016524588507191),(1466,569508637365048019613859307578),(1467,1139547611231748280),(1468,3947882487940049616922),(1469,4243215040154167599151),(1470,69520392784293677801554054),(1471,96768767647783),(1472,9187582063123052830896),(1473,83572547657757),(1474,517946396499173414),(1475,549472143847866394),(1476,7158165463547801428106),(1477,576527830432464955),(1478,16241319991),(1479,102266796662923),(1480,134702188167317),(1481,7158165463547868733606),(1482,132502896590993),(1483,463918595744325646),(1484,414381198463688730),(1485,130307631538351),(1487,6936696433977169379421),(1488,8255332438),(1489,5111761478491907553588130760482848),(1490,8744630492082187133098),(1492,9150666051479267631279),(1493,4722915986901142323247),(1495,4722659249834733010976),(1496,562985691509096480),(1497,1121528813869990059),(1498,133049296576598),(1499,4611978786491987329056),(1500,11677646911),(1501,15704383574),(1502,133605830836370),(1503,96218677100593),(1504,720662262310920334),(1505,136904768684089),(1506,1080914493875806240),(1507,5050891947415882828187126878142496),(1509,292768064599359517),(1512,576525631207882811),(1513,126451287154774),(1514,1139547611231649980),(1515,1139547611231649981),(1517,7449788463),(1518,38690127625078721172922415),(1527,8965959894120512241802),(1529,16242262139),(1530,102814874550411),(1531,139100771532939),(1534,842261101785858196),(1535,601709890642780653209114591366),(1536,5132066185525811697936642084176025),(1538,1139544312159625399),(1540,1139547611231772829),(1542,1116959785716924478),(1543,623997043402050974995499638963),(1544,1062978718367301770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a010c0eb0041 0x14ac32c804f028a 0x193441a879701af 0x195c27380c90a36) (w 0x1e8c3b0877f0bf6 0x146a064c0150ca6 0x51632984eb0ec2 0x196421e81550091)) (q (w 0x18c40a288350a56 0x3243d186510efe 0x17ec30b86550c9e 0x2f7430b4145802a) (w 0x28e2124c64f0ca2 0x138c32f865b02aa 0x194430b824909ba 0x285a124c6530c9e))) (q (q (w 0x5540b342838802 0x137432f82830cb2 0x185c124865d0a36 0x195432987610ca2) (w 0x5540a141678c9e 0x59c41a852b0cb2 0x1dfc2fd8655028a 0x1e8c32786510c2e)) (q (w 0x18c20a2c0c9002a 0x1d843bf81558dea 0x146a0b3c6530f46 0x9263b087a30efe) (w 0x102c21e89610e81 0xb5e3a285ca8507 0x138c32f814b0cb5 0xbe6329824909ba)))) (q (q (q (w 0x2682124c0150491 0x196418c83bf0742 0x138c32f865b034a 0x197453d824909ba) (w 0x194c327816705f2 0x59e0a280c9002a 0x196c02781a30505 0x1e5c295814b0cb2)) (q (w 0x5140b38507106a 0x19443b086530192 0x194a064c0150c9a 0x13d432f414589ce) (w 0x11c40ea85888297 0x146a0b3c3130636 0x52447341a38f0a 0x92648b8652834b))) (q (q (w 0x84c19a81d90351 0x138406386510ca6 0x32411980150507 0xc1638d851a85f3) (w 0x194c25a81e509ce 0x17ec23086510186 0x8cc17c865b0187 0x153c32b86550192)) (q (w 0x2cbc32842f9802a 0x9f2193c64f14f6 0x17ec23080c30ffe 0x118443a40c38952) (w 0xc9c061865a8687 0x195406482f90cba 0x30e2a780150cae 0x12bc17cc9290ca5))))) (q (q (q (q (w 0x195400a85fb08c2 0x552193c0150cb6 0x194c10984b503ca 0x8cc23080c70ca2) (w 0xd3606480150bf6 0x137427588990cbd 0xd0e32e86530686 0xd0a1a8c9a707cd)) (q (w 0x19540618327069a 0xc9e00a85fb0192 0x79439583d90fcd 0x48c10982150056) (w 0x1ffc0fe87b3018e 0x4ac06183270e36 0xa0c32d40c38192 0x3243cb82330caa))) (q (q (w 0x592141c0150186 0xa0c3bb84970706 0x3243cb8233106a 0x153c00a86570186) (w 0x10621e804082cb 0xab4020809107b1 0x8cc0638215091e 0x20d43268165087a)) (q (w 0x1e5c00a852b0cb2 0x24609580c90186 0x1d52061c3cd15b1 0x1c6c53687b317ee) (w 0xf5c3c38a8d11ee 0x194c3d180c90466 0x195c1ed80150122 0x125c1154165802a)))) (q (q (q (w 0x244063821502ca 0x19420b2c0c90466 0xb94273865b12f6 0x541d386570c9e) (w 0x13c01a86588507 0x854115848d0906 0x8cc32680c70426 0xa0c32983a709ce)) (q (w 0x32432981650cbe 0x13e00a86570122 0x193402780d71069 0x172a027c091002a) (w 0x25d402440d78752 0x138c3268c010886 0x85410981d90ca6 0x25b20b2c233018e))) (q (q (w 0x1e8c28d871b14da 0xa0e11980c7042a 0xa0c193c3f116c1 0xcd4063821502ca) (w 0x24409586510f0e 0x138c02780c90466 0x59600a865b0ca6 0x8ac0be84990481)) (q (w 0xf544908a8d0eaa 0x8cc1eb81ff02ca 0x5432680c90122 0x10f403f4165809e) (w 0x59441a852b0cb2 0x19340648091009e 0x29b45a8404f802a 0x244064893d0e36)))))) (q (q (q (q (q (w 0x12ac2fd845d0f2e 0x54027865d0ca2 0x195c32d83db151a 0x32404883d7002a) (w 0x84c0f2830480ff 0x32432984e7018e 0x12ac2fd845d0f2e 0x54027865d0ca2)) (q (w 0x1fe00a865700fe 0x1944255845d04f9 0x19743cb807f0ffe 0x542fd8657009e) (w 0x1964225816680ff 0x242c32841658632 0x1174027865d0f2e 0x1fc32f84db0bf6))) (q (q (w 0x2a0a03fc0150cae 0x221c091858900ca 0x31c3958a5f0ca6 0x1c6c3ff87b307ae) (w 0x324095864f00fe 0x1fe00a86570122 0x196c3d1879705f1 0x59e00a804f0f06)) (q (w 0x194425587a31819 0x13e00a804f0cba 0x52c1ea84450091 0x2440b38015009e) (w 0x8fc395401580fe 0x1ecc1eb80c70246 0x5438d87ff03fa 0x4ac064809100fe)))) (q (q (q (w 0x1a8c270869e802b 0x13e27086d08093 0xda203fc3a90fc1 0x1b3a048c2b906e6) (w 0x1aca064c64709d2 0x1902095c6cf09ce 0x136c324414b89be 0x1cd434b416789d2)) (q (w 0x7fe4c7874c83fb 0x1aaa115c4dd0b25 0x8ac2cf423f89ba 0x90625586948457) (w 0x196213ec99f0a01 0x1912141c5bd026a 0x1ac217cc4e309d6 0xbe617c863b09ca))) (q (q (w 0xc162da84eb0b51 0xd0e24b899f17a9 0xd3631084eb0c29 0x279a1c2c2b90d85) (w 0x3cc59b439d89ce 0x16840998580876f 0x1e1c49443d79706 0x26405743df8cb6)) (q (w 0x100e0b283c687cf 0x542d583750c9e 0x10fe328819d0813 0xfcc221c49d015d) (w 0x18446a85010226 0xdd4327823902ca 0x4a42e581250ca2 0x16ac21f81330b12))))) (q (q (q (q (w 0x172c138819d002a 0x542d5843f0252 0x27042d54113833a 0x193c0b283f38ca2) (w 0xedc255815482cb 0x172c32886530cba 0xd0c1ef41558252 0x16ac0b2865302aa)) (q (w 0x100c0948b3282ab 0x1e8c327811302aa 0x67400a85ab06ea 0x102432841138ca2) (w 0x1cf42218bfc82ab 0xedc129825503c6 0x49409485cb01e6 0x1c6c00a85ab02aa))) (q (q (w 0x674089871b04da 0x272c0c6896a8227 0x170c1ba86a682ab 0x906120868682cb) (w 0xd0e34c84b50d55 0xede35384b50d91 0x1a621efc3750b71 0x1742201c6b30956)) (q (w 0x952204c5dd0956 0xf5c1e1443f81e6 0x110e2b8865e87af 0xc4c18c899b0cb1) (w 0x12d432e8655077e 0x4cc2c4851b0956 0x1e8c1d383751196 0x137c32981df0c9e)))) (q (q (q (w 0x16ac32f871b0c62 0x77e0ce80150226 0x424087835b015d 0x62c0f1804506b7) (w 0x3cc135825504a6 0x16ac1ba8442808b 0x44c0ce80150ca2 0x194402285cb0252)) (q (w 0x5408985ab03be 0x59c0a54045833a 0x52e01487ca8227 0x13e419804f0db5) (w 0x44e0b381130da1 0x1a4a0b3c85b0ba9 0x1a220efc68d095e 0x190a221c63709d6))) (q (q (w 0x28fc31d4481908a 0x22dc582898a891f 0x1b0425a869e8923 0x16f41ba86a0894f) (w 0x12fe57a869e895f 0x133e36184b50d41 0x13662ea84b50ba1 0x137e2d483750c71)) (q (w 0x13962d083750ba1 0x13d6009815d144d 0x21c04582d90079 0x2160118084807b) (w 0x2d920e3c19d038d 0x3dc5fa42d9818e 0x91613a824489f3 0x2de2131c27504c5))))))) (q (q (q (q (q (q (w 0x4e45e0451f84ea 0x14f62738b188a6b 0x2aba1e9c09f07a5 0x9e4375454788c6) (w 0x72613b81c88abf 0x15a2274c4e91439 0x9fc3f4456984f2 0x15c623181ca8adb)) (q (w 0xec22c0c45f142d 0xf840fd43b189c6 0xf8629384c483f7 0x1faa262c2790509) (w 0x4f429d459f84ee 0x6a627081a88a77 0x1f722f5c27511b1 0xf5424245ed88b2))) (q (q (w 0x15a629485688beb 0xec22c0c4b50b01 0x9d45e543b18972 0x167e294859e8c0f) (w 0xe0229bc1d50a6d 0x13842f6438184e2 0x17b61578ac489c3 0x199231ec0cd0e71)) (q (w 0x19ee148867b05a2 0x1722342c29d0909 0x1aaa35bc63b0756 0x4a35fc5d501d2) (w 0xdcc31c46e983c6 0x1b0c22f86908c73 0x20e452b46e38dc6 0x1e943ae46eb8302)))) (q (q (q (w 0x2f4c34f46ed82b2 0x1bd622f86968ddf 0x18fa2aac5550075 0x18da385c64108b2) (w 0xe9c355470d9482 0x1c5622d868c8e27 0x1aaa37ac6f50d91 0x1a82395c63f09d6)) (q (w 0x191a39cc6d506e6 0xea435946398c72 0x8240b981b68e8b 0x1d3603988a08e97) (w 0x1d660dc818b0079 0x26923aec1330b11 0x4dc54e475f8196 0x4d42d4476794d2))) (q (q (w 0x9e4306476f8c62 0xc644a247798cb2 0x1e160b089a48f07 0x172a3d0c26d04a9) (w 0x51432b47b3923e 0x12862508258828b 0x1a223dcc6e904a5 0x15ea271c69309c6)) (q (w 0x3ec2bdc0f901e6 0x3ec07c85728f7b 0x1f3e3ae85aa8f8b 0x1f4e3ab84eb0ea1) (w 0x9123eec4eb0ca5 0x78c12c47e183b2 0x119c14547e98302 0x1f743184467878e))))) (q (q (q (q (w 0x35e06b86528fbb 0x1aca233c4670a35 0x15f23f5c64709d6 0x4423fac0f901f6) (w 0xce42b147f786ba 0x158c22c85cc9007 0x1ee64dd87b8900f 0x204631f845f0c6d)) (q (w 0x1b0240aca650c9d 0x2ed435347158e2a 0x116422f868e9037 0x261c2c947158e2a) (w 0x18c45b7865a903b 0x234240fc6570caa 0x4d42bf48298146 0x4bc2bd482f826e))) (q (q (w 0x16222bdca5f01f6 0x106e20d85cb025a 0x157a419c8cb0db9 0x5fc12c48398462) (w 0x1bee37d898a907b 0x27f2422c25b13ed 0x211e14f829d0022 0x172242cc43d00ad)) (q (w 0x185a42dc5a9024e 0xbdc17547db8fb6 0x220c22a86ca90bf 0x193c09b858e90cf) (w 0x164c09b865290e3 0x165e09b859690eb 0x174a39fc2750e7d 0x194a43dc5b5024e)))) (q (q (q (w 0x4d42dd48879416 0x89c3eb488d8cae 0x227e13a889c9133 0x164c2b8c16d0ae1) (w 0x116c32b48a18ca6 0x116c34448a38c9e 0xbec47d48a98d5a 0x193c22f86549167)) (q (w 0xbdc20f88b29173 0x220c433868e918b 0x1b9e1e586e690cf 0x220e34684b70c39) (w 0x234634483190d5d 0x256246ac1d30a91 0x97c5d748d9887a 0x1576156855c91cf))) (q (q (w 0x23ae329812f0ba5 0x23be295852f0cb1 0x14f23e7c82f0f9d 0x88c58b48f582da) (w 0xcde19b864e91ef 0x196447dc12f0bb1 0x23fe1e183371616 0x1a5a388c7110cb1)) (q (w 0x9e44e7483b9076 0x246654085869217 0x23f21d6c15b0759 0x4dc54049258e66) (w 0x95e0b482569273 0x285207ac0f50025 0x3dc07a493b826a 0x3de0bf801281eb)))))) (q (q (q (q (q (w 0xa1c0df825b14ad 0x175c0978656927b 0x24f649e828a92c3 0x25a62dd84e70b69) (w 0x2d2a47cc4e711f1 0x1a524b5c5ff00a6 0x116c3674805900a 0x116c36849758d2a)) (q (w 0x2d642a2497d8d2e 0x29343a582588a8b 0x1a123a5c1b9023e 0xcc5a64685853e) (w 0xb260a482c8930f 0x15620cdc1730335 0x19124c7c37b06fa 0x1c404349918e7e))) (q (q (w 0x2a340bb83da810f 0x266e0e783ad036e 0x269e5c6862b02b2 0xc92098c1310abd) (w 0x26ae2028af70466 0x26c618a83a50789 0x2e343158a0303e9 0x5641e88b1c9367)) (q (w 0x32c06681f50aca 0x26ce5c6862b1366 0x166a4d3c9a703e9 0x1a8c57b89a70e32) (w 0x196c11985bf026a 0x1c664d98b8d0c56 0x1b4a0d7c1d1035d 0x21f20d7c1af0e32)))) (q (q (q (w 0x8cc2df81af04b6 0x26cc10c8b8d0c56 0x1f620d7c65b0a2e 0x4d410c85170a12) (w 0x18ac4d982330b7e 0x292a38cc65b171a 0x93a38cc71902ea 0xac0db424f83c6)) (q (w 0x96c0b9824f0aca 0xa1c0df85db0c8a 0x142414587bf0e7e 0x16fc09a82190a2e) (w 0x2e3431589b30466 0x1c640d786db0cb6 0x14245df828a849f 0x16fc09a82190a2e))) (q (q (w 0x2e3431589b30466 0x2642127c24f0cb6 0x6bc36d824f02e6 0x16fc09a82190a12) (w 0x2e3431589b30466 0xf1a0d7c4050cb6 0xc64349424f8626 0x278a2edc509078e)) (q (w 0x127444947198896 0x18ac4d586a28e7f 0x1f660fa836d171a 0x1f64284824f1245) (w 0x2b42127c1f5080a 0x176c36947d98882 0x5457b424f849e 0x93e12781af0d46))))) (q (q (q (q (w 0x176e09a80150b7d 0x6be32d81af049e 0x146a06ec7b501b9 0x21cc349424f835e) (w 0x314060856490e7 0x269e2958ade9323 0x21ca4d5c5250a35 0x1ec4ee4873835e)) (q (w 0x26d607d89cc9367 0x215a4dcc00d14a9 0x2640f8485784f2 0x26fe13a824e9377) (w 0xbb222bc45710ad 0x3cc3d947b78f6e 0x19418847b381ce 0x494551865290af))) (q (q (w 0x271c09e85aa938f 0x272e19a836a938f 0x1ba21b4c37706d1 0x273610a821302ae) (w 0x9d431881190059 0x11454485fa939f 0x33452f850d0242 0x273e4e782750c62)) (q (w 0x18c24ebc15b15f5 0x1ece32982750f66 0x1dfc28680450bf5 0x1d24541865693c7) (w 0x19432982750c62 0x193c03c858900f6 0xf6c47989c893cf 0x145c28989e70796)))) (q (q (q (w 0xcd423b82750c62 0x2a244f187b30ca6 0x9d431889e30f66 0x279e0ab8afa8f67) (w 0x271c55849eb8f96 0x143407985cb0752 0x49432982750c62 0x273c4f5802d1512)) (q (w 0x196c4f182750c62 0xea416b49c78f66 0x4945278275074e 0xe340da87cb005a) (w 0x29a42c480f911e2 0x9d431889c700f2 0x196c4f18653139e 0xb216bc64f0f66))) (q (q (w 0xb5c328438d822a 0x3d607a8bfe85af 0x69610381a506d5 0x11b426581d10921) (w 0x2db2103c47110f2 0x6fc0e8801d166a 0x81c2798abd12b2 0x1274477864d0a1a)) (q (w 0x18c43cb883509fe 0x8d40e8801486d7 0x193455e895905aa 0x87411281fa8f67) (w 0x545bd881f0b56 0xbbc46281d1003a 0x21e451886550566 0x143430b87b308e2)))))))) (q (q (q (q (q (q (q (w 0x196c2f2864d09da 0x127428188ef0a56 0x18c43cb883509fe 0x8741b58656843b) (w 0xb8453f8956844b 0x2564112841f0ca6 0x193410e8207157a 0x1e5c27f88ef0cb6)) (q (w 0x2ab441a85030742 0x107a103c797106a 0x25644e889f10f6e 0x2ab43268abd05f6) (w 0xf644f8421d8a06 0x876556821d10f2 0x19541e6818716a9 0x1424283847110f2))) (q (q (w 0x13fc2468aad0cb6 0x23bc103821d0cae 0x157210ec797106a 0x87455e885101e6) (w 0x140c477864d040e 0x195a103c797106a 0x196c39881e1145e 0x123424e849709e6)) (q (w 0x20d43cb85090a0e 0x277210ec8ef0c9a 0x135411a80151532 0x7e410e84fd0dca) (w 0x18c40c781890c9a 0x23bc44d865504da 0x87641a82070f2e 0x4a432883750781)))) (q (q (q (w 0x1b9426a82330b56 0xc4c32684fd0742 0x81c13885cb0f2e 0x89610e8617106a) (w 0x1cc40a48a190cad 0x132c279865b1316 0x185c112849d092e 0x11bc32a83ff043a)) (q (w 0x6240c7826d1136 0x81c477850b0a12 0x1c643cb88350c9a 0x14bc41a88ef040e) (w 0x81c22588ee840f 0x2e4406f4207906a 0x18c0e9808a843b 0xdae17b82ec844b))) (q (q (w 0xf060e88a0713b9 0x27d2285c25f0a3d 0x2e430b452b8816 0x25e43ed45e58b56) (w 0x1e5e12f87c08e63 0x9123d9c26f17a9 0x34176424583c2 0x1f6e37e86748f6f)) (q (w 0x102c40fc9f5119d 0x21462088472906b 0x1802477c94f08e9 0x163c43881d10abe) (w 0x193c225853715a2 0x102c4fa873f040e 0x2fda39fc3250432 0x2dac28d494f81f6))))) (q (q (q (q (w 0x81c1e24957803a 0xd2621e8348878b 0x18da4c5c77f0039 0xba412d826d175e) (w 0x14142d885cf024e 0x135420882190466 0x271e225866309a2 0x1c5449b8abf0c01)) (q (w 0x1804098858e939f 0x278e3318abf0a6e 0x7ec0e0814d034d 0x5b44f4842305e2) (w 0x74452c414d84ea 0x76426588b6834f 0x754279847b11de 0x1a3c1e681310b1e))) (q (q (w 0x1804225850313c6 0x2f4431b826d034e 0xf640ef8693139e 0x271c246849d092e) (w 0x2712098c6630d1a 0x2f4431b81310286 0xf644e7869303be 0x2302098c9c7092e)) (q (w 0x198428183a1131e 0x17a411685390896 0xacc177868b0452 0x135c208849d0cc6) (w 0x193c4e381310432 0x2e4a0a1c2070e7e 0x18dc0a686010592 0xf340a1818f04da)))) (q (q (q (w 0xacc27180410d1e 0x135c29c84110ade 0x4c410c822d0452 0x198c23284ed0976) (w 0x127434685e90d16 0xf644e7869303be 0x81c32789c7092e 0xf3437d41318e7e)) (q (w 0x1f1c45b41438d26 0xf340a1826d034e 0xacc27180410d1e 0x8cc26b83ff0822) (w 0x198c4e781310b62 0xf6424e848d0d1a 0x271c24b869303be 0x106103873f0c9e))) (q (q (w 0x29c174826d03d5 0x10424b8485090e 0x193c13b851a814f 0x1cfc020861d1106) (w 0xcdc44b4131840e 0x10441d085050e32 0x1e4424b8aad11ae 0x10f4103866307b2)) (q (w 0x273c39f81310e2a 0x138a098c73f0262 0x9b422141439472 0x50c1ec814d955a) (w 0x4c439f8041087a 0x153c05389c48287 0x29e39f81310286 0x121c51c81e50885)))))) (q (q (q (q (q (w 0x2a1c2718131892e 0xf64222814c8287 0x4c20a1ca870286 0x50c54384e307aa) (w 0x50e11f86c88263 0x24f20a6c4b50a35 0xb341fb41c18302 0x1541b541df919e)) (q (w 0x7ee20f89a113a2 0x1b8a114c2ab0c9d 0x90a116c86707aa 0xfc44a9423f82ee) (w 0xaae0c081d1036e 0xb2603b80370119 0x1a62166c12f0ca1 0x1e454442ef913a))) (q (q (w 0x4d42d9801501e6 0x6432882cd0ba2 0x164409b8650859b 0x2d9c3a342cd859a) (w 0x12e4313407380e6 0xb344a642f18d3e 0x5447485b2890b 0x145c28482cd033a)) (q (w 0x225c43144e38c3e 0x1742282c2cd03a2 0xe9c1d486a70f66 0x14145e245398742) (w 0xb3452286870a72 0x138c00e87290a12 0x2e340a980170a2e 0xe22271c6510c3e)))) (q (q (q (w 0x8d426b4505802a 0xbc45a18a448a13 0x9b42e8878b029e 0x1cc12d826b032e) (w 0x16441d68173020e 0x194427181bf039a 0x5c0a9861f171a 0x14e644d81a680e7)) (q (w 0x1cc350456f8cce 0x5c39481530ade 0x138c0e2865080e7 0x15be28b8073003a) (w 0x134c345c9970469 0x113412884831126 0x2dc4568889b031a 0x199c2b786a10f26))) (q (q (w 0x2e3425b872902a6 0x138c0df80170c3e 0x2414353407380e6 0x81c34f845104da) (w 0x11341ea823e889b 0x8fe00b807315fa 0x180c103890b0ca1 0x8fe166825b047e)) (q (w 0x113635388af0d3d 0x260c3fe849915c5 0x138e1ea817b148e 0x15be3bb8997133d) (w 0x121237dc4970cce 0x2ab417f86fb0d16 0x22bc353849717aa 0x19440e284e30d3e))))) (q (q (q (q (w 0x5c5558603040e 0xbfe11f80730cce 0x1e2c226caad0899 0x5cc0268afd0326) (w 0x8fc17f870116ce 0x13600b80730cce 0x8fe34f84511355 0x1a9411f84e70d31)) (q (w 0x13457e80730d3e 0x54575833a847f 0x1a9429282cd0d0e 0x64c375404d809a) (w 0x6043c582ff832e 0x13600b823f009a 0x5cc16687651279 0x199c3288afd040e))) (q (q (w 0x10b4226423f802e 0x8fc54d818f0326 0x5c039817315fa 0x28dc198423f809a) (w 0x2bf41288ac90d32 0x114c039818f040e 0x5c2a781810d3a 0x60454d804d047e)) (q (w 0x13400b823f0a9e 0x16cc49d8650809b 0x8fe301861f002a 0x1a62198c9970eed) (w 0x134351433b9252 0x115419d404d847e 0x1a1c57e820700e6 0x275c0de404d809a)))) (q (q (q (w 0xcee0c087ec847f 0x1a7c03989090d0d 0x134350833b0092 0x113657e8527002e) (w 0x1cc229c6ef0a35 0x1a9429c8afd040e 0x199c19d8049089a 0x12602686a1002e)) (q (w 0x102c33389951125 0x26644a8433b8d4a 0x11363528667099a 0xcec22689950649) (w 0x1a9420580490cce 0x11ba19dc04d0d42 0x167c328444d974a 0x1d942614485837e))) (q (q (w 0x1a9c28e84bb00e6 0xffc0ef8472899b 0x1343508667099a 0x121630f82cd090a) (w 0xb3432887650f7d 0x275c0dd44cd8976 0xcec576848489c7 0x604229433b8092)) (q (w 0x81c57e888f1536 0x206c026801700e6 0xf62024c33b0092 0x5c02483db0556) (w 0xc92024c04d0d42 0x2152155ca93130a 0x15a42c8433b8446 0x2aac0398baa88a7))))))) (q (q (q (q (q (q (w 0x1642024c0490c06 0x2e8402444859502 0x117428d40498d46 0x12610380488a3b) (w 0x199c48d84f308a5 0x180c3528765059a 0xba40d38aad0936 0x187c333826d0896)) (q (w 0x5c024804d0d42 0x114e3288afd040e 0x1efa26dc4db0a39 0x174432886a7059a) (w 0xdb4453451d84d6 0x147410c876509aa 0x1484166826b0ba2 0x147600b84530d4e))) (q (q (w 0x60434f86ef1209 0x2bf428e45259536 0x2aac26d86028a3b 0x9ac26685d08a4f) (w 0x13400b87930d4a 0x1052266c4530d4e 0x147422984a5055e 0x12f220ac4cd07ca)) (q (w 0xacc0c787bb05ea 0x1a7c20a84110932 0x12402686a10cce 0x148403984db0a3a) (w 0x149217ac4530d4e 0x1cc17a801d03a2 0x1a8422986a70a42 0x13341f28017009a)))) (q (q (q (w 0x45438042f595fa 0xbd400b802d1556 0x1cc5ed82ee882b 0x105422986a70a42) (w 0x12961ea880a85df 0x118422e869d0d3e 0xbbc0d3801c899b 0x5c02686a10cce)) (q (w 0x1a7a177c41505ea 0x118438242f5920a 0x136e026888e882b 0x114c35385210a4e) (w 0x1a7228ec69f00e6 0x136c1778049135e 0x7dc2c8451d8a3a 0x180c28e81d50ada))) (q (q (w 0x1a8430f81bf09b6 0x110417a41f7809a 0x1a9c2908073099a 0x187c13f801708a6) (w 0x134350846f0092 0x1132024c1f705de 0x199c177807382e6 0x180c0fb804d0d42)) (q (w 0x185200bc0170092 0x1562024c275005a 0x6f2026c36f06e2 0xb9427041f782c6) (w 0xbd649385c685df 0xfba226c55106c9 0x6243a5445387aa 0x1ee2266c679031e))))) (q (q (q (q (w 0x1f14266867902ae 0x136e2a284cd82ae 0x1334270c07d14c1 0x85c26d81e30ae6) (w 0x1f1441e44cd899a 0x133406580cd0ae6 0x18f228ec4cd0416 0x19e45c4452582fe)) (q (w 0x133626d851d099a 0x136e32382230c61 0x2e2a28ec44b0f59 0x27042d445278966) (w 0xa5c20e86728ab3 0x11745c5441d8526 0x15b615c886e8ad3 0x2fcc1f489a105f1))) (q (q (w 0x10fe137843e8c3f 0x10c41ac82f70772 0x9b40bd844509fe 0x187c5f983e905f2) (w 0xfa600a888685f3 0x244230fc0511659 0x614528468b84de 0x10ae1b5842a8dd7)) (q (w 0x76a377ca410d5d 0xb6c60741db8dca 0x7945b08413055e 0x1c160e881b68df7) (w 0x201c22c843d0fb5 0x245a39fc5630f36 0x12c43a88335121e 0x159410580b303b2)))) (q (q (q (w 0xbe451181e503c6 0xbe428d476583ca 0x1a4c52e86868f37 0x30c34347ad8d12) (w 0x1a24349868f0d1a 0x267a061c1f505f2 0xdd42bf47b3927e 0x1f1e25881ae8f7f)) (q (w 0xae44e547fd8a36 0x196c12486509037 0x1d9606687648493 0x2d5a382c17f0e09) (w 0x4423fbc93f0fee 0x17c1c487b306ae 0x1d9407d80c704d6 0x82c0f28b610822))) (q (q (w 0xbae17580588f67 0x2a9c1eb4117822e 0x45c043c087040e 0x3ec1588a51031e) (w 0x290c00380c7063a 0xf645b0876502f2 0xdb40f2820b0556 0x9e416b41178f66)) (q (w 0x45c0ca825487af 0x104407d80c70712 0x82c5b0876502f2 0x664238411783ca) (w 0xf5c4d441998322 0x63c12a47b39386 0x1d940bc80fb107b 0x21c3d9851a90ab)))))) (q (q (q (q (q (w 0x1c542f6819910aa 0x1c063831d027e 0x83c382820703ea 0x1d940bc8a43009e) (w 0x79415583d916c2 0x82c08b84d516ae 0x9ac02f87f6809f 0x1c402e82ea810f)) (q (w 0x21c027817901f6 0x45c26a8b570562 0xaac1ec81791486 0x1d9407d820b03ca) (w 0x1761eb851a809f 0x13e3b2894f009d 0x1bea043c20700b9 0x83c105894f151a))) (q (q (w 0xf6c3b2804f000e 0x245c344411783ca 0x81c02e860c827f 0x743d9891680bb) (w 0x66630786050c06 0x115c3e382cd1215 0x81c375825b05f2 0x243c12441998332)) (q (w 0x19443c38653066a 0x66617c81990cb6 0x18343e38add00b9 0xf4417c81990d42) (w 0x2cc0f281d9022e 0x31c027820f0416 0x1f1c343404f8eca 0x3641ab80ae80bb)))) (q (q (q (w 0x1fdc088810f09aa 0x71c14540d983c6 0x48c0928ba2822f 0x10c41ec80511136) (w 0x1f2427c820712da 0xf5c07d817904aa 0x743d98aa88333 0x202404341c7840e)) (q (w 0x1a7c44d834a810f 0x21c3e381f50d4e 0xc9c10a408784b6 0x25b40cc83d90432) (w 0x540e38045010e 0x954553818f0e96 0x3c027817909f2 0x81c0f282f901f6))) (q (q (w 0xcd447c85cc8333 0x1d1c3a886fd0493 0x15e455087ab0aca 0xa2e3e48233002a) (w 0x27345ca82a90659 0x2cc447181228557 0x11c418982ab02c2 0x1f2410386fb12b2)) (q (w 0x2d2412a818f154e 0x58602782150332 0x13d40e386fd010d 0x1f2417c81611406) (w 0x9540c78aa70516 0x78c02781991692 0x71447d408783ca 0x96c44d8287050a))))) (q (q (q (q (w 0x5840fa86f282c3 0x6dc0e3804507ae 0xa2c04382190412 0x9545a4818f154e) (w 0x79417c819903c6 0xe744434087840e 0x20fc2da4161911a 0x12fc1e141c58d32)) (q (w 0x30c0b081c5073a 0x586103819d002a 0x180c0e3c91f0b89 0xa1600e86050c1e) (w 0x6f44ee820911b9 0xfbc0b0828503ca 0x6640f281d907b2 0x3cc553811f01ce))) (q (q (w 0x24a44434161810e 0x1141eb84630bb6 0xcdc16687c712ee 0x2302145c015040e) (w 0xaae3c785bf15ee 0x17443438267178d 0xaac0e242eb8d4e 0xa1402283d705d6)) (q (w 0x5843ce80150516 0x39c079811f154e 0x81c0f282f9010e 0x2bd44838af2810f) (w 0x1a720b0c7c70786 0x1a1c175869f05de 0xf5c0e281610d46 0xa165538207008a)))) (q (q (q (w 0x74145c7b30785 0x2a9c00a8207050a 0x1f1c1eb8906850b 0xcdc1668977111a) (w 0x54103828507d2 0x5842428686850b 0x11c408b4161838a 0x44410c80af0bda)) (q (w 0xf5c0b083a101b2 0x49410381e5008a 0x2be0f1835b0276 0x180430989930b05) (w 0x49409d80af0c0a 0x5ec00a828506b6 0x5cc0c6818b030e 0x21c0b48247049a))) (q (q (w 0x21e0f281e3040e 0x2bca057c1810859 0x44625780d98632 0x6a208bc1210429) (w 0xe0c11a4161866a 0x14dc24c89131526 0xa1626f83c2838b 0xaae5468a1f13bd)) (q (w 0x14ac33c42eb82b2 0xd543da838885df 0xb5a18eca93064a 0x3cc0e3432784ee) (w 0x71e13a85f901ce 0xd2e0278949122d 0x1c0a1aac3d70c01 0x55c516435b93ce))))))))) (q (q (q (q (q (q (q (q (w 0x18dc33180f90026 0x2a241aa878104ea 0xe0e13a863706aa 0x18dc1aa81b504b1) (w 0x3e40f1821704ea 0x1eac3c082750c6e 0xe0e1aa838300fa 0x1c3bd8afb0a89)) (q (w 0x18dc1aa819d0706 0x5fc0de438384ea 0x1eac3bd82750c6e 0x1e041c180cd0196) (w 0x5fc4fc8355033a 0x33406587ab01f6 0xd543c086370706 0x125c421435584ea))) (q (q (w 0xfa602782148707 0xce01980310f95 0x2122015c02b0295 0x52e0098561053a) (w 0xfa410843d387a6 0x115e136833e87d3 0x18f2242c5251059 0x14965f9896b0cea)) (q (w 0x17fc292854b0f95 0x115e5f9845712d6 0x1df21e9c96b07a5 0x139c5f9882d019a) (w 0x6241e9445788ae 0xf4e5f98457019a 0x152a1f0c37307c1 0xf4c3e5892d01f6)))) (q (q (q (w 0x25821e9c71d17e6 0x1c7434588eb09ce 0x9b444a4457867e 0x151600789b88a4b) (w 0x10522a5c1751365 0x2c39f427f84fe 0x1161038044882b 0x1e122bcca8306a9)) (q (w 0x273c37145db8012 0xbfe17f80ae8bf3 0xd5229cc52b0a71 0x22241aa45ff94de) (w 0x183659e83548c03 0x77a379c4b11251 0x12d443b41df93ea 0x71629581c48df7))) (q (q (w 0xd5237eca9506a9 0x9e414447059202 0x119e29784668513 0x23fa0d1c2070345) (w 0x9e40d6473f840e 0x9e6294851a835b 0x1052294c1810371 0x1ec0d84415801e)) (q (w 0x1d2e0e787588363 0x5120d1c2d70345 0x1d961288759908a 0x89c1b3832f1055) (w 0x634556812b06ee 0x2fcc28785070496 0x25a41e985e30172 0x115c2838765067e))))) (q (q (q (q (w 0x25a41e985e30a26 0x92c3ac82528497 0x144c28389690bc6 0x942125c45707a6) (w 0x540b9833f04da 0x1402125c71d0496 0x734296432f84da 0xf4c1258016839b)) (q (w 0xf4c0f2871c8497 0xe5c0738b9e86ef 0x29042ec439f873e 0x115e274867487a7) (w 0x225445b81d90c6a 0x16542b8868c89d3 0x146c25384b50c7e 0x2dac27484f30032))) (q (q (w 0x126452180450226 0x62412d82071592 0x1c6c0cb818f08e2 0x226c45b8491112a) (w 0x129e26085048227 0x49408580551659 0x10c437f8357078e 0xc4c10384a70a9e)) (q (w 0x6540c486e506da 0x9cc0cb818f08e2 0x44c26a889b0922 0x10bc22b41138822) (w 0x44c14f829b0c6a 0x7640c4825b112a 0x21c0cb889b116e 0x63c237889b116e)))) (q (q (q (w 0x1a140ed4087832e 0x124424b877711ae 0x226c0c7808704da 0x2e5c3d54087832e) (w 0x4c33381138ac6 0x55c18980651242 0x27740db889b0a96 0x65c04384710312)) (q (w 0x1ebc50c41db831e 0x158c2e688070aca 0x55c0a480cb085f 0xffc0c4854b036e) (w 0x21c057818f08de 0x76c44d83d9032e 0x78c0cc842e88af 0x9b405784570426))) (q (q (w 0x6240db81570292 0x63c043846f07fe 0x226c0ed83d9032e 0x18fc35f8b868333) (w 0x42c1398041172e 0xcb406d88b30712 0x2e5400c811b0bda 0x25640ca889b04b6)) (q (w 0x6244ee808500ca 0x63c04384710626 0x26405181d9032e 0x2fcc109819903e2) (w 0x187c218404183b6 0x288c06581128333 0xc4c0ab806500f6 0x277423881990082)))))) (q (q (q (q (q (w 0x21c0db889b032e 0x1a22020c18f0312 0x25ba043c6ad1142 0x742fd85a50f66) (w 0xa1c1f94113840e 0xcb4003803d024a 0xac41578207165a 0x65412d861f0626)) (q (w 0x277408983d70432 0x63c23883130c3e 0x8cc0c481970862 0x2e3c533403d8082) (w 0x5dc17f8a7908a6 0x44e1ea8abf1752 0x6563f38b5b0371 0x146a0ccc2311121))) (q (q (w 0x5411c41db895a 0xabe3b4821304e7 0x2a6a196c17708a5 0x6541f743f382ee) (w 0x10be57886b4832b 0x1b52229c4db0c29 0x124634a84579482 0x2f52253c3131245)) (q (w 0xe9c34b44db97ae 0x9401181ba89d3 0x9629e86408047 0x1e7c2e482670c91) (w 0x13a6274868884cf 0x140634a845f0d8d 0xf6423f81d90ed1 0x1a4223fc4770796)))) (q (q (q (w 0x2e42dc4385870a 0xd9e45e83670c4a 0x141622287bb1559 0x144e17c81ff0e3a) (w 0x63c296ca9b0029 0xbdc31a83310466 0x109455683d50852 0x144c24b89ed0e3a)) (q (w 0x1b7a198c2f903fe 0x9c41dc8235007a 0xf624b899f07aa 0xf41a98c090771) (w 0x1c742128aad0662 0x125c4f6851305ee 0x1c7201ec2f903fe 0x1412198c2f91812))) (q (q (w 0xd4c19883b905ee 0x239a17bc2f90e3a 0x1f7413885d311d6 0x86401e84eb0a0e) (w 0x132417c82f70eee 0xf60ff82f90e3a 0x136a16fc2df01c1 0xf617c81ff007a)) (q (w 0xbde3ee81350609 0x193a182c03d0fd5 0xf9a198c6550df6 0x436086825306ba) (w 0x17821a9c1690a79 0x175a03bc077006e 0x1441b543e788b6 0x68e0a281a2884b))))) (q (q (q (q (w 0xec21f3c3e70b9d 0x88432944298796 0x26408542218b6a 0x1eb2085c1f10146) (w 0x59c2ee44c985f2 0x17426441678bb2 0x132609b859c80bb 0xf1c59083a91039)) (q (w 0x2e437d44eb8786 0x144e09d859c8a0f 0xbf443145718bba 0x2743b442fd95a2) (w 0x1a0453a409d83ce 0x1ca40ac80190956 0x1c8c394809d0e46 0xf54414461f880a))) (q (q (w 0x1b3c3ef851e8dcb 0x3bc204825f0dca 0x1dcc07384050e46 0x147e00c84ab0cba) (w 0x4c078850b0811 0x39c391821702ba 0x1ca432e86810ee6 0x12ac3ef86cf0a3e)) (q (w 0x1f7c08e87e10032 0x12ac3b980e70a1e 0x13d2204c61f0032 0x10241ea87e304e6) (w 0x1014391861f0a3e 0x1ca400c84ab0d02 0xff4019872307d6 0x1f8c372857d02ba)))) (q (q (q (w 0x1014391872907aa 0x5ae1d9816a8067 0x16aa139c8c11479 0x35a204c5a1025e) (w 0x9ce2048273026a 0x142e32083cd0c7d 0x27220b6c16d04fd 0x11841f6427f8e66)) (q (w 0x256c42c415182a2 0x125c2b743ed887a 0x147e1a487408a1f 0x2c4a2b7c31b0e2d) (w 0x7444ab461f86e6 0x1aec4a5869a8dff 0xbe41f183dd0d52 0x1aa61b9836487bb))) (q (q (w 0x13121bbc37705f1 0x29449644c584c2 0x1aee0f28849177a 0x1c5e2da84dd0b85) (w 0xfaa3acc4410861 0x5741f5476582b6 0x191c1a286ce8ef7 0x7e425c8016868b)) (q (w 0x3c4077857c8f03 0xb941d583968f0b 0x1e7e26e860b0b8a 0x4543d6c11b1511) (w 0x1ebe13d802d0efe 0x1e740b4817f0049 0x9d4066856100f6 0xf6c59c83cb06aa))))))) (q (q (q (q (q (q (w 0x2d14321402582b2 0x1f2c320826714ea 0x9d41ed8b39004a 0x56414f82d709da) (w 0x1f452d81b6804b 0x191451387030302 0x56401283d507a2 0x9614f87af04ea)) (q (w 0x1f2c49580fb11f9 0x1f8638d81e507ae 0x3ec4168169161d 0x1fae1aa82e50a32) (w 0x1fac3d380f91249 0xf5430587e102ba 0xf2c012871b0c1e 0x963d783d7053e))) (q (q (w 0xf5c38d86bb0c1d 0x963d7802505d6 0x1e7c003817b07dd 0xcd438d8355151a) (w 0x9417583d70c06 0xcd4173860a8f3f 0xb9e2e283ab0c06 0x1e9c2e2c0f911f9)) (q (w 0x82417387af936a 0xbac38d879f02ba 0x1e7e1aa83d7004a 0x90a3f0c92b1359) (w 0x5743f086eb030a 0xff44c38a8c8487 0x1f8412182e68fc3 0xbac38d83550f3e)))) (q (q (q (w 0x84a121c3d7004a 0x8243d742e791e6 0x27cc38d83d702ba 0xf2c28b84dd05ce) (w 0x90c301833507b6 0xb9e01283d708ee 0x24ac2d2834b1369 0x180c17380b3018e)) (q (w 0x90c1ed83d70e36 0x11fa173c02508ee 0x145c26e8019066a 0x11dc1ed83d1122a) (w 0x1e7e03e85608697 0x24541a58703134a 0xf6c173815907a2 0x90e01284770486))) (q (q (w 0x60408d8119047d 0xb944bd8016847f 0x24cc1d5823f0c4e 0x90c13d802d0efe) (w 0x9dc1aa84dd004a 0x264c55d402585ae 0x90e01681250276 0x941aa850d04f6)) (q (w 0xd2e1ed82ea85cf 0x1fa41e88a730e05 0xd2c24287ca8757 0x5643d280f30756) (w 0x121640085608757 0x121403d83530f39 0xd2c59c82eb0796 0x9d40ac83550c82))))) (q (q (q (q (w 0x1f861ea82ea8f5f 0xbac19a891508fd 0x1ebc1e887e10c8a 0x9d40ac83ab0032) (w 0x1ecc45643ab8a2e 0x169416b847f8a1a 0xeae1d5801507ae 0xeaa145c50d0515)) (q (w 0xe9c173802509ba 0x3c407788b4804b 0x55c4ef42e784ea 0x161a3d7c7570757) (w 0x48c092813b1326 0xd5428687af0196 0x24e23d7c2e704ea 0x161c1aa850d074e))) (q (q (w 0x1c7c13a87af00f2 0x4e414247af85ae 0x1dbc14247e1824a 0xe9c3f08123018e) (w 0x1c7c17387af00f6 0xb9e16b850d04ea 0x9640de820f15f5 0x1ebe0bf807b000e)) (q (w 0xe9c46347e181e6 0x1fa628682d91446 0x1382124c24906a9 0x289412c44e182ae) (w 0x1fde0f189a50fd7 0x1d1c2b283a70491 0xf643a484e10fee 0xb5c3f087e9125a)))) (q (q (q (w 0x92617380f3004a 0xb9c1aa850d0485 0x55c16242438492 0x5842e64249842e) (w 0x78c2b187470aca 0xf643a488fd03b2 0x138401282c5125a 0xb1607d87ae82c3)) (q (w 0xb9e1c6816182c2 0x58417387ad0059 0x143409e828482c3 0x143448c812504ea) (w 0x49412186b706aa 0xa12173c27502c2 0xb5c42d86b70a1a 0xa1613a81610486))) (q (q (w 0x1540c984310bd5 0x1ec09181750a8a 0x248410a8aa102ae 0x31c3ff82750c6a) (w 0x26ec46d40558e3e 0x64168836d15ca 0x15413a8645018e 0xb9c00c82b9050a)) (q (w 0x90c0b0863f0e3e 0x9416b835504ea 0x262c496860e804b 0x11fa02ac71b07ae) (w 0x9400a85a5074e 0x48a012c2d707ae 0x58603e80c50f86 0xf5437287e301f9)))))) (q (q (q (q (q (w 0xa160b98a9a8487 0x191a173c5210aad 0x25d45c5438d9716 0x14364ba851a88ff) (w 0x2ea2290c79d0e45 0x2ce439183db03a2 0x1f40d9807b0afa 0x11fc3c0862d0a42)) (q (w 0x18b43ad872288ff 0x11fc4ba838d0f02 0x1f7c0b480c9040e 0x24bc36940c98c8e) (w 0x56c03e81bc871b 0x138433e87b888ff 0x148632d82770c56 0x155e36d80250d61))) (q (q (w 0x17ae13a88fd0c89 0x19141eb85210c1d 0x9d4322824704ea 0x9d432287a10bd6) (w 0x13842b242478aae 0x9dc07d860f0c56 0x1914051865b07ae 0x922290c24704ea)) (q (w 0x183c3158565019a 0xf5c13b80fb01f2 0x91c13a86450cb6 0x93e12782478a42) (w 0x183c17c824710e5 0x4d441c4277840e 0x157c06980828a43 0xc6c0e181350ade)))) (q (q (q (w 0x81c127408380d6 0xbc014870281a7 0x24e049865a8053 0xd22127c19f045d) (w 0x96c127822f11b2 0x8bc0e88276845f 0x26fc04986db16d2 0x2e2a049c2f9040e)) (q (w 0x241c366422f85f2 0xd2639786d8849f 0x1a4c17c845501a5 0x248c20581de81a7) (w 0x155c45586c48aaf 0x9dc3f883db0d9a 0x159635186b10d26 0xd222f5c1370cb5))) (q (q (w 0x17ac06986d30aca 0x1a4c18d82070d46 0x15960638a028693 0xc4c36d819f049d) (w 0x91c0d783c71196 0x2bdc10386b10d26 0x166c13b81d30d46 0x1b4c32d81350692)) (q (w 0x24a069c5bf01a6 0x2644322812301ce 0x4f403c874d0a52 0x2e540b481d301a6) (w 0x93c1a4859b04ee 0x1ac43498247035e 0xbe4103838d040e 0x24e12381af0d26))))) (q (q (q (q (w 0x942069c31310c5 0x67e0ac81b7031e 0x56438181e314d1 0x1e720cfc181033e) (w 0x6be3b480cb14d2 0x6bc0c1864d0c79 0x11545e841af8ed2 0x74432c864f0126)) (q (w 0x5641038177036e 0x17ec3c3819f0c62 0x6dc1e48868833f 0x64c3c5424782b2) (w 0x6bc1ea8247030e 0x146a0cfc5fb033e 0xb5c0d7c2071146 0x1e1c0cf8bf3048f))) (q (q (w 0x93e2fd81591676 0x1e72128c1d10dd9 0x17ec0ac824f14ee 0x9de07485ca849f) (w 0xd262e180250b69 0x12221c6c9c30a35 0xfa21e4c359069e 0x2dfc291459b82b2)) (q (w 0x15a2dfc1e1170a 0x207a02bc46913b6 0x1cdc0468057163e 0x2e540e989e100da) (w 0x16e42de807911aa 0x117c22a85bb003a 0x14642d8845b08c6 0x1b617b851a80af)))) (q (q (q (w 0x146c17b802912d1 0xa62d38b630972 0x11a61b6850915d1 0x20bc03c81250e95) (w 0x56c0a9851a8bd7 0xbdc13a823d02ae 0x14bc09180f30ede 0x1e4092840900ae)) (q (w 0xa211ec5eb105e 0x14bc2f5823d019a 0x16cc092882f00ae 0x2b2427b842a8053) (w 0x10fc2f78955021a 0x25a417c868b04de 0x14bc092851b0e2e 0xc4017811d000e))) (q (q (w 0x16cc06685a70972 0x3342d384b900da 0x20bc20480570a5e 0xa44e185b3024a) (w 0x16cc02b874e805f 0x3cc17b80291386 0x1d420481250246 0x170a018c82f005e)) (q (w 0x2e1c2dd82611812 0x6ac2dd406d8ad2 0x16e41fe89550796 0x76411c806d096a) (w 0x169c10a82171312 0x221c02b852f0062 0xa42d285b10b66 0xbdc3b780e70012)))))))) (q (q (q (q (q (q (q (w 0x494017812301e6 0xc6204882f00ea 0x63c1c184c50b85 0x85410c85e1037e) (w 0x12ac25c85c10b4e 0x16cc297851b0f8e 0x15c0188027024a 0x1dbc01489c30b4a)) (q (w 0xbc09180f305ee 0x10244178075024a 0xc60a685b2804f 0x574036c8810b4d) (w 0xbdc01380310b72 0x1d4017812301e6 0x20bc20480570a5e 0xa44e185b3024a))) (q (q (w 0x15c014838c804f 0xbe2978125105e 0x25a417c826f01e9 0x10242d782f70e2e) (w 0x1d61d38b988063 0x1dbc1708c090b86 0x10241ea86bb141a 0x12ac2e087c7110e)) (q (w 0xc401784b90b4e 0x136a07ac5b3004e 0x1d42e1839d0742 0x12ac2e087c70ede) (w 0x16cc0138031005e 0x16c407a85bb05ca 0x13e44924075910e 0xbc3e3807501e6)))) (q (q (q (w 0xc42d984090b5e 0x24b4036402f804e 0x15c29789c30b66 0x15c29787fd01ce) (w 0x270c2d98125105e 0xbc01380310052 0x1f1c117406d8b72 0x1dc203ac52f0b66)) (q (w 0x283207ac3a3074a 0x16ec1ea839705c2 0x4362d285b111ea 0x3d408683630a35) (w 0x842988567057e 0x16b42d182b70576 0x270c2d885b30b6e 0x11dc07680eb0b72))) (q (q (w 0x154403783108043 0xe4c1df8317062a 0x14bc2db85a3072a 0x1be2d885b3110e) (w 0xb8417281550b75 0x2b2c2e140eb8b62 0x1bc1cb83a1074e 0x3ac076852f0042)) (q (w 0x16e407385a500ea 0xe5a010c125110e 0xef41dd830b06be 0x1dbc03a80eb0042) (w 0x15c2dc802f00da 0x221c092882f0812 0xc401485b10b66 0x9c018814d004e))))) (q (q (q (q (w 0x14bc2d980291386 0x86092882f00ae 0x9e14f829b0865 0xa62de80b90c51) (w 0x19c2017c48b0125 0x1d0c049403193ea 0x1b6103817080af 0x15f2037c2070a35)) (q (w 0x1e74202809d0056 0xae39480fb0e46 0xac394882d0809 0x6c453587328057) (w 0x1d6340825904aa 0x146a04eca6b04a9 0x81c28080eb8056 0x18b4193807505f2))) (q (q (w 0x27604e857d03c6 0x1d404e82c51401 0x274015879a813b 0x96410380750a02) (w 0x9426e80ea8057 0x11d203ac2070d66 0x1cec0578b2d07e2 0x11544ba86d50f76)) (q (w 0x63c0cb81b700ea 0x1e8436e869504aa 0x1fd203ac1810056 0x1d603a809d80fa) (w 0x1b3c03285790d65 0xac0da89a4815f 0xae0f180cb0ed2 0x1d403c80af0b39)))) (q (q (q (w 0x15f404e802a815f 0x1aca015c07b00fa 0xac3168781120e 0x1d434a80af0d9e) (w 0x23c4049402b840e 0x276103890680eb 0x2be103812b0a19 0x12d4022824f0ca9)) (q (w 0x652075c6510ec2 0x27b426d40ed82ee 0x8d2086c33f092e 0x113c52c850f002a) (w 0x9b419784ff0326 0x120c19f814d853e 0x92c01e81e5021a 0x2e401085e4821b))) (q (q (w 0x65e01085aa82e3 0x65c09a80eb0a35 0x7400a888d08ba 0x4940f2802d021a) (w 0x41c2c441ab840e 0x65c3b381350266 0x6e40e7841a8267 0x314091824d01e6)) (q (w 0x15ec5444217824a 0x7a40998767042e 0x56c4ef41338356 0x2ef43b3854f0ac2) (w 0x6ae09981b10b8a 0x4a42e580f311f9 0x6ac00a8197026a 0x3ac48341298266)))))) (q (q (q (q (q (w 0x4d4099c64f0ca6 0x5444681970e36 0x4ca0d5c2070252 0x65c3b7813504ea) (w 0x1922099c207111a 0x9d452481e9804a 0x4ce0948132842f 0x9845a281c50c51)) (q (w 0x53c30a86210b0a 0x12e409482f11286 0x8be0758137059a 0x1364338853b0b29) (w 0x4bc11782330aca 0xb3425a80eb026e 0x1d4a117c1330356 0x5a443487571176))) (q (q (w 0x7640e781b90a8a 0x248403c876d0246 0x4941198709018e 0x8f609981ab0252) (w 0x3c43aa81370b19 0x31c49087670246 0x8cc384823d0836 0x4ce09981ab024a)) (q (w 0x165c438890710e9 0x4a40998217045e 0x43410b81af040e 0x6ae099822f0252) (w 0x146c38a81c510cd 0x8bc09981ab04f6 0x4ce103810d0252 0x20d4568844107b5)))) (q (q (q (w 0x6435d80168357 0x1c8c1ea8404835f 0x85e49a830c838b 0x24a117c2070a4d) (w 0x81c5e8423d8f16 0x1a1c05c85b084df 0x81c0ed429b802a 0x7c623b81f083b7)) (q (w 0x24a15bc4870125 0xf5404942bb8912 0xc3623b84a2857f 0x24a18ac47707b5) (w 0x81c146432f8906 0x7be23b81ee851b 0xf0a19fc207078d 0x125c049435f840e))) (q (q (w 0xe0e24d809286c7 0x130a1c6c207098d 0x11dc19e4393840e 0xe5610384f0867b) (w 0x7b20f2c1e50125 0x126404941ed88ee 0x79e0f380928777 0xf62143c207050d)) (q (w 0x11dc40c43bd88ee 0xf0e4248092877f 0x24a1e3c7cb0125 0x81c5c543d59242) (w 0xf6e103857687b3 0x234a1fec4771319 0x1304049440988ee 0x11064ec80928857))))) (q (q (q (q (w 0x24a227c4771401 0x11dc59544838f12 0x12265a78092890f 0x24a245cb4b0125) (w 0x2ab4049449791c2 0x126e46f80928933 0x24a251c47716a5 0x251c04944c196ee)) (q (w 0x131623b89848987 0x24a263c7770125 0x1f5404944d9977a 0x2fbc04944f1840e) (w 0x13e63f7809289ef 0x284a286c2070abd 0x81c0e4451b88ee 0x101623b84048393))) (q (q (w 0x7d2293c4771345 0x11dc12e41f588ee 0x51e0a3809284bb 0x24a0aac1550125) (w 0x11dc33d452f8bea 0xb0616080928a77 0x2a022a2c8290125 0x81c49e4551840e)) (q (w 0x159e60480928abf 0x24a2b4cc050125 0x81c44f4577908e 0x15ee23b88048af3) (w 0x1bca2c6c2071361 0x20b40494597840e 0x6b610381ac8b47 0x24a2d2ca330125)))) (q (q (q (w 0x1e4404945b78d0a 0x172e23b899a8b8b 0xa222acc2070ab1 0x29f40494289840e) (w 0x17ae10389c08bcb 0x2d7a0e0c2070381 0x27b404945ef840e 0xbe623b82f88beb)) (q (w 0x24a061c4770185 0x24b4049414b8296 0x101e23b84068bf7 0x29c2307c47717e5) (w 0x136c049462b88ee 0xcb6196809289b7 0x24a275c20709d5 0x44c04945058a0a))) (q (q (w 0x17623b805c8227 0x1bfa085c4770215 0x5ac0494645840e 0x143e287809282d7) (w 0xd2a121c2430125 0x81c290434b88ee 0x20e10380828a43 0x24a1eec47707b9)) (q (w 0x81c2b7427f84fe 0x15be35d8092840f 0x24a32dcb390125 0xf2404943cf879e) (w 0x129625280928793 0x24a0a6c14d0125 0x4a4049410d821a 0x4ce09980928253))))))) (q (q (q (q (q (w 0x24a0d5c4770355 0x6bc049422d845a 0x6be59185888127 0x11de1a682230609) (w 0x10c4028879f0859 0x5640bb81bd158e 0x99c20d828c80a3 0x28c04c811b0212)) (q (w 0x63c0c8805116ce 0x6f40db81bf039e 0x6740cf815902ee 0x190a028ca030432) (w 0x2b7403741098e22 0x38409e803a833f 0x27c04c800901be 0x26416f409f8412))) (q (q (w 0x8cc26b81f1013e 0x38609a875c813f 0x28ac22281771821 0xa3625a806e83e3) (w 0xb7e55b80251571 0x1ba216c71500dd 0x1b8c037467b864e 0x1884012862e8cfb)) (q (w 0x1ab401286d08d0b 0x219c20587148d27 0x1ac646585c28d47 0x1c03d818303ed) (w 0x1aee2a8864e8d6f 0x1902362c3130789 0x1ba366c63708b6 0x21ac0dc46d185f2)))) (q (q (q (w 0x60c18a8a8c8da7 0x1b663b589168307 0x5c258809d0c39 0x9d40b986148db7) (w 0x1bb6258809c8dcb 0x1b6e31386e50db5 0x117628c845d0039 0x184c00e80250c09)) (q (w 0x9d40f4863a8c27 0x1bce577864683d3 0xd5237fc3a90bdd 0xd7a388c27516ea) (w 0x4d4010471b8742 0x1cbe247835e8e3f 0x9d41aa8a410c85 0x1c3638686428e67))) (q (q (w 0x189c31487830c39 0x1d0e2cb86208c4f 0xd7a3a7c36d06bd 0xdb4310875d8752) (w 0x1d862e38049024a 0x18aa3bbc31b067d 0x10c3a1478382e6 0x1b423a1c0170ec2)) (q (w 0x181c2e347618962 0x1e1e231806e8c0f 0x185a3c4c1bf0681 0x2c2a3c5c5c7025e) (w 0x12c413747918962 0x1e6e4358b7c84df 0x73c03b81bb0372 0x1e429a81250c36))))) (q (q (q (w 0x5430b81370b0a 0x4d430b461b8f16 0x214230dc61b0b4e 0x2edc317478b83a6) (w 0x17da3cfc6150c36 0x1ba2fbc629162a 0xafc31247a188be 0x1ee624783c48f5b)) (q (w 0xf9e45483a907cd 0xa1c11180c90a45 0x1ee438e83c501ae 0xc4c27987ed0836) (w 0x1c640c4827b0aee 0x140c5928acf04b6 0x4aa3dcc3630706 0x1c023e1c14511ee))) (q (q (w 0xee40e8819b020a 0xa6415485771412 0x1f0c03741058016 0x1034235895d0836) (w 0xc9c4c589831012 0x21b40ea81d107da 0x1ee427d8383020a 0xd8c394836303b2)) (w 0x19b805e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725388294),(10,1425561),(11,1491030),(12,1523798),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,83567246057496),(17,96768768417927),(18,8389353535),(19,129205704024239),(20,8855256894083166822423),(21,1116995523670302840),(22,102816552321087),(23,124258908258418),(24,15570853990),(25,1117021910607003767),(26,4612235521361185693788),(30,16711630971),(32,1121528811051483319),(33,119309226336310),(34,12281446447),(35,1085497268072161446),(36,100066296062006),(37,139104396075234),(38,15052993573043837698114),(39,1121499123834839191),(40,76170997645868412746195094),(42,95667847315519),(43,1139547609016713330),(46,63779392569394),(54,1116992771334193214),(55,67078129041470),(57,8892375585306732527791),(58,842266599142613106),(59,53199193144131744341041287),(63,50032745603101),(65,355820107844493329),(66,14026924169),(67,1053921483682177071),(72,4464643547224429158422),(73,15167537238),(74,65289816507427531120648328),(78,531483586009358398),(79,5050854837628040146489009100734579),(80,116009685147786),(83,1139547611097399374),(87,1117021358502363198),(95,75263491412736369298186390),(97,1053968764360048690),(100,1117021362931564587),(105,1121528813869989969),(107,10469744704),(108,83570467741777),(110,596747853951963501626255376520),(112,9663946777),(117,974912),(118,15772434607),(122,14315123812294747291714),(123,7158178969948368552070),(129,508956790973792285),(130,40047780593683663078516903709641195634),(131,102816082436238),(132,1080966175620202557),(133,66497783073832329328820339),(134,136904902140018),(136,131951596609617),(137,1117021915707727986),(139,101167352037519),(148,1121524962625994785),(149,136355146326136),(152,139104932028494),(153,1135044010999431201),(159,517962341498339350),(160,138554169442397),(161,138553901146214),(162,15704481856),(163,1099002566376079474),(165,6899906522572792053874),(166,76473745668177118855872626),(167,138550679928951),(168,4353895526037841174575),(169,15436529783),(170,129208120066162),(176,6862977013326143496327),(178,138548666663001),(179,74962256289176073404088348),(181,1139527816330846322),(182,3948067134974747607087),(183,2028466290842674116885172300431366),(184,6715299437806084169751),(193,69821923213377438257037427),(202,129207784300714),(203,10200817688),(204,563016478237351961),(205,42041805153809293222161012011150753847),(207,1080930988697567279),(209,1117021362663047232),(210,4685796203007814641245713563271190),(211,1085474175442182319),(212,4243233078744013488178),(213,9187564043224569217139),(214,453131393155261185790444830734),(215,1116992772810154000),(216,12550791307),(224,581890458266250487958012887072),(226,136355214286967),(227,52593992161863209826377774),(228,292764215100571665),(229,4058639516323945988113),(230,4169256928722756567057),(237,549505682375163959),(238,626470506366937841476809498769),(239,127558852821201),(242,102816619585650),(243,100617327632498),(244,16912957503),(246,102266796662899),(247,100067571810419),(248,1139539910086336650),(249,506398982832490800655398712689931854708818),(250,15436013683),(251,8486322025257252274310),(253,139103993028785),(254,9297690498384890806334),(255,16912957563),(259,48383813427217),(267,149740858641074936261827836387675535982606),(270,606655908033303576105819775126),(272,83568923975735),(274,596749970642126541345636098190),(276,136351656296505),(277,138548129783824),(278,131956629979247),(279,549502383840256055),(286,1062978720179241074),(287,8671010148973494411327),(288,16643973198),(289,8671010148422463479922),(290,4501523500381562552346),(291,128651048697920),(292,56524034377051842955886655),(293,15704932475),(295,127005874454574),(296,1085494516138827951),(299,846779546229489707),(302,85769893863452),(305,562999985160208413),(306,50033685176349),(307,1135009371148263485),(308,307039355139028688265290203164),(311,63229301284923),(313,85772108234785),(314,516155),(315,702611573944311835),(316,4501550554418610970686),(317,12483739711),(318,9335174031757284933784),(319,581890458266250536891381235826),(320,549504033107746875),(321,131951596797985),(322,1035930730847666351),(323,292768064666533920),(324,74960116079503923604742176),(325,783709904220708896),(326,549499634591653950),(333,95662746558487),(338,14794739153262386675778),(341,127008761045158),(343,1117019713463271574),(347,134155586650226),(349,134154512908402),(350,463914747386011655),(351,129208120270962),(352,9335174029561080250482),(353,1085497268072161425),(354,842273747377414207),(356,62870636662092568835793031),(358,704545),(360,517963990832963654),(362,136903225057464),(363,524351),(364,100615448510488),(366,55616491349509745386061958),(367,16912924735),(371,68725584298016),(372,139104597450940),(373,127008761110703),(374,13691871370),(375,136904701403248),(376,128655075237994),(377,707149264204210315),(378,6715317454405429059638),(379,102264782938145),(380,1007731),(382,1121528813870227632),(383,129207784399023),(386,12483256440),(390,138554908508275),(394,15705333875),(398,9187564043223495475352),(402,1121528813870317752),(403,516151),(406,1058472917770256498),(407,134705409581170),(408,1035876298645831702),(409,4612217493216498794543),(411,10469621793),(412,4243215057748501389391),(413,4464404833902378016800),(414,14228807795),(415,5906235424),(416,292768064666533936),(417,15436013658),(418,614088988508725350115566018586),(419,134700644655253),(420,138548666163224),(421,1053969318680060019),(422,102266796204086),(424,5132046387854874449930519222960198),(425,770174366729855055),(426,639039),(429,71031291808897980530016319),(431,6174736416),(433,139104933027954),(435,569507429804409063629130448975),(436,4464643538427194843158),(437,14832722058),(443,15704973435),(444,606627495841284146276619214903),(447,10201538649),(448,1139543209896444061),(449,139104664330354),(450,1080990361923018823),(453,16644776088),(454,545000433077911608),(457,545000433883349048),(458,563017031416119388),(460,131957099815024),(462,481935743771074586),(463,465513817596995778698006904906),(469,100617059156103),(470,1040428282691068039),(472,4243192539750297198647),(475,138553901154423),(477,136905641074802),(478,15436898419),(479,9298280537014675341427),(480,132506721837198),(481,1017928977057505394),(482,6174670880),(483,842273746773524594),(484,121510330515570),(487,1058472917166243954),(488,129204361674891),(489,8855139765306268057628),(490,101167351881842),(491,516143),(492,67078129041467),(493,170161456621576387110593497139729249402946),(494,7919788133),(495,1035911484024758359),(496,545000433883209784),(499,128653330341981),(500,1121499123901980838),(501,1117024664487215270),(502,1139543212648317149),(503,129207784259722),(505,1058472368484516015),(506,103366643761299),(510,1040433780785995891),(513,16643973210),(514,16643973235),(515,6899902032168378056819),(516,9335137998013805961331),(522,1139537162649354351),(525,10470162465),(526,1053909390396850243),(527,15772238001),(528,3984978655114472939567),(530,14832722063),(531,3320792277422692532264),(532,8375339773454902059063),(533,124259378307186),(534,1053968764830138430),(535,1135035757279961163),(537,1058470170803527855),(541,138555109081181),(543,139100771664029),(544,1058472920589443186),(545,12483256398),(547,129206375235754),(548,76473450376141908490027165),(550,160629894382547443879281153818676974141446),(551,6899902034917157068915),(553,1116994974383554617),(555,9150665990447110414368),(558,11677851755),(563,302093037066671931799896522784),(564,1044935179309359191),(571,837769594503962681),(575,127005338452103),(576,131953878589552),(577,1139547610090455154),(578,1022413333821800586),(579,1139547061341356147),(580,842274297670066290),(581,846779546565165170),(583,102265051127866),(584,1117024657037000736),(585,837770698042949747),(586,562985691509096496),(587,842274297670320242),(588,1139547610761625714),(589,138555109695602),(591,16106790929),(592,463043377573797680209449050126),(593,1139547061005811827),(594,1085496718316232818),(595,136905372786769),(599,131951596798041),(606,9187564032779745771696),(607,128653061865561),(608,1139547610493157490),(609,1058449279075934322),(610,138554908549235),(611,1139547609419415666),(612,1116971880478679073),(614,1080966727188471920),(615,131956831346800),(620,124256760512626),(621,139104932823154),(623,102264782659642),(624,102816619552903),(625,69822365957758153963716671),(626,85772108242972),(628,16912195662),(629,85771571363872),(632,53801811172330366824841242),(633,1085484072456175761),(634,8523269561548874596490),(635,6899911046513921441906),(636,9298181398442399359055),(640,136354877866095),(642,1139547610694631538),(643,3800425643785434095641),(644,1121523865061081240),(645,8634112156672665083962),(646,292764765259038737),(647,76473745564581683512410226),(649,1116981228810993680),(653,8486285963469381099566),(654,1139547061341700272),(655,9335137998015416565948),(656,544971292194054161),(657,549472143847866410),(658,139100905914414),(659,846779546498056307),(660,1058448728581857422),(661,136905372786883),(662,1035927981665894553),(663,1099007517198532722),(664,14351864145614343323654),(665,563012083009683516),(666,86321931640974),(667,1121528812595069073),(668,1121528813870080175),(669,63228026224707),(670,481939042305957930),(671,8634098644228005576842),(672,12064621030353373036610),(673,3187043),(674,124255217016946),(675,463918595676954641),(676,1085494517279621265),(677,16174669963),(678,4243161012903638130713),(679,15705358563),(680,50582836740113),(681,3187015),(682,1085464276884332678),(683,136905372786914),(684,6862873390397438509088),(685,121510599155912),(686,14832705692),(687,480377258981920604048062873632),(688,124804368777350),(689,1035908187906162790),(690,1040432681274695833),(691,1139547610694262898),(692,1139539910891855986),(693,111608014168134),(694,463918595677020185),(695,124257364795506),(696,1116981226327212048),(697,1080944184179867760),(699,107214867447922),(700,563014831990071355),(701,1135043453391888462),(702,1116972981198831736),(704,3837386685927263756335),(710,50033081294880),(715,517974436394754110),(717,9187518983037966016687),(719,544971292731113504),(721,842273747041992818),(722,1139547610090733682),(731,16376160370),(735,435807788834585497722472038455),(738,1139547610493419634),(741,1040427732331274355),(742,1053922586415644778),(749,8486344547653704138899),(752,6493974576207536177288),(753,128655075270710),(754,1058473471284396146),(757,47834124779545),(758,14295900304),(759,66526628208672),(762,134155587002482),(763,72542264575382653808066592),(764,126459004706894),(765,102816619380850),(767,463924643527909414),(768,463919145969770518),(771,6715317440110234353712),(774,4464575984432314523670),(775,15704481907),(777,16912859182),(781,12214255649),(783,66526292607008),(785,563010982424281168),(787,8855491097755055079478),(789,1139513522277138547),(796,136351924822074),(798,106664910053514),(802,72846414743933133108723774),(813,100616455217266),(829,67078129041463),(830,1080990362594361406),(834,138550679429174),(837,139100771729565),(841,138554169442367),(849,136904903041135),(852,545000431937011782),(856,9297843610326659235864),(859,1058472368484507787),(861,50581830107153),(863,1035913683047768091),(866,14026506272),(870,128655343607866),(872,64878904459326),(873,69822624212175187038322830),(876,74960115948913829874155542),(877,70728875850522587749376054),(879,9335174029561080512725),(880,62127709175878),(881,16108011631),(882,819751350924992566),(883,1022383643450728518),(884,7158178974346951868550),(885,129205234262155),(886,4243233072146943696958),(887,1080913394498396192),(888,132506990280809),(889,9150422815860589289554),(890,138553901154415),(891,1080990364070625361),(892,544971292731129894),(893,463919145969901590),(894,837736055506984977),(895,544985588529627165),(896,103366643802266),(897,1058448728514674830),(898,481935193411149850),(899,35667370430758769427931215),(900,828762948495417479),(901,1053968769125048378),(902,1080966171056357408),(903,131951865233501),(904,69520097334600588331769919),(905,126452226637917),(906,15705358447),(907,138548666654744),(908,139104395854013),(909,14831779872),(910,15704998011),(911,10201079841),(912,15436030071),(913,16644882551),(914,1139543212648005808),(915,136351656632407),(916,16644489335),(917,126456320450662),(918,102266258858047),(919,837755298503933984),(920,136351656902713),(921,1080966171056398368),(922,563014831990071358),(923,109962371203209),(924,136355548889177),(925,1062978716488294539),(926,16980541611),(927,72541305110532779762450494),(928,1139543212648366288),(929,977381185167450166),(930,136347495669789),(931,80273610948694),(932,1058470169796796554),(933,6457081085311338004614),(934,1058442681200550027),(935,14563377184),(936,80273610948698),(937,1134987379708313724),(938,80273610948672),(939,837749804301860922),(940,132506923385002),(941,1040432131049119914),(942,50033684906013),(943,102816619479187),(944,63229301284926),(945,84122774093878),(946,9150666051479267565703),(947,96217066496033),(948,1040432131183337622),(949,136351656386614),(950,1121496924475826326),(951,102264782405665),(952,14315123807345938333762),(953,136351925067834),(954,58639839069356077190865030),(955,48383813484561),(956,131953073193023),(957,9150666051479267631239),(958,102814740168794),(959,12215238719),(960,974903),(961,1139513522277179507),(962,1116979029653635192),(963,549504031027347503),(964,797172872333721656),(965,9187564030580252598417),(966,9298280537558256320614),(967,4501523518525920698394),(968,4501523530070524289086),(969,1121524407836917846),(970,1139543210634641553),(971,4243043903368260198426),(972,1121524411997741135),(973,480375747861562150188313886854),(974,1040432130981970062),(975,76169189644207928430231606),(976,549504032638099518),(977,11677851712),(978,15503745190),(979,783706608773414958),(980,15435948118),(981,80273610948686),(982,8670992131822111735862),(983,6899906538516784439359),(984,102816686727315),(985,95667712892991),(986,132505715417264),(987,13691871379),(989,15772238013),(990,102814740168732),(991,684626314170916880),(992,517946946456313882),(993,5030634340139807188737383694000160),(994,1080966725309087856),(996,15906332826),(998,30575793745681680264998916001652392071),(999,10201727009),(1000,139102986404017),(1001,837749804301860987),(1003,571996609764109536384279568406),(1004,1121528814138876080),(1005,15839289450),(1006,12483256384),(1007,9150639005139001606187),(1010,1085497266260017296),(1011,129207784038539),(1013,463043378348817685419123589183),(1014,1139543212648317098),(1016,16175161519),(1017,1139544862318485724),(1018,1116995522328051832),(1020,12685009038),(1021,1085497268072218825),(1023,12416393279),(1025,4665315729044240550628589860216911),(1028,15704383535),(1029,132506923581627),(1030,5571448169104866164774),(1031,702630265642000443),(1032,126456320352314),(1033,74960964809927532383223956),(1034,15435620416),(1035,121510196502728),(1037,35667554893689309088047126),(1040,68725382848541),(1041,132506923434129),(1042,8486326530506415587462),(1043,684627416971264024),(1047,83572547919905),(1048,136355079987412),(1049,9298275971834007191584),(1050,1121528813870399688),(1051,14564253830),(1053,1134992873239355453),(1054,102816216858778),(1056,553993337540182041),(1057,139104597016753),(1061,563016481593212990),(1062,544997684231471129),(1063,4243165518152532975645),(1065,16980541660),(1067,644075225155715142),(1070,100063276326966),(1071,15705284811),(1072,292768064666468384),(1073,1121528813870252208),(1074,47834259185689),(1075,16108044399),(1077,8523269556600267137170),(1078,9335137998562622144688),(1079,47833453879321),(1080,9664315425),(1082,9664413729),(1084,1121528814205984976),(1085,702645110793838625),(1086,292768064666533913),(1087,1085481871218172046),(1090,693638465322098830),(1091,10201284641),(1093,4464643538427195088921),(1097,1121530463808970968),(1098,12483674158),(1100,571996609764109536384212213782),(1101,136905372786877),(1105,15704383552),(1106,792729752423284875),(1108,15704383578),(1109,3948067152569081397327),(1112,1121530462130856089),(1116,15435948096),(1119,563016481593065532),(1121,75264635363083714307678358),(1122,132506923540685),(1124,138548129538064),(1125,68725584363552),(1126,563017029738184778),(1128,16106864721),(1133,100617260572735),(1138,1085497268139327633),(1142,1139547061341700271),(1145,6604483882421463040082),(1149,1080949679992610849),(1150,12550815898),(1153,4353827965996921970713),(1158,544971293200973849),(1162,124806851911818),(1163,517963990832963606),(1166,128102769434758),(1169,136905372786896),(1171,50033282474013),(1173,824254399454986286),(1176,16107307089),(1179,15435948079),(1184,8855256858896579870752),(1186,481935193277063238),(1191,16980074635),(1198,1139532215182966941),(1199,616566985867709920896671506464),(1201,9335115446472846041134),(1202,139103993299101),(1203,62128581632032),(1208,1080963974113919063),(1209,1085463728873414798),(1210,136355146301551),(1212,1116992773347090489),(1214,138554169589871),(1215,76473745654662473696542925),(1216,8375371313497647243314),(1221,12215238702),(1227,1121515617918664857),(1230,139103993299146),(1231,1121530462466408600),(1234,842273746773524627),(1235,549504033309048879),(1242,129205167079563),(1243,128655075172406),(1246,819741454247182390),(1249,95667712679960),(1252,1058448728716075162),(1254,58639802162356030840946826),(1257,4169459600052776476686),(1258,1058449279075868826),(1259,69822365953250156289835071),(1261,72846377854976078946623630),(1262,132502896590990),(1263,11745411214),(1264,1085463728604979342),(1266,990879889489084564),(1271,977396031527518352),(1272,139103993348283),(1274,15571148995),(1276,6899906535768877908119),(1277,873796744135131270),(1279,35667554925223303646330918),(1282,3549842628615114374820126641283122),(1287,1040450824424702118),(1288,139104126623791),(1297,100615448510550),(1301,16980222109),(1304,1121528814205796553),(1310,85766202204185),(1312,62128313196576),(1314,12214788186),(1324,873801694353686703),(1329,824256600088977543),(1338,1085474174569595026),(1340,139103993348271),(1348,102816082509966),(1350,127008760971398),(1351,127008760971407),(1352,16644513855),(1353,1121530463808970936),(1357,1035927981665935530),(1358,96217066496016),(1359,409875948830457885),(1360,7158165463547801387146),(1363,16912711773),(1369,842261101517365390),(1371,12214550591),(1374,9335115465721481019580),(1375,132506923581615),(1379,15906234534),(1381,9335043381186522202257),(1382,292768064398032928),(1383,139104395952315),(1384,1121528814205984944),(1385,96768768688143),(1387,1139544862318485692),(1389,35737819283481),(1390,16107036719),(1392,1139543212648169617),(1395,74959009283906837427200087),(1397,16644243545),(1401,10201276494),(1402,1053925882802675799),(1404,96768768655499),(1405,56523739179593322934091839),(1407,292188609947429303471884066854),(1411,132506923163790),(1413,549504033309188158),(1414,4612235521359776063548),(1417,66526359715872),(1418,508942495779250208),(1419,596758433233301061579059953696),(1424,85771571306524),(1426,139104395952285),(1427,1135033558256771143),(1428,4501523517975896342554),(1430,14027415690),(1440,8670843516337842946223),(1442,563012083009675324),(1443,563012081130143773),(1444,102815746990234),(1454,1040432681274720431),(1459,103366643802259),(1461,128658296397871),(1464,9187564043226314096814),(1465,302093037177474016524588507191),(1472,9187582063123052830896),(1474,517946396499173414),(1480,134702188167317),(1482,132502896590993),(1483,463918595744325646),(1485,130307631538351),(1496,562985691509096480),(1497,1121528813869990059),(1499,4611978786491987329056),(1500,11677646911),(1501,15704383574),(1505,136904768684089),(1506,1080914493875806240),(1517,7449788463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4c114831b035d 0x11d20d7c37307c2 0x104422587410c8a 0xca619488e48533) (w 0x128a206c48d0725 0x2bac139441184da 0x62420d8b95002a 0x11d6243846b84e2)) (q (w 0x1474436829f0209 0x13fc1c1850303aa 0x76c32e41058896 0x10fc23182f7105e) (w 0x7440c3898b002a 0x106c51588710fca 0x7e4193846b020a 0x132432e41058896))) (q (q (w 0x41623a810483b7 0x65c00b837504e5 0x63c138889b0a5a 0x4bc2e442738312) (w 0x7e413942f78c62 0x10540374273820a 0xbe4232801105de 0xb5220ac44b0932)) (q (w 0x7445188015046a 0x28ac20a83810566 0xe0622584ff093a 0x106c1dc81d50f29) (w 0x140c27f849d0702 0xc9c3c0844b03f2 0x18d2082c273020a 0xbbc3ed867116e6)))) (q (q (q (w 0xbe43c0844b08ca 0x2b440e88b7084e7 0xa6649182988703 0xf3407382570845) (w 0x9cc0f782e5073a 0x4433587db0ce2 0x13fc246829912ba 0x248c1de83ed0e2a)) (q (w 0xbe4193878103f2 0xe84138844b0932 0x10b20f7c0a7164a 0x126417c83bd07da) (w 0x2cb212bc2710896 0x11c20f815f000e 0xe044ae81d1062a 0x7bc12b852b15a2))) (q (q (w 0x112c24c878103f2 0x1d3c592832704e2 0x11e0828b250742 0x57e0238271090d) (w 0x51400b822307c1 0x12343c0806f03f2 0xc9c225827109fe 0x11c476898b16d6)) (q (w 0x160400b41ef83f2 0x7e4194869507fe 0x86c0b6826884af 0x167428681c30392) (w 0x1b1c22482570512 0x17cc340865d0d9e 0x23b44c581ef0d7a 0x3fc08281f909da))))) (q (q (q (q (w 0x112c0af816b008e 0x1b143fd40ff84e2 0xa7c14e819a82db 0x9c40af84ff03f2) (w 0x5b4224419b8896 0x5ac08280ff0336 0x9c40af85030742 0x1aec2c440ff8896)) (q (w 0x154434a415f8b3e 0x6fc0ea815f0b3a 0x11c08280ff0e4a 0x112c13885030742) (w 0x187c3a285dc808f 0x97c14340ff878a 0x57e32785cf0c6e 0x7440b5c45d00dd))) (q (q (w 0xbe43c0867a82db 0x72614386308337 0x9b45b581a71315 0x7be31f867113e2) (w 0x74455f82850e15 0x66c0f784611316 0x1c520cdc3bd03f2 0x7be230898b157e)) (q (w 0x1afc2ea87970ca9 0xef402381f903de 0xbe411741ef8336 0xe020cdc1ef0336) (w 0x13fc243848d1302 0xe841e241ef8896 0x11ec24684fd04af 0x194a134c3130796)))) (q (q (q (w 0xe4c111827384ee 0x32412b8853091a 0xc4c1ff82690fda 0x1c643e0852308de) (w 0x96c44d818f0312 0x7e411d81e103de 0x66c02381050896 0x140a064c2f90f02)) (q (w 0x226c18a851f0aba 0x62622583810816 0x1aca0e4c4530391 0x3240e440e981d2) (w 0x624208848704b6 0x414193819b008e 0x1a52064c1f90896 0xe4a0c4c2290726))) (q (q (w 0x3a42ee419b8446 0x11c20e4c19b01d3 0x136c0f7c3a10d8a 0x1d141e242298896) (w 0xf12134c3130bba 0x1e04134819b01ae 0x11bc1ff8047020a 0x9a622584710626)) (q (w 0x9de22587190931 0xf2428287b703d5 0xbec0a383b90a9e 0x2b4426d836304ee) (w 0x11c22581f904d2 0xd120f5c23b0192 0x8ec0c48087035e 0x1e0423683ff1316)))))) (q (q (q (q (q (w 0xe840e881d5020a 0x126417d8017118a 0x13fc1ac83b90192 0x112c0f5818f0a06) (w 0x9ca043c1f9008e 0x11b41ff80870392 0xbec06484990f02 0x11c27f83590772)) (q (w 0x112c0f5818f0a06 0x63c378819a810f 0x112c56785030c8e 0x5b437841898f02) (w 0x191c320871d0336 0x66c367416d864e 0x11b403783ff08ba 0xaa417d81a70f86))) (q (q (w 0x9b427f83590772 0x4143c0844b02da 0x21c0c48327008e 0x14bc0c7851c82db) (w 0xee41c1834f15ae 0x11c0c4816d118a 0x5aa0b6c0870192 0xee44628657028a)) (q (w 0x140c0d384ff06b2 0x5b4326863104da 0xc9c02387810896 0x63c1144047810e) (w 0x41422580470932 0x63c0f740478192 0x1234174844b09fa 0x1712023c105008e)))) (q (q (q (w 0xb3c5074087881e 0x195c2798408820b 0x193c585809d0506 0xacc326888705f2) (w 0x48a0a2c0e10c9a 0xb5c0a2416b81e2 0xb3425881970e3e 0x28f20a2c3b50766)) (q (w 0x5140b6c197026a 0x17240968586828b 0x6260cf898a825b 0x65a0cdc8670b2d) (w 0xd1c06f41a7802a 0x2c404d802e835f 0xcfa017c35d1722 0x12c400b409b8626))) (q (q (w 0x72619a801e8163 0x18543bf86e5087d 0x1bc3a182750d0a 0x10e17c80b10086) (w 0x25fc46480790449 0xbcc00940b18742 0x2240598535006e 0x166448b807900c6)) (q (w 0xe2409c80b10d5e 0xdb415682b10552 0x245c4cb802880c7 0x2261b686af0cf2) (w 0xd9c2bf81d310c5 0x1cdc04640b190ca 0x1e2c09d81d313c2 0x2c419a859300f2))))) (q (q (q (q (w 0xbbc401408d8966 0x2c00780110cd6 0x18c044808d132e 0x3e021801706da) (w 0x48c54e80ab13c9 0x2cc1808b2901ce 0x18e09c891705a2 0xb24045805b0025)) (q (w 0x1e429a88d103a6 0x4e4031866b0b26 0x290418d800f0716 0xd7c1d08313002e) (w 0x18da007c2f906da 0x16e0ec81e10d16 0x1d243f9822f0e19 0x16c23e80c3091a))) (q (q (w 0x7c01f83e5077a 0xb1c07a85530a62 0x245c16880bb017a 0x17a433084e9066a) (w 0xe841ee800f0d12 0x10c259836d06be 0xdb419f82f9002e 0x20d4154832a801f)) (q (w 0xe43cd816307e2 0x6e40dd80770116 0x14d40e780610bc2 0xfe00a84d700f2) (w 0x304186802f01bd 0xac4154886b157a 0x5419283f10656 0x1db2017c4d509ae)))) (q (q (q (w 0x221202dc0c7043a 0x252031c13d035e 0x22a03bc35d01aa 0x62c0c68163005e) (w 0x73c3fc81b90376 0x39401c80c500b6 0x5403c806300ee 0x214a017c13d09aa)) (q (w 0x217417a4039933e 0x24c41e2405b8c42 0xf14088835e80c7 0x2263f8801480ef) (w 0x18dc321812d168d 0x1872045c6490b92 0x2c2a046c61b1282 0x190a04ac4b105f2))) (q (q (w 0x27432087910fe2 0x18dc2d480150ffe 0x6425882f90c76 0xe5c18186228163) (w 0xbe42cb80bb866a 0x1d3429a8012817b 0x76c0df8079075a 0x1b3c3408bb1092a)) (q (w 0x1dac0f082630bba 0x27400a80bd06e6 0x212a05ec2750962 0x2f432e83730176) (w 0xc5205dc27505f2 0x5643b48a8d00a2 0x2f600a83fd018e 0x1cd408784550bb1))))))) (q (q (q (q (q (q (w 0x64408f811b06d6 0x6f4218884f031e 0x12c41e88ac7036e 0x30e3f8817704ea) (w 0x5245c2879f0c2d 0x30e13a80190186 0x30c18a85570335 0x2f405d801904ea)) (q (w 0x2ee00c80150432 0x2ea061c2750b2d 0x2ee05e862f074e 0xec40a483cb0555) (w 0x86405d81e10402 0x5413a80190962 0x22a43f886ae8177 0x2ec1ec80d588aa))) (q (q (w 0x5400c84b105f2 0x172c0e786d28177 0x39600a80790a6a 0x173c07288711761) (w 0x187434b81e104c6 0x2ec34486630c9e 0x170a05dc219017a 0x2ec0cb85ab176e)) (q (w 0x2ee05882750432 0x742dd87f10b79 0x2f6231845b08aa 0x1c94431831503bd) (w 0x2f403740f58816 0x9d400c84b105f2 0x111439d81f0825b 0x42622a88670212)))) (q (q (q (w 0xf620b1c7610031 0x62e17c80190962 0x6dc54781770629 0x4240b1419b8376) (w 0x18a2084c01504ea 0x58e0c58455170a 0xfe4212841f0629 0x132c0b18149037a)) (q (w 0x540c984ff0a06 0x8641198109030e 0xd0432c410984b6 0x9d40df826f08aa) (w 0x185c30d828682c7 0xbe408481630b7e 0x5413a80190432 0x226c07a41098466))) (q (q (w 0x5408481d101eb 0x42605d80b1025a 0x8dc5cd818f0945 0x5640cd412d802a) (w 0x62e00a823702c7 0x66e15384170061 0x1702096c12d0315 0x4b42d580bd04f2)) (q (w 0x6425882f90212 0x2f605d80b104ea 0x17bc43880e5066d 0x42a084c6630742) (w 0x64406387690272 0x62c13282370b9e 0x6434a83730212 0x42600a864f0d12))))) (q (q (q (q (w 0x39443881cd0b1d 0x1a44327866304ea 0xcdc0af40c98192 0x424119861d0192) (w 0x9d405d80bd0b62 0x157a058c2190162 0xcdc331835502e6 0x1e7205dc64f04d6)) (q (w 0x2ec2938255023e 0x8642d8801502e6 0x9343ce40bb8162 0x63c29340bd8ed2) (w 0x2f4064c1730372 0x39600a811d023e 0x1e429c841b00c5 0x9541368aa70192))) (q (q (w 0x9ac0728015046e 0x1d6a064c0e504aa 0x9540648109831e 0x540b980e5002a) (w 0x5ec59687588193 0x155c44d83150dd6 0x7ec5a040e59246 0xd244e1834b04da)) (q (w 0x8e407285bd0f22 0x3242d785b3046a 0x2c617c80b10176 0x169c0d88b671541) (w 0x2ee2d783271386 0x3262de87910b65 0x2ee1a4826d0175 0x9ac2e18aa7117d)))) (q (q (q (w 0x1ac2085c25b04da 0x2bac2e0810b090e 0xbe405d80c901ca 0x16d42d881970162) (w 0x290446586d68177 0x15940b980e50c56 0x290407286af002a 0x4f401f802e8193)) (q (w 0x2adc58586ae805f 0x42e3c182de807f 0x2c2c3c182e70f19 0xbe42588931007e) (w 0x135c017810b002e 0x15941f280c906da 0x1a5a064c01501ca 0x1a2424f82e70f06))) (q (q (w 0x163c03c81068217 0x159407280c90216 0x3ec22740c9802a 0x2c0ad8a748217) (w 0x26406d412d8012 0x46c09088fd080e 0x2e544ee8555023e 0x1594096817303a2)) (q (w 0x1c0c18a415f802a 0x5ee03e876502b6 0x2a24176811b1025 0xfd412c80990f76) (w 0x1d242b080f90182 0x187a04cc0150302 0x5403c802b1262 0x4c07c8a89002e)))))) (q (q (q (q (q (w 0x3240af817b0336 0x542b2810b07ca 0x1eac3c885728057 0xbe400a810b1566) (w 0x32600b8125005a 0x1d9c20d826b07e9 0x56c0648079036a 0x159418a82ab002a)) (q (w 0x2752064c02b002a 0x1e408f841b04d6 0x54064802b0e06 0x135c13684c482bf) (w 0x4c04c83f509a6 0x1d240af83f102b6 0x42c06480270302 0x2d2204cc0150aca))) (q (q (w 0x5cc5ca841b01e6 0x2ec00a802b0132 0x2034091402b8162 0x3262148a8c8133) (w 0x1a220afc48f0735 0xbe4117801501aa 0x1594310802b0c76 0x35606780b1002a)) (q (w 0x11542eb87f10bb1 0x1b320bdc5cf08b6 0xcd40bd892702ee 0x9ec17c806f0032) (w 0x12c405880150aca 0x33c015801901aa 0x5ec037418b8272 0x64258827b05f2)))) (q (q (q (w 0x219c1f8819482f7 0x1d3c0c8c32509ae 0xea419a86ff0de6 0xbe40bd806f035f) (w 0x12c4058856504f6 0x354067802b0032 0x62c0de8139024a 0xbba0c5c0150236)) (q (w 0x6de3d580131616 0x56c0db80f10131 0xbe40de85350292 0x2c400a856504f6) (w 0x33c01580190962 0x2fc19e41b78316 0x2a606080ab0152 0x1ec0d985611519))) (q (q (w 0x2a450280bf80fa 0x62c00c84b104f6 0xac00a856503da 0x6da054c0cf0162) (w 0x165a054c0a9023e 0x640de817b035e 0x2c400a856504f6 0x106c06a80cf0056)) (q (w 0x5ec0d980c882f7 0x6406a801502c2 0x3260c580cf0056 0x37c06d81050075) (w 0x4840d980bf0156 0x1d52082c01500fa 0x26407887850df2 0x6f429a814902b6))))) (q (q (q (q (w 0x78406480a9020a 0x2c400a856504f6 0x33c01580190962 0x64403740998316) (w 0x26f409180b30db2 0xbe408281bd02b6 0xac00c84b104f6 0x1594021818b01aa)) (q (w 0x181c06780b1002a 0x542b280990c2e 0x2660df80cf0162 0x190c379874f0649) (w 0x172424784550dfe 0x12c413d82f900de 0x161c09b8637066a 0x154431b40a98c62))) (q (q (w 0x3263188587026e 0xe9c32482710fa1 0x26405480c90742 0x2c400a85650032) (w 0x26606a80cf0056 0x2a63d281830025 0x69204cc1870131 0x5d43b1856103c2)) (q (w 0x12c4058856504f6 0xac00c80d5066a 0x31406080b3019e 0x18d443540c9802a) (w 0x30406280a90192 0x2a6067802b002a 0x26407180231239 0x159401784d70316)))) (q (q (q (w 0x8e06780b1002a 0x4c05583730de5 0x38c48e8031114a 0xf940c5809901be) (w 0x35419a80b1002a 0x8c067802b0032 0xdc07140c58152 0x56c0dd8099027a)) (q (w 0x33c058801500fa 0x3261228756806f 0x25c07e8105937a 0x221406f80e700a6) (w 0x5417c813d00f2 0x106c275409782d2 0xc400980ab01fb 0x37c07188a5123a))) (q (q (w 0xf940c58099018a 0xdc06780b1002a 0xac01b80970152 0x33c05880150aca) (w 0x9140af40378152 0x39c02980c901de 0x14e0b4833505f2 0x6d406d891d07f5)) (q (w 0x4e429a80ab00f2 0xbdc3974097802a 0x32603c8884818b 0xdb4021805301fa) (w 0x159400c80d5006e 0x2a4067802b0162 0x25c2b040df802a 0x6d454780df114a)))))))) (q (q (q (q (q (q (q (w 0x3240c580990246 0xac00c883700a6 0xdc02180a901aa 0x33c05880150aca) (w 0x14e0e78098806f 0xdc03e815b0376 0x14c0dc4037802a 0x3a029c015006e)) (q (w 0xec07188310d46 0x1584153803107de 0x2ac05680130ece 0x46c09082dd00f6) (w 0x173a007c01500f2 0xaca018c92707a6 0x25e1c3852b05fa 0xd5c06280310f6a))) (q (q (w 0x2a600c833506da 0x267404583730061 0x1bcc17683f7062a 0xec156855d05a6) (w 0x8c071891d0aaa 0xb74007841b0152 0x1e408d81210132 0xdc23f805300f6)) (q (w 0x159400c80d5066a 0x33c00a80b10056 0xea403b400f87ca 0x5c19a803109ca) (w 0xc626f870c8047 0x8c34480950d5d 0x8e13d80170062 0x8842e9825f10f9)))) (q (q (q (w 0xc631086530b6a 0x249c2d08b210bd5 0x5c3e78031066a 0x2bac20584688063) (w 0xc6c2ac4037802e 0x9ec01886370b0e 0x13aa018c0170f9e 0x2ec1ba803b8f9e)) (q (w 0xc600780170062 0x218c2f680f5077d 0x11412740538816 0x2c2c0b187b280ef) (w 0x2bac02984af15e6 0x47447e408b8962 0xc4045803a812b 0x1542018c2f9001e))) (q (q (w 0x1a642c886870752 0x3c3e780310ba2 0x1a9402781ac8063 0x1ac0e185210942) (w 0x3cc0b1860308c6 0x16cc00c85910d0e 0x1dc018800f0f9e 0x163c29086948077)) (q (w 0xbe403784630b62 0x13e1eb84b100ee 0x13a035c931067d 0x22c3e7806b00a6) (w 0x6344b1404f85f2 0x181444a828b087e 0x13c0b1801d0c26 0xc400787cf0076))))) (q (q (q (q (w 0x46c08c84e28063 0x12ba016c27b005a 0x12c401b8af31616 0x1ddc2bf4037802e) (w 0x164c2a685848077 0xee00b803b0eee 0x16c430e83351205 0xbe401b803b0d12)) (q (w 0x5c258800f0f9e 0x1622016c031005a 0xc6c431859d04f2 0x118c19f83131262) (w 0xa6c48b403b8f9e 0xdc01d86890c3a 0x12c4016898b0efe 0x3c17c8031002e))) (q (q (w 0xc4c4318930805b 0xdb43e7833e8063 0x3c016838b0062 0xf742a081c8805b) (w 0xc8c19083a30a76 0x12c419f835f0636 0x13a459285ce8063 0x118c1af83a10752)) (q (w 0xb4418481ac806f 0x245c01880b30b1e 0x1dc1f28037067e 0x16d40418592806f) (w 0x1f3c03b80370d12 0x194c56d85b4806f 0x21942c2403b8c42 0xec19a80310afe)))) (q (q (q (w 0xc63e783e5006e 0x16cc2c880830d0d 0x142201bc00f0ca2 0x102c10c850d008a) (w 0xdb457587bf064a 0x6740eb80370062 0xb40df800f0f9e 0x63c23f87748063)) (q (w 0x640ac818707d2 0x12bc3c88667002e 0xbe45758af303a2 0xc400e802d001e) (w 0x3c3e7806a806f 0xc6c2f54037806e 0x740e88036809f 0x1a9a018c02d0062))) (q (q (w 0x180c012834b03f6 0xb400b86990032 0x2a3201bc03107ae 0x140a029c0cd122a) (w 0x63c20f8051084a 0x1da40c3879d1736 0xd2c0ac83d100a6 0x13c2c1402d805a)) (q (w 0x3c3e7802d1386 0xdc01883d706aa 0x275c36d81bc805b 0x12408d8119047e) (w 0xb44c5827b156e 0xb6018832707ae 0xb2011c16d0045 0x41c0114031839e)))))) (q (q (q (q (q (w 0x3bc082402380f2 0x48c45280e701e6 0x6e40b482f90276 0x2e14062403780f2) (w 0x6e2027caeb0e62 0x16c06240519766 0x6ec0a48aeb009e 0xc41d6803700f2)) (q (w 0x144083800f005a 0xc41d680370046 0x8e0168079001e 0x46401883ad0e95) (w 0xb400780790046 0x8c3bf81888047 0xc617c80170962 0xdd40df80d3067d))) (q (q (w 0xde00b88870076 0xdc00b8469122d 0xde20580170172 0x16d42d483791525) (w 0xbe401b80b10056 0xc400b84b1001e 0xdc0218508806f 0xc600780310816)) (q (w 0x185c316846304f1 0x118c09f40378c3a 0xbe401b80b90ec2 0x1dfc4c580170962) (w 0x118c061403795d6 0x16c401dc5b50b52 0x8c4c580170056 0x8c0188037001e)))) (q (q (q (w 0x9c42e74023801e 0xd7c58b83a9157a 0x1a5416181350462 0x118c50886890cc6) (w 0x101417c806f15ba 0x8c41f0403195d6 0x1b4423186950af6 0x1a1a018c4050062)) (q (w 0xbe420280310f0e 0xc4c0ea84728063 0x290419f86a10f26 0x248c0884037859a) (w 0xb940f940438626 0xf14173801b071e 0x15d42a185530086 0xdf41bd82a50ee2))) (q (q (w 0x12ec1f2858d006e 0x118c166869b0cca 0x3cc565401b8d0e 0xe9c12e86a70276) (w 0x2f1400c83a10752 0x64343801b01ca 0xc417c8699059a 0x3c016802300ee)) (q (w 0x123401c86d68037 0x76400f847d1482 0x2cc3b882130aa6 0x14ec1d283a3058e) (w 0xcfc46582d1122e 0xf941ba813506be 0xcfa00fc3350962 0x248c468403791a2))))) (q (q (q (q (w 0xdd409a833f0626 0x10e0ea831c8073 0xe402183dd003d 0x3c01680310962) (w 0x6c17c802300ee 0x1840b7839e803f 0x2dc05a825b0276 0xa1c1d1870f062e)) (q (w 0x1ae41af833f122e 0xdd419a86910be2 0x12c417c8135134e 0x13c2a481aa809f) (w 0xb4018801b0072 0x8640118077001e 0x7540cf401f803e 0x12c401682f9003e))) (q (q (w 0x5642e5401b8036 0x16ca00fc023005a 0x6c01585b10076 0x6e00f800f003a) (w 0x1cb43e489630515 0x2ee430281c70c26 0x7c4e1813507ae 0x8c03b800f0036)) (q (w 0x173417287aa801f 0x39c07c877d1652 0x203c32f401b8c1e 0x1164037401f84ce) (w 0x7c13386308047 0xae55383c4803f 0x19a2016c217061d 0x2b4c188403189ce)))) (q (q (q (w 0xa4c148842302d2 0x19fa01cc45b052e 0x20421a859f10f2 0xc44185841d0626) (w 0x192c20c82930522 0x6fc0e9858b08b6 0x16b201cc0310072 0xc440d0801515b6)) (q (w 0xa5c14982910846 0x7e44c5845b0c96 0xe601886610072 0xcec0df825b0e49) (w 0x19ca01dc223159a 0x1a0a027c039094a 0x2afc02585fd0666 0x9d43c086610cd2))) (q (q (w 0x19cc15f804f0c66 0x233201cc00f0072 0x1aa2027c2950526 0x2c1a028c2950522) (w 0xa4422f829310ae 0x14e01c866f0cc2 0x17f202dc3ff0819 0xa5c148805302a2)) (q (w 0x14e01c866f096e 0x12dc19380310045 0x14c33980390cde 0xa4c14886e08047) (w 0x198401180318cee 0xa5414883648047 0x1a0c26e804e8073 0x19a420585c5009f))))))) (q (q (q (q (q (q (w 0x19a4148894480a7 0x142030c6730cc2 0x14c33f86650956 0x14c220806080a7) (w 0x4dc19f40618626 0xa3c03084f30b16 0x14c189836d0c96 0x1994255803880c3)) (q (w 0x248c33f805306da 0x12d4028405380c2 0xdd445885ac80a3 0x1134011861906da) (w 0xa44028867f06c6 0x42f3866d0546 0x12d433482a10006 0x13c33280530cde))) (q (q (w 0x633080310cd2 0x433284b10071 0x1db417c88f28007 0xdd433f85ad018e) (w 0xa5414b800306e6 0x199425880230c32 0x133432140018002 0x404068835e8007)) (q (w 0x177432e80e904be 0x47c03a80128047 0x9c294818100fa 0xe621585a48063) (w 0x79427b89b50a9d 0xada027c3d50ade 0x92c15f85e500b6 0x80c10281d90292)))) (q (q (q (w 0xea44684051895a 0x14e0b3835f067e 0x1abc00783390d85 0xc3bc405b8d22) (w 0x137c399400384ea 0x9d43ff84650ede 0x1fc4455864080c3 0x641aa82750c76)) (q (w 0x11c418982d70e5a 0x18432181d10896 0x18613a82d70e5a 0x196c242807b13bd) (w 0x1cb41758159001e 0xc9c13a861505ae 0xb6c2ad84468103 0x131c39e850f0a9e))) (q (q (w 0xd8c26d85f50982 0x29e428585fe8107 0x20c24983bd0292 0x6431a82d70e5a) (w 0x20431f83270c2a 0xcd4382408b84ea 0x18fc030808a8133 0x2a7a030c2750102)) (q (w 0x22e13a85c905ee 0x3c40778a911541 0x18d416b872d0116 0x7a403086390c76) (w 0x22e13a83270c2a 0x22c09180b30c01 0x1cb437e858700f2 0x18431c864705ae))))) (q (q (q (q (w 0x18fc13a801903d2 0x45c4ef408b84ea 0xc9c13a86151522 0x22c0ac82d70e5a) (w 0x9d430a82d70e5a 0x1860f48061064e 0x22e13a87110c75 0x852054c2750c71)) (q (w 0x236c11980c7013e 0x22c1b680a909be 0x9d419386150032 0xe844b380028117) (w 0x1cb41aa84db14ea 0x185432d863505ae 0x22c0f4832704ea 0x7a204fc061024a))) (q (q (w 0xf54550854b0582 0x9d430a808b0c6a 0x2a616b872d064e 0x159c282855d102d) (w 0x120c26d854f00ae 0x27c054820903d2 0x9d419386150116 0x7a4476873280af)) (q (w 0x49416b872d0c72 0x20413a805700c2 0x3ec0bc89f880af 0x12241098b5d0f4e) (w 0x3c0f2849707aa 0x160a030c05707ae 0x1464032807113a6 0x2902040c3d706aa)))) (q (q (q (w 0x48c09280150f66 0x6143f680030102 0x181419a81a90c16 0xf5c30486030572) (w 0x15c07d83bd06aa 0x1c030882503b2 0x182a001c3d70c26 0xc10789b513fe)) (q (w 0xae402b85190a2e 0x1841eb86090c06 0x182a001c14906aa 0x181419a81a913e2) (w 0x24ac10981d90c26 0x182430180570006 0xe03083bd07ae 0x2cc06383691385))) (q (q (w 0xc1f482150c22 0x180c15c80570a2e 0xd5403083d70c12 0x1e9c07d80548007) (w 0xc02b83d70912 0xc06585da8007 0x19aa001c06100ae 0x7942e681a9066a)) (q (w 0x199c338802703b2 0xb144e682130016 0x15c00187b100c2 0x173457f83c28017) (w 0x145c0508a230ac6 0x3343d883550a32 0xc4e4854f0292 0x184005820f00ae)))))) (q (q (q (q (q (w 0x2c9c4ff86c8804f 0x146428b80250d4e 0x1aac57f869880ab 0x253c2d1869300aa) (w 0x145c4e4802702fe 0x18402b83550a32 0x2c10780030292 0xcd43828674804f)) (q (w 0x288c55087490786 0x3ec3be89150142 0xc3d8802701ce 0x9e00580cd00ae) (w 0x288c16c860d0ac5 0x1ec403080fb0fea 0xfa400580cd0166 0x19aa02ac02700ae))) (q (q (w 0x27ec5118ae7122e 0x31c06680b30f62 0x15c24b83e90016 0x1543d780270422) (w 0x15ba001c00300ae 0x33448a877d1036 0x3ec1aa85170166 0x3ec00d400b80ae)) (q (w 0x1ffc25f401b80ae 0x39c04c82d10006 0xf941de87490572 0x9e1aa805701f6) (w 0xc3ff83750b69 0x23444f0859280ab 0x1f419f83550636 0x9c43d805502ae)))) (q (q (q (w 0xb5c1de87490036 0x3cc07d80030ffe 0x92200dc3e500ae 0x15c005801b03ca) (w 0x15bc2b4854e8017 0x15c1eb861307ca 0xc3ff87b28037 0x181400d80278672)) (q (w 0x2e1eb83550016 0x2c1eb800f0c11 0x17540938a9e8037 0x1f405e85b90d56) (w 0xc3ff82d7019a 0x158a02ac05701e6 0x15c07c80fb001e 0x15405e83de80c3))) (q (q (w 0x6c03080cd00fa 0x2c00187ff00ae 0x9240ae86088037 0x15bc2b08915078e) (w 0xf5c005801b03ca 0x2e02b80f901f6 0xf341aa83530379 0x2f41e3869f0d3a)) (q (w 0x1a6403e815706b6 0x2c30187471446 0x15c1eb80fb01f2 0x6e27080568017) (w 0x2bec02ac9a50e8d 0x180c00d8057058a 0x3dc12c406187ae 0x15c03080cb0416))))) (q (q (q (q (w 0x180c00d86670016 0x152030c00307ae 0x18403d8a230036 0x15602b83d70c06) (w 0x1ec374800b04b1 0x6c02b866700c2 0x15203ec3d70c06 0x180c030807d036a)) (q (w 0x196c0a5405587ae 0x18602b817f0036 0x158c1e6853d0ea1 0x1d7c0b483550b9a) (w 0x6040bf801b001e 0x17ea030c06100ae 0x15400580570a36 0x17ec00787b307ae))) (q (q (w 0x2c00187ff00ae 0x9c302406180c2 0x168c1eb805506aa 0x1824030800b00ae) (w 0x1842d1800f07ae 0x1d4a013c0570016 0xb143a8802504da 0x18412c825503c6)) (q (w 0x9c00d800b00ae 0x82400d87ea804b 0x15c0018025041a 0x1494129401b8016) (w 0x824005805707ae 0x184c00d8003004a 0x1c02001c3d70036 0x1dfc08a800b84da)))) (q (q (q (w 0xc02480570d0a 0x6e3768003864e 0x1b0435b817707dd 0x12c43d0800f077a) (w 0xc00b82f90036 0xc22f828c8037 0x3cc09b802a804b 0x1c04498822b0cbe)) (q (w 0x63c0e881cf03f6 0x43435b803109ba 0x1adc0fd8030804f 0x1374013812b0dba) (w 0x5c1b98025060a 0x12f2012c3e50036 0x44c05740278626 0x5c1b986c70e52))) (q (q (w 0xae00180250036 0x504039895f0c81 0x17140e8813312fa 0x1a8c433845b13ea) (w 0x189c25389448063 0x5c25c82f106c2 0x156001806e8093 0xdb4018804900dd)) (q (w 0x91a018c003021a 0xac086803101d6 0x1c5402a40318036 0x43401881530093) (w 0x3b2018c01b0056 0xb9c3644057857e 0x12642ca86f7026e 0x1fc40c78193039e))))))))) (q (q (q (q (q (q (q (q (w 0xc402b865507e6 0x6e00d80250056 0x1cd2012c1d110fd 0x136c38b402b8006) (w 0xf144d383a105f2 0xf7a018c0030632 0xc4257840b0b02 0x169c25c8aeb07fe)) (q (w 0x69c284801706ea 0x262c00a8aeb06ea 0x6e00b836d0036 0x18dc347810b0e91) (w 0x17423c81e1079a 0x3c1de82f90d1a 0x5c30e84b9066a 0x17607987008063))) (q (q (w 0x96c41d82610c6e 0x137458680618d2e 0x1714039c69709d2 0x193c268848d0062) (w 0x1cc327407d802a 0x534140863680e7 0x136c02385f5045a 0x193c26580730262)) (q (w 0x1ce00b861d0972 0x1a8c0df805707e5 0x184438873510c2 0x1cc263802f0d2e) (w 0x5c30e84b90c9e 0xbe001807d002a 0x1ce001878907e5 0xc0398133050d)))) (q (q (q (w 0x1a3c299869080e7 0x18403980570816 0x1ba030c69709d2 0x136c02385f5045a) (w 0x135410c80610262 0x12e4327802f091a 0x1f400a80170c3a 0x210a017c0030d2a)) (q (w 0x3c39e8a9b031e 0x12e426585f903fa 0x1a5457980150c3a 0x3c1de801706e6) (w 0x123401840618006 0x1f4017806109aa 0x2bcc00a83730d2a 0x6e00b836d0036))) (q (q (w 0x3c17c87a10d55 0xbe0018689148a 0xab42098bc31599 0x73c20f887505da) (w 0x1adc3f883f3037e 0xc6001865300ae 0x6fc31d825b14b1 0x19ac5668bb1050e)) (q (w 0xebc1ca40618006 0x1354213848d0872 0x18410c821f0436 0x43435686b50266) (w 0x184023803e80c3 0x1a245228031021a 0x5401786530c42 0xdd41b786b30b6a))))) (q (q (q (q (w 0x5c00d837306e2 0x1b7c2d2401b86da 0x16442f810e805f 0x1ec09c80f10ff2) (w 0xc600a817500be 0xc7c01a83e307b5 0xb2c49184af086e 0x12fc1bf8aeb0626)) (q (w 0x1dc38f835f078a 0xd600083a709ba 0x23f412d80e709e1 0x1a7201fc1e50986) (w 0x117c579405987be 0x80a02fc0590056 0xc33e40618006 0x1b8c121886680e7))) (q (q (w 0x1abc25c878f00de 0x1a84001848101ce 0x23ec029406f8e1e 0x1db43b486590e72) (w 0xaec246806f0c52 0x1b8c2cb406f802a 0x1f14077806f001e 0x1abc00480a3014a)) (q (w 0x1be00186a10182 0xb4034816f0615 0xdc41b786e3070a 0x1ae42f8805b001e) (w 0xb634886a10d5e 0x14d4026870f0e7d 0x194033800505c6 0x12045cb82bd0616)))) (q (q (q (w 0x133c45586cb04fe 0x4400486c3070a 0x1abc35c85f1001a 0x24c401686910d42) (w 0x30403780c90b32 0x4001808f002a 0x160ac865a8003 0x241cc827f0901)) (q (w 0x25c2004c00d0022 0x1a840008055000a 0x1664498802d0012 0x1bc04780c10192) (w 0xcb44334001802a 0x24c401680010dc6 0x5403780c90b32 0x6047800d0182))) (q (q (w 0xa0c35085eb0b79 0x21bc35040098002 0x42de8691060e 0x1b8c00480050c52) (w 0x456e801c8003 0xc14340018006 0x360018b0a8013 0x2c5a016c0030139)) (q (w 0xc486404d8006 0x76001801c80b7 0x21f2032c0030fad 0xc23340678006) (w 0x1be001827880d3 0x226203ec0030e7d 0xc2cb40818006 0x23e00181c08117)))))) (q (q (q (q (q (w 0x1b204cc0030da1 0xc01d406d8006 0xe00180508077 0x153c0998039005d) (w 0xe60ec8060805f 0xf82028c4ab1115 0x12a404840618956 0x15e00780568123)) (q (w 0x2204ec1ff00a9 0x2632f84c304b6 0x2560f280950425 0x3e408e853f078d) (w 0x86447e800901f6 0x260f2856f012a 0x17ec079812f0bbd 0xcfa004c65f0012))) (q (q (w 0x2560fc831b0036 0x741708433085d 0x241de85470616 0xae422f83e50636) (w 0x27404a862f0d4e 0x25635384b508be 0x27e0ff82f90011 0x152050c72300e5)) (q (w 0xa0a051c2f903ea 0x4d406788a3160e 0x193c070845500f2 0x4d43d140a5826a) (w 0x11542b940a5814a 0x37415940a98f56 0x4600880c10156 0x13a437a845f0e25)))) (q (q (q (w 0x2be0c3883c815b 0x13fa058c9370039 0x564563873d0212 0x2de4338054816b) (w 0x1ad2028c2b500a1 0x2ee2e986531042 0x3641d081450789 0x15205ecaeb06c6)) (q (w 0x16844b28af508a2 0x16d417c83c50752 0xd8c06c85b30962 0x59405e819715d6) (w 0xc6c0cb8256817b 0x16bc24e85370f7e 0xdb457580a70b66 0x63c5c08040814f))) (q (q (w 0x112c2d380a70a06 0x2bac05e84af008e 0x22c2d9404182ca 0x117c02c408b8b6a) (w 0x22e045800f0b62 0x2d42578b150039 0x13540b282191126 0x65c1b68aeb0082)) (q (w 0x12d438340a78b56 0x16cc2d880a700b2 0x17d41e584d107fe 0x59402088530116) (w 0x29e00d8aeb06da 0x13fc0a6818d0915 0x1e6205ec5f504da 0x16c411686a30fe2))))) (q (q (q (q (w 0x214c05385f509a2 0x2bac0b280410116 0x15ac257404186da 0x1644af803502aa) (w 0x16ac0158361096a 0x16d41d385b315d6 0x29e2d8808b0082 0x29c2d384b90af1)) (q (w 0x29e2da80410b66 0xf1c413815d00b1 0x3e408e80fb096a 0x16cc0f288fd0056) (w 0x137c04585b50082 0x2bca015c01b014e 0x16ac4af84af08aa 0x1042da83a700be))) (q (q (w 0x29e015851515d6 0x15bc02f82bf0069 0x145405384df0036 0x22c2da80410056) (w 0x3c0fa402b832e 0xd8c05e40418132 0x22e00c805f89b6 0x3ec1e3803f0a7d)) (q (w 0x15bc1d380f9023a 0x5c0f288fd0d32 0xdd404581650032 0xae0208aeb0056) (w 0x16425f81d10fb1 0x117c22d84af003a 0x2bac579845508c6 0x101404c402b8056)))) (q (q (q (w 0x16601686ce807f 0x1942045c4ab00a9 0x174204cc6a500de 0x3c28040a78eba) (w 0xc4c02640bd807e 0x1bd2061c5eb087a 0x22e402580c58332 0xef438a86e31022)) (q (w 0x2f605e803f001e 0xef438a880b0dc5 0xfe01f80bd001e 0x29a05ec0771171) (w 0x71401a86a70d16 0x794352802b0e42 0x15a435340a78032 0x29c04c88cb06ee))) (q (q (w 0xac00c80930d32 0x5f411e4099807e 0x83c54640a7888a 0xf2c038812309b2) (w 0x72c29e859d0ae2 0x1e14367801d0fbe 0xf5427a80070bba 0x115a038c6810432)) (q (w 0x1fc03840cb84a2 0x86436782e50196 0x1544289812280e3 0x136421d820f0046) (w 0xcc3f383cf014e 0x13d40038071038a 0x1c8c201821907aa 0x12ac34087730482))))))) (q (q (q (q (q (q (w 0x15f40f382ae800f 0x29c025863d0ef6 0x8e3408723038a 0xce01582390195) (w 0x10842ce843503b9 0x19a038c6810396 0x2c5436a807104b6 0x1b3c019801d0fbe)) (q (w 0x1b3c172807f0bba 0x1c8c20184ab0046 0x3ac00387730482 0x20cc015803f0132) (w 0x26401584ab0806 0x16745708058800f 0xcfc10386dd0626 0x1acc24886951196))) (q (q (w 0x290447686588047 0x11403b864f003a 0x1f4a019c0230462 0x2c543bd801d000a) (w 0xafc053804b0902 0x26c026405986ee 0x2134240804d887a 0x1bc1bb80590e56)) (q (w 0x1643ee805480b3 0xfc00380230066 0x1e003809d0056 0x24345875d0bb9) (w 0x1c8c0e280350047 0x79401584ab0806 0x8e402740338ade 0x232c011404f857e)))) (q (q (q (w 0x8e0f2802b0d66 0x1da027c04f0add 0x13c125854f00de 0xcc011856f03ca) (w 0x1e01f8099000e 0x118c15f8abf0039 0x1a544ba84910047 0x8c406140338a02)) (q (w 0x743b280a8809f 0x1b8c1168add014e 0x1454034804f0002 0x942000c5110462) (w 0x202438a801d0472 0x6015800110ce 0x13e31b81990d2d 0x25f202cc0c51021))) (q (q (w 0x16408988a9006a 0x40278463003a 0x44c00e40678032 0x1be5ed8bbb0f52) (w 0x17ec00e81570f79 0xafc48a8937078e 0x22a2038c1e5136a 0x20840388715006a)) (q (w 0x15bc03780010012 0x1c01980bd00ce 0x182000c03f0056 0x154118805b09de) (w 0x3c400940078956 0x2cc09183ab01de 0xb34092802b0df6 0x1954327864d02da))))) (q (q (q (q (w 0x11400e807900ee 0x4004c1350f9e 0x11618280548003 0xd3401d8a410901) (w 0x114045844303fe 0x400b87270056 0x16e000806c808b 0x1cac030c2bf00c9)) (q (w 0x2e44378091056a 0x16c1a68443044e 0x5c01f80450cba 0x1c7402a40458002) (w 0x400b8727008a 0xfc0158032808b 0x1440404033808a 0x12c37d87ac80a3))) (q (q (w 0x16e00b808d0c3a 0xec371822d00a1 0x1eb201dc01700b6 0xa430e804b08be) (w 0x1a400b803b0172 0x142014c5110056 0x13c02c84f90172 0xac46580290c5e)) (q (w 0xafc028403b802e 0x188422f80b90d56 0x1c9c01f803b0d12 0x44bc8045002e) (w 0x11c4db40338066 0x22a443388cb12fa 0x114000802b0066 0x124401185008067)))) (q (q (q (w 0x1fc400e40238d2a 0x23430e84630077 0x40158227008f 0xad403088b8809f) (w 0x11c00b80b910de 0xfc0158023009e 0x228c01980450002 0x1b52011c0450066)) (q (w 0xbfc025801d162a 0xafc2b686c68067 0x1a5446586dd0066 0xce00b86b30c5a) (w 0x11617f804b0bed 0x1894426804d0c51 0x1c3178045057e 0xe444204007802e))) (q (q (w 0x5c045800710ca 0x18435540078056 0x2e44378091056a 0xcc00386890c42) (w 0x8c00b803f0056 0x72003c00112f2 0x140423182bf05fe 0xafc17f40338d2a)) (q (w 0x118c22f801d0c4a 0x18405840458c3a 0x21bc24d82b5011e 0xcc4bc87270052) (w 0x8c00380450172 0x1e0008017007e 0xa6393812b00a9 0x178c12580b90071)))))) (q (q (q (q (q (w 0x5c39380290116 0xa6003800112f2 0xe9c079800b12f9 0x202400e835f07ce) (w 0xac00380291152 0x18440a40078046 0x2e4113886f056a 0x197401f80170c2e)) (q (w 0x68a005c001000e 0x760058001000e 0x74003800b1145 0x2e40a886e800f) (w 0x7600381350cb9 0x2e4113800300a9 0x1c9c052861b003a 0x1c01f8001002e))) (q (q (w 0xc09a800a8007 0x1c00080170c36 0xce400785b88003 0x16d42d885b30056) (w 0xcfc18983508007 0xafc2dc845f0572 0x29042de804b0796 0x16cc2e084ab0056)) (q (w 0xc2d885ab0042 0x8401586b10002 0x1e00085b50b56 0x16ec2d8802d0b69) (w 0x16cc2e084ab000e 0xb544f740018002 0x44918043064a 0x2e25385ea800f)))) (q (q (q (w 0x1b8c02580ad06bd 0xef401580410e2a 0x17c353401d801e 0x1a6404982bf006a) (w 0x8600080170032 0x4015871b09b5 0x2e00580008047 0x290418989230dad)) (q (w 0x232c0008023067e 0x8c34b40298056 0x7401588cb0052 0x1bbc00580208053) (w 0x7401486890056 0xac46583b68017 0x232c04f80548043 0x164a010c02b0042))) (q (q (w 0xcfc10383131046 0x15408680370056 0xac01086890686 0x7400580230002) (w 0x18bc28386968043 0x1882014c0170d92 0x232c34486ab0ada 0x5c01580230052)) (q (w 0x5e00e800b0042 0x1c5437189370075 0x1da005c00b002e 0x9f200bc00b026a) (w 0x6000836304e2 0x193c32f84dd0019 0x1c00081350506 0x5c30d84b9046a))))) (q (q (q (q (w 0xb34443800f02da 0x2400540018016 0x5c409a8330800f 0xb3401580070c36) (w 0xc000c0010016 0x232c01185c28007 0x40cb802b0b6a 0x8cc2cd40018006)) (q (w 0x3c1de8abe8007 0x28a003c001002a 0x1e00780070dc6 0x1c30781f50091) (w 0x7441424007801e 0x25744cb80868013 0x1c00084db1456 0x143d28a748017))) (q (q (w 0x92006c00702b2 0x3fc275831300f2 0x6c00c8001002a 0x3e0008015001a) (w 0x276c06085450191 0x278401283c110d6 0x3c20d807912e6 0x400a800d0aee)) (q (w 0x1e416e400f800e 0x4c06085350156 0x4e411b812d0a96 0x1c0068577001e) (w 0x2da007c001002a 0x2fc4ef40178e3a 0x141f5848515f2 0x44a002c00702b2)))) (q (q (q (w 0xc4009401d800e 0x1e40e78535075a 0x5a010c001002a 0x3c0028727003a) (w 0x1600c8001002a 0x1c8c02480890001 0x23b40ff400f800a 0x140008015001e)) (q (w 0xdcc140865c801f 0x14a00bc0190c72 0x214c2468167025e 0x5c03e83a101ae) (w 0x1400786e30e46 0x3b415c86e6803b 0x110c38e872b0902 0x400a801d060a))) (q (q (w 0x7600780050032 0x7fc553801700f9 0x3c3718723003a 0x5ac1b54017800a) (w 0x11144b28431084a 0x76000813902ee 0x8e002800f0141 0x7600080c70039)) (q (w 0x100400e84770719 0x1c74395848106e6 0x5401187dd060a 0x1439180190002) (w 0x8a002c017001e 0xd7a002c00503fe 0x17b4008841b154e 0xbf408d80790896)))))))) (q (q (q (q (q (w 0x11bc00d8013010a 0x4b449181d10782 0x102c006854b0a56 0x3e0028001002a) (w 0x18742e381030c51 0x1f425c8a450c36 0xe8400580b50036 0x541b184db0b6e)) (q (w 0x1401e80190002 0x1592005c00f000e 0x2d1431440118466 0x12e452282f1029e) (w 0x64553801f00fa 0x4402b801b007a 0x3c0028001002a 0x8403540178016))) (q (q (w 0x15dc0058133002e 0x4402b801b000e 0x3c0028001002a 0x54c0e880728017) (w 0x1cf404182331536 0x400a83630b6e 0x2c0038005007a 0x1d4c25a8578801f)) (q (w 0xf542b187570ea2 0x1c00082330e12 0xeec01340118032 0x15dc00d8147067e) (w 0x153c38a81330022 0x542a587f103a2 0x14007800b0002 0x73c0314017800e)))) (q (q (q (w 0xcbc0ca81b9005e 0x1db4461807b02ea 0x5411980c70022 0x1b8c00380050002) (w 0x3c553800b002e 0x6c0a9807c8033 0x1401e8aa70032 0x660058017001e)) (q (w 0xcbc07680310021 0x8cc063876d1186 0x140078001002a 0x2c00b86e3000e) (w 0x54c039400f8032 0x1401e8017001e 0xd5c04b40058016 0x48407180db0f6a))) (q (q (w 0x2e544ee85550236 0x8dc096817303a2 0x400a800d000a 0x4c07c80748017) (w 0x1c0cd817308fe 0x5400581b107ca 0x17a005c0050002 0x4a41af400d800e)) (q (w 0x6c02b800d154e 0x540058003000e 0x172001c001000a 0x54001800b84d6) (w 0x1582001c0050002 0x79453185a301f2 0x1e00380010ade 0x47408a87cd03ed))))) (q (q (w 0x2a6c05780f9023e 0x40b98007046e 0x1400080150362 0x25434b400f8006) (w 0x106c0a1822b09ba 0x2a9c0e7807d0176 0x34004801b1536 0x5cc0d8800702a6)) (w 0x140008015001e 0x400a800b0006 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h79 h84 h86 h90 h95 h96 h109 h111 h123 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2076050 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1363 u155 155),Z2652,(R Z4022 u103 103)⟩,⟨Z362,Z1617,Z2946,Z4100⟩,⟨(R Z694 u142 142),Z1959,(R (R Z3226 u125 125) u128 128),(R Z694 u142 142)⟩,⟨Z1064,Z2247,Z3896,Z1064⟩⟩,⟨⟨(R u1 Z104 1),Z1400,(R Z2724 u181 181),(R Z4040 u109 109)⟩,⟨(R u65 Z447 65),(R u34 Z1714 34),(R (R Z3015 u90 90) u114 114),(R Z4120 u107 107)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u48 Z2026 48),(R u63 (R u48 Z3267 48) 63),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1132,Z2329,Z3918,Z1132⟩⟩,⟨⟨(R u1 Z205 1),(R Z1470 u157 157),(R u86 Z2783 86),Z4060⟩,⟨(R u79 Z539 79),Z1770,(R Z3092 u188 188),Z4153⟩,⟨(R u18 (R u1 Z833 1) 18),Z2117,Z3493,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1187,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3938,Z1187⟩⟩,⟨⟨(R u86 Z287 86),Z1504,(R u63 Z2824 63),(R Z4079 u103 103)⟩,⟨Z615,Z1852,(R u63 Z3135 63),Z615⟩,⟨(R (R Z966 u81 81) u84 84),Z2178,Z3730,(R (R Z966 u81 81) u84 84)⟩,⟨Z1248,(R u34 (R u18 Z2560 18) 34),Z3981,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1369,Z2673,Z4028⟩,⟨Z401,(R Z1630 u160 160),(R (R Z2961 u123 123) u125 125),(R (R Z4104 u103 103) u109 109)⟩,⟨Z718,Z1965,(R u63 Z3233 63),Z718⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2271 u107 107) u112 112),(R Z3903 u96 96),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u65 Z125 65),Z1406,Z2745,Z4046⟩,⟨Z455,(R u98 Z1731 98),(R u63 Z3023 63),(R Z4125 u109 109)⟩,⟨(R u48 Z790 48),Z2056,(R u63 Z3271 63),(R u48 Z790 48)⟩,⟨(R Z1153 u151 151),(R u48 Z2333 48),Z3924,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1479,Z2793,Z4064⟩,⟨Z546,(R u34 Z1802 34),Z3111,Z4157⟩,⟨Z917,(R u34 Z2134 34),Z3500,Z917⟩,⟨Z1199,(R (R u48 Z2461 48) u176 176),Z3945,Z1199⟩⟩,⟨⟨Z307,(R Z1525 u22 22),Z2897,(R Z4083 u109 109)⟩,⟨Z628,Z1888,(R u63 Z3139 63),Z628⟩,⟨Z1023,(R (R Z2195 u47 47) u171 171),Z3774,Z1023⟩,⟨Z1280,(R Z2616 u179 179),(R Z3993 u103 103),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1389 u95 95) u123 123),Z2690,Z4032⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z2989,(R Z4110 u103 103)⟩,⟨Z722,(R (R Z1984 u47 47) u167 167),(R u63 Z3238 63),Z722⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2282,(R Z3907 u107 107),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1413,(R (R Z2750 u119 119) u125 125),(R Z4050 u96 96)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1739 98),(R u63 Z3030 63),(R Z4130 u109 109)⟩,⟨Z794,Z2065,Z3317,Z794⟩,⟨Z1158,(R u48 Z2345 48),(R Z3928 u103 103),Z1158⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1495 u95 95) u125 125),(R u63 Z2808 63),(R (R Z4068 u96 96) u107 107)⟩,⟨Z581,(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),Z4161⟩,⟨Z935,(R u98 Z2151 98),Z3632,Z935⟩,⟨(R u86 Z1212 86),Z2512,(R Z3950 u107 107),(R u86 Z1212 86)⟩⟩,⟨⟨(R u79 Z328 79),(R u86 Z1546 86),(R (R Z2909 u119 119) u128 128),Z4092⟩,⟨(R u79 Z646 79),(R u34 Z1911 34),(R Z3198 u190 190),(R u79 Z646 79)⟩,⟨(R Z1046 u22 22),(R u48 Z2228 48),Z3817,(R Z1046 u22 22)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2624,Z4009,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,Z2700,Z4036⟩,⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),Z2994,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u111 (R u79 Z757 79) 111),(R u48 Z2019 48),(R u63 Z3245 63),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2298 u47 47) u173 173),Z3914,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨Z185,(R (R (R Z1446 u84 84) u90 90) u96 96),Z2761,(R Z4054 u107 107)⟩,⟨Z522,Z1763,(R u63 Z3037 63),Z4145⟩,⟨(R u79 Z804 79),Z2083,Z3328,(R u79 Z804 79)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2377 u109 109) u112 112),Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R (R Z1499 u95 95) u125 125),(R u63 Z2817 63),(R Z4075 u96 96)⟩,⟨Z604,(R u98 Z1838 98),(R u63 Z3125 63),Z4165⟩,⟨Z961,(R u98 Z2160 98),Z3641,Z961⟩,⟨Z1235,(R (R Z2538 u81 81) u114 114),Z3957,Z1235⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1562 63),(R Z2933 u185 185),Z4096⟩,⟨(R u79 Z656 79),(R u98 Z1937 98),Z3221,(R u79 Z656 79)⟩,⟨(R u86 Z1057 86),(R u48 Z2235 48),Z3849,(R u86 Z1057 86)⟩,⟨Z1341,(R (R Z2642 u119 119) u123 123),Z4018,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1364 u155 155),Z2653,(R Z4023 u107 107)⟩,⟨(R Z378 u136 136),Z1620,Z2947,Z4101⟩,⟨Z704,Z1961,(R (R Z3227 u125 125) u128 128),Z704⟩,⟨Z1065,Z2265,Z3900,Z1065⟩⟩,⟨⟨(R u65 Z115 65),Z1401,(R Z2726 u181 181),Z4042⟩,⟨(R u65 Z449 65),(R u34 Z1715 34),(R (R Z3016 u90 90) u114 114),(R Z4121 u107 107)⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 Z2029 48),(R u63 Z3268 63),(R (R u79 Z771 79) u95 95)⟩,⟨Z1133,(R u48 Z2330 48),Z3920,Z1133⟩⟩,⟨⟨(R u1 Z206 1),(R Z1471 u157 157),Z2787,Z4061⟩,⟨Z541,(R (R Z1794 u103 103) u107 107),(R Z3093 u188 188),Z4154⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),Z3495,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1190,(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3939,Z1190⟩⟩,⟨⟨Z288,Z1510,(R u63 Z2826 63),(R Z4080 u103 103)⟩,⟨Z616,Z1854,(R u63 Z3136 63),Z616⟩,⟨(R (R Z967 u81 81) u84 84),Z2184,Z3756,(R (R Z967 u81 81) u84 84)⟩,⟨Z1273,(R u34 (R u18 Z2561 18) 34),Z3985,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1370,Z2678,Z4029⟩,⟨Z403,(R Z1631 u160 160),(R (R Z2964 u123 123) u125 125),(R Z4106 u103 103)⟩,⟨Z719,(R (R Z1979 u47 47) u167 167),(R u63 Z3234 63),Z719⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2272 u107 107) u112 112),Z3904,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u65 Z126 65),Z1407,(R (R Z2747 u119 119) u125 125),Z4047⟩,⟨Z486,(R u98 Z1732 98),(R u63 Z3024 63),(R Z4127 u109 109)⟩,⟨Z791,(R (R Z2058 u103 103) u112 112),(R u63 (R u48 Z3272 48) 63),Z791⟩,⟨(R Z1154 u151 151),Z2339,(R Z3925 u96 96),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1481,(R u86 Z2794 86),(R Z4065 u96 96)⟩,⟨(R u79 Z550 79),(R u34 Z1810 34),Z3112,Z4158⟩,⟨Z922,(R u34 Z2137 34),Z3517,Z922⟩,⟨Z1200,Z2488,(R Z3946 u96 96),Z1200⟩⟩,⟨⟨Z310,(R u86 Z1534 86),Z2904,(R Z4084 u109 109)⟩,⟨Z637,(R (R Z1899 u103 103) u109 109),(R u63 Z3140 63),Z637⟩,⟨Z1037,(R (R Z2196 u47 47) u171 171),Z3794,Z1037⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2619 u179 179),(R Z3995 u107 107),(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1390 u95 95) u123 123),(R (R Z2696 u84 84) u114 114),Z4033⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2990,(R Z4111 u103 103)⟩,⟨Z723,Z2011,(R u63 Z3240 63),Z723⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2283,(R Z3908 u109 109),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1430,(R (R Z2752 u119 119) u125 125),Z4051⟩,⟨Z512,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3031 63),(R Z4131 u109 109)⟩,⟨(R u48 Z795 48),Z2070,Z3318,(R u48 Z795 48)⟩,⟨Z1161,Z2374,(R Z3929 u107 107),Z1161⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),(R u63 Z2811 63),(R (R Z4069 u96 96) u109 109)⟩,⟨Z585,(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),Z4162⟩,⟨Z938,(R u98 Z2154 98),Z3633,Z938⟩,⟨Z1218,Z2513,(R Z3951 u109 109),Z1218⟩⟩,⟨⟨Z329,(R (R Z1549 u90 90) u96 96),(R (R Z2910 u119 119) u128 128),Z4093⟩,⟨(R u79 Z647 79),(R u34 Z1917 34),(R Z3200 u190 190),(R u79 Z647 79)⟩,⟨(R u86 Z1051 86),(R u48 Z2229 48),Z3823,(R u86 Z1051 86)⟩,⟨(R u18 Z1297 18),Z2630,Z4013,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1395,Z2720,Z4037⟩,⟨(R u65 Z441 65),(R u98 (R u65 Z1692 65) 98),Z2997,(R Z4116 u107 107)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u48 Z2020 48),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u111 (R u79 Z759 79) 111)⟩,⟨(R u86 Z1126 86),(R (R Z2299 u47 47) u173 173),Z3915,(R u86 Z1126 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1447,(R Z2779 u22 22),(R Z4055 u109 109)⟩,⟨Z528,Z1764,Z3071,Z4147⟩,⟨(R u79 Z805 79),Z2089,Z3428,(R u79 Z805 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u48 Z2448 48),Z3935,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z275,Z1500,(R u63 Z2820 63),(R Z4076 u96 96)⟩,⟨Z612,(R u98 Z1839 98),(R u63 Z3126 63),Z4166⟩,⟨Z962,(R u98 Z2161 98),Z3642,Z962⟩,⟨Z1236,(R (R Z2539 u81 81) u114 114),Z3958,Z1236⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1566 63),(R Z2934 u185 185),Z4097⟩,⟨(R u79 Z658 79),(R u98 Z1942 98),Z3222,(R u79 Z658 79)⟩,⟨(R u86 Z1058 86),(R u48 Z2236 48),Z3866,(R u86 Z1058 86)⟩,⟨Z1343,(R (R Z2645 u119 119) u123 123),(R Z4019 u96 96),Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1366 u155 155),Z2654,(R Z4024 u109 109)⟩,⟨Z386,(R Z1628 u160 160),(R (R Z2959 u123 123) u125 125),Z4102⟩,⟨Z706,Z1962,(R Z3229 u128 128),Z706⟩,⟨Z1069,Z2269,Z3901,Z1069⟩⟩,⟨⟨(R u65 Z117 65),Z1402,Z2732,Z4044⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R (R Z3017 u90 90) u114 114),(R Z4122 u107 107)⟩,⟨Z777,(R u48 Z2031 48),(R u63 Z3269 63),Z777⟩,⟨Z1136,(R u48 Z2331 48),Z3922,Z1136⟩⟩,⟨⟨(R u1 Z207 1),(R Z1473 u157 157),(R u86 Z2788 86),Z4062⟩,⟨(R u79 Z543 79),Z1799,(R Z3094 u188 188),Z4155⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2125 34),Z3496,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1191,(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3943,Z1191⟩⟩,⟨⟨Z300,Z1513,Z2859,(R Z4081 u107 107)⟩,⟨Z617,Z1866,(R u63 Z3137 63),Z617⟩,⟨(R u18 Z974 18),(R (R Z2191 u47 47) u171 171),Z3765,(R u18 Z974 18)⟩,⟨Z1274,Z2594,(R Z3987 u96 96),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1375,Z2679,Z4030⟩,⟨Z404,(R Z1632 u160 160),Z2965,(R Z4108 u103 103)⟩,⟨Z720,(R (R Z1982 u47 47) u167 167),(R u63 Z3236 63),Z720⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2274 u107 107) u112 112),Z3905,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u65 Z127 65),Z1411,(R (R Z2748 u119 119) u125 125),Z4048⟩,⟨Z498,(R u98 Z1735 98),(R u63 Z3025 63),(R Z4128 u109 109)⟩,⟨(R u48 Z792 48),(R (R Z2059 u103 103) u112 112),(R u63 Z3273 63),(R u48 Z792 48)⟩,⟨(R Z1155 u151 151),(R u48 Z2341 48),Z3926,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1490,(R u86 Z2795 86),(R Z4066 u96 96)⟩,⟨(R u79 Z555 79),(R u98 Z1826 98),Z3113,Z4159⟩,⟨Z924,(R u98 Z2145 98),Z3602,Z924⟩,⟨Z1202,Z2499,Z3948,Z1202⟩⟩,⟨⟨Z316,(R u86 Z1535 86),(R (R Z2906 u119 119) u128 128),Z4087⟩,⟨Z638,(R (R Z1900 u103 103) u109 109),Z3177,Z638⟩,⟨Z1038,Z2223,Z3799,Z1038⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2620 u179 179),(R Z3997 u109 109),(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1392 u95 95) u123 123),(R (R Z2697 u84 84) u114 114),Z4034⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z2991,(R Z4112 u103 103)⟩,⟨(R u111 (R u79 Z754 79) 111),(R u48 Z2013 48),(R u63 Z3241 63),(R u111 (R u79 Z754 79) 111)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2294,Z3912,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z141,(R (R (R Z1441 u84 84) u90 90) u96 96),Z2753,Z4052⟩,⟨Z516,Z1746,(R u63 Z3035 63),(R Z4132 u109 109)⟩,⟨(R u48 Z796 48),Z2076,Z3325,(R u48 Z796 48)⟩,⟨Z1167,Z2375,(R Z3930 u109 109),Z1167⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),(R u63 Z2814 63),(R Z4073 u96 96)⟩,⟨Z593,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z4163⟩,⟨Z941,(R u98 Z2157 98),Z3637,Z941⟩,⟨(R u86 Z1224 86),Z2525,Z3955,(R u86 Z1224 86)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1557 63),(R Z2911 u128 128),Z4094⟩,⟨Z650,(R u98 Z1932 98),(R Z3201 u190 190),Z650⟩,⟨(R u86 Z1052 86),(R u48 Z2230 48),Z3847,(R u86 Z1052 86)⟩,⟨(R u18 Z1303 18),Z2636,Z4015,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1397,(R Z2721 u181 181),(R Z4038 u103 103)⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1694 65) 98),Z3003,(R Z4118 u107 107)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2021,(R u63 Z3265 63),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1129,(R (R Z2300 u47 47) u173 173),Z3916,Z1129⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1455,Z2781,Z4057⟩,⟨Z532,Z1765,Z3075,Z4149⟩,⟨(R u79 Z808 79),(R (R Z2111 u107 107) u109 109),Z3488,(R u79 Z808 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u48 Z2453 48),Z3936,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u86 Z276 86),Z1501,(R u63 Z2821 63),(R Z4077 u96 96)⟩,⟨Z613,(R u98 Z1840 98),(R u63 Z3127 63),Z4167⟩,⟨Z963,(R u98 Z2163 98),Z3644,Z963⟩,⟨Z1242,(R u34 (R u18 Z2551 18) 34),Z3959,Z1242⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1568 63),(R Z2935 u185 185),Z4098⟩,⟨(R Z669 u109 109),(R u98 Z1943 98),(R (R Z3224 u125 125) u128 128),(R Z669 u109 109)⟩,⟨(R u86 Z1059 86),(R u48 Z2241 48),Z3868,(R u86 Z1059 86)⟩,⟨Z1355,(R (R Z2646 u119 119) u123 123),Z4020,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1367 u155 155),Z2670,Z4026⟩,⟨Z400,(R Z1629 u160 160),(R (R Z2960 u123 123) u125 125),(R (R Z4103 u103 103) u107 107)⟩,⟨Z713,Z1964,(R u63 Z3232 63),Z713⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2270 u107 107) u112 112),Z3902,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u65 Z118 65),Z1404,Z2733,Z4045⟩,⟨(R u65 Z452 65),(R u98 Z1730 98),(R u63 Z3019 63),(R Z4123 u107 107)⟩,⟨Z789,Z2053,(R u63 (R u48 Z3270 48) 63),Z789⟩,⟨(R Z1151 u151 151),(R u48 Z2332 48),Z3923,(R Z1151 u151 151)⟩⟩,⟨⟨(R u1 Z211 1),Z1478,(R u86 Z2789 86),Z4063⟩,⟨(R u79 Z544 79),(R u34 Z1800 34),(R Z3096 u188 188),Z4156⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u34 Z2131 34),Z3498,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨Z1192,(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3944,Z1192⟩⟩,⟨⟨Z304,Z1516,Z2869,(R Z4082 u107 107)⟩,⟨Z618,Z1867,(R u63 Z3138 63),Z618⟩,⟨(R u18 Z985 18),(R (R Z2193 u47 47) u171 171),Z3773,(R u18 Z985 18)⟩,⟨Z1277,(R Z2615 u179 179),Z3989,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1381,Z2681,Z4031⟩,⟨Z406,Z1659,Z2966,(R Z4109 u103 103)⟩,⟨Z721,(R (R Z1983 u47 47) u167 167),(R u63 Z3237 63),Z721⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2281,(R Z3906 u103 103),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z128 65),Z1412,(R Z2749 u119 119),Z4049⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1736 98),(R u63 Z3029 63),(R Z4129 u109 109)⟩,⟨(R u48 Z793 48),Z2064,(R u63 (R u48 Z3274 48) 63),(R u48 Z793 48)⟩,⟨Z1156,(R u48 Z2343 48),Z3927,Z1156⟩⟩,⟨⟨(R u65 Z232 65),(R Z1494 u95 95),(R u86 Z2799 86),(R (R Z4067 u96 96) u103 103)⟩,⟨Z565,(R u98 Z1827 98),Z3117,Z4160⟩,⟨Z934,(R u98 Z2148 98),Z3613,Z934⟩,⟨(R u86 Z1211 86),Z2511,(R Z3949 u103 103),(R u86 Z1211 86)⟩⟩,⟨⟨Z319,Z1536,(R (R Z2907 u119 119) u128 128),Z4091⟩,⟨(R u79 Z645 79),Z1905,Z3184,(R u79 Z645 79)⟩,⟨Z1039,(R u48 Z2224 48),Z3800,Z1039⟩,⟨(R (R Z1285 u81 81) u90 90),Z2623,Z4007,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),(R (R Z2699 u84 84) u114 114),(R Z4035 u96 96)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1669 1) 34),Z2992,(R Z4113 u103 103)⟩,⟨(R u79 Z755 79),(R u48 Z2016 48),(R u63 Z3243 63),(R u79 Z755 79)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2297 u47 47) u173 173),Z3913,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z172,(R (R (R Z1442 u84 84) u90 90) u96 96),Z2755,(R Z4053 u103 103)⟩,⟨Z521,Z1751,(R u63 Z3036 63),Z4143⟩,⟨(R u48 Z797 48),Z2077,Z3327,(R u48 Z797 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3932,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1498 u125 125),(R u63 Z2815 63),(R Z4074 u96 96)⟩,⟨Z599,(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z4164⟩,⟨Z960,(R u98 Z2158 98),Z3639,Z960⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z2537 u81 81) u114 114),Z3956,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨Z332,(R u63 Z1560 63),Z2912,Z4095⟩,⟨Z652,(R u98 Z1936 98),Z3220,Z652⟩,⟨(R u86 Z1053 86),Z2233,Z3848,(R u86 Z1053 86)⟩,⟨(R u18 Z1306 18),(R (R Z2641 u119 119) u123 123),Z4017,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1399,(R Z2722 u181 181),(R Z4039 u107 107)⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1695 65) 98),(R (R Z3013 u90 90) u114 114),(R Z4119 u107 107)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u48 Z2025 48),(R u63 Z3266 63),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1130,(R (R Z2302 u47 47) u173 173),Z3917,Z1130⟩⟩,⟨⟨Z194,(R Z1469 u157 157),Z2782,Z4059⟩,⟨(R Z534 u15 15),Z1769,Z3081,Z4151⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2112 u107 107) u109 109),Z3489,(R (R Z829 u96 96) u112 112)⟩,⟨Z1182,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3937,Z1182⟩⟩,⟨⟨(R u86 Z281 86),Z1503,(R u63 Z2823 63),(R Z4078 u96 96)⟩,⟨Z614,(R u98 Z1841 98),(R u63 Z3128 63),Z614⟩,⟨(R (R Z964 u81 81) u84 84),Z2172,Z3706,(R (R Z964 u81 81) u84 84)⟩,⟨Z1247,(R u34 (R u18 Z2557 18) 34),Z3960,Z1247⟩⟩,⟨⟨Z353,(R u63 Z1571 63),(R Z2938 u185 185),Z4099⟩,⟨Z671,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z671⟩,⟨Z1063,(R u48 Z2242 48),Z3895,Z1063⟩,⟨Z1356,Z2647,Z4021,Z1356⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
