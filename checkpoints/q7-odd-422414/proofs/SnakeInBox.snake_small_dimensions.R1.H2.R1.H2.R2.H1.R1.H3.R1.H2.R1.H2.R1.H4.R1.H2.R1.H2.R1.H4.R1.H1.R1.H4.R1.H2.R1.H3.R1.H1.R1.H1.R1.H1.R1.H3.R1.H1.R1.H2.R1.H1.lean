import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (lf 58827831877675) (lf 58829174317131) (lf 1612345298024710182)) (node (node (lf 1140973579) (lf 85771570872336) (lf 1140973579) (lf 1140973579)) (lf 92487031319405306755432466) (lf 123709085524113) (lf 16174948529)) (node (node (lf 84626873552489231146975240) (lf 15704809578) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614297269) (lf 66526963769431) (lf 70926889558125)) (node (node (lf 4362346513) (lf 117661569302606) (lf 4362346513) (lf 4362346513)) (lf 11806492703664571351088) (lf 121510733455517) (lf 3195173))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 1053955576194228362) (lf 136905372803241)) (node (node (lf 82209907429036952849072140) (lf 286744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094074931) (lf 120410953392339) (lf 133605898215603)) (node (node (lf 50031738707987) (lf 1425509) (lf 50031738707987) (lf 50031738707987)) (lf 1414163272303001626) (lf 136903762043081) (lf 139104597409980)) (node (node (lf 319523) (lf 128657222615126) (lf 319523) (lf 319523)) (lf 811075) (lf 9298167940976408625308) (lf 3506487))) (node (node (node (lf 92368641532038) (lf 3309933) (lf 92368641532038) (lf 92368641532038)) (lf 11879702699) (lf 14832738445) (lf 130307900334283)) (node (node (lf 14161191059) (lf 16643981336) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 6241853525) (lf 139104933028083)) (node (node (lf 85835946946058649289785356) (lf 126456051843126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723839311931) (lf 120410684874907) (lf 3195139)) (node (node (lf 1876141) (lf 126458870415456) (lf 1876141) (lf 1876141)) (lf 56630151012359) (lf 106390194929471084095537184) (lf 3260741))) (node (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (lf 132504104607917) (lf 53331750412365) (lf 8855504637150434525356)) (node (node (lf 5838675991) (lf 138548935098396) (lf 5838675991) (lf 5838675991)) (lf 35737953558581) (lf 12617996333166656897094) (lf 70926621024345)) (node (node (lf 2214780943) (lf 136351925076026) (lf 2214780943) (lf 2214780943)) (lf 139100906021045) (lf 68725718605853) (lf 3211543)) (node (node (lf 3288670247) (lf 128658296356966) (lf 3288670247) (lf 3288670247)) (lf 5973352521) (lf 1053968771944571042) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 58829979607051) (lf 15504007367)) (node (node (lf 5301739535) (lf 102264245534736) (lf 5301739535) (lf 5301739535)) (lf 102816485367955) (lf 8855378520966094717072) (lf 1085497268139327664)) (node (node (lf 84628054252200188107194376) (lf 16643981347) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184565) (lf 66526426882073) (lf 68727329366109)) (node (node (lf 35736342732825) (lf 15369617486) (lf 35736342732825) (lf 35736342732825)) (lf 106115557171377) (lf 139103322218709) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 7315497035) (lf 9150634525732254580904)) (node (node (lf 7674638256168252850316) (lf 12482723864) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825639445) (lf 120410953375891) (lf 1099011914909499570)) (node (node (lf 102814874558603) (lf 1966254) (lf 102814874558603) (lf 102814874558603)) (lf 103916399648923) (lf 1117012018962530504) (lf 1139544861982818492)) (node (node (lf 1368227) (lf 138552827412566) (lf 1368227) (lf 1368227)) (lf 1745097) (lf 6376087639) (lf 3506491))) (node (node (node (lf 2885804043) (lf 3391859) (lf 2885804043) (lf 2885804043)) (lf 11745419407) (lf 44535523106831) (lf 1941613)) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (lf 1396146124410372118) (lf 102762974726248130400632852) (lf 139104664576181)) (node (node (lf 103914654638235) (lf 136351656640566) (lf 103914654638235) (lf 103914654638235)) (lf 35738221977629) (lf 120960977551514) (lf 3293443)) (node (node (lf 56628540153895) (lf 136354475212896) (lf 56628540153895) (lf 56628540153895)) (lf 118211393167559) (lf 123709890961569) (lf 3342663))) (node (node (node (lf 15944059559947) (lf 3391869) (lf 15944059559947) (lf 15944059559947)) (lf 132503030800529) (lf 53331750412305) (lf 1974447)) (node (node (lf 3691175943) (lf 12215148598) (lf 3691175943) (lf 3691175943)) (lf 66524816023607) (lf 119311441748167) (lf 13872528070710125068344)) (node (node (lf 1288081172622163990) (lf 119859653066816) (lf 1288081172622163990) (lf 1288081172622163990)) (lf 106115557138589) (lf 53332555702301) (lf 3522841)) (node (node (lf 3288670217) (lf 138553901154406) (lf 3288670217) (lf 3288670217)) (lf 14564270279) (lf 893029) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (lf 102816082649227) (lf 120410416455883) (lf 66527500755017)) (node (node (lf 96216999387275) (lf 9664503824) (lf 96216999387275) (lf 96216999387275)) (lf 133602945163411) (lf 63228026200147) (lf 63228563054643)) (node (node (lf 3959660571) (lf 12215238710) (lf 3959660571) (lf 3959660571)) (lf 1116994424628740264) (lf 66526963769417) (lf 14020102025498824769596)) (node (node (lf 53330676293657) (lf 133054732320846) (lf 53330676293657) (lf 53330676293657)) (lf 106115490054320) (lf 139103322218653) (lf 3178801))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 7315628109) (lf 58830516477995)) (node (node (lf 1812111379) (lf 14630469656) (lf 1812111379) (lf 1812111379)) (lf 12416622771) (lf 981902380739747986) (lf 66528306159701)) (node (node (lf 120409073868939) (lf 102266795671606) (lf 120409073868939) (lf 120409073868939)) (lf 103366643826858) (lf 51133398278171) (lf 8658067553)) (node (node (lf 10773348927599370633250) (lf 126458467762266) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1876181) (lf 778327) (lf 3375425))) (node (node (node (lf 5033517067) (lf 3539315) (lf 5033517067) (lf 5033517067)) (lf 1369121227708629008) (lf 12322848423588720590862) (lf 13429788191944442740780)) (node (node (lf 29139004497941) (lf 119857237147676) (lf 29139004497941) (lf 29139004497941)) (lf 100617327796375) (lf 14832836821) (lf 9298276040563618513108)) (node (node (lf 6936696433977169445004) (lf 119859250413626) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311901) (lf 53332555817045) (lf 3482023)) (node (node (lf 127005875314855) (lf 1966181) (lf 127005875314855) (lf 127005875314855)) (lf 118211393151111) (lf 123709823844512) (lf 3293515))) (node (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (lf 32439284441139) (lf 12396644407632368042000) (lf 1892559)) (node (node (lf 118209782145171) (lf 13825064995) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 972895731106496662) (lf 136905641238713)) (node (node (lf 1318945) (lf 126456722931776) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 105180088500219139439820828) (lf 3522845)) (node (node (lf 12416524455) (lf 16242311282) (lf 12416524455) (lf 12416524455)) (lf 15638077641) (lf 1941733) (lf 3359063)))) (node (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 120410416439435) (lf 136905372803303)) (node (node (lf 927837190414786694) (lf 133050571571216) (lf 927837190414786694) (lf 927837190414786694)) (lf 8929043885775664726162) (lf 63228026183699) (lf 1666395090623021106)) (node (node (lf 6107127827) (lf 13825851470) (lf 6107127827) (lf 6107127827)) (lf 33539064487979) (lf 123709622509781) (lf 139104664527037)) (node (node (lf 123708011454609) (lf 123159664394326) (lf 123708011454609) (lf 123708011454609)) (lf 869298094524989600) (lf 8265136760400524181660) (lf 3309875))) (node (node (node (lf 40133852274697) (lf 3539307) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 14832771277) (lf 1630361895557480490)) (node (node (lf 5570224147) (lf 15435874328) (lf 5570224147) (lf 5570224147)) (lf 16443187381) (lf 5973385299) (lf 68727597867061)) (node (node (lf 981886983818403978) (lf 119858981978166) (lf 981886983818403978) (lf 981886983818403978)) (lf 1548349) (lf 12765570287955624935450) (lf 8657838145)) (node (node (lf 1417385) (lf 136354072559706) (lf 1417385) (lf 1417385)) (lf 56630151028807) (lf 53332555800609) (lf 3547567))) (node (node (node (lf 11476770955) (lf 3342709) (lf 11476770955) (lf 11476770955)) (lf 97318524493969) (lf 14027448519) (lf 139104396091597)) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 14832803989) (lf 9298276040562678857908)) (node (node (lf 8117414155484147122316) (lf 126456320278586) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187765) (lf 68725718605909) (lf 3424519)) (node (node (lf 6715398561535624495238) (lf 16643981413) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1646665) (lf 63229100089443) (lf 3457359))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 63225878470707) (lf 123709085573265) (lf 16175177961)) (node (node (lf 117659959222418) (lf 14631067738) (lf 117659959222418) (lf 117659959222418)) (lf 66524816023577) (lf 53332287348821) (lf 136905574121656)) (node (node (lf 6509830173) (lf 136352327729216) (lf 6509830173) (lf 6509830173)) (lf 9298010295745849426076) (lf 123709890977997) (lf 3473695)) (node (node (lf 12416524425) (lf 138554706460786) (lf 12416524425) (lf 12416524425)) (lf 15638012041) (lf 56631493189671) (lf 3490135))))) (node (node (node (node (node (lf 155659) (lf 3440987) (lf 155659) (lf 155659)) (lf 58827831861259) (lf 58829979639883) (lf 15638257891)) (node (node (lf 43431850270731) (lf 10939924496) (lf 43431850270731) (lf 43431850270731)) (lf 102816619602099) (lf 132505178546321) (lf 132507057856721)) (node (node (lf 84628054144109948558278664) (lf 1966115) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288719529) (lf 53332287348761) (lf 70926889558077)) (node (node (lf 6509830161) (lf 119860592590926) (lf 6509830161) (lf 6509830161)) (lf 11806492703664571351072) (lf 139103053766861) (lf 3227941))) (node (node (node (lf 79187223900077411688054791) (lf 3342691) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094042157) (lf 1679437) (lf 136904835670185)) (node (node (lf 82209907429036952849072136) (lf 1335320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3557187605) (lf 133605092925651) (lf 134156727894226)) (node (node (lf 85232590957988797898440714) (lf 1876142) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272302936090) (lf 136904298930389) (lf 139104597278908)) (node (node (lf 352291) (lf 16107880534) (lf 352291) (lf 352291)) (lf 696393) (lf 6510338139) (lf 3522871))) (node (node (node (lf 109962438189190) (lf 3342701) (lf 109962438189190) (lf 109962438189190)) (lf 11879702695) (lf 1695823) (lf 130307900137643)) (node (node (lf 10403111059) (lf 16912449560) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 7852466261) (lf 136905641320661)) (node (node (lf 85837127537679366701088780) (lf 128655075131446) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33539064504349) (lf 120960977617098) (lf 3227907)) (node (node (lf 1876149) (lf 128657893703776) (lf 1876149) (lf 1876149)) (lf 56630687883271) (lf 106390194929471084095471648) (lf 3293509))) (node (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 44535523155985) (lf 1974507)) (node (node (lf 47832447000599) (lf 1425443) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 12617996333166656897046) (lf 70926621024313)) (node (node (lf 1812127759) (lf 138550948364346) (lf 1812127759) (lf 1812127759)) (lf 103916399599773) (lf 68725987057749) (lf 3375385)) (node (node (lf 3825541159) (lf 16108011622) (lf 3825541159) (lf 3825541159)) (lf 7047094345) (lf 1089999767986790562) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 99739700883462732043010058) (lf 15504007335)) (node (node (lf 5301723147) (lf 105562780467216) (lf 5301723147) (lf 5301723147)) (lf 133603213615283) (lf 1728595) (lf 1990771)) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 66526963769429) (lf 68727329366077)) (node (node (lf 53328528777241) (lf 126457662455886) (lf 53328528777241) (lf 53328528777241)) (lf 106115557171361) (lf 123709890928797) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 6241787981) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 12885426200) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 133605092909203) (lf 133605831098546)) (node (node (lf 120407060603019) (lf 16241770610) (lf 120407060603019) (lf 120407060603019)) (lf 103916399583387) (lf 1117015867454554312) (lf 1056863)) (node (node (lf 1400995) (lf 123159932829786) (lf 1400995) (lf 1400995)) (lf 1876169) (lf 6376087631) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3424627) (lf 5033287691) (lf 5033287691)) (lf 792729753094504590) (lf 43435743043599) (lf 68726792478797)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (lf 101717107957927) (lf 14564368595) (lf 139104933028053)) (node (node (lf 121506840682651) (lf 138550679928886) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311925) (lf 990912328639266970) (lf 3326211)) (node (node (lf 56628540137479) (lf 138553498501216) (lf 56628540137479) (lf 56628540137479)) (lf 127008023060679) (lf 123709890896033) (lf 3162443))) (node (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 53331750363153) (lf 1925351)) (node (node (lf 5838659591) (lf 12482723875) (lf 5838659591) (lf 5838659591)) (lf 31339772715033) (lf 119311441748119) (lf 13872496542763149099064)) (node (node (lf 1288081172622163982) (lf 123158187999296) (lf 1288081172622163982) (lf 1288081172622163982)) (lf 139101174472885) (lf 68725987057693) (lf 3244315)) (node (node (lf 7046832169) (lf 16108044394) (lf 7046832169) (lf 7046832169)) (lf 15638012103) (lf 958565) (lf 3277139)))) (node (node (node (node (lf 89070240874630) (lf 3408225) (lf 89070240874630) (lf 89070240874630)) (lf 129205167055019) (lf 129207314784459) (lf 66527500754985)) (node (node (lf 96216999387271) (lf 15369109520) (lf 96216999387271) (lf 96216999387271)) (lf 133603213598867) (lf 63228026216531) (lf 1666395641519816786)) (node (node (lf 6107144219) (lf 12483674170) (lf 6107144219) (lf 6107144219)) (lf 1116998273120780456) (lf 53332287234073) (lf 14020102025498287898684)) (node (node (lf 106113677893777) (lf 136353267253326) (lf 106113677893777) (lf 106113677893777)) (lf 106115490054304) (lf 139103053717661) (lf 3211569))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 14027432139) (lf 1630362445917470794)) (node (node (lf 3422724115) (lf 15033171992) (lf 3422724115) (lf 3422724115)) (lf 12685058227) (lf 1089988771796639890) (lf 66528306159669)) (node (node (lf 837755303000948874) (lf 105565330604086) (lf 837755303000948874) (lf 837755303000948874)) (lf 103366643826842) (lf 50033349713947) (lf 8658067521)) (node (node (lf 1384611) (lf 128657491050586) (lf 1384611) (lf 1384611)) (lf 125358554317000) (lf 778319) (lf 3408193))) (node (node (node (lf 80396297311661228071944203) (lf 3178869) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 106114751783085) (lf 12322848423038629232654) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 16443449557) (lf 9298276040563618513076)) (node (node (lf 8117288054694580748428) (lf 123157785346106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 53332555817037) (lf 3514795)) (node (node (lf 100617059360903) (lf 1966309) (lf 100617059360903) (lf 100617059360903)) (lf 127008023044231) (lf 123709823778976) (lf 3359055))) (node (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 123709085573325) (lf 1892527)) (node (node (lf 118209782145159) (lf 13825761358) (lf 118209782145159) (lf 118209782145159)) (lf 66524816023605) (lf 118761685827734) (lf 136905641107641)) (node (node (lf 2214830105) (lf 128655746220096) (lf 2214830105) (lf 2214830105)) (lf 139100905971869) (lf 105181121517887267174711324) (lf 3359007)) (node (node (lf 15637749927) (lf 16644964472) (lf 15637749927) (lf 15637749927)) (lf 14027399305) (lf 2007269) (lf 3408215)))) (node (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 129207314768011) (lf 136904835915977)) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (lf 8929061900174174208146) (lf 102157552558725185994768402) (lf 134706483716307)) (node (node (lf 3959644171) (lf 14362722390) (lf 3959644171) (lf 3959644171)) (lf 33539064487963) (lf 136903762043093) (lf 139104664395965)) (node (node (lf 105563922071696) (lf 14362124374) (lf 105563922071696) (lf 105563922071696)) (lf 581699) (lf 9298167940976811344028) (lf 3326259))) (node (node (node (lf 92918464454791) (lf 3178861) (lf 92918464454791) (lf 92918464454791)) (lf 15906349229) (lf 15906513101) (lf 15906726115)) (node (node (lf 3422773267) (lf 15704342552) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 6241820755) (lf 112434528969722038816768052)) (node (node (lf 981886983751221386) (lf 123157516910646) (lf 981886983751221386) (lf 981886983751221386)) (lf 35738222026805) (lf 12765570287405265141786) (lf 14167680481138641207360)) (node (node (lf 1482921) (lf 138553095848026) (lf 1482921) (lf 1482921)) (lf 56630687899719) (lf 53332555735073) (lf 3178821))) (node (node (node (lf 10403045515) (lf 3252619) (lf 10403045515) (lf 10403045515)) (lf 106114751783057) (lf 13893198023) (lf 139104396091565)) (node (node (lf 1677910035) (lf 16107405340) (lf 1677910035) (lf 1677910035)) (lf 101167352037526) (lf 1761367) (lf 2039929)) (node (node (lf 8117414157133615890572) (lf 128655343566906) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187757) (lf 51133398294557) (lf 3391755)) (node (node (lf 8486285992611741450374) (lf 16644874360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5436416071) (lf 106994141352965631956762658) (lf 3490127))) (node (node (node (lf 918828891648401546) (lf 3277185) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225610002451) (lf 132506252353741) (lf 16175177937)) (node (node (lf 117659959222406) (lf 15033172003) (lf 117659959222406) (lf 117659959222406)) (lf 66524279021593) (lf 66526426882133) (lf 136905573990584)) (node (node (lf 2214797329) (lf 138551351017536) (lf 2214797329) (lf 2214797329)) (lf 9298023808193998979228) (lf 139103322218715) (lf 3490079)) (node (node (lf 15637881001) (lf 138555109113976) (lf 15637881001) (lf 15637881001)) (lf 8560262142083443769480) (lf 1612345848116297798) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473755) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10994520700901422022666) (lf 50033081278475) (lf 128108608643271)) (node (node (lf 1140973575) (lf 11678122000) (lf 1140973575) (lf 1140973575)) (lf 100617462112403) (lf 132506252353681) (lf 132507057856689)) (node (node (lf 84628054252200188107210772) (lf 1966243) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184567) (lf 66526426882121) (lf 70926889492573)) (node (node (lf 6510092321) (lf 123159127523406) (lf 6510092321) (lf 6510092321)) (lf 11806492703664571285536) (lf 121510733389981) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (lf 3288702989) (lf 5436448843) (lf 9150666052579048063144)) (node (node (lf 6493974569610265067656) (lf 1425432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852171315) (lf 133605361361107) (lf 134156727894194)) (node (node (lf 102814874558611) (lf 15436464230) (lf 102814874558611) (lf 102814874558611)) (lf 1414162721943142426) (lf 136904298930377) (lf 139104060407996)) (node (node (lf 417827) (lf 133055269191766) (lf 417827) (lf 417827)) (lf 11953940565911115726914) (lf 6510338127) (lf 3211577))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (lf 11745452199) (lf 44535523139655) (lf 15772442795)) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 5973385237) (lf 136905641320629)) (node (node (lf 85837127663781805736280084) (lf 16107618358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064438813) (lf 990912328639266970) (lf 3260675)) (node (node (lf 1026919682631073954) (lf 16107962464) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 98530627489893313900199942) (lf 106390194929471083827036192) (lf 3342661))) (node (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (lf 106114751733905) (lf 53331750412361) (lf 1974503)) (node (node (lf 3691175955) (lf 1425571) (lf 3691175955) (lf 3691175955)) (lf 35737953558569) (lf 12617996333166656798742) (lf 13872528070710125199448)) (node (node (lf 1288047087359016974) (lf 113262583201856) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 139100906021037) (lf 53332555767837) (lf 3424537)) (node (node (lf 7046766631) (lf 133056342933606) (lf 7046766631) (lf 7046766631)) (lf 5436416009) (lf 827491) (lf 3293521)))) (node (node (node (node (lf 1204363) (lf 3244381) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 99740291179273090748661770) (lf 1044962122311188646)) (node (node (lf 5301723143) (lf 119856431841296) (lf 5301723143) (lf 5301723143)) (lf 102816619585683) (lf 50033618231379) (lf 64329148555347)) (node (node (lf 1946378259) (lf 16912449571) (lf 1946378259) (lf 1946378259)) (lf 864792845495992488) (lf 53332287332377) (lf 14020102025498824900700)) (node (node (lf 53330676293661) (lf 128656685744206) (lf 53330676293661) (lf 53330676293661)) (lf 106115557105825) (lf 139103322218701) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 7315529805) (lf 59930565173323)) (node (node (lf 7674638256168252833928) (lf 13825064984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074901) (lf 133605361344659) (lf 2007157)) (node (node (lf 120409073885339) (lf 16644423800) (lf 120409073885339) (lf 120409073885339)) (lf 102816351084699) (lf 1794139) (lf 25636634718)) (node (node (lf 1466531) (lf 14630559834) (lf 1466531) (lf 1466531)) (lf 1745101) (lf 778331) (lf 3178813))) (node (node (node (lf 2885902347) (lf 3473779) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 12322848423588720623686) (lf 68726792478765)) (node (node (lf 14161436819) (lf 105563585773596) (lf 14161436819) (lf 14161436819)) (lf 101717107957911) (lf 14832804051) (lf 139104933028021)) (node (node (lf 121508719730843) (lf 105565599039546) (lf 121508719730843) (lf 121508719730843)) (lf 35738221912093) (lf 120410617757850) (lf 3350935)) (node (node (lf 10846928731713944436742) (lf 15704342629) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 118210990497927) (lf 123709622460577) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (lf 8855234388183685070992) (lf 12396644407632502292552) (lf 1925327)) (node (node (lf 5838921751) (lf 12483584058) (lf 5838921751) (lf 5838921751)) (lf 66524279136297) (lf 118761685926086) (lf 13872528070709319761976)) (node (node (lf 1288081172622131214) (lf 12885729344) (lf 1288081172622131214) (lf 1288081172622131214)) (lf 106115557073053) (lf 68725718556701) (lf 3391773)) (node (node (lf 7046897705) (lf 136355146301546) (lf 7046897705) (lf 7046897705)) (lf 13490512009) (lf 1876195) (lf 3342675)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 120410282221707) (lf 13282128667113555558440)) (node (node (lf 927820697673220230) (lf 128652524994576) (lf 927820697673220230) (lf 927820697673220230)) (lf 6863008549520194945170) (lf 50033618214931) (lf 1666395641519816754)) (node (node (lf 50031738724379) (lf 12886327360) (lf 50031738724379) (lf 50031738724379)) (lf 1116998273120764072) (lf 66526963769369) (lf 14020088509751603462204)) (node (node (lf 123705863938193) (lf 138552290541646) (lf 123705863938193) (lf 123705863938193)) (lf 106115489988768) (lf 139103053652125) (lf 3162419))) (node (node (node (lf 13745036271623) (lf 3391851) (lf 13745036271623) (lf 13745036271623)) (lf 11879686285) (lf 14832738507) (lf 1630362445917470762)) (node (node (lf 5570207763) (lf 827416) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 1089990970819895442) (lf 68727329415253)) (node (node (lf 981870491076804746) (lf 113261912113206) (lf 981870491076804746) (lf 981870491076804746)) (lf 103366643761306) (lf 12765570287955625001034) (lf 8658034785)) (node (node (lf 1417379) (lf 16107913306) (lf 1417379) (lf 1417379)) (lf 1630279) (lf 1843297) (lf 3506497))) (node (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (lf 97318524526737) (lf 114912858300615) (lf 139104127639757)) (node (node (lf 117108525670547) (lf 15369207836) (lf 117108525670547) (lf 117108525670547)) (lf 101167352135846) (lf 14564368533) (lf 9150688575524852891828)) (node (node (lf 8117414157133615939732) (lf 12483076154) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570745373) (lf 68725987057755) (lf 3547567)) (node (node (lf 127005875364007) (lf 16241279077) (lf 127005875364007) (lf 127005875364007)) (lf 1035945575865450695) (lf 123709555343520) (lf 3408207))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 63225878454323) (lf 123709085573321) (lf 1695919)) (node (node (lf 100065692762246) (lf 14362632278) (lf 100065692762246) (lf 100065692762246)) (lf 66524279119897) (lf 118211594469526) (lf 136904835801273)) (node (node (lf 2214830097) (lf 16107700288) (lf 2214830097) (lf 2214830097)) (lf 139100905906333) (lf 105181121531399715324264476) (lf 3408159)) (node (node (lf 12416589993) (lf 16913399932) (lf 12416589993) (lf 12416589993)) (lf 15638143177) (lf 1892455) (lf 3424599)))) (node (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (lf 3288703019) (lf 1053962173398221003) (lf 136904835915945)) (node (node (lf 44531361882121) (lf 138548129792016) (lf 44531361882121) (lf 44531361882121)) (lf 1482805) (lf 102158438002440724053245970) (lf 134706483716275)) (node (node (lf 6107127819) (lf 14631157850) (lf 6107127819) (lf 6107127819)) (lf 32439015923739) (lf 123709622509769) (lf 139104127525053)) (node (node (lf 123156108116112) (lf 15369683030) (lf 123156108116112) (lf 123156108116112)) (lf 614467) (lf 9298167940976811278492) (lf 3408183))) (node (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (lf 15906218125) (lf 14027432077) (lf 15906726091)) (node (node (lf 5570256915) (lf 1966104) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 7852433491) (lf 112434676543674628493180980)) (node (node (lf 1286173) (lf 12214640694) (lf 1286173) (lf 1286173)) (lf 35738222026797) (lf 121510733439179) (lf 3162371)) (node (node (lf 1876137) (lf 15033213024) (lf 1876137) (lf 1876137)) (lf 56630687948871) (lf 106390194929471084095537232) (lf 3195205))) (node (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (lf 132504104607919) (lf 936862535504150670) (lf 139104127393965)) (node (node (lf 1677910023) (lf 133051376877596) (lf 1677910023) (lf 1677910023)) (lf 100617260679318) (lf 48934106587207) (lf 70926621122665)) (node (node (lf 2214813719) (lf 16107651130) (lf 2214813719) (lf 2214813719)) (lf 106115557187741) (lf 68725718605901) (lf 3244303)) (node (node (lf 8486322021408760414342) (lf 16912449637) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5973286983) (lf 106994141370980030466244642) (lf 3539279))) (node (node (node (lf 918828892453707914) (lf 3309953) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878437907) (lf 123709085556881) (lf 16175145169)) (node (node (lf 48929945329673) (lf 15435874339) (lf 48929945329673) (lf 48929945329673)) (lf 94300641405253634983526424) (lf 48934106603545) (lf 136904768684216)) (node (node (lf 4362346521) (lf 14630469699) (lf 4362346521) (lf 4362346521)) (lf 1581121) (lf 123709890977949) (lf 3522847)) (node (lf 15637749897) (lf 1663051) (lf 1612345848116297766) (lf 3277145))))) (node (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (lf 10994736873683535806474) (lf 58829174300683) (lf 128108608643239)) (node (node (lf 43431850270727) (lf 100065222246416) (lf 43431850270727) (lf 43431850270727)) (lf 133602945179827) (lf 8855446076609906966728) (lf 132507057660081)) (node (node (lf 84628054252200188107210760) (lf 16241680498) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297257) (lf 48934106505241) (lf 70926889361469)) (node (node (lf 18143888220177) (lf 13825253454) (lf 18143888220177) (lf 18143888220177)) (lf 11806492703664302850080) (lf 139103053766813) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3424615) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 6241755211) (lf 8855486620552901755048)) (node (node (lf 7674638247921714299016) (lf 12214255640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 133605361377491) (lf 134156727763122)) (node (node (lf 120407060603027) (lf 15704899690) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 1008925627905638600) (lf 1139544861982818492)) (node (node (lf 811043) (lf 136353804124246) (lf 811043) (lf 811043)) (lf 1679561) (lf 794719) (lf 3391803))) (node (node (node (lf 1812062219) (lf 3482023) (lf 1812062219) (lf 1812062219)) (lf 11745452175) (lf 44535523139599) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 11678220316) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 7852499029) (lf 139104664576213)) (node (node (lf 85837127663781805736280076) (lf 133053121708086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570860061) (lf 120960977617050) (lf 3285391)) (node (node (lf 1368103) (lf 133055940280416) (lf 1368103) (lf 1368103)) (lf 98531217821732469624815622) (lf 123709890961617) (lf 3211591))) (node (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607913) (lf 44535523123217) (lf 1974479)) (node (node (lf 5838659603) (lf 12214255651) (lf 5838659603) (lf 5838659603)) (lf 35737953558553) (lf 12617996332616565440534) (lf 13872528070710125199416)) (node (node (lf 10551960966120767406094) (lf 117660629778496) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 139100906021021) (lf 68725987057741) (lf 3490073)) (node (node (lf 3825606697) (lf 136354877866086) (lf 3825606697) (lf 3825606697)) (lf 14027399367) (lf 860261) (lf 3162451)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 99740291233316286277107722) (lf 1908841)) (node (node (lf 9961593089371192508422) (lf 123154966773776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 133603213631667) (lf 63227757764691) (lf 64329148424243)) (node (node (lf 1946378251) (lf 16912769148) (lf 1946378251) (lf 1946378251)) (lf 1116998273120780468) (lf 66526426865689) (lf 14020102025498824900668)) (node (node (lf 53328528744465) (lf 16107814990) (lf 53328528744465) (lf 53328528744465)) (lf 106115288670369) (lf 123709890863261) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3228009) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 5436448781) (lf 59930564976683)) (node (node (lf 1204243) (lf 14362001432) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 1089990970954121427) (lf 68727597867123)) (node (node (lf 120409073868947) (lf 16912859260) (lf 120409073868947) (lf 120409073868947)) (lf 846779546229620890) (lf 51133398278219) (lf 8658067577)) (node (node (lf 1859747) (lf 15369715802) (lf 1859747) (lf 1859747)) (lf 1876173) (lf 6376054863) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3506547) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 12322848423588720623630) (lf 13429720636300764741676)) (node (node (lf 15944596496403) (lf 113260167282716) (lf 15944596496403) (lf 15944596496403)) (lf 101717107859607) (lf 16443416787) (lf 139104664330421)) (node (node (lf 121508719763613) (lf 113262180548666) (lf 121508719763613) (lf 121508719763613)) (lf 68723839311917) (lf 1810525) (lf 3449251)) (node (node (lf 100617059377319) (lf 15705350250) (lf 100617059377319) (lf 100617059377319)) (lf 127008023109831) (lf 123709823844560) (lf 3244363))) (node (node (node (lf 86321394720907) (lf 3383707) (lf 86321394720907) (lf 86321394720907)) (lf 1466419) (lf 12396576851988690042896) (lf 1925295)) (node (node (lf 84023517546404981246148614) (lf 12885426211) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136281) (lf 118761685926038) (lf 136905641238745)) (node (node (lf 1288081172219478030) (lf 15369502784) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 139101174472877) (lf 68725718491165) (lf 3490077)) (node (node (lf 11879653543) (lf 138554169589866) (lf 11879653543) (lf 11879653543)) (lf 14564335817) (lf 1908965) (lf 3539285)))) (node (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 129207314800843) (lf 13282196222757233557544)) (node (node (lf 927837190414786698) (lf 16107307024) (lf 927837190414786698) (lf 927837190414786698)) (lf 8929061901273753084066) (lf 63227757748243) (lf 1666395641519685682)) (node (node (lf 3959644179) (lf 1425475) (lf 3959644179) (lf 3959644179)) (lf 1531963) (lf 103972048137830297584173128) (lf 139104664527069)) (node (node (lf 123708011454621) (lf 119861129461846) (lf 123708011454621) (lf 123708011454621)) (lf 106115221553312) (lf 9298167940976811344076) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3457387) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 15906480331) (lf 1630362445917274154)) (node (node (lf 3422740499) (lf 1875992) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 1744981) (lf 68727597867093)) (node (node (lf 981886983818403986) (lf 117659958689846) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816283967642) (lf 12765570287955625000986) (lf 8658034753)) (node (node (lf 1482915) (lf 133055537627226) (lf 1482915) (lf 1482915)) (lf 47834058006599) (lf 53332555800657) (lf 3522881))) (node (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (lf 106114751783081) (lf 14027448523) (lf 139104127639725)) (node (node (lf 116560313360530) (lf 126454307012636) (lf 116560313360530) (lf 116560313360530)) (lf 101167352135830) (lf 16443482325) (lf 9298262528114529304756)) (node (node (lf 8117414157133615939724) (lf 15369453626) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 95509714830349899516968988) (lf 53332555816989) (lf 3383707)) (node (node (lf 127005875298439) (lf 16242221170) (lf 127005875298439) (lf 127005875298439)) (lf 1035941177416278150) (lf 1013430876934635680) (lf 3440975))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 32439284424723) (lf 132506252353743) (lf 1080992568866095278)) (node (node (lf 117657878806662) (lf 14630469667) (lf 117657878806662) (lf 117657878806662)) (lf 66524816023593) (lf 1777753) (lf 136905574121688)) (node (node (lf 4362346525) (lf 133053792796736) (lf 4362346525) (lf 4362346525)) (lf 7084401006900703232156) (lf 123709890978005) (lf 3440927)) (node (node (lf 15637815465) (lf 136355683172466) (lf 15637815465) (lf 15637815465)) (lf 14564270217) (lf 57731273482311) (lf 3473751)))) (node (node (node (node (lf 2617434119) (lf 3260771) (lf 2617434119) (lf 2617434119)) (lf 4094009387) (lf 981897982156300426) (lf 136905372803273)) (node (node (lf 82208726765350394861289480) (lf 10469212184) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3825639475) (lf 102158438020455122562727954) (lf 134706483585203)) (node (node (lf 6107389979) (lf 15033811040) (lf 6107389979) (lf 6107389979)) (lf 1414163272303001642) (lf 136904298930391) (lf 139104597410012)) (node (node (lf 123158188531868) (lf 126458199326806) (lf 123158188531868) (lf 123158188531868)) (lf 680003) (lf 9298154428528259072156) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3260781) (lf 110512261177481) (lf 110512261177481)) (lf 97318524510375) (lf 15906611405) (lf 15906726059)) (node (node (lf 5570453523) (lf 16241279000) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 5704933397) (lf 112434676557187076642734132)) (node (node (lf 51131384569877) (lf 15369420854) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 121510733439131) (lf 3187075)) (node (node (lf 1482925) (lf 15369764960) (lf 1482925) (lf 1482925)) (lf 47834057990151) (lf 106389051217826615441096736) (lf 3227973))) (node (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (lf 106114751766673) (lf 1712209) (lf 9298240007368016167116)) (node (node (lf 3691192343) (lf 136349911810076) (lf 3691192343) (lf 3691192343)) (lf 1515577) (lf 48934106587159) (lf 66528305946681)) (node (node (lf 2214813711) (lf 133053390143546) (lf 2214813711) (lf 2214813711)) (lf 139101174472891) (lf 51133398229021) (lf 3457297)) (node (node (lf 1384489) (lf 16913309820) (lf 1384489) (lf 1384489)) (lf 7047028807) (lf 133606435250403) (lf 3178833))) (node (node (node (lf 1171471) (lf 9663873040) (lf 1171471) (lf 1171471)) (lf 92487031301390908245950482) (lf 132506252353737) (lf 16175145137)) (node (node (lf 48932092846101) (lf 15704342563) (lf 48932092846101) (lf 48932092846101)) (lf 106115288719541) (lf 53332287348809) (lf 2072701)) (node (node (lf 6509830169) (lf 1966147) (lf 6509830169) (lf 6509830169)) (lf 35738222010401) (lf 139103053766869) (lf 3178789)) (node (lf 1400875) (lf 50033081294923) (lf 1612345848116068390) (lf 3359067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca4fec4a709d9 0x21bc3b949ff87de 0x5a4500c7b10ee7 0x281643787b09407) (w 0x281e4e285151179 0x1d543db4a0993e6 0x282e08583328f6f 0x254a506c86110bd)) (q (w 0x218440a4a0f823e 0x1ba42e2881590be 0x28462d385c490bf 0x47c4ac4a13830a) (w 0x1dcc4084a159362 0x1d5c436872c942f 0x2866437886c8eaf 0x171450dc72d1022))) (q (q (w 0x1f0c4078786943b 0x28861d28a1f8362 0x18043a8c7511051 0x288e0f882d69053) (w 0x150a50cca1910b9 0xb7c16b4417882e 0x289e21989fe944b 0x236a514c7550ef9)) (q (w 0x1cb2515c9b50aae 0x1d5443c4a2d90ee 0x236a3bec77d0e5a 0x36416b4a2f867e) (w 0x28ce08f816a9463 0xa4c0094a35830a 0x218c3ca4a37835a 0x1e560d8827f0efe)))) (q (q (q (w 0x13ca51cc2b90db1 0x282a51dc3e707de 0x37c0b64a3d8672 0xac414a4a3f82fe) (w 0x8b411887209483 0x174c2658a269487 0x29162a485470ba2 0xe94406885b0f7d)) (q (w 0x1a9a2b8c571148f 0x21ac4094a498d82 0xd9c1994a4b90d2 0x205e40c8816949b) (w 0x21d4527c8470fb1 0x294e23f85d494a3 0x1e7a3edc8190fb5 0x285c2e1474f8e9e))) (q (q (w 0x21a443587b28f3f 0x1ffe43787fe94ab 0x21ac3d34a579022 0x254a52cc7750f4f) (w 0x272a52dc94d0e72 0x1ce44b44a5d8e66 0x23e40094a5f9356 0x29863ff886691f3)) (q (w 0x4a487c90f0025 0x8cc1bc48ed91da 0x1cb2531c393072e 0x16241d9487390e6) (w 0x8dc1ca4a658b1a 0x1522533c36f0e4a 0x2912534c5830822 0xddc3904a6b8af6))))) (q (q (q (q (w 0x7040e185f10be6 0x4e4006813694db 0x4e623983b2826f 0x1e82537c26f0641) (w 0x1dec1638a718ea6 0x17c42f9871e94e7 0x174c2a18a2714eb 0x21843fa4a778af6)) (q (w 0x139453cc7770feb 0x1fc643787f094f7 0x1d3c3bb4a7d90ba 0x1dec53882c894ff) (w 0x23a40094a8184f2 0x2a0e3fa87d691d3 0xdbc542c2530729 0x2a260ea82dc950f))) (q (q (w 0x2522545c5830765 0x2a3649d89370a02 0x1dea547c86b10d1 0x21943c047538ea6) (w 0x7123bdc1b10f4a 0x29d452247a584a6 0x2a4e53d81669523 0x1e1414087470f2d)) (q (w 0x267447a81c48e8f 0x26763dd83a491eb 0x2a562f885f30e41 0x1d360d8874d0f11) (w 0xaa61d282a9143d 0x1e923c4c6c10df5 0x8ac19847a584ae 0x1a9250fc35b0722)))) (q (q (q (w 0xd7c1994a978be6 0x2a6e25484ee9533 0x2a760d481ad05b9 0x1e7254fc25d0721) (w 0x1b043524aa18f4e 0x1f4e43787d29547 0x1fcc437c86b1001 0x59653f8164954b)) (q (w 0x2a9e399872f12f1 0x29941d9847b0b9d 0x1bec37e86cb0c3e 0x2aae36086f69553) (w 0x1144556ca4f0ef1 0x25ac39a8978955f 0x1ce439b89c89563 0x6b416a4ab19562))) (q (q (w 0x2abc0b64ab38352 0x246255bc98f156b 0x16c448d4ab5956a 0x90c15982d49573) (w 0x5b23d2cab30f4a 0x2aee48d8ab394f6 0x246255ec13700cd 0x10642a14abf8b66)) (q (w 0x279424989b09583 0xe14502886c93cb 0xd44497486d8e5a 0x1dec17e4a05918e) (w 0x239400942fd93b2 0x239654e80128ef7 0x270a479c8f30025 0x17cc3514a9d8bb2)))))) (q (q (q (q (q (w 0x6a40ed4ac38bda 0x256408888d683b7 0x21de40c887691af 0x27ca562c77d02d9) (w 0xcc2563c9c50e6a 0x1be2564c3590506 0x24b2565c5ef0be6 0xc3a566c91b0a02)) (q (w 0xc42187c3130376 0x212a189c1b9037e 0x174052484b90c2 0x10d4210405d80b2) (w 0xe0a567c5470a9a 0xadc1bc4a5594aa 0x2b4e42e86ec95a3 0x2b5615882b70665))) (q (q (w 0x1dfc56bc8630e79 0x1ba256cc1b1000a 0x21ac42446b18d62 0x1cfc39e80049093) (w 0x1cfe35786968e7b 0x2b6e17382e91181 0x25923aac7550f55 0x15ac38647ab8682)) (q (w 0x169c2d9898495bb 0x2b86356871e95bf 0x2b8e35683390e45 0x150c545c57f1515) (w 0x4bc254854c95cb 0x2ba626986d495cf 0xb12575c5a7123d 0x59617780df02ca)))) (q (q (q (w 0x2b86349864915c1 0x20da576c53f0669 0xaec36a4837908e 0xc82577c7250e3e) (w 0x21ac41a4af184f2 0x2bce26784b2906b 0x198257ac3030721 0x176431c46878d0e)) (q (w 0x2be63aa831e95ef 0x1f9a57dc4d70e49 0x2bf63dd87e790c6 0x1f2a57fc60f0bf5) (w 0x11dc2e747cb90c6 0x2c0e1af87229603 0xeca582c2ef12f1 0x13d427783c90a32))) (q (q (w 0x2c261f483d6960f 0x13ca585c4f509de 0x1532586c51d0792 0x21844134b0f894e) (w 0x288e51181da904f 0x150a588c5790765 0xc427a4b138af2 0x13441d94b15805a)) (q (w 0x2c6606184ee962f 0xeca58dc4110765 0x115c2e74b1d89a6 0x146428e83b2963f) (w 0x2c8e1e884f49643 0x13cc21983e70765 0x14941d94b258b9e 0x2ca613782dc964f))))) (q (q (q (q (w 0x151a595c1b90629 0xae436b4b2d886a 0x2c42597c6f70dfa 0x14243744b318aee) (w 0x115622a84ec9667 0x18ca59ac1f50619 0x1ab437b4ae195c2 0xac41864b378c1e)) (q (w 0x1bec0fd86269673 0x7dc37e4b3b8dee 0x4e623a8138967b 0x4a59fca2305b9) (w 0xadc1ca48a39146 0x6fc1368b41872e 0x2b5c3dd4b438376 0xd43ddc3a5000a))) (q (q (w 0x41c06980cf0072 0x178256bc187020a 0x2b625a2c6730cde 0x1b625a3c27104ee) (w 0x1a925a4c71b0576 0x2d0e5a182b3168a 0xc420d9c1b30025 0xe541c98b4b83ea)) (q (w 0x2d3e23f83b2969b 0x2d4637b85f3165d 0x17425a9c28f05b9 0x14a45aac5d50872) (w 0x1be25abc3a7075a 0xb1c2fe82df0c1e 0x24642d7891a96b3 0x2d76147833696b7)))) (q (q (q (w 0xe4a5afc35b0669 0x17425b0c3970466 0x1c925b1c5d307de 0x134c38f4b658672) (w 0x11ec33d83b316cf 0x2dae265854296d3 0x24625b6c7550641 0x2dc64948b6f8cce)) (q (w 0x2dce48d85a91239 0x17825bac6230ded 0xfc1d945e18bda 0x1ce44bd403f837a) (w 0xeb42ce497b8e62 0x129c277459b8b36 0x2dde26b86a28b3b 0x1c8a5bcc4a50a8e))) (q (q (w 0x148437b4b7b8af6 0x7ec37d4b7d8c46 0xfa42774b7f8dee 0x1d1c0d84b8189ea) (w 0x5a450b85c08e8f 0x2cb6596854c9707 0x2e1606483290265 0x2e1e2d880e102d1)) (q (w 0x1dd25c4c28f0d55 0x29640b54b8b90d6 0x11f42e94b8d8642 0x28643744b8f8332) (w 0x2e463578a198e5a 0x21c25c9ca1b0b81 0x1cb429a8b9590de 0x168c3988555172f))))))) (q (q (q (q (q (q (w 0xdc17d81069733 0xffc20287ba85f7 0x2e7652c83229737 0x13ba5cfc111170e) (w 0x18c2104ba18a3e 0x5b25d1c5470a86 0xe0a5d2c2c514fe 0x1b525d3c73306a2)) (q (w 0x12225d4c2b50d3e 0xea42e785d1032a 0xc7434c4bab875a 0x47c0b44bad8c72) (w 0x2e2e5c58800975f 0x2ec608f8539175e 0x2ece24a848d0f75 0x2d3a593c523164d))) (q (q (w 0x44c29c4b4f88f6 0xe3c59a4bb58806 0x19fc37b86fd0d8a 0x17041bf86e8966b) (w 0xad415d8330976f 0x285e50b85c49773 0x29ea5ddc11102d1 0x2ef65c380e10a06)) (q (w 0x2efe43f8175113d 0x2b405480250085 0x2f062aa8538804b 0x14043578bb70e21) (w 0x2f0e52b85c0976f 0x20644274bc58a6e 0x1a925e3c8070d26 0x29c43fc4bc9851e)))) (q (q (q (w 0x2f2e199891294e3 0x5b25e6ca7f0589 0x5a25e7c4e314f2 0x29ec0b44a17942e) (w 0x2f4623285c494f7 0x22925e9c1ef03b5 0x21dc3fc4bd582fe 0x2f5e27288778e5a)) (q (w 0x13c25ecc8710e59 0x15ac5c94bdb87ae 0x2f7e1b388c697bb 0x2f862aa8557125e) (w 0x21c25f1c5551725 0x21a6396886910d6 0x1f141d24be58e1a 0x2f9e22f85ce8f8b))) (q (q (w 0x1fe25f4c6830ded 0x3b45eb47f99032 0x2fae22f844c97af 0xc945f6c75510f1) (w 0x1ee43d14bef8e5a 0x1cb416288790f47 0x2fce07182ef17e3 0x13ba5fac347118d)) (q (w 0x2e4a5fbc4ed005e 0xd1c1904bf98322 0x2ff601d80a697f7 0xce41a383311225) (w 0x3006133839097ff 0x300e5fb83d709d9 0x2cea602c3070df9 0x147c2e74c078a3e))))) (q (q (q (q (w 0x302e277891a9813 0xb5416b802d03b5 0x303e2678b3a981b 0x5a2608c6631251) (w 0x10ec2e74c1381da 0x147c1d98c15887e 0x2c9c6074c178946 0x203c42b4c0f8766)) (q (w 0x30661d286bd0f86 0xb5260dc7f509c5 0x31c16b4c1d8606 0x1efe3df83a4983f) (w 0x2292610c6190ded 0xb6a611c91105de 0x1b0438f4c25860a 0x2c4e2098b12984f))) (q (q (w 0x1bf4614c1f30c4d 0x30b635687109857 0x14e2617c0891109 0x1f0c1d24c31823e) (w 0x30ce17c88a48f87 0x1a8c35582b50db1 0x18040f28616986b 0x147c6014c378bf6)) (q (w 0x30ee28a88a49873 0x47c0898bdf1225 0x2bf657e83a497bf 0xe1448a4c3d893e) (w 0x24541358884987f 0x201a620c1850306 0x4c42a648079032 0x2fb65f6872c9887)))) (q (q (q (w 0x300a622c0ed0589 0x2fb41904c478a32 0x3126619891497db 0x1b1c625c5890e3d) (w 0x1cbc39a892f123e 0x155438f892e989b 0xce41c84c4f8a9e 0x1cb45ca853698a3)) (q (w 0x174c26885d4972b 0x31561ae833298a7 0x1c7a0fdc1fb0721 0xef42264c5794ca) (w 0x2004089853698b3 0x2006396887110d6 0x1cb2438c0891589 0x153c4004a5194a2))) (q (q (w 0x5aa62dc58f118e 0xed42284c5d8112 0x36442384f30fb2 0x2243968ac510ea) (w 0x244a62fc1710fb3 0x2abc0b54c618646 0x21dc2704aaf8112 0x319618286fa98c7)) (q (w 0xa6a2f0c1af0bc1 0x6a40ec429b835a 0x1b462f986d083b3 0x1b5a36ac5f30da9) (w 0x6bc2f146d78be6 0xa660d682988bc7 0x85a10cc1ab0431 0x6a40ee42178356)))))) (q (q (q (q (q (w 0x1b4e2f986d283bb 0xa5214bc1ad052d 0x17cc51c4295835a 0x1b662f986d89473) (w 0x1892330c5f10cc1 0x17bc31346258bde 0x197e2f8865e8c4f 0x2902314c5ef0c51)) (q (w 0x17cc5744a41835a 0x2d160d78b4495d3 0x2d225d4c5f31751 0x68c1034b4989ae) (w 0x18562f38614840f 0x284a35ec5eb0d79 0xe6c1e34a138e72 0x103e1ce840e878f))) (q (q (w 0x102a206c39d0819 0x179c30b440b873a 0x1afe2f586be8c2f 0xa0235dc5eb0d75) (w 0x69413f4281834a 0x7360d081cc84ff 0x193a328c5e90ca1 0xe7c24f464f8bd2)) (q (w 0x126e1cf849a893f 0x81224ec39f0939 0xe6c1e242058346 0x176e0d385da878b) (w 0x28fa2eec1a70bb9 0x17c43434a3f8b4e 0x2ebe2d68bae8d0f 0x28d25e0c5a31781)))) (q (q (q (w 0x6943ca4a358b4e 0xbf648482fc8f2b 0x2e6a5d5c58b1755 0x171c5b44b9b873a) (w 0x2f8e2d18be296d3 0x2eca5dec5a71779 0x169c50b4bb3873e 0x2f162d18bc4942f)) (q (w 0x2aa2557c5b3155d 0x2afc55a4aa99596 0x2aee55c8aba956b 0x2eba5a1c1b71685) (w 0x1d240024c6782f6 0x1d2e3a580048e93 0x123a0c7410009 0x1d1400247438e86))) (q (q (w 0x8e3ac8022800b 0x6c2029c75b00a5 0x1e040d847458efe 0x1d6e3c181b08eb3) (w 0x6c23bfc7850361 0x1ef41d241b18f0e 0xe963e083a48f03 0x1cb2264c7ef0991)) (q (w 0x21d4396478390f2 0x1e1643d873a8e5b 0x1db239dc87d0e75 0x21ac029476d90d6) (w 0x1d96430876480a7 0x1d7a011c8610045 0x20643b3475f908e 0x1dbe40c876e8ecf))))) (q (q (q (q (w 0x1dc23b4c7b90ed1 0x218c3c647718f72 0x1e3643287cc8f0f 0x1d623a0c8650e81) (w 0x21943c0475990ca 0x1ee642d881c8f03 0x20ba3dec85b0fd1 0x216c3a147c190b6)) (q (w 0x1d6e42d875a8e87 0x207a3dfc85b0f7d 0x211441f47cd908a 0x1642280048fd3) (w 0xe923bfc8450efd 0x203c3e843a5908a 0x1f9640787e48fa3 0x1f0a3a4c80f0e91))) (q (q (w 0x1ebc3cd47c3901e 0x1d2e3d7874a8f37 0x4a0d4c1a90025 0x6bc00941b7836e) (w 0x6ae0d58012835f 0x4a0d6c1ad0025 0x241c00941b5836a 0x1fbe48280128f5f)) (q (w 0x4a407c8c50025 0x240400948199216 0x4e4418012903b 0x712005c00b0389) (w 0x440e2400f801e 0x7161d085da8023 0x7121d0c3a10bb9 0x17941d041c58bca)))) (q (q (q (w 0x176e2f685e28743 0x2ea22eec5ed1689 0x17cc5a445e3899e 0x1a1e21d8686903f) (w 0x1e92417c5b11825 0x16b45d847a58712 0x211623f8b68907f 0x2f8a423c173173d)) (q (w 0x5fc5de485b8e62 0x218e2d88bd690c3 0x114a432c2bb1685 0x293c29d84e702c6) (w 0x21cc396886f0fea 0x100c62c486b97b2 0x293c43cc91910eb 0x21ee494872d0cce))) (q (q (w 0x249c48e891b16e6 0x21f6397892508be 0x21f427684591805 0x135c2e7892f125a) (w 0x1a8c26986c70d86 0x24a222ccc110bc2 0x21ec493487d8cce 0xecc251891b1822)) (q (w 0x24a243dc9251246 0x1bda441cc4d0cf6 0x220c4968c0f0cfa 0x2dcc2e7845f10f6) (w 0x133425184cb099e 0x247449183b308b2 0x21ee43787d488b3 0x220e22f847710f1)))))))) (q (q (q (q (q (q (q (w 0x2902462c11517f5 0x134c58f4901859a 0x15dc35185431746 0x248c1d98459094a) (w 0x1a8a22ccc110bc2 0x1a92482cc110bc2 0x2c0d64907819a 0x241c258490b801e)) (q (w 0x2e1a58fc6a3120f 0x2d0e0b888a5023e 0x174c5a2c47b1251 0x2314463858f1693) (w 0x2fc25b4cbd90f4e 0x2ea61778b9f81be 0x24425d8c5ad1239 0x9bc1478ba99752))) (q (q (w 0x315c21d85d2977b 0x244c5b4892f0b1a 0x248c4528bb1177a 0x173a5b4c26f123a) (w 0x122c2d68b4518b6 0x100c22e8918977b 0x5ac29d807f07fa 0xcfc1c1445d823e)) (q (w 0x11744894bd785f2 0x1d4c4038ba9051e 0x16b40b8826f145a 0x2ef427485cd114a) (w 0x1a9406684b116d2 0xeb460889270bc2 0x2414245891d08b2 0x14dc08a88c689d3)))) (q (q (q (w 0x11722e6c54f0b1e 0x5c448d84e1076a 0x13a4496445d89ee 0x117c239887889d3) (w 0x231c2c78b430ba6 0x293c3a987a7118a 0x21e63968a2d17b2 0x2e5a5a1c86f17b1)) (q (w 0x199c48c8b698806 0x2e5e23d85cf0a9e 0x2e5c5d4c5ab16dd 0x11644918b3b0916) (w 0x24425cbcc11124e 0x1fe427180e3167e 0x2406380cd145a 0x246c5b984b1114a))) (q (q (w 0x122c5cb84f70a3e 0x11641d684e9120a 0x196462b44e9923a 0x248c397892f1252) (w 0x37c0448ba4920b 0x221445289111232 0x24540cc83050cce 0x305c62b892f0e66)) (q (w 0x248c13780cd0962 0x2d540b8872b075a 0x241449686fb05be 0x1a8c4918b3b0d4a) (w 0x24144968c110bc2 0x241a5cbc45909d2 0x24144968b970a3e 0xeb42f084e90d46))))) (q (q (q (q (w 0x173a274cc1108b2 0x30d42c68905968a 0x11642f083ad1246 0x11cc33b49079822) (w 0xe3461f4b9788f6 0x1b943078689049a 0x1e0c3ab87b710ba 0xce433389190b56)) (q (w 0x5c449486590e4a 0x30d42c68b450ba6 0x11641d685e11246 0x13dc49686ad1822) (w 0x241e48e84e9120e 0x2ef630886131441 0x2f8e43385ad0ead 0x1bc41c84bfb923a))) (q (q (w 0xa3c59a86891827 0xd1c49489151226 0x2fec388833906a2 0x10fc2c78439118e) (w 0x1b0449786ad0a9e 0x178435584e9120e 0x2cd622c8b551822 0x16ac48d8a5110e9)) (q (w 0x117c23989191806 0x24744928b350b9e 0x29466088459124e 0x6c4204864d0c65) (w 0x17e41dd87c31766 0x12340f182e30396 0x138c5f882c909ca 0x1e8c147891101c6)))) (q (q (q (w 0x1e0c48988350ff2 0x229443c8bd9145a 0x13dc28f891b16e6 0x2484355826f14a2) (w 0x24942f088e3122e 0x249c48e84590846 0x241c360892f1822 0x2fd438842e389d2)) (q (w 0x85a2fcc54f0b1e 0xcc40df887980c2 0x299440f86d90666 0x240638b3e920f) (w 0x2cd6030813494a3 0x8b410b4b3f8666 0x32c5fac3370666 0x1d5c3d84c17801a))) (q (q (w 0x241e4918906987f 0x241c4898be30bf1 0xeb44918a65125e 0x1a7c3568c11123a) (w 0x2e5e5cb85ce920f 0x13a41718c11120e 0x28f429b490788b2 0x2f64433886f0e22)) (q (w 0x24bc245891d0eae 0x2f8e48e85ad0a9e 0x219c3ff85ad0b99 0x24745f189130bf2) (w 0x1b045cb892f0916 0x1ab46088459120e 0x241e27482e30d3e 0x1ba416f82d71845)))))) (q (q (q (q (q (w 0x16ac275875710ba 0x199c60b89190962 0xeb449484f7123a 0x241c49682e30d3e) (w 0x116460884e90d5a 0x24bc5fd85f8972f 0xb5a2fcc92314ca 0x117416f8c2309d6)) (q (w 0x21bc3a987f90dd2 0x1d5c5ec8a2d10ba 0x2ea449684f70916 0x244c2fc85d31252) (w 0x247422c8b45172e 0x1a7c3568c11124e 0x117648384e905c6 0x138c0718a511221))) (q (q (w 0x12c44528a2d0ff2 0x117428f891b16e6 0x122c34f890709ee 0x13a422c83ad05c6) (w 0x47c0448b8c85c7 0xce41af89191226 0x22140b8826f0cce 0x11ec2e986ab0e4a)) (q (w 0x24a42c68659171e 0x1cbc39b892f122a 0x304422c85e1125a 0x2e2c5c3445d8e56) (w 0x5c44528113176a 0x163c463854f16aa 0x2d84133890a8bf3 0x1bbc37985c90d12)))) (q (q (q (w 0x11ec491843f0bf2 0x2aea2fcc6671232 0x13dc45280df0112 0x2e3c2e78171110a) (w 0x246c1de85f90ba6 0xa4c33389191872 0x249c5c486ab1222 0x1b1460885e1124a)) (q (w 0x302a2fcc45908f6 0x1cac5dd8b8701b2 0x14e43178714920f 0x1e9c4378a8f0646) (w 0x5c448388a4971b 0x1724531490796aa 0x2e343ba89070de6 0x163c4638115068e))) (q (q (w 0x1cac35689270a9e 0x244c4978733122a 0xd1c5c68774920f 0x231c08f8b870ac2) (w 0x246c0b88197114a 0x244c4838c090ba6 0x24a448a847b0bf2 0x1b14360892f0e66)) (q (w 0x1164608892708ba 0x5aa22ec72b0d5a 0x22429d85f99716 0x2464489811f0806) (w 0x5c4442866706be 0x11ec2e98b8f0e4a 0x2454494858d0cb2 0x24b43978737125e))))) (q (q (q (q (w 0x2242fc49078e56 0x14d446388850226 0x153c2c781710332 0x147c604840316aa) (w 0x305c33384b11232 0x122c493891d075a 0x1d243cc4b9788f6 0x37c06e827f17c7)) (q (w 0x229441f80b30546 0x245c5aa8171028a 0x42059c11511c6 0x1a242588b6104ce) (w 0x1bbc28f86f30b92 0x1c54101862f0166 0x1d5443388c50646 0x1ffc08a83470ee2))) (q (q (w 0x163c2e688c71012 0xeb4491854f087e 0x122c3568927123a 0x138a059c47b125e) (w 0x15841a38b8d0fe6 0x2294463811f01c2 0x173c48d819709ee 0x244c0598c090ba6)) (q (w 0x24a448a847b172e 0x1b14360892f0e66 0x1174245869f120e 0x13a435682e30e56) (w 0x116460889270d16 0x52409940b3923a 0x248c61a87250652 0x2e1a151c6ab0192)))) (q (q (q (w 0x2294171ca2d0ea6 0xa8c604891b16b6 0x10dc21985d302e2 0x150c08584150822) (w 0x15e41d685e1165a 0x1ba453e84e288bb 0x24a41de8b6e89d3 0x1fe448284f709c2)) (q (w 0x246c2458579145a 0x2cc22e8925094e 0x129c55c8c1108b2 0x2cc608845908ba) (w 0x173607084e288bb 0x105415148c590ee 0x14a42538b2d0a86 0x11ec32c85d30b9e))) (q (q (w 0x24b4397892f1252 0x15e41d68c110bc2 0xa8e22e84590166 0x1a2413082670015) (w 0x6b43998929122a 0x1bbc20a8437125e 0x150c06486c50d82 0x248c59686a30d56)) (q (w 0x15242088918920b 0x2e1c0b6810b0112 0x24545c78885120f 0x15e407182c505ce) (w 0x22448c4a7d82e2 0x15240ca8411110a 0x5b45dd810b118e 0x5c42bc80e1170e))))))) (q (q (q (q (q (q (w 0x29f4488828f1226 0x174c39586a504de 0x241a53ec579168a 0x24545c7888501c2) (w 0x29f4360892f0e66 0x17343fd8a290f46 0x246c45289050916 0x173c604817109ee)) (q (w 0x1cac1518b450ba6 0x15e460885e108ba 0x114a059c4590166 0x13345bb42a39506) (w 0x1a9426786aa88b3 0x1736556816a88bb 0x224089872b88a6 0x6640cb8885118e))) (q (q (w 0x201c5da490582e2 0x19944944907945a 0x2a0e11d866094fb 0x2dde6258b6f8e46) (w 0x5b407580e70e95 0x2e5e1b68394971b 0x117c2428c2f089d 0x302e2b08bb497f7)) (q (w 0x174a60bc0c70961 0x163c23e8c2f832a 0x313661f83869897 0x1dea62cc74b0fd9) (w 0x316e00780110016 0x5a2634c48b0d4d 0x17342274c6b8efa 0x17360b88bdf0112)))) (q (q (q (w 0x231c5efc113170d 0x31b60b88197114a 0x2aea512c26f1449 0x142460d4c6f81c2) (w 0xd7c3924c1b8eee 0x314616f8c5098e3 0x138c085848b0a8d 0x31d6219854298e7)) (q (w 0x31de2bc8c09094e 0x2ca63cc3d309e9 0x2a3c38840b394fa 0x1a4c42587d698f7) (w 0x31f624c8b9a8faf 0x31fe2d585370a72 0x246c3318883124d 0x24642d589251806))) (q (q (w 0x1edc1c1447788ee 0x298653085369903 0x38429b8aa509c5 0x300a641c4930a12) (w 0x44c641891b0cce 0x2cc49584cd114a 0x15dc48e858b118e 0x134449689290a9e)) (q (w 0x249a641c9230766 0x2ea46414c858cc6 0xecc2bb891d1252 0x38c2744ba99246) (w 0x320e16f839289d3 0xb8a5d4ca7d1751 0x201c41542e38226 0x100c1de85fb0a6a))))) (q (q (q (q (w 0x249c48c85d91057 0x321e24986630cce 0x246c644c6671871 0x24ac37b860f190e) (w 0x2474266854f0166 0x24a461089250aee 0x248c1d984d709a2 0xc2c62d4c879752)) (q (w 0xe0a645c9230612 0x32245b94c8d987e 0x2ea44948c21190e 0x15dc26b84cd09a2) (w 0x1c425b9c9230766 0x293c2294a6194c2 0x1a3e34787109753 0xb8e0b882e31149))) (q (q (w 0x112c5cd850509c1 0x31ac0b580e701d6 0x14ec51687f90ea6 0x1c8a643cbd910de) (w 0xd9c3914c89899e 0x32465b985d0991f 0x13ca649c2df0721 0x38460d4c9581b2)) (q (w 0x306e452849318da 0x2e42518c26f1461 0xbbc2744c9785f2 0x1c8c19c8c8c89d3) (w 0xefc1db8b9a9933 0x327635686929937 0x1424070817b179d 0x32864248692993f)))) (q (q (q (w 0x220c2ec86af0fad 0x21144938925125e 0x248c2e986630cca 0x2cc495891b0926) (w 0x220e64c892e8faf 0xecc64885190fad 0x24a44968b731246 0x326628488a48faf)) (q (w 0x21741c18ae30dd1 0x1fc63fd87f10f6e 0xef4651c6651249 0x1fc4653c4e1194b) (w 0x229417c8c97125e 0x124c60d89151932 0x1fc6580891902e2 0x1a4c4268a4f17f5))) (q (q (w 0x133c38f892f0d5e 0x300c20185d90916 0x199433d8927124a 0x2464059892b0cc6) (w 0x5aa426c5cf1602 0x231c04481130efa 0x32ae3328c029953 0x32a60b881971951)) (q (w 0x246a656c08902d9 0x248c1d987f1109a 0x1fc6059892b16e6 0x138431988370fed) (w 0x124c20183bd0bb2 0xbe464b8882909b 0x229460d89151107 0x13dc28c84d31236)))))) (q (q (q (q (q (w 0x24a43eb81710fe2 0x24b45b989230766 0x24923ebc0b31256 0x22454947f18cd6) (w 0x30c3bd4a93877a 0x18c657c4ef17ee 0x1284658c5430a8e 0x32d63318ba29967)) (q (w 0x327e4528089193d 0x42c0b8877d18b9 0x28b43ed8bfa8efb 0x1df42a483fd1232) (w 0x22142e88b011232 0x1df65b985cf090a 0x246a5fdc33f1919 0x1df44944cb79966))) (q (q (w 0x2e1a3bec7d7123a 0x199c65a4cb982f6 0x24743be84cb1252 0x2dcc49183b30fae) (w 0x115c6598b5a8efb 0x1f5e2e78bb10a86 0x2ec43eb84a11571 0x1f5c28c8ab88faf)) (q (w 0x2dcc49183b30efa 0x231c0888c5c8efb 0x5c40cc8197110a 0xe4c119826c8faf) (w 0x148c6484ab9872e 0x324649183b30efa 0x32ee2e786630911 0x246c3ea84931941)))) (q (q (q (w 0x1ab42678c3908ee 0x19f449286f70bb2 0x24ac2e784890cca 0x248c1d985230166) (w 0x1f56580892888ef 0x19c422b8c0f0a85 0x30e4171891a88af 0x19ac0ca8c0f118e)) (q (w 0x2dcc6488cbb0cc6 0x1df449183b30a46 0x302c46342e3923a 0x11dc5168195100e) (w 0x2464648877d16e6 0x1c8c5f48a8288ef 0x11dc49786cb0e3e 0x1df42918b730b9e))) (q (q (w 0xb8c49389230766 0x148c5b987d5123a 0xb8e49183b30efa 0x1b2c23bcb6f0e3d) (w 0x2e1c08585468fab 0x1e0c4528c0f1452 0x32440b886630cd6 0x148c1718cb31236)) (q (w 0x248c1d98b730efa 0x173c33e89289507 0x1df429186f716e6 0x2e8c26789230766) (w 0xecc5b982e31506 0x115c2e74a839246 0x115e1d985231602 0x2a0a580c6cb0e3d))))) (q (q (q (q (w 0x248c5b982e308ae 0x42c41742e38efa 0x2dbe24584ee9507 0x2472607c34110d9) (w 0x24645ad85ab1966 0x115c49183b30a46 0x1df41718bb11246 0x158429b42e396e6)) (q (w 0x33452844578226 0x249c4378bb48efb 0x24a4528c66317b2 0xb8c2a7858f118e) (w 0xb8a5adc91d1232 0x327c4424b45968a 0x14da5d8c19516e7 0x2f64643886f0ab6))) (q (q (w 0xaec36a4c878226 0x2d6c5a285ce9923 0x2d6e1378332968b 0x2ffa5e3cbc70a69) (w 0x1a5438881ff04de 0x20dc42588670c72 0x2ed440288030ffe 0x249449385d90806)) (q (w 0x231c49486650cc6 0x1abc48c854f0b1e 0x24745a4892d1256 0x2bba5a4c0b305c6) (w 0x24bc2c685d30876 0xeb405989231692 0x32443924b4985c6 0x1fc2294c918e3e)))) (q (q (q (w 0x310662086889977 0x32f631982210ca1 0x248c62d4cbf8c72 0x330657e849c98b7) (w 0x249c24584030a69 0x2f64331886f1806 0x153c5f087249987 0x14d422285bc97c3)) (q (w 0x1fd4437881709c2 0x33164398bd9145a 0x1eea1e3c01d078d 0x17646514cc7811a) (w 0x249c20186490c66 0x7b430a4cc98ca6 0x17643468a190dca 0x20f465f8873141a))) (q (q (w 0x12443c087bf105a 0x2f6441a840316d2 0x32fe1c189148c2b 0x332e2c985950765) (w 0x231c48a83710e4a 0x33364918179030a 0x14e4227815f0b85 0x28b443787db102e)) (q (w 0x210a667c40317b2 0x13445b34cd18e9a 0x32ee1da8cba96cf 0x3242669c26318b5) (w 0x2eb429d4cd596ce 0x11343e383c699af 0x14442db8781089e 0x11942308614878f))))))))) (q (q (q (q (q (q (q (q (w 0x6441c146158b7a 0x336624584ec8f8f 0x13cc27680c70969 0x3376608892699b7) (w 0x1d2a327c83d0c9d 0xed408e8453011a 0x1f6c471891709da 0x28b440384030a72)) (q (w 0x1f145b484990916 0x142c66e8ccf08c2 0x248427b8acd0a22 0x6c266fc92d122e) (w 0x1c4415381ed0c9a 0x2e443e186e50e1a 0x2da430a84910d5e 0x11942308663124e))) (q (q (w 0x28345478cdf0b7a 0x28b44398bd9102e 0x24b447189171242 0x9ac1ca42a79252) (w 0x221446383710c2b 0x6440c7818b122a 0x30ec4964cdf82e2 0x3326664892e99c3)) (q (w 0xea45b384cf1805 0x33243328aef0e3e 0x24bc34584431246 0x246c2498ca695df) (w 0x2f643fc883515de 0xa9c2aa854f145a 0x1272153cce11252 0x14e41d281190fd6)))) (q (q (q (w 0x2f64667886f08c2 0x245c490840316d2 0x142c2808511190a 0x2bbe494892d054e) (w 0x93413583871229 0x17dc0af8452990b 0x12f43728665124a 0x2f423284611982)) (q (w 0x205c29c86330b7a 0x283443788350fb6 0x21cc5ec8a2d1726 0x198c493840316d2) (w 0x136c48b89210c92 0x9ac0c28914994f 0x12f4372860f0d12 0x11842348cc1110a))) (q (q (w 0x16f405e845f08ca 0x283443788170a72 0x21cc5ec8a2d1726 0x3044493840316d2) (w 0x245c49084db194e 0x24a457782a7125a 0x139400c8452994f 0xef40e24cc9877e)) (q (w 0x11c02684530c72 0x26744108cc90e7a 0x16f423284610f86 0x20d43ed88170a72) (w 0x2f6451687f510de 0x198c493840310e6 0x246c6628495091a 0x238c48b8921194e))))) (q (q (q (q (w 0x2bbe4948aef054e 0x329e29880b918d5 0x1d2c65381190a75 0x113422783c10092) (w 0x20d43ed8637078e 0x100c5ec8a2d10de 0x19244948653124e 0x14042aa892f11c6)) (q (w 0x14443e285b70b72 0x15442a989171242 0xc7c090827e878f 0xba40d8821d0646) (w 0x1d541c1838505e6 0x316c0ef87830f6e 0xdc41b98913122a 0x1c945f0833906ea))) (q (q (w 0x231c2a788e3078e 0x16e42aa892f0aae 0xe943cb87c3054e 0x245c490892d0a22) (w 0x48657785510aa6 0xc7e37682ab0d79 0xf1e36384a30d45 0x32fa18fc31f0dc9)) (q (w 0x1af439182af06e2 0x1edc4978a190d5a 0xdc41cc45b98f06 0xb7c624819304d6) (w 0x11a42dd88850b72 0x215418f85f7089a 0xf1c1d983d9074a 0x249c2f084030c66)))) (q (q (q (w 0x248c32486530cb2 0x153c49589171242 0x155c46385510aa6 0x21cc5068555125e) (w 0x28b43ed8bd9106a 0x312449645b9924a 0x313c1b886ad1432 0x24a453e85b90e4a)) (q (w 0x155c463854f125a 0xa9c5778555125e 0x328c49442a78242 0x194c31b89268b73) (w 0xce463046bd8c92 0x12435e872517c2 0x113422984651766 0x138429785311992))) (q (q (w 0x1d543fa88350fb6 0x1e0c4398bd9145a 0x246c49485b9077a 0x153c4718921054e) (w 0x2bbc2aa892f0aa6 0x1b2435241218242 0x194c32c8ba2854f 0x139407088a48a5f)) (q (w 0x14c61de88730fea 0x1af621584270899 0x1e5e64883ad1969 0x113402580190e95) (w 0x14c448d4aef88a2 0xbdc0d84531959a 0xe141c3829d069a 0x9ac134891518b6)))))) (q (q (q (q (q (w 0x2b364718921049a 0x138427280b9093d 0x318666f88a49893 0x2e424f8aef0fd9) (w 0x1082577c4e109ca 0x133c6484ca7886e 0x328a3cbc7970e3e 0x2bf462445318a62)) (q (w 0x2b361318acc95fb 0x15ca65fc1930729 0x1a8a2b9c7bf101a 0x14c4494480d8916) (w 0x1a4c05f849a8a63 0x89c1c24cc58d2a 0xbcc0d8834f0e1e 0x64c1358396999f))) (q (q (w 0x16ec4428ccf122a 0x231c471892108d2 0x103a667c2df0ad6 0x1764228844d0096) (w 0x1f9c6678cc50bee 0x1efc3e1899d0f9e 0x1abc37286130c22 0x1edc48b89211722)) (q (w 0x21cc506884b0f06 0x28b43ed8bd9151e 0x2292667c5630ace 0x5a4045874b01b6) (w 0x11942dd87c502d6 0x159c47189171242 0x1712670c0150ac6 0x1dec6708ce397aa)))) (q (q (q (w 0x151c0858063024e 0x231c2a784a70a86 0x333c492477b8ad6 0x24ac26d892d0cca) (w 0x28a451688170ef6 0x48448e85310f06 0x111c0b54ccf9252 0x15240858c610b8a)) (q (w 0x24942ec863307fa 0x192432989270cca 0x28a42a784430f2e 0x205c5ec88350f06) (w 0x2474667892f145a 0x1e5e494868b0242 0x2e8c32c8acd0d11 0x215c18f860f0cc6))) (q (q (w 0x245c49085730f86 0xc7e497891d0a9e 0x198c5d183a70a55 0x24a4442831f096e) (w 0x119423084690b76 0x16d4496844308be 0x151c2a18063195e 0x247449584a70a9e)) (q (w 0x205c667879719c6 0x21cc51687b7141a 0xc7e09085310f06 0x13ca298c0f318f1) (w 0x30ec18f45bb876a 0x129c658431f925a 0x1f063e0883c8f2f 0xce448a826b0731))))) (q (q (q (q (w 0x1c445db82df0733 0x24ba41ecb910d5e 0x221441e8acd98c2 0x205c0b885bd08d2) (w 0x28b45c98a0d151e 0x246c496887317b2 0xe6241ec31f1252 0x286438882df06fe)) (q (w 0xdfe0b88bd9151e 0xef41bf86b715f9 0x24b448b89210b72 0x20f4494891b0242) (w 0x119443987f51726 0x16f4234888508c2 0x2b3418f8a2d102e 0xe6618f89291726))) (q (q (w 0x19942dcc6630bc1 0x24ac25386a3107b 0x2e4c1bf86ad0d5e 0x2ede1e584ec86ff) (w 0x11a4442837f1599 0x28b45c988170b7a 0xe6418f892d1252 0x1702090c121123a)) (q (w 0x30ec090431f9496 0xff42274121925a 0xe661af833486ff 0x1b62525c12d0665) (w 0x22c3dd4acd8576 0x31861e984f29877 0xcdc19a82b30531 0xf361e684f298f3)))) (q (q (q (w 0x5a2657c3290e49 0x9bc1624cb18f3e 0x33860948334999f 0x12ca671c7b1070d) (w 0x2c4c672c5490196 0x339e1d685790826 0x1c42674c0c905ad 0x6645b94ceb90d2)) (q (w 0x13dc4528c97122a 0x248c5a78a450b9e 0x48448f891b125a 0x2d3c2e94b738752) (w 0x12cc0658b72992f 0x12cc2a14b738916 0x1a9c0858a6e99db 0x19243444cef8a8e))) (q (q (w 0xeb429485ce99e3 0x2da2679c2e308f6 0x153c2bc891d0926 0xb8c331892719e6) (w 0x24ac48d8121123e 0x110c5b98cb499e7 0x2dce1d483a71256 0x13dc48a88831149)) (q (w 0x325c2e781711836 0x11fc1d4892d1246 0x2862441c121123e 0x17541c984f705be) (w 0x22140708cac9837 0x5c40cc88a5195b 0xce450289151836 0x2dcc2a7857d0e22))))))) (q (q (q (q (q (q (w 0x24b449586af1236 0x33cc090891f08fe 0x2a3c3c18a29125e 0x153c4414b7397b2) (w 0x2dcc48e849316d2 0xea43688663124e 0x1b46495891b19e6 0x1382441c0eb1735)) (q (w 0x122c2704b73877a 0x33ce36f87109837 0x30d42458c9909c1 0x199449285e1077a) (w 0x248c33188730fea 0x2cc1d4891b125a 0x24a4090891f0da2 0x30ce6198b908da3))) (q (q (w 0x326664b85190ba1 0xb8a619c4f71865 0x33d62e7847f08f6 0x247c6198cf79252) (w 0x24bc49589150242 0x28146754c33925a 0x247c619854f0afa 0x24ac35789150242)) (q (w 0x336a502c92d125e 0x294a67cc3a907ce 0x336a5a4cb490a3a 0x33c267dc3a90796) (w 0x1b9c386824d0c1e 0x1edc5068a8f070e 0xbe43c1887317b2 0x2d240b885cb114a)))) (q (q (q (w 0x48448f86d10886 0x24b4497892b0d5e 0x33e42ea4cf18a9e 0x30cc678892899fb) (w 0x33da502c915140a 0x1b4450280b30a3a 0x24a2619c121123e 0x33c6059851d14a6)) (q (w 0x48448f86d1140a 0x13b41e585b899ff 0xea449184a7186a 0x1b4450280b30a3a) (w 0x2dba680c121123e 0x2b145b48b6f81b2 0x22140448663124e 0x340448e859f032a))) (q (q (w 0x2cc28e83a9074e 0x5c42a786d1140a 0x48448f8c3319fe 0x15e467a4a059252) (w 0x1a5a5a2c2e3168a 0x9bc2a38c338916 0x308c62e82d70216 0x212c3a980d905be)) (q (w 0x21cc5168ac51722 0x24b4497892b0d5e 0x1b4464c808902e2 0x308e090891f1246) (w 0x22146118ca91239 0xb8c4918c99171e 0x1b445028b4509ee 0x308e2218121123e))))) (q (q (q (q (w 0x308c2bc85c91691 0x1b4422182e3168a 0x30ca5a2c121123e 0x42c19984ef04de) (w 0x1f5c62e83391226 0x2a3c3a980d90e22 0x2f645168ac51096 0x664442808910e6)) (q (w 0x33d4529854f02e2 0x28143688b450a3a 0x24ac3578121123e 0x1f5e494892d125e) (w 0x48448f86d119e2 0x1dd44378456968b 0x44c2768c5d0916 0x1e5c2e7891d07ce))) (q (q (w 0x17825a4c0b30a3a 0x30d427683cb1822 0x22145a4859f094e 0x5c40cb8199118e) (w 0xe9c1d4851d168a 0x1b4450287d70166 0x48448f8923125e 0x10ec1d68c908da3)) (q (w 0x1f5e5b185d305c6 0x33f2400c4931001 0x2474400891b0a3a 0x29942c8857b118e) (w 0x1b4449187d70a9e 0x1f5e4958121123e 0x3244400c6591251 0x247c17183ad0da2)))) (q (q (q (w 0x33dc48f4a058242 0x10842a44b458242 0x12cc00680cb1693 0xce45bd4c239746) (w 0xbe450c83830d5a 0x32b264cc7830f6e 0x1d4c64c89150332 0x48448f892d145a)) (q (w 0x229464cc1710da2 0x246c3eb8b4509ee 0x2ec464388c6968b 0x246c5a2891d0926) (w 0x48448f88e31242 0x1f5c0b8892d1256 0x117c62f87d6968b 0x14742e78481110a))) (q (q (w 0x48448f8a05168a 0x231c2a789068faf 0x1f5c2bd891d0b22 0x33743688121123e) (w 0x231c2a78a508faf 0x2d8c2bd891d0b22 0x48448f87d70166 0xb52502c9290da2)) (q (w 0x2b8c1c14a51851e 0x245417c8ae39432 0x1d4c3db891d18da 0x24b451687831932) (w 0x13dc3688a0502e2 0x33d4452851d1236 0x48448f87d70166 0x1f644424b459252)))))) (q (q (q (q (q (w 0x317e556844e9763 0x125463588830a71 0x21bc6438113091a 0x24b4471892117b2) (w 0x231c2a7817107b2 0x2d142bd891d0b22 0x247c3eb80b3140a 0x14da3ebc6d10242)) (q (w 0x21bc0898c6b16de 0x17242a7817117b2 0x15ec48e8591118e 0x48448f8a05168a) (w 0x4863eb891b0da2 0x1b462c285810765 0xe423ebca1b0b85 0x1c243194883860a))) (q (q (w 0x281628188a48e13 0x2b825a2c6590e3d 0x151c2a4848b07fa 0xb6c158829a95c3) (w 0x32143444c8785ba 0x1bdc37e871705be 0x13dc49488850c3e 0x170c5c9845f08d2)) (q (w 0x28b440b81210a9e 0x139a642c7830f6e 0x30ea64cc49701ce 0x114c247846508c2) (w 0x332464c84e1089a 0x146c1d94c3b877a 0x3cc6304ca98a42 0x158c27c85bc98c3)))) (q (q (q (w 0x13e40458cc6995b 0xef464c8c3b08a6 0x2cba61dc46108ca 0x10e44ff4cc789ae) (w 0x187c59749ff89a2 0x33942a14cc98752 0x33c615b8c5a99cb 0x161c46381791909)) (q (w 0xd041c14c859516 0x33fe093854699fb 0x32d2680c3410709 0x2cbc37b83ad099e) (w 0x22c39e4d039246 0x34165628c6b0176 0x108c35a899d17aa 0xecc06c86930d32))) (q (q (w 0x13b465984f30916 0xef41e083b91236 0x340c30785fb076a 0x245c49089231992) (w 0x24bc090844311c6 0x21cc42588270bb2 0x24ac48f8a7d124a 0x1c246624d03924e)) (q (w 0x1f9c61b83bd088a 0x158c3e1899d1062 0x17145c9846508c2 0x209c3ab88110bb2) (w 0x2f6441a88731096 0x24a468184f717aa 0x24844978a7d124a 0x24ac09086db122e))))) (q (q (q (q (w 0x3044493891f123a 0x1f6c61d844c8e13 0x229261dc3bd0ff2 0xff42a5810b170e) (w 0x1ab4349848b1876 0xef42fd860f0dee 0x1d4c47189171242 0x1a4c59b85fa8a97)) (q (w 0x13bc279848b076a 0x2b840858c6b01b2 0x28b4090854b1236 0x20d4439884b104e) (w 0x24945ea85d917b2 0xb3c0ec454b8cca 0x13cc306802d03e2 0x24ac2a5892883b3))) (q (q (w 0x1c246088927123e 0xdc4392454b923a 0x1b3418086f8966f 0x7343a4878a998b) (w 0x139420381e5003e 0x17ec3008c9910c6 0x245c49083bd1876 0x7e3fc85d911c6)) (q (w 0x11943a584bb0f89 0x37406d808b0d26 0x5ac35685c51726 0x248438f8ccd18d6) (w 0x1d5c40888e3122e 0x21cc4258a2d0ea6 0x108c452810b1002 0x246c654852115c2)))) (q (q (q (w 0x209c4258835003e 0x1764516887317b2 0x152c27b8a7d124a 0x24ac09089230e12) (w 0x3044493891f123a 0x7964188c36839b 0x13fc27c854b8f86 0xef461d801f0802)) (q (w 0x176447189171242 0x13cc06c8d04803f 0x17ec4ce83b50782 0x1ad4307842308ca) (w 0x1a6459783b30b86 0x122c26681790d26 0x33243688c03118e 0x209c425801f1236))) (q (q (w 0x1d5c51688731022 0x29f449285d91252 0x238c48b89211246 0x24ac09086db0886) (w 0x7e497854f124e 0x7c27b8bd51725 0x30440e68c850a9e 0x7e48f891d1246)) (q (w 0x73632b83650e49 0x1c2636683610e45 0xa623c5c3fd19c9 0x200619883350192) (w 0x20c61d483f1165d 0xb8c22683a90f15 0x1e2e48d8ce7077a 0x24a2431ccf7003d)))))))) (q (q (q (q (q (q (q (w 0x218c2bc82e31992 0x248c090801f123a 0x1e1e3c3820490c7 0x2f562fd860f16a1) (w 0x5c4673847d1761 0x15ec2e7845f0ba2 0x2ec600f891d10c6 0x28b43ed878b0fe1)) (q (w 0x218c2bd85cf08be 0x22143ec801f123a 0x5c45d882e30902 0x15ec2e7845f0ba2) (w 0x1e2e00f891d10c6 0x10cc44287d919c9 0x17440b883ad08fa 0x218c2bd85cf08be))) (q (q (w 0x1a4a3ecc01f123a 0x17643f8c8731096 0x1bf435681d9124a 0xf9c2458c230dee) (w 0xb8c5d183a907e2 0x1e2c49385db0fb2 0x110c431857b0b9e 0x247400f81211256)) (q (w 0x42c2458b2c8f17 0x5c4070816909c6 0x13dc6728a270ba6 0x1d4c45285790a46) (w 0x248c5938a2d0ff2 0x1e2c28f891b123a 0x1bea00fc01f0242 0xaec36b478b8602)))) (q (q (q (w 0x218e3668c5a8fb3 0xb8e1d483ad05c5 0x2ec631381bb0dad 0xee4026864b0f75) (w 0x17ec31c86330782 0x24a430c89250bb2 0x201c41388351782 0x21cc5ec84910932)) (q (w 0x245c4908b69145a 0x100c495812111c6 0x183c00f8555124e 0xea46558928809b) (w 0x122c249891b165e 0x484221892316d2 0x7c2aa89271256 0x304448f892f009a))) (q (q (w 0x321630c89289877 0x12643a54cab8242 0x1f144898cd70406 0x24842a9855117c2) (w 0x192431c88e3122e 0x33645b444998c66 0xf041dc891b0932 0x17642fd83b5077a)) (q (w 0x212c41a8cab124a 0x21cc5ec8807104e 0x249c201892b145a 0x30ec48f801f1822) (w 0x1f1c48a4ccd8c1e 0x9e44888305114a 0x1ab416f86950632 0x2f8448986f70dfa))))) (q (q (q (q (w 0x176431986390c92 0x212c41a8a7d124a 0x1d5c4398bd90f62 0x304449384031256) (w 0x48461d891f003e 0xcdc4894be1999a 0x1ab434a826f063a 0x18e408581ff0dee)) (q (w 0x201c42588350a72 0x1764516887317b2 0x33345f08a7d124a 0x249c201892b0242) (w 0x2cba5f0c01f1822 0xb8c0908923190a 0x336c48d4c3b97c2 0x2f54666c3b5077a))) (q (q (w 0x24942ec8873104e 0x249c495852d1876 0xb8c090801f1822 0xc6c5e54bd597c2) (w 0x31b448a83830672 0x42c13785d102e2 0x2da429d86970a9e 0xb7c37b86ad0926)) (q (w 0x1d4c3ab87b10dfa 0x28b4439884b100e 0x100c5f08cab1256 0x4846088927003e) (w 0xed45f58c089797 0x246c67d81d914ca 0x248c51687db1796 0x249c20185db0a5a)))) (q (q (q (w 0x1bf45ea801f1822 0x7660908be11956 0x88461b87c10ca1 0x18cc31c83e3085a) (w 0x209c41a844d0bf6 0x28b44398bd90fb6 0x76449285d9199a 0x2f841718bd50dfe)) (q (w 0x248460889270806 0x7c29681210db6 0x124463e41d99256 0x170466f89288bb7) (w 0x2dce2498b728f83 0xf041dc84990f81 0x100c2ec892f0bf6 0x183c6088927009a))) (q (q (w 0x201c3ab8811123e 0x20d4439884b104e 0x249451688a517b2 0x24ac00f84f714fa) (w 0x9ac344404d83b2 0x63c22f8915110a 0x216c2de81911797 0x204448f85551252)) (q (w 0x76427b88a50eae 0x17643198649009a 0x24944958bd9106a 0x3044493840314fa) (w 0x1f0448f404d803e 0x13dc45287571022 0x1f06026892f03b2 0x100c1e083b90931)))))) (q (q (q (q (q (w 0x6c24c4bd58bb2 0x1134229860108ca 0x13449787c117aa 0x304449384030bb2) (w 0x201c413884b106a 0x28b44398bd90fb6 0x7c48f8a7d124a 0x21dc5b9404d9256)) (q (w 0x229424988c48933 0x13dc026851f1236 0x484495801f03b2 0x136362878a803f) (w 0xcc20ecca550e21 0x1aaa3c5c28f041e 0x2a2c61347c1895a 0x313c32c867690ef))) (q (q (w 0x295611d8722918b 0x244c29c828f1415 0x204419c83410ffe 0x140c0c885c103b2) (w 0xb7c18288a5122a 0x7c37b86fd0d5a 0x1782505c5550242 0x1bbc35189290c32)) (q (w 0x2f8606f816897ab 0x2fae21f84370a85 0x32a261dc583184d 0x300a627c4a717d6) (w 0x13b422183eb190a 0x31f6147833298db 0x247c452817f10b5 0x2f2c4944c8589ee)))) (q (q (q (w 0x2e4c5ea85bd17f2 0x28b440887530ef6 0x313c60888a50eae 0x247c0908923094e) (w 0x7c642891d09ee 0xef460d86a28ef7 0x18645e5c9250bc2 0x304451687f91252)) (q (w 0x7c27b81210dde 0x2bba5eac77b1236 0x19246204aef995a 0x219c48f8b930e1a) (w 0x2bf260dc45f0eae 0x11942308c1b0ac6 0x122c35186ad15de 0x17d41de85e109c2))) (q (q (w 0x1f6c3fc89291946 0x30443ab8a2d1022 0x32143bd891b17aa 0x238c48b8921125e) (w 0x13dc48f801f0d16 0x122c4628b688ef7 0x32a453e85e10d46 0x1b0448f84431246)) (q (w 0x249c00f877b0242 0x29f45e548c59822 0x28b43fc88c51236 0x1dec09086c109ee) (w 0x30ea462cc11003e 0x318a57ecca9189e 0x17841de86a30916 0x2bf448d8a7d124a))))) (q (q (q (q (w 0x1b0460888c5123a 0x7c49184f70ef6 0x20345b4477b8242 0x2442406c9270bc2) (w 0x330a462c2cd17e2 0x48422189290c3e 0x246c48f85550ef6 0x330253ec92f14fa)) (q (w 0x16f422684b907ba 0x22140fa8cd29797 0x2f5622f84690d12 0x192c5e080bd1796) (w 0x198c493840316d2 0x1b1438686491252 0x29f437b86fd0d5a 0x204443387db100e))) (q (q (w 0x245c4908757145a 0x1dec090801f0d16 0x29f648f892f0aaa 0x1184023801b0f75) (w 0x114c246849508ca 0x100c5b488751782 0x28b440387db0aaa 0x17fc66e8bc1877a)) (q (w 0x21cc4928827077a 0x245c490860f1956 0xb0a5e5c91f11c6 0x17845e086ab04de) (w 0xb7c4888665124a 0x122c49486fd1416 0x3044493840316d2 0x245c49088730e9e)))) (q (q (q (w 0x1dec090801f11c6 0x29f45e5891f0aaa 0x129c6364a0b925e 0x1aac13788c494fb) (w 0x304449486650bc2 0x36453e86fd05be 0x1dec09084a709de 0x231600f8a0b123a)) (q (w 0x1a8c2458a0509c1 0x29f61de801f123e 0x2a40b88a050b81 0x1fc442867f00ee) (w 0x1134229845f08d2 0x1c341d98c5b0c5a 0x29f435686c30d8a 0x24942f083bd0bf6))) (q (q (w 0x24a430c86210c3e 0x248c3078c11124e 0x24bc48f801f0242 0x1f6c3ab88671022) (w 0x21cc4138a2d0ff2 0x16f203bc8c51236 0x1c343248bd5140a 0x1bdc37e86ad0d8a)) (q (w 0x231448d80771252 0x7c3ab881110ce 0x24bc3bd891f0242 0x245c6528aee80ef) (w 0x2044502868b11c6 0x1e5c48d89290eae 0x1f6c3fc892f0a9e 0x1dec48e8077145a))))))) (q (q (q (q (w 0x231600f891f1416 0xe943f58ca51891 0x24a446284650b6e 0x158c2b387971236) (w 0x28b403b87f90a9e 0x247c34589171242 0x1dec505891d125e 0xd9c2cc4077803e)) (q (w 0x1e5e3608c270e42 0x2032462c65b0e41 0x1b0437b89290c32 0x48403b801f0ef6) (w 0xecc32c8c26901b 0x2472502c4a51516 0x17843518a05101a 0x24a430c861f0cc6))) (q (q (w 0x1dc36086f71246 0x1866090801f0ef6 0x309c391823b19e1 0x2dfc37d86190a9e) (w 0x7c3bd80770d82 0xd6c1c840778242 0x1dee1478c0c8c33 0x9bc1478b9f1221)) (q (w 0x7641a089130666 0x65c0a788a5122a 0x5c403b801f0296 0x19241c78688901b) (w 0x219c5d3870d122a 0x203446387570f62 0xb7c67a8a5302e2 0x187c37b86fd0d5a)))) (q (w 0xb8c4918929169e 0x1dc00f80b30a4a 0x33d2171c92f0242 0x153c49480b30a4a) (w 0x48403b801f05c6 0x1bdc30f892885c7 0x2cc29282e30d82 0x7e090801f00ee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(15,95666102321231),(17,127242025229758921382625287),(18,62871522110316105037914252),(31,954875282531164297),(38,1121529912375042229),(41,126033247002113479417102347),(46,6494024117452704669832),(89,133605763907758),(155,119859250954395),(156,1026944424327389391),(178,36572035410388215885144078),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,95117554827398),(219,99515601338502),(226,194621209362531),(230,1139539913106481325),(236,316950433268979299540374323232),(237,1035923583082487942),(238,1035927981128999046),(242,1000363755031125274863698772038),(253,1049444828667314345),(258,1342104577746755594),(259,1342130966025822218),(267,1053937981860438154),(268,1053944578930204810),(319,11289920813158069854226),(320,11289920815357093109778),(330,837769598330101906),(331,1089973376620331187),(332,1089971177462849682),(333,1089973376486105234),(337,12654889816365401161742),(339,1139544311555596466),(340,16617053857906804222971012032785301525),(381,693282995252667918627511648273),(382,614054529363309102598229131288),(391,136352328261814),(393,136351858475181),(399,115154907121677145612156960),(447,12323339323644752551950),(460,1139516821147566234),(464,194621209395299),(466,14794739153262386675778),(482,12027664488512367419398),(483,1139544311555875029),(486,972895730502123655),(517,12175256455500821782538),(518,12175328513094859710474),(519,12175328519691929477130),(523,1058466873409683663),(554,7969961829225159319755),(555,12765709900643585114141),(556,133605831188693),(558,133605831123122),(571,9335151511563212128460),(588,316947410474823938545774420047),(589,12470404365078758055954),(590,12470512451469814947858),(591,12470512453668838203410),(612,130568268577384601418874900),(628,2596448045819238029366478682644505),(663,76473450488742895968469198),(664,1040449725516931207),(677,59485386955573298367115124578332491842),(696,2028478672963555933725056765018140),(697,2515266406971510306941989988876316),(717,1135030266232520860),(718,1094495120471548054),(732,16175120611),(733,118761685434439),(742,42040669172964851050242606210289844241),(749,2332724719933924086383570313297926),(750,1859759),(752,15705358563),(753,136355885244595),(764,1562800749891764238),(778,1085473625686147217),(779,1621361843598065704),(780,869297544769175725),(786,1117024664621465768),(787,1080992019110232232),(788,1117020816129196200),(807,1783485382936592428),(808,1639378441399271468),(815,1135039063399416012),(816,1080994218401956012),(835,1067481768574460076),(839,940873120095320660024565923891),(856,113643749955256794804297784),(861,13724918087124272185396),(862,12322848430735546228806),(863,13724936103172250435636),(872,1026942225773822109),(873,1135043461982863540),(874,1117027414004367540),(875,1135041812513849524),(876,1135043461982617780),(900,1139547609687875765),(917,28412671679812289194835982),(918,28455207006),(925,14905550244087023272000),(926,14351864145614343323654),(927,13651153631026661179442),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,2312442300355490579888528234397714),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,27717009502),(940,14499591230488700059682),(941,14647165183078376472610),(943,3481873),(946,3449113),(947,3514649),(948,3547417),(950,3416349),(951,3514653),(952,3547421),(953,3383583),(957,73450729886136926427529384),(958,1035943925054292115),(959,14794739135668052885538),(960,14499591248083033849922),(961,28992077918),(962,14757976291497346859072),(963,1751932143837470730),(964,1139547611231617208),(965,8966176069101918019757),(966,3219787),(970,282280554095039643588122443794),(971,5132066197314388150353245138157755),(973,3350835),(975,86745150360733360006496288),(977,3547447),(978,8412584596255769239727),(979,3416379),(981,7600923318221502128187),(983,1089951383434608754),(987,3547457),(988,3252579),(989,2028448957264014187361744988487686),(990,3252563),(991,14647165200672710262850),(992,1094498968963268755),(993,14942313105852063088706),(994,15052993570294320398402),(995,96718788372538105631539225),(997,3187019),(998,3285347),(1000,3318091),(1001,3383631),(1002,76473745650166570851934412),(1003,4722803383716721328160),(1004,1135041812513849533),(1005,3514703),(1010,3318097),(1011,3187027),(1012,3285357),(1015,131951194357894),(1016,4722888963654916227154),(1018,3449175),(1020,3514711),(1023,3383643),(1024,8929070911221921120426),(1027,3514715),(1031,702641815480746012),(1034,3088737),(1035,3514721),(1036,1116972981198831736),(1038,1053922586415644778),(1039,136355885326525),(1043,3449191),(1044,1914086473058533414),(1045,17780534069267299817583672046115242063),(1047,1288077325875019802),(1048,76171514204266814009647305),(1050,3416427),(1051,3481963),(1054,1974499),(1055,3394610777814538125334),(1058,9335137994166656245969),(1059,3210003717241516040217),(1060,3416435),(1061,3449203),(1062,2332744531810993868252225357930575),(1069,563003285842886688),(1071,2596448045819348736853068325781536),(1072,436896997308579865),(1073,9335174032306101125288),(1074,601711403054456287607091626128),(1076,25569525854),(1077,316941063171517573827779969094),(1078,4722789856972772868128),(1079,3416411),(1080,4722789864667475001361),(1081,28186771550),(1082,826976288808761382545797021775),(1083,76473745663678469782593736),(1084,1053937981860438171),(1085,2842959),(1086,1695918),(1089,1121502422705299632),(1105,80273610948632),(1122,1139544862318100653),(1131,1035930179346415643),(1138,824241204979908742),(1140,819735405792378934),(1142,837749804301860922),(1145,927821796849270862),(1146,963869287847886934),(1148,981864992377716826),(1152,837771247530205330),(1154,4564020058271003430390744230740038),(1155,38689574254288856049901597),(1157,8412526043962317013138),(1159,1134987379708313724),(1213,138551351058529),(1230,14315123807345938333762),(1266,8929260079443331440723),(1278,1094495120471548102),(1279,125359158403281),(1280,2629919),(1281,1445707159580131350),(1283,131956428709977),(1284,136355549806681),(1286,3449209),(1287,1008908577555570715),(1288,12987084341976047943712),(1289,1585320401054597185),(1290,1035947773545725979),(1291,38689205292379183065022486),(1292,4722911482202540408888),(1293,23690477662),(1294,4722803383716452892704),(1295,869297544769192109),(1296,2028448957264014187371642338213922),(1297,69519986937908557633470598),(1298,100615380738099),(1299,1026940026280878283),(1300,3547423),(1301,1080983767806124125),(1302,28723642462),(1303,1080949676838461499),(1304,101167351095319),(1305,10551960998558575099918),(1306,10551974509357860085774),(1307,1094477525801844870),(1308,1135043461982617785),(1309,118211527385238),(1310,102816283074587),(1311,1288082823433101326),(1312,837771247731761298),(1313,139104596893867),(1314,8412728728488691105946),(1315,12876277769596593307714),(1316,1139547611231568050),(1317,986391685037965469),(1318,1139513522008596634),(1319,3481935),(1320,1094477526137757862),(1322,1139544862049927341),(1323,2892123),(1324,2580767),(1325,1008911882130563130),(1326,1135030260057505857),(1327,1008926176184377434),(1328,2596457949339552330425275408416794),(1329,76169447916704787734986908),(1330,1139536065151606984),(1331,1139531664957218976),(1332,1139531116141191322),(1333,9335079445721829867674),(1334,1139536612692541596),(1335,1414228693312036890),(1336,2810167),(1337,1292563883072208918),(1338,16980418780),(1339,76472860111866094232944800),(1340,2810143),(1341,28413003779752411122581526),(1343,2547999),(1344,10588949044705714552854),(1345,1288114711418036256),(1346,869298093920985248),(1347,1139516820342284448),(1348,1040432131183337622),(1349,1139536064883155144),(1350,9150593984536427307062),(1351,3416445),(1352,9335065932174168686746),(1353,2089320948503085825950879716655121),(1354,16980418748),(1355,133606032556210),(1356,1139516821147631770),(1357,986407080079573139),(1358,8634085096041432768608),(1359,1085473625686343855),(1360,2580791),(1361,1139547611231699122),(1362,2842967),(1363,136352327803005),(1364,9335174030110500782264),(1365,1139547611231748312),(1366,2744607),(1367,2951834874649145196561),(1368,136354475802753),(1369,28413003779752411122548750),(1370,62266099537417508665606158),(1371,594273482005040897666716975118),(1372,72542670448848202592682128),(1373,64683951212675564033982478),(1374,539802914745270831757384581259),(1375,13825851487),(1376,990912328639307915),(1377,16309330130),(1378,576512431497592846),(1379,136355549806721),(1380,869297544702107818),(1381,16711983288),(1382,1135043461982617789),(1383,8634062630277010899082),(1384,9298010295746184970396),(1385,15200693644016407478328),(1386,102816753819802),(1387,3122240455364105195389349438561857214248787978),(1388,2028404384168011861222355525255174),(1389,136343804387383),(1390,114852675792886373586575389),(1391,15034073183),(1392,7505387898412236316570225952514146),(1393,53174251825758666165099982740552876064),(1394,9335079442422691348680),(1395,986406529451647123),(1396,1117027414004408500),(1397,15033811039),(1398,8154447284909110681770),(1400,11585073225236054728730),(1401,1103514963975757970),(1402,869298094457880745),(1403,13355960682153647882282),(1404,1950091627960090666),(1405,1139545411738575036),(1406,76473745663674071132086487),(1407,1612416766616289350),(1408,1139547610761887957),(1409,1139544860908855483),(1410,9150449786876590481433),(1411,68917073721256414755258518),(1412,1035947225132884102),(1413,8486470663288824971398),(1414,1013428127551529110),(1415,1094495120404332698),(1416,8412728729038447345864),(1417,1058469622188753101),(1418,118211594215559),(1419,1026942225639637192),(1420,972895731106144403),(1421,8412701702492075417800),(1422,1103507267595632840),(1423,9003105606939157643476),(1424,1026944424662982860),(1425,968389382498336903),(1426,564568668109027016408521334934),(1427,1121521666642092236),(1428,100616455241779),(1429,1116998273120764077),(1430,120410617782426),(1431,76171514204269013838266580),(1432,1026944424931451080),(1433,113643749955257344492765209),(1434,981878737481195666),(1435,1139540462862344349),(1436,864792845495984296),(1437,75264635363109006095352008),(1438,1121515066820534441),(1439,65893393987040003142942866),(1440,106115020226720),(1441,23287824478),(1442,1139544862318362829),(1443,16616688732438838669006218255830958086),(1444,70730278001249820706291850),(1445,1116994424628740273),(1446,9150454358654328406176),(1447,1085492869623087313),(1448,9298280542513307254996),(1449,1094477526070509718),(1450,123709555318944),(1451,1117016417008984224),(1452,7261870236196289693586831184281622),(1453,103366643630131),(1454,1094477526070542490),(1455,869297544030929050),(1456,106115221528736),(1457,123709823721632),(1458,139104060407869),(1459,139104060383445),(1460,38689574254288856049926223),(1461,990912329109119178),(1462,1950091627960090650),(1463,118761684885527),(1464,1425486),(1465,846785747288966696202599587919),(1466,1121530462131003561),(1467,626471413208890032881827225804),(1468,1094498968963555482),(1469,1139544861244612796),(1470,1121530462063894697),(1471,136905573990569),(1472,118211594494102),(1473,316941969976585270535435534358),(1474,851278746333962378),(1475,1288077324331466777),(1476,1094498968359362743),(1477,2842911),(1478,8296213658008971232580548394336266),(1479,1013430876196315281),(1480,38690238458685344117882936),(1481,4722803383716721393696),(1482,4722789871818260496410),(1483,869291496716894365),(1484,563003285842837578),(1485,2028466290842674116885172300431366),(1486,1292566082363932698),(1488,1121520016703504534),(1489,8634067138824709456076),(1490,28411823044005510519111694),(1491,11806479192865420607517),(1492,15680155844453767626766),(1493,8855450584058294812829),(1494,7505387856700126030729720984199195),(1495,1288079525166710806),(1496,623995835435588178280642674888),(1497,2028466291749516060052333485178886),(1498,104576031423286146071388189),(1499,1040450275608510665),(1500,134702725243050),(1501,10551960980964577091606),(1502,20106703344301110340738612848971055138),(1503,85771570913304),(1505,104879037654952797627154464),(1506,316941969902793790644325449754),(1507,287236849347507371761057022026),(1508,1099011914909311159),(1510,1292563883072307222),(1511,28413003779759008192315406),(1512,871548476862227118711013711904),(1513,1035925232752582790),(1515,792320315233275876320261414937),(1516,27918336094),(1517,569517707998579937309006938246),(1518,38690238350587407785787421),(1519,10551947485558857768985),(1520,10551960978765553811481),(1521,11326598117525976858630),(1522,4722929496601989464156),(1523,123709823844433),(1524,9187577559523492823249),(1525,130306826453197),(1526,4722789854223926706202),(1527,4722789853673566847002),(1528,4722789852024635015190),(1529,38690090763120168722120729),(1530,8633918497494601515146),(1531,118761685926023),(1532,38689205319407381657427993),(1533,38689094508320406116761629),(1534,62870636635062723996123271),(1535,6567824610042640310301),(1536,1085473625686343849),(1537,8486475169637500305608),(1538,1121523865061089449),(1539,616567892894588977933727752392),(1540,1121520017039089872),(1541,104576695564620694282690589),(1542,8486331036855090659496),(1543,38690238337060664039047200),(1545,9187582058722120663216),(1546,130307229155533),(1547,981902380739747991),(1548,2515308503280075497729613917339700),(1550,869295345343209638),(1551,950360688727310483),(1552,1121530463808970968),(1553,599233709292125307270466224332),(1554,1121502422369616022),(1555,1139547611231781084),(1556,8855486620552901755047),(1557,616566683599825468032359530663),(1558,14020628948305098539068),(1559,1013430876397346961),(1560,12765570287955624935483),(1561,1666447868389384242),(1562,76171477315282266889027794),(1563,891425031574011810672575840326),(1564,75264118786712700272099528),(1566,2312442310028077872559061452996626),(1567,21542994014),(1569,986403780672577675),(1570,1396163716999209010),(1571,69521536631065378811396296),(1573,123708816728209),(1574,4722789856972504432672),(1576,106114683740217),(1577,123709354016928),(1578,869297544366366874),(1579,9335151509363786260680),(1580,12507189738243388162054),(1581,98967724851368),(1582,10551960991959693344785),(1583,10588854480660022771726),(1584,1040450275608289415),(1586,1121530462130938039),(1587,10551947470165225160721),(1588,134156727500883),(1589,576512431497625622),(1591,529890928334314802651441864718),(1592,1139540462862344379),(1593,846817485871376203669716557846),(1594,990912328639324365),(1595,9187573047126564462797),(1596,8929066404872709161106),(1597,15385161086953331589180),(1598,1094478076094898330),(1599,470969905499487010437540806338517494087686),(1600,15975456864322930016288),(1601,106115489857593),(1603,8929061901822569136274),(1604,1139531666299707580),(1605,1121502422503899308),(1606,4722789856972772933664),(1607,1139544860908806301),(1608,9335169527061367455956),(1609,106115489988665),(1610,118761685827607),(1611,8892357587952868163744),(1612,12618090912057366462483),(1613,2028466291749552967052931537059858),(1614,1666466560019808338),(1615,52592737688688406043418641),(1616,1878064824006230098),(1617,16174661734),(1618,1085463173547024455),(1619,1067481768373346442),(1620,1121521666105204940),(1623,9335115471767922434203),(1624,316941969976585266137389023254),(1625,8117553799512282800302),(1626,8892321555856643178700),(1627,8117553799512148262998),(1628,1288077323928805393),(1629,12323321336185217474634),(1630,901329760961706433388141428779),(1631,869298093987963025),(1632,2312442308819152052944432278290450),(1634,1139547610493149365),(1635,623997044472097264001439473880),(1636,76171514204273961640591561),(1637,1139536064882999453),(1639,1396214294534086678),(1640,13466573562360965169186),(1642,9335169527061367455961),(1645,8929206035155875692742),(1648,846779545692643467),(1649,15200693613226860347424),(1650,8929215044004330766538),(1652,828762947153215635),(1653,4722929496601049923644),(1654,73148129640483477639479442),(1655,777500098112323837167787278395),(1657,940873120095347681622732800057),(1660,8929206035155875668169),(1661,8929264583050610270409),(1662,96718788498638895130804256),(1663,990912328638898323),(1664,96718788498638895130738720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc203bc1f70c4d 0x1044672401f803e 0xb8e2ec85fa8243 0x1d6612887590f25) (w 0x1e4e1d486cb1675 0x1c82406c6cb0765 0x133c20b4a058cae 0x1f541d9441789ae)) (q (w 0x282e1f886f68fab 0x294e5458b010765 0x29f61d986551921 0x1c9a577c3c919b5) (w 0x9bc16b4b018bc6 0x2e7e0ce839696e3 0x17025e0c6af0e21 0x122c27a4815902a))) (q (q (w 0xdbc1b58c5a9797 0x30461d4859897ab 0x306e30981c90bf9 0xe4a61dc0ed02d9) (w 0xc141c94c418326 0x1f0c42b86ba9893 0x313e21a8b1690af 0x318e15784c310ad)) (q (w 0x31b625580f109dd 0x128c642c6c30d45 0x1c4c631870c9957 0x318e1338c5a8e1b) (w 0xa52656c0ed175d 0xa4c19b4cc38566 0x334e1378698999b 0x33fa66bc2030c71)))) (q (q (q (w 0x1fe44274cd9895a 0x337e356869699bb 0x339e1d686591921 0x138a678c3ad0cc1) (w 0x124c2704cf58926 0xf2425584ec99ef 0x340e51b833299ff 0x2f3e0708493179d)) (q (w 0x34160b880e102d9 0x341e25383c909d9 0x1bea53eca6514f9 0x10fc3904d098d9a) (w 0x188437783b317aa 0x342e268892307ea 0x1c9439186591019 0x248c30f862117aa))) (q (q (w 0x1c8426b83b2901b 0x18844068bd50872 0x343649183f10d06 0x1c82687c7190721) (w 0x19e433f8bd51826 0x1b3437c46798c42 0x9841338c8b18b6 0x322c68786f88cff)) (q (w 0x1bda609c67f0cb6 0x16fa687c71f13fe 0x4542ab853914ae 0xd7c0b888c71226) (w 0x1bcc392839706e2 0x245449184f713fe 0x24bc39a892d0e72 0x246a2dfc45f0e62))))) (q (q (q (q (w 0x2f1c1d9849319f2 0x2f54392854f0872 0x17642df86fd0616 0x1ab436086cb1256) (w 0x19fc60986891a1e 0x249449384030cf2 0x24a449786650cc6 0x1cd43988915125a)) (q (w 0x2474491891f0e72 0x21bc63f45bf9232 0x2abc3ba83c10772 0x231c2b0811318ba) (w 0x238c4908171032e 0x238e00f8733122a 0x17542e9852514c9 0x31fe06f8ba49243))) (q (q (w 0x17643808705178d 0x246c4958493109a 0x13dc292851f0166 0x1c16201872f125a) (w 0x44c687c5f91815 0x65c44288c70112 0x1c142ea81710332 0x19943318925124e)) (q (w 0x7c3998929122a 0x1ab465087f28e0b 0x249c38f8b730bb2 0x19943318659124a) (w 0x246c49584931252 0x2c9c28f85c90166 0x24bc49189210a4a 0x339a650c4f70e0a)))) (q (q (q (w 0x246c28e8b210166 0x248c2e98905077a 0x24b44948737122a 0x1b745e34905803e) (w 0x100c2ec84931056 0x1a241308c628dbb 0x24ac58f86c90e2e 0x14741fa891b0dba)) (q (w 0x24142a7858914ca 0x249449385e10806 0x245449486650cc6 0x248c650892d0e6e) (w 0x7c2df8705125e 0x66a36ec91d1232 0x19fc0fa8c5b04c6 0x1bdc36687170d12))) (q (q (w 0x17544948aa90c3e 0x173c2c8892314ca 0x16fc382892f0dba 0x98e48e8919003e) (w 0x22408985f91769 0x6643318885124e 0x24b439b89151252 0x153c2c888c704c6)) (q (w 0x1b742ea85cf02e2 0x246448e8705125e 0x1742131c01f0b7e 0x1bdc49584d711c6) (w 0x12dc29188850166 0x121423f867d124a 0x24a44968665169e 0x117c00f89230e5e)))))) (q (q (q (q (q (w 0x19f63aa83228bf3 0x24bc49188451251 0x17342e846dd8bf2 0x162444287250806) (w 0x2d3c242867b124e 0x24bc36e89290cc6 0x16fc131845f0bf2 0x247400f89231232)) (q (w 0x304c344426390fa 0x173640685bf8cfe 0x24542e68d0b0b7d 0x24a439a892d0e72) (w 0x2e8a2e6c731125e 0x196432983b30996 0x194e13c8b6c8bf3 0x1a4c488867b90a2))) (q (q (w 0x13ac2ec829b05ae 0x244c085848b0952 0x15242a18925124e 0xd7c35686f319ca) (w 0x198c495833906d6 0x1c9438f84330cca 0x17e45298b67184e 0x24bc2e683ef13fe)) (q (w 0x1cc448a892d1252 0x7c49187390e6a 0x329455d45cd84c6 0x22140b8808901c2) (w 0x2e3c48d88a5192e 0x2c9c28f85230af2 0x1ccc494892d122a 0x1b7627b89230e5e)))) (q (q (q (w 0x1c1648d808918dd 0x2212406c0cd0965 0xef462d82690e0a 0x199434489250466) (w 0x1c7c36686ef1252 0x339445284370e4a 0x147c29180b31236 0x13dc4918525164e)) (q (w 0x24bc2bd85d302e2 0x7c13189190dba 0x3352134c5cd123e 0x15ec49180b30bf2) (w 0x246c2458c9e8bf3 0xe9c28e86631746 0x24a40cc88850bf2 0x9a44968737122a))) (q (q (w 0x1b74497857b0ba6 0x7c48c85cd123e 0x10cc672426984c6 0x1bbe593851f0a46) (w 0x2cc37785f91251 0x24bc2bd826907de 0x24642e6891f0dba 0x21f4131801f1246)) (q (w 0x24bc33c85be84d3 0x1cc448a892d1252 0x1c522dfc7390e6a 0x9bc5ff8775151e) (w 0x2e94324823102da 0xe3c488868901be 0x1ab416f83051916 0x229404486f70dfa))))) (q (q (q (q (w 0x245430f8199110a 0x1cbc3998929125a 0x5c449783b3118e 0x15ec2bb857d0af2) (w 0x247c2e785d50a9e 0x98c00f89230b7e 0x2ad22dfc91904d2 0x328c48c80e1077a)) (q (w 0x22940448cb31236 0x15dc44285d102e2 0x247c4948b4f090a 0x7c491892f0e62) (w 0x117c48c826904c6 0xc2c37e45cd8b7e 0x1bf22fcc72517aa 0x34342fc865b1916))) (q (q (w 0x1c6c0ce83948bf3 0x161c686867f0dee 0x24542fc8a8b0906 0x248c2e682690e72) (w 0x7c49485bf04c6 0x2fa45294483923e 0x2d3c23d847f0d96 0x248c2e684831252)) (q (w 0x11fe2df826904c6 0x1de42a18a4f06fd 0x117c64f8d050916 0x15ec2e88089114a) (w 0x9a4131872f125e 0x24a424288851232 0x24b439a891f0b7e 0x2d3c65b801f08fe)))) (q (q (q (w 0x247c49789290af6 0x11fc49687350e5e 0x98c00f89230b7e 0x1c8200fc87d04d2) (w 0x134c36b4263846e 0xaec37c42698df2 0x11fe08a853686ff 0x6a2241c69d0c8d)) (q (w 0xcd22dfc02d018e 0x131415445cd8422 0x5140f38225085e 0xbe44a44225828e) (w 0x10be10983368553 0x1c4a262c0610355 0x46c3a545f9868e 0xd2c1c14679822e))) (q (q (w 0xaac388467f85e6 0xeca1a5c34b0706 0x173c36ec58f0b16 0xcec17883828ddf) (w 0xcd415983368e0b 0x4400788e8908b 0x4b419a487d927e 0x21f6005887c918f)) (q (w 0x238e26984cb0d45 0x2c42474c4cb0961 0x32c2a1490589a2 0x38455949138a92) (w 0x24662658c16922b 0x24762e08a570a69 0xa8e1de82a316e5 0x21f248fc28b0661))))))) (q (q (q (q (q (q (w 0x11e42e9487d927e 0x249e12f8b96924b 0xe4a497c2930665 0xfe40124a5386d2) (w 0x1a92012c0ad03fa 0x13ca52bc28b0d8a 0x3241984aa98056 0x8e403d4ab3866a)) (q (w 0x5aa03dc15302aa 0x2baa0a9c1130b5a 0x2a2c2a341558cea 0x2aee66386f6956b) (w 0x2bae5978bb11675 0x2b7a588c2b50531 0x13442a3415582aa 0xacc1bd4adf8766))) (q (q (w 0xcda5b3c233165f 0x3140d64b6d85a2 0x1a8c15a829496e7 0x12a45854bb18d56) (w 0x2fa625386aa97ab 0x129c35182b50d55 0x2ffc14a86aa97ff 0x84463c4c13894e)) (q (w 0x2cb41f48ade982f 0xeca56fc4f509de 0x10fc2cc4c638796 0x1a4a637c7230e42) (w 0x9e434b4c8b8bb2 0x328656589da993f 0xb0a651c8490d2d 0xfac2794ca584f2)))) (q (q (q (w 0xe2c1864cb387ea 0x32de37d8b7f056e 0x19a663c71b0fb1 0x2c2266ac231047a) (w 0x2c2627a84ef0056 0x1982673c6c10d45 0xe443908d05846e 0x343626684b29a17)) (q (w 0xea42bf8c891569 0x17542c581388aff 0x1e043f0846c956b 0x344632e87249913) (w 0x2b62594c1c71651 0x1a52689c06900d6 0x1b045e44d158bb2 0x191c19382949a2f))) (q (q (w 0x1c7c39084350566 0xc9c3234d198caa 0x14f638f87210a7a 0x152238ec71d15d9) (w 0x18fc38e87230652 0x1be4520853d0c7a 0xecc65483f5163e 0x1a9435180cd1a32)) (q (w 0xc3229ec8e30d82 0x328414a872106be 0x14f40e181bd0be2 0x1a9435180cd0db6) (w 0xd94390453d8d82 0xac42f7890b0cae 0x1bec5bf86f71482 0x1a9435180cd0a7a))))) (q (q (q (q (w 0x2afc00f453d8d82 0x1c761de84508c7f 0x233a576c0ed09c5 0x236a68cc94f0222) (w 0x170268dc95d0222 0x3b45d24d1d8ad6 0x278c1de84529a3f 0x2be43c14d21931e)) (q (w 0x1d243c74af98682 0x2c3d74205840a 0x2a3d7c9d7001e 0x242a691c25704a6) (w 0x862692c25704a6 0x2c4764d27845a 0x772476c957001e 0x2e8a0eec24b0ce6))) (q (q (w 0x444764d298cea 0x34ae10881aa91db 0x133425a4d2d866a 0x135c36a4d2f8a7e) (w 0x117451c4d318e42 0x20543744d338d4a 0x25c41de8966902b 0x34de15b83309a6b)) (q (w 0xd9432b8d310399 0x34c61b28800839b 0x1b5269cc4cd0961 0x19a43304afb95f6) (w 0x1c8c3908217087e 0x295438f4d3b9486 0xac61588d3694ab 0x34de0fa81f10495)))) (q (q (q (w 0x263a57dcafb0da5 0x17743524d3d88d2 0x237c28a889e9a7f 0x26e428a88b09a83) (w 0x351633a8b0a9a87 0x351e27786f30d45 0x11326a2c6731a89 0x12ac5854d498806)) (q (w 0x353669b81dc9a97 0x20126a7c2470669 0x2ea629a83b51752 0x2a6a8c1d305b9) (w 0xcca6a9c3090616 0x167a6aacad50532 0x1c826abc5d116aa 0xef449a4d598d82))) (q (q (w 0x35762ec89409ab7 0x294055843d00f9 0x35861ac83929abf 0x358e20283ff1765) (w 0x19826b2c2410561 0x1c841098d67887e 0x1ab46344d698e46 0xe9c1d4859e98d3)) (q (w 0x35b618583969ad7 0x35be49780cb0d4d 0x359e3908d670e45 0x35c62778bf701e9) (w 0x35ce23e84810765 0x1be437d83f51851 0x134c1d48c2a9aeb 0x231a615cd750dae)))))) (q (q (q (q (q (w 0xd7c1c84d7786ce 0x35ee03181329af3 0x18a634486650c51 0x35f636683610e41) (w 0x16d40aa873917f1 0x35fe1858d7897f3 0x1c8a6c0cb4f0b9d 0x100c29c4d8394ca)) (q (w 0x361e09685469b0b 0x12d466d800907ad 0x13a628484e89b13 0xe601c80371441) (w 0x29c0c9805900f9 0x1661d383ed0156 0x25ee4bd8a5d12d5 0x297666583750e51))) (q (q (w 0x189a6c5c30505a9 0x1cb26c6c6670ce2 0x22a2414c5d91052 0x229a6c7c9610a12) (w 0xe4a6c8c9490a12 0xc1437e4d938f4a 0x140428488b29b2b 0x230428189c89b2f)) (q (w 0x14544574d979b2e 0xc0c1cb4d999332 0xa6a6cec2571b37 0xad434f8d9f819a) (w 0xfc433486269b43 0xea41d684889b47 0x365c6cc89a69b4b 0x369e15a82d49b33)))) (q (q (q (w 0x300a6d4c2430721 0x1aaa6d5c4ed07d6 0xaec6d44dad8bc2 0x94c1b783909b53) (w 0xb54062829a9b5f 0x19843944db185b6 0x1a626d9c3ad0b12 0x33762498cf519ba)) (q (w 0x1bf25f0c17317c1 0x2dca6dac4ed07d6 0x36de19983350422 0x4e26dcc57d1489) (w 0x17526ddc5d30a32 0x14744824dbd9642 0x1a1e11b8686920b 0x331a48cc4eb1231))) (q (q (w 0x32c6974cc789ae 0x30a62f78c289a5f 0x30c2680c7331a01 0x444854c318b5a) (w 0x2f063978bc09217 0x33d2576c5b115d9 0x3cc6a84cf58b52 0x2ed62d58bb49aa3)) (q (w 0x115a43ac5ab10e9 0x16cc62e44578b5a 0x302e2d58c0a98bb 0x28ca67cc3ef19f1) (w 0xeac6644a338b5a 0x32662d88c989993 0x19fa5efc17317bd 0x16c461d467f8e5e))))) (q (q (q (q (w 0x7360df81cc9877 0x36d23e3c7390f8d 0x2b0c61a4db58a42 0x33061cf8cc0986b) (w 0x215a3c9c3b10f25 0x16ac24c48578bd6 0x8160d182048933 0x35d22bfc3b10afd)) (q (w 0x70452e4d759596 0x34a63378d2894bb 0x2e42432c1c310c9 0x1ccc0ec4b918e5e) (w 0xd2e399834a83b3 0x2ef25e7c5ad179d 0x16c448a4bbd8bce 0x2e362d88b8c922b))) (q (q (w 0x20aa549c5af1525 0x16cc435482b8b5e 0x25c003809890d7 0x3e400480fa812f) (w 0x3e62d48cf68133 0x305a07dc2931add 0x16ac5b44c17801a 0xa8e2d782a296d3)) (q (w 0x2be2607c733181d 0x16bc4264af98e66 0x33de19f886c909b 0x23a6b7c2310cc1) (w 0x18626dfc7430eba 0x255c4764dc18626 0x117436c86a491db 0x370e0e98c868db3)))) (q (q (q (w 0x371600380090265 0x92a0ecc35103b1 0x153c2a34d279a4e 0x37262ec85fc9b8f) (w 0x372e17f836b0721 0x37364ca84691139 0x31926e7c2ff0721 0x208c1d04dd1964e)) (q (w 0xa6c00481da9047 0x26541de89e88537 0x37561eb84f29ba7 0x35d26ebc02705b5) (w 0x376e16d8dd983aa 0xeb426684890b9d 0xad416b4ddd8752 0xd1c5e04ddf8df2))) (q (q (w 0x3c00888189bc3 0x26a26f1c9db0016 0x18e24d2c9a50d5e 0x133c2774de58806) (w 0x59c2018c5e9bcf 0xfe61fc804282cf 0xcca62fc0c30665 0xd640df8ac910f2)) (q (w 0x2bd61338af490f3 0x1a4a6f4c28f1a65 0x2bec4624deb8926 0x163c59048c58cb6) (w 0x1dec0f78a509bdb 0x275c35789de8ef7 0x1abc3d749d793b6 0x3c0088819121e)))))))) (q (q (q (q (q (q (q (w 0xcc23d7c9d70016 0x16c487c24b0596 0x3c00887ee93af 0x440d74def8016) (w 0x37c62f6800b001e 0x242a6f9c9d31bdd 0x440d44df58506 0x37e612986189bef)) (q (w 0x27c26fdc4cf0dad 0xe426fec9f50d5e 0xd645648dff847e 0x380e12083909c03) (w 0x2522702cb270b9d 0x95c1c84e078d5e 0x1782705c30b1c13 0x364449b4e0d8ce6))) (q (q (w 0x2bae26b8aea9c1f 0x2fda708c4a70d45 0x4343a54e13894e 0x3743a54e15821e) (w 0x386609685489c2f 0x37d270dc41b1885 0x387619b833506c6 0xb5a70fc28f0661)) (q (w 0x38861478a51005a 0x1c8a711cafb0e41 0x2c5a712c5e31a5e 0x2c5e27784f507d2) (w 0xd6c1078e1f0399 0x83e29f84b0839b 0x359c7118cf10da9 0x359a713c2b919e3)))) (q (q (q (w 0xa46eb4e298cde 0xfc41f786fc8053 0x38ae28f80f69baf 0xcc2716c0c3066d) (w 0x8dc7114e2f851a 0xff42a64e3199e2 0x38d607882d69c67 0x2f026e3c48b1b8d)) (q (w 0x1c4271bc72f10d2 0x219c634c53718d2 0x38e65168757100e 0x1be2134c2691b29) (w 0x9e41624e3b8616 0x38ec1848df09c7b 0xc1c6f84e3b8df2 0xd841994e3f8602))) (q (q (w 0x28b43ed84529c83 0x1840328b0e9c87 0x3c00888a29c8b 0x228e45b800b116e) (w 0x44007800b1039 0x824559481d939e 0x4400581aa9c8f 0x3c00588f29c93)) (q (w 0x2342479c9890022 0x55400f4e4b8222 0x1c8434286f882ab 0x300454f88630722) (w 0x316a342c39104c2 0x1a141b5836f0cd2 0x2a7e425877690c7 0x2d3c0aac66902a9))))) (q (q (q (q (w 0x1be438c86cb0d12 0x99c3428621037a 0x1b0437c462190c6 0x1c66334801e8d0b) (w 0x218e4c284031355 0x1c7a600c11f1c95 0x2d3a2e3c6f70b8e 0x1a242e385f30d96)) (q (w 0x1bd453285d08b8f 0xe2c2e385ef0c3e 0x360a1c4c6210712 0x171e2f786f10c3e) (w 0x1a061c786810ba9 0x1a041ca85cb0d11 0x171c39086f30e4a 0x36021c4c6210712))) (q (q (w 0x2c9c37b86cb0e2e 0x171e1c485f10cb2 0x360c532838b0bad 0x171c378861f0d06) (w 0xe242f88659164e 0x100c41f43898c42 0x18861af83308b8f 0x552340c35f0e41)) (q (w 0x37c45741558712 0x1cd43eb438981da 0x1bd639a8a1c8d07 0x24da38bc1131195) (w 0xe261c488a701c2 0x20fe0bd817f111d 0xe4a009c00f0025 0xff431b488f86d6)))) (q (q (q (w 0x129c56f48af8c92 0xfac1fa89fc926f 0x6b420c8daa95bf 0x27f43538605018a) (w 0x313c26b84591c26 0x24dc5878adf0766 0x2d3e2538547165a 0xb1a395c5b30e55)) (q (w 0x4445f04c5b81da 0x392e14582a69b07 0x3936173817d0705 0x17ac0f182ab0361) (w 0x327e2498c9e9c9f 0x9fc35d879b10b1 0x17bc37b46bb854a 0x100c4f04e518be6))) (q (q (w 0x394e228844f077a 0x22e272ac73713e5 0xba46264e5782fa 0x396612d8394989b) (w 0x396e1ad820d1c3d 0x13ba72ec28f0d4d 0x191410b4e5f818a 0x97c1ca4e618bba)) (q (w 0x2cae0df8b2a9cc7 0x1f1a732c7730ec5 0xbe43e34e678f6e 0x159c2b187c49cd3) (w 0x2f462888bd09cd7 0xa02736cb5b0d2d 0x122c3494e6f816e 0x39ce06c81009ce3)))))) (q (q (q (q (q (w 0x39d61488c1f0d55 0x127273bc8370c69 0x46c39e4e798972 0x193e3ad864e9cf7) (w 0x1e0a3adc0d91589 0x19a44d1467d8cfa 0x169c0c28c8c9cfb 0x39fe5de85fc991b)) (q (w 0x17542e8858b1ae5 0x1aac22e84b09d03 0x1c4c31785388963 0x122c3568a608c5f) (w 0x2a3c4378c688e27 0xeb42bc812094c3 0x31a60e3824a8243 0x5ba741c1970725))) (q (q (w 0x1bea742c32314b2 0x1cf2743c6c50612 0x96c65f4e8981d2 0x3a2e6608536997f) (w 0x2ed211ac23502a1 0x155c23f4e8d9716 0x1afe25e86be9d1f 0x3a4615982b50e45)) (q (w 0x1c8a0adc4d502b5 0xf7c30b44d58d82 0x39ea30bc5fd0c02 0x3a4e3a28e7b822e) (w 0xe4a744c0e51d11 0xb7c1624e958612 0x175274cc0d91d2f 0x162c2c78139164e)))) (q (q (q (w 0x17542c78b269d37 0x39f448d4e9d8ba6 0x1a5435f86989237 0x39f606682948d7f) (w 0x30ba74fc4850ba5 0x47c5304c2f890a 0x1ce46464a618aaa 0x47c5378a60991b)) (q (w 0x29be2018c3094c3 0x3a866ba82b51855 0x1da751c5d90d31 0x1de3c4868507ea) (w 0x1a1426a83f51995 0xfd437d4ea58f12 0x3a9e66286cd0c4e 0x1942754c287054d))) (q (q (w 0x10a43284cd199a2 0x2f6441a86389d57 0xadc16a4ead8bb2 0xa443e04eaf8566) (w 0x3ac60e78db08f83 0x1742759c4cf1745 0x12045324eb5964e 0xa065f182809d6f)) (q (w 0xdea5f1c21119c1 0x33861998337045a 0x48e3a1876b0245 0xa060d280bb0501) (w 0x1dae0768bcd105d 0x1d125e6c5550e21 0x1ab463d4eb985c2 0x188c37e4c7b97b2))))) (q (q (q (q (w 0x225a75ec3b31d77 0x44c5c14ebf9a7a 0x3b0666386fa9707 0x17142aa84691305) (w 0xfd42934ec38b82 0x3b1637d86f909a2 0x229a675c55519d5 0x22aa154cadb0552)) (q (w 0x3922582cadb160a 0x1b0458f4e49801e 0x201c26f85369d8f 0x44007813489bf) (w 0x28b426f8c6a9d93 0x155c5c144df9726 0x1943218ca69707 0x329e0d482d48c87))) (q (q (w 0x3b2e44e85551119 0x3b3646d835113e9 0x26d2767c05b0269 0xcda768c8db0226) (w 0x54a769c90b1c92 0x15943e24e8d9d1a 0x28a40a945698ad2 0x3b5e16f86fc9dab)) (q (w 0x31aa26fc11f09bd 0x9bc5f64ed9823e 0x3b760e88db09db7 0x179e2f585e70dc9) (w 0x3b7e4cb80ed1271 0x54a770c1190f75 0x109429c4ee38ea6 0x154c5ec87d710de)))) (q (q (q (w 0x1c00481349dcb 0x3c6fa8e409dcf 0x2c00880129dd3 0x1c004813a8027) (w 0x3bae08f89308277 0x329a776c6cb0df5 0x1d840774ca7835a 0xe6c1ce872a81df)) (q (w 0x11c63f18470873b 0x23623b0c27917d9 0x176c29b4eef8806 0xef430045db8a72) (w 0x3bce14583329de3 0x1d2257fcaff0df9 0x444074ef58092 0x2872407c00f0016))) (q (q (w 0x233a77bc4ff08ca 0x63467b4ef9831a 0x25f45104cf78e72 0x28824bec9ad11ee) (w 0x288648189d112fe 0x1a8c35280cd1481 0x3af63c98ebc9df7 0x1be277ec0cb0665)) (q (w 0x123c3dd4eff8d8a 0x3c0e0bc88cc9e03 0x14ea782c5571769 0x3922783c11d0812) (w 0x99c4854f098456 0x3c2e1af8a9519e2 0x3c140bc8ed51011 0x27ac0aa89ec9dab))))))) (q (q (q (q (q (q (w 0x442584f0593de 0xdac6f84f0d9216 0x1e7c0a94f0f86de 0x60c44041538aae) (w 0xdac6b34f1182f2 0x1a6c2784f13837e 0x3c5639889f489e3 0x3c5e0dd81bf04d9)) (q (w 0x127278cc1791775 0x4444404f1b8fce 0x54c4464f1d9112 0x6444ba41539102) (w 0x5fc4554f1f917a 0x2c47c4f21830a 0x228a47cc011001e 0x60c0bf887f04be))) (q (q (w 0x5fc0bc889e9e47 0x3c9e1de89e29e4b 0x3ca645685151325 0x258247cc9af11f1) (w 0x145443f4f2b8a2a 0x170c79484691136 0x39243104f2d8b82 0x3cc654a8df51e5f)) (q (w 0x27ea009c8930025 0x22a2449c8c30a2a 0x15546e64f2b9e56 0x236a6e6c5c50b82) (w 0x224a799c9f50ad6 0x37ca449cf2d0aaa 0x3732135c25f04d6 0x64c6b648939126)))) (q (q (q (w 0x29441344dcd84ca 0xc0c0dd81ef03ee 0x16d450485c084d3 0x60c0bf887e9e6b) (w 0x22f40c588da9e6f 0x269c4d287109e73 0x136406b49a59352 0x242a0a8c15102ae)) (q (w 0x1fd463941579942 0x1366070887318d6 0x2a8a620c3711881 0x188c2934c739216) (w 0x3cee342878911c6 0x203279ec35b0f15 0x161c6c383330afe 0xc4585457f825a))) (q (q (w 0x30d2406c2db09ea 0x135c5d14f3f91c6 0x29a51cca39075a 0x15c02d804304be) (w 0x4cc6e2819d13fe 0x129c58785430296 0x32ac6c68d951636 0x242c5b082911b6a)) (q (w 0x2ffc2538ac317d2 0x27f422d854280af 0x116e25388e308b2 0x116c61a830500ad) (w 0x15e25386710bc2 0xe4c1c882650339 0x36360dc81bb06f2 0x150c0a5814d1891))))) (q (q (q (q (w 0x363458d84a7161e 0x178422d8c351b6a 0x129c561866d0ce2 0x107c323445b8606) (w 0x1e61178079047a 0x3b2c4dd8d431d85 0x8d2117cf2d1126 0x26ea11ac36d071e)) (q (w 0x350211ec963023e 0x56220fcf2b1e32 0x64c493407380e6 0x3c407981ae9127) (w 0x27d45c889f0924f 0x2e460dd8edc9637 0x27ca43cc28310f1 0xa0c6f94d419636))) (q (q (w 0x52c29f8ee69a87 0x3c0058df69b1b 0x2b4e3ab8ad29bef 0xfa430483c70a55) (w 0x359a761c4ef09ea 0x2464351426384c6 0x2812765c6c10f12 0xfa42954a0586de)) (q (w 0x35d21f4c4ef09ea 0x19747594edd8d82 0x3ace39187250daa 0xdbc32b8afb1409) (w 0x2ba46f386d495f7 0xc0c71081aa9bcf 0x3aa45c48e490efa 0x2a5433b8f3d0c8a)))) (q (q (q (w 0x387c147833300c2 0x36340d5464586be 0x8c40658c71072a 0x387c5c483330456) (w 0x1df61af828f1cb6 0x9b26c6c36d1be5 0x44c4a8426d846e 0x30ac6d84e5b9196)) (q (w 0xc40ed4f2d9596 0x303414d8db083b7 0x27ac6fe8d148537 0x2ebc4684c0d93e2) (w 0x17645704f3d9776 0x3d067998b9295c3 0x268a407c8d5101d 0x268a7a0cf410a02))) (q (q (w 0x10a281c8bd0a06 0xfce05280a907e6 0x2d3a1fcc1fd07f1 0x68472745ef8bde) (w 0x9ae132826a969f 0x35222d7c5af0e39 0x168c747471d8b56 0x393e2d38f189a93)) (q (w 0x2bea2d6c5ad1e0d 0xc046ef4afb837e 0x317e0628c5e9bbf 0x2b722d2c5a517a1) (w 0x3c8c7904add8e62 0x2dde2c48b7697a3 0x1621d5c3ab1061 0x6fc462405987ce)))))) (q (q (q (q (q (w 0x23162658ddc9063 0x193a2d8c5b11a3d 0x17a4668464f8bd2 0x217e39a885e99a3) (w 0x394a2d3c5a71961 0x6945a34cb18b52 0x33ae3988cea968f 0x15fa5c1c5a31705)) (q (w 0x2b2c615457f86ce 0x347e2d58e429857 0x29826eecacb1d41 0x177c3514a618b46) (w 0x169639a85a48bbf 0x36125e6c7311799 0x1b1c5bb4d858b56 0xeae1f783aa96ef))) (q (q (w 0x3372700c2ff1c01 0x1cdc62645a98b52 0x168e2d18cea989b 0x176a5c1c1791705) (w 0x1cc453045ab8b56 0x27cc60689e28bb7 0x13341d68b4894c3 0x2cca259cacf0966)) (q (w 0x22f44f989a31bfa 0x30361188e489693 0x373a66ec90b1e5d 0x1782675c36b1e2e) (w 0x9946cd4e438c76 0x223e17f888e9b37 0x367e16b8d9f1019 0x26144d588630545)))) (q (q (q (w 0x3c2c1818d788547 0xe641998c0d0462 0x394e1af8e23152a 0x1b542e784171b49) (w 0x105e2bd8b7b15d2 0x151c2a182911af5 0x2e2c23f4ae98d56 0x3a860708bba9d1f)) (q (w 0x15ec0908d0518e1 0x341652785ae8243 0x14a2783c2ff1ac1 0x1224294c5d518a6) (w 0x4544704f0b96ae 0x23d42848a1891c3 0x1ebe45187af1bc6 0x56e2c5815b0ba1))) (q (q (w 0x23d6446817b1161 0x1eba440c17b1101 0x236a6f1c2df0606 0x289c6724f1982e6) (w 0xd744634f238ba6 0x3cbe0b98bba918f 0x22065df81731101 0x3c00881a91b15)) (q (w 0xd6413481570016 0x8cc1828acb0db6 0x2efe1de89b084d3 0x2a427a1c4e519ea) (w 0x15bc2fc4a918af6 0xe541158f309e8b 0x8ae447835f1c3e 0x24a27a3c57b0ba5))))) (q (q (q (q (w 0xa407b4f4984ae 0xb6c14683270496 0x24a40e78db105aa 0xc0c7a483910376) (w 0x3d2e33989289e93 0x271c4e182a31381 0x19bc49442a39332 0xcc411f82d49333)) (q (w 0x3d067a089c4938f 0x350e6a182410661 0x27144fa885b1369 0x3d3e0b88d991e9b) (w 0x153c4d184d91179 0x5c46cc89c51726 0xb7c58d44d99e9e 0x24c0ce4b1b9b32))) (q (q (w 0xcd4098812d036a 0x3d3e1048e47121e 0xb4a58dcb1b13e5 0x8fc10881350186) (w 0x350a7a8c3310666 0xb7c5a44d4384a6 0x1d5c42e8d430722 0x2e1a5a4c9291e92)) (q (w 0x1d4c4d188bd1a36 0x5c45a48d43945a 0x230a5a4c4d9032e 0x378644f88bf1bc2) (w 0x37ca7a9c66f003d 0x3d027aac35906b6 0xda46c64f5782e2 0x2d247a489f31eae)))) (q (q (q (w 0x22f475088da9b1b 0x65c7aa8d429d43 0x5c47a48b491b1a 0x374c04489149693) (w 0x26a444e88c3132a 0x26a638c8b48913b 0x95c16f82ff0f5d 0x3c444e247af84a6)) (q (w 0x2d2612d89f31e82 0x2c6e5a48b1b072d 0xe4c5a4c3691be5 0x94c12b8b1b0f5e) (w 0xe5c1b68de29b1b 0x2c6c6c68b41072a 0x37ca58dc9a91252 0x94c12b839305fe))) (q (q (w 0x26a449482571eaa 0x374e12b8df29b1b 0xe541cb83031ea9 0x1e926c6c9a91b1a) (w 0xe4c12983790386 0x26a46c6801f0f5e 0x95c3d783931692 0x1e964d4801f04a6)) (q (w 0x26946c785091bc1 0x13dc2e8854f10d2 0xdb44f983391a82 0x2d046c68b1b1bc6) (w 0x1e941cb82df072a 0x29423d2c7191352 0x37a43d7c6d91c02 0x21a614789290bba))))))))) (q (q (q (q (q (q (q (q (w 0x26964d18ea112b9 0x28b43a984d9032e 0x13663d2817110d2 0x96c129886506f1) (w 0x7c26c83970726 0x3d12432c7a510d2 0x1adc10d8bbd0c96 0x2ccc6f786ed0d72)) (q (w 0x219416f82ff0606 0x1d5c433885d11b6 0x27d44e9897f1206 0x19bc4f5895d13c6) (w 0x14243d28869003e 0x1e964d189f3117a 0xe4c12b82531691 0xdb45424865872e))) (q (q (w 0xbfc1818def10d3 0x7c4e987a510ca 0x1c6400f867309b2 0x1e9678c88bc89b3) (w 0x33e4432c9d30765 0x17542e8858b0afa 0x5cc469458b96aa 0x2a160e78df29353)) (q (w 0x31aa0b3c11302cd 0xcbc1c9810b02e2 0xb5406c823f06b2 0x37e46e9828305ae) (w 0xb541378a60847f 0xd645428bd91092 0x24a46fc823f0722 0x2a161298dd2847f)))) (q (q (q (w 0x8fc16f8a071a81 0xb345548094940f 0x19d45af833100b6 0x281c0cc820906b6) (w 0x13645428395121e 0x8241ad8d4109ee 0xb7c17f83031be6 0x325211fc929047e)) (q (w 0x8fc4f94a07876a 0x37a414787ae847f 0x24a433785e1047e 0x2f644248a60847f) (w 0xf12554c26f0f5f 0x19e42fe83df0f92 0x17644148871010a 0x27ac4f1889712ba))) (q (q (w 0x21cc41389f112fe 0x71c0d28c6b158a 0xb5c16a80d90f5e 0x96c26d81711552) (w 0x364c11f84d91252 0xf164948a850386 0xb5425d81c71cfd 0x176413782750fe2)) (q (w 0x38dc387864b0c9a 0x37f44f58a6112ba 0x278c4f8890312fe 0x21cc4338849104e) (w 0x27cc19c875717b2 0xf1411f839113ea 0x162e0cb858a878b 0x236c325856f17c9))))) (q (q (q (q (w 0x143c13a858b177a 0x29844ae8a090dce 0x27d46fe89eb117a 0x278c4f8890312fe) (w 0x212427b8df30436 0x1d5c5ec8d4110ba 0xbfc16f823f09b2 0xf164f983c50606)) (q (w 0xc822b7c3691d05 0x162e79780d916e2 0x26d445e80d918cd 0xa1c5ff889705ae) (w 0x25742f08a8504b6 0x1ebe3c18a29003e 0x236c45e8d1b0b15 0x25743c187551452))) (q (q (w 0x216c22d89b48b17 0x27146f986f51a7a 0xdb41b48a09112e 0xce42c58193032e) (w 0x1ebc1cb839102e2 0xf1411f84d913ea 0x129c33a8a3888b7 0x18bc33e458b9c22)) (q (w 0x162c4da8561022a 0x27ac4fa83471252 0x2f64437875710ce 0x216c02b89b48b17) (w 0x27145048a1d1d7e 0x27d426c8171032e 0xe54129801e80af 0x236c1b6889300ae)))) (q (q (q (w 0xc0c4ae8df30b16 0x178426c845b05fe 0x3d4c4f983c5047e 0x346c62e889680af) (w 0x2c4c5908c02847f 0x66411f43c5894e 0x6ec758423f82e2 0x13660858c5c88b7)) (q (w 0x2e4202bcf4b00ad 0x19cc00f458b8606 0x1ebe25385428c5f 0x1f261a381110641) (w 0x294a51ccbb70765 0x73c16a4a5385fe 0x2c6e181845a9553 0x85a02bc71900ad))) (q (q (w 0x198c43c477d8efa 0xd7c57a88311e62 0xccc030877c9693 0x198c1478e1f0bc2) (w 0x15c1af89291692 0x38c41208ac88efb 0x21344da4b4986be 0x27c44d189eb131e)) (q (w 0x1c94324867513c6 0x36640ce857f0296 0x38c4720835f04b6 0x1df412b82531bea) (w 0x15fe02b835f152a 0x15ec6118beb0e49 0x15fc0cb8f510242 0x1b3c16980c315e6)))))) (q (q (q (q (q (w 0x98c6fa8e411c02 0xe3c12982571c62 0x15c3be835f152a 0x269c65889b88243) (w 0x1ab4408885f0fa6 0x263c75f87230b8a 0x3d3c0ce82a30296 0x5c46cc87ef0126)) (q (w 0x16c03f8e4705be 0x4d42bd8eb28547 0x16c33a82a3032e 0x394c6068e47121e) (w 0x373c1818e231e62 0xd7c54a81211af2 0x2c22090c77d00ae 0x188448782cd1c4a))) (q (q (w 0xc0c7118e53181a 0x19d45a48d791b9e 0xa8e337835f152a 0x4841ca8f071c61) (w 0x1df4337835f0546 0x3074798412180ae 0x178415382450412 0x484337828f1c3e)) (q (w 0x15c1af877d0cd2 0x17c448586a48243 0xa8e50287211be2 0xe441218da71acd) (w 0x268c28089c4854f 0x64c4d2457f93e6 0x28745168ebf0ea6 0x17162bf8171138a)))) (q (q (q (w 0x17140cb81711a85 0x1716090801f0cea 0x1df65438d9d1be5 0x15c2e287d3911e) (w 0xbfc15345c5803e 0x1acc5de42a786d6 0xb7c5698a190d62 0x37ca358c21b1b5e)) (q (w 0x217421586b1054e 0x27143ab8b93143a 0x25fc4f989e313e2 0x19bc0908b1b1206) (w 0xa9e0b88057003e 0x64c51584a715d1 0x2e4c50e854f1d7e 0x5c41538675138a))) (q (q (w 0x171433785e10242 0x15c00f87d3003e 0x1a645948600854f 0x13bc279848b076a) (w 0xa9e50482a68b8b 0x8fc358c675131d 0x2a1c6f946b3832e 0x1ace58d86b3111e)) (q (w 0x1df43e9c197047d 0x1acc7548675131e 0x17841538a2d0ea6 0x48402b801f0cde) (w 0x15ec2a140578e32 0xa9e1b78e628243 0x174c1ca86870e49 0x15a343c59106e2))))) (q (q (q (q (w 0x1ace02b86651e96 0x271a3bec2091c91 0x1712487c2571bea 0x38445e49a58bb2) (w 0x271e5048d40934f 0x3c435384d307d1 0x2ba62558c6d0522 0x22f254dc0f11535)) (q (w 0x2d264ba8b2985f2 0x1b6452882451771 0xa3c2ee8d3f1bd2 0xa3c5118b5296e3) (w 0x22f41a08e689447 0x2e464ba89f512ba 0x1acc2da8b49138d 0x271c5b8801e938f))) (q (q (w 0x1d5c3d88b90938f 0x2f324e3c9c70d66 0x27aa18fc555063e 0xd947744b498cde) (w 0x34dc5284b71866a 0x4c402d8ec9039e 0x387c19b836106ca 0x3ba25c8c28f0422)) (q (w 0x6aa106cb71041a 0x2dc619a8333051a 0x2ede4a78ed91305 0x13dc28084ef1235) (w 0x107e06c841e97ff 0x22ec45f85d91759 0xff420d848b094e 0x161c63585490a8e)))) (q (q (q (w 0x1d4c06c841f1e56 0x2f644248835145a 0x307625186a6883f 0xc52633c2f91431) (w 0x6de65381b3036e 0x259218ac1851e05 0x161c2a34c95830a 0x36360c289709a87)) (q (w 0x1ac26c9c36716e1 0x15fc5c94dcf877a 0x1fc3ad4dd38b6a 0xb7c126824b05b6) (w 0xce40e78c8d10da 0x8361088335041a 0x15cc2638c671179 0x2e4c37a842b0eb7))) (q (q (w 0x16944e8897f12ea 0x15fa633c7571022 0x263c6338515083e 0x26d42c385490832) (w 0x5a45dd8baf1a36 0x1bfc2da86b301b2 0x107e4ae8a2d0ea6 0x1d7477b846b011d)) (q (w 0x39c3a587430f8a 0xcf45de408f8032 0xbe4734870515a6 0x154445e87570f62) (w 0x25fc4818b9308d7 0x2ef431885fa8a2b 0xc9419e833b040e 0x14ec05b83b517da))))))) (q (q (q (q (q (q (w 0x122c3c7874b09e6 0x15fc5ff87c30f8a 0x145427b850b0a22 0x28d477285158032) (w 0x16d44da8ed9023e 0x1144e8897f1206 0x1d5451688070ea6 0x257443988270f06)) (q (w 0x1acc4ba89d3041a 0x6405b873c8ebb 0x15940b58bed133a 0x236c68d833f1c9e) (w 0x1d4c4e8897f1206 0x1d6a2b2c95d145a 0x263c2d28565027a 0x153c21585490832))) (q (q (w 0x27444bf8b930dea 0x14b43ab8811008a 0x17142ec8b488833 0x13dc2bf893713e2) (w 0x83420f875d0832 0x2f644398849104e 0x1acc4ba86ff0b6a 0x3232106c9e313a6)) (q (w 0x25d45b883391652 0x11ac4da44198d66 0x1bd4215897f1206 0x373c270441f9726) (w 0x151c24584a91346 0x1fe45c9854f083e 0x25d42da8a09145a 0x10644ae87ef0d66)))) (q (q (q (w 0x278c00f89c7041a 0x36427b89a4841b 0x2e4c4f58849104e 0x19bc5ec887318d6) (w 0x2e4451589f11ba6 0x7c4e381290262 0x83408589e313a6 0x36428a8a348833)) (q (w 0x1d4c4038755104e 0x1e0c4398c6b1dca 0x1acc4ba85b5145a 0x1144e8897f1206) (w 0x107e08589b512ba 0xbdc05b821d15b1 0x32345f6867d05e6 0x4ac46d833f19ee))) (q (q (w 0x1d4c0b58019083e 0x10644ae8a2d18d6 0x240c3598975008a 0x42c4f189d112fe) (w 0x13bc2bf4419841a 0x28ac5c9441f89ee 0x1ac2235c125025e 0x240c4d1808f0116)) (q (w 0x3b9463589d112fe 0x28b43a9816b136a 0x2e4c37a85511a8a 0x32c20f810b136a) (w 0x10643f785b50186 0x3bd2047c01f041a 0x5ac28ac1b10032 0x1d4c17982f7043a))))) (q (q (q (q (w 0x31ac67b8c8d0cfa 0x49c46d833f145a 0x107c235895d011e 0x1fbc05780c30196) (w 0x1acc4ba85b50832 0x42c4e8897f1206 0x1acc4ba8185041a 0x132c6ea408f93e6)) (q (w 0x1a62106c4b50752 0x3a8a17bc1a5034e 0x3b644a644198926 0x8361068b0a883f) (w 0x11ae3ab87b115c5 0x25ca2b2c5cd16e1 0x33460f45c595c2 0x25c42e289768b9b))) (q (q (w 0x1d6e69a89648b8b 0x1aaa3aec2b706ed 0x37924d2c0c90196 0x28d64b289c78bb2) (w 0x3c02569c719011d 0xd042ed4ae1892e 0x3c449b4ae38f4e 0xe0c512832096e3)) (q (w 0x2c9a3dac7b50f52 0x65c3434a258822 0x2e460be88ac8d0f 0x263a5ffc6751251) (w 0x2afa2d9cbff0b66 0x16cc33485b30cce 0xe9c32a8c568b67 0x307e1088336957f)))) (q (q (q (w 0x36546c58d6b1851 0x1b1c60e4c57832e 0x319e3618c06983b 0x1aaa67bc66d0bc1) (w 0x150a69ac2910956 0xdd4039445588aa 0x66c06b800f0256 0x346ca8cc5180a)) (q (w 0x189402083fa80e7 0xfee20a85428083 0x3392312c48b1915 0x1bf2645c3ad086e) (w 0x3c45ea4dcf859e 0x1054098854897ab 0xfee1fd8ba29ba7 0x2c8263acc751745))) (q (q (w 0x199c5ff44118822 0x302422a8c749bab 0x2bac59d44558a3e 0x31d633480b295d7) (w 0x29f459084a71625 0x24b228cc51914ea 0x318c4fe492d8cd2 0x41c068803894fb)) (q (w 0x2ce43524039820a 0x135259cc6fb16fe 0x1aa2631c6c1196e 0x13b26f0c4cd09ae) (w 0x10cc2104de387ce 0xe541898ad09bd3 0x30406b4def872e 0x38f45508af09c23)))))) (q (q (q (q (q (w 0x390658289329543 0x26ea727c72f13e9 0x394e4f789951b0a 0x1072470c8e11375) (w 0x9c279441d886a 0x1cbc4f9402b8056 0x2b14044888c886b 0x16cc5db85b31db2)) (q (w 0x16cc08f8536911b 0x398e2458b68976f 0x39a65d78b8b176d 0x22ca73fcb43176d) (w 0x18fa41fcf37107e 0x32544c24e8384ba 0x3a860c28968992b 0x22aa61fcc3f19f9))) (q (q (w 0x227a751c8cd02e6 0x3c545c94ea982fa 0x3ac627b854f0b66 0x3ac6758817f1159) (w 0x28fa537ca6f1369 0x3b6c71c4eb38112 0x16cc38c4e398b66 0x393406f8a029db7)) (q (w 0xea42cb4a038b66 0xd0471c4ee9874e 0x16cc6074ef5823e 0x3bde5c58d84981f) (w 0x33ca780c11f1c71 0x2f645c98c8d151e 0x3a844d54c8d8b66 0x11a43cf8c5c99e7)))) (q (q (q (w 0x3145ed479f8b66 0x319437d8a410012 0x2f6e26684d70d4e 0x38e46c2834112e5) (w 0x3c0e2d98bd910de 0x28e2783c5b30c5d 0x3c0c3d54a399586 0x45471c47ab9c72)) (q (w 0x29bc4f54e39868e 0x2f64437898f14df 0x3b6c2a785b3086a 0x3c6624085d49e07) (w 0x17b60e185ed0db1 0x3c0a795c4ab0529 0xb1a781c5b31ea6 0x3d4a176c2ed0392))) (q (q (w 0x47c3d54f318b66 0x3d06335854f0f57 0x233459d83411859 0x30b6728854f1ad6) (w 0xf9c20f81711d39 0x122c27784ed01b2 0x1b747808341176e 0x153c71c8e51185a)) (q (w 0xc5c5ec8a8f10de 0x122c5db441f8b66 0x3ba4601854f185b 0x3d045ec886f083e) (w 0x107e2d98f031db6 0x1aac780c0c51201 0x2cea7a0c4ef1b6a 0x35ac08f8c390e26))))) (q (q (q (q (w 0x1c4e2d98e510a9e 0x2cea033c09700cd 0x1ccc4ba40979ca2 0x107e76d841f1677) (w 0x355a7a2c6030ded 0x1d5a5edcd6b17b6 0x1e9c2ed4f498b66 0x10e422080249e9f)) (q (w 0x1bdc30286a29ea3 0x1a941848f2a9eab 0x319663286fb0d46 0x3d5e389834711b5) (w 0x4ec6a98235172d 0xc1425580f501ae 0x17546eb8f411476 0x1b147ab81970dba))) (q (q (w 0xc5c2f0845918ca 0x3c1c781841f1ca2 0x65c74e40d79db6 0x1bdc6b583f1046b) (w 0x23225cbce51180e 0x39a444f8c5701be 0xd1c0b8848b1b42 0x35ac3898bdb1806)) (q (w 0x3c1c5cb83170a9e 0x1c4e76d8f03083e 0x354c03c836d02a1 0x1a6c07a80070276) (w 0x28ec18284ed0956 0x1b742ea8dd707ce 0x2e5c3628713032e 0x394476d831701ae)))) (q (q (q (w 0x1e67838f03083e 0x300c24585b31cfd 0xc2c59e8d6c81af 0x1e477480d68277) (w 0x3a3a03cc54f1e0e 0x236c61c87d30916 0xc5c2a78d6b17b6 0x35e2d98edb131e)) (q (w 0x22f4245817b1cd1 0x28ec44b84ed01b2 0x1b742ea8d7307ce 0x2e5c26b80d7032e) (w 0x1e439889c51e0e 0x3b6c2a7841f1ca2 0x3d5427640799e06 0x54626684d701af))) (q (q (w 0x27d476d80791369 0x393c4fd40799db6 0x107e2d987d687cf 0x1c4e5538e391199) (w 0x1c4a3ebc1771d51 0x1c4e28f8aa71dea 0x234417c8189187d 0x1c4c4dc88b112d2)) (q (w 0x1e428f8aa70a9e 0x198c4e941898b66 0x2b0c2458b69139e 0x6246f689af1312) (w 0x1e428f854f154e 0x1cbc35982948313 0x2b0c4ed85ed0956 0x236a14ac5b30386)))))))) (q (q (q (q (q (q (q (w 0x17b62d98e390e32 0x17b421a872f1259 0x198c32689b28bdb 0x184c30889b512fa) (w 0x1c4437686b90d6e 0x2a3c42e82ef0bf2 0x1acc5ec87571272 0x23444d8872f068e)) (q (w 0x108c2f689b91162 0xa546f68b211e0e 0xc5c2a7851f0312 0x6262d9807909ee) (w 0x2e4a14ac97b0f55 0x13dc14a89ab1d42 0x25aa14ac5b312f6 0x2b8c4ba45ed9dea))) (q (q (w 0x25ec33185ed17b2 0x26d22f6c54f0b66 0x153c14a85ed0cc6 0x35b214ac18900f2) (w 0x3b6c4e245ed84ae 0x2f644378a6e8bf3 0x14aa309c5b30e62 0x1e40c484d11dd2)) (q (w 0x220c7418eb08d6f 0x5a419c80df126a 0x204c51487550bb6 0x5fc08f85c11036) (w 0x1cc427b854f115a 0x3b6c30945db8b66 0x176e2fc854f0bb6 0x176c309cedb1369)))) (q (q (q (w 0xa5403c81890d6e 0x5fc5c941899e62 0x22f214ac5b3115a 0x16cc5c985db82fe) (w 0x3b6c7278bd88d6f 0x23844fd8e5310de 0x198c4fa46b98b66 0x147c6f686b90e27)) (q (w 0x6244ef80790a9e 0x17847318c348d73 0x5fc5e1472f93de 0x27bc201854f1862) (w 0x1d5e2d989951376 0x16cc3ab87191e29 0x272c38988c309ee 0x1e603c81890d72))) (q (q (w 0x16cc5b4847f11b1 0x6262d98bd910de 0x233c45682f917f5 0x1ae62d989651326) (w 0x122c27780d91e79 0x16cc51687530312 0x25a45eb88d08e27 0x1edc38989b91162)) (q (w 0x1ae635c85b30f06 0x1ae40b88f191101 0x16445368a650a9e 0x25d235cc079062e) (w 0x1ae476d87139caa 0x260c6a488ce8d73 0x5dc4694757930a 0x30c218ac31512d6))))) (q (q (q (q (w 0x1aaa3d5c9c310c6 0x204e2778bb1018a 0x21bc40b8f350f55 0x153c2d98bd9145a) (w 0x21bc79087aa90c7 0x153c43185b317b2 0x26d476d86b91562 0x29cc0b446b99db6)) (q (w 0x2d0c3d548638b66 0x3d4c35c47ab8b66 0xe9c60846b98b66 0xf3607983cc91c3) (w 0xc841378e0d1545 0x7c6c288090eaa 0x1a941668b38925b 0x299430d8cb30bc2))) (q (q (w 0x1b0437b8e510f12 0x3d4403381b492f7 0x67c1868c610ce6 0xddc1198a430882) (w 0x13342cc8c6f056e 0x10745bf80d70956 0x4dc36086f70f12 0xc5c03c86b912f6)) (q (w 0x19c38c809680cf 0x1ae44bd88e10d82 0x2402033c5b300f2 0x17846d586a50956) (w 0x19c665861b1966 0x1bdc7288789062e 0x19e03c86b90d82 0x19a0dac73912e9)))) (q (q (q (w 0x296419240679e62 0x16342c4886486ef 0x300c7958d3e8d73 0x2b1c359801f0ce6) (w 0x3b6c78983170d72 0x24062d9807900ce 0x1a8a4becd3f003d 0x19cc2f08d3f1e56)) (q (w 0xc5c4efc01f1397 0x17824fdc5b31e26 0xe9c3518a6d9472 0x32ec0204a738752) (w 0xc0c66a85cb0332 0x342c3908d67072a 0x1d5452783210672 0x2edc2018809100a))) (q (q (w 0x16cc1d3854f023e 0x20162d9897c8e43 0x98c00f86730e41 0x9bc0d683210672) (w 0x2edc4048755100a 0x29cc24589b5023e 0x31b41e6898f13d6 0x2404470813713f6)) (q (w 0x107403c854f1db6 0x4de2d9831700ce 0x3c4c56386b313bd 0x1e409b85911db6) (w 0x4de2d9831700ce 0x10764c287351325 0x7ee31481fb0d11 0x18a62d98b430ead)))))) (q (q (q (q (q (w 0x18be2d9862f1805 0x18a44da8ac70311 0x2994563862f0916 0x4dc2f980790a9e) (w 0x29b440941899db6 0x28ec11f85d48c53 0x8fe18b85c701b2 0x5c42ea8d731101)) (q (w 0x30c44048a29047e 0x263c4f589b50806 0x153c76d818911c2 0x4dc36385f300ce) (w 0x2b1c73f418980f2 0x122c76d89b50b66 0x1b1c18b854f0c52 0x1e40c485950b22))) (q (q (w 0x1c645634137826e 0x6242c881370d66 0x4de2d9807900ce 0x2b5a0c4c1991e31) (w 0x4da11fc6e30dc2 0x20fa09bc5b31ea6 0x13b2314c1711cb2 0x186c30283b3099a)) (q (w 0x28146ac85e1087e 0x31941848df11e1e 0x1e2472886f716fe 0xc5c03381370d82) (w 0x1474532406780f2 0x181677c8964826f 0x18be4b28bf91159 0x26245618e63139d)))) (q (q (q (w 0x1b8651789748d13 0x1ae2371c54f0f55 0x2b1c37146b98a3a 0x1e40338edb0d72) (w 0x1ae633186b88dc7 0x1b8c35c86631389 0x1ada35cc07900ce 0x153c76d85b5158e)) (q (w 0x184c35c806709ee 0x234c08a892c8d6f 0x16cc28f89851386 0x1b8e78f85c08d73) (w 0x1d5a38cc5b3036a 0x122c23f85351dde 0x7c33985e10d46 0x3b6c38c88110ffe))) (q (q (w 0x31bc19c86b909ee 0x1adc28f86c109a2 0x16cc2a7807900ce 0x17847658dda8d73) (w 0x272c33983050e43 0x1d5e36081551e26 0x17843d5c61d1c75 0x1ae43ab801e900b)) (q (w 0x16cc35b8079062e 0x7c33987208d73 0xb7c17389391db6 0x170440d87b70f8e) (w 0x13dc2a7896914be 0x1b042688c6f0672 0x22c4468818b00f2 0x1adc28f86b91356))))) (q (q (q (q (w 0x26d2390c5b300ce 0x1adc35c872102aa 0x399c40446b980f2 0xce41b8853512de) (w 0x2a5424582df0806 0x2b0c56589cf116e 0x332c4df89af1312 0x147c03c854f0d72)) (q (w 0x16cc03386b70a42 0x7a033c5b31ea6 0x241c46640798b66 0x1ade2d9896512e6) (w 0x1ae62cd8d6b18e9 0x35ac2cd86730165 0x1d5e3eb8ea28e43 0x1f1e4678b6911b1))) (q (q (w 0x2ca3ebc4cd188d 0x115c3e348138cde 0x1f1e2d98bd910de 0x26521f3c43507cd) (w 0x30d424587c70e5e 0xf9c39085e10fae 0x166c6b5854f0d72 0x1cbc35c89b48e5f)) (q (w 0x166c6b588128e5f 0x2cec5ec472f8e5e 0x373c0ee47c78b66 0x8cc0dc824b0c4e) (w 0x184279833106f6 0x3b9c09a83d700b6 0x2cc28f895d19c2 0x147c04b869f0d8a)))) (q (q (q (w 0x19c3908c390956 0x1ae42cd872f1ad6 0x39440a88c668167 0x3b4468741518a3e) (w 0x224390c5b313d6 0x263c46d88970faf 0x2cc0cc89b513ea 0x1ae40a88d5702e2)) (q (w 0x166c397851f1ad6 0x2ce6b5859b1026 0x54614582091215 0x340a2cdce5f1ae1) (w 0x3ca431746b997c6 0x544199472f930a 0x3bdc0b54151866a 0x122c5d448138b66))) (q (q (w 0x24062d984ef09e6 0x75e0eb80f316a5 0x31f403081250355 0x6ac198492d9c3e) (w 0x2f8c35c8a37024a 0x38fc0e882d48d73 0x2da44f541d1851e 0xf9c2a7898f12fb)) (q (w 0x178422c8c350916 0x3b6c4da8edb1e0e 0x14dc43787c69313 0x2ce434f83330216) (w 0x178435c8bf70916 0x31ec37b47c78b66 0xce40a78e9d07e2 0x394436e854f0f8e))))))) (q (q (q (q (q (q (w 0x3a623e3c5b30a3e 0x1aac2778db504de 0x2da4439848b0e9e 0x153c3e389ef1296) (w 0x147c72886dd0bc2 0x25744c7801f0b66 0x3b6c783898900ce 0x27d23e3c5b30166)) (q (w 0x34ac5ae49bf9676 0x34d44968677029a 0x1f1a0a6c5e1079a 0x394436e814d137e) (w 0x19c4c4895d0a3e 0x5360598edb1e0e 0xe5433b8d230d71 0x39440a6835d032e))) (q (q (w 0x3b6c4ae8a570a3e 0x17844c480670166 0x1b8c4e2414d9e0e 0x26fc2d98a2d102e) (w 0x122c4be46e389ee 0x26fc77486e31806 0x3b6c783814d131e 0x52c1ca46e38a9e)) (q (w 0x382c69181510f8f 0x1b8c494835d0d72 0x295c0a68597075e 0x3b6c059806712ba) (w 0x262478385e108b2 0x16cc00f866f0c26 0x13342688c028167 0xa5614a8984829b)))) (q (q (q (w 0x25722cbcf151389 0x25f603c86e38cd2 0x3b6c4c7498980ce 0x25bc39b86889397) (w 0x25ca344c9af13b6 0x333a466c8cd1d1a 0x2c5c35587a301b2 0x153c5b4848b0f06)) (q (w 0x26e44f6896f8b66 0xba44b789ea935f 0x241c4f649cf8bc2 0x1ada4edc5b311be) (w 0x1a2438989db139e 0x16cc62646898a9e 0x273e2cd86aa8d6f 0x3b6c2c686891369))) (q (q (w 0x1a260598f071396 0x24e446489071285 0x1c4c4e5854f0d12 0x3a2a344c5b31db6) (w 0xf84285886f01ca 0x2e4c5ec8c6b1dca 0x233c08985b30d06 0x26144c389831326)) (q (w 0x21bc5da88da920f 0x2ac44f585b317b2 0x24d4302890693b7 0x181655884db130a) (w 0x3b6c30289db1369 0x3d4c2a7868b0d12 0x25bc4e146058b66 0x286c79a46899356))))) (q (q (q (q (w 0x153c5828689120f 0x1cbc2d985e11562 0x16442ca854f1db6 0x18144c48367152a) (w 0x3302397cf070166 0x11842858d850232 0x2f643418b9310de 0x24f449d894316d2)) (q (w 0x1cbc49c89351292 0x2ac4345854f09b6 0x2a5466583d90b22 0x2cc302898906ce) (w 0x1a0e2d98f530b66 0x24ea397c1851391 0x614344496f830a 0x2ac42ca8f070bc2))) (q (q (w 0x25bc1748c95152a 0x1a0c4c483670e5e 0x3d4c05986050b22 0x3c84341496f8b66) (w 0x18142c8896f12d6 0x16cc48346058166 0x84477381aa8d07 0x12ac34f86210666)) (q (w 0x14ac601490786be 0x19cc0a68c6f120e 0x18141af8a9514ca 0x3702295c0b31312) (w 0x25be1af8d6704c6 0x7ec133826119b9 0x392c2cc8439087e 0x29942f0814d0cee)))) (q (q (q (w 0x7ee059835f152a 0x9862d9852b003d 0x3d434f8ee70665 0x13cc255835f12de) (w 0xea41e586651472 0xd7c54a83a71642 0xd7c59f862084cf 0x25bc48389ce8a57)) (q (w 0x99c2f08edb0cee 0x9841d388e11642 0x18144c4835f152a 0x16cc5ca42618166) (w 0x16cc7a9826084cf 0xfd458a860c84c3 0x1a7c761859b01ea 0x52c49783330d3a))) (q (q (w 0xd7c4b786c9169a 0x332c33283cb0b22 0xa52306c35f152a 0xa564c2841d1e52) (w 0x107656386831275 0x26bc3448ebf10bd 0x166c16f84f7083a 0x904356869f1af2)) (q (w 0x3b6c33b8ac712de 0x64c1cc8333052a 0x153c5a681710296 0x16442ca835f152a) (w 0x98430685e11c96 0x16cc4c480b30c0a 0x25ea130c5b31ea6 0x7d403b42958a3e)))))) (q (q (q (q (w 0x166e3178984883b 0x1e7a302c8cd12d1 0x92c03f81531da2 0x54e2d981b51dba) (w 0x34dc1c1807f0c09 0x206c3db815305be 0x27140da8ebf0e32 0x54e2cd841d062a)) (q (w 0x2b401281f90d09 0x242c0cf841d02a6 0xebc21c844109ee 0x25c19c8365064e) (w 0xf1c52b8c6f0b32 0x19a433985e11a7e 0x238436089890a9e 0x7c0598261052a))) (q (q (w 0x37c463940258b66 0x16cc7a9802482a7 0x3b9c07a8cb2804b 0x133406b444194ca) (w 0x11044708c6f012e 0xc2460683991566 0x32a43c486f716fe 0xd7c3408a95087e)) (q (w 0x1b044c4802502aa 0x2ce2012c0b304c2 0x32a437b861b0bc2 0x35e3608367152a) (w 0x35c29e85dd003d 0xd9c54a8ccb0b2a 0x1f1c1cc40d78b66 0xc241518c0d04c6)))) (q (w 0x2df437b861f01ae 0x2a546658ca91d4a 0x164c2c883670f2e 0x98436080250b2a) (w 0x1312012c0b31312 0x4dc63e8e1f079a 0x2f242f9881f14ca 0xd79a6a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(15,1425502),(17,127242025229758921382625287),(18,8966113035201688486070),(20,101167351849095),(21,118761685377159),(28,209530010094338696736556621852831749666599765115322385),(31,954875282531164297),(32,41210936217154976201204749689232162950),(38,1121529912375042229),(41,126033247002113479417102347),(43,9150620994589386866782),(44,497712046973484638866670493838),(46,6494024117452704669832),(51,8966113035201688485947),(57,2821383227403813894025884721805609975646650507),(59,76473745663680668939780273),(60,174),(61,544755278406032920444406988938),(71,614090803521052000414520320094),(75,9187577558973267247304),(76,14362787991),(89,9298253509369731408078),(107,5132063721433940649216470244876471),(119,118477903405421912725274630),(124,12618090910408166268998),(125,1099011912359174291),(144,1139534415481422026),(145,1825580289944514897476308764278790),(155,9335079445721964552407),(156,1026944424327389391),(157,1121515067424448672),(166,8486497687635838484680),(168,73450656103665879947215002),(169,76473745663674068514472104),(170,139104932995265),(171,6789212565475876470904),(173,8301994203254759858316),(178,36572035410388215885144078),(179,2170450587824128617940608870432782),(196,1013428676904624273),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,14905419600110310195234),(217,92918531571846),(218,131954281291873),(219,9150449852303505703046),(226,194621209362531),(230,76473708734137883092770989),(232,616567590331079147607972741289),(235,8966158069546815512711),(236,37783211921949165929889821),(237,1035937327380496551),(238,55012618834602977764950150),(242,1000363755031125274863698772038),(253,22655985237713131928698358881448483752633961922716),(258,19949416044135956002979846),(259,1342130966025822218),(262,599232500292500697545736077446),(263,8154424767462272884882),(267,1053937981860438154),(268,1053944578930204810),(274,212523165492200682788326650029407069528578917757329434),(277,76473524077542662844252320),(279,58491143595840572172139106089577463840),(282,9187505493131415527581),(286,1135026965348057115),(287,25577717216070220029365154163137664180975942377482),(305,9335151511563211866289),(307,576511335945879578),(308,76171513983568989845381297),(309,106114953126033),(310,8855504605810728960144),(319,11289920813158069854226),(320,282270278373146871828672757766),(330,626472924476845015610620043456),(331,1089973376620331187),(332,1089971177462849682),(333,599232499111769452597506064552),(337,626471413319574983329378107560),(339,1139516820207960209),(340,136351656190009),(344,102816753819818),(369,13208386729564038815814),(374,11437526317883373985814),(379,203417369329699),(381,693282995252667918627511648273),(382,614054529363309102598229131288),(391,136352328261814),(393,136351858475181),(394,123158188490785),(399,2596457949339663019896917323120672),(421,114859759342597481028821024),(443,1292565532004139034),(447,1121523863249158325),(452,14362787863),(460,1139516821147566234),(462,355821206349496334),(464,194621209395299),(466,14794739153262386675778),(469,1135044011537080521),(482,4929207435027467398317500863725768),(483,1139544311555875029),(499,138555110064257),(500,9150593985088197378198),(505,53198934889708114599313542),(508,15637487750),(509,8634067138824709456011),(517,12175256455500821782538),(518,12175328513094859710474),(519,12175328519691929477130),(520,68917073739274662092333259),(523,42041866003515193329132112970132127888),(524,111829881547431942942285874),(526,76473745663680668939722921),(527,576514084792041504),(535,1058448728716075162),(538,136355549028477),(554,75264266360668039331635410),(555,1558314196654506013),(556,133605831188693),(557,8929061902373466005673),(558,133605831123122),(565,5131994362031248947700329339093024),(568,14610253696477514235920),(571,9335151511563212128460),(575,104575551798932480008347677),(577,74055672631994578025996458),(588,38689869442725882091987023),(589,12470404365078758055954),(590,12470512451469814947858),(591,12470512453668838203410),(600,8966135553199758000274),(601,599233709255209296722970951818),(612,130568268577384601418874900),(618,1139547611231649980),(620,1288114710880976913),(623,316941969976585272188394233888),(628,316949224343168704206558650393),(632,74055672591451736891768982),(641,131955757424729),(650,16616688715104353277841031299877453839),(652,5132063719016052093979966962327752),(660,9150598488137800417440),(661,76472601740338977031028882),(663,76473450488742895968469198),(664,1040449725516931207),(677,59485386955573298367115124578332491842),(690,6936818045462168944774),(692,123314123386407213708361757),(695,1013416031379955869),(696,2028478672963555933725056765018140),(697,2515266406971510306941989988876316),(703,1117024664017354841),(709,8929264569304701395113),(715,138554573062273),(718,1094495120471548054),(721,563013731606028348),(722,12987052816778052313120),(723,38689205310393581574504470),(724,34760233285634986286137366),(725,57491443542417847953778846112267059206),(726,1558304301049856011),(727,12322888959833724805134),(728,3209985700644520198158),(729,95),(732,16175120611),(733,118761685434439),(735,116009685147786),(738,503678055741847056802576998222240935002176),(739,32342160285471893740584982),(742,116010826260627),(749,16106922017),(750,1859759),(751,1099011915513651410),(752,15705358563),(753,136355885244595),(755,1693423836756484184),(758,1121502421832769696),(759,1094502817254269082),(764,1835104),(777,1785946),(778,1085473625686147217),(779,108816532174561988472799270),(780,869297544769175725),(784,1139516821147631786),(786,13651540937845836177511),(787,1080992019110232232),(788,1008912432020971553),(799,1687726),(801,130305953980587),(802,5132051341127000919071551087108270),(807,32947139636544433371283490),(808,1639378441399271468),(809,15975398314778928013338),(815,1135039063399416012),(816,1080994218401956012),(828,15089733922307694616582),(829,13688002049638943612954),(830,4722789854223926640666),(831,11806479223652350337056),(832,1139544861982597307),(834,1139547611231748280),(835,1139539363686260893),(839,940873120095320660024565923891),(856,16107561038),(857,1116998822741934174),(859,544971292731113504),(860,8965964399368870273158),(861,36272091640008663909163026),(862,12322848430735546228806),(863,921139219441970303187357696050),(872,1026942225773822109),(873,1135043461982863540),(874,1117027414004367540),(875,1135041812513849524),(876,9298276039463032750258),(878,1026944424931295389),(880,1080969474154668091),(881,12483682362),(887,8412728726288929980573),(890,4464548966684519170080),(898,96718788228419618550841369),(900,1139547609687875765),(902,4237315833064303522959802078134545244209348674),(905,136355549544577),(907,837755298705260571),(910,12322906976431257542726),(912,39881586497183740525480075285378605070),(917,2914918868503589240846),(918,28455207006),(919,1117015860943790113),(925,14905550244087023272000),(926,14351864145614343323654),(927,13651153631026661179442),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,2312442300355490579888528234397714),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,12886179873),(940,30225064172449968842620944),(941,8486466157489234174016),(942,7084401006901038776476),(943,3481873),(944,38689869402176441069002778),(946,3449113),(947,3514649),(948,3547417),(949,3209985700644520198170),(950,3416349),(951,3514653),(952,3547421),(953,3383583),(957,73450729886136926427553966),(958,8412557569709665771688),(959,14794739135668052885538),(960,14499591248083033849922),(961,28992077918),(962,14757976291497346859072),(963,1751932143837470730),(964,1139547611231617208),(965,8966176069101918019757),(966,3219787),(969,9335174029561080512725),(970,282280554095039643588122443794),(973,3350835),(977,3547447),(978,16107405345),(979,3416379),(981,75264635322574957832405161),(983,1094495670428688586),(986,8681324441756734285428465414176794),(987,3547457),(988,3252579),(989,2028448957264014187361744988487686),(990,3252563),(991,14647165200672710262850),(992,1094498968963309715),(993,14942313105852063088706),(994,15052993570294320398402),(996,1414199006430904349),(997,3187019),(998,3285347),(1000,3318091),(1001,86447051553017398090276943),(1002,626472924366164552817562976456),(1003,39881586497183740525480075285378605073),(1004,1135041812513849533),(1005,3514703),(1010,3318097),(1011,3187027),(1012,3285357),(1015,131951194357894),(1016,4722888963654916227154),(1018,3449175),(1020,3514711),(1023,3383643),(1024,8929070911221921120426),(1026,75264635336085756714516649),(1027,3514715),(1030,69521167673662056447795350),(1031,810742502202245148),(1033,32342160285471891928596494),(1034,2596448045819348736855267885908000),(1035,3514721),(1036,1116972981198831736),(1038,1053941280395296874),(1039,136355885326525),(1041,224308023345251),(1043,3449191),(1044,38689869460746878073749542),(1045,2170475350252355925755882562535503),(1047,1288077325875019802),(1048,9335169527061702738093),(1050,3416427),(1051,3481963),(1054,1974499),(1055,15033565217),(1058,102816485294234),(1059,3210003717241516040217),(1060,3416435),(1061,3449203),(1062,284758853980834210783664201807),(1067,297140974714950986839901093940),(1069,563003285842886688),(1072,436896997308579865),(1073,2066283055127843782678),(1074,131955624083656),(1076,869290946961080477),(1077,38688983926947801589170246),(1078,4722789856972772868128),(1079,3416411),(1080,4722789864667475001361),(1081,28186771550),(1082,100949254004974105169363023),(1083,76473745663678469782593736),(1084,8633945524040772264110),(1085,2842959),(1086,819754099772031030),(1088,10470162465),(1089,1121502422705299632),(1094,539804123670973337397513945110),(1095,1139516820879220896),(1097,106114483200145),(1102,623991300930593783970790047776),(1105,98967590600728),(1111,1630433370859986986),(1122,8855450582408893153424),(1123,986394433816969373),(1131,1035930179346415643),(1136,1008927827197239452),(1137,133605831155925),(1138,824241204979908742),(1140,981904030141407378),(1142,837768498281513018),(1145,927840490828922958),(1146,119856431841313),(1148,981883686357368922),(1152,534855082268526168386226962446),(1154,8412728729038447386839),(1157,1026919683100868776),(1159,4624867291314158446380171568472236),(1161,120960977551507),(1162,3247018808625516978190),(1164,119861331779735),(1165,1753174),(1166,2596388618048186549767876863672352),(1167,1094478076094881962),(1168,9335174022963675136160),(1170,1013430876330262673),(1171,1022435325195247754),(1174,8965964399369407144070),(1175,1094478076094660755),(1179,8966144560948835467414),(1214,1523770),(1220,8966113035201688486074),(1228,1966315),(1230,14315123807345938333762),(1234,133605830647955),(1235,16106840087),(1236,1008892084880678937),(1247,138554572800129),(1251,109412029908202684592807978),(1253,1687630),(1255,8966135552100313743542),(1259,3813556050980778230162225634697355),(1266,8929260079443331440723),(1278,1094495120471548102),(1279,125359158403281),(1280,2629919),(1281,38688024574643932191997977),(1282,1139544861915488429),(1283,118761684787223),(1284,136355549806681),(1285,1121530462131069129),(1286,3449209),(1287,1008908577555570715),(1288,12987084341976047943712),(1289,1585320401054597185),(1290,1035947773545725979),(1291,38689205292379183065022486),(1292,4722911482202540408888),(1294,4722803383716452892704),(1295,869297544769192109),(1296,72538648572195291275821096),(1297,73450729886136376067539078),(1298,75264044999738604926918859),(1299,1026940026280878283),(1300,3547423),(1301,1080983767806124125),(1302,28723642462),(1304,101167351095319),(1305,1288079525166710798),(1306,7342742365850772844723108072390698),(1307,1094477525801844870),(1309,118211527385238),(1310,102816283074587),(1311,1288082823433101326),(1312,837771247731761298),(1313,139104596893867),(1314,8412728728488691105946),(1315,12876277769596593307714),(1316,1139547611231568050),(1317,986391685037965469),(1318,1139513522008596634),(1319,3481935),(1320,1094477526137757862),(1321,869295345544462493),(1322,139104597278893),(1323,1121529913046163637),(1324,2580767),(1325,1008911882130563130),(1326,9335151509361906786461),(1328,916151800548492188690220367922),(1329,76169447916704787734986908),(1330,1139536065151606984),(1331,1139531664957218976),(1332,1139531116141191322),(1333,9335079445721829867674),(1335,104580938887782969943646267),(1336,2810167),(1338,16980418780),(1339,76472860111866094232944800),(1340,2810143),(1341,28413003779752411122581526),(1342,601708682971479263127449272524),(1343,2547999),(1344,10588949044705714552854),(1345,1288114711418036256),(1346,1080970025522045103),(1347,1139516820342284448),(1348,1040432131183337622),(1349,1139536064883155144),(1350,9150593984536427307062),(1351,3416445),(1352,1139534415481012378),(1353,255042247670909129261018431505),(1354,16980418748),(1355,133606032556210),(1356,1139516821147631770),(1357,986407080079843475),(1358,8634085096041432768608),(1359,3039519),(1360,34758831188952601950634006),(1361,1139547611231699122),(1362,2842967),(1364,828762948696924329),(1365,1139547611231748312),(1366,2744607),(1367,2951834874649145196561),(1369,103366643761299),(1370,68917073748281311054004381),(1371,594273482005040897666716975118),(1372,72542670448848202592682128),(1373,76171514204269013838307544),(1374,539802914745270831757384581259),(1375,9335151508814030446797),(1376,990912328639307915),(1378,576512431497592846),(1379,136355549806721),(1380,869297544702107818),(1381,16711983288),(1382,1135043461982617789),(1383,8634062630277010899082),(1384,9298010295746184970396),(1385,74961887142613322904117342),(1386,102816753819802),(1387,3122240455364105195389349438561857214248787978),(1388,2028404384168011861222355525255174),(1389,136343804387383),(1390,14020088509751603503133),(1391,1094502817254269129),(1392,19109680895795185690677187267669344262),(1394,9335079442422691348680),(1395,986406529451647123),(1396,9150679558429120848019),(1397,5111783787408652626005326196048072),(1398,1540279456911474743),(1399,73148055839996933675016393),(1400,11585073225236054728730),(1401,1103514963975757970),(1402,1085473625686335657),(1403,13355960682153647882282),(1404,4612109392530448465962),(1405,9335169527061300125869),(1406,76473745663674071132086487),(1407,108208048306936699987705926),(1408,76473708738656327737770163),(1409,1139544860908855483),(1411,68917073721256414755258518),(1412,8486470663288824971407),(1413,8486470663288824971398),(1414,1013428127551529110),(1415,1094495120404332698),(1416,1103514961828012178),(1417,1058469622188753101),(1418,118211594215559),(1419,8412710711340798935190),(1420,972895731106144403),(1421,8929093428670369226921),(1422,1103507267595632840),(1423,9003105606939157643476),(1424,1026944424662982860),(1425,968389382498336903),(1426,564568668109027016408521334934),(1427,1121521666642092236),(1428,131949516038201),(1429,136352328261805),(1430,120410617782426),(1431,9298023808193931870364),(1432,1026944424931451080),(1433,113643749955257344492765209),(1434,981878737481195666),(1435,1139540462862344349),(1440,106115020226720),(1442,1139544862318362829),(1443,2028404386284037923462673126735878),(1444,16107561066),(1445,1116994424628740273),(1447,1819518574713471015),(1448,9298280542513307254996),(1449,1094477526070509718),(1450,123709555318944),(1451,1117016417008984224),(1452,7261870236196289693586831184281622),(1453,103366643630131),(1454,1094477526070542490),(1455,869297544030929050),(1456,106115221528736),(1457,123709823721632),(1458,139104060407869),(1459,9298023808193931911324),(1460,4722848418613416312911),(1461,990912329109119178),(1462,6899906535768877908119),(1463,118761684885527),(1464,73450656243292862095245459),(1465,98416425255046),(1466,1121530462131003561),(1467,76473524289237686672859340),(1468,1094498968963555482),(1469,1139544861244612796),(1471,136905573990569),(1472,118211594494102),(1473,4722803382067185033238),(1474,851278746333962378),(1475,1288077324331466777),(1476,1094498968359362743),(1477,2842911),(1478,1012721393541574235948188811274),(1479,1013430876196315281),(1480,113254932684833),(1481,4722803383716721393696),(1484,563003285842837578),(1485,2028466290842674116885172300431366),(1486,1292566082363932698),(1487,8265010640916843823248),(1488,1121520016703504534),(1489,8634067138824709456076),(1490,28411823044005510519111694),(1491,11806479192865420607517),(1493,8855450584058294812829),(1494,7505387856700126030729720984199195),(1495,1288079525166710806),(1496,8966135548799832473746),(1497,2028466291749516060052333485178886),(1498,12765628834750780792861),(1499,1558296054712647739),(1500,134702725243050),(1501,10551960980964577091606),(1502,2454431560583041301546289728946210),(1503,8486484108109022879815),(1504,14020088512500852293692),(1506,316941969902793790644325449754),(1507,287236849347507371761057022026),(1508,1099011914909311159),(1509,118210788769875),(1510,14020088509750865256508),(1511,34759975017706602023297038),(1512,810745250980831265),(1513,1035925232752582790),(1514,69521315270132644193656966),(1516,27918336094),(1518,38690238350587407785787421),(1519,1288079527045734425),(1520,10551960978765352484889),(1521,846779546028187787),(1522,4722929496601989464156),(1523,123709823844433),(1524,1094498968963571890),(1525,130306826453197),(1526,4722789854223926706202),(1527,4722789853673566847002),(1528,4722789852024635015190),(1529,38690090763120168722120729),(1530,8633918497494601515146),(1531,118761685926023),(1534,62870636635062723996123271),(1535,1966287),(1536,119857236893723),(1537,8486475169637500305608),(1538,1121523865061089449),(1539,616567892894588977933727752392),(1540,1121520017039089872),(1541,12765709907790410670109),(1542,1067478468093370536),(1543,562985691509030944),(1545,73450582456316567458594962),(1546,130307229155533),(1547,8929066404873044705419),(1548,2515308503280075497729613917339700),(1549,13208413748962376736809),(1550,1139544310817661106),(1551,842270998598467723),(1552,1121530463808970968),(1553,599233709292125307270466224332),(1554,1121502422369616022),(1555,1139547611231781084),(1556,1080992019110232231),(1557,623997044361407791257462669479),(1558,1558361475721683003),(1559,1085491220019650705),(1560,1558296054712582203),(1561,1666447868389384242),(1562,9298276039463033012434),(1563,891425031574011810672575840326),(1565,1288077325875019790),(1566,2312442310028077872559061452996626),(1568,1139516820946133137),(1569,986403780672577675),(1570,1396163716999209010),(1572,1121502422705299616),(1573,123708816728209),(1575,1026942225639629000),(1576,106114683740217),(1577,123709354016928),(1578,869297544366366874),(1580,12507189738243388162054),(1581,1396163716999208998),(1582,1288072926284955665),(1583,103366643605651),(1585,76473745663669672883962017),(1587,5050921702712394336472547949453512),(1588,792729753094307879),(1589,576512431497625622),(1590,1094493471136735379),(1591,76473561110659443088392348),(1592,1139540462862344379),(1595,9187573047126564462797),(1596,8929066404872709161106),(1598,1094478076094898330),(1599,28411823044005510519136270),(1600,15975456864322930016288),(1601,106115489857593),(1602,1121529913046376658),(1603,8929061901822569136274),(1604,247617025176164644919093821506),(1605,8929291605748087439565),(1606,316950433453469273119349243936),(1607,1139544860908806301),(1608,9335169527061367455956),(1609,106115489988665),(1610,1008919579114192929),(1611,8892357587952868163744),(1612,1540294300318351379),(1613,2028466291749552967052931537059858),(1614,1666466560019808338),(1615,111829918476942290041921591),(1616,15369437304),(1617,1878064824006098994),(1618,11437499272096421175334),(1619,828762946549137542),(1620,1121521666105204940),(1621,1121529913046393045),(1622,10551947485560669921312),(1623,9335115471767922434203),(1624,827014676888993628745944915982),(1625,128107534688406),(1626,8892321555856643178700),(1627,9187577545776375972001),(1628,1288077323928805393),(1630,901329760961706433388141428779),(1631,869298093920854161),(1632,282280555275775397087943393298),(1633,851282596369686674),(1634,1139547610493149365),(1635,134706416558269),(1636,9298280542513911234761),(1637,1139536064882999453),(1638,1094477525197996179),(1639,1396214294534086678),(1640,37480722140563735033741346),(1641,1666430276136091730),(1643,13355924648406880313355),(1644,1094495670428213395),(1645,8929206035155875692742),(1646,76472970675220451356410024),(1647,1666466560019677234),(1648,76169411027718040785748122),(1649,15200693613226860347424),(1650,8929215044004330766538),(1651,1139547611231699154),(1652,828762947153215635),(1653,76473413397076021429518480),(1654,73148129640483477639479442),(1655,777500098112323837167787278395),(1656,626472622208523650349258932396),(1657,1008926176184057889),(1658,12618090910408166268950),(1659,15436898511),(1660,1089990971021205705),(1661,8929264583050610270409),(1662,96718788498638895130804256),(1663,8966090515553747280019),(1664,11806479192865622065184),(1666,15680196381248863199246),(1667,8966104026902922125513),(1668,1139547609419415733),(1670,1089992620221554834),(1672,1139531665762648237),(1673,16616688715103144019930474951534026758),(1674,13651113095330943262770),(1675,9335174031210079281335),(1676,927843788289327131),(1677,131953878859803),(1678,871548477895258300936769241117),(1679,4722776353871411855374),(1680,827016490278240968495615000590),(1681,8412584591307564245127),(1682,68915892971992665942253714),(1683,579413066993516285054074077322),(1684,990912328639283375),(1685,842269349062525062),(1686,6936818041062713081990),(1687,133055739748507),(1688,76473487157030168680571050),(1689,9298276039463032791218),(1690,1094498968694874259),(1691,833262149740863630),(1692,995415378779332754),(1693,9335151508261589835914),(1694,1080977166776803345),(1695,134156727500975),(1696,76171477310785255472037944),(1697,1139531116342124698),(1698,968389380350853254),(1699,75264598406562216347639958),(1700,12765583798204147130397),(1701,73450730012249808406995078),(1702,55919534564749182701256838),(1703,846779546028163215),(1704,968374537145409671),(1705,9187505475537685807239),(1706,73146948904731627220058258),(1708,1139547611231781052),(1709,7600878270131204579382),(1710,8486321992267675230262),(1711,435806883542358030672054009992),(1712,869297544769216672),(1713,2028466291749516073564784185065478),(1714,842274847292006575),(1715,9335151511563211866284),(1716,626471413208682846405227020459),(1717,1135028616763613340),(1718,1121502421899878560),(1719,1080994218401956011),(1720,972895731106365586),(1721,1026944424327389329),(1722,9187577558973266985127),(1723,1139531114798727325),(1724,1139516821147680944),(1725,914332989407846546),(1726,1139547610761617589),(1727,9335174003719671251113),(1728,8892357587952868196564),(1729,10551960980966120595481),(1730,12765628834750780792858),(1731,990912328639144093),(1732,4908912642396202648349303235002568),(1733,1121502422369714342),(1734,1035933474257379361),(1735,1116994968142667834),(1736,1116992769119412278),(1737,76471457997153916479946886),(1738,1121523865061171383),(1739,136354474958935),(1740,136354475982937),(1741,869295344739156113),(1742,869295345141883040),(1743,4908912641489139218137072927146134),(1744,134704335896755),(1745,1049465171041706152),(1746,1080981022584717456),(1747,1103483076057931942),(1748,9039773892012980691111),(1749,8597218685024632193230),(1750,1094503367748239538),(1751,1139516820946280621),(1752,8929061902373466046630),(1753,626471413208890032881357258924),(1754,1121514518809747640),(1755,6936818041062713122950),(1756,8412728727934975844506),(1757,68917073743778261719703712),(1758,8412728725739174199456),(1759,193138594659002634868287946758),(1761,73146875099735434166681735),(1762,102265051635847),(1763,120406858768467),(1764,13208386729564038815782),(1765,1139516820879220912),(1766,1121502421430018193),(1768,75264635309063060177035447),(1769,990912328303599755),(1770,207),(1771,136903225057464),(1772,75264635363083714307678375),(1773,75264635363083714307678358),(1774,623997044361407791257462661287),(1775,1121523862846480534),(1776,1094498969097773234),(1777,972895731106586825),(1778,13355924648408021327914),(1779,9150688575523980214422),(1780,1053957225595887754),(1781,13651113095330339184727),(1782,8412728729038313152669),(1783,623996740321928747607938826396),(1784,124806650757288),(1785,131953476337832),(1786,8412557571359201657000),(1787,1026919682631073959),(1788,869297544769167533),(1789,1135041812513841332),(1790,1135040163111444597),(1791,7121289990348647784615),(1792,7121285486199667286183),(1793,869298094524981419),(1794,9187505493132220956876),(1795,9150404784419448447030),(1796,869298094524981417),(1797,1121502422705234089),(1798,15705333935),(1799,1117010367546597430),(1800,116562393989269),(1801,1094495120471548039),(1802,15089733908563463725062),(1803,123615100178949695544115210),(1804,990912328102273181),(1805,1058466323049701515),(1806,68915671624569631903293594),(1807,1094478076094898346),(1808,1094477526137757831),(1809,9335169527061367193780),(1810,76473708765672976156090523),(1811,5132063722038993922395282962063532),(1812,9335151511560124752044),(1813,9187491977930661314694),(1814,842270998262898835),(1815,846779546565165203),(1816,626472622208523650349258932401),(1817,120410617364555),(1818,968375087236792467),(1819,4612231017210527318076),(1822,11437499272096421175318),(1823,1121521114201645228),(1824,1116998272918487097),(1825,15906685155),(1826,1094495120404078731),(1827,846779546028318867),(1828,1026919682631098536),(1829,1139544311555645621),(1830,11806492703664571342873),(1832,16711983320),(1833,856730678146176996341057290266),(1835,126450682830881),(1836,869298093920878737),(1837,981886983817609243),(1838,1099011913835569335),(1840,124806113878154),(1842,2351385),(1844,3394610782212584636438),(1845,123315045737123898500644930),(1846,111832575132382713950920786),(1847,11289920815357093109783),(1848,1666447868389384290),(1849,84630378541953475510697992),(1850,1094498966614499475),(1851,1914089222441812010),(1852,12470512453119216607250),(1853,14351864159359312551942),(1854,950361788171845811),(1856,8412728726285708402833),(1858,28411970635968100255842318),(1859,1121529912375124149),(1860,14351864157160289263626),(1864,139102986346675),(1865,2028404386283927211470834052063238),(1866,1121502422705283232),(1867,1396217593001820182),(1869,75264044999739703767072925),(1870,9187505493131415257245),(1871,1085491220019675281),(1874,76473745663674069051441309),(1875,626472924366146514227314466984),(1877,1639378441399263276),(1878,38689869460746878073782314),(1879,103916131229862),(1881,10551974502760118951953),(1882,9187505493132220924064),(1883,9335079445721964486801),(1884,960671696029278924051612762146),(1885,1121515067961442473),(1886,5132066196407472442726687203328169),(1887,1080977169931051089),(1888,9187568541327712297144),(1890,9187577550176570228920),(1891,76473745663672971553325268),(1892,68916815309192502525001883),(1893,76473745663672971553079447),(1894,1135039057962213437),(1895,981870491076804751),(1896,131956026343451),(1897,8412557569709464420506),(1898,3948040130970779885582),(1899,136904768684089),(1900,4722789871266356789270),(1901,241),(1902,76473745663680668939780263),(1903,981902378725490711),(1904,16617195854582279560451134473835200518),(1905,1932094270068727822),(1906,38689205319406831163146266),(1907,119857237680263),(1909,837769592356388891),(1910,1139547609419653304),(1912,13208332681419566997542),(1913,1094478076094881946),(1917,9003105606937009922230),(1918,950362888019001491),(1919,1121529913448792245),(1920,102266997989527),(1922,1053948423999258730),(1923,231),(1924,1026919682966642856),(1925,614090803336724210853124243600),(1926,601707776203323071159241900200),(1928,85771571437601),(1929,9335151511563211907253),(1930,138554572284001),(1931,1080963428250927248),(1933,14352080346988189212690),(1934,837755302261776400),(1935,131954281029665),(1936,12885696545),(1937,4908907692751813283123541860581536),(1938,10469777441),(1939,1080990360245231687),(1942,5111783787408652625982233968566452),(1943,10551960980964375732246),(1944,235),(1945,1135039057962475613),(1947,9664471073),(1948,131951865110561),(1949,626472924476808986263375249577),(1950,86446239585475346231984150),(1951,9298276039463033053394),(1953,6937153602757642903437406078885910),(1954,1121530463137849560),(1955,1139534415481405600),(1956,3383424),(1957,1966311),(1958,9298240000220115697696),(1959,126039482375448200147861563),(1961,1925214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc06b85dd0c7d 0x387a130c989004a 0x2f2440f8c7d166a 0x387a1e6c83d1a6a) (w 0x18fa220cc7d00c2 0x11040db44c58ce6 0x19dc5e48d51103e 0xf3414784c50bc2)) (q (w 0x98457480251312 0x2cac10b41b7804a 0x387c2208d511c42 0xa3c0db8367125a) (w 0x6de01280b31312 0x6de0db866f0c7d 0x13c210bc3650f15 0x4dc2f08609124e))) (q (q (w 0x23840fd40d781ae 0x35c56386650cd2 0x2a5414786211a76 0x1acc059835f0882) (w 0x16cc0db80251312 0x7ec0a5822a83f7 0x34ec06b8ac715ea 0xa3c19986210d66)) (q (w 0xd7c54a80250882 0x16cc05981b71312 0x198c335864481af 0x35c14786210426) (w 0x9405981b71312 0x1e2416f838281af 0x247440484f70f6e 0x31bc24583390a6a)))) (q (q (q (w 0x3c1c2f0814d0d46 0x153c46588e1031a 0x256c201894d0d82 0x296c4a9894f12a2) (w 0x19c05980d7052a 0xb34551418d8b66 0x1bdc30d8cb30bc2 0x16546658ca90f12)) (q (w 0x35c3608025031a 0x3d4c03389570166 0x7446f840678b66 0x6bc220836106ca) (w 0x39742558d1703ae 0x246416b418d8d82 0x85c71f8789036f 0xa3c72e818d0bc2))) (q (q (w 0x17820c6c6c11a2e 0x19cc76581d18cde 0xc140aa801f1bb6 0x35c360818d00ce) (w 0x7e2d980b3004a 0x7c601814d1b11 0x19e2d98814804b 0xb746a880f10355)) (q (w 0x35e2d981688167 0x13820a6c5b302d9 0x16cc2e041698b66 0x5ae2d9816a82db) (w 0x14e20b7c5b302dd 0x16cc29b418d8b66 0x75e2d985348357 0x16f20fdc5b30b85))))) (q (q (q (q (w 0x16cc27242178b66 0x9862d984e68457 0x14ea14ac5b309c5 0x16cc22743cd8b66) (w 0x113e2d984508883 0x114a226c5b30899 0x16cc56244518b66 0x13162d98ab688a7)) (q (w 0x2e4a270c5b31749 0x16cc5dd44e38b66 0x139e2d98bf089cb 0x2862278c5b317e5) (w 0x16cc3c145358b66 0x14e62d988728a6f 0x28b229dc5b317b1 0x16cc396453d8b66))) (q (q (w 0x166e2d98bc68b2b 0x2fba274c5b309d1 0x16cc63545bd8b66 0x170e2d986bc8b83) (w 0x28722f9c5b31a41 0x16cc57c46058b66 0x11fe2d9847e8c13 0x1fc2306c5b31051)) (q (w 0x16cc5f0461f8b66 0x18fe2d98be48c5f 0x2fb2322c5b31c6d 0x16cc6c146838b66) (w 0x1a762d986f48d13 0x3a1235ec5b310d9 0x16cc75646f58b66 0x137e2d984de8e33)))) (q (q (q (w 0x19f2396c5b31dc9 0x16cc438467d8b66 0x1e2e2d98c7e8f07 0x35023b0c5b30ec1) (w 0x16cc0b347978b66 0x1e7e2d98f4282cf 0x3cba3e3c5b31e79 0x16cc68e47f18b66)) (q (w 0x8be2d9822e902b 0x1aca414c5b317b9 0x16cc56946b38b66 0xc7e2d9831e907b) (w 0x23a02bc5b300ad 0x16cc53d408f8b66 0x21b62d98ed890bf 0x14f2235c5b308d5))) (q (q (w 0x21c5d945b39dc6 0x21d422884630106 0x27e2041c3bd0806 0x21e39889f102aa) (w 0x9242fc0e110bd 0x19a449540259662 0x21ce3fc822a90e3 0x3c320dbc1b70d51)) (q (w 0x302a354cb1f0d8a 0x29e4130487590de 0x23861de8260919b 0x241e4c085b11269) (w 0x24664cf85b11281 0x2aba48ec5b1114d 0x2cc42e749278216 0x1dd443781aa9257)))))) (q (q (q (q (q (w 0x100c65889a092af 0x25ee76085ce92df 0x1c5a4c4c8cd0299 0x3b4a38bc0d7175e) (w 0xc246f9499f9d92 0xc2440049a18616 0x15324d7cd7906be 0x18d41fe87011ce2)) (q (w 0x1c0641a88490c72 0x26bc1848a950ef9 0x1df66bc835f1afe 0x152a4d7c0890299) (w 0x118c23384fd104e 0x53426289150eee 0x263c04485d9077a 0x22f444b89a313c6))) (q (q (w 0x27c44bf89d113d6 0x1b6c33a86730cde 0xe2476d819902e2 0x2e1464985b08a97) (w 0x26d4621854d017e 0x20c1fe849f0d56 0x9842f987e70916 0x13f43fa8a4f133a)) (q (w 0x1ddc3bc846308ce 0xef40a684c5122a 0x268c4f1898f0112 0x25144f588bd112e) (w 0xe24481897f13a2 0x1774339866f0d16 0x3b6c0cc819702e2 0x26d2041c54b0cea)))) (q (q (q (w 0x236c44b898f0fae 0x295c0ab8330817f 0xe3c36d85dd0482 0x131612b8253071a) (w 0x152e041838d0661 0x14943ebc6730c4d 0xe3c12b86fb0df2 0x152a3f3cedb0106)) (q (w 0x2a143f382b50482 0x402041c0831db6 0x26ba175c2eb006e 0x281c227454b9452) (w 0x143428987c48fcf 0x28cc5008cfc93b7 0xc046d386fa93bf 0xa161428e3493f3))) (q (q (w 0x27ee230855303f5 0x8440988b6d0495 0x2866556844e940f 0x5aa50dccb30c4d) (w 0x3407b4a1d8222 0x2f43dd4a2d800e 0x2c406b4a2f8976 0x14da058c0db020a)) (q (w 0x296e0b78a399452 0x10a438c87113e1 0x21c4fb404387ee 0xa3471640878e6a) (w 0x27de0bd88aa87ef 0x21ee1e6887b0881 0xb5c0e9828d0351 0x177435541a985b6))))) (q (q (q (q (w 0x29b63378ace94bf 0x2cbc5b381b903b9 0x3b2c57e878883bb 0x29ee249826694e7) (w 0x1daa542c8cd02dd 0x1132553c2790222 0x124c1e64ab188be 0x19ee33d8c9e956f)) (q (w 0x20aa561cb8b0799 0x22444b482b8bb2 0x26fe76d89be958b 0x2b4e3ee8a2902d5) (w 0x28660448a19135d 0x26d2571c1b51389 0x2be64d18ae98926 0x2572582c2b11001))) (q (q (w 0x291c2ba4b2f84f2 0x177c5bb4a478a0e 0x26fc245849313e2 0x149457145df95c6) (w 0x3b6c5714b358e26 0xaa61548e409673 0x148c28f8e0d1d8d 0x26fc59c8edb0e26)) (q (w 0x81259dc52d0c56 0x2eb4110801b0176 0x180402385a90c72 0x17cc2ec83bd109a) (w 0x1d44527897f13c6 0xf3442487f7106e 0x124c14a87f310de 0x13dc6ea86730806)))) (q (q (q (w 0x147c4d18b3b13e2 0x16a676d8b390e26 0x16a2426c67313c5 0x22f428f89a301c2) (w 0x1e476d8b390e26 0xa5453c80d68b53 0x2fac2a4848b0216 0x17644264a79886e)) (q (w 0x1fcc424869300f2 0x309c4f8848b052a 0x5f453c871f0d5a 0x147c4d188bd01c2) (w 0x16342d489b509ee 0x2ce459a852310ca 0x213676d8713137e 0x2cee1de8f0713c5))) (q (q (w 0x2134596810b10be 0x147c4d184f702fa 0x1c4c2918865117a 0x16a44da8b39166a) (w 0x3c1c3ad484d9db6 0x22f427b8dd510be 0xebc7918171109a 0x21942c685a9136a)) (q (w 0x268c4df8b350a46 0x3b6c59c87130a3e 0x2cd44328b2d0216 0x1c4c2d489b50a46) (w 0x17123adcb391db6 0x1fcc41b88491e0e 0x13dc07082950fee 0x163428f88bd1346))))))) (q (q (q (q (q (q (w 0x2ce459a852310ca 0x150476d8713137e 0x147c672875b0916 0x1c4c29188650b1a) (w 0x26d43158b39166a 0x3b6c42689bf0b52 0x171630185e08a83 0x24840b880e114f1)) (q (w 0x26d42a08c270876 0x147c4d184f70b52 0x21942c683af117a 0x3b6c59a87130a46) (w 0x263a2a0c9bf1672 0x3cc44f545a99baa 0x3b6c2d485410c07 0x16440ca85d08a83))) (q (q (w 0xa546b184408eb7 0xefc1db87f5149e 0x53450c87770ef2 0x9e466f47f78112) (w 0x38640a4895d0e46 0x122c57185410ba2 0x2f7a0a4c9bf0a86 0x1e4c2ef80e1119a)) (q (w 0x11f46b988db0d96 0x173c38989bf0eb6 0x28622efcae30a82 0x177c44b884d81c2) (w 0x173c22f89d31676 0x2b8c2a085d102e2 0x25722efc8bd136a 0x2abc0ac811f06ce)))) (q (q (q (w 0x12d406080cb0336 0x122460a843d184e 0x1c4c4df8a3b09de 0x26d42e8817108be) (w 0x369444b85df1346 0x150457185cf1baa 0x30406c8a188183 0x5c42e7845f112e)) (q (w 0x30657185410ba2 0x1c8c21ec3651be5 0x1c2638989bf0e12 0x1f5415b86571be5) (w 0x1c4c4df87230e3e 0x35cc36586fb16fe 0x1c4c4df848108fa 0x2b8c2a085cf13a6))) (q (q (w 0xc1c11d8df288fb 0x309c26a8c63009a 0x3041da8cdb0f12 0x177c4d1847d1b4a) (w 0x173c3898dd5137e 0x30657185410ba2 0x1fbc52a86f100e5 0x26fc18080f31be6)) (q (w 0x173c4e98d730e26 0x1ce57185410ba2 0x11f636682b716f5 0x2c941da89270a91) (w 0x117c54d807309e6 0x35cc44b85d102e2 0x2b8c2a085cf13a6 0x30423e830d0182))))) (q (q (q (q (w 0x1ce4df871315c6 0x33942198f311845 0x295436080730bbf 0x1c4c6ea847d1be6) (w 0x15042e789bf0182 0xdd40cd407395c6 0x12246f98c150e4a 0x1cc37d8dd70d9a)) (q (w 0x26fc2e887131baa 0x15042e789d31ae6 0x66c2e8407395c6 0x15042e789d31ae6) (w 0x152c3ee447d95c6 0xff4592844101b2 0x5244a2454b8112 0x1dd4279884901e6))) (q (q (w 0x2abc62e81b3076a 0x1524489810b0256 0x5c422f847d0a96 0x35cc44b80c10ba2) (w 0x27c457185cf13a6 0x15040398b7f0d82 0x1b042ef8713137e 0x1c4c6ea807316fe)) (q (w 0x30457185410b9e 0x1c243ae4073937e 0x2dec52a86fb16fe 0x26fc0398bab0d96) (w 0x2b8c38985411baa 0x3cc42f040738182 0x2aac763861b0183 0x16242bd8a650e26)))) (q (q (q (w 0x2b8c039854113a6 0x17643014149937e 0x183c415860288fb 0x1cc2bd89b50a9e) (w 0x278c4f889bf15c6 0x100c2ec859a8a97 0x1bdc3568f3113d6 0x1c4c2a089e30a96)) (q (w 0x2be44d189b50a9e 0x1cc2bd814913e2 0x52678389bf15c6 0x2343df8471089d) (w 0x293c0c685ab07fe 0x1dd43bc809b10de 0x2c5c06c80d70336 0x240c0da848b0922))) (q (q (w 0x16342a789d112fe 0xed44f889b507b2 0x5c42a0858919b6 0x375400f8cf91242) (w 0x1c4c4e9814914ca 0x1cc2c8857b1da2 0x1a4a04dc9bf15c6 0x200c42581b588fa)) (q (w 0x153c768809b0356 0x278c4f88591136a 0xfac37b86ad19f6 0x15ec6ea801f19b6) (w 0x274c5718a650b12 0x1cc2a087130292 0xb7c6da4073937e 0x1ce76d80728137)))))) (q (q (q (q (q (w 0x5266108dab0ded 0x3172238cd89095d 0x1102257c441155a 0xef4426454195a6) (w 0x173c22f84408a97 0x204c3bc854f149e 0x16a22cdc40302d6 0x1ce03985df9db6)) (q (w 0x1c8a378cf4919c5 0x124c13047099516 0x1f1c38b89508e27 0x1f1e0be8a028ebb) (w 0xa523eac3bb0bf5 0x189a3eec50901c2 0x5f45c348138a4a 0x21363fc82609057))) (q (q (w 0x1102432c3651a21 0x328c29d492792de 0xf342d68ee092df 0xedc437855d0ab2) (w 0x21ac29d8b69077e 0x179430f43b78806 0x69c31c455d8bd6 0xe6c1db49bf8346)) (q (w 0x26fc249886b0aba 0xe6e201853b106a 0x9821dbc19714a5 0x15761e6816f0896) (w 0x1e24dfc1130c5d 0xd7465f4a039bb2 0x29e664085369433 0x1ec254dc35d0669)))) (q (q (q (w 0x15540b64aad9e92 0x2b8e50080d695a7 0x3bfa1bfc2b706fd 0x20dc2ca4af98612) (w 0x2ce60668298966b 0x34523a3c2a10e8d 0x1b346b34b3d8d5a 0xafc30b4b3f837e)) (q (w 0x185e3ed853c857f 0x5ac0a680e91c29 0x1aac4d2820e9687 0x155420f420f8666) (w 0x2db620183cc969b 0x24e449a89430926 0x38f436f8c9e96fb 0x20243d180ed15da))) (q (q (w 0x124c401884b0fea 0x102e212840a9007 0x12400c820115b1 0x1d4c2e0816b0646) (w 0x12629d87a70a7a 0x2e1627c84ff0f89 0x412257c089095d 0x2e405a80d71cca)) (q (w 0x7d478440b5893a 0x107a5c5c3950726 0x14f25c9c7310ad6 0x2e561de887390e6) (w 0x5c11182ad15b1 0xe1c058810503d2 0x16a200bc14d020e 0x2c60cc88970112))))) (q (q (q (q (w 0x2a40fc82391be5 0x39641cb80ab1682 0x22444b892904b6 0x2c403f8bff131e) (w 0x180a054c45f00e6 0x8ac3f9886f1b0a 0xf9c2bd89b51676 0x153c28e85251346)) (q (w 0x100c30141e989ee 0x164474e83e6855b 0x7a23f9c5d313a6 0x217c45e41e9934e) (w 0xf9a5cbc4f70f4a 0x274c2bd8b310a4a 0x3b4459d8b96974b 0x4dc1f34b97974a))) (q (q (w 0x2eca09bc9d30a3e 0x6ac1e184250812 0x21bc4f189eb031a 0x24543ba86710cda) (w 0x7a40b98bdf131e 0x153c05489d11206 0x268c5d289b509ee 0x236c45e83d9026e)) (q (w 0x274c2e98a650fe6 0x236c089845f0baa 0x17545d289b50fe6 0x11420f4c45f0ba6) (w 0xf0c39e4b3b9676 0x27ac3ef8409092a 0x11b40c681ab13c6 0xf6c43786710cda)))) (q (q (q (w 0x2e5c48a8775131e 0x22f4768817317be 0x268c0f4859f0846 0x236c5d289b5026e) (w 0x314c2a784f70fe6 0x240c4bf85d30baa 0x4de4e280a908be 0x15ec4da8ed10319)) (q (w 0x2d8403941e98a9e 0x2994577898e8787 0x274c2e7859b0b12 0x2e6c23647f3936a) (w 0x1e042bd87e1136a 0x13dc1f0850f0b9e 0x117c4e8890312fe 0x271445e89f307ce))) (q (q (w 0x147428c4aef884a 0x217c2bd89a30b9e 0x101c22289b513d6 0x16a41f3845f080a) (w 0x5ac3ba805315de 0xc000810f00d2 0x66444b88bd11b6 0x2a40b88073032e)) (q (w 0x1522000c9c5026e 0xe0858ed10af6 0x150c4f886ad0c49 0x26d42bd87af16f6) (w 0x263c4f189eb0806 0x24a433a86730cde 0x14661af83fd1096 0x2dec4f585c90fe5)))))))) (q (q (q (q (q (q (q (w 0x37cc6f38afb0e46 0xb5c0ef868b05fe 0xd0c13781b104fe 0xc8c19283450672) (w 0x268c4a2851912ba 0x240c06c80e101be 0x22f446d845f13a2 0x5ac3bb87750f4e)) (q (w 0x5c40cb83fd0006 0xd1437a427f8f32 0x35e44878928864b 0x86c192895d06be) (w 0xbbc17a89450362 0x9fc56b82fb05be 0x2744481897f0e92 0x22f44f988db13a6))) (q (q (w 0x1d8c2128199112e 0xff4001816b0ee6 0xb5213fc171032e 0x95c1218df31d22) (w 0xce42a78daf0722 0x5040a189451252 0x41404e82df05de 0x1db406780db0206)) (q (w 0x5ac3b987630eea 0x2884233898e864b 0x27c494806b0cea 0xd0e0b587790ebe) (w 0xe444ae83390de9 0xd0c12685199af2 0x40c16f82f501a6 0x37401a8ad705f6)))) (q (q (q (w 0x240c4bf832504fe 0x22f44f988db13a2 0x1d8c2128199112e 0xff4001816b0ee6) (w 0x11b213fc171032e 0x15ec3f089b5055a 0xf8428785cf0f02 0x25fc212827f09ee)) (q (w 0x27cc1f3845f13a2 0x4dc0548073117a 0xd0a13fc001138a 0x1464126809f00da) (w 0x40c16f82f501a6 0x37401a82fb020e 0x1de43af87770eca 0x19b44f5406d82d6))) (q (q (w 0x118c31b8107931e 0x1ac0a042f5885a 0x2674328822901a6 0x263c4f584670c6e) (w 0x27444bf86750cde 0x1cf442082f51252 0x13dc192806d0e92 0x21bc41a81e90b9e)) (q (w 0x25fc0b587750eda 0xf9c46d845f1206 0x225c45e89f3086a 0x5c403981970332) (w 0x178c199406d8152 0x15ec1af8b030a8e 0x42c7688d1b0453 0x413f806c85eb))))) (q (q (q (q (w 0x4dc0cb83e705ea 0x151a000c9c500e6 0x268a036c5431af6 0x19b432a85f31642) (w 0x37ca13fc9d30cd6 0x1b2432e82df1c12 0x17dc4f88b210dd6 0x17cc39585d91346)) (q (w 0x19d4339898f13c6 0x9fc4f586331252 0x1c8c39286ad0c92 0x1dd441a89f313a6) (w 0x1de45278777141a 0x251213fc4f702d6 0x8041e08b471552 0x263c4f189eb0e56))) (q (q (w 0x25fc33a86730cde 0x24a413781df13a2 0xdbc4ae8df30642 0xce41c5836b06be) (w 0x117c0f485cf04fe 0x5ac3ba886f0f4e 0x77e0b8819705ea 0x3640e3823f0bfd)) (q (w 0x8fa17dc2d705aa 0xbec2fd894501be 0x278c4f584450c62 0x19d4339866f131e) (w 0x2574190826f1252 0x25fc19c838b06be 0x109403989d11206 0xc96121892885f7)))) (q (q (q (w 0x19bc69282b504c5 0x314494807313a6 0xe441f382d505b6 0x9dc4ae434380e6) (w 0x9bc0e58aef0c42 0x37c0b2886315ae 0x2744481897f05de 0x5ac3bb876511b6)) (q (w 0x77c21281ff05ea 0x225c45e89f30002 0xf9c0b881970332 0x271403980a9026e) (w 0x29bc00f8afa82cb 0x1f84020846d0792 0x153c532857b01e6 0x143c2e789a30f02))) (q (q (w 0x37cc27b850907c2 0xb7c17f830315ae 0x240c4bf834305ba 0x21bc22f89d313a2) (w 0x209c0ef82fb084a 0x1dd43d387770eca 0x2a40b882f502d6 0x65c46d88bd13e6)) (q (w 0x4dc4e28199112e 0x25744f18165128a 0xf9c00081ff0c42 0x18c4083404180e6) (w 0x71c2ff85fd088a 0x240c4bf823f0082 0x209c3b288db13a2 0x109417a816b0eee)))))) (q (q (q (q (q (w 0x22f44f9800103be 0x5c40cb8199112e 0x1cc054813707ce 0x13ca020c9e3138a) (w 0x195c0ed87250b92 0x11144c741078cde 0x18c449486010cea 0x71c6f9810713d6)) (q (w 0xb744d182ff0606 0x10406c80e105ae 0x209c00081df05f6 0x1dd43d387770eca) (w 0x2a40b882f502d6 0x236c45e89f307ce 0x1cc0cc8897032e 0x5944a28137138a))) (q (q (w 0xc941c8404193c6 0x2dec4da41078596 0x263c58484030bc6 0x27ac49486750496) (w 0x120c50241db83fe 0x2b5a11fcafb0cae 0x76c4d180e10a12 0x37cc11f82df059a)) (q (w 0xd0c1c782ff0606 0x5944a28041020e 0x2744481897f13c6 0xbec21283fd03fe) (w 0x1d94413800103be 0x5ac3ba87a70eee 0xf9c054817105ea 0x65c46d88bd13e6)))) (q (q (q (w 0x27140398199112e 0x180a020cf4b026e 0x9fc1af895d0406 0x10402881e90b9e) (w 0x5ac3ba886f0002 0x2a422f83e705ea 0x271409b819702e2 0x12ec0a1400180e6)) (q (w 0xf6c3e1804181a6 0x38414a89150846 0x173c4d184f7164e 0x1bfc0f4873b1812) (w 0x117c4e989d112fe 0x436d88bd06fa 0x1db40cc889700d2 0x1ddc3fa877510de))) (q (q (w 0x65c46d810f02d6 0x1cc09b80a902e2 0x79c04f4107938a 0x34c5108039006e) (w 0x51c0a1835306aa 0xe64e8890312fe 0x150c5128f4b0be5 0xf6c01c8561136a)) (q (w 0xa5448a84230916 0x268c27b8b2701c2 0x117c4e98c090b9e 0x1d9403487750eda) (w 0x293c3af87770fea 0x596087816b0ef2 0x16c412688831289 0x27e07e80ff013e))))) (q (q (q (q (w 0xe407ec4630b51 0x2fdc4d180e1013e 0xcd413781ad0a7e 0x25741ec83311566) (w 0x26d419c83471662 0x17240c681470286 0x41c4fa81650a9e 0x11400088bd13a6)) (q (w 0x1ddc3b2886f0eda 0x14c0ff87790ebe 0x1a40b8816b0eea 0x43c0548199112e) (w 0x1cc09b819711b6 0x3c5c1c84045938a 0xf841ed8914813f 0x274c2118e0481ff))) (q (q (w 0x274020410788be 0x34c27e8103052a 0x38407f81070f86 0x1cec0f48c091346) (w 0x117c4e8897f13ea 0x236c0cc889706fa 0x436d88bd032e 0x1d943ba886f0eda)) (q (w 0x5c40b587770fea 0x271403981370152 0x13dc0708102828f 0x59660485cf1346) (w 0x76e07084fd0205 0x1324084848b0135 0x26e3bb87651452 0x36d427782df1ce5)))) (q (q (q (w 0x14fc73689f08213 0x12e408481df894e 0x2cc40ed89a30136 0x1c0c4ae81650b92) (w 0x26d404e8339068e 0x34c0c68143028a 0x225c22f89d30ada 0x22f40cb88db0332)) (q (w 0x1dd4424886f0eda 0x5c40b587770eca 0x278a04dc0730152 0x33c30d874b0782) (w 0xb7c59881030dfa 0xe456b89b5013a 0x13cc2a780d9031a 0x268c28b8c090a3e))) (q (q (w 0x225c22f89d31206 0x22f40cb88db0332 0x21bc3b680450db6 0x1d7c3bb87650eea) (w 0x1ff43e2816b0ef2 0x11b439583b5074a 0x51c04d87810fc2 0x5c44e8897f0002)) (q (w 0x27140548073026e 0x186c598816483d3 0xb7c22b86fd136a 0x40c08084f709ba) (w 0x5020b2c0e113a6 0x59404e81430e0e 0xefc2f9873d019e 0x11b4221872b03d2))))))) (q (q (q (q (q (q (w 0x25fc3c0899d0fc2 0x225c22f89d11206 0x22f40cb88db0332 0x1dd4437876d008a) (w 0x1de452787770eca 0x1cc054817102d6 0x4dc00081470136 0x6344da409b938a)) (q (w 0x268c604854f1662 0x117c4e983d901fe 0x5060b5877510de 0x2a40a080fd0135) (w 0x22f40cc889702e2 0x403989c5026e 0xd6475d8df28137 0x3f619a8b5f0716))) (q (q (w 0x3640708b0d1345 0x18dc41c8a29029a 0x19b44f580fd03fe 0x263c59888bd02e2) (w 0x10b42318107164e 0x66444b89d30846 0xd406981da820f 0x1f7c3f1873d0f7e)) (q (w 0x50459d846c8283 0x1ddc3bc8765149e 0x25fc07080ff029a 0x225c0b889d11206) (w 0x43402288bd0332 0x4085810711b6 0x26c68d8ed10152 0x1cc4e28137032e)))) (q (q (q (w 0xd4c1aa8744808b 0x32cc49b8b50828f 0x1f1435a81b482cb 0x186c4f183c11c2a) (w 0x27f424589f116a2 0x25fc22883b509da 0xf644fa89d11206 0x3640a68779149e)) (q (w 0x6d64e9810b02ca 0x27ac4f18af713e1 0x7a633686711a0e 0x7a442481b5131d) (w 0x3640a68775106a 0x15dc07e81ff02ca 0x302428f857b1662 0x346c08380451346))) (q (q (w 0x274c04d810b1da2 0x236c0b880a908be 0x27140398137032e 0x11f42fd40458002) (w 0x11b43c687e08137 0x21e2083c4250816 0x3d436b8db7042a 0x59437d897b0fde)) (q (w 0x268c16f8b0f0952 0x1ddc3b281db0202 0x5406e8035029a 0x25fc3df874301a6) (w 0x153445e89d11206 0x152459883d90aee 0x1c04412416593a6 0x186c4f1809b0bb2))))) (q (q (q (q (w 0x27d44f88b510c1e 0x268c07089888137 0x1f3c207809b094e 0x7fc083844502ca) (w 0x15dc24583d901fa 0x15242a685c91662 0x4340878d1b0006 0x274c08581131da2)) (q (w 0x225c0b880a908be 0x22f40cb88db0332 0x403989c5026e 0xe022842507fa) (w 0x122c4d180e11509 0x30f204dc54d161e 0x38442f8a8509fa 0x17846ca89ce81fb))) (q (q (w 0x3f44d18a7d15be 0x1114315809b0a7e 0x25fc296840b081e 0x22f403989d313a2) (w 0xea41d3842507fa 0x178207ec68b07b2 0x2dd465b861b0546 0x2aac24586a31ba2)) (q (w 0x26d46b581ab0d82 0x153c1d3819713a6 0x2512083c5251d0e 0xbac30d84c50ef6) (w 0xb7c51086fd0722 0x4044ae89a309fa 0xd4c29f81090206 0x2740358339068e)))) (q (q (q (w 0x11140a181450136 0x102c4fa80cf01b6 0x41c296857b01fa 0x65c46d8199112e) (w 0x1db421283fd117a 0x1ddc3b2877510de 0x1cc054817102d6 0x117c2e7854f07b2)) (q (w 0xb8c4f1409b8a4a 0x2d44222860f0c36 0x14b42bd840b081e 0x27c429283a9084a) (w 0x12441d2878481fb 0x26d46b581ab0dfe 0x25fc04d89f101fa 0x1b6c0cb837d13a2))) (q (q (w 0x1dd44378045084a 0xc0b58777104e 0x1cc09b80a902e2 0x117c2e7854f07b2) (w 0x26e4e280010a4a 0xe84315892b017d 0x1e144168821186e 0x13f41d287810f86)) (q (w 0x27444bf885f09ee 0x1cc1be89c513a6 0x302428f802481fb 0x1a2c07e89a3004b) (w 0x278c36d89c513a6 0x20b42ec8c3681fb 0x13f42498781081e 0x268c070885f150a)))))) (q (q (q (q (q (w 0x111407e89f1004a 0x27444bf844308ce 0x225c0cb845f13a6 0x436d88bd0332) (w 0x1ddc4138045084a 0x2a40b8800302d6 0x26c4e28073026e 0x125422b40fd93c6)) (q (w 0x11b43f281410e76 0x406039837d01fe 0x10425c809d0205 0x3c6c0a3410781a6) (w 0x18b40f180cf0e2a 0x17fc2fd8ad70206 0x32241f183e107ca 0x13bc1da80d9020e))) (q (q (w 0x2bac245868b09da 0x299435681ab13ea 0x302428f8c070a9e 0x102c20681011346) (w 0x240c4bf89e301fa 0x225c22f89d313a2 0x22f40cb88db0332 0x11421280010db6)) (q (w 0x1dd4547886f0eda 0x5ac3bb88270eca 0x4dc05481710006 0x33e04d89c500e6) (w 0x119c07ec671131d 0x3f607e80ce8203 0x236c296866b0e41 0x41c49589b4820f)))) (q (q (q (w 0x13dc27e83a50f0a 0x27444bf89a310be 0x1cc1be89c513a6 0x78c0688a20820f) (w 0xe456b810300d6 0x8c1d287fd0a2e 0x16ac24880dd006a 0x7c4fa81ab13e2)) (q (w 0x153c5988a65136a 0x111408384db1812 0x33c08080fd0886 0x2744481897f0136) (w 0x66444b845f13a6 0x1b6c45e819711b6 0x1db402284250002 0x1ddc3b2877510de))) (q (q (w 0xc0b587790ebe 0x1cc09b80a902e2 0x29f45a84023938a 0x2fc59885790c36) (w 0x268c604851f0cd6 0x110c0a1809d03b6 0x11b425b80d30ada 0x27444bf81010f7e)) (q (w 0x66444b845f13a6 0x109445e819711b6 0x1d943ba876d008a 0x5c4001816b0eee) (w 0x1f3c4e281370152 0x1cec37f87cb0fbe 0xdf400086db0fa2 0x122c0ef403580e6))))) (q (q (q (q (w 0x147c0128d6b0212 0x76c4ae89a31812 0x27419c83470e06 0x34c2b68143028a) (w 0x25fc22184670f7e 0x236c22f89d313a2 0x1d943ba88490eda 0x1bfc054816b0eee)) (q (w 0x1c540f181468073 0xe840d5862d016a 0x2cc4356868b136a 0x147c603854f15d6) (w 0x17fc2fd89a31812 0xf8c1f083db01fe 0xe423683d90746 0x1f7c37f803513c6))) (q (q (w 0x1f2c3dc87bd0e76 0x274448187cf0fa2 0x225c1be845f13a6 0x22f40cb88db0332) (w 0x11421280010db6 0x209c3ba8a8f10de 0x5c4001816b0eee 0x271403981370152)) (q (w 0x26d420489ea806b 0x32241ec8b310cda 0x30242a7814301a6 0x22f44e989d112fe) (w 0x1dd43b684250002 0x2a40b8800302d6 0x225c0cb88db00d2 0x117c01a8023131e)))) (q (q (q (w 0x271403981370332 0x13f414a4039808a 0x38407f8c890082 0x27444bf80391346) (w 0x1db40228425117a 0x5ac3bb87f50eea 0x1a405481710006 0x65c46d80350046)) (q (w 0x1cc09b8199112e 0x101c3014003938a 0xd401180450006 0x8e20184ae8007) (w 0x225c4f5898f1d7e 0x124c6a289a2806b 0x176442586990916 0x26d403989eb0a72))) (q (q (w 0x27c40988daf0cde 0x1fbc13782cb1bea 0x274c55983311c3e 0x15940ea89e3039e) (w 0x10f201cc24503a6 0x73c01c804186c2 0x37cc15b82d68073 0x1160e789d31bea)) (q (w 0xb5c16f8aad174d 0xe44fa832902ee 0x236c1ad897500e6 0x2982034c04506c6) (w 0xb7c16b826f1bba 0x14dc42587b70706 0x236a04dc3390a72 0x19bc04d809d82ee))))))))) (q (q (q (q (q (q (q (q (w 0x1cc4ba806916ba 0x1141ad822d06c6 0x1592022c03903aa 0x268a034c04503a6) (w 0x29ec13383b51796 0x37741f3409b8c1a 0x236c4f585610136 0x4c409489b50cde)) (q (w 0x71c06482cb0fde 0x1a408589f513c6 0x387c0ea89f103a6 0xf9a04dc039008a) (w 0x1fba054c073060a 0x26a05ac1250252 0x11410483310412 0x18603083308137))) (q (q (w 0x3ec4f98dfd03b1 0xae418087a512ea 0x236c4fa82df05fe 0x4bc4da85610352) (w 0x37d46f980610fde 0x27d40e789d30136 0x2d446d80450072 0x38ba01cc1d300d2)) (q (w 0xe416d40459bfe 0x92c048889680c3 0xe041c1824d0302 0x1aca034c97500e6) (w 0x3d243d88069060a 0x2a2034c33905be 0xe4034807306be 0x2ada034c0610422)))) (q (q (q (w 0x14f420189a3100e 0x42c09889b5041a 0x19bc2b2898f13d6 0x2d4c4f886750ce6) (w 0x1a401c800d000e 0x34944eb83988137 0xa0c04d80730152 0xe44e9806905ba)) (q (w 0x1a60308211001a 0x10847738e250241 0x65c32e823116be 0x388c33786751be6) (w 0x35e41af8303072a 0x2d4c3598ac707ce 0xa3469280690fde 0x30944e980390506))) (q (q (w 0x212c530409b8072 0x2fe71880a98a72 0xce41b387a50705 0xb7c4ba828319e2) (w 0x29847a487b100c2 0x26c03985391096 0xe45a9866f0ce6 0x6040b540cf84de)) (q (w 0x92c03f8093112e 0xd9419a80bf0216 0x212c53080cf0412 0x19bc29e85390ea6) (w 0x9bc01c8b530ce6 0x1a414687ef0506 0x33e04d897500e6 0x24c19a84d9112d))))) (q (q (q (q (w 0x9341c1824b0672 0x1d4c33a898f0de2 0x5f429b87b70a7a 0xb7c04d897500e6) (w 0xc1c6f98209117a 0x1fbc1418061019e 0xb7401c8069051a 0x5c1c140398072)) (q (w 0x1d9c3a987b1002f 0x14f47a485c1008e 0x240c4bf817d08a6 0x1864ba807313a2) (w 0x268c12582110165 0x5f4229850900fe 0xb3c16f80d900c2 0x1cc0fa8039059a))) (q (q (w 0x22f44f9830312ea 0x84415840699be6 0x268c28480608137 0xbfc04d82b10166) (w 0xb7c06c89f300d2 0x22f401c82cd059e 0xc041838df280c3 0x2b8c1c1406180c2)) (q (w 0xcdc19c810b02fa 0xb3416f80d90662 0x1cc03082090072 0x1a645e830512ea) (w 0xcc4034835b1655 0xe416680610412 0x1702034c2d500c3 0x26e039897502ee)))) (q (q (q (w 0x26c1ac8a1f1be5 0x73c0e980b511b6 0x36419b810b00d2 0xf9a034c03900c2) (w 0x281a02bc05706be 0x114c567824d00fe 0x26c0bb8ed10d7a 0x2984245836711b6)) (q (w 0x36429c884b0d32 0x176433a83390072 0x27c433789eb13c6 0x19cc02b897500e6) (w 0x1a4147832904de 0x92c692809a80af 0x274c5f1805b11b6 0x1a619a810b0662))) (q (q (w 0x92c6918073017d 0x19bc0348b73004e 0x9bc14182d10ce6 0xfdc02b83311c3e) (w 0x15e01c80d913a6 0x7542df85e11711 0x26e108821314a2 0x268c05fc39b1369)) (q (w 0x3cc25989f507ce 0x2dcc193832d19e2 0xb544c7828d0506 0x26c4f88675048a) (w 0x84c104821113d6 0x15e030803900ae 0x2e5441384f715fd 0x26e1de85d90a72)))))) (q (q (q (q (q (w 0xa3c52885bf0d55 0x263c4f1809b13e2 0x36433a86730bba 0x27ac02b80610072) (w 0x3c407987ee8137 0x33c04d89a2819f 0x26e33780730072 0x376402282bb1be5)) (q (w 0x2dcc3f782d5039e 0x18402b8df90072 0x382c193824a808b 0xb541418df51a4a) (w 0x114004802d004e 0x18401c89d31bf2 0x3762013c09b00ae 0x1cc29d40458576))) (q (q (w 0xfec60589b48137 0xd744fa8dfb11b6 0x2124403809b0732 0x27ac2ec8695109e) (w 0x9c10889e30cde 0xca4141826f13e2 0x331c356898f05aa 0x114a068c06114a2)) (q (w 0x34e03989750302 0x35b45168c070339 0x24444b80d306ba 0xfd40fb824b00fe) (w 0x19cc06886fb0df2 0xe406c89d30cea 0x18402b80270422 0x5dc03f845281a3)))) (q (q (q (w 0x236c03989750496 0x37d470e8df90466 0x3644e9832901a2 0xb5401382110072) (w 0x3403440d180c2 0xe406c80d10422 0x18416a8283004e 0x1dd2068c24900d3)) (q (w 0xd9406b89f510ea 0xaec46d8df302ee 0x27ac0858129136a 0x263c19b8a071bb2) (w 0x18406c86750cde 0xb44013821100ae 0x25d403481cf0072 0x1146f940d181a2))) (q (q (w 0x15c03080d10466 0x8441988069039e 0x1a401c82d1004e 0x37645dc8df28073) (w 0x1a40e780391bf2 0x18402b80270422 0xe659a8638804f 0x1164b082e91299)) (q (w 0x15e4da811f12b9 0x1e2030cf2112d5 0x9e42de4069885e 0x21fc177889a81a3) (w 0x3124134839681a7 0x29643e440fb860a 0x3fe13c868901fb 0x5aa080c3f50c4d))))) (q (q (q (q (w 0xb84172833d1d26 0x1bc435e8a2901d2 0xdf4039853708a6 0xc8419d87448207) (w 0x3ae2083c1631d12 0x41c2e084e71cf6 0x1cc29b8755168e 0x22c046810786fa)) (q (w 0xe1c081833d05ca 0x1cc7a487b1070a 0xc641c1410386fa 0x1cc0f081e70586) (w 0x15403e410986fa 0x21b202ac0ab015a 0x161c70c40ab81be 0x4365d58486815b))) (q (q (w 0x43e173817d0f15 0x48607688cd1875 0x4a61fc8da3014d 0x22e209bc0271251) (w 0x1820a0c9c102fe 0x50e79088b302fa 0xa520a3ca9d1381 0x14e43fa84e31b8e)) (q (w 0x312c0ca8eb482cb 0xef4389419d8dba 0x6ae2c688648353 0x26dc0dacd151365) (w 0x76e28189c483b3 0x76634b849303b1 0x9a0efc79f1305 0xe120f4c0791db6)))) (q (q (q (w 0x3bb20fac9751d9a 0x38ac37d423f8a46 0x1c03883f28493 0x19e39a806684d3) (w 0x150213fca391465 0x10746d8428d8806 0x155426f42a383de 0x7c456a8e488563)) (q (w 0xb3e54480788597 0xa1c36281b70099 0x96c1cb404d8602 0x3ea168c199036f) (w 0x1bf207dcc4906be 0x13944ae42e3964e 0x1392175c17111b6 0x7bc55c40fd81fa))) (q (q (w 0x73c03c42f5872e 0x223c1538df285f7 0x2b1c1f381991b36 0xd0e12d8078854f) (w 0x97e1b7825f1105 0x1e21a9c2fb05b5 0x3f21aac3051b5e 0x362c16d826f01b2)) (q (w 0x1b347894361860a 0x362c1fa8c2886c7 0xe861438e8715f2 0xe8e17f8eaf0725) (w 0xe962e08a310d05 0xda45298193013d 0x14fc00f409f85fe 0x196c3928c7d041e))))))) (q (q (q (q (q (q (w 0xa3c22e8b8906ca 0xefe245816886cb 0xf3c25580f109e9 0xc40178b528783) (w 0xfdc1168c5e805f 0xf266f88a968063 0xa3c5ae822d0596 0x2e22165c2b703e2)) (q (w 0xfdc06380311cc2 0xb2c63e4031801a 0xb2e14782d705ba 0x26942ee860b1445) (w 0x2401882dd0596 0x177403c4031851e 0x25dc20c89688597 0xf3e4b9897112ce))) (q (q (w 0x34c21f2c03d014d 0x2c846c043f3837e 0xfcc33043f78af6 0x1b2c38443f99ade) (w 0x14040b644098752 0xefe1de83be8817 0x3922206c5f11819 0xd9c52543c98792)) (q (w 0x21e0438072883b 0x2dda153c2a700e5 0x1cc440a4423875a 0x10d60048bd4885f) (w 0x1ca21ec73319f9 0x1cc456944459342 0x10261d8840888af 0xc7a231c7351079)))) (q (q (q (w 0xebc55f431f8e62 0x119e21f8c8a875f 0x9a21fdcac107f5 0x394455d42698372) (w 0x11f61d48c6688db 0x277a241c17b0a95 0x20c03944878e66 0xfe61fc865e8107)) (q (w 0x28ba257c7311051 0xe7c57044c5873e 0x83e6f0820e873f 0x7d2086c3a90219) (w 0x1ce464641f580e6 0x11ae39b846a8993 0xe12054c7350151 0xf9a1c2c37d00e6))) (q (q (w 0x1b6c2314445888a 0xec61d8847c88c7 0x43223ec3011d4d 0x1b6c054410d875a) (w 0xef404481208153 0x136630e85e08243 0x307a26ec25700f1 0x3b4470450f8262)) (q (w 0x14660cb85d08a2f 0x2ac21fbc4a107ed 0x17841b2451d87fa 0x177c2218831039a) (w 0x2b1c359436586be 0x3b6c1f345419db6 0x1504359857b0a97 0x15962a586b28ac3))))) (q (q (q (q (w 0x2bcc31086c90791 0x19642978df507ee 0x110c332836515ea 0x2c0c1af8a750bbe) (w 0x8a4097856118e2 0x2e8a1b2c5650a82 0x7340d586210bc6 0x177c2218df3081a)) (q (w 0x15846388b030a82 0x33b20d5c3650aca 0x2b2436486430166 0x33ac1418e010d9e) (w 0x31c458185df0886 0x388420b8e308167 0x6ac18181b31af2 0x4c409783650166))) (q (q (w 0x15042b2835f0452 0x2c6c03c40b38ac2 0x6ae2a081990166 0x11da0e6c30306a5) (w 0x178c38f84370c7a 0xb46e282d50a92 0x6ac25381cd01ee 0x65c2b2856100da)) (q (w 0xc0c2a081990166 0x3dc18185cc81ef 0x32417d82d28357 0x3dc0d585470186) (w 0x33a207bc5610606 0x17342b085470186 0x195c32e84208357 0xbfc1c580110e4a)))) (q (q (q (w 0x110c00689130356 0x15942b08a750bbe 0xef44d141ab81ee 0x129c03c867313c6) (w 0xbfc1c58b7b0daa 0x177c22188c50aca 0xb520e6c5410332 0x8a66e58e91064a)) (q (w 0x37cc36a836f0e45 0x1f744d184a70452 0x15942b088bd13e6 0x231407b81cd0916) (w 0x1fd4557844300da 0x444b8c5d0eee 0x346c2ef81710b6a 0x66405985610d66))) (q (q (w 0x3b6c0d58541032e 0x11ec2658cb48167 0x3de7a38a75192e 0x1c7c17a85e305a9) (w 0x10ec53b83031b3a 0xa9c2448da51be6 0x17444478b6301ee 0x177c2218f4714ce)) (q (w 0x15842a085650d66 0x3de30980b38166 0x3b44000828d13d5 0x2cc2da85df1db6) (w 0x3dc2a0819702e2 0x2efc4cb40b39e62 0x1aca07bc927089e 0x19a444b40b38166)))))) (q (q (q (q (q (w 0x6640598089110a 0x3372059c5410bbe 0x1e20d5c35f152a 0x8a605981cd9b3a) (w 0x8a46f98a8700f1 0x3b6c35983e7111e 0x8a61aa80b38166 0x6ec05983050545)) (q (w 0x1874342858a8507 0xb52146c0b3060a 0x1b6c65081571bee 0xa0a0abc0b3060a) (w 0x223c0ab8283851a 0x92c33b42a3872e 0x1c01483af0432 0x31436082491ba2))) (q (q (w 0x110c6c582db1b62 0xc1436d8ca10bbe 0xdbc6e58157051a 0xb6a124c0b31106) (w 0x19cc23e42a794e6 0x178479d8b1a85a7 0xb560598305051a 0xa8e05983050545)) (q (w 0xbd61d182bb1405 0x31241e182a314c6 0xc0e05889c485ff 0xb52192c0890bbd) (w 0x178458d81cf054e 0x372c153c67302ae 0x97c03c866f04b6 0x16d409b8325112e)))) (q (q (q (w 0xc1436d8ca10606 0x19bc15342d58166 0xc1436d8ca11b5e 0x29cc79d42a78166) (w 0x21dc00f8ec48607 0x19dc181863b184e 0x1b043c4868507ea 0x177c22182db1b62)) (q (w 0x2cc18286db1942 0xa9c03c4303851a 0x3c1476a89b4864b 0x11f41fa866b0e12) (w 0x1b346628d0906d6 0x177c4e283250376 0x2cc18286db1942 0x1dfa1a9c2d50dfe))) (q (q (w 0x28414e803700d6 0x8a412681570146 0xde05983050722 0xdc1b7836b02ad) (w 0x268c28f8c04806f 0x278c12485af03e6 0x293c01b828d0506 0x22f444b87790ebe)) (q (w 0x6643e987850006 0x177c1be83530b6a 0x240c4e880b30db6 0x4dc16a86ff02e2) (w 0x177c0f487d2806f 0x4f40f48d1a80d7 0x1fdc2a289b48143 0x38ac4d180c30b9a))))) (q (q (q (q (w 0x177c27b851f0b92 0x240c4e880b3060a 0x3640cc889702e2 0x8a612980788147) (w 0x278c2fe86311691 0xc2ef844103aa 0x183c03c81c71e2a 0xb5c01680a30dfa)) (q (w 0xd843e4832304de 0x28409b895d068e 0x209c527844107fa 0x1dd43bb87790f4e) (w 0xc44b808900d6 0x165c4fa8f150332 0xc142ef8171006e 0x3ec17f40038166))) (q (q (w 0x2cc182813d0006 0x165c1db88da8007 0xf0c0f782a302ae 0x2cc18280fb072e) (w 0x376467540378006 0x1ae05983050d9a 0xe440f7822902ad 0x65c2cb806b06e2)) (q (w 0xc1401b88db0326 0x356201bc0030166 0x97c6d8839104da 0x6fc0dc836f1b5e) (w 0x1ae05981e9060a 0x7a4035830302ad 0x1ac04f88da80d7 0xde01b85970006)))) (q (q (q (w 0x1ae05981bb05a5 0x7a42cb8037054e 0x236c0cb81cc806f 0x55a04fc0370006) (w 0x65c1db809f0786 0xc14001803711b6 0xbd40ab40038166 0x312418283970466)) (q (w 0xe9201bc1cd0166 0x25744fa8d1b068e 0xc059830511b6 0x7a401b819702e2) (w 0x92417d8156806f 0x220c6e58d7906de 0x27e0598037060a 0x11f40ab8daf0535))) (q (q (w 0x2cc18280770506 0x1de01b809f03d2 0x1ae6d7806b02ad 0xc140f4828300f2) (w 0x55a04fc0370166 0x372c6bc836f051a 0xdc03b809f1106 0xc9201bc0b3060a)) (q (w 0x2cc1828dcb1af2 0xc140354077806e 0x1e403b82830166 0x40437c406b83d2) (w 0x3cb458d82b513f2 0x24a4339806b060a 0x1de05981e91b16 0x26646918d271105)))))))) (q (q (q (q (q (w 0xc1436d8ca10052 0x19cc03b83a103d2 0x31465380b31252 0x2cc1828d8b05b6) (w 0x2cc1828e748053 0x178401481d30fde 0x35d203bc9290ce6 0x19cc03b8c2b1b52)) (q (w 0xc1403580291252 0xa6494866f0166 0x114c06c8a1b1bbd 0x2cc1828f2d0376) (w 0x271203bc06b0006 0x16145cf409f806e 0x36d41fd8d250766 0xe842538be91956))) (q (q (w 0x2cc18286db1942 0x1784014800d006e 0x15c79880348143 0x177c04f8443136a) (w 0x268c68285948147 0x3cc405040fb93c6 0x22405180fb00ee 0x24a42ef84431d7e)) (q (w 0x7a444b8003013e 0x149c3d78abc8007 0x29c1f789ff144e 0x1c40948d950086) (w 0x3cb40ab86c3048a 0x32846ba81cf0576 0x1c03580370db6 0x220c014809103d2)))) (q (q (q (w 0xc1412d83970326 0xde201bc0030166 0xdc757824b0416 0x24444183970326) (w 0x1ac059830504b6 0x24a40f480030052 0x1c1218bd28007 0xe8c6928928806f)) (q (w 0x5c41cb80371b16 0xc1436d8ca10006 0x3d2c014800d0166 0x2792001c0790cd2) (w 0xa64b7884903b2 0xde79289a91165 0x10e45880df1271 0x14d2035c23d1ca5))) (q (q (w 0xd9c35c407185de 0x260c08f894e80ef 0x28608f8b6c813f 0x28e004800d0129) (w 0x2ce0c18469083d 0x1354613823b1215 0x1cbc4bc40fb9546 0x11602289308203)) (q (w 0x25144ba82e913e5 0x135411d8c268253 0x60e174843c82af 0xef40b441cd9372) (w 0x1524686854c83b3 0xb24538826083df 0x8ce793898e8417 0x1aaa121c0ed1281))))) (q (q (q (q (w 0x151c5b980c3035e 0x129c5fb841b09de 0x32452441af8f5e 0x356c12142498196) (w 0x90e14a816915da 0x5b450884651cd5 0x8961f0822484bf 0x15c2136c12d1b71)) (q (w 0x12040ce42838862 0x364273419d9d3a 0x35cc242810c851b 0x1d6c5b18b1c821b) (w 0x11e4086429b8b22 0x4366258dbd1642 0xa4425583c11b59 0xa9e6ea894e8547))) (q (q (w 0xad6089811f1195 0x152169cc011cb5 0x35a01fc265007e 0x186c532405592ae) (w 0xbd63608b7e85ab 0x1d4c49a8c5d110d 0xbee2e0853d01da 0x1e9c71e8c5115e1)) (q (w 0xbfe3bb874f0eea 0x25a2181ca810fe1 0x24e2182c8b105ce 0xbd40a943259dd6) (w 0x27ac20c89e286a7 0xd564d189f1136a 0x25921b0cedb11b5 0x2a9423f43659722)))) (q (q (w 0x352a1d0c49319ea 0x1a2c66443a38012 0xcd41458b8a875f 0xc246b0428b8666) (w 0x10942168632876f 0x7b40f185fc8783 0x394415b815283c7 0x7b626a878905ea)) (q (w 0x25621e1cefb0df5 0x250a1e4c95b0bb2 0x1a2446e43e19aba 0x3acc4c843e79126) (w 0xf9c44c80790cea 0x22fc4af85371452 0x21e1f98087128e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117024657641046097),(1,1581239),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,810742502202146832),(11,239478555724340992991440336951216474191485872852090890),(15,1094496220117393614),(17,32342123342444148608417809),(18,616563661211475943816483684552),(19,131953946189999),(20,69290918202838283242896288751320490034),(21,118761685377159),(23,1094484123408851079),(24,133603213631635),(26,594281948618137117805397671962),(27,15033663521),(28,576519582752784426),(31,4300385880692834866341770484220049),(32,1139542659805175976),(33,119858981978135),(34,9150449853955188408377),(36,1427393350175690777636576004053539818221813778),(38,9187573047676252905653),(41,126033247002113479417102347),(42,3394610782210772647958),(43,131956026589211),(44,497712046973484638866670493838),(46,6494024117452704669832),(48,123158187737121),(51,36574286124867380446691360),(52,129205167079578),(53,856730678146176996345218302044),(54,8117553796211801292946),(56,4722911482202137485337),(57,1572993),(59,9335146978822566682758),(60,174),(61,544755278406032920444406988938),(65,616562149537521436536150958209),(67,626470807011752066867260178529),(71,74962256289190918019350625),(75,9187577558973267247304),(76,14362787991),(77,3408064),(78,131951864848417),(79,981897980947316763),(80,12765628834200420999227),(81,113259563843727),(84,623994928667409467759575965746),(85,4722776342875020197913),(86,1139531115805499549),(88,1080987618580373519),(89,576514084792033297),(90,1080966725443477638),(95,594277110037081025293767598159),(96,1884387),(103,1080982120351064202),(104,4722884429266077171738),(105,1116971876250738704),(107,157232310468630),(119,118477903405421912725274630),(123,827014676889565655717609332750),(124,12618090910408166268998),(125,626472924476817994562544238760),(126,4611951758295341178902),(127,4612203964823819755545),(128,1117015865776078881),(129,2028436574841048498591740620718112),(131,1115127105272572548936901141727482351823437830),(132,6491138615640113003696900110884896),(134,8412728725735952588945),(135,292764215704494094),(144,31133049957884130555592721),(145,1825580289944514897476308764278790),(148,1117024661869609017),(155,16107659447),(156,1026944424327389391),(157,1121515067424448672),(160,126458870415393),(161,15033958433),(163,8634112177563386011744),(164,75264635367604908268863694),(166,157232310435854),(168,73450656103665879947215002),(169,76473745663674068514472104),(170,139104932995265),(171,1139547611231649965),(173,8301994203254759858316),(178,542264285573855104046893105174),(179,264946674421302465400360058894),(180,1540279456911474758),(181,157232310468622),(182,12987084341976316444704),(183,157231907782670),(193,96718677800160054364004384),(196,1013428676904624273),(198,1558296054712582170),(206,9187505493128194007185),(212,103367400792108542871592982),(213,9334921798841533825192),(214,98416089710726),(215,8966176086696251818199),(216,14905419600110310195234),(217,92918531571846),(218,916146359274931756155043266610),(219,869295894897623185),(226,194621209362531),(230,6490985157319089344654892337651744),(232,15436898479),(235,1558296054712647754),(236,12618036865563303231567),(237,131956429471833),(238,41874576557865098696580131602163679366),(239,6937153602761000305435512970862614),(241,1612345298024603689),(242,1000363755031125274863698772038),(244,1532087),(246,9335174031209676865708),(247,8929210537655118545042),(250,96723363809152957745070112),(253,12987084341976316379168),(258,19949416044135956002979846),(259,1342130966025822218),(261,26297162157928486757777430),(262,599232500292500697545736077446),(263,73450582465323217091780786),(267,12987084341976316444752),(268,1053944578930204810),(274,25942769225122153660669548427196984680334556897306),(276,12953460909),(277,1540279456911376406),(279,7140032177226632345231824473825312),(281,1080990368231252039),(282,9187505493131415527581),(286,1135026965348057115),(287,1139547610023633080),(289,103371644007166285533864018),(292,1139547611231117459),(303,67797767510161627584789409332214644768),(304,1540278906820018198),(305,9335151511563211866289),(307,576511335945879578),(308,6494033124651959435403),(309,106114953126033),(310,8412728727936787808413),(319,576510784042172430),(320,282270278373146871828672757766),(321,2211030263823540322784191168659484),(322,968375087236817043),(325,73450656126184428645122202),(326,680113916235669554),(330,1540279456911474710),(331,1089973376620331187),(332,1089971177462849682),(333,626471714997582534824546246801),(337,8966171580347039801491),(339,12482887738),(340,136352328237113),(342,131947502886987),(344,38690238350585758451458080),(346,102265051111451),(351,7302553858654304744000000899833896),(357,227),(359,127005875388566),(360,1013416031379906705),(361,119859250954267),(362,76473745618639724729868509),(369,9187523509180333392056),(373,10552618576337819631638),(374,11437526317883373985814),(378,1139547611231617193),(379,203417369329699),(381,62266394973584953698418714),(382,614054529363309102598229131288),(383,710635919714376543991970873366),(385,34758794277440158672560150),(386,981890277923299383),(391,136352328261814),(393,136351858475181),(394,123158188490785),(399,37783211944481459865616416),(402,981886985562406939),(417,12953460881),(421,114859759342597481028821024),(425,76473745663674070930456748),(426,916148777938759212642279800882),(432,1277980),(433,9335174029561348759733),(434,113262583201825),(443,1292565532004139034),(447,136904768463029),(450,1441187618913386528),(452,14362787863),(460,1139516821147566234),(461,38690238431659348105814095),(462,355821206349496334),(463,2332724718724998253256490438705158),(464,284754017687192385712879280150),(465,8966153565948462940307),(466,55617339787097661344317466),(469,1135044011537080521),(471,9298280541962477576307),(472,75264598469620858474914005),(475,1121502422638174368),(479,12618523262569463603279),(480,1630361895557537869),(481,75264635376617605148655798),(482,4929207435027467398317500863725768),(483,1139544311555875029),(484,8634112156672665083962),(486,1558295504352788506),(487,7505090787060779112545626662371378),(496,8634112154473641828406),(498,62871559003791606865297543),(500,9150593985088197378198),(505,9335142475223409205418),(508,73148867591322213893497014),(509,1053963273782313099),(516,1139547609620979900),(517,106390195037559124419862560),(518,130304208887976),(519,12175328519691929477130),(520,68917073739274662092333259),(524,111829881547431942942285874),(526,1139531114798792861),(527,576514084792041504),(529,9335147007963584798933),(535,12987070831177165439005),(538,8486488680436113793171),(542,11806479192865622130720),(544,1504246261309063182),(546,1135039059909247105),(550,1504246261309063238),(551,1504246261309030414),(552,1504245711217672206),(553,70370891841550),(554,75264266360668039331635410),(555,12987070831177367224352),(556,133605831188693),(557,8929061902373466005673),(558,133605831123122),(561,1035928528602734689),(563,1090001416650145997),(565,76472675203001665288863776),(566,9298280542513307295960),(568,599232500292505204447992463560),(571,9335151511563212128460),(574,76473745650164369345388712),(577,3800421136337515782161),(579,37782289463144991978422286),(588,38689869442725882091987023),(589,12470404365078758055954),(590,12470512451469814947858),(591,12470512453668838203410),(599,563003285641101341),(600,8966135553199758000274),(601,599233709255209296722970951818),(610,2028471242300489109506482273075206),(612,37783396411922745173442592),(618,1139547611231649980),(620,1121524965713928361),(622,12953460905),(623,38689205310399632579715104),(624,2066283061724913516558),(625,576514084792107040),(626,1288061931168702486),(627,576491542320398358),(628,38690090862199362336251929),(632,4722911466257004249113),(641,131955757424729),(647,986391134678147211),(650,16616688715104353277841031299877453839),(651,12618036865013211848759),(652,1013430876934512797),(654,1504317188130594886),(660,9150598488137800417440),(661,76472601740338977031028882),(664,1040449725516931207),(666,576527280542253112),(667,3539072),(668,3440768),(669,3408000),(670,3506304),(677,16913465473),(686,7018560560291902968519433935601686),(692,123314123386407213708361757),(695,1013416031379955869),(697,2515266406971510306941989988876316),(703,1117024664017354841),(714,3473536),(715,138554573062273),(717,557138303620693416452831789070),(718,1094495120471548054),(721,563013731606028348),(722,12987052816778052313120),(723,38689205310393581574504470),(725,57491443542417847953778846112267059206),(726,1558304301049856011),(727,12322888959833724805134),(729,576510782230208526),(732,16175120611),(733,118761685434439),(734,576493191252230170),(736,70370891874326),(737,1504253408134668358),(738,15705383139),(739,32342160285471893740584982),(742,116010826260627),(749,16106922017),(750,1859759),(752,15705358563),(753,136355885244595),(755,1693423836756484184),(758,1121502421832769696),(759,1094502817254269082),(764,1835104),(769,1966186),(770,576514084523606048),(772,562985691509047338),(774,4722884455657577693222),(778,1085473625686147217),(779,2744448),(780,869297544769175725),(783,576524531696156754),(784,1139516821147631786),(787,1080992019110232232),(788,1008912432020971553),(791,1288059731944095769),(799,576529479565672540),(801,130305953980587),(802,563016481593065532),(807,32947139636544433371283490),(809,15975398314778928013338),(816,1080994218401956012),(828,15089733922307694616582),(829,287236849089221411937397956634),(830,576493741612023834),(831,11806479223652350337056),(832,1139544861982597307),(833,576493741612089370),(834,1139547611231748280),(835,1139539363686260893),(836,1288061932712206361),(839,940873120095320660024565923891),(846,544988887132012576),(852,5050921699085469258634026959601832),(856,16107561038),(859,544971292731113504),(860,8965964399368870273158),(861,36272091640008663909163026),(862,576496490458251296),(863,921139219441970303187357696050),(872,1026942225773822109),(873,1135043461982863540),(874,1117027414004367540),(876,9298276039463032750258),(878,1026944424931295389),(880,1080969474154668091),(881,12483682362),(887,8412728726288929980573),(888,576496490189815840),(898,96718788228419618550841369),(902,4237315833064303522959802078134545244209348674),(907,10552375365460568571926),(908,4722884455657577725994),(910,12322906976431257542726),(918,4722803382066446860314),(926,14351864145614343323654),(927,13651153631026661179442),(928,14499438098204019736582),(929,14647012050793696149510),(930,14315123789751604543522),(931,2312442301262406305528384630046738),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,12886179873),(940,30225064172449968842620944),(942,10552519497145680920598),(944,4722884429816101527578),(946,3449113),(947,3514649),(948,3547417),(949,3209985700644520198170),(951,3514653),(952,3547421),(953,3383583),(958,626472924439766858985140256943),(959,14794739135668052885538),(961,576504185160384529),(963,1751932143837470730),(964,1139547611231617208),(965,2066283061724913541134),(969,9335174029561080512725),(970,282280554095039643588122443794),(971,9298276038914215706680),(973,3350835),(975,846820508149126327687409426454),(977,3547447),(978,16107405345),(979,3416379),(981,75264635322574957832405161),(983,1094495670428688586),(986,8681324441756734285428465414176794),(987,3547457),(989,2028448957264014187361744988487686),(991,14647165200672710262850),(992,1094498968963309715),(993,14942313105852063088706),(994,15052993570294320398402),(995,4722659249834464329753),(998,3285347),(1002,13208337187768711700553),(1003,1080992017096761512),(1004,1135041812513849533),(1005,3514703),(1006,1540297598853333017),(1011,100953275899579284265820174),(1012,3285357),(1015,131951194357894),(1016,1288061930967343126),(1018,3449175),(1020,3514711),(1023,3383643),(1024,8929070911221921120426),(1025,104878779481598909382877239),(1026,75264635336085756714516649),(1027,3514715),(1030,69521167673662056447795350),(1031,810742502202245148),(1033,75264487757631218826027176),(1035,3514721),(1036,1116972981198831736),(1038,1053941280395296874),(1039,136355885326525),(1041,224308023345251),(1043,3449191),(1045,1288077326546059289),(1047,1288077325875019802),(1050,3416427),(1051,3481963),(1055,15033565217),(1058,102816485294234),(1059,3210003717241516040217),(1060,3416435),(1061,3449203),(1062,1932092074401251350),(1067,297140974714950986839901093940),(1069,563003285842886688),(1072,436896997308579865),(1073,2066283055127843782678),(1076,869290946961080477),(1077,38688983926947801589170246),(1078,576510784042172438),(1079,3416411),(1080,1982578),(1081,576509136654090262),(1085,27506088022592307956236302),(1086,819754099772031030),(1088,10470162465),(1094,539804123670973337397513945110),(1102,623991300930593783970790047776),(1105,98967590600728),(1111,1630433370859986986),(1123,986394433816969373),(1131,1035930179346415643),(1137,133605831155925),(1138,824241204979908742),(1140,981904030141407378),(1142,837768498281513018),(1145,927840490828922958),(1146,119856431841313),(1148,981883686357368922),(1152,534855082268526168386226962446),(1154,8412728729038447386839),(1155,529900603208819065450215505934),(1157,1026919683100868776),(1164,569517102317698549896393785358),(1165,1753174),(1166,55009334778163521982234638),(1167,1094478076094881962),(1168,9335174022963675136160),(1170,1013430876330262673),(1174,8965964399369407144070),(1175,1094478076094660755),(1179,8966144560948835467414),(1207,576524531696025650),(1213,75264561508571018922795192),(1214,1523770),(1230,14315123807345938333762),(1231,68916815340722098231640220),(1234,133605830647955),(1235,16106840087),(1239,1288072926284922897),(1247,1288079524898250777),(1251,109412029908202684592807978),(1253,1687630),(1261,123314123386405014953541657),(1275,105557411504145),(1277,106390194929469433955590176),(1280,2629919),(1282,1139544861915488429),(1284,136355549806681),(1285,1121530462131069129),(1286,3449209),(1287,1008908577555570715),(1289,1585320401054597185),(1290,1035947773545725979),(1291,38689205292379183065022486),(1292,869297544165040273),(1294,1288061931168702478),(1295,869297544769192109),(1296,72538648572195291275821096),(1300,3547423),(1301,1080983767806124125),(1305,1288079525166710798),(1306,7342742365850772844723108072390698),(1307,1094477525801844870),(1309,118211527385238),(1310,102816283074587),(1311,1288082823433101326),(1312,837771247731761298),(1313,139104596893867),(1314,8412728728488691105946),(1315,168796671290074395025922142542957067337753),(1316,1139547611231568050),(1318,1139513522008596634),(1319,3481935),(1320,1094477526137757862),(1322,139104597278893),(1323,1121529913046163637),(1325,70370489188366),(1326,9335151509361906786461),(1327,133604757094575),(1328,916151800548492188690220367922),(1330,1139536065151606984),(1332,1139531116141191322),(1333,9335079445721829867674),(1334,8080619773467974385802),(1335,104580938887782969943646267),(1338,16980418780),(1340,576496490458316832),(1341,4722884447410435317786),(1343,2547999),(1345,1288114711418036256),(1347,1139516820342284448),(1349,1139536064883155144),(1350,9150593984536427307062),(1351,3416445),(1352,1139534415481012378),(1353,255042247670909129261018431505),(1354,16980418748),(1356,1139516821147631770),(1357,869297543829495962),(1359,3039519),(1360,34758831188952601950634006),(1361,1139547611231699122),(1363,34759827313132582266470429),(1365,1139547611231748312),(1369,103366643761299),(1370,68917073748281311054004381),(1371,12765664862997775466522),(1377,1292583126337929242),(1378,131951059656719),(1379,136355549806721),(1381,16711983288),(1382,1135043461982617789),(1383,8634062630277010899082),(1384,9298010295746184970396),(1388,2028404384168011861222355525255174),(1389,136343804387383),(1390,14020088509751603503133),(1391,1094502817254269129),(1394,9335079442422691348680),(1395,986406529451647123),(1396,1080983765054578771),(1400,11585073225236054728730),(1404,1121529913448865973),(1406,76473745663674071132086487),(1408,76473708738656327737770163),(1410,8929070911222122463402),(1411,68917073721256414755258518),(1413,8486470663288824971398),(1414,1013428127551529110),(1415,1094495120404332698),(1416,1103514961828012178),(1417,1058469622188753101),(1418,118211594215559),(1419,8412710711340798935190),(1420,972895731106144403),(1423,9003105606939157643476),(1424,1026944424662982860),(1425,968389382498336903),(1426,564568668109027016408521334934),(1427,1121521666642092236),(1428,131949516038201),(1429,136352328261805),(1430,120410617782426),(1431,1080966172868272179),(1432,1026944424931451080),(1433,113643749955257344492765209),(1435,1139540462862344349),(1436,1089987120515678387),(1438,13651694059682874056754),(1439,9335174029561348718773),(1440,106115020226720),(1441,1012721392766761445256486690830),(1442,1139544862318362829),(1443,2028404386284037923462673126735878),(1445,1116994424628740273),(1446,4722929486155488034848),(1447,1819518574713471015),(1450,123709555318944),(1451,1117016417008984224),(1452,7261870236196289693586831184281622),(1453,103366643630131),(1454,1094477526070542490),(1455,869297544030929050),(1457,123709823721632),(1458,139104060407869),(1459,9298023808193931911324),(1460,4722848418613416312911),(1461,990912329109119178),(1463,118761684885527),(1464,73450656243292862095245459),(1466,1121530462131003561),(1468,1094498968963555482),(1469,1139544861244612796),(1470,7018293144695921571928420030791706),(1471,136905573990569),(1472,118211594494102),(1473,4722803382067185033238),(1474,123314123386405015691821122),(1475,1288077324331466777),(1477,8412584595705812050080),(1478,1012721393541574235948188811274),(1479,1013430876196315281),(1481,563003285104230429),(1482,4722830402015615115286),(1484,563003285842837578),(1485,2028466290842674116885172300431366),(1486,1292566082363932698),(1488,1121520016703504534),(1489,8634067138824709456076),(1491,11806479192865420607517),(1493,8855450584058294812829),(1495,1288079525166710806),(1496,8966135548799832473746),(1497,2028466291749516060052333485178886),(1498,12765628834750780792861),(1499,1558296054712647739),(1500,134702725243050),(1502,2454431560583041301546289728946210),(1504,14020088512500852293692),(1506,316941969902793790644325449754),(1508,1099011914909311159),(1510,14020088509750865256508),(1511,34759975017706602023297038),(1512,810745250980831265),(1521,846779546028187787),(1523,123709823844433),(1524,1094498968963571890),(1525,130306826453197),(1530,8633918497494601515146),(1531,118761685926023),(1534,62870636635062723996123271),(1536,119857236893723),(1537,8486475169637500305608),(1539,616567892894588977933727752392),(1540,1121520017039089872),(1541,12765709907790410670109),(1543,562985691509030944),(1545,73450582456316567458594962),(1547,8929066404873044705419),(1548,2515308503280075497729613917339700),(1549,13208413748962376736809),(1550,1139544310817661106),(1553,599233709292125307270466224332),(1555,1139547611231781084),(1558,1558361475721683003),(1559,1085491220019650705),(1560,1558296054712582203),(1561,1666447868389384242),(1562,9298276039463033012434),(1565,1288077325875019790),(1568,1139516820946133137),(1570,1396163716999209010),(1573,123708816728209),(1575,1026942225639629000),(1578,869297544366366874),(1580,12507189738243388162054),(1581,1396163716999208998),(1582,1288072926284955665),(1588,792729753094307879),(1590,1094493471136735379),(1591,76473561110659443088392348),(1592,1139540462862344379),(1595,9187573047126564462797),(1596,8929066404872709161106),(1601,106115489857593),(1602,1121529913046376658),(1603,8929061901822569136274),(1607,1139544860908806301),(1608,9335169527061367455956),(1610,1008919579114192929),(1612,1540294300318351379),(1613,2028466291749552967052931537059858),(1614,1666466560019808338),(1618,11437499272096421175334),(1620,1121521666105204940),(1622,10551947485560669921312),(1623,9335115471767922434203),(1625,128107534688406),(1627,9187577545776375972001),(1628,1288077323928805393),(1630,901329760961706433388141428779),(1631,869298093920854161),(1632,282280555275775397087943393298),(1633,851282596369686674),(1638,1094477525197996179),(1639,1396214294534086678),(1640,37480722140563735033741346),(1641,1666430276136091730),(1643,13355924648406880313355),(1644,1094495670428213395),(1645,8929206035155875692742),(1648,76169411027718040785748122),(1650,8929215044004330766538),(1651,1139547611231699154),(1655,777500098112323837167787278395),(1656,626472622208523650349258932396),(1657,1008926176184057889),(1658,12618090910408166268950),(1659,15436898511),(1660,1089990971021205705),(1663,8966090515553747280019),(1664,11806479192865622065184),(1668,1139547609419415733),(1673,16616688715103144019930474951534026758),(1676,927843788289327131),(1677,131953878859803),(1679,4722776353871411855374),(1681,8412584591307564245127),(1682,68915892971992665942253714),(1684,990912328639283375),(1685,842269349062525062),(1686,6936818041062713081990),(1687,133055739748507),(1689,9298276039463032791218),(1691,833262149740863630),(1692,995415378779332754),(1694,1080977166776803345),(1695,134156727500975),(1697,1139531116342124698),(1699,75264598406562216347639958),(1700,12765583798204147130397),(1702,55919534564749182701256838),(1703,846779546028163215),(1704,968374537145409671),(1705,9187505475537685807239),(1706,73146948904731627220058258),(1708,1139547611231781052),(1711,435806883542358030672054009992),(1713,2028466291749516073564784185065478),(1714,842274847292006575),(1715,9335151511563211866284),(1716,626471413208682846405227020459),(1718,1121502421899878560),(1720,972895731106365586),(1721,1026944424327389329),(1723,1139531114798727325),(1724,1139516821147680944),(1726,1139547610761617589),(1730,12765628834750780792858),(1731,990912328639144093),(1734,1035933474257379361),(1735,1116994968142667834),(1736,1116992769119412278),(1737,76471457997153916479946886),(1739,136354474958935),(1740,136354475982937),(1743,4908912641489139218137072927146134),(1744,134704335896755),(1746,1080981022584717456),(1749,8597218685024632193230),(1751,1139516820946280621),(1753,626471413208890032881357258924),(1754,1121514518809747640),(1756,8412728727934975844506),(1757,68917073743778261719703712),(1758,8412728725739174199456),(1759,193138594659002634868287946758),(1761,73146875099735434166681735),(1764,13208386729564038815782),(1766,1121502421430018193),(1769,990912328303599755),(1770,207),(1771,136903225057464),(1777,972895731106586825),(1778,13355924648408021327914),(1779,9150688575523980214422),(1780,1053957225595887754),(1781,13651113095330339184727),(1782,8412728729038313152669),(1783,623996740321928747607938826396),(1784,124806650757288),(1785,131953476337832),(1787,1026919682631073959),(1789,1135041812513841332),(1790,1135040163111444597),(1793,869298094524981419),(1795,9150404784419448447030),(1797,1121502422705234089),(1799,1117010367546597430),(1800,116562393989269),(1801,1094495120471548039),(1802,15089733908563463725062),(1803,123615100178949695544115210),(1804,990912328102273181),(1805,1058466323049701515),(1811,5132063722038993922395282962063532),(1812,9335151511560124752044),(1817,120410617364555),(1818,968375087236792467),(1822,11437499272096421175318),(1823,1121521114201645228),(1825,15906685155),(1826,1094495120404078731),(1827,846779546028318867),(1828,1026919682631098536),(1829,1139544311555645621),(1830,11806492703664571342873),(1835,126450682830881),(1836,869298093920878737),(1844,3394610782212584636438),(1847,11289920815357093109783),(1851,1914089222441812010),(1852,12470512453119216607250),(1853,14351864159359312551942),(1854,950361788171845811),(1856,8412728726285708402833),(1859,1121529912375124149),(1860,14351864157160289263626),(1864,139102986346675),(1865,2028404386283927211470834052063238),(1866,1121502422705283232),(1867,1396217593001820182),(1869,75264044999739703767072925),(1871,1085491220019675281),(1874,76473745663674069051441309),(1877,1639378441399263276),(1883,9335079445721964486801),(1886,5132066196407472442726687203328169),(1891,76473745663672971553325268),(1894,1135039057962213437),(1895,981870491076804751),(1896,131956026343451),(1899,136904768684089),(1901,241),(1902,76473745663680668939780263),(1903,981902378725490711),(1907,119857237680263),(1912,13208332681419566997542),(1913,1094478076094881946),(1918,950362888019001491),(1920,102266997989527),(1923,231),(1924,1026919682966642856),(1925,614090803336724210853124243600),(1928,85771571437601),(1929,9335151511563211907253),(1934,837755302261776400),(1935,131954281029665),(1938,10469777441),(1944,235),(1945,1135039057962475613),(1947,9664471073),(1948,131951865110561),(1951,9298276039463033053394),(1954,1121530463137849560),(1956,3383424),(1958,9298240000220115697696),(1959,126039482375448200147861563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd429f814b18dd 0x2a8c26680cd1482 0x21c0ab86c119ce 0x390c1868313072a) (w 0x8c40dc81bf0b6a 0x1662043c23b046e 0x1c8c35184cd0a7e 0x8ee2808604846f)) (q (w 0x42c48d876b1289 0xb7c1378a41066a 0xfbe3ed845087cf 0x3bca0f6c15703d9) (w 0xd6448f43f586b2 0x25d40c0889687ef 0x10b64fb888a882f 0x6060be818110fd))) (q (q (w 0x200c5db442d885a 0x47c1e6443b8926 0x37ac4cd44798926 0x17ac2f289ad13aa) (w 0xa6014853a88f7 0x22f223fc17d1181 0x370a265c0571056 0x1b7c2d144cd8012)) (q (w 0x2fda293ca7909c6 0x3bf4295452f9e7e 0x147c2ea454186be 0x146c2518c028a8b) (w 0x378c601451b8752 0x1a942558cc28ac3 0x2eba2b2c6c119ce 0x159426a456d81be)))) (q (q (q (w 0x69c6f288fe8acb 0x1cc45a645718346 0x35c0428e7a8b17 0x6540864085829a) (w 0x166613786aa821b 0xa6c0ad80751b65 0x16442e98c4b1ae6 0x56e3828e9280eb)) (q (w 0x16a62e88b8f164d 0x31522d8ce951715 0xce464145bf825a 0x154423287c48bbf) (w 0x27ec4ed84e30c0a 0xf322f8c53d102e 0x201c08c85c10172 0x140411545f38a7a))) (q (q (w 0x1dbc11245f7877a 0x14f42578b9314f2 0xc6c16242258ad6 0x14dc3d180df0b82) (w 0x8240f483f2895f 0x1254073855c83d3 0x15ae0ff824a8abb 0x19cc16d81d308c5)) (q (w 0x74c0ea84628bfb 0x756044848683a7 0x139a243cb631e15 0x1cc2e08a790636) (w 0x5ec4d745ff86fa 0x182e2538cee8c03 0x184e45e86691149 0x2aaa30bc6170e39))))) (q (q (q (q (w 0x174216ac1ed05aa 0x103419a461b8b22 0x2c3407a8ee71d0e 0x7c6ac82f519fe) (w 0x18762bd835f0006 0x189604487e7135d 0xd4c1e18a050bc1 0x3a1c00182d50d82)) (q (w 0x15442a9899c85ab 0x18b60c288b28787 0x85e2a98461042d 0x22f2318cbe910e1) (w 0x18de39a88c102aa 0x18e615c826517a1 0xdc462083950e46 0xe5231dc1710b0e))) (q (q (w 0x18e60b883930c72 0x18f6459862d1156 0x128c2698cd91ae1 0x228c6e68acd0da6) (w 0xc31e836d06d2 0x22cc31688ab0c76 0xda46e688a28c7b 0x18f431c836d103e)) (q (w 0x18e6459862d1156 0x22ac0b886151179 0x57427346158c5a 0x2c5a31ec2790ec2) (w 0x182c35385851e02 0x18f43aa8871094e 0xce445b82df0a6e 0xc453835d1152)))) (q (q (q (w 0xda44518265072e 0x1cc431c861506da 0x22ac0b8863b1186 0x3c9441f88b30c5a) (w 0x18dc46142659166 0x3c9445945858e62 0x230c7a788708c17 0x18a419c83710ec2)) (q (w 0x994458853b023e 0x22cc2c288a70c16 0x229431688ab0006 0x182e7138d6684cb) (w 0x1e2c6c88a93110d 0x247448c89070126 0x16c1378a370712 0x91c6a783310216))) (q (q (w 0x19d40b8891b00fe 0xe9c1ea405b8ce6 0x6cc63880330cc2 0xd7c19689a5041e) (w 0x25120d9ce4b0356 0x83e48d891d0f16 0x185644380891269 0x1fe411580b11b31)) (q (w 0x83c30a8c450f42 0xc1c481711236 0xcc1da83d500b2 0x6cc54c826f146e) (w 0xc1ca82df0132 0x7e40f88d670d82 0xd7c1c88e4b0356 0x7c402d824b0422)))))) (q (q (q (q (q (w 0xb7c6b381ab0d82 0xd7c33783950722 0x177472586690cea 0xcc202cc0030ce6) (w 0x1641048e4707ce 0x5c41c880030cd2 0x35a202cc35f072a 0x94c0d583f70d92)) (q (w 0xd7c02c825d04ae 0x9741af8e2880b3 0x16c1208bb880b7 0x182a02dc2570356) (w 0x1df458282130cd2 0xd7c001805b0722 0x8241f9405b80b2 0x1e4001805900b6))) (q (q (w 0x16e2c288b280b3 0x2c645e80e31289 0x20040f6861d14c9 0x1643438b3f0a3e) (w 0x2512071c00306be 0x83e03981b38006 0x32a411b85c51555 0x356426a843f0296)) (q (w 0x2cfc54a88010d82 0x2b1c1af80590732 0x52e03980030b2e 0x184a02dc05b00e5) (w 0x38c16a423781be 0x13546ac85c9081a 0x163401f40e38616 0xb560398d730ba6)))) (q (q (q (w 0xe6634284d919cd 0x37c21f3c57b0a8d 0x1b0467385e10f56 0xdbc6618297019a) (w 0xc563859706be 0x21c214bc2b300e6 0xbfc06b440d8d56 0x14e2038052887f)) (q (w 0x2a6429585411631 0xc05844d980b2 0x29ac4da452b80e6 0x1506563810b022a) (w 0x37c08f82ff0ad9 0x4441bb458580e6 0x248475b85a886ef 0x20140a945c58332))) (q (q (w 0x3c4a30ecaa30d82 0xdac6f9462d8d92 0x37ca31bc07306de 0x7060e181bd0382) (w 0x32da31cca9f0d11 0x1cc00185c90e36 0x7c56f8b308c77 0x1cc1ac83908c7b)) (q (w 0x150416f8aa08ca3 0x195e1078073072e 0xbfa32cca4910e1 0x32a475e465b8222) (w 0x19a4563465f9596 0x1ebc36a466580f2 0xeb421b891b136a 0x37c044848302ce))))) (q (q (q (q (w 0x236c33089e30572 0x83c45e8001112e 0x359c392898f13d6 0x19cc33786750cd2) (w 0x65c0cc81710b6a 0xc33283950626 0xc4e03980790722 0x9e41d6ca5f10e1)) (q (w 0x153c02a848b12ba 0xb1413781710226 0x26d44df87770e9e 0x65c46d83130af6) (w 0x22f406f839105be 0x83c0398079072a 0x9bc26c86651db6 0x26fc3bb874f058a))) (q (q (w 0x22f446d89b501be 0x17242bd8edb041e 0xe5416f81970626 0xc4e33280730722) (w 0x19bc1208bb904c5 0x94c12e82571be6 0x120e03980790626 0x9e42ec86390d29)) (q (w 0x18b446d86ad10e2 0x278c343826313d6 0x22f410786730cde 0x199412982571be6) (w 0xc4c12e848312ba 0x37ca131c07300f2 0x1e41298e0b167e 0xc4e039826302aa)))) (q (q (q (w 0x1a2c2c2877d12b9 0xc0aa894500f2 0x333c524448380e6 0x39a43bb848b0e9e) (w 0x153c0a5895d0ada 0x21c436084d51486 0x251402d80df0906 0x55470580031be6)) (q (w 0x98c1c8830905be 0x1e4189839502e2 0x2a54071448380e6 0x1cc131830902aa) (w 0x1c5c17f895c81c7 0x21c40b88155046e 0xe44071877d056a 0x120c0cb82630006))) (q (q (w 0x1cc03c8313072a 0x98c0aa8003128a 0xbfc34442b580e6 0x10c4a888b105a6) (w 0x1cc001893911a2 0xac016824a8627 0x34a451d84a901ea 0x8c42e783b31846)) (q (w 0x102439286f30cba 0x21c4189857b16f6 0x2a1c12980e30efa 0x2a5413182b50006) (w 0x1cc03c8dd50d0e 0x15ec59285488057 0x1bcc09980f50966 0x440a988f90d96))))))) (q (q (q (q (q (q (w 0x354c0d58d67001e 0x382c0018dd50056 0x5541b18a95056a 0x1cc03c868704c6) (w 0x9e44248c328057 0x4cc438877507ce 0x54c47c86890d5a 0x23b46b3800f0022)) (q (w 0x6ac451887d101e 0xd8c343802b1b5e 0x5547058003152a 0x1cc03c8263056a) (w 0xb61378d3e8057 0x1d3c43882c50d82 0x1a24088877705fe 0x37c16f825312ba))) (q (q (w 0xd8c6f98daf00b6 0xac4a280791c16 0x1cc001826302aa 0x1e4104814a81c7) (w 0x1a5c2458d288267 0x9e471e879d1092 0x1c9443886ad0cba 0x236c2c381570e46)) (q (w 0x37c099895d01c6 0x2a1c6d782df00b6 0x25144da83631be6 0x382c00182b50056) (w 0x1cc131815500f2 0x38e6548d088057 0xae03c866f0055 0x18da099c65b0d11)))) (q (q (q (w 0xac03c825d04ae 0xb4438414b80e6 0x20243aa8af10642 0x15ec47c81151b0a) (w 0x203c19c854f0e36 0x23cc798881d06e2 0xdbc1b580790cea 0x92a08ac0730056)) (q (w 0x3c00585c5012a 0x45453a8e491bee 0xdbc0a580790cea 0x256039802b06d6) (w 0xce4600867b0625 0x1cc015835f06e2 0xbfc17541158296 0x1cc015835f06e2))) (q (q (w 0x31a410541538296 0x2cb41de80a30916 0x42c46b8d190966 0x308c20a821902a6) (w 0xc48d838919ca 0x3cc41af837106de 0x19d4339819902aa 0x52c6b6802b0c76)) (q (w 0x254185823f00f2 0x28e438827900e6 0x1524428810b0ca5 0x197c24584330d2e) (w 0xce405184551812 0x19cc18581551e62 0x2546b6802b0c76 0x1ab403980790296))))) (q (q (q (q (w 0x28e360887104f2 0x30242b08dd708e1 0x28c08a891b0a3e 0x19cc35686c110e2) (w 0x35b4015863b0cea 0xc2c11f80790296 0x54a051c073012a 0xdc443884671802)) (q (w 0x1c7c0aa8f3108ee 0x147c1c4802b0c76 0x52c6b680a316fe 0x28e03980950006) (w 0xe6430e80cd1985 0x2540de830b0146 0xd7c1b5836f0006 0x25679880730056))) (q (q (w 0x278c44b8121131d 0x19d4051c0790cd2 0x19cc25581159236 0xe5c0b882d10916) (w 0x54e039814b00f2 0xb4424586730229 0x52c03c839702e2 0x100c43d411580e6)) (q (w 0x225c4c780890002 0x19a460089b513d6 0x330c08a8be90cea 0xd7c1b8800302a6) (w 0x178404a85b50056 0xb442458f310ce6 0x18da08ac07300f2 0x54e01580790cd2)))) (q (q (q (w 0x3c2c5f480231369 0x290469f881f16c6 0x19cc2f0835f0006 0x479889eb0716) (w 0x16d403c8675131e 0xdc446d8897030e 0x645e80730056 0x425580a31235)) (q (w 0x150416a8897030e 0x236c21188bd0cea 0x122c08a838b0cd2 0x3cc4015837106de) (w 0x19cc04a8153037a 0x121a000c07300f2 0xb5440f8f010746 0x19d435186ab1762))) (q (q (w 0xc1c586690846 0xac1af837106de 0x1e433985e1037a 0xc82011cf3100e6) (w 0x35c3ba87a70b32 0xce446d82370222 0x19cc2f0802b06e2 0x8c1cb81711e62)) (q (w 0x1e404a81530002 0x1e433480730296 0x8dc088843e8003 0xdc40b88edb11b6) (w 0x21c40a580730056 0x8dc32b40238002 0xce4011866911b6 0x54c0de802b06e2)))))) (q (q (q (q (q (w 0x52c0398079012a 0x1994000c00110e2 0x1d4c344805a8047 0x18744388af10f52) (w 0xce47988297037a 0x5546f9837111b6 0xdac1b780010046 0x236c08880730056)) (q (w 0xac1b8802302aa 0x3b6c4a2400180e6 0x1cc00180010047 0x1e4015835f0dc6) (w 0xae2a5800180e6 0x1cc1c982bb0df6 0x80c1ce8ad880b7 0x27ac4c781c90396))) (q (q (w 0x19bc33a807f13c6 0x92c13882770ce6 0x71c0d083230642 0x4443ba88630f4e) (w 0x236c3d2895d0d12 0x8dc10d886906b6 0xb7c2228339117a 0x1cc03c8397072a)) (q (w 0x476d89d1041e 0x344c1018052812b 0x9c413b839d168e 0x7240e5895d0222) (w 0x69413782c70662 0x1dd43bb84e10e9e 0x27ac4c786010112 0xe2c10d866f0cea)))) (q (q (q (w 0x274403c82df088a 0x83c11b88bd02e2 0x66444b819706c2 0x278c2cb8073012a) (w 0x246a029c0011db6 0x28409089b517d2 0x21c413786ab0916 0x5c408882ff0642)) (q (w 0xce44f1819706c2 0x27ac2ee80530722 0x1dd443787a70cde 0x1e433a898f0c02) (w 0x66444b820f046e 0x1cc2cb8095117a 0xcda051c0011db6 0x12ac1258be91d9e))) (q (q (w 0x36ac0f98dfb0d3e 0x147c6f98cb70dfa 0x257404186190ca2 0xc33a85dd0146) (w 0x165c04a81970056 0x14c1c880011db6 0x1e4339807300f2 0x3b6c181820e80a7)) (q (w 0x11142b78596812b 0x3b6c00082531be6 0x1e4039805304ae 0x2be44098e868147) (w 0x94c6f985970056 0x14c12b8edb0002 0x456783807900e6 0x189c129837f1be5))))) (q (q (q (q (w 0xac00085970a4a 0x1e4039805304ae 0x2272090cedb1e0e 0x20c4ae80ff0cea) (w 0x147c45e81210726 0x165c015800309ee 0x5d41298445041e 0x96c44b80a311b6)) (q (w 0x3b6c03c807300a6 0x4544388f070002 0x176433789ee8243 0xd143a688590d7e) (w 0x7243d3884915e2 0x25407f87750342 0x1b6c13c87f10222 0x37cc14e89d10056))) (q (q (w 0x21c44f180a311b6 0x94c7838257022a 0x22f4039807900a6 0x476d820f046e) (w 0x25745dc86fa812b 0x37cc222802b012a 0x95c090800104a6 0x3b6c03c807300a6)) (q (w 0x42e8859680a7 0x25740998870812b 0xac03986511d0e 0x26d2051c20f01be) (w 0x1f6404481670bde 0x1bf422f898f1b4a 0x27ac60486750df6 0xde4109832b0106)))) (q (q (q (w 0xd8445e80df0146 0x2540b8838d032e 0x225c107802b0006 0x14c116844505a2) (w 0x403980790b2e 0x1bf431e897a812b 0x28c1bc80830cea 0x65c1b085cb117a)) (q (w 0x1cc03c8003071a 0x11140e085970056 0x2540008053045a 0x95c02d8f08812b) (w 0x8b42228095072e 0x704029807300f2 0xddc3f8405b8002 0x25602981ff04f2))) (q (q (w 0x1e402d8e0300a5 0xd1c4fa40a380e6 0x1fc43ba87a70646 0x4441078237117a) (w 0x16c40cb836103fe 0x1cc01581c100b6 0x1114104895d0b2e 0x403c80530146)) (q (w 0x257202dc0790cd2 0x20c051c8db108e 0xe441cb8339032e 0x246c02981ff00f2) (w 0x165c45e80730006 0x28a07fc0010056 0x7fc19c836906b2 0x22f4039891b00a6)))))))) (q (q (q (q (q (q (q (w 0x14943eb8af88147 0x94c2cb81c11c92 0x1cc03c825d04ae 0x16c029802b0002) (w 0x1bcc01682c4822b 0x1fec3d180ff05be 0x83c1de852b0456 0x19d433489e3131e)) (q (w 0x1e448d81150ce6 0xb602d84f70056 0xb428f86690b2d 0x16c015800100f2) (w 0x65c55388da805b 0x8245c5895d02e2 0xb7c2228309045a 0x70428f891b01fe))) (q (q (w 0x1e476d8597041e 0x14c015800100e6 0x3fe016887100b6 0x21c40cb809511b5) (w 0x14ac45e820f005a 0x16c2cb851f1236 0x1e407f825d0056 0xe4a016c00100e6)) (q (w 0x39244ae802d0146 0x94c222805304ae 0x16c2cb851f0382 0x1e407f825d0056) (w 0x16c2016c00100e6 0x147c01683590106 0x94c2cb81c11c92 0x16c07f825d04ae)))) (q (q (q (w 0x1e4000802b00a6 0x2eaa000c0730006 0x21c2015cc3511c6 0xe8c438402d999a) (w 0x1b8404e86bc80a7 0x16e000895d12ea 0x1a0c13388670d1d 0xda039c0011e92)) (q (w 0x1860b8806110d2 0x14f2041c4cb12e9 0x2fc4fa40958002 0x187a051c00113d6) (w 0x2fe00084930d5e 0x110207fc1190ab9 0x414641159936 0x16432a80e28243))) (q (q (w 0xc240e183631afa 0x4ce253887081c7 0x21c20a5c28710e1 0x1a8c43841538d4a) (w 0x59e353887082ab 0x21c20baca3710e1 0x1a6c43841878d42 0x6f60008386834b)) (q (w 0xa620e0c0010701 0x1a2c25a41c38d16 0x5b6000816c8417 0x21c2107c6c110e1) (w 0x437442198d8e 0x8fe00086ec8463 0x1b9a129c0010dc9 0x128c43842638002))))) (q (q (q (q (w 0x9de252887084e3 0x21c2143c4ad10e1 0x1a7c438428d8956 0xa66000870e852f) (w 0x1c420fdc00103f5 0xa3c438429d8002 0xad63618870851f 0x21c2149c29310e1)) (q (w 0x41c142918522 0xb5600084528577 0x138a175cb0f10e1 0x2de443842ff8002) (w 0xc4e61a88708607 0x21c2191c00109cd 0x42784345984e 0xd8e0008a1686c3))) (q (q (w 0x21c21b5c0011789 0x31dc438436f8846 0xde63458c9086ef 0x21c21bfc68b19b5) (w 0x44354381878e 0xe1e0008f488707 0x14da1c5c0010a69 0x429c43998002)) (q (w 0xe8e000853a873b 0x2da21e3c0010b29 0x427444098002 0x108e00085bc882b) (w 0x21c221fc45910e1 0x42e0444588ba 0x1156000870c88a7 0x339222ccafd10e1)))) (q (q (q (w 0x1a2c1d5445d8d16 0x119e3458cf88757 0x21c2241cb1f10e1 0x424c448798da) (w 0x128e47188708933 0x1c12252ccff10e1 0x304c43844a78002 0x12b63458c868957)) (q (w 0x21c225ac0010c09 0x1a2c60b44cb94ae 0x11b6345846c89b3 0x34ba270cd4710e1) (w 0x430644e38d16 0x13a6497887089cf 0x187a278c68b1aa9 0x34cc438452b8002))) (q (q (w 0x14de55188708a6b 0x21c229ccd3f10e1 0x384c438453b8db2 0x107e000841e8a7b) (w 0x37f22a0c0010b4d 0x2f24438454b8d16 0x15be52888708abb 0x2cca2c2c68b19e1)) (q (w 0x431f45958002 0x166634288708b2f 0x21c22d3cbb110e1 0x434145b19c8a) (w 0x17060008e4c8b7b 0x347a2e4c93710e1 0x435e45cb8002 0x135626a88708bdf)))))) (q (q (q (q (q (w 0x21c2302c78910e1 0x12c4438460d9d4a 0x187600087188963 0x179a26fc00109bd) (w 0x45c145e78002 0x18b6000872c8c3f 0x1e0a31bc0010cf9 0x43b046398002)) (q (w 0x18f634587968c77 0x379a31fc68b1b3d 0xf1443846518d16 0x8be000822e878b) (w 0x21c2329c68b14c1 0x1a2c22d46579dba 0xec61d8887088b7 0x21c2047c001011d))) (q (q (w 0x3074438465b8f82 0x199600087b48cbf 0x832338c00110d9 0x2dc4438420d8d16) (w 0x19f64d288708cf7 0x21c2341c0010f8d 0x1ae4438401f803e 0x1a1e3d788708d0b)) (q (w 0x21c2347c92d10e1 0x4133415182a2 0x1a5e000888c84cf 0x29ea34dc00113f5) (w 0x2d74438469f8002 0x12ce34584b28d43 0x11c2351c0010de1 0x3b1c43844718d16)))) (q (q (q (w 0x1a9e35488708d4b 0x21c2354cce710e1 0x1a2c58846ab9d0e 0x34600080d08d67) (w 0x2aa024c0010091 0x400b40ab8002 0x1ae60008b94802f 0x16ca1cdc0010735)) (q (w 0x401c45b38002 0x102e000840a8073 0xfe20b2c00102c9 0x452d43f98d16) (w 0x1b0600088728d7b 0xf3a158c0010561 0x41d243cf8d16 0x1b0e3458c78874b))) (q (q (w 0x25ba018c03110e1 0x13443846c58002 0xbe0178870809b 0x21c21f9c68b07e5) (w 0x1a2c05446c7990a 0x7be34581ee8153 0x21c21aac68b06a9 0x924438415782ae)) (q (w 0xbee00082fa8493 0x21c203bc07710e1 0x6bc438435386a6 0x3ee07d8870835f) (w 0x29e2145c28b10e1 0x403846c98002 0x9fe000827e80e3 0x97a17ac2f510e1))))) (q (q (q (q (w 0xa8c438425f8002 0x15962b288708547 0x21c21fac3f510e1 0x405943f787ee) (w 0x149e00085268167 0xa634580010051 0x17c223dc68b08f5 0x1a2c26645f18002)) (q (w 0x7b60f68870899b 0x56a2cec59d10e1 0x1a2c59c415b8002 0x14be29788708d97) (w 0x21c2112c0010449 0x4257451b8a36 0x17ce00085f2895f 0x8ea0f4c68b03d1))) (q (q (w 0x430b423b8002 0x600082168c2f 0x21c210bc68b0c15 0x1b844ae402b8056) (w 0x25c451a89688c17 0x13a62748d2c8d17 0x1ab414e838710cd 0x1b3e0998ace8d9b)) (q (w 0x3a369c2e70d91 0x2b3a12ac25904aa 0x176473b42598952 0x6ec23e46d5878e) (w 0x11f632e8a5c8377 0xb9c32ec2790645 0x1b5e4ba88bd128a 0x117236cc08d02dd)))) (q (q (q (w 0xa0c14c445d96d6 0xe72141c6af1782 0x1b8e67a86df8fea 0x23241b88cbf1221) (w 0x63c0c58933110e 0x5cc464418b8322 0x62c49d8591031f 0x63c453418b914e)) (q (w 0xdc414d8722831f 0x5f449d89331896 0x24fc453818f02fe 0x229a0c5c18b02e2) (w 0x62e0c5888702f6 0x3a020c7c26f02cd 0x36ec28c4191832a 0x11d46de429b832e))) (q (q (w 0x65c14d86dd0b1e 0x11d651483988537 0xa2a28ccab50ba1 0xafc35f458f86ba) (w 0x1dfc3a688551066 0x1e215fc2e105ca 0x18a403c46dd9cb2 0x237a372c3710c53)) (q (w 0x10ee46888cb0876 0x5cc45483a11161 0x62449084f70876 0x8dc44081710902) (w 0x246c01b80030316 0x153c532875700b2 0x23520c5c0370af6 0x36f20b9c8b702e6))))))) (q (q (q (q (q (q (w 0x16340b9818b1ae6 0x5c444080370b12 0x16443728142806f 0x3142e44037806e) (w 0x5ce25586310cfa 0x15e45f58caf1659 0x4cc28f8b210626 0x63a0c5c4a30c62)) (q (w 0x131c295418f8d5a 0xf8c3ea43a1891e 0x105635784148877 0x361a174c2e90575) (w 0x3cc266448f8afa 0x274c33489228957 0x16261ae8394899b 0x16365d7811f1585))) (q (q (w 0x163a33ec84d0129 0x8e4053458f899a 0xc3404386808473 0x181417a84cb06a6) (w 0x1e2043c4cd041e 0x1334086430d8496 0x13346548d70821b 0xece26683b286a7)) (q (w 0x2c1a302c4cd1489 0x13345454681899a 0x4e626681388dcb 0x301a373c4cd1641) (w 0x133459346e9899a 0x4626680108dd7 0x2a007c4cd001d 0x1334654400b899a)))) (q (q (q (w 0x116626684588ddb 0x1bba368c4cd0da1 0x133448546ef899a 0x1bd62668ae48de3) (w 0x348a380c4cd1a49 0x13346b94703899a 0x1c1e2668c4e8e0b 0x1722384c4cd162d)) (q (w 0x133430645c9899a 0x1c362668e9a8c1b 0xf12387c4cd1c91 0x133433d43c5899a) (w 0x104626684108cf7 0x2cc20a8c4cd02a1 0x13346f64711899a 0x1c56266899e8e27))) (q (q (w 0x8d2353c4cd0d4d 0x13345c54235899a 0x1c662668f088e2f 0x36e2012c4cd0049) (w 0x133407d471d899a 0xa2e266828a81f7 0xb8a136c4cd04d9 0x13340ce42e3899a)) (q (w 0x1d62668074833b 0x17122d4c4cd0b51 0x133412a45c5899a 0x646266819084ab) (w 0x146214dc4cd0535 0x13340b94519899a 0x62e266818a82e7 0x2712266c4cd1209))))) (q (q (q (q (w 0x316424f47218cd2 0x1ae433e84b9017a 0x114c023808d077a 0x45422740bd85aa) (w 0x25fc3348916822b 0x127e2aa84c8889f 0x83c0f68b450dd9 0xa8e33782a28973)) (q (w 0x1326045811d02d5 0x1cae22780db1c2d 0x12e2396c7051811 0x164c39344b9803e) (w 0x280415d44d389a6 0x20ac4c0472781ae 0x9c4ae472f915a 0x1cce2be85d68e63))) (q (q (w 0x175a39ac46103f5 0x4340c047378e0a 0x35a0c0c1430eae 0x17b403c4739973a) (w 0x128e25186a48e77 0x113c2a985511831 0x6bc58986e68aa7 0x155c4da41af8266)) (q (w 0x60c4ae475b85fe 0x27d44ba894513e6 0x3a40e58b588307 0xea4296837e8ebf) (w 0x70400189748ec3 0x28840e481e1128a 0x706326864b0e16 0x39ec05d8e150245)))) (q (q (q (w 0x10040b7899d0f8a 0x1b5431980510896 0x240c4e886b50382 0x113c15280210bb2) (w 0xb54224841e8043 0x153c2bd89c5006e 0x263c01089f508ee 0x3646ea852b0d32)) (q (w 0x26d427684f30916 0xb7c6e485fb0ec2 0xe9c1ec860f07d6 0x176404b86f70df6) (w 0x212441a89e313d6 0x1edc1ce88270746 0x94a010c3991452 0xde30885fb07ba))) (q (q (w 0x1132028c64306f1 0x1eea0e0c1d70b6e 0x75c1e680470b86 0x141427d8b9b0b96) (w 0x23f2129c44f0926 0x69e0d081a71de2 0x11942648e890785 0x25425a82ff0ea6)) (q (w 0xf7430b4379889e 0xf7622785b70786 0x112e1628a7f01ad 0x1fba276c2291be5) (w 0x1b222dbc12f0262 0x196a2e5c9750c16 0x145450e45fb8596 0x1d4c13a821d03ce)))))) (q (q (q (q (q (w 0x16f431b85cb00b6 0x2744481809508a6 0x27430588db12ba 0x17ec04ec44f12ea) (w 0x4bc08580af0006 0x18bc45e412f824e 0x236c08580950ea6 0x4be0978945024e)) (q (w 0x30c3188cf700a5 0x3b422940c98192 0x9c5fa45159346 0xbbc0bf8066804f) (w 0x148426689f3138a 0x2712033c54f09ee 0x1e940bf85218afa 0x12947988ace8bf7))) (q (q (w 0x1ab426b83b300ce 0x172406288bd02ce 0x4bc2a38b2d001a 0x140c0b244a5850e) (w 0x12944d1812f0162 0xa7226bc9c5128a 0x9bc54781670d5a 0x3b427280fd0eea)) (q (w 0xf9c46d89f5068e 0x151c2a784d70afa 0x268c4ae8287025e 0x22f207ec945094a) (w 0x4bc2a380fd0bf6 0xd0436640fd850e 0xc148897502ce 0xd1e4ae89f5050e)))) (q (q (q (w 0x15ec4e2857f05fd 0x151c2a783470cb2 0x3f4148812f0cf6 0x6142904347850e) (w 0xc4ba83470eae 0xa1c097854701fa 0xd1e0ba806881fb 0x3409780fd0012)) (q (w 0x135e3428078894b 0x10342f0867317e9 0x3f40048175094a 0x3f6006812f050e) (w 0x112636084490969 0x22f407082d503b6 0x12964e281851346 0x334006812f14d9))) (q (q (w 0x4a431e44e580f2 0x2d3c0e587488a43 0x113c0768c450592 0x13966ea84e48c1f) (w 0x982034c12f00d2 0x8ca160c4e70582 0x122c34c82c10cea 0xff4573854d1346)) (q (w 0xe8c01c87f91092 0x19cc4f185d9012a 0x27ac0138bf5128a 0x7fc07e800d00d2) (w 0x9e09784e5066e 0x27aa034cd1b0139 0x19bc34a809d8bb2 0x19cc4f183a31092))))) (q (q (q (q (w 0x1d240f242c180f2 0x46c046869103cb 0x19f428385090ea2 0x1ae41e3845305aa) (w 0x274448189e30466 0x184622780e1131e 0x46c046868d03c9 0xb0428385090ea2)) (q (w 0xf1c22982d50cfa 0x278c11986110d72 0x263c4e88903015e 0x3f4013895d1baa) (w 0x22f40be89a301c2 0x19cc227800312ea 0x67444b41e580f2 0xd843a989f30c02))) (q (q (w 0x9e44c780ed012a 0x22408742c1928a 0x65c0ca8975112e 0x251413c898f0582) (w 0x1e9468d8452821f 0x251407688bd021e 0x9c4ae8dd503ca 0x28fa087c9a301fa)) (q (w 0xc4a284750892 0x76c070817f12ea 0x268c4c788bd094a 0x43e6ea810f138a) (w 0x27d416f81810879 0x25d40348d431c6a 0x139409780af0006 0xe1c3d8810f0952)))) (q (q (q (w 0x43e013895d01fa 0xb7c0c981b700f1 0xc8c36b88db112e 0x22f406f86890c02) (w 0x251413c80950ea6 0x25746ea898f021e 0x45207ec0fd004e 0x5b2087c0950fb6)) (q (w 0x43a08aca2b1e72 0xce4369410f88be 0x135c0c0c17d025f 0x4940ba8c5512ea) (w 0x63a0dbc00d0012 0x1f7403883610916 0x6444d189f309ee 0x1fe444b810d033a))) (q (q (w 0x2574055809502f6 0x22f407e89b5036e 0x2ae070845280e3 0x4344d180e10ce1) (w 0x225c044827e836f 0xc44ae81b703cb 0x3f44da8dd5131e 0x2514001897502fa)) (q (w 0xae40b3407180e2 0x7c4595828d1be6 0x38416b82dd1346 0x22f4148800301b2) (w 0x1c603888bc836f 0x38403c82a31345 0xd040ea8727131e 0x55a0eac0fd136a))))))))) (q (q (q (q (q (q (q (q (w 0x15c0ea89f50b22 0xc1c0188df312ba 0x22f40b880fd0602 0x65444b819712ea) (w 0x1a0a0eac2df00e2 0x323c39180570672 0x25d445e8591041e 0xd0434141f1832e)) (q (w 0x13a2151c95d00ae 0xa8c097c125025e 0x251403c81f113ea 0x5c407e800903aa) (w 0x1c40cb8975117a 0x15c0db845283ab 0x3f40ea830f026e 0x6de038819702e2))) (q (q (w 0xb5c0eac0d908a5 0x1c40b880fd00ae 0x6de09b8291036e 0x1e40b88009025d) (w 0x25140cb8975117a 0x1a0a097c071036e 0x4bc4ae8057095e 0x25d40db894505ce)) (q (w 0x1c40b88197117a 0x1a3c4ae407181fa 0x25d400483390682 0x3174358412f8006) (w 0x3f402b810d112e 0x3406786650ea6 0x3f402b800312ea 0x1d4c04141b792ba)))) (q (q (q (w 0xd0407e80570cca 0x268c001897512ba 0x25741a08079036e 0x15c0ea800312ea) (w 0x364a0dbc13701fa 0x7c60068009024a 0x1a046f9865108f9 0xa145d0880d1702)) (q (w 0x7c4038845b0b9a 0x1d12067c00d019e 0x6f439e833d049e 0x20416f84a70576) (w 0x9fc06787b10032 0x3c1c03c83870ce2 0x26d44e88903015e 0x2574001897501fa))) (q (q (w 0x22f40db89f503e2 0x291a067c44f112e 0x1fd4213829509fa 0x3843bb8e690b1a) (w 0x26d44e884930106 0x20e22788bd12ba 0x20c4d1810d019d 0x1c409e85b501fa)) (q (w 0x6dc4fa81f10006 0x33e0be88bc8107 0x20e00189750106 0x28e07e8f310145) (w 0x11cc0dbc639131d 0x5ec37387130ba6 0x6f428c81b6837b 0x5ec0418945046e))))) (q (q (q (q (w 0x263a0dbc8bd112e 0x10544f9870d0146 0x20c4a2859113ea 0x6dc4d18493117a) (w 0x28e07e89b500e2 0x4e408580d500f5 0x28a42e98cb908e6 0x33d404487fb131e)) (q (w 0x28c2e884f7179e 0x225c0bd81b71346 0x1c407e89b5001a 0x20c4a28237117a) (w 0x8dc27b86e280f7 0x26d40388083128a 0x28e03d819101fa 0x1ec051810d1345))) (q (q (w 0xc8c0c08b5a80f7 0x9e422540a385ce 0x28a06ac95d00ae 0x25d417380d5024a) (w 0x1ec0b888bd032e 0x1c40418945046e 0x3b44229407181fa 0x1e9407e807100f7)) (q (w 0x1a2041c23700e2 0x251409b80af0006 0x3792041c0710106 0x1caa051c403197a) (w 0x20e451480d70992 0x1f343f481c50146 0x127209cc7eb0fda 0x156c2af81390156)))) (q (q (q (w 0x2bc6058bb5079a 0x22f476888db1206 0x100c2fa80710f4a 0x26d4041866b13d6) (w 0xb3a055c98f01fa 0x35c4a280d90522 0x2ac4048a29137e 0x3f476888db136a)) (q (w 0x1c43d288bd0106 0x38402989a28157 0x22f4055845301b2 0x1c476880830f4a) (w 0x1662029cdd501fa 0x1c632b85370c0e 0x25d44fa812f1d99 0xc430540838006))) (q (q (w 0x76c070861e8157 0x4be45e89c51346 0x127425f80ab0289 0x634025872b0fda) (w 0x28a43b887ff02d6 0x187c1b5881b1022 0x136c24384f7022a 0x2bc46d8a2b025e)) (q (w 0x61407e89b51206 0x14c4e2800312ea 0x1aec19040ab917a 0xdac40d84bd0eaa) (w 0x20c2aa8457063e 0xc44ae865913ea 0x3f44da80af0db6 0x25d40c28291057a)))))) (q (q (q (q (q (w 0xa3402989c50006 0x127a018c48709ee 0xfa432f89f50106 0xa34078803113e6) (w 0x61414880fd136a 0x14c4e2800312ea 0x8fc1ef85528063 0x27cc17c859510c2)) (q (w 0x5b43bb8a0d13a2 0x20ac3b9881108ae 0xb62041c1851346 0x14dc0638e3f00e2) (w 0x129c041865902ae 0x153c4fa81f112ba 0x1ec4408816d08ae 0x268c0ed882b0ee6))) (q (q (w 0x61445e80ab0062 0x26d4001829112ea 0xc602989c501fa 0x14c4e285db0a29) (w 0x154a038c031128a 0x5b422b82a507c6 0x28344088231047e 0xd8c22587770ee6)) (q (w 0x204237408381ae 0x1efc74487e30992 0x2ae22785510786 0x27cc04180df1179) (w 0x3f44da8053138a 0x31e018894513a2 0x251406382ef1179 0x27142ed803113e6)))) (q (q (q (w 0x31e0298a0900a6 0x330443784250319 0x35c02a85410eea 0x5fc28685130aaa) (w 0x31432c88bd13ea 0x2bc27b84ef01b2 0x14c4e289b513a2 0x3f4038828d09b6)) (q (w 0x1a0c4ba4055818e 0x27d426a833906e2 0x20440b684570a9e 0x35c30f877311b6) (w 0x15445e817f01be 0x26d40188945018e 0xc602989c501fa 0x1202ac44f0e85))) (q (q (w 0x113c3a44005889e 0x31e227874a80e3 0x15ca078c44f1719 0x113c3e14115889e) (w 0x4e6227899c825f 0x1cf20a2c44f0f89 0x113c3a04157889e 0x6de22784548303)) (q (w 0x19e20dec44f10ad 0x113c10241c5889e 0x7c62278bbc83b7 0x39ea102c44f1d11) (w 0x113c2b44231889e 0x48e2278122847f 0x276a140c44f0501 0x113c0244285889e))))) (q (q (q (q (w 0x41e22781068093 0x5a148c44f1685 0x113c0814017889e 0xa8e2278b848207) (w 0x97a152c44f1b7d 0x113c2f8425f889e 0x56e227815a8583 0x212112c44f0449)) (q (w 0x113c1e14085889e 0xa0e2278282859f 0x22f205ec44f0179 0x15bc4a282d985ce) (w 0xaec16f86f903e6 0x25d40b6881b0f6e 0xd9c020835f1456 0x1e4a020c20f0672))) (q (q (w 0x31bc268843f1e8a 0x10426a820f0b6a 0xc062ee86a483e7 0x1e41808675003d) (w 0x10426a81f30b26 0x10642d852d13ea 0xce42d141f38bb6 0xc2c35689f50722)) (q (w 0xb1a17acb7f05ea 0x28840e482c31cde 0xa8406f83228587 0x192c142879b0586) (w 0x25144e885a30b2e 0x1e8c289850d0006 0x32ca161c5550732 0x25c37b826f0242)))) (q (q (q (w 0x27d416186ad02a6 0x3cc44f585e1010e 0xc4a2831713c6 0x140c45e82df0436) (w 0xd6c1ca81710082 0x37ca043cf070c32 0x21e355808705ea 0x1040b885891e71)) (q (w 0x3cda043c08709ee 0x4860b883b704d6 0x13dc355813b09d9 0xa5c6b8850284d7) (w 0x37cc38c8a1f1566 0xe3437d86fd03ee 0x13dc355826b071e 0xc04381210082))) (q (q (w 0x4866958078810f 0x1a8c15082230eb1 0x7240be89af0b82 0x240c4e882c7058a) (w 0x2543a9898f13c6 0xe643d183870f62 0x251406f894505ce 0x236c50c88968393)) (q (w 0x37c4df80790c02 0x1d4c4a2898f136a 0x7260e48975012a 0x72409980fd1ae1) (w 0xc462a8ed08393 0x1fbc0ba80c301fa 0x30c00680f48187 0x16dc2e4400d8006))))))) (q (q (q (q (q (q (w 0x88e27480788187 0x22f44df88db06ba 0x2543a989b5128a 0x9ae001800d0186) (w 0x2d446d89bf1179 0x251404a875304d6 0xc00680c3136a 0x1c8c10c83e8801b)) (q (w 0x27d42a7835f08b2 0x4cc2da842f02da 0x2d6006853d09ee 0x27141e285e10315) (w 0x18bc3b98811016a 0x2e0427a83d3117a 0x4cc00189451646 0x1e940ea800d0a7a))) (q (q (w 0x2400388db026a 0x20a05ac10b001a 0x5fc4f98a0905de 0x25144e885b5010e) (w 0x2d2a041c8bd0006 0xe4c03c851f1aca 0x65c45e81c90b12 0x4d6001835d0536)) (q (w 0x271445e80df0105 0x4b44da8f07026a 0x42c0018945016a 0x31541378322816b) (w 0xbbc06f80831da2 0x22f44da808713e6 0x2d44e28003128a 0x236c0cb858e8107)))) (q (q (q (w 0x20c04a8753137e 0xc4a289b5117a 0x1e8c6674083816a 0x5b4356881b02ce) (w 0x27cc2fd82ef00ce 0x13341a988bd138a 0x13dc06c854f0e0e 0x15342e48547165a)) (q (w 0x2d404181330a7a 0xc4a2800d0012 0x28fc02380d6801b 0x1edc5148769002e) (w 0x22f40b68adb1036 0x3cc2a78353128a 0x17242a38b2d01b2 0x3f4099890313a2))) (q (q (w 0x19e0c2853d09ee 0x2044082813f02d9 0x18bc3bb87730eca 0x61417380df0d06) (w 0xa3c07982dc8107 0x236c04188bc810f 0x25d4033810b025a 0x14f427b89c5001a)) (q (w 0x4cc58a8087128a 0x16c435080f480cf 0x19c2db80c30fde 0x774274406781fa) (w 0x17c03c86a10a1e 0x133429e87ef0b62 0x3f42a6854707ce 0x340998067091e))))) (q (q (q (q (w 0x21e08584528107 0x344ba81770106 0x4cc033848f11b6 0x6bc2f0408381b2) (w 0x13d40c584cd07a6 0x19c04180c30b3a 0x37c16240678266 0x15740a9894504de)) (q (w 0xe741c5874f0d5a 0x25d417c84f70bc2 0xd3c0f84083801a 0x3c1c04189f2816b) (w 0x20e79888bd0a3e 0x3c1c1eb8a3b0b9d 0x20c2798067003e 0x2f9c30b40c39baa))) (q (q (w 0x263c00f8f3113d6 0x19c4da80c307a2 0x20e04184f3076a 0x1e2061cf1f1389) (w 0x2e6451589f500ee 0x19ac4f584030812 0x271403389b507ae 0x13cc2458dd5131e)) (q (w 0x102207ac4ef0106 0xce44f58be31456 0x1edc1748f3100f2 0x27cc0478399128a) (w 0x23e4c789b512ea 0x192432381a50ded 0xffc4f581b7042a 0x2e642048a8f07fa)))) (q (q (q (w 0x1b6c24589d10746 0x1040f689f50aaa 0xf641e583eb011e 0x27144da87ef01ea) (w 0x7c4c7800d0186 0x13bc245828d1baa 0x23e033808309e6 0x26d402082ad0381)) (q (w 0x263c00680c3138a 0x19c04a88070fb6 0x7042358f4c81eb 0x4a479889eb0806) (w 0x1f6c40380f513e6 0x7c047802f012a 0xed42458dd5131e 0x26d44ba84f309de))) (q (q (w 0x20c06189c500ce 0x111c0b5402f801a 0x55c08c85f3011f 0x11943a982cf0992) (w 0x5434e809505fe 0x1044f9890313a2 0x19c4da802f09ee 0x3404180c3138a)) (q (w 0x1dc4fa4041931e 0x1d6c42d807911b6 0x19c4da802f09ee 0x3404180c3138a) (w 0xc8a017cdd50082 0x13dc275838b031e 0x1cdc20b404181b2 0x7c00681710186)))))) (q (q (q (q (q (w 0x1b2203bc0671baa 0x9c403b80d7147a 0x1d4c03bc26f075a 0x4a402080950646) (w 0x364006897513e6 0xc8a020c945005e 0x364006897500ee 0xb6404a8753005e)) (q (w 0x364a2800d12ea 0x13dc28f81f31389 0x19c4da8041001a 0xe22006c13700f2) (w 0x6e401f402f8006 0x1060018dee807f 0x19f2033c3170d2d 0x13e408a40778916))) (q (q (w 0x107c50985c309fe 0xe1c40883c7149e 0x30e09985468107 0xc4a07ac1570271) (w 0x24c03c41058bc2 0x18cc11081da8127 0x14c209ac4031bca 0xf1a09fc5e1030e)) (q (w 0x1e20c3cdc90ea2 0x84403c418b8426 0xf6c21584c4831f 0x6de2038cd6834b) (w 0x257419d82050e89 0x25d20e0c90313a2 0x212c15f40cf819e 0x1a8c2ec833d0ea2)))) (q (q (q (w 0x303c2f783c7073a 0x240c4e889eb0d6e 0xb9c06f80d48393 0x80c084810681ab) (w 0x34413f87b10f46 0x278c0e483870732 0x41e4f5890313a2 0x42602b863b12b9)) (q (w 0x29042a78c2d02cd 0x183426a820f10de 0x15b406a87750062 0x182c1a089f5117a) (w 0x15c15e895d12ea 0x4a018c339136a 0x1a7a009c36d06d2 0x14cc66940d58a9e))) (q (q (w 0x13fc27c8b9a83b7 0x126424980ff0706 0x201c3fc8753077a 0x8942f741f1812a) (w 0xfbc04a41f386a2 0x2cbc4a24211877a 0x124428880f48427 0x5b40fd84250096)) (q (w 0x205c0b58c311a92 0x3d62ab8753100e 0x31a0b6c54f08d5 0xb54229808d0232) (w 0x239c49e82c10e56 0x85604a87530992 0x11842208427083d 0x16aa10cc0950fb6))))) (q (q (q (q (w 0x2532112c16b011a 0x892135c969023e 0x2ae229816b0156 0x2ebc046818101dd) (w 0x4e2077c4c91466 0x132410283790a16 0x2aa0c0c0950ea6 0x201c3a9846108ca)) (q (w 0x16d431440ab812a 0xa3629c807884e3 0x9e431d85df0645 0xd7413288a8851f) (w 0x16d4792817f04e2 0x147c09d801284cb 0x34e16f80d30726 0x4ee08686690f49))) (q (q (w 0x19a42ee865d0055 0xc8c13785348057 0x22241cb85dd0cba 0xd741b882571ada) (w 0x97444b40138026 0x37c0698013072a 0x5c4001802302f6 0x1c8409d88810c26)) (q (w 0x1e2009c07904ca 0x71c16440918122 0x4ee79c89c481a7 0x270212bc70300f1) (w 0x434216425d9b1a 0x4e00981430eae 0x3a132cb810765 0x82a138c37506e6)))) (q (q (q (w 0x11fc4bc40cb8196 0xa6e26c80788417 0xd2c23284c30379 0x216c5e680730a4e) (w 0x18b41a085550b16 0xe1c3d883a3151e 0x6f632a834480e7 0x99a150c17f1175)) (q (w 0x103a156c45316de 0x27aa02ac0550f9e 0x1a6c0c042c39db6 0x6061c388110ce2) (w 0x139a167c08d0389 0x199200dc01b003a 0x1e216ec80701b2 0x82403c42ef90d2))) (q (q (w 0x5460a880788413 0x25a217ac2df0d91 0x26c2180c26b0d3e 0x1b4a187c8f7017a) (w 0x11c00b431f8682 0x5b60b682fe802f 0x25c21a2c44905a9 0x395a1a8c9650d72)) (q (w 0xd461b283510d72 0x10ea1a9ca1900f1 0xd866b180c71046 0x12d44c388f10349) (w 0x11c00e834505fe 0x1fe414a845305aa 0x1ec400b41a5812a 0xb5418287670ea6)))))))) (q (q (q (q (q (q (w 0x24e404a838708a6 0x5e47b89ad12d2 0x8aa14ac2770d8d 0x1ae43fc8985034a) (w 0xd144e041a5812a 0xa920d2c1a51316 0x1b8c0ef401d803a 0x5ac027821083bf)) (q (w 0x11940ec839f0116 0x28a43fa8a4f0b86 0xf1c17f84b501d6 0xef435c8399073a) (w 0xc1650789aa854b 0x1fba1b1c9af1111 0x69c152436981fa 0xa21b5c39d104e))) (q (q (w 0xd52014c6ad04de 0x84e1d188490426 0x7964da81e50e61 0x26ec4a58cad12c5) (w 0x57406a85d686ab 0x5c407c867d09ee 0x35624980950ff2 0x264a1b6c82f16f9)) (q (w 0x140448489e7017a 0x179c4ec4373834a 0x107c223818c86eb 0xde410283dc8707) (w 0x27644a489ed071b 0xe3e04a87530992 0x20ec2f280a31399 0x100c2f98156873f)))) (q (q (q (w 0x132449e89430272 0xe7a09cc0950ea6 0x169409c8181040a 0x1a6c1c1838f0aa2) (w 0x114c2648571102e 0x2543a9816b011a 0x25a40be88b08273 0x11842b381fa8303)) (q (w 0x1d34142825e83f7 0xa1617e81fb05e2 0x28a43ed84f70c49 0xbc61cc8095096a) (w 0x20440e281fb0545 0xd141c38453011a 0x3a7c21642fd85aa 0x102c4f9434582e2))) (q (q (w 0xe7e151825e871f 0x97a178c46905e1 0x7ec2d281450a16 0xeb6074814c84bf) (w 0xb3e16a82cf08a5 0xb3c07480e5018d 0x11740958de8859f 0x15f42e985d10e3a)) (q (w 0xf0e20886868767 0xf160b889250859 0xf2e03c84ab08c5 0x254403811f0271) (w 0x4bc11f87348273 0x4be1a481b10e9a 0x246a11fcc6900f1 0x278c1e5857f06d6))))) (q (q (q (q (w 0x3c1c4f9898f13a2 0xcf40e0436b9db6 0x17fc3648c1b036e 0x27ac09489450bb2) (w 0xe74413898f13c6 0x27cc783809b106a 0x3b6c798836b12ba 0x9342b541c19baa)) (q (w 0x3b6c0e089c486d7 0xf2e11887448383 0xf46100864d0c69 0xc6431a8eab0071) (w 0x1d3442188590d7e 0xe74425833b067a 0x80411386348633 0x7ac0f081868403))) (q (q (w 0x176436486a30632 0xf4e76d89f283c3 0x56c038808102d5 0x1d6404280dd01b6) (w 0x1d2040c1b10e8a 0x93c0404075832a 0x274445e8075112e 0xe1c3d8860b1206)) (q (w 0xcec19c80950ea6 0x1d659486a3067a 0x3cc403a8b290d91 0x3b6c1e981c112fa) (w 0x193a03acedb13ea 0x1b2417981e71206 0xa6411386450862 0x1abc1a0838710ce)))) (q (q (q (w 0x2882040cc0f13e6 0x176429580370976 0x10c4113808113c6 0x209c0f382f30532) (w 0x1b24322885d10ce 0x1abc1c3839d181e 0x3b6c4f9895d0682 0x12201bc0751e0e)) (q (w 0x114c2de80b704ea 0x1d676d89748093 0x3b6c02b4037806e 0x2166ea809e8103) (w 0x6543828b630a51 0x264a06dc591021a 0x16e40b940dd9baa 0xf9c6a188d282b7))) (q (q (w 0x4cc6a188da8363 0x1e42fe81288383 0x454263838b05be 0x151c245816907b6) (w 0x5942a7842b01b2 0x140411d840b06ea 0x44429681c11236 0x1fe41c3885d1022)) (q (w 0x42c4be83d3012a 0x45676d80370102 0x4cc48d87dd1179 0x4440d8848b006e) (w 0x45404a87f90216 0x3b6c040897d07a6 0x8440b180bc822b 0x3b6c08a89f482cb)))))) (q (q (q (q (q (w 0x5a621b8476822b 0x9bc351836b0845 0x17f40e98d5105be 0xbe42e541b188c6) (w 0x27140f280db117a 0x70616f83a481b7 0x6c42f0838101b5 0x2543a9816b00fe)) (q (w 0x1e476d845301b2 0x3cc44c78f07006e 0x4544be83d31db6 0x153c16f846a8363) (w 0x2044280838f0bfa 0x36c03c41d3870e 0x74c4e2836f0e5e 0x1d4c06c8f3100f2))) (q (q (w 0x6c448d809508a6 0x4541e98edb006e 0x6c611b894481b7 0x20bc011422788a6) (w 0x246c41789448477 0x3b6c06d8226849f 0x1fb206dcdd5022a 0x27d213ac49d018e)) (q (w 0x36e06d836b9db6 0x2fac1378b650b79 0x3cc42f084210c62 0x2e0437a80630dca) (w 0x114c06c85c90266 0x10040a240639baa 0x1c1422688951122 0x141427d85cf08be)))) (q (q (q (w 0x31c1de81d909ee 0x69c62e808b1172 0x74c03c438182d6 0x1b4625889683a7) (w 0x31741c0848b1746 0x39c070816b0032 0x2714397836f0af6 0x178432d89f303a6)) (q (w 0x209c3fc87db1e62 0x2543a980d9073a 0x114c76d80631236 0x3c1c4be836b1baa) (w 0x18e06d8115006e 0x74e4a480df1181 0x454229815b0711 0x3c1c01b80db00c6))) (q (q (w 0x1904269826482b7 0x1bd419c806d0826 0x32417485e10dca 0x5cc2e4859d1702) (w 0x56c12781330046 0x1ec401b80db03a6 0x2543a980d9070e 0x454783806308a6)) (q (w 0x252c06f88c280db 0x454031845300da 0x1b60e086c880c7 0x311408e81cb0501) (w 0x24c4022882f18b6 0xdc783895912a2 0xf342ac8274808b 0x22c2018d850be6))))) (q (q (q (q (w 0x1d4c0b58019100e 0x2041538453012a 0x18c475895112b6 0x20626d80371e62) (w 0x26e436482f91161 0xd040368341023e 0x36e03180810193 0x8440b18d8f0d71)) (q (w 0x4564a880850806 0x256c08a8b871151 0x2543a9891b12b2 0x18c78380db0192) (w 0x13dc15640c99e62 0x73206dc55510b6 0x10f208ac325023e 0xe1c3d880810552))) (q (q (w 0x112040c0c900c6 0x8ea022c9610cfe 0x20448d8045022a 0xe743d887530e9e) (w 0x18c0648387012a 0x206060852e808b 0x1144212804f00a9 0x106c082404f8b5e)) (q (w 0x15646f88190b02 0x15430982f90d91 0x172417580c301e6 0x15608581330cf6) (w 0xef40b180eb009d 0x2543ed899306e6 0x19b44e489e71212 0x13e08b852d0c56)))) (q (w 0x7640b180f10545 0x20444c9837303f6 0x2543fc8753070e 0x27244f3890913b2) (w 0xc0c189848b1baa 0x42c296804f0bc2 0x44402a891b0236 0x27c6ff0682)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12986944727089064566861),(1,1581239),(2,1805962143481282566),(5,98967590600839),(6,131955825270898),(7,98967590600843),(8,98967590600851),(9,1761313),(11,539799892282787517233803501590),(13,517972787932028935),(14,23576673073276019672211466),(15,995415378846400626),(16,616567892894606993431144882291),(17,1490998),(18,75264118786712700137881800),(19,131956093706387),(20,74055340563570306096980055),(21,343045836488237461467404105090461908525078),(22,842266599142613106),(23,14362877975),(24,616566683156941464174741348384),(26,594281948618137117805397671962),(27,1116998273187340320),(28,58830449360938),(31,524949448326762066995364200593),(32,76171477090079192420450460),(33,119858981978135),(34,9150566950844303417376),(36,2332742053813708535521707353702426),(38,9187496482082192269426),(39,2765605501618190715741497265620837750066642971),(40,626472621396740794924316057715),(41,16107970707),(42,2810231493342591345678316686882866555330461723),(43,131956026589211),(44,139102583791803),(45,1080969476168712240),(46,6494024117452704669832),(48,1008902535408779297),(49,9150449853951296151584),(51,8043708236829399711766),(52,8855301948774091218962),(53,856730678146176996345218302044),(54,6751801097942783492122),(56,1823976541990764550),(57,309514329630133965006055931930),(58,1572928),(59,116004315774998),(60,174),(61,1080983767805591574),(64,76171477256728323833258098),(65,168796671310349376384616913939611663990812),(66,119859250315291),(67,10402136086),(71,10551902445167423258650),(72,9731956875),(73,9731956871),(74,428),(75,9187577558973267247304),(76,14362787991),(77,3408064),(78,1080992561147732067),(79,981897980947316763),(80,12765628834200420999227),(81,901329760961706433389148102732),(84,623994323983120657238178144306),(85,19109680920556404512522981911174578202),(86,1139531115805499549),(88,131953609859095),(89,53332488609809),(90,20771641865699893555423531057457561634),(94,282281462117727569246540791830),(95,4612231017210795745367),(97,990912328974418034),(99,1841990940500246534),(101,981901281160552563),(103,16107700257),(104,517946396431958042),(105,1396207697397170198),(106,68009751716821545016410145),(107,157232310468630),(109,7932662954980949622810),(110,16643981390),(113,9335174029558597247157),(119,47521746761534239977301491585189609490),(122,39187862002565851698234421603996783074103015915526),(123,827014676889565655717609332750),(124,12618090910408166268998),(125,76473745587108476802629746),(126,16107921555),(127,104584702257691367991533587),(128,1117015865776078881),(129,247611886540355916106073128992),(131,2676407966336750356631573570905037057086930950),(132,8855419042361650937911),(134,123709487816849),(135,4239271222677328702707396220436494),(144,102815814008966),(145,222846737750257574251306500102),(148,1117024661869609017),(151,32154151190583307593406650247561024454675923206173),(153,120410953375858),(154,7342497225312352008643820904333318),(155,16107659447),(156,60152597426260097948742272153148678176),(157,131956428996641),(159,70730536237639808068935794),(160,126458870415393),(161,15033958433),(162,1837523629186318408),(163,8634112177563386011744),(164,75264635367604908268863694),(165,100617462112370),(166,157232310435854),(168,846779545558401138),(169,134155586650226),(170,134155586912370),(171,1751918947952836614),(178,2312449737668424247289652533526555),(179,134154512908402),(180,76473561182727483963441355),(181,157232310468622),(182,76469022639588679740751904),(183,157231907782670),(185,8338914727845095194738),(186,842271545871089778),(192,119859653066785),(193,792357796619945127609552519200),(195,517972787999858726),(196,1013428676904624273),(197,15772115115),(198,1558296054712582170),(199,12550758539),(200,123709554925713),(206,1121520013012082833),(210,69521499696976107013406742),(211,1612415116274950179),(212,103367400792108542871592982),(213,9334921798841533825192),(214,98416089710726),(215,8670983145520625279090),(216,16107618327),(217,16107708470),(218,916146359274931756155043266610),(219,13355924648407215857675),(221,9335174029561080242357),(222,9335174026811630264434),(225,819754100241612915),(226,1842004685469474822),(228,4868357695575204095682181102698528),(232,15436898479),(234,10133700634),(235,1558296054712647754),(236,12618036865563303231567),(237,111832242766699426004688923),(238,41874576557865098696580131602163679366),(239,846820508149536170096974290966),(240,4036603680928788252924302813378536114420465696),(241,1612345298024603689),(242,72543592781548836587429920),(244,1139513521807401075),(246,1139547609688113266),(247,8080637785666051260531),(248,2332732150294759455681992286552070),(249,309515236545796537423426199578),(250,96723363809152957745070112),(253,12987070831176561827872),(256,13355924648405873598509),(258,1751930493898776586),(259,1342130966025822218),(260,12550774955),(261,136352327729185),(262,569518312461471699435135221875),(263,139104933027954),(264,463918595677175822),(265,594281949503914164043688362099),(266,55009703870686927526297625),(267,626472622134709627167687671923),(268,436892599731879950),(273,846779544618713202),(274,470998318052152864412217456978727369179162),(275,131953609408538),(276,12953460909),(277,1540279456911376406),(279,871585959134110393705056444448),(280,1751932692922064902),(281,1080990368231252039),(282,1121520016233603229),(283,450583),(284,62871116281949231200190600),(286,1135026965348057115),(287,96768432914471),(289,103371644007166285533864018),(292,1139547605325471858),(297,31608697296444705490859237808514012121835503763462),(298,810745251450986635),(299,106114953126023),(300,70730241089747271422206090),(302,1035951072483262497),(303,1010265462141227400649450840096),(304,1540278906820018198),(305,1693419988130267192),(307,50583642456090),(308,6494033124651959435403),(309,981890284365807643),(310,1013430325232271517),(312,1139514620849135755),(315,120410819158130),(319,50031738748942),(321,517249969361716922252418954640481151582236),(322,2157939308590392963786150591463319825063485149159276953632),(323,120410684416114),(325,7121289991996908454002),(326,16376021106),(327,58336574272455841167917078),(328,123623216840922668328001550),(329,102816350888050),(330,1121520566727778418),(331,134704335839346),(332,1711436585663037500),(333,842273196212314227),(334,1711436585662906428),(336,128649974784033),(337,15052993577442018517068),(338,2332732150294759442171193404440608),(340,136352328237113),(344,4612122917624860860448),(346,136905641074802),(349,1441187618913452064),(351,33801217365467661710456948560858443338369357676578),(352,123314123386406114666217497),(353,1917034),(357,227),(359,123615579906902096089448458),(360,1013416031379906705),(361,119859250954267),(362,2147663886),(364,131945757876279),(366,859185698018648258062359674903),(369,1121523865665241272),(372,11806461178467179749408),(374,11437526317883373985814),(375,106114483224733),(376,968327251500466193),(378,101709188136992),(379,203417369329699),(381,7600878292671192629274),(382,2535548817783977093988777621454870),(383,53332488683552),(384,65893541556454353273544768),(386,1008926175781453851),(390,96768433111182),(391,569518308734706944349917413398),(393,9298276030116244635762),(394,123158188490785),(396,4036603680928788252923396045226849947414233122),(399,4611978784842451255321),(401,30790016974870),(417,12953460881),(418,1085491220019937313),(419,8670811972445465002098),(421,114859759342597481028821024),(424,69520835551139058686369814),(425,106115422724241),(426,708177872841491424612241301536),(432,2194618929131117547133707317349356692469336431889643290630),(433,86445058939803186887917590),(434,113262583201825),(436,131956093304966),(438,57494912166266088324436146942078353434),(439,9335133493865563725938),(442,206724829847640),(443,9187491979034468393074),(444,2028481148239097785172451578347543),(447,8043753311868605218931),(449,856683827031219585549185794063),(450,1441187618913386528),(451,413),(452,14362787863),(454,145657470359732989718231970936198095101962),(460,432),(461,4612203991214515216463),(462,420),(463,8276094665860160089352909041008672),(464,517967839459205205),(465,416),(469,1135044009322422387),(470,1288059732145324039),(471,9298280541962477576307),(472,75264487744117670493724786),(473,579423948543549079409344618611),(475,1121502422638174368),(479,12618523262569463603279),(480,1630361895557537869),(481,68010194907122953115787378),(482,1013430876330524705),(483,424),(484,8634112156672665083962),(485,247605841431574934802063908870),(486,1558295504352788506),(487,7505070978810781986962331767668786),(488,13356005718149585920045),(489,2031736),(494,960673812940915499691307376719),(496,8634112154473641828406),(498,62871559003791606865297543),(499,1139534415481421978),(505,9334894774494520754291),(506,869297544567668850),(507,869297544567799922),(508,72544293987523164351414387),(509,1053963273782313099),(516,481935743771099215),(518,124258908258418),(524,111829881547431942942285874),(526,1139531114798792861),(527,53332488618016),(534,12886081569),(535,12987070831177165439005),(538,8486488680436113793171),(542,11806479192865622130720),(543,124259646742642),(546,124259109585010),(553,2147696662),(557,6863017558368448749683),(563,981902930294153331),(566,9298280537015010918515),(568,569518312498392242719450267763),(571,9335151511563212128460),(572,12765664862997775466555),(573,1666451723256750181),(577,9003029041347177382002),(588,4243215057748501389391),(589,12470404365078758055954),(593,76473745587107379774406770),(597,7932937721842857205875),(598,6863013045421294633075),(599,2250768520160596983833),(600,8338910223695174844530),(601,579422134970316159343226077299),(602,53332220182560),(604,76473745654661374050680946),(612,1288079526508888075),(613,1121520564580032626),(614,1013431426891849943),(618,1139547609687883890),(622,12953460905),(623,3579082731498989117472),(624,75263971167721363864731762),(625,121510196109427),(627,517972787932479526),(632,56826413437437135541125235),(647,986391134678147211),(651,12618036865013211848759),(653,9187514494833447780466),(654,1504317188130594886),(656,76171477301751673844031576),(661,63779392733266),(667,1139547610090455154),(669,9298276030114096889970),(670,986407080079450226),(674,1121520016703488160),(677,1135039055613829235),(688,8486475169637500330190),(690,626472923849592661209804882034),(696,1630431714076123171),(706,626472622134709627167352127603),(708,869297544232173725),(709,563003285842821152),(711,7121285473553672781938),(717,557138303620693416452831789070),(718,986407080079573106),(722,12987052816778052313120),(723,8338874179505261527154),(724,9187491979582747443345),(726,1558304301049856011),(727,12322888959833724805134),(729,50029926785038),(733,118761685434439),(734,32989308665882),(735,986394433817034909),(736,1441187618913443865),(737,1504253408134668358),(738,1139547610023469201),(739,32342160285471893740584982),(740,986406526230118514),(749,16106922017),(752,15705358563),(753,136355885244595),(758,1121502421832769696),(759,35738154827808),(761,50032745381907),(763,103367622153040725921095702),(764,1835104),(768,1288072925815160849),(769,1966186),(770,1013430877135569050),(772,562985691509047338),(775,51509958133631061579194132508990128138),(777,24),(778,927841588460568591),(781,1139534415279685789),(782,517972787932512298),(784,1139516821147631786),(787,1080992019110232232),(790,436899196801646618),(792,1017933926738837618),(795,32989308600346),(797,517946946456313882),(799,4665486585323319638737845700706419),(801,130305953980587),(809,916151800548483178192161366066),(816,1080994218401956012),(824,50031738748950),(830,47834259308566),(837,7342801794834034060705374474338346),(845,12986944727088460570656),(847,517964540790104090),(850,76473745587107379573063794),(851,616562451916671906465533198450),(852,1139547610090717298),(856,16107561038),(857,1103481976277581939),(860,463919145969901590),(862,1745010702),(863,921139219441970303187357696050),(865,6899902032168378056819),(866,63779392602162),(868,35738154893344),(869,950359589014364275),(871,70730241089747271422132338),(872,121510733349021),(874,517973337956999210),(876,1288072925882269703),(878,106115489857681),(879,343),(880,1080969474154668091),(882,139103053766856),(884,75264635363109005894017224),(885,136904298930380),(886,136903762043084),(887,1013428677374443677),(888,98968060395688),(896,7121253958802984001682),(898,123709286916241),(900,995413729243398294),(903,98967590625448),(904,123709890977992),(906,8043622688235273388188),(907,869298094256513184),(910,1013430323420307610),(912,15033819232),(915,2398346976348357214230),(918,9187491979584224264337),(921,8302021240248908120221),(924,2213875024315052933142),(925,136902151053472),(927,13651153631026661179442),(930,14315123789751604543522),(931,2312442301262406305528384630046738),(935,3449143),(936,3481959),(937,3514655),(938,3547451),(939,12886179873),(940,30225064172449968842620944),(942,10552519497145680920598),(943,886458769066929894236673728519),(953,3383583),(963,1751932143837470730),(969,9335174029561080512725),(970,282280554095039643588122443794),(975,846820508149126327687409426454),(977,3547447),(978,16107405345),(979,3416379),(987,3547457),(1005,3514703),(1020,3514711),(1027,3514715),(1030,69521167673662056447795350),(1043,3449191),(1047,1288077325875019802),(1050,3416427),(1051,3481963),(1055,15033565217),(1058,102816485294234),(1060,3416435),(1061,3449203),(1069,563003285842886688),(1076,869290946961080477),(1088,10470162465),(1105,98967590600728),(1111,1630433370859986986),(1123,986394433816969373),(1138,824241204979908742),(1140,981904030141407378),(1146,119856431841313),(1152,534855082268526168386226962446),(1165,1753174),(1214,1523770),(1235,16106840087),(1239,1288072926284922897),(1251,109412029908202684592807978),(1253,1687630),(1285,1121530462131069129),(1290,1035947773545725979),(1294,1288061931168702478),(1296,72538648572195291275821096),(1300,3547423),(1311,1288082823433101326),(1318,1139513522008596634),(1322,139104597278893),(1332,1139531116141191322),(1335,104580938887782969943646267),(1345,1288114711418036256),(1347,1139516820342284448),(1350,9150593984536427307062),(1351,3416445),(1352,1139534415481012378),(1357,869297543829495962),(1369,103366643761299),(1371,12765664862997775466522),(1378,131951059656719),(1382,1135043461982617789),(1383,8634062630277010899082),(1384,9298010295746184970396),(1390,14020088509751603503133),(1395,986406529451647123),(1396,1080983765054578771),(1400,11585073225236054728730),(1408,76473708738656327737770163),(1413,8486470663288824971398),(1430,120410617782426),(1435,1139540462862344349),(1438,13651694059682874056754),(1439,9335174029561348718773),(1440,106115020226720),(1450,123709555318944),(1451,1117016417008984224),(1455,869297544030929050),(1457,123709823721632),(1459,9298023808193931911324),(1466,1121530462131003561),(1479,1013430876196315281),(1481,563003285104230429),(1484,563003285842837578),(1485,2028466290842674116885172300431366),(1488,1121520016703504534),(1491,11806479192865420607517),(1497,2028466291749516060052333485178886),(1525,130306826453197),(1531,118761685926023),(1534,62870636635062723996123271),(1536,119857236893723),(1537,8486475169637500305608),(1540,1121520017039089872),(1543,562985691509030944),(1549,13208413748962376736809),(1559,1085491220019650705),(1560,1558296054712582203),(1565,1288077325875019790),(1570,1396163716999209010),(1588,792729753094307879),(1610,1008919579114192929),(1612,1540294300318351379),(1614,1666466560019808338),(1618,11437499272096421175334),(1640,37480722140563735033741346),(1648,76169411027718040785748122),(1657,1008926176184057889),(1664,11806479192865622065184),(1676,927843788289327131),(1677,131953878859803),(1691,833262149740863630),(1692,995415378779332754),(1694,1080977166776803345),(1697,1139531116342124698),(1702,55919534564749182701256838),(1704,968374537145409671),(1711,435806883542358030672054009992),(1715,9335151511563211866284),(1723,1139531114798727325),(1724,1139516821147680944),(1726,1139547610761617589),(1730,12765628834750780792858),(1739,136354474958935),(1744,134704335896755),(1746,1080981022584717456),(1749,8597218685024632193230),(1751,1139516820946280621),(1754,1121514518809747640),(1769,990912328303599755),(1770,207),(1771,136903225057464),(1780,1053957225595887754),(1785,131953476337832),(1795,9150404784419448447030),(1797,1121502422705234089),(1799,1117010367546597430),(1800,116562393989269),(1804,990912328102273181),(1805,1058466323049701515),(1817,120410617364555),(1835,126450682830881),(1836,869298093920878737),(1852,12470512453119216607250),(1854,950361788171845811),(1864,139102986346675),(1867,1396217593001820182),(1894,1135039057962213437),(1896,131956026343451),(1899,136904768684089),(1901,241),(1903,981902378725490711),(1907,119857237680263),(1920,102266997989527),(1923,231),(1925,614090803336724210853124243600),(1928,85771571437601),(1934,837755302261776400),(1935,131954281029665),(1944,235),(1945,1135039057962475613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15241fe816501b9 0x279c46f804f0afa 0x246c085852d1212 0x1bfc1a0811100aa) (w 0x17ac2f48298809f 0x14b405e89e28183 0x3261ce8827034e 0x52c3a2821b0de1)) (q (w 0xb6c16b8231039e 0x19a406480d901d6 0x303c0f381a700f2 0xbcc16f839d104e) (w 0xe1c43380c10d92 0x375445640c98682 0x1b2402782f90192 0x3c1c08880551236))) (q (q (w 0xd0402280370dfe 0xa12027c06312fa 0x340414f81e7043a 0x1e9c3d888110642) (w 0x1c9c39c87750ee6 0x24244ec834101ae 0x3640408b0a80ab 0xaf437f844300aa)) (q (w 0xa7202ac0dd0266 0x178435681af0a9e 0xc84137863102ce 0x20609987a7151e) (w 0x264a064c4431019 0x167426680c90786 0x10f406b82df01b2 0x272404087b30eea)))) (q (q (q (w 0x156099834100aa 0x20610e80c10f29 0x79c43382f3016e 0x1b2422985bd0c6e) (w 0xaf402a8c0f070e 0xa7c04040558682 0x18dc0f3886701ce 0xe1c36484530b7a)) (q (w 0x13c02a891b181e 0x3c1c15e897d0682 0xde0228063006e 0xd3c05d82ed0e8d) (w 0xe7436483230e9e 0xd0415486c8808b 0x1d4031803712fa 0x6a40758252806f))) (q (q (w 0x1d4c24c83bd01fe 0x25440387f90fb6 0x6c075816e809f 0x9f42ba880b02ae) (w 0x10642d680bf0742 0x325433689c3028e 0x212c55b8427009e 0xe7434f8753100e)) (q (w 0x3c1c12e8177012a 0x26f447d810112a6 0x4c48d8493030a 0x6146798305006e) (w 0x6a44dc401b806e 0xd04141405593ce 0x13ec50a81a912a2 0x186c11e80550a0a))))) (q (q (q (q (w 0xb4c04f879f09ee 0x5dc48d817102ba 0x1fe41c38867030a 0xe74425847b012a) (w 0x58408740558026 0x3fc24c80d50982 0x264c1de869f0352 0x246c48489e71372)) (q (w 0x25440387f90ea6 0x4c1ce884b08f6 0x3c1c72b803680c7 0x1d4027818080eb) (w 0x11ec413891b034e 0x18c009839d1096 0x3c1c01b801b00aa 0x6e6ea803706ca))) (q (q (w 0x22c35c85051765 0xf341088161011a 0x170c02ac0131236 0x246c1de8d850806) (w 0x6142fc40638026 0x82c01b4081806e 0x84429982608177 0x5740af8085077a)) (q (w 0x2543fc80751236 0x16ba042c0370026 0x10140b080eb06c2 0x1f6c0d380630d72) (w 0xe744138095100e 0x18e009891b092a 0xdd4031866706c9 0x153c27b8267031a)))) (q (q (q (w 0x10b42428c2f0baa 0xe1c42e875702e2 0x33c05fc095100e 0x20403a80bb010a) (w 0x22c478380370036 0x33a00dc03702fa 0x2043ab857d068a 0x150a00dc01b006e)) (q (w 0x13dc24587330a3a 0x1d62be822b04c2 0x1ccc2a184f7077d 0x16bc108845f07fa) (w 0x5c41de807502c2 0x1fe43ed80131236 0x15203ac57d012a 0x13c00081d900c6))) (q (q (w 0x2044009891b0a02 0x25440387f9070e 0x1560a180368003 0x13c031c0bf12e9) (w 0x23bc48d896904d6 0x1544b8897912da 0xdc009801b12ca 0x1d44b8404f9e0e)) (q (w 0x1d5c7838965009e 0x13e02a80370036 0x246c180854f0789 0x4c00d804f00aa) (w 0x25a41358063006e 0x6c4b8803712f2 0xf1200dc0551e0e 0x154027801b0afa)))))) (q (q (q (q (q (w 0x26d200dc0370eae 0x2341d64035806a 0x8843c3883a806f 0x1a6c26486330146) (w 0x20443a98039106a 0xe1c04a84030136 0x13e4a783c912b6 0x7840f183190091)) (q (w 0x26c2ec8827106a 0x261c478898d073a 0x12600d86db1316 0x111c601848b1731) (w 0x162c0d482d51236 0x216c27b80950ff2 0x12dc00a8b9a80ab 0x13cc480847107ae))) (q (q (w 0x3ac0f840159806 0x3640b180151236 0x8941d7811900aa 0x1d4c403846509ee) (w 0x155404a858b10b6 0x23ac4ac8963129e 0x2734160401592aa 0x122c07780c70142)) (q (w 0x15c41068b0b015e 0x20d406c80190116 0x19c413f8753100e 0xaf426d80950136) (w 0x1e4255898f12ba 0x15676d8f071e62 0xa8c4f183bb01f1 0x6407380c7028a)))) (q (q (q (w 0x9fc31685510096 0x47c26f84790ce2 0x212c23d82f712ba 0x2541ce87f9100e) (w 0x3c1c02a891b0926 0x12e76d89b51db6 0x1560de86ed03d9 0xb6a031c2b113e9)) (q (w 0x1aa418381cf09d6 0x171a03ac1ed01f6 0x47c4f58a6f05ba 0x1d44fa83410aaa) (w 0x7c4ae85e1009a 0x7b2026c98f00f2 0x153c03180758946 0x2574026891b09be))) (q (q (w 0x6c7838f310bc2 0x3b6c4da804b1db6 0x544a8404b8bf2 0x25140188108802b) (w 0xc602586630036 0x2652026cedf061d 0x1cc4fa406381b6 0x154031c063023e)) (q (w 0x19c202ac11f003e 0x257402a891b0162 0x6c0188663136a 0x1bfc00a40318096) (w 0x5600d8951009e 0x81c2f283dd06f1 0xcf442c878f0d7e 0xb3c10280710676))))) (q (q (q (q (w 0x9e40688af101ca 0x8c26485710706 0x6448d80db0092 0x47c338827f06da) (w 0x25440387530db6 0xe643aa839d1096 0x5400d809b106a 0x39400b88b08093)) (q (w 0x136c0a4849b09ee 0x183a00bc48b1272 0x1fb400b891b092e 0x1a6416786ad097a) (w 0x17640db8201036a 0x24e44d9810304f2 0x26c447b89ad1306 0x212c3a780150092))) (q (q (w 0x6c04d8835073a 0x2bc419e8106802b 0x47c1cc87550046 0x26d413f86710032) (w 0x12c783801512ba 0x39e45cc40158062 0x136c25c896310b6 0x3b4151822a802f)) (q (w 0x1fac00b891b077a 0x132401b8005018e 0x1d4c3fc85f30d36 0xe1c04a84031022) (w 0x25644a7893112b6 0xe3200bc95511d6 0x2774486806b0992 0x201c4f7894b132a)))) (q (q (q (w 0x25433880db0ea6 0x47c2f0801f0aca 0x1d41aa4049802e 0x137c04a854f0ea6) (w 0x124027c91b0562 0x22c200bc5e1002e 0x12625c89bb063e 0x24e4024804d1235)) (q (w 0x5e00b89511306 0x178400f856500c5 0x13c00b895d023e 0x26d400b895d0bc2) (w 0x6c0188015002e 0x562fc804b1e0e 0x7ec07581c5073d 0x240c4e889f505fa))) (q (q (w 0xc615182a4802f 0x19413881cf0495 0x4ac037854902b2 0x12e183845a8093) (w 0x12847088049033d 0x29542c388d88093 0x1b1434c86ad0bb2 0x122c16f86c90636)) (q (w 0x2394585863f001e 0xb540b58a1d01b2 0x212c04a8753086a 0x19bc02584ab073a) (w 0x37cc1268268801f 0x16c0cf889706d2 0x1241fd404d8b0e 0xda46f9825504d2))))))) (q (q (q (q (q (q (w 0x3c03f804d112e 0x278c17881bb0cde 0x547838edb12ba 0x3e00d804b0956) (w 0x27ac27b85bb09cd 0xaac510404985fe 0xf4434983b903d6 0x61c607843d0ac6)) (q (w 0x27ac4fa85d909ce 0xe7442583870f62 0x19bc24581c70092 0xb5406c8b0b095a) (w 0x12625584350432 0x79c12882310f21 0x303c21e83d100da 0x27ac4fa85d90682))) (q (q (w 0x12e1c387b11206 0x124046866f05e2 0x278c04d8835001e 0x547838edb12ba) (w 0x2744018400f80f2 0xb540b580eb038a 0x12604a87530432 0xc409e84610105)) (q (w 0xef464c89d100d2 0xc2026c0950ff2 0x1341a081fb0182 0x124046808b018e) (w 0x219c40883bd1932 0x278c04a87f9070e 0x246c1ce8827034e 0x14b476d895d001e)))) (q (q (q (w 0xb5a007cf07002a 0x1a64137831b05ea 0x5ac06c8b0b0916 0x212c04a875305aa) (w 0x3c4e54031873a 0x1260e886a8801f 0x17843188f011b69 0x2cb42d086d10cde)) (q (w 0x12428d85470b92 0x42c036404d8266 0x25744fa8341009a 0x19a478381330092) (w 0x12600d8015001e 0x278c026c9a70179 0x246c1ce8827034e 0x19a4783852d0092))) (q (q (w 0x272c03c8015001e 0x80415f400f8bf2 0x327200ac5d903c2 0x300c04b80498916) (w 0x68416c8ca4809f 0x27aa02ac39d0e9e 0x864f18021167a 0x27ac00ac0150391)) (q (w 0x1e433789e313a2 0x212c41386ff0db6 0x6c04d8835073a 0x11dc5f5871e80b7) (w 0x1a5434c86ad0916 0x25f402a805a80c7 0x3c1c0078edb128a 0xb8410e83ca80ab))))) (q (q (q (q (w 0x10f4304863b05ca 0x27444fa81030682 0xdc1c387b11206 0x16e13c80950ea6) (w 0x1544c7894512ba 0x1c4202ac00f1db6 0x1c72032c5d10312 0x664032406b832e)) (q (w 0xe5c12d883e80cb 0x1494388406f82e2 0x1222032c0650b52 0x22a2038c5d316c6) (w 0xa844e1407382f6 0x2062c38b3680eb 0x161c04088af0a91 0x1a5425e849a8107))) (q (q (w 0x1d7c00240858d32 0x1ab425e849b0fd6 0xf4434c86950c1e 0x240c4fa86530bb2) (w 0x209c3a7827913c6 0xe8c41a839d1096 0x45c08d811f1e0e 0x246c00b86b08117)) (q (w 0x1784001808b02e6 0x204403c87210586 0x15c78381b3070e 0x2142ec89e2802f) (w 0x68c10180050fd6 0x14b40b9827901a2 0x246c1ce884b0006 0x27d406d89b48117)))) (q (q (q (w 0x246c07280e90116 0x178400b882f08a6 0x1d4c03c87210586 0x5e78381b3012a) (w 0x36bc36285370621 0x1ab46d081bf0372 0x1c8c2a484370cc2 0x161c040831d0916)) (q (w 0x346c0418d4306e2 0xe8c41a85e10006 0x20602b810b1e0e 0x1afc1ab80f50109) (w 0xabc3d688530fd6 0x1a5410280050bd6 0x176410f81a30406 0x212c31d827901a2))) (q (q (w 0x2543a9882f073a 0x1622980e901ca 0x15944da8139131d 0x22e40028675003e) (w 0x39407480df0116 0x20441784531236 0x1d4c41a80170dfe 0xdf40d980950746)) (q (w 0xb0c78385e10006 0x1872002c0790e42 0x3b4147401787fa 0xc2403088a28103) (w 0x186037837d0616 0x1e439085db0009 0x1e433480790cde 0x114a002cedb12ba)))))) (q (q (q (q (q (w 0x1cc444406f80ae 0x12344488b9a80e7 0x1b641338c310112 0x69c1ec854f0d7a) (w 0x3c2c038811f01fe 0x5c45ab88f5131e 0x1d4c009891b01da 0x209c04a88070ff2)) (q (w 0x96c0204071873a 0x8dc043404180ca 0xc002802300d6 0x664548804080cb) (w 0x42c68c80891e3a 0x19dc002845305aa 0x1947838f311baa 0x90a020c0030362))) (q (q (w 0x49c27b85a70916 0x15f403583b30ba2 0x3c1c2f080950ff2 0x375400280031e62) (w 0x104009891b02e2 0x10676d80410f4a 0x104086838900dd 0x8a032c0050006)) (q (w 0x27a037c003046e 0x1bc06b806706c6 0x1d4c6ea804100ca 0xdc40154065812a) (w 0xb4472c848b05be 0x13dc03c824312ba 0x65c6ea819d0322 0x3b478380950ff2)))) (q (q (q (w 0x8c03280131236 0x1a9a015c0050006 0x8d40408da50bda 0x21a447a8071023e) (w 0x246c015807300f2 0x8c0cb80650026 0x10400280030bc2 0xae6ea8f311e0e)) (q (w 0xac169823708a5 0x19600180230082 0x2b44163822d18d1 0xb4472c825b05be) (w 0xe643d1817100f2 0x246c07686bd00fe 0xc011801305a6 0x1746af4067800a))) (q (q (w 0xadc18881f91a6e 0xb4472c825b150e 0x5c403385c500f2 0x246c07686bd00fe) (w 0x4c020802b05a6 0x1400180650046 0x3b6c01580651102 0x14dc73e86a88007)) (q (w 0x122c7198038800b 0xae1ce884b0d32 0x1e2020c24700f1 0x90403c405d848a) (w 0x19e380807880cb 0x1e2037cd4d00f1 0x354403c40719a6e 0x206705807880e7))))) (q (q (q (q (w 0x1e2041c1dd00f1 0xb4403c40858a1e 0x22e0f48078810f 0x1e204fc1e500f1) (w 0x12ac03c406180c2 0x286009891a80f3 0x1a5201dc03b1abd 0x672051c5eb0bca)) (q (w 0x12bc2e040af832a 0xe1c3d888c305ce 0x2ee001801a8163 0x37544ba800300a9) (w 0x15600181430006 0x209c481801513c5 0x9e405183a3106a 0x278a00ac39d1096))) (q (q (w 0x15ec031809d813a 0x154798839d1096 0x263a031c95d04f2 0x2574001897500b6) (w 0x5202dcdd500c6 0x1bfc4f580bb0db6 0xc798895d12ea 0x60c28f8020802b)) (q (w 0x257413c80150426 0x1ec415e800300b6 0x3cc41ce884b070e 0x3c1c00180cf00aa) (w 0x141598b3e802b 0x5479882bd0a6e 0x25d2002c0bb0596 0xc7c45e40158006)))) (q (q (q (w 0x257400a80050162 0x5600180ce800b 0x7b2002cedb000a 0x2882010c8e91a72) (w 0x1401140558c9a 0x3754007897480b7 0x1ca007c05b0006 0x2c2c2708f31027e)) (q (w 0x11da02dc133101a 0x173c1d585610092 0x212c28f804f074e 0xcfc44f4049873a) (w 0x1d7460080e100da 0xe64514800f015e 0x2242bd804a809f 0x1e40188049011a))) (q (q (w 0x263c4ae800312ea 0x37541e3883713c6 0x144a28f31013a 0x26ba018c00f0176) (w 0x2bc256889701b2 0x32642738069038e 0x27ac018891b0466 0x3c02980031e62)) (q (w 0x144a289e3131e 0x2543fc83991452 0x1b82018c0bb1baa 0x15c04f806d015e) (w 0x25d44ae898f0062 0x3c0028003128a 0xb8a018c0bb1baa 0xddc3188dab059a)))))))) (q (q (q (q (q (q (q (w 0xb2c28f805b0266 0x124026891a8093 0x240c4c789e30036 0x14001852d128a) (w 0x6e0188dd5001e 0x1261d8801f0e59 0x13a002c0051289 0x1a92025c0050036)) (q (w 0x2b142cd404d86de 0x26d44c7851f0092 0x246c025809e809f 0x263c4f58057009e) (w 0x2ec798897512ba 0xc46ea800f0006 0x3022001c0050036 0x1628f81330ac2))) (q (q (w 0x3b6c00a8f070005 0x2543fc81de8007 0x5618b8002801f 0x82410b80651af1) (w 0x359a00dc00306be 0x188455980318d66 0xc1af801b07e6 0x161c74885848037)) (q (w 0x12e0018367083a 0xe4214834919a1 0x306c36a82e9069a 0x27cc46d89eb013a) (w 0x1ec44a2890313c6 0x13e1e38751070e 0x29a42f183f90e51 0xd9c20e85871a86)))) (q (q (q (w 0x25d202bc003025a 0x1bfc0ff804b009e 0x350c3218b008097 0xd9c056841d0b0e) (w 0x12a02dc003025a 0xc1048f310036 0xc5402b805a8097 0x12e798801b0096)) (q (w 0x5b41a6850b025d 0x2741748c1b0b4a 0x278c4f988db0252 0x251448189d1131e) (w 0xe1c40887b1138a 0xc544ba83c70ea2 0x12c6ea80031aee 0x194a025cf310036))) (q (q (w 0xe7442585bf04de 0x111c14840578006 0x27412f8b930072 0x240c4e8898f13ea) (w 0x28a41c38811128a 0x27cc0bc805b8732 0xb0c2fc805711b6 0x14aa02bcdd503fe)) (q (w 0x2b3c245809d0a96 0x27cc02d88db025a 0x2714067800313d6 0x7fc0c78dd500ae) (w 0x231c00140578006 0x2b74285805480c7 0x16942178c1b04e6 0x274329854b03f6))))) (q (q (q (q (w 0x25144c789e313ea 0x1d441c388671022 0x1561ce884b078e 0x18c46d817913e6) (w 0x15c16185f91baa 0x3b32034cf310096 0x33c17486c3025a 0x2514013897513e6)) (q (w 0x1ec4025805700d2 0x12e0018f31070e 0x9bc4f185d90055 0x15e001812d0b7e) (w 0x6aa030c17f00c1 0xc071835f0102 0x7fc02b82c280d3 0x111c51f88bc80af))) (q (q (w 0x27446d80391726 0x15c4a2898f13ea 0x28a40ff820900d2 0x17e403082c30732) (w 0xc6ea804b1e62 0xa6c3658ace80af 0x1a60018845066e 0x1a4036c10b044d)) (q (w 0x1846ea805700e7 0x15e0258f310bf2 0x9c4f1801703dd 0x17644f440178006) (w 0x1e61448002804f 0xa044c3590005 0x5d4001408d8316 0x28e0988002813f)))) (q (q (q (w 0xa056c12d0005 0xca400140b1865a 0x2f61ae80028177 0xa05fc1250005) (w 0xcd400140c18662 0x3261998002818f 0xa068c3670005 0xcbc00140d5866e)) (q (w 0x386104800281bb 0xa071c18f0005 0xa4c00140e786b6 0x3ae193800281d3) (w 0xa077c32b0005 0xb400140f196be 0x3ce5598002805b 0xa07ac4cb0005))) (q (q (w 0x13c400140f98536 0x3fe6be800281f7 0xa080cd770005 0x5409141039c36) (w 0x41e6e98002820b 0xa084c1510005 0x3864001410d99c2 0x44638a8002821f)) (q (w 0xa08ac3530005 0x4dc00141179536 0x21604280028237 0xa08fc6c30005) (w 0xa2c001412387e6 0x49e1368002824b 0xa095c3f50005 0xd1c001412d87ee)))))) (q (q (q (q (q (w 0x16602c8002825f 0xa045c08b0005 0x21140014131876e 0x4860908002826f) (w 0xa09cc58f0005 0x1624001413f8446 0x51e5738002828b 0x4d2006c00d0005)) (q (w 0x29340014135802a 0x5600a80448007 0x1b9438d86ed16e9 0x1162a480c90b06) (w 0x3642c184e30e11 0x42c07784530e4a 0x3fc0a381c3008a 0x246c5418016808b))) (q (q (w 0xff407f870f008a 0x27436a80390c92 0xe64514894513c6 0x3840258f3103fe) (w 0x41404740178c06 0xac2a7827b083e 0x14b409e80ad021e 0xff41cc8a29006e)) (q (w 0x1d62022c039080e 0x2e9c1a580b305ca 0x11446d8f3303ea 0x27d404e86d50c9a) (w 0x27444ba898f13c6 0x219c3d889451206 0x180c00b89c5070e 0x37540ff80571e62)))) (q (q (q (w 0x1a6200bc057019e 0x39405b80b907c2 0xc546ea8072808b 0x7cc46d404b8202) (w 0x27444ba89c513ea 0x1a408580ad1206 0x15c00b804b1baa 0x5e02b80cf1e62)) (q (w 0x48404f82870819 0x20bc07680148097 0x278c4f989f50252 0x251448189d112ea) (w 0x1b3a00ac3991452 0x19f202bc6310162 0x2b3c24580738466 0x28a4076882f0216))) (q (q (w 0x15c48d89450732 0x3cc46ea85e101c6 0x5a42a4408f802e 0x2ec29f84d48167) (w 0x2e603f823e816f 0x692072c0170019 0xf4c2fc850101da 0xb2207fc91b128a)) (q (w 0x28a40768c3b0172 0x4064a280b98f46 0x25d2082c26f00ce 0x40419c824d070a) (w 0x354016826f020a 0xe2406b4101818e 0x42c082c3991452 0xe1c3d8891b0202))))) (q (q (q (q (w 0x39407f80f50732 0x3cc42f0808f1baa 0x365c1214017802e 0x23e0718acf0916) (w 0x3bc05686dd1e21 0x17e40508171011e 0x5c6ea8f310dbe 0x2b3c0768076811f)) (q (w 0x97464a80ad077a 0x284071808f0eae 0x375400b8f310046 0x50c031813a80ef) (w 0x17e2031c01700ee 0x5c03180cf00c2 0x145c4c940178236 0x90c546850113ce))) (q (q (w 0x381c34940639236 0x5a03bc3e11296 0x1e42c240179db6 0x13a03cc0e10242) (w 0x1bfc4f5868b01a2 0x322027c3c7106e 0x6c0ff804f00f2 0x1e600b8dd51e62)) (q (w 0x38403c80090061 0x6c0ff804f0192 0x13e00b8dd51e62 0x325412e89c719e5) (w 0x20dc0ff804f00ea 0x3754798801b078e 0x4a415d404f802e 0xce4068831512ea)))) (q (q (q (w 0x1edc00d804f018e 0x2512027cf310732 0xf0405a407585d2 0x162c13982630a16) (w 0x194c290809d13ea 0x26d44a2854b0252 0xe1c42e890313c6 0xe7442583c7106e)) (q (w 0xe643db89eb00ea 0x23e0c9822e80f3 0x16c46d8115045d 0x27cc79883871022) (w 0x124c76f800e80b7 0x4c05080630a02 0xb0c4f9805b016b 0x3cc44e280950ff2))) (q (q (w 0x27cc03c897480b7 0x16c4ba818500f3 0x3cc40ff89c51baa 0x2a202dc017009e) (w 0x236c05e80dd04de 0x2d41e98f3100aa 0x2543fc82c30bf2 0x2a66ea83d31e62)) (q (w 0x1edc03a8339018d 0x6144ba83d30732 0x16c4e280a912ea 0x162027c017009e) (w 0x2ecc031405b801a 0x1a6c01b85a51236 0x25144c7800d0992 0x5c48189d1136a))))))) (q (q (q (q (q (q (w 0x20441cc8a29009e 0x375404a87f9070e 0xba44ba404f93e6 0xe643db8063928a) (w 0x2b3414640758672 0x3448d40a981d6 0xe242fb898e816b 0x27cc05080130282)) (q (w 0x375404a87f9009e 0x20bc48d404f938a 0x263a06ec945001a 0x27ac4f189b5138e) (w 0x20dc0ff808d01cb 0x375400b80ff878e 0xe541a180348203 0x15446d80bd011e))) (q (q (w 0x6c4f983871022 0x3754798810b0586 0x30200dc017009e 0x48c03a80f30062) (w 0x6c798810113e6 0x5c798801b00f2 0xe6451480dc8037 0x6e027810b0036)) (q (w 0x278c4da8001131d 0x27cc28083751206 0x284085838710ba 0x13c00b8dd50036) (w 0x76c01c4001938a 0x263446785d90006 0x262c0ff839d1096 0xe46780d1018e)))) (q (q (q (w 0x27ac09a80371289 0x4740898003013a 0x28a479889b50232 0xe1e388370732) (w 0x6e06f82151269 0x132404e813513d5 0x644da801b115a 0xc06b816b008a)) (q (w 0x20dc1cc8a291e62 0x37541ce884b078e 0x3a400680208007 0x178400185370d52) (w 0xe00b80011e62 0x6627787930195 0x228445a80ab1159 0x6427b8023096a))) (q (q (w 0x36448d89b50036 0x28a408580d706da 0x3cc404a88070732 0x7c26a401b9baa) (w 0x1aa412480bb0042 0x1784001801b0a6e 0x400b8dd51e62 0x27ac01b81348007)) (q (w 0x46408e809d131e 0xe645148f3101b6 0x7200dc3c7106e 0x4740eb8261088e) (w 0x124c0768c3b0232 0x68c00d891b06da 0x162c2aa8d3d01ca 0x201c41b89f5136a))))) (q (q (q (q (w 0xf1c4a28a290ff2 0x6e7988399012a 0x102200ec30f1305 0xdc34d85551766) (w 0x27444c789f513d6 0x11c27f801d1206 0x20bc0768c3b034a 0x28a4408800d1236)) (q (w 0x3cc44a28399070e 0x5c0018dd50036 0xc0308f1e8007 0x676d89c50002) (w 0x60008edb0235 0xe04682590241 0x3f200bcf3100d1 0x375400b81211db6))) (q (q (w 0x15ec0288548802f 0xac39f80268037 0x18c19c80c904de 0xe1c3d889eb13e6) (w 0xea00ec39d1096 0x8dc30088970332 0x2e044800b0c26 0x19400580fb0721)) (q (w 0x263c00e806b0082 0x212c00d80771db6 0xe7424584a10ea6 0x38456784b3012a) (w 0x2408f81ff011a 0x407c8dd5002e 0x15dc13b85468017 0x1784081812e802f)))) (q (q (q (w 0xf9c2668bf70626 0x400b81330186 0x76071804a8037 0x41c2f18edb08ed) (w 0x90a00fc57b07ce 0xe643fc80b91c1e 0x19c010c91b012a 0x9bc09b801b1baa)) (q (w 0x7406a802d0916 0x9e0058f310bc2 0x8c15483890645 0x354137801b004e) (w 0x2c79885e1003a 0x6b400f8acd02aa 0x4fc00e802d01aa 0x3cc42f08001002e))) (q (q (w 0x1fe4121401f8016 0x10cc2e7809509ee 0x122c2bd85490842 0x37a42e74027959e) (w 0xed433e402b8a92 0x2641c481f90066 0x246a018c91b0722 0x4240188015802a)) (q (w 0x2a4020806500ba 0x400b80271db6 0x2b3c245801b1236 0x3754798801f000e) (w 0x2cc38f40278016 0x82018c57b1db6 0x354137813704ae 0x8476d80148043)))))) (q (q (q (q (q (w 0x9c06a85e30062 0x7c0038acf0916 0x2c6ea801b1e62 0x16cc021400b8002) (w 0x5604a8753029a 0x53400a82371191 0x3fa00ac0950ea6 0x6e0058dd51db6)) (q (w 0x9bc30a82370591 0x71c0cb80d5002a 0x1bc1868087072e 0x4200fc3990f46) (w 0x8a426e811f026e 0x45c00a401f803e 0x47a00ac01f00fe 0x566ea80150012))) (q (q (w 0x400d8053023d 0x8dc191401b9db6 0x3ac1c882df128a 0x137402d853b04de) (w 0x38400d812b0e1e 0x48200fc08d0bc2 0x3114011402180a6 0x246c258826f0552)) (q (w 0x241cc87a3001a 0x2342f0801f0042 0x2600d80010016 0x8a005c4450151) (w 0x2543a9891b1876 0x2676d8008803f 0x8c1cc80b90169 0x25d2010c0d504de)))) (q (q (q (w 0x8c174802100ce 0xe1c3d88137005a 0xf4c06a80c70672 0x2676d801b0012) (w 0x6e0858edb044d 0x29444040098012 0xe5c5a0801103f2 0x10403284b300fa)) (q (w 0x181407c80e10af2 0x4c0b880690766 0x3dc0af869e8023 0x284009898f136a) (w 0x17442ea854f08be 0x3b4008800f09ee 0x2840b880011db6 0x2543ed80090046))) (q (q (w 0x27a2008cf311baa 0x3b6c06740218736 0x460048011004f 0xd607780650729) (w 0x1b7415b80710621 0x2b401a8881010e 0x28407686bd00fe 0x400481710046)) (q (w 0x4600880358216 0x3b40088ae900e5 0x2401180a11db6 0x4600480271baa) (w 0x49400980590151 0x1c1401f402782e2 0x9c06a86f11102 0x4ac00b86050af2))))) (q (q (q (q (w 0x5c409280e70272 0x9bc00580d4802f 0x3b41cb82df0646 0x39c00b811109ba) (w 0x4ac09280590272 0x28400981710002 0x13dc1a8400b8bc2 0x3b421680a10322)) (q (w 0x5e3ab80230142 0x2401180010016 0x2e0088f311baa 0xae40a94027806a) (w 0x2c407787170726 0x3b9c037403582e2 0xde0438343022a 0x2f40a280670181))) (q (q (w 0x4b401b8881017e 0x3b40b7807f006a 0x401380950ea6 0x2401180a102e2) (w 0x42c0088f310bc2 0x246ea80170016 0x1cec38740098002 0x225a005c0e10262)) (q (w 0x2c0cc8237135e 0x1d4c76d8945131e 0x240008dd5012a 0x446ea80688023) (w 0x8dc03d40119e62 0x65c76d8017928a 0x5400480010016 0x1ca008c0010022)))) (q (q (q (w 0x122c02b891b005e 0x540cb8016802b 0x1c3c04080eb081a 0x4ac07080e30016) (w 0xb2c7988edb1baa 0x1854069830c802b 0xe643d182d500fe 0x21c00bc023046e)) (q (w 0x9bc03386f10616 0x5401680d501e2 0x24008812b1baa 0x8dc30a40118002) (w 0x2543a9845302d6 0x4600d8010802b 0x6e29b80b70d51 0x52013c51f0a79))) (q (q (w 0x246a00ac1050092 0xb627b851f0486 0xe001806507c9 0x1c1400180530965) (w 0x5344d7807f112e 0x15dc3888753046e 0x15f403e898f128a 0xac2bc806901c2)) (q (w 0x1fe4567848b005a 0x375479880f9012a 0x1b476d80010012 0x11c42b040039db6) (w 0x29c0cd402f88ce 0xe9c1f6859100fa 0xbc0128c090a8a 0x1e4c020806506fe))))))))) (q (q (q (q (q (w 0x359a01ac08b0a3e 0x3b42014c0c90052 0x246c082802901a2 0x447988009006a) (w 0x40458dd50006 0x2e4011402981f2 0x246c1e785ef049a 0x31406683391742)) (q (w 0x47c06a80c704de 0xe6400080090052 0x44798809b1092 0x133c37440298006) (w 0x147c2338561005e 0x11b41f5837e805f 0xbc0128c090752 0x844f040258a3e))) (q (q (w 0x3b44da898f0352 0x246c04a87f90046 0x246ea8029004a 0x860018f310002) (w 0x42c28f81d50031 0xc0048001020a 0x41200cc0210216 0x42c00c8dd5004a)) (q (w 0xc00480010042 0x6c01840039db6 0x661658f31041e 0x21424482971415) (w 0x151c2a4802b0866 0x6e7988dd51db6 0x38c02f8083027d 0xa5c2a68acf000e)))) (q (q (q (w 0x1c4408683f10dee 0x3754382801b0afa 0xb2c14a80f51e62 0x1f45fe40078032) (w 0x38c00e80650e1e 0x8e200dc2cb01c2 0x20c1bd8b67007a 0x6e086801b018e)) (q (w 0x6c0488093013d 0x15e4388819b021a 0x1c2e785d50afa 0xb2c00c80f50022) (w 0x1e00080090006 0x2cb424586df0059 0x246ea80070dd6 0x1c1417d40078002))) (q (q (w 0x1600285cf1236 0x103404f80270209 0xa5408580050a7e 0x1c05182cb1baa) (w 0x1600080090006 0x42c002851f0209 0x160048001000e 0x1c1424082b5012d)) (q (w 0x4602984b0800f 0x26400b80330241 0x189c0fe83d503ee 0x71c16f86fd1bae) (w 0x9bc07482c9058a 0x1fc2e780070022 0x58c01183990f46 0x14006801f020a))))) (q (q (q (q (w 0xc76d8dd50596 0x375a00bc0010012 0x44244826f1d2e 0xe643d180070872) (w 0x188c76b82c4800f 0x53c008810904de 0x1c2ea8ed10dde 0x58c3d18023002e)) (q (w 0x3400f81050732 0x141658dd51db6 0x1e00080090006 0x2543fc82330455) (w 0x13dc28f891b0712 0x1c0858014801b 0x3b6c6ea8005001a 0xe00080090006))) (q (q (w 0x174438884811101 0x160b881270baa 0x1c443ab8b8f1101 0x49c00285250dd6) (w 0x45c088400582e2 0x4c439d800b01e2 0x42c34f89b4800f 0x153c05080cf000e)) (q (w 0x1476d81710ba2 0x1e00080090006 0x13dc1c48dd5001d 0x40048007000a) (w 0x1e00180130142 0x33c39d82ef0d4d 0x17445aa843f0b3e 0x14009804d02e2)))) (q (q (w 0x2e0008f310596 0x10b2006c067072d 0x3a40068757015e 0x120c24586f3081a) (w 0x1fe40058523005a 0xb2c07a8005012a 0x4c76d80071baa 0x4004800302e2)) (w 0x7838edb0236 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  intro h15 h23 h31 h56 h59 h61 h76 h79 h95 h97 h119 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1032,Z1855,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u15 Z302 15),Z3896,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1260,Z2055,(R u119 Z2895 119)⟩,⟨⟨Z586,Z4008,Z586,Z586⟩,Z1424,Z2229,Z3188⟩,⟨⟨(R u15 Z785 15),Z4103,(R u15 Z785 15),(R u15 Z785 15)⟩,(R Z1628 u31 31),Z2362,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),(R Z1901 u97 97),Z2691⟩,⟨⟨Z377,(R Z3920 u76 76),Z377,Z377⟩,(R u18 Z1293 18),Z2091,Z2958⟩,⟨⟨Z637,(R Z4026 u23 23),Z637,Z637⟩,(R (R Z1470 u31 31) u61 61),Z2257,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4119,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2381,Z3578⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3816,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u119 Z1159 119),(R u98 Z1949 98),Z2732⟩,⟨⟨(R u65 Z441 65),(R Z3938 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,(R u34 Z2128 34),Z2992⟩,⟨⟨Z692,Z4044,Z692,Z692⟩,Z1504,Z2320,Z3319⟩,⟨⟨(R u82 Z912 82),Z4135,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1765,Z2458,Z3637⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1223,Z2013,Z2802⟩,⟨⟨(R u15 Z519 15),Z3960,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1395,(R Z2191 u59 59),Z3088⟩,⟨⟨(R u15 Z729 15),Z4063,(R u15 Z729 15),(R u15 Z729 15)⟩,Z1533,Z2339,Z3424⟩,⟨⟨(R u18 Z971 18),Z4153,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u34 Z1810 34),(R Z2537 u97 97),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z1872,(R u119 Z2632 119)⟩,⟨⟨(R u15 Z309 15),Z3902,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1267,Z2060,(R Z2911 u128 128)⟩,⟨⟨Z591,Z4013,Z591,Z591⟩,Z1433,Z2233,Z3194⟩,⟨⟨Z789,Z4107,Z789,Z789⟩,Z1643,Z2367,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),(R u34 Z1911 34),Z2697⟩,⟨⟨Z403,(R Z3924 u76 76),Z403,Z403⟩,(R u18 Z1302 18),Z2103,(R Z2962 u123 123)⟩,⟨⟨Z652,(R (R Z4030 u23 23) u56 56),Z652,Z652⟩,Z1479,(R Z2273 u76 76),(R Z3229 u128 128)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4123,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1736 98),(R u63 Z2394 63),Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3835,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1174 119),Z1965,Z2753⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1367 u31 31) u59 59),Z2140,Z2998⟩,⟨⟨Z700,Z4048,Z700,Z700⟩,Z1512,(R (R Z2326 u111 111) u125 125),Z3325⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1777,Z2474,Z3651⟩⟩,⟨⟨⟨Z249,Z3874,Z249,Z249⟩,Z1227,Z2020,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u15 Z529 15),Z3984,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1401,Z2198,(R Z3094 u59 59)⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z4069,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,Z1538,Z2344,Z3439⟩,⟨⟨(R u18 Z982 18),Z4157,(R u18 Z982 18),(R u18 Z982 18)⟩,(R u98 Z1827 98),(R u34 (R u18 Z2560 18) 34),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1063,Z1880,Z2655⟩,⟨⟨Z329,Z3910,Z329,Z329⟩,Z1277,Z2070,Z2932⟩,⟨⟨(R u15 Z621 15),(R Z4017 u23 23),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1444 u76 76),Z2240,(R Z3200 u61 61)⟩,⟨⟨Z796,Z4111,Z796,Z796⟩,(R (R Z1654 u95 95) u128 128),Z2371,Z3545⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u34 Z1922 34),Z2719⟩,⟨⟨(R u1 Z411 1),(R Z3930 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1316 82),(R Z2112 u97 97),Z2968⟩,⟨⟨Z664,Z4034,Z664,Z664⟩,(R (R Z1495 u95 95) u125 125),Z2283,(R u63 Z3267 63)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4127,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1742 98),(R u63 (R u15 Z2401 15) 63),Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3841,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1205 u23 23) u56 56),(R Z1983 u55 55),(R Z2779 u56 56)⟩,⟨⟨Z471,Z3951,Z471,Z471⟩,Z1381,(R u98 Z2154 98),Z3012⟩,⟨⟨Z718,Z4055,Z718,Z718⟩,Z1516,Z2330,Z3335⟩,⟨⟨Z952,(R Z4145 u56 56),Z952,Z952⟩,Z1790,(R (R Z2484 u111 111) u128 128),Z3668⟩⟩,⟨⟨⟨Z276,Z3882,Z276,Z276⟩,Z1236,(R Z2037 u56 56),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z554,Z3993,Z554,Z554⟩,Z1406,(R Z2220 u123 123),Z3112⟩,⟨⟨Z777,Z4073,Z777,Z777⟩,Z1542,Z2351,Z3458⟩,⟨⟨(R u82 Z998 82),(R Z4162 u56 56),(R u82 Z998 82),(R u82 Z998 82)⟩,(R u98 Z1837 98),(R u98 (R u82 Z2586 82) 98),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z1893,Z2678⟩,⟨⟨(R Z351 u79 79),Z3915,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1285,Z2083,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z631 15),(R Z4022 u23 23),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1452,Z2250,Z3221⟩,⟨⟨Z823,Z4115,Z823,Z823⟩,(R Z1658 u128 128),Z2377,Z3560⟩⟩,⟨⟨⟨Z159,Z3809,Z159,Z159⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u1 Z421 1),(R Z3934 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1329 82),(R u34 Z2119 34),Z2978⟩,⟨⟨(R Z668 u79 79),Z4040,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1500,(R Z2300 u61 61),(R u63 Z3274 63)⟩,⟨⟨(R u82 Z906 82),Z4131,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1752,Z2448,Z3620⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3849,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1214,(R u119 Z1990 119),Z2793⟩,⟨⟨Z512,Z3956,Z512,Z512⟩,(R Z1391 u123 123),(R u98 Z2161 98),Z3017⟩,⟨⟨Z722,Z4059,Z722,Z722⟩,Z1527,Z2335,Z3343⟩,⟨⟨Z964,Z4149,Z964,Z964⟩,Z1799,Z2499,Z3684⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,Z1248,Z2046,(R u119 Z2886 119)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3998,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1413,Z2224,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u15 Z781 15),Z4077,(R u15 Z781 15),(R u15 Z781 15)⟩,Z1551,Z2357,Z3464⟩,⟨⟨(R u82 Z1010 82),Z4166,(R u82 Z1010 82),(R u82 Z1010 82)⟩,(R u98 Z1841 98),Z2610,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1043,Z1866,(R u119 Z2621 119)⟩,⟨⟨Z304,Z3899,Z304,Z304⟩,Z1262,Z2056,Z2897⟩,⟨⟨Z587,(R Z4009 u56 56),Z587,Z587⟩,Z1425,Z2230,Z3190⟩,⟨⟨(R u15 Z786 15),Z4104,(R u15 Z786 15),(R u15 Z786 15)⟩,(R Z1629 u31 31),Z2363,Z3491⟩⟩,⟨⟨⟨Z113,Z3774,Z113,Z113⟩,(R u18 Z1087 18),Z1905,Z2693⟩,⟨⟨Z378,(R Z3921 u76 76),Z378,Z378⟩,(R u18 Z1296 18),Z2093,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z643,(R Z4027 u23 23),Z643,Z643⟩,(R (R Z1471 u31 31) u61 61),Z2261,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4120 u56 56),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 Z1720 34),(R u63 Z2385 63),Z3579⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3817,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u119 Z1162 119),Z1958,Z2736⟩,⟨⟨(R u65 Z443 65),(R Z3939 u76 76),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),(R u34 Z2131 34),Z2994⟩,⟨⟨Z693,Z4045,Z693,Z693⟩,Z1506,(R (R Z2323 u111 111) u125 125),Z3321⟩,⟨⟨(R u82 Z914 82),Z4136,(R u82 Z914 82),(R u82 Z914 82)⟩,Z1766,Z2459,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2015,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z522,(R Z3981 u23 23),Z522,Z522⟩,Z1397,(R Z2193 u59 59),Z3089⟩,⟨⟨(R u15 Z735 15),Z4064,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1534,Z2341,Z3432⟩,⟨⟨(R u18 Z972 18),(R Z4154 u56 56),(R u18 Z972 18),(R u18 Z972 18)⟩,(R u34 Z1811 34),(R Z2539 u97 97),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z1874,(R u119 Z2633 119)⟩,⟨⟨(R u15 Z315 15),Z3903,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1268,Z2064,Z2912⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,Z1438,Z2235,Z3195⟩,⟨⟨Z790,Z4108,Z790,Z790⟩,Z1644,Z2368,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R u34 Z1916 34),Z2700⟩,⟨⟨Z404,(R Z3925 u76 76),Z404,Z404⟩,(R u18 Z1303 18),Z2106,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z653,(R Z4031 u23 23),Z653,Z653⟩,Z1481,(R Z2275 u76 76),(R u63 Z3235 63)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4124,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1737 98),(R u63 Z2396 63),Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3837,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1176 u95 95),Z1971,Z2761⟩,⟨⟨(R u65 Z450 65),Z3945,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1369,(R u98 Z2145 98),Z3003⟩,⟨⟨Z701,Z4049,Z701,Z701⟩,Z1513,(R Z2327 u125 125),Z3327⟩,⟨⟨Z937,Z4140,Z937,Z937⟩,Z1780,Z2476,Z3661⟩⟩,⟨⟨⟨Z261,Z3875,Z261,Z261⟩,Z1228,Z2029,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u15 Z530 15),Z3985,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1402,Z2200,(R Z3095 u59 59)⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z4070,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,Z1539,Z2345,Z3445⟩,⟨⟨(R u18 Z983 18),(R Z4158 u56 56),(R u18 Z983 18),(R u18 Z983 18)⟩,(R u98 Z1828 98),(R u34 (R u18 Z2561 18) 34),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3759,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1064,Z1886,Z2656⟩,⟨⟨Z332,Z3911,Z332,Z332⟩,Z1280,Z2076,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z622 15),(R Z4018 u23 23),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1445 u76 76),Z2241,(R Z3201 u61 61)⟩,⟨⟨Z817,Z4112,Z817,Z817⟩,(R (R Z1655 u95 95) u128 128),Z2374,Z3546⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,(R u82 Z1113 82),(R u98 Z1932 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u1 Z414 1),(R Z3931 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1319 82),(R Z2114 u97 97),Z2969⟩,⟨⟨(R Z665 u79 79),Z4035,(R Z665 u79 79),(R Z665 u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2294,(R u63 Z3268 63)⟩,⟨⟨(R u82 Z901 82),Z4128,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u15 Z2402 15) 63),Z3615⟩⟩,⟨⟨⟨Z218,Z3842,Z218,Z218⟩,Z1210,(R Z1984 u55 55),Z2781⟩,⟨⟨Z472,Z3952,Z472,Z472⟩,(R Z1388 u95 95),(R u98 Z2157 98),Z3013⟩,⟨⟨Z719,Z4056,Z719,Z719⟩,Z1519,Z2331,Z3337⟩,⟨⟨Z960,(R Z4146 u56 56),Z960,Z960⟩,Z1792,(R (R Z2485 u111 111) u128 128),Z3680⟩⟩,⟨⟨⟨Z281,Z3883,Z281,Z281⟩,Z1239,Z2039,(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z558,Z3994,Z558,Z558⟩,Z1407,(R (R Z2221 u111 111) u123 123),Z3113⟩,⟨⟨(R u15 Z778 15),Z4074,(R u15 Z778 15),(R u15 Z778 15)⟩,Z1545,Z2354,Z3460⟩,⟨⟨(R u82 Z1000 82),(R Z4163 u56 56),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u98 Z1838 98),(R u98 (R u82 Z2587 82) 98),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,Z1898,Z2681⟩,⟨⟨Z353,Z3916,Z353,Z353⟩,Z1286,Z2086,Z2946⟩,⟨⟨(R u15 Z632 15),(R Z4023 u23 23),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1453,Z2252,Z3222⟩,⟨⟨(R (R Z824 u76 76) u79 79),Z4116,(R (R Z824 u76 76) u79 79),(R (R Z824 u76 76) u79 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2378,Z3561⟩⟩,⟨⟨⟨Z173,Z3810,Z173,Z173⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R u119 Z2727 119)⟩,⟨⟨(R u1 Z423 1),(R Z3935 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u34 Z2122 34),Z2989⟩,⟨⟨(R Z670 u79 79),Z4041,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1501,(R Z2302 u61 61),(R Z3290 u56 56)⟩,⟨⟨(R u82 Z907 82),Z4132,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1754,Z2450,Z3632⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3854,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1216,(R u119 Z1996 119),Z2794⟩,⟨⟨(R u15 Z513 15),(R Z3957 u56 56),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1392 u95 95) u123 123),Z2170,Z3071⟩,⟨⟨Z723,Z4060,Z723,Z723⟩,Z1528,Z2336,Z3363⟩,⟨⟨Z966,Z4150,Z966,Z966⟩,(R u34 Z1800 34),Z2512,Z3686⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3890,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1251,Z2051,(R u119 Z2888 119)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3999,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1414,Z2226,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z782 15),Z4078,(R u15 Z782 15),(R u15 Z782 15)⟩,Z1552,Z2358,Z3465⟩,⟨⟨(R u82 Z1011 82),Z4167,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1850,(R (R Z2615 u55 55) u59 59),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3738,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1044 u23 23),Z1867,Z2623⟩,⟨⟨(R u15 Z305 15),(R Z3900 u23 23),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1264,Z2057,Z2898⟩,⟨⟨Z588,(R Z4010 u56 56),Z588,Z588⟩,Z1427,Z2231,Z3191⟩,⟨⟨(R u15 Z787 15),Z4105,(R u15 Z787 15),(R u15 Z787 15)⟩,(R Z1630 u31 31),Z2364,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1088 18),(R u34 Z1906 34),Z2695⟩,⟨⟨Z400,(R (R Z3922 u23 23) u76 76),Z400,Z400⟩,(R u18 Z1297 18),Z2096,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z650,(R Z4028 u23 23),Z650,Z650⟩,(R (R Z1473 u31 31) u61 61),Z2266,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4121,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),(R u63 Z2390 63),Z3582⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,(R u119 Z1168 119),Z1959,(R u119 Z2739 119)⟩,⟨⟨(R u65 Z446 65),Z3942,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),(R u34 Z2132 34),Z2995⟩,⟨⟨Z694,(R Z4046 u56 56),Z694,Z694⟩,Z1508,(R Z2324 u111 111),Z3323⟩,⟨⟨(R u82 (R Z916 u66 66) 82),(R Z4137 u56 56),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1768,Z2460,Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1225,Z2016,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u15 Z524 15),(R Z3982 u23 23),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1399,(R Z2195 u59 59),(R Z3092 u59 59)⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z4067,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,Z1535,Z2342,Z3434⟩,⟨⟨(R u18 Z974 18),Z4155,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u34 Z1812 34),(R u34 (R u18 Z2551 18) 34),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3745,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z1875,(R Z2644 u123 123)⟩,⟨⟨(R u15 Z318 15),Z3908,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1273,Z2065,Z2920⟩,⟨⟨(R u15 Z619 15),Z4015,(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z1441 u76 76),Z2236,(R Z3198 u61 61)⟩,⟨⟨Z793,Z4109,Z793,Z793⟩,Z1646,Z2369,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),(R u34 Z1917 34),Z2706⟩,⟨⟨Z405,(R Z3928 u76 76),Z405,Z405⟩,(R u18 Z1305 18),Z2109,Z2965⟩,⟨⟨Z654,(R Z4032 u23 23),Z654,Z654⟩,Z1490,Z2276,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4125,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1739 98),(R u63 (R u15 Z2398 15) 63),Z3598⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3839,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,(R Z1979 u55 55),Z2762⟩,⟨⟨(R u65 Z452 65),Z3946,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1370,(R u98 Z2148 98),Z3004⟩,⟨⟨Z707,Z4050,Z707,Z707⟩,Z1514,(R (R Z2328 u111 111) u125 125),Z3328⟩,⟨⟨(R Z938 u23 23),Z4143,(R Z938 u23 23),(R Z938 u23 23)⟩,Z1781,Z2479,Z3663⟩⟩,⟨⟨⟨Z262,Z3880,Z262,Z262⟩,Z1231,(R Z2032 u56 56),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u15 Z531 15),Z3986,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1403,(R (R Z2217 u111 111) u123 123),(R Z3096 u59 59)⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z4071,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,Z1540,Z2348,Z3452⟩,⟨⟨(R u18 Z985 18),Z4160,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u98 Z1829 98),(R u98 (R u82 Z2577 82) 98),Z3706⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,Z1069,Z1887,(R Z2670 u56 56)⟩,⟨⟨(R Z348 u79 79),Z3913,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1282,Z2077,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z628,(R Z4019 u23 23),Z628,Z628⟩,(R Z1446 u76 76),Z2242,(R Z3202 u61 61)⟩,⟨⟨Z818,Z4113,Z818,Z818⟩,(R (R Z1656 u95 95) u128 128),Z2375,Z3553⟩⟩,⟨⟨⟨Z146,Z3803,Z146,Z146⟩,(R u82 Z1114 82),(R u98 Z1936 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u1 Z415 1),(R Z3932 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),(R Z2115 u97 97),Z2971⟩,⟨⟨(R Z666 u79 79),Z4038,(R Z666 u79 79),(R Z666 u79 79)⟩,(R (R Z1497 u95 95) u125 125),(R Z2297 u61 61),(R u63 Z3270 63)⟩,⟨⟨(R u82 Z902 82),(R Z4129 u56 56),(R u82 Z902 82),(R u82 Z902 82)⟩,Z1746,Z2435,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1211,Z1985,Z2787⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,(R (R Z1389 u95 95) u123 123),(R u98 Z2158 98),Z3015⟩,⟨⟨Z720,Z4057,Z720,Z720⟩,Z1520,Z2332,Z3339⟩,⟨⟨Z961,Z4147,Z961,Z961⟩,(R Z1793 u97 97),(R (R Z2486 u111 111) u128 128),Z3682⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,Z1242,Z2042,(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3996,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1410,(R (R Z2222 u111 111) u123 123),Z3117⟩,⟨⟨(R u15 Z779 15),(R Z4075 u56 56),(R u15 Z779 15),(R u15 Z779 15)⟩,Z1546,Z2355,Z3462⟩,⟨⟨(R u82 Z1007 82),(R Z4164 u56 56),(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u98 Z1839 98),Z2594,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1077 18),(R Z1899 u97 97),Z2682⟩,⟨⟨Z366,Z3917,Z366,Z366⟩,Z1288,Z2088,Z2947⟩,⟨⟨(R u15 Z633 15),(R Z4024 u23 23),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1464,Z2254,Z3223⟩,⟨⟨(R (R Z825 u76 76) u79 79),Z4117,(R (R Z825 u76 76) u79 79),(R (R Z825 u76 76) u79 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2379,Z3574⟩⟩,⟨⟨⟨Z174,Z3813,Z174,Z174⟩,(R u82 Z1121 82),(R u98 Z1944 98),(R u119 Z2729 119)⟩,⟨⟨(R u1 Z424 1),(R (R Z3936 u56 56) u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R u34 Z2125 34),Z2990⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,Z1502,Z2307,Z3317⟩,⟨⟨(R u82 Z909 82),Z4133,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1763,Z2456,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1217,(R Z2006 u111 111),Z2799⟩,⟨⟨(R u15 Z517 15),Z3958,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1393 u95 95) u123 123),Z2172,Z3082⟩,⟨⟨(R u15 Z725 15),(R Z4061 u56 56),(R u15 Z725 15),(R u15 Z725 15)⟩,Z1529,Z2337,Z3385⟩,⟨⟨Z967,Z4151,Z967,Z967⟩,(R u34 Z1801 34),Z2513,Z3688⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3891,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1254,Z2052,(R u119 Z2891 119)⟩,⟨⟨Z580,Z4005,Z580,Z580⟩,Z1418,Z2227,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u15 Z783 15),Z4083,(R u15 Z783 15),(R u15 Z783 15)⟩,Z1606,Z2359,Z3467⟩,⟨(R u82 Z1012 82),Z1852,(R (R Z2616 u55 55) u59 59),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1046 u23 23),Z1868,Z2624⟩,⟨⟨Z307,Z3901,Z307,Z307⟩,Z1265,Z2058,Z2901⟩,⟨⟨Z590,Z4012,Z590,Z590⟩,Z1429,Z2232,Z3193⟩,⟨⟨Z788,Z4106,Z788,Z788⟩,(R Z1631 u31 31),Z2365,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3787,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1089 18),(R u34 Z1910 34),Z2696⟩,⟨⟨Z402,(R Z3923 u76 76),Z402,Z402⟩,(R u18 Z1299 18),Z2102,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z651,(R Z4029 u23 23),Z651,Z651⟩,Z1478,(R Z2271 u76 76),(R Z3228 u125 125)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4122,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1735 98),(R u63 (R u15 Z2392 15) 63),Z3591⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3830,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u119 Z1171 119),Z1962,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z3943 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),(R u34 Z2134 34),Z2997⟩,⟨⟨Z695,Z4047,Z695,Z695⟩,Z1510,(R (R Z2325 u111 111) u125 125),Z3324⟩,⟨⟨Z917,Z4138,Z917,Z917⟩,Z1770,Z2472,Z3644⟩⟩,⟨⟨⟨Z244,Z3873,Z244,Z244⟩,Z1226,Z2018,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u15 Z525 15),Z3983,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1400,(R Z2196 u59 59),(R Z3093 u59 59)⟩,⟨⟨(R u15 Z746 15),Z4068,(R u15 Z746 15),(R u15 Z746 15)⟩,Z1536,Z2343,Z3437⟩,⟨⟨(R u18 Z981 18),Z4156,(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1826 98),(R u34 (R u18 Z2557 18) 34),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z1877,Z2647⟩,⟨⟨(R Z323 u23 23),Z3909,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1274,Z2067,Z2922⟩,⟨⟨(R u15 Z620 15),Z4016,(R u15 Z620 15),(R u15 Z620 15)⟩,(R Z1443 u76 76),Z2239,(R Z3199 u61 61)⟩,⟨⟨Z795,(R Z4110 u56 56),Z795,Z795⟩,Z1649,Z2370,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3795,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u34 Z1918 34),Z2710⟩,⟨⟨Z406,(R Z3929 u76 76),Z406,Z406⟩,(R u18 Z1306 18),(R Z2111 u97 97),Z2966⟩,⟨⟨Z663,(R Z4033 u23 23),Z663,Z663⟩,(R Z1494 u95 95),Z2281,(R u63 Z3265 63)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4126,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1740 98),(R u63 Z2399 63),Z3613⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3840,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,(R Z1982 u55 55),(R Z2776 u56 56)⟩,⟨⟨Z460,Z3949,Z460,Z460⟩,Z1375,(R u98 Z2151 98),Z3010⟩,⟨⟨Z713,Z4053,Z713,Z713⟩,Z1515,Z2329,Z3333⟩,⟨⟨Z948,Z4144,Z948,Z948⟩,Z1789,(R (R Z2482 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨Z275,Z3881,Z275,Z275⟩,Z1235,(R Z2034 u56 56),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z536,Z3987,Z536,Z536⟩,Z1404,(R (R Z2219 u111 111) u123 123),Z3111⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4072,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1541,Z2349,Z3456⟩,⟨⟨(R u82 Z997 82),Z4161,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u98 Z1836 98),(R u98 (R u82 Z2583 82) 98),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,Z1892,(R Z2673 u56 56)⟩,⟨⟨(R Z350 u79 79),(R Z3914 u56 56),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1283,Z2080,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z630 15),(R Z4020 u23 23),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1447,Z2244,Z3220⟩,⟨⟨Z819,Z4114,Z819,Z819⟩,(R (R Z1657 u95 95) u128 128),Z2376,Z3559⟩⟩,⟨⟨⟨Z158,Z3806,Z158,Z158⟩,(R u82 Z1115 82),(R u98 Z1937 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z3933 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),Z2117,Z2977⟩,⟨⟨(R Z667 u79 79),Z4039,(R Z667 u79 79),(R Z667 u79 79)⟩,(R (R Z1499 u95 95) u125 125),(R Z2299 u61 61),(R u63 Z3271 63)⟩,⟨⟨(R u82 Z903 82),Z4130,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1751,Z2446,Z3619⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1213,(R u119 Z1987 119),Z2788⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3955,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R (R Z1390 u95 95) u123 123),(R u98 Z2160 98),Z3016⟩,⟨⟨Z721,Z4058,Z721,Z721⟩,Z1526,Z2333,Z3341⟩,⟨⟨Z963,Z4148,Z963,Z963⟩,(R Z1795 u97 97),(R Z2487 u128 128),Z3683⟩⟩,⟨⟨⟨Z289,Z3885,Z289,Z289⟩,Z1247,Z2045,(R u119 Z2855 119)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3997,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1412,Z2223,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u15 Z780 15),Z4076,(R u15 Z780 15),(R u15 Z780 15)⟩,Z1547,Z2356,Z3463⟩,⟨⟨(R u82 Z1009 82),Z4165,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u98 Z1840 98),Z2597,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3771,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1081 18),(R Z1900 u97 97),Z2690⟩,⟨⟨Z374,(R Z3918 u76 76),Z374,Z374⟩,(R u18 Z1290 18),Z2089,Z2948⟩,⟨⟨(R u15 Z634 15),(R Z4025 u23 23),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1469 u31 31) u61 61),Z2255,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R (R Z826 u76 76) u79 79),Z4118,(R (R Z826 u76 76) u79 79),(R (R Z826 u76 76) u79 79)⟩,(R u34 (R u1 Z1668 1) 34),Z2380,Z3575⟩⟩,⟨⟨⟨Z186,Z3814,Z186,Z186⟩,Z1156,(R u98 Z1948 98),(R u119 Z2730 119)⟩,⟨⟨(R u1 Z426 1),(R Z3937 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R u34 Z2126 34),Z2991⟩,⟨⟨Z690,Z4043,Z690,Z690⟩,Z1503,Z2309,Z3318⟩,⟨⟨(R u82 Z910 82),Z4134,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1764,Z2457,Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1222,Z2011,Z2800⟩,⟨⟨(R u15 Z518 15),Z3959,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1394,Z2174,Z3087⟩,⟨⟨(R u15 Z726 15),Z4062,(R u15 Z726 15),(R u15 Z726 15)⟩,Z1530,Z2338,Z3395⟩,⟨⟨Z970,Z4152,Z970,Z970⟩,(R u34 Z1802 34),Z2525,Z3689⟩⟩,⟨⟨⟨Z300,(R Z3895 u76 76),Z300,Z300⟩,Z1259,Z2054,(R u119 Z2892 119)⟩,⟨⟨Z581,Z4007,Z581,Z581⟩,Z1421,Z2228,Z3177⟩,⟨⟨(R u15 Z784 15),(R Z4095 u56 56),(R u15 Z784 15),(R u15 Z784 15)⟩,Z1618,Z2361,Z3488⟩,⟨Z1023,Z1854,(R (R Z2619 u55 55) u59 59),Z3733⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
