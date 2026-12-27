import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15033253984) (lf 548871) (lf 548871)) (lf 100617260679318) (lf 139103322218653) (lf 3490135)) (node (lf 954862087250813074) (lf 1745097) (lf 13282196226605860028488) (lf 3408255)) (node (lf 1859747) (lf 1504253957554880526) (lf 2007157) (lf 12215148598)) (node (lf 11879702695) (lf 118761685926038) (lf 3293449) (lf 123157785346106))) (node (node (node (lf 2617368583) (lf 15435907174) (lf 2617368583) (lf 2617368583)) (lf 136902151184565) (lf 53332555800657) (lf 3162467)) (node (lf 118207768879239) (lf 127008023044231) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 56628540137479) (lf 132505178546321) (lf 66528306077785) (lf 15435874339)) (node (lf 132504104607917) (lf 103972048137830297449857048) (lf 3309867) (lf 126456722931776))) (node (node (lf 900803498022609030) (lf 12550815914) (lf 1089996469384528034) (lf 3244397)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 62129722695761) (lf 13087473688)) (node (lf 15637749927) (lf 133605361361107) (lf 1121530463204868280) (lf 13087653934)) (node (lf 102816619602099) (lf 136903761928345) (lf 3326265) (lf 15436636262))) (node (node (lf 783705509597364358) (lf 581699) (lf 1612345298024710182) (lf 3228021)) (node (lf 10537345169) (lf 6241755211) (lf 64329148555347) (lf 1278019)) (node (lf 837765199679471754) (lf 14295916693) (lf 8657838145) (lf 117659958689846)) (node (lf 12416622741) (lf 1810525) (lf 3162439) (lf 14362165334)))) (node (node (node (node (lf 1204359) (lf 16913268832) (lf 1204359) (lf 1204359)) (lf 66524279136281) (lf 8265136760400524181660) (lf 3359067)) (node (lf 30238247673875) (lf 1876181) (lf 136905372803273) (lf 3539327)) (node (lf 1482915) (lf 7583965257) (lf 139104933028083) (lf 12886237248)) (node (lf 11745419407) (lf 1777753) (lf 3277083) (lf 12483117114))) (node (node (node (lf 4765048839) (lf 16913317990) (lf 4765048839) (lf 4765048839)) (lf 136901614182553) (lf 12987084341976450695248) (lf 3424615)) (node (lf 118209782145171) (lf 1035945575395639430) (lf 1639371844329701452) (lf 9664544784)) (node (lf 100617059377319) (lf 50033618231379) (lf 13872528070710125199416) (lf 16107044899)) (node (lf 132504104607889) (lf 123709622509769) (lf 3457327) (lf 136352327729216))) (node (node (lf 11476787339) (lf 4362592311) (lf 958565) (lf 3375473)) (node (lf 1237135) (lf 14564270217) (lf 13577380161132188991536) (lf 126454038577176)) (node (lf 15637881001) (lf 133605361344659) (lf 16980541660) (lf 11677769774)) (node (lf 133603213615283) (lf 9150593986187843141784) (lf 3375425) (lf 16107724912))) (node (node (lf 1204243) (lf 1630403) (lf 15638257831) (lf 3252619)) (node (lf 15100780689) (lf 7315628109) (lf 1666395641519685682) (lf 15033663584)) (node (lf 129754184655018) (lf 16443482325) (lf 3219847) (lf 15369420854)) (node (lf 11437260579666835947558) (lf 123709890978005) (lf 3359055) (lf 16913186902)))) (node (node (node (node (lf 1335435) (lf 1876074) (lf 1335435) (lf 1335435)) (lf 136901614297269) (lf 9298167940976408625308) (lf 3244381)) (node (lf 47832447000599) (lf 6912811079) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 1482925) (lf 62128917192781) (lf 139104664576181) (lf 1597603)) (node (lf 62126769446959) (lf 53332287348761) (lf 3260709) (lf 16912957498))) (node (node (node (lf 13355835527) (lf 2064490) (lf 13355835527) (lf 13355835527)) (lf 1531963) (lf 15101305041) (lf 3309929)) (node (lf 118209782145159) (lf 7047028807) (lf 1135039063399366860) (lf 16912613392)) (node (lf 127005875364007) (lf 50033618214931) (lf 136905641238713) (lf 16643981347)) (node (lf 8855301943827497287824) (lf 119311441666201) (lf 3277107) (lf 14630469699))) (node (node (lf 1171471) (lf 4228309039) (lf 2007269) (lf 3482023)) (node (lf 1581213) (lf 6107537483) (lf 16175177937) (lf 136349643374616)) (node (lf 58827831894059) (lf 8929206032956583854226) (lf 1056831) (lf 131953073193006)) (node (lf 133603213598867) (lf 6241869907) (lf 3522881) (lf 16644595832))) (node (node (lf 679955) (lf 598083) (lf 1044962122311188646) (lf 3473785)) (node (lf 1335331) (lf 14832771277) (lf 134706483716275) (lf 1278058)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3293443) (lf 133053121708086)) (node (lf 101717107957927) (lf 121510733455517) (lf 3490127) (lf 14630600794)))) (node (node (node (node (lf 873787397950750854) (lf 16242221170) (lf 873787397950750854) (lf 873787397950750854)) (lf 101717107875993) (lf 6376087639) (lf 3473761)) (node (lf 10268893319) (lf 98531217821732469624815622) (lf 58830516477995) (lf 105562780467216)) (node (lf 1368103) (lf 62128917192721) (lf 9150688575524852891828) (lf 14631067738)) (node (lf 106114751783081) (lf 66526963769417) (lf 3211559) (lf 119859653066816))) (node (node (node (lf 7305658333200028598407) (lf 136355683172466) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550815914) (lf 63229100089443) (lf 3441003)) (node (lf 12416393367) (lf 5973286921) (lf 1974447) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 102158438020455122562727954) (lf 136905574121656) (lf 100067235512366)) (node (lf 63225610002451) (lf 136903762026649) (lf 3473719) (lf 827459))) (node (node (lf 9731956871) (lf 11806492703664705568816) (lf 56631493189671) (lf 3424627)) (node (lf 1843353) (lf 120410282221707) (lf 16174948529) (lf 11678220334)) (node (lf 102815948431499) (lf 7852499029) (lf 8658034785) (lf 102266795671606)) (node (lf 8929061900174174208146) (lf 120960977617098) (lf 3227973) (lf 123159664394326))) (node (node (lf 12013723795) (lf 1646787) (lf 66527500755017) (lf 3219847)) (node (lf 811043) (lf 5033746447) (lf 134156727894194) (lf 2064540)) (node (lf 11142112670088899641358) (lf 119311441748119) (lf 3482023) (lf 12482797626)) (node (lf 828762948696850582) (lf 139103322218709) (lf 3359063) (lf 16913219674))))) (node (node (node (node (node (lf 548883) (lf 131956428636256) (lf 548883) (lf 548883)) (lf 1515577) (lf 139103053717661) (lf 3539287)) (node (lf 954862087519248530) (lf 1876169) (lf 136905372803303) (lf 3441023)) (node (lf 19596607522) (lf 1712209) (lf 66528306159701) (lf 12482723875)) (node (lf 11879702671) (lf 972895731106496662) (lf 3375377) (lf 12483076154))) (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 106115288604825) (lf 106390194929471084095537232) (lf 3309923)) (node (lf 118209782161559) (lf 1035945575462789314) (lf 1941613) (lf 123154966773776)) (node (lf 10846928735012479320070) (lf 1008921229187940496) (lf 66528305946681) (lf 15436374118)) (node (lf 132503030833297) (lf 123709622509781) (lf 3359023) (lf 12885770304))) (node (node (lf 900812294115631238) (lf 12550815914) (lf 827491) (lf 3309933)) (node (lf 6107389971) (lf 14564335817) (lf 62129722695729) (lf 117657945423896)) (node (lf 12416589993) (lf 133605361377491) (lf 139104664527069) (lf 117659421818926)) (node (lf 100617462112403) (lf 8265118743802991411352) (lf 3244349) (lf 868419))) (node (node (lf 10035389090457605750792) (lf 614467) (lf 15638257891) (lf 3277173)) (node (lf 12953297049) (lf 7315497035) (lf 64329148424243) (lf 1597596)) (node (lf 11879686315) (lf 14832836821) (lf 3162371) (lf 119858981978166)) (node (lf 16443187381) (lf 53332555817045) (lf 3211591) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 66524816023577) (lf 9298167940976811344028) (lf 3391835)) (node (lf 47830433718291) (lf 1026937276964864194) (lf 136905372803241) (lf 83572547584016)) (node (lf 1417385) (lf 7584096337) (lf 136905641320661) (lf 548899)) (node (lf 792729753094504590) (lf 53332287348821) (lf 3178789) (lf 131953878499386))) (node (node (node (lf 9597689991) (lf 16107044970) (lf 9597689991) (lf 9597689991)) (lf 7084382990303170461848) (lf 12987084341976450662480) (lf 3457383)) (node (lf 12282159239) (lf 1646665) (lf 139104396091597) (lf 131951059927056)) (node (lf 100616656707719) (lf 63227757764691) (lf 13872528070710125068344) (lf 16107462768)) (node (lf 7084346957107568115856) (lf 136904298930391) (lf 3506479) (lf 16913006656))) (node (node (lf 13624270987) (lf 4362592303) (lf 1876195) (lf 3408241)) (node (lf 1228942) (lf 15638012041) (lf 13577380161132188794928) (lf 10201415704)) (node (lf 15637749897) (lf 8929206034056162730178) (lf 16980476124) (lf 15369355310)) (node (lf 102816619585683) (lf 9150593986187708924056) (lf 3440961) (lf 16241279043))) (node (node (lf 188435) (lf 1663171) (lf 15504007367) (lf 3375481)) (node (lf 15101075613) (lf 14027432139) (lf 13651113095330339110962) (lf 1278053)) (node (lf 1433647) (lf 16443416725) (lf 3252619) (lf 126456051843126)) (node (lf 11437260579666835947542) (lf 123709890977997) (lf 3408207) (lf 123159932829786)))) (node (node (node (node (lf 1597579) (lf 16107044965) (lf 1597579) (lf 1597579)) (lf 106115288719529) (lf 6510338139) (lf 3318163)) (node (lf 47832446984211) (lf 6912925767) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 1876141) (lf 62127843418129) (lf 139104933028053) (lf 14362001443)) (node (lf 62125695688721) (lf 66526426882073) (lf 3309861) (lf 12885450816))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 3959840811) (lf 15101272273) (lf 3342697)) (node (lf 7896026202252887867526) (lf 5973352521) (lf 1080994217999302828) (lf 10470227992)) (node (lf 127005875298439) (lf 63227757748243) (lf 136905641107641) (lf 16644333688)) (node (lf 1466419) (lf 136903762043033) (lf 3359031) (lf 14631329882))) (node (node (lf 3154255887) (lf 11732417495893935570990) (lf 1892455) (lf 3506545)) (node (lf 1843357) (lf 7181279307) (lf 16175177905) (lf 16912678936)) (node (lf 1342104577880973346) (lf 7852433491) (lf 778303) (lf 133052584837166)) (node (lf 6863008549520194945170) (lf 6241869899) (lf 3547567) (lf 2064451))) (node (node (lf 5570453523) (lf 630851) (lf 1908841) (lf 3506553)) (node (lf 319523) (lf 15906513101) (lf 134706483585203) (lf 16107405424)) (node (lf 11142112670088899674150) (lf 12617996333166656798742) (lf 3326211) (lf 136351656640566)) (node (lf 101717107957911) (lf 139103053766861) (lf 3539279) (lf 131956025983066)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 136901614297257) (lf 778331) (lf 3490145)) (node (lf 12282175639) (lf 127008023060679) (lf 1630362445917470794) (lf 9664225296)) (node (lf 30239724199943) (lf 132506252353741) (lf 9298262528114529304756) (lf 15033172003)) (node (lf 106114751783057) (lf 53332287234073) (lf 3260711) (lf 123158187999296))) (node (node (node (lf 13745036271623) (lf 16913416306) (lf 13745036271623) (lf 13745036271623)) (lf 12550815914) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 14563877015) (lf 14027399367) (lf 1892527) (lf 102264782405656)) (node (lf 11879653543) (lf 120410953392339) (lf 136905573990584) (lf 102266258800686)) (node (lf 63225878437907) (lf 136904298930377) (lf 3506487) (lf 1597541))) (node (node (lf 11745239183) (lf 12953526449) (lf 1612345848116297798) (lf 3473779)) (node (lf 1581201) (lf 112163810721930) (lf 132507057856721) (lf 12215091254)) (node (lf 102816082649227) (lf 14564368595) (lf 8658034753) (lf 105565330604086)) (node (lf 12416622771) (lf 14765744338) (lf 3260741) (lf 14362124374))) (node (node (lf 14161207443) (lf 1679555) (lf 66528037642313) (lf 3416479)) (node (lf 1368227) (lf 1504253957957566534) (lf 134156727763122) (lf 11677319203)) (node (lf 11142112669538808283150) (lf 119311441649815) (lf 3514795) (lf 13087752250)) (node (lf 101167352135846) (lf 123709890928797) (lf 3408215) (lf 15033213024))))) (node (node (node (node (node (lf 1161964990027153414) (lf 133055940280416) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 35737953558553) (lf 139103053652125) (lf 3178841)) (node (lf 954862087519273109) (lf 1745101) (lf 136904835915977) (lf 3473791)) (node (lf 1384611) (lf 6510223437) (lf 1675403390463279188) (lf 12483584058)) (node (lf 96218744414351) (lf 118761685827734) (lf 3490065) (lf 15369453626))) (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 136902151184553) (lf 12986944728738600517712) (lf 3359079)) (node (lf 12282159251) (lf 963880284776317062) (lf 62129722712141) (lf 9664503824)) (node (lf 10847144907794593103878) (lf 1080978823225868432) (lf 66527500640313) (lf 868387)) (node (lf 132504104607913) (lf 136903762043093) (lf 3408175) (lf 131954281152576))) (node (node (lf 900812294652502150) (lf 2588730) (lf 860261) (lf 3342701)) (node (lf 18925174802) (lf 15638077641) (lf 62129454063665) (lf 119856968712216)) (node (lf 15637815465) (lf 120410953375891) (lf 139104597410012) (lf 119858445107246)) (node (lf 133602945179827) (lf 9150593986187843240088) (lf 3162431) (lf 1597546))) (node (node (lf 14026940559) (lf 680003) (lf 128108608643271) (lf 3309941)) (node (lf 15100780697) (lf 6241787981) (lf 1666395641519816786) (lf 14362574934)) (node (lf 15906218155) (lf 16443449557) (lf 3187075) (lf 123157516910646)) (node (lf 1499191) (lf 53332555817037) (lf 3293511) (lf 133055269191766)))) (node (node (node (node (lf 1597575) (lf 15436914790) (lf 1597575) (lf 1597575)) (lf 1405189058262908952) (lf 9298167940976811278492) (lf 3473755)) (node (lf 30238247673863) (lf 1630279) (lf 136904835670185) (lf 10470162448)) (node (lf 1482921) (lf 6510223377) (lf 136905641320629) (lf 1597475)) (node (lf 1450033) (lf 53332287348809) (lf 3195173) (lf 133053390143546))) (node (node (node (lf 10134610055) (lf 16241279082) (lf 10134610055) (lf 10134610055)) (lf 9150418326558640242840) (lf 12987084341976316444752) (lf 3506535)) (node (lf 14429642887) (lf 5436416071) (lf 139104396091565) (lf 133050571571216)) (node (lf 127005875314855) (lf 63228026200147) (lf 13872528070709319761976) (lf 16241279011)) (node (lf 8855234388183685070992) (lf 123709622509721) (lf 3522863) (lf 14362001475))) (node (node (lf 13624500363) (lf 4228341815) (lf 1908965) (lf 3441009)) (node (lf 1286297) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 131951596797976)) (node (lf 8560118009301034123400) (lf 8043744303020015894674) (lf 139104597410012) (lf 126455514972206)) (node (lf 133603213631667) (lf 1794139) (lf 3473729) (lf 16241942642))) (node (node (lf 3422740499) (lf 1728707) (lf 15504007335) (lf 3424633)) (node (lf 15100747921) (lf 14832738507) (lf 1666395090623021106) (lf 1876124)) (node (lf 26941189349415) (lf 1761367) (lf 3260675) (lf 12214681654)) (node (lf 11437260579666835849238) (lf 139103322218715) (lf 3440975) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16108003440) (lf 1335443) (lf 1335443)) (lf 106115288719513) (lf 6510338135) (lf 3375457)) (node (lf 47832446984199) (lf 5839052807) (lf 59930565173323) (lf 100065222246416)) (node (lf 1876149) (lf 62128917192777) (lf 139104933028021) (lf 14362632278)) (node (lf 62126769446929) (lf 66526963769429) (lf 3326245) (lf 13087801408))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 483371) (lf 123709823844560) (lf 3359083)) (node (lf 1253401) (lf 7047094345) (lf 1135037413527748780) (lf 10939990040)) (node (lf 6715398561535624495238) (lf 63228026183699) (lf 136904835801273) (lf 2064419)) (node (lf 32439284424723) (lf 136904298930389) (lf 3408183) (lf 15033172035))) (node (node (lf 3154239495) (lf 1581121) (lf 57731273482311) (lf 3359091)) (node (lf 1253521) (lf 7181393995) (lf 16175145169) (lf 1277987)) (node (lf 1342130966965346338) (lf 6241853525) (lf 210015311609918) (lf 136351119769646)) (node (lf 8929061901273753084066) (lf 12765570287955625001034) (lf 3178821) (lf 2064579))) (node (node (lf 12013707411) (lf 696387) (lf 66528037642343) (lf 3539321)) (node (lf 352291) (lf 15906611405) (lf 133605898215603) (lf 16241623154)) (node (lf 11142049619144025096206) (lf 12617996332616565440534) (lf 3350935) (lf 16912924726)) (node (lf 101717107859607) (lf 121510733389981) (lf 3162451) (lf 133055537627226)))) (node (node (node (node (lf 2617319431) (lf 16644874360) (lf 2617319431) (lf 2617319431)) (lf 136901614297241) (lf 778327) (lf 3514795)) (node (lf 14429659287) (lf 118210990497927) (lf 1630362445917470762) (lf 13087408144)) (node (lf 56628540203047) (lf 132505178579089) (lf 9298276040562678857908) (lf 15033720928)) (node (lf 132504104607919) (lf 66526963769369) (lf 3326247) (lf 12885729344))) (node (node (node (lf 1188989885655097350) (lf 16913465464) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 1532082) (lf 106994141352965631956762658) (lf 3506539)) (node (lf 119307280507017) (lf 14564270279) (lf 16108011694) (lf 105563317338136)) (node (lf 12416524455) (lf 133605092925651) (lf 1121530463204868280) (lf 105564793733166)) (node (lf 11289668611578869858322) (lf 123709622395033) (lf 3522871) (lf 1876163))) (node (node (lf 11745222795) (lf 12953518256) (lf 1612345848116297766) (lf 3506547)) (node (lf 1843345) (lf 1679437) (lf 1085497268139327664) (lf 12483526714)) (node (lf 783720904639398026) (lf 14832804051) (lf 8657969249) (lf 12214362166)) (node (lf 12148170901) (lf 14765744330) (lf 3293509) (lf 15369683030))) (node (node (lf 14161436819) (lf 1745091) (lf 13282160193960349040712) (lf 3359103)) (node (lf 1400995) (lf 1504253957957566478) (lf 1099011914909499570) (lf 11678277678)) (node (lf 11879702699) (lf 118211661586583) (lf 3547567) (lf 117660227125306)) (node (lf 101167352135830) (lf 139103322218701) (lf 3424599) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 136354475212896) (lf 1138823) (lf 1138823)) (lf 66524816023607) (lf 9298167940976811344076) (lf 3211609)) (node (lf 1237015) (lf 1876173) (lf 136904835915945) (lf 3506559)) (node (lf 1417379) (lf 6510223433) (lf 1675405039932047444) (lf 12885426211)) (node (lf 11745452175) (lf 118211594469526) (lf 3522833) (lf 126456320278586))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 136902151184537) (lf 12987084341976450695256) (lf 3408231)) (node (lf 14429642899) (lf 1035937878814244998) (lf 1639370194860933196) (lf 126453501706256)) (node (lf 10847144912192639614982) (lf 1728595) (lf 13872528070710125199448) (lf 1335402)) (node (lf 132503030800529) (lf 119311441764505) (lf 3440943) (lf 133053792796736))) (node (node (lf 900812294652559497) (lf 4362592315) (lf 893029) (lf 3285391)) (node (lf 14765236372) (lf 15638143177) (lf 13577380161132188991568) (lf 123155503644696)) (node (lf 12416524425) (lf 133605092909203) (lf 16980541676) (lf 123156980039726)) (node (lf 102816485367955) (lf 9150562459341049888920) (lf 3350935) (lf 16107044931))) (node (node (lf 936845489248256136) (lf 811075) (lf 15638257863) (lf 3342709)) (node (lf 12953297041) (lf 7315529805) (lf 1666395641519816754) (lf 14631010394)) (node (lf 15906250925) (lf 14564368533) (lf 3195139) (lf 12214640694)) (node (lf 30239992635415) (lf 1567303803656110156) (lf 3162443) (lf 136353804124246)))) (node (node (node (node (lf 1204363) (lf 868453) (lf 1204363) (lf 1204363)) (lf 106115288719541) (lf 9298154428528259072156) (lf 3490139)) (node (lf 47830433718279) (lf 5839069255) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 1876137) (lf 7583965201) (lf 139104664576213) (lf 1335363)) (node (lf 35737416622097) (lf 66526963769431) (lf 3227941) (lf 136351925076026))) (node (node (node (lf 11208351879) (lf 16643981418) (lf 11208351879) (lf 11208351879)) (lf 9150449853405299277976) (lf 15101305049) (lf 3211625)) (node (lf 14429905047) (lf 5973286983) (lf 139104127393965) (lf 136349106503696)) (node (lf 100617059360903) (lf 63228026216531) (lf 136905641238745) (lf 16241680498)) (node (lf 8855301943827497320592) (lf 136903762043081) (lf 3195187) (lf 14362894422))) (node (node (lf 111062084075659) (lf 4228341807) (lf 1941733) (lf 3457393)) (node (lf 1286289) (lf 1663051) (lf 16175177961) (lf 133051108442136)) (node (lf 1400875) (lf 8929188018558074372242) (lf 1056863) (lf 11677810734)) (node (lf 133602945163411) (lf 51133398278219) (lf 3506497) (lf 16643981379))) (node (node (lf 5570224147) (lf 1859779) (lf 15503777959) (lf 3449251)) (node (lf 1008911880117485712) (lf 15906480331) (lf 134706483716307) (lf 15436316774)) (node (lf 34637904994319) (lf 12617996333166656897094) (lf 3285391) (lf 131953610063926)) (node (lf 11437260579116744491030) (lf 139103053766869) (lf 3457359) (lf 126458467762266)))) (node (node (node (node (lf 1597587) (lf 16241279077) (lf 1597587) (lf 1597587)) (lf 136902151184567) (lf 794719) (lf 3440993)) (node (lf 10268893331) (lf 6912794631) (lf 59930564976683) (lf 102264245534736)) (node (lf 1026919682631073954) (lf 62127843385361) (lf 9298276040563618513076) (lf 14630469667)) (node (lf 106114751783085) (lf 53332287332377) (lf 3162407) (lf 117660629778496))) (node (node (node (lf 13356032135) (lf 16913399920) (lf 13356032135) (lf 13356032135)) (lf 3959840811) (lf 1859683) (lf 3391851)) (node (lf 48932092846089) (lf 7047159881) (lf 1974503) (lf 95667712540696)) (node (lf 8486285992611741450374) (lf 102157552558725185994768402) (lf 136905574121688) (lf 2064547)) (node (lf 63225878470707) (lf 123709622493337) (lf 3424567) (lf 15033983072))) (node (node (lf 9731956875) (lf 4362543153) (lf 57731273482279) (lf 3391859)) (node (lf 1581209) (lf 12175328519691929477186) (lf 16175145137) (lf 1335452)) (node (lf 102816082665643) (lf 7852466261) (lf 8658034801) (lf 16912859182)) (node (lf 8929043885775664726162) (lf 121510733439179) (lf 3195205) (lf 119861129461846))) (node (node (lf 14161191059) (lf 11953940565911115726914) (lf 62129454243913) (lf 3187075)) (node (lf 417827) (lf 5436399631) (lf 134156727894226) (lf 16644276344)) (node (lf 11142112670088899674126) (lf 119311441748167) (lf 3449251) (lf 105565599039546)) (node (lf 100617327796375) (lf 139103053766813) (lf 3342675) (lf 136354072559706)))) (node (node (node (node (lf 1543626759) (lf 2064613) (lf 1543626759) (lf 1543626759)) (lf 106115288703129) (lf 1843297) (lf 3539297)) (node (lf 100615582834823) (lf 127007083520135) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 56628003266567) (lf 132506252353737) (lf 2039929) (lf 1335397)) (node (lf 106114751766673) (lf 103972048106303450790821912) (lf 3162411) (lf 15369502784))) (node (node (lf 756688309946753158) (lf 1532074) (lf 1035953273856082082) (lf 3539307)) (node (lf 14564139161) (lf 15638012103) (lf 1974385) (lf 10201096216)) (node (lf 11342766217) (lf 118211795902611) (lf 136904768684216) (lf 11677491246)) (node (lf 11289920815357025861650) (lf 136904298930329) (lf 3211577) (lf 15435874371))) (node (node (lf 11745222791) (lf 1597507) (lf 1612345848116068390) (lf 3539315)) (node (lf 1843393) (lf 5436448843) (lf 1990771) (lf 12886179904)) (node (lf 837764100167843978) (lf 16443416787) (lf 8657969217) (lf 13087719478)) (node (lf 16443154611) (lf 14698561738) (lf 3342661) (lf 126458199326806))) (node (node (lf 945853788350218387) (lf 1679561) (lf 13282196222757368004680) (lf 3383707)) (node (lf 1466531) (lf 1504253957957533710) (lf 133605831098546) (lf 12214255651)) (node (lf 97318524477583) (lf 118761685926086) (lf 3383707) (lf 119859250413626)) (node (lf 101167352037526) (lf 123709890863261) (lf 3473751) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1a41fc34306fd 0x1cf2420c6a30326 0x1a62421c193032a 0x210e42186930322) (w 0x2116185841705f5 0x211e130826708b5 0x212607980f908b9 0x1892425c2c30515)) (q (w 0x19bc2d346258cfe 0x201a427c629109b 0x1b22428c7ff08ea 0xe743664853873a) (w 0x174242ac8351006 0x214c3ff45d18afa 0x19bc3364853904e 0x193242cc5cb10af))) (q (q (w 0xf2a42dc66d0cde 0xec4145485d8586 0x218633f85a290bf 0x218e12582490e71) (w 0x19b4432c66f0c2d 0x14ac433c42b0cdb 0x21ae23a852690d3 0x21b62bf867d0aa9)) (q (w 0x19f2437c67f0c29 0x155430a88718cfe 0x19aa43ac42b10e7 0xc6435348778c4a) (w 0x184c2c948799046 0x21ee13b81030bba 0x118443ec5790c55 0x21c6438866a90ff)))) (q (q (q (w 0x1922440c86b0aaa 0x133433e88838cfe 0x164c08148858aaa 0x221e30a842a8b27) (w 0x129c2ec86690c81 0x18742c244a784ee 0x15ac2e182448b0b 0x5ca122c1030b1e)) (q (w 0x53c11f456b823a 0x15fc2d181770b1f 0x168e0e6823a8aff 0x1bca2e1c19104b1) (w 0x74411e48898632 0x223634385549117 0x1cf2447c3190855 0x2841c24891849e))) (q (q (w 0x91c12487589127 0x225e0a88176912b 0x226612582470e75 0x10ac292c5250999) (w 0x172430a864904b2 0x3fc0e880189137 0x227e05780ca913b 0x1472450c20703d1)) (q (w 0xb0c1c248a383c6 0x11bc1c248a58576 0x22a60ed81d2914f 0x1eaa455c1650a8d) (w 0x22b63cc879b07da 0x45a457c50909f5 0x1c5400c48b1843e 0x17400c48b38f5e))))) (q (q (q (q (w 0x22d639c875f0e02 0x173c45bc61d0c35 0x17be32885ee9173 0x17c21dfc3bf0a81) (w 0x22ee2d585f18c3a 0x18222bbc5770b6d 0x15843c046098cfe 0x15843cc48bd8eee)) (q (w 0x1c6400c48bf8fd6 0x1f5400c47198f66 0x1c2400c48c18e6e 0x1edc00c47098f2a) (w 0x1c1400c471d8e3a 0x1a0c2aa47058ef6 0xff41fc828a8d07 0x22c611188b09187))) (q (q (w 0x1f5a1d3c3a710bd 0x16a242fc41b083a 0x17340bc88c58af2 0x23262288546918f) (w 0x10743ec48cb889e 0x9b41ec48cd882e 0x19fc2d948cf84d6 0x113c22885448b67)) (q (w 0x234e33785fc91a3 0x622fcc67f0bf1 0x1a12380c75f0e02 0x16a62aa85a90ca2) (w 0x15f42d648d582f2 0x235e30181790b5b 0x1f9a46cc8d30bd9 0x236e3cb8761040e)))) (q (q (q (w 0xa2a46ec1310401 0xe3c3b948df87e6 0x1852470c7650ec2 0x81c40348e38bf2) (w 0x1632472c7650f36 0x16fe08185bf0cf2 0x15ee2bd861b0851 0x16440df856f0b61)) (q (w 0x15be0cc8756837f 0x1c563ee8715022d 0x8ea473c5d504ed 0x22c2474c0fd01fe) (w 0x45a458c8e91196 0x22c439bc81f0e6e 0x165210fc21f0446 0x8fa2bac1030aea))) (q (q (w 0x142429d459582ae 0x23a602482429163 0xe02475c8610c29 0x3fc10048ed868a) (w 0x17406548ef81f6 0x9a4136838691e3 0x23d6128873c91e7 0x23de38482490e01)) (q (w 0x23e63cd82490ec9 0x13e247dc19d04b9 0xfb41ed48fd8a12 0x240633f85e891ff) (w 0x241617f89038c2a 0x17ec305c67b0c15 0xa2c18d8434920f 0x14fc28984891186)))))) (q (q (q (q (q (w 0x120c41b49098a76 0x156c3f3490b9052 0x1d5c0ce8836921b 0x24462848536921f) (w 0x244e2ab855f0f51 0x24562ab855d100d 0x245e3cd85590f51 0x245c2b0855b100d)) (q (w 0x1d942ac8772922f 0x246e43e85fe9233 0x1fba2dbc84d0b6d 0x117a426c825065e) (w 0x16fc106491d88ea 0x56c11f45bf9036 0x1bf43a08018923f 0x23cc47780188dfb))) (q (q (w 0x248621c880091df 0x209a041c1dd0105 0x13da0eec7ff0ab2 0xe02491c44b08a2) (w 0x3ec09b433f867e 0x1a1e30e8686826f 0x245440185591069 0x11342288538922b)) (q (w 0x249e0e581fc924b 0x1d52494c5790c9d 0x18d2495c743071e 0x216c29646358cfe) (w 0x42c088822c925b 0x24c60c78258925f 0x153c0c788c704b1 0xc9c1ef49338aa6)))) (q (q (q (w 0x196249bc2cf126b 0x19fc32a49398cde 0x19fe0e5823c8cab 0x6aa2bec57d0cbd) (w 0x4743f7493b8286 0x474499493d8ec6 0x195c33d85b49267 0x9ac13683de927f)) (q (w 0x250e335852c9283 0x8f24a2c44f0969 0x16dc0f4494783b6 0x6cc11e45b782f6) (w 0x252e20d87ea9293 0x162c4a6c6770ac5 0x14aa4a7c103000a 0x159c00249518a06))) (q (q (w 0x14aa2b3c5e30ad2 0x19ec32b4569873a 0x25560a8817a92a7 0x189e32b867b0c4d) (w 0x124abc4ed08c2 0x10b22b1c5650ac6 0x19ec2d2442d873a 0x256603c823c8acb)) (q (w 0x256e10282070da1 0x1d524aec1a504b9 0x20124afc78f02a2 0x105c3b24961882e) (w 0x259620b880692c7 0x252a4b3c4171011 0x4740bd494b882e 0x15a6104856892d3))))) (q (q (q (q (w 0x32a4b5c07d0479 0x474230496d810e 0x25c62bc85b892df 0x25ce0db82430f01) (w 0x35c36349758366 0x201c0f288e50412 0x25e6103825892ef 0x25ee18c81930999)) (q (w 0x17a24bec4750a59 0x15e42e645e99106 0x220e28085448af3 0x15222bcc5790c9d) (w 0x24b4266464f8a02 0x1e5410387d0925b 0x237e1f788de92ff 0x105c3db498187b2))) (q (q (w 0x25a62a989689307 0xf6a4c2c3650a31 0x77c2a4498787ee 0x195e2b286569313) (w 0x1394441c4a31105 0x26361f0864e9317 0x18aa4c7c6510c75 0x54424f462b92e2)) (q (w 0x19ee33d863692e3 0x105c38e49918b6a 0x26561af834e9327 0x12824cbc21304b9) (w 0x34437249998872 0x2676251854a9337 0x126c32c866f0c71 0x159431b465989ca)))) (q (q (q (w 0x18de101825c8acb 0x8fc4cfc4170f01 0x268e08e81e89343 0x1ffa4d2c3690a95) (w 0x105c4bb49a7882e 0x17d633b85f49353 0x15222f3c6770bcd 0x63c35549ab8a26)) (q (w 0x5ac0c889ad8ea2 0x26b642189ac935f 0x19224d8c54f12f9 0x8243d449b38bf2) (w 0x7841b38084936b 0xd0c1ef407f80fe 0x78606986de810b 0x26e620b89b78f36))) (q (q (w 0xa2a314c66f0c51 0xd8c145466f87d6 0x16f42be84ec9377 0xf722bec1ef0872) (w 0xaf41c049bd87d6 0x270617683da937f 0x270e1b282c90515 0x27161d183a90515)) (q (w 0xe1417582bb0515 0xeec14549c7886a 0x272e085822e9393 0x1dda4e6c23f0eed) (w 0x78c28d49cf82a2 0x19ba4e8c5370a7e 0x8f43bb49d387d2 0x6c408581ae93ab))))))) (q (q (q (q (q (q (w 0x1e8421c87a2835f 0x275e29d87a88363 0x8aa4ecc34307b5 0x262c24d49db8286) (w 0x277631581ec9317 0x140429b49df88be 0x278e239853e93c3 0x76c11549e58406)) (q (w 0x14ec0a4848e93cf 0x263c24f49e98a6e 0x27b645683dc93d7 0x27be0fe813d026d) (w 0x1ad400c49f18402 0xd741bf46b58d82 0x27ce20d87ec8d83 0x17524fac41b0dcd))) (q (q (w 0x175613b8005129a 0x253a4a6c4bb087d 0x106c3fb49f7836a 0x416082801893f3) (w 0xa2a4fdc41b0e31 0x11444e849fd863e 0x106c36249ff8a6e 0x280e21b84f89403)) (q (w 0x14e2502c1cd0401 0x10743ee4a0788e6 0x282e20e88b29413 0x1eba506c3650a89) (w 0x107434f4a0f883a 0x284e20e87429423 0x28464dc8a11031e 0x10fa50ac11d0d91)))) (q (q (q (w 0x105c400443f8896 0x286620b8746942f 0xa9250dc5610f55 0xa1420642a5857a) (w 0x1874329440b8816 0x28760e6823c881b 0x224a50fc3ed0ead 0xda427b4893874e)) (q (w 0x288e1a083db1443 0x14ea512c3ed0a91 0xe1a513c5370292 0x6fc08149bf937e) (w 0x28a61788066837f 0x13fa4e0c9c107bd 0x70c0fe4a2b839a 0x1554438852a945b))) (q (q (w 0x28be439842690e3 0x15541ea860b0d01 0xb4616885d49463 0x1462519c3ab0701) (w 0x12d251ac1df09e6 0x8f43ac44b585ea 0x8dc2764a37849e 0x238c2154a398942)) (q (w 0xca42ea4a3b86e6 0xedc14543298662 0xed44e44331877a 0xef618d89fc876f) (w 0x183631d86510c19 0x11d41ce88670a59 0x139430e865c8c77 0x103430d46518c1e))))) (q (q (q (q (w 0x186e0e684f8881b 0x219e23b8315098d 0x2726215890305f5 0x17f62fe8865084d) (w 0x131a432c2430e75 0xc1c21549fd8616 0x28fe1ce8426947b 0x1802520c13b026d)) (q (w 0xdcc343c5550d0e 0x1a042aa4a438526 0x4ac10c81fe8d03 0x177e2ef8276948b) (w 0x11d422d88770a59 0x291e26d853690ef 0x19f633e886f0845 0x1522300c61d0c01))) (q (q (w 0x174c2de486f9186 0x15540f586890b7b 0xdfc01a83809493 0x292c153837e9497) (w 0x132a527c389149b 0xeac21a4a518616 0x295606f873c94a7 0x4da52bc0d30db1)) (q (w 0x7ec0fe8a598066 0x7f40868a5894b7 0xbcc21a4a5983f6 0x11d422d4a5d85ea) (w 0x29860a181fe94bf 0x9da531c07b03f9 0x120c29b45d98bb2 0x299e1af853694cb)))) (q (q (q (w 0x1512534c5090a8d 0x14cc0fe4a6b8a12 0x5060a0848e94db 0xdfc1c380a30795) (w 0x17762ee827694df 0x13dc27f81df0a39 0x19b6336852694e3 0x1552539c48108b5)) (q (w 0x2414215467d8cfa 0x183e30e860e920b 0x97230ec3f90a89 0x230c2a24a758292) (w 0x29e614982fa94ef 0xbfa53dc2931089 0x81412c4a7d851a 0x2a0610b853a94ff))) (q (q (w 0x10fa041c0750105 0x3fc0ec443f8202 0x4d607d813483b3 0x14621a6c26d0699) (w 0x114428d451988a2 0x110608084408a37 0xa8a154c2690551 0x3fc0eb42a384d2)) (q (w 0xd46136835083af 0x5720afc0fd02bd 0x9b41a5415d81fa 0xd3e136834e8697) (w 0xa9a09cc0fb0271 0x114428b42a784d2 0x75607f81d48a2f 0x228a0e9c0ff03a5)))))) (q (q (q (q (q (w 0x114428e48a388a2 0x58607e81608a3b 0xb6a259c44f0965 0x113424742db84d6) (w 0x124e2268492891f 0x1242258c44f0961 0x3fc4544491889a 0x26b612a89ac9153)) (q (w 0x26524e1c4511385 0x11444c2499584da 0x2536080894c930b 0x28d2152c2690549) (w 0x155c4354a3588a2 0x11f6222847c90d7 0xa62282c4490a09 0x98c16b429984c2))) (q (q (w 0x55607a815485af 0x120223fc44508fd 0x11242834481888a 0x6f607b81bc8a0f) (w 0x12a2091c0f30245 0x99419c44a9888e 0xcde13283368673 0x49a0a9c0f502a5)) (q (w 0x3cc092412781e6 0x10f607c843c824b 0x15a221dc0f90875 0x27c52245698ab2) (w 0x223e2ae888e813f 0x16fa450c2491141 0x3d44a745bf8e62 0x28ee20a8a3a948b)))) (q (q (q (w 0x2722168c26305a1 0x99419449c9882e 0x242649289088653 0x226a31dc5590c75) (w 0x15c4002489b8ab6 0x15ce2b980048ae3 0x40a002c56d0009 0x1634081456d8b16)) (q (w 0x40e2c881028b17 0x9da129c5c504a5 0x176c13b458d8bae 0x1646344855484ef) (w 0x161a2aac6850aa9 0x19dc31045878ba6 0x174e33b85e08b8b 0x167a2cbc6770b2d))) (q (q (w 0x19dc129459f8cee 0x16be33c85ae84a7 0x16322c5c6790b15 0x19a4330458d8cf2) (w 0x176633485d88baf 0x122cdc6470b35 0x191c08140058c8e 0x9de32382768207)) (q (w 0x17922c0c6130b01 0x184c2b845db8c26 0x177630985dc8ae3 0x17022cec5c70b39) (w 0x171c2b945c18b8e 0x3ee07d80188ae7 0x62084c1090031 0x3c400c41018202))))) (q (q (q (q (w 0x3f607e801881e3 0x6207fc0ff0031 0x1c3c00c4107820e 0x178638f80188b8f) (w 0x622f2c7230031 0x1cac00c46138e5e 0x191e36b80188c43 0x62330c7330031)) (q (w 0x1a4400c46698e4e 0x2e00581168033 0x45a008c011022d 0x1c4408b4015802a) (w 0x10f6133843c822f 0x10f221dc2670875 0x110c21d443d8886 0x19de137843e8877))) (q (q (w 0x2532220c44b0881 0xd7c51a46798896 0x40613781008d0b 0x171a078c70d01e1) (w 0x1eec2f0425f84be 0x45e3de81168b8f 0x184a2f0c7c10bc9 0x1f2431045e58f9a)) (q (w 0x188637186468c27 0x19a2323c7d10cc1 0x1a7400c46618f8a 0x19a61288a368033) (w 0x17aa344c2d514f1 0x85c39c46918c16 0x22a234ec24d0e7a 0x1f427c46d783e6)))) (q (q (q (w 0x1c4601782008e1f 0x1c7e008800b01fd 0x1c3e27b870f0699 0x152a391c0d9078d) (w 0x11e443d47278956 0x1cbe298825c8e57 0x7f40fd80ab1481 0x2403d89f08e67)) (q (w 0x253643685c88f7b 0x1c9a51ac4f30479 0xb641ee4a3787fa 0x1c8e39184349483) (w 0x288253cc8d90601 0xd7c27f4a2186ba 0x30c0a94a8389f2 0x177447385a10ac6))) (q (q (w 0xf5414a828f05d2 0x183c17d849b0942 0x155444685ef131e 0xb5437d873f0e92) (w 0xa5414785d4950b 0x2a2603d834c950f 0x962545c04902b9 0x21642964a8d929a)) (q (w 0x15cc2fb485984b2 0x5400586fc951f 0xbcc2a54a918022 0x2a5628485489527) (w 0x280a54bc0510195 0xc9c1ed4a038366 0x2a6e15083869533 0x17b254ec34107b5)))))))) (q (q (q (q (q (q (q (w 0xf5254fc4e51272 0x183c31646918d22 0xb54149845b07aa 0x8841128a909543) (w 0x226434e4aa38e96 0x29437e469d8e76 0x2441b84aa58156 0xb4614782d0954f)) (q (w 0x14042724aa9852a 0x18c62ee86309557 0x190a556c5730c65 0x18bc23e46438bba) (w 0x263c2ff4aaf8b16 0xa4c21c836f0936 0xf6a558c32f05aa 0xb3c1ee4ab386b6))) (q (q (w 0x299e26a8a66956b 0x14ea55bc5130a89 0x153255cc2030a02 0x15e42664a47948e) (w 0x1f43de457984b2 0x194632883d48f7b 0x152255dc031070d 0xa541944abd87c2)) (q (w 0x1d2416a8a85108a 0x22342f8830b0df6 0x152a194c43d0e9e 0x12a424d443d87c2) (w 0x2a463a58a90950b 0xf5255fc4ab0a8d 0x28c2560c32705aa 0x8c14c4a3185aa)))) (q (q (q (w 0xc2c17e88450533 0x19f6185867c9587 0x10e4270847d0a4d 0x1904542868310ae) (w 0xcb42c685d90c5e 0x1a0433d82d51462 0x108c18383050e9e 0x10e424d447d916e)) (q (w 0x2a16251874f05aa 0x2b0c19a80230acd 0xc2c1ea884505fa 0x159e04e8380866b) (w 0x2b0e20184050515 0x1d2c3a086d90a96 0x2b1e1858428958b 0x2b2651883270acd))) (q (q (w 0x2232565c5750c89 0x12fc39f874908fa 0x28361b18a0c88fb 0xa62566c3630a91) (w 0x163417e82fb0bc6 0x226a2f1c3990842 0x38c070873d1086 0x10ac1ce86d90d6e)) (q (w 0x2b46193837e959f 0x21141ea8ad3851a 0x21b445b8ace95ab 0x1d54567c30b111a) (w 0xdfc03d835095af 0x2b243a74ad9870a 0xe24495839d0d6e 0x1d5423e8ac98eaa))))) (q (q (q (q (w 0x8f223ecad70ea2 0x33436c4adb83be 0x2b7e25b874c95bb 0x19ec3ab854b150a) (w 0x1d4423e83e10d02 0x22dc563447d95ae 0x2b5e3a88a85911a 0xbea570c09d0709)) (q (w 0x28ba14cc2fd0532 0x7c1804ac99592 0x1ada571c29506e6 0x2b963aa839d15ba) (w 0x2b3e3aa8acf0ea1 0x2b3a573c33d09ed 0x143c5734ae9896e 0x2bae282852695cf))) (q (q (w 0x1ada576c50510e1 0x39c39e820b01c2 0xbec186869315da 0x9dc3318aeb08aa) (w 0x126c573828b0556 0x12ac3a7843f05aa 0x1d243a587410946 0xf8c1f287530e7e)) (q (w 0x1a0c42b87570db2 0x22342f886810cf6 0x2b3c574854b0e9a 0x2b243ab83e10eaa) (w 0x2112567cae508fa 0xca21e7c36f079e 0x1cfc3a485dd0c46 0x17c41e7828f0526)))) (q (q (q (w 0xf94341888d11a6 0x2b7c3a8428f87c6 0x2b945678743051e 0xdba147c47d1592) (w 0xa4c34188d307a2 0x2b245678743051e 0x144427c428f95ca 0xf841ed87448653)) (q (w 0x1a0c469836f064e 0xb8417d43cf8526 0x7c2b9447d85ca 0xa3c1e7462385fe) (w 0xf9a1e7c92b0e86 0x17da1f3c5d90c22 0xdcc03783390c46 0xf3c56f433986de))) (q (q (w 0x176617782da879f 0x21d22fbc32709ed 0xf3c3a886118616 0x1cc19b43cf9256) (w 0xbea19bc4e709ca 0x2ad424d42d785ae 0x1d3c25b874d0872 0x19ec1f0854b0946)) (q (w 0xa3c3a287570d02 0x2b26185842a8c47 0x22dc3118acf8ea2 0x27643a94623911a) (w 0x1d141e783e10c46 0x2c454d4623851e 0x1d2455a85e29537 0xe541b683e10e7e)))))) (q (q (q (q (q (w 0x164a2f1c88d0be2 0x178c17082990bb6 0xe641b686fb0e92 0x188c44685f10842) (w 0xa3c3a283cf0eaa 0x131c17484a68bb7 0xa341c244a788ea 0xba4170849a8bc7)) (q (w 0x1d3c21c887b15bf 0x1d24340867b0bb6 0xe541cc86fb0e7e 0x27643a987550c46) (w 0xa3c3a283e1079e 0x176e1fb86d8879f 0x15d431946238eae 0x2ba614d837e95cb))) (q (q (w 0xf6a576c3cf145d 0x1cc5474aef91be 0x48427284e7066e 0x1ce422d84610a42) (w 0xe041bf80a3051a 0xe3c1c486fb0e7e 0x1ce1ce86b7072a 0x28c39c81b9129d)) (q (w 0x116c1468297070a 0xc9c27284ed0a42 0x1bec39f874900e6 0x10e41ce86b70712) (w 0x18a449c84b70e9a 0x24ac3a9874f0d06 0x1ce147875515da 0x1d5c03985db13b1)))) (q (q (q (w 0x2bb414787451256 0xa3e2bd888c80e7 0x1ce1e7807315ad 0xf7a1e7c3e107b5) (w 0x237c2a5457b859e 0x2b5e04180c0951f 0x2962576c1c10479 0x21aa451c51d1146)) (q (w 0x215c19c836f06a6 0x185430b89010bf2 0xce6149830b0846 0xa2a211c2a10709) (w 0x6cc0f54a59853a 0x14440e484f895e3 0x2bd62e4825895e7 0xdba57bc29306dd))) (q (q (w 0x25ac1a74af9864e 0x2bf6149837295f7 0x2bfe14082bb15b1 0x2c06140829b15b1) (w 0xf72581c32709d1 0x2c1e2a58b0585de 0x3c584c2db07b9 0x1d1a585c3db069e)) (q (w 0x1ce0398b0d94ae 0x21c2587c1cd03f5 0x15d43334b118c9e 0xfd41f8828a9627) (w 0xb5c2f388e6962b 0x179e14e838485af 0x97258bc63108fd 0xb3c4c54b19842e))))) (q (q (q (q (w 0x262e1ed83dd064e 0xc3434980cf0db1 0x210c25284ca9637 0x1d2406780d107ce) (w 0x211415786d90e7e 0x1d441aa83dd059e 0x76258ec745096e 0x2c7e10081ff03b6)) (q (w 0x21ea590c0ab0266 0x2c742154b23856e 0x17bc49488b70852 0x262a58ec555111a) (w 0x1a0c34089390cf6 0x2c6c58e874d0872 0x1d5c3a2874f0ea6 0x188e3a286230e8e))) (q (q (w 0x32c1c2805114f9 0xebc1d2828a94fb 0x2c7605884229637 0xee61e083b90515) (w 0x212a592c36913a1 0x2742425c36305e2 0x1392593c2810912 0x12bc2a54b298c9e)) (q (w 0x4f40fa8134895f 0x7d61c284710066 0x14e2595cab51089 0x14fa596c5150422) (w 0x2cc614d8b2f83ea 0x2742599c5150a91 0x54a4e8c281058a 0x13920a9c56d0b3e)))) (q (q (q (w 0x188a59ac6831272 0x72c100462394ae 0x2ce610d853e966f 0x18542144b3b890e) (w 0xbac1768a52967b 0x1adc048873885db 0x177c0618572967f 0xcbc15783349683)) (q (w 0x128c21e8a310cfa 0x1d441858845098e 0x1bec39f84530906 0x1d5c3a382d500e6) (w 0x17c4436864908e6 0x188c3a7888d0c1e 0x128c21e43358ea6 0x28c25a1c49b0df7))) (q (q (w 0xa4c3a18b4315a2 0x1d3421c845b051a 0x1a04314867b066a 0x1d3c16a87530d06) (w 0xcd623987570c46 0x211426382b1162d 0x128c25b87510616 0x114c28f873f0e92)) (q (w 0xf8c1f2843d0e93 0x1d3421c8b42962f 0x19242f8867b162e 0x1d4c436888d0d02) (w 0x1d1c311874f05aa 0x2b1258bc0730eae 0x2c0414582dd0e92 0x17c4197832d0e86))))))) (q (q (q (q (q (q (w 0x21b44468a310c92 0x1d043a983cd0e96 0x1d1c311874f05aa 0xcd429b8513162e) (w 0x21923a4c75700e6 0x140427381b3046e 0x19ec250814f0a6e 0x10e434186811272)) (q (w 0x1cc19a87490e9a 0x188c3a782d50ea6 0x12dc567433594ae 0x21b430a83350712) (w 0xd601a82a48e93 0x2bda3a4c7490e8d 0x109c3a34865865e 0xcd41c4886d0c2a))) (q (q (w 0xb5421c87571686 0x1d34340867b0e9e 0xcd63a986230e92 0xcd2311c68710c9) (w 0x29b427c433594ae 0x1d261a484fe8d0f 0x2b52536c40d0851 0xf62562c9010c12)) (q (w 0x29aa567c2f505de 0x2b3c58d4ad587e6 0x2be427b4acf8686 0x2bde3a6843f0526) (w 0x2be628681c909f5 0x1d1c33e8abf0ea1 0x1d5c03985090712 0x1cc2848abd066a)))) (q (q (q (w 0x1d0458d83350eae 0x1d4255fc0730e96 0xe243a3867d096e 0x1d5c0398509157a) (w 0x2afc3a18af7066a 0xe243a0888d0c02 0xcd43ab80730a12 0x2c6c5678ad4957f)) (q (w 0x128c53684c6959f 0x14dc239874714d2 0x2afc3a3830b0a12 0x29b60398757066a) (w 0x28c256ac4ad0a8d 0x1d043a7843f0bee 0x14dc53687510906 0x1d5c19a8abf0a12))) (q (q (w 0x12ac53545f780e6 0x2bde1a088df0516 0x13dc57b85f70e89 0x1d442418489087e) (w 0x14dc3a5874114da 0xcd455f87570a12 0x1d5c2848abd00e6 0x15c2039c073066a)) (q (w 0x295c039433580d6 0x10fe0a2848e80e7 0x116a2fbc389145d 0x144c4f44a6d8872) (w 0xd7c1454abf8502 0x122c2418136962f 0x2d1628384e49687 0x151a5a3c5130515))))) (q (q (q (q (w 0xe445534b498a2a 0x26ae4d5828a954f 0x2ade46f8ab70515 0xe1a5a5c40d0995) (w 0x140c43d4b4d864e 0x2d461408408969f 0x116a5a9c3f70a91 0x22dc2134b55851a)) (q (w 0xd1c054838096af 0xcf428584f696b3 0x2d761a3838096b7 0x90a5afc09b03f9) (w 0x17743324b6183a2 0x2d96206842a96c7 0xe3c2154b67898e 0x2dae1ad835096d3))) (q (q (w 0x10aa523c513148d 0x180432e466d8cda 0x2dbe28084e896db 0x12ca5b8c3e11531) (w 0x131412c4b73850a 0x215c2e4842b0a5a 0x2234341886d116e 0x2dd60b2823e898b)) (q (w 0x10342664b778966 0x2dee18c888f16f3 0x2b825bec32f06e1 0xcbc1b74ae1874e) (w 0x2e0644e823c96ff 0x2e0e1ea890706e9 0x14ea2a6c52f0a99 0x14bc2a34b858a2a)))) (q (q (q (w 0xa2c17a8546970f 0x1d2c3a082c70a5e 0x12ac5a34b8986c6 0x12242a58b478a92) (w 0x9725c5c74b0e82 0xda41454b8d9546 0x136c5c582f10a8e 0x2e3e3a58741058a)) (q (w 0x151a5c6c4ad1719 0x1cbe26784d70e5e 0x2a8c54885150a71 0x2e345c8c1a1034a) (w 0x15144258536971b 0x1d04425854a9727 0x1d0a5cac7570e96 0x1944145832f15fe))) (q (q (w 0x2e542a583e105e2 0x142428987530872 0x2e3426e8b930a02 0x1d3c16a872f1722) (w 0x1d443ab84b70e9a 0x15642ae873d0eaa 0x1d2c3a087470ac2 0x157c52a4b938e8a)) (q (w 0x14442a44b9580e6 0x29562ad8a54972f 0x18f25ccc5110a8d 0x29543aa4b9b8be2) (w 0x1cc52b8b92973b 0x2e565ca87509727 0x2e365c88b8d09b9 0x2e245c64b8b9716)))))) (q (q (q (q (q (w 0x1d542b0873d1716 0x1d5c2ae87510ab2 0x12ac559828a9713 0x2e24161884b0a96) (w 0x1d042ae87510eae 0x2e265c980730e96 0x1d2c3a08b07076d 0x1d1c5c9875707da)) (q (w 0x2e243a38b9d1712 0x1cbc5c64b8980e6 0x1cf43aa87510eae 0x1cbe2b085590aba) (w 0x1cbc3a38a1f0869 0x1cbe5c48b9300e6 0x152c2568aa30a7d 0x158439e85db171e))) (q (q (w 0x1cbc5c987571712 0x1d1c039855d0ea2 0x289250fcb950bb7 0x287c1de8aa38a26) (w 0x1d2c3a087570bb6 0x1d1a2edc72f1726 0x176c3aa855914aa 0x59c2a3407380e6)) (q (w 0x1cbe0f185468bb7 0x14e450fc3650a35 0xc645a5888e94ab 0xcc03d80fa9697) (w 0x2e3605680ca9717 0x167e2b6859f02a9 0x1dca5c7c3ad0709 0x27435c4b938416)))) (q (q (q (w 0x107c3b988e1073a 0xffc1fd828a972b 0x540088700973b 0xd8c5594b9f8ed2) (w 0x2e7e0058b9e9743 0x2e8e1b2835b09ed 0xd325d2c0970195 0xd8c3374ba786b6)) (q (w 0x2a261ad8a888cdf 0x27225d4c5f91285 0x33436d4bab861a 0xa4c53c8864975b) (w 0x2ebe589850494f3 0xf225d8c90305f9 0x2baa1e2c3c50502 0x1da45cf43c996c6))) (q (q (w 0x64423a885895d7 0x2d8e0b3854a90b3 0x2e7e0e4850d09f1 0xf7a5d9c2d3093d) (w 0x151c3b186690d0a 0x1dd417e82cf05aa 0x2404251876d00a6 0xc640c986151696)) (q (w 0x1a5406f8765111e 0x2ed6125875b01b6 0x10e427681b30cd1 0xf7c04283270ee2) (w 0xb3c16a87610ec6 0x195417f82fd0526 0x14c21586151202 0x12dc3b6876b061a))))) (q (q (q (q (w 0x1d9434a8bb50ede 0x92c3ad80df01b6 0x23941d986c68cd3 0x2c9429b4bb5840a) (w 0x2ede31384e4964b 0x75a5dcc5010a79 0x24fc0f64bbb83be 0x14fc280820309ca)) (q (w 0x18ac230493f8a6e 0x139a5dec1ed0c57 0x16b40bb46278c4e 0x2f061fb86e8977f) (w 0xf6a5e1c2eb0645 0x259a5e2c28b06c6 0x29c0654aef95de 0x2f260fb8242978f))) (q (q (w 0x3fa5e5cb6b0709 0x77c0e94bcd80f2 0x3ba5e7c4ff09ee 0xa9a5e8c21d04b6) (w 0xe1c1c08bd3857a 0x264c5ebc34517ab 0x12ec02e805f0192 0x277a5ecc8cd1296)) (q (w 0x4f429f897710a2 0x4e62a981190272 0x140432688570a51 0x25dc4288547099a) (w 0x65c29f84b312ca 0x1044351830f04b6 0x12ec2a780d101b6 0x19360c684b91006)))) (q (q (q (w 0x6cc27f89731009 0x17242d9897383d6 0x19344dc820504b2 0x13409c818b031a) (w 0xa0415f83df07b6 0xa9c1be837b04fe 0x19e42a9854f051a 0x200c25d89a70f6e)) (q (w 0x27436380870972 0x264c06580af12c6 0x23345ec894b178e 0x13340c6818a8273) (w 0x36c351830f0232 0x81429f879b08e6 0x7bc0f582031352 0x13b44a985b50c96))) (q (q (w 0x200c2a9854f12ea 0x27436380870972 0x2f6406580af12c6 0x269c50b8439119a) (w 0x9743cd464b8976 0x16f40f58203040a 0x1e040db84ed0cbe 0x10e4325817d02b6)) (q (w 0x20fc1bf8961064e 0x285c25d89a70aa6 0x258c04e86c7010e 0x2f1c4c980cb015e) (w 0x4e44668bd91296 0x19d42de89728273 0x2c6c4b289771362 0xde41ef89c1009a))))))))) (q (q (q (q (q (q (q (q (w 0x2bc4b181390712 0x154c4c980cb010e 0x269c3db86790ffa 0x2f1c25c88030976) (w 0x4e6466894b17b2 0x13fa325c34309fd 0x19361a184f703be 0xd0c32681d309fd)) (q (w 0x2f645c681388c9b 0x17c5c64139919a 0x25ce4e082da8ceb 0x4e24bac9c11789) (w 0x4c40ff4139882e 0x10e431581ee92ef 0x26c60a881728c57 0x1d924efc1511001))) (q (q (w 0x277c3c04b8d976a 0x2ed621b84a093bf 0x1ad25e2c565093d 0x7f25e3c6c3014e) (w 0x4dc086813d03b2 0x47c4a74bd9963e 0x151c17a8408823f 0x249440e4bdb8a92)) (q (w 0x2f7e4a984e897bb 0x5ca5f0c5b5036e 0x113c2a34be38b5a 0x2f9e0db81e897cb) (w 0x151a5f4c0d10ddd 0x64453f4beb83be 0x99c221894e94ff 0x2fbe0d0825c97db)))) (q (q (q (w 0xe125f8c4170ff9 0x1ba25f9c2c7057e 0x2fde3518bf5819e 0x20fa5fcc05302f1) (w 0x14ac14583890536 0x6cc27d850106d2 0x153c4b289a903d6 0x21c5f889830aa6)) (q (w 0x27041ed80af12c6 0x14f25fdc0cb1296 0xa2c1b484fb1152 0x2c6c41f84650536) (w 0x18e42de885717f6 0x10dc33b84a10c7e 0x2bc5f889830c9a 0x8c416789c107b6))) (q (q (w 0x285c09c8a1902a2 0x252c06580a707be 0x2ff620b86c697f7 0xdfc4a5829b15dd) (w 0x2ffe4c18bf11636 0x2ffc4d3811d0c55 0x154c58d837f051a 0x2fc409c8a191306)) (q (w 0x258c4b081b7010e 0x252a315c0cb015e 0x2bbe5f8898315de 0x14045ffc54712cd) (w 0xa6c1bf83890a56 0x128c21c89a715de 0x263c335849f0942 0x26a40f585b90b66))))) (q (q (q (q (w 0x25840db862b12ca 0x154c2a7815117f6 0x258c04381391432 0x285c16789c1015e) (w 0x26844a580cb07be 0x264c4a583df009a 0x18ae06580a7015a 0x268625b84b317fd)) (q (w 0x15f62a9811d0af9 0x12dc13f853b0925 0x15f44d384711342 0x77c09a8a170882) (w 0x75c086811103b6 0x4e450c89830366 0x2b40578963010e 0xdf41bc8327014e))) (q (q (w 0x18ac1a189610196 0x2cba09ac23d1296 0x152c4b349a1890a 0x16e44c7849f0946) (w 0x269c4d089a903d6 0x285c22081510afa 0xf7416782d90516 0x4e450c89830aa6)) (q (w 0x2b44c9808717e2 0xdf41bc8327014e 0x4d44cf81b70676 0x252c315834312c2) (w 0x268606580af12c6 0x269a577c165009d 0x285c259857d096e 0x259c1f981391432)))) (q (q (q (w 0x267c0db8327010e 0x25840578963026a 0x26841eb8aef0686 0x2b44c9894b0c56) (w 0x14042a380cb014e 0x16d44a984e912ce 0x154c04389a903d6 0x4d44cf81b7064e)) (q (w 0x258406580af12c6 0x15f64a5862b0686 0x24e40f58ab909d1 0x269a4d4c5530aee) (w 0x80c08e853f090a 0x28642a981eb03de 0x29fc3794ab98272 0x2bbc00882211372))) (q (q (w 0x289c29b85470912 0x254c27485010a76 0xfdc46f8ab90b6a 0x15f44d485cb12ce) (w 0x267c0db89a107ae 0xde41a18961026a 0x154c2a7862b064e 0x4e450c89831296)) (q (w 0x2bc4b1808717e2 0x2ff405380ad1326 0x200a09ac0cb013a 0x24dc27643d7882e) (w 0x169433d89530942 0x2f4a2bec43912d2 0x18ae1c383810062 0x24de5ec802f163d)))))) (q (q (q (q (q (w 0x15f22f1c3890bc5 0x258c0db8a1702a2 0x2864028899f126e 0x25841a289a70272) (w 0x4d4064862b0686 0xfcc393457d9296 0x8fa4b4c94b12c7 0xc44c989838092)) (q (w 0x2fc44798b1b070a 0x4d4064862b068a 0x12f24d0c57d1296 0x259c09c89a112d2) (w 0x57434288aa92d3 0x25a411f823d0092 0x4e431589670afa 0x5822bec1350192))) (q (q (w 0x105c35149698092 0xe0414d89749343 0x15f24d3c8f3070e 0x6ec5f649a9896e) (w 0x151c28084e909ca 0x128c01d823f133e 0x10b426580630e36 0x254c2c288b70c92)) (q (w 0x5e42d285ab10c2 0xebc08c8bfd12ca 0xa6c1c2847115c2 0x153c46f83f317e6) (w 0x1245f880510aa6 0x258409c8a190326 0xf5c02b89a1061e 0xc9c1ee83e11352)))) (q (q (q (w 0x2142be844107be 0x324479894b0096 0x2c1a01dc967026a 0x11c45f9828b11be) (w 0xc401788f30882 0xcec1a2899312ce 0x15f401d89a70686 0x4d4064894b17e2)) (q (w 0x4d603d80ca8077 0x22ca09cc3f707b9 0xf721ebc0ab014a 0x10b61ef834f06ba) (w 0x15f6003800f0165 0x127a2c2c3d70195 0x344374494b933a 0x7ec0558bcc92c3))) (q (q (w 0x4743ff496583fe 0xee01d88cc92cf 0x1b9a466c11902e5 0x264e20c803b01a6) (w 0x1b9a4cfc0df0075 0x5a400849a18802 0x285e21c84e69353 0x133250cc29305fd)) (q (w 0x295c01d4ab9861e 0x23d43ad4aef80e6 0xc2c5b3486390c6 0x259c3b248f58aba) (w 0xc2c5d8842a92cf 0x268c5c44b2f8aba 0x2d9e0c887aa9347 0x27f25c4c30b05f9))))) (q (q (q (q (w 0x2c2f249fd8aba 0x2a5d8c8190022 0x1c7a5e9c199032e 0x1c125f8c199032e) (w 0x2fee3c280110016 0x2ff607e80ff0485 0x8fa5fdc01517f5 0x56411f4bff82c6)) (q (w 0x151c1b485189803 0x543844c038a96 0x30163cf800b0022 0x1c22603c1f10471) (w 0x159a604c05d00be 0x33436f4c0b817e 0x303e1c78796981b 0x1e5a448c8910eed))) (q (q (w 0x2e02608c7a10526 0x218c3ca805f00ba 0x304e3ad824d0eee 0xf7a60ac35d0699) (w 0x269428c497392e6 0xbd425c84b2934b 0x22ac2a4854702ba 0x306606b8c0c982f)) (q (w 0xbfc14984bb0f0d 0xe3c21586151202 0x1e042b3830d0efa 0x36405f80510d2e) (w 0x154c2a880cb01aa 0x2264123821d0f1e 0x8040e5807d1832 0x8f406686dc9837)))) (q (q (q (w 0x30641238c1b03e2 0x307602f80ca9837 0xa4c60fc4bb0bc1 0x10ac30a890105fe) (w 0x22cc38e830d071e 0x191c00c88ef01b2 0x14402f805d00b6 0x8742a985510196)) (q (w 0x92c56e4c1b9836 0x9245d68c1b1832 0x62a5d6c0b91832 0x145a60cc143027a) (w 0xeac1174517934a 0x154456449a581de 0x64c5a54ac98aa6 0x18260dc5530aa2))) (q (q (w 0x13e2610c62b0262 0xe743594c238cf2 0xe743624c258dee 0x22644484c278fee) (w 0x30a6187863a9123 0x2412615cbf30921 0x24162a98551061a 0x1600285890189)) (q (w 0x802062c0d10d19 0x12ec315807d0312 0x174477889f015e 0x1b622c4c0af113e) (w 0x34436e8c2d849e 0x8022c4c5891122 0x2244117812f03b6 0x34436e4c2f975a))))))) (q (q (q (q (q (q (w 0x16240578c2f1863 0x17c0af818a9867 0x84c0a1813d1122 0x30b20afc0070216) (w 0x30bc61980d1183a 0x57e2c480af02be 0x1d343a38c290ea1 0x30b63aa86b70d26)) (q (w 0x30be1c0853309ed 0x57c10b8c1d1121 0x1d6a0afc0af0b12 0x162644a8777049a) (w 0x34436e824d0db5 0x1b6a44ac15f0b12 0x240417e4c3381a2 0x30de25d8bd4986b))) (q (q (w 0xbf261cc2d505f5 0xd1c5ea4c3b85aa 0x1fe03f8380987b 0x19d407e834512e5) (w 0x32a61fc15b1282 0x3f4620c0a7030e 0x310e44a815b0cea 0x31163d182490ed9)) (q (w 0x310a623c0af11dd 0x4bc1004c438dc6 0x884112800a9893 0x32c05388f69897) (w 0x34433a8187113e 0x23de44a815b1886 0x17c60482491169 0x23dc11f48b582d6)))) (q (q (q (w 0x1f411c48f7912a 0x30141258a909887 0x15c02c88ee989b 0x8fc44a4c4f815e) (w 0x12401888ee98a3 0x2bc1c3889f18a7 0x32c0678c2098ab 0x3c0e58b3700fe)) (q (w 0x1fe0578c550012 0x23dc4318c5112d6 0x31a610cbad112a 0x26941d78113162a) (w 0x2c565d6822f189a 0x20458a810b02b9 0x2814100835103b6 0x23bc1c2802f06b6))) (q (q (w 0x32c0248c4f18a6 0x314403f80af11e6 0x2eb444a88f710c6 0x94436c407f9842) (w 0x1dd2610c6db162b 0x3082626c75704a2 0x314603f88f7042e 0x1b6a629c0310195)) (q (w 0x75c11e4c5584a2 0x316603080ca98af 0x2b46294c5b979a 0x317623884bc98a7) (w 0x314603f80d118a1 0x1a462a986910601 0x24bc0578c0111dd 0x317e6288895175a))))) (q (q (q (q (w 0xd0c62bc94718ad 0x1d14128876298c3 0x8fc02680fc98c7 0x42632c94107be) (w 0x1fb46318213041e 0x227c6304c678e32 0x8fc63280fd0092 0x23dc44a8c671282)) (q (w 0x168c1a84c6180fe 0x227c1e580490702 0x23bc00882830512 0x37c0578213041e) (w 0x9445ca86688b47 0x315662a87568cd3 0x319637e82510e01 0x319e3a382510ec9))) (q (q (w 0x1b642a985510cd1 0x319c11f80490196 0x31841e685a318ca 0x23dc44a8bad18be) (w 0x1fc06f80d118a2 0x168c33f8c208b47 0x1fc06888f7112a 0x19a606886f88b47)) (q (w 0x1a142a4407f80fe 0xe1c3428c169843 0x1fc11f8c53047a 0x22542d18007015a) (w 0x134c2a3407f98a2 0x314625b86768b47 0x317e3b782510ea1 0x2c522fec5fd16f9)))) (q (q (q (w 0x1daa58ac86301a2 0x2c546194c618872 0x14c34a4b1590c6 0x1a4c128869498cb) (w 0x151c17a84b298d3 0xa4c4824c6b8a92 0x1e84124876a98db 0x1b6c12486de98df)) (q (w 0x1a54124869898e3 0x9fc140840e98e7 0x31d60f18c6a881f 0xbc446188df0811) (w 0x50263bc3691586 0x31e629c853b058e 0xd9414081410a7d 0xf263dcc790a36))) (q (q (w 0x164a00ec2b9003a 0x76031801d0b02 0xf60c884750991 0xae61b788d905f5) (w 0x152a2c0c48909b9 0x124246cc54718ee 0x972248c4dd096e 0xef421a4c77844a)) (q (w 0x31fe269854a98fb 0xa2a640c1c90479 0x2edc22d4c838642 0x2b6400482a6976f) (w 0xb1c2494c8586a2 0x1272249c5350292 0x1214145453582a2 0x20242ac883c990f)))))) (q (q (q (q (q (w 0x286e50d88089913 0x2a32645c21703f5 0x1552646c561040a 0x2e0a43fc43910fe) (w 0x24ac3a34b83865e 0x1e3c1c986ba9257 0x324606f8764991f 0x324e3b983930d71)) (q (w 0x1dd264ac3ed0ee9 0x6640cb8aeb0a2a 0x1d8444a853b04ba 0xe2406f87650722) (w 0x93c39c82470eb6 0x324239cc24d0462 0x1ae439c8773073a 0x1ce612682470eb6))) (q (q (w 0x225635a83930c8d 0xe2648c2170a7d 0xe602f80ab025e 0x325e1c783930d8d) (w 0x325c3688391100d 0x1f641ce86c29933 0x327603e81d89937 0xc9264fc1df09e6)) (q (w 0x1a22650c281050a 0x10e42a9832f153e 0x1e5c1c889b69947 0x227a652c2470d7a) (w 0xe040fe807d1812 0xe2465280af02be 0x57e39c82470462 0x329664c8c9b0fcd)))) (q (q (q (w 0x77c0fd4ca7842e 0xe0464f81fc9953 0x32b647788b29957 0x2932657c18104b9) (w 0x1172658c37f057e 0x1b2a659c65b10fa 0x201265ac8010722 0x329a65bc6cf0722)) (q (w 0x1f447748f791ee 0x19d41c081fd00ba 0x972653c0af113e 0x32e606581ff02fe) (w 0x6640cb811717e1 0x97265dc1df04ba 0x32bc0fd4cbd832e 0x249465c80a51976))) (q (q (w 0x23dc6538ca51502 0xe2439c815f01be 0x7ec03c81d882bf 0x1440c548f783fe) (w 0x2a040578caa995f 0xe443aa87430d3a 0x1adc06f8747073a 0xe2439c815f1122)) (q (w 0x22420afc24f0462 0x2b843cb469d81ae 0xb0429f87a9071e 0x4bc021827f0596) (w 0x1e7c1c481ff0252 0x1ea2021c09b0f2a 0xdac2b3853b181e 0x10c060808306c2))))) (q (q (q (q (w 0x7f41c480d5019a 0x2eb42c4879b0136 0x91c118869d01ae 0x10e0af80d902be) (w 0xcbc5be8b6d09d9 0x4400a86608107 0x89411088111896 0xdfc15f853e82bf)) (q (w 0xd8605289268583 0x2f3234ec2931475 0x1ce611e823f02b6 0x249e0d281a115d5) (w 0x1b6a607c30b0edd 0xc846324c4b87ee 0x110613784408643 0x2e2a33cc26f0cf1))) (q (q (w 0xde45444b8b84da 0x12d622784b49513 0xf5a0a0c44d0281 0x325c64d43d7815e) (w 0x1c7e00a871e98cb 0x218a5bec41916f9 0x2c462448b5916a 0x1a2620d86889893)) (q (w 0x219257fc2c315fd 0xa0c59348658836 0x2e3612a8b8c964f 0x161247ac41711e9) (w 0x3e45f64585913e 0x2b1e2ae8ac697db 0xb0201ec5570079 0x3444942c1875e)))) (q (q (q (w 0x29c64918a709127 0x2c8255fc289157d 0x9b457b4b218012 0x188e20d862295ef) (w 0x31e253fc24914fd 0x155c4404c79924a 0x2b8e20e8ae29103 0x2d2a33ec55d0cf9)) (q (w 0x3cc08f4b4b8aba 0x1cae222872a823f 0xae2616c03b1859 0x156433642b9883a) (w 0x32361248c8c8cdb 0x25d24d2c0bf1349 0x92c42c49759282 0x325e2b08a2e90b3))) (q (q (w 0x2a824e3c8f3138d 0x45c38f4aa1883a 0x219e2ae88668e3f 0x2dfa553c415154d) (w 0x105c5c44b7f8832 0x2b1e20b8ac69713 0x29fa597c417165d 0x105c33e4a7f8abe)) (q (w 0x28c620d8a308cfb 0x29e25c8c19d1721 0x10645c14a79883a 0x2ac620e8ab09707) (w 0x129a42cc55f10b1 0x59425944a78aae 0xc3402982fe9937 0x972655c4150526)))))))) (q (q (q (q (q (q (q (w 0x1e145fd4cb9925e 0x2a0c28e84f897f7 0x2aee0168aba8a3b 0xf7265fc12f163d) (w 0x1444b64cc187da 0x15444828a3b12db 0x331621c845c9987 0x9341188c330b11)) (q (w 0x162606886d8849b 0x1ac2663c20f04b9 0xc343464cc9861a 0x4c00b87089997) (w 0x333e149845e999b 0x29e2516c0a51459 0x1444b9879905aa 0x2242668c7a30196))) (q (q (w 0x33561188cd38972 0x7f4477807d17a9 0x83c5484cd780fe 0x2409b4cd98426) (w 0x162466a4cdb83b2 0x3376149882899ab 0x335612784b919a9 0x31e266fc2a70709)) (q (w 0x73c1004ce18262 0x2940654ce3814a 0x330e1498cc299cb 0x10ac564830d0d55) (w 0xf0a673c5530aa2 0x43405788f71746 0x19e4670848f03fe 0x33a629c82c70976)))) (q (q (q (w 0x1e9a675cb190499 0x33840ff4cd199a2 0x33b60c480ca99c3 0x1740e7807d19a1) (w 0x1e5c0658cd19812 0x10c0ff820100fe 0x224425d87a1049a 0x33b41238ceb0462)) (q (w 0x33be67582311122 0xc3c678c0dd0d31 0x29ec17d8cf38f36 0x22b267ac2930aa6) (w 0x1e641ee83e1084e 0x91c02185530aa2 0x185467a82cf05aa 0xdcc2ff85f90bde))) (q (q (w 0x21c05787970526 0x12ec3d087a319de 0x154c67587a51122 0x93412380430462) (w 0x33cc26348ad99aa 0x116c21c84950672 0xdbc2ff892910fa 0xf7c1ee832707c2)) (q (w 0x1c1c02185530aa2 0x1e8414984750f26 0xb543cc82cf0976 0x91c11888910f46) (w 0x33d219cc2470f52 0x21c1b985ff0bde 0x1e8414980430aa6 0x91c11888910976))))) (q (q (q (q (w 0x624668820099d7 0x10c19c8ceb0196 0x224425d87a1049a 0x7fa19cc2470462) (w 0x1e5c03f80af19da 0x8c4448824d0672 0x91c3d28339848e 0x2242668c8ad19aa)) (q (w 0x29407e4ced8976 0xdbc270845a99df 0x215c469862910d6 0xc3c14982ff0bda) (w 0x1a8c40388050fb2 0x144021855310a2 0x1f9c63686ae89c3 0x339c30b885712fa))) (q (q (w 0x10c2a880df09c2 0x14466888ad19aa 0x138666880d10dde 0x10c0578cc30fc5) (w 0x1bca2f6c30d049a 0x33546688c6d81a2 0x11d45d483729987 0x2ea62a985510526)) (q (w 0x2ac1eb86470bc2 0x339e1268043010e 0x191c38e8c290031 0x21da679c5e10d6a) (w 0xa4c17d84c7092a 0x1a8c40087d9061e 0x240449488b71592 0x14b433586710ce6)))) (q (q (q (w 0x19c62a9855108ea 0x22b42a98c1d19e5 0x35c06f8cc30976 0x19ce668820301b6) (w 0x19cc0e784e10195 0x80c06d8cc30402 0x334403f84bb049a 0x13840528ce689c3)) (q (w 0x12ec456824d0406 0x1386668825d1986 0xc2c339c5510d39 0xc2c33987e68d3b) (w 0x19c440348778ce2 0x21c377863710ee 0x138402e80cb113e 0x330c06f80d101b6))) (q (q (w 0x3344456824d0086 0x28b400a44e18976 0x20a423a883c8ce3 0x28b618786a290ef) (w 0x2b2666880db01be 0x34456483190d19 0x33543798cd101b6 0x227a564ccd101a2)) (q (w 0x2bc66b8cd580ba 0xa4c3728131025e 0x10ac30a8625123a 0x330c37b86ef0dd2) (w 0x154406f80d11592 0x334445680430aa6 0x93427081310232 0x13842c48cd089c3)))))) (q (q (q (q (q (w 0x2b9423f44e1849e 0x91c2c4873c88ff 0x24dc44f424f849e 0x3ea312c0af0b13) (w 0x1b7a456c965025e 0x1a641238ac9819e 0x66c0624ae5848e 0xc64572824f09c2)) (q (w 0x1a8c06f8698818b 0x2b960628247061e 0x2b940cd80dd0f35 0x31412784e1048e) (w 0x14e40ef81fc818b 0x208423a882e95cb 0x4400a85e09987 0x2f4e0cc819717a6))) (q (q (w 0x24b2668c0d10ded 0x13840c680430aa2 0x83c5e9492d818a 0x191a5e9c80d0f42) (w 0x20740058011002a 0x65c107821719af 0x29a43d54ce78286 0x1c2409780ab163e)) (q (w 0x13840b3824d0462 0x33aa679c247049e 0x32c027c04f059e 0x33cc123807f0f2e) (w 0x30140b1824f1812 0x91c0a1824d0422 0x60c0654ceb89c2 0x339c3d48ceb014a)))) (q (q (q (w 0x93c270824d048e 0x339e25d87a08307 0x259407d817f19c9 0x344564ccd999a) (w 0x13a666cccd0012 0x1e5c06584e102fa 0x93c02e824d113e 0x9341238ccd048e)) (q (w 0x13e0c1824f09c2 0x7ec65d8ce91501 0x3c25f82310302 0x37c12680cb0136) (w 0x13c127805d17ba 0x209a65dc18309c2 0x1f9c40384bb0ce6 0x32c04380df1976))) (q (q (w 0x934021805d113e 0x32ee02780c5049e 0x19c4456800d0c8d 0x3443104ccd903a) (w 0x249433888ad001a 0x6640c18cbb199a 0x1384127804f032e 0xf5c479404f849a)) (q (w 0x1f620c1c00d1166 0x2f4a338c7eb16fa 0x80c49684750976 0x93c027824d048e) (w 0x5fc065492d89c2 0x93c126892d03fe 0x147c19c417f89c2 0x2bf43ec4339809e))))) (q (q (q (q (w 0x154406f842b0ffe 0x17e445b84bb0aa6 0x154426686490ca6 0x93c270818d0086) (w 0x5fc0578087018a 0x2fa2021c339049a 0x11d412783390976 0x1282021c04f0086)) (q (w 0x162c2cc404f85aa 0x7f20bfc123018b 0x37c401433980fe 0x1aac25d88230bda) (w 0x138412387a50336 0x17b612784b90086 0x1e942f6825b03fd 0x93412384b90302))) (q (q (w 0x10e021824f09c2 0x112123c35f0701 0x68458c40458596 0x93e1f6854a849b) (w 0x7f2270c1a5132d 0x12b42a545ed8146 0x12b428b8ad48ca7 0x24b60b2823a8a2f)) (q (w 0x11c25e9c3ff1389 0x5a25f4c28d08e6 0x301c0c544b18962 0x4400a81008317) (w 0x1c7a603c44b0016 0x5407d4cbb8382 0x33a618786ac999b 0x894675c19904b9)))) (q (q (q (w 0x324e649876099e7 0x13da67bc4750a51 0x32ec11e4cf98686 0x2c3c01981fc99f7) (w 0x32ec0fe4cfd839a 0x8e2019c0330256 0x44463a4cff8396 0x23cc15e89ba98eb)) (q (w 0x2df24ddc381070e 0x2dcc28c4d018726 0x21a25b9cc6b1806 0x154c2a8839d0632) (w 0xbc01681fe9a07 0xb14161853e9a0b 0x7340e0851a9a0f 0x189e313845c8a37))) (q (q (w 0x34265b981671805 0x117452f802902fd 0x342e1978aa08053 0x32ea686c0a903f9) (w 0x343e0fe81ff025a 0x29562458a551921 0x287e29c8a1f0a7d 0x7aa688c225090e)) (q (w 0x8ac29d4d13836e 0xdb40568bc69a2b 0x29405586b4978f 0x34664b584fa9a2f) (w 0x54008800b0cc1 0x2c07e4d1b9022 0x5840b44d1d802a 0x1cc021873a82c3))))))) (q (q (q (q (q (q (w 0x342e21c8d0a8e77 0x10c0a88bc5112d 0x249e0fd8926978b 0x195e273865702e5) (w 0x94430f85ad112d 0x90449384250e0a 0x1c7407d8053061a 0x2c68d80fd0032)) (q (w 0x1c7c08b80150022 0x10bc28a83890076 0x14e45c8853f07c2 0x135c269854b17ba) (w 0x9740c681a90342 0x14e2382c51f12ba 0xb543f549278a12 0x10c12887589723))) (q (q (w 0x348629885469a3f 0x152c12d843109b9 0x31f2690c7051a42 0x348e29b85130a86) (w 0x45c22784ab076e 0x8841128d21095a 0x12244374d258e0a 0x12b408b8d250a62)) (q (w 0x8941108d21089e 0x26440f4486f8e0a 0x2a424c8c11d0a6a 0x8842568d218972) (w 0x2642692c705044a 0x26460db82510872 0x17844c8824117f5 0x179407e8d25096e)))) (q (q (q (w 0x540058d1b11fa 0x301c08b80110e3e 0x113c25184ad15d6 0x89410b82210406) (w 0xd4c3184d1b8e0a 0x139c158848105c6 0x117423084a109da 0x21f421c81511322)) (q (w 0x16d44a985b9131e 0x94408e81b703d2 0x9045fd815f0c63 0x97c2f088fd1762) (w 0x12fc07f80fd0b8e 0x85c57582030a3e 0x8841128117180e 0x2324005415f8e0a))) (q (q (w 0x1c14112822102be 0x2324008415f9a36 0x8841128d1b02be 0x232400a415f8e0a) (w 0x8941108d1b02be 0x88469084b70e0a 0x2b520afc705044a 0x2c54039425f8a62)) (q (w 0xec38282170972 0x34420445c790de 0x1374178851310de 0x68438285470a62) (w 0x25ca464cd1b02be 0x8f462b899180fa 0x85c464823f02b2 0x346c0af8a690e0a))))) (q (q (q (q (w 0x10e40db87889193 0x5ea575c93f09d2 0x1e34356815100a6 0x23144a98aeb105a) (w 0x4740f685b90b6a 0x20945f08d128b6b 0x190a2dac5b50f0e 0x109416984a9072e)) (q (w 0x263c45b82fd093a 0x139432d865d0bde 0xc843b286b90872 0x1dc43ae87670ed6) (w 0x21c19385b50eda 0x25a402680cb07be 0xec25f8169029e 0xc0c25b8d1f02d6))) (q (q (w 0x10240b082ab09ba 0x5ac06d80d10646 0x68426e82f107c2 0x140429885330a26) (w 0x89c10b82030a8e 0x57c534886f0e0a 0x57e46485c71a36 0xb4e3ac81510ed9)) (q (w 0x57e68d815f0a95 0x1aec2ac839d145d 0x1882190c03b0f02 0x16d600880150016) (w 0x4400a800b0e39 0x190e2ac88748b8f 0x1db232ec04317cd 0x1bb446147059876)))) (q (q (q (w 0x1ff42e3486f8802 0x232600a8bb08b8f 0x22ee0bb88bb05f9 0x16424b4c0eb0db9) (w 0x4744134aeb97c6 0x26ec1ed4b158ee6 0x20fa5d8c3431382 0xe025f0c2bb0586)) (q (w 0x14045014be3979a 0x18a429488a108ba 0x7ba501c8570aee 0x2d4c3724be7836a) (w 0x14da5a9c7e90fae 0x26a261dc451089a 0xb5441049a98092 0x346e17f82fd0526))) (q (q (w 0x34864d788430f49 0x34962af855b1069 0x29c2546c2071519 0x349e137826d04fa) (w 0x2eba4e5c1111395 0x2ebe2968529072a 0x23da1ccc3991479 0x840934a3d89be)) (q (w 0x492093c17302ee 0x56c11d4025804a 0x15b42cb8126824b 0xa623a8028824f) (w 0x2282184c30904ed 0x19ac5d745979292 0x34a64c7849c975f 0x272a5afcbad16bd)))))) (q (q (q (q (q (w 0x120c29c4d2b975a 0x34be06986e49a5b 0xd32698c1951571 0x10a2699c4ff1506) (w 0x24a445b84cb0df6 0xeda69ac5cd0b9e 0xd4c2834d378956 0x8a424585409a73)) (q (w 0x10e425d87de8453 0x34ee03a80c68a83 0x1f62581c5011605 0x21c269ec56101a6) (w 0x1f9c069803b194a 0x10c2a485010a12 0x253a69fc7e90efa 0xec5248089011a))) (q (q (w 0x1c4c3ed87ad01a6 0x1f940db82050086 0x33436182051a7e 0x1df43cb8d3d0ec2) (w 0x2a143f1408d8dca 0x100401d87d90972 0xf843f4877d0086 0x1b9269ec6e5011a)) (q (w 0x34f42b087d90802 0x23604687970fd2 0x23269ec5430a6d 0x155c67b408d9336) (w 0x118415884809a7f 0x34e427642b188ba 0x199c21d8d3989ce 0x10ee2b685750b8a)))) (q (q (q (w 0x8cc0bd801f13ed 0x1f6c3d688a103da 0x27da2e2c0430e26 0x27de38987db0f5a) (w 0x164c4fb83351491 0x16b42de85c50236 0x236c2b080430b22 0xec3ec87970fce)) (q (w 0x1df43b0808d0e86 0xcd63d687db0e26 0x100c1fb86770e1d 0x17162298509152a) (w 0x197412b823502e5 0x16b42de85c50fca 0xec021811d0b22 0x8d637287d90ac2))) (q (q (w 0x1f8429a8b570c79 0x1c3c29b84370712 0x100c56183f7090a 0x29a454a84a307c2) (w 0xec3d787dd0a12 0x17163ef87d90ac2 0x7a412b89b10875 0x2d4a31ec1b70086)) (q (w 0x15c4061807116de 0x16f431e811b0b26 0x1a042c889530b5a 0x8d42e287e5036e) (w 0x10c38987db0f5a 0x1b943ec85610076 0x1df43cb83350a3e 0x1fa404687430ec2))))) (q (q (q (q (w 0xa1451089aa811b 0x1f40e942358502 0x34bc4cd808c866b 0xedc1fe8a94811b) (w 0x18f622084708b8b 0x1c56108821b0e29 0xe7e2c68607073d 0x31ea2c6c31d1905)) (q (w 0x13b2303cc7903be 0x15845d747618872 0x26c6436889a91b7 0x236c31484390051) (w 0x1f7c23a886d0d06 0x79402187130fb6 0x1df43f38561011a 0x236e1f08a2e8053))) (q (q (w 0x22c449382c7087d 0x2a541638ac2887f 0x14ea4fbc8b1124e 0x2cb428a848f058e) (w 0x44428a8c6a96a7 0xca60e28328975f 0x14a429683570a09 0x141656584a886af)) (q (w 0x14a629a84a105c6 0x1c52565c2e30951 0x1f7428489f715aa 0x19ec29447158f5e) (w 0x1c543f284390d02 0x10c38987db0dca 0x1df40a884bf011a 0x6ec3338d388a53)))) (q (q (q (w 0x23140b9811f0aea 0x10e4340855512a6 0x1c4c3ed87ad0fca 0x1c3a08fc1510086) (w 0x142411a8a9507ee 0x19dc372811f0377 0x147c3d787dd0fbe 0x47e3f087e30322)) (q (w 0x128211ac5610b51 0x1c5621c86810cf6 0xc2c43682571135 0x12e425d87e30052) (w 0x1df42b080430e86 0x38434f40298fce 0x225c10580530d86 0x320e3be804304b2))) (q (q (w 0x320c0c780cf0d3d 0x21b42aa85c9118a 0x1f642b0803b0086 0xa43be86e50fce) (w 0xa601d87d90fc2 0x6ee3d787dd0375 0x15d425188670bbd 0xf841aa8adf0a96)) (q (w 0xa3c43a86490cf6 0x1f9443685410d02 0x10c38987db0f5a 0x15063ef877d0ac2) (w 0xc2c2a081bb0dc9 0x12e433c84bb0fc6 0xa401d87d90fc2 0x47a0ddc7970fd2)))))))))) (q (q (q (q (w 0x1f843be87df0a52 0x14a646688f6823f 0x6442a48515046a 0x2cb42d68528846b) (w 0x2b0c56384850c3e 0x1b944fb823507c2 0xc2c69a85c30406 0x47c25b87e30322)) (q (w 0xa40dd874302a2 0x10c3d787dd0fc2 0x158401d808d0efa 0xa63f487970fb2) (w 0x1d2208fc04310d9 0x34bc01441bb839e 0x8d616a89708053 0x1b6a294c12911ed))) (q (q (w 0xc344434541840e 0x219e0c789788e93 0xdd2443c0cd0df1 0x25ba466c26104ca) (w 0x332c5b449718526 0xc2c3554b698dee 0xc343534c83861a 0x35065ff825c9a6b)) (q (w 0xf0a6a1c3690a35 0x14ec29c8363058e 0x1a54102868a9a8b 0x256c5c986b89a8f) (w 0x256c4da86bc9727 0x26d618686a092b7 0x352635e824b0d6d 0x347608b80111a39)))) (q (q (q (w 0xa2a6a5c5090e1d 0x23526a6cac30e4e 0x69c38f48d5823a 0xf441b84d4f8346) (w 0x474149887e9aa3 0x232640c88c89aa7 0x1a526aac32f1461 0x17626abc6af040e)) (q (w 0x64452845d9809a 0x356607d81fa94a3 0x1d1a6adc0530d31 0x1c223a3c79b0496) (w 0x2b1a6aec6fd0496 0x2b1a206ca51081a 0x170a5bcc30b16f2 0x90a6afcac71172))) (q (q (w 0x17226b0c71f1a3a 0x2dd42a5457f8afe 0x15fe2bf82589ac7 0x9943d88a310f85) (w 0x1f642b087968f63 0x359e182887a9acb 0x9126b4ca1d0f4d 0x23da6b5c7830e06)) (q (w 0x11142934d6d825a 0x12ac2a64d6f8892 0x46410181fe8a9b 0x1aa26b8c17904b2) (w 0x6b9c4a3046a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297269463525507078),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,45195780318025012126024906445091381262),(18,1324114368627269655),(20,117660630597718),(25,68915671629080378624761991),(26,119311374540951),(28,891813343278465159),(29,1835103),(30,111225640025577860217970735),(33,516155),(34,1049431082355728518),(39,1630361895557619754),(57,95663820357678),(63,14429921343),(65,284755831186615783449415794710),(66,133605361377482),(70,117660227911766),(79,100616656593031),(98,19797934114),(120,80273610948643),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,124804368777350),(129,26911473698),(130,873791246241448070),(131,873793445264703622),(132,873797843311214726),(139,107214464712872),(143,227057741840443),(145,1324087980348203014),(146,102816284008587),(147,6125540270296251815459789973307426),(154,14161174670),(155,1035923583082487942),(156,139102919409821),(160,1080992019110232231),(169,450391851661615138),(170,163834346553387),(174,95669055742090),(175,139104932995265),(176,8707700969090300878986),(191,3689592034413173293062),(193,878302542450212950),(197,56524108186546687029100686),(215,1080969475564880016),(216,1035933475129811008),(221,1094498968963309715),(222,1378133375436873746),(223,4206308040657774854162),(233,837769598330101906),(234,1089973376620331187),(235,1089971177462849682),(236,1089973376486105234),(238,1117019166458519654),(240,15101067328),(250,574474002033400409435051335854),(271,869297544836251801),(276,9187577559522083152025),(282,13355929156955450859567),(290,6711361570),(291,1103500670391722134),(294,1121528811319910573),(295,139104060448987),(297,14351855154360691900462),(303,9335174030111037399213),(315,14794739153262386675778),(327,4722803383716721328190),(332,827042477460491792596444201032),(337,126458200129735),(338,119311374540934),(339,126457260597382),(340,126458200121478),(344,108816532174566936611143718),(348,3247018815225808371782),(352,1121514518809747640),(360,2028466291749552949036331521163270),(361,837769589873303595),(363,454634856505791657618867499522093308493890),(365,13691871370),(374,1121520016703463627),(388,121198982830933380784816194),(400,67706708771828323725066298),(404,1139544311555612853),(408,8412728726838417309849),(410,950361788171845811),(411,916177787583101432530488442964),(412,968374537145204799),(415,972895731307430035),(421,1089990970954121427),(422,981902380739747986),(423,1089988771796639890),(424,1089990970819895442),(427,113652751997893262736949304),(432,102816686727315),(460,12987084355170791571529),(463,2434136767347830231678982132613144),(467,8412692696941886718105),(475,9187505493132019597506),(476,9187505488733100589209),(478,8892357587952331268290),(479,9187577554574884929689),(482,1117015867454570648),(484,511805949951477851509452113648690531991618),(487,14698561629),(491,100615448510550),(499,30226576990133590396829762),(517,1135030266232520860),(518,38689795678270884193771567),(519,1135028616763613340),(529,1040450275608019079),(534,1089991520709853330),(541,916111901088998416896095567906),(542,16980475997),(543,76473745663680668939780273),(544,1982691),(574,1504253958830006342),(575,4427691511732970782754),(576,1621361844068098120),(583,1080992019110232232),(584,74962293209714411527602344),(585,131957033476281),(595,500915750973232424705161973518060919259202),(596,200118633341004),(599,139102986543277),(600,9298239989222181544106),(601,131957301805228),(602,138554371711148),(610,2596448044912654372142095438168120),(624,132504104657065),(642,504463088360718370),(643,204517216788564),(651,9335169527061702672557),(652,1117027414004367540),(653,9298262511619103187123),(654,9298276039463032750258),(658,911162559004888571988586995760),(660,73146875104243433854066857),(666,13355929156955920621615),(672,819740902209101881),(678,76473745654669620723523789),(682,233105055793214),(689,1751936541212688390),(690,2973999),(691,118761685926041),(692,13872496542762679066649),(693,91277699689437103546294314),(694,26039058466),(695,1135013220849098798),(696,1823994135250616326),(697,1842008533760098310),(698,27448344610),(699,3449143),(700,316946806048744554688426737712),(701,14698561611),(702,963870386017198219),(703,463028262717315874494548926478),(704,9187564045973885362352),(706,100614844530774),(707,3547409),(708,599232500181689616071511949458),(709,26374602786),(710,8892357580805304238225),(711,1531947),(712,237503102304318),(713,27112800290),(714,12550791341),(715,11437823565355056291878),(717,3285287),(718,3350823),(719,477436539975327778),(721,139104597450929),(724,166584602312766),(726,3547439),(727,3219763),(729,3383607),(730,1026919682631073948),(731,153521491862228812826698629134),(734,3547447),(735,1116958682111197208),(736,3350841),(737,96718788444595699803684911),(738,76473745663674071534739650),(739,1008905284121591904),(744,3547457),(745,3187015),(746,247613398103517356855681761286),(747,3252597),(748,15906463915),(749,139104596926637),(750,14942313105852063088706),(751,15052993570294320398402),(752,1035908187906162790),(753,118207567044679),(754,1089951383434608754),(755,972895730502123655),(756,3023183),(758,968375087236792473),(759,3481935),(760,3514703),(762,3187027),(763,8006463442074871758910),(764,3383639),(766,2596433184796368979650289248952342),(768,3514711),(771,5111783787408652626005323712716967),(772,3383643),(773,3416411),(774,2974043),(775,3514715),(776,4722875442960160981054),(777,1080944184179867760),(781,1099011914909311159),(782,1139544861982859477),(784,85771705991302),(785,38689869442725882091987006),(786,73148498557335158211854482),(787,35063091988392191935791142),(788,3449191),(789,1035946125889290383),(792,163354646046384696539016463816118745096239),(794,3383659),(795,12953452601),(797,299615645461932319830211756057),(798,1089998668676251814),(801,4464548966684519170110),(803,1116972981198831736),(805,1094498968963571890),(806,73450582456316567458594962),(807,16980344949),(808,287236849347507371761057022026),(809,139104395952301),(810,3383667),(811,2353044269853599608671035514503206),(812,35063092006408789468790858),(814,11437499272096421175334),(816,80273610948714),(820,2064577),(822,36574286156395327020269648),(823,68917073748282960992862402),(824,846818694760842776950768074774),(825,31133418919791602235334678),(826,14429839495),(827,1884387),(828,1859759),(829,3416427),(830,508960090381549630),(831,12550856851),(832,228707009282110),(833,230906032537662),(834,136355885244595),(835,75264598406563314047271062),(836,12322906983029065572432),(840,27808651527893742229381134),(846,34155954870290006558629910),(858,684627416971264024),(864,995414279334830278),(875,837771247530205330),(893,16979435613),(894,783706608773414958),(896,819735405792378934),(898,100952020976052764485795854),(900,864771402066083904),(903,9003105606939157643476),(904,824256598411174023),(906,316947410622438425180424880170),(908,981864992377716826),(910,1008886590141939808),(911,1026919683100868776),(913,74961702841849758124474568),(915,139104395952333),(917,36573880323514957749043234),(919,139104060121269),(921,8486331036855090684078),(923,138550546104488),(924,873801143792361606),(925,102266259095598),(931,1008911881324986431),(932,15200693630821596856337),(944,13651108587333000773682),(984,981855093685510206),(990,1035943925054292115),(1055,1094495120471548102),(1056,8264925050529462878257),(1057,864786795631353905),(1058,1504264404458881094),(1059,196819561537603),(1060,196819561537571),(1061,1026942225639678146),(1062,8929260079443331440723),(1063,2941231),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,9150666047626010296409),(1067,3449209),(1068,36574175471422335386845231),(1069,3088753),(1070,9150593986187708997784),(1071,14631485535),(1072,3383599),(1073,105565331505215),(1074,12618090917005437370455),(1075,792320315233275877971072507921),(1076,316949224343182218854134317112),(1077,13872496542763753201752),(1078,227057741840446),(1079,1139534415615557826),(1080,38690090862203211029659704),(1081,194072393007166),(1082,4722803383716452892734),(1083,1135043460975173737),(1084,8855473062466563088465),(1085,3689727158896883679266),(1086,3481959),(1087,316947410622438425180156444710),(1088,36574286196931022201487422),(1089,139102985822317),(1090,38689795660254835611516976),(1091,2064537),(1092,1080949678986108945),(1093,16308986003),(1094,235304079048766),(1095,12987016787982040104977),(1096,105565599940671),(1097,8412683683694915035271),(1098,74959009283906837427200087),(1099,91277847263391892245962766),(1100,102266258858047),(1101,8356652372349728772538716756885552),(1102,8965991420966902775942),(1103,14429905038),(1104,11437526296992653131814),(1105,623996742240588306150480822446),(1106,118211527385238),(1107,1040450275608158358),(1108,837771247731761298),(1109,139104596893867),(1110,7158165463547801387146),(1111,1139547611231568050),(1112,1139547611231617208),(1113,963850593868234838),(1114,864791193812328511),(1115,3514721),(1116,2892097),(1117,232756908632441156741873614862),(1118,1008911882130563130),(1119,1008926176184377434),(1120,138548264124550),(1121,9335079445721964413122),(1122,3481903),(1123,11843088944889862602766),(1124,1089970077414260850),(1125,2072805),(1126,1540282755446235158),(1127,14765744323),(1128,16980418780),(1129,3449175),(1130,316943783365179566349508534286),(1131,12654745684133082873870),(1132,9335115476167445512386),(1133,8154037394664548139070),(1134,1040432131183337622),(1135,9335079443522806939842),(1136,9150593984536427307062),(1137,2892119),(1138,9150593972441799458873),(1139,14315123807345938333762),(1140,102816283746443),(1141,2892079),(1142,986407080079573139),(1143,7932924192900087103622),(1144,11745280139),(1145,14430003350),(1146,508966138500882520),(1147,8929061902373466046630),(1148,1008911881861857343),(1149,132504104665263),(1150,1139547611231699122),(1151,139103322202322),(1152,3383631),(1153,2892111),(1154,3579064705553996587022),(1155,2842967),(1156,76473745654665222408388792),(1157,1135044010932306022),(1158,1117010363989803073),(1159,1135013220848631854),(1160,1139547611231748312),(1161,136352327802993),(1162,136355549806721),(1163,136354475802753),(1164,1117015865105063990),(1165,2941271),(1166,13208413754460270542886),(1167,12550791307),(1168,1008869545362612320),(1169,16309330130),(1170,16711983288),(1171,1139547611231748280),(1172,3481969),(1173,9150593984535890436142),(1174,130304678707373),(1175,1116994424628682904),(1176,96718788228421268019732497),(1177,255044362479333145473217339406),(1178,14698496083),(1179,599232499111764944048062873743),(1180,3449203),(1181,7084382987553988771984),(1182,8486484158686758821927),(1183,41376927422658410936198717563786805270),(1184,1794243),(1185,15200693644016407478328),(1186,138554371571884),(1187,12550873269),(1188,1531955),(1189,13356582241024900415530),(1190,176480206962750),(1191,450396248902615046),(1192,113643749955256794804297784),(1193,3416435),(1194,91277847263391892178780174),(1195,34760417784597621097512998),(1196,12550594707),(1197,1116998270905163831),(1198,132504104665257),(1199,9150422825756194070571),(1200,15033966688),(1201,139104395944141),(1202,873799495061913738),(1203,8486511180284925698087),(1204,123708011659322),(1205,14161502355),(1206,188431),(1207,13208332681418425950255),(1208,13208332681419566800943),(1209,14698561674),(1210,1026941126128058568),(1211,1040432681274695830),(1212,96718788480624496822640688),(1213,111225898279992692725637137),(1214,113643749955255696299327544),(1215,1116999922856960055),(1216,76472970792326687528386754),(1217,12550529163),(1218,1117027414004408500),(1219,139102919475357),(1220,139102986346675),(1221,916185046192899940984959098978),(1222,16979501149),(1223,3481963),(1224,120408536932490),(1225,14630510679),(1226,1103514963975757970),(1227,106115154444457),(1228,13355960682153647882282),(1229,14362878038),(1230,16980344941),(1231,1581151),(1232,1139534415615705178),(1233,6288084295701141292350960977764402),(1234,537330963897042314827213799568),(1235,8523422703179806687382),(1236,71335035883305434088595595),(1237,76473745596115677668245698),(1238,1080959577744744497),(1239,1080943079768596527),(1240,2596448044912654372137697391657008),(1241,3023191),(1242,981863890114265169),(1243,12885688384),(1244,12885680192),(1245,8412710711340798935190),(1246,123709756645578),(1247,118211594494102),(1248,14698561741),(1249,1103501219409182857),(1250,8412728726839155589314),(1251,564568668109027016408521334934),(1252,4722803380417381089350),(1253,1116998273120706712),(1254,105564525297722),(1255,7084387452663326171179),(1256,76171514204266814009647305),(1257,8412728729038447247554),(1258,105565062168634),(1259,9002983991055238496320),(1260,133605428519127),(1261,7084382990303170535576),(1262,13245041498890371907606),(1263,1008908577555210283),(1264,136904768684149),(1265,136903694680169),(1266,136903694032953),(1267,7084382990303103352984),(1268,75264635363109006095352008),(1269,1914089222441615402),(1270,8080583736969071902784),(1271,69519986937908557633470598),(1272,8486326530506415587462),(1273,15369715807),(1274,14631010399),(1275,76473745663674069454094493),(1276,136354072559711),(1277,981864992377716831),(1278,1657386792527921249),(1279,9298280542513307254996),(1280,119856968753176),(1281,69955552220664109067963232467118645286),(1282,1094477526070509718),(1283,136905573728361),(1284,15369683039),(1285,963850593868234847),(1286,139104060383445),(1287,14362894431),(1288,7896071250343319298097),(1289,117659421892654),(1290,8486186851289478258712),(1291,13651113095330943262770),(1292,12322888963682485272590),(1293,138553499058305),(1294,16308986039),(1295,9298280542513306992820),(1296,133605831188693),(1297,133605831172309),(1298,139104597319899),(1299,136905573990569),(1300,8154384215269987958920),(1301,1094498968359362743),(1302,1008885488952279121),(1303,4722803383716721393726),(1304,4722848418613416312894),(1305,1121520016703504534),(1306,134706483585211),(1307,139104395993293),(1308,916185041101089603360561643579),(1309,38689205292383034577305622),(1310,6863017558368784269427),(1311,106390195037559124554121241),(1312,120960977576075),(1313,38689426680334067081658390),(1314,450396249506594822),(1315,76473745654662473629475025),(1316,38689094494807957900247062),(1317,118761685926023),(1318,8486475169637500256450),(1319,8486470663288422678617),(1320,111225898279994891749040175),(1321,1121520017039089872),(1322,5111783787408689352836095596200105),(1323,15100919854),(1324,68916704772860842610278535),(1325,8486331036855090659496),(1326,130307229155533),(1327,13208413754460270772294),(1328,824256049930616982),(1329,950360688727310483),(1330,1121530463808970968),(1331,9187564034979104710865),(1332,139104933011692),(1333,1139547611231781084),(1334,13208386729564038815814),(1335,614085967264501865862003212471),(1336,9298276039463033012434),(1337,7302553858654636807934968194465862),(1338,128106058088617),(1339,76473561164708137047490754),(1340,34760417753075723381850126),(1341,12322934004627232448586),(1342,12323397936965059592272),(1343,11806425149669825175577),(1344,1121530462130938039),(1345,133605831123122),(1346,4722875442960161013822),(1347,247614305093047990156351782930),(1348,119861331779735),(1349,95669055742095),(1350,38690090763108074564018224),(1351,9335115476168116601026),(1352,810743601982406702),(1353,139102986576077),(1354,139104933011676),(1355,1228815),(1356,14765744211),(1357,1040449725516931207),(1358,133605428519125),(1359,1508769654561849426),(1360,264950604278852041718247383122),(1361,1139547610023682261),(1362,824254399454986286),(1363,12618009843415447429145),(1364,247615514129584100224161562642),(1365,1666466560019808338),(1366,1625835751646314502),(1367,4132543606553617956898),(1368,34760602292582301121052759),(1369,120960977674453),(1370,14765744203),(1371,626472924218563573681246240962),(1372,13577380161131920097297),(1373,118211594018951),(1374,16980541533),(1375,9335174029561080512725),(1376,12766097217358565965915),(1377,9335079443521531822237),(1378,8377170021389043374716794778116170),(1379,193521630584924),(1380,12886089792),(1381,200118633341003),(1382,139104597254357),(1383,626472924476817990714052501698),(1384,118761685827667),(1385,118761684885575),(1386,139104597450925),(1387,534854176828931903333271257224),(1388,8929206035155875692742),(1389,16443203765),(1390,11678195758),(1391,1630361895557636173),(1392,8412683683694915371161),(1393,12619077197077225750535),(1394,9187523484988258820246),(1395,1139544311555875029),(1396,1040450275608510665),(1397,38689094494803559316799526),(1398,12550856885),(1399,11677450286),(1400,11437787504121840328726),(1401,1139544311555645621),(1402,15200693613227263066160),(1403,626472924476876542457144828104),(1404,1121529911972421813),(1405,1089988771796639931),(1406,12618036868861905264662),(1407,1089990971021205705),(1408,8929264583050610270409),(1409,1666466566462398514),(1410,130306893635789),(1411,139102986657997),(1412,120960977567882),(1413,8929215044004330766540),(1414,11677728814),(1415,1094477526137757862),(1416,626464155521392693811075334200),(1417,25032425506),(1418,9150620988537844391975),(1419,9039931532844889342146),(1420,136902151168176),(1421,9187505488733838868674),(1422,1040450275608289415),(1423,8929061901822569136274),(1424,1089998115900416135),(1425,31737992514565309171515426),(1426,76171514204269013838307544),(1427,9298280542513911234761),(1428,13651730146204790308946),(1429,12323415953560109326406),(1430,1139547610493149365),(1431,508960090112999438),(1432,616564265785070719723181252782),(1433,139104932823221),(1434,38689906390261073732845630),(1435,842273746773524627),(1436,1121523865061089449),(1437,1121523315305275561),(1438,15200693630821596889168),(1439,6715398552734161813527),(1440,2028466290842563422906634303979526),(1441,9187564044322335940742),(1442,112443752355270242096283730),(1443,626472924403071551763864158402),(1444,139104932954293),(1445,34156139337734042256015377),(1446,118210788769875),(1447,299616854830487293131156373538),(1448,8265136760399987286172),(1449,626472924366146514227314466984),(1450,1612398074985767010),(1451,15827882929327721644120),(1452,1094493471136735379),(1453,1121529913046393045),(1454,1094493471136465043),(1455,100617260572735),(1456,133603213525139),(1457,139102986313901),(1458,13614273640482575417424),(1459,1135012666797334575),(1460,871584746813756560256791199831),(1461,1089990971155439762),(1462,3039575),(1463,1666466560019677234),(1464,14697603155),(1465,9335169527061635563692),(1466,15906332845),(1467,131957301805243),(1468,4722875446808653037616),(1469,316946806048821131826755403793),(1470,12618090910408166268950),(1471,12618090910408166268998),(1472,1094481374629412998),(1473,34760011924705551143452694),(1474,1139547609419415733),(1475,1139547610761994457),(1476,1504264404458881038),(1477,116009685147786),(1478,67707852753721205614714937),(1479,1013428126947156118),(1480,1008926170479853643),(1481,1116992773347090489),(1482,9150404798711757217846),(1483,139104530170037),(1484,139104530301109),(1485,2974031),(1486,8412728729037172129949),(1487,1121529913046163637),(1488,14698619093),(1489,133605831155925),(1490,10268860558),(1491,981904030141407378),(1492,299615645461891783584133873686),(1493,4722803380416978403345),(1494,12416393279),(1495,139104932987061),(1496,1094500068475199638),(1497,1630362445917298730),(1498,1630427866859126826),(1499,35063091988392191936053318),(1500,1121523865061097589),(1501,1103514961828012178),(1502,255045269358192319330250965014),(1503,15975159617400802197518),(1504,1139533865859899488),(1505,1008921229120831632),(1506,32644945066125572801159182),(1507,968357492902936600),(1508,842273747042099351),(1509,73148055835491134084399250),(1510,873796744135131270),(1511,8966135548799832473746),(1512,75263897245622236261613712),(1513,68917073748281861346967709),(1514,1035946125889290374),(1515,8486488680432355401862),(1516,599232499111764944048062873734),(1517,9335151502766045298844),(1518,15369437304),(1519,1878064824006098994),(1520,1094495120404390089),(1521,65289927305004256930644102),(1522,16980541669),(1523,93694038682141518159069203),(1524,1040455769877454919),(1525,139104060088499),(1526,6643924998),(1527,132504104665261),(1528,564559297937638673671957897362),(1529,128107534688406),(1530,15033573472),(1531,15033171984),(1532,11142112670088899641361),(1533,837768498281513018),(1534,873801141846098054),(1535,12550807725),(1536,12550774923),(1537,1139547061408858292),(1538,864790096045736000),(1539,124806650757288),(1540,864787345521631296),(1541,118211594363033),(1542,12886155328),(1543,1080963972637270070),(1544,1035945574924869696),(1545,8965982411016452440127),(1546,995415378779332754),(1547,139104596877450),(1548,833262149740863630),(1549,34156139337730742043402257),(1550,11745280135),(1551,788210208400785510),(1552,1139547059932258483),(1553,1099011912761753775),(1554,1116978479696191577),(1555,9150566928848098377817),(1556,299615645461932319828600889361),(1557,9150634525731381903510),(1558,5030631862445970800566977033601070),(1559,75264598406562216347639958),(1560,12953534522),(1561,12953501750),(1562,1860038328519835662),(1563,968389380350853254),(1564,12322906978081263190086),(1565,16711983320),(1566,8966153565944704819334),(1567,986406528444915883),(1568,118209245438099),(1569,116011027480723),(1570,105565330948159),(1571,968374534997622918),(1572,968374537145409671),(1573,1139532216457936950),(1574,138550680338495),(1575,968374534997680271),(1576,1974499),(1577,14430036103),(1578,1135007173333712959),(1579,1089973926577488018),(1580,783708808199356550),(1581,7158142940599781769350),(1582,8855482114752237650086),(1583,1080963977804906559),(1584,8486321992267675230262),(1585,981884786002575423),(1586,1008923974476701785),(1587,1008906383766847551),(1588,819750799357239312),(1589,139104597442732),(1590,16107708528),(1591,1035933479626129471),(1592,105565331357759),(1593,864791193677455376),(1594,139104328556725),(1595,136902151110825),(1596,9187577558973266985127),(1597,5111783787408652626005323712725159),(1598,72846193360509896266252482),(1599,139104395952305),(1600,16308986037),(1601,131951059804241),(1602,599232500292505206097327055048),(1603,75264229494205887253414082),(1604,138555109933185),(1605,1121502422369714342),(1606,3579091724402445123609),(1607,9150422813659485626426),(1608,1121523865061171383),(1609,9150548930945954291766),(1610,1013431426891563062),(1611,3579091739248066830398),(1612,1117015863091470423),(1613,131957301805227),(1614,1089987120784113843),(1615,134704335896755),(1616,131955691233424),(1617,287236849679589296934451019839),(1618,1117015867252736089),(1619,972895729361543343),(1620,1103483076057931942),(1621,12322888965331752443921),(1622,6752183951195412414550),(1623,792729753094504463),(1624,8597218685024632193218),(1625,1670892643272114214),(1626,1008889886528970839),(1627,8929233021562488823895),(1628,9150454355355390812312),(1629,8412557571359201657000),(1630,106115221545133),(1631,73146875099735434166681735),(1632,139103322202314),(1633,1117019159009247337),(1634,13208386729564038815782),(1635,106115154485424),(1636,138548129570897),(1637,85771571437649),(1638,564559297457987292910505246854),(1639,1612345848116207654),(1640,16644579448),(1641,132504037572671),(1642,118209782341771),(1643,1116991675178483832),(1644,7121276478999942758446),(1645,599232499111751435999570624679),(1646,138553900851271),(1647,8486475169636828758150),(1648,75264635363083714307678358),(1649,133602945056915),(1650,12282126478),(1651,105564861153344),(1652,1089950282312196177),(1653,106115221545129),(1654,127006479433791),(1655,7158160953349493571718),(1656,123707943550992),(1657,136902151102633),(1658,827001978851403605086701092927),(1659,113643749955257346237980728),(1660,1099011914909573335),(1661,1026923531660001448),(1662,1094477526137757831),(1663,102816619511955),(1664,103367622207080622914215958),(1665,299616552525231895232242720785),(1666,101167351849095),(1667,136903225057464),(1668,9335169527061635563697),(1669,34760565385583354886971479),(1670,968375087236792467),(1671,69823878640316744065187990),(1672,76171514204268461733347497),(1673,93695994050526330485137430),(1674,616567892008974100318041473176),(1675,824242304827080728),(1676,1099011912291991699),(1677,100953791863483841072726030),(1678,1026919682631098536),(1679,102266795712559),(1680,8855301942176215605295),(1681,5132066196709962170068373419524290),(1682,136355549028417),(1683,138555110088899),(1684,1914089222441812010),(1685,1116998273120706623),(1686,1121530463808970936),(1687,15101247574),(1688,13577380161131920236561),(1689,8966135553199758000274),(1690,1035907085978312785),(1691,626472924403071551764199841986),(1692,13726043988680449474610),(1693,120958292828307),(1694,9335174027911947329752),(1695,13872496542763753201720),(1696,106115422945453),(1697,9298262516566905512115),(1698,75264635291046463315312792),(1699,6715299469142836846608),(1700,864786796167815192),(1701,76473745663672971553325268),(1702,76473450448206100000424093),(1703,8892357563211104788625),(1704,103366625983821450863894550),(1705,2596433187819015579085187444039727),(1706,38689869460740830558609470),(1707,9150404794861318774800),(1708,58639691477385238230941830),(1709,864770297587687439),(1710,7084333430913241235519),(1711,316946805790544180852021461039),(1712,1026923531458674856),(1713,139102986395821),(1714,1008923977161121878),(1715,30226724537062932773093410),(1716,864793945074188352),(1717,1523770),(1718,73148535320217816925634729),(1719,1693423836756484184),(1720,53175245572228331539964294621739474958),(1721,109416531080383256718598160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b611d892d1a39 0x24b64968b750e3d 0x9125bac2310489 0x296a3edc7db0e26) (w 0x2d5c2d54d759976 0x35de0ef871e96af 0x35626bcc5130a75 0xf9443d4d5981fe)) (q (w 0x257e4af882e9af7 0x2dd637f876716e9 0x8c440987290489 0x156c0c88a8c9afb) (w 0x360665588269aff 0x14b2667c11d199d 0x360e2b08207071e 0x17826c2c29308c1))) (q (q (w 0x1bda6c3c013002e 0xe3c37245418a82 0x362e1fb854a9b13 0x36361c6830710e9) (w 0x4400580150c25 0x204c3e3887a9b1f 0x10e44ab4d918e52 0x30c2b849578526)) (q (w 0x364e28685388187 0x14e26cac2ad10f5 0x10242a544f189e2 0x36660b18d1c9b2f) (w 0x1c7a6cdc11d1989 0x36764658b73034a 0x20ba6cfc99d0469 0x3686418882b02be)))) (q (q (q (w 0x1aa26d1c38f10e1 0x1a5a6d2c8211956 0x20ba6d3c7871956 0x1bda6d4c78f02a2) (w 0x4446354dab8ab2 0x6940d08d609b5b 0x36c62ae88369b5f 0x36ce3c581511055)) (q (w 0x7fa1c1c3890705 0x2b5c2f64db58136 0x4440d64ad78146 0x350465d4db7821a) (w 0x36ee08c814c9b73 0x14d26dec28115ad 0x37063778dbf8872 0x4446e1c51118d5))) (q (q (w 0x371e6a285489b8b 0x37262848d451529 0x208a6c7c8151b1d 0xe743c74dcb8526) (w 0x1abc1ce868a9b9b 0x373e2138429061a 0x1b725c2c2111709 0xe7441e4dd18086)) (q (w 0x373435d4dd38da6 0x3756664842a9b9b 0x375e358888f106d 0x1fa26eccaed0e6d) (w 0x37526edc6d30722 0x21cc6eb4ddd9ba6 0x10a418588549baf 0x1b226efc41f084e))))) (q (q (q (q (w 0x14c3504de18722 0x37960a888309bc7 0x1e422dac6ed0b69 0x36043f34de78086) (w 0x2f7438f4d818d5e 0x37ae38f88fc9bd3 0x1c3a6f6c2171b91 0x12341e14def9746)) (q (w 0x123649388b11746 0xb9442b83590791 0x1a0c23a8881062a 0x145a1e4c643145e) (w 0xdc5ea45178222 0x13fa6f8c1ff070e 0x13c2236cc8b08da 0x119c41f44f188c6))) (q (q (w 0x11bc1c344679922 0x7dc1bd847088df 0x13c467c84670a5e 0xf2a1bdc34308da) (w 0x37943c84467850a 0x2c7c01b8bd888db 0x4346b644f18f7a 0x2d361468b4c9adb)) (q (w 0x85c492824d1ae9 0x37960f9823c9aeb 0xa84211849308e1 0x72c0f88159195a) (w 0x29526f9c23d047e 0x30d252ac213021a 0x236261ac615061a 0x12b40d084dd114a)))) (q (q (q (w 0x1c7c00589f09beb 0x31441948df51bef 0x12dc0af8c2b11e6 0x45c0058ccc9857) (w 0x21b44a141178022 0x19ec4ce849c9287 0x33360a8843907c2 0x7fc27b837b1511)) (q (w 0x22c423484631b92 0xf2a1bdc509124e 0xe1c15e846b15ce 0x176c6354dc98702) (w 0xe1c15e83ca8bb7 0x142463c42bd8702 0xd0c4918bb098f3 0x37e623a89429beb))) (q (q (w 0x1e1c3c58c290d2d 0xd7c1ed4c298f1e 0x14626fdc5490a32 0x32ea123c985048e) (w 0x9740fe81ff0276 0x84c6fb4dfd9196 0x38060b381ac9bff 0x25ea701c4831921)) (q (w 0x4fc56b497b88ea 0x28c1c081ff067a 0x221623a888495af 0x336e52d8cdb11ed) (w 0x262a702c19316f5 0x36f4153498b8872 0x36266c48dd69b7b 0x381e36683910fc5)))))) (q (q (q (q (q (w 0x1f82444c8890d19 0x369c3be4cb5996a 0x1aec1c8877c9b4f 0x1acc1c886e49c13) (w 0x3836028889e9c17 0x383e6ac813312c9 0x1aea708c67d0de5 0x8d43784c299852)) (q (w 0x13d423842358dce 0x385602580609c27 0x20f270bc0530d5d 0x52c0224e198a5a) (w 0xce60578338808b 0x2f1a690c16b1a41 0x26c68b4bc7813a 0x386e06b88629a2f))) (q (q (w 0x60a129c04304a5 0x10c44b41838026 0x286620e8a18912f 0x34c261cc41b1871) (w 0x36401d4d318abe 0x387e0af85169c3b 0x3442572c21115c9 0x157c2e14d11821a)) (q (w 0xe6620b83988b87 0x295220bc24b1261 0x155c4bd493182be 0x29561fc854892f7) (w 0x11fa4e8c28313a1 0x3d40a9447f888a 0x34660e88d1882a7 0x2352433c24b10cd)))) (q (q (q (w 0x9446bf48d584a2 0x141622385049aff 0x2dea434c55910d1 0x106468d4b7b8aba) (w 0x2a361248a8c9a37 0x17f26afc5611abd 0x10746a944138826 0x31ee4928c7a8bfb)) (q (w 0x2da2303c9250c0d 0x3d400e4415882a 0x60e00b8182803b 0x170a5b4c0431a25) (w 0x15641cc45c38496 0x344e2878a548733 0x2de24e8c2c313a1 0x157c5284b798aba))) (q (q (w 0x219e2ad886694a3 0x2a32041c4190105 0x157c20644198ab6 0x2a361258d5e881b) (w 0xbf22fec2510bf9 0xc3450c4d53861a 0x3886025842c9abf 0x2c22677c0ab19dd)) (q (w 0x25cc1a7835d050a 0x1f2c5bf87ac9613 0x37cc25e4e2384c2 0x2bc1b6823f1516) (w 0xc45e54df3913e 0x7046ce4bcb9576 0x19a411f823d02c6 0xf7c6cb4e2584ba))))) (q (q (q (q (w 0x9fc4b2804d1936 0x265428983c304f2 0x4ec0a285390a7e 0x8f46a08d1d0396) (w 0x35c06888cb047e 0x57c6db815f04ba 0x107c0b5825d1c4a 0x34720a2c0db0cd2)) (q (w 0x222443a4d9782ca 0x85c4968c029113 0x232c0a28213041e 0x36dc68441458cd2) (w 0x151c0ef8a5a9c4b 0x1bd46e086f09c4f 0x1b7402186810cf6 0x12dc2da8e270946))) (q (q (w 0x2fbc0d2816b1c4a 0x36c068816b1c4a 0x37060a2866904ba 0x1a5a714c1510de1) (w 0x2dea5a5c78b1696 0x25ec34b4e2b88ea 0x24a43c587870f1e 0x109c51786190086)) (q (w 0x38b621c85e08c33 0x340c252847b169d 0x1aec0c98c1b16f6 0x1c0c3c1878f0d2e) (w 0x1e243c587790f1a 0x16d223dc8890086 0x84c107847b0a2e 0x5143348dc10406)))) (q (q (q (w 0x35c65280db01a2 0x24043a4447b883e 0x4640fc45b59b4e 0xbf424b817483f3) (w 0x18542d6890100a6 0x2d2c44783190c3e 0x5d63c4878b0d2e 0x10c3a4cc8310e9)) (q (w 0x4640af80db02ea 0x51412e818d11ee 0x5d6334847b042e 0x10c65a815115d5) (w 0x9740c681751c12 0x85c20f88f70232 0x5160a2847b01ae 0x5140bacdb7198d))) (q (q (w 0x11ec0af816b01b6 0x11d470241458cd2 0x320c6e8887488f7 0x329450e80db01a2) (w 0x22260a2841f01ae 0x21d22dac5b50d2d 0x12dc2da80431996 0x51450e80db01a2)) (q (w 0x222420f80d7194a 0x51420f80d71bda 0x58c0ae41458cd2 0x11046f9825c8b6b) (w 0x222606d8a1d1c4a 0x2bc1238abd0c31 0x51444480db02ea 0x316a30cc16b0cd2))))))) (q (q (q (q (q (q (w 0x1d2255ec1d9001e 0x18645908abd0672 0x36c0ba836d0306 0x5ac33481451112) (w 0x186606b80d1184a 0x12f25a5c4f317b5 0x2d2c0fe4c1b82d6 0x8d4204899c9697)) (q (w 0x80445383cb04fe 0x185431a8bdb0d0a 0xcf464186dd0856 0x2bc60d8dc90686) (w 0x222406b80db01a2 0x51430c816b083e 0x35c0688c250cd2 0x18666ff8dfc846b))) (q (q (w 0x1862444c62b0195 0x30ac28b46199196 0x2bb425b86190216 0x32746f846199196) (w 0x2f946fb499d83fa 0x91e123899d0426 0x331c0fe84d317d5 0x186470f8247041e)) (q (w 0x2b9c20f8b4a848f 0x2f6a30cc3430cee 0x18641098c2b08a2 0x91c57382bd0686) (w 0x35c068841f0cee 0x19a40a280af046a 0x8d611a84b702d6 0x91e0578d411bf9)))) (q (q (q (w 0x91c0ec80091579 0x85c0fe836d0306 0x36c0af8175015e 0x91c1bd8c78848f) (w 0x8d410b815f03fe 0x19a420f816b01ae 0x38820a2c145015e 0x37c4b04235801e)) (q (w 0x2d3a1bdc145048f 0x13342938313062e 0x215c3fd871b0f6a 0xc4e2aa89290d06) (w 0x365c0b28d9d132d 0x300c465823f047a 0xfb421a431795da 0x265e07586f88c33))) (q (q (w 0x20a55ec26d09ed 0x323c3be4b4b8872 0x323e43b894297cb 0x2df464ec2930fdd) (w 0xc3c50c4d0386e6 0x233646687ac9a83 0x319663288511285 0x84c1bd856f04b9)) (q (w 0x36760e580fe8adf 0x17c258823904f6 0x62e0ab818b00ba 0x8f40e081970e6d) (w 0x2022258c0430dba 0x66c41e84b11b12 0x1e440218dd68963 0x38c65288091bb2))))) (q (q (q (q (w 0x12c60cb819b0962 0x14b2647cc8f106d 0x223c30b885710ee 0x20f440486b1106e) (w 0x85465286f901ce 0x15bc258825d0406 0x1cda258c37b0eae 0x12ec258418b8316)) (q (w 0x1e02258c37b0eae 0x1e2c3c386971c56 0xe3c3c0456f8086 0x10c2b786178efa) (w 0x36261c986cc8efb 0x37063ef83930d91 0x1d5a258c9970961 0x12c61bd84b10972))) (q (q (w 0x1cda6e4c4b90e75 0x20226e8c1970332 0x37660a28dd781be 0x21044014ded8eae) (w 0x14726f9c0db01be 0x22b26fec67715da 0xce403f81cb19aa 0x1cda6ffc36d0306)) (q (w 0x7f40ff81c10252 0x96c0c54e05997a 0x2bc702820f0426 0x29ba0c5cded0962) (w 0x336a537c26904fa 0x3312702c8f70276 0x20ec418882910ee 0x20dc0578b1f0232)))) (q (q (q (w 0x18a46e884b10386 0x7f243bc18b0d06 0x37b443b8e21815e 0x9740c584b11bce) (w 0x375e6e98dd690ef 0x62c6f38c8f042a 0x21de41e88770406 0x3882647c18b1bcd)) (q (w 0x1cc12e8dd1038a 0x21dc2588c8f1bb2 0x21de61286e88963 0x1e440218dd71bf1) (w 0x12c410a82030316 0x2baa0c5c8371052 0x62c41e44b188ae 0x14a608685288317))) (q (q (w 0x35b2614c0e71851 0x16b444b4c8f8426 0x124c70982009adb 0x2ba6574828a9ba3) (w 0x62e0c584bb1bd9 0x37b26ebca2114e1 0x14a20c5c18b0972 0xc5c0c54dd98426)) (q (w 0xdec39d4317943a 0x1df43c7437b862e 0x634663477d8086 0x1df6021877d17f6) (w 0x331c428818d0625 0x200c40288070d46 0x32943be87490b8e 0x32f406f80db01ae)))))) (q (q (q (q (q (w 0xc4e1bd83171bb2 0x94c3c187030ad9 0x36c3a442538086 0x1df467585c68efb) (w 0x37c06b8ca504a6 0x5ac18b825503ca 0xdec33b8329197a 0x201a189c18b0626)) (q (w 0x94c3a4880318ca 0x79406f80db194a 0xdec0b5831704aa 0x94e18982150406) (w 0x6060c08ca918d5 0x20d43f1838f1005 0x320c07386f28627 0x1e2c401804310ea))) (q (q (w 0x319630b878e8efb 0x37b60c6819b0add 0x32f41018c290db9 0x32f2614c78117f6) (w 0x331c5fd8c29042a 0x3764021878f1bda 0x32f2614c37b062e 0x1ffc2e38df90406)) (q (w 0x39c37b4ded8c22 0x201c44786af01cf 0x331a709c88d116e 0x60610781110302) (w 0x37646148e131bda 0x30a60c5837b062e 0x80c4a189510e55 0x66c3a44e21997a)))) (q (q (q (w 0xb947108d8f198e 0x10c51788750cd6 0x20cc3c58803023e 0x1ca43e388351046) (w 0xdec18b8dd91852 0x1dfc1f08ac08337 0x182467c854509ee 0x19b425186150a02)) (q (w 0x11d418588f50856 0x1e3c3c387890f02 0x33aa336c6770086 0xca47098ded0426) (w 0xdec0cd866d0cee 0x1df40c5831704a6 0x32cc276419b862e 0x7fc0d983270232))) (q (q (w 0x28c10a85ed0702 0x1e2435d843908ea 0x29b2336c78d0f0e 0xe1436786cb051a) (w 0x24723a4c0af01ae 0x7fc3bec28d0232 0x23d60518215070a 0xe741c484750e91)) (q (w 0x1d2602186830c52 0x1d2442980e30ddd 0x66c1c4839d0cda 0xe12336c31704a6) (w 0x18a422d828d015e 0x201402184390d06 0x1e043ff880110a2 0x94c0cd83890cda))))) (q (q (q (q (w 0x2fea336ccd1062e 0x8540718ad7197a 0x1bec4fe47498d76 0x18a449488f51bbe) (w 0x22343418555116e 0xe241ce87490086 0x1faa37dc4750316 0x28b41a1828d1872)) (q (w 0x2bc06d8381070a 0x2004021888d0be2 0x1bee1c486fb0f02 0x17b456b8cbd0e3d) (w 0x2034429821501c6 0x1bec66845ed8712 0xc5c33683290bda 0x62c1bd82530cee))) (q (q (w 0xca441945ed8336 0x464094887f1b1e 0xe1465e81ff051a 0x215402180a3042a) (w 0x19dc411882b0f16 0xc5c0cd85ed0712 0x37c0c5837b04a6 0x62c25c837a8317)) (q (w 0x66e02988968317 0x16b406d8df30d46 0x5143c080430b22 0x1cec0a288010e76) (w 0xfb41ec4253862e 0x94e06f8252862f 0x27121bdc4010db9 0x22ea179c54b05e6)))) (q (q (q (w 0x12ec12945ed85aa 0x62e0c584b70316 0x3472129c1cb1a19 0x9b4537466d82ae) (w 0x2a447646fb84f2 0x23b61858a188e93 0x216247ac0cf0df1 0x82c35a48598416)) (q (w 0x11ec34c4a6d8e12 0x11ee12587a10f4a 0x11ec39e820b1859 0x4da537cd49083e) (w 0x7346fe4ac1827e 0x7344f78a0495af 0x72c05489f097f7 0x30b633f8d5c9853))) (q (q (w 0x1d42659c9830195 0x32b2675c7a50496 0xd6443d4d8f8146 0x11d442388491102) (w 0x80403e8b1e9bb3 0x1a5c0ca856e9bdb 0x27bc59b456f81aa 0x29bc0c58ac893df)) (q (w 0x35423d4a6f8316 0x11ee0c5873d14de 0x7fc0668ac11b79 0x1af4051838500fe) (w 0xe241c7839d0f2e 0x18ea23dc18b08f6 0x2b061058a6f8616 0x92c3a6818b1a92)))))))) (q (q (q (q (q (q (q (w 0x2dec3494dbd88f6 0x62c6de80d51086 0x11ec125874d08ea 0xe7456e8d489087) (w 0x62c23d824b1086 0x247c33f870888f7 0x1ce447848438316 0x29bc2f04add8026)) (q (w 0x3ba536c6b514da 0x19fc5364a6f80b6 0x6545bd4a6d95ba 0x3542f0801908ea) (w 0x2eb404d836111e2 0x23c44594a6d94da 0x32945d6809b06c2 0x29b46ff841f071e))) (q (q (w 0x11ee0c5847b1086 0x10c3c38ac10d75 0x11ec3bb841f0ade 0x329a2b7c18b0086) (w 0xe246e68c65175a 0x22442b78043083e 0x1ce223dc18b08f6 0x294309856f8026)) (q (w 0x23c433f86129087 0x92c3a888439086 0x10c23d87a50f16 0x56467d447b8316) (w 0x72c07e48b3847e 0x5c536c23f047a 0x2b7656486989583 0x21ea5b2cb650999)))) (q (q (q (w 0xc444238849088e 0x192444d8629007a 0x11d40c8886d0d06 0xc2c0c889b09093) (w 0x19244bd8adc90f7 0x1e84039818b10da 0x22025bdc47b0316 0x111c1ca83c90a06)) (q (w 0xc5401e88471092 0x1a0c44286490c52 0xf623a819110da 0xa41eb8b5911dd) (w 0x1ca281c389071e 0x21e44d8403d807a 0xf43778191019e 0xf623d807316f6))) (q (q (w 0xe241c783810051 0x21e606686f29093 0x105a440c3710051 0x33435586cd0416) (w 0x17243d286f3019e 0x11ec039818b10da 0x3294308403d807a 0x174065889f0136)) (q (w 0x26c601e847b083e 0x35bc34186291bb1 0x30925bdc86d0cd6 0x10e451c4ca78146) (w 0xc9c1a186cb0d9e 0xfdc1ee83db059e 0x19ec0518ca71b9a 0x2dea67dc68112a6))))) (q (q (q (q (w 0x190c5178311062a 0x2dee0548b36862b 0x29b26dec7af14d9 0xc541c78dbd0df6) (w 0x2b042f04dcd883e 0x1df46f64ac19b9a 0x2a45ac8849070a 0x363e6c786b48efb)) (q (w 0xe3c1ce80290efa 0x1a0c31483150712 0x65407086a6862b 0x172410182590dde) (w 0x212403e886d1a1a 0xe3c42980290146 0xc543d085e10c22 0x11ec20f818b1582))) (q (q (w 0x2d411740e19362 0x363c6ac81050212 0x2bf205ac36d0df6 0x180404387e30626) (w 0x17444680cb113e 0xc4a082c823083e 0x190c2f8838914fa 0x32c02d8c83111a)) (q (w 0x107c0828613014a 0xf6070803d08f6 0x386105872b1285 0x20bc21c8b131a71) (w 0x8f40d981cd1072 0x206c398868112a6 0x4163aa88270496 0xa3c1aa84771af5)))) (q (q (q (w 0x185418c888f099a 0x1aba084c86d0c92 0x4260848315819e 0x206c3e787310fee) (w 0x20d412581910dee 0x11de3aa818b0f52 0x2114250845915d5 0xf74167882f12be)) (q (w 0x19ec37b847707ee 0x92c44686810be2 0x1ea441a87550322 0x414413883d0316) (w 0x41601e818b0f52 0x206c3e787310211 0x247c08241098dee 0x4143e88a6c820b))) (q (q (w 0x4244134105807a 0x4143c78043106a 0xc52084c03d0fee 0x1ea437b8109032a) (w 0x42601e88350316 0x3634149847d07cd 0x2b1c1aa888d0be2 0x10c308886d0c2a)) (q (w 0x20bc4c5883888ef 0xa441e83db0686 0xf3456383e108ee 0x185433d89530212) (w 0x206c3e7886d0d02 0x10c41a88270316 0xf601e81050f1e 0x304418682d50571)))))) (q (q (q (q (q (w 0x33c34c8797065e 0x1e5c1c786df0f46 0x188a082c7a70f32 0x1b9437a824b071e) (w 0x32ca084c6d90dde 0x22343008d03010e 0x1f5c3fa824b071e 0x12e450e81090e8a)) (q (w 0xa4c16a8baa8213 0x24ac3a787430d26 0x11de20f824b0e9a 0x14641b5c36b018d) (w 0xf842a4823d03be 0x21b430a8a2f1baa 0x329406784b908ee 0x28740828109019a))) (q (q (w 0x11de20f803d0316 0x11ee125894d082d 0x1a8410584b90e8a 0x33c06684770d8a) (w 0xf40c581050212 0xd6c66f4105943a 0x18ac084c3510502 0x227c66a80af17f6)) (q (w 0x4160828477801e 0x146607b80f909d9 0x27ba156c2ad0ba9 0x62c616462b8396) (w 0x1df661480b48df7 0x17843b0c32f0ec1 0x1ebc3e287cd0366 0x1df4536823d002e)))) (q (q (q (w 0x1a0c49c818b083e 0xf425c81050df6 0x1e9c43f87a28df7 0x287437d492b8f42) (w 0x41433f87188df7 0xa4c41241058df6 0x21c37dcb7d06e6 0x2bc5ec494d97b2)) (q (w 0x4260848bd49363 0xa24f7c0cd0d95 0x3343694ac19aa2 0x1f4c37c80e115fb) (w 0xe3c589c7ab0e6a 0x369a5d5c3e507c6 0x1a62616c6dd019e 0x35cc2a54cdf9956))) (q (q (w 0x337c6d28897031e 0x30b4065805100ae 0xf84340867b1756 0x16b45178ac1010e) (w 0x22342f886010b22 0x1cec014838f1122 0xb545718b409583 0x1efc3c388211b1a)) (q (w 0x18042f88ac10e42 0x1a0c42b8d6f111a 0xe3c51783e507c6 0x252a560c8910052) (w 0x252e1f0815107a6 0x2f52560c18b1581 0x1e4405789f11842 0x62c4488a2f07c2))))) (q (q (q (q (w 0xf941f18b1295c7 0x1bc407089ee9627 0x252c3d187250f86 0xf8c1f28ae31626) (w 0x1cec340867b145e 0x2b8e0c581051122 0x1e2451884211871 0x374a589c88d0be2)) (q (w 0x1bc25a0c6f9019a 0x2eae51889ef93de 0x2d045d5894b13dd 0xe14193828d1626) (w 0xe241ce80af1092 0x1cec340867b1582 0x2c4e0c581051122 0x1e1c410894b1051))) (q (q (w 0x2b045898a2f15c6 0x224439d86810cf6 0xf425c818b020a 0x2b0607086b29297) (w 0x33c06a86df0daa 0x253405280cb00c2 0x185421383e507c6 0x1804711802910da)) (q (w 0x4144a58891111a 0x9c156494d8316 0x20940348b7d16fe 0x388c4a687210bc2) (w 0x252c44686010052 0xf8c3358d6f0856 0x21b430a842707ca 0x9e082818b1122)))) (q (q (q (w 0x2a4034c7bd17a9 0x107c01380b5055b 0x2122013c18b1296 0xa4057838509e2) (w 0x62c0138389071e 0x1ef427f4027820a 0x3c407044f1839e 0x29468b88cd0e12)) (q (w 0x3864468601010e 0x1b7c36a86e11581 0x32c03080cf01aa 0x109c1f283e301c2) (w 0x13c42f0886d0c2a 0x252c01388910cee 0x2d2070c18b020a 0x252c20f80e109e2))) (q (q (w 0x140c0c580270cee 0x9c082818b1296 0x3866ca8b7e804f 0x9c078c4b90079) (w 0x28bc66687f0804f 0x10c3f787f90d02 0x37241c787f50efe 0x9c01e818b0052)) (q (w 0xab44d844f1820a 0xab608284f101e2 0x149c29a82570961 0x152c28084a31b46) (w 0x21b4335838f0a92 0x54402186810cf6 0x28bc1f087f90fe2 0x37241c7877f0086))))))) (q (q (q (q (q (q (w 0x12c63f787990052 0x7fc08c825715d5 0x28c10181510086 0x2c4410586c509e3) (w 0x28bc1f087f90fe2 0x140e021818b0f32 0x11ec5ed80cf0d41 0x27c434287f109e2)) (q (w 0xcf40c58799083e 0x309c05788490ff2 0x12c43bf873b0a06 0xab425c818b007a) (w 0x9e01e8105004e 0x134082c00f0859 0x250411f8a6d055b 0x13c648f8a6c8963))) (q (q (w 0x140e44f89830ef9 0x149e11f8049113d 0x24e433d898b0f45 0x28bc341868107c2) (w 0x12c2342c7a10f4e 0x9c20f818b0a06 0x140e013894109e2 0x20ec23687151061)) (q (w 0xf841ee82cf1052 0x140c448873b145e 0x2d523bec0270316 0x28c59a83850a42) (w 0x20ec41886d30872 0xe241ef83271052 0x20c24a0c6830c52 0x20a441d846d1332)))) (q (q (q (w 0x1a0433d8941059e 0x62c1c78029073a 0x140c448873b0efa 0x28e23bec18b004e) (w 0xf6c1ee8327059e 0x10e449c867b07c2 0x20c43418681145e 0x379c414883b0f22)) (q (w 0x252e03e8a629283 0x250601385031281 0xa43a48cd50169 0x25041c48503071e) (w 0x9c3be818b083e 0x1b3c4c586ca816b 0x28c440477d8d92 0x1ef45ec4881810e))) (q (q (w 0xc9c105877d1102 0x28bc1f083db1622 0x223430080270d0a 0x1a0433d86831272) (w 0x62c2818891016a 0x28c67d88528d0b 0x62c448841f17b2 0x329a051c3890e92)) (q (w 0xa41ed884907ee 0x28c0144749871e 0x62c342838f073a 0x12e401380b50a06) (w 0x33741b740a3807a 0xa41c7888d0c02 0xd0c56b80f11122 0x28c0c583db064e))))) (q (q (q (q (w 0xfc453840b5804e 0xd0c1c08ca70cee 0x28bc1c4838f0052 0xf8401380a3143a) (w 0x62c448818b016a 0x2d607880a3143a 0x80c1ed8c2103f9 0xa41b880871622)) (q (w 0x22441a1888d0c02 0xf6c193818b143a 0xf6c1a18029071e 0x9c05180b5143a) (w 0xd0c3a440f18316 0xf84517838f0052 0x2d450e889101e2 0x12e40c580270146))) (q (q (w 0x36fc3d34027807a 0x28e3d187a10eee 0x1e8c05ac439009d 0x1892078c7a70f32) (w 0x15542f78d8108ee 0x62c3d4824b0c8e 0x17b21f8c0270eaa 0x20bc4af8e17061a)) (q (w 0x1abc0c783f1143a 0x1ea43aa824b0fee 0x1bda1f8c18b004e 0x9c1f88477819e) (w 0x7e21f8c03d0972 0x3c53641f98406 0x63c4af81768a07 0x1aba2f6c7550496)))) (q (q (q (w 0x140c2f6862588ee 0x1443e885910b5a 0xfc4281c0a50196 0x1d540c587a90496) (w 0xfc601e84b9004e 0x191c293c5270961 0x1abc70b85ec8d0b 0x16442d684770eaa)) (q (w 0x1ea412583f10d0a 0x11de01387550316 0x17c44c383431b01 0xfc4446883d0dee) (w 0x62c01387a90496 0x1a160578bb08bdb 0x32c65280871485 0x1f9c2f6805701aa))) (q (q (w 0x1d5412584770d0a 0x1ea4413881d083e 0x9c32383f10316 0x92c281803d0972) (w 0x9c3aa818b0f52 0xea1f8c03d0972 0x1074014447781ba 0x17b601d80df0a07)) (q (w 0x80c5098a110afd 0x26e40288d0500be 0x2ac23b899f0196 0x15fe2f685530a9e) (w 0xa7414582ed1379 0xe041c28c3b0676 0x342bf80b10756 0xc42c246858076)))))) (q (q (q (q (q (w 0x15fc05883ab070a 0x1c01d86851326 0x1c1a189728b0b 0x17c44f46858afe) (w 0x162600485888e93 0x1d262bf87490979 0x12e434280b10b11 0x13722c4c57f0e92)) (q (w 0xf740a482db05de 0x251c2178433045e 0x34141c289cb1276 0x37c0658c5301b2) (w 0x1d2425c84770b12 0x2c42c280070076 0x124c0ff45898afe 0xd0c2208471096e))) (q (q (w 0x4cc54d8b1d0542 0x16262bf80b10b12 0x292c1c2833d14b1 0x1a16006803b138a) (w 0x1fe23bec89f0afd 0x106c3f748498836 0x25060048bca9103 0x14d43bf494d913e)) (q (w 0x14b420d84570fe2 0x218431a885702f2 0x153c12c85c90b96 0x106c35044578aa6) (w 0x13742518457031e 0x295c6fb893b0292 0x26e423b888113f2 0x714502820300a2)))) (q (q (q (w 0x34144cf8b8f1396 0x80401883850712 0x1a1418d877d005e 0x16242c2803b0162) (w 0x1df402f87490afe 0x2c42c489f3129a 0x3744707441b8afe 0x4cc058800d000e)) (q (w 0x2c741d183510542 0x2a6c00485890076 0x106c25b857f0836 0x106e20e83d68747) (w 0x106c25e81250bd9 0x106c0e685ec8837 0x12f44788a0a8837 0xe8c33b81bb0836))) (q (q (w 0xe8c0578bd48377 0x217a0ddc1bb0686 0x10d220dc1bb015e 0x13fa22bc03b1186) (w 0x12f223bc1cf068e 0x2f541a38cad11e2 0x6ec42f83a31326 0x4446fd41bb8836)) (q (w 0xec1f6854b0966 0xb3220dc4351526 0x9a41bf457f807e 0x2614512458584da) (w 0x2c1425945898222 0xec1f6854b0b12 0x328458544b38376 0x10d42c4c2eb01ba))))) (q (q (q (q (w 0xec1f683dd0966 0x12c47744b38376 0x2f5406583dd068a 0x252c4b94685815e) (w 0xb642a28a0b0a66 0x234446783b705de 0xe8c01d83ed07ba 0x282c0308ce48e93)) (q (w 0x2afc1758b0a8efb 0xf742598749086a 0xe8c01d83ed0d0a 0x34c37c42eb8376) (w 0xbac342c03b0967 0x8040c4889e85d7 0x2f54084807d0f7a 0x6ec175885f015e))) (q (q (w 0x287428141bb8746 0x217c1ed835b1616 0x9fc14283c685d7 0x267c01d80d905d6) (w 0x1d26217803a85d7 0xbac1db8a410ef9 0x12e43a480dd119e 0x217c0dd83a30076)) (q (w 0x2b5c28142eb9412 0x37c21a885f07da 0x17b23a4c03b05d6 0xe8c3a485ed8962) (w 0x2ce401f474990be 0x282a01fc489059a 0x1d223bec013002e 0x36406e828b007e)))) (q (q (q (w 0xbac21a83eb07d2 0xaa442f803b0376 0xfe1d1877d1412 0x17b2175c4330075) (w 0xef41f483db0682 0xe8c3be8a09007e 0xfe01d885f0376 0x24da0ddc0a917ad)) (q (w 0x32b4024805d047e 0xdb40dd8343113e 0xfc1d180af17aa 0xd0606989f4807f) (w 0xfe01f84338076 0x267c2818a1d0961 0xf72281c85f0746 0x3742f6c4bb1c2a))) (q (q (w 0xfc281889f0076 0x43c11747498746 0x229c14581ff022a 0xfa421783850536) (w 0x37c06c874907d6 0xfc01d80af0306 0x2c923bec50306da 0xa2c14d8485107e)) (q (w 0x16141f683eb07d2 0x1df41d58c3b14a6 0x1df6281803f0076 0x14ac28085491091) (w 0x26b412c85cb10ae 0x154c06e803f0976 0x280410583890a9e 0x37c4dc8435075a))))))))) (q (q (q (q (q (q (q (q (w 0x140c01d8a5313f2 0x734474483f8efa 0x230c4244881913e 0x10bc1c2829b11d3) (w 0x60c05789f30076 0x1df441f850306da 0x12dc01f4503807e 0x17b2281c5030efb)) (q (w 0xec44f80650862 0x19601f85030746 0xd02175c2eb0a05 0xf72032c03b00ca) (w 0x140c01d877d0b12 0xec218806510be 0x10c43a440658a06 0x21221a0c5030076))) (q (q (w 0x229c1008c9f14ee 0xcf4440828b14ba 0x2d644528381195a 0x27cc42f82eb015e) (w 0x19428183a30076 0xfc1a089930306 0xef420d803a807f 0xbae01f877480cb)) (q (w 0x103a1a0c3ab0b09 0x2e607280b91162 0x34c37789330d61 0xec06f89b901ba) (w 0x144175895b0eae 0xde401d80df0196 0x1c9c25c84b71382 0x39601d83ad138a)))) (q (q (q (w 0x113c24884b90355 0x374072810f0226 0x39601d88cf01be 0x1bca0d5c2d91181) (w 0x215c70c42d981a6 0x11cc4ad82590b96 0x17b4017847105d6 0x26b44e080cb06ee)) (q (w 0xe242a9854f097a 0x37c4dc80dd075a 0x6aa175c4410076 0x32c1ee834500be) (w 0x25d20d5c2eb1382 0x2c1c0d542eb86f2 0x233c01d89c505d6 0x6ac468881e8357))) (q (q (w 0x27ea072c9d901ca 0x6ae0068013002e 0xec06980e513e9 0x207c3ea866e81cb) (w 0x23a2175c03b07da 0x39417589f30356 0x234422b40e58076 0xec2c2868507da)) (q (w 0x186401d42eb81ca 0x6ac22b8848868b 0x39607282eb13e6 0x217c50789d30e45) (w 0x2acc01d80e51412 0x217c50789d3086a 0x39601d80e51412 0x1f5440f8b9d0df1))))) (q (q (q (q (w 0xbae0538b5c8357 0x34c21bbc57d0195 0xd1437c43a388ea 0x10cc01d83a901a6) (w 0x107437240e581ca 0xec06980e5068b 0xeb61f6868481cb 0x13e220dca530689)) (q (w 0x107629d8a2713ce 0x10ca218cd310d51 0x1dba1d6c03b075a 0x1dd222bc6951a62) (w 0xeb420d4503840a 0x39601d80d301ca 0xec0728a470779 0x106e06986ee875b))) (q (q (w 0xdfa2a7c1950d19 0xbcc03245538576 0x23441ed83430676 0xec34283ed119e) (w 0x2742032c43301ca 0x3941f689d317c2 0xec1d585851876 0x4f460c8c5c85e7)) (q (w 0xb1468385150456 0xb6c02683250a92 0x3241be83dd05da 0x2764220899f007e) (w 0xf6c70e83ad01ba 0x30ec2c280e50d0a 0x194179803b0756 0x271c1ee403f8866)))) (q (q (q (w 0x1a141d68ca1007e 0x30ec2c282f301ba 0x39401d80650756 0x1f24145403f8866) (w 0x5c5e74065902a 0xd12064c26f04da 0xee01f803b01a6 0x1b4a01fc0770101)) (q (w 0x256c3ad4077840a 0x29c05688c081cb 0xc40168384827b 0x227c1c282a7058b) (w 0x286c21442ed815e 0x22ea179c03b01a2 0xa04203432580a6 0x30d4214434584fe))) (q (q (w 0xdf601d830d00a6 0x29341d6c3271461 0x10c1f08831096e 0x12cc50d87f9068a) (w 0x10ce259840b01a2 0xec08e85a902f5 0x16a62458b388b13 0x30e22f6c92315d1)) (q (w 0xd1c0e94619851a 0x30ec64385368cdf 0x1b5a342c3fb07fe 0x30ec4f4472380f2) (w 0x14dc23284f68e93 0x13e4110866e8efb 0x19be540853b09ee 0x20c23bec77d06fd)))))) (q (q (q (q (q (w 0x12ec0fa48159462 0xec56241f58a7e 0xec1f0828e907f 0x10c25988090616) (w 0x10cc41b87ab0abe 0x102a424c9970867 0x10ce219884901a2 0x1be2424c18b03a5)) (q (w 0x217e40f843317a6 0xe241f08043192d 0x217c21988090f56 0x38c1e544338076) (w 0x102c068843281c7 0x28c4378440b90be 0x2bc5e744338086 0x1b9a42fc2eb0702))) (q (q (w 0x217c440c3270866 0x22961f084b70cee 0x229e20584010462 0x1a82440c8810bd9) (w 0x1e643f787f30746 0x21b421986490fee 0x217c193803b0086 0x8c406e88810cee)) (q (w 0xfe41fe83e1114e 0x1bda1d1c40b0802 0x1e62440c6df0ab6 0x2202453c7f70ab6) (w 0x34943d248e98802 0xa7444949139226 0x102c47483a2853b 0x8c448b88a48747)))) (q (q (q (w 0x20bc51f86ca9127 0x223451888b71002 0x309c51748a58076 0x2292499c03b0fd6) (w 0x309c64b494d87c2 0x25d601d87990fd6 0x33448b83e1129a 0x217c4c1c327129b)) (q (w 0x10c44984b70cee 0x1ba2449c3a30462 0x10c44688b71bbe 0x10ca4c2c9170076) (w 0x245c4c28567064e 0x224c1d183e10dce 0x2004563882a930b 0xf844468a31116e))) (q (q (w 0x17b419389170076 0x262e02184050806 0x2b0c14d8ae11265 0x10c1f0898b0fda) (w 0x101444983a3122e 0x2532449c40b130a 0xc9c4c283a30086 0x8c4449867710be)) (q (w 0x2f3c03c84fe8747 0x170c37948938702 0x82c06686c6929b 0x262e13f8b50930b) (w 0x10722f3c0b10bcd 0x19dc05c84f903e6 0x22c4461848517e6 0x2e628485371876))))) (q (q (q (q (w 0x1df44c9c35d17b5 0xe8c05c85090efb 0x2b9c5ed49978816 0x14244cb89998cee) (w 0x265e20583a30172 0x32c427c83470dad 0x2b0c2428bf30cee 0x30ec4588231132e)) (q (w 0x102c1d185090a6e 0x15742b087a48747 0x2b9c4618bda8daf 0x102c37684b70cee) (w 0x265e06f898a8ddb 0x2122376c3a30dda 0x20742ab84f9068e 0x19408a844b1246))) (q (q (w 0xec1fe83f91186 0xdfc235885e80cb 0x26641188993068f 0xe8c376823100ca) (w 0x1961d189970816 0x194376c0d10745 0x15a406b86c480cb 0x10cc3fb87eb0ec6)) (q (w 0xec021886d0cd6 0x124453a84dc8ad3 0x171c2ac8cd69093 0x21240d281a110bf) (w 0xf8446c88c30ad2 0x31444498327132e 0x14442a184510a02 0x8c41d1840b00ca)))) (q (q (q (w 0x13840578c2a8ad3 0x11441d184b90ad2 0x29322b4c40b00ca 0x22944994347868e) (w 0x24541a3832701ae 0x8c402183e11186 0xe8c2b4806508a2 0x1961d189970816)) (q (w 0x5444af85591001 0xd1e01d82310e76 0x15a63fb85590fd5 0x1372032c6ed00c9) (w 0x1b0414546ed8342 0x19dc17a848508ca 0x30ec29b866f14d2 0x8c41d180650a12))) (q (q (w 0xea446140658816 0xc9c25b88888747 0x2741f089170866 0xe8c1b1898b0796) (w 0x1b9c032840b1196 0x13dc0a88bb48753 0x12e419385010e76 0x1a0451888710cf6)) (q (w 0x20045c882310086 0xe9c363820b0076 0xf843fe88070f36 0x245c20280650712) (w 0x10ce20583a90802 0xeb649183ad1021 0xf8402189170bed 0x102c21984010076))))))) (q (q (q (q (q (q (w 0x25d2219c3a900ca 0x101421987ed074e 0x10c1f083a90802 0xe8a1d4c0650816) (w 0x102c03286e91196 0x10c1f08e110867 0x119603283a90712 0x2bc0d98a490ec9)) (q (w 0x14044dd84fb010e 0xf845188871064e 0xec40087fd0086 0xe9c40386c70416) (w 0x1941c487fd0f36 0x101420083a91226 0x17da337c40b08ca 0x244c2fb46c18076))) (q (q (w 0x10c1f0866f0076 0x24ca2fbc3a900ca 0x10142fb87ed074e 0xea448984650802) (w 0x194205804307c2 0x11965c982588753 0x10ca2fbc4ad0dd9 0x236a219c3a901a2)) (q (w 0x10cc03283890086 0x3442198dab0076 0xd8c5ed43a98752 0xea428480650756) (w 0x232c56144338816 0xebc20584330cdf 0x101a032c0650752 0x9ec13e8d270682)))) (q (q (q (w 0x1940c180c88683 0x1eaa032c36d0462 0x28c21d4c83d0ab6 0x734451440b9122) (w 0x65435844338c36 0x224e03286dc8ddb 0x1e42451c4f50479 0x11ac6eb48d980ca)) (q (w 0x28d420e48db86fe 0x32442458d74883b 0xb5418783249247 0x34843d187a50d32) (w 0x47434a49338076 0xb541be49758d4e 0x7240ab871e9327 0x2e020e4c23d047e))) (q (q (w 0x264c34c4999923e 0x2c450249938f46 0x102c3c4499f8266 0x10cc43189828817) (w 0xc9c25c840b0966 0x1941f083a914e2 0x12dc33b8a210df2 0x10ce51888008817)) (q (w 0x1a8a4c1ca1b1029 0x28bc01d8b8d08f6 0xe2429784dd1a9e 0xc9c52684ff09ee) (w 0x286c33b8b9f1306 0x33c4c949838076 0x218c03989830f36 0x286c1a284b907c2))))) (q (q (q (q (w 0x101c17a82f1050e 0x12dc33b8a2101a6 0xec20588d90df2 0x73405786869307) (w 0x34c1a2898305da 0x12dc33b840b11b2 0x6cc4d142ed8df2 0x293427f8577171a)) (q (w 0x1d9421983270d06 0xec33b879b0ffe 0x34417687f88817 0x2f4c2f642ed8df2) (w 0x2052343c3fb07fe 0x20561d483e110c6 0x112c3438a1d064e 0x12ec40a444b8976))) (q (q (w 0xfec2258a71064e 0x228c46d444b943a 0xf2a343c0650f22 0xd143438363019a) (w 0x19437c87910896 0xea406688a48d0f 0x29c41938a1d10c6 0x112c25d86871442)) (q (w 0x1be403283e10f22 0x121414d81f48753 0x17b461d84ef173a 0xfec1ff83ab0d0a) (w 0xfee235837e83eb 0x1db44158a7f0d95 0x174431a804f0f46 0x2024213861f0c2a)))) (q (q (q (w 0x10dc50d823f029e 0x218c039803b0712 0xecc0fa83e1143a 0x12ec3c883fb0076) (w 0x19417686f90752 0xfee03287911146 0x1a8c16a8a2d0649 0xc9601d88011006)) (q (w 0x9640b982031b75 0xbcc30f85d10b5a 0x347424383251906 0x22740a781591266) (w 0x8fc0d78d210082 0x286c06680cf047a 0x2e7c0d7c03b00e6 0xa1c1f081f50f22))) (q (q (w 0x28420e42f390c6 0x1e441798a4b0846 0x6ba050c791143a 0x6be5cf8a1d10c6) (w 0x1441928b5702ed 0x8fc69080cb029e 0x1cc01d80cf015a 0xf840d7899f10c6)) (q (w 0xe2414381f51436 0x101c3c880a10076 0xd1425d83fb1442 0x1be403283a903ea) (w 0x1be406887f905da 0x200c42083248143 0x7d633a8998835f 0x28425e80650f22)))))) (q (q (q (q (q (w 0x2b4c18040a185da 0xa1e01d82d51462 0x280a176c15b01f9 0xd8c52642f3840e) (w 0x4743b7432586ba 0x36c440443459046 0x2be45138d148753 0x35aa1fdc35d06d2)) (q (w 0x156c1d643ff80ca 0xeb63f6881d0f3e 0x101e01d847b0d4d 0x165a20ec03b0d05) (w 0x101c08e841d0aee 0x15542f78286880f 0x101c3d1869900a6 0x219a143c03b07c2))) (q (q (w 0x1a8408e818f118e 0xa1c3cc8de30fde 0x1ea423d86ae850f 0x36406e895b050e) (w 0x2841f083ad0746 0x218c25b80730076 0x220401d83ff0972 0x28c437344078db6)) (q (w 0x12ec43189130de2 0xeb41d185ed064e 0x101c1fc83fd07c2 0xe8e05084bb10c6) (w 0x13fc2de808715e1 0x28c419385911376 0x1bc4211c03b07c2 0x1bdc36f8677040e)))) (q (q (q (w 0x1b9c1f083ad1226 0x2841d1840707fa 0x159a1d1cc710db6 0x18547088ddf0712) (w 0xc9c6bf886d1006 0xeb601d89171462 0xeb44158a8d1001 0x12ec03943ad840e)) (q (w 0x1b9c01d83e1075a 0x159c35e43ad8dee 0xc9c33e8389073a 0x1ea43cd87a51462) (w 0xf841d687990f46 0x2745a643ad922e 0x12dc1d183ac880f 0xc9c52743ad8db6))) (q (q (w 0x112e01d8a31145e 0x15403683950ba9 0x22840f68479084e 0x16cc17988b702f2) (w 0x17242e585cf10c2 0xec103811d04b2 0x15c5b0866088d7 0x42c5148a8b00b2)) (q (w 0x137424886a90296 0xf84235818d031e 0x1cc17a82f105ba 0x20bc01d880f0e4a) (w 0xf8422588210f46 0x1b9c48b83e10816 0x262c25c87b107fe 0x28433b8ae70812))))) (q (q (q (q (w 0xeb41d1891707c2 0x293c6fc414b8db6 0x23944018433064e 0xec48b88070ffe) (w 0x1b2c06a86a88817 0xc2c5bc863b032a 0x20844158475040e 0x102c225882f0f46)) (q (w 0x262c373803b122e 0xf841d183ad0296 0x101c1e5414b8db6 0x182441f8c3907aa) (w 0xc2c56386151202 0x52a1d1c03b05aa 0x474179414b98e2 0x170c3ff88510b96))) (q (q (w 0x200a1d6c207151a 0x101e01d88071afe 0x20ac51886c115a1 0x102e1038a8d0fe6) (w 0x102c219ca851069 0x245c1f084b7080e 0x232c561829b0802 0x12ec03980a10296)) (q (w 0x21ec3b7429b8076 0xa6c3b98765096e 0x100448b84bb00e6 0xa6e01d80a10296) (w 0x102e3f584231001 0x16f443389a30d4d 0x373c143861f0ba2 0x33411e80cf0366)))) (q (q (q (w 0x284200891707c2 0x102c01d820700e6 0x100448b8405040e 0x12e433b80a11196) (w 0x150c6a784dc850f 0x1abc27b84ff1962 0xdf419383030712 0xb54518828f145e)) (q (w 0xa1c3fb882f100e 0x245c1f084b900e6 0x2bcc0a588cb0802 0xffc050829b0cee) (w 0x21cc6ef42878076 0xf844ad840b06fb 0x102e01d8677122e 0xeb43f984231055))) (q (q (w 0x10cc33b83e1040e 0xa744cc8073080e 0x10141f082870816 0x232c5618401122e) (w 0xa6c050814b07fe 0x2e544dd42878076 0x1db45188327145e 0xf8414387630eca)) (q (w 0x232c2008917080a 0xa1e01d80a10296 0xc9c51783890bd9 0x1e6401d87a31462) (w 0x108c066895a8537 0xa6c3cf86770f46 0x245c201840507c2 0x10043cd875b0f32)))))))) (q (q (q (q (q (q (q (w 0x52e050814b050e 0xffc0a581f510c5 0x2fc405f825c8297 0x293427f83cb03a2) (w 0xc945798bdb146a 0x232c46184bb0cf2 0x7d605083ff0296 0x1fac06d858f035d)) (q (w 0x1ce01d84b700e6 0x6be63585db1971 0x1854143c03b10d9 0xec48a837c8537) (w 0x35c25b83e100e6 0xffc0a588cb1186 0x2122039c1f50142 0x102417882f51b5e))) (q (q (w 0x19dc19284bd15e6 0xa7605088cb1186 0xffc0a581f500e6 0x52c068814b132e) (w 0x9040be825c80e7 0xf2c52684f300fe 0x6bc57380df1316 0x1cc25d84b90cf2)) (q (w 0x5f6050814b07fe 0xe8c3b682510e9d 0x12dc0d78c5f0a1e 0x37c633898b053a) (w 0x2841f0817d18c6 0x35c1ff80730296 0x1ce0a580d10296 0x32a05cc3ab0171)))) (q (q (q (w 0x50c21f414b94de 0x2f6c1b183fa82fb 0x1cc05c850907fe 0xc945ed41af8142) (w 0x262c05080730a12 0x9066038dea83eb 0x6bc1d9877d03e9 0x28403985090172)) (q (w 0x289c110892c8173 0x232c17a8b1b1162 0x14241ff80b90a8e 0x2dda05cc0a100e6) (w 0x232c58d85370912 0x232c56184050a12 0xffc03980b914d2 0x12dc01340738142))) (q (q (w 0xc8205cc03b0bce 0x12e444880b90762 0x1e043c787770ab6 0x156c41f8b3c8173) (w 0xec185878f0eee 0x1e1c25d873a835f 0x1aec105863b151a 0x1e2c18581af0762)) (q (w 0x1e043bb878f0172 0x2b0c3c482d50076 0x1e143bf88930802 0x1cc050806507c2) (w 0x6be50e80728173 0xdec3c040b98172 0xec3c7818b0ab2 0x19403980b90142))))) (q (q (q (q (w 0x7cc47e40b9835e 0x14dc2428bf30cee 0x10145618b1b1162 0x2e428480731126) (w 0x287403287850142 0x21c1c1407380e6 0x156c01d8a4910e2 0x9a43ca897f0492)) (q (w 0x4c00b8a2b0e02 0x140427f81b3001a 0x1f44137826d09ee 0x10bc07184088143) (w 0x9ec13e82790b0a 0xd0427b85090142 0x1cc137826d0ef6 0xc94642406580ca))) (q (q (w 0xdba039c065149a 0xec21540a18076 0x38e01d84268173 0xf520d7c03b111d) (w 0xec21441f58076 0x9ee01d842484d3 0xdd214ec03b06e5 0xec1b843218076)) (q (w 0xd0601d889a864b 0xbfa17ec03b05f9 0xec17d42ff8076 0xc0601d830085f7) (w 0x18ea1b7c03b145d 0xec52443718076 0xdd601d887086e7 0x1a021bdc03b0b21)))) (q (q (q (w 0xec446437d8076 0xe8e01d85548707 0xa621d6c03b0ca1 0xec23e42998076) (w 0xf5601d8a7c8763 0x47a16bc03b05ad 0xec43a411f8076 0xffe01d89a287f7)) (q (w 0x2cd2201c03b10fd 0xec43444078076 0x108e01d8c8c8817 0x1c12147c03b051d) (w 0xec45d44258076 0x10a601d873a884f 0x190a20cc03b0831 0xec38a442b8076))) (q (q (w 0x10ce01d8aea885f 0x377221fc03b11a9 0xec6ef444b8076 0x11e601d8d7e88d7) (w 0x5121e4c03b0791 0xec6fc41458076 0x13be01d8d0288fb 0x250a287c03b1aa5)) (q (w 0xec46645558076 0x62e01d818a8b23 0x9a2cbc03b16c9 0xec23d40278076) (w 0x16ce01d892a88f7 0xf22e5c03b0df5 0xec308403d8076 0x131601d84c48b9f)))))) (q (q (q (q (q (w 0x2c422f6c03b1109 0xec1f846098076 0xfc620086f48077 0x1574419815f1075) (w 0xfc61f8883a8c23 0x18d63e68819168d 0x1512039c9d300e5 0x20ea31ac5130c6a)) (q (w 0x137231dc3f118fe 0x190e1de8c7d1a6e 0xeda31ac2810c69 0x18d463e86430a9a) (w 0x1f3441d83f10c76 0x9bc55e43f19032 0x1424255828b0a9b 0xa7231ac8d114d6))) (q (q (w 0x314427b463b8c02 0xeec31a84b28c87 0x7160e28de88ca3 0xa7233ec2d51789) (w 0x1544048811d11ae 0xef431a87d48d03 0x18d63288c3b063e 0x10d2341c3270641)) (q (w 0x10d231ac6510c6a 0x14da328c635076a 0xed4285865109aa 0x6ac26ac3f10c6a) (w 0x142e4ed84dc8357 0x13540d580d3081d 0x50c25a84dc8357 0xaa42bf41438216)))) (q (q (q (w 0x103e05780ab0553 0x32c018802b0599 0xac6fa82a88057 0x37406c822b081e) (w 0x14fc28684b70286 0xeec18f84890a6e 0x1f5440f81ab13a6 0x1c3a015c4d507e2)) (q (w 0x14241fc83ed18a2 0x14dc24488c28287 0x15340a183ab1876 0x37c01541438a12) (w 0xae1f884d50286 0x1f820d5c5ef05f9 0x19b2154c2d51a36 0x31dc11f82211196))) (q (q (w 0xb44a042cd84ba 0xe5c1cd85de805b 0x103e0f1822a863f 0x12d616a8151084d) (w 0x2e226ac0d10de9 0xa94238450d9172 0x1bd2152c4871676 0x70c686457f81a6)) (q (w 0xcfe054833e8c6b 0x192413482e90995 0x14fa188c3110c2a 0x122458b41418282) (w 0x9a2328c53f0a76 0x123a182c30507ca 0x32a4696448f97e6 0x33437a466d8422))))) (q (q (q (q (w 0x1a600480688d0b 0x20ea286c50d082d 0x1a1e1f084a30a96 0x1b062e885ad1ae1) (w 0x15221b3c367018d 0x240c17f46fb9776 0x2b32382c30b0172 0x184441c470f86ca)) (q (w 0xc344db46118ab2 0x17bc61c8ac90d32 0x1c5614983210bfe 0x19ec0a78a9501e1) (w 0xe3c2f5823f0f52 0xc343d582b90d12 0x10c3bb81e10f36 0xf8414983cd05aa))) (q (q (w 0x25b4348473b95ba 0xa4c16a87150e76 0x1c4638889f08d23 0x1a6238ac38f13ad) (w 0x5fc230473b861e 0x1df603d897282ff 0x3ea3c2c32f0d21 0x7fc0fe812f0396)) (q (w 0xcbc34887a28f63 0x19ac2fc829c902b 0x212602189d4907f 0x1a44673486780f2) (w 0xe4c41f852a8d23 0x140428487a901ca 0x154425d8c1109ee 0x26435e808706da)))) (q (q (q (w 0x1eac43188670e12 0x1e8c34883270cf2 0x339a295c8630f32 0x218c29587a70f0a) (w 0x8f2295c7a30f32 0x30342be46918df6 0x1e92295c36d0a56 0x12ec25c87a10d3a)) (q (w 0x20fe1c886fb90c6 0x219c1b6891f1611 0x10c3bb852b10c6 0x1af4043883e90d3) (w 0xb3c4f6483f8132 0xc842ff85ef19ea 0x12e43d08c110f4a 0x25cc193883f0976))) (q (q (w 0x219c043836d0e12 0x20fe29583cd10c6 0x104238ac7150df5 0x1ea44e083db0a12) (w 0x1c54511838f09e6 0x2ec3cd86790df6 0x90c5d680cd01b2 0x21a441f815b0afa)) (q (w 0x218c043836d0a56 0x1dda208c0430eee 0x1e62295c043143a 0x1c241b68785020a) (w 0x10443d188670156 0x10c4e646fb8f4e 0x356c18782fc8e2b 0x1e6c2f780dd0d32))))))) (q (q (w 0x2fa42cb483f8bfe 0x2cbc185816f1392 0x17a417e416f8aa2 0x34040b7883e90d3) (w 0x4b415287a90726 0x1cf404d86bd010e 0x1e6416a844102b6 0x1ddc3d1836d020a)) (q (w 0x1e8425b87a50086 0x1c5402684df0df6 0x219c20880ab0e12 0x219c384879f1166) (w 0x10c3bb84110156 0x10c3bb84111ad2 0x20b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,297269463525507078),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,45195780318025012126042923592379932686),(18,1324114368627269655),(19,74961887142613322904313953),(20,117660630597718),(21,136905372737650),(22,1089990971020664967),(25,68915671629080378624761991),(26,119311374540951),(28,891813343278465159),(29,9150620989088540393569),(30,74962256289190918019350625),(31,954879131560116373),(33,516155),(34,128103306305670),(39,1630361895557619754),(50,133605495619799),(52,8486470648443270512787),(57,569521335145023207765188346050),(59,1134990673343619127),(63,14429921343),(65,34760233285634986286137366),(66,133605361377482),(70,117660227911766),(79,100616656593031),(80,1540279456911474758),(81,896341736941069071388714205231),(90,13355960682153648021546),(92,1585337444088873040),(97,14942272563558670942214),(98,19797934114),(100,133603750527158),(112,465525387628749518235464580135478538813474),(113,1585337444088905816),(114,9150449851754151936057),(115,136352395042936),(120,109416715881145894529663018),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,124804368777350),(129,26911473698),(130,864774147422027839),(131,873793445264703622),(132,73148498570861897797746822),(139,1026919682631073959),(143,27717009467),(145,1324087980348203014),(146,102816284008587),(147,6125540270296251815459789973307426),(154,14161174670),(155,1035923583082487942),(156,139102919409821),(158,138552894742666),(160,75264487744112721684529319),(161,9335174031211086225629),(162,869295341987176495),(165,8265006132368071917718),(169,54979474079787),(170,163834346553387),(174,95669055742090),(175,139104932995265),(176,8707700969090300878986),(186,8855306450726129352848),(190,76473745663680668939722921),(191,7261357683982152167595585436925958),(192,9335133471322756522159),(193,13087727702),(197,136352395354240),(205,11142315338119512449041),(213,233651590217742),(215,1585329197751664657),(216,1035933475129811008),(221,8486488680434569994374),(222,1378133375436873746),(223,4206308040657774854162),(226,73449032767664997121982584),(228,1094500066327388328),(233,837769598330101906),(234,1089973376620331187),(235,1089971177462849682),(236,1089973376486105234),(238,1117019166458519654),(240,15101067328),(250,1558296054712647754),(252,824256598410469415),(271,869297544836251801),(276,9187577559522083152025),(282,1089991520709369995),(288,76473745663674068514472104),(290,6711361570),(291,1581152),(294,1121528811319910573),(295,139104060448987),(297,968376736571383955),(303,9335174030111037399213),(308,1585337444088905808),(315,14794739153262386675778),(317,1585320401323098192),(323,27717009470),(327,576514084792041534),(332,100957333674372041076719688),(333,23690477630),(334,1540279456911376406),(337,126458200129735),(338,616563963369094313988234461318),(339,126457260597382),(340,100953792403915795887382542),(342,1089991520709599371),(344,108816532174566936611143718),(348,3247018815225808371782),(350,74961665925842512922214550),(352,1121514518809747640),(354,118761685377159),(358,9335174003719671251119),(360,2028466291749552949036331521163270),(361,837769589873303595),(363,55497419007053436558229601451265015874),(364,16107970672),(365,13691871370),(373,133605160050835),(374,7158178969948368552070),(377,8539496120686536751460355525763110),(381,183623811153990),(382,183623811153934),(383,183623811121166),(384,183623408467982),(386,1585337444088897613),(388,121198982830933380784816194),(392,15200693639617891115056),(393,9150666047630171045977),(394,136349978918928),(395,1139534415481422026),(399,123314123386405014953541657),(400,1540278906820018198),(402,1540279456911474710),(404,1139544311555612853),(408,8412728726838417309849),(410,950361788171845811),(411,916177787583101432530488442964),(412,118209782366271),(415,972895731307700371),(416,1020099166546597742856454520880),(418,8855473083357954695207),(419,9150593962542637735979),(421,1089990970954121427),(422,981902380739747986),(423,1089988771796639890),(424,1089990970819895442),(427,113652751997893262736949304),(432,102816686727315),(435,120960843423901),(437,134704940097693),(439,576514084792107070),(440,36574175471427284195803161),(441,4722645736836559159318),(442,4722911482202137542712),(443,963870386017124491),(445,28992077886),(446,27918336062),(449,28723642430),(460,193522167455817),(463,2434136767347830231678982132613144),(465,28455206974),(467,8412692696941886718105),(468,138554573062273),(470,35063091961364546388115530),(472,183624683593798),(475,9187505493132019597506),(476,9187505488733100589209),(478,8892357587952331268290),(479,9187577554574884929689),(482,1117015867454570648),(484,21270102386405180730532719012201644094),(487,14698561629),(490,1504321037227180112),(491,100615448510550),(499,30226576990133590396829762),(504,1121529364297293938),(509,576514084523606078),(511,767588415002580706571346960434),(513,38689869460746876463071270),(515,4722888963654916128830),(517,4464634536726706651192),(518,4169450602750603173935),(519,9039769388963176186008),(521,316947410253454002462005059606),(522,106394622413788642609471575),(523,11806492703664302841873),(524,66524816007216),(525,15436882022),(526,28186771518),(529,436884901674221593),(530,12323244746403310125070),(531,24181246789665060838260750),(532,12483674158),(533,544988887132012606),(534,1089991520709853330),(535,38689869460746876731506730),(536,13577452218726092701761),(537,4722645732437975711782),(541,916111901088998416896095567906),(542,16980475997),(543,4722830383871055749134),(544,1982691),(549,106394770402076797124477025),(555,111230030661435568656228406),(562,792356585258758943291015151664),(563,9150593986187239162008),(565,106394622792095409355104348),(566,138550947733547),(567,1040449725516800150),(571,1094498968694874259),(572,544997681681326127),(573,576496490189807633),(574,38690090848697359949873208),(575,540489686490611746),(576,1621361844068098120),(582,5132066197314019215469570044534936),(583,8855486620552029077654),(584,74962293209714411527602344),(585,131957033476281),(595,500915750973232424705161973518060919259202),(596,200118633341004),(599,139102986543277),(600,8929210537654112149638),(601,2064609),(602,264946674421225919051377008654),(610,316949224232501751111798472760),(618,16241926258),(624,132504104657065),(631,103371644061172647422779414),(632,873801144329429126),(641,1135007166018035737),(642,61579966644258),(643,204517216788564),(645,4888645092303967519637040748986520),(646,316941969755170285812619534353),(647,1504255606821888014),(651,1139547061408899245),(652,203417369329699),(653,9298262511619103187123),(654,9298276039463032750258),(658,911162559004888571988586995760),(659,8929210522810436378758),(660,8929061902373466005673),(661,1094480274848743487),(666,13355929156955920621615),(672,1116992773615525945),(678,16376553667),(679,702640714290831409),(681,972895731106586825),(682,4722911475605067776056),(689,1751936541212688390),(690,2973999),(691,118761685926041),(692,1117015867520983130),(693,91277699689437103546294314),(694,26039058466),(695,842269347720290438),(696,1823994135250616326),(697,1842008533760098310),(698,27448344610),(699,3449143),(700,316946806048744554688426737712),(701,14698561611),(702,963870386017198219),(703,16242188402),(704,9187564045973885362352),(706,14497276099),(707,3547409),(708,38689426536200734379425806),(709,26374602786),(710,8892357580805304238225),(711,1531947),(712,188030850195478),(713,27112800290),(714,12550791341),(715,38689795660256485415977008),(717,3285287),(718,3350823),(719,477436539975327778),(721,139104597450929),(724,1121528812863414441),(726,3547439),(727,3219763),(729,599232499332878117772695420966),(730,97318457401482),(731,153521491862228812826698629134),(734,3547447),(735,1116958682111197208),(736,3350841),(737,1441214007528063023),(738,76473745663674071534739650),(739,1008905284121591904),(741,103372086837060417840930838),(743,576522881220673598),(744,3547457),(745,3187015),(746,247613398103517356855681761286),(747,3252597),(748,15906463915),(749,139104597442737),(750,14942313105852063088706),(751,15052993570294320398402),(752,1035908187906162790),(753,118207567044679),(754,1089951383434608754),(755,972895730502393991),(756,3023183),(758,38690090848697359413002288),(759,3481935),(760,3514703),(762,3187027),(763,9335137996364538454189),(764,3383639),(766,38689869460746877603864623),(768,3514711),(771,623997044361407791257462661287),(772,76472675234545006165868600),(773,3416411),(774,2974043),(775,3514715),(776,1089977221353717857),(777,1080944184179867760),(779,8265105217604838694970),(780,1504311684130103376),(781,1099011914909311159),(782,1139544861982859477),(784,85771705991302),(785,38689869442725882091987006),(786,16643981328),(787,35063091988392191935791142),(788,3449191),(789,69520134534379144305860742),(792,163354646046384696539016463816118745096239),(794,968375087236817043),(795,12953452601),(797,1932092624492609558),(798,1089998668676251814),(801,134156728017106),(803,1116972981198831736),(805,1094498968963571890),(806,73450582456316567458594962),(807,16980344949),(808,616566985757439349450776002744),(809,139104395952301),(810,3383667),(811,2353044269853599608671035514503206),(812,35063092006408789468790858),(814,11437499272096421175334),(816,80273610948714),(820,2064577),(822,9187564043223428407462),(823,1139532215182966941),(824,846818694760842776950768074774),(825,31133418919791602235334678),(826,14429839495),(827,1884387),(828,1859759),(829,3416427),(830,32644945142686766466457614),(831,12550856851),(832,21435890738124688206222996670974730254),(833,1540347076876484630),(834,16241598578),(835,133048558264413),(836,12322906983029065572432),(840,9335142493365686681746),(846,34155954870290006558629910),(858,684627416971264024),(864,8782736489774992637549300444160014),(875,131954281291873),(886,1134986278518399025),(894,783706608773414958),(896,819735405792378934),(898,4722875442959758180366),(900,864771402066083904),(903,16980320469),(904,8486326530506415587471),(908,981864992377716826),(910,1008886590141939808),(911,1026919683100868776),(913,102266997989527),(915,139104395952333),(917,36573880323514957749043234),(919,139104060121269),(921,8486331036855090684078),(923,138550546104488),(924,873801143792361606),(925,864770300876300352),(931,1008911881324986431),(932,9187577558973267247304),(944,111829881547431942942285874),(958,120406657884298),(962,475403735650967098719117770815),(984,58639802162356030840946826),(990,1035943925054292115),(1005,14362001466),(1034,58032682556559948819988543),(1056,8264925050529462878257),(1057,8855279429127962148976),(1058,1504264404458881094),(1059,196819561537603),(1060,105565062168639),(1061,1026942225639678146),(1062,8929260079443331440723),(1063,2941231),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,9150666047626010296409),(1067,3449209),(1068,36574175471422335386771481),(1069,3088753),(1070,9150593986187708997784),(1071,9150593965844059193473),(1072,3383599),(1073,105565331505215),(1074,12618090917005437370455),(1076,202865264640014),(1077,13872496542763753201752),(1079,1139534415615557826),(1083,1117015863360421977),(1084,16107380848),(1086,3481959),(1088,136352328024193),(1089,139102985822317),(1091,2064537),(1092,126458267320470),(1093,16308986003),(1096,105565599940671),(1098,74959009283906837427200087),(1099,11142315338119512449038),(1100,102266258858047),(1102,8965991420966902775942),(1103,14429905038),(1104,11437526296992653131814),(1107,1117012567241269338),(1108,837771247731761298),(1109,139104596893867),(1110,7158165463547801387146),(1111,1139547611231568050),(1112,1139547611231617208),(1113,1026923531659968651),(1114,864791193812328511),(1115,3514721),(1116,2892097),(1118,1008911882130563130),(1119,1008926176184377434),(1120,138548264124550),(1121,9335079445721964413122),(1122,3481903),(1124,1089970077414260850),(1125,2072805),(1127,14765744323),(1128,16980418780),(1129,3449175),(1134,1040432131183337622),(1135,9335079443522806939842),(1136,9150593984536427307062),(1137,2892119),(1138,9150593972441799458873),(1139,14315123807345938333762),(1140,9335169517714511757441),(1141,2892079),(1142,12322934004627232448526),(1143,7932924192900087103622),(1144,11745280139),(1145,14430003350),(1146,2064529),(1147,8929061902373466046630),(1148,1008911881861857343),(1149,132504104665263),(1150,1139547611231699122),(1151,139103322202322),(1152,3383631),(1153,2892111),(1154,3579064705553996587022),(1155,2842967),(1156,76473745654665222408388792),(1157,1135044010932306022),(1158,1117010363989803073),(1159,1135013220848631854),(1160,1139547611231748312),(1162,136355549806721),(1163,136354475802753),(1164,1117015865105063990),(1165,2941271),(1166,13208413754460270542886),(1167,12550791307),(1168,1008869545362612320),(1169,616566985831226315848868618414),(1170,16711983288),(1171,1139547611231748280),(1172,3481969),(1175,1116994424628682904),(1176,9187568552321285021865),(1178,14698496083),(1179,599232499111764944048062873743),(1180,3449203),(1181,7084382987553988771984),(1182,8486484158686758821927),(1183,41376927422658410936198717563786805270),(1186,138554371571884),(1187,12550873269),(1188,1531955),(1189,116010826260627),(1190,11806997156850951454767),(1191,450396248902615046),(1192,113643749955256794804297784),(1193,3416435),(1194,91277847263391892178780174),(1195,34760565381070958495154214),(1196,12550594707),(1198,132504104665257),(1199,1116994973847191595),(1200,15033966688),(1201,139104395944141),(1202,873799495061913738),(1203,8486511180284925698087),(1204,123708011659322),(1205,14161502355),(1206,188431),(1207,13208332681418425950255),(1208,13208332681419566800943),(1209,14698561674),(1210,8486322008206566809616),(1211,1040432681274695830),(1212,96718788480624496822640688),(1213,111225640025575111036100625),(1214,113643749955255696299327544),(1216,76472970792326687528386754),(1218,8264848476690272755769),(1219,139102919475357),(1220,139102986346675),(1221,1008927827197239452),(1222,16979501149),(1223,3481963),(1224,120408536932490),(1226,1103514963975757970),(1228,1094481374629716102),(1229,14362878038),(1230,599232500181689616621871988886),(1232,1139534415615705178),(1234,537330963897042314827213799568),(1235,8523422703179806687382),(1236,71335035883305434088595595),(1237,76473745596115677668245698),(1238,1080959577744744497),(1239,1080943079768596527),(1241,3023191),(1242,981863890114265169),(1247,118211594494102),(1249,1103501219409182857),(1250,8412728726839155589314),(1252,4722803380417381089350),(1253,1116998273120706712),(1255,7084387452663326171179),(1256,1135044011537080521),(1260,133605428519127),(1262,13245041498890371907606),(1263,1008908577555210283),(1264,136904768684149),(1265,136903694680169),(1266,136903694032953),(1269,1914089222441615402),(1271,868376),(1272,8486326530506415587462),(1275,76473745663674069454094493),(1278,1657386792527921249),(1279,9298280542513307254996),(1283,136905573728361),(1286,139104060383445),(1290,8486186851289478258712),(1291,13651113095330943262770),(1292,1504258906229702670),(1293,138553499058305),(1294,16308986039),(1295,9298280542513306992820),(1296,133605831188693),(1299,136905573990569),(1301,1094498968359362743),(1302,1008885488952279121),(1304,4722848418613416312894),(1305,1121520016703504534),(1307,139104395993293),(1309,38689205292383034577305622),(1310,6863017558368784269427),(1312,120960977576075),(1314,450396249506594822),(1318,8486475169637500256450),(1320,13577312604388260847663),(1321,1121520017039089872),(1322,139104597319893),(1325,8486331036855090659496),(1327,13208413754460270772294),(1328,824256049930616982),(1330,1121530463808970968),(1331,9187564034979104710865),(1332,139104933011692),(1333,1139547611231781084),(1334,873801144329126022),(1337,7302553858654636807934968194465862),(1339,76473561164708137047490754),(1340,34760417753075723381850126),(1341,12322934004627232448586),(1343,11806425149669825175577),(1345,133605831123122),(1347,247614305093047990156351782930),(1348,119861331779735),(1349,95669055742095),(1351,9335115476168116601026),(1352,810743601982406702),(1353,139102986576077),(1354,139104933011676),(1355,1228815),(1356,14765744211),(1357,1040449725516931207),(1358,133605428519125),(1359,1508769654561849426),(1360,264950604278852041718247383122),(1361,1139547610023682261),(1362,824254399454986286),(1363,12618009843415447429145),(1364,247615514129584100224161562642),(1365,1666466560019808338),(1366,1625835751646314502),(1367,4132543606553617956898),(1368,34760602292582301121052759),(1370,14765744203),(1371,626472924218563573681246240962),(1372,13577380161131920097297),(1373,118211594018951),(1375,9335174029561080512725),(1379,193521630584924),(1380,12886089792),(1381,200118633341003),(1383,626472924476817990714052501698),(1385,118761684885575),(1386,139104597450925),(1388,8929206035155875692742),(1389,16443203765),(1390,12885426192),(1391,1630361895557636173),(1394,1121523862846480534),(1395,1139544311555875029),(1398,12550856885),(1399,11677450286),(1402,15200693613227263066160),(1403,626472924476876542457144828104),(1405,1089988771796639931),(1406,16912719896),(1407,1089990971021205705),(1408,8929264583050610270409),(1409,1666466566462398514),(1412,1089991520709394570),(1413,8929215044004330766540),(1414,11677728814),(1415,1094477526137757862),(1418,9150620988537844391975),(1420,136902151168176),(1421,9187505488733838868674),(1422,1040450275608289415),(1423,8929061901822569136274),(1424,1089998115900416135),(1425,31737992514565309171515426),(1426,76171514204269013838307544),(1427,9298280542513911234761),(1428,13651730146204790308946),(1429,12323415953560109326406),(1430,1139547610493149365),(1432,616564265785070719723181252782),(1433,139104932823221),(1435,842273746773524627),(1436,1121523865061089449),(1439,6715398552734161813527),(1441,9187564044322335940742),(1442,112443752355270242096283730),(1444,139104932954293),(1445,284758551601751309691830812694),(1447,299616854830487293131156373538),(1449,626472924366146514227314466984),(1453,1121529913046393045),(1455,100617260572735),(1457,139102986313901),(1459,1135012666797334575),(1460,11437499272096421175318),(1461,1089990971155439762),(1462,3039575),(1463,1666466560019677234),(1464,14697603155),(1465,9335169527061635563692),(1466,12550848566),(1468,508963939007823920),(1469,968376736504135827),(1470,12618090910408166268950),(1471,12618090910408166268998),(1473,34760011924705551143452694),(1474,1139547609419407541),(1475,1139547610761994457),(1476,1504264404458881038),(1477,116009685147786),(1478,67707852753721205614714937),(1480,1008926170479853643),(1481,1116992773347090489),(1482,9150404798711757217846),(1483,139104530170037),(1484,139104530301109),(1485,2974031),(1488,14698619093),(1489,133605831155925),(1490,10268860558),(1491,981904030141407378),(1492,299615645461891783584133873686),(1494,12416393279),(1495,139104932987061),(1496,1094500068475199638),(1497,1630362445917298730),(1499,35063091988392191936053318),(1500,1121523865061097589),(1501,1103514961828012178),(1502,255045269358192319330250965014),(1503,15975159617400802197518),(1504,1139533865859899488),(1505,1008921229120831632),(1507,118207634554904),(1508,842273747042099351),(1510,873796744135131270),(1512,75263897245622236261613712),(1514,1035946125889290374),(1516,599232499111764944048062873734),(1517,9335151502766045298844),(1518,15369437304),(1519,1878064824006098994),(1520,1094495120404390089),(1521,65289927305004256930644102),(1522,9150548933144977547322),(1523,93694038682141518159069203),(1525,139104060088499),(1526,6643924998),(1527,132504104665261),(1529,128107534688406),(1530,15033573472),(1531,15033171984),(1532,11142112670088899641361),(1533,73450729886136376067539078),(1534,873801141846098054),(1535,12550807725),(1536,12550774923),(1537,1139547061408858292),(1538,864790096045736000),(1540,864787345521631296),(1541,118211594363033),(1542,12886155328),(1543,1080963972637270070),(1544,1035945574924869696),(1545,8965982411016452440127),(1546,995415378779332754),(1547,139104596877450),(1549,16108011567),(1550,11745280135),(1551,788210208400785510),(1553,1099011912761753775),(1554,1116978479696191577),(1556,69521167570066619963170950),(1559,75264598406562216347639958),(1560,12953534522),(1561,12953501750),(1563,968389380350853254),(1564,1504261105521393734),(1565,16711983320),(1566,8966153565944704819334),(1567,986406528444915883),(1568,118209245438099),(1569,116011027480723),(1570,105565330948159),(1571,968374534997622918),(1572,968374537145409671),(1573,1139532216457936950),(1574,138550680338495),(1575,968374534997680271),(1576,1974499),(1577,14430036103),(1578,1135007173333712959),(1579,1089973926577488018),(1580,783708808199356550),(1581,7158142940599781769350),(1584,8486321992267675230262),(1586,9150593984536695742522),(1587,1008906383766847551),(1588,819750799357239312),(1589,139104597442732),(1590,16107708528),(1591,1035933479626129471),(1593,864791193677455376),(1594,139104328556725),(1596,76473745663680668939780263),(1597,623997044361407791257462669479),(1598,72846193360509896266252482),(1600,16308986037),(1601,131951059804241),(1602,599232500292505206097327055048),(1604,138555109933185),(1605,1121502422369714342),(1607,8929264569304701395113),(1609,9150548930945954291766),(1610,1013431426891563062),(1612,1117015863091470423),(1613,131957301805227),(1614,1035947767103152199),(1615,134704335896755),(1616,131955691233424),(1617,287236849679589296934451019839),(1618,1117015867252736089),(1621,12322888965331752443921),(1622,6752183951195412414550),(1623,792729753094504463),(1624,8597218685024632193218),(1625,12550586507),(1626,1008923974476578905),(1627,8929233021562488823895),(1628,9150454355355390812312),(1629,8412557571359201657000),(1630,106115221545133),(1631,73146875099735434166681735),(1632,139103322202314),(1633,1117019159009247337),(1634,13208386729564038815782),(1635,106115154485424),(1636,138548129570897),(1637,85771571437649),(1639,13208337187767973240879),(1640,16644579448),(1641,132504037572671),(1642,118209782341771),(1643,1116991675178483832),(1644,7121276478999942758446),(1645,599232499111769452597506064552),(1646,138553900851271),(1648,75264635363083714307678358),(1649,133602945056915),(1650,12282126478),(1652,1089950282312196177),(1653,1080969475363045439),(1654,127006479433791),(1655,873798944500670602),(1656,123707943550992),(1657,136902151102633),(1659,113643749955257346237980728),(1660,1099011914909573335),(1662,1094477526137757831),(1663,102816619511955),(1666,101167351849095),(1667,136903225057464),(1668,9335169527061635563697),(1669,34760565385583354886971479),(1671,69823878640316744065187990),(1672,9298280542513239957673),(1673,139104530211029),(1675,100615448510488),(1676,134156727574675),(1678,1026919682631098536),(1679,102266795712559),(1680,1080969473349263407),(1681,5132066196709962170068373419524290),(1684,1914089222441812010),(1685,1116998273120706623),(1686,1121530463808970936),(1687,15101247574),(1688,1657386792259166225),(1689,8966135553199758000274),(1690,1035907085978312785),(1692,13726043988680449474610),(1693,120958292828307),(1694,9335174027911947329752),(1695,13872496542763753201720),(1696,12322934004626560786446),(1697,9298262516566905512115),(1698,75264635291046463315312792),(1699,6715299469142836846608),(1700,864786796167815192),(1701,76473745663672971553325268),(1702,76473450448206100000424093),(1703,8892357563211104788625),(1706,38689869460740830558609470),(1707,9150404794861318774800),(1709,864770297587687439),(1710,7084333430913241235519),(1711,12322888965331752198158),(1712,1026923531458674856),(1713,139102986395821),(1714,1008923977161121878),(1715,30226724537062932773093410),(1717,1523770),(1718,15975362285431414972430),(1722,616566985831122729758635704488),(1723,1103507265045233832),(1724,1139547609419653304),(1726,16107659376),(1729,113643491624268673533354039),(1730,1612345298024849446),(1731,126456924520550),(1732,8855121769051915493463),(1733,139104060399773),(1736,1080925488857841736),(1737,1121529913448792245),(1739,1067478468093370536),(1740,1026919682966642856),(1741,108203104088588605979025455),(1742,7158178974346951868550),(1743,109417121718475985345011759),(1744,106110926061674),(1748,1116994970222714923),(1750,139104597442741),(1753,1080966172666880043),(1754,101167352037529),(1755,1080963428250927248),(1756,68915893003520612515602600),(1758,7896048737292582436950),(1760,8486466127797655748697),(1761,1139544312495120556),(1762,139104530333877),(1763,76473745668175471400386712),(1765,1080990361923018823),(1773,1135024764042879065),(1776,8486186877131357364311),(1778,102816753836183),(1779,16912957503),(1780,6789212565475876470904),(1782,8929174493463661822102),(1783,9003105606939157668054),(1784,8486470663287348846742),(1786,133605361377430),(1791,968376736504209471),(1792,8855504605810728960144),(1793,9187564043225643098295),(1794,599232499111769452597506089134),(1795,8855401009271242760281),(1796,7896044216647773003834),(1797,963856092365594713),(1798,14429904911),(1799,8523269561548874596490),(1800,8855139770254943256638),(1803,1116971880478531599),(1805,100067236323391),(1807,1139543762806513837),(1811,626468994988090719075556507816),(1812,85765866774571),(1814,69518621698681124309262435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c400380091611 0x10c3bb836d143a 0x22d44c8884882df 0x5bc43180cb00ba) (w 0x240c287416f820a 0x9a62a8830d04d2 0x25ca0b7c16f0f31 0x20543d0441192d6)) (q (w 0x22c00246fb82de 0x2e430a85f916fa 0x1a6435e830d0722 0x6c6828059175a) (w 0x154402187930e0e 0x18200dc79b02de 0x10c3bb80cf1966 0x6c36f81050196))) (q (q (w 0x6e43181050196 0x133238ac4bb0df5 0x11cc3d2830f10d2 0x12dc34c8d2105aa) (w 0xbc018805908e2 0xa92238c0510aa2 0x1844598815825a 0x11c406e836d0f3e)) (q (w 0x5bc39e88630f46 0x32a238c0430eee 0x1e143d0483f9826 0x1e540ac87a31c1e) (w 0x1e9c0b780430eee 0x12406548678a56 0x1e7c433803314da 0x10c3bb81cb0f2a)))) (q (q (q (w 0x8fc082884903e2 0x1e82424c0430eee 0x1e8c220878508e2 0x6e3d3801b02de) (w 0x8ba0b7c10b1515 0x302411f816f0036 0x1ddc59b852b0196 0x2eb410081db0086)) (q (w 0x6e082884903fe 0x6c43187150f4d 0x41400d883e82df 0x2b439c401b82de) (w 0x218c02187770f2a 0x41600d8797015e 0x34146278cb318b5 0x1e546ff82530196))) (q (q (w 0x1ddc00d879700fe 0x1e8a00dc1050086 0xb3c1ef879905aa 0x41406588b500fa) (w 0x163c078416f8036 0xf842f583db0cf6 0x1e840b7826905fa 0x1f434c830d0976)) (q (w 0x14445a805b03a2 0x218c0f0879b0196 0x10c3bb81050036 0x6e0218777047a) (w 0x209a078c60d0935 0x2db419041058526 0x9a621c8aa082df 0x11c637c80d31435))))) (q (q (q (q (w 0x10d209ac135069d 0x29340398c7d14ce 0x15842e3452b896e 0x157c3cd460d980a) (w 0x1d6a36bc6d71006 0x1e843d187a70c62 0x1d9238ac79d0f26 0x1ffc40088050c62)) (q (w 0x1c52318c7fb0f6a 0x1832318c6310ac2 0x1c5608a810f0226 0x1e163db85610f29) (w 0x1dda41fc54708e1 0x20e2424c78f0ab6 0x1e82433c7a70ab6 0x1bca436c7ff0ac2))) (q (q (w 0x144c52a48718abe 0x20042b087a290e7 0x10e42b0880490eb 0x544436849d0146) (w 0x1d6a051c8bd10ea 0x11c243dc7650ac2 0x21c436f487f8a96 0x20142b087a690e3)) (q (w 0x20bc2ad87a2910b 0x335c2ad8c04911b 0x191c2ad8708911f 0x86c108860c9127) (w 0x34c440489b8c62 0xd8c2a484709103 0x24343cb48a386ca 0x1fec2b0879c914b)))) (q (q (q (w 0x9941998aac9177 0x284539802101e6 0x234c314889702e6 0x28c31f86390b5a) (w 0x245c28f855102a2 0x8c445d86d7097e 0xa4c43a88850872 0x14246f740a390da)) (q (w 0x11c445f8ab1110a 0xcce6b289170712 0x2c2a463c2ad02b9 0x22a2466c5090a86) (w 0x76c03e860d0436 0x245c23888fd09ee 0x147c29c82031136 0x314425b84bf122e))) (q (q (w 0x154436b84b915de 0xab460b489b917a 0x11c448b88cd047e 0x16f41ff887a855b) (w 0x6cc19380a10c06 0xab447e84f70c36 0x233429c889b0406 0xe242388551095a)) (q (w 0xa4c25c8c51122e 0x1b5c25b886d1aca 0x42c463823e855b 0x18321ffc6d70972) (w 0x20fc28483ff17fe 0xab448b84711692 0x22f453480a287ff 0xab426e818d07fe)))))) (q (q (q (q (q (w 0xb1c1d78d650666 0x11c413f82810556 0x21b462889170712 0x12e45778875096e) (w 0x1752051c5510dae 0x5e423080550522 0x18e419685ad0c52 0xb5424d86590c7e)) (q (w 0x1e62156c4390aa2 0x1c543c982ad151e 0x12dc43688bb0f0a 0x154425c8aef10ea) (w 0x11c436b84ab05ba 0x2a3c45f42c7831a 0x15843da82ad065b 0x1c5407b81b9058e))) (q (q (w 0xb7443a88bb0f0a 0x4740c684710956 0x12e457784b710da 0x126a156c5510dae) (w 0x263c0bc846105f2 0x197c32d85ad10fa 0x21ec08e82ad09ce 0x154425c8aef0e66)) (q (w 0x21d425b886d0872 0xcb2156c18d0dae 0x196c4c7849b05aa 0x137415681b309ce) (w 0xa2c44284ab0872 0x144c284852f0a66 0x1c5448b84710a02 0x21d425b886d0f0a)))) (q (q (q (w 0xcca156c0a30dae 0x12ac58d828b1742 0x11c405182ad107e 0x31443c28715122e) (w 0x1b5c43a84b710da 0x245c5c384dc8147 0x11c405184a30dae 0x4740db8656855b)) (q (w 0x381443d42c78aa2 0x2bbc45e8151058e 0x221421c818d0aa2 0x158435142dd90da) (w 0x16b40bb80531ab6 0x6cc6a784e70cbe 0x63438a86d70aa2 0x35941d7898085f3))) (q (q (w 0x25c416788bf064e 0x18a4250804f09ca 0x16942d3867b12a6 0x1ccc43d811d02e6) (w 0x2bbc3c2871505f2 0x14040c685510972 0x221421c85330a2a 0x128c156883f0a12)) (q (w 0x21b448b84710146 0xbe636b8875096e 0x1424299823f05b9 0x140423889170a2a) (w 0xab405184a3107e 0x1b5c25b84b910ea 0xc8a051c2f9029e 0x134405142ad9526))))) (q (q (q (q (w 0x28c2c68a0d0dae 0x1b5c23887850e2a 0x28c42582c3055a 0x28e23887150f0a) (w 0x28c3e283b71119 0xb0e1f88866855b 0x156c41387c1076d 0x224a16ec0a30f42)) (q (w 0xbe60068013002e 0xcb635e80910eb5 0xcce36880910ee5 0x2c2a072cb9301c9) (w 0xf840fa43f187da 0x17ec251860b0a96 0xb544328ab1065e 0xb7445283f1114e))) (q (q (w 0x28c1c48471138a 0x223a1ffc88d05f2 0x45608a810f0226 0x14be3b9855b0eb5) (w 0x45451b84b707fd 0x28c16188a308e2 0x11840b8804e87ff 0x12e443e898f15de)) (q (w 0x29e414984390bfe 0x1ecc6c382d510ca 0xab400687af096e 0xb0c1c48551076e) (w 0x5c605183ff0756 0x20340fa890710c9 0x12dc1f082d5065e 0x23443ee88110fda)))) (q (q (q (w 0xe2423883f102e2 0xffc1d582c31146 0x28c2388a370146 0x209c2ad87a082e3) (w 0xb0e1498680855b 0xe2416184b705b9 0x4544e288a50a5e 0x5c426f802b05f2)) (q (w 0x37470b42c38146 0x63c06e86ae85bb 0x1b443d482c307ff 0xb7417c81150662) (w 0x28c0b884df0056 0xac1ff87a88587 0xcc6051817109be 0xb3c16a83dd114d))) (q (q (w 0xffe2ff85ef0602 0xf6c424867d114d 0xffc05083271456 0x12dc62882ad0526) (w 0xe2416e82c30662 0x271445284a3111a 0x454238887f0956 0x5c426f802b05f2)) (q (w 0x4562a88aef0146 0x28c08a855b03c1 0x137c01588e90972 0x456051847102e2) (w 0x29e20b8c0d310e1 0x5c405142ad952e 0x10e454f40a3822a 0x1b5a08ac32f0d12))))))) (q (q (q (q (q (q (w 0x14c213417182e2 0xb762a1850a8587 0x81421c811d1779 0x1b1c43d887510da) (w 0x1eba17cc5610aa2 0x80c4ee43318b0a 0x47421c82c108c2 0x1e8c25b87a1149a)) (q (w 0xdfc146855115de 0xb060518381010e 0xffe5328cb10a6d 0xb72213c881122d) (w 0x24241de8c7d0a62 0x144c28a80a31876 0x34bc6b242dd88e2 0x161425b8a4c8a17))) (q (q (w 0x2c0417c82c08a5f 0x154425c8aef0a5e 0x21c1bf828d09be 0x159c1ff82dd10f6) (w 0x28c1c080af0b0a 0xcbc213850b0583 0xb761e6832702e2 0xac44285090c85)) (q (w 0xb7421382f988e2 0x229a16ec171064e 0xdfe238891711fe 0x11c406988ff0dcd) (w 0x2f42213c32705ba 0xb6c02681690346 0x18c42d4860d07be 0x14fc57785150406)))) (q (q (q (w 0x154425b84b90a6e 0xfdc1f9851f097e 0xf6c46f84891222 0x11c405187850e2a) (w 0x109c45f81a3917a 0x5c419382dd06fe 0x8fc02689728a17 0x22fc285851587be)) (q (w 0x34f419382dd084e 0x22fc1ed88df0912 0xdfc21387150f0a 0x28c238832705ba) (w 0x14540d142dd82e2 0x122469e8171122e 0x28c23883db11be 0x1e1438a891702e2))) (q (q (w 0x140421c86588347 0x128c25b853710da 0x28c488888510ea 0xdfe23882cf122e) (w 0x109e48b80a30a6d 0xdfc213854307b9 0x2ccc306437f88e2 0xdfc244848b11be)) (q (w 0x245c16e8171095a 0xdfe23887850e2a 0x1c5448b8489151d 0x152a213c4710f0a) (w 0x1c42285c47107e6 0x1ef41a7889f015e 0x14fc57782030c62 0x12fc2a884b70972))))) (q (q (q (q (w 0x245c05189110a3e 0x151c64f834f88e2 0x1c542858ab70502 0x22f423889170f0a) (w 0x5c40d1837f084e 0x14561bf887e8a17 0x16a445985e701fd 0x25ac57d8c57047a)) (q (w 0x237c1f789110a7e 0xdfc213850b0a2a 0x5c405184710346 0x68e3c28715122e) (w 0x1f41a7823d1179 0x28c488835d06a2 0x5c443f8471122e 0x32141a5434f8346))) (q (q (w 0x29ac2a285130697 0x12240d180a308e2 0x245c0b8834f0906 0xd74534834a86ff) (w 0xd3c244848306fe 0x245c0b880a308e2 0xd74599434f8346 0x1224245828b0c1a)) (q (w 0x1e1438a817108e2 0x278432c435d922e 0x22141bfc2d50872 0x11c448b80a31222) (w 0x109c25b886c884f 0x12b4255887506ba 0x5c4238834f0946 0xd3e0d188bf05ba)))) (q (q (q (w 0x14da1aec4b702e1 0x3594280826908e6 0x21fc1f082c1075a 0x28c43a82d50872) (w 0xd7443688bf05ba 0x68c48b834f05f2 0xffc6b2426982e2 0x18e4314845b0526)) (q (w 0x196424d84730a02 0x21d416a8439084e 0xd7443682690946 0x68c45f834f05f2) (w 0x5c405189170f0a 0x3c40fa41a385ba 0x1ecc6c382d50872 0x230c1f6800d0f8a))) (q (q (w 0x122426d843507c2 0x106a078c4a3089e 0x3c4251837f096e 0xb740d1802b096e) (w 0x9a623880a302e2 0xb740788d3d18f9 0x113c3d9802b096e 0x68c23880a302e2)) (q (w 0x11c40d1887304d2 0x9a43e28d2284d3 0xac25b80f1089e 0x28c0b882dd0346) (w 0x2a8c63e40f188e2 0x113c07883ed119e 0x5c40d184710146 0x9a6289861c81e3)))))) (q (q (q (q (q (w 0x23fc3d981150f89 0x31f413687c10662 0xc0c2a2850108a2 0x456134802b086a) (w 0x10e437382d50759 0x5c401580d305ba 0x14040d183ed07c2 0x68c06986ef08e2)) (q (w 0x3c408a80d30de2 0x11c405181710346 0x12dc07884710a8e 0xae0d1888102e2) (w 0xbf2051cd3d09b9 0xa1c57a40f18606 0x5c61978320822b 0x10720d1c86315dd))) (q (q (w 0x1922134c4e71272 0x15e2160c4cd050e 0x65426542dd8322 0x454494852485f3) (w 0x65420c434f8746 0xdfe300832086bb 0xbf21d6c1910229 0x2f7c1be42a98552)) (q (w 0x7fc01a853e884f 0x11c64f583a2806b 0x1f6a241cd99047d 0xdda046c08d0462) (w 0x364a26dc15d1516 0x103c29f450b8442 0x88412e440f8a6e 0x14564c783a28a27)))) (q (q (q (w 0x75a292c3b91161 0xc2c05c452f80fa 0x2dcc6798d1c8acf 0x17560ab8c6b03be) (w 0x11c2305c5f10705 0x115c3ad447185aa 0xe2c1c685de8c1b 0x155c4be876a8c37)) (q (w 0x182c344461d8ee6 0x2e44718b7c8c63 0x18ec1c146398722 0x10c1fd463b8526) (w 0x195e06f802a8c87 0x1ce52983ab00e5 0xab232cc0071085 0x307430942ad85aa))) (q (q (w 0x196611e86590396 0x33ba32fcc7516e5 0x8fc32c87c902b6 0xe244f1845a8cb3) (w 0x10e420e863b0c52 0x1454250467d8526 0x322470f89148a2b 0x35c11646818056)) (q (w 0x5ce0c88172845b 0x1b5e34582090d5d 0x98c133849b0f85 0x1c560a884328e23) (w 0x10423c2c8690995 0xc2c1b84411801e 0x1f6e5c4880886e3 0x1982134c43904d1))))) (q (q (q (q (w 0xfea3eec4bb1c5a 0x51418583911aba 0x1edc06986208fdb 0xf5c68b80ff0fda) (w 0x1eda310caa50396 0x1884015855d01be 0x35d2310c1cb01fe 0x357433e47ed9262)) (q (w 0x178433087ed0056 0x21c31087c9096e 0x17941eb80ff03e6 0x13b2310c1cd0396) (w 0xf7c38c832f02de 0x12ec3ee85e10526 0x9ac13680870366 0x72c2f283d701fe))) (q (q (w 0x1ffa0b7c621039a 0x2ac0b7426b9242 0x18866a18d4482df 0xc923e4c3910d15) (w 0x1074469836f16e2 0x1fb66ed83fa8fbb 0x26aa0b8c29302e1 0x121400588c3095e)) (q (w 0x2036006863d090e 0x1372257c3fd095d 0x270c02084ab063a 0x1060a682c9017a) (w 0x1fc205ecc010e3d 0x146a0a6c7f5142e 0xd9a164cd4306d6 0x2bc06983c30c42)))) (q (q (q (w 0x73450f84890136 0xc7637c81c103e6 0x1d3c3a68b4b0e89 0x6a1b3c7530e86) (w 0x18ec34f436b8496 0xb2437c451b8d4e 0xb260f9831d0a76 0x16b40bb80530a35)) (q (w 0x12c41b3836b06f6 0x69c11f814f096e 0x14e41c48041031a 0x57c24585a90056) (w 0x12e405782c91166 0x21c0e681b3124a 0x4c00381f703e6 0xdac1c1404182de))) (q (q (w 0x381c40142c98056 0xd9e0f98db8863b 0x10400987390979 0x5bc0038367102a) (w 0xd9e05781cd0882 0x12f405ec2a50179 0x10422080af000e 0x7340e081f702de)) (q (w 0x5bc009800709e2 0x11341e1853c854b 0xa9414184510512 0xa0e04d80af03e6) (w 0x2df4144c9b31a61 0x1e8441287ef0d4e 0x116c21c86a8854b 0x1bec494887d1a62)))))))) (q (q (q (q (q (q (q (w 0x13bc31d82930bfe 0xa242e5444d8056 0x11343fa87a70d5a 0xcbc0a64289854a) (w 0x13c425e414d89d2 0x4c00380350c7a 0x14ec32a8b6e806b 0xa9469883890c92)) (q (w 0x208c41286a7109a 0x247c0b742a58f42 0x11346988692889b 0x24a41be836b0036) (w 0x14040a6865b12a6 0xd4239802b01ba 0x2bc141892506ce 0x7cc0fb816f0082))) (q (q (w 0xa22274c1cd0366 0xa94274853b0712 0x7dc057803508e6 0x5bc06e892506ce) (w 0x21c0f980410506 0x19f2144c1b3039a 0x1964415875106d6 0x11cc152802b0512)) (q (w 0xd9c0fb80af006a 0xa0c0b780dd124a 0x73404381f30082 0x17a434442898366) (w 0x1e9c3568ce91a62 0xa2441687f51066 0xd423980dd054a 0x2bc141892506ce)))) (q (q (q (w 0x7cc0fb816f0082 0x2f40d981cd010e 0x2bc4928441000e 0x7040f981f702de) (w 0x11343a140bd839a 0x192448082fd00a6 0x1a7c16a8d31061e 0x1f843f187970fae)) (q (w 0xd9c01a8473017a 0x73414180dd124a 0x2bc02081f703e6 0x73405784b102de) (w 0x20da01ac16f000e 0xed46bc404196ce 0x320c5168802817b 0x86c2458a1e82df))) (q (q (w 0x7fc68786068507 0x73438f821b0506 0x512141c0350382 0x171c66b8cd90ab2) (w 0x23da109c213041e 0x32aa0bec13b02fa 0x1e0213dc27b1206 0xa264af83470ab2)) (q (w 0xa9601580410999 0x11fa1b3c30f05fd 0x24414e43b5856a 0x12c628485da889b) (w 0xea20cfc19f1631 0x32240c544e981be 0x1a8c2ac86ae8a7b 0x181e01a81fe8b97))))) (q (q (q (q (w 0x282310c2171916 0x9b45154655864e 0x1e6233ec0fd0202 0x1e843cb87a70ec2) (w 0x9a43d346898f46 0x9a601587a30f42 0x1a461ed896b0d21 0x1a4e1f689c518f9)) (q (w 0x7ea356c38f01c5 0xa4c32a46078c0e 0x1bee05580ca8cab 0x2c6c2f3471f80be) (w 0x86c30345e78516 0x113c6cb47398256 0x20460c88db2889f 0x13da308c6110055))) (q (q (w 0x2461448158a12 0xfae1f58a40907f 0x15aa0ddc0090375 0x85c109456b84a2) (w 0x159e2ae85668427 0x18aa013c559004d 0x1574188462b8012 0x1df6007877c8623)) (q (w 0x29320b9c24b02e5 0x30ec59248438b0a 0x212e2c28cb09093 0x16ca2cbc55d0b2d) (w 0x380c49145b38036 0x12d602184b490cf 0x2aba328c26d0ca1 0x157c2bc4869888a)))) (q (q (q (w 0x17b62ab85ec8af3 0x1312134c01b04d1 0x157c16e44c58ac2 0xbce2ad82f285bb) (w 0x18222afc24b0d81 0x147c013455b8ab6 0x11f62ab847c804f 0x16222abc02b0b65)) (q (w 0x1574382456184a2 0x16ce1088b528b13 0x1a22e7c55d0b9d 0x92c16e40698152) (w 0x26604c8c1c8497 0x41a16ec4870ced 0x41e5458049058a 0x182624f856502f5))) (q (q (w 0x171a349c33b0d25 0xca42a584ad09c2 0x1cca360c53d18a2 0x83c663898911f6) (w 0x1b0470f84e10b8e 0x24542ac84b70a7a 0x84c12e46c18316 0x14f425c84ad0427)) (q (w 0x1f9c652827a8e0b 0xf840b089a9113e 0x42c5f7854b042a 0x12e43aa84b7104e) (w 0x201c357830d103a 0x84c382853d198e 0x128c5f541618972 0x20e421c85350e66)))))) (q (q (q (q (q (w 0x335c2d283290cf6 0x96c0d081a502ee 0x154470b8161031a 0x1e3c1a38755104e) (w 0x12e433b882f0316 0x39e07384b70a7a 0x335a0b0ca1d0a2d 0x39c270816115da)) (q (w 0x24540c540e78a7a 0x389a073c0e702c3 0x10e433d85350946 0xca40bb88050b4a) (w 0x8c433b82891002 0x83c08684b70ffe 0x6a43518053031a 0x12e4577853d198e))) (q (q (w 0x62c2a880e70ab2 0x2bb43c0420f82c2 0x39c0c58559041e 0x15645e086c0841f) (w 0x84e29e80e70316 0x10244c582f10921 0x12b4510821301a2 0x1b042e386810342)) (q (w 0x62c2ac8677041e 0x58425b853d01ce 0x243a073c16109c2 0x39a0b0c18d112e) (w 0x32743eb40e781be 0x35820c5c2a905fe 0x85c0be420f9196 0x323a0bec10d01ce)))) (q (q (q (w 0x39c10b8487124e 0x37a408b81fa8427 0x39c10b851f17ba 0x5f6109817c822f) (w 0x1aaa10acb1901cd 0x84c25e425b80a6 0x31b42ae82468427 0x9747008a6884f7)) (q (w 0x42c65e819f11ee 0x39c31082170222 0x67c1098116833f 0x2fe20cfc0e70c42) (w 0x45a109c6a31082 0x39c10b8cbd0302 0x5d20bec21502fa 0x1c520bac17d01b6))) (q (q (w 0x5d40cf88010232 0x10a40a287810086 0x63406f827b02fa 0x2bb42414175842a) (w 0x8540ba86070276 0x39c10b851f17ba 0x182c6a041758cd2 0x20c416a87f882fb)) (q (w 0x251439984dc8303 0x85c13f8d07096e 0x67e073817502be 0x39c10b88fb02e9) (w 0xd9405783c284f7 0x2d0c05d8539033e 0xa0c0fe827b10ce 0x2f74303824d0066))))) (q (q (q (q (w 0x39c0af82170a3e 0x36c35840bb82ea 0x12dc399419f80a6 0x9360ba80e7042e) (w 0x18442398cc51215 0x9340fb81c515ca 0x12fc10b851f1062 0x5e42d3862902d6)) (q (w 0x6840d28117033e 0x634073817502be 0x25840a285510232 0x32ac3f44117842a) (w 0x1ac42d580af0be2 0x67c0d481611052 0x12fc47b825d0cda 0x20c43c8821703fe))) (q (q (w 0x516073817502be 0x147c0d081a50389 0x2c640ba80e7042e 0x45c64580bb028a) (w 0x39c0af880901ce 0x23ec214411782ea 0x5d410b80bb022e 0x1a8a05dc0df01ce)) (q (w 0x33241fd40e7831e 0x254c0a6884c822f 0x376c05c4145884e 0x82c3c7414d86da) (w 0x8241ba41618d76 0x6a658d8b3882eb 0x1f6a0e2c13b14c1 0x20d210ac8370302)))) (q (q (q (w 0x85e3b787a5040e 0x11aa126c5cf1069 0x544027427b8536 0x13c5cd83008507) (w 0xca639588688553 0xa21a3c2930141 0x232c46f40299336 0x1dac04886c886cb)) (q (w 0x1e92235c347064a 0x33c34b44838616 0x1246185878a890f 0xb5a165c2cb0181) (w 0xb5e17d82e104c6 0x13862b388e3068d 0x8fa29cccfd17f5 0x21c1b9453d830e))) (q (q (w 0x171e649861c8b4b 0x1e8c3b68979105d 0x1e8467b87a88c43 0xa1c33581150f4a) (w 0x1004371466d8056 0xfe41fe81130516 0x1f021fec48516c6 0x1f343e283311a16)) (q (w 0x1bba198c4730f66 0x342c37746818872 0xf841fe84730802 0x2d8c20086f116c6) (w 0x1bd45b183ed1342 0x2d8c0b38a690802 0x1c1656c87e48d83 0x181c0d981190c4d))))))) (q (q (q (q (q (q (w 0x10e428085310476 0x1f7c3f0808d0a8e 0x1c1456c84730052 0xcc446182bf0d82) (w 0xf840b1811307fa 0xfb40b38a6907f2 0x45436f42bf96c6 0x10c5b18401031a)) (q (w 0xafc29f82030056 0x8fc36e42bf81be 0xafc0b18b630802 0x4440328c02857f) (w 0x2d8c15f83ed02ce 0xe8c2f7830082cf 0xff616a82fc8663 0x1006149843914bd))) (q (q (w 0x289a313c4851185 0x42c63546c18a12 0x1b1410287988e0b 0x90636082408e2b) (w 0xb541d1898f0935 0x1cce01587990f46 0x132a17cc30f05f1 0x4dc30347d78322)) (q (w 0x42c1db8533001a 0x165425e47db8226 0x20764e28b00897b 0x21361978949084d) (w 0x4cc14f880d1805 0x22cc33f8bfd02ca 0x12f40858111047e 0x5966b181131186)))) (q (q (q (w 0x1f343d78d5d1aa9 0x4c00b87b30f8a 0xfb41f08165001a 0xac6b184bd0976) (w 0xdb40c141658176 0xa7c40e88c2853f 0x12bc08984bd02ca 0x16020b2cd6307da)) (q (w 0xa7e1fc88c3077a 0x1f343d78d5d1099 0x4c00b87b30b0a 0x1f6c15f829f001a) (w 0x2b5425b85010972 0xfb40b28517095a 0x2ec01581131ac6 0x1b7a089ca1d095e))) (q (q (w 0x82410586db0176 0x936126880682cb 0xfea14fc0091879 0x59435942bf9996) (w 0xfe626f8b2682cb 0x126a257c09317cd 0x2f8a16fc2df05ce 0xcf413e8a831746)) (q (w 0x1e2421c878684fb 0x12f6630876c85cf 0x15aa28bc38f07f5 0x18cc240458182a2) (w 0x18ce2f883008903 0x61c0658ac900c1 0x137c016823f0092 0x149a3edc0cb079a))))) (q (q (q (q (w 0xfd4063480d943a 0xd6c4e580810bce 0x2aec68280bf134a 0x42c6278709020e) (w 0x8f454581cb0382 0x1243ed8799187e 0x227c50e87a7047e 0x2063ca879f015e)) (q (w 0x107424c862912e1 0xa4c30583010ac2 0xac6088330820f 0x1e643d182d50036) (w 0x22c41db8d448663 0xf6224cc5090a4a 0xd0c1918bc305e2 0xc341fd432397c2))) (q (q (w 0x126c260845a87b3 0x5160a2837c8937 0x452292c8cb103d 0x216436345e7935a) (w 0x1f6e30083248f3f 0x32fa249c4931c1d 0x6bc3d2481d8012 0x165a0d7c79b0d32)) (q (w 0x15646d045978322 0xbd426e481f8056 0xd3c21542f185e2 0xd3e0c8825506d6) (w 0x21362e188b90acd 0x216635481950f45 0x1ffa2a9c5531085 0x28743a948679bc2)))) (q (q (q (w 0x12436c36b1122 0xe44209808b011e 0x22e1498b82800b 0x68a047c0d917c9) (w 0x227a209c36b10da 0x2bc41f8109005a 0x22441b581a30e86 0x10a2016c41309be)) (q (w 0x17a455c44139a3e 0x1bec3e684f08bd3 0x13c63d382490ee2 0x1bee10583931751) (w 0x20fe021823d0f19 0x13c402f805d0bc9 0x10c3c680bb0396 0x24433944f1907e))) (q (q (w 0x92426a87a68bcb 0x1dc2278c4f10ee2 0x1d4c128836b0176 0x20fe1bd84f189e2) (w 0xac3a984f10759 0x21b626a87a70416 0x135401584f10535 0xd6415a83288537)) (q (w 0x2e417283750aaa 0x1f2c396829b01c6 0x1e9c105802b09e2 0x1b3c436839d09aa) (w 0xca639685748537 0xa3c1cb839b1acd 0x205c3e5872d06de 0x1354367802b09e2)))))) (q (q (q (q (q (w 0x54411f878c90db 0xb84174849f029e 0x1f2c1cb839b07ce 0x21b41e686cf102e) (w 0x1d4c41683a3131e 0xb8626a802b09e2 0x20ec5c286531191 0x2fb21cbc7710b52)) (q (w 0x7b415881b5003e 0x81408e81e90ac2 0x162c412862f072e 0x12fc40b872d096e) (w 0x107431485bd1072 0x20fc416815109e2 0x135401587a70ea6 0xac6393883a836b))) (q (q (w 0xebc37a8d4d1075 0xe5e3e68819074a 0xac441d870f1615 0x6d641c81b5072e) (w 0xd1c3f281a90d21 0x13741ed84ab064e 0x2ccc32988c90916 0x63425b88251076)) (q (w 0x180441c87cd1032 0xc0c0da878d0706 0x135401584f107f6 0x163c21941a987c2) (w 0x1dc410186070232 0x1e340d4842304b2 0xf8427882e1036a 0x20e436787a710da)))) (q (q (q (w 0xac41f85d10536 0x29420d4c75309aa 0xe8c49487a70d0e 0x135401584f10ea6) (w 0x6a643681a91066 0x6d6256825f09b9 0xfec1f183070bbd 0x22dc182831f06de)) (q (w 0x205c194825f8706 0x1fd401584f10f96 0x6a626a86cf0352 0xa6e105839d0a19) (w 0x6a4158c57f1009 0x17642a541a98d0a 0xc7e10481ec85c3 0x7f2194c3930899))) (q (q (w 0x26c4bb4397843a 0x2afc30c8ad8889b 0x20e41e681a90976 0x1b3c65b839d0fca) (w 0x20ec37a882d019a 0xe241d185ef083e 0x12fc30884f107f6 0x2b7c22a89fc883f)) (q (w 0xf9a22ac4a50762 0xd5440b87cb055e 0x11541f083fb1656 0x107c3fa84bb104a) (w 0x263c147882d0352 0xa1c32483a30bde 0x6a220fc4f10c22 0x107e20f88330972))))) (q (q (q (q (w 0x6a425c830b1065 0x4c401341a9883e 0x6a4158441f825e 0x82c1c9855a8353) (w 0x11561f588ac8563 0xd9a040c0bb0101 0x12ec39e43678bd2 0x130c28244ad8176)) (q (w 0xe8c43e8cc50866 0xb8e21c851505c6 0x154a26ac0d30d65 0xcf621a8c7d067a) (w 0x182278c60b1871 0x189c4884505858a 0xf94473450d952a 0x192c0d4456187c6))) (q (q (w 0x1b440af86cc8aff 0x109a2c5c5590aba 0x1b4a2ecc1b71532 0x2ea40ba458b8b16) (w 0x1b1c40388030ffe 0x28ea2f4c9150eca 0x21c2f4840b020a 0x2454652816f0196)) (q (w 0x142429e80df01b6 0x23410f8c6b0a02 0x12ec25c825d0406 0x83a082c5950176) (w 0x6740cc81971b86 0x6746354105820a 0x65e0cc820f15b6 0x97416684b90cbd)))) (q (q (q (w 0x4162ca8105032e 0x1d920cbc5f305fd 0x1b1a0ccc76f0aba 0x36c62d419d8b16) (w 0x8f462b8009002e 0x8fc0b1825d02b2 0xb0a10fc1050176 0x1a8c40188411722)) (q (w 0xb0e577816f1002 0x22ac0b185091971 0x87c06b823f0176 0x87c2848c6a843f) (w 0x57c63542cd82be 0x2eec007815c8817 0x2ec205823f047a 0xb36166821f020a))) (q (q (w 0x102e36680910edd 0x14f63a682510ed5 0xc340298b3f0ce5 0x36c1498c69120a) (w 0x14f605d8c670a7a 0x30ca2c5c0d10d65 0x2342c580910176 0x32ac36b458b8176)) (q (w 0x17fc2de85ef03da 0x474149829d0c06 0x329429e8aef0bd3 0x2ec04680df059a) (w 0x36c123858b020a 0x16f44a481ea8c17 0x82418680b90c3e 0x182c41381dd0d4e))))))))) (q (q (q (q (q (q (q (q (w 0xb34652853d01b6 0x41405d808d01be 0x17a2305c2470b16 0x1b24123858b01b6) (w 0x329429e8aef0c16 0x2ec04680df059a 0xc3451d453d820a 0x36c34a85e98526)) (q (w 0x91c29e89190ed6 0x23406f8ca50b16 0x31aa123c0bb059a 0x14f611e8b7303be) (w 0x91a2c5c5590171 0xe4c3fb4247896e 0xa74190832f0d8a 0x2ec26d823e8c17))) (q (q (w 0x41606b821f020a 0x57c6d9855d13bd 0x207a10fc4290512 0x3ac37842898aba) (w 0x3ae14488010056 0x5ac015821f08d9 0xac05d8774843f 0x163c4b4821e88db)) (q (w 0x3ae07581510056 0x137210fc5590d45 0x67401544db928a 0xa261448800833b) (w 0x281c2b5884f1b35 0x24406b819c8b1f 0x6a426b850a8c23 0x34b4414846d0b1e)))) (q (q (q (w 0x322439b822103be 0xac0d081a5031a 0x2ec30889188443 0x57c668450b8056) (w 0x15644b0458f8056 0x3ac14482210b1e 0x11446bb42218056 0x88632b822088a3)) (q (w 0x13a611084e90055 0x2eec2c7c00f0b69 0xac05d85db047e 0x2ebc0ea45b58962) (w 0x195c48a84b10b6a 0x8840b5802b0176 0x87c70b422189d2 0x5ec10fc05301b6))) (q (q (w 0x4740f485b9118a 0x24642a884b703ba 0x3ac0af802b0176 0xac12e82030366) (w 0x2c6c1c044e98442 0x16f40f58091011a 0x205421b849d0c7e 0x8fc39188a900fa)) (q (w 0x153417a84a3089e 0x142454a8a691196 0x76c10181b30aa2 0x89405d81990512) (w 0xac48a8227033a 0x22ac29983808333 0x41411f820f12b2 0x6640ea81d70a5e))))) (q (q (q (q (w 0x2ec2748915044a 0xac12e81db01d6 0x66601580df0442 0x6760cc819f0055) (w 0x20a20cfc5510b6d 0x6740cf811d096e 0x80c32b83a908da 0x6cc075802b04ba)) (q (w 0x20520ccc1990442 0x1e3a0cec92705ba 0xaa0cfc7810ab2 0x13fc0d441d58cd2) (w 0x78e0f1825c841f 0x8863db85590fa1 0x300a112c0d70055 0x434015815f09be))) (q (q (w 0x2342f88a18844f 0x10240bd83230b56 0x16342e580d100a6 0x52426e82f10606) (w 0x152c2a3836904ba 0x8842a882270352 0x77408e81a5021e 0x2ec0af8919096e)) (q (w 0x43e0ea80eb0056 0xd1a10fc21f0055 0x9741938223194a 0x15a4325808d09fe) (w 0x18242d382d511a6 0x3ac2a8821f02f6 0x128c0d282890332 0x57c48c811d021e)))) (q (q (q (w 0x19dc01580bb03aa 0x12dc0ee41a588a6 0x7540af81a50443 0x159424e41a58056) (w 0x154408e843902f6 0x6a410f82210447 0x3ac08784a3034a 0x7540af89190512)) (q (w 0x8b2087c02b0176 0x1364268825d0e5e 0xac0af810f0176 0x142c19041a583aa) (w 0x217c28884fd064e 0xa4c66784730bee 0x18a42b4864b011a 0x6a42d382d511a6))) (q (q (w 0x474111817b0c12 0x3ac2a8867703ba 0x2ec48c82890332 0x754015815f021e) (w 0x67a0d2c4b7034a 0x151c280823d058e 0x66425b81dd0872 0x63405d89190512)) (q (w 0x217c5cc81a901d6 0x87c0d284a30342 0x754015815f021e 0x151c0f1885e81d7) (w 0x137c015815f1c3e 0x2fbc112892e8333 0x6640d48b9910be 0x87c0d284a301d6)))))) (q (q (q (q (q (w 0x7540af80bb021e 0x233a075c6570056 0x1574374410f87da 0x3ac37986570333) (w 0x1bca075c02b01a2 0x66601580d10332 0x210a0cfc4b10351 0x68613682790756)) (q (w 0x6a20d2c1db04b9 0x12e448a41dd915e 0x195c2a880eb15de 0x3ac0af819881d7) (w 0x75401580df0056 0x3ae02d80ca8057 0x2c220cccc4312e5 0xa7c0d441d5846a))) (q (q (w 0x87e01582c083c7 0x20aa110c4510479 0x2aa417e42239986 0x8fc2c781d6844b) (w 0x8b601585a4844f 0xdba144c05312e9 0xac1ce8175131a 0xb061a181a8853f)) (q (w 0x6a20ecc4df03b1 0x13dc0d442c789f2 0xc8e27d81a885e3 0x11021a1c89d0351) (w 0x13d40d4436989be 0x96601582588753 0xd420ebc4df03ad 0xac05c435189be)))) (q (q (q (w 0x38e01580e28173 0x14b2204c5090351 0xd240d444418056 0x113e27981a88693) (w 0x131a236c02b0995 0xac26444b18056 0x7360e681a8898f 0x6a20e8c1d10351)) (q (w 0xac26641cf839e 0x21604281a88993 0x2542265c4df1329 0xac51d44cd8056) (w 0x13a626f89fe89b3 0x6a21b7c02b06dd 0xac4e444f39456 0xdce015837289eb))) (q (q (w 0x6a227bca6b0351 0x2b9c0d444f99a26 0xa1e015828689f7 0xdea1bac02b06e9) (w 0xac20e437b8056 0xdf6015837c883b 0xe8a1c1c02b0705 0xac51843a38056)) (q (w 0x13fe51081a889fb 0x6a2284cb5b0351 0x137c590450b94d2 0x14b656781a88a23) (w 0x2bfa299c4df13a1 0x2bdc0d4454d89be 0x156601586228aa3 0x6a208fc02b023d))))) (q (q (q (q (w 0x137c5ec455d8c9a 0x15a626f8b1e8acb 0x24da1fdc02b07f5 0x137c424458f89be) (w 0x169e61781a88b4b 0x31ea201c02b0805 0x222c0d445ab89be 0x101e01584068b6b)) (q (w 0x6a22dbc02b1571 0x308c0d445cb91fa 0x147628e81a88bb7 0xa3a2fbccf90351) (w 0x2c3c0d4428f8056 0x184626f8b728c13 0x344230cc4df1a11 0x249c0d4462389be))) (q (q (w 0x18be5d881a88c4f 0x6a231fcd190351 0x22c40d4464b952a 0x195e4fb81a88c9b) (w 0xd5a32fcd330351 0xac21743578056 0x10ce0158432885f 0x10fa20bc02b082d)) (q (w 0xac20a443f8056 0x17f601585fc882b 0xf22339cdc50351 0x137c66d43c98056) (w 0x1a1e26f899c8d0b 0x6a2225c02b0895 0x31e40d4448d891a 0x155601585548d23)))) (q (q (q (w 0x14a2367cdf50351 0x137c11a452989be 0x11ee015847a846b 0xf22abc4df0aad) (w 0x11dc0d4403d8056 0x1b5e26f8dec88ef 0xea084c4df0211 0x137c293403b8056)) (q (w 0x19603281a88a4f 0x119237ac9990351 0x2a740d444658056 0x1c8e50e81a88e1f) (w 0x6a20e4c1c90351 0x3240d442f385e6 0xbae17581a88193 0x18f2182c02b0609))) (q (q (w 0x137c463463d89be 0x1cbe26f8b088e5b 0x4521f8c4df07e1 0xac2af41158056) (w 0xd2e26f834a8abf 0x6a239bcd4b0351 0x24440d4473d902a 0x50e0a181a88ea7)) (q (w 0x6a209ac4df0269 0xac31c47719902 0x18ee015863a8c73 0x14523c2c02b0f09) (w 0xac23845158056 0x175626f85d488e3 0x18c2321c02b0c85 0xac35646318056))))))) (q (q (q (q (q (q (w 0x1e3601587dc8d5b 0x53228dc02b0a35 0x137c344414d8056 0x1e9e4ec81a88d13) (w 0x9a23e5c4df143d 0xac3f6426989be 0x19f633e81a88f9b 0x45a3eec4df16d5)) (q (w 0xac21341178056 0x5f6015817c884f 0xafa216c4df0859 0xac13d42bf8056) (w 0x90612081a884f7 0xbe23f2cb970351 0xac0ba42f98056 0x1b0636081a882eb))) (q (q (w 0x188229cc5390351 0x12640d446218056 0xa6e015829a8933 0x179a1d6c02b0759) (w 0xac08345e78056 0xd3e015834e820f 0x51626f802b0289 0x97a002c02b0009)) (q (w 0x137c40e425f8056 0x9f613e81a88fdb 0x14ba3ebc02b0fad 0xac1ec452f89be) (w 0x17162e281a887b3 0xd9a3facce30351 0xac28b43678056 0xb8e01582e28a2f)))) (q (q (q (w 0x13c219ec33d0351 0x14340d444f18056 0x176601585d88a1b 0x14f2015c02b0bd1) (w 0x6740d4453d89be 0x6a626f81d4833b 0x1a620eac4df044d 0xba459142279aae)) (q (w 0x1cc449487d70992 0xba60c8881b0f9e 0x7c409884b90281 0x11a6234853e8283) (w 0x4fc0a0868503e2 0x73c03c80750182 0x3060e581f10386 0x76406080750595))) (q (q (w 0x1d610e8b850a7e 0x7fa060c8511a61 0x17438e80a50312 0x12e4401413f80be) (w 0x1e040ab8cfe8283 0x4540ca81408313 0x10c10186a30f36 0x86c10880150312)) (q (w 0x1ff4672805b027e 0x92400d413f8176 0x1e8405a87988283 0x9e41e585848313) (w 0x35c1a1827d0812 0x175433b8c6b01be 0x8f425d815702b6 0x12e433a823f1196))))) (q (q (q (q (w 0x8141b941d98cd2 0x145421c8c1e8493 0x19d416a823f029e 0x8fa13cc1d90282) (w 0x19d413c8719187e 0x9f6160897284f3 0x23cc0438249178d 0x3f207fc1b301fe)) (q (w 0x3fc121820f04da 0x764384814104f2 0x19d433086750202 0x202207fc23f1882) (w 0x4060c086b10a1e 0x6060c38c43186d 0x602107cc470e01 0x83c05380cb0cea))) (q (q (w 0x3fe48f867501fe 0x19d447988f101f5 0x6065c9811481f7 0x9261d184391a51) (w 0x1db213cc4391051 0x100c3c342cb88e2 0xed426344718f12 0x4342d943b588da)) (q (w 0x161646283a289bf 0x1e243c38d9b0eb1 0x1d6c0db82688b67 0x17566cd875a84d3) (w 0x1e8a2f4c6631a71 0x13d22eac7a10baa 0x173c3c046858616 0x6dc1b947018f16)))) (q (q (q (w 0x1e94366876f040a 0x61e0c381988e3b 0x25cc397835b026a 0x9fc2334135923e) (w 0x119e2e7876e8333 0x1f5e06f80d901c9 0x1b6a3fec0d30db5 0x312c3ba48058272)) (q (w 0x1e1616a8784902b 0xbc2191c1b30645 0x14c25a42f1864e 0x206643e83a2902f) (w 0x20763c78581104d 0x192a40fc65d0db9 0x356c19841438286 0x7660ec8104904b))) (q (q (w 0x7a2416c0430f0e 0xe8a012c1eb004a 0x1e431748338bde 0xc8a03cc55d0afe) (w 0x20543d343238a02 0x219419583e68abb 0x1d743b3876b08d6 0xc2c183876f096e)) (q (w 0xb943fe87650712 0x1d7c58d808d0772 0xd6420343078ed2 0xc1c1b7432b8656) (w 0x1ff43b2838907f6 0x1dba183c41d11a6 0x1dba2bfc30b0e4e 0xe242e7862f896e)))))) (q (q (q (q (q (w 0x218a393c7fd0eca 0x1b6c39380d10972 0x205607f88628e4f 0x1ff406680d1078a) (w 0xf1636d80430eb2 0x1425c8c9b0879 0x23435c8863047e 0xf1458d83b9059a)) (q (w 0x1bfc02187750eb2 0x1d943b4875f0eba 0x232002c7630ffa 0x1d9c07283a701c2) (w 0x1da43af875d0dfe 0x234c1f283e307f6 0x141b78307083a 0x1d8c1c487fd0eca))) (q (q (w 0xdd415a8b4e81c3 0x1bfc3b380e10aaa 0x1dcc1f283fb0eba 0x1d94002836f060e) (w 0x3443b183890ffa 0xad41f340058db6 0x1d9c07284cd0aaa 0xb9420e88570eba)) (q (w 0x1ff43b2836f07f6 0xf6a070c7730712 0x1dbc393876b0caa 0x1d7c1d3808d0b9e) (w 0x1d941b783e10ed2 0x107446983890ffa 0x34407042b5800a 0xf3436d8307056a)))) (q (q (q (w 0x34440a40e1800a 0x38402187590db6 0x34409a8862856b 0x3840218759056a) (w 0x1d92002c6db000a 0x1b6c20287fd0afe 0x104c1fd8775000a 0x2dd43fe87650712)) (q (w 0x33407f83c281c3 0x1ff436d80430eb2 0x384002828504fe 0x33c1ec8694800b) (w 0x1ff400287650712 0x119c3b240058db6 0x4d649c841c81c3 0xad63c08e090e01))) (q (q (w 0x11ea166c7c90d45 0x14c2af43078416 0xf0e1978aa6874f 0xc2c2c4896d09b1) (w 0x18f41c9828d161a 0x86c09681490eaa 0x68c25b87510e86 0x4145778bad1a92)) (q (w 0x5244a38a908293 0x4b4303853c8293 0x5246878aa51166 0x4140d1874b096e) (w 0x35c2be41498976 0x12ec3ab41a391e2 0xe3c26241498292 0x2c43f643c5840e))))) (q (q (q (q (w 0xdfe1bf83828163 0x10163cd85170f51 0x202221ec44f0a91 0xd7c3a444678c96) (w 0x1ec544834d0502 0x74e4c481d280f7 0x2efa1a8c35100c9 0xa26219837b0512)) (q (w 0xef2145c5250515 0x14941db435f8a4a 0x562928014876f 0x2a008c5250021) (w 0x149453b400b8a4a 0x13162928b1a877b 0x14b2266c5251355 0x14942a8452d8a4a))) (q (q (w 0xee629283b88a7b 0x31f22a8c525134d 0x149465d457f8a4a 0xce29280328cab) (w 0x195a393c5251a1d 0x149468e46578a4a 0x1d4629288b28e97 0x16320e4c5250391)) (q (w 0x1494295458d8a4a 0x194629286508a57 0x1a4a039c52500e5 0x149412046938a4a) (w 0x126629284988483 0x14322e2c5250b89 0x149419e450d8a4a 0x1e62928078867b)))) (q (q (q (w 0xbfa18fc091063d 0xf843254225844a 0x84401986068a4b 0x54428a40338222) (w 0x10c13382630852 0x7643e944298ef2 0x47440c84608ed3 0x1efc25c873f04a2)) (q (w 0x1f261338261096e 0x1b822cfc59f0ad5 0x21143da87d381a6 0x1a6c06e87b48fdb) (w 0x206606e869a902b 0xc0442280531029 0x98c13083a30bde 0x1cfc3e487c704a2))) (q (q (w 0x10a621487c2902b 0x9841d185ef0fd9 0x1f243e3804304c6 0x20e61f687a68fdb) (w 0x1c423f6c7ed0ef1 0x263c22d82fb0982 0x10741d186290bde 0x1efc133826304c2)) (q (w 0x5023e4c7c90f8e 0x1fb43e488150ed2 0x13b23b4c8150976 0x1c8c3ae4135826a) (w 0xfb432547c98ed2 0xfbe1f784cc8fdb 0x10a2266c0af0d9d 0x1da43ae87230972)))))))) (q (q (q (q (q (q (q (w 0xc2c1c884f48853 0x1f1c13182610f6a 0x1eb406686bf0852 0x1da43ae86e1113e) (w 0x10c41944298fa6 0x98421480510602 0x10a63e4877904c6 0x2dc29f807f04b1)) (q (w 0x6542db806308e6 0x1da43ae80bb0f26 0x19242f985870ba2 0x98c13083011202) (w 0x141c27540638712 0x1de432082370bae 0x12840a7823f0952 0x9cc13382630e22))) (q (q (w 0x1f0c214827504ca 0x254c33d87cf00c6 0x98c13083010bd6 0x33c34d830d09ea) (w 0x227c06680510d7e 0x1da43ae826304c2 0xc341ce84f480c7 0x1afc131826100c6)) (q (w 0x18e067869b019a 0xae418680cf0d35 0x1eb4132826304c2 0x33435f40b780c6) (w 0x18c3d680b70722 0x99c09a40638f6a 0x1b8205bc42904ca 0x2ec164406380c6)))) (q (q (q (w 0xc042f887690eba 0x206209ac26304c2 0x1cfc031813500a6 0x1074314817e826b) (w 0x1c2c3dc826704c2 0x4d40b587690002 0x8de06c806282ff 0x48c2cc85af0379)) (q (w 0x21f44a9846109da 0xe4c05085ff0bf6 0x37fc3d682370d7e 0x1efc0bf80430ef2) (w 0xc000826704c2 0x5ac3b4875d04ca 0x5fe21487cf026a 0x5fc11bc4bb0269))) (q (q (w 0x21c1d5859082ff 0x46423982010a6e 0x14043148461108e 0x101c20e86010366) (w 0x8dc3df8383016e 0x99c13087790086 0x5fc031842904ca 0x1182031c7690eba)) (q (w 0x413382610246 0x609a816b0ed2 0x166c00084bb0f7d 0x107431481bd0b62) (w 0x4d43b48003016e 0x1202001c0630462 0x4388859d0982 0x17bc43e898f05f6))))) (q (q (q (q (w 0x9845db84e50cb6 0x9c4132826704c6 0x54c25040018852 0x99c13185ff131e) (w 0x1f0c09a816b0f72 0x17c454b8300816f 0x14dc239845b0c5a 0x164405080870712)) (q (w 0x1eb40008501016e 0xc11b8dff0f7e 0x994133826304c2 0x1da43ae851f026a) (w 0x60bf80630462 0x1452001c5430869 0x2552031c01b0362 0x33c6ad830108b2))) (q (q (w 0x14542f885ad0dbe 0x1e8400d82c906f6 0x192a05bc2d502a2 0x1ce4005413580ca) (w 0x5fe32c878a82a7 0x32a0dec8690881 0x2b6056805980b2 0x8de1c083630579)) (q (w 0x189a12cc4091b8d 0x3162130c48d05ba 0x2940078009019e 0x9962ba825e84c7) (w 0x3b44b342678002 0x17b423a830b0c1a 0x5e458a84190ed6 0x6441d188c51252)))) (q (q (q (w 0x9c612a83ad01ca 0x17b418580ed0ec9 0x3940c887730ed6 0x3b4072427384aa) (w 0xd5417440ed84aa 0x2394126830b158e 0x355c139847901da 0xe8c1d6827100a6)) (q (w 0x3b612a8383116e 0x15600080550ac5 0x53c11982390f15 0x1b42b6805502f6) (w 0x85c0f681e90366 0x204c394876f068a 0x231420e857701da 0x33aa076c2550746))) (q (q (w 0x5fe02180bb02fe 0x386c03f82471899 0x8e605d84b90826 0x91e05d84b91899) (w 0x386c35b82510d71 0x9c60688c5484ab 0x168a139c2510ee5 0x2fbc123825d0442)) (q (w 0x2ec25c84130472 0x9c2110c23912ba 0x10c61842398176 0x9740ea823c848f) (w 0x2ec5d780ff00fe 0x31320eac2470442 0x91c0ea827181fe 0x36dc30c41d58176)))))) (q (q (q (q (q (w 0x88403f80db04ba 0x2ec123827103aa 0x17920eac24701fe 0x1aec0b787810722) (w 0x35c06d80df105a 0x104c04682210976 0x2ec02181050eb2 0x9c66f3824783aa)) (q (w 0x68c4b9896b0e5d 0x8e40ea80bb04e2 0x18e437341a3848e 0x1dd436988090122) (w 0x37c068816f0346 0x23412380db01ae 0x68e11080bb03aa 0x1d520eac1d90cd1))) (q (q (w 0x67c12e423984e6 0x68c110810500fe 0x67e0ea80bb189a 0x1d8c3ba855d0209) (w 0x68c1288053084a 0x162c30a890118d2 0x9540cf8239073a 0x88406f816f18ce)) (q (w 0x1b6405d81d501b6 0x10c61881d501a2 0x8ba0d1cced033f 0x7561008bad03b6) (w 0x1a5a110c19f1a55 0x1b7211cc78101ba 0x946021824781a6 0x2e418684870db9)))) (q (q (q (w 0x17e430a82510f02 0x956021878710ca 0x34c212ec19f19a5 0x58423a844110b6) (w 0x67c00d80430f1e 0xb3c193831684e3 0x17e417d80a10df2 0x10c3bf86491202)) (q (w 0x128c127879084e7 0x1e1c149827308da 0x1d640bf830f032a 0x67c00d877f0282) (w 0x34c06e86970086 0x93e021825504ba 0x9562c4896d0d39 0x9740bf824f0f02))) (q (q (w 0x67c0a087590526 0x7fa127c0430f0e 0x1fc34381c301f6 0x10c3ac80af0672) (w 0x67c00d88990282 0x10c0478c648387 0x26c03a81fe811f 0x1e047048b5f043a)) (q (w 0xe240478de704a2 0x1d640e18029049e 0x23e021819f0282 0xa4c2c4818d195d) (w 0xa4704817f16f2 0x2eb425c88ab07c2 0x1024325847300fe 0x1d4c3268b850482))))) (q (q (q (q (w 0x10c3ac801b1132 0x36d20e1c19f0282 0x70c6f34241843a 0xc9c33c873c8387) (w 0x379c12e817f09c2 0x1d6400d88990052 0x70c1c4819f0282 0x10c3c3808f0f02)) (q (w 0x2bc03f81fe8387 0x50402187590386 0x1a446f341c3833e 0x6c44c808f0972) (w 0x19dc2e5424f833e 0x70c12781f11bce 0x67c0a08759011e 0x107c44c408f8086))) (q (q (w 0x67c0a087590036 0x10c047878f0f02 0x93e05580268387 0x70c12781d503fd) (w 0x1d643c0808f0f1e 0x91c0cf81410086 0x6c44c84bb0086 0x6746f3408f833e)) (q (w 0x1d64047821b0a52 0x67c00d88990282 0x2ea40bf419d8086 0x12e40b0802917ca) (w 0x7fc043809b015e 0x5043ac808f0252 0x1e3c0cf801b1132 0x10c3c381c38086)))) (q (q (q (w 0xdc4138823883ab 0x8e602186bb0f1e 0x1fc5f2825d02fe 0x6740ea82030432) (w 0x1d6404781a30f0e 0x6760cf81410086 0x226425d82390f0d 0x8645f282030036)) (q (w 0x67c0a087590436 0x5fc03f8043011e 0x67c0a080430eb2 0x70e12e81c30347) (w 0x289c03d8455076d 0x9846f341d5815e 0x252c0578c9f03aa 0x90429481ff03f6))) (q (q (w 0x4a43bd87870386 0x1d6400d8899011e 0x68c0cf81410086 0x226425d819d04ba) (w 0x1c8c021c19f0036 0x72c3a88e0e811f 0x1d0402181490216 0x2a920cec19f06d6)) (q (w 0x42c0ce81fd0ea2 0x10c0cf836b0292 0x67602187230976 0x1c9c707810b0ea1) (w 0xdb405782530306 0x1bf20cec043033a 0x227c016802f0a4e 0x3fc12981ff0a72))))))) (q (q (q (q (w 0x67c1b5836d015e 0x32a016c19d0086 0x255c3a741a3846a 0x1d0c0d18745065e) (w 0x67c1b5874d005a 0x1c0ce89f10366 0x1d1439682428347 0x1184316860102e2)) (q (w 0x21c0fb874f0872 0x1c09b810b0346 0xb43a182930086 0x6740cf836b0e9a) (w 0x3414065410b8232 0xdac0858aa51aba 0x9c3a3410b833e 0x13b43a2832711fe))) (q (q (w 0x1d5c3a784390ec2 0xe4c14e85fb12a6 0x2ac04d81b31a92 0x7fc0fd8755010e) (w 0xa4c021810b0c0e 0xdac3a6802d0e86 0x23e047819d033e 0x10c04780a50c55)) (q (w 0xcbc3d9408f833a 0x734330897312ae 0x1ebc3e081190366 0x7fc0fe800d04da) (w 0xb40ce88f10f62 0xb6021808f06c2 0x1ecc230891b02e1 0x13cc4b982930872)))) (q (w 0xf5c2f088ad0cc2 0x2ac04383611716 0x10c04786770232 0x10c092819d005a) (w 0x42e01681f7011e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,9335156013512968044752),(2,119309226369078),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,12885426239),(14,45195780318025012126042923592379932686),(18,767611684168092490685460398126),(19,1035928528602734689),(20,14362820694),(21,3800466176732372844561),(22,101167351906367),(25,1121499123834855559),(26,1121499123834839191),(28,891813343278465159),(29,1117019163707097185),(30,9150666050926625734753),(31,954879131560116373),(32,1135039060378001455),(33,1523775),(34,128103306305670),(39,1630361895557619754),(42,1751926095852224527),(44,10067517575),(49,69520318695538267999698986),(50,121510666362994),(52,1035946124077547667),(57,75264118786712700137832642),(58,42041886221535592520729387290466631795),(59,1134990673343619127),(60,8338914727845095194738),(61,75264487744113822135902359),(63,14429921343),(64,118210050842688),(65,34760233285634986286137366),(66,120410953302130),(69,34760417757580972276662294),(70,14362787926),(71,101167352102975),(76,11745304711),(79,100616656593031),(80,1540279456911474758),(81,626472924403049029917168238768),(86,14429593735),(88,7932937721842857205875),(90,13355960682153648021546),(91,69520318659500674216583215),(92,193520556769360),(93,1581239),(94,1139547610023633080),(96,911198830801367131686361899025),(97,14942272563558670942214),(98,19797934114),(100,107214867447922),(112,8855446061758579982390),(113,193520556802136),(114,1116998272919207993),(115,8264789916149141086255),(117,11745280145),(118,74962256289190363632484399),(120,183632468197390),(125,968370138360496274),(126,873792345753075846),(127,14429937839),(128,12323560071504011067406),(129,26911473698),(130,139102583791803),(131,32342566095817770724089870),(132,69521278376613707965841523),(133,101167352045631),(135,139103322202307),(137,1139534413333717165),(138,35738289111088),(139,1134986277444845630),(143,3383355),(145,1324087980348203014),(147,6125540270296251815459789973307426),(154,1139547609553887346),(155,1035923583082487942),(156,139102919409821),(158,138552894742666),(159,9187487455640946892896),(160,12885418039),(161,1139547611097473138),(162,69521277930738099442663474),(164,8523359635189950996526),(165,8265006132368071917718),(166,12987642818567015686224),(169,9187320822455069933703),(170,163834346553387),(174,95669055742090),(175,139104932995265),(176,9150422813657874776121),(178,85772108505145),(179,9335065929974877135021),(183,131956428898385),(184,12618090917005437362198),(185,11142342363015744405542),(186,4464634531777159290905),(190,4169428079252894523406),(191,131953677172799),(192,9150404799259365326896),(193,13087727702),(195,8080516173632235495562),(196,896338109720888330699430953002),(197,12323460989013405073422),(203,237499880882190),(204,1117015867454496920),(205,11142315338119512449041),(206,127005942538303),(207,1581119),(208,1121522766153703619),(210,106115020251312),(212,986405975937376371),(213,233651590217742),(215,106394327572154627270574144),(216,1035933475129811008),(218,76473745654655874479030445),(221,1035948325248360595),(222,930967483681179397312951549986),(223,4206308040657774854162),(226,100617193595030),(228,102816082624626),(231,100617327632498),(232,102816350888050),(233,9335043395481851289746),(235,819754100241612915),(236,139101174456495),(238,1139547609016713330),(240,15101067328),(241,1035946121862733938),(250,1558296054712647754),(252,824256598410469415),(263,968354193495605302),(265,6125842350033990642884360758747174),(266,12323560080300507349006),(267,9150666030035837517881),(271,508963937866727472),(272,136351858401343),(273,1117024664419123305),(274,6774572423133787505701352387002382),(275,9150449851753615007760),(276,9187577559522083152025),(278,680077632351952946),(283,74961665952865759953879190),(288,136901479940249),(290,6711361570),(292,4243237584543737692202),(293,4169432579004432842799),(294,9150666047623862616126),(298,34155954870290006558687295),(300,76473745578097979281309810),(301,1080943082922696719),(303,123314123386406113794048025),(305,100616992170131),(306,30226724568579883156127769),(307,3689785713937705353241),(308,69520318997284393587310651),(309,1035951067315855456),(315,14794739153262386675778),(316,1135033557652955235),(317,9150666008039900545086),(318,120410952777842),(321,13355924648408021164079),(323,3383358),(324,69519949891236442245816362),(325,116561924391106),(327,53332488618046),(332,100957333674372041076719688),(333,36573585072016539659739153),(335,9334597490182420095001),(337,126458200129735),(338,911200040095977512602188775471),(339,126457260597382),(340,32342381646398030214414350),(342,45338961468627338333454423),(344,76472675203001115533099033),(346,72543814282095357401219130),(350,74961665925842512922214550),(351,702640713217278014),(352,120410953375858),(353,594278926746445072829170303018),(354,118761685377159),(355,134155586650226),(356,28724166703),(357,6715101281621973057578),(358,8264825971336050040848),(360,2028466291749552949036331521163270),(361,837769589873303595),(363,6774587281134563412350251209130054),(364,16107970672),(365,13691871370),(367,1630361895557537869),(368,139102986526891),(369,2332747007691072294873394737102882),(371,1035930176594927674),(373,118761685409906),(374,7158178969948368552070),(376,134155586125907),(377,1042382087290659613793833115686),(380,1657386792527601681),(381,183623811153990),(382,183623811153934),(383,183623811121166),(386,193520556793933),(387,544971292194054161),(388,121198982830933380784816194),(392,1855545175393804336),(393,9150666047630171045977),(394,136349978918928),(398,8855446079355061403737),(399,93696215524046854884212761),(400,1540278906820018198),(401,115456573587507),(402,1540279456911474710),(404,12618117929805699014681),(405,4243192540849809039422),(406,7084369463005371957271),(408,8486484176285790109710),(409,9150404799263056519191),(410,950361788171845811),(411,916177787583101432530488442964),(414,596756620472206877527929012338),(415,972895731307700371),(416,1020099166546597742856454520880),(417,7158178972145177116786),(419,1540287703315832914),(420,120410684416114),(421,69521278381151396816289907),(422,981902380739747986),(423,4464621025927287545903),(424,8154442783510117376146),(427,13873626949019069382712),(430,544997681681326097),(431,1085491219483205826),(432,102816686727315),(434,1139532216458084546),(435,4169432573505733533710),(436,1859699),(437,12885418031),(439,53332488683582),(441,279253966913945622),(442,544999332492329016),(443,963870386017124491),(445,3539006),(446,3407934),(447,391858252256100374),(449,3506238),(459,1121496924475826326),(460,193522167455817),(463,2434136767347830231678982132613144),(465,3473470),(467,130872972157190267312922641),(468,124808731189362),(470,508942496181977135),(472,183624683593798),(474,111225603132089712731619362),(475,1121520016837673154),(476,1121515617918664857),(478,9335151509363584729282),(479,9187577554574884929689),(481,103367400765086945107173401),(482,36574175444400187866857527),(484,2454453846526764071806047716130878),(487,14698561629),(490,1504321037227180112),(491,100615448510550),(492,53332220035089),(499,30226576990133590396829762),(501,123709756645515),(503,76473745555579432731214018),(504,76472860111864444965453939),(508,9298280541962477576307),(509,53332220182590),(510,1504261105521393678),(511,75264635367604908268863682),(512,108203325485551235583762519),(513,4243233078742872473638),(514,74961665822190993291083838),(515,522480785270915134),(516,139104933027954),(517,8855256894083166822423),(518,4169450602750603173935),(519,75264192533143952200892568),(520,14698373267),(522,12987624806370683658327),(523,1441187618644942865),(524,66524816007216),(525,15436882022),(526,3440702),(529,436884901674221593),(531,522480784197009458),(533,544988887132012606),(534,986405979695497331),(535,4243233078743140909098),(536,13577452218726092701761),(537,279249568330498086),(541,916111901088998416896095567906),(542,1139531666165227634),(543,463901001410535438),(544,1693419987324829752),(549,12987642871347265273953),(550,1040432681274695833),(551,134704335839346),(552,134702188298408),(555,111230030661435568656228406),(562,96723215973969593341820976),(563,1121519467282448480),(564,1121523315305283751),(565,103371643899063401802555474),(567,1040449725516800150),(568,69520097334589041714610214),(571,1017931725567844466),(572,544997681681326127),(573,35737886384145),(574,4464621029226359275576),(575,540489686490611746),(577,1080969470195408960),(579,102265117949968),(583,8855486620552029077654),(584,1080966171660525626),(585,594281647309348233938868519050),(588,626472923665098192828168077426),(589,7343118675746135497015423893323846),(595,500915750973232424705161973518060919259202),(598,127005874454574),(599,93694961032858202682998803),(600,1657386792527921232),(601,2064609),(602,32342123342433154566053902),(606,1035927977571672118),(610,1121515618656944322),(611,1657386792527921200),(612,1657386792259289136),(613,1103499570611110003),(614,120410953146482),(618,15100739608),(620,3579064714900986707990),(621,76171219011314642461261996),(623,9335174029561080242357),(628,9298280537014675341427),(631,103371644061172647422779414),(632,481935193276989502),(635,1139547610761887858),(636,139103322153074),(637,1139534964968824946),(638,481935743771099198),(639,124259646742642),(641,1135007166018035737),(642,7969961809429587419274),(644,1121520566459342962),(645,139104932954226),(646,76473745609629226134683762),(647,1504255606821888014),(648,1040433780785995891),(649,136902151151792),(650,481939041164967978),(651,544988887064903742),(652,203417369329699),(653,69521130482871454247600144),(654,9298276030114096889970),(658,139104931954781),(660,6863017558368448749683),(661,75264524615082871973544130),(662,76473745555581632492617842),(663,950359589014364275),(665,1135044009322422387),(666,13355929156955920621615),(670,76473745654661923538010226),(672,1116992773615525945),(678,981902930294153331),(679,702640714290831409),(680,1040451924875952278),(681,1035946675981140177),(682,544992735422562360),(683,8486367028261465620518),(684,4243215057748501389374),(685,76472675203001665288912952),(686,986406528108871734),(687,130872972157190267312922638),(688,117269494288334069109948482),(689,1751936541212688390),(690,569508639874179046496250413171),(691,193521630584920),(692,6863013045421294633075),(693,11142297321521979711530),(694,26039058466),(695,842269347720290438),(696,1823994135250616326),(697,1842008533760098310),(698,27448344610),(699,3449143),(700,34155991687204314250936368),(701,14698561611),(702,963870386017198219),(703,8892344074404938547394),(704,91277847448039477437923375),(706,2482238),(709,1585333595798175824),(710,1085484072456175761),(711,569508639874179046496250486899),(713,27112800290),(714,12550791341),(715,34155991763778153507987503),(718,3350823),(719,6125550174724662433780809840582690),(722,9298280537015010918515),(723,75263971167721363864731762),(724,1121528812863414441),(725,623997044287575753677314777203),(726,3547439),(729,886434588225968631786351575087),(730,12550561906),(734,3547447),(735,1116958682111197208),(736,3350841),(737,1441214007528063023),(738,9335174021313870708850),(739,7626800098753644282063944331755574),(741,1139547610090455154),(743,62128917250110),(744,3547457),(745,3187015),(746,886434588447329560670866243631),(748,66499000275189672247255095),(749,1098984973653106802),(750,14942313105852063088706),(751,15052993570294320398402),(752,1035908187906162790),(753,118207567044679),(755,8855220860884947025976),(756,14759061656808184365106),(758,4464621029225822404656),(759,3481935),(760,3514703),(762,3187027),(763,1099002568590942322),(764,3383639),(766,4243233078744013266991),(768,3514711),(771,1121499123901980838),(772,842274297670320242),(773,846825948315481241548315213846),(775,3514715),(776,9335169525958097338483),(777,1080944184179867760),(779,8265105217604838694970),(781,123314123386405015691821122),(782,931005871429744064899861381174),(784,96723216019022085041406000),(785,9298280536463375671411),(786,16643981328),(787,1139547610493157490),(788,3449191),(791,127005807738934),(792,3948067152569081397310),(793,235850210787342),(794,968375087236817043),(795,12953452601),(797,463919145969762326),(798,1044962120431878259),(799,134152969150578),(801,53332220182587),(803,1116972981198831736),(805,139104932823154),(806,1139547609419415666),(807,16980344949),(808,9187564034978970435768),(809,139104395952301),(810,842273747646120104),(811,9335174004269225582706),(812,1080966727188471920),(814,11437499272096421175334),(815,8338910223695174844530),(816,80273610948714),(820,2064577),(822,614090803521092522911132483632),(823,1139532215182966941),(824,846818694760842776950768074774),(825,139104328523890),(826,14429839495),(827,1884387),(828,1859759),(829,3416427),(830,56524034345510701504708722),(831,12550856851),(832,1035913683920576611),(833,1540347076876484630),(834,508960090112999494),(836,916145150349553536621353631794),(841,626470505961055440206086897858),(846,34155954870290006558629910),(854,1585333595798208599),(858,684627416971264024),(864,1139547609419292786),(875,7785363769252576936051),(886,1134986278518399025),(890,873801143792222322),(893,299615645461887267889878343702),(896,8855446063957603237946),(898,139104597442729),(900,864771402066083904),(903,120960977641586),(906,8043645190834743615543),(908,981864992377716826),(910,4868253728863219608412470685163542),(911,12282355847),(913,12550856818),(917,36573880323514957749043234),(919,986405975937335411),(921,8043645166646024732734),(923,76473745587107379573063794),(925,864770300876300352),(926,1139547610090717298),(932,9187577558973267247304),(933,98967590625448),(936,102816619495563),(937,1139547610493419634),(944,111829881547431942942285874),(952,12550840434),(958,14698078355),(962,34156139382768388725407758),(966,8080110801832989147158),(975,4543636121564092401994488598765615),(979,120960977657970),(990,1035943925054292115),(997,9298280537012527595635),(998,9298122867039265226814),(1003,136354542829625),(1005,1932092624492707862),(1006,981904029939548275),(1010,139102986346610),(1014,1139547610023682162),(1018,100616455217266),(1022,15100985398),(1026,1139531115805458486),(1030,986391135013396614),(1032,8855274860648692310059),(1035,32342123342433154566053905),(1038,6125901788082387373775800200724527),(1039,93698613911553948539871270),(1042,69521278372133197947863087),(1052,1139534415481462898),(1057,1035946675981140168),(1058,1504264404458881094),(1061,1049465171511795922),(1062,4169401058205087760431),(1064,9150621011627119288416),(1065,9150621011629736509529),(1066,9150666047626010296409),(1068,864770300876505137),(1069,3088753),(1070,9150593986187708997784),(1072,3383599),(1073,105565331505215),(1075,8486511163792654278743),(1077,13872496542763753201752),(1079,1139534415615557826),(1083,1117015863360421977),(1084,16107380848),(1086,3481959),(1089,139102985822317),(1091,2064537),(1092,126458267320470),(1098,74959009283906837427200087),(1099,11142315338119512449038),(1103,14429905038),(1104,11437526296992653131814),(1109,139104596893867),(1114,864791193812328511),(1115,3514721),(1120,138548264124550),(1122,3481903),(1129,3449175),(1134,1040432131183337622),(1136,9150593984536427307062),(1138,9150593972441799458873),(1139,14315123807345938333762),(1141,2892079),(1142,12322934004627232448526),(1143,7932924192900087103622),(1144,11745280139),(1145,14430003350),(1146,2064529),(1148,1008911881861857343),(1151,139103322202322),(1152,3383631),(1153,2892111),(1156,76473745654665222408388792),(1166,13208413754460270542886),(1167,12550791307),(1172,3481969),(1178,14698496083),(1180,3449203),(1181,7084382987553988771984),(1182,8486484158686758821927),(1183,41376927422658410936198717563786805270),(1187,12550873269),(1189,116010826260627),(1190,11806997156850951454767),(1191,450396248902615046),(1193,3416435),(1194,91277847263391892178780174),(1196,12550594707),(1200,15033966688),(1201,139104395944141),(1202,873799495061913738),(1203,8486511180284925698087),(1205,14161502355),(1207,13208332681418425950255),(1209,14698561674),(1210,8486322008206566809616),(1213,111225640025575111036100625),(1218,8264848476690272755769),(1219,139102919475357),(1223,3481963),(1239,1080943079768596527),(1242,981863890114265169),(1247,118211594494102),(1253,1116998273120706712),(1255,7084387452663326171179),(1266,136903694032953),(1271,868376),(1272,8486326530506415587462),(1278,1657386792527921249),(1290,8486186851289478258712),(1292,1504258906229702670),(1299,136905573990569),(1305,1121520016703504534),(1307,139104395993293),(1310,6863017558368784269427),(1314,450396249506594822),(1321,1121520017039089872),(1325,8486331036855090659496),(1327,13208413754460270772294),(1341,12322934004627232448586),(1343,11806425149669825175577),(1347,247614305093047990156351782930),(1355,1228815),(1356,14765744211),(1357,1040449725516931207),(1362,824254399454986286),(1365,1666466560019808338),(1370,14765744203),(1375,9335174029561080512725),(1379,193521630584924),(1380,12886089792),(1381,200118633341003),(1385,118761684885575),(1390,12885426192),(1391,1630361895557636173),(1399,11677450286),(1406,16912719896),(1409,1666466566462398514),(1422,1040450275608289415),(1428,13651730146204790308946),(1430,1139547610493149365),(1432,616564265785070719723181252782),(1435,842273746773524627),(1441,9187564044322335940742),(1442,112443752355270242096283730),(1460,11437499272096421175318),(1464,14697603155),(1469,968376736504135827),(1470,12618090910408166268950),(1471,12618090910408166268998),(1478,67707852753721205614714937),(1482,9150404798711757217846),(1490,10268860558),(1491,981904030141407378),(1494,12416393279),(1495,139104932987061),(1497,1630362445917298730),(1500,1121523865061097589),(1504,1139533865859899488),(1508,842273747042099351),(1510,873796744135131270),(1514,1035946125889290374),(1517,9335151502766045298844),(1529,128107534688406),(1530,15033573472),(1531,15033171984),(1534,873801141846098054),(1540,864787345521631296),(1541,118211594363033),(1542,12886155328),(1543,1080963972637270070),(1544,1035945574924869696),(1546,995415378779332754),(1549,16108011567),(1554,1116978479696191577),(1561,12953501750),(1564,1504261105521393734),(1570,105565330948159),(1571,968374534997622918),(1572,968374537145409671),(1575,968374534997680271),(1576,1974499),(1577,14430036103),(1589,139104597442732),(1591,1035933479626129471),(1593,864791193677455376),(1609,9150548930945954291766),(1610,1013431426891563062),(1612,1117015863091470423),(1616,131955691233424),(1617,287236849679589296934451019839),(1618,1117015867252736089),(1621,12322888965331752443921),(1622,6752183951195412414550),(1626,1008923974476578905),(1632,139103322202314),(1636,138548129570897),(1637,85771571437649),(1642,118209782341771),(1646,138553900851271),(1648,75264635363083714307678358),(1650,12282126478),(1655,873798944500670602),(1656,123707943550992),(1666,101167351849095),(1675,100615448510488),(1680,1080969473349263407),(1688,1657386792259166225),(1690,1035907085978312785),(1692,13726043988680449474610),(1693,120958292828307),(1695,13872496542763753201720),(1696,12322934004626560786446),(1698,75264635291046463315312792),(1699,6715299469142836846608),(1709,864770297587687439),(1711,12322888965331752198158),(1717,1523770),(1718,15975362285431414972430),(1726,16107659376),(1729,113643491624268673533354039),(1730,1612345298024849446),(1732,8855121769051915493463),(1733,139104060399773),(1736,1080925488857841736),(1742,7158178974346951868550),(1743,109417121718475985345011759),(1748,1116994970222714923),(1750,139104597442741),(1753,1080966172666880043),(1758,7896048737292582436950),(1760,8486466127797655748697),(1765,1080990361923018823),(1773,1135024764042879065),(1778,102816753836183),(1784,8486470663287348846742),(1797,963856092365594713),(1798,14429904911),(1800,8855139770254943256638),(1803,1116971880478531599),(1812,85765866774571)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25cc21c80830f65 0x178444a826d0f8a 0x21c1b08bcd07ae 0x181c016809b0156) (w 0x6cc0ce80430c12 0x10c2b7810b03f6 0xb601680ab011e 0x90a019c03302a5)) (q (w 0x32c05281f305da 0x1d0c38f87af0086 0x67c016807f06d6 0x17438f8dbc8107) (w 0x1fc1b587430106 0x176016819f0086 0x56c38f87f50cf9 0xb5415440838086))) (q (q (w 0xa4c4b98719011f 0x19842f0826d0872 0x42e0a7805d01fa 0x12ec08580a5166d) (w 0x10c0ad871f00a2 0x251c021410b8106 0x1bec3234125805a 0x29468b85e10436)) (q (w 0x12e4065817f010e 0x42c0a481250e96 0x1c7c0ab815b0106 0x1fc021801b06d6) (w 0x20e02e819f005a 0xb40218de50195 0x19fc0d487448217 0x1fc3a78439011e)))) (q (q (q (w 0x1c8c028814f005a 0x20c0cf836b0216 0x1d3402e82930086 0x176041819f06d6) (w 0xc445585310c79 0x2cdc11080fd0eae 0x1d04016807f0292 0x42c0248aa50e46)) (q (w 0x10c041819f06d6 0x176021823f00ba 0x1740f8823d0085 0xe4434e402d805a) (w 0x37407588f9010e 0x12e43b780ff011a 0x50402184bb18de 0x176016819f10c6))) (q (q (w 0x32c1ef80870d05 0x286417d8051059e 0xbe432489010bf2 0x12e43b7801b061e) (w 0x50425d8c6f0526 0x67c43180ff011a 0x1ae203fc02d0086 0x50401680d500ba)) (q (w 0x1445d2405d833e 0x11cc48f872f06ce 0xe24470853f0c9a 0x23425d8c6f0526) (w 0x1dd400d819501fe 0x12e43b7805d18e6 0x3645d688630086 0x954016819f0282))))) (q (q (q (q (w 0x12e43b780d911f2 0x50425d8c6f0526 0x67c43180ff011a 0x22d2041c02d0086) (w 0x10c47880cb030e 0x23e0cf802d10c6 0x1bec397850b0ee5 0x23c043877d0afa)) (q (w 0x128c3ba80830d72 0x31bc02e8c7300fe 0x6c25c876f0976 0x218c07f808d0282) (w 0x1760168043033e 0x21f44c7849b05f5 0x12f40b885ff0bde 0x311416a84b90ede))) (q (q (w 0x12ec63782930ec6 0x3fc046814100ba 0xb4021819f10c6 0x3fc03d873c80ff) (w 0x1dd425d86790972 0x218c0a0804300ba 0x136203dc19f005a 0x35447c88e102de)) (q (w 0x20e37d86b901b2 0xa4c03f807b0ee6 0x12e43b784bb18de 0x218c07f808d0036) (w 0x10c0cf8141005a 0x6c041876e80f7 0x23414981410ee6 0x10c0cf886301fe)))) (q (q (q (w 0x31bc25c807f805a 0x12ec0cf802d10c6 0x20e0cf802d10c6 0x67c01684bb10c5) (w 0x7445d38abe811f 0x19dc2ed873d0e6e 0x20c204808f0972 0x1dd443180ff0ebe)) (q (w 0x67c0a0802d00ba 0xc2433140838086 0x254c5a282fb0762 0x17fc2fd83550bde) (w 0x22c1498171055a 0x12ec16a8c6f097a 0x1d9c25c8c450ede 0x234041832f00f6))) (q (q (w 0x1d8c021886301fe 0xb40cf814100ba 0x31ba03dc51f0002 0x1ec25c807f0976) (w 0x1ee0cf802d10c6 0x50464980d911c1 0x67c016886301fe 0x216c22b407f8086)) (q (w 0x23e43eb80dd0c3a 0x31bc14984750d0a 0x31143b784bb05aa 0x3fc046801b0972) (w 0x10c02e876310c6 0x67c0a0802d0ee6 0x13e447c401b80fe 0xa4c15686850e6e)))))) (q (q (q (q (q (w 0x19e425d82d518de 0x23425c8c450ede 0x1dd43b1886301fe 0x67c0a0802d00ba) (w 0x6c03d80870086 0xb40a087fc80f7 0x2eb429d407f833e 0xe4465186b90a02)) (q (w 0x1cdc03f88f90616 0x19e425d8c6f157e 0x23425c8c450ede 0x1dd43b1886301fe) (w 0x67c0a0802d00ba 0x1ec1c4801b0086 0xb606684148037 0x10e0d98501058d))) (q (q (w 0x41d085630c09 0x3e46c2872080bb 0x219c3ef407b81e6 0x45c18682cc80ff) (w 0x162a041c01b0f9a 0x6c1bd408b871e 0x2e61c880b8811f 0x13c2085c01b07f5)) (q (w 0x6c2108561055e 0x454341178002 0x5063258836824b 0x5263798987106d) (w 0x1f40a441538692 0x5fe13186f28293 0x5c5e685510375 0x61e03e8009001e)))) (q (q (q (w 0x6c20181e70641 0x5260a4823c833b 0x2bbc4158585112d 0x23740bf419f8036) (w 0x61e05281870376 0x34c401816f0171 0x1f8c0bf80eb0de6 0x47c30a80a5030e)) (q (w 0x21e436681490f16 0x1f8c1c483d481d7 0x5bc043840b07b2 0x34c38e86ab1006) (w 0xe0c2f880d1019e 0x1e2c07588790036 0x3ae37981530292 0x200a0a4c205082d))) (q (q (w 0x204c39480d304ca 0x3ac3f988790d9a 0x3ae379801b0002 0xc7a0a9c0cf0de5) (w 0x5e20bfc01b023a 0x6c0bb41798036 0x5ee00d817a82ef 0x7b20c3c01b03d5)) (q (w 0x6c1a041a38036 0x73600d81e88387 0x29120eac01b03dd 0x6c1b741e78002) (w 0x7ae00d837283d3 0xdd20f6c01b050d 0x6c20e41ef8036 0x7de00d837c83e3))))) (q (q (q (q (w 0xe8a0fdc01b0705 0x6c27e42198036 0x8d600085708443 0x129a11cc0010ae5) (w 0x41f342438002 0x93e0008276848f 0x239a128c0010bb9 0x42ef42538002)) (q (w 0x976000856284ab 0x2bba130c01b0ab1 0x6c49f42658036 0x9ce000872a84e3) (w 0x101a13ac01b0805 0x6c14742778036 0xa3e000894e850f 0x10ba14ec01b0855))) (q (q (w 0x6c21942a98036 0x30e00080c2855b 0xae6000801b0791 0x49a16ec01b08f9) (w 0x6c2aa41278036 0xc0600d8e1085d3 0x173a184c01b0af1 0x6c2f643178036)) (q (w 0xce600d855a863f 0x4521a0c01b08c9 0x6c31d41158036 0xd86000839e868b) (w 0x14521b1c0010c35 0x6c31843678036 0xdbe00d878c86d7 0x84a1b8c01b0a35)))) (q (q (q (w 0x6c21342138036 0x5f600d817c86e7 0x93215fc01b057d 0x6c13d424d8036) (w 0xdd600d866c84f7 0x5d21bdc01b0e65 0x6c25741758036 0xe0e00d862086fb)) (q (w 0x179a1cfc01b0759 0x6c08343a18036 0x51600d8144820f 0x6000801b04bd) (w 0xf6210fc01b043d 0x6c158425f8036 0xb0e00d82c28563 0x8b2171c01b05c5))) (q (q (w 0x6c2ec422d8036 0xeb600d84f08747 0xa7a1e4c01b0a2d 0x6c202429f8036) (w 0x60600d818087b3 0xad2144c01b0511 0x6c1e242b58036 0xdfe00d837e878b)) (q (w 0x9221f3c01b0e01 0x6c4aa42498036 0x100e00d847087f7 0x92165c01b0595) (w 0x6c07040258036 0xcae00d832a81c3 0x3b2133c01b04cd 0x1940a0401b8036))))))) (q (q (q (q (q (q (w 0x50637a826481db 0x7aa202c91f04c9 0x3052191c1ef0646 0x684039435186a2) (w 0x686087869280e7 0x2472152c4bf0549 0x2a6a203c2dd0bc6 0x9521d4c6770752)) (q (w 0x107614884138aea 0x107e0c7805302ed 0xae3f48ddb0055 0x10863f486d30122) (w 0x1082212c5ef0431 0x2a5c50c4421910e 0xc340438425884a 0x26c21244278fd2))) (q (q (w 0x10843ba84270056 0x1f6a015c30d0fd2 0x5d40f581fb09c6 0x78a0bac2090122) (w 0x82c41e41e3814a 0x140417844218da6 0x1e8a178c86b068e 0xb8c1244425939e)) (q (w 0xa4c31981fa8493 0x10a61c4810a884f 0x18542b382b708fd 0x10be1f083388857) (w 0x5e2215c42b0991 0x314428e44338232 0x115e08e81a288ab 0x68a22cc5bd03a9)))) (q (q (q (w 0x1164047446192ce 0x35b4047445992ce 0xe1a232c8010f02 0xa2a1c3c3850fba) (w 0x992236c8f3137e 0x8140d144718972 0xc5c2f182fe88fb 0x7ec2f8879b0906)) (q (w 0x14fc0a3840e88ff 0x33c3784045808a 0x120606886f0828f 0x9d2246c1b70875) (w 0x992010c0210046 0x55c13240238b2a 0x126e149807e82af 0x192c3a9848506c9))) (q (q (w 0x1d8c130876a86cb 0x10be21781e8894f 0x192a0e4c1c904c9 0x234c27744a99a8a) (w 0x129e25381f10122 0x26d2257c3c50fe5 0xc5c41144b984c2 0x132628082768983)) (q (w 0x136628081b30289 0x1f52270c8e101c1 0xc2c1b544e38e7a 0x1fdc41a8827105e) (w 0x113610e844c89cb 0x20a4275c02b0d61 0x192c1f983b889e3 0x31401244f386ca))))) (q (q (q (q (w 0x5ec4088178804b 0x65418c81c2818b 0x70e185842a82f7 0x131a18ccad31871) (w 0x1af2263c445088e 0x8d42d043298652 0x13d632481c2846b 0x20d225dc4bb04c9)) (q (w 0x27f227ec6ad158e 0x1ca2223c445088e 0x2ca2283c0f302e6 0x80c2034515864e) (w 0x42436b894b0232 0x90a203c0b117aa 0xc5c5638399072a 0x92121c4470616))) (q (q (w 0x1dac0db820708f2 0x15dc411880b0e42 0x2b2c1b3439583e2 0x199c69c8233093a) (w 0x7c449c85750c8a 0x95224ec4390467 0xfb45e04517855e 0x15d433383568a37)) (q (w 0x209c0b887f686af 0x149e16a84268a3b 0x2cc2298c2110c69 0x14b41b243af875e) (w 0xcec1d288428a73 0x14a610d8528874b 0xffa2a1c6770e79 0xffe16084090a5a)))) (q (q (q (w 0x14b42a8c84b0a6d 0x192a296c2c10812 0x1924215455587ee 0xc9c555442b83da) (w 0x139a2acc8430e92 0x14041b9455b8c9e 0x158e146863c8ac3 0x1176222844308b9)) (q (w 0xf4c1b98883093d 0x7dc33d83e107a2 0xf4e06a816e87a3 0xb5a13dc27b050e) (w 0xc2c5638293088e 0xc5a16bc38d0716 0x20f441b838b871e 0x15441938b44893f))) (q (q (w 0xc6419b456f8a3e 0x198c2b7850104ee 0xaac129824f0bea 0xe241aa8adf0ab2) (w 0xb9c1f38491158e 0x22dc2f887830f16 0x19ec0f8893903f6 0x14d2127c36d03ee)) (q (w 0x174c14c425385c6 0x180c2de817e8533 0x6360c6828882ff 0xe8a171c525050d) (w 0x42a18cc5490a02 0x309219bc16f184a 0x5bc08580d101ae 0x93c15a43a381b6)))))) (q (q (q (q (q (w 0x24e4340855a849f 0xad60db83e103e2 0x93a1f3c3270aa1 0xa62127c287056a) (w 0xb5408b80b90736 0x22dc2f886e70d66 0xc64085828703f6 0x111c12784530dba)) (q (w 0x192424080d101ae 0x5bc14383e103da 0x34437983a301b6 0x45e4b080d10df2) (w 0x93e2e583350e79 0x5bc23184290ea5 0x19cc127867701b6 0x19a408b83a30176))) (q (q (w 0xf0c3fc411792c2 0x15ec1b342998da6 0x7c449c84ed064e 0x1a3443b825e856b) (w 0x34406d80d704bf 0x34437c811702be 0xe4c0ba411792c2 0x5d6187836a82bf)) (q (w 0x33743fc830f0759 0xb5641888370d62 0x992094c12904c9 0x17c132412f825e) (w 0x1860b5806080bf 0x9920aec16b02b9 0x4c4132415b82b6 0x16e02d82648263)))) (q (q (q (w 0x6b20c2c18504c9 0x5ac09b41ad82d6 0xc660b5893a826f 0x159219ac16b0f79) (w 0x5ac2c7439b82d6 0xf0e60482648747 0x99201cc03904c9 0x312413244298bb6)) (q (w 0x15960b58b42888f 0x296a2b7cce104c9 0x5ac4f8457182d6 0x15e666a82648ae7) (w 0x9922bdc8f104c9 0x5ac034414b8296 0x161632c826480d3 0x84a2c3c71f04c9))) (q (q (w 0x264132421382d6 0xe860b583a08133 0xb0a2c4c67504c9 0x5ac28242c382d6) (w 0xbb617682648a0b 0x99207dc0fb04c9 0x3fc132413f827e 0x7660ec826481ff)) (q (w 0x67a131c16b04c5 0x1134132419f82d6 0x5ae0b583ae889b 0x9921d7c52904c9) (w 0x2c41324407880e 0x996339824e8163 0x30ca294c4a30a15 0x45e06f80bb022e))))) (q (q (q (q (w 0xff6187805307f9 0x81c0f6866b06ad 0xe860a983a086af 0x190a2c5c1390dd1) (w 0x45c3d5458f871e 0xc2618783088b23 0xca2021c0430399 0x65418443299822)) (q (w 0x1e1c3c5869708ea 0x165606986f68613 0x14fc29d8b031095 0x192c29680648a77) (w 0x3d404a828e8a5b 0x4742b581d506fa 0x1c0c2cf87868a7f 0x14fc390843a8b33))) (q (q (w 0x16b40c88599036e 0x7c449c808f0b7a 0x112422184e68a7f 0xdf404a825c8893) (w 0x1b411a4599811a 0x68c00f80f502aa 0x10fc2b5865d039a 0x1c84246401f823a)) (q (w 0x7e0c8801f0f0e 0x2ee20aac0d90d99 0xc9c22f837308e6 0x21c1c28381051a) (w 0x18a404785bd03aa 0x23411ac3b303e2 0xece06c86d286e7 0xa2a11ac2350b31)))) (q (q (q (w 0xa2e26283f9074a 0x7c449c844904cd 0x108c36943a5836e 0x123623d86b088bf) (w 0x15ea257c4af0fed 0x33435e44c58afa 0xc5c2b5c39d0dbe 0x16663d4879b0f4a)) (q (w 0x1e922cdc1950229 0xe2e3d4879b0716 0x16f432e80f30049 0x7c449c8449011e) (w 0x27423f4025836e 0x6bc1ce8d5b0d7a 0x45c3d2879b019e 0x167e08b86de835f))) (q (q (w 0x23c0f785bd0085 0x168606786aa8087 0x24e40db893509d9 0x64421545a383e2) (w 0x1c0c3bb878b0922 0x158e08c85628923 0xfba248c1170921 0x2dc427643ef8502)) (q (w 0x1e6c24181b1050e 0x20822d7c1f11272 0x2004415882f0486 0x90e0f686490c2a) (w 0x7c449c8a9909d9 0xe5441345b1836e 0xfdc13d86e88b6f 0x16dc21c85b107c2)))))))) (q (q (q (q (q (q (q (w 0x6dc2d781e50486 0x21622e7c1171ad6 0x14ec1018115028e 0x159c1c482d7011a) (w 0x1854400882b1042 0x7ec2f881ed0c92 0x51e1e681f11272 0xacc12886651a71)) (q (w 0xf8414381e905be 0x13b427385b106a6 0x6dc22481f70cf6 0xb5e28f81f11272) (w 0x65436480d50d4d 0x208c01284f5040a 0x7b416b80f90872 0x146c2d840f98a3e))) (q (q (w 0x173c0a380f904d6 0x6dc0f281170b5e 0xe241f340f99ad6 0x1a242b384ed0a02) (w 0x16643d281b104d2 0x24e40f686150f36 0x1bc147414783e2 0x19745b480f30242)) (q (w 0x6dc224808f0b7a 0xeb2037c1f11272 0x8143fb83610522 0x159c185806f0a46) (w 0xd4c22481ed0c2a 0x7c449c84e709da 0x7dc33d8adf036e 0x3ce0f285b70872)))) (q (q (q (w 0x3ce07983c509c9 0x20d4090c3991b21 0x185413d8adf01e6 0xd4c0fb867b03da) (w 0x16dc21c84e709da 0x6dc0f8893903ca 0x3cc472806e81e7 0x90c2db843909da)) (q (w 0x6dc0f8893903ca 0x1fc41d289ee81e7 0x1992121c8010e4a 0x23469c838d04a2) (w 0x2b1c1c48adf0aa2 0xc9c1a985010ace 0x79421c84ed09ce 0x7dc33d81ed0c2a))) (q (q (w 0x7c449c81b70892 0xf8c28b42518a3e 0x2b1c2ba8305075a 0x1c8426087ef0616) (w 0x11240f6861504a2 0x90c0f88939036e 0x1ca424e882284a3 0x6dc22481f70cf6)) (q (w 0x1542147c1f11272 0xc9c280806f171a 0x1d8427684e7011a 0x9443ff87eb04d6) (w 0x3cc28f8243051e 0x79408b80f9028e 0x35ac0db81f11272 0x18541e78ac681e7))))) (q (q (q (q (w 0x10e4276832703da 0x20a40db81f11272 0x35ac07988371062 0x2bf207cc0f31012) (w 0x1cd43fc86f9074a 0x20246b580f301f2 0x13242a440f381e6 0xb9c1f688ff064e)) (q (w 0x8142cd40f981e6 0x51e06e86bb0d2e 0x1b2207cc0f90f21 0x10e40128243840a) (w 0x6c406c80d30de2 0x24e408b83ed0ab6 0x3e40db80f303e2 0x1b4c102806e84a3))) (q (q (w 0x7c449c843909da 0x20c441480d9036e 0x94408b80f30f56 0x3640a340f981f2) (w 0x3cc3c581170eee 0x9461d58550828f 0x9443d4841d14bd 0x1404252832706a6)) (q (w 0x9a41bd868909da 0x1e843d287a30362 0x112431481e50e0e 0x9a60f88939036e) (w 0x1ba147c0d30de1 0x40c3318d39040e 0x24e421c84ed0892 0x1c5a16bc1b703e2)))) (q (q (q (w 0x16dc16b80f5016a 0xb5e0fb867b03ca 0x80c38a8473077d 0x1d84149806f08b6) (w 0xc9c2808251011a 0x79421c84ed09ce 0x6dc0f889390c52 0x81406c86c880df)) (q (w 0xa3c16b806f004a 0x3cc07c814704d2 0x6e42f44025822e 0x5cc01081e70206) (w 0x1e2c08e8475018a 0xb9c2d987890eee 0x45c38187830f0e 0x18a404785ad03ca))) (q (q (w 0x1be01281f11272 0x17542c084c30a69 0x1e843d287a30362 0x80c1b940c583ca) (w 0x7c365853f023a 0x16f40f2882b1042 0x31449c81b70892 0x7dc33d802500de)) (q (w 0x23c2d681f10c52 0x29fc417851f022e 0x7b42e4882b08f2 0x19ec012806f018a) (w 0x16b40f8862903ee 0x197200fc117011e 0x3ce08e858104ae 0x128c0618d8b1279)))))) (q (q (q (q (q (w 0x5cc1da85930236 0x208c1ca86ef0322 0x7c0a8850701e6 0x1bc0db8449018a) (w 0x7b432481e5022e 0x18a404785bd0b5a 0x7dc33d81f11272 0x3143bb401f804a)) (q (w 0x18a404785ad022e 0x940fb867b03e2 0x20c407988288187 0x94061801f00de) (w 0x7e04785ad0b7a 0xb3c24a85a30f31 0xabc4fe8845075a 0x17c40f68649056e))) (q (q (w 0x7a012c7a503f6 0x34c4345406f8976 0x31607a85068187 0x1e0207cc4530921) (w 0x29fc35d80f901b2 0x45c3bb878b08f2 0x1bc0f685c9003e 0x91c2528bb281f3)) (q (w 0x2b1c012835507a2 0x18543cd84830ace 0x11240fb867b03da 0x5443d281f11272) (w 0x3e40db81170f46 0x9608b81e100de 0x40e41581910705 0x170c1a080cd0a81)))) (q (q (q (w 0x7940f685c90322 0x106406789ae828f 0x51e0a386f3106a 0x24e40db84490875) (w 0x23c2d680c503e2 0x1c42b0854683cf 0xed408d84a304ba 0x19240c881730ada)) (q (w 0x7c449c844903da 0x54404785ad018a 0x107c2d04071836e 0x544038811b8de6) (w 0x114c0a3851f03ce 0x7c012808f0b5a 0x1644012c0f900de 0x51c28f81c280e3))) (q (q (w 0x192400f84531012 0x10406281ed106e 0x16b40128071022e 0x29fc1d9806f011e) (w 0x17240128071106e 0x99200fc06f03da 0x1032012c01f03ca 0x192c28583e10946)) (q (w 0xc3c24b82fc8083 0x1be20f82f900a6 0xae2038c47506ad 0x1e843cd87a90ad6) (w 0x20ba07cc1170f3a 0x203c392822306ae 0x1a943478070828f 0x70e20c81950d4e))))) (q (q (q (q (w 0x1ba443b86eb0571 0x70c06a80cf0dde 0xd840ca842283cf 0xeb406782910d5e) (w 0xc2c18283e30dee 0x201c12687f704f6 0x1e40f3881b104e 0x51c0f68615011a)) (q (w 0x7c0f2867701f2 0xf145fa81c2828f 0x6541a041c3803e 0x70c37b80cd0c4a) (w 0x51c0f685c903ca 0x48207cc01f01f2 0x9ec3f983e507c6 0x185433b801f00f2))) (q (q (w 0x7b441a81e51006 0xd64139412181f2 0x22c6c181ef05ca 0x48404683130d5a) (w 0x1e944018835042e 0x79407c87291046 0x45c0f6866b0c2a 0x167a090c4bb01f3)) (q (w 0x48416488b7035e 0x2320a3c1170f52 0x45c0f281470716 0x11e427a8806828f) (w 0x16b40a380c50322 0x114c09081ed011e 0xe8425d412181f2 0x79409087a5042e)))) (q (q (q (w 0x66a07cc0f9022e 0x120c17141218326 0x9425d8676828f 0x1e6a0cdc0f90327) (w 0x45c00f80f9028e 0x10432b86e8835f 0xc020e1c39f0406 0xd9409c83e10712)) (q (w 0x128c3f982cf09ee 0x36cc29a804f06ce 0x19ec0e1882b1006 0x3246b581af03ee) (w 0x19dc21b801f03ca 0x13e0cd80f9004a 0x1bb422f40f98b22 0x3e437c80cd019e))) (q (q (w 0x13c404804f106e 0xb1c03281d2809f 0xe4c046807905d6 0x34fc16e85010712) (w 0x1e8406c86bd01ca 0x7943d484bb0cee 0x19ac027801f0f4a 0x1eac0c9811703da)) (q (w 0x1b5403840f9822e 0x34c37986ef0dd6 0x7c07c84bb0b2a 0x13a038c193009e) (w 0x1c603880f98966 0x1e943d1812119e1 0x13c0388d6b022e 0x26bc07486f28327))))))) (q (q (q (q (q (q (w 0x3640728341073e 0x23c2e485ad0326 0x13c0f2811703da 0x1714286407180e2) (w 0x94064867701d3 0x1c4027801f03ca 0x1bc358401f81f2 0xf6a027c831004b)) (q (w 0x1c61f689630342 0x3032064c471003d 0x47402140f9822e 0x1af2021c6770f42) (w 0x1ea43cd80f9053e 0x3e608b81e1022e 0x209a0c9c4b7003d 0x66e4178731093a))) (q (q (w 0x35ac32e80cf12e9 0x16f4103847b03ca 0x12dc07c80c9011e 0x47440f41a1803e) (w 0x23c2de82070dde 0x32400f81a1096e 0x367c35041a181f2 0x33c03c80650d52)) (q (w 0x10ba03cc0c903ca 0xdf402a41af871e 0x20044b3856d07f6 0x2340d7871b0ff6) (w 0x16b40f2867700f2 0x7dc33d808f0b7a 0x32423d81a1090e 0x7c25b80f9040e)))) (q (q (q (w 0x15b402a83fa80f3 0x1b74378806d01ee 0xbcc0d188a1088a 0x16b40f886ef023a) (w 0x1e4064808f0b7a 0x12dc0d080f9040e 0x63c18a4055803e 0x20bc07c881d0dee)) (q (w 0x15404785ad0192 0x37434640558326 0x154103847b01a6 0x152036c0f90192) (w 0x4d202ac06d0b2a 0x334377406d87fe 0x47412940798d92 0x1e8c3d081b102a2))) (q (q (w 0x3e60fb867b0e0e 0x47435380cf0ddd 0x23c2de865d08f6 0x45c6b580c901f2) (w 0x1b2c11a856c8327 0x47407981d50e4a 0x23c2de85ad03ca 0x7c449c81b70892)) (q (w 0x81403c82050406 0x35ac08b80f90326 0x189a079c0c900aa 0x93c0ed850b099e) (w 0x79433b80f30b96 0x7c25b8055003e 0x3ce1d5890880ab 0x164207cc0550f21))))) (q (q (q (q (w 0x23d4358419380aa 0x20c44148581031e 0x3e402a808f0b5a 0x7c25b81930192) (w 0xfba02ac775003f 0x7c3fe40c9850a 0x64e055805881f3 0x1e6c4bd803d0d32)) (q (w 0x45c3d287a10f52 0x6de08b84248343 0x5ce1cf81f902e5 0x200c3ff8ca50f3d) (w 0x76e04d855e83a7 0x5da073c0e708c9 0x79e6d486af031e 0x64404785ad024d))) (q (q (w 0x1e6c4018151024f 0x45c3fd871b1002 0x149407141f9803e 0x81e60a864a81c7) (w 0x73e0e7834903b9 0x7761b185c10419 0x49a106c18f0abd 0x158c17f41279c52)) (q (w 0x12140b5422382f2 0x1564155841282d7 0x2bc1ea423595be 0x7c3ad81fb0be2) (w 0x840914247822e 0xd8c47685570b3a 0x2b7c12380291822 0x19ec1c487a30362)))) (q (q (q (w 0x7dc18b82870be2 0x120c25687a103f6 0x45c3ce87a50eb6 0x35435c4021803e) (w 0x3840bd839d0d2a 0x1dbc3b9812383da 0x15a2010c021003e 0xf4004812f0156)) (q (w 0x8d2010c0210976 0x143b386ff097a 0x7c449c83550eda 0x12ec00f81f70cf6) (w 0x303c01080e1050e 0x2ad43b140e1803e 0x1dbc3b5836b14f6 0xa1c2f883e10976))) (q (q (w 0x1db4070802903f6 0x1ac2070c01f181e 0x20a4369802b01aa 0xae0f686150172) (w 0x42c015844d1bb5 0x952097c0290616 0xaac22185750762 0x140414682a704ee)) (q (w 0xd5428c8537070a 0xa1c2f889390712 0xc9c0fd81f10216 0x3ea0bdc0af17aa) (w 0x5ea07dc0af0376 0x123c44f805b02de 0x2bc0588021075e 0x28f20bdc4bb01c2)))))) (q (q (q (q (q (w 0x87404d839700ea 0x29ec55a86c4846b 0x8d465a807f06d6 0x7ec2f884bb09be) (w 0xac1c4830b0052 0xc5c56380b907c2 0x12ec0f686150616 0x384010817b0052)) (q (w 0x4c407d81088043 0xae05880af0ad2 0x21c04d831d0689 0x20ac13a81190ad2) (w 0xac01488231b96 0x12ec070802101d6 0x1ffc0dd84068043 0x18a425d801f0eca))) (q (q (w 0xac09f880703e2 0x1fe00f8765015e 0x3264363820b0881 0x30442886a301aa) (w 0x1e6c25d80e1900e 0x7b43358649022e 0x84401807f0052 0x20244c386e881f7)) (q (w 0x5c41bf87eb064e 0x9d408c8569010e 0x7ec30087ff0526 0x12ec400801f0eca) (w 0x1fc01480fb027e 0x7c01087651006 0xe7c4f2821e8043 0xd3c3b980050322)))) (q (q (q (w 0x45c3ad8021181e 0x157a002c01f0ede 0x383423f407f9c1a 0x3ee08b8005015e) (w 0x23c07d819100fd 0x1fe00280af0042 0x65a07dc3a3113d 0x1d43d541318abe)) (q (w 0x87404d839703fe 0xe2c1c483910d7a 0xa40028117062e 0xe442df400580fe) (w 0xc2c1cf8317069e 0x1403f8029003e 0x1cc421540758042 0x4fe1858191069e))) (q (q (w 0x5ee06a80611749 0x7720cbc453027d 0xc4418583170172 0x7b432484c7073e) (w 0x77616488b70322 0xa400280750a3e 0x8400f811700fe 0x313c690855e800b)) (q (w 0x227c03ac0af00a2 0xf240a9816e80ff 0x1e946d9811a83ff 0x8404785ad022e) (w 0x14c5fb4005800a 0x2bc0c8808f0abe 0x1ba44c2839e8237 0x4640678212843f))))) (q (q (q (q (w 0x1d9440184df147a 0x114c0fc4213803e 0x1ba410f88070426 0x23c1cf85ad0406) (w 0x1e043cd88031012 0x1608b8021000a 0x12b40f183c3113d 0x1400f81170eb6)) (q (w 0x84e17187aa8043 0xa4321838f0f52 0x45c3bb84830042 0x7c0914021800a) (w 0x8600f80210ee6 0x15400f855d0269 0xf2010c0050042 0x111a091c4bb0b12))) (q (q (w 0x37c45ea85a70752 0x15e4656421f8582 0x78c2c480af06da 0x8625d80050042) (w 0xf243b982e30ee9 0xa4002801f181e 0x161c01e41e38042 0x52a11ac4bb03c6)) (q (w 0x15bc10e864b07ee 0x7cc254414b8812 0x1f4103814b0136 0x10242a18677058e) (w 0x78c11a812f00fb 0x12ec08b80050042 0x6c02087748043 0x4be00f81170eb6)))) (q (q (q (w 0x52e0f686490341 0x8408b807f011d 0x1409780690296 0x2dc3d1407f8042) (w 0x45c3bb84cd0f32 0x52e0028021025e 0x33c35883a7011d 0x60c29680af0df2)) (q (w 0x14097807f06da 0x1fe010814b0322 0x190c02a804111c1 0x45c3ad8759181e) (w 0x1fc0108005003e 0x120c2c787a8825f 0x165a0a5c1170eee 0x1e3c30b878708ea))) (q (q (w 0x329406a8e168307 0xa4c0988643071e 0x4fc18581910156 0xf40a5830b0306) (w 0x4bc03f80290042 0x45c2418212825f 0x772098c12f000a 0x4c40a5c01f022e)) (q (w 0x1fc014812f0a3e 0x48456e407f8042 0x159c097c61f0b5a 0x1ddc3d487a30ad6) (w 0x114c010813f022e 0x356c25a413180fe 0x60e36f80cf1a42 0x120c3d184cd0f32))))))))) (q (q (q (q (q (q (q (q (w 0x7c08b87770eb6 0x4c402080548343 0x15600280210342 0x14c2af85f30429) (w 0x10437c80cf0d62 0x64402a80af099a 0x1401081310342 0x1041ec80288083)) (q (w 0x32a02ac1170906 0x1a6402c870900ae 0x159c30f85ad0242 0x1e8c0e783650712) (w 0x8400287ab0f2a 0x7c3ad877700fe 0x1dda02ac055022e 0x843d181170306))) (q (q (w 0x2e203fc1170906 0x1e8c04d86bd025e 0x120c03f879900aa 0x7c08b87770eb6) (w 0x15602080290042 0x154098851f0295 0x8601080410052 0x20d409181ff0051)) (q (w 0x10600f80210ede 0x156057821f01d9 0x45c02a807d106d 0x104002801f0ede) (w 0x12d2020c4bb0042 0x33c0b78d2104b6 0x13343f9882b0de6 0x1e2c08b801f0ede)))) (q (q (q (w 0x96c2af808e80ab 0x1dbc08b87a51a42 0x1fe0108041003e 0x1fe03f802102a5) (w 0x1aac05c88eb083d 0x1b346d9815302de 0x154014807f0136 0x843b787a50082)) (q (w 0x86002801f022e 0x86449480c117ed 0x2022020c1170f36 0x14020811700fa) (w 0x84401801f0eca 0x1f6032846680ab 0x15403e80af043d 0x843b288030082))) (q (q (w 0x74a020c005003e 0x1d9408d831f07a6 0x200c0208191003e 0x1ffc40381170f36) (w 0x70c40440558042 0x45c3cd87b7000a 0x15402080211006 0x1e02020c4bb000b)) (q (w 0x14229802103f2 0x8607c80058082 0x1e8a020c1bb0055 0x1ea410c887d0802) (w 0x15601481170f42 0x1e3c18480d902c1 0xac4061407d800a 0x1bdc15886c908ea))))) (q (q (q (q (w 0x19241f680d901a6 0x21f4200407f823e 0x20a4418883d0432 0x1402a807d00fe) (w 0x37401080410052 0x101c3d4407d800a 0x45203fc1170f42 0x34c101807f0a9e)) (q (w 0x2f5406e81091296 0x8400280b1015e 0x1f603e821910fa 0x24a423a84010861) (w 0x3742ca821910fa 0x454105807880ff 0x1fc41386a7032a 0x3704277407981ba))) (q (q (w 0x1fe30582930a3a 0x1f4014807900a9 0x3ac2b44055800a 0x26c6c4834480f3) (w 0x9d408c8079010e 0x1040148dcb1056 0x15441a88230042 0x9841c9815480f3)) (q (w 0x1e43f9802b0052 0x1540758823106a 0x154a02ac0050042 0x156421a85330a2a) (w 0x32540f889390756 0x15400f8041097a 0x339400c4041800a 0x11c028830f0072)))) (q (q (q (w 0xfac21382fb0546 0xf741f882cf04fe 0x43c1f680d90192 0xa4c1d782190bde) (w 0x37406986f90052 0x154020800501f2 0x1c6200cc0050836 0x374002403982e2)) (q (w 0xc0c281688083 0x14dc15d8167113e 0xe1427486d70696 0x5419f8a33091e) (w 0xeac01580af0a62 0x2a5c0be4003875e 0x5c437340158d1a 0xa40698015010e))) (q (q (w 0x180407c80410006 0x64002805503f6 0x1416c80050836 0x563f686f88007) (w 0x157200cc4f90e6d 0x297a015c01f099a 0x21f425882fb092a 0x1e8c10c89290bde)) (q (w 0x11d406e8699061e 0x45c3d087a91822 0x36434540478056 0x11d41788d310726) (w 0x24a433586010dee 0x19dc10c81ed03f6 0x374023802900ab 0x14001802b01a6)))))) (q (q (q (q (q (w 0xb6400280d30dde 0x34c00a402b800a 0xc002802b002b 0x11e08b81e08057) (w 0x6541ba820b0ded 0x152434684d50a02 0x11c08b806501b2 0x1e6001802b000a)) (q (w 0x1e401480550ddd 0x1be40028003008e 0x1bcc00280d30082 0x12020c00501a6) (w 0x11dc1a8404781a6 0x150c27c864b0032 0x1402386f90cee 0x104010802b0006))) (q (q (w 0xdc2b440039836 0x2bc03483870212 0x8612d819e8033 0xa015c0d30dc5) (w 0x4843d140378976 0x8644628ac90d32 0x10608b8777006e 0x1e2c08b8d210041)) (q (w 0x131c093402181ba 0x11e10c89290322 0x11c34b806f0f11 0x10406280dd01a6) (w 0x140018453003e 0x24a408b82c90be2 0x8401b8219118a 0xcf2001c005006e)))) (q (q (q (w 0x1b43d5400580ca 0xde23880028043 0x2022020ccef0195 0x15630a80478896) (w 0x20bc354830d0791 0xb3c402876280f3 0x1db416984a1016a 0x8644c78775097a)) (q (w 0x9a03ec01f0ed6 0x206c0cd40b18326 0xc25f80b10f1e 0x2022058c219131e) (w 0x54425082cf0b16 0x263c3c0826b1002 0x7414e40c18432 0x54420f868c803b))) (q (q (w 0x30e04785ad0de2 0x45c3d48e1703cd 0x2ac1d180ca818b 0x31401380090193) (w 0x23c2d680c10162 0xea058c03700fa 0x3b603e80c18326 0x1fac13582831001)) (q (w 0x43e10c898f0f02 0xe3c1e484b91a69 0x16b408780ed018a 0x2c400c8029011e) (w 0xc25b803700fa 0x2c625b800280fb 0x1f2076c05301cd 0x2bc07d410f81ba))))) (q (q (q (q (w 0x1a5c0b0841681f7 0x47e069807c8237 0x1e1c3c480530a4d 0x76a090c6970efe) (w 0x1a5c08d8053031e 0x47c2cf80c38186 0x43c0f6808f0b92 0x1f603e80f9006e)) (q (w 0x3e63458d5f0d91 0x43e36281710d91 0x46e0fd860109dd 0x263c25e82330ed9) (w 0x1d6428f84bf0432 0xc03e87670dfe 0xc25f862f003e 0x12dc1cd411f803e))) (q (q (w 0x48e1318003015e 0x1ad42f083910689 0x4be1668370824f 0x14c18680b901f1) (w 0x7b430a80cf025e 0x2e601482190bde 0xd1406780ed0599 0x21c05c879b0ffe)) (q (w 0xa413181170736 0x34c06684b70246 0x2e601b811f0006 0x1a9c16682610d41) (w 0x48c029820c8247 0x2e428880c8825f 0x2e601b811f04c6 0x3ea064c49d0de1)))) (q (q (q (w 0xcd421640fb80d2 0xb3c07d813187be 0x6dc3d180630312 0x18e10c898f022e) (w 0x3ee01b80fb023d 0xb3c08a816d0551 0x2cb451e81310406 0x100c22d811908e6)) (q (w 0x1e1c17387890526 0x4c6014821910fa 0x263c37580c90ddd 0x1ec09880c98432) (w 0x86443e851f097e 0x1be4014800300c6 0x2e401b811f01f6 0x32436e406380fa))) (q (q (w 0x1ec28f8003097e 0x64014821910fa 0x1f401b80b900c6 0x7200cc0b1023e) (w 0xc3420f81790536 0x1d9c34a8053031e 0x16b40f685830ee6 0x45c3ad80cf011e)) (q (w 0x1b6c01b801f0eca 0x7600f87fd003e 0xd1c353850f01cd 0x304406580cf00a2) (w 0x180419280a1010e 0x45c10c81fb0bde 0x1e9c1938ca50052 0x4e41fb8987059e))))))) (q (q (q (q (q (q (w 0x33400c800308e2 0x20a406784ea80c7 0x1334031880900fb 0xf6a031c01d0032) (w 0xb046f88c0b046e 0x28600c801d015e 0xe3c65280d50189 0x59421740b18052)) (q (w 0x42c66580d50dee 0x167c04785ad0162 0x18c050800308e2 0x18c37c80630dd2) (w 0xc342b5829c80c7 0x1e6c01381930d32 0x28600e81170f52 0x4ac15e843d0401))) (q (q (w 0x13ec013800b013e 0x11c43298c51018a 0x23c2d680030fca 0x2bc00c806300ca) (w 0x152005c0cf003a 0x33c0f68055819a 0x1a8c0a8841e813f 0x2c23888010f02)) (q (w 0x16b400180cf013e 0x9a005c0a1011e 0xe241c286f718a6 0x1ba405780c1057e) (w 0x1142005c01d0016 0x194c4b285490256 0x6bc00383e10406 0x7b430a80270d5a)))) (q (q (q (w 0x314432f80a10052 0x18c001847104c6 0x18e0058019003a 0x11c403180c10189) (w 0x7404785ad0006 0xec0c9805480c7 0x15600e81ed00c6 0x185402a80c10829)) (q (w 0x2c014801d03da 0x1a8c07680368017 0x1ba400580a1019e 0x156069800b8016) (w 0x7b42e480c3011d 0x1542cf803701ba 0xc25b801d0016 0x33240c788168017))) (q (q (w 0x763fc88310d62 0x6400585550ee9 0x14a43ba4055803e 0x7c00c800b0596) (w 0x1543b1803705a6 0x15600f86db003e 0x1a642668cab0051 0x6425b87a1019e)) (q (w 0x18e08b80550006 0x2bc16085a71be1 0x17bc03186de813f 0x45c3cd80370432) (w 0x1e6425b80b680c7 0x1ddc3d1803700c6 0x1f2031c003022e 0x314425b809f0aaa))))) (q (q (q (q (w 0x6400580550006 0x6400585551012 0x1ba470581e880fb 0xf841f98499043a) (w 0x12dc628809f0c96 0x2c001801900aa 0x1f603e86f900fa 0xc005806d0f21)) (q (w 0x33c090409f8032 0x27e03e809f0052 0x20c40a8841f0d61 0x16b4031806d019e) (w 0x640018037011e 0x81c39e40a18016 0x18c067801c8163 0x284058880900fa))) (q (q (w 0x2c03e8677013e 0x15401b82630032 0x1cda00ec003096e 0x10242a48c5109fe) (w 0xc005801900da 0x1f400e80558df2 0x640058015003b 0x2e00e80d300aa)) (q (w 0xa4043809b024d 0x340098017188e 0x4e005801f0ebe 0x1f4401b839b09c5) (w 0x9b413780270026 0x1d7c00b800d0f6e 0xc25b801f0016 0x8c4001c00b0056)))) (q (q (q (w 0x3611f80028017 0x4e0d982790569 0xa00ac14f0019 0x71c00140178382) (w 0x761a180028033 0xa00fc23b0005 0x55c0014027847a 0xae0ad80028053)) (q (w 0xa01bc1d10005 0x56400140558396 0x1f633f800280c7 0xa04fc96b0005) (w 0x16d400140a1880a 0x8e0118002816f 0xa05cc6550005 0x2c12240c18c7e))) (q (q (w 0x3163a880028187 0xa064cbfd0005 0x1c8c00140e78282 0x3ee0e4800281db) (w 0xa08bcb7b0005 0x1044001411f8b0a 0x49e4ac80028243 0xa095c7710005)) (q (w 0xd400141318c0e 0x2e00581be806b 0xa089c1130005 0x2040014105820a) (w 0x50640680028103 0xa0a5c2ed0005 0x76400140ff81fe 0x54e6ce800282a3)))))) (q (q (q (q (q (w 0xa019c0330005 0x35f400141559792 0x4e41fb82e08007 0x55e0eb80268273) (w 0x4c20acc153003d 0x2022094c21b0252 0x27c4b9415b89e2 0x596050872f02c3)) (q (w 0x1d8a05cc0b9004d 0x9a0b3c76b016a 0x6e411c41698366 0x1e603c87e082db) (w 0x6143a582110261 0x7a094c1290052 0x3fc0b24171806a 0x12bc13084c082cb))) (q (q (w 0x1394270838b071e 0x3fc046815108e2 0x1be4066829882fb 0x234c046817d0eea) (w 0x6720bec0ff03e2 0x20041498761065e 0x5f43b287ff0fd6 0x2340f888d31272)) (q (w 0x8b20bec0ff02ca 0x26406580e502d2 0x11c4270418380be 0x60c073418581fe) (w 0x5460c2815102fa 0x127a04bc0970295 0x3fc0a8808d08e2 0x3820a8c1511012)))) (q (q (q (w 0x3fc3ec86490cd6 0xf40f680bb0f36 0x5442c38471023e 0x116c290827681c3) (w 0x10e443e832f04c2 0x1fac400821901da 0x47e3ec87ff0526 0x3405081610295)) (q (w 0xdfc24d836e82a3 0x4e40064161811a 0xc9c04381608273 0x17c04c89730196) (w 0x54607f8151000e 0xad44b983270339 0x3413580a1029e 0x23414988010eca))) (q (q (w 0x3fc0fd86010ffe 0xdfa0b0c15101ce 0x25cc0658327010e 0xa4c0b0800700be) (w 0x3fc04681510ffe 0x1404114816e82a3 0x640a2874b0316 0xa40a580270366)) (q (w 0x16c02880e101fe 0xafc1c4800d0196 0x7ec2f8808d019a 0x32c02d80ff02a2) (w 0xa61c884a68033 0x64028805b01f1 0xa40fd85f10196 0x6607f808d02a2))))) (q (q (q (q (w 0x2f340878097003d 0x18040508019010e 0x2340a8802903f6 0xe42f0401981fe) (w 0x6600c80e68073 0x5ba02dc029021d 0x11c4058814d11ea 0x264065808700b6)) (q (w 0x1854300800900be 0x19dc0f681fb0032 0x54407f808d01c2 0x16e33b80b08033) (w 0x24c159832b00b9 0xeb411080950122 0x984400826b06fe 0x1fac38d8765065e))) (q (q (w 0x10a202ec7ff0526 0x174204805b006e 0x3fc04681510032 0x6440480e10a3e) (w 0xac09480408033 0x15ea01bc1590057 0x161c01b404182e2 0x38400c802b0082)) (q (w 0xfb417083dc8033 0x20c400980268057 0x3400c802b029e 0xae1f4870e8027) (w 0x75a01bc1890f45 0x59c3b64041834a 0x9c26c8c6a80b7 0x4c07f808d0046)))) (q (q (q (w 0x3fc04680dd05aa 0x1a2a009c0190026 0x24419686d106ba 0x23420585c70816) (w 0x61a011c1ed0cd6 0x171c3b7405d82d2 0x364072802300ba 0x23c0f685bd0cd6)) (q (w 0x6406f80dd01fe 0xca43d4402388e2 0x24e06c801880bb 0x2563d08d410d31) (w 0xc941c48a2701f5 0x113c02f80cb010e 0x2344b9801d064e 0x3fc262409781fe))) (q (q (w 0x59404b80268133 0x180404980990046 0x5d434c402383f6 0x1e843d187a50f32) (w 0x1a2c0ba86ca8127 0x1c5410286cd0d92 0x32c36d8093045a 0x34c0d9801d00be)) (q (w 0x4c06f80990cbe 0x374011867701b2 0x2dc07f808d0032 0x52a009c4710026) (w 0x34009858700fa 0x2ac01c83d68027 0x12ec0094019810e 0x9c0ef8dac8027)))))))) (q (q (q (q (q (q (w 0x8644628176803b 0x3d428387068047 0x218448082228073 0x170c12585c908e6) (w 0x4b4098405f8322 0x11a409840938436 0x159c02f83890406 0x11bc08b40978616)) (q (w 0x18f204cc0a9013e 0x2e2050c1330542 0x43430840a98226 0x4c2054c1130152) (w 0x187c10185ad0866 0x17e0c8809700be 0x10d204bc4ab09b9 0x10b41ad82cf01e2))) (q (q (w 0x1c447f83ed07e2 0x4343e54071946e 0x2de0988565026e 0x53c07e812702e5) (w 0x2e60a98013003e 0x7d2070c0150045 0x494168822505ca 0x64407040e7852a)) (q (w 0x3d608286f881e3 0x11fc18b8a7f0d8d 0xe0402883890db6 0x9c5e6852f0196) (w 0x3e604785d10026 0x2ebc07c800f02ad 0x3ee075815681f3 0x2ebc07d80ad01f1)))) (q (q (q (w 0x2b406440ff811a 0xe1a056c07d0e5e 0x1b9404c8c470542 0x24c06283d7015a) (w 0x2b406a80fe815b 0x3fe04f8888815b 0x2b4087cc1b0025 0x3e407d40ad819e)) (q (w 0x12400640f9975e 0x274065806101f7 0x234056801301f2 0x45e004815681f3) (w 0x75a07ccbaf01f2 0x3e4013866f1a76 0xda4009808d02d6 0x14c02f40f9975e))) (q (q (w 0x1f8c3cb87d90d3e 0x124c58e405f82de 0x17c04c8c470142 0x4c07c8093018a) (w 0x54144405f815a 0x17e02f810e8133 0x28606a805706ed 0x3c436f40ad8192)) (q (w 0x9c5e680cb00a2 0x4c056800f01d6 0x2b61b68117019e 0x4c0308bcd0195) (w 0x3c013800901e3 0x2b605680f982ae 0x9c064803500b1 0x45e04980c500fa))))) (q (q (q (q (w 0x53c06580510045 0x4c013800d006a 0x2ebc05681171a42 0x9a02fc05f0026) (w 0x2ebc07c40ad81e2 0x4c02f8c1a81e3 0x3e606786f900bf 0x340eb811102b9)) (q (w 0x4f40654111804e 0x202208bc01300c2 0x53c011825b0856 0x114c02f851f001a) (w 0xe407c816f1a42 0x496009808f0b5a 0x3e40928d210131 0x64407540998026))) (q (q (w 0x144057855f00ea 0x1d423f87a480eb 0x23c057889f00a2 0x80c4a686de80eb) (w 0x154052826303fa 0x16ac086857080ab 0x32c10180350262 0x56c0678057129a)) (q (w 0x15403a87ab1182 0x264092808f0ba2 0x1e9202ac01300be 0x34842af8797012a) (w 0x2ac065805900a2 0x23c03a85f100aa 0x264009812503f6 0x17e03b894c80ab)))) (q (q (q (w 0x114c1cf813f11c9 0x35442a40958036 0xe6408a8d21037a 0x2544018217106a) (w 0x22dc2cc801b08a6 0xe40f6866b03f6 0x4c02a808f0b5a 0xe6007817a8037)) (q (w 0x154040838b0f2d 0x50405c40818036 0x6c040808f0b5a 0x3ac0a086128133) (w 0xf204cc01b0132 0x354351403d832e 0x2004105806f0d8e 0x16b4324803d100e))) (q (q (w 0x23c0f6839f0be2 0x6c02a801303f6 0xbdc073403d8102 0x2df45bf83e300d6) (w 0xc4c27e83c9065e 0x183c45b80750fc6 0x1fcc0fd85f10c02 0x204c3948803106a)) (q (w 0x1540098099007a 0x144070403d8036 0x2ac06580591a42 0x6e00d8013007a) (w 0x175408e847304e1 0xf63ad87a10362 0x19c0d384d7081d 0x4e41fa828a80ab)))))) (q (q (q (q (q (w 0x163402a4067896e 0x274022806701de 0xf7406583790676 0x134024842d07be) (w 0x11600d800d0192 0x75414b816d0001 0x6c408e896f0d7a 0x7c42de86290f42)) (q (w 0x1e6c3ad8799011e 0x1b22000c7070f3a 0x202c39087ef04ce 0x81405a86ca80ab) (w 0x15408e81a30e2a 0x19ec04785bd00b6 0x156000801503ee 0x1d94363896708f9))) (q (q (w 0x404785bd00aa 0x12dc0848087013a 0x114000c01b0026 0x1a9c2fe86a880ab) (w 0x5402d8289031e 0x32405084b7104a 0x15404681f70cf6 0x11600d8013008a)) (q (w 0x15605384b701fd 0x1b2a035c1210089 0x1d635c86c90bfa 0xa43b2809108b1) (w 0x12dc0b4808d00ea 0x11401c805500d6 0x214a022c01b0026 0x21c0f48b9508ae)))) (q (q (q (w 0x1d92035c08f0b7a 0x16f425b806b08c2 0x21c04e808f01ca 0x10b41ee80cb07c2) (w 0x34064804d0092 0x6a035c01b0026 0x1ac0004081896e 0xb40594001808a)) (q (w 0x32402480a10196 0x1140fd88b7001a 0x1a8a016c001011a 0x53c050879b083e) (w 0x4c00680c9005a 0x6000808f0b5a 0x1d2016c15d0019 0x23404081210052))) (q (q (w 0x401c801b00aa 0x57c36340298026 0x23401488070eca 0x114000803900aa) (w 0x4a000c01b0026 0x2400380298222 0x322000c0010073 0x3412022c1210282)) (q (w 0x32c28280ef017e 0x1c05580590e5e 0x4840008139008a 0x50410740458026) (w 0x1cba024c12103ca 0x12609080490282 0x136a02ac067018d 0x8bc4e58bf3038a))))) (q (q (q (w 0x1540cc885d0796 0x341405f80ef007e 0x32c282833b002e 0x1644b9872f004e) (w 0x11402480070156 0x400d80130242 0xfe0578108802f 0x1c4c3f082490fbd)) (q (w 0x21c0aa811b029e 0x3ec06540458232 0xe2409880450093 0x12dc06285a90436) (w 0x15608f8806808b 0x32401f80450076 0xee25b801300fa 0x4c400681630369))) (q (q (w 0x1d8434f403f8066 0x1e418686a70d42 0xfc02a81f11272 0x7ec2f8818b0606) (w 0x144018802f070e 0x16401380cb0366 0x1f425b803b0156 0x2bc25b81088077)) (w 0xfc25b8068807f 0x1fc01b0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1008912982045278323),(1,1966192),(2,596756620472197870328674271346),(5,513465336524455954),(6,170),(8,98967590600843),(9,1589294),(10,43),(11,1008926726074925171),(12,846820508149432607100646801523),(13,1080987068891922547),(14,16980508853),(15,1458346),(16,75264524570034779527725120),(17,26391433527310),(18,7464753769373254538534349322068015),(19,178),(20,873798393067028595),(21,123709756711026),(22,11543855151),(25,136901479989383),(26,136901480046743),(27,109416273159288126305730602),(28,106664842813555),(29,76473450430194999623082099),(30,487325726317641742158106524927739604361238),(31,554663031989993116033044496499),(32,7121262966002171396211),(33,4665429614389182080876722711355439),(35,12987642871352097177744),(36,1228939),(39,911224825362946110660930969647),(42,74961887327307092886741088),(44,10067517575),(45,109416273159282628747509802),(46,6937198172229487532685732316971063),(47,792357796324418898063146803247),(48,648596970684858415),(49,11611234443),(50,121510666362994),(54,9335174030109829513330),(55,911224825362320089968539983889),(56,827020419693068722778399465486),(57,9187514500331140153544),(59,1134990673343619127),(61,196828017123363),(63,6937198172229635205717515674771478),(65,76170591740920552691081303),(66,120410953302130),(69,1585333595798167632),(70,14362787926),(71,432),(73,136904701305001),(74,614090803299731630313924206639),(75,9335137996364538552496),(79,1728659),(81,626472924403049029917168238768),(84,9335169525961117327475),(86,106662292701318),(88,76473745587107379572523122),(91,5111783787106052029029867001372719),(93,1581239),(94,1139547610023633080),(96,16375767154),(97,819234),(98,12282298507),(100,106662426919046),(113,12987647375494097936472),(114,1116998272919207993),(116,9335174024612942463090),(118,1499250),(120,76473745650144578068676723),(121,76473745654665222341279928),(122,14362878108),(125,1171595),(126,873792345753075846),(128,12323560071504011067406),(129,792356587398761429515983396911),(130,16980295873),(131,3948067150367910387726),(133,6510280784),(135,16108011714),(136,819735405792223279),(137,139103321907373),(138,4362534960),(139,9298127393731791372422),(144,1794195),(145,569520125960638388140660940816),(149,1482866),(151,4828424432482253073932108910392565890112036911),(152,136901547188390),(154,1139547609553887346),(161,1139547611097473138),(163,76473745650143473993261120),(164,11806208971389616201745),(169,873798945037435014),(171,100067638919283),(184,136901479973015),(188,1360113478899384334),(191,103669853607938883508887577),(192,1116992773347090480),(195,1396146674501828630),(198,8486322026355018293290),(209,1396146674501730326),(212,986405975937376371),(213,233651590217742),(214,8855234387083904811055),(215,9334597490184097898552),(230,1396146674501828646),(245,30790016974870),(246,413),(247,66528238829624),(248,420),(251,416),(253,428),(267,9150666030035837517881),(268,424),(275,9150449851753615007760),(288,136901479940249),(289,8486186877129209618487),(300,76473745578097979281309810),(303,9150593952648577286241),(313,4464585000429071990818),(318,120410952777842),(324,8486322008206633984042),(338,111230473428312291529064495),(339,126457260597382),(342,26391433527334),(353,72543814300086662408298538),(354,118761685377159),(356,28724166703),(365,13691871370),(372,66527433523256),(387,544971292194054161),(395,7584096344),(396,7084382987553854324783),(400,1540278906820018198),(401,63473070155292609173970966),(402,1540279456911474710),(406,7084369463005371957271),(408,8486484176285790109710),(409,9150404799263056519191),(411,74962256262154478056243297),(412,9335043359741414219832),(418,56630755123222),(422,981902380739747986),(431,1085491219483205826),(451,8043748798918967836787),(463,62126769504303),(475,1121520016837673154),(476,1121515617918664857),(478,9335151509363584729282),(484,66526963753040),(504,76472860111864444965453939),(508,9298280541962477576307),(510,12322934006825852723217),(516,139104933027954),(527,1360122824748253201),(528,1135043455740289081),(543,463901001410535438),(549,12987642871347265273953),(551,134704335839346),(554,9298276038360434098290),(558,196819494412326),(565,103371643899063401802555474),(566,968390482211733654),(573,35737886384145),(576,1581162),(577,1080969470195408960),(582,1134986275297099823),(613,1103499570611110003),(618,15100739608),(628,9298280537014675341427),(633,76473745609625926123069554),(636,139103322153074),(637,1139534964968824946),(641,1135007166018035737),(644,1121520566459342962),(645,139104932954226),(646,76473745609629226134683762),(649,136902151151792),(661,75264524615082871973544130),(668,76473745609625927532691570),(670,76473745654661923538010226),(678,981902930294153331),(697,8486326530504804843567),(699,3449143),(702,963870386017198219),(703,8892344074404938547394),(716,1117024664017174592),(722,9298280537015010918515),(726,3547439),(734,3547447),(737,1441214007528063023),(744,3547457),(759,3481935),(760,3514703),(763,1099002568590942322),(764,3383639),(768,3514711),(785,9298280536463375671411),(788,3449191),(795,12953452601),(805,139104932823154),(808,9187564034978970435768),(820,2064577),(824,846818694760842776950768074774),(827,1884387),(829,3416427),(836,916145150349553536621353631794),(854,1585333595798208599),(864,1139547609419292786),(898,139104597442729),(925,864770300876300352),(926,1139547610090717298),(933,98967590625448),(937,1139547610493419634),(962,34156139382768388725407758),(1014,1139547610023682162),(1022,15100985398),(1042,69521278372133197947863087),(1052,1139534415481462898),(1057,1035946675981140168),(1062,4169401058205087760431),(1072,3383599),(1079,1139534415615557826),(1091,2064537),(1103,14429905038),(1115,3514721),(1122,3481903),(1143,7932924192900087103622),(1146,2064529),(1151,139103322202322),(1152,3383631),(1153,2892111),(1156,76473745654665222408388792),(1172,3481969),(1180,3449203),(1203,8486511180284925698087),(1210,8486322008206566809616),(1290,8486186851289478258712),(1307,139104395993293),(1321,1121520017039089872),(1343,11806425149669825175577),(1495,139104932987061),(1517,9335151502766045298844),(1549,16108011567),(1576,1974499),(1616,131955691233424),(1618,1117015867252736089),(1621,12322888965331752443921),(1632,139103322202314),(1680,1080969473349263407),(1699,6715299469142836846608),(1709,864770297587687439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1160fd85f10201 0xfe0008017007d 0x640088063003d 0x7ec30080a5006a) (w 0x4bc23d869e8023 0x6cc0a980570d12 0x442b9821d0196 0x86c04781f11272)) (q (w 0x12dc05b82030422 0x400b803b0026 0x112a008c03f0036 0x26c652867111ea) (w 0x7ec45b8601010e 0x14447a80448033 0xfc00880190196 0x6c00080170076))) (q (q (w 0x63c091869e8023 0x9041988203022a 0x112a00cc4b70262 0x1540fd88b7110e) (w 0xbc1c38019096e 0x16406580510062 0xec00880090156 0x6c0098001002e)) (q (w 0x4624687aa8003 0x55a00bc1210351 0x1d2a00cc0bb003a 0x18c31181ad0a26) (w 0x22dc023401b801a 0x23d408b801b03f6 0x406b80130032 0x36c0c64019896e)))) (q (q (q (w 0x9c0068041029e 0x400c80bb0026 0x32c06d80608033 0x4c00c800f014e) (w 0x41433440198002 0x6600c80010037 0x1c00080bb0051 0x442000c0190012)) (q (w 0x374000400981f6 0x7603080ca8033 0x122418c80a30afd 0x14ac07982810a9a) (w 0x37400983ab01e2 0x356c01140298002 0x25d40d140238302 0x12dc02d80370292))) (q (q (w 0x16f433d80231a42 0x39404781f70ba2 0x1340438cc10052 0x34065814f00c6) (w 0x4c06480dd0012 0x294a011c00109aa 0xeac2d284e91942 0x17c39d82a48053)) (q (w 0x1dd42e886490de6 0xa4239808f03da 0x1232014c0010026 0x18a4043803d0406) (w 0xc6c1c283270ca2 0x1cc153884303e2 0xeac01484b707f2 0x8c00c80130002))))) (q (q (q (q (w 0x39424686de8053 0x8c00980190052 0x1ff2011c00101a6 0x10fc121402980be) (w 0x12346a3818f0ffa 0x2406540318662 0x2600980230166 0x29c00ec0dd0039)) (q (w 0x640564023801e 0x23ba004c009001e 0x227c01180af01f6 0x54c07e801e8033) (w 0x25c1db401f8012 0x2424245813b06be 0x86c60d8131017a 0x2092011c0130126))) (q (q (w 0x7ec2f88d5b00e2 0x10d42688544806b 0xfb41f884cb06b6 0xc1c361403791fe) (w 0x12201dc7e70d3e 0xdc01d807f010e 0x2a451b84b7006a 0x31401181fb0c02)) (q (w 0x8e00080dd0026 0x1440a781710195 0x4c408c8179055a 0x23c08a85ad0406) (w 0x4201acd210f56 0xd425b80b70406 0x13c41b40118026 0x1eac210848c806f)))) (q (q (q (w 0x7c06e80230022 0x4c00080090032 0x3c052801c8023 0x400980090022) (w 0x3e1d582c48013 0x1232008c0390011 0x12dc412801981ba 0x44c1018017006a)) (q (w 0x3740198131001e 0x3e05580cb005e 0x6200bc1130059 0x3c00b87ab0842) (w 0x4c00480070022 0x36400040078002 0x1bc10b4007800e 0x1c06f80008013))) (q (q (w 0x45400482268003 0xb242f88d210206 0x192404785ad0ba2 0x4076400783da) (w 0x3e28186d28013 0x1af43d0817f00b9 0x4d400085388023 0x1eac0008146802f)) (q (w 0x5e0008016803b 0x7600080210039 0x1ea41ce83170005 0x10a00fc6bd0f36) (w 0x1ea41ce801f096e 0x4c000801d01ca 0x763cd875b0d7a 0x1af43cd83910215)))))) (q (q (q (q (q (w 0x12dc1a287a0803f 0xe44196801f0906 0x1af43cd801d011a 0xc3c3c28798803b) (w 0x348434c8d5b07ba 0xef406e84a305de 0x14341dd83b710de 0x306c3d287a30812)) (q (w 0x7e3d580130002 0x1eac010c0010285 0x23200fc01d003e 0x17c41fe40118022) (w 0x1a6441c879903f6 0x1e8c000801301ba 0x17fa011c7a50f56 0x356c192830f0356))) (q (q (w 0x37416783270d32 0xd32016ccc111fe 0x13e40168323013e 0x4c01187a50002) (w 0x23419683930f56 0x743ad86bd0046 0x8e00f87a901ca 0x19421a83890085)) (q (w 0x4c27d883906be 0x1eac00084b70cee 0x12dc00887a90eb6 0x7c07287a90046) (w 0x24009875b003a 0x24a406780248023 0x20c437c88611202 0x3c2e185c90b9a)))) (q (q (q (w 0x4400b80030026 0x9f4026800c801f 0x3c60d401d810a 0x1c14115400f8026) (w 0x42048baf04b2 0x140c426401f801e 0x20dc40486d30722 0x2340098011003e)) (q (w 0xe7c009400f801e 0xc00780e50022 0x3dc22e800a801f 0x4740d181cd0112) (w 0x400982051052 0x7c4314808f0b7a 0x12dc3ba800b8da6 0x38a00fc00100da))) (q (q (w 0xe2423585f90c2a 0x1cf411583270d82 0x20a2011c08d04b2 0x1b4c1c88091068a) (w 0x4ac62880230eea 0x12dc008801f011a 0x1cf2011c00f0002 0x18041908809064e)) (q (w 0x81414981a30b76 0x1d944b387ff0122 0x7c04680230d8e 0x400984b718a2) (w 0x3a00fc00f0022 0x21c2364023896e 0x12ac0d9844f03d6 0x13ec2a58549004e))))) (q (q (q (q (w 0x19dc00580258002 0x2e000801d00ca 0x1dcc3ba839d0671 0x74032800b0d72) (w 0x94404400b8002 0x74032800b0eca 0x4400080230cee 0x2e00f80e5001e)) (q (w 0xd6403d82731051 0x7bc17486ad05ca 0x185441e88090792 0x8e0f8862903da) (w 0x73419981af12cd 0x16f401381b303d6 0xb600984b7011e 0xb601684b70045))) (q (q (w 0x1dcc25b81af0045 0x234652802d0eca 0x3c00f80e50016 0x43f6400b8022) (w 0xa40f685c8801f 0x34c0098011001e 0x231420f400f8016 0x342dc814f0d62)) (q (w 0x1dc3698091030e 0x9c0d9801d011a 0x4c008800f0042 0x1b6c005800101ba) (w 0x1a007c00b01a6 0x4c005801101ba 0x32a00fc00f000f 0x9fc16d857d0096)))) (q (q (q (w 0xfb4660857f078e 0x64000802b1072 0x4400780e5003e 0x306a007c0130016) (w 0x7e000801301d2 0x21844808929006d 0x29fc06e85c90b9a 0x7c00984d50006)) (q (w 0x2c3fe80110016 0x41d58004803f 0x12340298d46800b 0x8406e80050062) (w 0x44009801f096e 0x1c002c00f0016 0x11ec0128694800f 0x4c008806501ba))) (q (q (w 0x19dc00280e5001e 0x2c0038001096e 0x7340488a14801f 0x4c01381b303d6) (w 0x34c36d808f0b7a 0x12dc072800f011a 0x64002800b000e 0x2c07280130022)) (q (w 0x37c002c009000a 0x3d400b8668800f 0x2f6a004c00501a2 0x1be428484090bee) (w 0x1406880090cee 0x14c083400b8002 0x36c04186a30ffe 0x23408284810026))))))) (q (q (q (q (w 0x2400280bb0016 0x36c19b82c28013 0x34400e800d029e 0x2e0008013000a) (w 0x400e400d896e 0x942698636801f 0x8240e640118a96 0x5e3638967100e)) (q (w 0x6cc00b80db04bd 0x3c032801108aa 0x34405d800b0256 0x4c00281f10aee) (w 0x4004800d0cee 0x2400d80048013 0x2ec06886db000e 0x42794005800a))) (q (q (w 0x12243a94007800a 0x439e853d0782 0xee43a94009800a 0x2c4285846305ea) (w 0x102406081350c96 0x1e0008005000e 0x192446285ef006d 0x1eac00981ed0432)) (q (w 0x1e003800501aa 0x254001400b8b32 0x12dc00580070026 0x12003c10f0007) (w 0x334002400b81aa 0x3e4438004801b 0x30400080090161 0x3c000806d0812)))) (q (q (q (w 0x2600380030cee 0x9c255844f08d9 0x745ed80650a96 0x14000809d09f6) (w 0x3400380030cee 0x32ac481808a800f 0x1e8434c87a9061a 0x6bc357400d8f36)) (q (w 0xa2420f82570d46 0x540098219118a 0x2c003808d001a 0x3c00180090026) (w 0x4076800501b2 0x406b80048003 0x2001c70d0003 0xc06140018f76))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h39 h55 h59 h61 h62 h79 h80 h95 h111 h117 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4136 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1393 u95 95) u123 123),Z2371,Z3722⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),(R Z2673 u20 20),Z3882⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R u39 Z1984 39) u55 55),Z2965,Z3984⟩,⟨(R u119 Z1162 119),(R (R Z2219 u111 111) u123 123),Z3357,Z4056⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4153 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1433,Z2446,Z3765⟩,⟨Z547,Z1792,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z937,Z2056,Z3085,Z4005⟩,⟨Z1223,Z2249,Z3524,Z4073⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1498 u77 77) u94 94) u125 125),(R Z2539 u117 117),Z3813⟩,⟨Z615,(R u98 Z1829 98),Z2871,Z3927⟩,⟨(R u82 Z1000 82),Z2096,(R Z3123 u128 128),Z4021⟩,⟨Z1262,Z2269,Z3587,Z4092⟩⟩,⟨⟨(R Z349 u103 103),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3845⟩,⟨(R u80 Z814 80),(R u34 Z1910 34),Z2920,(R Z3947 u14 14)⟩,⟨(R Z1075 u117 117),(R u98 Z2152 98),(R u63 Z3274 63),Z4039⟩,⟨(R u82 Z1328 82),Z2329,Z3642,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4140 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1404,Z2377,Z3733⟩,⟨Z515,(R u98 Z1742 98),Z2690,Z3886⟩,⟨(R u82 Z903 82),(R u39 Z2017 39),Z2992,Z3988⟩,⟨(R u119 Z1174 119),Z2223,Z3446,(R Z4060 u117 117)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4157 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1440,(R Z2459 u16 16),Z3787⟩,⟨Z554,(R Z1798 u103 103),(R (R Z2779 u22 22) u62 62),(R Z3913 u117 117)⟩,⟨Z948,Z2065,(R Z3093 u59 59),Z4009⟩,⟨Z1228,Z2254,Z3540,Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1560 63),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1840 98),(R Z2881 u55 55),Z3934⟩,⟨(R u82 Z1011 82),Z2109,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4026⟩,⟨Z1268,Z2274,Z3614,Z4096⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1689 65) 98),(R u119 Z2627 119),Z3854⟩,⟨(R u80 Z818 80),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),(R Z3952 u14 14)⟩,⟨(R (R Z1126 u70 70) u94 94),(R u98 Z2160 98),Z3320,Z4043⟩,⟨(R Z1363 u59 59),Z2356,Z3680,(R Z4123 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4144 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1424,Z2381,Z3745⟩,⟨Z522,(R u39 Z1752 39),Z2697,Z3899⟩,⟨(R u82 Z910 82),Z2025,Z2998,Z3992⟩,⟨Z1191,Z2230,Z3493,(R Z4064 u62 62)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4161 u62 62) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1447,(R u80 Z2476 80),Z3799⟩,⟨Z558,(R u34 Z1802 34),(R Z2800 u117 117),(R Z3917 u62 62)⟩,⟨Z961,Z2077,Z3112,Z4013⟩,⟨Z1233,Z2258,Z3559,Z4083⟩⟩,⟨⟨Z300,(R u63 Z1571 63),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u80 (R u79 Z806 79) 80),(R u39 Z1854 39),(R u119 Z2888 119),Z3938⟩,⟨Z1038,Z2115,(R u63 Z3236 63),Z4030⟩,⟨Z1280,(R u13 Z2283 13),Z3619,Z4100⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R u34 Z1714 34),(R Z2644 u123 123),Z3862⟩,⟨Z830,(R u98 Z1942 98),Z2947,(R (R Z3956 u14 14) u117 117)⟩,⟨Z1141,(R Z2193 u59 59),Z3325,Z4047⟩,⟨Z1369,Z2362,Z3686,(R Z4128 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4148,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1428,(R u63 Z2394 63),Z3761⟩,⟨(R u79 Z543 79),Z1770,Z2719,Z3903⟩,⟨Z917,Z2031,Z3015,Z3998⟩,⟨Z1213,Z2240,Z3500,Z4069⟩⟩,⟨⟨⟨Z139,Z4165,Z139,Z139⟩,(R (R (R Z1494 u77 77) u94 94) u95 95),Z2499,Z3805⟩,⟨(R u80 Z597 80),(R u34 Z1814 34),(R u127 (R u119 Z2841 119) 127),Z3923⟩,⟨Z967,Z2089,(R (R Z3119 u123 123) u128 128),Z4017⟩,⟨Z1251,Z2265,Z3577,Z4087⟩⟩,⟨⟨(R u79 Z331 79),(R Z1631 u16 16),Z2610,Z3837⟩,⟨(R u80 (R u79 Z810 79) 80),Z1887,(R u119 Z2895 119),(R Z3943 u14 14)⟩,⟨Z1057,(R u34 Z2134 34),(R u63 Z3270 63),Z4034⟩,⟨Z1286,(R (R Z2323 u111 111) u125 125),Z3635,Z4115⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1730 98),Z2655,Z3868⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1971 39),(R (R Z2960 u123 123) u125 125),(R (R Z3960 u14 14) u62 62)⟩,⟨(R Z1154 u55 55),Z2200,Z3335,Z4051⟩,⟨(R Z1388 u95 95),Z2367,Z3716,(R Z4132 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4137,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1394,Z2374,Z3724⟩,⟨(R Z510 u66 66),(R u98 Z1737 98),Z2678,Z3883⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2011,Z2968,Z3985⟩,⟨(R u119 Z1165 119),(R Z2220 u123 123),Z3392,Z4057⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1437,Z2456,Z3773⟩,⟨Z548,(R Z1793 u103 103),Z2753,Z3909⟩,⟨(R Z938 u20 20),(R Z2059 u103 103),Z3087,Z4006⟩,⟨Z1224,Z2250,Z3536,(R Z4074 u117 117)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3816⟩,⟨(R u13 Z637 13),(R u98 Z1836 98),Z2872,Z3929⟩,⟨(R u82 Z1007 82),Z2102,Z3220,Z4023⟩,⟨Z1264,Z2271,Z3601,(R Z4093 u117 117)⟩⟩,⟨⟨(R Z378 u16 16),(R u34 (R u1 Z1666 1) 34),(R u119 Z2621 119),Z3847⟩,⟨(R u80 Z815 80),(R u34 Z1911 34),Z2922,(R Z3948 u14 14)⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3317,Z4040⟩,⟨(R u82 Z1329 82),Z2330,Z3644,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1413,Z2378,Z3735⟩,⟨Z516,(R u98 (R Z1745 u66 66) 98),Z2691,Z3895⟩,⟨(R u82 Z906 82),(R u39 Z2019 39),Z2994,Z3989⟩,⟨(R Z1176 u95 95),Z2224,Z3488,Z4061⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4158 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1441,(R Z2460 u16 16),Z3789⟩,⟨(R u79 Z555 79),Z1799,Z2793,Z3914⟩,⟨Z951,Z2067,(R Z3094 u59 59),Z4010⟩,⟨Z1229,Z2255,Z3542,(R Z4078 u62 62)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1562 63),(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z1841 98),(R Z2883 u55 55),(R Z3935 u117 117)⟩,⟨(R u82 Z1012 82),Z2111,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4027⟩,⟨Z1273,Z2275,Z3616,Z4097⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R u98 (R u65 Z1692 65) 98),(R u119 Z2632 119),Z3858⟩,⟨(R u80 Z819 80),(R u98 Z1932 98),(R Z2937 u61 61),(R Z3953 u14 14)⟩,⟨Z1129,(R u98 Z2163 98),Z3322,Z4044⟩,⟨(R Z1364 u59 59),Z2357,Z3682,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4145,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1425,(R u63 Z2385 63),Z3756⟩,⟨Z528,(R u39 Z1763 39),Z2699,Z3900⟩,⟨(R u82 Z912 82),Z2027,Z3003,Z3995⟩,⟨Z1192,Z2233,Z3495,Z4065⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u30 Z1452 30),(R u80 Z2479 80),Z3800⟩,⟨Z562,(R u34 Z1810 34),(R Z2802 u117 117),(R Z3918 u14 14)⟩,⟨Z963,Z2080,Z3113,Z4014⟩,⟨Z1235,Z2259,Z3572,Z4084⟩⟩,⟨⟨(R u39 Z310 39),(R Z1574 u15 15),Z2594,Z3831⟩,⟨(R u80 (R u79 Z807 79) 80),(R u39 Z1855 39),(R u119 Z2889 119),(R Z3939 u62 62)⟩,⟨(R (R Z1044 u5 5) u22 22),(R u34 Z2125 34),(R u63 Z3246 63),Z4031⟩,⟨Z1282,(R u13 Z2285 13),Z3620,(R Z4101 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1715 34),Z2647,Z3863⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z2948,(R Z3957 u14 14)⟩,⟨(R Z1151 u55 55),(R Z2195 u59 59),Z3327,Z4048⟩,⟨Z1370,Z2363,Z3688,Z4129⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,Z1429,(R u63 (R u39 Z2396 39) 63),Z3762⟩,⟨(R u79 Z544 79),Z1780,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z934,Z2051,Z3016,Z3999⟩,⟨Z1216,Z2241,Z3503,Z4070⟩⟩,⟨⟨⟨Z146,(R Z4166 u62 62),Z146,Z146⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2511,Z3806⟩,⟨(R u80 Z598 80),(R u98 Z1826 98),(R u127 (R u119 Z2850 119) 127),Z3924⟩,⟨(R u82 Z997 82),Z2091,(R (R Z3120 u123 123) u128 128),Z4018⟩,⟨Z1254,Z2266,Z3578,Z4089⟩⟩,⟨⟨(R u79 Z334 79),(R u80 Z1649 80),(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z1901 u103 103) u117 117),Z2897,(R Z3944 u14 14)⟩,⟨Z1063,(R u98 Z2145 98),(R u63 Z3271 63),Z4035⟩,⟨(R u82 Z1316 82),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3637,Z4116⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1731 98),Z2664,Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u39 Z1979 39) u55 55),(R (R Z2961 u123 123) u125 125),Z3981⟩,⟨(R Z1155 u55 55),Z2205,Z3337,Z4052⟩,⟨(R (R Z1389 u95 95) u123 123),Z2368,Z3718,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4138,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1400,Z2375,Z3725⟩,⟨(R Z511 u66 66),(R u98 Z1739 98),Z2681,Z3884⟩,⟨(R u82 Z901 82),(R u39 Z2013 39),(R (R Z2990 u26 26) u62 62),Z3986⟩,⟨Z1167,(R (R Z2221 u111 111) u123 123),Z3397,Z4058⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1438,(R Z2457 u16 16),Z3784⟩,⟨(R u79 Z550 79),(R Z1794 u103 103),Z2756,Z3910⟩,⟨(R Z940 u20 20),(R Z2060 u103 103),Z3091,(R Z4007 u117 117)⟩,⟨Z1226,Z2252,Z3538,Z4075⟩⟩,⟨⟨(R Z191 u66 66),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),(R u98 Z1837 98),Z2878,Z3930⟩,⟨(R u82 Z1009 82),Z2103,(R (R Z3224 u125 125) u128 128),Z4024⟩,⟨Z1265,Z2272,Z3606,(R Z4094 u117 117)⟩⟩,⟨⟨(R u80 Z388 80),(R u34 (R u1 Z1668 1) 34),Z2623,Z3848⟩,⟨(R u80 Z816 80),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61),(R Z3950 u14 14)⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3318,Z4041⟩,⟨Z1341,Z2331,Z3649,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4142,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1418 u20 20) u26 26),Z2379,Z3738⟩,⟨Z520,Z1746,Z2693,(R Z3896 u14 14)⟩,⟨(R u82 Z907 82),(R u39 Z2020 39),Z2995,Z3990⟩,⟨Z1182,Z2228,Z3489,Z4062⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4159 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1444,(R Z2461 u16 16),Z3791⟩,⟨(R u79 Z556 79),(R u34 Z1800 34),Z2794,Z3915⟩,⟨Z952,Z2070,(R Z3096 u59 59),Z4011⟩,⟨Z1231,Z2256,Z3543,Z4081⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1566 63),(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R u80 (R u79 Z804 79) 80),Z1850,(R Z2884 u55 55),Z3936⟩,⟨Z1021,Z2112,(R (R Z3229 u94 94) u128 128),Z4028⟩,⟨Z1274,Z2276,Z3617,Z4098⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1694 65) 98),(R u119 Z2633 119),Z3860⟩,⟨(R u80 Z821 80),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),(R Z3954 u14 14)⟩,⟨Z1130,Z2170,Z3323,(R Z4045 u117 117)⟩,⟨(R Z1366 u59 59),Z2358,Z3683,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1426,(R u63 Z2388 63),Z3758⟩,⟨Z532,(R u39 Z1764 39),Z2706,Z3901⟩,⟨(R u82 Z914 82),Z2028,Z3004,Z3996⟩,⟨Z1202,Z2235,Z3496,Z4066⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u30 (R u13 Z1455 13) 30),(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨Z565,(R u34 Z1811 34),(R Z2804 u117 117),Z3921⟩,⟨Z964,Z2083,Z3117,(R Z4015 u62 62)⟩,⟨Z1247,Z2261,Z3574,Z4085⟩⟩,⟨⟨(R u39 Z319 39),Z1606,Z2597,Z3833⟩,⟨(R u80 (R u79 Z808 79) 80),(R u39 Z1866 39),(R u119 Z2891 119),(R Z3941 u14 14)⟩,⟨(R (R Z1048 u5 5) u22 22),(R u34 Z2128 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4032⟩,⟨Z1283,(R Z2297 u61 61),Z3632,(R Z4102 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1716 34),Z2652,Z3864⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z2958,(R Z3958 u14 14)⟩,⟨(R Z1152 u55 55),(R Z2196 u59 59),Z3328,(R Z4049 u62 62)⟩,⟨Z1375,Z2364,Z3697,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4150,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1430,(R u63 (R u39 Z2399 39) 63),Z3763⟩,⟨(R u79 Z545 79),Z1781,(R (R Z2722 u55 55) u61 61),Z3905⟩,⟨Z935,Z2053,Z3017,Z4000⟩,⟨Z1217,Z2242,Z3506,Z4071⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R Z4167 u62 62),(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2512,Z3808⟩,⟨Z600,(R u98 Z1827 98),(R u119 (R (R Z2855 u103 103) u117 117) 119),Z3925⟩,⟨(R u82 Z998 82),Z2093,(R Z3121 u123 123),Z4019⟩,⟨(R Z1256 u26 26),Z2267,Z3579,Z4090⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u80 (R u79 Z812 79) 80),Z1905,(R Z2911 u128 128),(R Z3945 u14 14)⟩,⟨(R Z1072 u117 117),(R u98 Z2148 98),(R u63 Z3272 63),Z4036⟩,⟨(R u82 Z1322 82),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3639,Z4117⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1732 98),(R Z2670 u20 20),Z3880⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u39 Z1982 39) u55 55),(R Z2963 u125 125),Z3982⟩,⟨(R u119 Z1159 119),Z2211,Z3339,Z4054⟩,⟨(R (R Z1390 u95 95) u123 123),Z2369,Z3719,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4139,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1401,Z2376,Z3726⟩,⟨Z512,(R u98 Z1740 98),Z2682,Z3885⟩,⟨(R u82 Z902 82),(R u39 Z2016 39),(R (R Z2991 u26 26) u62 62),Z3987⟩,⟨(R u119 Z1171 119),(R (R Z2222 u111 111) u123 123),Z3399,Z4059⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1439,(R Z2458 u16 16),Z3786⟩,⟨(R u79 Z551 79),(R Z1795 u103 103),(R (R Z2778 u22 22) u62 62),Z3912⟩,⟨(R Z941 u20 20),Z2064,(R Z3092 u59 59),(R Z4008 u117 117)⟩,⟨Z1227,Z2253,Z3539,Z4076⟩⟩,⟨⟨(R Z193 u66 66),(R u63 Z1557 63),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R u98 Z1839 98),(R Z2880 u55 55),Z3931⟩,⟨(R u82 Z1010 82),Z2106,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4025⟩,⟨Z1267,Z2273,Z3613,Z4095⟩⟩,⟨⟨(R Z402 u70 70),(R u34 (R u1 Z1669 1) 34),(R u119 Z2626 119),Z3849⟩,⟨(R u80 Z817 80),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61),(R Z3951 u14 14)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3319,Z4042⟩,⟨Z1355,(R (R Z2354 u14 14) u62 62),Z3661,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4143 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1421,Z2380,Z3739⟩,⟨Z521,(R u39 Z1751 39),Z2696,Z3898⟩,⟨(R u82 Z909 82),(R u39 Z2021 39),Z2997,Z3991⟩,⟨Z1190,Z2229,Z3491,Z4063⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4160 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1446,(R u80 Z2474 80),Z3794⟩,⟨(R u79 Z557 79),(R u34 Z1801 34),Z2799,Z3916⟩,⟨Z960,Z2076,Z3111,Z4012⟩,⟨Z1232,Z2257,Z3555,Z4082⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R u63 Z1568 63),(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u80 (R u79 Z805 79) 80),Z1852,(R u119 Z2886 119),Z3937⟩,⟨Z1023,Z2114,(R u63 Z3235 63),(R Z4029 u117 117)⟩,⟨Z1277,Z2281,Z3618,Z4099⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1695 65) 98),(R u119 Z2639 119),Z3861⟩,⟨(R u80 Z829 80),(R u98 Z1937 98),Z2946,(R Z3955 u14 14)⟩,⟨Z1137,(R Z2191 u59 59),Z3324,Z4046⟩,⟨(R Z1367 u59 59),Z2361,Z3684,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4147,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1427,(R u63 (R u39 Z2390 39) 63),Z3760⟩,⟨(R u79 Z539 79),(R u39 Z1765 39),Z2710,Z3902⟩,⟨(R u82 (R Z916 u66 66) 82),Z2030,Z3013,Z3997⟩,⟨Z1210,Z2236,Z3498,Z4068⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4164 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u13 Z1464 13),Z2488,Z3803⟩,⟨Z585,(R u34 Z1813 34),(R u127 (R u119 Z2837 119) 127),Z3922⟩,⟨Z966,Z2086,(R (R Z3118 u123 123) u128 128),(R Z4016 u62 62)⟩,⟨Z1248,Z2262,Z3575,Z4086⟩⟩,⟨⟨(R u79 Z328 79),(R u30 Z1617 30),Z2598,Z3835⟩,⟨(R u80 (R u79 Z809 79) 80),(R Z1877 u5 5),(R u119 Z2892 119),(R Z3942 u14 14)⟩,⟨Z1051,(R u34 Z2131 34),(R u63 Z3269 63),(R Z4033 u62 62)⟩,⟨Z1285,Z2307,Z3633,Z4114⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2653,Z3866⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1965 39),(R (R Z2959 u123 123) u125 125),(R Z3959 u14 14)⟩,⟨(R Z1153 u55 55),Z2198,Z3333,Z4050⟩,⟨Z1381,Z2365,Z3706,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4152 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1432,Z2435,Z3764⟩,⟨Z546,Z1782,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨Z936,Z2054,Z3071,Z4003⟩,⟨Z1222,Z2247,Z3517,Z4072⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R Z2537 u117 117),Z3809⟩,⟨(R u80 Z610 80),(R u98 Z1828 98),Z2859,Z3926⟩,⟨(R u82 Z999 82),Z2094,(R (R Z3122 u123 123) u128 128),Z4020⟩,⟨(R Z1260 u26 26),Z2268,Z3582,Z4091⟩⟩,⟨⟨(R u79 Z343 79),Z1659,(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1906 34),Z2912,(R Z3946 u14 14)⟩,⟨(R Z1074 u117 117),(R u98 Z2151 98),(R u63 Z3273 63),Z4037⟩,⟨(R u82 Z1323 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3641,Z4118⟩⟩,⟨⟨(R Z455 u77 77),(R u98 Z1735 98),(R Z2671 u20 20),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u39 Z1983 39) u55 55),(R (R Z2964 u123 123) u125 125),Z3983⟩,⟨Z1161,(R (R Z2217 u111 111) u123 123),Z3341,Z4055⟩,⟨(R (R Z1392 u95 95) u123 123),Z2370,Z3721,Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
