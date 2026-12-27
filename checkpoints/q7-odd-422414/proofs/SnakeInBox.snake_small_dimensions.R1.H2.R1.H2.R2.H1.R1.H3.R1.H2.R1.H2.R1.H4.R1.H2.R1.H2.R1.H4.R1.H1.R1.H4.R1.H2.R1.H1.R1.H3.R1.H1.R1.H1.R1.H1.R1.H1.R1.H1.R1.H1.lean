import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2421709 : Store4 := (node (node (node (node (node (lf 155659) (lf 101717107957911) (lf 123710025113761) (lf 3309941)) (node (lf 5570453523) (lf 1745097) (lf 893009) (lf 5570453523)) (node (lf 85837127663781805736280076) (lf 122609439694991) (lf 139104664395965) (lf 85837127663781805736280076)) (node (lf 102815948431499) (lf 136903761928345) (lf 3375425) (lf 102815948431499))) (node (node (lf 13356032135) (lf 101717107875993) (lf 1892455) (lf 3539325)) (node (lf 117108525703317) (lf 5973352521) (lf 133605831098546) (lf 117108525703317)) (node (lf 6375563287) (lf 15101206735) (lf 3293443) (lf 6375563287)) (node (lf 1392806) (lf 990912328639266970) (lf 3162443) (lf 1392806))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 136904835915977) (lf 119857237147676)) (node (lf 101715094462613) (lf 12175328519691929477130) (lf 139104664576181) (lf 101715094462613)) (node (lf 15100813465) (lf 7852433491) (lf 3440927) (lf 15100813465)) (node (lf 102816485367955) (lf 123709890977949) (lf 3375457) (lf 102816485367955))) (node (node (lf 1171591) (lf 8389107741) (lf 129758144512170) (lf 2031736)) (node (lf 3959644171) (lf 14832738507) (lf 1153058410180968664) (lf 3959644171)) (node (lf 15503515783) (lf 9003002018649834406036) (lf 3326251) (lf 15503515783)) (node (lf 12416622771) (lf 6376087631) (lf 3457387) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 9445746397716005126304) (lf 3408249)) (node (lf 14161191059) (lf 56630151028807) (lf 64329148555315) (lf 14161191059)) (node (lf 121506572181645) (lf 999913480378695822) (lf 1153060609204125884) (lf 121506572181645)) (node (lf 15771984011) (lf 12765570287955625000986) (lf 3506497) (lf 15771984011))) (node (node (lf 13490135177) (lf 136901614182553) (lf 1612345848116297766) (lf 3441023)) (node (lf 1677910035) (lf 14564270279) (lf 66528306159669) (lf 1677910035)) (node (lf 1288081172622131214) (lf 63228026200147) (lf 3449251) (lf 1288081172622131214)) (node (lf 11409866894) (lf 68725987057755) (lf 3490127) (lf 11409866894))) (node (node (lf 11476885643) (lf 102816351084699) (lf 128108541313192) (lf 1490998)) (node (lf 119309428007049) (lf 129207314800843) (lf 1135043461982863540) (lf 119309428007049)) (node (lf 1482925) (lf 7852499029) (lf 3195173) (lf 1482925)) (node (lf 133602945163411) (lf 139103322218709) (lf 3490145) (lf 133602945163411))) (node (node (lf 13892706439) (lf 103916399599773) (lf 1941613) (lf 13892706439)) (node (lf 102814874558611) (lf 14027432077) (lf 2072701) (lf 102814874558611)) (node (lf 11342766217) (lf 66526426865689) (lf 3408183) (lf 11342766217)) (node (lf 12685090997) (lf 15101321423) (lf 3285391) (lf 12685090997)))) (node (node (node (lf 2617434119) (lf 3825655861) (lf 63229100089443) (lf 3539321)) (node (lf 12013756563) (lf 127007486173319) (lf 1666395641519685682) (lf 12013756563)) (node (lf 8117414157133615939732) (lf 53331750412361) (lf 2097374) (lf 8117414157133615939732)) (node (lf 11611234445) (lf 122610379350219) (lf 3195205) (lf 11611234445))) (node (node (lf 1812062219) (lf 1116994424628641944) (lf 127558852821190) (lf 85772107743256)) (node (lf 3691175943) (lf 14027399305) (lf 68727597867061) (lf 3691175943)) (node (lf 270365) (lf 133605361361107) (lf 3383707) (lf 270365)) (node (lf 32439284424723) (lf 68725718605853) (lf 3342675) (lf 32439284424723))) (node (node (lf 11610988683) (lf 102816283967642) (lf 58830516477995) (lf 119859250413626)) (node (lf 7969822186296669536392) (lf 5436448843) (lf 2039929) (lf 7969822186296669536392)) (node (lf 161631833481222) (lf 16443416787) (lf 3326245) (lf 161631833481222)) (node (lf 1089973376486105234) (lf 139103322218653) (lf 3359079) (lf 1089973376486105234))) (node (node (lf 14026907785) (lf 139100905906333) (lf 1639378441399517260) (lf 14026907785)) (node (lf 120409073868947) (lf 52232238784587) (lf 1711436585662906428) (lf 120409073868947)) (node (lf 1044936279962468488) (lf 66526426767385) (lf 3359035) (lf 1044936279962468488)) (node (lf 1499191) (lf 12986944728738600517664) (lf 3457393) (lf 1499191)))) (node (node (node (lf 11208351879) (lf 8120639541) (lf 133606435250403) (lf 3391869)) (node (lf 86321931657363) (lf 1646665) (lf 134706483585203) (lf 86321931657363)) (node (lf 2214813719) (lf 6510223433) (lf 141304157634784) (lf 2214813719)) (node (lf 15906218125) (lf 122610245066907) (lf 3162439) (lf 15906218125))) (node (node (lf 5033517067) (lf 33539064487963) (lf 1908841) (lf 136349643374616)) (node (lf 100065692762246) (lf 50033081294923) (lf 139104933028083) (lf 100065692762246)) (node (lf 6509830169) (lf 133055135768722) (lf 3293467) (lf 6509830169)) (node (lf 11289920815357093109778) (lf 53332555702301) (lf 3391835) (lf 11289920815357093109778))) (node (node (lf 1171471) (lf 8389107771) (lf 1630361895557480490) (lf 1835104)) (node (lf 3959660571) (lf 7315529805) (lf 1693419988130136120) (lf 3959660571)) (node (lf 15503532199) (lf 14564368533) (lf 3326247) (lf 15503532199)) (node (lf 4094074931) (lf 1826911) (lf 3506535) (lf 4094074931))) (node (node (lf 114359947870344) (lf 466977) (lf 138554371817676) (lf 114359947870344)) (node (lf 981886983818403978) (lf 12322848423588720623630) (lf 141304224719037) (lf 981886983818403978)) (node (lf 163834346430474) (lf 136903762026649) (lf 3506491) (lf 163834346430474)) (node (lf 1396146674501828630) (lf 123710025212113) (lf 3359091) (lf 1396146674501828630))))) (node (node (node (node (lf 141838208024582) (lf 101717107859607) (lf 9445746397716005191888) (lf 3342709)) (node (lf 10134659219) (lf 1745101) (lf 860241) (lf 10134659219)) (node (lf 86322065875085) (lf 122609439662223) (lf 139104127525053) (lf 86322065875085)) (node (lf 129205167038635) (lf 1117015867454554312) (lf 3408193) (lf 129205167038635))) (node (node (lf 7305658333200028598407) (lf 136901614297257) (lf 57731273482311) (lf 3359103)) (node (lf 954862087250813074) (lf 5436416009) (lf 2007157) (lf 954862087250813074)) (node (lf 1288047087359016974) (lf 15101206733) (lf 3326211) (lf 1288047087359016974)) (node (lf 11409866894) (lf 1810525) (lf 3342667) (lf 11409866894))) (node (node (lf 10403045515) (lf 1414162721943142426) (lf 136904835915945) (lf 126454307012636)) (node (lf 119307280507017) (lf 120410416455883) (lf 139104933028053) (lf 119307280507017)) (node (lf 2392116) (lf 6241853525) (lf 3490079) (lf 2392116)) (node (lf 133603213615283) (lf 139103053766869) (lf 3408225) (lf 133603213615283))) (node (node (lf 13892706439) (lf 11658900734477227950108) (lf 129758144315562) (lf 2064508)) (node (lf 6107127819) (lf 15906480331) (lf 1153058410180968632) (lf 6107127819)) (node (lf 127005875298439) (lf 1777753) (lf 3162419) (lf 127005875298439)) (node (lf 12685058227) (lf 778331) (lf 3539307) (lf 12685058227)))) (node (node (node (lf 9799024774) (lf 101167352037526) (lf 9445746397715736690848) (lf 3424633)) (node (lf 10403111059) (lf 1468216364308684806) (lf 63228563054643) (lf 10403111059)) (node (lf 121508719730829) (lf 999912930287337614) (lf 1153060608667254972) (lf 121508719730829)) (node (lf 129205167022219) (lf 12765570287955624935450) (lf 3522881) (lf 129205167022219))) (node (node (lf 110512261243017) (lf 833265998702641304) (lf 1612345298024710182) (lf 3473791)) (node (lf 1677910023) (lf 15638012103) (lf 68727329415253) (lf 1677910023)) (node (lf 1288081172219478030) (lf 63228026183699) (lf 3482023) (lf 1288081172219478030)) (node (lf 1466419) (lf 53332555816989) (lf 3539279) (lf 1466419))) (node (node (lf 13624369291) (lf 103366643826858) (lf 136355079848104) (lf 136351656640566)) (node (lf 6789122479188201341064) (lf 120410416439435) (lf 1117027414004367540) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 7852433429) (lf 3227941) (lf 12081004712)) (node (lf 133603213598867) (lf 123709890928797) (lf 3514795) (lf 133603213598867))) (node (node (lf 9597722761) (lf 139100906021037) (lf 8389501035) (lf 9597722761)) (node (lf 120407060603027) (lf 15906611405) (lf 68727329366109) (lf 120407060603027)) (node (lf 15637749927) (lf 66526963769417) (lf 3424567) (lf 15637749927)) (node (lf 16443187381) (lf 14967070927) (lf 3375473) (lf 16443187381)))) (node (node (node (lf 4765048839) (lf 3825655833) (lf 194620672491619) (lf 3187075)) (node (lf 14161240211) (lf 113263121064070) (lf 1666395090623021106) (lf 14161240211)) (node (lf 8117414157133615939724) (lf 5436465225) (lf 17249050873) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 121510733439179) (lf 3227973) (lf 15906218155))) (node (node (lf 2885804043) (lf 1116994424494424216) (lf 127558852821158) (lf 100065759117336)) (node (lf 100615582834835) (lf 15638143177) (lf 13724918087124272185396) (lf 100615582834835)) (node (lf 270361) (lf 133604958691475) (lf 3178773) (lf 270361)) (node (lf 63225878470707) (lf 68725987057749) (lf 3211609) (lf 63225878470707))) (node (node (lf 11611119757) (lf 1548349) (lf 1630362445917470794) (lf 128655343566906)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 66528305946681) (lf 7969822190145161576584)) (node (lf 161635054706694) (lf 14295916693) (lf 3162407) (lf 161635054706694)) (node (lf 1089973376620322962) (lf 139103053717661) (lf 3408231) (lf 1089973376620322962))) (node (node (lf 87970460827784) (lf 851282596235411612) (lf 139104127639757) (lf 87970460827784)) (node (lf 120409073868939) (lf 52232238784583) (lf 1711436585126035516) (lf 120409073868939)) (node (lf 1400875) (lf 12691792317210304249880) (lf 3391803) (lf 1400875)) (node (lf 31339772796967) (lf 12986944728738600452128) (lf 3482023) (lf 31339772796967)))) (node (node (node (lf 13355835527) (lf 8120639513) (lf 15705358563) (lf 3416479)) (node (lf 99516071190675) (lf 5436416071) (lf 134156727894226) (lf 99516071190675)) (node (lf 6375612443) (lf 123709085573325) (lf 3162371) (lf 6375612443)) (node (lf 1062952877763674252) (lf 999920078253867210) (lf 3211591) (lf 1062952877763674252))) (node (node (lf 9597722763) (lf 32439015923739) (lf 8121032807) (lf 100066027552796)) (node (lf 1253401) (lf 58829979639883) (lf 136905641320661) (lf 1253401)) (node (lf 10805813401) (lf 1744981) (lf 3490077) (lf 10805813401)) (node (lf 102816619602099) (lf 68725987057693) (lf 3490139) (lf 102816619602099))) (node (node (lf 5301723147) (lf 68723570860085) (lf 130307900334251) (lf 1884262)) (node (lf 6107144219) (lf 5436448781) (lf 1693419987324829752) (lf 6107144219)) (node (lf 127005875314855) (lf 16443482325) (lf 3162411) (lf 127005875314855)) (node (lf 3825639445) (lf 6510338139) (lf 3539303) (lf 3825639445))) (node (node (lf 114359947853960) (lf 175925887434784) (lf 130307833036972) (lf 114359947853960)) (node (lf 981886983751221386) (lf 12322848423588720590862) (lf 141304224653501) (lf 981886983751221386)) (node (lf 12550774955) (lf 136904298930377) (lf 3522875) (lf 12550774955)) (node (lf 1396146674501730326) (lf 123710025212065) (lf 3391859) (lf 1396146674501730326))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 8302034753247350751392) (lf 3252619)) (node (lf 10403094675) (lf 14228750536) (lf 202317388120144) (lf 10403094675)) (node (lf 121506572230805) (lf 999913480378728646) (lf 1153060609204256988) (lf 121506572230805)) (node (lf 12550758539) (lf 1008925627771322520) (lf 3440961) (lf 12550758539))) (node (node (lf 10268778631) (lf 136901614297241) (lf 57731273482279) (lf 3383707)) (node (lf 954862087519248530) (lf 7047159881) (lf 68727597867123) (lf 954862087519248530)) (node (lf 1288081172622163990) (lf 15101206729) (lf 3350935) (lf 1288081172622163990)) (node (lf 1392782) (lf 53332555817045) (lf 3359055) (lf 1392782))) (node (node (lf 11476787339) (lf 103916399648939) (lf 128108608430249) (lf 128653330300956)) (node (lf 119307817394325) (lf 129206509478091) (lf 139104933028021) (lf 119307817394325)) (node (lf 1417385) (lf 7852466261) (lf 3522847) (lf 1417385)) (node (lf 102816619585683) (lf 139103053766861) (lf 3440993) (lf 102816619585683))) (node (node (lf 1695887) (lf 103916399665309) (lf 1062978719843958954) (lf 1695887)) (node (lf 6107389979) (lf 14832771277) (lf 1153058410180837560) (lf 6107389979)) (node (lf 1035927981128999046) (lf 66526963769429) (lf 3277107) (lf 1035927981128999046)) (node (lf 12148170901) (lf 778319) (lf 3244397) (lf 12148170901)))) (node (node (node (lf 1543626759) (lf 100617260679318) (lf 9445746396616225063072) (lf 3449251)) (node (lf 12013723795) (lf 1468229558448218118) (lf 1666395641519816786) (lf 12013723795)) (node (lf 6936696433977169445004) (lf 1712209) (lf 3129438) (lf 6936696433977169445004)) (node (lf 1053944578930204810) (lf 12765570287405265141786) (lf 3547567) (lf 1053944578930204810))) (node (node (lf 900812294652502150) (lf 1116994424628740264) (lf 128108608643239) (lf 3506559)) (node (lf 3691192343) (lf 14564335817) (lf 68727329415221) (lf 3691192343)) (node (lf 1318945) (lf 1522266157712302098) (lf 3514795) (lf 1318945)) (node (lf 32439284441139) (lf 68725718605909) (lf 3162451) (lf 32439284441139))) (node (node (lf 13624500363) (lf 103366643826842) (lf 1925227) (lf 113262180548666)) (node (lf 7969714099905612644488) (lf 129206509461643) (lf 1135041812513849524) (lf 7969714099905612644488)) (node (lf 1368103) (lf 14564368595) (lf 3260709) (lf 1368103)) (node (lf 837769598330101906) (lf 139103322218701) (lf 3539297) (lf 837769598330101906))) (node (node (lf 14026924173) (lf 139100906021021) (lf 7315742797) (lf 14026924173)) (node (lf 102814874558603) (lf 14832738445) (lf 1711436585663037532) (lf 102814874558603)) (node (lf 12416524425) (lf 53332287234073) (lf 3506487) (lf 12416524425)) (node (lf 16443220149) (lf 123160269373646) (lf 3408241) (lf 16443220149)))) (node (node (node (lf 9597689991) (lf 8120639543) (lf 194621209362531) (lf 3219847)) (node (lf 14161436819) (lf 126457260597382) (lf 134706483716307) (lf 14161436819)) (node (lf 8117414155484147122316) (lf 6510223439) (lf 17249050849) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 121510733439131) (lf 3293509) (lf 12684992653))) (node (node (lf 5033287691) (lf 1531963) (lf 127558852591782) (lf 1245208)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 13724936101522781667380) (lf 100615582834823)) (node (lf 794657) (lf 133605361344659) (lf 3424537) (lf 794657)) (node (lf 11289668611578937106450) (lf 53332555767837) (lf 3342681) (lf 11289668611578937106450))) (node (node (lf 13758603405) (lf 4094124085) (lf 1630362445917470762) (lf 1687630)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 1693419988130267224) (lf 7969822190145161560200)) (node (lf 12282306727) (lf 14832836821) (lf 3211559) (lf 12282306727)) (node (lf 1482805) (lf 139103053652125) (lf 3424615) (lf 1482805))) (node (node (lf 936836692953890952) (lf 499769) (lf 139104127639725) (lf 936836692953890952)) (node (lf 981870491076804746) (lf 12322848423588720623686) (lf 141304224719085) (lf 981870491076804746)) (node (lf 58827831861259) (lf 12691900403601361141784) (lf 3440955) (lf 58827831861259)) (node (lf 31339772796951) (lf 12986944728738332016672) (lf 3506545) (lf 31339772796951)))) (node (node (node (lf 11208417415) (lf 101717107974297) (lf 16242229475) (lf 3441021)) (node (lf 99516339626131) (lf 5973286983) (lf 134156727894194) (lf 99516339626131)) (node (lf 2214780943) (lf 14027448525) (lf 3187075) (lf 2214780943)) (node (lf 11476983951) (lf 999920078253867162) (lf 3293511) (lf 11476983951))) (node (node (lf 10403029131) (lf 1414163272303001642) (lf 7047274569) (lf 102265050841116)) (node (lf 48932092846103) (lf 50033081278475) (lf 136905641320629) (lf 48932092846103)) (node (lf 123705863938201) (lf 5973385299) (lf 3359007) (lf 123705863938201)) (node (lf 100617462112403) (lf 68725718556701) (lf 3539291) (lf 100617462112403))) (node (node (lf 5301723143) (lf 4094074909) (lf 129207851638955) (lf 1917034)) (node (lf 3959644179) (lf 7315628109) (lf 13872496542763149099064) (lf 3959644179)) (node (lf 12282290311) (lf 14832803989) (lf 3244331) (lf 12282290311)) (node (lf 7852204085) (lf 6510338127) (lf 3359083) (lf 7852204085))) (node (node (lf 1204243) (lf 178126521466952) (lf 138554371571884) (lf 1204243)) (node (lf 1286173) (lf 12322848423038629232654) (lf 139104664527069) (lf 1286173)) (node (lf 11611234443) (lf 123709622395033) (lf 3277117) (lf 11611234443)) (node (lf 1396146124410372118) (lf 123710025179345) (lf 3424627) (lf 1396146124410372118))))) (node (node (node (node (lf 1204359) (lf 101167352135846) (lf 9445746397716005191840) (lf 3375481)) (node (lf 12013707411) (lf 1630279) (lf 1990771) (lf 12013707411)) (node (lf 121506572230797) (lf 999913480378728590) (lf 1153060609204256956) (lf 121506572230797)) (node (lf 15772115115) (lf 1117012018828214424) (lf 3473729) (lf 15772115115))) (node (node (lf 11342651529) (lf 136901614280857) (lf 1612345848116297798) (lf 3408255)) (node (lf 1237015) (lf 14027399367) (lf 66528306159701) (lf 1237015)) (node (lf 1288081172622163982) (lf 1728595) (lf 3416479) (lf 1288081172622163982)) (node (lf 1360014) (lf 53332555817037) (lf 3457359) (lf 1360014))) (node (node (lf 13624270987) (lf 103916399583387) (lf 136904835670185) (lf 136349911810076)) (node (lf 119307280490633) (lf 129207314784459) (lf 136905641074869) (lf 119307280490633)) (node (lf 1482921) (lf 5973385237) (lf 3178789) (lf 1482921)) (node (lf 133603213631667) (lf 139103053766813) (lf 3473761) (lf 133603213631667))) (node (node (lf 13892706443) (lf 139100906021045) (lf 129207784521898) (lf 13892706443)) (node (lf 85232590957988797898440714) (lf 15906513101) (lf 1153058409375531192) (lf 85232590957988797898440714)) (node (lf 12416524455) (lf 53332287332377) (lf 3359031) (lf 12416524455)) (node (lf 16443154611) (lf 15101321435) (lf 3342701) (lf 16443154611)))) (node (node (node (lf 2617368583) (lf 1515577) (lf 1859683) (lf 3473785)) (node (lf 14161207443) (lf 127007486189767) (lf 1666395641519816754) (lf 14161207443)) (node (lf 8117288054694580748428) (lf 5436465229) (lf 2105567) (lf 8117288054694580748428)) (node (lf 12684992683) (lf 122610379350227) (lf 3178821) (lf 12684992683))) (node (node (lf 1006739467) (lf 1116994424628740248) (lf 127008828350631) (lf 3539327)) (node (lf 3691175955) (lf 15638077641) (lf 68727597867093) (lf 3691175955)) (node (lf 2214830105) (lf 1522279351851835410) (lf 3547567) (lf 2214830105)) (node (lf 63225878454323) (lf 68725718605901) (lf 3277139) (lf 63225878454323))) (node (node (lf 10537246859) (lf 103366643761306) (lf 59930565173323) (lf 1523770)) (node (lf 7969822190145161576596) (lf 981897982156300426) (lf 1135043461982617780) (lf 7969822190145161576596)) (node (lf 56628540137479) (lf 14832804051) (lf 3309861) (lf 56628540137479)) (node (lf 1089971177462849682) (lf 123709890863261) (lf 3342691) (lf 1089971177462849682))) (node (node (lf 14026924169) (lf 139100905971869) (lf 8389501005) (lf 14026924169)) (node (lf 120409073885339) (lf 15906480269) (lf 1711436585663037500) (lf 120409073885339)) (node (lf 15637881001) (lf 66526963769369) (lf 3522871) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 1843297) (lf 3441009) (lf 9002857885867424759956)))) (node (node (node (lf 10134610055) (lf 3825639449) (lf 194621209395299) (lf 3375485)) (node (lf 10182981059645553156114) (lf 126457663250566) (lf 134706483716275) (lf 10182981059645553156114)) (node (lf 8117414157133615890572) (lf 6510223437) (lf 17249018081) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 122610245066955) (lf 3342661) (lf 15906349229))) (node (node (lf 2885902347) (lf 33539064487979) (lf 127008761233574) (lf 123155503644696)) (node (lf 83573018345606) (lf 1663051) (lf 13724936103172250435636) (lf 83573018345606)) (node (lf 2214830105) (lf 119860996235410) (lf 3244315) (lf 2214830105)) (node (lf 11289920813158069854226) (lf 68725987057741) (lf 3359067) (lf 11289920813158069854226))) (node (node (lf 918828892453707914) (lf 4094124061) (lf 1630362445917274154) (lf 1785946)) (node (lf 1269787) (lf 6241787981) (lf 1693419988130267192) (lf 1269787)) (node (lf 11342766215) (lf 16443449557) (lf 3309863) (lf 11342766215)) (node (lf 3825639475) (lf 8265136760400524181660) (lf 3457383) (lf 3825639475))) (node (node (lf 114359947870348) (lf 499745) (lf 130307900154029) (lf 114359947870348)) (node (lf 981886983818403986) (lf 12322785372643846045710) (lf 141304224719069) (lf 981886983818403986)) (node (lf 163831125205002) (lf 123709622493337) (lf 3473723) (lf 163831125205002)) (node (lf 1396146674501828646) (lf 123710025212121) (lf 3539313) (lf 1396146674501828646)))) (node (node (node (lf 13355901063) (lf 136901614297269) (lf 16242262243) (lf 3473789)) (node (lf 99516339658901) (lf 7047028807) (lf 134156727763122) (lf 99516339658901)) (node (lf 6375612439) (lf 123709085573321) (lf 3227907) (lf 6375612439)) (node (lf 11409866894) (lf 999920078253801626) (lf 3342663) (lf 11409866894))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 8121032777) (lf 1277980)) (node (lf 84628054252200188107194376) (lf 58829979607051) (lf 139104664576213) (lf 84628054252200188107194376)) (node (lf 15100813469) (lf 6241820755) (lf 3408159) (lf 15100813469)) (node (lf 133602945179827) (lf 139103322218715) (lf 3318163) (lf 133602945179827))) (node (node (lf 1171595) (lf 8389107765) (lf 129758144512202) (lf 1982578)) (node (lf 6107127827) (lf 14027432139) (lf 136905641107641) (lf 6107127827)) (node (lf 15503646887) (lf 16443416725) (lf 3309867) (lf 15503646887)) (node (lf 7852236853) (lf 794719) (lf 3391851) (lf 7852236853))) (node (node (lf 3422773267) (lf 1679561) (lf 893033) (lf 3422773267)) (node (lf 85837127663781805736280084) (lf 114912858300559) (lf 139104664527037) (lf 85837127663781805736280084)) (node (lf 15772000427) (lf 136904298930329) (lf 3350935) (lf 15772000427)) (node (lf 101717107957927) (lf 123710025179297) (lf 3539315) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199618a83dd05e9 0xc1a333c2ad0509 0x1742334c30b054e 0x189429e45d18c4a) (w 0x19ae09285810a7b 0x932336c0e50249 0xc74183466f8116 0x14ac307431d80ca)) (q (w 0x162a307c5d709ae 0x1834305458b8a5e 0x182c30685ee8ce3 0x19d629e86068ce7) (w 0x1716305860d0b89 0x4d4305c3df07e9 0x135621d84d48cef 0x143233cc53d0b81))) (q (q (w 0x150c296862d8c5a 0x143233ec1290cf7 0x181c33fc5310c46 0x170431286228d03) (w 0xfd4342c50d0d07 0x15c631285708d0f 0x175a344c68109b1 0x10ae215868b8a56)) (q (w 0x1a3610681670411 0x59c347c17f0295 0x732348c20d0412 0x5ac3474693830e) (w 0x1a3e14784370862 0x135a34ac68109a9 0x85429886978c0e 0x1a6628686490c46)))) (q (q (q (w 0x1a46251843b0d22 0x23c348868f0cb5 0x198426083370932 0xb1414284610a26) (w 0xb2432b83db097e 0x145427a865908be 0x1a660e486988d23 0x149c2b980e50485)) (q (w 0x71c327850d0c4e 0x196c21d86990d26 0x1a4425081ab0d1e 0x5cc32b828507b6) (w 0x117c23082c9058a 0x198426084bf0946 0x13d428a86590a26 0x494072864e8a4f))) (q (q (w 0x14a423185410316 0x2c2ea8135059a 0x53405380b50852 0x83c31a82070412) (w 0x10ec26a84d706de 0xe6a166c40f0d02 0x1a46287868f8592 0x854340c68109ad)) (q (w 0x135c33a81248d33 0x4e410d864f01ca 0x2cc0458635049a 0x10a233ac3db014e) (w 0x8240a6820f0c1e 0x19241668675041a 0x1a4432b83db0d32 0x125424b865b0876))))) (q (q (q (q (w 0x1964293840f0832 0x145428984a30cc2 0xb3627a84f909ee 0x125618482df0ccd) (w 0x13d631186250bd5 0x1512166c2cd0cb9 0x18142f244f78a5e 0x13e613e84710b26)) (q (w 0x92a293c1870351 0x14bc3174545838e 0x39409345938a1a 0xc2e24a830a8bcb) (w 0x2a24ac16f040d 0xc84184460f8396 0x184c2b146758a1e 0x50c0db85470ac7))) (q (q (w 0x1a4610a81f6836f 0x13ba34cc1eb099d 0x118a34dc4b104b6 0x73234ec1a5008e) (w 0x64c283469f83c2 0x15c42c046a1831e 0x1a960af84328d47 0x1a9e30c861b0b85)) (q (w 0x185a354c37f0815 0x172c2e446ab8a62 0x169a356c5890b93 0x172c2d445a78be6) (w 0x1abe294856a8b53 0x160a33cc67907e5 0x16da358c6190c36 0x14b42bc45b78c4a)))) (q (q (q (w 0x1ad630d85728d67 0x2a359c6b30b75 0x165a35bc0e901da 0x1ae62a8827d0a4a) (w 0xf341e4831f0509 0x1aee28a84070816 0x1022314c6290a19 0xddc14283cd0636)) (q (w 0x14541f486bb06fa 0x164e2c9856e8d77 0x1af61e683c90509 0x195a35fc15f0341) (w 0x2407b46c187c2 0xc6c14240f781f2 0xc6e1f2865481f3 0x16042b3c6250acd))) (q (q (w 0x8fa362c1fb0d87 0x1abc2a046c78356 0x1b2604580b88a83 0x1b2e32482150cc1) (w 0x18621e2c3c50509 0x14b42a146cd8c36 0x150e0b5814a8a5b 0x1542367c58f04f9)) (q (w 0x165c292c1430a4a 0x13920edc27d03b6 0x12f42a145518972 0x92a2a1c4e509ce) (w 0x682368c24d0092 0x12e424e46d3830e 0x1b5e20c84608dab 0x169236cc3e90a21)))))) (q (q (q (q (q (w 0x186c2dc45a58c4a 0x1b7625c84e08db7 0x10d236fc3e30cad 0x57c0d446e182be) (w 0x1b8e1ef86588353 0x19c372c1850349 0x2cc0e282088dcf 0x14ae29585f08dd3)) (q (w 0x17722f8c2e708f9 0x1bb630386eb8c4a 0x8ba148c2910611 0x17f2117c231028e) (w 0x17f62ba82318c1a 0x1bbe01f804500e5 0x17e2376c6ed09ad 0x11ac27946f18c4a))) (q (q (w 0x13c4358827a8de7 0x17e635585f88d63 0x1aae0f081e90499 0x692304c6cd0c11) (w 0x160413d46f582f6 0x1a8e351823e8def 0x184c28d46f984f6 0x50c00185470df7)) (q (w 0x17ee30d85fa8dfb 0x146e28e851b0005 0x147629885dd08a9 0x9342c0825304f5) (w 0x84c10a86388a63 0x18e623584ec8bbb 0x15ea37fc46b08a5 0x1294278452f8a5e)))) (q (q (q (w 0x11402384668af7 0x1c0e21d84da8e03 0x1be2382c021034d 0x61c0d246f984ae) (w 0xf0e1e183c48e0f 0xe721e2c6c303f1 0x17cc2f046c381e2 0x692384c5770bc3)) (q (w 0x186c2ef470b831e 0x90438484548bbf 0x1c36297823c8e13 0x14a6294856b03ed) (w 0x16b21adc35b0a15 0x16822b5c58f0c26 0x18342ea45a18c26 0x17560a282328b5b))) (q (q (w 0x138427381eb0999 0x1c460f182728e1f 0x1384272816f0891 0x1c562f084568e27) (w 0x163a07cc31f01f1 0xc7e13e80030df6 0x12722c7c2af0509 0x71c10646fb881e)) (q (w 0x1b0636086548e2f 0x50a38cc1c704a1 0xd5c28246b98d72 0x1c7615482928e37) (w 0x139238fc2c90609 0x1282390c4e102de 0x186c29f4723838e 0x1c9e25286888e4b))))) (q (q (q (q (w 0x189a394c68507e1 0xaf418f472b8db6 0x150409442b98572 0x98413d454183f2) (w 0x16e639285b88e5b 0x1c96072838b0cda 0x1cbe1be83770509 0x1cc615d80db0715)) (q (w 0x1cce0f381ed0495 0xc1a39ac0d90249 0x50a39bc04b0086 0x71c24e454f8a9e) (w 0x10f418c84848e73 0x1cf6096827a8e77 0x4922c9c59303f1 0x10ec213467b8cf6))) (q (q (w 0x1d0618a84848e7f 0xfd23a1c31107e9 0x188c31285c1062a 0xe8c39446238a1a) (w 0x1d16313850c8c4b 0x1d123a3c3bb0e51 0x1d2e30c87498c36 0xea4394474d89da)) (q (w 0x186430d86268e9f 0x186e18a83f28c33 0x18ba2cbc59704f9 0x189e28682430a5e) (w 0x15ba339c6730909 0x4e4394456f8b1a 0xc1c00d83048b1b 0x143430c84ee8ea3)))) (q (q (q (w 0x18ae315850c8c33 0xd8c27345f38be6 0xc143a882948ea7 0x13d627a850c852b) (w 0x139a3aac08f0411 0x1d5e221843302ce 0x15ca3acc0e50481 0x1d2612085738e92)) (q (w 0x1d6e28984b90a09 0xa1407c82c50529 0x1d7e0b584488ebb 0xe2a3b0c4a309e1) (w 0x165413e476381ca 0x1d961f1850c8b2b 0x9f22ebc5f30bad 0x172c2dd456b8ad6))) (q (q (w 0x117c02682ce8b77 0x15cc11f45f388c2 0x12fc1e485048ecf 0x1d9434183f28ed3) (w 0x1cac1c446838752 0x1454285472b8a1a 0x82400e82068ecb 0x19b61f1866c8ed7)) (q (w 0x1d3a347c3eb0d1d 0xf7c34143db87b6 0x148629080028d07 0xa291c5230005) (w 0x151c0a140038a3e 0x151e2a481428a3f 0x50a2a4c54b0285 0x164413e41438a9a))))))) (q (q (q (q (q (q (w 0x1436317850c84fb 0x14ea29ac60d0a69 0x184c2cc453b8b96 0x153630985528a97) (w 0x151a2a9c6130ab5 0x185413e45478c2a 0xe302800284fb 0x50a2a4c6050a91)) (q (w 0x16fc29c41438bd2 0x156e2df859c8a73 0x1652290c5bf0a41 0x15fc2ac45918b7e) (w 0x15862bf85608ab3 0x1c92291c57f0a45 0x25419b457f87c6 0x166635a823e8b2b))) (q (q (w 0x13bc2cec27509ad 0x1d1433f86cd0c0e 0x172e12b827a8b7f 0x16022cac5950939) (w 0xb0c14a45e98cfe 0x16662cc853e8c0b 0xd4624e83510941 0x1836284819708f5)) (q (w 0x1ae2309c5250b9d 0x13d42424615887e 0x18be1d8873089eb 0xf3c191813f0811) (w 0x1d3e193849e8e4b 0x1ae237dc1ab0df5 0xcac15c476d8692 0x1dbe2c5827a8573)))) (q (q (q (w 0x11f23b8c5e904f5 0x117c23387738326 0x1dde00c800a8eeb 0x1ae230cc46b0c31) (w 0x1834282477988de 0x1dee06b839e8c1b 0x132a3bac2c90ee9 0x6ac126477d83da)) (q (w 0x1df4285477f81ae 0x166c146477d8a0a 0x16417c428d84fa 0xcbe2b5832e8b37) (w 0xf4e1e983d50509 0xe0a2b5c1730dad 0xd5438d43838506 0xc9c1c4471b8efa))) (q (q (w 0xb5c16982f48efb 0xd400685228f03 0xcb23c1c2fb05ea 0x206247848d0102) (w 0xbec17a80350581 0x13e616e84f885f7 0x114a3c2c43b090a 0xfc216ec2dd05a6)) (q (w 0x18e2229c27b0d5a 0xaac2194639894a 0x78c0e746ad886e 0x19e633c81248f0f) (w 0xce23c4c0ed049d 0x135a19cc39f0126 0x12bc3bc478b88fe 0x13cc278878d8962))))) (q (q (q (q (w 0x134e26984f08f1f 0x119c22f818308f9 0x1e4e0c1824e8f23 0x81a19cc3390735) (w 0x20c0524795838e 0x180a041c0d301aa 0x12d625a80a58a4a 0x1dca3cbc1730479)) (q (w 0x1dce22f846705d6 0xfca3ccc55d02f1 0x168436746858d0a 0x7840e845a185f6) (w 0x10c2367c20d0416 0xde4142479b8882 0xb9433343798702 0x3ac1ce42e586aa))) (q (q (w 0x131410f84e28703 0xcfc2cb46678a26 0x131413385088f3b 0x2440e7479f8a26) (w 0x1c3a0e7c24b049e 0x13ca387c281055e 0x154c0bb47a18902 0x8c424641778a3e)) (q (w 0x71410645538c52 0x1e9610f84e48f47 0x9023d3c22309cd 0xca415c47a982f2) (w 0x1c7600f871c8573 0x4923d2c4bd0f49 0x71c12647ab815a 0x12f40e1849e8f5b)))) (q (q (q (w 0x1ec612f85248f5f 0x105a2cac5950935 0xa0c19c47b38c26 0x138a19cc7750ee6) (w 0xaa414a47738946 0x130c3894295860a 0x23412647b58502 0xce616483388f6f)) (q (w 0x1ae22e2c5c507e1 0x120c26d47b9862e 0x1ef60eb81b68f77 0x18062c886010965) (w 0x1802052c0a50965 0xc5c0ef8345868a 0xc123dfc4f309da 0x1fc28d43058556))) (q (q (w 0x9fc1c147c18a3e 0x1f0e251849e8707 0x6d23e2c1cb04a1 0xc3cc41b58aca) (w 0xe0619a83808f33 0x1f1e221822909cd 0x1442147c28f0f35 0xa0c23d479b87d6)) (q (w 0x19c43dd83f48f93 0x1eee31686290b92 0x11523e5c60f0499 0xd1c0ed47cd82e6) (w 0x76e08080ff05b6 0x94216dc21b0c95 0x5cc0d24347830e 0xdbc10d84528c97)))))) (q (q (q (q (q (w 0x374070852288a7 0x86412f827a8f9f 0x9ec0ee84f08fa3 0x38c29047d384be) (w 0xf2c14240df81be 0x85c13d40e3879e 0xb1418e421784aa 0xc76132824e858b)) (q (w 0x1f561ab834d0935 0x93a3ebc061034d 0xd3419b47d9830e 0x1f6e0f18508869b) (w 0x1f761cf80930735 0x1a9e1fa86a709dd 0xb3a3efc01d034d 0x1f86233846105c6))) (q (q (w 0x1cba3f1c1cb0499 0x3a408847e58e4a 0x1fa603281a68fcf 0x45a04ec09d0fcd) (w 0x12723f3c113010a 0x6823f5c1c3097a 0x24412547ed82b2 0xf8c09347ef849e)) (q (w 0x6cc24747f181b6 0x1fd60a681a68fe7 0x6323fbc08d0015 0x192c22b47f9828a) (w 0x126c0f381cc8ff7 0x1b1413d47fd8942 0x692362c2570426 0x5740d347ff8312)))) (q (q (q (w 0x200e0af820a9003 0x94c12c824d0c9d 0x4de09b86c4900b 0x7da362c36309c1) (w 0x6c21b48078366 0x76435c48098032 0x182630484ee9017 0x8f2406c08f093d)) (q (w 0x73212dc1ad04b6 0xb840f18465048a 0x203e23985050a0e 0x1422408c3970a21) (w 0x119c1228511071e 0x1654271869f1022 0x25440782850566 0x144c25c849d0936))) (q (q (w 0x9ac283438f8faa 0x1a7c0f0814b08ea 0xe3c28984e50e42 0x12e424e849b012a) (w 0x11841718466871f 0x11240a3869285c7 0x127424d80950566 0xacc17182848d27)) (q (w 0x1442349c6930faa 0xf9c288480f87b2 0x11dc0c184649027 0xb1c1c282290296) (w 0x1e42163c1e104fe 0xe3c40982c71022 0x1a4c271869f0faa 0x165424e849b012a))))) (q (q (q (q (w 0xeec1f842c78faa 0x20240b081a6870b 0xe5c23381890016 0x126c04a85110b2a) (w 0xb1e16387d5093a 0x12c00588090349 0x11840cb8467049e 0x7840a581830e26)) (q (w 0x254272869f0e42 0xe5e24d82c7093a 0xa0424d88110b29 0x1a7c0c18467072e) (w 0x1c8427281e10296 0x127424d8095058e 0xe5e18a82f8858f 0x119612c870d0a19))) (q (q (w 0x6940d080430eed 0x1a4e12787ef08ef 0x182426b469f82f6 0x57405a820c8c13) (w 0x12741a886988e1b 0x1dde1b180cc8d33 0x9322e2c5c509b1 0xa4a3c8c251031e)) (q (w 0x7a412548118d5a 0x2056049849e9027 0x132a40bc1670341 0xbac23d435b86b6) (w 0x93a175c5090a0e 0x204a40cc17b0e16 0xd6c264481383c2 0x13262e7841486b7)))) (q (q (q (w 0x12e4283481b8a4a 0x1e41748056903b 0x61c3f042e980e6 0x1d3e251874e8fc3) (w 0x101a40ac8150fc5 0x207e26c83a306c6 0x67a410c1570fad 0xa120cfc15700c2)) (q (w 0x1f7a411c323064a 0x81c3fb87df802e 0xf0c1eb48258416 0x1394159875e8787) (w 0x1d7c27343d789c6 0xf5c26683570502 0x1184026845e8503 0x1ccc024824c809b))) (q (q (w 0x6821abc1e703da 0x1140c648278326 0x59c0a28817034e 0x20ae2a5851e9053) (w 0xaec31685a905f1 0x99c283482d87c2 0xaec1c5482f898a 0x13d623584f49063)) (q (w 0x69a419c4430865 0xb24183483582b2 0xc840328306906f 0x10ac315483987d2) (w 0xabc225442b8822 0x19641b786349077 0x126404a81d086df 0xdbc330449983ce)))))))) (q (q (q (q (q (q (q (w 0x17e62fc84ee907b 0x74241fc0450341 0x7461058207011a 0x69a0c4c1890d39) (w 0x5ac0d3469d907e 0x4be09787aa907f 0x1fda3d5c1c10499 0x2106126824f030a)) (q (w 0x89c421c09f01a9 0x144c417484586f2 0x2076289881c905f 0x2723b1c3e30ec5) (w 0xf84398409d84ca 0x18be1f0862e8e63 0x18b21f1c3e30bc9 0xfa43ae45e587be))) (q (q (w 0x181613f86048ebb 0x1c7a3b4c5150ed1 0xf741cb471f87d6 0x186e1ee861a872f) (w 0x1ed240ac1cb1029 0xfac30247b58a26 0x4e609c84528c0b 0x127219cc3eb0671)) (q (w 0x20e2229c351099e 0x4c0a844cf8592 0x1a740c9818c82a3 0x1643fa48478342) (w 0x212616f82ce8feb 0x112a425c15f07ad 0x138a225c4330d5a 0xf44284484d83da)))) (q (q (q (w 0x214600f87f6909f 0x6fc25e884b040d 0x1184171847c837f 0x204640884369097) (w 0x198a429c2bb0719 0x215e32f8855894a 0xe7a42cc2bb08b1 0xbbc02b485b87ce)) (q (w 0x217e0c9824a90bb 0x52a339c67309ad 0xe40bb48618376 0x15f60a1857c90c7) (w 0x1fbc127804b01e9 0x1124157830490cb 0x219e0c38692860b 0x1bca1cfc0ef073d))) (q (q (w 0x9a4430486984c2 0x822435c251049e 0x21b60e38795003a 0x3d21adc35b0a0d) (w 0x1f24265486f87a2 0x1392265c2eb06b6 0xd5628984c306aa 0x1f2600c80170415)) (q (w 0x21c615782ad09cd 0x92c12880430e15 0x5743e481a690e7 0x21de0af820690eb) (w 0x824105815b10c1 0x1d2e3a5857a90f3 0x1d3e1c4874f09e1 0x18b433f85bb0c2e))))) (q (q (q (q (w 0x21f6078847690f7 0x14ac39f82f30909 0x13bc30b861f0ba2 0x7e230fc4a50876) (w 0x17e4247487f8366 0x204c40b814a8bf3 0x87c111814a9103 0x9640d985f89107)) (q (w 0x21e442882068bf3 0x56c219843702de 0x2216133824c90a3 0xe841ec80d70c4d) (w 0xf643bd43a18736 0x17ec29787450486 0xe8419384910bfe 0x82a1d0c2b708a2))) (q (q (w 0x1fba228c22102aa 0x6f410345ff82f6 0xf8c06c8640837b 0x10e43b9477b824e) (w 0x1fbe25c84e28ee7 0x18d2443c1730341 0x6340d240ad815a 0x18f2444c0050032)) (q (w 0x2b4324488b81b6 0x223615b8456815b 0x4ba39bc0f90e6d 0x128c37d488f81b2) (w 0x16b426b86910852 0x9ea37dc6710d5e 0x5e2448c2130266 0x224e11e823f006e)))) (q (q (q (w 0x20360e4880d0411 0x7b41ab866f0015 0x7ac1038209003a 0x1094403435783ce) (w 0x1434303856f09ae 0x3643b344258cfe 0xf3c397466f8636 0x7fc0d048958c7e)) (q (w 0x22660e3849e912f 0x20da2eac1490ba9 0x39432b483787d6 0x29c363820c9137) (w 0x59c29e8571024a 0x95410b82330b02 0x8bc09983d903aa 0x25c05f422f8176))) (q (q (w 0x146c2cb85330546 0x9041fa80330a46 0x15c429a85c9024e 0xeac1d383a50a7a) (w 0x4e42c085850b12 0x2ac054813304f6 0x128c30a84dc812f 0xe8c1d383a50a12)) (q (w 0x1bf205fc20f0a1e 0x1d8c05480ab006a 0x13dc2db8125024e 0x4cc1f885cd0b82) (w 0x4e602c81a68153 0x13dc119812702ce 0x2fc284861103d6 0x96433180a90746)))))) (q (q (q (q (q (w 0x134428783d904a6 0x19aa054c1330176 0x195c054827b012e 0xdbc09983d90cb2) (w 0x83c44d822f0176 0x213c31f409789a2 0x143c12c82570cc6 0x2ee0ab81a68153)) (q (w 0x11a4227845f0cb9 0x1dd205fc2b7081e 0xc3418a86550c0a 0x129425887b2845f) (w 0x1dd419186048547 0x193a1b7c6df0636 0xe96129825910ce 0x135c303836f0cfd))) (q (q (w 0x103c27482a30a32 0x1dba1b7c65d0cc2 0x1964227c50d026a 0x198c28a84dd8dc6) (w 0xce418d436f86de 0xbd432a45338dbe 0x10143bc8321053a 0xd8c1a180bf0902)) (q (w 0x1a542df85a70746 0x504299862b0e96 0x143c27482a30a32 0x86c31a865d081e) (w 0x14942e78417090e 0x108421d836f0432 0x1e141f945358cc2 0xd941b58597062e)))) (q (q (q (w 0xc6418b85968c2b 0x185426a8687094e 0x18a429585c90ce2 0x1b8c32c862b0c5a) (w 0x105c29a86630a2a 0x86413c85250b9e 0x198421d842106de 0x18540ef852484f3)) (q (w 0x172433884db09ae 0x18ac31686290a56 0x198c28a86e30cb2 0x9e413b8275074a) (w 0x9de330843b0cba 0x61c23084fb0d25 0xd941b5859084f3 0x212c0cb869286df))) (q (q (w 0x215a26ac18708c2 0x193a27dc4a30e72 0xd8c202453589aa 0x136c096866b8746) (w 0x1b34338827b09e6 0x14343a286290b16 0x14bc3cb47398a1e 0x1943108785834a)) (q (w 0xc3c16b86550de6 0x18440328784861f 0xa8418987030caa 0x153c0d5830f0b22) (w 0x128c25884af093a 0x10ec32782590c12 0x1c14184430f88d6 0x143c37380650016))))) (q (q (q (q (w 0x72c382c31b0613 0x1ce430484a3093a 0xb4415085908397 0x19c4257845709b6) (w 0x18ac31485bf0bc2 0x2054382473988d6 0xbc441c86548e0b 0x181c3758457056e)) (q (w 0x1ce438284a309ae 0x97c349854f02e6 0xc3418781cb04a6 0x8fa0e5c46b0876) (w 0xbc612c827b0236 0x1a740d380610c1d 0x13ec3248691029a 0x12740d582f10c9e))) (q (q (w 0x14bc33884d70946 0x17dc2f7858b0ade 0x10ec0e584f5090a 0x19520e5c66308d6) (w 0x1cbc1a683130c0a 0xe8c16b84050b22 0x12bc279849b101a 0x1d142df86cd0946)) (q (w 0x632187c30d0a1e 0xb2c0d280770322 0x1b7c18d883900ca 0x17be0a0830d061e) (w 0x19437582b70ff5 0x121418d85eb1072 0xc222fbc46b09ea 0xc3c2f7831b0dd2)))) (q (q (q (w 0x153c0a085f7061a 0x1b2c10d82190c6a 0x10840e5820f04ea 0x11ac330843b089a) (w 0x103c0e5c5190cc6 0xc2613b84110cbe 0x69418381731119 0x12d2187c50f00ca)) (q (w 0x136c26b836503be 0x11b41b744b584f6 0x18ac29584850d0e 0xc54187865486df) (w 0x153c1b7830d0902 0x19c409a84b50432 0x143431485e10b16 0x10ec13b84110c56))) (q (q (w 0x196437184e90cc2 0x9ea13bc3090a2a 0x1b8c2f44309826a 0x17a613b851708db) (w 0x19fc30b87a10d09 0x11940d787788bdf 0x11843328173053a 0x19642078469017e)) (q (w 0x145c371862b0b4e 0x2fe13b85130cc6 0x121439d84230b41 0x197c19c8655017e) (w 0x1b8c31585a70a56 0x196432e8657045e 0x108413b85130a2e 0x75c44940bf881e))))))) (q (q (q (q (q (q (w 0x105c2e785610a4a 0x8bc34380bf090e 0xea41db83b30cae 0x1084286852f0bde) (w 0x9ec26a864f0dc6 0x145c32c81350bd2 0x9dc2898663074a 0x180205fc40f0cba)) (q (w 0x9ec1db83b303ba 0x8be23586f309de 0xce61db83b30b2d 0x1d3439483170689) (w 0x97c29283390d0a 0x17ac30b873b045e 0x8be235867f0b02 0xd1632a830d061d))) (q (q (w 0x13bc1d981dd0149 0x17b42e486cd07e6 0x8ba1d2c4850bea 0x134405f8411026a) (w 0x198c28b86590dc6 0x1d0a05fc2770a26 0x524425427786d6 0x25411e81cd02e6)) (q (w 0x108e24e849b0356 0xa8c10c878b0d35 0x11b428b86610a4a 0x1b3405f84130b9e) (w 0x14d42c286710b06 0x11b632e84e9081e 0x9ec0eb85731125 0x1b8c32c8525026a)))) (q (q (q (w 0x75e12c85610a2e 0x10cc0d584950c91 0x14bc0ac889304b6 0x5cc0bf86110296) (w 0x11a423f846109ae 0x158432e865b081e 0x75405f84130b9e 0x224c0d6864884b7)) (q (w 0x188421c852f0d4a 0x86412d869b0c12 0x196c20785250546 0x75c33082590ac2) (w 0x2fc20985cf08da 0x1974274840f0a6a 0xa8e371867e84b7 0x1294264446d8a2e))) (q (q (w 0x11ac34d84ef0a4a 0x160c36680bf04b2 0x96c2c0846d0cc2 0x1294258881a892b) (w 0x15ce23584ef0a6b 0x19842c186cd017e 0x168612d858108da 0xb4c1a1843f0b2d)) (q (w 0x129422b84d909ae 0x1a4c20a81730c72 0x11ac13a85250b9e 0x193c2d0825304be) (w 0x19c42368661092a 0x160c2c286eb0d9a 0x125612d80bf0b02 0xc6427a82a50d0d))))) (q (q (q (q (w 0x9ec0ee85250672 0x185c09a86f309de 0x145c23686e30cb2 0x1a743fc44f588d6) (w 0x184a2d0c44b0342 0x201c3488415035a 0x5340af86490d96 0x15cc310856f0b42)) (q (w 0x196c20784f50cc2 0x125412d844d017e 0x9ea2f4c64f04b2 0x21dc36545ed8d96) (w 0x17d609a827b041e 0x112c34e814510a1 0x47c0fd461382be 0x182421c8433029a))) (q (q (w 0x184c32486cb04f6 0x188430b856f0cfe 0x103c23585730a6a 0x13d433080bf0cb6) (w 0x125612d84950bd2 0x1f7c2b9c69d0015 0xfca332c80302be 0x195a1a2c61b068a)) (q (w 0xd141d183a9073e 0x1a4c0b98457056e 0x4d4235862b0bc2 0x11b437186590b82) (w 0x19aa382c50f0a2e 0xf041cf466b861a 0x19fc22b86df056e 0xa4a1e0c50f0dd6)))) (q (q (q (w 0x10140b082a70642 0x10e41d184330862 0x136426b863906c6 0x5cc1e086070c2e) (w 0x173c349813f082a 0x146423585250a6a 0x13a432d840f0a1e 0x98431f87050cc2)) (q (w 0x96c2f4825304be 0x96e24a8275017e 0x1994401808d040d 0x57c225816f0783) (w 0x196c20784958d4a 0x224a29ac513017e 0x54a2f4c5710366 0x1a440fc86398022))) (q (q (w 0x6b413d85810ace 0x173c2ac852504aa 0x4d433080bf0826 0x1b2c32485150cb2) (w 0x96c33185130a6a 0x149440384c88827 0x9ec2d08255029a 0x18a433f86af0b02)) (q (w 0x19243658413089a 0x196c20781350a6a 0x145432c86e3017e 0x193c12d86630a26) (w 0x103c13c865c8827 0x9e6209825b0cc6 0x96c33185150545 0x7e42a686388547)))))) (q (q (q (q (q (w 0x122428f84c98d22 0x77e25a84d703be 0xb4c1b2880b0d21 0xd1422b8687029a) (w 0x10fc23f84830866 0x15bc2f081df0872 0x4d4371850d0c56 0x181c2e0864904f2)) (q (w 0xc24129869302e6 0x1b2c33082a30b02 0x103c05f865b0c26 0x104c28a86590a26) (w 0x164205fc25b0cc6 0x5540a541df86ca 0x9e60c2887284b7 0x53410386990a65))) (q (q (w 0x19fc11e84290356 0x5cc05f85710ba2 0x108c42b42a388c2 0x1152209c64f0946) (w 0x108e23586ff10c6 0xa12244c0e90015 0xcc414245358d5a 0x6a422e83068ab3)) (q (w 0x6a6287830d00ca 0xbcc32a871f0dbd 0x1fca179c287061a 0x20da183c65f10ae) (w 0xc3418a865500ca 0x2014077863e8b43 0x6a432a461384c2 0x18c14841a9862a)))) (q (q (q (w 0x18e615d86568523 0xb1434785590cbd 0xbec27586550102 0x1a1c152829d090a) (w 0x168c2d885a10532 0xecc0eb86570b2e 0x17ec1d183a9076e 0x17bc29585a70b16)) (q (w 0x964315850d0e8a 0x198c37180bf0a1e 0x145c32c81350a26 0xe8c2f740818cba) (w 0x21f412880950d86 0x195418a86830cae 0x64032805f0016 0x1a4c0d081a504a6))) (q (q (w 0x4d4040864f030e 0x144c37186590cc6 0x20632e850f0a2e 0x17e4378847f0d2d) (w 0x2fc32486cb060e 0x198442b865f0cc6 0x11a4151860683af 0x198c330860909ae)) (q (w 0xdcc14e873e8547 0x154c34a868b067e 0x16d4299862b0e96 0xa8c10d82190a4a) (w 0x75c24a865b0876 0x198405f865f10ae 0x198c12c851907de 0x19c420984d685f7))))) (q (q (q (q (w 0xc1e28686290a5e 0x127428f81ab0991 0x1abc26b84a30962 0x11a42b543738ce2) (w 0x104c08d84ef0482 0x16142ba861d04f6 0x193c12c830706e6 0x132632484210cc6)) (q (w 0x14bc366841309dd 0x13ae331850d0e8a 0x15d40d586af0d21 0x9642518413093a) (w 0x104e32486630c9e 0x15bc0fd811f04f5 0x104c27786210b16 0x11fc219814d09d6))) (q (q (w 0x192436584c90872 0x198c12c8661092a 0x10a208fc64f05f6 0x1a2c0a8c73f02a2) (w 0x15742a688930aee 0x12742a4851f0356 0x132621d84a30962 0x1dd20a8c43b02a1)) (q (w 0x18ac36f831b058a 0x147c2a681510d16 0x7c426482a30432 0x198c12c80bf0a1e) (w 0x198421d865d05f6 0x18400542a38102 0x53404a869d034e 0x128c209849d0936)))) (q (q (q (w 0x9ec08d8240858b 0x11842c5852f02e6 0x182426b84690c22 0xa8c3658307058a) (w 0xbec08f865b0876 0x96404086610cba 0x226a08fc6630c9e 0x14bc1d182410fba)) (q (w 0x2c18d850d0e96 0x5cc22e806100ca 0x68434e81a70cbe 0xa8e287815f0832) (w 0x135c2aa84b10a8d 0x18a4345867102a2 0x1ea2162c43b0c56 0xbc40db807f0002))) (q (q (w 0x5442ed858b0a5e 0x152428f855d0a9a 0x20433082c504b2 0x221c1204001817e) (w 0x9ec214811b029a 0x181c2c5852f0ba2 0x425884d70c22 0x10ec12c80bf058a)) (q (w 0x1b7a000c0810cc2 0x1a2c315831b099e 0x86428f854d02a2 0x196c20e84870002) (w 0x197405f81f10546 0x96404085190cc2 0x608f86630c9e 0x1e3c2cb82d70909))))))))) (q (q (q (q (q (q (q (q (w 0x12bc14e85250f1a 0x1cfc26b84db0962 0x14ac34586cd0ce2 0x96431587450c52) (w 0x1e3424241b78876 0x1cfc38182f3053a 0x161c2e886710a56 0x10ec05f85810b0a)) (q (w 0x5343f486548547 0x2fc39f84290512 0xbdc32a42c58876 0x69401c803300ca) (w 0x1c0c0b98179053a 0x14bc2d486070482 0xb142ed85d90ba2 0x15242ae84810f1a))) (q (q (w 0xa8c13d811b0962 0x19840db82590cba 0xa2a01cc0bf0102 0x10a4162814f07ca) (w 0x5e621d80bf0e7e 0x13cc242866b0e05 0x174436685eb0c0e 0x4b401c81790ba6)) (q (w 0x14942cf82a304f6 0x96428c850f0962 0x196c0db843b0c92 0x47c32e81d70832) (w 0x198c32780010d96 0xe605f80810cc2 0xbc40bc81ad1055 0x181c2c5852f0ba2)))) (q (q (q (w 0x6dc01c84d70c22 0x75c20c865b0876 0x47c00086490d96 0x198432e80bf0c9e) (w 0x13ba000c6630102 0x1b3433880398f16 0x1b2c42b87450c52 0x198c330815f0832)) (q (w 0x10ec2eb8428823f 0x19418d811f0cb6 0x6840d28253029a 0x426a81870d26) (w 0x204330865d017e 0x147c2a681528003 0x201c12a811f8022 0x164c2c5856f04f6))) (q (q (w 0x19520a9c1b30a1a 0x6ac3c0849d059a 0x5341b286910b2e 0x10cc3438685050e) (w 0x120c21f85250862 0x9ec25a82550872 0x162c2b785a70ce2 0x1984286862b0c52)) (q (w 0x1b2c0a9865f09d2 0x108404084950c92 0x14543718659026a 0xd9427c41798002) (w 0x1d0430d8687035b 0x69c0328655062a 0x1a2c21482c5029a 0x19fc31585c10bd6))))) (q (q (q (q (w 0x4d437184e9017e 0x10ec00085150cb2 0x1b2a143c0810cc2 0x12d40a6820f104a) (w 0x162c34586710852 0x2fc286862b0c52 0xa8e330843b026a 0x136c24281ad07e5)) (q (w 0x19c429585c9058a 0x16142c385890ba2 0x196a0d6c43b0b02 0x5e60bc8287850e) (w 0x19542cb82d3072d 0x164032836506d6 0x14940d386870d0a 0x192412a815f0352))) (q (q (w 0x108409a815304f6 0x18ac2d3850d0b16 0x18d20d4c4190cbe 0x86c33288030166) (w 0x19840d4820f0d96 0xb3618a828a8353 0x19640bc81a9050d 0x20400085150dc6)) (q (w 0x6b418441798cba 0x55418a865b0d96 0x1940a5865502b2 0x694129826b04ce) (w 0x193c0c386930342 0x1b8c32c813502f2 0x198400084e90a2a 0xa4a000c65d0102)))) (q (q (q (w 0x1ab421b880900ca 0x218a0bcc1a70103 0x1bfc22a825f04b2 0x18ac2c085e109ea) (w 0x1b8c331846b08da 0x405f85170a26 0x1bac190830e8353 0x13bc30f86170caa)) (q (w 0x72c32f88570b7e 0x13a423582590a32 0x6a4330843b017e 0xb341b741ad8002) (w 0x10a400985570ab6 0x1a2c39f82c502a2 0x1b8c32c862b026a 0x2fc0d686630a2a))) (q (q (w 0x196c21d81f10002 0x4e0d48661092a 0x185c10c86eb0845 0xa1e23584ef0c12) (w 0x97c13a86ed0845 0x2fc27484fb050e 0x1a2c0a842878c9e 0x86428f854d0c56)) (q (w 0x145437181f1017e 0x10ec00982870cc6 0x6a433084950cb6 0x12a42a342cd8002) (w 0x19c40a884d70aaa 0x18ac31482a30d16 0x6a4330843b017e 0x198c28a86590dc6)))))) (q (q (q (q (q (w 0x113c1298693030a 0x14543718659059a 0x4c32782870cc6 0x7c424a865b0876) (w 0x4e0d486610002 0x13bc21f82d30ed9 0xdcc37f84f30d36 0x1d1431485e10d9a)) (q (w 0xa1e12c846b0c56 0x1dba151c0650635 0x115438485e30236 0xa1c15181a502e6) (w 0x13a4235825903ae 0x1b2c3248661017e 0x46e00081a90026 0x12d411b847f08a9))) (q (q (w 0x19c40a9827b0d22 0x4d42c5856f0bc2 0x1964286862b0c52 0x46c33185150dc6) (w 0x2fc32d8179029a 0x4c36586490cc2 0xdba08dc0010352 0x14942a78597062e)) (q (w 0x135c12a8153894e 0x19c413d82c5096a 0x18a409a858b0d16 0x1b8c32c850d0c56) (w 0x10ec0d686630a2a 0x1b2c33080010236 0x13ba08dc1a90026 0x1b34211825f0962)))) (q (q (q (w 0x11ac31587450bc2 0x1b7c30984ee835b 0x1a442b281b9094a 0x7042b786170286) (w 0x178c375807d03aa 0x5ec22a800b0296 0xa8c0d28173030a 0x405f846b035a)) (q (w 0x6a400986490cc2 0x5840a6811b0c9e 0x1a120e0c17902b2 0x18fc32b84810756) (w 0x2c07480f108aa 0x1a4c368824d02e6 0xc2434882530356 0x18ac2c5856f0bc2))) (q (q (w 0x198400080bf0a1a 0x6a400986cb0c92 0x5840a6811b0c9e 0x196409a86e302f2) (w 0x5e60e086630a2a 0x135c0b9851d0c0d 0x72c1518857034a 0x2fc274846b035a)) (q (w 0x46c00986cb0002 0x19840bc865b0876 0x12a40a9411b8352 0x19c416284b509ae) (w 0x18ac314858b0d16 0x4c36580010a1a 0x19840bc865b0876 0x196409a86e30352))))) (q (q (q (q (w 0x4e08d86630a2a 0x17da08dc6070969 0x165c32a843f0626 0xb4c29283491072) (w 0x1a6c27984ef056e 0x1d142f086cd0dfe 0x11ac33080bf0c56 0x13a428c82590002)) (q (w 0x19d418d41538352 0x5e615181a7085e 0x6a4274851902a6 0x422680130836) (w 0x1a1c16e81de82a7 0x120c21f854f068a 0x9ec25a825508fe 0x121c0d48661017e))) (q (q (w 0x4d42268013083e 0x1784286858b0cb2 0x172431486710c56 0x198c28a86e30c5a) (w 0x17d20e0c00102a6 0x9d436586650392 0x14342c581c1041e 0x198c28a86e30cb2)) (q (w 0x106c20f81a902a6 0x54e000844d0026 0x13a40d681790a31 0x106c0d48661017e) (w 0x54c000844d0026 0x11fc3e6869282f3 0x2fc18484b504a6 0x107c24381a90cc2)))) (q (q (q (w 0x54c327844d0026 0x14342c58659026a 0x18a4338862b0bc2 0x198c28a86e30002) (w 0x57c3ca40bf82f2 0x1b920bcc20f0d96 0x5e405f41ad80be 0x107c20d81530c9e)) (q (w 0x422681a90026 0x4e2f084548003 0x18fa05fc8091021 0x52422941538776) (w 0x6a603481a682f3 0x19e03480670015 0x19fc30b84d30e51 0x9dc29283390383))) (q (q (w 0x19fc2e087d104f6 0x19fc0e086f68393 0x19fc2c081c88383 0x195c35a87588393) (w 0x1dc20e5c3e70e8a 0x75e09a83df0d96 0x77e27282b30891 0x1b7c33483310eb9)) (q (w 0x207c2bd42878636 0x433086cb10ae 0x1392151c65f09d2 0x225406742b386fe) (w 0xb1607e813d021e 0x4d41ef82590ee1 0xb4e2d08686859b 0x56441942dd8cae))))))) (q (q (q (q (q (q (w 0x21ea179c41905e3 0xf7c12c83a901ca 0x38402e86fc85ef 0x6c40fa82410252) (w 0x1434232852d0a5e 0xf7c12c86550bca 0x195c3cd8211026a 0x5cc00082cd05ee)) (q (w 0x6cc23241f58c92 0x19241ef81f50cbe 0x72c28841f582e6 0x72e0b982590002) (w 0x72c166c001101d 0x52a0e5c1f50cb2 0x1cf415141f585e6 0x4c31542a38d96))) (q (q (w 0x72c327401388d6 0xf7c117865a8397 0xf7c227422f826a 0x5e60bc884a85ef) (w 0xa1a034c0690015 0xb241ec833500ce 0x1f0c033c31b0dbe 0xb2423184690c12)) (q (w 0x19640db831b0dbe 0x106432d843b05ee 0x19843658179081e 0x1ac20bcc25909d2) (w 0x102c201812d0746 0x1ec029814a836f 0x1c841578029044e 0x18fc38984e509c2)))) (q (q (q (w 0x18d4096813106fe 0x19fc2c0889104f6 0x1964000849f00ce 0x6da033c25905ee) (w 0xfa43ae80f906f6 0xdfc20642878002 0x18d409683a31046 0x185c448827b09e2)) (q (w 0xa1c18d867f0b02 0x196403384a30976 0x19e12c800105ee 0x1a1c1ed85a10cad) (w 0xdfc3718659026a 0xa74213428786c6 0x173c19c8677082e 0x13bc27885250902))) (q (q (w 0x18ac2e086170d16 0x96437186590cfe 0x10a40f9889285f7 0x11842a4840f0aba) (w 0x14bc34584ef08d2 0x19fc286862b0c2e 0x1c7a183c21104b2 0x1b7c3ae80f90556)) (q (w 0x10e417d83070636 0x139427384a30976 0x8441098635050e 0x432d8067041e) (w 0x19fa033c4870cba 0xa3c30b82878636 0xd44251828509de 0x106423482c705c6))))) (q (q (q (q (w 0x40bc80670dae 0x19e32e82590c92 0xdc290855f0bd1 0x8f411f8011015e) (w 0x159c2b881f710fe 0x48411f40118366 0x215c01c403790fe 0xe612c84e90cc2)) (q (w 0x4861f483210815 0xc6c3b381190b25 0x4b401c837f0242 0x185c448827b0c6a) (w 0x4432c85810c0e 0x6cc12c800105ee 0x224a008c6490cbe 0x143429785490aba))) (q (q (w 0x14ca01cc2590dc6 0x1bc433f848f081e 0x123c2fe889282f3 0x11842a4840f0aba) (w 0x5e430b84ef08d2 0xe41bf84e50946 0x1b2c10882130c6a 0x13a40008011041e)) (q (w 0x197c0d9865d04b2 0x1a2008c0670c92 0xaa414a830b0596 0x3e40db8605050a) (w 0x12741a883350946 0xf6418d86df0942 0x113420d82590002 0xfa43f2812080cf)))) (q (q (q (w 0x101c1e5882282f3 0x6de392872f0816 0x195c19380e510a5 0x19540db83e70942) (w 0x4b4098863f02f2 0x1b6c448827b0c6a 0x19c33f87450b02 0x96400082f70cb2)) (q (w 0x1962033c44d0836 0x111c182422f845e 0x181420182850726 0xf6418d86df01f2) (w 0xdfc27386190002 0x12741a884a3045e 0x85410984a10c6a 0x106c033820f0d96))) (q (q (w 0x113412c86490002 0xa6c1974067890e 0xbf417c80af045f 0xebc1d681fb071a) (w 0x16407282bb0ec6 0x6840d28657029a 0x6dc0bc83e70caa 0x18d409681310c7e)) (q (w 0x169c36d889104f6 0x18ac3a285810ade 0x964000867f0a1a 0xa3e39b800a82f3) (w 0x20e414882cb0015 0x127c198833501f2 0x4b41b181208523 0x162c338827b09b2)))))) (q (q (q (q (q (w 0x128c27786210c3a 0x96423580010522 0x216c3a8828e8523 0x1bfc37982b70746) (w 0x16042c186eb0d9a 0x4b4354428f81f2 0xa56448827b0c6a 0xcc419a80f9051e)) (q (w 0x424e849f081e 0x18842c58294851f 0x128c25d84ef01f2 0x11ac1488661051e) (w 0x5e41ec831b0dbe 0x3e624382590002 0x13720bcc1b70c7d 0x3e612c864901f2))) (q (q (w 0x13bc1d986030965 0x185c23585ef0a4a 0x1b8c24382590cfe 0x854147c659026a) (w 0xf9c31c42918422 0x105420586550dfe 0x1bac41181410242 0x13bc29286170b9e)) (q (w 0x139425184bb08d6 0x84c31a829106fe 0x3e410786cb0422 0x424380670842) (w 0x19e00882590c92 0x50c25585af0659 0x374072848f0926 0x9643a287670bf6)))) (q (q (q (w 0x160408c827a81f3 0x46633f87670b26 0x6cc2b38571006d 0x4b41bf8120806f) (w 0x224413d82a30c6a 0xdc2c086070c2e 0x196408c83d90636 0x6cc12c800105ee)) (q (w 0x19f201bc6490cbe 0x1bf405881fd001e 0x4d42b7817501ba 0x196428684650ece) (w 0x5d60d982590dc6 0x50433f81210635 0x128c23584ef0c2e 0x18d40ba837f09ca))) (q (q (w 0x83c36582110426 0x44033865f006e 0x96432480010396 0x5e432c40118c9e) (w 0x409681350262 0x1d9a033c1330c6a 0x48632b86df01ca 0x2a0bcc0010a21)) (q (w 0x12400541cb8fbe 0x12841a883368523 0xa6e0a681fc852b 0x22c0d287df0521) (w 0xcf415086008523 0x1b3436d874e8547 0x90402c864a8557 0xd2c30042c7824e))))) (q (q (q (q (w 0x3fc27882d90542 0xeec1f884f307e6 0xb8e0a681a081ff 0xbee27b852f058d) (w 0x2242182c1410cb1 0x18d40568213078a 0x40db43078c92 0xc2e058851a8613)) (q (w 0x3fa187c259060d 0x854108830507be 0x17242c0861704f6 0x8fc2bc85710a76) (w 0xc3c09d863f01b2 0x440d58649025a 0x3fe327848704b2 0x854108828f0071))) (q (q (w 0xfbc12c864905ee 0xc161f38308851f 0x193c00881ab051d 0x13941d18760851f) (w 0x83c365837f080e 0x15c42c0861704f6 0xf9c31f80d9047e 0x4841478659060a)) (q (w 0x96400881ab0002 0x48207fc0ff0c9e 0x4d4033865907ce 0x96400881ab01fe) (w 0x6ac327830f0c9e 0x5d401c40ff8022 0xdfc0a080ce8073 0x84404680870072)))) (q (q (q (w 0x74c183820f0d96 0x192407f865f006e 0x193c12c80110356 0x9bc138814a8023) (w 0xe63be849e806f 0x10cc34e84190319 0x10ec32d87ed02b2 0x161433884d70872)) (q (w 0x128c33086cb04f6 0x198c00085050eb6 0x11cc42340ff8022 0x1c843f7837902d6) (w 0x1aec14341758452 0x75c13d86590b02 0x3fc27f81750d96 0xdc13882530002))) (q (q (w 0x3fe09d80110cc6 0xfcc19e82d1065d 0x17341c4876307e2 0x48417d81b10b7a) (w 0x1b7c14c865901ca 0xf1c1e983d10cae 0x193c12980ff0746 0x121c00886630c92)) (q (w 0x48621d868081ff 0x66408987e708ed 0x106435642718326 0x484143c65b02b2) (w 0x4863718473050a 0x5a408986c901a5 0x211c17783831112 0x12fc090847b1052)))))))) (q (q (q (q (q (q (w 0x12e433082710296 0x1424260850b0946 0x48600886630002 0x103421d830d0ce5) (w 0x11cc142872f050e 0x1032147c4690002 0x11ec173868906c6 0x48435d831b051e)) (q (w 0x1984138814b097e 0x130428584a30972 0x4433180010a12 0x428484b90d96) (w 0x1ee2090c0110cc6 0xbdc342836504aa 0x198436584a30d12 0x9c6000881d0a0e))) (q (q (w 0x149418b83650b2d 0x89c33086850e52 0x7560ea809f03de 0xe629f86db0071) (w 0x1a840d2805907c6 0x7be07280010296 0x10ec08dc5810235 0x198436582870cfe)) (q (w 0x7bc0a2817508f6 0x196413884fd03aa 0xf4432b86df0532 0xe8c1e383d307aa) (w 0x409d80ff0242 0x121c00886630c9e 0x5d62dc873081ff 0x95c0eac2fb0a19)))) (q (q (q (w 0x18fc37181ef81b2 0x50407f82718c9e 0xa3e23a814a850f 0xc6c32781ef0c7d) (w 0x4433182710d76 0x1fba07fc28701fe 0x75c0d3883f02ce 0x160429e812900b2)) (q (w 0x4129803704f6 0x196437180110cc6 0x198441e868883af 0x7be37184a30972) (w 0x195c07280390cd9 0x7bc28483a3078e 0x193c00086e303ae 0x84c05680110cc6))) (q (q (w 0x69a01cc6490c6a 0x19fc18d869d00d2 0xf9c1c081fb029a 0x14f42b3866d0cae) (w 0x84c056827b0b02 0x164a034c6490c6a 0x1a4407867b0472 0x198c000803907a2)) (q (w 0x18d405686490426 0xe6327801101fe 0x1a629e85811121 0x1a409187f5026d) (w 0xe431f825701b2 0x193c07f8635015a 0x11cc20d40398c92 0x3fe1a084b680d3))))) (q (q (q (q (w 0x1aea09bc54d0a3d 0x4f6371831b027a 0x21fa0ebc4c50295 0x9540d98691023e) (w 0x53c05881fc823f 0x1fb428f865b0a36 0x374070823d02e6 0x1d9c35a856f0422)) (q (w 0x6cc3a2850d0232 0xdc284414f8cbe 0xa6a0fec001029e 0x52c37e88270162) (w 0x38401b84c50a16 0x15bc365821101ba 0x143408c8767029e 0x192432f81b30002))) (q (q (w 0x44331813d03fa 0x69206ec64f0c92 0x5cc1f1814f80b2 0x39431686270a5a) (w 0x1b2c212811e83fb 0x123c286856f0cc2 0x197c0d987450bf6 0xe842cd411f8c92)) (q (w 0x64c32e81a5062a 0x123c31685a908ea 0x1a1a11cc7450bf6 0x1d0418a84390ea6) (w 0x411c814b0452 0x8e6315852b08d2 0x195411c83e70cb1 0x5e40fe865707d6)))) (q (q (q (w 0x128c285811f098a 0x192432f81b30a12 0x44331800104a6 0x198c09e80dd0c9e) (w 0x1aea08fc0390022 0x1d1433786e30282 0x6cc06c823f0d6a 0x7f612b86490cbe)) (q (w 0x44331811f0c7e 0x46208fc64f0072 0x6ac324864f0d96 0x126c22180688473) (w 0x1c8404a87ef06f2 0x9bc01b81cd0452 0x8e425c875b0a12 0x198c000813d01ba))) (q (q (w 0x1be201bc011023e 0x1c42034c0d90d96 0x12e43ad8509032e 0xdc31f81fd00d2) (w 0x47c0d586630002 0x44201bc64f0022 0x1a604880870276 0x1a43fe40dd83a6)) (q (w 0x37428484970932 0xdc12982570c7e 0x198c3278001023e 0xe432f40378022) (w 0x192432781ab0366 0x44409f81ee80d3 0x12643fe8091010e 0x401c8509092e)))))) (q (q (q (q (q (w 0x192431a82130cc6 0xc1c12b863f04a6 0x193c0088069006e 0x196c0b081a28073) (w 0x2c208805902e6 0x3ac32e81230486 0xe6c16582c901ae 0x195c1ec831b073a)) (q (w 0x124419385930cda 0x17ec28484a3091e 0x15b42b4852d0d6a 0x18fc01c865f10fe) (w 0x84c183825304ae 0x401b8635015a 0x4433186490c9e 0xb4418f403780d2))) (q (q (w 0x2c401a8039867a 0xe241f883f3015e 0x172433683e30ec6 0x8fc2bc852d0b76) (w 0x195c14c865901ca 0x4f41e383d307a2 0x36435140dd8746 0x2c4017851a81d7)) (q (w 0x36439a8127015e 0x1b8c1df86de805f 0x404017851e823f 0x8fc2bc853b0a5a) (w 0xe8c324827b0422 0x37431f80eb01b2 0xe2017c11f0c92 0xfcc05780b10066)))) (q (q (q (w 0x90c3b1838907e2 0x16dc2e48125024e 0x16042c4853d0ae2 0x1acc3b1403981ca) (w 0x146c01980350486 0x49409380af0162 0x1ae2019c51f01ca 0xfc41f9833d05a2)) (q (w 0x1b6c2e087630712 0x394019853f0a7a 0xf4432b82990cb2 0x95431f83c707a6) (w 0xe8c324802f04ae 0xcf435c402f823e 0x85c168838907e2 0xe433c86db0b82))) (q (q (w 0x19b42bf853f0a7a 0x195c14c865901ca 0xe8c1e383d307a2 0x3642cc888e8067) (w 0x2b4019863f04ae 0xdc08f802f0c6a 0x198c324864f00d2 0xaf43cc402f8022)) (q (w 0xb5c11740338576 0xe3417c82fd067e 0x14bc12080330ec6 0x18b428685a90b76) (w 0x6cc07280b1023a 0x5cc3a440338362 0xcc0958059034a 0x3941f4865507b2))))) (q (q (q (q (w 0x192403383e70cae 0x18b429681350cb2 0xbc327806707b2 0xf6408c86488067) (w 0x193c01780670066 0x130c411840c8067 0x1b2c159803786fe 0x48201cc001041e)) (q (w 0xf4401c803304a6 0x4cc31a81310c7e 0xbc09681350cb2 0x201a019c0110cc6) (w 0x189c2b7817305c6 0xcc32f81b30a1a 0xf4432b80e50072 0x18d431f83d907ce))) (q (q (w 0x4cc09880670cb2 0x193c017812d026a 0x4600886630c92 0x101c20483771045) (w 0xce25c8508805f 0x195a01cc6c10cfd 0x2bc185406987ce 0x123c07f849281b3)) (q (w 0x3ae20c838e81bb 0xadc16483970ca9 0x106425f853481ff 0xcc1e8863e8203) (w 0x466000825304ae 0x4761d480e50555 0x494094805d0f9d 0x96409a81c880bb)))) (q (q (q (w 0xea432b83eb0caa 0x96437181790382 0x196409a86610c9e 0x1b1c08e411f8cc6) (w 0x16042c1857101ca 0x1f4c16a82a2823b 0xfc41f984f109e6 0x173431087630712)) (q (w 0x39408e82fb0b7a 0x5e41f586570752 0x193c33182590dc6 0x4d4243811f09a2) (w 0x10e4362411d8cb2 0x13bc3a083f50946 0x1624366852b0b92 0x48618a85830b0e))) (q (w 0x694231805901fd 0x220c2a1882481ff 0x40c480ff02fe 0xfd423483630247) (w 0x169400083150242 0x4ae2c485c90b02 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,257),(1,218254266155014),(8,1523894),(9,563008783870836778),(23,9445746397716004733081),(25,9445872513350522077372),(27,633901773859787380369537630361),(28,27717746894),(38,129758144512139),(46,123623217016587794619039766),(51,1818657),(52,15101321306),(64,127008760971407),(65,534854176828936409132123234440),(75,67708074128162539956559897),(78,8117409665079062012051),(82,540496284365783092),(84,9003024540494583013435),(86,12215058455),(93,11342561415),(95,1040455772562309263),(108,213858702778378),(110,921139219441970303187357696050),(111,222657211752454),(113,123709890822301),(117,9335174031210683621558),(123,119859250954395),(124,37783175055498559395102770),(127,12323488019957354414177),(128,76473598089725330551570598),(140,9335174031210011140155),(141,1020100073536186933397640642592),(142,1135040711794221242),(143,138555109933242),(144,53340466244260206708809743619018162208),(145,6774941375210173504233118417477729),(149,3579608565981685549422820261238680087066804256),(151,10551960978765352484889),(155,2416692),(156,1359887),(161,3285044),(167,1392655),(168,13209192881593852379190),(169,85770296369245),(186,10588913034053053702173),(187,31889327218698),(188,222),(196,15839617163),(207,11409891463),(212,13892894855),(214,1532043),(218,14757656497436332810258),(219,9445746397711978176665),(222,828762948898177171),(223,9445854495649517985973),(229,10134634634),(231,8929070911221921120426),(232,8929061902373466046630),(234,423371354281345050),(235,1139547611365474472),(237,47189460052425859839010432889949233178),(239,77380440032891392157483176),(250,9187573052624927621292),(267,1441184319908610073),(280,3449203),(301,100617394946215),(315,106389936675054051289276448),(316,102816283992203),(318,216059672625224),(320,633901471628318968659725156519),(326,3763514135191721926662),(327,1139541013624684712),(328,10403111054),(330,1094498968896159890),(341,8458366497383650343857979038072858),(345,9445854496202025271449),(348,34759974995184208725999622),(354,557128634059094674256763715724),(355,94911228800729906359304218),(358,95),(361,8670956056294506299424),(365,1116992766971658265),(366,8670406615490431221792),(369,1392679),(370,14832836817),(372,6346400623067902591112),(373,9445872510601138765996),(376,136904701657257),(377,1121529913650503849),(379,6510051384),(381,15975303739186753044506),(398,842272647530389658),(412,1837537373954220104),(419,129205167079578),(422,119861331779730),(424,133605831123122),(426,1139547609755197624),(427,134702725259445),(429,77380587624863328548389044),(439,1002768005775273024668538896416),(444,136903761952921),(450,106390084249006641569333277),(455,9335174031210683580598),(463,8191345281055143190685),(466,170161124192868126770207333004160828645408),(480,127005942538406),(481,76472823227382396752560284),(489,139103053611165),(491,9445854496202360815783),(497,1288079525166710798),(533,4243233078744483151910),(549,1117019716348870822),(552,100616656593046),(553,9298276039463032750258),(571,11409776786),(580,842259452384067718),(613,633901773822880386368891420844),(618,138554237534395),(635,3547423),(646,3539038),(655,3178548),(657,224851335921670),(658,3350580),(659,129205166981262),(660,1896046233139953702),(661,3481969),(662,3514655),(663,3547451),(664,15200959387733858910240),(668,3318043),(669,3514653),(670,3383583),(672,28411823044005510519111694),(674,1094478076094898346),(675,3219508),(677,3187015),(679,3309620),(680,9445872513350522044600),(681,522480785271013458),(688,3350827),(689,3186995),(691,3383607),(695,3547447),(697,11141267590),(702,2596916),(709,3547457),(710,436900847076179993),(711,128107333427404),(712,222656742391880),(713,423369154989801494),(714,1099011914909565140),(715,224306009833544),(718,1693419988130267197),(722,3383631),(723,3481935),(724,3514703),(726,3449191),(733,3514715),(738,299616551934922590019721297952),(740,3514721),(741,1441184320109936669),(746,136351858401432),(750,136349642858551),(751,3416427),(752,3481963),(758,1441288232414707744),(759,4612122919274463854624),(760,138554371612844),(761,8707921672962785788108),(765,3416435),(767,103366643785875),(770,1035948324778795213),(773,1585320401054597152),(774,9445872510601139028172),(775,1094477525801844870),(778,555401974442492904691428915001279254306848),(781,1585320401323024416),(785,436900846807670816),(786,995348850271780896),(788,3440734),(789,3473502),(790,3506270),(791,12765709907790410670109),(805,1163307),(819,1139547610493149365),(822,1288079525166710806),(824,3449209),(827,193520556769360),(828,29319919527915763213221910),(829,51679194202134),(830,51679194169358),(831,3383390),(833,563003285842821152),(834,436900847076114464),(835,436900846807679008),(836,544999332895195192),(837,3481959),(838,100617260703894),(841,12617998506),(842,544999333499224152),(846,1360011),(847,12617998509),(848,1153060609203740843),(851,2535588435190149232549219231301664),(853,102816753819802),(854,127008761258150),(855,3449143),(858,3416379),(859,102814874558598),(862,139103322218696),(863,15503646890),(869,16644489273),(870,3416445),(871,8929061901822569136274),(872,103366643826827),(873,15772115110),(874,1139547611231699122),(875,1094504467595583658),(876,17181712591),(877,3416411),(878,9445872513350522175704),(880,127558852591799),(881,1835103),(883,13893066891),(884,842274297670213779),(887,94018982731912),(890,12550774926),(893,1042418959786412277014991396902),(895,1630371791766306890),(896,129207784038539),(899,15772115086),(901,12684992654),(902,100617260572807),(903,77380550735878779414651081),(905,9445854496202361077960),(906,1914089222441615402),(907,1094477526070509718),(908,1094477526070542490),(909,77380587624863328548651225),(910,119310837670039),(912,1153058410180837545),(913,1094498968359362743),(915,4612231017210527285304),(916,436900847076180000),(917,423388948615282714),(918,1441220603993653277),(919,123709622419609),(921,134702725243050),(922,10551960980964577091606),(925,1657384043413250121),(927,1612355193965133894),(928,1657384043480358991),(930,3407966),(931,4612122919274195189789),(934,563013732344250460),(938,950360688727310483),(939,9445854489055267061929),(941,1139547611231781084),(943,128108541313191),(946,1139540463198109884),(948,1139544312227045589),(949,101167352135815),(951,238048294404128),(952,51681073496096),(953,1153058406153494633),(955,5903647236803349512281),(956,563009882442760244),(957,86446239585475346231984142),(959,103366642786331),(961,1012735900909727103666564030482),(963,1089975025887764626),(964,846779545692643467),(968,102816283992218),(969,1058449279075852442),(970,1094477526137757862),(973,17181663439),(974,1837519780828512328),(975,1139547609687875765),(977,842273746773524627),(978,9445854495651665469621),(979,9445854489604351516841),(981,846779546430816403),(982,1094478076094898330),(983,1121529911972421813),(984,27448549437),(986,1139547610359202005),(987,846779544618852499),(989,4464548966684518973472),(990,513441697225924626),(991,63140865398124028221017731345622376520),(992,234215219981795334),(994,1094477525197996179),(995,9445854489054595588249),(996,101167351849095),(997,8965964399367460831366),(998,1630397080600928354),(999,224854087524358),(1000,1441220608355901472),(1002,133605831155925),(1003,1360007),(1004,129205234262170),(1005,9445872510600199184563),(1007,1237127),(1008,8670987648019868377226),(1009,1094478076094660755),(1011,8117414157133615882380),(1013,1121529913046163637),(1014,15503540393),(1016,1288079523354746894),(1018,319503),(1019,98416425255046),(1023,15771746443),(1024,12282085511),(1025,127005942538390),(1033,102816753819818),(1034,1099011912359174291),(1035,12416532649),(1036,102815948292238),(1038,1139547611231781052),(1040,1384583),(1041,15101231313),(1042,101167352037514),(1044,128655344214185),(1046,481935193277063182),(1047,1139547610761617589),(1048,104576031423286146071388186),(1050,15503532174),(1053,136355079921832),(1054,136354475475033),(1055,15637749902),(1056,846779544618852486),(1057,65288783476248604570755208),(1058,75263159357832243644145800),(1059,130307832889510),(1060,981899631557959818),(1061,1135036313881641130),(1062,9445854489602539585717),(1066,138546586230899),(1067,138554706436213),(1068,13355924648408021327914),(1070,1067447680156934282),(1071,1067456478330634413),(1072,842273747646120104),(1074,8043694750228364476572),(1075,15772123323),(1076,1711436585058926621),(1077,6899906535768945041562),(1078,1094477526137757831),(1079,76472860120873839417770122),(1080,1153058407831904440),(1082,12349530247),(1083,127005942538418),(1084,8523238036351483216022),(1085,601692660903777071975251804186),(1086,120409073991835),(1088,102816753746090),(1089,136901614297260),(1090,1139513522210095258),(1093,837755298705260571),(1097,11585897409256698110002),(1098,1013431426757107740),(1099,101717107957930),(1100,1099011913835569335),(1101,14630215707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2421709,get4 s2421709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2421709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce402e80ab0f9d 0x11ac090405d86da 0x413d812b0cba 0x193c33182590dc6) (w 0x196409a8011023e 0xdd2090c11d0caa 0x174095c27d0b66 0x1d7c27b82fb0532)) (q (w 0x48c41285ab02be 0x10e41d284690312 0xedc1d9836309ce 0x134400083f307ea) (w 0x4841078011090e 0x198c3718259023e 0x196418a864f026a 0x96a02ec11d0caa))) (q (q (w 0x62407f882502fe 0x1d043b984ee81ff 0x14ac36680ff08d2 0x17042e385c30b4a) (w 0x96408e865500ba 0x6fc32786590cc6 0x4090820f023e 0x128c353405d8022)) (q (w 0x10e427384e306c6 0x17432e846b074a 0xfb4090820f062a 0x408e865502f2) (w 0x193c33182590dc6 0x4d4243811f09a2 0x1fc3de405d8cb2 0xbd207fc241047a)))) (q (q (q (w 0x165c16082890622 0x83c3b8411d8b46 0x193c33182590dc6 0x14940d78892823f) (w 0x1e6c32a811d0ac2 0x3941db83b30cae 0x17bc2d3852f01c2 0x4315850d03aa)) (q (w 0x197c12c86590dc6 0x6f40e540e1889a 0x57c40181d10d3a 0x198c08f80e10cb6) (w 0x386008805d0c9e 0x193c12c820f05ed 0x47e0af83c0823b 0x8ec27784ad01f1))) (q (q (w 0x19fc00981d50c2e 0x47408f865b0822 0x193c12c86590dc6 0x11ac02e80110cbe) (w 0x4d433180e10cba 0x7a428340138cb2 0x1a74412405d83d6 0x3e612d81d081c3)) (q (w 0x874284883d0c49 0x4400081eb03d2 0x185208ec6590dc6 0x9ec26d82550a4a) (w 0x16042e085eb0c0e 0x196c090c43b0cfe 0x13a432c86e30c9e 0x48e330844d041e))))) (q (q (q (q (w 0x18d441e82d3012d 0x5fc08e814b0442 0x193c091815f0342 0x144433086590dc6) (w 0x2a04bc0010022 0x834386811d8166 0x17540c78507092e 0x211c225818d083e)) (q (w 0x40af869d0342 0x542091c0111052 0x9ec2088255026e 0x18a42c0811b0b5a) (w 0x7c432d843b0cfe 0x46e32786610022 0x83c04b865d0246 0x4c27486590dc6))) (q (q (w 0x185407282dc812f 0x86413a852503aa 0x17ac2e0844d0242 0x193c32d86610cfe) (w 0x4432c86e3023e 0x192c07f412189d2 0x54432a841100ca 0x151c1b78555062a)) (q (w 0x440f882750a9e 0x143429782190876 0x193c37186290b5a 0x1b8c32d811b0cb2) (w 0x3fe33084e90cb2 0x197407f811f0021 0x25e00980970242 0xb840c48301059d)))) (q (q (q (w 0x20743ad870b0722 0x3fe23a817f08c6 0x118407f86bf0839 0x1444441847502fe) (w 0x75a08dc0010022 0x6940aa83d702fe 0x1182090c001034e 0xf5c0ce84c5051e)) (q (w 0x4380882502aa 0xf5c07041218242 0x48420e80e18972 0x48608d80010022) (w 0x14440df80ff03e9 0xf4c1e140ff8002 0x141c284847306aa 0x199c26281e30882))) (q (q (w 0x57c43b80ff03a2 0x44000811b0242 0x1b54350889681ff 0xe8c342411b8972) (w 0x115423484810a16 0x94c30180dd046e 0x17ec13d82170a4a 0x19fc3a285810bbe)) (q (w 0x408d865f0822 0x89431a84d109d2 0x193c10780111106 0x46e32e865b0836) (w 0x63c40e841f0101 0x57c0d381a1108e 0x20600888830236 0x46e33384c503bd)))))) (q (q (q (q (q (w 0x1a1c39483170f39 0x139c0d783630a4a 0x10e421e848f0aa6 0x5341eb84290946) (w 0x197c008800103a2 0x18a42d687450bf6 0x46a090c64f0cb6 0x197c2088121028e)) (q (w 0x44000865b01c2 0x20408f86590dc6 0x4404b80ff0cba 0x4e00986590dc6) (w 0x1162040c4730201 0x25e20887450bbe 0x4e32c81350025 0xf9c32b80e5058d))) (q (q (w 0x1d1429686b50a22 0x96400980010c5a 0x386166864f0cc6 0xf8a07fc3e71135) (w 0x8dc04b41018272 0x180c14580dd0576 0xa7c28f85250a96 0x196c208842b0852)) (q (w 0x404006814d02be 0x13dc2fd85ad07c6 0x14343a286290cf6 0x197432f84d109d2) (w 0x40632780e50022 0x193c07f81d50c9d 0x167208dc1790026 0x204423411f8876)))) (q (q (q (w 0x442040c01102be 0x1b3c09f80870122 0x20433d80a7041a 0x4408f865b02be) (w 0x3fc33080390c0e 0x2a425183e707d2 0x95c31f83d10a16 0x94c07080130c9e)) (q (w 0xe600081790236 0x206008888301f1 0x142c04084750201 0x2a431f84c507a2) (w 0x94c12b82550232 0x38432780010236 0x4c0bc83e70cae 0xba01cc2cd0072))) (q (q (w 0x874421402f8282 0xb14048800a8103 0x30c063805f0412 0x1ec03b80c9004a) (w 0x4206872f00aa 0x1c4148810e810f 0x24606780d500de 0x1bc0d082030199)) (q (w 0x14c08b870b031e 0x244110821d0296 0x21c1fe88230142 0x4c431f812d0022) (w 0x4c0bc81330c6a 0x88406a406f8072 0x1ec02981090296 0xf3c14280290102))))) (q (q (q (q (w 0x1bc1fb83f90796 0x4c4099863f0c6a 0x4b4009801102f2 0x85431d40138072) (w 0x14f40d585308073 0x206134814a80df 0x6143c4408784ca 0x2a63bf81f88123)) (q (w 0xe001853701cd 0x98a061c2d909d9 0x110c21a40e18afa 0x177416d863281f3) (w 0x4060aa81a681ff 0x143c262822709c9 0x11d443284628233 0x52a08dc3eb0306))) (q (q (w 0x52a08fc6d104d6 0x217a090c221043a 0x9ac08d412384d6 0x48609082088237) (w 0x34209bc26b0f25 0x5d43f840d18056 0xee41da8596827b 0x486430812082a3)) (q (w 0xe2a0bac52d0fe1 0x1d1434286db05a2 0x6041274183874e 0x52c43088848313) (w 0x93c0c8810c831b 0x9a40c441a384d2 0x1400380fa8313 0x6c602a810e835f)))) (q (q (q (w 0x43a0d9c02900f5 0x5ac0e841bd8142 0x6fe28784e70aa2 0x706090822110f1) (w 0x141a0e4c1dd09dd 0x72e287835b03ce 0x7361c582b90711 0x74611384bd09c9)) (q (w 0x191a0e9c2e5021d 0x65c23040398072 0x78c0f6849c83ab 0x8243b5811c83af) (w 0x52426082ea83bb 0x1b4407a41df8a1e 0x54c33140f5849a 0x44c1ae80a282a7))) (q (q (w 0x5c38b41e3821a 0xc641b3859683db 0x94c08841ef862e 0x7f625c83d683eb) (w 0x80e31e80db0ca1 0x85e39a866d0c81 0x1cc03b82b10059 0x6660cc885c805b)) (q (w 0x1542019c5130065 0x3b40c442198a26 0x87628b82b28313 0x6da117c3dd04ed) (w 0x88c0df41b78276 0x8de1ef8678837f 0x1c3a11cc3e11061 0x51c0df423b855a))))))) (q (q (q (q (q (q (w 0x7f628981fc837f 0x52a0e6c3e10399 0x554369423d8326 0x7160e2800a847f) (w 0xb2120c05f0ffd 0x632121c1a50322 0x63212ac24f04d6 0x9320c0c2550302)) (q (w 0x9ea0c6c26d038a 0xe9c2cb41c98392 0x25604a875484ab 0xb3a0f3c1e70fb5) (w 0x5740d4425785fe 0x9660c282508353 0x198a12dc27509dd 0x98e31f865d10d2))) (q (q (w 0x18c2137c1330c6d 0x1ea138c1310266 0xaec37f4275804e 0xc940a0840a84ef) (w 0xa1e084807a84fb 0x52a145c2cd0e89 0x1f2a147c1c302f6 0xa3c12642918122)) (q (w 0xa44410828f849e 0x5860b087d68537 0x15143d680490911 0x3e60ac80f8853f) (w 0xa4604884890521 0xa2a151c1890295 0x94c34942b18db6 0x1bea15cc27b0567)))) (q (q (q (w 0x161421d82bd842a 0x9be09a826e8583 0x1712162c2cd0e55 0xb3409242c7859a) (w 0x4a61668128824b 0x49a164c2cd07e1 0xb341c54127859a 0xb4616683888597)) (q (w 0xe32169c2cd07e5 0xb3417c42d5859a 0xb66166867c85af 0x1ca216dc2cd0a81) (w 0xb3439342dd859a 0xbd6166859285cf 0x1a2217cc2cd0cfd 0xb3428642fb859a))) (q (q (w 0xbfe166862885fb 0x18aa180c2cd0c59 0xb343c14305859a 0xc26166867a860f) (w 0x1632185c2cd0855 0xb34342430f859a 0xc4e16686948623 0x1d32097c2cd025d)) (q (w 0xb343bd431b859a 0xc86166887a863f 0x25a155c2cd0555 0xb340c14097859a) (w 0x85e16682168307 0x1d1a193c2cd0709 0xb34311432d859a 0xb3616687ba865f))))) (q (q (q (q (w 0x52c43088130411 0x55440b820a8663 0x5d418043318662 0xcd6158862e82eb) (w 0x18f219fc4bb0e41 0x19443268653027a 0x59600c8164827b 0x222a1a0c2bb0cb9)) (q (w 0xbaa1a2c1250cda 0x3bc4354349898a 0x1400480b68697 0x14943d881c8816f) (w 0xb9403a41c98672 0xce60838105019a 0x9f21aac4f705f9 0x1ea13ec6bd06fa))) (q (q (w 0x1cbc02a810f018e 0x79406280a2818f 0xfc08a811306b2 0x3b4004824f049a) (w 0x504397840c807f 0x31616f82568147 0x182a076c7b104f5 0x17c37a4115862a)) (q (w 0x1a740ff827883cb 0x8240ae81c483ff 0x3c41f642578416 0x6560ca807a84f3) (w 0xd66009879f0295 0x52a170c2e1059d 0x13940f48721031e 0x8a4113814a86b7)))) (q (q (q (w 0x85c1a2865086bb 0x117c16f85f2842f 0xde28a803685bf 0x7021a2c3e90ca9) (w 0x38c20640b38166 0x14c03d80290192 0x1af401480828193 0x2fc41f84328383)) (q (w 0xec4155436f8896 0x198c13585fe8557 0x48c437876486e7 0xdcc331826b023e) (w 0x1a4a08fc79107ce 0x93a091c26b0492 0x47c135812302f6 0x47e0a2814909d2))) (q (q (w 0x752091c34105ad 0x219c00941d582fe 0x1adc3e2841c8683 0x9040cf800b0fc2) (w 0x994134814b0fda 0x67e00981870682 0x906105871d09cd 0x1eaa1a0c76f05f9)) (q (w 0x52a1b9c00b0d6e 0x1dc0138045063a 0x1aaa022c04f00f6 0x1cbc0518843020e) (w 0x1ac066407780aa 0xc1218ec841021a 0x205c0b983758e2a 0x198c013846b01aa)))))) (q (q (q (q (q (w 0xc74132826d0296 0x4c431f8013025a 0xfdc0d8872e84cb 0x197415d8264863b) (w 0x2640d18657033e 0x4b409986350016 0x67e00981310c7e 0x6ca0d8c3cf0361)) (q (w 0x6ce08780e307f2 0x42c01488410199 0x59c06a410b81c6 0x28c0a58071034e) (w 0x40d9810b013a 0xc740cf80130346 0x19c1f3834507d2 0x18d400580990362))) (q (q (w 0x4b4098863f0266 0x43c1fc804480e3 0x13c0998635025a 0x4c098863f0312) (w 0x208c022409d80ce 0x1c40c4809d0142 0x4c431f8013025a 0x1ea022c1330c6a)) (q (w 0x208c0228025025a 0x18fc09986350142 0x42405140718262 0x284411807100aa) (w 0x18d4098863f0002 0x1f7c06640718266 0x94038831d013b 0x19c0998635008a)))) (q (q (q (w 0x116098863f025a 0x19c09683fd0139 0x1adc0998635004a 0x4c098863f008a) (w 0x42e02a807a80e3 0x4b400080710146 0x1adc0998635004a 0x4c098863f008a)) (q (w 0x33400b807480e3 0x22541fc8107033f 0x94033812d00e2 0x11435b81330c6a) (w 0x19e00981310c7e 0x284081882300f5 0x4cc31a802500ce 0x4c09680450d6e))) (q (q (w 0x1962022c1310c7e 0xd02022c045026a 0xea41644067841e 0x40e053830880e3) (w 0x4ce26f81eb0459 0x2e400b882300f1 0x35406980a10132 0x4d6013813b0452)) (q (w 0x103400b810900e9 0x28404c88230172 0x1bc16d40758276 0x3540b381390252) (w 0x9c09d80a700ea 0x208c143840c80df 0x1b2c03780cd0142 0x443248045026a))))) (q (q (q (q (w 0x1be01380010276 0x1bc1fb83fd018d 0x27c040406f8276 0xfdc09d831d0226) (w 0x1cbc02a8001036e 0x1adc012807a80eb 0xff4397805500ea 0x40db80110276)) (q (w 0x208c050809c80eb 0x94000813b081a 0x4141fc819e8103 0x1adc0128081020e) (w 0x20600081b70276 0x1ec02980770295 0x4ec07183f90052 0x208a03bc001036e))) (q (q (w 0x1dc088840d0142 0x4ec03a8081010e 0x1cba03ac0010022 0x1bc04083fd0216) (w 0x40db8075004e 0x2ea037c0110276 0x1adc0bc83ed00ca 0x1d6037801101de)) (q (w 0x165a03bc06d03a5 0xdac1b284a50186 0x158c16482d30372 0x38428f85250746) (w 0x9ec12981d90222 0x1f436685810b82 0xb6c05c853f0a7a 0x29c00b86610252)))) (q (q (q (w 0x354066820f0452 0x3f411a8649008a 0x2a03ec0590022 0x27604c808180be) (w 0x1964013807500fa 0x1f6030813b00de 0x198436580450599 0x1bc32c805506f2)) (q (w 0x1da05dc07d06c6 0x4ec05d807b013a 0x1f40308075004e 0x8c060817080ef) (w 0x2c15782a702ae 0x1f60508099050a 0x8a404ec2cd0cc1 0x11403e80d5041e))) (q (q (w 0x2840fa827a80fb 0xab41bc82850d96 0x17342c5807d05ca 0xc3402780550cee) (w 0x4ec022807900e6 0x1d4013806f0cb2 0x7643e0407d80ee 0x7e40fd800f0062)) (q (w 0x173427b856f0252 0x4441d182d3046e 0x95205dc27b04a6 0xc403f80030a46) (w 0x7e40fd82d3001e 0x159c2e48129024a 0x2ec2c085890a7a 0x1e41b58365061a)))))))) (q (q (q (q (q (q (q (w 0x83c11480a70cc2 0x192402280d5019a 0x196409d80fd046a 0x1d4008802700de) (w 0xe03e836300ee 0x2c14282a70045 0x59c039804f00aa 0x284013813b0182)) (q (w 0x1542c740238132 0x2e400e807302e2 0x9c09d802301a6 0x28403e836300ee) (w 0x1dc03c80030132 0x2102001c0270276 0xc04387df0d6e 0x215c163401d8022))) (q (q (w 0xd34331849f0752 0xce428486610cae 0x4cc0f0822701de 0x32c1b1820f0d56) (w 0xdcc0038025019a 0x1bd40a5809f003a 0x1bc32c80450122 0x4400180870276)) (q (w 0x83c04e40238002 0x334065884506c6 0xbb4029806b0296 0x4ec0228111021a) (w 0xc043806f0cb2 0xe00e80230022 0x1adc0bc806307d9 0x8c008806f01de)))) (q (q (q (w 0x2640308080803b 0xe011801d0006 0x207200ec1e91099 0x11a4235866304d6) (w 0x198c417814a8047 0x8e234846b0046 0x6e181801b0525 0x5cc22a85e10609)) (q (w 0x8c20781c30496 0x51c3f584190cba 0x1f340d0404f8022 0x7421683050bc2) (w 0x106432e8023009e 0x440a387eb081e 0xef4052401d8002 0x1cb413184ef0422))) (q (q (w 0xbf417c858b0c2e 0x8c135863f0cc6 0x121c022814b010e 0x8e32e825309a2) (w 0x178422a81730fd9 0x69a027c46b060a 0x198c36e82a90036 0x56407c840f009e)) (q (w 0x1974011844305e2 0x212a011c0010a22 0x1064075818703aa 0x7400886490046) (w 0x1563ea833e8047 0x13c33184b905d5 0xbcc178865d081e 0x13e01181450002))))) (q (q (q (q (w 0xa3c2ff817b08ed 0x74011804f0296 0x94c2f6401d8022 0x7417e858b008a) (w 0x18fc0b082908047 0x4402286cb0e5a 0xbf42c58023003a 0x20d40a540238cc6)) (q (w 0xae40ef817b00ca 0xbf417b858b04a6 0x11436c86590a22 0x1b2c01180110002) (w 0x2143bb404f803a 0x2c17d87e30116 0x52c0b084a3004e 0x5ec0c281df05d6))) (q (q (w 0x2a030c0010a22 0x125c126827902c2 0x6140ac83e706de 0x77c0a580010a22) (w 0x1982031c17b05d6 0x7ea030c69300c2 0x94c1a0406b8fea 0x44022806100df)) (q (w 0x18600e86cb0046 0x14f42b3806b0251 0x35c184406b808a 0x6140b0800b0fc6) (w 0x160413d82b904a6 0x1b2c324804500d6 0x1ce0568011003a 0x9ec15c825300c5)))) (q (q (q (w 0x1444022858100c7 0x11403140758002 0xc1a031c0010a22 0x2bc1dc8151051a) (w 0x4ec035863f0162 0x8bc30583430b4a 0x18c2c485c90c36 0xf9c32c831500ea)) (q (w 0x108433086550a22 0xfb2031c001008a 0x18428880630282 0x43248073009e) (w 0x7436580230022 0x24c1cc8336803b 0x75c12684a106a2 0x65c43340238386))) (q (q (w 0x13c3f6814a809f 0x144401181870dae 0x4008801d0832 0x161417182bc803b) (w 0x1984365843b0572 0x1140c3884b071e 0x7432d80110c92 0xb743df8310809f)) (q (w 0xbf42c5873b0392 0xbe430b83050a56 0x13bc0b982b280c3 0x165415d84a308ae) (w 0x19641a283e70cae 0x114268805500c2 0x11ac00884870002 0xbe430b83050bc2)))))) (q (q (q (q (q (w 0x91414d863e80ab 0x114c15c872d0492 0xbf42c580550d96 0x196c3318011008a) (w 0x8c0a2804f0cba 0x68202ac01d0022 0xbac122881703fa 0x1860a284b90daa)) (q (w 0x135c12984a305d5 0xbfc2c5867104f6 0x1984365843b05fa 0x514027805500c2) (w 0x7432d8001008a 0x5940d0404f8022 0x52c0bd8055834a 0x740088023009e))) (q (q (w 0x195c1d883208047 0x94c1a380d710fa 0xc12027c1870d26 0x18fa030c4290d16) (w 0x125c1a3804f0d6e 0x18421d866107ae 0x534207865b0002 0x13e20d81870342)) (q (w 0x1b2c33082c10571 0x114027866303fa 0x59c0a6865b0c92 0x61c02a81a102ae) (w 0x7400880230836 0x13e0f782d28047 0xae2030c27d005d 0x45432c4063830e)))) (q (q (q (w 0x1ae022836306fe 0x432f80230a21 0x1394399814a8047 0x4425841d0f8e) (w 0x118421684e680e7 0x73c0cb81a100aa 0x61c0398149028a 0x1b2c10780110002)) (q (w 0x15632482130c6a 0x11ac27284a304b5 0x83c00080550cba 0x198c17c86170d96) (w 0xe7a02ac023090e 0x18fc1d183eb0586 0x1c419382c90cae 0xde403586590caa))) (q (q (w 0x198c02a836306fe 0x18d436580450022 0xbe42e086490426 0x195c0ac860480ab) (w 0x69c37a83ab0296 0x1e7c00180650c7e 0xb2430583a3061a 0xde403586590caa)) (q (w 0x44022836306fe 0x1ae000879a80cb 0x1f1c32d40738cae 0x9ac23883590616) (w 0x11a4292850b0bce 0x4ac152829d0e82 0x1cc32a83150c16 0xe8c1da83ab0772))))) (q (q (q (q (w 0x85400080450022 0x19427485eb0422 0x8c17c85c100aa 0x1b2c32482130c6a) (w 0x195c06d82c480e7 0xc5c095833d00d6 0xb4c16486550632 0x11432c80730c36)) (q (w 0x170432482150426 0xda035c63f05f2 0x46427284c30382 0x1ac01bc14100c2) (w 0x154032820f0002 0x84c31a82f90b82 0x18d400186cb0c92 0x14a202ac6490426))) (q (q (w 0x9ec07082ff03b2 0x11407e82f90b02 0x1642035c4e9046a 0xb4c16883190652) (w 0xa2c36d83ab0306 0x25c0b0865a80e7 0x2c09380d9006a 0xd606b804501e2)) (q (w 0xaec42c848b05a9 0x1cc32c8061068a 0x5cc05680350cae 0x93412580d70092) (w 0x14b40fb81fb0356 0xc0435785e10db6 0x147c17f83050516 0x94c12e865d0a9e)))) (q (q (q (w 0x16042e0827b00c6 0x1ac31f8001008a 0x44324802300aa 0xc056402385f2) (w 0x1cb42b7863f03f6 0x198c17c858105fa 0x192402280550046 0xec4034802e8047)) (q (w 0x198c131802f8746 0x18fc000837f006e 0x198c1dd8262806b 0x104406e40378c7e) (w 0x8643e3865f0cb6 0x9ac13380650296 0xd432c803709d2 0x149431a86030006))) (q (q (w 0x84c10a821103e6 0x94c13d820f0d96 0x432480450022 0x17042c0844d0046) (w 0x12617f82310c2e 0x10dc0d3801b0a21 0x4208865b0d5a 0x6e226841f0cbe)) (q (w 0x142c1d1848105a5 0x73c0b9845508d2 0xc142f08001008a 0x5241a440558022) (w 0x53400d805480d7 0x4226806b0046 0xcdc1ca828e8037 0x126c3da8229102a))))))) (q (q (q (q (q (q (w 0x86401984b90836 0x1134032801b003a 0xc5c188401b8022 0x153c292859102a2) (w 0x9ec1b2836b04ba 0x11433086cb059a 0x13e027830e803b 0x15618c836d0c15)) (q (w 0x974292804f02a2 0x6c31a821304f6 0x16043248045003a 0xbd200dc0490b82) (w 0x7607081d9015a 0xc31a821304f6 0x1924022801b0c7e 0x13a42c08011046a))) (q (q (w 0x13c02a81c88037 0xc31a821301da 0x6c331803708d6 0x16042268649008a) (w 0x39a00dc6170b82 0x3c03f80df0062 0x2b409481f90612 0x1cb412f854f0a72)) (q (w 0x11431a821304f6 0x8c00882350c92 0xbf42b783010a5a 0x98c000802e801f) (w 0x3c33180030c7e 0x196430b8581089a 0xd2007c6630036 0x1b2c10986350006)))) (q (q (q (w 0x195a017c649041e 0x18fc1f387f50fe2 0x4022800300c2 0x2a409740038046) (w 0x18d40088649015a 0x9ec001801d0006 0x196400784e9005e 0x14b42b780490036)) (q (w 0x1924022830105fa 0x16042268011046a 0x1972001c2f90c2e 0x8c0a680030da6) (w 0xaec1ba40038022 0xe540498336801f 0xadc16b4011869e 0x761dd83108037))) (q (q (w 0x191a011c1310b95 0x22c3db402f8262 0xd605a811c8063 0x31201bc7ed0839) (w 0x81434e4049808e 0x80443a81c4809f 0x1862f882de80ab 0xb2027c04f00a9)) (q (w 0xa02016c00500a2 0xcc434e81ff02be 0x13c0dd81c7030a 0x15618a865480a3) (w 0x1bd2032c15b0f29 0x1aac0a5407380b2 0x13c105407582ce 0x8400f8716809f))))) (q (q (q (q (w 0x8600c81ec803f 0x1eb438c818f00e9 0x1d60e38209041a 0x554027c04f040d) (w 0x1ae289806a80ef 0x90a016c1450059 0x4ec064407d828a 0x9ac133814a80ff)) (q (w 0x24607982588103 0x1c1a04bc1230cad 0x17ca04cc7e10e02 0xf408b409d88fa) (w 0x49a01ec0fb01ee 0x80c093407380e6 0x10c07d409f863e 0x29602c81008087))) (q (q (w 0xce01981970eb5 0x442054c355042d 0x8f4233403d807a 0xb8422f40af88be) (w 0x2c6202804d809a 0x2c4287804d0819 0x10643ab80ae809b 0x2d615081da8163)) (q (w 0x142a05cc26d04e1 0x205c03d82470332 0x33406583f707fa 0x9c074808b010a) (w 0x8e2042c0090a2a 0xc407a408b8562 0x8c34f813c8063 0x22c32240238262)))) (q (q (q (w 0x93c31e40238046 0x8c06b80db01ca 0x6540c8834508c6 0xec17080570332) (w 0xf441d183e707d2 0x1641fd83f9079a 0x11e02382e08047 0xfec1fc802300f5)) (q (w 0x83c17c858100d2 0x8e1fd83f900f2 0x5c005803b00f5 0x34c041809b00f2) (w 0xf241e8802301aa 0x8e1fb83fb07f2 0x8e01180290d79 0x2a2014c11f0295))) (q (q (w 0xf9c1e8802304e2 0x13dc039403b8052 0x2ac14c81cd0b7a 0x197c31a86bd01b6) (w 0x18fc32a80130296 0x8c13883a307d2 0xf9c32b803b07a2 0xc2406d863e8077)) (q (w 0x1a41e8802304e2 0x9140c384ca80af 0x8340d0809f0446 0x4040aa80590416) (w 0x15c05380ad028a 0x9c428a83010a5a 0xec1f383d10046 0xa601480128077)))))) (q (q (q (q (q (w 0x1c5a02bc4b90e41 0x22640ad8337011e 0x9c403782ea80e7 0x8c07f814507a2) (w 0x4c2ca841b00e6 0xa402b83e70792 0x1e628a83f70076 0x1ee0e380310d19)) (q (w 0x4c03c85010006 0xec01483d107ce 0x1e411f802880f3 0x116c40b80948107) (w 0x165424f8507066e 0xec1e483e70a2a 0xf44041827300f2 0xad2041c029028a))) (q (q (w 0x5b40b787df052e 0x1af40aa8207041a 0x20c27e804d0832 0xec1fd83e707d2) (w 0xfe4014807907ee 0xd54052809e809b 0x9c41f3804d038e 0xa401d83d10046)) (q (w 0x9c41f380a8809b 0x13401180ad07a2 0x140c02384628107 0x35c3ec8707030e) (w 0x3fc2c48062808f 0x14b4023812480c7 0x134056808300c6 0xec014805700f2)))) (q (q (q (w 0xfdc1f383e90a2a 0x8e1e8802304e2 0x6ec014c1870495 0xee01182670006) (w 0x72c01882090005 0x77c23d806b00ba 0xf441e683e70a2a 0xec01182670292)) (q (w 0x208c05140238026 0xee11180028063 0xec00980770005 0x4c011879f0296) (w 0x61c01b80988077 0xfa41f380130296 0x79c1338028806f 0x4c28a8023006e))) (q (q (w 0x195c007865c8053 0x132c234873302e6 0x40a007c50b0a12 0x11431f868d01b6) (w 0x99c0a586570006 0x8c009800f04da 0xec1a280290a2a 0x9d41c3403787ce)) (q (w 0x11ec13f828305de 0x52c1fe83ff0e36 0x8c009800f04ce 0xec1a280290a2a) (w 0x53c16c404787ce 0x29c19880ac809b 0x4b40a0804d00af 0x15c01380cc80bb))))) (q (q (q (q (w 0x8843c34057814e 0x9c06680d5011a 0x18c05c804c80c7 0xc8c306835f00ae) (w 0x11c02e840d1046 0x99c0a58037048a 0xd141f38013001e 0x1454011803b0052)) (q (w 0x7e00f8292801f 0x56c3ca816f0869 0x19c0aa82068053 0x2141284037838e) (w 0xba4005860f033a 0x3fc0a081ad1042 0x94c007803b04f6 0x99c0a5816904da))) (q (q (w 0xdc00140478026 0x3c12982670296 0xc4c32140378026 0x2cc01c404d8c8e) (w 0xbc005804d05f6 0xd8c0d688210262 0x4b41388823081a 0x52c136803b006e)) (q (w 0x128c141801304ce 0xbe01185150a0a 0x165420d80730005 0xa0c017847309fe) (w 0xf9c133814b001e 0x8fc001402f8026 0x52c017847b006f 0x9c201cc01304ce)))) (q (q (q (w 0x1cbc068404d8062 0x23c044809501fe 0x11c0b84057841e 0x83c142802b03ba) (w 0x52c17e858b04f6 0x1da4026825304ce 0x9b4017800f0072 0xae28a80230026)) (q (w 0x1114015806501fd 0x2c02b84a10836 0x9ec10782850c1e 0x99c0a582fd0b16) (w 0x1da402682530076 0x9b4017800f0072 0xae28a80230026 0x3fc05b81c70d19))) (q (q (w 0x162c13d802b0062 0xec133814b05fa 0xe43b4804d04a6 0x4c136802f001e) (w 0x3fa015c5150046 0x83c015886d0062 0x13417e858b04f6 0x8c01c802f0ed2)) (q (w 0x94c009826d0a2a 0x52c01b803b001e 0xa7a015c01304ce 0x71c346807b0fbe) (w 0x1424260814b0006 0x8c1f3800f0056 0x4c08f80130a2a 0x8e135869e801f))))))))) (q (q (q (q (q (q (q (w 0xb32015c4510241 0x23c03a402f8436 0x71c39182950126 0xd0429d80b48063) (w 0xeec180832d003a 0xe60af87a2803b 0x195a01dc41104ed 0x195432e8663066a)) (q (w 0x3c1f383e90c7e 0xc0e38320808f 0x98406d83b10026 0x198c31f83e70cae) (w 0x20434f404d801e 0x12ec41140578296 0x143c058871300bb 0x12c0de4063864a))) (q (q (w 0xc8c16780411046 0x284385803c8083 0x1c840a580470312 0xfe428784bb03a2) (w 0x241f3840107fa 0x874263814a8013 0x5f4377835d004e 0x17c4118401034a)) (q (w 0x69c02c8096804f 0x1240578096807b 0x11e18683e700b2 0xa025c2250005) (w 0x9401387f703ba 0x13341af80cf01aa 0x12c10e8401001e 0x131c411402587fa)))) (q (q (q (w 0x96025821d004a 0x9e012805d0439 0x9a4021800901f5 0xd8408781170666) (w 0x18c41184bb0142 0x52c026804100a6 0x940e880270452 0xfe41f383e90a1e)) (q (w 0x8ac004c3fd0802 0x961fe850f0e42 0xff4287835b0d7d 0x10c01680fa804f) (w 0xf9c01387e70226 0x1c4c004840107f2 0x14c1fe850f064a 0xd4c08b4027809a))) (q (q (w 0x14c01382691132 0x1c840a58025009a 0x10041fc850f0976 0xf2012c82307fa) (w 0xb2013c3010b52 0x11a016c8490092 0x1c2c0a283450b52 0x1f201ec41f0602)) (q (w 0x4a020c4011002 0x104036819b02f6 0xc8c23c81450456 0x24012800f007a) (w 0x10740bf86be807b 0x8ac01e802d015e 0x10041f383e9028a 0xa4a004c0250012))))) (q (q (q (q (w 0xfa420e843502c2 0xb404e8026805b 0x240a5816f02ce 0x9411d8323068a) (w 0x3c1f383e90a1e 0x87c0014009861a 0x57c3af40098012 0x242738871009e)) (q (w 0x4c001850f07fa 0x4c01880028013 0x2bc0a7801a804b 0x1840a481450326) (w 0x3c1f383e905be 0x115a00dc345061a 0x20b4235805b02ee 0x1f4400d865d0576))) (q (q (w 0xc042ef85810b52 0x198411a828b05f2 0x4c02286630cae 0x24186800f07ce) (w 0x11bc18d401b868a 0xa243bc4027875e 0x17ac21d873f090a 0xb617f85ad05f2)) (q (w 0x123c0a1832b0369 0x106432f8857091a 0x7c43e8802d0cb6 0xc3318661046a) (w 0x16041188013008a 0x103c03482f905fe 0xd1400d88230676 0xb6007830d0012)))) (q (q (q (w 0x7c014883b0dc1 0x2419280130006 0xb420d841f07d2 0x121c20f40098036) (w 0x7e0e3865e8037 0x197a014c4870839 0x1e9432f402d8e2e 0x10624386ce807b)) (q (w 0x197a021c86d0cbd 0x1ebc32f40478a8a 0x12e10c865e8093 0x197a02dc29f0cbd) (w 0xaac32f405d8e32 0x86010865e80bf 0x197a019c0330cbd 0x13432f40318062))) (q (q (w 0x96012865e809b 0x69c0c3801b017d 0x4e4094401b8342 0x2204021406189ee) (w 0x10e02382690d6e 0x10d2012c41b0049 0x143c111815b0482 0x941f480030886)) (q (w 0x9401b8012804b 0xde043805a804b 0x88c3d3816b009d 0x10e021805c808f) (w 0x4a027c6b70025 0x143c028405d810e 0x4fc0ca81e280a3 0x143c03f405380a6)))))) (q (q (q (q (q (w 0x8340f082330012 0x1040a2804d0f92 0x18e00380170032 0x24031822500a5) (w 0x78400a83e7035e 0x10402687c9041a 0x1e00380170032 0x78400388210295)) (q (w 0x6400b87c9041a 0xfa400d40079002 0xb2004c163000e 0x2400381630fbe) (w 0x198c01d865c8013 0x196c1a280158cae 0x106c01883050bc2 0x1c00783e70012))) (q (q (w 0x149c0148020802f 0x240ae80170fc2 0x141f383e9000e 0x1e130801c800b) (w 0xcac2cb82bf0a45 0xb140c182cb001a 0x16ec06d81750612 0x11c0df40098602)) (q (w 0xd5c272400d8a1e 0x143c0018013043e 0x6602a8310802f 0x15c35580110091) (w 0x7602881c48023 0x18fa010c17b0695 0x35c0778007800e 0x46a016c01f0f22)))) (q (q (q (w 0xee0098137009e 0xc02782a30319 0xeac00440418026 0xec32e80410c7e) (w 0xd9c1b683ed0352 0x5c0a586570006 0x198c1b1883d0c6a 0x35c02780068013)) (q (w 0xc009801d0f22 0x6a402a400789d2 0x52c0048683000e 0xd8c41e80170006) (w 0x3cc0c040078cae 0x52c01186628013 0xc0098047002e 0x8e2878363107a))) (q (q (w 0x13a400c802102a5 0x52c00383eb0046 0xc0098017008e 0x196441e83630a1e) (w 0x44025400784de 0x11c01e814b0066 0x4628780030026 0x14fc13d80bd0249)) (q (w 0x18fc130805f0b06 0x1141f681a9006e 0xf40a5879101ae 0xc00f850f008e) (w 0x20f400886630026 0xb431a865706c6 0x11c0a580110cc6 0x1140018013007a))))) (q (q (q (q (w 0x1c41e83630a1e 0x35c02c8818800f 0x1962008c30905b2 0x9c2cb4007800e) (w 0xda442a87d10a4a 0x18d432b866306e2 0xbe42c0800f0cc2 0xd0200cc00707ce)) (q (w 0x18fc1308011017a 0x740a58791009e 0x18d400b8663008e 0x3c1b1850f0026) (w 0xc00380050032 0x86c0374017808a 0x4c002804d00b6 0x1c00b80030cc2))) (q (q (w 0x1401b804c8033 0x6401280030026 0x18d400b800707ce 0xbc3304007808a) (w 0x5e1378659000e 0x6600782e70cc5 0x64026806f00b5 0x198400980050436)) (q (w 0x11400b80070006 0xfc00640178c6a 0x360c6826d0082 0x661f5832f0ca9) (w 0x1e7c31f804f0019 0xb740d483a30756 0x5c003865707da 0x3c32c80130006)))) (q (q (q (w 0x1c00786590032 0x18fc080805c801b 0x35c06d8059049a 0x4c001830905b2) (w 0x1e44027863e8033 0x82410788830e5a 0x1400e8019014e 0x5c00380710cb2)) (q (w 0x172433180130006 0x5e17c85810602 0xf9c32a832f0cb1 0x3400b865707d6) (w 0x15ca003c045000e 0x57c03080a70072 0x3600180130352 0xc009815f0035))) (q (q (w 0xaa006c2fd001a 0xc0038013006a 0x18200cc6e7002f 0xac04880a7040a) (w 0x5e0098007002e 0x54c107800904ad 0x441a582b9014e 0x186c00b814502f6)) (q (w 0x160417e80130caa 0x261f682f90b82 0x83c37481e50015 0x1c00c817b0572) (w 0x6a400982f90b02 0x11400186590012 0x3c26a80128013 0x2e004800d0052))))))) (q (q (w 0x196c14585df0029 0xf9c1a2800f001a 0x2e022800b0012 0x7c43b8221006d) (w 0x240058007000a 0x2402680130006 0x8840ee400d8016 0x10c20d818b006e)) (q (w 0x1c0028031003e 0xc00483e70016 0x4c0058009009a 0x8511001a) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  intro h24 h32 h43 h55 h56 h59 h61 h79 h95 h107 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R (R (R Z3907 u8 8) u43 43) u107 107)
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s2421709 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1370,Z2470,Z3848⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),(R u56 (R u24 Z2875 24) 56),(R u1 Z426 1)⟩,⟨Z695,Z1999,Z3222,Z695⟩,⟨Z1057,Z2269,Z3614,Z1057⟩⟩,⟨⟨(R u65 Z130 65),Z1428,Z2594,Z3879⟩,⟨Z498,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z498⟩,⟨(R u15 Z737 15),(R u72 Z2046 72),Z3325,(R u15 Z737 15)⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R Z2327 u125 125),Z3661,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),Z2681,Z3951⟩,⟨Z594,(R Z1877 u33 33),Z2998,Z594⟩,⟨(R u72 Z821 72),(R u34 Z2125 34),Z3463,(R u72 Z821 72)⟩,⟨Z1267,Z2359,Z3758,Z1267⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),(R (R Z4122 u43 43) u107 107)⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),(R Z3118 u123 123),(R u15 Z632 15)⟩,⟨(R u87 Z962 87),Z2166,Z3525,(R u87 Z962 87)⟩,⟨(R u82 Z1316 82),(R u63 Z2396 63),Z3806,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),Z2485,Z3859⟩,⟨(R u65 Z441 65),Z1752,Z2921,(R u65 Z441 65)⟩,⟨Z715,(R Z2009 u119 119),(R Z3226 u125 125),Z715⟩,⟨(R u87 Z1065 87),(R Z2299 u61 61),Z3618,(R u87 Z1065 87)⟩⟩,⟨⟨(R u72 Z185 72),Z1440,(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨(R u15 Z513 15),(R u98 Z1827 98),Z2969,(R u15 Z513 15)⟩,⟨(R (R u15 Z749 15) u31 31),Z2070,Z3333,(R (R u15 Z749 15) u31 31)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2332,Z3686,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1490,(R (R Z2696 u114 114) u120 120),(R (R Z4039 u43 43) u107 107)⟩,⟨Z611,Z1892,(R Z3013 u114 114),Z611⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z3489,(R u82 Z910 82)⟩,⟨Z1277,Z2367,Z3762,Z1277⟩⟩,⟨⟨(R u87 Z345 87),Z1534,Z2753,(R u87 Z345 87)⟩,⟨Z650,(R u98 Z1944 98),Z3177,Z650⟩,⟨(R u82 Z999 82),Z2239,Z3574,(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),(R u127 Z2416 127),Z3823,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1395 32),Z2499,Z3864⟩,⟨(R u65 Z449 65),Z1791,(R (R Z2935 u59 59) u61 61),(R u65 Z449 65)⟩,⟨Z720,Z2016,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),Z720⟩,⟨(R u82 Z1108 82),Z2304,Z3633,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1445 u96 96),(R (R Z2641 u119 119) u123 123),Z3918⟩,⟨(R u15 Z529 15),(R u98 Z1838 98),Z2978,(R u15 Z529 15)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2096,Z3341,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1247,Z2339,Z3706,Z1247⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z1499 u95 95) u125 125),Z2719,Z4055⟩,⟨Z615,(R u34 Z1906 34),Z3071,Z615⟩,⟨(R (R (R Z938 u17 17) u20 20) u23 23),(R u98 Z2151 98),Z3496,(R (R (R Z938 u17 17) u20 20) u23 23)⟩,⟨(R Z1286 u81 81),Z2371,Z3784,(R Z1286 u81 81)⟩⟩,⟨⟨(R u72 Z392 72),Z1546,(R (R Z2778 u22 22) u50 50),(R u72 Z392 72)⟩,⟨Z663,Z1960,(R (R Z3200 u61 61) u64 64),Z663⟩,⟨(R Z1021 u88 88),Z2243,Z3589,(R Z1021 u88 88)⟩,⟨Z1341,(R Z2458 u64 64),Z3829,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u32 Z1407 32),Z2525,Z3874⟩,⟨Z486,Z1799,Z2948,Z486⟩,⟨(R u15 Z725 15),(R u56 Z2028 56),(R (R Z3316 u96 96) u120 120),(R u15 Z725 15)⟩,⟨(R u82 Z1121 82),Z2315,Z3642,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1453,Z2647,Z3938⟩,⟨(R (R Z564 u79 79) u107 107),Z1854,Z2992,(R (R Z564 u79 79) u107 107)⟩,⟨(R u32 Z796 32),(R (R Z2114 u97 97) u107 107),Z3447,(R u32 Z796 32)⟩,⟨(R Z1260 u17 17),Z2344,Z3735,(R Z1260 u17 17)⟩⟩,⟨⟨Z300,(R u32 Z1504 32),(R (R Z2726 u55 55) u61 61),(R (R Z4115 u43 43) u107 107)⟩,⟨(R u15 Z621 15),(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),(R u15 Z621 15)⟩,⟨(R u87 Z950 87),(R u98 Z2158 98),Z3506,(R u87 Z950 87)⟩,⟨(R u18 Z1293 18),Z2382,Z3791,(R u18 Z1293 18)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R u32 (R u24 Z1623 24) 32),(R (R Z2800 u114 114) u120 120),(R (R u72 Z404 72) u88 88)⟩,⟨(R Z668 u79 79),(R Z1982 u55 55),Z3216,(R Z668 u79 79)⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z2265,Z3595,(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2463,Z3833,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1375,Z2482,Z3849⟩,⟨(R u65 Z434 65),(R u98 Z1739 98),(R u56 (R u24 Z2878 24) 56),(R u65 Z434 65)⟩,⟨Z702,Z2002,Z3223,Z702⟩,⟨Z1058,(R Z2270 u107 107),Z3615,Z1058⟩⟩,⟨⟨Z139,Z1429,Z2597,Z3880⟩,⟨(R Z509 u66 66),(R u34 Z1812 34),Z2965,(R Z509 u66 66)⟩,⟨(R (R u15 Z745 15) u31 31),(R u72 Z2052 72),Z3327,(R (R u15 Z745 15) u31 31)⟩,⟨(R (R (R u87 Z1178 87) u88 88) u119 119),Z2329,Z3670,(R (R (R u87 Z1178 87) u88 88) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1473 u31 31) u61 61),Z2682,Z3955⟩,⟨Z600,Z1880,Z3003,Z600⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R u34 Z2128 34),Z3465,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,⟨Z1268,Z2361,Z3759,Z1268⟩⟩,⟨⟨(R u72 Z333 72),(R Z1525 u22 22),(R (R Z2750 u119 119) u125 125),(R (R Z4123 u43 43) u107 107)⟩,⟨(R u15 Z633 15),(R u98 Z1937 98),(R Z3119 u123 123),(R u15 Z633 15)⟩,⟨Z963,Z2223,Z3553,Z963⟩,⟨(R u82 Z1319 82),(R u63 (R u15 Z2398 15) 63),Z3809,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1392 u95 95) u123 123),Z2486,Z3860⟩,⟨(R u65 Z443 65),(R (R Z1768 u33 33) u43 43),Z2932,(R u65 Z443 65)⟩,⟨Z717,(R Z2010 u119 119),(R Z3227 u125 125),Z717⟩,⟨Z1069,(R Z2300 u61 61),Z3619,Z1069⟩⟩,⟨⟨Z187,(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨(R u15 Z517 15),(R u98 Z1828 98),Z2971,(R u15 Z517 15)⟩,⟨(R (R u15 Z750 15) u31 31),Z2083,Z3335,(R (R u15 Z750 15) u31 31)⟩,⟨Z1235,Z2333,Z3688,Z1235⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),(R (R Z2699 u114 114) u120 120),Z4048⟩,⟨Z612,Z1893,(R Z3015 u114 114),Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2137 34),Z3491,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1280,Z2368,Z3763,Z1280⟩⟩,⟨⟨(R u72 Z380 72),Z1535,(R u56 Z2755 56),(R u72 Z380 72)⟩,⟨Z651,(R u98 Z1948 98),Z3194,Z651⟩,⟨(R u82 Z1000 82),Z2240,Z3575,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u127 Z2422 127),Z3826,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1400 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3866⟩,⟨(R u65 Z450 65),(R (R Z1794 u97 97) u107 107),(R (R Z2938 u59 59) u61 61),(R u65 Z450 65)⟩,⟨Z721,(R u56 Z2017 56),(R u127 Z3291 127),Z721⟩,⟨(R u82 Z1109 82),Z2307,Z3635,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1446 u96 96),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z541,(R u98 Z1839 98),(R Z2989 u50 50),Z541⟩,⟨(R u32 (R u15 Z783 15) 32),Z2100,Z3412,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1248,Z2341,Z3726,Z1248⟩⟩,⟨⟨(R u72 Z287 72),Z1500,(R (R Z2721 u55 55) u61 61),Z4060⟩,⟨Z616,(R u34 Z1910 34),Z3087,Z616⟩,⟨(R (R (R Z940 u17 17) u20 20) u23 23),(R u98 Z2152 98),Z3498,(R (R (R Z940 u17 17) u20 20) u23 23)⟩,⟨(R Z1287 u81 81),Z2374,Z3786,(R Z1287 u81 81)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z1547 u96 96),Z2787,(R (R u72 Z400 72) u88 88)⟩,⟨Z664,Z1963,(R (R Z3201 u61 61) u64 64),Z664⟩,⟨Z1023,(R Z2245 u43 43),Z3591,Z1023⟩,⟨Z1343,(R Z2459 u64 64),Z3830,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 Z1413 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3875⟩,⟨Z488,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z488⟩,⟨(R u15 Z728 15),Z2039,Z3317,(R u15 Z728 15)⟩,⟨(R Z1126 u88 88),(R Z2323 u125 125),Z3644,(R Z1126 u88 88)⟩⟩,⟨⟨(R u65 Z221 65),Z1464,(R u56 Z2652 56),Z3944⟩,⟨Z565,Z1866,Z2994,Z565⟩,⟨(R u72 Z814 72),Z2117,Z3456,(R u72 Z814 72)⟩,⟨Z1262,Z2345,Z3739,Z1262⟩⟩,⟨⟨(R u15 Z315 15),Z1507,Z2733,(R (R Z4118 u43 43) u107 107)⟩,⟨(R u15 Z622 15),(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),(R u15 Z622 15)⟩,⟨Z952,(R u98 Z2160 98),Z3517,Z952⟩,⟨(R u18 Z1302 18),(R u63 Z2385 63),Z3792,(R u18 Z1302 18)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2802 u114 114) u120 120),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z670 u79 79),(R Z1983 u55 55),Z3218,(R Z670 u79 79)⟩,⟨(R u87 Z1051 87),Z2266,Z3596,(R u87 Z1051 87)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2465,Z3835,(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,Z2483,Z3854⟩,⟨(R u65 Z437 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z437 65)⟩,⟨Z704,(R Z2005 u119 119),(R Z3224 u125 125),Z704⟩,⟨(R u87 Z1063 87),(R Z2271 u107 107),Z3616,(R u87 Z1063 87)⟩⟩,⟨⟨(R u72 Z172 72),Z1430,Z2598,Z3881⟩,⟨(R Z510 u66 66),(R u34 Z1813 34),Z2966,(R Z510 u66 66)⟩,⟨(R (R u15 Z747 15) u31 31),(R u72 Z2055 72),Z3328,(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2330,Z3680,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1478,Z2683,Z3956⟩,⟨Z604,Z1881,Z3004,Z604⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3467,(R u82 Z906 82)⟩,⟨Z1273,Z2363,Z3760,Z1273⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z1532,(R Z2751 u125 125),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u15 Z634 15),(R u98 Z1942 98),(R Z3120 u123 123),(R u15 Z634 15)⟩,⟨(R Z967 u81 81),Z2235,Z3559,(R Z967 u81 81)⟩,⟨(R u82 Z1322 82),(R u63 (R u15 Z2402 15) 63),Z3813,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1393 u95 95) u123 123),Z2487,Z3861⟩,⟨(R u65 Z446 65),(R (R Z1770 u33 33) u43 43),(R (R Z2933 u59 59) u61 61),(R u65 Z446 65)⟩,⟨Z718,Z2011,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z718⟩,⟨(R Z1074 u81 81),(R Z2302 u61 61),Z3620,(R Z1074 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1442 u96 96),Z2624,Z3885⟩,⟨(R u15 Z518 15),(R u98 Z1836 98),Z2972,(R u15 Z518 15)⟩,⟨Z777,(R (R Z2086 u33 33) u43 43),Z3337,Z777⟩,⟨Z1236,Z2335,Z3697,Z1236⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z2700,Z4053⟩,⟨Z613,Z1894,(R Z3016 u114 114),Z613⟩,⟨Z917,(R u98 Z2145 98),Z3493,Z917⟩,⟨(R Z1282 u81 81),Z2369,Z3764,(R Z1282 u81 81)⟩⟩,⟨⟨(R u72 Z383 72),Z1536,(R u56 Z2756 56),(R u72 Z383 72)⟩,⟨Z652,(R u98 Z1949 98),(R (R Z3198 u61 61) u64 64),Z652⟩,⟨(R u82 Z1010 82),Z2241,Z3578,(R u82 Z1010 82)⟩,⟨(R u82 Z1332 82),(R (R Z2430 u79 79) u107 107),Z3827,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1401 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3868⟩,⟨(R u65 Z452 65),(R (R Z1796 u97 97) u107 107),Z2946,(R u65 Z452 65)⟩,⟨Z722,(R u56 Z2019 56),(R u127 Z3293 127),Z722⟩,⟨(R u82 Z1119 82),Z2309,Z3639,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R (R Z2645 u119 119) u123 123),(R (R Z3929 u43 43) u107 107)⟩,⟨Z546,Z1850,(R Z2990 u50 50),Z546⟩,⟨(R u32 (R u15 Z787 15) 32),Z2109,Z3434,(R u32 (R u15 Z787 15) 32)⟩,⟨(R Z1256 u17 17),Z2342,Z3732,(R Z1256 u17 17)⟩⟩,⟨⟨(R u72 Z288 72),(R u32 Z1501 32),(R (R Z2722 u55 55) u61 61),(R (R Z4103 u43 43) u107 107)⟩,⟨Z617,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z617⟩,⟨(R u87 Z948 87),(R u98 Z2154 98),Z3500,(R u87 Z948 87)⟩,⟨Z1288,Z2375,Z3787,Z1288⟩⟩,⟨⟨(R u72 Z401 72),(R u32 (R u24 Z1617 24) 32),Z2788,(R u72 Z401 72)⟩,⟨(R Z666 u79 79),(R Z1979 u55 55),Z3214,(R Z666 u79 79)⟩,⟨Z1043,(R Z2247 u43 43),Z3593,Z1043⟩,⟨Z1344,(R Z2460 u64 64),Z3831,Z1344⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1423,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3876⟩,⟨Z491,(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z491⟩,⟨(R u15 Z729 15),(R u72 Z2041 72),Z3318,(R u15 Z729 15)⟩,⟨(R u87 Z1167 87),(R Z2325 u125 125),Z3649,(R u87 Z1167 87)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1469 u31 31) u61 61),(R u56 Z2653 56),Z3945⟩,⟨Z575,Z1867,Z2995,Z575⟩,⟨Z816,(R u34 Z2119 34),Z3460,Z816⟩,⟨Z1264,Z2348,Z3741,Z1264⟩⟩,⟨⟨(R u15 Z318 15),(R u32 Z1512 32),Z2745,(R (R Z4119 u43 43) u107 107)⟩,⟨(R u15 Z630 15),(R u34 Z1922 34),(R Z3097 u64 64),(R u15 Z630 15)⟩,⟨(R u87 Z960 87),(R u98 Z2161 98),Z3521,(R u87 Z960 87)⟩,⟨(R u18 Z1303 18),(R u63 Z2390 63),Z3801,(R u18 Z1303 18)⟩⟩,⟨⟨Z406,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2805 u114 114) u120 120),Z406⟩,⟨Z671,(R Z1984 u55 55),Z3220,Z671⟩,⟨(R u87 Z1052 87),Z2267,Z3602,(R u87 Z1052 87)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2466,Z3837,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u95 95) u123 123),Z2484,Z3858⟩,⟨(R u65 Z440 65),Z1746,Z2912,(R u65 Z440 65)⟩,⟨Z706,(R Z2008 u119 119),(R Z3225 u125 125),Z706⟩,⟨(R u87 Z1064 87),(R Z2273 u107 107),Z3617,(R u87 Z1064 87)⟩⟩,⟨⟨(R u72 Z184 72),Z1436,(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨Z512,(R u98 Z1826 98),Z2968,Z512⟩,⟨(R (R u15 Z748 15) u31 31),Z2064,Z3331,(R (R u15 Z748 15) u31 31)⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2331,Z3684,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1481,Z2693,Z3959⟩,⟨Z606,Z1886,Z3007,Z606⟩,⟨(R u82 Z907 82),(R u34 Z2132 34),Z3488,(R u82 Z907 82)⟩,⟨Z1274,Z2365,Z3761,Z1274⟩⟩,⟨⟨(R u87 Z342 87),Z1533,(R (R Z2752 u119 119) u125 125),(R u87 Z342 87)⟩,⟨Z643,(R u98 Z1943 98),(R Z3122 u123 123),Z643⟩,⟨(R u82 Z998 82),Z2236,Z3572,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u127 Z2411 127),Z3817,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1394,Z2488,Z3862⟩,⟨(R u65 Z447 65),Z1778,(R (R Z2934 u59 59) u61 61),(R u65 Z447 65)⟩,⟨Z719,(R u56 Z2014 56),(R u127 Z3251 127),Z719⟩,⟨(R u82 Z1107 82),Z2303,Z3632,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1443 u96 96),Z2636,Z3886⟩,⟨(R u15 Z524 15),(R u98 Z1837 98),Z2977,(R u15 Z524 15)⟩,⟨(R u15 Z778 15),(R (R Z2088 u33 33) u43 43),Z3339,(R u15 Z778 15)⟩,⟨Z1242,Z2337,Z3703,Z1242⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z1497 u95 95) u125 125),Z2706,(R (R Z4054 u43 43) u107 107)⟩,⟨Z614,(R Z1900 u97 97),(R Z3017 u114 114),Z614⟩,⟨Z937,(R u98 Z2148 98),Z3495,Z937⟩,⟨(R Z1285 u81 81),Z2370,Z3774,(R Z1285 u81 81)⟩⟩,⟨⟨(R u72 Z386 72),Z1545,(R u56 Z2767 56),(R u72 Z386 72)⟩,⟨Z654,(R u98 Z1950 98),(R (R Z3199 u61 61) u64 64),Z654⟩,⟨(R u82 Z1011 82),Z2242,Z3579,(R u82 Z1011 82)⟩,⟨Z1337,Z2435,Z3828,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1406 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3873⟩,⟨(R Z484 u2 2),(R (R Z1798 u97 97) u107 107),Z2947,(R Z484 u2 2)⟩,⟨Z723,(R u56 Z2025 56),(R u127 Z3296 127),Z723⟩,⟨(R u82 Z1120 82),Z2313,Z3641,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1452,(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨(R (R Z560 u79 79) u107 107),Z1852,(R Z2991 u50 50),(R (R Z560 u79 79) u107 107)⟩,⟨(R u32 Z789 32),(R (R Z2112 u97 97) u107 107),Z3445,(R u32 Z789 32)⟩,⟨(R Z1259 u17 17),Z2343,Z3733,(R Z1259 u17 17)⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1503 32),(R (R Z2724 u55 55) u61 61),(R (R Z4114 u43 43) u107 107)⟩,⟨Z618,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z618⟩,⟨(R u87 Z949 87),(R u98 Z2157 98),Z3505,(R u87 Z949 87)⟩,⟨(R u18 Z1290 18),Z2377,Z3789,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R u32 (R u24 Z1620 24) 32),Z2789,(R (R u72 Z403 72) u88 88)⟩,⟨(R Z667 u79 79),(R Z1981 u55 55),Z3215,(R Z667 u79 79)⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z2262,Z3594,(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2462,Z3832,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1424,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3877⟩,⟨Z497,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z497⟩,⟨(R u15 Z731 15),Z2042,Z3321,(R u15 Z731 15)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z2326 u125 125),Z3651,(R (R (R u87 Z1176 87) u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),(R u56 Z2664 56),(R (R Z3950 u43 43) u107 107)⟩,⟨Z591,Z1872,Z2997,Z591⟩,⟨(R u72 Z818 72),(R u34 Z2122 34),Z3462,(R u72 Z818 72)⟩,⟨Z1265,Z2358,Z3756,Z1265⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R u32 Z1513 32),(R (R Z2747 u119 119) u125 125),(R (R Z4121 u43 43) u107 107)⟩,⟨(R u15 Z631 15),(R u98 Z1932 98),Z3113,(R u15 Z631 15)⟩,⟨(R u87 Z961 87),(R u98 Z2163 98),Z3524,(R u87 Z961 87)⟩,⟨(R u18 Z1306 18),(R u63 (R u15 Z2392 15) 63),Z3803,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1735 98),(R u56 (R u24 Z2872 24) 56),(R u1 Z423 1)⟩,⟨Z694,Z1988,Z3221,Z694⟩,⟨(R u87 Z1053 87),Z2268,Z3613,(R u87 Z1053 87)⟩,⟨Z1369,Z2468,Z3841,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
