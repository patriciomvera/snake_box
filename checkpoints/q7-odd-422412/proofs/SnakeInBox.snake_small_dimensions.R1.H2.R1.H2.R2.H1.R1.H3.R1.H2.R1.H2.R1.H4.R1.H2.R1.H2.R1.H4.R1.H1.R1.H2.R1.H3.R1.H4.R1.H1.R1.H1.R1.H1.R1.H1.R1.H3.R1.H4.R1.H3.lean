import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241279006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 120410282221707) (lf 1085497268139327664)) (node (node (lf 81605370723245044522893318) (lf 14362001475) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 792729753094504590) (lf 14564368595) (lf 3350935)) (node (lf 963870385950048390) (lf 31339772796951) (lf 6241869901) (lf 3162439)) (node (lf 18144022454295) (lf 103916399599773) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 10134560903) (lf 1876131) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 15906513101) (lf 1099011914909499570)) (node (node (lf 936845490254872712) (lf 119861129461846) (lf 936845490254872712) (lf 936845490254872712)) (lf 16174686383) (lf 12617996333166656897046) (lf 3440927)) (node (lf 7969822190145161576584) (lf 1515577) (lf 778331) (lf 3424599)) (node (lf 1319069) (lf 680003) (lf 136904835915977) (lf 10200793112))) (node (node (node (lf 1812062219) (lf 119858445107246) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 7583965263) (lf 1693419988130267224)) (node (node (lf 12013756563) (lf 15436914790) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 5973401625) (lf 3326251)) (node (lf 85231410240267290920763402) (lf 136901614280857) (lf 1585318752055590944) (lf 3162467)) (node (lf 1482921) (lf 98531217821732469624815622) (lf 15906726059) (lf 136349643374616))) (node (node (node (lf 11610988683) (lf 128655075131446) (lf 11610988683) (lf 11610988683)) (lf 15906349229) (lf 102158438020455122562727954) (lf 133056612221114)) (node (node (lf 30238650327059) (lf 133057014022256) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 1117012018962530504) (lf 3277113)) (node (lf 51129505521691) (lf 12685107371) (lf 1908965) (lf 3408241)) (node (lf 100617059377319) (lf 13490512009) (lf 132507057627309) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 5436448843) (lf 1666395641519816786)) (node (node (lf 11879440525) (lf 16107044931) (lf 11879440525) (lf 11879440525)) (lf 1450033) (lf 14832836821) (lf 3547567)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 6241869901) (lf 3195211)) (node (lf 10551960966121102983190) (lf 12685090993) (lf 62129454243913) (lf 3441021))) (node (node (node (lf 11208351879) (lf 15704809578) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 8707854109071898132620) (lf 7852679253)) (node (node (lf 3422740499) (lf 128657222615126) (lf 3422740499) (lf 3422740499)) (lf 16174686381) (lf 119311441748119) (lf 3244321)) (node (lf 17044376608779) (lf 66524279119897) (lf 6376087639) (lf 3391835)) (node (lf 352291) (lf 1745097) (lf 136904835670185) (lf 100065759117336))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 16174948553) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 16108003440) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 5973385241) (lf 3506479)) (node (lf 120407060603027) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 1876149) (lf 117661167575174) (lf 1062978719843958954) (lf 95667980976156))) (node (node (node (lf 11611119757) (lf 12482797626) (lf 11611119757) (lf 11611119757)) (lf 26941189349415) (lf 120410953375891) (lf 208914994790492)) (node (lf 47830836371463) (lf 12416622771) (lf 51133398278171) (lf 3506491)) (node (lf 86322065875085) (lf 1548349) (lf 57731273482279) (lf 3506545)) (node (lf 100617059360903) (lf 14564270217) (lf 62129722695761) (lf 11677319198)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 7315529805) (lf 16443662563)) (node (node (lf 11879424137) (lf 14630469710) (lf 11879424137) (lf 11879424137)) (lf 1369155862660481064) (lf 14832803989) (lf 3326223)) (node (lf 119309428007063) (lf 101717107957911) (lf 761933) (lf 3457359)) (node (lf 1318945) (lf 103366442483872) (lf 66528037642313) (lf 3359103))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 96218878664843) (lf 43435743043599) (lf 136905641320661)) (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 1974449) (lf 118761685926038) (lf 3309861)) (node (lf 50031738724379) (lf 101717107974297) (lf 6376054815) (lf 3318163)) (node (lf 1400995) (lf 125358554317000) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 63227757764691) (lf 136905573990584)) (node (node (lf 954862087250813074) (lf 16644874360) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3244337)) (node (lf 120409073868947) (lf 33539064422427) (lf 1053968771944571042) (lf 3211625)) (node (lf 56628003282983) (lf 7047028807) (lf 7315742797) (lf 10469621788))) (node (node (node (lf 25840603750411) (lf 12483076154) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 1089988771796639890) (lf 3129438)) (node (lf 118207768879251) (lf 12685090997) (lf 12765570287955624935450) (lf 3350935)) (node (lf 121508719730837) (lf 4094124077) (lf 1612345848116068390) (lf 3424627)) (node (lf 6715398561535624495238) (lf 58829979639883) (lf 1657386792527724592) (lf 639006)))) (node (node (node (node (lf 4764852231) (lf 14362632278) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 14832738507) (lf 134706483585203)) (node (node (lf 936836692953890952) (lf 15704342606) (lf 936836692953890952) (lf 936836692953890952)) (lf 11879702697) (lf 48934106587159) (lf 3490077)) (node (lf 119309428007061) (lf 101167352135846) (lf 121510733389981) (lf 3277139)) (node (lf 2214830105) (lf 12349472928) (lf 108807751488355205353373736) (lf 3473791))) (node (node (node (lf 900812294652502150) (lf 102266258800686) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167055019) (lf 12322848423038629232654) (lf 1103514964915290292)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 63225878454323) (lf 5973401685) (lf 3309863)) (node (lf 50029859659787) (lf 16711622839) (lf 6241787937) (lf 3473761)) (node (lf 1384611) (lf 56630687948871) (lf 1630362445917470762) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 119858981978166) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 63227757748243) (lf 1990843)) (node (node (lf 17044108140551) (lf 136354877866086) (lf 17044108140551) (lf 17044108140551)) (lf 8929061900174174208146) (lf 119311441666201) (lf 3424567)) (node (lf 981886983818403978) (lf 1414163272302936090) (lf 860261) (lf 3457387)) (node (lf 56628003266567) (lf 99135754527527676485877768) (lf 7315497005) (lf 15369207836))) (node (node (node (lf 43432789794823) (lf 131953878499386) (lf 43432789794823) (lf 43432789794823)) (lf 97318524510375) (lf 7852433491) (lf 3227907)) (node (lf 118209782145171) (lf 16443220149) (lf 14698569931) (lf 3227973)) (node (lf 8117414157133615939732) (lf 12685107381) (lf 128108608413863) (lf 3424633)) (node (lf 3288670247) (lf 99739700883462732043010058) (lf 132506990739632) (lf 1875998))))) (node (node (node (node (node (lf 1138823) (lf 16643981342) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 119860459298954) (lf 1990771)) (node (node (lf 11745222795) (lf 14630469699) (lf 11745222795) (lf 11745222795)) (lf 96768768688270) (lf 14832804051) (lf 3449251)) (node (lf 1253401) (lf 31339772698647) (lf 761947) (lf 3211591)) (node (lf 18144022454287) (lf 12685058205) (lf 127008761233574) (lf 3375485))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 15906611405) (lf 2007157)) (node (node (lf 1204243) (lf 14362124374) (lf 1204243) (lf 1204243)) (lf 16174686383) (lf 12617996333166656798742) (lf 3473695)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 778327) (lf 3490135)) (node (lf 1319065) (lf 811075) (lf 136904835915945) (lf 10200834072))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 7583965261) (lf 1693419988130267192)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 66526426882121) (lf 3359023)) (node (lf 85232590831888008332066826) (lf 12416524441) (lf 1585318751787155488) (lf 3309923)) (node (lf 1876137) (lf 127008023060679) (lf 130307900137643) (lf 10469228572))) (node (node (node (lf 13758472331) (lf 131953610063926) (lf 13758472331) (lf 13758472331)) (lf 15906218125) (lf 120410953392339) (lf 7852630109)) (node (node (lf 47830836371475) (lf 136355548954736) (lf 47830836371475) (lf 47830836371475)) (lf 4094107701) (lf 977398781112287384) (lf 3309881)) (node (lf 51131384569883) (lf 12550824107) (lf 1941733) (lf 3441009)) (node (lf 127005338443943) (lf 14564335817) (lf 1080994218402152620) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 6241755211) (lf 1666395641519816754)) (node (node (lf 11879440521) (lf 16241279043) (lf 11879440521) (lf 11879440521)) (lf 62125695688749) (lf 16443449557) (lf 3383707)) (node (lf 119307817394327) (lf 1396146674501730326) (lf 6241869853) (lf 3244363)) (node (lf 10551960966121102983182) (lf 12685090977) (lf 62129454243881) (lf 3473789))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 44535523139655) (lf 7852679221)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (lf 1450153) (lf 119311441649815) (lf 3178789)) (node (lf 32437673631771) (lf 11511025036863824265240) (lf 6376087631) (lf 3473755)) (node (lf 417827) (lf 1876169) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 5033517067) (lf 131953073193006) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 131955422757064) (lf 136904835801273)) (node (node (lf 99516339626131) (lf 16241279077) (lf 99516339626131) (lf 99516339626131)) (lf 133602945179827) (lf 8120901705) (lf 3522863)) (node (lf 102814874558603) (lf 9150418326558640242840) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 1026919682631073954) (lf 126457260597382) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 13758603405) (lf 12482887738) (lf 13758603405) (lf 13758603405)) (lf 26941189349391) (lf 133605092909203) (lf 208914994790460)) (node (lf 47832447049751) (lf 12685058227) (lf 51133398212635) (lf 3522875)) (node (lf 103914386186389) (lf 33539064504349) (lf 57731273252903) (lf 3539313)) (node (lf 127005875364007) (lf 1663051) (lf 62129454063665) (lf 12214255646)))) (node (node (node (node (lf 1006706695) (lf 639011) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 5436448781) (lf 16443662547)) (node (node (lf 14027202701) (lf 827470) (lf 14027202701) (lf 14027202701)) (lf 11879702701) (lf 16443416725) (lf 3211543)) (node (lf 119307817394325) (lf 101717107859607) (lf 6241755165) (lf 3490127)) (node (lf 18144022470681) (lf 12617973936) (lf 66528037642281) (lf 3383707))) (node (node (node (lf 10268778631) (lf 16643981347) (lf 10268778631) (lf 10268778631)) (lf 129204361732267) (lf 12322848423588720623686) (lf 136905641320629)) (node (node (lf 10134659219) (lf 15369715802) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 118761685827734) (lf 3326245)) (node (lf 32437673615379) (lf 136901614297269) (lf 6375989279) (lf 3375457)) (node (lf 1466531) (lf 1630279) (lf 59930565173323) (lf 119856968712216))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 63228026200147) (lf 136904768684216)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602945163411) (lf 136903762043093) (lf 3277107)) (node (lf 120409073868939) (lf 32439015923739) (lf 1089997568963535010) (lf 3309929)) (node (lf 56628540153895) (lf 5973352521) (lf 7315742765) (lf 117658213859356))) (node (node (node (lf 43432789794827) (lf 15369453626) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 1089990970819895442) (lf 3162371)) (node (lf 100615582834823) (lf 12416622741) (lf 12765570287405265141786) (lf 3547567)) (node (lf 121508719730829) (lf 4094124061) (lf 1612345298024710182) (lf 3506547)) (node (lf 8486285992611741450374) (lf 50033081278475) (lf 1657386792259289136) (lf 14362001438)))) (node (node (node (node (lf 2617434119) (lf 14630469667) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 15906480331) (lf 16309313747)) (node (node (lf 936845489046913160) (lf 16107044942) (lf 936845489046913160) (lf 936845489046913160)) (lf 11879702697) (lf 48934106488855) (lf 3522845)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 121510666338508) (lf 3342675)) (node (lf 1297054836638056472) (lf 103366442483872) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 8633913991695816810658) (lf 1712209) (lf 1117027413064843444)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 66526426882133) (lf 3162411)) (node (lf 50031738740763) (lf 136901614297257) (lf 5973352481) (lf 3490145)) (node (lf 1417379) (lf 47834057990151) (lf 1630362445917274154) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 12214640694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 63228026183699) (lf 1925339)) (node (node (lf 30238650343447) (lf 131957099724906) (lf 30238650343447) (lf 30238650343447)) (lf 8929061901273685835922) (lf 136903762043033) (lf 3506487)) (node (lf 981886983751221386) (lf 1414162721943142426) (lf 893029) (lf 3309933)) (node (lf 56628540137479) (lf 14027399367) (lf 110016382146554406048989228) (lf 126454307012636))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 97318524477583) (lf 6241853525) (lf 3260675)) (node (lf 118209782145159) (lf 16443154581) (lf 990912328639266970) (lf 3260741)) (node (lf 8117414157133615939724) (lf 12685107373) (lf 127008828350631) (lf 3449251)) (node (lf 3825541159) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 15435874334))))) (node (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 128656552321162) (lf 64329148555347)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 96768768655502) (lf 16443416787) (lf 3482023)) (node (lf 84122774184073) (lf 30239992635415) (lf 6241869853) (lf 3424585)) (node (lf 18144022421519) (lf 12684992669) (lf 1908841) (lf 3391869))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 14832738445) (lf 8121131123)) (node (node (lf 1543675923) (lf 15369683030) (lf 1543675923) (lf 1543675923)) (lf 1450157) (lf 12617996332616565440534) (lf 3490079)) (node (lf 1269787) (lf 66524279136297) (lf 778319) (lf 3211609)) (node (lf 1335331) (lf 11953940565911115726914) (lf 136905372803273) (lf 10939990040))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 7583965257) (lf 1693419988130136120)) (node (node (lf 14161436819) (lf 15705350250) (lf 14161436819) (lf 14161436819)) (lf 92487031301390908245950482) (lf 66526426882073) (lf 3440943)) (node (lf 85232590957988797898440714) (lf 16711622825) (lf 1859683) (lf 3342691)) (node (lf 1482925) (lf 118210990497927) (lf 15772442827) (lf 10469269532))) (node (node (node (lf 95118293049483) (lf 133053121708086) (lf 95118293049483) (lf 95118293049483)) (lf 8707709976289488486540) (lf 133605092925651) (lf 7852630077)) (node (node (lf 47832446984211) (lf 136355683172466) (lf 47832446984211) (lf 47832446984211)) (lf 7852204085) (lf 1117012018828214424) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 12550758555) (lf 2007269) (lf 3457393)) (node (lf 100616656707719) (lf 15638077641) (lf 1067481769849749676) (lf 286750)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 7315497035) (lf 1666395641519685682)) (node (node (lf 14027071631) (lf 16643981379) (lf 14027071631) (lf 14027071631)) (lf 62125695688745) (lf 14564368533) (lf 3244301)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 761941) (lf 3342667)) (node (lf 10551960966121102950414) (lf 12685025441) (lf 66527500755017) (lf 3506557))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 44535523139599) (lf 8121131093)) (node (node (lf 3422773267) (lf 133055269191766) (lf 3422773267) (lf 3422773267)) (lf 16174686377) (lf 118211661586583) (lf 3195173)) (node (lf 50029859676187) (lf 11511308765289616048152) (lf 6376087583) (lf 3490139)) (node (lf 811043) (lf 1745101) (lf 9150634525732254580904) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 1728595) (lf 136905574121688)) (node (node (lf 99516339658901) (lf 16242221170) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 5973286937) (lf 3178801)) (node (lf 120407060603019) (lf 1531963) (lf 106994141370980030466244642) (lf 3506535)) (node (lf 1368103) (lf 5436416071) (lf 7584194667) (lf 102265050841116))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 26941189316623) (lf 1089990970954121427) (lf 208914994659388)) (node (lf 47832446984199) (lf 12148170901) (lf 12765570287955625001034) (lf 3244349)) (node (lf 103914386186381) (lf 4094124085) (lf 1612345848116297798) (lf 3359091)) (node (lf 127005338427527) (lf 50033081294923) (lf 1657386792527921232) (lf 12482723870)))) (node (node (node (node (lf 1543626759) (lf 1335374) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 7315628109) (lf 16443662515)) (node (node (lf 14027202721) (lf 1876046) (lf 14027202721) (lf 14027202721)) (lf 11879702701) (lf 1761367) (lf 3244315)) (node (lf 101715094446217) (lf 100617327796375) (lf 761885) (lf 3539279)) (node (lf 2214846493) (lf 12617973920) (lf 108807456308923179341512744) (lf 3408255))) (node (node (node (lf 11342651529) (lf 16644333688) (lf 11342651529) (lf 11342651529)) (lf 129204227498123) (lf 12322848423588720623630) (lf 136905641074869)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 118211594469526) (lf 3211559)) (node (lf 50029859659795) (lf 12416639145) (lf 6241853521) (lf 3408225)) (node (lf 1859747) (lf 47834058006599) (lf 59930564976683) (lf 10201374744))) (node (node (node (lf 13624270987) (lf 12214452278) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 63228026216531) (lf 1990891)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 119311441764505) (lf 3309875)) (node (lf 981870491076804746) (lf 1414163272303001642) (lf 1089999767986790562) (lf 3342697)) (node (lf 30239724199943) (lf 7047094345) (lf 7584194637) (lf 119857237147676))) (node (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899384334) (lf 5973385299) (lf 3187075)) (node (lf 118207768879239) (lf 16443187381) (lf 14832853203) (lf 3178821)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 128108608643271) (lf 3252619)) (node (lf 8486322021408760414342) (lf 58829174300683) (lf 132507057856689) (lf 14630469662)))) (node (node (node (node (lf 4764917767) (lf 14631067738) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 13758980237) (lf 16309313715)) (node (node (lf 936845490254889100) (lf 16241279054) (lf 936845490254889100) (lf 936845490254889100)) (lf 132503030849705) (lf 47834326425623) (lf 3359007)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 121510666338460) (lf 3359063)) (node (lf 10805813401) (lf 581699) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 1006739467) (lf 11677581358) (lf 1006739467) (lf 1006739467)) (lf 8633859947400709554314) (lf 5436465229) (lf 2039929)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 5973401673) (lf 3244331)) (node (lf 50031738707987) (lf 12416622745) (lf 1585318752055656528) (lf 3514795)) (node (lf 1482915) (lf 56630151012359) (lf 1630361895557480490) (lf 131951596797976))) (node (node (node (lf 1207006484530044938) (lf 15369420854) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 15906250925) (lf 102157552558725185994768402) (lf 1925307)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 136903762026649) (lf 3522871)) (node (lf 1286173) (lf 103916399648939) (lf 958565) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 14564270279) (lf 132507057873101) (lf 128653330300956))) (node (node (node (lf 43433863667727) (lf 136351925076026) (lf 43433863667727) (lf 43433863667727)) (lf 792729753094504590) (lf 7852499029) (lf 3293443)) (node (lf 819738705199775878) (lf 9002857885867424759956) (lf 1810525) (lf 3293509)) (node (lf 8117414155484147122316) (lf 12685107357) (lf 127558852821190) (lf 3506553)) (node (lf 2751782921) (lf 99740291233316286277107722) (lf 132506990543024) (lf 15704342558))))) (node (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 1679437) (lf 64329148424243)) (node (node (lf 95667109314694) (lf 15704342595) (lf 95667109314694) (lf 95667109314694)) (lf 96218677297294) (lf 14295916693) (lf 3514795)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 6241869909) (lf 3162443)) (node (lf 17044242358287) (lf 851282596235411612) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 10134610055) (lf 15704342563) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 15906480269) (lf 66528306159669)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 16174686381) (lf 119311441748167) (lf 3522847)) (node (lf 17044376608787) (lf 66524279136281) (lf 778271) (lf 3359067)) (node (lf 319523) (lf 1679561) (lf 136905372803241) (lf 95667712540696))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 16174948557) (lf 1693419987324829752)) (node (node (lf 1220629) (lf 16107044965) (lf 1220629) (lf 1220629)) (lf 102816619602099) (lf 8120901717) (lf 3457327)) (node (lf 102814874558611) (lf 16711622809) (lf 63229100089443) (lf 3408231)) (node (lf 1876141) (lf 127008023044231) (lf 15772442795) (lf 10940022812))) (node (node (node (lf 112710479093899) (lf 136351656640566) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 118211795902611) (lf 7852499005)) (node (lf 30238650327047) (lf 7852236853) (lf 1794139) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 846779546229620890) (lf 1892455) (lf 3482023)) (node (lf 127005875314855) (lf 15638143177) (lf 1974385) (lf 1335326)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 14027202703) (lf 14362001486) (lf 14027202703) (lf 14027202703)) (lf 1369121227842879528) (lf 16443482325) (lf 3244303)) (node (lf 119307280507017) (lf 101717107957927) (lf 6241820701) (lf 3359055)) (node (lf 10551960965571011592206) (lf 12416589985) (lf 66527500754985) (lf 3539325))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 44535523106831) (lf 8121131061)) (node (node (lf 5570256915) (lf 136353804124246) (lf 5570256915) (lf 5570256915)) (lf 16174686377) (lf 118761685926086) (lf 3227941)) (node (lf 32437539397651) (lf 12416639157) (lf 6376054863) (lf 3539291)) (node (lf 1368227) (lf 1876181) (lf 9150666052578913616040) (lf 10201186328))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 8120901657) (lf 3211569)) (node (lf 120409073885339) (lf 33539064487979) (lf 133606435250403) (lf 3178857)) (node (lf 30239724216359) (lf 5973286983) (lf 62129722712109) (lf 10469531676))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 25841409253391) (lf 981902380739747986) (lf 208914457788476)) (node (lf 84023517546404981246148614) (lf 16443154611) (lf 12765570287955625000986) (lf 3326269)) (node (lf 103914386137229) (lf 33539064438813) (lf 1612345848116297766) (lf 3391859)) (node (lf 127005875298439) (lf 58829174317131) (lf 1657386792527921200) (lf 548894)))) (node (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 7315496973) (lf 134706483716307)) (node (node (lf 792721504878035080) (lf 15435874382) (lf 792721504878035080) (lf 792721504878035080)) (lf 132503030849709) (lf 48934106587207) (lf 3391773)) (node (lf 119307280490633) (lf 828762948696850582) (lf 121510733455517) (lf 3162451)) (node (lf 2214846489) (lf 12617908384) (lf 108807751456828358694338600) (lf 3441023))) (node (node (node (lf 13490135177) (lf 100067235512366) (lf 13490135177) (lf 13490135177)) (lf 102816082649227) (lf 12322848423588720590862) (lf 1117027414004498644)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 1777753) (lf 3260711)) (node (lf 32437673615371) (lf 12416639129) (lf 6241853473) (lf 3440993)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 1630362445917470794) (lf 15369175064))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 50033618214931) (lf 1990875)) (node (node (lf 17044108140563) (lf 133056342933606) (lf 17044108140563) (lf 17044108140563)) (lf 8929043885775664726162) (lf 136903762043081) (lf 3359031)) (node (lf 981886983818403986) (lf 1414163272303001626) (lf 827491) (lf 3391851)) (node (lf 56628540203047) (lf 7047159881) (lf 7584194605) (lf 10469810204))) (node (node (node (lf 25840603750407) (lf 128655343566906) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 6241820755) (lf 3195139)) (node (lf 118209782161559) (lf 12685058197) (lf 121510733439131) (lf 3195205)) (node (lf 8117288054694580748428) (lf 11658617006051033448476) (lf 128108608643239) (lf 3375481)) (node (lf 1384489) (lf 58829979607051) (lf 132506990739664) (lf 827422)))) (node (node (node (node (lf 4765048839) (lf 1335397) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 14832771277) (lf 16309182643)) (node (node (lf 936845490254889096) (lf 16643981390) (lf 936845490254889096) (lf 936845490254889096)) (lf 1450159) (lf 12617996333166656897094) (lf 3408159)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 121510666272924) (lf 3408215)) (node (lf 10805813401) (lf 614467) (lf 132506789404841) (lf 85772107743256))) (node (node (node (lf 2885787659) (lf 117659421818926) (lf 2885787659) (lf 2885787659)) (lf 8633913990596238000266) (lf 5436465225) (lf 66528306077785)) (node (node (lf 14161207443) (lf 15435874405) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 8120901719) (lf 3309867)) (node (lf 50031738707979) (lf 16711622837) (lf 1585318752055656480) (lf 3539297)) (node (lf 1417385) (lf 98530627489893313900199942) (lf 15906726115) (lf 133051108442136))) (node (node (node (lf 10537246859) (lf 126456051843126) (lf 10537246859) (lf 10537246859)) (lf 12684992653) (lf 102158438002440724053245970) (lf 1794235)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 136903761928345) (lf 3211577)) (node (lf 33537319477275) (lf 12685107379) (lf 1876195) (lf 3375473)) (node (lf 88859811084653856798556166) (lf 15638012103) (lf 132507057873069) (lf 131951865233436))) (node (node (node (lf 9961593105863866925062) (lf 639043) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 96768768688294) (lf 7852433429) (lf 3326211)) (node (lf 963853893275631750) (lf 1499191) (lf 6241869909) (lf 3342661)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 127558852821158) (lf 3187075)) (node (lf 7046766631) (lf 129207314784459) (lf 132506722107568) (lf 16107044894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1104473c5250865 0x23ae1f183b091d3 0x1b12476c7930d39 0x133c3dc46c58ef6) (w 0x238c26787bc91df 0x23ce09d818891e3 0x1de2477c8ef11b1 0x1dec3b148f58ef6)) (q (w 0xf8c27247638ef2 0x23e626c83b091ef 0x1cda361c7930d85 0x190239bc7790ef6) (w 0x4ec43a47798b0e 0x23b439948fb916a 0x19c247fc18d11fb 0x1dda480c68b0f22))) (q (q (w 0x1e4c3c849038f26 0x19c4483c733120b 0x1b92485c5431213 0x243639986e58f26) (w 0x15cc3a5c6850e95 0x24164828776921f 0x1ddc32149118ce2 0x1b5e48186d69227)) (q (w 0x9c2481c6890d4d 0x1b0c3af491583ae 0x245e3cd86708d87 0x1a9c33886890f39) (w 0x1b1c3b386a28d4f 0x246e06a831a9233 0x228248ec0f50965 0x62a48fc5210a46)))) (q (q (q (w 0x88c13949218276 0xf7c2bc85ac9247 0x249e17a863a924b 0x24a6317836d0cd5) (w 0x24ae2ff84210bf1 0x24b614685930bdd 0x12ca497c0230071 0x7ca498c3db07c6)) (q (w 0x17ba499c0310786 0x17342c386470ec6 0x65c06d818c8ec7 0x24de0f5857e926b) (w 0x24e63c287870e69 0x1cea345c68b0f05 0x1d9c388493b8e7a 0x24fe1a9830c927b))) (q (q (w 0x1c4a4a0c2ad0731 0x1a0c36c47138e7a 0x1a2e345869c8d07 0x3a4a1c8fd0a81) (w 0x1c9a4a2c149029a 0x251e39987278f26 0x1b9a4a4c6870dd1 0x252e34f86e78f0e)) (q (w 0x21ba4a4c9490e59 0x3a4a2c80f128a 0x51c0a5881d903a 0x1e0a4a2c945029e) (w 0x203c007494d8e4e 0xe9434086fe901f 0x1e5c338494f8d66 0x23e626a88f88f2f))))) (q (q (q (q (w 0x55a4a8c6850d8d 0x3a0abc1590012 0x1b6a0acc3b11042 0x1a9418588218d0e) (w 0x1c863bd872092a7 0x1a8238ec7930e39 0x202c00749558d06 0x1b1c3b387989017)) (q (w 0x255e13a86c78ce2 0xa0a365c6890d95 0xa4c1cb49598462 0x215c25f886692b7) (w 0x257e38e873292bb 0x1a924b0c7870f09 0x136c32846a58d0e 0x1b7c3c086ac92c7))) (q (q (w 0x1cec2a04965836e 0xa640e546878d0e 0x229440c883f06f2 0x72a4b3c25910da) (w 0x20640e549698526 0x1bd41d24819914a 0x6dc34086b292d7 0x1ace14c89688d03)) (q (w 0x25a60d781b3063d 0x1c3a4b6c2a10725 0x25be399870f8f26 0x1a8a4b8c7870e51) (w 0x166c4534973927a 0x1b1436c49759156 0xbe410981ca8d8b 0x25de12c86510ca6)))) (q (q (q (w 0xc624bcc2a7072d 0x34a4bdc1af0366 0x5c617b849102e2 0x5c217bc2eb0631) (w 0xbdc35941718166 0x1fa217bc97b03d6 0xa1a359c83d0a66 0x115445a497b83d6)) (q (w 0x161c2b8497d91ae 0x2606403800e92ff 0x3a4b4c969001d 0x151c3fe4815902a) (w 0x34a4c2c8011307 0x24640c640d385da 0x6bc0f9498784ea 0x17e41f285ac83e7))) (q (q (w 0x185416c49898bfa 0xa64142498b85de 0x4ac3ed498d83c2 0x1e6a4c7c8750ff6) (w 0x1a9c0c6479b8e7a 0x15842b2864e9323 0xf8c1f385fe9327 0x1a163428764932b)) (q (w 0x265e41f84bf109d 0x26661b9822306b1 0x266e0df81c50695 0x1db23b8c77b0ee1) (w 0x172c2fc476d8f26 0x17e421085e4933b 0x267e0e182170bfe 0x268629385250fe1)))))) (q (q (q (q (q (w 0x268e42c81d71169 0x17924d2c7770c8d 0x1b1413b49a78ac6 0x26a63bf86728d8b) (w 0x26ae0db80010d56 0x19124d6c21d044a 0x189440149af899e 0x26ce3c3876e9363)) (q (w 0x1d1a4dac22304ed 0x19aa3a3c76f0f0e 0x19cc000476f86d2 0x25843b046738cea) (w 0x1d86312860c8ceb 0x26de18586d70c8d 0xe4a4dcc251047d 0x7044ddc2ad070e))) (q (q (w 0x1a2437549bd837e 0x1bae19389ae8d13 0x154a4d7c1d70ae5 0x1e0a2a9c1b50abe) (w 0x145433449bf8dca 0x270e39b86469383 0xa0a3acc7670eb1 0xd5a4e2c25304b2)) (q (w 0x1e1c3ab49c7857a 0x272615580968eaf 0x17da4e5c68906a9 0x1b0c13949cd8b3a) (w 0x273e2e585f68d87 0x1bd438bc77f0e2d 0x1c1e3bf870693a3 0x19ba4e9c2890be1)))) (q (q (q (w 0x17342f849d58b9a 0x1d263bd874893af 0x276601680310969 0x16b24edc4890761) (w 0x27762fb85fd0426 0x18e24efc2b3063d 0x2786326865305ea 0x19324f1c4c50c89)) (q (w 0x194a4f2c5850c46 0x84c32949e78b0a 0x27ae3ac85ba93d3 0x7ca4f6c95104e5) (w 0x27be18f831b0412 0xe623d2c7a5001d 0xbc41cb49f18512 0x26a437a49f38732))) (q (q (w 0x26aa37ac3a50002 0x5d24d4c2b50576 0x3a4fac065070a 0x83c1a541b98372) (w 0x27824fbc397072a 0x193a4fcc64d0aca 0xc2c2b783210b0a 0x253e4a781b693f7)) (q (w 0xf222a8c55f0aa1 0xeb428f49fd87ba 0x1cf43b4451d8a3a 0x1da647c891c8a3f) (w 0x27fe20f84250135 0x14fa500c29f0505 0x1a7a501c18911fa 0x24143224a058f0e))))) (q (q (q (q (w 0x281e31289058ce2 0x1e52504c9090a7d 0x19c42768a0b92e2 0x283e2908503141b) (w 0xfb61f683f30de9 0xfce18489550319 0x183a2f2c4230bc9 0x14f2508c5bd06a6)) (q (w 0x25be220843512de 0xe2509c5cd0b6d 0x854012c02507c2 0xf862cd85fe842b) (w 0x257e251895f0a85 0x1ca250ac19f0729 0x13c44798729940a 0x4b42784a058276))) (q (q (w 0x9742f24a1787e2 0xec250cc5ff0bee 0x286e4ca85f90bc2 0x287632d865508e5) (w 0x62247ec8fd0a85 0x140c2784a1f8256 0x13bc4a3853e9443 0x19fc378870c928f)) (q (w 0x1cea511c00107f6 0x11142f6451f8a3e 0x1dec3cb4a258b12 0x1c8a36cc3090db2) (w 0x1a9c0c448219042 0x25564aa8308944f 0x17b247ec8fd0311 0x65c3f44a298882)))) (q (q (q (w 0x16e02f805a9457 0x28b60f3859f0afd 0x14fa517c43f0a85 0xaac1cc4a31899e) (w 0x28d62818a089467 0x1e1c51bc7950ce1 0x65c3d34a398f0a 0x19c43cd87229477)) (q (w 0x14fa51ec4a30f37 0x1a743c987330a06 0x1454504469d91e6 0x29061be8a14947f) (w 0x1e163c287870f29 0xe923caca390cd1 0xcc08d46ff8dfe 0x28f60758a3c9487))) (q (q (w 0x1c8a522c7830cd5 0x1e1433747238e7a 0x10ec21947858ce2 0x2926344879c948f) (w 0x12ba525c67106b6 0x68c1cc4a4d8796 0x1b7637986dc949f 0x2946257802f0961)) (q (w 0x19ba529c3210c85 0x1cee39d873d0f1a 0xdcc1ab478d8a7e 0x17b428f853c94ab) (w 0x295e10b83988a3f 0x293252cc6dd0619 0x242429e4a4d94a2 0x1e663cc867094b7))))))) (q (q (q (q (q (q (w 0x1d963b287678ece 0xb40f94a5d8bda 0x62252fc3190636 0x161c2b64a6181d6) (w 0x15fc104865294c7 0x79c2bf4a658b46 0x1be637c83a494cf 0x19a2534c44114b5)) (q (w 0xf2233ac5ed0cea 0x29ae2be857f0062 0x1502536c59b0c99 0x28ec3f44a6f8e66) (w 0x201c00780f11477 0x28544bb839894e3 0x6543d387c9068e 0x150425b8191032e))) (q (q (w 0x1e443c987330a7a 0x211440385030ce2 0x1e4e10685aa8f23 0xe92403c13b09e1) (w 0x14b433846fd8dfa 0x15cc0ff859892ef 0x27441d24a738ada 0x29d62698a4c93a3)) (q (w 0x1cb253bc4dd0ca1 0x3743f4472d8e7a 0x2926524867094f3 0x15b2388c7670e21) (w 0x3ac18447678b0a 0x29f6524835694f7 0x140c4bb89070a81 0x19c450584ee920f)))) (q (q (q (w 0x282e1dc843292ef 0x19b253fc3b911d1 0x166c2fb4a81937e 0x2a161d984369507) (w 0x24ba543c3390ca1 0x2dc069420b8416 0x15460da855081a7 0x7c216cc1b305b1)) (q (w 0x159431b41f1835e 0x18e62b286388c6f 0xb5a2aac1b50aa9 0x6c411d42d78366) (w 0x8fe0d8823e8477 0x7d211ec1b10479 0x6cc16d41f5835e 0x24962b0892485b7))) (q (q (w 0x249a16ac1b305a9 0x159431d49278aca 0x16ae2b085aa8c77 0x178a2d7c5610b5d) (w 0x15842d645e38ac6 0x24be0d9898a8b5b 0x8aa4c5c1b11371 0x6bc499422b8352)) (q (w 0x16562ac85949267 0xff21e0c39d0781 0xe7c1fd43fd873e 0xfe61cf83f887f7) (w 0x165a116c1a90459 0x15642cc45978ab2 0xb160d582c48b33 0x772161c1ab0585))))) (q (q (q (q (w 0x156c2ed41dd834e 0x11861d084608bb7 0x117a22ec3a108b9 0x6a4114445f8742) (w 0x77e0d381de8453 0x152a1dfc39d077d 0x6b42a4454b835a 0x15360d6854c8a93)) (q (w 0x23ca49ac5271269 0x148451048f38a5a 0xbde1c482f69373 0x26b21c4c39f1445) (w 0x148c4af49ad8352 0xfb61cf83ec92bf 0x23f2510c5211469 0x14844a348fd8a4e))) (q (q (w 0x241e2938906928f 0x233ec67d0001 0x19dc000467f8cfe 0x19e633c80008cef) (w 0x6da000c67b0001 0x1ab40db467b8d56 0x1ab635781b68d57 0xe920dbc6b1036d)) (q (w 0x1bec1d246af8dee 0xf6638283d8874b 0x1a5a338c79d0ce1 0x1dec1ec46978f0e) (w 0x1a6639e869887b3 0x1d0234dc6f30d35 0x1dfc38046b18efe 0x1aee3bf86ba8de7)))) (q (q (q (w 0x19da37bc7810e11 0x1e0435546778f02 0x1abe3c086ae8d57 0x1ab233cc7750cf1) (w 0x1dd437c46ad8eea 0x1ade3ae86b68df3 0xe92000c75d0001 0x1cc433e43a58eba)) (q (w 0x1bee39886fc8cfb 0x1b02348c6f10d21 0x1bc437746c18de2 0x19fe378867e8ddf) (w 0x3a0d7c1af001d 0x6d400741bd837a 0x6960d2800e836b 0x3a0d8c1b1001d))) (q (q (w 0x6ec00741b38366 0x1bc6408800e8377 0x3a37ec81f001d 0x209400747018fce) (w 0x1c26418800e8e0b 0x3a398c82d001d 0x20d4007473d8f8e 0x3e414800e8e83)) (q (w 0x72a003c0070395 0x340e5400b8016 0x72e1d1854a801b 0x15322a4c3a30a91) (w 0x155c0e5454b8746 0x15262ab85488397 0x15522a5c5570a95 0x834492454d8abe)))))) (q (q (q (q (q (w 0x1d762988a608aab 0x28123bac52512dd 0x14c451e477b8a5a 0x1e0633185ec8eff) (w 0x12ee26184bb0df5 0x13cc25281870871 0x1e644b88721127a 0x282a261ca370f2e)) (q (w 0x16b42ff478787e2 0x27744d3825d037e 0x1f1e0988a548f3b 0x1f9e00580070365) (w 0x20462c6858f129d 0x62a40fc7650be1 0x269a412c43912e6 0x20a62fb85ff04ba))) (q (q (w 0x212c50987590f31 0x18c4536482d9092 0x20d61c283969063 0x11ba492c50b142d) (w 0x19fc3a2496f817e 0x34003898092e7 0xcf41538a058016 0x21141ca83970686)) (q (w 0x28662cd8a189417 0x12d240fc5cd103d 0xda41cb4a23878e 0x116c1f64a358512) (w 0x14ac27784f1147b 0x25364a684ee94ab 0xe52530c7830cd9 0x25343364a898642)))) (q (q (q (w 0x10e24a6c3730262 0x181c2774a8b927a 0xe5a3e3c66d0f8e 0x2a361be817b0126) (w 0x1282547c0d50965 0x9244a74a9181be 0x19ac49485910b26 0x1d7c3c185ed0be2)) (q (w 0x2a5601481ae9527 0xfb248dc2b31235 0x1d4a54bc3bb076a 0x1bec3ad4a998df6) (w 0x1d6e12685db8bb6 0x295a4b9c9730a91 0x142c4a64a578426 0x175c2ea894e929b))) (q (q (w 0xa9c1bd83969537 0x2a7e2e685ec953b 0x12c2550c59b14d5 0xc4c2584aa3889a) (w 0x142c09887c6954b 0x4b428584ee8f8f 0x2aa619b8a14954f 0x12d2555c289072d)) (q (w 0x1c0c1e04aad8766 0x28164228a04955f 0x2832558c9d108bd 0x10ac29e4a0d87e2) (w 0x25c449d849f09da 0x1e5c51b89170e42 0x2ad600c83c09567 0x165255bc0790de9))))) (q (q (q (q (w 0x24143208ab9840a 0x2af622a8ab29577 0x10d42a081830fd1 0x25c4389893b09e2) (w 0x2afe1f88a37122e 0x2ad2560c2a91409 0x1abc21a84330e06 0x190a561c4cb0a6a)) (q (w 0x2b162c985f30402 0x182c32185870a91 0x2b140db82e105c6 0x175c2ea86fb0e86) (w 0x132c26386690cda 0x1dc447a89610d0a 0x1e5c51b879914d2 0x19a2563c4410c4a))) (q (q (w 0x18945638ac98b9a 0x2b2e51b89610a06 0x13b41d9844d095d 0x20ec4218aca959b) (w 0x11ca565c84f100a 0x2b3e25984af017e 0xe6c529c58514a5 0x172c1b482b10bf2)) (q (w 0x23d431286690cda 0x213c51b89610f2e 0x5452a4ad19096 0x1fa40968a270316) (w 0x210c0c8819d0f92 0x16742be4a55900a 0x29545684ad38786 0x132c26384cf0f4e)))) (q (q (q (w 0x245c39686a51596 0x16144e74a55909e 0x23d431286410cd2 0x10ec51b89610f2e) (w 0x295448b893b0a7a 0x2956565884b109e 0x182a565c2b1072d 0x140c52a4ad18a92)) (q (w 0x2b561e1857c94ab 0x2afc56bc6551091 0x2b662208a55109a 0x1fa409a871908bd) (w 0x25c421e84f1074a 0xfc45068a37157e 0x131c56b883b1086 0x2afe42684cb097e))) (q (q (w 0x2b6e2fe83e50bf1 0x2afa56ec6551099 0x10ca55fc84f14aa 0x247255ac435156a) (w 0xac42ff491d878e 0x172c23c866895bf 0x2bc21f843d1562 0x258449d84f10a7a)) (q (w 0x283451b891712e2 0x210c56e884907e2 0x2b72570c4951076 0xac43004ae394aa) (w 0x11e4320858515cb 0x10ec21f843d1562 0x24ec278853d015e 0x28dc48b88f512e2)))))))) (q (q (q (q (q (q (q (w 0x21241f88a0d0f2e 0x210c24a8ae115c6 0x2afc52a884f1076 0x10e256ccad91096) (w 0x2b861dd84a3002a 0x10e42de83b90395 0x2b843398041008e 0x10f437d896b0e86)) (q (w 0x24ec278853d087e 0x1c844b887570e26 0xfc43cb8a37122e 0x115c2278add1092) (w 0x2b64559c83f1566 0x2954402883b1086 0x77252ac503157e 0x191c0fe80130606))) (q (q (w 0x16341ec84370ae2 0x210c35b83a5087e 0x4e47a87491076 0xda450a8a790f4d) (w 0x1894503866b0642 0x1f24009871908c2 0x25842e585150a22 0x11dc48b8713146e)) (q (w 0x1c8424f84a30156 0x10ca0fec3b90f2e 0x17da1ecc40f0816 0x10ec4ee46b78892) (w 0x19fa4eec567108a 0x10dc2198045002a 0x29e435b89dc94f3 0x265c251849f0156)))) (q (q (q (w 0x20ec402883f0772 0x19042c2858d0dfe 0x4c38c84610c4a 0x11dc05581fd07b2) (w 0x23d4389849f0946 0xee43cb89170e42 0x2954427883b1086 0x1fa2009c997107e)) (q (w 0x195c42041fd830a 0xe6a4eec84d0d6f 0xc841b4839b8562 0x2b6620d8404957f) (w 0x2aee3cb88f51575 0x2aea571c6571099 0x10da3a8c6af0ea2 0xed42a184a303fa))) (q (q (w 0x14443128751087e 0x213c41d884313ba 0x179c4cb883f14aa 0x1c4c3cb87210026) (w 0x4e28689171276 0x7f63208ab90c89 0x1d462f882490cd5 0x182c16f81b70bae)) (q (w 0x164437d87430a92 0x18945038ac50c82 0x25843cb88f50ee2 0x27763cc8685146e) (w 0x2ae62f686630c81 0x210c2d889dd15b9 0xdda55dc8051076 0x19ac54982e30492))))) (q (q (q (q (w 0x8a256ec625140e 0x90c0db8ae79252 0x72c41685b907ea 0x21242e685f115ba) (w 0x201441d88431576 0x28dc4b087571202 0x1d0c42587990d0a 0x1bec35e86ed0b0e)) (q (w 0x2ae42c985910df2 0x210c28a85110a1a 0x1a143cb88f51076 0x4c42584410f32) (w 0x1172009c84f132e 0x265e30586090162 0x2a4c0c14d1301 0xac41cc4ab98706))) (q (q (w 0x1f24574c1a11577 0xff2575c3210a2a 0x2bb621b8433008a 0x212c575caeb140d) (w 0x2bac4274aef8882 0x29544208657109a 0x1bb456e85f095d7 0x16444ee86f90b9a)) (q (w 0x2bbc575884b0ef2 0x195c42686250c82 0x210c28a85110a1a 0x210442788051076) (w 0x1e5c47a890114aa 0x1e643428a3712c2 0x29c407a8a3a93bb 0x288e07d8a229477)))) (q (q (q (w 0x19ac1b4819f1415 0x21242a38ac30b66 0x125441d88430cb6 0x1f243128511098e) (w 0x210426787a70a2a 0x197c54988389417 0x201456185490b66 0x1bec3a18535092a)) (q (w 0x131c41d88430a22 0x196c4244a718996 0x282c4258a710a8e 0x1dc44b08713132e) (w 0x1e5c51b89171202 0x1444312896b0e2e 0x1254420883b1086 0x16da505c4c70996))) (q (q (w 0x4a538c4150816 0x213c4ee8a551416 0x29544208657109a 0x277634087548027) (w 0x25844828abf0cd9 0x2b8a505c191146e 0x212c5048a0b0c4a 0x2104009884f14d2)) (q (w 0x196c4204a0b94aa 0x2afe15885fc9527 0x265c2d98ab50876 0x1abc4b587030e2e) (w 0x1c4c33485cb0ba2 0x28dc48b877112c2 0x159c54988490f2e 0x12fc265883b1086)))))) (q (q (q (q (q (w 0x16ce4268625098e 0x151c2e889d1132d 0x2584334865b1092 0x211c3cb8a370ee2) (w 0x210c42686250b66 0x12fc26588411076 0x21040098657098e 0x16ce4278a0b14aa)) (q (w 0x2b1a4e8c03b0ce5 0x201441d88430b62 0x16cc4258013109e 0x18945644a0b909a) (w 0x213450588491587 0x4c51b8961109e 0x210432b85b31096 0xf7c2bf401394aa))) (q (q (w 0x240c0c445b38b06 0x1cc37a484f81aa 0x29561e384b29417 0x622563c2eb05ad) (w 0x3a41f64add9286 0x2bae1dc849e95c7 0x1294276813515c5 0x5c40914ae389de)) (q (w 0x17b20b8c3950242 0x16744144aef8baa 0x3545514af1874e 0x2bd6226860c95e7) (w 0xec257bc2d10631 0x245a28bc5190a2e 0x2be622086878d0e 0x14342888a990b2d)))) (q (q (q (w 0x15042a1820307ae 0x1a1449d85ed0be2 0xe4a54cc799122e 0x198c2db4afb8672) (w 0x278425384fa95fb 0x20a453583ad0836 0x166c2be8af10bee 0x1cec2a0441b8a9a)) (q (w 0x7c2253c51506e6 0x1cee2bf857d0062 0xc7c18e82e905b1 0x110450c884a95ff) (w 0x194250cc8450876 0x2c0e1908b01896e 0x17e4560c20f1581 0x116407184a4960b))) (q (q (w 0x2c262d283b0960f 0x114421f843d1415 0x2c1c24f84330872 0xec2505c3b915c2) (w 0x2b52570c4d709a6 0x3ec52a4ad58b42 0x143425c853c9617 0x15f41ee8a6a961b)) (q (w 0x137c26e83b0961f 0x2c461a3839889bb 0x1cc55b4b138f4e 0x2c1c50584390972) (w 0x282e21e843f0772 0x23ae244841f11d5 0x2ade1d485a513c1 0x194a58ac6390ca1))))) (q (q (q (q (w 0x118c5524b17868e 0x29ac329857f0e76 0x166c55b8a6513c2 0x1e9c2c28b1694d7) (w 0x2a643af81970bda 0x18f441d88431202 0x6841ca4aa58ace 0x2a962e68aa49633)) (q (w 0x2114535884b0882 0x5244c04b1b8026 0x150c3e4843b0836 0x240450487330a2a) (w 0x166c2be83c7108a 0x1e9c0cb80130a9a 0x4c2cd8b0f09b6 0x21242a68b1b096e))) (q (q (w 0x1d7c4f885f08837 0x65c3d383471202 0x2a6422080130322 0x106c42584410b9a) (w 0x18f441d88430ace 0x19ca20dc8490026 0x264451380ad00e6 0x16e41a7866a9303)) (q (w 0x188c582860b0b96 0x278432686530c6a 0x28421a7c845109a 0x151c4c88a270862) (w 0x28dc3ab87970ee2 0x28ec4e8896a9423 0x18a416084071422 0x354304860f0762)))) (q (q (q (w 0x12bc259844d08c6 0xee41de83b7107e 0xd3c2c2856d0766 0x211432f8ab71072) (w 0x4c402883b1086 0x1d2448087830a8e 0x28dc3ab87970ee2 0x2124426841b108e)) (q (w 0x18ac15c860a8583 0x210c36086810452 0x18a4334434f900a 0x162c1a786ff0a1a) (w 0x16e42f685f10486 0x17341fa83ef144a 0x210c425882d0882 0x1e0c3af85471076))) (q (q (w 0x1d5c3cb87711202 0x265a1a7c849146e 0x29cc1dc842b15fa 0x25ac3a987170d83) (w 0x10fc21e850d0df6 0x1ccc2a385431412 0x1e5c3b887491202 0x2c4a4e8ca370eae)) (q (w 0x27440c881970562 0xd3c2f382c1096e 0x20ec421841b108e 0x210442680130c7a) (w 0xb0654988490fd2 0x1c8c3898a0b0865 0x19f435c441b8772 0xfd40ff801b03ba))))))) (q (q (q (q (q (q (w 0x15cc583877f0946 0x210c1dc841b0ada 0x1c8c2a388051076 0x29ac552884a8037) (w 0x153400988451432 0x1d4c53941dd9092 0xfbc25e84b90df6 0x210c1dc841b0036)) (q (w 0x6e2a388051076 0xef425980d51301 0x10fc2b6896b0766 0x15043148585080e) (w 0x182430789e10762 0x1f242268483032a 0x20fc55b8517149a 0x1ccc3a487710036))) (q (q (w 0x240448b87970bce 0x7744238547069e 0x201441d8843108a 0x212442680130c7a) (w 0x286452d41dd89fa 0x7fe25b84fd0026 0x6c3d384db107d 0x28245348749032e)) (q (w 0x7fc42389170f2e 0x4c31e81dd096e 0xb0427e8849109a 0x6e3f488411526) (w 0x7761d483e513c1 0x7fe33d86bb0451 0xb063cb87710c11 0x1a1433489e50bd9)))) (q (q (q (w 0xfbe39a89610e72 0x18e220dc3330ca1 0x299450247c985f2 0x18d458285bf0bbe) (w 0x166c53689e10ca6 0x1e443f44841908a 0x274642584411303 0x210600d80131082)) (q (w 0x12f425c8ae30fd1 0x210c22a8abd0772 0x245c3968723100a 0x29324f2c84d0036) (w 0x1104226884b156e 0x1fa409d879109de 0x245c39689e5107e 0x197441c8841108e))) (q (q (w 0x6c00988450a06 0x173430286748f23 0xfc4425882d0882 0x213400d8503141a) (w 0x174437a46059092 0x16dc1de83b7008e 0x211c2a3856d0b7a 0x1d5c4dc86050b36)) (q (w 0x114c22d872d0e92 0x283448b8797146e 0x4c402883b1086 0x140c42483f1109a) (w 0x212a302c5850036 0x19a42e585cd160a 0x193432986230c6a 0x2114480878313c2))))) (q (q (q (q (w 0x6c28188490026 0x28f23c8c7910c0a 0x111c56f47e988a6 0x212c41f859b15c2) (w 0x4c4228a69157a 0x140c3c884b7109a 0x10ec2ff482d8036 0x2b842ee8abe9073)) (q (w 0x14f4425883f0876 0x21142818a69157a 0x1ccc3c884b70026 0x2106426801b1202) (w 0x1812422c45515d5 0x10ec57246059082 0x1ccc281834f0a7a 0x18143c884b71202))) (q (q (w 0x1d5c2a385b70b96 0x20b4423884d146e 0x6c420884907e2 0xd3e3cd88448037) (w 0x106a302c43b0bf9 0x173428f441b8c66 0x12a418d451f8882 0x20b61f18af08f23)) (q (w 0x2882420c0db0311 0x4c26d87a71456 0x195400d4845896e 0x140c4228ab293cb) (w 0x180c402883b1086 0x2a7a422c4b70036 0x211435b4a058882 0x10ec4e748458036)))) (q (q (q (w 0x1ccc3c1853d0cd2 0x188c48089cf8a06 0x29a4425859b14da 0x282e28188450026) (w 0x212c3af8a0515ad 0x4c2c2859b1202 0xf3c2194a118036 0x11d40578ab1087e)) (q (w 0xfc450685d11372 0x188c33486551092 0x1e0c389872d0c9a 0x20ec4218901122e) (w 0x2114009801b0c06 0x282e5088a0b0a06 0x2124506844d1499 0x27464e880129433))) (q (q (w 0x27442d286551431 0x140c42280130036 0x4a4e8ca0b107e 0x2ac24c0c4411302) (w 0x14f42198475079e 0x10ec56086009417 0x17444dc80af1416 0x279442483f1141a)) (q (w 0x19a42e589811096 0x193432986230c66 0x1e0c389872d13a2 0x210c48089170e66) (w 0x4c00d86031076 0x1bd24c0c503108a 0x10fc21e8041002e 0x26e421c844f08ae)))))) (q (q (q (q (q (w 0x140c1f88a0d0f0e 0xee448b872d0e26 0x1d241dc857115ae 0x16145088797108e) (w 0x6c402883b1086 0x21143268012889f 0x17dc24b8a468027 0x1e0c33485cb139e)) (q (w 0x28342e6884b0a06 0x19a44f2884907e2 0x1e0c38980130c46 0x113c2818901122e) (w 0x4e00d86b71302 0xe4a00dc069012d 0x153c56a444f86f6 0x1ade0c384ee8bef))) (q (q (w 0xec23c3c3730f8d 0x1c1c1fd47c78bba 0x166c0f9480592d6 0x130454848438b4e) (w 0x18ac15b860a908b 0x2126312866c908f 0x1c0a425c44d0969 0x74c2b749818d5e)) (q (w 0x3ac0c641d38b1e 0x161414485ee939f 0xe524e8c64f0726 0x10644ed49e58672) (w 0x245c39684f08833 0xeb42704a0b8276 0x172c2fd4a11874e 0xb5617582d48bf7)))) (q (q (q (w 0xe5a50cc2f90729 0x1b4c1614a2b84c2 0x1b4e1ea856c8587 0x11ca51dc2270b79) (w 0x1ddc3204a3d8902 0x1dce3918772948f 0x127a52dc4550941 0xe0c0ba4a6588aa)) (q (w 0x25264a4835894d7 0x20f2548c2b30631 0x1a241ac40138026 0x2a4e2cd857c907b) (w 0x194a4f0c65713c1 0x1b3c1474a99868a 0x2a9624586388d9f 0xbe43274ab38c9e))) (q (q (w 0x2afe1528396957b 0x2b06317862d1535 0x6ba56bc13109dd 0x12ca571c02d017e) (w 0xa12542c70f150a 0xdcc3374ae5853e 0x2bc610c828295d7 0x2bf62c885931535)) (q (w 0x2822582c07d10a9 0x4dc33f4b07899e 0xb943364b138266 0x4d409c867c9637) (w 0x34005880a963b 0x18943044b1f90ba 0x2c7e0038b1e9643 0xa0a591c2a30bfd))))) (q (q (q (q (w 0xa5c1414b258546 0xe260228388964f 0x262e142898b050d 0x17f2594c1e30afd) (w 0x172c3024b2b8b82 0x25be240896e8c0b 0x1faa58fc85d163d 0xe0c1ca4b2d832e)) (q (w 0xe141c18b1e965f 0x5ec05a817e9663 0x2cce10681f4816b 0x215259ac8f50ef1) (w 0x18fc3344b378882 0x2cee0f1827e9673 0x2c7a59ec1311331 0x62a59fc33d0686))) (q (q (w 0x27525a0c12d0a5a 0x2d0e1b98999137e 0x12ca5a2c2bd0c15 0x26da571c4af15c6) (w 0x15f42c18585039a 0x6fc14b8988936f 0x1d1e3a3860a968f 0x1b0e4eb82230d85)) (q (w 0x19aa5a4c0bd0365 0xf741e54b4b8ba6 0x2d3e25a84b1169b 0xc725a8c40509f5) (w 0x6bc1434b5383d6 0x8340f84b558362 0x26aa5abc57d0b06 0x18320e8c1d903a2)))) (q (q (q (w 0x264c4684b59857a 0xe744c083be96b7 0x2d764d9860c9303 0xc1a5afc6cb04e1) (w 0x155c4d54b61857a 0xa9c22749ab8746 0xf9c1ef84b296c7 0x19e4346805c96cb)) (q (w 0x12c40158b4c80bb 0xac2c1468d896a 0x7345484b4d8052 0x1b2c344827106aa) (w 0x2d9e2cd857e9523 0x2da614481cd04e1 0xd525b5c5850bfd 0x1f1a5b6c2b506da))) (q (q (w 0x7344ef47c7932a 0x2dbe2e6866a93bf 0x4a5b8c5470c15 0xee421b46b38d66) (w 0x75c363827696e7 0x2dd603e89908d8f 0x1f7a5bbc4410869 0x3ac2504b79947e)) (q (w 0x2df60cb87f296f7 0x21ac3f8812b0fa1 0x2e0628a853e96ff 0x19c21f9c0eb07e5) (w 0x19f435f49cb9396 0x1c3844b838452 0x1a5c2c8cd0016 0x8fa5c3c2990526))))))))) (q (q (q (q (q (q (q (q (w 0x2e2e13f8b8984a6 0x21cc0058007101d 0x6c40d7827e971b 0x2a5c7c00b000e) (w 0x1fe40034b918ff2 0x2e4c5c887009727 0x9fc0288a949723 0x2a143994a958506)) (q (w 0x2e4e0d18396950b 0xb5a5c6c00d1719 0x2e3a5cac3670cb2 0x120c2394b8f801a) (w 0x345c844f789ee 0x10844d34b918ff2 0x25325cbc5f90bfe 0x16cc1e4494d8c4a))) (q (q (w 0x83c104827e8793 0x2e6e1d985829733 0x1e7a237c4b308dd 0x1eca5cec7e3099e) (w 0x16b25cfc8bd099e 0x13ec3304ba196ca 0x14143e64405880a 0x1a043a281ca9747)) (q (w 0x2e9e1f88432974b 0x13b41d98a8b0e55 0x2a2e0f4831e8e57 0x1f525d4c51d0851) (w 0x22725d5c5030a2a 0xee442a4bad8c4a 0xd9c05e8b94975f 0x2ece2a3885e9763)))) (q (q (q (w 0xe625dac3790729 0x17343fe4bb7868a 0x12c452880fc9773 0x2d340f682849777) (w 0x19642a6857e977b 0xb41424bbf8cba 0xf9c3c94bc1804e 0x194a5e1c64f0ca2)) (q (w 0x18e424583a90f26 0x9e418c4bc59786 0x2f262208540978f 0x2e641428053047d) (w 0x2f2e1078209037e 0x2e425e6c5870bdd 0x472157c2a9055e 0x17e25e7c1a3006e))) (q (q (w 0x1c4c21a4bd18b36 0x2f4e29583f1122e 0x16e25eac43b0d0d 0x1fd25ebca370eae) (w 0xfc42784bd987e2 0x2f7622483b097b7 0x1c7a5efc3f10fe1 0x141e5471f92c2)) (q (w 0x29725f0c473159e 0x88c2dc4a5d8b9a 0x2f9628187f497c7 0x113a5f3c5a30afd) (w 0x243c3cc4be98672 0xc4571490f8a8e 0x1e94262874097d7 0x71c130898897db))))) (q (q (q (q (w 0x2fc619c865297df 0x2fce25f84c10f81 0x1e825fac4cf0f61 0xcd41cc4bf7899e) (w 0x186406282d897f3 0x2fd4457461985de 0x13044474bf397e6 0xbbc18c4bf58f5e)) (q (w 0x2ff63af85ec97f7 0x29325ffc0f90e01 0x1eea1efc4af07be 0x13043df4c018982) (w 0x301614f83929807 0xb62603c05304fd 0x302618e8319017a 0x2e42605c29f0731))) (q (q (w 0xa12606c3850706 0xcfc5c84c07980e 0x19544004c0f868a 0x193c24587c69823) (w 0xc623e3c653172e 0xa12609cc0906be 0x2e5a60ac213041a 0x64c4204c178b4e)) (q (w 0x254402582728327 0x140c383879907fa 0xe7c586853d12d6 0x17c42ac85d51212) (w 0x10dc1da87650be6 0x11042928711086a 0x1c461be83948e0f 0x24443bc4841868e)))) (q (q (q (w 0x110440f87069223 0xab41538b1e8e0f 0x2cde59b8862961b 0x306615282ab163d) (w 0xbf260dc0cd0245 0x19b406382b30c46 0x1b9c4b0816506ae 0x19fa063c3730d2e)) (q (w 0x306a34bc6ff00e2 0x25ba60ec4dd0682 0x30c27b496f8952 0x17962b185e489ef) (w 0x2cfa3c9c5610f25 0x67c4204b3f866e 0x201e29688069083 0x2dea3f3c00d0fcd))) (q (q (w 0x14a452d4b7b8a62 0x307e1198b2694b7 0x285a545c0fb1515 0x14b45534a178a56) (w 0x24962958924954f 0x2ada490c52d1241 0x14c44e74ab78756 0x26ae0d689aa939f)) (q (w 0x2012558c3a11561 0x14ac1a74805873e 0x2e0e0d48b82869f 0x305a5e1c9931785) (w 0x72460e4c17837e 0x286e0e38a1a983b 0x2a6a28fc5250a3d 0x156457e4a9b8ab6)))))) (q (q (q (q (q (w 0x2b062ad8ac095fb 0x20420e8c1a703a1 0x14cc26148118ab2 0x211629188448987) (w 0x2dda532c52914c9 0x14945e44b778a4a 0x2d1e0e38b469793 0x29a2546c1a11519)) (q (w 0x14ac5064a698a4a 0x148e2918706941b 0x1c1e33c868f00fd 0x9f25c6c8731719) (w 0x151c2b74b899712 0x308e4cd83929843 0x309601885791665 0x1df428a893b0a7d))) (q (q (w 0x301c12b823e8efb 0xcbc1c94c2784fe 0x30ae1d389a69853 0xa12616c3b90ae1) (w 0xc6a617c06f039a 0x129c3e94c3185d6 0xb6400281f29867 0x30de1758c13186b)) (q (w 0x30e62b085630bf1 0x262261dc08d0bf9 0xc7261ec1eb03c2 0x2341424c3f804e) (w 0x16b661585ac9883 0x30ae39a896113a9 0x6ba621c1eb1785 0x310c18e4c458016)))) (q (q (q (w 0x312602b8a94988f 0x16be2bf85b30b5d 0x16ce35586df0655 0xc6a355c4410fe1) (w 0x212236fc64f05de 0x161c4724c4b86e6 0x345aa4c4d91ae 0xa645c3800b189f)) (q (w 0x343824c518526 0xa641498b870016 0x3156460832f18a7 0x1c005800d0e81) (w 0xcbc19c8c5791a2 0x160a62cc20f0526 0x189445643c98792 0x31761f885bc98b7))) (q (q (w 0x55262fc08d0bfd 0xda44b64c618176 0xdec1bc8b8e98c7 0x128c1dc886a98cb) (w 0x31a61538be898cf 0x2fc4327848b0f91 0x1f2615685a715f6 0xc6a635c2b10725)) (q (w 0x18944664c6d81ee 0x18945c24c6f91a2 0x1c005800d0e82 0x340da4c7198de) (w 0x31ce2af80070016 0x6ba63ac2c70fcd 0x31e60058c77801a 0x18e263dc293089d))))) (q (q (q (q (w 0x18944704c7d890a 0x1f8c28588bc98ff 0x1ab437683769903 0x320e31288668ddb) (w 0x32161a282990725 0x19fa643c5870c85 0x19fa094c129024e 0xaac5c84c8981b2)) (q (w 0xe541cc837b06f2 0xe52646c1911917 0xee43f84c8f8346 0xa941558c749923) (w 0x32560d083969927 0xb40f28c750635 0x325e155839283cb 0xa0a64cc62f129d))) (q (q (w 0x2a2c5ff4c9b852a 0x30fe0148c3e97ff 0xf961f283e30ca5 0xa1a3b9c7730c19) (w 0xb1c31c4c9d8106 0x7a41434c9f85a2 0x328e041827c9943 0xa123a3c7470add)) (q (w 0x9e45cb4ca58546 0x16b62d68b96994f 0xc62654c0f90635 0x79c63a4cab83d6) (w 0x3fa656c31b063a 0x28e44244caf8346 0x26142c3856e9963 0x32ce4d08cb0930b)))) (q (q (q (w 0x24e629f89391091 0x2fc23cdc79b14b5 0x32c44014cb59566 0x32e614c8b3a996f) (w 0x66464683430f41 0xde45c8837d0f86 0x26845ea4c8d86f6 0xdf43e18bd58a2a)) (q (w 0x172c3c24cbb991a 0x26841b48cbb0bfa 0xab41be87c30a2a 0x32ee1bd83791722) (w 0x1aae64686ab0d0d 0x1aaa530c90114c1 0xdf43e185151342 0x1ff2355ccbb0ffe))) (q (q (w 0x194a646c8010caa 0x32f63278cbb954a 0x193a65fc3450b46 0xaf41844cc1868a) (w 0x331604683969987 0x193c660833f18e5 0x18e42428a509983 0x343d24639954a)) (q (w 0x1edc00387b70016 0x2c003800e8f4b 0x6c2663c8c5001a 0x2052664c00d000e) (w 0x2254006800b000e 0x225c0eb88549997 0x333e09587d4999b 0x1cea668c18b1242))))))) (q (q (q (q (q (q (w 0x151c45a4cd38b36 0x333e09d8cce99ab 0x2e3a66bc3f10ef5 0x7d46034cd99872) (w 0x3ac06d87b099b7 0x2144111886099bb 0x338606a84b099bf 0x2c1e4d08b070f7d)) (q (w 0xa0a5f5c00317d5 0x338e0018029047e 0x3396098813b0f85 0x21b2673c12d0f99) (w 0x33a63d587ed01ba 0x33743d480dd10ad 0x75c06d87b899bb 0x33b64d0868699d7))) (q (q (w 0x1c12677c4cf0a79 0x33c6005800d000e 0x345c24cf39182 0x33d62558b0e970b) (w 0x23fa5afcb5f0ce1 0x209267bcbc900fa 0xc841c848258a66 0x33ee0f2831c99f3)) (q (w 0x6da67ec2bb0619 0x33fe2ae81fb05ca 0x2a62680c3390631 0x268448b4d038b46) (w 0x261e03e89869a0b 0x146a683c48b0c6d 0x34260bc817500d6 0x2d62685c1cf04e9)))) (q (q (q (w 0x15a45b04b5988aa 0x19c43bb86dd0c86 0x188c58045699202 0x15942b0864c9603) (w 0xee41f888d28acb 0x2f8a686c437086a 0xa7c1cb4d0f8b9a 0x344e4a484f09a23)) (q (w 0x223a68ac9a11201 0x1bea68bc8ab0882 0x17643374d198a1a 0x346e22186fe8bb3) (w 0x19c2577c44315dd 0x14e44ea4d1d9342 0x144428686fe9a3f 0x28be2658a2e9a43))) (q (q (w 0x72a68cc5111a31 0x349668c8d238e86 0x349e2bf8c150b5d 0x1a0259ccb390a79) (w 0x190a694c3250646 0xbc1e44d2b98b6 0x1f44474d2d8b06 0x34c602f81749a5f)) (q (w 0x2d164568c5b1689 0x3482699c7590b71 0x14543e94d358cfe 0x34de1b4837d13aa) (w 0x19ca22fc47508bd 0x166c3274d39826e 0x34f621d890a9a77 0x2e5a0f1c1e317cd))))) (q (q (q (q (w 0x2f5a5f3cbd104ae 0x20f43384bd78b9a 0x2046408856e907b 0x29f24cec5851339) (w 0x1fcc450891f0276 0x35060e6830c9a7f 0x16d633785b509e1 0x280603782191401)) (q (w 0x31426a1c3851031 0x67c50a8397067a 0x23cc4908cdd00de 0x1bc5784d45914a) (w 0x2062578c18b06b2 0xe641c28d478686 0xcf450a4d49872e 0x67c6a48d4b8706))) (q (q (w 0x1a9c5248af09a93 0xa7c64a4a49853e 0x353617c838695e3 0x195c450813b1491) (w 0x1f4c3538d449493 0x247c524836906e6 0x1fcc43686571142 0xa6414988188d4f)) (q (w 0x9f248fcd491a96 0x24d4186806f039a 0x247c10c87b119ba 0x1b7434487d306aa) (w 0x29f4338812b1206 0x215c45682bd1342 0x292643687f3053e 0xc846a2c9a10db1)))) (q (q (q (w 0x247c66e829f0726 0x29241b483730fa6 0x215c45682bd0fe6 0xe0c6a14a4990da) (w 0x1a9e3538a489a87 0x65c3e9891f0f61 0x1a9e3f986a7032a 0x2926319833f0ca1)) (q (w 0x1bd26a7c0e70ce5 0x11fc052801507a6 0x15043368413007a 0x5940c581890a7e) (w 0x1a9449d878302ce 0xd5c37486e50d32 0x149c1b9812b0a2a 0x4ec2818adc807b))) (q (q (w 0xba44b640a58a4e 0x96c0ba416585d6 0x104e3948a1684b7 0x9fa23fc0291665) (w 0xa0a34cc219039a 0x188c57a46e580de 0x26845f98904942f 0x194c2458a1a95eb)) (q (w 0x25d45e88d3b0f8e 0x229645388a51156 0x15bc2b983d10b31 0x265421183b09437) (w 0x18ac30549958bfa 0x19f43a281b70a92 0x7540e780a70cfe 0x354615e8b611986)))))) (q (q (q (q (q (w 0xc1a6a4c2891a91 0xe626a9c325039e 0xc2c0d08d558642 0x9c413b8289030e) (w 0x2f8a6abc8a703ae 0x1d1433d81cb0496 0x7540e78b130ce6 0x223c03e892304ee)) (q (w 0x4dc3e98d570ace 0x22041ac81330256 0x2db430188171146 0x32526abc8a90446) (w 0x229c0eb82710512 0x72c68782909ab3 0x1a0435687450da2 0x228c4918277039e))) (q (q (w 0x28dc3ab86cb102e 0x19c4344822316da 0x2aac1384d5b86e2 0x292a555c3690446) (w 0x2aaa6aec1330576 0x19cc33d81a1039e 0x35746ad807100ee 0xdc43e98d590ace)) (q (w 0x2db46ab836906e6 0x180c32a88a90446 0x215c40b88a31102 0x1b7436586a7107e) (w 0x28dc3ab86710d12 0xc32555c86d1342 0x26aa6abc277030e 0xdc46ab81d5039e)))) (q (q (q (w 0x35745258355026e 0x1a2436e86cb16da 0x196c69f4d598ce2 0x38407389aa9a7f) (w 0x75c2b4830d064a 0x15a615e86710dba 0x34a434081cf16c1 0xdb42b485490e8a)) (q (w 0x205c45185b11a7e 0x86c11086710dba 0x15a63f982bd1ab2 0x35642b482231151) (w 0x22b462d8b45057a 0x22bc3cb87711556 0x21b4353883f10ae 0x22922b4c9a10fe6))) (q (q (w 0xd1c339867b0516 0xa240eb81d5039e 0x24d413982770f62 0x228c44081371a5e) (w 0xc140c748a5902e 0x292c447807d04ee 0x3574353883f114a 0x2db436589170d4a)) (q (w 0x21b442b86710d12 0x2aae0d08390914b 0x17ba5a2c1331a71 0x19544544d398b9a) (w 0x342a6acc2231a7f 0x19cc1c8867b0512 0x3840738191068e 0x24d40c7818b0f62))))) (q (q (q (q (w 0x34bc40b88a31102 0x342e1b4836d06a2 0x21b44d08d591149 0x19ea452c6a7107e) (w 0xdc40ea81cf168a 0x292c1aa8b6d1aae 0x19c434486dd0d96 0x1b2c6a482749ab3)) (q (w 0x1a244e3812b0fa6 0x2b426a4c7f30ce2 0x2c4c33e874519fe 0x35240eb81d51aa2) (w 0x4cc69789350f62 0x1b7448b86a5138e 0x1e5c3b886710d12 0x3564111821b0442))) (q (q (w 0x228c40b87f3057a 0x88410d8d0b1102 0x19c435286cb1ab2 0x229445682bd122e) (w 0x228c44089a10ad2 0x1a9c41f8857102e 0x353a2b4c7f310da 0x73c4d446a781c2)) (q (w 0x229610d822103aa 0xe52568c4cb0a79 0x140c3364d0b867e 0x272e11189ca9a5f) (w 0x6dc2a486270c15 0x1c433e4d498e86 0x33743f94d4f80ee 0x265624489949aa3)))) (q (q (q (w 0x13426adc3f1100d 0x2c22268c6af0e4a 0x1c962fe85ff0bc2 0x1c94584c44717b9) (w 0x2f7611183548e4b 0xff41db843f0865 0x2d221dbc70d0dfe 0x2d4c18c8c071782)) (q (w 0xbbc5e2443383d6 0x30f413f4d5d9786 0x357e2a3860e987b 0x3586603823f04fd) (w 0x17fa533c21714cd 0x286a224c59d0892 0xbc418c459d8eaa 0x1f44904a1b85d6))) (q (q (w 0x35960f08c089ac7 0x1723e3c7c70bf1 0x36420b803f049e 0x59c1ac866f01ae) (w 0x1a6c3448961143e 0xdcc39f87351206 0x2afc40c403f8256 0x15a419783351a86)) (q (w 0xe641558d4280bb 0x297a02ec05d072a 0x59e19c859b0542 0x22f2127c6250fc1) (w 0x23fc2a144178a06 0x359e12a817c8d37 0x5126b4cbc9113d 0x227a0a2c6790d2a)))))))) (q (q (q (q (q (q (q (w 0x246413b4d6b80fa 0x25543ae4919831a 0x13c0be495581d6 0x35be1dc89ae9adb) (w 0x35c603980790289 0x35ce130825917a1 0xed425e843f12bd 0x217c2cd886292bf)) (q (w 0x280e0968a029aeb 0x227a6bbc0771639 0x123c64f4d7996ea 0x35f62818a609af7) (w 0x1faa64dc22f1935 0x37c3d04b05960a 0x327a6bfc49519ba 0x166c69d86530916))) (q (q (w 0x360e03e818c9b03 0x1bfa664c00b1991 0x12642774d858252 0x2c0aa44998e5a) (w 0x1d942f94155801a 0x255e0eb89569b0f 0x11d420480770d2d 0x13bc2788b4108b6)) (q (w 0x28244b883d31206 0x141451b86870ce2 0x12645134697825a 0x280a24cca09122e) (w 0xee44874a038a0a 0x23345c24d8983ae 0x1642e18ad8970b 0x170e0d7831880b3)))) (q (q (q (w 0x22e256cc0070016 0x2d026c5c7df025a 0x1bfa209c5050826 0x1262287c5130a1e) (w 0x4ec51344998276 0x224409887d08a27 0x1c9c4b087869b1b 0x36460f38c089b1f)) (q (w 0x364e2ae85590c81 0x21626cac59b0ca5 0x1bd26cbc8a101d6 0x1a945a04d99826a) (w 0x19b4208875a9b37 0x1024278475b8cd2 0x140451b868712e2 0x367e63a8a5e9b3b))) (q (q (w 0x22b26d0c035012d 0x205c45087d30d2e 0x47a6d1c8811146 0x14543f04da58202) (w 0xc002815a9b4f 0x36ae09d88509b53 0x2b626d6c20d1811 0x6cc2e14ad98fce)) (q (w 0x3be34980ee8b87 0x1942349c6c50619 0xaf453e46c5993e 0x19e434a81409b5f) (w 0x1f441f887dc8283 0x36ce0e68b5e9b63 0x13ba568c43f15a1 0x30b23f4c4f10fd2))))) (q (q (q (q (w 0x1d9c3294c2d83ae 0x22642e6889a8ecf 0x1f8c25f87d29b6b 0x1c006873c9b6f) (w 0x343984db98016 0x183a6ddc00b000e 0x253a6dec2bd08aa 0x36fe41588c71112)) (q (w 0x37062fc8261172d 0xcb26e1c503116d 0x18cc327496592ca 0x371e22886f49b8b) (w 0x13ba6e4c2610bf1 0x372e22a8a5b0302 0x373609c83f709e5 0x1f32128c2511991))) (q (q (w 0x75c6104dcf832a 0x374e1b48c8e9ba3 0x1f5403e819519a1 0x375643788910fea) (w 0x2d026ebc2a718e5 0x22f24a1c5051286 0x21f446f87e3167a 0x26660958998967b)) (q (w 0x236a6eccb411ba9 0x2afa6edc8790446 0x3456c4ddd86f6 0x377e0d18aba95b3) (w 0x1ff43ee8195130d 0x1f43f64de19132 0x145467b4de390d6 0x379e0ca8a1e9bcb)))) (q (q (q (w 0x33446eccdd90f99 0x37ae28a8cb09bd3 0x2f226f6c19f072d 0x2dfc5134def8a2a) (w 0x224c01e87d09be3 0x30341ca4df390fe 0x37de06a8de69beb 0x1ecc3d58d630f41)) (q (w 0xcbc62b4df98f5e 0xe5c1ca82a50556 0x2c003881c9bf7 0xa943d24dfd801a) (w 0x6543cf4dff832e 0x6643e14e01832e 0x36ea701ce010f42 0x133c44f4dbb9192))) (q (q (w 0x4ec43e4e058f5e 0x22cc6fe4e07917a 0x3826267887c9bfb 0x2e7c7028df91ac6) (w 0x1fb46f18dd89c17 0x3836409803e9bb3 0x1eaa707cbab1411 0x3745ba4e099c12)) (q (w 0x384e28a87e29c23 0x1f7a70ac5150fa1 0x38343e84e178a2a 0x383639f89031ac6) (w 0x38343e180c71721 0x376467284ef0742 0x1cd427385031bf2 0x1ccc393873f1206)))))) (q (q (q (q (q (w 0xa941588dba818f 0x3866131809a9bf3 0x386e5fa8e150a7d 0x37be3cf8def0f79) (w 0x387615581a1176d 0x387e15581a10731 0x81c1098af71969 0xc7257bc3350382)) (q (w 0x11044784e219aba 0x388e29f85411c0a 0x29a2712c3351281 0x281c5c24e278a06) (w 0x1ef40cc87de9c53 0x38b650d8c089c57 0x2732717cdb50cdd 0x19a427185cb07ca))) (q (q (w 0x34ec32986230916 0x1ca45ed43e58b36 0xe0c66547298316 0x38c62cd8ade939b) (w 0x34d2719ce111721 0x111403880770266 0x224c44d8991144e 0x273271ac87f1026)) (q (w 0x37471a8c6b070a 0x12543f8886b1c36 0x38443e149cd8206 0x2aec70887fe9c6f) (w 0x27342208e370342 0x32524e6c5430a2a 0x38e61528e11870a 0x40c24a8e1b1996)))) (q (q (q (w 0x38dc71c8e329c37 0x14544e6832f1c36 0x2d6c3f349cd9212 0x68415283909c37) (w 0x38de1c18b849c67 0x38ee2f98afd0be1 0x200c50386571001 0x65c6fa83210672)) (q (w 0x40c4e681911c06 0x190271eca09139b 0x1e5c47a87950bd2 0x1ffc53487f09c7f) (w 0x380c0cb8c0d1596 0x40c4e68e3d0322 0x2c3e5878bf0939b 0x38f61c283831bf9))) (q (q (w 0x1a76435869d1121 0xe1a720c1a11595 0x1a72721c39315d2 0x13040cb89cd16ea) (w 0x2dd46f849cd81ba 0x28845ba88909be3 0x391606e84c1032e 0x2736722865f1399)) (q (w 0x65c5ba84c10d39 0x38d2723c65701ba 0x81c504890b172e 0x2dd4604886b041a) (w 0x37426081970cb6 0x391c19a81bf0382 0x391206ece45139a 0x1f4a06ec0dd0cbe))))) (q (q (q (q (w 0xa9c01e8393070a 0x205c44088a310da 0x122c25849cd9032 0xf40d087d29c6b) (w 0x12d40188b4e9c8b 0x350c1c94e47863a 0x11043618c330512 0x22a4455807d0b9a)) (q (w 0x2dfa361c86d111e 0x30ce0c6818900fa 0x2fcc6a1c4411215 0x390a724c88f1156) (w 0x390e0df81c1055a 0x325a02ec1a100b9 0x392e0df81c1070e 0x1a7c4b88bdb1a7d))) (q (q (w 0x223c09d85031ac6 0x16aa69fc8a110da 0xce4543864f09ae 0x37644798dd489af) (w 0x33da726c73f1206 0x97c1c94e4f8a06 0x1dea728c2a50136 0x1dee6fe8b8d0a06)) (q (w 0x39365d58e4d1c45 0x1c9c6f486b71ba9 0x388c39f87331206 0x5fa35bcbab1c9a) (w 0x38346ea4e4d8342 0x1cfc4818e0d9bb2 0x2eac35b8e230742 0x331c1f8877a9ca7)))) (q (q (q (w 0x2cf23bdcdfd1996 0x23b437387331462 0x251a518cbab0d3e 0x382c6ec8dd50276) (w 0x65c0818bab1462 0x4ec2678946967b 0x37f45c68c570a06 0xe3c12d4947832e)) (q (w 0x381434e425b870a 0xe141c1877a8d3b 0x1a744c382890722 0xc6406a81cd0342) (w 0xe147194e0b8636 0x187c3c88a869c67 0x15dc31046138c26 0x19242be47918c9e))) (q (q (w 0x15e45f84649895e 0x1e4430886490956 0x1846309831b1a02 0x192618a84ab0b05) (w 0x192418e85790969 0x187430a8a870c9e 0x37a2308c6130c22 0x354518869d00fa)) (q (w 0x65c081831b1c16 0x1f4518818c8c27 0xc5434e85af15d2 0x19260cb810301aa) (w 0x1e461538dc90725 0x382e1c280651c99 0x388c706c3a11c19 0x1ade5d586b71462))))))) (q (q (q (q (q (q (w 0x12243f387911c16 0x15e427283af091a 0x12d425889690786 0x187c5118649063a) (w 0x184c16582d30c3a 0x195c69f81030c22 0xb4e32a819701ba 0x12b618984ad0b05)) (q (w 0xec425985791255 0x71c56982a709ca 0xa940d080a08c23 0x146c20f83a70416) (w 0x7bc0d780651c16 0x251c06884ad063e 0x11ac232861b167a 0x195c69f8103089a))) (q (q (w 0xcbc32a819701ba 0x28c2235c2d30672 0xa9403e818d1c22 0x65c081869d0ef6) (w 0x13942458620895b 0x12d425883c30af6 0x34fc081846b063e 0x12b406a819701ba)) (q (w 0x1954169832f0672 0x383429f446b8cae 0x38445d58a31167a 0x158425b87e7054e) (w 0xc3c2d7857f0962 0x354235861d0c3e 0xb4c1978339095a 0x65c06e86571a7e)))) (q (q (q (w 0x134c39242d38caa 0x386c54384d7054e 0x264c52f82cb0c2a 0x34fc133863d0672) (w 0xb4c0cb80dd0cae 0x12b406a8e4688d7 0x99c52f82cb0c3e 0x65c06e86571a7e)) (q (w 0x15ee23582d30caa 0x3441c2825b1929 0x11342328b3d128e 0x27bc0028da913b2) (w 0x34fc0818267063e 0x354169819701ba 0x11ac2bd832f095a 0x2cf212dc6570caa))) (q (q (w 0x5f44818bab1c1a 0x150c13182610e7e 0x1e74153843b1312 0x68435b4613832e) (w 0x184c22582a5013e 0xeb424684890fce 0x12dc6d484e5075e 0x2d3c3468025078a)) (q (w 0x96c30f84b50962 0x15ec19784ad01aa 0x40c32a82d308d6 0x65c06e86571a7e) (w 0xb4e70f8e4a84b7 0x96e12d846b866a 0x6841ca83831889 0x38e43e944ad9c66))))) (q (q (q (q (w 0x2fcc281853f007e 0x205c440886d1032 0x15ee0cb81031142 0xe410a83e90965) (w 0x184e03788fe842b 0x6d230dc3ad09c9 0x96a30fc0f901f6 0xf9468b425b8cb2)) (q (w 0x23cc281869f12c2 0xf9643688a1014a 0x207440a8e4f0e61 0x12b40cb8df08c93) (w 0xf9465483391326 0x3740cb81030cb6 0xce41338a5f1a02 0x1b0c2cd8b0e87cb))) (q (q (w 0x12ac5f8468d8672 0x246235bc59b1526 0x2054007822300fa 0x2d0c3e8477b901e) (w 0x21ac44d8e1516fe 0x23fe6f089870f3b 0x226446d8de50fb9 0x10ec09288fc9233)) (q (w 0x14fa47ec42909f6 0x23f427e89ff0c26 0x12a4570840100c6 0x30a417c8a87096e) (w 0x100606a81c50bc6 0x254413b8a051bb5 0x1f40c686a30d0a 0x100465a85850f3a)))) (q (q (q (w 0x12b447f82891232 0x2b5401c86b70ef6 0x297c4c9868d1952 0x15340e6833904ce) (w 0x354680802d0cc2 0x14540958b428803 0xb41f284008953 0x3740cb81031a02)) (q (w 0x21b21f2c0d504b6 0x205c44088a31c8a 0x2540d08ba88803 0x2b842e285bf00c6) (w 0xce44c98583037a 0x135a2dfc65b150e 0x12ac2df84d78562 0x16fe543840101f6))) (q (q (w 0x1cfc06389031ba9 0x12ac2c184d6818f 0x2a1c2df854d0802 0xbac1778afb13ca) (w 0xacc05e831505b2 0x96c06e819707ca 0x2e743c388e487cb 0x14fc70484cf173e)) (q (w 0x31c41b48d2e89af 0x68471c8acb1bfa 0x16fc5d584d68b7f 0x1b9c4b889610e66) (w 0x1f40c6869f11da 0x135e0cb81030d3a 0x38122dfce2918ad 0x17160cb810316ea)))))) (q (q (q (q (q (w 0x40c32d8b750d39 0x184e1f280d5032e 0x37c234ec3851571 0x1dee06a819715d2) (w 0x37c23cecb751129 0x1b0c07c879d095a 0xb406a80dd032e 0xb630983190ef6)) (q (w 0x17142df8e391be1 0x96c1f280d5032e 0xb6016832f0642 0x38542a184411c2d) (w 0x1ccc71185c50c27 0x65c0818c3311da 0xf9406a82b10342 0xc5450d83951852))) (q (q (w 0xc4412d80bd05b2 0x166c65a402d805a 0xf9619c82eb186e 0xf942e2c2b115f5) (w 0xf9619c831b04ce 0x10042698a1d0969 0x1b7c4f28a870af2 0xc7417582ef0592)) (q (w 0x100619c831b0566 0x228c436803d0fa5 0x31425a88171102 0x386c16c85791c66) (w 0xf946ae8401196a 0xacc18e89930c7a 0x32d21f2c3390636 0x1712200c3390dbe)))) (q (q (q (w 0x210c00282d905d6 0x25421444d384ce 0xbac2f18afb13ca 0xb644b48063038a) (w 0x31427c84f515c2 0xce418d84b50966 0x7bc2bc868d0cc2 0x153420084d31aba)) (q (w 0x264c18d831d07ca 0x15e42fc43e58672 0x31413081f3096a 0xb644e68387000a) (w 0xac4574839305d6 0x99c18d831d0566 0x65c06e825b005a 0x37640c3835a89a7))) (q (q (w 0x86448186891bd2 0x150c71c85c90e7e 0x10ec2ba84d70806 0x177c4c485fd0bf2) (w 0xebc1d687e7054e 0x12c41ee84b709ca 0x2406282b3096a 0x196c2bd8aff063e)) (q (w 0xb41f284d3065e 0x374081819704b6 0x25c02a85c88807 0x9942fc838b0aee) (w 0x2c03082350bbe 0x12d202ac2b11872 0x111c2aa83b108ce 0x342ef85fd0bf2))))) (q (q (q (q (w 0x112410a8055035e 0xac461c832f03de 0x26242ef800680ab 0xac461c805503e6) (w 0x99c32d857b0806 0x37412d802d07ca 0x134c1978103032e 0x2fcc50388ac80ab)) (q (w 0xeb42024061915e 0x12c41ee84e50912 0x2406080c5096a 0x16fa10acaff063e) (w 0x2b7a11acc57099e 0x12c42bc84b71a7a 0x8d43088463096a 0xc84330854d0206))) (q (q (w 0x100e081832f042a 0x120447b8e190c01 0xa44ec82a70966 0x2e8411a80230062) (w 0x18410a840303e6 0x134c190832f00aa 0x96c01683e504ce 0x8e081819701ba)) (q (w 0x196c02ace391ca5 0x65c08185af18e6 0x233c01e87e2842b 0x100e43e888d1066) (w 0xc8410a8b4f00c1 0xc7c00282c9018a 0xb41f28aff063a 0x40c0cb80dd04b6)))) (q (q (q (w 0x288445042158046 0x31c711440597e6 0x30c41ca81a11756 0x3942063c1c5065e) (w 0xebc1d687e70896 0x12c4012893309ca 0x240628087096a 0x8d2043c31b05b2)) (q (w 0x31c043832100aa 0xf94011840504ce 0x65c06e825b005a 0x8540f7865b0206) (w 0x229c62d891080ab 0x31e4578bf31156 0x3852202ca0711c1 0x112e29f85430882))) (q (q (w 0x1f46f181a91be5 0x14fa138c27504e2 0x1b2449d84678c26 0xe4c0d0828904e2) (w 0xc6c15982eb072a 0x10147094271865e 0x2272269c53f0896 0x120450e44d7940e)) (q (w 0xc406389d90966 0x85402a81f3000a 0x96c01683e504ce 0x8c081819701ba) (w 0x133c256840280ab 0x21c0e482710592 0xc7415981cd03de 0x8c1338e490636)))))))))) (q (q (q (q (w 0x37412d802d07ca 0x384a043c103032e 0x242471184d3099e 0xc8419782351c72) (w 0x37401683e5010e 0x8c12d8103032e 0x145402e87d2810f 0x93a063cbf31412)) (q (w 0x1f6a0f7c9050a2a 0x145410ac24f0ef2 0x1e5c5af88f51bb6 0xa2448484030a7e) (w 0x12dc1ca83930342 0xc416c84b305d6 0xacc0e681f3000a 0x99c0cb831b063a))) (q (q (w 0x14fc0f78e12800b 0x384c5a188de83df 0x133c4788b9d0256 0x38e448481ef1c12) (w 0x14190832f046a 0x8c02a80c7010e 0x65c081802d07ca 0x226a002c25b01ba)) (q (w 0x10fc4b5402396ea 0x231c44d850d0ce6 0xb620788891056 0x224c409887f1a69) (w 0x150c0168441088a 0x227a016c9090a7e 0x288445e40559a86 0x31e0e08d90810f)))) (w 0x138a002c46b0009 0x2fc424583dd0d6e 0x166c69d8a930636 0x138c3391b02)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,6863013005831962877977),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,11677712430),(13,6494033124652764741768),(17,72539681670914467065749526),(18,109412682498185),(22,72539017561097968480763910),(30,247607957310040695734148522013),(31,58654092088313072830302890218636943385),(42,9150125554643937984544),(44,15906463915),(45,7453250304037310546059),(46,117660227706966),(48,74962330004092573704699960),(67,1117012562409095200),(82,3357667741823068790806),(90,8117414157133615882380),(99,8929264565456276480169),(105,116560246309013),(110,6751931717174578896921),(119,118477903405421912725274630),(148,123615100178952994481725446),(160,1338782645162543749576811622776838),(162,1825580289944514897476308764278790),(170,68916815309192502525001883),(171,119859250954395),(172,7822338331537795268742),(178,132503299317935),(179,75264524651093524567433384),(184,8154433759264942268552),(201,86441664338046867269173273),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,194621209362531),(232,2089335797133173826439968242941962),(233,13208413748962376736809),(238,9187568545176003158217),(239,10847144907794660253702),(241,1121523315976298665),(242,68915671629080378624761991),(247,871584749986650565438060560416),(248,819750800968704134),(249,1035923583082487942),(250,1035927981128999046),(254,931039717331005828323848421448),(255,2028384577127457100133599765872650),(261,109962371203209),(266,931004058040897553765512183836),(276,10994520702001000833034),(277,10994736874783114616842),(278,10994736881380184383498),(282,614091406139237879451667071001),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(295,1089956879851757596),(296,1026919682966642856),(301,8965941830234851762201),(312,75264524642109965416718488),(343,132503232192542),(352,522480785271013458),(353,14757656497436332810258),(354,11289920813158069854226),(361,12483756201),(362,851282596369686674),(363,1089971177462849682),(364,1089973376486105234),(365,1089973376620322962),(379,8523422686684984516783),(423,4243215057748501389391),(452,262466865186225991416331493382),(461,132503769120928),(466,14794739153262386675778),(475,4549806655356813774616205968754182542806499338),(479,12027664488512367419398),(480,12027736550504451858438),(484,1040455773099180166),(492,12322848430735546228806),(495,1049465171511795922),(496,1121528813870252208),(498,338961450373108526428684467622601768042527),(502,2028466290842674116885172300431366),(503,106696891032379381192032336),(505,232759023588511171590498803726),(508,12175256455500821782538),(509,12175328513094859710474),(510,12175328519691929477130),(512,1121529363692970134),(514,73148867068837579526438968),(521,32342123337914710390710286),(523,136354072559709),(524,1026942225639629000),(525,1121529912375042229),(537,1040432681274704047),(548,132506654941360),(549,12987210451562110058528),(551,102816686669997),(558,12470404365078758055954),(559,12470512453119216607250),(560,12470512453668838203410),(563,12987588777570309177376),(567,65894427117316265315844242),(575,1049465169229701263),(588,28413151371728746969301023),(595,3984920102270660771869),(596,4169446078257234698269),(598,68915560876549545229697158),(605,122408203798455938494070850),(609,27506272499040244306853919),(616,2434136767347830231678982132613144),(617,7140022271893740764299452895133728),(619,8928769118913287536696),(622,1121521666105114777),(635,133055739748507),(647,15052993575241854238749),(649,3468397745861227175958),(651,1026942225773822109),(654,14832844956),(655,4169446102999266689103),(657,34155401422926848578674702),(676,194620672491619),(677,194621209395299),(678,16242262243),(680,15705358563),(681,16242229475),(690,16711983320),(692,117660227911766),(714,13282160193960348811304),(715,13282196222757367775272),(716,13282196226605859799080),(718,1010267275345448851108805279782),(725,1080992019110232232),(726,614091106010991057464523587752),(727,9150666051479267508390),(729,247605237042488134778759692312),(730,7708172336237054321208571025776666),(735,614091406139237879451667333176),(737,828762946549137542),(748,1711418441103540269),(749,2271899778577775247328590166507564),(753,131957302050988),(754,130307833176236),(763,9187573052624927908041),(765,1085495067505197165),(770,132502963200081),(780,134704335896755),(781,1117012018358452376),(783,1022435325195247754),(795,136355885498580),(796,1103514964042612871),(797,136355885252788),(804,39881261800361276607525153246065975318),(824,3539038),(825,14351864145614343323654),(826,4280153591239116816464),(827,14499438098204019736582),(828,14647012050793696149510),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,3481969),(835,51683221176352),(836,3547451),(837,3121439),(840,3350799),(841,16624574905800796888285198),(843,19109680913128763723264251317411110941),(844,96768767647783),(845,28413003748206322942918670),(846,1026924630164873355),(850,3514655),(851,117570471175457090184601610),(853,12685107230),(854,14647165183078376472610),(855,14499591248083033849922),(856,3187043),(857,1425454),(861,3186987),(864,1247046469598402444110914919839952431605977935049799202810015844524104),(866,75263602219316446341030067),(867,3800452647788864684046),(869,3547439),(871,1765437995051483176),(873,13208332681419164295238),(875,3088695),(876,423369154989801494),(878,3547447),(882,96768768688143),(883,3416379),(885,1693419988129865753),(886,247606446115881701997610811420),(887,3350845),(888,80273610948675),(889,3187015),(890,2028448957264014187361744988487686),(891,3219787),(892,14647165200672710262850),(893,14942313105852063088706),(894,80273610948709),(895,15052993570294320398402),(896,80273610948638),(898,1035908187906162790),(899,193138595101796551330866741254),(900,1089951383434608754),(903,3383631),(904,102816686538909),(905,3514703),(907,3187027),(910,3383639),(911,3121495),(912,3449175),(913,3514711),(914,9187564041576107081901),(915,3383643),(916,2170450588126765901213887908495374),(917,492728548786953075409384194062),(918,3514715),(920,1080944184179867760),(923,3088737),(925,8560329705972183711912),(926,702641815480746012),(928,1116972981198831736),(931,35063091988392191935791142),(932,3449191),(933,3481959),(936,114861530189507708257435693),(939,3416427),(940,3481963),(941,63140682836628136580608174587552268354),(942,10551929453568162258970),(944,1666398390298755122),(945,36574175489444981777039408),(946,3022942),(947,108208048306936699987705926),(948,8412683683694915035271),(950,3383667),(951,208919893803116),(952,3449203),(953,1544798451580682290),(954,4169378540207890579470),(956,13872496542763753201752),(958,1697908742471024669),(959,396364600662482975),(960,13577330621536019390544),(962,59379936886844),(963,940939013525358918276846411805),(966,3984920108869676924960),(968,132506721910957),(969,1080992019110232231),(970,63778922938460),(971,3440734),(972,3473502),(973,4243174525351855054870),(974,8449032149964618457110),(978,810742502202212376),(995,75264524646614664354332844),(996,9187568552320681042089),(1011,1026919683100868776),(1012,470969905499491962500187657180306317983750),(1026,262473514573395310948597170186),(1027,12765561280205473407007),(1029,819735405792378934),(1031,837749804301860922),(1032,487304456093550977346198510397108112375842),(1034,80273610948686),(1036,963869287847886934),(1038,981864992377716826),(1039,508965588073840688),(1040,2810167),(1042,23879015370781403396653070),(1044,1085496168627699916),(1046,1085496168560664777),(1048,9187573055923462799573),(1050,96768634388637),(1052,132506721845329),(1054,423371354281426970),(1056,136901748301977),(1058,1540278906819895321),(1059,1666395090622799925),(1060,1711434386572542012),(1061,118210788769875),(1063,15975560463055398887450),(1106,2028404386284037923464322595741730),(1139,1504246261309063238),(1140,1504264403250921542),(1141,125359158403281),(1142,3383583),(1143,1117019161626460249),(1144,1117024659184681049),(1145,10551947470165694996502),(1146,3449209),(1148,1026940026482163865),(1149,8486484160886587252763),(1151,326709955935892085697117657055905026662422),(1152,3383390),(1153,3547423),(1154,544999332895195192),(1155,50033148035103),(1156,2891870),(1157,51682952740896),(1158,2892091),(1159,4243233078744483151910),(1160,4464634545523806421080),(1161,1855549574715605048),(1162,11142297321521979711530),(1163,3506270),(1165,101167351095319),(1166,1040450275608043655),(1167,963866538062061654),(1168,10551947470165694996494),(1169,11142315338119512449038),(1170,12765628834200219279389),(1171,136355885252793),(1172,1711434386102509621),(1174,13577348635934796931113),(1175,134702658117778),(1176,118211527385238),(1178,1288059732078305294),(1179,1044962122311065775),(1180,36574249217868434145509408),(1181,3514721),(1182,3481935),(1183,93693927983656080322551830),(1184,132503500562592),(1185,28413114428670765200285710),(1186,707150362641645626),(1188,1562782060006162458),(1189,2580767),(1190,36574249217867883987034141),(1191,2028448957264014187371642338213922),(1192,3481903),(1193,1292563883072208918),(1194,26296202859679909463449626),(1195,3800452647788931833870),(1196,792729753295634571),(1197,103365838479520),(1198,1117010367546597430),(1199,391856603189739542),(1200,3416445),(1201,1121530462063755417),(1202,297135834677144667480610062360),(1203,7896057741189812011054),(1204,824241204979908742),(1205,14315123807345938333762),(1206,132503769120943),(1207,119861331779735),(1208,3416411),(1209,262474119589653374185372729350),(1210,9187528005075795230806),(1211,423388948615282714),(1212,132503769030816),(1213,1040432130981970062),(1214,8929260079443331440723),(1215,13208413754460270542886),(1216,247614002861602096447494873094),(1217,1053905541636317214),(1218,886438216774040186073144147998),(1220,74962293209726508034556072),(1221,8633913992245169733770),(1222,100617059377294),(1223,1035930179346415643),(1224,423355959239426062),(1225,16711983288),(1226,8892357585753643548848),(1227,916177787583101432530488442964),(1228,11585037195888474447901),(1229,1116994424628682904),(1230,132502963200105),(1231,8892384587557446713513),(1232,95),(1233,8486484158686758821927),(1234,1855549573910167608),(1235,130307833036972),(1236,16616688732438838669006218255830958086),(1237,29922832695026112912244742),(1238,2170465435547780508135207559380998),(1239,13208332681418425950255),(1240,136347294523422),(1241,3416435),(1242,11142315338119445266446),(1243,571996609764109550677930729494),(1244,190221619118106),(1245,72844643649338126756028572),(1246,1085469777127088284),(1247,3121467),(1248,208914994790429),(1249,1589837195895308344),(1250,103915594293390),(1251,11585073225236054728730),(1252,761196307486441608),(1253,3948026603128125538351),(1255,10551929453568162258958),(1256,111230362982076266950041708),(1257,1657421977235587152),(1258,1711429987989159996),(1259,1657386792460615728),(1261,1026942225639637192),(1262,13318999609771288756258),(1263,100615380688935),(1264,9187523509179930837204),(1265,13872496542762007986201),(1266,136901815623840),(1267,136903694680169),(1268,1121515066820534441),(1269,1914089222441615402),(1270,1914056233065988110),(1272,12349341745),(1273,12148146336),(1274,6383294111765882896523),(1275,9150431837357522288792),(1276,1121529363693240532),(1277,7261870236196289693586831184281622),(1278,119311374540934),(1280,11744403471),(1281,28413114464699562219249686),(1282,1657386792460812367),(1283,544998783139381304),(1284,51683221241888),(1285,3468402267055859392543),(1286,481935743771099215),(1287,6107578442),(1288,136354006221005),(1289,1630365194696540234),(1290,103366442328217),(1291,1666466566462398514),(1292,134702523916448),(1293,103916131229862),(1295,86441664356061815668711446),(1296,6107627552),(1298,1657386792527913033),(1299,423355959239458838),(1300,1657386792527921231),(1301,130303940468896),(1302,1085494518957400233),(1303,12987052815128784871456),(1305,12349415584),(1306,10737918001),(1307,3407966),(1308,3121246),(1309,13355924648406880313355),(1310,1089990971155439762),(1311,51682952347677),(1312,102816686514329),(1313,6789122479188201341063),(1314,226507180834876),(1315,1855549574715605080),(1316,136905506881717),(1317,423370803921633306),(1318,1035946675981140168),(1319,12349472921),(1320,118761685926023),(1321,1693481565412073588),(1322,1040450275608019079),(1323,15637749920),(1324,1950088878576943126),(1325,12618090910408166268950),(1326,508965588745044048),(1327,8486331036855090659496),(1328,63777983397948),(1329,13208413754460270772294),(1330,12618090910408166268998),(1331,1040455771153162409),(1332,62128581705807),(1333,6678442016945235722380),(1334,1121530463808970968),(1335,1855534729697820704),(1336,1630361895557636173),(1337,7302553858654636807934968194465862),(1338,9187514494833447813320),(1339,1121530461929537689),(1340,67963555842068352477073370509482319890),(1341,11437373169657520209951),(1342,423371354281492506),(1343,12322934004626561294410),(1344,173180866756668),(1345,1121528814205984976),(1346,874050957662513207375844466702),(1347,136905573990583),(1348,12617777209),(1349,968374537145409671),(1350,990906829537255578),(1351,118761685827607),(1352,1072111691360620170398830813226),(1353,1121528813870399686),(1354,792729753094414482),(1355,2028466291749552967052931537059858),(1356,136904768684201),(1357,279807395206457740615961870370),(1358,132503701921952),(1359,1657386792460812368),(1360,9187564043226314358984),(1361,118761685434451),(1362,134706416525492),(1363,1558295504352436253),(1364,103366375219353),(1365,103366442483869),(1366,118211594076231),(1367,14462706768234112671750),(1368,282280555275775397087943393298),(1369,9187568547375093317812),(1370,6775131975356348764950071230414920),(1371,1121529364297220297),(1372,8412566572510404124811),(1373,16174743712),(1374,1121523863249158325),(1375,12617883808),(1376,299616854756740847033538379810),(1377,14020070494803673833564),(1378,113652604392412726822567977),(1379,1089975025887764626),(1380,1711431637659377756),(1381,16174776480),(1382,856719797112265680849350508615),(1383,8929206035155875692742),(1384,12987052815129657335881),(1385,1085494518957662409),(1386,1121523315976626377),(1387,104575551798932480008347677),(1388,8412544060560386654376),(1389,132506990485680),(1390,28413151322158912619364374),(1391,16175136976),(1392,1121521666105204940),(1393,972895730300936330),(1394,11745411214),(1395,7708053498225039626522321135951882),(1396,16174743709),(1397,1711427238203187229),(1398,6775141880085588885621298107613254),(1399,202317723664461),(1400,12617900189),(1401,118761684885527),(1402,9150548914451199721528),(1403,1121499123834822825),(1404,508958441114034208),(1405,136901815623856),(1406,299615645683329272013247643682),(1407,8929061901822569136274),(1408,136901546647641),(1409,136905572950073),(1410,100059182391311),(1411,8928908745346887942176),(1412,132506453704913),(1413,1040450275608289415),(1414,1085467577835462710),(1416,136901010129049),(1417,123615100291544634567647238),(1418,9187568538578664751284),(1419,136904768684185),(1420,12617973917),(1421,1711418439962665013),(1422,122407096840658888262115334),(1423,819754099772031030),(1424,1666398390298886226),(1425,132506722107567),(1426,132502896590990),(1427,1085463729074946190),(1428,1044962122311000233),(1429,1085496716772638891),(1430,100059182276633),(1431,101167217770653),(1432,851280396406726710),(1433,1049465169229701254),(1434,15532703509397612847192),(1435,131953609809974),(1436,940940819793613608618845503568),(1437,1040428282691272873),(1439,101716369547318),(1440,10551947455322220896270),(1442,117570471193471488694116358),(1443,9150670557827942441133),(1444,98416425255046),(1445,1711431637256339501),(1446,127008760782983),(1448,70730278001252019729547402),(1449,1040432681274695830),(1450,788210208669253766),(1451,8523413684433464967302),(1452,111829918476942290041921591),(1453,15369437304),(1454,1878064824006098994),(1455,423364756406353958),(1456,11437499272096421175334),(1457,132503702012077),(1458,128107534688406),(1459,1121528813870399654),(1460,1360184405452513322),(1461,132505111232617),(1462,1414162722278776874),(1463,1711431637659377724),(1464,13651113095330943262770),(1465,100949106390486919353589774),(1466,3468343696068628963350),(1467,1504264403250921486),(1468,8855139778501414682656),(1469,12617969311018801094687),(1470,117653515804697),(1471,102265051004955),(1472,1585318751786762269),(1473,163425616307353245215308726278),(1474,1089970077414260850),(1475,1026919682966675591),(1476,579413066993516285054074077322),(1477,70729134154481968390389898),(1478,837768498281513018),(1479,8412526042313250930856),(1480,98967590600734),(1481,12617908377),(1482,56826413423925238221193362),(1483,1085496168627437740),(1484,101716571013289),(1485,127008760971335),(1486,1116978479696125980),(1487,1117012564556595289),(1488,9150634525731381903510),(1489,837755298839748666),(1490,282281160255261575416230772770),(1491,100949253964441708053258310),(1493,14631010397),(1494,133049028091982),(1495,819711762869313590),(1496,56826413423925238221193367),(1497,8486321992267675230262),(1498,102816686710944),(1499,136901010202784),(1500,128650444644382),(1501,7969961829223346929810),(1502,1040455770549117063),(1503,127558852501670),(1504,96768768532615),(1505,9187577558973266985127),(1506,616567288431679170616388649127),(1507,6789226075725338370219),(1508,1585329197416046624),(1509,1053944579802652841),(1510,13577348635934797389872),(1511,972888030699503764),(1512,1121528814205984944),(1513,481935193277063182),(1514,14026014749),(1515,508965588342390826),(1516,981843547941068830),(1517,104576031423286146071388186),(1518,11585037196439035723823),(1519,58829979607070),(1520,599232500292505206097327055048),(1521,13355929156955920621615),(1522,14630494238),(1523,75264524655624065786445995),(1524,1121499123834814637),(1525,118761685573767),(1526,74959009283906837427200087),(1527,74962293182682366792278184),(1528,136904768684215),(1529,136353804386393),(1530,117657945448526),(1531,83571004612638),(1532,100617126486176),(1533,1103483076057931942),(1534,1855545176132223056),(1535,64986515114354246910296094),(1536,1053925882802675799),(1537,1089954680358510679),(1538,12617973935),(1539,96768768655499),(1540,8929061902373466046630),(1541,12349464736),(1542,103915124400158),(1543,136901614207006),(1544,15771516958),(1545,8929075413172348158118),(1546,128104850071694),(1547,1121528814071316649),(1548,100067639173174),(1549,65288783476248604570755208),(1550,75263159357832243644145800),(1551,1085496714558021774),(1552,13208386729564038815782),(1553,9150431837357253959832),(1554,128106460790951),(1555,8744810635517526139046),(1556,103366375415984),(1557,1589832798050156604),(1558,108202698242195238399959087),(1559,96768767614991),(1561,708157923277657112701946814486),(1562,599232499111751435999570624679),(1564,16175112368),(1565,1085497264380846223),(1566,614091105974070521880817033386),(1567,101167351849095),(1568,941349090889089185),(1569,75264635363083714307678375),(1571,75264635363083714307678358),(1572,792729752087707787),(1573,14020070494802264154141),(1574,9150675058121249792105),(1575,564555066033151200969620537478),(1576,1026919682966675598),(1577,8486529193589360418918),(1578,8486335540454650929254),(1579,1116991675178483832),(1580,833266548257185912),(1581,1089988765688963158),(1582,13355924648408021327914),(1583,1085495065357590671),(1584,981870491076845706),(1585,132503500611645),(1586,8412566580757278351528),(1587,846807205722264854221115834390),(1588,1121528810917257389),(1589,16174776504),(1590,968375087236792473),(1591,136355684065397),(1592,9150675030637351862389),(1593,124806650757288),(1594,8412557571359201657000),(1595,68915413320611904489603206),(1596,8412526040113757872262),(1597,102816686661805),(1598,134706416476340),(1599,1090003059340124272),(1600,1117012564825276509),(1601,1116992770998689846),(1602,136901815558313),(1603,13872496542763753201720),(1604,1012654900665982928595003260938),(1605,102816686538782),(1606,7651278878),(1607,12617973913),(1608,56630687883294),(1609,1026923531660058801),(1611,12617973929),(1612,20106946725783877926627040471493705762),(1613,102816082665614),(1614,96218677297291),(1615,1103498469489172659),(1616,824254950485901447),(1617,792729753094504587),(1618,132502896558222),(1619,72846414752939236207714471),(1620,968375087236792467),(1621,1040432681274720431),(1622,69823878640316744065187990),(1623,963858841077956742),(1624,544998783139414076),(1625,66528171753532),(1626,9187568547372878717108),(1627,9150103026200306221086),(1628,127005338452137),(1629,9187582063672540201140),(1630,1121529363692978356),(1631,1121529363625836713),(1632,1121530463204958380),(1633,11437499272096421175318),(1634,114911583010959),(1635,1053941280395296874),(1636,1026919682631098536),(1637,98967590600782),(1638,1035927975088218151),(1639,981870484633411611),(1640,708167594684214036332414230542),(1641,75264524642109965081100456),(1642,8486484121854260568154),(1643,264946977058585753522872246294),(1644,8892141388229699272872),(1645,69519950035413760782459014),(1646,963870386016215063),(1647,8633913996085943459883),(1648,118761685925911),(1649,70729023428980979902242951),(1650,85768014356507),(1651,6862891406993494630427),(1652,963872585039691799),(1653,69518842685763405895426071),(1654,6174670880),(1655,12987052815129657344025),(1656,8486529193589024817254),(1657,1035926881885814886),(1658,8560329705974532726935),(1659,279802862029813605686598426646),(1660,103365905481785),(1661,68915671629080378624622727),(1662,11437247068317056942099),(1663,14905496164052754554914),(1664,136901480038566),(1665,136904701575337),(1666,428),(1667,136355885498585),(1668,65894279435249244284600468),(1669,136901815607456),(1670,6774904233074746505169469876854798),(1671,13355951674954057474095),(1672,12617900192),(1673,232760536037143348928926007322),(1674,413),(1676,1824012830908153922),(1677,123314603015258981840519234),(1678,432),(1679,14020034461606460489761),(1680,1837523629790265410),(1681,222109000056931),(1682,34458149445222363031994434),(1683,74962256293718159898493070),(1684,123617129618052973334986786),(1685,113647956231743665536155704),(1686,1040455773099180183),(1687,208914994651196),(1688,6936696433977169445003),(1689,1914089222441812010),(1691,114855848921136460779577430),(1692,1657386792460812336),(1693,1121530463808970936),(1696,1396207697397170198),(1697,508958440845598752),(1698,30790016974870),(1699,7896039728446342111318),(1700,549957784193497929607120731413282958934050),(1701,12147990681),(1702,1103485825038254236),(1703,122406174417886809864421391),(1704,963870386016665623),(1705,11437526291494759424041),(1706,11812470841),(1707,6288294709540321106910483858055195),(1708,16617256657240110539194005292897812511),(1709,104576031414278396255363103),(1710,616567288431679170616388640935),(1711,13651108587333000773682),(1712,8633913992795529773222),(1713,86441553765684210439553055),(1714,73146875104243433854066857),(1715,66497856833793073716871316),(1716,12987624786577393942560),(1717,1116958681439920143),(1718,66497856824778177679360139),(1719,108202661326189092844003375),(1720,14955417426364607916704153666395979791),(1721,1121528813870096557),(1722,9187527987483609186358),(1723,1002758937318736161087940681743),(1724,74957828458048904767987734),(1725,1103503417291497651),(1726,63777983389756),(1727,819738700904062999),(1729,86441664446142054620454934),(1730,16617053857906804222867422093791944710),(1731,508963938806399024),(1732,284758551601764819940420280367),(1733,8855419025868774957083),(1734,981870485908709403),(1735,1032566825939955603658057932829),(1737,206716307021912),(1738,1121528813870317752),(1739,8043744286519219970071),(1740,136128068440738034159215693611858126782470),(1741,15827716260403152658446),(1742,423388397919535130),(1743,569521333742904006832356163752),(1744,6494015110253986824332),(1745,4908882930624119825314396183461919),(1746,4381530368342877992106098368331910),(1747,133051376877661),(1749,6863008500583537827867),(1750,73148609107194111763841193),(1751,4243174508307478405146),(1752,1053928080819183644),(1753,752152818038988842),(1754,131957099700302),(1755,1117010365801766940),(1756,8412526040113757782044),(1757,1080962878159519856),(1758,111829881506892948957519927),(1759,594245071879327059109264850984),(1760,1085496168627544240),(1761,128657491050589),(1762,1121529913448792245),(1763,156546505898354161178027518096747805097990),(1764,1085495066230128813),(1765,57496047686536682561383837842467463199),(1766,104576031423285595711201291),(1767,837755296490463263),(1768,108203104088588605979025455),(1769,12349284413),(1771,1085492316847087784),(1774,12550774944),(1775,16174743705),(1777,102258474082319),(1779,10551960980964509982742),(1781,544998783139151901),(1782,103365905457305),(1783,106394327265887858014289944),(1784,56220806419595459647758358),(1786,828754701151608862),(1787,10552217705386602651677),(1788,98967926145136),(1789,1116996073963126904),(1790,981883686357368922),(1791,6641625096038660710431),(1792,85772107784223),(1793,10470228001),(1794,136349643120718),(1795,9150566947541339070491),(1796,1116994972370542650),(1799,981870486982688800),(1801,136349911810141),(1802,10469744718),(1805,6789212565475876470904),(1806,16711491741),(1808,5050919226832315765689456015073430),(1809,106394622792095407073361952),(1810,132503433453728),(1811,62128514596943),(1813,1080949682677350433),(1814,8929075414271926919334),(1815,14020606488578863251516),(1816,136905372786896),(1817,12349448349),(1818,1103500120501665942),(1819,8929075406574271570034),(1820,1417373),(1821,7464226349788575595481029014847522),(1822,981888633891168346),(1823,36574286196926074264944721),(1824,16174776477),(1825,132503634903209),(1831,279802861992920117539179323414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2632f8ae91c1d 0x383a1eec07d0825 0xc8419782351c72 0x9c432f81970592) (w 0x1412d865d0a9a 0x31a46cf42c98206 0x31d2201c3391326 0x99c52f8b630f3a)) (q (w 0xc845ba84d688d7 0x3546bc846b0903 0x11ae1338403032e 0xc01884e515c5) (w 0x20640f983ab075e 0x2d8c18e82c718ea 0x242a018c40314be 0x2e8415383af9072))) (q (q (w 0xc841978061046a 0x65c081846b0062 0x14164840301ba 0x1a6a018c25b04ce) (w 0x22ac447807d0882 0x31d46498be880c3 0x1f4409688908593 0x240c0c6818900fa)) (q (w 0x197c5d5853f0e7e 0x3e41648d01095a 0x264c06a806101f6 0xb2418d446b8672) (w 0x11ac19c899309cb 0x31d4649844e88d7 0x13e632f8e0e89eb 0x1e7427a8319095a)))) (q (q (q (w 0x12b418985ae895b 0x35403080fb01f2 0xc40cb80dd08d6 0x96c002865d0a9a) (w 0x22546a188c8895b 0x15d618d855589ea 0x134a26bc4d7113d 0xcbc11a8e391212)) (q (w 0x11ac25685750642 0x65c06e825b000a 0x350c665446b8062 0x101447144ad9b76) (w 0x264c1648d00880b 0x1e7427a42c98672 0x35e4240826714be 0x7cc06a81970592))) (q (q (w 0x65c06a806101f6 0x11ac12d800501ba 0x297a030c2670062 0x7ce19c89931c42) (w 0xb26133855514bd 0xc8426b8d430809 0x96c0cb81f30592 0x99c018846b000a)) (q (w 0xf9c58a403180c2 0xb1c65a85ab0752 0x1f22030c33914be 0xdf427c41f3866a) (w 0xb2619a82ad0726 0x1f8428a8c2b0a7d 0xdf4555446b91ba 0x8c484844a8903))))) (q (q (q (q (w 0xb2011c2ab0902 0x33ec16789690076 0x35406b80d90636 0xcd40e181bf0046) (w 0x65c00280310592 0xcbc71c82348047 0x104c5ce8ae90642 0x2e7c0cb8e0500fa)) (q (w 0x197446f81030cbe 0x19742a68271099e 0x96c01180050206 0x102402486f4805b) (w 0x12cc1d98439086e 0x35406b80d90316 0x65c7028d7900fa 0x2fcc26684c9096e))) (q (q (w 0x233c419888d0206 0x245c3528713099e 0x99c01684030063 0x22aa016c023000a) (w 0x8d65fa88a11c9e 0x340431a8579159d 0x2fc44c98c750016 0x2fa2138c3390ca2)) (q (w 0x3e43248271054a 0x35432f82351616 0xce44c984e5096e 0x140c32f8b9e846b) (w 0x11a44b4427199ee 0x140c0a28b9f0076 0x1ccc0c58e230a2a 0x10dc38a870f1206)))) (q (q (q (w 0x36425884b30766 0x110413880d501ae 0x238c7028b0b00fa 0x8d45f9888d1066) (w 0xd3412d81970206 0x8c26784b7000a 0xc206ec02d01ba 0x99c01680dd00c2)) (q (w 0xb6011800504b6 0x8c12d81f30061 0x9c444f40dd805a 0x340c65688e301aa) (w 0xcd40e181bf096e 0x2f146098392846b 0xcd40e181c115ee 0xb406e82350062))) (q (q (w 0x96c0028023099e 0x31da002c1970206 0x2692011c00b000e 0x4ec448402d9202) (w 0x6340c4807d1bc6 0x3762c3802c8063 0x5e211acba310dd 0x2ba43e1425b8342)) (q (w 0xce450482718a2a 0x195c3fa42c9800a 0x9c2209c0051442 0x20045038a090642) (w 0x1416488030826 0x9c46a187fe84e3 0x3032138c0050fe2 0xb265748acb066a)))))) (q (q (q (q (q (w 0x104e4f28e1d1819 0x29a45eb85911a49 0x1ff4111844114ba 0x1fdc3f785670caa) (w 0x104c40182c90ffe 0x198c5fe444b8c06 0x161c4888a691202 0x112c3fd44818882)) (q (w 0x1ffc20988030902 0x112e00287ed0592 0x303457e89d30721 0x1d7c3bb80c70c82) (w 0x240419083290a1a 0x20044d88a0714d2 0x200c24087fb0896 0xb243ff84410826))) (q (q (w 0x40c13881911c06 0x143f887e50fde 0x297c30c8a4c8593 0xca62d385a50b36) (w 0x1ffa225c65b0ff9 0x2fc4328832915f2 0x1fcc26788030672 0x99c16484b70982)) (q (w 0x104a194c0050fe2 0x14543e184138342 0xb2426788030652 0x104c7014329800a) (w 0xb2426788030652 0x2e5a164c0050206 0x6fc15683298b3e 0x24ec71f853c8827)))) (q (q (q (w 0x197c5f24481922e 0x1fc2269c6230cd2 0x134c3c58685140a 0x16142cd87ff0b9a) (w 0x133c4018bf10ca2 0x19743fe8271096e 0x380a138c0050592 0x9c4269c1910e22)) (q (w 0x2c62138c2c90206 0x282428a87c30d56 0x100e0f9840289af 0x18410986ab15f5) (w 0x133c4018bf10806 0x134c26b44e5896e 0x99c32c827109ca 0x9c600282c90206))) (q (q (w 0xc8450386591001 0x133c16483391006 0x1413883391006 0x9c60d189e4800b) (w 0xb266a583851b75 0x134e6a58385198d 0x1cfc18d89031bed 0x145401e853f0566)) (q (w 0x209c46184d30fba 0x340226bc877110e 0x1c272c00d035e 0x352c1c2800b0fce) (w 0x15560d18b1089f3 0x15d601784ab13f9 0x15ee3d283831c05 0x1ef425481a10f3d))))) (q (q (q (q (w 0x1eec1ca83930562 0x24341ac45c58caa 0x1846281813b0a7e 0xda430886570f65) (w 0x1eac3dd82230b8a 0x18422e2c655000a 0xe1471e8b8d0446 0x135c70783691a96)) (q (w 0x135e32a85c5191e 0x135a2e2c9cb1719 0x15ea26bc2d30cae 0xe541cc825905a6) (w 0x347c4eb457b8322 0x88c548876b0f1e 0x352c26982c9171a 0xe6412c828906d2))) (q (q (w 0x36ca308c191072a 0x1f3450d86138446 0x184230cc3870fba 0xaac0c883990562) (w 0xa2412c857b0c32 0x6440ca83950732 0x135e32a800509ae 0x18460cf869d0721)) (q (w 0x1f8a30cc0d51321 0x18d647188df0952 0x192618d80d51be1 0x1cfa346c3870721) (w 0x126429f83e5109e 0x1ecc281813b0af6 0x30ca1f2c0050f56 0x1cfc18d890301aa)))) (q (q (q (w 0x2eac1c3853f05d6 0x27941cc84f904b2 0x196c1f289930346 0x1f4a34dc4d7018e) (w 0xc6c63680d50f36 0x1f846dc87d505d6 0x27941cc84f904b2 0xf9434d8191032a)) (q (w 0x196c26b80c71326 0x1e7c3448d8e87cb 0x2ba439f87330e6a 0x1ecc281857b0a7e) (w 0x24e234dc7ab0f7e 0x38f45c283690a06 0x1ade6a58a15070a 0x1b0e3e6812d10dd))) (q (q (w 0x135c0028ddf0d35 0x140c240469b8cb6 0x1efc3d986250903 0x315a364c7c10f7a) (w 0x192235bcd4b0d6e 0x96435b838705d6 0x1b240d183950732 0x120462b4649800a)) (q (w 0x352c1648e3d18e2 0x1f8c65887e08903 0xda412c84811756 0x6440ca83950732) (w 0xf9434d86c90c92 0x135c06380050cb6 0x2fc467a840087cb 0x15fa240ca930b36))))))) (q (q (q (q (q (q (w 0x16143c88b9716d2 0x19c43bb86cb0c82 0x12043e086251202 0x1eac3df87bb0446) (w 0x42c4f246498a9a 0x2fc465a840105f2 0x184a200c59b1a76 0x30245c68cc70512)) (q (w 0x352c50a83850732 0x377c3244613833e 0x19261f284d7000a 0x68434dcb2f0f49) (w 0x1eec254879f1c66 0x285235bc7ab0f7a 0x23fa27cc99309f2 0xbac0e6831b01aa))) (q (q (w 0xa2415283871436 0x9c40d186c98732 0xf9432486b709f2 0x9c626b80c7000a) (w 0x1b7e1118a910ce1 0x1f743e683690512 0x6440ca83950732 0x192435b84f904e2)) (q (w 0x1426b80c707ca 0x68c364839484e3 0x1432486b70c26 0x1b2626b80c707ca) (w 0xa246588539103d 0x1f8c3ee87e106d2 0x6541ca83990fbe 0x9c430986c90322)))) (q (q (q (w 0x141f286490d6e 0x2fc2138c4d7018e 0xf7470243e58b36 0x1ecc2bd8ae9173a) (w 0x195432b8ddf0f76 0x9c425b83e5000a 0x2ba434b8b9c87bb 0x1eb43df87b30af6)) (q (w 0x196c6ef87b50f46 0x9c425b83e5000a 0x26645ce43dd87ba 0x1eec338868915d2) (w 0x12dc1f280050f56 0xf766ef83dd04e2 0x38cc0d08a190f49 0x388a26bc0c70ca2))) (q (q (w 0xa2471d85350a76 0x1e9416e83830722 0x1ccc3af8e330342 0x135c3e084c71202) (w 0x9c425b8655018e 0xf743de87ad0f46 0x33dc3d744d7800a 0xf4159831b01aa)) (q (w 0x135c700879f0a2a 0x1e8c3d687ab0f7a 0x135e1ee80050f6a 0x2e1462b85031961) (w 0x352c32d83691c7a 0x13e4719819f072a 0x35322bdc655018e 0x68c58889e504b2))))) (q (q (q (q (w 0x15ec25b86510c27 0x227a324c27109ae 0x1b266d18b75097e 0x35436481951b6d) (w 0xe1c175831b18da 0xe541cc865b04b2 0x34a2bdc1a30af6 0x31b4258811f090e)) (q (w 0x19242bd40d381ee 0x121e13884d70caa 0x194435b84f90c25 0x9c425b80051a06) (w 0x1ada26bc48707ba 0x141ee848705a6 0x331c36f8b8c89f3 0xe641b482890556))) (q (q (w 0x38cc0d18d4b142a 0x184e31a887c8af7 0x22ac3e984a910d9 0x34c30984bf1152) (w 0x12dc27c81a30af6 0x135c24383dd04e2 0xf76144839084e3 0x121e4c98bc51811)) (q (w 0x1e7c01e891b1bcd 0x1eb43d187b51c02 0x38cc169869a8953 0x245c35284a90342) (w 0x361a169c0050f56 0xaac34644a98b0e 0x302226bc1c1037e 0x28cc27cca5f186a)))) (q (q (q (w 0xe522bdc1a31a96 0x135c52f84f905d6 0x68c32a857b0c27 0x15ee138826705a6) (w 0xda426983850b89 0xaac52f82b3142a 0x67c1338d4b0732 0xda41ee8bcc89a7)) (q (w 0x173448089cb0ebe 0x36ec6638b8d1182 0xacc1658e1b0fce 0x134a1eec26714be) (w 0x134e169857b04e2 0xe541cc825907b9 0x68c26b81a31bbe 0xb4c2bd827109a6))) (q (q (w 0x236c63f8b7087bb 0x18945b7457b91c2 0x171646a88d711a6 0xf7426981a30c25) (w 0x9c6138826705a6 0x28541cc82ab1819 0x9c400287a1033e 0x33945ef8d1285a7)) (q (w 0x19543fe86570fea 0xb4c3e1851506e6 0x1fb432a87fd0446 0x303450a43dd84e2) (w 0x31c13880050f42 0x112c3fa44d387ba 0x1cb4344878713aa 0x240448b86710f06)))))) (q (q (q (q (q (w 0xdcc40084010ffe 0x1f0c28a8373196e 0x1e841ee880109a6 0x100613887ed000a) (w 0x6446ef84d70b55 0x193c25b84df0a7e 0x19b44018623150e 0x1f0c28a83731962)) (q (w 0x2404399878305a6 0x1fb420083dd1002 0x9c600282710f42 0xcd41978e390f49) (w 0x14138833705a7 0xdcc111883c87bb 0x32c432a87be8803 0xdcc09584010f76))) (q (q (w 0x1f041ee879f0a2a 0xcdc19c87a10f56 0x36e2138c00504e2 0x23cc3ea43dd8556) (w 0xdf458c4401943e 0x134e13883390897 0x14545048b010f29 0x1ef42e684d30f3e)) (q (w 0x1eec32c854d0902 0xce400282710cba 0x134e6f787ae8903 0x240457d873306fa) (w 0x1964201806115ee 0x1413387c10902 0xcdc6ef448184e2 0x2404399846689af)))) (q (q (q (w 0x37e467b8e2e88cf 0xe6406a836906f2 0x13d40d1831b072a 0x210419b865f1756) (w 0x9c432e89010f06 0x210423384b71a06 0x17343ca44df84e2 0x384c6e989d489eb)) (q (w 0x237c48087831482 0x2d6c26b84df11c6 0x9c424083370cba 0x137e7098d6889af) (w 0x293a309c65904e1 0x99c201806115ee 0x227a030c271066e 0x1a1c6ef88e30882))) (q (q (w 0x290430980611c26 0x135c240833704e2 0x1f041be89e480c3 0x36e2240c1911c02) (w 0x2c441bc837b15ee 0xcdc420899313ca 0x135c52087e289af 0x6440ca8481066e)) (q (w 0x186138800500c2 0x388a225c44b04e1 0x24041b4873318d6 0x145432c87bf1962) (w 0x18f4138844b0f3e 0x1eca225c061000a 0x184c3df86970cbe 0x1ed41388e390f3e))))) (q (q (q (q (w 0xcd43d287ad0f46 0x112e002844b065e 0x38040c882d30e21 0xb4e13880050896) (w 0x12fc6d181a301a5 0x18432c8a09096e 0xcdc520865f1756 0x15fa030c27105a6)) (q (w 0x2b0a069c1e70426 0x1c2439e800f0a2a 0x68c51941e78e62 0x12063ec8db88897) (w 0xf7226bc3371481 0xe541cc837906f6 0x65426b83dd8fb2 0xb4c19b80610322))) (q (q (w 0x29041ee406184e2 0xcdc0d18c8a85a7 0x1413880610f42 0x1860df89ba800b) (w 0x9c624584ab09c5 0x22a21eec9d51171 0x37241cb44d79802 0x3743984613854e)) (q (w 0x191a31ac7050e82 0x1ddc709843b16d6 0x19264808a091216 0x1f8c47287871179) (w 0xe144bc468d90fa 0x1a6e0d38cfe8d2f 0x37e217fc2ff1afd 0x15944f046b78556)))) (q (q (q (w 0x1b7e4608c528d93 0x2e9a382c52f16e5 0x149c6f347118a56 0x14b62968dcc8e2b) (w 0x28ba3b5c1c1197d 0x169c0b3477b8a4a 0x1e2e61c898882cf 0x7fa0eec3ab03b9)) (q (w 0x156c2ed41ff8352 0xfce29883f28bb7 0xb4a298c1ab1149 0x149c56e42d38346) (w 0x1e3e2948d0c8a4f 0xf23c8c52519ed 0x6ac4d4403d832a 0x1c960e387248f37))) (q (q (w 0x2dd23cec5211405 0x14bc6c445338a66 0x1f2629089428a5f 0x357241cc9931789) (w 0x14a46e548439326 0x1f1e61c87c68a53 0x2f6a427c52515a1 0xf8c0ee48a58a56)) (q (w 0xf8e61c899483bb 0x35f2154c2a90e49 0x6543ce45218a42 0x1e760ca87c88e4b) (w 0xeda295c52b0fd1 0x17344e043b78a4a 0x331c6dd8c710902 0x238c2bd88d48a4b)))))))) (q (q (q (q (q (q (q (w 0x1f2612b8cc88af7 0x36b23f4c2ab17f1 0x23de5d081c1066a 0x34e247ecc910ff5) (w 0x131448248ff8b0a 0x1e946388c571032 0x18d65f686349213 0x243618c820714bd)) (q (w 0x246619083351211 0x246e1c1838518ad 0x24ae1bd837918ad 0x24ce1bd83791709) (w 0xe424a1c38318ad 0x2c27249478706 0xde457b8e1b000e 0x96419c89930c7a))) (q (q (w 0xbe40b3864e89cb 0x22d20b3c33905d6 0xaac1c849698772 0x261e2e68bcc92f3) (w 0x24b449485571749 0x18d2494c5cd1a1e 0x2064003800b001a 0x262614c86b28c6b)) (q (w 0xd7413e8c3f195d 0x302418c831d059e 0xe4c0e086b303c2 0x262619a80051312) (w 0x6ca4cac1a1070d 0x30143594999859e 0x1ccc0f749a5800a 0xc840c881a11202)))) (q (q (q (w 0x7be4d2833717e6 0x21b24d2c1eb0b5d 0x2fcc70749a9897e 0xb0e00082c29377) (w 0x27360168a071899 0x1de43bb871d18cd 0x21d467484c50c4a 0x1eac436887b10f2)) (q (w 0x312c3df471d90fa 0x1894235486d8f3e 0x17145f98b791222 0x6440d189010f06) (w 0xe145f984ac88d7 0x644235819f0706 0x384c3c2446b86d2 0x238c46f85cd1236))) (q (q (w 0x852235c36908d6 0x8564808777147e 0x1f7c28a803f0a7d 0x20ac44487bd0ffe) (w 0x6445f9871d042a 0x238a01fc1a10346 0x246c480873309be 0x644235865d007e)) (q (w 0x7ac50d8c12807f 0x14359803f042b 0xfe0f7838b1312 0x1e2447a877919e5) (w 0x1e942e684c50cd6 0x331c40c8c711b76 0x11ae1b4837906f6 0x12b619b896d0025))))) (q (q (q (q (w 0x1aac1ae8619062d 0x7844c6827f00de 0x140098c3918ca 0xe341c5803f0322) (w 0x16b43c5431783de 0x137e709878c86bb 0x28fc3c1824f0cd5 0x137c0c885cb1202)) (q (w 0xda40c8878b0b96 0xc5c4de8bf3071a 0x68401f81ef0716 0xe2c0028013042a) (w 0x16fa01fc1a303de 0xa641ca8321065e 0x11ac49541ef8526 0x2fcc14c81ef0cba))) (q (q (w 0xc8419a85be83df 0x27cc1cb839906f6 0x2cd20f7cbf303de 0x31c436f8789097e) (w 0x259c6dd852518ae 0x31ec14c83790cba 0x7bc19b8399072a 0x16ba0f7c34d0d66)) (q (w 0x7ac2a68bbf14ae 0x1d8c66342158cba 0x31545f9865d1b76 0x83c62c82890526) (w 0xe5c5548321065e 0x8540f7837d072a 0x7be00286b3007e 0xa64190832f1211)))) (q (q (q (w 0xcbc1ca42158526 0x26942af8c7305ee 0x275217bc2930532 0x1e0c4e688df1c26) (w 0x26ea18bc901080a 0xda418b865b1c06 0x7ac13f431797e6 0xc8419b8253062e)) (q (w 0x27cc1cb8399070e 0x244436f4317853e 0xe0c6dd8c5718e2 0xc5c5f98215072a) (w 0x85617b82930532 0x31c436f84bf1221 0x247c6a582c918ae 0xa4c17b82151552))) (q (q (w 0x246210ac3170532 0xe5c1cc8385066e 0x7bc18b821513e6 0x7be01f80050d66) (w 0x336210ac9cd0809 0x389400982a113e6 0x9841298c3c8593 0x71c15383970026)) (q (w 0x1401f81ef0592 0x7be14f8012807f 0x684323877d0f99 0x64443c88750b0e) (w 0x6843ed431790fa 0x644233438b947e 0x22e2233cbf30342 0xe2a235ca210cae)))))) (q (q (q (q (q (w 0x68c233438b8322 0x18d412081b688cf 0x22144608a091a32 0x18bc2c985911046) (w 0xcd457a864701ba 0x364c6058321065e 0x1545f989010eee 0x2fcc23380050026)) (q (w 0x1565f9803f08d6 0x230462a88350c69 0xc84197833501ba 0x246a235cbf31816) (w 0x380c2358dfb0fd2 0x15423380050026 0x38e44f98dba88d7 0x11ac715829f0fd2))) (q (q (w 0x119c002801300aa 0xa64149894280ab 0x36ea235c399072a 0xe5414c82930706) (w 0xe144ad44df8732 0xe5c6038b8a8b5b 0x302a17bc2f703d6 0x119c17b8055066e)) (q (w 0x1432c80130caa 0x2fbc1ae4055807e 0x119e150896d137a 0xa840c88bf30c91) (w 0xcd45c7878b1456 0x30e42338321065e 0x8346b045bf8542 0x18be5cb835d0c33)))) (q (q (q (w 0x6440168585075d 0x2fcc190808717e6 0x1a5c1c2819112da 0x195c150862f0b7e) (w 0x195400286590026 0x3312043c03f00aa 0xa142fe823f04a6 0x7ac613827f180e)) (q (w 0x21c32c80130542 0xfc02a8655000a 0x119c1c2862e810f 0x196400982a112da) (w 0xa8421943af8caa 0x21c19b83af0026 0xfe002803f00aa 0x260202ac0050025))) (q (q (w 0x1492043c56f003e 0xc6c18e82c703c2 0x261c6dd45bf98f6 0xa6414486df198e) (w 0x1ffc4c287fa8c6b 0x4940c88a268c93 0x19241bc8367072a 0xc6406a81cd04f2)) (q (w 0x1d7c31a82c70636 0x31ec3cb87491202 0x79c11b8ca28e3b 0x149407d80f903c2) (w 0xdf41bc8c7b0b7e 0x24043c1871d0726 0x24ac0f08c1283cf 0x79c14f839306f2))))) (q (q (q (q (w 0x18d20f3c055007e 0x161c67945258526 0x16fe6dd8c710c86 0x1ccc26781a109a5) (w 0xdec1cb8191042a 0x1ddc19083350b7e 0x1d7c0f3832f0a4a 0x2a3a269c0551202)) (q (w 0x36433c46358766 0x1af40c5818d014e 0x644025822900de 0xe5c50985b90506) (w 0x151c2e68241045e 0x31644018c571256 0x238c46c87c111be 0x134c4728833111a))) (q (q (w 0x1d5c0f3832f066a 0xd343388a371206 0x197432c805504ce 0x161c2a3874683cf) (w 0x36ec6388c751182 0x78462b8cc7170a 0xb1c159805518f6 0xb4407b831d039a)) (q (w 0xfc0f3833718da 0x81c27c41e78cba 0x1d9429244d39812 0xe2e477838a89f3) (w 0x15c2292c29f00a9 0x73418a80c5155a 0xb661758c0905b2 0x331c50f83850fb9)))) (q (q (q (w 0x18b44c0471d90ee 0x19ac207842f079a 0x642e689d514ba 0x287c1c187dc8e8f) (w 0x155c3a388770e3a 0x19242b785711322 0xc6406a81cd03c2 0x12542c382d90636)) (q (w 0x24043c186711206 0xb661b487970e92 0xc6423b81cd1021 0x151c15982b90582) (w 0x32c433585d10ba6 0x31fc46d857b10f2 0xb64470882b1112 0x1e0c4d987490b8a))) (q (q (w 0xda44808a370f2e 0x162c2c4894e85b3 0x87c71681cd0ade 0x16e4315862914e2) (w 0x1d2c3ac866b0cde 0x1e642e685470f06 0x236443e88df1202 0x20cc44688cf11c6)) (q (w 0x6441b482d911ca 0x79c02a83990726 0x1efa16cc525007e 0x190c10a8625099e) (w 0xcdc2c389010eee 0x23bc47882d90642 0xb6419b8321042a 0x11f4315894e8b8b))))))) (q (q (q (q (q (q (w 0xdcc575866b14e2 0x11f471c87e288fb 0x2234419858b0b12 0x9042a385cd119e) (w 0x1e643ac89010f06 0x15b4215889e88fb 0x1d642db847d14ba 0x1e642e685470e96)) (q (w 0x236443e88df18ae 0xcd42e288e511c6 0xb660f382d9065e 0x8d633786570469) (w 0xda4215cbab13a9 0xe641c986570342 0x11f62e68bcd0512 0x16260c884cf147d))) (q (q (w 0x16262c481a30f75 0xe642c481a10fb9 0x14009847d053e 0xb64480875f0f06) (w 0x24a41b88a9088fb 0x180c14481ef0446 0x140c45a41ef9046 0xe4c1b489d50cae)) (q (w 0x1a143ac878303de 0x234c3cc86711202 0xb640f3847d10ea 0x142c32b88b483df) (w 0x88c548447d95d6 0x68c47845898026 0x6843ef8191147e 0x7be0f785250732)))) (q (q (q (w 0x7bc19784f900a9 0xc84704831689f3 0xe1411a4317866e 0xb6418b839706d2) (w 0xcbc5c685cd09f2 0x8d60f381ef066a 0x1e2447a84cf0c8d 0xc840f387ab046a)) (q (w 0x8d62c381ef066e 0x6845d58aeb1739 0x14d44ea45258b9a 0x195c292839706d2) (w 0x240406e8a5d0f06 0xcdc19082d9046a 0x8d62c384f903de 0x8d43dd84cf01b9))) (q (q (w 0x8d60f783370642 0xe2c1cb838519e1 0x24043c1847d0fb6 0x230443a88d30b9a) (w 0xcbc16c81e7046a 0x13e40f78335066e 0x4c42da883c846b 0xdcc32b88b90a16)) (q (w 0x25c4480878311b6 0x38e43ef438b946e 0x8d443c8dbb0716 0x79c0f7832f066a) (w 0x195c64041ef85b2 0x162211ac7e315d6 0xe6423583690512 0x21f433881a1072a))))) (q (q (q (q (w 0xcd471c8c568717 0x8d41c5847d865e 0x173443e89010f06 0xb640f788e311be) (w 0xda465841ef83ce 0x1454009829f0726 0x79c3e6887b000a 0xbac14f8a5e846b)) (q (w 0x38b412c8207070e 0x21b216cc3950732 0x2eac29f84cf0346 0x1ccc0c881ef0cb6) (w 0x8d611a89010f06 0x1f7a16cc1e705b1 0x8d416c42eb9bd6 0xc5a11ac1ef0caa))) (q (q (w 0x22d216cc23503ce 0x25fc46b87db129a 0x12c4259844d0766 0x9fc32d81cd0626) (w 0x16fc00280130466 0x24043a584b70eee 0xfc16c8799139a 0xcd4197832103de)) (q (w 0xbaa16cc235071e 0x238443c87df06e6 0x225a16cc1e705b2 0xfac1d9843912fe) (w 0x73418985c90966 0xa0c13f826100de 0x4c1498233072e 0x1e6449e874b000a)))) (q (q (q (w 0x16fc10a84b70aa6 0x7bc16c89010eee 0xc8419a832f007e 0xc8410a88f1046a) (w 0x7bc32a8235066e 0x8d60e08d64842b 0xb661c282930725 0xe641c1829f09a5)) (q (w 0x79c10a81a1072a 0x133c2d687a485d7 0x6840028013139a 0xcdc1978321042a) (w 0x134a175c2eb066a 0xe6426f83178706 0xe2e0f381a1072a 0xcbc19a8e391b75))) (q (q (w 0x195410a82eb0716 0x196c346421583de 0x1e0c338868903de 0x79c51b89711202) (w 0xc5c1cc42eb842a 0x68423e846b072a 0x195410a81e705d6 0x4ac1ab41e783de)) (q (w 0xa642d741ef86e6 0x7ac18c84330c3a 0xcd414c8432842b 0xc5e14f827e85d7) (w 0xbac4d2854d0b8e 0xe2e02a81e703d6 0xbdc1c78c070c3d 0x187432c8215063e)))))) (q (q (q (q (q (w 0xbac4d2838b0a9e 0x79c01f805503d6 0x85625b8aa283cf 0x18217bc50b1895) (w 0x1a1a030c1c1066a 0x26c41c5c7950c0a 0x1814483438f9002 0x4b43f1824f0f2a)) (q (w 0x22ec312838a849f 0x2eac127838b917a 0x12b41af831a849f 0x305207bc0f7066e) (w 0x17fc5a08ba100de 0x10ec3528b9d01aa 0x241c48b8a21144e 0xe3c1c5824f01ee))) (q (q (w 0x197c15082671756 0x6440f3803f00aa 0x2a7416440f78342 0x15413381e701ee) (w 0xa0c47b8c5e81ef 0x119c61382570626 0xa84030878b0c5e 0x1d0417b8708849f)) (q (w 0x28e439e881d101e 0xcbc0f48ca90106 0x2e3c13f828302ca 0x93c32d85df0b82) (w 0xa84030878b1872 0x79c01f805501ee 0x8d619a823480c3 0xb22030c1a100c1)))) (q (q (q (w 0x8d43c580611456 0x154150826701ee 0x38d4310406183ce 0x17fc49883b108ca) (w 0x309c189830f1742 0x18bc19a8b470bc2 0x195432c83af0aa2 0x30e4133803f00c2)) (q (w 0xfe0f380550542 0x1f241298cc50bf9 0xbac219832f171e 0xfc0f5827f050a) (w 0x79c02a82a11872 0xda410c8354807f 0x1864d4887c80ab 0x15ca07bc2990731))) (q (q (w 0x11341d9860f13be 0x262a0f3c4b10966 0x333c3fa424f839a 0x8bc66442c999ca) (w 0xbde0f08c0685d7 0x1c1219bc29f0865 0x221c54d438b8882 0x67408d438f904e)) (q (w 0x6740ba43af8192 0x282410a84ee88cf 0x289c06a89170e5a 0x11ae25b8ce0842b) (w 0x183a23ec49302f9 0x357a256c1ab035a 0x28343fe44d388aa 0xa7417b44df8fe2))))) (q (q (q (q (w 0xa740f0827e85ef 0x14961e6857089f3 0x153e3fe88a50fe1 0x371a2a9c54718b9) (w 0x83c175458988b2 0x2a175c285050e 0x301a2dfcc5112b2 0x17942fe45c5839a)) (q (w 0x1f440f7886a8b93 0x299c063461d8fe2 0x2405d8b50818f 0xbfe17f8d508c3f) (w 0xe3a317c6d71985 0x6e42d7438f8b9a 0x36341ac41b9835e 0x19c61038c168c93))) (q (q (w 0x1a1e669859b0afe 0x123e241848f0c41 0x25ca346ca3513ad 0xf7445b46d78746) (w 0x1c1661385fc87bb 0xae01580270965 0x1c7642e80db0f6d 0x13ba26fc4df0fe9)) (q (w 0x1722277c9a10276 0x1c422e4c6970562 0xfc43878727159a 0x4ec10a47479342) (w 0x107c2478158842b 0x31cc0058adb0fce 0x85c2e4800d000e 0x30e44f985e5172e)))) (q (q (q (w 0xac471c8ae90342 0x29ba247c51d0caa 0x22e22e4c9a10e8e 0x1134277476395f2) (w 0x35439984b10e4e 0x2964d080a50a82 0x22423b2c3831a15 0x8564d087f1042a)) (q (w 0x4c212829f0139 0x24846b1851b00de 0x1cbc25889030906 0x68466b880701aa) (w 0xfc421d84410ffe 0x268428e84fd0b92 0x120e4d084fd0ec6 0x22dc46d84410149))) (q (q (w 0x13f410a84830ffa 0xd0c0b840a58caa 0x38e46658171806a 0x1fc40cb87af1a96) (w 0x28d44ea42158322 0x1d7c3c185f10907 0x282c3ff47638b9a 0x1d1c3b1477d9342)) (q (w 0x6441f8877d0882 0x110448087628f0b 0x26840c887851172 0x38e40b88cc68f0b) (w 0x1ff40cb87bb1a96 0x2940c882150f0a 0x123c28e865509fa 0x1d1c0c88762814b))))))))) (q (q (q (q (q (q (q (q (w 0x123c43c84410b92 0x294437886b10ee 0x29632c865509fa 0x28220b8c2230d65) (w 0x12dc27e82159342 0xd415580a08b93 0x1ebc71c8d4b1996 0x1fc42e48191032e)) (q (w 0x146c212841f0a3a 0x356c3ff47478912 0x110434647639172 0x1c9c3b189d50342) (w 0x258439c86850e66 0x13f425b853f0e6a 0x68404e468d9342 0x4c0378763853e))) (q (q (w 0x1ff445b8d631242 0x14fc39f89030d1a 0x1a364d084b709fa 0x1df645c83f10ef9) (w 0x1a144b0848313ad 0x110429e87390e6a 0x120e4d081910efa 0x1a342418a6911b5)) (q (w 0x123c3a384b709fa 0x147428d841f084a 0x120e05284890caa 0x21cc47582b107c5) (w 0xf8e2418659014a 0x1bc6f187630025 0x147428d84250eea 0x23ac1f883e310f2)))) (q (q (q (w 0x21cc437886b10ee 0x29425b84890906 0x268432c865509fa 0x2961568bb68027) (w 0x1aca1f1c9a10d8d 0x2524277442580fa 0x2cc472044838276 0x146e1b48aca891f)) (q (w 0x1ffa28ec2b113e5 0x27a45db468d9772 0x110445c46c7868a 0xd0c07b47359122) (w 0x1ce6174839481ef 0x1ffa1e2c3c50ed1 0x34423a3c7f10882 0xaac5db47638322))) (q (q (w 0x219c09681928ed3 0x26843e087e31006 0x1f4455387f08eeb 0x1e166da86688efb) (w 0x29823c4c07d07c5 0x6fc194478d9342 0x1ca64d087288653 0x1caa3f4c4c71561)) (q (w 0x268425884b3089a 0x204601a81228e57 0xf1e1e381ed0b05 0x20d60a581471029) (w 0xc1c0eb8ceb0ff5 0x26843cb86830db2 0x218c3c487fe8db3 0x354542478991aa))))) (q (q (q (q (w 0x268422087911792 0x23be083817490db 0x23c64d089531b05 0x1ff247bc9a112ed) (w 0x25bc18d490197b2 0x24265d6889e920f 0x245e1ab89bf1091 0xc7c54580f90361)) (q (w 0x6264d081889233 0x127a0c6c9a10319 0x26842a1449f9342 0x14fe4d0853e8a87) (w 0x63a0c5c9a10315 0x2684278418f9342 0x13b64d084ec89e3 0x14f22a0c9a10a81))) (q (q (w 0x2684251453d9342 0x12964d084a48947 0x13ca250c9a10941 0x268421a44f39342) (w 0x10de4d08436886b 0x264221cc9a10871 0x2684503491b9342 0x250e4d08a1e923f)) (q (w 0x1e5a482c9a11209 0x268451b47979342 0x1e664d087989293 0x2ad24a6c9a115d9) (w 0x268453c494f9342 0x25664d08a4a92a7 0x1e1a4adc9a1144d 0x26841ec47879342)))) (q (q (q (w 0x129e4d084a687b3 0x2b5a485c9a11215 0x268452e49679342 0x243e4d0890e92df) (w 0x2442160c9a10581 0x26840c949119342 0x1e564d087948327 0x29f24b9c9a119a1)) (q (w 0x268467749779342 0x261e4d08bd6930b 0x272a2dac9a10b69 0x268440f49899342) (w 0x26464d08d58903f 0x2d7a4d4c9a11671 0x268424c49bb9342 0x255e4d089568933))) (q (q (w 0x20f24dec9a11b39 0x2684711483d9342 0x272e4d08dae937f 0x372002c9a10009) (w 0x268420240dd9342 0x13d64d084f4880b 0x2e02200c9a10801 0x268401649cd9342)) (q (w 0xc64d08030805b 0xfa4e9c9a1147d 0x268449c403f9342 0x27664d08d429273) (w 0x144a254c9a10951 0x26846c145139342 0x34ec2cd8cba9343 0x27860138ca093bf)))))) (q (q (q (q (q (w 0x34124f4cd9b1a09 0x1aca4f7c9250e5a 0x169c54c49fd8506 0x7042d383451566) (w 0x280e39184a293ff 0xbfe66e82ff0fd5 0x1292483c9070c41 0xdcc43a4a078772)) (q (w 0xa40fa4a098fb6 0xd1419f8b8e8053 0x9fc23f82829417 0x224422a877c88ff) (w 0x1e3c4544a15911e 0x23cc673478f87e2 0x8bc1324a198312 0x18d631a8436943b))) (q (q (w 0x287e26484cd0dfd 0x166c32e8671177d 0x288e21986b28ce3 0x289e1998bfb0ca1) (w 0x17c2515c07d1139 0x1ccc3af8541082a 0x28ac4004a2f8886 0x28d6220889c9463)) (q (w 0x150251bc07d086d 0x287251cc43d0a02 0x30ea50ec38100d2 0x2d942d54a3f84c2) (w 0x98e131817c9497 0x19fa527c12b0315 0x12433f4a5781ae 0x29762a084351a42)))) (q (q (q (w 0x3fe001800901fd 0x2be23b80af0de9 0x976541825d07c1 0x1cca2efc5df17a1) (w 0x297e25f853d1a2a 0xe0c0b689c91709 0x28ac0c749c9870a 0x200406a8d050d4a)) (q (w 0x4341cc4a2b824a 0x2e12530c29f012e 0x33404b8e330556 0x2132533c105020e) (w 0x17c0288a611456 0xcf45c24a2b8f7e 0xa94155812314c3 0x26404b817f11d6))) (q (q (w 0x2272537c8cd14ce 0x341c17e4a799c4e 0x29e445d814f05b6 0xcf460e8123096e) (w 0xac415588e1170a 0x5a403580691392 0xd0c5304a798fc2 0x1a453c839114c3)) (q (w 0x3cc01089c914de 0x2ec5158709004e 0xe62010c7e10f7e 0x272603480f394c2) (w 0xb6a515cd090fc1 0x18dc17e80bd0cbe 0x1412d84891456 0x3341c18c1d1836))))) (q (q (q (q (w 0xaac048884d170a 0x1ac53089c9053e 0x368212dc7e100d2 0xe141c18b850556) (w 0x1f8412d8a6702ea 0x5dc475812284b7 0x18de3528d048913 0x33453549c9831e)) (q (w 0x3cc04482ab170a 0xe144778e329457 0x8412d8a2b00d2 0x65c0ca87bf0fc2) (w 0x22b2010c1911002 0x107c1d8893114be 0x45447280a10876 0x5d41a384fd0922))) (q (q (w 0x1a41c28e3302f6 0x2e1212dc8cd054a 0x96c53080cd1466 0x5d401a8e3691df) (w 0x96c53088ef0236 0x25e64bc8b8491df 0x28ae53080cd02de 0xd404889471709)) (q (w 0x29844778a2b0236 0x20040ca87e104b6 0x46a12dc0210322 0x5b40b483910122) (w 0x13f4534889c82d3 0x12dc5c2838302fe 0x238408d811f006a 0x25e20b6ca6115d2)))) (q (q (q (w 0x5a40b6816b019a 0x23ac050416994c2 0x38e40b4416d823a 0x840c881950fc2) (w 0x2002010c80104b6 0x840b4c7bf032e 0x96e049817e8043 0x2522477c5911931)) (q (w 0x24624494792c2 0x5dc08b80a092f3 0x86441e411780d6 0xe61f480389457) (w 0x1a02533c22312b1 0x2141754a6b8492 0x7a416781ae94df 0x160a53cc31d0636))) (q (q (w 0x18944f14a7d83d6 0x2a0e22a88f693c7 0x237a542c45509e5 0x1c6274a8b8a8e) (w 0x3322547cc1f0016 0x21e21a0c3490682 0x1cb44524349857a 0x9341238358914b)) (q (w 0xf7e1ef864c9523 0x8ea236cbe108d9 0x11542524a998cbe 0x100450c886e9537) (w 0x28663b887968803 0x10d2551c6850f31 0x2d744a4478f8f1e 0x13cc2968d989553))))))) (q (q (q (q (q (q (w 0xed44b885090a0e 0x130c4a48a0d0776 0x155c160450787e2 0x6b42de452d8aba) (w 0xe742834aab8352 0x2aac22a84c30a5a 0x141e1f889490eae 0x1292296c07d031d)) (q (w 0x2aae279818f0862 0x27a556c37d15e1 0x1ec2559c0850066 0x2ad63e983430332) (w 0x1743f981950fa5 0xcf45be87b080bb 0x1740c88379072a 0xe641be8ab4959b))) (q (q (w 0x2b3440c82ab072e 0x1760c8805d1bba 0x2e524f5c9eb0f31 0x140c29f4ab59a96) (w 0x2b3e2cf85fe959b 0x2b4603584470141 0x2af256bc4b70429 0xcfc6e24abd85e2)) (q (w 0xde41bd881895b7 0x2bb63ac879895bb 0x29162e68d151489 0xd1464b4af58c46) (w 0x2be632c856895ef 0xa6141802904fd 0xe52580c74b0f31 0x2c2e1cc82ab15ba)))) (q (q (q (w 0x346a587c5031791 0xf4c26480770252 0x274c48d895b19da 0x1ec417f87d30a2a) (w 0x15a458581a30342 0x17444088171146 0xb5a3d8c7f3107e 0x68c6ee40c5818a)) (q (w 0x1534104873a902f 0x351a104c65d177e 0xbfc4784881867a 0x228e42b805d0fe6) (w 0x1ec444088170ad1 0x1fcc17f891a902f 0x20fc40b805d04da 0x82447f88a884db))) (q (q (w 0x1a143d885690cba 0x229c57c826d0f32 0x82641f885703ae 0x205c10488a3111d) (w 0x8263d88321107e 0x3442136c65d0ad1 0xc2c17f8d370346 0x1a0c10488570ad2)) (q (w 0x34543c188a90f2e 0x22a469b8c048d0b 0x34543c186850642 0x15a432e85690412) (w 0x82411c83168d0b 0xc5e34281cd0ad2 0x22a445785031585 0x1e0c32f88a1115a))))) (q (q (q (q (w 0x15a432c83171a2a 0x8bc149827e8f63 0x188c4e8833f1032 0x1ec4642850309ea) (w 0x3454450875f0b9a 0x7342b482090cbe 0x82618b88a90d0a 0x82418b8d371151)) (q (w 0x244a104c9470ad2 0x1c4c68243179a2a 0x1ec619389048d0b 0x242a40bc33d1bbd) (w 0x53c546483f8876 0x140c28a88a10fa6 0x1742b48ced09fa 0x34ac457414f8876))) (q (q (w 0xe4c190833f10af 0x1dba40cc81915ba 0x85c457839318b6 0x17d42c288190b4e) (w 0xac4455476f8b96 0x25d442b48198412 0x22841f885b70a8e 0x1dbc22783210cbe)) (q (w 0x17fc2fe85850b96 0x22b410488ab1032 0x1e0c3bb88a9029e 0x9b43cc87591a2a) (w 0x27aa0a7c569111e 0x39c094420987e2 0x274a136c18b031a 0x19640a7476f896e)))) (q (q (q (w 0x18dc0c5414f8ad2 0x206619e896c8ad3 0x115442bc3f109e5 0x216442a88611103) (w 0x1ff444088009147 0x19ba440c7f10fea 0x11437a48a7928e 0x259c40380ab08ea)) (q (w 0x62c00a872d137a 0x4ac4ad8d050d4a 0x1bd6676821507a6 0x1bfa204c40907f1) (w 0x942403c4b9097a 0x9461cb8395041e 0x3412457c51519d9 0x23fe1dc88f19406))) (q (q (w 0xd62489c6250f29 0x25c44b089758b6a 0xdcc490869f0dce 0x195432c88db10f2) (w 0x36ec178831a93d7 0xdec0f088c918ea 0x1dc40f388aa9407 0x1e5c25b84c50e92)) (q (w 0xcc447184050f7a 0x36ec18d83330642 0x79e47088c918ea 0xc3c4218a190af5) (w 0x79c11783670566 0x197447088db0a8e 0x7ac46a81e10cb2 0x212c45541e79406)))))) (q (q (q (q (q (w 0x243c54188f70766 0xcc646d850b061f 0x10160a3814b0e61 0x54432e83311171) (w 0x1f7c09288d5039a 0x23840f481e7080a 0x326a0a8c65903d6 0x79c0a8873100a2)) (q (w 0xc3c46d415183d2 0x196428588e10cba 0x49446a81531172 0x54c1978a7882a7) (w 0x7ac0e681511b76 0x79c20287df03c2 0x54e18e815183d2 0x9fc5cc82591b75))) (q (q (w 0x8dc64e41e785e2 0x29ba198c151061f 0x23240a982c702a2 0xc7c19882cf0e62) (w 0xcd46dd415182a2 0x1446304153865e 0x79c4f08367080a 0xc4c464865f05d6)) (q (w 0x8bc0e281510622 0x141c45c415382a6 0x1d2425b876683cf 0xee42a3879711fe) (w 0x23540f58d2c85d7 0x54406a889b05d6 0x153424a803f02a6 0xc4e46d865911c2)))) (q (q (q (w 0xcbe07c80fb0e61 0x54419783131155 0x30a20a8c30f0cba 0x36ec1bc830f853e) (w 0x54c0a881e118f6 0x54e28587dc82a3 0x1fd2189caed0b79 0xcbe53284a31b2e)) (q (w 0xcc645c813b10f1 0x19ca19aca591a39 0xaf44ac4405808a 0x279427283988b7b) (w 0xa7459d44e58672 0x128c4108cc28e63 0x4ac4a5818e8ecf 0xf9c2d5418f83de))) (q (q (w 0x121c32781c103df 0xa9c1568b848383 0x47c1f489da9043 0x25412d43e98236) (w 0x96e03e8438812b 0x1b12425c1a30141 0x32f42d583a907ce 0x1f9a1d4c2c705a2)) (q (w 0x13e413f85ab852e 0x110440f44f9858e 0xd8e1b182868d8b 0x1ff23b9c7730941) (w 0x20043f987fb05d6 0x134c44742eb8a66 0x224444e8899112e 0x1fec0cb87b889a7))))) (q (q (q (q (w 0x6446498398911f 0x1fc450287fe9157 0x1dc4269494b8ffa 0x15342c182eb0f2e) (w 0x197c4c988ab0cba 0xc544cc80fb005e 0xacc16880d50622 0x3ec1b186b281f7)) (q (w 0x26641888c3f062a 0xd8e00286b281f7 0x1f0c285868d0ce9 0x2a6a269c7f50ffe) (w 0x8dc27c46758772 0x22ec5b888b689f3 0x1f845b887dc9157 0x22d2455c8ab025a))) (q (q (w 0x26cc45587db025a 0x100a455c94912b6 0x13e416882c713be 0xc5407d83111326) (w 0x35ec23e8c9e8807 0x23fc4be84a088fb 0x22ae45587f089f3 0x25ec13e829b0751)) (q (w 0x3ec11b8311062a 0xa6e07d80830806 0x1aca239c48508e5 0x6441ca429b8536) (w 0x1ca445c44858622 0x1942394c7ff11b6 0x13f46bd897b95ae 0x3424bec311090a)))) (q (q (q (w 0x5ec3288113091a 0xb1c167847d02fa 0x25f40a5805f01a3 0xbaa089c31101f6) (w 0x31f455288ab095e 0x197c5d5897b0c46 0x168c2d483cb0226 0x3ec00180d50566)) (q (w 0xc4465e84850536 0x362a089c2d1058e 0x1d1c26942cf90da 0xb3c3c8872885d7) (w 0x1a2c0c442cf80fa 0x22443e8812d0f0a 0x188c5d582eb059e 0x3542ba86510cbe))) (q (q (w 0x32f41e485830b0a 0x342167c0030a9a 0xea4167814b00ca 0xb444be81130fce) (w 0x100c07d8315058e 0x121414d83111326 0x11cc32840d18cba 0xd7c06840fb947a)) (q (w 0x44e281889081a3 0x32f214dcbab19d9 0x210a167c33b0b4e 0xcec167831d195a) (w 0x34416382d10fce 0xb3e14f86b2858f 0x293a168c625062d 0x2482175c06f0c6e)))))))) (q (q (q (q (q (q (q (w 0x12fc4e643118c6e 0xce45ad8ad8862f 0xacc4bb433b8c7a 0x12621d4c0d50636) (w 0x1f444b43cb8a06 0x18cc483841a8807 0x128a199c3330596 0x11ce260841b81be)) (q (w 0x195444d8a451131 0xa4c1c9884306d2 0x78431182ef1c36 0xc7418d8c4716a6) (w 0x11f601f83390c7a 0x9f4037818f0fe1 0x63e06a82b3062a 0x63c6808af51885))) (q (q (w 0xda412986551132 0x10cc1c984870fa2 0xce40e2829305b2 0x226c435847d007e) (w 0x332c17c830e831f 0xfc19c81e11886 0x286c4ca430f831e 0xc3c14f83990726)) (q (w 0x63e01f8339031e 0xc3e5c781e11ac1 0x27aa18acbff0fe5 0x22e46c587df0a16) (w 0xd8a23ec6570ffe 0xf9c3c9418f831e 0xb2c5248adb1a02 0x59c1538cca87cf)))) (q (q (q (w 0xce471289e50732 0x13bc3038d2e82cf 0x1b9c4b8896106ae 0x140c490813b0d3e) (w 0xc6c06a8526890b 0x2a3c59581650876 0x4ec242806f0506 0x227444885030fe2)) (q (w 0xce461c86550cb6 0x2bec1b481670322 0x1e72242c2a1007e 0x1f442fe806f0876) (w 0x2e3c16c8261138a 0x30e444886610666 0x21ac242855115f6 0xa8401f83390866))) (q (q (w 0x256a199c18f06c6 0xb645cb43a98752 0xea42b78b7f0b0a 0x1e5c2a381cd0e92) (w 0xccc32b889d1c5a 0x2bec1b481670322 0xfc19c8433112e 0x21ac24288990542)) (q (w 0x59e3f8818f06c6 0x59c0df85a70f8d 0xd8c150803f0672 0x140c3ca4167831e) (w 0x197c44c88910b9a 0xb1c18c8c430c46 0xd8c0a8865d18f6 0x59c01f83391326))))) (q (q (q (q (w 0x3404068831c82a3 0x59a0c7c33901a3 0x42c13843198cb2 0xf9469d8a93105a) (w 0x19744b6890d0a9a 0x7cc63c83791852 0xb1c0f2831b0632 0x264c272818f18d2)) (q (w 0xfc0a881670672 0x59e25f853e82a3 0x1f220f2c5a70bfd 0xd0c1c841f38ac6) (w 0xf12138c1a30556 0x2fc30f42c7874e 0x2be1d080ae817f 0xcba08bc19d022d))) (q (q (w 0xe842c44319892a 0xb1e1d582c6865f 0x1a199c1c513bd 0x1f1a1d4c343067a) (w 0x3ac50343ab8b36 0x352c0cf8250878b 0x121630b84ae87cb 0x237a246c3711695)) (q (w 0x12663f188bd124a 0x2282269c5e10bf9 0x13963c7843712d2 0x262a19dc33b007d) (w 0x15464f085830b8e 0x2fa457d83790675 0xbc2a84575807e 0x2d4c0c78b49187e)))) (q (q (q (w 0xfc19c81eb1956 0x24bc0e08a268aa3 0x2d6c32a8bc118a2 0x63c1b185510c7a) (w 0x30fc680831d017a 0x193a0e0c03f0672 0x8d41778a2703de 0xd8c2a88339090e)) (q (w 0x7be01f818f1a02 0x7045c38b8915f5 0xce431e8b5b187e 0x15440f783e7031e) (w 0x2f42e1803f06c6 0xfc19c8d01063a 0x1ccc38784e4817b 0x11f407c8bc90882))) (q (q (w 0x195c5d5831b0b86 0xc3c41c82d90c2a 0xe642ba82f90322 0x2d6c037827b15f6) (w 0x7a40f081510c7a 0x154419c80bd1786 0x129a07cc03f06c6 0x2bea0c7c4410b9a)) (q (w 0xf9c19d8293138a 0x154405e81e1007e 0x301207cc0f906c6 0x3e441c81c185f2) (w 0xfc2a883391786 0x121a07cc363017a 0x3e432e86550382 0xd8c2a880bd1786)))))) (q (q (q (q (q (w 0x15d205ec03f0672 0x3441b181e1053e 0x16fa068c03f0672 0x2d6c5e181e105f2) (w 0x2bec05e80830c7a 0x3e601f8339053e 0x286c13e8231070d 0x2bec1cc81a101f2)) (q (w 0xfc19c829f0106 0x2f61b180d1017a 0xfc19c833706c5 0x35cc1d540bd817a) (w 0x25b451f89c481f3 0x1acc15081c18732 0x2f401f8339000a 0x7be4e6873c83c3))) (q (q (w 0x7bc65489cd0fa5 0xc540c688ed0e66 0x1acc15083990322 0x30fc03780bd000a) (w 0xfc19c831b01aa 0x13e438f866e83df 0x269c32a865b1756 0x7bc24a84e3075a)) (q (w 0x20c04685fd0b96 0x2a1c06a84b70216 0x2af417c831b0b4a 0x10cc0a8838702ca) (w 0xa841cc896d06d2 0xce406880050d66 0x2ba40f080bd007e 0x54601f8339017a)))) (q (q (q (w 0x13c57084470135 0x2eac10a40ff81fe 0x3fc11f865b03df 0x2a1c25b810b0072) (w 0x5941c182f90636 0xa0c4c681e91992 0x2d6c0f08151050a 0xe640c8896d0c7a)) (q (w 0x34400286b30542 0x1601f8339017a 0xe60c880f7111d 0x216201fc9c31599) (w 0x5fa05ec7b301b6 0x1360ad8157009a 0x16b2068c1a3023d 0x81c19440ff833e))) (q (q (w 0x84c59d410b83e2 0x326c35941519652 0x224409d886a82af 0x4ec42b41e18fe2) (w 0x7c60c88bb683d3 0x62a103c2330051 0x33b2109c9730d86 0x60c21a423397ca)) (q (w 0x9ee06d891a846b 0x36c0c642d9832e 0x141437a430f80fa 0xc6e672883c862b) (w 0xeba194c48b0c75 0x1d1c119433781e2 0x1ffc03e889a8673 0x13602681788677))))) (q (q (q (q (w 0x127a1b1c29d0b55 0x11046da43ab8772 0x1fea1d7c5f30bde 0x53a1f3c85f01d6) (w 0x110443c447d800a 0x79614e81e4890f 0x127c5bd8baf07cd 0xa7624f88fd0942)) (q (w 0x14fc2a1843f1a41 0x122e355827087cf 0x380a24fc191072d 0x129e14f849f06fa) (w 0xe5c1bc837b1721 0x644253829f0916 0x214019801a8917 0x1e0c4b885b489cb))) (q (q (w 0x339468a89490636 0x1e6449e84388637 0x484179811c8aa3 0x15d666786c28243) (w 0x2b3a2c1c2231079 0xecc51b4589855a 0x169e6d588588b47 0x1e822d4cc150d65)) (q (w 0x15b22d5c803098a 0x143e54087810e 0x195c00945b5864e 0x16d62da879e8b7f) (w 0xf8a2e1c603156d 0x33f22e3c22100ea 0x7ec2b740e581ca 0x10841f045e1840a)))) (q (q (q (w 0x1354258460797a2 0x104c6eb446588ca 0x21dc2a3887489ab 0x185e5d988608c2b) (w 0xd6230fc2231229 0x1d542cc43599502 0x8b635f822c8c77 0x20f2345c7231a09)) (q (w 0x297a361c9770a62 0x12fc48546f58a06 0x1ca655185f28e3f 0xc7418f821718e9) (w 0x108c0bd431d8ac2 0x13c2132c06d04ca 0x151c4c34235846a 0x3ac34584a4863f))) (q (q (w 0x1d562208cec8e7b 0x1e1628684c714d1 0x1e3e5a681ed1a4d 0x1e462bf82170b5d) (w 0x1d823c9c6fb1a91 0x1d44694479d889a 0x29a43c28d2115fa 0x1e0c3af83230882)) (q (w 0x34543bb86410b22 0x14f42f489128ea3 0x1f323e4cd150e66 0xb8c34082d306e2) (w 0x1f143eb85e90cd6 0x29aa2f4c2050642 0x1f4e33585f105c6 0x175c57e82df1a91))))))) (q (q (w 0x34642f487d30b9a 0x190410285911a42 0x1f3c3e287d71222 0x1d7c2da850d0c4a) (w 0x1dc468a87830eee 0x34a43e545e98f2e 0x1f4c2eb882d800a 0x132c29a8d21158a)) (w 0x1d7c3bb87830bd2 0x1f3c3e287d71a2a 0xdc441645e98c4a 0x1f4e3e287d70f9a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(2,183),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,133605495619799),(13,6494033124652764741768),(16,16241279009),(17,1026919682631073959),(18,109412682498185),(20,8486322025807343861928),(21,118761685377159),(22,66527433523256),(24,86446239720557494717898774),(28,1035924132904878113),(30,30225580726323327115976733),(31,4464580490232643125280),(38,544759510679549847462585991314),(42,1414234198319259698),(44,15906463915),(45,7453250304037310546059),(46,14362001441),(48,1117010367815032890),(67,59485062437019639940397353020015870024),(74,8117508748120295710868),(82,136905372278944),(87,2028471242300489109506482273075206),(90,8117414157133615882380),(94,8043600154838469697559),(95,8634067138824306352275),(98,1089987120515678387),(99,8929264587446643253417),(104,972878684850667668),(105,1040455771018895529),(110,544997684231733304),(114,11437373171306787553299),(119,118477903405421912725274630),(121,8929016859778578849906),(123,96218610139289),(124,9187564043223831085232),(125,9187568539678109270162),(127,96218878550169),(133,72846414748439485005226118),(137,14630494286),(139,544759209186050283942687490201),(144,7969808679346279465096),(148,123615100178952994481725446),(160,1338782645162543749576811622776838),(162,1825580289944514897476308764278790),(167,14362787926),(168,1040455770481967273),(169,1053928081825964123),(170,68916815309192502525001883),(171,102815948193838),(172,7822338331537795268742),(178,132503299317935),(179,1585333595462623264),(180,133051108442145),(182,4624936612328584705021965742735496),(184,95664692748331),(196,1288047087694594070),(197,1288047087694594062),(198,1288047087694561294),(199,4169446089253156290589),(201,10551785325185745502233),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,74962256293718157952106630),(221,95117554827398),(222,99515601338502),(224,1085468677078638765),(229,194621209362531),(232,2089335797133173826439968242941962),(233,13208413748962376736809),(238,136905439715529),(239,10847144907794660253702),(240,119859250315291),(241,1121523315976298665),(242,1121528812326477993),(243,594277109557407128182774685727),(244,104576031409769848825667615),(247,119857237131296),(248,136901010202657),(249,130304208887976),(250,1035927981128999046),(254,931039717331005828323848421448),(255,247605539200129040543652315146),(259,71032878224385271357874344),(260,486447589735653418),(261,109962371203209),(265,86446239720617418101612558),(266,6174736416),(276,10994520702001000833034),(277,10994736874783114616842),(278,14905446625006609326090),(281,119852136398878),(282,7018540694618372119598673581842463),(285,1053944579064430763),(286,1053937981860438154),(287,1053944578930204810),(295,8633913992243559088167),(296,1026924081214480544),(301,12322780866295170981919),(302,1121528813870252205),(305,71636972226331059042861204),(306,507612242114560930430376452250),(310,8296213649545309759541139105619982),(312,12617851033),(317,247715573772001294),(333,119857237065760),(334,12618608874393092939858),(340,136905372631213),(343,132503232192542),(352,63779392733266),(353,1338782651207984607975840436797446),(354,11289920813158069854226),(355,118210990121095),(356,119857236893723),(359,1450030),(360,66528171851832),(361,102816686481436),(362,851282596369686674),(363,1089971177462849682),(364,30238650343438),(365,1089973376620322962),(373,644047184454737949),(379,1085468127255666827),(383,117659959230487),(391,86441110935733452277014553),(392,409860003831472142),(393,58830449360938),(394,247615513354708236595070492701),(395,1585333595126628381),(396,103371201177185291808202822),(397,5755866086741151023163),(398,8597025012095827361942),(399,517976086736068650),(404,136355885293748),(407,2332724718724998253256490438705158),(408,8855419042361449373723),(409,9187568552323835166893),(410,30239925518358),(411,7932928700348475007112),(412,131956025327646),(413,131948911910927),(416,9187505471138766872729),(420,8855274888140710928435),(423,4243215057748501389391),(428,4280058989255642660890),(430,74962293200719305290121384),(433,8892357563211104788655),(452,262466865186225991416331493382),(453,12322934004626561294350),(455,70726329902555008782991400),(461,132503769120928),(466,14794739153262386675778),(468,1026922431410020487),(469,12618036865563303231567),(471,13577884630811243511856),(475,555396320233986056471557229193251877568522),(479,12027664488512367419398),(480,12027736550504451858438),(482,103366957998188231465033759),(483,1040455773166362759),(484,1040455773099180166),(485,409875398806208543),(492,1504253408134668358),(494,114856808354507317928738876),(495,9187577553474769576146),(496,1121528813870252208),(497,463901001343385614),(498,1026924080610386073),(499,123323420558928413895180320),(500,564567458592767445992035500180),(502,2028466290842674116885172300431366),(503,106696891032379381192032336),(505,26296202859679909463449614),(508,12175256455500821782538),(509,12175328513094859710474),(510,12175328519691929477130),(512,86446239720617418101612566),(513,1035883992542601231),(514,117570803266390011985125382),(516,12175256457150223441930),(521,132506856513705),(523,136354072559709),(524,1026942225639629000),(525,12617969311017995788313),(530,95662813470735),(533,14020507366507517141052),(537,1040432681274704047),(538,1504246261309063182),(539,1504246261309030414),(540,1504245711217672206),(548,132506654941360),(549,12349415577),(551,102816686669997),(558,12470404365078758055954),(559,12470512453119216607250),(560,12470512453668838203410),(562,1094492921246458006),(563,6936682921528952782988),(565,118211593576471),(566,73148498570862451714842824),(567,65894427117316265315844242),(569,1540278906014588953),(574,1753174),(575,8597218666330316988586),(576,810742502202245148),(577,27808651527886044909617183),(578,9039999095636198351046),(579,1080966170586767418),(580,37887237359087562859652910133361606792),(581,102816081518622),(582,1711431637256331309),(583,1085467577029992502),(588,856729469220357354223823347743),(591,12617908257),(592,1540279456911474710),(593,1540279456911376406),(594,1540278906820018198),(595,102816082493473),(596,544997684231667760),(598,203417369329699),(605,122408203798455938494070850),(609,27506272499040244306853919),(616,2434136767347830231678982132613144),(617,1085481873164337325),(618,8892384612849636769969),(619,1053959970750283865),(622,1121521666105114777),(623,1053962165746810910),(626,53199193202680189032800391),(630,1558296054712647754),(631,12765561280206010277919),(632,1558296054712582170),(633,1558295504352788506),(634,63779258589276),(635,133055739748507),(636,846824135369770900105581944854),(643,4243233072146943696927),(647,15052993575241854238749),(649,409860003831472150),(651,1026942225773822109),(653,16174547005),(654,16174719136),(655,4169446102999266689103),(656,7785373756),(657,34155401422926848578674702),(658,13208337187767570735142),(659,3394561215127013769238),(660,7018560508610361091499881717309471),(661,57491443542417847953778846112267059206),(662,10551893420373029634070),(663,34760565381070958293868591),(664,247607957310063223079140941863),(665,355810211233259542),(670,193520221225040),(671,193520221224992),(672,193520221159456),(673,193519952724000),(676,194620672491619),(677,194621209395299),(678,16242262243),(679,12766200791903456444442),(680,43435675926542),(681,109412029908202684592807978),(682,16711549081),(690,16711983320),(692,17594266632206),(698,981886983817388059),(701,916150591401302634678472015922),(705,481918149437284378),(708,132506654998697),(714,13282160193960348811304),(715,13282196222757367775272),(716,13282196226605859799080),(718,1010267275345448851108805279782),(721,12323321301549594304543),(723,8043618185727237677083),(724,128104447197230),(725,1116976276444995614),(726,96218878574749),(727,9150666051479267508390),(729,247605237042488134778759692312),(730,702645112874147868),(734,517946396431958042),(735,16309264599),(737,1121528812863561843),(738,96768768434215),(739,3800385095994014294027),(740,14832836640),(748,1711418441103540269),(749,277331515939597768003812868140),(751,9187564045425672847533),(752,1612345298024603689),(753,131957302050988),(754,130307833176236),(756,47152571595012461321199644),(763,9187573052624927908041),(765,1085495067505197165),(770,132502963200081),(771,1121528813870227632),(776,68915560912578892004532363),(777,132506721820832),(778,8634112156672665083962),(779,8634112154473641828406),(780,70730757467960454830981289),(781,1117012018358452376),(782,1414232548045340722),(783,91277847448039477437923375),(791,13909362977973501091862),(794,100953275899579284265820174),(795,287),(796,1103514964042612871),(797,15053083657681976754216),(804,94908720322768954429235242),(824,1121528813870080169),(825,14351864145614343323654),(826,103367400792108542871592982),(827,14499438098204019736582),(828,14647012050793696149510),(829,14315123789751604543522),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,335),(835,75264524655623515695136942),(836,3547451),(837,343),(838,131957099700254),(840,3350799),(841,16624574905800796888285198),(843,132502762291357),(844,96768767647783),(845,1819518574713471015),(846,1026924630164873355),(850,3514655),(851,117570471175457090184601610),(853,12685107230),(854,14647165183078376472610),(855,14499591248083033849922),(856,3187043),(857,1425454),(859,12081045616),(861,3186987),(864,1247046469598402444110914919839952431605977935049799202810015844524104),(865,247607957346974727824092749850),(866,62129588265008),(867,136903694557344),(868,1121523865262686420),(869,3547439),(871,1765437995051483176),(873,13208332681419164295238),(875,32040297801453765893636102),(876,8486186851839771033647),(878,3547447),(879,1035926882221416550),(882,96768768688143),(883,3416379),(885,1693419988129865753),(886,247606446115881701997610811420),(887,3350845),(888,80273610948675),(889,3187015),(890,66526561099856),(891,3219787),(892,14647165200672710262850),(893,14942313105852063088706),(894,80273610948709),(895,15052993570294320398402),(896,80273610948638),(898,72846414644858892733243558),(899,193138595101796551330866741254),(900,1089951383434608754),(903,3383631),(904,12322906976431257542726),(905,3514703),(906,1288061931101593622),(907,3187027),(910,1031424380426772503),(911,66526292607008),(912,3449175),(913,3514711),(914,409875946682949654),(915,3383643),(916,62129386946608),(917,534855082268526168386226962446),(918,3514715),(920,1085494515534741673),(922,131956025802833),(923,3088737),(924,103366241181856),(925,8560329705972183711912),(926,391858252256043039),(928,1116972981198831736),(931,16106790942),(932,3449191),(933,3481959),(936,20106926475565551442408345155611844642),(938,62128581632032),(939,3416427),(940,3481963),(941,63140682836628136580608174587552268354),(942,10551929453568162258970),(944,1666398390298755122),(945,12617900065),(946,136901345673373),(947,284752808613717738307371589654),(948,16711491744),(949,136905439895721),(950,3383667),(951,14562885661),(952,3449203),(953,35063091916325800731099158),(954,86447346507247450219020379),(956,13872496542763753201752),(957,1585333594590093344),(958,1558331239084736590),(959,396364600662482975),(960,13577330621536019390544),(962,66528037478479),(963,114860719424482289627127837),(964,72544035498868367010684970),(965,9150670557827942449320),(966,7785381948),(967,9150666051479267565703),(968,9150666051479267647654),(969,276877924064535709366595673838073737355698426647740450),(970,7785513052),(971,420),(972,424),(973,2028404386284037923462673126735878),(974,1666447868724928562),(978,810742502202212376),(984,544999332492271641),(995,9187564043773251289260),(996,4464630041924313251928),(1001,123619527947019319484293148),(1011,1026919683100868776),(1012,2454453842597238586166346861051922),(1026,262473514573395310948597170186),(1027,15052993573043837698114),(1029,819735405792378934),(1031,837749804301860922),(1032,7969822195093433688212),(1034,80273610948686),(1035,16174719129),(1036,1085470876437438617),(1038,981864992377716826),(1039,62129588273200),(1040,1090003613055852658),(1042,23879015370781403396653070),(1044,1085496168627699916),(1048,9187573055923462799573),(1050,842259452384034894),(1054,32989308600346),(1055,14026473504),(1056,136901748301977),(1058,1540278906819895321),(1059,1666395090622799925),(1060,1711434386572542012),(1061,936845489785110664),(1063,1585333595462557769),(1088,104581012674759264445906970),(1095,126454038577185),(1105,856725237389530740534217719834),(1106,15827788350986566361114),(1107,7248511036),(1111,5368971293),(1139,1504246261309063238),(1140,1504264403250921542),(1141,125359158403281),(1142,3383583),(1143,164716107841344853558048101618971715108898),(1144,48384350666774),(1145,10551947470165694996502),(1146,3449209),(1147,50583642456090),(1148,1026940026482163865),(1149,8486484160886587252763),(1150,126449676247070),(1151,463919145969901590),(1152,1053962164874338334),(1153,3547423),(1154,66528238829624),(1156,136355683147854),(1157,5906235424),(1159,517972787932479526),(1160,544999334170386520),(1161,66528171884636),(1162,11142297321521979711530),(1163,36574249208843640758485018),(1164,64986515114354248252702858),(1165,17594266599438),(1166,1040450275608043655),(1167,66528171720760),(1169,11142315338119512449038),(1171,136355885252793),(1172,4237642543514947281423974719777342669803847714),(1173,1116996623987441784),(1174,13577348635934796931113),(1176,118211527385238),(1177,1089975026223218802),(1178,1288059732078305294),(1179,1044962122311065775),(1180,4464630030378300047392),(1181,3514721),(1182,3481935),(1183,93693927983656080322551830),(1184,132503500562592),(1185,10551803340134145040406),(1186,707150362641645626),(1187,381),(1188,416),(1189,1657456619972001822),(1190,827043686533867342118183862342),(1191,827042477460455760500823244872),(1192,3481903),(1193,8296332496021207130562548075782162),(1194,26296202859679909463449626),(1195,463901001410535438),(1196,32438948806682),(1197,17594266632214),(1198,1117010367546597430),(1199,391856603189739542),(1200,3416445),(1201,1121530462063755417),(1202,297135834677144667480610062360),(1203,12765561280206010277917),(1205,14315123807345938333762),(1206,132503769120943),(1207,62129588469840),(1208,3416411),(1210,7708172398799445101611547265294362),(1211,32989308665882),(1212,96768768565387),(1215,13208413754460270542886),(1216,247614002861602096447494873094),(1217,1053905541636317214),(1218,1585333595462565913),(1219,62129588420650),(1220,481918149437308975),(1221,8633913992245169733770),(1223,1035930179346415643),(1224,2028404386284037918960722901221407),(1225,16711983288),(1227,916177787583101432530488442964),(1229,1116994424628682904),(1230,132502963200105),(1231,8892384587557446713513),(1232,10551893420373096783894),(1233,8486484158686758821927),(1234,74962256293718160435437736),(1235,130307833036972),(1236,114860939916212598708338768),(1237,29922832695026112912244742),(1238,2170465435547780508135207559380998),(1239,13208332681418425950255),(1240,136347294523422),(1241,3416435),(1242,11142315338119445266446),(1243,571996609764109550677930729494),(1244,190221619118106),(1245,26391433527334),(1246,50032946708506),(1247,12987624852550708854816),(1248,208914994790429),(1250,103915594293390),(1251,11585073225236054728730),(1252,17044175241230),(1253,517946946456313882),(1254,193519952330781),(1255,10551929453568162258958),(1256,111230362982076266950041708),(1257,5905842205),(1258,1711429987989159996),(1259,1657386792460615728),(1260,62128313196576),(1262,13318999609771288756258),(1265,13872496542212252172313),(1267,136903694680169),(1268,409845160357371918),(1270,1914056233065988110),(1271,481935193209561117),(1272,12349341745),(1273,12148146336),(1274,6383294111765882896523),(1275,9150431837357522288792),(1276,1121529363693240532),(1277,7261870236196289693586831184281622),(1278,96768432914478),(1279,136905439977641),(1280,11744403471),(1282,1657386792460812367),(1284,1035930179346415677),(1285,9187505471139035340972),(1286,481935743771099215),(1287,6107578442),(1288,136354006221005),(1289,1630365194696540234),(1290,12766128801383990583374),(1291,1666466566462398514),(1294,8707705472689995358365),(1295,15052993573043099418649),(1296,6107627552),(1297,1040432681274703918),(1298,1657386792527913033),(1299,1121515066753458342),(1300,1657386792527921231),(1301,94012271190042),(1302,1085494518957400233),(1303,1855545174051389472),(1304,133048557756431),(1305,12349415584),(1306,133048558297169),(1307,12322785372643577421855),(1308,1585317101915709472),(1309,13355924648406880313355),(1312,102816686514329),(1313,6789122479188201341063),(1314,63779258589244),(1315,1855549574715605080),(1316,136905506881717),(1317,8855486620552029077654),(1318,1035946675981140168),(1319,10551803340134145040398),(1320,118761685926023),(1321,1693481565412073588),(1322,1040450275608019079),(1323,1012654900665982928595003195398),(1325,12618090910408166268950),(1326,32156760381854259465367579331458244371956751253510),(1327,66526628208720),(1328,1089972826193207410),(1329,13208413754460270772294),(1331,481917599077490714),(1332,62128581705807),(1334,1121530463808970968),(1336,1630361895557636173),(1337,7302553858654636807934968194465862),(1338,9187514494833447813320),(1339,1121530461929537689),(1341,11437373169657520209951),(1342,1040455772025577647),(1343,12322934004626561294410),(1345,517964540790104090),(1346,12765664862997775466522),(1348,12617777209),(1349,9150638968851158327395),(1351,72846451628415734097707150),(1352,1414190210337841178),(1354,792729753094414482),(1355,2028466291749552967052931537059858),(1356,1053962721006289067),(1358,132503701921952),(1359,1657386792460812368),(1360,9187564043226314358984),(1361,369),(1363,1558295504352436253),(1364,63779392602162),(1365,57496048109911269118111202800784588822),(1366,12550791325),(1367,14462706768234112671750),(1368,282280555275775397087943393298),(1369,7674638264415596781703),(1370,465521978768750508364916793490),(1371,1121529364297220297),(1372,8412566572510404124811),(1373,16174743712),(1374,136904768463029),(1375,12617883808),(1376,299616854756740847033538379810),(1377,14020070494803673833564),(1379,1089975025887764626),(1380,1711431637659377756),(1381,16174776480),(1382,193520154116128),(1384,8892253978219376779400),(1385,1085494518957662409),(1386,1121523315976626377),(1389,136905507012789),(1391,16175136976),(1392,1121521666105204940),(1393,972895730300936330),(1394,11745411214),(1395,7708053498225039626522321135951882),(1396,16174743709),(1397,1711427238203187229),(1399,202317723664461),(1400,12617900189),(1401,118761684885527),(1403,16711647401),(1406,299615645683329272013247643682),(1407,8929061901822569136274),(1408,359),(1409,136905572950073),(1410,100059182391311),(1411,8928908745346887942176),(1412,132506453704913),(1414,1085467577835462710),(1415,1585329197348937760),(1416,136901010129049),(1417,123615100291544634567647238),(1419,136904768684185),(1421,1711418439962665013),(1422,122407096840658888262115334),(1423,819754099772031030),(1424,1666398390298886226),(1425,132506722107567),(1426,132502896590990),(1427,1085463729074946190),(1430,100059182276633),(1432,851280396406726710),(1433,1049465169229701254),(1435,131953609809974),(1439,101716369547318),(1442,117570471193471488694116358),(1443,9150670557827942441133),(1450,788210208669253766),(1451,8523413684433464967302),(1452,111829918476942290041921591),(1453,15369437304),(1456,11437499272096421175334),(1458,128107534688406),(1459,1121528813870399654),(1462,1414162722278776874),(1464,13651113095330943262770),(1467,1504264403250921486),(1469,12617969311018801094687),(1471,102265051004955),(1473,163425616307353245215308726278),(1474,1089970077414260850),(1478,837768498281513018),(1479,8412526042313250930856),(1480,98967590600734),(1481,12617908377),(1482,56826413423925238221193362),(1483,1085496168627437740),(1485,127008760971335),(1493,14631010397),(1496,56826413423925238221193367),(1498,102816686710944),(1501,7969961829223346929810),(1502,1040455770549117063),(1507,6789226075725338370219),(1508,1585329197416046624),(1509,1053944579802652841),(1510,13577348635934797389872),(1511,972888030699503764),(1512,1121528814205984944),(1513,481935193277063182),(1514,14026014749),(1518,11585037196439035723823),(1521,13355929156955920621615),(1522,14630494238),(1523,75264524655624065786445995),(1525,118761685573767),(1529,136353804386393),(1531,83571004612638),(1537,1089954680358510679),(1538,12617973935),(1539,96768768655499),(1541,12349464736),(1542,103915124400158),(1543,136901614207006),(1544,15771516958),(1546,128104850071694),(1547,1121528814071316649),(1548,100067639173174),(1549,65288783476248604570755208),(1552,13208386729564038815782),(1553,9150431837357253959832),(1554,128106460790951),(1555,8744810635517526139046),(1558,108202698242195238399959087),(1559,96768767614991),(1564,16175112368),(1568,941349090889089185),(1579,1116991675178483832),(1582,13355924648408021327914),(1585,132503500611645),(1586,8412566580757278351528),(1589,16174776504),(1591,136355684065397),(1592,9150675030637351862389),(1593,124806650757288),(1594,8412557571359201657000),(1597,102816686661805),(1598,134706416476340),(1599,1090003059340124272),(1601,1116992770998689846),(1603,13872496542763753201720),(1604,1012654900665982928595003260938),(1606,7651278878),(1618,132502896558222),(1619,72846414752939236207714471),(1621,1040432681274720431),(1625,66528171753532),(1628,127005338452137),(1632,1121530463204958380),(1633,11437499272096421175318),(1635,1053941280395296874),(1636,1026919682631098536),(1637,98967590600782),(1638,1035927975088218151),(1642,8486484121854260568154),(1645,69519950035413760782459014),(1647,8633913996085943459883),(1649,70729023428980979902242951),(1650,85768014356507),(1654,6174670880),(1657,1035926881885814886),(1660,103365905481785),(1665,136904701575337),(1666,428),(1667,136355885498585),(1669,136901815607456),(1671,13355951674954057474095),(1672,12617900192),(1674,413),(1676,1824012830908153922),(1678,432),(1680,1837523629790265410),(1681,222109000056931),(1688,6936696433977169445003),(1689,1914089222441812010),(1696,1396207697397170198),(1698,30790016974870),(1700,549957784193497929607120731413282958934050),(1701,12147990681),(1703,122406174417886809864421391),(1705,11437526291494759424041),(1706,11812470841),(1707,6288294709540321106910483858055195),(1712,8633913992795529773222),(1715,66497856833793073716871316),(1717,1116958681439920143),(1718,66497856824778177679360139),(1719,108202661326189092844003375),(1720,14955417426364607916704153666395979791),(1721,1121528813870096557),(1722,9187527987483609186358),(1723,1002758937318736161087940681743),(1730,16617053857906804222867422093791944710),(1733,8855419025868774957083),(1737,206716307021912),(1738,1121528813870317752),(1739,8043744286519219970071),(1746,4381530368342877992106098368331910),(1747,133051376877661),(1752,1053928080819183644),(1754,131957099700302),(1757,1080962878159519856),(1758,111829881506892948957519927),(1759,594245071879327059109264850984),(1760,1085496168627544240),(1761,128657491050589),(1767,837755296490463263),(1768,108203104088588605979025455),(1769,12349284413),(1774,12550774944),(1775,16174743705),(1777,102258474082319),(1782,103365905457305),(1786,828754701151608862),(1790,981883686357368922),(1791,6641625096038660710431),(1793,10470228001),(1795,9150566947541339070491),(1802,10469744718),(1806,16711491741),(1815,14020606488578863251516),(1816,136905372786896),(1817,12349448349),(1820,1417373),(1822,981888633891168346),(1824,16174776477),(1825,132503634903209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1172416c91f0fc5 0x1f2c3b083090156 0x924340800505c2 0x265c2a48a45103e) (w 0x34743cb86dd0ee2 0x1ddc3218c870b26 0x25ac3a187171a2a 0x132c29a8d211a32)) (q (w 0x14442f4882d097e 0x1f143eb85030a1a 0xc263f186250f9e 0x164c57e82e11a91) (w 0x175c3128643190e 0x1f4c1a683768bd3 0x1bec37785e905c6 0x1dc42eb85d50dfe))) (q (q (w 0x1f5c3cb8cb31226 0x189427a87cf0f8a 0x131c2658d150eee 0x291a1bbc3090fc6) (w 0xc241bb8d150f92 0x348a184c7e30c4a 0x88c49189151a9e 0x353c1f181ca86ef)) (q (w 0xa3433d81b70d62 0x88c68783770516 0xf6c2428ad286ef 0xec42fb88290762) (w 0x181c570883114da 0x2d9a1edc59b1872 0x32242c02318e6 0x31922f4c383070a)))) (q (q (q (w 0x35cc23f438d871a 0x317441345f784a6 0x2c9a377c1a9035a 0x2e5c1178a9d011a) (w 0x133c01f47d38bfe 0x2a7410b8b8e807f 0x20a661c839913e6 0xfe01f82d10f7d)) (q (w 0x200c06d812d12b5 0xfc3e088670fc6 0x30e40028a0b0cb2 0x68c55681910b0a) (w 0xfe3e988290642 0x8bc4cd859b08fd 0x20a40d18005007e 0x172c453403f8fa6))) (q (q (w 0x305404682d18bfa 0xfc4b68369071a 0x1f4c4148aad1756 0x301a01fcc3909ce) (w 0x94c11f835d041a 0x139c14d420d88fe 0x1f4c21d82d08fa7 0x2eac1cc819106d2)) (q (w 0x30e40e08b8f0706 0xfc6e0820d0826 0x706273896d000a 0xa411f800319b5) (w 0x70460b859b0bee 0xfc002896d1b82 0x8362818cec8383 0xcfc12881910876))))) (q (q (q (q (w 0x11fc12b85fd0bee 0x30e450580050b36 0x20c3a041c18382 0x12c57386ac85a3) (w 0x72c2dc85b70352 0x1b3436886b10d76 0x80c2ac8587051e 0x25bc3ac89610492)) (q (w 0x17343cc8949103e 0x6a40d685b8851f 0xe5422589328d63 0x1b460d18ddd14c2) (w 0x1d061be83e506cd 0x1efc002827b10c9 0x94213dc6d11002 0x5a413d42519a16))) (q (q (w 0x5a64268a310da2 0x2a2213dc37d1c81 0x14c43618d4506d2 0x3474365827304ea) (w 0xc84361830a8a63 0xa241cb839906d2 0x14c668e86dd0a62 0x2192361c8210731)) (q (w 0xb6603e800505b2 0x11ec20583cf12d5 0x27645bb8bc9146e 0x1b0a368c07d0882) (w 0x238434b8d4b14c2 0x2d143f0819f0da2 0x24ec073818b149e 0x341448d86a50e26)))) (q (q (q (w 0x1f416c87bf0042 0x232c445882f1002 0x5a443d800510ca 0x11e42304169909a) (w 0x5a60b4889c85b3 0x242c27f843f0dfd 0x24ec51c8a1f042a 0x2ac27944619a0a)) (q (w 0x3414396813512b6 0xee425f84a289e7 0xfe150803e8d87 0xc2a368c91b1001) (w 0x28ac14147d3864e 0x2004095837302d2 0x5a240fc87b0fc2 0x207e40f8821853e))) (q (q (w 0x1f84400819105d5 0x22ba175c87b103e 0x131420d481f8882 0x5240a687088837) (w 0xdcc57887e0898b 0x1c260b4883d06d2 0x2aaa30cc1bf0c31 0x238222bc45701c6)) (q (w 0x10bc478482d946a 0x832418c90b1236 0x295c50f48398042 0x13146b380289087) (w 0x291431c8b8506d2 0xbd41a28493115a 0x194c4fc8c030c46 0x165c2b38b170c9a)))))) (q (q (q (q (q (w 0x13f425b81690c7a 0x22bc3f088391176 0x1468c87530b0a 0x222c676890b07ae) (w 0x1d7c4eb896f0406 0x232c01088dd1a2a 0x18fc1478a4485eb 0x23744b782f511ca)) (q (w 0x84485816904ce 0xa3e41c88bb0cb6 0x22ea079c19f01e5 0x8467685030cb6) (w 0x165e2cd8be685eb 0x1a4458983b90101 0x645718d21115a 0x16142b883b3079e))) (q (q (w 0x20bc12b82310bf2 0x12dc13388cb1116 0x1c240208285039a 0x21ec03782830432) (w 0x140c45d81690cbe 0x18e600281f48103 0x165c46b808119c6 0x1d240378283050a)) (q (w 0x242c17a8c170cbe 0xa3c47081690f2e 0x8467685031176 0xc31c8c068103) (w 0x1b4231cc169047e 0xecc57188ad0936 0x1d2401081cd0ae2 0x161462084b70f2e)))) (q (q (q (w 0x9542fe85f902f6 0x18e412b82530462 0x13f410c8709024a 0xbd460b865f10f6) (w 0x5a448588af0fc2 0x140c45d828f11c2 0x235c040802119da 0x20400280288103)) (q (w 0x23840b482f5182e 0x124c1314081851e 0xec42628dc1172e 0x2ef42cd8bd114da) (w 0x233455b80810c0e 0x238448584fd096e 0xbd42a68169051e 0x140c45d88af0fc2))) (q (q (w 0x3da040c02119da 0x3fc0794231833e 0x20447284cf0f7e 0x242c0b488af0fc2) (w 0xb7457e40818042 0x23845c285f30be2 0x20bc15082930532 0x1d7c14481691116)) (q (w 0x204676847b1a2a 0x3ce47280211216 0x2e142f9833f13cd 0xa84149829911c2) (w 0x12dc68a875f02d2 0x20414480211216 0xe34175408181e6 0x282c4f9896d15d2))))) (q (q (q (q (w 0x17f423f825703e6 0x23342ff81e507c2 0x10ec416800502d2 0x2c1a079c0811042) (w 0x840d181a11b4e 0x2e12010c0f311ca 0x844f98acb04c2 0x227422088e10bfa)) (q (w 0x86040843b1042 0x377c40089350f7d 0x8460a821700de 0x227422088e10bfe) (w 0x10ec68286a502d2 0x20400288651042 0x206332860a8043 0x32ac21982cb06c5))) (q (q (w 0x5a632b802081e7 0x291212ac3731965 0x308c5cb42638c4a 0xa3e00282a11b82) (w 0x25da175c6850e21 0x1a641aa42f586e6 0xaf436e868916c2 0x13fc280896a86c7)) (q (w 0x10ce111899087c3 0xaf415a82bb06ed 0x1e6421986cb0eb2 0x38743d242b59a3a) (w 0x131c57e89a88577 0x247c321853b0a6e 0x1e0c3bb87330c4a 0x2f2c5c743779a2a)))) (q (q (q (w 0x1e9c14f839913e6 0x1eac3dd82bd0866 0x197c32d8e390042 0x1eb43d187a10cae) (w 0x1ea40c887b70f6a 0x8223fce03000a 0x2b6c2a644938cb2 0x1316002859b0d0e)) (q (w 0x14063fa8ce50a9d 0xd5a2f8c79b06a9 0xe6a1b5c36b0572 0x20a46e0439b8322) (w 0x2f4c45e45f3872e 0x198c160463991be 0x1e643ac85b7141a 0x1b4c175463f87e2))) (q (q (w 0x2e0c35e83bd0df2 0x1d241f883130452 0x11c4dc464d8f2e 0x18fc22d84530c9a) (w 0x1d642db85d10ba6 0x34143cc83130e5a 0x197c2a388bd07e2 0x1964010865d11be)) (q (w 0xd34467888d11b2 0xb42229c89f04ce 0x20a456f42d1810a 0x238a2e8c1910546) (w 0x18e421d85d10882 0x197432f889f00de 0x283423a82148ba3 0x4e433983e112d6))))))) (q (q (q (q (q (q (w 0x1a9421c818b003a 0x246c21f843d127a 0x1bc31c87991a0a 0x200c41988cf111a) (w 0x237c32f88bd07e2 0xb44051889f0cba 0xfc411a42d18ba2 0x15a603e8568846b)) (q (w 0x17460c885ad1c05 0x21e231cc29f1621 0x18fe43b886b0d8a 0x236a032c06502f5) (w 0x1a4a0f3c7ff03ce 0x19360d481ab034e 0x142628485d50f29 0x10d222bc13508ad))) (q (q (w 0x20c02d45d5952e 0xaf4137833480b7 0x195401040838b7a 0x1ebc0cb87f08ca7) (w 0x195e19f8bb48cab 0x2c146f182bd0c39 0x2c1415e82f48c3b 0x187403e87c31bc6)) (q (w 0x1432b8d1d0d12 0x110439442f58eca 0x86c5b081b7040a 0x19f41b9835504de) (w 0x1f943e182f5025e 0x1f43ff87f70fde 0x1d9430e807500f6 0x1e5c68e86830d12)))) (q (q (q (w 0xb7432b8de3057a 0x1f0a03ac005160a 0x6443f887ff103e 0x28bc6c2412f8342) (w 0x34544ad84c9099a 0x1f443d780db13a6 0x21fc44988131136 0x68c097807d00ee)) (q (w 0x2c1403a81910342 0x1d614480050562 0x82097cbf71005 0x18cc01042cb8596) (w 0x1876310802085eb 0xb5a2a6c6030a99 0x180c23842d78c06 0x1886301866088e3))) (q (q (w 0x8216dc60305b5 0x180c0ee46318c62 0x18ce3018afe83bb 0x31ba27bc60309ed) (w 0x180c63f46598c06 0x198e3018c708cc3 0x15ea332c6030ed5 0x180c063457b8c06)) (q (w 0x4e0098020818f 0x2422348c603158d 0x180c4ff46938c06 0xcce30183328d33) (w 0x82236c60308d9 0x180c63e46bd9492 0x1b4e56d80208da3 0x13e237cc6031101))))) (q (q (q (q (w 0x180c68344f98c06 0x3ee30180fa8e13 0x822dfc5bf0041 0x180c062446588ca) (w 0xf6e1ed8020818b 0x25b2010c0f30041 0x17ca079c2a101f2 0x6fc4cf40f98542)) (q (w 0x142c4528d048be7 0x142c1b989748c07 0x15c6b641318262 0x1e642a38d328e23) (w 0x1d9644b88990e53 0x1d641048cd50b71 0x12fc45e476b8f32 0x8642e5876a8f4f))) (q (q (w 0x301c5998b968f7f 0x1f8600180050542 0x200611f823b0bc6 0x95c2e087bf0cbe) (w 0x172c10c85c10eca 0x11b62368a4c8f7f 0x22dc410c5031225 0x64412848298cbe)) (q (w 0x237c23684b71442 0xd842e585631052 0xe9c3df865f116e 0x170412b89a7075a) (w 0x188c1a0865084a3 0x370c25f879511be 0x22a41a784b709ae 0x158c32f88b704a2)))) (q (q (q (w 0x172c10c876504ae 0x9462e087bf11a6 0x269c27d83ad08e1 0x2412b85c10bca) (w 0x95c400405780ae 0x2692128c5c104a2 0x12ac0f985f5144e 0x29f406382850c66)) (q (w 0x242a681eb126e 0x170412b823b00a6 0x32e065817c818f 0x165a1a0c32118c5) (w 0x15fa13ccb6704f2 0xd041aa446d994e 0x19aa238c2bd16c2 0x219c1a0c6430682))) (q (q (w 0x23d43c184711906 0x1e5c68a86dd0d12 0x1e0c1a044719a3a 0x1e5c68a862511ea) (w 0x301c0e6847110fa 0x9e423685850bea 0x18842f18057018e 0x153402c82190b96)) (q (w 0x170412b823b04a2 0x309c2fa857e80af 0x21ac104886e80b3 0xd061048854818f) (w 0xe4c19e80250135 0x15fc2cf85f503e6 0x9442a6810b16ae 0xd84029804f0006)))))) (q (q (q (q (q (w 0x178c4d38421046e 0x1412b85c100ae 0x1a4c24c89b0809f 0x1cb45d587951226) (w 0x9e432f85cb1a0a 0x17d45de81b10196 0x8f4236859f03e6 0x109c2f182510a9a)) (q (w 0xd941b085e5134e 0x95c2e0804f047e 0x15e10488bc809f 0x1f42065c0c710ed) (w 0x142c0a9810b8412 0x259c6d884ec8363 0x2bac08587dc847b 0x113411e87270f06))) (q (q (w 0x6c460385770c3a 0x1f841508819051e 0x178c10c85cb0196 0x269c1d6892702d2) (w 0x1794179871105d2 0x2f2c0f982f1047e 0x124c2e082570476 0xb2441e40cb809e)) (q (w 0x21bc3ea83730217 0xbc417987110196 0x8ec10c8bcb03e6 0x95c2e0823f0bca) (w 0x32e027849302d2 0x7cc1ae82cb178d 0x8fc2b182f70042 0x17042f184930476)))) (q (q (q (w 0x12cc23e402184ae 0xc2c25d84b701aa 0x73461287430c8e 0x11b402c81cb0b0a) (w 0x16e42a287e10ace 0x1e643bb86dd0eb2 0x22dc42c8d151a3a 0x8642e588831162)) (q (w 0x101c2f1823b047e 0x5a42e08257134e 0x13c06580210926 0x6c61a0886080b3) (w 0xacc06a846f0c39 0x12dc0d883070616 0x190c32386dd0c46 0x15dc00481691a3a))) (q (q (w 0x17d460381cd184a 0x8ec10c85cb0b0a 0xeb4249823f0bc6 0x842e08257134e) (w 0x1ddc02c804f0196 0x1641508b9680b3 0x17042f184930476 0x1f8468a804f04ae)) (q (w 0x17042f1823b047e 0x166027849304ae 0x31e06382090c91 0x31c43b81530479) (w 0xbe41c1861d089a 0x2ccc0f9857702ca 0x172c6038b970c32 0xc2f1823b0432))))) (q (q (q (q (w 0xda412b85c1047e 0x34143968d1d0d12 0xa84027849302d2 0x95c2f1823b12da) (w 0xc8401084930b82 0x42a063c04f00b2 0x16244b6861106d2 0xc9c3d987e10542)) (q (w 0x84063886f10b2 0x8642b180590642 0x124c11d823f02d2 0x13c4d384210bc6) (w 0x237a010c5c104ae 0x172c010889f00ae 0x13c0b485c10432 0x9e42cd8cc08043))) (q (q (w 0x8ec0f281f305ea 0x178c01089a70842 0x1704027849304ae 0x124c11d823f0fc2) (w 0x170402782570bc6 0x21dc48788748043 0x1ff44c18be2809f 0x56c0bd40578ff6)) (q (w 0x68c6054059816a 0x32e2c38c20818f 0xecc24e84b508f9 0x2142085c0d5089a) (w 0x54e43b88751ba2 0x56e43c89d910d5 0x1ff20d8c2bd1a89 0x299a11dc7dd032a)))) (q (q (q (w 0x213c295423d857a 0x946682872d1276 0x21520ccc19913a5 0x1dbc3e5425793b2) (w 0xb2e0ca87ea851f 0x186a147c7cb051e 0x145412a42f1874e 0xbde3458a5a84ab)) (q (w 0x4e40c580451509 0x8541e683e10ce6 0xbdc07180e91216 0xd06682872d0d4a) (w 0xc641a085030a51 0x53c68287230e5a 0x12dc429880910b6 0x19021a0c8590fd6))) (q (q (w 0x218c2818c830f92 0xa3c25b837d1596 0x136c68a877710ce 0x28821a0c8590682) (w 0x21641a087a9032e 0xd063f584b70cbe 0x65c3d483470729 0x306401a884a8843)) (q (w 0x1ea40b983831662 0xa3c2e481970842 0x5ce42e88eb0fd6 0x8141b8836d0b65) (w 0x320c48f8cb30c82 0x219c25b880910b6 0x8543bb8427832e 0x12dc27e81731a2a)))))))) (q (q (q (q (q (q (q (w 0x5ce1a088510fd6 0x1ddc25b84270429 0x2c341cc44279a2a 0x175c15c879288db) (w 0x2bf448882630b22 0xe0c335846d10c6 0x202442d839506d2 0x1904190820510a6)) (q (w 0x320c48f85110a1a 0x219c14784b7084e 0x1dc468a87830eee 0xd0442887eb0f2e) (w 0xb2e16587ca8683 0x109e1d6849107d1 0x20dc42a8b050a45 0x53c158829f10c6))) (q (q (w 0x217409184b711f2 0x3062236c2890322 0x1ac236846f819a 0xb2c0c88099013e) (w 0x6440b7839088db 0x6441cc416f8596 0x3062049c09308e3 0x23ac04a84918706)) (q (w 0xb2c0c8885d0246 0x11b4049809708de 0xe62049c2cb0322 0x23e0c88093011e) (w 0x14405d80271015 0x2842488466812b 0xe62236c2cb0322 0x202c05d846d0112)))) (q (q (q (w 0x64408d8027011e 0x5cc2df40898126 0x17c028810102ee 0x46c01380890012) (w 0x24c16581910246 0x6440b780a08113 0x33460c8089011e 0x5fa044c2cb0112)) (q (w 0xd0c60c8b3102da 0xb2c0c8885d067a 0x2cfc03481190222 0x2cfa047c0890596) (w 0x24e04482cb00d2 0x2cc404b809502e9 0x64419e83431832 0x22404981070596))) (q (q (w 0xa3428888ee812b 0x1e1452f802d120a 0x214c404885b0a46 0xac41b814f12ba) (w 0xd1c433832109ca 0x10ec0448b3f0482 0x2c24431809700de 0x48460c80a110aa)) (q (w 0x474067885d0126 0xb2c0478191012a 0x24c452f814e82db 0x9940bd83b109fa) (w 0x5b4405805300a2 0x2cc405080970876 0xd0c59f8c1910ce 0x48406780c9068e))))) (q (q (q (q (w 0x23c0498095023a 0xb2c0c8885d0112 0xb2c5988b9280a7 0x226029808b006a) (w 0x14c01a8b310595 0x49458289c88117 0x24414f8175106e 0x35408681050722)) (q (w 0xb2c04581910fd6 0x1cdc322408f80a6 0x12c421d895d0a7a 0xc8459f82a5013a) (w 0x5cc27b8c83023e 0x1fac21088670112 0xb2c0ba808f09fa 0x2e4a044c1910116))) (q (q (w 0x25659f8093854a 0x254068842709c1 0x224009819110ba 0x22c0c887eb0842) (w 0xdc42e82cb0a2e 0xfa2044c08f00a6 0x2240358069167e 0x23c165819110ba)) (q (w 0x45460c83908113 0x23e1658191019a 0x1a40488b3f0721 0x22c047808902fe) (w 0x14e165819100a6 0x14e0298b2d0f51 0xa2044c2590bf9 0x48a045c1bf045e)))) (q (q (q (w 0x2a047c3a90066 0x2e4204ac33d0686 0x12fc06e409d81ee 0x83c179800a81bb) (w 0x2722082c397072a 0x6543ea40838106 0x73c1468274823b 0x4860c286a70cf6)) (q (w 0x5b62a4869b0c15 0x1bec0b7c75303f9 0x143447a864107aa 0x8543cb890b081e) (w 0x159c34388671906 0x12dc029885310b6 0x20fa0b9c54d10c6 0x23fa0bbc4b700a6))) (q (q (w 0x12dc0a7885f05fe 0x137457081771c62 0x2154220886310ba 0x5de25b80531216) (w 0x7f413182e30655 0x81437d86e30ea6 0x320c48f864107aa 0x12dc429885b0a1a)) (q (w 0x5ba0c2c867081e 0x214c42d8d191906 0x288442c416f90ce 0xa3c0d08340840b) (w 0x6120bbc177041f 0x265c17881030a8e 0x19041ea83a50e32 0x216c485886711ea)))))) (q (q (q (q (q (w 0x1e5c3b88853080e 0x288464182150a1a 0x284424a8053096e 0x196c430418582ee) (w 0x14c12b4185830a 0x5cc30b4259896e 0x12dc51088590cb6 0x217a132c25900a6)) (q (w 0x18f443081730d82 0x1e5c3b88749041e 0x1d4c13289490eae 0x10fc1d287191a32) (w 0x242c510825910aa 0x12dc10a850d10b6 0x214c0bb840700a6 0xffc2ee842882e7))) (q (q (w 0x964431806b02e6 0x242c42c84fd0876 0x14c25b8a21042a 0x35d20b9c177051e) (w 0x2162107c585140a 0x9660298a210cbe 0x962132c2a30c0d 0x9944314259896e)) (q (w 0x202a132c8550882 0x2acc165c149029a 0x218c151819d022e 0x10ec10a84fd13b2) (w 0x215425b80531216 0xe9c2718173051e 0x2a1208bc177075a 0x74071896b080a)))) (q (q (q (w 0xc4427f813b079a 0x45c42c831905ee 0x2524485872112e2 0x12dc0a782150f2e) (w 0x14c429880910b6 0x21443f58177080e 0x1cc42a411784b2 0x1c1a0cec0530622)) (q (w 0x35c0ce867f08c2 0x216c188851301b2 0x1ea402988531012 0x964428811709b6) (w 0x3660b982670fd6 0x8fc140820b0135 0x21432d82a30552 0x21544ec886300d6))) (q (q (w 0x10ec1d683a70006 0x1c1204dc0531216 0x79432d82a303ea 0x79612b8862833b) (w 0x99404d8053033a 0x36442c890b0876 0x14c25b811709b6 0x9640b98177051e)) (q (w 0x14c25b8205030a 0x36602981e48137 0x2aa208bc50b1965 0x11544e58a830cce) (w 0x251c4ea4173857a 0x6161588c3882ef 0x34720cec13b1395 0x187c35941e58dba))))) (q (q (q (q (w 0x6441cb82891a22 0x1b2c439885d1442 0x140c0bb83691a3a 0x231400281691166) (w 0xa246f642058ca6 0x23442678bcd0f6e 0x1d7c10284b70aca 0x34543c181310fb2)) (q (w 0x1a24439894912e2 0x5dc1b485cd1a3a 0x23140b488b30a06 0x2bc439d42058ca6) (w 0x5dc1b482051182 0x1f6428185610abe 0x22cc68a87830262 0x25c432988c502d2))) (q (q (w 0x347434488731292 0x33ca102c1c3000a 0xa84359873b0c3e 0x8144648c390512) (w 0x15842af8d1d0d96 0x140e3887310ba 0x194c46281c30392 0xc9c06387b6840b)) (q (w 0x1442e832116b6 0xd1c38e87f88417 0x21741058cc31326 0x141028d1d0dba) (w 0x1964643423f90e6 0x15fc679823f11a2 0x157c1058b61039a 0x34543bb885d0ac2)))) (q (q (q (w 0x347436e820510e6 0x70c0e48005038e 0x25fc08587608417 0x2d84186832116b6) (w 0x1acc39d8cf303ae 0xaf42b0855f0416 0x1b74439885d040a 0x1e5c3b887491a3a)) (q (w 0x70c0e48005038e 0x42c0c288c88217 0x12dc53488948217 0x232427a86630aca) (w 0x22cc4628503030a 0x42c32f84930cba 0x42e0e481c70386 0x1eaa0c2c37d072d))) (q (q (w 0x15020e1c7ed032e 0x352c00541c787de 0x2ad20e4c10b1c72 0x816085837d07ca) (w 0x107c1558ab90099 0x19c7198099012e 0x42c0a5814d00a2 0x26608588f9033e)) (q (w 0xe1400582ab1095 0x2640ba84890706 0x44408788f900ce 0x3f40cf81010212) (w 0x26608580050006 0x14001803501f9 0x426085869c806b 0x3f40cf80351a62))))))) (q (q (q (q (q (q (w 0x25201ac0050006 0x67c01a812313ea 0x264002800301fa 0x9c400540358216) (w 0xd406681071c66 0x42c002800301fa 0x43c5198108821f 0x3f40cf8035020e)) (q (w 0x204201ac0050006 0xe14084816b012a 0x722087c10b033e 0x26401a810f04e2) (w 0xd6002800301fa 0x207204cc3431281 0x14c40d8813b02d2 0x1f41cb837d101e))) (q (q (w 0x1c040cf83210d66 0x202c40a86fd0de2 0x3fc5c7410f800a 0x3d408741118216) (w 0xcf4088803501aa 0x9c00d83a8821f 0x67c002810f0202 0x9e158810b021a)) (q (w 0x4060d082b115a1 0xec2087c2a709a5 0x42c47c41238216 0x36085800c82d7) (w 0x1a005c10b0015 0x42c57040078216 0x82e08585168393 0x106211fc10b0fcd)))) (q (q (q (w 0x42c5c742578216 0x9960858c7484b3 0x552140c10b18c9 0x42c66441558216) (w 0xa9e0858a8e851f 0x282a178c10b1611 0x42c1f442f38216 0x8e08580228623)) (q (w 0x1d02195c10b0751 0x42c24243418216 0xe36085838c874f 0x23a1d4c10b0bd1) (w 0x42c04a408f8216 0x4160858104812b 0x96206fc0df0fa5 0x42e4f983991796))) (q (q (w 0x1460b859703e9 0xec6181864283eb 0x28721eac5f306b9 0x175421b4295852a) (w 0x16142c087fa87cb 0xb40e683b30ad6 0x1e8419380df0836 0x34143918d1d0dba)) (q (w 0x37e31e87f30b56 0x67c07f8d4b0139 0xfc3a3820c813b 0x129c32e865f0fea) (w 0xd1c3558c0487d3 0x21fa1f4c7ed07d2 0x131426a43ef84b6 0xfba1ffc68717a2))))) (q (q (q (q (w 0x2c821f7c39f073a 0x1fba202c3a10746 0x42a1f7c71307de 0x1b9421c44198b5a) (w 0x341418987130432 0xa8c1d1839f073a 0x1c4c12d87ee8837 0x1acc1cf839d1a0a)) (q (w 0x44220dc87f0836 0x5e2088c2311a96 0x221a118c20b0292 0x23da20fc41b0cb6) (w 0x4ac20f88830a0a 0x221c1d0865d10d2 0x4421d0c41b0f9e 0x1bac3d681118542))) (q (q (w 0x1894202876d0eee 0x3cc2ef82f2880b 0x194c202888d0542 0x3ce20d88870742) (w 0xe7443f868504b5 0x1fbc079883b073e 0x239c21d8b2281e7 0xe743cc893d10fe)) (q (w 0x15b212dc585073e 0xe8c1ce825b1602 0x1d3212dc0f3110a 0xe741d1857307de) (w 0x221412d883b03ae 0x1c4c47440f381e6 0x3cc444839f073a 0x214a079cd0510fe)))) (q (q (q (w 0x62a079c0f3000a 0x322212dc0730272 0x2c0a06bc0f301ae 0x2aa46a282f70c46) (w 0x124c32e854c873b 0xe8617885fc873f 0x20543808b550849 0x6fc10343a380de)) (q (w 0x81e05784a0837f 0x3cc2b480470d4d 0x6346bb818887df 0x76c4fd418981e6) (w 0xf3c320440581ce 0x71a20dc58d0ada 0x1c7c40141c78b9a 0x14541b98938883f))) (q (q (w 0x10960d186388843 0x10fc12d86a707c1 0x341448582150d4a 0xf3c175442781e6) (w 0x10a6079853507c2 0x10e433b843f155d 0x246c38980e7086a 0x1ffa21cc0f31a0a)) (q (w 0x1e32236c7df032a 0x76c33e446f8c46 0x3ac53d830d0d36 0x151c46d448581e6) (w 0x12461b483548913 0x15613f80550721 0x12661a1833d1b75 0xf96682871307c9)))))) (q (q (q (q (q (w 0x12763ff833b1391 0x26b2253c0f10961 0x3cc33c44ab81e6 0x607980008977) (w 0x19fa262c0f30cf9 0x3cc1d244d381e6 0x135607986fa874b 0x1bfa26ec0f312d5)) (q (w 0x3cc35744e181e6 0x1396079867289c7 0x254a27bc0f30ced 0x3cc57e44ff81e6) (w 0x148e0798b1c8a2f 0x2c4a294c0f31581 0x3cc5c1452b81e6 0x74607981d08a63))) (q (q (w 0x176a094c0f30251 0x3cc68c453581e6 0x157e0798d208a8b 0xeda01ec0f30079) (w 0x3cc4c843b781e6 0x158e0798d4e8ac3 0x1e6a2b2c0f30d4d 0x3cc5a2456b81e6)) (q (w 0x143e079850e8adb 0x1d6a0a2c0f30289 0x3cc6b8457381e6 0x50607981408aef) (w 0x29722c0c0f3143d 0x3cc136459181e6 0x134607984d084db 0xc522cbc0f3100d)))) (q (q (q (w 0x3cc383431581e6 0xf9e07983e68b3f 0x1d42230c0f308c1 0x3cc16145ab81e6) (w 0xad607982b48587 0xf822d9c0f30be1 0x3cc42143e181e6 0xdde07983768b7f)) (q (w 0x482219c0f30865 0x1459840f381e6 0xd600480348243 0x3582247c005091d) (w 0x144fb45c199c6 0xc560ca83148b93 0x9ca2eac07709a5 0xa7c08545db86a2))) (q (q (w 0xe641c280948bbf 0x22bc3e145e382f6 0x14962c685248bcb 0x14c217dc2fb0da1) (w 0xfc462e85b7048e 0x17a65808c20848f 0xd5a1fac3f51475 0x19ba2f8c355008e)) (q (w 0x19ba2f9c3711522 0x17ea2fac43b0bf6 0xda41a5866f042e 0x85e1cc839713e6) (w 0x85a2fdc4e50cf5 0x1e0c29e843b0562 0x1ef46828d151276 0x1ecc281819114d2))))) (q (q (q (q (w 0x14f64f987a4842f 0x130c25e84b907d9 0xee41a7845508ae 0x341439687230d4a) (w 0x115e1dc855087db 0x29b21a4c34910c5 0x1f1a261c6070392 0x1aca199c59b0666)) (q (w 0x73418342a38546 0x8641c9827f0642 0x1ba44e3835b06d2 0x134a1adc2bd0db6) (w 0x5422d84e107ee 0x256c47b89bd09e2 0x3414396812d13d2 0x10d42058cec87ef))) (q (q (w 0x116e6828713087a 0x641e784e507c1 0x4d427588e7086a 0x13dc07744eb84b6) (w 0x1546106885881df 0x184626e84c70429 0x159421384c709b9 0x186668286a504b6)) (q (w 0x245a2eec5dd0245 0x373c3f6461b857a 0x1f040cb88028c67 0xdf40ce87aa8c73) (w 0x26c43d8419d86d2 0xc9c48f4645825e 0x1d1a323c00500a6 0x5a45f289851596)))) (q (q (q (w 0x191c0c88d150e66 0x19260cb8639025e 0x1fc4534816917c9 0x19660cb87ff025e) (w 0x5a45f285f51309 0x196439987830b0a 0x30341558d15005a 0xc9c323864906d2)) (q (w 0x65c7018639025e 0x37d22fac00500a6 0x18e671c8c0f1c3a 0x6440cb85f51c06) (w 0xdb411080f28beb 0x34744e585bd0d96 0x3ce00280530106 0x1e9419f83830735))) (q (q (w 0xdc44e546478d32 0x3ce002805301e6 0x64414f81f10a79 0xaac1a2839083e3) (w 0x192609d80f28a7b 0x14f43d286570f56 0x1ef40f886b3033a 0x14c0c88e390c8e)) (q (w 0x1ecc3d187b5000a 0x147c32a419d8f42 0x1ef428186530f76 0x1af41cd8585096e) (w 0x1ecc19f83830da6 0x17d423f8e03033a 0x38e42fa8e030576 0x266c719419d9c06))))))))) (q (q (q (q (q (q (q (q (w 0x11e447b41f1800a 0x644c081830ef2 0x14ec29c84410886 0x12a42b889570a4a) (w 0x34543bb81d70b0e 0x1eea15dc7970e92 0x1c4c39682350ca6 0x1ebc10b8d050a76)) (q (w 0x140c0ce80050f42 0x8d62fa847f0f66 0x4ec15e8503122d 0x12a61b4837d0f56) (w 0x1ed412880e70361 0x6c609d87c10f46 0x1ebc0d88537042d 0x11fc3d987a1046a))) (q (q (w 0x674190800500a6 0x13546a442178bea 0xadc26584c7190e 0x247c3bb87710bae) (w 0x1e5c41083770a12 0x140c31284f51a2a 0x85c0e1827b0f7a 0x8d43d187b50642)) (q (w 0x14c23f87b30f82 0x7c43d281f7000a 0xe442fa8e03033a 0x7c40c887a50556) (w 0x6743e082350952 0x11fc3d98e030f42 0x7c600280530bea 0x208419285d70dd9)))) (q (q (q (w 0x1ed428183771966 0xe6c3de815d0f46 0x14c70187a10952 0x1ef43598649000a) (w 0x6441c8839b053e 0x1e8425487a30f6a 0x7de00280531c06 0x1e8428181b10f5d)) (q (w 0x7dc190800500a6 0x1f0411a81f105ba 0x17d423f87b3033a 0xc843d183768363) (w 0x1f0411a82dd03ee 0x7c423f87b3033a 0x6c40e1827b0f7a 0x19ea0cec5f51c06))) (q (q (w 0x88430584e50aba 0x6c60d482bd0436 0x8842b541f19356 0x1a241ab883d0436) (w 0x142c18441f79a3a 0x6da10bc63d1966 0x4140ba42358ac6 0x1c0a082c38300be)) (q (w 0xc243ef425189ee 0x20c6f189c886af 0xaac1a1839886ef 0x11fe0c8819d0737) (w 0xcac035893102b1 0x6c04b809f012a 0x1340678115020e 0x16405a80510722))))) (q (q (q (q (w 0xcf46fe806902f6 0x6742818e3d0722 0x13627e847f0322 0x6ec0bf81190055) (w 0x247c62b405180d2 0x14dc1cc8321068e 0x127c1c1838502d2 0x11fc0ce8191009a)) (q (w 0x15546598c56809b 0xda41c1838502d2 0x166026847f033a 0x351455484b715e5) (w 0x2e3415e8625120a 0x140298c5702d2 0xcf41a3832108fe 0x6740c880590722))) (q (q (w 0x6c105805080d7 0x6e0dd8033058e 0x82c08a89310141 0xd40a6817b02ea) (w 0x67403580690036 0x6e0c880590722 0x32411884d9179d 0x67402c801b01e2)) (q (w 0x186c329401b8322 0x315c6dd8177001e 0xe640038347004e 0x331a013cb8d0276) (w 0x271c32985df02e2 0x13bc241872f0d12 0x1872019cb8d0276 0x136c1948c571966)))) (q (q (q (w 0x9c019844d0962 0xea471e82d518e6 0xe0c1c28c0d0212 0x13400d849f06d2) (w 0x67400280530322 0xdf45c9401b88fe 0xb4a00dc19d0036 0x1bf415d8cf30f22)) (q (w 0x1c0118dfd18ae 0x1adc5c88c730016 0xac4144800500a6 0x9e14f86b3054a) (w 0x412026c0f51485 0x33402681bd0296 0x197c0134051867a 0x6440ae849500a2))) (q (q (w 0x210400d82a508fe 0xb341a04027833a 0x6740138147001a 0x9e00d82a508fe) (w 0x30417e87090025 0x136c11880b502ea 0xcdc08f80370122 0xbf201bc0cd01e2)) (q (w 0x53400982db0e12 0x47c0ba817f09b6 0xdc0de803500be 0x1419e80cd009a) (w 0xad432d800e8027 0x1bf45c6800500a6 0x1c006800b034a 0x194c15a8cc6806f)))))) (q (q (q (q (q (w 0x3400581a50dfa 0x37f409d80f3000e 0x3437e81a5006e 0x1adc5c8800b000e) (w 0x6740138013171a 0x11fc0c8800500a6 0x6c14f86b3054a 0x331c11183588017)) (q (w 0x113430e86530c46 0x4ec28180f30066 0xdc37e81a51bfa 0x2e3435b8c73000e) (w 0x303408483a905aa 0x2c1b4837d0706 0x6c14f82a50d66 0x14029819108fe))) (q (q (w 0x12040ca8b90800f 0x247c2358cc28017 0x6e1ba8cb28027 0x6441388abf0015) (w 0x1fd2013c007033a 0x194c0b4823b0636 0x9543e185150c66 0x2c4018ddd0c66)) (q (w 0x6740c88343068e 0x1c3e1802706d2 0xde15283988067 0xe1a019c0330322) (w 0x9c00380330d56 0xaac2aa819c8067 0x1340ca8356809b 0x377c00380330016)))) (q (q (q (w 0x1c0ce800b0686 0x1b746a0827e809b 0x25dc68e86b30302 0x1f143eb82bd0866) (w 0x1402981950c66 0x196c2ba40518476 0xda402886331396 0xa9400280530066)) (q (w 0x134003825306f6 0x5a45d5404d804e 0xda4329823b02ee 0x9c00381950fbe) (w 0x112a028c04d0066 0x26400540598686 0x272202fc191153a 0x25c03781690aea))) (q (q (w 0xbc423280d5021a 0xcc0c88ddf0112 0x14402f82b1009a 0x9c130825f033a) (w 0x14402f8387000e 0x9e003819d004e 0x11c2019c19d102e 0x1360ce8027067a)) (q (w 0xc2415a86530475 0x1402982f912c6 0x11b40ce8027067a 0x13414f86b30066) (w 0x6543eb87c50c66 0x9c19e8395000e 0x3232026c191033a 0xdcc401817704aa))))) (q (q (q (q (w 0x11bc4b140518a2a 0xcf41b9851500a2 0x1343e187ed033a 0x1c019846d004e) (w 0x644013833d176a 0x8441c84007833a 0x48a013c3430236 0x52427d40338786)) (q (w 0xb244e5404d88d2 0x17e13e86b280a3 0x19ba035c1fb12c9 0x17bc0db85390492) (w 0x2bbc29484d50bda 0x1e0452f40898c5a 0xc8c3208089088a 0x25843af8777064a))) (q (q (w 0x12fc4a48d15005a 0x1eec0cb87fc8113 0xe141cd8cc6812f 0x226204fc1910706) (w 0x12dc27e80a194d2 0x4942968898819f 0x1a943fe80cf02f2 0x306c08d8d0501aa)) (q (w 0xac404886b311b6 0xcf40668391053e 0x9c40c88069198e 0x23c6d24069813e) (w 0x282047ce33000a 0x5fc27e808f096e 0x331c15880cd11b6 0x1c0c88e330722)))) (q (q (q (w 0x23e034809f04e2 0x24619e8093198d 0x23e04f8271011e 0xbd2048c2710121) (w 0x12dc50882fd05ee 0x38cc188811f198e 0x1ff445b80eb0122 0x119c0a480c10176)) (q (w 0x1a404780c9016a 0x1740c8809f04e2 0x25c0028861000e 0xd1c6ca40698476) (w 0x1b1c17c8cc6811f 0xda048c3950ca2 0x290443b40378346 0x11d455384ef0fba))) (q (q (w 0xf4c208872d09a2 0x28841068d050f2a 0x1ff408180691186 0x12540b488b71b86) (w 0xd1c4b186230c7a 0x256c57988f68127 0x14546e9866c812f 0x1f7468a87830c46)) (q (w 0x27e1a389631082 0x250c00780350fb9 0x12c452880d501e2 0x21dc15e8aa9089a) (w 0x24c68286a5013e 0x136c1a389630c46 0x1ff4002886100d2 0x3c401a800e8127))))))) (q (q (q (q (q (q (w 0x1e7404fc4b114a2 0x21dc15e89491366 0x8aa050c00510c2 0x131433d86bf1aa6) (w 0xdac021836f0aca 0x39c07085bd1396 0xaf438a8a4f0256 0x2d405087dc816b)) (q (w 0x1a4461882710ee 0x240c3fe800510c2 0x237c68e86890dba 0x2f2440240a18126) (w 0x104412685350092 0x283c04b84cb098e 0x288410685210cd2 0x197c45b8dc30c4a))) (q (q (w 0x1a4461809f089a 0x1ccc04988df0ffa 0x27e0508d150f06 0x145c050c3250c85) (w 0x132c2638573071e 0x274c45789c10a2a 0x1a446188270c4a 0x6c68a87830eee)) (q (w 0x218404f87dd0a2a 0x6e04988df000a 0x27e32f803f116d 0x1a408884210fb9) (w 0x6c25b809311be 0x12ec38583fc816b 0x4cc09b843901ce 0x15a403e8533084e)))) (q (q (q (w 0x209c05a86b31132 0x1443080691186 0x101c25b84950ffa 0x2d62b3801b02d6) (w 0x1a446d89d91131 0x197c6e182148183 0x1a406080b510ee 0x331a05ac01b096e)) (q (w 0x68c158809913e6 0x1a4485843b021e 0x33600d816b096e 0x33446d86251221) (w 0x24c46f80b511a6 0x370a00dc01b096e 0x6c034821502d2 0x2d600d84928127))) (q (q (w 0x22dc6e1813b012d 0x12dc05a887702d2 0x6c3fe80690126 0x3ac28988b68037) (w 0x14430801b1152 0x236a049c7fd00d2 0x21dc6e1803f0eaa 0x226429986b30126)) (q (w 0x6c45480eb00d2 0x22dc3fe800510c2 0x59c1b6806a807f 0x1ccc4e385f3061a) (w 0x23b437389610d06 0x1d744aa869f0d42 0xe92035c2bd01d6 0x259437083710bb2))))) (q (q (q (q (w 0xb8c58d4093865a 0x12e425e80938126 0xc340b3853f03f6 0x258434187331986) (w 0xaf434f86a111da 0x18a425c8772816b 0x257c44c40cd88a2 0x6c45480eb00d2)) (q (w 0x33e3fe800510c2 0x33c04981fb0669 0xaf40668103128e 0x6c45480eb10ee) (w 0x230c00288610ffa 0x5c2624093904e 0xdc436e81b7061a 0xc9419188490e7e))) (q (q (w 0x273c4a3809302ce 0x1ac0998137016a 0x3ac43b82bd0206 0x21843fe801b1152) (w 0x209c4618069000a 0x3ac43b82bd1a8a 0x22a43fe800510c2 0x1094359406b8036)) (q (w 0x165c29580770127 0x6c45488c3104e 0x6405740b58ffa 0x2dec066c543079a) (w 0xfcc02080eb0ece 0x1b6c49d872312aa 0x237a067c2bd14f6 0x255406784bf016a)))) (q (q (q (w 0x1a4461882707e6 0x144308877057a 0x144400d88a90ffa 0x2d43ae40cf80d6) (w 0x1ff4002886100d2 0x6c45484bf11be 0x1ac28888770c6e 0x150c2178898816b)) (q (w 0x23b439087330946 0x128a078c0690d42 0x1c8c49d8b7b019a 0x3c43ae81371a0a) (w 0x22a40758069016a 0x230c41387fd0036 0x1444002886110ee 0xf342a140b580d6))) (q (q (w 0x14442af85970946 0x237c07f8090819b 0x128c35984b7097e 0x22a4075801f03aa) (w 0x1ff400288610036 0xdb43404091833e 0x24429589c706e2 0x1ccc18681fb019a)) (q (w 0x23b437386830e42 0x2d44e7869f0d42 0x1f7403580cf0642 0x209c43b82bd007a) (w 0x22a407580691186 0x1ff400288610036 0xe4200dc03f0cbe 0x5a2035c3430532)))))) (q (q (q (q (q (w 0x165a00dc03f0036 0xac4c5403f89a6 0x14aa001c00317d6 0x256c270802b80f2) (w 0x48c44c84071236 0x118c36480fd16ca 0x21dc46188271776 0x21843fe80db0cbe)) (q (w 0x93c18640918f76 0x347448d86dd00de 0x36c0488009016b 0x133426480690ffa) (w 0x21840b48877057a 0x237c32f8003000a 0x6c26b87bb099e 0x68420c4009896e))) (q (q (w 0x30600480c08123 0xa844e980910fb9 0x24034865f0182 0x22dc0348a208013) (w 0x7cc01440918012 0x7041ed86bd0bf2 0xa8460b809f0c42 0x27e46f88b7000a)) (q (w 0x1a444c84410419 0x133c04f88db116e 0x12dc00d84d70f76 0x1ff2004c0090122) (w 0x1a468286a5061e 0x6c3dd800510c2 0x2600486b31132 0x243a00dc13512b5)))) (q (q (q (w 0xc4a048c0170032 0xc3204fc0470092 0xaf418640c181d6 0x38c24d84fe819b) (w 0x3c614b86b2819f 0x2242079c22f0d65 0x1e3c35940f589f2 0x200c283889e820b)) (q (w 0x247a083c8bd11be 0x103c10341098b56 0x1c8c1e680190082 0x23c44ad891b042a) (w 0x206c458890b1a0a 0x642cf410d85ee 0x1fc41a787f4821f 0x3d208ac7f30ff6))) (q (q (w 0x10c450940f585ee 0x1414981be8233 0x62c02484568237 0x10fc1d5832f00e6) (w 0x240c390893d07b2 0x1e6410a890b01d2 0xee447f8d1d0f2e 0x47e2f3816e81d3)) (q (w 0x5260ef84c50d71 0x26f454283890315 0x536682872d0d4a 0x13dc03981371391) (w 0xc3419281df0d6a 0x347436e82bd1986 0x33607580cc82b3 0x242a045c2970115))))) (q (q (q (q (w 0x26742f4416b888a 0x5be10c81cd0e52 0x5c6430850710b1 0x5d60d481a704ed) (w 0x228a0bbc95d01b1 0x94c12c417b8eba 0x6062c3808882ff 0x1f2c430818f10c5)) (q (w 0x1d120c7c85510a2 0x6962a5819d89a6 0x22da0ddcd93119d 0xc5442c41bf856a) (w 0x216c40488510f96 0x33b421684f08383 0x21443bd861883e7 0x24ec51c887110fa))) (q (q (w 0x140c0f942079a0a 0x7ce68286a50316 0x59c42787e91419 0x2b34438887d10ee) (w 0x4ec09a8a390a06 0xb142b186d48423 0x341439681f2845f 0x14442a041f38276)) (q (w 0x131435f4231887a 0x8c42cb422b8456 0x256c03c87330a56 0x8ee48d88311a2a) (w 0x28a2126ca7d0d65 0xf9a127c5590ab6 0x8c43bd84e1098e 0x97e073818c84a7)))) (q (q (q (w 0xae48d802b12b5 0xac07380e109a5 0xa5e3b5876484fb 0x4ec2b688b10cf5) (w 0xaae039818a8533 0xaee10f85d30b71 0xb1610f824b0b71 0xb1e22084eb1791)) (q (w 0x842042c0850d65 0x12dc04b42118e66 0x93a164c5031442 0x83443742d39546) (w 0xb6e243886a85ab 0xf3c1eb8a9f1299 0x97a178c6f709c6 0x4ec164425f80f2))) (q (q (w 0x13cc12d84e485eb 0xfc43528429077a 0x341448582eb19da 0x21d443582db10ee) (w 0x632175c871101a 0x1c3c39f89030c6a 0xb6c16a418d8e66 0xbe6164847c85ab)) (q (w 0x1254510845f141d 0x3ac2cb84a285fb 0x1c6417e847d0772 0x96c12f800109a6) (w 0x1a9439184f31472 0x345468283f10e66 0x21d4435885110ee 0x12c217ec871101a)))))))) (q (q (q (q (q (q (w 0x181c26181c90da2 0xc3e27e84fa8613 0x3a2188c46314e9 0x261c41340e98b2e) (w 0x52218ac1a9035a 0x1cd20a4c1fb034e 0x38f20fdc543159a 0x23cc2008af11c3a)) (q (w 0xb6c0e388788653 0x340c5c682a507b6 0xa7c20c41c78d7a 0x240c01886b30657) (w 0x2b343e6873f0342 0x240e384b70e4a 0xcb6329886f0a06 0x243d584db038d))) (q (q (w 0x140c196865301b6 0xca435941c790de 0xcb668286a50062 0x2f46fe8347006d) (w 0x340c258844d03d2 0x341439680050d7a 0x288405e403781aa 0x13ba0f4c4b709b6)) (q (w 0xdc22688910a06 0x194c00481e90962 0x3414396832d01aa 0xfa01bc005038e) (w 0x20c412f801b1472 0x1a94438880d10de 0xcb40f080410e66 0x246c4ad8d151a0a)))) (q (q (q (w 0xde01b847d01d6 0x3454015873304a5 0x224428988b11036 0xfe01b8513117a) (w 0x194c68a821112b5 0xdc01f886f10d6 0x9f429582aa807f 0x22f440d88b104a6)) (q (w 0x1a9468a873303e6 0x84607381c79a0a 0x84444881e10591 0x21aa108c03f006e) (w 0x844406886f040e 0xfe01b8005007e 0x206c458823b1121 0x20c443542118a26))) (q (q (w 0x11f4075821100c2 0x1ea201bc037007e 0x7cc428403f884a 0xdc0f9c85910aa) (w 0xbd405e4037800a 0x18343118651068e 0x140f484b1089a 0x7a606a87970ee2)) (q (w 0xaf419680eb08fa 0x10943d54211806e 0x6c35984d308c2 0x96c40688710a66) (w 0x3ea11dcd050d4a 0xd1c25880d10172 0x109c23e87ab096e 0x8ec06a80eb01b6))))) (q (q (q (q (w 0x2034437886b04be 0x3414352821110e2 0x5c0ac40b9806e 0x381c0f081331036) (w 0x256c2898031061a 0x1a0c68286a51236 0x2242018c2bd0f2e 0x39c23e82f5038e)) (q (w 0xdc2b3803101d6 0xf8430840318172 0x96c103801b09ca 0x21ac3bd8a3904be) (w 0x21c4406887d10de 0x1ccc35280b90062 0x6e0028d151a0a 0x2cda018c00503e5))) (q (q (w 0xde002843b1c62 0x62a00dc01b0061 0x341435285bd1402 0x18a426e40b98d66) (w 0x10dc2b6855d087e 0x11341d984ad0c1a 0x341438984b10966 0x1e8a07dc7970ee2)) (q (w 0x56641587c50222 0x10fc0ac852b0abd 0x276448582150376 0x4ac22d80fb096e) (w 0x35435980b9030e 0x1ddc15e80db01ce 0xb4c15a40b99a2a 0x248c0e782490522)))) (q (q (q (w 0x10e41fe8989136a 0x15b409b870d0d9a 0x5d42b4845b0a56 0x1b2c05c80fb80fa) (w 0x139c2b382bd1a3a 0x2e607380e101d6 0x9b416d81110f99 0x134c039818b0b22)) (q (w 0x1dec406887104a6 0x9dc2c283b08377 0x10ec16d804715be 0x94c312859109a6) (w 0x15a43bd880d10e2 0x1b2c0dd86b31bc6 0x1ccc3bb86a50e26 0x38468a8d051a3a))) (q (q (w 0x2e43d5887d01ce 0x36c00d80eb08fa 0x12cc23180328173 0x73457240338962) (w 0x1a0c03786b3061a 0xaf43cb891b0a66 0xafc26982528377 0xa7c14281cd061a)) (q (w 0x1bc03980790d66 0x246c29987330d06 0x20344388d150f2e 0x1e605c81bb10fa) (w 0x11340098321018d 0x21ac15e889f0ec2 0x4e3cb87710d06 0x182c2a482210339)))))) (q (q (q (w 0x224c34984330ac2 0x1e5c3b882bd1026 0x1ebc00986b30173 0x38407380db08fa) (w 0x1e4435856701d6 0x1ad405c81de8027 0x4cc192801709ee 0x256c6a2830d0082)) (q (w 0x1e5c34180131236 0x227c4358813057a 0x6a009c56700f2 0x852009c01302d2) (w 0x285c25840799c2a 0x2e61a384db12c6 0x1e7a0cec1a10655 0xf63da87a3007a))) (q (w 0x258c25882fb01a1 0x67401e834709b6 0x3ec35940d18cb6 0x139c2b382bd01a2) (w 0x1a9412f8d1d0d96 0x68c47d1a0a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,8634049122225565851783),(2,183),(3,1761313),(4,1917034),(5,810742502202245153),(6,98967590600851),(7,1053922586415644778),(9,9150625494332132818975),(13,1040451373172523039),(16,1941675),(17,98967590600871),(18,109412682498185),(19,6936736968023016128660),(20,8486322025807343861928),(21,123615579906890551083130902),(22,66527433523256),(24,981886976972292127),(25,8523382169133892862102),(26,10537328779),(27,136904700469302),(28,1035924132904878113),(30,5756068730579689136152),(31,1121496374517874712),(38,8117553798961654112403),(39,70730646787462470421659686),(40,8043483040905179914295),(41,12214255649),(42,777481961752963220729441509426),(43,896339319089083022074815307806),(44,1384601),(45,7453272829182474403979),(46,14362001441),(47,792727004046802990),(48,1117010367815032890),(50,66497856833787026402918539),(52,15704342561),(53,846772948555792537),(58,9187293797554407727119),(60,85767813185568),(64,13651108588432176685106),(65,34758794277445106609111062),(66,9597673518),(67,59485062437019639940397353020015870024),(68,299615645498839314926544371745),(69,8892366574258851537069),(71,1121528813870317721),(72,517972787932028935),(73,16711360558),(74,101716369547403),(75,65289926773522866186215450),(76,132502493855897),(77,119309226369078),(78,96217804775454),(79,58830448975883),(80,13872496542763148828713),(82,136905372278944),(87,2028471242300489109506482273075206),(90,4746544413844701197895758948589590),(92,111834825761259948608479282),(94,8043600154838469697559),(95,8634067138824306352275),(96,11437373169107428753439),(98,950359589014364275),(99,12349464729),(101,108203325485551235583762470),(102,93695994163116321102151711),(103,8296332498741585417643786171047959),(104,186345023612115910392282960889241510540365425522442258),(105,1040455771018895529),(107,15089589791725851959306),(108,131953609867318),(110,544997684231725112),(111,963853891261620254),(114,11437373171306787553299),(116,67792960517181003908560911346530779167),(119,212942008510136900825406062598),(120,132503030833198),(121,102815948431406),(122,103371644061172647422779414),(123,96218610139289),(124,1085496165607530656),(127,96218878550169),(128,132504909750408),(130,9150666051479267237934),(131,9150639022727563731031),(132,2454458798891753058010987684618274),(133,8633913992795529773216),(134,65890700316498841330507798),(135,23576673127328011427897354),(136,132502896484505),(137,14630494286),(138,8486484176280622923806),(139,544998782937825309),(140,109411956121223640170160143),(141,129208052736173),(142,981870486713802783),(143,62478746436214860944300384128707657782),(144,103915124400182),(145,14228750536),(148,15089589791726120427526),(151,136349643120670),(152,114860719424477891580616733),(160,143611321533501596293037899782),(162,222846737750257574251306500102),(164,30829711536184471387717638),(166,156547502900490542402913964823707813822470),(167,14362787926),(168,1040455770481967273),(169,7261682063565781206096727329161263),(170,8043591158639566749851),(171,102815948193838),(172,788191509790031896),(173,1080966171056357408),(178,132503299317935),(179,1585333595462623264),(180,1794162),(181,62128313147424),(182,67133519155187911042231414372339908647),(183,72844274655902706757886055),(184,579421831557859770564293869599),(185,4243161012352003268634),(186,166029410197518),(187,1117024663346004022),(189,57494912166266087438690674832132268058),(191,6973680004563905896616),(192,299615645461945826779125268513),(194,102816149667997),(196,1002817873374779577945752330262),(197,1288047087694594062),(198,874050957662197947152369704974),(199,72544183090873843270991904),(201,10551785325185745502233),(204,5905817625),(206,128655344132253),(210,34458297014635613919461382),(215,91819019944070),(216,503637012683250568798615480422418822086662),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,74962256293718157952106630),(222,99515601338502),(223,38884340721807060691254760756008468511),(224,8043618185734082969631),(225,102264782405665),(228,136903762043084),(229,194621209362531),(232,255045873156951779398740230154),(233,13208413748962376736809),(238,136903225057395),(240,119859250315291),(241,1121523315976298665),(242,311),(243,72544183234952194754797647),(244,5050859798150400182525860878999575),(247,119857237131296),(248,4125794401421121043079227024865435404541706246),(250,75264524655593275434262662),(251,247606143921333798935885725702),(253,1585399024860200992),(254,931039717331005828323848421448),(255,247605539200129040543652315146),(258,6899902025021552533650),(260,486447589735653418),(261,121510733349021),(262,6107562016),(263,911199133143313345303431209014),(265,86446239720617418101612558),(266,6174736416),(267,5755929149781794578492),(276,10994520702001000833034),(277,262457192598933338477446643718),(278,14905446625006609326090),(279,2312328408058450683973249662074895),(280,193519348719648),(281,119852136398878),(282,2028369720335754596056372753874959),(286,4243233054552609906714),(287,98968060395688),(291,60149737269758787654810196241998233606),(294,1040455772025577518),(295,202317723639887),(296,1472695771055865862),(297,15054128497742993547296),(298,66528171483165),(299,121510599155912),(300,810744701695393960),(302,1121528813870252205),(303,10551893424771143294983),(305,544998784414605372),(306,842273747646120104),(310,1012721392360838498943123038222),(312,12617851033),(316,75264524655623515695079595),(317,16174768285),(320,851283145722814632),(327,98967590625448),(330,1062952328142102685),(331,70730646931577661048053802),(332,4421711386238358975924283461820422),(333,119857237065760),(334,12618608874393092939858),(337,16174686254),(339,8892389088408227872910),(340,136905372631213),(343,132503232192542),(346,279806791333785190817274806303),(349,1630361895557357613),(352,63779392733266),(353,143617366974359995321851920390),(354,13355924648405873598509),(355,3925385819705789055908942782879184890057973787),(356,968323949811458074),(357,8080493645739030790198),(359,1450030),(360,1116995523670302840),(362,1080983769819070496),(363,819754100241612915),(364,12470525977662262501394),(365,131953878245434),(373,594281949503769981227056234527),(376,534985032062125982989581180713570436505676),(377,1121498023853416620),(379,517963990832963606),(380,409874847238447130),(382,4746653355894327894513586490572831),(383,117659959230487),(388,616566985868115293249096302707),(391,986403780672307293),(392,9187514497032605311176),(393,58830449360938),(394,15704399907),(395,1585333595126628381),(396,103371201177185291808202822),(397,5755866086741151023163),(398,8597025012095827361942),(399,517976086736068650),(404,5801385706677262006580896136945686),(407,2332724718724998253256490438705158),(408,8855419042361449373723),(409,9187564043223495475315),(412,131956025327646),(413,131948911910927),(420,8855274924974552252467),(427,1117024659453141020),(429,129361556740872428124037146),(430,74962293200719305290121384),(433,1072109273214080734491128037431),(443,56219293610941029929926678),(453,12322934004626561294350),(454,851283145655648417),(462,616528899539132577154924429334),(463,1859771),(464,132506990575792),(465,80273610948623),(467,9187564043223227007144),(471,13577884630811243511856),(475,67797402372312751034125638329254379530),(479,12027664488512367419398),(480,12027736550504451858438),(482,103366957998188231465033759),(483,1040455773166362759),(484,1040455773099180166),(485,409875398806208543),(490,74962293200719305894133932),(492,1504253408134668358),(494,114856808354507317928738876),(495,9187577553474769576146),(497,463901001343385614),(498,2028466291749552971558727704526862),(499,15054128486197316149280),(500,136900942184478),(502,2332732150294538076734308196016134),(503,7890052946971171092316472484290583),(506,13355924648407215857675),(507,156547669236544085281509733718415139659805),(508,12175256455500821782538),(509,12175328513094859710474),(511,75264524664632364552863918),(512,86446239720617418101612566),(513,1035883992542601231),(514,7261870236196289693586831184224263),(516,12175256457150223441930),(521,132506856513705),(523,136354072559709),(524,8633913992795529674909),(525,113652235457531251960594505),(527,1116940541712662558),(530,16711540889),(532,117269752556261899925921871),(533,14020507366507517141052),(537,264949393729525270725957795871),(538,1504246261309063182),(548,132506654941360),(551,102816686669997),(553,1117019163975868536),(557,43435876941838),(558,12470404365078758055954),(566,131951865233441),(569,1540278906014588953),(574,1753174),(578,421969577030705656456758333513648002187274),(580,8855491060922825105507),(581,102816081518622),(582,1711431637256331309),(583,132502426722358),(584,1414234190802993194),(585,1532018),(588,1080965626938466416),(590,1080925486374404118),(592,1540279456911474710),(594,1540278906820018198),(595,972895731106128019),(597,264949393471234821048244518918),(605,1787947744971800582),(610,1823976541990764550),(616,297135835857889432578000748568),(617,1841990940500246534),(622,1747451636638908488),(623,1053962165746810910),(624,1837523629186318408),(625,1769969634775760968),(626,1751918947952836614),(629,3724613747799608054975243769990684050920300571),(630,1558296054712647754),(640,104580717454762406530474014),(643,4243233072146943696927),(647,1837523629790265373),(653,16174547005),(654,16174719136),(657,14942272545964605792262),(659,3394561215127013769238),(661,15089702383366206349318),(662,10551893420373029634070),(663,34760565381070958293868591),(664,17531121683048928624328710),(665,355810211233259542),(670,136901815509152),(671,193520221224992),(672,193520221159456),(673,193519952724000),(674,222657816272968),(676,194620672491619),(677,194621209395299),(678,15705333875),(679,12766200791903456444442),(680,981884779694047264),(681,109412029908202684592807978),(682,16711549081),(687,224307083714632),(690,14351814606019314769930),(692,355810211233259546),(693,247605841542286926641138581510),(694,14351832620417824284678),(698,981886983817388059),(699,1825612476385536330874805383479311),(701,916150591327488634579128811570),(704,1837523629521862681),(705,481918149437284378),(708,132506654998697),(714,13282160193960348811304),(716,13282196226605859799080),(718,1010267275345448851108805279782),(721,12323321301549594304543),(723,8043618185727237677083),(724,128104447197230),(726,96218878574749),(727,9150666051479267508390),(729,52174227224088951577941800193437548550),(730,702645112874147868),(734,517946396431958042),(735,2028461336663004930983957629059078),(736,8633913992795529773191),(737,1121528812863561843),(738,96768768434215),(739,3800385095994014294027),(740,1116996073761800344),(744,96218878509089),(746,123614399202678192780468234),(749,91276150149420264703877134),(750,1085497818096500936),(752,1612345298024603689),(753,544746815925295618040519557259),(754,85767275937822),(756,517972787999858726),(760,1414163272303001611),(763,616566985941785177053134708909),(765,247603725516224686323537100806),(769,481935193209544730),(770,132502963200081),(777,132506721820832),(778,8634112156672665083962),(779,8634112154473641828406),(783,91277847448039477437923375),(791,13909362977973501091862),(792,136905641074802),(793,102265050841121),(796,136899936362526),(797,15053083657681976754216),(799,1080992565912092720),(802,74959009171304197057134617),(806,247723820377620494),(809,1925234),(811,136901748498592),(816,1080930438875078768),(818,136904701190259),(824,1121528813870080169),(826,103367400792108542871592982),(829,14315123789751604543522),(832,15089887040847405711394),(833,3449143),(835,75264524655623515695136942),(836,3547451),(838,131957099700254),(840,851280397144834163),(841,136347294523470),(843,132502762291357),(844,136905372278899),(845,1819518574713471015),(850,3514655),(854,14647165183078376472610),(856,199018853261347),(857,1425454),(859,12081045616),(861,3186987),(865,12618117938602933084182),(866,62129588265008),(868,1121523865262686420),(869,3547439),(871,1765437995051483176),(872,134704335847539),(875,32040297801453765893636102),(876,8486186851839771033647),(878,3547447),(879,1035926882221416550),(885,1693419988129865753),(887,1630431714076123171),(889,3187015),(890,66526561099856),(892,104580717454739866206322714),(896,80273610948638),(898,72846414644858892733243558),(903,3383631),(905,3514703),(907,3187027),(912,3449175),(913,3514711),(916,517973337956999210),(917,534855082268526168386226962446),(918,3514715),(920,1085494515534741673),(922,131956025802833),(924,103366241181856),(925,8560329705972183711912),(926,391858252256043039),(931,16106790942),(932,3449191),(933,3481959),(939,3416427),(940,3481963),(942,10551929453568162258970),(944,1666398390298755122),(945,12617900065),(946,8634112117639532363818),(948,16711491744),(952,3449203),(954,86447346507247450219020379),(957,1585333594590093344),(958,1558331239084736590),(959,396364600662482975),(963,114860719424482289627127837),(964,72544035498868367010684970),(965,9150670557827942449320),(968,9150666051479267647654),(970,7785513052),(971,420),(972,424),(978,810742502202212376),(979,1117012560395837527),(995,9187564043773251289260),(996,4464630041924313251928),(1029,819735405792378934),(1039,62127708831773),(1042,23879015370781403396653070),(1048,3247018813573319352342),(1050,842259452384034894),(1054,32989308600346),(1056,136901748301977),(1058,1540278906819895321),(1059,1666395090622799925),(1060,1711434386572542012),(1095,126454038577185),(1111,5368971293),(1147,50583642456090),(1149,8486484160886587252763),(1150,126449676247070),(1151,463919145969901590),(1152,1053962164874338334),(1153,3547423),(1157,5906235424),(1159,517972787932479526),(1161,66528171884636),(1162,11142297321521979711530),(1164,64986515114354248252702858),(1165,17594266599438),(1166,1040450275608043655),(1167,66528171720760),(1169,11142315338119512449038),(1172,4237642543514947281423974719777342669803847714),(1173,1116996623987441784),(1174,13577348635934796931113),(1178,1288059732078305294),(1181,3514721),(1182,3481935),(1183,93693927983656080322551830),(1186,707150362641645626),(1188,416),(1189,1657456619972001822),(1191,827042477460455760500823244872),(1192,3481903),(1195,463901001410535438),(1196,32438948806682),(1197,17594266632214),(1198,1117010367546597430),(1206,132503769120943),(1208,3416411),(1212,96768768565387),(1215,13208413754460270542886),(1217,1053905541636317214),(1219,62129588420650),(1220,481918149437308975),(1223,1035930179346415643),(1229,1116994424628682904),(1230,132502963200105),(1232,10551893420373096783894),(1233,8486484158686758821927),(1234,74962256293718160435437736),(1237,29922832695026112912244742),(1239,13208332681418425950255),(1240,136347294523422),(1242,11142315338119445266446),(1243,571996609764109550677930729494),(1244,190221619118106),(1245,26391433527334),(1247,12987624852550708854816),(1248,208914994790429),(1250,103915594293390),(1252,17044175241230),(1253,517946946456313882),(1254,193519952330781),(1255,10551929453568162258958),(1256,111230362982076266950041708),(1258,1711429987989159996),(1260,62128313196576),(1262,13318999609771288756258),(1265,13872496542212252172313),(1270,1914056233065988110),(1271,481935193209561117),(1272,12349341745),(1273,12148146336),(1278,96768432914478),(1282,1657386792460812367),(1284,1035930179346415677),(1289,1630365194696540234),(1290,12766128801383990583374),(1296,6107627552),(1297,1040432681274703918),(1298,1657386792527913033),(1300,1657386792527921231),(1302,1085494518957400233),(1303,1855545174051389472),(1307,12322785372643577421855),(1317,8855486620552029077654),(1319,10551803340134145040398),(1321,1693481565412073588),(1322,1040450275608019079),(1329,13208413754460270772294),(1331,481917599077490714),(1332,62128581705807),(1336,1630361895557636173),(1337,7302553858654636807934968194465862),(1339,1121530461929537689),(1343,12322934004626561294410),(1349,9150638968851158327395),(1354,792729753094414482),(1356,1053962721006289067),(1358,132503701921952),(1360,9187564043226314358984),(1364,63779392602162),(1366,12550791325),(1368,282280555275775397087943393298),(1373,16174743712),(1374,136904768463029),(1377,14020070494803673833564),(1380,1711431637659377756),(1386,1121523315976626377),(1391,16175136976),(1396,16174743709),(1397,1711427238203187229),(1400,12617900189),(1403,16711647401),(1410,100059182391311),(1415,1585329197348937760),(1416,136901010129049),(1419,136904768684185),(1423,819754099772031030),(1426,132502896590990),(1433,1049465169229701254),(1435,131953609809974),(1443,9150670557827942441133),(1452,111829918476942290041921591),(1456,11437499272096421175334),(1462,1414162722278776874),(1464,13651113095330943262770),(1467,1504264403250921486),(1469,12617969311018801094687),(1471,102265051004955),(1478,837768498281513018),(1480,98967590600734),(1481,12617908377),(1482,56826413423925238221193362),(1483,1085496168627437740),(1485,127008760971335),(1493,14631010397),(1496,56826413423925238221193367),(1508,1585329197416046624),(1509,1053944579802652841),(1514,14026014749),(1518,11585037196439035723823),(1522,14630494238),(1525,118761685573767),(1529,136353804386393),(1539,96768768655499),(1541,12349464736),(1542,103915124400158),(1543,136901614207006),(1544,15771516958),(1546,128104850071694),(1547,1121528814071316649),(1552,13208386729564038815782),(1558,108202698242195238399959087),(1559,96768767614991),(1589,16174776504),(1597,102816686661805),(1601,1116992770998689846),(1618,132502896558222),(1625,66528171753532),(1628,127005338452137),(1633,11437499272096421175318),(1637,98967590600782),(1638,1035927975088218151),(1647,8633913996085943459883),(1654,6174670880),(1657,1035926881885814886),(1660,103365905481785),(1665,136904701575337),(1666,428),(1672,12617900192),(1674,413),(1678,432),(1698,30790016974870),(1701,12147990681),(1705,11437526291494759424041),(1706,11812470841),(1707,6288294709540321106910483858055195),(1717,1116958681439920143),(1719,108202661326189092844003375),(1721,1121528813870096557),(1733,8855419025868774957083),(1738,1121528813870317752),(1739,8043744286519219970071),(1754,131957099700302),(1758,111829881506892948957519927),(1759,594245071879327059109264850984),(1760,1085496168627544240),(1768,108203104088588605979025455),(1774,12550774944),(1775,16174743705),(1777,102258474082319),(1790,981883686357368922),(1791,6641625096038660710431),(1793,10470228001),(1795,9150566947541339070491),(1806,16711491741),(1815,14020606488578863251516),(1817,12349448349),(1820,1417373),(1825,132503634903209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc35982db0b45 0xd1c26d84251b2a 0x36c23e80d10f56 0x6c06a80eb01c2) (w 0x3460098d050e26 0x330c09981490619 0x207c2bb40fb857a 0xc8415f83330692)) (q (w 0xa140e6830b061a 0x1acc07d880d053e 0x256c299806f00e6 0x1412f80d11236) (w 0x1a9400d84e70ace 0x4c3cb86831a0a 0x11f405c87ae81a3 0xaf406a80eb01b6))) (q (q (w 0x1d466540b990d6 0xd541b483910a7a 0x3ec1378e330342 0x1045bf8321002e) (w 0x246c4ad8cc3061a 0x34443582bd0172 0x347434187710d12 0x5a400985670f2e)) (q (w 0x178c3d440138036 0x1f2c06b81a10a32 0xa7c4bc825504a6 0xec002880910b6) (w 0x178c012403b80c6 0xac408081a10a32 0x10ec59b87cb0b12 0x15a451b8a4f024a)))) (q (q (q (w 0x18c01d86b3160a 0x12c41d984691016 0x215452a80330966 0x345439988670136) (w 0x1468287130d4a 0x47c0b3402581aa 0x9423e817712ba 0x1ddc428801b0ace)) (q (w 0x215468a87330ef6 0x96009800510ce 0x1ccc012802b04a5 0x216c42a88671a2a) (w 0x14009880910a2 0x15e414f8c06804b 0x83c430402b8d92 0x1c3c3af865b0d92))) (q (q (w 0x202c01586b3146e 0x12c41d683b308d2 0x159c52a80330966 0xae01b800510aa) (w 0x126c06783d909c1 0x242c38984b9097a 0xac23e8d0519da 0x216c42a801b01aa)) (q (w 0x9401b809b1012 0x2bc2019c013000a 0x1454293403b8242 0x10740be40638256) (w 0x202c059804d017e 0xb2c090820b006a 0xc56a80630f96 0xdc428865b0a9a))))) (q (q (q (q (w 0xe002809b1a06 0x40c1e0801101f9 0x138c26884690e06 0xecc1e7840b095e) (w 0x24f423d8a37086a 0x63435185410a86 0xc3598b051342 0x6c2b384950056)) (q (w 0x18f404d885b10aa 0x4c0028025006e 0xfc35940038066 0x11f441885330982) (w 0x215401280330006 0x6c0b480050026 0x463188a768007 0x1894193862f0dd5))) (q (q (w 0x4e05e88bd0f66 0x2c5a00dc1110ae9 0x248c034402589b6 0xce0c88c0a8057) (w 0x9cc49185490361 0x347436587970ee2 0x9a42488390806b 0xb9430540378512)) (q (w 0xdc49180350a92 0x7540e7852b0e8a 0x1a24190864d019a 0x4cc34187710d96) (w 0x1e5c68e8d450306 0x6442b382bd06ee 0x174002805301d6 0x2ba01ac003000e)))) (q (q (q (w 0xed41dd8b7b0816 0x3414391877f14d2 0x188c554403f8092 0xd1c0a28651057e) (w 0x12dc03084970776 0x2ddc024803f146e 0x70c1bb8d050e26 0x21e46f18441032a)) (q (w 0xd4438880d10d6 0x174002805301d6 0x15201fc003000e 0xc8406681cd053e) (w 0x34746a286830d12 0x3ac0c882bd0f2e 0x1c02e800500a6 0x1843128108809b))) (q (q (w 0x2034435887910fa 0x14c003804d10e2 0xf92026c0050006 0xb6c17b81350972) (w 0x21c4406886b1bc6 0x3ac01a803f06ee 0x1c02e800500a6 0x17445c640358006)) (q (w 0xd1c1a2833f1986 0x1e5c34180330642 0x1402980eb009a 0x1acc001800700ba) (w 0x1d140b64035806a 0x4cc295821b098a 0x272c5ee85f106aa 0x1a243cb8771057a)))))) (q (q (q (q (q (w 0xfe0ea81a71a3a 0xfc04181830bb5 0xcc3598037806e 0x1b2c3448321019a) (w 0x1e5c68e8d450d06 0x1c02e80eb0322 0xc0028053057a 0x355448f403f8ace)) (q (w 0x1534550887d00c2 0x1c0c882b10892 0x196c0018035007e 0x12dc0478060809b) (w 0x13417b886e80c7 0x174002805301d6 0xd401f81c300c6 0xda01ac003000e))) (q (q (w 0x347434486cb0322 0xaf40758d450642 0x1743cb8683019a 0xde0028053000e) (w 0xcc432688b1037d 0x17407581830276 0xda418d403f800e 0x67408e8bab0ec6)) (q (w 0xad2026c00300d2 0x127429683151126 0x20e01a816880c7 0x1a94075803f00c5) (w 0x20c003805d1a0a 0xc002805300d2 0xfe01a86530d66 0xc3419081cd00a9)))) (q (q (q (w 0x1a243cb86831a8a 0x20c02640559a3a 0xfe01a8653007e 0x1d1414881cb0589) (w 0x7542b6852b0d9a 0xac031c9b503f2 0x1a407581830c9a 0x25243ab8d1d0d96)) (q (w 0x160a015c00700ba 0x159c034802b0a36 0xc00280530322 0x1acc01f85e7006a) (w 0x132015c0350ca6 0xd4015865302d2 0x352c02c8b8c8057 0xd631981c31c72))) (q (q (w 0x261a001c0030056 0x185c430886319be 0x75c45f84328057 0xaf411e8d57034e) (w 0x1a0c111802b007f 0xae68e86cb0f2e 0x14c01b81d70199 0xde002800700ba)) (q (w 0x2400180050055 0x13645f82b48057 0x1a6146828b0ad5 0xae359802b02d1) (w 0x1934041c04d11a9 0xc2a047c22307c6 0x187c0eb828919f2 0x6ac1b480830167))))) (q (q (q (q (w 0x23c0c18a670b06 0x347436587970d06 0x3ac00280530322 0xf2c17c408380a6) (w 0xac047c5a710b2 0x22c415a40b9800a 0x2fe09d83311036 0x1a42ac85570add)) (q (w 0x6ac3cb8749009a 0x22e2026c2231376 0x1c402680cf8592 0x62c23e80e7060a) (w 0x2fc3ae895b14ce 0xc05c8d050d4a 0xae01586b30012 0xac003808300b9))) (q (q (w 0x2400180050d66 0x2754226830e8057 0xd4c1a883eb0c1e 0x217c30b831f1426) (w 0x218c0048169024a 0x1e5c3b88d150f06 0x1400189490eae 0x1ea45888866809b)) (q (w 0x16fc14f81a10b0e 0x3640c78a050462 0x2418f822710aa 0x202442d885f0056) (w 0x1d7c399800510c6 0x5a400a80031a2a 0x1a94026895b0316 0x136002808f1a0a)))) (q (q (q (w 0x67c20c8d4b0dbd 0x20e001898f0f72 0x183c305847908b9 0x1c6c0418547011f) (w 0x3ac07380db0a56 0x4cc09d87970ee2 0x1ca2041c315057a 0x182c34d85cf043e)) (q (w 0x5c26280fb0a8e 0x20c48d8cc3061a 0x1dc43418267062a 0xaf409981370f2e) (w 0x1c6420280008107 0x1214311847908ba 0x151c15d860f0c16 0x20c46a882b0af6))) (q (q (w 0x1dc43a48683057a 0xc4a487570f2e 0x5a409981370276 0x20e026802b0012) (w 0x2f241a884090b75 0x1c342af83dd19da 0x1d5c68a87830e66 0x2e62e688b11292)) (q (w 0x64194897f1c0d 0x14ac07381db1236 0x206c2e68a250172 0x4dc04188fb0662) (w 0x1d7c01580090276 0x1d2468286a51a2a 0x66001804d0f2e 0x20e46c8a4b0049))))))) (q (q (q (q (q (q (w 0x20c31285930141 0xdb40cf867b00d6 0x11f445f8a090f72 0x23c2a388d506d2) (w 0x89c27280010e32 0xaf42de82450352 0x1ddc27381691396 0x63cb87711a2a)) (q (w 0x1fa035c2c91169 0x134c347855f1792 0x10c2dd407f8976 0x2894458807f008a) (w 0x1d7c39985cd0592 0x62c4a487571a2a 0x2418a8d050d4a 0x256c07380e104ce))) (q (q (w 0x36c000806b019e 0x11f406a80e101ce 0x2400c875d12b6 0x13468286a50056) (w 0x3dc67940018006 0x1f6c6a580ff033e 0x17443d24019911e 0xcc1a38345067e)) (q (w 0x1ef42d68498809b 0x1ae019819108da 0x1ac06e819d0fc5 0x65c019804d0642) (w 0x1c02e81950032 0x6001802b0002 0xaf40f440198cb6 0x341435283290057)))) (q (q (q (w 0x352c07b8dfc80d7 0x140358013033e 0x15d400180010236 0x1fa009c13b0032) (w 0x273c06684bd002e 0x4c23e8d97021a 0x64198881b1162 0x4cc09b813b04ce)) (q (w 0x34143528d150e66 0x4e00287970d06 0x4c00bc65b0b4d 0x43298001000a) (w 0x10c122822a8027 0x272c2de80e10352 0xbe442c4043802a 0x3414352818b0086))) (q (q (w 0x142d8826712b6 0x38c1f6814c80d7 0x216c404885900d6 0x62c00a804310be) (w 0x14682895b0d4a 0x99c00085b10006 0x2242009c0190026 0x4c32940158592)) (q (w 0x333418640138002 0x27c44ab40438a66 0x61c05e83210346 0x23ec4d1830d16c2) (w 0x1a0c35980050276 0x1ae15e80030f2e 0x22f451783fb1371 0x354c0f8407f91c6))))) (q (q (q (q (w 0x1c2c171802b00fe 0x9bc13584bb16c2 0x1c423e81a90436 0x272c2de80e101ce) (w 0x15a44ad818b0eba 0x16c415e801900d6 0x1a9468a86b30002 0x1dc43418d050e5a)) (q (w 0x245200cc0130f2e 0x92015c35300d2 0xc8c2b78e070b0a 0x1d1418382990a96) (w 0x14ac1a9821b051a 0x365c05e83e312ae 0x1d24341818701ce 0xc4d188fb0f2e))) (q (q (w 0x1a609d881b000a 0x246c18680770055 0xcc44d188b100d2 0x1409d813711f6) (w 0x347436587970d06 0x6b40d2402b8006 0x11f42b4801480d3 0x6432d802b0eba)) (q (w 0x1a9435980010b62 0x5aa00cc0131a0a 0x15a442a402b8996 0x5e359801700d7) (w 0x640008013000a 0x6614f80548027 0x1fe35981e5006d 0xf8a041c18100b9)))) (q (q (q (w 0x1aca050c1d7127e 0x6615e80370032 0x17407581830141 0x64400c4037800e) (w 0x1a0c029805d01d6 0x1400980070f2e 0x6600380828027 0x600080130ca5)) (q (w 0x151c4c781110f71 0x564295871b011e 0x179c07580e701b6 0x4ec09582bd0006) (w 0x171418640138266 0x1a0c3b88013016a 0x4e15e82a10f2e 0x140b4801b0179))) (q (q (w 0x2fac325878a8037 0xda45998c1512da 0x864010883d0bf2 0x11f40378283050a) (w 0x256c35280eb0316 0xc15080051a0a 0x2c9410c89588107 0xd6c352818b00de)) (q (w 0x4e15082bd0026 0xee5748bcb0075 0x2c92050c99d0e51 0x293c0378ca502de) (w 0x3414352803b0f96 0xc002801310be 0x7d43f140138542 0x377c4e285b50b82)))))) (q (q (q (q (q (w 0xc2c190896d15d2 0x1bc6528b25039a 0xa843cb891b0d06 0x20c095813b0036) (w 0x140b481c08037 0x4009801b0076 0x88c01f40138012 0x347436587970d06)) (q (w 0xf8c45a401b8006 0x78201dc18702d2 0x341435289a102d2 0x88c00d813b0076) (w 0x5a400a403b8006 0xec2b4875d08fa 0x1acc68286a50036 0xae41b68988802b))) (q (q (w 0x1458289b48037 0x16fc077403b8d66 0xfe429983e701d2 0x4dc099852b0e1a) (w 0x1ccc404885b0276 0x217c394840d1a2a 0x1ac00180050446 0xc4c365803b03b2)) (q (w 0x1acc11186171a3a 0x14001801510be 0x140b485a68077 0x62a01fc03b002a) (w 0x1a9405482e1045e 0x3414533858312b6 0x54404803b007e 0x1400480130d66)))) (q (q (q (w 0x246c617830c8027 0xf200ac7970d06 0xee5788d110346 0x8641908e430051) (w 0xec1b4835506c6 0x1a241508003000a 0xaf400a80db057a 0x194c68e80010542)) (q (w 0x196c01840158026 0x85200ac0150026 0x2aa422e847508ee 0x86c10081b705ca) (w 0x75c1f1895716c2 0x1c6c04785570a92 0x5d429584c50e8a 0x4ec15e80e7030e))) (q (q (w 0x1dc43418133026e 0xc668e86cb0f2e 0xc201dc0430d65 0x1e5c341803b01d6) (w 0xc615e86b30b62 0x9bc5b0832118d5 0x1a9434183690316 0x34143cb85bd1396)) (q (w 0x5435980050062 0x194c00180010026 0x1400a80170026 0xa8402a40138026) (w 0x1c02e80eb0322 0xaf403f800500a6 0x4009800500a6 0x2f2c0bf8028802b))))) (q (q (q (q (w 0xa84019839713e6 0x5e0c88003000a 0xdc326806304e5 0x14c02e80eb0306) (w 0x1b2c3cb86830446 0x1c4a487571a3a 0x2cc44b4029800a 0xa42c1852d06d2)) (q (w 0x347435286830d96 0x5c3598d050f2e 0x64400085e70012 0x1c02e80eb0006) (w 0x54009800500a6 0x2fcc47f87ae802f 0x27cc12c80390686 0xa84019804d0236))) (q (q (w 0x1c02e80eb0322 0x1772014c00500a6 0xaa43e383a10b4a 0x4615883470022) (w 0x1d3c38d82d903f9 0xeec1da856d0a56 0x128444b81330276 0x4446c84bf0efe)) (q (w 0x1c8c3418037111e 0x34143cb864d0eee 0x17407585e71a2a 0x1acc0028053000e) (w 0x5c00181970052 0x4c0c18001002a 0xe441b481f68023 0xc2c03483210bc2)))) (q (q (q (w 0x224c66682b101ca 0x1d243418005112e 0x1f403b80710f2e 0x17407581911392) (w 0x440028053000e 0x5c2d880290d66 0x40018197002a 0x162c36740018026)) (q (w 0xc7c50282f10486 0x1d7c43b88710c7e 0x21e468287131a2a 0x11ec53882db10d6) (w 0x21ac175815b1792 0x25243ab8d150e66 0x21d443b861510f2 0x4613380030002))) (q (q (w 0x44009c16905a9 0x9441df40118002 0x5607580e701c2 0x1dc15f82b70955) (w 0x1e5c341891b061a 0x11f401287aa802f 0xc7c00b80eb01b6 0x32c2c2858b10fa)) (q (w 0x1d2443b887102a6 0x1442881d70f2e 0x1acc009800310ea 0xd400088790022) (w 0xbf443740118002 0x4001800502d2 0x80c36682908027 0xf8c4ab821d07de)))))))) (q (q (q (q (q (q (q (w 0x20340a9886b1bc6 0x1e5c3a4887710ea 0xc00980110bce 0x5e002800110a2) (w 0x134a012cbd50e09 0x1ca42db850f0096 0x17e421d85cb19da 0x30841e885850bfe)) (q (w 0x1f3401281cd009e 0x5c35982a10222 0x39c06d80e10f56 0x214443a880d10e2) (w 0x1d5c3cb874910ee 0x185400880051292 0x5e00080030026 0x73410c80a11841))) (q (q (w 0x1acc15082850506 0x5c48d806f1bc6 0x1d2443b88750026 0x4400180010f2e) (w 0x8b2008c001006a 0x255c0238243098a 0x384073818707c6 0x4c6f1818a8027)) (q (w 0x442d88875101a 0x21440018d050d4a 0xeda00bc001000a 0xb1c23d804909a6) (w 0x56c5e48b7708b6 0x2034438818710d6 0x21e400885b110ea 0x1c4c3528d150e66)))) (q (q (q (w 0x38407380031a0a 0x96002800110a2 0x134c212825310f9 0x940c5886b00e6) (w 0x3454399880d10e2 0x3840738d050d4a 0x1442880db0f56 0x5e00b86b30002)) (q (w 0x1cc0c5804916ed 0xb1c32d886e804b 0x5c4ad886b02b6 0x21e4008880d10e2) (w 0x1c4c3528d150e66 0x24a00bc0011a0a 0x23fc1c580611bc6 0x1740e180eb10d6))) (q (q (w 0x34143898017000e 0x2144001887510f2 0x84a00bc001000a 0x27cc15340298cb6) (w 0xa403781a300b2 0x5c00882a10222 0x36c3d58d050d4a 0xa6000800510a2)) (q (w 0xa435980130ad1 0xc43a880d10d6 0x16c4002800110a2 0x196c20040038022) (w 0x734185832115d2 0x5c42882a1050a 0x1a0c68286a50022 0xc48d806f0f2e))))) (q (q (q (q (w 0x1aca008c0050002 0xc48d80111bc6 0x600080350002 0x36f2001c96d0d65) (w 0x1a32008c0ed0dae 0x5e00285cb07fe 0x1bac3e1809d0f41 0xa640189b104aa)) (q (w 0x202018c2890831 0xd63fd80570a8e 0x1a5c6a580991721 0x95437587c30f42) (w 0x34543bb88031362 0x196c0008338806f 0xee31c87c28073 0x1cb434487830f0e))) (q (q (w 0x341468e8d15006e 0xe400087ed0fea 0xdc3f640398cb6 0x1d1c20f40378002) (w 0xcfc55e8394807b 0x2942cd8613074e 0x10e23484a6807f 0x138431385cf0d01)) (q (w 0x29c4305847b1452 0x2f242c3802b03a6 0x200c15e898313b2 0x1fb43f887fb0ffe) (w 0x341449d87f70fca 0x1dc43a48d150ebe 0x1264a487570f2e 0x225c44f862516e1)))) (q (q (q (w 0x2400080488097 0x24419740498072 0xf7c23e838b097a 0x182c3078623089a) (w 0x260c25b83f514e2 0x1ffc15e89d91792 0x1f943f687f10ff6 0x341449d87130fee)) (q (w 0x25243ab87970ee2 0xe400480010092 0x13e00087ec8093 0xe543e180650129) (w 0x8f41b48163024a 0x1c0401486b317ba 0x1ddc68e86890086 0x247427e82bd1a2a))) (q (q (w 0x10a4379894e8053 0x341438987f51202 0x12dc09780290fee 0x200c4ec8bc90056) (w 0x24ec3f887ff0e8e 0x424a85671a0a 0xe40048049009e 0xa401e847c8053)) (q (w 0xc436240298002 0xae00480010bca 0xe5c1ca82a5181d 0xac3598bdd06d2) (w 0xaf468e86890012 0x1fc43ff8747009e 0xa601c80290002 0xe5c6e085f7181d)))))) (q (q (q (q (q (w 0xae00282a10732 0xac359803517b9 0xdc00087ed057a 0x252434487710eae) (w 0xae0048d1d0f2e 0xda018c2a10215 0xa401c802b007e 0x200a015c6530053)) (q (w 0x4f4558863902ce 0x137c2a783d308ea 0x2f941068a210a02 0x24ec11881690fea) (w 0x1fb43f88d050e5a 0xa401580010fee 0xa600080050fd6 0x1792015c51515d5))) (q (q (w 0x43a380290342 0x1794302802a806b 0x1e0c15881a10f86 0x191440140379a2a) (w 0xdc3f640398f42 0xa60008029006a 0x1f0c1b980510ca5 0xde0da81b8806b)) (q (w 0x1aca01ec2390d65 0x9fc359403f83da 0x12614386b28087 0x1aca027c2370d65) (w 0xa4c359405183d6 0x15e133873a80ab 0x1aca030cb470d65 0x31ec3594063952a)))) (q (q (q (w 0x1a614086b280cb 0x1aca039c1650d65 0x99c343407f934a 0x20e3b186b28103) (w 0x1aca047c1e30d65 0x24643594093878e 0x2861338a98812b 0x1aca059c2f30d65)) (q (w 0x1cc435940b5955a 0x2f624586b28173 0x1aca05fc1510d65 0x114c35940cd871a) (w 0x16e02d86b2819f 0x1aca068c2d10d65 0x9e4359408b8116 0x31e06386b281af))) (q (q (w 0x1aca06cc0f90d65 0x27435940dd852a 0x38e1f486b2813b 0x1aca072ccb90d65) (w 0x99c00b40318062 0x13602686b2802f 0x172019c0330d65 0x1f9400c405d800e)) (q (w 0x200c3fd87ff0fee 0x2d62074c0290002 0x1dc432980ef9362 0x17432d87f50f2e) (w 0x3de00087ed0052 0x3b425d86a90335 0x1e8404e81d7061a 0x5cc422813f027a))))) (q (q (q (q (w 0x1f9402e82bd08aa 0x1fd401a865302ba 0x1b743fd87ed0cb6 0x43cb87211a3a) (w 0x98403040358052 0xc60c880310106 0x92c1b8855f0cdd 0x16342c789ab09a6)) (q (w 0x30b46b785c716da 0x3b401882230c3e 0x1fc414e86c30156 0x1fec3fb87e5000a) (w 0x1b2c68a87830ffa 0x1d243908d1d0d12 0x12fc3f680350f2e 0xa402e80011006))) (q (q (w 0xda42d9403181d2 0xa24145828d0722 0xcc111861f00f6 0x11cc02287a1068e) (w 0x1fc447e838b14fe 0x1fec3fb81910ffe 0x347434486cb0ffa 0x341438987970e42)) (q (w 0x1fb401a802900ba 0xe42030c0310002 0x30b414485851b82 0x1e841a380330c3e) (w 0x1843f888fd08e6 0x1b2c39087490062 0xd43fe8d1d0f2e 0x64400087ed0ff6)))) (q (q (q (w 0x62018c02900ba 0x224c44d889f1026 0xd622a839c8033 0x18602e84bf123d) (w 0x303c70183850105 0x18403dc803068e 0xa400080330642 0x2743e140618ca6)) (q (w 0x5a43fa80df0262 0x34543c184bf123e 0x25244b88d1d0d12 0x1fb4019832100f6) (w 0xa402e80070002 0x42019c0610012 0xd409f813d0ee2 0x2f9422a88f70f2e))) (q (q (w 0x17407b865b0fea 0x16c43f285670052 0xc460887ed057a 0x10449140118002) (w 0x1a541c881430512 0x247c35684590642 0x26c400d848d0ec2 0x1e0c3fb87e509ce)) (q (w 0x1dc468e86cb1a2a 0x26241b488030f2e 0x6c07787f48037 0x8f44c48d5302be) (w 0x1b740048191057a 0x12fc3cb87711a3a 0x5a400dc05d1006 0xa401987ed0022))))))) (q (q (q (q (q (q (w 0x141428040358002 0x1fd44a489710f86 0x24a41b889d480c3 0x1614190802c80f7) (w 0x30341588adf0722 0x10ec03d87ff0826 0x1fd40308be50dea 0x200c25f801b006a)) (q (w 0x1fb401885670322 0x1e0c3af80090fca 0xcc4a487571a2a 0xa402e80010022) (w 0x5c015803a8037 0x34543c187ed0322 0xa400080110066 0x143f580310036))) (q (q (w 0x155c30540018002 0xc4409140118aba 0x235200bc1c90b86 0x27742cc401b8912) (w 0xae2e98dbe8053 0xb6682872301e9 0x2018c34d0001 0x197c00040338cba)) (q (w 0xee18f88d8806b 0x225a030c1950179 0x27618f807b903e 0x22bc189842d04d9) (w 0x226c3ff801b04a6 0x274431882b118e 0x34744818d150e66 0xee01d88e2813b)))) (q (q (q (w 0x246c053809f0a61 0x90c02f806f0316 0xebc0e6801f0512 0x161c0658a631296) (w 0x240c68a875f0a8e 0xc43cc874b1a3a 0x200fc09d00f6 0x131c015405f80c2)) (q (w 0x27340e982b71382 0x15ec33082310ef6 0x218c44d88d50036 0x34543c18733003e) (w 0x1e5c3b887990e96 0xae0cb804c803f 0x2026c0b50001 0xde40004061859a))) (q (q (w 0x29e1bf800080f7 0x201ec03d0001 0xd9400040b58296 0x3a61be800081bf) (w 0x2077c1470001 0xc411440f586ce 0x3e6249800081ef 0x207dc3610001)) (q (w 0x13c00040f381e6 0x3f61bd8000809f 0x207fc35f0001 0xc44a241018702) (w 0x42654e80008207 0x14c2085c44f0001 0x2ec4000410d8062 0x46e5ca80008223))))) (q (q (q (q (w 0x2032c0650001 0x2104000411d84ca 0x48601881fe823f 0x512034c0690001) (w 0x55c00041238062 0x4be01881408257 0x2098c92b0001 0x20d400041339bba)) (q (w 0x4ee3388000826f 0x205ec0bd0001 0x334000413d84f6 0x4fe18e8000819b) (w 0x20a0c0310585 0x33c00041438cae 0x3460688000819f 0x20a2c2050001))) (q (q (w 0x614000408b8116 0x36606c8000828f 0x38a06ec0dd0001 0xe7c00040e38062) (w 0x52601882468003 0x183a009c0310025 0x38405480ab0c2e 0x2a601580e28063)) (q (w 0x200c46c83c5113d 0x53c14e895d097e 0x185c64186088157 0x52e151835c81c7) (w 0x21220a6ca8b11b1 0xd0c14741519756 0xc7c42f4153867a 0x566026835682af)))) (q (q (q (w 0x27601d8033013a 0x115408a8d970059 0x1c02e80ab097e 0x2401d809d005b) (w 0x8640198d050e46 0x7c0ac403b806a 0x2401680cf0066 0x33c0198d050e46)) (q (w 0x224a00fc0350076 0x2cdc2a8402d849e 0x7e00f80f88077 0x235445c85531135) (w 0x2f2437784ea813b 0x3474481844113b2 0x34143898d150e66 0x1d7c01687990eb2))) (q (q (w 0x1d3c53940ab9a2a 0x3da067c565002a 0x289412184dd0d76 0xc7c2e686c50a1a) (w 0x22dc1188bc9004a 0x224445888b9116a 0x1d7c3998d1d1206 0x3de68287131a2a)) (q (w 0x236a08acdb50ec9 0x27608a8441013a 0x18a4090858b010d 0x1e542a3824505ce) (w 0x225c6da88991c5e 0xcc01680ab0886 0x1d2c68a87830ebe 0x4e4281820d0f32)))))) (q (q (q (q (q (w 0x236c12f8148805b 0x4e4016801b1136 0xcc24a82c9026a 0x1e643ac8d1d1206) (w 0x1294216810e805b 0x273c09a813909da 0x53c0bd845501d6 0xf4c04e81a9005a)) (q (w 0x7ec07b820d0a06 0x1ccc391872d0eb2 0x34143cc803b1206 0xce40198d1d1a2a) (w 0x7a016c03501f2 0xb405e802d0056 0x3a40a880d0803f 0x2e5c00185a906d2))) (q (q (w 0x1e0c151814b07aa 0x1a4001402b9a2a 0xb61518c170166 0xd400f808b0055) (w 0xb2015c0f90066 0xcc00f802b0116 0xae0c880d8803f 0xb605a80ef0379)) (q (w 0x1ff200fc005003d 0x22da01dc7fb063e 0x21e45c88b5063e 0x1a4416b82e90725) (w 0x1fd434682088117 0x218a04ec7fd0fe2 0x1ffa059c86102ae 0x141c469403b8076)))) (q (q (q (w 0x21e04381150cea 0x1cf205ec05f06ad 0xc643d3895d08aa 0x3de6828723029e) (w 0x17c1ab80e90105 0x26fc0a980c680bf 0x3cc01a804d1756 0x3e402f8d051276)) (q (w 0x1ec07e8022809b 0x3d400080bf0b5e 0x22a02fc01f009a 0x2e4c4cd4083859e) (w 0x184006806500aa 0x39402f80ff0106 0x13607c804d003e 0x17f421d813d0535))) (q (q (w 0x13415180350042 0x1560b888548043 0x215442c89ef0f95 0x8202fc7eb10c2) (w 0x86026803d0056 0x2e4015c0cd01b1 0x8402680f5003e 0x2e4c1a540658066)) (q (w 0xa8c01580730726 0x8400f804d0172 0x37c010c0650066 0x2ec06184b4809b) (w 0xfc042804880cb 0x3bc05a8036807f 0xb3c4fe4037803e 0x84092818b00de))))) (q (q (q (q (w 0x12668286a5009a 0x180c04980370f85 0x1fd43f886f9029e 0x341439680490ffa) (w 0x7c019854d006a 0x10a024c021024a 0x23456f40738546 0x1942bc808381b2)) (q (w 0x7c03189fd0086 0xbfc5f989b680cb 0x20c0d183210af2 0x2e406c802b0006) (w 0x1944fe80d10086 0x7c03180ef00be 0x1534024804d0042 0x12415180350066))) (q (q (w 0x7c08280368007 0xcc001854d017a 0xcc06c40218042 0x3e400181910042) (w 0x1e440698a228007 0xc000805100fe 0x2541e44021803e 0x93408e813f005e)) (q (w 0x13c2a68a2d0afe 0x84028803d01e6 0x144039801f0006 0x3e400f80030042) (w 0x8619f83928007 0x1534047828f01f6 0xc079801f007a 0x3a408d402b859e)))) (q (q (q (w 0x5f421180dc805f 0xc25881c900da 0x30402a40378202 0x11c076812e807b) (w 0x1fac04e86f9061a 0x1cb436e803d0fca 0xf240e68d051a3a 0x31405b8037029e)) (q (w 0x40407a81110566 0x2fc01780a3001a 0x7c0ae80330a9a 0x1a2006c0350056) (w 0x12dc29f402f859e 0x3d408880c50962 0x2fc0068bab005e 0x24ec015801f0a9a))) (q (q (w 0xde01a80331a0a 0x3d2021c06f0255 0xcc2a680bf005e 0x432017c02b003e) (w 0x3b404e86f9008e 0xb5c186803d0146 0x8c120802f0566 0x1b740a783c9039a)) (q (w 0x341468e80370e5a 0xcc2a680bf00be 0xd4015801f001a 0x5f412b805a801b) (w 0x3d40d981c900ce 0xc328864f0b42 0xf419c4023803e 0x8c0a783c9039a))))))))) (q (q (q (q (q (q (q (w 0xbbc1748d1d0dba 0x3d4159806105da 0x401a801f014e 0x6015800d0066) (w 0xba432884b703dd 0x403d80f505de 0xac0018035001a 0xfc45cd88248003)) (q (w 0x6bc380800f0746 0x3bc05a8103026e 0x62a006c125003e 0x3e68286a50086) (w 0x1fd43e1850b0a9d 0x3414396800f0047 0x153405f800d02aa 0xd4092801f0066))) (q (q (w 0x1cd2006c02b0002 0x4945d58ced0592 0x1cb4011875d029e 0x49402f8d050d4a) (w 0xd4006802d0066 0xac01f80a90002 0x607c801f0006 0xc2408880bb00c5)) (q (w 0x35cc07881dd1542 0x35c09d83a704ba 0x7c01980f90a9a 0x7141518b96801b) (w 0x42cd8033001a 0x6002801f0006 0xa5a001c7751179 0x3646985cd006a)))) (q (q (q (w 0x4543c4807d07c6 0x401980b30076 0x10ac004400f8432 0x98c10b88b6803f) (w 0xc02c81308047 0x22e2015c0e9006a 0xd5c0158023022e 0x3414352836901d2)) (q (w 0x9c2e44023806a 0x9e71c81a1047e 0x9c45c982a5047d 0x245d58ac28057) (w 0x15ec013802b0006 0x46c08882b3016e 0x3414352802301ea 0x1e5c3b88d150f06))) (q (q (w 0xe0078033006a 0x3a400fc369003d 0x64c2aa87bc8047 0x218c6c586b70fbe) (w 0x8e07480230ffe 0x9e70e8e39047d 0x1ac43148a2507ed 0x1e0c3af85cd1592)) (q (w 0x218c3cc87591a2a 0x217c3f588590f96 0x6440048bab0db2 0xa9408581330642) (w 0x440138af7047e 0x8c07a802b0566 0x34543c18d050d4a 0xd401987970ee2))))) (q (q (q (q (w 0x2b2431189d08047 0xd1c0048bab0b9a 0x3c0118002804f 0x4c0c540038002) (w 0x341435281751236 0xc1a007c79912a2 0x6da009c2b70646 0x374426281d30ab2)) (q (w 0x39c112821d0a8e 0x5d41f1800f0062 0x1e643a589511236 0x1a0c0eb80130ee2) (w 0x204c11a40238f2e 0x12ac39489bb0496 0x224c2a382bf03a6 0x1dc03e88990096))) (q (q (w 0x1e643a580130046 0x75c3cb87710d06 0x134c2ce402b8002 0xc40738203044a) (w 0x1dc448d895707c6 0x1d2c0eb856f0f2e 0x237c6b5802d8f32 0x179c0158833029a)) (q (w 0x148c22e402b8002 0x16543a787530e2e 0x190c554847507ae 0x73c1818305123e) (w 0x39c3128d150eee 0xc941018642805f 0x4c13a82770956 0xc40738037805e)))) (q (q (q (w 0x1a9448d89cf0316 0x254468a87771a0a 0x1e5c3b886830f32 0x189446988bf1046) (w 0x401588d90806 0x1142fd402b8bce 0x1ca418980910ba6 0xef43f8403d87c6)) (q (w 0x4c15f803d0956 0x75c0e989af0c16 0x26c440187fd1306 0xac3f287f70ff6) (w 0x1dc434187990e96 0x2ba015c0010f2e 0xb84659866b082a 0x243a01fc0b10282))) (q (q (w 0x27c01f81d9003a 0x3414352891b0316 0x1e5c3b8860b0f06 0x1ddc3cc874b0836) (w 0x2184582803f9a2a 0x38c30b88671906 0x202442d885f0fd6 0xcc3cb87710056)) (q (w 0xb2021c0030002 0x25440ba800f0a8e 0x12ac01e400f8f32 0x2b416f85e1005b) (w 0x33c4ad830b061a 0x151c6e8890f07a2 0x1c444c88931026 0x75c007807700fa)))))) (q (q (q (q (q (w 0x1e643a5863d0bce 0x3e00087970d06 0x12c436883470ca1 0x36c0a787b909b6) (w 0x1a9448d89cf01aa 0x3c201800f1a0a 0x874014400f8002 0xa64ab83e30406)) (q (w 0x180422380170465 0x10bc0a785b70b96 0x1fc447e82af0862 0x16141e888470052) (w 0x1ff44c18dd1135e 0x3c3f287f70ff6 0x1e5c3a587590ee2 0x179c00080330f32))) (q (q (w 0x3e00180430c7a 0x19b4274803510b1 0x18ac30582c105c2 0x1e0c42d824103a2) (w 0x5e3cb87711a2a 0xf4410184d30c75 0x243c2f48275003a 0x5c34c8b1e803b)) (q (w 0x62c018809f003a 0x202431e85e71236 0x1e644a88d050d4a 0x185c42f87970ee2) (w 0x1fac0198b0510c2 0xc0008043001e 0xc2c1908aba801f 0x14c075819103ae)))) (q (q (q (w 0x43cb868300ba 0x236419089e2802f 0x26405283990f72 0x5c0848cf3055a) (w 0x6440018d150eee 0x1fc2001c00f00ba 0x1fec01987fd0a5e 0x3c02e80530006)) (q (w 0xc7c00440038002 0x68c06587c0801f 0xe5418680db0012 0x86407a82b305d2) (w 0x1a0c3cc874b001e 0x3e0eb807b0f2e 0x74c15f80770059 0x6c46d857b0046))) (q (q (w 0x3c41588c711c6 0x1dc43cc874b05ba 0x3446a400f8f2e 0x15940c488b4801b) (w 0x8940db867b006a 0x1734496800d043a 0x22fc46a88d311b2 0x1a9416e800f1046)) (q (w 0x3668a875f1a0a 0x84144807512ad 0x17542c0400f80f6 0x28bc49a8041024e) (w 0x1ee43ed81930332 0x3c41188bf11aa 0x8414481a30342 0x345403d800d0286))))) (q (q (q (q (w 0x52006cd050d4a 0x3c401401587a2 0x1ffc3fe81d70196 0x1e643a5800d0ff6) (w 0x182c3288c82801b 0x3d415982ef05d2 0x1dc403d80b30432 0x3430b809b0f2e)) (q (w 0x3600180010066 0x82007c9ed0f31 0x8200bc07b0562 0xa00dc28900f6) (w 0x34019802b002e 0x87401881d0801b 0x3c13a891b044a 0x1e5c3b8879912a2))) (q (q (w 0x38c641803e801f 0x2c14007801b10ce 0x20243cb877105ba 0x185c3f5885f10b6) (w 0x4019800d10c2 0x64428e400d8006 0x3d2007c003001a 0x21a00bc07b0e72)) (q (w 0x864050803b01d6 0x341439181c5002e 0x174029800f0066 0x4001800d0322) (w 0x362b488968007 0x332a007c06b0fd5 0x200bc7690266 0x243a006c125001a)))) (q (q (q (w 0x22644098dd1002a 0x1e643a5800d03ae 0x62c038895b0ad2 0x4940198d050d4a) (w 0x12aa006c0010006 0x18940e9860b057e 0x1dc442383e30052 0x75c48783d10f2e)) (q (w 0x563cc874b1ba2 0x255c2f585450a81 0x243c1e88d051276 0xec10e81b703ae) (w 0x1dc44c188470fee 0x1ffc2c587e50f2e 0x1e643a587fd1ba2 0x400687fb0066))) (q (q (w 0x10bc09e85e48037 0x1fdc3f285e7002a 0x40eb890f077a 0x1ffc08c801a802b) (w 0x1e643ac87f1002a 0xcc3fe890f1306 0x400687fb03ae 0x40018125001e)) (q (w 0x3e18b814e801b 0x9a00ac0ab0f65 0x1d7c00a811f003e 0x1ef200acd150f06) (w 0xd400a8d8b023e 0x36c68286a50316 0x224200ac0331236 0x47c01a844d0efa))))))) (q (q (q (q (q (w 0x543d784db0962 0x273c06a80db029e 0x341439686a51236 0x5e0a18016802b) (w 0x4a445784430b01 0x1ebc3e880790326 0x204c00b81a30342 0x1dc03e833b1126)) (q (w 0x468286a5002a 0x2ac0128122802b 0x341438986a5103e 0x38468e86cb02ea) (w 0x1a940c5891b01ce 0xda00dc0011a0a 0x231c46d88e30cc2 0x34543bb86dd0036))) (q (q (w 0x347436581750ace 0x273c48d80e701c2 0x468286a50316 0x5e406481448037) (w 0x58c1b487d1033e 0x1ebc489866b09fa 0x6c6da8693113e 0x246c0c580db024a)) (q (w 0x34543c18d050d4a 0x244c01a81128037 0x6c03e889f1b6a 0x4019800d002a) (w 0x85425b872a802b 0x6e45e841707e2 0xc9418080110955 0xbc32182770026)))) (q (q (q (w 0xd4004801b0c4a 0x159c20980570b0a 0x1dc468a87770dba 0x62c04085e70f2e) (w 0x3474365800102ea 0x246c07380e101aa 0x341435289cf029e 0xdc44f40098a9a)) (q (w 0x2444988990d26 0x62c0ba80e101ce 0x1a942b3891b139e 0x347436e86cb1a0a) (w 0x2042f38d150eee 0x25a004c0010a9a 0x224425b812d0a16 0x15c2c280350c82))) (q (q (w 0x1f440078d150eee 0x4f4349889f0826 0x54040800900fa 0x341449d854d001a) (w 0xce2004c0330002 0x22ba007c009006a 0x34543c189c10c0a 0x26c4158813d0f86)) (q (w 0x1534004800f0102 0x2600680010066 0x53c59b818d161d 0x218c01a885900aa) (w 0x3e01988550136 0x104c01a848f00bd 0x45828033001e 0x1400487eb001a))))) (q (q (q (q (w 0x644099800a8013 0x47c6ff81468017 0x360c881430016 0x3e3ee85070fa9) (w 0x57c0b089d5116d 0x79c296800f025a 0x1cb43528007142a 0x17468a87831a0a)) (q (w 0x24332800c801f 0x15f45298394801b 0x1ddc0c880f70766 0x3a400386251a2a) (w 0xd40068107001e 0x2402e805301d6 0x1e019854d0002 0xac402c89f30015))) (q (q (w 0x3609e81911c06 0x225a003c0070012 0x272403e80170032 0x17402980eb0322) (w 0xc09280010012 0x14004800d000e 0x50c3b4800a8003 0xe0c886390322)) (q (w 0x2243e4803517c9 0x1402987f70fca 0x1740018803097e 0x2e4403d8394800f) (w 0xe448f80990642 0x1c3ff81091006 0x6440018803097e 0x4002805300ba)))) (w 0xf90012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3978 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z1887,(R Z2911 u128 128)⟩,⟨⟨Z326,Z4081,Z326,Z326⟩,(R Z1178 u119 119),(R u98 Z2145 98),Z3328⟩,⟨(R Z564 u79 79),Z1344,(R u48 Z2331 48),Z3642⟩,⟨Z725,Z1534,(R (R Z2645 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,(R u98 Z1943 98),(R Z2962 u123 123)⟩,⟨⟨(R u72 Z405 72),Z4114,(R u72 Z405 72),(R u72 Z405 72)⟩,(R u96 Z1217 96),(R Z2193 u59 59),Z3463⟩,⟨Z616,Z1394,(R u63 (R u48 Z2385 48) 63),Z3719⟩,⟨(R u96 (R u72 Z817 72) 96),(R u34 (R u1 Z1668 1) 34),Z2681,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4024,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,(R u48 Z2019 48),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,(R u48 Z2230 48),Z3525⟩,⟨Z639,Z1436,(R (R u48 Z2459 48) u64 64),Z3765⟩,⟨(R u82 Z907 82),Z1770,(R u125 Z2735 125),Z3938⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4045,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u82 Z1120 82),Z2089,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,(R u18 Z1293 18),(R Z2270 u112 112),Z3585⟩,⟨Z675,(R u125 Z1482 125),(R u98 (R u82 Z2583 82) 98),Z3827⟩,⟨Z948,(R u98 Z1829 98),Z2795,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u72 Z382 72),Z4095,(R u72 Z382 72),(R u72 Z382 72)⟩,Z1182,(R u98 Z2154 98),Z3339⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),(R u62 Z2337 62),Z3663⟩,⟨(R Z747 u31 31),(R u96 Z1643 96),Z2653,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,Z1955,(R u62 Z2971 62)⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u72 Z1224 72),Z2200,Z3471⟩,⟨Z620,Z1410,(R u63 Z2394 63),Z3735⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2693,Z3923⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u72 Z2056 72),Z3111⟩,⟨⟨Z486,Z4146,Z486,Z486⟩,Z1264,(R u48 Z2236 48),Z3542⟩,⟨Z651,Z1440,Z2511,Z3787⟩,⟨(R u82 Z914 82),(R (R Z1794 u97 97) u103 103),(R Z2749 u119 119),Z3943⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4051,(R u72 Z287 72),(R u72 Z287 72)⟩,Z1130,Z2103,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z530,(R u82 Z1316 82),Z2283,Z3595⟩,⟨Z702,Z1500,Z2598,Z3831⟩,⟨Z960,(R u98 Z1840 98),Z2871,(R Z3963 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u82 Z1008 82),(R u34 Z1917 34),(R u125 Z2943 125)⟩,⟨⟨(R u72 Z391 72),(R Z4104 u103 103),(R u72 Z391 72),(R u72 Z391 72)⟩,(R (R Z1208 u8 8) u32 32),(R u98 Z2161 98),Z3390⟩,⟨Z601,Z1370,(R u62 (R u48 Z2343 48) 62),Z3684⟩,⟨Z777,(R u96 (R Z1653 u95 95) 96),Z2664,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1052,Z1971,Z2994⟩,⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 (R u72 Z1228 72) 96),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z628,Z1423,(R u63 Z2401 63),Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3929⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2067,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4150,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1274,Z2247,Z3547⟩,⟨Z663,Z1455,(R Z2537 u97 97),Z3794⟩,⟨Z924,(R u34 Z1802 34),(R u62 Z2761 62),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z314,Z4057,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z542,(R u82 Z1325 82),(R Z2300 u61 61),Z3613⟩,⟨Z716,(R u62 Z1509 62),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨Z964,Z1866,(R (R Z2883 u55 55) u64 64),(R (R Z3969 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3996,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u98 Z1936 98),Z2948⟩,⟨⟨(R u72 Z401 72),(R Z4109 u103 103),(R u72 Z401 72),(R u72 Z401 72)⟩,(R u96 Z1213 96),Z2174,Z3456⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),Z2364,Z3703⟩,⟨(R u48 Z790 48),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2673,Z3884⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4018,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1064,(R Z1984 u55 55),(R Z3016 u126 126)⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1242,(R u48 Z2224 48),Z3505⟩,⟨Z633,(R u96 Z1427 96),(R u48 Z2450 48),Z3761⟩,⟨(R u82 Z901 82),Z1763,(R (R Z2722 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4040,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2080,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z517,Z4156,Z517,Z517⟩,Z1286,Z2258,Z3575⟩,⟨(R Z668 u79 79),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨Z936,Z1824,(R u62 Z2773 62),Z3954⟩⟩,⟨⟨⟨Z318,Z4061,Z318,Z318⟩,Z1156,(R u34 Z2125 34),Z3321⟩,⟨Z554,(R u82 Z1332 82),(R u125 Z2319 125),Z3635⟩,⟨Z720,(R u96 Z1527 96),Z2630,Z3860⟩,⟨(R u18 Z971 18),Z1874,(R (R Z2907 u119 119) u128 128),(R Z3974 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3979 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R (R Z1900 u97 97) u103 103),Z2912⟩,⟨⟨(R u72 Z329 72),Z4083,(R u72 Z329 72),(R u72 Z329 72)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3333⟩,⟨Z565,Z1349,(R u62 (R u48 Z2332 48) 62),Z3644⟩,⟨Z726,(R u96 Z1538 96),(R (R Z2646 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1948 98),Z2965⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,(R u72 Z1218 72),(R Z2195 u59 59),Z3464⟩,⟨Z617,Z1398,(R u63 (R u48 Z2388 48) 63),Z3722⟩,⟨(R u96 (R u72 Z820 72) 96),(R u34 (R u1 Z1669 1) 34),Z2682,Z3920⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),(R u48 Z2025 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1256,Z2231,Z3536⟩,⟨Z640,(R u96 Z1437 96),(R (R u48 Z2460 48) u64 64),Z3773⟩,⟨(R u82 Z909 82),Z1780,Z2736,(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u72 Z277 72),Z4046,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u82 Z1121 82),Z2091,(R u62 Z3194 62)⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,(R u18 Z1299 18),(R Z2271 u112 112),Z3586⟩,⟨Z681,(R u125 Z1491 125),(R u98 (R u82 Z2586 82) 98),Z3828⟩,⟨Z950,(R u98 Z1836 98),(R Z2801 u126 126),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u72 Z385 72),Z4097,(R u72 Z385 72),(R u72 Z385 72)⟩,Z1186,(R u98 Z2157 98),Z3341⟩,⟨Z598,(R (R Z1366 u31 31) u59 59),(R u62 Z2339 62),Z3665⟩,⟨(R Z748 u31 31),(R u96 Z1644 96),Z2654,Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,Z1959,(R u62 Z2972 62)⟩,⟨⟨(R u1 Z421 1),Z4120,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u72 Z1225 72) 96),Z2205,Z3488⟩,⟨Z621,(R Z1415 u32 32),(R u63 Z2396 63),Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2696,Z3924⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4030,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R (R Z2058 u103 103) u112 112),Z3117⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,Z1265,(R u48 Z2240 48),Z3543⟩,⟨Z652,Z1444,Z2512,Z3789⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1795 u97 97) u103 103),Z2753,Z3944⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4053 u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,Z1132,Z2106,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z531,(R u82 Z1319 82),Z2285,Z3596⟩,⟨Z703,Z1506,Z2604,Z3832⟩,⟨Z961,Z1852,Z2878,(R Z3964 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3993 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u34 Z1918 34),(R u125 Z2944 125)⟩,⟨⟨(R u72 Z395 72),(R Z4106 u103 103),(R u72 Z395 72),(R u72 Z395 72)⟩,(R u96 Z1210 96),(R u98 Z2163 98),Z3424⟩,⟨Z604,Z1375,(R u48 Z2344 48),Z3686⟩,⟨Z778,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2665,Z3881⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4013,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1053,(R Z1979 u55 55),Z2995⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z630,Z1424,(R u63 Z2402 63),Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2706,Z3930⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2070,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4153,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1277,Z2252,Z3559⟩,⟨Z664,Z1464,(R Z2538 u97 97),Z3799⟩,⟨Z926,(R u34 Z1810 34),(R u62 Z2762 62),Z3950⟩⟩,⟨⟨⟨Z315,Z4058,Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),Z3317⟩,⟨Z546,(R u82 Z1328 82),(R Z2302 u61 61),Z3620⟩,⟨Z717,(R u62 Z1510 62),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z966,Z1867,(R (R Z2884 u55 55) u64 64),(R Z3970 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u98 Z1937 98),(R u125 Z2955 125)⟩,⟨⟨(R u72 Z402 72),(R Z4110 u103 103),(R u72 Z402 72),(R u72 Z402 72)⟩,(R u72 Z1214 72),Z2179,Z3458⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3706⟩,⟨(R (R Z798 u8 8) u32 32),(R (R u96 Z1658 96) u128 128),Z2678,Z3885⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,Z1071,Z2011,(R Z3017 u126 126)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,Z2226,Z3517⟩,⟨Z634,Z1429,(R u48 Z2453 48),Z3762⟩,⟨(R u82 Z902 82),Z1764,(R (R Z2724 u55 55) u61 61),Z3935⟩⟩,⟨⟨⟨Z244,Z4042,Z244,Z244⟩,(R u82 Z1114 82),Z2083,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,Z1287,Z2259,Z3578⟩,⟨(R Z670 u79 79),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3816⟩,⟨Z937,(R u98 Z1826 98),Z2776,Z3955⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,Z1161,(R u34 Z2128 34),Z3323⟩,⟨Z558,(R u82 Z1334 82),(R Z2324 u111 111),Z3637⟩,⟨Z721,(R u96 Z1528 96),Z2636,Z3861⟩,⟨(R u18 Z972 18),Z1875,(R Z2908 u119 119),(R Z3975 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R (R Z1901 u97 97) u103 103),Z2920⟩,⟨⟨(R u72 Z332 72),Z4091,(R u72 Z332 72),(R u72 Z332 72)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3335⟩,⟨Z593,Z1355,(R u48 Z2333 48),Z3654⟩,⟨Z729,(R u96 Z1540 96),Z2647,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u98 Z1949 98),(R u62 Z2966 62)⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 (R u72 Z1222 72) 96),(R Z2196 u59 59),Z3465⟩,⟨Z618,Z1403,(R u63 (R u48 Z2390 48) 63),Z3726⟩,⟨Z830,(R u34 (R Z1729 u2 2) 34),Z2690,Z3921⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R u48 Z2028 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4144,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1259,Z2233,Z3539⟩,⟨Z643,(R u96 Z1438 96),Z2488,Z3774⟩,⟨(R u82 Z910 82),Z1781,(R u125 Z2743 125),Z3941⟩⟩,⟨⟨⟨Z281,Z4047,Z281,Z281⟩,Z1126,Z2093,(R u62 Z3195 62)⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R u18 Z1303 18),(R Z2275 u112 112),Z3589⟩,⟨Z694,(R u125 Z1493 125),(R u98 (R u82 Z2587 82) 98),Z3829⟩,⟨Z951,(R u98 Z1837 98),(R Z2804 u126 126),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u72 Z388 72),Z4099,(R u72 Z388 72),(R u72 Z388 72)⟩,Z1189,(R u98 Z2158 98),Z3375⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),(R u62 (R u48 Z2341 48) 62),Z3670⟩,⟨(R Z749 u31 31),(R u96 Z1646 96),Z2655,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,Z1962,(R u62 Z2977 62)⟩,⟨⟨(R u1 Z423 1),Z4121,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1226 96),Z2211,Z3489⟩,⟨Z622,(R Z1420 u32 32),(R u63 Z2398 63),Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2697,Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,Z1267,(R u48 Z2241 48),Z3545⟩,⟨Z653,Z1447,Z2513,Z3791⟩,⟨Z917,(R u34 Z1800 34),(R u62 Z2755 62),Z3945⟩⟩,⟨⟨⟨Z293,Z4054,Z293,Z293⟩,Z1135,(R Z2111 u97 97),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z532,(R u82 Z1322 82),(R Z2297 u61 61),Z3601⟩,⟨Z705,(R u62 Z1507 62),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨Z962,Z1854,(R (R Z2880 u55 55) u64 64),(R Z3965 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3994 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R u125 Z2945 125)⟩,⟨⟨(R u72 Z399 72),(R Z4107 u103 103),(R u72 Z399 72),(R u72 Z399 72)⟩,(R u72 Z1211 72),Z2170,Z3445⟩,⟨Z605,Z1381,(R u62 (R u48 Z2345 48) 62),Z3688⟩,⟨(R u48 Z781 48),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2670,Z3882⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4014,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1059,(R Z1982 u55 55),Z3007⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,(R (R Z2222 u111 111) u123 123),Z3500⟩,⟨Z631,(R u96 Z1425 96),(R u48 Z2446 48),Z3759⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,Z2710,Z3932⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4038 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2076,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1282,Z2253,Z3560⟩,⟨(R Z666 u79 79),(R (R Z1469 u31 31) u61 61),(R Z2539 u97 97),Z3800⟩,⟨Z934,(R u34 Z1811 34),(R u62 Z2767 62),Z3951⟩⟩,⟨⟨⟨Z316,Z4059,Z316,Z316⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3318⟩,⟨Z547,(R u82 Z1329 82),(R u125 Z2308 125),Z3632⟩,⟨Z718,(R u62 Z1519 62),Z2623,Z3854⟩,⟨Z967,Z1868,Z2898,(R Z3971 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u98 Z1938 98),(R u125 Z2956 125)⟩,⟨⟨(R u72 Z403 72),(R Z4111 u103 103),(R u72 Z403 72),(R u72 Z403 72)⟩,Z1215,Z2185,Z3460⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3716⟩,⟨(R u72 Z814 72),(R u34 (R u1 Z1663 1) 34),Z2679,Z3886⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4022 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1072,(R u48 Z2013 48),Z3071⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,(R u48 Z2228 48),Z3521⟩,⟨Z637,(R u96 Z1432 96),(R (R u48 Z2456 48) u64 64),Z3763⟩,⟨(R u82 Z903 82),Z1765,(R (R Z2726 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),Z4043,(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,(R u82 Z1115 82),Z2086,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,Z1288,Z2265,Z3579⟩,⟨Z671,Z1478,(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z938,(R u98 Z1827 98),Z2782,Z3956⟩⟩,⟨⟨⟨Z320,Z4063,Z320,Z320⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3325⟩,⟨(R Z559 u79 79),Z1337,Z2329,Z3639⟩,⟨Z722,(R u96 Z1529 96),(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨(R u18 Z973 18),Z1877,(R (R Z2909 u119 119) u128 128),(R Z3976 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z1905,Z2922⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4093,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3337⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),(R u62 Z2335 62),Z3661⟩,⟨Z735,(R Z1551 u126 126),Z2652,Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u98 Z1950 98),Z2969⟩,⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1223 96),Z2198,Z3467⟩,⟨Z619,Z1404,(R u63 (R u48 Z2392 48) 63),Z3733⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2691,Z3922⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u72 Z2053 72),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z459,Z4145,Z459,Z459⟩,Z1262,(R u48 Z2235 48),Z3540⟩,⟨Z650,(R u96 Z1439 96),Z2499,Z3786⟩,⟨(R u82 Z912 82),Z1792,(R u125 Z2744 125),Z3942⟩⟩,⟨⟨⟨Z282,Z4048,Z282,Z282⟩,Z1129,Z2094,(R u62 Z3196 62)⟩,⟨Z529,(R u18 Z1306 18),Z2276,Z3591⟩,⟨Z695,(R Z1494 u95 95),Z2594,Z3830⟩,⟨Z952,(R u98 Z1839 98),Z2859,(R Z3962 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u72 Z389 72),(R Z4103 u103 103),(R u72 Z389 72),(R u72 Z389 72)⟩,(R (R Z1203 u8 8) u32 32),(R u98 Z2160 98),Z3385⟩,⟨Z600,Z1369,(R u48 Z2342 48),Z3680⟩,⟨(R Z750 u31 31),(R u96 Z1649 96),Z2656,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,Z1965,(R u62 Z2978 62)⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u72 Z1227 72),(R (R Z2217 u111 111) u123 123),Z3491⟩,⟨Z624,(R u96 Z1421 96),(R u63 Z2399 63),Z3741⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2699,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,Z1273,(R u48 Z2242 48),Z3546⟩,⟨Z654,Z1452,Z2525,Z3793⟩,⟨Z922,(R u34 Z1801 34),Z2757,Z3947⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,Z1141,(R Z2112 u97 97),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z536,(R u82 Z1323 82),(R Z2299 u61 61),Z3604⟩,⟨Z714,Z1508,(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨Z963,Z1855,(R (R Z2881 u55 55) u64 64),(R Z3967 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3995,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u34 Z1924 34),Z2946⟩,⟨⟨(R u72 Z400 72),(R Z4108 u103 103),(R u72 Z400 72),(R u72 Z400 72)⟩,Z1212,Z2172,Z3452⟩,⟨Z606,(R Z1388 u95 95),Z2362,Z3697⟩,⟨(R u48 Z784 48),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2671,Z3883⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4017,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1063,(R Z1983 u55 55),(R Z3012 u126 126)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,Z2223,Z3503⟩,⟨Z632,(R u96 Z1426 96),(R u48 Z2448 48),Z3760⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,(R (R Z2721 u55 55) u61 61),Z3933⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2077,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z513,Z4155,Z513,Z513⟩,Z1285,Z2257,Z3572⟩,⟨(R Z667 u79 79),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z935,(R u34 Z1813 34),(R u62 Z2768 62),Z3953⟩⟩,⟨⟨⟨Z317,Z4060,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3319⟩,⟨Z548,(R u82 Z1331 82),Z2309,Z3633⟩,⟨Z719,(R Z1521 u32 32),Z2624,Z3858⟩,⟨Z970,Z1872,(R (R Z2906 u119 119) u128 128),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u98 Z1942 98),(R u125 Z2957 125)⟩,⟨⟨(R u72 Z404 72),(R Z4112 u103 103),(R u72 Z404 72),(R u72 Z404 72)⟩,(R u96 (R u72 Z1216 72) 96),(R Z2191 u59 59),Z3462⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3718⟩,⟨(R u96 Z815 96),(R u34 (R u1 Z1666 1) 34),Z2680,Z3918⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4023,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1074,(R u48 Z2016 48),Z3085⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,(R u48 Z2229 48),Z3524⟩,⟨Z638,(R u96 Z1433 96),(R (R u48 Z2458 48) u64 64),Z3764⟩,⟨(R u82 Z906 82),Z1768,(R u125 Z2731 125),Z3937⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4044,(R u72 Z275 72),(R u72 Z275 72)⟩,(R u82 Z1119 82),Z2088,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u18 Z1290 18),Z2269,Z3582⟩,⟨Z674,(R u125 Z1480 125),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z940,(R u98 Z1828 98),Z2783,Z3957⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4079 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3327⟩,⟨(R Z560 u79 79),Z1341,(R u48 Z2330 48),Z3641⟩,⟨Z723,Z1532,(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u18 Z974 18),Z1886,(R (R Z2910 u119 119) u128 128),(R Z3977 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
