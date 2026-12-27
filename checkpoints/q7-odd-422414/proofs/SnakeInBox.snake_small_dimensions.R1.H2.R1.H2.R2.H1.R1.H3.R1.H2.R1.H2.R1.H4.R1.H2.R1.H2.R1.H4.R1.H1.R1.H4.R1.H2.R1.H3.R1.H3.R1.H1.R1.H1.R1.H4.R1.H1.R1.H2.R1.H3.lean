import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1425509) (lf 90119) (lf 90119)) (lf 3288670247) (lf 1080987069563076752) (lf 8657969249)) (node (node (lf 113810124955787) (lf 138553095848026) (lf 113810124955787) (lf 113810124955787)) (lf 92484965266054652776169490) (lf 103972048137830297449857048) (lf 3547567)) (node (lf 7896026205551489900678) (lf 68723570860077) (lf 2007269) (lf 3408241)) (node (lf 720663361889681550) (lf 15638012041) (lf 9298240007367613317292) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 129204361732267) (lf 133605361377491) (lf 3178765)) (node (node (lf 1204243) (lf 16242221170) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 53332555817045) (lf 3359055)) (node (lf 50031738724379) (lf 1499311) (lf 1908841) (lf 3408249)) (node (lf 6509830161) (lf 129206375243915) (lf 1666395641519816754) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 138550948364346) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 16443416787) (lf 3227941)) (node (lf 10182981059645284720658) (lf 450585) (lf 6510338135) (lf 3440987)) (node (lf 120409073901723) (lf 1679561) (lf 1630362445917470762) (lf 3506559)) (node (lf 417827) (lf 1941709) (lf 112434676557187076642734132) (lf 133051511095326))) (node (node (node (lf 918828891648401546) (lf 119861129461846) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 118211594469526) (lf 3408183)) (node (lf 47832447049751) (lf 12685107379) (lf 1859683) (lf 3359079)) (node (lf 846764701413228692) (lf 118210990497927) (lf 59930564993069) (lf 85772107743256)) (node (lf 1026919682631073954) (lf 15101190345) (lf 14020102025498824769596) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 16107552880) (lf 1335431) (lf 1335431)) (lf 401449) (lf 50033618214931) (lf 3187075)) (node (node (lf 113811198828687) (lf 128657893703776) (lf 113811198828687) (lf 113811198828687)) (lf 133602810945683) (lf 51133398212635) (lf 3260741)) (node (lf 5972893717) (lf 4094009373) (lf 1612345848116297798) (lf 3506545)) (node (lf 18144022437905) (lf 58829979623499) (lf 13577380161132188991536) (lf 11678220316))) (node (node (node (lf 11208417415) (lf 12214796342) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 981902380739747986) (lf 3277077)) (node (node (lf 5570224147) (lf 16913309820) (lf 5570224147) (lf 5570224147)) (lf 3691405351) (lf 68725718605901) (lf 3539279)) (node (lf 50029859659787) (lf 499761) (lf 66528037642313) (lf 3219847)) (node (lf 88521357598865) (lf 129207314768011) (lf 134706483716275) (lf 100066161770526))) (node (node (node (lf 11476770955) (lf 983107) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 1761367) (lf 3162407)) (node (lf 954862087519248530) (lf 434201) (lf 6376087631) (lf 3342685)) (node (lf 8043618172539944263826) (lf 1630279) (lf 130307900137643) (lf 86871082516496)) (node (lf 1466531) (lf 12322848423038629232654) (lf 139104664330421) (lf 1425571))) (node (node (node (lf 43432789811215) (lf 126458199326806) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849681) (lf 66526426882133) (lf 3359035)) (node (lf 100615985504407) (lf 12550824107) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 18144022454287) (lf 127008023044231) (lf 110016824868412175078228012) (lf 11678187544)) (node (lf 10846928731713944436742) (lf 15101190289) (lf 16980541628) (lf 16107462768)))) (node (node (node (node (lf 89070240874630) (lf 102266795671606) (lf 89070240874630) (lf 89070240874630)) (lf 15637815465) (lf 102158438002440724053245970) (lf 3293443)) (node (node (lf 10035244966473436872716) (lf 138553498501216) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3211591)) (node (lf 87971199107220) (lf 139100906021021) (lf 128108608643271) (lf 3424627)) (node (lf 53328528793617) (lf 58829979607051) (lf 16175177961) (lf 113260167282716))) (node (node (node (lf 92919001391241) (lf 119859250413626) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 1744981) (lf 3359007)) (node (node (lf 12013707411) (lf 15704457322) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 53332555767837) (lf 3359063)) (node (lf 87421711769747) (lf 581699) (lf 132506789404873) (lf 3441021)) (node (lf 123705863938201) (lf 1053962173263995018) (lf 134156727763122) (lf 117658348077086))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 103366625961301253300994070) (lf 3195179)) (node (lf 30238650343447) (lf 11511308763640348606488) (lf 6375989279) (lf 3440993)) (node (lf 33537319477275) (lf 47834057990151) (lf 129758144315562) (lf 102264245534736)) (node (lf 1417379) (lf 13893198023) (lf 66528306077785) (lf 12483584058))) (node (node (node (lf 87420906365067) (lf 138552827412566) (lf 87420906365067) (lf 87420906365067)) (lf 1080961228892078224) (lf 66526426882121) (lf 3522875)) (node (lf 118209782161559) (lf 846779546229620890) (lf 1089999767986790562) (lf 3359083)) (node (lf 10551960966121102983182) (lf 1646665) (lf 132507057873069) (lf 117657945423896)) (node (lf 127004935774343) (lf 16174915729) (lf 25636634718) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 118211795902611) (lf 3482023)) (node (node (lf 9731940489) (lf 15705350250) (lf 9731940489) (lf 9731940489)) (lf 499765) (lf 14698561690) (lf 3162443)) (node (lf 1269787) (lf 1135011022429913260) (lf 127558852821158) (lf 3277173)) (node (lf 6509830173) (lf 120410416455883) (lf 64329148555347) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 3288702989) (lf 6241853525) (lf 3490079)) (node (node (lf 12013756563) (lf 16912449656) (lf 12013756563) (lf 12013756563)) (lf 100617260679318) (lf 68725718491165) (lf 3490135)) (node (lf 120407060603019) (lf 630857) (lf 1925227) (lf 3383707)) (node (lf 1008894837821505680) (lf 7315496973) (lf 66528306159701) (lf 15369224222))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670225) (lf 118211661586583) (lf 3162419)) (node (lf 47830836371475) (lf 1414163272303001626) (lf 106390194929471084095537184) (lf 3162467)) (node (lf 88521223397525) (lf 98531217821732469624815622) (lf 62129722712141) (lf 126453501706256)) (node (lf 1876137) (lf 113813011087502) (lf 2072701) (lf 15033172003))) (node (node (node (lf 113809185431687) (lf 126458467762266) (lf 113809185431687) (lf 113809185431687)) (lf 32439284424723) (lf 66526963769417) (lf 3440961)) (node (lf 118209782210711) (lf 4094124061) (lf 958565) (lf 3244397)) (node (lf 10805829783) (lf 12101532535098123534344) (lf 139104396091597) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 16175079569) (lf 1056893) (lf 13825851470))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1876142) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 335911) (lf 1728595) (lf 1056881)) (node (node (lf 113811198697611) (lf 15033213024) (lf 113811198697611) (lf 113811198697611)) (lf 92487031301390908245950482) (lf 1794139) (lf 3178821)) (node (lf 7896026205551422750854) (lf 68723570860061) (lf 1892455) (lf 3441009)) (node (lf 1318945) (lf 1663051) (lf 1974385) (lf 86871887822876))) (node (node (node (lf 9597689991) (lf 128655075131446) (lf 9597689991) (lf 9597689991)) (lf 129205167038635) (lf 120410953375891) (lf 3211535)) (node (node (lf 5570207763) (lf 983141) (lf 5570207763) (lf 5570207763)) (lf 16443154611) (lf 53332555817037) (lf 3408207)) (node (lf 32437673615379) (lf 1499295) (lf 66528037642343) (lf 3424633)) (node (lf 88521357631641) (lf 129207314800843) (lf 1666395641519685682) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 14362001475) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 14295916693) (lf 3260709)) (node (lf 86321931657363) (lf 991287) (lf 6510338127) (lf 3490139)) (node (lf 120409073868947) (lf 1745097) (lf 1630362445917274154) (lf 3539327)) (node (lf 811043) (lf 1695823) (lf 139104664576213) (lf 10604183582))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 14430027926) (lf 3424567)) (node (lf 87421443301523) (lf 12685107371) (lf 63229100089443) (lf 3424615)) (node (lf 846764701413228684) (lf 127008023109831) (lf 68727060930637) (lf 86871619387416)) (node (lf 1368103) (lf 16174932169) (lf 14020102025498287898684) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 16241770610) (lf 1204363) (lf 1204363)) (lf 860201) (lf 63227757748243) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 131956428636256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 50033349713947) (lf 3293509)) (node (lf 84122774184073) (lf 8389107757) (lf 1612345848116297766) (lf 3539313)) (node (lf 2214846489) (lf 58829979639883) (lf 1657395039200706608) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 6862972516324592599178) (lf 1089988771796639890) (lf 3244315)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 3691405335) (lf 51133398229021) (lf 3162451)) (node (lf 50031738740763) (lf 499745) (lf 66528037642281) (lf 3375485)) (node (lf 123705863954585) (lf 1053962173398221003) (lf 133605898215603) (lf 102265185058846))) (node (node (node (lf 13624254603) (lf 117661569302606) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 48934106587159) (lf 3211559)) (node (lf 1237015) (lf 991285) (lf 6376087583) (lf 3318163)) (node (lf 8043618172539944263818) (lf 47834058006599) (lf 129758144512202) (lf 10939924496)) (node (lf 1859747) (lf 1504253957890457614) (lf 1135041812513980596) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 128657222615126) (lf 43432789794827) (lf 43432789794827)) (lf 132503030833297) (lf 53332287348809) (lf 3391803)) (node (lf 118208171548823) (lf 12550824091) (lf 133606435250403) (lf 3211625)) (node (lf 18144022421519) (lf 963883583378350214) (lf 110016824881924623227781164) (lf 100065759117336)) (node (lf 10847144904496058220550) (lf 16174932113) (lf 16980476092) (lf 983075)))) (node (node (node (node (lf 1105927) (lf 12214362166) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 102158438020455122562727954) (lf 3326211)) (node (node (lf 9731956877) (lf 15435874405) (lf 9731956877) (lf 9731956877)) (lf 1482805) (lf 12765570287405265141786) (lf 3293511)) (node (lf 84122707067016) (lf 139100905971869) (lf 128108608643239) (lf 3506547)) (node (lf 6509830175) (lf 99739700883462732043010058) (lf 16175177905) (lf 119857237147676))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 3020251149) (lf 5973385299) (lf 3408159)) (node (node (lf 10403111059) (lf 138554169589866) (lf 10403111059) (lf 10403111059)) (lf 12282388631) (lf 68725987057741) (lf 3408215)) (node (lf 87421711769739) (lf 614467) (lf 132506789404841) (lf 3473789)) (node (lf 123705863938193) (lf 1679437) (lf 133605831098546) (lf 119857371365406))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 12617996333166656897046) (lf 3244331)) (node (lf 47830836387863) (lf 32439015923739) (lf 1843297) (lf 3490145)) (node (lf 51131384569883) (lf 56630151012359) (lf 129207784521898) (lf 119856431841296)) (node (lf 1482915) (lf 13893197967) (lf 8121131097) (lf 13825761358))) (node (node (node (lf 96216999387275) (lf 123159932829786) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 66526426882073) (lf 3350935)) (node (lf 118208171532435) (lf 1548349) (lf 827491) (lf 3391851)) (node (lf 10551960966121102950414) (lf 5973286983) (lf 139104127639757) (lf 119856968712216)) (node (lf 127005875364007) (lf 16175079625) (lf 8658067577) (lf 12215238710)))) (node (node (node (node (lf 4764852231) (lf 123157516910646) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 133605361361107) (lf 3514795)) (node (node (lf 11879456905) (lf 16107044965) (lf 11879456905) (lf 11879456905)) (lf 434197) (lf 14698496154) (lf 3195211)) (node (lf 32437673631771) (lf 1532087) (lf 1044962122311188646) (lf 3309941)) (node (lf 2214797329) (lf 129206509478091) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 5973385237) (lf 3522847)) (node (lf 14161240211) (lf 450613) (lf 105181121517887267174711324) (lf 3211609)) (node (lf 120409073885339) (lf 696393) (lf 59930565173323) (lf 3408255)) (node (lf 1008894837821472912) (lf 1679563) (lf 66528306159669) (lf 126454441230366))) (node (node (node (lf 9887797121271134789642) (lf 133054732320846) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7583703081) (lf 14430126278) (lf 3277107)) (node (lf 47832446984211) (lf 1414163272302936090) (lf 12987084341976450695200) (lf 3228003)) (node (lf 103914654638235) (lf 118211393167559) (lf 62129722712109) (lf 131951059927056)) (node (lf 1482925) (lf 15101190349) (lf 68727329366109) (lf 15033720928))) (node (node (node (lf 96217938927759) (lf 128657491050586) (lf 96217938927759) (lf 96217938927759)) (lf 63225878470707) (lf 53332287234073) (lf 3473729)) (node (lf 118209782145159) (lf 8389107771) (lf 1876195) (lf 3309933)) (node (lf 10805829775) (lf 1646791) (lf 139104396091565) (lf 128653061865496)) (node (lf 8486322021408760414342) (lf 1080987069697327304) (lf 8658034801) (lf 14362722390))))) (node (node (node (node (node (lf 1138823) (lf 15436464230) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 50033618231379) (lf 1056865)) (node (node (lf 113810124955783) (lf 15369764960) (lf 113810124955783) (lf 113810124955783)) (lf 133602945179827) (lf 51133398278219) (lf 3195205)) (node (lf 1253401) (lf 4094074909) (lf 57731273482311) (lf 3457393)) (node (lf 2214846493) (lf 50033081294923) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 131953610063926) (lf 10134560903) (lf 10134560903)) (lf 129204227498123) (lf 133605092909203) (lf 3244303)) (node (node (lf 1812127763) (lf 1876088) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 68725987057755) (lf 3457359)) (node (lf 50029859659795) (lf 1433759) (lf 62129454243913) (lf 3449251)) (node (lf 88521357631633) (lf 120410416439435) (lf 1666395090623021106) (lf 10940039198))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 16443416725) (lf 3309861)) (node (lf 99516339658901) (lf 8120623145) (lf 6510338079) (lf 3539291)) (node (lf 120409073868939) (lf 1745101) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 1368227) (lf 43435743043599) (lf 139104664576181) (lf 138549069316126))) (node (node (node (lf 17043571204107) (lf 14362124374) (lf 17043571204107) (lf 17043571204107)) (lf 97318524493969) (lf 118211594469526) (lf 3522871)) (node (lf 118207768879251) (lf 103916399648939) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 846763051944411276) (lf 118211393151111) (lf 68727060930605) (lf 10200834072)) (node (lf 56628540153895) (lf 13893181585) (lf 16980541676) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 1425528) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 63228026183699) (lf 3227907)) (node (node (lf 7600770206283894702214) (lf 133055940280416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133602945163411) (lf 12765570287955625001034) (lf 3342661)) (node (lf 720660063086346376) (lf 8389107741) (lf 1612345848116068390) (lf 3359091)) (node (lf 53328528793625) (lf 50033081278475) (lf 1657395039200673840) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 12482797626) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 1089990970819895442) (lf 3375389)) (node (node (lf 5570256915) (lf 15436021862) (lf 5570256915) (lf 5570256915)) (lf 3691307031) (lf 68725718605853) (lf 3277139)) (node (lf 50031738707987) (lf 401441) (lf 108807456308923179341512744) (lf 3391869)) (node (lf 123705863954577) (lf 981897982156300426) (lf 134156727894226) (lf 10603749406))) (node (node (node (lf 10403045515) (lf 119860592590926) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 47834326425623) (lf 3260711)) (node (lf 17044108140563) (lf 991273) (lf 6376054863) (lf 3375457)) (node (lf 8043618172539877081226) (lf 56630687899719) (lf 129758144512170) (lf 11678122000)) (node (lf 10773348927599370633250) (lf 1504253957890424846) (lf 1103514964915290292) (lf 12215148598))) (node (node (node (lf 43432789794823) (lf 131955757547606) (lf 43432789794823) (lf 43432789794823)) (lf 132503030800529) (lf 66526963769431) (lf 3440955)) (node (lf 100615582834823) (lf 12550758555) (lf 1053968771944571042) (lf 3309929)) (node (lf 17044242358287) (lf 1035941177416278150) (lf 139104396091627) (lf 102264782405656)) (node (lf 127005338443943) (lf 16175079629) (lf 139104597409980) (lf 1335416)))) (node (node (node (node (lf 1006706695) (lf 113261912113206) (lf 1006706695) (lf 1006706695)) (lf 1044931881915957384) (lf 120410953392339) (lf 3350935)) (node (node (lf 9731956873) (lf 15436914790) (lf 9731956873) (lf 9731956873)) (lf 434227) (lf 120410684874907) (lf 3342663)) (node (lf 87971199107208) (lf 139100905906333) (lf 127008828350631) (lf 3539315)) (node (lf 2214830105) (lf 99740291179273090748661770) (lf 132506990739632) (lf 123155772080156))) (node (node (node (lf 900803498022609030) (lf 12483076154) (lf 900803498022609030) (lf 900803498022609030)) (lf 7315234859) (lf 6241820755) (lf 3440927)) (node (node (lf 12013723795) (lf 16107110512) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 53332555702301) (lf 3424599)) (node (lf 120407194837147) (lf 680003) (lf 1049465172316979368) (lf 3506557)) (node (lf 123705863905425) (lf 6241755211) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 3288702993) (lf 12617996333166656798742) (lf 3309867)) (node (lf 47832447000599) (lf 11584825526706189451290) (lf 53332555800609) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 98530627489893313900199942) (lf 1941613) (lf 123154966773776)) (node (lf 1417385) (lf 13893165199) (lf 8121032793) (lf 14362632278))) (node (node (node (lf 113809185431691) (lf 14630559834) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 66526963769429) (lf 3375425)) (node (lf 118209782145171) (lf 4094124085) (lf 860261) (lf 3457387)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 139104127639725) (lf 123155503644696)) (node (lf 127005338427527) (lf 15101141137) (lf 8658067569) (lf 12483674170)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 10994520700901422022666) (lf 120410819158163) (lf 3547567)) (node (node (lf 11879587985) (lf 16108003440) (lf 11879587985) (lf 11879587985)) (lf 958517) (lf 120410617757850) (lf 3244363)) (node (lf 50029859676187) (lf 1532079) (lf 127558852591782) (lf 3252619)) (node (lf 53328528744465) (lf 129207314784459) (lf 63228563054643) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 7852499029) (lf 3178789)) (node (lf 14161436819) (lf 8120623157) (lf 105181121531399715324264476) (lf 3359067)) (node (lf 120407194820755) (lf 696397) (lf 58830516477995) (lf 3441023)) (node (lf 319523) (lf 15906480331) (lf 68727329415253) (lf 128653464518686))) (node (node (node (lf 86321394720907) (lf 13825409102) (lf 86321394720907) (lf 86321394720907)) (lf 7583703057) (lf 118211594469526) (lf 3309875)) (node (lf 30238650327047) (lf 11584825526706189451290) (lf 12987084341976450662432) (lf 3309923)) (node (lf 86322065875085) (lf 127007486189767) (lf 68726792478797) (lf 9664659472)) (node (lf 1876141) (lf 16174932173) (lf 14020102025498824900700) (lf 1876131))) (node (node (node (lf 113810124972175) (lf 131956025983066) (lf 113810124972175) (lf 113810124972175)) (lf 63225610002451) (lf 66526963769369) (lf 3506497)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 1908965) (lf 3285391)) (node (lf 10671579287) (lf 15638012103) (lf 139104127393965) (lf 131951596797976)) (node (lf 8486322024707295297670) (lf 1008919579920498832) (lf 8658034785) (lf 14631157850))))) (node (node (node (node (node (lf 1204359) (lf 15704899690) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 63228026216531) (lf 3162371)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 51133398278171) (lf 3227973)) (node (lf 2214797335) (lf 8389107765) (lf 57731273252903) (lf 3482023)) (node (lf 53328528793629) (lf 58829174317131) (lf 1657395039200706664) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 133605361344659) (lf 3457297)) (node (node (lf 3422740499) (lf 16912449637) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 53332555816989) (lf 3490127)) (node (lf 32437673615371) (lf 102266796621982) (lf 66527500755017) (lf 3187075)) (node (lf 123705863954589) (lf 129206509461643) (lf 134706483716307) (lf 11678236702))) (node (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 134154714497172) (lf 3326245)) (node (lf 117108525703317) (lf 8120623129) (lf 6376087639) (lf 3244381)) (node (lf 6862900449933387776138) (lf 125358554317000) (lf 130307900334283) (lf 85771570872336)) (node (lf 1400995) (lf 1504253957890457670) (lf 134706483601589) (lf 1425443))) (node (node (node (lf 17043571204103) (lf 15369683030) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 53332287348821) (lf 3211577)) (node (lf 87421443301511) (lf 103916399583387) (lf 106994141352965631956762658) (lf 3506535)) (node (lf 1302559) (lf 127007486173319) (lf 110016382146554406048989228) (lf 10939990040)) (node (lf 56628540137479) (lf 16175079631) (lf 139104597409980) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 16912859260) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 102157552558725185994768402) (lf 3260675)) (node (node (lf 1187857) (lf 15033368672) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 12765570287955625000986) (lf 3162439)) (node (lf 720660063086346376) (lf 139100906021037) (lf 1612345298024710182) (lf 3391859)) (node (lf 2214846481) (lf 58829174300683) (lf 13577380161132188991536) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 117660227125306) (lf 84122371432583) (lf 84122371432583)) (lf 8633913990596238000266) (lf 1089990970954113170) (lf 3522845)) (node (node (lf 5570453523) (lf 131957099724906) (lf 5570453523) (lf 5570453523)) (lf 30239992635415) (lf 68725987057749) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 1441222253529661472) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 88521223381137) (lf 1053955576194228362) (lf 134156727894194) (lf 113260301500446))) (node (node (node (lf 11476787339) (lf 123159127523406) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 12617996333166656897094) (lf 3309863)) (node (lf 17044108140551) (lf 991257) (lf 6376054815) (lf 3408225)) (node (lf 1286173) (lf 56630687948871) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 1384611) (lf 12322848423038629232654) (lf 1135041811574325428) (lf 12482723875))) (node (node (node (lf 9961593089371192508422) (lf 14362280022) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1080961229026328744) (lf 53332287348761) (lf 3506491)) (node (lf 118207768879239) (lf 102816351084699) (lf 1089997568963535010) (lf 3342697)) (node (lf 10551960966121102983190) (lf 1035945575462789254) (lf 132507057873101) (lf 113259898847256)) (node (lf 127005875314855) (lf 15101173905) (lf 1056863) (lf 16912449571)))) (node (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 133605092925651) (lf 3449251)) (node (node (lf 10805715087) (lf 15704342629) (lf 10805715087) (lf 10805715087)) (lf 7852171315) (lf 14698561738) (lf 3424585)) (node (lf 87971199090824) (lf 851282596235411612) (lf 127558852821190) (lf 3178869)) (node (lf 2214830097) (lf 99740291233316286277107722) (lf 1990771) (lf 10469810204))) (node (node (node (lf 900812294115631238) (lf 15369453626) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 7852433491) (lf 3473695)) (node (node (lf 14161207443) (lf 16241328242) (lf 14161207443) (lf 14161207443)) (lf 12282290327) (lf 68725987057693) (lf 3473751)) (node (lf 120407060603027) (lf 811075) (lf 1080992018976014504) (lf 3359103)) (node (lf 725166411895472272) (lf 7315628109) (lf 68727597867123) (lf 10604027934))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 12617996332616565440534) (lf 3211569)) (node (lf 30238650327059) (lf 1414163272303001642) (lf 12987084341976450695256) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 98531217785703672605851654) (lf 68727060930667) (lf 15369109520)) (node (lf 1482921) (lf 113813078204559) (lf 13872528070710125199448) (lf 14631067738))) (node (node (node (lf 87420906365063) (lf 15369715802) (lf 87420906365063) (lf 87420906365063)) (lf 63225878454323) (lf 53332287332377) (lf 3408193)) (node (lf 118208171532423) (lf 4094124077) (lf 893029) (lf 3178861)) (node (lf 10805829787) (lf 7047159881) (lf 130307900154029) (lf 10201374744)) (node (lf 127005875298439) (lf 16174882961) (lf 8658067553) (lf 1425475)))) (node (node (node (node (lf 4764917767) (lf 15369420854) (lf 4764917767) (lf 4764917767)) (lf 10994736873683535806474) (lf 133604958691475) (lf 3383707)) (node (node (lf 6493974569610265067656) (lf 16241279077) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058227) (lf 120410617757850) (lf 3342667)) (node (lf 50029725442067) (lf 1532063) (lf 127008761233574) (lf 3375481)) (node (lf 6509830169) (lf 120410282221707) (lf 1666395641519816786) (lf 10469965852))) (node (node (node (lf 5033287691) (lf 12483231802) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 7852433429) (lf 3195173)) (node (lf 7748434236364146507923) (lf 450601) (lf 6510338139) (lf 3391835)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3473791)) (node (lf 352291) (lf 13758980237) (lf 112434676543674628493180980) (lf 131951999451166))) (node (node (node (lf 95118293082253) (lf 138552290541646) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914660876304) (lf 14430126230) (lf 3326259)) (node (lf 47830836371463) (lf 1414162721943142426) (lf 1843360) (lf 3342691)) (node (lf 720662262378037388) (lf 127008023060679) (lf 68726792478765) (lf 138548129792016)) (node (lf 1876149) (lf 13893214353) (lf 14020102025498824900668) (lf 15435874339))) (node (node (node (lf 96217938911371) (lf 14630715482) (lf 96217938911371) (lf 96217938911371)) (lf 63225878437907) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 7896026205551489900690) (lf 68723570860085) (lf 1941733) (lf 3375473)) (node (lf 10671546511) (lf 1908937) (lf 8855504637150434525356) (lf 10201530392)) (node (lf 1384489) (lf 1080977173958426768) (lf 1056889) (lf 15033811040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3245dc4f70ad1 0x130c1e348bd84ba 0x6f40e1850a917f 0x230e1bd83d89183) (w 0x1632462c34908b5 0x1ce437048c7917a 0x18c639c86309193 0x148c44748cb8cea)) (q (w 0x1ce433a48cd910e 0x222c23e877c919f 0x4ac0b748d1916a 0x20fc25f819311a7) (w 0x22a46ac87f0f86 0x187433f404f809e 0x19fe39287228117 0x1c0e39187250e05))) (q (q (w 0x145a46bc12b1065 0x1c9436848d989d6 0x137246dc4dd0e46 0x175a46ec193098a) (w 0x18c436648df8a46 0x17c2471c17311c3 0x239e30d88e58e82 0x23ae0b988e98c72)) (q (w 0x23b630f87370be1 0x1ce439b48ef8e3e 0x1374478c5f10d9a 0x1424464871e91e7) (w 0x19a247ac52311be 0x1b2c32248f78e72 0x23e619f81cd0d16 0x1b9247dc1a109b9)))) (q (q (q (w 0x23fe28788fd8c32 0x237a480c28d0021 0xe8c24b48ef91de 0x241610785369207) (w 0x1cdc483c7390dfd 0x242629185f10b1a 0x242e1ef83e5068d 0x1be2486c61d0c75)) (q (w 0xcfc2b486870e3a 0x243e17c879c8ad3 0x5c2488c0ef08c5 0x24560c989138256) (w 0x1eca463c523118d 0x1ed248bc4bf098a 0x245e48b88730996 0x24660c9818f0ea9))) (q (q (w 0x20cc41f846d11e5 0x17542c6491b905e 0x1b3437f84dd123b 0x7241478010923f) (w 0x18f43938658851f 0x118a32cc1cd0506 0x241c370492186f6 0xf741a346e18b0e)) (q (w 0x24962b6854a9247 0x249e396872f0d9d 0x1caa3eac7d50021 0x1b5436949298c3e) (w 0x24b638386a49257 0x198a497c6d50d4d 0x238426d46178c2e 0x1cb439786768cc7))))) (q (q (q (q (w 0x131c3d94931865e 0x24d639c86bc9267 0x186c33749378d9a 0x24ee397866a9273) (w 0x24e4361493d8c66 0x1f5e3eb80109273 0x24fe44084c710e1 0x423f8c7f10021)) (q (w 0x1f4400849418fb6 0x18a437e86428fa3 0x17c2060c0c1039a 0xe6424d46298e7a) (w 0x130c26688629287 0x213c04487fe928b 0x212c04487fa928f 0x5224a3c9470982))) (q (q (w 0xd1a0a4c14b0016 0x133c438414b87b6 0x133c42549498f8a 0x13343d8484b8f5e) (w 0x42425c84b09a2 0x1ca434247dd8fba 0x17924a5c33f0d76 0x1ad24a6c4ff0a02)) (q (w 0x254631a894f8e4a 0x1ce4358495388aa 0x1f363e6801092ab 0x255e40b82c310dd) (w 0x206c40b846d1051 0x256e4aa86cc92b3 0x18e24aec72f0e59 0xb0c447461b8c36)))) (q (q (q (w 0x18fa4b0c81b12bf 0x199e0e686670e52 0x191a4b1c683067d 0x126230ac1cd0c2a) (w 0x13043da4647816e 0x11641ec4965899e 0x20cc260882e92cf 0x25ae211845e92d3)) (q (w 0x1fe040807f0ff1 0x15324b6c0b90021 0x130426d496f89d6 0x25ce39c86a092e3) (w 0x1cbc35f49758d9a 0x1f0a4bcc6b312ef 0x17fc437497b8bfe 0x25fe496863692fb))) (q (q (w 0x18044474981879a 0x17fc44749838bf6 0x14cc28e49858c0a 0x26040b9498783da) (w 0x1fea4c4c7a70ff2 0x219a4c5c7a7099e 0x1e9a433c7b9099e 0x1ec24c6c7f909a2)) (q (w 0x132c43049339266 0x125a499c933099e 0x7cc28e498f874a 0xbec17c87a083e7) (w 0xcbc46787369323 0xbe43cc48cf8be2 0xc3440749939072 0x132c43f49958f12)))))) (q (q (q (q (q (w 0x148c28649978f86 0x1f0c268885c9333 0x1f0c267886e9337 0x228c33382d090df) (w 0x199e3e4801085a3 0x1ec23e9c7d30021 0x218e4b28863098a 0x259644384c50f75)) (q (w 0x1f044cec4e30f79 0x26862718888933f 0x268e4cf84c5111a 0x22163dc84c51109) (w 0x1f6e3ed84c50f49 0x14d24d2c41908bd 0x1d0229ac59506fe 0x18e631c87418daa))) (q (q (w 0x260c44585fd1169 0x269e30c87049307 0x26a602a855109e1 0x26ae3fd846d1019) (w 0x1e5444884ad10e5 0x90c1268550935b 0x13fc1e08580935f 0xd0c1a284009363)) (q (w 0x26d639c86f09367 0xec2388c7250e21 0x241c37849b78776 0x241e39c870c8de3) (w 0x10541a349b98dfe 0x1c36494870c9377 0x42494c36507b1 0x181a4dec0f701e6)))) (q (q (q (w 0xc31e89bf8e4e 0x16dc3e149c1839a 0x1c3e397870e9387 0x1f124e2c2c31161) (w 0x181c00149c39386 0xdec1b746078c12 0x1c064ae87008c13 0x25024e3c5b70b45)) (q (w 0x18241ec49c9827a 0xb04161877e8c13 0x273616187f29397 0x19c24e7c3e3068d) (w 0x16dc2f0461d8c3a 0x72c27d84ee93a3 0x274e47b872a89df 0xf624eac5e105b2))) (q (q (w 0xdfc1fe49d78746 0x15b42a649d98b2a 0x186630c867a93b7 0x277626184c50f5d) (w 0x277442784d10f69 0x277e48b83a313bb 0x1c124f0c5b50bc9 0x15b42f246198c32)) (q (w 0x1d8c262877493c7 0x206c26287a893cb 0x27a62e8859e93cf 0x11723edc7db0021) (w 0x15544f049eb81ca 0x13143d349e18b3e 0x13143de49ed8ffe 0x1c1c37a49ef9112))))) (q (q (q (q (w 0x17ac15285e48deb 0x27ce13d82d893e3 0x10aa379c72f0de5 0x164c2bf49f58882) (w 0xbcc2aa85ea93ef 0x27ee30e82d693f3 0x1a0c355c7270d55 0x1a66393869893fb)) (q (w 0x27fe19f83930d06 0x24fe49f813d0fe1 0x21604280890ccd 0x178a044c8bd1011) (w 0x108424f4a018aae 0x28162ab858a9407 0xf62503c7250dc5 0xb42324a0986c6))) (q (q (w 0x2cc22f4a0b8052 0x283e0ed8270941b 0x1192508c247062d 0x1cbc3594a1386ca) (w 0x285e1e8845a942b 0x137a4f0c9e10a7d 0x7e428c417982f2 0x52e1f0814a9433)) (q (w 0x178a3b3c7670021 0x162a50dc61f0e56 0x1a0a30fc61f0dfe 0x1a0e19f8003137e) (w 0x9d613a82791381 0xd1a0e7c1cf0021 0xbcc2f5427987e6 0x1fe426687fa937f)))) (q (q (q (w 0x287630e82d8899b 0x287e3fd84c70ff9 0x1ffa276c4fb09d9 0x1c22510c7f90986) (w 0x108422f47098daa 0x289620d84989447 0x20141a7814b0ff1 0x203a513c80309d6)) (q (w 0x3ec0084a298bd2 0x8fc47c4a2b81ea 0xb2c166843f0772 0x5540ab85e10bc6) (w 0x15fa11fc62d0e56 0x16b41de824d0a8e 0x125a1dcc5e90bca 0x34c0b7443f8842))) (q (q (w 0x1454277462d899e 0x28b639786328a2b 0x63c16c893d02e1 0x23c426c4a2f85f6) (w 0x12344bb873a9463 0x17dc2528a338be2 0xe343414a35897e 0x47411f438d870a)) (q (w 0x8fe2ff8185061a 0x28de1bf837b0a39 0xb6a51cc4eb0b59 0x1541d74a3b927a) (w 0xffa51ec499092e 0xd141a184df0366 0x151416985a4947f 0x123450d86bc9483))))))) (q (q (q (q (q (q (w 0x14842da85d69487 0x135a522c5170b5a 0x14fa523c3cb12ea 0x256c26e4a498aae) (w 0x28b435f4a4b88aa 0x10242028682945b 0x293e39f85f0949b 0x1b963728a518e0e)) (q (w 0x1b0a13cc3ed04f1 0x238426e48e791ce 0x294e034817111c3 0xeb252ac11b02dd) (w 0x119252bc347082a 0x12942484a5986c6 0x297639d85f094b7 0x18e62f8863902e1))) (q (q (w 0x1b0c2cf86d50e25 0x184c339869e94bf 0x152a34fc003072a 0x1b4a530c39b0ae6) (w 0x137446387098e12 0x161a531c74d0342 0x15c429b4a658a4a 0xf1a533c5c703c2)) (q (w 0x1d324bac4dd12ea 0x29443524a698342 0x29b6063878894d7 0x203a537c8e902dd) (w 0x17ec2f988090ada 0x2386470816e94e3 0x1e224a9c95302dd 0x14cc28c4a738332)))) (q (q (q (w 0x1da20f7c1ef14eb 0x5943c44a77831a 0x17742ef84ad05e6 0x17c43a086b894f3) (w 0x23a4469474188aa 0x29f63d387f514f7 0x203c188c3110f11 0x28a453fc4a5094e)) (q (w 0x32c0884a29894a 0x1cbc52e4a818ed2 0x1774542c72d1507 0x2a262528a30950f) (w 0xcfa545c1930f4d 0x4443b4468d8d1a 0x11540838183151b 0x1cbc36786b309b2))) (q (q (w 0x203c25285dd0e5a 0x1ace2da85c3088a 0x32c3968a1508a9 0x203c25286b30bba) (w 0x177a50ac5b50b86 0x29d2547c7390e56 0x7c60f0858103e2 0x145c53ac02d0a31)) (q (w 0x170c0f881d514ce 0xd1427585ad0b8e 0x16c4159845e83e3 0x132c0c68a7c9523) (w 0x13842a94a7d8f4e 0x20242c088f5044a 0x29f43ff83e71006 0x29ba112c8050636))))) (q (q (q (q (w 0x1fd409584df0306 0x89423e87ff0636 0x28ac3b487a70996 0xd2406580f101f2) (w 0x16d42e1845b08be 0x89640683450f92 0x148c372c6e50a11 0x3c43b448f59012)) (q (w 0x8961128a909457 0x1422548c2c70ed1 0x2a4e29186e18dc2 0x89454ac9cd1019) (w 0x249c2ee42258ffa 0x170c40784a509ae 0x25408649278b6a 0x28c204ac401012e))) (q (q (w 0xbec3fa40978322 0x25c54bc7a7063e 0x1b4c36a87350bc6 0x203c3a684a509ae) (w 0x155404a856d07d6 0x1fc081409589a6 0x25e3e480b50022 0x2c453e80950ed1)) (q (w 0x3843e48011051e 0x6444794a7d8f4e 0x29f403a8a998e9a 0xd410a4a7d8f4e) (w 0x16442c9809503c2 0x100405882890ae2 0x29f4040807d0022 0x1f243f981fd012e)))) (q (q (q (w 0x134c3fd83c31006 0x2a643d340359356 0xa34008807f00ea 0xd143e485b1006a) (w 0x15544d589270786 0x1c1201ac36f07b2 0x2562c3807f94a2 0xf9c04bc8090a46)) (q (w 0x287c40680350ffe 0x1ff44028555044a 0x85636a86b8806b 0x286a112c0e10e81) (w 0x17c43fa873705f6 0x8943d3831f06df 0x203c25284c90fe6 0xd3c54988090ada))) (q (q (w 0xa2c1b742258aaa 0x15b440784a5044a 0x16c42708a931012 0x13241a78a150b5a) (w 0x8a414742258aaa 0x1ae6256878886df 0x17c439b82fb151d 0x203c18d87058fea)) (q (w 0x13242aa85b50b86 0x20123a0c7fd0ff2 0xbec50e48f591ea 0x17c43d387430256) (w 0x15b44078a1b8646 0x9cc14587f511ea 0x1d042d685b109c2 0x20341a784c9139a)))))) (q (q (q (q (q (w 0x1fe41b6845b0ff6 0xd640287fd006a 0x9142a984e10dc9 0x200c40485810a46) (w 0x8fa372c5c3068a 0x1e2439b84ad0e72 0x6ac0d885f10f4e 0x1fdc2e1880f09be)) (q (w 0x1fe426488010f8e 0x1d065368446847f 0x3844c44a51895a 0x6ac3a687a700d2) (w 0x1fe426f8183036a 0xb7c30e87429313 0x125c01a4a6d8be2 0x2d41d38010806b))) (q (q (w 0x29f622d845f06da 0x1acc283844d0561 0x2d42eb848d0fe6 0x1c8433086bd051a) (w 0xe9c39787390022 0x17743fc872d0e56 0x15543e484a5044a 0x16cc13985b50706)) (q (w 0x16b42e1880f101a 0x23bc40442258a8e 0x141e40283e7089b 0x2932359c31f0f4d) (w 0xf3c29384a9002e 0x175c2ee8455089e 0x1c7c39586b50d4a 0x1cfc39c87250e0e)))) (q (q (q (w 0x17c41a787370e7a 0x141c3fc83ad0072 0x1f1c3fb82250ffe 0xe0c1a285551002) (w 0x1ff4402880d0b6a 0x151c2d685c3101e 0x1ce439585dc844b 0x17c43c48737095a)) (q (w 0x2e4126824f02ca 0xe9c1f380110b02 0x203c2aa88030f92 0x1545428a78849f) (w 0x1ffc12783ad0096 0x1ff450f82251356 0x16d42d983450aaa 0x16b42e1880f088a))) (q (q (w 0x1262112c7fb0a8e 0x29f411283a912da 0xd42a387c90b66 0x237c3818586806b) (w 0x89640288090a46 0x117a127c6810cc9 0x249a254c45b0056 0xf9c11245078aaa)) (q (w 0x89640685b50aaa 0x1b5403486a70799 0xfe447287a70e9a 0x1fe41a786e50646) (w 0x203428387ff044a 0x286c3fa4225900a 0x16c4139828b0a0f 0x1fec50f82250ccb))))) (q (q (q (q (w 0x89601a87fd0952 0x1cda353c8f109ad 0x20242f880890c3e 0x187e2aa83e707d2) (w 0x26aa112c2251529 0x1da235ec0350952 0xd3c40684731312 0x1fec3f9861f0ff2)) (q (w 0x1ffc40280350952 0x8c089461f8d7a 0xf9c372834907b2 0x3b411f880d088a) (w 0x203423984710ed2 0x1af43ff861f0cca 0x12a43fd8a1f044a 0x8e3fe8035100a))) (q (q (w 0x2872076c02707b1 0x17c43d387430256 0xa7c3fa82910646 0x1f242f482f305c2) (w 0x16c4003822584e6 0x12a450f80350b86 0x1ff401a8023101e 0x273414587048047)) (q (w 0x12a4406880f143e 0x16b42d985b50b86 0xd42aa80230a8e 0x1b5439a85e28047) (w 0x125c011423f8da6 0x133417587048517 0x16d42e184a9101e 0xe8c2d685b3144a)))) (q (q (q (w 0x1554011828b0a8e 0xbbc1154023806a 0x7840f78290806b 0x13ac122836f0b02) (w 0xa2e15887f283df 0x299c28c82b503f1 0x78c145436f89d6 0x160429985190566)) (q (w 0x1cbc330836f03aa 0x12c02a8a790e5a 0x2d400881ef0aa6 0xd142aa845f0196) (w 0x16d43e4880303e2 0x16cc13984450b8e 0x13ac2d685c3101e 0xe9c48041ef8046))) (q (q (w 0x145c28c836b03f2 0x7541228a670aa6 0x26ac50a428b89d6 0xd241b583e70ffe) (w 0x16040f085330a2e 0x7bc3fd8a1f0516 0x7c41a285550ffa 0x16cc2e387c91006)) (q (w 0x8c27585ad0b86 0x125c02a896c83df 0x7c42d981ef144a 0x200c3e4802309d6) (w 0x7be538880c8047 0xdb422d40238046 0x69c3d341f18952 0xf041a3428b8f12)))))))) (q (q (q (q (q (q (q (w 0x8c2e3c80306df 0xd602980348047 0x136a30fc1ab0f4d 0x4ac0c9848f126e) (w 0xc6c19187f50f4e 0x155404a4661897e 0x20342918601097e 0x25640487ff100a)) (q (w 0x2a5a083c1071519 0x1ac42f1845301c2 0x1fcc36a87390e6a 0x135c33086d30d9a) (w 0x12942fb84bf0aaa 0x5440b087888cc3 0x5460c182f30232 0x1fec330c9ab0cc1))) (q (q (w 0x15bc4078347082e 0x100c40180950ada 0x1e9a04ac7ff0046 0x3840b746658322) (w 0x1ff420d836e8d7b 0x2560118803012a 0x25a372c41706dd 0x106c20b8a1f0aaa)) (q (w 0x8c40183c1068e 0x25e402880d14e2 0x11cc034861f0ed1 0x1ad4352844f079a) (w 0x1cf439f87250e0e 0xfe41a7874d0be2 0x1fec1f384df0ff2 0xd1c20d8417143e)))) (q (q (q (w 0x203453880970ade 0x8c2018803012a 0x148c2844095900a 0xf3c0b68492812f) (w 0x115c06f80d9071a 0x1c1c35f86b50d4a 0x1cf439f872f0e4a 0x8ac2a9461f8e76)) (q (w 0xeb4002836a8e07 0x1ce436684d68e0b 0x154c01a849a8e43 0x106c1a383bd0aee) (w 0x1a1c19f403589d6 0x161c38085dc8d0f 0x441d3836a8e03 0x154c28b8519005a))) (q (q (w 0x1cb60ea82450a6e 0xdaa390c7210d61 0x145c493c519005a 0x147a4b6c521126f) (w 0x60c26e498986ce 0x145c482851e942b 0x19ae541866a920b 0x200c3724a1b85b6)) (q (w 0x8942c046e58046 0x107c220872d0b5e 0x8c3e485c7068a 0x13ac3728483143e) (w 0x29d22e3c0951006 0x14c0eb80110a6e 0x16bc2a9849b0b9e 0xd1c01a83bd0ae6))))) (q (q (q (q (w 0x171c3fe841b084e 0x8c40187c9120a 0x1c0a01ac09509d6 0x7e428f45c7875a) (w 0xa1c2e3800506d6 0x24dc29981e1050a 0x19843ff428589d6 0x1fec2b6880f07ce)) (q (w 0x11043fe85af050a 0x15bc1a3841b082e 0x200c3e480350ae2 0x25427580230806) (w 0x4ac54b402383de 0x25617d82d6806b 0x1e9a0f7c8eb0f4d 0x26f4072828594ee))) (q (q (w 0x125a143c7c90022 0x171e3fe836b873a 0x1ce4366819309b5 0x2652330c5f10e6e) (w 0x1242372c4df034e 0x1c8422a47038256 0x1b8c46285088e43 0x13842f8873d0e4a)) (q (w 0x200c1a3839b0a96 0xcfa396c4bf0046 0x13842d6468b8d16 0x1b8c46f85090b6a) (w 0x1cf439c87250e3e 0x1cde29185fb0e6e 0x16b42d982a30b9d 0x26f61ed81f0918b)))) (q (q (q (w 0x17c2396c72d0ffd 0x12fc40285fb0e6e 0x1cb40f847379012 0x202440685230bf6) (w 0x200c1a389bd100a 0x17ec1ef8a628e5b 0xd3c39b43df900a 0x20144d583df0ff2)) (q (w 0x1fec3fe880d1012 0x231a1efc36b143e 0x26f61f7873780fe 0xf7c3ff880d0bf6) (w 0xdac3fe872d143e 0x20244018347100a 0x1cb611d856887bf 0x142428782070a5d))) (q (q (w 0x28761f687fe840f 0x11f422f80e50ed1 0xf7c401892294c7 0x299e4d586a69247) (w 0x12fc252892303e2 0xfb440685f30ffe 0x248e1ef8803068e 0x29c63d383231399)) (q (w 0x1a0433882db0256 0xbcc3fa85f10e86 0x17ac10b82e30bfa 0x9e42a887ff1442) (w 0x203c40683dd0776 0x200c1a380231246 0xc443fa42e387be 0xe32188c12b023a)))))) (q (q (q (q (q (w 0x149c00e8409080a 0x142428783c7089e 0x1ce437386a10d62 0x1c8436986cd0daa) (w 0x761a785fd09ae 0x171a1efc9fd067d 0xb8e401834705c6 0x85c17480950fe9)) (q (w 0x1b54361409584e6 0x171e35987f4880b 0x4641778a6d0fe9 0x9cc2a8849f042e) (w 0x1ace30287fe8d63 0x299c2548a7d0a95 0x129401187c90b52 0x16a617185c3101e))) (q (q (w 0x8a43c4806102c9 0x1fd408c811d0446 0x1784469816f05e6 0x1b5434087350c76) (w 0x64426d86d30dae 0x1fca111c74d094a 0x1e9c19180eb1522 0xfac2a882230453)) (q (w 0x32c1a488f507a2 0x88e406845f08b6 0x299a226c44d1009 0x16d41a280230446) (w 0x170c40784a5088a 0x16a42d984e105c6 0x1fec4d5801c8447 0x138411187f903e2)))) (q (q (q (w 0x1fdc25285a90b66 0x203440288010f8e 0x88e17185c3101e 0x1adc22a80cb020d) (w 0x25d435281830e0e 0x1fec4d5834f078e 0xe0c1d187f903e2 0x201411187fd092e)) (q (w 0x23d2083c2e3088a 0xf441f3854b09c2 0x88e22d81f10692 0xfa440487371009) (w 0x1da231dc3e70b53 0x1b4e0da86b7859e 0x137c1a286e787fe 0x1cd60348a708e43))) (q (q (w 0x1cfc38386a5079a 0x1c841fc874d0be2 0x1fec31d87f9069e 0x8c08387ff0446) (w 0x41e1718805101a 0x27b43fe817d0931 0x1ff20bec4d3097e 0xf443d384970996)) (q (w 0x7c40be87ff02f2 0x13320bec45f08b6 0x5f60be8a1f1206 0xc6c2834107820e) (w 0x171a111c2c70fe6 0x111a283c11d0242 0x141c3a045c7818e 0x15441c18a510922))))) (q (q (q (q (w 0x1cbc33886bf012a 0x1da43a1873b0d02 0x16c413982230be2 0x8c083880d05c6) (w 0x19ae33582d88447 0x88c35fc5e5101d 0x51a111c1070046 0xea40ac817705d6)) (q (w 0x125c26f84990162 0x12dc3a04159888e 0x1da439c86cd09ae 0x25d41e3819f0d42) (w 0x20141a786b10706 0x5643ff89ab0ff6 0x240c3fc81f10d7e 0xb8c01182230ffa))) (q (q (w 0x41e0be81070b62 0x15342a580570759 0x296c0a885e082b3 0x1b44360873109b2) (w 0x25c4044151894a 0xb3c515417d900a 0x170c2f24223939a 0x13662f9880f05d7)) (q (w 0x74350c4a50d7d 0x7640087c70fee 0x41a358c8f109b5 0x8c171880d09b2) (w 0xb8e1a783c6820f 0x24da26cc34f117d 0x8ac25481d50a6e 0x126405c82ef0022)))) (q (q (q (w 0x2862360c057075a 0x8ac14681d50a6e 0x1b041b3828f0022 0x15c2d98345120a) (w 0xb94121822a851f 0x26340348a2e85cb 0x5dc3fa874d0f4e 0x137c08c82ef07f2)) (q (w 0x15c3fc83ad0932 0xa3c40783e704e6 0x200c3e483450b86 0xd1a147c5ad0b66) (w 0xa3e401828f0776 0x41c4b784eb0a96 0x14842eb46c18046 0x1cbe40689371356))) (q (q (w 0x1c9433682fb05b9 0x1fd4254872f0e46 0x46405c82ef0022 0x16d410b87c9144a) (w 0x170c40785b304e6 0xd1402b83ad0b5a 0xd452d42dd8ffe 0x1b5439586c30bc2)) (q (w 0x1fd4334866f0e72 0x129425f82e9012a 0xd9c48089cc806b 0x5443928723148a) (w 0x16d42d987c91356 0x54625f880d0b5a 0x544177c36308b5 0x203c16e83a30ffa))))))) (q (q (q (q (q (q (w 0x25bc02b85c3088a 0x13ac2a583830b5a 0x1b043ff81070046 0x17ac01a880e82a3) (w 0x5441a3839d0ffa 0x16d440186c10ffe 0x15c17283830b5a 0x25bc27585b30a96)) (q (w 0xd63e48023020e 0x152c01a828f0d65 0x8c08384eb12de 0x41e0348170806b) (w 0xf320a8c4c91379 0x1c1c23186a50692 0x17c4475873f0196 0x26040b8428f80d2))) (q (q (w 0x17ec40642dd80d2 0x19b6034874c8cd3 0x1d0c34086710129 0xb942f6880f0be2) (w 0x16ac2a6854b00ae 0xd1c22080230f92 0x2a5204ac0351006 0x187c172c7a70646)) (q (w 0x1b8c227850906ee 0x17c439e87250d6a 0x20043e387f7069e 0x18ec40645ab900a) (w 0x1fec20185ab0ff2 0x200c1a38431143e 0x2542d787fd09c2 0xd440183470882)))) (q (q (q (w 0x72c2764095943e 0x7e60e281f889db 0x17320fec1c503f9 0x72c27845ab8a02) (w 0x8ae0e3822a89e3 0x8ba116c1c70459 0x7140fd422f838e 0x172e28085ca83f7)) (q (w 0x173a148c1c90521 0x13fc2bf45cd8a02 0x14de27e85368aff 0x2122c0c4ff0b01) (w 0x6fc10f40818102 0x87e2fd88de810b 0x16fa296c4f50a59 0x181446e45bf89f2))) (q (q (w 0xd6619883588b9f 0xe521cbc333072d 0xccc1c943958666 0x14be27a852e8727) (w 0xa0a2e0c4f90b81 0x70414042838382 0x7a60de81e88503 0x159a2b5c4f70ad5)) (q (w 0xcd4209456789ee 0x103e19a840e8827 0x872208c3350821 0x6f40f5421d837e) (w 0xd5e198835683d7 0x139a1aac33106a9 0x70c27244e78386 0x13a60e184e889cb))))) (q (q (q (q (w 0x26922f6c94710c5 0x13fc4fb461f81ca 0x18ee26588d289ff 0x2452338c93f1291) (w 0x70432c46a5898a 0xb463f582d08cb3 0x1a7a359c601148d 0x72c4d4469f8666)) (q (w 0x1b062608a4a8d6b 0x294a199c3330719 0x12fc544438d89a2 0x1b5619a8a4c8d87) (w 0xb72371c4c511c1 0x17fc48f42dd89a2 0x184630880028e47 0xa309c6130005))) (q (q (w 0x1834001460b8c16 0xe30780028c1b 0x732307c63d0399 0x19040e6463d8c7e) (w 0x190632181cc8c7f 0xcfa0e6c6450399 0x1a2419f46438d0a 0xde634b8378867f)) (q (w 0xde22f8c7430be1 0x1c1c31343798e4a 0x18be340862e8c4f 0x1a3a322c7270db1) (w 0x1c9c32446818e4e 0x194639486508c93 0x182a342c7290d35 0x1ca431e460b8e52)))) (q (q (q (w 0x190e39486428c7b 0x1832344c71d0db5 0x1c7431f460d8e3a 0x1a1e38e86868c7f) (w 0xa326c6fd0c99 0x1bf432040038dfa 0xcfe37e833e8c83 0x1842347c6cb0d25)) (q (w 0x1b2c34546118d96 0x197e339865e8d17 0x42309c6730c25 0x74c00841c5838a) (w 0x72e0e5801083a7 0x420e3c1c70021 0x74400841c98392 0x19ce3d2801083a3))) (q (q (w 0x42349c7e10021 0x1e1c00846978fd2 0x1b2e3f680108d37 0x4236cc7e50021) (w 0x240f040118e96 0x3600681e08013 0x139a007c00f03c1 0xcdc27241e1866e)) (q (w 0xcde19b84e889cb 0x13920f0c4f303c1 0x13cc19b44e589e6 0x139e27d84f0866f) (w 0x13fa274c9450bd9 0x105424b44f18782 0x17b626786bc89ff 0x231a359c4c30d65)))))) (q (q (q (q (q (w 0x14c35a46bd8bf6 0xe360c8838c8d6b 0x246a361c5f70d85 0x17e404a46db92d2) (w 0x179440784170836 0x8c01a83470882 0xfb40be40959006 0x13843148a07101a)) (q (w 0x152a0bec0950b5e 0x8c0be85a70776 0x1a2a0bec035012a 0x2022234c47108d2) (w 0x5f4238c66907da 0x52c05e87f9069e 0x200c50f87fb0852 0x2541a28805006a))) (q (q (w 0x1d3414782e482fb 0xa3e26f83ef0306 0xa3c172c3db0ff1 0x1324172428f812a) (w 0x11c404a828f0cd3 0x5f63fe809502fa 0xf343a68069152d 0x24ec49683ef05b6)) (q (w 0xbb43fa8a5d149e 0x154424d82170232 0x179440785f9073a 0x289c26687f90b4e) (w 0xe743fd814b0a96 0x8c401817d0842 0x25604a8345006a 0x71c1f383671209)))) (q (q (q (w 0xd1c20d841f075a 0xd44b783bb00ae 0x8c275854b1006 0x17fc4064095812a) (w 0x1fe41c582e282fb 0x15542ab86be851f 0x25440385230b0e 0xa3a171c809101a)) (q (w 0x13b42d6428f87ce 0x1c8237ec09508e3 0x293c496828f0b52 0x20143fe87fb143e) (w 0x8a22d4c80f0be6 0x161c37f88ed0996 0xf9c40485230aae 0x17cc2d4845f03e2))) (q (q (w 0x1bf42e1880f101a 0x1ff44018347100a 0x177a114c095100e 0x269c4ae85890652) (w 0xb8a2c4ca4f14ba 0x293c49689a7051e 0x1fec2208095100e 0x20144018347082e)) (q (w 0x105c50f87fd02fa 0x8a640183470452 0x264416c89d30bbd 0x262c0a081350fea) (w 0x17cc25485230b12 0x20340e488090aae 0x170c1d283e7101e 0x125c51e82730b6a))))) (q (q (q (q (w 0x16cc2d681190172 0xd1c114841b144a 0x201c40284ed1006 0x240e44141812a) (w 0x15e42f24229801a 0x20240a887f8851f 0x19d20a8c3ed07b6 0x54440642e391da)) (q (w 0x5460a087fd100a 0x1fe45e807f0b15 0x1e9a2d4c6190b15 0xc8c3f946fd8646) (w 0x5f40a847078f4e 0x1c7617d82d882a3 0x126a392c3bb092d 0x46c16c4727873e))) (q (q (w 0x1e9a398c2f90e53 0x4641a7817705ba 0xf6c3a6849b0ff2 0x137c0c183ef0776) (w 0x1c9421087fb100a 0x16ca0a0c14102a2 0x162a0a8c5af0882 0x1cde37f872584ba)) (q (w 0x20243a6855711da 0x5c43d3473987d2 0x1cf6096821c8e77 0xfe41e587350e99) (w 0xf0c5278721125a 0x1ff41c5880d0e43 0xd1c40383c3147a 0x1c9239ac0951006)))) (q (q (q (w 0x1bfc40787258aae 0x20243a688ed044a 0x111c1f383e90162 0xd1c04a88070b62) (w 0x2c639a87f91006 0x202452486f5149d 0x1cfe1f38225900e 0x1cfc40783e70771)) (q (w 0x2c43fe84970706 0x1fe427080951006 0x1ce440740b18e6a 0x1fe405885c307ce) (w 0x200c1a388070e6a 0xe2c39040b1812a 0x20343fc8a3d0ffa 0x2544038803068e))) (q (q (w 0xee41f387388773 0x2c42d685c3101e 0x2544018347100e 0x195439e86068163) (w 0x8d41db868b12c6 0x124c01e83510696 0xf1c29f8545091a 0x24b437a84050796)) (q (w 0x1fdc4008a4f11ca 0x20221dcc38b0f8e 0x201c47686ff0e4a 0x1c96126857e8e43) (w 0x203a39ac5e50bd2 0xfa43a687350e42 0x494145472187ce 0xd4401d8611023e))))))))) (q (q (q (q (q (q (q (q (w 0xf2c1e384930dba 0xee4496840503c2 0x1f1c3fb8a4f11ca 0x201c2cb87f90716) (w 0x137c3fd84310a06 0x105c22087fd0e42 0xd1c05884030836 0x2c604a81411006)) (q (w 0x132420b8a3d0ff9 0x126208fc7f9099a 0xbbc50f898b02ee 0x106c20b8a1e8517) (w 0x1c8414584de8e43 0x50404a80b1023e 0x162a058c803068e 0x185208fc3e9117a))) (q (q (w 0x265419741418616 0xd2c341428b917a 0x1864197468386a2 0x105c177472185f6) (w 0xfe433683ca8e73 0x1ccc4d3858a8cdb 0x1b940d685e3117a 0x69c35c84df0bb2)) (q (w 0x25cc39b45e389be 0x178c3d380690796 0xfb43a688090aae 0x14fa2f1c38b07de) (w 0x178c05846b989c2 0x2c41728095100e 0x178e270896c85cb 0xf2a36fc6130dbd)))) (q (q (q (w 0x16a419746e594d6 0x1cce30986ae8b53 0x3400780090ccd 0xc2416689c08e6f) (w 0x5c03280d9060a 0x19d40b8816f065e 0x22447288ed0c36 0x60c45e88ce860b)) (q (w 0x17ac40482f309be 0x203c1f783c107da 0x1962172c0b105ca 0xaac05382950a56) (w 0x23b438f84530bae 0x2732184c8e5042a 0x1754184473d8636 0x17ac2da82f305b2))) (q (q (w 0x155c2ad880f0bca 0x24ec37f858b0b1a 0x1cf43fa8a5d11da 0x201c2cb8801117a) (w 0x10843fd8119012a 0x125c24d88090806 0xfbc1dd83c107da 0x203405882e50ffa)) (q (w 0x22604488ce812b 0x222172c3690ccd 0x60c0d681a7132a 0x1cfe20184988613) (w 0x18b422987418232 0x85418487a701a6 0xc260c188e50c36 0x1ff2316c8e90c59))))) (q (q (q (q (w 0x108426646698cd2 0x19a41dd83db092e 0x2560be80b1012a 0x114a058c349078d) (w 0x11cc069848f12f2 0x29bc3d34669880e 0x1d2e18d87f48e87 0x1ada380c5550e01)) (q (w 0x47433447878362 0x6b40da87a70ed2 0xbe43a589cc8cd3 0x22f4362808b065e) (w 0x60c3348507091e 0x202420387870f12 0x18b2334c0951016 0x6d43d38769023a))) (q (q (w 0x6b60c183ff035a 0x36406f80650d3d 0x1c1a316ca5502e2 0xb64249862d04f6) (w 0x19d431888f7126a 0x1fd445e82f9065e 0xfa43a685070e7a 0x19a425581ad0786)) (q (w 0x137c0c187870f12 0x101c29c88090f8e 0x582255c0951016 0x4742f48789088a) (w 0x2032316c1190622 0x11042f444ab8956 0x1b1637384de8cd3 0x12b418689310bc1)))) (q (q (q (w 0x32c53744ad8b6e 0x1e9a39ec45f0dcf 0x5e622f873d02f2 0x233a39ec16f0f4d) (w 0x5e422085e905e6 0x141c45e84ad101e 0xfa426f81831012 0x5e43c3878882f3)) (q (w 0x200c1a384df0d8a 0x1fec04a880b101a 0x9142c041798956 0x141e2a584ab8aa6) (w 0x1d2e11182cf1519 0x22f23d2c3631209 0x12b60c184ad0da6 0x2242aa89bf101d))) (q (q (w 0x6b41f4811f095a 0x60c40487870f12 0x25440588ed0dfe 0x12b60658462835b) (w 0xfa435e87a51009 0x200c0d687fb0d8a 0x23b437f84e71012 0x2540bc880d09be)) (q (w 0xcbc4fc811e82f3 0x22f447686750dfe 0xec249411f87d2 0x184c37741ad8796) (w 0x167c2f185d68f4b 0x1f262b681588bc7 0x1e24034811d0c71 0x60c0d581b10f4e)))))) (q (q (q (q (q (w 0xfe43a683e70ff2 0x1b7e36f84e48c73 0x5e426f86390d6d 0x4641824179901a) (w 0x1f1c3fb88010932 0xc3404446398e9a 0x19436f47e18306 0x5c42cf80df01b2)) (q (w 0x163c08c85d102de 0x241c4d3849b0d7a 0x19ec29c83a30c62 0x1554197857f0cea) (w 0x17a42f282f3049a 0x100c22087e1101e 0xffc3d387890c72 0x6ac0d888bd0e9a))) (q (q (w 0x1fdc2398769036a 0x202c40183470f8e 0x163e0c18809012a 0x117c25480b30ccd) (w 0x125c24c80550c73 0xd1c3f2c4150dbf 0xc143c447e99006 0x20040d581b10f4e)) (q (w 0x1d340c187c70fee 0x1da408f8308860b 0x202424c8119060a 0xf6208fc3e90306) (w 0x4641a4817100c6 0x18c44aa849b089e 0xcbc2bf86750746 0x17a42f282f3049a)))) (q (q (q (w 0x22f43d387e1101e 0x1e241f481830356 0x202408f84030f0e 0x1b1408f84410d6e) (w 0x137c3f487fb0b1e 0x1ff44068803068e 0x6ac35b411f82f2 0x23a408387a7060b)) (q (w 0x19b2184c1190306 0x6ac3d388e5125e 0x126c1c186b70ff2 0x137c1f387f90612) (w 0x203408f83f90e9a 0x137a08fc1790ffa 0x1ff426587a7060a 0xc263f284cc82f3))) (q (q (w 0x11744f580ef0ccd 0xf4435b81ab1316 0x125c24c80550612 0x262a184c4df02f2) (w 0x137c1848415060a 0x200c1a3811f02f2 0x158c47c411f901a 0x4f433341798aca)) (q (w 0x1a541ab4305827e 0x46424d43098c26 0x13361c1849688bb 0x8aa283c3a30a0d) (w 0x100c22f42e785ce 0x19b617d88ce8b1f 0x1afe2da85b70d7d 0x16aa362c2a50bd5))))) (q (q (q (q (w 0x297c24647e1854a 0x1c4433f85e28fd3 0x28ca2f1c44d0c52 0x1f842f547ed8716) (w 0x8c39247e18bca 0xd1c2e186a10bd2 0x202c35387259006 0xd4401e86d4918f)) (q (w 0xee42a288bf0796 0x1bcc3e388010716 0xee6472892f14ba 0xee440384eb0e5d) (w 0x128434586dd03c2 0x24ac2eb84d70a52 0x1fec31488e50cfe 0x202c40687f71002))) (q (q (w 0xd62397c5030ff2 0x14a400d86430d22 0x24bc2eb88bf0796 0x128431488e50cfe) (w 0xecc40487f71002 0x1124406844d0a06 0x1042469c7fd0716 0x1a5435783590676)) (q (w 0x6c01d80ad0c26 0x24d445f848d0922 0x135c35986cd12e6 0x1f1c3fb838b11a6) (w 0x140c3fe88c71012 0x1046224880d089a 0x152c48283a105c9 0x8c01a84eb084a)))) (q (q (q (w 0x11343978411100e 0x2024405880d1006 0x1fe43fe88c70766 0x135c1e086a085cb) (w 0x116a208c8e51256 0x12341a486b38806 0xb942da84108e5f 0xcba172c7fd118e)) (q (w 0x165412983f114d2 0x15e42f582f30823 0x234e2f8808b118f 0x1a2c0f0834d089d) (w 0x16b40e686450806 0x86427082cb0c1e 0x15543fa85430a7e 0x200425186a11452))) (q (q (w 0x135c40587c70fee 0x234c1a384310b86 0x24ac2eb85210416 0x23944a7867f0de6) (w 0x201c1c5862914ba 0x202c3fe87f91006 0xc54115854c869b 0x17ac3c485a714fe)) (q (w 0x28ca469c4a70d42 0x7440248dd8706 0x203427084eb0b4e 0x237200ec0350046) (w 0x5642a583a111a6 0x8c01a8403003a 0x1ff43fc880d069a 0x1a0a00ec7fb1016))))))) (q (q (q (q (q (q (w 0x100c16c844f025a 0x13840a885ad04e6 0x150c29f83470436 0x15542bc87f505e6) (w 0x10f43508a290bd2 0x1fdc40088030946 0xd361c585b50f8e 0x1a0e29f82350ad5)) (q (w 0xd3426b48df8a8a 0x18744a786f31256 0x17c43148a5d11ca 0x278c403434d901e) (w 0x1fec00e85b5069a 0x202c40787fd0ff2 0xd362aa86b8803b 0x170c20b86a10b5a))) (q (q (w 0x135c40188c7068e 0x1bcc49585d70a42 0x2974472808b0cfe 0x1ae61c585f10c52) (w 0x19f43a6892b11f5 0x1cda208c41107e2 0x14cc20847379006 0x171417983150e6e)) (q (w 0x1e242bc86a10bd6 0x31c35b4411894e 0xd1c2e18417088e 0x200c25387890822) (w 0x24d439783c68823 0x111e26b86cd12e6 0x152a35bc6b91015 0x1a8446985a70742)))) (q (q (q (w 0x234e2d389e28d73 0x1ae446988dd0a95 0xd42018417068e 0x200c35b88070046) (w 0x11c235bc80b101a 0x15e41a384170822 0x104640186a113c6 0xd4403838b088d)) (q (w 0x10441478347082e 0xb9400e86b70b6a 0x1ff43fc880d1006 0x17aa00ec80b101e) (w 0x1afc2f1428f94fe 0x104052861285cb 0x10461c585430926 0x29c19981ad0c25))) (q (q (w 0x155420884e50b4a 0x1a2c34686dd05ca 0xd2c1a884a30942 0x113c22984d7069e) (w 0x25dc379892f1256 0x2974472894f0e22 0x1f1c3fb88010c52 0x6b63fd84070ff2)) (q (w 0xd4425184110d19 0x113c229848d0696 0x29744a789770de6 0x201c218838b0c52) (w 0x15542bc856d068e 0x1f1c3fb88011006 0xb3c540845285cb 0x1f842228629129e))))) (q (q (q (q (w 0x101c17285970d42 0x1a9c3ff87f9101a 0x20343ff87fb035a 0xb9600d8358835b) (w 0xb6a223c3cb117e 0x7343fa82f30462 0x16d42dd8a290bd2 0x167a238c7c71002)) (q (w 0x12242728471090a 0x1a4436e84470716 0x14ac29486430d16 0x20042c3858b0a46) (w 0x187425084a30fee 0x24bc31487110be2 0x11c647686ff11ca 0x1a843f084450e95))) (q (q (w 0x165c23885550bc7 0x145a35bc449101a 0x16642eb85210162 0x2014538862d0926) (w 0x15e429f834709c6 0x139c1c588030aaa 0x178a058c5970a72 0x201a316c80d0b2e)) (q (w 0x24bc316856d0162 0x239433f89770de6 0x2024406862914ba 0x6b43fc87ff0d6e) (w 0x6b6105852c8163 0x138c2cc862d8bae 0x1a9a2ccc6290cfe 0x2c640787ff0162)))) (q (q (q (w 0x201c1c584e30a7d 0x7235bc5550ada 0x763fe87ff0162 0xb92058c5e31019) (w 0x14fc1e583c709c6 0x20242b688070716 0x24bc058855508e2 0x165c52e88e50de6)) (q (w 0x128c3218691101a 0x11e44d587f71002 0x11c6406847508da 0x178e00d86130d29) (w 0xf2c223840d0082 0x1fb42a18491117e 0x297437989770716 0x178a3a5c8e5125e))) (q (q (w 0xf2c223840d0076 0x178e2468491117e 0x5d2469c0eb08bd 0x1e9c03683cd003e) (w 0x1034245833311a6 0x1b74272859f0806 0x1d2c2f183850d16 0x20042c385d10a46)) (q (w 0x11b423c87c70fee 0x243423e876908ea 0x25dc31487110be2 0x1bfc472892f14ba) (w 0x18c0c0448b91da 0xd2424783cd0232 0x3ac46984630806 0x1fe426d81930f4e)))))) (q (q (q (q (q (w 0x29744bb847d0ed2 0x178e472892b125e 0x178a3a5c3110bd5 0x26ac3fe87f908e2) (w 0x5a43d34471901a 0x12441e584db11a6 0x25dc497892b0806 0xe2c52e88e50fda)) (q (w 0x1da4011880702d3 0xe0c24647ed88fa 0xd427584030a96 0x26ac2f187fc91bb) (w 0x14142c345e3901a 0x1bfc29f8447117e 0x239447686f3125e 0x201c1c5844794ba))) (q (q (w 0x11b423c85550046 0x1c9435c803491c3 0xb2c0e646b99016 0xe2c223855b0e4b) (w 0x1cdc0ff86b9100e 0x1a842f585c5062a 0x11b43e3880911c2 0x1a4425387891016)) (q (w 0x2004251868b0c86 0x111e23c84750fee 0x171e2e184170b8d 0x231c11182130229) (w 0xc5435085c50e6e 0x129c3c485790bd6 0x111c2e3834705c6 0x202c2f184a70f12)))) (q (q (q (w 0x26ac23e876908e2 0x20343ff8803003a 0x7640787fd0ff2 0x9ae136826b0e6d) (w 0xb92171ca410925 0x190c1e583c70d22 0x25742ee444788f2 0x178e2db8a8688e3)) (q (w 0x1a862aa80231016 0x1ae629582090b19 0x1a2c35c82990399 0x17742f085650ac6) (w 0x25744d3847908ea 0x16dc52e8a4f0d4e 0x7a415e81cc918f 0x15941a982018402))) (q (q (w 0x161c2c688f50a16 0x192c36e8523066e 0x2374321868b100a 0x269c23c8475070a) (w 0x1a9c51a8a0712ee 0x1a843148a5d149e 0x231c40580350806 0x1fdc3e384a51012)) (q (w 0xaf640688071002 0x1c9246ec4a5118d 0x14ac29482570d16 0x293c4d385870b16) (w 0x72392c4a10946 0x237424184d30786 0x20043fb87c7101a 0x6bc45e872291d3))))) (q (q (q (q (w 0x129c23e87890ed2 0x23c60c184db09ba 0x13941af86b30b3d 0x163429185d1100a) (w 0x1be436e88bb0476 0x1fdc40086870d16 0x1cbc45f48bb86e2 0x26ac23a88bb070a)) (q (w 0x10144978169101a 0x1f1c46e86290e22 0x23c447488010fee 0x1da4472892b11da) (w 0x1a9c4d5848b08fa 0x122e4068a4f134e 0x165c3f085550e49 0x24ac47888e90686))) (q (q (w 0x203c24588ed11ca 0x1fdc3e3880d11ba 0x2dc216448b9002 0xd7c392c46308b6) (w 0xd0c0ac84ef0e5f 0x203c00e856d0682 0x2a5a45dc9ab09a6 0x22ec2db85e10326)) (q (w 0x203452e895d0b2e 0x178411e85669177 0x22ec26d48dd8bba 0x22ee40388090786) (w 0x159a474c18309b5 0x14c428b48fb8df2 0x22ea48ac35f1203 0x11f43b488e902d2)))) (q (q (q (w 0x24ac24584831356 0x24ac26b880d11ca 0x234c54548bb91ca 0x246e07881f891d3) (w 0x1adc403838b088d 0x128c3fb88010ada 0x11b4252880f0942 0x1e9c03486a4923f)) (q (w 0x6bc0d187f50e9a 0x129440780b1051e 0x1da44d584a70f12 0x1bcc48f880d08fa) (w 0x239452e861b125e 0x202445d880d0b2e 0x285400e40b18916 0x139c40289150d4b))) (q (q (w 0x134c1e1856d0d6e 0x24ac40785970906 0xd0c3f046b791ca 0x134c0c1801d123f) (w 0x1adc1e184dd101e 0x239449585970906 0x15b420888068d6f 0x10463e387f70aaa)) (q (w 0x1a34208891f0d49 0x114c22783510696 0x1bcc35b87fb080e 0x297410a84051256) (w 0xf0c3fb880111ca 0x128c2cb848309a6 0x22ec252880f0942 0x2c6058848b1012)))))))) (q (q (q (q (q (q (w 0x13ac208c35f0a2d 0x161c2908523100a 0x293c0b489a7100e 0x1da42aa87ed0917) (w 0xc443d346a588fa 0x169c075848f0bce 0xd2422d84630806 0x203c27084eb11ea)) (q (w 0x5a44038a5d12ee 0x201c00e834102b2 0x23b40b4892b11e2 0x120c26983c311ca) (w 0x2024352847d0ed2 0x2034058880b1356 0x142c100858c8623 0x201447a852306a6))) (q (q (w 0x18a450387c71002 0x8064048a4f134e 0xcdc10084eb02b1 0x190c345864b0dba) (w 0x122c2aa85650ac6 0x5a440382bd0682 0x120c1e187f71002 0x202c4d5847508f2)) (q (w 0x203423e87690162 0x2452100c3111012 0xfc453442bd89d6 0x200c01a8417068e) (w 0x122e1bf85948623 0x1e9c352c0eb08c5 0xc441bd86b78326 0xc2e18581cc8623)))) (q (q (q (w 0x2394495831109b5 0x1da40b488071016 0x2c44d5820108fa 0xb941e34169901a) (w 0xda448842018796 0x5a60b486a685cb 0xf3a188c4eb1189 0xf3e1a88455002e)) (q (w 0x201a37ec1930df9 0xd7c1c587ed91b2 0x14842918805088e 0x293c49789a70b0e) (w 0x1a4423688e111ca 0x1fdc40084790c86 0x22ee2aa84a10946 0x121c05488d30e85))) (q (q (w 0x3ac0c047438806 0x46409287a70346 0xf430987430926 0xf1c1e5835300c6) (w 0x1bcc4978543088e 0xe2c52e88e512ee 0x22ec404856d100e 0x129440787c70aaa)) (q (w 0x135423684a70f12 0x1fdc40084790d1a 0x11f43b484a10946 0x1d0e275854a8347) (w 0xb6c16b812d0505 0xb2c16181cd0462 0x17c4045861d065e 0xc4c3fa873703fe))))) (q (q (q (q (w 0x17ac14782f3062a 0x129c3c487c70346 0x26ac26a84a5101e 0x196c34580b11016) (w 0x20044068479067e 0x5a425084a30fee 0x68e14e85be825b 0x16fe2e184170b59)) (q (w 0x4520d1c1a30bad 0xb3c3b481af0066 0x68400e874d0446 0x1374269880d0306) (w 0x120c1e188e51256 0x5a425284a70f12 0x121445f401d825a 0xee43f64223889e))) (q (q (w 0x1b74405880503c2 0xd3c3fb88010d16 0xcfc38c81a30a42 0x24bc11183490696) (w 0x18a4472894f0cfe 0x129425187f71002 0x4b400e87fb0942 0x7640680b102d2)) (q (w 0x15542b68543100d 0x4b607884628163 0x28f20b4c5c50b5d 0xf0c111c56d0af2) (w 0x5415681e88773 0xde41e6850d040a 0x2004326833f0a4e 0xc2a00aca070fee)))) (q (q (q (w 0x82c29382990d16 0x104c2db85d70bbe 0x203c25980150d5a 0x1fdc40085550772) (w 0x257433f87fd0f8e 0x100c472892f14ba 0x113c22a80a9086a 0x8161a78629129e)) (q (w 0xff2156c3b5078d 0xd0c1a2859504d6 0xa942eb85210fc2 0x20342f585e50b6a) (w 0xfc00b861284d7 0x2a4152c3cd078e 0xd3c4d58455089e 0x1a343fb87c70ff6))) (q (q (w 0x203c2db85d70a4e 0x1ab4209859704d6 0x2a410282ad002a 0x24bc2278455086a) (w 0x18a4472894f0cfe 0xf0c3fb8801069e 0x1fec00e84d3101a 0x6b40d140159356)) (q (w 0x190c34586eb0e36 0x145a0d6c6290cfe 0xd1c22785310692 0x104a102c431086a) (w 0xc2e22784550152 0xdc41a3841b0771 0x1fdc4008803035a 0x202c2bc85d90b06)))))) (q (q (q (q (q (w 0x36c06c870686f3 0x14fc1c7861101b7 0x145c29684e10dda 0x14c400f83490416) (w 0xd1c229844f0bae 0x10c419d8435087a 0x1f1c3fb880306f2 0x19fc4a788050b06)) (q (w 0x155452e86f30c52 0xcee2b688070af2 0x113c22a840b0549 0x1b1c36486870696) (w 0x139c10283798976 0x2004401833b0b2e 0x20143fe87c70fee 0x17644978629129e))) (q (q (w 0x13740cc85790ada 0x68a102c8e51256 0x191428b87170a42 0x68e270880503c2) (w 0xcee20587a50b31 0x5ac3d381350301 0xcec22980cb02d7 0xd24031803d0346)) (q (w 0xf2c1e780b10a7e 0xce419e83b5055a 0x201c0cc8789040a 0x1f1c3fb85d90ada) (w 0x19fc4a785830ffa 0x24bc52e86f30c52 0x24ac26e81830aaa 0xa9435740b191ca)))) (q (q (q (w 0x113c22a80a90826 0x201c266853e840b 0x19fc2018a4509d6 0x1ff452e86f30c52) (w 0x236219dc3491016 0x14fa011c0230a62 0x184c0118807071e 0x78419d845301b6)) (q (w 0xd44345868d0dba 0x202c10283490696 0x20143e387f71002 0x29743798629129e) (w 0x8e2aa88e5125e 0x8c2db832b0bbd 0x2c440784b3095e 0x1fec00e880d09ba))) (q (q (w 0x29744ae80151356 0x8e2aa88e51256 0x18b2058c34b0409 0x5aa102c6290cfe) (w 0x5ae065818300c6 0x201c1c780db0c25 0x5ac1e583830e86 0x8142ed833b08a6)) (q (w 0xc2c3c4835109ba 0x1b7435584b703c2 0x1a344b181ad0dd6 0x160c40086430d16) (w 0x1ff4405892b100a 0x253c472892f0162 0x36e3fb87c70c52 0x5ac0d1833b08a5))))) (q (q (q (q (w 0x1e2426e83cb0692 0x12d41db83b5055a 0x20143fe80db0966 0x24bc314867f129e) (w 0x81206dc8e51256 0xf320d1c6430dd6 0xd2c26e845502d6 0x12cc2db87890346)) (q (w 0x165c135880f096e 0xf0c3fb880101b6 0x743fe84d3101a 0x542c189ab0ff6) (w 0x24bc314867f129e 0x36e01188e51256 0xc4c28e820d0e6d 0xd242908595062a))) (q (q (w 0x203c22785d70bd6 0x12bc21a843d0f12 0x19fc01180db0962 0x1fec4068629129e) (w 0x5600a88051356 0x1ab401a8371067d 0x2004227830b0806 0x8aa011c80b0fee)) (q (w 0x13842a68241063e 0x126c20183a90b3e 0x64c3d381350932 0x177a06dc59509ba) (w 0x7342b2858b046e 0x1b7427285a1052a 0x1ae42eb85290d16 0x18a433f87110b6e)))) (q (q (q (w 0x293c4d38a5d12ba 0x161c2ed85d6835b 0x8c1a488d8840b 0x200429c81ad1016) (w 0x18a44a787c70fee 0xcb42c54023900a 0x201c19dc5570617 0x202452789a70046)) (q (w 0x12bc10285210a46 0x269c314867f0966 0x239449584dd149e 0xedc18540239012) (w 0x20040cc8379040b 0x18a44a787c70fee 0x137452789a7125e 0x12ea19ec8e51256))) (q (q (w 0x8141a5c6870d8e 0x1fdc40082058332 0x1f1c3fb833d0162 0x269c4978629129e) (w 0x239449584dd149e 0x26ac00a80231012 0x8e00e880d0ff6 0x7dc3d383050935)) (q (w 0xe0c28e89cd0b9e 0xd240b585210796 0x113c229844d0bae 0x12c421a843d0f12) (w 0x24bc49584dd0046 0x18a4472894f0cfe 0x20343fd89ab002a 0xac01d0ffa)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,64683951392834396697108559),(14,6420043451735850311759),(26,1094503916161794222),(39,6420237140058287759494),(63,6420115526373593677918),(64,113810124980367),(66,1342130966025822218),(68,72541969292404122800586784),(69,3547457),(74,133605763907758),(75,13208413754460270772294),(96,2028448950009426134912252296470546),(109,2268356820169102055152012719889925063026639270416678109272),(118,932356186828890247),(131,86441664446133808216096785),(143,1013422079767593088),(150,118210789040281),(160,123617277192007761833295906),(164,981886983952629915),(165,125359426797775),(168,133605831123122),(172,8707921672962785788108),(180,1139544311555596466),(188,20771479616325677961960456857401491490),(190,1425537),(209,1427412408647627436601486015044367196388655170),(214,95792390635011334503827115690672437675310494677221410),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,194621209362531),(244,1324087979945549830),(245,1324114368224616454),(247,52594102900876092815622158),(248,1035946125889749192),(249,1044962120432017583),(252,819750800968704134),(253,1035927981128999046),(254,1035927981531652230),(256,827042477460491792596377092168),(258,4103511361706824273104601818434696654237483041),(259,7302553858654636807934968194465862),(266,3514711),(270,1342104577746755594),(271,13872496542763753201752),(273,9335137999114055860430),(274,594281947437473454887581499466),(276,8412526043962317013138),(277,837765199746654346),(278,1053944579064430763),(279,1053944578930204810),(287,13023977845517972111420),(295,3547447),(309,62478847850756595401724147315518734424),(314,16616688732438838669006218255830958086),(316,132506453811412),(320,11289668611578937106450),(321,11289920813158069854226),(322,783713206782402593),(323,64986182951343388093063201),(325,792357793889448675939667812384),(327,76473265796096880548749403),(328,837769598330101906),(338,8296332500252447499213750187253778),(342,12322848430735546228806),(350,8966203116541158547657),(360,4427461800660425834520),(366,2914900833214291722257),(369,503678057627796674783938580335646133010491),(370,127008022667399),(371,6973652980766849851530),(373,139104530301141),(375,127008023134415),(386,986383986577334406),(388,2068998919981883390543564107759622),(389,1657395039200706593),(392,76171292811814382176207058),(409,2028466290842674116885172300431366),(411,194621209395299),(413,13577380167729594327073),(415,14794739153262386675778),(421,2515266406971510306941989988876316),(422,1630433372470599754),(426,12027664488512367419398),(427,12027736546106405347334),(428,12027736550504451858438),(437,129207314825421),(439,130307430449352),(454,38689205292378633242099729),(457,12175256455500821782538),(458,12175328513094859710474),(459,12175328519691929477130),(495,12507342888122402275394),(514,3514715),(519,12470404365078758055954),(520,1044962122311327945),(521,12470512453668838203410),(543,133605361377482),(547,30510196013218932541518679518746428048149737717826),(558,14698496027),(564,122408203798455938494070850),(568,15385161086953331720284),(581,132506990485680),(596,14430126215),(597,76171182140359338062610634),(598,14430027799),(620,12322888965331752706122),(626,194620672491619),(627,16242262243),(628,123159664779359),(630,15705358563),(631,16242229475),(632,130307832815788),(639,120410953392330),(643,76171182131347190535807180),(650,133056142303399),(663,13282196226605859799080),(666,8892393619499202773160),(667,131957033337000),(691,13429734148749316948012),(692,2515288693821595292415957181939756),(693,13429788193594314162220),(703,1080994218401956012),(704,1135039063399170220),(708,38690238436166247409057886),(711,14429634643),(724,4722875449005192904736),(725,134706416484532),(735,1139544311555875029),(736,13724936103172250435636),(739,9335146994218279608473),(741,138554908754100),(742,138554908508340),(743,193520556769311),(753,38690238458685345057456220),(758,10551929453568162258970),(760,28992077918),(771,14351864145614343323654),(772,8486466158039661658246),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,3449143),(780,3023169),(781,3514655),(782,3547451),(783,118211795427475),(787,3481873),(788,28186771550),(790,7627077366491404415415201427030088),(791,3547421),(792,3383583),(796,968389380283785354),(797,10551947470165694996502),(798,14499591230488700059682),(799,14647165183078376472610),(800,14794739135668052885538),(801,14499591248083033849922),(802,3187043),(803,120406859243667),(804,3186983),(808,3219755),(812,282280554095039643588122443794),(815,3350835),(816,576514084926357535),(817,10589007612394208985120),(818,783713203090890769),(819,95667310641286),(820,139102516830396),(821,4722789854223926706202),(822,4722929484504072847392),(824,76170222540319003232927839),(825,711649014735487006),(831,3449209),(832,3187015),(833,7383693401798483610300883088785451),(834,3219787),(835,14647165200672710262850),(836,3252579),(837,14942313105852063088706),(838,15052993570294320398402),(839,3318087),(841,1035908187906162790),(843,1080944184179867760),(844,3187019),(845,702641815480746012),(847,262466865186225991416331452422),(848,4807512968336621043403290703544412),(850,118210788843673),(851,576514084926357592),(853,3187027),(856,576514084926357536),(857,14430027859),(858,8929287106547042967691),(859,7932991760089106620449),(862,13577587343758350753895),(863,1062945177692184691),(864,38689205292383033905905686),(865,563003285842886688),(866,139104664518837),(869,80273610948728),(873,1013405584475693177),(874,2028466291749516060052333485178886),(876,1053922586415644778),(877,8265105217605308203040),(879,120410953367726),(880,38689795678274733222936646),(881,38689205292352794718846998),(882,576512434652135438),(883,5571493222691782254618),(888,3023211),(889,3416427),(890,3481963),(894,100616991678497),(896,71633577741663380926431324),(897,104575551798932479471476767),(898,65894353303314524758671559),(900,3023201),(902,3121523),(903,3416435),(904,3449203),(910,1414199006430904346),(912,13614273655873389068320),(913,124523824041332733221666848),(914,1089990971021230278),(915,120410281820299),(916,11584825526706189361181),(918,2515288693821595292415957181939761),(919,8929264583050543136969),(920,1414162721943052317),(921,12507189738243388162054),(922,1139544862251368652),(923,98967724851368),(924,1094501717474189519),(925,86444616281004057234194446),(926,86444616281004057234194454),(927,14698102867),(928,14697521179),(929,1094504467595583690),(933,9335115446472711331867),(947,684627416971264024),(963,1013405584475791481),(996,76473450479738995181469900),(998,819735405792378934),(1000,837749804301860922),(1001,927821796849270862),(1002,963850593868234838),(1003,981864992377716826),(1005,8264852994036614611039),(1006,125903880405126),(1008,139104463192276),(1010,120410953392302),(1012,287236849347507371761057022026),(1016,1134987379708313724),(1061,117661569892447),(1073,123159664902239),(1075,125908443971679),(1079,117658348355679),(1090,125909115060319),(1118,95667176218673),(1119,1504255607157899334),(1120,196819561537571),(1121,113813011112078),(1123,174245343505410955010493869580089580601378),(1124,3383655),(1125,2629919),(1126,1035951067181686880),(1127,576512433376854048),(1128,1080987066072694873),(1129,118211594150041),(1130,86446239720618523519361046),(1131,8264979067335235330075),(1132,1094503917638443206),(1133,13909421545661928243232),(1134,7708216908426472954105779570049100),(1135,901329760961728956335557017674),(1137,13023824671998182866958),(1138,28723642462),(1139,23287824478),(1140,7933045803284635066401),(1141,4722789838828884639758),(1142,27717009502),(1143,38690090862213657397018712),(1145,576514084926324768),(1146,594280738511653838059383537734),(1147,3383611),(1148,2028448957264014187371642338213922),(1149,14610325769466728251436),(1150,3481959),(1151,1914086473058533414),(1152,1085494518957547718),(1153,129207314825423),(1154,8855477612254001168582),(1155,3383667),(1156,4722911480553876996144),(1157,125358554341521),(1158,3547423),(1159,1080949679992578107),(1160,118210788794503),(1161,86441664500191847218667534),(1162,1085494518957662409),(1163,123159933337695),(1164,123154966257695),(1165,64986183027920525952475270),(1166,13577380165530570924080),(1168,14430052502),(1170,1139543212648317130),(1171,70126220951341723301773511),(1172,968387732895285383),(1173,3514721),(1174,3481935),(1175,3514703),(1177,119861130018911),(1178,3383643),(1179,8560329705974331457736),(1180,2842939),(1181,3416379),(1182,2580767),(1184,1008886590141939808),(1185,120410416455834),(1188,1135024764445753439),(1189,12728703817006916894786),(1190,2072805),(1191,3449175),(1192,2810143),(1193,232759326963731751916523438102),(1194,3383639),(1195,14362787926),(1196,1008923976489705526),(1197,2892119),(1198,3416445),(1199,15033172023),(1200,15033876576),(1201,14315123807345938333762),(1202,1035951070201561183),(1203,7933050325029493072014),(1205,120410952876179),(1207,1094504467595583658),(1208,12987084341976316436512),(1211,3416411),(1213,10604257310),(1214,14362353750),(1215,2744607),(1217,16107962497),(1218,1835137),(1219,1085494517078286505),(1220,1040455772629418119),(1221,117659422408799),(1222,113261375897695),(1223,120410617798795),(1224,138548934582331),(1225,1035930179346415677),(1227,119857371611231),(1228,13208413754460270542886),(1229,113260301844575),(1230,8633787858466026315806),(1231,8929278060856559296542),(1232,8634085096041432768608),(1233,73148646171804746002489439),(1235,3481969),(1237,117659421909081),(1238,9298167939323382202461),(1239,129206173802669),(1240,138554573168812),(1241,131956429463696),(1242,3383659),(1243,128657491845258),(1244,3039601),(1245,8412701704141611303112),(1248,2028404384168011861222355525255174),(1249,1134993975368638494),(1250,15704342583),(1251,13651153631026661179442),(1252,67707926288481080732336224),(1253,1245239),(1255,1085492868750631116),(1256,114852675792889122835365948),(1258,316950433268979296791528095770),(1259,1058466322848465038),(1260,72846488503903778604712080),(1261,1139543212648317098),(1262,123159128031327),(1263,1058469071358771295),(1264,916185046192427001450292985930),(1265,139104597450987),(1266,1008893188150911000),(1267,1008906382693097526),(1268,111830102944390724457275474),(1270,123156980547679),(1271,1053965468711075935),(1272,16980476085),(1273,11585073225236054728730),(1274,1103514963975757970),(1277,1950091627960090666),(1279,2028463814962558657141726528421898),(1280,114852675792884724251983932),(1281,1094495120404332698),(1282,13577380167729594327088),(1283,3449191),(1284,1040449725315760270),(1285,118211594215559),(1286,118211594117267),(1287,1080963428250878096),(1288,851282596235452572),(1289,968389382498336903),(1291,118211594543307),(1293,4722789854223926640666),(1294,132504909889632),(1297,133605361377430),(1298,133605361361050),(1302,2842911),(1303,309513421755047010233657466894),(1304,4722803383716721393696),(1306,563003285842837578),(1307,15503794342),(1308,1099011915513651410),(1309,1292566082363932698),(1310,1053962723422486732),(1311,1080987619922919581),(1312,7505387856700126030729720984199195),(1313,2596457946921700691196017059119164),(1316,13356005721448725102666),(1319,28455207006),(1322,86441664356061815668711446),(1323,564565645462391544464620978314),(1324,1040449725517127830),(1326,27918336094),(1328,1139539913509298381),(1329,64987511220504433540210777),(1330,13577380161132188983369),(1331,7895990160258105065564),(1334,4722789853673566847002),(1335,4722789838828884672534),(1336,11677933598),(1337,95667981393953),(1341,38689094625413994817773590),(1346,25569525854),(1354,1491118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16842cf80af081d 0x108415e80348047 0x12641d486388163 0xe742a5416b892e) (w 0x282c28e41f78ade 0xea409b866706d2 0x1f8215ec4970932 0x26ea19ec56d0fca)) (q (w 0x200c06d82bd0ade 0x108c09c866681b7 0xda415ec4970936 0xe0c06d84e70a2e) (w 0xdc42908375078e 0x165c2db81a30bae 0x19fc38887f71002 0x2394495892f0c52))) (q (q (w 0x18e206dc5030b06 0x28f424b8499073e 0x36c40584210162 0x1ff400a880d0786) (w 0x1e2425784b3003a 0xfc1cb40b1896e 0x138c06dc3cd078e 0x1a7435580230a0a)) (q (w 0x175c293868712c6 0x1c443fb88010b6e 0x239449786290cfe 0x1b7a0d1c4af0966) (w 0x68c40243518842 0x202c224880d0162 0x743fe801506a2 0x87c19d81ac8163)))) (q (q (q (w 0x16dc26e80b11012 0x12cc25783511016 0x20343e387f71002 0x19fc00a801d0ffa) (w 0x269c472892b0c52 0x66426e40b1949e 0x14fc2dc83870696 0x245440284e30b3e)) (q (w 0x100c20a834706e2 0x15e440384e7147a 0x200c13585550ada 0x20341e187f71002) (w 0x19fc388801509a6 0x24ac52e86f30c52 0x1ff4058880f11ca 0x8120d1c597003a))) (q (q (w 0x1fdc40085d70a52 0x293c4d386290cfe 0x6b6472892b09ba 0x734291868f0401) (w 0x6641a583b504ae 0x161c2c5852b0a52 0x6b42dd86bf0aaa 0x24bc3e387f71002)) (q (w 0x24ac26e8a4f134e 0x155418541ad91ca 0x13740d684310fc2 0x20342cb81a31012) (w 0x239449580150892 0x2c44078a4f134e 0xd4440540b1803a 0x3bc14241a38ffa))))) (q (q (q (q (w 0x68a0d6c28701ee 0x2c600e80150162 0xd1c333835f1221 0x68e401839d0752) (w 0x111c1c182e50579 0x11243fb8801100a 0x81623e876908ea 0x5ac48884230ccd)) (q (w 0x3bc15e421f8752 0x36c1a48463043e 0x1a7410284e3100e 0x11d43fb88010d0e) (w 0x1ff423e876908f2 0x8c25b87890966 0x18a44728711125e 0x12cc2db89630d56))) (q (q (w 0x11e422487f71002 0x24541a3420588ea 0xcf43f084e70af2 0x41ac426b9006) (w 0x1a4434e839701b6 0x11e43218687088e 0x244415e400188ea 0x12d415687890692)) (q (w 0x5ac21181a30002 0x11243fb88010a72 0x20143f2847d0ed2 0x3ac39e40018ffa) (w 0x14f453642858196 0x29bc152827f0b4a 0xc140a287a70fea 0x118c1a483690cce)))) (q (q (q (w 0x100c2118119050a 0x111c1c184970936 0x1f1c3fb88010d1a 0x135423a84790892) (w 0x17c4486847d0ed2 0x239449786290e22 0x9dc10e4287900a 0x8c42d18651039a)) (q (w 0x14ac348868f007a 0x8042a184030ba2 0x28f42c3858b0796 0xa1c1d983b7076a) (w 0x9ac4048001100e 0x1f1c40088050fca 0x1c4423c84490786 0x24bc52e86f30c52))) (q (q (w 0x203c52789a711ca 0x165c40680b1040a 0x600e87fd002a 0x161c2c683b70e59) (w 0xb9c24c42878a46 0x153422082430752 0x278c3f085eb0a96 0x14e414388090ada)) (q (w 0x203c40687f71002 0x118a152c50309de 0x174c01142e58692 0x1fdc40089630d56) (w 0xed429f42e789c6 0xb9c4064305876e 0x201c31487110892 0xa9440384e3060a)))))) (q (q (q (q (q (w 0x293c37989a70002 0x542cb820514ba 0x11d423c801d0ffa 0xd44405880d0162) (w 0x600e87fd002a 0x1f9413540158d4e 0xc441a180348163 0x9ec4ea42059006)) (q (w 0x5143c487f50606 0x1fcc24f81190272 0x12a433380f10752 0x11f43b48a6308be) (w 0x1c34011426b8b6e 0x1bec35584e511ba 0xa9634589630dba 0x1e9c1fb81910e99))) (q (q (w 0x1c4c49580eb09b6 0xd7c27084630b3e 0xa941d98347122a 0x14e41358403082a) (w 0x11e43fb88011006 0x1da43fe847508da 0x140c2db858308fa 0x8c29d8200854b)) (q (w 0x190c4b186910d56 0x257449785dd0aba 0x18a452e88e50e22 0x200428182a5100e) (w 0x11d423684790fee 0x87a100c80b0b6e 0x108c52b866706c2 0x11f43b4880304d6)))) (q (q (q (w 0xf0c2a583a9073a 0x87e2db85dd0aaa 0x138c2ae83df0045 0x25742ee821f100e) (w 0x13bc3148a5d0e22 0x202c2db8201100a 0x11e43fe87f71002 0x41a8847508da)) (q (w 0x5400e87fd1356 0x2bc3994201901a 0x79c2cf85a10046 0x142428780390ba2) (w 0x3c41a486670fe6 0x298c22f845b0952 0x11d423687c70fee 0x14fa0f3c47d0ed2))) (q (q (w 0x1a3430783870ac2 0x79401c86130c0e 0x3bc3f9866704fa 0xd241a9846301e2) (w 0x17442dd85090a16 0x100c211859f0b4a 0x1f1c3fb880103ce 0x1da43fe847508f2)) (q (w 0x79640284e308fa 0x281c38886f30162 0xcf4403862914ba 0x203400a89ab1016) (w 0x804407801d0ffa 0x743fe89ab06a2 0x148420840b1802a 0x15542b98587068e))))) (q (q (q (q (w 0x15543f041e78a96 0x13842cf85d10b0e 0x108c20a81a303ce 0x1da4401816b0806) (w 0x26ac405880d08fa 0x22fc0d682e482d7 0x15542a583830752 0x201427785230b0e)) (q (w 0x2004463880f02d6 0x1ff44d587c70fee 0x1c444068015003a 0x293c4d3892f0c52) (w 0x4472892b09b6 0x2c640580b11012 0x22fc1c182bd14e5 0x26ac35b834906d2))) (q (q (w 0x11f43b4801d0ffa 0x24ac26d892f002a 0x794406800111ca 0x26ac40580b1100e) (w 0x281c4068015003a 0x297437986290e22 0x1e2409c8a028163 0x1e9c45f81870706)) (q (w 0x116c46981ad0692 0x136c058842108be 0x4472892f1256 0x1da400e87fd1356) (w 0x6406801508fa 0x5624d80530aa5 0x7628f837d0a31 0x5ba058c36908c5)))) (q (q (q (w 0x394333416b8cc6 0x2ec21541a381de 0x200c13c41e58936 0x79e1a180010ffe) (w 0x47a100c0011439 0x43ff820103ce 0x8062e985e083cf 0x1d343c481970515)) (q (w 0x167a10fc7870da6 0xfb408f426b89c2 0x87c26f428b87e6 0x17c4045828b1012) (w 0x87e40680010ffe 0x163a152c3430e5d 0xe0c24d42e58196 0xf041a287e085cf))) (q (q (w 0x426f87fe8617 0xcf61e087e08677 0x1ffc08f8345043e 0xfd403f43598002) (w 0x1f842aa828b1012 0xd0c00087ff043e 0xebc24d428b86b2 0x28f4215800b0176)) (q (w 0x17ac179808886b3 0x87c1fa807f0aaa 0xcec0c1828b012a 0x43ff81e71012) (w 0x1fe172848e8003 0x22631f86530109 0x25606d869912c5 0x1fcc13d82f905b1))))))) (q (q (q (q (q (q (w 0x36e18f83230fea 0x136a0f3c27f0b45 0x87e25b8303047e 0x278211fc02d03f1) (w 0x126424d84030706 0x146411f85168517 0xb961af8462847f 0x8aa19dc56f0a95)) (q (w 0x154c2bb836180a6 0xbb41b043798a96 0x7960f2849685db 0xd862ba89af0bd5) (w 0xbb61b082ed0aa5 0x108c1b0c1370931 0xaf41cf866706fb 0xe5e17d832e870f))) (q (q (w 0xae21cec4411479 0xbb424d427384e6 0x18a4388859e8573 0xebe290851685db) (w 0x17aa03fc07f02dd 0x5621dac575062a 0x15b41dcc54b0776 0xed61da8788879f)) (q (w 0x47e1a18345023d 0x1cda1efc7210b19 0x184a205c313062a 0x1fd4171821b081a) (w 0x128c250828f0d1a 0x15143e387f71002 0xed2171c53f0aaa 0x109c2d943b5894e)))) (q (q (q (w 0x103e12685e8881b 0x28f2208c70909b5 0x179a21ec4970776 0xd8c28b44478af6) (w 0x11602289fe889b 0x133603180810e75 0xd5a0f2c39903c9 0x184c34f86950672)) (q (w 0x123c00f8043014a 0x24d4229844f091a 0x7e26b86cd12aa 0x195a021c2450455) (w 0xf62052c25f0c7a 0x1d4333425f80ea 0x204027407980f2 0xe0c1ec854f004e))) (q (q (w 0x118c2018419091a 0xf442a5404f88b6 0x1b3449a84d5809e 0x141600087f909b6) (w 0x1414367855508e1 0xa5c2e0447189b6 0x136a282c59f0b4a 0x1d343d3819111c6)) (q (w 0xf64031807902fe 0x32c00087f90746 0x14b622089028a1b 0x79229ec25b0c29) (w 0x9f430941e5868a 0x1a542d287f30072 0xd5420180f1035a 0xdcc010845b08c6))))) (q (q (q (q (w 0x1fdc284850b0692 0x1fa22a1c7fb0f8e 0xf641c185470d7e 0x26cc20c84e100f2) (w 0xa942018725120a 0x203440182ef06c6 0x7a2a3c7fd1016 0x151c3fd89ab080e)) (q (w 0x1fe43e387f70a06 0x1ff429c87ff0002 0x6b4231401f9016 0x15542a583d1074e) (w 0x43fc84db0b0e 0x293c4d388e51256 0x2014277852314ce 0x20343ff8809003e))) (q (q (w 0x1c44135804e803f 0x239431486a1080a 0x203c2db80010ff2 0x100c1f5844113c6) (w 0xd8c17782a50e4a 0x202c3fe80010ff2 0xd0c1ad8724809f 0x9ae2db8470835b)) (q (w 0x9ac407856d09a9 0x68426d86cd126a 0xfac1ee874d068e 0x200c02784ef035a) (w 0x1ff400087f9101a 0x1ffc00f8a671016 0x118c211850c803f 0x43fc836305de)))) (q (q (q (w 0x148c380854a809f 0x16dc027880509de 0x1fe41d1880d1016 0xae2135c8090002) (w 0x9ac407804f09de 0x9ae00087f90746 0x1ffc1358a670ffd 0x13c3ff426b803e)) (q (w 0x15b42f1880e809f 0x13c277854b0aaa 0x7c1d1880b101a 0x299c13580010ff2) (w 0x1e44d9401f8ffe 0xd8c17787250832 0x118c0d18768809f 0xe6c19d407988fa))) (q (q (w 0x6843a5807e8347 0x175c2db880f14e2 0x43fc844d0a42 0x1b4448689350cfe) (w 0x1ffc26b86d70d9a 0x16443fe880b101a 0xd8c48283eb0e9a 0x7c273844d06fe)) (q (w 0x1fe40180010ff2 0x118c3b480051235 0xbba135c47d00f2 0xf741a3833b882a) (w 0x9ac03f837f120a 0xd8c226851f041e 0x139c40687ff1006 0x299c00087f9003e)))))) (q (q (q (q (q (w 0x234c332407f8ffe 0x167c1f584030e9a 0x150c29185d11012 0x135c26d847d0ed2) (w 0x138c00087f90892 0x1c4450388ed0d9a 0x202c40688050c52 0xe6c4d584d68737)) (q (w 0xe6e40388ed0d9a 0xe6a20cc6430d21 0x7e3ff801f00fe 0x5ca03fc2570a79) (w 0xd6c01a439b81c2 0x11c635387fe806b 0x13ac46c837f1209 0x117a26ac3631006))) (q (q (w 0x116a286c42501ea 0x200c4854035806a 0x3ac33087a68a7b 0x11f43b4836308c6) (w 0x150e00087f91356 0x1d3435e81a10821 0x1fe401a84170a7a 0x841aa40358002)) (q (w 0x14ec47a84118a16 0x1a444748403091a 0x136c2c385590c86 0x201429187f71002) (w 0x23b437f86cd1012 0x18a450388e5080a 0xd4403846d0002 0x202423c8475100a)))) (q (q (q (w 0x150c4d5847d0ed2 0x20344d583510ffa 0x7e00f87ff08e2 0x117a01ac3dd139d) (w 0x6843584471884a 0x1fe43ff83eb0e9a 0x18ea00fc01f0002 0x105c01a453b81c2)) (q (w 0xa4229ec80305de 0xa7c2f44543853e 0x151e32d8280853f 0x269c2a08a650089) (w 0x297452782250de6 0x43fb880109c6 0x11640388090aae 0x9aa112c8db0bad))) (q (q (w 0xd8c226851f0a66 0x13bc1bc850684d7 0xd941ec80270162 0xe8c24d82bd0276) (w 0xa41c38346857b 0x1f94231851f06fe 0x1144028363089a 0x12bc40182bd09ce)) (q (w 0x1ff425b87890966 0x1ffc00f880f094a 0x11640580010ff2 0x1ffa15ec36707b1) (w 0xde647686cd09ba 0x1ffc02283879356 0x9ae135880c808b 0x1fec40187e50069))))) (q (q (q (q (w 0x1ffc00f84a50ffa 0x153e40780010ff2 0x153c2acc449070d 0x1512022c7ff008a) (w 0x1b9c509454f8436 0x4d409b87a70cce 0x10844c784990232 0x43fc84b70f12)) (q (w 0x203c25287fd008a 0xd822aec7ff003e 0xf9445e4361884e 0x23b42ab86ff0b16) (w 0x201c4e783471012 0x12641d183990836 0x1fe440788030936 0xbfc14143e58002))) (q (q (w 0x184c01e82df05b6 0x24ec07080d902e2 0x239452e8a6f0c36 0x199c3d380130cbe) (w 0x4ec09c81350fea 0x11ac34683e50232 0x15743fd836106f2 0x1ff43c480450b2e)) (q (w 0x129425b84af0966 0x1f1c3fb8801101e 0xbba022c01f0ffe 0x4ee1b18463016e) (w 0x14cc2ca820d0a39 0xa0e2b685eb0816 0x8aa17fc44105dd 0xa3c2a5854d074e)))) (q (q (q (w 0x1e2147c56d076a 0x13c1ec880d074e 0x13e3ff83630506 0x203403cc479050d) (w 0xa3c40488ed0dfe 0x14e4027880509de 0x12842ec87f71002 0x1ffc3fe84a70f12)) (q (w 0x13e00087f9003e 0xd8c152826b1209 0x23d4406426b9006 0x1412141c80509c6) (w 0x8428585230d66 0x1a2c340871b06aa 0xa0c1a4837312c6 0x17643fb88011012))) (q (q (w 0x7c25084a3008a 0x138c00087fb0ffe 0x18a45038a5d0e1e 0x19c1714283900a) (w 0xa143d3848902e6 0x1da423180cb01d6 0x1d34406847908fa 0x201c27187fd07d6)) (q (w 0x167c24288de850b 0x1bb437d82070ba2 0xd2428483770d16 0x281c1418583050a) (w 0x186c20286f30e1e 0x138c4728a5d0c52 0x201c273826b100a 0x20043fd8379009e)))))))) (q (q (q (q (q (q (q (w 0x176400087f90fee 0x202c25084a3008a 0x13e3ff801f0ffa 0x9ae1a285790fc1) (w 0x13e3ff8559009d 0x13433380270161 0xe8c211849b07b2 0x43fc83631206)) (q (w 0x199c02683d88507 0xd1c01483991286 0xdfc3f2813b08c6 0xa0c273844d0a3e) (w 0x1fe4027880306c6 0x4f43d342838002 0x18c08c84cd02e2 0x1ffc1418386850b))) (q (q (w 0x1fe41d182b88507 0x13bc022804f0002 0x263c31c428f8506 0xdec1b785e4854b) (w 0x12542cf83d90b6a 0x200c3f282a50806 0x1e9c2258a6e854b 0xd2c38d80db0a0a)) (q (w 0x1fec236846b0d16 0x1ffc3fb8801054a 0xde421c84830bb2 0xa1408c83051276) (w 0x11427186f30516 0x186c00f8a5d0e1e 0x2014147880711ca 0x1fe4027880b0506)))) (q (q (q (w 0x1044284404f8002 0xa0e26a89aa81b7 0x7e42f281d50afd 0x28dc22682b70b4e) (w 0xec41a3800506fe 0x7ba142c4170776 0xa141ec806302fe 0xd8c17784630196)) (q (w 0x13c1bc82831006 0x43fc87ff008a 0xde402789ab0a7a 0x7be00087f90ffe) (w 0xcdc37f88c901b5 0x148c23c846d00f2 0x7fc165861480f3 0x15542ad85eb0816))) (q (q (w 0x1e447686ff0b0e 0x43e388090a46 0x11402785970bb2 0x201434684a70f12) (w 0x11e44b186810c8a 0x128c25088010fee 0x171c01a801f0ffe 0x26ac23e81ef0ed2)) (q (w 0x43fc8803101a 0x129c3c4804f008a 0xde43ff801f0ffa 0x7c1a8804e803f) (w 0x114a00fc7ff070e 0x1bf454a4045880e 0x199a00fc7ff003e 0x47c0a5404f874a))))) (q (q (q (q (w 0x7c00087f91006 0xefc030400182fa 0x1e62758904803f 0x36e01480b70389) (w 0x20aa0bec36508c5 0x3020f7c78b096e 0x42421d829b0146 0x55424782090472)) (q (w 0x18bc49a832f02ae 0xbe436b86cd0116 0x30609887cc8147 0x108c23283d7093d) (w 0x4c616788288213 0xf620aac4eb0aa5 0x55e5098365092a 0x8e6294852b02f1))) (q (q (w 0x1e2a060c1330181 0x18645024283832e 0x48c0938612850b 0x3c00687cc851f) (w 0xf6214dc009103e 0x256c2e742a58106 0xb8e01f869e8573 0x125a1a8c5970a29)) (q (w 0x14621bcc49b0176 0x207c14d438783da 0x1d0c27584aa8537 0x5841258060876b) (w 0x132c0b8406182be 0x108c50643bf823a 0x27740be886287af 0x3d407d87da87cb)))) (q (q (q (w 0x116c431440b90c6 0xf5e1eb84988823 0x1f6c22f80b3093d 0x27742088365122e) (w 0x245c4ee898f10c6 0xe941eb87da8877 0x10441b289170876 0x161a1ebc9dd10c6)) (q (w 0x148c2cf84119372 0x10ee2f787c31386 0xd2232c08313d9 0xf5c20a89dd110a) (w 0xf92255c863122e 0x155c21d43e5804e 0x12ac3df89ef0f8a 0x245c21087c11346))) (q (q (w 0x10ee1eb840310c6 0x218c442835b06dd 0x12ae4ef89dd0a96 0x9141e089cf1361) (w 0x1054277854b0aa6 0x277443188850842 0x2772266c9df122e 0x10ec26689171206)) (q (w 0x11943ed443b8a06 0x27741f2c3d907ca 0x119643189170846 0x75412381fb04a1) (w 0xcf41a344cd862e 0x2774442846506b6 0x218c20a84210876 0xb044f3433d922e)))))) (q (q (q (q (q (w 0x24444f289210816 0xd6c21183a50fb6 0xe644428415068e 0x218c48b89dd067a) (w 0xbbc3dd433d87ae 0x10ee43189dd067a 0xcf43dd836307c9 0x218c21d842313ba)) (q (w 0x36c00e43e5922e 0xe641d284e7068e 0x105423183e513be 0x245c442843b0842) (w 0x277419e87bb06c6 0x36c231433d90c6 0x98c29a43e588b6 0x13424d443b83aa))) (q (q (w 0x118c1ec80270fb6 0x245c1eb842308cb 0x1b8226ac9dd10c6 0x13142f78557119a) (w 0x279a282c965067a 0xb6413d89ed0642 0xbcc2cf87150c3a 0x100c2f285eb0b6a)) (q (w 0x245c1eb8421111a 0x224419e84c510c6 0x4640a288330a0a 0x12ac4f789a30936) (w 0xd944b284ef0fb6 0x222c26a834906c6 0x108c4ee83dd0782 0xf5c20a83470842)))) (q (q (q (w 0x1314442891710c6 0xd6c2324365867a 0xf5c21189dd06ca 0x223a1b2c91710c6) (w 0x1f6c48889e5058e 0x118c20589e70846 0x10541cc834706b6 0x13144ee83a5110a)) (q (w 0x218c48b83d7067a 0xeec1fe433d86ca 0xf5e05a81c886cb 0x16b4205c2a30521) (w 0x157c2ef44658b66 0x135621085b28957 0x10842d682a30b65 0x141414885b28a0b))) (q (q (w 0xa141cb45058842 0xc9419e428584ba 0x147c10781f88a2b 0xd8c23141f98a2e) (w 0x14ae28a87fc8a2f 0x14f617c8197065d 0x14ae29584bf0ffd 0x4fc4e445598a2a)) (q (w 0x157628a87fe8ab7 0x10e2a980430a95 0x157426185150ff1 0x1dc407987668ac3) (w 0x15de1b1851e8adf 0xcf2040c0810679 0x2042b0417f82fe 0x4f408484e88103))))) (q (q (q (q (w 0xcf42b085590102 0x1054064408182fe 0xb043b388d30222 0x1fe2084c7cd03a6) (w 0x130c28a810902ae 0x4fc09a83230aba 0xcf404085590302 0x157426085150ff6)) (q (w 0x130428a87fa8213 0x4fc24d41578aba 0x5fe07b8667074a 0x1fe224fc967093d) (w 0xcf4084815702fe 0x157426185590a2a 0x60407987fa8213 0xcf40408109027a))) (q (q (w 0x157426085590a2a 0x4261b181f88103 0x5de04081770679 0xd520bfc4e30b3d) (w 0x168a1aac3310832 0xe9424f44198e1e 0x199c28a852b02ee 0xcf428a80f301ee)) (q (w 0x126c211804e893f 0x12fc0be87fd08be 0x5dc28a849f0ffe 0x13f42268894809f) (w 0xb1c456417789f6 0x5ec0278560858f 0x13e0ab8081067a 0x13a040c6690931)))) (q (q (q (w 0xef42a9415789be 0x384229417b8a9a 0x1efc08d879c867b 0x15c42a643bd907a) (w 0x12fe2fa8586893f 0x17c2260c6010b0d 0x1952274c2fb13f6 0x147a10ec21d0c22)) (q (w 0x103c2f244fd89d6 0x8842ba854c881f 0x14ae2f585ca8a2b 0x156625284a70f41) (w 0xf1a2aec56d0b29 0x12dc44045618716 0x20822acc5590f26 0x15644d6457189c6))) (q (q (w 0x163e2ab87bc8ab3 0xfbe1f783f5068d 0x126a110c221093d 0x16661d483f58272) (w 0x278a17fc2ff0069 0x1e9a2d3c56d0d8a 0x16e62bd848b04c6 0xeb400381470931)) (q (w 0x144c1288051011a 0xc3c121849f135e 0x17ac1238595062a 0x9e421d844107da) (w 0x1ee42bd87a70bca 0x13241c586e4811b 0x101c1f287b08a27 0x124c12880590692))))))) (q (q (q (q (q (q (w 0x24bc2028063078e 0x4841c588e50a26 0x1ecc0a483ab0992 0x25ec04687bd147a) (w 0x17942e184410f82 0x92c121827907da 0xc3c3d583150f06 0x17ac12387a70f5e)) (q (w 0x1d8a02cc7b90af6 0x1ea401b82c1022e 0x3240a38321000a 0x7540ed849b06f2) (w 0x24ac26d84a70f66 0xd94302834511ca 0x13c3da83fd0372 0x65c18787a700b2))) (q (q (w 0x17ac18a87830e92 0x89202cc57b0b72 0x16d417f87b108da 0x1ee42f287c30a6a) (w 0x14841f387b5009e 0x28c518408d8b2a 0x28e253812109b6 0xf9c3da86050119)) (q (w 0x7543a4819700b2 0x17ac18a8783048e 0x1e8c05140598af6 0x23630281990f6e) (w 0x125c24c8055028d 0x1ec43b1861f0147 0x1484112846d08fa 0x11042da87c30b2a)))) (q (q (q (w 0x181404687b30bca 0x13c3da83470332 0x1e0c02c83f907e2 0xc3c18a82470f56) (w 0x15ec3dc85b90bd6 0x23638885a480b3 0xd1a064c38b0921 0xc4c2f4414987ee)) (q (w 0xeae25287b285ff 0x293a248c37f0a6d 0x1dd2289c4e311fe 0x223a239c46d08e6) (w 0x11be239877f08de 0x16b405a82b30815 0x102e0a8841708be 0x11ce18d83230f55))) (q (q (w 0x24643a481a10f69 0x16e606281168a6b 0x1f322e4c5c9068d 0x13c2071c0e301ce) (w 0x12c00f44f18492 0x38e07480e2803f 0x1c0a074c5f9072d 0x3c11443978996)) (q (w 0x172e2f989d08453 0xcf22e7c5f51401 0x131c022433d899e 0x131e27d86b4808b) (w 0x244a083c4d1020d 0x133c1cd45d38996 0x176e30084da8737 0x872142c6030509))))) (q (q (q (q (w 0x17ec477421d837e 0xf7e2fa83de8bbb 0x8e20bcc4f702f1 0x17f4112423989ea) (w 0x178e4c186da844b 0x4022c4c5f30b11 0x299207fc0ff000e 0x130c2ed41018c02)) (q (w 0x10ee0ee843a8bb7 0x19b210fc5f7043d 0x17e427445e78bf2 0xa1e2fd828689d3) (w 0x1866306862500dd 0x16be0a885cd0b5d 0x17360028007028d 0x187e46c84eb124d))) (q (q (w 0x126a312c4e30a15 0x914117462f8746 0x1822122c54900ae 0x7429b463980ae) (w 0x15c115401d8a32 0x7a202bc54d0a96 0xc5c2f4422b8c96 0x3400786ca8a33)) (q (w 0x1512322c8a50012 0x110422f464d8716 0x194e05980fc8ca3 0x111a32bc4070b3d) (w 0x22a2223c57b0a56 0x14ae45288a10b6e 0x24006800f0395 0x16dc414465f89f6)))) (q (q (q (w 0xaf604382bc8cc3 0x172a331c4210951 0x1da22f9c5f3150a 0x3dc2b74665864a) (w 0x46c3c940f78892 0x199e0b885d30adf 0x1dc22b7c12b0add 0x117a336c0e101a2)) (q (w 0x17f435846818196 0x1a3e2fe88f28d0f 0x486090812b0f05 0x1a4626484cb0f5d) (w 0x205a34cc11d0f19 0x19b6336876b01a6 0x6260c4818d0ea9 0x3400780090d25))) (q (q (w 0x108424c4009912a 0x1a862fa8a4e8d3f 0x71a353c3d708bd 0x22d2355c0e501de) (w 0x1a2a301c6030bfe 0xc1c0a046b3895e 0x12cc257868c8283 0x1ad623c84dc860f)) (q (w 0x2622359c4b30d65 0xedc2b446b783ea 0x1ae637a85408ad3 0x5e235fc3a306f1) (w 0x181a362c47508f2 0x106c0a546c7824e 0x18fe31f88fa8d9f 0x24ca368c18309bd)))))) (q (q (q (q (q (w 0xa12369c84b0746 0x54421446db831e 0x37430346df8b66 0x4ac252816a8dc3) (w 0x15722fbc5f7098a 0x15ec2f546e58a66 0x1bae0d884de8dcf 0x19aa21bc4370b81)) (q (w 0xdd429745c184f6 0x1b1a287c50b0a1e 0x1b1e307852f8246 0x1692370c0d70dc1) (w 0x168221bc5a1086e 0x1b740e684e50b76 0x1bee2e185e88b77 0x1ec20d3c1a709bd))) (q (q (w 0x1aec23f46fd8cda 0x9242a8447f8c86 0xfc40a442418482 0x255c19087fa8293) (w 0xfc619189328493 0x137a35dc3231095 0xb0c3c54701836a 0x22e4252887e8e07)) (q (w 0x1c261a4851c8e0f 0x4be306862b025d 0xcc6198833508ad 0xda19ac2bb0c1d) (w 0x252c24043818702 0x272c098876a8903 0x19b406a87628263 0x112c24740d58892)))) (q (q (q (w 0x28c44728a6f080a 0x1d74161874e8897 0xeae1d587c48c57 0x1c363ce811d10f9) (w 0x1a32389c6070ded 0x1f0a258c4b50962 0x1c5e3d484b58586 0x2062225c12b0895)) (q (w 0x1ac238dc86101c2 0x17c0b147218946 0x1cb6151822880bf 0x17a397c12b1021) (w 0xc4c0b0405f862a 0x6843a34737818a 0xf4308473b8332 0x1c0e381879e8e7b))) (q (q (w 0x1d2e40a82c310b9 0x1d3614d82c30c89 0x23e23b3c0c7022d 0x1da63f3889b108e) (w 0x13021a6c34d0b29 0x124a1d7c349075e 0x1b7a3b8c1290722 0x61c52a42298452)) (q (w 0x64c0cf87628dbf 0x3c32f82288f0f 0x6440ce87628453 0x1d240c68744833b) (w 0xe8c021418d833a 0x15e2b680568087 0x67602289510c75 0x113212fc3a704bd))))) (q (q (q (q (w 0x110439247898922 0xe723d1c36305de 0x17a42f585ab0afa 0x16ae32885aa873b) (w 0x19463c6811d1061 0x3da3d2c1c70aa5 0xa9c06a40f781d6 0x1586264856081ab)) (q (w 0x1dc236fc4c50dbd 0x130c35a47718996 0x111e0ed84468987 0x15a231fc4f70c7d) (w 0x6bc26f456989ee 0x5ae262816a8d6b 0x130a13ac1c104e9 0x132406444c38bfa))) (q (q (w 0x13162e187348193 0x210a264c3150dcd 0x11b441943318662 0xc2a346e7905e) (w 0x224423688708007 0x142c01083548a8f 0x12b61a484ac8a17 0x1e220bcc179097d)) (q (w 0x11362268577041e 0xb72181c3030e51 0x11b444544bf8236 0x20fa394c8b510da) (w 0x3d44b546e78dce 0x1f1e19080008f13 0x1f6e06181af0219 0x17c0b08313001d)))) (q (q (q (w 0x1e0a007c0c30062 0x1eba3f2c1990326 0x64c33947e98326 0x73400b873c8fdb) (w 0xa8615081648e7b 0x2032146c28d0819 0x70c2d2440d8642 0x90c22347f58382)) (q (w 0x16ba02bc05713b6 0x71c0e981c913b6 0xa8c14f41c98396 0xa7e11886588487) (w 0x2151c2cd0149 0x2ec2d945af864a 0x66434d40b98172 0xc84191898a8177))) (q (q (w 0x103e20785188cb3 0x14663de84cf10d5 0x213234dc3211315 0x1a4634887b309a2) (w 0x3ec0be47f98646 0x134442947fb8cb2 0x134442a47ff8f72 0x62c3b748018f76)) (q (w 0x200e190898c8edf 0x134442c47fb8ff6 0xc8c3fd48058f7e 0x21e426587ba8ff7) (w 0x220426587c4900f 0x1ee426588769013 0x108415985b2901f 0x1f4a159c42108be))))))))) (q (q (q (q (q (q (q (q (w 0x217a421c67309a2 0x125a423c7c509a2 0x14340e5884d8752 0x196421082b309da) (w 0x132c3df42b38ff6 0x132c3d3450d90fa 0x132c3b146598ffa 0xc8432c47a78ee6)) (q (w 0xacc1f880f90ffb 0x214e265883081f3 0x52c42ac41708bd 0xfc407c880f10c3) (w 0x1fe4191804f0566 0x133c33940f98566 0x133c3df42b38faa 0x27d439a43f190da))) (q (q (w 0x24cc42581e5131e 0x285c24b41e58016 0x1fe60a584150fab 0x1fec3ee8843009e) (w 0x1f7634d87890d36 0x218e43d84cb0f79 0x52a3eec7dd0ff9 0x25344c787fd882a)) (q (w 0x9341ce486b809e 0x10543f0857f03b6 0x1f74435830b147a 0x20da0edc0f90d36) (w 0x1ee444c88a90db6 0xfa40a58757113a 0x126c20a8145009e 0xe940ed869b131e)))) (q (q (q (w 0xe7c24b424d8fba 0xe76268885a8617 0x26d4524899f09c6 0x17bc2ab85870dfe) (w 0x1ef426888568aff 0xe761ce87c08db7 0x125c483840302fd 0x15fc2c383830dfe)) (q (w 0x155c2f785230b6e 0x7c21cec39d0db6 0xe744cd41f1882a 0x76c42388051002) (w 0x520edc24d01f2 0x76c1d480f909de 0xbcc33441db8fba 0x22c078832f08be))) (q (q (w 0x1af4167870b0f4e 0x60c1f4814b117a 0x143440385ef09be 0x1a6c3488321101e) (w 0x9360ed8997009e 0x6c43c984cb0f05 0xb3c19787a7061a 0x161c385808b117a)) (q (w 0xc8426f83e90306 0x148c348804f0bde 0x202440389970aae 0x76c431850d049a) (w 0x154c1138658849b 0x76c348824d074e 0x3e607c84ef0fba 0x17bc29f86f10b0d))))) (q (q (q (q (w 0x155c208817e83b7 0xc8c07c417f8bde 0x3e41f3804e81f3 0xc6c4298472849b) (w 0x104612686ba873b 0x1ffc34881f104f1 0x3e41f98411049a 0x15da07cc323009e)) (q (w 0xd8c09d83e50396 0x7c61858a3c8277 0x210c126c84d1479 0x1a441a384150f12) (w 0xfcc1f6884b0ffe 0xc2e3fd804f07ce 0x3a4208c4cf0f55 0x104441744738492))) (q (q (w 0x13c19d814a8823 0xcee07c850302ee 0x60c28e852107bd 0x137c1ce82b7117a) (w 0x143440484630642 0x3e418583630676 0xade027880307d2 0x131a0abc18302ad)) (q (w 0xde424d81cb0aaa 0x269c36985070b16 0x11cc142867b0a32 0x924267874902ae) (w 0xc8418d88bd0822 0xadc49983f11292 0xfa418587fb0bde 0xade027880307b6)))) (q (q (q (w 0x16a219dc33b1005 0x22f41cec55505e6 0x60c19085e50bd2 0xcec28684df0f46) (w 0xfa418580f90bde 0xcee02782b71006 0x241415983d106f1 0xc2c3fd84e703ca)) (q (w 0x13c40183e101f2 0xadc19d893310ce 0x17a41ce85e483cb 0x22f40ab81e50a5a) (w 0x219c1f8814b0642 0x17bc15b833b1266 0x13c40183e90616 0x5dc39c814a82af))) (q (q (w 0x13c40180f90a06 0x7cc4c5417782ae 0xa3427081db0a42 0x19c41c183d10aae) (w 0x125c28c84c50566 0x106c481898f0932 0x24cc43383f10296 0x200c1ed815702ee)) (q (w 0x3e43fd804f0616 0x134440a40f98646 0x210a0abc0f90f52 0xdac24c824d0166) (w 0x5de42584a908be 0x55e4cd82c302ad 0x3e43d484cf102d 0x7963ea815683b7)))))) (q (q (q (q (q (w 0x226444a852302fd 0x22a445088a50a56 0x100c20a814b113a 0xf9c273844d03ca) (w 0x52a0bfc157009e 0x240c283841509f6 0x55c0bf83db07ce 0x25343fc417f809e)) (q (w 0x55e027815702fe 0x5fe43782c303b5 0xb043b1415782ae 0x1ea4265881883b7) (w 0x7964cb82c301f2 0x1f5421e415782ae 0x5fe0bf81570842 0x5da06ac0d50df9))) (q (q (w 0x5fc0ab84211206 0x219c367890282ef 0x13c0bf81771096 0x4c20abc1e502ae) (w 0x1daa0bbc0f9020a 0x55c07c81ab1396 0x13c0bb84df009e 0x3e61d883d8809f)) (q (w 0x1df20abc2c31055 0x5fe41281778582 0x1d1a0d5c04f11d9 0x123a0f2c18f030a) (w 0x18ec516804f0256 0x1dd40c487b483e7 0x1fa44274189831a 0xa360c98888831b)))) (q (q (q (w 0x1ef2159c1930f65 0x13c2f3428d851a 0x32402788e6856f 0xc2e0c587608193) (w 0x1f1a19dc04f0b5d 0x2574100436b809e 0x8060278a5d1462 0x1efa159c2b310e5)) (q (w 0x614185439d8b1e 0xf7e2ff885c8617 0x1ed21f0c5ff10fd 0xfc63f28795030a) (w 0x183a208c56d0915 0x13c467443d8596 0x17e42ff88b8889b 0x1d8c0ca878288e7))) (q (q (w 0x13c000430b8616 0x147a262c31d0003 0x18a20fac36903ea 0x65c3a44369809e) (w 0x1a2437c44c78f06 0x223c0c987c28997 0x206c0c987a8899f 0x13ee2b685ea89a3)) (q (w 0x5ba0f2c1e5098d 0x13c0b9416f809e 0x113e027844e82e7 0x5c2263c04f09b9) (w 0x13c0ba4171809e 0x123e027848e82eb 0x136a246c04f0919 0x13c26b44db809e))))) (q (q (q (q (w 0x1156027845489af 0x114a22bc04f08ad 0x13c2494453809e 0x114602784508927) (w 0xf2a26ec04f0e45 0x13c1e643cb809e 0xf2602783c8879b 0x23aa1e3c04f078d)) (q (w 0x13c5214507809e 0x14660278a2e8a1b 0x162228ec04f14a9 0x13c2f8452b809e) (w 0x16260278a5c8aff 0x293a2c7c04f11c9 0x13c53645a9809e 0x179e0278a6e8b5f))) (q (q (w 0x87a156c04f0559 0x13c04a421f809e 0x17be02788f2812b 0x144a274c04f09d1) (w 0x13c1764513809e 0x896027822485db 0x17722f8c04f0d61 0x13c33345dd809e)) (q (w 0x17ce02785f28bf3 0x1a3a314c04f0cd5 0x13c3434659809e 0x19a602786a08ccf) (w 0x1c82225c04f0895 0x13c50d466b809e 0x170602785c08ce3 0x2422198c04f0661)))) (q (q (q (w 0x13c4a94687809e 0x13e0278a7a8d13 0x1ea2347c21508a9 0x56206ac66d01aa) (w 0x123a348c3ed0b22 0x1a62247c63312ee 0x5ca34cc16f0c76 0x12b41e6469b80d2)) (q (w 0x1a8602e815e895b 0x11de23b847b0d19 0x46c29e88cb02e1 0x136c1db858a88f7) (w 0x136a29ec6cd0dfe 0x46c0b846b18946 0x1af606686128d77 0x1b3e31886cd098d))) (q (q (w 0x1b32369c42314b1 0x11b426bc4d70356 0x24342bf46db8bfa 0x1be64ae85888de3) (w 0x1bf602e813302bd 0xf6211bc2370c29 0x101c249470b936e 0x1c8e51684928e43)) (q (w 0x5c22b5c7130ad5 0x2612354c6a9121a 0x17fc41f471387ce 0x1d5e2ff88b68e73) (w 0x18e2389c7130c05 0x8b411780050106 0x18e62ff88b0845b 0x1dfa3c1c5ff0c89))))))) (q (q (q (q (q (q (w 0x17fc3cf47898bfe 0x86c10c856a8f27 0x8f411a82da8ad7 0x7640ee8782847b) (w 0x17fc456478383be 0x1e9e19088248f47 0x116a0d9c1b309bd 0x18e43dcc9e30882)) (q (w 0x24b41e5838b0f83 0xefc16e86370692 0x137c0c183e1023a 0xcec4bd806908e6) (w 0x2614301878304f2 0xf2c4bf81068f8f 0x125c24c83830232 0x60c13c87c7082a))) (q (q (w 0x1d7403481b10f3e 0x1e0c26f81b50bfe 0xcec4bd89850c06 0xe2c1a487c08f8f) (w 0x18dc49683cb079a 0x9e40c1897b0ba6 0x137c19d831b0e72 0x26143e381310f06)) (q (w 0x1d7239cc4730c06 0x56c2f545ff8bfe 0xf8420a84990446 0x6dc2ff80690e72) (w 0x1c4c3e3827907f2 0x1e0c26f833b12f6 0x88e2398603130a 0xe0c08c86a90795)))) (q (q (q (w 0x1e8a354c4970932 0xb741a78739926e 0x88c4be87130232 0x106c27383f90bfe) (w 0x11042f2859113c6 0x25ec0c183f30d52 0x1e0c26f82790676 0xb763018473130a)) (q (w 0x1c3c14584e30e71 0xe0c1e586a30de6 0x18e42c882dd0936 0x278c2f2875709ce) (w 0x1c4c35484410836 0x88c0c1833b12f6 0x9e423984df07e6 0xa2e4c287830c06))) (q (q (w 0x34c3c481b10f25 0x60c4c28173077e 0x138432b875681a7 0x278c3e482eb0b6a) (w 0xf2c1c586390ada 0x18cc31b870f125a 0x9e414583e101a6 0xcec4bd871307da)) (q (w 0x180c4c2878309be 0x34e111897d08e6 0x34c03483f90bfd 0xcec301898512f6) (w 0x34c38983de81a7 0x18c111c50701a7 0xb7606981aa8517 0x3e21dfc0d30be1))))) (q (q (q (q (w 0x6ac37f40f9800a 0x269c48e43df8b1a 0x34c2d743e18b52 0xfce069858887db) (w 0x115a239c0d30b1d 0x1be42ef4591842a 0x180e06982ec8bff 0x1e4231bc21508e5)) (q (w 0x10642c44639830a 0x6fc0e185448833 0x5d41e284568d47 0x34c22643c58926) (w 0x1be649685a88d53 0x5bc389c61b08e5 0x1d5e061815e8e73 0x17fa3c1c6f50b51))) (q (q (w 0x143a2fac5570bea 0x34c2bf42a98552 0x17fe1c584928a1f 0x206440a8823080e) (w 0x5c10c89c08f13 0x179c0b882db007a 0x162449d858f0c36 0x119c235868c8b13)) (q (w 0x1e8e06985ee8f27 0x1a3e1a7868f0b1d 0x10f23e0c0d306d1 0x10f6197825504b2) (w 0x1a5a36ac6d5089d 0x151207ac0f501f6 0xb0c41f40fb8f06 0x1f1e1db863e8f07)))) (q (q (q (w 0x16ba07dc0d301f5 0x24f418145af84f6 0x209c16188b68607 0x10cc20947c98642) (w 0xcd222bc45508ae 0xbd40e643358a5e 0x1f263e4880a8fab 0x5c22e9c6f10ba5)) (q (w 0xaec15f82f70d8e 0x141c226890d01ba 0x183a283c0d30afe 0x5b437082d905ea) (w 0x5b419a85e682db 0x34c2bf861d04ea 0xe9c113855282db 0xcd611d87c684eb))) (q (q (w 0xafc035806d02d9 0x19d4197850705ee 0x52283c0d30356 0x2cc32340158746) (w 0x1bc6068804e8aff 0x1ed23eeca3f07f5 0x1f963c387750316 0x221a347c0d30d1d)) (q (w 0x1cfc22947e99342 0x1e4a39fc369129e 0x110421647f98c26 0xeae1d587b4885b) (w 0x1aec3e245f18be2 0x112a3fdc8410f42 0xdd42c347ff894a 0x20061dd83d886eb)))))) (q (q (q (q (q (w 0x57a181c3030a39 0x100c22748038232 0x1dbe3b787ae889f 0x12623d7c46d098d) (w 0x69437e4805882a 0x201e30084da8dfb 0x9320f8c98f03e1 0x180429e424d931e)) (q (w 0x2260df80888a7b 0x1a1a23dc18508f5 0x69426f46878bf6 0x1f761a187dc834b) (w 0x8022b5c1bf0ad5 0x34c19742018c0a 0x5cc3188675065f 0x180630085ee8c0b))) (q (q (w 0x1f72348c3e70d21 0x141f247dd868a 0xd8e084857706c6 0x12aa1b7c8c306dd) (w 0x155c10f43018602 0x1db4167883e843f 0x202609585fe8957 0x17e62fc865102e1)) (q (w 0x2042328c25d07c1 0xb0c45a480b8f06 0x180445a480f904a 0xb0c43f4817911e) (w 0x1efc12e8748904f 0x1b3e3678170905f 0x4522f8c5f10f69 0x39405f48378372)))) (q (q (q (w 0x1e341868840817f 0x171417f430d9322 0x124c49c82de85ff 0x16ba2e2c40704f6) (w 0x3843dd484381a6 0x65c3aa48479042 0x16ca39dc73b0f2a 0x12641eb80b30396)) (q (w 0x108425483a908be 0x6a408743a9887e 0x8c404445b3805e 0xb6416b80411097) (w 0x11631b80448083 0x792426c95d07e5 0x34c2d4485387d2 0x474090878c8b53))) (q (q (w 0x5ba08ec56f1062 0x41c3a74121891e 0x163c070861b102a 0x63c3a7448f8bce) (w 0x20c60c787528adf 0x1b92397c72f1031 0x6143ce426784ce 0x142c28446e58f7e)) (q (w 0x216e25383be8a17 0x2e23b0c2cf0ec1 0x1a9c0a840b989d6 0x138c41c46a7882e) (w 0x15c441148639076 0x17be23685ee8ae3 0x5d237cc0d30df1 0x84c1c047138e26))))) (q (q (q (q (w 0xe062b787a88427 0x62c0c786eb0e89 0x219e1d382a48adf 0x17ba36dc4a50db5) (w 0x39c0c045ef81a6 0x195c43240e780ee 0x13e42798875113e 0x20c641887b28caf)) (q (w 0x21a445687af110d 0x219636883f08f5f 0x283a429c85307e1 0x17540bc41d783ae) (w 0x8da0bcc2cb059a 0x8de2ef858b0532 0x159411c82950b75 0xc1c35982370aae))) (q (q (w 0x17742eb820b0a52 0x16dc3c787850f2e 0x1cac38f86ff095e 0x17ec1b487110356) (w 0x82c23c81788417 0x1e3c3c281ab0dfe 0x1e543cf84af0bf6 0x6ac37f81788417)) (q (w 0x11e42fd878f0f0a 0x135c3ca879f08ea 0x1e7c2fd87950416 0x1e3418d878a8357) (w 0x1d1c12e82b70586 0x6ac26f8183036a 0x6ae3cf87610f3e 0x82e14885430541)))) (q (q (q (w 0x6fc0e1864d0fc5 0x2224064884e8387 0x203419287c28193 0x5bc033852e846f) (w 0x1b14112406782e6 0xb2436342398b0a 0x10e00a80428523 0x4942f380a90925)) (q (w 0x19c2054c58f080a 0x3641e2429981a6 0x1af423b42a18812 0x50414e85f48637) (w 0x1be42b0414180fe 0x126c1c18a40853b 0x17d21b4c4990806 0xc8409843c58b6e))) (q (q (w 0x11de1f383b88813 0x1632204c4090001 0x110439a432d865a 0x1a4256869a89af) (w 0x17042438418895b 0x121e2db827b0be6 0x258a27ec4fd0f91 0x1e1a294c4a10946)) (q (w 0x1f22297c7750cca 0x1d0420c44d589aa 0x205220cc27b0b5e 0x21722a1c74f00d2) (w 0x223a2b0c75d00d2 0x131a2c2c98312e2 0x1404396458f8bfa 0xbf413b82d88a03)))))))) (q (q (q (q (q (q (q (w 0xbf623887c885b3 0x20f448786e50899 0x34c1ef444d81a6 0x11c611d863e87bf) (w 0x16be3a4818b0e89 0x16bc0cd818f0ec5 0x13ac348861e8b5f 0x101c2db82ec8b77)) (q (w 0x4ac38e42ed81a6 0xa8609282a08bcf 0x82413d82bb0081 0x87e0c3821e8083) (w 0x1f222fdc96f0f91 0xa243e444218842 0x16b62d687c88513 0x1f222d8c5b10f91))) (q (q (w 0x165c27344eb89d6 0x131e06984c689cf 0x175a2e1c5c30f91 0x105c3e445d781a6) (w 0x106e20d87c8882f 0x10aa20fc41f0f91 0x165c217442b8b2e 0x109e21387c8885f)) (q (w 0x162a212c4250f91 0x34c2c3458b81a6 0x177e06985de8b0f 0x178226dc0d309b5) (w 0x34c2c645e181a6 0x17f62cb89f48b1b 0x1b02277c59709dd 0x34c286466581a6)))) (q (q (q (w 0x19c651287c88a1b 0x1b8a1c6c0d30719 0xbac3e446bd81a6 0xc4618887c885d7) (w 0x1c92360c5970fc1 0x16fc3e446c58b2e 0x1b1e46c87c88b7f 0x1f22316c0d30c59)) (q (w 0x8143e445c78b8e 0x5460a887c8840b 0x1f2208fc0d3023d 0x165c1ac46e38e86) (w 0x6b62cb81ac86b3 0x1f22135c59704d5 0xd843e4407980f2 0x141628287c886c3))) (q (q (w 0x144a1dac3b50f91 0x187c3e4451381a6 0x198e33187c88c3f 0x111a0b5c0d302d5) (w 0x102c3e444478b2e 0x5a60b487c88817 0x18a2232c4650f91 0x1a7c3e4462981a6)) (q (w 0x1be651187c88d3f 0x112a0aac1550f91 0x34c335444b81a6 0x170606985c08cd7) (w 0x1f222d5c5970b55 0x165c02b471d9472 0x13e069804e80af 0x1f220e4c1c90f91))))) (q (q (q (q (w 0x10fc3e4472590c2 0x1ac606986b0887f 0x11ea114c2290f91 0x34c2c4447b81a6) (w 0x1bc606986f08b13 0x10f21f0c0d307c1 0x34c39f443d81a6 0x1cfe06987fe8e5b)) (q (w 0x10b21bac0d306e9 0x34c180442d8b2e 0x1b3e06986ce8603 0x1f22247c0d3091d) (w 0xbfc3e443a98752 0x1946069865085ff 0x17c22e9c0d30ba5 0x1bec3e445f181a6))) (q (q (w 0x2e605c87c88df7 0x1eba064c0d30191 0x165c32b474181a6 0x195e35387c88b2f) (w 0x2a2353c8550f91 0x34c19640a981a6 0x121e0698486865b 0x1f22069c0d30831)) (q (w 0x8c419744198b76 0xaac30782f705aa 0x187404582bf0576 0xcbe487883c85ab) (w 0x98613282610019 0x17ac2f485790b91 0x138c35c426583be 0x11b443f45798b52)))) (q (q (q (w 0xbec2ef45a990e6 0x172620188088b77 0x1ae641d85131071 0x2092312c5230c49) (w 0x1b40ba47438582 0x1d26300882482eb 0x1c823b1c7010e9d 0xea451e4775807e)) (q (w 0xeee21f84210776 0x206a0cac1950f15 0x65e0cc81970ec6 0x1f320ccc70109a1) (w 0x1c403b80c10eae 0x1c2422a40938126 0x11cc34782151042 0x844106895712b2))) (q (q (w 0x60413780cb01d6 0x24c380832500be 0x31c48588150292 0x38c08a420d903e) (w 0x83610681338266 0x83437e80e30219 0x16ca106c093013e 0x38c0c080c102ba)) (q (w 0x24e049820d00ba 0x30402f87370535 0x664049802f0062 0x65c3c5405f8306) (w 0x6543b5405f80be 0x6cc40d409380be 0x24c02f876b033e 0x206a049c38100bf)))))) (q (q (q (q (q (w 0x1d3c04981a1034e 0x17c3a7828300be 0x24e19287f280bf 0x6163c581850f52) (w 0x43608680e309a1 0x30c3e680e709a1 0x61402e818302ba 0x61402e8183021a)) (q (w 0x39c3b383ee81cf 0x39e0c28183103e 0xc62086c183022d 0x58a0aec247063e) (w 0x57409981850306 0x1ad408680c509a2 0x17c0c180e7013e 0x1dc3e6405f830a))) (q (q (w 0x1ad4268407180e2 0x61408680c300e2 0x31c1f7405f80be 0x134403d87f280e3) (w 0x61203bc1850d6a 0x1bf4071407b8d6a 0x134406081810216 0x17c01781850306)) (q (w 0xe0202fc07b00ee 0x43a02fc05f0126 0x66c3a7407180e2 0x17c0c5876a80ef) (w 0x1ea40d2807680f7 0x17c3b5818500f6 0x1dc0cf881a80ef 0x4c202fc05f0ed6)))) (q (q (q (w 0x12b203bc4df0362 0xc7411f407b925e 0x17b419d80588127 0x132439d849b0232) (w 0x5241b2843f12ae 0x7741538279006a 0xbac2f582470916 0x166287890d0af6)) (q (w 0xb0c381811b046d 0xc5417982a70b82 0xa9c4058059088e 0x16602c8447061e) (w 0x44a060c37b1201 0x38439c40e38426 0x1bbc154843681cf 0xafc32086150e32))) (q (q (w 0x94c354410f8576 0x20642e987a88227 0x64400841339022 0x9141ec415d9282) (w 0x1be20b1c08704a2 0x2d628284d5016a 0x198c3e680b30df1 0x108421f849900aa)) (q (w 0x1e2c25f874e830b 0x64602f80770e02 0xefc49782ad0129 0x1e8c233846b08e6) (w 0x120c02f8813103a 0x25629c818512ae 0x15b417580c1068d 0x206a060c4eb03ee))))) (q (q (q (q (w 0x35440880950322 0x1e204ac18502ce 0x2084363881f06fe 0xd240c28957069e) (w 0x8840fc4079812a 0x1c742328501000e 0x14c41a3841b02a2 0x1b1c107807903ee)) (q (w 0xd3c41084eb09fa 0x255c40f80950692 0x1bb43164007830a 0x204c40e86b30cc2) (w 0x1d2440d40799052 0xe0c51a409580be 0x6564ad858e8323 0x11ca0cbc707111d))) (q (q (w 0x132c2b341998b22 0x21342e7419b89ca 0x7640ef874c834b 0x207a0d3c2a703ba) (w 0x69e00081a70642 0x114a0ecc7ed1281 0x1ec43e1846d0c6e 0x77e0d3803483bb)) (q (w 0x7de0c1815f03c9 0x7e631d812b0e45 0xd1a106c11d0e71 0x20042738a370836) (w 0x69c013851f13ae 0x13402381f68423 0x12c02a815e808f 0x21cc0fc88328097)))) (q (q (q (w 0x7de0d8804a809b 0xf62109c2a50001 0x6bc35042378516 0x1c0c28e880a847f) (w 0x4239861b063a 0x32c26f81830362 0x1a1a122c36b01fe 0xfa41f387bf105e)) (q (w 0x84412287c30f76 0x2dc081802b0052 0x54c1a5424586d6 0x91e2a388b882a7) (w 0x48c3948619050a 0x114c19886a30076 0x85437987390446 0x11cc1f985e30e2e))) (q (q (w 0x418e853512ae 0x40c00984030196 0x19443aa426f816e 0x54c354428388da) (w 0x161412e84670a7a 0xa0c3ae88a3111e 0x1ce422983310e52 0xb7438b82151256)) (q (w 0x176429a895708e6 0xd1c01a837104de 0x100c06583c30836 0xf641c188010906) (w 0x2dc08180270056 0x54e0d3824506d6 0x13c4000831d02c5 0x44c128426f8bca))))))) (q (q (q (q (q (w 0x8b621d822d0227 0xc320b1c4f102c5 0x10ec179801f02ca 0xa418e8163045a) (w 0x4013802b07b2 0x17f422189b304de 0x275c01481530856 0x9c01583d9092a)) (q (w 0x14d41b580b70206 0x6542294153848a 0x22c4444816388da 0x32c29a815302cb) (w 0xac4eb89570806 0x2dc0818245004e 0x1cd4123415386d6 0x5943a084e31492))) (q (q (w 0x1bcc2298729021a 0x11cc1f986cd042a 0x110c220841b05ba 0x32c0a983eb1216) (w 0x9407f89570806 0xe0c400824513ae 0x40c013802b07b2 0x8440d3836b016e)) (q (w 0x2dc081802b0052 0x1494240402586d6 0x114c24683b70a46 0x854202858b0b1a) (w 0x20bc16e84730dfe 0x1eb43dd87bf0f66 0x43626984030f6e 0x60c0d884c50d31)))) (q (q (q (w 0x54e48680cb09be 0x21fc3a9865110f9 0x854229850f02a6 0x13f4086840308e6) (w 0xe0c1a283b10052 0xac013800507b2 0x10bc21484310206 0x3fc0828025016e)) (q (w 0x1004065836b12ae 0x9421483450686 0x11b438340ff816e 0x253c366845309b6) (w 0x2352082c6350c62 0xe0c026810502c6 0x32c18e83d90a6a 0x100c00080270056))) (q (q (w 0x3fc4f183e712ae 0x40c01284290882 0x3e2082c36b016e 0xf6207cc0270056) (w 0x1ed43d987c50322 0xf9c07c89e3020a 0x9c015840301fe 0x11041a2836b0206)) (q (w 0x3e605b80250852 0x3fe06581dd0f69 0x41623682b908a5 0x4943f588a30ff1) (w 0x124c23684a30252 0x10142298331091a 0x4c0658473042a 0xac1ec838301fe))))) (q (q (q (q (w 0x255c07c83e9004e 0x2dc201836b0206 0x21fc08288728057 0x4140158960820b) (w 0x3e41f480ff0196 0x100c1b58957004a 0x9420b890a804b 0xf4c2a9402b834e)) (q (w 0x207cc1c70396 0x3bc05b80f90106 0x13143e840f9804a 0x19cc3eb815d009e) (w 0x3bc07c83d9074e 0x9422c80b70196 0xae1b581310056 0x136026811d02d5))) (q (q (w 0x156402681db0f51 0xc740a681bb00c2 0x140c484030196 0x10b44f1838301fa) (w 0xf644d98001016e 0x2dc1b580fd004e 0xac3628443068a 0x1f42026c02508b2)) (q (w 0x219c4a087f10bee 0x8da030c4c50002 0x17c403087d7074e 0x1844f189b280c3) (w 0x32c02680ef0a6a 0xac36280b7085a 0x161a026c02508b2 0xb742aa85230dfe)))) (q (q (q (w 0x278c34b854d0d96 0xbcc28640618396 0x154c17885550706 0x7cc08c87d10a9a) (w 0x1843f884a50242 0x4ec4a087d70012 0x72c1eb81d103a6 0x3bc3558673039e)) (q (w 0x2dc21684030196 0xdac09880250056 0x2407781d88013 0x243f280b7004a) (w 0x9422c804d04be 0xae43380008013 0xac0e381cb0aa5 0x244eb83a3004e))) (q (q (w 0x260128459016e 0x19cc4a087ed02e5 0x2dc0658063004e 0x11cc30d83d9004f) (w 0x1164109802508b2 0x2ac001402b804a 0x1694520803b052e 0x4c11187390c06)) (w 0x1f3402f88230ae2 0x1f0438887cb1026 0x1c3f30de6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,318542514434637286201323862385303107133462),(3,4766908530817115286564888622915607),(4,8670978636972389810327),(6,1026919682631073931),(7,5132014178744612506526785484234889),(8,657604719695413264),(10,1058470171944542347),(14,1080990919329906854),(15,111611974123661),(17,916177787583101432530488442964),(18,963886332626845847),(19,86446461194137400798994570),(21,8265091718356265058455),(26,132506453704911),(32,777461105199692869803893514289),(33,8670987648569691291822),(34,517963990832963606),(35,5829837739211504050209),(37,914318695823736971),(39,409860003831472150),(43,76473450479738993033724019),(44,1139543211574140983),(47,12214255649),(51,7890565457472423925014783756255249),(56,564568665895151981096338595976),(59,15100985501),(60,511814922321581516404204933545584669294646),(61,129667846659596493592453137),(63,15089945614031377539106),(64,1139531116543705242),(66,1342130966025822218),(68,32040223802813787805122570),(69,3547457),(70,1896078671618916402),(73,8560329705972519321768),(74,1080987068085764150),(75,13208413754460270772294),(81,8080619762471717273746),(82,277328793864097631546246447120),(84,409868250168680467),(88,127008022642823),(90,8338914727845095194738),(92,1058472916428152946),(93,5756041752418271895585),(95,64987511238522682488291475),(96,76473450479741744631734386),(100,70730425516595134570651674),(105,8080196385067437056042),(106,963870386419859479),(109,116009685147786),(113,8596871871564944113798),(115,391843406298734618),(116,1441220604195110944),(118,932356186828890247),(122,8855405529915917942896),(123,968361341193633816),(125,58830449360938),(128,13577312604388663763017),(131,10551893412126692425745),(132,69823804979453883109982342),(135,4126125166683064173642484422404038145540980770),(137,6457126129003991105568),(142,8043618172539943247899),(143,15101239470),(150,118210789040281),(151,1825580289944514897476308764278790),(152,1491096),(153,65893320177534707198853134),(160,1012672735236750122826550542370),(164,132506453704849),(165,125359426797775),(168,124259109585010),(170,1058472919582457970),(171,138550679928953),(172,8707921672962785788108),(174,67705232996282978609143839),(180,1139534962686836850),(182,1115127104275570395223909618900013957127421958),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,10551893411576601034759),(187,131951596798007),(188,7464236255727811469451055304556578),(189,129207784546474),(190,118211392749703),(191,131953610391664),(194,986406528108871734),(196,1008893188151312417),(198,1008919576832491553),(203,1135030266030391389),(204,47834259308566),(205,33853944816855327812714540),(206,284753715345052498618726211606),(209,1085496717980852429),(210,563012083009683516),(211,229),(213,702630269064978460),(214,981902930159935603),(217,15100780689),(225,1630431714076123171),(226,91819019944070),(227,94018043199622),(228,8892389069714046894194),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(235,131953543487632),(236,8264852994036614610977),(239,16174973135),(240,194621209362531),(242,86871888756769),(243,13651113095329265180691),(244,1324087979945549830),(245,1324114368224616454),(247,9297978754050212732982),(248,128657559011467),(250,1040455773166362759),(251,8301949150215586087051),(252,27506087995559712257204246),(253,1035927981128999046),(254,1035927981531652230),(256,4612231007314788188192),(258,9298217486069733376114),(259,7302553858654636807934968194465862),(261,56221766033153742198685836),(262,65893320069447215153930262),(266,3514711),(270,19949416044135956002979846),(271,37783101309056310470500381),(272,1085496717980590253),(273,17594266599438),(274,4464634540575601393696),(276,68916815462319288170643570),(277,1765440743427858438),(279,1053944578930204810),(284,1393961290849851801629038911756614519897735200),(286,1414190210337841178),(287,5792971277609987088523),(288,129206173704365),(289,16980025523),(291,1135030265761988697),(292,1753174),(294,120410617774219),(295,3547447),(304,8412526042863006523531),(306,1139543210299195573),(307,9335137998015349252265),(309,139104395829363),(313,100616455241779),(314,1058470171138973835),(316,132506453811412),(320,11289668611578937106450),(323,500916249596007452945182747866694723108930),(324,99517816004722),(326,1053965468711075873),(327,123615100291544634567647238),(328,16616688732435513717128867459444711430),(332,32989308600346),(333,819754099772031030),(334,58829979639878),(335,2312442299146564760276648040136722),(336,856757880895007686586643243027),(337,299615343119594265006001373200),(338,932356186829086859),(342,1504253408134668358),(345,1008926173902356513),(347,68723436552224),(350,1040445326933483655),(355,126450682748953),(360,4427461800660425834520),(362,8783244030076981202545581972733975),(364,11585073224685896048666),(366,413),(369,262466865186225991416331493382),(370,127008023060630),(371,14698102859),(373,139104060350578),(374,4612231017210795745367),(375,127008023134415),(382,118207567519858),(383,139100368904306),(384,14020088509751536082989),(385,37781108803955435071840278),(386,1630361895557636173),(387,123315045737123898500644930),(388,2068998919981883390543564107759622),(389,86871888822305),(390,138550948626493),(392,76170997645893153972699250),(397,136129065463146919049809389030130734678022),(406,202317723664417),(407,1080966175620202557),(409,2028466290842674116885172300431366),(410,277331515939638287204775952418),(411,194621209395299),(413,159),(414,12617969311018801094687),(415,14794739153262386675778),(421,2515266406971510306941989988876316),(422,109416679050727388246532170),(424,124807925784691),(426,247614002861602096447494873094),(427,12027736546106405347334),(428,70730241085246973819846771),(432,120407060537458),(433,8523413693780991590574),(436,7505387888133931411227947395670043),(437,183),(439,8744783628215493673102),(442,1657386792527667271),(444,14698496147),(446,120410952933523),(451,1044962122311000233),(454,3579064710499651502097),(457,12175256455500821782538),(458,12175328513094859710474),(459,12765561280205473407007),(461,10551929453568162258958),(462,8855491084563197567006),(468,129207314866290),(469,9298167939323516395550),(471,111229698818183583327068231),(474,76171182131349938308202610),(476,1062978719844090062),(477,120410953334898),(478,8855274911783164182555),(479,6510313504),(482,4612231017211802509372),(483,183623744045126),(484,1504245711217672206),(485,183623744045070),(486,183623744012302),(487,9335137998015014060238),(495,7584153648),(496,66528037511216),(498,118210788909194),(502,32438948806682),(504,123155906789409),(505,416),(506,120410080518283),(514,3514715),(516,152),(517,1017931727581429874),(518,1499256),(519,1139544858627047580),(520,1139543212648112304),(521,12470512453668838203410),(523,118211795902578),(524,4888642616122284800380874622828658),(525,120410819158130),(527,117112149532786),(528,120410953375858),(530,118211661160562),(531,120410684416114),(542,960738189015586722443776229393),(543,120410953302130),(549,29319845736439718850330655),(550,8855274911783164182576),(551,1540347076943732806),(552,12617969311018801217558),(555,846853145309220564801958363154),(558,14698496027),(562,8338874179505261527154),(564,122408203798455938494070850),(567,123155503587415),(568,277331515939561726011110653986),(569,428),(571,8892393622247848026330),(573,2176931990524217401358),(575,2434136767347830231678982132613144),(579,37783396492986988374745143),(583,62266394973562410019053594),(584,16108036264),(585,1558295504352788506),(591,1085496717980573866),(596,14430126215),(597,12483493946),(600,123314123386407213708361757),(602,10603651102),(608,1657386792527921249),(609,12987052816778052313120),(610,187),(611,193520556769312),(612,139104395567261),(614,38219138714800128892264596842663231622),(615,123155906494497),(619,9335133493864758403276),(620,12322888965331752706122),(621,193520556802080),(622,15200662114420499284000),(626,194620672491619),(627,15705333875),(628,68723436568618),(629,129208120270962),(630,15705358563),(631,15436898419),(632,15906717873),(637,139104396075196),(638,1058472919313989746),(639,120410953392330),(640,134702188298408),(643,2028436574840827119644608366379039),(645,59485062437019639940397353020015870024),(647,432),(649,517972787932479526),(650,1139539913509036205),(651,127008023109782),(652,37781108803954884980383758),(654,10551803340134145040406),(660,117269494288334069109948482),(661,4612231017761558331496),(662,1103511116020621519),(663,123155503128600),(666,123155906691105),(667,131957033337000),(669,86441553801713007995387935),(670,15200626076826045120544),(673,7600878292668978028559),(679,13355924648406880313355),(685,8265127720761850642528),(686,1139543212648366256),(688,927820696128839695),(692,307042076882487431396084695084),(693,20605305834445075151186452002658992134),(695,1013396237485088799),(696,8634112154473641828406),(699,1040455773166624934),(700,517973337956999210),(703,14698078355),(704,1135039063399170220),(707,202317723697256),(708,1193225992035504769351963476334033625973735442),(710,202317723664432),(711,1585333595798175776),(715,1666451723256750181),(716,129207314391179),(723,139104396075189),(724,1008926169338945623),(725,1103500118286581875),(726,134155586912370),(727,86871620321313),(728,134154512908402),(732,815239504021627016),(733,1711436585663037499),(735,1139534964968824946),(736,517946946456313882),(737,139104664330354),(738,284753715308100463677694885914),(739,9335020892325443477618),(740,104579868404599722252656671),(741,14020088512500852293692),(742,837756402579759239),(743,14020088508102268911676),(745,409860003831472142),(747,1693419988130267224),(749,12987016787981905813536),(750,544999334170386520),(751,1711436585663037500),(752,1711436585662906428),(755,11585118278274758623263),(758,10551929453568162258970),(759,66526963752992),(761,563016481593065532),(762,563013732679901244),(763,37782510941167465194053654),(764,86446239720617418101612558),(765,1062978720179241074),(766,1103499570611110003),(767,12765628834200420999194),(768,62128917250080),(769,63779392733266),(770,2213825479221526577166),(771,14351864145614343323654),(772,8486466158039661658246),(773,14499438098204019736582),(774,14647012050793696149510),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,3449143),(780,193138594659002634868287946758),(781,3514655),(782,3547451),(783,71032952232058840738758770),(786,108203325485551235583762470),(787,3481873),(788,32989308665882),(789,12214992912),(791,129207314800794),(796,927827290380050463),(798,14499591230488700059682),(799,277331515939561726010775109666),(800,14794739135668052885538),(801,14499591248083033849922),(802,98967590600824),(803,120406859243667),(804,3186983),(806,13355924648408021327914),(809,6715326496793754263686),(811,8338896712343852466290),(812,66526963761184),(815,124806650757288),(818,3579064714900315308054),(819,66526963793952),(820,28455182449),(821,53332421484576),(822,963870386016215063),(824,120410818691186),(831,3449209),(832,14430126103),(833,7383693401798483610300883088785451),(834,3219787),(836,26599578080260235488083990),(837,14942313105852063088706),(838,15052993570294320398402),(839,463919145969901590),(840,8892389117548709028058),(841,1035908187906162790),(843,1080944184179867760),(845,10551893412126692392977),(847,120410952908914),(850,118210788843673),(851,118211795402866),(852,4026925088),(856,1585320401255899168),(857,122408351372412926619615298),(858,123705595469969),(859,1040455772629491847),(860,70730646787462470421659686),(861,10551803340134145040398),(862,3579064684661128249366),(863,129207314800787),(864,139104060342387),(865,563003285842886688),(866,981902930495455347),(867,1058473471284658290),(869,80273610948728),(871,3579064684661128249358),(872,1843233),(873,8523382168583599734931),(874,465522895143708307142464802077541291606022),(876,1053922586415644778),(877,563016480385097815),(879,10551974491763392094230),(880,117570471175457090184601610),(881,1062978720179503218),(882,1080950782457413665),(883,1008923976758140986),(885,15100780697),(888,3357573164031870754841),(889,3416427),(890,3481963),(892,120410952876146),(893,139102516641906),(896,15100747921),(897,12215091228),(898,65894353303314524758671559),(901,8634058125027579117706),(902,8855419025868774957083),(903,3416435),(904,3449203),(905,17044175241230),(907,12215107614),(909,8043744286519219970071),(910,1099007517198532722),(912,12765664862997775466522),(914,8412728725739106648178),(915,120410281820299),(916,1080987070233444441),(918,986372986695770134),(919,8043618185727237677083),(920,1414162721943052317),(921,12507189738243388162054),(922,1139544862251368652),(924,17594266632214),(926,16616688715104353277841031299877453839),(927,37782510941182860168790047),(929,131953610063897),(933,13825917006),(934,100067639132328),(944,85772108505116),(948,594245071879327059109264850984),(951,927828394858102817),(952,12765628834200420605963),(954,104576326557677773400432651),(961,12482723895),(964,7018293144695921571928420030791706),(969,123314123386405015691821122),(977,6510280736),(978,8670987639219748421766),(979,131953140301878),(988,9335137998014275821766),(992,420),(995,277331515939638287204440408098),(998,819735405792378934),(1000,837749804301860922),(1001,927821796849270862),(1002,122105197404644304371384354),(1003,981864992377716826),(1005,5792966772361025167496),(1006,131955691208861),(1010,123155906756641),(1012,8634112177563386011744),(1018,203417369329699),(1021,708177871660773688811612012558),(1022,8412728727938667274447),(1025,720662261975318555),(1026,120410953392282),(1027,1585329197751697440),(1028,104576031409769848825667615),(1029,12483739706),(1031,16107618416),(1035,1080987063925014560),(1043,14630469687),(1048,981871589849776161),(1051,67705675772192190578688136),(1057,517946396431958042),(1059,8486322015906839584791),(1061,32040223802816536584192010),(1062,381),(1065,113810057953313),(1069,53332421115933),(1073,8634112156672665083962),(1074,10604478497),(1119,1504255607157899334),(1120,196819561537571),(1121,113813011112078),(1126,1035951067181686880),(1128,1080987066072694873),(1130,86446239720618523519361046),(1131,8264979067335235330075),(1147,3383611),(1150,3481959),(1155,3383667),(1157,125358554341521),(1158,3547423),(1162,1085494518957662409),(1168,14430052502),(1170,1139543212648317130),(1172,968387732895285383),(1173,3514721),(1175,3514703),(1181,3416379),(1184,1008886590141939808),(1195,14362787926),(1196,1008923976489705526),(1197,2892119),(1198,3416445),(1199,15033172023),(1200,15033876576),(1201,14315123807345938333762),(1205,120410952876179),(1211,3416411),(1219,1085494517078286505),(1225,1035930179346415677),(1228,13208413754460270542886),(1230,8633787858466026315806),(1235,3481969),(1241,131956429463696),(1250,15704342583),(1251,13651153631026661179442),(1259,1058466322848465038),(1260,72846488503903778604712080),(1261,1139543212648317098),(1265,139104597450987),(1268,111830102944390724457275474),(1272,16980476085),(1273,11585073225236054728730),(1283,3449191),(1284,1040449725315760270),(1288,851282596235452572),(1309,1292566082363932698),(1310,1053962723422486732),(1311,1080987619922919581),(1328,1139539913509298381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d410e831d1059 0x201a026c5450a7e 0x222409786130962 0x9ec0268845115e) (w 0x169427c81c104fa 0x1c4416e86cd0c06 0x1361f986f30f82 0x1863bd847d1161)) (q (w 0x18427182c70ef1 0xec02687e9098e 0x3bc0c482230e72 0xb7436680cb0026) (w 0x942026c4e70aee 0x71c0e781d104e2 0x9c0008003009a 0x100c06584730c36))) (q (q (w 0xdc41c18483016e 0x15dc20a8399068e 0x139c01583a501b6 0x94210836b0012) (w 0x9420a8035034e 0x9420a890b034e 0x1cd43e24003834e 0x180c29f85b5073a)) (q (w 0xfcc4ce86f307c6 0x15dc00187bd0f76 0xe641d2834701b6 0x1054273802b0706) (w 0x2401284030842 0xdac38b4003834e 0x202c0fc8826804f 0x20640fc88108057)))) (q (q (q (w 0xe0c29a802b8056 0x42401ac2a5063a 0x7f2026c3eb09ce 0xf941f5804d006a) (w 0xc7408481fc806b 0xfc4106404d8052 0xf6402a823f009a 0x3f401a89b300ea)) (q (w 0x100c06583e50052 0x139c05b802706d6 0x116436284430012 0xfc2014c003004a) (w 0xac01ac1830096 0x32c00082a50706 0x1b1422180270806 0xdac012800308b2))) (q (q (w 0x1f0413d808c8097 0x1b6434987d109c6 0x12c1d880ed0f9a 0x1b141a280b70806) (w 0xa42bb800308b2 0xdac00484e7004a 0xe0c0154029898a 0x13142018001054a)) (q (w 0x116401380030196 0x242a025c36b004a 0x12c29a804d834e 0x12e0128029082e) (w 0x1560ae80ef0311 0x15411180630e15 0xc22c80b70196 0x9402580270012))))) (q (q (q (q (w 0x9401484171216 0x69c3fe4003834e 0x7440e9874c8013 0xa61b580b7039e) (w 0xdac01480ef0261 0x7dc1ec4029804a 0xaa023c04703ca 0x110c0238717063a)) (q (w 0x241c183e90296 0x1407e8001054a 0x9422c80030052 0x2dc20180cb06d6) (w 0x256c2284003834e 0xcec0014009898e 0x960d383468007 0x9e2014c1a70295))) (q (q (w 0x69c188402b834e 0x360d3800c808f 0x522025c1a70e49 0x69c1144055834e) (w 0x1d60d3836e80c3 0x3a046c1a704c1 0x69c038400f834e 0x2ae0d380c080e3)) (q (w 0x10cc05687330825 0x1b41a7868f0332 0x2b611187390076 0x30617780030a2d) (w 0x66206dc2c31091 0x10407440ed81c2 0x19c402a40f985f6 0x36c190881281fb)))) (q (q (q (w 0x1a4424840db8fee 0x13ac36384fd041e 0x4161bd802481ff 0x42607f84eb02f6) (w 0xb40e283a70c3d 0x16040ea801d0a6e 0xf9c382402d89d6 0x17ec20f8417005a)) (q (w 0xd0c07f817b02aa 0x812086c4eb0212 0x127c2808533070e 0x13ac2d6810902a2) (w 0x24c2324121821a 0x117c00e8537056a 0x4842c0802d03aa 0x3fc0bd81550bf6))) (q (q (w 0x13ac08481510686 0xf441d6401d821a 0x5ec0aa801d0016 0xc5a00ec4eb01fe) (w 0x90c17083d1147e 0x276c2ba85c30bd2 0x5540848151003a 0x7607f84eb0bf6)) (q (w 0x940d985c3081d 0xb6121837b07fe 0x107c0e38227023d 0xd7401285c30e3a) (w 0x74174802d06ce 0xb607f85730ada 0x15cc01681510209 0xee2016c0ff09d6)))))) (q (q (q (q (q (w 0xb417580938052 0x13ac049402d89d6 0xd141e881588127 0x3fc27586e30126) (w 0x1064174840a8127 0xd140a883b507ce 0x152401684eb0686 0x9207fc01d0126)) (q (w 0x41607f80930782 0xb41a0802b0769 0x3fc00e80930a92 0x4a40b8401d820a) (w 0x1054012402d80d6 0x126c1bc81468127 0x41627f802481ff 0x71a084c5bf0049))) (q (q (w 0x28ec0b7410d884a 0xb94012411f8256 0x117c058810c8243 0x5ec2b986e30742) (w 0x43627585bf0242 0x2c2128657008d 0x1a9c090404789d6 0x71c11380008243)) (q (w 0x4840bd80b1008e 0xc22023c10d09d6 0x11ac01d81250036 0x11411187390332) (w 0x175a01dc0db080e 0x116293850906e6 0xa72086c46d0b1d 0x48606d852906e6)))) (q (q (q (w 0x8c4104873d0d75 0xa64226861b04ee 0x1f9c23987390c52 0x1e7441e87bf1136) (w 0x4a606d86e5065e 0x18a2097c0e710d9 0x20f409dc7390556 0x41908825065e)) (q (w 0x1b943df81430232 0x126409ec13d026e 0x50a0a4c4270287 0xef409440bd817a) (w 0xdfc28d88aa8287 0x169415884e303c6 0x66438786170692 0x100c07083f30f82))) (q (q (w 0xc943df842310da 0x4f431784e7115e 0xe6401287a70292 0xc7441e414b883a) (w 0x52c190882504f6 0x409e849b0292 0x20920a5c13d0932 0x39422f414d86d6)) (q (w 0x1c604c807082a3 0x92c038801f0935 0x30c0d8816102be 0x18cc49d8730803f) (w 0x1efc3ce86e50a3a 0x1c4323801e80e3 0x5dc262883d027a 0xdac412827b01c2))))) (q (q (q (q (w 0x1efc0a484c5107a 0xab41df401f90da 0x193c3c981eb069e 0x1b43d186110c26) (w 0x24bc39c8223024e 0x80c0c980db08e6 0x2843e086170562 0x222c42c889b0fce)) (q (w 0x20f413d814b003e 0x21b40708149098a 0x117a00fc14d0f7e 0x7c211800b01ea) (w 0x2fc061814280e3 0x4f4050807102fe 0x108c05e8149098a 0x60200fc33b003e))) (q (q (w 0xbf2038c1a900fa 0x1d0a03ec86d01ca 0x137c0d8877d06d6 0x418e81288133) (w 0x7c04c870d0142 0x2092050c33b0f7e 0xc8426f818301ce 0x264386807d0002)) (q (w 0x28400f833b0f7e 0xe2c341864c803f 0x7e00f840880fb 0x7c4458193025d) (w 0xcec3df836b104a 0x28607086bc8133 0x222c35e84250d01 0x26419d87bf003e)))) (q (q (q (w 0x222c19d87bf0326 0x54446840bd803e 0x264212801f017a 0x26606d8468803f) (w 0x184205ec0db0c19 0x36c30940bf81b6 0x39e06d82868187 0xcfa07ac0db0695)) (q (w 0x36c345412981b6 0x4f606d8962825f 0x190a0a4c0db0d19 0x36c303414d81b6) (w 0x54e06d860a82a3 0x1aca0acc0db051d 0x36c183415d81b6 0x58e06d86e082c3))) (q (q (w 0x15aa0b2c0db0ad1 0x36c2c4416b81b6 0x5b606d816c82ef 0x11fa0bdc0db0a0d) (w 0x36c3c9417f81b6 0x64606d86188313 0xa420bcc0db02f1 0x36c11c419581b6)) (q (w 0x19e06d80668333 0xc6a0d3c0db0a51 0x36c05641a981b6 0x36e0418696815b) (w 0x216a08ec1670239 0x15bc0f24187830e 0x46c14c41b18a6a 0x27c426685ea8377))))))) (q (q (q (q (q (q (w 0xc7424b841500ea 0x28241b580530272 0x7160418005074a 0x208c02f881d02ed) (w 0x70413b827f0f52 0x1ae40ff86290b82 0xd2400281e303f6 0xa9427780150226)) (q (w 0xc740e2830d0232 0x28241b5805310a6 0x4e409f8083074a 0x18aa089c3a5087e) (w 0x126a0e0c6a904ba 0x1a22089c3a50226 0x20dc33681c588de 0xc340e0880e838f))) (q (q (w 0x125c20d85fd0e6a 0xf9c1f4802907b6 0xe94089836b0016 0x4e409f8853028a) (w 0x71606a81c48053 0xc5c0ea8037038d 0x1344f885eb0e2e 0x255c08188c300ea)) (q (w 0xdc1a284d6806f 0x71e34487b4806f 0x44406a846f0012 0xfac0ef81b90886) (w 0xd2424b8403006e 0x4641d28083054a 0x140058103028a 0xa409c813f10a6)))) (q (q (q (w 0x261b5811312ae 0x1c5c0e284430221 0x77c0f881b912ae 0xe94152834907d6) (w 0x1400581030232 0x44c014813f10a6 0x71a01bc13906d6 0x87c40d41b98cca)) (q (w 0x208c408878b1056 0x100c38b880f01da 0xa40048037092e 0x255c1d282a50692) (w 0x4fc0a2836b0226 0x11bc0dc40098272 0xfa404e811101aa 0x125c207844303ae))) (q (q (w 0x14b42c982410b02 0xd441e0807504a2 0x2400a855102aa 0x255c152834910a6) (w 0x4641d280830c12 0x40c0a2813900a6 0xdac002800b027e 0x161d2849b0226)) (q (w 0x2004c9c51045 0x1afc3d24005800a 0xde400281cb000a 0x229c0bb88b2802b) (w 0x64c2f740298fde 0x22440c987c4806f 0x20e0a8813c80eb 0x18f204ec38f0a9d))))) (q (q (q (q (w 0x3b60f4864b0596 0x1192044c03d0111 0x64c3d5411389d6 0x556134855c828b) (w 0x69a09bc1370939 0x24ac01684c302c6 0x12943f788a70c36 0x71618982648373)) (q (w 0x69a03fc07f0291 0xf2c00d837302a2 0xb40928489078e 0x1e8c23a813c838f) (w 0x11cc30d802d02c6 0x1e840d5879c8397 0x5160a288328357 0xcec0c184df0a69))) (q (q (w 0x1f940d9830a839f 0x73e19d81cf005e 0x1f940e780ef0229 0x3be19d86d10306) (w 0x76208ac423026d 0xfc4077811507ea 0x4de1be83f0822b 0xcc04f808d0001)) (q (w 0xe7c06280c7004a 0x76402e803500a2 0x1f940778183026e 0x1b4408a853507e2) (w 0x316079896a806b 0x3ac0c080510935 0xf241a486a480a3 0x18c239892f05ce)))) (q (q (q (w 0x3dc03881810fa6 0x6840cf80110a5e 0x60c06280ef1282 0x142008c0350da2) (w 0xb0429740518306 0x44028832300be 0x156a008c0350da2 0x4409f81350176)) (q (w 0x3bc01a80c50da2 0xd619585c08023 0x1cac2f383ab0b95 0x168c38a89070c3a) (w 0x11c201827b0b6e 0x121a028c2fb08be 0x39422c811305f6 0xacc0a287e500a2))) (q (q (w 0xcec03a805f0022 0xdec077836d099e 0x14619d86d106d6 0xacc028829d0519) (w 0xcec368818d0022 0x5543ee40518692 0x13ac28886c1064e 0xd2414e828d0772)) (q (w 0x3bc1b682b3031a 0x1b441f8853506f6 0xfea038c0110676 0xa3403883c10ada) (w 0x6341a4836b053a 0x14419d80110566 0x116a028c6d106f6 0x200c01a4071882e)))))) (q (q (q (q (q (w 0x1c606380710306 0x1f94096805f00aa 0x2ee29a83f100ba 0x236046809b0b71) (w 0xe2c0fd85fb0519 0x464029849304a2 0x42c1fd815f0782 0x23404f80310066)) (q (w 0x6343f2818300e6 0x429a83f100ba 0x4b41598473080a 0x3bc0ec80bb0fca) (w 0x1b142018463028a 0x14419d86d108b6 0x76402e80710022 0x51429a83f101de))) (q (q (w 0x1f94028812d00be 0x118a008c33b0da2 0x1f94028801101ca 0x9a008c33b0da2) (w 0x233419640278326 0x9c44582dd0dfe 0xcec29a83eb0182 0x1bac0f240278022)) (q (w 0x4401383e90b5e 0x16dc2dd40118676 0xc630a8148804f 0x177a008c4c50021) (w 0x63c38b4033909a 0xcec14640518c56 0x1ac40e5405d89a6 0x1c616e86cd009e)))) (q (q (q (w 0x128c0e381cb0e71 0x11e4333861b125e 0x1f8c42b860108e6 0x176457805d112e) (w 0x144a039c06d02b1 0xe4a00dc0190036 0x9ec158408d8672 0x27e27583ce8137)) (q (w 0x54205dc12b0d79 0x235c43940c58ee2 0x1c841718170818f 0x11cc202861b0cd6) (w 0x106194804081d7 0x54c03581270e25 0xac416281eb0c96 0x3be287824f04f6))) (q (q (w 0x5440e682f70879 0xb340b980df017e 0x49c36b808b121a 0x1d3c1c6858f0246) (w 0x20543e5881d0a86 0x26e070809a81e7 0x13a07bc04102f5 0x3840ce410b81c2)) (q (w 0x36406f80c2822b 0x1e8c01d866b0312 0x36406f80c4826b 0x1fac203844b034e) (w 0x16a446a87c31162 0x924235846d0dce 0xb7433a80f8818b 0x210207cc3f31276))))) (q (q (q (q (w 0x4de440882b0a76 0x174a09fc0770f15 0x204439781350eea 0x1fd423984051036) (w 0x4d620383f30e1e 0x3842f6803b018d 0x1c3c2cb87f5026a 0x101c23983f30c36)) (q (w 0x256404a403b92ae 0x54e2f68788826b 0x1c6c40d81870f15 0x474124873901c2) (w 0x57e32c882882ab 0x20444ac80f31051 0x17bc2b040f38492 0x11cc30d80f30736))) (q (q (w 0x14643ae41738492 0xe6a0c0c83f0f86 0x5cc16588290ac2 0x1c5c12484730c36) (w 0x384003881482e7 0x1e2c0c38818800f 0x129c161879e8307 0x25840c18827077e)) (q (w 0x59c1f880010642 0x60e0c1881a830f 0x88c23a806d0105 0x20fc26181cb0f46) (w 0x1cbc35888350f9e 0x24ac063812b024a 0x20e239861b005a 0x99c26489f10cbd)))) (q (q (q (w 0x72a092c56d079e 0x20d441f88110986 0x67e239892b0d62 0x22c43d181630241) (w 0x186c01688a31052 0x172422f412188e6 0x1f444b41a19046 0x72c03ec6f709e6)) (q (w 0x48426181a102c6 0x24ac35883bf033e 0x32c239861b005a 0x206a0d0c1c30e72) (w 0x6844b041a78586 0x20c09281530492 0x25dc1e185830bb2 0x11cc30d83f30de6))) (q (q (w 0x202a0a9c1870642 0x6e441541a18256 0x1ce41df8197094a 0x6e64b0819788e6) (w 0x54e19081530342 0x21fc0d0c2c31031 0x54e1908153038f 0x9c176823d0335)) (q (w 0xa341c2812500ea 0x101c09588090926 0x9241598145099e 0x160c28181530022) (w 0x25dc49d81870786 0x40b383f312ba 0x4960cf8832804f 0x4f41c580a902a1)))))))) (q (q (q (q (q (q (q (w 0x186c016881d1046 0x58c03e415388e6 0x1284261815300e2 0x24ac35883bf0242) (w 0x1b439c802d0386 0xb6239861b02e2 0x20c39c812512c2 0x70c2ec85830642)) (q (w 0x9c04f83f30de6 0x20a03ec0010786 0x1f419081b90642 0xd341c3407d8002) (w 0xe2c299826d0002 0xbfc264828d00c2 0x6c400883c3013e 0x20e0b383f30de6))) (q (q (w 0x59c26786db12c1 0xc8404fc0110492 0x1f404180750002 0x9e013818702ce) (w 0x1d643f836b0341 0xc844084027804e 0x1022041c2c300fb 0x1c043a841258dd6)) (q (w 0x4740838409030f 0x9c239861b024a 0x66e3808408823b 0xfe42a1419f8ac2) (w 0x419083c30586 0x9c1e185d3033e 0xbec4f9411d823a 0x6c20d0c8291172)))) (q (q (q (w 0x9c0b3811d07f2 0x4763808130804f 0x9c03a41b98a86 0x3840238248804f) (w 0x2dc08141cb8196 0xbe08b8111005e 0xea05bc2c31029 0x140c3a580c107ce)) (q (w 0xea081c36b004e 0x92201dc5030182 0x4ac36741118182 0x73e1618958822f) (w 0x10f416682f70fa9 0x22c0e8c151017e 0x4343a786d700ca 0x36406f811707d6))) (q (q (w 0x67440d881d0f96 0x1d2a045c1cf022a 0x456013810d86d6 0xdac40541178182) (w 0x7241448168833b 0x88413a86b700c2 0x5a606084eb04ce 0x16c410a8959089d)) (q (w 0x2c105866f01c2 0x14c02482db023e 0xf541288217045e 0x13c40f689870692) (w 0x1bec2f2806105e6 0x170c0aa81c50992 0x4ac1f383e303be 0x5a40608249033a))))) (q (q (q (q (w 0x4541b58167064e 0x284415400b8206 0x206a024c2471122 0x17dc4b040618e7e) (w 0x4ac024806101c2 0x45c124819d07ce 0x1d41b581150016 0x63437586388017)) (q (w 0x9c1f581670ede 0x2e00581670362 0xf412d81630c1d 0x174c02782f705ea) (w 0x9ec31483ed02f6 0x228c3f58829116a 0x11e43d140278256 0x1f9c44d804980e2))) (q (q (w 0x1860058027104a 0x13d42e881e70665 0x22fc3fa81650982 0x117c1a48403053a) (w 0x32c124825708c6 0x24bc37f870f00da 0x17bc23c847507c2 0xfcc2e9804f077e)) (q (w 0x184300847305ba 0x65c00580270bb2 0xdac405874b0256 0xdac0e3836b12c2) (w 0x1c61b5880e80c3 0xb0c2a140a18016 0x174c08ac19b0207 0x1841b5880b004e)))) (q (q (q (w 0x1d41b5874b0016 0x45e12e84dc80c3 0x20ca08fc0c10dcd 0xf0c01d41558f46) (w 0x55201dc36b00c2 0x17bc088411f823e 0xec43f887302ab 0x14ec09f403b80c2)) (q (w 0x243417c80c10492 0x6741f4850f0382 0xec1b580610142 0x17a01dc36b038e) (w 0x514063836b006a 0x18601d819302ce 0x2863a887010ed9 0x4fe41886b50ee5))) (q (q (w 0x63c050812b0069 0xdac02f88270316 0x44201ac03b00c2 0x209201dc04f01c2) (w 0x222c1b580618092 0x226c3f3883d10b2 0x28600588b510fa 0x1a420487010eb5)) (q (w 0x20f443e80a10ba6 0x482050c00b10b2 0x4463f588290396 0x100c0a9880900b9) (w 0x924023845f0386 0x10e408884c30bde 0x1b4300866b0bb6 0x1b3402780cb0ba6)))))) (q (q (q (q (q (w 0x2584239840505ba 0xdac40583f30de6 0x1d2c00580350142 0x1761b581c706d6) (w 0x202c2e98115033d 0x17602e836b00ea 0x1d601a801d023e 0xc05d80470e51)) (q (w 0x222c41284650396 0xdac02e800b003e 0x4ac01a84eb003a 0x394023400380ea) (w 0x20a40e5804e8017 0x11e03a803506d6 0x18ac3ed81af001d 0x60c08b80cb1056))) (q (q (w 0xb0c16e804f0d86 0x2e44ac89610262 0xb0c09887cd0016 0xc03a836b003a) (w 0x17413a86b7008e 0x1e8a001c03509d6 0x2005c81b12b2 0xec41440038006)) (q (w 0x924085800a801f 0x6741b5805d0182 0xee04380da8017 0x13c17c80d902ed) (w 0x1f2c03b88230f16 0xb0c16582cd103a 0x3c06082490256 0x174001819d0016)))) (q (q (q (w 0x17bc124400386d6 0xdac00181c68017 0x3e09f82b28007 0x7601a801d12c1) (w 0x1b2425e81e10609 0x2fc06184350dba 0x5d4404809f00d6 0xa3406482a10e26)) (q (w 0x6340a280c70fb2 0x17c0708865029e 0x854287890d0492 0xfcc3798473080a) (w 0x64c368801102ce 0xdac00e80350a06 0x219400780030326 0x3e001818b02ce))) (q (q (w 0x15ba008c19312c1 0x440b3886507d2 0xe001800f06d6 0x1262007c4b309b5) (w 0x104401289e30882 0x12dc2f9401d84d6 0xd6420878d061a 0x1f1a011c4e50045)) (q (w 0x25742ef85e10596 0x169c3a640478c66 0x27641b5826704c6 0x176000826b0ada) (w 0x3c310823300b5 0x24ac0b182d70122 0x19f409388f70c4e 0x60430286750cf6))))) (q (q (q (q (w 0x9ec23d82fb01d2 0x20a43ae85611172 0x55a02dc1670fd6 0x16e02d805f856e) (w 0x186c03ac16300cd 0x10415d866f0c1e 0x1952043c25904aa 0x21a042c085017e)) (q (w 0x22e413d8181024e 0x1fac414875d0ac2 0x1ea043c1671146 0x1ee2878473121a) (w 0x1f32048c16702e6 0x2c422f84230b32 0x27c16580f2813f 0x1a6c35d80cb0f16))) (q (q (w 0x1d3c12a8259008e 0x160c29c80030f96 0x16dc0ce82fb06d6 0x16c04381570586) (w 0x14e41b5819d00ba 0x17402d80870206 0x16e29c836b033a 0x214440a80f910bd)) (q (w 0x6741b5853900b6 0x16e1b5896100ba 0x402ec2670c89 0x892043c82900b2) (w 0x144422d881b12b2 0x157414d85210a2a 0xb0c000826904ce 0x169c2da8441010e)))) (q (q (q (w 0x9ac1fb802513c6 0x228c29c80f8810f 0x8a04fc8291172 0x4a423686dd0d5a) (w 0x130c257807902ba 0x19fc49585cb001e 0x19e433e890712ba 0x16dc40e86750cee)) (q (w 0x29411d80328047 0x8c16580e90412 0x1f2c41582fb0b6e 0x14e42418503103a) (w 0x674043809f0586 0x160c1b5805b011e 0x25841b5874b0006 0x1874020402386d6))) (q (q (w 0x1fac414817b0a1e 0x175426040339146 0xf8437f825702ca 0xefc16e847908ea) (w 0xdac019880f0c02 0x17640ce80230a72 0x3e445c4041821a 0x20aa02dc8a31052)) (q (w 0x1e616187cb02f2 0xb7423c84750dfe 0xdac02d880f0c02 0x1040ce80230a72) (w 0x1061b589608047 0xdc12440238046 0x20fc01180030752 0x3c0c440379066))))))) (q (q (q (q (q (q (w 0x1ce403686cd02b2 0x22e411187a305ba 0x1c2f788a30fd6 0x2ac1d4824906d6) (w 0x21e01b80230006 0x96c035806d02d9 0x27e0bd822304ae 0x228c3f58829116a)) (q (w 0x92400385ef0143 0xc043836b016a 0x10401b802309d6 0xdac05a800a806f) (w 0x13ac01b885d109e 0x52011c0030046 0x561d18001057a 0x1b02011c0030046))) (q (q (w 0x1bac0a340378ada 0x117c126857f0ca6 0xd1420a84990952 0x169c02e40878056) (w 0x1bac3cf405980b2 0x22e416083030efe 0x38413d800100b2 0x166124883f1052)) (q (w 0x17342ca80b301c5 0x56c50881b70146 0x110422283f90932 0xdc4f185a70bd6) (w 0x11a02ec4df0ada 0x5c423d825504b2 0x16dc1fc85430e9e 0x46c16187cb1056)))) (q (q (q (w 0x1dc2c1830d0e06 0x21c02c819d00ba 0x59c00180230a72 0xcc41f404786d6) (w 0x4740e0403390ba 0x1663c5882505f2 0x16202ec7010e8d 0xcc40582c300ee)) (q (w 0x8c29c836b008e 0x106c05c81128067 0x1ce2023c02b0ce2 0x284161878b0236) (w 0x1c023880b00ee 0xdac27580b50492 0x1d2c01180030066 0x1e001801506d6))) (q (q (w 0x56091806d01dd 0x1c011c1930081 0xdac08e80508067 0x1e019800702ce) (w 0xce41f86671065 0x27cc0d085f31055 0x143c30e87030236 0x1e4400a878a808f)) (q (w 0x1ce411187f50f3e 0x116c06584030dbe 0x1c44239861b08c6 0x1c9c04940158f82) (w 0x1cc2028c1390932 0x20fc414879f04f6 0x9ac0498a3c80b3 0x11c16181ee80db))))) (q (q (q (q (w 0x187402c830d006a 0x245403640358a1e 0xd4005804789ce 0x1874001896100b2) (w 0xd6003836b0a1e 0x864052808f0121 0x5ec27482090576 0x20a444788b904f6)) (q (w 0x160c45187eb107e 0xdac00380090e96 0x21e161881080db 0xc0440e87cb0545) (w 0x55c2db82c30596 0x17c16e872b00f6 0x1d2c004806d010e 0xdac2c18003008e))) (q (q (w 0x6bc0174009800e 0xd0c221813107fa 0xbe1358a3d06b2 0xbc03685ef034d) (w 0xdac01a80090492 0x26003800302ce 0x108c1af80510d95 0x9240fa845f08c6)) (q (w 0x16404f80cb01c2 0x20fc41488b50002 0x139c45187eb10ba 0x1fa017c50f0c3a) (w 0x34260829309ea 0x1b040f685550afa 0x105412887f5004a 0x126c24b80530806)))) (q (q (q (w 0xab41c1806301fe 0xd241af88bf079a 0x1bfc2818167002a 0x1f043888473125e) (w 0xb7436685db0872 0xab2006c60104a6 0x130200ac3b7075e 0x3d201ac4f509ee)) (q (w 0x120c2ec800d029e 0x180436685db0872 0x1e416e86ff006a 0x13741248001002a) (w 0x176c300843908da 0x1b3427380030986 0x11cc49782dd0dfe 0x25843a58007101e))) (q (q (w 0x241b5802f010e 0x2601180070006 0x1adc06586d30d95 0x15dc0f183630562) (w 0xb5a006c829000a 0xafc0b682f70432 0x17b41cd81270032 0x187400682490136)) (q (w 0x143c13d861b0c2e 0xdac41484730f82 0x228c3f5883f1162 0x1e00384e70006) (w 0x1c1b5815512c1 0x4ea003c0230012 0x1582004c11b05f2 0x17b41cd811901fa)))))) (q (q (q (q (q (w 0x11cc30d83bb0492 0x59c26780070006 0x922006c36b1052 0x32c00ac0e10df2) (w 0x217400688b5013e 0x1fac45180070006 0x20a441f8167099e 0x24414400d86d6)) (q (w 0x11ac1ab84568033 0x56439686950d5e 0x17b400981190246 0xd8412486cb01c2) (w 0x11cc060861b042a 0xf0c00280190f3e 0x223c1b58829001a 0x59c3f584cf107e))) (q (q (w 0xc00384830a06 0x661618184801b 0xc00c800b0019 0x25841b5800d000e) (w 0xe1b5801106d6 0x1e11180730e71 0x1c06e80d70185 0x1c040048542801b)) (q (w 0x202c09887030d76 0xdac00184730c36 0x461b5800300ee 0x1f2c14a80a702ed) (w 0x24398851d103a 0x1aa438182090236 0x1874239861b061a 0xf9c00840198a1e)))) (q (q (q (w 0xfa40e0402f8006 0x1dc3c5882505f2 0x4c43758702808f 0xbc0ce80470012) (w 0x1b44001836b0022 0xdac40840038006 0x2054397802c8023 0x441b588191036)) (q (w 0x13bc1e783f30de6 0xbe2c185d90006 0x11e277832100ad 0xa62028c2f90375) (w 0x110417984990232 0x1f401b89e30bd6 0x15b402b89db042e 0xde017800309de))) (q (q (w 0x15e416682d302ed 0x17a42f282f30aaa 0x167c13f82770b6a 0x15c451e84030b4a) (w 0x207441487cb1046 0x1c44008836b1042 0xbc13580370f82 0xbe3c180118006)) (q (w 0xbc4f185b501a5 0x13bc4ed83cf042e 0xb2017c0110006 0x257c15388270256) (w 0x1bcc15387830e96 0x138c456402d87e6 0x100c2d282c3138a 0x9ec3e08711147a))))) (q (q (q (q (w 0xbc016826b0f06 0x160c2ec80030022 0x20fc02380868023 0xf443dc402f8006) (w 0x24941d181ad004a 0x92201bc4ef0346 0x20a440c80370116 0x11c27789250746)) (q (w 0x100c1e88460806f 0x10140b784930196 0xb7c124866f0c36 0x276c10b812b0b8a) (w 0x9ec27789250706 0xe8c0178037104e 0x4400184ef124a 0xde1f18104805f))) (q (q (w 0x3ec29f80a902d5 0x11e02785d3002e 0x6a41bb844902fd 0x1e8c2188509018a) (w 0xe441ec81df0692 0x281c37980470706 0x18c00b861b080a 0x138c3e083f30cd6)) (q (w 0x22c42e9804f08e6 0x228c3f5887f115a 0x14e2c1800302ce 0x14fc1cb83b7008d) (w 0x7a4324813c80db 0x144c28482cd0a4e 0xf640ef83490862 0x1bcc03683830712)))) (q (q (q (w 0x10140318017140e 0x174c02787c107e6 0x220c447888708e6 0x160c3f488731112) (w 0x142424289e880db 0xf641a486670cb2 0x1c4437980470706 0x1f041f9866b140e)) (q (w 0x208c2b8813300c6 0x14c1b588211032 0x1764001816700da 0x67401780110b06) (w 0x17641618052808f 0x674023802f0022 0x86c166816c80a7 0x174c421801b0432))) (q (q (w 0x1f64441888f110e 0x14c43980c71112 0x6740178003008e 0xd240468206808f) (w 0x2f41ec86e90d3a 0x364031803f02a2 0x117439c817101be 0x160c1c180370492)) (q (w 0x1fac45184830786 0x1f0450384730c36 0x864087882880a7 0x1c4402980fb081a) (w 0x22c427187c1140e 0xc45187eb115a 0x14e13585830bb2 0x77a036c36b1045))))))))) (q (q (q (q (q (q (q (w 0x16aa039c119100a 0x14fc2aa85e513e2 0x1ce4065836b0ae2 0x1b6036800b00e6) (w 0x1b41c180370015 0xfcc37982c304d6 0x67402380530006 0xda2008c011005e)) (q (w 0x44020402f8232 0xde1b588288023 0x176c261847501cd 0x207404a8825008f) (w 0x41908821102a 0x1b3400885d9006e 0x14e00182dd0dfe 0x9e43f802710b9))) (q (q (w 0x4402982a70586 0x36407540538082 0xf417b808480db 0x20a442185c101ae) (w 0x4ac2e9801706d6 0x59c3f5887f11aa 0x142a039c4730c36 0x12842ce859b008a)) (q (w 0xf41cb849307da 0x101416e871f007e 0xfe3e08a0708e6 0x2a431186850729) (w 0x1b401f819100de 0x13c3358117002e 0x1cbc41285230ba6 0x208440e87cb1032)))) (q (q (q (w 0xdac161800305ba 0x14c02083c300e6 0xfe0ce85390022 0x419080f71051) (w 0x20fc3f588a310ba 0x20a2027c50f0c3a 0x85c421806d8642 0x10c1d1855308ba)) (q (w 0x14e4277883f009e 0x11d423c80e6809f 0xb7401986010dfe 0x14e42ec883d106a) (w 0x20e4008803f009e 0xb0c41040338006 0xd4023860080e7 0xc8403980b7008f))) (q (q (w 0x14e42ec80710002 0x1b34008803f009e 0x1c600182dd0dfe 0xd241248729089d) (w 0x1a5c4eb8929092e 0xe8c002814b0076 0x13bc19080428077 0x210c08c862e80f3)) (q (w 0x148c2c3407b9042 0x85c01d807900f6 0xe8c2a585530aaa 0x1bfc10a80710086) (w 0x13bc01982dd08e6 0xc008803f009e 0x9c41f40338082 0x17640168824804f))))) (q (q (q (q (w 0x1a016c0330022 0x4f40a480ed02c6 0x274284830506a6 0x138c0de825704b6) (w 0x18941f084750a46 0xd430085db00e6 0x130c4058053005a 0x1b341b5874b004e)) (q (w 0x1f0450382dd0dfe 0xc00883f30de6 0x86c15f816c800f 0x174c06e88430432) (w 0x22c446a88290256 0x59c45187eb10fe 0x642013c4730c36 0xf6401c83830152))) (q (q (w 0xd2403183c30e16 0x15c409980970036 0x208c41087cb1032 0x45c3e08a0702ce) (w 0xdac4058027101e 0xc01982dd000e 0x202c01382c30022 0x1e020803306d6)) (q (w 0xc1425d800d0d91 0x176c21c8009013a 0x217440b882909c6 0x1fac45688b1116a) (w 0x3b2006c2dd0d9a 0x25c12b825b0042 0x20742b8862507be 0x281c29188c11046)))) (q (q (q (w 0x203c03982c30f82 0x17641b5880b001a 0x4401983f30de6 0x3600384830006) (w 0x100c24b83990e69 0x9ec2d085a50b6a 0x22b4458882909c6 0xd5200dc7c10e22)) (q (w 0x199c2188479060a 0xf0c02687a30bde 0x15c431280970042 0x1bcc411881d0e9e) (w 0x1cc16e811707e6 0xb0c00187c1140e 0xdac405801b101e 0xc0088033001a))) (q (q (w 0x17b4124400d800e 0x419084631036 0x25c39c83490196 0x223c443888b005e) (w 0x343f488891066 0x281c38886f3000e 0x11cc3e083f30c36 0x1e00180110066)) (q (w 0x11c2006c4710bbd 0xb2c2ef87cb059a 0x16dc161800f05f6 0xdac02d805f02ae) (w 0x1cac3668583033a 0x3e29c800705ba 0x17842ef82cd0669 0x16dc17d82b70596)))))) (q (q (q (q (q (w 0x20cc3ec888f1122 0x1c16e872b001e 0x1b2007c5830a72 0xdac0ab401181f2) (w 0x9e23c81788037 0xb742ee86ff08ea 0x20f442088390b6e 0x22e2016c7cf107e)) (q (w 0x3e401b401b8036 0x1f2c013402f9146 0x12bc40782c30bba 0xb7410080730dfe) (w 0xbc1b585b705f6 0x1c001802d0036 0x3e020800f0a72 0x9e32e815d077d))) (q (q (w 0x2bc01382c30501 0x1c4416580450b42 0xb743e0871f140e 0x20e443185b70c06) (w 0x9e41a883f1082 0x1502016c0070035 0x292017c2190abe 0xaec093860f00ea)) (q (w 0x419088290342 0x18743798209005e 0x143c1f982b70c36 0x22b4458847309c6) (w 0xb42c188a30fd6 0xc003800f004e 0xb2c166800c805f 0xadc100872b0966)))) (q (q (q (w 0x363f182fb05ba 0x20743e580450061 0xb3418085711042 0x12cc25782c30596) (w 0x3438f872b140e 0xbec16e87c10402 0xb4017836b0b6e 0x1c00780270b06)) (q (w 0x4040b0400d8006 0x22d42e781410aae 0x228c3f588ad1162 0xb616e872b0dfe) (w 0xbe45787e30331 0x22ac3b484e30089 0x12bc11d802f078a 0xb2c10085df0966))) (q (q (w 0xadc104802d0b6e 0x1cac503801b05f6 0x3416e87c10e3e 0x3c0038003004e) (w 0xc1421a8030801b 0xb2c02283010412 0x1cac50386f30be6 0xbec15b86030e3e)) (q (w 0x16dc16e87c107e6 0x220c44788871122 0x1fa444488330fb2 0xc003800f001a) (w 0x86411d8540800f 0xdac03b8058801b 0x3e003850f0c3a 0x6e3cc86eb0ef1))))) (q (q (q (q (w 0x94c08c801d08ed 0x85c2b686a90532 0x20c27d82f313b6 0x1c00184ef00ae) (w 0x2fc0328170803b 0x19c06780cd032a 0x9e0e6860f014a 0xc3437582cf0f01)) (q (w 0x14401e884a805b 0x1e0437587a10ff6 0x1aa416582cf059a 0x59c239861b005a) (w 0x14e400e88a71082 0xaa00ec007001e 0x41c2fc81190102 0x1daa015c6eb00d2))) (q (q (w 0xf9c3c8402f8642 0x1bac38087470056 0x4239861b005e 0xbcc00382c3059e) (w 0xc8403b402b85f2 0x674015800e805f 0xc619087028057 0x2fc190881d0399)) (q (w 0x8c401e801704fe 0x147435d8731037e 0x11cc30d803100a2 0x1aa4000850f0c3a) (w 0xc616682cb0586 0xc4000802f000d 0xae007819d0056 0x46c398827f0051)))) (q (q (q (w 0xb343c086eb0f42 0x187401682cb059e 0x7401588410a1e 0x163200ec00f000e) (w 0x1bfc014c5230652 0x3c00e883d05ba 0x61a015c0031072 0xac35484ab04ba)) (q (w 0xae00e8007107a 0xb3c3be80290ef1 0xbe3758798805b 0xbc3758029065d) (w 0xb7437f82f9005a 0x14404486ba8053 0x1d82016c4730c36 0x95c3a2802d0366))) (q (q (w 0xb2c3be877704ba 0x172016c2cd059e 0x212017c79d04ba 0x8c401e801704fe) (w 0x147435d8731037e 0x1874239861b00a2 0x1bac01740318a1e 0xa4354802d0062)) (q (w 0xc00e800f0a72 0x8aa014c02b000e 0x8631e80970042 0x1e143cb84e30c4a) (w 0x281c19789930f36 0x1bac16682c30f82 0xbdc17a82f90812 0x18940068020805b))))))) (q (q (q (q (q (q (w 0x1ddc3b2877909c6 0x224a010c77b0efa 0x50c0bb81e30c4a 0x18c13f800104a2) (w 0x1cc401881bf042e 0xbc08d80510d76 0x281c239861b02ce 0xb2c287861d0f82)) (q (w 0x1bac3548253059a 0xb2c16782cd0042 0xa401686a90586 0x7400780070056) (w 0xfcc37987c1140e 0x954013400f8006 0x1dfc16483f90eba 0x824018879f0dd6))) (q (q (w 0x228c3f5883f056e 0x76239861b0b06 0x177c16684b908e1 0xc343c686a90be6) (w 0x17643e784ab0dd6 0xb2c2db872b0b06 0xb740038539003a 0x14844604021801e)) (q (w 0xedc00d85950c7e 0xc416785550476 0x17cc2ef82530412 0xb2c01082fb056e) (w 0x1cac503801d0b6e 0x3c00182dd0f82 0x6e29c80070b06 0x7610482c9004d)))) (q (q (q (w 0xa9c08d82d905a1 0x1dfc37580190f3e 0x1874379800d003a 0x143c1f982090c36) (w 0x22c415b847309c6 0x228c3f588ad107e 0x3c2ec80070006 0x1902006c01b0b06)) (q (w 0xc3432d85df0abe 0xb0c16686eb0502 0x1f3c41a85d90956 0x1c4416585a1015e) (w 0xb743e086030e56 0x762db883b10c6 0x62010c7e30c7d 0x102401086eb06d6))) (q (q (w 0xb2c2ef83b70476 0xadc2f9872b0412 0x16dc2c185d905ba 0x6c006801d05f6) (w 0x360078003000e 0x445185390021 0xdd42844011907e 0xc142de81490a4a)) (q (w 0x138c0d285f50282 0x82400888b10aae 0xadc4d388fd0dea 0x20fc45a82fb0cd2) (w 0x4645187eb115a 0x26644e381e304e5 0x4b422f83490806 0x73404c824901e2))))) (q (q (q (q (w 0x12ac16685630aca 0x1c4429582cb1016 0x17743e08523140e 0x20d43e78839107a) (w 0x4940d540198b6e 0x6e15b85d90062 0x180c02284350ed1 0x6c2ab88ab09c6)) (q (w 0xb2c2ef83b70476 0x1c7c3958a070412 0xb743e082b70be6 0x4400c82fb0b6e) (w 0x3c001800d000e 0x362e3804c800f 0x21fc161836b0e5d 0x2172007c19d0256))) (q (q (w 0x20a407080ad03be 0x1fac24180010642 0x97429e4011915a 0xcf41cd81890322) (w 0x56400083211052 0x217400286cb0026 0x228c091812709b2 0x186c16e83830fd6)) (q (w 0x62398215125e 0x22d40008125111d 0x100c20d82490022 0x1e7c24c869f06c2) (w 0x46c08c88ad08ba 0x434f800a8003 0x1c0078119033a 0x1dc4b040018006)))) (q (q (q (w 0x46c000836b0e06 0x1542b04001833a 0x1bc43bf85c70ba6 0x1e7c070824910fe) (w 0xdac39c88290012 0x1e7c2e381df1172 0x21fc378877f0012 0x20a439c80e10492)) (q (w 0x5b2002c8b906d6 0x5ec035825b04ae 0x1940b182d48017 0x2172007c7390a1e) (w 0x2c007875d001a 0x1dfc1248005116a 0x1bc407080dd0f3e 0x20a439c85d30012))) (q (q (w 0x1fac45c887f06d6 0x67400080071146 0x1de43808758800b 0x170c02a400b910e) (w 0x3616189e30a86 0x206441185ff1029 0x4623284030586 0x101417e800d09da)) (q (w 0x11cc30d81710196 0x130c36a400d8e72 0x1ac40d89590cd6 0x1f2c40a8701069e) (w 0x17b42478847103a 0x34124871b01aa 0x85416e86cd02ce 0x11cc30d8171002e)))))) (q (q (q (q (q (w 0xc003836b0e72 0xd6c3538024801b 0x742009c46307ba 0xfac3a7401980ca) (w 0x36440e87cb0032 0x3400982490bda 0x186c0658171002e 0xb7423987390cea)) (q (w 0x21f2006c00706d6 0x4e3f3889b00c2 0x1f7c410804910f1 0x1b340098047006a) (w 0x4e3a582dd0dfe 0x5c416181b91035 0x4200dc4730c36 0x11cc065840505fa))) (q (q (w 0x4629c84ed0e72 0x4412485ed0269 0x186c00d84d30026 0x1c001836b08e6) (w 0x40ce8005001a 0xe400c81908023 0x209400f869701ae 0x5c1e187e71136)) (q (w 0x1d64353804c8027 0x2984084401b8196 0x45c00d809709c2 0x5f41a4835b0026) (w 0x281c16e867508c6 0x11cc30d81710f82 0x4a00dc7390196 0x1d62009c0cb02fa)))) (q (q (q (w 0x1dc43eb401d809a 0x188c19b806f0072 0x53420184250dba 0x11d423c845f025e) (w 0x7404b84f30cb2 0x118c01283490766 0x10141e1817d1242 0x5c3e08a0708e6)) (q (w 0x4c16e81170196 0x1c00d84ed0b7e 0x440ce8005001a 0x5c416e86750e72) (w 0xc1b584730c36 0x11b40af401b8002 0x1400d82490bda 0xdac239861b0002))) (q (q (w 0x344007800a8037 0x1ce444987df1042 0x2e239861b02e2 0xfb200ec04b1035) (w 0x3c1578191007a 0x25c279801d01ae 0xf0c23183491332 0x148c46080170196)) (q (w 0x11cc30d81710026 0x281c39c82dd0cea 0x1d3a005c00b0f82 0x20743e58019036a) (w 0x17b406c896109be 0x6c005824901aa 0x19d430d8171002e 0xdac16e84730e72))))) (q (q (q (q (w 0xc0b3800d0022 0x140ce8001000e 0x12426f88908007 0x22043f788a710be) (w 0x1d7c35381af009a 0x9243d080190f02 0x4dc00480d701a2 0x186c065836b1056)) (q (w 0x11cc39c80170cea 0x1fbc44085d305ba 0x1c0028003114e 0x2042001c19d0002) (w 0x160658007002a 0x2606580151051 0x1d3c38085ef1035 0x36440e87cb0032))) (q (q (w 0x1be412480d50bda 0xc0b380050012 0x32c16e8675000e 0x11cc30d8171002e) (w 0xe000836b0e72 0x177a002c13b1051 0xa7a004c4f909ee 0xa6439c82cb014e)) (q (w 0x4002813b0c52 0xb74104872b0012 0xdac0ce82fb056e 0x8c000c0070006) (w 0xc36880008007 0xe19d84b50003 0x4001836b0f51 0x4c50676)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h32 h55 h59 h61 h95 h96 h97 h104 h108 h110 h124
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4026 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z971 18),(R u104 Z2063 104),(R u63 Z3272 63)⟩,⟨⟨Z341,Z4132,Z341,Z341⟩,Z1256,Z2249,Z3620⟩,⟨Z563,Z1509,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),Z2805,Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1053,Z2102,Z3372⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R u82 Z1322 82),Z2330,Z3680⟩,⟨Z628,(R u127 (R u95 Z1597 95) 127),Z2647,Z3859⟩,⟨(R u32 Z797 32),Z1888,(R (R Z2934 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4064,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R u98 Z2151 98),Z3491⟩,⟨(R Z483 u2 2),(R u32 (R u28 Z1400 28) 32),(R u63 Z2388 63),Z3737⟩,⟨Z660,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 (R u98 Z1943 98) 104),Z2991,Z3978⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4114,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,(R (R Z2220 u108 108) u123 123),Z3574⟩,⟨Z531,(R u95 Z1474 95),Z2488,Z3784⟩,⟨(R Z720 u110 110),Z1781,Z2763,Z3918⟩,⟨(R u82 (R Z916 u66 66) 82),(R u104 Z2042 104),(R Z3200 u61 61),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4030 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 (R u18 Z981 18) 28),Z2077,Z3318⟩,⟨⟨Z346,Z4136,Z346,Z346⟩,Z1271,Z2285,Z3637⟩,⟨(R u28 Z581 28),(R u32 Z1514 32),(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨Z782,Z1860,(R Z2881 u55 55),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,(R Z2112 u97 97),Z3417⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u28 Z1343 28),Z2337,Z3688⟩,⟨Z633,(R u32 (R u28 Z1617 28) 32),Z2664,Z3868⟩,⟨Z808,Z1898,Z2947,Z3964⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4099 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),Z2170,Z3498⟩,⟨(R Z510 u66 66),(R u32 (R u28 Z1406 28) 32),(R u63 Z2396 63),Z3749⟩,⟨Z667,Z1746,Z2736,Z3897⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1980 u40 40),Z3010,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,Z1218,Z2226,Z3589⟩,⟨Z544,(R u95 Z1484 95),Z2513,Z3793⟩,⟨Z726,Z1792,Z2778,(R Z3922 u23 23)⟩,⟨(R Z938 u23 23),(R u104 Z2046 104),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4034,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1009 82),Z2088,Z3325⟩,⟨⟨(R Z377 u40 40),Z4140,(R Z377 u40 40),(R Z377 u40 40)⟩,Z1282,(R Z2300 u61 61),Z3644⟩,⟨(R (R Z614 u92 92) u108 108),Z1536,Z2623,Z3837⟩,⟨Z786,Z1872,(R u104 Z2897 104),Z3949⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,(R u18 Z1077 18),Z2117,Z3460⟩,⟨⟨(R u65 Z440 65),(R Z4160 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),Z2342,Z3716⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2679,Z3876⟩,⟨Z816,(R Z1903 u97 97),(R (R Z2961 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),Z2192,Z3519⟩,⟨Z518,(R u28 Z1418 28),(R u63 Z2402 63),Z3760⟩,⟨Z674,Z1764,(R (R Z2750 u119 119) u125 125),Z3902⟩,⟨(R u82 Z902 82),(R u104 Z1985 104),Z3085,Z3986⟩⟩,⟨⟨⟨Z328,Z4123,Z328,Z328⟩,(R Z1234 u96 96),Z2231,Z3596⟩,⟨Z548,(R Z1498 u125 125),(R Z2539 u97 97),Z3801⟩,⟨(R Z748 u31 31),Z1799,Z2783,Z3929⟩,⟨Z953,(R u104 Z2053 104),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,Z2094,Z3335⟩,⟨⟨(R u104 Z392 104),Z4144,(R u104 Z392 104),(R u104 Z392 104)⟩,(R u28 (R u18 Z1299 18) 28),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3661⟩,⟨Z618,(R Z1548 u96 96),(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨(R u32 Z793 32),Z1880,Z2920,Z3955⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,(R u18 Z1088 18),(R u34 Z2128 34),Z3465⟩,⟨⟨(R u65 Z449 65),(R Z4167 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1391 u92 92) u123 123),Z2349,Z3722⟩,⟨Z653,(R u34 Z1719 34),Z2700,Z3881⟩,⟨(R Z827 u96 96),(R u34 Z1924 34),Z2968,Z3974⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,(R u32 Z1199 32),Z2211,Z3553⟩,⟨Z525,(R (R Z1470 u31 31) u61 61),Z2458,Z3765⟩,⟨Z698,Z1770,Z2756,Z3912⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),Z3177,Z3999⟩⟩,⟨⟨⟨Z333,Z4127,Z333,Z333⟩,Z1247,Z2240,Z3616⟩,⟨Z557,(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u95 Z756 95),(R Z1824 u40 40),Z2793,Z3934⟩,⟨Z964,(R u104 Z2057 104),(R u63 (R u32 Z3268 32) 63),(R Z4022 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4027 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u28 (R u18 Z972 18) 28),Z2064,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z342,Z4133,Z342,Z342⟩,Z1259,Z2276,Z3632⟩,⟨Z564,Z1510,Z2594,Z3828⟩,⟨Z777,Z1852,Z2859,Z3940⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4045,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1058,Z2103,Z3384⟩,⟨⟨(R u1 Z415 1),(R Z4149 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1323 82),Z2331,Z3682⟩,⟨Z630,(R u127 (R u95 Z1598 95) 127),Z2652,Z3860⟩,⟨Z804,Z1892,(R (R Z2935 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4081,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R u98 Z2152 98),Z3493⟩,⟨Z486,(R u32 (R u28 Z1401 28) 32),(R u63 Z2390 63),Z3739⟩,⟨Z663,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z2997,(R Z3979 u124 124)⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,Z1212,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3575⟩,⟨Z539,(R u95 Z1475 95),Z2499,Z3787⟩,⟨(R Z721 u110 110),Z1789,Z2767,Z3919⟩,⟨Z917,(R u104 Z2043 104),(R Z3201 u61 61),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4031 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z985 18) 28),Z2080,Z3319⟩,⟨⟨Z347,Z4137,Z347,Z347⟩,Z1274,Z2294,Z3639⟩,⟨Z593,(R u32 Z1515 32),(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨(R u32 Z783 32),Z1866,(R (R Z2883 u40 40) u55 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4049,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1070,(R Z2114 u97 97),Z3445⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u28 Z1344 28),Z2338,Z3697⟩,⟨Z634,(R u32 (R u28 Z1618 28) 32),Z2665,Z3873⟩,⟨Z810,(R Z1899 u97 97),Z2958,Z3965⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2174,Z3500⟩,⟨Z512,(R u32 (R u28 Z1407 28) 32),(R u63 Z2398 63),Z3756⟩,⟨Z668,Z1751,(R (R Z2747 u119 119) u125 125),Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u40 40) u55 55),(R Z3013 u124 124),Z3983⟩⟩,⟨⟨⟨Z315,Z4119,Z315,Z315⟩,Z1224,Z2228,Z3591⟩,⟨Z545,(R u95 Z1485 95),Z2525,Z3794⟩,⟨Z729,(R Z1794 u97 97),Z2779,Z3923⟩,⟨(R Z940 u23 23),(R u104 Z2047 104),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4036,Z88,Z88⟩,(R u82 Z1012 82),Z2089,Z3327⟩,⟨⟨(R u104 Z383 104),Z4141,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1288,(R Z2302 u61 61),Z3649⟩,⟨(R (R Z615 u92 92) u108 108),Z1545,Z2624,Z3840⟩,⟨(R u32 Z787 32),Z1874,(R u104 Z2901 104),Z3951⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R u18 Z1082 18),(R u34 Z2119 34),Z3462⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1379 95),Z2343,Z3718⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),Z2680,Z3877⟩,⟨Z818,Z1905,(R (R Z2964 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R Z2193 u59 59),Z3521⟩,⟨Z519,Z1464,Z2435,Z3762⟩,⟨Z681,Z1765,(R (R Z2752 u119 119) u125 125),Z3908⟩,⟨(R u82 Z903 82),(R u104 Z1988 104),(R u28 Z3087 28),Z3994⟩⟩,⟨⟨⟨Z329,Z4124,Z329,Z329⟩,Z1235,Z2233,Z3613⟩,⟨Z551,Z1500,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R Z749 u31 31),(R u34 Z1801 34),Z2787,Z3930⟩,⟨Z961,(R u104 Z2054 104),(R u63 Z3265 63),(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,Z2096,Z3337⟩,⟨⟨(R u104 Z398 104),Z4145,(R u104 Z398 104),(R u104 Z398 104)⟩,(R u28 (R u18 Z1302 18) 28),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3663⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),(R Z2643 u119 119),Z3848⟩,⟨(R u32 Z794 32),Z1881,Z2922,Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u34 Z2132 34),Z3467⟩,⟨(R u65 Z450 65),(R u32 (R u28 Z1395 28) 32),Z2354,Z3726⟩,⟨Z654,(R u34 Z1720 34),Z2706,Z3882⟩,⟨(R Z828 u96 96),(R u104 (R u98 Z1932 98) 104),Z2969,Z3975⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4111,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1200 32),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3559⟩,⟨Z528,(R (R Z1471 u31 31) u61 61),(R Z2459 u40 40),Z3769⟩,⟨Z700,Z1777,Z2757,Z3914⟩,⟨(R u82 Z910 82),(R u104 Z2039 104),Z3194,Z4000⟩⟩,⟨⟨⟨Z334,Z4128,Z334,Z334⟩,Z1248,Z2241,Z3617⟩,⟨Z558,(R u32 Z1504 32),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R u95 Z758 95),(R u104 (R u98 Z1826 98) 104),Z2794,Z3935⟩,⟨Z967,(R u104 Z2058 104),(R u63 Z3269 63),(R Z4023 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4028 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),Z2065,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z344,Z4134,Z344,Z344⟩,Z1265,Z2281,Z3633⟩,⟨Z565,(R u32 Z1512 32),Z2597,Z3829⟩,⟨(R u32 Z780 32),Z1854,Z2872,Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1059,Z2106,Z3385⟩,⟨⟨(R u1 Z417 1),(R Z4150 u124 124),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2332,Z3684⟩,⟨Z631,(R u127 (R u95 Z1599 95) 127),Z2653,Z3861⟩,⟨Z805,Z1893,(R (R Z2938 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u98 Z2163 98),Z3495⟩,⟨Z497,(R u28 Z1403 28),(R u63 Z2392 63),Z3741⟩,⟨Z664,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R u82 (R u65 Z859 65) 82),Z1971,Z2998,Z3980⟩⟩,⟨⟨⟨Z302,Z4116,Z302,Z302⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z542,Z1478,Z2511,Z3789⟩,⟨(R Z722 u110 110),Z1790,Z2768,Z3920⟩,⟨Z926,(R u104 Z2044 104),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4032 u23 23) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z2083,Z3321⟩,⟨⟨Z348,Z4138,Z348,Z348⟩,Z1277,(R Z2297 u61 61),Z3641⟩,⟨(R Z612 u92 92),(R u32 Z1516 32),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z784,Z1867,(R (R Z2884 u40 40) u55 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,(R Z2115 u97 97),Z3451⟩,⟨⟨(R u1 Z424 1),(R Z4156 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u28 Z1349 28),Z2339,Z3703⟩,⟨Z637,(R u32 (R u28 Z1623 28) 32),Z2670,Z3874⟩,⟨Z812,(R Z1900 u97 97),(R (R Z2959 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4104,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),Z2185,Z3503⟩,⟨Z513,(R u32 (R u28 Z1412 28) 32),(R u63 Z2399 63),Z3758⟩,⟨Z670,Z1754,(R (R Z2748 u119 119) u125 125),(R Z3900 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u40 40) u55 55),(R Z3015 u124 124),Z3984⟩⟩,⟨⟨⟨Z318,Z4120,Z318,Z318⟩,Z1227,Z2229,Z3593⟩,⟨Z546,(R u95 Z1487 95),(R Z2537 u97 97),Z3799⟩,⟨Z735,(R Z1795 u97 97),Z2781,Z3924⟩,⟨Z950,(R u104 Z2051 104),(R (R Z3228 u110 110) u125 125),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4038,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1021 u92 92),Z2091,Z3328⟩,⟨⟨(R u104 Z386 104),Z4142,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u28 (R u18 Z1290 18) 28),Z2320,Z3651⟩,⟨(R (R Z616 u92 92) u108 108),Z1546,Z2636,Z3841⟩,⟨(R u32 Z789 32),Z1875,(R (R Z2907 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4057,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z3463⟩,⟨⟨(R u65 Z446 65),(R Z4163 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,Z2344,Z3719⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R Z2697 u124 124),Z3878⟩,⟨Z821,(R u34 Z1910 34),Z2965,Z3972⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1196 32),(R Z2195 u59 59),Z3524⟩,⟨Z522,(R Z1468 u31 31),Z2448,Z3763⟩,⟨Z694,Z1768,Z2753,Z3909⟩,⟨(R u82 Z906 82),(R u104 Z1991 104),(R u28 Z3091 28),Z3996⟩⟩,⟨⟨⟨Z330,Z4125,Z330,Z330⟩,Z1236,Z2235,Z3614⟩,⟨Z554,(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),Z2788,Z3931⟩,⟨Z962,(R u104 Z2055 104),(R u63 Z3266 63),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u23 23),Z2097,Z3339⟩,⟨⟨(R u104 Z399 104),Z4146,(R u104 Z399 104),(R u104 Z399 104)⟩,(R u28 (R u18 Z1303 18) 28),(R (R Z2327 u110 110) u125 125),Z3665⟩,⟨Z622,(R u127 (R u95 Z1594 95) 127),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z795,Z1886,Z2932,Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u34 Z2134 34),Z3488⟩,⟨(R u65 Z452 65),(R u28 Z1398 28),Z2355,Z3733⟩,⟨Z657,(R u34 Z1723 34),Z2719,Z3883⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z2971,Z3976⟩⟩,⟨⟨⟨Z275,(R Z4112 u124 124),Z275,Z275⟩,(R u32 Z1202 32),(R (R Z2218 u108 108) u111 111),Z3560⟩,⟨Z529,(R Z1472 u61 61),(R Z2460 u40 40),Z3773⟩,⟨Z702,Z1778,Z2761,(R Z3916 u124 124)⟩,⟨(R u82 Z912 82),(R u104 Z2040 104),(R Z3198 u61 61),Z4004⟩⟩,⟨⟨⟨Z335,Z4129,Z335,Z335⟩,Z1251,Z2242,Z3618⟩,⟨Z559,Z1506,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u95 Z762 95),(R u98 Z1828 98),Z2799,Z3936⟩,⟨Z969,(R u104 Z2059 104),(R u63 Z3270 63),(R Z4024 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4029 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),Z2076,Z3317⟩,⟨⟨Z345,Z4135,Z345,Z345⟩,Z1268,Z2283,Z3635⟩,⟨(R u28 Z571 28),(R u32 Z1513 32),Z2604,Z3830⟩,⟨Z781,Z1855,(R (R Z2880 u40 40) u55 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,Z2109,Z3395⟩,⟨⟨(R u1 Z420 1),Z4151,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,Z2333,Z3686⟩,⟨Z632,(R (R u95 Z1600 95) u96 96),Z2655,Z3866⟩,⟨Z807,Z1894,Z2946,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4095,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R (R Z2166 u108 108) u110 110),Z3496⟩,⟨Z498,(R u28 Z1404 28),(R u63 Z2394 63),Z3745⟩,⟨Z665,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z3896⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u40 40) u55 55),Z3001,(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z305,Z4117,Z305,Z305⟩,Z1215,Z2224,Z3582⟩,⟨Z543,Z1481,Z2512,Z3791⟩,⟨Z724,Z1791,Z2776,Z3921⟩,⟨Z937,(R u104 Z2045 104),(R (R Z3225 u125 125) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4033 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z2086,Z3323⟩,⟨⟨Z353,(R Z4139 u124 124),Z353,Z353⟩,Z1280,(R Z2299 u61 61),Z3642⟩,⟨(R Z613 u108 108),Z1535,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u32 Z785 32),Z1868,(R Z2885 u40 40),Z3947⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,Z1074,(R Z2116 u97 97),Z3458⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1355,Z2341,Z3706⟩,⟨Z643,(R u32 (R Z1630 u31 31) 32),Z2673,Z3875⟩,⟨Z814,(R Z1901 u97 97),(R (R Z2960 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4105,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R Z2191 u59 59),Z3505⟩,⟨Z517,(R u32 (R u28 Z1413 28) 32),(R u63 Z2401 63),Z3759⟩,⟨Z671,Z1763,(R Z2749 u119 119),Z3901⟩,⟨(R u82 Z901 82),(R Z1984 u55 55),(R Z3017 u124 124),Z3985⟩⟩,⟨⟨⟨(R Z323 u23 23),(R Z4122 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1230 u96 96),Z2230,Z3595⟩,⟨Z547,Z1490,(R Z2538 u97 97),Z3800⟩,⟨(R Z747 u31 31),(R Z1796 u97 97),Z2782,Z3928⟩,⟨Z952,(R u104 Z2052 104),(R u63 Z3235 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,Z2093,Z3333⟩,⟨⟨(R u104 Z388 104),Z4143,(R u104 Z388 104),(R u104 Z388 104)⟩,(R u18 Z1297 18),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3654⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1547 u96 96),(R (R Z2641 u119 119) u123 123),Z3842⟩,⟨(R u32 Z791 32),Z1877,Z2912,Z3953⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u34 Z2125 34),Z3464⟩,⟨⟨(R u65 Z447 65),(R Z4165 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1384 95),Z2345,Z3721⟩,⟨Z651,(R u34 (R u1 Z1669 1) 34),(R Z2699 u124 124),Z3880⟩,⟨(R Z824 u96 96),(R u34 Z1922 34),Z2966,Z3973⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),(R Z2196 u59 59),Z3546⟩,⟨Z524,(R (R Z1469 u31 31) u61 61),(R Z2456 u40 40),Z3764⟩,⟨Z695,Z1769,Z2755,Z3911⟩,⟨(R u82 Z907 82),Z1997,(R Z3092 u59 59),Z3998⟩⟩,⟨⟨⟨Z331,Z4126,Z331,Z331⟩,Z1242,Z2236,Z3615⟩,⟨Z556,(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u95 Z753 95),(R u34 Z1813 34),Z2789,Z3932⟩,⟨Z963,(R u104 Z2056 104),(R u63 Z3267 63),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4043,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u23 23),Z2100,Z3341⟩,⟨⟨Z400,Z4147,Z400,Z400⟩,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z625,(R u127 (R u95 Z1595 95) 127),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u32 Z796 32),Z1887,(R (R Z2933 u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4063 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R u34 Z2137 34),Z3489⟩,⟨Z455,(R u32 (R u28 Z1399 28) 32),(R u63 Z2385 63),Z3735⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),Z2990,Z3977⟩⟩,⟨⟨⟨Z287,Z4113,Z287,Z287⟩,(R Z1205 u23 23),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3561⟩,⟨Z530,(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3774⟩,⟨(R Z719 u110 110),Z1780,Z2762,Z3917⟩,⟨(R u82 Z914 82),(R u104 Z2041 104),(R Z3199 u61 61),Z4005⟩⟩,⟨⟨⟨Z340,(R Z4131 u124 124),Z340,Z340⟩,Z1254,Z2247,Z3619⟩,⟨Z561,Z1507,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u95 Z767 95),(R u104 (R u98 Z1837 98) 104),Z2802,(R Z3938 u124 124)⟩,⟨Z970,(R u104 Z2060 104),(R u63 (R u32 Z3271 32) 63),(R Z4025 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
