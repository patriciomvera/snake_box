import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (lf 8265006124671490523280) (lf 106115557138589) (lf 9224444023324234301610)) (node (node (lf 25840603750411) (lf 113260167282716) (lf 25840603750411) (lf 25840603750411)) (lf 129205167038635) (lf 129206509461643) (lf 68727597867123)) (node (node (lf 954862087519248530) (lf 136351119769646) (lf 954862087519248530) (lf 954862087519248530)) (lf 62125695639569) (lf 8855446076609772716176) (lf 1139548161054703836)) (node (node (lf 121508719730837) (lf 1876070) (lf 121508719730837) (lf 121508719730837)) (lf 35737953443865) (lf 139103053717661) (lf 3309875))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 1441187618913386528) (lf 139104127639757)) (node (node (lf 113810124955787) (lf 113260301500446) (lf 113810124955787) (lf 113810124955787)) (lf 3288702989) (lf 15906480331) (lf 9298276040563618513076)) (node (node (lf 17044376608787) (lf 113262583201856) (lf 17044376608787) (lf 17044376608787)) (lf 132504104607913) (lf 1745045) (lf 3350935)) (node (node (lf 87971601793166) (lf 131957099724906) (lf 87971601793166) (lf 87971601793166)) (lf 106115288604825) (lf 123709823778976) (lf 3522881))) (node (node (node (lf 1812062219) (lf 15369109520) (lf 1812062219) (lf 1812062219)) (lf 11745419399) (lf 1876169) (lf 16040714415)) (node (node (lf 82209907429036952849072136) (lf 1335363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 16040714383) (lf 136905641238713)) (node (node (lf 102815008792731) (lf 16107044931) (lf 102815008792731) (lf 102815008792731)) (lf 16308986035) (lf 14832853147) (lf 3244315)) (node (lf 53328528777241) (lf 138001260109995) (lf 7047274595) (lf 3178841))) (node (node (node (lf 9887797121270329483274) (lf 119856968712216) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 12416524425) (lf 15638077641) (lf 1085498367919390896)) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (lf 1071953480082833550) (lf 123709085573321) (lf 9298289549712696230074)) (node (node (lf 8043618172539944263818) (lf 15369715802) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 16443154611) (lf 68725987057693) (lf 3309861)) (node (lf 123705863954577) (lf 68723570860061) (lf 9150666052578913616040) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 1138823) (lf 1138823)) (lf 811043) (lf 139101174472861) (lf 68727060930667)) (node (node (lf 43433863667727) (lf 10469818396) (lf 43433863667727) (lf 43433863667727)) (lf 129204361715851) (lf 1053955576194228362) (lf 68727597867061)) (node (node (lf 1253401) (lf 113262180548666) (lf 1253401) (lf 1253401)) (lf 97318524526737) (lf 16309198995) (lf 9335178535360133824700)) (node (node (lf 8117414157133615939724) (lf 16108003440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953526453) (lf 9298167940976811344028) (lf 3359035))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (lf 1876137) (lf 106115557105825) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 15369224222) (lf 113811198697607) (lf 113811198697607)) (lf 11611234445) (lf 15906611405) (lf 991347)) (node (node (lf 50029725442067) (lf 15369502784) (lf 50029725442067) (lf 50029725442067)) (lf 8855301943827497320616) (lf 66526963769417) (lf 3547567)) (node (node (lf 18144022470681) (lf 133057014022256) (lf 18144022470681) (lf 18144022470681)) (lf 9150449853405299277976) (lf 123709823778976) (lf 3227973))) (node (node (node (lf 9597722763) (lf 133050571571216) (lf 9597722763) (lf 9597722763)) (lf 3825541159) (lf 125358554317000) (lf 1657386792527921200)) (node (node (lf 114910844559497) (lf 15033172003) (lf 114910844559497) (lf 114910844559497)) (lf 97318524510351) (lf 53331750412361) (lf 136905574121656)) (node (node (lf 102814874558603) (lf 119860592590926) (lf 102814874558603) (lf 102814874558603)) (lf 1482805) (lf 1126020867820175514) (lf 3490077)) (node (lf 35736342700049) (lf 1126003273486450858) (lf 1908841) (lf 3391835))) (node (node (node (lf 95118293049483) (lf 10201382936) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 58829979639883) (lf 7852679267)) (node (node (lf 1220755) (lf 102266258800686) (lf 1220755) (lf 1220755)) (lf 26941189365777) (lf 123709085573265) (lf 1711436585663037532)) (node (node (lf 51129237069837) (lf 133055537627226) (lf 51129237069837) (lf 51129237069837)) (lf 12685058197) (lf 139103322218715) (lf 3309863)) (node (lf 123705863938201) (lf 68723839311917) (lf 1630362445917470794) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (lf 1859747) (lf 9298023808194401697964) (lf 68727060930605)) (node (node (lf 113809185431691) (lf 136349911810076) (lf 113809185431691) (lf 113809185431691)) (lf 8633859947400709554314) (lf 5436448843) (lf 136905641320661)) (node (node (lf 48932092846103) (lf 15369453626) (lf 48932092846103) (lf 48932092846103)) (lf 132503030849705) (lf 16309248147) (lf 3162371)) (node (node (lf 17044242358287) (lf 16644874360) (lf 17044242358287) (lf 17044242358287)) (lf 12953526425) (lf 53332555800657) (lf 3522875))) (node (node (node (lf 110510650499207) (lf 10939924496) (lf 110510650499207) (lf 110510650499207)) (lf 1026919682631073954) (lf 106115490054304) (lf 8855504637150434525356)) (node (node (lf 7600842263877932630150) (lf 133051511095326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 15906250925) (lf 1695823) (lf 8121131113)) (node (node (lf 32437673615371) (lf 133053792796736) (lf 32437673615371) (lf 32437673615371)) (lf 63225878454323) (lf 1794139) (lf 3457297)) (node (node (lf 18144022437905) (lf 138554706460786) (lf 18144022437905) (lf 18144022437905)) (lf 1414163272303001626) (lf 827491) (lf 3162443))) (node (node (node (lf 10403045515) (lf 86871619387416) (lf 10403045515) (lf 10403045515)) (lf 7046897705) (lf 13826064518) (lf 132507192107185)) (node (node (lf 7674638247921714299016) (lf 835619) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 131403519221903) (lf 62128917192781) (lf 16980599003)) (node (node (lf 120407194820755) (lf 13825261646) (lf 120407194820755) (lf 120407194820755)) (lf 4094107701) (lf 68725987057755) (lf 3440927)) (node (lf 88521357631641) (lf 1548349) (lf 66528037642313) (lf 3244381))) (node (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 120410416455883) (lf 138005152948403)) (node (node (lf 15944596496403) (lf 119858445107246) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622097) (lf 132505178579089) (lf 139105067245789)) (node (node (lf 85837127663781805736230924) (lf 15369764960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12349489318) (lf 139103053766861) (lf 3359023)) (node (lf 106113677861009) (lf 106115557187757) (lf 131407546245347) (lf 3391851)))) (node (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 434217) (lf 35738222010417) (lf 110016824881924623227781164)) (node (node (lf 96217938927759) (lf 95668115193886) (lf 96217938927759) (lf 96217938927759)) (lf 3288703019) (lf 5436448781) (lf 139104933028053)) (node (node (lf 101165338624136) (lf 133053390143546) (lf 101165338624136) (lf 101165338624136)) (lf 106114751766673) (lf 5973385237) (lf 3227907)) (node (node (lf 88521357615247) (lf 16107044966) (lf 88521357615247) (lf 88521357615247)) (lf 16711622809) (lf 1585320401323032608) (lf 3375425))) (node (node (node (lf 900812294115631238) (lf 9664225296) (lf 900812294115631238) (lf 900812294115631238)) (lf 10846892702916925472774) (lf 811075) (lf 16175194319)) (node (node (lf 1187857) (lf 12482723875) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 183623744045070) (lf 8121032761)) (node (node (lf 50031738707979) (lf 14630469699) (lf 50031738707979) (lf 50031738707979)) (lf 12148170899) (lf 1558296054712582170) (lf 3424531)) (node (lf 53328528793617) (lf 103916399648923) (lf 1876195) (lf 3457359))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 15637749927) (lf 7047159881) (lf 132507057660081)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 131403384938639) (lf 101553901283135817486237712) (lf 16846315707)) (node (node (lf 120409073868947) (lf 136353267253326) (lf 120409073868947) (lf 120409073868947)) (lf 93091568025198314593337364) (lf 68725987057749) (lf 3178789)) (node (lf 88521357598865) (lf 68723839311931) (lf 136905372803241) (lf 3440993))) (node (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (lf 102816082665643) (lf 120410282221707) (lf 16846315699)) (node (node (lf 99516339658901) (lf 11677777966) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 132506252353681) (lf 139104664527069)) (node (node (lf 121508719730843) (lf 133055940280416) (lf 121508719730843) (lf 121508719730843)) (lf 1458342) (lf 123709890928797) (lf 3522863)) (node (lf 7084274890716363292816) (lf 139100906021045) (lf 131407411962027) (lf 3244397))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 548871) (lf 548871)) (lf 319523) (lf 139101174472885) (lf 9224435015574619766954)) (node (node (lf 43432789794827) (lf 119857237147676) (lf 43432789794827) (lf 43432789794827)) (lf 129204227498123) (lf 129207314768011) (lf 68727329415253)) (node (node (lf 17044108140563) (lf 138550143057966) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446929) (lf 1794261) (lf 1139548161054703804)) (node (node (lf 6936696433977169445004) (lf 15704342629) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524816023593) (lf 139103053652125) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 1441187618644951072) (lf 139104127639725)) (node (node (lf 113811198697611) (lf 119857371365406) (lf 113811198697611) (lf 113811198697611)) (lf 7315365933) (lf 14832771277) (lf 9150688575524852891828)) (node (node (lf 17044376608779) (lf 119859653066816) (lf 17044376608779) (lf 17044376608779)) (lf 132503030800529) (lf 16443482325) (lf 3416479)) (node (node (lf 10738720910) (lf 133056611369066) (lf 10738720910) (lf 10738720910)) (lf 136902151184553) (lf 15101296800) (lf 3547567))) (node (node (node (lf 2885902347) (lf 9664512016) (lf 2885902347) (lf 2885902347)) (lf 783718705347707014) (lf 1745101) (lf 1080995317913600174)) (node (node (lf 88520417992845) (lf 13825761358) (lf 88520417992845) (lf 88520417992845)) (lf 1360113478899384334) (lf 1071971074416656526) (lf 16712106216)) (node (node (lf 120407194837147) (lf 16241279043) (lf 120407194837147) (lf 120407194837147)) (lf 16308920467) (lf 121510733373595) (lf 3277083)) (node (lf 35736342732817) (lf 138001260109979) (lf 7047274535) (lf 3211609))) (node (node (node (lf 86321394720907) (lf 123155503644696) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 14027399305) (lf 1085498367650955440)) (node (node (lf 10109040946669330530323) (lf 16644333688) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1071952929991475342) (lf 132505178595529) (lf 2072701)) (node (node (lf 8043618171440365453450) (lf 14630568026) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 12685090997) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 123708011454623) (lf 35738221977629) (lf 1925227) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 139100905971869) (lf 62129722712141)) (node (node (lf 81605370723237347941498886) (lf 128653330300956) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 129205167022219) (lf 1053962173263995018) (lf 112434528969722038816768052)) (node (node (lf 31337759301653) (lf 119859250413626) (lf 31337759301653) (lf 31337759301653)) (lf 132503030849709) (lf 1990875) (lf 1139544861982818492)) (node (node (lf 8117414155484147122316) (lf 16241279077) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12416622745) (lf 9298167940976811278492) (lf 3391803))) (node (node (node (lf 1368199) (lf 83572547584016) (lf 1368199) (lf 1368199)) (lf 1482925) (lf 106115288670369) (lf 132507057627309)) (node (node (lf 113811198828687) (lf 10604036126) (lf 113811198828687) (lf 113811198828687)) (lf 15906218155) (lf 14832738445) (lf 991335)) (node (node (lf 50031738724379) (lf 12885737536) (lf 50031738724379) (lf 50031738724379)) (lf 8855234388183685070992) (lf 53332287234073) (lf 3383707)) (node (node (lf 18144022470673) (lf 136355548954736) (lf 18144022470673) (lf 18144022470673)) (lf 1531963) (lf 106994141352965631956762658) (lf 3260741))) (node (node (node (lf 10403029131) (lf 136349106503696) (lf 10403029131) (lf 10403029131)) (lf 7046766631) (lf 1695945) (lf 1657386792527724592)) (node (node (lf 114910844690577) (lf 15033720928) (lf 114910844690577) (lf 114910844690577)) (lf 131403519221931) (lf 62128917192783) (lf 16712007864)) (node (node (lf 120407060603019) (lf 123159127523406) (lf 120407060603019) (lf 120407060603019)) (lf 3825639475) (lf 1810525) (lf 3522845)) (node (lf 53328528744465) (lf 1126003273486450842) (lf 66528037642343) (lf 3473755))) (node (node (node (lf 112710479093899) (lf 128653061865496) (lf 112710479093899) (lf 112710479093899)) (lf 32438747504683) (lf 58829979607051) (lf 7852679219)) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 132505178595473) (lf 1711436585663037500)) (node (node (lf 51131384569883) (lf 136354072559706) (lf 51131384569883) (lf 51131384569883)) (lf 16443220149) (lf 123709890977949) (lf 3326247)) (node (lf 106113677893777) (lf 68723839311901) (lf 1630362445917470762) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 368675) (lf 9298010295745849426076) (lf 68726792233005)) (node (node (lf 87420906365063) (lf 138548935098396) (lf 87420906365063) (lf 87420906365063)) (lf 8633913990596238000266) (lf 6241755211) (lf 136905641320629)) (node (node (lf 828750302635262088) (lf 12483084346) (lf 828750302635262088) (lf 828750302635262088)) (lf 106114751783057) (lf 133055538430098) (lf 3187075)) (node (node (lf 1288047087694594070) (lf 16912449637) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 16711688377) (lf 53332287299617) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 95667175669776) (lf 110511187370119) (lf 110511187370119)) (lf 1368103) (lf 106115489988768) (lf 9298226494919463764140)) (node (node (lf 7600842271574581174410) (lf 136350046027806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12684992653) (lf 183623811194954) (lf 8121131097)) (node (node (lf 50029859659787) (lf 136352327729216) (lf 50029859659787) (lf 50029859659787)) (lf 63225878437907) (lf 51133398212635) (lf 3490065)) (node (node (lf 35736342749209) (lf 138555109113976) (lf 35736342749209) (lf 35736342749209)) (lf 1414163272302936090) (lf 860261) (lf 3342667))) (node (node (node (lf 11476787339) (lf 10200834072) (lf 11476787339) (lf 11476787339)) (lf 11879653543) (lf 1646665) (lf 132507192074449)) (node (node (lf 7674638256168252850316) (lf 1335398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96218744414351) (lf 62128917192777) (lf 16980598971)) (node (node (lf 102815008776331) (lf 128656685744206) (lf 102815008776331) (lf 102815008776331)) (lf 3825639445) (lf 53332555816989) (lf 3473695)) (node (lf 88521357631633) (lf 35738222026805) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 112711552868493) (lf 138548666662936) (lf 112711552868493) (lf 112711552868493)) (lf 58827026554891) (lf 129206509478091) (lf 16443662563)) (node (node (lf 29138736029715) (lf 123156980039726) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 132506252353737) (lf 139105067245757)) (node (node (lf 103914654638235) (lf 15033221216) (lf 103914654638235) (lf 103914654638235)) (lf 1507506) (lf 121510733389981) (lf 3408175)) (node (lf 123705863905425) (lf 106115557187741) (lf 131407546245291) (lf 3457387)))) (node (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (lf 434221) (lf 35738221944865) (lf 139104396091627)) (node (node (lf 113810124972175) (lf 102265185058846) (lf 113810124972175) (lf 113810124972175)) (lf 4094009387) (lf 7315628109) (lf 139104933028021)) (node (node (lf 101165808427144) (lf 136351925076026) (lf 101165808427144) (lf 101165808427144)) (lf 132504104607917) (lf 7852433429) (lf 3260675)) (node (node (lf 87971601793166) (lf 16241279078) (lf 87971601793166) (lf 87971601793166)) (lf 106115288703129) (lf 1585320401054597152) (lf 3408193))) (node (node (node (lf 900812294652502150) (lf 113259361976336) (lf 900812294652502150) (lf 900812294652502150)) (lf 10847144904496058220550) (lf 11953940565911115726914) (lf 16175194287)) (node (node (lf 44531361898509) (lf 12483584058) (lf 44531361898509) (lf 44531361898509)) (lf 1433647) (lf 14027448523) (lf 8120901689)) (node (node (lf 85232590957988797898440714) (lf 15033172035) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16308936883) (lf 1558296054712582170) (lf 3162391)) (node (lf 53330676293663) (lf 138001394393267) (lf 1908965) (lf 3490127))) (node (node (node (lf 13624500363) (lf 105563317338136) (lf 13624500363) (lf 13624500363)) (lf 12416589993) (lf 1712329) (lf 132506789224625)) (node (node (lf 1543675923) (lf 16107462768) (lf 1543675923) (lf 1543675923)) (lf 792729753094504590) (lf 123709085573325) (lf 16846250203)) (node (node (lf 120409073868939) (lf 138552290541646) (lf 120409073868939) (lf 120409073868939)) (lf 12416622771) (lf 53332555767837) (lf 3195173)) (node (lf 106113677910169) (lf 33539064504349) (lf 136904835670185) (lf 3473761))) (node (node (node (lf 25840603766799) (lf 102265050841116) (lf 25840603766799) (lf 25840603766799)) (lf 96218878664843) (lf 129206375243915) (lf 16309313715)) (node (node (lf 117108525703317) (lf 128654538260526) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672337) (lf 8855446076609906966728) (lf 139104664527037)) (node (node (lf 103914654638221) (lf 136354475212896) (lf 103914654638221) (lf 103914654638221)) (lf 1515577) (lf 139103322218701) (lf 3211569)) (node (lf 8264866511433774596240) (lf 103916399599773) (lf 9224444023324234498250) (lf 3309933))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (lf 352291) (lf 106115557073053) (lf 9224444022773874507946)) (node (node (lf 25840603750407) (lf 123155772080156) (lf 25840603750407) (lf 25840603750407)) (lf 102816082649227) (lf 1053962173398221003) (lf 68727329415221)) (node (node (lf 17044108140551) (lf 105565599039546) (lf 17044108140551) (lf 17044108140551)) (lf 91882494582086001678942224) (lf 1990869) (lf 1139548161054572732)) (node (node (lf 8117288054694580748428) (lf 15705350250) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 66524816023577) (lf 9298167940976811344076) (lf 3473717))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (lf 1417385) (lf 106115557171377) (lf 130307900154029)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 11879686315) (lf 15906513101) (lf 9298262528114529304756)) (node (node (lf 32437673631771) (lf 123158187999296) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607889) (lf 14832803989) (lf 3482023)) (node (node (lf 10671571086) (lf 136355146301546) (lf 10671571086) (lf 10671571086)) (lf 136902151184537) (lf 123709823778976) (lf 3178821))) (node (node (node (lf 5033385995) (lf 128652524994576) (lf 5033385995) (lf 5033385995)) (lf 1384489) (lf 1876173) (lf 1974385)) (node (node (lf 97317584773263) (lf 14630469667) (lf 97317584773263) (lf 97317584773263)) (lf 1360112928808026126) (lf 1712209) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 16643981379) (lf 102814874558611) (lf 102814874558611)) (lf 133603213598867) (lf 16846119115) (lf 3375389)) (node (lf 53328528777233) (lf 138001260044443) (lf 6913024039) (lf 3277145))) (node (node (node (lf 95117487743115) (lf 10201374744) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 15638012041) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 114912858284177) (lf 68727329235005)) (node (node (lf 8043618172539877081226) (lf 128657491050586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 12416622741) (lf 123709890978005) (lf 3162407)) (node (lf 88521223381137) (lf 68723839311925) (lf 59930564976683) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (lf 1400995) (lf 139100905906333) (lf 68726792478765)) (node (node (lf 87420906365067) (lf 131951865233436) (lf 87420906365067) (lf 87420906365067)) (lf 6862972516324592599178) (lf 1053962173398212746) (lf 112434676543674628493180980)) (node (node (lf 48929945346069) (lf 123157785346106) (lf 48929945346069) (lf 48929945346069)) (lf 106114751783081) (lf 1794195) (lf 2056431)) (node (node (lf 8117414157133615890572) (lf 16242221170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16711622837) (lf 9298154428528259072156) (lf 3473723))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (lf 1876141) (lf 869298094524989600) (lf 139104127393965)) (node (node (lf 6420178585566483398790) (lf 128653464518686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685025453) (lf 15906480269) (lf 942183)) (node (node (lf 32437673615379) (lf 128655746220096) (lf 32437673615379) (lf 32437673615379)) (lf 8855301943827363070096) (lf 66526963769369) (lf 3326221)) (node (node (lf 35736342749213) (lf 138554572243056) (lf 35736342749213) (lf 35736342749213)) (lf 33539064422427) (lf 128658163130530) (lf 3293509))) (node (node (node (lf 11476770955) (lf 138548129792016) (lf 11476770955) (lf 11476770955)) (lf 3825606697) (lf 1646727) (lf 1657386792259289136)) (node (node (lf 6493974569610265067656) (lf 1335397) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524477583) (lf 53331750412305) (lf 16980599027)) (node (node (lf 120409073885339) (lf 13825253454) (lf 120409073885339) (lf 120409073885339)) (lf 4094074931) (lf 53332555817045) (lf 3359007)) (node (lf 53330676293657) (lf 1126003273486385306) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 112711552835723) (lf 131951596797976) (lf 112711552835723) (lf 112711552835723)) (lf 58827026571307) (lf 99739700883462732043010058) (lf 7718330419)) (node (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (lf 26941189333009) (lf 132506252353741) (lf 1711436585662906428)) (node (node (lf 85837127663781805736280084) (lf 138553095848026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416606375) (lf 139103053766869) (lf 3162411)) (node (lf 123705863938193) (lf 95509714816837451367415836) (lf 1630362445917274154) (lf 3342697)))) (node (node (node (node (lf 89070240874630) (lf 3424633) (lf 89070240874630) (lf 89070240874630)) (lf 434211) (lf 9298023808193998979228) (lf 110016382146554406048989228)) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (lf 8633913991695749628042) (lf 6241787981) (lf 139104664576213)) (node (node (lf 87971199090824) (lf 128655343566906) (lf 87971199090824) (lf 87971199090824)) (lf 132504104607919) (lf 6241853525) (lf 3195139)) (node (node (lf 1288047087694594062) (lf 16913309820) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 12416524441) (lf 1585320401323098192) (lf 3326269))) (node (node (node (lf 92919001391241) (lf 102264245534736) (lf 92919001391241) (lf 92919001391241)) (lf 56628003282983) (lf 106115221553312) (lf 9298240007367613317292)) (node (node (lf 7600842271574581174406) (lf 138549069316126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 15906349229) (lf 1504246261309063182) (lf 8121131065)) (node (node (lf 50031738740763) (lf 138551351017536) (lf 50031738740763) (lf 50031738740763)) (lf 11289920812058490978322) (lf 190221686366282) (lf 3522833)) (node (lf 53328528793625) (lf 1414162721943142426) (lf 893029) (lf 3359055))) (node (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (lf 12416524455) (lf 5973352521) (lf 132507192074417)) (node (node (lf 7674638256168252850312) (lf 15704342563) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 131403384971431) (lf 62127843385361) (lf 16846315755)) (node (node (lf 120407194820747) (lf 131955220676686) (lf 120407194820747) (lf 120407194820747)) (lf 7852204085) (lf 68725718605909) (lf 3490079)) (node (lf 106113677910173) (lf 35738222026797) (lf 108807751456828358694338600) (lf 3375457))) (node (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (lf 90067113590792198824411146) (lf 113813212455051) (lf 134706483716275)) (node (node (lf 29139004497941) (lf 11677769774) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688721) (lf 123709085524113) (lf 139105067180253)) (node (node (lf 121506840682651) (lf 128657893703776) (lf 121506840682651) (lf 121506840682651)) (lf 12349489318) (lf 139103053766813) (lf 3457327)) (node (lf 123708011454617) (lf 139101174472891) (lf 138004616011947) (lf 3506539)))) (node (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (lf 10773348927599370633250) (lf 1441187618913452080) (lf 132507057873101)) (node (node (lf 113811198713999) (lf 105563719991326) (lf 113811198713999) (lf 113811198713999)) (lf 7315234859) (lf 14027432139) (lf 136905641074869)) (node (node (lf 828750302635262088) (lf 138550948364346) (lf 828750302635262088) (lf 828750302635262088)) (lf 132503030833297) (lf 1810645) (lf 3293443)) (node (node (lf 87971601793166) (lf 16643981414) (lf 87971601793166) (lf 87971601793166)) (lf 136902151184565) (lf 123709890896033) (lf 3473729))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 11745435815) (lf 1679561) (lf 16040943823)) (node (node (lf 44533509398541) (lf 12885426211) (lf 44533509398541) (lf 44533509398541)) (lf 26941189349391) (lf 16040730831) (lf 66527500640313)) (node (node (lf 87421711769747) (lf 835651) (lf 87421711769747) (lf 87421711769747)) (lf 133603213615283) (lf 190221619118106) (lf 3211543)) (node (lf 18143888220177) (lf 103916399583387) (lf 1941733) (lf 3539279))) (node (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879653513) (lf 1908937) (lf 1085498367919587536)) (node (node (lf 1812127763) (lf 16241279011) (lf 1812127763) (lf 1812127763)) (lf 1071953480082866342) (lf 132505178595533) (lf 16846250171)) (node (node (lf 8043492070650799079562) (lf 123159932829786) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 12685058227) (lf 68725987057741) (lf 3227941)) (node (lf 123705863954585) (lf 68723570860085) (lf 1080992018976014504) (lf 3490145))) (node (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 129204361732267) (lf 129207314800843) (lf 1126034063570518194)) (node (node (lf 117110136316053) (lf 131953073193006) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 8265082710607389065360) (lf 139104664395965)) (node (node (lf 121508719763613) (lf 138553498501216) (lf 121508719763613) (lf 121508719763613)) (lf 35737953542169) (lf 123709890863261) (lf 3162419)) (node (lf 8265006124671624773784) (lf 139100906021037) (lf 9224444023324234498218) (lf 3342701))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3482023) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 139101174472877) (lf 1941613)) (node (node (lf 43432789794823) (lf 15369207836) (lf 43432789794823) (lf 43432789794823)) (lf 129205167055019) (lf 981897982156300426) (lf 68727597867093)) (node (node (lf 1252013892092182534) (lf 12482797626) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 106114751783085) (lf 1745043) (lf 1139548160517701820)) (node (node (lf 8117414157133615939732) (lf 16107044965) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511308765289616048152) (lf 8265136760400524181660) (lf 3211577))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 1482921) (lf 106115557171361) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 10604027934) (lf 113810124955783) (lf 113810124955783)) (lf 12684992683) (lf 14027432077) (lf 9298276040562678857908)) (node (node (lf 50029859676187) (lf 12885729344) (lf 50029859676187) (lf 50029859676187)) (lf 7084346957107568115856) (lf 53332287332377) (lf 3514795)) (node (node (lf 1318945) (lf 138554169589866) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 15101198496) (lf 3195205))) (node (node (node (lf 5033517067) (lf 131951059927056) (lf 5033517067) (lf 5033517067)) (lf 3288670247) (lf 1876181) (lf 1657386792527921232)) (node (node (lf 97316510998665) (lf 14631067738) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 53331750412365) (lf 16712106168)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 8929061900174174208146) (lf 16846119067) (lf 3391773)) (node (lf 53330676293661) (lf 846779546229620890) (lf 1612345848116297766) (lf 3359067))) (node (node (node (lf 112709673787531) (lf 15369175064) (lf 112709673787531) (lf 112709673787531)) (lf 8560118009301034123400) (lf 1663051) (lf 1990771)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 35737416622125) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 1286173) (lf 131956025983066) (lf 1286173) (lf 1286173)) (lf 16443187381) (lf 123709890977997) (lf 3211559)) (node (lf 106113677893785) (lf 35738221912093) (lf 58830516477995) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (lf 1466531) (lf 7084401006900703232156) (lf 68727060930637)) (node (node (lf 96216999387275) (lf 133051376877596) (lf 96216999387275) (lf 96216999387275)) (lf 8633913991695816810658) (lf 1679437) (lf 139104933028083)) (node (node (lf 48929945346057) (lf 12483076154) (lf 48929945346057) (lf 48929945346057)) (lf 97318524493969) (lf 1990803) (lf 2048238)) (node (node (lf 1302559) (lf 16643981413) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 1843297) (lf 3506491))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (lf 1876149) (lf 106115490054320) (lf 9298240007368016167084)) (node (node (lf 7600770206283894702214) (lf 131951999451166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11879686285) (lf 8707854109071898132620) (lf 2039929)) (node (node (lf 50029859659795) (lf 131954281152576) (lf 50029859659795) (lf 50029859659795)) (lf 1466419) (lf 12691900403601361141784) (lf 3162383)) (node (node (lf 53328528793629) (lf 136355683172466) (lf 53328528793629) (lf 53328528793629)) (lf 1414163272303001642) (lf 133056209641634) (lf 3342661))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (lf 3825541129) (lf 1695879) (lf 132507192107241)) (node (node (lf 7674566190327676371080) (lf 1876131) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 131403519221927) (lf 62127843434513) (lf 16980599019)) (node (node (lf 102815008776339) (lf 15369617486) (lf 102815008776339) (lf 102815008776339)) (lf 7852171315) (lf 53332555817037) (lf 3408159)) (node (lf 53330676293649) (lf 1126002723126591642) (lf 62129454243881) (lf 3539291))) (node (node (node (lf 95118293082253) (lf 133051108442136) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 99740291233316286277107722) (lf 16846332147)) (node (node (lf 1466515) (lf 113261375242286) (lf 1466515) (lf 1466515)) (lf 62125695688745) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 15033213024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12349489318) (lf 121510733455517) (lf 3244331)) (node (lf 123708011454621) (lf 106115557187765) (lf 1630361895557480490) (lf 3359083)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (lf 368681) (lf 1581121) (lf 110016824868412175078228012)) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 7315529805) (lf 139104664576181)) (node (node (lf 101165808427156) (lf 131953878499386) (lf 101165808427156) (lf 101165808427156)) (lf 132503030849681) (lf 7852466261) (lf 3219847)) (node (node (lf 1288047087694561294) (lf 15704342630) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 16711622825) (lf 1585320401323098144) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 105562780467216) (lf 110511187435657) (lf 110511187435657)) (lf 56628003266567) (lf 614467) (lf 16175194347)) (node (node (lf 7600842271574514024582) (lf 11678277678) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 15906218125) (lf 183623811194894) (lf 8121032793)) (node (node (lf 50031738707987) (lf 13825065027) (lf 50031738707987) (lf 50031738707987)) (lf 12550840499) (lf 190221686366234) (lf 3391763)) (node (lf 35736342749201) (lf 103916399648939) (lf 958565) (lf 3408207))) (node (node (node (lf 11476885643) (lf 95667712540696) (lf 11476885643) (lf 11476885643)) (lf 11342766217) (lf 7047094345) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 15704809578) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 131403384971407) (lf 62128917192721) (lf 16846315739)) (node (node (lf 120409073901723) (lf 133054732320846) (lf 120409073901723) (lf 120409073901723)) (lf 7852236853) (lf 68725718605853) (lf 3522847)) (node (lf 123705863954589) (lf 35738222026781) (lf 136905372803273) (lf 3408225))) (node (node (node (lf 918820095555379338) (lf 10940022812) (lf 918820095555379338) (lf 918820095555379338)) (lf 90068884478223274941366282) (lf 129207314784459) (lf 16443662515)) (node (node (lf 86321931657363) (lf 15369355310) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 132505178546321) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 131956428636256) (lf 121506572230805) (lf 121506572230805)) (lf 1507494) (lf 139103322218709) (lf 3506479)) (node (lf 123708011454609) (lf 103916399665309) (lf 130307900137643) (lf 3539307)))) (node (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 1441187618913452064) (lf 132507057873069)) (node (node (lf 96217938911371) (lf 10603749406) (lf 96217938911371) (lf 96217938911371)) (lf 4094042157) (lf 14832738507) (lf 139104664330421)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 106114751733905) (lf 2007253) (lf 3326211)) (node (node (lf 10738720922) (lf 16912449638) (lf 10738720922) (lf 10738720922)) (lf 136901614280857) (lf 15101296848) (lf 3506497))) (node (node (node (lf 1006739467) (lf 123154966773776) (lf 1006739467) (lf 1006739467)) (lf 11342766215) (lf 1745097) (lf 16040943791)) (node (node (lf 82209907429036952849072140) (lf 12886237248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 14027448463) (lf 13872496542763149099064)) (node (node (lf 87421711769739) (lf 15704342595) (lf 87421711769739) (lf 87421711769739)) (lf 12550824083) (lf 16846135515) (lf 3277079)) (node (lf 35736342732825) (lf 102816351084699) (lf 2007269) (lf 3211601))) (node (node (node (lf 1155085) (lf 113259898847256) (lf 1155085) (lf 1155085)) (lf 15637815465) (lf 1646729) (lf 1085498367919587504)) (node (node (lf 3422740499) (lf 16241680498) (lf 3422740499) (lf 3422740499)) (lf 1071953480082866318) (lf 114912858316945) (lf 16846119099)) (node (node (lf 8043618172539944263826) (lf 14630559834) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 12148170901) (lf 53332555702301) (lf 3260709)) (node (lf 106113677910161) (lf 68723570860077) (lf 1117020815994978472) (lf 3514795))) (node (node (node (lf 43433863553039) (lf 10469531676) (lf 43433863553039) (lf 43433863553039)) (lf 102815948431499) (lf 120410416439435) (lf 2007157)) (node (node (lf 954862087250813074) (lf 133052584837166) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 8855378520966094717072) (lf 139104127525053)) (node (node (lf 121506572181645) (lf 835685) (lf 121506572181645) (lf 121506572181645)) (lf 66524816023605) (lf 139103322218653) (lf 3277107)) (node (lf 8265006124671624741008) (lf 139100906021021) (lf 8781713157805590528170) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26d617a830311d5 0x26d441982f3106d 0x26de26584b2936b 0x26e64d5897b12b2) (w 0x19324ddc45b0985 0x1ec16049bd936a 0x1f9e41487e6937f 0x1e644e0c8290e99)) (q (w 0x25cc2e5897a9387 0x271e2968868938b 0x10824e4c8290f31 0x14b443649cb9386) (w 0x64a4e6c9ab12ee 0x246c0dd89cf826a 0x2b24e8c96b1166 0x137c26149d380a6))) (q (q (w 0x1e8639487a093ab 0x271c4b949d78846 0x1c9c3cf49c7933a 0xf2a4ecc7550846) (w 0x205c40a49db823e 0x277609a890c902b 0x166a4efc8290ee1 0x4d448949e18376)) (q (w 0x27043ea49e392c6 0x1e26414878893cb 0x279e4cc84d71085 0x27a645784d7105d) (w 0x8743d687d30ec1 0xdca4f6c43b13d7 0x27243b849ef84aa 0x27ce1bd837293e3)))) (q (q (q (w 0x11224fac8291001 0x1d5a4fbc4df09ca 0x204c3fc47578e52 0x27e630b875d0ff3) (w 0x10ec30b87f90f51 0x1cce3ef87328c2f 0x20023fcc28705c5 0xbcc21149fb93be)) (q (w 0x259c2a9888c93fb 0x1dd4403875293ff 0x280e09a81949403 0x172c4de4a058376) (w 0x281e13882c0937b 0x28260dd81b7107d 0x108c2cd86bd0c99 0x1af63cc87d51002))) (q (q (w 0x282e10783450029 0x258a506c1e10345 0x20643be4a0f8d56 0x1df610e83350eb2) (w 0x1072508c45d0bbd 0xd9c3534a1387b2 0x1a241ee86ea942b 0xbbc2e98648942f)) (q (w 0x286e011803a9433 0x116c22884dd0891 0xb7c02a8600943b 0x287e13e830b0c3e) (w 0x276a510ca010329 0x1d4c20f819507a2 0x1dd439587250f32 0xaac38147718ee2))))) (q (q (q (q (w 0x1e243cc49db854e 0xf6420f83af1447 0x78c0d14a258376 0x28a630d865c944f) (w 0x17ea515c6db0e1d 0x1b443874a2d8c36 0x10844e18196945f 0x207c41087d69463)) (q (w 0x28d627385a69467 0x1c5e38b87c30a5d 0x226251bc6410e1d 0x27c00a4a39833e) (w 0x207251dc8e71206 0x1f7c3ee4a3d8e56 0x1664520c79f147f 0x1ee2522c4211487))) (q (q (w 0xc8421a47b9900e 0x292627985a6948f 0x1ddc3ddc7df0f75 0x293616184b71497) (w 0x1e6a527c9e50b31 0x1f1a528c81f1042 0x29563ea8a539052 0x1e2a52bc7270f1d)) (q (w 0x296e3a78a599042 0x5252bca570f99 0x294c40e48c7918e 0x297e473801494bb) (w 0x5245fc8bf0029 0x22ec00a48cb9196 0x15dc27084489177 0x29862d185a70af6)))) (q (q (q (w 0x298e2bd85770891 0x1b442b884710a91 0x299e520842094cb 0xb0c3bac7250ee9) (w 0x103c3814a698f3a 0x8b411785bd0b7e 0x584007815e94d7 0x248432088ea82bf)) (q (w 0x29b626d844882c3 0x233e22488cf0029 0x29be2de85bf0e01 0x202a3a6c9f50e99) (w 0x1de2538c64d0e52 0xc1c2194a738e52 0x15c42244a75880e 0x207e410881e94ef))) (q (q (w 0x1b1a53cc7270ea9 0x9641184a7b8d1e 0x1e1c40d875a94fb 0x2840d04a7f843a) (w 0x1c9c3bb4a8182a6 0x10ea393c7550586 0x16fc38147558f4a 0x239c1184a838b7a)) (q (w 0x1c843b148e7932a 0xd4c4f54721843a 0x1b7c38743538876 0x5402882e28ec7) (w 0xf341e480eb06da 0x1b4c38749eb84f2 0x2a1e04f81a0950b 0xfc421782a50791)))))) (q (q (q (q (q (w 0x16fc3498a7c9513 0x29f610586c70d96 0xf3a545c5bf0cf9 0x277c3ea4a8d80a6) (w 0x2a460ab81a4951f 0xde2549c0a1117d 0xb7254ac20b041e 0x27c0d24a97850e)) (q (w 0x248254dc1531533 0xa1c3004a939526 0x2ac0d24a9d8dba 0x2a8618a842e953f) (w 0x19f24fcc9f90439 0x28f43da4aa38d1e 0x2a965348420947b 0x1f54553c8290f69))) (q (q (w 0x1f22555c4b71553 0x13b42cf4aad9042 0x1a642eb8a630892 0x298a557c6c70d96) (w 0x2ac627384f3129e 0x1d4a559c68f0d85 0x2ade25b8ab58f72 0x101c55cc31b0865)) (q (w 0x10ec38b87a69577 0x14940c081008e2f 0x57c02e418186d2 0x224a55ec49f0ace) (w 0x222255fc3d907ae 0x2462560c91307ae 0x240a561c88f07ae 0x65a562c87907d6)))) (q (q (q (w 0x29fc1c34ac793b2 0x22dc00a4a7f931e 0x2a5654a80149593 0x402461c8c30029) (w 0xa1416f435f86be 0x65a566c0a31597 0x62a567c2c31402 0x1972568c583081a)) (q (w 0x2b4e2248a1d0c56 0x177a56ac20b0485 0x2b5e330865f08c2 0x19c61b08671068d) (w 0x244c45581251111 0xfbc19b83c895b3 0x16ec2df86c495b7 0x2b7e19f837295bb))) (q (q (w 0x1934570c7251009 0x25f42ab895c95c7 0xad43004ae5910a 0x129431a4ae7854e) (w 0x110c2804ae98b7a 0x20a43f74aeb887e 0xf8413883b29053 0x2bbe178842295db)) (q (w 0x332578ca690845 0x1fba579c04d00a6 0x1fbe2f5864913ea 0xc9a57ac1d1033d) (w 0x294420f432784b6 0x29443764af78dda 0x2bee281844895f3 0x18ca57ec3630825))))) (q (q (q (q (w 0xd8c1e54aff8b7a 0x288c1d84b0186b6 0x20643884b03883e 0x8740038759160b) (w 0x9b61368273160f 0x1082584c2710589 0x1a585c2c113e2 0x200a388c7130e22)) (q (w 0xa941494713903e 0x2c3e4108772961b 0x288c1d94b118f16 0xc84209842e9447) (w 0x2c5611282271627 0x2c5e48d82711201 0x1e4258cc4e30891 0x16e42d747298e52))) (q (q (w 0x1e2440e45af8422 0x15c02c86048f23 0x14c02a86049637 0x135c17a864c963b) (w 0x2c8630d85fc963f 0x1e723dac9f50f69 0x1c02392c8050e4a 0x15b453b48058c36)) (q (w 0x27d640387f28adb 0x29de15382ad05bd 0x17b2591c25305bd 0x20843f84b2584e2) (w 0x2ca61c7842e964f 0x1c8c1e8878b0765 0x1e2e4fd82c08e47 0x1c1a3f8cb0f0fe1)))) (q (q (q (w 0x20643d849fb8a46 0x11b621d846d0f4a 0x167a3d8c1e3033d 0x2ac5644b0f89ce) (w 0xbc44234b2b814e 0xaec1798b2d91fa 0x2cb64da8b2c965f 0x167a598c6090ddd)) (q (w 0x112c224851d0976 0x2cce304864a8977 0x11224f7c9ef15a9 0x159c2244b358896) (w 0x2cde1f0887c8acf 0x2ce605586410985 0x2a4e49080a71525 0x177a196c22b0659))) (q (q (w 0x2cee32e866104be 0xea259ec0ed02c5 0x151c0d24b3f844a 0x2d0613889048a8f) (w 0x1a925a1c51d0891 0x2d1636186cb06ce 0x1c3a2b3c5650acd 0x17241334b478a7e)) (q (w 0x172433f86c284cf 0x2d2e2e486ca9693 0x1b0c36382630bb9 0x2d3e12f86ca969b) (w 0x1de2536c4e114d9 0x95456a477994e2 0x2d464f7837894e3 0x10ca42ac8550029))))))) (q (q (q (q (q (q (w 0x1bba5a9c43506c6 0x1e92395c72b103a 0x1e9621d8007160a 0x1a9a582c63f0b59) (w 0x168a5aac6fd06d6 0x87c00a4b578a3a 0x2d662798448843f 0x2d6e36185bf1689)) (q (w 0xde25aec08d0341 0x128c2d14b5f8682 0xdec1b84b618b4e 0x2d961a083ce96c7) (w 0xfc41e64b678e1a 0xab42184b698e1a 0x97c1954b6b886a 0x2db621a86c516d6))) (q (q (w 0x18e441d82f111dd 0x176c3614b6f965a 0x2340f081a096e3 0x16b62dc85ac96e7) (w 0x162a533ca670b2d 0x166a2c4c5890886 0x1f7c404458b89ae 0x15c423b854896eb)) (q (w 0x1b0c13186c696ef 0x128c25580d084c7 0x2dee18982de96f3 0x1d3a5bec33906e5) (w 0x296c0ca4b7f9042 0x2e0e15a87009703 0x1a8a5c2c3eb083d 0x18ca5c3c3610cee)))) (q (q (q (w 0x1cac3e346338952 0xc8432f472b8a6a 0x2e2e30485e89713 0x2e36012845f0075) (w 0x79c2184b8f84c2 0x1f265bf87c89723 0x14e25acc4ed16b1 0x18ca5bfc469024e)) (q (w 0x2e4e331865d0562 0x14d43f988070f95 0xf223f9c4690bde 0x166a5cac36106d6) (w 0x2e660ca8b9793ca 0x64a5cdc07d099a 0x1b643874b9d824a 0x20ac0d5884e973f))) (q (q (w 0x2e8e36687009743 0x35c06980210075 0x2e962a885388043 0x2c8e3208b2305c5) (w 0x2e9e02c80510985 0x2ea629b8a550b2d 0x2eae23986210bf5 0x1f725d6c1d90345)) (q (w 0xd0433e47dd96ea 0x1734269864696eb 0x2ec60a181a0975f 0x66e04681d90335) (w 0x2ece2cd8aa90965 0x191a5cbcb970325 0xa2c5b24bb58996 0x1aac47c4b658daa))))) (q (q (q (q (w 0x165a5dcc901176f 0xc7c21a4bbb8a5a 0x2efe1298ad4977b 0x24025e0c4090861) (w 0xe541bb4bc38d56 0x1ebc21d4bc5847e 0x2f1e36a870e8f5f 0x18f43874bc98c7a)) (q (w 0x2f36262859e9797 0x1bba5e7c0a10349 0x73420f8bd194a2 0x13142cc4bd387b2) (w 0x1b0a5eac4c30faa 0x13142594bd78cae 0x1f843d08b8497b3 0x2f760f8843497b7))) (q (q (w 0x130a5efc3e110f1 0xf841d84be18052 0x2f962738be097c7 0xf845f3c3c911d1) (w 0xc842174be987a2 0x2fb6015837697d7 0x192a5f7c3970d95 0x19dc5a64bf18996)) (q (w 0xe5c53e837097e7 0x2fcc33e86930462 0x1b5447b88b70be2 0x2fd652a859897e7) (w 0x4d40dd8bf78a6e 0xf441ec8be697f3 0x18945f9870e97cf 0x141422446258daa)))) (q (q (q (w 0x2f0c47b862517e7 0x18745f9462591f2 0x167a312c8f70c4a 0xdda5fdc4a9094a) (w 0xe3c1b84bfd84b6 0x1a4c19d867c97ff 0x1ea63d4843a9803 0x300e32387130dd1)) (q (w 0x180a602c51f0d85 0x1a3c5d1447b88f6 0x30263ea8598980f 0xdda605c1350769) (w 0xbc0674c0d8732 0x78c56288ea981f 0x167c2d3857d1823 0x168c0eb8c109827))) (q (q (w 0x1772608cc130946 0x7b44194c1384b2 0x305e09a8538982b 0x13142678c150b51) (w 0x1eb63d6843a982b 0xdca60cc1e316c1 0x2f1a60dc3410722 0x24c00a4c1d8c6e)) (q (w 0x20cc09f81a3027a 0x73c51c889910f2 0x22dc0d381bb038e 0x12d45548598983f) (w 0x308626681b900fa 0x1c3a611c2a50cc1 0x2aac2cd4c258c6e 0x1f363ef87cc984f)))))) (q (q (q (q (q (w 0x107c3e3c9c90f8d 0x2f6e5ed85969393 0x17f42fd805b090d 0x2e8e2bb8ba29853) (w 0x30ae0cf80510345 0xdcc1bc82550485 0x127c24e859e8487 0x19dc5a68bc2985b)) (q (w 0x90a617c8f711f2 0x652121c3790056 0x22dc1214c3180fa 0x22de31b8c2f0487) (w 0x30be03e8ab70329 0x286a619c3930d8d 0x39c1af4a1b84ae 0x16b610885ac86bf))) (q (q (w 0x1a8a1a3c20f068d 0x16fc35246a38b7e 0xa36106828c8d4b 0xa4a147c20d051d) (w 0x8341484293841a 0x28462dd8a108523 0x2852350c5bf0d41 0x16fc3534a158b7e)) (q (w 0xa5610682948d4f 0x1772318c5bd0c61 0x16ec2f045dd8b76 0x18d62de86348bc3) (w 0x177a317c5bd0c5d 0x83c33845df8b76 0x2cb620b8b2c8ce3 0x2c32595c0a11655)))) (q (q (q (w 0x8445824b0d841a 0x2e1e2df8b86960b 0x9da5aac52316a9 0x16dc3464277840a) (w 0x11be21b846e8d1b 0x1a2a2eac5b30ba9 0x81c19a468b8b6e 0x8e61018238866b)) (q (w 0x185230cc5b50c31 0x81413a46158b6a 0x8ee101823a84eb 0x2b422d5c2090b55) (w 0x19045664ad180ea 0x2dbe20b8b6e959b 0x287a5bbc6cf16ed 0x81c3be4a1f8c76))) (q (q (w 0x29fe4708a7e8efb 0x9b255ec57d1579 0x8844f5426d840a 0x2abe56e8aae93d7) (w 0x1a569c22d15a5 0x1c7c003471d8e3a 0x1c5638a80068e3f 0x1a38cc719000d)) (q (w 0x1cdc07140078e36 0x38e39c80e28e37 0x87239bc7590439 0x1d7410e47398eb6) (w 0x1d6e3af821c8eb3 0xd6210ec7610439 0x1e9c21d43598f0a 0x10ee3d5843a8ebb))))) (q (q (q (q (w 0x1c6a3a3c8210e8d 0x205c071471b9042 0x1cc6403873081c7 0x1cd23a4c7df0e91) (w 0x1e8c3a547358f46 0x1cbe40c872e8e97 0x1d9239dc8190e75 0x20643b6475f9032)) (q (w 0x1c5640d87148ec3 0x1d7239cc81b0e71 0x204c38c475d9036 0x1d6640987588e33) (w 0x1a3b2c8130f51 0x1ffc3ad40078ffe 0x10ee3ff843a8eb7 0x1eb238ec7d30e39))) (q (q (w 0x1e5c396476d8fa6 0x1dae3cb876a8e5b 0x1e523c1c7970f05 0x1e5c38f47858f2e) (w 0x82e10580148e3f 0x52111c2230029 0x83400a42118422 0x83e1078014841b)) (q (w 0x52110c2210029 0x233400a47959182 0x1e8e44b80148f2f 0x523d3c8d30029) (w 0x236c00a47a991be 0x1eb643b80148f57 0x523e9c8e30029 0x20c400a47df91ae)))) (q (q (q (w 0x360068230802b 0x8c2008c0110461 0x10e42d540138026 0x96450842318b62) (w 0x1ffe2dc8b048b57 0x2d52403c51f170d 0x18e45f248138b7e 0x20662558abc902f)) (q (w 0x2f1a40dc1b91735 0x14c5644821916e 0x2ab43db48318986 0x8942ef866290ef) (w 0x23aa44bcaff0562 0x4ac5f148b78726 0x2336366870e9183 0x1baa469c8f717e5))) (q (q (w 0x8c56a48d78f22 0x237e014845091b7 0x83a471c02706f1 0x107a55ec011001a) (w 0x4ac43c4b0587ae 0x2d562a5857d0a6e 0x1f3c3d08b85116d 0x18e447784690a6a)) (q (w 0xdec5b081a70e1e 0x15f443c854b0d8e 0x1bba45bc4ed0b3e 0x207c1d9853b0bca) (w 0x1e643cd878914a6 0xf8409588eb0842 0x198447482e50856 0x240c45b870d0db2)))))))) (q (q (q (q (q (q (q (w 0x12a42be8a6310f2 0x69c276859f0a96 0x23dc5b08b4d0d8e 0x2ee441088fb11a6) (w 0x12a4330453b91e2 0x13b426d8642916f 0x15f45ef86ec970f 0x15c1484b9b8a96)) (q (w 0x2f8e0058b5097bf 0x22641538c190829 0x47c0938b670796 0x15c0ae4be590f2) (w 0xf446088be90796 0x14dc529881d0dda 0xa9c1484be597ca 0x3b45f4c3cf0796))) (q (q (w 0x2e1c3874c11801e 0x30445f24b878b3e 0x21e42a5890311e2 0x2d525f2c70f0afa) (w 0x23a45cd881d14a6 0x2d5648188f117ca 0x2e1a5cdc7250c95 0x2ee4349868f16aa)) (q (w 0x19bc33f882111a6 0x65229dc53b0cee 0x8cc1bb48218f92 0x14ee285853a91a7) (w 0x19f25aac6271675 0x2ad40ca4b878a3e 0x2bfa61ac4b917cb 0x30de32e86630562)))) (q (q (q (w 0x18c261cc7c90a79 0x2e8c61dc705056a 0x30f61f487209747 0x4ac3778a5d0a71) (w 0x10ca61fc3e10aae 0x155c5bf4c41880a 0x3116570864a9887 0x108260acc1510f1)) (q (w 0x2e041d94b9b9736 0x4c0068ac89703 0x2f9425a4c478022 0x58a624c07d17cb) (w 0x133c5f24c4b8016 0xd0c1b94c4d80fa 0x314619789f2989f 0x1c1a629c3810ef9))) (q (q (w 0x94c1b84c5587ea 0x2dac5b6832b0cee 0x10ca5b6c393086a 0x31661728c5787a2) (w 0x1ba262dc81f0dd9 0x107a62ec81d0c0e 0x297429b4c5f8f42 0x318e31c870e98c3)) (q (w 0x11a43748a3d0965 0x1f3429b4a3d8c12 0x1824234872a98cb 0xe741d18c468e57) (w 0x181c3304c6791ee 0x31ae63086ec98d3 0x31be1f08c6d8256 0x107a638c7b90971))))) (q (q (q (q (w 0x12ca639c1931386 0x23e263ac6470f6a 0x14ec63bc8ff0d5a 0x31ee155863498f3) (w 0x26d263ec5fb0c0a 0x9c1054c7f83da 0x320e19783729903 0x321630a876d0ff5)) (q (w 0x68a643c0930345 0x155c6374c8983ba 0x184430789ec98df 0x10c4156832a8c1f) (w 0xfc42194c8b886a 0x194c6024c8d8636 0x30ee61d8700980b 0x47c2a44c8f8d32))) (q (q (w 0x1a643804c9188ce 0x31f623e8c7c9927 0xdec64ac67f0d8d 0xe4c64a4c978dda) (w 0x32660958536992b 0x1c943264c9b8aae 0x19ac3754c9d8846 0x32861c986ca993f)) (q (w 0x328e09385570a6d 0x2f8a652c38f0655 0x329e2898be381de 0x2e42654c36b0e0d) (w 0x39407f4cab8722 0x17ea072c18d0312 0x23dc6234cad893e 0x32be0e38a66988f)))) (q (q (q (w 0x1122658c4690a69 0x1ff2659c5810b06 0x73442b4cb58e42 0x32e60e6841e996f) (w 0x14da65dc6090dd1 0x32fe51c8cbd823e 0x10ca660c6dd0e1d 0x21e42048cc3864a)) (q (w 0x72c0e088eb1066 0x1972662c1a7039a 0x197a663c45d08b6 0x19f2664c66108c2) (w 0x12842444ccb8d2e 0x1d943e885628913 0x187423b85fa8ac7 0x7ac19284348ecb))) (q (q (w 0x28a631b8a288fa3 0x165a3f6c7210fd9 0x1522666c41f1482 0x462667c15b0906) (w 0xff41484cd186be 0x2d9c5cf4cd3879e 0x33561fa83cc96cf 0x32ba66bca1506e5)) (q (w 0xdac3534caf87ae 0x336e527819299b3 0xa2c66ec1490799 0x3386075837299bf) (w 0x1072608c0ef1821 0x1a1c307838305fe 0x183e37786ed0d12 0x1a1e1f882810799)))))) (q (q (q (q (q (w 0x1a262cf84f318f1 0x338e3a78aad1945 0x186c31b85af1851 0xd041b84ce58d9e) (w 0x33a6390881099cf 0x1122675c37b083d 0x31ea2b7c5730ade 0x15ce2fd86050952)) (q (w 0x9de3ac876f04ed 0x28e23acc45d1689 0x1ed4325476f834e 0xe4c2174a39896a) (w 0x33b651986ee98f7 0x33be2b083e10b32 0xde41bb835b068d 0x33ce015837899e3))) (q (q (w 0x12da67ac37b0845 0x1d9267bc1a500f2 0x175c22447658db6 0x33ee1d2843499f3) (w 0x2d1267ec5231689 0xeca67fc43f0bae 0x1a943634d01824a 0x341612d8c469a07)) (q (w 0x65a683c3a50d95 0x107a684c0c1021e 0xf642104d0b87b2 0x188c1fe87069a1b) (w 0x1c1c1de86029a1f 0x11de23b8b770c42 0x2dde21f84611689 0x9d639b876104e9)))) (q (q (q (w 0xde23b0ccbd19ed 0x2d243234d11867e 0x207c3ed8ae10dd2 0xe343634b498fae) (w 0x1a9268ac69d1a27 0x294c3b04d1786d6 0x10343834761954e 0x346e34c86c29a33)) (q (w 0x23aa68ec0350235 0x10fc63c4cb7996e 0x348652b85369a3f 0x348e2ee82270d49) (w 0x3496205840d188d 0x30562a585571829 0x299a4ebc9d70f79 0x1b3c3874d2787b2))) (q (q (w 0x344e3498d129a53 0x1334330831d1065 0xe4c21a4d2b898a 0xb940d38c1f11d6) (w 0x2b843eb864d0b32 0x90a696c7cb155a 0x1d8460442438682 0x23a409a88990ede)) (q (w 0x34b429b811f0486 0x2f1c31b88fd0996 0x31dc2e489030aa2 0xa041e442439772) (w 0xf441ec88e90682 0x311c42b81cd15ee 0xe4c1cb839911d6 0x19fc349837b0daa))))) (q (q (q (q (w 0x154412186c30d96 0x90e4818c771772 0x90c3b0c50b11e1 0x161a121cc7711e6) (w 0x10345a68505087a 0x301c5e387030c6e 0x23dc6898c470c46 0x1a3c13185310daa)) (q (w 0x2ee463b82430ec2 0x7341ec89c88487 0x1dbe475853511d2 0x21e24e4c31d0cc9) (w 0x152c2a987051a4a 0x34be321870e9a5b 0x1c12698ca410b35 0x1dbc42b4d33856a))) (q (q (w 0xdec1cc83930682 0x2ee463b86c70cfa 0x2a9c4db476f8aa2 0x191c69bc8011a6b) (w 0x34e623484cb0c12 0x23ac69581cd0b31 0xe4c31587d710ae 0x1b1c2248aad0732)) (q (w 0x1c3433785050a6a 0x19dc1b94d2b91ee 0x311c695876f0d82 0x17642eb85ad1a26) (w 0x2ee463b8d3911fa 0x17242a888fb08d2 0x34ae3ee85988edf 0x28f62a884cb1479)))) (q (q (q (w 0x1f2c33287b917b1 0x2f9c29a82ab054a 0xf6447486d90682 0x215c47581cd15ee) (w 0xe5c1cc8393188e 0x1a4c1bd8a3d11fa 0x31dc36186cb0cfe 0x154447d84691772)) (q (w 0x1c0a3b7c9030ede 0x107c32383d10c0e 0x1f843ed87a115c2 0x215c47581cd0b32) (w 0x28f61bd83990726 0x21e420381c711d5 0x2f661b18d25188e 0x1b1c36684cb1479))) (q (q (w 0x31dc34786c30b92 0xf4462f4a3d9772 0x23ac38187cf198a 0xe4c313853510ae) (w 0x175c28284490732 0x11a447b8a3d11fa 0xdec36186cd11f6 0x31dc3b7868f0d8e)) (q (w 0x1b341318d2d1772 0x2ee463b876f0d1e 0x1fd2121c24311e6 0x128c224476f947e) (w 0x2f9e1a083ca947b 0x23c462fc50b18ed 0x32da121c243198b 0x319e6238c67073e))))))) (q (q (q (q (q (q (w 0x1974331861f1a09 0x18a43814cb78c6e 0x16340f78c7e9a0b 0x163263fc59f0b4e) (w 0x34962cf85a703da 0x31dc121845d0a75 0x34ee1f8842e9a73 0x12da69ec34106e5)) (q (w 0x1e8403e8d3f8f7a 0x75c21188991a83 0x169c2c68833034e 0x116c2cf8c7f1a4a) (w 0x10f468f839311d6 0x2ee41218c770a76 0x31fe5dc86cb06f6 0x64429b4d259a72))) (q (q (w 0x23ac5628af69a87 0x349662f8d24958b 0x69c0f681f71589 0x131426788330b4e) (w 0x1b0c33f89031a4a 0x90c69c86cb06f6 0x2f9c4744ac59772 0x5f44758af707b2)) (q (w 0x90c63b817503de 0x317c2c64d25834e 0x1c343448a491a4a 0x1a4c1bd8cb7186e) (w 0x175c36186cb0cfe 0x23dc56288fd16b2 0x31dc29d843d1a3e 0x2b164818bb90486)))) (q (q (q (w 0x31dc29d84610b3d 0x305463f4d1f8486 0x152c48188f11a3e 0x23f42858243158a) (w 0x31dc562854b0d12 0x117436146898486 0x14ec344868f158b 0x90e5dc8c770486)) (q (w 0x21e404d81d30341 0x47c09a812b1132 0x20cc04d81a28d13 0x69c0da81cb1132) (w 0x31fe31e8d28982b 0x1b1a68fc2ab0519 0x1ce43bd4d258d3a 0x1a645a64305860a))) (q (q (w 0x147c224477b887e 0x25c0488ac89a73 0x351e2ec8ad49a8b 0x1c0a6a4c6990891) (w 0x323c2244d4b8c46 0x353631e8a2a991f 0x1b442b68c930891 0x353e1b583ca9927)) (q (w 0x15226a8c7dd0c95 0x1b3c402456f8ade 0x355602984c29aa7 0x1c826abc43f0b0d) (w 0x108c6acc2f905fe 0x35761a5877c9ab7 0x357e1218bcb11dd 0x130a6b0cc770daa))))) (q (q (q (q (w 0xb943244d6388ce 0xe4c362842f0b92 0x1b6447483d911d6 0x6926b2c3d10c12) (w 0x2cae09a88991656 0x23c44748ba9023e 0x19f4285850f0682 0x2b844808d650b5a)) (q (w 0x1ba433f86ef0fb6 0x23ec30487d7103e 0x35a60f584309acf 0xf8447588790726) (w 0xf4436c88e907b2 0x90c6b388ee90f3 0xe4c2184d679206 0x14dc09a8cbe9ad7))) (q (q (w 0x142c1a088f111d2 0x69c6b285ad0cfa 0x1ba4377867f1ace 0x1f5c5298ae1103e) (w 0x182448087d50fb6 0x1a2a65fc90311f6 0x311a407c76d101e 0x10c4156825f0d26)) (q (w 0xe9421a8d070d8e 0x305460f885711d6 0x240412188ef1a0f 0xd456a4d65834e) (w 0xe641bb811b089e 0x305660a8857034e 0x358465f8d650b2d 0x32fe47e8c7711e6)))) (q (q (q (w 0x23a26afc6cd1abd 0x14dc08f83411656 0x19f4285850f11e2 0x23bc3ea8a530b5a) (w 0x357c366868f0486 0x2cae63b8901197e 0x1c0c6a282b7019d 0x319c5ec84650a1e)) (q (w 0x1b1c3618263169a 0x69c26284d71066 0x23dc59585970b2a 0x1a3c47e824311de) (w 0x31dc4808cbf0d9a 0x20ca595cbb711e6 0x207c26b86ef10f2 0x23ec30487d71692))) (q (q (w 0x69c6834bd98daa 0x32fe529853698cf 0x1a24683cc610ddd 0x166426b883310f2) (w 0x23a412188ef18ce 0x182436b88f10db2 0x23f45ec86d511f6 0x1a2a43cc9031202)) (q (w 0x145c4074bd999d2 0x1ba4268835786ae 0x18245a48baf0dde 0x23b447a863d11f6) (w 0x207c3ed8ae11202 0x90c477870f0fae 0x23e448188fd0cce 0x23cc63b8b2b10f2)))))) (q (q (q (q (q (w 0x30545b688ea98cf 0x1ba2475c1a7183e 0x2d7a1abc6ef06ae 0x113c4f7c34113de) (w 0x1d8429b868911d2 0x20cc1ab881d14a6 0x166422a84d709a2 0x2f2c47d860911d6)) (q (w 0x23f433388ed11ea 0x240c43c8c671202 0x31dc479824311de 0x11745a646899656) (w 0x1a2434786c311ee 0x1a265db890118ee 0x19723b0c47313a9 0x137458c48798942))) (q (q (w 0x138c2eb8c3691d7 0x20c247ac6390892 0x112430084dd089e 0x1b5431c88f70c4a) (w 0x32da312c50f0a0a 0x20c636186cb0d26 0x2b242eb84810c49 0x23ac287844f1062)) (q (w 0x14da312c8f70a0a 0x23ee3a78831955a 0x6e447ec1351406 0x24405088331132) (w 0x142c26188f100f2 0x2b2447488f508ea 0x23dc2878b9f0a0a 0x18e422789010c4a)))) (q (q (q (w 0x23d2419c24311de 0x189441984dd0a0a 0x240412188ef11ee 0x18963448c7711e6) (w 0x23bc419c6391199 0x1a2463b86250486 0x128444b4625976e 0x21e643c8c368d13)) (q (w 0x1df2344c6891675 0xf3a17bc2f705fa 0x127c5a14897868a 0x23a6197867c9133) (w 0x23de26e84e315f5 0x189448185511989 0x129422449d591e6 0x2bee3478bb89593))) (q (q (w 0x1b3469682631785 0x23cc31289d518ee 0x2bec4ea462591f2 0x110c31849d598ee) (w 0x23c44ea862495f7 0x1f74326462598be 0x275626b858b11e3 0x167a58cca0b0795)) (q (w 0x112c63c4b2b94da 0x90e12188ef0c4a 0xdc2312ca570765 0x112c53148ef865e) (w 0x2db62b4859e9687 0x1b0a5dbc69b0d8d 0x1eec3fa4bb98df2 0x135c6a8858a9787))))) (q (q (q (q (w 0x23c6478859a9797 0x2b8460ac5c90c99 0x15446934c1f8d96 0x319e65f87d498bf) (w 0xa8424c851906a5 0xa860b7816d049a 0x299a1a9c56117b5 0x12da28cc3eb0ac2)) (q (w 0x290c6864bdb954e 0xf843774c778aa2 0x32de5e88d0c98f3 0x2cca662c28b079d) (w 0xe146664ce98e4a 0x27c41604d278a5a 0x4b4098871e9a5b 0x357e1f2841e9aa3))) (q (q (w 0xf9420f83550dd9 0xb9c17587369ac3 0xf645118d0c9acb 0x35b6082852e9acf) (w 0x35be09781330e39 0x35c62be85790891 0x125c30c4d738b3e 0x32be2a98cae9aeb)) (q (w 0x35de1e9837d083d 0x35e617382eb0439 0x2e345c782650d95 0x2e360a683cc84cb) (w 0xb7a6bdc5531751 0xbc463b4d7d862e 0xc2c16f4d7f839e 0xb8458682e29b03)))) (q (q (q (w 0x361607685489b07 0x361e33085f50e1d 0x12d26c4ca550a69 0x36362cb8d8b9552) (w 0xf2a620c3191881 0x10042184345868a 0xcf4349867c9b1f 0x364601481a2867b)) (q (w 0x364e1e680eb0791 0x2bb26cac2ad0cc1 0x49c0ca4d978256 0x366e0e288749b33) (w 0xf8457687911661 0x33f667e86c28f23 0x348e5a28d231699 0x3676112830b15ad))) (q (q (w 0x1e2a3bcc7790585 0x10823c5cb3304e2 0x147451e4d9f9446 0xe641b94a3d8a92) (w 0x3f41c581189b43 0xb8c02b8d8281fb 0x369614d8b069b47 0x369e1818ce91a19)) (q (w 0x36a6106820b05c5 0x2d426d5c1cd10c1 0x2c441d94dad81d6 0xf5c0e184209b5f) (w 0x36ce25486349b63 0x17ea588cb11075d 0x17b268fc6051a3e 0x116c51e47f18fe2))))))))) (q (q (q (q (q (q (q (q (w 0xd1c1b94a3d8986 0x33c456a822704aa 0x8dc11a8b069b6b 0x1c0c25485869b6f) (w 0x18f46604db98e0a 0x36f656e89909b77 0x130c22584a30a01 0x37061b087029b7f)) (q (w 0x130a4f8c9f1057d 0x16c45834dc388ea 0xc6c69d4b078872 0x371e31b85ac9b8b) (w 0x345a6e4c6371a3d 0xad431a46fd8dfa 0x36d40138cf09a2f 0x2c4658882c49b97))) (q (q (w 0x30926e6c6df0799 0xd0c5a84dcf8db6 0x374e1788d0c9ba3 0x1b440a185750a91) (w 0x334e66983ca9bab 0xebc477c23311dd 0x375e5398729057e 0x18e4271845d186d)) (q (w 0x169c2bc8a6c986f 0x376e31687069bb3 0x1b1a6eec2b90021 0x3c40b64ddf8a46) (w 0x1a3c5ba41298252 0x175c32e4de18da6 0x18126f2c6391bc7 0x20ba6f3c5fd0942)))) (q (q (q (w 0x20ea6f4c07f0112 0x37ae6f488a100f6 0x166a6f6c4cf0c99 0x22126c5c4cb1b16) (w 0x6e441b4def87d6 0x22326f8c925113a 0x37ce48b88af024a 0x16326fac5610b2d)) (q (w 0x37de2cf85a702ea 0xf326fcc4cb0969 0x345e6f385fd1a2e 0x37ee49080891139) (w 0x1ea262ac6d318a9 0x37f64c68011001a 0x37fe18683070019 0x380618683071bf9))) (q (q (w 0x2444008800d1175 0x55c36f83ce9c07 0x381e05281a29c0b 0x14e4704c8770969) (w 0x83410582dc9c17 0x3202706c011001a 0x320616f82dd00a2 0xf32701c0131c05)) (q (w 0x364c6404e0f82a6 0x38360098e0c9c23 0x144a708ce110799 0x1e8a709c5410a3a) (w 0x3856454800d0022 0x1ed659987b50969 0x4c70a4e1788d2 0x148c3514e159152))))) (q (q (q (q (w 0x4c45f4e198e06 0x386e494800d0022 0x387631d830b1901 0x367270fc24106f1) (w 0x2e1c50a4d9d8c76 0x29445f4a158cfa 0x388e31d82dc9c43 0x197c33184a515fd)) (q (w 0x388604f8e209c4b 0x389e0a78153117d 0x38a612d825505b9 0x188c3678e191a1d) (w 0x7646434e1987fa 0x27ee4fd86a29c57 0xde2019c0330229 0x9f46c14e2d81d6))) (q (q (w 0x18a46ce4e2f85c6 0x38ce36f85489c63 0xb6a71ac63f1981 0x1a8271bc25b04aa) (w 0x135c4aa46a193f6 0x154c44949fb899a 0x53c4654e398aa2 0x193271dc90d02a6)) (q (w 0x18b43814d2b9a56 0xefc679820c9c7b 0x58a71fc057029e 0xd1c0e88e418a16) (w 0xe2c0058e1f1c0e 0x1c343ff867c9c87 0x391e32082de9c8b 0x3926448852d109d)))) (q (q (q (w 0x392e4b5852d10c1 0x21ea726cb590cc5 0x12d2727c90d0aa6 0x1f941184e51954e) (w 0x11a42594e538e42 0x395e23484b49cab 0x67a72cc13d033d 0x27c00a4e5b829e)) (q (w 0x69272ec0a50132 0x31c43e54e5f814a 0x1ee42594c718a6a 0x11a429e84cf0f96) (w 0x141c2244e61925e 0x2340498a949cc7 0x54c0148a949ccb 0x37360ab8dcc9ccf))) (q (q (w 0x144a734c0290349 0x1b641a24e6b8886 0x220c2b0896c868b 0x14c1e64e399c72) (w 0x1632736c1530342 0x1c0a737c5a316c2 0x1d7c3f44e718d1e 0x1c3c1e282e29ce7)) (q (w 0x39de25486309ceb 0x16323fcc63f0ff1 0x2b9273cc43d087e 0x39e42d14ae59c72) (w 0x39ee1d184349c73 0x22b21a2c0ed0689 0x39dc3824e7d8c12 0x168a73fc7031cef)))))) (q (q (q (q (q (w 0x72c5e54e818a96 0x25416d4e838a5a 0x13bc27a84489d0b 0xc441858e1489df) (w 0x298c2b685869d0f 0x3a262918cb30946 0x16ba745c63f1b01 0x3a3630085ff0daa)) (q (w 0x1a9421f8c130d95 0x52c2a44e8f8d8e 0x110c27e4e918906 0xb1e163837089fb) (w 0x3a4e04880970f45 0xa4a74ac4cb0b31 0x38a474bc2e100a6 0x38a612d8255044a))) (q (q (w 0x385274cc5cb0c91 0x16ba74dc31d0646 0xdc08a46758cea 0x2e361ff8b8c9d3b) (w 0x201274fc3f5085d 0x1992402c61b1952 0x3a243834ca98bae 0x1ab44554e898e06)) (q (w 0x3a8e0958d209d43 0x167a752c5df0cc9 0x3a844584ea796b2 0x3aae34c82629d53) (w 0x14e2756c4691145 0x13dc2244eaf88d2 0x144c00584509d63 0x3ad620587049d67)))) (q (q (q (w 0x1e0411d82190669 0x74070871d0ed2 0xafc16083af0766 0x10743cc89df0f12) (w 0x1041d9421984e2 0x1064ef87890582 0x9c420e82190f32 0x10613880408433)) (q (w 0x228a3c0c2710bd5 0x152c3834eb78aa2 0x3aee02c81649d73 0x3af6274809d0985) (w 0x34ea75fc6390cc5 0x10343854ec18726 0x1b345514ec39966 0x3b161c983709547))) (q (q (w 0x2b5a2f0c4610bc1 0x2142763c22d056a 0xe3c21a4ec98a5a 0x67a766c30d1d97) (w 0x3bc1a34ecf9c5a 0x3b4e1b086771da3 0x3b5621f844309fd 0x18ec0b08e611259)) (q (w 0x11a44d34e618c7e 0x3b6676983729daf 0xdc276dc3931866 0x101c2174edd86c2) (w 0x14c16e4edf860e 0x3b8e31f8d289dc3 0xb82772c25306ed 0xc6c70a4ee19dc2))))) (q (q (q (q (w 0x13e46f54ee78642 0xe7470a4ee989ce 0x1aac4554eeb8746 0x3bbe0a78a949ddb) (w 0x30da778c1a502a6 0x1b347384c37887a 0x1d74001823a9ce3 0x17543f487eb0ebe)) (q (w 0x2292001c5b30496 0x2826504882f039e 0x472779c56b0b45 0x132c2cd4ef581f2) (w 0x1a7e34f84489def 0x29161eb81c71489 0x384a37ec5230df9 0x16f43194e1381da))) (q (q (w 0x304e2dd8c128c67 0x1d926a2c09d1a89 0x1b7434347658c6e 0x2a7631f8a9c8d0f) (w 0x3a4a504ca091be1 0x190475e409b8136 0x333e36e8cce9be3 0x343a66fc6dd19bd)) (q (w 0x1b6444b4d0f8d9e 0x34a631b8d28912f 0xcf255ec0131579 0x138c6f2433d8db2) (w 0x38c61168e309bcb 0x2012745c27d1d15 0x1b4c5c648058d9e 0x33fe2208cfe971b)))) (q (q (q (w 0x3862104c209160d 0x1b6c63e4b078456 0x1dee223877a98fb 0x11da407c5b7101d) (w 0x71c28c44778db6 0x38661168ec28a33 0x36da6c3c6371b0d 0x1b345d14db78406)) (q (w 0x398615d8e609747 0x2ce05980090169 0x31f205ac6d319a9 0x15c423b4c7d8c7a) (w 0x15c61168d9c88ef 0x349a66ac43d19c9 0x247214ce5839a 0x36760958c669a4f))) (q (q (w 0x380a721c2ab0c61 0x1a9c33e4e039222 0x29e40ca46a7970e 0x3af61208cf09d27) (w 0x27b2761c3eb15ed 0x246254ef98546 0x3bee51f85969897 0x3bf61c48403085d)) (q (w 0x3bfe4ad84cd1099 0xb7477082ab0525 0x3c0e1c4842e9e03 0x10f457f4f059c1a) (w 0x3c2624e84869e0f 0x311a785c35d06e5 0x2b52623c38f0712 0x3c361bb83470016))))))) (q (q (q (q (q (q (w 0x16f432f4f0f86ba 0x3c1c2ef4f118b76 0x3c1e40f8b308bbf 0x70443e4f138fae) (w 0x3c5e02b8c809e2b 0x133c45281f7105d 0x172c4d94f198996 0x33840cf4f1b933e)) (q (w 0x3c7e09f81a09e3b 0x1b5c3874f21813e 0x147427f859e9e47 0xa32792c43f0886) (w 0x3c9e2fe85fb00b6 0x17525e0c1d51781 0x7546c747ed8fda 0x3cae6e581a49e53))) (q (q (w 0x3cb61bb82410415 0x3cbe41f84cf1295 0x1e8a506c0991419 0xdca798c0a90146) (w 0x3cd63628f3386c2 0x3cde2fe8de70c69 0x1e9a79cc0131b51 0xc1c6ff80110026)) (q (w 0x4c3e94dff861a 0x264479dc00d0022 0xc1c1c483931e7b 0x38b40d24f3f84b6) (w 0x2a7a168c2d1059e 0x2f2a716cf2d19c2 0x11a429e4f418c12 0x3d1623485ee9e87)))) (q (q (q (w 0x24d2665c6cd1995 0x18ec5424f478aa2 0x3d2e52e86ec9e93 0x2740684f4d9946) (w 0x3b0618d8ec09e9f 0x8ac56d8bdf0795 0x2b541b74bdf87de 0xc84594436f8016)) (q (w 0x3d4636c83c89653 0x1c1a7a9c3411429 0x1a846824f558c52 0xdb41e44f578c52) (w 0x3d6616f870d05b6 0x8427adc5571111 0x16e400680110026 0x3d7e19b8abc9ebb))) (q (q (w 0x447b0c0130415 0x1a9628f86a49ec7 0x3d9642484cf12ad 0x1a064d686811351) (w 0x3d9e448855712d5 0x22c23adc75b0f25 0xc3421747938a16 0x1640ae43a38746)) (q (w 0x348a7b4cd93079a 0x48438f4f6b8a46 0x3c4c74a4f6d8246 0x1c7a7b7c5611e27) (w 0x3dce3d78f71820a 0x3dd636f814d0a91 0x1c4e59887131665 0x3d7a6bec63b1af9))))) (q (q (q (q (w 0x3dde1e783cd07f6 0x3de61fb8337078d 0x3d7a7bdc5af0c05 0xdc27bec319063e) (w 0xd047a84f7f847e 0x3e060a283c69ea3 0xdca7c1cb491d29 0x3e1e11f8f859ebe)) (q (w 0x1c0a7c4cd590f5d 0x3e363508f8b8da6 0x3e3e4038e130e09 0xfc41408f51160d) (w 0x1b4c73b8f8a960f 0x3e3457d86a29cef 0xd9c57dce770da6 0x3da62a18f689f23))) (q (q (w 0xdda7c9c6990d8d 0x11843654f95804e 0x3de60a48f789f2f 0x3e327ccc63f0c09) (w 0x17f27cdcafb0562 0x38927cecf370562 0x1aac45945df8bbe 0x3e862ec8ca09f3f)) (q (w 0x3e8e1c683971eb9 0x3e9636983f90795 0x353e36c8d4f16e9 0x21526d7cdaf0581) (w 0x3443380110026 0x1b443824fa790ce 0x2e0e3688b831f53 0x4c008800d0fbd)))) (q (q (q (w 0x4d46174fab930a 0x9e46c94fad899e 0x4c006820c9f5f 0xe3c7ae86a69f63) (w 0x344614fb38726 0x3ed64a780130022 0x36327dbc49d0cc9 0x1e9a6c6c07f08d2)) (q (w 0x1ab44b14fb98d5a 0x220a7dec9691f77 0x6545018fbf824a 0x281a393c7271f83) (w 0x2c823f8c2710fe2 0x1b4c1e44b218d9e 0x3f1610583709f87 0x2af40098011001a))) (q (q (w 0x1b1c2df869b1f8f 0x2fae217831b17d6 0x101c3578dbd1f8d 0x222a5f5cbeb0806) (w 0xebc1d88271024a 0x3f1e7e0874f14b2 0x2fac7e4c5d90d95 0x24242a98d8c97d7)) (q (w 0x21ec486890b106a 0x11a44ae4d8d922a 0x1ab44894fcb9296 0x3f3e35689969f9b) (w 0x4d47df4fd19346 0x2fae1c98bea9fa7 0x2c827eac3f51f85 0x3c447064b218c6e)))))) (q (q (q (q (q (w 0x3f6631d82429faf 0x1f4a7edc07f12ad 0x4c00687a90d52 0xc6c2df83670022) (w 0x2fac5c4865f0e16 0x3cea7eec6cd0e1a 0x1aa46fe4f3b8712 0x3cec1c48fdf8026)) (q (w 0x4c00688ca9e77 0x7044154fe18022 0xe3c79d41c1838a 0x3f8e354886e9e77) (w 0x3cea7f2c6a912f5 0x4d443a4f3b8b7a 0x1aa44b54fe78256 0x18a479d4fe992d2))) (q (q (w 0x3cee3668beb1fba 0x109437bc6f70cbd 0x2ab45bf44258e1a 0xb044b088870ee6) (w 0x15fc5588ee914c6 0x20fa7eec54b09e6 0x280a7f5c1b1036a 0x212a500c2c11402)) (q (w 0x280403d88411fbe 0x3b9c7ee8feb1fd2 0xb9436686d117d6 0x3eac1388fa7064a) (w 0xc6c3698e030d9e 0x3f7e00880149fbb 0x3f827f6c0790345 0x2a3c1604fe192e2)))) (q (q (q (w 0x152c2968fed0b2a 0x1fc7054595898a 0x221c42084690256 0x15fc5588a6312c2) (w 0x3cf42ca8fe109e6 0x380c7d382711fba 0xe441c48c471f56 0x1b3c36886d317d6)) (q (w 0x10ac1728b890a96 0x197c18d8315064a 0x3cec37a865d098a 0x1e9a212c70d084a) (w 0x26040088013001a 0x1c3437b842e8b2b 0x100c218465f884a 0x2ac60098dfc8def))) (q (q (w 0x292e1608a4b0969 0x3c408183330e35 0x1d3c135826f1b6e 0x1ec6cc8a010e4e) (w 0x21ac4568fe71116 0x69c0fa81e303de 0x21141a484030862 0x260c49f89a3132e)) (q (w 0x119c2f640f19f56 0x37ac32e84c30c0e 0x27d450380791dd2 0x3f9c1da878d0eea) (w 0x1b3c38680f104e2 0xc6c19282e50d9a 0x197c19083150486 0x246a078c6d1084a))))) (q (q (q (q (w 0x3c40fac9190d52 0x3c3c21881e303de 0x1b345f58373065e 0x109432f8321062a) (w 0x3c3c1b940f18da6 0x1b4c0f1826b8862 0xc5419084250d9a 0x3efc1d9426f8cbe)) (q (w 0x3f0238dc3d10812 0x1c6c21881a703de 0x1dcc3bb8a5914f2 0x9bc451807b140e) (w 0x2594485883d04e2 0x1b44369824301e2 0xc9417284250d9e 0x2802078c65f062a))) (q (q (w 0x320c1da426f80f6 0x1c9e3b98a590e37 0x1c9c5c4c8d3057d 0x22945e088850256) (w 0x100c21881a704de 0x20fc7f088f304e2 0x3c44ae890d12ea 0x109436786d10da6)) (q (w 0xc6c192832105ca 0x2e22078c65f062a 0x1c6c138878d0eea 0x1aa4447471b84e2) (w 0x1c6e38d812b1122 0x1c6c4d186a91349 0xb9436686cf17d6 0x2f0432f83150486)))) (q (q (q (w 0x13346c64425884a 0x20d40e2858f1212 0x10940fa471b90f6 0x3fa436986cd17d6) (w 0x109636686d117d6 0x1c9e13881b904dd 0x23ce4d188491162 0x269442587271165)) (q (w 0xc9417288f30d52 0x90c2128fe903ea 0x1b3432f831501e2 0x2fac36786d30da2) (w 0x7d63208ba681e3 0x3d42212c1df0865 0xbcc210465f8502 0x170c12585d491e7))) (q (q (w 0x2b3e0448ace9783 0x311e178807b158d 0xcd434587831021 0x16ec3614783869e) (w 0x1246ee4d8d8b7e 0x26d44974ddd80a6 0x2f445094b2f965e 0x2f4630487809427)) (q (w 0x34c067825d0651 0xfc413f8f5084bb 0xfac2ab8f4c8653 0x382e56f8f2c9bfb) (w 0x2cfa774c1dd0b4d 0x189429c4b3f8456 0xf4c1bf82189e1f 0x65279dc6a90d56)))))))) (q (q (q (q (q (q (q (w 0x3efe09a8f4d80f6 0x1db27eec27104dd 0xf9461e4fe98ab2 0x20466ac8810987b) (w 0x1eba7f6c0551529 0x1a2a7f7c55d0ab2 0x23a2345c3551022 0x120c30248118cfe)) (q (w 0x3fa62ae8fe891d3 0xafc160801d0475 0x191c22c859a9fe3 0x3fa43744ff389a6) (w 0x1564265846c9feb 0x2ccc7f985510aba 0x207c5708a3f1662 0x10843cd879d0f3e))) (q (q (w 0x119c60b446d8c12 0x1cdc3af8ff09fef 0x68604c81a09ff3 0xb7a30bc49b0c2d) (w 0x23c5654ffb8512 0x3ff62a885989597 0x3fba7ffc0a305bd 0x90417050018e3e)) (q (w 0x4fc5ae50038152 0x2f8623e8be0a00b 0x2bdc41286bb1df5 0x1acc66650078dda) (w 0x17ba666d0070d6a 0x1e2441483b31922 0x402623f84c2a00f 0x4c4388500b8122)))) (q (q (q (w 0x403e27c8660a01b 0x404630e84730c01 0x13ba809c4e90b4d 0x40562d385a30af2) (w 0x31aa80bc3031bd9 0x9a45bd50198cfe 0x406e31d870e96f7 0xe6e200839b1721)) (q (w 0x1e9280ec4d71ff9 0x146c06d801b08aa 0x16643768499007e 0x5b40ca81930b2e) (w 0x29e451f881d02de 0xec43c787890e92 0xfe1f081250ac2 0x5be1ae835b1541))) (q (q (w 0x192c2cc86071d71 0x1e743cf8ae1147e 0x1d262a98c988933 0x393202fc05f0571) (w 0x1a3c38247a58bae 0x1d5c6184e4d8d9a 0x407e0448b0a9d73 0x4032810c4a90891)) (q (w 0x1544376500d825a 0x409617282c0a047 0x1fd2813c69911d5 0x20438e4efb9df6) (w 0x1a543825029810a 0x40b631b8660a057 0x13e42d2502f8c36 0x298c2d1503183c2))))) (q (q (q (q (w 0x154409a8830a067 0x2c7402b8a3ca06b 0x11a460b4a3d8c0a 0xa941588600963b) (w 0x10423685eca06f 0x1e6441482710c12 0x1061ec82f30842 0x1984331862b19f1)) (q (w 0x33e62788eb088db 0x9c41d74eb188da 0x86c1a78c852073 0x1bb424b8517101e) (w 0x11543c4881f0dde 0x31dc62f87990f36 0x40ee2a883d90842 0x357281ec33b06e5))) (q (q (w 0x40fe1d983af01c2 0x3a3a820c06f01a5 0xec2821c6c706c2 0x1e643c490459906) (w 0x388a823c1350842 0x12d2824cee10526 0x8cc1ba504b80fe 0x413e19d8ccaa09b)) (q (w 0x192230cccb50c31 0x1ac43244cb58d72 0x414e0448a02a0a3 0xdda592c4691649) (w 0x17043245055847a 0x416646982c4a0af 0x168a82dc5c30585 0x9c46d7505d83e6)))) (q (q (q (w 0x3bd61c58ef49b5f 0x25aa82fc39306e5 0x3372830c9b30aa2 0xa9c20a4cdd850a) (w 0x4ea831c3cb079e 0x90a38cc7190e82 0xbc4585474185c2 0x1d6e3ad83eca0cb)) (q (w 0x2c8a833c4d71359 0x1340c54b238146 0x41ae2478448a0d3 0x176e22485db0d95) (w 0x211a836c0a905c5 0x27ee4fd883b0996 0x2522837c6fd0d8d 0x165c2cd8551099a))) (q (q (w 0x17641918662a0e3 0xc2416f507389d6 0x65a83bc27920eb 0x8f417050798112) (w 0x447d8507b861e 0x16fc2de8f8a9f63 0x41fe1cf86c6a0fb 0xe9c08c50818d36)) (q (w 0x440ae43a7806a 0x189c38350838026 0x3f82842ccb30892 0x2af2843c3fd07f2) (w 0x2ac2844c31d0646 0x1fc5854ab1931a 0xff47aa508b85e2 0x311662287529eab)))))) (q (q (q (q (q (w 0x122602d85f70911 0x1e722fbc2f317e1 0x1fc41b4bf1983e 0x161c5374c1f9242) (w 0x17dc3ee8e94a11b 0x42462348c34a11f 0x2ed674a87dd1769 0x2e92849c2f31bf5)) (q (w 0x154441e509588d2 0x3adc45a5097909a 0x426652089fc9d6f 0x3ec41e7509b9d2a) (w 0x156c3d7509d957a 0x1d5c6cc455f8abe 0x35fe2668d7ea13f 0x42864a4812b1101))) (q (q (w 0x8cc851c37b06ed 0xeca852c2c30846 0x1e3c21082bd857a 0x93c39b50a78f3e) (w 0x2b84324424f8e22 0x410618e9040a153 0x572855c06f0311 0x3e92856c0090016)) (q (w 0x230a857c0111ebe 0x3f7a858c15b02b2 0x41027efc00d0026 0xf4415c50b389d6) (w 0x42ae20690aaa16b 0x3f7285bc0fb0309 0x9641bb50b985e2 0x3f161078fc4a177)))) (q (q (q (w 0x114285ecb171349 0x1ab44ce50bf8012 0x430e3548956a183 0x3472862c3fd0cbd) (w 0x1cf40834d1d872a 0x431e2a88ccc8e7b 0x80e10282030589 0x4326311840d1ce1)) (q (w 0x1baa865c38b2079 0x18c06750cd86aa 0xec447782c2a19f 0x4346355897291df) (w 0x73c41650d392f6 0x1a4c36350d5838e 0x267a86cc39f21af 0x18244aa50db8aa2))) (q (q (w 0x200460a50dd92a6 0x3400987ac982b 0x3bb445950df8022 0x66e09f819aa1c3) (w 0x4400680130f55 0x19d633a86c6a1c7 0x236a872c54d0f5d 0x15444b248db84ae)) (q (w 0xacc0c250e7934e 0x4e438e50e98822 0x1dec2ed4137826e 0x24ac35689308273) (w 0x43ae355892a8bb7 0x6bc43e50ed9266 0x302e1388c0aa1df 0x2dfa878c55310f9))))) (q (q (q (q (w 0x2f0c5c550f38aa6 0x4cc235853ca1eb 0x43de52e86e888d7 0x3ec287cc149117d) (w 0x43f612f90fb854a 0x41f457d83211579 0x101c7ab50ff87ea 0x440e0928194a203)) (q (w 0x43cc0d7909f0f9d 0x1ca41da51058112 0x442652b853ca20f 0x442e23481271899) (w 0x24544568fbf1089 0x2240d78fc0a21b 0x242c4a488a31106 0x154c5278d98a21f))) (q (q (w 0x6bc0dc882ca223 0x101c2018f3ca227 0x22446cb896aa22b 0x445e48d89a51366) (w 0x2244459812515d9 0x443a88cc91b1366 0x31c257511b9b32 0x9c44d040c78192)) (q (w 0x33441b940c9922e 0x89c115832a99a3 0x447e5108a06a23b 0x366e8898d9b105d) (w 0x448648480891135 0x322e21a8ee51915 0x20ea588c2711621 0x4442891c95505ea)))) (q (q (q (w 0x446c43d51258996 0x99a893cfc12237 0x10ba016c02d0466 0x44344b242679dca) (w 0x44a640e8b30a21b 0x1ec0d58ce31b31 0x21b40e6892ea257 0x6ec0da885aa25b)) (q (w 0x6ec0e68850a25f 0x21648298850a263 0x3cf2899c85f10c2 0x10c418c831f0712) (w 0x3446351358866 0x213a89bc0130022 0x438a89cc1b5035e 0x14b44ac50e39312))) (q (q (w 0x224892513b90be 0x44f63568956a24b 0x258489b513f92a2 0x4506296891aa26f) (w 0x392c89d913320a6 0x212c296882aa267 0x165c2cc913b099a 0x45162e589d4a287)) (q (w 0x34263ab87351a11 0x2eda8a3c6ad1255 0x3ec47ea4bb7871a 0x3f7a8a4d07d1ebe) (w 0x72c416514b9082 0x26ca0e0c1c1109e 0x446a8a6c8730a5a 0x216288dc89b2242))))))) (q (q (q (q (q (q (w 0x15844485141a282 0x165c2a88efea29f 0x15448a651518b36 0xc948715153a286) (w 0x453c4d951558632 0x45468a99150a29f 0x342861d0c312b1 0x1aa45585153856e)) (q (w 0x45660f58434a2af 0x166489d84cb1399 0x21428adc58f0b2e 0x20aa8aec1b90396) (w 0x45768ae882f036a 0x20f2523c38f148d 0x256a8afc94900fe 0x1aac4a85161a1ba))) (q (q (w 0x1bba8b2c95922c7 0x3aba8b3c95b21ba 0x3fa8b4c1950f92 0x14960c181890a4a) (w 0x10b28b5cdbd1579 0x1f4a8b6c1eb0632 0xbd47a0516f974e 0x154484b90e712ce)) (q (w 0x10246b44f418dc6 0x45c655e8aa29ad3 0x3c9a880c22b2201 0x197a793c6370c36) (w 0xbd43c5517387e2 0x7ea8bac07b09ae 0x104c218842f063e 0x443a8bbc225044e)))) (q (q (q (w 0x1f843ab911b139e 0x45ee56a8376a2f3 0x45e48ad517d8576 0x2fb48be517995ca) (w 0x45e62c79178a2fb 0x443a8bfc2bb16a1 0x1d5c52991271a86 0x45e48ad87e10faa)) (q (w 0x45fa6a1c58f15ca 0x1aac4c0512799e6 0x460655e8f3d22f3 0x1f542cd91511c95) (w 0x37ac4fd81951382 0x62c0c6811f03d6 0x1614254847aa307 0x163c03482832306))) (q (q (w 0x121c3014283880a 0x11ee1548075056e 0x37ac4fd8aab22c9 0x60c2a581eb22b6) (w 0xa0c0b2847b2306 0x449c33d9181080a 0x45f41c480ff1a86 0x18dc084850f0a0a)) (q (w 0x6d4285870f1db6 0x11ee5f6917a8507 0x425c4b68e4b20e1 0x62a33dd14322a2) (w 0x1144034843d0b0a 0x1d415c4d43841e 0x113414a84490c56 0x65408f8d430012))))) (q (q (q (q (w 0x37ac33d87e10eae 0xaec202843303d6 0xa5618d822d0b1e 0x29643ea8bbb222d) (w 0x163c572874f1382 0x350e09a8ba89777 0x2eec899911b221e 0x6d4084858f15ca)) (q (w 0x4d42968ba89777 0x239c7018f3d0aa2 0xa52838c1b5226e 0x28541c4918101fe) (w 0x2eec32185ad22fa 0x1c3c084850f0a0a 0x142c0da82831db6 0x2af47d942838576))) (q (q (w 0x10148b642958712 0x2eee33c8372942b 0x443e1bc802b16a1 0xa0e1418679224d) (w 0x96488dced30d89 0x450e1c7837306ee 0x454618f915922ed 0x309424284a11f6d)) (q (w 0x27ec25a9122890b 0x9a402e8467090a 0x29cc55382c3058a 0x2cc33d87e10faa) (w 0x45440bd81731bd6 0xaec8bb8435085e 0x8fc1298a950b1e 0xddc1a1823304b2)))) (q (q (q (w 0x2eec8a1838f06e6 0x6d40848283071e 0x3d0483340b38a16 0x5ee2cd8597212e) (w 0x20f441a8c0b1089 0x1d5c394819700f6 0x25b2141c17b0fc2 0x212a242c91d026a)) (q (w 0x14b44e689a522ea 0x163c1419141229a 0x1982141c1b50212 0x1aac4d54bbb8942) (w 0x3d062cd858b13ce 0x392c4e6901d1095 0x4242c7914d0a5a 0x419e25185849f6f))) (q (q (w 0x2d42620c1eb1881 0x318c33c9143889e 0x20f28acc0b30576 0x4d4160896705ea) (w 0x29cc39483b50322 0x45b67db817a8323 0x246a0c8c2710321 0x6448bac9130d56)) (q (w 0x1f843ab910d0323 0x443c197828322da 0xa0e15d850b036a 0x3428b6c6790e1d) (w 0x2e3c048917780ca 0xc6425e844f152a 0x443c1a1916d20e2 0xaec5e491590506)))))) (q (q (q (q (q (w 0xe24059850b0212 0x20d2838d17d0726 0x64c03d883d026a 0x89453e510f832e) (w 0xa0c31c8e24a2b3 0xddc12c825322b2 0x4242c78bc922a2 0x41c41c782250166)) (q (w 0xdcc1c48fb28167 0xd0436c8283a2e6 0xe4c2d68f529f67 0x41c61a086d906e6) (w 0x2ce0598fb39f66 0xd1c8acc3611865 0x455e8ab8f3ca2f7 0x460e35486ab1335))) (q (q (w 0x212a88cd1191349 0x1aac42551858d52 0x1f542cd8f4113ce 0x133442451879382) (w 0xac56a518992ae 0x46360778378a317 0xaec8c5918f99e2 0xfc44851918166)) (q (w 0x2514470898f1366 0x2246c551939236 0x247413889a69b17 0x453c748896aa32b) (w 0x3a464d9854b0aa2 0x43068c190c1135d 0x453e678802b1b69 0x2f8c6da519797c6)))) (q (q (q (w 0xddc11f82bb2333 0x46460599191071e 0xe4c56e8ec11f09 0x464405990c11d83) (w 0x2f7e19b8bdea337 0x32842ee843f1a05 0x340e1c98373066e 0x4644059919b2182)) (q (w 0x466e7d090c0a323 0x26a48cec6ad1331 0x46867478376a33f 0xe3c11491a3844e) (w 0x2cc8c890c12336 0x1f542668e508167 0x4646356899e9ca3 0x3a228cdd1791579))) (q (q (w 0x18a418d866508b6 0x2af40068b50a34b 0x469c20391a4a34f 0x28446e3904f0d9a) (w 0x161a8d2c8cd17d6 0x29bc28587030812 0x46942df84450b7a 0x1b342c782bb0a0a)) (q (w 0x42f46808890a353 0x2245884d019236 0x246c4d289592357 0x265c8d58950a35b) (w 0xcbc8d686ab1226 0xf441bb823306e6 0x46a41c78321085e 0x233431c8d2917d6))))) (q (q (q (q (w 0x5d42a090aca353 0x32343148c550a83 0x2f8c02b820d0522 0xd041fa8fd50796) (w 0x34a415d86cd2352 0x440068f60991b 0x32345f590c09ec3 0x4d44a44c8d8166)) (q (w 0x65c0c980892242 0x443e8c3910ea15b 0x45aa6a5c4071a95 0x46a61b991a722f2) (w 0x26ac4b591251121 0x2ea44b3512592b2 0x458a4ffcdf313fe 0x414c4b14df38996))) (q (q (w 0x1aac3ab891312a2 0x27fc6f9859b0fc2 0x94c2178409224a 0x3b4c3638d4b2352) (w 0x6d415d86430a16 0x2cc46686cd191a 0x27fe1b9833b06ee 0x24406880671669)) (q (w 0x10240fd44bd897a 0x94c21a84bd085e 0x2a5456a822904ae 0xd0c4ff8505089e) (w 0x163c15d837306ee 0x27fe05988cd0212 0x449c8c08ed31a95 0x190c1c783890d9a)))) (q (q (q (w 0xe4c05988cd0576 0x244a6f9cc8d13fe 0x6443f051278d56 0x461c8878597221a) (w 0x39fc3828c410a96 0x42320c8c1b50812 0x36e42038abd088a 0x450c1978ed30322)) (q (w 0x37cc5e485050a16 0x27fc1c48393071e 0x1b34646858f0576 0x2adc89941918166) (w 0x44ec04484cb0a16 0x163c53d89ff939a 0x37cc1c989fe9be7 0x12f442549ff8b1e))) (q (q (w 0x2b5453c82531f7e 0x113c3c78a1b0fa6 0x392c2828c0b0896 0x45044d2832f0686) (w 0x36f41b983770a16 0x2f2446682bb14f6 0x3b4c71e44bd93fe 0x141422591430892)) (q (w 0xe3c4c891151e7a 0x16b482784bd0726 0x64429689ff1792 0x6d408482bb0d9a) (w 0xdca0c8cc8d0166 0x430415d8be322f6 0x188c3508d4a897b 0x4302350c6cf080e)))))))))) (q (q (q (q (q (q (w 0x12f625e89ff8726 0x2b541b9800b068d 0x1b1c34d837704b2 0x64425e4dbd9942) (w 0x12f6727890a8323 0x1a8a6decdbd2181 0xe3c69e46a38a3e 0x45cc2fc904f1f62)) (q (w 0xfd47a8907d0c86 0x38f646682bb1be7 0x315421985410419 0xaac1528be30a83) (w 0x15c71e8bc90522 0xaec1a08f510796 0x6441fa86d3191a 0x3e3c05a4e3d8166))) (q (q (w 0x2bec7c682ab1f86 0x343c0ba86869c9f 0xdcc7be8f5f03f6 0x31ec6b58ca104be) (w 0x97e1fa907d0726 0xdcc1bb82531ebd 0x3f0e1fa907d1d3e 0x4302846c38f234d)) (q (w 0xaec542864304be 0x64464681090b1e 0x315212fce3d0166 0xac40fd844b1966) (w 0x35ac1b98fc31efa 0x41f42c7839318f6 0x36ec5ef8e4f07ea 0x38f415d86d307ea)))) (q (q (q (w 0x97c0c88109191a 0x3b6c87040b38166 0x1ab43c941918166 0x3b6436341fb9156) (w 0x1e4e35488b284bf 0x3b02646c39314f5 0x34f47544e3d9f42 0x64605981911c9f)) (q (w 0xa9415580ed0a81 0xd041948f510796 0x4382194c3f50da6 0x2ce05981910726) (w 0x3b120c8c07b1b5d 0x2af400680130416 0x15061cd84050022 0x444c420839b1fbd))) (q (q (w 0xac41954ed98372 0x10b6209842c9fbf 0x455a887c6a910e1 0x444e1cd8b91080a) (w 0x2e42899cd8f1f4d 0x10ba2a0cadd0a82 0x3efc172874f0e46 0x4d413881b91fba)) (q (w 0x2244895896a8e47 0x4162895c9b31096 0xdac63d513b80f6 0x14841af5157a23a) (w 0x21ba1afc373022e 0x2f6c40051638d5a 0x45ee17a8ded22e7 0x79c2a08b4f19f5))))) (q (q (q (q (w 0x33ee56e91a0969f 0x33ee67d91571865 0x21a258fc5cb163d 0x468643891578d56) (w 0x3bc6da51a98166 0x46ae1b983770056 0x46b612f8c1d2181 0x322a8d7cee50869)) (q (w 0x46a40f391ad0576 0x95c66851ad84be 0x11ec668c3770a0a 0x97c8d482bb235a) (w 0x37228d5c2bb2356 0x320c01f4dc988fa 0x214c4329139109e 0x4544899513990ba))) (q (q (w 0x46a2899c1eb142a 0x46041b9515184be 0x28541cd8435063e 0x40f42094a1583e2) (w 0x10b28d4c43116d6 0x10b61138225063e 0x7c412f8a152351 0xdca50ad1ab22a2)) (q (w 0xe6c5de8f0d9e1a 0x10b41354bbd83e2 0x45440f88a15177a 0x2182135d1ab0576) (w 0x20ac3918a158a16 0x2cc135885910d6 0x458c059858f2266 0x216443988692272)))) (q (q (q (w 0x10148c0426b8166 0x15041b9833b1722 0x1c8c0f391ae8e47 0x2e468cd916a8e47) (w 0x9aa5dec3730676 0xfc44447238e46 0x267c468893d12fe 0x1aac8c951339226)) (q (w 0xdcc197913304be 0x99a6cdc7231b36 0x89c133c2250826 0x10d41568bbc8827) (w 0x7c421681f10862 0x10b613587231b36 0x44a391cb4f2225 0x95c1b9834701ee))) (q (q (w 0x79c391822706ee 0x3c32089c42d04d6 0xaec209837322b2 0x10b48608113085a) (w 0x95e26b8b328227 0x44c455825f1f3d 0x9ae1c991a08227 0x44e05981130722)) (q (w 0x44c0598beb2341 0x2cc53d91a08827 0x10b608984091956 0xb0c4ef8c151941) (w 0x135c03d83770466 0x20ac216886f221e 0x21442178d6905ca 0x1024655841310da)))))) (q (q (q (q (q (w 0x32ac13580b30226 0x104e08980b30812 0x10b643786ad10d1 0x9ae059826b22a1) (w 0x4492391c39114f5 0x34a463f87230a16 0x212c1728bdc969f 0x1e343ba913b057e)) (q (w 0xddc1978233076a 0xaec5a790bd06e6 0x1c8c48d8891024a 0x1c8c44881af0722) (w 0x2d3e089826b0826 0x1aac4c08cd12349 0x9ac20982bb0722 0x258a5decb4f0226))) (q (q (w 0x132c8888c158a16 0x22244cc89510112 0x210a655c6ab18fe 0xafc89d82e517ba) (w 0xed4119878d0eea 0xdcc1388377065e 0x32ac4898ad9132e 0x44c13583910826)) (q (w 0x2ef65a786ab177a 0x1aac5de81af1111 0x2752209cb4f0826 0x273c4414b4f85ea) (w 0xe446de4b9d973a 0x100c129916a977b 0x2f76218843516d6 0x44c13584131779)))) (q (q (q (w 0x1c8c7cf44138576 0x104c455826b0226 0xaec089826b177a 0x9ae5448a7c8227) (w 0xe4c36c834119ce 0x2cc438886922c6 0x44c60d84138226 0x38f48d18d028e47)) (q (w 0x4304089839115ba 0x455a391c4130e46 0x44c60d87230166 0x1c8e39186af2182) (w 0xb02302c20d0c09 0x221c86f4a219442 0x41f46e28f8494fb 0x384c05a4a8987ea))) (q (q (w 0xcac7ef82a518aa 0x3a7c15d8d3d1512 0x3f0a544c1130e46 0x1c8c0898a89044a) (w 0x5746a6885e9513 0x47c510836f0112 0xf2c5ef82690516 0xc7c7be8fa71faa)) (q (w 0x2a246b481f10632 0x3a7c21882e5034e 0x41f436980b30576 0xdbe391811307ea) (w 0x3e9c43883291fc5 0xe241c88393071e 0x44c059872306de 0x21441c88e4e86df))))) (q (q (q (w 0x2ce1b781130166 0x10141908b9106e5 0x7547948431086a 0x3e540b181a48227) (w 0x142c56a836f8012 0xaec391cc4f06ee 0x2c4a544c0b30226 0xdcc19d8a89044a)) (q (w 0x20b2089c0b30226 0x457c41a884d1182 0x11fc7e24a8980fe 0x10d41908f0c9627) (w 0xdba5c8c1d51e52 0xddc7868ad516fa 0x309436d8b91162a 0xdbe08980b30576))) (q (q (w 0x1c3c3708dcb0a8d 0xd845be86c50caa 0x2c54786835d085e 0x2cc15d8b9106e6) (w 0x44e1b781132182 0x322a1aecb3112cd 0xaec08980b303aa 0xcec133872286df)) (q (w 0xaec059826786e6 0x1aac4cb436f86de 0x1956355899e8a8f 0x33ec86047239366) (w 0x1723 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,515043509127709532471063355532),(22,6789194545575311499273),(25,905311496300560519),(31,20771215915279992755492794126762762269),(32,20771479611373918284407259527203119136),(47,8707709976289488486413),(77,932325396946477086),(89,106113476075567),(90,1139516821147566234),(99,71334740848004539675189385),(100,8855491099955487432747),(113,15532383704339938705427),(114,544757697290793403921059741836),(120,1139548710609158337),(126,117110136316040),(137,76171218835662161023082543),(148,703177750965524787600633831443),(155,122407096840672632358789126),(156,76473745650163271243071657),(175,981886983952629915),(176,1076465869292830766),(183,1085473625216540847),(189,58491143576038367689573320933884944416),(192,121508719665298),(200,264937304471297597586477891601),(205,716158662683533451),(208,788217906391629969),(224,702645114417979425),(250,936862533691859083),(253,14698135582),(257,166029410197518),(260,29922832695026112912244742),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(268,155186539809360769894013406616960666820642),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,194621209362531),(284,1324083581899038726),(285,1324114368224616454),(289,1425454),(295,16616688727486171559200521059907477510),(299,111225787599529899735777297),(302,4868293345967603203088656224075916),(303,16711631032),(305,16712106153),(306,16711352457),(307,623995229164654230420847845532),(309,619045284240948065483298848935),(310,2170465435547780508135207559380998),(311,225322920576877649162462814225),(314,2028384577127457100133599765872650),(315,2150183021712667094620374800023562),(321,76171551102262407803134130),(326,837765199746654346),(327,1053944579064430763),(328,1053937981860438154),(329,1053944578930204810),(330,623997346629702119525748932776),(336,212523165492200682788326650029407069528578917757329434),(350,94902890714776554564698127),(355,828760199850746027),(360,1076457629465960595),(379,282280554500868013210067943441),(386,2271877479334687806636249575604240),(403,7084382987553988771984),(404,9335146982121907003550),(406,8855301946026721869968),(410,1378164161628233746),(414,1121529913046163637),(418,133603280773267),(419,1089973376486105234),(425,37782510927659966457446429),(427,517249969341432039186687935647780430217282),(428,128150416794022560659816468),(430,940906973449409311594649436220),(431,101165808451737),(439,623995229164654230418834071599),(461,106115020071065),(465,1121502422705234089),(467,1121489226216669329),(521,7121154864763949031471),(530,869298093987979409),(534,16241590296),(541,14794739153262386675778),(565,1558304301049438219),(566,616566986126428274670519582893),(567,12175328519691929477130),(571,9335110971468977643707),(573,12349456552),(578,9298140900131283918875),(580,130305953980587),(588,6511279955996864819152294406127648),(605,1026944423991804107),(606,8265123232005697019962),(631,1026944424327389329),(638,8265100726655300206736),(652,4612122915974116933661),(658,465519862336850895076083253388),(669,1094498417932353582),(672,9187347844601784541337),(675,15704465514),(687,123314123386407213708361757),(689,2515266406971510306941989988876316),(691,1026944424931451080),(694,1139536064883155144),(695,75566276427611317466275994),(696,1117025214578155693),(697,623997346519066714172261376202),(708,1135030266232520860),(709,12987016787981636993041),(714,98967590600806),(725,16644907175),(726,1917155),(727,1982691),(746,13282196222757367775272),(749,16241918016),(750,131957033337000),(751,5111781311226268844893317172134056),(752,1117024664621293736),(763,111225344855148633803726895),(770,619041959399944847105205551238),(775,4237577169922119083631047376055497164277121058),(778,13429734148749316948012),(779,2515288693821595332952751874785324),(780,2515296122368525333366585419956258),(786,1562782060006162458),(791,1135039063399415980),(792,1080994218401956012),(793,1135037413930541228),(794,1135039063399170220),(810,16912449657),(815,1094503914685292717),(824,1130538209128112274),(826,136904432877747),(829,7140032177226632345236223594078240),(832,9298249016208954138736),(835,1058452027854921882),(836,5111781311226268831379221902876872),(837,19940793260981850140194676532354359330),(838,13724936101522781667380),(847,9335156008563756302517),(848,76473708765686170631176365),(849,136355885498548),(850,138554908754100),(851,76171551124784806201032882),(862,1020099166546597742856454406176),(891,1139516820946329760),(894,134706416558269),(904,14351864145614343323654),(905,37783101309053563100954672),(906,14499438098204019736582),(907,297135835857880420980431011864),(908,1825580289944514897476308764278790),(909,38884340952089902338810253204984905775),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,16913465468),(914,3023169),(915,264948488215770193770485899281),(916,3547451),(917,37783101309053563839307836),(918,3350797),(919,3186959),(920,3481873),(921,3514641),(922,3547409),(923,14315123789751604543522),(924,14499591230488700059682),(925,3186967),(926,1765424249612419078),(928,1071953479478657070),(931,3416349),(932,1558298803491528733),(933,3547421),(934,3023135),(938,14315123807345938333762),(939,3547423),(940,9298280542513038786761),(941,2515266397298923014271456770277404),(942,14499591248083033849922),(943,3186983),(944,8781708638811390615694),(945,15973703867),(946,1085496717980950733),(949,3350823),(950,14942313105852063088706),(951,2974049),(952,6146189136449948229232385472061454),(954,3481903),(956,34155991687194967395319822),(957,139104932987093),(958,34458075442046894512341010),(960,13355929156955920621615),(961,4427745561524495081490),(962,3350845),(964,3383611),(965,309519165923712734181814820878),(968,309519165923766777377276010522),(969,136350045986846),(970,80273610948675),(971,80273610948709),(976,3547457),(977,711649014735487006),(978,616566986126428281817613803696),(979,80273610948710),(980,1089951383434608754),(981,1080944184179867760),(982,702641815480746012),(983,15052993570294320398402),(984,123708011438234),(986,309519165923712745178675937294),(988,3481935),(989,3514703),(995,2842945),(996,2842911),(998,3514715),(1000,1085473625417687185),(1001,1116972981198831736),(1006,3023201),(1007,1053922586415644778),(1011,3383655),(1014,2434149150677748454006948261855266),(1015,34156139382775536758947882),(1016,32644945066125572801159182),(1017,3948044635120968785962),(1020,1058448728514674830),(1023,16040878255),(1026,1139543212648267957),(1027,16645005491),(1031,297140974714950986839901093940),(1032,1126033512672960563),(1033,136355885326525),(1034,3449209),(1035,1085491219147604103),(1036,557139818393957665187208216715),(1037,3579064710499651502097),(1039,3416445),(1040,1562766664964194318),(1044,3383659),(1048,229254349152282),(1049,139104530342095),(1066,684627416971264024),(1083,2842959),(1084,76171219038350535755956427),(1099,1094477525197996179),(1100,125359158288584),(1115,8892402621749313249456),(1117,837749804301860922),(1119,864771402066083904),(1120,11585118278274758623261),(1121,927821796849270862),(1123,981864992377716826),(1125,1008886590141939808),(1126,16980533486),(1127,7822338331537795268742),(1129,1507367),(1131,1418702609883955260),(1133,11678310537),(1135,13826064527),(1137,11946549383),(1139,1135006073687965820),(1140,75566645434563581109944459),(1141,1085492868750647503),(1143,6369424386943154460106032605773838),(1144,34155991763778153507848224),(1145,11806425149670160719904),(1146,623997044324487280414646984908),(1147,1085492869220409551),(1149,157786093346842),(1150,3394610769566388969486),(1242,864786795631353905),(1243,1504264404458922058),(1244,100954456603869165722206282),(1245,1071970524325290126),(1246,911181903773496907051444265040),(1247,11142049619144025038865),(1248,3383583),(1249,2629919),(1250,1117015860474355808),(1251,1117015863091576921),(1252,8892393620597372199057),(1253,1292568831210160160),(1254,9150666047626010296409),(1255,10551947470165694996502),(1256,5801383230797183359292692140400662),(1257,6420237140058287759494),(1258,34155991763778151360233489),(1259,1508741613055508512),(1260,1292568830941724704),(1261,1139548161054187691),(1262,8264979067335235330075),(1263,3383599),(1264,12986944725439260139551),(1265,981886980193509403),(1266,2892063),(1267,1080943082252017745),(1268,8855148803293056737310),(1269,619041957665775254447137857670),(1270,2028448957264014187371642338213922),(1271,133603213557894),(1272,1445681871819456550),(1273,1458233),(1274,3481963),(1275,1026937277300465809),(1276,2515288693821595256373964144181282),(1277,1080977169931051089),(1278,11806425149669892284448),(1279,16241926329),(1280,225322920576877649162462814222),(1281,10551947470165694996494),(1282,86441775180659589822799886),(1283,11142315338119512449038),(1284,1008911880251637793),(1285,1094477525801844870),(1286,123706803478673),(1287,14630723674),(1288,16644907176),(1289,309517654212968340240143417392),(1290,133600864059416),(1291,14020088512500382261301),(1292,13577348635934796931113),(1293,109962371203209),(1294,1085492868750647430),(1295,9224457533569333829771),(1296,14508844018487257410519054),(1297,1445688469694529562),(1298,309514328670813196232205615135),(1299,123708011438222),(1300,1139543212648366288),(1301,15973834971),(1302,76473782548160517928403146),(1303,16980492507),(1304,19647258394216945615552526),(1305,3121505),(1306,132506252337312),(1307,16778911919),(1308,34156139261164601313984526),(1309,76168193357941247314985006),(1310,5071191731404422082588666576322699),(1311,3514721),(1312,2892097),(1313,1445708812874547232),(1314,29319845686888028321480733),(1315,132504104542368),(1316,132506252288160),(1317,24181431311148993462222862),(1318,2951834862555524022286),(1319,1292586425543950368),(1320,3121473),(1321,3383643),(1322,2892123),(1323,2842939),(1324,3416379),(1325,2580767),(1326,3121499),(1327,1134987379708313724),(1328,1139536065151492256),(1329,1139536065151606984),(1330,1139531116141191322),(1331,29319845722916825407553568),(1332,1445681871819423758),(1333,9335178527110843547804),(1334,1026944424327389391),(1335,139105000005852),(1336,101716503879814),(1337,3547439),(1338,1139516820342284448),(1339,1071960626908471438),(1340,3514655),(1341,139104933011640),(1342,810742502202245148),(1343,74957828291418468139728920),(1344,932347937941610635),(1345,139105000005820),(1346,16980492475),(1347,788217906391629963),(1348,427436527956641316073051350743493334392847),(1349,1126033512875180210),(1350,9224214307851964899467),(1351,2892079),(1352,120409073901710),(1353,7084265876919165763648),(1354,9799024774),(1355,8781708627814328426662),(1356,96217939001483),(1357,102816082550923),(1358,1062978718233223343),(1359,113811198828698),(1360,1085473625686343855),(1361,1139547611231699122),(1362,19647258394225192422604814),(1363,3383631),(1364,2892111),(1365,194069171658766),(1366,3416411),(1367,1139547611097473208),(1368,1089970077414260850),(1369,139104933011688),(1370,2744607),(1371,157785287942158),(1372,1085473625686253728),(1373,1139543209829310624),(1374,1026919683100868776),(1375,1134992872366907451),(1376,837755299443515453),(1377,8929061886975671803965),(1378,16712106185),(1379,19647110820264355939139598),(1380,1067478470241165512),(1381,8781492448984833335435),(1382,932347939015483531),(1383,23878056036510077672480790),(1384,9334975834338937225364),(1385,72846562326912168728305798),(1386,95668787273862),(1387,74962293218737005824180392),(1388,837756402579324955),(1389,1126006022265544874),(1390,16711983288),(1391,12550865043),(1392,3481969),(1393,1914091971019407408),(1394,1135030266030686301),(1395,9224444022772263788717),(1396,1135039063399211180),(1397,1080987070167130256),(1398,94905289007684416478355482),(1399,11806208971939372072977),(1400,19647110820272602746191886),(1401,6494024117452704669832),(1402,87421711761561),(1403,37783211921949166198521888),(1404,1445724207648047164),(1405,5132063721132225743661129644015788),(1406,9298010295746184970396),(1407,1135037413930401964),(1408,1126002723596443802),(1409,19647258443769736931311642),(1410,11806208973589243494429),(1411,9335169523210190807213),(1412,11142315338119445266446),(1413,19647258394225192691040270),(1414,1053944579265749130),(1415,132506252443855),(1416,32340979549720044529565710),(1417,8080606261020428746886),(1418,76171218835662161023672476),(1419,9150422825756194070571),(1420,75566829690313690879967366),(1421,9224444022773874122891),(1422,104576031414278396255363103),(1423,111225640025575111036100625),(1424,1139543212648317098),(1425,932341341543014539),(1426,109411771653779054783848495),(1427,3416427),(1428,132504104698025),(1429,1026944424864284879),(1430,1080959577744744497),(1431,8855301942176215605295),(1432,14020088508102268911676),(1433,13577366650333239574576),(1434,125358554341580),(1435,7084252354570109820987),(1436,936862535503962271),(1437,74962293218737005824442568),(1438,981886983818403978),(1439,1116998273120706712),(1440,7084387452663326171179),(1441,1139536065151606991),(1442,9298280542513307353300),(1443,15973720283),(1444,106696890622551815101317200),(1445,16711614569),(1446,1121530463741837512),(1447,34155991763778151293124625),(1448,11946803334),(1449,106115020226720),(1450,626472622171621151705392586952),(1451,15101239456),(1452,1085492869623087313),(1453,1135044011537268948),(1454,720663361889640587),(1455,16308986022),(1456,15101173920),(1457,11946737721),(1458,1094503914617913483),(1459,133603213525146),(1460,8818412964777196601498),(1461,106115221528736),(1462,139103322202320),(1463,8818327372738400362545),(1464,136905573867689),(1465,1013397337668722827),(1466,1126034063570518203),(1467,9298280542513038762185),(1468,8154384215269987958920),(1469,8781519470030828453931),(1470,12349513875),(1471,104576031414278396255133725),(1472,18136064199188913963876366),(1473,1139544860909068461),(1474,11806479192865420607517),(1475,1126033512673747122),(1476,1360188245757255722),(1477,13356005721448725102666),(1478,1139531114798727325),(1479,12416385161),(1480,76171255940823339219927184),(1481,623994626362167588914137374928),(1482,1126034609567867050),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,34156139261156903793066016),(1486,86446239585456102966550550),(1487,16309403835),(1488,5756068777307792465944),(1489,5132053817914142915542930924675276),(1490,12765709902292852490266),(1491,1071971074416271499),(1492,3579082731499056005146),(1493,76473782534648069174714573),(1494,87421443252366),(1495,13577312604388663763017),(1496,986376289995956366),(1497,3579064711052628934688),(1498,34156139369260889183739936),(1499,16980582581),(1500,1139547610829095133),(1501,8892402614602286325936),(1503,97318457368710),(1504,1621361843598065703),(1505,2974031),(1506,11342651527),(1507,16309403883),(1508,16309379279),(1509,34156139337730741036646417),(1510,15101296721),(1511,113810125045899),(1512,109412398870107956040917039),(1513,309517654397557380915957006361),(1514,1020134531095282268665092472864),(1515,1121530463809020113),(1516,2434178864865468816020628893401122),(1517,227054520492046),(1518,76471679362598496122437752),(1519,9224425985283003424942),(1520,8781708645408662216839),(1521,1425555),(1522,24181431311140196295327758),(1523,1126033510123397274),(1524,75566497644411818020651146),(1525,139104932995265),(1526,1507463),(1527,16712007849),(1528,11843931192791401103408),(1529,133605965267144),(1530,1562802403186180128),(1531,3579082731498519134234),(1532,29319845736435870962507807),(1533,15906644173),(1534,11879653542),(1535,106114818842790),(1536,1126036812349587637),(1537,37783212016548400826384464),(1538,1121528814407164113),(1539,1139547611231781084),(1540,1855536378965262368),(1541,94904624852840169098043423),(1542,16711467161),(1543,62870046267194771252543623),(1544,1126028562253856915),(1545,131957033336999),(1546,16308289626),(1547,12765561280205473407007),(1548,123708817023135),(1550,16309428459),(1551,7600923328665922953231),(1552,3579082724901046706193),(1553,8892402629995650195627),(1554,16779190507),(1555,3579064711052628590606),(1556,619041959436878880848242917580),(1557,10738720907),(1558,15101173963),(1559,2951834853758357159953),(1560,10551893412126692425745),(1561,16712106177),(1562,2914918847612801204238),(1563,1135039612953682121),(1564,157786026098714),(1565,76473782561672416254984396),(1566,123617277192009961460531234),(1567,4612172457219889520669),(1568,106114483200145),(1569,104576695564619044209549341),(1570,1292595222710714416),(1571,19647110815760756311769105),(1572,24181431311140196295327761),(1573,981886983818403975),(1574,34155069322960886986653713),(1575,16308961427),(1576,466995),(1577,2312442302471295236162314572079122),(1579,106114684551229),(1580,106113609998385),(1581,1878069771875614780),(1582,1855613346994094172),(1583,309514329630174497402702397472),(1584,209463139852314),(1585,16779190479),(1586,235851418918938),(1587,194069977063450),(1588,1085498366040080493),(1589,4612208486567805157402),(1590,37783211921963459849707549),(1591,563013731203112989),(1592,414381198799355918),(1593,19647258430245742634549270),(1594,4169450606598088679498),(1595,309514329630138468605683433504),(1596,14020088505352482938909),(1597,136902151209136),(1598,76171182131347190535807180),(1599,16980467919),(1600,8781442908838840983698),(1601,1507379),(1602,2271899778577775247328590166507564),(1603,87971601719431),(1604,123705729687694),(1606,139104933011649),(1607,5132068675008003069529822743593160),(1608,1126020867819135003),(1609,76473745632148873740386504),(1610,16711688309),(1611,14020646961052125724729),(1612,1558296054712459293),(1613,1558314196654317597),(1614,34155991687204313848217632),(1615,14020088509201847386163),(1616,16712007873),(1617,1558314196654088221),(1618,72542670453353451890245776),(1619,133055538430126),(1620,9187564045973885362352),(1622,75566645439072129009819853),(1623,29319808829428677921341469),(1624,1558304301117038671),(1625,1139536064882999453),(1626,13577348635934797013040),(1627,309517654212968340240143351840),(1628,11806353092076122865689),(1629,14020088509751939129436),(1630,190225914232923),(1631,227055325896730),(1632,15973834939),(1633,1085473625686147217),(1634,9224430485583491711115),(1635,132507124990153),(1636,1085498367919333552),(1637,1139544311555596466),(1638,37783396411922745173442592),(1639,1058466873409495179),(1640,1094475875863462041),(1641,626473226376046830916977508490),(1642,76473487400253688167121097),(1643,1135043461982617778),(1644,1135043461982617789),(1645,29319845686869884500394006),(1646,9224218816400803995787),(1647,1058449279075721355),(1648,12349300883),(1649,1292601818639228957),(1650,4464548965583463874585),(1651,133603213639846),(1652,11843372707404541722672),(1653,1441253589946695712),(1654,1589839395187032124),(1655,37782916796570231252451357),(1656,133053390569618),(1657,1458311),(1658,1441253589946597408),(1659,1504289697051574351),(1660,1085492868750647441),(1662,9298280542513307353309),(1663,1135044011537342665),(1664,6369290704535133481699118665924639),(1666,9335178535360469106861),(1667,4612172457770786193434),(1668,8782503735888453515113983645982734),(1669,11806479192865622130720),(1670,11806479192865622065184),(1671,1139539913106481325),(1672,12550717587),(1673,16712097973),(1674,16711852213),(1675,5111786262684194522499162911883418),(1676,9335178530961013186717),(1677,139104932921557),(1678,92919471218833),(1679,619041959399944847107890200714),(1680,173179256135706),(1681,76171514204273411884744904),(1682,136903493353653),(1683,56221876695604885525307527),(1684,16980517099),(1685,34155991763780352531103776),(1686,1445681871819456526),(1687,1126031863943119022),(1688,1445708812606111776),(1689,9335178535360200933549),(1690,1860048775021191242),(1691,1661890391416889418),(1692,134705476894920),(1693,869297544769175725),(1694,16308986040),(1695,237499880955918),(1696,1445699466152894481),(1697,29319845736440268606144543),(1698,932325396946477102),(1699,9187564044322335940742),(1700,9335174032309725266120),(1701,9335178535360066494637),(1702,15772377295),(1703,8966135536155113177242),(1704,123615100291544634567647238),(1705,1139544862318485724),(1706,8781587041621250498699),(1707,8265136760399987286172),(1708,123616834470152191827386402),(1709,8296297843674519892463142905856032),(1710,34458075464564892649193490),(1711,11806479192865420779552),(1712,114859759342597481028821024),(1713,1071971074416164939),(1714,117269494144196338226946082),(1715,37781330205425513064038426),(1717,136902151209120),(1718,851739018086828855079337123847),(1719,122407096840658888262115334),(1720,1026944424931295389),(1721,1026944424058880157),(1722,13429788193594314203180),(1723,11806208973589042167833),(1724,122105197422654854925770786),(1725,3579078226246403072026),(1726,1085463728873414798),(1727,309514329630133965006056054801),(1728,8892402596458196713614),(1729,71939720181062681064751242),(1730,1126020867820175507),(1731,1085496716772638891),(1732,194069977063498),(1733,279803768576604378913216659487),(1734,2040037),(1735,869295895300276381),(1736,10738720903),(1737,1126003273486385299),(1738,8892402629995650326701),(1739,94905289007702009469853725),(1740,10551947455322220896270),(1742,1589821252104052765),(1743,19647258443765338347929626),(1744,16711565465),(1745,71939720181062681064857742),(1746,16616688737389691836617105506075492358),(1747,309519165923712737481087778833),(1748,8781438389294415822982),(1749,8043465016613079097377),(1750,95667914694790),(1751,32340979549718945017839630),(1752,11806208973588706598929),(1753,1135039063399309484),(1754,1089973376083181702),(1755,2089335797133173826439968242941962),(1756,626473226745148367570164220060),(1757,15772278971),(1759,594283158208386356740013293710),(1760,9335178530958865768627),(1761,8781587041621451587723),(1763,16175194339),(1764,5071199159044583976362225261985930),(1765,1089973376083181711),(1766,986391685037899935),(1767,16175161563),(1768,133602340921478),(1769,96718677547955175890878481),(1770,1139531115805270173),(1771,130873008645351149733797930),(1772,8412728729037641613469),(1773,9335178522163913654445),(1774,584376614251204040031361687691),(1775,136904030462136),(1776,1139547611231699131),(1777,9187564047075276095689),(1778,1121528814205788361),(1779,9224444022773874532522),(1780,711647911263723535),(1781,927828394320977935),(1782,13577312602188029493265),(1783,8264843975289668640829),(1784,1013423729169260689),(1785,626471110977457636775497785518),(1786,12987070831177165439005),(1787,76170628652456088264343707),(1788,12322934001327489499150),(1789,7600923336362504347663),(1790,4612208486016304275485),(1791,8412584591307564245094),(1792,73147133340642768407642226),(1793,837768498281513018),(1794,986391134678106271),(1795,96218006151303),(1796,1562793056464879630),(1797,102816686661770),(1798,71939498793112749145948328),(1799,9224218816400468467851),(1800,75566645222872955261149354),(1801,16242155675),(1802,810742502202261534),(1803,309519165923762285324668370958),(1804,9335151509361906786461),(1805,864790096045736000),(1806,8892118868581959295122),(1807,11946811527),(1808,7084337941660231131200),(1809,1085464278964977830),(1810,76171219038350535755694252),(1811,7084391984856363483200),(1812,8781704123665549222057),(1813,87421443252359),(1814,932346289680801930),(1815,71937949244090909535092874),(1816,1139547061341249709),(1817,990912328102273178),(1818,15772115119),(1819,833262149740863630),(1820,9298172442926029996188),(1821,8264857502583775559738),(1822,136905372475579),(1823,102815814115483),(1824,8965955375125843034250),(1825,1080994218401956011),(1826,1099011915781652655),(1827,932341891634380942),(1828,9150287705671201398812),(1829,9150566928848098377817),(1830,1139547611231649980),(1832,13023838208638473871374),(1833,282281160255261575416230772770),(1834,1504261105521393743),(1835,12322906976431257542670),(1836,87971601817747),(1837,102815075917971),(1838,788217355763310608),(1839,96217939001479),(1840,72240402059878364520595473),(1841,125358017413267),(1842,87420973490319),(1843,842260551895761039),(1844,10671571079),(1845,133055538372754),(1846,9224218816399797379211),(1847,9298172442926768193692),(1848,1139547611231781052),(1849,2957607),(1850,8781492448434473623694),(1851,76473561182725831608721580),(1852,1135028616763613340),(1853,1121502421899878560),(1854,8633787863964255625246),(1855,76473782561672416254722220),(1856,15100805213),(1857,36574175493945280184918033),(1858,6494042137350181625991),(1859,8892141388779454971934),(1860,76473782525637020488368316),(1861,1085496714558021774),(1862,1071986469458493610),(1863,623997044361407790157951041703),(1864,623997346814201055769059401821),(1865,1932061834408574990),(1866,12987016787981905813536),(1867,589330187723269991831885406374),(1868,13577348635934797389872),(1869,8892141388778314014750),(1870,905311496300560529),(1871,1139516821147680944),(1872,10604142622),(1873,1418684466263973917),(1874,74962293209714411527602344),(1875,1085492869623152852),(1876,16241639454),(1877,139104932765865),(1878,8043492043707663343646),(1879,12765628834750780792858),(1880,616566986126428274668372074641),(1881,1089990970819854536),(1882,9335178535359059763357),(1883,9298140884736309698590),(1884,15975236169797300600849),(1885,8043694749126906568850),(1886,1089973376150290567),(1887,1085495067505451184),(1888,1121528811319943336),(1889,37783211921949165929889821),(1890,136902151127206),(1891,74962293218711163811242152),(1892,5829855740962542395422),(1893,106114684625056),(1894,106114617516192),(1895,91270203826323),(1896,133053390684339),(1897,16443195571),(1898,1080981022584717456),(1899,9298212923638247186507),(1900,477896845173195353846318374943),(1901,16711688378),(1902,134702523916454),(1903,1139516820946280621),(1904,1071953480082833547),(1905,16980467887),(1906,12349481129),(1907,8892199937224012447774),(1908,123709018071193),(1909,9187347845151808798750),(1910,10604191774),(1911,842260551895695494),(1912,102815008669830),(1913,123709756276893),(1914,815239504021627016),(1915,12987016787981637378080),(1916,18112759891526742782501747786997104674),(1917,1634859997224173600),(1918,139101174407344),(1919,9298086833846011830353),(1920,71939831077705953421156518),(1921,106115490029744),(1922,589328374592849030665542664360),(1923,15385147569556775731260),(1924,981899631557959818),(1925,12685082805),(1927,27808651491857247890653210),(1928,132507124932784),(1929,309519165923789313519502458912),(1930,7084252339176946802713),(1931,8781442908837834277003),(1932,58336611359628461123166238),(1933,1135043453861634153),(1934,101165808476307),(1935,720663362090942603),(1936,788217906391654539),(1937,16309403867),(1938,1080987619922919568),(1939,626473226634517447120109551788),(1940,869295895300268189),(1941,8929061896874297082002),(1942,101166815002762),(1943,8265069165717538734161),(1944,7637740263321761865758),(1945,16443179189),(1946,136904768422069),(1947,623997346519066714172260974762),(1948,4827778040735130712100415426609286),(1949,2454436501159933558788927737159714),(1950,1116991675178483832),(1951,869296444787777656),(1952,871584749912809547596961153041),(1953,1558304301049831450),(1954,13355924648408021327914),(1955,9298023757610624966720),(1956,139104395681967),(1957,1562817797959680060),(1958,10551749296938616569873),(1959,62871780364736984255660168),(1960,133603280773290),(1961,76171551124784806201090233),(1962,9335178533709792370861),(1963,626473226892803397595906343085),(1964,56826413437433838415724686),(1965,702630268192399451),(1966,124806650757288),(1967,1026923531391565992),(1968,1026919682631073959),(1969,8412526040113757872262),(1970,8929151952371149840465),(1971,9150566931049000927325),(1972,5071149631770203907549063053279387),(1973,623997044472097268399485984968),(1974,123615100178952994481725446),(1975,309519165923789306371401580573),(1976,1012654900665982928595003260938),(1977,136126905203972540193729921790144319471626),(1978,990912328102273181),(1979,75566276283478535056892058),(1980,842272647530389643),(1981,9224462037722743783594),(1983,101167016517767),(1984,6936818042713054355603),(1985,5050629510475226618364532559044640),(1987,8412557571908487667847),(1988,18777373889419200718953653516160606242),(1989,1139544861982556347),(1990,626473226892803394847127330996),(1991,76473782579687911188750491),(1992,42041866010943438212262158025358778540),(1993,139104932765880),(1994,12349202567),(1995,136903225057464),(1996,9224430507025579237546),(1997,42041906583190285751315287569256054961),(1998,623997346519066714172261015722),(2000,136905372475561),(2001,136904432885932),(2002,1139513522210095258),(2003,810742502202212376),(2004,1139544860909068476),(2005,1053941280395296874),(2006,34155512067351497626869777),(2007,9224218816400804126867),(2008,1026919682631098536),(2009,138554774134971),(2010,927840490828922958),(2011,58491143595847221706868827276099977241),(2012,80273610948723),(2013,14630674522),(2014,16242131034),(2015,86441553675605619815735313),(2016,86446239585456102966550542),(2017,1139516821147680940),(2018,101164868780166),(2019,38884340828257813667862648739894386702),(2020,136905372401833),(2021,8265123242997524987979),(2022,12483190842),(2023,15704416362),(2024,16242262122),(2025,981870484633411611),(2026,1139516821147631786),(2027,72846562092705195218010280),(2028,16175194158),(2029,8929151935873978343439),(2030,264946673646399610962649014289),(2031,8855504605810728960144),(2032,1008905284121591904),(2034,136354475171936),(2035,711654509138894875),(2036,122408351372412926619615298),(2037,1008885483583037465),(2038,111610229284998),(2039,123315045737123898500644930),(2040,91284746525813397331984424),(2041,111234162421339913628229664),(2042,8215316761691995404733564278341698),(2043,12766061180315008196639),(2044,50180425894263872336332128754988285986),(2045,8781708621766947094667),(2046,12987070831177367158816),(2047,8781582520977380950155),(2048,20771215915288153484462596383238602758),(2049,1071970522580246663),(2050,720663362090967179),(2051,8377254202826782809875593961103402),(2052,8781636581767242694795),(2053,8781636581767242719371),(2054,117570471193471488694116358),(2055,8892402629996791070865),(2056,75566756128543769246671018),(2057,123708950970513),(2058,1026944420837302417),(2059,13577312602188029632529),(2060,9039467596654743879706),(2061,16779190447),(2062,106390084321065885076029457),(2063,195614173465484308626752667679),(2064,1067478470845169864),(2065,14020088509750865256508),(2066,1360184397399408654),(2067,76473745672688417816322255),(2068,122406174417886809864421391),(2069,9335178534809304211644),(2070,1085497268340654256),(2071,1139543212648169648),(2072,1085491220019667089),(2073,1139536065151434912),(2074,15385147560759608696863),(2075,9224444022772263690413),(2076,11585037196439035723823),(2077,11419319741546961422224856298497859665496098856992),(2078,16308961461),(2079,6368958896100940945220405467365416),(2080,72845455256526777952116878),(2081,623997044361407790157951033511),(2082,1414231442091106330),(2083,455589439917763151975300726815),(2084,596759038655734355732802666662),(2085,12322785372643845857297),(2086,12349489191),(2087,139104530219189),(2088,13577348638134156230704),(2089,86441553765684210439553055),(2090,12349464745),(2091,13577312604388663779376),(2092,1360188245690105870),(2093,11142306355109513519118),(2094,123709823328401),(2095,16711688370),(2096,9298276025712023183453),(2097,623997344747949569275357003930),(2098,19647258389718843613388814),(2099,9298167940976811344081),(2100,66497856824778177679360139),(2101,125358554284109),(2102,8781582520427289559175),(2103,1121529362954821816),(2104,1135040712465195195),(2105,9187564047073329619089),(2106,8781438404139701903502),(2107,8781492448434943303822),(2108,10551893420373096783894),(2109,1071952929924194446),(2110,139103590383803),(2111,136905573703833),(2112,139104932503705),(2113,564566551012904980684949651611),(2114,626473226634485914227076202653),(2115,9335061411529963667552),(2116,8892357563211104788625),(2117,23878683284360327426474001),(2118,8412584594056544633004),(2119,279807093454708262015361998880),(2120,32342123337914710390685710),(2121,62266763971508573785415695),(2122,104576695564622343550132250),(2123,9298140877039728304144),(2124,13023910258534722691104),(2125,279803768724178326555694850080),(2126,75566276283484032883556506),(2127,15975290212992829071374),(2128,8043708243427744768027),(2129,1359929),(2130,96725207695351221758197774),(2131,1059696320886729280101571313679),(2132,1914091971288039472),(2133,76472675437228434505547921),(2134,5801308950768048777592174132060182),(2135,76472970648190606449524875),(2136,8080601748622762098766),(2137,72845418363038630533013646),(2138,8707655931444491026493),(2139,66498779112442267255906444),(2140,264946673867810079443064709137),(2141,15637872809),(2142,9150639005139001606187),(2143,13826064523),(2144,2031858),(2145,136355683876942),(2146,1139544312159625389),(2147,37783396411922195417628704),(2148,9335174031210683146397),(2149,16308936857),(2150,14020088505350335438901),(2151,62870046285209169762017416),(2152,15033376864),(2153,16644833376),(2154,702640713217089569),(2155,136905506619573),(2156,136905506594969),(2157,1134963187700703323),(2158,8855491110951476633678),(2160,16644292638),(2161,1080962878159519856),(2162,1010189298781447905144931418178),(2163,9298212975316300472413),(2164,41875144472763757057525538908229812372),(2165,12885893184),(2166,16644571200),(2167,7084252339176946802719),(2168,7084252339178893434944),(2169,104576031436796394391986205),(2170,12359881541468409315402),(2171,1562817797959811164),(2172,58035339130936131205513280),(2173,1026919682966642856),(2174,1049464069583937707),(2175,42041866003513378390705030607846908076),(2176,76473782579687914745634989),(2177,10551803340134145040398),(2178,32342344752912630030786589),(2179,1950091077600231450),(2180,173179188887578),(2181,279806791001833856837592784913),(2182,5801348568476083368658189708288032),(2184,29319808793381737081315342),(2186,9335169500120178032760),(2187,6369300612288459218998474782474287),(2188,6369300612288459074867893543829551),(2189,1121523863047831731),(2190,1080963428250927248),(2191,264937001834009812461609500686),(2192,7600896314764337471503),(2193,8855364976073895190575),(2195,12483239994),(2196,15200680128819680215100),(2197,623996741244130822410115342367),(2198,8855301930079440609313),(2199,864774697848676383),(2200,711652310518341665),(2202,9150454358652851724408),(2203,981883686357368922),(2206,133054732230734),(2207,16242032718),(2208,9150422813660022513722),(2209,13892993198),(2210,299615645461932316529529192465),(2211,12885844032),(2212,76471679380617293550944424),(2213,810742502202146832),(2214,9298275989428407902297),(2215,133053390635154),(2217,71636529450430093679771784),(2218,7121253957702868148336),(2221,871584749913088801011032358944),(2222,711652313672720417),(2223,8043708236831480209423),(2224,9298240005716868702286),(2226,16644685902),(2227,940910601039015841510602686524),(2228,264946977058585738679398121486),(2230,16309403827),(2231,614090198246593551793849942136),(2232,626472924476817994559859818664),(2233,202865264680974),(2234,16644522042),(2235,62870636653077122505597064),(2236,1876089),(2237,34155991687212009825378318),(2238,12349407279),(2239,11946475567),(2240,1116991675648278696),(2241,1982585),(2242,136349106462736),(2243,86749578223353285139169312),(2244,8929151952371149709393),(2245,11678318759),(2246,1360019),(2247,16241868966),(2248,16912449651),(2249,5111781294600513032167596247744543),(2250,9298212957725321977899),(2251,16241868974),(2252,133053390635142),(2254,16107069552),(2255,16242311280),(2256,16644243480),(2258,76473524293737985617543336),(2259,1026919682765324456),(2260,76171292622638455861805212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3e4268b4f1359 0xaec089836f1721 0xdbe7ca8fc48227 0x2e460cf81a3027e) (w 0x2d3e4d68f1b169d 0x68a5c8cc4f1721 0x77c78e8bbd9cca 0x2a52089c1130166)) (q (w 0x306e05981d51cb2 0x75462ac13f033d 0x306c0ea8d909917 0x25aa60dc0b31916) (w 0x222a645c9630d56 0x32ae48a89a719de 0x2b541bc83431529 0x33ee089838f0576))) (q (q (w 0x220c4458b251101 0x25b4592895a9a07 0x20a46818c79134e 0x340e3eb881f0faa) (w 0x4604332822d1439 0x19ec68185050c0e 0x163c5728a110382 0x1f8413891069a07)) (q (w 0x47c30385991956 0x6947888ad7098a 0x340c05086391d7e 0x10ac1c881c10712) (w 0xe3c50880b3183a 0x2b9415d8b51065e 0x44c1c98cfb0a16 0xe4c8ba8c1b0b1e)))) (q (q (q (w 0x2a2425b4cab8226 0x1f843ea8729154e 0x2f244fd91650cf6 0x45b2544c32f0382) (w 0xf844444d038c86 0x1ca488b83b10d56 0x5ee5a7817b0fc2 0x27343c886ab1349)) (q (w 0x5ec4e3914d1c92 0x340c05081a5023e 0x45d42858ae51512 0x32ac56a8379065e) (w 0x2cc2c782bb19f6 0x306c0e0838f0726 0x39a20bdc1130722 0x2c004850b02c6))) (q (q (w 0x224435588888383 0x2cc0e0817a9513 0x2b54767417b9836 0x14472041c18016) (w 0x2d3e0e0819f0346 0x2cc15d8c1b02f6 0xea0bdc113071e 0x118e06680d308c6)) (q (w 0x5ec0ef81c11779 0x44c1c780b30576 0x5ec4ff811282f7 0x5ee2028ab88227) (w 0x2ae60e08dcb0345 0x41c260dce591779 0x1fc4ac4cab983a 0x3f6c4244cfb9096))))) (q (q (q (q (w 0x35a631b8cc09a07 0x2cba6cdc0ab1e61 0xc7c8aa4b2f8576 0x352e3678d4a9b7b) (w 0x2dd26e2c9811bfd 0x18f43b04b758db2 0x37fe31e90108ec3 0x41ca720c64120d9)) (q (w 0x2fac8804e4f8c72 0x1a8611586a09e1b 0x3cd278dc1d32009 0xcdc6a74f31871a) (w 0x3c9e3678f269a9f 0x2e8a56bcf1115ad 0x11045bb4ba38aee 0x334e3698cd296ef))) (q (q (w 0x3c2a79ac6d91ea5 0x16cc3f64f0b86c6 0x1fb61158f568b67 0x3e3213ac20504e9) (w 0x16d46424f538da6 0x1e9621f87a4990b 0x405230bc5b50c2d 0x6dc6234f5783ca)) (q (w 0x3df60d5910a988f 0x345a30cc5b50c31 0x85479d4d178dba 0xfe0d7803e9e77) (w 0x3ac2236c22d08d9 0x3da41e64eb1845a 0x3a3e56e8e8e9ed3 0x410a7c2c6d31f35)))) (q (q (q (w 0x6c46844f8d95ba 0x2e8e34a8ba29a13 0x3ac2509c3d91425 0x71c1a94eb1863a) (w 0x3e6e0d7911086a7 0x2af27cfc4cd0969 0x2b6c2fe83c90b7a 0x13f621f84fc9fb7)) (q (w 0x44c6558e3d2181 0x67c73381a29957 0xa945b44e679cb6 0x2841074b699a76) (w 0xdcc7ca8643067e 0x18244224d3b8e1e 0xeec5df842e9fc7 0xddc1b98f951a76))) (q (q (w 0xac7784d3b834a 0x152473541998332 0x1a1c7bd86350952 0x14c02a8d3b0dba) (w 0x6640d28f950416 0x18d61bb8373067e 0xcfc54a80a70c85 0xf3438783cb00a6)) (q (w 0xcfc5a84687834a 0x18d2735c00b1a77 0x44c05982bb13fe 0x2cc0898e671956) (w 0x20b2089c1131f66 0x3ec231ac83d0aa6 0x4ac6bd49ff8556 0x20d417a91449957)))))) (q (q (q (q (q (w 0x35ee48b89131236 0x399e201911d1e05 0xa422f8c5f10b59 0x3d442198e6d054a) (w 0x3b2a736c6cd07ea 0xe2437b431f863e 0x1c1470986868def 0x1b4c1fa8e670d46)) (q (w 0x2a5422786428d0f 0x3d441e58057029e 0x1b4c54286870682 0x456a343c1df07ea) (w 0x392c2a9874914aa 0x3d0431a85969d97 0x47c1d8878f147e 0x113c54a80a1034a))) (q (q (w 0xcbc33b8db907a2 0x1414285850f2286 0x7540d38d7b0c86 0x163c059868703be) (w 0x430446686cd0576 0x1aac42146358226 0x166426b8fb39096 0x1d242a98a530faa)) (q (w 0x45044e6850b1c96 0x1a1c86086351c92 0x69c089858f0576 0x2cc0ed81df03aa) (w 0x40168468fc28c6b 0x2c1e1fa907d160e 0x20f44b58b1f12cd 0x2b84544874912c6)))) (q (q (q (w 0x166c3ea87db14a6 0x450258fc9fb1af6 0x142c58f8e491d96 0x18d463f8b072182) (w 0x69c08982bb1cce 0x2cc0ed81df03aa 0xfd483e90048c6b 0x8948d287ec963f)) (q (w 0x41f43698bdf163e 0x42ea58fcd2907ea 0xdca6bdca11071e 0x16f43814ecb9da2) (w 0x3b2c1c78427234e 0x19446e046a38d46 0xe242018f0306e6 0x3c43878f0d0d46))) (q (q (w 0x2a22328cb1f1af6 0x457c58846a39956 0x1a8e38d86a312ca 0x4ac3e787290761) (w 0x39248a08e4b0e92 0x8cc6dc83d10d46 0xdcc1bb832f0cee 0x142c28286cd0b1e)) (q (w 0x46942df8db88d47 0x142c351838f084e 0x1944366850518c6 0x77c0ea81a70b1e) (w 0x18d458f8d2903b6 0x76e15d81130166 0x2a147e1819916d1 0xe4c1b98ed106ee))))) (q (q (q (q (w 0x29ec0ef8beb1cce 0x44c15d81db0726 0x399465241db8166 0x396c21884330562) (w 0x18d637b83f51ea6 0x2ae46e5838f1e39 0x68c31a86518346 0x1bdc5838e6c8c6b)) (q (w 0x14478e836e8d47 0x10ca1b7c19f0346 0x19dc20487031fbe 0x9c285837902c6) (w 0x68c0288e65152a 0x1b341b7838f033e 0x18d4351871b8382 0x161a31ac36f071e))) (q (q (w 0x29bc285870302f2 0x14142df84450b7a 0x2c7c32886cd234a 0xdbc1c7819f0c6a) (w 0x44c0ed836f0726 0x2ce15d858f0166 0x3a7a0edc60912e9 0x27fc15590ff071e)) (q (w 0x1b4c83e80b50796 0x232a05ac3f51ea6 0x18f424346359e36 0x224a328cf7b0bfa) (w 0x14405846a38256 0x2a262bc85a294df 0x366255cc1b11059 0x224c583c07b0356)))) (q (q (q (w 0x329645a884d12da 0x21244b48b07111d 0x2e844284b079162 0x22bc0d4888c9743) (w 0xfc41f78ab09af7 0x37062008f3c87df 0x2ae65d081a91571 0x1ec65138a6f0f61)) (q (w 0x394a537c6091d31 0x2f4450c8a170b62 0x133c3c54e498c12 0x1e4609587909c97) (w 0x4522729c2b51e6d 0xfd47a88433054a 0x4ac4b14e678dee 0x18fc54b4e6d9112))) (q (q (w 0xcfc1074a97847a 0x1b741438fda9d97 0xa1c7084ed18c7e 0x3712708c63f0dba) (w 0x177c56b4a6f94de 0x18ec5a98fd68bbf 0x2b5e5238243062a 0x315a786c63f178d)) (q (w 0x29bc7d54c578626 0xb9418683070802 0x3702537c4350862 0x10d4218830d060e) (w 0xd0479a83729b83 0x3f6e60e85ad1faf 0x2a8458a8ec70bbd 0x412258ac63b062a))))))) (q (q (q (q (q (q (w 0x18ec71285df04b2 0x2a8458a840504b3 0x30747ed8243062a 0x35ee6bd886c962b) (w 0x1a9a712cf250a25 0x1b641a085ad17be 0x266417a884297bf 0x1b641418bde9d8f)) (q (w 0x1a9a141d0c10682 0x1b6467382d515b6 0x430479a8b9f0682 0xa0e1418e350b5a) (w 0x27b2802c3412181 0x25ca4f6c5cf0b9a 0x8744448fe903de 0xf441ef83e10862))) (q (q (w 0x174c2e886eb0dd2 0x25fc49e88d10d62 0x30522e9ca170d56 0x25ca7f4cc790aae) (w 0x7bc43488431d06 0x375a741c1e703d6 0x40461218dd784e2 0x10c41e884011b8a)) (q (w 0x202c7f488891d06 0x1aac48985d30c92 0x37122e9c2e50c12 0xf846eb8243207a) (w 0xf44808503d85ca 0x2224741843114de 0x209c4118ae1207a 0x182448982e50ba6)))) (q (q (q (w 0x258a2e9c6ab132e 0x7bc28589730aa2 0x18247f48b311112 0x78c56c904494df) (w 0x7c44e350119226 0x25cc6778df513ce 0x69c48988892022 0x210c2c5897283e3)) (q (w 0x79c0f581ef138e 0x20943948a3f03e2 0x69c1e88a6f104e 0x18242e98435085e) (w 0x1aac4cf8913132e 0x26620f8d0c10506 0x7c60f885d38d56 0x209c3948d971829))) (q (q (w 0x4dc29b4a6f9fd2 0x2344372850b12c6 0x3a043744137927a 0x1e0411887e3026e) (w 0x28644008a531052 0x281c15f801d1ff2 0x25fc468866714e6 0xf7c3048a1704e2)) (q (w 0x1fdc4058e48826f 0x234433383df026e 0xecc29985ec826f 0x202c40087291052) (w 0x1ac4285864912c6 0x1aac09b8b310dd6 0x1f9209bc2710c12 0x28641188ff10ed6))))) (q (q (q (q (w 0x29cc4148ae10f02 0x4dc413881d1046 0x90c059827112e6 0x244c4cb8dc50c12) (w 0xb9421586ab133e 0xe2486086670506 0x10147f0413783e2 0x3fa45198df48463)) (q (w 0x17447fa821c8a67 0x207c3238a170d62 0xc043ed87d715c2 0x210c4f38f4105f6) (w 0x14cc4448e8303d6 0x24f44688973138e 0xbee0d386ab12fe 0x254403c82691c8d))) (q (q (w 0x1ca461881950766 0x29bc41388f90eae 0x2b6442183e11fd2 0x78c0fb88891156) (w 0x244c0d382fb03de 0x258a17dc6090d56 0x2074529850b1936 0x165420288891fd2)) (q (w 0x265c30482fb0866 0x4dc355899f1226 0xe441c490c10506 0x4de2e981f1071e) (w 0x224463c850b1ecd 0xbee285896a83e3 0x69c0f7897b203a 0x3cf4620884b1366)))) (q (q (q (w 0x25ea180c389071e 0x17045e84533a326 0xb9479f86490486 0x32644b546478c12) (w 0x2074529850b1ece 0x182448d889103e2 0x7c64d989ab134a 0x20242858a3f1f6d)) (q (w 0x18241728b331796 0x26ac42584d71366 0x100482a8f3c8dcb 0x2404372842f080a) (w 0x79c4bd841310e2 0x69c0f781eb03aa 0x202c82b8bd08827 0xb941218dd70fee))) (q (q (w 0x10c421a8dc107a2 0x26ac304891b0826 0x4d429b44139366 0x25ac3f1c5510dcb) (w 0x22cc3ea8a530a16 0x7bc0ea830112f6 0x22ca180c9b31356 0x1f9603c807b144e)) (q (w 0x277c59388010c8d 0x25ec3f28a070ee6 0xb9479f82430166 0x310442583010866) (w 0xe241c78f3d080a 0x246c4d281f10826 0x4dc4d989ab133a 0x130a09bc2832182)))))) (q (q (q (q (q (w 0x7c631f8e8d0592 0x1d4c52c877511dd 0x7dc0ca8ec70e9e 0x25444b983e10112) (w 0x1aac776888915b2 0x2cc8d49127034e 0x3c345e4824304ce 0x195409b82832182)) (q (w 0xc06267917a84cf 0x192c05f860700bd 0x9a43a98ae10e62 0x3b1c5108195099e) (w 0x3bb456c8deb1086 0x25444b981e303ee 0x10ac21386ab0b2a 0x294c64c4413834e))) (q (q (w 0x23be26285a68c8f 0x169c47cc50509dd 0x2604477864d1d8e 0x285e22d85a691df) (w 0xf844b1855718d9 0x20044774a199112 0x28642ab86b10c8e 0x1aac444850b12c6)) (q (w 0xe24209912721a2 0x2cc1338bc9071e 0x4dc8608f0d0486 0x99e32a85d30506) (w 0xc1e2028307085d 0x1ec2202c1ef21a1 0x1122209ca270052 0x2d842d386b188b6)))) (q (q (q (w 0x7bc3558a891302 0x90c059826721a2 0x99e09b90c11e1a 0x30ba3d8c63f1455) (w 0x22cc4258125099e 0x25640d381e303ee 0x67c615816291df 0x23ec82941c18382)) (q (w 0x70445981a91433 0x21c47b3896b0256 0x46a41c8838f0a16 0x246c4d5889111de) (w 0x25ec5e489591366 0x430478682430166 0x7061338283026e 0x2dac2008ee51e79))) (q (q (w 0x25ec0f78431086a 0x3bcc4b544018166 0x104c45981b11f5a 0xa544388c411096) (w 0x7bc2008391071e 0x2564059897b0382 0x3c3436a8bc90486 0x26444d5891b2182)) (q (w 0x4de141813704ce 0xec20e0c2f51c95 0x155c3c84267824a 0x226c45688751146) (w 0xa565ab84ee8507 0xd7a141c283115d 0x2cc4be435f8722 0xe246c744019206))))) (q (q (q (q (w 0x90c05990d08827 0x20d403d8d988863 0x3efa3c8c90b10f6 0x210c4b18aed14b6) (w 0x265c489888915b2 0x3bb4481c6ab133e 0x142c0fb81e3034e 0x3f6c1218c1d0862)) (q (w 0x2cc20290c1026e 0x1f9474944058486 0x22cc42581250f1e 0x78c0fb88912232) (w 0x101448d897b03de 0x90c0598c1d034e 0x101686081371fb6 0x240e7768ab91205))) (q (q (w 0x10d475282b515f9 0x289e661832509f2 0x10c450b835f1206 0x291c5a7850b0486) (w 0x4dc7ed8c1d080a 0x289c895435fa182 0xd7c4bd88b3142e 0x90c0598b4f0a16)) (q (w 0x101452390c11fb6 0x1aac2ca435f826e 0x104c481cf3d0863 0x1014523835f02f6) (w 0x411d435f826e 0x81c39c877d0ece 0x16c42da87808003 0xa7c1a682470002)))) (q (q (q (w 0x281c60583b3058a 0x2c9c3ba800184e2 0x4d43a7875314b2 0x91e1c79054840f) (w 0x2844331845b17e5 0x9641c785710c56 0x43047868b9f162a 0x18ec18a8f110576)) (q (w 0xca209bc13706be 0xa441128e670d0e 0x37cc1e580571792 0x43045cf83411ea2) (w 0x2c7c09b86d307ea 0xb2c56d4259826e 0xa7e36983f51f0a 0x1a84768830d152d))) (q (q (w 0x3e3c7ea42cb87ea 0xe3c7a980b513fe 0x2a1414f8e9f1e06 0xb2c1fa907d0da6) (w 0x2d609b82590b5e 0xc5431d8e311e09 0x2ffc8a4429f9652 0x16b466582d504f2)) (q (w 0x3c345cf83411ea2 0x41f412c829f016a 0x288205ac13707ea 0x224442581250fca) (w 0x36e212cc243217a 0x75428591430cee 0xa7e28286cd03c6 0x2d0a165c32f1815)))))))) (q (q (q (q (q (q (q (w 0x1b3473f8705045a 0x1b603684ae861b 0x26ac42582f504b1 0x3f744b143298486) (w 0x1aac4cb88431d8e 0x142c87091750652 0xa7c86981ef03ee 0x2d412180b30c86)) (q (w 0x69c09b90c1119a 0xd3605990d2853f 0x10bc6a58ee50655 0x26ac47788908657) (w 0xcaa1afc1ef0d56 0xdcc1a681f70cee 0x4304121829f026e 0x10160f190d28657))) (q (q (w 0x3d742de8abd0cf9 0x10be3668d4b0e06 0x1cc405f826900bd 0x1d4c267826f0c46) (w 0x210c76389630b2a 0xd7c7e0899912a2 0x37ac28590e122ea 0x101486981ef03ee)) (q (w 0xcac1c4838f0856 0x90c059829f1792 0x69c09b90c1016a 0xa7e059840480bf) (w 0x265c4218ec70321 0x45d41948fd30d56 0x434c0fb850b21c2 0x90c0d380b3053e)))) (q (q (q (w 0x271403f917a8323 0x25dc4a5883f1e5e 0xa7e05981e303be 0x3046f6802d0585) (w 0x133c57087310eea 0x210c76385950ea6 0xd7c7e0899912a2 0x37ac28590e122ea)) (q (w 0x2f2414f90d303ee 0x101c21484270322 0x17c1e884090806 0x2d412180b3034e) (w 0x2f72016c1372182 0xddc5b582530862 0x17e37b843506e6 0x16fc5304191826e))) (q (q (w 0x101c2189114853f 0x434c14f830d0653 0x2cc3218191071e 0x1bdc86088cd0486) (w 0x20ba0c8c137005a 0x2ae45d08875037a 0x4dc016805e853f 0x16942778fde80bf)) (q (w 0x3852186c57f0e0e 0xc647d38a7d0352 0x37b44ac432b853e 0x1aac2e189ab1096) (w 0x222464c896286bf 0x2b843ba82c306be 0x1d3c3a9854b155a 0x37ac7ef81950e0e))))) (q (q (q (q (w 0xd7e8708fd305ca 0xd7c89a83190861 0xc34285832b22ea 0x10bc2df869521a6) (w 0x1bdc36680b30866 0x1c6c1c881911792 0x4304016805f071e 0xca409b80b50486)) (q (w 0xb437b805f071e 0x32ac4b1402d826e 0x64674b82dc80bf 0x754444850b00bd) (w 0x43cc60a405f834e 0x1f45018c14861b 0xc3444481eb1086 0x1d5c529805f21c2))) (q (q (w 0x132c2cd87e10faa 0x2334320899712a2 0xb477181a72182 0x17e05a9175026e) (w 0x22442858cab12d5 0xbea186c1a703aa 0x280c17d4319a1e6 0x22440f5884b00fa)) (q (w 0x294c18688b30632 0x166c3f087d50eae 0x1aac4d289590996 0x4304466864100be) (w 0x4dc0168ee3034e 0x17e86980b522ea 0x17c186c5d31355 0xc6632088cc80bf)))) (q (q (q (w 0x1bdc53a8ecd1205 0x4dc016805f0653 0x334476f8abc80bf 0x271c1c881e706e6) (w 0x295475741e79302 0xcae09585531d2a 0x212c45981351899 0xcac44881eb03aa)) (q (w 0x25ec4ac896b08d2 0x142c8ba86ab134a 0x2334827864103ce 0x3b8c2d680b52182) (w 0x69c02f8137005a 0x438c82789a883cf 0x3b7c1bb823d0d5a 0x16b44cc89cd0722))) (q (q (w 0xd7c0f3832886bf 0x4dc0168ee300be 0x258c7be895080bf 0x265c45588891086) (w 0x25ac7be895883cf 0x269445988911096 0x142c32081e70d56 0xb477190c1119a)) (q (w 0x7dc0f781e3026e 0x4dc016832900be 0xd34121402d861a 0x79e3c8889a80bf) (w 0x64cb800112c5 0xbb41ed849b0c31 0x34045928eaf05d2 0x212c4b5895904b2)))))) (q (q (q (q (q (w 0x1aac47089a51122 0x2ab459387750002 0x3f4c3a7875314b2 0x37ac8ba90e11f82) (w 0x199c466850b0c72 0x78c0f781f72182 0x34a432286e3034e 0x2d4121802d026e)) (q (w 0x2aec481405f80be 0x4dc02f8a470dee 0x91c706405f805a 0x18ec7188f111dfa) (w 0x4dc016805f062a 0x2241039052805b 0x2d62348a4a80bf 0x4de80e89e51405))) (q (q (w 0x3fea12cc23d1dc1 0x83479b42e9811e 0xb7c154846285db 0x44bc898889c8653) (w 0xd7e0e58836869b 0xe3e15f90930589 0x100e71081cf1cb9 0x101648281cd10b1)) (q (w 0x1a9c67382d51729 0xd043ff8e451e6a 0x353c35344078db2 0xd0436c8b650b5a) (w 0x109e0e9819e8813 0x10a678e8a711d9d 0x2e7c1a0840716a1 0xac4574442fa182)))) (q (q (q (w 0x28c16f8e8d0986 0x10c631f82890902 0x33942b8c5511829 0x267c495886907b2) (w 0x430401691750d56 0x100c0d145b1885e 0x3cd47e24403834e 0x2645d645b58422)) (q (w 0x11f436d8d848c33 0x267c62f8c148d0f 0x43ac17991750d56 0x3c6c3d34695805a) (w 0x222442188ab0852 0x71c0e781bb0d56 0x43ac34a86a1834e 0x10bc8608243005a))) (q (q (w 0x1aac2b88ccc8d2b 0x22aa2b8d17507b2 0x1aac37bc8430c32 0x195238dc1cf0376) (w 0x1a54875871b0ae2 0xb42d8842f2182 0x16c678d87aa8ae3 0x2bda2b8c5710ba5)) (q (w 0x1acc1ec89630aa2 0x19548ba86ab0d76 0x15c428590eb0d42 0x1a56016842f2182) (w 0x182466685931805 0xf644b189970aa2 0x45d435586b30d6e 0x1a862658e548b27))))) (q (q (q (q (w 0x3c3487585930ca9 0x43042b8850b0d2a 0x10be2e9802d085e 0x1b4c1e683fd215d) (w 0x8f471b8ce68ae3 0xff40ad80512106 0xa147a883cf07f2 0x42ba2c9c3410da6)) (q (w 0x43e22b8c57104fe 0x22740d7887d028a 0x27bc86041af9c4e 0x112c53284488d2b) (w 0xf2c19f820c8e37 0x428c4fe4767879a 0x1eb23c8c2330f03 0x10823f2c14f0282))) (q (q (w 0x270c4fe48ef93e2 0x21a44b18385139e 0x240e8ba86ab21c2 0x2a4c41b85cb22f5) (w 0x27f24e2c0791256 0xe1484c49cd8f42 0x1aac4e388690b36 0x1e843c049e58b1e)) (q (w 0x1e0612189bd1016 0x22244f8c5531489 0x7443c0891312c6 0x277c161823313ca) (w 0x1e412189c50d7a 0x2b042104781936a 0x1e8457089bd1256 0x152c2cc87e10fb6)))) (q (q (q (w 0x1e043688dd50a92 0x28402a89b513f6 0xb40cf81a5011a 0x134c8724781801e) (w 0x40c2cd85970e3e 0x199c6da49b58a5a 0x278426889b4937b 0x4144fe879f147e)) (q (w 0x21a44558963070a 0x234449e897f138e 0x90c2c789030d56 0x1b346da4903807a) (w 0x120431e84c2938b 0x32cc85549e58122 0x289e067825d006e 0x279c04881e500c6))) (q (q (w 0x2732515c981098a 0x166c47887e10d72 0x28ac4a849cd85e6 0x32bc44489cd0996) (w 0x36ba52ac24305e6 0x2b044cb87cd214e 0x279c51589e50a6e 0x28ae48984c50b22)) (q (w 0x1aec326872513f9 0x2542530c2f30d6e 0x295453084cb1456 0x244c4558963026a) (w 0x43ac17989030d56 0x1a543c08243005a 0x2b045334a2b885e 0x254252ac54b0aea))))))) (q (q (q (q (q (q (w 0x1524233847f1b16 0x298252ac2f314aa 0x140c38d89510996 0x1aac4c088ab14aa) (w 0x1e044e28a2b21d6 0x1a54121842f005a 0x42dc2244781801e 0x289c27284df1966)) (q (w 0x3bb2272c0630122 0x271687581bb033e 0xd7c42d4a27834e 0xb4513878086bf) (w 0x11f431e8d1e8f03 0x1e9c28791829457 0x1e063c08a558d56 0x144532c1a70345))) (q (q (w 0x29c6877889c94df 0x32cc22482b1018d 0x112c06980cf04ba 0x132c4f3895103ca) (w 0x460c4e68505098a 0x32bc444813f1206 0x12c02c82f312c6 0x1aac489898100a2)) (q (w 0x90c016878121d6 0x460a481c695085e 0x258a481c9030a16 0xcbc28583b51a42) (w 0x265c5a88db504e2 0x279c2c8895113ca 0x240c53084c50996 0x47c12186ab1226)))) (q (q (q (w 0xb434a878121d6 0x36b43d34903801e 0x240e48187810d56 0x438253ac1511529) (w 0x240c0dd81a70346 0x1e04028802d21d6 0x1e9c09e88889513 0x2a2487081c70d56)) (q (w 0x1e0487589030376 0x7942724781805a 0x1e063c085d289cb 0x40141e749039532) (w 0x1d52544c6d3050a 0x35dc6ad4a938e5e 0x270426987990f5e 0x1afa54bc193172e))) (q (q (w 0x20542e88d770d1a 0x1f6440687550f42 0x4144da87110fc2 0x4d41c28a970206) (w 0x1a3601a80108ba3 0x18c0f290ab019e 0x2e5c8c384c5011e 0x79485546bf8326)) (q (w 0x275411e88430b2a 0x108c1bd86b906ee 0x1f668c190cb0d56 0x794855868d0199) (w 0xb94181884300c6 0x2a4c045468d9302 0x166c2c584cb09a6 0x1a343ec879f147e))))) (q (q (q (q (w 0xf415d80790036 0x432c355897f127a 0x1a343ec480da306 0x27048c38799011e) (w 0x432c35f880d1406 0x153444485d110d2 0x350c2a5854f0aa6 0xf43718963026a)) (q (w 0x24f446886a92306 0x1746355898112fe 0x6c045872f0e6d 0xc0c17f82f907a6) (w 0x107c4e78a031d2a 0x1e843ab87d50846 0x4d429b87cf14a6 0x1a3404788428117))) (q (q (w 0x154c4448c9d0606 0x432c045854b0b22 0x174435b86bb138e 0x23444bf850b12c6) (w 0x460c8ba86ab21c2 0xaec2c7802d21d6 0x23a2045ca89007a 0x240c04545d18512)) (q (w 0x21a2045c781085e 0x154c1818ce50dee 0x22245608963195e 0xb487591750d56) (w 0x279c6ce85988d1b 0x22244b181d90aa6 0x68c3558913138e 0x54c09f81550d1a)))) (q (q (q (w 0x766028858f031e 0x131426581f512a1 0x26042c990c083eb 0x1932346c1490d56) (w 0x305235cc4230d72 0x18fc4a889970d42 0x1ae41728c810c82 0x1f6c3d08aa715c2)) (q (w 0x166c8c187e10faa 0x114422d80d28d43 0x210c32086bf83ca 0x57c17283031902) (w 0x1adc35d850b193a 0x7d435089c72306 0x76434690eb0d56 0x1e04217858f005a))) (q (q (w 0x15c028804b001e 0xf3a045ca550116 0x248a0ecc287067e 0x6ec43a41f5a1e2) (w 0x2282217ca71038e 0x1142346c9210376 0x6ec45546a188b6 0x1cbe35586f79256)) (q (w 0x22c0d3802d1389 0x1f663678f988f03 0x24b44918f431241 0x2056537872e901b) (w 0x2054474c0ed1529 0x22e016808b0f02 0x5143c0c1bb0f45 0x22fa40ac42f035e)))))) (q (q (q (q (q (w 0x22c2e947818f02 0x135c4f2884a8117 0x3a542cc8959098a 0x269436a8a3f1d22) (w 0x343402090c10f3e 0xbcc4c789451366 0x279485e83b28ba7 0x1e6442589590f12)) (q (w 0x108426284d70996 0xf5c2a9812b148a 0x240e48d890105e6 0x45ec4dac5c31499) (w 0x28426b8959138b 0x3c6c0d2884b00f2 0x2756016893305e6 0x3fc0c5844b1965))) (q (q (w 0x3f74425806309ca 0x16b44d28505209e 0x26ac48082f31322 0x246c860800f1266) (w 0x22444ea88b318fe 0x24cc48d85d31206 0x26ac4ce8901005a 0x414c0448ab689cb)) (q (w 0xcbc5a84a4d8996 0x1e643c483b114ab 0x256427283d10842 0x27544598135149a) (w 0x2674480891b05e6 0x1a544b589031122 0x22c4d5802d1266 0x4302272d0c10a16)))) (q (q (q (w 0x22c27287d31ba2 0x1a565b390c089cb 0x4a4eac4e5050a 0x2d7c5808279047a) (w 0x430456f86d9112e 0x22c4c889d50fa6 0x433420f489789ca 0x25ac6a1891a93ab)) (q (w 0x11d45ea4a719166 0x112c29b844914a6 0x22cc09a89910a0a 0x27b2544c96b1236) (w 0x108432683d507a6 0x1f6c3d089ed95c2 0x26ca3edc59b0fc2 0x2a242a88a93919a))) (q (q (w 0x139432080a3034a 0x22c4b590c1112e 0x2ade6338e94952f 0x11a402e82891349) (w 0x294c031853d08ce 0x166c40d87d51096 0x27b43a9481b92b2 0x3e224f6c9c10f32)) (q (w 0x21c255cc52b1aee 0x212c0318ab90d7e 0x1e644f682e50606 0x263c4a288e11382) (w 0x1afe4ac84cb133a 0x1f0c38f81030a5d 0x1144229875d0f5e 0x1afc4e88a03010e))))) (q (q (q (q (w 0x263c4a288e11036 0x132c01e802d1266 0x154c448854d0a9e 0x2a5c4ac8135156e) (w 0x246c2728a991166 0x22c4b589ab112e 0x212c18189ec8f87 0x1f0c03c808f1406)) (q (w 0x4d455b854f0a9a 0x25ac54b89590996 0x26ac4c7894511c2 0x246c0168933133a) (w 0x139454c88b3112e 0x1396860850b0116 0x1f0e3e9850f2181 0xba2272c08b09ca))) (q (q (w 0x1e8447942e98c7e 0x14dc2c987cf1202 0x26445ba8b950d4e 0x3d441e883410db2) (w 0x225e55b89589037 0x430440d85ad1b76 0x56c448896b0aa6 0xb449981530292)) (q (w 0x15c08f808b1356 0xb94522481b89ca 0x2ce432084c505be 0x2244481832b12b2) (w 0x1640168933027e 0x2a5e48d805700a2 0x1c7c08188fb13a1 0x79443885270f5e)))) (q (q (q (w 0x1124257862d04ba 0x1344269844b1966 0x263c4a288e1098a 0x25ac49989ab1322) (w 0x1ca4165425d9166 0x9742cc87e116a2 0x1414042884b12b2 0x174c500826f149a)) (q (w 0x16448090bd05e6 0x22cc86080510096 0x269454b8a7102be 0x139408f891b12d6) (w 0x24cc40d803d1356 0x2a220afc08b005a 0x2a5c0af88970c82 0x25ac8608051134a))) (q (q (w 0x26ac272811f1036 0x3c34481415f8116 0x24cc4d5813f1122 0x18f4544425d805a) (w 0x43040af825d112e 0x139440d8051023e 0x57e045896b1356 0x1dd43cc8791057d)) (q (w 0xcbc605878d0f12 0x240485e82f316a2 0x224409f88b31236 0x25ac0af89a50aa6) (w 0xb449984e51036 0x395212ec08b1356 0x132c29e82cb90ee 0x2e5a2e9c96b08d2))))))))) (q (q (q (q (q (q (q (q (w 0x22cc48d89d10d7e 0x2562316c9590996 0x269412e83190ba6 0x430427289ab023e) (w 0x25ac0af85511366 0x18845f9425d8116 0x264431e86011376 0x1b3402b805100b2)) (q (w 0x132c4f690528ba7 0x238417985d312b2 0x25ac48d898f128a 0x40c7b946219166) (w 0x132c43887db0a56 0x3d744ac862d2196 0xb9481b823d0ba6 0x18fc7cc82df05c6))) (q (q (w 0x1b3412e86211202 0x26cc09f88b32182 0x154c2a785511122 0x23844b5815f0a9a) (w 0x47c4ce898f128a 0x15c0288059007a 0x24cc272881b1236 0x57e04589ab005a)) (q (w 0x57c12ec50b2181 0x57c07687d282bf 0x1f4a0afc08b09ca 0x212c4598e591e36) (w 0x71c0e781bb1122 0x22c499815f034e 0x10fc228408b805a 0x2844f7815f8a26)))) (q (q (q (w 0x139600781a51532 0x174e13486070bd9 0x35f2310c05b1aa9 0xa144f7462d811e) (w 0x430436c8341079e 0x1e3669d8a948d7f 0x1e343c8c63b173d 0x1afe35f808b2182)) (q (w 0x33323edcb550891 0x21de2a8881b87b2 0x210c26682f11495 0x22240d28f1b00f2) (w 0x11a402f8cab1156 0x22c466863912a2 0x9c4016892b0cce 0x39b42a98f0e912f))) (q (q (w 0x22ac57a88891582 0x271c4a8846900be 0x267c46688970c72 0x24ac4cb827110ee) (w 0xb412191750d56 0x199c35f808b0b1e 0x21dc4cf4897a182 0x240e8ba86ab1256)) (q (w 0xb444b863b119a 0x225e86086bf0116 0x24ac43b8d29133d 0x1afc01691750d56) (w 0x96235fc08b112e 0x143c54a42598622 0x1afe86086bf112f 0x3c9c59082a70fd9))))) (q (q (q (q (w 0x2c8435349c78d9e 0x8441068223041e 0x13743ed49d18daa 0x225c86049ed8886) (w 0xc4411e82dc912f 0x1afc5074a4d8c76 0x2c841538f268d7f 0x2a5e1078cd294e3)) (q (w 0xdca55bc63b145d 0x23dc2614ab981de 0x174255dc0a311ef 0x10242da45d18db6) (w 0x16d612e86be8813 0x1aac495881b133d 0x18e45d346bfa2ea 0x2b6e205870a9037))) (q (q (w 0x29d257ec63b16a1 0x2bf44664a7582aa 0x2a5402b8b950d4e 0xd0436c8b7501da) (w 0x16b486085b50116 0xed42349108962b 0x2d4431c832f12a2 0x1aac4cb8271119a)) (q (w 0x47c045890322ea 0x283c121802d0b6a 0x258a2dacb152182 0x1afe35586bf21b6) (w 0x43042da863b119a 0x142c0168b150116 0x307404545b5a182 0x20aa2dad0c10b6a)))) (q (q (q (w 0x67a481c1cf039a 0x6ec70d4b15834e 0x2c7e2c78a091d36 0x6bc0a981c70fc9) (w 0x29bc6d68a94835f 0x10bc0a488148fcb 0x29be27589e4902b 0x18dc3ed845d1451)) (q (w 0xb451385b48fb7 0x28a630d8e8c944f 0x1f94016872f0b69 0x20da397c5b5144e) (w 0x1f9686a887d038a 0x100c09e81a30132 0x3c5c3c04403834e 0x100c504831701da))) (q (q (w 0x16d42c7802d144e 0x100e045872f0c76 0x16d645481bb1251 0x100c3e984e51e55) (w 0x33ec26680b48e5f 0x18e44d290bd12b2 0x40ec4d988cd1a52 0x1cbc33384e51236)) (q (w 0x22c322884b05e2 0x25ac58a898f128a 0x100c49989010fa6 0x2340d244e5805a) (w 0x100c3e984e50e5f 0x139620187d31532 0x139444bc00f112d 0x373402981a489cb)))))) (q (q (q (q (q (w 0x139612e84e4944f 0x2d0e31c84eb2015 0xffc4ac91051121 0x23344d283cb0c72) (w 0x1b642048b650682 0x120451444098fa6 0x40ec4d282691366 0x1ec1788fdd1442)) (q (w 0x6ec4c789450c8a 0x28a631c88b3026a 0x130c23a844b17e5 0x28a442584eb0122) (w 0x25ac33389910c72 0x3d0c4d24a299236 0x2a4a5a7c91b026a 0x2ab45a78637206a))) (q (q (w 0x28a44ac90530e9e 0x22c4b584091236 0x24cc27288b30376 0x100c48087d3005a) (w 0x1026860850b2182 0x22cc0dd80a31511 0x30c4316884a9453 0x1f3c787875704d2)) (q (w 0x2a2609a8eaf08d2 0x3cf43eb90cb0cf5 0xa2450f90350c5a 0x256454489a50daa) (w 0x6ec4b585511452 0x26cc1ec82591166 0x24cc48d863b119a 0x142c0458403005a)))) (q (q (q (w 0x1f4c20490c10f22 0x102627284030116 0xec2272c6db1b91 0x1e7c3c7841f18a2) (w 0x102644b84088cf7 0x1e461388a231b61 0x90405486411b05 0x287e1e18378912f)) (q (w 0x288e32080ab1b51 0x304a514c285079d 0x7bc6508ec51cf2 0x1a463488b4c9513) (w 0x862549c50514d9 0x265c4898ac1070a 0x866468893d10d2 0x398a5a7ce370751))) (q (q (w 0x148408a4b558896 0x15242868fec96af 0x2dae53a81a516c3 0x1a2634485bb10f1) (w 0x197243cc31d22ed 0x19822ddc5bb0b7a 0x11742284ba18c66 0x11fc5d38548975b)) (q (w 0x2f4639483b29797 0x29a64fe82f314d1 0x2a325eac2f30c91 0x2a36778834102a6) (w 0x139c26d8ba314d9 0x2f767b58b4c9747 0x7025ffc4cf1b4d 0x70c4154c0380fe))))) (q (q (q (q (w 0x31460d385a6982b 0x319e0df81c91059 0xbb260acc15109d 0x1e6a176c2110442) (w 0x2f5c3854c6d9e0e 0x53c0a987aa9903 0x32ae6b885a29937 0x32be6c685231699)) (q (w 0x1122661c5dd0d95 0x3a407f4ccb9312 0x334e05381a499a3 0x45408d83650201) (w 0x33be30d8c288203 0x58a680c4a50bf5 0x39e42878d1fa17e 0x1b6436685a703ae))) (q (q (w 0x39bc28381629a43 0x233e01488ce9a87 0x30526a5c3d91e1d 0x14747374c1598ce) (w 0x116c4674c67827e 0x350c2bc813d0346 0x2d2467c4a30b3a 0x256c4b6919500fe)) (q (w 0x3aba05ac9a7109a 0x3abc4b642cb8596 0x233a6a1c9a712b6 0x167436c86cd18ce) (w 0x39a454a48cf9a42 0x25b2633c8cf0a1e 0xd744b246a38d46 0x39e485f8c6686bb)))) (q (q (q (w 0x9c45254c678d9a 0x14dc1ae4d2188d2 0x350e40f8aad1a86 0x319c6a7c1d7033d) (w 0x2244ad48cf919e 0x2594829895298cf 0x359c3cc82711382 0x16ac1bc4d558842)) (q (w 0x19e467945ab8cf2 0x42fa679c50f152a 0x356e67986cd1cf2 0x362e0db81ad1059) (w 0x22bc4178bff1139 0x21326c7c8a1115a 0x36b60d381ed189a 0x13bc25a807d1099))) (q (q (w 0x1ee46d685a7098a 0x11a409a85390f96 0x269c4ad896d135a 0x1b926d6c995116a) (w 0x37064e78dbb8f92 0x16ec5c9845d1ae1 0x1f47048eae9b8b 0x2614420813508d2)) (q (w 0x13e44b0894f1152 0x37146e4c4c516b2 0x24a26e2c5790a96 0x253c4c2884117fe) (w 0x284a665cd731996 0x248442f8303070a 0x43744aa883b12b2 0x20dc1ec8b309427))))))) (q (q (q (q (q (q (w 0x20746188845108e 0x1b943e78a530eae 0x2ffc4914dcd826a 0x37344b2883d12ce) (w 0x19bc5624a139426 0x7b46c78ccb1426 0x69c2ce81ef03d2 0x37142be85790a96)) (q (w 0x1b3436a88cf1ab6 0x116c6b84a138e1a 0x116c27f4bff9152 0x294c1ec91289997) (w 0x4d40168eaf1252 0x253c6c689851312 0x2ffc66584ef12c2 0x15e42a58a130b4e))) (q (q (w 0x233c6ad8dc50afa 0x36b438686cd0daa 0x1b34386854b1b8a 0x356c2bc88cf0daa) (w 0x2e4c2eb91749427 0x24446b8857916b2 0x1f426787b497ff 0x7b448288350606)) (q (w 0x2ffc48b8a1703de 0x245448e8d7108d2 0x244444d890b1212 0x1c344678d5b1426) (w 0x1ed636c86d50d9a 0x419a467c8df0349 0xac10544fd89fa 0x284e4678379027e)))) (q (q (q (w 0x2e860bd83251741 0x128c5ffc51d0b09 0x356e5538e549997 0x3c6c6c8850f14bd) (w 0x16ac2eb84509b1f 0x16ec5c98cf30012 0x1b3438687b509fa 0x1c9c41d44fd8daa)) (q (w 0x252c45089531292 0x218c7f588a48e4f 0x1a344a54dada2ba 0x25d40dd892c8d1b) (w 0x37460dd89229b9b 0x3ac2165c1350595 0x176468980110a3a 0x16ec5c98cf30b56))) (q (q (w 0x13f436a86cd0e1a 0x13f63da86cd1996 0x20ea2d5cd5b1811 0x30264a58921039e) (w 0x332e41e81cf1245 0x44a2679c1cf1089 0x10f45094dd59ab6 0x143c28e86790b0a)) (q (w 0x284e3da86cd0b12 0xd2c6ebc0df0ef9 0xec412682f91bdb 0x1ca4686841f139e) (w 0x459c41387a10eae 0x2524490813507b2 0x37ce450894d12aa 0xf6460b8a5d1661))))) (q (q (q (q (w 0x25744ba8fcb114a 0x19ea52ec92512ee 0x305c1ec8e458f9a 0x132c457892f026a) (w 0x33b2723c4690b56 0x248c74a860907b2 0x1f5a676ce4712ce 0xf646a1ce951a86)) (q (w 0x259449689a1026a 0x199c6f98ced115a 0x33b636a8a5d0d9a 0x22bc6eac4cb1ba9) (w 0xb2a6f9c3d90376 0x37cc44e892f0996 0x37466e888a29be7 0x37cc723cdcd1159))) (q (q (w 0x2974676868d1ba2 0x13f436a854b1426 0x363c45a4a138f6a 0x69c0e781bb109a) (w 0x26b449a84cb0b56 0x25f44d3895b12da 0x162436a854b1426 0x284e27e86cd0f6a)) (q (w 0x90c03c91230f15 0x3c6c5438f1f13f6 0x254c4aa88c3027e 0x1e40e04ced9296) (w 0x3c7c41f81c18486 0x232c09f8f1b150e 0x27ea6c7c97712ea 0xb22d8c4cb0b62)))) (q (q (q (w 0x16ac4b386091692 0x31543ef4df38b32 0x363c2d88df31c93 0x143c0ea8d9119da) (w 0x294c3724e4b8daa 0x399e2cc87d51cc7 0x7ac209831f1f69 0x252473389fb1882)) (q (w 0x90a209c94b1142 0x414c2f6807916f6 0x1d5c4fa883f1406 0x4d43e787cb189a) (w 0x3f2c4528609182e 0x2dee4bb895d12ea 0x90c255831301a5 0x280c829858500f2))) (q (q (w 0x305c3e787570a3a 0x132c4fd88af03d6 0x152c2d58469098a 0x132c6f943138b12) (w 0xc4e2a5831312ce 0x25944d084cb1ccd 0x104c5bd8313115a 0x1b54386854b1c96)) (q (w 0x33b2189c6cd0b12 0x104e36a850f1b22 0xe8601a83a10235 0x20ec1cd8c411f6a) (w 0x22840da81b910be 0x104e0d3894b0826 0x2dee0d38c550f55 0x20743258c591661)))))) (q (q (q (q (q (w 0x20f262cc6091002 0x3c6c78f8a870382 0x31646ad88c7027e 0x16c45bd8e491b22) (w 0x69c2878d911b1e 0x315c12141c18daa 0x31645928b311e5e 0x1f2c52989f5103a)) (q (w 0x3f2c4528609182e 0x16c64bb895d12ea 0xe6c6de83910869 0x6d40dc886d108e) (w 0x31621c8c1a7115e 0x69c1c884cb1ab6 0x31041d091368723 0x6e4430883d0736))) (q (q (w 0x69c1c888a3036a 0x31041d08faa8723 0x6e443588450736 0x16c41c888ad036a) (w 0xc4c0d384130382 0x1b342c486d50a96 0x28ec17a80b48383 0x297c78d8f1f109a)) (q (w 0x1b54366850f1b22 0xe8447343138db2 0x21cc426839b1882 0xc4c45a81b50372) (w 0x26b426585ab034e 0x25f44d3895b12da 0x152c27e8a130382 0x1b343da85890daa)))) (q (q (q (w 0x2cc420d89048383 0x200440e8c591666 0x132c2d58d5b034e 0x245448e84fd122e) (w 0x704486890b1212 0x1b54366854b0f6a 0x1f1c75741c18db2 0x11a47f38f0e8627)) (q (w 0x216c0d4889c8723 0x6cc42741a990fa 0x4ac1f08f0e8737 0x248a209c4690743) (w 0x294c658441b9b56 0x16c62cb87d509fb 0xd7649183d906b9 0x22ba1cec39d1e51))) (q (q (w 0x22ea3dac967163a 0x67c0cd8e2b027a 0x69c20281cf106a 0xc2c1214405920a) (w 0x4a417b88c09427 0x1d2c3948db11aee 0x20ec64c87cf0f42 0x69c0ee81e110be)) (q (w 0x152c44085051cde 0xf644a4894d0cce 0x75c52441dd92b6 0x14742c642f79ae2) (w 0x7744904a3b9832 0x7764a782f71476 0x9c41d0908b1059 0x2692416c3d908d2))))) (q (q (q (q (w 0x13e441e45478a8e 0x3f643874a878b4e 0x32643e38dd2963b 0x20b6416888b108a) (w 0x21f4592c2710825 0x422a416c82d125a 0x20f45bdc27107b2 0x20b4620c9651246)) (q (w 0x141473781a703c2 0x406c12181dd0a96 0x2afc787482d8382 0x24d4351919508d2) (w 0x152c41689a712da 0x70480d824303ba 0x17144c0482d8756 0xcbc3f9807f1622))) (q (q (w 0x1a9c13883d91082 0x26546c6892909f2 0x8bc2dc8961130a 0x20b40eb82f70b4e) (w 0x406c12181dd0a96 0x1aac4c841dd8382 0xbdc2dcc9811b1a 0x70461281dd1476)) (q (w 0x90c7518aec83bb 0x220485089532036 0xe42416c95b1292 0x6b450c439184e2) (w 0x3f9c1c888ad1116 0x7044168b1d07b2 0x2c72445c1dd0a96 0x21f41f089858722)))) (q (q (q (w 0x774416888b125a 0x3f02445c54b0382 0x3f4c0448aed14b6 0x220c0d68b1d1433) (w 0x222c45189651246 0x152c0e081dd105a 0x414c57688749117 0x1f3c3ab8729221a)) (q (w 0x39bc0d381f70a6e 0x20b41d58fe70a0a 0x222c80d82430a96 0x2a1a445c1dd0382) (w 0x220c50c81a70356 0x90c44588a312ca 0x7040ee882d2036 0x2afc4c2488b8a96))) (q (q (w 0x10ca4c2c54b134e 0x32941e882e503ee 0x90c1c88089140e 0x1d5c4c289352036) (w 0x1a8c75787cf14e6 0x222c4d3896d116a 0x7740e0854b105a 0x359a416c1c1184a)) (q (w 0x248409a827116de 0x256c4a488a112a6 0x4d4417488b8486 0x11a41ec8f0f2116) (w 0x1f2460b498584e2 0x11a44c2889d1406 0xf641788d54930b 0x22b44968845026a)))))))) (q (q (q (q (q (q (w 0x26166208deb130a 0x465442682f11401 0x26144b688b5126a 0x7bc0f68deb1116) (w 0x18ec2d38243034e 0xeac2a58dc51b92 0x7040ee8c250af2 0xbc481d41dd905a)) (q (w 0x74c42f883b19ca 0xf6449b894d03a2 0x222e0e0870e905b 0x230a50cc8772075) (w 0x2dbc78d80d30052 0x14742c284a30956 0x2a1e172850f0b12 0x2bb621e843f0b09))) (q (q (w 0x20b450c8a871115 0x162432286670a96 0x24dc4a681dd1296 0x70480d82431292) (w 0x69c5de8c08905b 0x24840ee850f105a 0x2a1e138908a905b 0x2bb42c48175119d)) (q (w 0x24fc50c4b1183ba 0x1bb42db84fd12ea 0x34343cc879b103e 0x2c25b7c3d90cce) (w 0x68c6158c098052 0x30ac46f80d29857 0x90c3228b6f05ca 0x364446348dfa036)))) (q (q (q (w 0x9c4845883d1e36 0x128c25588df12ca 0x152c588851d0b0a 0x7742878aed0b12) (w 0x70480d8243105a 0x33cc4ba48df87b2 0x3c3c08f88ce9623 0x1f7a615c46904e2)) (q (w 0x73478d886b1c56 0x152c61589751622 0x7742878aed0b12 0x70480d8243105a) (w 0x332a588c8df07b2 0x69c588895d177a 0x237e0ee850f11be 0x133403f8e510b31))) (q (q (w 0x30ae0e98bbc9623 0x16242a58b11106e 0x249480d82430a1e 0x3106491892d08d2) (w 0x3e7c3db8aad0a69 0x2ef441b4c5780fe 0x11a462081a718ae 0x237c491892d124a)) (q (w 0x7042a5901b0486 0x20b641681dd0a1e 0x240c43181c9107d 0x68c09f8c0891bf) (w 0x18dc4454903833e 0x240a416c82d1813 0xc8473d41d183a2 0x11a40e58b109207))))) (q (q (q (q (w 0x44dc7d58fe1002a 0x3ed400680111f4e 0x744016839d1206 0x90c0ea817b0a1e) (w 0x67a0e5cc1d2036 0x72c192842502f2 0x75428e8585088a 0x16240e0854b105a)) (q (w 0xbc405a41cb83ba 0x2d61d58eff109a 0x25f428785891856 0x406c121893503ba) (w 0x70461281cb0382 0x3bfc825884c83a3 0x984473439d92b6 0xc943e88b5301ae))) (q (q (w 0x12ac3e587b9073a 0x11a42c285350946 0x307412189a70a3a 0x74480d81d502f6) (w 0x72c4be895b12da 0x7742c481c10a96 0x20ec17887268397 0x74650489851242)) (q (w 0x90c0eac1c12035 0x152c0ee81cb03a2 0x90c5b78fb483a3 0xc8c18b831d1a26) (w 0x12a43308b3b05ca 0x14742c284450946 0x77457686450a96 0x429c501426183a2)))) (q (q (q (w 0x1b943e787cd0eae 0x1ca481f439d826a 0x1e643e784259a16 0x13f417582e70a6a) (w 0x22b450c846904e2 0x2294453889f1142 0x98431d8243073a 0x72c32286670a96)) (q (w 0x407a130c3d903ba 0xb9418b824304e2 0xd541a78a24888b 0x1bb42648517101e) (w 0x1f8441385990b2e 0x1e8421244fd87b2 0x2c2c17582e709fa 0x18ec12182710112))) (q (q (w 0x128c25484450cc2 0x333428e8585091e 0x257c45189651292 0xf64130895d1272) (w 0x7740e586670a96 0x1acc1ab426183a2 0xc5c33086070dd2 0x131426384c90c76)) (q (w 0x414c2cc85970486 0x294c3ab87d5103a 0x24b409a8eaf0f9e 0x248448f8925113a) (w 0x152c13089271246 0x7440ee81cb0cce 0x46c012845084c3 0x2294870834d0732)))))) (q (q (w 0x9c47874425834e 0x10946e6813508d2 0xf64445863b0486 0x9843468aed0a96) (w 0x1982212c1dd0396 0x3ac468e8d13163e 0x161449984a30952 0x69c495851d0d56)) (q (w 0x7740e58925069a 0x90c6fd84b8888b 0x1f2c3dc84450c76 0x24b409a84691d5e) (w 0x7442a58425113a 0x7740e582610d1a 0x3a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325769998951832218976540553958704496654),(1,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(16,515043509127709532471063355532),(22,2031809),(25,905311496300560519),(31,2535548817783202240660741470543901),(32,20771479611373918284407259527203119136),(47,2312459644815663563120083462258719),(54,71334740861516989502693515),(69,136355549069409),(77,932325396946477086),(89,12952805423),(90,41875428490876226608705872226968625199),(99,71334740848004539675189385),(100,8855491099955487432747),(113,15532383704339938705427),(114,544757697290793403921059741836),(120,1139548710609158337),(126,117110136316040),(128,7822140148965404983432),(137,138551417905199),(148,703177750965524787600633831443),(155,2535581004225145997741678519263246),(156,76473745650163271243071657),(175,1089990970416709766),(176,1076465869292830766),(183,1085473625216540847),(189,1085473624679514269),(192,121508719665298),(200,71939720181063231424790694),(204,842264950345031835),(205,716158662683533451),(208,788217906391629969),(212,7084261378817700397089),(215,58035339139943329654644769),(224,1130537111965614286),(229,623995230935699306177767923771),(232,343045006045318075210354429542102733643835),(234,8966203108843704664239),(236,9224430485583290384531),(237,8634085101539662078048),(238,623995230935717322226350538811),(243,5801308944722386652897029327806496),(248,71335294263840300300902575),(250,8043645193034236928064),(253,14698135582),(257,166029410197518),(259,5821333838919515698717910129434638),(260,29922832695026112912244742),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(268,38883691791178304395944744653792084015),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,67706967192910982565568608),(284,1324083581899038726),(285,1324114368224616454),(289,1425454),(291,12953444521),(295,16616688727486171559200521059907477510),(299,111225787599529899735777297),(300,1085498363825430667),(302,2031835),(303,16711631032),(304,343045006045318075210354429542102733381664),(305,16712106153),(306,16711352457),(307,11584825526706189361181),(309,619045284240948065483298848935),(310,2170465435547780508135207559380998),(311,225322920576877649162462814225),(314,247605539200129040543652315146),(315,2150183021712667094620374800023562),(321,4868357726708106529163214493966366),(326,837765199746654346),(327,1053944579064430763),(328,1053937981860438154),(329,1053944578930204810),(330,1026944424125661329),(335,711654513233231905),(336,212523165492200682788326650029407069528578917757329434),(350,94902890714776554564698127),(355,828760199850746027),(357,32342160285472444838797343),(360,1076457629465960595),(372,1058442681200550027),(374,623997346519066714166891987078),(379,8892357587952934838429),(381,136355750281306),(384,4169432578453468749838),(386,2271877479334687806636249575604240),(387,869295894897729693),(390,16644964464),(393,11843291631065303212058),(396,139104530063535),(399,106114214789265),(403,7084382987553988771984),(404,39548103012022795903290971965470392454),(405,279806791223248854758038175773),(406,8855301946026721869968),(410,1378164161628233746),(414,1121529913046163637),(418,133603280773267),(419,1089973376486105234),(422,864778000075071521),(425,4612122915974116999197),(427,517249969341432039186687935647780430217282),(428,128150416794022560659816468),(430,7707909931336695836263705259753531),(431,7084234350619175419937),(439,12349341855),(455,747778050492341194612722188326),(456,3205006987011381251101328037863471),(461,5756068733877083168796),(462,227808472689253181393794760735),(464,37782326473734976247775261),(465,1121502422705234089),(467,1121489226216669329),(503,8929093430319905046642),(512,1135030264353112188),(513,136348435423329),(514,58035302246456279263821857),(515,9298276039463905222831),(516,136349777707105),(521,309517351981630540618521722909),(525,8043645190835213647905),(531,87421711761553),(532,783714306764202118),(534,16241590296),(535,864778000343506977),(536,9298240006266692165771),(541,14794739153262386675778),(561,435805674616520401644369838214),(565,1558304301049438219),(566,75264524673627467636146349),(567,12175328519691929477130),(571,9335110971468977643707),(573,12349456552),(578,9298140900131283918875),(580,130305953980587),(588,6511279955996864819152294406127648),(605,1026944423991804107),(606,8265123232005697019962),(626,596758131666370375412440481930),(631,1026944424327389329),(652,4612122915974116933661),(658,465519862336850895076083253388),(665,5111781306086415285293226949607455),(669,1094498417932353582),(672,9187347844601784541337),(675,16644915306),(687,123314123386407213708361757),(689,2515266406971510306941989988876316),(691,1026944424931451080),(694,1139536064883155144),(695,75566276427611317466275994),(696,9335079424827686338699),(697,623997346519066714172261376202),(708,1135030266232520860),(709,12987016787981636993041),(713,626471110534501574781065986187),(714,98967590600806),(725,32342344757422828942909472),(726,1917155),(727,1982691),(728,32342344757422829479780384),(729,297137347494716228791800496162),(730,1031429878388105249),(732,229),(733,132507124932816),(744,8781708649257690849419),(745,1630433368712503370),(746,13282196222757367775272),(749,16241918016),(750,131957033337000),(751,623996742093050394451981467816),(752,1117024664621293736),(760,16040960227),(763,111225344855148633803726895),(770,619041959399944847105205551238),(775,4237577169922119083631047376055497164277121058),(778,13429734148749316948012),(779,307042076882487431396084695084),(780,96217938993297),(784,1071971074416402571),(786,1562782060006162458),(790,1085463728873414795),(791,1135039063399415980),(792,1080994218401956012),(793,1135037413930541228),(794,67705712670180088998838368),(803,1860037229746282525),(808,5071201635227226074951005039313034),(810,16912449657),(815,1094503914685292717),(824,1130538209128112274),(826,136904432877747),(829,15790705694060463783962),(832,9298249016208954138736),(835,1058466873409659027),(836,623996742093050394454129205448),(837,19940793260981850140194676532354359330),(838,8265069192108837552161),(840,9187573055373505634504),(842,136351992594586),(847,9335156008563756302517),(848,14027440262),(849,9298140883638609731611),(850,138554908754100),(851,76171551124784806201032882),(856,125358554357964),(860,911220587444230069240163860512),(862,1020099166546597742856454406176),(863,623996741244292975086512381984),(882,1558296054712459295),(891,864777996719628321),(894,134706416558269),(904,14351864145614343323654),(905,37783101309053563100954672),(906,14499438098204019736582),(907,297135835857880420980431011864),(908,1825580289944514897476308764278790),(909,9335079442422825607322),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,16913465468),(914,3023169),(915,38884462676264129894566962479476637743),(916,3547451),(917,37783101309053563839307836),(918,3350797),(919,87421510361227),(920,3481873),(921,3514641),(922,3547409),(923,14315123789751604543522),(924,14499591230488700059682),(925,3186967),(926,1765424249612419078),(928,1071953479478657070),(931,3416349),(932,1558298803491528733),(933,3547421),(934,3023135),(938,14315123807345938333762),(939,3547423),(940,9298280542513038786761),(941,2515266397298923014271456770277404),(942,14499591248083033849922),(943,3186983),(944,1058459725644046478),(945,15973703867),(946,1085496717980950733),(947,9224218816399394553990),(949,3350823),(950,14942313105852063088706),(951,2974049),(952,6146189136449948229232385472061454),(954,3481903),(956,34155991687194967395319822),(957,139104932987093),(958,34458075442046894512341010),(960,58034269170230913495998497),(961,4427745561524495081490),(962,3350845),(964,3383611),(965,309519165923712734181814820878),(966,102816015270022),(968,2170378777931900061016850704842769),(969,136350045986846),(970,80273610948675),(971,80273610948709),(976,3547457),(977,711649014735487006),(978,75264524673636264870224048),(979,80273610948710),(980,1089951383434608754),(981,1080944184179867760),(982,702641815480746012),(983,15052993570294320398402),(984,15772377263),(986,7018307999974621793804271076630587),(988,3481935),(989,3514703),(993,136348703965304),(995,2842945),(996,2842911),(998,3514715),(1001,1116972981198831736),(1004,9335110971467836547242),(1005,76473708761182573352878288),(1006,3023201),(1007,1053922586415644778),(1009,12765709902292852367391),(1010,864776900026572833),(1011,3383655),(1014,76473782579687914745594029),(1015,34156139382775536758947882),(1016,32644945066125572801159182),(1017,3948044635120968785962),(1020,1058448728514674830),(1023,16040878255),(1026,1139543212648267957),(1027,16645005491),(1030,104580717454789901032095770),(1031,297140974714950986839901093940),(1032,1126033512672960563),(1033,136355885326525),(1034,58035339135439730027274273),(1035,1085491219147604103),(1036,557139818393957665187208216715),(1037,1085481873298382987),(1039,3416445),(1040,1562766664964194318),(1044,3383659),(1048,229254349152282),(1049,139104530342095),(1066,684627416971264024),(1083,37783396411922195417620512),(1084,72845455256518530608226440),(1093,1094505566167580878),(1099,8634008573885262413959),(1100,125359158288584),(1115,8892402621749313249456),(1117,837749804301860922),(1119,864771402066083904),(1120,11585118278274758623261),(1121,927821796849270862),(1123,981864992377716826),(1125,1008886590141939808),(1126,16980533486),(1127,113263120736410),(1129,1507367),(1131,1418702609883955260),(1133,11678310537),(1135,1008889889078911009),(1137,11946549383),(1139,1135006073687965820),(1140,10403004550),(1141,1085492868750647503),(1143,19647258394225192691089440),(1144,34155991763778153507848224),(1145,11806425149670160719904),(1146,623997044324487280414646984908),(1147,72846562308901618979520654),(1148,1094500068877803665),(1149,157786093346842),(1150,3394610769566388969486),(1242,31738103154494604124217358),(1243,1504264404458922058),(1244,100954456603869165722206282),(1245,1071970524325290126),(1246,837765198001520755),(1247,11142049619144025038865),(1248,3383583),(1249,2629919),(1250,279805581670185881383974608910),(1251,626472622208528154501192302766),(1252,8892393620597372199057),(1253,1292568831210160160),(1254,299615645240530850851462701088),(1255,10551947470165694996502),(1256,74962367019223544285446278),(1257,6420237140058287759494),(1258,940931148534630622182609690656),(1259,1508741613055508512),(1260,1292568830941724704),(1261,1139548161054187691),(1262,8264979067335235330075),(1263,3383599),(1264,12986944725439260139551),(1265,981886980193509403),(1266,1058460275534078091),(1267,1080943082252017745),(1268,8855148803293056737310),(1269,619041957665775254447137857670),(1270,626472622171621151705325478088),(1271,133603213557894),(1272,29319808793399880902377501),(1273,1458233),(1274,3481963),(1275,1026937277300465809),(1276,2515288693821595256373964144181282),(1277,1080977169931051089),(1278,11806425149669892284448),(1279,1067478468093370536),(1280,225322920576877649162462814222),(1281,10551947470165694996494),(1282,86441775180659589822799886),(1283,11142315338119512449038),(1284,1008911880251637793),(1285,1094477525801844870),(1286,123706803478673),(1287,14630723674),(1288,16644907176),(1289,132503030833198),(1290,133600864059416),(1291,15101141152),(1293,109962371203209),(1294,1085492868750647430),(1295,138001260003483),(1296,14508844018487257410519054),(1297,7637740263871517638790),(1298,309514328670813196232205615135),(1299,8080520683829738029195),(1300,9224214307853374275723),(1301,619041052373507220360624717962),(1302,76473782548160517928403146),(1303,16980492507),(1304,19647258394216945615552526),(1305,3121505),(1306,132506252337312),(1307,16778911919),(1308,34156139261164601313984526),(1309,76170628665970184674336924),(1310,5071191731404422082588666576322699),(1311,3514721),(1312,2892097),(1313,1445708812874547232),(1314,29319845686888028321480733),(1315,132504104542368),(1316,132506252288160),(1317,24181431311148993462222862),(1318,132502896591017),(1319,1292586425543950368),(1320,3121473),(1321,3383643),(1322,11678040115),(1323,2842939),(1324,3416379),(1325,2580767),(1326,326709956706777189055988631770224998973499),(1327,1134987379708313724),(1328,36574175408367542557073440),(1329,1139536065151606984),(1330,10671472673),(1331,29319845722916825407553568),(1332,34154552733070276633559054),(1333,9335178527110843547804),(1334,1026944424327389391),(1335,1085496716705276043),(1336,76473450479738993235148974),(1337,3547439),(1338,120407194820742),(1339,1071960626908471438),(1340,3514655),(1341,139104933011640),(1342,810742502202245148),(1343,74957828291418468139728920),(1344,932347937941610635),(1345,139105000005820),(1346,16980492475),(1347,264943047090355745753244368913),(1348,5111783786803636273337904238313633),(1349,1126033512875180210),(1350,9224466514379235483782),(1351,2892079),(1352,120409073901710),(1353,1094500068877803727),(1354,9799024774),(1355,626468388938715869480406302854),(1356,96217939001483),(1357,102816082550923),(1358,1062978718233223343),(1359,113811198828698),(1360,1085473625686343855),(1361,1139547611231699122),(1362,19647258394225192422604814),(1363,3383631),(1364,2892111),(1365,194069171658766),(1366,3416411),(1367,1139547611097473208),(1368,1089970077414260850),(1369,139104933011688),(1370,2744607),(1371,139104395944111),(1372,1507475),(1373,596759038434522062680233468043),(1374,1026919683100868776),(1375,1134992872366907451),(1376,837755299443515453),(1377,8929061886975671803965),(1378,16712106185),(1379,19647110820264355939139598),(1380,1067478470241165512),(1381,8781492448984833335435),(1382,932347939015483531),(1383,23878056036510077672480790),(1384,9334975834338937225364),(1385,72846562326912168728305798),(1386,95668787273862),(1387,1085473624612405294),(1388,837756402579324955),(1389,9335151509363249029277),(1390,16711983288),(1391,12550865043),(1392,3481969),(1393,1914091971019407408),(1394,1135030266030686301),(1395,9224444022772263788717),(1396,1135039063399211180),(1397,1080987070167130256),(1398,1135030266232520905),(1399,11806208971939372072977),(1400,19647110820272602746191886),(1401,6494024117452704669832),(1402,87421711761561),(1403,37783211921949166198521888),(1404,1445724207648047164),(1405,5132063721132225743661129644015788),(1406,132507191623814),(1407,1135037413930401964),(1408,1126002723596443802),(1409,19647258443769736931311642),(1410,11806208973589243494429),(1411,708174850526816272957429399599),(1412,11142315338119445266446),(1413,19647258394225192691040270),(1414,1053944579265749130),(1415,132506252443855),(1416,29319845682389375690997777),(1417,8080606261020428746886),(1418,10671570977),(1419,9150422825756194070571),(1420,75566829690313690879967366),(1421,9224444022773874122891),(1422,16779190318),(1424,1139543212648317098),(1425,932341341543014539),(1426,309517351981630540618521763869),(1427,3416427),(1428,132504104698025),(1429,1026944424864284879),(1430,1080959577744744497),(1431,1080969473349263407),(1432,14020088508102268911676),(1433,13577366650333239574576),(1434,125358554341580),(1435,7084252354570109820987),(1436,936862535503962271),(1437,74962293218737005824442568),(1438,981886983818403978),(1439,1116998273120706712),(1440,7084387452663326171179),(1441,1085487920612253835),(1442,9298280542513307353300),(1443,15973720283),(1444,106696890622551815101317200),(1445,16711614569),(1446,1121530463741837512),(1447,614076294750996169974489481358),(1448,11946803334),(1450,125358218772627),(1451,117108727029896),(1452,1085492869623087313),(1453,1135044011537268948),(1454,720663361889640587),(1455,16308986022),(1456,9224362949179656495238),(1457,11946737721),(1458,1094503914617913483),(1459,133603213525146),(1460,8818412964777934823578),(1461,1126020867819823238),(1462,139103322202320),(1464,136905573867689),(1465,1013397337668722827),(1466,134156727894203),(1467,1135044011537080521),(1468,8154384215269987958920),(1469,309517351501898090115840081937),(1470,12349513875),(1471,104576031414278396255133725),(1472,18136064199188913963876366),(1473,1139544860909068461),(1474,11806479192865420607517),(1475,1126033512673747122),(1476,1360188245757255722),(1477,13356005721448725102666),(1478,1139531114798727325),(1479,12416385161),(1480,1094475875259506845),(1481,623994626362167588914137374928),(1482,1126034609567867050),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,34156139261156903793066016),(1486,86446239585456102966550550),(1487,16309403835),(1488,41875570517269519063728295760819888273),(1489,76473524262212790373720271),(1490,12765709902292852490266),(1491,1071971074416271499),(1492,3579082731499056005146),(1493,76473782534648069174714573),(1494,15638052998),(1495,13577312604388663763017),(1496,986376289995956366),(1497,3579064711052628934688),(1498,34156139369260889183739936),(1499,16980582581),(1500,1139547610829095133),(1501,8892402614602286325936),(1502,87971601727633),(1503,97318457368710),(1504,1621361843598065703),(1505,2974031),(1506,11342651527),(1507,16309403883),(1508,16309379279),(1509,75566645367005737670795403),(1510,15101296721),(1511,113810125045899),(1512,1950091627960025114),(1513,309517654397557380915957006361),(1514,13577312604388730609711),(1515,1121530463809020113),(1516,2434178864865468816020628893401122),(1517,227054520492046),(1518,76171514204273411884818632),(1519,76171477315285563209113774),(1520,8781708645408662216839),(1521,1425555),(1522,24181431311140196295327758),(1523,1126033510123397274),(1524,75566497644411818020651146),(1525,139104932995265),(1526,1507463),(1527,16712007849),(1528,11843931192791401103408),(1529,133605965267144),(1530,1562802403186180128),(1531,3579082731498519134234),(1532,29319845736435870962507807),(1533,15906644173),(1534,11879653542),(1535,1135030266232520908),(1536,1126036812349587637),(1537,37783101309046414865981457),(1538,1121528814407164113),(1539,1139547611231781084),(1540,8966203116540487483598),(1541,94904624852840169098043423),(1542,16711467161),(1543,62870046267194771252543623),(1544,1126028562253856915),(1545,131957033336999),(1546,702645114417717281),(1547,12765561280205473407007),(1548,123708817023135),(1549,87971601817745),(1550,16309428459),(1551,7600923328665922953231),(1552,3579082724901046706193),(1553,8892402629995650195627),(1554,16779190507),(1555,3579064711052628590606),(1556,619041959436878880848242917580),(1558,15101173963),(1559,2951834853758357159953),(1560,10551893412126692425745),(1561,16712106177),(1562,2914918847612801204238),(1563,1135039612953682121),(1564,157786026098714),(1565,76473782561672416254984396),(1566,123617277192009961460531234),(1567,4612172457219889520669),(1569,104576695564619044209549341),(1570,1292595222710714416),(1571,2398328957001978265617),(1572,24181431311140196295327761),(1573,981886983818403975),(1574,34155069322960886986653713),(1575,16308961427),(1576,15101198369),(1577,2312442302471295236162314572079122),(1578,87971601817739),(1581,1878069771875614780),(1582,1855613346994094172),(1583,309514329630174497402702397472),(1584,209463139852314),(1585,16779190479),(1586,235851418918938),(1587,9298086822845727629327),(1588,1085498366040080493),(1589,4612208486567805157402),(1590,11843372707404541820988),(1591,563013731203112989),(1592,414381198799355918),(1593,19647258430245742634549270),(1594,4169450606598088679498),(1595,309514329630138468605683433504),(1596,14020088505352482938909),(1597,136902151209136),(1598,76171182131347190535807180),(1599,16980467919),(1600,76473745668184817652080828),(1601,1507379),(1602,277331515939597768003812868140),(1603,87971601719431),(1604,123705729687694),(1605,16644784218),(1606,139104933011649),(1607,5132068675008003069529822743593160),(1608,1126020867819135003),(1609,76473745632148873740386504),(1610,16711688309),(1611,14020646961052125724729),(1612,1558296054712459293),(1613,8855279415932480438384),(1614,34155991687204313848217632),(1615,14020088509201847386163),(1616,16712007873),(1617,1558314196654088221),(1619,133055538430126),(1620,9187564045973885362352),(1621,1026944423521681565),(1622,75566645439072129009819853),(1623,1121528263443390664),(1624,1558304301117038671),(1625,1139536064882999453),(1626,13577348635934797013040),(1627,309517654212968340240143351840),(1628,11806353092076122865689),(1629,14020088509751939129436),(1630,190225914232923),(1631,227055325896730),(1632,15973834939),(1633,1121528262033866920),(1634,9224430485583491711115),(1635,132507124990153),(1636,1085498367919333552),(1637,8043645186437167136801),(1639,1058466873409495179),(1640,116560313385109),(1641,113810125045895),(1642,76473487400253688167121097),(1643,1135043461982617778),(1644,1135043461982617789),(1645,29319845686869884500394006),(1646,9224218816400803995787),(1647,1058449279075721355),(1648,12349300883),(1649,1292601818639228957),(1651,133603213639846),(1652,11843372707404541722672),(1653,1441253589946695712),(1655,5132068672590077647826769537515724),(1656,133053390569618),(1658,1441253589946597408),(1659,1504289697051574351),(1660,1085492868750647441),(1661,9150512881256066572303),(1662,9298280542513307353309),(1663,1135044011537342665),(1664,75566645434563580439142602),(1665,8929151952371149299727),(1666,9335178535360469106861),(1667,4612172457770786193434),(1668,1072082975572320985181528924174),(1669,11806479192865622130720),(1670,11806479192865622065184),(1671,1139539913106481325),(1672,12550717587),(1673,16712097973),(1674,16711852213),(1675,623994324130717185555184304282),(1676,9335178530961013186717),(1677,139104932921557),(1678,92919471218833),(1679,65894058128377848882487442),(1680,264946674421302480245042307086),(1681,76171514204273411884744904),(1682,136903493353653),(1683,56221876695604885525307527),(1684,16980517099),(1685,34155991763780352531103776),(1686,1445681871819456526),(1687,1126031863943119022),(1688,1445708812606111776),(1689,9335178535360200933549),(1690,1860048775021191242),(1691,1661890391416889418),(1692,134705476894920),(1693,102816015343750),(1694,16308986040),(1695,237499880955918),(1696,1445699466152894481),(1697,2810220604971443568826262607629116493948780570),(1698,932325396946477102),(1699,9187564044322335940742),(1700,9335174032309725266120),(1701,309512818472836928721450778650),(1702,15772377295),(1703,123705729720474),(1704,123615100291544634567647238),(1705,1139544862318485724),(1707,8265136760399987286172),(1708,123616834470152191827386402),(1710,34458075464564892649193490),(1711,11806479192865420779552),(1712,114859759342597481028821024),(1713,1071971074416164939),(1714,117269494144196338226946082),(1715,37781330205425513064038426),(1716,16175161531),(1717,136902151209120),(1718,851739018086828855079337123847),(1719,122407096840658888262115334),(1720,1026944424931295389),(1721,1026944424058880157),(1722,13429788193594314203180),(1723,11806208973589042167833),(1724,122105197422654854925770786),(1725,8855148809893817745441),(1726,1085463728873414798),(1727,309514329630133965006056054801),(1728,8892402596458196713614),(1729,71939720181062681064751242),(1730,1126020867820175507),(1731,1085496716772638891),(1732,194069977063498),(1733,702640711069343775),(1734,2040037),(1736,10738720903),(1737,1126003273486385299),(1738,8892402629995650326701),(1739,94905289007702009469853725),(1740,10551947455322220896270),(1741,932341339932188702),(1742,1589821252104052765),(1743,19647258443765338347929626),(1744,16711565465),(1745,71939720181062681064857742),(1746,16616688737389691836617105506075492358),(1747,309519165923712737481087778833),(1748,8781438389294415822982),(1750,1008893188151312417),(1751,32340979549718945017839630),(1752,11806208973588706598929),(1753,1135039063399309484),(1754,1089973376083181702),(1755,2089335797133173826439968242941962),(1756,626473226745148367570164220060),(1757,1292583676697600031),(1759,594283158208386356740013293710),(1760,3394610769566388969494),(1761,8781587041621451587723),(1763,16175194339),(1765,1089973376083181711),(1767,16175161563),(1768,8043645194133748531233),(1769,96718677547955175890878481),(1770,309519165923789313520307920956),(1771,34458075442046894512341015),(1772,8412728729037641613469),(1773,9335178522163913654445),(1774,584376614251204040031361687691),(1775,136904030462136),(1776,1139547611231699131),(1777,9187564047075276095689),(1778,1121528814205788361),(1779,9224444022773874532522),(1780,711647911263723535),(1781,927828394320977935),(1782,34458075464564892649193495),(1783,8264843975289668640829),(1784,1013423729169260689),(1786,12987070831177165439005),(1787,76170628652456088264343707),(1788,12322934001327489499150),(1789,7600923336362504347663),(1790,4612208486016304275485),(1791,9224457533571481575594),(1792,73147133340642768407642226),(1793,837768498281513018),(1794,986391134678106271),(1795,96218006151303),(1796,1562793056464879630),(1797,102816686661770),(1798,71939498793112749145948328),(1799,9224218816400468467851),(1800,1058449279075877039),(1801,16242155675),(1802,810742502202261534),(1803,309519165923762285324668370958),(1804,9335151509361906786461),(1805,864790096045736000),(1806,8892118868581959295122),(1807,11946811527),(1808,7084337941660231131200),(1809,1085464278964977830),(1810,73148867537270222405910672),(1811,7084391984856363483200),(1812,8781704123665549222057),(1813,87421443252359),(1814,932346289680801930),(1815,71937949244090909535092874),(1816,1139547061341249709),(1817,990912328102273178),(1818,15772115119),(1819,833262149740863630),(1820,9298172442926029996188),(1821,8264857502583775559738),(1822,136905372475579),(1823,102815814115483),(1824,932341341542989959),(1825,1080994218401956011),(1826,12802333154119516422170),(1827,8634085138376321482785),(1830,1139547611231649980),(1831,1121528812259319953),(1833,5111786262684194531511312586350762),(1834,1504261105521393743),(1835,12322906976431257542670),(1836,87971601817747),(1837,102815075917971),(1838,788217355763310608),(1839,96217939001479),(1840,72240402059878364520595473),(1841,1860037229746282527),(1842,87420973490319),(1844,10671571079),(1845,12550783123),(1846,981870487519322139),(1847,9298172442926768193692),(1848,1139547611231781052),(1849,2957607),(1850,8781492448434473623694),(1851,76473561182725831608721580),(1852,1135028616763613340),(1854,8633787863964255625246),(1858,6494042137350181625991),(1859,8892141388779454971934),(1860,76473782525637020488368316),(1861,1085496714558021774),(1862,1071986469458493610),(1863,76171514204273408931692711),(1866,12987016787981905813536),(1868,13577348635934797389872),(1870,905311496300560529),(1871,1139516821147680944),(1872,10604142622),(1873,1418684466263973917),(1875,1085492869623152852),(1876,16241639454),(1877,139104932765865),(1878,8043492043707663343646),(1879,12765628834750780792858),(1880,9187564047073665196177),(1881,1089990970819854536),(1882,9335178535359059763357),(1883,9298140884736309698590),(1884,15975236169797300600849),(1885,8043694749126906568850),(1886,1089973376150290567),(1887,1085495067505451184),(1888,1121528811319943336),(1889,37783211921949165929889821),(1892,5829855740962542395422),(1893,102816350814342),(1894,106114617516192),(1897,16443195571),(1898,1080981022584717456),(1899,9298212923638247186507),(1900,477896845173195353846318374943),(1901,16711688378),(1902,134702523916454),(1903,1139516820946280621),(1905,16980467887),(1907,8892199937224012447774),(1908,123709018071193),(1909,9187347845151808798750),(1910,10604191774),(1911,842260551895695494),(1912,102815008669830),(1913,123709756276893),(1914,815239504021627016),(1915,12987016787981637378080),(1916,18112759891526742782501747786997104674),(1917,1634859997224173600),(1920,71939831077705953421156518),(1924,981899631557959818),(1925,1548469),(1926,16309379247),(1927,27808651491857247890653210),(1928,132507124932784),(1929,309519165923789313519502458912),(1930,7084252339176946802713),(1931,8781442908837834277003),(1932,58336611359628461123166238),(1933,87421711687819),(1934,101165808476307),(1936,788217906391654539),(1937,16309403867),(1938,1080987619922919568),(1939,76473450479738993033724076),(1942,101166815002762),(1943,8265069165717538734161),(1944,16712007861),(1945,16443179189),(1946,9298276039463032807609),(1948,4827778040735130712100415426609286),(1949,299613830707999702000601530415),(1950,1116991675178483832),(1953,1558304301049831450),(1954,13355924648408021327914),(1955,9298023757610624966720),(1956,139104395681967),(1957,1562817797959680060),(1958,10551749296938616569873),(1959,62871780364736984255660168),(1960,133603280773290),(1961,76473708765686720051503284),(1962,9335178533709792370861),(1963,1026944420635943057),(1964,56826413437433838415724686),(1965,702630268192399451),(1966,124806650757288),(1967,1026923531391565992),(1968,1026919682631073959),(1969,8412526040113757872262),(1970,8929151952371149840465),(1971,9150566931049000927325),(1972,619036820284448719183235235996),(1974,123615100178952994481725446),(1975,309519165923789306371401580573),(1976,1012654900665982928595003260938),(1978,990912328102273181),(1979,75566276283478535056892058),(1980,842272647530389643),(1981,9224462037722743783594),(1983,101167016517767),(1984,6936818042713054355603),(1985,5050629510475226618364532559044640),(1987,8412557571908487667847),(1989,1139544861982556347),(1990,76171514204273408931684519),(1991,76473782579687911188750491),(1992,42041866010943438212262158025358778540),(1993,139104932765880),(1994,12349202567),(1995,136903225057464),(1997,3579078221848289452046),(1998,623997346519066714172261015722),(1999,12322861933837510909966),(2000,136905372475561),(2001,136904432885932),(2002,1139513522210095258),(2003,810742502202212376),(2004,1139544860909068476),(2005,1053941280395296874),(2006,34155512067351497626869777),(2007,9224218816400804126867),(2008,1026919682631098536),(2009,16644177936),(2010,927840490828922958),(2012,80273610948723),(2013,14630674522),(2014,16242131034),(2015,86441553675605619815735313),(2016,86446239585456102966550542),(2017,1139516821147680940),(2018,101164868780166),(2019,38884340828257813667862648739894386702),(2020,136905372401833),(2021,8265123242997524987979),(2022,12483190842),(2023,15704416362),(2024,16242262122),(2025,981870484633411611),(2027,1135043461848514747),(2028,16175194158),(2032,1008905284121591904),(2033,8633724813569472438288),(2034,136354475171936),(2035,711654509138894875),(2039,123315045737123898500644930),(2041,111234162421339913628229664),(2043,12766061180315008196639),(2044,50180425894263872336332128754988285986),(2046,12987070831177367158816),(2047,8781582520977380950155),(2048,20771215915288153484462596383238602758),(2049,1071970522580246663),(2051,8377254202826782809875593961103402),(2052,8781636581767242694795),(2054,117570471193471488694116358),(2055,8892402629996791070865),(2057,123708950970513),(2058,1026944420837302417),(2059,13577312602188029632529),(2060,9039467596654743879706),(2061,16779190447),(2062,106390084321065885076029457),(2064,1067478470845169864),(2065,14020088509750865256508),(2066,1360184397399408654),(2067,76473745672688417816322255),(2068,122406174417886809864421391),(2069,9335178534809304211644),(2070,1085497268340654256),(2071,1139543212648169648),(2072,1085491220019667089),(2073,1139536065151434912),(2074,15385147560759608696863),(2075,9224444022772263690413),(2076,11585037196439035723823),(2079,6368958896100940945220405467365416),(2080,72845455256526777952116878),(2083,455589439917763151975300726815),(2086,12349489191),(2087,139104530219189),(2088,13577348638134156230704),(2089,86441553765684210439553055),(2090,12349464745),(2092,1360188245690105870),(2093,11142306355109513519118),(2094,123709823328401),(2095,16711688370),(2096,9298276025712023183453),(2097,623997344747949569275357003930),(2098,19647258389718843613388814),(2100,66497856824778177679360139),(2101,125358554284109),(2103,1121529362954821816),(2106,8781438404139701903502),(2107,8781492448434943303822),(2108,10551893420373096783894),(2109,1071952929924194446),(2110,139103590383803),(2111,136905573703833),(2112,139104932503705),(2113,564566551012904980684949651611),(2114,626473226634485914227076202653),(2115,9335061411529963667552),(2116,8892357563211104788625),(2117,23878683284360327426474001),(2119,279807093454708262015361998880),(2120,32342123337914710390685710),(2122,104576695564622343550132250),(2123,9298140877039728304144),(2125,279803768724178326555694850080),(2126,75566276283484032883556506),(2127,15975290212992829071374),(2129,1359929),(2130,96725207695351221758197774),(2131,1059696320886729280101571313679),(2132,1914091971288039472),(2134,5801308950768048777592174132060182),(2136,8080601748622762098766),(2137,72845418363038630533013646),(2138,8707655931444491026493),(2140,264946673867810079443064709137),(2142,9150639005139001606187),(2144,2031858),(2145,136355683876942),(2146,1139544312159625389),(2147,37783396411922195417628704),(2148,9335174031210683146397),(2149,16308936857),(2151,62870046285209169762017416),(2152,15033376864),(2153,16644833376),(2155,136905506619573),(2156,136905506594969),(2158,8855491110951476633678),(2160,16644292638),(2161,1080962878159519856),(2163,9298212975316300472413),(2164,41875144472763757057525538908229812372),(2166,16644571200),(2170,12359881541468409315402),(2171,1562817797959811164),(2173,1026919682966642856),(2174,1049464069583937707),(2177,10551803340134145040398),(2189,1121523863047831731),(2191,264937001834009812461609500686),(2192,7600896314764337471503),(2198,8855301930079440609313),(2199,864774697848676383),(2200,711652310518341665),(2203,981883686357368922),(2206,133054732230734),(2207,16242032718),(2211,12885844032),(2213,810742502202146832),(2215,133053390635154),(2217,71636529450430093679771784),(2224,9298240005716868702286),(2226,16644685902),(2227,940910601039015841510602686524),(2228,264946977058585738679398121486),(2231,614090198246593551793849942136),(2232,626472924476817994559859818664),(2233,202865264680974),(2234,16644522042),(2236,1876089),(2237,34155991687212009825378318),(2238,12349407279),(2239,11946475567),(2241,1982585),(2242,136349106462736),(2244,8929151952371149709393),(2245,11678318759),(2246,1360019),(2247,16241868966),(2248,16912449651),(2250,9298212957725321977899),(2251,16241868974),(2252,133053390635142),(2254,16107069552),(2255,16242311280),(2256,16644243480),(2259,1026919682765324456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x744212cdd112b9 0x7460e581dd04c2 0x742130c8310f35 0x30c20e8c1c1184a) (w 0x414a222c4cd149e 0x1f4612184fd9b76 0xc7489b482da036 0x128c45b49038646)) (q (w 0x25d47228eae916f 0x18943724985826a 0x3bac86b4625826a 0x90a50cc31b1dce) (w 0x22dc58fc63b0166 0x14742c28a1916a7 0x72c0ee88a521c2 0x1f248294a1983a2))) (q (q (w 0x44c56b47c99d5e 0x18ec0f58ba095af 0x414c6188243107e 0x25d475787cf0eae) (w 0x2dbe09a854b1296 0xc9418a87270485 0x447a393cb5305ca 0xc5442282430112)) (q (w 0x1f425a9c2e5064a 0x11145a988b70c76 0x16242a58b6f0e4e 0x8c2393c4a3026a) (w 0x8c66b58a471a26 0xc6c1928ed91b59 0x14742c288b70642 0x1c9c0d38231163e)))) (q (q (q (w 0x2864016851d0b0a 0x7440e581dd0b12 0xc5445b8bfe8463 0x434c31b81130486) (w 0xc6e0ee823103a2 0x3f8424f9037116d 0x328429185d90b0a 0x74431b8c331a26)) (q (w 0xc6c0e081dd0462 0xe4c55082428463 0x2b5a190c17d0226 0x8c40bdc32102f6) (w 0x7740e885890636 0xc1c2ec91368463 0xe4c6898ca10486 0x25742c4802d0226))) (q (q (w 0x7460ee81d10462 0x20b2118c5d917dd 0x7042a589350376 0x22d44ad81dd12fa) (w 0x72e0e8896d0396 0x5ec2c4431b805a 0x72c0e881dd12fa 0x148c619417b8636)) (q (w 0x24841ec91668397 0x77668f88ce83a3 0x4fc54a431b9cf2 0x75c0d1819f0052) (w 0x204437643218636 0x5d46c843258762 0x1f4646784510e4f 0x6b46fe86b51a15))))) (q (q (q (q (w 0xc843e78eed0f42 0x2224495850f1932 0x1ad635583ab0a96 0x24f44bf8c610c1d) (w 0x984495813511a2 0xc842298eed026a 0x152c4c0850f1ae2 0x1aac35a89990756)) (q (w 0xf6449546b582f6 0x29fa35ac6ab0d6a 0x3584308824d0216 0x2e74685816d1a1a) (w 0x1d2c40e81ad18f2 0x1f3c52988b30eae 0x143c1308c990642 0xeac2a588910256))) (q (q (w 0x24cc1ec817b1356 0x9346eb410b8d6a 0x1d2e6858d0d139e 0x6040bf83090571) (w 0x3bd42268f3d16a2 0x21c401b8d1d022a 0x69c0db81b31096 0xec4197834f0e96)) (q (w 0x1f3c13487570e52 0x263c33386e50c4a 0x98428789911ae2 0x31ac2a583d9026a) (w 0xf642a586070c22 0x22cc09a8d07026a 0xf64085850f0642 0x152c35a89ab1266)))) (q (q (q (w 0x2ef2085c17b0756 0x1bdc42181818a1e 0x24ac35f81cf034e 0xc861d586ab12e6) (w 0x184646787270115 0x40d40dd87d71d29 0x26ac49986111166 0x2bb4190897b12b2)) (q (w 0x5ec2a5810b0b12 0x342a085cc8b005a 0xc861bd846118a2 0x1e64308ca530a69) (w 0x35841268bd88d6b 0x145c35a8d0b1a1a 0x1bb430684690b62 0x184440e45178dde))) (q (q (w 0x22bc0dd84690a2e 0x145e33388d9130e 0x22b409a81bb1a85 0x285a2d8c9a1125a) (w 0x183618d8d7103ae 0x3634308c3ab0a1e 0x3d2c37246b58216 0x398c40e46bf8cfe)) (q (w 0xc920e8c1d11142 0x1f3c5298729103a 0x22bc3da81350e4f 0x1c9c372474b8e56) (w 0x7443a588ad026a 0x5ec0e0854b0b5a 0x19fc6fe41d18d6a 0x363473c8881169a)))))) (q (q (q (q (q (w 0x1b1c19086c28e4f 0x1c9c6b886bf0643 0x2484450813504c2 0x42c6c6817b0a96) (w 0x40645a647278d6a 0x36342a58e791fce 0x22bc80b882e8e97 0x169c570813503da)) (q (w 0x1724230879d04c2 0x169a190c6c30642 0x10740d3837b1f2e 0x18fc12182f31a1a) (w 0x14d445784670ae6 0x1e8452986730dca 0x19fc3768827103a 0x36346b8854b0642))) (q (q (w 0x117435f86c28643 0x1d2c6b88321113a 0x7042a581d10e4e 0x1ad40858d8d02f6) (w 0x182487b8eae83a3 0x1afe0d38a168643 0x30a431f824320a6 0x14dc3e787570ce6)) (q (w 0x1c9e44e81351242 0x14dc3938a5318b9 0x1b0c33f8321125a 0x4d42be8d7108ba) (w 0x2484497889d10fa 0x1ad40e883d907c2 0x5ec0e0854b1b1a 0xc0c42141d18216)))) (q (q (q (w 0x2bb43e885888643 0x34a3a5c1d10e4f 0x217c0f2811702fe 0x1e4088883b098a) (w 0x40742cc837b05ca 0x343450289cf0b2e 0x9843a787d71a16 0x22843468135206a)) (q (w 0x152c4a589551242 0x16c46ea85169023 0x193228bc6af14ba 0x90c1c782f30b86) (w 0x229431f82690996 0x15cc30188ab115e 0xe3e2a586730dca 0xe3a2d8cda10699))) (q (q (w 0x127c5398a5315c2 0x209c40e88230952 0x19fc29186ed0b0a 0x1d2c2c488110a2e) (w 0x7040bd810b03a2 0x36345a6438f8a96 0x2bb4085838f0a2f 0x16c21c7c17b03a2)) (q (w 0x28fc1d88e95065e 0x1bb441388250e52 0x4d428b854b0cfe 0xe3c497889d124a) (w 0x1d2c4088aed0216 0xe3e0bd81d10b12 0x1f546d0912f1d29 0x152c76986e514a6))))) (q (q (q (q (w 0x24940bd892f0756 0xe3c1ec889d0a2e 0x1624576874b1022 0x746085817b03a2) (w 0x1c9a1c7c1cb1cdd 0x2f4441345238d6a 0x1ad681a874e8b63 0x3e5a393ce7d115d)) (q (w 0x35c43a5c5a70726 0x7bc2d3481183de 0x2d343618e7908c2 0x3b4c54448259b1a) (w 0x74441283ab071e 0x3634408817b0216 0x4072416c10b03a2 0x437441d89fb1692))) (q (q (w 0x3e0a46cc94b12aa 0x22bc4528f190e4e 0x3f8c4234a19834e 0x1d5c40e8c310dd2) (w 0x4d437287cf14a6 0x69c0f588d91432 0x437487b86e483d7 0xf446b548d99142)) (q (w 0x22944568dd51433 0x28641924a47915e 0x1f3c5298729103a 0x236452381350dca) (w 0x2cc4a541eb83d6 0x236605988a4864b 0x13f619281a709fa 0xf4453990250865)))) (q (q (q (w 0x1b9431280890f9e 0x90c19284fd11b2 0x180c2fd82690c7e 0x145c33f867303d6) (w 0x72c22484a9093e 0x148c416858915da 0x36340bd81c10a96 0xdc20e5c10b03a2)) (q (w 0x2bdc1bd86cb1826 0x19fc7378ed3034e 0x152c73c85170d22 0xf640bd89610756) (w 0x74608581cb1246 0x34340f5cbdb0f31 0x20f403e8303099e 0x69c0eb81ed1146))) (q (q (w 0x19fc57c841c864b 0x20f4361837b0606 0x169c27784611f2e 0x7442bc8d71064a) (w 0x25244b0810b0a96 0x248c1ec817b12ce 0x18fc30041d18396 0xbe481f824304d2)) (q (w 0x342c1ae82f305fe 0x1e84394881f1a1a 0x257c2cc87e10fae 0xc9649183d912ce) (w 0x11441b8c029181d 0xc940d38ccb0836 0x161425184a90956 0x199c2a5851d1132))))))) (q (q (q (q (q (q (w 0x132c57689610382 0x259c4a481d112ba 0x3ae20e8c17b0396 0x228c41e88271fa6) (w 0x69c0f181f70dda 0x152c441838f07c2 0x18fc12143259292 0x19fc4088324871f)) (q (w 0x5ec0e58961104a 0x417a0e5c10b03a2 0x2bb40bd85171da6 0x72c1d5810b03a2) (w 0x6ec5fa8c168217 0x74670f82428397 0x22d40d38451073a 0xec4197831b1cde))) (q (q (w 0x147464c87cf0e52 0x224c3518abf0a1e 0x25b41d5854b1cf2 0x1842192c10b126a) (w 0x21321f0c10b132a 0x106e0d381ed1f5a 0x13bc42681b71f59 0xf8445a841b0b4e)) (q (w 0x256c4ca83250af2 0x5ec4d6893512da 0x2fe445a43258216 0x2bb44be84cb0fa2) (w 0x25b42a583250b12 0x42c4d6893512b6 0x30c4426432582f6 0x69c0fb8757116a)))) (q (q (q (w 0x112473787cf1832 0x224c351851d1932 0x256c4ca854b1cf2 0x285c6b843e192da) (w 0x42c4ca83e103de 0x3b342a043e1864a 0x26cc43983a50802 0x3a5435581a7036a)) (q (w 0x22d43728a530faa 0x1624576897d0fa2 0x25b42a5899f07c2 0x42c4ad817b135a) (w 0x6b41cd410b864a 0x6d68bc899082f7 0x68a0edc1db12ed 0x259a192c1a502ea))) (q (q (w 0x9ba1cdc9490996 0x1ed44d0426f84d2 0xf862348b8a874b 0x10064ae90531149) (w 0x106e1c9867506e5 0x267442182f10431 0x212c1eb908a8433 0x8643558891217a)) (q (w 0x86687683ab0486 0xf5c219c6ab1121 0xeac33d84fd9582 0x148c73088368a47) (w 0x47c64585370f9a 0x23342268a951532 0x69c0f091650432 0x86650b850f0cce))))) (q (q (q (q (w 0x152c10c845b1dd1 0xeac2bf8a6b14c6 0x269210cc10b0382 0x4355896b1d5e) (w 0x29645568b270eea 0x2247e0874f0ea6 0x438480d8fd30486 0x148e3e685228003)) (q (w 0x148c75745418a6e 0x3f4c87685471916 0x169a291d16521c2 0x148a308c4f503e6) (w 0x298c2a582190d7e 0x7041d5857f14d6 0x10f40ee42198216 0x148e28785050b0e))) (q (q (w 0x1e463846758756 0x152c2a3832508d2 0x86433a91651916 0x1ed61eb867a8d7f) (w 0x204609583d71e1d 0x25d44428fcb04e2 0x20b653089cc904b 0x24b443e832b125d)) (q (w 0x25243a4888091b3 0x406c1ce824292c3 0x2204450868d07ae 0x209458e439d9242) (w 0xe74000842f124a 0x704333854b1916 0x2612000c6bf0432 0x249444288a507ae)))) (q (q (q (w 0xf5c35d841e873b 0x1f5474a888d1356 0x2ea43e78a530f42 0x3f9c1ce88d90a6e) (w 0x22140d688a4873b 0x4592412c42f124a 0x19ea1cec825073a 0x261674a88d9947e)) (q (w 0x228c4b383d71fa6 0x2524491888312ba 0x152c0008825073a 0x1f22000c6bf0432) (w 0x90c8708547026a 0x1afc8b2854b2036 0x5dc204439d8382 0x32cc01b844d022a))) (q (q (w 0x2824869834d0b6a 0x864085839d034e 0x664580010d7e 0x1aac4b989b71331) (w 0x3abc3e587b91372 0x43842a3813508d2 0x434a0bbc54b22ca 0xe7687090ed0376)) (q (w 0x435f821902ed 0x3dc08a40019916 0x43840dd90ec82ef 0x4ac2198e6c8433) (w 0x10ce2a590ed0a82 0x43b227ec3ab09f9 0x33222a0cfe70a82 0x434a35fc61b0c6e)))))) (q (q (q (q (q (w 0x10cc08587c98afe 0x10f46ab44339916 0x265628781dc9107 0x19d6219858f0ce9) (w 0x152c33a85411915 0x1f6c014808a8a83 0x11042c0832508b6 0x228426588ae8ceb)) (q (w 0x186c31b8cc68fb7 0x6d4659844d0116 0x10cc000810b0a82 0xa261448242836b) (w 0xeac8698a6b14c5 0x10cc50b88828867 0x6d40d3810b0382 0x10ba219c10b0f92))) (q (q (w 0x163c1d581b50a46 0x1f442da442f8866 0x10cc21786751966 0x8640858001036a) (w 0x2a8a000c1b50866 0x117453141b58b5a 0x1a3c3618d8d0433 0x22841c888ac885f)) (q (w 0x846f58fc71146 0x103c0fe8243055a 0x12ac1e883992036 0x36e4197835b0946) (w 0x145c282867d0b0e 0x98c53d854b0b5a 0x10bc44189950d1e 0x7041d5810b0002)))) (q (q (q (w 0xeac4418995104a 0x860858001085e 0x841c8c45d1965 0x434786c31b1a) (w 0x2b9c20740218216 0x145c44c83630c6e 0xeac21788831b72 0x147453d8d8d0d1e)) (q (w 0x237c1af89248867 0x12ae771824286bf 0x70401083910865 0x434786c31b1a) (w 0x9c43f940018216 0x323401680008043 0x335a000c10b0002 0x45d42d68b750682))) (q (q (w 0x21d2085c51d0002 0x6a40bd8851037e 0x6a6000917482f7 0xe465af802b13dd) (w 0x1634254849f153a 0x10ce085851d0352 0x19fc363837b1709 0x294c3d0881d0dda)) (q (w 0x11a41f585350f9e 0x245448e887b120a 0xe42291c90b1212 0x39bc0d385232036) (w 0x10cc2a580010a0a 0x79a291c5890382 0x247443d889b19c6 0x7dc29d8e3d1216))))) (q (q (q (q (w 0x69c291901b1476 0x40e085051cde 0x79e21985891cf2 0x1142291ca5111e5) (w 0x145c33b8d2f1c3e 0x79c2198e790382 0x15060e08c2503cf 0x23ca18dc3910635)) (q (w 0x37f41f588af15f2 0xa2c0ae90628b0f 0x24142c3891c8b1f 0xc6c2c7890b10f6) (w 0x69c00081c10a96 0x2a2473c85890a76 0x19cc2fd86030c7e 0x145c33f86930cee))) (q (q (w 0x163473784a90a82 0x79c28e850f1132 0x39e42c484331b1a 0x11a458841e78382) (w 0x24541218835121a 0x337458c431b9212 0x14ee6c485988867 0x380a2a0c469099a)) (q (w 0x8322c3c31d0646 0x3d445f38057028a 0x6ec202889a8b1f 0x31c22dac905121a) (w 0x152c17b8675a242 0x60217bc9091222 0x152c2da831b03a6 0x90c23482f70cea)))) (q (q (q (w 0x42a58909122a 0x2f9a0c0c1d503ce 0x2d645248df702fa 0xbde2be8d8d1ae2) (w 0x60218dc1ff0a49 0x2bd20c0c1d50722 0xa9433245b58282 0x34f41fd86c10792)) (q (w 0xd045ba8231226e 0xbdc2c284a30952 0x6044858c8b067a 0x40e085ad0a3a) (w 0x2f7c0d4418183ce 0x169a17bc18103aa 0x1a4e0f784a396b2 0x90c34981131219))) (q (q (w 0x2ca476046939222 0xbdc28e869307e6 0x6040f3800103aa 0x75626589a08303) (w 0x282c0a2820d0791 0x75217bccdd0866 0x75625c84b708d2 0x2cca0edc1db12f9)) (q (w 0x11a417984cb1a6e 0x241448b890d0486 0xfce4848915123a 0x10ce0a481451185) (w 0x397a291c5231661 0x19fc56246938282 0x14d4529881d0dd2 0x39723e4c54b1ae2)))))))) (q (q (q (q (q (q (q (w 0x152c19284050a82 0x3a5469a87d4864b 0x143c192889b0376 0x11a42a5890507e6) (w 0x243448b8909122a 0xe8c0be8ecc864b 0x44c12183071c06 0x243419283931802)) (q (w 0x245c23486090f92 0x24444848915123a 0xa1410643258b5a 0x163c0bc83cf07e7) (w 0x2e7a202c3411c3e 0xc9428784050c86 0x40f381810216 0x143c202410b8382))) (q (q (w 0x42c48581c103ce 0x190c445410b8002 0x3c34085c1810216 0xc96604810a8303) (w 0x6a40c0c1810721 0x7b430f8326880b 0x29246f187a50d96 0x363431b8b590bae)) (q (w 0x133c4e24327a036 0xbcc0f688350a83 0xc9c48b845b0b4e 0x244c4848579120a) (w 0x3c3412191211ae2 0x79c6c6860d0216 0x4202850f0382 0x7be0f7874a864f)))) (q (q (q (w 0x5e45b38b650419 0x11340f783270b1e 0x7046c68d710a1e 0x5e6202810b03ce) (w 0x16120f7c6730a2d 0x3a52193caed195e 0x9a40dd82c1151e 0x1f44301889b2242)) (q (w 0xbcc484854b03de 0x241448b8f0d0486 0xc9419384a9093e 0x10140f38001121a) (w 0x5e40e0810b15da 0x5f456b41ef8302 0x106c2fd43259542 0xc9419384a9093e))) (q (q (w 0x44c121863f060e 0x7bc0c08393121a 0x40e0840502f2 0x169a085c10b03ce) (w 0x20ba089c4f503c2 0x25da0bcc8750386 0x22ca0c0c88d038e 0x22b20f3c97b0376)) (q (w 0x11a461041ef9d5a 0xc9e7ae9170864b 0x10162348e090a69 0x3d4402b8e3f02b9) (w 0x143c5ba881317ce 0x3d4220dcb9f1b8e 0x2a5427acbe700ae 0x190c5ba8e1f1026))))) (q (q (q (q (w 0x106c5cf83410b5a 0x106e28781c10352 0x2a0c2c2c44d0891 0x106c2c183ff0b1e) (w 0x42c0e081a90a3a 0x160e4e188f28837 0x6a420d8f0d0721 0x106e6758a7a8353)) (q (w 0xf4429a87cf0f42 0x21ec0e3851d1b72 0x11a4482868f0a96 0x2434484890b122a) (w 0x70408581a9085e 0x2b14659442f8002 0x42c0d4868f085e 0x298a217c0011222))) (q (q (w 0x163e488868f158a 0x163c4418c250a2d 0x10bc000868f0382 0x380a0e0c10b0352) (w 0x43246598b711a26 0x10bc0e089110d1e 0x608581a90002 0x16b48628fa314f5)) (q (w 0x30cc00041c19bc2 0x42c0d4868f0382 0x42e6c581788003 0x5e6000851d1d65) (w 0x14f20d4c5331165 0x25a44ab8469024e 0x107c1e58ac28383 0x1b0c1bd86fd0de2)))) (q (q (q (w 0x144c22e80ef1572 0x167c28e81791c26 0x255c4b48e55098a 0xc5c2e986608797) (w 0x13144d4863b1afa 0x11a42a985991d2a 0x10bc1e58978885f 0x1e404488490486)) (q (w 0x27d43ea8d991862 0x294c3d087570f72 0x43040e087cf0f96 0x25a409381ad02ce) (w 0xd8c55841c192ae 0x1a6413186c70e0a 0x263431386290892 0x10be2b381788797))) (q (q (w 0x14ce4c6859f19fe 0xf2e34c83cb0e01 0x3864385840b1561 0x90a2c7c26317ae) (w 0x1e403f85d385be 0xf2e21f83ca8c1b 0x9c41d0c5570741 0x40dc33046fd88d2)) (q (w 0x4ac787474b8c3e 0x1f462b3859e8f93 0x22da3f9d06f0b3d 0x3a9c2c681790c72) (w 0x204e841909c8b1b 0x25a2441c07d032d 0x26c2445c9190ec6 0x154c2b08969145e)))))) (q (q (q (q (q (w 0x24461f586ec9187 0x6124cac2790571 0x15444b449b980c6 0x169c22d8a62938b) (w 0x1eba4e6c98d0b46 0x2ec2505c5270a56 0x1544447896903a6 0x340c6384a178ac2)) (q (w 0x18ec234831d11fe 0x25a44ab89a30cca 0x379466a85d71bc6 0x167c2a58a630ad2) (w 0xe345588629131a 0x7e250cc231155e 0x141c2c786d303ba 0x167434c8c930796))) (q (q (w 0x13e42798b5909da 0x2ac43148a1909ce 0x2734557838d0732 0xf2e118898d17d6) (w 0x163e50189c31a15 0xf9417e82750bd9 0x108c577846b0dce 0x1e845568b27083e)) (q (w 0x101425a87bd0f6e 0x9d603e858f08d2 0x246413a8cc11345 0x9d64c5807d0b1e) (w 0x233c0ee8199143d 0x9d4458870f03ae 0xe343298ab1052e 0x1b0c0d3893106f6)))) (q (q (q (w 0x168c4b48c330d8e 0x147428185070a3e 0x13e45ac89571092 0x8c44c684c509ce) (w 0x7761e58cff1362 0x226428e8b39194d 0x1f3c03c909e84eb 0x22c444c8ca30986)) (q (w 0x69c447896904ea 0x169c6b986390ace 0x33fc0ee85330b3e 0x7764c683cb1362) (w 0x2d3213acc1306ed 0x26342708a6d0a3e 0x298c5ee42fd83ba 0x167c22583cb931a))) (q (q (w 0x1c8217ec1dd05fa 0x2b1c1a883e70702 0x11c51043e79462 0x40c7b6871f186a) (w 0x11e04483e7020a 0xf9e1c68edd0d8d 0x35ac21a82ad1561 0xc7e1c981f7063e)) (q (w 0x101604488d30ef1 0x1fcc7cb82470bb9 0x167a123cca10726 0xf9c23082cf168e) (w 0x31ec1d18e010bba 0x144c65081dd048e 0x30cc28f83931572 0xb947b28404848f))))) (q (q (q (q (w 0x26a46b58c7b03ee 0xe4c4ab88b103ba 0x328412388ff0b92 0x45ec42441f785fa) (w 0xdac3f9831f098a 0x91c47f808903ee 0xe4c6508c330b92 0x255c45881dd1352)) (q (w 0x3e5c13a41f785fa 0x11741e542478d96 0x1b2c123859f063f 0x77418f424783ba) (w 0x27f44e18d98863f 0x30a431f88ff0112 0x25a444781c11346 0x1bc437c85690afe))) (q (q (w 0x10f418f86c319fa 0x7744d4898d0796 0xdec2d782fd12ae 0x91c1cc886f0366) (w 0xc7e0fb89311162 0x1f418181eb0845 0x2d3428f84ef1092 0xc7c2cf84c508b6)) (q (w 0xdec1cc886f0366 0x255c0fb8931048e 0x26a44c688b105fa 0x55c67841eb83ba) (w 0x1144076802b0a26 0x2d3428f8a6d119e 0x7ac0ee898d08b6 0x33dc1bd89d683ef)))) (q (q (q (w 0x3d944ab86cb0606 0x112c22e89311092 0x384c0d381e303c2 0x7dc2cf85a70796) (w 0x43040f581dd1352 0x7ae53c867a83bb 0xe645c791531561 0x112428f86c7071a)) (q (w 0x175c330898d03ef 0x3682123c6630bb2 0xf9c3638a1b06c2 0x34455882fd871a) (w 0x198412384ad0c56 0x91e33185d90bae 0x1b1a18fc18b03f9 0xf2e1c683a39e66))) (q (q (w 0xc7a1f3c6a50d8d 0x14428e85210732 0xf9c2838e650f52 0x11b431482b518f6) (w 0x30c01483cb1562 0x198433185d9048e 0xbcc498431f83ba 0xf2e0ee89790166)) (q (w 0x223c37986f10315 0x3a47cd86c3168a 0x11444b4845d01da 0x1ea4265850d0a0e) (w 0x27404788b112ae 0x1e406180290132 0x30e0ee8979131a 0x2e3c55882a901a1))))))) (q (q (q (q (q (q (w 0x1ea455c838d0732 0x101623286ca87cf 0x2ac4068838d05fa 0xac1f3827b009a) (w 0x30c83d82df05c2 0x13618f89a90e1e 0xc7c4d483cb0486 0xbf628689688187)) (q (w 0x2ac40328b8f01a1 0x7f218fc38d0732 0x2f3a1f3c0d100de 0x113c3d48465974e) (w 0x46244d48639095b 0x1f542cc84c509ae 0x7744bc853714a6 0x126c32544e18172))) (q (q (w 0x13443ea88010b32 0x7c06e81068a67 0x16760cb82c3032a 0x148436483a70bb9) (w 0x255c22584490a3e 0x167403d80891092 0x123c29989c113be 0x1f043e2873b0876)) (q (w 0x263408483990a5e 0x24c40dd89431316 0x7744bc88b10166 0x15ba1d3c6af0c8a) (w 0x1486227844b1626 0x16761bb8c130d95 0x194e2b886a50a2d 0x25a444785530a6d)))) (q (q (q (w 0x194c08f815b0292 0x1ea419b859d072e 0x25e415d8d3b16a2 0x2634529844f03ba) (w 0x22c404489570896 0x113c15d91990dcf 0x1914458808912ae 0xa8c5a586488df3)) (q (w 0xdec1be8381043a 0x14cc4fe88f30eda 0x250c4c587991002 0x25e4059893111ba) (w 0x1344571473b83ba 0x1fa43aa879d1782 0x44402187110846 0x6541608103020a))) (q (q (w 0x277c37c81970586 0xe9c437873b1382 0x23744a1898b0d5e 0x22c405989310376) (w 0xe9e86081dd12f2 0x1f1428f906b0875 0x1b2c29786c70bae 0x1be635781090732)) (q (w 0x1b2c36385d71a71 0x14d424885988e77 0x131c5ed44918a9e 0x112422589570112) (w 0x28fc24889690a06 0x108c3cc879f14a6 0x2634247873b06f6 0x25e405989310376))))) (q (q (q (q (w 0x11c2b1477983ba 0x33fc22586e312ae 0x2cc49881bb11ba 0x1de43d781dd12f2) (w 0x12da3e0c9431316 0x18ac03647e98112 0x23dc36f8dca80db 0x1f0422484711796)) (q (w 0x23ac31c82bb0a96 0x113c3d4898d0a06 0x1f82238c9690a1a 0x21242cc807b1a12) (w 0x14343d48b4308e2 0x2cc49881bb12d2 0x77437c886f12f2 0x22c41d389a9131a))) (q (q (w 0x113c86089431316 0x1e84851842288e3 0x25e40dd85990fc2 0x1b0456947c183ba) (w 0x18a4206870b0a3e 0x26c41bb838d1562 0x152c2a98551111e 0x2b5422584710f82)) (q (w 0x1fa44ab844f0c72 0x2cc49882bb154e 0x26a411881dd12f2 0x11c686088b1074e) (w 0x26c434d82971561 0xe0461e86c70e42 0x108c210837b06fa 0x46223e0c8dd1316)))) (q (q (q (w 0x19743328639063a 0x131436086a50c52 0x2c1c2b68b828fe7 0x223c02384d90172) (w 0x262c4c686291c32 0x1e644e088dd1286 0x22c40dd82310f82 0x7744bc80b31262)) (q (w 0x11e4d486c30bae 0x40c08282730e21 0x234e03d8c470582 0x22425c85e50581) (w 0xd5c30a88d309b2 0xa5c3f980471362 0xddc1bd838d1562 0x11c440f85912316))) (q (q (w 0x1e643cd89df154e 0x1ebc3fd87bf0f82 0x1de43b687550eba 0x2cc49881bb11ba) (w 0x8c435789791162 0x26a486086f910de 0x250c0ee82bb074e 0x14ba023c98d1316)) (q (w 0x10ec3d787c50f82 0xe9e35789431316 0xdec1d3848f0e75 0x1c421d3c98d0846) (w 0x10ec3aa87c51ada 0x268c4b4846b0922 0x250c4c58cc10dbe 0x22c40ee897911ba)))))) (q (q (q (q (q (w 0x113c55d87a888d7 0x11c6286863b131a 0x11c41208cff08a1 0x28144b48ab70a8a) (w 0x1c3c2358919231e 0x65c06e86af0c76 0x7744bc81bb032a 0x294c51f846b9162)) (q (w 0xe9c3cc879f1382 0x22c40ee89790376 0xfa1d3c0470486 0x2ac4183888f1906) (w 0x26c41f7836b1232 0x2fac1c98c331542 0x250c4c583a71262 0x22c40ee897911ba))) (q (q (w 0xfe86080470486 0x26521b5c4d70181 0x246444783fb00de 0x1d543d7900d1eda) (w 0x166432586070936 0x25e446e89431316 0x24621d3c30903ba 0x190404e900d20ee)) (q (w 0x132c26889570eaa 0x6541b58849074e 0x27045708731147e 0x1e743cf8105021e) (w 0x2b1c558886f0f32 0xdec1c683990846 0x6ec46e89431316 0x30f2087c1dd12f2)))) (q (q (q (w 0x112c661436b8702 0x25e44d484cb12ae 0x3be432543a783ba 0xdf41c08ae10a66) (w 0x2b1c51887531382 0x32721f7c1bb032e 0x262c1f781111696 0x25e40dd88dd1286)) (q (w 0x26a4860810f03ba 0x22c40238243007e 0x26a4860810f074e 0x22c40238243007e) (w 0x112428f86c8874f 0x12dc4ab844b0bba 0x123c2688533154e 0xe9c29787c50876))) (q (q (w 0x262c4c681bb021e 0x22c40ee89791286 0xfc86086af1352 0x2ac201fc0470486) (w 0xdcc7c683611dbe 0x25e4059824306ee 0xddc11e839303ba 0x7744bc80b30486)) (q (w 0x24c461986450726 0xe9e0168930821f 0x5bc1b9410f821e 0x207c64a86ec82df) (w 0x230c26285990fae 0xc1c15a888f0cc2 0xf440d3816f1562 0x3e8463d84351362))))) (q (q (q (q (w 0xc541d3839317d6 0x90c08789a90c76 0x7744bc89310166 0x43e36f815e8167) (w 0x82c1a38acd2036 0x5be12083731572 0x5ba183c3610d8d 0x2ae4105416f8746)) (q (w 0x5be0b78376862b 0x2cc181807d007d 0xc1c1a343619162 0x15c21d3c00f06e6) (w 0x2b340af8f8d02b6 0xdcc0b7898d074e 0x3c1bb8241047a 0x5be1bb8241062a))) (q (q (w 0x27c218acab51bf1 0x4fc5d3888f098a 0x29d43d4896902be 0x3bc40d2891919c2) (w 0xddc12082cf059a 0xb9405981dd12f2 0xc1c55843a782de 0xddc11e83730616)) (q (w 0x2a147c6430782de 0xb3c1b9800f068e 0x5bc18383770746 0x4642028cb2859f) (w 0x34340c581ff1362 0x39c48c8ac30306 0xb3c1058adf01d6 0x212426b8bf10842)))) (q (q (q (w 0x2ac418482ad055e 0x90418389a90746 0x6ec1bb8373047a 0x5bc17283a71162) (w 0x105c0ee8979131a 0xdb48c740e78166 0x141c50e411981ce 0x18ec18586290cc2)) (q (w 0xb3e22e85dc82df 0x2b0c183ce450e91 0x2a7c5688fe7111e 0x2ac44c684510892) (w 0x21bc0e68397071a 0x2cc0ee89790732 0xe8e07382411232 0x1343e083031091))) (q (q (w 0x1ef40c38a0b0f42 0x39544478bb30a9e 0x132c19584690b56 0xe8c22d844b12ae) (w 0x3b407486c30de2 0x7344a1898b0ef6 0x7744bc839910de 0x268c4d489190166)) (q (w 0x1c3c36889691dc6 0x2ac4120816f059e 0x39c1cb898d071a 0x3b4074818a809b) (w 0x16642a588c3111e 0x21243cf84d7147e 0xb9418482af0846 0x21bc0e6837b009a))))))))) (q (q (q (q (q (q (q (q (w 0x2cc0ee89790732 0x2ac4120816f1352 0x26340738397071a 0x1c1c15b818a809b) (w 0x22c444781cb0a96 0x25a40d2832b08d2 0x3b407489a30996 0x18fc16c89570a1a)) (q (w 0x26a4026870d0c82 0xde4120820b02de 0xe34558898d0232 0xe6443781cd072e) (w 0x2cc0ee897901ce 0xcac4b4404d9232 0x2bf44ab850d1352 0x3a60ee89790c82))) (q (q (w 0x13143618661059d 0x230c38785990de6 0x73477189a301d2 0x103444782b5055a) (w 0x28fc1cb838d1562 0x21bc1e88cb90f3e 0x25e4073837b0732 0xdb410580b303ba)) (q (w 0x39c02689190482 0x1264211404da31e 0x3d6404a884881d3 0x132c07482e50606) (w 0x1ea44d48e4112ae 0xf347d7836d1c3a 0x9e41fe86d30792 0xe34558837b009a)))) (q (q (q (w 0xe6443781cd072e 0x2cc0ee897901ce 0x56c320815e809b 0xff42b886d313d6) (w 0x2ac40078009131a 0x4660738397071a 0xae4252845b09f5 0x21240478065063e)) (q (w 0x132c07482e50606 0x7341bd863b1352 0x7744bc839910de 0x2ac4026827b0166) (w 0x255c0738397071a 0x3e6c292888e81d3 0x23c024918903fe 0x105c0ee897900f2))) (q (q (w 0x39c1cc838d0166 0x1c3a0b7c8b1001e 0x144a074ca3701d2 0x2ac416f830b0ef6) (w 0x1c340738397071a 0x27c0b743a38da2 0x25a41d180a300a2 0x9ec00780e90da2)) (q (w 0xe5c1c68ab1009a 0x70445840e981ce 0xe8c4d180a3013e 0x3c05986cf0da2) (w 0xe5c1c68ab104f6 0x440c458416f81ce 0x21220e0c079013e 0x2dac0fe8361019a))))) (q (q (q (q (w 0x166c2a5855b0a56 0x255c0af84cb1d2a 0x25e443781cd082e 0x190444780b303ba) (w 0x29dc31d89a9171e 0x270451f816f0382 0x32e444787990f3e 0xf44156840d0566)) (q (w 0x3c08c891901d2 0x2ac41bd804d0012 0x21bc0e68397071a 0x7744bc80e70732) (w 0x69401f404d8166 0x47c03080bd0176 0x1cb407a816d02e2 0x166424b8a0b101e))) (q (q (w 0x1d1c40f8a3f0dde 0x149c57b879b0f3e 0xd4c2b08b850a56 0x7344a1898b07d6) (w 0x18605981dd12f2 0x46244d486411b01 0xc7a05dc0b909ae 0x131405d88490612)) (q (w 0x2ac413d81dd12f2 0x2f60738397071a 0x11fc228843f0eb1 0x15444b4814b00ba) (w 0x25e40e6898d0b32 0x1a400480b303ba 0xf413d8061111e 0x21bc14b804d1362)))) (q (q (q (w 0x2ac4357837b0732 0x2f40738397071a 0x24641e88f5880c3 0x108c685841f05ca) (w 0xdec03087e10f42 0x25e41cc886f039a 0x1344d880b303ba 0xe5c1c68ab104f6)) (q (w 0xf44292406181ce 0x7345c2841f111e 0x2cc0ee897910de 0x4142959000817b) (w 0x220c2cd85990206 0x1e643cf89c1147e 0x255c8c488b1017a 0x12404f884903fe))) (q (q (w 0x18404780a300a2 0x250c4c5800f007a 0xe341bd841711ba 0x39c1cc886f039a) (w 0x26c405981dd12f2 0x40c38f4061809a 0x1142958fef017b 0x166c2cc8195032e)) (q (w 0x255c8c488b1096a 0x5c05480a5012a 0x73446e89431316 0x1e405981dd12f2) (w 0x28fc3cc8aa71382 0xc0c4d440e98f3e 0x149c01f846b01eb 0x2cc0ee89790a56)))))) (q (q (q (q (q (w 0x39c1cc886f072e 0x28fc3cc8a531382 0x141c236403f8f3e 0x162c26289a90616) (w 0x2bc320803f13c2 0xe5c1c68ab11162 0x39c1cc886f039a 0x1e405981dd12f2)) (q (w 0x21243d4879f147e 0x255c8c48cf6807f 0x7744bc803f153e 0x1c7a057c799154e) (w 0x166425a8fef008a 0xd5c31d8c688233 0x164426584c71352 0x262c2958119098a))) (q (q (w 0x73435788dd1286 0x25e4073839910de 0x1344d880b303ba 0x165c2a882fc8233) (w 0x6540cb81050232 0x26418489571162 0xe5c1c68ab1013a 0x2cc0ee8979039a)) (q (w 0x1e6455389c100f2 0x1e7c51f879b103e 0x26c407487a901b2 0x39c1cc886f009a) (w 0x2b942cc411980c2 0x4f40a8918902df 0x46401f80af0156 0x1e7c51f80e90f52)))) (q (q (q (w 0x39c1cc886f039a 0x26c405981dd12f2 0x3e0201fc061009a 0x3d442440af867e) (w 0x1ea401380951c46 0x24641e88279015e 0x342c20f82e5111e 0xdec01f8423170a)) (q (w 0x7341cb838d1562 0x25e4073839910de 0x1344d880b303ba 0x4624674403f80c2) (w 0xc2c18484231352 0x3d6472089a305ca 0x2ac41bd82790ff2 0x21bc0e68397071a))) (q (q (w 0x7744bc80e70732 0xfc02689b10166 0xd1c1bc40af8482 0x1ea412080e7071a) (w 0x2bc15682da81d3 0x1ea412080e904f2 0x39c1cb838d1562 0x2cc2030c03f00c2)) (q (w 0x268c40f850d138a 0x18ec31f879b1352 0x25e41e88a771972 0x2ac41bd80b303ba) (w 0xe644378397071a 0xfc02689b101ce 0x271474a40af80c2 0x7744bc89570a1a))))) (q (q (q (q (w 0x25a46a689a281d3 0x212405d901d1666 0x190416f82e50612 0xe5c1c68ab101d2) (w 0x39c1cc886f039a 0x26c405981dd12f2 0x2b8401f8061009a 0x2ee3cf8a3f0f3a)) (q (w 0x2462074c63b1b01 0x108c68582e51eb2 0xdec07489a90176 0x7341cb838d1562) (w 0x25e4073839910de 0x1344d880b303ba 0xbf2057c0af007e 0x47c0d288b1026a))) (q (q (w 0x342c3cc87890766 0x9a413c891907b2 0x26c401f8061015e 0xe34558837b009a) (w 0xe6443781cd072e 0x2cc0ee897901ce 0x1360a68f76807f 0xafa01fc03f2181)) (q (w 0x149c02340618492 0x23fc0ee89790a56 0x641274047807e 0x7c1248da48033) (w 0xb0c16080dd0086 0x1d5c5398197032a 0x460c1c340af86a2 0x1ce438887870206)))) (q (q (q (w 0x23744a1898b0e6e 0x23fc14d8b888177 0x16bc59040e7807e 0x91423d40f59346) (w 0x1e84211837b007e 0x1b7c29041198166 0x3640908969111e 0x1c446b7811f1232)) (q (w 0x1cdc10e8b97201a 0x255c07381190176 0x2bc04280890102 0x108c210837b06a2) (w 0x23744a1898b131a 0x1e8401f88ff0166 0x25e42cd87e114e6 0x24412340d983ba))) (q (q (w 0x43042278d3b0f52 0x2124275863905ca 0x2cc01f88ff05e2 0x112c25081f68243) (w 0x430472784c30cc2 0x13ac31c82e5131a 0xfc47f82f11092 0xbf43d441718166)) (q (w 0x1e404b8091140a 0x25e4090891902e2 0x23fc178884903ba 0x255a0e0c0b3007e) (w 0x2a9c06c81c10fd2 0x166c3f087d50eae 0xfc47f81dd12f2 0x153477d85ec81b3))))))) (q (q (q (q (q (q (w 0x1ff43d784691aea 0x131c264871f0e32 0x1fb43f989da83ef 0xddc0fb803d0522) (w 0x9a41628233003e 0x1b4c81783cd1346 0xf941f189191362 0x250c4c5834907a6)) (q (w 0x19140ee897911ba 0xb9404480d9098a 0x29cc08f80b305ce 0x23fc3ab907901ba) (w 0x12e20fbc3d1007e 0x1d6c7f785971552 0x403438e8123008a 0x1d5c83c80dd0112))) (q (q (w 0xcfc08740458e42 0xeb448c83c7079a 0x5c00f82c504d2 0x7dc6bc8d65008a) (w 0x250c4c5841f07a2 0x364264808911ba 0xb9c17581dd12f2 0x41e4539811f0166)) (q (w 0x255c01f88ff0eae 0x1c740219058802f 0x1e1c8c18387020a 0x250c4c58d790e72) (w 0x23fc17382eb11ba 0x2cc1bd80dd007e 0x1b2c2ec847a808b 0x1141bf89af021f)))) (q (q (q (w 0x1d5c83c801706f6 0x23fc04480b314e6 0x11ea00bc957007e 0x1162ec803f06f6) (w 0x48e5588d150891 0x9c068806f00e2 0xfc4c68ad50046 0x9401480d08047)) (q (w 0xe34558806f08a2 0x5ac447802306ee 0x175c2ec8045083e 0x465a022c2e50166) (w 0x27fc8d382b5079a 0x7de798803f131a 0x198c332870d0462 0x47c1728045048f))) (q (q (w 0x5c3f085972182 0x25e406c9189098a 0x119c25c401783ba 0x19842eb870d0ade) (w 0x116172898d0cca 0x30c15b82b50311 0xb942ec864f1562 0x1c341cb81f68187)) (q (w 0x19fc06186630d8a 0xd2402286070dd6 0x1c8461e888f12d2 0x262c7f78df50aa2) (w 0xb9c17588dd1286 0x152c059803f11fe 0xb940ee89790b2e 0x1c04360847a808b))))) (q (q (q (q (w 0x176401f870d0c9e 0x18a431381228187 0x176406186610247 0x1144d882470bae) (w 0x28fc2cb854b2182 0x1e6c3cf8aa7103e 0x263408f80170f32 0x23fc0449189098a)) (q (w 0x3644ab84c9007e 0x5e17281dd12f2 0x17642eb898d0245 0x1c8461e89d48247) (w 0x48c4d881f79fde 0x23744a1898b0c0e 0x92605981dd12f2 0x51c011814d19e1))) (q (q (w 0x1544022888f12d2 0x198406189b11bea 0xbac2eb85d90492 0x2cc01f88ff05ce) (w 0x7744bc85970a96 0x8c4558402385ca 0x3cc40fb89b10c52 0x430401186650c0e)) (q (w 0x1ee43cc87d50b2e 0x1d3c3a989c1103e 0xbac1738017032a 0x23744a1898b05ca) (w 0x2248c484c50166 0x255c264803f11fe 0x5e0ee897901b2 0x1fc43688c911441)))) (q (q (q (w 0x15343ad896904e2 0x25e439087af0abe 0xd44371854b03ba 0x23fc05984230842) (w 0x262c4a188dd007e 0x21bc84089ae8047 0x9141c083831562 0x15244b440458166)) (q (w 0x1b4c08f846708d2 0xa6c48c8a210bda 0x1fdc022802307aa 0x262c2118421015e) (w 0x22405988dd1286 0x8e2a5803f11fe 0x1ebc2af854d0275 0x10c003871f0e86))) (q (q (w 0xb0450380dd003e 0x277c83c81950586 0x268c01187991382 0x250c4c5861b0c52) (w 0x2240ee897911ba 0x8e303803f11fe 0x37400f80430e3d 0x41e40ca82c30582)) (q (w 0x11604489c113be 0xddc1558f8715a9 0x246412286df009a 0x1084686837b187a) (w 0x25a402287990846 0x14647f78551111e 0x262c4c680231362 0x23fc05988dd1286)))))) (q (q (q (q (q (w 0x255c26384c9007e 0x5c0ee897901b2 0x3d7c01390408047 0xddc1b981e515aa) (w 0x2464122838110de 0x14646868c3d111e 0x25e446e898b131a 0xdec210803f03ba)) (q (w 0x19c2061c0b30846 0x19841b990890672 0x1c1c385870d0da6 0x26c40618fee8277) (w 0x10841bd83d10276 0x250c4c5898d0846 0x152c05981dd12f2 0x1c6450380f48187))) (q (q (w 0x9a4021854d1362 0x157c7f780dd003e 0x65416182c10f5e 0x27044ef804520f2) (w 0x262c01180c30f32 0x462426288dd1286 0x132401f88ff0112 0x25e406c8957098e)) (q (w 0x108a00fc01703ba 0x299c3f087a1015e 0x22400b801f0b2e 0x23744a1898b12ae) (w 0x23fc05981dd12f2 0x35bc4454017807e 0x1cdc10e8193201a 0x21404081190176)))) (q (q (q (w 0xdec1a880af01ce 0x1d5c0e08a670846 0x165c3f087a114e6 0x25e446e89431316) (w 0xfc47f80b303ba 0x466200fc0170c72 0x8e38386d3089e 0xfc01181230d95)) (q (w 0x34344454043a182 0xf4402189b10aa2 0x25e4211842106f6 0x5c31c80b303ba) (w 0x2ee458801f0a96 0x9c480385c5057d 0x23fc5e584e51346 0x266c2d789df007e))) (q (q (w 0x30e31c87631232 0x268c0058a552071 0xf6406186db229e 0x15444b487631232) (w 0x23fc05981dd12f2 0x1e242a58639007e 0xe5c3148ab08187 0xfc0218023071a)) (q (w 0x18a46ca4023a182 0x17647858ab08087 0x39e31c80430cba 0x48c07ac6fb0d85) (w 0x30c4d8802301ce 0x2ec3cc854b2182 0x7c00b80d9098a 0x4848cc401f9162))))) (q (q (q (q (w 0xbc40b88849012e 0x23fc0598017003e 0x465a00bc8b1007e 0xe6443780470242) (w 0x43041188ad506ee 0x7e00b803f089e 0x91a011c3e701a9 0x2dc22880510bae)) (q (w 0x2ac413280230052 0x462c1bb838d0732 0x4304118841703ba 0x23fc178884905ca) (w 0x8e00f80b3007e 0x11c437839908f5 0xfc86082310046 0x2bc3de4017802e))) (q (q (w 0x1e643f484230842 0x23744a1898b17b6 0xfc47f80890166 0x3ff44b440239162) (w 0x25e45ed85030faa 0xfc47f808903ba 0x38647cd888e808f 0xe346498ab112d2)) (q (w 0x263434c86c717ae 0x8c426281dd12f2 0x25c02389b0812f 0x13dc2788cf92182) (w 0x131401182f11092 0x7c4ab8089002e 0x23fc059898d1162 0x1f1c5c24017807e)))) (q (q (q (w 0x74c08f888f0a6e 0x2cc7328bbd034a 0x8e0ee89790aa2 0x233c26084bf0959) (w 0x2124270811f034a 0x25a41bd85510046 0x430428385030e76 0x5c0ee8979131a)) (q (w 0x233a011c443087e 0x144c0ab87630c72 0x430467f919717c6 0x5c01f86e30046) (w 0x39a42b887668047 0x18a41fe87071c26 0x465c1bc86d31ebe 0x263486082312316))) (q (q (w 0x5c01189b1007e 0x3bc405087a8802f 0x2bba011c03f1a76 0x9442d940479a62) (w 0x1860308ff8812f 0x1b9c0ca811f0ca5 0x2f8c01187a91162 0xe341cb898d232e)) (q (w 0xdec4fe87991382 0x4304227844b0b3a 0x26a4059803f11fe 0x2bc2104023802e) (w 0x4292057c7a10846 0x192205dc7a114e6 0x117413a40c38b86 0x39e1cc80d98d96)))))))) (q (q (w 0x17942938a170c2d 0x166c03c8d031162 0xafc4db87e90bee 0x2a9c5708a3f15e2) (w 0x17342e1829713be 0x2ac43cc879d0f3e 0xe5c4fe909b193a 0x250c06c837b071a)) (w 0x266c47f83cb0166 0x25e401189570996 0x4304073886f1352 0x5e0ee803f002e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619790),(1,36271648864107700828045351),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,16241279008),(12,16616688727486171559200523809223426057),(15,8929309612995676880928),(16,32342381650910976294740015),(22,2031809),(25,905311496300560519),(32,20771479611373918284407259527203119136),(33,9335137999663073304749),(34,8377647825138995449960361045000223),(35,240186966941167111731060932625),(38,75566276427603069115891869),(47,2312459644815663563120083462258719),(48,50180425894265383641185104880162127906),(54,72845898136035275971076235),(69,136355549069409),(75,297137347494716231541116469282),(77,932325396946477086),(87,71946493676246668789299004826024402958),(89,16241279040),(90,41875428490876226608705872226968625199),(93,15975173128199684227086),(94,1012654900665982928595003195398),(97,13577312604388663361575),(99,71334740848004539675189385),(100,8855491099955487432747),(113,15532383704339938705427),(114,544757697290793403921059741836),(115,16712073369),(116,1085463729074946190),(120,1139548710609158337),(122,1139547610829095101),(126,117110136316040),(128,7822140148965404983432),(133,711654512695713825),(135,136905372401838),(137,123708548309137),(148,703177750965524787600633831443),(155,2535581004225145997741678519263246),(156,76473745650163271243071657),(175,1089990970416709766),(176,1076465869292830766),(183,871585958248666650676053016608),(187,720662262310920328),(188,121510666289352),(189,864778000343957537),(192,8855446047466539458593),(200,71939720181063231424790694),(204,842264950345031835),(205,716158662683533451),(208,788217906391629969),(212,5111781306086415294320222111416352),(215,58035339139943329654644769),(218,1139547611231764658),(229,240188176272882659873069162527),(232,11946483758),(234,100954161428872561898938382),(236,9224430485583290384531),(237,9298240005718076661856),(238,16242188402),(243,9150593953745940783137),(245,10588723865274370228250),(247,8634058098081557733406),(248,71335294263840300300902575),(250,8043645193034236928064),(253,14698135582),(257,166029410197518),(259,5821333838919515698717910129434638),(260,29922832695026112912244742),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,124804368777350),(268,1139538814132035805),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(280,16712081577),(284,1324083581899038726),(285,1324114368224616454),(289,1425454),(299,111225787599529899735777297),(300,1085498363825430667),(302,2031835),(303,16711631032),(304,176477791019034),(305,16712106153),(307,11584825526706189361181),(309,619045284240948065483298848935),(310,2170465435547780508135207559380998),(311,423402998674928286149736914961),(315,2150183021712667094620374800023562),(321,4868357726708106529163214493966366),(324,129204093018158),(326,837765199746654346),(327,1053944579064430763),(328,1053937981860438154),(329,1053944578930204810),(330,1026944424125661329),(335,711654513233231905),(336,212523165492200682788326650029407069528578917757329434),(350,94902890714776554564698127),(355,828760199850746027),(357,32342160285472444838797343),(359,16108036264),(360,1076457629465960595),(372,1058442681200550027),(374,623997346519066714166891987078),(379,75566829690313692289409158),(381,136355750281306),(384,4169432578453468749838),(386,2271877479334687806636249575604240),(387,240187873082106984141779345434),(390,16644964464),(393,11843291631065303212058),(394,10588940058398791647246),(396,139104530063535),(397,304924906046598412903152962284270470168716),(400,648580475593957425),(402,32342344757422828875407377),(403,76473745663674068514472104),(404,39548103012022795903290971965470392454),(405,279806791223248854758038175773),(406,8855301946026721869968),(410,1378164161628233746),(414,1121529913046163637),(418,133603280773267),(419,1089973376486105234),(422,864778000075071521),(427,517249969341432039186687935647780430217282),(428,128150416794022560659816468),(430,7707909931336695836263705259753531),(431,1008911879848984609),(437,1012672734756945604285812719641),(439,12349341855),(440,7674566194725924208775),(455,16040943662),(456,16308986030),(461,8855419053355559501905),(462,1117015865776390177),(464,4612095886679368613917),(466,7018308004812538888719964559761467),(496,109412398870107956041179215),(505,842269349062525062),(512,5801323809674264364125649811922976),(513,136348435423329),(515,9298276039463905222831),(516,136349777707105),(521,309517351981630540618521722909),(525,96723400743201533250207776),(530,8265123235304366096417),(531,87421711761553),(532,783714306764202118),(534,16241590296),(535,1026944424931344584),(536,9298240006266692165771),(537,7600900817820719300686),(546,29319845682366284873023505),(561,435805674616520401644369838214),(562,1071971074416304267),(566,75264524673627467636146349),(567,12175328519691929477130),(571,9335110971468977643707),(578,9298140900131283918875),(580,130305953980587),(593,1085492869623087264),(597,16980467758),(605,1026944423991804107),(606,8265123232005697019962),(631,1026944424327389329),(634,1126033510123397259),(638,1116978473857425467),(651,136905574187208),(657,309519165923766780676683456544),(658,465519862336850895076083253388),(665,15200626076826045120544),(669,3579082731498519478304),(672,34155954789203220348674062),(675,16644915306),(689,2515266406971510306941989988876316),(691,1026944424931451080),(694,1139536064883155144),(695,75566276427611317466275994),(696,9335079424827686338699),(697,623997346519066714172261376202),(705,10588940040805330313248),(706,125358554316935),(707,8892168412026620747834),(708,1135030266232520860),(710,5111763976136230234895521380958364),(711,309512515282083774287235506190),(713,626471110534501574781065986187),(714,98967590600806),(726,1917155),(727,1982691),(728,1715904447336759322),(730,102815008792729),(732,229),(733,132507124932816),(744,8781708649257690849419),(745,1071953479747092526),(746,13282196222757367775272),(749,16241918016),(750,131957033337000),(751,623996742093050394451981467816),(752,1117024664621293736),(760,16040960227),(763,111225344855148633803726895),(770,619041959399944847105205551238),(774,8781442906083953877007),(775,4237577169922119083631047376055497164277121058),(776,123708548259985),(779,307042076882487431396084695084),(780,96217938993297),(784,1071971074416402571),(786,3394610770117956812831),(790,1085463728873414795),(791,1135039063399415980),(792,1080994218401956012),(793,1135037413930541228),(794,67705712670180088998838368),(803,1860037229746282525),(808,5071201635227226074951005039313034),(810,16912449657),(815,1094503914685292717),(826,4178636939802822754353812964065327),(829,15790705694060463783962),(832,9298249016208954138736),(835,1058466873409659027),(836,623996742093050394454129205448),(837,19940793260981850140194676532354359330),(838,8265069192108837552161),(840,9187573055373505634504),(841,842269348257308807),(842,136351992594586),(847,9335156008563756302517),(848,14027440262),(849,9298140883638609731611),(850,138554908754100),(851,76171551124784806201032882),(856,125358554357964),(858,10588994101595125276703),(860,911220587444230069240163860512),(862,1020099166546597742856454406176),(863,1139543212648112304),(882,1558296054712459295),(891,864777996719628321),(894,37782879876059936313434141),(904,14351864145614343323654),(905,37783101309053563100954672),(906,14499438098204019736582),(907,297135835857880420980431011864),(909,9335079442422825607322),(910,14942159955973048975366),(911,15089733908562725388294),(912,15089887040847405711394),(913,16913465468),(914,3023169),(915,8855491084563197567006),(916,3547451),(917,37783101309053563839307836),(919,87421510361227),(921,3514641),(922,3547409),(925,1121528813668892856),(926,1765424249612419078),(928,1071953479478657070),(931,3416349),(932,1558298803491528733),(933,75566756128543769313755309),(934,3023135),(938,14315123807345938333762),(939,3547423),(942,14499591248083033849922),(943,3186983),(944,1058459725644046478),(945,15973703867),(946,1085496717980950733),(949,3350823),(951,2974049),(952,6146189136449948229232385472061454),(954,3481903),(957,139104932987093),(958,34458075442046894512341010),(960,58034269170230913495998497),(961,4427745561524495081490),(962,3350845),(964,3383611),(965,309519165923712734181814820878),(966,102816015270022),(968,2170378777931900061016850704842769),(969,136350045986846),(970,80273610948675),(971,80273610948709),(976,3547457),(977,711649014735487006),(978,75264524673636264870224048),(979,80273610948710),(980,1089951383434608754),(981,1080944184179867760),(982,702641815480746012),(983,15052993570294320398402),(984,15772377263),(986,15790705693508896006170),(988,3481935),(989,3514703),(993,136348703965304),(995,2842945),(996,27808651491857247890653213),(998,3514715),(1000,1026944424797143240),(1001,1116972981198831736),(1004,9335110971467836547242),(1005,8855364983771751915550),(1006,3023201),(1007,1053922586415644778),(1009,12765709902292852367391),(1010,864776900026572833),(1011,3383655),(1012,1504246261308842015),(1014,76473782579687914745594029),(1015,34156139382775536758947882),(1023,16040878255),(1026,1139543212648267957),(1027,16645005491),(1030,104580717454789901032095770),(1031,297140974714950986839901093940),(1032,27808651491859996669722653),(1033,5071166967464188801415526418202780),(1034,58035339135439730027274273),(1035,1085491219147604103),(1036,557139818393957665187208216715),(1037,1085481873298382987),(1039,3416445),(1040,1562766664964194318),(1042,1008911880251736097),(1044,3383659),(1046,36574175444396339576037408),(1048,229254349152282),(1049,139104530342095),(1066,684627416971264024),(1083,37783396411922195417620512),(1084,72845455256518530608226440),(1099,8634008573885262413959),(1100,125359158288584),(1115,1085498366912733360),(1117,837749804301860922),(1119,864771402066083904),(1120,11585118278274758623261),(1123,981864992377716826),(1125,1008886590141939808),(1126,16980533486),(1127,113263120736410),(1131,1418702609883955260),(1132,13023694083004031041562),(1133,11678310537),(1135,1008889889078911009),(1137,11946549383),(1139,1135006073687965820),(1140,10403004550),(1141,1085492868750647503),(1143,19647258394225192691089440),(1144,34155991763778153507848224),(1145,11806425149670160719904),(1146,623997044324487280414646984908),(1148,1094500068877803665),(1149,157786093346842),(1150,3394610769566388969486),(1153,8892312527214696603738),(1160,14020088509750529499165),(1200,104580127104908852632076347),(1218,2292152473388468851146452040417306),(1242,31738103154494604124217358),(1243,1504264404458922058),(1244,66496823744058005491163275),(1245,1071970524325290126),(1246,837765198001520755),(1247,11142049619144025038865),(1248,3383583),(1249,2629919),(1251,626472622208528154501192302766),(1252,8892393620597372199057),(1253,1292568831210160160),(1255,10551947470165694996502),(1256,74962367019223544285446278),(1257,6420237140058287759494),(1260,1292568830941724704),(1262,8264979067335235330075),(1263,3383599),(1265,981886980193509403),(1266,1058460275534078091),(1267,1080943082252017745),(1268,8855148803293056737310),(1270,626472622171621151705325478088),(1271,133603213557894),(1273,1458233),(1274,3481963),(1275,1026937277300465809),(1276,2515288693821595256373964144181282),(1277,1080977169931051089),(1278,11806425149669892284448),(1279,1067478468093370536),(1280,225322920576877649162462814222),(1281,10551947470165694996494),(1282,86441775180659589822799886),(1283,11142315338119512449038),(1284,1008911880251637793),(1285,123314123386405014953541657),(1286,123706803478673),(1287,14630723674),(1288,16644907176),(1289,132503030833198),(1290,133600864059416),(1294,1085492868750647430),(1297,7637740263871517638790),(1298,309514328670813196232205615135),(1299,8080520683829738029195),(1300,9224214307853374275723),(1301,619041052373507220360624717962),(1302,76473782548160517928403146),(1305,3121505),(1306,132506252337312),(1307,16778911919),(1308,34156139261164601313984526),(1310,5071191731404422082588666576322699),(1311,3514721),(1312,2892097),(1313,1445708812874547232),(1314,29319845686888028321480733),(1316,132506252288160),(1317,24181431311148993462222862),(1318,132502896591017),(1319,1292586425543950368),(1320,3121473),(1321,3383643),(1323,2842939),(1324,3416379),(1325,2580767),(1327,1134987379708313724),(1329,1139536065151606984),(1330,10671472673),(1331,29319845722916825407553568),(1332,34154552733070276633559054),(1334,1026944424327389391),(1335,1085496716705276043),(1336,76473450479738993235148974),(1337,3547439),(1338,120407194820742),(1339,1071960626908471438),(1340,3514655),(1341,139104933011640),(1342,810742502202245148),(1344,932347937941610635),(1345,139105000005820),(1346,16980492475),(1347,264943047090355745753244368913),(1349,1126033512875180210),(1350,9224466514379235483782),(1352,120409073901710),(1353,1094500068877803727),(1354,9799024774),(1355,626468388938715869480406302854),(1356,96217939001483),(1357,102816082550923),(1359,113811198828698),(1361,1139547611231699122),(1362,19647258394225192422604814),(1363,3383631),(1364,2892111),(1365,194069171658766),(1366,3416411),(1368,1089970077414260850),(1369,139104933011688),(1371,139104395944111),(1372,1507475),(1374,1026919683100868776),(1375,1134992872366907451),(1376,837755299443515453),(1377,8929061886975671803965),(1380,1067478470241165512),(1381,8781492448984833335435),(1382,932347939015483531),(1383,23878056036510077672480790),(1386,95668787273862),(1388,837756402579324955),(1389,9335151509363249029277),(1390,16711983288),(1391,12550865043),(1392,3481969),(1394,1135030266030686301),(1396,1135039063399211180),(1397,1080987070167130256),(1399,11806208971939372072977),(1400,19647110820272602746191886),(1401,6494024117452704669832),(1402,87421711761561),(1403,37783211921949166198521888),(1405,5132063721132225743661129644015788),(1407,1135037413930401964),(1408,1126002723596443802),(1409,19647258443769736931311642),(1410,11806208973589243494429),(1412,11142315338119445266446),(1413,19647258394225192691040270),(1414,1053944579265749130),(1415,132506252443855),(1416,29319845682389375690997777),(1418,10671570977),(1419,9150422825756194070571),(1421,9224444022773874122891),(1422,16779190318),(1424,1139543212648317098),(1425,932341341543014539),(1426,309517351981630540618521763869),(1427,3416427),(1429,1026944424864284879),(1430,1080959577744744497),(1431,1080969473349263407),(1432,14020088508102268911676),(1433,13577366650333239574576),(1434,125358554341580),(1435,7084252354570109820987),(1436,936862535503962271),(1437,74962293218737005824442568),(1438,981886983818403978),(1439,1116998273120706712),(1440,7084387452663326171179),(1441,1085487920612253835),(1447,614076294750996169974489481358),(1448,11946803334),(1450,125358218772627),(1451,117108727029896),(1452,1085492869623087313),(1453,1135044011537268948),(1454,720663361889640587),(1455,16308986022),(1456,9224362949179656495238),(1457,11946737721),(1458,1094503914617913483),(1459,133603213525146),(1460,8818412964777934823578),(1461,1126020867819823238),(1462,139103322202320),(1465,1013397337668722827),(1466,134156727894203),(1467,1135044011537080521),(1468,8154384215269987958920),(1469,309517351501898090115840081937),(1470,12349513875),(1471,104576031414278396255133725),(1472,18136064199188913963876366),(1474,11806479192865420607517),(1475,1126033512673747122),(1477,13356005721448725102666),(1478,1139531114798727325),(1479,12416385161),(1480,1094475875259506845),(1481,623994626362167588914137374928),(1482,1126034609567867050),(1483,29319698112917294823981078),(1484,29319698112917294823981070),(1485,34156139261156903793066016),(1487,16309403835),(1489,76473524262212790373720271),(1490,12765709902292852490266),(1491,1071971074416271499),(1492,3579082731499056005146),(1493,76473782534648069174714573),(1494,15638052998),(1495,13577312604388663763017),(1497,3579064711052628934688),(1498,34156139369260889183739936),(1499,16980582581),(1500,1139547610829095133),(1501,8892402614602286325936),(1502,87971601727633),(1503,97318457368710),(1504,1621361843598065703),(1505,2974031),(1506,11342651527),(1507,16309403883),(1508,16309379279),(1510,15101296721),(1511,113810125045899),(1513,309517654397557380915957006361),(1514,13577312604388730609711),(1515,1121530463809020113),(1518,76171514204273411884818632),(1520,8781708645408662216839),(1521,1425555),(1522,24181431311140196295327758),(1523,1126033510123397274),(1524,75566497644411818020651146),(1525,139104932995265),(1526,1507463),(1529,133605965267144),(1530,1562802403186180128),(1531,3579082731498519134234),(1533,15906644173),(1534,11879653542),(1536,1126036812349587637),(1537,37783101309046414865981457),(1538,1121528814407164113),(1539,1139547611231781084),(1541,94904624852840169098043423),(1542,16711467161),(1544,1126028562253856915),(1545,131957033336999),(1546,702645114417717281),(1549,87971601817745),(1550,16309428459),(1551,7600923328665922953231),(1553,8892402629995650195627),(1554,16779190507),(1555,3579064711052628590606),(1556,619041959436878880848242917580),(1558,15101173963),(1559,2951834853758357159953),(1560,10551893412126692425745),(1563,1135039612953682121),(1564,157786026098714),(1565,76473782561672416254984396),(1566,123617277192009961460531234),(1567,4612172457219889520669),(1569,104576695564619044209549341),(1570,1292595222710714416),(1572,24181431311140196295327761),(1573,981886983818403975),(1574,34155069322960886986653713),(1575,16308961427),(1576,15101198369),(1577,2312442302471295236162314572079122),(1578,87971601817739),(1581,1878069771875614780),(1583,309514329630174497402702397472),(1585,16779190479),(1586,235851418918938),(1587,9298086822845727629327),(1590,11843372707404541820988),(1591,563013731203112989),(1592,414381198799355918),(1593,19647258430245742634549270),(1594,4169450606598088679498),(1595,309514329630138468605683433504),(1598,76171182131347190535807180),(1599,16980467919),(1600,76473745668184817652080828),(1602,277331515939597768003812868140),(1603,87971601719431),(1604,123705729687694),(1605,16644784218),(1607,5132068675008003069529822743593160),(1609,76473745632148873740386504),(1611,14020646961052125724729),(1612,1558296054712459293),(1613,8855279415932480438384),(1614,34155991687204313848217632),(1615,14020088509201847386163),(1620,9187564045973885362352),(1621,1026944423521681565),(1622,75566645439072129009819853),(1623,1121528263443390664),(1624,1558304301117038671),(1625,1139536064882999453),(1626,13577348635934797013040),(1627,309517654212968340240143351840),(1629,14020088509751939129436),(1630,190225914232923),(1631,227055325896730),(1632,15973834939),(1634,9224430485583491711115),(1639,1058466873409495179),(1640,116560313385109),(1641,113810125045895),(1644,1135043461982617789),(1645,29319845686869884500394006),(1647,1058449279075721355),(1651,133603213639846),(1655,5132068672590077647826769537515724),(1656,133053390569618),(1658,1441253589946597408),(1659,1504289697051574351),(1660,1085492868750647441),(1661,9150512881256066572303),(1662,9298280542513307353309),(1663,1135044011537342665),(1664,75566645434563580439142602),(1666,9335178535360469106861),(1669,11806479192865622130720),(1670,11806479192865622065184),(1671,1139539913106481325),(1672,12550717587),(1673,16712097973),(1675,623994324130717185555184304282),(1676,9335178530961013186717),(1677,139104932921557),(1678,92919471218833),(1680,264946674421302480245042307086),(1681,76171514204273411884744904),(1682,136903493353653),(1683,56221876695604885525307527),(1684,16980517099),(1685,34155991763780352531103776),(1686,1445681871819456526),(1687,1126031863943119022),(1689,9335178535360200933549),(1694,16308986040),(1695,237499880955918),(1696,1445699466152894481),(1697,2810220604971443568826262607629116493948780570),(1698,932325396946477102),(1699,9187564044322335940742),(1700,9335174032309725266120),(1701,309512818472836928721450778650),(1703,123705729720474),(1704,123615100291544634567647238),(1705,1139544862318485724),(1708,123616834470152191827386402),(1710,34458075464564892649193490),(1711,11806479192865420779552),(1712,114859759342597481028821024),(1713,1071971074416164939),(1714,117269494144196338226946082),(1715,37781330205425513064038426),(1716,16175161531),(1719,122407096840658888262115334),(1720,1026944424931295389),(1721,1026944424058880157),(1723,11806208973589042167833),(1725,8855148809893817745441),(1726,1085463728873414798),(1727,309514329630133965006056054801),(1729,71939720181062681064751242),(1730,1126020867820175507),(1731,1085496716772638891),(1732,194069977063498),(1734,2040037),(1736,10738720903),(1737,1126003273486385299),(1739,94905289007702009469853725),(1741,932341339932188702),(1742,1589821252104052765),(1743,19647258443765338347929626),(1744,16711565465),(1745,71939720181062681064857742),(1747,309519165923712737481087778833),(1748,8781438389294415822982),(1751,32340979549718945017839630),(1752,11806208973588706598929),(1753,1135039063399309484),(1754,1089973376083181702),(1755,2089335797133173826439968242941962),(1759,594283158208386356740013293710),(1760,3394610769566388969494),(1761,8781587041621451587723),(1763,16175194339),(1765,1089973376083181711),(1767,16175161563),(1769,96718677547955175890878481),(1772,8412728729037641613469),(1773,9335178522163913654445),(1774,584376614251204040031361687691),(1775,136904030462136),(1776,1139547611231699131),(1779,9224444022773874532522),(1780,711647911263723535),(1781,927828394320977935),(1782,34458075464564892649193495),(1783,8264843975289668640829),(1784,1013423729169260689),(1788,12322934001327489499150),(1789,7600923336362504347663),(1790,4612208486016304275485),(1791,9224457533571481575594),(1793,837768498281513018),(1794,986391134678106271),(1795,96218006151303),(1797,102816686661770),(1798,71939498793112749145948328),(1799,9224218816400468467851),(1800,1058449279075877039),(1801,16242155675),(1802,810742502202261534),(1803,309519165923762285324668370958),(1804,9335151509361906786461),(1805,864790096045736000),(1807,11946811527),(1808,7084337941660231131200),(1809,1085464278964977830),(1810,73148867537270222405910672),(1811,7084391984856363483200),(1812,8781704123665549222057),(1813,87421443252359),(1814,932346289680801930),(1815,71937949244090909535092874),(1816,1139547061341249709),(1817,990912328102273178),(1818,15772115119),(1819,833262149740863630),(1820,9298172442926029996188),(1821,8264857502583775559738),(1822,136905372475579),(1825,1080994218401956011),(1826,12802333154119516422170),(1827,8634085138376321482785),(1830,1139547611231649980),(1831,1121528812259319953),(1833,5111786262684194531511312586350762),(1834,1504261105521393743),(1835,12322906976431257542670),(1836,87971601817747),(1837,102815075917971),(1839,96217939001479),(1841,1860037229746282527),(1842,87420973490319),(1844,10671571079),(1845,12550783123),(1846,981870487519322139),(1847,9298172442926768193692),(1848,1139547611231781052),(1849,2957607),(1850,8781492448434473623694),(1851,76473561182725831608721580),(1858,6494042137350181625991),(1859,8892141388779454971934),(1860,76473782525637020488368316),(1861,1085496714558021774),(1862,1071986469458493610),(1863,76171514204273408931692711),(1866,12987016787981905813536),(1868,13577348635934797389872),(1870,905311496300560529),(1871,1139516821147680944),(1872,10604142622),(1873,1418684466263973917),(1875,1085492869623152852),(1876,16241639454),(1877,139104932765865),(1879,12765628834750780792858),(1880,9187564047073665196177),(1881,1089990970819854536),(1882,9335178535359059763357),(1883,9298140884736309698590),(1885,8043694749126906568850),(1886,1089973376150290567),(1887,1085495067505451184),(1889,37783211921949165929889821),(1892,5829855740962542395422),(1893,102816350814342),(1897,16443195571),(1898,1080981022584717456),(1899,9298212923638247186507),(1901,16711688378),(1905,16980467887),(1911,842260551895695494),(1912,102815008669830),(1913,123709756276893),(1915,12987016787981637378080),(1920,71939831077705953421156518),(1924,981899631557959818),(1926,16309379247),(1927,27808651491857247890653210),(1928,132507124932784),(1929,309519165923789313519502458912),(1930,7084252339176946802713),(1931,8781442908837834277003),(1933,87421711687819),(1934,101165808476307),(1936,788217906391654539),(1937,16309403867),(1938,1080987619922919568),(1939,76473450479738993033724076),(1942,101166815002762),(1943,8265069165717538734161),(1946,9298276039463032807609),(1948,4827778040735130712100415426609286),(1949,299613830707999702000601530415),(1953,1558304301049831450),(1954,13355924648408021327914),(1955,9298023757610624966720),(1956,139104395681967),(1958,10551749296938616569873),(1959,62871780364736984255660168),(1960,133603280773290),(1961,76473708765686720051503284),(1962,9335178533709792370861),(1963,1026944420635943057),(1965,702630268192399451),(1966,124806650757288),(1967,1026923531391565992),(1968,1026919682631073959),(1969,8412526040113757872262),(1971,9150566931049000927325),(1972,619036820284448719183235235996),(1975,309519165923789306371401580573),(1976,1012654900665982928595003260938),(1978,990912328102273181),(1980,842272647530389643),(1981,9224462037722743783594),(1983,101167016517767),(1987,8412557571908487667847),(1989,1139544861982556347),(1990,76171514204273408931684519),(1991,76473782579687911188750491),(1992,42041866010943438212262158025358778540),(1993,139104932765880),(1994,12349202567),(1997,3579078221848289452046),(1998,623997346519066714172261015722),(1999,12322861933837510909966),(2002,1139513522210095258),(2003,810742502202212376),(2004,1139544860909068476),(2005,1053941280395296874),(2006,34155512067351497626869777),(2007,9224218816400804126867),(2008,1026919682631098536),(2009,16644177936),(2010,927840490828922958),(2012,80273610948723),(2013,14630674522),(2014,16242131034),(2015,86441553675605619815735313),(2016,86446239585456102966550542),(2017,1139516821147680940),(2018,101164868780166),(2020,136905372401833),(2021,8265123242997524987979),(2022,12483190842),(2023,15704416362),(2024,16242262122),(2025,981870484633411611),(2027,1135043461848514747),(2028,16175194158),(2032,1008905284121591904),(2034,136354475171936),(2035,711654509138894875),(2039,123315045737123898500644930),(2041,111234162421339913628229664),(2043,12766061180315008196639),(2047,8781582520977380950155),(2049,1071970522580246663),(2052,8781636581767242694795),(2054,117570471193471488694116358),(2055,8892402629996791070865),(2057,123708950970513),(2058,1026944420837302417),(2061,16779190447),(2062,106390084321065885076029457),(2064,1067478470845169864),(2065,14020088509750865256508),(2067,76473745672688417816322255),(2068,122406174417886809864421391),(2069,9335178534809304211644),(2070,1085497268340654256),(2071,1139543212648169648),(2072,1085491220019667089),(2073,1139536065151434912),(2074,15385147560759608696863),(2076,11585037196439035723823),(2079,6368958896100940945220405467365416),(2083,455589439917763151975300726815),(2086,12349489191),(2087,139104530219189),(2088,13577348638134156230704),(2089,86441553765684210439553055),(2090,12349464745),(2093,11142306355109513519118),(2094,123709823328401),(2096,9298276025712023183453),(2097,623997344747949569275357003930),(2098,19647258389718843613388814),(2100,66497856824778177679360139),(2106,8781438404139701903502),(2107,8781492448434943303822),(2108,10551893420373096783894),(2109,1071952929924194446),(2110,139103590383803),(2111,136905573703833),(2114,626473226634485914227076202653),(2115,9335061411529963667552),(2116,8892357563211104788625),(2117,23878683284360327426474001),(2119,279807093454708262015361998880),(2120,32342123337914710390685710),(2122,104576695564622343550132250),(2123,9298140877039728304144),(2125,279803768724178326555694850080),(2131,1059696320886729280101571313679),(2132,1914091971288039472),(2134,5801308950768048777592174132060182),(2136,8080601748622762098766),(2137,72845418363038630533013646),(2138,8707655931444491026493),(2140,264946673867810079443064709137),(2142,9150639005139001606187),(2144,2031858),(2145,136355683876942),(2146,1139544312159625389),(2147,37783396411922195417628704),(2149,16308936857),(2151,62870046285209169762017416),(2152,15033376864),(2153,16644833376),(2156,136905506594969),(2158,8855491110951476633678),(2160,16644292638),(2161,1080962878159519856),(2163,9298212975316300472413),(2164,41875144472763757057525538908229812372),(2166,16644571200),(2170,12359881541468409315402),(2173,1026919682966642856),(2174,1049464069583937707),(2177,10551803340134145040398),(2189,1121523863047831731),(2192,7600896314764337471503),(2198,8855301930079440609313),(2199,864774697848676383),(2200,711652310518341665),(2203,981883686357368922),(2206,133054732230734),(2207,16242032718),(2211,12885844032),(2213,810742502202146832),(2224,9298240005716868702286),(2226,16644685902),(2228,264946977058585738679398121486),(2231,614090198246593551793849942136),(2233,202865264680974),(2234,16644522042),(2238,12349407279),(2239,11946475567),(2242,136349106462736),(2245,11678318759),(2246,1360019),(2247,16241868966),(2248,16912449651),(2250,9298212957725321977899),(2251,16241868974),(2252,133053390635142),(2254,16107069552),(2255,16242311280),(2256,16644243480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bd409e8e2b0f51 0x21bc44788490336 0x7340e381cf1162 0x25e405980170376) (w 0x27c074401783ba 0x54c36e8cc48047 0x2ce04890ce807f 0x1c8206cc00f1e2d)) (q (w 0x132c61341198532 0x48e17a89be8243 0x38ca09dcf691ef5 0x154429a414782ae) (w 0x66e4718b5082e3 0x6920e0c1b110b5 0x6641bb41dd9cea 0x7de3b783e08333))) (q (q (w 0x121a123c07d108d 0x3479c4249893e 0x946745824f8022 0x10bc7538c050b3d) (w 0x96c75f42658c72 0x1e46d742758bb2 0x1884051805c8537 0x2a7a15bc47f174e)) (q (w 0xa741d942fd823e 0x44c819429d8546 0x2924819411383c2 0xce62eb8662863f) (w 0x34621a9cbb90cc9 0x1a6475843618c52 0x18a41b08e190e1a 0x4d461c8a02870f)))) (q (q (q (w 0x167c26284b48747 0x45a43a9854b0f72 0x6921d3c469032a 0x2c0588b5101d6) (w 0x1ab42ca40eb801e 0x1a6c1e5cab1075b 0x1b2c361862904ea 0x9d631c8ab30cba)) (q (w 0x2a8c1f0c6ad1561 0xf8e7ae8abd0b2a 0x176431c85bb0c52 0x16ec1f143e784ea) (w 0xf8e31c82750bb2 0x2e9c1e6834706e9 0x112423a84af0de2 0xfbe73886990d82))) (q (q (w 0x210c56c89c11e99 0x108c35687991156 0xdec1cc829f003e 0xfbc3638e191f16) (w 0x2efc157831d05ca 0xa94738830b0486 0x10c11084650cc2 0x9d42eb83e707c6)) (q (w 0x39c42ed86390b76 0x18e41f383e30086 0x19841f1830b17c6 0x7e227863907ce) (w 0x7a021c56d1f51 0x296c1d9401f976e 0xa7e050900884eb 0xff42cc8d9d1209))))) (q (q (q (q (w 0x386c491887d124a 0x1ab44bc42af9412 0x2214323890c87c7 0x28fc2cc908712ba) (w 0xabc20f87990f3e 0x25ca157c3d11412 0x28fc2cc83e387c6 0x107c2ed43e78f3e)) (q (w 0x363464982ae87df 0x139c26e84e3098a 0x3d2157c01f09d6 0x290c20f40f58cae) (w 0xabc2068e1b1fc2 0x282407a83d1098a 0xabe00f84e709d6 0x204a202c40d0795))) (q (q (w 0x1b4c1728f111926 0x18e470d840f0842 0x139c50484dd09c6 0x23aa21ac3d109d6) (w 0x10d4116843b9f26 0x16643f087a1080a 0x13ac50480f5098a 0x10ea07aca7b09ce)) (q (w 0xabc1bd80f512e2 0x221207ac01f09ce 0xabe492890d160a 0x176c56186ad1581) (w 0x1b1c1f3837b07de 0x3a2473886990da6 0x1314116862911d6 0x13ac2738a0909c6)))) (q (q (q (w 0x2af47d883c887cf 0x106a1f7c6d320fa 0xfbc70183e107ae 0x29f42cc87e10f42) (w 0xf9c70d85951fc2 0x13ac2738a09098a 0x32cc34c8c8087c3 0xf846c684e311d6)) (q (w 0x23aa07ac01f01ea 0x7c07a82291d56 0x16fc81340f5976e 0x113c0748b508453) (w 0x3f041d88079065e 0xf867e989c10f12 0xabe157841f03e9 0xf8615383d107c1))) (q (q (w 0x21d445285531145 0x12f4157879907c2 0x301c36983cb081a 0x8c45eb8c930e02) (w 0x139c50484dd09c6 0xd8c1bd83d109d6 0x152c1148c810d8e 0x3d600f80f51b1a)) (q (w 0x68a157c61b1d11 0x2ac7068e190402 0xf860158d468797 0x2a521f3c00b19e1) (w 0x3c6da43ef8a0e 0x1b0c1f083e707de 0x13ac31c88eb0796 0x1b3436984e309ce)))))) (q (q (q (q (q (w 0x196c5eb82311b1a 0x1b1c1cc838d0d86 0x7c07a822918c6 0x17ec24e8c28803f) (w 0x1c042eb856c8453 0x1b3489e43cb8d86 0xf2c0bc43e192a2 0x1b0c2eb83e10e02)) (q (w 0x2edc7da8629129e 0x1a3c89f43cb8462 0x192a1e5c01f0796 0x9f483a43e18606) (w 0x13ac31c866087cf 0x101636c8be687df 0x165a20dca491955 0xdec84d44358aa2))) (q (q (w 0x27f40448d2c8877 0x154474a446b85e6 0x11ee26b859888e3 0x121e82e861114c5) (w 0x95a248c5530a71 0x7a420d42578606 0xfec1fb8e0c8837 0x12762b385a28933)) (q (w 0x159a248c12b0921 0x142c5ad44ad89e6 0x10bc2cf44bd88ba 0x13860d68b0489b3) (w 0x2b7a271cf51233d 0xa1473b87ab06ce 0x138c14382791f62 0x1396120823d1312)))) (q (q (q (w 0x13941fc83fd21c5 0xd8c1b943f9847a 0x8f44c48f5f21c6 0x259c285919e89cb) (w 0x18fc4aa89a11886 0x65403c8a770c82 0x2e143cc89c114a6 0x22bc0d6837306f6)) (q (w 0x90408f83b91936 0xfc449783f9135a 0xfc627283fb111a 0xa9c1f88b67233d) (w 0x10148cf43f189ca 0x5243d544e587e2 0x9e427144f3828a 0x15c27144fb87e2))) (q (q (w 0x26ac3408ec289c7 0xe346bd892f068a 0x26b41bd838b0712 0x259c2ab8373111a) (w 0x438c27187ab02b2 0x8f44c484fb1ebe 0x326c1f883f9135a 0x90427284f3111a)) (q (w 0xd145af919e868b 0xe2c1ca90e2868b 0x24cc0d688908713 0x259c09a891687e3) (w 0x138e897892487f3 0x122a272c2f3057d 0x24fa279c6d10d9e 0x13ee21b84390bd2))))) (q (q (q (q (w 0x356228cc6ad002d 0x1c942fb452187a6 0x135c62281948a5f 0x11f451e453980f6) (w 0x14be29788f28a8b 0x16922adc1e51d39 0xf322afc57f03d2 0x60a2c5c3ff0282)) (q (w 0xa2c7074591828a 0x169604484b88b3b 0x16ae18189cb1861 0x388c2d9c30b1579) (w 0x138a2fbc337149a 0xd3443188a50366 0x10845289022869b 0x17ee1798b3289c7))) (q (q (w 0x376a30ac77b14d9 0x191e2bd86d307fa 0x34ba327c51f0a25 0xa2c09d46538576) (w 0x19c613f82b88277 0x168a340c64f0d8d 0x3adc45246c5834e 0x1b9e6f789248d93)) (q (w 0x1bce4fd8f2f12ed 0x1be60ad814915c9 0x118a37dcb1b1a2d 0x2f92032c00900ca) (w 0x2df4111446388d2 0xc962a883248e33 0x25f44a58b251109 0x2b94486895d12ea)))) (q (q (q (w 0x1cb60f08bbc8e4b 0x81e09a82070329 0x12da398c3090485 0x115c04b4737899e) (w 0x9545808fb08e73 0x3640658ba68e87 0x3b6c01640cb8c82 0x383411e81908eb3)) (q (w 0x1d6e1c983768323 0x1a023b3c55111f9 0xb43b1839315be 0xe4c7c6476d8eb2) (w 0x2da470987068edf 0xfd47e18e9f0562 0x1db438683930ede 0xdcc3ac802d0eb6))) (q (q (w 0x9aa1fac02d0726 0x1d6c1fa86d90682 0x9ae3ac802d0726 0xb41358e3d0eb1) (w 0x9ae0158b5e805b 0x2a2a1c9c02716bd 0x2d9c15387431eba 0xd8c12a83410db2)) (q (w 0xd041b98379080a 0x2e7c3ff918a87eb 0xd041bc837304aa 0x256c6fe88a08eb3) (w 0x22041fe81531292 0x82c7b184332162 0x90432081611ea2 0xd9c1c882bb05aa))))))) (q (q (q (q (q (q (w 0x1d6433e867f0b7e 0xde41b983f504aa 0x143c1a086d9005a 0x18ec3314161973e) (w 0x10fc34c804284ab 0x9562ec82548087 0xdda1b3c1571cbd 0x10ce11f8391872e)) (q (w 0x212a2dfc5bd13fd 0x1dc416245d980fa 0x1d6617980c88d33 0x21f444e81ab106d) (w 0x18ec12c41ab8216 0x174631f85d084b3 0xf2a27ac6d909e9 0x1b4c2c543cb97d6))) (q (q (w 0x167636e859c8b17 0x762220c4410f49 0x4f421341d98dba 0x8e13d8022884f) (w 0x2a32021c4470085 0x1b6417b475b8012 0x104e2ab841285ef 0x1d2a3b6c43f195d)) (q (w 0x190415b474b8c6e 0x13636f804c856f 0x22a0f9c1f32025 0x894032476f8c76) (w 0x1dc62dd8b9280cb 0x33f22ddc5bb1675 0x2a0c74447799b1a 0x1e960c790ac8f0f)))) (q (q (q (w 0x10a2348c43f0d21 0x6e422244298016 0x11163678cee8373 0x3042102c20504ed) (w 0x18f42a242778dbe 0x1ea631c89ec8a8b 0x9423dfc153144d 0x363469142518c6e)) (q (w 0xca611283288f83 0x4ea3e2cd8d17b9 0xbd429c413b99be 0x1fc60f090128a73) (w 0x187c07480551d19 0xb7a30fc27d0c76 0x100a3f9c2870c7e 0x1b643ad44038d5e))) (q (q (w 0x111e22386908eb7 0x1112348c6db1455 0x6641b744458c6e 0xabe36782ae8333) (w 0xca2180c07f0601 0x167409d43298612 0xbc44e581948277 0x224121436f80f6)) (q (w 0x1fe60ad8a288b3b 0x43ea18ac315032d 0x3340c6830f01f2 0x2b2426147fb83ca) (w 0x117460947fd9376 0x204e28585188fff 0x3ffa424c2f11a41 0x208429b486f8c82))))) (q (q (q (q (w 0x98613084208a6f 0x98235ac6b51409 0x43f432e426185ca 0x379c30e82290cc2) (w 0x61e87481868453 0x20f2410d0770485 0x20d441b884d18ee 0x22d463b889c9107)) (q (w 0x2422445c8a31136 0x223e4508949026a 0x1c02458c1351e85 0x94c5fe47019a66) (w 0x596028816484a7 0x269c461c4690745 0x22d4469c96d123a 0x3b5c4b648dd92b6))) (q (q (w 0x69c0c4882491c7 0x4594848854691ef 0x79c49948fd826a 0x8a6114844483cf) (w 0x301a306c2690c19 0x220a47fce4d056a 0x12d2441c83f13f6 0x20ba25ac5e91786)) (q (w 0x222c44e88af0606 0x222e2a8895a8bd3 0x2afc43d83eb1239 0x1a5e34b8eb49233) (w 0x248a445c88b1291 0xc442d949319e8e 0x250e0e98c868b67 0x193432484cb22c1)))) (q (q (q (w 0x255e1ec8cb6929f 0x25a631c84e70c41 0x20fa4b8c44d0441 0x1f9444289250386) (w 0x24bc26589208fcb 0x2626265891692f3 0x3fba12ac31104a9 0x262e2cb859b0992)) (q (w 0x163be80050409 0x3d42102c4550541 0x1462150c4f50522 0x32d420e44558002) (w 0x209c41187a115c2 0x164607b8590883b 0x7e22d8c5b10ddd 0x1bd43b848239b42))) (q (q (w 0x1b824c6c70d0cba 0x9c483249958002 0x26c121882f1412 0x266e44e80791b36) (w 0x2a4c2258d710b41 0x266c58581a70216 0x90c417827105e2 0x22a403c8d9b0136)) (q (w 0x112c6b845a1882e 0x22d2085c8a90216 0xd3c45986ed036a 0x1c3bf83351e76) (w 0xebc1d9832f01c2 0x1e6c00e8789103e 0x108458588ef0f32 0x225444f827105e2)))))) (q (q (q (q (q (w 0x22620dac8ad0cce 0x90c32084c30896 0x22a4417810b036a 0xf4456850f0b42) (w 0x18e46b1410b8a96 0x22d443a82830742 0x159c5318d711146 0x226c45682711152)) (q (w 0x12a4746810a836b 0x298c6b884491232 0x226c016889d0896 0x22a453684b102c2) (w 0x15404d8d9b13a6 0x42e287844f0f46 0x5840da42838982 0x190431e82430896))) (q (q (w 0x127c59a41b58962 0x22a453681b50986 0x43843b6810a836b 0x24642d0410b8c7a) (w 0x584287889d1136 0xd3e45684b1005a 0x46b88a630216 0x6d2085c8a90ace)) (q (w 0xa0a1d0d0e10eda 0x42e1d0810b087e 0xb40d38ec31139 0x1b0c2d3837b0cfe) (w 0x117443a90e10d96 0x159c2b588b508b6 0x22a408580010ad2 0xe64363410b8a96)))) (q (q (q (w 0xe8660e8ea88507 0x1474000834f0369 0x35c453185670742 0x3aa40858ea91152) (w 0x136c21e8eb28217 0x167c36686d10886 0x6d615682b10e0e 0x8942308d490bc1)) (q (w 0x8b4358434f845a 0xe8468d90c08743 0x1b3438581b5069e 0xab415887070b3e) (w 0x6d428f8ea6836b 0xab4158870b045a 0x6d41168218836b 0x108c3e38b7e8433))) (q (q (w 0x44fc444892b1156 0x3c0af434f8a32 0x16bc2b4857b0ca2 0xe841a78fd08743) (w 0x15a47de857f0a96 0x57c1688be2869f 0x69c215834f0e1e 0xdec225844d0b4e)) (q (w 0x1bc43658a6308b6 0xb9473882190d86 0xa9415682b1045a 0x21ea0dac1b50ad2) (w 0x3f4c48581271fce 0x98e34782628433 0x16aa168c27112a5 0x133c1f0434f836e))))) (q (q (q (q (w 0x364c32787008743 0x1b4c1fe87070556 0x56c4b88c8e87c3 0x343c323822d07c2) (w 0xaac1e68d930c52 0xf861fe86d30e0e 0x201a215c2f30c95 0xaac1e4870107c2)) (q (w 0xf861fe86d30e0e 0x11866c985770a25 0x15a436982ab07fa 0x39ac327449f87c2) (w 0x1c0c51b83e10ad2 0x127e36983fd093e 0xa042d7813b0ca1 0xff432386d30c46))) (q (q (w 0x19c209dc3e10ad2 0x12a61fe804b036a 0x283403b81b50571 0x9e41e684a902ba) (w 0x3d4c38786431f5e 0xff432386d30456 0x4ec1f085690afe 0xaac2304077893e)) (q (w 0xff41f0856900ee 0x2d6465440778da6 0x18a40da857714c6 0x8b41f080770fda) (w 0x57203bc3fd0da6 0x15fc2b48b3f1912 0x1c1c7388d3d0726 0x101428782ab041a)))) (q (q (q (w 0xff403b8f5109ea 0x3d4203bc02d0da6 0x165a09dc2b30552 0x108420f8599040a) (w 0x27043a387990faa 0x20aec3d70e9e 0x199c67f42058a16 0x11ec0b480be8567)) (q (w 0x2fe26b8733147e 0x98c6c68363064d 0xdba0b4ce4d14f6 0x2aa472a42b9836e) (w 0x1b342c0902a864f 0x218c0e3885a87c3 0x6fc4424461909e 0x112428e8b0e893f))) (q (q (w 0x18dc4948e8d0c3a 0xb261648d868953 0x2d54146861d1845 0x25a41068cc10592) (w 0x139c40b84c30952 0x176a164c6371252 0x18442b344a987ea 0xa428788be8983)) (q (w 0x167c657902089b7 0xb2425f86ab1266 0xb26225892b1252 0x14e409a81611209) (w 0x90c2858923125e 0x2fca29cc8371e1a 0x14e46ff844b1252 0x181c16489251412)))))))) (q (q (q (q (q (q (q (w 0x2b44e980550c02 0x227478680290daa 0x136a056c63d0962 0x5a2056c0ad0122) (w 0x32b4222416991fe 0xb2631b86cf0c36 0x159c2b485650979 0x106c0e044459302)) (q (w 0x106a0e0c929106e 0x6cc0db882b1082 0x1b3449841c18382 0x4d429e441b8dae) (w 0xbc403d80ae897b 0x267c1f5888889b7 0x211c03d88ae87d7 0x21c40d988b28a73))) (q (q (w 0x244c020899e8acb 0x15de49e897f12e6 0x15ee68589c3139d 0x42d22c0c00b1d79) (w 0x1686211841f05ca 0x16ae870807b1f65 0x225a2edc6412005 0x18f45f045e18012)) (q (w 0x1c14380840e8c8f 0x12043108600881f 0xc2c71146518c7a 0x221a338c24104f2) (w 0x42c49481ad835a 0x18442d385a3052a 0x20940bd81ab034e 0x24a40d688a8852b)))) (q (q (q (w 0xa560168294835b 0x11d4033862100b9 0x1272033c091174e 0x89c196449d8c22) (w 0x27f45208ef6865b 0x17f672985fc8c23 0x342a358cf23002d 0xc4c5c246f19482)) (q (w 0x13142cf86f28627 0x1c0e2a88c708e03 0xa32385c6d51bfd 0x18743a5866103e2) (w 0x18e436a870b08e6 0x14145ac428d89ba 0x1cce03c87608e17 0x22fa3a5cda71055))) (q (q (w 0x1e5c3ca87df0082 0x20fa3b6ca5f0f56 0x39623cbc6f31b4e 0x7840d047ed83ae) (w 0x77601581dc8343 0x26aa403c3ff1ea1 0x4d42348c4d2036 0x142c0db891b12d6)) (q (w 0x1444ac884b16ce 0x143c3e980a3011e 0xb445989a51266 0x168c0d388fc811f) (w 0x1f4a40bc4b10002 0x45a2420c50f0146 0x22cc4bd81e720c2 0x7b480a487592d6))))) (q (q (q (q (w 0x4d440b887490f7 0x1b3436b891b12d6 0xb4459808f0db2 0x21044ac8079134a) (w 0x143c3e9408f935e 0x23e4d7808f013e 0x25644b581b71185 0x142c459884b1236)) (q (w 0x29404a83930152 0xb44998079011e 0xbea047c9a5135e 0x212c04ac1b71f5a) (w 0xb6c71b8abd0612 0xd6c45989331322 0x22cc04a8932902f 0x1fec0d381a8812b))) (q (q (w 0x2de4066870720ba 0x112404a884b005e 0xaa459f844d0a0a 0x2c3414982a70556) (w 0x1c3431d89ab102e 0x246c2f08d8312b2 0x387c1bb8b5f065e 0xb44c880090482)) (q (w 0xb9404782de812b 0xecc2108269162e 0x1d3c4e08a590f32 0xeac0168933134a) (w 0xa9e458896a8353 0x2c5c320850b12b2 0x6a452c8aad0766 0xeac45989af0e9e)))) (q (q (q (w 0x142c15341a9934a 0x24cc4ac867b0f9a 0xa9e4d2802d1166 0x16ac4d584eb1035) (w 0x15c437890111e6 0xb4499842105ca 0x2c8c1d483728553 0x1e241d98269162e)) (q (w 0x4241a48d770f32 0x1cfc3bf8107066a 0x238419780df000e 0xeac0168933128a) (w 0x152c5954007807a 0x1024282897b0dca 0x1e64154850b12d6 0xec43c787890f9a))) (q (q (w 0x22cc4c887d3000e 0x143c227801b0cce 0x6a40ca8193054e 0x43044d288b30cce) (w 0x256443d85d8800f 0x23343b7864112f6 0xf641eb89b31122 0x6e01689331322)) (q (w 0x212a083c13505f5 0x6dc0f385651eae 0xb4499899107e2 0x181c1d041a99166) (w 0x15fc43d87071096 0x25ec4ac89ab15c2 0x1dbc320863b0ea6 0x264400d88cd032a)))))) (q (q (q (q (q (w 0xf5c44883d11166 0x24cc1ec89b30d9a 0x3c04384401b805a 0x2c3416b8ed30002) (w 0x387c120808f0a16 0x6c00480950bc2 0x1b341e883ab0cce 0x41c00383d91366)) (q (w 0x1e01689331166 0x6e2d184ad0b4d 0x18fc2fe8f9d1c21 0x1a42047c6dd050e) (w 0x3dd204ac6db0a8a 0x1c3468241078aea 0x18a433286610d82 0xe142968046850f))) (q (q (w 0x4cc00c4047839a 0x3046b083e901ba 0x2bbc2108197032a 0x1e843ab8735103e) (w 0x15442cc87e10fae 0x27e200cc07b05e2 0x122438340c1892e 0xaa635f82ae854f)) (q (w 0x2bec157c23d0721 0x1b4c1e48b951ebe 0x2f450542d79cee 0xaa6154902e817b) (w 0x17fc158865915d1 0xbee59c85af0fb2 0xcd668687c71749 0xd2621e86270b75)))) (q (q (q (w 0x12a21c8c07d096d 0x15221d0c02d1c4e 0x4ac43e43f18ad2 0x125e43d882a8913) (w 0x3a9a254cbc7002d 0x219c28c84ad8a0a 0xb40fc454590d2 0x10bc1028cfe8acb)) (q (w 0x15168d088670a8a 0x21522b2c0a10ac9 0x130c06285650a1e 0x28d4224858d185a) (w 0x112c3e88b0f1ae2 0x15142738639089e 0x1514587851d10ce 0x2062c8690a32))) (q (q (w 0x12b453185690896 0x3162168867018a 0x113c1b3826b1c49 0x283454d80c510aa) (w 0x1516287851886cf 0x33da1b3c86906ce 0x9ac28c45658f76 0x14660a7885510d2)) (q (w 0x6942c6c0290f19 0x215228cc3670a32 0x54c0cf45ab8052 0x33da2ecc5190b77) (w 0x133c05d85fd8f7a 0xbcc03c80a110be 0x3bc40d3815310b6 0x54c5b9882b0bb2))))) (q (q (q (q (w 0xd9c42b85190012 0x2d421b3c0c510da 0x2e6c2f2886b1dc6 0x155c439859f098a) (w 0x14f464c832f0a96 0x367c3c48a530762 0xc0c6d883d70f32 0x20ac0d38861109e)) (q (w 0x68c08f8155027e 0x216442d81a50e5a 0x21b4004800f06ce 0x2ec3de4519818a) (w 0x133c0cf8cf7034e 0x20ac42f8857165a 0x234050809f00a2 0x314436851900f2))) (q (q (w 0xd9c8cb409f90b6 0x143c2d545198576 0x1e645538cf68b57 0x75c267884f1b62) (w 0x2a7c0cf882b10be 0x16ac28c82430342 0x216442d80c510da 0x6940d0c09f06ce)) (q (w 0x216c062886d0606 0x67417981a08a33 0x20ac50681e110ae 0x216c062886d0a32) (w 0x6860768854833b 0x3b40b1850b0859 0xd9c04f81a303ae 0xa40d04367833a)))) (q (q (q (w 0x27e04f819d06ce 0x213c326857f1799 0x31443683d70832 0x6dc24b419d90b6) (w 0x214442d886702f6 0x414c50a41a1813e 0x167c2a586e486cf 0x21847df882b09d2)) (q (w 0x68442c809f10a2 0x10b42858a531382 0x6742e58870892f 0x108c439837b14f6) (w 0x1e644008d0d11e6 0x216442d82f3092e 0x314436842d0342 0x325c685419d90d2))) (q (q (w 0xc64439449787b2 0x111c595854b092e 0x219c3cc881d2342 0x10b442c885b018a) (w 0xc660ce82430342 0x28c4308ff70985 0x113c28788551e46 0x111c5958a6d0a96)) (q (w 0x216404f885110ce 0x90c32080c5085a 0x67618c8a53033a 0x21cc26284ef0e95) (w 0x21ac10281690b3e 0x217c1b382431e1a 0x1aac4388447033a 0x214442d88671382))))))) (q (q (q (q (q (q (w 0x21b40d08859013e 0x6762168869018a 0x13bc1ec834f1055 0x111c0b4859f10e6) (w 0x142c43081352342 0x216c062886d10ce 0x10b442c809f10a2 0xd9e0ce831910be)) (q (w 0x5b4307851b0d15 0x343468586ed024a 0x15ac439884f1232 0x10bc00084530ad2) (w 0x207418c83670a96 0x6840ce87990e8a 0x214c42c842d0cce 0x21b4433886510ba))) (q (q (w 0x27c428885b018a 0x4258816082db 0x676216816d0a16 0x1c1c5fd85f31c85) (w 0x13bc0fc83ff100e 0x3144338a850a0a 0x167c0b686d3013e 0x21520d0c19d0b46)) (q (w 0x3b8c66f844d1cd6 0x1c1c5fd863109fe 0x2cac27781f907fe 0x1b4c04f80c510ce) (w 0x1dc0ce85a30b3e 0x1dec860431982da 0x6860d080c50632 0x6742cf886711f1)))) (q (q (q (w 0x215c26d8d3e8633 0x2174429807d1c6a 0x216c18c882b10ca 0x69c262809f10a2) (w 0x6742cf81610b46 0x3dd4430436782da 0x1f451c846708d2 0xc6441581f90606)) (q (w 0x5841b3886b0c12 0x214442d80c510da 0x168c439816d013e 0x6740d0859f098a) (w 0x2b84828409f885a 0x108420e879d0dd6 0x27e016809e818b 0x1d520b6c5511a95))) (q (q (w 0x21520cec54d0a9e 0x118478d8c871cb2 0x237c4319131082e 0x142c00b41a1834e) (w 0xd9e60e80168633 0x39da20bc09f10c5 0x15e4251441d9f22 0x118636c8016885b)) (q (w 0x130a251c2752205 0x5a27fc63909ce 0x20cc00b450b919a 0xf6c19883b08a33) (w 0x422e85668663 0x4e656e813887b7 0x5a28dc6a7002d 0x98406c45798cfa))))) (q (q (q (q (w 0x26cc20383d11ece 0x164c7a881a91266 0x54c4b590c1005a 0x47c4c8815b0292) (w 0xd0470f87c281b3 0x36634a80d92182 0x41720d4c50f002d 0x69c809849d0002)) (q (w 0x20940bd81ab035a 0x9860d0885a835b 0x101e41781b31055 0x101c0e481b710a1) (w 0x4d41ec83b0880f 0x143e76488b2893b 0x5a1a3c667068d 0xcec00b45ab8dae))) (q (q (w 0x176636a80168677 0x144a2f9c673002d 0x1b3400b45138cce 0x18c634780168c1f) (w 0x5a282c505002d 0x144400b45098a12 0x196633b80168a23 0x5a339c679002d)) (q (w 0x199c370466f8cde 0xd061a080168cef 0x16ba1a1c343002d 0x199c5ad45af8cce) (w 0x19f65cf80168cf3 0x5a345cb65002d 0x2d7c00b468f980e 0x1a5662780168d23)))) (q (q (q (w 0x2dda353cb87002d 0x344c00b46bf8cce 0x1b3669e80168d83 0x33c236acbc9002d) (w 0x378400b46d78cce 0x1b8633387c08db3 0x372a19ec33d002d 0x199c3bc46ed8cce)) (q (w 0x1cb63338e128e13 0x5a39ac6671d1d 0x3cd400b473f9546 0x1d2e5ba80168e8b) (w 0x5a3b7cf51002d 0x39c400b477999ce 0x1a9633386a48eff 0x3e3a3c6c66715f5))) (q (q (w 0x197c00b478f8cce 0x1eee3338f7a8cbf 0x5a3e0ce4d002d 0x300400b47c3a09e) (w 0x1f663338f8c8f8f 0x43023fdd0cb002d 0x199c89f48078cce 0x206e33390c2902f)) (q (w 0x5a415cf0d002d 0x27bc00b48339722 0x111e22380169083 0x271a427c6672331) (w 0x199c8c748558cce 0x21664e8801690af 0x57a431ca93002d 0x3f5c00b415f8cce)))))) (q (q (q (q (q (w 0x164e2c9801690cf 0x5a3adc75b002d 0xbdc00b40018002 0x13d627a801685ef) (w 0x1f12438d0c5002d 0x2d9c00b47c58cce 0x221e3338eb290eb 0x5a44bcab3002d)) (q (w 0x199c1f14405880a 0x5860b0801687c7 0x5a340c6670d01 0xe4c00b43f587ea) (w 0x193e333864e8727 0x5a135c26b002d 0x1a5c00b4205840a 0xa8615080168d2f))) (q (q (w 0x5a131c263002d 0xf8400b413b8276 0x106e20d801687c3 0x5a003c007002d) (w 0x199c2c0470b8e16 0x5a60b480168b03 0x5a454cba3002d 0x2b400b428d851a)) (q (w 0xb5e33382d6815b 0x5a17dc66705f5 0x2fcc00b44ad895a 0x1076333841c9187) (w 0x5a1edc3db002d 0x436400b41ad835a 0x1306260905c802f 0x22744828c0b1259)))) (q (q (q (w 0x3b4c6d046679246 0x25ca363c3990d8e 0x2a0c16b45458a8a 0x387c03b83b9077e) (w 0x18ec3868e5f0d22 0xea216bc02b0c7e 0x1a9471b82cf0d86 0x1a4470f835b077e)) (q (w 0xac31d8e5f06ee 0x2940d18c8903c6 0x3c9428941e385ae 0xb4606820085af) (w 0x2940d1802b03c6 0x201c34841e38d26 0x2d3a0f1c02b03c6 0xddc70f835b077e))) (q (q (w 0x77c30c802b1cbe 0x77e05281a303c6 0xefc16d83090759 0x1a4470f8433071a) (w 0xac0f181df06ee 0x7720efc0a51cbe 0x3bbc0eec1df014a 0x3d6c29a41df82a6)) (q (w 0x267c52984690932 0x205c3cc89631302 0xf4420f86ad1f9e 0xb4c1e783c70da6) (w 0x14341bd82d9059a 0x34441fa81d9047a 0x69c56f83a1067e 0x2a5472d81a5153e))))) (q (q (q (q (w 0x77c54c81df03ba 0xc3c184801083b3 0x77e75188c083bb 0x82a0f1c13f1531) (w 0x41a2166ce5f1532 0x189c34f42d980ae 0x8be11787070e0a 0x19b433488d7075d)) (q (w 0x207464f83ae861f 0x17ac3fb88290e52 0x244c4cf83d9061e 0xb449586df0da2) (w 0x3c0af430f8d5a 0x25ca19fc2930012 0x10f425284d902e2 0xcfc3698aff133e))) (q (q (w 0x11a42f687f50f9a 0x16f4356830f12c6 0x9a42fa88170556 0xc3e2fa8fcf0c0e) (w 0x6b47f38d6721d9 0x18bc2ef82e5034a 0x18cc1b282d922ea 0x1c3471485bf06c6)) (q (w 0x15c029828f0c1e 0xc3c23082ab0526 0x21f219fc2690bea 0xd6e49689210826) (w 0x24d219fc02d067d 0xb43d081ad160a 0x224c2f687f7034a 0x24744d3895b11c6)))) (q (q (q (w 0x15c1348607067e 0xd9416c85ab00a6 0xd8c149860f0c66 0xaac1478e290b7e) (w 0x1c3418784610bea 0xc3c2d58a0f00af 0x177c19d82c685b3 0xa4c38682590b7e)) (q (w 0x183c3178461051e 0xb64163c2ab0bea 0xdec16342d9861e 0x15a16cc30f05b2) (w 0xb644b582c706f6 0x16fa02bc30f0b56 0x129402b82550d82 0x183c1478aff0c5e))) (q (q (w 0xaac2fa830f08c2 0xf04169837880af 0xa4425084c30526 0x15c57f84dd0c42) (w 0xa3e155870d0bea 0x201a148c6ad1111 0x188432b80f1003e 0xa3c369860f0526)) (q (w 0x15c15585f50e1a 0x1b4c3108292803f 0x7c721862f094a 0x1c342fa82ab00ae) (w 0x1b4c3638806803f 0x1ce432440578c1e 0x1ab430740f18c96 0x682147c6d112c6))))))))) (q (q (q (q (q (q (q (q (w 0x321c31a41a1839a 0xb1e2658bb28557 0xce216cc2ad0821 0x75c779430f862e) (w 0xcfe6ec85a28673 0x1baa1b2caa70721 0x21c8c79b103e 0x104625683af8ad6)) (q (w 0x2722209c3af0b45 0x1b4c7aa44a189ee 0x70e0e18014894b 0xe1a27bc5d70941) (w 0x18a411684f71966 0xe1e13d886e845b 0x25aa244c4891245 0x22fa2dec8910256))) (q (q (w 0x16fe72c8f1b190e 0x249224fc1cd093d 0x127e130849f1e2a 0x23cc17990a90f39) (w 0x232c0e788be8bbf 0x41844bd41cf802a 0x246459b89348bd7 0x17d640e84968bdb)) (q (w 0x178420146198f42 0x18be2c0808a8c4f 0x232a319c54b1d29 0x282404886358f02) (w 0x273c09a8c388cd3 0x69c2d3834c8d27 0x7960f289b88d3f 0x17b62f689191209)))) (q (q (q (w 0x2472382c63d0a15 0x145a349c96d0d26 0x1f7480e47398a3e 0x35ca3c0c4d71666) (w 0x144c00047dd8b72 0x20a62dc887a8fef 0x2872224c5b90891 0x16e4531487b8b72)) (q (w 0x12ee2dc84ba9183 0x29b22b6c5b90ad9 0x16e45ac48cd8b72 0x4e2dc801291af) (w 0x32008c5b90021 0x16e447a400d8b72 0x23862dc8c8e91bf 0x2af247ac5b91965))) (q (q (w 0x16e427748f98b72 0x23f62dc8ea689df 0x2262475c5b911d5 0x16e470648998b72) (w 0x24062dc8f5e91ff 0x377248cc5b91f0d 0x16e47d849298b72 0x15be2dc856e9263)) (q (w 0x15c23d4c5b90f51 0x16e443145718b72 0x24ce2dc8b5490c7 0x422238dc5b90e35) (w 0x16e42b349698b72 0x25c62dc8d708acf 0x33e2128c5b904a1 0x16e412749818b72))))) (q (q (q (q (w 0x44e2dc8112849f 0x992217c5b9085d 0x16e402642658b72 0x1cee2dc873a809b) (w 0x121a24cc5b90931 0x16e487d44878b72 0x266e2dc89f69323 0x3d820c8c5b90321)) (q (w 0x16e42fb49a38b72 0x1d0e2dc87428bef 0x136230ac5b90c29 0x16e43fe44d98b72) (w 0x16162dc85848ffb 0x42123e8c5b90fa1 0x16e480a49a98b72 0x16ce2dc85b2935f))) (q (q (w 0x2caa114c5b90451 0x16e438549b18b72 0x6e2dc801a8e17 0x252454c5b91151) (w 0x16e418f40958b72 0x13062dc84c0863f 0xf6a256c5b90959 0x16e446143db8b72)) (q (w 0x164e2dc85929187 0x10b2154c5b90551 0x16e40ee442d8b72 0xcfe2dc833e83bb) (w 0x107a208c5b90821 0x24641bb45b9987a 0x12f248cc22b071a 0x10dc0b844bd886e)))) (q (q (q (w 0x14f417e889e82e3 0x24ea17ec437097a 0x6dc0dd8839135e 0x69c48f889f035a) (w 0x26fe355893c9373 0x1aac4a249c3928a 0x14ee21b853a938b 0x25140b48c630001)) (q (w 0x24f418c860f0d56 0x21061358840938f 0x24fc49b8021120e 0x23b43878c250c72) (w 0x24e42a884392036 0x68424b40218632 0x8423086c7120e 0x1e8440e89bf128a))) (q (q (w 0x5c42a887cf14a6 0xb448f89c7128e 0x8649d83191272 0x1f3c52981a70c31) (w 0x152c0008535146a 0xb448f8437095a 0x251c01083191272 0x24f448389c5138e)) (q (w 0x1a9c00088fc892f 0x35a40b085ad0962 0x8424b84610682 0x43d425940218632) (w 0x167c0b484c5128e 0x844a08439086e 0x125e18c84b10002 0x14ec2a88169128d)))))) (q (q (q (q (q (w 0x125c49d84cb0342 0xb448f8da10002 0xd0401089411272 0xc6449f81610962) (w 0x125c31f918a892f 0xd041bc86cd072e 0xe8a24bc9c30cfa 0x1e4050889f1372)) (q (w 0xc6449c802d086e 0xe8e49b8497120e 0x227a29dc6d5126d 0x14f425e811f034a) (w 0x17bc1d187f50f9a 0x24fc0d482710f2a 0x241c21c84370a76 0x113c18c8939092e))) (q (q (w 0x1ed443f43a3926e 0x78c08f81a70f9a 0x247c54c81a305fa 0x24e424b8907005a) (w 0x251a17ec9370632 0x13ec5c586070efe 0x250421c8437127e 0x19ec1e8882b0042)) (q (w 0x4d43e587cd13ea 0xbf444f89b9097a 0x125c483802d123e 0xe8c47683191272) (w 0x23b40d487950146 0x270c49b844f0746 0xe8e000859e85fb 0x26dc259893b098a)))) (q (q (q (w 0x10dc25e87cb0f72 0x125c48383191272 0x844a082fd0962 0xc0c3d08db08873) (w 0x14f443f88390f9e 0x68c08f81d703c2 0xb448f8437034a 0x125c48380211282)) (q (w 0x10e444f83191272 0x14f408f81a48967 0x24ec4db87b7155a 0xc6449c84370966) (w 0x227c010894105fa 0x47c6a744398872 0x227c29e812b10fe 0x12e43db8aad097a))) (q (q (w 0x10dc17e843900f2 0x125c48383191272 0x14b40b489448967 0x2bd442e81a1058e) (w 0x12cc49d8171128e 0x47c095889f10fe 0x14d429e84bd0a96 0x1e425c87b7155a)) (q (w 0x125c48382fd0872 0xc6449c80211282 0x86016891f086e 0x99a0b8c6ad1279) (w 0x5c401041a187ae 0x246421989308043 0x20c099819482e3 0x840818f708267))))) (q (q (q (q (w 0x307c0e981a284cf 0x1ee42d242fd80f2 0x167a21bc4690f96 0x10dc406443989de) (w 0x14c4258889d026a 0x74c2df44378bc6 0xd6c6018837092f 0x12ce13885e30962)) (q (w 0x451c259850b1269 0xaec321892f086e 0x5a2259c5e30962 0x12c487684b98002) (w 0x249225ed1470a62 0x12c420882fd0e06 0x12cc25e893506b6 0x9c48a385e30962))) (q (q (w 0x198217ec43708d2 0x10cc006435b9302 0x3411f86908823 0x5240a28a94847f) (w 0x1dbc1fb83fb047e 0xc261848e84847f 0x191a21bc9d90329 0x18f463e847d1a02)) (q (w 0x12f628184488967 0x40b2049c0930349 0x150c38344fb9302 0x5ec41484068a77) (w 0x74c60d4543869a 0x9d613a81928b4b 0x216c41b81b11139 0xbdc37341b1880e)))) (q (q (q (w 0x17a217bc3d112fa 0x3c6c52f440793d2 0x20122f4c4271286 0x246420842c98592) (w 0x1b4c1fe83cc8823 0x1866185846c8bdf 0x35dc21083810231 0xb24114411989c2)) (q (w 0xa2c36e86fa8453 0x107c126903e8593 0x191e3d087290842 0x1b9e2a88a431a15) (w 0x6a237dc1a71cb1 0x7a419f4703a33a 0x64c099826683d3 0x9b6010826c867f))) (q (q (w 0x1c7a38ec0210e39 0x842b1471f8042 0x1d5601087548ac7 0x1d723cac0210f5d) (w 0x84388475d8042 0x1c5601087148e23 0x203a1abc02106ad 0x846b747af8042)) (q (w 0x1ede0108d508f6b 0x32123e5c0211b6d 0x847f747f58042 0x1060108040900b) (w 0x4032406c0212051 0x8430b480f8042 0x2be01080ae8c2f 0x11241cc0211415))))))) (q (q (q (q (q (q (w 0x8438b40458042 0x2176010898a8e2f 0x620aec02102b9 0x8426d40198042) (w 0x676010819c89b7 0x21d2010c0210179 0xd1442040bd847e 0x6ec2da88ae847f)) (q (w 0x25dc4978181225a 0x210605187aa8303 0xf9a10cc18f0431 0x1b3c51643e78c7e) (w 0x6be0d7881490ff 0x168a24bc02d092d 0x764693442d885a 0x18562738614902b))) (q (q (w 0x8a205fc1c5017d 0x22c86941c58d9e 0x247429189148453 0x24b2291c905122e) (w 0x227e456884506de 0x70650481c10355 0x23ac427806b056d 0xc6400485030892)) (q (w 0xae412142b78896 0x130c4558ad90146 0x23aa14fc47f053e 0xf6415b829f0a06) (w 0x244c4958843133e 0x2d0c18c802d0d5a 0xa7e31c87630c72 0x249441f836f1149)))) (q (q (q (w 0x3c00489bc856f 0x1b8440348ed8632 0x28c32089bb0a06 0x23b414f831908fe) (w 0x112c3e28228920f 0x112c2b3491f8012 0x159c14f891e8acf 0x56c23f86df0a92)) (q (w 0x1c6a14fc319120e 0x23b414f815b0a06 0xa7e14f86d1146e 0xa7c36d86870c09) (w 0x1b6c6c2829f0422 0x17fc386860288ff 0x26cc31d85168acf 0x10f4387899f0d56))) (q (q (w 0x14142c286730cb2 0xc6446e45ff9c3e 0xde4339870e8c07 0xe5c47346058056) (w 0x1ab4282887a8ce7 0x3a4013899f0cc2 0xe5c473830b05ba 0x11b2013c63b071a)) (q (w 0x9c337850517ae 0x1aac4d9863b2036 0x297a013c30b133e 0x239c013827b0352) (w 0x26cc31d8605072e 0x180a013c99f0d56 0x150c074838700f2 0x44011827b0616))))) (q (q (q (q (w 0x9c34a8fc504b2 0x19f430286c70d82 0x26cc01689350c76 0xa32013c99f0d56) (w 0x9ee26e861d0ca2 0xa368b989b50c99 0x6dc4be89af1099 0x63c0d381bb035a)) (q (w 0x25f20d6c02d126a 0x33426281e102de 0x1fc55240cd81a2 0x8cc066884d05e2) (w 0x1fcc348824311b6 0x297c227839312b6 0xd0401f8e05029e 0x2f443a802d126a))) (q (q (w 0x1fcc2ce8160819b 0x33445a819500f2 0x1e643cf89c1147e 0xf44156811f083e) (w 0x24d4140865f10ea 0x319a066c13b005a 0x27045a88195089e 0x1b341bd841f0f32)) (q (w 0x90c01689350682 0x8ac1fd9063023e 0xf44016834108c2 0x1c8c1b1867282df) (w 0x5be1a0816f06e6 0x8cc34c808902c1 0x9a4366837b0d22 0x1184121816f0ede)))) (q (q (q (w 0x5be01689350682 0xc644b688e30a79 0x47c20f879914a6 0x3341e4887507a2) (w 0xe341cb88e704f2 0x1184366837b0e46 0x5bc01689350682 0x9ac52f40cd82c2)) (q (w 0x22d41fa8153029e 0x32244be40cd819a 0x6fc0e3839310e6 0x54c0a7889314be) (w 0x6b445a83f50282 0x3360168935019a 0x5be0a9813f0bd9 0x6b64cf84550959))) (q (q (w 0x1384094829718a5 0x152c36088e70342 0x35dc72788930bda 0x1e644d988290b3e) (w 0x2704355874714b2 0x24744c981950e9e 0x13e4066848512da 0x22d40f988730366)) (q (w 0x4a64cf802d126a 0x35720d0cc2d0975 0x13fa0d9c24d0532 0x4a609480790342) (w 0x9a0d0c82b0485 0x42e442641b786ce 0x22d40d681290382 0x33448e802d126a)))))) (q (q (q (q (q (w 0x90c1b389a712da 0x1a8c3c84129836e 0xbc448e88930bda 0x75c21641ad926a) (w 0x256a0d6c1ad037f 0x17b43f887c908d2 0x40c42f4854b1126 0x465409481ad109a)) (q (w 0xd9c4d381b70486 0x25b4066891d005a 0x12a471a85808253 0x96c12741ad8c7e) (w 0x1bba0dbc2e106ee 0xb3a0e0c3df053a 0x24b20e3c89704c6 0x6ec49a41f39682))) (q (q (w 0x18245da41bb916a 0x15445278a028457 0xd4422c8096849b 0x1f5421084231dee) (w 0x23d411740978f32 0x134c0ce422f8816 0xa661bd89fc84c7 0x843c2821507d9)) (q (w 0x4142a8854f1072 0x8545558598842b 0x444211841f05f2 0x1d5c0998a03032e) (w 0x34fc2658f9b0f42 0x185c32542158996 0xa763de880b1caa 0xdf408889cf07d9)))) (q (q (q (w 0x1e843ab84210846 0x1d340c9429d853a 0x1c7c2ea812f0c9a 0xa74109821704ce) (w 0x20e43ae87850fd6 0x149c2a885530a9e 0x21c04184cb0a56 0x38c3a8412f842a)) (q (w 0xe5c89b40e381e6 0xe6c25b40f3871a 0x4d4482421383aa 0x1c5439e42179246) (w 0x280c4e78087053b 0x396415541338266 0x38ec5ae88ca8557 0xb7664383ab1cb6))) (q (q (w 0x402185c45b12e1 0x11e42b7410196ae 0xeae0d38d9086c7 0x305441b81bd10f9) (w 0xfb60388584837b 0xdc222ac029019d 0x11344b84371834e 0x69c1b88a090b52)) (q (w 0x11521b8c3ab005a 0x6c42d489710062 0xb40d38371069a 0xb434f40318756) (w 0x5fc01943718756 0xfb2019c5a912e2 0x2824017811501f6 0x69c01883710066))))) (q (q (q (q (w 0x402018c3ab005a 0xc40bd81ab005e 0xeac005802d034e 0xc637b8972805f) (w 0xce0bd88290361 0x26420bfc3ab005a 0xb8617082e304b6 0x23342d1856b0fed)) (q (w 0x454017800b01f6 0x40401281a702fe 0x9400581a702fe 0x1aac1cc81e68017) (w 0x9408d8031069a 0x2c0d3802d069a 0x1b1c0f3400b8756 0xb41a683190d52))) (q (q (w 0xbe3568030804b 0xb62080c1bb12f9 0x18c0f2818901f2 0x942b586c48237) (w 0x5ec26081aa82ff 0x96012817f005a 0x9458a800b14e9 0x24b20bdcb3d004b)) (q (w 0x5ec0cf417f85fa 0x2340d1417b834e 0x69c3f2817b011b 0x6ee2d2817b805a) (w 0xb400586fb039d 0x5ec0dd81a718aa 0x6ee18585a282f7 0x73e22d851d0891)))) (q (q (q (w 0x168a04fc1bd013d 0x27a0dec1a7039e 0x14459e409f805a 0x27e04f8c89033e) (w 0x69c2d1857d0379 0x69c04f81bd98a2 0x2ef204fc17b004a 0x169c0d384ef0a0e)) (q (w 0x159c7d541cf834e 0x1eac1798ae90f16 0x88c110821f14be 0x22fc108820d1176) (w 0x1e404c82430a0e 0xb4277811314ca 0x3c2427c84c50016 0x5ec0128c5109d2))) (q (q (w 0x69c046417b813e 0x42046c09f02f6 0x114204fc40d0816 0x144a0bdc45b0016) (w 0xb6c12141e581da 0x2824282899a83cf 0x1ab4016817b011a 0xc6016808d0062)) (q (w 0x6aa108c67f0a2d 0xc427481b103d2 0xc6046802d02f6 0xa520bdc44b12e1) (w 0x69c2d4844b12e2 0x90a0d5c08d0062 0x6ac1ce409d813a 0xe720d5c02d011a)))))))) (q (q (q (q (q (q (q (w 0x42d4808d005a 0x940d381ab100e 0xe6436541ab8062 0xdc00890b30bba) (w 0x69c04880b3006a 0x6c65048825069a 0x6c40f4c1a90c69 0xd340058001002e)) (q (w 0xc2e01681a70b4e 0x45c758839f0025 0x41fa08bc0f70a0e 0x6c403388df0d3a) (w 0x393c08b863513ca 0x112c47a87c50c72 0xd3450488250016 0xc2c01681a70b4e))) (q (q (w 0xdc0bb815e822f 0x2c185811702f2 0x169c1a68a09104a 0xba08bc02d034e) (w 0xc401681a70b4e 0x31c224402f811a 0x63475d82b101f6 0xdc16c811b0022)) (q (w 0x18c05980d3006a 0xd340d386350cd2 0x46a01bca09104a 0x117c06b80cf02ca) (w 0x18d401b806308a2 0xbc0b480170352 0x2094012800b022e 0xc42d3834d1412)))) (q (q (q (w 0x6ac016808d034e 0x1b2c3ff86d6802f 0xc5c12140258732 0xb400581e8805f) (w 0xc40a4868a8063 0xde00b802d104a 0xb400b80bd1049 0x3e41fb8182811b)) (q (w 0x1b2438981008167 0x23dc04483d107fe 0x1a3400084691496 0x60408e80fb1336) (w 0xb94191825b098a 0x4401a8af3019e 0x9fc14280530486 0x391c18c842504d2))) (q (q (w 0x282403180b3006e 0xd3441280310292 0x2340d38017005a 0x3ec02685128063) (w 0x18d40a4827f0306 0x89403783fb0b22 0xd3400b800b034e 0xc40168a09104a)) (q (w 0x4468e8a088063 0xd3441281490166 0xc40d38017005a 0x4c01a8114806f) (w 0x18d40a280f70166 0x5c00581a7006e 0xb45048825069a 0x141c22440318062))))) (q (q (q (q (w 0x18d407b855b006b 0x2824018806300e2 0x2c016834d104a 0x169c0dd82948063) (w 0x5a018c031034e 0xde01881a70b76 0x8840e48c891f4d 0x540588223043e)) (q (w 0xc472d88bf03b2 0x2c01681a7002e 0x1be0e7803080a7 0x70a01bc03700a6) (w 0x22fc0de87ad00de 0x2c01680371502 0x69c00b80311cb6 0xb740d7819e806f))) (q (q (w 0x2c01681a70fca 0x2e01b80170062 0xd7c15581cd0b7d 0xdc00585b504c2) (w 0x69c01680170062 0x5e13c82428017 0x15c2018c6710485 0xf54210403782b6)) (q (w 0x1be378843480a7 0x90a046c0e90485 0x27744ae40b384aa 0x31c6b3897c818f) (w 0x248c8298920819f 0xb143ac82c281a7 0x3a62a5883081af 0x3de48690951229)))) (q (q (q (w 0x25e26580970c99 0x1af463985210f29 0x15342a786bb0a52 0x273c66d8b971382) (w 0x1ee41ac40f9826a 0x36c6ac89b707a6 0x3274099879501be 0x1acc35d852d0a52)) (q (w 0x153c2a680f90d6e 0x36e16384cb0396 0x210207cc2070485 0x15742cc40a98152) (w 0x20e442e4101898e 0x4041be8721022b 0x46e010885c822f 0x10dc05f879f0845))) (q (q (w 0x25a05fc07d0606 0x14e3cc80531002 0x256c04bc3d906dd 0x224584411d9076) (w 0x12f2099c959134a 0x246a0a2c14b06c6 0x18dc0e241338266 0x5962c082428293)) (q (w 0x5de2d78ee310a9 0x2eaa0bcc5531021 0x113c20141818d9e 0x63631782428307) (w 0x90a0d5ce630f31 0x11cc25d41af8c4e 0x193415180c08363 0xdfc1c184191d32)))))) (q (q (q (q (q (w 0x219442988690b96 0x210a060c38510da 0xe4420f41bb9052 0x322a0e1c607037b) (w 0xc648ba81c9826a 0x17cc53841cf900e 0x7a630d8d530e0e 0x7a2103c44b0891)) (q (w 0x17147a2421f8c1e 0x87c2a390bd0266 0x1d3c3a98b270eea 0x26744ac800120a6) (w 0x406c28c824312d6 0xcec17041338c1e 0x18fc1208e1f06ee 0xbcc044828c843f))) (q (q (w 0x96e4ac89ab044b 0x96c121821f000d 0x63c04584cb0052 0x96e4ac89ab133a) (w 0x1e6441484fd11e5 0x414c7d689c11096 0x1a13cc9591356 0x25ec13c82431056)) (q (w 0x22a12dc18f04b6 0x15fc4d84279889e 0xae41e884fd07c2 0x6a43e942958486) (w 0x212c274844f13ca 0x9e44bd8a37052a 0x4cc307896b04b6 0xf5c0f688908547)))) (q (q (q (w 0x42e46cf85a71096 0xa8c4d290bd1152 0x25ec51b824305e6 0x183c4b5825b04f2) (w 0x201c4d981331356 0x7a2099d175039e 0x7a6000860f2036 0x45942a3805f12c5)) (q (w 0x406c12181e90d56 0x121c421405f8c1e 0x17a0f4c97310d2 0x25ca02fc8070a32) (w 0x30426284cb0abe 0x23cc4fe86b909fa 0x30618686ab05e6 0x96e121863f0a15))) (q (q (w 0x2b843cc91650182 0x3062f187531382 0x6548b2808904b5 0x2ab445840c18182) (w 0x36a13cc74f04b7 0x10e44b940db88d2 0x3134421827901b6 0x25fc468896308d2)) (q (w 0x1aac18691650a8e 0x17c06085050002 0x201c0e791750266 0x1e9c3b089328183) (w 0x10dc22789e500f2 0x7a4421838509d2 0xbcc3558973052a 0x13f206dc30d0486))))) (q (q (q (q (w 0x169c4218d9f03da 0x151c45490b904e2 0x28dc12182f301b6 0xc344b1818312e6) (w 0x17c403860f0d56 0x3040e791750266 0x90a02fc1330caa 0x97402f40c18bc2)) (q (w 0xbe417f800480bf 0x127468688f30696 0x1d3c4e08a590f32 0xf642bd89cf04ea) (w 0x414c0d04005826a 0x4d402f83d903d6 0x36e403891b12d6 0x40d44bd80e9161d))) (q (q (w 0x3a609a89cf0e9e 0x342c68680df0365 0x29643cc849d0766 0x4d41ec874f1382) (w 0x13140d4916e8267 0x40d420487d70b32 0x25ac371897b0bd6 0x2c3c44c84fe8307)) (q (w 0x1e4227844b0306 0x263c0748133032a 0x18f448d896b026a 0x11cc49982ec81d3) (w 0x218c0d9c4c30902 0x65403c844f0306 0x3a44d580050266 0x178c06d89590c7a)))) (q (q (q (w 0x4d44c788070bb2 0x17c371891b12d6 0x45d409a8a0e81b7 0xf6486390d081d3) (w 0x12b40e7ca0f0307 0x7a68ba84b10002 0x22418685830329 0x45d41ec81e90342)) (q (w 0x201c02f80db01d2 0x6c60d884c283d3 0x113c53781a910b1 0xdbc35591651086) (w 0x3a42ec901b0486 0x6ca0f6d17507b2 0x218c0ca8079089e 0x25fc31e80050266))) (q (q (w 0x178c18686ab22ca 0x73c50786e30bb2 0x3a40f4917503da 0x36e40380db00be) (w 0x13fa074c5db0485 0x25ea0d9c6390d12 0x112c5d381b30812 0x13ac31c844f0fa6)) (q (w 0x414c03c89590352 0x4cc425830d032a 0x359c13a836f05e6 0x25ac0038b170486) (w 0xf64371818f131e 0x20a444440078a8e 0x18241a78c3f1086 0x11a400084ad061a))))))) (q (q (q (q (q (w 0x1aac4b183d90962 0x1e405180f8839f 0x112c22781b30f4e 0x36a207cc96309ce) (w 0x17846f882df00b6 0x210c1218d450c82 0x314172830305e6 0x6a407c830d0c12)) (q (w 0x258c0c181cf22ca 0x1b8c2a380070d56 0x17c8ba81c907b2 0x6ca003c80701b6) (w 0x1a02fc4e7186e 0x154447d400784ba 0x36e18b83ee818b 0x90a07cc15d0329))) (q (q (w 0x40d43cd415d946e 0xcec11e88f88307 0x6c20d9c37306ee 0x43b20d8c63d10c6) (w 0x1c3a003c00b000e 0x22446941c98cee 0x80c05741cf92b6 0xf641a740af94e6)) (q (w 0x31c41f897d12ee 0x38a0f4c90d1296 0x1c4419f8d590666 0x153c0ce87950042) (w 0x20c0438bf7025e 0x38e29582150a4e 0xd72097c9891211 0x11420cec5991466)))) (q (q (q (w 0x90c31d830f0b02 0x7b609a91690112 0x1d3c19f86c710d1 0x7b42a6879504b6) (w 0x3f3c4bf88d11086 0x132426681350d5a 0x2b6a0f6c4c5098e 0x35f447f801f0d36)) (q (w 0x18ec80d831720f6 0x224444822d0486 0x152c2a9884300f2 0x11a40e58c4917ca) (w 0x7b409a86ad1f9e 0x1c0a48fcd102e 0xe345be41ed8b5e 0x9441748718842b))) (q (q (w 0x415480d85810cee 0xb941bd88430486 0x343468581b90112 0x6ac03c86ad102e) (w 0x4d48c885510ece 0x380a0f6c1ed1f9a 0x3ac412dc2310d82 0x242426688350c6e)) (q (w 0x95475888fe84eb 0x19d412142798c76 0x24542c3846904f2 0x133441a82750d82) (w 0x24742a88909098a 0x9d60c784b90a0a 0x9e214ac7e91211 0x20d44c08279862e))))) (q (q (q (w 0x20ac3608915064a 0x1f5455382950486 0x242428282750b32 0x9d625c891d0aa2) (w 0xd9c01381cf0485 0x1f3437241cf8972 0x20ac35a8243214e 0xa562a883d9026a)) (q (w 0x95431d86192295 0x45a13cc6c104f2 0x207c3ea83810382 0x23544c1886b14b2) (w 0x45a43a789c10d8e 0x90c04490530b1e 0x154409a81b904f2 0x18647da42a3852a))) (w 0x189212ac63b04aa 0x254c12a824304e2 0x1b042a883d90546 0x255852a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,36271648864107700828045351),(2,170160127251583925510346532044369136181270),(3,136352328269855),(5,33),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,102815948431406),(12,170157800778035604002375252347094693044241),(13,132506252435616),(15,16846266539),(16,16617317561419300461217300369379508230),(17,1085463729074856075),(18,9187559514882775859315),(19,9298244509314415820914),(22,193),(23,132503030603822),(24,1085470326144426030),(25,1013415479879073825),(26,13691846803),(27,1139531114798710923),(31,1058448728715944075),(32,2535581007247792759326507889188896),(33,1139547609620979900),(34,1022662088029581465168818470943),(35,36573585072016539659739153),(38,986391134141218973),(41,560805281397808215825753889620395223695392),(43,16980598937),(47,76171477306278366102020238),(48,50180425894265383641185104880162127906),(50,53199119357152700186869899),(51,8781587041621451612299),(54,72845898136035275971076235),(55,309514329630174497402702463008),(59,139103321940141),(69,136355549069409),(70,1085462629361762350),(71,9298240006267967332527),(73,87421510361223),(74,8670987648569691291822),(75,309504657042841293923350167569),(77,932325396946477086),(78,113809185431598),(79,1139514620849135755),(84,8855369496720516964464),(86,71032029719183979239587904),(87,1072086299564922611997035716622),(89,1121528812326428718),(90,41875428490876226608705872226968625199),(93,15975173128199684227086),(94,102815746990194),(95,2292152469458943388017051666980881),(96,1053956124741525550),(97,13577312604388663361575),(98,1292601819042373658),(99,8265123232001669980187),(100,8855491099955487432747),(101,7637740264971633303691),(102,138551015473266),(103,343041848662213785122819237991125008777247),(105,5801308950768269715189291750260767),(107,747788327911460495553596801038),(108,1116995523670524024),(109,1085497266461335697),(113,49370912345997056079308480792805809169713458425670852169766748185),(114,544757697290793403921059741836),(115,16712073369),(116,113811265740846),(117,927837191421452432),(120,61146921975065661993044060364001869858),(121,1121516166399230042),(122,9335174030109292626078),(123,7018293146508572174869041974296602),(124,136129065523966911064279942117222217105422),(126,117110136316040),(128,12987070831176561827872),(131,1139531115805499549),(133,1013431425616298014),(135,136905372401838),(137,139103321710737),(138,8276094665860160089348510792810521),(139,3925101312742167678799194081404364583195639833),(140,4560937971145839686183611232787326504962072601),(141,305334000461830279838701697040744620281898039123197958),(142,41874860400153510006591727773377880090),(144,4169401058206027087886),(145,11142342353119804121105),(148,9298244504369499177074),(151,8855364999164914704442),(153,47688589932264868859384327928994324503),(155,2535581004225145997741678519263246),(156,9335174029559335420073),(157,102815948185714),(162,1126020316788924555),(163,990912328102273183),(164,9335137998015014060238),(174,16778911790),(175,981897978263421043),(176,12550291534),(178,102263642021934),(180,139104932823154),(182,309514329630111447007919161370),(183,9298023791699646570557),(184,1121499123096576135),(187,9335169526511544254579),(188,29319808766378283138105373),(189,123709890879645),(191,70729244407051112283594799),(192,9335124487216131858637),(193,11843372698607374786591),(195,5111711971772808855189187672096916),(198,9150666026732806217774),(200,71939720181065430515179692),(204,102816686530715),(205,11946803343),(206,326709956585018334067782743625183200239648),(208,15771516974),(212,1204338),(213,1445706064028196895),(214,15772016775),(215,8634008573881638199342),(216,1058469621382889586),(217,101166815215730),(218,1139547610023338157),(219,8781460923237484773518),(220,3579082724898160984081),(221,123705595052048),(222,37783211994006760236449824),(223,132506251944093),(224,114859537981668596111482906),(225,71633467020638500919115808),(226,76473450493254742402875598),(227,139104932986994),(228,9298230998518419898483),(229,240188176272882659873069162527),(231,5050916744302259554148733367353375),(232,11946483758),(234,100954161428872561898938382),(236,12550791327),(237,9298240005718076661856),(238,810745251450986635),(239,4612100399624844886045),(241,96217939026059),(242,119860995776627),(243,792727004046802990),(244,41875550200192758055287337254274998303),(245,10588723865274370228250),(246,328068427353321621282853243781718040903711),(247,8634058098081557733406),(248,71335294263840300300902575),(249,8633941019883402027051),(250,8043645193034236928064),(251,106692315775975040398090319),(253,14698135582),(257,166029410197518),(258,14832746610),(259,14228775116),(260,29922832695026112912244742),(261,91819019944070),(262,94018043199622),(263,98416089710726),(264,136905305423989),(265,827016490425869025854142144526),(266,16711590035),(267,8043645209524696244251),(268,981886983817388059),(270,14905419600110310195234),(271,1058442129230061682),(272,95117554827398),(273,99515601338502),(274,34155954793723863614480415),(276,136355549806726),(277,309519165923820841466545692704),(278,9335174030107010637969),(279,9335178533708450144413),(280,16712081577),(284,1324083581899038726),(285,1324114368224616454),(287,131953945624688),(289,1425454),(291,8855085735304879136783),(292,995415378242396298),(294,309514329630138465305336471566),(295,8781460923237484789902),(296,8892389088408227872910),(297,1450153),(298,186345936972616588166074817927844667451173897358278687),(299,111225787599529899735916561),(300,132502896582795),(301,9187564018483678036026),(302,2031835),(303,16711631032),(304,1008911879848075288),(305,117269973917192983598030929),(306,1121528814407262408),(307,15089589791725851959306),(309,12550463602),(310,264949393471234821048244518918),(311,423402998674928286149736914961),(314,338961284868703111311698971911749231706143),(315,1053962721878720659),(316,75264524556531676086157328),(317,75566756115017577067397234),(321,16712106137),(323,626472924402940925382088851629),(324,129204093018158),(326,34155954793723862473629710),(327,16980598874),(328,10469924892),(329,1053944578930204810),(332,11806749435231946006560),(333,43223045924703183296651290),(334,1254486696048898162694),(335,14698537099),(336,8633923006042031358066),(339,76473782453567331419783339),(340,1139543212648005808),(343,16711540905),(345,1135044011469906035),(347,4543735167950942730439379034308634),(348,2398346971400487780369),(350,94902890714776554564698127),(356,76171182144862937689841803),(357,32342160285472444838797343),(358,788221754682327186),(359,16108036264),(360,8634004010904221769771),(363,72543851193608898044100723),(364,9298023808194401697969),(374,623997346519066714166891987078),(379,5111721875293160009187239610023997),(381,4827795380056926136524839566172275),(382,58032387354604975325405231),(384,508963937799495697),(386,2271877479334687806636249575604240),(387,240187873082106984141779345434),(388,6457139642003507781767),(390,16644964464),(393,20771357879775374448641879478292946970),(394,279803768244540444497489870862),(396,1794162),(397,304924906046598412903152962284270470168716),(399,139104395993248),(400,648580475593957425),(402,37782879903088132489469969),(403,1589829498441433167),(404,589312355587743259894876323974),(405,279806791223248854758038175773),(406,1080969475833340048),(408,11585073224685896048666),(410,2535541388329872973888874172645402),(412,123709756268701),(413,12148170866),(414,1121520564580032626),(416,12550824050),(417,12013690994),(418,131953946124400),(419,837768498751094899),(420,9335169526511745761485),(422,1008911880251703329),(423,34155069282443883503108113),(425,76473745654669071034745008),(427,63140865398124028221031242144504447048),(428,128150416794022560659816468),(429,8892402629995918655633),(431,1008911879848984609),(432,9335178533709792256157),(434,1860030631870980113),(435,16175161458),(437,1012672734756945604285812719641),(439,19647258389713345988214801),(451,932341891634405515),(452,1080965626938466416),(455,16040943662),(457,102813934870642),(461,8855419053355559501905),(464,102815008604224),(465,1013429776886120562),(466,7018308004812538888719964559761467),(467,557105359801759038414996586510),(470,98967590600819),(471,1013431426018943090),(485,139104932995150),(493,1049462423068196978),(497,15033327712),(499,1058442131310518414),(501,1134992874849968189),(504,9335178524913632362650),(505,842269349062525062),(506,12550619250),(508,8855419042361449373723),(512,5801323809674264364125649811922976),(513,8993579105),(514,103366643630194),(515,41875550185329618828039415127968317470),(519,626473226745130338876258680988),(520,136901748424839),(521,1013423176594727026),(523,10201333784),(525,9261130278809323151424),(526,5132063720527541265758797792903283),(531,87421711704209),(532,95668250337427),(533,13577312604387119996975),(534,132506251952285),(535,123709890871496),(536,9298240006266692165771),(537,16711491719),(539,19647110820264355939172366),(540,123709823811729),(541,458071970269077539887304269856),(544,9187564047074537840816),(546,1121520017106231398),(547,136905305530482),(548,14228750536),(560,16845856882),(561,264946674421302465400494309390),(562,1071971074416304267),(565,279798327561762288056119066655),(566,75264524673627467636146349),(567,12175328519691929477130),(568,106390084321065885076414496),(571,9335110971468977643707),(573,12987016787981905428497),(575,71939757227697407822217350),(578,9298140900131283918875),(579,139103321661585),(580,8043645193032022056987),(584,12765583798203610259485),(587,87421711687744),(588,71938059978600197192482973),(590,94905288935630121780789279),(591,1008911880117485601),(592,8892393620596902437009),(593,148570637919755583192276615182),(594,1139543211641364653),(596,15973834866),(597,16980467758),(598,132506252443762),(601,623997346519053198425107062919),(602,32644945174223510810738702),(604,1139547609553813618),(605,123708951331019),(606,14698512584),(620,123709018456264),(621,1072086299564918101250582765585),(625,309520072249192106574746091552),(626,11142342363015744405542),(631,123709286916241),(633,1139548708125892746),(634,103366643507314),(635,9187564045973415370897),(637,8892393622246908100753),(638,1116978473857425467),(639,1085491219147604110),(642,1745010),(644,14295392370),(645,16980492402),(647,9150296712870456139806),(648,14698045554),(649,119860995702899),(651,136905574187208),(653,76171551124775457265172594),(657,41875550224943700084874300167228350496),(658,465519862336850895076083253388),(663,279807093454649707523289243680),(665,15200626076826045120544),(667,3394610754722914844686),(668,8855148803294063091727),(669,76473782525632072283291803),(672,34155954789203220348674062),(674,15033589856),(675,16644915306),(689,307039356319764441765379637276),(690,1932131661651771471),(694,139103053766856),(697,623997346519066714172261376202),(699,5111721873477040855380016698351648),(700,1126034062429274226),(704,102266326540403),(706,14228750471),(707,8892168412026620747834),(708,1135030266232520860),(709,1139513521471742109),(710,102816015310986),(711,309512515282083774287235506190),(713,76471457961125669351022706),(714,98967590600806),(720,792352958149339777467081490464),(722,10671595665),(725,16846119026),(726,1917155),(727,1859699),(728,37782916774041237999403034),(729,1085466478256726191),(732,8296297847301297351307029624668192),(734,9150566931048664883227),(744,1058470171944280203),(745,1071953479747092526),(748,16846250098),(751,34156139369243294849949728),(758,1135012671697158205),(759,1139513521673158810),(760,16040960227),(762,1020159315623764066093530308640),(763,8892172915076358291622),(765,111225787599529898595065903),(766,1945642460533882959),(767,1135003322425507954),(774,8781442856053758894095),(775,16980598898),(776,279803768576604373966018437152),(778,1139547610023600335),(783,1085496714558021771),(784,1071971074416402571),(790,1085463728873414795),(792,139104933027954),(793,12987503185538090393632),(803,8782565638935674197615564604915744),(807,134704805331059),(809,1126031863943118895),(812,16443138162),(815,1058449279075852402),(819,6369256037378551627566080588136495),(827,9298289545313575714931),(828,1135044010866016371),(829,15790705694060463783962),(830,15973441650),(832,1121516166331908211),(839,1139547610761887858),(840,12550717554),(841,623987673119747938297005203478),(843,9335178522162302787698),(848,14027440262),(850,138554908246131),(851,1126024165952209010),(856,15973703794),(858,37782510941170765540876302),(863,1135044009322422387),(864,16711590002),(867,16711631001),(868,9298167939323516395550),(870,12550865010),(874,15772278898),(875,102265722650739),(876,1139547610090528882),(880,9298280541412453318771),(882,1558296054712459295),(883,309514329630138468605683499040),(886,837765198001594483),(889,1080987069696835665),(892,9298167922280885215325),(894,37782879876059936313434141),(896,1080984870673580113),(897,16107331696),(898,139103993192562),(900,1135044010866090099),(901,132506252353650),(904,1751918947952836614),(907,36271464338120168576712728),(910,1823976541990764550),(912,15089887040847405711394),(914,5111746643766496111482519551737903),(915,8855491084563197567006),(916,3547451),(917,37783101309053563839307836),(918,14832328819),(919,87421510361227),(920,97318390079534),(921,1058459725644046351),(922,76171514195235423082831987),(923,1504264403250454542),(924,136905305530568),(925,136905372565688),(927,1139547610090455154),(928,1071953479478657070),(929,75564763641458391331954842),(930,9298276030114566709362),(932,1558298803491528733),(933,134155586723954),(938,1747451636638908488),(939,3547423),(941,102815008645234),(943,3186983),(944,1058459725644046478),(945,15973703867),(946,1085496717980950733),(947,37782510941167465194053646),(949,3350823),(950,343044507442738779007729504566237886537760),(951,103366643761266),(952,76171219038350535756062928),(954,3481903),(956,102816686588018),(957,139104932987093),(958,34458075442046894512341010),(959,1139547610761625714),(960,309519165923789312967666040849),(961,4427745561524495081490),(963,9335178530960275210428),(964,3383611),(966,5132063720527541265758797457358963),(967,76473782579658223770624115),(969,136350045986846),(970,1837523629186318408),(971,326708294806515845435940535640251162910752),(976,3547457),(977,711649014735487006),(978,708167596529302768272017711126),(979,80273610948710),(980,9335169526509665362120),(983,36272091640008665385730100),(984,15772377263),(986,14942272545964605792262),(987,15089702383366206349318),(988,3481935),(989,9224435015573008892019),(991,986391685037809803),(992,1139547609687883890),(993,139103388999794),(994,9298280541413057298547),(995,1126036811208368242),(997,255045873156951779398740230154),(998,3514715),(1000,123709756670152),(1001,1116972981198831736),(1004,76171514195235423015723123),(1005,8855364983771751915550),(1006,123709018407069),(1007,1053922586415644778),(1009,12765709902292852367391),(1010,1008911880117420065),(1011,3383655),(1014,123705729720467),(1015,34156139382775536758947882),(1018,33853944816845430664527916),(1019,995415378645074066),(1020,9224358427989453955211),(1021,12147957874),(1022,8781717648759559110798),(1026,15053106169082507141192),(1027,2031731),(1030,14942074387581001416719),(1031,14351832620417824284678),(1033,1794151),(1034,6826083524628901470343),(1035,13825368142),(1036,557139818393957665187208216715),(1037,136353267212366),(1039,3416445),(1040,8781492447333552603182),(1041,75262716622464225555742864),(1044,15100780689),(1045,15772016754),(1046,36574175444396339576037408),(1048,229254349152282),(1049,828750303037988978),(1052,15052993577442018426905),(1060,2170443156859309945195031657848846),(1063,102266259423347),(1067,12483608691),(1073,123709085573234),(1075,1135043460707344498),(1079,932341891634380939),(1080,1139539910891774066),(1082,102815746965618),(1083,37783396411922195417620512),(1084,72845455256518530608226440),(1085,132505379938438),(1087,9335137999664885547210),(1089,343044507239979073989135416893476788502544),(1091,981901280825376883),(1093,9298140911124588765262),(1095,8043708259925788049435),(1103,4746559263987459479714847820873754),(1112,12765628834200219508767),(1115,1085498366912733360),(1117,837749804301860922),(1119,864771402066083904),(1120,139103322218696),(1121,13691846770),(1123,981864992377716826),(1125,1008886590141939808),(1126,123709286916303),(1127,113263120736410),(1131,132506252378321),(1132,13023694083004031041562),(1133,11678310537),(1135,76171514199766512648708300),(1136,626473226929687874697927688392),(1137,9298212975317508284491),(1140,10403004550),(1141,132505379938511),(1143,19647258394225192691089440),(1144,34155991763778153507848224),(1145,11806425149670160719904),(1146,139103053611165),(1150,132506252443860),(1152,102816351092904),(1153,8892312527214696603738),(1160,14020088509750529499165),(1164,136901748498567),(1172,71333560143779537324466315),(1176,98967590625448),(1185,87421711687815),(1191,7464550728467797728579036809797680),(1195,37782916774043986778521632),(1200,104580127104908852632076347),(1204,1085466478256726161),(1212,8855365002463449587776),(1216,132505379938449),(1218,2292152473388468851146452040417306),(1222,9261351021170822717648),(1226,76171587955210463672385722),(1229,116562259992721),(1233,98967590600871),(1236,76473782548146221928120477),(1240,123709823811791),(1245,1071970524325290126),(1246,837765198001520755),(1248,3383583),(1255,10551947470165694996502),(1263,3383599),(1265,981886980193509403),(1267,1080943082252017745),(1273,1458233),(1278,11806425149669892284448),(1280,225322920576877649162462814222),(1281,10551947470165694996494),(1283,11142315338119512449038),(1286,123706803478673),(1288,16644907176),(1289,132503030833198),(1297,7637740263871517638790),(1298,309514328670813196232205615135),(1308,34156139261164601313984526),(1311,3514721),(1314,29319845686888028321480733),(1318,132502896591017),(1321,3383643),(1323,2842939),(1324,3416379),(1327,1134987379708313724),(1331,29319845722916825407553568),(1332,34154552733070276633559054),(1336,76473450479738993235148974),(1337,3547439),(1338,120407194820742),(1340,3514655),(1346,16980492475),(1347,264943047090355745753244368913),(1352,120409073901710),(1354,9799024774),(1355,626468388938715869480406302854),(1356,96217939001483),(1359,113811198828698),(1362,19647258394225192422604814),(1363,3383631),(1365,194069171658766),(1366,3416411),(1371,139104395944111),(1372,1507475),(1376,837755299443515453),(1381,8781492448984833335435),(1382,932347939015483531),(1383,23878056036510077672480790),(1386,95668787273862),(1388,837756402579324955),(1392,3481969),(1394,1135030266030686301),(1397,1080987070167130256),(1400,19647110820272602746191886),(1402,87421711761561),(1403,37783211921949166198521888),(1409,19647258443769736931311642),(1412,11142315338119445266446),(1413,19647258394225192691040270),(1415,132506252443855),(1416,29319845682389375690997777),(1422,16779190318),(1424,1139543212648317098),(1431,1080969473349263407),(1432,14020088508102268911676),(1439,1116998273120706712),(1456,9224362949179656495238),(1457,11946737721),(1461,1126020867819823238),(1462,139103322202320),(1469,309517351501898090115840081937),(1472,18136064199188913963876366),(1478,1139531114798727325),(1479,12416385161),(1484,29319698112917294823981070),(1485,34156139261156903793066016),(1491,1071971074416271499),(1492,3579082731499056005146),(1494,15638052998),(1495,13577312604388663763017),(1499,16980582581),(1501,8892402614602286325936),(1502,87971601727633),(1504,1621361843598065703),(1506,11342651527),(1511,113810125045899),(1513,309517654397557380915957006361),(1514,13577312604388730609711),(1521,1425555),(1522,24181431311140196295327758),(1524,75566497644411818020651146),(1526,1507463),(1530,1562802403186180128),(1533,15906644173),(1541,94904624852840169098043423),(1542,16711467161),(1545,131957033336999),(1551,7600923328665922953231),(1554,16779190507),(1558,15101173963),(1559,2951834853758357159953),(1565,76473782561672416254984396),(1567,4612172457219889520669),(1572,24181431311140196295327761),(1573,981886983818403975),(1581,1878069771875614780),(1583,309514329630174497402702397472),(1586,235851418918938),(1590,11843372707404541820988),(1591,563013731203112989),(1592,414381198799355918),(1593,19647258430245742634549270),(1594,4169450606598088679498),(1595,309514329630138468605683433504),(1599,16980467919),(1603,87971601719431),(1614,34155991687204313848217632),(1624,1558304301117038671),(1629,14020088509751939129436),(1630,190225914232923),(1631,227055325896730),(1632,15973834939),(1639,1058466873409495179),(1640,116560313385109),(1641,113810125045895),(1644,1135043461982617789),(1658,1441253589946597408),(1661,9150512881256066572303),(1669,11806479192865622130720),(1670,11806479192865622065184),(1671,1139539913106481325),(1682,136903493353653),(1684,16980517099),(1685,34155991763780352531103776),(1695,237499880955918),(1696,1445699466152894481),(1697,2810220604971443568826262607629116493948780570),(1699,9187564044322335940742),(1708,123616834470152191827386402),(1711,11806479192865420779552),(1714,117269494144196338226946082),(1715,37781330205425513064038426),(1716,16175161531),(1726,1085463728873414798),(1727,309514329630133965006056054801),(1732,194069977063498),(1736,10738720903),(1739,94905289007702009469853725),(1741,932341339932188702),(1742,1589821252104052765),(1743,19647258443765338347929626),(1744,16711565465),(1745,71939720181062681064857742),(1747,309519165923712737481087778833),(1748,8781438389294415822982),(1753,1135039063399309484),(1759,594283158208386356740013293710),(1760,3394610769566388969494),(1761,8781587041621451587723),(1763,16175194339),(1767,16175161563),(1769,96718677547955175890878481),(1775,136904030462136),(1780,711647911263723535),(1781,927828394320977935),(1782,34458075464564892649193495),(1788,12322934001327489499150),(1789,7600923336362504347663),(1795,96218006151303),(1797,102816686661770),(1802,810742502202261534),(1803,309519165923762285324668370958),(1808,7084337941660231131200),(1814,932346289680801930),(1815,71937949244090909535092874),(1816,1139547061341249709),(1819,833262149740863630),(1820,9298172442926029996188),(1826,12802333154119516422170),(1834,1504261105521393743),(1835,12322906976431257542670),(1836,87971601817747),(1837,102815075917971),(1839,96217939001479),(1842,87420973490319),(1844,10671571079),(1846,981870487519322139),(1847,9298172442926768193692),(1849,2957607),(1859,8892141388779454971934),(1862,1071986469458493610),(1866,12987016787981905813536),(1872,10604142622),(1879,12765628834750780792858),(1880,9187564047073665196177),(1883,9298140884736309698590),(1885,8043694749126906568850),(1893,102816350814342),(1898,1080981022584717456),(1905,16980467887),(1915,12987016787981637378080),(1927,27808651491857247890653210),(1929,309519165923789313519502458912),(1933,87421711687819),(1934,101165808476307),(1936,788217906391654539),(1939,76473450479738993033724076),(1942,101166815002762),(1956,139104395681967),(1959,62871780364736984255660168),(1966,124806650757288),(1975,309519165923789306371401580573),(1980,842272647530389643),(1983,101167016517767),(1994,12349202567),(1999,12322861933837510909966),(2002,1139513522210095258),(2007,9224218816400804126867),(2009,16644177936),(2012,80273610948723),(2013,14630674522),(2015,86441553675605619815735313),(2018,101164868780166),(2020,136905372401833),(2021,8265123242997524987979),(2022,12483190842),(2023,15704416362),(2028,16175194158),(2032,1008905284121591904),(2034,136354475171936),(2041,111234162421339913628229664),(2055,8892402629996791070865),(2061,16779190447),(2062,106390084321065885076029457),(2070,1085497268340654256),(2074,15385147560759608696863),(2076,11585037196439035723823),(2079,6368958896100940945220405467365416),(2083,455589439917763151975300726815),(2086,12349489191),(2089,86441553765684210439553055),(2093,11142306355109513519118),(2108,10551893420373096783894),(2109,1071952929924194446),(2117,23878683284360327426474001),(2119,279807093454708262015361998880),(2123,9298140877039728304144),(2125,279803768724178326555694850080),(2140,264946673867810079443064709137),(2153,16644833376),(2158,8855491110951476633678),(2160,16644292638),(2163,9298212975316300472413),(2166,16644571200),(2177,10551803340134145040398),(2189,1121523863047831731),(2192,7600896314764337471503),(2203,981883686357368922),(2211,12885844032),(2226,16644685902),(2234,16644522042),(2238,12349407279),(2239,11946475567),(2242,136349106462736),(2246,1360019),(2248,16912449651),(2250,9298212957725321977899),(2254,16107069552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95426288d90b31 0x73c1ec85510a0a 0x1c0f68275026a 0x230a0f6cfbb039f) (w 0x40b4331861d0bae 0xcec82642558c6e 0x9541728903154a 0x133441e8eb101e6)) (q (w 0x90c0448637098a 0x2bc69f40f39056 0x260441e42758112 0x9d417282f104aa) (w 0x25244af850501e6 0x242c25c896d07b2 0x9e2079c82b0486 0x9e214ac4c5099a))) (q (q (w 0x862151c83d1302 0x3fc617811f030e 0xa5415180b903fe 0x1c360818f0d8e) (w 0x43e1bd810e81ff 0x8dc14e87b70235 0x65458480df0262 0x1e644e089df0f4a)) (q (w 0x4040878d0b144a 0x2c2c17386470fc2 0x3fc121808904e2 0x258c00085050352) (w 0xf644a4895f118a 0x259448584b912da 0x73c00381ed01e6 0x1c5c229845081e7)))) (q (q (q (w 0x4642087c02101ff 0xbcc029411b9dc6 0x2704356919d11a2 0x26148ce4187a0a6) (w 0x90c08d83d90aa2 0x3f3409a86af030e 0x294c458411b902e 0x3bdc07180fe839f)) (q (w 0x15342a781cf0faa 0x234426584690396 0x1ab48ce8fcf12fe 0x1c7e681350d5e) (w 0x205a071c581102e 0x3f340718243030e 0x3cc00386af0236 0xbcc14640e39f76))) (q (q (w 0x245c484818f2242 0x244c09781a101ff 0x61e0b489ac8237 0x132c179828d00a5) (w 0x1ad43ba8203030e 0x414c04487531382 0x60c68641878d5e 0xbcc0b4895b0307)) (q (w 0x20ac121818712aa 0x3cc003811b0002 0x17040fb411b81c6 0x24742a8822b0b32) (w 0x4bc48a800102d2 0x4be4898909122e 0x1f5477b810f0d25 0x17fc4728993039e))))) (q (q (q (q (w 0x15342a78083010e 0x26b426581cb17ca 0x43e09a89a711c6 0x4d40c78e450749) (w 0x43c1ec8551130a 0x4bc09a86af02d2 0x1ee40ea410f8002 0x90c82980890ea6)) (q (w 0x1272087c12f021e 0x1ca468589cf1bda 0xbfc17c87a10eae 0x43745988957104e) (w 0x25344ad888b07b2 0x43c0b4895312aa 0x1c08d812f0002 0x93a087c0e301e6))) (q (q (w 0x68208dc3e720f6 0xe6c4a48967044a 0xd543d7412f92c6 0x1e643758ff31a16) (w 0x1d4c4e0881f15c2 0xf640cb8aab0e9e 0x1f9c2f385c6830f 0x31d440588010c8e)) (q (w 0x1da42e68baf0472 0x894407871d0eaa 0x4c45cd82f905fe 0x3fcc38b4197825a) (w 0x61c5558801020a 0x21c1098121154e 0xf640f58192810f 0x114c5f684508243)))) (q (q (q (w 0x8443087170732 0x65451f80831dee 0x65c09081eb0cf6 0x18242ae8559010e) (w 0x5a44b683d9033a 0x259c48586af0002 0x23144af839b1292 0x1c097896512c6)) (q (w 0x20e07980e3021e 0xadc172898104a9 0x12e44be83d91a1a 0x10044e087990a0a) (w 0x63c1f1882b0486 0x31c4a5890d000e 0xe340d940878106 0x18fc1f3907b1fc2))) (q (q (w 0x1004501824300f2 0x25f40f480050266 0x25dc356800102d2 0x1c0c785e3010e) (w 0x252c4b78973121a 0x22c2002c08312ba 0xf64043c67b0f9a 0x252c000816912fa)) (q (w 0x144ba83e312ba 0x1c041890d018e 0x15b42eb8352800b 0x3c9c15282a88107) (w 0x3e2071ca711642 0x25fc468888915b2 0x15d435680f3831e 0x10c4d440f98a96)))))) (q (q (q (q (q (w 0x10e36883d11582 0x16543d383971efd 0x8bc1168145068e 0x2b64251410f8da2) (w 0x422c421810f1112 0x1ab4044818f0086 0x16bc0718fcf04e2 0x210a021cab70486)) (q (w 0xd842508ac12116 0x8c45db85950c52 0x3f3c13880430bae 0x38c12186d10d5a) (w 0x143407c8ab70b5e 0x2adc12180891f9a 0x7c1ad4043800e 0x210c3d3862d062e))) (q (q (w 0xda466840e38c76 0x52c0358189030a 0x3cc2b0888880d7 0x2e40ff806a81f3) (w 0x1e9c28180e30892 0x38c03e80f880d7 0x140c0c7899f00d6 0x1604363853f0d5a)) (q (w 0xacc2868fcd2036 0x1ae00380050086 0x1bb436b88db01a1 0xb9422480711302) (w 0x3e48458b0b1086 0x3f3c4cf827107b2 0x11243b2850d0d5a 0x2242d782b30a06)))) (q (q (q (w 0x3f34003806b0486 0x3ca021c0050086 0x3a52035c54b0aea 0x462038c4cb1556) (w 0x2e644e088390f32 0x222456c91031702 0x23840a2848f1582 0x1b44468897f031e)) (q (w 0xd6410440b980d6 0xf4417f82f90cda 0x1ee40828111021a 0xc540c58a39096a) (w 0x119c027849b1bf2 0x4b456c85490ac6 0x14c40c7811f024a 0xf426586ad12fe))) (q (q (w 0xcc46ac40e38a2a 0x296402987950ac6 0x2f943a789c10926 0x3bdc28a80e3032a) (w 0x114c61d8aab0cfe 0x1ac03880b9087a 0x140c6d0886919a2 0x1b8c3688bb7068e)) (q (w 0x23444bf85310d5e 0x17447e7919d0996 0x16bc35685810f4e 0x1c628186e080d7) (w 0x21a4342837d0379 0x114c40280251ab2 0x18245cd8f1300e2 0x1ac012c99f07b2))))) (q (q (q (q (w 0x467426588d112fe 0x16043d385d11f9e 0x1ae2d7850d0d5a 0x3a545608ad911b1) (w 0xb6a038c54b0aea 0x62c02d809f047a 0x1b440a580630a92 0x1942818cd103fa)) (q (w 0xd1c0ee80111b42 0x1e9c8ce8bb700e2 0x9415786ad0b02 0x1ac03c807d1086) (w 0x16043d385d11f9e 0x3f342d78007031e 0x23444bf80050a1a 0x10c8ce84cb0d5a))) (q (q (w 0x4c4249846e804b 0x281c6fc87b31d2a 0x2a9c02287e1032a 0x14c05789c113be) (w 0x94121808905e6 0x1ab48ce897f11a2 0x3f3429880070d5e 0x9640b80050086)) (q (w 0xc62021c63f0235 0xc641f18005004a 0x19ac0ef4005800a 0x230a012cc6f0aae) (w 0x1c2c1d1405b8896 0x19680e899e80c7 0x1ae3d7821b0fe9 0x20d448e901d122d)))) (q (q (q (w 0x1ec412140719216 0xbd403f905a813f 0x10fc33c40b98602 0x6c71c810a81c7) (w 0x1dc207cc42d0b46 0x139c3e8859f0bae 0x8f4121410d8c72 0x46613e8242821f)) (q (w 0x90a08dc2410485 0xaec05840a5814a 0x48618882428163 0x90a092c2e30485) (w 0x264121412d850a 0x4be16982428133 0x90a05bc2bb016d 0x2ac12140a38146))) (q (q (w 0x4c615d86428157 0x90a099c6410485 0x2b34121414585aa 0x61615d8ad48297) (w 0x90a0c3c2bb1379 0xaec376418f9b52 0x6767188242832f 0x90a0d9ce870485)) (q (w 0x388412141bd9c5e 0x75640a8242839f 0x90a0efce370485 0x2a7c12141e99b36) (w 0x7b6796824283d7 0x351a0fbce2d0485 0x35f412142038576 0x84e7a782428413))))))) (q (q (q (q (q (q (w 0x90a10dca0d0485 0x7c412142259f5e 0x8ae15d884e83e3 0x252116c2bb0851) (w 0x293412140958576 0x8de2188242845f 0x90a11cc3290485 0xaec54b423d9532)) (q (w 0x95655b82428483 0x236a12cc2590485 0xaec5f4427d8576 0x9461288242850b) (w 0x2f8a0cdc2bb0335 0x382c121429d8576 0x93e12782428547 0x90a075c2bb01d5))) (q (q (w 0x126412140238046 0xaa61a28242854b 0x90a13bc2bb04ed 0x32c12142ab8ff2) (w 0xac630f82428197 0x90a163c86f0485 0x17dc12141918322 0xb56565824285a7)) (q (w 0x90a150c2bb0541 0x3c8412142db8b66 0x23e047824285bb 0x90a16fce5f0485) (w 0xbec12140d981b2 0xb8e7a4824285c3 0x1632174c5930485 0xfcc12142bb8576)))) (q (q (q (w 0xb36166824285eb 0x90a0eec1dd0485 0x288c12142f9870e 0x7660ec824285f7) (w 0x90a0f1c1e30485 0xc2412142ff9b46 0xbde17b82428603 0x90a013c0270485)) (q (w 0x6dc12143098bfe 0xc2e7038242836f 0x90a0d6c1ad0485 0x2a41214295852a) (w 0x10e02182428153 0x90a157c2af0485 0x36c121427984f2 0x87e10f824281b7))) (q (q (w 0x210a121cbf51d5d 0x8140b4430f89f2 0x112c3bd8448840b 0x12cc2b9847e8623) (w 0x1f1218ac6db08fa 0xc5e2d385a30d7e 0x1982191c4b10795 0x187426e847303e2)) (q (w 0x1e642fa41f18c6e 0x1fd41ab43298f12 0xcfe15984bc8663 0x16414482e1058d) (w 0xa26460859e80b3 0x22920a8c15103d5 0x3c2163c02d080e 0x1a3a078c60907d2))))) (q (q (q (q (w 0x1e7c3038a3f0c66 0x423a170c8f30a5e 0x1f043bf854b0c0e 0x22bc45082e107a2) (w 0x3122170c89d114a 0x22d44ad884d11c6 0x7aa1a2c8b5090a 0x11b21a3c0ab05fe)) (q (w 0xd4e7ec834b9426 0x3a40de832d036d 0x74c09e82fb0236 0x2ac0d18133005a) (w 0x6bc45240e983d6 0x6be01680071166 0x682074c1e301d1 0x30411441b7900e))) (q (q (w 0xb942e941bd836e 0x4c03c8d0d0232 0x154410a87670356 0x267c45589630f4e) (w 0xb435689131256 0xc5422784ab055e 0x12ac11b85af0266 0x80208cc3e3037a)) (q (w 0x7dc1cc838d0086 0x12ac0d180e9046e 0x6f401681190156 0x266c39882128087) (w 0x23d403a80e503fe 0xc44363803b0886 0xabc227802d0896 0x11ea03ac40d176e)))) (q (q (q (w 0x1e411c88431b3a 0x7f4444855301e6 0x25cc455859500ea 0x1ab402b89131256) (w 0x2edc387828f233a 0xabc2278133005a 0x14340c74057837a 0x113c0998075853e)) (q (w 0x369a079c1330392 0x3cc04e884313ce 0x244c495899f12e6 0x15c7e7919d0d5a) (w 0x84a02bc043005a 0x804398899b00e6 0x68c07484430076 0xb418886c70896))) (q (q (w 0x2ac5db824f089e 0x63a079c133055e 0x2ac099829f02a2 0x3cc0a8c1c90233) (w 0x4cc021844f00ae 0x15e0d08043837a 0x4cc14f8511031d 0x7743c0883481e7)) (q (w 0xbe40c841c985ca 0x72448541d38266 0x245448b891d121a 0x2b9452288928393) (w 0x7fc07d82068427 0x72c2a581890316 0x119c75d804f08ea 0x304c88d404f805a)))))) (q (q (q (q (q (w 0x3ee6d0839906ee 0x129c07d81ff01c9 0x130c6df8aeb0a02 0x135c109804f1376) (w 0xb449a896d109a 0x20dc3c08922809f 0x95c41e40e5925a 0x294c57087e312ca)) (q (w 0x39468687990f3a 0x13e163802d009e 0xcd46b385e512ad 0x259c4d683f90aa2) (w 0xb4027892f1342 0x99c20b404f858e 0x12542aa879518e6 0x255c26a837b0732))) (q (q (w 0x20fc1ec90471736 0x25740ed897d018e 0x24944bb88c912de 0x77416381c9009e) (w 0xf40e982e505b2 0x142c01681a9031e 0x113c07986c10266 0x13e0de804300ae)) (q (w 0x5202bc1a91175 0x231c52f88cb026e 0x28c04e80790152 0x1ac416380570352) (w 0x142c027809d0146 0x560218133089e 0x112c06580fb0401 0x69417d81a301d2)))) (q (q (q (w 0x113c055802d0352 0x560de8043002a 0x52021c1ab1a19 0x141c37040158016) (w 0x8dc7dc804f8896 0x12a40d688070956 0x6d40e940a98266 0x130c616815d09e6)) (q (w 0x545db8615049e 0x19da072c1330152 0x30409980e500ea 0x1d60ae82af0152) (w 0x39622586150511 0x3ee2074c807002a 0x3a433b850d0146 0x304403815d00ea))) (q (q (w 0x1c87040758152 0x188440c40e9805a 0x63c4d888cd0892 0x3040d484470896) (w 0x5407480750152 0x2d8c2c740f38266 0x22fc107820b01f7 0x231c0f488bb14be)) (q (w 0x142c060802d0352 0x1e4099870f0b56 0x2a407981378146 0x218c23240f380ea) (w 0x3cc09981a905f6 0x2a400a80c100ea 0x1c3c940158016 0x34942244075805a))))) (q (q (q (q (w 0x9441c680a98566 0x5415781f101e7 0xacc01a41898956 0x62405188bb006b) (w 0x1d40f884ab089e 0x12ac0794189802a 0x3ec46340f383e2 0x22fc107820b14be)) (q (w 0x1e4227803503d2 0x12ac00a802d0146 0xabc0798dcf03e2 0x3ee0c4801500ea) (w 0x5407ac02d01e9 0x3047dc418980ea 0x3ec0c48677053e 0x4a07dc015163a))) (q (q (w 0x110c26e8353042a 0x62415780fb006a 0x5203ac01500ea 0x3f410040fb82ee) (w 0x694065813f0072 0xe622480ab0346 0xe2c09e82090401 0xe40fb82fb0526)) (q (w 0x68c1a3810f1346 0x4cc01681a50896 0x1ea406080ab002a 0xe600a819d0896) (w 0x197438786f5161d 0xd2424582591422 0x46401c84e709fe 0x5409980fb0182)))) (q (q (q (w 0x16201cc0750156 0x113c47440598266 0x16603a81eb00b2 0xe402c80c102a1) (w 0x19da01cc0750266 0xabc08c80f30796 0x2ac01c844f163a 0xe600a84b100ea)) (q (w 0x6bc02f81a903d1 0x142c01680070daa 0x16609980150072 0x9640088a1303a5) (w 0x6a40c74075802a 0x2cc00940f38266 0x1b0428488eb06a6 0x1d409b80f28167))) (q (q (w 0x16422781a10d82 0x32c10040598072 0x6943fd81a303c6 0x17c07980750156) (w 0x142c01686d50182 0x2ae0558133002a 0x68417d86c100e9 0x164055844f0166)) (q (w 0x5600580150072 0x24c01cc9431895 0x1d601690ec80b3 0x24e54a834322fd) (w 0x201c04581b121a5 0x28404940ab889e 0x3a440380ab014e 0xb40f94093802a)))))))) (q (q (q (q (q (q (q (w 0x4fc27e8d9e8143 0x6a454a8bcf023e 0xc348ba82f304e2 0x1d42a3880701d2) (w 0x2c22780150126 0x232c78d88848127 0x137402d40a786be 0x201c0d48a9508ca)) (q (w 0x113c07480930c72 0x154419483b28127 0x2ce01691468157 0x18f404981810621) (w 0x60c4cf40c18b5e 0x467435682f312c6 0xf8c00a85af012a 0x3f3405980c11d42))) (q (q (w 0xa7c28688ba8183 0x26ec46140cb889e 0x2bc3f0807081e7 0xbcc48780790122) (w 0x540168905122e 0x137c00c883480e3 0x1c426180f3098a 0x243c45c863d0902)) (q (w 0x242c00a802d120a 0x1c140658057123a 0x304227889b121a 0x15e1cb81388033) (w 0xbb2038c0c10e09 0x1764227829f0a22 0x1d8402d40cb8c7a 0x2b40628fbf106e)))) (q (q (q (w 0x249449a82171246 0x2b600a802d113a 0x1802062c0c100b5 0x1d843fe884d04de) (w 0x3ce23984430c7a 0x1dd430380c30585 0x9a440587531d1a 0x1e450080af1406)) (q (w 0x267c4c9896d01e6 0xbcc239863d116a 0x180413481228187 0x18f43b087fd107a) (w 0x177a079c4730886 0x9a42e18e8d0c0e 0x3cc03c8b0b154a 0x176431e903512c6))) (q (q (w 0x277c3cd83d908e6 0x3ce1798d0d0f32 0x101c3b081a90135 0x1764061802d01e6) (w 0x1ccc15b409b802a 0x22944ae80c71406 0x34343cc89c10136 0xb417980c307b2)) (q (w 0x32c00a80ad0bb2 0x314060801900e2 0x1e43b085388137 0x25dc4d689670d6a) (w 0x2b4062809b115e 0x30400c80710196 0x24c0728019802a 0xdbc274884280e3))))) (q (q (q (q (w 0x278c3e283d90b3e 0x24c356844b133e 0x25403880b31f9a 0x3a8400c80150b5e) (w 0x66005863d0952 0x113c356850d0f4d 0x1044cf4071853e 0x3f3c35685768137)) (q (w 0x2ea4131859a815b 0x273c08180210e22 0x1e643cf89c1147e 0x29641998c0a8043) (w 0x18410e8773101a 0xf5401089fd0702 0x367c042808107a6 0x278c5008869091e))) (q (q (w 0x23444bf897312c6 0xbcc13880e70622 0x24c8ce8fcf0d5a 0x2cc7e680150032) (w 0x4672010cea100e2 0x6400a80b3015a 0x204c3d340218042 0x186227829f0a22)) (q (w 0x840e340818042 0xbbc10e40ad8126 0x1f2c58482bf101a 0x1b9452b86668183) (w 0xb4491890501be 0xb449189051b82 0x30441887728187 0x16c41ef83dd0186)))) (q (q (q (w 0x2b449a86090aa2 0x248c0d488bf007a 0x24b40508925042e 0x22f4493892f1256) (w 0x54227802d120a 0x30e00c80210102 0x1fba062c1c70125 0xbcc27285c30b8a)) (q (w 0x32e1ab8596818f 0x134c2688a3f103e 0x192469588091006 0x2143da8cbe81e7) (w 0x207429980ca810b 0x21406b40cb8faa 0x173410e80cb13be 0xf9407985c30b9e))) (q (q (w 0x18242a8852307d2 0x242c17980c5123a 0x245448b8913121a 0x1abc01688b9121e) (w 0x2592042c0150126 0x25d44d390e70086 0x2ab42a686e48087 0x64c269874f0f2a)) (q (w 0x21cc41c810311e2 0x170c11a8721181a 0x1394060860b0466 0x264c472803d018e) (w 0x61201ec2f304e2 0xdec1ba877d048a 0x273c4fe832f01be 0x296453c8799076a)))))) (q (q (q (q (q (w 0xf43b9877713be 0x25b46cf83d307aa 0x24c22784851326 0xf600a827105e6) (w 0xf642db84e312bd 0xb43b6803d0082 0x6a400a82f3089e 0xf44bf809a807b)) (q (w 0x2b40218271019e 0x30c042801505e6 0xf600c80210102 0x26b4021c3d90155) (w 0x3244b383f9038e 0x30c042803d12ee 0x6404980150102 0x71c45a403d8042))) (q (q (w 0x22bc45288ad0082 0xf444d88a7113a 0x64049802d0042 0xd440784021802a) (w 0x840728092807b 0x112c39c86e08083 0x184020c0410126 0x5ec2f685b080c3)) (q (w 0x182422389b10a96 0x24b40508935042e 0x540168905125e 0x640108041038e) (w 0x4652040c0610126 0x23cc6cf879b18b6 0x19fc2f682190a46 0x26c428b854b02f6)))) (q (q (q (w 0x24c01684470896 0x1040e3801505e6 0x18404980190042 0x19fc48840858102) (w 0x145c2a5888d103a 0x112c4d888290f12 0xf6422388470766 0xfe44b389ad2172)) (q (w 0x21448b80c91342 0x71c00a80610102 0x24c00c80210082 0x8ec7398bc08043) (w 0x92c22b801d0b86 0x177c5cd8b0b11de 0x71c45a872707b2 0x22b417982710082))) (q (q (w 0x8444d889d115e 0x6404986af005a 0x464200cc00b002a 0x7604980190646) (w 0x6ac19482bd1a19 0x25cc4b185510ece 0x2cc1ec86ad13c6 0x5404a8fcd003a)) (q (w 0x6200ec5af0126 0x10a010c09301ea 0x278c4b9896304e2 0x1ab47e78913133e) (w 0x7401080710166 0x16a00ec093002a 0x176400c804184f6 0x237a02dc01d0087))))) (q (q (q (q (w 0x1b1c18d40618a0a 0x11b403682d90b12 0x2e9c261804904b6 0x110c26e806708ea) (w 0xb40d488bb00c2 0x8418c86c1089e 0x24c02d801d0c72 0x19c426406d8032)) (q (w 0x25b452f89a72172 0x1ec29b4071926a 0x22fc2a88067106e 0x1c449282171246) (w 0x1b40d4806109ba 0x74010805b0632 0x24c22780190c72 0x2c2a040c02d002a))) (q (q (w 0x11b441e82e500f6 0x231c89b827100ce 0x1374221863912ca 0x1f7c033889e810b) (w 0xb945dd84c2812b 0x9c45c08d6700f2 0xf6426e8639012a 0x4d411880848137)) (q (w 0x1c404083d90136 0x1b40d4806109ba 0x8402d83190d82 0x54049844f005a) (w 0x7600e80190c72 0x1764020405b9d42 0x2c2a020c01900b6 0x20bc26182f100f2)))) (q (q (q (w 0x23ac3d1806708ea 0xf6428281a900c2 0x9c402d8021116a 0x542278041115a) (w 0x226c04980190c72 0x7600e802d113a 0x12c43e883cb0565 0x1f74444404189ce)) (q (w 0x258c4cf82b3004a 0x139c0728fcd0d5a 0x24c00c801d0082 0x19c15c88348083) (w 0x1f7445d85ed0432 0x24140d480610896 0x434273844f005a 0x8400e80930086))) (q (q (w 0x6431c80150082 0xb9414d809480b7 0x22dc2f6821909fe 0x18422587dd185a) (w 0x43402d81a90b3e 0x113c01680210086 0x139c0498639002a 0x860208019003a)) (q (w 0x842cf844b0215 0x2c00e801909ce 0x113c11580148033 0x18426e8464803b) (w 0x113c31c81a9152a 0x45fc32c85168043 0x5400e844f0896 0x1b5401040158126))))))) (q (q (q (q (q (q (w 0x5431c801d0a16 0x3a8200ac0930032 0x2cc00a802d000a 0x81200ec1a10033) (w 0xc644914021802a 0x1c0108935049a 0x227449289791bf6 0x5400e802d120a)) (q (w 0xc6445140418032 0x3a417088b518ee 0x22bc45284cb05e6 0x104002889b1142) (w 0x54016801d0032 0x85c2318922803b 0x10601680151242 0xc6449185510595))) (q (q (w 0x24b44bc8021126a 0x144828921124a 0x5400e802d000e 0x10e87080078032) (w 0x3c4c02dc3190d91 0x10c10288b507b2 0x228445788a5115a 0xb4003889b113a)) (q (w 0x1e00c8015003a 0xb3c25580e308a1 0x5940c682af002a 0x763688b6a8033) (w 0x2a9c2d2832100a5 0xcac4688e550522 0x29d4166404392c6 0x10c48940538a1a)))) (q (q (q (w 0x1bcc40b86ad1f9e 0x57c07681a50132 0x1abc059885700a6 0x59400a8019031a) (w 0x14c0af4019800e 0x10e00a81650dae 0x1c00c80538e06 0x642a280428033)) (q (w 0xac36b4019800e 0x19e14e818700c3 0x1b6368856d16c1 0x1c600a82d11211) (w 0x28fc74a89611211 0x23cc3cc879f14a6 0x540168ae50bda 0x6603380188103))) (q (q (w 0x1e47328b2f0175 0x24b4193901c810b 0x1f04491821f0612 0x5cc0a18837152a) (w 0x248424b81e302ea 0x6a40e781a3034a 0xc62049c02d002a 0x294c3a440958032)) (q (w 0x248c0fa8e950faa 0x1d4049887d012a 0x25e44908905000e 0x24e00c802d002a) (w 0x2cfc1d4829303bd 0x7440f6833b03aa 0x2405282df043e 0x25601681a90116))))) (q (q (q (q (w 0x8f204dc0a5043d 0x3da050ca95197a 0x28416f809b023e 0x154474a87d514a6) (w 0x54484891d1216 0x3a544a440ab8352 0x19ec3e68a3f0142 0x78c0b7811f15ca)) (q (w 0x540168a95047a 0xf641bd8b02815b 0xc240f6811f065e 0x2b400482df03a2) (w 0xc6400081690156 0x25404980150352 0x692049c0070032 0xa3403c8cfb0072))) (q (q (w 0x4594265882d133a 0x22c03a82f30632 0x5404980070032 0x125c24488308073) (w 0x1f5c53980b9106e 0x24d42a88e950fc2 0x24ac18c89230042 0x1c01689051242)) (q (w 0xe400c8093002a 0x252463b895a80eb 0x258a045c0151212 0x2ec14687e100ca) (w 0x1bcc441808b00fe 0xc6410280810b4a 0xb401c807505e6 0x540498019000e)))) (q (q (q (w 0x1c00c80948073 0x1d600c81a080cb 0x7b452980090141 0x1b9c2cc837b0faa) (w 0x391424840818aa2 0x16940d2888d023e 0xf6404086f30132 0x259c0b48469135a)) (q (w 0x255438183190002 0x1c48b802d125e 0x268400a80650032 0xc32032c03900ea) (w 0x2cbc63b40758072 0xb449780150de6 0x1960328039122e 0x22340958c650cf5))) (q (q (w 0x259c2a880650b4a 0x1d410289ad07b2 0x245c00a8019000e 0xc640168039125e) (w 0x55439740398032 0x22142d2879680cb 0x25d40ed8fcb187e 0x25740b4897d0342)) (q (w 0x434c18c89770002 0x540168925121a 0x1d600c8039000e 0x312a040c03921a5) (w 0xec4197917f0632 0x169473281a5023e 0x277c3c480b9107e 0x25f41ec8d0d0f32)))))) (q (q (q (q (q (w 0x252c4868205053a 0x25cc00c8007002a 0x24944bb807505e6 0x1e040802d0072) (w 0x114422d8b6d0cf1 0x59415782cf0a06 0x660038015100e 0x15fc3728ac11c89)) (q (w 0x116c33c859f0a96 0xb3c0af8507110e 0xb44958007002a 0xe64f189631226) (w 0xf64444834f0375 0xe44554075804a 0xabc0b280190d5a 0x133c2b24039900e))) (q (q (w 0x2b0442180ed0cf6 0x10c3f6821b1cda 0x1ab4495891312a2 0x54003802d0032) (w 0x6601c80530072 0x421c40398632 0x1f40204053888e 0x22744908837125a)) (q (w 0x385a020c015005a 0x20d448a830300fa 0x5444d89091216 0x20ec6d389528103) (w 0x211409a80868117 0x21e1ec882f107a 0x369c6868d411159 0x20404580870606)))) (q (q (q (w 0x5a438083450082 0x68400a800100a6 0x3a401c8019000e 0x14c12383a68103) (w 0x26841fc896712aa 0x3a40d08081115e 0xe400c8015000e 0xb741858a948103)) (q (w 0x2a52043c1d70fda 0x21c0b1808b85be 0x20600380810072 0x21e00086a10b3d) (w 0x6401c80150012 0x6a40404039800e 0x1b2a00cc0190072 0xd942e487990532))) (q (q (w 0x13bc40588430c9a 0xbcc2628503015e 0x25fc222859f0112 0x467440b88ab1256) (w 0x1c01688070d5a 0x3fa01cc019002a 0x24244898835099e 0x6400a89171136)) (q (w 0xe601c83188103 0xb448280d31139 0x2e441b4093802a 0x1ab43a9877500a6) (w 0x24bc490892b0126 0x6400a8007005a 0x221a04ac0e90072 0xdec3bd86cb08ba))))) (q (q (q (q (w 0x1d40448437133e 0x244c4b189e305e6 0x54356919d102e 0x20203ac0070032) (w 0xe4003801500a6 0x14a040c09501d2 0x25403a8007002a 0x47204cc03901d2)) (q (w 0x267a050c015111e 0xa344f18843012e 0x438081690142 0x3a404a80750102) (w 0x37ac0168b2f0072 0x20600a80190132 0x2044c3827512a9 0x1d400a80010e02))) (q (q (w 0x2cbc01c80e9012a 0x1d601680190132 0x14c3808deb0519 0x22bc35682f30002) (w 0x25403a88ab1142 0x54003803901d2 0x8b45de40398032 0x1c00c803903c2)) (q (w 0xa74030815e80eb 0x307c2a04061802a 0x24bc490892b106e 0x2060168b2f002a) (w 0x39a42d181d71895 0x1ab418c8001010e 0x1842094087802a 0xe400c81d70672)))) (q (q (q (w 0x1cda030c015000e 0x2b044798799154e 0x210c03f808100c2 0xe4043895100ea) (w 0x266400c8015000e 0x1e01c8007010e 0x68c78e80511f89 0x29a00cc399033e)) (q (w 0x59c2138497039a 0x321c00c8261093e 0x65c4194019834e 0x4fc1cc81a303da) (w 0x1f941af8e5915ea 0x660d3802d0032 0x12003c00b000d 0x3a2002c015005a))) (q (q (w 0x3f248be40398d8e 0x260413c40618732 0xa5410b81b90082 0x68428285ab0836) (w 0x24944958b1d0d5a 0x3a400a802d1242 0x1c22020c005000e 0xebc2bf80758bae)) (q (w 0x1c00a859f09b2 0xbc5fd900e8103 0x6c12a81f9067e 0x3a40038fd9005a) (w 0x25618c80628037 0x6c19f84ed0101 0x6e074800704aa 0xe344cb82b10021))))))))) (q (q (q (q (q (q (q (q (w 0x141c39d83a70f4e 0x210c46b84ed00fa 0x1c11888290102 0xbc314900e80fb) (w 0xc7c5db81f90b2a 0x1f44448025133e 0x244c00d896313c6 0xb440b86ad02ca)) (q (w 0x8c47ec8039002a 0x254003804101d2 0x6e0208007002a 0x1401688131255) (w 0x13242938330804b 0x1f542cb81c1098e 0x15441268a59103e 0x248c3a789c105fa))) (q (q (w 0x24d40128093042e 0x1c32286ad040a 0x248449389050d5e 0xe442d8dfb124a) (w 0x5400d80051256 0x1d2002c02d01d2 0x235c47e84d90ad2 0x9600380150a06)) (q (w 0x267c26c8dd3061d 0x1e6431b81c50566 0x414c1d389c1132e 0x244c012896313c6) (w 0x205c35680891256 0x1c00a802d0b5e 0x6c00380e9012a 0x3e7a002c005002a)))) (q (q (q (w 0xc143238aa70c1a 0x1f843ea838106fa 0x16643738c77052e 0x228c0d9819107b2) (w 0x1b040138eb7052a 0x81428286b103de 0x226c32286ad0342 0xb444e88a7112a)) (q (w 0x3f6445580151142 0x3a400386c710a2 0x2654256401b800a 0x540d08319040a) (w 0x22943568007163a 0x1445580e90036 0x9603088508037 0x1aa013c00503f5))) (q (q (w 0x2bdc2958527098e 0xf6403786e717a6 0x149c30987ae8073 0x299c4ab84e30a56) (w 0x13ea020c3d905ce 0x1bbc41782e50c0e 0x1e8440f8dd31a1a 0x10408b87e10fae)) (q (w 0x178c01c838106fa 0xf6445388950c8a 0x1ae29387828073 0x1be1ec806f15ee) (w 0xe041be8041207d 0x40e478780e100de 0xe445681ef04e2 0x9c4518eb70652))))) (q (q (q (q (w 0x81428288b507b2 0x226c35788a50d5a 0x2284016889d114e 0x6c01288ab002a) (w 0x9e00380e9000a 0x13dc1bd867f0385 0xf640fc86cb0d86 0x136404083db1c2a)) (q (w 0x12b436080f9116a 0x8c475082050e16 0x6c0128109004e 0x227444d8007002a) (w 0x160748005005a 0x1200dc1010229 0x100c46540058016 0x4c43d8352804b))) (q (q (w 0xabc02182150a0e 0x14403800702ca 0xe618c802780ce 0x2f14266804710d1) (w 0x100c355800d1086 0x25ac2668848801b 0x151c006884b19f6 0x34a434b8b1d06c2)) (q (w 0x43b48b280070c1e 0x9c0009175005a 0x26c17f400d802a 0x2a5404580a50236) (w 0x9c0038fd903c6 0x21dc4b14041800a 0x25aa021c6ab133e 0x10c42589b31afe)))) (q (q (q (w 0x43b400a9165001a 0x1042d29175005a 0x9c00280390352 0x10632c917e801b) (w 0x422c02080591f65 0x151c3e18271081e 0x142c6948b1d1b8e 0x48b280070c1e)) (q (w 0x434c00684fd002a 0x1401c90ed22ea 0xc1a000c02d004e 0x10c448896b0b7a) (w 0x434c00684fd0002 0xb401c90ed22ea 0x401c80628003 0x60138007002a))) (q (q (w 0x20d423485511621 0x364858915123a 0x1068738a87212d 0x25f441f8b7b12e9) (w 0x46540bc40439296 0x11e449896d11c6 0x2414490817f1245 0x2031c015005a)) (q (w 0x47c12140018016 0x14140e781a5052a 0x1ac420d89230352 0x544908fd9163a) (w 0x40028367125a 0x19e0168007004e 0x2494033803900c5 0x1c0138367005a)))))) (q (q (q (q (q (w 0x18e00080050032 0x22c052811b05fd 0x9c0028367152a 0x19e0d480071fb2) (w 0x1be002802703c6 0xd9c10285a50019 0x400280390032 0x24244868027000e)) (q (w 0x9c0104075802a 0x1d403740218002 0x138c070806a80eb 0xbc481c83b318be) (w 0x222c41d885f0652 0x1abc4a4895300e2 0x8405a83d90032 0x141b3803900de))) (q (q (w 0x5400380270002 0x692035c06300ea 0x40e408f832f0336 0x20f4234832902da) (w 0x1c61ec908b108a 0x9c44b28d7f1089 0x1ac020807180e2 0x9c1b380b507b2)) (q (w 0x8403a80630032 0x1842d28039002a 0x1c000806f000a 0x9c1b385a50086) (w 0x18c0008019000e 0x54037802100ea 0x9640084041800a 0x9c03340238046)))) (q (q (q (w 0x401386c10046 0x97a011c007000a 0x69402580d1171e 0x39942c38981152a) (w 0x64484800d00b2 0xe401087250d82 0x5428283670082 0x1403080270352)) (q (w 0x3600380010046 0x25244a983291b2d 0xdda021c88112b6 0x25a40688b8f04fa) (w 0x2a548bf81a50096 0x1c402c8e651302 0x1840068043008e 0x18c00c85050352))) (q (q (w 0x8c3928ae50d82 0x10401c8021002a 0x9c000800506ce 0x21c4894001800e) (w 0x2222006c0050002 0x25444b189970dfa 0x54094800d010e 0x84013802306ce)) (q (w 0x1400081bf0072 0x1611f8001800e 0x1e00086df02b9 0x2006c3370001) (w 0xa0400040158dba 0x8614580008033 0x2011c3c30001 0x564000402782b6))))) (q (q (q (q (w 0x1060a680008073 0x2021c1570001 0xefc000404782a6 0x1661dc80008097) (w 0x2031c1410001 0x53c0004067878a 0x1be1e4800080d7 0x2038c3cd0001)) (q (w 0xffc00040758da6 0x2061e7800080fb 0x2043c3c70001 0x1184000408b8dbe) (w 0x25e1a080008127 0x200bc0170001 0xf040004099825a 0x2861db80008137))) (q (q (w 0x2052c3bb0001 0xff400040a784fe 0x2b61fd80008157 0x205ac3bd0001) (w 0x19f400040c18296 0x31634880008187 0x2063ca850001 0x330400040c9999e)) (q (w 0x33e36680008197 0x2068c4770001 0x1b6400040d39a1e 0x37e19e800081af) (w 0x2070cb8d0001 0x1d1400040e39cb6 0x3a6480800081cb 0x2076c74b0001)))) (q (q (q (w 0x1de400040f18ede 0x3d63c6800081e7 0x207bcfa50001 0x89400040f98cbe) (w 0x3f67bc800081f7 0x207fc8210001 0x219c00041019ad2 0x42612080008207)) (q (w 0x2085c4f50001 0x21d4000410d850a 0x4661518000822b 0x201fc03f0001) (w 0x134000411d8ec6 0x48e0a38000809b 0x2094c1990001 0x162c000412b854a))) (q (q (w 0x4d61548000825b 0x209bc4050001 0x584000413984ee 0x4fe1558000827b) (w 0x20a0c2d30001 0xfd400041438e86 0x52e37c8000828f 0x20a6c3930001)) (q (w 0xb54000414f84d6 0x1de03b800082a3 0x20a9c2a10001 0x23c000413b8276) (w 0x5562528000811f 0x2018c0310001 0xe8400041578eb6 0x36606c800082b3))))))) (q (q (q (q (q (q (w 0x20adc41d0001 0xb8c000416190e2 0x596174800082c7 0x20b3c7bf0001) (w 0xbd400041698576 0x5be0ec800082db 0x20b9c9190001 0x5c400041759d96)) (q (w 0x5de208800082e3 0x205ec0bd0001 0x41c00041799522 0x5ee17b8000820f) (w 0x20bfc5ef0001 0x33400041818592 0x601b8000819b 0x1f40838575054d))) (q (q (w 0x201c09e40378116 0x854498407d8962 0x5c0b8810782da 0x61e12e8183855e) (w 0xe435681d10f4d 0x61c0458081027e 0x62e3ec83768313 0x5fc1e88f6f133d)) (q (w 0x2fc421418d80e2 0x46408d830106f6 0x22240c6802702ea 0x205c7e7892b1156) (w 0x22c0c480e90d5a 0x13409a802d013e 0x9740c38007055e 0x2fe08d8300800f)))) (q (q (q (w 0x79a003c00707c5 0x884156811b029a 0x1f1c09f84150233 0x25c06b851101e2) (w 0xabc0c3804d000e 0x27c2d6808b04ba 0x2c72003c00b005a 0x2ae2003c0070116)) (q (w 0x1f4a026d18d0286 0xac3a04025804a 0x1dec0f2409f8052 0x32e1c780ca81af) (w 0x30a0a1c0931639 0x484074414d900e 0xc47ec81d1013e 0x2f40b28cd88063))) (q (q (w 0x6a4012816d0216 0x25c07686a703a2 0x6dc2d688070126 0x12ac58e808e804b) (w 0x31b4210408f802a 0x30407e82e507d6 0xe3410a8fc502da 0x4cc063899f089e)) (q (w 0x3fa04fc02d1256 0x1e02060c133013a 0x165406088430606 0x267c4958551013e) (w 0xb43568fcf12c6 0x31c2d7808f055e 0x174a04fc1350266 0xbc04e80db003e))))) (q (q (q (q (w 0x13741a5401f8266 0x13746e1409d8886 0x2344d1838d0152 0x4cc06382af024a) (w 0x5b43d3808d8146 0xd404e85948147 0x113c051409d842a 0xabc04f86ad013a)) (q (w 0x940058133018e 0x5b204ec3e3000e 0x3ea04fc01702e2 0x28e03a80130156) (w 0x312442180bf02bd 0x132c234817f023e 0x3f3c45589630b2a 0x16bc04786ad102e))) (q (q (w 0x2edc051809f026a 0x362474a40a3855e 0x258c4cf84690aa2 0x28c35688171f9e) (w 0x23c04e8007026a 0x12ba051c0250b5e 0x13c43158073116e 0x1e9c10a80350026)) (q (w 0x210c0178151091a 0x22ac4b1899f064a 0x1ab440b8fcf0062 0x1c0518fd902c6) (w 0x942d7808f055e 0x4e00583e3013a 0x47c1e88ae51a85 0x27c08a80f1017a)))) (q (q (q (w 0x32c2d6873f0352 0x4f42588097000e 0x940098143026a 0x4540a5872a805f) (w 0x74400b822102f6 0x1cfc7f080cd0352 0x32c2d6897501be 0xb4003802f12ba)) (q (w 0x4d409e8097055e 0x2c01280130286 0xdc070400782de 0x9605080f48027) (w 0xbe587844b1181 0x28401accd90af1 0xd403740378126 0x116c44340358126))) (q (q (w 0x1c22039c45b0e72 0x1cc26c859f08ba 0x5c026816c80e7 0x22c14f81750102) (w 0x11d425d404d889e 0x112c3278516811f 0x31c258813d009e 0x1f4026804f8266)) (q (w 0xbc097805e809b 0x2640ba800706f2 0x2634587402f889e 0x198c50980e90102) (w 0x4cc017822f1422 0x41a017c00709ce 0x17e157844f002e 0x169c3ee81751045)))))) (q (q (q (q (q (w 0x113c016844b011a 0x17c58e801f09ce 0x7e258813d000e 0xbe065804d005e) (w 0x960068025012d 0x3dc498810f06f1 0x9600b80cb004a 0x25c09b86a7006d)) (q (w 0x32c2d688070126 0x1aa406c4025804a 0x19e2012c025022a 0x3a403b8503059e) (w 0x454157808b0102 0x1dc0748080806f 0x45401b807300ea 0x1c01282af0306))) (q (q (w 0x3f640a64025805e 0xe341b94037804a 0xabc00b89310136 0x196c095404d963a) (w 0x13e428f81f90d86 0x10bc26c88870b46 0xbc01682b31b42 0x47406382af0186)) (q (w 0x13404380071fb2 0x167a017c025006e 0x18ac32b84491bbe 0x174c36582211252) (w 0x29408d836d0882 0x3bc0a082db01d2 0x2c74026802f001a 0x947ec8037055e)))) (q (q (q (w 0x56c1b9400d800e 0x2d400b80cb0096 0x5141bc4017801a 0x3402580170a16) (w 0x5c4038102802f 0x19c58e80cb0b5a 0x82c1bc4017801a 0x2f40d4816503a2)) (q (w 0x9600b8807012e 0x24c04b86a70069 0x32c2d68025100e 0x960c18017802e) (w 0xabc03b8bb70759 0xe401387a6805f 0xd40278072806b 0x1c01786ad03a2))) (q (q (w 0x3c2017c017001a 0x7e473740378232 0xdc09f8da100a6 0x2f40d4815d082a) (w 0x3c406f873f0d4e 0x16b4016802f0126 0x9400b80070196 0xc040fc8316805f)) (q (w 0xb4020802702ea 0xdb41cc800d004a 0xabc07480770316 0xbc0038017012e) (w 0x3a40ae807700e6 0x3401780970046 0x1e00b82af000e 0x36003801f002d))))) (q (q (q (q (w 0x3401882b308a1 0x5c003814302c6 0x22c2a4400782de 0x21fc05a853a801b) (w 0x5431b8b210c36 0x843dd40178292 0x9b4162401f8906 0x1c415a8db2804b)) (q (w 0x3240138021003e 0x15c000401f802a 0x3443bd85851f72 0x9e003829d0b5e) (w 0x34c31182490f75 0x547dc81770032 0x240af402f853a 0x1c14e8027005e))) (q (q (w 0x1a9416786c2804f 0x3ee4017c43302e6 0x7e003829d003e 0xa7400f802f02bd) (w 0x7e4038007004e 0x7c0038131018d 0x2a9401e8a68804f 0x1564374402f85e6)) (q (w 0xbc26880030d06 0x209c4a7842b1fe6 0x182405787e11016 0x23444bf899f12e6) (w 0xbcc0448fcf0d5a 0xb43579147102e 0x201c013801f000e 0x1c242cf4003a33a)))) (q (q (q (w 0x17ec5ea84c50b92 0x31c08e8072804f 0xc00f80070262 0x1ef472b4003900e) (w 0xe0018ea0803f 0x1e1a017c055016d 0x2ac314828709ee 0x1d41cb838d0b2a)) (q (w 0x347ca802e8063 0x26040fe808301aa 0x18434085030026 0xddc13e829d005a) (w 0xb9417888430062 0x1c00180b30d5a 0xd40aa8176801b 0xc400686810e5a))) (q (q (w 0x1ab417282f11086 0x1c00180b3053a 0x277c13482c0801b 0x165408f879902fe) (w 0xe5c1c684370846 0x5ac0ca402f86f6 0x4444448a790b2e 0x2bc455280130eee)) (q (w 0x8cc3408acf0586 0x184434802f06ee 0x25cc00680bb0fc2 0x2cc04486ad053a) (w 0x3640b80070006 0x1e9c1188bb70021 0x1dc0bb86ad053a 0x36001800d000e)))))))) (q (q (q (q (q (w 0xb9c17581170b71 0xdac21040118036 0x1f5400840138846 0x9cc16240118f32) (w 0x4143b582670476 0x1d7c11d8024805f 0x357a012c2eb1aca 0x1f843d0802506fa)) (q (w 0x414175802f0036 0x27040ca907901ba 0x444ef80890022 0x1143cc8012804b) (w 0x9405d87e10036 0x267c4b9806110d2 0x3f3c35688d112fe 0x2cc40b81010112))) (q (q (w 0x258c26d801e8027 0x131427c811d1086 0x23444bf84d904ca 0x2cc7e786ad0566) (w 0x205c00381010112 0xc003800d0026 0xbb2001cea1100e 0x30942d78181053a)) (q (w 0x1c00a863d18fe 0x1cd2006c003089e 0xdec1bb8185044e 0xc4422185128027) (w 0xc14f8007053a 0x15441088cba8037 0x207c570802712e6 0x267c304879b0f3a)))) (q (q (q (w 0x4c4fe401f9332 0x2cc00d8999003e 0x112c4b1800d1f9e 0x1c14e87a7053e) (w 0x36001844f0d5a 0x7fa009c4eb10f1 0x1a4292805d011e 0x49c8bf8889014a)) (q (w 0x210c1788437023e 0xa7c4b1802d0026 0x1e9c05386390e1e 0x7fa00dc44f053a) (w 0x29425f85250fba 0x10dc093917f1112 0x124048884305e2 0x165401d801b00a2))) (q (q (w 0xdec1cb838d0732 0x1e9c14f8963005a 0x1c3c2278007053a 0x80c365401b8c72) (w 0x4c421401f86ee 0x165401d807900f6 0xe5c1c683990036 0x1e9c225800d003e)) (q (w 0x1c35680b3053a 0x3a844038003089e 0x7d474a40038016 0x35a006c921124a) (w 0xa7473281a502f2 0x832009c003000e 0x80409680210052 0x3ac07381a5033e))))) (q (q (q (q (w 0x1c06381310006 0x2a541008d908037 0x39c00d804700c6 0xc003801301d6) (w 0x36006892e8027 0xa740d280850bf9 0x467449589730996 0xc00386ad102e)) (q (w 0x25cc21d81288037 0x1ab440b919d1256 0x6c021806315ca 0x4e00180070026) (w 0x1c5e7829d1529 0x4c001844f0037 0x11c0358a94803f 0x4c227801f0043))) (q (q (w 0x4e403800b0006 0x199200fc015184a 0x94c37f845b08ba 0x40d2801d00da) (w 0x1c09c810902ce 0x5a40d240018006 0x4c00080098012 0x60018007003e)) (q (w 0x179405d88270ddd 0x269458882f12116 0x1aa440d91851366 0x5f410080611fca) (w 0x59c09183d10a96 0x67c032807900aa 0x4e40d28159152a 0xc00380010012)))) (q (q (q (w 0x57a000c01f0026 0x39a40008007053a 0x6c00140018006 0x466980010013) (w 0x1e1c14340018006 0x1e3a00dc1770c52 0xac1bc80590046 0x760358047152a)) (q (w 0x18400d831d0401 0x4c003801d02ee 0x68c226812900c6 0xde402c80230052) (w 0x1ac0238a950056 0xc4c4cf40138006 0x205c7e789631112 0x4c57291470d5a))) (q (w 0x18c08f812906f6 0x7c00180010086 0x11c2278a948027 0x4c001800100d6) (w 0xc02d0016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1835123),(1,1294451),(2,16107061360),(3,46),(4,113809789337715),(5,33),(6,7140002459412134578443842004451360),(8,560806111901621871709627116021657440092185),(10,2056427),(11,9335137998015013961883),(12,15772000427),(16,10671579270),(22,193),(25,1013415479879073825),(31,129204562944139),(33,14698143899),(35,10671579275),(41,75264487721595823461638258),(45,9298167906335214772254),(49,10671595675),(53,10671579283),(55,137451571396778),(57,76171514195257965621657715),(58,2072827),(59,16980385965),(73,2056306),(74,132506252329074),(75,1466482),(86,12684992669),(88,7600707155339020124207),(92,11142342383908612857873),(97,1949810),(98,1359986),(102,16912449650),(103,1507442),(113,10738720915),(114,1135043460707328114),(120,12617859186),(121,12349390962),(124,129205234147442),(128,1974507),(134,9224425977034451271727),(137,139103321710737),(138,11409768562),(157,11610988658),(158,933966),(163,1261682),(167,1106034),(169,1053945678441365551),(170,139104395952301),(171,10671448178),(175,981897978263421043),(176,139103992914034),(187,16711516295),(212,1204338),(247,8634058098081557733406),(258,139104932708466),(261,91819019944070),(262,94018043199622),(263,98416089710726),(272,95117554827398),(273,99515601338502),(321,16712106137),(334,1204271),(345,1135044011469906035),(363,72543851193608898044100723),(396,1794162),(422,1008911880251703329),(435,16175161458),(452,1080965626938466416),(504,9335178524913632362650),(539,19647110820264355939172366),(565,279798327561762288056119066655),(568,106390084321065885076414496),(579,139103321661585),(642,1745010),(647,9150296712870456139806),(653,76171551124775457265172594),(720,792352958149339777467081490464),(726,1917155),(727,1859699),(760,16040960227),(776,279803768576604373966018437152),(792,139104933027954),(809,1126031863943118895),(828,1135044010866016371),(868,9298167939323516395550),(900,1135044010866090099),(954,3481903),(976,3547457),(1005,8855364983771751915550),(1019,995415378645074066),(1021,12147957874),(1027,2031731),(1035,13825368142),(1127,113263120736410),(1248,3383583),(1263,3383599),(1273,1458233),(1278,11806425149669892284448),(1321,3383643),(1354,9799024774),(1366,3416411),(1431,1080969473349263407),(1494,15638052998),(1592,414381198799355918),(1603,87971601719431),(1614,34155991687204313848217632),(1624,1558304301117038671),(1658,1441253589946597408),(1684,16980517099),(1744,16711565465),(1780,711647911263723535),(1842,87420973490319),(1844,10671571079),(1898,1080981022584717456),(1966,124806650757288),(2023,15704416362),(2125,279803768724178326555694850080),(2160,16644292638),(2166,16644571200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2573325 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0xfc2009c0b10349 0x3b542cf401b80ea 0x4a00ec7090cf2 0x3e00780e303c2) (w 0x2a5402a801b02bd 0x72009c1a5001e 0xacc467401b975a 0x201c0d28e650036)) (q (w 0xc000800f0026 0xa004c009000e 0x1ba004c0091cd2 0x8841068223082a) (w 0x1ac0318047041e 0x44c64380030012 0xc00081e1002a 0x16bc00b82d6801f))) (q (q (w 0x4c08080728027 0x24021806b0002 0x3e403800f0006 0x40f08c871529) (w 0xc004806b008e 0x1dc0bb8a948027 0x2403580470002 0x155c63840018006)) (q (w 0x210c4cf846900fe 0x205c7e789631112 0x18c00980010d5a 0x3c00180090086) (w 0x840044001800e 0x440340038006 0x113c0014001805a 0xe10280018002)))) (q (q (q (w 0x26452850f0c21 0x10dc134811f0229 0x4f4004808908d6 0x2600382f30002) (w 0x24007c37b019d 0xd3487680050002 0x47c0a340098002 0x43b2009c001032a)) (q (w 0x22400940158006 0x4e000813d000e 0x27f43cc89c121c2 0x540078033000e) (w 0x46948009000a 0x11c449140098006 0x1f541b380050632 0x227449280131382))) (q (q (w 0x2400080cd027a 0x40674017869a 0x7611980c48037 0xf440788269058a) (w 0x1e6400d837b083e 0x4c3a989c10eea 0x1c000813d0112 0x1402d909a803f)) (q (w 0x409e800706ce 0x5c00f800f114a 0x260048001069a 0x14c00bc0010631) (w 0x43b405c88370043 0x24bc00987530eea 0x1c09e889d1256 0x8e00080090202))))) (q (q (q (q (w 0x6c1bd89fd0009 0x1c00989c10f32 0x8441740258002 0x1e644ef90e10172) (w 0x22ac003813d13fa 0x3c0008101115e 0x240808023004a 0x3ca004c00b0002)) (q (w 0x27f4161837b0466 0x86000800705e6 0x54c1e8800f083d 0x6a418c87f702aa) (w 0x40038505000a 0x1e6400a8021000b 0x2243a989c10eea 0x4f400380090026))) (q (q (w 0x4382007c34d0002 0x32c2001c00f0006 0x4f418c89230aa2 0x3340048925125a) (w 0x1d3c55680010006 0xd3400f834d0026 0x4467a80ce801f 0x14d43e78a530f42)) (q (w 0xc6445186c903de 0x229c44a813d000e 0x214400080cd114a 0xd34001800f113a) (w 0x404a40038012 0x1dd43cc8020801f 0x4c04487531382 0x46000813d000e)))) (q (q (q (w 0x400780930ca5 0xe0018009000e 0x314035814f0415 0x1c0ab810d0013) (w 0x3e00080970126 0x1c14e814f1529 0x404b803f0002 0x4f2001c003001e)) (q (w 0xb400080030962 0x404b8da10007 0x7e00890ec801f 0xc0008389019d) (w 0x33c1bd8c9c8043 0x22cc3ed82f30b96 0x7c44e88a51156 0x12c40b0800f0042))) (q (q (w 0x7e0038001027a 0x3e405685a10019 0x3d742f885f90276 0xdec1ca838b01ca) (w 0x27043cc87d50036 0x4f425880030026 0x4384000800f0186 0x40400b801f001e)) (q (w 0x1dd400e82c2801b 0x4f46f480130ea6 0x5e0038b2f0002 0xc00086310505) (w 0x172c4f98c9c803b 0x20bc267801d1166 0x5c44e88ab115e 0x25c0018487165e)))))) (q (q (q (w 0x409e800d0202 0x16848764007800e 0x4ec00c80f9056a 0xe541c580e51eba) (w 0x27043cc801b06f6 0x3c00080030026 0x2c003800f21c2 0x4f42588014800f)) (q (w 0x44002400d8002 0x27043cc84b1001a 0x1c000813d0026 0x1fec2d6851a800b) (w 0x404b80030126 0xe0038005001e 0x2c001800f21c1 0x51c02380088007))) (w 0x1680010006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h75 h91 h95 h107 h108 h111 h115 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u105 := (R (R (R (R u107 (R Z2219 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2221 u75 75) 107) u108 108) u111 111) u123 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u35 := (R u99 Z1746 99)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,Z829,Z1538,Z2750⟩,⟨⟨Z314,Z3949,Z314,Z314⟩,Z1058,Z1894,Z2966⟩,⟨⟨(R Z510 u66 66),Z4032,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1201,Z2063,(R Z3224 u128 128)⟩,⟨⟨Z716,(R Z4142 u115 115),Z716,Z716⟩,Z1411,Z2374,Z3560⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),(R (R Z1630 u31 31) u64 64),Z2787⟩,⟨⟨Z341,Z3969,Z341,Z341⟩,(R u18 Z1088 18),(R u98 Z1937 98),Z3013⟩,⟨⟨Z619,Z4067,Z619,Z619⟩,Z1226,(R u105 (R u98 Z2152 98) 105),Z3328⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z4158,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,Z1437,(R (R Z2483 u108 108) u111 111),Z3619⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3911,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u91 Z960 91),(R u98 Z1737 98),(R u127 Z2852 127)⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),(R u99 Z2003 99),Z3112⟩,⟨⟨Z647,Z4095,Z647,Z647⟩,(R u91 Z1274 91),(R u105 Z2309 105),Z3445⟩,⟨Z790,Z1491,(R u59 Z2596 59),Z3725⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3930,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1010 82),(R u98 Z1837 98),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z423 1),Z4013,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1180 u95 95),Z2042,Z3175⟩,⟨⟨Z668,Z4126,Z668,Z668⟩,(R u82 Z1323 82),Z2345,Z3495⟩,⟨Z812,Z1510,Z2699,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z840 1) 18),Z1542,Z2755⟩,⟨⟨Z320,(R Z3955 u115 115),Z320,Z320⟩,Z1065,(R Z1901 u97 97),Z2978⟩,⟨⟨Z565,Z4053,Z565,Z565⟩,Z1211,(R u105 Z2100 105),Z3228⟩,⟨⟨Z721,Z4146,Z721,Z721⟩,(R u91 Z1421 91),Z2378,Z3589⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3881,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,(R u82 Z909 82),Z1646,Z2794⟩,⟨⟨Z345,Z3974,Z345,Z345⟩,(R u82 Z1108 82),(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,Z1230,Z2240,Z3339⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,Z1446,(R (R Z2487 u108 108) u128 128),Z3635⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3915,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z972 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z398,Z3999,Z398,Z398⟩,Z1158,Z2016,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,Z1288,(R Z2326 u111 111),Z3456⟩,⟨Z794,(R Z1495 u95 95),Z2647,Z3735⟩⟩,⟨⟨⟨Z281,(R Z3934 u115 115),Z281,Z281⟩,Z1023,Z1866,(R u59 Z2914 59)⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4018,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,Z1185,Z2046,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R u82 Z1331 82),Z2358,Z3505⟩,⟨Z816,Z1515,(R (R Z2721 u55 55) u61 61),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z866 65) 82),Z1548,Z2768⟩,⟨⟨Z330,Z3959,Z330,Z330⟩,Z1072,(R u34 Z1906 34),Z2994⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,Z1215,(R u105 Z2109 105),Z3317⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,(R u91 Z1426 91),Z2446,Z3596⟩⟩,⟨⟨⟨Z174,Z3899,Z174,Z174⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1655 u95 95) u128 128),Z2802⟩,⟨⟨Z349,Z3978,Z349,Z349⟩,(R u82 Z1115 82),Z1958,(R u59 Z3073 59)⟩,⟨⟨Z632,Z4076,Z632,Z632⟩,Z1242,Z2276,Z3395⟩,⟨⟨Z782,Z4166,Z782,Z782⟩,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3661⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3919,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z985 18),(R (R u99 (R Z1795 u97 97) 99) u115 115),Z2889⟩,⟨⟨Z402,(R Z4005 u115 115),Z402,Z402⟩,Z1165,Z2025,(R u127 Z3153 127)⟩,⟨⟨Z657,(R Z4108 u115 115),Z657,Z657⟩,(R u18 Z1299 18),Z2332,Z3463⟩,⟨Z804,Z1500,Z2664,Z3745⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,Z1038,Z1880,Z2945⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,Z1190,Z2053,Z3209⟩,⟨⟨Z697,Z4134,Z697,Z697⟩,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2363,Z3536⟩,⟨Z820,Z1528,Z2727,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z891 18),Z1617,Z2779⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u18 Z1077 18),(R u34 Z1918 34),Z3003⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z4062,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,Z1222,(R u34 Z2132 34),Z3321⟩,⟨⟨Z752,(R Z4154 u115 115),Z752,Z752⟩,(R u91 Z1430 91),(R (R Z2459 u47 47) u64 64),Z3614⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3904,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z938 u27 27),(R u34 (R u1 Z1669 1) 34),(R u127 Z2840 127)⟩,⟨⟨Z353,Z3985,Z353,Z353⟩,Z1126,(R (R (R Z1984 u35 35) u47 47) u55 55),(R u59 Z3080 59)⟩,⟨⟨Z638,Z4083,Z638,Z638⟩,(R u91 Z1264 91),(R (R Z2300 u47 47) u61 61),Z3405⟩,⟨Z786,Z1479,(R u98 (R u82 Z2577 82) 98),Z3684⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1000 82),(R u34 Z1813 34),Z2901⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,Z1174,Z2034,(R u127 Z3163 127)⟩,⟨⟨Z663,Z4112,Z663,Z663⟩,Z1311,Z2341,Z3488⟩,⟨Z808,Z1504,Z2691,Z3760⟩⟩,⟨⟨⟨Z300,Z3943,Z300,Z300⟩,Z1051,Z1887,(R u105 Z2957 105)⟩,⟨⟨Z497,(R Z4028 u115 115),Z497,Z497⟩,Z1197,Z2057,Z3220⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),Z2368,Z3543⟩,⟨Z824,Z1533,Z2739,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),Z1539,Z2751⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,Z1059,Z1898,Z2971⟩,⟨⟨Z513,Z4033,Z513,Z513⟩,Z1202,(R u107 (R u105 Z2091 105) 107),(R Z3225 u128 128)⟩,⟨⟨Z718,Z4143,Z718,Z718⟩,Z1412,Z2375,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R (R Z1631 u31 31) u64 64),Z2788⟩,⟨⟨Z342,Z3971,Z342,Z342⟩,(R u18 Z1094 18),(R u98 Z1942 98),Z3015⟩,⟨⟨Z620,Z4069,Z620,Z620⟩,Z1227,(R u98 Z2160 98),Z3331⟩,⟨⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z4159,(R (R (R Z775 u75 75) u95 95) u111 111),(R (R (R Z775 u75 75) u95 95) u111 111)⟩,Z1438,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3620⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3912 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z966 u115 115),(R u98 Z1739 98),(R Z2855 u115 115)⟩,⟨⟨Z381,Z3994,Z381,Z381⟩,(R (R Z1154 u31 31) u55 55),(R Z2008 u111 111),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z648,Z4097,Z648,Z648⟩,(R u91 Z1277 91),Z2311,Z3446⟩,⟨Z791,Z1492,(R u59 Z2603 59),Z3726⟩⟩,⟨⟨⟨Z275,Z3931,Z275,Z275⟩,(R u82 Z1011 82),(R u98 Z1838 98),(R Z2910 u128 128)⟩,⟨⟨(R Z429 u41 41),Z4014,(R Z429 u41 41),(R Z429 u41 41)⟩,(R Z1181 u95 95),Z2043,Z3177⟩,⟨⟨Z669,(R Z4127 u115 115),Z669,Z669⟩,(R u82 Z1325 82),Z2354,Z3496⟩,⟨Z813,Z1512,Z2700,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z859 65) 82),Z1545,Z2756⟩,⟨⟨Z323,Z3956,Z323,Z323⟩,Z1069,(R Z1903 u97 97),Z2989⟩,⟨⟨Z568,Z4055,Z568,Z568⟩,Z1212,(R u107 (R u105 Z2102 105) 107),(R Z3229 u128 128)⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,(R u91 Z1423 91),Z2379,Z3591⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3895,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,(R u82 Z910 82),Z1649,Z2795⟩,⟨⟨Z346,(R Z3975 u115 115),Z346,Z346⟩,(R u82 Z1109 82),(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z628,(R Z4073 u115 115),Z628,Z628⟩,Z1231,Z2241,Z3341⟩,⟨⟨Z779,Z4163,Z779,Z779⟩,Z1447,Z2512,Z3637⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3916,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z974 18),(R u107 (R u99 Z1777 99) 107),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z399,Z4000,Z399,Z399⟩,Z1159,Z2019,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z653,Z4105,Z653,Z653⟩,(R u18 Z1290 18),Z2329,Z3458⟩,⟨Z795,(R Z1496 u95 95),Z2652,Z3738⟩⟩,⟨⟨⟨Z282,Z3935,Z282,Z282⟩,Z1025,Z1872,(R u59 Z2916 59)⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1187,Z2047,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,(R u82 Z1332 82),Z2359,Z3506⟩,⟨Z817,Z1516,(R (R Z2722 u55 55) u61 61),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z886 18),Z1551,Z2773⟩,⟨⟨Z331,Z3960,Z331,Z331⟩,Z1074,(R u34 Z1910 34),Z2995⟩,⟨⟨(R Z612 u75 75),(R Z4059 u115 115),(R Z612 u75 75),(R Z612 u75 75)⟩,Z1216,(R u105 (R Z2115 u97 97) 105),Z3318⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4151,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u91 Z1427 91),Z2453,Z3602⟩⟩,⟨⟨⟨Z176,Z3900,Z176,Z176⟩,Z917,(R (R Z1656 u95 95) u128 128),Z2804⟩,⟨⟨Z350,Z3979,Z350,Z350⟩,(R u82 Z1119 82),(R (R (R Z1979 u35 35) u47 47) u55 55),(R u59 Z3074 59)⟩,⟨⟨Z633,Z4077,Z633,Z633⟩,Z1254,Z2285,Z3397⟩,⟨⟨Z783,Z4167,Z783,Z783⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3670⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3920,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z997 82),Z1799,Z2891⟩,⟨⟨Z403,(R Z4006 u115 115),Z403,Z403⟩,Z1167,Z2028,(R u127 Z3154 127)⟩,⟨⟨Z658,Z4109,Z658,Z658⟩,(R u18 Z1302 18),Z2333,Z3464⟩,⟨Z805,Z1501,Z2665,Z3756⟩⟩,⟨⟨⟨Z289,Z3939,Z289,Z289⟩,Z1039,Z1881,(R u105 Z2946 105)⟩,⟨⟨Z462,Z4025,Z462,Z462⟩,Z1191,Z2054,Z3210⟩,⟨⟨Z700,(R Z4135 u115 115),Z700,Z700⟩,(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),Z2364,Z3538⟩,⟨Z821,Z1529,Z2730,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z894 18),Z1620,Z2781⟩,⟨⟨Z335,Z3965,Z335,Z335⟩,(R u18 Z1081 18),(R u34 Z1922 34),Z3004⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4063,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,Z1223,(R u34 Z2137 34),Z3323⟩,⟨⟨(R (R Z771 u75 75) u95 95),(R Z4155 u115 115),(R (R Z771 u75 75) u95 95),(R (R Z771 u75 75) u95 95)⟩,Z1432,(R (R Z2460 u47 47) u64 64),Z3615⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3906,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z941 u27 27),(R u34 (R Z1729 u2 2) 34),(R u127 Z2841 127)⟩,⟨⟨Z357,Z3986,Z357,Z357⟩,Z1129,(R u99 Z1985 99),(R u59 Z3081 59)⟩,⟨⟨Z643,Z4085,Z643,Z643⟩,(R u91 Z1265 91),(R (R Z2301 u41 41) u61 61),Z3422⟩,⟨Z787,Z1480,(R u98 (R u82 Z2583 82) 98),Z3686⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3925,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1007 82),(R u99 (R u98 Z1826 98) 99),Z2904⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1176 u95 95),Z2039,(R u127 Z3164 127)⟩,⟨⟨Z664,Z4113,Z664,Z664⟩,(R u82 Z1316 82),Z2342,Z3489⟩,⟨Z809,Z1506,Z2693,Z3761⟩⟩,⟨⟨⟨Z308,Z3945,Z308,Z308⟩,Z1052,Z1888,(R u105 Z2958 105)⟩,⟨⟨Z498,Z4029,Z498,Z498⟩,Z1198,Z2058,Z3221⟩,⟨⟨Z711,Z4139,Z711,Z711⟩,Z1394,Z2369,Z3546⟩,⟨Z825,Z1534,Z2747,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 (R u1 Z836 1) 18),Z1540,Z2752⟩,⟨⟨Z317,Z3952,Z317,Z317⟩,Z1063,(R Z1899 u97 97),Z2972⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,Z1205,(R u107 (R u105 Z2093 105) 107),(R Z3226 u128 128)⟩,⟨⟨Z719,Z4144,Z719,Z719⟩,Z1413,Z2376,Z3568⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3878,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,(R u82 Z906 82),Z1643,Z2789⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R u82 Z1103 82),(R u98 Z1943 98),Z3016⟩,⟨⟨Z621,Z4070,Z621,Z621⟩,Z1228,(R u98 Z2161 98),Z3335⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z4160,(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,Z1439,(R (R Z2485 u111 111) u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3913,(R u1 Z212 1),(R u1 Z212 1)⟩,Z970,(R u98 Z1740 98),Z2859⟩,⟨⟨Z387,Z3997,Z387,Z387⟩,(R (R Z1155 u31 31) u55 55),Z2011,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z650,Z4099,Z650,Z650⟩,Z1280,(R u105 Z2319 105),Z3451⟩,⟨Z792,Z1493,(R u59 Z2609 59),Z3729⟩⟩,⟨⟨⟨Z276,Z3932,Z276,Z276⟩,(R u82 Z1012 82),(R u98 Z1841 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1182,Z2044,Z3196⟩,⟨⟨Z670,Z4128,Z670,Z670⟩,(R u82 Z1328 82),Z2356,Z3498⟩,⟨Z814,Z1513,Z2710,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z862 65) 82),Z1546,Z2762⟩,⟨⟨Z328,Z3957,Z328,Z328⟩,Z1070,(R Z1904 u97 97),Z2990⟩,⟨⟨Z569,Z4056,Z569,Z569⟩,Z1213,(R u107 (R u105 Z2103 105) 107),(R u127 Z3254 127)⟩,⟨⟨Z723,Z4148,Z723,Z723⟩,(R u91 Z1424 91),Z2380,Z3594⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,(R u82 Z912 82),(R Z1653 u95 95),Z2799⟩,⟨⟨Z347,Z3976,Z347,Z347⟩,(R u82 Z1113 82),(R u98 Z1950 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z630,Z4074,Z630,Z630⟩,Z1234,Z2242,Z3380⟩,⟨⟨Z780,Z4164,Z780,Z780⟩,Z1455,(R (R Z2537 u97 97) u115 115),Z3639⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3917,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z981 18),(R u107 (R u99 Z1781 99) 107),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,Z1161,Z2020,(R u127 Z3151 127)⟩,⟨⟨Z654,Z4106,Z654,Z654⟩,(R u18 Z1293 18),Z2330,Z3460⟩,⟨Z796,(R Z1497 u95 95),Z2653,Z3739⟩⟩,⟨⟨⟨Z283,Z3936,Z283,Z283⟩,Z1027,Z1874,(R u59 Z2927 59)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4020,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,Z1188,Z2051,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z694,Z4132,Z694,Z694⟩,(R u91 Z1369 91),Z2361,Z3517⟩,⟨Z818,Z1525,(R (R Z2724 u55 55) u61 61),Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3860,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z887 18),Z1552,Z2776⟩,⟨⟨Z332,Z3961,Z332,Z332⟩,Z1075,(R u34 Z1916 34),Z2997⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4060,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1217,(R u34 Z2128 34),Z3319⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4152,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u91 Z1428 91),(R (R Z2456 u47 47) u64 64),Z3604⟩⟩,⟨⟨⟨Z184,Z3902,Z184,Z184⟩,Z924,(R (R Z1657 u95 95) u128 128),Z2805⟩,⟨⟨Z351,Z3980,Z351,Z351⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),(R u59 Z3075 59)⟩,⟨⟨Z634,Z4078,Z634,Z634⟩,(R Z1259 u27 27),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3399⟩,⟨Z784,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3680⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3921,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z998 82),(R u34 Z1810 34),Z2892⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,Z1168,Z2030,(R u127 Z3161 127)⟩,⟨⟨Z659,Z4110,Z659,Z659⟩,(R u18 Z1303 18),Z2335,Z3465⟩,⟨Z806,Z1502,Z2671,Z3758⟩⟩,⟨⟨⟨Z293,Z3940,Z293,Z293⟩,Z1044,Z1882,Z2947⟩,⟨⟨Z471,Z4026,Z471,Z471⟩,Z1192,Z2055,Z3211⟩,⟨⟨Z701,Z4136,Z701,Z701⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2365,Z3540⟩,⟨Z822,Z1530,Z2735,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1628 u31 31) u64 64),Z2782⟩,⟨⟨Z336,Z3966,Z336,Z336⟩,(R u18 Z1083 18),(R u98 Z1932 98),Z3007⟩,⟨⟨(R Z617 u108 108),Z4064,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1224,(R u105 (R u98 Z2148 98) 105),Z3325⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z4156 u115 115),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1433,Z2476,Z3617⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,(R u91 Z948 91),(R u98 Z1735 98),(R u127 Z2846 127)⟩,⟨⟨Z369,Z3987,Z369,Z369⟩,Z1132,(R u99 Z1990 99),Z3091⟩,⟨⟨Z645,(R Z4091 u115 115),Z645,Z645⟩,Z1268,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3424⟩,⟨Z788,Z1481,(R u98 (R u82 Z2586 82) 98),Z3688⟩⟩,⟨⟨⟨Z244,Z3926,Z244,Z244⟩,(R u82 Z1008 82),(R u99 (R u98 Z1828 98) 99),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4011,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1177 u95 95),Z2040,(R u127 Z3165 127)⟩,⟨⟨Z666,Z4124,Z666,Z666⟩,(R u82 Z1319 82),Z2343,Z3491⟩,⟨Z810,Z1507,(R Z2696 u115 115),Z3762⟩⟩,⟨⟨⟨Z309,Z3946,Z309,Z309⟩,Z1053,Z1892,(R Z2960 u123 123)⟩,⟨⟨Z501,Z4030,Z501,Z501⟩,Z1199,Z2059,Z3222⟩,⟨⟨Z713,Z4140,Z713,Z713⟩,Z1406,Z2370,Z3553⟩,⟨Z826,Z1535,Z2748,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3830,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),Z1541,Z2753⟩,⟨⟨Z318,Z3954,Z318,Z318⟩,Z1064,(R Z1900 u97 97),Z2977⟩,⟨⟨(R (R Z536 u27 27) u43 43),Z4051,(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,Z1210,(R u107 (R u105 Z2094 105) 107),(R Z3227 u128 128)⟩,⟨⟨Z720,Z4145,Z720,Z720⟩,(R Z1418 u27 27),Z2377,Z3582⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z907 82),Z1644,Z2793⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,(R u82 Z1107 82),(R u98 Z1944 98),Z3017⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,Z1229,Z2236,Z3337⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1440,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3633⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3914,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z971 18),(R u98 Z1742 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z391,Z3998,Z391,Z391⟩,Z1156,Z2013,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1286,(R u105 Z2321 105),Z3452⟩,⟨Z793,(R Z1494 u95 95),(R (R Z2617 u35 35) u55 55),Z3733⟩⟩,⟨⟨⟨Z277,Z3933,Z277,Z277⟩,Z1021,Z1852,Z2912⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1184,Z2045,Z3197⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,(R u82 Z1329 82),Z2357,Z3500⟩,⟨Z815,Z1514,Z2719,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z864 65) 82),Z1547,Z2767⟩,⟨⟨Z329,Z3958,Z329,Z329⟩,Z1071,Z1905,Z2992⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,Z1214,(R u107 (R u105 Z2106 105) 107),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z724,Z4149,Z724,Z724⟩,(R u91 Z1425 91),Z2435,Z3595⟩⟩,⟨⟨⟨Z172,Z3897,Z172,Z172⟩,(R u82 Z914 82),(R (R Z1654 u95 95) u128 128),Z2801⟩,⟨⟨Z348,Z3977,Z348,Z348⟩,(R u82 Z1114 82),Z1955,Z3071⟩,⟨⟨Z631,Z4075,Z631,Z631⟩,Z1235,(R Z2247 u43 43),Z3382⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),Z3641⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3918,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z984 18),(R u107 (R u99 Z1790 99) 107),Z2886⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,Z1162,Z2021,(R u127 Z3152 127)⟩,⟨⟨Z656,Z4107,Z656,Z656⟩,(R u18 Z1297 18),Z2331,Z3462⟩,⟨Z797,(R Z1499 u95 95),Z2654,Z3741⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,Z1037,Z1877,(R u105 Z2944 105)⟩,⟨⟨(R u105 (R u65 Z452 65) 105),Z4022,(R u105 (R u65 Z452 65) 105),(R u105 (R u65 Z452 65) 105)⟩,Z1189,Z2052,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z695,Z4133,Z695,Z695⟩,(R (R u91 (R Z1388 u75 75) 91) u95 95),Z2362,Z3521⟩,⟨Z819,Z1527,(R (R Z2726 u55 55) u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,(R u18 Z890 18),Z1606,Z2778⟩,⟨⟨Z333,Z3962,Z333,Z333⟩,Z1076,(R u34 Z1917 34),Z2998⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4061,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,Z1218,(R u34 Z2131 34),Z3320⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4153 u115 115),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u91 Z1429 91),(R (R Z2458 u47 47) u64 64),Z3613⟩⟩,⟨⟨⟨Z185,Z3903,Z185,Z185⟩,Z936,(R u34 (R u1 Z1666 1) 34),(R u127 Z2834 127)⟩,⟨⟨Z352,Z3982,Z352,Z352⟩,(R u82 Z1121 82),(R (R (R Z1983 u35 35) u47 47) u55 55),(R u59 Z3079 59)⟩,⟨⟨Z637,Z4079,Z637,Z637⟩,(R u91 Z1262 91),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3403⟩,⟨Z785,Z1478,(R u34 (R u18 Z2561 18) 34),Z3682⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3922,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z999 82),(R u34 Z1811 34),Z2897⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,Z1171,Z2031,(R u127 Z3162 127)⟩,⟨⟨Z660,Z4111,Z660,Z660⟩,(R u18 Z1306 18),Z2339,Z3467⟩,⟨Z807,Z1503,Z2690,Z3759⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3942,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1046,Z1886,(R u105 Z2948 105)⟩,⟨⟨Z486,Z4027,Z486,Z486⟩,Z1196,Z2056,Z3212⟩,⟨⟨Z704,Z4137,Z704,Z704⟩,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),Z2367,Z3542⟩,⟨Z823,Z1532,Z2736,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),(R (R Z1629 u31 31) u64 64),Z2783⟩,⟨⟨Z340,Z3967,Z340,Z340⟩,(R u18 Z1087 18),(R u98 Z1936 98),Z3010⟩,⟨⟨Z618,Z4065,Z618,Z618⟩,Z1225,(R u105 (R u98 Z2151 98) 105),Z3327⟩,⟨⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R Z4157 u115 115),(R (R (R Z773 u75 75) u95 95) u111 111),(R (R (R Z773 u75 75) u95 95) u111 111)⟩,Z1436,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3909,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u91 Z951 91),(R u98 Z1736 98),(R u127 Z2847 127)⟩,⟨⟨Z377,Z3988,Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),(R u99 Z1991 99),(R Z3097 u64 64)⟩,⟨⟨Z646,Z4093,Z646,Z646⟩,(R u91 Z1273 91),(R u105 Z2308 105),Z3427⟩,⟨Z789,Z1490,(R u98 (R u82 Z2587 82) 98),Z3690⟩⟩,⟨⟨⟨Z247,Z3928,Z247,Z247⟩,(R u82 Z1009 82),(R u99 (R u98 Z1829 98) 99),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1179 u95 95),Z2041,(R u127 Z3166 127)⟩,⟨⟨Z667,Z4125,Z667,Z667⟩,(R u82 Z1322 82),Z2344,Z3493⟩,⟨Z811,Z1509,(R Z2697 u115 115),Z3763⟩⟩,⟨⟨⟨Z310,Z3947,Z310,Z310⟩,Z1057,Z1893,Z2965⟩,⟨⟨(R Z509 u66 66),Z4031,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,Z2060,Z3223⟩,⟨⟨Z715,(R Z4141 u115 115),Z715,Z715⟩,Z1407,Z2371,Z3559⟩,⟨Z828,Z1536,Z2749,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
