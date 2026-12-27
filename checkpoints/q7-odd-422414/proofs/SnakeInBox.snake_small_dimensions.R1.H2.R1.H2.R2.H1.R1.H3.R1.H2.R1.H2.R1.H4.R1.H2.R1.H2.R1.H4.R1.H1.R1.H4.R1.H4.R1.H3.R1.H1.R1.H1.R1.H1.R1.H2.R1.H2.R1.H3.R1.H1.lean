import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2400178 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 136901614297257) (lf 1957999) (lf 13825065018)) (node (lf 12013707411) (lf 1745097) (lf 7986896999) (lf 1876064)) (node (lf 1400995) (lf 941365585509941392) (lf 4722915986902753198142) (lf 1400995)) (node (lf 1071953480082833550) (lf 138553297895628) (lf 10469457948) (lf 1071953480082833550))) (node (node (lf 11208351879) (lf 35738222026797) (lf 62129856716849) (lf 15369502784)) (node (lf 118207768879251) (lf 15638012103) (lf 136905641238713) (lf 133057014022256)) (node (lf 56628540203047) (lf 14295916693) (lf 3326251) (lf 56628540203047)) (node (lf 132504104607917) (lf 576514084792107088) (lf 1335354) (lf 132504104607917))) (node (node (lf 11476885643) (lf 1135011022027194524) (lf 1990771) (lf 1597542)) (node (lf 12416393367) (lf 15906513101) (lf 2072827) (lf 12416393367)) (node (lf 1400875) (lf 118761685926038) (lf 105562780467216) (lf 1400875)) (node (lf 16443154611) (lf 66528037642343) (lf 11677417518) (lf 16443154611))) (node (node (lf 11745239183) (lf 12953526449) (lf 139104933028083) (lf 138552290541646)) (node (lf 1269911) (lf 1071971074416623758) (lf 1139544861982818492) (lf 1269911)) (node (lf 1433647) (lf 136903762026649) (lf 10201022488) (lf 1433647)) (node (lf 101167352135846) (lf 1071986468854513834) (lf 105565330604086) (lf 101167352135846)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 7449927759) (lf 827450)) (node (lf 12013756563) (lf 1876181) (lf 7986798647) (lf 16643981408)) (node (lf 1384611) (lf 133605092925651) (lf 8658067569) (lf 1384611)) (node (lf 62126769446959) (lf 6510338139) (lf 117658213859356) (lf 62126769446959))) (node (node (lf 13356032135) (lf 68723839311901) (lf 132507192107185) (lf 136352327729216)) (node (lf 100615582834823) (lf 15638143177) (lf 136905574121656) (lf 138554706460786)) (node (lf 783718705347707014) (lf 16443416725) (lf 3162439) (lf 783718705347707014)) (node (lf 8855234388183685070992) (lf 893029) (lf 13825761358) (lf 8855234388183685070992))) (node (node (lf 42333143965709) (lf 4228341815) (lf 4501537041969656250418) (lf 16643981379)) (node (lf 7969822186296669536392) (lf 61028331806795) (lf 4722929499901061201980) (lf 7969822186296669536392)) (node (lf 11745452171) (lf 1777753) (lf 117657408552976) (lf 11745452171)) (node (lf 16443220149) (lf 1080992018976014504) (lf 113261375242286) (lf 16443220149))) (node (node (lf 13892706443) (lf 614467) (lf 139104933028053) (lf 14362132566)) (node (lf 1286297) (lf 53331750412305) (lf 1056863) (lf 1286297)) (node (lf 4058562945784431820814) (lf 4501428942933745877066) (lf 113259898847256) (lf 4058562945784431820814)) (node (lf 1515577) (lf 1941613) (lf 117659958689846) (lf 1515577)))) (node (node (node (lf 1335443) (lf 9150449853405433495704) (lf 16175194319) (lf 16241279034)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 66528440393785) (lf 16108003440)) (node (lf 1482921) (lf 1089988771796639938) (lf 8658034785) (lf 1482921)) (node (lf 97318524526737) (lf 6376087631) (lf 10469818396) (lf 97318524526737))) (node (node (lf 2885787659) (lf 139101174472877) (lf 132507057660081) (lf 14362001475)) (node (lf 14429642899) (lf 13893214411) (lf 2056315) (lf 14429642899)) (node (lf 12416524455) (lf 3468384250458863616022) (lf 3309933) (lf 12416524455)) (node (lf 100617462112403) (lf 2007269) (lf 1876131) (lf 100617462112403))) (node (node (lf 918828892453732493) (lf 35738356260921) (lf 134706483585203) (lf 117661569302606)) (node (lf 10537361555) (lf 4058707078566841466894) (lf 139105067180221) (lf 10537361555)) (node (lf 11879686315) (lf 66526963769429) (lf 131951059927056) (lf 11879686315)) (node (lf 4353710855362368126998) (lf 15906660555) (lf 11677769774) (lf 4353710855362368126998))) (node (node (lf 113811198697607) (lf 1663171) (lf 9298276040563618513076) (lf 138552827412566)) (node (lf 1581209) (lf 62128917192777) (lf 1007711) (lf 1581209)) (node (lf 131403519221927) (lf 1810525) (lf 10201382936) (lf 131403519221927)) (node (lf 66524816023577) (lf 16175177901) (lf 12214648886) (lf 66524816023577)))) (node (node (node (lf 4764917767) (lf 4501284810151336165402) (lf 16040714415) (lf 113262583201856)) (node (lf 30238247673875) (lf 927851487757353094) (lf 4722911483303528562744) (lf 16107044966)) (node (lf 1876149) (lf 1744981) (lf 8657838145) (lf 1876149)) (node (lf 132503030849705) (lf 436900847076180048) (lf 138548935098396) (lf 132503030849705))) (node (node (lf 13624254603) (lf 864795044384964764) (lf 8892402629997261095088) (lf 786499)) (node (lf 14429905047) (lf 14027432139) (lf 8255332443) (lf 14429905047)) (node (lf 15637815465) (lf 119311441748119) (lf 10939924496) (lf 15637815465)) (node (lf 1089970077883973778) (lf 4353927054535982596134) (lf 16241680498) (lf 1089970077883973778))) (node (node (lf 96216999387275) (lf 576496490592534576) (lf 1126034063570387122) (lf 13825261646)) (node (lf 414364153013288972) (lf 113813078204559) (lf 1139548161054703836) (lf 414364153013288972)) (node (lf 12685025453) (lf 119311441764505) (lf 85772107743256) (lf 12685025453)) (node (lf 101717107957911) (lf 15235375275) (lf 133052584837166) (lf 101717107957911))) (node (node (lf 114910844559497) (lf 1646787) (lf 8121147507) (lf 16107044954)) (node (lf 12953297041) (lf 114912858316945) (lf 974911) (lf 12953297041)) (node (lf 131403384938639) (lf 68725718605853) (lf 138548666662936) (lf 131403384938639)) (node (lf 106115288719529) (lf 139104396091597) (lf 138550679928886) (lf 106115288719529))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 7584211047) (lf 14362001466)) (node (lf 10403111059) (lf 1876169) (lf 7986896983) (lf 835680)) (node (lf 1466531) (lf 1080978823225868432) (lf 2056431) (lf 1466531)) (node (lf 1071952929991475342) (lf 121510263619740) (lf 105563585773596) (lf 1071952929991475342))) (node (node (lf 13355835527) (lf 35738222026781) (lf 4722875450107926216784) (lf 12885737536)) (node (lf 10268893319) (lf 13490512009) (lf 136905641107641) (lf 136355548954736)) (node (lf 100617059377319) (lf 14832836821) (lf 3350935) (lf 100617059377319)) (node (lf 132504104607913) (lf 1859683) (lf 12886237248) (lf 132504104607913))) (node (node (lf 13624369291) (lf 4362592315) (lf 65428794531891) (lf 16107044931)) (node (lf 14563877015) (lf 15906611405) (lf 2056435) (lf 14563877015)) (node (lf 10994466657705893576714) (lf 972895731106496662) (lf 9664225296) (lf 10994466657705893576714)) (node (lf 12685090997) (lf 136905372803273) (lf 105564793733166) (lf 12685090997))) (node (node (lf 13892722831) (lf 106115490054320) (lf 136905641320661) (lf 14362034262)) (node (lf 1269903) (lf 1071970524325265550) (lf 1056891) (lf 1269903)) (node (lf 61026184060971) (lf 136903761928345) (lf 105563317338136) (lf 61026184060971)) (node (lf 101167352135830) (lf 1126030764565676202) (lf 12214362166) (lf 101167352135830)))) (node (node (node (lf 1204363) (lf 136901614182553) (lf 7449927727) (lf 1876026)) (node (lf 14161240211) (lf 1026937276964864194) (lf 7986667575) (lf 16912449632)) (node (lf 1417379) (lf 118211795902611) (lf 8658067553) (lf 1417379)) (node (lf 62125695688721) (lf 6510338135) (lf 10469720092) (lf 62125695688721))) (node (node (lf 7305658333200028598407) (lf 106115557138589) (lf 132507192074417) (lf 138551351017536)) (node (lf 118207768879239) (lf 15638012041) (lf 136905573990584) (lf 138555109113976)) (node (lf 819747502366670982) (lf 9003002018649834406036) (lf 3342667) (lf 819747502366670982)) (node (lf 8855301943827363070096) (lf 1876195) (lf 14362632278) (lf 8855301943827363070096))) (node (node (lf 774704907479523466) (lf 4228341807) (lf 138005152948403) (lf 16644595832)) (node (lf 1269787) (lf 4058707078566841499718) (lf 4722929499900524331068) (lf 1269787)) (node (lf 783720904639398026) (lf 66526963769431) (lf 9664413712) (lf 783720904639398026)) (node (lf 9002857885867424759956) (lf 1117020815994978472) (lf 117659421818926) (lf 9002857885867424759956))) (node (node (lf 113811198697611) (lf 680003) (lf 139104933028021) (lf 131955757547606)) (node (lf 1286289) (lf 62127843434513) (lf 1056831) (lf 1286289)) (node (lf 97318524510375) (lf 4501428942933745877018) (lf 117657945423896) (lf 97318524510375)) (node (lf 35737953558553) (lf 13429734148748914294828) (lf 12214550582) (lf 35737953558553)))) (node (node (node (lf 1597587) (lf 9150449853405299277976) (lf 16175194287) (lf 16643981370)) (node (lf 117108257235091) (lf 118211393167559) (lf 66528440295513) (lf 16242221170)) (node (lf 1876137) (lf 963886882651390098) (lf 8658034753) (lf 1876137)) (node (lf 132503030849709) (lf 6376054863) (lf 131951865233436) (lf 132503030849709))) (node (node (lf 9597722763) (lf 139101174472861) (lf 132506789224625) (lf 14362894422)) (node (lf 118209782145171) (lf 13893197963) (lf 8389615731) (lf 118209782145171)) (node (lf 11342766217) (lf 4353854988144777773078) (lf 3187075) (lf 11342766217)) (node (lf 133602945179827) (lf 65427989127207) (lf 1335398) (lf 133602945179827))) (node (node (lf 1171471) (lf 4722659250934311747632) (lf 138005018468531) (lf 13825163342)) (node (lf 10537361547) (lf 114912858300615) (lf 139104664527069) (lf 10537361547)) (node (lf 12684992683) (lf 66526963769417) (lf 133050571571216) (lf 12684992683)) (node (lf 4353710855362368028694) (lf 16846266571) (lf 15369355310) (lf 4353710855362368028694))) (node (node (lf 13892968591) (lf 1728707) (lf 9150688575524852891828) (lf 786522)) (node (lf 1581201) (lf 53331750363153) (lf 1007679) (lf 1581201)) (node (lf 131403519221903) (lf 53332555817045) (lf 131951596797976) (lf 131403519221903)) (node (lf 106115288719541) (lf 16980484301) (lf 131953610063926) (lf 106115288719541)))) (node (node (node (lf 11208302727) (lf 4501284809600976371738) (lf 1974385) (lf 117660629778496)) (node (lf 47832447000599) (lf 963880284776317062) (lf 4722911483303528431672) (lf 16241279078)) (node (lf 1026919682631073954) (lf 14564368595) (lf 3162371) (lf 1026919682631073954)) (node (lf 106114751783057) (lf 576514084926357592) (lf 11677319203) (lf 106114751783057))) (node (node (lf 10403045515) (lf 1135012671898681516) (lf 1085498367919390896) (lf 1597536)) (node (lf 118209782145159) (lf 14832738507) (lf 8255332411) (lf 118209782145159)) (node (lf 12416524425) (lf 119311441649815) (lf 95667175669776) (lf 12416524425)) (node (lf 12416622771) (lf 4353927054535982366758) (lf 16644333688) (lf 12416622771))) (node (node (lf 113809185431691) (lf 106115557171377) (lf 1126033512673722546) (lf 131955220676686)) (node (lf 14832345243) (lf 131405532684431) (lf 1139548161054703804) (lf 14832345243)) (node (lf 15906250925) (lf 136903762043081) (lf 10939990040) (lf 15906250925)) (node (lf 101717107859607) (lf 16845988011) (lf 136351119769646) (lf 101717107859607))) (node (node (lf 14027202705) (lf 1679555) (lf 8121147495) (lf 16241279066)) (node (lf 105563586494608) (lf 132505178595529) (lf 909407) (lf 105563586494608)) (node (lf 792729753094504590) (lf 68725987057693) (lf 10940022812) (lf 792729753094504590)) (node (lf 106115288719513) (lf 139104396091565) (lf 12885426234) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 7584211023) (lf 737338)) (node (lf 12013723795) (lf 1745101) (lf 7986896951) (lf 16107044960)) (node (lf 1859747) (lf 1728595) (lf 2048238) (lf 1859747)) (node (lf 1450033) (lf 138553297895580) (lf 13087506460) (lf 1450033))) (node (node (lf 11208417415) (lf 68723839311931) (lf 4722875450107926020144) (lf 131954281152576)) (node (lf 12282175639) (lf 14564335817) (lf 136904835801273) (lf 138554572243056)) (node (lf 100616656707719) (lf 16443449557) (lf 3178821) (lf 100616656707719)) (node (lf 132504104607889) (lf 13060808269526108487714) (lf 1335363) (lf 132504104607889))) (node (node (lf 13624500363) (lf 4362592311) (lf 4501537042520553046066) (lf 16107724912)) (node (lf 119309428007061) (lf 8707854109071898132620) (lf 2072701) (lf 119309428007061)) (node (lf 96218878664843) (lf 118761685827734) (lf 13087408144) (lf 96218878664843)) (node (lf 12416622741) (lf 136905372803241) (lf 11677491246) (lf 12416622741))) (node (node (lf 113811198713999) (lf 1597507) (lf 136905641320629) (lf 14362083414)) (node (lf 1237135) (lf 1712209) (lf 1056887) (lf 1237135)) (node (lf 4058562945784431853606) (lf 977398781112287384) (lf 10201096216) (lf 4058562945784431853606)) (node (lf 101167352037526) (lf 1126029664382959786) (lf 13087719478) (lf 101167352037526)))) (node (node (node (lf 1335435) (lf 7084382990303170461848) (lf 7449731119) (lf 835642)) (node (lf 14161436819) (lf 1630279) (lf 2039929) (lf 1876070)) (node (lf 1482915) (lf 133604958691475) (lf 8658067521) (lf 1482915)) (node (lf 62126769446929) (lf 6510338127) (lf 10469769244) (lf 62126769446929))) (node (node (lf 900812294115631238) (lf 139101174472885) (lf 132507057856721) (lf 13825065027)) (node (lf 118209782161559) (lf 1663051) (lf 136904768684216) (lf 118209782161559)) (node (lf 819750800901554310) (lf 1761367) (lf 3318163) (lf 819750800901554310)) (node (lf 1466419) (lf 1908965) (lf 1335386) (lf 1466419))) (node (node (lf 918820095555379338) (lf 4228309039) (lf 134706483716307) (lf 16912449603)) (node (lf 50031738724379) (lf 3468348217263261270030) (lf 139105067245805) (lf 50031738724379)) (node (lf 3020251149) (lf 53332287348761) (lf 9664462864) (lf 3020251149)) (node (lf 1499191) (lf 16040960227) (lf 11677679662) (lf 1499191))) (node (node (lf 11745222791) (lf 811075) (lf 136905641074869) (lf 133055269191766)) (node (lf 1581213) (lf 62128917192781) (lf 1007735) (lf 1581213)) (node (lf 97318524510351) (lf 4501428942933745811482) (lf 10201284632) (lf 97318524510351)) (node (lf 66524816023607) (lf 16980517101) (lf 12214599734) (lf 66524816023607)))) (node (node (node (lf 873787397950750854) (lf 4501284810151336230954) (lf 1958095) (lf 16912449594)) (node (lf 954862087519248530) (lf 118210990497927) (lf 66527500640313) (lf 16644874360)) (node (lf 1482925) (lf 1089987672217763986) (lf 8657969249) (lf 1482925)) (node (lf 106114751783081) (lf 53332555800657) (lf 133051376877596) (lf 106114751783081))) (node (node (lf 10403029131) (lf 139100905971869) (lf 1085498367919587536) (lf 737347)) (node (lf 12282159239) (lf 927853687049044106) (lf 8389615707) (lf 12282159239)) (node (lf 15637749927) (lf 4353854988144777674774) (lf 83572547584016) (lf 15637749927)) (node (lf 133602945163411) (lf 61029808136231) (lf 16107044899) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 576496490592567352) (lf 1126034063570518226) (lf 13825212494)) (node (lf 85772310036618) (lf 114912858300559) (lf 139104664527037) (lf 85772310036618)) (node (lf 11611234445) (lf 66526963769369) (lf 136349106503696) (lf 11611234445)) (node (lf 4353710854812276670486) (lf 16846266539) (lf 11677777966) (lf 4353710854812276670486))) (node (node (lf 7600842263877932630150) (lf 1859779) (lf 9298262528114529304756) (lf 1876058)) (node (lf 10537345169) (lf 62128917192721) (lf 974959) (lf 10537345169)) (node (lf 96218744414351) (lf 68725987057755) (lf 133051108442136) (lf 96218744414351)) (node (lf 101717107974297) (lf 16980484269) (lf 133053121708086) (lf 101717107974297)))) (node (node (node (lf 13355786375) (lf 1548349) (lf 62129856946257) (lf 12885639232)) (node (lf 10268893331) (lf 14027399367) (lf 4722911483302723125304) (lf 16643981414)) (node (lf 1368103) (lf 14832804051) (lf 3187075) (lf 1368103)) (node (lf 132504104607919) (lf 576514084926357584) (lf 11678277678) (lf 132504104607919))) (node (node (lf 11476787339) (lf 1135012671898681500) (lf 1085498367650955440) (lf 1876163)) (node (lf 7896026202252887867526) (lf 15906480331) (lf 8255135803) (lf 7896026202252887867526)) (node (lf 15637881001) (lf 118211661586583) (lf 100065222246416) (lf 15637881001)) (node (lf 12685058227) (lf 4353927053985891008550) (lf 16912769148) (lf 12685058227))) (node (node (lf 9731956871) (lf 12953559225) (lf 2007157) (lf 133054732320846)) (node (lf 14832607389) (lf 1071971074416656582) (lf 1139548161054572732) (lf 14832607389)) (node (lf 15906349229) (lf 119311441666201) (lf 95667712540696) (lf 15906349229)) (node (lf 100617327796375) (lf 1126030764565872842) (lf 138550143057966) (lf 100617327796375))) (node (node (lf 7674638247921714299016) (lf 1745091) (lf 8121147479) (lf 16643981402)) (node (lf 352291) (lf 132505178595473) (lf 909375) (lf 352291)) (node (lf 1071953480082866342) (lf 139103053717661) (lf 95667980976156) (lf 1071953480082866342)) (node (lf 136902151184567) (lf 132507057627309) (lf 548922) (lf 136902151184567))))) (node (node (node (node (lf 1335431) (lf 136901614280857) (lf 7584210991) (lf 786490)) (node (lf 14161207443) (lf 1876173) (lf 7986798679) (lf 16241279072)) (node (lf 10773348927599370633250) (lf 63228026216531) (lf 8658067577) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 138553297830044) (lf 113260167282716) (lf 35737416622097))) (node (node (lf 13355901063) (lf 68723570860061) (lf 4722875450107657584688) (lf 133053792796736)) (node (lf 14429659287) (lf 15638077641) (lf 136905574121688) (lf 136355683172466)) (node (lf 100617059360903) (lf 16443482325) (lf 3293509) (lf 100617059360903)) (node (lf 7084346957107568115856) (lf 1089996469384528034) (lf 1597603) (lf 7084346957107568115856))) (node (node (lf 7453250302387237781643) (lf 4362592303) (lf 4501537042520552914994) (lf 16241942642)) (node (lf 14564139161) (lf 1695823) (lf 4722929499901061333084) (lf 14564139161)) (node (lf 11745468587) (lf 118211594469526) (lf 113259361976336) (lf 11745468587)) (node (lf 16443187381) (lf 136904835670185) (lf 13087653934) (lf 16443187381))) (node (node (lf 11745222795) (lf 581699) (lf 139104664576213) (lf 15369683030)) (node (lf 10335993998) (lf 62128917192783) (lf 1056879) (lf 10335993998)) (node (lf 4058562945784431853582) (lf 1117012018828214424) (lf 13087473688) (lf 4058562945784431853582)) (node (lf 100617260679318) (lf 1126030763894587562) (lf 113261912113206) (lf 100617260679318)))) (node (node (node (lf 1597579) (lf 9150449853405433594008) (lf 1974511) (lf 16107044922)) (node (lf 7748434236364146507923) (lf 56630687948871) (lf 66528440393817) (lf 16107044965)) (node (lf 1417385) (lf 133605092909203) (lf 8658034801) (lf 1417385)) (node (lf 106114751783085) (lf 6376087639) (lf 15369207836) (lf 106114751783085))) (node (node (lf 900812294652502150) (lf 106115557073053) (lf 132507057856689) (lf 13826023502)) (node (lf 12282159251) (lf 12175202411205714526218) (lf 1121530463204868280) (lf 12282159251)) (node (lf 11879653543) (lf 4353854988144777773126) (lf 3309923) (lf 11879653543)) (node (lf 63225878470707) (lf 1941733) (lf 1335392) (lf 63225878470707))) (node (node (lf 918828892453707914) (lf 1581121) (lf 134706483716275) (lf 16913031292)) (node (lf 50031738707979) (lf 4058707078566841499662) (lf 139105067245757) (lf 50031738707979)) (node (lf 7315365933) (lf 66526426882073) (lf 9664512016) (lf 7315365933)) (node (lf 4353710855362368127014) (lf 16040960203) (lf 11677728814) (lf 4353710855362368127014))) (node (node (lf 13892706439) (lf 1630403) (lf 139104664330421) (lf 136353804124246)) (node (lf 1253521) (lf 53331750395921) (lf 1007727) (lf 1253521)) (node (lf 97318524477583) (lf 4501428942383386017818) (lf 10201333784) (lf 97318524477583)) (node (lf 66524279136281) (lf 16175177933) (lf 15369420854) (lf 66524279136281)))) (node (node (node (lf 1105927) (lf 4501284810151336230938) (lf 1958063) (lf 13087801408)) (node (lf 1237015) (lf 118211393151111) (lf 4722911483303528562776) (lf 16913309820)) (node (lf 1876141) (lf 1089988771729391762) (lf 8657969217) (lf 1876141)) (node (lf 97318524493969) (lf 4722803383716721393744) (lf 136349911810076) (lf 97318524493969))) (node (node (lf 11476770955) (lf 139100905906333) (lf 1085498367919587504) (lf 1597530)) (node (lf 14429642887) (lf 7315529805) (lf 8389615675) (lf 14429642887)) (node (lf 12416589993) (lf 119311441748167) (lf 85771570872336) (lf 12416589993)) (node (lf 819754100241744018) (lf 4353927054535982596166) (lf 16107462768) (lf 819754100241744018))) (node (node (lf 9731956875) (lf 576496490592567344) (lf 1126034063570518194) (lf 15369617486)) (node (lf 1286173) (lf 114912858267791) (lf 139104127525053) (lf 1286173)) (node (lf 15906218155) (lf 136903762043093) (lf 138548129792016) (lf 15906218155)) (node (lf 101717107957927) (lf 15906463915) (lf 131953073193006) (lf 101717107957927))) (node (node (lf 1187857) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 835674)) (node (lf 12953297049) (lf 132505178595533) (lf 974943) (lf 12953297049)) (node (lf 131403384971431) (lf 53332555816989) (lf 136349643374616) (lf 131403384971431)) (node (lf 136901614297269) (lf 15906480301) (lf 136351656640566) (lf 136901614297269)))) (node (node (node (lf 10134610055) (lf 35738222026805) (lf 62129856946225) (lf 12885688384)) (node (lf 100615582834835) (lf 14564270279) (lf 136905641238745) (lf 16912449638)) (node (lf 56628540153895) (lf 16443416787) (lf 3178789) (lf 56628540153895)) (node (lf 132503030849681) (lf 576514084926324816) (lf 12215148598) (lf 132503030849681))) (node (node (lf 13624270987) (lf 1135012671898615964) (lf 1085497268139327664) (lf 835651)) (node (lf 1253401) (lf 14832771277) (lf 16980599027) (lf 1253401)) (node (lf 15637749897) (lf 118761685926086) (lf 9664151568) (lf 15637749897)) (node (lf 12148170901) (lf 1908841) (lf 100067235512366) (lf 12148170901))) (node (node (lf 113809185431687) (lf 12953559217) (lf 68727597867123) (lf 136353267253326)) (node (lf 8117414155484147122316) (lf 1071971074416656526) (lf 1139548160517701820) (lf 8117414155484147122316)) (node (lf 8707709976289488486540) (lf 136903762043033) (lf 100065759117336) (lf 8707709976289488486540)) (node (lf 828762948696850582) (lf 1126030764565872810) (lf 12214288438) (lf 828762948696850582))) (node (node (lf 10403094675) (lf 1679561) (lf 8121147447) (lf 16912449626)) (node (lf 1368227) (lf 132505178579089) (lf 778303) (lf 1368227)) (node (lf 1071953480082866318) (lf 139103053652125) (lf 100066027552796) (lf 1071953480082866318)) (node (lf 101717107875993) (lf 9298240007367613317292) (lf 1597498) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab62a6818b0b9d 0x1abe0c5818d0b85 0x1abc29d81890a81 0x10141c682ca8d5f) (w 0x101432c42cb85ce 0xa9414546b18806 0xb8c14e82de8d67 0x1ade23d83b68d6b)) (q (w 0x175235cc6af084d 0x175a35dc699080e 0x1aee35d84030816 0x1a2235ec18704b1) (w 0x15c235fc6830782 0xd542b946c186aa 0xb7a361c6a30d0a 0x1a0a362c06505f2))) (q (q (w 0xd9a360c69d0d82 0xd7414546c7854a 0xf0423d849686bb 0x91c12285be8d93) (w 0xf040c684268d97 0x1b3e25e85008d9b 0x1b4634c82f50a9d 0x1402369c13103c5)) (q (w 0x1b5e23d86d58806 0x1b6612281ed039d 0x1b6e138827507b9 0x1aca36ec1e903c5) (w 0x1b8617086df8572 0x164a371c18904b1 0x164a372c67906ee 0xefc24b46e78446)))) (q (q (q (w 0x1bae17a839e8dd3 0xd12376c24b0b85 0x9142ef40ab8156 0x11f433446ef8486) (w 0xe2c33146f188f6 0x121c33746f38712 0x19ca37ac6f10d3a 0x1bce3798665071e)) (q (w 0x91c12180730b81 0x1b8637082e28def 0x1be623d847f0be1 0x1be42fb84890d39) (w 0x1ae61e086b88df3 0x1bee12382430b81 0x39a37ec34b073d 0xa841e546ff8172))) (q (q (w 0x10f416084368e03 0x6c01747038a06 0xa7415283448e0b 0x1c261e083ba8e0f) (w 0xa2a385c3c10939 0x1c3614e829905ee 0x1c3e0bf803f07c5 0x952388c1bb036d)) (q (w 0xfb421a4713844a 0x18cc2d580148e2b 0x16fc03985e68e2f 0x177403380148e33) (w 0x95a38dc5bd0c9e 0x12d430a471d8486 0x1464303471f8c0a 0x143434547218bf6))))) (q (q (q (q (w 0x19cc28c861c8e47 0x18dc2d680148e4b 0x16f432780148b5b 0x185c2d180148e4f) (w 0x16bc31d80148b47 0x17fc2d080148b5f 0xd761ac835c8b43 0x1ca62d680690ca5)) (q (w 0xebc1d8823909b5 0x1952395c1170232 0x52396c5af00d2 0x1cc2e7472f80d2) (w 0x7a40e947318caa 0x1cd620c85048e67 0x1cde30c84190b85 0x19d22d8c5b10029))) (q (q (w 0x19fa39cc6810712 0x136239dc68b0712 0x5239ec3af0762 0x5fa2cfc5e50b3e) (w 0xd7c255473f828a 0x1d0e09a811a8e83 0x17b430f81ed0d11 0x199423e86888e8b)) (q (w 0x1d2610181e28e8f 0x5fa3a5c18f0235 0x12cc264474d80e6 0x199c2d5811a8e9f) (w 0x149629282768b57 0x1d461d783b109b5 0x16f634b85bd0235 0x1d2a3a9c4610955)))) (q (q (q (w 0x11943a1474b832a 0x3fc25584ad0762 0xeac1d884568e87 0x16bc1c485ac8eab) (w 0x1d6603485a28eaf 0x1d6e07f810303cd 0x18623aec06701cd 0x9cc1a347598eb2)) (q (w 0x9342e1475f84de 0x1d8e03980e68ec3 0x14123b2c19d04c5 0x118422b47678802) (w 0x1dae1c5839c8ed3 0x1db62ee819d0d49 0x18a23b7c461094d 0x1a223b8c50f0a2e))) (q (q (w 0x1a223b9c50b0a0e 0x18a23bac50f0a2a 0x1a223bbc61f0a22 0x1dde3bb85190a26) (w 0x16623bcc26f0535 0x16423bdc2250446 0x18423bec60d0446 0x189a3bfc5950446)) (q (w 0x1e06261861d060e 0x1e0e2ce85c70029 0x1d6e3af875b0029 0x16a631785a90029) (w 0x115204ac1bf0129 0x1c0a3c2c3ab0762 0xfdc1f047878326 0xfde20c82b1028e)))))) (q (q (q (q (q (w 0xd643c4c30b0681 0x4a607f812886b3 0x10ec21b82a70795 0x70422581b88f17) (w 0x48c0ca81808f1b 0x121c240866c8f1f 0x1a1428886a28f23 0xec425447758eea)) (q (w 0xaa421e4793875a 0xae41814795854a 0x1e5e17082e3054a 0x1e662e5834b0bb5) (w 0x163434583790ce5 0x54c0ae83e28f37 0xebc16083fe8f3b 0xa0414283028f3f))) (q (q (w 0x1e8e35f84228f43 0x9523d2c45f0935 0x44410747a78452 0x6bc10b420f8422) (w 0x1ea600280d48423 0x862394c3890e51 0x6bc0ea47ab844e 0x19541c886728f5b)) (q (w 0x3c40f7856e8f5f 0x1d160e686890e8a 0x1d3a3d8c18502d1 0x146c00047b3844e) (w 0xa743bc40018a3a 0x14760f781d28a37 0xb7a3dac1eb03a5 0x95228dc2e30a36)))) (q (q (q (w 0x61412c47b7843a 0x7ac0f685768f73 0x1ef612082628f77 0x43c08887bf8346) (w 0xe241c686528f83 0xdec26447af8f5e 0x1f1617d828a8f87 0x13fc27881af0435)) (q (w 0xdec11384c88f8f 0xe9a3e4c4f109d2 0x16321d3c1050756 0x16bc068879b0f66) (w 0x1f2e34584e90c0e 0xfe01e803f07cd 0x73a3e6c3ed07bd 0xbac3d147cf8242))) (q (q (w 0x4740a081828f47 0x1f4e11182548fa3 0x109a0e7c1af039d 0x1f5e1e087d585ea) (w 0x109a3ecc3ed09b1 0x11223edc3c10312 0x4840b447dd835e 0x54c0ac817e8fbf)) (q (w 0x1f8e097817e8fc3 0xe823f2c1f904c5 0xe2433b43a185ea 0x1ca439647e78d06) (w 0x1ca63d782c700de 0x1fa630283890c0d 0x19823f5c32709bd 0x1cc3c147ed88be))))) (q (q (q (q (w 0x61c2a847ef80de 0x5840c487f18bae 0x1fc635787f08fe7 0x1fd627b84e90e15) (w 0x39a3fbc1ef0c51 0x39a3fcc06f004a 0xe2430e47fb8086 0x1ffe14983448ffb)) (q (w 0x4a23fec7fd0c3d 0x105416f46d38da6 0x200e11385829003 0xd1a24cc3c10931) (w 0xa2a402c0250052 0x1c1c1a088078646 0x106416f4809857e 0x1bc3ac480b80e6))) (q (q (w 0x1040bf47598c32 0x940148344901b 0x204608a81aa901f 0x10d421d81390795) (w 0x205614b83469027 0x131a40bc10f0425 0xc74145481987d2 0x12b40e384749037)) (q (w 0x54c0bd481d894e 0xefc09083b8903f 0x111e0d784469043 0xeea411c2d3067d) (w 0x4f41e44825877e 0x109a413c4a70956 0x60a414c4fb09d2 0x1cc171482b8292)))) (q (q (q (w 0x1b4c0f3482d8832 0x159c2ad80148da7 0x42608480148ab7 0x13ec27483c1084d) (w 0x20be22e84c88acf 0x1622418c32509b1 0x1732419c663019a 0x132a41ac5cb071e)) (q (w 0xe342e7483786f2 0x146431548398b92 0xa141c3483b8a16 0xd740554385870a) (w 0xe1e111871c8157 0x20f627984e304a9 0x13c4271834d0735 0xf1c1ad84a6907f))) (q (q (w 0x129c09e84aa9083 0x211625e86789087 0x78a423c1f30e95 0x1d2c42388498362) (w 0x211e23c85008e97 0xe24425c50b0a01 0x12f4183836a909b 0x1e9e28687a6909f)) (q (w 0x1402428c51304a9 0x215636588538a2e 0x10da42bc45d092d 0xa8c01748598346) (w 0xa2a00ec13b003a 0xbe3ca843707fa 0x1b7c14582c107c1 0xd5424e413b854a))))))) (q (q (q (q (q (q (w 0x12fc26c485b8782 0x1f8e3f1818290bb 0xec16f485f8832 0x103428048618086) (w 0x219623d850090c7 0x219e15883f307b9 0x108a434c06305c1 0x26c19a486b85ce)) (q (w 0x21be04b833490db 0xe6a438c3f10235 0x12d42ee487386ee 0x21de1ba839a90eb) (w 0xe6a43cc2e9073d 0x4bc094487b86e2 0x21fe147833490fb 0xe6a440c375098d))) (q (q (w 0x20c369488386f6 0x221e2048500910b 0x22042ee48898baa 0x119c43a845d08ce) (w 0x222e25b850090eb 0x1054446c4c30a09 0x224620a8504911f 0x1aec449c3c10d6d)) (q (w 0x21c441348958bae 0x1c4425548719086 0x225644a85d4912f 0xe7244cc06901cd) (w 0x10b4253489b85ca 0x227e1ba8396913b 0xf0443548a18bba 0x1b2c28048a38812)))) (q (q (q (w 0xf3428248a58722 0x1402454c455114f 0x130c45448ab896a 0x17342e783e910ea) (w 0x22a6113821690eb 0x22b611380cd042d 0x22be19f80270681 0x22c616f802305b9)) (q (w 0x12aa459c2e5072d 0x174c41348b58406 0x14bc1d28894916f 0x149c170852d051a) (w 0xbb429d827700be 0x171417282f105ea 0x108a02fc5d10b36 0x68c13142ed85ca))) (q (q (w 0xe9628a85ce85e3 0x142c2e7452f8bae 0x21d429783ed0bba 0x22bc14c833e8b37) (w 0x21d622e84c68ba3 0x177428484c308aa 0xb74458829a9173 0xb7c458872e8537)) (q (w 0x22e2397c5c70b3a 0x175c1f484c3114e 0x17741ba84b507de 0x171c2cd828b07e6) (w 0xb9c212459b8ba6 0x22c61a48396884b 0x173a45cc5d3104e 0x94094459b8b36))))) (q (q (q (q (w 0x173245dc1e103c6 0x1424435459b8b36 0x145422888b8917b 0x145443a48b98bae) (w 0xf3445c845690eb 0x172417388750a0a 0x166c1f484c3111e 0xc3c39748758bae)) (q (w 0x21d2397c5c70536 0xfcc2ee84b506ea 0xc7c41348758712 0x174c43a828b0636) (w 0x172243ac59b0b8e 0x22f620a88b9917a 0x177445e872f1171 0x166c1f483f30582))) (q (q (w 0x21d42ed83c10d76 0xb062ea85d70b9e 0xa6a397c51510d5 0x1cbc2e4841505da) (w 0xf04160828b0612 0x1aec28a88750bb6 0xfa42e385d30bae 0xb062e785d50b36)) (q (w 0x17242e184091149 0x21c414d820503ee 0x174c2ce889d0956 0x12d4285840f0b8e) (w 0x172c24383ed0bba 0xe2445942ed8baa 0xcba435c3750a16 0xa6c2e48871851e)))) (q (q (q (w 0x121c176879910d6 0xc2418d831f0b96 0xfb41f785dd0516 0x171c2e982c1081e) (w 0xe242ea859b060a 0xc6c45b42c18b9e 0xda2176c59b063e 0x17c2eb486b8712)) (q (w 0x172415980150846 0xbb42ed83c10e5e 0x16742eb86bb0a2a 0xc641e783e90882) (w 0x171c15e828b061a 0x17e2ea859b0ba6 0x177425a837506d1 0xb04156805f07da))) (q (q (w 0x173c2cd83050712 0xb0620a829a80bf 0xda202fc05f0b99 0x103c28242ed855a) (w 0xc6609b81e4861b 0x17241e7c2e7072d 0x166e04381e28847 0x21aa397c02105c1)) (q (w 0xe2444f486b86ea 0x21741b8839690eb 0x17c43a85dd08c2 0x171c2e883490712) (w 0x10542eb85c905ce 0x2296230885c913b 0x227444648a19142 0x22442e8489d8b9a)))))) (q (q (q (q (q (w 0x227644e85ce916f 0x22e6173838b072d 0x22e41a680f10ab9 0x22442e488550b86) (w 0x175424386bb0bae 0x12d41ba85cb0716 0x1aec28048558b9a 0x130c42a85ce917b)) (q (w 0x21562eb83a5113a 0xb0441a84230b9d 0xdc415d82bf0692 0x177423088a5104e) (w 0x174c2e3828b10aa 0x17c2eb83a5113a 0x215609a83c88847 0x2940f288bf895a))) (q (q (w 0xd241a6855d0406 0x174c44785c91172 0xdd42e585d7074a 0x175c1d2889d0b9a) (w 0x1722211c5cf0846 0xd2416085cf1172 0x209c1b882bb057e 0x108c2ee8461114a)) (q (w 0x172c2e985c70516 0x17c2eb83a5113a 0xd1c0568366874b 0x149c13b4423867e) (w 0xb9c287839684ef 0x22761ba85cc8a4f 0xa3c35b45278a4e 0xd1c05383669173)))) (q (q (q (w 0xe8c35b828d067e 0x130c20a82b107ba 0x174c2e3828b00be 0x215c22a46b78bb6) (w 0x11ec28784c30746 0x215e2eb85d50782 0x225414680a7068d 0x17441a4836710ae)) (q (w 0xf0435d85c70d6e 0x17542eb83a50bb6 0x23060f882548d6f 0x172414788571129) (w 0x176c2ea87991122 0x125a42bc4c30b96 0x125e1e0847b0a1e 0xe9435b88570b9d))) (q (q (w 0x1ade207888c874b 0xdd41ce43a5874a 0x2256288839690af 0x225a461c3490735) (w 0xd5c1a080850172 0xc8c450459d8b3a 0x14bc41382e70692 0x105420785c90bae)) (q (w 0x2234231805f0ba6 0x11642ce85cf106a 0x173426183a508c6 0xede14783b68a5f) (w 0x167625e80cd06d9 0x175c44bc40f1025 0x1e6444a86c905ca 0x174c1ba888f0ba2))))) (q (q (q (q (w 0x176c2ea805f0b8e 0x1774192845d0a5e 0x173c2e683a508ce 0x20d42e388b68d93) (w 0xe9426183250d92 0x103c29385d68d93 0x173c44885c90a0a 0x17741a4852f0bb6)) (q (w 0x130c1d2832309b2 0x170202fc05f0d92 0xf0445c43a58492 0x17242e885d70b96) (w 0x171c2008415081e 0xe8c29785db0baa 0x17c26186c908aa 0x20e202fc4c30a0a))) (q (q (w 0x17e261805f1122 0xad2293c1410429 0x1b261ef83dd008a 0x173a41ac0e901a9) (w 0x13642ee48398a22 0x17a44ac37106ea 0x17e29785db1072 0xb42297c07501cd)) (q (w 0x7ac12c4839851a 0x22de0fe84aa9143 0x1c1245cc275074d 0x20404a41338266) (w 0xe9e13783a6812b 0x4b20dcc1030371 0x9cc189412d81fe 0x11ce1d884728627)))) (q (q (q (w 0xc5223ac3b108e9 0x4040a5431584e6 0xad613882b48297 0xc5a188c2730621) (w 0x3fc095431784e6 0x1c061d687008257 0x11c214cc26f0531 0x40c0db44718762)) (q (w 0x11de1d88476836f 0xf2236fc2710dbd 0xebc1ff43c9875a 0xf2e1d683ca87ff) (w 0x1e32382c1030e21 0x93c3f847118206 0x1fbe03487ee8f1b 0xaba07ec0fd0285))) (q (q (w 0xea41f5414384d2 0xa461338290855f 0x1b12050c0a106b1 0x19c41543598832) (w 0xfae28a86ea8753 0x2022362c26f0e19 0x443a546eb8ebe 0x1d2e25a884c8e1b)) (q (w 0x75235cc4030d71 0xe2c19a47f18492 0x20ae28c839a9013 0x21da426c38d073d) (w 0x145445148c58712 0x231e1c4836a9147 0x21b242dc51110b5 0x14541d0486d869a)))))))) (q (q (q (q (q (q (q (w 0x41e28f81068743 0x9da28fc5330a51 0x148c29042778a5a 0x3fe07f80148a43) (w 0x52086c10d0029 0x40400a4105820a 0x40e08180148203 0x52085c10b0029)) (q (w 0x16cc00a45238b4a 0x14b62dc80148a53 0x52299c5b70029 0x16ec00a457b8af6) (w 0x5629c80148b4b 0x46a003c0070235 0x4408d400d801a 0x46e2d3811a8023))) (q (q (w 0x1c0229cc63d0b61 0x9d408245a7826a 0x148e1328522820b 0xea208dc63d0235) (w 0x190429443a9882e 0x14b6323852c8a53 0x15ea299c6450a65 0x192c2d2457b8b0a)) (q (w 0x562a280148b0b 0x1ae22a2c47f0db1 0x142c46245a58a1e 0x16ce1c7884e8b63) (w 0x21b22dbc47b10b5 0x72c00845b98916 0x16ee14682dc8397 0x16fa325c4b510c9)))) (q (q (q (w 0x1ae612485c303fa 0x14120ecc1d90e09 0x1c08146d9897e 0x3342be4701801a) (w 0x78405a887c909f 0x21c369485b83c6 0x89438e486d800a 0x23261fc881290fb)) (q (w 0x232e22b831f08b5 0xc4a41bc227106d 0x23418948cd810e 0x1ee63dc843a919f) (w 0x1e0a468c22504ad 0x234e0068011000e 0x23560d6830508b1 0x78a167c2eb059d))) (q (q (w 0x7f446bc1b5015e 0x1b760d686dc91b3 0x141240cc8191025 0x82446948db8822) (w 0x10ea46ec5d3040a 0x1ae246fc4cb07d2 0xdaa35cc5c10df6 0x1de417048e1819a)) (q (w 0x239625c850091c7 0xb7a473c3f10875 0x101428048e98566 0x23b601080fe91d7) (w 0x1c2a477c4790f49 0x9dc29848f183e2 0x21c20a7c14f055e 0x1a44714277860e))))) (q (q (q (q (w 0x117c24b42af8006 0x14c625d8500892f 0x10da3d9c3790f65 0x88c12b487187e2) (w 0x21b6046886c91c7 0x11ca479c1c909bd 0x12e41b448f58392 0x23e6011834691ef)) (q (w 0x137a374c6e90869 0xf7247ac4d911ea 0x61438e48fb8576 0x234e2e988d291fb) (w 0x175a47fc2e90731 0xb241cb4901879e 0x240e183850106d2 0xa2a482c0a70681))) (q (q (w 0x20c2483c37d06fe 0x11ec2ea48318646 0xcfc04383149213 0xe8c222490b868a) (w 0x32c182836a888b 0xa8414e8434921b 0x10ec1538436921f 0x244e05383449223)) (q (w 0x24262ed89091111 0xe7a48ac2e7073d 0x103c38a49178f32 0x24660f482548e2b) (w 0x173448dc4bd0b81 0xc3448049099212 0x2476487833e9203 0x247e15282a90e29)))) (q (q (q (w 0x247620783ed123a 0x136a490c1ef0b6d 0x2440474923889a 0x1b2649186c8924b) (w 0x242a491c08903c5 0x1272493c281053a 0xdec1ce492983d2 0x1dae172876a9257)) (q (w 0xd12496c2e70739 0x1204443492f852a 0x7f413148878baa 0x24ce1fc84d89263) (w 0x79c0f281bb0371 0xd040588782926b 0x14c41c4783915e 0x1b7a41cc0e7068a))) (q (q (w 0xf0c14546df8636 0xd6c1ab828a915f 0xd8c1b0828a926f 0xc8c15f86b286c3) (w 0xa041e1881c8d67 0x24e61f9828a903b 0x24ee23581f70951 0x176249ec4810ba9)) (q (w 0x243441c48e591ca 0x12aa486c0b90682 0x8dc26f493f83ee 0x12b24a0c4c107ea) (w 0x4dc25649438402 0xfb420783c5086e 0x251e23588d2928b 0x17642e684b9110d)))))) (q (q (q (q (q (w 0x25260a881a6910f 0x14124a5c3491055 0x25042be494d8982 0x9da4a7c37106ee) (w 0x130c48042778902 0x17341ba88870692 0x17c150833e9203 0x24fe232893e92a3)) (q (w 0x103c2eb82e71219 0x240427684f5111a 0x12242df85dd06ea 0x172a480c8870baa) (w 0x17342ea8901090e 0x213c46349018b9e 0x2254182837f0b82 0xd6c1f9805f114a))) (q (q (w 0x175424385cb126e 0x130c27685d30b8e 0x9fc1c1405f88c2 0x8dc4a888270612) (w 0x229444684db081e 0x174c49f88d307ea 0x17c42184a70986 0x172c2df84610b9e)) (q (w 0x17342ea84870912 0x222448488871202 0x136a02fc5cd1236 0x233c22b484f87f6) (w 0x1224280488788aa 0x16ee15685ba9113 0xf840a8803d0295 0x22e435d83ef0876)))) (q (q (q (w 0x2256158841505be 0x16ee19785bb06d1 0xa2a467c1390791 0xc1c197490187de) (w 0xd241cd85ce9213 0x246e49e85d8921b 0x1e2249ec45d0e9d 0xa2c3f789518162)) (q (w 0x171c16e82df0526 0xc143c149538ba6 0x55c0a5478386d2 0x17c4a985c892ab) (w 0x11b425549538802 0xab4159878292af 0x22542ec84b912a6 0x1e0e472805f0b92))) (q (q (w 0x22561408469104d 0x1e0a4a9c4011299 0x24342e7891b1136 0x25661e281288f07) (w 0x136a4adc4690515 0xbb414d495d87ea 0x17242e985c7103a 0x176418384b900be)) (q (w 0x172c47286bb0802 0x226c4728401129a 0x173c486891b0f06 0xbb617a839c8537) (w 0x22f214dc29b0b99 0x6414847838972 0x16ea00cc333065e 0x11e43c14291860e))))) (q (q (q (q (w 0x17342ec829b0bb6 0xa04149890a91cb 0x10542e98818921b 0x117c25c805f0b92) (w 0x17642ed84c10bba 0xf416f48199136 0x243440c850492bf 0x17c2e484151186)) (q (w 0x10542dd48198b9a 0x172c3cc83071166 0x173425c88e51032 0xa6c2ed84790b9e) (w 0xa6e02f85c90bb2 0x234a2ddc45f0e9d 0xe0a3ccc231045a 0x107426348198502))) (q (q (w 0x13721cbc45f072e 0x223c14d441d8f32 0x201a14dc05f0b92 0xa8416e48078576) (w 0xc3c05983409167 0x258615882dc91cb 0xd023e2c2f70f89 0xac41604963861e)) (q (w 0x20c414542c184fe 0x10f2418c3ed123e 0xaec40d491f826e 0x25960d684489037) (w 0xa6c2e7889d0bb9 0x25a618d831492cf 0xf741ef82b30295 0x104426083ed129e)))) (q (q (q (w 0x246c2ec88b90f06 0xa6c4b385cf0b9a 0x23d214dc05f0b92 0xa6a3c1c28507f2) (w 0xb7214dc9670db2 0x105414d491b857a 0xcca02fc05f0b92 0xd74489429b860e)) (q (w 0x253e37a85009227 0x13824b3c3790991 0x10ec21a825f093e 0x12a4217826292d7) (w 0x13341fd84d111ba 0x25ac1b88398899b 0x142c2ee84cd0692 0x14642e185110bb6))) (q (q (w 0x12aa268c5150bae 0x134446e896b88d6 0x694469853b05d2 0x10ec21a81390342) (w 0x176c28c85c3099a 0x177428a85d70a22 0x1e6426d44d18a16 0x1c541f683c5093e)) (q (w 0xf1424f841c92db 0x1e6423584dc883b 0x10f41fd81a311a6 0x136a20ec41d086a) (w 0x127c14587990586 0x174c2e382a9078a 0x2374254496f8646 0x25bc21a84d307f6))))))) (q (q (q (q (q (q (w 0x176c28c85c3083a 0x177428a85d70a22 0x256a20ec4d10a16 0x1e6426f84dd07f2) (w 0x174c2e383c3078a 0x234c23584ae89a7 0x10f41fd81a311ba 0x6844a3495b886a)) (q (w 0x251e3cc843b09b6 0xfec21788dd04c5 0x256c1e28799128e 0x170c268841d128f) (w 0x175c28885db0a32 0x107628585dd0a2a 0x12941e2879904c5 0x11ac27044d18866))) (q (q (w 0x21640d0879911a6 0x171c35984d1086e 0xc02268c4cd0ba6 0x128427082bf01e6) (w 0x10cc1e2879904c6 0x23724b7c4cd054e 0x25bc21b84ad0342 0x1e624b7c4cd09a2)) (q (w 0x12a24b8c4df10b2 0xfec14588dd064a 0x1acc269897107f2 0x170c2e985c7054a) (w 0x175c28885db0a32 0x107428585dd0a2a 0x136c193828a92e3 0xf142698799057e)))) (q (q (q (w 0x174c2e382a7085a 0x234c23584da885b 0x10dc42c81a10f32 0x12bc26a826289a7) (w 0x134c21883fb11ba 0x10744b78971085a 0x176c28c85c30b92 0x177428a85d70a22)) (q (w 0xdb220ec5cf0a16 0x103c20e496f86ee 0x17c2e785150bae 0x25c61838368883b) (w 0x23da418c4c11061 0x13044b648f7860e 0x14442ed85190b86 0x14542eb850b0bba))) (q (q (w 0x15f41bb839892db 0xa2c23484dd0466 0xbdc17d86b309a2 0x171c1a4896d05ca) (w 0x14642e185cd0ba6 0x142c2ee85110bb6 0xe6628a85d70822 0x68446e896b11a5)) (q (w 0x256c26683c50876 0x1e6427044d1928e 0x1e62266c4cd1086 0x10b426e84af0412) (w 0x25c0e844cd899a 0x16cc2e546eb8dd6 0x3342df81af0dd6 0x17642e081e903fa))))) (q (q (q (q (w 0xdc42e984bf0956 0x12bc1fd88dc8b67 0x15f42d9842d09a6 0x11a4266837d063a) (w 0x134417b82fb0516 0x175c2ee84110732 0x145428585c30bb6 0x174c2e385190a22)) (q (w 0x10742e6805f09ca 0x824256405f8b9e 0x107619284748733 0x724254442d8952) (w 0x1336275839e895f 0x7840f280af0371 0x134e1d183b889a3 0x16ce27c84eb0f49))) (q (q (w 0x14ea2e3c4eb0b75 0x13ac1cd45d385da 0x13ac07985d28dd7 0x22742e785d700be) (w 0x3fa2e9c5cf0bba 0xd123d2c025010e 0xdd4415489d852e 0x251e1bb882a91bb)) (q (w 0x1c624adc0d10b3d 0x17da4b6c405080e 0xddc1ce497383e2 0x25de1cf85ec92eb) (w 0xfaa4bcc2e10bcd 0x34c4ad497b86aa 0xd341c5839e92b7 0x25fe0c4825692fb)))) (q (q (q (w 0xd62298c4810a61 0x342cf49818562 0x25e24c1c5ef0022 0x25b6200840512da) (w 0x17c24bcc2e90a79 0x102c38c49858812 0x26142f386e10be2 0x17bc2f28281053e)) (q (w 0xddc46349878802 0x260e00389829313 0xdd448182910bcd 0x13bc27388808523) (w 0x17e42f6888188be 0x240e2fa83e907da 0xd24481845f0dd1 0x17d427a840109ce))) (q (q (w 0x1ba618684c10bf2 0x24dc4c289610bcd 0x17bc2f286e90bee 0x139c14846e98802) (w 0x13d4277840109fa 0x17b426085f909f6 0x17a418685f50692 0x1152148c5eb0dd2)) (q (w 0xa42374c3250636 0x17c420485e7111e 0xa444b685f28523 0x13ec273889e8523) (w 0x25da4b0c2e51207 0xb9427d84e70692 0x67c0bf42918522 0x262e1ed850492db)))))) (q (q (q (q (q (w 0x5fa4c6c43102fd 0x4ac0c1498f8326 0xd24484499190be 0x13ec27a8291051a) (w 0x204c1f488808523 0x17dc4c384010bde 0xa442f4893712c2 0x17d41a485ef0bca)) (q (w 0x17c420185f30986 0x13042fc85eb0bda 0xf840b6843a8523 0xac417b83ef05be) (w 0x22e42f985bf0522 0x130c2f884030816 0x602148c7670802 0x26142f34881833e))) (q (q (w 0x1f62148c29112c3 0xf5428249858982 0xb824c9c43b130f 0xc6c466499580e6) (w 0x265e174884c919b 0x4aa4c1c5ef1305 0xba42f64999826a 0x56421d499b8a7a)) (q (w 0x1c64030897882b3 0x120c14d49798b7e 0x17cc175853c8537 0xcfc3d28344933b) (w 0x43c0c9878a933f 0x268e35f84269343 0x1eba4d2c2b90601 0x7ac2b749a780e6)))) (q (q (q (w 0x26ae4b483449353 0x16ba4d6c297102a 0x21408149af816e 0x26ce05b86f29363) (w 0x6da4dac7ad0d0d 0x26de22d84550382 0xd641b381fd01f5 0x421acc0c7050a)) (q (w 0x3ea4dcc43702ae 0x26f610189bb84c2 0x26f40f187110951 0x1a141e488290d7e) (w 0x10c41f04829830a 0x14144478829074e 0x217c095807b05ca 0xea4383882d02fe))) (q (q (w 0x34c43080430082 0x1bcc3d780030016 0x1a22414c9a701ce 0x2604342893711e2) (w 0x1ff42b780fb033e 0xd041308349018e 0x22c3f3899103c6 0x13a407f80d10112)) (q (w 0x1ebc31d868109ee 0x5fc41480e70de6 0x1b7c1a249bd934e 0xa5c40a882d05c2) (w 0x13043d5873a8dbf 0x163427884ff0a0a 0x50406880cb0c0e 0x1a0436f80ff137a))))) (q (q (q (q (w 0x269c073863b1052 0x72a3d5c6f30f5e 0x187c0ca825f04c2 0x1cec3e5887d08ba) (w 0x141444784c10d0e 0x22403f818502a2 0x1eac2d781810306 0x13a407388290dbe)) (q (w 0x181c3d789a70d02 0x12b44d1407f8de6 0x67413083c90d0a 0x13ec27480fb032a) (w 0xcec1498185014e 0x202c03d82e5105a 0x16bc0c18181008a 0x1fc4d986f30162))) (q (q (w 0x1ff20e5c9a70f5e 0x6140e580ed1142 0x15bc27f84e90302 0x1bcc05c85ed014e) (w 0x1ff20e5c9a700fe 0x13dc27f80ed0f6a 0x17b4053856f012e 0x47403f86f30172)) (q (w 0x5044c847ab8396 0x1ebc4d984ff0432 0x163406684f1134e 0x2e430386730f56) (w 0x26d23e5c6f300fe 0x89c3458505097e 0x25c27b84ff0f96 0x1bcc03f80b90bda)))) (q (q (q (w 0x1eac2c681cb023a 0xa7c14c407f8c0e 0x1eae1a383410397 0x1fe03f84190f5d) (w 0x5fa3e5c18d10f9 0xd541d048298826 0x40407f8182934f 0x9bc138882c9367)) (q (w 0x1cc05b86de936b 0x1f1c33d46df8832 0x26f639a87ae8f8f 0x4447881f70cf9) (w 0x15b40cf81910cf2 0x1c3406387fd01f6 0x217c4c8817f03c6 0xd041a489bd07b6))) (q (q (w 0x344044808b0fce 0x13dc27480430b5a 0x1b7c03980e70832 0xe2433a838b0cc6) (w 0x3ea4dec7af00fe 0x78c03d870d018e 0x1c3620c899102fe 0x3ec47882fd0cf1)) (q (w 0x202c27b84e90ffa 0xd2406889bd0cee 0x1cc073808b0682 0x15b41c586630f5e) (w 0xc0a4dfc07f0712 0x26fc07981f31372 0xd6449b867d0796 0x78c091816b018e))))))))) (q (q (q (q (q (q (q (q (w 0xa4c4da841903ce 0x22404583410e1a 0x20b42d680e701a2 0x198c36f89bd1016) (w 0x1fc1c486750716 0x1f1a1acc7af00e6 0x5041ac85eb0986 0x202c30280cb0e1a)) (q (w 0xd040688089137a 0x19d436f85ad0116 0x198c3d7807301ce 0x141403f838b0712) (w 0x26ea1acc7af0832 0x12a41b3470d818e 0x3ec0ce87a10792 0x19e23e3c07b0e1a))) (q (q (w 0xd7c17b867d0ace 0x78c38887c706ba 0x19dc4da85050e1a 0x34c00582e50526) (w 0x1b7c416899110be 0xe2433a838b0cc6 0x5fc03d818500fe 0x106407383590082)) (q (w 0x1ebc03989bd1016 0x1f1e0ce80fa8acf 0xc540df87a10192 0x75c28284530372) (w 0x26440c180d30016 0x10640bf807b005a 0x26f441682931016 0x10442f86750dbe)))) (q (q (q (w 0x1ebc03980e706b2 0xe2433185670682 0x1ff22b3c07f0716 0x78c0f4826104b2) (w 0x26440bf81850ace 0x13a407383590082 0x1b7c20c807309fe 0xe2433a838b0cc6)) (q (w 0x26421acc7af00fe 0x159e20c82df008a 0x6ac0e38433094d 0x98409b820f041a) (w 0x13a4450420f80f6 0x17ac053856d09fe 0xe2433183590172 0x1fd24dcc07f0716))) (q (q (w 0x12b433e81ef06aa 0x6540ce86790792 0xcec10789b90ffa 0x514022882d0526) (w 0x15b420c87e71322 0x159c0c285eb014e 0xd6405c80b10b5a 0xe2c33186750dbe)) (q (w 0x1fc1c487af00e6 0x159e0a4817e841f 0x16b420c8073041e 0x198c36f83590162) (w 0x1fc1c486750716 0x2c42d6407f8f5e 0x13fc399420f816e 0x223c33d435989ee))))) (q (q (q (q (w 0x1fd644786868e67 0x24924dcc28d0775 0xc6c1a24925861e 0x15324ddc297102a) (w 0x6240c3868505fa 0x7940f981b8937b 0x25541ee49bf83ce 0x22a439d495587ce)) (q (w 0x13fc0d783e70982 0x6e40f148a989e2 0x24d409481110262 0x22e445485eb1383) (w 0x162c02180410196 0x1d5c1c4860501a6 0x1054220807f01c2 0x152c07987fc9153))) (q (q (w 0x1cca4e1c18b0312 0x22b2399c3891152 0x223c454c687035e 0x22b24e2c4f109fe) (w 0x27142f686d3035a 0x1fc27884ff0e76 0x34c2c6867301c2 0x10544a687570c0e)) (q (w 0xe8c1de47338e66 0x22a44e2c4c308b6 0x13c427b84fb09fe 0x19cc0708347051a) (w 0x22a603f85cf0242 0x1054454894d0d15 0x1b4c3f3858d0bda 0x2532454c0e100fe)))) (q (q (q (w 0x84433d49c7882a 0x271c39d8227138a 0x13c427b84fb09fe 0xe242e681210196) (w 0xe242c585eb00fe 0x1b4c1a3828d1152 0x344044808b0fce 0x38403f87330fd2)) (q (w 0x136c161838289e3 0x223c18a473389ba 0x22a640a89bb000a 0x1c72278c0e109e2) (w 0x6bc30349bb8312 0x7543fa80b90bda 0x25c05c85ed0242 0x1fc2e784f709fe))) (q (q (w 0x39a3fac4f101ce 0x1e4c34a49c989e2 0x12ac22e87c89397 0xd5c20a86e08f93) (w 0x181231bc6370676 0x3b42c586370f92 0x22843fe83590712 0x25c4e180a70ada)) (q (w 0x19f41c484e909fe 0x162c2a5837b134e 0x22843fe80ed01e6 0x270c33f856d0242) (w 0x13fc27487390b9a 0x29c3fa838900fe 0x17aa1acc4f101ce 0xd643fa86378712)))))) (q (q (q (q (q (w 0x17b21acc4f10dfe 0xe242a546378c6e 0x271c1ac47c98a9a 0x15bc1c4856c86b3) (w 0x173c1c485cc8feb 0xd643f349a780fe 0xc6c19b86e086b3 0x1a141c48678866f)) (q (w 0x1d141c4867c9387 0x1f9c09083ba8e8b 0x18dc27b84fb051a 0xefc4d384f10dfe) (w 0x273e15982e2939b 0x2c43ab8411139a 0xd644e189c9016e 0x7bc2568744939b))) (q (q (w 0xe24344474583d2 0x4843f349d18cfa 0x27343a281d3134e 0x1bfc31b84f709fe) (w 0x29c3fa809709e2 0xcec4e741d39392 0xd644e1841103a6 0x272405b80b10eae)) (q (w 0x69e17e81a683a7 0xd6615482a10689 0x2552278c05502d1 0x74c3d74745881e) (w 0xd0401181ca83a7 0x8449a41cb868e 0x1f7c31b47579382 0x1f9c046818b0da6)))) (q (q (q (w 0x269c4e187290f92 0x14c03f84fb09fe 0xd1c208806f00c6 0x74c07287af05b6) (w 0x1fd604683408fbf 0x74a3efc7df0a09 0xd9c1a047298e52 0x79404681fd1393)) (q (w 0x1bc072807f0da6 0x3c439481d30f5e 0x273e0da86d2939b 0x270c17b891b0875) (w 0x269c28181850316 0x270c3ca828a9237 0x1d7c0c2818b1236 0x1f244d387390a06))) (q (q (w 0xd1c18d87af00c6 0x5a40e980e5068a 0x23436986370242 0x1fc27d84ff068e) (w 0x1ca403780e500a6 0x1f9c0e987af134e 0x23460c388d08e73 0xd2424e83c11385)) (q (w 0xcac4e883cb087a 0x7f40fc826108e2 0x2734040808d03d2 0x13a436981e50362) (w 0x1bc072807f09ee 0x1f9c26187290a06 0x74c39c82d70526 0x130407683850f5e))))) (q (q (q (q (w 0x209421e40818fbe 0x5a40c2818b1386 0x13dc27d84ff0242 0x18c3e489a700a6) (w 0x18da195c1d30f5e 0x1f9c281832b0102 0x1f7c39c82d7051a 0x1ff2040c1d30f5e)) (q (w 0x1cec3f4808111a2 0x13a426089a70f92 0x74c3d7806309fe 0x11d425440818fbe) (w 0xffc1e0828513a2 0xf84260843d1386 0x13dc27d83bb12aa 0x4c40d887e7023a))) (q (q (w 0x43c0a5812f026a 0xa340da88b90252 0xd1c16c82d705b6 0x1fc09686d3011a) (w 0x1bc034808101fe 0x74c3d780e50ebe 0x2d4057871680ff 0x26c2096c0e70103)) (q (w 0x74e0f281e1016a 0xb66087812f0f79 0x78405a81290222 0xbec3bc432b83c6) (w 0x1fe03f86f289d3 0x240227bc09b0a39 0xa843bc451d8f2a 0x1bce14f87788c6f)))) (q (q (q (w 0x1044394c3c30869 0x136c0de81b68e73 0x24dc443473b87e6 0x1154046873b04e6) (w 0x1cee374846108ae 0x23439d8119036d 0x1cee230845708aa 0x1cec3d7c7050955)) (q (w 0x118422b8455011a 0xf7c15e83e68e77 0x1ef6284888a857b 0x109a3e4c28f05a1) (w 0x1fc02f47df85d6 0x1b2c3b085e08fcf 0xf2408881b68d97 0x115c22a808d0552))) (q (q (w 0x1fa628a89148ec3 0x174a3e7c7cf00bd 0x12243e786cb049a 0x17cc3f485ec8d97) (w 0x1fa434c47cf8bce 0x1f3c36586590d06 0x1fc282888f082e 0x1cec3b084a903d2)) (q (w 0xc341a48457035a 0x103c1f883de8d97 0x23436587ae8ec3 0x25ba365c45708aa) (w 0x189a3d7c4ff09e6 0x14b23e7c5530336 0x1ff6349800d000e 0x20960ca818f000d))))))) (q (q (q (q (q (q (w 0x23460ca818f0e01 0x182c00680070b41 0x3400385ac9203 0x167c12485a0922b) (w 0x181412485ea9237 0xe9612683a492df 0x1eca4d3c12b02f5 0x105c0be49c388be)) (q (w 0x40407f817c939b 0x274608d800d000e 0x23b24e9c3770bd5 0x23b60bf817d0076) (w 0x2742463c307118d 0x442d149d18022 0x27563108007001a 0x275e209819311d9))) (q (q (w 0x168a4ecc4131341 0x104c0be49db80da 0x277e1bd85c693bb 0x2786033806d0219) (w 0x276a4f1c08903cd 0x1b408049db80ce 0x27742098181028a 0x31c48249dd8326)) (q (w 0x279e1a5861a93cb 0x17ea4f4c2e90739 0x27ae07886ed8dda 0x187c4f483790c39) (w 0x13fc27580e90b06 0x1842a080730c32 0x186a4f6c0f113d6 0x39a4f7c623051e)))) (q (q (q (w 0x7d42f049ed93da 0x27c62fd89d50492 0x60c0c08147026e 0x134a4f9c41701e2) (w 0x56c31283df0782 0x13e40fa89d50326 0x4c408e841709fa 0x27ac0b580f10c46)) (q (w 0x178412485fa93eb 0x3c431489f513ef 0x3c40a389f093eb 0x27d410189f693e3) (w 0x27cc09889f102fe 0x27ac078841713e7 0x80c2e3862893d7 0x160c2f08379044e))) (q (q (w 0x187431380e90492 0x3c44f584c30bf6 0x27da2e3c9ed01c6 0x171e07885c7014a) (w 0x171c31584c113e5 0xb3a4f5c41701e2 0xab430c84ff09fa 0xb3c4d08624859f)) (q (w 0x27544f883f507c6 0x18840fa820303fe 0x105c2e3862b0982 0x1842a0807300a6) (w 0x3c44fb80f113d6 0x1bf2167c0f10dda 0xc7418945c785d2 0x11ce3f584728dfb))))) (q (q (q (q (w 0xb3a3f5c1470305 0xe0c26c49a18df6 0x13fc275892a89b3 0x27b61fd89d893d7) (w 0x18544f686cd0c1d 0x13f427582e913d6 0x90c30686130c16 0x1bde37b80e68d9b)) (q (w 0x3a42c086cd0c0d 0x180407380610a7e 0x268430580110dee 0x80c0fa82cf0486) (w 0x1b407346cd83fe 0x1c5c2e385ae8def 0x16a42c280150eb6 0x1b403380610fde))) (q (q (w 0x91c27f84eb01ce 0x171e3668203059e 0x20e427f84eb122d 0x173c17484ff09fa) (w 0x3bc29d87ef0b92 0x26861bb85cc922f 0x1b3410180c7122d 0x31e2e382cf048e)) (q (w 0x39a266c4ff0999 0x13ac4ba40c7818e 0x914123897909fe 0x3a42bf85eb059e) (w 0xb3c12280c701ce 0xb3c12280c70bda 0x1bbc16740c18182 0x11c62398470818f)))) (q (q (q (w 0x11ce17482f50cb5 0x171e1ba83770b31 0x183c30687d70a7d 0x90c27e84eb0c26) (w 0x64c0c886070d9b 0x90c20b817f030a 0x38c0638203059e 0x1f5e16786fb0182)) (q (w 0x240448bc60b0021 0xb3c12187d713d7 0x1f5e06381ff03ea 0xe7a4f8c24313d5) (w 0x18041a5853f05d6 0x183c20c860701de 0x49c03689dd0302 0x2430986fb0c06))) (q (q (w 0x90c27f84eb000a 0x80c0ff89f102a2 0x1f5c16780c703ea 0x181c1a5887283ff) (w 0x180c30984ff09d6 0x3442c080c70406 0x1040ff85a10c0a 0xb3c12180c10fae)) (q (w 0xb3e002883483ff 0xb3c3ad808b13c9 0x2943eb804103fe 0x1b4a060c0c1018e) (w 0x31e05c875b0112 0xd9c1ed87a11015 0x5ac09881fd0f16 0x2e40f3829902ee)))))) (q (q (q (q (q (w 0x14140ab8117053e 0x2e40f3817701f6 0x84c17c893683ff 0x5540ff80f300fa) (w 0x4c43af8115022e 0x79c14c816b003a 0x18920ffc29f0172 0x1f431482fd0b6e)) (q (w 0x188c02789370c3e 0x3cc4c085630c42 0x27441448366859f 0xb3c07d81fd03e6) (w 0x5ac0bb829903fe 0x3443af81e9018e 0xd1c00e8341053e 0x79c09880e30116))) (q (q (w 0x2e4060875b0112 0x23bc4e28610803b 0x7dc309894d0c2a 0x5dc0ff80110c1a) (w 0x7412186fb0c16 0x13f427c84eb01c6 0x47406880c103d2 0xd2404481e70262)) (q (w 0x22c1a3828d0682 0x1c3200ec0b90eb6 0x23c430780c7833e 0x183448b81f70c26) (w 0x13e427582430ac2 0xd2409880d10182 0x22c1a0808903ce 0x31c1a041778172)))) (q (q (q (w 0x31c3858624818f 0x188c4ea81f70c52 0x7a427c84eb02ee 0xd041a4813101a2) (w 0x98404481e70116 0x64407d40c78172 0x10640bf8261018e 0xa7c06880c10532)) (q (w 0x1d6c04583470682 0x181a00ec0b9003a 0xfaa063c5cf0496 0x74369417789fe) (w 0x7605c875b0112 0x7fe2c088730c09 0x1b4a00ec0e30039 0x13cc4c442cf8172))) (q (q (w 0x2752386c61f05f3 0x1c3430e47d783ee 0x7406980cb0b06 0x1c3605c87ab060a) (w 0x32c30382f90b01 0x2e43d5830501a6 0x7438682430c0a 0x23b403d80fa8e1b)) (q (w 0xb3c386841910c2 0x104005875f0182 0x75c05c801d01a6 0x164c45185868e1b) (w 0x19da41ac5970b22 0x19f432986791146 0x5fa451c83505f2 0xbe42be48ef882e))))) (q (q (q (q (w 0xbe430248f18b9a 0xdaa48bc24b0b02 0x15624c4c4ff09e6 0x15b24e2c59706aa) (w 0xb3a4f8c67d06aa 0x9840eb804111de 0xb3e00e803b0e1a 0x1c3605c880b0f55)) (q (w 0x23c2376c6fb0dd9 0x31c3d58305122e 0x2e400e80d30196 0x184c1aa887291e3) (w 0x13ac2b085810c0a 0x24aa48bc0c109fe 0xfec43085dd05ca 0xd541d085d70822))) (q (q (w 0x157429d815f06ee 0x234c2ed85cd0afa 0x31c47889170496 0x7e413080f304ba) (w 0x13fc27586ed03fa 0xd406980410182 0xb3c0f381bb003a 0x7416783a90172)) (q (w 0xd61ac83ca803b 0x21e2063c2eb05a1 0x20e2167c4ff09d6 0x181c17482cf0692) (w 0x13fc27e86010a7e 0x7437f807300c2 0xba441c43a18172 0x23c605c84ff09fa)))) (q (q (q (w 0x10f434487090d09 0x23c4341861f03fa 0xd1414684fd09f2 0xd0404681e7023a) (w 0x16dc32d48f18172 0x1cc40fe843d0cbe 0x23c430c85690cb2 0x1cc637f80c103d2)) (q (w 0x14dc17cc0cd05f1 0x15042a6854b01da 0xa6449383590e62 0x2340f3817902de) (w 0xd041a288e5060a 0x1d6c039806102c2 0x90c05c86ff00ce 0xc1417c854a8e63))) (q (q (w 0x153407685370f56 0x1bfc03980610a82 0x741d082430172 0x19dc2db856c91e3) (w 0x20d4066867d0cf2 0x440af83e91146 0x7cc12e843d009a 0x20d606081e901da)) (q (w 0x18a42db87950c49 0xa0c41a85630c46 0xd9c01a86c704fe 0xc1412180c103d2) (w 0x2340f381310616 0x20d605c86ff0396 0x275401787e90c49 0x7dc25286210c32)))))))) (q (q (q (q (q (q (q (w 0x5e40b7883503fa 0x2340f3813102ea 0x1d7c27f81cb0616 0x19c03980610172) (w 0x20d61a482430dfe 0x57c34283e90f45 0x5d40bc804d087a 0xd9c36381e704fe)) (q (w 0x72c01a830b011a 0x195406084fd09d6 0x1a040f9801103fa 0xc0421d404d83f2) (w 0x9740264175850a 0x20d430f80ed04c2 0x1cc030873111e2 0x7437f80670eb6))) (q (q (w 0x1361d082430172 0x17342be82f90b9d 0xd5416742f98496 0x180429f86130c0e) (w 0x1a417c83a18ac2 0x1b4c182808d0206 0x173605c875f0682 0x172217cc30505f1)) (q (w 0x92c2e7853b059e 0x10f42db85d68e63 0x2341a382d705b6 0x1fbc36980350baa) (w 0x176c2ae85cf0e62 0x2e406081e90496 0xd1a2eac1f903fa 0x1d6c21e808d05ae)))) (q (q (q (w 0xb5e05c80690822 0xf400683f102bd 0x183c16b80750066 0x1b4c01a860d0b6e) (w 0xce309860b0172 0x181a0afc3eb0c1d 0xd242ea85610066 0x984079825d0b9a)) (q (w 0x3b40fe81f303f2 0x7437f804d0dda 0x79a00ec0c103d2 0x1bb410981270376) (w 0x21e430040338182 0xc6c0178411009b 0x13ac0148805133e 0x182c001875f09fe))) (q (q (w 0x1584309860706aa 0xb5e229830c805f 0xb5c40a82cf0c01 0x183c01781e7137e) (w 0x181c29f83550b6e 0x7cc13080f31202 0x2e40f480350066 0x184c0608561000a)) (q (w 0x602017c01d0c1a 0x1bb403682d7882e 0x17360fc81370262 0x1b42eac0d501cd) (w 0x1722398c0050006 0xd5417c8815132e 0x173c2ed855d0a76 0x3b4079824b0e62))))) (q (q (q (q (w 0xcc06084eb005e 0xbe00e80b90b9a 0x1faa17cc5b70c1d 0xb5c0d58731882e) (w 0x240412189d48357 0x3ac03681aa85af 0x39c16b89dd01aa 0x7dc376812700da)) (q (w 0x142e6802f03fa 0x2e43af801d0006 0xbe37789f6803b 0x6ae03680671235) (w 0x1736076804101a9 0xbc073826102f6 0x260a3d1c01d0356 0x1e8a3f7c9010492))) (q (q (w 0x5ec0a2891b016e 0x8240d587ef031e 0x1e8e00e802f040a 0x20d630383770b01) (w 0x444c182490c15 0x63c0a389cc90f3 0x81410487a310f2 0xb3a3d1c01d005e)) (q (w 0xdaa451c3410692 0xc144b780cd06ee 0x3b42bf85ed1146 0x2c401784ff09e6) (w 0x18429e82490e32 0x9240b08005134e 0xdac0d588ee86d7 0x8241248983031e)))) (q (q (q (w 0x228e00e802f040a 0x175608080250ba9 0x9244c181471145 0x7401782050412) (w 0x21e40a389a69147 0x5142ea48ef800a 0xd141a483ea8bab 0x13fc07389d70c1e)) (q (w 0x17544d380290a7e 0x3cc30388ef0fde 0x17fc0768209040a 0x7401782610f46) (w 0x17544d380251146 0x81410488ef0fde 0x98407685ff0f46 0x1756451801d005e))) (q (q (w 0x1804174897512dd 0x14fc30385d500e6 0x13ac07680f30b02 0x74451802f09fe) (w 0x1ae412585de8bab 0x175600e85d5074a 0x25ba3d1c3ed086d 0x3b42bf84eb10e6)) (q (w 0x17dc01785ed06aa 0x924060855f0baa 0x4aa451c4ff003a 0x5fc0be806d0262) (w 0x13ac039804c91df 0x1361aa83a509fe 0x4c609883d50f15 0x183c098804d0301)))))) (q (q (q (q (q (w 0x182c0f4860d0b6e 0xe9430980c10ac2 0x1cc1d0404d8bbe 0x175400e804c8263) (w 0x5fa026c5051146 0x177c1d2804d0262 0x228c2ea8077003a 0x6740af404d8182)) (q (w 0xe9401784ff009a 0x184c1aa801d0bbe 0x30445185610baa 0xe9420b88a30c0e) (w 0x13600e88a30bbe 0x14fa098c30f0f55 0xbc451804d01e6 0x19c00a404d803a))) (q (q (w 0x21ca0afc06d00c2 0x1bda1d0c4ff09d6 0x2e43ad45d5816e 0x15c02e875a9147) (w 0x37c07d405d8172 0x23c64d8852e81bf 0x171c2c5837b0cfd 0x1fb63f6865c8b8f)) (q (w 0x126a480c5c70735 0x16ca48bc4f909d6 0x118426d45b386aa 0x25d602a82d0924f) (w 0x136a375c4ff0dd5 0xbd442b49bf87da 0x1e6e2e3879a90af 0xc9c48382bf0705)))) (q (q (q (w 0x263e20b898e939b 0xf8c1f084c31171 0x1d860a3876093af 0x12a425582a910a9) (w 0xc9414088be93bb 0x109a45fc9dd08ea 0xa141804427880e 0x113e22788b893e7)) (q (w 0x1f661f688f30fb1 0x23ce26d89cd09bd 0xc1c470c4bd11c1 0x242c0028298939b) (w 0x1fc46e49f5862a 0xde01b804e91bb 0x8f611e8115047d 0x1dcc34585110d55))) (q (q (w 0x20ec391861e847f 0x1da625f87688e47 0x246c3b9c1fd03c1 0x46c08180ff05ae) (w 0x6743ea85f285af 0x3cc29e85ed030a 0x20ee20b85048fab 0x92c2df8241099e)) (q (w 0x17a402684ab0392 0xa44cf491b8492 0x6ac4d3817b0006 0x246c087815306d6) (w 0x12b41df87d504c6 0x17b41a685e9009a 0x13f4275834901da 0x16fc2f282430bc2))))) (q (q (q (q (w 0x17b20bdc2490496 0x157c0bd85f706aa 0x7f4256417b8492 0xdae07f81d28357) (w 0xd3e1a5834f0add 0xd3c2bb834d0d11 0x19941aa856a869f 0x246e04681b88fab)) (q (w 0xeea4cfc1c108a2 0x10cc41443bb851e 0x1862414c2a70792 0xd3430f49a7905a) (w 0x27de12185630c36 0x12ac31483550c3d 0x741a081e3133e 0xd242b189f70172))) (q (q (w 0x23b200ec17b0486 0x1736139808b0b9a 0x27de1a787d50cdd 0x2240f189f983fa) (w 0x5fc1a0804101aa 0xd2407680e301c2 0xddc47045cd8b9a 0x13fc2cb868913f7)) (q (w 0x1e84405829893fb 0xd1422983150502 0xd3c4fe87d50682 0x3543888043116e) (w 0x78c28281270112 0xd2407680e103ca 0x5ec2e68261033a 0x27da1a7c077003a)))) (q (q (q (w 0x14140448711116e 0xd2407081e30682 0x9841a7830508a7 0xd3e00e817b0b9a) (w 0x267c1aa88b70aa9 0x384229854d03c6 0x9841a7819b0a6a 0x740bd83490b9a)) (q (w 0x15a41a68650869f 0x17360e081e088a7 0x78a1a7c417069d 0x22dc3eac341133e) (w 0xd3433e866303fa 0x15b4070867306aa 0x740bd8349069e 0x27fe3ad8716869f))) (q (q (w 0x280619f82a10ba1 0x22fc23a83c302e9 0x1a1a0bac8b70356 0x27e2501c575069a) (w 0x2343ad49f9809a 0x17541a081e300ce 0x5d22eac0b90dfe 0x2744267844b02ba)) (q (w 0x48c0e082630a0a 0x78c039816f02f2 0x22dc3c980e703ca 0x97c40f824082eb) (w 0x63c08d88d082f3 0x11840bc8263032a 0x5e60ee81c10372 0x63c13184170fc1))))))) (q (q (q (q (q (q (w 0x1f844e8444b8e86 0x22fc0ce84130eca 0x25c42b647438f26 0x207e27f84f3069a) (w 0x19cc2c687b30d15 0x1e6c2758a03103e 0x162441987ae903f 0xab440f86630cca)) (q (w 0x9fc07f8051008e 0x98c42a816b04f2 0x1d0c08a81c90eca 0x2d40d5812308ba) (w 0x1e4c0bc81e10896 0x5d405780e501da 0x17544fb88b701e6 0x740bd89f9069e))) (q (q (w 0x3416b40478692 0x14142678263031e 0x3fa028c46b0f26 0x98c13c8231001a) (w 0x144209817110aa 0x784091804708d6 0x2bc05a80e502f2 0x1e4c07980ed02ea)) (q (w 0x17544fb81ab116e 0x5ec00e834f13f2 0x8c4131401d8692 0xf40be4047831e) (w 0x14620b894c807b 0x1ae445b80b90fa9 0xd541a685db0b96 0x74376855d0b9e)))) (q (q (q (w 0x76125834902f6 0x186a0bcc0f10dd9 0x12b4314834b1226 0xb413f82ab0546) (w 0xd240f28123024e 0x5ee05286170c42 0x241425589e70c51 0x32404a83210652)) (q (w 0xd2407780e902f6 0xbc30f80a503c6 0x90c0bc80f10182 0x524387401d803a) (w 0xf601e8180812b 0x12b425483250a39 0x5ee26186ca82f3 0xa8e09c81350301))) (q (q (w 0xb5e31b882905c1 0x1ec181835d0f8d 0xcfc15084ac869f 0x147625f89268897) (w 0x27da2aec28f1011 0x129a2eac349095a 0xec414483ad06ca 0x148429546378506)) (q (w 0x17cc17385e68a43 0x1ae628a84268a57 0x1e92365c28506c9 0xce4466470f84e6) (w 0x1d0e1d688548673 0x201a040c0b90101 0x9cc40d47a584e2 0x201e286887c8fab))))) (q (q (q (q (w 0x1c0240dc40f1299 0x12fc39d47018022 0x1ce617d87388e77 0xa6a2ddc5070b75) (w 0x45c4f6481f871e 0x23360a3898e90ab 0x1f623d1c40f0f45 0x21e43f747d98982)) (q (w 0x21e625a88ac8fdf 0x207213bc39104ed 0x120c48443918506 0x174e03f85d2903b) (w 0x24b2096c6ff0259 0x10143ef48ad8a2a 0x25620b80948fbf 0x2aa225c35b0895))) (q (q (w 0xe2c2dc40ab8012 0x20de25b88368b73 0x264244ac2891129 0x145c3e549058832) (w 0xcde13983368f97 0x211a493c79313b9 0x145447548478a0e 0x24b628684c891d7)) (q (w 0xdba460c5111181 0x103c4c94971871e 0x264e1c4839c9323 0x22823e1c50b0f85) (w 0x104c28249dd848a 0x27b61c9832e93cf 0xe5a371c2470dc5 0x106416b439789f6)))) (q (q (q (w 0x1ee628987b885af 0xe6a364c4c10d91 0x11415a49f98712 0x1c02501c3dd07be) (w 0xe3c40e47018236 0x22b61c688ac903b 0x1fa2502c389128d 0x45c4ec47e9871a)) (q (w 0x211e259884693b3 0x24aa1c6c38d11d5 0x146443e48eb8a16 0x24261c7890890fb) (w 0x1b8a1c7c38f11ed 0x139c1cb46e38a2e 0xb5e42f82d6872f 0x25d2364c2730d91))) (q (q (w 0xe2e1c5828f05d2 0x11de465847708ad 0x24d247bc01f11f1 0x100c44948f9824e) (w 0x13fc27589769127 0x10da4bbc249003a 0x7244e84a07894a 0x13cc06688c69413)) (q (w 0x283600187a89417 0x262c0c14a0f81ce 0x262e172841905be 0x26760cd819d1339) (w 0x17cc17580f30a79 0x179c4ce81810826 0x92c2df802f1316 0x266a4c5c9770492)))))) (q (q (q (w 0x25dc124802f01e6 0x267601489989337 0x3cc29e82f50bd9 0xbc21e8a118be6) (w 0x16fc20c82e1133a 0x179c4bb82e50496 0x262e4c582491336 0xbc4c5819d1421)) (q (w 0x25dc124824b0b7e 0x16fc4bc85ec8b7f 0x926124824b12ee 0xeb40ae89d111a5) (w 0x17222dfc43d0876 0x104429d85cf05d2 0x13ac44149778826 0x74375498b89fe))) (q (q (w 0x3b42e7857d1342 0x8b413146eb8496 0x26864e8899b83e6 0x284633082e90aad) (w 0x284e29b82e90b0d 0x285600e8a111316 0x1cc40583d702fd 0x13ac41b8672942f)) (q (w 0x10ec1f4868b0b1a 0xfb450b8a1505ca 0x3b44bb843b0dd6 0x1bae172824b01e6) (w 0x41bc01d1315 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,6612357715470792692375182931247176),(14,5973205051),(23,12886392895),(25,614076294751009676923738579007),(26,1117020815122301078),(27,918828893460463757),(30,1071953480082833547),(31,1126030763894104203),(35,1139516820946280621),(38,14429921343),(40,2072751),(46,968374534997680271),(47,95663820357678),(63,95),(64,100615448510550),(74,1126029661027295371),(80,118211795427475),(85,8412683683694915035271),(96,12416393279),(99,34156213111191290666688526),(111,544751652661578232786224021644),(126,1342097980676988938),(127,873790146729820294),(128,873792345753075846),(129,873796743799586950),(130,124804368777350),(131,14315123789751604543522),(132,873791246241448070),(133,873793445264703622),(134,873797843311214726),(141,107214464712872),(148,95668787273862),(149,100066833784966),(150,824243403734728790),(152,8966086007002491936902),(153,109962371203209),(157,589328375810464763713057996970),(161,1486230763086635018),(165,95669055742090),(167,277331515718236839119298248765),(172,8892402629995650326701),(175,96217066496016),(186,5050854839743697242321554198675600),(187,508960090112909329),(188,5050916750348032557577212066726064),(189,1121530463943147702),(211,596750272947444991838423187624),(213,1121523865061171383),(219,100067639189650),(220,133052988022930),(229,968389382431228047),(231,35667554709024130099240998),(233,873799495061913738),(236,101716839293074),(255,5755960665082306428986),(263,118207634554970),(264,36876480528639309231087642),(286,138551351550108),(287,16913465473),(292,12214329403),(315,4243215057748501389391),(328,119309226336310),(332,113263121064070),(333,4243174525351855054870),(337,1071984816164249742),(343,8781614063769106317451),(346,113263389532298),(350,1126030763894612138),(352,963884683359789250),(357,508960089509019718),(359,436897547668676625),(363,70427825131357038657519750),(364,76169447907695388718850204),(374,4722875442960161013777),(376,1085473625686343849),(380,72540013752867680019742745),(390,2048241),(392,133055269994707),(393,117661972979858),(394,133055135768722),(395,133055269986450),(396,824256049930616982),(405,76169447907697038590328988),(411,71939498959767378251604110),(412,14564352151),(423,37887399695131485584201289015999455388),(428,128107534688406),(430,8412692696941886718105),(432,9187505488733100589209),(437,7158165463545855164550),(450,16913244316),(451,576496490391142429),(453,33249260505578484384784401),(454,4501537040870077489214),(455,517964540790104138),(456,9298280542513911234761),(459,2535603294400293739227754827317336),(460,1121523865061171369),(464,436899197540098077),(466,11677458487),(467,16242204871),(468,11745411211),(475,35667370430758769427931215),(477,35667370430758768689668134),(484,131957033337000),(485,136355079848104),(487,38689795628729639025442895),(501,508960090515767313),(507,1017927328997957805),(511,1135039063399170220),(526,1135041812513890484),(529,74961333870937287085834423),(530,38689795687284131098124336),(531,4722875446807511826479),(534,76171514204269013099806900),(546,8375371313497647243314),(547,36876591452328369479704631),(549,1121514518809747640),(551,16443531443),(553,7896134288640320413774),(568,75567014414489848808702132),(569,1080977166776803345),(570,1135041812513849524),(571,76171551124784806201032882),(587,4612231017211802476632),(588,38690090871222506590363704),(599,1121523863249158325),(614,53332220182591),(616,1089972277175812262),(617,8375353294700285845542),(620,76473782561670215755202716),(628,8892294528761119432838),(632,33248374904215516744040465),(635,36574359866791184122036249),(653,8781614063219014484102),(654,1139547611231781052),(655,3187015),(656,2711851),(657,80273610948675),(658,14315123807345938333762),(659,6309335946452093329458),(660,80273610948710),(661,8855364996965891448886),(662,1089951383434608754),(663,62266099870727869073277062),(664,38689869474257676955795515),(665,1080944184179867760),(668,125903880405126),(674,544971292731129894),(685,684627416971264024),(686,35667112144808293027143702),(691,1071953480082636939),(701,702641815480746012),(706,1116972981198831736),(717,950360688727310483),(718,3468402267055859392541),(719,819735405792378934),(720,80273610948666),(721,864771402066083904),(722,58034859457024725688836176),(723,136355079839911),(724,927821796849270862),(725,963869287847886934),(726,80273610948698),(727,80273610948704),(728,68725987041368),(729,37783396492990287110930457),(731,4464621029226963206169),(732,436896997308817433),(733,563016481593065532),(734,1135006073687965820),(735,596759037696517176897878425646),(739,138548934877277),(742,1103483076057931942),(744,7969961829224957935810),(745,1135039060446134318),(746,1044952773643403353),(795,136904567341208),(805,316950433453527825963765424190),(854,783705507583754289),(855,864786795631353905),(856,13825351791),(857,1026942225639678146),(858,1071970524325290126),(859,1990897),(860,4169432588351288246319),(861,16107552879),(862,4722659250934043238417),(863,136347026006112),(864,136349643227225),(865,1117024659184681049),(866,8892357580805304279174),(867,1117012018828288152),(868,626471110903657152431429091516),(869,977398780642525336),(870,74962255901834066434449456),(871,38689980154717171209453627),(872,1080943082252017745),(873,824256600021844102),(874,38690127764709004070862910),(875,38690127778219802952974398),(876,16980533486),(877,137454927315139),(878,100615380738099),(879,1026938926433427591),(880,589328375478400849638631948430),(881,62126769504303),(882,1080949679992873053),(883,8855139778499468304443),(884,1126033512673779925),(885,8892199935018545963067),(886,12886327359),(887,12214345791),(888,14362288247),(889,119311374540934),(890,16644751479),(891,96217603424391),(892,16644489335),(893,11677474879),(894,121510397894802),(895,118209782169742),(896,1026919683100868776),(897,1130536013192077488),(898,101717040849042),(899,118211527385238),(900,36574359983911165934223398),(901,38690090871220856651710520),(902,64987511373657061601960070),(903,116009685147786),(904,138005152424082),(905,4722929468561355661368),(906,139104396050640),(907,963850593868234838),(908,819733752497750062),(909,9297816617319285096494),(910,576496490458341424),(911,16912441402),(912,12885958714),(913,16913006721),(914,12885958746),(915,1134987379708313724),(916,9187564047075276095689),(917,1139548160047710364),(918,657604169670852686),(919,8781587041620982030471),(920,96218878623886),(921,9335178535358522949788),(922,16778911919),(923,1076465869292830766),(924,1121528814205788361),(925,1139547611231699126),(926,139105000005852),(927,8781442908839042203787),(928,1121530462063755417),(929,131957033336999),(930,9224457528623343452298),(931,136353804116064),(932,1121496924475826326),(933,4612217503663067455550),(934,1071970522580246698),(935,4722929496602459209788),(936,139105000005820),(937,1139547611231617208),(938,137455262802098),(939,8929048386074810925199),(940,864771402401169472),(941,7932924192900087103622),(942,96217603424395),(943,14430003350),(944,1126032413161808045),(945,113811198787734),(946,1085473625686343855),(947,2048111),(948,1139547611231699122),(949,941322697374924887),(950,9298028305192797995054),(951,1139547611231748312),(952,136352327802993),(953,1121502422369714342),(954,16644964481),(955,16644571265),(956,117661167575174),(957,1134992872366907451),(958,85768752603197),(959,1089956879381569597),(960,1130509065425412160),(961,76473782579687914745856205),(962,137455262802130),(963,9261351020069498773677),(964,972895731307430035),(965,74962293218737005824180392),(966,1080959577744744497),(967,8781519474430888452238),(968,133055269232743),(969,16711983288),(970,1085498366644265136),(971,72544330804451768110547086),(972,9334921799940642766894),(973,16912711773),(974,1126030762283868333),(975,1135039063399211180),(976,131955691233424),(977,139104396050608),(978,1026942225639629000),(979,562985691710423069),(980,85772309971079),(981,968389382431228038),(982,35667554709024130031992854),(983,3579078218551902052378),(984,6530642832140206915598),(985,38690238436167345779466269),(986,35665710034614558912618518),(987,851250702679785528),(988,596759038729620380975490383928),(989,1116976274834137143),(990,37783285803525794504884283),(991,623994624701735413707848360092),(992,9298244486775031799964),(993,4612235521360111566877),(994,8892357580805304344770),(995,8892127876879786115216),(996,33249260492067685570043918),(997,563012080190840849),(998,9335178533711000649898),(999,8929021365024385925136),(1000,1071952928111419431),(1001,4722659250934244638749),(1002,1026942225236975816),(1003,75262716654001518514864192),(1004,139104395952309),(1005,316949224232560306154298155055),(1006,36876591447815424003498039),(1007,4722875446807444717585),(1008,1071960626908471438),(1009,1071952929991499918),(1010,869298094457880745),(1011,11677450286),(1012,62128917250127),(1013,1071952930192801934),(1014,9298248997517256466510),(1015,819754099772031039),(1016,4353697344013394558998),(1017,1080943079768596527),(1018,972895729025728659),(1019,9150449786876590481433),(1020,113810661916807),(1021,111610497712267),(1022,8929034874177625145458),(1023,972895730905194646),(1024,114363102478478),(1025,7084252354570109820987),(1026,118211594215559),(1027,68723839295536),(1028,4353868498943659786262),(1029,114363102478511),(1030,8781442908837834244235),(1031,118761685573767),(1032,8855301946026721869968),(1033,74962293218737005824442568),(1034,968389382498336903),(1035,9150449853405299318936),(1036,121509726724252),(1037,2072817),(1038,517963990832963654),(1039,517963990832963606),(1040,70424282919606135317520431),(1041,7969961829225159319755),(1042,8412584591307564245127),(1043,9187577558973133029576),(1044,8597124086889448800398),(1045,436900847076180033),(1046,113813011087535),(1047,9039481125597648486460),(1048,9335137994166119268546),(1049,963856087936098331),(1050,85768148836410),(1051,563003283963600925),(1052,534855082416361340200658010191),(1053,2048175),(1054,67624327675960),(1055,553996086655246361),(1056,1121530462063894697),(1057,136905573990569),(1058,131949650640955),(1059,4612231017211601076286),(1060,828762948898046099),(1061,37783433399996382519738430),(1062,576514084523606095),(1063,9335178535360469106861),(1064,544971293200973880),(1065,36876591438814822623879230),(1066,1139547061341249709),(1067,38690238422646651494293521),(1068,8892402629997260972201),(1069,828762948696940718),(1070,1139544862452711644),(1071,932341341543014542),(1072,1071971074416271499),(1073,38690127764698557099524143),(1074,38690127778218153685532734),(1075,9335178532060927746253),(1076,1071971074416623761),(1077,4612235510914348630090),(1078,116010759078035),(1079,5571448186699267104838),(1080,1085498367650693293),(1081,4722803383716654284829),(1082,4722929486155488100432),(1083,4722929486155689451608),(1084,4612095880082298912797),(1085,995365892903387224),(1086,563003284097818672),(1087,35667112131297494145032214),(1088,8892402596457726746766),(1089,4722929486155689426973),(1090,6752310067379282534534),(1091,9224471048769685340372),(1092,38690127728674708889518135),(1093,38690238445171796456489019),(1094,1990894),(1095,1990863),(1096,2048207),(1097,544997684231815238),(1098,1139547611030290645),(1099,9150670557827808493768),(1100,113809789468811),(1101,941322697374941276),(1102,972895730904776839),(1103,38690238350587407987572816),(1104,4722659250933976137753),(1105,968374534997622918),(1106,1139547611231781084),(1107,16779157731),(1108,118211392749703),(1109,38690238445171796456726590),(1110,62128917282895),(1111,75264524651118265860980930),(1112,8006463442074871758928),(1113,8781699632162026373321),(1114,1121530462130856089),(1115,1121530462130938039),(1116,1982691),(1117,828762948696916136),(1118,72541969220343231838666814),(1119,623997044361407790157951041703),(1120,4464548950739855573017),(1121,977351494393905244),(1122,576529478290464856),(1123,36876480686282890522845210),(1124,626472622171621151705392586952),(1125,1126033512673747122),(1126,132502896615566),(1127,131957033337009),(1128,564559297937638673671957897362),(1129,810743601982406702),(1130,1126034063569346611),(1131,133603012305043),(1132,1121529910831538323),(1133,16779190479),(1134,563003285842886721),(1135,4888650036809388863586282358145084),(1136,3468402267056396263453),(1137,4722659250934244573213),(1138,1094493471136735379),(1139,1085498366040080557),(1140,1071971074416165003),(1141,563003286044147741),(1142,71938244396500788295458962),(1143,8781483445084180832426),(1144,510089935692546072168654520454),(1145,626473226450018471840713294012),(1146,76473782579687914410311892),(1147,118211594018951),(1148,8929048386624566739079),(1149,9224444023323630477517),(1150,797207507151323195),(1151,3579091739248066945041),(1152,9297861645066738319448),(1153,4612185971318447603792),(1154,7637771797866612899974),(1155,9335079443521531822237),(1156,4353949565386287145030),(1157,1089989871509602502),(1158,1089989871509561545),(1159,1085498367919333575),(1160,1085498367919333552),(1161,8412683683694915371161),(1162,8412526040113757700186),(1163,544999332492337208),(1164,833236304170303548),(1165,133055068405939),(1166,1139543211306008777),(1167,8892402627796627038377),(1168,4464621029226963197977),(1169,828762947153215635),(1170,601703845423247139973876596883),(1171,1121530463741477031),(1172,6825871834553210699864),(1173,4722929486155689361437),(1174,4612235521359776063548),(1175,972895730502123655),(1176,1121502422705299632),(1177,9335178535360469369037),(1178,1089971726278901906),(1179,9187505488733838868674),(1180,9335119979767274209474),(1181,1139547610493149365),(1182,9039481125597178724412),(1183,1121529912375042229),(1184,139102986281117),(1185,1121523865061089449),(1186,1139547611097399465),(1187,3579091738698311016477),(1188,7084346957107501006992),(1189,977334451762331713),(1190,2072814),(1191,74961296599098386415337534),(1192,118761685950611),(1193,2072687),(1194,9224444017824461340810),(1195,1121515068766748853),(1196,9187564044322335940742),(1197,819741454247182390),(1198,1139548161054310573),(1199,8781587041621250498699),(1200,113261912383542),(1201,1094493471136465043),(1202,6604483882421463040082),(1203,38690238463189493299511325),(1204,133055471313042),(1205,1139547609419415733),(1206,8892402596457995182222),(1207,12214550591),(1208,4501415429385480650778),(1209,9150404751430072582169),(1210,33248928387619565297066001),(1212,6715258910908740976686),(1213,4464621025928226742289),(1214,576514084456497177),(1215,4722875425365827223599),(1216,113813212225681),(1217,819754099772031030),(1218,139104597450972),(1219,15973851307),(1220,414381199000592410),(1221,563003285641355293),(1222,72846562349428515919970446),(1223,1085463729074946190),(1224,132505111232683),(1225,576514084792131664),(1226,1071971074416623791),(1227,576514084523597841),(1228,128105319817350),(1229,1139516820879220912),(1230,128106460790951),(1231,16443400371),(1232,5132038958098465443771321981173928),(1233,74958123691557115952496688),(1234,941365585442832528),(1235,7453376424069739167808),(1236,684599924280991799),(1237,8929192521607073153170),(1238,8929192519404828639367),(1239,968356942811578464),(1240,873796744135131270),(1241,71938244391981243870298246),(1242,13893132463),(1243,9224466535823135129746),(1244,7342335626572550955046),(1245,4722875425365692997679),(1246,7711671320714378879023),(1247,1139548161054744764),(1248,8929048386074810925190),(1249,38690238458685343916318749),(1250,9150287705671201398812),(1251,2072783),(1252,74961333870937287085457558),(1253,15369437304),(1254,34760085716187645504610333),(1255,8965941874222230036614),(1256,71939498793112749145948328),(1257,819708464736944157),(1258,864790096045736000),(1259,130857723052202),(1260,1117025214578155693),(1261,864787345521631296),(1262,576496490122706969),(1263,37783396492990287110963229),(1264,873797845257437327),(1265,824250001677009043),(1266,118211594363033),(1267,16779190447),(1268,4722803383716721319953),(1269,98967590600762),(1270,4353827965996922167366),(1271,963875878675734592),(1272,1116976276981891161),(1273,959381633421082768),(1274,73147982048515389874880712),(1275,136353804386393),(1276,576514084792131672),(1277,3579091738697908314141),(1278,74959156740739994778853435),(1279,6752183951195412414550),(1280,8597155634079757615298),(1281,9224444023323630354636),(1282,436899197540114461),(1283,75264524673640662379733168),(1284,606662558748669979846363152552),(1285,284755528881373902945917558813),(1286,10470252679),(1287,85771974459527),(1288,9298086833846011830353),(1289,7600761199081552486428)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400178,get4 s2400178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27424bbc1f304c5 0x168a50ac1f903e6 0x78a50bc00f0026 0x89c2dd4a1983ee) (w 0x186417485409437 0x5540758036943b 0xf2c155807d04fe 0xba42a0806102fe)) (q (w 0x48c2d389950c32 0x18450e403785ca 0x187c01b818100e6 0x1bac37684130492) (w 0x2bc42440378486 0x49c0a485a282ab 0x28764ed818102fe 0x78c09188e70e01))) (q (q (w 0x4c209815503a6 0x10f2473c0af0016 0x1bac376841305ca 0x239c1f887d6943f) (w 0x287c01b83c50876 0x18843768413143a 0x92412182e50dd6 0xf143eb88e6806f)) (q (w 0x10ec1f8843d0c42 0x24a447346eb8826 0x188400e84f909d6 0x18a4209843d077e) (w 0x90c12486ed0dd6 0x4f44c384368dd7 0x79c0a381bb13aa 0x104c121817d03a6)))) (q (q (q (w 0x2bc00580130dda 0x13e4197413d8492 0x13430d801d09fe 0xf6c0bf47d78486) (w 0x186403982e311cf 0x1e043eb828d051e 0x104c026861b0a0a 0x1f5e12186ed0c46)) (q (w 0x275c03982b90569 0x27541f8814702fe 0x4f409187d702aa 0x2c37684130486) (w 0xee209ec6eb0492 0x21bc07343b9877e 0x7427f84f9051e 0x10437f861b0c46))) (q (q (w 0x5fc0c081270b46 0x4f44ed82490826 0x20b2375c2430dda 0x1862274c80b09d2) (w 0x11437f84e90dd6 0x5fc09385a30082 0x104c09e89db0302 0x4f612482430dda)) (q (w 0x1bae27f84f90669 0x159a3ebc39f0cc9 0x6f40f149298826 0x28544e88263130f) (w 0x287e1d78a02943b 0x55c3f089310f15 0x104c3c7817f022e 0x14a42ae85ae9443))))) (q (q (q (q (w 0x39c0968097015e 0x104c0c081271252 0x1576124801d09f2 0x3cc29d82cf0b9d) (w 0x74125855d1253 0x20dc2c3455d827a 0x8b407686610caa 0x288450a89d104c6)) (q (w 0x172432b84130f1e 0x4f4124824b0aba 0x199447586708abb 0xa1c1804a238b12) (w 0x38450e89910506 0x92409e841301e6 0x1d6c04687aa81c3 0x382512c04d03c6))) (q (q (w 0x104c0bf878f1442 0x3862ae813d0492 0xdc2aec01d0999 0x38401bc24b0b9e) (w 0x6e4002812881c3 0x26cc02284e8944f 0x5fc50e81550172 0x49c4da8a210f1e)) (q (w 0x287608c84110302 0x28a61d683af086d 0x28a450a8a1d13a1 0x104401b878f1442) (w 0x38609e824901c2 0x7cc13180e5130d 0x261e09e80e10492 0xc0451286cb02e9)))) (q (q (q (w 0x7f407880e301ca 0x57421b89110796 0x1cc124824b0b7e 0x384030806700da) (w 0x4f4514898713a2 0x16fe1f889d88797 0x27441e5826303fa 0x4f45148249130e)) (q (w 0x1b2e07281e48797 0x9241e581f90246 0xde01b813d01c2 0x10442e4801d1251) (w 0x92c01b8413027a 0x38614c8344806f 0x16ba09ec01f03c9 0x1b4033871b0f86))) (q (q (w 0x8f446c85d30fc2 0x92c27980d70482 0x117410e80370492 0x15ea06bc1c908c2) (w 0x9043f0806d00ce 0x8f646c80ed0ba6 0x188c1e5c7c90c35 0x235c175871b809a)) (q (w 0x1844ed86190a82 0x8ec3f0805300e6 0x35c11e86250dda 0x13fc27e84610392) (w 0xdc12482430496 0x13fc275889e81af 0x90c00e861d05ce 0x8ec0fb8926847b)))))) (q (q (q (q (q (w 0x186403981810fc2 0x1b64315861f047a 0xdc12186250dda 0x60211dc0d70492) (w 0x174a11ec9270d96 0x8ec0fe823d0db2 0x92401b824b01ae 0x11940a289d481af)) (q (w 0x48c09389270b46 0x235c4ed818102fe 0x31e14780c68477 0x1cc03086190a82) (w 0x90c27f84fd00a6 0x51c0bf47c38dda 0x80430d89d50f86 0x189411d804d03ee))) (q (q (w 0x24c43768623006e 0x35e121824901ae 0x13fc27e871b03c5 0x9244ed80af00a6) (w 0x1864030854105d6 0x8ee12186ed00e6 0x18840eb894d117d 0x189411d82490362)) (q (w 0x75e12186ed13b6 0x80438dc14713a9 0x9240d8817d09a2 0xdc31280d70476) (w 0x75c12186ed13b6 0x1c6a0ebc0d7006e 0x168c04481e303ee 0x49c09180e70082)))) (q (q (q (w 0x8ee12186ed0492 0x13fc27c828f10de 0x604311817f003a 0x1c6e12186ed03ae) (w 0x2e437f80411449 0x90c163871b0c36 0x75c0c0812702fe 0x146a38dc6ed0492)) (q (w 0x2bc05c85a3008a 0x90c38d86190476 0x75c0c0812702fe 0x8f20ebc6ed0492) (w 0x24c43c787e11412 0x8ee0fe848d1396 0x133c26881350951 0x8ec2e98799045a))) (q (q (w 0x35c01b824b0a0a 0x75c12481fd1262 0x79426789268477 0x92c07285d30a0a) (w 0x107238dc24903fa 0x14140ba81c9099e 0x3cc07180e5047a 0x8ec38d81fd1262)) (q (w 0xdc06b81d71262 0xddc50540d78492 0x14ec1f585ce81c7 0x3cc20b85d702eb) (w 0xdc00e824b09fe 0x249c0f241d781ae 0x8f620b86ec8477 0x186a06bc1d701ae))))) (q (q (q (q (w 0x75e04b80b910fe 0x49c47680410eb5 0x1d7c0f181e50112 0x285c081471b809a) (w 0x6040bf81270082 0x188a3adc08913b6 0x13ac0f181e90e16 0x1d6c314801d09f2)) (q (w 0x35c01b8625047a 0x1d6e12182490dda 0x23b23ccc2ad12e1 0x285c2d187c38082) (w 0x9243ad80b5015e 0x1d6e121823d0dda 0x1bac146828f134d 0x168c0bf80450c46))) (q (q (w 0x2e4057861b13b6 0x92400e8097016a 0x8f6121823d0dda 0xf2a3e4c75b01ce) (w 0x13fc27e8623144a 0x1d8c30c82eb0492 0x19c2a082430dda 0x1f24029806100da)) (q (w 0x1894376875b047a 0x1c2a11ec0370486 0x7a400e84f909d6 0xbac1cf86828797) (w 0x13ac1e5854f0cb2 0x15521e5c01d09fe 0x197c34e866f018e 0x35c27f84fd0796)))) (q (q (q (w 0x1a12063c04d00a6 0x31c2a8865b059e 0xdc00e806100e6 0x60412486cb0302) (w 0x5de00e8176818f 0xf2e32f82cf0aa9 0x31a167c01d059d 0x55400840c7882e)) (q (w 0x19941dd86548a9f 0x26521ddc6bf0d06 0x1954365c4191372 0x1afc341854d05d6) (w 0x47406b84fd09f2 0xb9411e80f3018e 0x151c1e086ca8e17 0x1b4417382f50aaa))) (q (q (w 0xdc27e84f90e16 0x3cc063811d01ae 0x235a365c2e5047a 0x38c0a386a1142a) (w 0x1d8c38d866b0cf2 0x5fc0228533015e 0x11cc03984191016 0x1a442c986850aa2)) (q (w 0x49c01b82e50d96 0x3cc0768249018e 0xe7c34240e3847a 0x13fc275801d006e) (w 0x1bfc3bc46cb81c6 0x11402082e30d6a 0x19cc48486868d6b 0x285446b839f0cca))))))) (q (q (q (q (q (q (w 0xa343bc8283028e 0x7427f84f909d6 0x39c38d80e3047a 0x5fc35a80ff015e) (w 0x49c0398419136a 0x19ca385c249018e 0x23d43cd84cd06da 0xe0c1418a1511ae)) (q (w 0xc0c0a383d707b6 0x1c2c4ca82b90f42 0x32c38d851b055a 0x1ad407f80af01ce) (w 0x1cc20c89b502fe 0xdc00e84ff09e6 0x924063812701ae 0x38c11e80f301da))) (q (q (w 0x2bc0058a248607 0x13f427c83ba899b 0x13f427c87088777 0x13341cf83ba8e13) (w 0x35c00e84ff09d6 0x9240638127023a 0xeee18186cb01c6 0x49c05c89ab0f55)) (q (w 0xa641408314899b 0xa3c38444cd899a 0x13ac1cf86830caa 0x38c08e801d09fe) (w 0x1b2e06383030d96 0x7436583cb0d11 0xc0c11e80f301ae 0x1bfc20b871a81af)))) (q (q (q (w 0x1f5c03382490172 0x38c00e84ff09d6 0x20451240e381ae 0xeec06b80e30e2e) (w 0xc0c12480c7024e 0x13fc0798174818f 0xdc2eb823d003a 0x52a01bc24b018e)) (q (w 0x31e1ef83dd008a 0x3cc12581770a75 0x35e12582430b86 0x173a071c4c109b5) (w 0x173a06bc24b01ae 0x170c076857d106e 0x175a0bac24b0486 0x5de12580d71036))) (q (q (w 0x35c0bb81750ed9 0x92c01b82430b86 0x74c09380fe81af 0x160c439861c82eb) (w 0x7427f84eb01d6 0x2d401941778486 0x2d44d940338492 0x5dc2a0423d815e)) (q (w 0x21cc2a541778486 0x13fc27580ed0a6e 0x35c01b819b003a 0x5d20bbc2f502ee) (w 0x19544da82610a9e 0x187c0c781950d02 0x924121854d05d6 0xc0e0bb80d7006e))))) (q (q (q (q (w 0x90c181819b0c3d 0xc0e0bb80d7006e 0xeee0bb82430c3d 0x25c1e5c6eb0cc9) (w 0x218414687630dfe 0xbac32a8419132a 0x19c1dd819b0a9a 0xdc124801d0606)) (q (w 0x5de0bb82e501ae 0xbae2a682eb0ca9 0xc0e25481c103c5 0x6cc232892703c1) (w 0x13f427589a28777 0x13f60bb8037030a 0xffa29dc1770ab9 0x26ca1ffc3df057a))) (q (q (w 0x2094006855d8022 0x15f60c781950236 0x209400680110a51 0x77a2e1c195031e) (w 0x170a2ebc127016a 0x170e346862303e6 0x1c00680110b09 0x63c0f981fd0d2a)) (q (w 0x49c39846cb826e 0x35c4ed82490b46 0x1fec4eb47098486 0x5444ed870902b6) (w 0x9240fb89d501ae 0x105c1218037026e 0x76c1d4470b81ae 0x275406b87090e16)))) (q (q (q (w 0x90c09b824903ee 0x278c07343a9806e 0x2bc0b981710e13 0x5ce3c089ec82e3) (w 0x170c45c828f07be 0x13430d801d09f2 0x79c0da815b02a2 0x1fac0398619015e)) (q (w 0x5c409b81f713aa 0x35c12480370752 0x1e043cc45c38486 0x141412184f313ae) (w 0x5bc07380cb0c3a 0xea405781710b86 0x7dc4ea815102b6 0x4dc36586290c36))) (q (q (w 0xdc1248243009a 0x2bc491417181ae 0xc159851a8753 0x8f41d487628b87) (w 0x1b2e4da807302ea 0x1e7c414893b0e01 0x202c05c81e302b6 0x217c15985c313ae)) (q (w 0x1b2c03980030d6a 0x92412587370c32 0x188420d80d7006e 0x267c493424b8486) (w 0x79409386b58f56 0x35c12480b903c6 0x5cc282470b8836 0x1c2c30d828f082e)))))) (q (q (q (q (q (w 0x7427c824b058e 0x90c311824301ae 0x5ce0b882430c52 0x153c0ba80090b09) (w 0x2043af424b8d2a 0x16ba385c0090e2e 0x1c2c183898906ee 0x3b4296857b019a)) (q (w 0x2408d85ad0776 0x92c3c9854f02ea 0x63c0b8841b0492 0xdc06b8173032a) (w 0x19cc40f86648497 0x25c00e853b0d0e 0x92420d83bb0172 0x92c0c78793001a))) (q (q (w 0x5c401b80d7032a 0xfac344453b82e6 0x7427f853b0aaa 0x35c01b81730336) (w 0xd043d086c68a77 0x1ebc33782ad0e1a 0x165c1828307019a 0x106c07680f113fa)) (q (w 0x1a2433e819b0006 0x1a5400681b30d4e 0x5cc0ca824b031e 0x14ec0f1803701ae) (w 0x322bdc1710492 0x15ec3c989270382 0x92c29d81e503c6 0x5c40b9818f032a)))) (q (q (q (w 0x106c06b80370492 0x5c424684fc82e3 0x7427f84eb073e 0xa34404417182ee) (w 0xcc057810c82e7 0x74c0dd81f703ce 0x6640c989d50492 0xdc06b81710c4a)) (q (w 0x7437540338486 0x92437f861b051e 0x39a0bbc2430c46 0x13a430c8177012e) (w 0x1bfc0b8862501ae 0x18620bbc2430492 0x13fc27c82b310fe 0x92437f861b003a))) (q (q (w 0x90c31180e7012e 0x9240bb80e7047a 0x5de1218a1701ae 0x34430e87af0b05) (w 0xab402189b30c3e 0x90c50b80d7105a 0x322125c1770196 0x6fc06980fb069e)) (q (w 0x13405c81e30d96 0xa7417b84e9005a 0x67c310824905a6 0x18940cc819313aa) (w 0x285c01b80d702e2 0x6fe12581770486 0x2242125c04d03c5 0x92c30d89710f02))))) (q (q (q (q (w 0x8f415681b10c3a 0x6fc430880b1366 0x275412484f30c32 0x5c431281990326) (w 0x90c50b803701ae 0x24220dfc1770196 0x189a14ec01d09f2 0x1874147829d111a)) (q (w 0x188c1248a250c36 0xb4e0df82c70486 0x35c12484cd062d 0xa76147829c869f) (w 0xd3c14e87ab0c35 0x60c30e888d0c4e 0x35c169800b0082 0xb1c0bb82430c46))) (q (q (w 0x13e40df81d7037e 0x188c124801d09fe 0x6c40f341778486 0x5dc4ed816f015e) (w 0x6640c989d50492 0xdc06b81710c4a 0xdd431541778486 0x240938032837f)) (q (w 0x35c12481770006 0x164c1d086788067 0x5c400e80ed0d0a 0xdc06b8033033a) (w 0xce1678684803b 0x5de002800902e9 0x154420c80330cb5 0xdc12186250336)))) (q (q (q (w 0x35c00e841302e2 0xce032807c803b 0xde21d82d507b9 0x78a032c1a30fc9) (w 0xde42dd407d815a 0xfec238884e81af 0x34008810482e3 0x3fa0ebc3ab000e)) (q (w 0x117c35042438022 0xde433d42498d4a 0xa9c459429d8b2a 0xa417042cf8792) (w 0x13fc27582ec85a7 0xbb6209896c85ab 0xe6a1a7c8b907c9 0x8409e44cd93ee))) (q (q (w 0xa9c15284ac827b 0x13f620b83e6854f 0x78a27fc18b0fbd 0x10b40d5453b8166) (w 0x1074256457b878a 0x8040eb46c78952 0x8742dd46eb83ee 0x2bc05a855a8e1b)) (q (w 0x4400381008e37 0x3400385a88e63 0x8622d4c6570022 0x10bc2544219803a) (w 0x170600e85c0885f 0x10bc071473780be 0x13043e640e384c6 0x340038101085f)))))))) (q (q (q (q (q (q (q (w 0x11ac0eb811b0022 0x68417880e30762 0x23fc2d740e384c6 0x3400385a9002a) (w 0x11ac1a4807f0022 0x272c25484ad06e2 0x10ac208842909be 0x6940d080e30a06)) (q (w 0x38e24682f104c6 0x404178c40f085d 0x44006800703ae 0x8c408d848d1396) (w 0x12a2071c0e3045a 0x26c3f8442988c2 0x7412685de8857 0x84625d8210885f))) (q (q (w 0x38c1e281a30f45 0x9de13b860081c7 0x9342448121039d 0x1da43fe89eb0eb7) (w 0x260c0f481030a52 0x82408d81d703fa 0x1ff23afc0e3040a 0x1c1638287690eb6)) (q (w 0x75c0fe898303d2 0x182c07182050412 0x8143af80070d1a 0x27aa3afc0e30412) (w 0x1d7c006868d0e0a 0x75c0fe898303d2 0x1c1607182050412 0x96c21b850309b1)))) (q (q (q (w 0xeb414482870466 0xfb438280110762 0x96e07182050412 0x96c28e875b0d25) (w 0x1c14008868d13d6 0x8144c183ed03d2 0x96e07181fd0412 0x6742098a2913a1)) (q (w 0x824102825b11a6 0xd3440f425b81c6 0x3b41c144d98136 0x1d6e244869a8e0b) (w 0x68421f82bf0e09 0x38c26d84a108d2 0x10fe1f6825b0462 0x7460d7848503a1))) (q (q (w 0x10da21fc4c1087d 0x137c27085030942 0x96c0d08231087e 0x140212dc0e307da) (w 0x1c2d7443f8a22 0x73a382c00d0022 0x59a0e7c01d090a 0x1a043824167803a)) (q (w 0x4400385288e0b 0x1ff23afc68d001a 0x1fc28047818022 0x1ef600e87bc8f33) (w 0x5923e4c01d042d 0x102c28041658282 0x111e18384468f9b 0x1f5e242848b0cd9))))) (q (q (q (q (w 0x1f7e1d883ad094d 0x1f963f986af0c49 0x1fc628b85130d45 0x25b201ec03d03a5) (w 0x102416847fb80c2 0x45440b47fd851e 0x209625e836c902f 0x79241bc9f7073d)) (q (w 0x7a4371485f8152 0x21ce244866890df 0x60243fc06b02fd 0x95244fc071024e) (w 0x13b426444918922 0x61440344918922 0x234e00e82549167 0x140246cc2250a1a))) (q (q (w 0x23d625b88ed803a 0x23fe1f782b107c5 0x20ca484c3751259 0x12dc00e821701d2) (w 0x116c4658312842f 0x232e06587c89067 0x20ea491c1ed11b1 0x89410b49298986)) (q (w 0x186c46c81eb0ad6 0x24a42f4866d035e 0x212c33242178c06 0x149c0bf496d80fe) (w 0x8142554527803a 0x142442b497188ca 0x13ec331866510af 0x66c2a4819d0cd6)))) (q (q (q (w 0x14243cc4983842e 0x19ac4c3c4b7003a 0x24a43eb8217033a 0x260e4c186030bd2) (w 0xdec27d84e713d1 0x1944039852689f7 0x15242c4822709f6 0x12dc07980ed0cca)) (q (w 0x130c33681af0802 0x85c30185e90ece 0x142444442179306 0x1fc209866b0cd2) (w 0x12dc2f4801d0a0a 0x25b227dc2170c06 0x149e30184b7003a 0x17a429384c30fad))) (q (q (w 0x19aa10bc4fb042e 0x223227dc4130f96 0x6ec3b245278802 0x146447e47cb837a) (w 0x12f433147d78cca 0x25b628c825691fb 0x19a24c1c01d0cca 0x7436749898806)) (q (w 0x276628c88e2934f 0x8424edc4bb11d9 0x118426e4211803a 0x14433844dd897e) (w 0x12ec3364217842e 0x27f60c4880693db 0x2462504c40b0cd1 0x8942868919803a)))))) (q (q (q (q (q (w 0x1e54161828a9417 0x7410a47958876 0x86250ac1af042b 0x28242804a17896e) (w 0x12dc10b85cb003a 0x1994285807f0c06 0x21cc2f44a1d8ce2 0x23b250eca1d10e7)) (q (w 0x14644764a218816 0x1fc47e840b0912 0x180c2f4861b0cca 0x28ae33482170b96) (w 0x19ba1dcc3b90851 0x199403f801d087e 0x6da21fc40b0912 0x14542804a2d811a))) (q (q (w 0x7421f825b0cd6 0x199403f8a1d0c06 0x17a420584891456 0x23f433482170b96) (w 0x103c21d42178c06 0x1e522f4c3ed087f 0x8743e447958646 0x3a43d3858891fb)) (q (w 0x199400e88c10ad6 0x19c43378603044a 0x28761ba85ba8f4f 0x1402515c66d0cc6) (w 0x232c0734a2f8922 0x18cc0ba8067096e 0x78c0d68603044a 0x28ba465c217014a)))) (q (q (q (w 0x172c504866306ea 0x85c00e88d71196 0x12dc332851900fe 0x7a43018671044a) (w 0x19bc3d381f10ad6 0x1e9e1128a1c8ad7 0x1994337856b1455 0x15ae3018671044a)) (q (w 0x232e0fb82010b55 0x28260a8815b07c5 0x26ee28c82251375 0x10ec21e83fd115d) (w 0x199428c891887fb 0x22be3018671044a 0x61446f85191135 0x1fc331837510fa))) (q (q (w 0x89425b86650a32 0x226e20786030ce2 0x48c0bf81450b55 0x235c01e817502be) (w 0x7a40c2818d0776 0x743198255100e 0x19ac30182250a32 0x199410b856b1136)) (q (w 0x27f42e5415f8ce2 0x19c4301815f0777 0x288a0afc89b0cd6 0x19442a482e701d6) (w 0x199403f841909f6 0x226c33586030ce2 0x180c33883bb02be 0x1f5a0afc89b0cd6))))) (q (q (q (q (w 0xeee3018671044a 0x24444eb80731349 0xfc43fd817f0876 0x159c0ba44fb828e) (w 0x48c2d5854f13c2 0xeec27d88cb007a 0x85c2b586330cce 0x8944c143bb8b96)) (q (w 0x249a27dc6030ce2 0x13ec0c2803d127a 0x18cc3318375115e 0x19c411286650a32) (w 0x19b410b856b0c06 0xf61dd85cb02be 0x14c21ddc5310cd1 0x1fc00e86690816))) (q (q (w 0x19b430186650a32 0xf630d803d02be 0xeea27dc01d0a61 0x199428c807f003a) (w 0x180c01e84010cda 0x22fa01ec61b02be 0x180a0afc9270382 0x136a1ddc5190e3a)) (q (w 0x19b22a4c1c70386 0x27c38b456788f2 0x16ae4a6803c8ad7 0x1d4c21482a9119d) (w 0x137415489068e2f 0x19b23ebc7530852 0xaa425545318a62 0x19b649d846b0792)))) (q (q (q (w 0x109a298c7d70a61 0x19a428c866f0782 0xb9c20b85cb0312 0x1054328840f0cd6) (w 0x9640f485309137 0xeec10e82230b12 0x19ac33481891136 0x199c20b840f0b96)) (q (w 0x1464301801d0c66 0x186c332807f0802 0x1b5201ec5ab007a 0x70c0f043bb803a) (w 0x89450b4531837a 0x172e09184d08b57 0x18ce0b4811d09a1 0x9520bcc179086d))) (q (q (w 0x12cc33d466783da 0x11f424186a69137 0x1aac2d8867c915f 0x233e04b881e9197) (w 0x237e1ba84b50991 0x24b244dc4b51135 0x12e433f491988ba 0x1c40c1493d8d52)) (q (w 0xaae155802c929b 0x11cc2a382e70aa1 0x151e44d893c88e7 0x103444dc40b0cb1) (w 0xb561bd82d4927b 0x17c24c1c5090d09 0x226a4f0c48b090e 0x20f2431c50110c6))))))) (q (q (q (q (q (q (w 0xba4329483d83d6 0x226e1cd839f06ea 0x12a419182a906c9 0x6440bf4a178956) (w 0x1eec4b9855e8323 0x1eec3fb85628abf 0x25ce09181808fef 0x343984197832e)) (q (w 0x81c25547318236 0x1e14349420788d6 0x1e0634987808f0b 0xe7a212c1890849) (w 0x288e1a48a1d88e6 0x196a515c3711185 0x782517c40d080e 0x28c6003800d01fe))) (q (q (w 0x28ce2ab83750a95 0x199a1a1c2990685 0x3342c346678446 0x3343e44a358ca6) (w 0x28e625b867e946f 0x53a471c8e30b15 0x53e26384c9056e 0xade33d83770b29)) (q (w 0x131e35284b70c1d 0x28c251dc13509a1 0x12f451c4a318e02 0x28f600182989473) (w 0x28fe1fa82370a39 0x19ca520c7770a01 0x21943414a43897a 0x22bc2b3866e948b)))) (q (q (q (w 0x21ce4f088728acf 0x1a6a457c3771159 0x1e463c886690906 0x14ca4f0c24704ad) (w 0x291e00680070022 0x1d12227c44f124d 0x1d1613a800f04e2 0x14022a7c54f1461)) (q (w 0x102c4324a318dda 0x292e0a887309493 0x12042f84a4d8272 0x1d6c2fa4a4f890a) (w 0x8c40b8475b949e 0x294e37c850094a3 0xe2e306838b0a7d 0x183430784990c25))) (q (q (w 0x8c411681d68933 0x20ce380883294ab 0xe7c50888831425 0x145428586a494af) (w 0x153e08d854e94b3 0x6a252dc5670a01 0x1c7a52ec111022a 0x28e6280871f9472)) (q (w 0x297e4f584b70b79 0x1842530c0c303c9 0x19ea531c4b9097a 0x298e53186050976) (w 0x29962b684bd0ac1 0x299e2f584bd0bbd 0x20ce00881d71065 0x291a48ac0111229))))) (q (q (q (q (w 0xd5432f4a478d22 0x19d448a4a698ad2 0x29ae1aa8612922b 0xba42aa83550a69) (w 0x29a61cd839d14d2 0x1aaa536c1f712d5 0x1582537c57906aa 0xdec2cb4a6b94d6)) (q (w 0xe6c1ba8a1094e3 0xdd45374a73873e 0xd343384a7594d2 0x29c43554a778af2) (w 0x29d653a8a7294e3 0x29e63cd88c3116d 0x19e253dc79b0b75 0x1e6c2664a7d915a))) (q (q (w 0x198c2438676899b 0x19c4243869e8cc7 0x2a061a6857094ff 0x1c02541c53109a1) (w 0x1c043b44a859396 0x1ba41e383648ed3 0x1ba21e3c4290ea6 0xaa426e836514aa)) (q (w 0x11842148753142e 0x45452846e9897e 0x103c1f680c694a3 0x294652888b914ab) (w 0x294201fc03f0b85 0x231434f4a518982 0x140420588c58cee 0xf1e25f83c6950f)))) (q (q (q (w 0x7941a380290f55 0x2a2e1ba88ac9513 0x28cc33f89f11135 0x12a244dca6914ea) (w 0x7945448135133e 0x11ec3094a3383c6 0x2ec0824a698c1a 0x8ac4bb4a758166)) (q (w 0x11e423d869a951b 0x2a4624086a6951f 0x2a4e32e82e90aa5 0x270254aca8f0a01) (w 0xb4e49a875705a6 0x21b449a80291381 0x2a3c548869c952f 0x15ea54cc5011523))) (q (q (w 0x1a622bdc1f90222 0x120432e4a9b8902 0x1c3694a9d8cb2 0x1c1214a9f8e02) (w 0x1152121c00d0236 0x12fc23087530672 0x2576118895c8673 0x2a8630084bd0ca5)) (q (w 0xd9a551c8450c1d 0xd9e1a08347053e 0x1832552c461124d 0x1b8217cc61305f2) (w 0x11c44ae4aa784e2 0x11c6260823107ea 0x4a445d80050371 0x12ac23584d1026a)))))) (q (q (q (q (q (w 0x20d43024aa98356 0x2a9e55382e2906b 0x1402424c09f1091 0x22fc2684aab8a8e) (w 0x62c2134aad8f26 0x222a557c3c105ea 0xa4094488b88f6 0x2ace2a38a989563)) (q (w 0x289e45d8a2709a1 0x7ec3a98aa514c1 0x2ad61bb867a94c3 0x38e0fd80e314c1) (w 0x4b2530c47b0d19 0x4f6001813d01aa 0xcb405c81e50252 0x43c3df4ab791ae))) (q (q (w 0x3b43888a788f7f 0x15ec51388bb02aa 0x29e618686b702c2 0x289c09481550279) (w 0x133405c81e5065a 0x58453c80ed0f82 0xdec509413d8d6e 0xd3433541559422)) (q (w 0x121c3354a138ae6 0x121c2c44a798d32 0xe2c3004ab98b22 0x223c50e438b8c06) (w 0x28cc55b4abb827a 0x24ac55c4a338172 0x15841a686029257 0x12dc4958500957b)))) (q (q (q (w 0x1aec55d8a77157a 0x223c519813d08e6 0xe2a495c16101da 0x1aec519892b003a) (w 0x223c0768161027a 0x2adc16c81e48717 0xb6619581b30172 0x223c239838b106e)) (q (w 0xe2e0768161027a 0x15662ac834d0b11 0x98a2c4c8650d3d 0x2ab41958a5d037a) (w 0x4f40b086bb1532 0xcae076838b0a8e 0x14fc2c082d50c1d 0x3b4195801d0c2a))) (q (q (w 0x4f607880f3027a 0x226a16ac2f90ac1 0x4f40fd81fd111e 0x16cc30942f981e6) (w 0x742b086150c22 0xe2e07684cc8657 0x133609e81fb03fa 0x28a43c583f1153d)) (q (w 0x133405c830d0a06 0x9840fc81f302c2 0x2a4445e813d03fa 0x7ec0f481610656) (w 0xbe42a3813d03fa 0x155402a865e85f3 0x92e05c824a899b 0x1c6a2d9c1610fc9))))) (q (q (q (q (w 0x13044ae471b814a 0x86e00e821a8fcb 0x1c2a41bc01d10f1 0x104c3fd470b801e) (w 0xe4e1c987fc8ff7 0x27ea3fec41511fd 0x10644a648798712 0x11c608a84709137)) (q (w 0xc0a13dc27b0581 0x10542e142c183ee 0x170e1c488568607 0x295235ec2470d79) (w 0x96c2bd48578982 0x22f62878aae8af7 0x28923c5ca290f15 0x106436548ff8172))) (q (q (w 0x5c608a81708d97 0x111a27bc47f09ed 0x103421244478972 0x126e288849a884b) (w 0xa6a1fec11707f9 0x9340ea429b8712 0x9363c988be83ab 0x57a1c4c4e50921)) (q (w 0x28a40bc415f8f26 0x1246009870a82f3 0x742385c4191329 0x142c46f41d1803a) (w 0x111e2458446917f 0xe5a212c5170849 0x744ec439789de 0x1e56514879491bf)))) (q (q (q (w 0x27ca1c4c4f90711 0x8c4d5492b8502 0xddc29b48f791ee 0xe6c37283eb0a96) (w 0x25360ab87308a6f 0xbe40b08a510a6d 0x3c44fb80f301da 0x8b452e89768a6f)) (q (w 0x271c5118aa892bb 0x96c0fe816101e6 0x287229bc2f90a6e 0x3cc4fb888f1036) (w 0x25de17c853701e2 0x285c1e383cd1149 0x7f4374c4610dd2 0x14dc36c80f112ee))) (q (q (w 0x21e44f8453785f2 0x19f445e867892ef 0x1eaa45ec6770a96 0x29aa4cac1cb141e) (w 0xc1450e89c512ee 0x2e417c89c7132a 0x3c407980ed0a6e 0x4440fc8a3a92ef)) (q (w 0x246c5444035806a 0x206c4bb491b83c6 0x133c498497785f2 0x289c16d812f0a0a) (w 0x1bfc4788347124e 0x140058089011a 0x78c19684910372 0x257405c81fd03ca))))))))) (q (q (q (q (q (q (q (q (w 0x79455280f304b6 0x5844bb81fd04b6 0xb6e29b80b905f2 0x1a1420387bd0c0d) (w 0x14de16d868b0e8e 0x163430387b30ce5 0x1a2c343845f01da 0x1adc16d868905b6)) (q (w 0x276c30345378a6e 0xb6c3438685080e 0xb6c29b87471036 0x271c17589a28e8f) (w 0x1ab620081610d5a 0x1b64356881b0d09 0xb6c07985370e8e 0x101c35b86848a6f))) (q (q (w 0x14fc25e854a8d5b 0x19cc3cd89cc8a97 0x181c34380ed0b1a 0x1d1e16d866505b6) (w 0x195417580550725 0x19942a689c70d06 0x14dc3a3825b0d0a 0x181a3a3c0f305b6)) (q (w 0x1d1c356868b11ea 0x1ba436c46ad85b6 0x7f43a386ad01c6 0x121c34140e38a6e) (w 0x38e16d866501c6 0x183a29bc27308a9 0x105415a46ad91da 0x35a1efc34f07be)))) (q (q (q (w 0x3342cc40d7844e 0x18141bc85808dd3 0x1a1c53d868a8e8f 0x298c28048f18d12) (w 0x1644066867692bb 0x4442e585d292ef 0x9024d1c1f901c6 0x125c34149ab81da)) (q (w 0x273634586870d0a 0x181a465c8cb0d11 0x74307853f07d6 0x27dc1c589cc93b3) (w 0x180c1a58606939b 0x276e00e89d90c07 0x24041a589890cd5 0x16324c4c547152a))) (q (q (w 0x1a1c33986071386 0x3dc4c4c9890d16 0x196a4e6c9db139a 0x276e35886990812) (w 0xeec34e49f38a02 0x27344fdc6130d46 0x159c131819b0a8e 0x741958606939b)) (q (w 0x211a195c1fb03d2 0x1a1c34286830806 0x7ec195838b0d16 0x232c07185d3139a) (w 0x174c4e681fb13ee 0x23b430941fb81c6 0x181c4ef85808657 0x87400e86150c22))))) (q (q (q (q (w 0xe2c38248479312 0x211c07b822b045e 0x184c00e8a5a8457 0x1a8c34e84030a8e) (w 0x7ee0fd89a30456 0x1e2c51483f113a1 0x1d940ce841303e6 0x38c0fd80650e6e)) (q (w 0x181c4c5858080cb 0x23c2115c01d0c2a 0x102432a438b94ae 0x102433048478d06) (w 0x262652b88469197 0x1cdc1eb84e90715 0x2624280438b81c6 0x159c1c5817f00e6))) (q (q (w 0x38c39b84130a8e 0x38c39b80f30bae 0x57412087cb0456 0x104c12f821d0f16) (w 0x1f044fb80e30e6e 0x3b40fd806504ba 0x1ac181406581e2 0x8ae258883a83f7)) (q (w 0x38c120c9290e6d 0x1274309406580ca 0x976325867281c7 0xe2e137827d0845) (w 0x7439b82db0c0d 0x12761ba867687af 0x13a60cd85c30a7d 0x1814274870d04c5)))) (q (q (q (w 0x184409e837b0e6e 0x275c0b682de827b 0x4f430344e9882e 0x2aca09ec60f0b02) (w 0x1d3a2ebc13d003a 0x270c33b464b86f2 0x100c34d870d8b22 0x19e22ebc13d0bae)) (q (w 0x192e2c982270c96 0x4f42eb86a10492 0xb6649482d8827b 0x2aaa09ec065027a) (w 0x1a9434f840308f6 0x4f416c8615003a 0x117c24c413d80ca 0x4f454881e90c22))) (q (q (w 0x2a443568a910f7a 0x1c3430642d98a8e 0x192c30744998d36 0x126420186a10492) (w 0x100c27d42d985b2 0x1a9434f86150d52 0x1b5a16cc2d90933 0x192e30685d78e3e)) (q (w 0x1ab63e488d511c1 0x89c25b89670ced 0x117435646d78b22 0x25dc33b86d706f2) (w 0x1ef423d8591044e 0x134293864b096e 0xb6403284c3027a 0x1a64445860e8c97)))))) (q (q (q (q (q (w 0x4f402685270c96 0x1a7a16cc2d900ca 0x13416c86a50bae 0x14fa09ec065027a) (w 0xb662b0860712f6 0x98a2e5c1110b95 0xe5a2ebc22f031e 0x1b041cbc67706ea)) (q (w 0x192e201869b0d06 0x3dc16c801d0a02 0x4f42a38a9101f2 0x1c362d886788daf) (w 0x1b5c07b86850d86 0x1a0a07bc499027a 0x1ef209ec2db04ba 0xf5c09e425d88f6))) (q (q (w 0x3dc49485270e6e 0x24a439b82db0d16 0x100c54c40f781ee 0x12dc00e86a30d3a) (w 0x4f607b86ab0c26 0x24a439b82db0d11 0x23c207bc0f7027a 0x1a2c2c68607044e)) (q (w 0x1a2a09ec73705b6 0x4f224cc5dd05b6 0x7e43df413d81da 0x1adc09e45dd8222) (w 0xf540bf413d81ee 0x1c0c383830100e6 0x2e40798035087a 0xd62098505033a)))) (q (q (q (w 0x1e2a36bc8cb0d3d 0x104c0ce85dd006a 0xd603280f7027a 0x2742032c1f90b95) (w 0x28a401a83f1151a 0x67420980650f16 0x4f449480f7027a 0x1aec1eb895c806b)) (q (w 0x12f433b40f79522 0x115a1ebc60d027b 0x136c0eb83af0e02 0x13fa2eec4bf0fca) (w 0x1a1432a854d0d7e 0x13fa35fc2db01e6 0x223c35f474f8782 0x183207bc0f70e6e))) (q (q (w 0x1a0a35fc60f0806 0x1a1a3c5c6850806 0x183a3dec6070976 0xd2c34247bf8976) (w 0x184a445c6a30cd6 0x235635388cb8976 0x23541a589ed0c05 0x180c30948d58f7a)) (q (w 0xd402880f68c07 0x3dc40d803481ef 0x9e4139838a806b 0x1a8c201869c81ef) (w 0x183424b861084f3 0x14ea1c5c6150c1e 0x100c361495d836a 0xf0407149678d82))))) (q (q (q (q (w 0x1164192836681c7 0xc3c47281b50166 0x1a74201894e86cf 0x26260f886e2929f) (w 0x189431584970c4d 0x3ac2c044978c46 0x89445f48839106 0x92612486791317)) (q (w 0x7c42db49a38d4a 0x17ec307860d0ac2 0x28e24e1c035003a 0x14024e6c9c30d76) (w 0x2cc36949df8a4e 0x29ac44182d893db 0xb6600e86150c1e 0x275c16f815b0f3d))) (q (q (w 0x524159806b02fe 0x100c2944883882e 0x192c34f4a0f8a66 0x894460464b8806) (w 0x192c35285731183 0x151c54c838b092e 0x259c3a589f08c97 0x2a4416c864b14de)) (q (w 0x23042b842d9806a 0x29a423d869f0c46 0x270c01a89cd0c97 0x8ac32589de9183) (w 0xb644e180351182 0x192e05689fe85b3 0x2a4401a86bb1461 0x63436648c18a8e)))) (q (q (q (w 0x183c366c0ef0a7e 0x1a6a4b3c01d0bf6 0x1404201869f072e 0xb644b385471522) (w 0xe2c24b89a3006a 0x23449a438b806a 0x7d4008439783ce 0x234145807d07ee)) (q (w 0xa4c34689ff0142 0x2acc4ed84031106 0xd1407b89671172 0xd241a083970246) (w 0xd2c01e82d9015a 0xe2e46080350716 0x189435282490c1d 0x2762124c0350716))) (q (q (w 0x9742fd438b81de 0x1a7a12ec6230c56 0x1404534847b1376 0x1c7c39b803504ba) (w 0x125e16c838b0d76 0x1812460c8650c45 0x12741c449678b62 0x259c112850108f6)) (q (w 0x8ac29388c10b12 0xb64124838b092e 0x1c3435242d9806a 0x24a437642d985b2) (w 0x8944848676892f 0x1404534847b091e 0x11ec34f448f8e3e 0x1aec12e8501091e))))))) (q (q (q (q (q (q (w 0x92416c84970e3e 0x9761248929006a 0x19e423d85270e95 0x125c12e86a50d32) (w 0x26ca124c0350492 0x18407d425d936a 0x15840f882d485b3 0x742fd838b003a)) (q (w 0x1b3453542d5806a 0xd42fd82d5003a 0xb5600e860f003a 0x1b8c1f581f10a69) (w 0x123e4c485708717 0x15aa24bc4b90ca5 0x27bc4044527815a 0x150402b83030c32))) (q (q (w 0x2e401e809707d6 0x7c453288648ad7 0x28142c845898dc6 0xe2c07585890cee) (w 0x2e437a89f70ad6 0xb5402f86bb006a 0x11ec367861c8ad7 0x1c3631186cd8bf6)) (q (w 0x15022b5c0a50ad5 0x1d3e31187590e9e 0xe2c280835514c9 0x1b041cf438b88f6) (w 0x237c2c8438b8716 0xe2c07485a50c1a 0x11cc357805f0e9e 0xd4073805700d2)))) (q (q (q (w 0x1c321c5c00b0d76 0x162402f45a58d76 0x2002247c05f091e 0x2a8402dc05b0566) (w 0x152c21382e505ce 0x11ec0c483eb10a6 0xebc49c45898782 0xa4c44983a307ba)) (q (w 0xa3400782b3082a 0x140424984268d5f 0xb541c544938312 0xd4366438b8ad6) (w 0x1aec16a80350c46 0x168425e85ac8ad7 0x7fc25e88e28d9b 0x7c42a58a6501ea))) (q (q (w 0x6240ffc6e307d6 0x1b32386c05f10ca 0xd2c01e8a6311ca 0xd4432870d0692) (w 0xd9c0da89248e1b 0x1bc454780b3097e 0xd9e33b860d0d9e 0x1bc4547834911c9)) (q (w 0xd9c2c88853140a 0x1834294813d0cee 0xe2c35d82490e1a 0x187209ec2d50ad6) (w 0x3d43684367897a 0x28142c8848f073e 0xd42d288650cee 0x19621c5c2d50d76))))) (q (q (q (q (w 0xb9417386d100b6 0x1aec432838b0926 0xd416a85a500be 0x152c239897480b7) (w 0xa3435780ef1542 0x2b41a083450612 0xd2c1aa803d14ca 0x298c1eb85890692)) (q (w 0x17c35d805b0962 0xd412482d50b4a 0xd2c1a0803c80b7 0x224442438b8692) (w 0x1aec4328529091f 0x15ae02d82d5027a 0x20c045838b03fd 0x17e02f81890d9a))) (q (q (w 0x20e04185270ab5 0x169402d805f0ad5 0x16e01a82d5027a 0xb5435d884510c9) (w 0x16e02d86990c1e 0x156a02fc30908b1 0x108412c413d8c96 0x14412441ff873e)) (q (w 0x2fc109405b80b6 0x4f41b58109021a 0x17ea05fc32d01ee 0x7fc28040f786ce) (w 0x7fe26084fc827b 0xd7414588e51219 0x1b52124c0a10026 0x1a8c16ac5db048e)))) (q (q (q (w 0x237a1b3c0350c52 0xdae30985db0312 0x197c27f83b302d1 0x1bfc2aa805300d2) (w 0x624123840301d6 0xd9c37a80350c52 0xdac2cb869d0bb6 0x16c35180350c52)) (q (w 0xd416a862886cf 0x2a4405989ce85ab 0xd9c2c282d50dea 0xb5602d869d0d46) (w 0x1bfa1b3c05b13f5 0x1bd416a842180ce 0x2bc3b1436786ce 0x744a786a289fb))) (q (q (w 0x84a27fc05b0c26 0x23c09181c5018a 0xc3c4ae88e503ce 0x2a64062c0b3036a) (w 0x741b3858509fe 0x100c01a82d50c26 0x71602d86a30d3a 0x84e33e84bd0c25)) (q (w 0xb562cb89f7128d 0x7160e2805b0425 0x10640bf818511bd 0x165c1b588af0cbe) (w 0xec01a862901a6 0x71433e86130082 0x16121b3c05b0d46 0x71402d8367091e)))))) (q (q (q (q (q (w 0xeec4948a90838b 0x184c34e86a3038a 0x16e02d821300b6 0xc54140831b01c1) (w 0x716022895e81c3 0x19da02cc05905d9 0x25c19942ed90ca 0xf430180e7060e)) (q (w 0x1bb4308842100ce 0xd9e5488035003a 0x196446284c1007d 0xd2c280840b081a) (w 0x103c39b88b9007a 0x38607087aa807f 0xfc1b5c0b91381 0xd9c548800b006a))) (q (q (w 0x7ec539403f80b6 0xf821b3c03d0696 0xacc03582df131a 0x15d2035c1490826) (w 0xd5453785630f4e 0x3840568a7314d6 0xbc402c836700d6 0xd445c803f0292)) (q (w 0xa2a01fc00b00b6 0xd451843679192 0xdd411283888777 0x29a43e6860c8713) (w 0x123e01a86ed0e6e 0x103432c80690dfd 0xd2c01e83bb0816 0xeee01a87370b62)))) (q (q (q (w 0x1bb439b87cd0d3d 0x16c40d83bb006a 0x13fe36283668777 0x215c226891d0846) (w 0x26142c884671282 0x1a34207837106ee 0xc2448784fe8847 0x1b04056838b068a)) (q (w 0xfb4211839b0692 0x188c34683890d3e 0x123c1dd86f108f6 0x103c01f800f006a) (w 0xfe01f892900b6 0x5c21c4c34b150d 0x130442b82f102a6 0xeee3d3869e82e3))) (q (q (w 0x102c311860d0d36 0x2a440b887371462 0x108e02d80351172 0x28c420585b10d3d) (w 0x113640d834b0e6e 0x43408182f108ed 0x40e26181050202 0xd437a844d0079)) (q (w 0x40c0da89ed00b6 0x16c21184c30e8a 0x94448b4103807e 0x184430a845f117e) (w 0x1404128c01d0bf6 0x184427e82768847 0xd2c00e860d0b42 0x14b43d3872684ef))))) (q (q (q (q (w 0x1852226c5a30b42 0x123e1a5847790ee 0x19843f6898b0c31 0x113427fc40909fa) (w 0x40c13b8501091e 0xd401e8a91007e 0x9dc1dd862284ef 0x9de01a803d091e)) (q (w 0xd2c13b88770d51 0x60213bc035007a 0xad40cc8123006e 0x1f6439e87830022) (w 0x104c26083ed07ba 0x9c4080803790f6 0x13041f682f107ba 0xf41a5827710aa))) (q (q (w 0x40c209803f006a 0x185213bc8b900b6 0xd421143bb8b62 0x13fc34f44239522) (w 0xd41dd839b06ea 0x2fc02d881b0846 0x9dc01a8103007e 0x64c1f884388847)) (q (w 0x29ac36281f513d6 0x24b221cc4130c16 0x123e1ba845f044a 0x7d412483f713a9) (w 0xfde31085630c32 0x198412487870ec1 0x1a5c53781f50b7a 0x9261aa83f7091e)))) (q (q (q (w 0x1024311848f0d3d 0x22e401a88ed0492 0x1c4c35442499522 0x16c01a82490c4e) (w 0x10e440d801d03d2 0xe5c29d81230b4e 0xe2c1a2830b011a 0x2fc05984230692)) (q (w 0x40c01f803504ee 0x1b6423b424980b6 0x1c9a13bc05b0826 0x13f433043f78b62) (w 0xfdc476840910ee 0x1b6401f82770dea 0x40c02d84130492 0x9dc43b869e84ef))) (q (q (w 0x92402d84130db2 0x31405f42778206 0xf41a58276818b 0xfc0818249018a) (w 0x292433b403f806a 0x9263028103803a 0x181413bc01d05d9 0x1024035865285db)) (q (w 0x19dc2d682ed07ef 0x16c12487371172 0x6c42e5870085db 0x32407a802c8847) (w 0x48c18882810636 0x24421181df011e 0x15b404f84c90f36 0x89442881e903e2)))))))) (q (q (q (q (q (q (q (w 0x19d430e867f08be 0xdc33d8605003a 0x1cdc176800b0b7e 0x16c01e834b0492) (w 0xb645c803f006a 0x1cda01bc47b1441 0x9da047c6050206 0x22e433b85ad07ee)) (q (w 0x108c0f1409180b6 0x7433a885103d2 0x181433f82250166 0x2442df881b0c3a) (w 0x16c01a802d011e 0x1812016c03f0c0a 0xb433b8241006e 0x20ac07b402d807e))) (q (q (w 0xfe40d871e806f 0x54c42b408f80b6 0x23c016409185e2 0x23e072823c805b) (w 0x3d630684090c01 0x1812046c08d0b35 0x382081c01d04a2 0x11342d642418172)) (q (w 0x1cdc02c8a728493 0xf417683030712 0xec00585471522 0x40c016805b0082) (w 0x2c1b54059806a 0x1ac120410380b2 0x2c02c810300d7 0x1bb202cc8b900b6)))) (q (q (q (w 0x40e00588b900d6 0x2a64056840b0d81 0x2c2a387371382 0x1641a5803d0206) (w 0xf4035803500b6 0xd400580590696 0x240202cc05b1172 0xd402c824901a2)) (q (w 0x22c05f406b805a 0xd5401e80830716 0xd402c806b0696 0x1440b8402d805a) (w 0xb602d802d1172 0xee021803b0a35 0xb601686b700b5 0x103c1b383590e29))) (q (q (w 0x91c1098a9880b3 0x176c20580350c52 0x1aaa035c02d0d3a 0x61c309887d1036) (w 0x18a42ed805b0aaa 0xb52041c035005a 0x15c07580ef0dfe 0x19f401a86290106)) (q (w 0x1aaa02bc02d0b0a 0xa6c35386d90b62 0x19bc04b80a513ee 0x15c20984210eba) (w 0xb433e805b0b0a 0x2bc4e7806a80af 0x12e4195406b80ae 0x1a742048a910d4e))))) (q (q (q (q (w 0x1c7c4764083805a 0x31436c86130dea 0x13f432f84090106 0x15c005806b0826) (w 0xb434e805b0cfa 0x1b743e44057806a 0x144d6406b84aa 0x2fe00288f68107)) (q (w 0x31620c807304b9 0x3202fc46700bd 0xcfa081c57d0e7e 0xc0a120c27304de) (w 0xf6c16f424980d2 0xeb41d7843484a3 0x9de03488e884bb 0x129a16ac0b112c5))) (q (q (w 0x191414542ed9232 0x4c4db43038d22 0x39a188c27504e6 0xfb4501432b80de) (w 0xdae3fb85e086cf 0xd121c4c6e90cfd 0xbb2011c023003e 0x142435142ed8962)) (q (w 0x11ec32c438b8a0e 0x122431143f78cbe 0x8c14c44218bc2 0xa6605c86ff068a) (w 0x1672211c01d0e25 0x1fc461443980fe 0x119e03f839a889b 0x11de03f801d1155)))) (q (q (q (w 0x287a247c9e70e6d 0xa041c044b98756 0x1fc4f444c984fe 0x13fe03f88ec89fb) (w 0x149e30c84090c45 0x156e32984090ced 0x15ae15f82c3112d 0xd0e00280850685)) (q (w 0x17aa2c2c3c51229 0x1fc42545898912 0x16761e289428b37 0x1696314847b0c45) (w 0x1be42d3c0db0531 0xe1426489db09fe 0xe2e35b838b0e3e 0x27ca187c30f036d))) (q (q (w 0x1fc35b871f003a 0x196424485e68bb7 0x108611284208c97 0x20ba0ecc08503b1) (w 0x1adc38f882706e2 0xc741c082870716 0x169c21084c90ba2 0xe2e26483850bb6)) (q (w 0x209a03ec20300f9 0x143431244218fbe 0xe2e35b838b0a12 0xe2c286c0ed0709) (w 0x115c102830e8717 0xc3e45b84ab08aa 0x115634c84890be5 0x17e21cec07f0739)))))) (q (q (q (q (q (w 0x1a7c00e85a71112 0x13243458a5900fe 0x1a94202871f070a 0xe2e1c586610d6e) (w 0x176e200881313b5 0x1a62337c03514a5 0x27f439b46af88f6 0xc34342807f1076)) (q (w 0x103c3ca46cf8c3e 0xd241b884668dbb 0x36e06d86fe8dd3 0xe2c39186e90d9d) (w 0xf3c33c46cf8986 0x143628686ce879f 0x7f40f2844f03c5 0x16262c48676889f))) (q (q (w 0xd241b887230735 0x1fc1c5850d0d16 0x1ba624485f88d9f 0x102441d87990932) (w 0x126600e807f0cc2 0x1db402a814102cd 0x1b742ab83e3030a 0x296428a80f9081e)) (q (w 0x1e9434586b30932 0x198420482c30d2e 0x13241c086cf0d3e 0xe2c191850d070a) (w 0x165a07cc4c30e3e 0x1df4111816788f6 0xe2e37c801d00d6 0x12663b887f10c49)))) (q (q (q (w 0xd12055c2950155 0xa6405c80d5147a 0x19cc4f8839a852b 0x21e42c3450d80fe) (w 0x1a8e35786a28d2f 0x130c41d88630e6d 0x1abe03f84bd003a 0x3e4357881b0931)) (q (w 0x1ace03f89a68d5f 0xe2e27284bd0715 0xe2c066816712ed 0x1abc37c85a50172) (w 0xfb4207891082cf 0x744238a448717 0x12f403f86890eee 0x1b3e11188d28d5f))) (q (q (w 0x140236ec6af0ce5 0xa1c15f82c30bb6 0x742e8831d0706 0x1bc603f84bd0eee) (w 0x17aa386c27f1031 0x19f430e858b0cce 0xb5414a86f90de2 0xa563868777003a)) (q (w 0xeac1d881b708ad 0x115e2d389070232 0x276a2c5c07f1481 0x123e03f893d091e) (w 0x1c1c02c802300b5 0xa0c1be80b901b6 0x27c401b402380fe 0xfb4207890f1226))))) (q (q (q (q (w 0x2a8453e807f0506 0x8c37c858b097a 0xdc416a8457091e 0x1b743bb801d0986) (w 0x8e07c829506fe 0x1b24501823503ad 0x24741c585bf0332 0x24f44ed873707da)) (q (w 0x1a5201bc07f0802 0x2ec497405994c2 0x1b641e6854881b7 0xa5605c873b041a) (w 0x70c207879d0471 0x1c3439984210faa 0xc743a987df08c2 0x145428c862486fb))) (q (q (w 0xd64489829488af 0xdf41bf89070542 0x1f7c3a984c31402 0x8c23084a71086) (w 0x144432f402381f2 0x1dd435942958caa 0x19cc07988bc86fb 0x1adc51786f906fa)) (q (w 0x3e401180510e6e 0x1adc3ba437d80fe 0x1fc011837d006a 0x8143f281d686fb) (w 0x11843a98843061e 0x3e4261802306fa 0xc3e0f687b88047 0xe0c1bec70d0ad5)))) (q (q (q (w 0x8c19184c30e56 0x12e4418448f81f2 0xd7428644b9881e 0xdfc25c450d8cea) (w 0x8c07c84c3091e 0x15ae3738624891f 0x59c30e882b0ce5 0x1fc011834906e2)) (q (w 0x1fc24c88c282cf 0x123c01183710d5e 0x12640b3837f0a1a 0x8c07c8371091e) (w 0x20c41bf837c82cf 0x12f400e8a44891f 0x1a1420287750d12 0x8c32a8681091e))) (q (q (w 0x19ba24cc07f01f2 0xdf42ed807f0eea 0xe0c14382bf0586 0x8c191801d0e1a) (w 0xe6a0b3c4bd02ce 0xdfc25c807f0eea 0x130c1b8849902ce 0x59e011834901f2)) (q (w 0x19cc288848f079d 0x59c33a86530cfa 0x8c1a480f906e2 0x115c1cd416780fe) (w 0x33435642bf80fe 0xd24392839a879f 0x1fc011867306e2 0x11841e7858c8737))))))) (q (q (q (q (w 0x126603f84bd043a 0x12f451a86ad0b0d 0x12f41e744b980fe 0xc3415f43cf80fe) (w 0x163215fc3490932 0x15fa24cc461079e 0x14541c682db0912 0x12e41e785910b26)) (q (w 0xf3e03f84bd003a 0x12641e780510e6d 0x87423082bf04b6 0x1ccc1cd82bf80fe) (w 0x130c07c84610646 0xe6e011816706e2 0x19cc1cd825b14f9 0xdc439982bf0ca6))) (q (q (w 0x3e423083230986 0x188215fc02302ce 0x1a043a882331056 0x59c1ad82bf120e) (w 0xdc407c80230692 0xc42011c07f0986 0x130c19680230922 0x3e6123897e8047)) (q (w 0x15320b3c4fd0c0d 0x1fc1b442bf8d7a 0x1954285866086d3 0xf3e239839c8737) (w 0x141c38f8a690a01 0x1cdc20686150c26 0x24a437680230c02 0x10bc280449980fe)))) (w 0x12643038a6905f2 0x141c4948737081a 0x180430a871f0c26 0x24cc07f0046)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,6612357715470792692375182931247176),(14,516155),(17,1094496219915993147),(22,74960152927990713460465758),(23,12886392895),(25,62871780364736984255660168),(26,1116998822741934174),(27,42041906583190587060306895548538134639),(29,8781614063215860342918),(30,14362869846),(31,1974395),(35,1139516820946280621),(38,14429921343),(40,2072751),(43,74960153018066005012521054),(44,16644874359),(45,74962256077494797095149662),(46,968374534997680271),(47,9335178534808968667314),(50,1089977224978096297),(53,3712052378170168827655000110358554),(62,1121514516997619865),(63,95),(64,100615448510550),(65,1089989321216409735),(70,116010826260627),(71,8781523978030515675274),(72,1139543212044034222),(74,1126029661027295371),(80,118211795427475),(85,8412683683695116361863),(95,1089989317391147143),(96,12416393279),(98,932341339932147846),(99,9224444023323630092460),(107,4612231017210325721117),(109,972895730502393991),(111,544751652661578232786224021644),(112,8929192518855072825478),(113,5030354530930031306396609131528248),(122,13825335354),(123,12885909568),(124,576522879072960559),(126,1342097980676988938),(127,873790146729820294),(128,873792345753075846),(129,589328374592813001318297878667),(130,124804368777350),(131,14315123789751604543522),(132,873791246241448070),(133,873793445264703622),(134,873797843311214726),(141,107214464712872),(148,95668787273862),(149,100066833784966),(150,824243403734728790),(152,8966086007002491936902),(153,109962371203209),(157,589328375810464763713057996970),(158,21270122678718304475098229727021219896),(161,1486230763086635018),(165,95669055742090),(167,174245343525695840191992633337432903319618),(170,76169927396920719559073873),(172,8892402629995650326701),(175,76171514204273408931684519),(178,6309281903255759478822),(179,576511335140376593),(184,9335169527061703049390),(185,7342335619424651501590),(186,7158165463547801387146),(187,828762948495294599),(188,75264524673638461812965552),(189,1121530463943147702),(200,8781438404139701903502),(203,8781474434036165386382),(211,596750272947444991838423187624),(213,1121523865061171383),(219,100067639189650),(220,133052988022930),(223,9298023757610624966720),(226,1071971074416402571),(229,968389382431228047),(231,517946396499173414),(232,517946396499173398),(233,873799495061913738),(234,4353679326865904680982),(235,124806650757288),(236,12416606359),(253,117661637140619),(255,1139534964096098474),(259,1139547609419391129),(263,118207634554970),(264,517946946456313882),(265,16644006008),(266,549472143847866410),(267,14362787926),(268,549472143847800858),(269,549471593488007194),(277,1433723),(285,9187577558970179969174),(286,71938244428025984411877514),(287,16913465473),(288,14497276099),(289,1026919682631073959),(292,14362992779),(293,118209782366271),(294,76171514204273408931692711),(296,9261337496076611313806),(301,139104932995265),(302,132507124932816),(315,130855844044939),(316,136355548954735),(317,117661704511693),(328,119309226336310),(330,136353267327054),(332,7969961827025531887770),(333,4243188036150737166358),(334,1089956880120168541),(337,1071984816164249742),(339,136903225057464),(341,1049431081818857606),(343,8781614063769106317451),(346,113263389532298),(347,1089956879381831773),(350,1126030763894612138),(351,5313238806761574957103),(352,1121523862846480534),(357,508960089509019718),(359,8855509140198896779432),(361,599234917775169003890102419602),(362,133605160050835),(363,70427825131357038657519750),(364,864787346192793743),(365,7121267441558950232111),(373,927820695659610193),(374,621521163913794005111881080892),(376,139104396001450),(380,76169447903163196956721199),(385,1080980472493310064),(390,2048241),(391,596759038729620380975490383927),(392,137455262523574),(393,117661972979858),(394,133055135768722),(395,133055269986450),(396,824256049930616982),(405,113809789468807),(411,71939498959767378251604110),(412,9335174031210079256727),(417,65289927305010855410032787),(423,1126032963588931754),(428,128107534688406),(430,8412692696941886718105),(432,9187505488733100589209),(435,76473782548160517324259532),(436,549489738181656650),(437,9150449851754151936057),(446,9150670553429292195996),(450,16913244316),(451,576496490391142429),(452,1134992876326314011),(453,139104395796656),(454,4501537040870077489214),(455,517964540790104138),(456,9298280542513911234761),(457,463918595744325646),(459,1089987120582672534),(460,1121523865061171369),(461,138552290582606),(462,70375254491216),(464,436899197540098077),(466,11677458487),(467,16242204871),(468,101167351947411),(475,35667370430758769427931215),(476,5132066197312469211528637899882534),(477,1134960438518939706),(483,626472924476808980763803721880),(484,131957033337000),(485,7895638857495125418006),(487,8855364976077251027036),(491,1007718),(495,75566793013019769407094922),(501,508960090515767313),(507,136353267245134),(510,616566986126356214876518875309),(511,76171551088753260402933930),(526,1135041812513890484),(528,1121530463741739208),(529,576529476142719032),(530,4169450602749730758703),(531,4722875446807511826479),(532,1139547611231748280),(533,35666521677843004056191001),(534,76171514204269013099806900),(535,12214329391),(540,414381198463688733),(543,132506990543024),(546,8375371313497647243314),(547,4280162589091381600311),(549,1121514518809747640),(550,119305602343004),(551,9187559537425448886422),(553,7896134288640320413774),(554,131953610121328),(555,131954281291873),(563,70375254491224),(568,1139547061408506029),(569,1080977169931051089),(570,1135041812513849524),(571,4722929497701635285051),(583,76473708761178724592459970),(584,13087727702),(585,174244845044907582999968627454990570995759),(587,113257952993358),(588,9298276039462697492686),(589,4464643554371925901368),(590,68726322634845),(599,1121523863249158325),(611,138554572234864),(612,16913244361),(614,9150512881256066572303),(616,1089972277175812262),(617,8375353294700285845542),(620,4243188036150669795353),(622,1139547611231649980),(628,8707800065326412341423),(632,33248374904215516744040465),(635,4464503913093844484121),(637,4722884457306845331515),(638,576514084792033297),(639,576527830432464955),(653,8781614063219014484102),(654,1139547611231781052),(655,3187015),(656,2711851),(657,80273610948675),(658,14315123807345938333762),(659,113262583472192),(660,80273610948710),(661,8855364996965891448886),(662,1089951383434608754),(663,62266099870727869073277062),(664,103916131229862),(665,1080944184179867760),(667,1126034063570518211),(668,125903880405126),(669,968375087236792467),(674,544971292731129894),(675,16913416315),(676,1139548160517415093),(677,9664684048),(679,8412544060560386654376),(684,7895909108658951888924),(685,13825335386),(686,39549157744366023161490262293113553030),(687,1116992773347090489),(691,136355683942519),(693,8855301932278463569979),(701,9187568552321285021865),(702,71939498851661743459262606),(706,9187564044322738634842),(708,12214788186),(717,4612235522460495913022),(718,1121528812863414441),(719,819735405792378934),(720,80273610948666),(721,864771402066083904),(722,136352327721024),(723,66801121495535287434403997),(724,927840490828922958),(725,562985691508981786),(726,80273610948698),(727,80273610948704),(728,68725987041368),(729,1080969473349263407),(731,4464621029226963206169),(732,436896997308817433),(733,563016481593065532),(734,1135006073687965820),(736,11677458478),(737,563012082338586641),(739,138548934877277),(741,1089972277175771305),(742,1103483076057931942),(744,7969961829224957935810),(745,1135039060446134318),(746,1044952773643403353),(747,869295894897729693),(750,76473561196214090502406312),(756,139104395854000),(769,136353803870266),(793,4908798741333158833202264963145742),(795,136904567341208),(805,113261912449102),(817,14362271834),(822,76473745650139080577949864),(843,62265435531203597015040059),(849,136355548946544),(856,13825351791),(857,576525630872182843),(858,5050914267515486609700252560834694),(859,1990897),(860,4169432588351288246319),(861,16107552879),(862,576496490189807633),(863,16107036730),(864,136349643227225),(865,1117024659184681049),(866,8892357580805304279174),(867,9298280542513306992820),(869,932346290217803914),(870,80273610948731),(871,576496490391207965),(872,1080943082252017745),(873,824256600021844102),(874,38690127764709004070862910),(875,138552290541679),(876,16980533486),(877,137454927315139),(879,1026938926433427591),(880,589328375478400849638631948430),(881,62126769504303),(882,1080949679992873053),(884,1135007169977966695),(885,1121521114201645228),(886,12886327359),(887,12214345791),(889,119311374540934),(890,16644751479),(891,96217603424391),(892,16644489335),(893,11677474879),(894,121510397894802),(895,118209782169742),(896,1026919683100868776),(897,1130536013192077488),(898,98967590600800),(899,118211527385238),(900,824250001341440142),(901,114363102445743),(902,14832705692),(903,116009685147786),(904,138005152424082),(906,139104396050640),(907,9335174031211018780849),(908,819733752497750062),(909,100615448510488),(910,576496490458341424),(911,2064507),(912,12885958714),(913,16913006721),(915,1134987379708313724),(916,9187564047075276095689),(918,657604169670852686),(919,8781587041620982030471),(920,1026919682631098536),(921,9335178535358522949788),(922,16778911919),(923,11677712430),(924,1121528814205788361),(925,1139547611231699126),(926,139105000005852),(928,1121530462063755417),(929,131957033336999),(931,85770296336442),(932,1121496924475826326),(933,4612217503663067455550),(934,1071970522580246698),(937,1139547611231617208),(938,137455262802098),(939,8929048386074810925199),(941,16241836151),(942,96217603424395),(943,98967590600806),(944,1126032413161808045),(945,113811198787734),(946,1085473625686343855),(947,2048111),(948,626472924476817994559859818664),(949,941322697374924887),(951,1139547611231748312),(953,1121502422369714342),(954,16644964481),(956,117661167575174),(957,1134992872366907451),(958,85768752603197),(959,1089956879381569597),(960,1089970077414260850),(962,137454323122290),(963,9261351020069498773677),(964,972895731307430035),(965,16107036768),(966,1080959577744744497),(967,8781519474430888452238),(968,16242098295),(969,16711983288),(971,72544330804451768110547086),(972,576527830432464958),(973,16912711773),(974,1126030762283868333),(975,1135039063399211180),(976,131955691233424),(977,139104396050608),(978,1026942225639629000),(980,85772309971079),(981,968389382431228038),(982,35667554709024130031992854),(983,3579078218551902052378),(984,6530642832140206915598),(985,38690238436167345779466269),(986,35665710034614558912618518),(987,851250702679785528),(989,1116976274834137143),(990,16241352800),(991,131949650665584),(992,9298244486775031799964),(993,71938244396500787288752267),(994,8892357580805304344770),(995,8892127876879786115216),(996,549472143847866394),(997,1085473625216540847),(999,8929021365024385925136),(1000,1071952928111419431),(1001,4722659250934244638749),(1003,626472924476817976968210743453),(1004,139104395952309),(1005,316949224232560306154298155055),(1006,36876591447815424003498039),(1007,16711983320),(1008,1071960626908471438),(1009,1071952929991499918),(1010,139104597057709),(1011,11677450286),(1012,62128917250127),(1013,1071952930192801934),(1015,819754099772031039),(1017,1080943079768596527),(1018,972895729025728659),(1020,113810661916807),(1021,132502896590993),(1022,1126032411886985386),(1023,972895730905194646),(1025,7084252354570109820987),(1026,118211594215559),(1027,68723839295536),(1029,114363102478511),(1030,8781442908837834244235),(1031,118761685573767),(1032,8855301946026721869968),(1033,74962293218737005824442568),(1034,968389382498336903),(1035,1116998273120706712),(1037,2072817),(1038,517963990832963654),(1039,517963990832963606),(1040,70424282919606135317520431),(1041,7969961829225159319755),(1042,3468402267055859392538),(1044,8597124086889448800398),(1045,436900847076180033),(1046,113813011087535),(1048,9335137994166119268546),(1049,75566829870472521126871208),(1050,10469744698),(1051,562999985160208413),(1052,534855082416361340200658010191),(1053,2048175),(1054,553978492321456153),(1055,553996086655246361),(1056,1121530462063894697),(1057,136905573990569),(1059,13825335392),(1060,828762948898070675),(1062,576514084523606095),(1063,9335178535360469106861),(1064,544971293200973880),(1067,1139543212043911340),(1068,8892402629997260972201),(1069,828762948696940718),(1070,1139544862452711644),(1071,828762947891437703),(1072,1071971074416271499),(1075,9335178532060927746253),(1076,1071971074416623761),(1077,4612235510914348630090),(1078,116010759078035),(1079,101712409403439),(1080,1085498367650693293),(1081,14362787959),(1082,4722929486155488100432),(1084,436899197137412125),(1086,563003284097818672),(1087,8781582520977380950155),(1088,8892402596457726746766),(1089,1135039061385666699),(1091,9224471048769685340372),(1092,38690127728674708889518135),(1093,1117024663345430617),(1094,1990894),(1095,1990863),(1096,2048207),(1097,544997684231815238),(1098,1139547611030290645),(1100,113809789468811),(1101,932341341542989959),(1102,972895730904776839),(1103,8781582524825738797191),(1104,4722659250933976137753),(1105,968374534997622918),(1106,1139547611231781084),(1107,16779157731),(1108,118211392749703),(1109,38690238445171796456726590),(1110,62128917282895),(1111,508960090314367005),(1112,8006463442074871758928),(1113,97315168198715),(1114,1121530462130856089),(1115,1121530462130938039),(1116,1982691),(1117,828762948696916136),(1123,36876480686282890522845210),(1125,136347697217651),(1126,132502896615566),(1127,680106771759169623),(1128,564559297937638673671957897362),(1129,576496490458341432),(1130,1117025762857148505),(1131,133603012305043),(1132,68723839295544),(1133,16779190479),(1134,563003285842886721),(1135,436884901942657053),(1136,3468402267056396263453),(1139,9261337493325751902350),(1141,563003286044147741),(1143,8781483445084180832426),(1144,9298276038908578627644),(1145,626473226450018471840713294012),(1146,4722929497701635309627),(1148,8929048386624566739079),(1149,9224444023323630477517),(1150,851247403742150682),(1151,7933027793832921579583),(1153,4612185971318447603792),(1154,7637771797866612899974),(1155,9335079443521531822237),(1157,1089989871509602502),(1159,1085498367919333575),(1160,1085498367919333552),(1161,8412683683694915371161),(1165,73147945114479450767392918),(1167,8892402627796627038377),(1168,4464621029226963197977),(1169,563016478237351991),(1171,1121530463741477031),(1172,1990831),(1173,117112015798416),(1176,1121502422705299632),(1177,9335178535360469369037),(1178,1089971726278901906),(1179,9187505488733838868674),(1181,1139547610493149365),(1182,13825335343),(1183,1121529912375042229),(1185,1121523865061089449),(1186,1139547611097399465),(1188,7084346957107501006992),(1189,977334451762331713),(1190,1067478468093370536),(1192,118761685950611),(1193,2072687),(1194,9224444017824461340810),(1195,1121515068766748853),(1196,9187564044322335940742),(1197,819741454247182390),(1200,113261912383542),(1202,6604483882421463040082),(1204,133055471313042),(1205,1139547609419415733),(1206,436884902144081968),(1207,12214550591),(1208,1121529912375124149),(1209,8781474434586324050062),(1212,6715258910908740976686),(1213,4464621025928226742289),(1214,576514084456497177),(1216,113813212225681),(1217,131950053400672),(1218,139104597450972),(1219,563014832191553595),(1220,544997681681260569),(1223,1085463729074946190),(1224,132505111232683),(1225,576514084792131664),(1226,968389382431277206),(1227,576514084523597841),(1228,128105319817350),(1229,1139516820879220912),(1230,128106460790951),(1231,16443400371),(1232,5132038958098465443771321981173928),(1234,941365585442832528),(1236,684599924280991799),(1237,1135013221654495404),(1239,968356942811578464),(1240,873796744135131270),(1241,71938244391981243870298246),(1242,13893132463),(1244,7342335626572550955046),(1246,7711671320714378879023),(1247,1139548161054744764),(1248,8929048386074810925190),(1250,9150287705671201398812),(1251,2072783),(1252,74961333870937287085457558),(1253,15369437304),(1256,71939498793112749145948328),(1257,819708464736944157),(1258,864790096045736000),(1259,130857723052202),(1261,16107815023),(1262,576496490122706969),(1264,576496490458251311),(1265,824250001677009043),(1266,118211594363033),(1267,16779190447),(1269,98967590600762),(1274,73147982048515389874880712),(1275,136353804386393),(1276,576514084792131672),(1281,9224444023323630354636),(1283,75264524673640662379733168),(1284,1126030762283770029),(1285,101713214709819),(1286,10470252679),(1287,1080944184179867759),(1288,9298086833846011830353),(1289,8855401009271242760281),(1290,4501523500931586908202),(1291,9187577548526832779416),(1292,1121496924677357718),(1293,4612231017210392829981),(1299,8929052894624254116008),(1300,132507124932784),(1301,995414823251222622),(1302,116010692018355),(1303,131955220668463),(1306,927827290380263451),(1307,4501415414540529975325),(1311,1139547611231264925),(1313,8255176763),(1315,1080962878159519856),(1317,1026919682966642856),(1318,1049464069583937707),(1319,12214788211),(1324,138554572284001),(1326,1080963428250927248),(1327,1135006073687965819),(1329,1982587),(1330,10201554968),(1331,12214820918),(1332,16643973178),(1333,1116976276981882938),(1334,1139547609419407541),(1335,9298275989428407902297),(1336,9298275991627162722397),(1338,1022435325195247754),(1339,9298122867041077305433),(1340,131955757604976),(1343,138552827412599),(1344,684603224963620951),(1345,1089975026022015142),(1346,6789212565475876470904),(1349,563012082338586703),(1352,16644980855),(1353,8929151952371149709393),(1355,8929174500610487468182),(1357,131949382230128),(1358,133054732361806),(1360,13825433678),(1361,16107135088),(1362,9335174031211018780839),(1363,71939498959765728715653262),(1366,76171514204273408931717300),(1368,109413085282471),(1370,1089933788496764957),(1372,117658214129692),(1374,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e618e83230ba1 0x140614382890701 0x18342ef802f1111 0x1c8c011871f01ea) (w 0x5941f2450780fe 0x29644c1868a82cb 0xe14076850687cb 0x24dc19384208a0f)) (q (w 0xe0628084c90702 0xb9c1b888b10b4d 0x1adc03f86010c1e 0x13241c280230c0e) (w 0x183a264c7230a0e 0x3743b24501915a 0x113c0a48a748a1b 0xb0c15d83dd13ae))) (q (q (w 0x1cdc20b850d0702 0x1854303850b05f2 0x141c264807f03fa 0xe1401184c30932) (w 0x1fc515860685f3 0xdf61be85008703 0x181c300860b06e2 0xfb4280444f8046)) (q (w 0xd0c0db81bd09b6 0xc74193805f0646 0xdc4386844f0706 0x181c30082f90986) (w 0x29ac415405f8046 0xfb4207890f1226 0x241c1bf85fb06e2 0x1fc17c80230c16)))) (q (q (q (w 0x183c17387da836f 0x180441d8737036e 0xdc2fd86130a22 0xbe41bf860b120e) (w 0x1fc011860d0986 0xde011860700be 0xde01b80ed00bd 0x7a41f687b70a39)) (q (w 0x1c341c087530842 0x17e39085fb08c2 0x24dc25383c30a01 0xbc02f837f120e) (w 0x1184303860b06e2 0x1c344588420805f 0xb9c28a846106e2 0x1fc303825b0c1e))) (q (q (w 0x1f5c10285dc80bf 0x17c48382331082 0x180401b8461005e 0xbe17c80230c16) (w 0x1c5a01bc2d901cd 0x75c3b4405f826e 0x103c1e28434836f 0x12e41be838285b3)) (q (w 0x182c1b886070e1a 0x38a18ec0230c02 0x123c2b0860f03e2 0x29a406d80ab0692) (w 0x241c303802d0c1a 0xbc17c831d06fe 0x184c2fd85130c16 0x181a055c07f0046))))) (q (q (q (q (w 0x1fc30980350a22 0x2ae011802f0156 0x1c34186894b0841 0x118426183710c0e) (w 0xbe405580230bf6 0x24fc4f540db80fe 0x28fc48389371082 0x36c305846106fe)) (q (w 0xbe4055802f0046 0xce404a8a7481b7 0x1cdc4f5823b032a 0x147416d822d0462) (w 0x24dc30382c30a2a 0x7f412d88b70c1e 0x2ac230860b01b6 0x8c26182f9005e))) (q (q (w 0x8e01185ff00fe 0x8c2e884b913e9 0x11fc24286a6805f 0x17d423c85f6812b) (w 0x1fc1974095812a 0x36e03f839e8157 0xdb2071c07f07d5 0x1fc19a42c380fe)) (q (w 0xc7603f833285f3 0xcc2193c07f06dd 0x1fc168432f80fe 0xb3603f82cc85a3) (w 0x20e2198c07f1055 0x1fc475433380fe 0xd0e03f84fa866b 0x238200cc07f0031)))) (q (q (q (w 0x1fc4bd436d80fe 0xdf603f873686df 0x22aa1bfc07f1049 0x1fc47a438180fe) (w 0xb6e03f82da8707 0xd21cfc07f0da9 0x1fc016403580fe 0x16e03f805a805b)) (q (w 0x124a09ec07f0279 0x1fc02b43eb80fe 0x1a8412d86a880af 0xe6203fc5150a16) (w 0x8144ab444f878a 0x824216844e88ff 0x10b612d8111078a 0x2a12247c2750a6d))) (q (q (w 0xde421c44938366 0x75609081d48933 0x10ea25cc1a107f9 0x289a264c3f11412) (w 0x4aa26dc8bb037a 0xa3c17c44fb8042 0x82410289d08a03 0x7e00f80be8a0f)) (q (w 0x184205fc3750cf5 0x71c10644238846 0x8361ba84fc838f 0x12aa286c1cd0eb5) (w 0x1aa2289c1f70b9a 0xc7c18a4537900e 0x14ee0d8853a8b17 0x22722d3c0b30f11)))))) (q (q (q (q (q (w 0x11c3c045bf8176 0x78c0af81c10b9b 0x139416d87e703ca 0x17d40fe84f90d0e) (w 0x38c3e745db8a1a 0xb6c3f381c91262 0x14342fa84e50c4e 0x17761a4868709f2)) (q (w 0x12a42ee85cd0839 0x1f9c3c8835b0792 0x13e434384e505b6 0x17d431381fd0836) (w 0x48c2ed45cd8a1a 0x139416d87e703ca 0x17d40fe84f90d0e 0x22dc20d80b90a1a))) (q (q (w 0x1e4428685f50c4e 0x1e4405c81e48bb7 0x7f42ed85cd0246 0x139431382db0fce) (w 0x13e4343850d0bea 0x139401a86268b9b 0x17342edc50d0bea 0x1f2c05c81e28b9b)) (q (w 0x17fe172839c8bbb 0x5742ca843b156a 0x1e442ee87810bae 0x176c0fe842d1262) (w 0x17343508413033a 0x139431382db0fce 0x1a1c28685f509f2 0x175e19d84ac8b9b)))) (q (q (q (w 0x17d42edc0b90f21 0x20343b145dd8a1a 0x199e20c86cb00e6 0x199c3d5808d01c1) (w 0x1e442ee81e5024e 0x1652333c50d0bea 0xea429680d311be 0x5bc3c886ff0c22)) (q (w 0x173434381e5024e 0x176c0c2850d0bea 0x176e333850d0bea 0x108a1acc3590791) (w 0x176c0f4842389ca 0x176e02886a90b9a 0x119c2a980eb056d 0x38e34384e501c6))) (q (q (w 0xd020acc3fb02b1 0x1e4415bc345152e 0x14342fa85dd0bb6 0x199e0758a9287f7) (w 0x1732337c86d05a5 0x256425444238846 0x6c40f4841d03a6 0x1b4c16984230016)) (q (w 0x10443e2866f102a 0x17742ed86470d26 0x1e441ab850d0bea 0x10762628a9107f6) (w 0x108e002886d0f55 0x1d5c07380cb00d5 0x13e42728611044a 0x107421185cd09da))))) (q (q (q (q (w 0x17d42ed85dd0f22 0x176c4e0441d8a1a 0x173628685f50bba 0x173449a83151009) (w 0xd5c28685f50bba 0xc563c883fb1522 0x10d41e284a5144d 0x1b4c20887c50362)) (q (w 0xfe418a80050846 0xd5c49b841d0d52 0x191c34987911522 0x14342fa85dd0bb6) (w 0xfac06d431587f6 0x13b427a84f909ca 0x17d41a482b687d7 0x1e442ed85dd0a1a))) (q (q (w 0xc5407186a0856f 0x1d0c0f240e3856e 0x80c1a284ad0542 0x101c3cc42b786be) (w 0xfe60718798862b 0xfee051809d0a59 0x263a0d5c1ab0069 0x2c3e1441d80ce)) (q (w 0x173602887e68a1b 0x1a9a2edc01d07f1 0x119a03fc51100fe 0x1f8c09545dd869a) (w 0x742fd466f8306 0x1abe1b883688d5b 0x1b26313834d1039 0x157236ac2bb0569)))) (q (q (q (w 0x2334006c00d000e 0x1a1428b861e8abb 0x9ec145445788ae 0x158a13dc7390f8a) (w 0x1c8a36ec5e109b2 0x6bc30746e79036 0x115e37384568de3 0x17321b5c55f06d5)) (q (w 0x9042e8455f80aa 0x1b4c04480e68b9b 0x2bc005800500ea 0x1746243879880eb) (w 0x187c30387d30b19 0xab41bf46e788ae 0x1b6c4794713819a 0x130446d46db87da))) (q (q (w 0x1405a89348e43 0xf7415c8a028e47 0x1cae12387988e4b 0x213c10e88d30c01) (w 0x16a425581e90982 0x172239bc59d14da 0x1e6239fc93d0ec2 0x18043a2c01d0976)) (q (w 0x22e439f865d153a 0x29b42d4873708c2 0x1c8422b86190b3a 0x9143cc459d8982) (w 0x16742f3864b0c32 0x5622cec4570e42 0x75c32a86510ed6 0x22942a483710046))))))) (q (q (q (q (q (q (w 0x22e44a287530a3a 0xfb420084570982 0x26120acc7210b3a 0x192e1f683dd0daa) (w 0x16a41e281990f45 0xbc40a4864b08d6 0x24f42e481590e7e 0x1c84260859d0802)) (q (w 0x5643908aa082b3 0x50c29080fc82b3 0x50e0a3819081fb 0x12b20c8c1c3095d) (w 0x5f20e3c4a7038e 0x126a0bec17f09f6 0x7b442841ef83de 0x12be2058798894f))) (q (q (w 0x1e6221cc3770871 0x16ec2fb44fb8812 0xbbc17985248a43 0x184c0f685fa85df) (w 0x1676284839e8a4b 0x20a20acc83102b1 0x10603988610082 0x1b2c02086ff03f5)) (q (w 0x106088807303ee 0x946282807304a1 0x6044ce83db05c5 0x141403982510866) (w 0x20a44ce870a84a3 0x1cc02082510306 0x120407142518222 0x17de15483c88b93)))) (q (q (q (w 0x119a13dc3ef04f5 0x22e40b8464b8696 0x100c17886a08ca3 0x1fa2390c69b1172) (w 0x17243cc47378692 0x1c060c987008e7f 0x1e623a7c41505c5 0x1aec3cc475194c6)) (q (w 0x1d6e1a685348eb3 0x1d863cc848301c5 0x1e64123c2470d59 0x162c255476988ae) (w 0xbac342476b92d2 0xcec3bc476d88e6 0x1e4c10186368ee3 0xe7e23d839e8eef))) (q (q (w 0x12340fe89cb0a9d 0x4bc02f84d08a9f 0xa5412d839a80bf 0xe6e55e8466852b) (w 0x3b441a839d0c0d 0x91435684eb003a 0x28323c1c80b05ca 0x16843fc878981da)) (q (w 0xe723cac01d0566 0x181c17a84eb106a 0x3b400e853f0c1e 0x914356819b033a) (w 0x32c3d786048f47 0x2af406d47a7803a 0x1e9e3d387630162 0x60412287950d59))))) (q (q (q (q (w 0x1e5603984190f46 0xb84307899d0879 0x16043d382e505ea 0x3cc07680f10a7e) (w 0x1e8c0c087950c0e 0x1cc20c8783055a 0x1ab40e684eb003a 0xe9400e8601048a)) (q (w 0xb6c00e8606848b 0x177a123c24709d6 0x91612282f5803a 0x8f2123c5c1048e) (w 0x1cc4da80b903f6 0xc9437041fb8832 0x12b41d2c4a90de6 0x60c16b81db00ae))) (q (q (w 0x2d42758043008a 0x26d420c823d0172 0x5cc416443d80e6 0xf455e843d09f2) (w 0x2e4052860b0c0e 0x91c122801d012e 0x1b2c001803a82e7 0x3063b184190182)) (q (w 0x26cc09389291269 0x30407d80d301a2 0x1cc3b18419136a 0x218441a85fe8183) (w 0x30402686cb01a6 0x1064275801d0c0e 0x91c12281730ec6 0x106402082c0809b)))) (q (q (q (w 0x1041d281aa8183 0x1e4c20c8073136a 0xd40fe86cb0006 0x40c06081738172) (w 0xd40fe87930d96 0x914275804d0f1e 0x136123841900e6 0xf2a01dc4190075)) (q (w 0x1bcc25689f700ae 0x1ec0ed870b051a 0x1143a6818305ae 0x29411e803b0a36) (w 0x13ac04b80b50172 0xee20c8073136a 0x1064286807b10c1 0xe841258abc808b))) (q (q (w 0x181c2c086050112 0x15e00e812701fe 0x15c3d489e31365 0x26d403984190ec6) (w 0x1d8c02280eb01de 0x91c02689b50076 0xee00e8601048a 0x2a14023892902bd)) (q (w 0x78c11d81230382 0xd40fe848d03ca 0x11c4948aac808b 0x13601a81fd022a) (w 0x172402bc03b0f31 0x19642d484650456 0x7f409189270d62 0x136026865b006a)))))) (q (q (q (q (q (w 0x144c0e085f70951 0x1e4c0ca88d10183 0x1dcc042862f03fa 0x24a454140ff806a) (w 0x7f402680ff04c6 0x1d32026c045006a 0x72455640ff82a6 0x24a45418927099e)) (q (w 0x1cd401a81fd04c6 0x7f40b98aac8207 0x17dc49d4173806a 0xd40fe84d10a26) (w 0x5bc235857c8357 0x1e4c0b981ab124e 0x65420c803503fa 0x5bc232857c82e7))) (q (q (w 0x5cc2498773124e 0x10640818195031e 0x1e4c2468045009a 0xb8a022c03503fa) (w 0xb82026c26f04e2 0x216a081c2e30572 0x5ce0ee803503fa 0x249c08784cf1355)) (q (w 0x7f40b982631176 0x5ce28281dd006a 0x940b981110251 0x223c5414173882a) (w 0x297444784d0832b 0x3cc01a81fd1262 0xd40fe819502e6 0x23f4131417382e6)))) (q (q (q (w 0x271c4478aac832b 0x78c0f289270382 0x5ce01a81fd02e6 0x1f9c0b982db0ca9) (w 0x1952022c03b008a 0x5ce0228515138e 0x5ce0b989c70cb5 0x1160b983e50089)) (q (w 0x1c8c072877105c1 0x14c40d989310866 0xf0c45b841102e7 0x79404287110952) (w 0x1140fe877311b6 0x19cc24c858c8357 0xdfa0edc50b0c0e 0x76c30a867f0712))) (q (q (w 0x2d405c851b055a 0x98c117879b01ca 0x7940d58a850342 0x104424681fd0ee6) (w 0x19920d5c23f008a 0x223c0dc41db8172 0x12a41e18173010a 0x7940428711116e)) (q (w 0x6ac01a81fd0ee6 0x5ce02288db0822 0x6cc160843305a5 0x216c20881dd0362) (w 0x6f445d41ab83fa 0x6ae0fe81ab1262 0x7f4498888f09b5 0x6c40d082428363))))) (q (q (q (q (w 0x6ae0d581fd0f26 0x6ac0d8c23f0069 0x1cba0b9c04502e6 0x10b2094c1291562) (w 0x1140b981b1111e 0x22343284173938e 0xb6a0d5c25b081e 0x1f9c0b98655052a)) (q (w 0x78a0b9c0450076 0x5040d6817f01ca 0x3b451a82190f92 0x279c25881fd0826) (w 0xa5401a8931043a 0x1140b98601033a 0x8fc36c8470837b 0x7f40fc803513a2))) (q (q (w 0x104c0ce8a2903e6 0x7e602389a083e7 0x1d9420980410321 0x2742020c1b103e6) (w 0x28a40fc804101fe 0x6740f987650826 0x48c49484d08083 0x6f40f980410222)) (q (w 0x15a020c04502e6 0xd2c06d404588ae 0x5ce4c4865e81ff 0x1b9a0dec3af1299) (w 0x115a0f9c4f3107e 0x10643a6407f80fe 0x8ae26089be83f3 0x2122117c29508ad)))) (q (q (q (w 0x105c473423b83ea 0x90e20a8276847b 0x107207cc51701f1 0x14440164145828a) (w 0x91620784c8805b 0xd9a123c25d1025 0x46c006424b8982 0x46e24182f8801b)) (q (w 0x5620eac48903a9 0x104c128415984b6 0xbe120802e84a3 0x4f2120c40f0ab9) (w 0x15ec26d413d8a32 0x1ae00e806a84bb 0x95e127845704ad 0xe7a016c48d0059))) (q (q (w 0x103c125426f8a1e 0x21604287f48497 0x108a13bc1f70cd9 0x130436d40b38166) (w 0xade05682b6852b 0x1bda12ec1fd04b9 0x3342c642d38146 0x279c26081b085f3)) (q (w 0xd63ba803486cf 0xd40d883670355 0x1a4c011885c806b 0x17a0d5c3b1075e) (w 0x17e088803503fa 0xe4a0d8c2770e09 0x145402082c705d6 0x145434142eb81e6)))))))) (q (q (q (q (q (q (q (w 0xdfe2a7803486cf 0xd9a1c4c11104ed 0xa843a142eb85d6 0x56c28e891a86cf) (w 0x2e402082c7022a 0x4bc0d8803503fa 0x7f405c81e504be 0x1d44e041b1806a)) (q (w 0x2a140928123154a 0x6c4498899b0462 0x3cc05c81e303ca 0x7f42468041058e) (w 0x14541f28665006a 0x1474319407585d6 0x454023815b0fce 0x13ac273803503fa))) (q (q (w 0x1442e741b1830a 0x1a2c079854d00aa 0x1d428485150082 0x97e02a855080eb) (w 0x1542175c55f0081 0xbae27582eb01e6 0xf344528023142d 0x134423086d90672)) (q (w 0x7f402082c703ca 0x14043354339806a 0x139402080970172 0x52c1ef439f8692) (w 0x27041b2800b04fe 0x22e44a1839f1236 0x4d423484d5099e 0xce44938aa5024a)))) (q (q (q (w 0x1440fe8041058e 0xdfc02f89310d32 0x4d603a80f1006a 0x4d411881b104c5) (w 0x1d4175803503fa 0x1d61f280350712 0x13443a980c30671 0x30e01a81fd03ca)) (q (w 0x9dc1bf8047144d 0xd40fe871700be 0x1ef400e873e808f 0x2a94303868300bf) (w 0x1d41be80c305b6 0xd40fe899b13b6 0x11c0288041058e 0x19942438986808f))) (q (q (w 0x11440ee83470c0e 0x43c12688bb1562 0x1a14020840d022a 0x174c16d86830d16) (w 0x7f44938075008e 0x124c0af40c3806a 0xd40fe848d1176 0x235c2d74135808e)) (q (w 0x4d40888125049a 0xb6c01a81fd0186 0x74c03a80470ba6 0xb6c31d803503fa) (w 0x30e02380750ba6 0x7f455680650181 0xd43b980c3008e 0x23a032c0c31252))))) (q (q (q (q (w 0x25f438d408f8c76 0x66c04784730102 0x57c0e481e304c6 0x249c20b888d155a) (w 0x10416380c300ca 0x11c03a803503fa 0x10416383ce80cb 0x206023879b00ea)) (q (w 0x1d4040805f0c0d 0x183400e859a80bf 0x276c02f869f0d06 0x11c38f8041058e) (w 0x1e4405c899480bf 0xb1c3b580ed00be 0x2c01a81fd0082 0x1ad40f2405f80ca))) (q (q (w 0x10416380b903c6 0x194001803503fa 0x104457866480cb 0x121c45786828103) (w 0x20653c80410102 0x198c04080ed1571 0x11dc339406580ca 0x174a040c68b0c0e)) (q (w 0x19404082db1252 0x276c023807500be 0x29da023c041058e 0x11a02fc0db0b36) (w 0x3cc2ab404781e6 0x1adc12e406580aa 0x1d601a8931008e 0x142c16d408182c2)))) (q (q (q (w 0xc1c0ed81e2811f 0x1e6c41b836d035a 0x1a1c33980ed0b1a 0x96c34581fd0d6e) (w 0x3063038035008e 0x181c2a6801d09e1 0x61408e8041081a 0x30e0408047034a)) (q (w 0x23c275806502d1 0x2040c280c305b6 0x11c01a825b023a 0x19c2040c041081a) (w 0x1a7c03283930172 0xb1c03a81a51422 0x7f40f2804102c2 0x11c12d808f0102))) (q (q (w 0x2692032c0c1006a 0x10fc1f082b505fe 0xf0c1f88147028a 0x10416386c706fe) (w 0x22e4216841304b6 0xdf4023819d0d6e 0x1d601a81fd00ca 0x2e41b2892b1321)) (q (w 0x7240f183c3116e 0x1f8439887cb0322 0x272c02082c702fe 0x3cc3b28413091a) (w 0x67407687c101e2 0x7f412d806506fa 0x1d2020c047006a 0x10407281e30f96)))))) (q (q (q (q (q (w 0x11c0fe806506fa 0x5542334035806a 0x76422c404181b6 0x19620c887e808f) (w 0x1c9421d8a4d0869 0x155a03ac2bd07de 0x20629f854110fa 0xc62047c14702f9)) (q (w 0x1ba434f40c1825e 0x4be29285de8187 0x229203ac0750495 0x153209ac4dd02ba) (w 0x201c34540818102 0x196c0b98568828b 0x5761ba866082ab 0x1dec2c082290c29))) (q (q (w 0x5760ae865282bf 0x1a720b9c1990e01 0x10920cdc65f0812 0x6f41f341b187d2) (w 0x100c31141bd87ba 0xc4a0e9c6250393 0xa7435441d98f42 0x177c25d85f483b7)) (q (w 0xf401a821683bb 0x19d425e860a807b 0x48410483b883fb 0x1f9c0eb83d70746) (w 0x144116873b14ce 0x13b427784f3006a 0xf240c841d794c6 0x75c11c42298222)))) (q (q (q (w 0x118424781fd120e 0x298c01f84b10452 0x10841a4833083af 0x19cc0eb87e501ee) (w 0x118401f8371097a 0x113421041d794c6 0x8b6531846109c6 0x181a126c3a31041)) (q (w 0xfc1b881d7045a 0x1ccc191889483af 0xfc0fe890703ae 0x298c2588461091e) (w 0x2a841db803c83af 0xf341e882cf0046 0x13bc0fb873b0746 0xf5c1df803f09da))) (q (q (w 0xfe42181b714c6 0x6da116c70d03ad 0xa0c1b182070416 0x1f5c01f876e840f) (w 0x118424781d70506 0x147411683f50962 0x26c280403f94c6 0x1bac16e8a671542)) (q (w 0xf444383cd07a2 0xd24152829f06b6 0xf5c1038a65007e 0x147411687d707ea) (w 0x12c4230848f09da 0x75c141828114c6 0x82406e8238807f 0x135c2a48a63036e))))) (q (q (q (q (w 0x7a40f940dd8962 0x158a0f9c35b007a 0x8dc11881f304aa 0x13cc271836301ba) (w 0x8740eb828306e2 0x3da06ec03f03d2 0x210c0db823104aa 0x138c0f4854901ba)) (q (w 0x298c258846109e6 0x135c10e81d70506 0xaa43a9403f807e 0x75c01f842901bb) (w 0xb9c30c403f94c6 0xfc38f41d78c4a 0x7ce173860e807f 0x3da103c3ef05b1))) (q (q (w 0x8045328a67107a 0xd8426e821d0412 0x123c45283f31086 0xfc39e8a6308c2) (w 0xf1a105c71f0962 0xd8449b820b114e 0x1184247873d1086 0x1c7c45283f30962)) (q (w 0x8a2105c03f14c6 0x6dc0e1819101ba 0x137439e83ed0416 0xfc38f8135114a) (w 0x84c01fc4b114c6 0x646201868c81bb 0xb0a105c4090ad1 0x11844214213819a)))) (q (q (q (w 0x161c11186188453 0x15b40f5861c8447 0x4c60028130845b 0x9ea11bc4410721) (w 0x70c0db4239850a 0x13743a982290fbe 0x70e4308898836f 0x1ab422b85d10c45)) (q (w 0x9561aa849a8453 0x92a09ac135036d 0x103c26083ed11f6 0x4fe09f82aa836f) (w 0x18a2125c20310bd 0x188a12ec45701fe 0x9de01a861b090e 0x11213dc4af0c45))) (q (q (w 0xcaa022c035058e 0x74a14ec0cb016a 0x189c22d81b302e6 0x1e641938305060e) (w 0xf6c30e80f7053a 0xb1c01d82ad07b2 0x1c40c0862108ae 0x168c093889b082a)) (q (w 0x24a43644173806a 0x35407485630c3e 0x2d44168763051a 0x5cc01a861d0b46) (w 0x1f9c22b827a82e7 0x3dc01a82c70076 0x186c13b8173006a 0x3fc3414173806a))))))) (q (q (q (q (q (q (w 0x1a07fc6690d3a 0x1c409387eb0eee 0x4dc0ba40078832 0xc0028009000e) (w 0x106403881270302 0x1c0fb8176800f 0xca414540078006 0xd8406482a70956)) (q (w 0x2409481030eee 0x8400382030152 0x92c00d8029024a 0xd43b4401b882a) (w 0x11601f80448043 0x112054c00511f1 0x223439140458f22 0x104403782e10052))) (q (q (w 0x24dc06d86808207 0x115c00485bf0692 0x40c17b82e5006a 0xd3435e8534824b) (w 0xd422b82bf01b6 0x5cc08182fd05ca 0x1f9c01e8003000a 0x6c163803b000e)) (q (w 0x12bc2b84129824a 0x1a0a0bbc03d069a 0x118c3c88177095e 0xb1c01d83490956) (w 0x6ce01f803508ae 0xec3418487095d 0x6cc06d803f058e 0x1f9c3e2812903d2)))) (q (q (q (w 0xf4003801b0c6e 0xec08182e5024a 0xd422b8009058e 0x11405d80828037) (w 0x223c00d81610d76 0xac03c82e0808b 0x16fc05d82970f2e 0x1c40938181000e)) (q (w 0x1f9a003c01b0832 0xb1c01d8007008a 0x172401f87988037 0xd422b82c70076) (w 0x11620c889e8057 0x181a038c1890d71 0x271c38f40799486 0xacc0e283e28207))) (q (q (w 0x4444084125882a 0x4a61f5872a8223 0x6ce285841f0995 0x38a0e2c1cd0df1) (w 0x86a125c4850d6e 0x11c25542778282 0x9ee26187fc808f 0xc2423180470681)) (q (w 0x52a14bc28b008f 0xfbc122843b09d2 0x1044261827b0562 0x247c256424585ee) (w 0x2a2c341427b878a 0x92c22a81350d3e 0x8c24486590b12 0x85c24280e30df2))))) (q (q (q (q (w 0x162214ec1cd0916 0x1154173834910ea 0x1a0c27286590496 0x92e24481cd053a) (w 0x92c06183f31149 0x85c011829d126e 0x1be424280e30916 0x1224320868d039a)) (q (w 0x30e24280e3111e 0x292a125ca810d05 0x5d40f380c10376 0x14fc10686068183) (w 0x7401d84eb01d6 0xec456860682eb 0x6ee00e81750e8e 0x52409388ff0735))) (q (q (w 0x1fec44080ef0c0e 0xec16384eb00c2 0x302030c417003a 0x59c29f40c182d6) (w 0x1bbc01d84eb00c2 0x183c0ba87470d5a 0x14fa030c01d0376 0x184376416789fa)) (q (w 0x5d6217837c80c3 0xec27580f302cd 0x1860308375003a 0x59e05b878901cd) (w 0x18600e80610c0d 0x6ee07184fb0d35 0x14b2106c4090d35 0x1842036c06d00ce)))) (q (q (q (w 0xa7e1fc829d803a 0xa74071807f0ea1 0xaa603f8686854b 0x176414f840b0d35) (w 0xa7a155c2a914c6 0x100c34d429f88ae 0x298c14f82b58d42 0x60444087c6853f)) (q (w 0xafe066867a857b 0xab433d81db0425 0xaac039841905be 0x12407e42cf8b2a) (w 0x864161814d0062 0x58433d803181b2 0x76c15582bf058e 0x89c167807b0aa6))) (q (q (w 0x862024c6a90b2a 0x1240bf8141057e 0x151c155841900e6 0x1aa43088595044e) (w 0x197414e81ba8093 0x1262a382a90092 0x16ac31384c501da 0x23e087808e80f7)) (q (w 0x3662f4838b0529 0x87415584130d26 0x241c23784e081fb 0x1972087c2fb0f8a) (w 0x10c4087814d841a 0x64c3c086470d26 0x17d2087c2ab0332 0x15240e081e1061e)))))) (q (q (q (q (q (w 0x1a9c0b584c10456 0x1f6448387390e42 0x104c14e86470d26 0x1e040a6819d0c4e) (w 0x53615581990326 0x189c3bf810f07da 0x86410e80fd033a 0x3f603d86a90556)) (q (w 0x5ae53182a90bb6 0x1ec35480510555 0x5fe093802c80f7 0xf840ad84310f3d) (w 0x20b440583a703fe 0xab421c867a82b7 0xa9420082ab02b6 0x67446f86268377))) (q (q (w 0x6ec32e84050d42 0x6ee0c282a50556 0x1aa20e0c9dd0c4d 0x7fe15288070e42) (w 0x6140ff80ed0c4d 0x1ec0a081bb0b2a 0x8d4087814c83ff 0x64c3c082a507da)) (q (w 0x43e29b82ab0332 0x189a0a6c19d0c4e 0xafc2ca80ed1142 0x7fc0c2807f053a) (w 0x2742fa85750c22 0x5342ca420d815e 0x5b420281bb0d42 0x8343b180e70cba)))) (q (q (q (w 0x32c0c282a50556 0x3ea0a6c61103fe 0x189c0cf8185021e 0xa9420286a1033a) (w 0x6ec2ca410f8556 0x39c1fd80e90292 0x7fc065814d00da 0x7020b6c2ab0c22)) (q (w 0xafc2fa859501da 0x15d4087865d03f6 0x53403680e702da 0x61430881ff0196) (w 0x17d2036c07f0556 0x38c04b81fb0f6a 0x60408e8575053a 0x1b4152840100e6))) (q (q (w 0x32c03d40e38556 0xaac0fc86110282 0x3b4071862680f7 0x1b4155807b0ec6) (w 0xafc07e82b480f7 0x13bc308807b0b2a 0xaac15281f90282 0x199c1ce407b80da)) (q (w 0x1aa403d80bf00fe 0x197420286a11036 0x12205fc2a500f6 0x1a8405f80499036) (w 0x1ec152865d080a 0x5ac078829e80f7 0x1b430881f90282 0x2fe065807b0556))))) (q (q (q (q (w 0x1a8440d81db0739 0x2fc32e8a93080a 0x3a4152807f01de 0x3a4024407f80f6) (w 0xa9432e84050d42 0x5241fd404980f6 0xaac02481f90ec6 0x1a1c03f807b00da)) (q (w 0x1b61bc82128093 0xcca03dc88d0091 0x24dc14b407f8172 0x15dc12d8572817f) (w 0x15c2071c5110a2a 0x38c2bc40fd8416 0x130c02440e38a16 0x17cc28a85ec821f))) (q (q (w 0x38e071856e829b 0x5ae33c85150ce5 0x5b6382850b0b79 0x6ee341850b0d3d) (w 0x7062ab850b0a99 0x19fa071c0e308ad 0x142c2fc41db89b2 0x7fe22b80350bda)) (q (w 0x115c04d80f101c5 0x267c1a0420b83fe 0x181c2858614841b 0x8662718a148427) (w 0x8ae2cc850b0b19 0x181a11ac6d90091 0x163214ac60f0a2a 0x1c1214bc5930a2a)))) (q (q (q (w 0x1a6214eca470a2a 0x18ea14fc6830a2a 0xa2a152c6450a2a 0x96c4b8847f0722) (w 0xaae102829c8553 0x96c0ff81210375 0x142c33942b588ae 0x85c1c782bf8cfe)) (q (w 0xa2c3cd82ad0526 0x8bc02682df05c2 0x3b40b4805300aa 0x103c01a84eb09ce) (w 0x11b41f783b104b6 0xb0e22b84650092 0xb3e31d850b0c9d 0x54c4eb88230b99))) (q (q (w 0xa2c250831f04c6 0xfc4488843f086e 0x113c154816d0342 0x96c167840f126e) (w 0x19fa154c3b108ae 0x111c33942d9888e 0x12410982d90a16 0x7fc1e1828b08c6)) (q (w 0xec422e825b059e 0x115c01a82a9042e 0x115c0d0887085b3 0x8140b642db881e) (w 0x12b4102c4570412 0x115c12d82d905b6 0x5b415a82c285b3 0x6940d187290382))))))))) (q (q (q (q (q (q (q (q (w 0xb6c0bc82a7030a 0xc9424f836106ca 0x103c15482d90946 0xec422b825b059e) (w 0x13943d6821282f3 0x96c0ff812109d6 0x85c10581bb08ae 0x12422b825b006a)) (q (w 0x111409d41a388ca 0x6ea09dc4e509c6 0x7fc10981af03aa 0x5b4232804903ab) (w 0x242a105c45704b6 0x48427384e51372 0x7fc1df849f0376 0x5e4142845704b6))) (q (q (w 0xc00580e0854f 0x84c0d7813b0296 0xa9c21a84ad05ee 0x1240d1820b012e) (w 0x584102816d08ca 0x96c16781ff081e 0xa141d8845d08ae 0x98a09dc17907de)) (q (w 0x128415c84c30f3a 0x68416d84b908ea 0x115c12d840f022a 0xf1442c4115850a) (w 0x5e41f781150276 0x115c12d82cf081e 0x45410284a8822b 0x75209dc45704b6)))) (q (q (q (w 0x1220a5c45704b6 0x52e0a581798d6e 0x115c02a80f30381 0x70607984568347) (w 0x1ec422b84e30329 0x48427584e70346 0x65606681ff035e 0xbdc0e1804b0589)) (q (w 0x7040ca822f0562 0x3b411583850426 0xfbc35b8049057e 0x96c10281bb081e) (w 0x12e0a5809708ae 0xd8410b809b01c5 0xd40a5804b126e 0x115c12d82cf03fe))) (q (q (w 0x814255813b075a 0x12e08a845704b6 0xd8410b842b01c5 0x1240d784ab126e) (w 0xb3c01a84e502f6 0x6ec0908117022a 0xae412d821303fe 0x103c131815313ae)) (q (w 0x12c0d083f1087e 0x139c27284d308ae 0x6ec09082db077e 0x115c12d81ff0096) (w 0x139c27284d28277 0x84c0e780488297 0x4ec0f4814b02f6 0xb6c1df81bb0242))))) (q (q (q (q (w 0x96c0ff81150096 0x1c32025c457006a 0x137c251802f01da 0x130411887e504c6) (w 0x115c02583e5138e 0x115c10482aa805f 0x6bc51b8296822b 0x4ee14a821d0466)) (q (w 0x138c017811504c6 0x12c0a683e502d6 0x2292017c457006a 0xbc024414b8046) (w 0x12c1f289c70296 0x98c26a84aa805f 0xfd41f98115126e 0xf9422b802f075e))) (q (q (w 0xa72017c04b054a 0x5ee4b584ad0272 0xfd41f98115126e 0x12c15283e5075e) (w 0x4540bd83e4832b 0xf94271813a82f7 0x115c01a804b029a 0x137c3d281648277)) (q (w 0x1e4c0bd835b0276 0x130427584e7022a 0x12c0a6812107ca 0x6540c28457006a) (w 0x162c130844a8243 0x1b5415d800b0516 0x54426f8469069e 0x48408b82310fca)))) (q (q (q (w 0x6540a580491172 0x115c4e3829f005e 0x5ac1f284c1054a 0x111c0b5402f8096) (w 0x1f9422e84610092 0xa5401a8217029a 0x12c22b83e5005e 0x1242ea881e8243)) (q (w 0x38c09c809b0852 0x58407980f10352 0xbc01a8217029a 0x48408a845707ca) (w 0x8440a6402f8096 0xa5c066821d006a 0x45401782630466 0x115c1f282950242))) (q (q (w 0xa7a017c04b02d6 0x12439d8429049a 0x53427384e5005e 0x45422b83e5006a) (w 0x1dd2017c04b0242 0xbc025c23f1036 0xbc20b87e6805f 0x38e260850509d6)) (q (w 0xf9208ac1410429 0xbc3f38121833a 0x4e6071845709d6 0x1f0209dc0e307c9) (w 0x104c076817d11de 0x1f9c01a81390276 0x38c22b84eb005e 0x25c4227816c8273)))))) (q (q (q (q (q (w 0x12c09d80e308ae 0x12410c82128297 0x50410e81530296 0x52e07181ff0272) (w 0x52c3b281470409 0xbc3f384570276 0x4e402580e309d6 0x55c5038764828f)) (q (w 0xbc3f3845702a6 0x51c09c804b09d6 0x38c35b83e4828f 0x87450a82128297) (w 0x51c10281ff04c6 0xbc3f384e30826 0x12c071845709d6 0x52c02481390282))) (q (q (w 0xbc3f381210276 0xbe071845709d6 0x12d433e404b8f32 0x4c402440e38d56) (w 0x4c601783808243 0x25bc030c0610c29 0x97c32d4139803a 0x51e01787448277)) (q (w 0x6e202bc02f00ad 0x110423a414b8882 0x54e0178258829b 0x36a0abc02f04a5) (w 0xbc23340db805e 0x5ae25f804882cb 0xc5a0b6c4610091 0xbc1ce417b8882)))) (q (q (q (w 0x6860da8048832b 0x22e20d1c02f0e39 0xbc42641a98882 0x6e64528048836b) (w 0x1eca0ddc85d0091 0xbc27f41c1805e 0x73e44380488387 0x264a0eac02f0685)) (q (w 0x223c02441ff805e 0x82601789f8840b 0x24d2105c4411381 0xbc1c342138882) (w 0x8ae22087568433 0x122117c02f084d 0xbc1c142318a3a 0x8fe01786b28467))) (q (q (w 0x53a126c02f0d79 0x11042b3414f805e 0x96601789e084a7 0x2a4212dc4410f21) (w 0x110454e425f8882 0x98e22088f084c3 0x151a14ac9290091 0x11042e542978882)) (q (w 0xa7e22087bc853b 0x1aa02dc02f00b5 0x11040b8406b805e 0x7e220801e82e3) (w 0x20a152c441072d 0x110407040838882 0xa9e22088d481c3 0x13f204ac4410129))))) (q (q (q (q (w 0x8c02442a9805e 0xaae18880488047 0x10b215ac2d50091 0x20cc02442b98882) (w 0xafe01786ce8577 0x192a161c02f12f9 0xbc3b042c5805e 0x110453142cf8882)) (q (w 0xb6622086c685ab 0x25a202fc02f00bd 0xbc02042db8882 0xb763aa80488083) (w 0x5da0eec44103b9 0xbc07f4177805e 0xbae017831481ff 0x4a217dc02f0eb1))) (q (q (w 0xbc2ee4129805e 0x2a622080a885ff 0x12209ac1350091 0xbc4cb4047808e) (w 0x91612280488613 0x1d42015c4410055 0x56a017c02f0882 0x2fc024415b8882)) (q (w 0x2fe20780d88093 0xa2a06cc56b0c1d 0x6f415883030322 0xd7c106419193b6) (w 0x80c3a0807d015a 0x2b6057870880fb 0x39c068814301f5 0x7dc0088035015e)))) (q (q (q (w 0x48c07383a90406 0x2bc34080ad082e 0x12040908664815b 0x1cc0578683090e) (w 0x211c0e14123815a 0x2b403986070246 0x1e6c0b240ad807e 0x6f64ed804a8247)) (q (w 0x12a106c4850095 0x228c2cf4303949e 0xaa615485e6861f 0xc03381490cdd) (w 0x149c0254067882e 0xc56069875c8623 0x18600e80610c09 0x59218bc3090a79))) (q (q (w 0x15fc2f6834913a6 0x77404a81c28633 0xdec50d43238bbe 0x15e1638056864f) (w 0x71e13d83c3038d 0x70a13dc03f0095 0x102c02543298d9a 0xce61a480da8657)) (q (w 0x19f217cc2f90ce5 0x8a1a1c597019a 0x2c44d7434f938e 0xd8e148830286ab) (w 0x85a1b6c2e501b5 0x17942418095126e 0xbd402540958bde 0x25616a80950522))))))) (q (q (q (q (q (q (w 0xa460ba82d506c5 0x1b7c2f380eb062d 0xa442f685ef0692 0xcec38542f58632) (w 0xb944bc85e701ce 0x3ac29e80db0612 0xa440b085ed0692 0xa4618c82f512b6)) (q (w 0xc6414880e906c9 0x25604a828504fe 0x240a13fc2a30019 0xa4618383690592) (w 0x164a151c4050be5 0x1952164c60f10f2 0x1d6c2a642f588a6 0x57c401862a862f))) (q (q (w 0x7600e860a8633 0x46416e8a2d0f09 0x104c4598a288677 0x45c08985bd13aa) (w 0x195a1b1c60b0232 0x103421a8a29034e 0xeb408b81130802 0x741b187e7075e)) (q (w 0x11e43a58674834f 0x16f4340801d0d2a 0xd9608c81170226 0xd943c981e902ad) (w 0x16f44ea8225003a 0x43c08c81170226 0xeac5148185018e 0xd8c08b860b075e)))) (q (q (q (w 0x1a32063c40f034e 0x7402581578902 0x236c0d541a783fa 0xeac0d3816b039e) (w 0x254c06382890762 0x10040c840c7818e 0x44c14183ab0232 0x646063863d0512)) (q (w 0xeac0dd834f039d 0x5ac1d782890762 0x7b41a5813c8357 0x2a605d80a88377) (w 0x6aa041c0bb0105 0x13042828401034e 0x1d7c20181d48177 0x46408980c70d22))) (q (q (w 0x12a0d3c60b022e 0x740d3810f0322 0x21f4340419183fa 0x62405d85bd0c16) (w 0x44c4ea801d0fce 0x31c34881170232 0x14e40038a02803b 0xffc0d0814900b2)) (q (w 0x55c087833b05ba 0x45c1d5801d082e 0x2ec06383af050e 0x3b42c740078322) (w 0x2ec2de8675106e 0x6bc0898119022e 0x1c01a85ef021e 0x1224346401d8c16))))) (q (q (q (q (w 0xe3400380350bde 0x45c52f87ef0d22 0xd408980bb0232 0x224432b4059800e) (w 0xc0202cc01d00b2 0xa0c21a8a29034a 0x1641d783ad050e 0x164163840f000e)) (q (w 0x16400e88da800f 0x1e34080070cae 0xbaa00ec10300ad 0x27dc18e4057890e) (w 0x2ee3c6825680b3 0x31e18c815f0bf5 0x44e33c84030ced 0x8f208bc71f0095))) (q (q (w 0xf208cc9e7033a 0xb2433c41578172 0xec12b80f9137a 0xcd4315415f858e) (w 0x31c0af85830c3e 0x1f9c182850502d6 0x3ac17282c70076 0x2e40bd81fb006a)) (q (w 0x2e404381d9010e 0x14a20afc243082a 0x40c163803b00ae 0x7ec3f3815f0a66) (w 0x2d404382c70076 0x7a40f0405782ae 0x25c146832e82bf 0x1c6c0ab834d060a)))) (q (q (q (w 0x21a412680148323 0x1f9c02b84110322 0x57c163803b018a 0x2e40b982731362) (w 0xdb404380b50e1e 0x560ab871b069a 0xd342b8848702ed 0xb1c01d82e501b6)) (q (w 0xc8406f415f8206 0xb7c18986fd0072 0x8740af806910c2 0xec03b818704ae) (w 0xe62088035058e 0xb9417e831701b5 0xc4c14082ae80ef 0x2e4052808700ee))) (q (q (w 0x5402b841102ae 0xe40fd87e680ef 0x55c05282c70076 0x21c05c801500ae) (w 0x6fc17f401580ee 0xd40bd861d046a 0x21c00a85630822 0x55c05c80a5006a)) (q (w 0x104428d401580ae 0x54163872d00ae 0xe604380b9016a 0x21c00a82b30b5d) (w 0x2a9a00ac039016a 0x16201cc0070636 0x85c18280970842 0x2f403780270072)))))) (q (q (q (q (q (w 0xc3400a8873010e 0xc4c0878281063e 0xe6043841502f6 0x15e2cf84890a51) (w 0x102c3a589c70e4d 0x83c02b85290fce 0x2dc1598355018a 0x21c163803b0072)) (q (w 0x43c15d4039802a 0x5ec0858109021a 0x28c04382730566 0xe60038039014e) (w 0x9c18982810ef1 0xf9a013c087067a 0x16b4098872702d6 0x12241398101020a))) (q (q (w 0x14a420580150b3e 0x9c41687e7010e 0x1054163803b0072 0x9c034874e80b3) (w 0x1bc3a740778072 0x9c01c807700b2 0x15c195852880b3 0x2dc20a82e300d2)) (q (w 0x1f9c02c82d502f6 0xec01c8027105a 0x5600a8087058e 0xa2a013c2d50605) (w 0x1c3624039800e 0x166003835c80af 0x24da008c0070021 0x1c1b04069800e)))) (q (q (q (w 0x21e00386de80ef 0x1f1204bc007066d 0x1c12040a3800e 0x36003800c817b) (w 0x56206fc0070a0d 0x1c11c4109800e 0x1d600380748217 0x122060c0070181)) (q (w 0x1c05f4049800e 0x1e003827e817f 0x2fa086c23f0ce5 0x54c2538185043a) (w 0xb543ee415783da 0x21aa0acc26b04da 0x5620afc26b04d2 0x17f40bc863f0912))) (q (q (w 0x5de11a864c82b3 0x18fa0bdc8930c91 0x99c16541858912 0xfc0bd418784d2) (w 0x18fc20181c282f7 0x17f40bd81590c86 0x190c31f826d04ce 0x814316415982b2)) (q (w 0x57e0af864c82f7 0x2aa0acc18502b1 0x18e20c2c26b04ce 0x43c4f34187830e) (w 0x18d425e85fc8323 0x6442e2840b0ed2 0x178c01a8631090e 0x820c8c63f02b2))))) (q (q (q (q (w 0x5ac4f385c50816 0x8631f81590bc6 0x5ac09a893300d1 0x11ec32486af02da) (w 0x9ac13282690042 0x57c0c8863f0c6a 0x5da010c6390c6a 0x8431a84b5081e)) (q (w 0x190c0c3817a8043 0xd2403f40218042 0x3ac2a182e9036a 0xd1203fc1590bc6) (w 0x148c402802905b6 0x8406980d10426 0x34e0ac85e30172 0x120431f407f80fe))) (q (q (w 0x18b4081804b02bf 0xee010807f0076 0x1cc2e2840b0c7d 0x18b417482cc80ff) (w 0x3ac2a1803b00fe 0x99c06986ff00a6 0xee0ac85e304d2 0x3a42b2834d0155)) (q (w 0x18c4241826b04ce 0xee01086390076 0x1fe01084830309 0x1122055c2cb0c85) (w 0x34e010826b04da 0x2943a481ad007e 0xd2c1a686490aca 0x178c010848300fe)))) (q (q (q (w 0x206c055407f82b2 0x40c259862d0c9a 0x2ae010826904ce 0x6b4055815f01a5) (w 0xef2055c6390042 0x9b4133863f0902 0x2ac0f3811d0042 0x178c03f86310172)) (q (w 0xaf203fc63902b2 0x1922055c1df03ea 0x18e4055817f1432 0x100c32184010076) (w 0x102c2e281fb00e6 0x102431681590bc6 0x6644b9403b80fe 0x1714039803b017a))) (q (q (w 0x102420586430c5a 0x5642f182650806 0x259431f807f0802 0x9b403f84ef09ea) (w 0xc42010c02104d6 0x8fc30e403b8d5a 0x2dc058872680ff 0x2de08686068157)) (q (w 0x14ba069c9db04f5 0x344005800501d6 0x1be43b4400b815e 0x4360b086bb049e) (w 0x5d208ec16105f5 0xd409c415980a2 0x1bea09cc03502b2 0x4e609c86ad00a2)))))))) (q (q (q (q (q (q (q (w 0x1820acc1b70fb1 0x4e602580618272 0x19a2098c0610261 0xba418b415f8496) (w 0x17e030805f0082 0x9a03ac15900e9 0x584369402780c2 0x5ae205813882b3)) (q (w 0xb3a0b6c88b02c9 0x1840de417580c2 0x1a644ed81d482ef 0x1d8c05d417b8c1e) (w 0x65407780610eda 0x3c406c86250dca 0x2ee074809d0d0a 0x714242835f0569))) (q (q (w 0x1415b805a82ff 0x20dc35241858d0a 0x1a14372816c830f 0x68418382c882db) (w 0x614335816d0e92 0x1a14074809d0cf2 0x344372868482db 0x2a8c0e141858176)) (q (w 0x122c0ccc60f0323 0x84415a41a18d76 0x3c406c81650692 0x1a140c2860f0196) (w 0x17cc33580bb01a2 0x1c4c40541a582da 0x19e40d0819505ca 0x6942f985930c1e)))) (q (q (q (w 0x5b40c2868501a2 0x122c0de40bb8176 0x6f20c2c0611546 0x19ac0bf80611546) (w 0x2ec0b685f3030a 0x5b608787668177 0x15cc075876d0585 0x233c3b1417f8cd6)) (q (w 0x620c2c0d10cf2 0x8417982ef0a3e 0x102c10483730586 0x1a3c2a881850fce) (w 0x284c18384f50ae6 0x5b40bf82c70cd6 0x3ac03086790176 0xb2434240198d0a))) (q (q (w 0x19e40b6866b060e 0x1cc35d40198032 0x3ec4c0806882ff 0x34435d805b0682) (w 0x1a140bf80e70116 0x2c405d8013000a 0x39e4ed8019006a 0x34407587630f19)) (q (w 0x2c415f81530b26 0x17cc0f589db0032 0x18405d857301ce 0x9dc48240198c4a) (w 0x164c06684ef00e6 0x6407686bb0cf2 0x17cc0b68005035e 0x6630789db01ce))))) (q (q (q (q (w 0x12f400c8a9b0271 0x12a058c2050cf2 0x18433c84bd0032 0x2bc09040e78186) (w 0x2c407385f31536 0x39c161866a81cf 0x15cc07586850eda 0x6402580b10176)) (q (w 0x12e0308679097a 0x2bc31280d900d5 0x164c06684bd006a 0x642025c6790096) (w 0x6402585f30186 0x184253404b8c1e 0x2c60308168815f 0x205dc06102a5))) (q (q (w 0x18427b40018042 0x86010814e81cf 0x4f2090c06104dd 0x1842ce413d80c2) (w 0x54e030896c829f 0xba0b4c06105d5 0x1840dd402f80c2 0x5fe030820c82db)) (q (w 0x45a0abc06102ad 0x184069411780c2 0x186030811c81a7 0x50a08ec0350391) (w 0x105c0474143882e 0x1d62608074811f 0xaf20b6c47d02d9 0x29e409c41858826)))) (q (q (q (w 0xb040fb85d68323 0x5d60ba803c8343 0x4e20d2ca4f0271 0x49412241a7807e) (w 0x2c2092c2f707de 0x4e2058c22f0766 0x1bd409c41ab8dae 0x6de49e8768836b)) (q (w 0x320ddc0f50271 0x4de0c081e5026e 0x404c80e90ae5 0x183c06c821f020e) (w 0x612785b50d1e 0x26627783750521 0xca429484870921 0x16840ea85a10556))) (q (q (w 0x14a408085030802 0xdf4205802e81b3 0x2552083c5290902 0x40413880d9021e) (w 0x168206cc107020a 0x26d408041058652 0x12442f240d981b2 0x40406c862e820f)) (q (w 0x121c244810681b3 0x36420481390a52 0x36608086cd0a52 0x4e2080c6f10be5) (w 0x102424e410788f2 0x86a0aec15d0dae 0x15820c0c5450fa2 0x6f63098a6b03de)))))) (q (q (q (q (q (w 0x11a083c1070d11 0x1214017404786ae 0x70e5178138837f 0xd1a0bfc4b502fd) (w 0x4e20e2c34505b6 0x5419f41c98186 0x67e0cf837c802b 0x6e20e7c0f70271)) (q (w 0x25c1a341b987e6 0xa3408d4097868a 0x46e172839505c2 0x203c4cc83990255) (w 0x10240af41d9806a 0x64e0c9837c83bf 0x4e20f0c2530271 0xed407341e581ba))) (q (q (w 0x181c14d860481cf 0x7d60f588d883df 0x19da0fec79b0661 0x23a04cc4090132) (w 0x125a0c7c035031e 0x6cc0a9420d8fd2 0x69a0a9c375044a 0x180c1dd41b384b6)) (q (w 0x3641f3420f8c0a 0x4e206cc01304e2 0x100c2f8421b8d7e 0x83c303421f8be6) (w 0x7f61a481fc841f 0x16c20f8c1f111b1 0x63405d42358c06 0x8e614b81388177)))) (q (q (q (w 0x179a11ec29506f9 0x248c34542418546 0x91620780748487 0x5c60d4805102e1) (w 0xb210dc25f0435 0x1304433424b8152 0x93e054805a849b 0x1b5c11285bb0335)) (q (w 0x840ca425781ea 0x126c1a983510836 0x8d4125812f06ea 0xdf422f860904be) (w 0x86302860d0816 0xdf2097c2790271 0x1be409c42358826 0x1c5415082468497))) (q (q (w 0x1141be424787da 0x9964f3837c808b 0x99e2b584030ef9 0xe2134c4090b0d) (w 0x1fa135c0590ffe 0x18aa03fc5fb0b4a 0x5fc2ef426d930e 0x18020bfc6050c2a)) (q (w 0x7dc29d41f383e6 0x6e4034813484df 0x50c0cb800c826b 0x50e01f81a4801b) (w 0x2fa0cbc2370071 0x244178885702a2 0x2fe1ad82368123 0x320a8c2010539))))) (q (q (q (q (w 0x110c41b400d882e 0x101434241b98382 0x35c2c641c18caa 0x61c2c942018d16) (w 0x40630781010cf2 0x652017ca2f005d 0x39c2dc41878da2 0x16400a826a81cf)) (q (w 0x4e200ac0390526 0x3c06c4059843e 0x30c0dd40d98012 0x6ee2e1869e832b) (w 0x19dc30688370b21 0x9c6527820484d7 0x61a00fc01f02cd 0x20dc2b641678b8e))) (q (q (w 0x61e2ac834d14ee 0x4040df840302cd 0x3b40798035138e 0x271c41b868a8203) (w 0x181c2c681af0ce6 0x6fa080c0ed0202 0x1832080c10113b6 0x59e2b086131242)) (q (w 0x6fe20a810100f5 0x19f4532836f0a95 0x3c40b3823f0272 0xc220b3c0c301e6) (w 0x59c32d85510d86 0x69c0df80f101e6 0x59e06181bf13b6 0x1a0c34480790241)))) (q (q (q (w 0x4860d380798d0a 0x30c09082050381 0x5f2080c10102ce 0x206c0804121822a) (w 0x59c061811682cf 0x67408a81f8822f 0x6bc205822706fa 0x29ac3608a6f138a)) (q (w 0x13bc07680f10202 0x184c22f81bc822b 0x454091417d8c2a 0x4560768167022e) (w 0x66c19382690b21 0x3c40be81150dae 0x45c0b380c301da 0x72208ac10102f2))) (q (q (w 0x1cc0c2417d807e 0x102c0dfc37d037b 0x3c455e860d03b2 0x1a7a134c34901da) (w 0xdf4205827384d6 0x3b407881d9037a 0x6f40c3803c837b 0x4041a48269035e)) (q (w 0x4540b380ed01e2 0x76c2bc4187822e 0x3b40c38122837b 0xc1434b412382ce) (w 0x9ac07281cb0812 0x156c1be81af030a 0x45c49e86d701ea 0xd415c801f0256))))))) (q (q (q (q (q (w 0x59c07680f10202 0xbd200fc123022a 0xbd2020c04100be 0x874090405f83be) (w 0x63c06f87650f82 0x3d41be81af033a 0x7c01e8041127a 0x40420780350246)) (q (w 0x30c07680f301e2 0x5e408a803f02ce 0x6740fc401f8202 0x181c17c82108083) (w 0x1a2c113840f00f6 0x3b42c686071036 0x72200fc101003e 0x5241be40df93b6))) (q (q (w 0x406093837c81cb 0xdf208ac19d06f9 0x58435d41178306 0x48e0b7837c8243) (w 0xdf2039c07306f9 0x1e1c1be41278832 0x5260b0820a8257 0x8aa043c08706f9)) (q (w 0x26d41be416782c2 0x60e3f5837c82df 0xdf20c2c76306f9 0x1b2c1be41878e6a) (w 0x676385837c831f 0xdf2019c03306f9 0x226c1be41cb85ae 0x76e274837c83b3)))) (q (q (q (w 0xdf20efc88306f9 0x584048405180a2 0xde01b837c8123 0x25220fcc83b06f9) (w 0x2f41be420b82c2 0x2ce0b080b2817b 0xdf2113c25106f9 0xb4c1be406580ca)) (q (w 0x7ee0fd837c8457 0xdf2060c0c106f9 0x56c1be42518cde 0x1e003837c82b7) (w 0xdf208cc11906f9 0x2b41be406780ce 0x316062837c815b 0xdf2134c31506f9))) (q (q (w 0x584005408f811e 0x4de09b837c8017 0xdf20b0c24f06f9 0x5441be400d801a) (w 0x106020837c82a3 0xdf2054c0a906f9 0x9d406c41818302 0x1a24100867281b3)) (q (w 0x8fc02a80b08403 0x17cc29585e70316 0xc344e385f1127a 0x62e01a84c100a2) (w 0x62c2fc82710465 0x17b4079853d0bd6 0x62e00f80350bbe 0xb8c1ea899d086d))))) (q (w 0x10413281150232 0x87c2058719037e 0x3c407680350be2 0x7c0c58415058e) (w 0x17b42f583770552 0x3cc29e80ed0afe 0x86a00fc035003e 0x3585aa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,39879111664373728429390281215785910278),(3,8781699616766514282542),(5,927842139089559599),(6,824257697587249198),(8,98967590600851),(10,7933054828629255012505),(12,131951261253743),(13,136903090692231),(14,13892501614),(15,193),(16,41210956405453630631589725648634781754),(17,121510464962674),(19,12214755438),(21,9187410894443254759527),(22,100614307520609),(23,1080977168186368047),(24,20272593142732166432758782630815809553),(25,62871780364720491245666350),(26,136355548913722),(27,7084252370518934732846),(28,116561924391106),(29,927847084542836800),(30,1753174),(31,2039931),(34,932345739991900206),(35,1126036810470432882),(36,75567051172849114269892722),(37,16107331696),(38,130855776837774),(40,2072622),(43,1085484072456216710),(44,1080963974315294774),(45,1117024661265236065),(46,968374534997680271),(47,963883580156403801),(48,131949583581231),(50,932341891298582574),(51,12214951982),(52,1121515618656944322),(53,55313890820066290302410778),(54,4612235507614672707613),(56,4169432588351288385583),(57,13892706350),(58,1139543212849643726),(59,1121515617918664857),(60,16644964448),(61,1949810),(62,136903627563161),(63,136352327647296),(64,1135012668877701136),(65,968387731620159603),(66,118761685672083),(67,118211392626734),(70,116010826260627),(71,100067370704942),(72,139104396001327),(74,119309226369078),(75,8781618566818373484686),(76,37783175114047005764804687),(80,118211795427475),(81,1085484072456282306),(84,968374534259236910),(85,1135025313731919996),(86,1121496922394984494),(87,66524816048183),(88,294663885563072229661584252942),(89,968387181864443951),(91,7919747168),(93,62126769504273),(94,8892204440823035707438),(95,9298280541962410467443),(96,480376050129892516048235741230),(97,974903),(98,932325396476641326),(99,138551351279677),(105,136905305473142),(107,4612231017210325721117),(108,16779165891),(109,6510280784),(110,1007736),(111,131955220758583),(112,7933027775691516592243),(113,138555109105784),(114,11476754478),(115,36574101684450989827350553),(122,13825335354),(123,12885909568),(124,62126769537071),(126,113259899117592),(127,136353803976784),(128,100616522227758),(129,1695867),(130,657601420891963502),(131,1116959785515597920),(132,9335174030109091315790),(133,9187564033879190380738),(134,9150666024534252462127),(135,2056306),(136,1080969475833340048),(137,16107036762),(139,1071950180943773742),(141,4827726035766471492689839927205910),(142,100612898152512),(144,16107036719),(145,97317987409966),(146,1126032411886985330),(147,16040714286),(148,302093943761135739556973781039),(149,9261351020069498757166),(150,824243403734728790),(151,1117024657171480694),(152,68727396483163),(153,109962371203209),(154,9335174018564957421682),(155,589314773697690957077604843566),(156,8188248174),(157,8855364976076176875535),(158,36876591438807675395645496),(159,128102769434758),(161,136901412413550),(162,1134959887018057776),(163,64878904459323),(164,6752183951195143823407),(165,98968060182643),(166,1135041810500321395),(167,563017031550378087),(168,1121496923871535150),(169,309521886228307428464027770939),(170,74962256181087480773615663),(171,1139543204996587575),(172,824256598411100207),(173,71938724128941394566733870),(174,1135020363244904541),(175,117657945555033),(176,74962256221636922333470766),(178,6510313560),(179,6752183951195747803183),(180,67078129066031),(181,67078128984111),(182,36876702119272117585846327),(183,13893132334),(184,139104865886323),(185,7896138809285666750528),(186,117655932395630),(187,131955220758646),(188,1974386),(189,131955220701296),(190,16711008311),(191,1135007169373913146),(192,39547413278858907746107062361126191130),(193,1071951830211215406),(194,113809789468718),(195,16778911790),(199,932346290217500718),(200,1080981566501290094),(201,132503030833198),(202,113257885417527),(203,623997044324406206824724316275),(204,131949315096686),(205,136353267253359),(206,114363102445614),(207,132503030603822),(208,9187523502031762809013),(209,35738154917936),(210,100063746351214),(211,16711073902),(212,1859699),(213,1135020364117524598),(216,8744265651027836411951),(217,136903559897198),(218,136353804140654),(219,927847084542836783),(220,4612222010011070980125),(221,9297667975989110202385),(222,76167935004429627932991543),(224,131955220668512),(225,1080977168454828079),(226,968382781603332211),(227,5050916750347257686224881667457176),(228,8188182583),(229,70427825131354287999336494),(231,105561036013632),(232,517946396499173398),(233,131954281144384),(234,63229301415995),(235,8855365002463449587776),(236,932338592495231022),(237,8707800065326412341294),(238,100063813460022),(239,1135039061385371694),(240,1117010363520278638),(242,8054030446),(247,517962341498175510),(248,563016478237351961),(249,1080977166776803386),(250,562985691509088281),(252,2048046),(253,113811735633966),(254,1135026413578756161),(255,53332488708176),(256,9298275991626827169851),(258,1695858),(259,1121528812326723753),(260,53332488708184),(261,7084346955458032042031),(262,7600612564352004530264),(263,138555109851194),(264,517946946456313882),(265,824250001341431923),(266,549472143847866410),(267,14362787926),(268,35738087718941),(273,7600923335263932358715),(275,9187564044324550647854),(276,864758206047117376),(277,84672664100910),(278,864774697379110967),(279,508963937866612783),(280,1139547610761625714),(282,16175194158),(283,9298280541962477576307),(284,138546384887918),(285,100617461899411),(286,933934),(288,1080977172481302582),(289,9297704001485446537271),(290,139104396001486),(291,9335169526511745761479),(292,14362992779),(293,136351656657006),(294,1139541562776740045),(296,8781469927685946916910),(297,136353804116083),(298,4464643554371925639193),(299,76171477148586950550847553),(300,35738154827823),(301,14362271859),(302,9150449805020545810496),(303,16643973235),(304,113257684557902),(305,9298275991626827169852),(306,16779190318),(307,72542633429224624077905979),(308,86321730248750),(309,85770296410162),(310,76169410716932828293496891),(311,1121514516997644435),(313,138548934918194),(331,16912441459),(332,7969961827025531887770),(335,8255332448),(338,950360137830416499),(339,1117010363587387481),(341,137452041191538),(346,118761685409906),(351,35738087784477),(353,53332153073689),(354,66526963794007),(360,495439944778039310),(362,1007731),(364,9298280537012527595635),(374,621521163913794005111881080892),(390,2048241),(391,968354193495605302),(401,1116992770864431158),(409,65289927052778483911098447),(412,14563418192),(417,1116978477548396571),(428,1080992018103337110),(435,131957033328807),(437,1116998272919207993),(468,101167351947411),(491,1007718),(507,136353267245134),(510,616566986126356214876518875309),(584,13087727702),(587,113257952993358),(611,138554572234864),(614,9150512881256066572303),(653,8781614063219014484102),(656,74960115993963020622987318),(659,113262583472192),(660,80273610948710),(674,544971292731129894),(677,9664684048),(685,13825335386),(693,8855301932278463569979),(706,9187564044322738634842),(723,972895731307700371),(729,1080969473349263407),(731,4464621029226963206169),(849,136355548946544),(864,136349643227225),(872,1080943082252017745),(875,138552290541679),(878,475423986818706656885985697856),(881,62126769504303),(890,16644751479),(892,16644489335),(895,118209782169742),(897,1130536013192077488),(899,118211527385238),(911,2064507),(923,119304595710031),(924,1121528814205788361),(932,1121496924475826326),(948,864758206584176687),(950,131955220938833),(956,117661167575174),(958,85768752603197),(965,16107036768),(973,16912711773),(981,968389382431228038),(989,1116976274834137143),(991,131949650665584),(996,549472143847866394),(1012,62128917250127),(1017,1080943079768596527),(1027,68723839295536),(1035,1116998273120706712),(1051,562999985160208413),(1059,13825335392),(1079,101712409403439),(1081,14362787959),(1084,436899197137412125),(1086,563003284097818672),(1105,968374534997622918),(1108,118211392749703),(1114,1121530462130856089),(1123,36876480686282890522845210),(1125,136347697217651),(1132,68723839295544),(1134,563003285842886721),(1169,563016478237351991),(1182,13825335343),(1192,118761685950611),(1195,1121515068766748853),(1200,113261912383542),(1236,684599924280991799),(1251,2072783),(1252,74961333870937287085457558),(1259,130857723052202),(1261,16107815023),(1266,118211594363033),(1275,136353804386393),(1285,101713214709819),(1286,10470252679),(1287,1080944184179867759),(1303,131955220668463),(1306,927827290380263451),(1319,12214788211),(1330,10201554968),(1331,12214820918),(1336,9298275991627162722397),(1343,138552827412599),(1349,563012082338586703),(1360,13825433678),(1374,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x744067811f0001 0x2bc11081810a8a 0x100c00c8a0f002e 0x48403981af03da) (w 0x842000c0c30272 0x61407480cb04ce 0x4f410b86c1014e 0x19c000869902da)) (q (w 0x4e4090878b0226 0x30c0e6801f006a 0x60f682d5082a 0x5e00f81470bf5) (w 0x18200cc01f039d 0x30c0f240358186 0x276c06180188083 0x2ec077854a8033))) (q (q (w 0x4e41eb85b714ca 0x640f689db0186 0x276c06180b7138e 0x276c0618199138e) (w 0x276c0204019938e 0x99400cc019138e 0x3dc3b440418982 0x7c311840b0186)) (q (w 0x55c00c40a78082 0x3740b540a7814e 0x10406180a70d3a 0x18940e9826c8083) (w 0x29e061801f0bf6 0x61a000c0410002 0x600080af821e 0x401a86e3098d)))) (q (q (q (w 0x602080a703da 0x104000871f01bd 0x4071812e8003 0x722000c0410186) (w 0x17ec020862b096e 0xdac12a40a7803e 0x35c2c180e90ac6 0x187405781cd08be)) (q (w 0x188c06180a70816 0x17ec020862b0c3e 0x18ac25b803b003e 0x104061801f0bf6) (w 0x61406581808077 0x18540d780730156 0x7b415f8598814f 0xb0c08d82c4816f))) (q (q (w 0x2dc07485790136 0x1cc0e680a7042e 0x7f415a40a78c2a 0x21c0c280c501a2) (w 0x39c2bc40ab8156 0x2ac10b80b701d2 0x10430a869f014e 0x19c01d8001081e)) (q (w 0x82053c1c9039a 0x72400080af003e 0xec0538923014e 0x30c0b5869e8003) (w 0x248c0b5860c8043 0x10406180010042 0x6020871f0076 0x10400080c30355))))) (q (q (q (q (w 0xec00081951246 0x181a000c0410e3e 0x10401d80010486 0x8646c86aa8003) (w 0x155433e83430061 0x3a42cb8a7101de 0x1a7434481390812 0x843dd86ab044a)) (q (w 0x10430980e30186 0x5ac00f80010c52 0x10400080e30d3a 0x1b42cb40018186) (w 0x5f400040218cfa 0x8e01181348063 0xfc00c814f0c29 0x183c061860d0002))) (q (q (w 0x100c0a9869e8077 0x3a406a822a8083 0x283c46c81eb0ae6 0x44c02086a50096) (w 0x19c018878b03a6 0xfc0e6801f0076 0xfc01a80190002 0x93408440198002)) (q (w 0x130406c82c7081e 0x540e34035881e 0x11c03480490146 0x10ea00ac2ab003e) (w 0xfbc17b82b103b6 0x11b42c2403b881e 0x15b403b84ab095a 0x64c047404184fa)))) (q (q (q (w 0x1dc0208196808f 0x67417281fe8083 0x312024ca0d0ef2 0x1240c2822b013a) (w 0x26c0f7404981d2 0x73410b8561157a 0x21e42cc406d8c0e 0x19fc18381bd01d2)) (q (w 0x3a436e408f8d16 0x3a44d4409b8b06 0x27630f858d11b2 0x1a406289510071) (w 0x21e0b78087017e 0x122047c08f0c29 0x1b41ba8077046e 0x23c0b786070c0a))) (q (q (w 0x1260e68087042e 0x7a40f580410459 0x1060b7861d11b2 0x6141288025022d) (w 0x84410a80cb0282 0x1cc0e6809b044a 0x20dc04e81af106e 0x23c02481af0082)) (q (w 0xec0238087042e 0xfc0e6801f00ce 0x640d48035081e 0x58c43e40258002) (w 0x1a7c0d78225042a 0x102c30686230d06 0x7c0d48035004a 0xc40008019007e)))))) (q (q (q (q (q (w 0x3d40bf4025840a 0x640d48245039a 0x3a42c34031804a 0x7d42b44035906e) (w 0x15c201ac1af006a 0x102413580e903ea 0x149c2ad86d7006a 0x91401881af0272)) (q (w 0x401f80c3003e 0x600c81a9004a 0x4087830d0031 0x3940ad80648003) (w 0x6c411840198086 0xff2012c0f9043a 0x162018c2350326 0x44409b40358002))) (q (q (w 0x31408080450306 0x49c00f80eb01a2 0x98a020c18500e6 0x1040638a0d00b6) (w 0x77c01a81fb030a 0x97c00f8051052e 0x11406081d88087 0x11600180050202)) (q (w 0x8f2020c2690081 0x293c01a40438086 0x3ea01ac043007e 0x63c10181f7001a) (w 0x7ec028804103be 0x10c00f8073006a 0x894290400d847a 0x400f85e10bbe)))) (q (q (q (w 0x89c003403586ea 0x49c1ba803505da 0x89404a8073001a 0x400f85e10bbe) (w 0x17e42f580470bda 0x40fc8051040a 0x255c01c4007801a 0xe201ac0bf00d2)) (q (w 0x10605f80690b4e 0x12a425683250071 0xf6c1e981cb0e72 0x2f40fb80350a36) (w 0x14400d8127009a 0x32201ac2650076 0xb640a6813f0126 0x1dc45a823b013e))) (q (q (w 0x5c4006403b8406 0x67c17e80328087 0x4cc40b80fb009e 0x22405080d103ce) (w 0xe40c2818f018a 0x49c0fd80970526 0x62019c16f00e6 0x20c0194019824e)) (q (w 0xce0fd81850032 0x80401680210d55 0x31428d80d1055a 0x61400c8073024e) (w 0x40c021820f03f6 0x7ec0b78045000e 0x27944e44021800e 0x63c149808b050a))))) (q (q (q (q (w 0x20c04b830f0066 0x49c000801f0042 0x61400c8073001a 0xd200cc00703f6) (w 0x34039801902a2 0x1da2003c205000e 0x7c00086f914ce 0x522006c0070242)) (q (w 0x2e437f81590112 0x1a0c23d80608033 0x1c081805b0d12 0x22a40da4021801a) (w 0x1c0908021016a 0x92a006c00d0206 0x1c00085f10816 0x840008a668043))) (q (q (w 0x104412f807a8043 0x1a7401686828067 0x1c019801d0816 0x22a2016c021001a) (w 0xb9407f4033816a 0x1c00e840b0066 0x1a7a01ac02d0042 0xb84123867711ba)) (q (w 0x1a74341834b006a 0x1044003801d0816 0xcc0b9803d00de 0xb401080050006) (w 0x8401986f5001a 0x360a18003805a 0x1c00085f3080e 0x1c090801c8043)))) (q (q (q (w 0xb60ea8622803b 0x752019c0c701f1 0x102c01540358816 0x21436883388057) (w 0x640a4815900c6 0x120412d86830172 0x8400d8007003a 0x5aa00ec2050006)) (q (w 0x32010c5f110e6 0x1c00085f10816 0x43c0928014801b 0xfc0038021001a) (w 0x7400080030822 0x10ec10589d6801b 0xac41f782f7040e 0x640a480630082))) (q (q (w 0x7c19680b90922 0x1ec4e3801b000e 0x1a7a00ac0030822 0x540ba40198056) (w 0x74006841100f6 0xea010c003007e 0xdd4104815f01de 0x190429486770216)) (q (w 0x92400c80210816 0x544e3801b000e 0x74208800d00f6 0xd434140038006) (w 0x1c03d80030c0e 0x8c001c01d0822 0xb2003c01f0c2e 0x17ec31285e1023a))))))) (q (q (q (q (q (q (w 0xc8a006c001003e 0x5600180010482 0x6600a816103c1 0xc00c82a70419) (w 0xc4ed801502c2 0x40405a82128033 0x1efc0bb4005800a 0x540b082530032)) (q (w 0x3ac2bf40158006 0x4c40c681b90a7a 0x1442fc85eb10fa 0x17cc12080010bbe) (w 0x6600680030002 0x14434f8a0b0959 0x984240860d0e6e 0x340018359034e))) (q (q (w 0x6405c801502a2 0x180443e8660801b 0xc4ed800c8033 0xf424180d2801b) (w 0x3600a8003001a 0xc05480b901c1 0x34001817a802b 0x540568106801b)) (q (w 0x5d414f80010bda 0xc00681c1053e 0x7745278168801b 0x400685f30002) (w 0x3451780168037 0x5a400640178006 0x1fa424a822e803b 0x12ec24b81f30dc6)))) (q (q (q (w 0x5c0c4801d1196 0x5e12f8003001a 0xfc00181c30019 0x7c311401d802e) (w 0x78a00ec01d0902 0xd9c0d0814b10de 0x8605c8213038a 0x7c30082230345)) (q (w 0x21bc1d4402b8006 0xb439b8332805b 0x84005802b05ce 0x62405c8003145e) (w 0xae00f80328043 0x3400b80210039 0xbc00640178036 0x5c01e84830006))) (q (q (w 0x76065806a802f 0x17407586ff0ad6 0x2e402586250fe6 0x1db409d82d08043) (w 0x962016c65b145e 0x8401680eb0ad6 0x3405c81c5051a 0x12c307801f0c4a)) (q (w 0x6c00b87bf0006 0xc51781748037 0x5c006801b0f7e 0x153402a82d0802f) (w 0x6e32a8a2f0eda 0x6a010c2190b19 0x2c07581c5051a 0xc30380b90042))))) (q (q (q (q (w 0x187c0c480010bda 0x3400b8685003e 0x28bc00b829f02ea 0x8f4005c003001a) (w 0x5e00180d2801b 0x43443e80250bf1 0x177c2f3818914ce 0xc000801f0bc2)) (q (w 0x28bc00f807e8037 0x18400640218006 0xb9c1e08070805b 0xc55083d701ba) (w 0x1bfc0758a0c805f 0x1a740588053099a 0xb41fb82e70252 0x16c0108189005e))) (q (q (w 0x34005801b145e 0x2a2c31540218006 0x7c30c861d000e 0x1e010800b0006) (w 0x62016c0170041 0x6ec33b40198006 0xb400c80550162 0xac075876d0102)) (q (w 0x8400381890046 0x7c196801b0922 0xc0068a2f0016 0x7c0eb825c800f) (w 0x1db403840198006 0x55432c83c101de 0x3bc266401b8cbe 0xb4406d834b13ee)))) (q (q (q (w 0xb9c07f82e7051e 0x3451780190036 0x66003803d0006 0x34517801f0451) (w 0xfc003803d0006 0x121c0b4401b8032 0x8601f80030cb2 0x121c53f88070c19)) (q (w 0x624010802500c2 0xf400c803f0036 0x1e006800b000e 0x3451786a30331) (w 0x21f200cc0070006 0x183c00f86250b66 0x1aa00dc00d000e 0x6c0758593019a))) (q (q (w 0x89405c803f0cf2 0x17cc00c80230d4a 0xc00586450002 0x7c00386250c1e) (w 0x3451780070322 0x1e00c803f0006 0x8c0a2401980f2 0x2c001863b0c0e)) (q (w 0x187c342800d0312 0x2e00c801f000e 0xf2006c0170031 0x1a0c00684870016) (w 0xa41094007800e 0x2e405981c501c2 0x2582005c25b0006 0x6da006c0030002)))))) (q (q (q (q (w 0x149a00bc01f0006 0xc03a401984ae 0x8e200dc007046a 0x3a43cd801904be) (w 0x3f200cc003003e 0x3d40cd86d703e2 0x4e4001801f0a4e 0x6c00c829704be)) (q (w 0xa5c3b440198352 0x6a4003801f0122 0x64001893d04be 0xd1425287028033) (w 0xc402b87070602 0xa94008812d0246 0x9bc068808d0616 0x2e400a82690f56))) (q (q (w 0x5441328003065a 0x640038027000a 0x6401f817501d6 0x44252812a8037) (w 0x3440208299011a 0x5405f87ab04de 0x1440a882650172 0x6c00680050006)) (q (w 0x592008c019000e 0x574074801100be 0xc00d884700a2 0x179c20680268023) (w 0x6e00880010006 0x6c49e800b0271 0x6401f80030022 0xfc00681a48017)))) (q (q (q (w 0x88c51a87c8801b 0xfc001801f0c02 0x3403e81b28023 0x144139401b8032) (w 0x6b4008801b0812 0x2c00680a50e92 0x22c01b40118032 0x7c05c80150f56)) (q (w 0x194a002c0050006 0x1443cd8a35118e 0xf401f80030c02 0x1a7a00ac00d000a) (w 0x17c20480510132 0xf400a825b034e 0x2c0068003000a 0x5d200ac0110032))) (q (q (w 0xfc0018005108e 0x4400c800b001a 0x24f40134005802a 0x12006c003000a) (w 0x4600c803f002e 0x1df40b3801d0dfd 0x2e405986230c1a 0x7c008825b0902)) (q (w 0x14005803f0006 0x1a002c00d0032 0x412002c00502f2 0x18bc32084870812) (w 0x4c451803d0006 0x142f28009001e 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h93 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2400178 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1429,Z2806,(R Z4053 u93 93)⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),(R u63 Z3029 63),(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2059 u112 112),(R (R u63 Z3247 63) u191 191),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1180 u95 95),(R (R Z2376 u109 109) u112 112),(R Z3945 u93 93),(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z126 65),Z1502,Z2869,Z4072⟩,⟨Z542,(R u98 Z1828 98),Z3112,Z4162⟩,⟨Z935,(R u98 Z2152 98),Z3525,Z935⟩,⟨Z1223,(R (R Z2461 u16 16) u176 176),(R Z3986 u93 93),Z1223⟩⟩,⟨⟨(R u65 Z237 65),(R Z1551 u93 93),Z2912,(R Z4092 u115 115)⟩,⟨(R u80 Z597 80),(R u98 Z1943 98),(R u127 (R u117 Z3152 117) 127),(R u80 Z597 80)⟩,⟨Z1023,(R (R Z2219 u111 111) u123 123),Z3903,Z1023⟩,⟨(R u82 Z1323 82),Z2652,(R Z4018 u93 93),(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z334 79),(R u80 Z1649 80),Z2992,Z4113⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z2009 u111 111),(R Z3229 u128 128),(R u80 (R u79 Z751 79) 80)⟩,⟨Z1129,Z2265,(R Z3924 u93 93),Z1129⟩,⟨(R (R Z1389 u95 95) u123 123),(R u117 Z2749 117),Z4035,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1438,(R u63 Z2823 63),(R Z4057 u93 93)⟩,⟨(R u65 Z449 65),(R u98 Z1742 98),(R u63 Z3036 63),(R Z4139 u112 112)⟩,⟨(R u82 Z901 82),Z2093,(R u63 Z3266 63),(R u82 Z901 82)⟩,⟨Z1191,(R u63 Z2385 63),Z3950,Z1191⟩⟩,⟨⟨(R u65 Z130 65),Z1516,Z2889,Z4077⟩,⟨Z546,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4166⟩,⟨(R Z966 u115 115),(R u98 Z2163 98),Z3642,(R Z966 u115 115)⟩,⟨Z1231,(R u34 (R u18 Z2560 18) 34),Z3994,Z1231⟩⟩,⟨⟨Z262,(R u63 Z1566 63),(R Z2938 u185 185),Z4099⟩,⟨Z615,Z1961,(R Z3200 u190 190),Z615⟩,⟨(R u117 Z1065 117),Z2223,Z3907,(R u117 Z1065 117)⟩,⟨(R u82 Z1332 82),(R Z2696 u115 115),Z4022,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1666 1) 34),Z3003,(R Z4118 u115 115)⟩,⟨(R u80 (R u79 Z804 79) 80),Z2020,(R u63 Z3235 63),(R u80 (R u79 Z804 79) 80)⟩,⟨(R Z1154 u151 151),(R Z2297 u173 173),Z3928,(R Z1154 u151 151)⟩,⟨Z1394,Z2753,Z4039,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1445,(R u127 Z2840 127),(R Z4062 u93 93)⟩,⟨Z486,Z1769,Z3075,Z4146⟩,⟨(R u82 Z907 82),(R Z2111 u109 109),(R u63 Z3270 63),(R u82 Z907 82)⟩,⟨Z1211,(R u63 Z2396 63),(R Z3955 u115 115),Z1211⟩⟩,⟨⟨(R u1 Z200 1),Z1541,Z2901,Z4081⟩,⟨(R u79 Z551 79),(R u117 Z1881 117),Z3124,(R u79 Z551 79)⟩,⟨(R u82 Z998 82),(R Z2192 u171 171),Z3816,(R u82 Z998 82)⟩,⟨Z1264,(R u98 (R u82 Z2587 82) 98),Z4004,Z1264⟩⟩,⟨⟨(R Z299 u66 66),Z1607,Z2948,Z4103⟩,⟨(R u79 Z645 79),(R Z1983 u167 167),Z3212,(R u79 Z645 79)⟩,⟨(R u82 Z1103 82),Z2235,Z3914,(R u82 Z1103 82)⟩,⟨(R Z1364 u155 155),(R u117 Z2732 117),Z4026,(R Z1364 u155 155)⟩⟩,⟨⟨Z345,(R u98 (R u65 Z1692 65) 98),Z3013,Z4123⟩,⟨(R u80 (R u79 Z809 79) 80),Z2028,(R u63 Z3239 63),(R u80 (R u79 Z809 79) 80)⟩,⟨Z1162,Z2329,(R Z3934 u115 115),Z1162⟩,⟨Z1413,(R u117 Z2783 117),(R Z4044 u115 115),Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1471 u157 157),(R u127 Z2852 127),Z4067⟩,⟨Z515,(R Z1795 u115 115),(R Z3093 u188 188),(R Z4154 u115 115)⟩,⟨(R u82 Z914 82),Z2117,(R u63 Z3274 63),(R u82 Z914 82)⟩,⟨Z1215,(R (R Z2457 u16 16) u176 176),Z3960,Z1215⟩⟩,⟨⟨(R u65 Z227 65),(R Z1547 u93 93),Z2908,(R Z4085 u112 112)⟩,⟨(R u79 Z557 79),(R u98 Z1932 98),(R u63 Z3136 63),(R u79 Z557 79)⟩,⟨(R u82 Z1009 82),Z2200,Z3899,(R u82 Z1009 82)⟩,⟨(R Z1286 u93 93),(R Z2616 u179 179),Z4012,(R Z1286 u93 93)⟩⟩,⟨⟨Z329,(R (R Z1631 u16 16) u160 160),(R Z2961 u123 123),(R Z4108 u115 115)⟩,⟨(R (R Z695 u16 16) u142 142),Z1997,(R Z3224 u128 128),(R (R Z695 u16 16) u142 142)⟩,⟨(R u82 Z1113 82),Z2253,Z3918,(R u82 Z1113 82)⟩,⟨Z1370,(R u117 Z2745 117),Z4031,Z1370⟩⟩,⟨⟨Z398,(R u98 Z1730 98),(R u63 Z3019 63),(R Z4129 u109 109)⟩,⟨(R u80 Z817 80),Z2041,(R u63 Z3243 63),(R u80 Z817 80)⟩,⟨Z1174,Z2339,Z3939,Z1174⟩,⟨Z1425,Z2793,Z4049,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R u63 Z2811 63),(R Z4054 u93 93)⟩,⟨(R u65 Z443 65),(R u98 Z1737 98),(R u63 Z3030 63),(R (R Z4135 u112 112) u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2063 u112 112),(R u127 Z3254 127),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1181 u95 95),(R (R Z2377 u109 109) u112 112),Z3946,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z127 65),Z1503,(R Z2880 u184 184),(R Z4073 u115 115)⟩,⟨(R u79 Z543 79),(R u98 Z1829 98),Z3113,Z4163⟩,⟨Z948,(R u98 Z2154 98),Z3613,Z948⟩,⟨Z1226,Z2488,Z3988,Z1226⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1557 63),Z2916,Z4095⟩,⟨(R u80 Z598 80),(R u98 Z1948 98),(R u127 (R u117 Z3161 117) 127),(R u80 Z598 80)⟩,⟨(R Z1046 u53 53),(R Z2220 u123 123),Z3904,(R Z1046 u53 53)⟩,⟨(R u82 Z1325 82),Z2690,Z4019,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1654 u95 95) u128 128),Z2994,(R Z4114 u109 109)⟩,⟨(R u80 (R u79 Z752 79) 80),(R Z2010 u111 111),(R u63 Z3232 63),(R u80 (R u79 Z752 79) 80)⟩,⟨Z1133,Z2269,Z3925,Z1133⟩,⟨(R (R Z1390 u95 95) u123 123),(R u117 Z2750 117),Z4036,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1440,(R u63 Z2824 63),(R Z4058 u93 93)⟩,⟨(R u65 Z450 65),(R u98 (R Z1745 u66 66) 98),(R u63 Z3037 63),(R Z4140 u112 112)⟩,⟨(R u82 Z902 82),Z2094,(R u63 Z3267 63),(R u82 Z902 82)⟩,⟨Z1192,(R u63 Z2388 63),(R Z3951 u109 109),Z1192⟩⟩,⟨⟨Z139,Z1538,Z2892,Z4078⟩,⟨Z547,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z4167⟩,⟨(R Z967 u115 115),Z2166,Z3670,(R Z967 u115 115)⟩,⟨Z1234,(R u98 (R u82 Z2577 82) 98),Z3996,Z1234⟩⟩,⟨⟨(R Z294 u66 66),(R u63 Z1568 63),Z2945,Z4100⟩,⟨Z618,(R Z1979 u167 167),(R Z3201 u190 190),Z618⟩,⟨(R Z1070 u93 93),Z2229,(R Z3908 u109 109),(R Z1070 u93 93)⟩,⟨Z1337,(R Z2697 u115 115),Z4023,Z1337⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1668 1) 34),Z3004,Z4120⟩,⟨(R u80 (R u79 Z805 79) 80),Z2021,(R u63 Z3236 63),(R u80 (R u79 Z805 79) 80)⟩,⟨Z1156,(R Z2299 u173 173),Z3929,Z1156⟩,⟨Z1400,(R Z2776 u53 53),(R Z4040 u109 109),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1446,(R u127 Z2841 127),(R Z4063 u93 93)⟩,⟨Z489,Z1777,Z3079,Z4148⟩,⟨(R u82 Z909 82),(R Z2112 u109 109),(R u63 Z3271 63),(R u82 Z909 82)⟩,⟨Z1212,(R u63 Z2399 63),Z3957,Z1212⟩⟩,⟨⟨(R u65 Z221 65),Z1542,Z2904,Z4082⟩,⟨Z554,(R u117 Z1894 117),(R u63 Z3125 63),Z554⟩,⟨(R u82 Z999 82),(R Z2193 u171 171),Z3866,(R u82 Z999 82)⟩,⟨Z1265,Z2603,(R Z4006 u115 115),Z1265⟩⟩,⟨⟨Z300,(R Z1628 u160 160),Z2957,(R Z4104 u109 109)⟩,⟨(R u79 Z646 79),Z1985,Z3220,(R u79 Z646 79)⟩,⟨(R u82 Z1107 82),Z2240,Z3915,(R u82 Z1107 82)⟩,⟨(R Z1366 u155 155),(R u117 Z2734 117),Z4027,(R Z1366 u155 155)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R u65 Z1694 65) 98),Z3015,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2029,(R u63 Z3240 63),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1165,Z2330,Z3936,Z1165⟩,⟨Z1421,(R u117 Z2787 117),Z4046,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1473 u157 157),Z2859,Z4068⟩,⟨Z522,(R Z1796 u115 115),(R Z3094 u188 188),(R Z4155 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2145 98),Z3317,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1216,(R (R Z2458 u16 16) u176 176),Z3981,Z1216⟩⟩,⟨⟨(R u65 Z231 65),(R Z1548 u93 93),(R Z2909 u128 128),(R Z4086 u112 112)⟩,⟨Z558,(R u98 Z1936 98),(R u63 Z3137 63),Z558⟩,⟨(R u82 Z1010 82),Z2205,Z3900,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R Z2619 u179 179),Z4014,(R u82 Z1316 82)⟩⟩,⟨⟨Z330,Z1643,(R Z2964 u123 123),Z4110⟩,⟨(R u80 Z701 80),Z2003,(R Z3225 u128 128),(R u80 Z701 80)⟩,⟨(R u82 Z1115 82),Z2257,Z3921,(R u82 Z1115 82)⟩,⟨Z1375,(R u117 Z2746 117),Z4032,Z1375⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1731 98),(R u63 Z3023 63),(R Z4130 u109 109)⟩,⟨(R (R u80 Z829 80) u112 112),Z2043,(R u63 Z3244 63),(R (R u80 Z829 80) u112 112)⟩,⟨(R Z1176 u95 95),Z2345,Z3942,(R Z1176 u95 95)⟩,⟨Z1426,Z2794,(R Z4050 u93 93),Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R u63 Z2814 63),(R (R Z4055 u93 93) u109 109)⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),(R u63 Z3031 63),(R Z4137 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,(R (R Z2378 u109 109) u112 112),Z3948,Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1504,(R Z2883 u184 184),Z4075⟩,⟨(R u79 Z544 79),(R u98 Z1836 98),Z3117,Z4164⟩,⟨Z951,(R u98 Z2157 98),Z3632,Z951⟩,⟨Z1228,(R Z2513 u53 53),Z3991,Z1228⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1560 63),(R Z2934 u185 185),Z4096⟩,⟨Z607,Z1955,Z3177,Z607⟩,⟨Z1052,(R (R Z2221 u111 111) u123 123),Z3905,Z1052⟩,⟨(R u82 Z1328 82),Z2691,Z4020,(R u82 Z1328 82)⟩⟩,⟨⟨Z336,Z1659,Z2995,(R Z4115 u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2011,(R u63 Z3233 63),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1151 u151 151),(R Z2271 u112 112),Z3926,(R Z1151 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u117 Z2751 117),Z4037,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1441,(R u63 Z2826 63),(R (R Z4059 u93 93) u115 115)⟩,⟨(R u65 Z452 65),Z1746,Z3071,(R Z4142 u115 115)⟩,⟨(R u82 Z903 82),Z2100,(R u63 Z3268 63),(R u82 Z903 82)⟩,⟨Z1202,(R u63 Z2390 63),(R Z3952 u112 112),Z1202⟩⟩,⟨⟨(R Z190 u66 66),Z1539,Z2897,Z4079⟩,⟨Z548,Z1852,(R (R Z3122 u123 123) u128 128),Z548⟩,⟨(R Z969 u115 115),Z2170,Z3756,(R Z969 u115 115)⟩,⟨Z1235,(R u98 (R u82 Z2583 82) 98),(R Z3998 u109 109),Z1235⟩⟩,⟨⟨(R Z295 u66 66),(R u63 Z1571 63),Z2946,Z4101⟩,⟨Z628,(R Z1980 u167 167),Z3208,Z628⟩,⟨(R u18 Z1082 18),Z2230,(R Z3909 u112 112),(R u18 Z1082 18)⟩,⟨Z1341,(R u117 Z2727 117),(R Z4024 u109 109),Z1341⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u1 Z1669 1) 34),Z3007,Z4121⟩,⟨(R u80 (R u79 Z806 79) 80),Z2025,(R u63 Z3237 63),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1158,(R Z2300 u173 173),(R Z3930 u109 109),Z1158⟩,⟨Z1401,(R u117 Z2781 117),(R Z4041 u112 112),Z1401⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1469 u157 157),(R u127 (R u117 Z2846 117) 127),(R Z4064 u93 93)⟩,⟨(R Z510 u66 66),Z1781,Z3091,Z4150⟩,⟨(R u82 Z910 82),(R Z2115 u109 109),(R u63 Z3272 63),(R u82 Z910 82)⟩,⟨Z1213,Z2446,Z3958,Z1213⟩⟩,⟨⟨(R u65 Z225 65),Z1545,(R Z2906 u128 128),(R Z4083 u109 109)⟩,⟨(R u79 Z555 79),(R Z1900 u109 109),(R u63 Z3127 63),(R u79 Z555 79)⟩,⟨(R u82 Z1000 82),(R Z2195 u171 171),Z3895,(R u82 Z1000 82)⟩,⟨Z1277,Z2613,Z4009,Z1277⟩⟩,⟨⟨Z310,(R (R Z1629 u16 16) u160 160),(R Z2959 u123 123),(R Z4105 u112 112)⟩,⟨(R (R Z669 u93 93) u109 109),Z1988,Z3221,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1108 82),Z2242,Z3916,(R u82 Z1108 82)⟩,⟨(R Z1367 u155 155),(R u117 Z2735 117),(R Z4028 u115 115),(R Z1367 u155 155)⟩⟩,⟨⟨Z349,(R u98 (R u65 Z1695 65) 98),Z3016,(R Z4126 u109 109)⟩,⟨(R u80 Z814 80),Z2031,(R u63 Z3241 63),(R u80 Z814 80)⟩,⟨Z1167,Z2332,Z3937,Z1167⟩,⟨Z1423,(R u117 Z2788 117),Z4047,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1500,Z2862,(R Z4069 u109 109)⟩,⟨(R u79 Z539 79),(R u98 Z1826 98),(R Z3096 u188 188),(R Z4156 u115 115)⟩,⟨Z917,(R u98 Z2148 98),Z3318,Z917⟩,⟨Z1217,(R (R Z2459 u16 16) u176 176),Z3982,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R Z1549 u93 93),(R Z2910 u128 128),Z4090⟩,⟨Z562,(R u98 Z1937 98),(R u63 Z3140 63),Z562⟩,⟨(R u82 Z1011 82),Z2211,Z3901,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R Z2620 u179 179),Z4016,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u80 Z1644 80),Z2965,Z4111⟩,⟨(R u80 Z713 80),(R Z2005 u111 111),(R Z3226 u128 128),(R u80 Z713 80)⟩,⟨(R u82 Z1120 82),Z2258,Z3922,(R u82 Z1120 82)⟩,⟨Z1381,(R u117 Z2747 117),Z4033,Z1381⟩⟩,⟨⟨Z402,(R u98 Z1732 98),(R u63 Z3024 63),(R Z4131 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,(R u63 Z3245 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1177 u95 95),Z2374,Z3943,(R Z1177 u95 95)⟩,⟨Z1427,Z2795,(R Z4051 u93 93),Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1436,(R u63 Z2815 63),(R (R Z4056 u93 93) u112 112)⟩,⟨(R u65 Z447 65),(R u98 Z1740 98),(R u63 Z3035 63),(R Z4138 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2076,(R u63 Z3265 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R (R Z2379 u109 109) u112 112),Z3949,Z1190⟩⟩,⟨⟨(R u65 Z129 65),Z1510,(R Z2884 u184 184),Z4076⟩,⟨(R u79 Z545 79),(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),Z4165⟩,⟨Z960,(R u98 Z2160 98),Z3639,Z960⟩,⟨Z1229,(R Z2538 u115 115),Z3992,Z1229⟩⟩,⟨⟨Z244,(R u63 Z1562 63),(R Z2935 u185 185),Z4098⟩,⟨(R u80 Z610 80),Z1958,(R Z3198 u190 190),(R u80 Z610 80)⟩,⟨(R u117 Z1053 117),(R (R Z2222 u111 111) u123 123),Z3906,(R u117 Z1053 117)⟩,⟨(R u82 Z1329 82),Z2693,Z4021,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R u1 Z1663 1) 34),Z2997,Z4117⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2019,(R u63 Z3234 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R Z1153 u151 151),(R Z2275 u112 112),Z3927,(R Z1153 u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u117 Z2752 117),Z4038,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1443,(R u127 (R u117 Z2834 117) 127),(R Z4061 u93 93)⟩,⟨Z455,Z1763,Z3074,Z4145⟩,⟨(R u82 Z906 82),Z2106,(R u63 Z3269 63),(R u82 Z906 82)⟩,⟨Z1210,(R u63 Z2394 63),Z3954,Z1210⟩⟩,⟨⟨(R Z191 u66 66),Z1540,Z2898,Z4080⟩,⟨(R u79 Z550 79),(R Z1875 u53 53),(R Z3123 u128 128),(R u79 Z550 79)⟩,⟨(R u82 Z997 82),(R Z2191 u171 171),Z3773,(R u82 Z997 82)⟩,⟨Z1248,(R u98 (R u82 Z2586 82) 98),(R Z4000 u112 112),Z1248⟩⟩,⟨⟨(R Z298 u66 66),Z1606,Z2947,Z4102⟩,⟨Z638,(R Z1982 u167 167),Z3210,Z638⟩,⟨(R u18 Z1094 18),Z2233,(R Z3912 u115 115),(R u18 Z1094 18)⟩,⟨(R Z1363 u155 155),(R u117 Z2729 117),(R Z4025 u112 112),(R Z1363 u155 155)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R u65 Z1689 65) 98),Z3010,Z4122⟩,⟨(R u80 (R u79 Z808 79) 80),Z2026,(R u63 Z3238 63),(R u80 (R u79 Z808 79) 80)⟩,⟨Z1161,(R Z2302 u173 173),(R Z3931 u112 112),Z1161⟩,⟨Z1404,(R u117 Z2782 117),Z4043,Z1404⟩⟩⟩,⟨⟨⟨Z88,(R Z1470 u157 157),(R u127 (R u117 Z2847 117) 127),Z4066⟩,⟨Z512,Z1790,(R Z3092 u188 188),Z4152⟩,⟨(R u82 Z912 82),(R Z2116 u109 109),(R u63 Z3273 63),(R u82 Z912 82)⟩,⟨Z1214,(R Z2456 u176 176),Z3959,Z1214⟩⟩,⟨⟨(R u65 Z226 65),Z1546,(R Z2907 u128 128),(R Z4084 u109 109)⟩,⟨(R u79 Z556 79),(R u34 Z1917 34),(R u63 Z3128 63),(R u79 Z556 79)⟩,⟨(R u82 Z1007 82),Z2198,Z3896,(R u82 Z1007 82)⟩,⟨(R Z1282 u93 93),(R Z2615 u179 179),Z4010,(R Z1282 u93 93)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z1630 u16 16) u160 160),(R Z2960 u123 123),Z4107⟩,⟨Z671,Z1991,Z3223,Z671⟩,⟨(R u82 Z1109 82),Z2252,Z3917,(R u82 Z1109 82)⟩,⟨Z1369,(R u117 Z2736 117),Z4030,Z1369⟩⟩,⟨⟨Z353,(R u34 (R Z1729 u2 2) 34),Z3017,(R (R Z4127 u109 109) u115 115)⟩,⟨(R u80 Z815 80),Z2040,(R u63 Z3242 63),(R u80 Z815 80)⟩,⟨Z1168,Z2333,Z3938,Z1168⟩,⟨Z1424,(R u117 Z2789 117),Z4048,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1501,Z2863,(R Z4070 u112 112)⟩,⟨Z541,(R u98 Z1827 98),Z3111,(R Z4157 u115 115)⟩,⟨Z926,(R u98 Z2151 98),Z3488,Z926⟩,⟨Z1218,(R (R Z2460 u16 16) u176 176),Z3984,Z1218⟩⟩,⟨⟨(R u65 Z233 65),(R Z1550 u93 93),(R Z2911 u128 128),(R Z4091 u115 115)⟩,⟨Z565,(R u98 Z1942 98),(R u127 Z3151 127),Z565⟩,⟨(R u82 Z1012 82),(R (R Z2217 u111 111) u123 123),(R Z3902 u93 93),(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2647,Z4017,(R u82 Z1322 82)⟩⟩,⟨⟨Z333,(R u80 Z1646 80),Z2966,Z4112⟩,⟨Z722,(R Z2008 u111 111),(R Z3227 u128 128),Z722⟩,⟨Z1126,Z2259,Z3923,Z1126⟩,⟨(R Z1388 u95 95),(R u117 Z2748 117),(R Z4034 u93 93),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1735 98),(R u63 Z3025 63),(R Z4132 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,(R u63 Z3246 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1179 u95 95),Z2375,Z3944,(R Z1179 u95 95)⟩,⟨Z1428,Z2805,(R Z4052 u93 93),Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
