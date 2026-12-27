import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443220149) (lf 123710025179345) (lf 128655075131446)) (node (lf 12013707411) (lf 47834058006599) (lf 1062978719843958954) (lf 12013707411)) (node (lf 10805813401) (lf 936862535504150670) (lf 136355885252788) (lf 10805813401)) (node (lf 12684992683) (lf 118211661586583) (lf 3342661) (lf 12684992683))) (node (node (lf 40133852274697) (lf 16711606441) (lf 15705358563) (lf 131955220676686)) (node (lf 810733705035423890) (lf 14027399367) (lf 7584211023) (lf 810733705035423890)) (node (lf 30239724216359) (lf 123709085573321) (lf 576527280676601944) (lf 30239724216359)) (node (lf 97318524510351) (lf 119311441764505) (lf 131951059927056) (lf 97318524510351))) (node (node (lf 13624500363) (lf 138001260044443) (lf 1908841) (lf 136354877866086)) (node (lf 10268893333) (lf 129206509478091) (lf 1085497268139327664) (lf 10268893333)) (node (lf 1035923583082487942) (lf 1728595) (lf 1056887) (lf 1035923583082487942)) (node (lf 11879702673) (lf 51683221127194) (lf 100066027552796) (lf 11879702673))) (node (node (lf 113811198697607) (lf 12685058205) (lf 1925227) (lf 113811198697607)) (node (lf 102264984453258) (lf 14027432077) (lf 133605898215603) (lf 102264984453258)) (node (lf 129204361732267) (lf 14564368533) (lf 8658034801) (lf 129204361732267)) (node (lf 133603213615283) (lf 6510338127) (lf 1917034) (lf 133603213615283)))) (node (node (node (lf 9799024774) (lf 531458844581478422) (lf 123709890896033) (lf 113262180548666)) (node (lf 14161207443) (lf 127007486189767) (lf 7584194667) (lf 14161207443)) (node (lf 15100813469) (lf 1712209) (lf 8121147447) (lf 15100813469)) (node (lf 11879686285) (lf 999917878962077846) (lf 3309923) (lf 11879686285))) (node (node (lf 1138699) (lf 1384601) (lf 4353927054535982596166) (lf 126458199326806)) (node (lf 47832447000599) (lf 15638077641) (lf 7449960495) (lf 47832447000599)) (node (lf 10847144912192706764806) (lf 123709085573265) (lf 16712114393) (lf 10847144912192706764806)) (node (lf 792729753094504590) (lf 136903762043081) (lf 95667712540696) (lf 792729753094504590))) (node (node (lf 112711552966797) (lf 1126003273486385306) (lf 66528037642281) (lf 133057014022256)) (node (lf 10805780617) (lf 128656686547147) (lf 1990771) (lf 10805780617)) (node (lf 15637749927) (lf 133605092909203) (lf 974959) (lf 15637749927)) (node (lf 16174686381) (lf 6510321693) (lf 123155772080156) (lf 16174686381))) (node (node (lf 927837190414786694) (lf 4228341807) (lf 495455339820105770) (lf 927837190414786694)) (node (lf 121508719763613) (lf 8707854109071898132620) (lf 1099011914909499570) (lf 121508719763613)) (node (lf 102816082649227) (lf 9003002018649834406036) (lf 3227907) (lf 102816082649227)) (node (lf 133602945163411) (lf 15101321431) (lf 117659421818926) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 12282290327) (lf 1013431976714698912) (lf 128655343566906)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 130307900154029) (lf 7748434236364146507923)) (node (lf 15100813457) (lf 53331750412305) (lf 7986798679) (lf 15100813457)) (node (lf 15906218125) (lf 66526963769431) (lf 3187075) (lf 15906218125))) (node (node (lf 10403029131) (lf 1531963) (lf 128108608643239) (lf 126458870415456)) (node (lf 118209782145159) (lf 15638012041) (lf 1974385) (lf 118209782145159)) (node (lf 127005875314855) (lf 132506252353737) (lf 16846315707) (lf 127005875314855)) (node (lf 1450033) (lf 136904298930377) (lf 117657945423896) (lf 1450033))) (node (node (lf 43431850270731) (lf 4094124085) (lf 136904835915977) (lf 43431850270731)) (node (lf 3959644179) (lf 1679437) (lf 531487984525656114) (lf 3959644179)) (node (lf 15637749897) (lf 133055269986450) (lf 909375) (lf 15637749897)) (node (lf 16174686353) (lf 123709890863261) (lf 136349911810076) (lf 16174686353))) (node (node (lf 114909770817679) (lf 1450145) (lf 130307900334251) (lf 114909770817679)) (node (lf 8117414157133615939724) (lf 4058707078566841466894) (lf 8121131093) (lf 8117414157133615939724)) (node (lf 837765199746654346) (lf 4353854987594686316566) (lf 3178789) (lf 837765199746654346)) (node (lf 1089971177462849682) (lf 1843297) (lf 131953073193006) (lf 1089971177462849682)))) (node (node (node (lf 13356032135) (lf 16711606453) (lf 63229100089443) (lf 117661569302606)) (node (lf 99516339626131) (lf 1035945575865450695) (lf 130307833036972) (lf 99516339626131)) (node (lf 1482921) (lf 62128917192721) (lf 66528440393817) (lf 1482921)) (node (lf 4058562945784431853582) (lf 66526963769417) (lf 113259361976336) (lf 4058562945784431853582))) (node (node (lf 11476787339) (lf 279255615845777434) (lf 127558852821158) (lf 136354475212896)) (node (lf 963870385950048390) (lf 7181279307) (lf 132507057660081) (lf 963870385950048390)) (node (lf 127005338427527) (lf 8265082710607389065360) (lf 70376529690716) (lf 127005338427527)) (node (lf 132503030849709) (lf 9150593986187708924056) (lf 131951596797976) (lf 132503030849709))) (node (node (lf 113809185431691) (lf 12685107381) (lf 1117024664621465768) (lf 113809185431691)) (node (lf 102814874558603) (lf 15906480331) (lf 134706483585203) (lf 102814874558603)) (node (lf 58827026554891) (lf 16443416787) (lf 2048222) (lf 58827026554891)) (node (lf 63225610002451) (lf 121510263619740) (lf 1687630) (lf 63225610002451))) (node (node (lf 7674638256168252833928) (lf 1745097) (lf 138004481728683) (lf 7674638256168252833928)) (node (lf 18143888220177) (lf 114912858267791) (lf 134706483601589) (lf 18143888220177)) (node (lf 1417261) (lf 122610110881991) (lf 3326251) (lf 1417261)) (node (lf 16443154611) (lf 4722803383716452892704) (lf 113261912113206) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 123710025113761) (lf 131953610063926)) (node (lf 14161191059) (lf 56630687948871) (lf 1126029664986939562) (lf 14161191059)) (node (lf 123705863938201) (lf 999913480378728590) (lf 8121147507) (lf 123705863938201)) (node (lf 11611234445) (lf 999917878962176198) (lf 3162443) (lf 11611234445))) (node (node (lf 756688309946753158) (lf 1482905) (lf 16242229475) (lf 133054732320846)) (node (lf 954862087250813074) (lf 14564270279) (lf 7584210991) (lf 954862087250813074)) (node (lf 56628540153895) (lf 132505178595529) (lf 576527280542384216) (lf 56628540153895)) (node (lf 97318524477583) (lf 123709622509769) (lf 133050571571216) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 846779546229620890) (lf 66528037642343) (lf 131957099724906)) (node (lf 10805780631) (lf 113813212455051) (lf 132506990543024) (lf 10805780631)) (node (lf 1035927981128999046) (lf 7718232147) (lf 1056879) (lf 1035927981128999046)) (node (lf 16174686383) (lf 51682550038554) (lf 102265050841116) (lf 16174686383))) (node (node (lf 783705509597364358) (lf 12684992669) (lf 61030211084363) (lf 783705509597364358)) (node (lf 1286173) (lf 15906611405) (lf 1126034063570518226) (lf 1286173)) (node (lf 102815948431499) (lf 16443482325) (lf 8658034785) (lf 102815948431499)) (node (lf 133602810945683) (lf 778327) (lf 1966192) (lf 133602810945683)))) (node (node (node (lf 2617368583) (lf 4353710854812276670486) (lf 123709622460577) (lf 117660227125306)) (node (lf 12013756563) (lf 127008023060679) (lf 13429734148749316948012) (lf 12013756563)) (node (lf 10805780625) (lf 53331750412365) (lf 7986896999) (lf 10805780625)) (node (lf 15906250925) (lf 999917328870719638) (lf 3342691) (lf 15906250925))) (node (node (lf 5033287691) (lf 2039977) (lf 4353927054535982596134) (lf 128657222615126)) (node (lf 118207768879251) (lf 14027399305) (lf 7449927759) (lf 118207768879251)) (node (lf 100617059377319) (lf 132505178595473) (lf 16712016089) (lf 100617059377319)) (node (lf 96768768688270) (lf 136903762043033) (lf 100065759117336) (lf 96768768688270))) (node (node (lf 918820095555379338) (lf 9224218816401005428890) (lf 136905372803303) (lf 136355548954736)) (node (lf 14563942553) (lf 113263389532298) (lf 63228563054643) (lf 14563942553)) (node (lf 1450153) (lf 133055269994707) (lf 974943) (lf 1450153)) (node (lf 11879653521) (lf 761885) (lf 126454307012636) (lf 11879653521))) (node (node (lf 88520417992845) (lf 4228309039) (lf 495455339819909162) (lf 88520417992845)) (node (lf 6936696433977169445004) (lf 1695823) (lf 1126033512673722546) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 4353854988144777773126) (lf 3293443) (lf 129205167055019)) (node (lf 133603213598867) (lf 15101321423) (lf 123156980039726) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 100617327796375) (lf 1013431976446263456) (lf 131953878499386)) (node (lf 15944596496403) (lf 118211393151111) (lf 132507057627309) (lf 15944596496403)) (node (lf 1008894837687255184) (lf 62127843434513) (lf 7986798647) (lf 1008894837687255184)) (node (lf 8707709976289488486540) (lf 53332287348761) (lf 83572547584016) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 279256166205636650) (lf 128108608413863) (lf 128657893703776)) (node (lf 819738705199775878) (lf 8560262142083443769480) (lf 62129856946257) (lf 819738705199775878)) (node (lf 127004935774343) (lf 123709085524113) (lf 16846250171) (lf 127004935774343)) (node (lf 62125695688721) (lf 123709622395033) (lf 123155503644696) (lf 62125695688721))) (node (node (lf 43431850270727) (lf 4094124077) (lf 136904835915945) (lf 43431850270727)) (node (lf 3959644171) (lf 7315529805) (lf 138005152948435) (lf 3959644171)) (node (lf 1400875) (lf 1744981) (lf 778303) (lf 1400875)) (node (lf 1466419) (lf 123160135106764) (lf 1425454) (lf 1466419))) (node (node (lf 6493974569610265067656) (lf 12617908384) (lf 138004616011947) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 4058707078016750108686) (lf 8121131061) (lf 8117414155484147122316)) (node (lf 1053944579064430763) (lf 122610110882003) (lf 3309861) (lf 1053944579064430763)) (node (lf 1089973376486105234) (lf 4722803383716721393744) (lf 133052584837166) (lf 1089973376486105234)))) (node (node (node (lf 7305658333200028598407) (lf 1499305) (lf 194621209362531) (lf 123159127523406)) (node (lf 117110136283283) (lf 963883583378350214) (lf 131957301805228) (lf 117110136283283)) (node (lf 1482925) (lf 123709085573325) (lf 4722911483303528562776) (lf 1482925)) (node (lf 4058562945784431820814) (lf 66526963769369) (lf 117657408552976) (lf 4058562945784431820814))) (node (node (lf 13624270987) (lf 103916399648939) (lf 1044962122311188646) (lf 128658296356966)) (node (lf 1253401) (lf 7181295691) (lf 132506789224625) (lf 1253401)) (node (lf 127005875298439) (lf 8855378520966094717072) (lf 70376529690684) (lf 127005875298439)) (node (lf 11879702697) (lf 6241738779) (lf 133051108442136) (lf 11879702697))) (node (node (lf 113809185431687) (lf 12685107373) (lf 1080992019110232232) (lf 113809185431687)) (node (lf 85772310036618) (lf 13758980237) (lf 138005018599635) (lf 85772310036618)) (node (lf 10994520702001000833034) (lf 14295916693) (lf 1056889) (lf 10994520702001000833034)) (node (lf 102816619602099) (lf 1826911) (lf 1753174) (lf 102816619602099))) (node (node (lf 5570453523) (lf 1745101) (lf 138004481532075) (lf 5570453523)) (node (lf 53328528777241) (lf 113813078204559) (lf 136905641074869) (lf 53328528777241)) (node (lf 4094009387) (lf 122610110881943) (lf 3350935) (lf 4094009387)) (node (lf 1548469) (lf 123710025212121) (lf 117659958689846) (lf 1548469))))) (node (node (node (node (lf 1204359) (lf 531458844581576742) (lf 123709890961617) (lf 133053121708086)) (node (lf 10403111059) (lf 47834057990151) (lf 1126029114627145898) (lf 10403111059)) (node (lf 10805813393) (lf 999913480378695822) (lf 8121147495) (lf 10805813393)) (node (lf 15906218155) (lf 999917878962176150) (lf 3318163) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 2039989) (lf 16242262243) (lf 136353267253326)) (node (lf 1237015) (lf 15638012103) (lf 7449960551) (lf 1237015)) (node (lf 30239724199943) (lf 114912858284177) (lf 136905641238745) (lf 30239724199943)) (node (lf 96218744414351) (lf 136904298930391) (lf 136349106503696) (lf 96218744414351))) (node (node (lf 15944059559947) (lf 1126003273486450858) (lf 66527500754985) (lf 133056611369066)) (node (lf 14563877015) (lf 129206375243915) (lf 132506722107568) (lf 14563877015)) (node (lf 11879653543) (lf 133605092925651) (lf 1056863) (lf 11879653543)) (node (lf 132503030849681) (lf 1810525) (lf 113260167282716) (lf 132503030849681))) (node (node (lf 927820697673220230) (lf 851282596235411612) (lf 59930565173323) (lf 927820697673220230)) (node (lf 3394471143134332141580) (lf 14832738445) (lf 1126034063570518194) (lf 3394471143134332141580)) (node (lf 129205167038635) (lf 14832803989) (lf 8657969249) (lf 129205167038635)) (node (lf 102816619585683) (lf 778319) (lf 1982578) (lf 102816619585683)))) (node (node (node (lf 9597689991) (lf 12282388647) (lf 1013431976714764496) (lf 123157785346106)) (node (lf 14161240211) (lf 118210990497927) (lf 132507057873101) (lf 14161240211)) (node (lf 123705863905425) (lf 53331750412361) (lf 7986896983) (lf 123705863905425)) (node (lf 12684992653) (lf 1777753) (lf 3309933) (lf 12684992653))) (node (node (lf 5033385995) (lf 2039961) (lf 4353927054535982366758) (lf 133055269191766)) (node (lf 118207768879239) (lf 15638143177) (lf 7449927727) (lf 118207768879239)) (node (lf 96218610196615) (lf 132506252353741) (lf 136905574121688) (lf 96218610196615)) (node (lf 96768768655502) (lf 136904298930389) (lf 102264782405656) (lf 96768768655502))) (node (node (lf 918828891648401546) (lf 1126002723126591642) (lf 132506789404873) (lf 136355683172466)) (node (lf 1269787) (lf 128656552321162) (lf 531488535422451794) (lf 1269787)) (node (lf 15637815465) (lf 117661972979858) (lf 974911) (lf 15637815465)) (node (lf 16174686377) (lf 6510321693) (lf 128653330300956) (lf 16174686377))) (node (node (lf 88520417992841) (lf 1548465) (lf 495454789460115498) (lf 88520417992841)) (node (lf 8117288054694580748428) (lf 4058707078566841499718) (lf 2007157) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 4353854988144777773078) (lf 3350935) (lf 129204361715851)) (node (lf 837769598330101906) (lf 14967038159) (lf 126455514972206) (lf 837769598330101906)))) (node (node (node (lf 11208417415) (lf 100617260679318) (lf 1013430876934635680) (lf 133053390143546)) (node (lf 29139004497941) (lf 127007486173319) (lf 131957302051020) (lf 29139004497941)) (node (lf 160532187676712) (lf 53331750395921) (lf 7986667575) (lf 160532187676712)) (node (lf 1433647) (lf 66526426882073) (lf 1179664) (lf 1433647))) (node (node (lf 13624254603) (lf 279256166205636634) (lf 127008828350631) (lf 131956428636256)) (node (lf 963870386017198226) (lf 1663051) (lf 132507057856721) (lf 963870386017198226)) (node (lf 100617059360903) (lf 132506252353681) (lf 138004951548090) (lf 100617059360903)) (node (lf 11879702701) (lf 136904298930329) (lf 126454038577176) (lf 11879702701))) (node (node (lf 43433863553039) (lf 4094124061) (lf 136905372803273) (lf 43433863553039)) (node (lf 10404224881745549475850) (lf 14027432139) (lf 134706483716307) (lf 10404224881745549475850)) (node (lf 58827026571307) (lf 14564368595) (lf 576525630872207422) (lf 58827026571307)) (node (lf 63225610018867) (lf 123160135106716) (lf 1490998) (lf 63225610018867))) (node (node (lf 7674638247921714299016) (lf 178126521466952) (lf 130307900137643) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 114912858300615) (lf 136905641320661) (lf 8117414157133615890572)) (node (lf 1053937981860438154) (lf 119311441748167) (lf 3326245) (lf 1053937981860438154)) (node (lf 1482931) (lf 4722803383716721393696) (lf 136351119769646) (lf 1482931)))) (node (node (node (lf 13745036271623) (lf 1499289) (lf 194621209395299) (lf 126457662455886)) (node (lf 117108525703317) (lf 1035941177416278150) (lf 7584211051) (lf 117108525703317)) (node (lf 12081004712) (lf 132505178595533) (lf 576527280676700264) (lf 12081004712)) (node (lf 4058562945234340462606) (lf 123709622509781) (lf 123154966773776) (lf 4058562945234340462606))) (node (node (lf 11476885643) (lf 138001394393259) (lf 127558852591782) (lf 131956831289446)) (node (lf 396334361072549908) (lf 5302214667) (lf 132506990739664) (lf 396334361072549908)) (node (lf 819750800968704134) (lf 8855446076609906933904) (lf 70376529559612) (lf 819750800968704134)) (node (lf 97318524493969) (lf 51683221192778) (lf 136349643374616) (lf 97318524493969))) (node (node (lf 113811198713999) (lf 12685107357) (lf 1117020816129196200) (lf 113811198713999)) (node (lf 102265051635858) (lf 14832771277) (lf 138005018599603) (lf 102265051635858)) (node (lf 102816082665643) (lf 14832836821) (lf 1056881) (lf 102816082665643)) (node (lf 133602945179827) (lf 794719) (lf 1835104) (lf 133602945179827))) (node (node (lf 10134659219) (lf 14228750536) (lf 1126029664987136202) (lf 10134659219)) (node (lf 53328528777233) (lf 122609439662223) (lf 136355885498548) (lf 53328528777233)) (node (lf 7315365933) (lf 119311441649815) (lf 3178821) (lf 7315365933)) (node (lf 1482901) (lf 123710025212113) (lf 123157516910646) (lf 1482901))))) (node (node (node (node (lf 1204363) (lf 531458844581576726) (lf 123709890961569) (lf 136351656640566)) (node (lf 12013723795) (lf 118211393167559) (lf 1941613) (lf 12013723795)) (node (lf 123705863938193) (lf 999912930287337614) (lf 8121147479) (lf 123705863938193)) (node (lf 12685025453) (lf 972895731106496662) (lf 3162467) (lf 12685025453))) (node (node (lf 900812294652559497) (lf 16711590041) (lf 1892455) (lf 123159664394326)) (node (lf 47830433718291) (lf 14564335817) (lf 7449960527) (lf 47830433718291)) (node (lf 56628540203047) (lf 132506252353743) (lf 16712114409) (lf 56628540203047)) (node (lf 96768768688294) (lf 123709622509721) (lf 1245208) (lf 96768768688294))) (node (node (lf 95118293049483) (lf 1126003273486450842) (lf 66528037642313) (lf 136355146301546)) (node (lf 10268876937) (lf 129206509461643) (lf 1085497268139327664) (lf 10268876937)) (node (lf 1384615) (lf 133604958691475) (lf 1056831) (lf 1384615)) (node (lf 11879686289) (lf 794717) (lf 117658213859356) (lf 11879686289))) (node (node (lf 927837190414786698) (lf 4228341815) (lf 495455339820105802) (lf 927837190414786698)) (node (lf 121506840682651) (lf 15906480269) (lf 1126034063570387122) (lf 121506840682651)) (node (lf 129204227498123) (lf 16443416725) (lf 3162371) (lf 129204227498123)) (node (lf 133603213631667) (lf 6376054863) (lf 2031736) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 12282388631) (lf 1013431976714764448) (lf 126456320278586)) (node (lf 14161436819) (lf 127007083520135) (lf 132507057873069) (lf 14161436819)) (node (lf 15100813465) (lf 62128917192783) (lf 7986896951) (lf 15100813465)) (node (lf 15906349229) (lf 53332287348821) (lf 3252619) (lf 15906349229))) (node (node (lf 9597722763) (lf 1116992775226982552) (lf 128108608643271) (lf 136353804124246)) (node (lf 118209782145171) (lf 14564270217) (lf 7449731119) (lf 118209782145171)) (node (lf 127005338443943) (lf 123709085556881) (lf 16846315755) (lf 127005338443943)) (node (lf 96218677297294) (lf 123709622493337) (lf 113259898847256) (lf 96218677297294))) (node (node (lf 1171471) (lf 1548349) (lf 132506789404841) (lf 1171471)) (node (lf 3959660571) (lf 128656686538890) (lf 531488535422320690) (lf 3959660571)) (node (lf 1908905) (lf 133055135768722) (lf 909407) (lf 1908905)) (node (lf 132503030800529) (lf 123709890928797) (lf 131951865233436) (lf 132503030800529))) (node (node (lf 97317584773263) (lf 1548449) (lf 130307900334283) (lf 97317584773263)) (node (lf 8117414157133615939732) (lf 4058707078566841499662) (lf 8121131123) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 4353854988144777674774) (lf 3244315) (lf 129205167022219)) (node (lf 1089973376620331187) (lf 123160269340878) (lf 128654538260526) (lf 1089973376620331187)))) (node (node (node (lf 13355901063) (lf 1499317) (lf 1859683) (lf 136351925076026)) (node (lf 46731190542357) (lf 127008023044231) (lf 131957302050988) (lf 46731190542357)) (node (lf 1417385) (lf 53331750363153) (lf 2039929) (lf 1417385)) (node (lf 4058562945784431853606) (lf 66526963769429) (lf 102264245534736) (lf 4058562945784431853606))) (node (node (lf 10403045515) (lf 279256166205571098) (lf 127558852821190) (lf 133055940280416)) (node (lf 963870386017198214) (lf 5302231115) (lf 132507057856689) (lf 963870386017198214)) (node (lf 127005875364007) (lf 8855446076609906966728) (lf 7852499005) (lf 127005875364007)) (node (lf 97318524526737) (lf 9150562459341049888920) (lf 128653061865496) (lf 97318524526737))) (node (node (lf 96216999387275) (lf 4094074909) (lf 136905372803241) (lf 96216999387275)) (node (lf 102814874558611) (lf 14832738507) (lf 134706483716275) (lf 102814874558611)) (node (lf 58827831894059) (lf 14832804051) (lf 2056415) (lf 58827831894059)) (node (lf 63225878470707) (lf 123160135041180) (lf 1523770) (lf 63225878470707))) (node (node (lf 7674638256168252850316) (lf 1679561) (lf 138004481728715) (lf 7674638256168252850316)) (node (lf 1318945) (lf 114912858300559) (lf 136905641320629) (lf 1318945)) (node (lf 1053944578930204810) (lf 119311441748119) (lf 3162407) (lf 1053944578930204810)) (node (lf 12685058227) (lf 4722803383716721328160) (lf 102266795671606) (lf 12685058227)))) (node (node (node (lf 22541666230281) (lf 2039991) (lf 133606435250403) (lf 128656685744206)) (node (lf 117110136348821) (lf 1035945575462789254) (lf 7584211047) (lf 117110136348821)) (node (lf 1368103) (lf 114912858316945) (lf 576527280676700248) (lf 1368103)) (node (lf 97318524510375) (lf 136903762043093) (lf 126453501706256) (lf 97318524510375))) (node (node (lf 13624369291) (lf 138001260109995) (lf 127008761233574) (lf 133056342933606)) (node (lf 396334361072549896) (lf 12175328513094859710474) (lf 132506990739632) (lf 396334361072549896)) (node (lf 1035927981531660455) (lf 8855446076609772716176) (lf 70375992688700) (lf 1035927981531660455)) (node (lf 132503030849705) (lf 51683221192730) (lf 1277980) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 103916399599773) (lf 1117024664621220008) (lf 113811198697611)) (node (lf 102265051635850) (lf 15906513101) (lf 138005018468531) (lf 102265051635850)) (node (lf 96218878664843) (lf 16443449557) (lf 1056865) (lf 96218878664843)) (node (lf 102816485367955) (lf 6510338135) (lf 1884262) (lf 102816485367955))) (node (node (lf 10403094675) (lf 1630279) (lf 1126029664987136170) (lf 10403094675)) (node (lf 53328528744465) (lf 999913480378728646) (lf 134706416484532) (lf 53328528744465)) (node (lf 11879686315) (lf 122609976631495) (lf 3293509) (lf 11879686315)) (node (lf 2007221) (lf 123710025212065) (lf 126456051843126) (lf 2007221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193e2ce81b30bd5 0x1872328c4a105d9 0x9f2329c49f0942 0xa841814655854e) (w 0x128c2f64657860e 0x12b42f846598c7a 0x16d232cc659093e 0xe6c2dc465b8736)) (q (w 0x18a32ec64b0c6a 0x196c318465f8072 0x107c21b465b8c82 0x178c18c85948cc3) (w 0x19960f480088cc7 0x1414333c49f0aa9 0x19ae0a4845e8cd3 0x1952336c00f0609))) (q (q (w 0x19c6182866f85aa 0xc7e18f832504f9 0x6ba192c2e904f9 0x49c0cb467382d6) (w 0x19de1c8851e8ceb 0x19e62e9816b0bad 0x19ee18c80ff07f1 0x19f628285070c51)) (q (w 0x19fe24e84a50c79 0x19f432085110c5d 0x141c28a86068cfb 0x18bc28485fa8d03) (w 0x19c418346818d02 0x141428485fe8ce3 0x181c28986408d07 0xf742ee46838d06)))) (q (q (q (w 0x1a1e0ab81988d0b 0x1172344c1eb0011 0xbfa345c2a50866 0x7fc280468d8586) (w 0x13cc128853a8d1f 0xb7c25f42518ab6 0xa9c1c44691898a 0x110c21646938542)) (q (w 0x1a362ab868c8d2b 0x156c34bc4430a41 0xec24146998a0a 0x7d40f6469b8356) (w 0x1a7e111811c8d3b 0x104a350c3270825 0x99c2eb46a38662 0x35c06c800884cf))) (q (q (w 0x9d42b685808d4b 0xa4417f46a78aea 0x1aae0c582728d53 0x372356c2290d3d) (w 0x9f206ec0df000e 0xf942ec40df8636 0x189428485f88d5f 0x175428a85da8d63)) (q (w 0x1ad60af81aa8d67 0x85235bc1b504e5 0x141c31c46b9826e 0x6d408e46bb8c4e) (w 0x1afe2be82748d7b 0x1b0630585070c2d 0x1b0e2ed85070bcd 0x1754362c5090bcd))))) (q (q (q (q (w 0x178c25085d88d8f 0x4542b685748d93 0x15d61f485588adb 0x912365c1bb0d79) (w 0x22366c247007a 0x5ac24146cf82d2 0x142431c46d18a66 0x107c23f46d38bfa)) (q (w 0x1b5e1f585588dab 0x18e236cc343077d 0x18e236dc55f0ab6 0x179236ec5610aca) (w 0x113c21e46df8686 0x72413946e1825e 0xbfc01d80628dc7 0xb5c13e46e5860a))) (q (q (w 0x1b9e18d841105fe 0x10e16b80dd0085 0x1ba62e982690bad 0x1782375c3e30bb5) (w 0x1762376c5e3093a 0x1782377c5df0956 0x1b7a378c5d9094e 0x6140d346df8a62)) (q (w 0x1bce19381b90986 0x1bd6377844b0d91 0x1bde2f284190bc1 0x1be602f81690355) (w 0x1172348c1b90d21 0x1bee26184bf0552 0x1bf6252849f0c85 0x4ac37fc1bb0359)))) (q (q (q (w 0x18d42b1864a8e03 0x76c12246dd8dba 0xab4262470384b2 0xb5419f4705854e) (w 0x1c1e1828307054e 0x1c2632184a90be1 0x1c24251849d0bdd 0x17ac25486328bdf)) (q (w 0x1c261e585c88bd7 0x1c2e191844d0565 0x1c360c0818f0905 0xcfa387c2df0935) (w 0x147a388c27904f6 0x55c11b471389de 0x46c117471584aa 0xe5428f4717822e))) (q (q (w 0x1c6e0eb82348e33 0x126238ec48908d1 0x1c7e26284bf05be 0x51c09f4721829e) (w 0x1c961cd851e8e47 0x992393c4890a71 0x1224235472983f6 0x1cb62a286968e57)) (q (w 0x1cbe0fa81fb048d 0x82a398c2550a7d 0x672399c12703ae 0x1cd62a9854f02ae) (w 0x15c42b3c5910acd 0x5540ac81150002 0x1cde220851c82ab 0x14f239cc4ef0bcd)))))) (q (q (q (q (q (w 0x122429f473b84aa 0x1cfe00b83048e7b 0x5da3a0c4ef099d 0x93c29e474382fe) (w 0x1d1e191827c8e8b 0x12123a4c1270339 0x12123a5c03d007e 0x66a3a6c0390076)) (q (w 0x75c102474f824e 0x1cd609387348ea3 0x1d4e0c081870355 0x160a3aac1450355) (w 0xc9c20645838b22 0x1d6622085208eaf 0x1cb2157c2af00f1 0x54c235472d8a96))) (q (q (w 0xa1c1ce827c8eb7 0xe223aec38b070a 0xe223afc3a3050e 0xd541ab840d05ea) (w 0x1d863af875d04fa 0xc1a0a0c1470281 0xa1c13e47638522 0x1d9e221851c8ecb)) (q (w 0xbfa3b4c35d04f9 0x53422e476b850e 0x9f23b6c4bd0986 0xe2a3b7c39d0746) (w 0xc9c26147718526 0x1dd61d8827c8ee7 0xe223bbc4870a71 0xd5c13e47798ede)))) (q (q (q (w 0x14b40ff84fe8ef7 0x1dfe277851c8efb 0x10aa3c0c0550331 0x75c2674783824e) (w 0x14b40a7845a8f0b 0x153c2a5842c8f0f 0x37e19080de8f13 0x1aae387818f0d55)) (q (w 0x8523c5c32705fd 0x7ec13941418282 0x42b3857c8f1b 0x8400e856784ea) (w 0x2f405f80970126 0x98c075401d81f2 0x52c1174047808e 0xcc413e409384e6))) (q (q (w 0x15f60f38214812f 0x1e3e20982dd081d 0x1e4613b827b076e 0x9320cdc1b30335) (w 0x1a9c08a479383ce 0x1e56093820a8d4f 0xa6a3cbc3cb0a7d 0x9ec1eb47998546)) (q (w 0xc641fc43d587aa 0x1e6e1b184e287af 0x223cec14f0a59 0x1c923cfc0af0162) (w 0x79c27547258a12 0x85c36547a18a62 0x44419784108f47 0x1e9e28185548f4b))))) (q (q (q (q (w 0xf743d4c55f0aa9 0xadc15e85668f57 0xaa4150843c857b 0x103c083833a8acf) (w 0x1eb613d8279081a 0x119a3d7c2e30931 0x1e2a233c49d0912 0x112c262478b87d6)) (q (w 0xecc1d7827c8f63 0x1dd61d68774875f 0x1eba04bc32d012d 0x1ece26284bd0316) (w 0x9f23dac2bb08d9 0x1ede38284bf0926 0x9123dcc52f069d 0x14823ddc1f90402))) (q (q (w 0x14c42ac47bd8736 0x1dc00680248f7f 0xa441c547c180f2 0xf1c1e047c387da) (w 0x1d563aa81ae8f8b 0x1f1e18280110dc9 0x15523e4c4af0aa9 0x79c27247cb8a0a)) (q (w 0x13ac0fc85008f9b 0xc4417747cf89c6 0x1f4e247811c8fa3 0x10e23eac3c907e9) (w 0x1f6609887d7889e 0xfd23edc6e90aa9 0xf1c1fa47dd8736 0x1f86141836e8fbf)))) (q (q (q (w 0xe1a3f1c18502e1 0x160413a47e5853a 0x126c09987d68b03 0x14bc2ac4133823a) (w 0x1f9e18483f68faf 0x1a223f4c4b50a59 0x1c0b847eb82de 0x95406782348fdb)) (q (w 0xe0c00b8384846b 0xc0c00982fe8fdf 0xe0a3f9c3270fe3 0x14e23fac7ef053a) (w 0x1fc414f47f789da 0x1fac0b847f985fe 0x1ff61d287868ff7 0xfca3ffc3a50819))) (q (q (w 0xf741de4801861e 0xb8c16f840c9007 0x201e0a38438900b 0x4c421c480988a6) (w 0x6414d480b88a6 0x203e21b880d8872 0x19ae21b866b087d 0x200a408c44b0a59)) (q (w 0x3341df4803878e 0x1ee03d83be9027 0x37c40ac2c10ff1 0x19642aa481784fa) (w 0x9d62bf82749033 0x110c28285610a35 0x15fe1d287f48a37 0x10a240dc3c707ed))))))) (q (q (q (q (q (q (w 0x33c1e044298506 0x207e1ce87f4903b 0x11fc23e80410595 0x208e0e4811c9043) (w 0x2096208835d0825 0x209e11d818102e1 0xe0a3abc3eb0ead 0x112c25e48298522)) (q (w 0x20b62ae85549057 0x1b52354c3ed0d51 0xfa43ff46d58a5e 0x1c2e144870a8fff) (w 0x1d7a3b8c3ed0ee1 0x158c392475f87d2 0x1fce1f587f28e4b 0x19ea3e2c3dd0f89))) (q (q (w 0x15941eb467b8aca 0x1eb61e787ac87af 0x1f7a021c3d10085 0x15941f9482f87ba) (w 0x20ce1ee83be9063 0x1552373c2770dcd 0x15ac00048358a2a 0x62b480008ad7)) (q (w 0x4522b4c5710229 0x16442c341158ae6 0x15ce2c885768ae3 0x15aa000c58f0001) (w 0x161413a456b8b0a 0x15de2bd857884eb 0x1c522bcc1490d15 0xb94021426984d2)))) (q (q (q (w 0x15ee1f4875c8087 0x1d822c2c55f105d 0xf8c36c458787d6 0x164616b840c8b1f) (w 0xd32345c13b03d9 0x1b660478009052e 0x131238ac4a50aa9 0x12640c5811708ba)) (q (w 0xef23b0c76d0ebb 0xb8c26148378576 0x5d241dc2711073 0x2240a0483d807a) (w 0x6040ba483f800a 0x234420c24d048e 0xd5c3cd4843800e 0x13941ac84ea8f37))) (q (q (w 0x211e15d8466908b 0xb32424c4a70aa9 0xc1417f884b8076 0x13140c58498909b) (w 0x105c233484f897a 0x1e5e12a879690a3 0x9ca429c4f51021 0x23c1a6485584c6)) (q (w 0x216628084e690af 0xf4419781070821 0x2176111882290b7 0x14242aa485f8452) (w 0x218e22587b290c3 0xe2a432c4890f2d 0xa5c1c548678692 0x21ae1d6885290d3))))) (q (q (q (q (w 0x1db2436c3fd0ab1 0x105c266486f8eee 0x21ce287855490e3 0x47243ac4190851) (w 0x21e611288778456 0x14e243dc3db0ab1 0x11961de84cd08ca 0x10a21dfc0cf077d)) (q (w 0xa7c1824429894a 0x21f6166803b0006 0x21fe24281850935 0x22440c4a10aa9) (w 0x140c38948838022 0x122c13a858c910b 0x13bc28d417d82fa 0x1636244853a8917))) (q (q (w 0x221e25382bb05d9 0xaf239dc3cb0e75 0x29e1428281014e 0xa060e4825b04e5) (w 0x1552142c3430999 0x112c40742bd8a1a 0x20fe047883e9113 0x28a445c3ff0ab1)) (q (w 0x3d403fc0f100fe 0x223e009838a911b 0x14e2448c3410779 0xd041c1489389de) (w 0xd3a44ac3bd04fe 0x225e1c483830112 0x2266145844d086d 0x10da44dc1d104e5)))) (q (q (q (w 0x9dc410489d8516 0x130c15484be913f 0x228e0e884c49143 0x2296297841f0f9d) (w 0x472453c41f08f9 0x2c443448a984c2 0x22ae145838290d3 0x10e2393c4ef0e4d)) (q (w 0x2082456c43f054a 0x107c45388af85ae 0x22ce14b83889163 0x922146c28d04f9) (w 0x22de0b788b581b2 0x22e605680ab0011 0xd3245dc0970821 0x156245ec2cb000e))) (q (q (w 0x23c42148bf8a66 0x96c0b282489087 0x22ec1ce840e9183 0xa8444b48c387d2) (w 0xa2c44b48c584f2 0x113442748c784f2 0xaec17748c984ee 0x23361e683f69197)) (q (w 0x4f2467c30f07ed 0x234621c84370032 0x7ce10a81f503e5 0x11f2337c3550cdd) (w 0x115413e48d3891a 0xea41cf827c91ab 0x2276228889c91af 0x1df2459c0b11165)))))) (q (q (q (q (q (w 0x112c40888d986c6 0xd7416e865491b7 0x9e422a877c8cab 0x237e24684bc91bb) (w 0x7c2470c14b0239 0x238e12282490116 0x239613c82a90ef9 0x1ffa409c3c51025)) (q (w 0x13fa473c2d505ae 0x472474c45b0232 0x25c46f48eb83b6 0x23b618484c291bf) (w 0x22a2477c80911a1 0x12243fb48a984c6 0x23ce0f3824691e3 0x23d627b81e109cd))) (q (q (w 0x215e271885709c9 0x10da47bc41f1139 0xd0c1b548f98522 0x23f6160827c91f7) (w 0x19b6149866d0711 0x2247fc059060d 0xafa02dc05b00b2 0x91a15fc6bf0b06)) (q (w 0xa1c44b4583810e 0xe4181490184f2 0x241616384851207 0x1f0a469c2c111a5) (w 0x13bc29e4907815e 0x1114091842a9213 0xfcc25985388247 0xd1c13e444589de)))) (q (q (q (w 0x242e008813c8967 0x1da2486c4f70239 0x2bc1c2476985ae 0x13d4271490f8692) (w 0x12f2489c3451223 0xc7422586a905b2 0x245e16082fe922b 0x213a3a3c31d0e8d)) (q (w 0x246613e832308aa 0x472191c3230ed5 0x9dc40a476b839a 0x14c4043869c902b) (w 0x131248dc38509d2 0x212c182491d8296 0x2132425c2910d52 0x248613b891f850e))) (q (q (w 0x9ca3aec2d90eb9 0x248e0e484c3031e 0x1dea3aec75d0ed9 0x112c47c492585ae) (w 0x24a61aa834e924f 0xfb41c480891051 0x2143e1492b8522 0xab4335492d811a)) (q (w 0x51409e492f886e 0x24ce1a1836c9263 0xe0a49ac67d0aa9 0x91a49bc2870692) (w 0x9fc1b849398d12 0x24f6151884c9277 0x163a49fc36304f9 0xd0c1de4941819e))))) (q (q (q (q (w 0x25160e4876a9287 0x251e13e82e30979 0x10da4a4c0150165 0xc6c3ba494b8896) (w 0x253e18c88cc929b 0xfca29dc5470a75 0x151c38949518632 0x112429049538a9a)) (q (w 0x21e24aac54d0a8e 0x107c335495784b6 0x54044800892b3 0x25760b5824c92b7) (w 0x12124afc39b0b09 0xd543384961883e 0x258e3b882930712 0xfe21ebc39b07ad))) (q (q (w 0xc0a1efc39307be 0x1740d543f980be 0xf441e7827c92cb 0x9324b4c40d12cf) (w 0x24c24b5c24903ee 0x21320d1c0110346 0x138a498c4c305b2 0x9224b6c35f06aa)) (q (w 0x107c4b6496f82d6 0x25ce0dc81aa92e3 0xd324bac05f060d 0x50c0d7497786aa) (w 0x4bc08e47558eaa 0x25ee1f6855892f3 0x1d0e0d68743035d 0x1dd24bec177034d)))) (q (q (q (w 0x6b24bfc3ad11be 0x4bc21c4981838a 0x130c23985589307 0x23b624388ec930b) (w 0xb2a4c3c2d50599 0x2626242847f05b2 0x91a42ac1c710a9 0xac43e0498b83d6)) (q (w 0x50a03cc07902a2 0x107c43f41518292 0x13dc272487f914e 0xf84418498d83c2) (w 0x4bc0d34831861e 0x96c12c811c931f 0x92404582449323 0x2656171876c9327))) (q (q (w 0x9a2499c50d1265 0xaec1e04997819e 0x266e114811c9333 0x140da81c700c5) (w 0x3f42df499d800e 0x267e0ab846881fb 0x1e1a46cc8d90a59 0xe22474c77d11d2)) (q (w 0x224d0c38312b6 0x6e437d49a3801e 0xb5419c49a5822e 0x26a60438008934f) (w 0x13ac27181f903d9 0x261e4c383049357 0x19be182866f0711 0x1d524d6c44b02a1)))))))) (q (q (q (q (q (q (q (w 0xc1418182910082 0x10fc0a4813c935f 0x123c39449b1886e 0x1dc41aa83889367) (w 0x154c10449b58526 0x1f8c23e49b78a96 0xa4421f47e3890a 0x26ee09389b69373)) (q (w 0x1f5a4dec2911361 0x6cc2cb49bf87b6 0x270e16e833e9383 0xa443b1866f0f85) (w 0xab415283888cdf 0x44009843e938b 0x27261dc8384938f 0x247e13b8693123d))) (q (q (w 0x37a4e5c44b0871 0x273e20989cd879e 0xb324e8c0a90411 0xb5c16649d388ee) (w 0x275e22a84bc93ab 0x276623f82d90909 0x138c2ac837310ad 0x1542ca49db92da)) (q (w 0x9ac2ea49dd8bb2 0x27864b6885693bf 0x17724f1c48f08fd 0xfc16586d70f8a) (w 0x121415a8249019a 0x5944ec847f031e 0x1a743ce81f5023a 0x138c4ed84e5011e)))) (q (q (q (w 0x104c07383d88f8b 0x14c43e249db881a 0x69c0c0817693cb 0x99e13385d493cf) (w 0x99a4f4c4ef0e75 0x43c139821d04b6 0x27ae1148223023a 0xe142ed86df099d)) (q (w 0x17940f88739011e 0x90c2ab853103a6 0x20ca4f6c54d0492 0x24ac2ed83cb0dbe) (w 0xdc00480651326 0x6ac0d380110286 0x151c1fb49ef819a 0x27bc4f649f18aa6))) (q (q (w 0x27b60ae85dd0b7e 0x6ac0d380371105 0x40406589ec9107 0x96c13980c30216) (w 0x8b4111821d023a 0x174a4f5c9eb0452 0x27ac10e89df93be 0x1af24f5c21d04ce)) (q (w 0x27ac35ec2290446 0x90c29881f093d7 0x27ac4ef49ed8492 0x264c44149eb843a) (w 0x27ce0ae89ef8492 0xd5c1a749f5823a 0x27e60ae811c93ef 0x232a4fdc7670bbd))))) (q (q (q (q (w 0xf2c39e49fd8626 0x176c36f83bc93ff 0x14c437b842a9403 0x10ae2a8854d0a66) (w 0x1794501c7390a39 0x15342a381e7140b 0x151c28e4a078bce 0x13942f24a098a9a)) (q (w 0x282427687391417 0x281e2f38443140e 0x1d9e2a685470ecd 0x14e2504c1b91105) (w 0x15444fe4a0d8796 0x83412149fd8aa6 0x21143474a0f834e 0x6041234a1189ca))) (q (q (w 0xc441fb4a13849a 0x154418888ca942b 0x22b414d4a178aa6 0x286e20f843e9433) (w 0x69a50ec1fb0489 0xd3250fc14b028e 0x5843a14a2186ae 0x13bc3b34a23835e)) (q (w 0x28760fa8a1c8ecf 0x289618883190c41 0xa0c2a9855105e1 0x28a624786fa944f) (w 0x13124e2c9c508b9 0xcf41924a2b812e 0xcf61cd867a864b 0x19ee2b6858b0835)))) (q (q (q (w 0xf4420882e101e9 0x28be09a8214945b 0x23e2518c5331311 0x2722519c92b0a56) (w 0x272613b827b069e 0x147a4c5c5311315 0x254a51ac54d0a8e 0xe3428f4a378736)) (q (w 0x103c3c783d89473 0x254e1ca89529477 0x27b24fec05513f9 0x169a51ec243010e) (w 0x77c1214a3f93d6 0x6d40dd811d04b2 0x8f450f4a418342 0x206e18c881a9487))) (q (q (w 0x2872518c16b1461 0x5ac2424a458aae 0x292615d846a948f 0x287c08e4a4b8aa2) (w 0x9dc13c83d8949b 0x1c261e38708949f 0x29461cd87391469 0x2842529c5e70bca)) (q (w 0x295600380050d12 0x178438f858d0bc5 0x179439c8a1f02d6 0x11a22c6c14f0a8e) (w 0x122429d4a57882e 0xccc52784148a77 0x19414d879907de 0x10f427382fd0692)))))) (q (q (q (q (q (w 0xbf600380050ab2 0x13b417e842114a9 0x178438f85e30a76 0x97450f81ad02d6) (w 0x1a240a781471486 0x96408e822b0b1a 0x277c139824f04b6 0x139a17ec007000a)) (q (w 0x14ee4c58531011a 0x104c3c788c50675 0x176c2ef83e91256 0x17741c683950886) (w 0x1ce4392851f0a3a 0x7fc2f3853b0bca 0x9640e181c1044a 0x12242f041df83be))) (q (q (w 0x15342a381de8b1b 0x4740e185e3147e 0xbf42ea81b50376 0xf1439341df93be) (w 0x103a17ec5470822 0x1c7a392c3c5071a 0x28423ccc1a702d6 0x290e244855114ae)) (q (w 0x176c52ac3e90bb9 0x1c9c4a983c714af 0x151c2ac8a430bca 0x28e42074a438bce) (w 0x290a52cc54d0a8e 0x54c51f822503ea 0x6d40dd811d0bc2 0x290e4ef81c30bc6)))) (q (q (q (w 0x1ce439383c514b1 0x290c2ab85310bca 0x179c2f0833d0bba 0x6d40dd811d044a) (w 0x7042ca81c30bc6 0x151c2a98a3f13be 0xe143f780b29487 0x10142ed89f714b7)) (q (w 0x1ce417e895314b2 0x291412285310bca 0x178419e85dd1486 0x77c51f80bb0aa6) (w 0x70c2f181c10b2a 0x96411285e703ea 0x277c0da81bb023a 0x19e4299824483bf))) (q (q (w 0x65411881f503be 0x6d40dd811d04b2 0x4e40d641df93be 0x27fc2f042fd938e) (w 0x69c127854702d6 0x53c3cc85e3028e 0x96408e85bf028e 0x77c139825b04ba)) (q (w 0x109421c41df93be 0x9f24a9c5330a62 0xcda4ffc32f0666 0x28fe16f82a9096a) (w 0x290e00780150359 0x29660df81b90239 0x120c240852f0845 0x46c29989f494bb))))) (q (q (q (q (w 0x297e0c7818b022e 0x12942e981370bbd 0x5844f14a618952 0x29961e3853c94c7) (w 0x145c2ed86c30ced 0x19de13d83388a2f 0x287c0d6803902ed 0x299e0a58147022e)) (q (w 0x232613c80971191 0x232a534c44b097d 0x25c2064a6b87ca 0x13461a184d094db) (w 0x36a537c9dd0331 0x914123803d0a76 0x112c2ef4a7183c2 0x103c1b18a3a94e7))) (q (q (w 0xfa42bf4a3b8aae 0x1cee39d85d68aff 0xa7253ac3eb117d 0x29de1a78897000a) (w 0x177a53cc8d712ed 0x178c364849f0f86 0xab4151866094f7 0x7b400387e294fb)) (q (w 0x47453fc131025e 0x138c27584f70fd6 0x25da540c41f0a5e 0x1bac1b54a83811e) (w 0x47409885d50a2a 0xd0454184e509ee 0x107c4ec838d1502 0xb0445384910bb6)))) (q (q (q (w 0x2a0e297897104fa 0x10e24f0c52f13c1 0x107c4f085251506 0xa2414a829104fe) (w 0x2a0e404811c93c3 0x215a542c41f09ee 0x21fc297841f04f6 0x20440478009058e)) (q (w 0x14bc4f08a8509ca 0x278614a8291083e 0x229c00482c10965 0x14bc4f0818502ce) (w 0x22259c289052a 0x2764163827d068e 0x107c29784b3090a 0x10e2259c289052a))) (q (q (w 0x1244540811d08a6 0x9f44ec82c1114e 0x12cc27184f509ee 0xa2414a841f0a5e) (w 0x3cc50685be8967 0x13b42808201011a 0x1f3c1a6808310ae 0x158424382e305ce)) (q (w 0x234c16085e3114e 0x179c20f852f04f6 0x17741c8836a91a7 0xb1c297887f0eae) (w 0xd041a386eb0012 0x14bc4b8879b0bb6 0x29fc21c436b883e 0x6143f5811d089e))))))) (q (q (q (q (q (q (w 0x14bc453848510fe 0x8d42df49e1883e 0x5c4413818301e6 0x209e13385d703a6) (w 0x296408e844f0981 0x130623a882714c6 0xf1c260877708fd 0xb1c2ad87570bba)) (q (w 0x63c07985be8983 0x121c24d87970322 0x209e22f88d08eef 0x6b2506c11702c2) (w 0x5c40978439029a 0x1ddc36a8a0d023a 0x7a404585d70982 0xbd416380090d12))) (q (q (w 0xd9c2ad89e105f6 0xdac27184ed09f2 0x9f43cd8971108a 0x12cc2f386c311a6) (w 0x14bc14882950512 0x1f3a14ac27f083e 0x14bc165827b0db2 0xdae20f82950082)) (q (w 0x12ce14d80050699 0x130614b83490011 0x2114260889f0965 0x11d4020836b09d6) (w 0xdae14a841f0a5e 0x9e414588bd0f9d 0x14bc1b589d9052a 0x79c46846d9883e)))) (q (q (q (w 0x117c3bb85d714be 0x1e6c23f811d13c6 0x14bc4ec827d108a 0x227e2f3855b083e) (w 0x1b1c2e989df0f91 0x113c21c8131025e 0x156c44f81170936 0xd1427184f906ce)) (q (w 0xf94001803f0536 0x276436c827d0596 0x107c297836b08fe 0xdae2f382950bb2) (w 0xd1427184f913c1 0x107c297827b108a 0x23440ee8a108db3 0x10e23e4c11908be))) (q (q (w 0x13940f68131029e 0x12343e48501023a 0x5bc14d86d904fa 0xa54001800702da) (w 0xdac24288a7030a 0x1f3a098c41f0a5e 0x107c14b84c10db2 0x1f3a0b7c52f06d6)) (q (w 0x1b6620f852f0966 0x12dc0f081ad02e1 0x229c0c2887f0266 0x211413d89c7090a) (w 0x10cc36c841f0a5e 0x4c40b7880f0536 0x4c61b58295083e 0x9e4145868f10ad))))) (q (q (q (q (w 0x4c620f852f0262 0x229c24281851505 0x107c2978277117a 0x4c427b84f5052a) (w 0x13d414a84c10966 0x4bc3fd416f8262 0x47422984390032 0x19921b5c131083e)) (q (w 0x199621c88d10032 0xdac08b81610a4e 0x13dc27a827d13b2 0x107c29784eb0262) (w 0x178c364882c86d7 0x14bc08b866514c6 0x14545418295083e 0x1a240f485d504ce))) (q (q (w 0xa3c2ed86af0012 0x13ac1b584510516 0x107c29784f702de 0x1f120b7c131052a) (w 0x107c1b5c4e503ba 0x9ec16546658a5e 0x138c51187e30966 0x279236cc41f0a5e)) (q (w 0x199408e86d903ce 0x271c00c880f08a6 0x13040478009051e 0x14bc0b784e309ca) (w 0x5be0988295083e 0x14b41bf84510535 0xc2718a790ab2 0x5bc0b389d9000e)))) (q (q (q (w 0xa5420f852f0262 0x9f410688ac851f 0x276414784f508a7 0x774405811d02ce) (w 0x107c297813102de 0x23bc52f811c851f 0x276413e84511012 0x13dc0f687eb08fe)) (q (w 0xc20f852f09ea 0xa3c098816f000e 0x107c297828f0f8a 0xa2c45e428f8262) (w 0xa5424289d904fa 0x14bc147884509d6 0x59c5414295883e 0xa3c27284f7052a))) (q (q (w 0x107c297813102de 0x1234226827c8263 0x117c13b887e82df 0x139442284f702de) (w 0x229c4d8811d03ba 0xc020816d02ce 0x107c21f81490a5e 0x5c20b3c1310cc2)) (q (w 0x23c0f080090272 0x46c0ff84e309ca 0x59c098841f087e 0x149c28041718a5e) (w 0x4c4330817106b2 0xa563458008851f 0xa3c27244c1811e 0x59429781670982)))))) (q (q (q (q (q (w 0x10fc0a48171023a 0xa3e0988661083e 0xa5400281e91361 0xa3c2754295887e) (w 0x4740b08165052a 0x524297816702e2 0x4c4330841f087e 0x4dc52f81ec82cf)) (q (w 0x27740cd41718236 0x1d3416380750b2a 0x10fc08f82950dd2 0x107c0b384850262) (w 0x66e2e984a30a5e 0x175436389df0409 0x74c0b8819b03ce 0xaa4158850109ca))) (q (q (w 0x52408f845f04f2 0x178c0988661087e 0x126c0c8818b0236 0x107c0b3847f13b2) (w 0x13d43e2419b8a5e 0x4c4330845104fa 0x107c297816713b2 0xa5401f8776851f)) (q (w 0xd6c14781e70bae 0x1e6c42284e302e2 0x66c228827d09ea 0x178c24d855d0236) (w 0x11fc098843f0cc2 0x14bc0b3848513b2 0x7d44224171883e 0x5c44f1816f023a)))) (q (q (q (w 0x4c4330843f0292 0x14bc20f816708fe 0x4740f1884482e3 0x10fc0a489e302de) (w 0x59c23f81310cc2 0x66e0b8852f083e 0xa3e13c84f512b1 0x1f3c14ac45104f9)) (q (w 0x198404784e3051e 0x14bc0b389d90262 0x5c60cd8171083e 0x1144280811b0935) (w 0x5c4272884504fa 0x59c23f89d90336 0x14bc20f81310cc2 0x8400f86a68263))) (q (q (w 0x862af8a64803f 0x1fe414f82d71099 0xe542d641678aae 0xe542d541718c2e) (w 0xaa422f419b8c0e 0x13061188266851f 0x69a2d5c18f0df5 0x9cc1c282110302)) (q (w 0x176c10b811d036a 0xd5c10f85e7072a 0x1e3c26085a704fa 0x293a332c38d081e) (w 0x9cc10b811d04c6 0x1a9e10b811c8d17 0x103c332868b036a 0x179a332c4c1071a))))) (q (q (q (q (w 0x176c1ca868b843e 0x130433283e90b4e 0xe441ca85b28ccb 0x16f41c986388b67) (w 0xe6c2d845b38b66 0xe6c2d345b18c4e 0x87c2f385dd0db3 0x86c26086650eef)) (q (w 0x9ec19d46658982 0x16c431747c984f2 0xf241df45b18b66 0x1fae05780088b67) (w 0x1fee1c182a50fe9 0x202e261818f0239 0x1a2a44fc039034d 0x24242f348bd8736))) (q (q (w 0x14bc43285e091a7 0x9542a388d30bca 0x4dc37d48658796 0x45c0c0818f034e) (w 0x1bcc0af806491a7 0x22cc09b81ad034e 0x121c3cb48ef87d2 0x21942f188ef134a)) (q (w 0x16fc088838d0ab2 0x86c08e82710212 0xe542ed83e9042e 0x1ddc2d3821f0bce) (w 0x1ba42a384c10cca 0x16fa332c9eb0462 0x42c0808595129e 0x17c4d7477781ee)))) (q (q (q (w 0x1a6e0b6869a90cb 0x1a8a44fc89f0359 0x29ca477c277075e 0x253e2ea86c70a26) (w 0x26be193833513b9 0x17924f0c2250239 0x28362ef89e58262 0x1c7a3e2c52f0f89)) (q (w 0x5745074a1188ae 0x283e10d8217023a 0x472511c9790841 0x37a532c1c70396) (w 0x104a539c411073a 0x12a43434a798ede 0x27de04689f68d0f 0x2302453c52f114d))) (q (q (w 0x14bc4b848c18a66 0x1d8e1f6876292e3 0x22da414c3ed1051 0xfb419148b78a66) (w 0x2636298898c8647 0x24224dac3ed1369 0x157439e49098ab6 0x24ce1f189328e7b)) (q (w 0x2312517c0b1145d 0xfb433648c5854e 0x24061f689008cdb 0x23ea091c5090245) (w 0x159446748fb8a1a 0x1b9e13d86e6919f 0x212a442c55b1109 0xc432484b87da))))))))) (q (q (q (q (q (q (q (q (w 0x247e1f6891e90cb 0x21fa337c3ed0cdd 0x45c514487f8a5e 0x1c6628a87189453) (w 0x1e9a508c1171421 0xfac40b4a7f8ab6 0x2a062ae8538902f 0x22c2440c5651101)) (q (w 0xf8c1e148b18a5e 0x2a161ee83f69507 0x1dda543c49d1059 0x153c22245658aca) (w 0x1dde1ee83f4888b 0x19e033800300d1 0x1a605a8005016d 0x24da05ac3e311f5))) (q (q (w 0xea448040b787da 0x233e1f088ce8753 0x267a29dc1eb0a75 0xfac37348fb8952) (w 0x1c9e2b087268dcf 0x1ed2432c3ed10c9 0xf8444047b5894e 0x21261f288489103)) (q (w 0x258a466c55f1199 0x142c38a493787da 0xf8e1f1894292c7 0x1392222c5430889) (w 0x223a4a1c8450a02 0x107c406488f801e 0x10cc0a8480d8cc2 0x6140bb499f8032)))) (q (q (q (w 0x179a544c1a7113e 0x151c10f8a8b8a42 0x110426086650a9a 0x2a3e10d86a6951b) (w 0x2a342624a91891e 0x126254ac3091527 0x9544844a9784ee 0x2a6e16a82ca9533)) (q (w 0x6ac0c2821f0df5 0x2a760d681370e02 0x2a740278a95144d 0x130411886e9151e) (w 0x9cc03884c2944f 0x227c0c0818500ca 0x177c54ac137034e 0x2a3c54e85d9144e))) (q (q (w 0x289e26082310dd2 0x130c21282f9087d 0x8540b0818503d2 0x13a254fc137034e) (w 0x13b439c85e5068e 0xc9c3a385dd0a2e 0x83454985e70a8e 0x1bec24784211512)) (q (w 0x289c02f8009153e 0x2a3c54e821b0bb6 0x145e26082310dd2 0x1d1c1c583551341) (w 0x123c2628a8905f2 0x2454f86fb138a 0x228a513c05f07da 0xe22549c071151a))))) (q (q (q (q (w 0xfa43b78331053a 0x1ce42ab8a0a953f 0xce428f869309da 0x2a4c54684c5153e) (w 0x10845448273041a 0x1bec247818f0926 0x179c332854d0a8e 0x2a3c54e8517144e)) (q (w 0x8c426086e90436 0x86c28b8a27152a 0x8c43748a8f153a 0x1d6425f45178982) (w 0x4d43acc1a7030a 0x19942a685470a2e 0x13043748a8f0bce 0x8443ac45178462))) (q (q (w 0x15342a38a8f0a2e 0x8c437484c10cca 0x4ac37d45178bce 0xc9c032412b826e) (w 0x282e54b845c8eb3 0x145e260821f0a2d 0x13aa513c21f0981 0x8c43744a8d811a)) (q (w 0x2a5623c84249527 0x2a5e21c88ad08bd 0x58420b871d0bc1 0x85c2f1811d152e) (w 0x15440d381530436 0x2a7e51385170982 0x178c2f386970bbd 0x145c332854d0a8e)))) (q (q (q (w 0x199654f8517944e 0x1f862a9854d0fc1 0x130433281370a2d 0x199639c85e48a2f) (w 0x9ec1ab833b0819 0x145c5494a2784f2 0x2a7e1e289088a2f 0x2a862ce83130c35)) (q (w 0x22541c3431505 0x176a551c06100be 0x1e8c5494aa59266 0x126a260c4c10a2e) (w 0x10fa28bc47f13b2 0x13e42744a199432 0x2a9e27684e89527 0x294c03887590bb9))) (q (q (w 0x177c2158441098a 0xdc298811f026e 0x283c4fa81a70022 0x86c2d3815d153a) (w 0x2a3c10b826f043e 0x13042eb81c313d6 0x1d6620185588857 0x283e299816b13dd)) (q (w 0x27d40ff853b14a5 0x57443c871f029e 0x283c4f585a71326 0x2a760e184c10bae) (w 0x2a74004816913dd 0x2a7626085d70386 0x15c2ec8a170b29 0x13c26085d70df2)))))) (q (q (q (q (q (w 0x1c5c4d681a6942f 0x14c452949ad82ba 0x192529c4c10bae 0x1c421b8a1705f2) (w 0x131411581430356 0x21e40ae89ad034e 0x2a74298842514a6 0x283c2f089eb0b4e)) (q (w 0x70c26085d704de 0x28244f64a178bba 0x2826002811b02ba 0x1c7c2f384410f79) (w 0x151c50b8a0910f2 0x283c4f585a70a9a 0x70c26085d704de 0xd641c247bd8bba))) (q (q (w 0x102c14d827d0fd2 0x109421b88c9064e 0x50c25f84c50d22 0x69c4d685570a62) (w 0x57438b8a0913ea 0x1a46507811b022e 0x151c4d6c5311409 0x179c26085d70a9a)) (q (w 0x15342a38a04942f 0x7fc50b8a710bce 0x1c7c220814f023a 0x1a4443c8109141e) (w 0x10ac4f5826f0f7a 0x1a460e184c10bae 0x77c502c281151d 0x2a7604280da942f)))) (q (q (q (w 0x15342a389ad0ab1 0x179c1f484c10bae 0x1a443c871f0882 0x9bc50789eb0d22) (w 0x285c21587bd0386 0x2ca3dec4c10bae 0x5745048a3d010a 0x9bc21587bd0236)) (q (w 0x175c50b869113d6 0x5840d3442b8982 0xcac19381128d23 0x10ac10f89de8f7b) (w 0x1c0c41e8246935b 0x277a504c2590236 0x177250bc42b042e 0x17942d385e714a2))) (q (q (w 0x86c08e4a51935a 0x285e50b89449553 0x2422555c471097d 0x16fc2f28aad8796) (w 0x22fa558c5e7155f 0x28143744ab387d2 0x277a55ac42b13be 0x91255bc42b151e)) (q (w 0x1d642614ab98a62 0x17942208a029577 0x151c55d8531097e 0x280e2f386e90a9a) (w 0x179455dc7390a71 0x2afe2a38531157b 0x2afc12281e71579 0x280c24381850796))))) (q (q (q (q (w 0x1ba42a381090b7e 0x2ad41378a1713be 0x280e4d6842b156e 0x91c1a080cd1065) (w 0x13b452881e709ce 0x10ac4ef86e9146a 0x179c2ee839b078e 0x177452985a7135a)) (q (w 0x27ac13785a71406 0x1dba215cab5135a 0xe543f0483387a2 0x26b61c6851a8fc3) (w 0x125624a804b0325 0x59a501c00501b5 0x285e1f5840d070a 0x13fa51ac137152d))) (q (q (w 0x13bc32444ff86b2 0xc6407b89f094a3 0x4242ee81050b2a 0x178c13381df0b7e) (w 0x4242ee83c70856 0xc6613381df0b7e 0xc623adc5510eb5 0x1cac2f049f18796)) (q (w 0x36a395c15302d6 0x294e4c98249007e 0x178c4ef85510e56 0xc64071824f0856) (w 0x2802395c2b504ce 0x2ad61338a018aa6 0x151c55a88e71579 0x122429882b513e2)))) (q (q (q (w 0x99c39585330bc2 0x280255bc42b0bc6 0xc00380b30b0e 0x14cc55b82c9059a) (w 0x43c4f882b50e56 0x17ea2c3c26703be 0x151c55e419b8336 0x1784244853113e2)) (q (w 0x10ac2f182670a66 0x1d8c4e380088e57 0x280621587fd1466 0x154c2a6893b060d) (w 0x154c2a683709277 0x57424a4ab78152 0xbfc18d827110f2 0x24ec02f8ab704fe))) (q (q (w 0xc6407186df0152 0x10ac29985570b0e 0x169c4ef824f0e56 0x17540ef8111021e) (w 0xd8c474449584ce 0x27c42a387f69277 0x178c29985e10912 0x1d8a3fbc2670856)) (q (w 0x1fdc3fe8a0100be 0x277c24a85db0752 0x14c421285870856 0xea639582670a66) (w 0xe0c00880890165 0x9fc0d581a70712 0x9c443c865102ba 0x43c4ef8553074a))))))) (q (q (q (q (q (q (w 0x4442ca85d90626 0x10ac2f1826703be 0xea42ec82bb156a 0x155c29985e10e56) (w 0x296a189c26713e2 0x1b442f043a989b2 0x27d224ac4870912 0xc4c1158271044a)) (q (w 0x99c0ef89df049e 0x1cae15d875a8ca3 0x179c2ed80a90fc1 0x27ba3adc5a70baa) (w 0x9140f087e18d96 0x177c09885e10e56 0x99c0ef810f0eb6 0x19942ac83e913be))) (q (q (w 0x178c2c38495049e 0x1b5c2ec86510856 0x14e413389df0626 0x277c2a38587092a) (w 0x27c421585e304ce 0x77c07b88ce8627 0x27c421585e304ce 0x47224ac3130bba)) (q (w 0x6b40ae812d14e2 0x14ec55180090356 0x277c13386f90a62 0x44c0ae8964825b) (w 0x99c0ef89eb10f2 0x4b4332458793be 0x12542ec858709da 0x93c18c80e30626)))) (q (q (q (w 0x4b64f885470a72 0x4b40e085650225 0x99c0ef89df0aa6 0xc64071842b0bc6) (w 0x1b42096c3130bba 0x1784299816b14a6 0x38c09684870912 0x277c133824f0632)) (q (w 0x77a071c42b0bc6 0x77a096c26704e2 0x14cc4ef89ef04de 0x1cf2096c12d04ce) (w 0x10ac2f183138796 0xc6609685e101c6 0x4242ee83c70e79 0x99c0ef83190b7e))) (q (q (w 0x1784071842b0bc6 0x1cf42f1412d825a 0x5ac2f080e30856 0x38e4ef8267025a) (w 0xf2c071412d878e 0x4b42ee81090b7e 0x392071c26703be 0x2ae2016c02d008a)) (q (w 0x35c121404583ce 0x5fc54740e584ba 0x77e10c811c825b 0x11a210cc53308fd) (w 0x178424485510dee 0x77e11081de8633 0x177a234c6970bc5 0x178c2128a97140e))))) (q (q (q (q (w 0x834022821f0856 0x85c08e825b048a 0x177224ac4c10bae 0xe541cd85db1566) (w 0x125439c851f0b4e 0x179c4f5854d0a8e 0x96c02285e5043e 0x13042eb8217023a)) (q (w 0x103c0888a26892b 0xe1404689f7069e 0x2a5c10682110486 0x176c2ee85df11f2) (w 0xe541cd84410886 0x1ce428f851d071a 0x12542ab8533084a 0x15342a380450bca))) (q (q (w 0x10ac2f189eb0b4e 0x47412d821f0bce 0x125626085d7042e 0x176c1488a4b0bb1) (w 0x177c1ca8441086e 0x122418c851f0a3a 0x14c454a85e509de 0x13042eb854d0a8e)) (q (w 0x10ac2f189eb0b4e 0xc662f081530bce 0xe541cd8a570ab1 0xae423645658b4e) (w 0x15b43e68581082e 0x1ce427884f30bca 0x54c0bc85e70aa2 0x13042eb81650bc2)))) (q (q (q (w 0x14844aa844709da 0x178c2a685470a3e 0x59418c85650856 0x87c2f384c10bae) (w 0x85c08e849513d6 0x28bc3f543198436 0xc6618c80e288db 0x93612680370ea5)) (q (w 0x91224aca59034d 0x24242f3424d849a 0x15963a6867289e3 0x11fe28b818b08fd) (w 0x1c7a2c3c1b30b29 0xe5444246519416 0x1a5e1ca851a8ccb 0x1bde12d82591551))) (q (q (w 0x178a395c3190aa9 0x6ec4c7448b8916 0x128c33c875b8ba6 0x169a3f5c5e30dda) (w 0x9742df80fb0452 0x1fde12d8259023a 0x1fac442c49f0bbd 0x5ac24a47eb8bc6)) (q (w 0x12b425285d30bc2 0x12560a4844f0bbe 0x73424a87e70989 0x47411887f70fd6) (w 0x157c342825b04b2 0x9742df85dd079a 0x1fae14185d8892b 0xf342af86850fcd)))))) (q (q (q (q (q (w 0x17743fb825d0b7e 0x13144a785548fcf 0x1a1437b83190fce 0x4740e684950abe) (w 0x1f9e2ee825b04b2 0x1774342855f0e55 0x1bdc2ea8513092a 0x4c42f047f78bbe)) (q (w 0x17824b2c5e512ab 0x27ae1e681310e7a 0x1fdc4f588730bc9 0x157c24a87e70bc6) (w 0x93c18c86850bba 0x1bdc2ea825d0b7e 0x1f9e1278908892b 0x1fde298884309cd))) (q (q (w 0x8da421c1470239 0x12a431d42378982 0x10642144873895a 0x130434344298a16) (w 0x27c622588d093d7 0x27d6260826b0bed 0x10b23bdc77b0fdd 0x81a216c1270a26)) (q (w 0x18024fbc1d70a1e 0xfda500c5f702ae 0xc40264a078ac6 0x1d42505c0f501de) (w 0x16fa3a8c4c10a1e 0x232c2fc4a27819e 0x1f742db48cb8c02 0x28be21585548fbb)))) (q (q (q (w 0x20b2525c32b0989 0x5940224a578982 0x29c6173849a94b3 0x1e12559c0ad0011) (w 0x13042aa47858686 0x12bc254861e956b 0x2ae600381ec956f 0x139a55ec1c104e5)) (q (w 0x21c1c24abf83ce 0x2b0e0e382729583 0xbc614184ab05e1 0x6f60db81bd0239) (w 0x19ee27784f30cf5 0x65c0cc800b0251 0x15b6129856c8253 0x22126c1690499))) (q (q (w 0x15cc0944ac581ae 0x127452b41298ad2 0x15ce02f81aa8ad3 0x1d0a563c14511a1) (w 0x5bc261474380c2 0x29a40c2871e82df 0x2b2e19a84c29593 0x2b361f583290825)) (q (w 0x2b3e27588450699 0x266a568c86b012d 0x2b4e111827304c6 0x47c0d34ad58202) (w 0x2b6619387b095af 0x206a56ac6bd15a9 0x954189481b8aba 0x2b6e4ff84128627))))) (q (q (q (q (w 0x155256ec31b075d 0x440a84adf8d02 0x2b5e0a98ad695c3 0x103a571c4551455) (w 0x3d2572c8bb075a 0x130438d436186c2 0x195c4e183028e37 0x270e171827c8caf)) (q (w 0x131a382c4c30e0a 0x14bc4b04ae780f2 0x8ce260823292c3 0xfac3504ae983ae) (w 0xe661cc83f28d43 0x104420983d10ee9 0x2bae04781ec87e7 0x1032382c35d0e09))) (q (q (w 0xc9c2624aed871a 0x2bc620f8a1895df 0x2bce0bf818b0905 0x130c262849311a9) (w 0x25f644f897c91ab 0x12fa316c5030c59 0x1dd42074af5829e 0xf3c04b83f295ef)) (q (w 0x19fc37e863a95f3 0x141c286864c8cff 0x2bee1c885e68dfb 0x1f7a57ec0f70b0a) (w 0x5a445a4afb95f6 0x161257fc557116b 0x113c5254b018722 0x2c0e4b186469497)))) (q (q (q (w 0x174a582c4570989 0x4c44424b079106 0x1782442c6ed0bc6 0xcc0794b098952) (w 0x124624884829617 0x2c3637881310ddd 0x136626c84e10f89 0x2c3e0c7818714d1)) (q (w 0x1242588c50d0bc9 0x1840d7449182ca 0x281e1e68a069627 0x1276253849d0c41) (w 0x3dc11686db15f5 0x166418785a095f7 0x12b430e4a25944a 0x155c3664b15895e))) (q (q (w 0x2c5e57d85dc8d9b 0x155c07480e7048d 0x2c6e2ae86349633 0x2c7628a85110bfd) (w 0x6aa37fc1470dfd 0x2a42d34b1f836e 0x2c8e3ce811c9643 0x5d23a7c4ad0e9d)) (q (w 0x2c962ab82450d9a 0x1882593ca2507ed 0x1902594c4af0946 0x1782581c64d1606) (w 0xf1c5424b2b9092 0x2cbe16e8338965b 0x1762598c03701b5 0x25942ef4b33895e)))))))) (q (q (q (q (q (q (q (w 0x170428485d092cb 0x14f4169817c966b 0x58c124417d8a72 0x280e0018a0285a7) (w 0xb4a0b1c1630239 0x472169c55704be 0x269c2614b3783f2 0x113c2624b399142)) (q (w 0x73e0e78a4a9677 0x352403c14f100d 0x1732000c0010ade 0x262206ac5c50576) (w 0x155c471456f8aae 0x1bf4316862e9313 0x1bf62448a808c5b 0x143c5064a4b8bc6))) (q (q (w 0xc341cc4a0d8a26 0xe6655b8554861b 0x17ea540cb290aa9 0x17ee58e86290a26) (w 0x2c762f385050bbd 0x1c7a268c1d709a1 0x1a7259ec4bf031e 0x155c27184e5011e)) (q (w 0x138c57584e4967f 0x34c2b54aeb8aae 0x9dc4ac40d181a2 0x2d060c784be81a7) (w 0x17525a1c17f0239 0x2d1e2f28b458a1e 0x2d26287850b0bfd 0x20725a5c3110b29)))) (q (q (q (w 0x2d362df85d70792 0x2ae0558349070d 0x178a1ccc6c70731 0x42c13945878b0e) (w 0x7dc10084e4969f 0x265c2e842018aae 0xe625a8c6170c8e 0xe662af85d3045a)) (q (w 0x266a5a9c94504e5 0x2d56111827304b6 0x16521ccc3990bb9 0x8741cc40fd81fa) (w 0x1a1e34385d68733 0x18ea4e0c9c10c25 0xc641cc4b578a16 0x123c59c870c8733))) (q (q (w 0x28342ea4b398aae 0x2d6613186ac941b 0x278c37d841f1561 0x2b4c394848f0302) (w 0x93c114822d0aae 0x2d6e08581d104e6 0x9cc59c8ad304c9 0x9545584ad38446)) (q (w 0x281c30b4ab18b7e 0x269c4538ab10b86 0x130c45086fb0612 0x3dc11486ad091e) (w 0x8b45ad8ad30202 0x228611189450732 0x17f431c84af10c1 0x174c36d88a10c36))))) (q (q (q (q (w 0x174a450c22d13be 0x8b436e8a0d1502 0x22861cc88a113be 0x9ca4d3c2810239) (w 0x1bea503c25d0202 0x123c4c48a5312c2 0x155c08e825b02ca 0x281c11682290446)) (q (w 0x2a06450839910be 0x2ca451282ed0bb1 0x18d455082ec9563 0x6c13f8ab10c36) (w 0xb5c05680f5018e 0xb2c00483ef0e46 0x262436a8067056a 0x62c0e38af301ae))) (q (q (w 0x1a7c46081650312 0x155c08088b7140e 0x2a0411184951652 0x31e1cc85d31142) (w 0x42c391cb270bb9 0x1c24579827301ee 0x59411686dd14a6 0x1254063869f0aae)) (q (w 0x8a454088a10732 0xe662838624818f 0x31a450c55f07ed 0x1e3440540c7843a) (w 0x9a2405c10b0656 0x17842eb85bf144e 0x22de2e988a904d3 0x176c139822d15f9)))) (q (q (q (w 0x177442ec85d07da 0x1ea245bc8b7018e 0x26261f6822d0d02 0x183431a85150ad1) (w 0x17bc4c486330bfa 0xfb42ed89df116e 0xb415f48b7818e 0x165418a8317071e)) (q (w 0xfdc1fa85bf169a 0x202a016c2eb01fa 0x118401642bf83a2 0x176c45487090abe) (w 0x22dc15f824f07da 0x31c42e85dd018e 0xe444a8402d8bba 0x178c1e385e70b2a))) (q (q (w 0xc5636e8ade857f 0xc5418bc4a30bc5 0xfb44ef85d3045a 0x2d4a016c02d018e) (w 0xb424a8afb0446 0xc5606383ed0bb6 0x157c08e81c7057d 0x8b41118afb04e6)) (q (w 0x176c18a802d092a 0x155215fc0c707da 0x96c56143158db6 0x18d4251882c871f) (w 0x2c5c111811d0502 0xafc2fe86270a2a 0x174c06383ed005a 0x36a016c22913be)))))) (q (q (q (q (q (w 0xb2063c2470d9a 0x1424325402d843a 0x3ec2df42bf8c06 0x18b42aa40fb8b4e) (w 0x16bc1cd8624892b 0x16941cd85928b5f 0xfd41fb85af0622 0x189e1c985a68b27)) (q (w 0x242236ec7bd0985 0x25542ef480b8e12 0x22de1c9858490bb 0xfdc2d7830f0cb9) (w 0x169a1fac3f107ea 0x16be2ca80ff81fe 0x18aa1ccc3990c31 0x2d4428385c7132e))) (q (q (w 0xd9405145c78d82 0x226a051c0eb01e2 0x96c52c40f1820a 0x18661af838486cb) (w 0x25461088381087d 0x212c35482d90985 0xf4a4c4c32b03a2 0x41442a4a0785ba)) (q (w 0x247c26d866a90ab 0x1f5c2ac87c30522 0x183c2828616923f 0x140c282863e9503) (w 0x2ac629a85589543 0x1932569c8550239 0x142c2b44adf8a16 0x2bf653f864895f7)))) (q (q (q (w 0x19aa47fc2c711fd 0x2c5e148892f118e 0x19043238afb0c95 0x190257dc6170c9a) (w 0x2822550caa115be 0x2bf432541db83b6 0x2b7e55085549413 0x188e30e850b0c45)) (q (w 0x155257ec2910711 0xa44338487390e6 0x226c10d88a8964f 0x85c10d8ad29673) (w 0x3ec07f859515a7 0x3fe45e80bb0fbe 0x7343efc44f0e3d 0x24c435448bd822e))) (q (q (w 0x1efc2f249318522 0x3fc10e85a6969b 0x16ee3bf85ba81ff 0x176a3bfca530909) (w 0x13744e34b019602 0x2d041394b5b8ab2 0xaac0124b418392 0x29fa012c07300ee)) (q (w 0x28dc30b40738982 0xaae26085ad0c2a 0x1892371c2630dc5 0x176251bc5a500aa) (w 0x6445384b5d87d6 0xb61ed802c94e3 0xb4a55fc531157d 0x130411c42d381b2))))) (q (q (q (q (w 0x8d626082348473 0x23d23e6c5310f99 0x14cc2b248f58a62 0xbc61f382f08acb) (w 0x16ca1f3c3e5110d 0x14cc24845b387ba 0xf761ee881a8923 0x2c9a186c5630619)) (q (w 0x14244e8481b87da 0x1fde0f587f6910f 0x1d3a571c27915c5 0x158c28f474f84d6) (w 0x2c9e25781988ac7 0x20b25afc55b0a39 0xf941794b61894e 0x1a1e18c868685e7))) (q (q (w 0x138a58bc3ed162d 0x27da5b1c41f0a5e 0xf8418649f78982 0xf861f28998861b) (w 0x1e12153c2a711c9 0x145426843e58a2a 0x1c0e381811c89a3 0x47233bc2790ced)) (q (w 0x141c2cd4785830a 0xe661cc8a3700aa 0x165c30480550fa1 0x1f460d989ea8b37) (w 0x18320bfc17f02e9 0x3fc2ee48e5956a 0x2d9645f85d69333 0x1ce42f088bf0e75)))) (q (q (q (w 0x18b439584a90b7e 0x1f1c23b843e8e77 0x1cee39d85e496cf 0x1cea5b4c3950b4d) (w 0x17aa5b5c9990212 0x177a5b6c1950fae 0x265c2eb47eb8fd6 0x1f5c2f049978a62)) (q (w 0x1b0c5b5872b0952 0x2ab42e74b6b843e 0x104c41283b696df 0x1ce03989c096e3) (w 0x170a4e0c2551559 0x85c4114aad8796 0x2dd610d8b7384e6 0x103a072c1e501c9))) (q (q (w 0x12520f2c3cf06c2 0x202c31b43618632 0xc5c1b0480b8c72 0x86c454873a862f) (w 0xc5c5b58b748e77 0x11218bc21f0e76 0x1aec472412d825a 0x119c15c82748d77)) (q (w 0x14e412b867b022a 0x79455685c30e7a 0x45624480df06a6 0x95e209893d16e1) (w 0x1e444fe8609022a 0x111c26086110c2e 0x185c34c85210892 0x165c30581710c26))))))) (q (q (q (q (q (q (w 0x6242aa87d70982 0x1aec3538179038e 0x2dac139821d025a 0x45607f83170436) (w 0x171a0b8c79104ad 0x1f5c0b880df03ca 0x9d61cc89ea84af 0x1f5c360862b04ae)) (q (w 0x37c0f28b5084af 0x191c13a87d702e2 0x1f5c36082570a0e 0x45408e81c70312) (w 0x85c10d80ff0d76 0x9cc09681b1043a 0x17ba08ac31716d6 0x65408a812d8fae))) (q (q (w 0x2dac10d8b73062e 0xc5c3df87da822b 0x2ab439e4171832a 0x47413085c684af) (w 0x1efc0c381710436 0xc5a130c317022a 0x95a130c2610fae 0x98c3088613049e)) (q (w 0x1bdc3c6821b023a 0x2ad408a8b6b04c2 0x47413185c684af 0x1bdc10d878d04ae) (w 0x95e08a8b6b04c2 0x98620982af0f81 0x4b418b87d704ad 0x16da096c317032a)))) (q (q (q (w 0x171a12bc62b072a 0x85c0b8811d0dc6 0x2dac10d87bf0fae 0x4720b8c317025a) (w 0x1044382818703f6 0x2db455b86a1064e 0x4b43eb821b02e2 0xc5c5b580ff022a)) (q (w 0x4b633f8360822b 0x4b20b8c5850c71 0x174c10d8425146a 0x5ac3814275822a) (w 0x3dc41742af8a66 0x12ac31042b98b62 0x155418bc6530c7a 0xe6645f860c86c3))) (q (q (w 0x13041cc88bf0555 0x127c53f42ab843a 0xae431b86350c62 0x5c413a821d0556) (w 0x5c607b821d0b62 0xaae23c8271034d 0xae609b8559152e 0x4542e9827502e2)) (q (w 0x13bc34b41718436 0x17a42f685a904eb 0xe662f985f10bea 0xe5631483950b69) (w 0x185430982750c1d 0x283a13ac5ad0c16 0xabe2e982af036a 0x177a13ac2750c2d))))) (q (q (q (q (w 0x18b426085e30cce 0x4b4157827584ea 0x5c4087821b022a 0x109451a85d2825b) (w 0x5c415c85d282e3 0x9bc10d8115025a 0x5c653085e0825b 0x1c4c32284a50c7d)) (q (w 0x10ac2f38555055f 0x85c37d811d091e 0x86c31685d30386 0x454096821d0b62) (w 0x10fc17c8a188573 0x61454a89c70986 0x85c0d381ad023a 0x15642e981370386))) (q (q (w 0x4b408a821b0572 0x111e32886fa8573 0x148631884ab0c35 0x1ef43c585790989) (w 0x90c01b8065059a 0x4ac09a820d0926 0x5740d381ab117e 0x42410d8217023a)) (q (w 0x15e60e18111021e 0x1944d28425138d 0x227c379818502c2 0x12522d4c1a7035a) (w 0xe52157c62d055e 0x2c0c15782570e2a 0x16a40958137091e 0x18b410d8217023a)))) (q (q (q (w 0x174c0e18111021e 0x4b415c81150856 0x9cc12d8aa88257 0x53c54b412d8f1a) (w 0x4dc2ac842512a6 0x3f42ee4257917e 0xae633f8554855f 0xe563d181150731)) (q (w 0x4541ca82570ba5 0x1e8c2e94257843a 0x4ac12b812c872b 0x95e08a8394825b) (w 0x4b610e812d04e9 0x4dc2ac8a95034d 0x95c10d812d146a 0x472096c1150ba6))) (q (q (w 0x174c0e182578f1a 0x234c2e942758436 0x4b413a81c904e6 0xae2095c1150256) (w 0x13042eb412d8fae 0xae433e812c8573 0x19fa096c12b0f7e 0x1c7430843958fae)) (q (w 0xe6626085510c26 0xe6437686c30aa9 0x54c10d8a35082e 0x9c40968137034e) (w 0x4543df85d30fae 0x1efc15c412d8256 0x60408e42b98256 0xae615c89348733)))))) (q (q (q (q (q (w 0x279a24ac2630d6d 0x1e8c09b8273113e 0x15441ca82b88aa3 0x1efc2e987d7025a) (w 0x28ba096c12b022a 0x5244be42b98cfa 0xae21cac71f088e 0xe544d28a8902e2)) (q (w 0x4543df85d30386 0x5c6095812d0fae 0x6b45218b5b0429 0x2a2a15cc1c3026e) (w 0x19437985b10d86 0x60413980710572 0x12fc26181770882 0x2a240d3889f035a))) (q (q (w 0x1efc2e981c3026e 0x4b43eb811502e2 0x250a08ac21d0256 0x14c40f3842103b6) (w 0x1be403080088257 0x2a8433f872a825b 0x183a0b8c8bf0f7e 0x130430a86130ece)) (q (w 0x2a840b8867f0aaa 0x18c20edc17115f6 0x4242da859f067a 0x1f6a19ec101020a) (w 0x85c0b8867f0d96 0x34403d82388b3f 0x1c94291407b8a6e 0x16242b5807b0a72)))) (q (q (q (w 0x23ec235841b0056 0x65c00581290892 0x9440ab84c913d6 0x11aa005c2530912) (w 0x2c39e82370776 0x55c24485050a9a 0x1b2c2e980ff0c62 0x167c282860f0c76)) (q (w 0x19fc10181b104e2 0x2e10b81db02e2 0x295c015c1710bad 0xcf42e5407b8cfe) (w 0x172a068c5050f2e 0x34430741298f2e 0x4a2068c4890a0a 0x344139811d04c6))) (q (q (w 0x1414307863b0912 0x85c0b8800b00f6 0x141455a400b8436 0x19fc005863d0c26) (w 0xaa005c5e702e2 0x172a03dcaa1156a 0x1ec24f863f13d2 0x9545b7407b8056)) (q (w 0xac03d86490b9e 0x165a015c00b0fae 0x1ee2d6860d07ae 0x18c432d83c70889) (w 0x13042aa849f0c7e 0x424082810100f6 0x19a203dcaa101ee 0x183c08e84950dd2))))) (q (q (q (q (w 0xac03d8aa1156a 0x34610d821702e2 0x34432c84950239 0x5c403d82170436) (w 0x197428f407b8056 0x2062068c21d0212 0x86c08e80d1092a 0x294430984c1042e)) (q (w 0x5c4550802b00f6 0xf4403f8a2c8057 0x1f5c015407b8ede 0x127c56f402b8016) (w 0x185c260864b0c82 0x2c3eb802b02e2 0x17845b085d88017 0x1fe28185e48057))) (q (q (w 0x2c5c18c802b8056 0x45400588bf084a 0x1fe03f855481a3 0x202a068c0d10bc5) (w 0x4a62e4860d04aa 0x1ba42e984a300fd 0xaac212417181a2 0x5c409b8559146a)) (q (w 0x5c62f1800b0436 0x76e2f085870d0d 0x9a42e9423993ba 0x94e3eb87bf04a3) (w 0x1e7c10a42ab82e2 0x9c451a889f09ba 0xaac2ac81370436 0x5c6005811502e2)))) (q (q (q (w 0xae18c802b0bc5 0x10f437382110ef1 0x95455742ab8522 0x34419ec5d70b7e) (w 0x10f4108891e81a3 0x94c06843bb8522 0x8f40c0872881a3 0x15643d18273034e)) (q (w 0x2c0b880d1026e 0x5c62818b6081a3 0x109458b88bf0055 0x2c08a88bf0f7e) (w 0xf5e25187a68057 0x344224c1090bb9 0x5c4304452381fe 0x19120b8c6150c22))) (q (q (w 0xc640b889eb07ae 0x6cc2d1417193ba 0x174c2f7817100e6 0x10942f78b171412) (w 0x2c01581150632 0xcfc10889c880e7 0x9cc155843d133a 0xbfc131828f118a)) (q (w 0x2c5c23b811d0ec6 0x156410e82170522 0x1e3c463827c82e3 0x174c1eb86368367) (w 0x79403d81b28557 0x47413182730312 0xc6410b821d0556 0xc6450480ff0436)))))))))) (q (q (q (w 0x86c03981711652 0x2c06885230ba6 0x21543534073822a 0x1ce068821b00e6) (w 0x117c14782771095 0x9f203dc7d70776 0x1ec11c41719156 0x2c3eb85d30436)) (q (w 0xac0398ad3022a 0x1e8c0d3402b81a2 0x28d42ac842508f2 0xac00581370436) (w 0x9c444f879e80e7 0x13743df82150aa2 0x86c51a8073083e 0x45401581370ab2))) (q (q (w 0x174a005c5e70016 0x10ac55088bf10e6 0x42419e402b8016 0x1ce01580ff0bba) (w 0x179412a8a9f1185 0x2c03dc5d70b7e 0x454039802b1332 0x34637186a68057)) (q (w 0x2c039821b0056 0x10ac03f402b8bce 0xc9c3e340738016 0x262403fc2911372) (w 0x3fc0398ab70bd6 0x45445f84250056 0x39c5d30016 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(5,9150666046528579174494),(14,26599172067239180261007370),(15,25390246351217788077613065),(16,7785422908),(18,435805674616520401644369838214),(21,614091407984137475055697264734),(22,123160269013145),(33,68010231737543660301041803),(34,1094478076094898346),(35,6383294111765882896523),(45,113809252556943),(51,113261375783055),(52,117659959230615),(57,5030636811786911284341853974896734),(60,70427603630808318149271692),(61,599235825096759043813455134841),(63,4888632711090813260835337293643920),(73,9150431837357522288792),(75,132506252378321),(81,465519862336850895076083253388),(83,26297235985448174767775767),(85,8966090515553142907027),(90,63227824889926),(91,8966090515553747280019),(99,75566091820550744108662930),(104,1085468126785831069),(105,74962367014719950362878150),(106,1053955572971954204),(110,12483526811),(111,123709286916303),(113,1491007),(114,842273747042017427),(120,132503768899729),(125,85772108308513),(126,85771571437601),(127,100613904670814),(138,9150584977337239994462),(145,4464607518428148195369),(148,9150675054827547099232),(149,74962366987695600866615470),(150,7637794316414841143439),(152,16309379303),(153,71637378225854510466957447),(160,8486326530506415587462),(168,1049465169229701254),(170,32340684347767820887670790),(177,842272097841774731),(179,5091464235976343886985853390094470),(183,72846451650961772264423600),(184,69823657410009293121011916),(190,316947713038374279274855800904),(191,1053939631262097546),(205,9150548930945954291766),(209,100067437764751),(222,98967926202513),(231,1085494517682217105),(237,8855491099957634916366),(239,16711606444),(249,8929061901822569136274),(256,1094498969231794357),(268,1062978719843836074),(281,32989308665898),(282,3959832605),(283,32989308600346),(294,9224214307853374431371),(296,128655344124060),(297,133605562368156),(299,96768567345312),(304,4564091869069705184797558127599756),(307,12483739711),(308,128655343976495),(314,1085468127054266414),(320,132503701921952),(322,531488535422451799),(326,968390481809039495),(330,1121524415823773900),(339,136905439715529),(343,123155772473377),(348,73451135912685822362902663),(350,4722884457306241294398),(351,1117024661198004336),(361,1004405532851937419),(376,463918595744325646),(377,495439394686681102),(382,1040455770549117063),(390,544988887400439881),(393,62129588101149),(394,9150593931755037376574),(395,131956832059503),(396,63),(399,116562259992721),(401,1085485721589465289),(402,39881627076877574323610770959315894412),(432,72544035606963556778229822),(434,1094503914618151085),(437,75567051303474946289451189),(455,102815948341393),(458,614091105900292554434501009580),(460,103915929821352),(468,4969792058857104899106426718453906),(471,123709622419609),(479,423388948011114525),(490,15034196124),(494,62128916791313),(495,4722803379867624931353),(496,58830046748698),(497,63228093325386),(498,522480784532529207),(499,58829241442374),(505,9187491980683265704093),(506,5030631855189759344536765025976352),(508,8191291231262544879755),(532,4243233079294843084879),(533,1974335),(534,4058752127206894788655),(546,36574249303447273030254680),(547,74962293200719305290121384),(548,10805813344),(553,8523413692131522830515),(562,316948317648898579822774288466),(563,62129588420682),(564,8855013682661261369432),(566,7932924208295196156042),(575,9224453029973129044138),(581,1080930438740762712),(584,1058458625931436205),(586,96218878574749),(590,131955220668523),(601,7896161342680993431751),(608,516155),(616,517967839056322615),(620,9187573052623585460403),(632,136347160117308),(639,134706416476340),(651,9224453029973129003178),(653,544999334170386520),(656,1035951073422860384),(669,1099011912359174291),(680,8634116660276856479904),(689,545000433883291736),(690,8670987630975357599883),(691,127007620407462),(692,531486885618106427),(694,1842005786659029032),(695,8670987650768647307402),(696,3187043),(697,932341891634380939),(698,16779059415),(699,3350827),(700,5030634336814818372902584380154017),(701,8302003222551797006486),(702,1094477526070509718),(703,75264118786712700272099528),(704,224306009833544),(705,9224218816399394660499),(706,6510280736),(707,131951059410991),(710,15704399981),(711,63228093325338),(712,8302034751047790600395),(713,5030547658946294225975398674169888),(717,4178636935572246495519108497883183),(725,74962293182682366792278184),(727,83572548182049),(729,53331817357341),(733,73145620473410753450016792),(765,126458199982199),(780,9039904513446752436374),(785,1089997567486255182),(787,83569393999959),(790,136355683942519),(807,8264925050529462878257),(810,14832836817),(811,594278926894230729243063615630),(812,131956831797359),(815,783720353071489158),(816,1094503917638443206),(817,131951059804241),(818,66528171712537),(821,9150666051479267770566),(822,972895730972352647),(823,1040449725315334286),(824,8191331766408306016398),(825,1058448728514674830),(826,33249260347934903160397866),(827,1008923428546789520),(828,129204092354606),(830,136354878636151),(832,136353804632183),(833,136354878374007),(834,1835103),(835,837728357784608782),(836,1094477525801844870),(837,1499256),(838,9261202387537900388491),(839,16645005524),(840,1058442681200779430),(841,999917328803635350),(842,36574359983911165934223398),(845,9224435015571264102539),(846,102266796662930),(847,11544101017),(848,1085491219751624864),(849,8892344075504450085024),(850,102814874558598),(851,12282331304),(852,1040449725382910154),(853,131957301846176),(854,1409177),(855,1687647),(856,1117005969500332110),(857,14362787959),(858,792729753295634571),(860,1040432131183337622),(862,11879702681),(863,213310893555784),(865,16644751479),(866,16643973175),(867,16644489335),(868,16107815023),(869,12081045679),(870,1004406083547447435),(871,842269349062525062),(872,1062978718233223343),(873,1117015865104982112),(874,1094504467595583658),(875,16779059407),(876,83571004678233),(877,16644833409),(878,72846488427326089379152024),(879,138001259356243),(880,1085494517078286505),(881,132502762291357),(882,67103057766500568564629638),(885,1753183),(886,16108044399),(887,15436726383),(888,15705161839),(889,8892344067255361183910),(890,136904835711087),(893,9150670557827942449320),(894,63779258589276),(895,11745435790),(896,100617059377294),(898,1085489020795486384),(899,594278926894212714844285698190),(900,15033663581),(901,8892371093803075444872),(902,1126029113016426669),(903,131957301846188),(904,1080987070167130256),(907,136351657074840),(908,4722911482202070376473),(909,517946946456313882),(911,1085496168627437740),(912,1085496164869308585),(913,594278926303588098275092955168),(915,544998784414605404),(916,103916332482716),(917,70376663924830),(918,544997684231790680),(919,137451504312474),(920,576520132105822237),(921,292188609688972200265315115030),(922,32342566131844918475612174),(923,1049409090042642548),(924,16643956851),(926,62129588371516),(927,8191291231259122057351),(928,545000433816059954),(929,70729798237268071574225031),(930,103912439709788),(931,132505379938511),(932,33249260347934903093248014),(933,1126029114626760843),(934,1126029114626662539),(935,463901001410535438),(936,63225878470694),(937,103915594293390),(938,8486322025257252274310),(939,1085491220020134095),(940,137454054678689),(941,127005002899502),(942,74962293200719307437859016),(943,1013428127551529110),(944,74962293200719307437867208),(945,1040449725315760270),(946,968390482010407111),(948,121510599155912),(949,132503232192684),(950,9150670557827942711496),(951,123709622509772),(952,968389382498336903),(953,1085497267669557424),(954,136904298930380),(955,576514084792107040),(957,67103537422388229521866887),(958,1121529363693240532),(959,75566534713545849337888924),(960,33248374904215516744073233),(961,35667370430758769427669039),(962,130304208887976),(963,9187577558973267247304),(964,468430992471277606),(965,1085491219147604166),(966,12148146336),(967,1013431976446238880),(969,9224466514380846350490),(970,35667111987164161644027926),(971,70375992418333),(972,72846340763301508094984358),(973,1126033512673812693),(974,136905573990569),(975,118209782145162),(976,1094498968359362743),(978,1013431976714674321),(980,531485235679576126),(981,64878568808510),(982,72543851211628798608523421),(983,130307833176236),(984,1121528813870252208),(985,1085496168627806416),(986,58830449401898),(987,8892375597952793968813),(988,1130532713315066002),(989,1126034609567867050),(991,16309272763),(993,1040449725517127830),(994,9187577560622870315190),(996,1080981022584717456),(997,4722911478904609554494),(998,1099011914909311159),(999,9224489063168194805970),(1000,4169446078257234583566),(1001,1085497818096238760),(1002,4722803383716452499485),(1003,16309379294),(1004,1085494518957400233),(1006,4746460219716524451976090560987168),(1007,8892384612846214152361),(1008,9224218816401139687594),(1009,75566534713553545852207242),(1010,569517707998579937309006938246),(1011,103911969939548),(1012,9187577559523492823249),(1013,126457662332999),(1014,837765199746654355),(1015,999917878962176135),(1016,999913480378728583),(1017,1085491219147604103),(1018,69521425955105635693084872),(1019,9003105611335123452051),(1020,69521425946094587946287304),(1021,70428415494743934782554318),(1022,75264635363109005894017224),(1023,1121520017039089872),(1024,38689795628729639025442895),(1025,6510231626),(1026,1067476821644869837),(1027,15503999145),(1028,136904701657257),(1030,73450914556265487358607560),(1031,8560329705974331457736),(1032,1121530463808970968),(1033,121506437513298),(1034,71032878404550149388493005),(1035,71032878418060948539039944),(1037,8523373161384681005198),(1038,423388947474243613),(1039,569520428339951009103682846920),(1040,9224435015574619799756),(1041,132503232192680),(1042,1013431976244936864),(1043,614090803558139179633424580776),(1044,1040450275608510671),(1045,1121528814205984976),(1046,531486885819433022),(1048,508960090381549647),(1049,1013431426757615773),(1050,4722861930511541452855),(1051,481936843349835855),(1052,1085489020191482032),(1053,1085489020191482017),(1054,1053937981860438171),(1055,1035943925054292115),(1056,75566497644411818020651146),(1057,12081004711),(1058,1126033512673747122),(1059,62129588420687),(1060,576525630670757950),(1061,8634116676221453066444),(1062,8634076139976448901318),(1063,1085496168627699916),(1064,124802153930826),(1065,9187573055923462799573),(1066,11611119761),(1067,9224471048769685340372),(1068,75567014405466155134648498),(1069,1013431975707648145),(1070,16308322406),(1071,16174686361),(1072,4722911478904005312567),(1073,9187564044875917402320),(1074,7933036814229268979851),(1075,8966117537150907105427),(1076,8523395679382683443335),(1077,9187573055923462873301),(1078,137454054777041),(1079,614091105752619530346382131292),(1080,1022381994384711762),(1082,292188609947429304022713688143),(1083,16711581868),(1084,2039980),(1085,2048095),(1086,4746653366775841286068112920764616),(1087,8966198612941531087050),(1088,531486884946894910),(1089,792729753094414482),(1090,16309420143),(1091,4464503913093844484121),(1092,75264524642109967228846280),(1093,137454054776993),(1094,544757697290793403921059741836),(1095,999917328870269063),(1096,116004785717322),(1097,576527280475308124),(1098,67103352950377364828274759),(1099,8929224049554385174726),(1100,1085494518957662409),(1101,132503768924305),(1102,1121523315976626377),(1103,96768768655499),(1104,436900847076114464),(1105,132506722107537),(1106,9150679564477508780242),(1107,1094504467595583690),(1108,12684951709),(1110,127008761258150),(1111,75566571647587286406250699),(1112,8966180598543021744334),(1113,8523395679932774801543),(1114,9224218816400803995787),(1115,53332152680473),(1116,118207768879242),(1117,8892344075504718610592),(1118,132506856513705),(1119,15772401851),(1120,129205167038618),(1121,1085491220020125856),(1122,1089993170044461257),(1123,8929264585249633525961),(1124,1085496168560730313),(1125,579418204780378412526990704654),(1126,436900846270414877),(1127,508960090381475872),(1128,8560329705972183711912),(1129,74962292998031483535220909),(1130,9187564032779745624237),(1131,136903762043084),(1132,1121529363693281496),(1133,9187568552323835470040),(1134,1121529364297220297),(1135,8892389116998885998797),(1136,12081045676),(1137,75566792796825545340256426),(1139,1121520016703463627),(1140,75264561576132710451806408),(1141,842273747646120104),(1142,132502963200081),(1143,8892344075503443116185),(1144,1103452285034127452),(1145,9224466514930870706330),(1146,1121529911972421813),(1147,9187573052624927908041),(1148,1044962122311327951),(1150,1058462474557808840),(1151,8670969627573507727499),(1152,1089989871509561545),(1153,8191291231262544846987),(1154,75566534713564542445150347),(1155,8523364151436311453843),(1156,66528171753532),(1157,819750800968704143),(1158,1121531013698519208),(1159,8966117537701804040339),(1160,9224493566767822184658),(1161,9224493566767822201045),(1162,9187564043225576104141),(1163,8670969628123868012742),(1164,9187564044874642219212),(1165,5091488998706323011812828888318134),(1166,132506722107561),(1168,8634076143824806731977),(1169,132505111208096),(1170,121510196502728),(1171,9187564043226314367183),(1172,133055471313042),(1173,1040450275608486035),(1174,1040449725315375251),(1175,9150666051479267909830),(1176,596757829619396427690647609520),(1177,63227824889878),(1179,968387729405624455),(1180,75566829690313690879967366),(1181,616568195199875894981376540872),(1183,134705007132872),(1184,517964540521439261),(1185,9224489063168194543794),(1186,16174710961),(1187,8892375600151817486536),(1188,819746951604134034),(1189,1121528813870399686),(1190,1121520016837714127),(1191,132506789003383),(1192,8523413693781260034199),(1193,1130531065322496166),(1194,16309346410),(1195,16711655611),(1196,74962367014719950362837190),(1197,116009685147786),(1198,9224430485583491883162),(1199,66526963302425),(1200,1094503917571096746),(1201,4722884455657577889854),(1202,7651278950),(1203,123709890822301),(1204,8302034751047790559389),(1205,1126002723327918234),(1206,1126033512673779925),(1207,9224430486133851676826),(1208,1094503917571219669),(1209,1085463729074946190),(1210,8191286724913870004363),(1211,119311374639250),(1212,1040430481714544807),(1213,16778977487),(1215,9187564045425740357849),(1216,1085463728604979342),(1217,1044962122311000233),(1218,8892389111500186714283),(1219,70730351734181270345859210),(1221,1094478076094660755),(1222,1121529913046163637),(1223,1040428282691272873),(1224,12685107368),(1225,1126003273486385299),(1226,74962293182699961126068424),(1227,1130537104313802781),(1229,12081004697),(1231,128106460790951),(1232,8191327264457341853834),(1233,83022926962826),(1234,9150670557827942441133),(1235,1085470326614458528),(1236,98416425255046),(1237,75566829861463123251609746),(1238,977347647378432103),(1239,1085491219280551951),(1240,8523413684433464967302),(1241,8892398125844992049308),(1242,968391031765778567),(1243,52230493618198),(1244,1040455773166624934),(1245,463922992112853014),(1246,69823804979453883109982342),(1247,16309379167),(1248,66528171483165),(1249,130306960687304),(1250,74961998034795331998515350),(1251,127008760782983),(1253,1121528813870399654),(1254,1013431426220679325),(1255,68010268703105896915665053),(1256,4353823448651587174425),(1257,1130528314731618442),(1258,128657693171850),(1259,1121528814205796553),(1260,1126029114627170474),(1261,68010268680585699823026331),(1262,113259361722383),(1263,12215238719),(1264,16711516328),(1265,9224457533572756381866),(1266,15772475506),(1269,481917598943272974),(1270,56826413423925238221193362),(1271,9224218816400871252138),(1272,75264524642109965081100456),(1273,9224218816400871252141),(1274,102266795712559),(1275,63225878470678),(1276,842272098110234792),(1277,8486078801187070443633),(1279,123709286916241),(1280,8633913996085943459883),(1281,10470252679),(1282,132503702003872),(1283,123160135106769),(1285,544755279439118145865691332752),(1286,15772074103),(1287,1058449279075877039),(1288,1121528814071316649),(1289,1126002723126616218),(1290,38689205319407381053177873),(1291,341682380973010273253815989413049701417094),(1292,8523413693231168536710),(1293,1094503917571063974),(1294,137451504312490),(1295,11745444009),(1296,121510397894802),(1297,8634098642579275219111),(1298,1080977169931051089),(1299,10469466139),(1300,9150670557278186635437),(1301,1085495068646342832),(1302,68010268631032906560807060),(1303,1085437886860214366),(1304,8670987641421523443850),(1305,9187519004480523329683),(1306,74962256293718160435437736),(1307,9150512881256066572303),(1308,977351496004714612),(1309,9261369030620455633052),(1310,56826413423925238221193367),(1311,1067481219825541326),(1312,6899879516919020281999),(1313,96768768532615),(1314,122608097337514),(1315,9224430507025579335855),(1316,495455339819950122),(1317,131949180837980),(1318,98967791960234),(1319,14832705692),(1321,9224286370945775779996),(1322,14967038048),(1323,531486885819433019),(1324,8966176069101918019757),(1325,67103352950441142543122578),(1326,1062978720112394410),(1327,1067482316853862573),(1329,9224457533572756398253),(1330,12081045649),(1331,128655344132265),(1332,1121528814205984944),(1333,495454788252196878),(1334,8892344075504718643412),(1335,62264992867876677941059626),(1336,16108069005),(1337,68010268698602847581364384),(1338,129207717454011),(1339,4908912643605128467963932409708744),(1340,8302034750498034778272),(1341,1080982122162995311),(1342,1094503917571219657),(1343,544998784213172286),(1344,1117019163908300858),(1345,63227757674522),(1346,576514084792041504),(1347,531486885618106430),(1348,8744810635517526139046),(1350,9224466535820987424915),(1351,1499308),(1352,132507057873079),(1353,8966135550450710519986),(1354,138004951490731),(1355,9150666051479267508390),(1356,544998783004925981),(1357,114912791191690),(1358,85772310077578),(1361,113811198722191),(1362,117655462412310),(1363,1094498968359288949),(1364,12282396844),(1365,8892389116999019921579),(1368,133056612253882),(1369,968358042658816138),(1370,576525630872207419),(1371,128656685785135),(1372,837769598330101899),(1373,1116963084050464860),(1374,103365838373009),(1375,1099011913835569335),(1376,8191327264458147258515),(1377,103365704155281),(1378,842259452384067718),(1379,70126220951324129169359015),(1380,75264524655624065786445995),(1381,1085497267669303441),(1382,1013428677307007121),(1383,9224466535823403532434),(1384,9187573055923462873297),(1386,11745337497),(1387,96768767647783),(1388,9187564043226247192752),(1389,8302034751048058667153),(1390,1013429227197423769),(1392,1049465169229701263),(1393,1121528813467541680),(1394,9187564039927511089312),(1395,596758433233548811791408177292),(1396,517946946456313898),(1397,73753441132048326315131060),(1398,1013431976714698841),(1399,1085495068646301872),(1400,73450914551752541345202310),(1401,1126029113016328365),(1402,132506990280873),(1403,9187491980684071370912),(1404,75264524615086170910752925),(1406,8523395679932774998166),(1407,8228094636420488208523),(1408,117655865139232),(1410,1121528812326486185),(1411,792727003308638254),(1412,15704383535),(1413,66497856824778177679360139),(1414,16309141615),(1415,1121528813870096557),(1416,16241320023),(1417,932341341542989959),(1418,126457662529583),(1419,74962330121229603585056975),(1420,8228243255208392794269),(1421,131956428775520),(1422,16644882551),(1423,788225053955334286),(1424,83568722632727),(1425,1121530462130831532),(1426,70730388542092227409985708),(1427,2914864813214439653390),(1428,131955220668463),(1429,1053912689468366910),(1430,70375254392864),(1431,8265136755452319170704),(1432,85772310036623),(1433,13825335343),(1434,1116992773615968284),(1435,134702188298408),(1436,1085468126248935569),(1437,1085494517749383337),(1438,1085496168627544240),(1439,9003105606939492958390),(1440,132506721820832),(1441,98967926169768),(1442,12214788211),(1443,16241836151),(1444,126456051982451),(1445,79171347423311),(1446,14899699826),(1447,103365905424529),(1449,132503769088160),(1450,102816149667993),(1451,1053968764628787306),(1452,12684861593),(1454,15101321294),(1455,66528373276776),(1457,1099011915513651410),(1458,15772401722),(1459,41709295306003994862518764442697973904),(1460,83571004612695),(1464,614086269754220192650973413528),(1465,1085470876571599008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ada094c0ff0251 0x1e2a0d9c42500fe 0x1764148832716ce 0x140c51784af0366) (w 0x45409481110bca 0x174c005802b0ab2 0x179c07f844900e6 0x4a4502807a8057)) (q (w 0x2c08a802b140a 0x2c015821b01a2 0x9c4262402b8bce 0xae129802a80e7) (w 0xaa03dc0ff0892 0x2c03d821b01a2 0x16fc4cb85e08057 0x23b41fb407b8ba6))) (q (q (w 0x17742f287390a72 0x4a6253861c81a3 0xac0e1870901a1 0x90a068c0f70016) (w 0x834096806501b2 0x69c0d580e5026a 0x1bec0688785020a 0x9bc10d8579042e)) (q (w 0x346005802b0386 0x2c068828104e9 0x1a9a068c02b032a 0x70c10d8ab11452) (w 0x346068800b0056 0x9f41a2861909d1 0x8344e284c50d26 0x26942498a890422)))) (q (q (q (w 0x1efc21083950436 0x70c08a80d10fae 0x192068c00b0056 0x156454a89b9138e) (w 0x1941a4890681cb 0x1c407282b90012 0x1e140c084c304e6 0x227c10d8217023a)) (q (w 0x34409b81a7035a 0x454005802b0386 0xae4fd85e68017 0x3e42ca40d18bc6) (w 0x2c9a072c5a70b7e 0x9208ac59d00aa 0x7ca096c1ab0306 0x1e4a09ac215011e))) (q (q (w 0x10448141b38a62 0x178425285de83cb 0x9dc16c876c8423 0x182211cc84d05fe) (w 0x18ea129c60f0956 0x1d1c17f41298252 0x1294255861e851f 0x22c54641298252)) (q (w 0xae617b82ca8557 0xbde2f083e10bb1 0xf4a19ec4ad0f55 0xa4c357433f8f36) (w 0x1bac05883a50712 0x11a21ddc68507b6 0x27e21ebc54b0a8a 0x11260d681af0296))))) (q (q (q (q (w 0x1fbc1c483450519 0xa3634283db0ede 0xeec1ebc3d70bcd 0xa4c1c4838d0bbe) (w 0x1abc37580b107b6 0x26d41a7877088d3 0x12963578479800a 0xcb435782930471)) (q (w 0x2c41dd83db051a 0x129434284690dd6 0x12944df86eb0162 0x1562146c6eb0162) (w 0xe741a7843f09b6 0x4ec43488b3052e 0xf6c00286eb051a 0x37c17f428d8d0a))) (q (q (w 0xf6c1ce837d0527 0xec182434f8d0a 0xd141c082928777 0x1082149c68507b6) (w 0x4241344469937e 0xa4a252c5d30d0a 0x37c1c083db0776 0x1dba149c685068a)) (q (w 0x1292255c37d0d1a 0x94226ec6af00be 0xd8c2748213035e 0x25a426e804307b2) (w 0xe0c2068413050e 0x1a141ed81e50956 0x24149852f0a62 0x10e357828d015e)))) (q (q (q (w 0x12ae36586b50239 0x12aa26ec1dd1525 0x1ff2291c4a50e02 0x83c274453789ea) (w 0x1374291840f06c6 0x37c3b7838305f2 0x108414980430636 0x2443d85310a5e)) (q (w 0x1a141ed80af0d5e 0x179a021c6eb051a 0xe341d284ed0a36 0xd2448784e7041f) (w 0xa4e34283db03d2 0x17c02c81db0ba5 0xb0c18187bf009e 0xa4c004834504fa))) (q (q (w 0x1d7c14685df0bc6 0x1bac1ed80430d0a 0xf6c107838483b7 0x24140ed84e30d0a) (w 0x178c149800907b6 0xa3437580430bbe 0x37c1a2857a83b7 0x11a40ed420f8636)) (q (w 0x1a143758043041e 0xe941ce868e83b7 0x7a41a4890f09d2 0xfe2149c68507b6) (w 0x137c13e81410586 0xe941eb43f9868a 0x241fc8385071a 0x76c29784210526)))))) (q (q (q (q (q (w 0xf6c14685df041e 0x1bac34280430ebe 0x122c2f240438d5e 0xe8c48041db8bbe) (w 0x152c2a2851c8527 0xfe62ef844307af 0x1794234c4ef0bc6 0x69452e40438086)) (q (w 0x2bc41f8805026a 0xd5c3dc830304fa 0x14cc34283db124a 0x10e021868a826b) (w 0x1d82245c2a70675 0x8e4143876d05c6 0x130c037865e8473 0x137e0ee8aa889bb))) (q (q (w 0x137c29a821b11d5 0x86c22341418282 0x124c43d81410386 0x1db416c834f091a) (w 0x1dbc1d283270746 0x1bac14680430d0a 0xf6c10f82388283 0x5043ab86eb064e)) (q (w 0x2aea1a7c6850086 0xb1c2408487043e 0xe14057800903ca 0x108c14985e5026a) (w 0x1d5c1e2834f0a5e 0xf6c375887b0282 0x1a14193828d0a8a 0x22021c6af0086)))) (q (q (q (w 0x1e7c43340af9256 0x1fa09ac4250012 0x26e409b893100de 0x245c09a866b1186) (w 0xe941d1876f0ed2 0xa44182803b015e 0xa3434283db0d52 0x1fe35786eb0086)) (q (w 0x1a2a09ac9511051 0x4d420b84cd09de 0x1dbc41483890682 0x152c1ed82910bca) (w 0x1fc357831b0086 0x21c209ac6eb0d0a 0xd1441441418682 0xc6c02180df0ede))) (q (q (w 0x4d4342807f0d5e 0x70c1ca40438dd6 0xb640d184c280ff 0x1aa44dc881b1096) (w 0xa3602185d4826b 0x152c2a28a390ead 0x179c27786af0d0a 0x2bb40ed434f8bca)) (q (w 0x1a141ed834f162e 0x10942f386af0dd6 0x178c58b89fa83b7 0x151421281db064e) (w 0x1abc37586850a96 0x76e2f285e709de 0x1dba1a7c2c10edd 0xd3c354876d091a))))) (q (q (q (q (w 0x2ba1cac7570746 0x1aa4163834f0cda 0x26b4206434f8d0a 0xe542f1834f0bbe) (w 0x1abc375868507b6 0x76c2f285e709de 0x1bac3b7868483b7 0x2c5c0a08828872b)) (q (w 0x1abc2f286eb0a96 0x13bc18d83f9072a 0xc9c2f185e70bca 0x506357868503b6) (w 0xe2400a80c30165 0xf6c148892b1372 0x1a141d286af0086 0x11242e941db8dd6))) (q (q (w 0x14d4146811f024e 0x29417c89b70ab2 0xd6427d857b0706 0x10940ed85df0f0e) (w 0x37c18d82a7051a 0x1a141ed86eb074a 0x11dc36b43958d5e 0x30c059800f0ec6)) (q (w 0xa4449581db0712 0x1a141d2804307b6 0x1e220edc6af0dd6 0x26ec14643f9824e) (w 0x1bfc08e44478bbe 0x111c2e9875502c2 0x1fbc05282f90086 0xd6427d857b0706)))) (q (q (q (w 0x37c1ca81db0f0e 0xa9c20787570636 0xf6c0a083a50ffe 0x50635786eb0d0a) (w 0x1b920edcb210bb5 0x223c261806f0386 0x4d440d82d909b6 0x1abc02186a90522)) (q (w 0x1bac3b7839d0282 0x1be34283db0822 0xa342f087350ba5 0x177c2eb807f009e) (w 0x1db43ae84930606 0x1dbc1d186af00de 0x1a141ed86eb0ffe 0x2142037c1410a62))) (q (q (w 0x1aa4148892f056a 0x4d639685de80ff 0x1abc03785e300fe 0x1ffc2f3838d0bc2) (w 0x1be43d86eb0d0a 0x1aa442582c3015d 0xf6c037840c80ff 0x74c553406f8d0a)) (q (w 0x154c2a282070a3a 0x14dc2f384430a96 0x29441485df0842 0x83c2f1876f068a) (w 0xc9c190831b01be 0xa34357868500de 0x4d2037c1410dd6 0xb1c05741358d52))))))) (q (q (q (q (q (q (w 0x1ba1cac66d0d52 0x212a037c141137e 0xc9c11c86a905ae 0x1bac037868507b6) (w 0x1c9c2f141418d5e 0x179c1e285e10282 0x1db211cc06f0bca 0xe7616b82e30d52)) (q (w 0xe743b7839510dd 0x1bac1e28545064e 0x179c342806f09de 0xd3c234439d8d5e) (w 0xa4c11c839d0bce 0x179434286eb0d5e 0xd5c41489fa869f 0x178c1a7840501be))) (q (q (w 0xa4c2778239073a 0x1bc342854b0a8a 0x17942f386af0dd6 0xe343b481348473) (w 0x178c37585e70d5e 0x13a209ac06f0282 0x241a48a171352 0x10c29884a510ca)) (q (w 0x110c1eb84ed0842 0x1abc11c807f0bbe 0x1a140a085e30dd6 0x4d433685590bce) (w 0x104c1ed86eb0d5e 0x248434283db026a 0x4d635786eb07b6 0x108427481d3040d)))) (q (q (q (w 0xd141b180a51052 0x4d420280df041e 0x1bc342854b0aa6 0x1bac11c828d0d5e) (w 0x152c2a78782826b 0x26fc11c4141851a 0x70c2614135826a 0x1abc03786f30f5e)) (q (w 0x504107c5d30d0a 0x17842ef85e50832 0x1bc46c81510882 0x1a141d2866d00fe) (w 0x10c37586af026a 0x50449d87868283 0xe94336807f00de 0x1bac35781350d0a))) (q (q (w 0x9fc1fc820e8283 0x177c14682d70f16 0x1bc3d981510882 0x1a141d2866d00fe) (w 0x10c37586af026a 0xd8c48d879a841f 0x1bc02183db068a 0x1bac3428135074a)) (q (w 0x178c47887868473 0x50411c827d041e 0x1514336807f0842 0x4d41d286af078a) (w 0x1784342806f0dd6 0xc0c26e848080ff 0x10b20a0c2d705c6 0x9f41ab838304fe))))) (q (q (q (q (w 0xa342a785d30282 0x108c2ef866d0826 0xf6c357807f072a 0x4d41d288d90882) (w 0x506342806f0dd6 0x5040e18985034d 0x1bc02188d902a2 0x1fc33683db072a)) (q (w 0x1a1409a83a50d5e 0xf6c03f87d70dd6 0xd8c3eb88e88283 0x1fc1ca81410f0e) (w 0x1bac1d286af00de 0x1fe34283db026a 0x2ca0a0c103149d 0x2dc3af81410cda))) (q (q (w 0xf6c209807f1202 0xe94357806f0086 0x10e3758685026a 0xd5c1b188290f0d) (w 0x10c193832101be 0x1bac3578135074a 0x1f42021c68500de 0x13c4f5406f80aa)) (q (w 0x2fc04a801e80ff 0x514508401f817a 0x27c42258439012b 0x214c1a2857e816f) (w 0xd8c27440bd874a 0x20a43fe40bf86ae 0x4d61d2835706c6 0x1ca20a0c2a10705)))) (q (q (q (w 0x1802107c2730e2e 0x10c2aa42398a12 0x14b42698382851b 0xa4e2ab82a90542) (w 0xd3e24e84a10c85 0xe221caca890985 0x178a1c4c013001e 0xc4e2f085bf0626)) (q (w 0x17841ceca2707c1 0xf5e1e2852f0bb2 0xf6e2ad855d0c95 0xf5e29883d70bad) (w 0x174c0e1878d0955 0xf5a1f0c04f135e 0x25c20943f98212 0xf5c1e7855707f2))) (q (q (w 0x110e59585d88833 0x136c21b84478d06 0xa84149838307b6 0x99c29785570552) (w 0xfe420989670a62 0x99e20c83d70aae 0x104a20cc5091091 0xf3c224c0970212)) (q (w 0x1574149800a88d3 0x10c2ab85e312ce 0x11a413383f90826 0x20da133c55707ae) (w 0x19dc50342938086 0xef602183bc87af 0xaec2ab889507cd 0x218431c43f98086)))))) (q (q (q (q (q (w 0x164c2ee44698bfa 0x20ec1e944778086 0x155c43187fb06ae 0x129629787b304ce) (w 0x129423bc6db08ed 0xf541e280f70202 0x11da252c26707ae 0x1b8c3b58223044a)) (q (w 0x13362d785dc88ef 0x130c23b84d390be 0xf1425286e30f5e 0x14bc13383d707aa) (w 0x12960a7811c88ef 0x2154082878d0e3e 0xf5423b852f03a2 0xc3c2f1447784ce))) (q (q (w 0x17642f083f9061f 0x11dc29783c50bba 0x10c450426784ce 0xe8c4b3831287f3) (w 0x10c40e43138bba 0x13760218a5688ef 0x1c144b381c300f5 0x99c29784050746)) (q (w 0x99c29783130bba 0x2c11c864680f7 0x14ac1dc42398086 0x1c140e4876b0446) (w 0xb7413b852f0f66 0xd7403d83f107a6 0x20042f1431384ce 0xe341e2804309bf)))) (q (q (q (w 0x1ec189855f0bb2 0x1ee29885d704ce 0x15d2133c0431569 0x1ec2ac431380f6) (w 0x9dc13c83d28a37 0x148e0218a148a3b 0xe5229bc4f71021 0x1b1c1334545826e)) (q (w 0x107c171833e8a97 0x115c3e9433f9162 0x20e22a6c4c50986 0x1304221454f85ba) (w 0x154c07f86c68aa7 0x281a2b5c0430bba 0x21e22bcc86310a6 0xf4c2a785898392))) (q (q (w 0x15ac2bc84210f36 0x17722b5c31300f6 0xc4c2b585938abe 0x1754091856c8ad7) (w 0x121c59c841d0a7e 0x16542b884f30202 0x1afc0be85a70eda 0xc2418583110b02)) (q (w 0x16141fb83970736 0xc342ef84610962 0x2652091c0430bce 0x134c139417d85ba) (w 0x2bd2185c0f71136 0x22a429f81cd090e 0xf14091830b049e 0xcfc28e83d50992))))) (q (q (q (q (w 0xc4c2ee807b0ad6 0x215433b41238bb2 0xf4c11288790a9a 0xf5409185890a9e) (w 0x3fa091c3130ad6 0x7443c6430b8086 0x157c18985dc861b 0x151438b41238246)) (q (w 0x1b8c42a810107ae 0xd8c27381f5023a 0x153c2bc83d306ae 0x4a42e988bd0386) (w 0x1f921cbc3d5156e 0x7b21fbc005010e 0x139c0fa83f70616 0x153c1e9835706c6))) (q (q (w 0x2c5429085d30386 0x1ec2a18397067e 0x8b403c43978a3a 0xb740e88105098e) (w 0x48a03cc2e505c6 0x48e1898231072e 0x187a172c3db04cd 0xb941a7c49d069e)) (q (w 0x22440b842e58246 0x1e5c59a83cf07a2 0xafc24486b10576 0x2c17282390d06) (w 0x48c1ed83c507d2 0x13742f142398086 0x3fc35842e5869e 0xe5e02183db0c36)))) (q (q (q (w 0x177429c85191061 0xe5c1ed85e30912 0x8e417285e10bce 0x104a11cc123078a) (w 0xfa43eb42e58666 0xcfc1b043978472 0xf6c03d8239072e 0x2c7402184c10246)) (q (w 0x8e403d8397067e 0xf4414a852c8473 0x13343914295879e 0x894116811d10aa) (w 0x178a1b0c0430456 0xd841ea43978b1a 0x8e409183c50626 0xd8608483f28473))) (q (q (w 0x186c31083dd0b31 0x178c46785dc87bb 0x18f42898602883b 0x1d3c07f85d4893b) (w 0x10c2ef85dd0b0e 0x1574189863489a7 0x48e09182390abe 0x10c2af88010939)) (q (w 0x13ce44085e28473 0xf541dc8ad50059 0xd7428d83fb0a3a 0x149427145198246) (w 0x148643184bd0842 0x176402184df0bb9 0xd741e982e30a42 0xf141c683730caa)))))))) (q (q (q (q (q (q (q (w 0x48c28d83fb0a32 0x157c58d44df80f6 0x195429084df0a73 0xf4c171807b06e6) (w 0x48c1ae851b07f6 0x2c5453744df8a32 0x1c140d881c30ba6 0x13ca290c4c100f2)) (q (w 0x87c2ee85d90472 0xcfc24181530a42 0x1da4171851909be 0xf5428e83d30caa) (w 0x1ec1e2851b07f6 0x48c1ae838d0982 0x8e608684128247 0x212431987dd0c8d))) (q (q (w 0x233c36944c18086 0x10c1fa42bf857e 0x26ac04384ea87eb 0xc3c2ec44df870a) (w 0x14661508660861f 0x2af2172c11105c9 0x1ac42aa4521820a 0x15ae34787cc8a8b)) (q (w 0x15b603d857507a9 0x207a2b8c3e90f7d 0x9f22c0c3e906ae 0x16361e783d11192) (w 0x14741ae88630771 0x16660f089f88b2f 0x3a42ac8b190492 0x113c2eb859d81ce)))) (q (q (q (w 0x296a2cfc3d70f66 0x45c3ef45a39582 0x16be45a89388b53 0x16522d8c1230bad) (w 0x166412345238a46 0x10c23445998492 0x16d6344884088d3 0x2c609d80b10af9)) (q (w 0x114479803d1589 0xf4c16e85968afb 0x15e62bc835d0756 0x23cc4c583a9048d) (w 0x276c29680e90206 0x259c04b84550d46 0x3a61f483d1074a 0x47442a859f0929))) (q (q (w 0x139c21081f5117a 0xf4c1ab83630f36 0x15640e183e90a9e 0x1eaa1d4c12300f6) (w 0x3fc2fb89f50a12 0xea42e9858d0c1a 0x182430884a70ada 0x165e02181230ab6)) (q (w 0x165c540842b1091 0x182430886170ab6 0x78408e442b8246 0x23cc38b4597964a) (w 0xb42cb86e301ce 0x97445e858d0ab2 0x15d436d8a2e8b3f 0x167c094812b0d06))))) (q (q (q (q (w 0x15b41d4807b0856 0x16342bc412b8086 0xfa41d284488857 0xf4c03c859a8893) (w 0x129c15d84490c1a 0x10c30486110ba6 0xf4c4a2854e80f3 0x1e6c03c898d01d2)) (q (w 0xea4095842b0842 0x1e62b6812300f6 0x16ba074c59d04e5 0x1302095c8b5158a) (w 0x22744b342bf857e 0xe9414a817109aa 0x5c61f483cf07a2 0xa5614b8139087d))) (q (q (w 0x17841d4c8470bc5 0xb4e169811c879f 0x1062215c6a50b69 0x185c2e985f713ea) (w 0x10661ed86090c22 0x16d4124872f02c5 0x974139814b0d4a 0x24014815a82c7)) (q (w 0xa542c583490aee 0x106c0bd879b0f9e 0x1cf4233846b082e 0x184430982bb0912) (w 0xd3c26483c50c12 0x117a014c195084e 0xa5c09c843d029e 0xa6014825d0256)))) (q (q (q (w 0xf6c30680ff0831 0xd3c2a240ff8086 0xafa0adc04307b6 0x56c0b180f70202) (w 0x15f44ef83db078a 0x147401480ff04ba 0x1ec09180790aea 0x2b41dc415b8ada)) (q (w 0x58e3f7838b06ba 0xa5c0b183411025 0x19aa0bdc0430a3a 0x9740bd824709c2) (w 0x58c03d812301fe 0x1474014851d052e 0x48c03c856d0aea 0x165a0b1c15b00f6))) (q (q (w 0x5ee139814b0e2e 0x39c124871702e9 0x2c40b1802d02f6 0x3fc12e815b0006) (w 0x1ec2ba851d0052 0xa603c856d0246 0x1664073849510f1 0x45207fc25d0456)) (q (w 0xfe208ac6350c9e 0x4141ee8115144a 0xcc0f080a301ee 0x9244c5824702a6) (w 0x8b412e86a50856 0x2a12051c5d30632 0x3dc0828115944a 0x5fc124415b878a)))))) (q (q (q (q (q (w 0x56c13982f7019a 0x28c00185dd0abe 0x3fc051c25d078a 0x1ec01481710bae) (w 0xa603c856d0246 0xf1430482930c21 0x1a0c071855481ff 0xd3c09180ff0ad6)) (q (w 0x1f3c1a0807907b6 0xa4210807b0f36 0x1b2c07440ff8086 0xc4c051825d0456) (w 0x15b409185d7131a 0x1ec014842100f2 0x2a04395402981fe 0x1ec2ba833f04a6))) (q (q (w 0x48c30b855b0052 0xb5c36840798086 0x9744f740a385c6 0xd8c27381e10d96) (w 0xc4c05183d306ae 0xa42b6807b02d6 0xd743fa40e980f2 0x11c43b640ff86ae)) (q (w 0x39c082824907ae 0x1e6c27381e10126 0xb41e9835706c6 0x15b412e87d702fa) (w 0xcfc28e80e900f2 0x56e03d80290626 0x277c18b86830629 0xc4c19f815b0086)))) (q (q (q (w 0x3a6074807b0052 0x56e1ab8363157d 0x1e40748365151d 0x13cc31a40798052) (w 0x20042ee40e9893a 0x10c4ef85d901d2 0x235c1b1878681d3 0x1ea20b1c51d07a6)) (q (w 0x183c2fb860d0a26 0xc4c19f812304a6 0x10c071807b0052 0x12440e689e08247) (w 0x1b8a0b8c2d70a9e 0x2c8a073c8c101ce 0xf4c1ab836311ea 0x23d43b5417182e2))) (q (q (w 0x5c432a83730e0a 0x13dc43b40e781ce 0x1244074838d0f0e 0x14e40b182d70146) (w 0xf1428d812301ce 0xcfc28e80790ada 0x1ee03d80290626 0xf4c16b849103bd)) (q (w 0xc4c03c85b102b6 0x1a22014c07b0052 0x3fc53b4079913e 0x193203dc0290fea) (w 0x181a051c5090a1e 0x28e05186050a06 0x39e31284a70c8d 0x3a64b38833118d))))) (q (q (q (q (w 0xf0207fc46d0429 0x10c1b741238086 0x58e021837082b7 0xf0a0b8c04306d9) (w 0x10c177417b8086 0x5fe02182ec82fb 0x20d20efc04314fd 0x10c46642538086)) (q (w 0xafe02183be8527 0x258a176c043150d 0x10c15e42ef8086 0xbde02188ca857b) (w 0x20b2189c0430ad1 0x10c3e543158086 0xd9602187d4867f 0x2a1b6c04308c9))) (q (q (w 0xb6443e400b8086 0x10e19384c30ff2 0x21e21b7c1ab0ba5 0xcc52e43718926) (w 0x6c00482c505d2 0x78c09f806700d2 0x724013811d03ba 0x205c14c81d10386)) (q (w 0x20ac25e842108ae 0x25c3ba83710986 0xec41d284e709c6 0x15040b84033876a) (w 0x76e0ed85d483bb 0x87c0ed81dd0bb5 0xd041da83a5071a 0x102c03940338066)))) (q (q (q (w 0x7760e185d280e7 0x155c29580731175 0x2d0408e40338066 0xf2c23b4073844a) (w 0x12f4249876a8533 0xb1604b87751456 0xb1214cc2bb0531 0xce019852509ee)) (q (w 0x2b8a162c0970829 0x9c4261437184e2 0x1d641b8827d091a 0x2352162c52f058a) (w 0x243442b43718392 0xefe29b811c8773 0x155c1b883b90842 0xee604b8a6d0ffe))) (q (q (w 0xf0620185271681 0xcc162822b0771 0x14b427b88e08067 0x2b8c4eb84550316) (w 0x150c14182f2858b 0x1fac21685d485e7 0x176c1dcc5430bbe 0x108459f89ef0ba6)) (q (w 0x130c3c2811d091e 0x89410f827104de 0x21ac20684150aae 0x13d429684410f3a) (w 0x9e41d68757017a 0xbcc2ec426f8066 0xad416583e10bbe 0x176c0c0842114ba))))))) (q (q (q (q (q (q (w 0x474140827315d6 0xbce3ab827b0806 0x17842ec87eb07cd 0xbcc3eb83c38bb6) (w 0x1e744358225043e 0xc2413c8757017a 0x9bc3f4852d0976 0xce01983ad09ea)) (q (w 0xda427480810141 0xce01985e48143 0x59c3fc800313a9 0x52c3d784c6817b) (w 0x1fac0b1426f822e 0x42437142f38a82 0x179419882c4875b 0x6a41dc85d2858b))) (q (q (w 0x14003814300ca 0x2fc2ed80bd0d3a 0x153c3c283d9043e 0x155c08d81c90986) (w 0x110443184210a62 0xf0a05ec52f0f66 0x17942978a3b1022 0x10842d184e8817f)) (q (w 0xf6443184f506ae 0x4242048111017a 0x14bc2ab82c50456 0x7242a7821f045a) (w 0x2fa05ec0330bca 0x104c37180290612 0x179401980bd0d42 0x894115811d0aae)))) (q (q (q (w 0x123c43684c2817b 0x724435879b0842 0x2f41158225023a 0xf6205fc0330bca) (w 0x153c44580bf0dc6 0x8ac05e811d0392 0x175a05ec033044a 0xfec2ac40bf873a)) (q (w 0x1eca0d4c033017a 0x17940d4852f0a56 0xce01980bd080a 0x2f62ec854302f9) (w 0x177a0d4c0110285 0xb162ed85d905e2 0x296a198c28302b5 0x194407839d800e))) (q (q (w 0x69c0d584250272 0x1e141ac848f0782 0x894408822d023a 0xb7c51583350eea) (w 0x8ac5348ad9098a 0x1d621dccae30896 0x57413984c30a6a 0x21e41e0c181030a)) (q (w 0xee40a180110356 0xf044f041439422 0x50e5088143034e 0xf0619684b51041) (w 0xf0e0d38ae10355 0x21e42478161097e 0xcc26483b90286 0xad44ee80bc8287))))) (q (q (q (q (w 0x29741848335064e 0x174c24784c314d2 0xc44f640bd8286 0x96c0c9804b000e) (w 0x2774162404b8236 0x12c29a83090aea 0x130c19a8327065a 0x10944f883ad0ba6)) (q (w 0x50c01984c9017a 0x1b7c179404b822e 0xd642bf81db0bb6 0x2ac447187e90efa) (w 0xc9c25a840b0806 0xb1611680330992 0x76c2ed834305e5 0x1ffc2c0889685e7))) (q (q (w 0x132414e82f307d2 0xa7c1ce82cc86b3 0x28f21cec3050606 0x59c2bd8063006e) (w 0x246429a8357073a 0xd641f585590eae 0x59e11680330992 0x1fcc29a857505e5)) (q (w 0x1450182cd13da 0x131429581670006 0x8b41398111058a 0x27c40258493031e) (w 0x45c1d680bd084a 0x2b8c01984c90236 0x1d242ef404b8286 0x27742a385430baa)))) (q (q (q (w 0x54c3c28a690dba 0x2f4025811c817b 0x174c115822504e2 0x43c10f81110212) (w 0x12c0e181428097 0x15742f1404b843e 0x1dfa0a1c04b017b 0xe24057416782d6)) (q (w 0x2544a942c587da 0x37a04ac44b0a66 0xc12179c321026a 0x1c14209405980b2) (w 0x4740da869086b3 0xe761848a848713 0xeb61fb83ed0709 0xee6415818b0f61))) (q (q (w 0x2bf21e9c48f14d1 0x1b6c14643d787da 0xf86382841087bb 0x58a15cc2d50571) (w 0x261c18341638686 0x25721fbc1a507cf 0x2bfc0b344198a66 0x59e1f585571462)) (q (w 0x12fc26184230781 0xf061f5855714d2 0x5ea20dc3430b65 0x25fc408442b8576) (w 0x1e741cc442d8896 0x2874471439983f6 0x119622b891c8893 0x21d21f1c2bb07c5)))))) (q (q (q (q (q (w 0x48a233c5430a82 0x2082235c0cf056a 0x27ca236c47d05aa 0xa8421b44718372) (w 0x8044bc4477901e 0x59c01d85650ea6 0xfac20f89610ade 0x1c3c236416782d6)) (q (w 0xd3c20f8316891b 0x12f60b08b1e893b 0x284a260c6cb0359 0xc64146451b8aae) (w 0x14de1558ace8a3b 0x130a2a2c25d0a41 0x14c447945558656 0x15a6340828c8acb))) (q (q (w 0xfba2b5c22313d9 0x974124456d80ba 0x96c0da89ee8aef 0x4c14d457982ba) (w 0x11c658784708027 0x7841008537048d 0x6a40d342018a62 0x127c18a41a98356)) (q (w 0x10940a388d08a6f 0x4a2bdc53312a6 0x2cec0d6843b0542 0xc1221dc44f025e) (w 0x12a414641a38346 0x15fe14088788afb 0x1606123883d0489 0x118e29f84630245)))) (q (q (q (w 0x4a29fc4ad0ce9 0x288c37081ad0ace 0x156c2f34013823a 0x9cc0a58b428b17) (w 0xd962af83648b1b 0xc0c18282a30ed1 0x15ee298857a8547 0x1ea2cbc41f0add)) (q (w 0x16661f487ff074a 0x1b400680c90045 0xacc21e8305028e 0xec422882890826) (w 0xf6c005400d87d6 0x1b61e585cc8047 0xa32159c6ed0519 0x141c146459b8c5a))) (q (q (w 0x167e45385e48b3b 0x72e0e581c70d3d 0x99a2d1c18f0f5d 0x6fc4c745af8a1e) (w 0x142e28585e48b63 0x156c32480330c99 0x2142c145b38aba 0xcde3d683368b07)) (q (w 0x5ac0d581450ce5 0x16de0458b308b6b 0x1c1215cc03b0571 0x196414645c38caa) (w 0x12362ab848c8b8f 0xc2e2ee855f0615 0x259c42d810715ed 0x58e14181628b93))))) (q (q (q (q (w 0x1762141c53313c5 0x17722e5c3c7083a 0x17a654285cd878e 0x26e43b182c70849) (w 0x8660b582188bd7 0x17b62ab897b0051 0x2cb22f7c3170519 0x14e426945f18a72)) (q (w 0x3dc18684cc89a7 0x1ae41268a9c861b 0x17d656883b88be7 0x17f60a3872f0239) (w 0x21e2300c5110bbd 0x182e0d5860582ba 0x2a30acb5d0615 0xb541824619843e))) (q (q (w 0x87c2c5461b860e 0x156c31246198c32 0x185630a86188c3b 0xbb230cc58b0015) (w 0x17f230fc9550d86 0x159429881b30302 0x158a0d9c1e7042a 0x16437245658722)) (q (w 0x17f613d88de80b3 0x32310c53312dd 0x14cc523400d8642 0xa0e0b282828c53) (w 0x1a5229fc26b0a7d 0x140c3a04631893e 0x4ae298812a8a07 0x86209ac2790269)))) (q (q (q (w 0x12b43a4421994be 0x9be0a7826e8c67 0x29e21d6c08f0759 0x1444198463587d2) (w 0x16600180588663 0x10ea19fc561067d 0x9e419b443b837e 0x4b608b812c866f)) (q (w 0x120200fc0f9003d 0xec52e84bf0862 0x5840d3848f12e6 0x21e41ed40f98372) (w 0x141628286308ac3 0xeb2135c26b0c65 0x156c44943ad810e 0xcfe251833e8c63))) (q (q (w 0x4b219bc27b066d 0xfa403d412d836e 0x10e1f58042836f 0x18ce11181010b19) (w 0x20a231bc4d50705 0x424207463989aa 0x67602a819c8c77 0x130a31fcb7307b5)) (q (w 0xc2c20182711522 0xc642c5828c8c87 0xbac37883e90d86 0x186430a830b0c86) (w 0xfa4361828c8c33 0x18641ed86c90016 0xc2c30a82eb0632 0x124e24984c28c33))))))))) (q (q (q (q (q (q (q (q (w 0x4722d2c55b0b49 0x226c03b878d031a 0xf6c10d833503a2 0x169203bc6190616) (w 0x1dc30a827500aa 0x174a13ac619009e 0x1540c0864392e6 0x86c13a85a50c7e)) (q (w 0x13c03b86190c2a 0x19f42f7405587b6 0x6d43a9827280ef 0x27742e98a8f04eb) (w 0x13c30c861505d6 0x191613a82568c7f 0x18fc10d804f0382 0x11ac38646498c32))) (q (q (w 0x16fc13485d70796 0x71c42a838f04e6 0x86c2ab8217023a 0x19242e986190c7e) (w 0x2aa202ac0550016 0x11ae30c81d10f1a 0x11ac0c6818f15cd 0xcd40e8889b043a)) (q (w 0x191a235c6190616 0x18fe2ad85d10532 0x18ba324c55b0c2d 0x120421783830b1e) (w 0x17440678123056a 0x6043eb85b30ab6 0x2d041ab83c50c92 0xcb41ec84050df6)))) (q (q (q (w 0x1b8c14089230016 0x724139818f0616 0x185431f86190436 0xa0400586490dc6) (w 0x234c13941238c32 0x17422c7c6190392 0xadc2ad85bd003e 0x33c2ad85d0803f)) (q (w 0x1540be8614819f 0x2c2a189230612 0x29c00f42b78c32 0x18bc1a985b3016a) (w 0x191c3b780970fae 0x8740bc855b0b7a 0x11ac2d28923065a 0xc2c091840f071a))) (q (q (w 0x2c15b82bb0dc6 0x18aa00fc6150c32 0xaec38686470b3a 0x12bc2c5817d056a) (w 0x174c2ab83e90632 0x248c184858f003e 0xc2c30a81c904e6 0x7e547861900aa)) (q (w 0xad415d84830c8d 0x17941a1817b0a06 0x91406681d30bb6 0x2c2ab83e90492) (w 0x9cc022818b07b6 0xc2c30a825b0b1a 0x2aa430c8217003e 0xfa42cd400b842e))))) (q (q (q (q (w 0x7c1ed830b0632 0x177a022c615095e 0x179c2f1833f0c3e 0xc641f4801f008a) (w 0x107c51a40458616 0x86c005801f0aa2 0x185417580770c32 0x174c00f83db07d2)) (q (w 0x1561858319008a 0xe2203bc2eb0bdd 0x1dc2a88137042e 0x174c10d80550c5a) (w 0x2c30c8615008a 0xf6c185831907d2 0x2e00f8023003e 0x173a00fca95087d))) (q (q (w 0x14442ed40238aba 0x87c00540458bbe 0x15601f8a9a8017 0x179a03bc2d50591) (w 0x16142ee40a792be 0xd1427a80a0816b 0x4742a683710842 0xc2411589450f62)) (q (w 0x157c4678a850bc6 0x29c2ec83c9044a 0x16fc1f680fb0bda 0xe342d383e90bba) (w 0xfa42ee80fb0b0a 0x28c43a685b48143 0x47422789828247 0x250a0bcc55714c6)))) (q (q (q (w 0x58410c85971572 0x5e42ab811d146a 0x2a6c2414179883e 0x58407c81b90986) (w 0x126c41040f9891e 0x85e1f68b0c82f7 0x3cc10dc02d0141 0x15bc3a6874b0356)) (q (w 0x29c40c5818f030a 0xd9c1f485ed0936 0xfb4410834509c6 0x17720c5c55704f6) (w 0x27b2053c5a7014e 0x8762ab856f0e96 0x73413980f7014d 0x123c08e8123005a))) (q (q (w 0xe1a10fc5571042 0x15bc001829d0166 0x48c016821f0476 0x123c08e800b1356) (w 0x208409883ad0316 0x9ec13c83e907da 0xd14489884512da 0x2c7414641238aae)) (q (w 0x85c1f483190db6 0x3d20c5c5571226 0x37607080dd0062 0x62c4898807045d) (w 0x2af2070c5570016 0x87e36d810b0e8a 0x10cc3c284bf0229 0xabc03284c10356)))))) (q (q (q (q (q (w 0xb436586db043e 0x40424a4115822e 0x87c3848114843f 0x5dc4c74115805a) (w 0xb43658115023a 0x1c043838701c2 0xfb400589ab000a 0x2114489896d07d2)) (q (w 0x155c1a284e309da 0xfa42ee818b0246 0x1b6c10b8468810f 0x79c07183e91226) (w 0x3862ab8845010e 0x1f8208ac0e30f55 0x5a42ab8021049e 0x138c27682950d12))) (q (q (w 0x2114043818b068a 0x24a010c0e10aae 0x24e07b80fb04ba 0xa5c21f8015070d) (w 0x4f40a285a88477 0xade16980a0852b 0xfd414a8439089e 0xf1c049823b0d12)) (q (w 0x79c0708021005a 0x1b6c091818b010e 0xd144b688451226 0x861f483ed0aae) (w 0x10fc4d8812f056d 0x155c3e7868906fe 0x1e2043c1e70042 0x1e60978983029a)))) (q (q (q (w 0xe1a070c5090519 0x1a22091c4e30a4a 0x21e0438809056e 0xfa401685570af1) (w 0xb403c8087023a 0xef203cc3e9010e 0x1b1c09183410b9a 0x25542ea82bb040a)) (q (w 0x10fc08f80150bb2 0x1e414b8319086e 0xfb42ab81d303ce 0x10ac4aa407987d2) (w 0xd0428d80cd0bb2 0x4741f6855709d6 0xdfc21b843f0292 0x1e62ab807909d6))) (q (q (w 0x112c4aa85cd1495 0xdfc21b84e509da 0x250c1f4855709d6 0x83421f40878aae) (w 0x21c1bf834903da 0x149c21c40cd80f2 0x155c271820d0247 0x138c04380210a02)) (q (w 0x2820a6c557019a 0x1ac0c9418b84c6 0x282035c065034a 0x6ac0c1820d81e6) (w 0x1ae1f685ed00d6 0x9cc03581910419 0x4f42f681b50316 0x5842cb406b845a))))) (q (q (q (q (w 0x4740358122827b 0xaac04087cf1012 0x5344d58005000e 0x1e404380cd09c6) (w 0x1762010c0210aae 0x173420e406b87da 0x6a2035c3e900d6 0xeb4275407982c2)) (q (w 0x7ac27540878692 0x52c39040cd8692 0x1400380648247 0x45610b81148297) (w 0x17540a6c5130bbd 0x1774010800b022a 0xb4266402187d2 0x31e2ab80c6822b))) (q (q (w 0x29a0b0c2a10671 0x79c01684690126 0x85c1f485790db6 0x24e2ab8319023a) (w 0x62e2ab85790239 0x130c52e80311535 0x64e0e4848f0326 0xc452e82db0595)) (q (w 0xde400d40318322 0x1e1c033802706f6 0x294c004827710aa 0x9241f6803f0596) (w 0x6e1f4802d0aae 0x3c03a89dd09a5 0x28fc15283870166 0x235c29687870562)))) (q (q (q (w 0x6c2488af30906 0x107c09f81930062 0x7ac270811d07da 0x24c2ab824903ce) (w 0x62c2e983e9005a 0x17c200dc02109ae 0x9e26685dd144a 0x9c03580f7071d)) (q (w 0x1eda013c3ed07d2 0x2044225839f0392 0xb400d8421004e 0x4741f480930316) (w 0x255200dc02109ae 0x10841f685d90f6a 0x105c00d815302ca 0x47412d8021023a))) (q (q (w 0xe1c1d580a08037 0x9ec273829d0a02 0xb2c54e834904ee 0x1c34501803f0012) (w 0x59420f824504be 0x6c28d83ed0aae 0x139a013c021023a 0xc62ab852906e6)) (q (w 0xd1422888550649 0x1fdc273852d01b6 0x108428d85ed07d2 0xfb436682cf0af2) (w 0x96c1228183030a 0x2522033c5570062 0x155c1c3843d0b06 0xba4384839c80d7))))))) (q (q (q (q (q (q (w 0xa2c14b827d0d4a 0x135427a852700d6 0x29a429c803100ce 0xb3c0c281831686) (w 0x96c01686cd048a 0xfa41f685570af2 0x17b408e801b0a36 0xc601080270842)) (q (w 0x155c12d858d0489 0x1402035c0f700cf 0x10d4273838706be 0x36c54e81a70692) (w 0x934122825f030e 0x146c010855702ba 0x1d401680a680eb 0x6c1f4806b0062))) (q (q (w 0x840138421023a 0x86a018c3e90bba 0xc405886a50be6 0x6c28d83e90aae) (w 0x840138421023a 0xdcc1d088588037 0x152c2eb40278aae 0xfa4050822d0db6)) (q (w 0xc6005801b042e 0x17642e685930a45 0xfb401882630a42 0xfa42ee811d07d2) (w 0x55c3da85d880d7 0x1d620b85d70bc2 0x2842f488551695 0x17641f485dd0b26)))) (q (q (q (w 0xfa41f6806b005a 0x125408a406b823a 0x22049c0f710aa 0x4402b84350156) (w 0x9c3a981a9034e 0x604005822d005a 0x24c15781c704e6 0x47403580f707d2)) (q (w 0x1ac04980a10042 0x16fa013c11d07d2 0x120c03a4057846a 0x1240d582cb0ba6) (w 0x52c13881830322 0x98c42a80ef01e6 0x1c04580810062 0xfb42ab802703da))) (q (q (w 0x6c010811d0bda 0x16a4210401b8016 0x9e010801b039a 0xc6410b83e907b9) (w 0x8ac013841f0d06 0x6e00580210036 0x10842ec83a912a9 0x8400d841707da)) (q (w 0x177450684f28043 0x38c00d83ed0bb2 0x6e01083e90016 0x29c363830d09e5) (w 0x295411280e30bb2 0x8600d83ed07d2 0x78412c853b018d 0x6c1118020804f))))) (q (q (q (q (w 0x8606e80ee8037 0x133200dc00b0035 0x1e1424240318446 0x22bc23e404988fa) (w 0x24fc206406b882a 0x17f4216897f001a 0x3622583eb064e 0x1d61ae8655128d)) (q (w 0x22e20f88090091 0xdaa050c1bf1609 0x12602480ab89ee 0xa1c3a383bb0645) (w 0xc6417685e08163 0x2af206dc5e3018f 0x1b1c06340dd81ee 0x287a063c5e30016))) (q (q (w 0x53c3cc80c70cf2 0x70408e822b028e 0x8c40ca825904b6 0xfcc19985c8818f) (w 0x31e06380dc81c7 0x3762f283c509e1 0xca44ff8335066d 0x3be42d86350ede)) (q (w 0xa3208ac04b0519 0x175428983190066 0x76c552413f8bbe 0x51e1c683b5074a) (w 0x6c4027874f03b9 0x103416b854f0606 0x17540a385df0aae 0x4fc2978210828f)))) (q (q (q (w 0x51e0a3813f8bca 0x60e18c82110519 0x14cc2eb81d70469 0x23744b485bf0306) (w 0x1a84025813f0992 0x175428981470eea 0x4fe00585df0aae 0x4fc0a3c5890f61)) (q (w 0x4560228114827f 0x155c18c87ff0822 0x179429880be8317 0xf442ed84410852) (w 0x1dd41d883a500ea 0xf142ef85d90bc2 0x2fc08a8412817f 0xc642ab81470316))) (q (q (w 0x11542cc813f0de2 0x1bc40a3818b0f66 0xeec35440bf827e 0xa44414835701be) (w 0xc1416b8764822b 0x4fe06f801b0606 0x14c4066805b0b0d 0x13c25882690e9e)) (q (w 0x130c0d8874e80b7 0x177c027805b0bc6 0x2fc3b6405b8842 0x13a427686fd0bc6) (w 0x2a8c1a483ad010e 0x1784210805b0ba6 0x21e019858a80b7 0xe942ef81150589)))))) (q (q (q (q (q (w 0x2c2ea86c70a26 0x45609a813e819b 0xc8432a89251051 0x2c741488763060a) (w 0x6c066801b022a 0x2c35940cd8052 0x1d446d40cd819a 0x18e449341158896)) (q (w 0x1b1c03a852d0052 0x160209ac94f0d66 0x130c12c81e10386 0xff414087af023a) (w 0x51e298855907fe 0x21320c5c3eb0aa5 0x70c2a78395133e 0x1ecc58684a90ba6))) (q (q (w 0x62c1468b0d064e 0x22f409a81470bae 0x13240058319010e 0xc52098c13112aa) (w 0x3362f18885019a 0xaca098c3190262 0x2c0988b470632 0xd2a09ac5e30aba)) (q (w 0xd5c49280df0d52 0x62e1d28828828f 0x29d41a182bf0bad 0x62e2df818b0bb6) (w 0x62c2f389c116c9 0x16fc1e283eb028e 0x51e09885e512ce 0x51c0c5c6c90519)))) (q (q (q (w 0x4c45a38319026a 0x4d62f1855d0016 0x4d4098811501b9 0x178453a85d881bb) (w 0x174c14684a9095e 0x51e18c82730386 0x17820c8c7370989 0x176c2ba85330afa)) (q (w 0x6440e185d30e32 0x51c204810f0b4e 0x27042eb80dd049e 0x4542f3858b0e72) (w 0x4c42f28b47026a 0x16fc18c800b0baa 0x121c3b640dd92ce 0xf1420481158c62))) (q (q (w 0x4c62f285e701ba 0x4d62f387e704e5 0x4542e989af0e9d 0x4c409a81b10386) (w 0x179c06e85df078a 0x142c06885d50bca 0x1ce42c580dd0bbe 0x178a068c00b0bca)) (q (w 0x177c28583190a6e 0x142c0c1411581ba 0x21e2098c0dd0bbe 0x34406e84230506) (w 0x1c6a098c1150262 0x175c12a8147944e 0x17944b385bf0262 0x6da098c00b0baa))))) (q (q (q (q (w 0x175a0c1c3a50d42 0x176c1a182bf0afe 0xf14098804b0306 0x179406e89670b7e) (w 0xa3208ac11501a2 0x64e35081318dde 0x4520a3c1470bad 0x131a0f0c3ff0fae)) (q (w 0x7ae29384f71046 0x4fc005805b0ba9 0x9bc0f588570052 0x2fc3cd827d05c6) (w 0x102420381e10842 0x45406e8967078a 0x108405f885680b7 0x2fc40b8130817f))) (q (q (w 0x1324043831904f6 0x16c0c18045022a 0x1dd40c940bf81ba 0x13240438319017e) (w 0x16c0c18045022a 0x93c5a940bf81ba 0x4fe27684f70a7a 0x4fc05f83270261)) (q (w 0xc6402d8183008a 0x132404380dd078a 0xc640984045822a 0x2c7408a84c9010e) (w 0x1db202dc0dd008a 0xfac19388251386 0x16e02280dd00b6 0x16fc1e2873116c9)))) (q (q (q (w 0x454264808712ce 0xb8c3b0848707fe 0x102406e80450eda 0x454066804580b6) (w 0x16dc122405b8632 0x4c26240878492 0x174c2278983037e 0x45c08c8ab70252)) (q (w 0x2fe20b84d08027 0x2172009c013069d 0x1792066ca6b05e2 0x87206ecb11050a) (w 0x456122899309ae 0x2ba08ccb690bcd 0x19b435483050076 0x24603480908077))) (q (q (w 0x2be53482df0f61 0x5c2098c8bd1045 0x6c3eb413f8722 0xa3428a82f68307) (w 0x64e0cc81530906 0x6664b88a7d04f9 0x116422e82ad0d41 0xae39c802a83c3)) (q (w 0x6ca0f5c00f0e7d 0x1e84567808d0112 0x127c26e41b383ce 0x83619581ea83cf) (w 0x85e0b582190a2d 0x8662088add081d 0x9f415086371131 0x9f447b801b109e)))))))) (q (q (q (q (q (q (w 0x2bc46b88531022 0x894098421b8896 0x143c2f2821b083e 0x10e2098c5150bb6) (w 0x86c2258131158e 0x14542ed850f0bca 0x176c10d81c30406 0x4c628785e50a2a)) (q (w 0x23e44dc84bb0345 0x5449b41a38522 0x80e4dc89bd1216 0x179a10ec61b04f9) (w 0x4c60a685090262 0x1fd211ac4650239 0xa4410e41418282 0x6c4148345043b))) (q (q (w 0x7cc11f82148477 0x7c50c8005002e 0xbe419c401f952a 0x14c421282a71296) (w 0x5740d4897308e2 0xbe40b041f3822e 0x21c2988425086e 0x1c40f987170202)) (q (w 0xa0412d89730352 0x1c7c16f811702ba 0x58600584bf098a 0x1940a5803713d9) (w 0x96c0d389730022 0x46005811b02ba 0x2c34f88bd088d 0x1a7c22b86db0022)))) (q (q (q (w 0x179a008c1610022 0x179439c85dd0aca 0x179439c836c80cb 0x7ce29885e10dbe) (w 0x14c42ed868100c9 0x30c065808707ae 0x57412d89730786 0x2d5408081610016)) (q (w 0x53c34f4065845a 0x58418c801100ca 0xa441fb4011814e 0x257c2d340659372) (w 0x4607b8010810f 0x284422586050351 0x460b0800b0022 0x29e3c682810949))) (q (q (w 0x8562f3895f0b75 0x1772013c0270f7d 0x7fc01380a3042a 0x2c43c811d0db6) (w 0x42c2a280f70882 0x5840a780a70022 0x1c5c22583c2804f 0x42c005802702ba)) (q (w 0x460b080a70022 0x3ba013c55f1659 0x14cc10b40ef820e 0x5861c88364820f) (w 0x85620787a50ee9 0x137210bc25d01e1 0xf8435042498946 0x9561ac8410849b))))) (q (q (q (q (w 0x1c7a008c1c30021 0x11ec2ac425f833e 0xa1629988e284e3 0xa561f582a30825) (w 0x10ec2d8844f1555 0x1041f3429d837e 0x112c56442ab860e 0x6b44cf83048563)) (q (w 0xbe421b42b3898a 0x245a15bc7b10896 0xae424042bb8636 0x170c35189668593) (w 0x70c38b871e859f 0x9e405842d38016 0xfa4462833a8163 0x2b5c11942db85ba))) (q (q (w 0x1792119c1d70ea2 0x1f5c2f242dd9436 0x8ac42a89e085d3 0x16e4054860285d7) (w 0x55c2af860c85db 0x34446142f78bc2 0xe941d183db0ae2 0xedc15687b281a3)) (q (w 0xab6202835d0446 0xa04156826f0239 0x8a137c40507b6 0x16e42d082ed003a) (w 0xb441e889450016 0x176c1c685e102b2 0x2994068826f076a 0x9bc1d8835d04fa)))) (q (q (q (w 0x158200ec55d01a2 0x9cc12d85a3098e 0x9bc202852b003a 0x344137822501a2) (w 0x28dc1788640803b 0x12ec2bd855b0c4a 0x15841848327066a 0x29142088225143a)) (q (w 0x654005811b0f1a 0xa04091811c8047 0x269c05e415987b6 0x7401181590456) (w 0x760a980d10bb6 0x287429883e30bc9 0x47430e8023078a 0x48c4f086a10502))) (q (q (w 0x7414085e102a6 0x12ec2bd81408047 0x4744c8878d0892 0x6da068c2810016) (w 0xa41ab80d1117a 0x104c20786a3012e 0x1a8401185db07d2 0x8e00e8153032a)) (q (w 0xa4245838f0ac1 0x104c3c7840f05e6 0x3461ed85db07d2 0x4940ec81d502a9) (w 0x150410482070242 0x2c2ae82ed0a8e 0x2c2ae86028243 0x179411681208247)))))) (q (q (q (q (q (w 0x48609180d107b6 0x74c2ae82ed040d 0x47412d822d048a 0x48429882250456) (w 0x8c1ed80d10246 0x2c2a38541003a 0x274200ec5e102a6 0x8e09385470a82)) (q (w 0x1924011822d0b59 0x176a011c1570c1e 0x14d405b80230aea 0x184c01984c9084a) (w 0x7450086490aba 0x17840ab81950016 0x14e42bf86da803b 0x179200ec01d05ee))) (q (q (w 0x156c30340238a62 0x486025858a81a3 0x164c00e8125817a 0x2f40fa8944803b) (w 0x9cc09285928283 0xed413041258282 0x7ba0a0cadb13fe 0x2c01984c912ae)) (q (w 0x49605e812503ee 0x162a068c00b01a1 0x472092c593024a 0x8a4116878d0b56) (w 0x5562138593021e 0x2c11787170e41 0xa643b985f882af 0x474454818f0b82)))) (q (q (q (w 0xcc11585e115d2 0x164c00e800b02ae 0x18220abc1fb049e 0x11042ed804308ce) (w 0x109c59e8ae30aea 0xcc26485350c22 0x5542c981570c92 0x18720aac9570087)) (q (w 0x49c0a78aef033a 0x55406889910b4a 0x742a385430086 0x156c32040438b26) (w 0x21dc4c888bd02ab 0x17fa0cec25b04b2 0x109405b860f15d2 0x7400580330992))) (q (q (w 0x164c021819d049e 0xc9c12641d5832a 0x33c11b41ef87d6 0x55445e88a90c92) (w 0x74021819d03aa 0x5641324043849e 0x4443c640cf822e 0x4740c78aca82b3)) (q (w 0x6762c9804302b2 0x564088822b019d 0x10e0ce85930086 0x8ac11481570c2d) (w 0x10c12e819d0ab6 0x164c09082728087 0x2dc2ef40438086 0x164c01984c9084a))))) (q (q (q (w 0x1752067c1950016 0x65c00580cf024e 0x10c0d885470a86 0x156c32340cf803a) (w 0x80c3c0861c8223 0x23242bd84bb16e2 0x169400585470a86 0x740e881b10242)) (q (w 0x2c9408e85930446 0x26442c08531084a 0x65402181c9039a 0x552092c0cf024a) (w 0x6c400e81250a7e 0x34606780d10086 0x1e02092c4eb0bc9 0x740d885470a86))) (q (w 0x33c02181d10b4a 0x104403f82a2803b 0x18741f583270d42 0x4440688649003a) (w 0x10c0d88121019e 0x132c092401d8b26 0x21c341082e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,183),(6,9187564045425673248975),(8,1085496168090656943),(9,1053959974374678639),(13,16309280983),(14,132506855677999),(15,621519048256707228700480200870),(16,66497856892333821558685842),(17,16845856882),(18,435805674616520401644369838214),(19,6510215200),(20,133605495595214),(21,9150620958850896781425),(22,123160269013145),(24,123157450194977),(25,1121528813466951794),(29,69823657410009292852551878),(33,1125997770021953587),(34,132506252452040),(35,6383294111765882896523),(36,75567051298966948011393192),(37,1121528813467213953),(42,114912791191707),(43,10469466162),(44,8191291231262276436107),(45,15101305032),(50,4746655843865140855873666691719306),(51,8228090128972771598496),(52,117659959230615),(53,5071186779644191149586023313948832),(54,128653330301021),(55,4169446089253156413457),(57,1121528813937033376),(58,1085495068377948360),(59,128656887890123),(60,71032878224385271357874344),(61,69521425977624183921295560),(67,83571004678176),(69,75567051298966948346937524),(72,529901812135089093925043077267),(73,1008928923688607777),(74,9261387053816064991401),(75,132506252378321),(80,1121528812326477993),(81,136355683680375),(83,1085495615851724960),(85,9224493566768426270901),(87,1121528813870227632),(88,8892330560856673296523),(90,15033106464),(91,75264524655623515695136942),(94,1966209),(95,1022380343170654263),(99,102816082436129),(102,8965613063615978004494),(105,74962367014719950362878150),(106,1053955572971954204),(109,16108044406),(110,133048692392023),(111,123709286916303),(112,576527280139386935),(113,9187491980680044454033),(114,85772108693537),(115,1117021364273741935),(116,73148535495879095664435357),(119,1013431976378736785),(120,132503768899729),(124,9224457533571414220973),(125,85772108308513),(126,85771571437601),(127,7932924208295196278922),(131,1080993118353318063),(138,340323079457516809423017677124865271169194),(140,136349643120727),(145,16107184182),(148,128658297176175),(149,8965964399368870273158),(150,52896887902249042893193350),(152,16174211127),(153,71637378225854510466957447),(154,1116989475349487708),(158,601709892007997351097147957386),(159,4464643543925894299670),(160,5050877131430149557511646354743436),(161,136904298471553),(163,837755300315889719),(165,113259563843727),(166,15436013623),(168,1049465169229701254),(173,531473140380385302),(176,544988887064510493),(177,4353949571983289737238),(179,73450914551758589800177839),(183,72846451650961772264423600),(184,531473140380483606),(188,5030639291597622262490015802450088),(189,75566719221539875076014252),(190,495439944778072078),(191,495439944778072134),(193,16309379287),(197,1080977168857481278),(200,72845455270019982232043636),(201,22838594851655021751925633508890800042790684581902),(204,1094503917571219660),(205,9150548930945954291766),(209,596756922740564275981603750065),(212,8486322025807343861928),(217,9224466535823403606199),(219,69521536658088626178605256),(222,98967926202513),(229,11879522449),(231,1085494517682217105),(237,117659959230487),(238,16174686254),(239,66528171900990),(240,74961998034796980729086112),(242,999913480378474635),(243,64878770184251),(245,999913480378310791),(247,1085491219147391136),(249,621520861755995475011244359767),(256,8966135555948537143477),(262,8892330556454868230279),(263,74960263824654328728354968),(264,15705358447),(266,9187491980684071010449),(267,132503701790865),(268,8302034753246746378393),(269,9187573055923462791344),(270,69823657405504043890573454),(271,96218878550169),(281,6494042107106497617975),(282,1121528812326518956),(284,8302034751047790174353),(285,73450766910246507081433230),(292,64878769823791),(296,128655344124060),(297,576521231281930295),(298,8892344075503913009312),(299,96768567345312),(303,72846414752939236207714471),(307,70376663924795),(308,128655343976495),(309,463901001343385614),(312,129207516094635),(314,96218878574734),(320,132503701921952),(321,1085496717980688557),(322,73148682903179255057121450),(326,70376663924798),(327,8892330559207405863110),(329,53331682918429),(330,8302030243050049241230),(334,72846451641945226757922985),(339,136905439715529),(341,8634076139426088837262),(343,123155772473377),(344,9187564044875917033643),(345,596754201993319784273983955086),(347,75264524642109966758838415),(348,14027415695),(349,8670983146619331518662),(350,576523981604708414),(351,50583038287901),(354,8523368657784717566090),(356,8707921672962181513359),(359,72846082666535202197864605),(361,9150670556728565031064),(365,599235522865331177700133027984),(366,1058472919313989746),(370,1013431976446206097),(372,15772401778),(373,16711393425),(374,8855256894083166822423),(375,576523981403512894),(377,75264487721597473333584079),(382,1040455770549117063),(391,131955220553809),(393,64878770217019),(395,131956832059503),(396,63),(399,116562259992721),(408,463919145969901590),(414,531481387388616751),(423,131957100494959),(432,1121520017173250205),(434,53332219789341),(439,96768432914478),(455,102815948341393),(458,72846414644858892733243558),(459,16108044397),(460,1121530462130905259),(471,123709622419609),(476,1121528813870252205),(478,6174687306),(479,75264598474125007253766312),(480,616567288468599684212614488240),(481,8597218666330316988586),(487,131957099610191),(489,9187564045425672847533),(490,15034196124),(491,1040450275608486038),(495,4722803379867624931353),(498,522480784532529207),(499,8634076139426088599690),(508,53332488618016),(524,1058448728716075162),(525,517967289300508701),(545,1053955571093258302),(546,36574249303447273030254680),(548,9224462011331243327658),(553,8523413692131522830515),(561,4722866441258329931802),(566,9224435015574619824334),(571,8560329705974331482318),(572,1089989321216409735),(575,9224453029973129044138),(582,72544220164528519331299500),(585,1085481873164337325),(586,96218878574749),(590,1094506666081763439),(597,810744151469572235),(601,7896161342680993431751),(606,1058442131310518414),(614,123155504037921),(620,9187573052623585460403),(623,5071204108084510436291420314091702),(632,136347160117308),(639,134706416476340),(642,544997684231585830),(652,8966176093294126833865),(654,8590901358),(678,9187564045424129376432),(682,1085497266461343889),(688,16107536513),(689,545000433883291736),(691,127007620407462),(692,9150548930944343851070),(693,56826413423919739589304466),(694,8265145765398272155791),(695,8670987650768647307402),(697,932341891634380939),(699,1126002722589614234),(700,137451504263341),(702,576525630670618671),(707,131951059410991),(709,2031745),(710,103366174007456),(712,8302034751047790600395),(713,1835137),(719,1062978720179503218),(724,1085496168560328873),(727,576523981604479031),(728,1085494515534741673),(739,8855473078960982507582),(741,1080987069696450592),(742,1835101),(757,73148535450834849361936523),(762,9187573055923462873261),(765,126458199982199),(768,15436013655),(773,1121499123365044366),(781,999912930488664206),(784,1058449279075868826),(785,1089997567486255182),(787,83569393999959),(788,1058470170803527855),(790,136355683942519),(793,103365569912985),(794,1013428127618662560),(797,1013431976714764445),(801,1085462629361762350),(802,792729752960237710),(810,14832836817),(811,594278926894230729243063615630),(816,1094503917638443206),(817,131951059804241),(818,66528171712537),(821,9150666051479267770566),(823,1040449725315334286),(824,8191331766408306016398),(830,136354878636151),(832,136353804632183),(835,837728357784608782),(839,16645005524),(845,9224435015571264102539),(846,102266796662930),(848,1085491219751624864),(849,8892344075504450085024),(852,1040449725382910154),(853,131957301846176),(854,1409177),(857,14362787959),(862,11879702681),(865,16644751479),(866,16643973175),(868,16107815023),(869,12081045679),(871,842269349062525062),(872,1062978718233223343),(874,1094504467595583658),(875,16779059407),(876,83571004678233),(878,72846488427326089379152024),(881,132502762291357),(886,16108044399),(887,15436726383),(888,15705161839),(890,136904835711087),(899,594278926894212714844285698190),(901,8892371093803075444872),(902,1126029113016426669),(904,1080987070167130256),(908,4722911482202070376473),(911,1085496168627437740),(920,576520132105822237),(921,292188609688972200265315115030),(924,16643956851),(926,62129588371516),(929,70729798237268071574225031),(931,132505379938511),(934,1126029114626662539),(935,463901001410535438),(938,8486322025257252274310),(939,1085491220020134095),(941,127005002899502),(948,121510599155912),(951,123709622509772),(954,136904298930380),(955,576514084792107040),(957,67103537422388229521866887),(958,1121529363693240532),(962,130304208887976),(963,9187577558973267247304),(965,1085491219147604166),(966,12148146336),(967,1013431976446238880),(970,35667111987164161644027926),(971,70375992418333),(973,1126033512673812693),(974,136905573990569),(978,1013431976714674321),(981,64878568808510),(983,130307833176236),(984,1121528813870252208),(989,1126034609567867050),(993,1040449725517127830),(994,9187577560622870315190),(996,1080981022584717456),(1004,1085494518957400233),(1009,75566534713553545852207242),(1013,126457662332999),(1014,837765199746654355),(1016,999913480378728583),(1023,1121520017039089872),(1025,6510231626),(1028,136904701657257),(1030,73450914556265487358607560),(1032,1121530463808970968),(1034,71032878404550149388493005),(1040,9224435015574619799756),(1042,1013431976244936864),(1043,614090803558139179633424580776),(1044,1040450275608510671),(1057,12081004711),(1058,1126033512673747122),(1060,576525630670757950),(1066,11611119761),(1067,9224471048769685340372),(1077,9187573055923462873301),(1083,16711581868),(1084,2039980),(1087,8966198612941531087050),(1089,792729753094414482),(1090,16309420143),(1091,4464503913093844484121),(1092,75264524642109967228846280),(1094,544757697290793403921059741836),(1099,8929224049554385174726),(1101,132503768924305),(1103,96768768655499),(1105,132506722107537),(1106,9150679564477508780242),(1108,12684951709),(1110,127008761258150),(1112,8966180598543021744334),(1115,53332152680473),(1116,118207768879242),(1118,132506856513705),(1119,15772401851),(1120,129205167038618),(1121,1085491220020125856),(1122,1089993170044461257),(1128,8560329705972183711912),(1131,136903762043084),(1132,1121529363693281496),(1133,9187568552323835470040),(1139,1121520016703463627),(1143,8892344075503443116185),(1150,1058462474557808840),(1151,8670969627573507727499),(1156,66528171753532),(1160,9224493566767822184658),(1162,9187564043225576104141),(1163,8670969628123868012742),(1169,132505111208096),(1170,121510196502728),(1172,133055471313042),(1174,1040449725315375251),(1177,63227824889878),(1184,517964540521439261),(1186,16174710961),(1190,1121520016837714127),(1194,16309346410),(1196,74962367014719950362837190),(1197,116009685147786),(1200,1094503917571096746),(1202,7651278950),(1203,123709890822301),(1205,1126002723327918234),(1206,1126033512673779925),(1210,8191286724913870004363),(1211,119311374639250),(1213,16778977487),(1215,9187564045425740357849),(1216,1085463728604979342),(1217,1044962122311000233),(1218,8892389111500186714283),(1223,1040428282691272873),(1224,12685107368),(1229,12081004697),(1231,128106460790951),(1232,8191327264457341853834),(1233,83022926962826),(1237,75566829861463123251609746),(1239,1085491219280551951),(1240,8523413684433464967302),(1241,8892398125844992049308),(1244,1040455773166624934),(1246,69823804979453883109982342),(1248,66528171483165),(1251,127008760782983),(1253,1121528813870399654),(1254,1013431426220679325),(1255,68010268703105896915665053),(1257,1130528314731618442),(1260,1126029114627170474),(1262,113259361722383),(1264,16711516328),(1265,9224457533572756381866),(1266,15772475506),(1275,63225878470678),(1279,123709286916241),(1285,544755279439118145865691332752),(1286,15772074103),(1287,1058449279075877039),(1296,121510397894802),(1299,10469466139),(1301,1085495068646342832),(1302,68010268631032906560807060),(1305,9187519004480523329683),(1310,56826413423925238221193367),(1312,6899879516919020281999),(1313,96768768532615),(1316,495455339819950122),(1318,98967791960234),(1319,14832705692),(1322,14967038048),(1324,8966176069101918019757),(1331,128655344132265),(1337,68010268698602847581364384),(1341,1080982122162995311),(1345,63227757674522),(1355,9150666051479267508390),(1356,544998783004925981),(1357,114912791191690),(1361,113811198722191),(1365,8892389116999019921579),(1369,968358042658816138),(1371,128656685785135),(1374,103365838373009),(1377,103365704155281),(1382,1013428677307007121),(1383,9224466535823403532434),(1386,11745337497),(1394,9187564039927511089312),(1397,73753441132048326315131060),(1399,1085495068646301872),(1400,73450914551752541345202310),(1401,1126029113016328365),(1404,75264524615086170910752925),(1408,117655865139232),(1411,792727003308638254),(1412,15704383535),(1413,66497856824778177679360139),(1414,16309141615),(1415,1121528813870096557),(1417,932341341542989959),(1418,126457662529583),(1428,131955220668463),(1431,8265136755452319170704),(1433,13825335343),(1434,1116992773615968284),(1435,134702188298408),(1438,1085496168627544240),(1439,9003105606939492958390),(1441,98967926169768),(1442,12214788211),(1444,126456051982451),(1446,14899699826),(1447,103365905424529),(1450,102816149667993),(1451,1053968764628787306),(1452,12684861593),(1454,15101321294),(1455,66528373276776),(1457,1099011915513651410)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe005855d05d9 0x184a00ec01d0179 0x107c23f40cf8aba 0x75c3ca85de81a3) (w 0x17942a385410152 0x4462ed801d0a5e 0xf1457c89410b81 0x17942ab811115ca)) (q (w 0x2c2ed801d0a5e 0x183c05481628223 0x150408885f70c12 0x7429785e50a66) (w 0x2b92054c00b0bb6 0x155c225897f11b6 0x1dd2088c01d0a5e 0x2a419386a1102a))) (q (q (w 0x2a60888557003a 0x1a84351807b081d 0x155c08880a9074a 0x10bc164802480f7) (w 0x9cc1c18181031a 0x9f43bd81c706ae 0xa9c2b0845b05b6 0x8ac46c86ab05e6)) (q (w 0xe94207878f0826 0x151c2a082068153 0x1fc2f2812303ae 0x1ec06780a90bb6) (w 0x742ab85330a5e 0x1fe20f845a80f7 0x108c08e848f00d5 0xfec1fe88db044a)))) (q (q (q (w 0x1324115855907d6 0x123c1e0406b8066 0x8ac00e89e10392 0x2b92019c0330992) (w 0x1ec05e803300d6 0x162c0a185a7003a 0xce45885e4803b 0x7600e822d0b15)) (q (w 0x164a035c1d10aa9 0x60c2f2401d803a 0x2a61f285da80f7 0x29e13980a71679) (w 0x742e981c30179 0x21e458781a8819f 0x162c00582730456 0x742e980bd019e))) (q (q (w 0x12e0258592819f 0x33e2c580bd019e 0x162c139818110f1 0x742e981c3019e) (w 0x762c580bd0096 0x74146404b8ad2 0x33e00e851c817b 0xda2088c01d1091)) (q (w 0x26c4b587bb011a 0x4861dc83be8137 0x118a091ca4f00b5 0x10642e94125803a) (w 0x208425b81aa8287 0x9ec0b6874d0cd6 0x78c42b800904f2 0x107c2ab817903f2))))) (q (q (q (q (w 0x6c578899f025e 0x155c069817a82ab 0x113c08e40d3883e 0x107c00d82010506) (w 0x28605085d282af 0x13320acc27510ed 0xbac2664163818e 0x178a0b6c3f101f6)) (q (w 0x5e62f085d70626 0x27fa0bdc56d0059 0x155c045878709ea 0x33a045c333066a) (w 0x13c06641838d66 0x10c40d38250832b 0xe3c1398aeb0732 0x14b420181c710aa))) (q (q (w 0x47419a83330f0e 0x13d400584010f3a 0x344012419793fe 0x10427a879d0f0e) (w 0xae401a827d0006 0xcbc0cb808b1536 0xfac2ab83350666 0x9611684010806)) (q (w 0x27742ed80cd0bb1 0x21ac07c85d3162a 0x9418483eb0f92 0x155c1f4879d023a) (w 0x25c03f408b8802 0x1e74154808b10ae 0x10041f485570a5a 0x2bcc386827280ff)))) (q (q (q (w 0x22e201855705aa 0x3362e989dd02f9 0x9cc57981b5056a 0x100c18483eb0aae) (w 0x2a6c34d80cc81a3 0x61c386818f056a 0x2d74184855701a2 0x452066c3eb062e)) (q (w 0x155c0b2825b14b2 0x146406640d187d6 0xfac04580970676 0x1fc293887709ea) (w 0x27740c9407f804a 0x6c40da85d30d56 0xa0413985db069e 0x155c43b825b0016))) (q (q (w 0x100c184831907d2 0xfac03f8077004a 0x6244464077803a 0x562045c26304e6) (w 0x22c13485d3032a 0xfac04b8b5d069e 0x176c20183fd0612 0x2cfa045c22d07d2)) (q (w 0x1f2427a886b0842 0x941f5800b0116 0x9643b807700fe 0x155c12d858d0891) (w 0x27dc2eb40778016 0x100c2f280770baa 0xfa4005822d03b6 0x894115811d004a)))))) (q (q (q (q (q (w 0x3d41708a0a804b 0xa3203bc1fd03f6 0xfac2ab8857093a 0xfa400586810632) (w 0x74012868f012e 0x2c340851c80ff 0x22e00e802507d2 0x11b430980bf0c05)) (q (w 0x155c045834f0942 0x2c1f485db07d6 0x100c04b86ab16ba 0x16fa03fc07f0bca) (w 0x3e44e0811d00ee 0x1bc42f285d3053a 0x22c58684af0dde 0x155c2f385d90bae))) (q (q (w 0xfa4012840307fa 0x1de1f5807f0f92 0x220c25c80550da1 0xfac2ab809b12d6) (w 0x29340b5840107fa 0xfac2ab809701f2 0x594142405582d6 0x1fe2ab811b0e1a)) (q (w 0x2c344aa87eb02fd 0x1441e580008117 0x5f454183bd00a6 0x61a184cf03b2) (w 0x1b2425780550ba5 0x179439c800100a3 0x8c418483eb0116 0x142000c461004a)))) (q (q (q (w 0x9ac2ef405187d6 0x174c0a98477135e 0x18a4242848d096a 0x1ce406e841708da) (w 0xfac2ab85e500fe 0x175401283e90bb6 0x14c586828c80a7 0xc641f58001056a)) (q (w 0xfa434085db00ee 0x742ea8595004a 0x1a0418c83eb0886 0x176400e802507d2) (w 0x144378400187d6 0x33c03b8b5d07d6 0x14601283e90d86 0xfa41f586c30315))) (q (q (w 0x14419a80250632 0x13e45b14025803a 0x742d74051914a 0x15636a85e480a7) (w 0x2aa03bc01d04cd 0x38203fc52f083e 0x1b642f3408b803a 0x2ae0f185e48137)) (q (w 0x179205fc4e30bc9 0x14bc2f240cd89d2 0x38620f85e481bb 0x179208ac4c90849) (w 0x136c2f2415989c2 0x5f626481f082cb 0x147a0bfc01d0eed 0xd142f24187803a))))) (q (q (q (q (w 0x64e1a385e48317 0xd420cac4c90695 0xd242f241978992 0x7562648534833b) (w 0x17920ecc4c909f9 0x7a42f241e389ea 0x7c6264877c83d3 0x17920fbc01d04a5)) (q (w 0x132444b4203914a 0x8de33085e4840f 0x1792122c01d0e31 0x21142f2424d8f36) (w 0x94e00e879684a3 0x231212cc4c9054d 0x215c2f2425b8992 0x99e4ac85e484c3))) (q (q (w 0x1792134c96d0bc9 0x21fc2f2426b8f8a 0xa0600e82ee84df 0x1792141c01d0579) (w 0x26ac2f24285901a 0xa6656785e4851b 0x179214ec9610bc9 0x22142f242a3961a)) (q (w 0xaa6264862c854f 0x1cc2156c4c90c45 0x132423c42b9803a 0x28e26480a2857b) (w 0x1792014c0290bc9 0x137c2f2412b8256 0xb4626c85e48593 0x179216dc4c909fd)))) (q (q (q (w 0x59c2f242018402 0xbae00e83de82cf 0x1792176c01d0af9 0x132449442ef8bea) (w 0xbce26485ea85e3 0x179217bc9110bc9 0x740c8413d827a 0x6e00d85e48323)) (q (w 0x1792024c0490bc9 0x742e341998332 0xae00e802a85f3 0x179200ec01d03e5) (w 0x86c2f241f38476 0x6ce0d985e48437 0x3a200fc4c9003d 0x4842f240e98992))) (q (q (w 0x5560aa85e48243 0x1792069c0d30bc9 0x3442f2415782ae 0x14602885e481a3) (w 0x105203fc07f0bc9 0x29a000c40f0002 0x144c05e40a78386 0xc2e28780bc8477)) (q (w 0x1842186c30907f1 0x2f2189c609094e 0xf458543158146 0x7e09b801e8647) (w 0xab61568129019d 0xc960a984871491 0x70c44f81510e3d 0xc920a8c0030016))))))) (q (q (q (q (q (q (w 0xab623982ad0252 0x4a60948b57019d 0x4a2045c3190115 0x7a094c473055a) (w 0x3ca00fc13701fe 0x67c15840998132 0x97c21c41379396 0x75623981d484bf)) (q (w 0x2f204fc09f01e5 0x28c18c85d3156e 0x5a40948115016e 0x61423981d5092e) (w 0xab625485d283ab 0xc520eac00b03a9 0x5d411f801f026e 0x5dc24b8129022a))) (q (q (w 0xac60c2847303aa 0xac407384ef16bd 0x8fc00f81370146 0x4540ba825f0882) (w 0x7540bb84970252 0x7e18c818508e6 0x184430483131491 0x171459a811081cf)) (q (w 0xef2036c3cb00da 0x3341a082bf01aa 0xb4c036889f0862 0x2c0a881c30446) (w 0x125c0a9848701ce 0x126413d868f0632 0x1ebc0fe832303ea 0x299c3c281fb02ee)))) (q (q (q (w 0x8c239818502e6 0x7e0c28879003e 0x1b618c82110179 0x8fc0d280ff1692) (w 0xc0c13b87f1053e 0x7940bb802302ea 0x9ec16c828f063a 0x7c0c284990aae)) (q (w 0xf2c00e40d588e6 0x8c15485bf0bb6 0x4dc2d487850132 0x8f408a80d500ca) (w 0x68400482410046 0xc0c3f8817702ea 0xc7416c82e703ca 0x11cc2ab87af0932))) (q (q (w 0x61424b801f030a 0xf3454c401d88e6 0x1960ed8330803f 0x1ab204cc10f03b5) (w 0x29cc31d40d58dc6 0xc8431a40e78212 0x424073896707a2 0x1a04051802881cf)) (q (w 0x25344e7800081ff 0x4461f5810906c2 0x2342094c3b312cd 0xc241754107820e) (w 0x5ec4c041518bb6 0xc641854153805a 0x5d6251805282e7 0x65207dc0fb0bb9))))) (q (q (q (q (w 0xc24013419586ae 0x6960e187b08343 0x2f20eac01b0ab1 0xa4c2df41e5854e) (w 0xbcc2b381f2847b 0xca4086841483e7 0xc1c1f58710821b 0x17ec0f2425f8602)) (q (w 0x9ec166801505ba 0x5c007800304be 0x2240cb834d0172 0x179a0f2c3190016) (w 0x1084100413f827e 0x6fc25d8b43087a 0xb45218b130e86 0xc16683070602))) (q (q (w 0x6fe0078017002a 0x80618c833d0ba5 0x290a0f5c30d03d5 0x177c2ee82010386) (w 0x1d5c0df82dd0bf6 0x5c00a806903ca 0x28844bb800b0172 0x2241a6827b032e)) (q (w 0x540a9820c837f 0x177415387aa82a7 0xc1c16682dd0bf6 0x5c00a80030632) (w 0xd3413d8197001e 0x25dc510810d02a6 0x22405c8069037e 0x89c09f40178016)))) (q (q (q (w 0x1774086802d037a 0x290c0de82270d02 0x6fc0868017005a 0x176c03489771442) (w 0x2241a080a50172 0x1a603d80178016 0x13342ee83c703d5 0xfb4044800b0166)) (q (w 0x404076410d802e 0xb1c0d082fe81db 0x4fe1f685dd0012 0xc1c01b802f01d9) (w 0x4fc1578009058e 0xd6c044810d015a 0xe04034820706ae 0xbe00b83ed06ee))) (q (q (w 0x2b600b80891565 0x82c0eb88030c19 0x26e42e985df024e 0x14cc4e9847b1626) (w 0x156415a850f0632 0x2b4059800f060e 0x256c00585d50112 0xddc1c0820704f6)) (q (w 0xd0400b806907da 0xfb401788ff014a 0x177a017c0170702 0x84400585d50476) (w 0x872034c319005e 0xec4ad82c50ace 0x2b61f6838106ee 0x47c104822d0d89)))))) (q (q (q (q (q (w 0x92a086c31903e6 0xf1c343873d049e 0x26f42c3816502b2 0xdc55180390ba6) (w 0xc059810d009e 0x1d1c18f85e3015a 0x175404480a50316 0x177401785e10016)) (q (w 0x1a41c083770076 0x15ca01cc01707da 0x2a8c15580db0346 0x26e44d08015137a) (w 0x1a401c8115168a 0xddc1f6800b0112 0x5601780170702 0xfb41f380891545))) (q (q (w 0xb32017c0170702 0x97a01cc3010b22 0x37c193831b059a 0xe61f680390652) (w 0x2cc03183290471 0x2240178039001e 0xe041bb83ed0016 0x268a007c015002e)) (q (w 0x9c40d7402f8112 0xe61f6830707da 0xee4dc89d312f5 0xe401d8b4905f1) (w 0x186c06f83270316 0x3c0178305060e 0xfb4005831912b6 0x3e00a80170702)))) (q (q (q (w 0xfb4007838100b1 0x30c000402f802e 0xca406f83570003 0x5400b8377005e) (w 0x2c00780030166 0x2494000402f8112 0x25d418283210652 0xc059802f00be)) (q (w 0xddc1c08015001e 0x224005801707da 0x974319856a8003 0x1d540af86ac801f) (w 0x4001800b1052 0xe84338401580be 0x17c00a83ed06fa 0x175439985d6802b))) (q (q (w 0x183a00bcb490bbe 0xbe2ff863d02ea 0x8b430985050c2d 0x1754093820b03ae) (w 0xbe0058b49005e 0x3d40e480370cad 0x1ab40c481c701d6 0xe608082730182)) (q (w 0xbc06e84210199 0xe2017c00b0d3a 0x2cc1f680e716b2 0xe600580030172) (w 0x9f41b1809d01d9 0xe0c13f8287005e 0xc641f6800b001e 0x5c164400f9052))))) (q (q (q (q (w 0xfb4052800f0aee 0x10401a82c3007e 0xc6405980150ba6 0x20a401c82c70842) (w 0x2c00180b90002 0x2745ac80ea801f 0xd400780b104fa 0x40401c803f0586)) (q (w 0xc05c83ed0166 0xc05980c50016 0x11c356400f8016 0x2c00180b30202) (w 0x2c00180b30182 0x174c35e81aa802b 0xdc01e80cf1652 0x2c059800f002a))) (q (q (w 0x3fc01040178006 0x36408080c1045a 0x2cc007801516b2 0x35400b800b0006) (w 0x2c00180b30202 0x5610f811c801f 0x1da00bc1c90925 0x9d40bb40218262)) (q (w 0x7dc2ed402f8356 0x12b44b240358632 0x176a01bc5d3055a 0x21e201cc5a705d6) (w 0x198c149403b8af2 0x44c01d8533014e 0xf60b185dd0b7e 0x28cc15b86630071)))) (q (q (q (w 0x21e408a815d0352 0x2904095822b0c42 0x58c01e80d704ba 0x18455185dd0016) (w 0x198c013403d80ba 0xf40e0860a807f 0x44013830f0cc6 0xec0b185dd0a66)) (q (w 0xf5a013c5d7045a 0x235c000c8290002 0x260a01ec9150077 0x11e227898f1556) (w 0x1660e183d310f1 0x1dba02fc3a50001 0x8c0ea40618576 0x1a601285588047))) (q (q (w 0x22600086550d51 0x7e459b80d103d9 0xb2c0ab87e2813b 0x98413c827b04ce) (w 0x156400d8299013a 0x52407080dd0dae 0xb7409c813b046e 0xa62052c003000a)) (q (w 0x239c16b840d013a 0x78c292827d05aa 0x29413584510092 0x8dc0a480e101ba) (w 0x1616e813b000a 0xa3414c82d102a9 0x34a024c0dd01c2 0x2ac03f825102de)))))))) (q (q (q (q (q (q (q (w 0x4f42b7811d033e 0xfac0b38049000e 0x26c403d82e9004a 0x8dc0a480e101ba) (w 0x16005800505ba 0x38406e89d908a5 0x202409081068093 0xd34024828d0406)) (q (w 0xa2c16580070532 0x9f414482a1054a 0x3844ec8199053a 0xb42024c00501ba) (w 0x12412882f70016 0xa1203dc0e101ba 0x117c00c8009058e 0x38424d8117152e))) (q (q (w 0xb2c001829a80ff 0x64c0c5807f0eae 0x27640cc829d00aa 0x1241268279000a) (w 0x27603d80e101ba 0x1f6414d80230519 0x278c3ab8b370266 0x144ec819900aa)) (q (w 0x124128824d04f2 0x14406e80e1017e 0xa32011c07b013a 0x2a5c22f8213020e) (w 0x1fc08b801b070a 0xa7402a80230936 0x9e400289d90332 0x38406e804904a2)))) (q (q (q (w 0x209a011c09d00f6 0x126c23f81ab022e 0x7a416582fb0eae 0xa7402a8023000e) (w 0x9e400289d90332 0x374024824d04a2 0x11b2011c07b01c2 0xdd4259404981be)) (q (w 0x15614488fc80a3 0x80c3ff85250509 0x38406e8051017e 0x149c1424051800a) (w 0x38406e87ff04c2 0xa5c0ce800880f7 0x9dc03d82030966 0x12402a88210066))) (q (q (w 0x10400280e101ba 0x1032004c0230b3e 0x93441083eb05ea 0x167c004827b04d2) (w 0x2600280e101ba 0x12dc0ab81ad0fc5 0xa1400189c70032 0x14206801b0536)) (q (w 0x9ec137875704f2 0x934011800908ea 0x1a407080dd04d2 0x6c206400381ba) (w 0x14403d82030966 0x1413e82e305be 0x1fb200cc0030012 0x2cdc46882990366))))) (q (q (q (q (w 0x28ac1308145033e 0x22b4152828b04de 0x1407080dd04ee 0x8c004818508ea) (w 0xfac17440038006 0x3ba001c0030032 0x6c1f7400587d2 0x6608b80788013)) (q (w 0xc641f580130179 0x17542ed85150036 0x33a009c01b0442 0x8e00980030c02) (w 0xce58a80a1062d 0xc01980230bb5 0x941f5801b0026 0x6e45b85da8027))) (q (q (w 0xa02011c3190095 0xc640fb40338632 0xc5c001834e8083 0x12e09482188093) (w 0x12c20989cd081d 0xc64104404b8206 0x15618c820480a3 0x77a034c3190415)) (q (w 0xc6414140798632 0x1fe18c888680f7 0x3a04ec31905d9 0xfa4073400f800e) (w 0x26600580988143 0x52052c3e901d1 0x2c10740ab8452 0x417887c2815b)))) (q (q (q (w 0x2ce0b985d48163 0x177204ec09d0bc1 0x1dc2eb40b9847a 0x2fe25780ce817b) (w 0x33a060c6c9019d 0x53c11740c38dde 0x3160e1878d098a 0x93c2f385cd1211)) (q (w 0x1bbc37880f100b2 0x6b402e82a30d92 0x22a2066c1c107e2 0x1b2437780f1025e) (w 0x4bc096825681a3 0x34402e80bb0272 0x153406240d38382 0x127c2f1832b0f1a))) (q (q (w 0x34406985df0422 0x3ec00581c1019a 0x2ec1f880f7099a 0x1ce40c885e6819b) (w 0x177c19581d10f62 0xdc26685d90bc6 0x128c25780bb0a92 0xfc406685d3095a)) (q (w 0x133407b80d4806f 0x2b542e940bb87e2 0x133405d85e30946 0x11045af40cd87e2) (w 0x33606680fc81a3 0xc4418781d10b29 0x17741f685d907f2 0x3e42e940d387d2)))))) (q (q (q (q (q (w 0x176437886c9095e 0xfa42e680d281ab 0x2bc46b881081a7 0x16fc56a809a81af) (w 0x1ce44e080d98ac6 0x283c2eb80d70bce 0x177406981fb03fe 0xfa41f68009168a)) (q (w 0x1b2406a8047023a 0x174c05986ef0de2 0x34c1f680090aae 0x2d1405f800b07d2) (w 0xfb42ec80090016 0x47c02a404787d2 0x70456a80fc80ab 0x2fe07b82730167))) (q (q (w 0xfa40168a55008e 0x474131814681a7 0x8a41278b550f1a 0x2cc00585d501ee) (w 0x2406980b3805a 0x295402383e907da 0x169c01b808a8013 0x5b400585d50bce)) (q (w 0x11c52a80090117 0x11e36280ce8013 0x1da40e686a903c1 0x9541d183a500ea) (w 0x2419386a11186 0x34e4e085be80eb 0x14b41c18433034d 0xb940db836306ae)))) (q (q (q (w 0xe940a08215159a 0x2b408b8181031a 0x7ec0e0800904ca 0x3dc0638005157a) (w 0xa4052802a815b 0x1b140fe8a2d1416 0x70c43c811d0bc6 0x125400482730376)) (q (w 0xb3c461402b8142 0x1b1406780090d92 0xac45481bb0456 0x3dc05680e50142) (w 0x22c2ee800b0baa 0x1404585dc8057 0x1dbc02d87a4800b 0x16a045c0090746))) (q (q (w 0x24045840f05ca 0x1607b800501f6 0x259c1e8825b0c69 0x28407b80090052) (w 0x22e00284cd01ca 0x179c2848b29019d 0x22c20788c3074a 0x1407284cd0142)) (q (w 0x3dc004802b0ba6 0xa2002c00b0baa 0x104c050896704b6 0xa600483a7081e) (w 0x241d38123081d 0xa607b80050052 0x12015c0090ab1 0x2d3c002408b8452))))) (q (q (q (q (w 0x140e5808b1152 0x47407b8ac28117 0xa8a052c0050452 0x1cf406785e30aaa) (w 0xf3401580dd0bc2 0x63c2eb801f0b7e 0x47436285e7071e 0x3dc114822d04da)) (q (w 0x93c002800b0baa 0x16fc01485dd014a 0x47c034401f8116 0x1a625180468057) (w 0x7e0028223003d 0x178a045c2230009 0x7242e9822d00d2 0x1ab400585d50d96))) (q (q (w 0x98c13980050116 0x1407b82af0d5a 0xe2a002c029003e 0x1d3c2e9401f8012) (w 0x7142e94029809e 0x4600885d2809f 0x70c09b82b70355 0x14b427d81f080d3)) (q (w 0x2960dc85d28117 0x174a056c5790ba5 0x242ed40c782ba 0x17742d3839301bb) (w 0x2408c85da81bf 0x39603d80dc81c3 0x1b2406a808b0469 0x38407285570dea)))) (q (q (q (w 0xe3406f802507d6 0x10e0e980428117 0x356004800b0305 0x22c06f83eb0545) (w 0x356499808b81aa 0x8e00580090045 0x177404585cd02fd 0x37c01b802281bf)) (q (w 0x19942f340238bba 0xa8c067403781ba 0xc33e80e187d6 0xde0118009006e) (w 0xfac2f386f100f1 0x38201bc023006e 0xdc06e85e70a0e 0x1762011c5a70046))) (q (q (w 0x176c04585df00ca 0x3542ed40378012 0x196005800903b6 0x105c021802b087d) (w 0x2d742ea83cf0aae 0x9fc112811d05de 0xc359815b02e2 0x240ed85db0116)) (q (w 0x4e03280130016 0x2c01b802301be 0x62015c0df07d6 0x24c43c4019836a) (w 0xae015802301f6 0xaa00cc00b0031 0xfac01b80230026 0x177a009c00b0056))))))) (q (q (q (q (q (q (w 0x5415740238066 0x5600982290062 0x940e1892304ad 0x96009810f0452) (w 0x16fa015c0b3017d 0x177456a85d70836 0x4c01680090bb6 0xb401585dc8063)) (q (w 0x5842f3402b8026 0x177456a85bf004e 0x8c4009802d0bb6 0x9e01580090062) (w 0xae009822d0e71 0x2c2ea80090151 0x19c4cd40318056 0x175c11184cf03a6))) (q (q (w 0x43c1a1802b0062 0x242ed850d004e 0x5ec32240278026 0x3dc00a82290382) (w 0x56009802d0012 0x2b542f381610b7d 0x176c009802d0bba 0x4c11680150012)) (q (w 0x2adc0018b148027 0x9c02480250ba6 0x1454067801307d6 0x242ed800b0baa) (w 0x176a004c2e90007 0x4e1c683910002 0xc000829100c1 0x960018558802b)))) (q (q (q (w 0xe12013c0d115dd 0x2bc06b88d705b6 0x424071402b8006 0x1aa016c0030222) (w 0x26f4031828f08de 0x2c415e8355000e 0x4005866f0f86 0x2da003c0030522)) (q (w 0xc6005811500d2 0xaca019c0050069 0xd6001832b00ba 0xde1cd84ef030d) (w 0x70c57789850785 0x10e00183270016 0x3140d880290529 0x42401682550822))) (q (q (w 0xa600183270016 0xbe02e81c1005d 0x6b425e878d1085 0x12aa024c05d0382) (w 0xbc55e8a6703f6 0x2d2017c5d300ba 0x14542ed8001071a 0x93c119405d829a)) (q (w 0x12401f406184e6 0x18e2f184a30ba6 0x9cc43c824f09e1 0x12b42e980190386) (w 0x70c09a40658bbe 0x22e42d3406780b2 0x16fc003800f006e 0x1e2eb8b011382))))) (q (q (q (q (w 0x176c0bf822d0c4d 0x19c00385e7007a 0x1734174806300ca 0xc2ee805d019e) (w 0x16fc1e48124800f 0x299c12788a9144e 0x1bb415681c304e6 0x17406780070bc2)) (q (w 0x2c2ea85dd0bae 0x1c28780c2800f 0x177400385ca801f 0x270406c85d280bb) (w 0x17642f38739095e 0x1c0b9850f0bae 0x174c0e1806080c7 0x112c0394061895e))) (q (q (w 0x18c2ee40658456 0x3e007805d00ca 0x175a031c50f0181 0x1c02e82a30042) (w 0x1e00585d5001e 0x34c22281010135 0x20c53d400f8bce 0x22449680f300fa)) (q (w 0xb0448b82e11546 0x4148803b0e0e 0x41445486630072 0x128c2e985dd0202) (w 0xc2f1849f0bbe 0xf1c007822b00ae 0x17742f181d702e6 0xae2000c0070bae)))) (q (q (q (w 0x143c06d400f879a 0x3a000c0010073 0x4031400f8912 0x2f2000c00305d2) (w 0x3c2f1403b8d8a 0x16fc082803e801f 0x178400385d7001e 0x33a000c5dd0002)) (q (w 0x158a007c00b141a 0x28342f387390136 0x1c08088790016 0x177c25685d30032) (w 0x8b42f34019801e 0x1c00c811301a6 0x174c0e180350bae 0x177c25680010dde))) (q (q (w 0xc174800b001e 0x283401b85e68033 0x6a01bc5a713ca 0x174c25785d9007a) (w 0x4042d3803700b2 0x3c00080070016 0x27940eb80570032 0x1b4007c5d70032)) (q (w 0xc4405c4019829a 0x6e08581010b2a 0x2d3201bc0030821 0xc40a403f8006) (w 0x18e00188be80bb 0x23ba032c0031341 0xc41240678006 0x1ae00180e280d3)))))) (q (q (q (q (q (w 0x169a001c0030095 0x1ec4184822d05d6 0xf411285db128a 0xf60008019008e) (w 0x21a025c3650b7d 0x179c009804b0202 0x692009c019000e 0xf415680130342)) (q (w 0x400780190bc2 0x75c02a89ca8027 0x54201ec131022a 0x8944a287b10436) (w 0x6c2d38047007a 0x175c00986f10bb2 0x40078019000e 0x79c2ef40018bba))) (q (q (w 0x1e0a685d70bc6 0xf62007c1c10ba5 0xdc02e83af0052 0xc9c03a86a100d2) (w 0x660a6806c8027 0x1dc25680430ba5 0x6e2ef85d7029a 0x175c00d86ef00ed)) (q (w 0x1c00cc019029a 0x9142ed40078002 0x1b2400180a10b4e 0x175c39c807901a6) (w 0x4001c9e50bce 0xa63628179000e 0x174a021c16b0ba5 0x6b42e94047834e)))) (q (q (q (w 0x1560b485d28097 0x174a02ec4950ba5 0x2af42e94069872a 0x1d62d885d280e7) (w 0x174a03bc2fd0ba5 0x1b3c2e940798466 0x20e05585d280fb 0x174a043c1370ba5)) (q (w 0x1642e9408b814e 0xd601a85d280b3 0x176a024c0490ba5 0x1240664005800a) (w 0x177c07b84ad0dde 0x1428a85dd019e 0x2ec15740498002 0xbe2ee80f7005e))) (q (q (w 0x4002851500d9 0x93c03c40498092 0x104066800f00e6 0x175c2ee800501ee) (w 0x1bc2007c0090002 0x1402086ed005e 0x922007c00f0002 0x26ca017c0050a2a)) (q (w 0x226c0e785551152 0x12bc06685d903a2 0x3dc01785e300a6 0x17742eb800f0002) (w 0x2f2017c04913ca 0x1428a802f1612 0x2c2ea800f0002 0xa402f81828003))))) (q (q (q (q (w 0x8400080070016 0x2002c0330bae 0x5cc00440038006 0x8ac02e89e08013) (w 0x16fc035859500de 0xe5c2f185e104a6 0x42412985be801f 0x175c2ec8397001e)) (q (w 0xec0008009000a 0x3e17789e0800b 0x22f4007803d0bad 0x400480050032) (w 0xb402b40058076 0x127c0eb85df0006 0x178c15386ed0d92 0x14000800b0bae))) (q (q (w 0x177c07b80128007 0x1400080070dde 0x19c2d340078006 0x176c01b824500b6) (w 0xc0008015064e 0x2403085d88013 0x262eb8003000a 0x1c004810901a5)) (q (w 0x179c2eb80010e72 0xb643b785da800f 0x169c3c5875700fe 0x43c08f899f008a) (w 0x13140f78069089a 0x12a419381dd0986 0x2c10885e10de2 0x2600180050002)))) (q (q (q (w 0x1c4f2801b0545 0x1400085e70012 0x3459940078006 0xc4378400980b2) (w 0x6400488bd001e 0x140008003000e 0xd2000c00b0baa 0x8c2f04003809e)) (q (w 0x1e2998000800b 0x2004c0430001 0x91c000400d8482 0x4e1218000801f) (w 0x200ac0c70001 0x8fc000401980aa 0x8601f80008037 0x2011c8c10001))) (q (q (w 0x28f4000402980c6 0xbe4c88000805b 0x2018c1430001 0x2b40004033812a) (w 0xde10b8000806b 0x2008c0110001 0x1f4000403b92d6 0x60458000807b)) (q (w 0x9201fc1f502f9 0x14010400d801a 0x28c06740058052 0x8401880418dda) (w 0xc400d80248063 0x8c01d811c8037 0xd408e4023800e 0xc6002875b0076))))))))) (q (q (q (q (w 0x143ad80230081 0x24200dc0210036 0x13404f8089032a 0x1b7418e8747059a) (w 0x5400480050006 0xe007801d0032 0xc2419a80370171 0x2cbc17080f28047)) (q (w 0x66a01ac1130672 0x2642ed817100a2 0x102c1b480650682 0x10cc01a80970812) (w 0x8c0a5804b023e 0x130c03b803d0006 0x11340ff81fd003a 0x1c7c11181f5001e))) (q (q (w 0x40ee811d005e 0x28c00d8005117a 0x2408a8019002a 0xc07b80008007) (w 0xc2001c01b0012 0x4a003c003000e 0x1400d8075005e 0x5c13e40098006)) (q (w 0x52c1b4870b0e8e 0x20c5a780cb07aa 0x76411780c9021e 0xdbc0478081023a) (w 0x77401f802f03ea 0x1400d80750002 0x8400480070006 0x7a003c00d0007)))) (q (q (q (w 0x102004c085011a 0x9c008400d8052 0x179c01480a30e72 0x3e00681dd001a) (w 0x10cc00080711145 0x2c1c1b780470012 0x1bc403d4001800a 0x2c1c0a580010bb6)) (q (w 0x34003800306de 0x340ee800f0052 0x1752000c00b0042 0xe01080290072) (w 0xac0168085160d 0x190c12c82b71112 0x4741dc8b0f014a 0x8408a80870066))) (q (w 0x160028029004a 0xc002811b10f1 0x272000c00b0002 0x1754000850f0052) (w 0x210016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h79 h92 h95 h96 h109 h119 h123 h126 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1332 82),Z2466,Z4045⟩,⟨(R u65 Z440 65),Z1751,(R Z2749 u119 119),(R u65 Z440 65)⟩,⟨(R u96 Z815 96),(R Z2007 u119 119),(R (R Z3017 u114 114) u126 126),(R u96 Z815 96)⟩,⟨(R u82 Z1107 82),Z2211,Z3641,(R u82 Z1107 82)⟩⟩,⟨⟨Z159,(R u92 Z1429 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4110⟩,⟨(R Z506 u66 66),(R u98 Z1826 98),(R u63 Z2814 63),(R Z506 u66 66)⟩,⟨Z922,Z2042,(R (R Z3096 u28 28) u188 188),Z922⟩,⟨Z1158,Z2253,Z3914,Z1158⟩⟩,⟨⟨(R u65 Z239 65),Z1493,Z2647,Z4156⟩,⟨(R u92 Z594 92),Z1881,(R Z2908 u119 119),(R u92 Z594 92)⟩,⟨(R Z966 u81 81),Z2064,(R u63 Z3233 63),(R Z966 u81 81)⟩,⟨(R u96 Z1216 96),(R (R (R u45 Z2300 45) u61 61) u173 173),Z3944,(R u96 Z1216 96)⟩⟩,⟨⟨Z345,(R u96 Z1538 96),Z2700,Z345⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1944 98),Z2958,(R (R Z670 u79 79) u109 109)⟩,⟨Z1053,(R u98 Z2158 98),(R u63 Z3269 63),Z1053⟩,⟨Z1268,(R u63 Z2390 63),(R (R Z3976 u15 15) u79 79),Z1268⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1366 u28 28) u155 155),Z2476,Z4053⟩,⟨(R u65 Z447 65),Z1778,(R u62 Z2755 62),(R u65 Z447 65)⟩,⟨(R u96 Z819 96),Z2011,(R u63 Z3025 63),(R u96 Z819 96)⟩,⟨(R u82 Z1114 82),(R Z2221 u123 123),Z3773,(R u82 Z1114 82)⟩⟩,⟨⟨Z194,(R u96 (R u92 Z1437 92) 96),(R Z2615 u179 179),Z4118⟩,⟨Z522,(R u98 Z1837 98),(R u63 Z2821 63),Z522⟩,⟨(R Z941 u17 17),Z2046,(R u92 Z3113 92),(R Z941 u17 17)⟩,⟨(R Z1178 u119 119),Z2257,Z3922,(R Z1178 u119 119)⟩⟩,⟨⟨Z293,(R Z1497 u95 95),Z2665,Z4162⟩,⟨(R u92 Z608 92),(R (R Z1899 u97 97) u109 109),Z2912,(R u92 Z608 92)⟩,⟨(R u82 Z1000 82),Z2106,(R u63 Z3241 63),(R u82 Z1000 82)⟩,⟨(R u96 Z1223 96),(R u45 Z2333 45),Z3952,(R u96 Z1223 96)⟩⟩,⟨⟨(R Z351 u79 79),(R u63 Z1568 63),(R (R Z2722 u61 61) u181 181),(R Z351 u79 79)⟩,⟨Z713,Z1955,(R Z2962 u123 123),Z713⟩,⟨Z1063,Z2166,Z3321,Z1063⟩,⟨Z1277,(R u127 Z2414 127),Z4023,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u92 Z1375 92),(R Z2485 u128 128),Z4060⟩,⟨Z455,Z1789,Z2789,Z455⟩,⟨(R u96 Z823 96),Z2020,(R u63 Z3035 63),(R u96 Z823 96)⟩,⟨(R u82 Z1121 82),Z2229,Z3866,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1447,Z2624,Z4135⟩,⟨Z558,(R u98 Z1841 98),Z2859,Z558⟩,⟨Z952,Z2054,(R u127 Z3163 127),Z952⟩,⟨Z1182,Z2266,Z3929,Z1182⟩⟩,⟨⟨Z304,(R u62 Z1507 62),Z2681,Z304⟩,⟨(R u45 Z637 45),Z1905,(R (R Z2938 u61 61) u185 185),(R u45 Z637 45)⟩,⟨(R u82 Z1012 82),(R (R Z2116 u97 97) u109 109),(R u63 Z3245 63),(R u82 Z1012 82)⟩,⟨(R u96 Z1228 96),Z2370,Z3959,(R u96 Z1228 96)⟩⟩,⟨⟨Z388,(R u96 (R u92 Z1649 92) 96),Z2733,Z388⟩,⟨Z721,(R Z1983 u167 167),(R u62 Z2977 62),Z721⟩,⟨(R Z1070 u81 81),(R Z2196 u171 171),Z3488,(R Z1070 u81 81)⟩,⟨(R Z1285 u81 81),Z2435,Z4030,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u92 Z1424 92),Z2499,Z4103⟩,⟨Z491,(R Z1793 u97 97),(R (R Z2804 u114 114) u126 126),Z491⟩,⟨(R u82 Z907 82),Z2031,Z3074,(R u82 Z907 82)⟩,⟨(R Z1153 u151 151),Z2240,Z3906,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1473 u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z4139⟩,⟨(R Z564 u79 79),(R u45 Z1860 45),Z2901,(R Z564 u79 79)⟩,⟨Z962,Z2059,(R (R u62 (R Z3198 u61 61) 62) u190 190),Z962⟩,⟨Z1212,Z2275,Z3936,Z1212⟩⟩,⟨⟨Z330,(R u96 Z1527 96),(R Z2695 u114 114),Z330⟩,⟨Z652,(R u98 Z1937 98),Z2948,Z652⟩,⟨Z1039,(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1039⟩,⟨Z1251,(R (R Z2380 u109 109) u126 126),(R (R Z3969 u15 15) u79 79),Z1251⟩⟩,⟨⟨Z405,(R u98 Z1736 98),Z2744,Z405⟩,⟨Z788,Z1991,Z3001,Z788⟩,⟨Z1076,Z2201,Z3525,Z1076⟩,⟨(R u82 Z1323 82),(R Z2460 u176 176),Z4038,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,Z2470,Z4046⟩,⟨(R u65 Z441 65),Z1763,(R Z2750 u119 119),(R u65 Z441 65)⟩,⟨Z816,(R Z2008 u119 119),(R u63 Z3019 63),Z816⟩,⟨(R u82 Z1108 82),(R Z2217 u123 123),Z3661,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u96 (R u92 Z1432 92) 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4111⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),(R u63 Z2815 63),(R Z509 u66 66)⟩,⟨Z926,Z2043,(R (R Z3097 u28 28) u188 188),Z926⟩,⟨Z1161,Z2254,Z3915,Z1161⟩⟩,⟨⟨Z244,(R Z1494 u95 95),Z2652,Z4158⟩,⟨(R u92 Z597 92),Z1882,(R (R Z2909 u119 119) u128 128),(R u92 Z597 92)⟩,⟨(R Z967 u81 81),(R u45 Z2076 45),(R u63 Z3234 63),(R Z967 u81 81)⟩,⟨(R u96 Z1217 96),(R (R (R u45 Z2302 45) u61 61) u173 173),Z3945,(R u96 Z1217 96)⟩⟩,⟨⟨(R Z347 u79 79),(R u96 Z1540 96),Z2703,(R Z347 u79 79)⟩,⟨Z671,(R u98 Z1948 98),(R Z2959 u123 123),Z671⟩,⟨Z1057,(R u98 Z2160 98),(R u63 Z3270 63),Z1057⟩,⟨Z1271,(R u63 (R u45 Z2394 45) 63),(R (R Z3977 u15 15) u79 79),Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1367 u155 155),Z2479,Z4054⟩,⟨(R u65 Z449 65),Z1780,(R Z2776 u50 50),(R u65 Z449 65)⟩,⟨(R u96 Z820 96),Z2013,(R u63 Z3029 63),(R u96 Z820 96)⟩,⟨(R u82 Z1115 82),(R Z2222 u123 123),Z3774,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u92 Z1438 92) 96),(R Z2616 u179 179),Z4119⟩,⟨Z542,(R u98 Z1838 98),(R u63 Z2823 63),Z542⟩,⟨Z948,Z2047,(R u92 Z3117 92),Z948⟩,⟨(R (R Z1179 u95 95) u119 119),Z2259,Z3923,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1498,Z2678,Z4163⟩,⟨(R u92 Z610 92),(R (R Z1900 u97 97) u109 109),Z2932,(R u92 Z610 92)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z2111 u97 97) u109 109),(R u63 Z3242 63),(R u92 (R u82 Z1007 82) 92)⟩,⟨(R u96 Z1225 96),(R u62 (R u45 Z2339 45) 62),Z3955,(R u96 Z1225 96)⟩⟩,⟨⟨Z381,(R u63 Z1571 63),(R (R Z2724 u61 61) u181 181),Z381⟩,⟨Z718,Z1958,(R Z2964 u123 123),Z718⟩,⟨Z1064,(R Z2191 u171 171),Z3325,Z1064⟩,⟨Z1280,(R u127 Z2416 127),Z4025,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1381,(R Z2486 u128 128),Z4061⟩,⟨Z460,Z1790,Z2795,Z460⟩,⟨(R Z825 u79 79),Z2021,(R u63 Z3036 63),(R Z825 u79 79)⟩,⟨Z1126,Z2230,Z3895,Z1126⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1469 u61 61) u157 157),Z2630,Z4136⟩,⟨(R Z559 u79 79),Z1850,Z2862,(R Z559 u79 79)⟩,⟨Z953,Z2055,(R u127 Z3165 127),Z953⟩,⟨Z1192,Z2267,Z3931,Z1192⟩⟩,⟨⟨Z307,(R u62 Z1509 62),Z2682,Z307⟩,⟨(R u45 Z638 45),(R u34 Z1917 34),Z2944,(R u45 Z638 45)⟩,⟨Z1023,Z2117,(R u63 Z3246 63),Z1023⟩,⟨Z1235,(R (R Z2376 u109 109) u126 126),(R (R Z3963 u15 15) u79 79),Z1235⟩⟩,⟨⟨Z400,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2735,Z400⟩,⟨Z722,(R Z1984 u167 167),(R u62 Z2978 62),Z722⟩,⟨(R Z1071 u81 81),Z2197,Z3495,(R Z1071 u81 81)⟩,⟨(R Z1286 u81 81),(R Z2456 u176 176),Z4031,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨Z139,(R u96 (R u92 Z1425 92) 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4105⟩,⟨Z495,(R Z1794 u97 97),(R (R Z2805 u114 114) u126 126),Z495⟩,⟨(R u82 Z910 82),Z2039,(R Z3092 u188 188),(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),Z2242,Z3907,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R Z2643 u119 119),Z4153⟩,⟨Z565,(R u45 Z1866 45),Z2904,Z565⟩,⟨Z963,Z2060,(R (R u62 (R Z3199 u61 61) 62) u190 190),Z963⟩,⟨(R u96 Z1213 96),(R u45 Z2285 45),Z3937,(R u96 Z1213 96)⟩⟩,⟨⟨Z333,(R u96 Z1528 96),(R Z2696 u114 114),Z333⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1938 98),Z2955,(R (R Z666 u79 79) u109 109)⟩,⟨(R Z1044 u17 17),(R u98 Z2152 98),(R u63 (R u62 Z3265 62) 63),(R Z1044 u17 17)⟩,⟨Z1262,Z2382,(R (R Z3970 u15 15) u79 79),Z1262⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1739 98),Z2746,(R u1 Z426 1)⟩,⟨Z790,Z1997,Z3007,Z790⟩,⟨(R u18 Z1081 18),Z2203,Z3613,(R u18 Z1081 18)⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2462,Z4039,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1363 u28 28) u155 155),Z2472,Z4047⟩,⟨(R u65 Z443 65),Z1764,(R Z2752 u119 119),(R u65 Z443 65)⟩,⟨(R u96 Z817 96),(R Z2009 u119 119),(R u63 Z3023 63),(R u96 Z817 96)⟩,⟨(R u82 Z1109 82),(R Z2219 u123 123),Z3756,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u92 Z1433 92) 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4112⟩,⟨Z512,(R u98 Z1828 98),(R u63 Z2817 63),Z512⟩,⟨Z934,Z2044,Z3111,Z934⟩,⟨Z1167,Z2255,Z3916,Z1167⟩⟩,⟨⟨Z249,(R Z1495 u95 95),Z2656,Z4159⟩,⟨(R u92 Z601 92),Z1888,(R (R Z2910 u119 119) u128 128),(R u92 Z601 92)⟩,⟨(R u82 Z997 82),Z2093,(R u63 Z3235 63),(R u82 Z997 82)⟩,⟨Z1218,Z2329,Z3949,Z1218⟩⟩,⟨⟨(R Z348 u79 79),(R Z1551 u126 126),Z2706,(R Z348 u79 79)⟩,⟨(R Z695 u142 142),(R u98 Z1949 98),(R Z2960 u123 123),(R Z695 u142 142)⟩,⟨Z1058,(R u98 Z2161 98),(R u63 Z3272 63),Z1058⟩,⟨Z1273,(R u63 (R u45 Z2396 45) 63),(R (R Z3978 u15 15) u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u92 Z1369 92),(R Z2482 u128 128),Z4056⟩,⟨(R u65 Z450 65),Z1781,Z2782,(R u65 Z450 65)⟩,⟨Z821,Z2016,(R u63 Z3030 63),Z821⟩,⟨(R u82 Z1119 82),Z2223,Z3816,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 (R u92 Z1439 92) 96),(R Z2619 u179 179),Z4121⟩,⟨Z547,(R u98 Z1839 98),(R u63 Z2824 63),Z547⟩,⟨Z949,Z2051,(R (R Z3118 u123 123) u128 128),Z949⟩,⟨(R (R Z1180 u95 95) u119 119),Z2261,Z3924,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1499 u95 95),Z2679,Z4165⟩,⟨Z618,(R (R Z1903 u97 97) u109 109),(R (R Z2933 u61 61) u185 185),Z618⟩,⟨(R u82 Z1009 82),(R (R Z2112 u97 97) u109 109),(R u63 Z3243 63),(R u82 Z1009 82)⟩,⟨(R u96 Z1226 96),(R u62 Z2345 62),Z3956,(R u96 Z1226 96)⟩⟩,⟨⟨Z384,(R u96 (R u92 Z1643 92) 96),(R (R Z2726 u61 61) u181 181),Z384⟩,⟨Z719,(R Z1979 u167 167),Z2965,Z719⟩,⟨Z1065,(R Z2193 u171 171),Z3328,Z1065⟩,⟨(R Z1282 u81 81),(R u127 Z2425 127),Z4028,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),(R Z2487 u128 128),Z4062⟩,⟨Z471,Z1791,(R (R Z2800 u114 114) u126 126),Z471⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2026,(R u63 Z3037 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,Z2233,(R (R Z3897 u15 15) u79 79),Z1129⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1470 u61 61) u157 157),Z2636,Z4137⟩,⟨(R Z561 u79 79),Z1852,Z2897,(R Z561 u79 79)⟩,⟨Z960,Z2057,(R (R Z3175 u109 109) u126 126),Z960⟩,⟨(R u96 Z1210 96),Z2268,Z3934,(R u96 Z1210 96)⟩⟩,⟨⟨Z310,(R u62 Z1510 62),Z2690,Z310⟩,⟨(R Z639 u15 15),(R u98 Z1932 98),Z2946,(R Z639 u15 15)⟩,⟨Z1027,(R u98 Z2145 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z1027⟩,⟨Z1239,(R (R Z2378 u109 109) u126 126),(R (R Z3964 u15 15) u79 79),Z1239⟩⟩,⟨⟨Z402,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z402⟩,⟨Z723,Z1985,Z2994,Z723⟩,⟨(R Z1072 u81 81),Z2198,Z3496,(R Z1072 u81 81)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2458 u176 176),Z4032,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨Z146,(R u96 (R u92 Z1426 92) 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4108⟩,⟨Z498,(R Z1795 u97 97),(R u63 Z2808 63),Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2040,(R (R Z3093 u28 28) u188 188),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u151 151),Z2250,Z3909,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1482,(R (R Z2645 u119 119) u123 123),Z4154⟩,⟨(R (R Z588 u28 28) u140 140),(R u45 Z1867 45),(R (R Z2906 u119 119) u128 128),(R (R Z588 u28 28) u140 140)⟩,⟨(R Z964 u81 81),Z2062,(R (R u62 (R Z3200 u61 61) 62) u190 190),(R Z964 u81 81)⟩,⟨Z1214,(R (R (R u45 Z2297 45) u61 61) u173 173),Z3938,Z1214⟩⟩,⟨⟨Z336,(R u96 Z1529 96),(R Z2697 u114 114),Z336⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1942 98),Z2956,(R (R Z667 u79 79) u109 109)⟩,⟨Z1051,(R u98 Z2154 98),(R u63 (R u62 Z3266 62) 63),Z1051⟩,⟨Z1265,(R u63 (R u45 Z2385 45) 63),(R (R Z3972 u15 15) u79 79),Z1265⟩⟩,⟨⟨(R u65 Z434 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2747 u119 119),(R u65 Z434 65)⟩,⟨Z792,Z2002,(R (R Z3013 u114 114) u126 126),Z792⟩,⟨(R u18 Z1094 18),Z2205,Z3632,(R u18 Z1094 18)⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2463,Z4041,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1364 u28 28) u155 155),Z2474,Z4048⟩,⟨(R u65 Z446 65),Z1777,Z2753,(R u65 Z446 65)⟩,⟨Z818,(R Z2010 u119 119),(R u63 Z3024 63),Z818⟩,⟨(R u82 Z1113 82),(R Z2220 u123 123),Z3765,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u92 Z1436 92),Z2594,Z4115⟩,⟨Z516,(R u98 Z1836 98),(R u63 Z2820 63),Z516⟩,⟨Z935,Z2045,(R u92 Z3112 92),Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2256,(R (R Z3919 u15 15) u79 79),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z281,(R Z1496 u95 95),Z2664,Z4160⟩,⟨(R u92 Z605 92),Z1894,(R Z2911 u128 128),(R u92 Z605 92)⟩,⟨(R u92 (R u82 Z998 82) 92),Z2100,(R u63 Z3236 63),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u96 Z1222 96),(R u62 (R u45 Z2332 45) 62),Z3950,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z350 u79 79),(R u63 Z1566 63),(R (R Z2721 u61 61) u181 181),(R Z350 u79 79)⟩,⟨Z701,(R u98 Z1950 98),(R Z2961 u123 123),Z701⟩,⟨Z1059,(R u98 Z2163 98),Z3317,Z1059⟩,⟨Z1274,(R u63 Z2399 63),(R (R Z3979 u15 15) u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u92 Z1370 92),(R Z2484 u128 128),Z4059⟩,⟨(R u65 Z452 65),Z1782,Z2783,(R u65 Z452 65)⟩,⟨(R u96 Z822 96),Z2019,(R u63 Z3031 63),(R u96 Z822 96)⟩,⟨(R u82 Z1120 82),Z2224,Z3854,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1444 92),Z2623,Z4122⟩,⟨Z554,(R u98 Z1840 98),(R u63 Z2826 63),Z554⟩,⟨Z950,Z2052,(R u127 Z3161 127),Z950⟩,⟨(R (R Z1181 u95 95) u119 119),Z2262,Z3928,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1500,Z2680,Z300⟩,⟨(R u45 Z628 45),(R (R Z1904 u97 97) u109 109),(R (R Z2935 u61 61) u185 185),(R u45 Z628 45)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R (R Z2115 u97 97) u109 109),(R u63 Z3244 63),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1227,Z2368,Z3957,Z1227⟩⟩,⟨⟨Z387,(R u96 (R u92 Z1644 92) 96),Z2732,Z387⟩,⟨Z720,(R Z1982 u167 167),(R u62 Z2966 62),Z720⟩,⟨Z1069,(R Z2195 u171 171),Z3445,Z1069⟩,⟨(R Z1283 u81 81),(R (R Z2430 u79 79) u109 109),Z4029,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1421 92) 96),Z2488,Z4063⟩,⟨Z472,Z1792,(R (R Z2801 u114 114) u126 126),Z472⟩,⟨(R u82 Z906 82),Z2029,Z3071,(R u82 Z906 82)⟩,⟨(R Z1151 u151 151),Z2235,Z3902,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1471 u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z4138⟩,⟨(R Z563 u79 79),(R u45 Z1854 45),Z2898,(R Z563 u79 79)⟩,⟨Z961,Z2058,(R u62 Z3196 62),Z961⟩,⟨Z1211,Z2273,Z3935,Z1211⟩⟩,⟨⟨Z329,(R u62 Z1519 62),Z2691,Z329⟩,⟨Z650,(R u98 Z1936 98),Z2947,Z650⟩,⟨Z1038,(R u98 Z2148 98),(R u127 Z3255 127),Z1038⟩,⟨Z1248,(R (R Z2379 u109 109) u126 126),(R (R Z3965 u15 15) u79 79),Z1248⟩⟩,⟨⟨Z403,(R u98 Z1735 98),Z2743,Z403⟩,⟨Z777,Z1988,Z2995,Z777⟩,⟨(R Z1074 u81 81),Z2200,Z3498,(R Z1074 u81 81)⟩,⟨(R u82 Z1319 82),(R Z2459 u176 176),Z4034,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z158,(R u96 (R u92 Z1427 92) 96),Z2525,Z4109⟩,⟨Z504,(R Z1796 u97 97),(R u63 Z2811 63),Z504⟩,⟨Z917,Z2041,(R (R Z3094 u28 28) u188 188),Z917⟩,⟨Z1156,Z2252,Z3912,Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1491,(R (R Z2646 u119 119) u123 123),Z4155⟩,⟨(R (R Z590 u28 28) u140 140),(R Z1875 u33 33),(R (R Z2907 u119 119) u128 128),(R (R Z590 u28 28) u140 140)⟩,⟨(R Z965 u81 81),Z2063,(R (R u62 (R Z3201 u61 61) 62) u190 190),(R Z965 u81 81)⟩,⟨Z1215,(R (R (R u45 Z2299 45) u61 61) u173 173),(R (R Z3940 u15 15) u79 79),Z1215⟩⟩,⟨⟨Z342,Z1534,(R Z2699 u114 114),Z342⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1943 98),Z2957,(R (R Z668 u79 79) u109 109)⟩,⟨Z1052,(R u98 Z2157 98),(R u63 (R u62 Z3267 62) 63),Z1052⟩,⟨Z1267,(R u63 Z2388 63),(R (R Z3975 u15 15) u79 79),Z1267⟩⟩,⟨⟨(R u65 Z437 65),Z1746,(R Z2748 u119 119),(R u65 Z437 65)⟩,⟨Z795,(R Z2005 u119 119),(R (R Z3016 u114 114) u126 126),Z795⟩,⟨(R u82 Z1103 82),Z2207,Z3639,(R u82 Z1103 82)⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2465,Z4044,(R u92 (R u82 Z1329 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
