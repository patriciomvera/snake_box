import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2554812 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16107044928) (lf 548871) (lf 548871)) (lf 15637749927) (lf 15906480269) (lf 139104933028053)) (node (lf 43432789794827) (lf 97318524493969) (lf 6241820755) (lf 8657969217)) (node (lf 100615582834823) (lf 66524816023577) (lf 1843297) (lf 117657408552976)) (node (lf 53330676293663) (lf 70922862567481) (lf 15839543498) (lf 1335360))) (node (node (node (lf 9597689991) (lf 13825253454) (lf 9597689991) (lf 9597689991)) (lf 12550774955) (lf 114363102445710) (lf 2039929)) (node (lf 2951695242168969052168) (lf 102816485367955) (lf 14564384967) (lf 3326245)) (node (lf 7969822190145161560200) (lf 67624059232307) (lf 13060808269526108487714) (lf 113259898847256)) (node (lf 319523) (lf 1745101) (lf 139104396091597) (lf 16912449571))) (node (node (node (lf 110512261111943) (lf 15369764960) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 132505178595529) (lf 1702428837122293818)) (node (lf 1812127763) (lf 12148170901) (lf 123709622509769) (lf 3227973)) (node (lf 51131384569883) (lf 102816283967642) (lf 495453140528185382) (lf 117658213859356)) (node (lf 1482925) (lf 1035945575865450695) (lf 132507057660081) (lf 102266795671606))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 8855446076609906933904) (lf 1056831)) (node (lf 117108257235091) (lf 12416639143) (lf 1720522) (lf 3309941)) (node (lf 52228882915351) (lf 139100906021021) (lf 136905372803303) (lf 14362001438)) (node (lf 127005875364007) (lf 13893214411) (lf 16443662547) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 13825065027) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 44535523106831) (lf 9150688575524852891828)) (node (lf 96216999387275) (lf 132503030800529) (lf 14295916693) (lf 3195139)) (node (lf 963853893275631750) (lf 101717107875993) (lf 4722803383716721393744) (lf 126453501706256)) (node (lf 53330676293661) (lf 4722659250934311747616) (lf 129757540335786) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 133054732320846) (lf 10134610055) (lf 10134610055)) (lf 12550758539) (lf 62127843434573) (lf 576527280542384184)) (node (lf 114909770817679) (lf 133602945163411) (lf 972895731106496662) (lf 3244331)) (node (lf 32437673631771) (lf 4501284810151336230938) (lf 827491) (lf 126454038577176)) (node (lf 1368227) (lf 1630279) (lf 7584211023) (lf 11677466670))) (node (node (node (lf 756688309946753158) (lf 136354475212896) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189349415) (lf 132505178595473) (lf 4722929499901061333084)) (node (lf 5570256915) (lf 16443187381) (lf 119311441666201) (lf 3244363)) (node (lf 86322065875085) (lf 35738222026781) (lf 128108608643239) (lf 131951865233436)) (node (lf 1368103) (lf 5436416071) (lf 132506990543024) (lf 117659958689846))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 63227757748243) (lf 909407)) (node (lf 1237015) (lf 12282290327) (lf 14094516378) (lf 3187075)) (node (lf 3468267126628559273998) (lf 1135011022429913260) (lf 136905372803273) (lf 15435874334)) (node (lf 8486285992611741450374) (lf 13758980235) (lf 16309313747) (lf 126456320278586)))) (node (node (node (node (lf 1335443) (lf 1876035) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 4058707078566841466894) (lf 2039991)) (node (lf 113811198713999) (lf 32439284441139) (lf 1761367) (lf 3326211)) (node (lf 3246879176145877778452) (lf 136901614182553) (lf 15101264080) (lf 138548129792016)) (node (lf 53330676293649) (lf 581699) (lf 68727060930605) (lf 1876003))) (node (node (node (lf 13355901063) (lf 14362124374) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 62127843434513) (lf 16712114393)) (node (lf 114910844559501) (lf 1482805) (lf 53332287348761) (lf 3162419)) (node (lf 10537361555) (lf 103916399648923) (lf 1876195) (lf 138548666662936)) (node (lf 368681) (lf 98531217821732469624815622) (lf 7449731119) (lf 123156980039726))) (node (node (node (lf 1812062219) (lf 16107044965) (lf 1812062219) (lf 1812062219)) (lf 4058562945784431820814) (lf 132506252353737) (lf 16980541676)) (node (lf 10403111059) (lf 1499191) (lf 136903762026649) (lf 3162467)) (node (lf 720662262378037388) (lf 68723839311925) (lf 15504007367) (lf 286750)) (node (lf 56628003266567) (lf 14564335817) (lf 67627817787491) (lf 126456051843126))) (node (node (node (lf 774704907479523466) (lf 138554706460786) (lf 774704907479523466) (lf 774704907479523466)) (lf 62126769446957) (lf 16309199059) (lf 8658067577)) (node (lf 30238650327059) (lf 66524279136309) (lf 53332555702301) (lf 85771570872336)) (node (lf 18144022470673) (lf 4362592303) (lf 9150666052579048063176) (lf 16912449566)) (node (lf 3825541159) (lf 13893197963) (lf 2007157) (lf 138550948364346)))) (node (node (node (node (lf 1543626759) (lf 16643981379) (lf 1543626759) (lf 1543626759)) (lf 10994520700901422022666) (lf 113813078204559) (lf 1892567)) (node (lf 927820697673220230) (lf 63225610002451) (lf 423386749323493398) (lf 3195173)) (node (lf 7969714099905612644488) (lf 1116994424494424216) (lf 123709555343520) (lf 100065759117336)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 16175177901) (lf 16241279011))) (node (node (node (lf 92918464454791) (lf 133055269191766) (lf 92918464454791) (lf 92918464454791)) (lf 15906218155) (lf 123709085573325) (lf 1121530463204868280)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 66526963769369) (lf 3309881)) (node (lf 12550627475) (lf 103366643826858) (lf 1892455) (lf 100066027552796)) (node (lf 1482915) (lf 118210990497927) (lf 62129856913457) (lf 131953073193006))) (node (node (node (lf 5033385995) (lf 16643981413) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 8855446076609906966728) (lf 139104597409980)) (node (lf 14161240211) (lf 279253966913847318) (lf 136903761928345) (lf 3211625)) (node (lf 846764701413179532) (lf 103916399665309) (lf 1908841) (lf 12482723870)) (node (lf 96218610196615) (lf 15638012041) (lf 549502933931933778) (lf 138550679928886))) (node (node (lf 25840603766799) (lf 91882494582086001678942224) (lf 16309182611) (lf 8658034801)) (node (lf 47832447049751) (lf 66524279136297) (lf 6510338079) (lf 102264245534736)) (node (lf 35736342749209) (lf 4228309039) (lf 9150666052578913616040) (lf 12215148598)) (node (lf 7046897705) (lf 14027432139) (lf 112434676557187076642734132) (lf 15033172032))))) (node (node (node (node (node (lf 548883) (lf 16241279040) (lf 548883) (lf 548883)) (lf 12416589993) (lf 1062963875027697804) (lf 139104933028021)) (node (lf 25840603750407) (lf 132503030849705) (lf 7852433491) (lf 8657838145)) (node (lf 118207768879239) (lf 94300641436780481642561560) (lf 53332555800657) (lf 123154966773776)) (node (lf 35736342732825) (lf 35737953509409) (lf 15839543466) (lf 548899))) (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 102816082649227) (lf 113813011087502) (lf 66528306077785)) (node (lf 114908697059469) (lf 133603213615283) (lf 14430134471) (lf 3211559)) (node (lf 1269787) (lf 67624059232299) (lf 16309346531) (lf 117657945423896)) (node (lf 352291) (lf 1876173) (lf 139104396091565) (lf 16912769148))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 114912858284177) (lf 2072701)) (node (lf 3422740499) (lf 16443154611) (lf 136904298930391) (lf 3293509)) (node (lf 88521223397525) (lf 1548349) (lf 495452590436827174) (lf 123155772080156)) (node (lf 1876141) (lf 1035941177416278150) (lf 132506789224625) (lf 12214337590))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 8855446076609772716176) (lf 1007727)) (node (lf 99516339658901) (lf 12416639127) (lf 14094516378) (lf 3342709)) (node (lf 3468132018089646800910) (lf 139100905971869) (lf 132506789404873) (lf 15033171998)) (node (lf 127005338427527) (lf 13893214411) (lf 16443662515) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 61028331806735) (lf 2040051)) (node (lf 113809185431691) (lf 797232803100295312) (lf 16443449557) (lf 3227907)) (node (lf 963870385950048390) (lf 136901614297257) (lf 4722803383716721393696) (lf 131951059927056)) (node (lf 35736342700049) (lf 4722659250934311682080) (lf 15168258218) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 6862972516324592599178) (lf 53331750412361) (lf 576527280542253112)) (node (lf 97316510998665) (lf 133603213598867) (lf 1777753) (lf 3309867)) (node (lf 32437673615379) (lf 4501284810151336165402) (lf 860261) (lf 131951596797976)) (node (lf 1400995) (lf 47834058006599) (lf 7584210991) (lf 11677491246))) (node (node (node (lf 900812294115631238) (lf 138553498501216) (lf 900812294115631238) (lf 900812294115631238)) (lf 26941189316623) (lf 132506252353741) (lf 4722929499901061333052)) (node (lf 10134659219) (lf 12685058197) (lf 136903762043033) (lf 3162451)) (node (lf 103914386186389) (lf 68723839311931) (lf 15638257863) (lf 133051376877596)) (node (lf 30239724216359) (lf 14027399367) (lf 132506722107568) (lf 123157516910646))) (node (node (node (lf 86321394720907) (lf 136355548954736) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446959) (lf 12470512450370236071954) (lf 909375)) (node (lf 30238650343447) (lf 828762948696850582) (lf 68725987057749) (lf 3219847)) (node (lf 3468267126078467915790) (lf 1135011022027194524) (lf 136905372803241) (lf 16107044894)) (node (lf 8486322021408760414342) (lf 13758980235) (lf 16309313715) (lf 131953878499386)))) (node (node (node (node (lf 89070240874630) (lf 15435874371) (lf 89070240874630) (lf 89070240874630)) (lf 25841543503883) (lf 4058707078016750108686) (lf 1990887)) (node (lf 113811198697611) (lf 63225610018867) (lf 47834326425623) (lf 3350935)) (node (lf 3246879176145877778440) (lf 1116994424628740264) (lf 123709555343520) (lf 85772107743256)) (node (lf 88521223381137) (lf 614467) (lf 13429734148748914294828) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 62128917192781) (lf 16712114361)) (node (lf 114910844690577) (lf 3825639475) (lf 66526426882073) (lf 3195187)) (node (lf 102814874558603) (lf 103916399583387) (lf 1908965) (lf 10469228572)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 13503521126143398363182) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 16108003440) (lf 2885804043) (lf 2885804043)) (lf 4058562945234340462606) (lf 123709085524113) (lf 139104597409980)) (node (lf 12013723795) (lf 31339772698647) (lf 136904298930377) (lf 3228003)) (node (lf 846764701413228692) (lf 35738221912093) (lf 15504007335) (lf 1335326)) (node (lf 88858040197222780681601030) (lf 15638077641) (lf 67627817787443) (lf 131953610063926))) (node (node (node (lf 918828891648401546) (lf 138555109113976) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416572945) (lf 14295916691) (lf 8658067569)) (node (lf 47830836371475) (lf 35737953558569) (lf 68725987057693) (lf 9663922192)) (node (lf 35736342749213) (lf 4362592287) (lf 9150666052579048063144) (lf 11677319203)) (node (lf 7046766631) (lf 1663115) (lf 68727597867123) (lf 548928)))) (node (node (node (node (lf 4764852231) (lf 16912449603) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 114363102478534) (lf 1892535)) (node (lf 927837190347636870) (lf 92484965266054652776169490) (lf 423386199232135190) (lf 3227941)) (node (lf 7969822190145161576596) (lf 1531963) (lf 123709555343520) (lf 102264782405656)) (node (lf 88521156264080) (lf 1679561) (lf 16980484301) (lf 16241680498))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 132505178595533) (lf 8389615731)) (node (lf 7674638256168252850316) (lf 4094074901) (lf 123709622509781) (lf 3350935)) (node (lf 12550627467) (lf 103366643826842) (lf 61029808365607) (lf 102265050841116)) (node (lf 1417385) (lf 127008023109831) (lf 62129856716849) (lf 133052584837166))) (node (node (node (lf 11476770955) (lf 16644874360) (lf 11476770955) (lf 11476770955)) (lf 96768768688294) (lf 8265082710607389065360) (lf 1056891)) (node (lf 14161436819) (lf 279253416822489110) (lf 9150593986187843240136) (lf 3309929)) (node (lf 18144022454287) (lf 139100906021045) (lf 66528037642343) (lf 524318)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 549502933931933746) (lf 12482773050))) (node (node (lf 43432789811215) (lf 91882494649641645356941328) (lf 1089988771796639890) (lf 8658034785)) (node (lf 84023517438318590189256710) (lf 66524279136281) (lf 6376054863) (lf 9664200720)) (node (lf 53328528793625) (lf 4228309023) (lf 15906660555) (lf 12482723875)) (node (lf 11879653543) (lf 15906480331) (lf 139104933028083) (lf 827456))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981376) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 1695823) (lf 139104664330421)) (node (lf 43432789794823) (lf 132503030849681) (lf 14564368595) (lf 3162371)) (node (lf 118209782161559) (lf 101717107974297) (lf 53332555800609) (lf 9664503824)) (node (lf 53328528777241) (lf 2398355985748246003744) (lf 129757540335786) (lf 13825064995))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 12550791339) (lf 1712209) (lf 66528306077753)) (node (lf 88520417992841) (lf 102816619585683) (lf 14430134423) (lf 3309863)) (node (lf 17044376608787) (lf 67624059232283) (lf 1089997568963535010) (lf 123155503644696)) (node (lf 417827) (lf 1876181) (lf 9298240007367613317292) (lf 100067235512366))) (node (node (node (lf 110511187435657) (lf 131956428636256) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 132506252353743) (lf 68727732084797)) (node (lf 5570224147) (lf 12685090997) (lf 123709622509721) (lf 3342661)) (node (lf 88521223397517) (lf 35738222026805) (lf 15638257891) (lf 15369207836)) (node (lf 1876149) (lf 1035945575462789254) (lf 132506990739664) (lf 12214362166))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 35737416622125) (lf 1728595) (lf 1007711)) (node (lf 117108525703317) (lf 100617327796375) (lf 1720474) (lf 3252619)) (node (lf 3468267126628559306774) (lf 139100905906333) (lf 132506789404841) (lf 827422)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 134706483716307) (lf 12483076154)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 4058707078566841499718) (lf 2040039)) (node (lf 96216999387271) (lf 1080961228892078224) (lf 14564368533) (lf 3285391)) (node (lf 1253401) (lf 136901614297241) (lf 4722803383716721328160) (lf 133050571571216)) (node (lf 53328528744465) (lf 4722659250934043246624) (lf 1941613) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 62128917192783) (lf 576527279736946744)) (node (lf 114908697043081) (lf 8929043885775664726162) (lf 66526426882133) (lf 3211569)) (node (lf 32437673615371) (lf 4501284809600976371738) (lf 893029) (lf 133051108442136)) (node (lf 1466531) (lf 56630687948871) (lf 7449927759) (lf 113261375242286))) (node (node (node (lf 900812294652559497) (lf 15435874405) (lf 900812294652559497) (lf 900812294652559497)) (lf 4058562945784431853606) (lf 123709085556881) (lf 4722929499901061201980)) (node (lf 12013707411) (lf 16443220149) (lf 136904298930389) (lf 3342675)) (node (lf 103914386186381) (lf 68723570860061) (lf 15638257831) (lf 136349911810076)) (node (lf 56628003282983) (lf 14564270279) (lf 1085497268139327664) (lf 12214640694))) (node (node (node (lf 95118293082253) (lf 138554572243056) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688721) (lf 14430150867) (lf 778303)) (node (lf 47830836387863) (lf 1515577) (lf 53332555767837) (lf 3244411)) (node (lf 1318945) (lf 4362592315) (lf 132506789159081) (lf 16241279006)) (node (lf 1384489) (lf 1695947) (lf 16309182643) (lf 133053390143546)))) (node (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 114912858300615) (lf 1990871)) (node (lf 113811198697607) (lf 32439284424723) (lf 423386749323591750) (lf 3162391)) (node (lf 101715094462613) (lf 1116994424628740248) (lf 15101264032) (lf 10200793112)) (node (lf 123705863938201) (lf 680003) (lf 16980517101) (lf 16107044899))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 62128917192777) (lf 16712016089)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 66526963769429) (lf 3277107)) (node (lf 10537361547) (lf 102816351084699) (lf 1941733) (lf 10940022812)) (node (lf 1384611) (lf 127007486189767) (lf 1974385) (lf 15369355310))) (node (node (node (lf 5033287691) (lf 16241279077) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 132505178546321) (lf 16980541628)) (node (lf 14161207443) (lf 279253966913945638) (lf 123709622395033) (lf 3309923)) (node (lf 846764701413228684) (lf 68723839311917) (lf 15503777959) (lf 11677319198)) (node (lf 88859811084653856798556166) (lf 15638143177) (lf 64329148424243) (lf 133053121708086))) (node (node (lf 918828892453707914) (lf 62126769446953) (lf 16309215443) (lf 8658067553)) (node (lf 30238650327047) (lf 35737953558553) (lf 6510338135) (lf 95667175669776)) (node (lf 53328528793629) (lf 4228341807) (lf 8855486620552901755048) (lf 11678277678)) (node (lf 3825606697) (lf 5436448843) (lf 66528306159669) (lf 13825065024)))) (node (node (node (node (lf 2617434119) (lf 117661569302606) (lf 2617434119) (lf 2617434119)) (lf 11745468587) (lf 936862535504150670) (lf 1761463)) (node (lf 1187857) (lf 92487031319405306755432466) (lf 119311441748167) (lf 3260709)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 1859683) (lf 10201071640)) (node (lf 123156108116120) (lf 1745097) (lf 16980484269) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 114912858316945) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 136903762043093) (lf 3178821)) (node (lf 837755303000948874) (lf 103366643761306) (lf 495453140528414790) (lf 10469507100)) (node (lf 1482921) (lf 118211393151111) (lf 132507057856721) (lf 136351119769646))) (node (node (node (lf 13624254603) (lf 16912449637) (lf 13624254603) (lf 13624254603)) (lf 96768768688270) (lf 8855378520966094717072) (lf 1056879)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 9150562459341049888920) (lf 3244397)) (node (lf 18144022421519) (lf 103916399599773) (lf 66527500754985) (lf 548894)) (node (lf 100616656707719) (lf 1663051) (lf 549502933931802674) (lf 12482797626))) (node (node (lf 43433863553039) (lf 97318524526737) (lf 1744981) (lf 8658034753)) (node (lf 100615582834835) (lf 66524816023605) (lf 6376054815) (lf 9664225296)) (node (lf 35736342749201) (lf 4228243487) (lf 15906463915) (lf 12483584058)) (node (lf 12416524455) (lf 15906513101) (lf 139104664576213) (lf 1876032))))) (node (node (node (node (node (lf 1138823) (lf 16912449600) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 61028331806791) (lf 9298276040563618513076)) (node (lf 43433863667727) (lf 132503030833297) (lf 16443416787) (lf 3187075)) (node (lf 118209782145159) (lf 136901614297269) (lf 53332287299617) (lf 15369109520)) (node (lf 35736342732817) (lf 4722659250934311747632) (lf 15839346858) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 131955220676686) (lf 13355786375) (lf 13355786375)) (lf 11745452171) (lf 53331750412365) (lf 576527280542384216)) (node (lf 97317584773263) (lf 133603213631667) (lf 14430036119) (lf 3162411)) (node (lf 17044376608779) (lf 4501284810151336230954) (lf 1876069) (lf 15369175064)) (node (lf 811043) (lf 125358554317000) (lf 7584211047) (lf 102266258800686))) (node (node (node (lf 110512261243017) (lf 133055940280416) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 123709085573265) (lf 68727731888189)) (node (lf 3422773267) (lf 12416622741) (lf 136903762043081) (lf 3342663)) (node (lf 103914654638235) (lf 35738222026797) (lf 128108608643271) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 1646665) (lf 132506990739632) (lf 113261912113206))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 35737416622121) (lf 63227757764691) (lf 1007679)) (node (lf 954862087519248530) (lf 12282388647) (lf 1654938) (lf 3162491)) (node (lf 3468267126628559306766) (lf 851282596235411612) (lf 136904835915977) (lf 1875998)) (node (lf 8486322024707362447522) (lf 1679563) (lf 134706483585203) (lf 15369453626)))) (node (node (node (node (lf 1335435) (lf 827459) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 4058707078566841499662) (lf 2040023)) (node (lf 113809185431687) (lf 1466419) (lf 16443416725) (lf 3293443)) (node (lf 48932092846089) (lf 136901614280857) (lf 4722803383716452892704) (lf 136349106503696)) (node (lf 53330676293657) (lf 4722659249834531618848) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 53331750412305) (lf 16712114409)) (node (lf 97317584773261) (lf 8929061900174174208146) (lf 66526963769431) (lf 3244337)) (node (lf 102814874558611) (lf 103916399648939) (lf 958565) (lf 136349643374616)) (node (lf 1859747) (lf 47834057990151) (lf 7449927727) (lf 117659421818926))) (node (node (node (lf 1138699) (lf 15436914790) (lf 1138699) (lf 1138699)) (lf 4058562945784431853582) (lf 132505178579089) (lf 139104664527037)) (node (lf 14161191059) (lf 16443154581) (lf 123709622493337) (lf 3318163)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 128108608413863) (lf 138548935098396)) (node (lf 56628540203047) (lf 15638012103) (lf 1990771) (lf 15369420854))) (node (node (node (lf 112710479126669) (lf 136355683172466) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 118211795902611) (lf 576527829895462974)) (node (lf 47832447000599) (lf 35737953558581) (lf 68725987057741) (lf 83572547584016)) (node (lf 18144022470681) (lf 4362592311) (lf 136904835670185) (lf 16643981342)) (node (lf 3288670247) (lf 13893197963) (lf 1099011914909499570) (lf 136351925076026)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 10994466657705893576714) (lf 114912858300559) (lf 1990839)) (node (lf 783705509597364358) (lf 63225878470707) (lf 423386749323591702) (lf 3178789)) (node (lf 6789122479188201341064) (lf 1116994424628641944) (lf 15101198496) (lf 95667712540696)) (node (lf 123705863938193) (lf 811075) (lf 16175177933) (lf 16107462768))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 12684992683) (lf 62128917192721) (lf 136905641238745)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 66526963769417) (lf 3309875)) (node (lf 12550643867) (lf 846779546229620890) (lf 2007269) (lf 95667980976156)) (node (lf 1417379) (lf 113812943986823) (lf 62129856913489) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 16242221170) (lf 2885902347) (lf 2885902347)) (lf 97318524477583) (lf 132506252353681) (lf 16980476092)) (node (lf 12013756563) (lf 279253966913945622) (lf 136904298930329) (lf 3342691)) (node (lf 846763051944411276) (lf 68723839311901) (lf 1044962122311188646) (lf 12214255646)) (node (lf 100617059377319) (lf 14564270217) (lf 67627683438675) (lf 136351656640566))) (node (node (lf 1171471) (lf 62126769446929) (lf 14430134419) (lf 8658067521)) (node (lf 47830836371463) (lf 66524816023607) (lf 6510338127) (lf 100065222246416)) (node (lf 18144022437905) (lf 4228341791) (lf 9150634525732254580904) (lf 12214255651)) (node (lf 7046832169) (lf 6241787981) (lf 112434676543674628493180980) (lf 14362001472)))) (node (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 102815948431499) (lf 114363102478478) (lf 1117025763931635894)) (node (lf 2951695242168969052172) (lf 102816619602099) (lf 14564384979) (lf 3309861)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 13060754226330580041762) (lf 10201096216)) (node (lf 123156108116112) (lf 1876169) (lf 15906480301) (lf 16644333688))) (node (node (node (lf 110511187370119) (lf 15033213024) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 123709085573321) (lf 8255332411)) (node (lf 7674638256168252833928) (lf 12685058227) (lf 119311441764505) (lf 3195205)) (node (lf 33537051025421) (lf 846779546229620890) (lf 495453140528414758) (lf 113260167282716)) (node (lf 1876137) (lf 127007486173319) (lf 132507057856689) (lf 138550143057966))) (node (node (node (lf 10403045515) (lf 16913309820) (lf 10403045515) (lf 10403045515)) (lf 96768768655502) (lf 8855446076609906966672) (lf 1056863)) (node (lf 86321931657363) (lf 12416639155) (lf 14161633435) (lf 3309935)) (node (lf 17044242358287) (lf 139100906021037) (lf 108807456308923179341512744) (lf 13825064990)) (node (lf 100617059360903) (lf 1486229663507824650) (lf 549502383035138098) (lf 113262180548666))) (node (node (lf 25840603750411) (lf 132503030849709) (lf 5973385299) (lf 8657969249)) (node (lf 118207768879251) (lf 66524816023593) (lf 6375989279) (lf 113259361976336)) (node (lf 53328528793617) (lf 35738222010417) (lf 15235375275) (lf 524323)) (node (lf 11342766217) (lf 14027432077) (lf 139104664576181) (lf 15435874368))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21d6381826d0f61 0x21de13682770f51 0x21dc37a826b0df5 0x21e62d4840c90ef) (w 0x10b42d484f70819 0x169c2d4882490f7 0xe441cb853c90fb 0x22061e883a690ff)) (q (w 0x220e21183cb083d 0x221643085ab0f6d 0x22142d385af0f71 0x221e134838c910b) (w 0x2122444c1cf0a85 0x107a445c8430ab6 0x223e048888d887a 0xe9a448c2770719))) (q (q (w 0x156c31348938992 0x225e180838c912b 0x22660c084f90a1d 0x19ba44dc37302d1) (w 0xbdc16a489d8b4e 0x72429f489f86de 0x228e1f684e09143 0x1084440c3f91101)) (q (w 0x229e0c8850e914b 0x10f621e8443074d 0x932454c22504c1 0x109428748ab839e) (w 0x22be135838c915b 0x22c63aa82250eb1 0x1d6a459c5590c4d 0x108a45ac7c306f6)))) (q (q (q (w 0x5f438148a5914a 0xaac00948b78302 0x111c21048b9835a 0x1ac637486b09177) (w 0x93245ec34b070d 0x156c2a048bf84d6 0x230e2ad862c9183 0x231612e80630b0d)) (q (w 0x231e11b82390ca5 0x604464c34b0711 0x16542e248cb8cea 0x233e22285c4919b) (w 0x145428b84851101 0x1602468c4e709ca 0xdcc1c548d38b2a 0x201c1b087da91ab))) (q (q (w 0x2366222851891af 0x4a46dc3610675 0xc2408b48dd8f16 0x23861b6838a91bf) (w 0x238e3b186830eb5 0x239638e86830e49 0x239e09881350025 0x239a474c6771095)) (q (w 0x4a475c1370efa 0x1e0400948ed8f46 0x23c63c7801291df 0x1b123bec77d0025) (w 0x23ce35083990d26 0x145a47ac3bb0835 0x135426783a70872 0xf8427348f78a2a))))) (q (q (q (q (w 0x224e25f889291f3 0x1fd447dc439074d 0x13f441e48fd8ffa 0x13f440e48ff8ee2) (w 0x13f43fb49018ebe 0x13ec3b049038eb6 0x1942480c90109fe 0x2204482c5350a6e)) (q (w 0x1d6a483c51709c2 0x42a484c36d06ee 0x1de4009490b81a2 0x1f2417b883a8ef3) (w 0x12bc3eb490d8fee 0x942487c7cb0f92 0xbdc42449118b56 0x1932489c7cb0ff2))) (q (q (w 0x1a3435a49158c76 0x71a346c69d053a 0xe6234ec8330f16 0x1e8c0e346b58d7a) (w 0x16a43af478b90be 0x1a4c35047a38ed6 0xfbc27346938366 0x245e1b787568d43)) (q (w 0x1d8a48cc0d509c9 0x96a48dc4fd09ea 0x8942c3491d844a 0x24862918582923f) (w 0x248e33b86711009 0x24963ad867d0edd 0x249e33c86811009 0x24a63fc867b1009)))) (q (q (q (w 0x24a4341867d1091 0x24ae0b4876a9253 0x1eba496c1690ea9 0x20ca497c75509fa) (w 0x1e9a498c76709fa 0x1d62499c75506ee 0xdd6499837d06ea 0x24d63d684ff0ea9)) (q (w 0x1d7a49bc1e104c1 0x1d3a49cc7690b5a 0x19ba49dc34b0692 0xd243a3493d8c76) (w 0xd243f6493f8fd2 0xd5c3df49418e96 0x16c43fa49438e6e 0xdc43aa49458f52))) (q (q (w 0xdf43d449478eb6 0x20aa4a3c94706e6 0x20ea4a4c76f09fe 0x4a4a5c76f09fa) (w 0x16b441a47758eea 0x1e1c009494d903a 0x20bc27c87608f0f 0x13e43b4491b9236)) (q (w 0x13e4420494f9086 0x13e43a949518ece 0x88c12e478f8f1e 0x25561be825092a7) (w 0x15da0f4c1a903d1 0x255e2e485c707a6 0x1fa43b481290e8d 0x256e14f833892b3)))))) (q (q (q (q (q (w 0x25761e883d50b95 0x1ef24afc0670b0d 0x161a4b0c7af095e 0x16924b1c2370482) (w 0x118a4b2c53507fa 0x18aa4b3c39d0742 0x3bc16c49698be6 0x25b61df842092d7)) (q (w 0xc524b7c3570711 0x221a18ac317037a 0xca218bc66d0cbe 0x18405a4971852e) (w 0x704189405b80b6 0x7f40f349738376 0x25de44984a892eb 0x23c3aa83170de5))) (q (q (w 0x6443794979812a 0x13dc3af808f12f2 0x12e4315497989f2 0x25f623683a692f7) (w 0x108a4bfc2970bb5 0x8241ed4981877a 0x186430a88629307 0x261e3098838930b)) (q (w 0xcea4c2c985106a 0x94a4c4c2bd058a 0x1ba4342498b841e 0x6cc0028697131b) (w 0x26462ac8628931f 0x1dba4c9c4170b95 0x13e43ad49958be6 0x219430c883a932f)))) (q (q (q (w 0x183430788349333 0x1dc24ccc9991337 0xd5c1c54995932a 0x182c3078838933b) (w 0x268630a883a933f 0x20e24d1c99f10de 0x1f524d2c7c90c2e 0x26964d2861d0c2a)) (q (w 0x1a1634386850009 0x25ea343c3cb0789 0x17cc326497b85f6 0x26a614b8326934f) (w 0x107a4d5c2fb05b1 0xcaa343c4230d0e 0x25aa4d6c25d041e 0x5b41c4496b85ea))) (q (q (w 0x26c64868388935f 0x23224d9c2630715 0xe224dac66d0cbe 0x98c1c649b78686) (w 0xbd417b872e9373 0x79e0d481e69377 0x26f63d282f70f51 0x8aa4dfc2fb0c55)) (q (w 0x18409b88e7012a 0x270622083a691cf 0x270e01480d10025 0x19b433282970659) (w 0x271e0e78252938b 0x19a403b89c51162 0x253c30e87570cda 0x139c091820f0eda))))) (q (q (q (q (w 0x18543c785250b16 0x13dc3af83ed0c32 0x253e48d895109f2 0x108c4e2c4a309c1) (w 0x1d7c1f6894f1393 0x253e27c84f71236 0x20aa4e5c34d0c99 0x14924e6c81d0c1e)) (q (w 0x162a4e7c1af0a62 0x1fe24e8c06500ce 0xfb421149d38712 0x207c1f689c493ab) (w 0x246c4a7876309fe 0x276623684e093af 0xff44b28441074e 0x160411c89d70836))) (q (q (w 0x273c40f83ed0b16 0x1d8c30c861509fe 0x253e4a788411236 0x116a4ebc3ed09cd) (w 0x276e2e385c907a6 0x277640f84ff0ec5 0x277e03080630b15 0xe324f0c1cf04a1)) (q (w 0x16542c149e385ee 0x279e2f885da93cb 0x277427b84f90ebd 0x97a4f4c3ed13bb) (w 0x89412e49eb8066 0x27be14b82d493db 0x19424f8c3430ca9 0xbdc3ad49f38b2a)))) (q (q (q (w 0x244c27c876f13eb 0x27de168891b0c1e 0x18743e584f90ead 0x177a4fbc9f71236) (w 0x182c29249f9852e 0x186c29249fb8c1a 0x6bc29249fd8c2e 0x107c1d9846293ff)) (q (w 0x21d41274a018846 0x21d633686690f62 0x280e09c847709d1 0x28163368669138d) (w 0x27a448d89c913b9 0x13e44bc875a940f 0x25e443a884492f3 0x1dc4fb808f012a))) (q (q (w 0x281c2c5820f13ba 0x25444ff85810b2a 0x27a448d86190c2a 0x1e3c0094875929e) (w 0x1e3c23b84e08f1f 0x27fc2c5806110ea 0x246c4a886190c2a 0x18223c7c9e9140e)) (q (w 0x3ac16b48758916 0x224c07f84a89237 0x254614b82d6929f 0x19424bcc13909c9) (w 0x9724eec657059a 0x9724f4c2370476 0x11c427049f783f6 0x281e243847a93ff))))))) (q (q (q (q (q (q (w 0x1712504c4410841 0xd0c1c54a0b8ac6 0x1b2e37486ca941b 0x13a2507c4450a21) (w 0x15643164a1187da 0x19b432f88909427 0x1ee4134870a9123 0x201250ac24704d6)) (q (w 0xf841d34a1785f6 0x286e25d84c11433 0x1fd450ec4ff0eb5 0x265e4cb87f8943f) (w 0x108a510c47509d1 0x10fc47e4a238776 0xd3439e48fd8fea 0x289e2ad8628944b))) (q (q (w 0x1442514c1c10519 0x23f2515c4a1082a 0x28ac25484210976 0x1e3c3ad84ff0fea) (w 0x272e2f989ca9457 0x1fd4210846d11f9 0x287451584a30f1e 0x172410385768947)) (q (w 0x128c48145778b8a 0x122c1eb83a68947 0x12ec26083a687af 0x28b611d83669457) (w 0x1762517c4d3074d 0x28ac2544a318be6 0x144451589029467 0x128c20b87fd07c2)))) (q (q (q (w 0x6ec18c44a3932e 0x28de2c68648946b 0x23f2251c4a3143d 0x11b424f8511143a) (w 0x265c48184a309c2 0x94403c875a8947 0x111437d880104da 0x1e3c3368669088e)) (q (w 0x1f0c30c87ff039e 0xfb420d426d8c3a 0x28743fa826d132f 0x270a136c4a3094e) (w 0xfb421184e90126 0x1ea43ad84ff0fea 0x1e0425384a504da 0x23ea136c9030946))) (q (q (w 0x111420d44a3887e 0x144c686bc894f 0x6d400946bd8732 0x1e0622883a6836b) (w 0xd0247dc3d3074d 0x23cc0d94903854e 0x145c1e8851491e7 0x270e2458650931b)) (q (w 0x28763d684fb0f5d 0x201a50fc5fb0ca1 0x143a51cc6750d06 0xf9c2734a3b886e) (w 0x28fe1a488e0947b 0x2906333865b0711 0x1e94521c0790ded 0x174c34681b2948b))))) (q (q (q (q (w 0x19940b2468d856a 0x13f40768164948f 0x185430c85249493 0x25be33b896e8a4b) (w 0x179e16185e70c11 0x1172525c67d0711 0xe742888515032e 0x1a043374a4d8742)) (q (w 0x16a4216840e949f 0x135426783a694a3 0x28be2668a2e94a7 0xce23c0c44b0f01) (w 0x59a52ac2c3059a 0x4a40b24a5780f6 0x12e4316437786ee 0x27dc1304a598ab6))) (q (q (w 0x19c02f841e93ef 0x2976442866e94b7 0xf8c52fc59b0b01 0x298e1f9858a94c3) (w 0x103a532c0ef0931 0x5a2533c07b085e 0x1ec44d4a6980f6 0x29b607c849894d7)) (q (w 0x29be1bd80f902c9 0x143a538c42b0a1d 0xdd43374a73885e 0x29de0fd81e894eb) (w 0x142a53cc1750e6d 0x16b43374a7b89e6 0x29fe1b0873694fb 0x19ba362c6c50731)))) (q (q (q (w 0x29e40b24a818c7a 0x1d5253cc123026e 0xdec3d24a8394da 0x225644a87b8950b) (w 0x246a543c55b0a79 0x16b4543491b86f6 0x1ec07c892c9513 0x66437a8755128e)) (q (w 0x2a2e3d6851502da 0x1c5a44ac8950f6d 0x12cc3d88a8d9516 0x106a547c4ab12c2) (w 0x26fa548c41f005a 0x111454849bf8966 0x12ac2598a8c9527 0x2a0e54187a4951b))) (q (q (w 0x2a0a54ac7af12c2 0xeb454a87b1151a 0x13841f687ad143a 0x182c3d287af0f7a) (w 0x184c3db86170c2a 0x106c54883c49507 0x2a562618510951b 0x2a5e38b80ed0931)) (q (w 0xc9a54cc3fb09c1 0xeb424a4a9b8696 0x2a7e0ba850c953b 0x66438b4aa189e6) (w 0x2a9623883a69547 0x142a553c1810f51 0x1b041cc4aa992c2 0x28745478a9c8d83)))))) (q (q (q (q (q (w 0xfec1fe8a8d0f5a 0x2a943de87af0f6e 0x184c54184650f6a 0x182c30a86170f4a) (w 0x2a3e0b28754943b 0x2a32555c0eb02c9 0xf9c2704aad87c6 0x2ac603d8754955f)) (q (w 0xe22361c6c30731 0x189a559c3010306 0x1ea255ac55b0cf2 0xeb443d4ab78716) (w 0x2a1654287549573 0x29b255dc5fd0ca1 0x1d5255ec755075a 0x15842e24abf954e))) (q (q (w 0x2b0e17a838c9583 0x1bd2562ca570ea9 0x6b41574ac780f6 0x7960d481e4855f) (w 0xab2304c5370c11 0x6ac11542ad835a 0x7ae0d481ea8457 0x15ca303c5370c0d)) (q (w 0x14cc2b845738a66 0x15d629985748ae3 0x16922bcc5330af1 0x6a44ba45a58a6a) (w 0xf5e29b83d692eb 0x27ea43ac53710e9 0x6bc4fe49fb835e 0x179e29b85e693fb)))) (q (q (q (w 0x85a292c1af0a49 0x14ac2af42178346 0x17de29785f68abf 0xec244cc6831131) (w 0xe4c1ef43b18722 0x8660d1821887bf 0xa722fcc52f0bf1 0x69414d429d834a)) (q (w 0x74e0d081d28537 0x11aa2c9c52d0b25 0x6840ea446b872a 0x147e0d3851e83ab) (w 0x25ea290c1a70a41 0xdb445e497b8cf6 0x28ee33f8a3a917b 0x1a32473c1ab11cd))) (q (q (w 0xdcc465468d8a5e 0x2b261bd82d69197 0x143a565c4f50931 0x13fc52b4acd89ee) (w 0x2b4627c8164959f 0x2962569c6771279 0x12c45324a598cf6 0x29e627c8a7895ab)) (q (w 0x24b256bc9351259 0x1a3c002492d925e 0x1a4634880048d1f 0x12344c6890009) (w 0x1a5c0d940058d16 0x1a5e34c81b28d17 0x6ca34cc69b0365 0x1afc1cc41b38d3e))))) (q (q (q (q (w 0x16ce36f85b28733 0x190234dc6ed0c81 0x1ba436846418dce 0x1a5637486948d3f) (w 0x1902353c6e90d4d 0x1bac35946418dd2 0x1a2637586888d67 0xe6234bc6eb0d2d)) (q (w 0x1b9436943998dd6 0x1637280048d7f 0x1b0234cc6e50d31 0x1b3c34746c18dca) (w 0x1b0e36786c28d1f 0x4a348c6bb0d21 0x6e400941a98352 0x6be0d780128373))) (q (q (w 0x4a0d5c1ab0025 0x6dc00941ad835a 0x1aee3a98012836f 0x4a367c7930025) (w 0x1e5c00946d18f36 0x1b7e39a80128da7 0x71a009c79f0025 0x3c0e3400b8016)) (q (w 0x4600881c6801f 0x14820e3c3970a3d 0x14a40e3451f872e 0x147e294851e838f) (w 0x22f2290c4870bcd 0x13f453745e78cee 0x1b9e27b8a508dcb 0x257a346c1a50d19)))) (q (q (q (w 0x5fc56746e980ca 0x1bb627e8a6c8dd7 0x2a9239ac4fb1539 0x16023a9ca830f6a) (w 0x1d4c2f4879387ce 0x6b23a9ca83143a 0x1efa3cbc00f0016 0x23823cdc38913e2)) (q (w 0x1a3c35b479f8696 0x22f607c84968d6f 0x19f43d4495f8eaa 0x28762d0857693e3) (w 0x1d52528c0f91591 0xea42064a6d82ce 0x2a0e180838894df 0xe2a552c3550d25))) (q (q (w 0x1af256cc8771286 0x103a1d5c3af0756 0x2b1e2128457158e 0x2b6e38b8877112d) (w 0x113456ec1970a2d 0x2b864dc85c895bf 0x1dd2571c6910d99 0x2b9600780110016)) (q (w 0x2922573c3010c55 0x3e40b44ae982f2 0xd2c09b87a695d7 0x2bb64b783890e6e) (w 0x2bb4577c1790ea9 0x11942724aed8602 0x292424b8af18246 0x3b424b4af381da)))))))) (q (q (q (q (q (q (q (w 0x1c5c3aa8af58966 0x121c32a4af7832a 0x2bee55587a495f3 0x2b6e0ca8adb0f51) (w 0x16042c582390b49 0x2bfe2d4866e95fb 0x25a2580c02b0351 0xc0446149698602)) (q (w 0xc044b4879a9607 0x2c162f98ab48f37 0x26720b1c07b02c5 0x283432a499d82da) (w 0x121c4cec99d0f7e 0x21dc22e87371146 0x1c5c0cc81950f52 0x1ee43da83a70966))) (q (q (w 0x187457d4b0782da 0x11740cc87550e2e 0x2bee28a816d0a22 0x105451980e9151d) (w 0x1384272812315f6 0x14443da83a708da 0x1c5a547c51502da 0x11740cc875515e6)) (q (w 0x2a3c3d78b0702da 0x267257dc5150a22 0x111c0b687a910ee 0x228c2328af70e6e) (w 0x2bec45184870f72 0x14542888a8f0f5e 0x1dd24cec7b5074e 0x2a3e26f8a5b1522)))) (q (q (q (w 0x26764a3899d0f79 0x2b16091816d1589 0x115c37a816d14ad 0x1eb427281230eaa) (w 0x2bde2888515141e 0x1e6e38b84b30f35 0x1edc30d89bd12dd 0x1ea40b68ac70b5a)) (q (w 0x1eb43aa81950e6e 0x26f44f987be937b 0x2b1427383dd0f36 0xe9c57b84870f52) (w 0x1eb43a987bb0f6a 0x1bd428a816d141e 0x1d523cdc51108ae 0xf743db85ad158e))) (q (q (w 0x1ebc23684e10c32 0x283c28887ad0f36 0x1ef43da83a7133a 0x18fc337479b928e) (w 0xe224dec7a7133b 0x1efc32a834315de 0x13943d4830115da 0x2b1e0bb8a48958b)) (q (w 0x133c2458ac50e2d 0xe9c4a3879b090a 0x1dd23cdc7bd0f6a 0x24bc519894f0206) (w 0xc04448494f8f6a 0x1bd43d4894f0e2e 0x283c22384150f72 0x13842728067126a))))) (q (q (q (q (w 0x253e288851502da 0x253e4a7846d125d 0x1e6c4a784bb125d 0x1e6e3de87b5074e) (w 0x163e2c8858f11e5 0x2a122c8caff0f71 0x5a2479c79b0c22 0x183452e494f81da)) (q (w 0x2a1609184e69467 0x18043284ac587ba 0x11941ee84e095db 0x1c5c077849b081a) (w 0x1eb42d683ad1516 0x1edc2668511084a 0x1ebc30887a50c1a 0xfb457e4a8b8c1e))) (q (q (w 0x2bde09186e495df 0x162c4e883330455 0x194412083ed09ce 0x24f43df86010caa) (w 0x27ec5458a0f110a 0x1d4c3dd88f30c1a 0x1ed41d3879b099a 0x24f62cc85c691e7)) (q (w 0x1e6c479860f125d 0x24be0b68ada91e7 0x1822545c2cd0cad 0x65c4974adb859a) (w 0x194456d8656925f 0x2b963da8ae495b7 0x2b920fcc1f90abd 0x2b6a57dc289050e)))) (q (q (q (w 0x8cc2c94afd9386 0x1b0436e8649122a 0x17241e985c68467 0x1b0613188e08b27) (w 0x189c31682b90bed 0x171c57d845a8573 0x2b6c1ce83a10b8a 0x17c416686270ab2)) (q (w 0xb363de86570ca2 0x103402a80190d21 0x31423540558822 0x1ea22fbc4950932) (w 0x15436646dd8312 0x125424c80c508d6 0x1efc2ca82cc80ab 0x25842808405059b))) (q (q (w 0x189c0fc862a8d9b 0x1ecc0fcc3990db2 0x17cc27785b50f56 0x258455f850e8733) (w 0x1eec4b083990856 0x1edc30986cd0f7a 0x184c56d439994fa 0x11f427587bf0b2a)) (q (w 0x164453e87b70732 0x1b362f981f88733 0x1eda36cc5970f25 0xe643c9c5ad0c32) (w 0x1e4c33743998cde 0x1b3423384948f27 0x16b4203842b084e 0x1eac3d982cd0a12)))))) (q (q (q (q (q (w 0x1ee428087bd080a 0x2bfc3d7866f0b9e 0x184c3db42cd8732 0xb343dd85ad080f) (w 0xe22166c7930cde 0x2afc28644678302 0x1ecc11984270d9b 0x16d425a84b70f56)) (q (w 0xe6430a87bb0be6 0x8ce3de82cd12c2 0x195c19982370455 0x11b456d439989ca) (w 0x16042c183f30732 0x25842ca8619139e 0x185411987bf059a 0x8ce2c882cd12c2))) (q (q (w 0x1cdc3aa81750a1d 0x1e4e2728137059b 0x4ec57dc3f309cd 0x2b943028ada960f) (w 0x1ea2584c565050e 0x2c242e44b0b9132 0x1bd42ca89f3119a 0x1094216842f0f72)) (q (w 0x2c2458587549613 0x1eec31d87bf12c2 0xe7456d4b098466 0x10b43dc85950aee) (w 0xe62585c7b5084a 0x27cc2c18adb090e 0x119454e43998b2a 0x1ebc3db89610f26)))) (q (q (q (w 0x18fc3d38b091616 0x8cc3dd863b0f7e 0x2a76216850e8f27 0x1e4a4afc95f0f49) (w 0x4dc19d4b098c26 0x185c55e87a49617 0x1ebc4b08b090f6e 0x14941cc47938f26)) (q (w 0xd8416643998f6a 0x10b444a85f10caa 0xe6430c87bd0f72 0x1efc31f87a7160e) (w 0x8cc3c987bb0c76 0x40c53784a8859b 0x138409c83dd0eea 0xe643dc842d09ca))) (q (q (w 0xab244ac7bf160e 0xd0419e8a6f857e 0x2c26273857d157b 0x59c04084f10d79) (w 0x1cdc0788a9f0a0a 0x2c24091813714f2 0x1ecc30e87a50eaa 0x5421687730f56)) (q (w 0x18fc3d38b070eea 0x11dc2368adb0f76 0x12d425c8717112a 0x1ee416684ab096e) (w 0x1efc3d38b070732 0x1ef43dd863b0c7e 0x18543c982330cc6 0xf5446642338f26))))) (q (q (q (q (w 0xf542e242cd87a2 0x1b0c37082b88733 0x1416099833c8573 0x36423d46e18452) (w 0xf9c557877389ce 0x25a43d447938742 0x144425584d50e2e 0x1ec43de87b50f02)) (q (w 0x145a3d9c39d0466 0x135454b48958f02 0x1e4c47949698956 0x1eea53cc2330f62) (w 0x1ece3df8a790f66 0x1edc3d283ad14c9 0x135438b86130c2e 0x11442888a658956))) (q (q (w 0x1ec43d987af0ea6 0x2b643d447b38466 0x1cdc4a18ab294f3 0x1ea40c38a789287) (w 0x2a8a53cc6f50e6e 0x24bc3d48a791286 0x250e3d98590925f 0x1bd453ccab10821)) (q (w 0x1ec428c842508a6 0x1edc1d68a650466 0x1d4c33187af0c26 0x1efc4a1863b0f76) (w 0x1ef24a1c2330f62 0x1ee411987b1125e 0x14523d9c9430f66 0x1c2497c8950976)))) (q (q (q (w 0x1ba40a280af046a 0x139c20185870b92 0x1c622583e70b2e 0x1e6c51584510a21) (w 0x16443da892f00e2 0x18ec11987b10f66 0x23ca038c7bf0f76 0x2be28884510896)) (q (w 0x1c63d9861500e1 0x23cc1fe83a115b5 0x1ec4038898d0a2e 0x166c56d41458466) (w 0x23cc1d080710807 0x295a2c8c2330f62 0xb0c19d87550246 0xe2c1a186550c12))) (q (q (w 0x1c40b687a910ee 0x18fc3d386e98dea 0x14443dc845315fe 0x1ec40a287bb015e) (w 0x1e6e2c8839d0466 0x1c5c0b68af30ea9 0x8cc3d8859109aa 0x1ebc0a2879b0956)) (q (w 0x1eec37489bc8f37 0x1ee41ce81450b52 0x13042888453015e 0x8cc3d885910f36) (w 0x16461d68968828b 0x47c09080cb01cd 0x1c416680ae8197 0x8cc3d881450ea6))))))) (q (q (q (q (q (q (w 0x1edc1d68a7880e3 0x1c43dc85a90c26 0x1d4c22986f5084a 0x144411987b1028a) (w 0x1eba038c2330f62 0x1c60a280710c2a 0x13043d785910ea9 0x1ec40a2875300e2)) (q (w 0x1c60a284070466 0x1c453e860d0f6d 0x1a643548216815f 0x8ce216850c828b) (w 0xe9c2c98263156d 0x1604300834307ce 0x1ed42ca89f30cae 0x1b7453f822a880f))) (q (q (w 0x16042c183f3046e 0x23322c8c5950cae 0x121c4f946a98ad2 0x1ba62cb85808dbb) (w 0x12f626384bd074d 0x162c2cf80650455 0x12ac44c44c78b02 0x134626883a68b3f)) (q (w 0x165c2e2479b89b2 0x1dce3b984e08f67 0x250e2ce89630cad 0x1392203c591080d) (w 0x183403845918262 0x25a61f38a5e92c7 0x26f62ce835f0cad 0x180c52bc35b0ca9)))) (q (q (q (w 0x101e203807094cb 0xc2c38b8ad50f49 0xf743b9430b8622 0x2e253ecab914f3) (w 0x195422c836100ea 0x29fe317856f040e 0x29fc31c860114f9 0x12c437a87170086)) (q (w 0x2b5c565807700f6 0x2c1c4b487a501f2 0x1ee418584050c22 0x1edc1d689cf080e) (w 0x299457287af12c6 0x2a9c03887b1137a 0xc2e3df87a70f62 0x166c32b83330b11))) (q (q (w 0xab2203c3e7147a 0x162619c833d01ae 0x18fc038860f0615 0x2bc3aa87bb0c76) (w 0x29f60768aca8617 0x1c5c26c840709a1 0x1edc4e783ad14fa 0x1c43da87af12c6)) (q (w 0xc2c038860f0956 0x18ec31f87bf0f4e 0x1eec3d88755015e 0x10341ce8a788617) (w 0x1ebc3c983ad11e6 0x1094331860d0f6e 0xc2c03880af0a22 0x1e4a057c0710c1e))))) (q (q (q (q (w 0xc2c0578a2f0986 0x195a057c0710f6a 0x1432185c59d06ca 0x13463d484078322) (w 0x23ca26cc043023d 0x23323dbc39d0742 0x1e043d949638f02 0x29e612086548f67)) (q (w 0x194a53fc06d0169 0x168450f4a978b46 0x2ba54fc471074e 0x1dca038c0710c16) (w 0x1dca057caef0742 0x2a32551c8a3090a 0x228a553c41b079a 0x2ace1d38ab1890a))) (q (q (w 0x1dca536c07714d9 0x8e41154ab787c2 0x9e434b86ac95af 0x23c045877484f3) (w 0x2b6624388a28d5b 0xe9a579c3a1156d 0xfb40574aed95da 0xc4013811c815f)) (q (w 0x48c5364aff878a 0x2a341ce877294db 0xccc32a4b0987da 0xe9c2738601161b) (w 0x110c20386f4961f 0x18fc3d387a9161e 0x183c3dd80af1466 0x16041fe84250b16)))) (q (q (q (w 0x27ec03887ad07da 0x134437a44078f6a 0x2c2421284070892 0x183c30680710f5a) (w 0x100c1d344078f62 0x162c030841e8807 0x270c26d44d187e2 0x19623d3c595059a)) (q (w 0xf8c37445218a42 0xfb453684e68cb3 0x8ac50187748dd3 0x162c11c84d11522) (w 0x2a3a268c3ed0b02 0xfb445184e701b2 0x38607080dc9467 0x142a48ac5f31229))) (q (q (w 0x9d43494a8f957e 0x10943664b0984e2 0x149403887ad09a2 0xfb42c044d18f6a) (w 0x134626887b08d9b 0x101c2688961151d 0xf3c20d44078f62 0x2a3e1f8841e89a3)) (q (w 0x10841db86ad0eea 0x13a2221c6ad0886 0x2232587c4790272 0x1ab41d3888d87c6) (w 0x1712221c7b50886 0xf8c20d4b1187f6 0x270621d89c09627 0xe9a556c39b1559)))))) (q (q (q (q (q (w 0x16541668b159386 0x2c661ea84da962f 0x101c30a860b1551 0x101e3d88abf0f62) (w 0x28ca554c33109c9 0x1c43d687b1115a 0x273c2638aee9637 0xfb427381370c32)) (q (w 0x101c3df84f30e6e 0x131e03887ad0f62 0x1ab458ec3bf0845 0x36409a89670eea) (w 0x2bc2738773139e 0x131c51988a307da 0x13cc39b80710f5a 0x131e3df87b1080e))) (q (q (w 0x16042c585990455 0x2c6c4b0860d139e 0xe9c09b813508da 0xfb421d844109ce) (w 0x1cdc3da8a331146 0x1eb43d8840709e6 0x17cc313440780e2 0x1efc20384c68e6f)) (q (w 0x1642263c615080f 0x182c4b0459188f2 0x101c26387759636 0x168456d44078f62) (w 0x1b943aa44c78742 0x18643d7861b0f4a 0x259e23284e50246 0x257a0f2c1fb03c9)))) (q (q (q (w 0x259c30c87af0c36 0x257c306896092bf 0x28024afc7b10c32 0x2b6450384430dd2) (w 0x165411583330caa 0x162c2c089d101b2 0xfb44b4894309ce 0x101c03887ad1146)) (q (w 0xe9a203c95f139e 0x1854203444387fa 0x2afc3d884070eea 0x3b449644078f62) (w 0x127453684e28dd3 0x145c20d841f02da 0x1edc2518a2b07c2 0x1ed403887ad080e))) (q (q (w 0x24b61e689968eeb 0x173c3c948f391e6 0x1edc25188f31287 0x1ed403887ad080e) (w 0x1edc25185110eea 0x1ed403887ad080e 0x1edc251892c8eeb 0x1d4c3da80710f5a)) (q (w 0x144420387750f76 0x1eb43da87b70946 0x1942038c40700e2 0x1a0c3d444078c62) (w 0x1ba23dbc0710eeb 0x1ea2374c75500f6 0x1ba43d747558cee 0x8ec57282890dea))))) (q (q (q (q (w 0x1ea434087b90b9a 0x195c32886030c6e 0x1d4c3b9871707f6 0x28bc26184d7099a) (w 0x145c0b687b509a6 0x1c43d687550f7e 0x2bf22e6c7b70f62 0x1ef2374c7530b2a)) (q (w 0x1c42e686f593e2 0x13341fc87728b9b 0x1ee238bca2f0986 0x1c5c3de86e90cf2) (w 0x1efc2e683d10ea6 0x1ed43db87b10eaa 0x1d4c55b45cd80e2 0x134c51784c3099a))) (q (q (w 0x1c43da87750f62 0x173603886f50b9a 0x1ba603887550f7d 0x1c43ba85110f61) (w 0x1dd43d845cd8b9a 0x1a043d4471780e2 0x27ca3a9c0710f72 0x1d4c3c087558c02)) (q (w 0x17343da86e90e2e 0x1712038c0710dea 0x17362d086510c6e 0x14fa31bc4f30c99) (w 0x88c19e46e98a3a 0x1c5e107824e8deb 0x1d4e1f6847909d1 0xd023bac3010fad)))) (q (q (q (w 0x9dc1c547b1844a 0x1ede4d9825c8f6b 0x1a423dcc26b0715 0xe223dfc12b025a) (w 0x1a2a479c2fd06a2 0x6ca4afc26504ce 0x223a4b0c26504ce 0xafc1a0488f87c6)) (q (w 0x1de24f8c33d12cf 0x28063e78011001e 0x1bdc0c886691159 0x9743e587c3050a) (w 0x108453987c6915b 0x1bdc3e18191115a 0x1f2c12e8669050a 0x17142f98a36915b))) (q (q (w 0x19743e78a2f0fae 0x184c3ea839b0cc6 0x23343ec85ad0fa2 0xf541e885a90fa6) (w 0x142421786f69467 0x1974255895d050a 0x1f2c2d887a50cd2 0x14262d487d31466)) (q (w 0x29ca519c1370679 0xa143e186f7031e 0x134c38c87cb12ba 0x197425587cf0f36) (w 0x16a43e9839b0cd2 0x7e251bc5b10f4a 0x19740fcc4ef09d6 0x1c62536c5a90b5a))))))))) (q (q (q (q (q (q (q (q (w 0x29b43e584d515ce 0x12ac3e687c50f86 0x17cc28483c70cba 0x23343ec8a370fae) (w 0x1f541e885a90fa6 0xf542d687d10c26 0xac12b81e48a13 0x28de4cb87c683cb)) (q (w 0x14261e683d10a12 0x1cda500c00b1401 0x1f1a39bc65d0956 0x156439b4a6d8b5a) (w 0x29ce2638b168e6f 0x4c428b8a530335 0x7940f18779115a 0xfcc2bd857d0aae))) (q (q (w 0xe9c24284e109ca 0x172c2e282850b2e 0x16c43e887a50e6e 0x1f5432e84ab0b5a) (w 0x14243108a730fb2 0x1f4430687d70f9e 0x7964cb87c70b5a 0x184c3e885ad146d)) (q (w 0xd8432b41e583ca 0x16a458987c68e6f 0x1f4c2d487c71566 0x7963e7850903ca) (w 0x1dca456c08d04bd 0x184c51bc4e1093e 0xfe41d085ad0fa2 0x12142704ab783ca)))) (q (q (q (w 0x1f3c2848ab7074e 0x4c45508738957f 0x155c0f187790eae 0x19a432e85c70af6) (w 0x17cc459828507e6 0x139432e860d0fae 0x16a43e985ad0fa2 0x1f2c22d85b10f4a)) (q (w 0x121420284250956 0x1f4430987d5157e 0x1f4c4f987d90b5a 0x2adc1d3848b0b52) (w 0x15ee3e781e50a12 0x1bdc0918ac70ead 0x115c27287c90e32 0x19ac2bd8a2b14a6))) (q (q (w 0x12142d487d303ca 0x1f3c2848ab7074e 0x22ce142825c8af7 0x1e7a550c2250679) (w 0x273c2c54ab784d2 0x2b962e0825c957f 0x1f4c04a85ab0f49 0x17c06c843b0ef2)) (q (w 0x228c27388a5074e 0x7942848ab107da 0x7962bd87c70f9e 0x9822bdc27f04b9) (w 0x1952589c9f703d6 0x27ec2bb4b1b857e 0x1f4c32c843b0b2e 0x2c7e3e787d10b4e))))) (q (q (q (q (w 0x10ec2cb85470b89 0x15442c045478cb2 0xeec2918af29643 0x2c8c30980ae9647) (w 0xeec1f18b210b36 0x7942848b1f0a8e 0x2c7e01982608a8f 0x14243e785471565)) (q (w 0x151e1f68aa28a13 0x1382559c2c5022d 0x28ba590c4e701b2 0x97a591c4cd0f66) (w 0x18343e84b25850a 0x2c9e28487c70b5a 0x1f0c37b842f114d 0x197425585cb050a))) (q (q (w 0x1e942d487d30cd2 0x19a628487c70b62 0x19a43e184250b3d 0x1f440f2854b0eae) (w 0x167e28487c70b5a 0x1f0c3ab817d0f3d 0x115c13187c10dee 0x17142e387d9044a)) (q (w 0x15442a58afd0b06 0x1f2c593865d0c26 0x1f4c2d887a50b3e 0x1f1c2d687d10b52) (w 0x1f0a0f2c1e50a12 0x1c643ea85f315ce 0x165452987d90c26 0x167c3e581e50b2e)))) (q (q (q (w 0x1f443e98b270fae 0x14243e385ad0b52 0x79625587cf0cba 0x2802284c48509c9) (w 0x111c28b454b8f9e 0x19a60c087568b3f 0x7aa3d2c1750ead 0x8040f548a78aaa)) (q (w 0x2b9e0ed825a9403 0x2c9e19e80d70671 0x1ca594c23b0b91 0x2cae0a88153047e) (w 0x1822596c6130fa9 0x10822f0c5e1090e 0xab2597c3bd011e 0x9fc4ab4b318586))) (q (q (w 0xbd41c44b338376 0xdaa59ac66d0cbe 0x2ce611d8b37857e 0xb5a59ac3491669) (w 0x34c0d64b3b85ea 0x2cfe117898e967b 0x2cea5a0c2231579 0x72416d4b3b8cda)) (q (w 0x6ac0d482609687 0xeec0348b12968b 0x2cd25a3c421083e 0x61c51f4b358306) (w 0x162c56b85809693 0x2d2e486838c95af 0x263a5a6c3ed0b15 0x1a2a0e6c1d1039a)))))) (q (q (q (q (q (w 0x14a44c741d18d4e 0x73c2a04529872e 0x263e131879e8d4f 0x16925a7c38904d9) (w 0x81408e4b518482 0x2d56135824e96a7 0x28225abc1cf1085 0x11c42724a09876e)) (q (w 0x2be42724b59874e 0x26ae07789aa95f3 0xaba1e2c3cf0789 0x15a42e24b5b857e) (w 0x160c1fd858a96bb 0x1be4567875896bf 0x19cc5404b618fbe 0x1f404386f29503))) (q (q (w 0x1d7c03c86fe96c7 0x19fc54e4b6596c6 0x2da6043816896cf 0x25525abcb570f95) (w 0x5fc37d4b6b84d6 0x1cfa0bfc7f90eb6 0x2db63ef875f0252 0x1fac3b581290e91)) (q (w 0x2dc62cc858296df 0x1fd25b9c68110d9 0x2d4419e4b7584d6 0x2a6a5a8cb5f0b06) (w 0x21c3ad4a9b8c7a 0x2c3684b778fea 0x425bcc857001e 0x2c3be4b7b8ece)))) (q (q (q (w 0x1aea5bec7e7001e 0x2dec3b3800f0016 0x6ac0d4825a96f7 0x1aea5bfc00f0016) (w 0x96c015805f0272 0x2e0610d833d04ba 0x97412d805f1601 0x2df60088b7c9603)) (q (w 0x2dfa5c1cb271601 0x2e0c19e4b7f8022 0x2dfc5c2c21b1707 0xdcc48b4b878ece) (w 0x61c1c748b5916a 0x245e16f8338871f 0x2dec3ac82350476 0xd741c787329713))) (q (q (w 0x2dec3308b870686 0x4e41a0438f84ee 0x1bcc04486bb1717 0x96c0ef825d071e) (w 0x2e1a1c7cb7b0436 0xe3c3b589570482 0x2e2412d81e105ba 0x2dec10d876705da)) (q (w 0x251c484875b0eb2 0x22d4184830d060a 0xe3e00888ee861b 0x1ff410d82230016) (w 0xc141848917170f 0xdcc3ed8947116a 0xe3a5c4c909061a 0xe3e3fe800b001e))))) (q (q (q (q (w 0x96a5c6c1391601 0xe3c5c4823b05c2 0xc341b987db170e 0x251c45a83050612) (w 0x119439a430d9212 0x2e3e25787f69713 0xce25c8c0db09d1 0x27f416f85830482)) (q (w 0xeb43fb4b938442 0xb1419c4b958ffe 0x80c0fe825a972f 0x2e6e1af85889733) (w 0x98253cca790ca1 0x168c5994b9d843a 0x2e862ce8582973f 0x27a419e4ba3843a))) (q (q (w 0xaf45cb4ba58436 0x80c0fe8258972f 0x181e32b8606974f 0x1042461c8c31001) (w 0x16542e34ba98862 0x2eb627989149757 0xcea5d7c2c50ca9 0xde43d74bb1855a)) (q (w 0x17ec3294bb38f92 0x2ede1d687c6976b 0x97a5dcc35b0671 0x8942c54bbb83fa) (w 0xffe1ff8516977b 0x22b25dfc1e304bd 0x6ac5bd8bc183b2 0x6a25e1c21b0446)))) (q (q (q (w 0x97412d808d0112 0x23412c4bc39786 0xe9a5e2c28103b2 0x97a226c44d08a6) (w 0x2dea5e3c029005e 0x2e025e4c28304fe 0x2e325c0c241047a 0xce41a08bcb8476)) (q (w 0x8745b84bcd854e 0x2f4609a84e6979f 0xe6c2304bd387e6 0x80c2e3445f88be) (w 0xa1c1448b7a88c3 0x2f5e022811897ab 0x27ca519c3611465 0x171a545c5951516))) (q (q (w 0x152412d4bd98ac2 0x2f76033813c97b7 0x2f7e301835b0ca5 0x2f7a5f0c6830cdd) (w 0x15ac5d54bdf8b2a 0x2f963c0851097c7 0x32c1d68ad50e29 0x270439b875f033e)) (q (w 0x1e3c3b188cd0b82 0x81431c860117ca 0x1d9c5f18bd50406 0x1d8430887570ad6) (w 0x32e30687690c1e 0x62417a86830711 0x1d6c45a87150ec6 0xd843cd8a2f0e66))))))) (q (q (q (q (q (q (w 0x194432a85a10686 0x18443ab80cb0c62 0x32e5ef8b7b0ece 0x2eac0348bc90455) (w 0x27ec2ca85830b02 0x32c2b581bd0ece 0x1cde3aa8be48197 0x19425efc5950ca5)) (q (w 0x180c4f94be38b7a 0x2b0a065c0cb16f6 0x11541d34be78d06 0x2fae1ad8bde97d3) (w 0x19525f6c13709c9 0xfb420f4bef86c6 0x2fce480866e97e3 0x2fd62238091083d))) (q (q (w 0x2fde3ac863d0ee1 0x23a651c88e90ff1 0x1c6a51cc18f17cd 0x1c8a5f3c7ef0966) (w 0x15e25fcc7190c3a 0x12cc392457987a6 0x12e43914bfb895e 0xeb42a04bfd905e)) (q (w 0xe741d0845c97ff 0x300e30e88dc9803 0x301639684b1108d 0x1442030c06104b5) (w 0x2e3c4024c07884a 0x2d1a5c7c6110c3a 0x89c4624b478126 0x186030825e918b)))) (q (q (q (w 0x3026222845716c9 0x97a605c6130ed9 0x2aaa606c2070402 0xeb45654aab82de) (w 0x1f241b787f69597 0x1bcc0c88762981f 0x89452a4191916e 0x1f4c21687c6916f)) (q (w 0x304e51585189823 0x1f1a60ac1290651 0x14c44fd4c17810e 0x27f629889fc93f7) (w 0x1ab2292c5310a49 0x6440bf46ad8122 0x64601988a682ff 0x1e7a453cbfb17f9))) (q (q (w 0x443cb4bfb8cee 0x11062208b5c8f2f 0x22f248ac6711229 0x70c5cf48bd89fa) (w 0x15ee10e857a96bb 0x2baa479c67111e5 0x13dc5b34aeb89fa 0x69e0d3852896cf)) (q (w 0x8ca294c1c31725 0x199c52342338cfe 0x13d627a8ad4948f 0x2d1a53ec4b114f9) (w 0xdc45aa4ad5800e 0x2d56338866e968f 0x193257ac4fd15e9 0x14b42c7464d8cee))))) (q (q (q (q (w 0x163e33d8a828a5b 0x2b0a5c9c371049d 0xdb454d4ac386de 0x7360d081cc86db) (w 0x143a4a7c4fd129d 0xdbc51c4a9b8cf6 0x58e27d81629473 0x2baa5cfc371115d)) (q (w 0x13dc1194bfd86f6 0x2ade33b8ab68467 0x2d02599c1c31665 0x16ac5a34b41801a) (w 0x2d5631d8b549833 0x163a3cfc6830f3d 0x1a045cf458f831e 0x154c2f589ce973f))) (q (q (w 0x212c0ba874e9837 0x2df63f38b7c983b 0x307e00380090279 0x2fd2610c44d0a25) (w 0xd5c3264c2387da 0x2a1e2d38a86984b 0x153e019854f1401 0x309e29985350b8d)) (q (w 0x30a641683ad10cd 0x30ae0de861b03d1 0xa4175861716b5 0xeb45d44b5b8012) (w 0x30b62168acc9753 0x21ca5ffc55b17fd 0x1442617c8670ab6 0x30c61ce83a108ba)))) (q (q (q (w 0x160c2c080690455 0x25404986ba80d3 0x160c5af85a49867 0x30de0088b44986b) (w 0x2c00780110025 0xfc43434c3990b6 0x20f261ec0071877 0x96a61fc8390be6)) (q (w 0x100403a4c41843a 0x284e50985ca8803 0x2a5a621c5a30cad 0x217a303c5a30c0e) (w 0x311642d88570be6 0x4c47685f316f1 0x3114005800f0022 0x3c00881ae988f))) (q (q (w 0x1e5a624c5310016 0x183c3b94c4b853e 0x2544f58422989b 0x313e2f987d693d7) (w 0x15d2628c9950ed9 0x314e31c851107a6 0x13462ba83d309a1 0x2e4609c8b910675)) (q (w 0x2e0a58ec0951639 0x4943484c55844a 0x4dc2734c57824e 0x316e09d834098b3) (w 0x314630b861118a1 0xd04625835d0679 0x317e046826098bb 0x160c5e6861b139d)))))) (q (q (q (q (q (w 0x24243ac82251702 0x2f3602f86ba9703 0xf74630c61b157d 0x8944548077081e) (w 0x185c336866b0862 0x24243ac88b503ae 0x318e4a382830ed6 0x8944548b271865)) (q (w 0x318c3af89090eb2 0x318e4a388b503ae 0x26542ad8beb0ed5 0x1d64330862b0c5a) (w 0xb243b782ed1212 0x185c30d87690eda 0x1c54308876f0966 0x2dec30e8761061a))) (q (q (w 0x251c48487590436 0x24743ac4beb916a 0xb8410189471212 0x2e644a34beb97d6) (w 0x18445f58b970632 0xc344848759116a 0x31960ef826097d7 0xd02633cbc904b5)) (q (w 0xa945c54c6981a2 0x24243ac88b51717 0x31b6152833898d7 0x4ec35d81df128d) (w 0x24243ac8341116a 0xa45e64c6f98d6 0x2f341308946979b 0x22d45f58c6f05d6)))) (q (q (q (w 0x24243ac834118d6 0x2fae4ef88a8979b 0xa043af8ba90de5 0x1da43b080771866) (w 0x186c30e826104b6 0x312c0eb8c670ed6 0x19b4335876706be 0x2f3445a829f18d6)) (q (w 0x2d425d4c9090eb2 0x319c5d4833113fa 0x1d6445a8bcd053e 0x2e0462543319212) (w 0x2f343b3833103ae 0x251c4848759116a 0x30d411e85828663 0xa0463186f29753))) (q (q (w 0x1d9c5c08c4b1602 0x1d6419e8c6b116a 0x2f344a383311212 0x1d6411289468663) (w 0x1da2198c3311212 0xeb43af4b818b4e 0x1561d68054979b 0x302a619c3ed1519)) (q (w 0xd6c19d4c638c76 0x31ae2f98c2498cf 0x6aa637c21b164d 0x1e1a638c0110016) (w 0x208c008800f0016 0x31d60ec825a98e7 0x31de41281cf0f8d 0x1c2195c9090655))))) (q (q (q (q (w 0x22043b949339266 0x25c631f897098f3 0x1c8a63dc44f074d 0x143263ec0f901d6) (w 0x2c4784c7f8cf6 0x27ba640c00f0022 0x3b43f049ef9212 0x1f22641c71b0eb2)) (q (w 0x321663e871901da 0x1b3a640c8411901 0x213c00780110016 0x2de60088b78990f) (w 0x32263eb81cf10c9 0x104a645c4490b95 0x24245404c8d89fe 0xeb404384129503))) (q (q (w 0x3e416c4c8f8b5e 0x324e48483289923 0x227a29fc5d10a7d 0x8845d045d1851e) (w 0x32561d68c8c9743 0xe2264bc1cf1355 0x85a64cc2f502f2 0x2424193832900ae)) (q (w 0x23a43018928842f 0x3276043881e9937 0x327e2d8808712a9 0xcc2650c0791135) (w 0xdf41984ca386e6 0x329e484866e994b 0x2002654c6551079 0x21aa655ca1510ee)))) (q (q (q (w 0x1da2656c6810cfa 0x1372657c72902f2 0x16b42084cb18916 0x70451a4cb3875a) (w 0x32d61a58ca8946b 0x1fda65bc1d904bd 0x1464131816d17f6 0x129c1e783cd0b96)) (q (w 0x32e633b87f6879f 0x20cc3c083cf074d 0x32ee03c8760879f 0x1b0a65ecc3f0c51) (w 0xd4455246c389d6 0x32fe1128a32954b 0x862660c0af1201 0x13ac362421980a6))) (q (q (w 0x8641284cc389de 0x12dc5384219849a 0x1b0e27786c294e3 0x752662c2110499) (w 0x27bc00e82170362 0xcea0d8c951052e 0x4dc4eb4217825e 0x20e461f897e998f)) (q (w 0x2fc24bfc83d0c7a 0x23c4b64cc98122 0x333610e89209997 0x254a667c22704b9) (w 0x24c12e49538112 0x334e1f68b2099a3 0x335604a81df04bd 0x2a3a66bc3ed1521)))))))) (q (q (q (q (q (q (q (w 0x2e5c18c4a8f8116 0x253433743199732 0x336e30589b099b3 0x2a4a66ec26317f5) (w 0x169c5404cdf87da 0x26a64d4883899c3 0x338e41d890d1495 0x1fdc0c0834b1212)) (q (w 0x339e484838899cb 0x1c8a674c34b0cee 0x26bc28c4ceb9932 0x33ac484883314a6) (w 0x1f244848445155a 0x242466c890d0fee 0x1fdc1a586770c7a 0x26d24d7cce1106e))) (q (q (w 0xfb45fa870102fa 0x339441789af1202 0x261430987610fee 0x26a4305890d0b9e) (w 0xd2c31e87c91212 0x1a724d4c20f0fee 0x329a4d7c28304fe 0x338633b89b58c7a)) (q (w 0x119a4d4c9a90fc1 0xe741e74ced9212 0x23721e7c445151a 0xf8c2c34cef812a) (w 0xf9c2c34cf18b2e 0xf3a67ac59719e7 0x232c4178cf787da 0x169c4a6883719e2)))) (q (q (q (w 0x33c62e789850c26 0x9742e580951401 0x11142f3826304b6 0xd2c3b08467105e) (w 0x19dc5f989090cee 0x179a5f9c9090c7a 0xfb45fa870104ee 0x2fcc41b8ce11202)) (q (w 0x24346788467105e 0x19dc48486130c16 0x2fce3b087f70696 0x2fd64e78b4d1299) (w 0x740e387bf0dad 0x227c4a8832912fe 0x190c48487891016 0x20e414b834b0c7a))) (q (q (w 0x1f243fb883b121a 0x1a9435581b092ff 0x7407880570d1e 0xb544a883270652) (w 0x1e2440582971212 0xca20d8c34b0c7a 0x24020b0c95102c2 0x6c43fb432987da)) (q (w 0x6c63e488390ec2 0x2fd429c860d12fd 0x162c194866e8d4b 0x19dc31e8909139e) (w 0x183448681b08d57 0x2fcc35286ab0a72 0x6c63b087f7048e 0x33ba352c60d1219))))) (q (q (q (q (w 0xf3455388a507de 0x1aae4198aad074e 0x2b7c4bfca530a29 0x2fd6305890c97e7) (w 0x33863808bf30e81 0x329c14b890902c1 0x1f844d481b082c3 0x5cc670882e8363)) (q (w 0x20cc0b6818102fa 0x33a24d4c1790e46 0x4c42744ce185ee 0x33c603b825e99df) (w 0x26b267cc4391559 0x184c41a49ad9212 0x336a67ec5a719f7 0x33ac3e44cff9212))) (q (q (w 0x340609188d099d7 0x1a72342c0f50d09 0x1fda681c36306ca 0x15945d54d0599fe) (w 0x20d42ce8ccc9a0f 0x333662188370b4e 0xe3267eccfd106d 0xd0c6824d0997ea)) (q (w 0x342e3fb86830fc2 0x195a686cacf1039 0x6c441e8d0f8b2a 0x6544178d0b1a23) (w 0x20dc13b8d089a17 0x20bc38086831a16 0x1f8448481950326 0x17f44e04d098fee)))) (q (q (q (w 0x171c2b2894d0ca2 0x33f441985950b92 0x182c4938d0499fb 0x340c14188371a17) (w 0x17fc32a4d138686 0x20f413f82830d3a 0x17ec5a54d158362 0x1fdc34082630caa)) (q (w 0x24246898d15106e 0x344e0d8883d0fc2 0x113c08f8bc70131 0x27043c083a709b6) (w 0x303410585fd00c2 0x194450f82090402 0x20cc2e485c70b26 0x119c4bf882e80c3))) (q (q (w 0x182c4d1890d0cfa 0x242441980610b42 0x173c3b087f70fc2 0x340c1a181b1107a) (w 0x25fa030c1b1107a 0x33fc3f0497f8b36 0x18441b86810686 0x1863fb8d091a26)) (q (w 0x26125e3c0df0215 0x17ec41d8a270b9e 0x20f432a88370be2 0x19542fd890d0362) (w 0x20dc34081b1107a 0x1860308d110fee 0x24244d1867d13c5 0x1f8413185cf0fee)))))) (q (q (q (q (q (w 0x1a0c1c54d098f92 0x20f2688c909105e 0x27a2689c1b113e6 0x193c1b385c90152) (w 0x20f40cf8d130bfe 0x1e042e4419f8362 0x20f468985fd0c9e 0x67c689c8330362)) (q (w 0x1d041a48d0a833f 0x67c41b87f70fc2 0x26c20cfc0611a12 0x242432a89b18bf6) (w 0xd243fb882f0d06 0x2802685c7f70e82 0x16542e44d158056 0x343468cc4451a2f))) (q (q (w 0x6c441e87e11212 0x3412686c1990e02 0x342c68688370d02 0xd240d8883d033e) (w 0x1843a081290fee 0x67e68487e10ec2 0x1d0467fc34919fd 0x1fdc41786830fc2)) (q (w 0x1846848d131a0b 0x25fe419897e9a13 0x342e0d8883d0ca2 0x6c441e89091361) (w 0x1f843a087f70692 0x20dc3408d051a16 0x67c03087f71a12 0x20bc3418cfe9363)))) (q (q (q (w 0x195a67fc7410fee 0x67c4d88cff12fe 0x6c441e87e100c2 0x24241a1838480c3) (w 0x67e13187c905ea 0x17ec41d867d0719 0x20f4484819f0caa 0x67e13187c905ea)) (q (w 0x1a0c3f08909136d 0x339a1c2c7f7105e 0x25fe3e4872305ea 0x17c42fd897b1075) (w 0x195441787230f92 0xbd40d8883d070a 0xe163e487f70e46 0x25fc33e860b1075))) (q (q (w 0x1a724bdc7e10686 0x19ba4d8ccfd199a 0x24240b28909064a 0x128c3558510999b) (w 0x333448086130b22 0x20ec33e89b112fe 0x19542fd85fd0bfe 0x20f4419838512f6)) (q (w 0x1c8c3b08c85033e 0x1f840d887f700c2 0x4a459a8aaa833f 0x184391819f0e82) (w 0x1fdc3e487e11212 0x2eac41b40618ec2 0x76c10088350b4e 0xe161fe8a52833f))))) (q (q (q (q (w 0x1442355c6810719 0x3334675497b8946 0x20d24bfcc851212 0x1fdc2d38ce70d4a) (w 0x98c68887f68d4b 0x2cd647087f69363 0x146c68185c10cad 0x20ec41b84d70506)) (q (w 0x65459a867d0d02 0x26c613187f71362 0x2662241c4830bf1 0x59a29dc6210a76) (w 0x69c096832d00a6 0x14ec16d80f101ea 0xa5c31f89090bb6 0xbcc32a85f11072))) (q (q (w 0x1f24484838d121a 0xd1c1a18263107a 0x20bc341878f068a 0x20bc3418ca70fee) (w 0x1fdc41c863f0f1e 0xa0c545869c834f 0x14ee18585a9106e 0x20e42fcc63f194d)) (q (w 0x32d43028780966b 0x9fc141851b0d3a 0x1a0441d883709ae 0x240429d8b350cfa) (w 0x69c0ca88f7103a 0x1fdc41e88330686 0x65447b41a78ec2 0x20cc3c789010a77)))) (q (q (q (w 0x20f40d389b0996b 0x310c301869c834f 0x340c41b890d1952 0x7240cf86a513de) (w 0x2424193820f04b6 0x20e414b863f107a 0x171a0cfc65d0f92 0x1a96681864f0ad6)) (q (w 0x67e0d8819f0fc1 0x24341c685b90c51 0x183432e87f71076 0x165441b85a7106a) (w 0x1f840d8883d1212 0x20f432a86570be2 0x67e0cf83430362 0x135c188856b0c71))) (q (q (w 0x1a04417883b106e 0x16e659a86830cfa 0x16e62dc8d030ca9 0x20ec41b86a51a1d) (w 0x16e459a867d0d02 0x20f43fb81a7196a 0x69c0cf87e10362 0x67e03081b10fc2)) (q (w 0x1d820d3c6d7038d 0xa5c31f8909182a 0x1fdc1a487c91072 0x1d041a48c148363) (w 0x1d843fb8909033e 0x18441c82970c7e 0x20e20cfc7e10f92 0x1f243f0829700c2))))))) (q (q (q (q (q (q (w 0xbd448482d680c3 0x1c8c3e48761190a 0x1f84030819f0fee 0x1863fb87611352) (w 0x67e44a84cd0a29 0x25c22dcc5f113e5 0x133c22646a59212 0x19524b8c5150a2e)) (q (w 0x18fc44e49b18bf6 0x305633c8a26966b 0x20e265ac63f1071 0x19ba666c63f0c16) (w 0x33f64848ceb8b5e 0x266a67fc5af1331 0x1e3c4178ce519fa 0x1fdc33b863d0f5e))) (q (q (w 0xe224cdc761107a 0x19dc484890d1352 0x33963b087f70696 0x33fe3108cff0f5d) (w 0x115c681c1990a31 0x9a426b88370e02 0x19dc5fd897f04d6 0x3416306883492ff)) (q (w 0x1d843fb89a912fd 0x1ebc41e8ce519fe 0x25fe03087e11336 0x30ca684c9a917f5) (w 0x115c64585690ac2 0x9ac13488370e02 0x25fc4808d0904c6 0x1f843b0899b19ca)))) (q (q (q (w 0x1fdc41e80610f5e 0x7c28f854292ff 0x257c34f869501f6 0xb644f78291052a) (w 0x3ee48481cf05aa 0xb52148cc851591 0x242419342958396 0xa5617c82948d2b)) (q (w 0x33b2342c0f10d09 0x3ec1c3499b8d06 0x16bc34189090b1e 0x20c441d890d1336) (w 0x1f243fb882f0f12 0x1a0c3c78cfc81f7 0x1f8407d8ccd105e 0x3ee3fb80610f5e))) (q (q (w 0x1f8448484670ec1 0xe1a672c82f0d06 0x24346724ced8492 0x18044e04ce58fee) (w 0x176c24185de99fb 0x1a4c34f86e3038e 0x120e17982ef0d16 0x8442418ced05a9)) (q (w 0x182c41c8297064e 0x1f8448487891062 0x190c03087af0f92 0x1884417868312fe) (w 0x1f8407d8ce5199a 0x343c41b40fb8fee 0x242433785ab0423 0x1e3c4bf80610f5e))))) (q (q (q (q (w 0x3ec1a1882f0d06 0x227a193c7f70fc2 0x18fc1908985039e 0x1ebc3e4883b064e) (w 0x1fdc3f080fb00c2 0x1e6c51c8722864f 0x17742f88ca88907 0x85400c868f018a)) (q (w 0xdfc0d9824d04a2 0xa5c4f782db05e6 0x16bc0e789b11072 0x24243c488311016) (w 0xd141a383430c86 0x17ec41c40199a0a 0xc9c00c863f1952 0x1f843fb80fb0686))) (q (q (w 0x190c03087af0f92 0x17d42ed401992fe 0x31636a81b3038e 0x3ee34282f10d15) (w 0xc9e041807f0d1d 0x345a2eec5fd0ca9 0x9a441b870108ae 0xe1c2fac26304d6)) (q (w 0x93236ac67d1212 0x242418e85af0bea 0x145a18ec6d5039e 0xc7444f46e388ae) (w 0xa5c4c3431d839e 0x1fdc486831d106a 0x1ebc4bf80191076 0x261e3f087c900c2)))) (q (q (q (w 0x1b521c3c909070d 0x6441d87f7121a 0x1f8403087af12fe 0x184c2ed88388dab) (w 0x72c345869f038e 0x20d43c48831113e 0x71e18e86550be2 0x1d820e5c45715b9)) (q (w 0x261c0e3431d990a 0x1b541a18347068a 0x1f243f087f7121a 0x644bf80610f5e) (w 0x73c67d41c79076 0x1a7e342868a8bb7 0x2794329851d13cd 0x2424196820f0b2a))) (q (q (w 0xe1457e46d58686 0x172a1c2c5170a2a 0x16c46534987888a 0x23dc4f3c81d1202) (w 0x19ba51cc833032a 0x28e43918c851676 0x24240b083490e82 0x5863e482970ec2)) (q (w 0x4a43a0819511a1 0x1a9451cc8330246 0x1f2414b82909677 0x28e436a8b3a8523) (w 0x58434088370522 0x5863e482970ec2 0x23dc0ca81b10e81 0x1a920d8c83313ce)))))) (q (q (q (q (q (w 0x1c8c51c81b10702 0x182c41c816105ea 0x1f243f0876119fe 0x644bf80610f5e) (w 0xe1a0b0c7f7038e 0x1f220d8c5f50cb6 0x20e403087af0bb6 0x71e3f081610c7e)) (q (w 0x71c0d88321113d 0x1fdc3e4883b121a 0x25fc00c87e102c2 0x18fc4cf80610f5e) (w 0x20ba00cc7e102c2 0x1d843f0834b1336 0x58631e8be080c3 0x119a030c0611079))) (q (q (w 0x185c00c41b18d06 0x5864848160838f 0xa462c5806509cd 0x20ec3f0834b1229) (w 0x39457f89d48643 0x139c473839d1562 0xfb45e7858b0ee6 0x273c4a685a7106e)) (q (w 0x13cc3a0861b106a 0x6441788390642 0x2754010811c8643 0x4d446e83bf0202) (w 0x139c5908ab101ca 0x13cc3a083ed0ee6 0x16c441a881d122a 0x58419087af0b5e)))) (q (q (q (w 0xd2c417878f0032 0x71c41c883b0fc2 0x18417683010e46 0x64308883d1076) (w 0x8d411e858680c3 0x71e2278be882c3 0xc8614482870d39 0x1b32030c0610fed)) (q (w 0x27f44a683818b2a 0x194a1c3c0190c36 0x2692233c2c9058a 0x1f844848387133a) (w 0x20bc341878f05a2 0x1843fb88370032 0xe1e36c8aec80c3 0x186c4d28b351069))) (q (q (w 0x1e3c16887e11212 0x1fdc00c882f0d06 0x1154505406180c2 0x158c22a85ca8bb7) (w 0x1b362278aec8ac7 0x33da36ac9091139 0x1f840308445155a 0x19dc31e890919b2)) (q (w 0x239e3fb87e1107a 0x2424473889d106d 0x1f8441e86770c7a 0x6430d88350fee) (w 0xca41e7890091cf 0x185c3f080610f26 0x185c4e78cc10032 0x186c4738019107a))))) (q (q (q (q (w 0x166c22e43cf8032 0x145c4c68bf30b2a 0x1c8c0ca865711ee 0xd0c1a483010e82) (w 0x242441988e1071a 0x346441b48e78cfa 0x25fe41a85a7129a 0x25fc41b8a8b135d)) (q (w 0x186c33788350b4e 0x1fdc33e80611212 0x185c41c863f1076 0x25fe3f08019079e) (w 0xe9a2fac5f511cd 0x17d43d7499b8ada 0x1fdc3f0883b12fe 0x1d022fac3cf00c2))) (q (q (w 0x18442fa497f8692 0xca42c045f58032 0x16542fa801913fa 0x9dc473499d879e) (w 0x20dc41d8c230e02 0x1fdc3f0899d1202 0xf3e1e785f500c2 0xe2c47b819512fd)) (q (w 0x20cc45783010e46 0x197c3f0826b1212 0x20dc030883b0bea 0xf3c3d787f7133a) (w 0x6430885f51202 0xf3e517851480c3 0x2e4a2fac19912e1 0x26a43b048e780fa)))) (q (q (q (w 0x586031816092e3 0x1844b8c9710fed 0x1d2c2f9874e80c3 0x267617b838892ff) (w 0xa724d4c2f70e71 0x1ec5fe46b78d6e 0x28e613489e293cf 0x1f52282c2230a09)) (q (w 0x4dc62e4b358dca 0x2fa62b28c8a9677 0x126a645c4250171 0x1c2654c391072a) (w 0x1dc0e4824b04be 0x31c35b4cc184c6 0x2545df46b7834a 0x1dac3098b80977f))) (q (q (w 0x333604989f69703 0x222266ccb6710d1 0x10c08e4889875a 0x33b637287d899cb) (w 0xd0265bc281196d 0x2cde112833d166e 0x2f6267bc22518bd 0x2ff267dc2410476)) (q (w 0x2541304cff810e 0x12e1ec804a9a0b 0x2092684c63b0da1 0x2902685c5b10b5e) (w 0xa242e54d0d85ea 0xe9a688c4490ad6 0x2d9c3e94d1380de 0x305e60b87569a33)))))))))) (q (q (q (w 0x1c6268dcb670fe9 0x1c723bac9bb0eea 0x1c524ddc9bb142e 0x285e2488c8501de) (w 0x97a5b8c22116e1 0x31c268ec28103ae 0x1b943e14c71801e 0x1602690c75b1a3f)) (q (w 0x1b943e54a199432 0x27862d789e09a47 0x22ba692c5950e15 0x215c5bc48af85ee) (w 0x2ddc5fe87c296f3 0x239e13488e69a4f 0x34a62d885ab104d 0x2262695c56d0b95))) (q (q (w 0x349c3ad4d2d884a 0x34be1448d069a4f 0x20e2698c26b16ed 0x13b43624d338c76) (w 0x26743b74d3589e2 0x1a0c3fb4d378eae 0x2d945fe4d39905e 0x1a9e1d686a69a77)) (q (w 0x1cfa69ec1290dc9 0x302c3b44a3f947e 0x35065fd87709a7f 0x189a621c3651885) (w 0x2e4a295c52f0a56 0xdcc1c6452f841e 0x6a1c1810d06 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(12,117660227911766),(37,1049431081818857606),(42,155187038290210930435637096831234848866338),(45,6494024117452704669832),(48,14362820694),(52,1062973769357050028),(56,95663820357678),(87,9298249016216001364175),(98,67128488540726146973396103713404551202),(101,1139547611097038878),(112,64383048328715367900954771),(125,164713282278461703394526902259402869497866),(162,247603725590029681966163705866),(176,97318390063243),(177,26297051306314062910111761),(191,15033565217),(200,109413622153383),(207,1121528813669064864),(211,27381252195),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,3578961118364319547423),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,1085492868750647441),(229,132506251927697),(230,2089335797133173826439968242941962),(232,11031603344631304355874),(233,10846928735012546469894),(234,10847144907794660253702),(242,119309226336310),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(252,1427417853996346823380293926303540348698820674),(264,1139528366086291542),(267,846779546229514387),(268,737845511161783546451987890214),(277,837765199746654346),(281,508960090381475872),(310,778304),(316,2271877479334687806636249575604240),(328,15168258187),(330,4464391319254534053929),(333,11289668611578937106450),(334,11289920815357093109778),(342,1089971177462849682),(343,1089973376486105234),(348,174245177351909003295848051172846326054978),(358,139104395927753),(389,16979959965),(390,12416393279),(394,136351858475160),(395,3505174138770073845777),(396,9150427335406826897560),(398,963870386016665623),(400,8892294512816187121750),(403,122406174417886809864421391),(404,14362959967),(405,549472143847800858),(408,516126),(438,562985691509047338),(442,12483674175),(443,3468253615829677219862),(448,139104396001487),(450,76473708765682324487798937),(451,76473745654671270527910088),(455,98967590600768),(460,1085497267132694729),(469,16617114724944771795730637837180223498),(472,12027736550504451858438),(482,1049465171377447046),(487,1121521666641985696),(491,134704738697353),(495,181424519471114),(511,123708816752781),(512,1067447680156934282),(513,9335169527060830519496),(515,139104932954329),(542,1026937277300465809),(544,1121528814205788361),(545,1067478470241165512),(550,1026944424327389329),(559,1080987069898670224),(560,1085497268139139241),(563,139104060121269),(565,1522279351851835410),(577,41376846295525801232900555212300148784),(593,1026944424327389391),(595,1085491219147604166),(606,1121521666105204940),(611,1139547061408899277),(616,8855486620551492485288),(620,65288783422205408773849233),(634,436896997308817433),(642,846779546028187787),(644,14564368538),(655,23757471843),(656,9335169523761154588851),(658,1859799),(660,102816753836205),(661,70376865177688),(662,2535581007851665260734022372622370),(663,6309281904905026920462),(669,1026944423991419033),(671,37178786009237532424593446),(675,133055471337679),(677,819754099772031030),(679,128106460790951),(687,13282160193960348811304),(689,1085494517279621265),(696,1117024664621465800),(697,1117024664621465768),(698,1080992019110232232),(699,74962293209726508034818248),(700,1117024664621293736),(701,132502896615566),(708,8929070911221921120426),(711,4464548950739855573017),(712,16308740243),(713,132506990485680),(719,123708950970513),(722,1135039063399170220),(729,14905473675745324285998),(732,16980516981),(742,9335174030109963845837),(744,806210858115325990),(749,1085497268072161425),(750,139104530112700),(752,136355885244596),(755,562985691509096496),(762,125359426314385),(763,102158438038471720364048454),(764,576523981604765755),(771,76473708765689468830515373),(772,1117027414004367540),(795,38690238463189493702164509),(800,1751968433023369274),(806,4612235521359776063548),(812,132506319446221),(820,819708462857895969),(834,117570471175457090184601610),(835,8486466158039661658246),(836,14499438098204019736582),(837,14315123789751604543522),(838,37178785752499914044407826),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,549472143847866410),(843,14499591230488700059682),(844,14647165183078376472610),(845,1783493630414962746),(846,963869287847886934),(847,16616688722534411402086030355577626634),(848,13892796555),(850,517946946456313882),(851,33249297426088229568176175),(852,1139547611097333961),(853,4169256928722756698144),(854,932325396946477102),(856,3186995),(857,3219763),(858,14315123807345938333762),(859,282270278373146871828672757766),(861,80273610948638),(862,2028448957264014187361744988487686),(863,3252579),(864,6530723898583639613472),(865,122408351372412926619615298),(866,15052993570294320398402),(869,3187027),(870,626472924403067048163498590353),(871,1035908187906162790),(872,1089951383434608754),(873,1080944184179867760),(874,4722915984153504366651),(876,16175087821),(878,139104395894995),(879,702641815480746012),(880,103366643654795),(881,132506251952273),(882,391843406298734618),(883,508960089509019662),(884,1022377595532795942),(885,3579024168757156331537),(886,396364600662482975),(890,846779546028163211),(907,6309281903255759478798),(922,463919145969926223),(923,9335174030110702182616),(937,133604555571347),(938,139104932995285),(953,133055269994698),(954,1116992773347090489),(956,819735405792378934),(958,837749804301860922),(960,1085492869623087313),(963,927821796849270862),(965,1135006073687965820),(967,1835103),(969,16242098381),(971,1026919683100868776),(973,1121521666105114777),(975,4612122903329330561056),(977,131955220668446),(978,819708462119526429),(979,9335169526510806311126),(984,102816284008602),(985,8892375604000980631757),(986,38689795484596856615600145),(987,433330398336668531378723717152),(988,38689795484596856615723040),(991,123615100291544634567647238),(1082,1117027414004408500),(1083,95667176218673),(1084,4169387543009098809414),(1085,508960089509019718),(1086,126457662546031),(1087,60480119693379),(1088,1026940026280878283),(1089,113813011112078),(1090,131956831797359),(1091,38688024583651682209234961),(1092,33249260510082084012220463),(1093,9150621011627119288416),(1094,113813211979918),(1095,113813212225681),(1096,4169392038360845123601),(1097,1026940026482163865),(1098,1085492869623087264),(1099,38690090632502035163119641),(1100,436897547735801887),(1101,3468280637427441385486),(1102,4722915984153504366654),(1103,544971292731129894),(1104,752161617890566242),(1105,1720527),(1106,8412692695292820635790),(1107,1008923974476701785),(1108,102816082608270),(1109,33249260347934903160397866),(1110,792729752825897095),(1111,316949224232357621629400244256),(1112,94012136865822),(1113,1085463728873414798),(1114,1491007),(1115,134702725243055),(1116,1094477525801844870),(1117,1013423728900579470),(1118,396364601467789343),(1119,34156212980577554080808998),(1120,4464621033075656671270),(1121,72540272088352805794349112),(1122,129754184671371),(1123,139104596893867),(1124,38690238206454625577926688),(1125,4612122903329330626591),(1126,139104396050640),(1127,1085497268139466959),(1128,125359426371738),(1129,139104396001482),(1130,4722659249833994616863),(1131,851266649557827642),(1132,1085491219751624864),(1133,1139513522008596634),(1134,963850593868234838),(1135,55314591967526261657600136),(1136,4722659249834732945440),(1137,15033442334),(1138,123155503915032),(1139,4058639516323945988113),(1140,16913268865),(1141,86322065752122),(1142,1134987379708313724),(1143,80273610948672),(1144,1008886590141939808),(1145,4612230989720588820512),(1146,1040449725382910154),(1147,1026944423991443609),(1148,13893214362),(1149,1049464071731683532),(1150,1013426478417297472),(1151,138552827412575),(1152,14362984543),(1153,1094477526070542490),(1154,2072805),(1155,9335065930524431892640),(1156,516155),(1157,963870386218524806),(1158,1117010367546572857),(1159,9150593984536427307062),(1160,4169243410226689130510),(1161,1117015865104793657),(1162,563016481593065532),(1163,846779546699489450),(1164,10336002195),(1165,252231819058208793),(1166,102816149790886),(1167,129755929600175),(1168,133606502359210),(1169,16644055165),(1170,16644055070),(1171,16644055153),(1172,16644833409),(1173,72539681670922713402884110),(1174,119310971953353),(1175,1085492869623111840),(1176,15369683039),(1177,102266259095598),(1178,113261375381550),(1179,1040432130981970062),(1180,126457662529566),(1181,1134992872366907451),(1182,132506721845421),(1183,8486340029205837258813),(1184,8929061886975671803965),(1185,14362976371),(1186,113261375512640),(1187,1425471),(1188,136353267253343),(1189,136353804124255),(1190,1035945575864721494),(1191,3210012709596625575950),(1192,4243030392569445408790),(1193,842269899086766219),(1194,4058499894839288782862),(1195,74962293209726508034556072),(1196,1035930179346415643),(1197,846779546565255338),(1198,132505715417264),(1199,117269494144196338226946082),(1200,122105197422654854925770786),(1201,9335137996365880893652),(1202,1135039063399211180),(1203,851283146058317978),(1204,16980394189),(1205,3210026236889792823321),(1206,1040445877024571527),(1207,4611978786491785805853),(1208,14362001441),(1209,136351858475181),(1210,1035929631336022183),(1211,68916704763853643288092822),(1212,14094393491),(1213,1026944424595849423),(1214,1026938926702100680),(1215,9298248970029465772060),(1216,968387732895285383),(1217,65289669010057027776749704),(1218,7651246166),(1219,1085495068646301872),(1220,102816753819802),(1221,6309281903255692296206),(1222,15101141152),(1223,6530723931569323991072),(1224,1049409090042626104),(1225,8892375592454631850127),(1226,1135043453391888414),(1227,13960339654),(1228,8053899350),(1229,8892380107599735521449),(1230,38690090632502035968614432),(1231,16711041110),(1232,136355750281302),(1233,8053997654),(1234,7651115062),(1235,38690238463192243689455676),(1236,6715317470896962609180),(1237,4464503913093844484121),(1238,53199193063047703353057306),(1239,8892294512816187367510),(1240,139104933011644),(1241,6530723898583773839392),(1242,576529479162904635),(1243,6973445756352803045408),(1244,6530723898583773806624),(1245,136349642858551),(1246,16980074669),(1247,4722911482202070376473),(1248,1085492868750647503),(1249,139104060383445),(1250,14430060743),(1251,33249260347934903093248014),(1252,118211393175694),(1253,316950433490470860304020889629),(1254,113257751429198),(1255,16242229475),(1256,15167873163),(1257,67704568697281756543778848),(1258,13893157006),(1259,1695898),(1260,14430150858),(1261,72846488503903778604712080),(1262,16980476085),(1263,15167774859),(1264,3800308532600855977998),(1265,38690090632502035633012768),(1266,139104396001450),(1267,3210089283434741751825),(1268,103915594293390),(1269,932356185352691847),(1270,102816149790862),(1271,517946396499173414),(1272,102816485294234),(1273,16980541681),(1274,66524279136286),(1275,96218677321870),(1276,4501523521823851372599),(1277,2040035),(1278,1859767),(1279,16309199050),(1280,1049465169229701254),(1281,118211057508499),(1282,3800457151388492054542),(1283,1103514963975757970),(1284,1085481323139809415),(1285,1085497268072218825),(1286,6973445756352802979872),(1287,132506252411087),(1288,14094557338),(1289,72845455270019982231797816),(1290,1080943079768596527),(1291,819738700904062999),(1292,8707890147764991549640),(1293,8412728726839155613899),(1294,626472622171585122908373622984),(1295,139104933011692),(1296,133605092835482),(1297,1040449725315760270),(1298,702630265642000443),(1299,4722911482203815600184),(1300,1080963428250878096),(1301,1026944424662982860),(1302,851282596235452572),(1303,1121521666642092236),(1304,4612235524110098907218),(1305,139100771664029),(1306,136351858401432),(1307,133055471321290),(1308,316949222461456675905573486609),(1309,4169401061505165950993),(1310,1679514),(1311,510078449015259443174920552480),(1312,553978492321464352),(1313,6715263390866586460175),(1314,6715398548333900587023),(1315,553960348433203222),(1316,3210012709596625584153),(1317,4464404833902378024992),(1318,8855450584058294812829),(1319,4501514521222471753790),(1320,391843957598208031),(1321,1026944424662892697),(1322,134702725243050),(1323,139104597008565),(1324,4464621029226963206169),(1325,114363102093451),(1326,72544035462848368970809406),(1327,139103389196490),(1328,139103389212877),(1329,15167996043),(1330,139104932552885),(1331,33249039131134402605867025),(1332,28412671625748202878320657),(1333,28412671639259001760432145),(1334,927841586246377526),(1335,1089975025887764626),(1336,38690090776634817505730592),(1337,9335169527061703065817),(1338,6862972492132048027742),(1339,1035925232752582790),(1340,16980541613),(1341,38690238350587407785787421),(1342,436896997308620825),(1343,53199119357155448965939336),(1344,563012083211026491),(1345,38690090632502035968426009),(1346,1654811),(1347,544997684231815238),(1348,4464621029227030503494),(1349,16980517045),(1350,8486466158589753508040),(1351,114363102011531),(1352,114363102478471),(1353,1085491219147604103),(1354,136904298914000),(1355,1139544862318100653),(1356,15906521293),(1357,4464548966684519170080),(1358,38689795628729638756933664),(1359,76473745663681218561597640),(1360,103366643802266),(1361,1089990421198266570),(1362,123617277192009961460531234),(1363,8486479672687237652682),(1364,115461406023859),(1365,28412044404923949471973401),(1366,1035945575999725773),(1367,1720525),(1368,14564368591),(1369,57128423418805974448898184),(1370,544999334170386520),(1371,4611978784841914384401),(1372,4169428084752130891850),(1373,139104530301141),(1374,8929066404872709161106),(1375,133056343654570),(1376,1121528814205984976),(1377,4722659247085215547417),(1378,614427),(1379,3210012709046534217745),(1380,252231819058208790),(1381,3800466176732373311510),(1382,4722803380417381130272),(1383,2914864804417272758289),(1384,3578947591070816616470),(1385,4612203992863983804478),(1386,7933036814229268979851),(1387,1017924578943811722),(1388,16443416783),(1389,1139547061408858324),(1390,123709018054801),(1391,123708816728209),(1392,596758433233332586776451547168),(1393,12507189738243388162054),(1394,8892398111550401233038),(1395,1040428282691272873),(1396,3210026236888182112281),(1397,3210012722241076453390),(1398,9335174027361922941128),(1399,1135039062660997324),(1400,679963),(1401,133055269953741),(1402,544983389170819097),(1403,698105774689484831),(1404,139102516641946),(1405,1261707),(1406,1139547061408858329),(1407,569517707961641409315949715604),(1408,792729753094414482),(1409,38690090848697359949897753),(1410,4612231017211802476632),(1411,1532043),(1412,123616834470152191827386402),(1413,103366643826845),(1414,1139544858694082715),(1415,133604220297363),(1416,1085495067505434827),(1417,8486322025257252274310),(1418,9335115476167982416072),(1419,1139543212178481356),(1420,9150634522432981614804),(1421,139104596959411),(1422,1040445326933483655),(1423,896312544523829383),(1424,1654931),(1425,9187564043776204480729),(1426,1085463728604979342),(1427,103366643761299),(1428,1085497266528559277),(1429,61661120465599488792330378),(1430,127005807755318),(1431,968388282986668167),(1432,1103514961828012178),(1433,9150670557827942441133),(1434,73146727214986083770294298),(1435,9298001282498743730330),(1436,1135011021960126620),(1437,8412557571358597644445),(1438,98416425255046),(1439,16616688737389691836617105506075492358),(1440,8929066404873044705419),(1441,752135226322731030),(1442,788210208669253766),(1443,4169459592354651783182),(1444,4722659249284238778385),(1445,5030567475053275954190378481352736),(1446,15168299178),(1447,4722794358923132862496),(1448,9298240001317547622554),(1449,65288783458239153595138196),(1450,4612231017211601076286),(1451,8486511180284925698087),(1452,1094500067468443802),(1453,57128607994349596349423751),(1454,9335169526511208620205),(1455,15168282794),(1456,62266542547501257544957978),(1457,79170139185167),(1458,113259361722383),(1459,508960090113040416),(1460,28412671625756449282711574),(1461,34156212980569307139530766),(1462,927843788289327131),(1463,1080966175620202523),(1464,132506319282349),(1465,1135039056150757441),(1466,927803650880184367),(1467,113253993013263),(1468,1089970077414260850),(1469,98967590600734),(1470,837768498281513018),(1471,8412526042313250930856),(1472,133606769811486),(1473,846779546095444138),(1474,846779546095444141),(1475,6899893027719043416128),(1476,950316152130297935),(1477,102816619511955),(1478,842269899086971035),(1479,100611824230464),(1480,111063292403859),(1481,4058576456583313965070),(1482,1035945567341568064),(1483,102816753819818),(1484,101716571013289),(1485,76473487157030168680571050),(1486,96218878623886),(1487,508942495779250208),(1488,139103389049005),(1489,139103388950701),(1490,842269349196808334),(1491,833262149740863630),(1492,1135039062660751530),(1493,139104396050608),(1494,38690238458685344318980125),(1495,139104596992181),(1496,73146948904729977818398866),(1497,963870387493060671),(1498,1139547611231781052),(1499,7600878270131204579382),(1500,1139513522210095274),(1501,833262699832221838),(1502,124258371461295),(1503,1040445325188653191),(1504,792729753027223687),(1505,56523923687580200839815198),(1506,788223404620783751),(1507,64684246671374755394920582),(1508,1085466478122491934),(1509,6973711529211407450267),(1510,927798153926205470),(1511,132506319184045),(1512,13557276811),(1513,1286283),(1514,1085466478122246174),(1515,65289410570967669760229521),(1516,1121528814205984944),(1517,8597223194668955984042),(1518,914332989407846546),(1519,139104597450940),(1520,4501501003276764061758),(1521,1139544862318469329),(1522,1085492869623120084),(1523,9150422813659485626426),(1524,8892371088853192482961),(1525,1017916331868340363),(1526,14094393501),(1527,139104596959389),(1528,13960339598),(1529,8412728695499181465745),(1530,1094492369409720377),(1531,138550948356126),(1532,83568655515672),(1533,562985691509030944),(1534,391843406298734606),(1535,36574175502955780592230438),(1536,1080981022584717456),(1537,824239005419749462),(1538,8929233021562488823895),(1539,15101263953),(1540,1085491219280551951),(1541,15503081502),(1542,128104850071694),(1543,117659958689855),(1544,8855364996965891448886),(1545,8412728725739174199456),(1546,544999334170386488),(1547,927841582420713487),(1548,508942495175229454),(1549,15235178663),(1550,9298167905236373741599),(1551,102265051635847),(1552,8412728726289198088337),(1553,123708951093393),(1554,4612235521359776063517),(1555,16175112368),(1556,9298194954321929101383),(1557,824258249289425030),(1558,4722875442959758254112),(1559,9298276032309361516649),(1560,8855450584058294812816),(1561,1035945575999725768),(1562,1135039062660710570),(1563,564555066033151200969620537478),(1564,1116991675178483832),(1565,8486466158035635101830),(1566,1035945575932084363),(1567,9298249001915302977622),(1568,96768768712870),(1569,139104395567261),(1570,1135043461781430389),(1571,76171477310752275358351477),(1572,124806650757288),(1573,8412557571359201657000),(1574,136905439740106),(1575,9150404784419448447030),(1576,138550746980382),(1577,616567892894588976283856076968),(1578,103366643810479),(1579,123615100178952994481725446),(1580,13557522589),(1581,102816283967627),(1582,68915671624569631903293594),(1583,788223404419457159),(1584,133054464450730),(1585,127001982623774),(1586,824254950485901447),(1587,1139513522210095258),(1588,842270998262898835),(1589,37783433413509929845137437),(1590,846779546565165203),(1591,846779546028318867),(1592,1026919682631098536),(1593,927840490828922958),(1594,792729753094529159),(1595,8486430115490425069607),(1596,8929251071701838102737),(1597,8892357580805304287377),(1598,963853886832238615),(1599,4464548966684787605536),(1600,1008905284121591904),(1601,963872585039691799),(1602,963870386016215063),(1603,1035926881885814886),(1604,9150620988537844391975),(1605,6493907013966452818001),(1606,4058639521273291726862),(1607,31133308234819161901359135),(1608,3210012722792375828511),(1609,549472143847866394),(1610,33249260460538089728892942),(1611,36573806464468972835561497),(1612,38688024583653881769353241),(1613,134705208270977),(1614,8265069139324829949967),(1615,355810761995763743),(1616,28412155049360144600317969),(1617,532543),(1618,516143),(1619,576527829895462971),(1620,51682885525526),(1621,1080959577744613423),(1622,136355549028417),(1623,1035911484024561697),(1624,9150688561780017922200),(1625,3800452665383265624078),(1626,1089988765822926907),(1627,788222853254332551),(1628,117656402239574),(1629,963817602411536399),(1630,623994927707701334441653354552),(1631,139100771704989),(1632,423372453121941519),(1633,123315045737123898500644930),(1634,33247747701406211737231398),(1635,13893066909),(1636,114363102257297),(1637,1040445877024596103),(1638,932341341543014539),(1639,96768768458891),(1640,932341891634380939),(1641,1695891),(1642,932345739992227975),(1643,13960339591),(1644,73148867037304135394910240),(1645,4929155427035017602070642225020960),(1646,797205857883873312),(1647,132506252337287),(1648,4612230989720387510304),(1649,614082943731900187147332190240),(1650,65288783422201560281809041),(1651,4722659249834733010976),(1652,562985691509096480),(1653,4722915978655341985839),(1654,76169041809058652980764698),(1655,115462278193299),(1656,96768768655375),(1657,15839371434),(1658,16174915754),(1659,842269348726972551),(1660,1035951623716331725),(1661,1121528813870096557),(1662,76473745672688417816322255),(1663,3210089283435748392991),(1664,125359426371611),(1665,1013428677374058641),(1666,932341341542989959),(1667,1139543212379472041),(1668,8928881733096315003003),(1669,126457662529583),(1670,4538191809097368862745),(1671,16980517052),(1672,1121528812259319953),(1673,8412670170694258139277),(1674,1049465169229701263),(1675,139104395854000),(1676,72542264228618128427761696),(1677,7600567518458448183328),(1678,824254950418817166),(1679,6715006691184377847834),(1680,819702965232467994),(1681,67706560945655459191447578),(1682,1139541007517220880),(1683,7600878261333567856672),(1684,131955220668463),(1685,1085481872895901865),(1686,941305654340493343),(1687,1139543212379414673),(1688,927803648934010895),(1689,1089988765957447766),(1690,123314123386407213708361757),(1691,614073270333000332911726297118),(1692,123159664664662),(1693,62264992764290038153609247),(1694,3209999211442194341917),(1695,7651246110),(1696,9297451779564207603742),(1697,436884901741330463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554812,get4 s2554812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf2323c6471495 0x1b40aa4d45843e 0x3c6258c6682ab 0x4ec09c87869a8f) (w 0x352e5528cc29a93 0x5526a6c63f1051 0x3940a84d4f86ca 0x354e03b80b49aa3)) (q (w 0x327a6aac0e3022d 0x322464f4d57839e 0x136618484d89913 0x2fa2457c67d115d) (w 0xa9410b4be98512 0x8842cc8244842f 0x12bc316424580da 0x2dea6acc68305ee))) (q (q (w 0x1a726adc35d06b2 0x26a43a64d5d86b2 0x1f1c17b882a9353 0x152c17b8c389abf) (w 0x358e07281209ac3 0x35961b2836316f9 0x1b4a6b3c3710715 0x35a6007800b0022)) (q (w 0x5426b5c1890e7d 0x286211fc369047e 0x1cf250cc3a70b36 0x16845604d6d82ea) (w 0x35be31f87da9583 0x31c26b8c13311dd 0xeb43764235846a 0x289c3f74d73895e)))) (q (q (q (w 0x2b3a6bac7e90fd6 0x21c3ac4d778252 0x18fc3b64d798fbe 0x35f60ba83769af7) (w 0x35fe5be863d0f15 0x360631f863d10e1 0x36043f8863b0fd9 0x360e4c5858a9b03)) (q (w 0x1c726c2c3f30369 0x1c526c3c18102f6 0xe3a6c4c181031e 0x5d43894d8b86c6) (w 0x6143994d8d82f6 0x35a20c2cd8d0e2a 0x21c4a74d6990a6 0x1c6c25c87ee9b1b))) (q (q (w 0x1cfc279882c9b1f 0x364e1f68ad69b23 0x1a26cac61b1109 0x277c61e40698b2a) (w 0x20a4217870c9b2f 0x21b45aa88689b33 0x36761dd88a49b37 0x1f826cfcd810cdd)) (q (w 0x6ac2c54da1996a 0x369631d878a9b47 0x18ec41e4da796f2 0x90e12184009b53) (w 0x285a200c2471955 0xd846b24a1785a2 0xcb6484832c9957 0x35f2659c4fb1965))))) (q (q (q (q (w 0xe8c3d944f989f2 0x2d6e0158b5a8f67 0x323a555c37b1555 0xdbc64c4c8f89f6) (w 0x13de27b8a709933 0x912443c371110d 0x16b44444245850e 0x255e61389569113)) (q (w 0x30c2303c1c10c0d 0x64c5f94a71890a 0x28e61b88a3897e7 0x239a4f0c37913c1) (w 0x5f465048e78b62 0x1a9e2d686a69863 0x18aa457c379115d 0x16c41274ca18cf6))) (q (q (w 0x35f633886289acb 0x2da24f1c36f13c5 0xcc469b4b6989fe 0xae629582b89a6f) (w 0x324202ac4fb00a9 0x24244a844fb86f6 0x13de33d84f68a57 0x91214ac3790529)) (q (w 0x2c1c6c0424586ba 0x28e633e8a3892a3 0x6c24f1c67d13c5 0xdf45b441b186e6) (w 0x36ae03184e69923 0x195211cc23918e1 0x48c1954dad8c12 0x2f365e687689b5f)))) (q (q (q (w 0x36c63f483ad0fbd 0x18242888ad91801 0x1be243ac65510ea 0x1c6a6d9c70d0c7e) (w 0x36de3968db58c7e 0xbaa6dcc5af0bf1 0x1d22615c2bf1856 0x145a6ddc76b02de)) (q (w 0x133c44a4c7998f2 0x10c465948958a2a 0x202a6dfc07d1b7b 0x90461a4dc19952) (w 0x37160eb891c9b87 0x1f8a6e3c2a50359 0x209a6e4c7e1095e 0x21f643e88610b5a))) (q (q (w 0x207a6e5c5f30e61 0x20b26e6c8430b5a 0x16b43844dcf8b5a 0x2c843684dd180f6) (w 0x375632585f31ba7 0x1fba6ebc07b129d 0x20f236ac8650daa 0x1caa6ecc84b095e)) (q (w 0x18ec4364dbb9b76 0x21bc31d88729bb7 0x161c12a841e9bbb 0x378623a84e09bbf) (w 0x219a6f1c0e91921 0x365453a4dcf9b9e 0x379609184e494eb 0x379e3f585a70fd1)))))) (q (q (q (q (q (w 0x37a642285a71085 0x1a7461c84af1901 0x35ee6bd87589bd7 0x37b65be863f16f1) (w 0x218c6f7c63f0fd1 0x1f8c31f88469be3 0x37d609189d69be7 0x21a46fbc63f0fd5)) (q (w 0x20dc25788449bf3 0x18fc3f74dfb90d6 0x37226ffc86f1bfb 0x37cc6ff84af196a) (w 0x29661768a58996b 0x21926e4c21b18e1 0x333a700c86b0b4e 0x6ac61a4ccf8112))) (q (q (w 0x38164a8866e9c07 0x1d6a703c301173d 0x1bea6c3cd871b12 0x25446844d899476) (w 0x38260ff81e89a13 0x382e4038b051005 0x34c61268d3104a5 0x382e3ff8e0b1001)) (q (w 0x382a706c3011941 0x2d42707c33106e6 0x9045934e11844a 0x385665187da9c27) (w 0x8f44b24e179212 0x24c12e8587083e 0x1b3a4b2c22707e2 0x200270cc6d30b4e)))) (q (q (q (w 0x328c5c74e1b9946 0x2c144764e0f9c1e 0x1daa582c6d10d9e 0x283419d4e1d8302) (w 0x381458282a50272 0x1c4705826b110a 0x314455a4e059c1e 0x382c70281810ed2)) (q (w 0x314670788851b36 0x366e11189d116a1 0x8945a64e05939e 0x2c1409c8e109c17) (w 0x381662889cf1c0a 0x160c61a8e130da5 0x31447028d9b044a 0x18ec6ec4c51939e))) (q (q (w 0x366e168861d134a 0x19bc2d3861d1069 0x366e28084af1b36 0x31446cd861d1bf5) (w 0x314630b85011c1e 0x29d66288d8114e9 0x21f44b28cd31609 0x29d470b8d810cde)) (q (w 0x334c3694b0598a2 0x2c14337887d12ca 0x314453a8e171b02 0x12bc30e806094eb) (w 0x185c6288a75160b 0xcf41af8d4694eb 0x24626cdc13b18a3 0x42630e810901a2))))) (q (q (q (q (w 0x3334343806718a1 0x2b2c702c7f50126 0x1ff4111833101da 0xbaa707c7f70ffe) (w 0x2e1a52cc1d714b2 0x384609c834118ce 0x383c47782a514b2 0x1ffc38e861d0212)) (q (w 0x2b2c1118e048213 0x41407e87f711de 0x29663ff87fd01d2 0x88c3fe81d71b35) (w 0x9840448d889597 0x3842565c2231596 0x23bc15282eb03ae 0x29661868a591596))) (q (q (w 0xd84282821711dd 0x42652c8108842f 0x2e3c08481750661 0x251c65182170e7a) (w 0x386c4848e1514ea 0x296658388ee8213 0x296454e8cd30fe9 0x2b2e1848ce494b3)) (q (w 0x87e628821f1a8d 0x6b252ccb8f14b1 0xd8419d82a50dc2 0x1d6c0ba873d0dc3) (w 0x1cf40978d7098a3 0x3144672c75b02ea 0xd0252cca7514b2 0x8a419e452f8a5e)))) (q (q (q (w 0x1c41358a0d18a3 0x6aa6a3c10914b2 0x35c619e833b054a 0x29641358d47141a) (w 0x4ec6a3c10900e2 0x1dc1078c189b13 0x1e1c1f686870b16 0x4e40d7861d153a)) (q (w 0x1c452c8d471b12 0x4e46014a9d8212 0x2a742578d470276 0x29d43708732953b) (w 0x296454e81810312 0x300e09987328dc3 0x300c399812f0d75 0x2a740c481810dc2))) (q (q (w 0x322c56646e194b2 0x2c841f688270136 0x28f403a838b142a 0x3f41758a771c12) (w 0x31c42c7872b0612 0x37ec1a1836106be 0x18746b8834118ce 0x140457d86d3054a)) (q (w 0x200453a810900e2 0x1b4a50ac6e110a6 0x2a7609d8a598272 0x200470e86e1142a) (w 0x35343ef46e18dc2 0x18fc3a98802942b 0x1f6c5c78d1b0cde 0x362c0a9475391de))))))) (q (q (q (q (q (q (w 0x53a601c0431a9e 0xc24008806d06ca 0x37c6018117060a 0x1d6c07e81750e7a) (w 0x1d4c0b68d8702fe 0x29d428087fd11de 0x2bec37088850212 0x1d4e0c9811686cb)) (q (w 0x185c6f64c0381be 0x30660da81b70372 0x322e30b89cf1b25 0x1f7c31f86171051) (w 0x143c2168c8b1a37 0x1b844428b050cde 0x35ea6a3c10915f6 0x1ccc3378d4d8b22))) (q (q (w 0x351c0c481810d76 0x4244428afb06ca 0x185c40143658dc2 0x1f6c3378d478c7e) (w 0x35b43ad4d89910a 0x1b845278d889adb 0x346a527c109110a 0x143c212842d083e)) (q (w 0x1b8402f8a4f00ce 0x293e3708b0506ca 0x1f7a52ec10914b9 0x306251fcc8b147e) (w 0x143c2168a3f0262 0x2974582807104d6 0x1b841b28d89149e 0x4d43994a3f8212)))) (q (q (q (w 0x1aec0988732949f 0x28fc0c48181149e 0x1b8408483651b12 0x18fc30b886886cb) (w 0x22143f5866f147f 0xd961b286e10212 0x87a370cc3b10f9 0x2fac2c181d70a6a)) (q (w 0xd0415389cf0446 0x351c3ed42a78446 0x297630b8d7a949f 0x19ba5f5c22714c5) (w 0x18743704c3b8212 0x162a645c05f0dc3 0x156c13081c90dd2 0x322c032805f00ce))) (q (q (w 0x1b02374c36515f6 0x1ffc09a8b01127e 0x19409d86e90fd2 0x1b061b2800d15f6) (w 0x1ba611282a50681 0xe3249fc9d710f9 0x30ea2ddc50f0b76 0x6ac1a0493f927e)) (q (w 0x322e60c8c3b835a 0x285268dc63f0fbd 0x351e30b8cd316ce 0x18743748061095e) (w 0x1b041b2893f1916 0x362e70c866e9b13 0x3645f088a310f9 0x1ffc6c48d8b1b37))))) (q (q (q (q (w 0x362e08486c1113a 0x35222ddc5bb0cdd 0x8945b3858b07da 0x30640d788dd095e) (w 0x2c146a34c198c3a 0x36246c58c190272 0x1cca360c3650d82 0x35b460cc1890302)) (q (w 0x35b60c086ba9a8f 0x351c1b082170a0a 0x1fd40c0875e842f 0x1ffc0c087689b13) (w 0x38161b08d709b17 0x35b2704c89d1b15 0x33966a38ce5025e 0x38226b6cd6d11dd))) (q (q (w 0x2972704c6c10212 0x3410b8a4f0302 0x35340c08a4e842f 0x351c10b8c8b1c0a) (w 0x322e0988d6c842f 0x351c10b8d4d826a 0xd9453a86c11c12 0x1b0602280b6842f)) (q (w 0xa9c51fca3f0fd5 0x28fc37486d2854f 0xd9453a893f054e 0x1b8433742a7842e) (w 0xd96153810900be 0x4241b28d9b0da5 0x42615382171002 0xa9c0848a9d147d)))) (q (q (q (w 0xdcc3b74109842e 0x21942d388050cde 0x1ef210bc10910d6 0x35c41a186e90f72) (w 0x85c57d80130cce 0xa9e084886b100a 0x37fc1b2c47909c9 0x42457d8013054e)) (q (w 0x1b5409d8217842e 0x4a153c10910d6 0x42415386d58272 0x169c5f042a7842e) (w 0xa9c3f7890910ca 0xa9e084880510d6 0x42409c813b0025 0x185c6ff4217842e))) (q (q (w 0x85e08482a7042e 0x85c153c1810edd 0x22ca084c109100a 0x262461542178112) (w 0x8940d683408dc3 0x2b942c247bd8dd2 0x89c1f88093083e 0x161650e83a687e3)) (q (w 0x1a44f282370c0d 0xa0c0eb825a927f 0x279411b8068943b 0x1bd637a8d7080d3) (w 0x33aa51fcafb0f79 0x1ffc51f87a9128e 0x29d661484948f53 0x1b3a54ecc511ae1)))))) (q (q (q (q (q (w 0x29dc2e34ae599d6 0x15f417581e90402 0xbb427284e701aa 0x2b9415283411496) (w 0x2a741a18afb00e2 0x1ea40848a3f128e 0x1ef41128a6283d3 0x28fe2fc87da8f53)) (q (w 0x298e3ed8db91005 0x20941f68d9715ad 0x273c33785af0b62 0x2b9254ec3751266) (w 0x1394273847707e6 0x7a41ba8933153a 0x16b44eb87f486eb 0x24ce40187ff147e))) (q (q (w 0x28fe3f485ad0fbd 0x257437f81930235 0x1a4c5fd826304de 0x33c1d383c71986) (w 0x1c843c380d508e6 0x20246c888230f0a 0x7e254ec5ad1042 0x1b3c23983a7078e)) (q (w 0x2a74409884d109e 0xd2c4d385f30b6a 0xbfc18084e5147e 0xd2c52582ed05fa) (w 0x139c1f983ed147e 0x37520fcc6d90cde 0xfb41f885810b1a 0xd2c33785ad1052)))) (q (q (q (w 0x273c0fc87ed10c6 0x1820fcc9331946 0xfb4476847714ea 0x1394273846507e6) (w 0x4240f4837503f2 0x2c6a0f4c1e9160a 0x2a2c2f041f98586 0x7a427282c393e6)) (q (w 0xd2419541e98212 0xfc65ca87f486eb 0xbaa0f4c61703d1 0xe9c2c98a770406) (w 0x8dc2be8da7037e 0x35423983410dc2 0x2c1c6b88c3b054a 0x1b646c084e509ce))) (q (q (w 0x34cc41e46e1939e 0x42437081e89267 0x273c0f48d810f52 0x7a4161810883d3) (w 0x36c20f4c61709ca 0x1cf2161cc290c7a 0x2eb2370c80709e6 0x1b4447688ef06ae)) (q (w 0x274409b81390dbe 0x368a3d4c9cf03d2 0x329c2d6878707da 0x36044e7877d0d9e) (w 0x1cf437089ca8d9f 0x36043ed8803100e 0x18de1ab8636934f 0x1d1c2d688a30e7d))))) (q (q (q (q (w 0x29ec4bf46378c6e 0x20b231bcd810c6e 0x18dc43385ad1146 0x3640988d9f134e) (w 0x273c4e88e170d9e 0x18de0f487a9160a 0x4e44f289d10355 0x42431b89cf03d2)) (q (w 0x19c02f86868d9f 0x195c09883668f53 0x274459981ab1516 0x1b3c2ca89e5127e) (w 0x7a408489cf0c6e 0x4cc67241e98c2e 0x112454746379a8e 0x187423d8bec8d9f))) (q (q (w 0x5fc6b6806b1aa2 0x351c0b68d870a02 0x1c45318d8a92ff 0x7a44bf89a7928e) (w 0x1db42fc87589397 0x25fc4e58a638302 0x251c0388d8b0b5e 0x257426c497f83d2)) (q (w 0xe3c1d382891397 0xe9a53ac0fd0ffa 0x1d9c6ad8bd51396 0xd642398a750302) (w 0x35c406e82450f26 0x5fc0b682a50c3a 0x37c07e800d0a02 0x269c122cd471b0e)))) (q (q (q (w 0x269e08481e912fe 0x272e3ac8db900e1 0x1db2271c3e109c5 0x9144d381811396) (w 0x251c6c5810912fe 0x351c6a6861703d2 0x6043fe424583d2 0x11463d497f8ece)) (q (w 0x22402d8d510176 0x16e142821700d6 0x5fc6a3897f0f7a 0x5b41228d870a02) (w 0x108205dc10903d2 0xea41f880910892 0x119423b8061092a 0x11245f8421789ca))) (q (q (w 0x85e5c78216934f 0x5b402d8d6d14c6 0x14040bf8d4712fe 0x2ec08482451b0e) (w 0x275c49c49cb83d2 0x2ec10b81811396 0x351c4bf805b1ada 0x5b46c3850102fe)) (q (w 0x2ee0f482450212 0x2ec23c82a901b9 0x16c6b680fd01be 0x361c122816d0212) (w 0x25fc6a3850102fe 0x7a46a38d4d03d2 0x7a623884a28177 0xbaa10bc3e1145d)))))))) (q (q (q (q (q (q (q (w 0xd2c1954245858a 0x2b5c1df89ce8553 0x272e00383ed13aa 0x27f448080071b25) (w 0x29d60a3865494c7 0x2bc5588ad90a2a 0x275c54984a3183e 0x298c04a83ed17e2)) (q (w 0x24c43c789fd0c2e 0x2c345774a639202 0x27f453bc3ed0b16 0x10e425184e715b2) (w 0x298c1f68a931522 0x298e3c789311202 0x2ad253dc147183d 0x216c4278853188a))) (q (q (w 0x2a76255878f1456 0x2b5e3b384ff1045 0x2b963b58e070e29 0x2bee3b484ff1049) (w 0x209a582c1790e41 0x3722586c76b09fe 0x2c6e12f82610406 0x1942531c61d14c5)) (q (w 0x13fc3c34b338b36 0x13fc4164bad8d76 0x13f435d4be18ee2 0x13f43b54c2991ba) (w 0x334c6144c2b906e 0x139a61dc90114c6 0x1ea42734c458276 0x24045318c3b07de)))) (q (q (q (w 0x13fc4144a638c3a 0xfec3b94c3b8eda 0x13042c24c518742 0x12742704c7b8976) (w 0x31ea672c78f094e 0x2e4a63dc4450986 0x14d42e24ceb84c6 0x186c5314d338a66)) (q (w 0xfbc52d84e694c7 0x353623b897894b7 0x35463ef84ff0eb1 0x35c637f84ff0de5) (w 0x1d626cdc3f309c1 0x1f1a3f0c7e109fa 0x13fe531875709fe 0x367e27f82f704d9))) (q (q (w 0x369e515849f155d 0xf0c5d680d10951 0x23241364bad9202 0x23260b6866d0cbe) (w 0x2e3449a831704d9 0x367c0b685c10afa 0xc5e3c784571ae2 0x89449a8c091409)) (q (w 0x354418b8583041e 0x144457d84ff1192 0x138427285151b3e 0x289c58643178f1e) (w 0x2bec32f831709ff 0x13fa18bc5f31b3e 0x17cc18b846d0f02 0x2bec56b89010cbe))))) (q (q (q (q (w 0xc5e3c78d9f0a22 0x2eb432b833314f5 0x1e3c228859513ca 0x19541a18b4e89ff) (w 0x19b432f86290be2 0x160c19986568cbf 0x2c342ad865e8cdb 0x2bec2728d9b09fe)) (q (w 0x14546cf816d0a22 0x2b5c6d3831717c2 0x186430789490f1e 0xc5e48085251876) (w 0x2c346b8889104d9 0xc5c2368781089a 0x144428a816d1b3e 0x2b5c30789491b4e))) (q (q (w 0x14aa18bc78f1202 0x34cc50d44ff81d6 0x2a7232fc78f19ca 0x106a464c61907c2) (w 0x232420dc4e1093a 0xc5c32f878f152a 0x241450d841a893b 0x144418b878f093a)) (q (w 0x13f43e4441b8f1e 0x1db224eca630eae 0x23264c2865f89fa 0x106c18b83291545) (w 0x128a20dc78f0a22 0x228c577846d0a62 0xc5c20d8439088a 0x11b445149358f1e)))) (q (q (q (w 0x106c49a89050946 0x197a49ac78f062e 0x197e47f8c3f0be6 0x232247fc3ef1889) (w 0x228c23286650bb2 0x273c29c851d062e 0x11144a5865f015e 0x24d418b878f0836)) (q (w 0x1c0427e86f28cbf 0x2bc30689ce8ccb 0x106c49a84450cbe 0x224232fc3170f1e) (w 0x30ac24e826d05ee 0x5b44a584470cca 0x111449a85470a2a 0x9b618b878f0836))) (q (q (w 0x1f8427e86a50ed9 0x48c24e8a630032 0x12744fd8a76893b 0xca432a84e70686) (w 0x128c32f826d0c02 0x111421c89351262 0x9b63c783170836 0x23d42bb85971455)) (q (w 0xc5e50784c11436 0x30a220dc61504d9 0x240452d8b211522 0xc7650b831c8873) (w 0xca445181e90871 0x1e3c20d89011262 0x11d455741e984da 0x12ec48284031456)))))) (q (q (q (q (q (w 0xca60db8e0284db 0xca220dc9b90b95 0x8140244329835e 0xe32024c5cb07b6) (w 0xbd444344398eea 0x13f62628514893b 0xe9a2a3c2231625 0x3bc295465f90a6)) (q (w 0x1e3e17686388ccb 0x16023f0c3bf13a9 0x1602448c5310a6a 0x7a433748c987fa) (w 0x23d64dd87c28cdf 0x1bc2480c9e30fdd 0x1c42498c17d02e6 0x3ac5354935959e))) (q (q (w 0x65c3ed871b0df2 0x25260f4816d032a 0x207a4a5c2f71195 0x278c43949b99b12) (w 0x1d6a502cbfb0fb2 0x285e39e871d02de 0x2a02389c1790e25 0x7a42854a2783d2)) (q (w 0x298e66e85c88a17 0x29ee3fa85ad0ffd 0x2002540c1e9194d 0x1432339c6730cee) (w 0x5cc389450d83d2 0x2a562298d028e27 0x1fd43af817d0dfd 0x1fd433e882a953b)))) (q (q (q (w 0x249c656880095af 0x1d0c0b98762924f 0x5923a1cd470ff2 0x3fc08c416583d2) (w 0x16542c94afb81be 0x2d3e1a48ce6961b 0x20025d6c0891ad9 0x1da25f0c67f0d06)) (q (w 0x3ac0b24c29950e 0x30ee6b587f49857 0x248c439867d100d 0x1c540c187329247) (w 0x201a389ca170e26 0x1ee250bc74f02e6 0x4fc04f4ca786e2 0x4fe0f48a66813f))) (q (q (w 0x59a456c1e31159 0xa245be416783d2 0x2d945c94a67850e 0x33961888120995b) (w 0x59a673c13f0df1 0x2dcc4034d038246 0xd0c5c146738ce6 0x22fa5b9c38904c6)) (q (w 0x73c3e94d5198ee 0x7a45554d6b90c2 0x35c604381669557 0x1bca535c1e914d5) (w 0xe320c3c733030e 0x30ec40f4b7396e6 0xa9e15388489877 0x1bda334c6690f95))))) (q (q (q (q (w 0x24c40c34d89959e 0x5a60f48168830f 0x143a24ac1e90929 0x7a40b5450f83d2) (w 0x12660f4849882d7 0x125a24dc1e90935 0x7a4207449783d2 0x10460f48410881f)) (q (w 0x104a206c1e90819 0x7a4495441383d2 0x226e0f4889a9257 0x28ea498c1e915a5) (w 0x7a45aa4a3b83d2 0xdde0f4837695a7 0x17da43cc1e910f1 0x7a42fc45f783d2))) (q (q (w 0x1c60f480708bf3 0x31fa54dc1e91535 0x7a44da4b5583d2 0x31fe0f48cc0936b) (w 0x30c2654c1e91951 0x7a45344c3183d2 0x22760f4889c94d3 0x2ea660c1e91b81)) (q (w 0x7a408440bb83d2 0x7a60f485ba8213 0xb940d6802904c1 0xa463245bb854a) (w 0x367e2e68a2e98cb 0x36c643886771005 0x2c426dcc4d3141d 0x283c2228a2f0c6a)))) (q (q (q (w 0x183c3068db9151a 0x2922546c44510ae 0x367c2884b118cc2 0x218a6d8cdb110ae) (w 0x18844d1860d1966 0x36c42128a8d1052 0x370609481669b73 0x1c346dc807b0ed9)) (q (w 0x2a344148db108ae 0x321418e8756951b 0x32e665c883c863b 0x11145538d33042d) (w 0x19dc3ff42178986 0x19dc3fe4aa790ce 0x119424a485f90be 0x36e607784989b63))) (q (q (w 0x25aa6e4c465092d 0xeb4209496b839e 0x20b433b87f49bab 0x3816232849a9c07) (w 0x38263b886770eb5 0x1032546c60b1519 0xeb424d4e0f87ba 0x384e07481689c23)) (q (w 0xf6a33bc6770e21 0x103a010c02d0042 0x385e2708e1587ba 0x126270dc02b03d5) (w 0x2c8c31c4e1d875a 0x96c68a825c9647 0x32ee65d87009a2b 0x54270fcbf30e95))))))) (q (q (q (q (q (q (w 0x9dc46a4e2180d6 0x3896534870c9c47 0x5a2713c0871135 0x2b02714c07b02ee) (w 0x1dc0b44ac18896 0x38b603b889a9c57 0x1f52717cbfb10e1 0x25bc3a54e318c36)) (q (w 0x38d65cf87ba9c67 0x20a271bc16d0715 0x2d9c4144e39959e 0x38f60ce80b49c77) (w 0x1db271fc2770e19 0x30b44344e418302 0x120406486bc985b 0x740f88b3e8d7b))) (q (q (w 0x94412780c100ae 0xe2c15b816902ce 0x168c594401d871a 0x7c62798c248183) (w 0x19ba594c0870039 0x16c43374b3f8b56 0x39067208802984b 0x5aa058c0b102b1)) (q (w 0x3602721c37d010e 0x5cc70f4e4597da 0x16a43374e1f8eda 0x390470f88469c8f) (w 0x1db270fc80310ae 0x200c70f870d02fa 0x1cb40bc876c9c3f 0x20e270fc8031c3e)))) (q (q (q (w 0x133c25d872d1492 0x2d9c42344cf8cce 0xfb44348829099e 0x1394091876d13e6) (w 0x122c2558e1f09c2 0x21ba267c4851c8a 0x12f439688470b1e 0x199c42b88931456)) (q (w 0x20a458b8c2c9c83 0x387c42b83ed07ce 0x30b6423865b0956 0x39265b385c510d1) (w 0xf54724857d0681 0xfb406d83a71052 0x360423d84df07ce 0x387c4238c2d1c8a))) (q (q (w 0x133c42b88810956 0x30b6076849687ab 0x3b45638af1092d 0x65c0ca870d0e5a) (w 0x12ac41c83d50a2e 0x215c440876d0cce 0xfec57e43d5899e 0x2bc642b8a2b0986)) (q (w 0x10844148b1719b1 0x12ac70f816900ee 0x2bc442388810cce 0x215c1fd83a7079a) (w 0x336607589a495e3 0x133c248876d15e2 0x2bf41fd88930e5a 0x12f21fdc3d510ae))))) (q (q (q (q (w 0xf5442b83fb07ce 0xfec24f8e4487f7 0x199c6b843d587aa 0x133c1ea8a3687f7) (w 0x11b452f83a687ab 0x211a25ec85709c2 0x21ec72084cf8a22 0x16543008576946f)) (q (w 0x109451b886913e6 0xf9c1d383dd081a 0x215c4e78d81097a 0xea433189410c32) (w 0xe9c23688a31052 0x18143284a3790ae 0x984140857d16f2 0x21c38687bb04be))) (q (q (w 0x3234016803300f6 0xc2c098876d0da2 0x139427083a90cc6 0x36044518d9b1052) (w 0x297e42b83a708da 0x1eea578c0871919 0xf744548c8d010e 0x390633184e10eda)) (q (w 0x28da722cb9f10d1 0x390427083dd14be 0xcc01683a91006 0x133a51bc4050786) (w 0x2ca2267c425085a 0x199c331826b1c3e 0x215440b87990cb6 0x3906529851a94bf)))) (q (q (q (w 0x24b2724c26b0039 0x1094206492d87a2 0x36f66de88009c97 0x230a726c1df1151) (w 0xd2727c2ed0cc2 0x13424c83a905c6 0x58c47787f51412 0x5dc4c481230272)) (q (w 0x97c11182850df6 0xc1c4028e4f04c2 0x251c3ff88b5037a 0x1c7407689090fb6) (w 0x1ff458d875b061a 0x58e4a389090fb6 0x12cc40283071635 0x24243ed87fd02c6))) (q (q (w 0xc3438e88b5128e 0x341404981ac82c7 0xc1e1528c6885c7 0x2cea58dc61b1729) (w 0xfc424c4b95970e 0x393e0bb871c98d3 0xbaa728c4b30931 0x333447782a5060e)) (q (w 0x22d44a381d71a0a 0x982729c9090fb6 0x104272ac13b1b56 0x2c6c37d8e578862) (w 0x1dc14088010fea 0x22a46e28a1d1ca6 0x24243ed866b044a 0x187445a894703ae)))))) (q (q (q (q (q (w 0x5841304b1b916a 0x88c1728c4b04b6 0x242462d87da82c3 0x242409d87da98b7) (w 0x2ce412088c49b8b 0x371410f8c5d0dea 0x88c62d8c4b000e 0x2c6c3fe88b5128e)) (q (w 0x1bea462c9090fb6 0x1dc046827f1b7a 0x1fdc5c3826104b6 0xa7c1528c4b035a) (w 0x2c6c3fe82eb0c3a 0x1ffc48487db118a 0x2c6e45a89470c36 0x23bc5c3c1390dd1))) (q (q (w 0x1f6c4628b1b03be 0x2c6e45a89471212 0x18441f88e511009 0x23bc080871d0c36) (w 0x3a430e87f7170e 0x1f6c20288c51636 0x2c6e45a89471212 0x8941838c6511dd)) (q (w 0x22d44a389090fb6 0x316e05d8804970f 0x88c04982e904c1 0x251c48487db170e) (w 0xba658d87f5116a 0xa940d682e71a09 0x2e1e09c81a885cf 0xb9c175834103be)))) (q (q (q (w 0xba44628b1b0fea 0x22d448487db128e 0x251c48487db044a 0x8244c388c285cf) (w 0x198409c8989071e 0x20142598a3505da 0x954186871d0c22 0xb8430e87f702c6)) (q (w 0x24243ed894705ce 0x31a445a861b0ffe 0x2014259875b01da 0x1fdc186871d0c22) (w 0xb9c45a861b0c3a 0xba405d87f885d3 0x201430d86610012 0xc3445a86110632))) (q (q (w 0x24243ed894705ce 0x23bc04a8c6885d3 0x3b40b184b305d2 0x184417087f7100a) (w 0x251c3ad861b0c3a 0xb9c186871d116a 0xb863fe8b9482c7 0x88c02f82df0681)) (q (w 0x22d4173894702c6 0x96216fc9090fb6 0xd0437a82dd1672 0x1ff409d82e1043e) (w 0xb7c5d38007116a 0x251c0b18223172e 0x58e48487db05ce 0x2d4210fc0631889))))) (q (q (q (q (w 0x1b3216ec5830b32 0x15942c242df88aa 0xe6c1d0844b0f66 0xb9e4cd896285c3) (w 0x1c2174c0cb0edd 0x299434e430d8506 0x250c546431980c2 0x217c4918a2f0986)) (q (w 0x19ca22ac8e90ce6 0x1b3622a88e9141e 0x115622a851111d1 0x1bea42fce0f09c1) (w 0x197420846778cee 0x115421286cd1c06 0x2a9c30689228823 0x32e403d8411075a))) (q (q (w 0x115c33b86cd1c06 0x3824474867308aa 0x3c0058c368823 0x10422bdc57b08ab) (w 0x3202208c9230c1e 0x1fe2339c38f0d06 0x19de5f088450d02 0x7140df81c30ce5)) (q (w 0x34cc63d8a0e8d9b 0x183c4948927088a 0x249a461c4110c32 0x197a462c929141e) (w 0x23a633b88fd0d02 0x248e43486811005 0x251e0de828d13d5 0x258e69984450d99)))) (q (q (q (w 0x262668f86831a45 0x172a4cdcb970b11 0x294251ac56b0406 0x1a0c3e14aa7852e) (w 0x3043394b1b8f96 0x306208865713ba 0xd9a59cc2970fd5 0x51c0d5822b128e)) (q (w 0x139c590858b14ee 0x365c1f6859d0caa 0x10fc4748aed0c02 0x144428a8cf9120a) (w 0x183420884050cee 0x8ae46288c313f6 0x5fc471831d02c9 0xea418e849a887f))) (q (q (w 0x1d5446248e98842 0x18e23aac4110456 0x2d4a187cc9b061e 0x172c1878673146a) (w 0x12420c88e8861f 0x33c00480d5061e 0x1844272846508f6 0x168c2b489c11a72)) (q (w 0x1dcc1f083a70882 0x1d544b188c30c16 0x8ac20888c5141e 0x5fc4c488e28093) (w 0x231430880490246 0x230c1158a0f1a72 0x249c26986768093 0x30e433e838e8457))))))))) (q (q (q (q (q (q (q (q (w 0x10664968048861f 0x230c3308611087d 0x1e6c26684e50246 0xf844b183a7090a) (w 0x66a21fc0490832 0x145c5298755828e 0x195421f8929088a 0xe9c24284e50916)) (q (w 0x10644b1804907c2 0x984038443f8822 0x19dc4828a2e918b 0x1241f0843f124e) (w 0x1d544d843e18822 0x241425187730a2e 0x19dc26b84cd09ce 0x104402488c3124e))) (q (q (w 0x2a7c23d443f87c2 0x230c2708b21090a 0xf8420884190092 0xc3a024c43f12c6) (w 0x2c840db81b50372 0x24a42228a9314b6 0x1261f0843f0092 0xf86397867d0e39)) (q (w 0x197c34087fd074d 0x1fac34087da8833 0x1dac340875a887f 0x1cac340871c8eab) (w 0x23a609188f89187 0x23e63fb8681106d 0x1d5446188e91622 0x10442618a2f1582)))) (q (q (q (w 0x145c0cc816d0a22 0x29c6ce49478092 0xe842d085c909ba 0x282c58a49638736) (w 0x229605388a49313 0x158e1d38563079a 0x1846f28b1107c1 0x122c242865506b6)) (q (w 0x26242d1830f0ac6 0x24945f489631456 0x10444828947124e 0x145c0cc816d0a22) (w 0xe8458b43e18092 0x10442888563920a 0x22944ae4947924e 0x31ec4a384dd079a))) (q (q (w 0x14442088905124e 0xf8402485170332 0x23e44748a48879b 0x367c20c87551186) (w 0xf3426184d3099a 0x144428b816d0332 0x104448280490cc2 0x10442ca80c0879b)) (q (w 0x24a402486771a22 0x111c33b40c1879a 0x12606080490892 0x1243fa8683103d) (w 0x104431a88cc8183 0xf8633b8929079b 0x19dc20885c1080d 0x2c5a26ec3e11252))))) (q (q (q (q (w 0xf8433b8411089e 0x1b6422d46358d9a 0x2f644e786770092 0x18d422d860b07fa) (w 0x19dc494804909ba 0x103a1f0c3e107a2 0xe9458b43fd80ee 0x13761f0844b0822)) (q (w 0x104231ac78107c1 0x137431a48a5920a 0x158c20844dd914a 0x18d63ba88f48ac7) (w 0xc3a452c3a90825 0xc3e0e281bf0386 0xf32474c41114e6 0x31c21e6c8e909ba))) (q (q (w 0x2a2c2b286570476 0x16544668d171242 0x158c26e82cd0b0a 0x173c546830f0822) (w 0x2182187c3e1079a 0x2a621e6c7ff0d02 0x3b46e444dd9b92 0x23e43aa84d71186)) (q (w 0x249c1f084ab0986 0x48c52487548ac7 0x230c47c866109ca 0xe8c63c816d09ae) (w 0x130c266822b0832 0x158c1f0830f124e 0x3b426e4563861e 0x12ac2b18a1f0eaa)))) (q (q (q (w 0x135c46184c311f2 0x8ac49384cd0832 0x8ae20883e1061e 0x1243fa8681104d) (w 0xf860cb8514861f 0x103220cc07b081d 0xf74306860f07e2 0x249c024865d09ce)) (q (w 0x8ac33b8511084a 0x1f0c37288f8899b 0x5b449386110c1e 0x48c33b822b0a2a) (w 0xcb2266c755099a 0x180c5d744dd852e 0x724454843e8ac7 0xbd416c852b00e2))) (q (q (w 0xc7449588c3010e 0x30040cc80a90eaa 0x5b428880490cc2 0x1f4c33b822b0a2a) (w 0x248c26686810c22 0x10fe493860f0c16 0xeb421f8e0f0ee5 0x183c30583cd11f2)) (q (w 0x197428884250c1a 0xf3633b89270456 0x10fe387867d0df5 0x1984492816d1a05) (w 0x133611589290a2a 0x13342c2ce1509cd 0x24a428884250cba 0x115c28844cd8456)))))) (q (q (q (q (q (w 0x2494266807b087e 0x10fe1e6822b1252 0x133638186830df5 0x18e41628bbb16fd) (w 0x168c2de85c10caa 0x1e0457680710c02 0x241422584511812 0x13ea33bc0770a22)) (q (w 0x71c2de86010f1e 0x34e40e48d1705be 0x1844307825f1636 0x133414286cd00ee) (w 0x238c043807100f6 0x1044115843f0cee 0x172a266c3cd0cc2 0x184421f46618ad2))) (q (q (w 0x19dc5fe8b1a8cef 0xe1a266c8e3099a 0x183c69c43878b2a 0x1fe2266c43f099a) (w 0x239433bcd8702f2 0xbc5e346cd91c6 0x183c1068121023e 0x184414483110086)) (q (w 0x326c5f747038ad6 0x310c36687030ce6 0x13340b6817f0e86 0x104421f83cd0456) (w 0xf341158736899b 0x104421f84cd120a 0x10fe212840e879b 0xb14266cbe30c71)))) (q (q (q (w 0x19ce30185110caa 0x124411873715ad 0x8ac1e6830f0182 0x1e40b340498822) (w 0x8ae024866e8183 0x2ab42ca844115d9 0xc3e3068d330c1e 0x33f21e6cca302c5)) (q (w 0xc4438e44118a6e 0x143c1c787f70962 0x274c17680490362 0x12453c80cb0c1e) (w 0x1124222817f084a 0xb141768343079a 0xc3c2088655099a 0x15ac23086388363))) (q (q (w 0x1046024850c861f 0x11066858bcf0f59 0xe1a230c27f1709 0xdbc33744b19046) (w 0x6c430887c70fea 0x15a431c44cd8092 0xc3c639838708ce 0x2eaa187c5951046)) (q (w 0x180c639856b0506 0x1eb44fd8441061e 0x18340d884cd1a16 0x1eb463b824c861f) (w 0x18fc13187df044a 0x12c4414820f161a 0x1f1c1b7860b13ca 0x18444fd86630fea))))) (q (q (q (q (w 0x6c6187860d0362 0x83c1128d510f59 0x5b428a8c3a861f 0x184418785828883) (w 0x199c0d888270fea 0x20a431f87df0cc6 0x1844598430f8c16 0x119e19c8b270caa)) (q (w 0x1f7a258c1791585 0x182c414863f08ce 0x199c3dc882688cf 0x81c100891c899b) (w 0x13343d68b990c72 0xd841ad8c730882 0x12423383430c9e 0x18fc3ef87f50362))) (q (q (w 0xc3c2ce860b1052 0x9343088c768403 0x83c11287ad04d6 0x20a431f87df0402) (w 0x6c441387f50c16 0x18344fd86630cce 0x9361128b728403 0x15ca187c02d1151)) (q (w 0x357c3fa4441840e 0x13360bc8d0c88cf 0x104a29bc1730e7d 0x8aa249c16b0926) (w 0x5f40b3456b879a 0x1c0e22485c88d9b 0x2f6a39bc61717e9 0x24f434e47558b86)))) (q (q (q (w 0x26bc12d8ae70a92 0x309440e478f844a 0xf408088de8f5b 0x230e09b80608f73) (w 0x2f40a480290231 0x20da0a4c037017e 0xd746ae48df915e 0x23964198bf291c7)) (q (w 0x542474c1370031 0x384c08c40a38146 0x1dc3b088b512e2 0x237e0e388de91eb) (w 0x80c05f87af1076 0x47c03580890622 0x25c4419810b036a 0x37c07287f70f92))) (q (q (w 0x23e60c9804311ea 0x237c05f83db1a25 0xc4410182091076 0xa401687af023e) (w 0x23d407288f9011a 0x64c3e489711066 0x2fa46fc7f70086 0x71a227c06f089e)) (q (w 0x284c0c980a301ca 0x113c3cd883b121a 0x12402181931066 0x28e46f84ab11d2) (w 0x1eba47ac22515cd 0x156c41a88f51c92 0x202c3c488310c5a 0x24344b881e90cc6))))))) (q (q (q (q (q (q (w 0x20cc037879b1076 0x124472882f116a 0x12ac03b80190fee 0x28c41b876111be) (w 0x28c69680be8147 0x10c472882f0326 0x1d8446f84ab0fee 0x20dc2d5801c8147)) (q (w 0x98c14082890f5e 0x1e2441880770146 0x12445a89711016 0x2d2a051c7610fee) (w 0x109405b806f0f36 0x22d44b888330a1e 0x10c472882f0326 0x98c05187f70092))) (q (q (w 0x24343058bb091bf 0x25c46538b9f0686 0x23d63fb80490032 0x1ebc46f812101be) (w 0x6f40c982810406 0x2f246fc8e90086 0x64c46f88f99a5a 0x1fdc02188e5105e)) (q (w 0x23e246fc0a30ec2 0x64c46f88370642 0x10c0de88e5105e 0xc8605187610fee) (w 0xbb41c4834302a5 0x64c45a89710242 0x23a43fb80490086 0xd246fc3210956)))) (q (q (q (w 0x1bc0da83a70796 0x80c0fe80b500d6 0x3940218193022a 0x1bc47d411581be) (w 0x1eba472c0b5041a 0xbc472828111ea 0x20dc08a811f0216 0x6f40c98833038e)) (q (w 0x12ac05188e90086 0x237c06f80e50642 0xe9c01883da8217 0x1ac037811f036a) (w 0x2f405b8203040e 0x237c07280df0216 0x20cc05183210956 0x54a051c0430326))) (q (q (w 0x230c00c80a311c6 0x55434e410b8326 0x28c471810b01c6 0x28e0c988c30032) (w 0x1432085c0490a15 0x31fc16c411592e2 0xc864b88b4a82ab 0x143612e8e1b04b5)) (q (w 0x12c2461cb8d0f61 0x24345cf48df84d6 0x23964b88b9e91c7 0xc9c0d98353194d) (w 0x3c40b241b38cfe 0xbcc17781b3024a 0x1c8c051874111ca 0x1e2441887f711be))))) (q (q (q (q (w 0x1f245d989711016 0x1ebc3b08cbb0cfe 0x146426b88e2824b 0x207439184470332) (w 0x32ec3b0808711be 0x49441780490fee 0x4963d787c912e2 0x1f243fb826b13c1)) (q (w 0x19ba092c1250f5e 0x36c15641b38c76 0x25c445789988a33 0x4943fb87af0f92) (w 0x135626a8a94824b 0x9d4138868d0c51 0x182c41d855b071a 0x20d441c89710186))) (q (q (w 0x169c33782d505b2 0x184c39b831b106a 0x12400c87c91072 0x247a061c7f7181e) (w 0x160a138c59b07ce 0x7ec18c468d93f6 0x6411288a904ba 0x103c603882e8633)) (q (w 0xf7418c80770dce 0x1a342ce89fb0b16 0x16a411282710f36 0x1c8c48681251066) (w 0x643fb87c905ea 0x8944fd8b4c8633 0xc6440e8019024a 0x169c4cc4319921a)))) (q (q (q (w 0x12418c89330cde 0x1f2417b85cf181e 0x180425143198fee 0x30a39bc5110caa) (w 0x78c68240c38632 0x30c4b8824c8633 0x4940248c0f0fee 0x28342c440c38032)) (q (w 0x1244b88a650c16 0x96c13187f7181e 0x30c0e48019044a 0x27ec5d448af824a) (w 0x64112825b0b6a 0x22bc09280c30392 0x30c486824c8187 0x4940248c0f0fee))) (q (q (w 0x194a061c9710032 0x2792092c35b14aa 0x20dc00c8653844a 0x14e44cc48af8186) (w 0x23965a587f691c7 0x35f2474c263181e 0x23d63108559121a 0x23743d880d912f1)) (q (w 0x2e0c01589df057e 0x160c2e089ed123a 0x25c447440d9844a 0x172a338c6710c42) (w 0x2b9c34e88f501b2 0x645e782250ce2 0x1fda06cc0c3106e 0x1f244b8826313c6)))))) (q (q (q (q (q (w 0x1fdc486896e8ce3 0x225246ec62112e2 0x30fc06c48e9832a 0x366457883d11c6) (w 0x22be06c86210c3d 0x2c8c31c8483105d 0x160c5cb8a550b7e 0x26bc131883316be)) (q (w 0x120e41d8837044a 0xf7440e894d081d 0x1dc2c58425082e 0x20dc68a825d0b96) (w 0x1fdc24182250186 0x36406180190f92 0x19c441d40d9915e 0x2e0c15f88c2882f))) (q (q (w 0x273c3c7860d082e 0x36411280c3106e 0xe2c3fb40d98032 0x341c1a182630092) (w 0x4945cd869d0b12 0x273c06c8bb312e2 0x30c41b85950032 0x8460618210824b)) (q (w 0x1244b88a0d1a1d 0x84220bc2630fee 0x84600c869d06b6 0x2ecc10884171a0d) (w 0x273c061883701b2 0x49600c81250442 0x1c0220bc2f71495 0x28e05184839472)))) (q (q (q (w 0x25c44178ca1114e 0x1f2417b80d90f5e 0x1d040928c3f0fee 0x115c44387008ce3) (w 0x7c4338478f92e2 0x30c41b878f105e 0x24cc41e80d90f5e 0x1fdc3e482f70092)) (q (w 0x26420f8c125187e 0x30fc0f8841b0092 0x2ecc4b8883b121a 0x494061883701b2) (w 0x273c30687f70092 0x1ebc5d987ac824b 0x31643a041f181b2 0x4dc57c441b89e6))) (q (q (w 0x109408a467186c2 0x20dc0f88445105e 0xfb40f841158186 0x45420d883c8f1f) (w 0x20bc3c785810b2a 0x20dc00c81f1088a 0x338a08ac1250186 0xd0c473870105be)) (q (w 0x20cc4b886570fee 0x20dc2ca87af1766 0xfb440e820f0186 0x24cc4f285950b02) (w 0x3640618837022a 0x81c1084115824a 0x279468b88cd0442 0x49406188371266))))) (q (q (q (q (w 0x2ecc092c66f0032 0xc820f8c11501b2 0x18343fb80d91766 0x98c0f885af106a) (w 0x1ebc06188370b96 0x2b820f8c11501b2 0x165465e422192e2 0x2ecc3fb890d0442)) (q (w 0x20ec2ac811501b2 0x30c41b81f10ac2 0x20d42d7812483e3 0x1ebc5d9811503e2) (w 0x315206cc04901b2 0x3645ef85ff135e 0x45606188370032 0x59c0b480f518ad))) (q (q (w 0x3644b88cda824b 0xd0c3fb8c0f0092 0x26da08ac11503e3 0x71c241422192e2) (w 0xb7e419897115c2 0x1c0413181c70b95 0xe9c2b68a39071a 0x20ec48682df0b42)) (q (w 0x1f244b885fb0bfa 0x36406188371066 0x1ebc3fb8c0f0092 0x8845ef4115822a) (w 0x20dc0248c0f0fee 0x1a7408a8bf50186 0x6f4108411581b2 0x243416f4115822a)))) (q (q (q (w 0x2ed42fe87af1076 0xd7c2d18a9708c2 0x30c41b87c9022a 0x303c024801901b2) (w 0x237441e40c38fee 0x1d0208acc0f0186 0x1f244b881150146 0x31c14e40a38fee)) (q (w 0x257c35881651236 0x20c464288f30872 0xc6c3e489710f12 0x20f402480d90b9e) (w 0x20ec60780190186 0x1d84391890d0fee 0x1c2051c83b0146 0x7c400c80a318aa))) (q (q (w 0x182c06c4019981e 0x22aa00cc0190147 0x28c47240c38b5e 0x25c4607801904c6) (w 0x35dc39c40198092 0x18d41c440a38dee 0x170c6068578818f 0x143a06cc60d0aae)) (q (w 0x16b433741158092 0x8462ca8ada83e3 0x562110c42f1535 0x130413640ab8156) (w 0x13845ee84e482b3 0x2c9c09d86d284db 0x296214ec1df0dea 0x1bd414ec29d0446)))))))) (q (q (q (q (q (q (q (w 0xd7c6b442df83be 0xb7e0eb82df06b6 0x27f43d883331869 0xb7c0eb88531896) (w 0x75c11b8bca83af 0x240c4e7858285bf 0x75c120823705be 0x77c37a41d783c2)) (q (w 0x4cc369424183ae 0x75c14e42df825e 0x39540ebc1df0482 0x8ec6b442418446) (w 0xa76162825b1732 0x3252190c91705d5 0xf743b5882710fa 0x8942c58077012a))) (q (q (w 0x106e4e788611152 0x20da230c17d0715 0x185c30d861d0836 0x90415286d303ae) (w 0xbac14e83208483 0x75e11281d70482 0x984632805f0da5 0x5cc0b2424183ae)) (q (w 0x1d243b58801079a 0x48c12081df05be 0x75c18380e90682 0x1dac0be88d48483) (w 0x98c38580491002 0x98412d85bb0112 0x75c1a1824105ca 0x98402f85ba8483)))) (q (q (q (w 0x90419c833d05ca 0x1f6a0ebc22503ae 0x1d32120c7ef05ee 0x2ff214ec80502e6) (w 0xb7e3ea876d1c3e 0xb960dd85a312ad 0x2b9a183c6671855 0x12cc6dc43218506)) (q (w 0x120e58b81b08837 0x20e22abc4af0a15 0x183443745618c32 0x15e607c85608adb) (w 0x16864e08ad913e5 0x23822ddc663049d 0x196c04385bb0646 0xcc61bd83308b77))) (q (q (w 0x296c0168b210369 0x6d64cb8bf107da 0x5922e1c663081d 0xd1417980810d3e) (w 0xe342078325068e 0x198c32d89090716 0x16ee13585ba8bf7 0x16ea34fc3ed0521)) (q (w 0x2ff441c45bb9212 0x16a420746b188ee 0x52c1638dac8deb 0xfc307811f0232) (w 0x124466c47238206 0x1d0470f8a468e83 0x11b41d387230e5a 0xf54091859b10ae))))) (q (q (q (q (w 0x215c51e83a68e83 0xbb41c488028f13 0xdc0a981210686 0x1e3e333865b0326) (w 0x198c3c7813f0e19 0x1cb46028c2c827f 0x1404232813f0f1f 0xf5441c8e1f0eda)) (q (w 0x1224663882907ba 0xf9c1d384731a12 0x215c6c08bed09ce 0x375c396413f90e2) (w 0x199c3868b2b032a 0x65c46847ad9c3e 0x4fc423876d0f5a 0xf9c41483a70912))) (q (q (w 0x25442738bed198e 0x4fe41c88571b02 0x139c4f983ed1499 0x106438647ad890e) (w 0x37b42dd87bb178a 0x15f41b187ed1006 0x194432a86710616 0x21a41ee8e1f0cc6)) (q (w 0x16ee1f6882913e6 0x16ea338c4af16cd 0xfb44348829085a 0x11cc368848713e6) (w 0xf543d6884709ce 0x4fc3c484e707e6 0x291a09fc4e50eda 0x2afa3c4c83901f2)))) (q (q (q (w 0x13845908a070c32 0x186c3c487d48f5b 0x1d042c589cf0f13 0x161c3d68655028e) (w 0x139c091876d1c3e 0x1eb62708b210da2 0x1e260918e1f0f11 0x187c3dc8a490e59)) (q (w 0x33923d7c8390cce 0x1f5464c872d007a 0x8e440187af0c22 0x19441a18363028e) (w 0x387c42b865b0caa 0x12243d6812307aa 0x1384503878908f6 0x139c590876d0da2))) (q (q (w 0x1e2601f811c807b 0xb243c48c2b0e59 0x183c4d286550c12 0x1d040a38143094a) (w 0x199c4e784bd0b02 0x48c3b683d51c3e 0x124459086d109ce 0x1864270803d08da)) (q (w 0xee451b403d807a 0xc1c39681030952 0x137c3b68619134a 0x12441ea8e1f0246) (w 0x98c2fd88028287 0x1db404387bb04ba 0x21a4267840f00ee 0x269456d82110afa)))))) (q (q (q (q (q (w 0x205c3cc86630c1e 0xf543f68e1f10aa 0x12441f6882907ba 0xf9c0a184e508da) (w 0x50e01e83ed1052 0xc1e098847709c9 0x2f5a0a1c1430da2 0xf843c784bd8326)) (q (w 0x1c3403d85c28bf7 0x20e441483d50bf6 0x11ec06780d508ca 0x1db4272813f073a) (w 0xf41ee83ed0286 0x21a435482108b87 0x170c2fdc425099e 0x20a41ea813f073a))) (q (q (w 0x4fe0a1803d07da 0x217a2e1c39d0bf5 0x183443185fb875a 0x32d456646a98cc6) (w 0x1c341f088470d52 0x198c32d85c30832 0x20a41ee83d51c3e 0x37b22e1c83907da)) (q (w 0x181438687bb196e 0x16ec20c8077010e 0x20a41ee86631c2e 0x215c1d3830b07da) (w 0xa246f645bb87ce 0x211c5458d171b32 0x1094267851110d2 0x1b442e1830b0b76)))) (q (q (q (w 0x4fc09884df0eda 0xf41f688290286 0x299c68b403d87aa 0x37cc21687eb1516) (w 0x144209fc42515ba 0x10c46f987eb162e 0x1f9c09f8db3085e 0x14943b9413f884a)) (q (w 0x50e1d083e712d2 0x2b640da8cab0ca9 0xe9c212813f0fbe 0x2d209fc7e70286) (w 0x23c01c89cb0502 0x32ac548851508c6 0x19544758147029a 0x2b6455884e713e6))) (q (q (w 0x1f9c0a183a707da 0x36845748d7a836b 0x23445158db70246 0x235c0cb8a4d0bea) (w 0x27cc32a84591802 0x50c1d386430cce 0x385a1eac1b50fce 0x116c53380391aa6)) (q (w 0x51c0a6851508b2 0x6d43ef813f0cc6 0x121c27288eb0916 0x1f9c0a183a707aa) (w 0x293422c414d837a 0x343c0a68dec88b3 0xf5424584590c0a 0x1f9c0a183a70616))))) (q (q (q (q (w 0x81c466414d836a 0x363c70643d59a2e 0x51c090848b9b6e 0x180424784e51bfe) (w 0x190c46b85f1090e 0x133e65582050406 0xe2c6db816d1ac5 0x133c31c8dff0b1e)) (q (w 0x199c32d85111be6 0x98c32188d70686 0x32ac10382050406 0x145c44c8df2840b) (w 0x12ac28481471af6 0x81632188d7040a 0x2c040c083fb00e1 0x35ec28b857d1be6))) (q (q (w 0x48c098814709c2 0x199c4e18509090a 0x190c46b81b50fbe 0xe9c09f814d040a) (w 0x36ca103c7e70286 0x76412f808d0dd6 0x35ec0c083fb00e2 0x235c333812311d6)) (q (w 0xe41fe80bc87f7 0x11cc1ee8b2b0efa 0xfec27284e70912 0x18fc65586430cc6) (w 0x8140da87df007a 0x1f9c0a183a7027e 0x53410385111be6 0x1c2103c03d0c7e)))) (q (q (q (w 0x1df42be8ca718ea 0x139c24384730ca2 0x81c0b6814709ca 0x32ac1ea87eb040a) (w 0x199c32d834311ae 0x1f9c0a183a70c86 0xf431f814d027e 0x1c46bc8e16829b)) (q (w 0x1f7c33186671602 0x1dc04388c4840b 0x15f410281fb081e 0x13846f68d7b07ba) (w 0x2be424386050262 0x1f7c0a686550cae 0x50c1d3813f036a 0x1f9c33186670616))) (q (q (w 0x36da09fc03d0c7e 0x184409087c11932 0x194456d86330c62 0x52c0a380411af6) (w 0x4fc1ce865b11d6 0x32ac32188d70686 0x1f02020c03d0c7e 0x4720a6cd1d1932)) (q (w 0x183c23d80d5019e 0xe6c023879b0622 0x18443e040cf873a 0x2b6c0678db7099a) (w 0x4fc1ce863f0fce 0x32ac32188d70686 0xf431f804109ca 0x64c24540419af6))))))) (q (q (q (q (w 0x37fc0ab815300e6 0x8162458dfe836b 0x1d4a020c0410cad 0x1bac5688db301d2) (w 0xf4454842078cce 0x3a43ef878907da 0xfc3338ad1040e 0x6040da812311d6)) (q (w 0x263201fc39b1af6 0xfc3ed41b5832a 0x18fc18581b51be6 0x10432785f1007a) (w 0xe7430482cf0592 0xfb4441403f827e 0x18fc10287da840f 0x81601f85f1007a))) (q (q (w 0x36cc3ed8277112d 0x37cc4c6819702da 0x37fc01f8db7040a 0x1fac09f86670cb6) (w 0x10401e863f0b2a 0x35ec4a487c0807f 0x28bc39b86110fbe 0x8161cd87e7131a)) (q (w 0x29f41d6860d0fd1 0x37cc6db860f1b42 0x4fc327803f040a 0xb2601e863f0082) (w 0xb3e1ce83ed1899 0xfc16782c90fbd 0x35ec01e863f027e 0x1fa42fd8da08593)))) (q (w 0xb24067860d0c1e 0x37cc16787df085a 0xfc3018ded040a 0xc2c3f386630c9e) (w 0x1042ca87eb027e 0x195401fc03d0c7e 0xe6c4498722840b 0x2c9873a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1116972981198831736),(12,14362787926),(14,1427397433564093841278444504224915328027844622),(16,8560262142083443318919),(30,76473487152512822338871410),(31,76473598085194787922722939),(32,76473487377708747901190267),(36,129),(37,1049431081818857606),(42,18943730260033700543557558457627852834),(45,4888625268034374978970069171839115),(48,14362820694),(52,9335137993064728445102),(56,11677450286),(79,198088844175441529287697637390),(81,3691784828681105426750080773521439),(85,56826044389951926367821961),(87,9298249016216001364175),(88,63173310847861194681909393),(93,74961887142613322904313953),(96,2287607951916737445905),(97,3800308532600855978026),(98,67128488540726146973396103713404551202),(99,614073271218727776875711004704),(101,1139547611097038878),(103,75264561522079068555911321),(108,571996610170284746407102693518),(112,64383048328715367900954771),(125,164713282278461703394526902259402869497866),(132,74962256289190918019350625),(133,53332488683552),(138,53332220182560),(146,8295668954719098372605554316255246),(159,76473487215579161315852411),(161,16980525261),(162,247603725590029681966163705866),(164,4381515510643743258064598974210183),(166,253199161279672280401584796204655762989081),(170,2287648496958975426575),(172,1139547060267851991),(176,564557181948514960797456326795),(177,524351),(178,279240771163602966),(179,279240771163602958),(180,279240771163570190),(181,279240221072211982),(191,15033565217),(194,85772108308513),(195,85771571175457),(200,109413622153383),(207,1121528813669064864),(211,27381252195),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,1139547611097399374),(217,576529479498580030),(218,123708548292761),(219,95117554827398),(220,99515601338502),(227,1085492868750647441),(229,132506251927697),(230,2089335797133173826439968242941962),(232,11031603344631304355874),(233,10846928735012546469894),(234,10847144907794660253702),(235,1080966727188471920),(242,119309226336310),(243,1035927981531660455),(244,2596450520792732915868402887098400),(245,1035927981128999046),(248,576527829425578046),(252,16980025523),(256,9335174016365329604686),(258,76473487161535965787406459),(259,13893181582),(264,1139547061408899284),(267,9187564042676491460815),(268,737845511161783546451987890214),(271,12550529163),(272,4464548963385379913745),(277,8188182590),(281,508960090381475872),(282,1026919682966642856),(284,1067478468093370536),(287,623978908407807981102010941588),(288,1116994966062047287),(289,130302598029450),(290,6973693518111768363158),(294,56523739003906202853113888),(310,115461204443282),(312,139101979762863),(316,2271877479334687806636249575604240),(328,15168258187),(330,544965794837422121),(333,11289668611578937106450),(334,1116978477548183583),(339,1117015860943790113),(340,4612235493320014774298),(342,1089971177462849682),(343,1089973376486105234),(348,21270163250965454503833656164096737346),(353,76170813065839330475040839),(356,42041744274387693278074965082003153031),(358,139104395927753),(366,9298176929481348169882),(367,1089971173032910862),(368,76473708761178724860797097),(369,62568515887658852229988495),(370,9335169526511208628397),(371,76473450448213247631392937),(372,1139543208419590174),(387,14429692051),(389,16979959965),(390,1085464828317253678),(391,896319141929336967),(394,136351858475160),(395,74962293173694961364369615),(396,1040445325121503367),(398,117659959230487),(400,1085494515534741673),(403,122406174417886809864421391),(404,1135039057291722886),(405,549472143847800858),(406,549471593488007194),(408,516151),(434,16308715667),(438,562985691509047338),(442,4501298320399321505818),(443,265729972281516054),(448,139104396001487),(450,76473708765682324487798937),(451,9335174030110702190792),(455,98967590600768),(460,1085497267132694729),(469,16617114724944771795730637837180223498),(472,12027736550504451858438),(482,1049465171377447046),(486,63),(487,1121521666641985696),(490,139104395853993),(491,134704738697353),(495,181424519471114),(496,123709554925713),(504,1035945575864393792),(511,123708816752781),(512,131951059410991),(513,9335169527060830519496),(515,139104932954329),(518,495439944778072134),(519,495439944778072078),(520,53332488618016),(521,495439394686681102),(523,4464404833902378016800),(524,4058644027621966602257),(525,544983388365709337),(540,614073271218727776875710906400),(542,1026937277300465809),(543,941312800562167822),(544,1117024664621465777),(545,1067478470241165512),(550,1026944424327389329),(551,72845344589573134576918664),(554,8412526041763293757582),(556,594276508710496062912792690845),(559,1080987069898670224),(560,38688024583653881299591185),(563,1117005969499996217),(565,1522279351851835410),(577,9335174030110702010446),(585,2231280483056645078669690939850766),(586,48384350765126),(587,48384350765078),(588,48384350666774),(589,47834259308566),(590,38688024552121536008626193),(593,1026944424327389391),(595,1085491219147604166),(600,4722659247085215539225),(606,65289410557456870878118033),(611,1139547061408899277),(616,8855486620551492485288),(618,123708548259985),(620,65288746528717261354746001),(622,4501523500381562552346),(625,115462614130842),(634,436896997308817433),(635,544988886527975456),(636,436881601528569878),(637,391843957598109727),(638,123709487841433),(639,4243016880121228550169),(642,846779546028187787),(645,576514084792107040),(646,8486322025807343861928),(647,576514084523606048),(652,1089987120515678387),(655,23757471843),(656,9335169523761154588851),(658,1859799),(660,102816753836205),(661,517946396499173398),(662,2535581007851665260734022372622370),(663,463043377573797680209449050126),(667,7600761162795520892959),(669,1026944423991419033),(671,37178786009237532424593446),(675,69520134529876093897367686),(677,819754099772031030),(679,128106460790951),(683,4722911471757045719072),(687,13282160193960348811304),(688,133056410042454),(689,139104932536501),(693,999534),(694,133056410091634),(696,1117024664621465800),(697,1117024664621465768),(698,1080992019110232232),(699,74962293209726508034818248),(700,8929264525865199591447),(701,8892357563210836279438),(706,693614821123940366),(708,8929070911221921120426),(711,4464548950739855573017),(712,16308740243),(713,132506990485680),(719,123708950970513),(720,1139543212178415823),(722,1135039063399170220),(729,14905473675745324285998),(732,16980516981),(742,9335174030109963845837),(744,806210858115325990),(749,1085497268072161425),(750,139104530112700),(752,136355885244596),(755,562985691509096496),(762,125359426314385),(763,12470512452569527910470),(764,70376462598203),(765,7748127963547710390351),(771,9335169527061702738093),(772,1117027414004367540),(794,136351656902713),(795,842258351462817825),(800,1751968433023369274),(803,309522188754829154913249329184),(806,4612235521359776063548),(809,1139543212044017839),(812,132506319446221),(815,1080980472493310064),(816,1121528812326690992),(818,4243142982560129671193),(820,1008906376451637281),(822,1139540463264948379),(823,70376932360254),(824,4464621025927757422624),(825,9335174030110500782261),(827,1008889881629548569),(834,117570471175457090184601610),(835,8486466158039661658246),(836,14499438098204019736582),(837,14315123789751604543522),(838,16712040618),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,549472143847866410),(843,14499591230488700059682),(844,14647165183078376472610),(845,1783493630414962746),(846,963869287847886934),(847,15168299147),(848,13892796555),(850,517946946456313882),(851,3837386685927263756335),(853,4169256928722756698144),(854,932325396946477102),(856,599226755274964923006987788302),(857,3219763),(858,14315123807345938333762),(859,282270278373146871828672757766),(861,80273610948638),(862,16617236416925606785221221818539524102),(863,3252579),(864,62871558931738411075223692),(865,122408351372412926619615298),(866,15052993570294320398402),(869,3187027),(870,2398355969803313881102),(871,132505043869835),(872,1089951383434608754),(873,1080944184179867760),(874,9150427318911669158008),(876,16175087821),(878,139104395894995),(879,702641815480746012),(880,1134992874514653248),(881,132506251952273),(882,391843406298734618),(883,508960089509019662),(884,842273747377537171),(885,3579024168757156331537),(886,396364600662482975),(890,508950743660183566),(897,1085497266461343889),(905,10470228001),(907,6309281903255759478798),(922,463919145969926223),(929,15033663521),(938,72846377854976078946623658),(953,133055269994698),(954,1116992773347090489),(956,819735405792378934),(958,837749804301860922),(960,1085492869623087313),(963,927821796849270862),(964,65289410679054060817121415),(965,1135006073687965820),(969,16242098381),(971,1026919683100868776),(973,1121521666105114777),(975,4612122903329330561056),(977,131955220668446),(978,819708462119526429),(979,9335169526510806311126),(980,8486466158036507517062),(984,102816284008602),(985,1085495068646342861),(986,38689795484596856615600145),(987,433330398336668531378723717152),(988,6752269527285920596103),(990,6899906538516784431238),(991,123615100291544634567647238),(1008,127007485706375),(1082,626472622208523645401456607376),(1083,95667176218673),(1084,508950743660183622),(1085,508960089509019718),(1086,131956832059503),(1087,60480119693379),(1088,1026940026280878283),(1089,113813011112078),(1090,131956831797359),(1091,4722659247634904252433),(1092,3800470679781707800623),(1093,9150621011627119288416),(1094,113813211979918),(1095,113813212225681),(1096,1876170),(1097,1026940026482163865),(1098,1085492869622661273),(1101,292751570045681678),(1102,576527830096863294),(1103,544971292731129894),(1104,752161617890566242),(1105,1720527),(1106,896276804288462862),(1108,102816082608270),(1110,1040428282691068039),(1112,94012136865822),(1113,1085463728873414798),(1114,1491007),(1115,134702725243055),(1116,1094477525801844870),(1117,1013423728900579470),(1118,396364601467789343),(1119,34156212980577554080808998),(1120,4464621033075656671270),(1123,139104596893867),(1124,124258841370826),(1125,4612122903329330626591),(1127,1085497268139466959),(1128,125359426371738),(1129,139104396001482),(1130,4722659249833994616863),(1131,851266649557827642),(1132,1085491219751624864),(1133,1139513522008596634),(1135,38689795484593007452479513),(1136,4722659249834732945440),(1139,355820107844632593),(1140,1085492869622636697),(1141,86322065752122),(1142,1134987379708313724),(1143,80273610948672),(1144,1008886590141939808),(1145,4612230989720588820512),(1147,1026944423991443609),(1150,1013426478417297472),(1151,13893066891),(1152,74960263297668294092652576),(1153,1094477526070542490),(1154,2072805),(1155,9335065930524431892640),(1156,516155),(1157,963870386218524806),(1159,9150593984536427307062),(1160,4169243410226689130510),(1161,1117015865104793657),(1162,563016481593065532),(1164,10336002195),(1165,252231819058208793),(1166,102816149790886),(1174,14564319433),(1175,1085492869623111840),(1176,563013182722416702),(1178,623965305704486133936987299866),(1179,1040432130981970062),(1180,126457662529566),(1181,1134992872366907451),(1183,76473708765689471380701358),(1184,8929061886975671803965),(1185,14362976371),(1186,113261375512640),(1189,37783396411907901363773471),(1191,3210012709596625575950),(1193,842269899086766219),(1194,4058499894839288782862),(1195,9150670557827942449320),(1196,1035930179346415643),(1197,846779546565255338),(1199,117269494144196338226946082),(1200,122105197422654854925770786),(1202,1135039061385666699),(1203,851283146058317978),(1204,16980394189),(1205,31133049881313591041581081),(1206,1040445877024571527),(1208,14362001441),(1209,136351858475181),(1210,1035929631336022183),(1211,68916704763853643288092822),(1212,14094393491),(1213,1026944424595849423),(1214,1026938926702100680),(1215,15368724513),(1216,968387732895285383),(1217,65289669010057027776749704),(1218,7651246166),(1219,1085495068646301872),(1221,6309281903255692296206),(1222,15101141152),(1223,6530723931569323991072),(1225,8892375592454631850127),(1226,1135043453391888414),(1227,13960339654),(1229,8929070911222122463402),(1230,38690090632502035968614432),(1231,16711041110),(1232,136355750281302),(1233,8053997654),(1234,7651115062),(1235,132505043869838),(1236,9150404801458388541468),(1237,4464503913093844484121),(1238,53199193063047703353057306),(1241,6530723898583773839392),(1242,70377133686843),(1244,123159127375905),(1245,136349642858551),(1246,16980074669),(1247,4722911482202070376473),(1248,1085492868750647503),(1250,14430060743),(1251,33249260347934903093248014),(1252,118211393175694),(1253,8929156479064548163719),(1254,113257751429198),(1255,16242229475),(1256,15167873163),(1258,13893157006),(1259,1695898),(1260,14430150858),(1261,72846488503903778604712080),(1262,16980476085),(1263,15167774859),(1264,463901001410535438),(1265,544971292731113504),(1266,139104396001450),(1267,3210089283434741751825),(1268,103915594293390),(1269,932356185352691847),(1270,102816149790862),(1271,517946396499173414),(1272,102816485294234),(1273,16980541681),(1274,66524279136286),(1275,96218677321870),(1276,4501523521823851372599),(1277,2040035),(1278,1859767),(1279,16309199050),(1280,1049465169229701254),(1281,118211057508499),(1282,76171477040473068213239840),(1283,1103514963975757970),(1284,1085481323139809415),(1287,132506252411087),(1288,14094557338),(1290,1089984372004577358),(1291,1134992876326101023),(1292,9335079446271116304584),(1293,8412728726839155613899),(1294,1085468127255675049),(1296,133605092835482),(1297,1040449725315760270),(1298,702630265642000443),(1299,68727060938811),(1300,1080963428250878096),(1301,1026944424662982860),(1302,851282596235452572),(1303,1121521666642092236),(1304,4612235524110098907218),(1305,139100771664029),(1309,508960090112655377),(1310,1679514),(1311,1035941176476033082),(1312,553978492321464352),(1313,6715263390866586460175),(1314,6715398548333900587023),(1315,553960348433203222),(1317,4464404833902378024992),(1319,102266863312960),(1320,391843957598208031),(1321,1026944424662892697),(1323,139104597008565),(1325,13960339595),(1326,102266863312926),(1327,599200157689443801897040732191),(1328,139103389212877),(1329,72846488431801645016768544),(1330,139104932552885),(1331,8892168412026620747834),(1332,2914864804417272725521),(1333,2914878315216154837009),(1334,927841586246377526),(1335,1089975025887764626),(1336,8855450582408893153424),(1337,9335169527061703065817),(1338,1139544856949137563),(1339,73753330451575089172799643),(1341,126457662529600),(1342,436896997308620825),(1343,53199119357155448965939336),(1344,70376932360251),(1345,38690090632502035968426009),(1346,1654811),(1347,544997684231815238),(1348,4464621029227030503494),(1349,16980517045),(1351,114363102011531),(1352,114363102478471),(1357,544988887132012576),(1358,113259361976353),(1360,103366643802266),(1361,1089990421198266570),(1362,123617277192009961460531234),(1363,4243142982560129671199),(1364,115461406023859),(1365,247715023881977881),(1366,1035945575999725773),(1367,1720525),(1368,14564368591),(1369,57128423418805974448898184),(1370,544999334170386520),(1371,4611978784841914384401),(1372,4169428084752130891850),(1373,139104530301141),(1374,8929066404872709161106),(1378,614427),(1379,3210012709046534217745),(1380,252231819058208790),(1381,65288746528713412862705809),(1383,2914864804417272758289),(1384,3578947591070816616470),(1385,563016481593212990),(1386,7933036814229268979851),(1388,16443416783),(1389,1139547061408858324),(1391,123708816728209),(1393,12507189738243388162054),(1394,72541157532047450380173342),(1395,1040428282691272873),(1396,3210026236888182112281),(1397,3210012722241076453390),(1398,9335174027361922941128),(1399,1135039062660997324),(1400,4058639521273291857951),(1401,133055269953741),(1402,544983389170819097),(1403,698105774689484831),(1404,139102516641946),(1405,65289927079803932852248712),(1406,1139547061408858329),(1407,569517707961641409315949715604),(1408,792729753094414482),(1409,38690090848697359949897753),(1410,7600743148397011410975),(1411,1532043),(1412,123616834470152191827386402),(1413,103366643826845),(1414,139104395796656),(1415,133604220297363),(1417,8486322025257252274310),(1419,1139543212178481356),(1420,9150634522432981614804),(1422,1040445326933483655),(1423,896312544523829383),(1424,1654931),(1425,75264635367613705234423992),(1426,1085463728604979342),(1427,103366643761299),(1428,1427397433564357515080079265389242974428463135),(1429,61661120465599488792330378),(1430,127005807755318),(1431,968388282986668167),(1432,1103514961828012178),(1433,16980541645),(1434,73146727214986083770294298),(1435,9298001282498743730330),(1436,8855274888140710928435),(1437,8412557571358597644445),(1438,98416425255046),(1439,576527830096527407),(1440,8929066404873044705419),(1441,752135226322731030),(1442,788210208669253766),(1443,4169459592354651783182),(1444,4722659249284238778385),(1446,15168299178),(1447,4722659249284775673885),(1450,544988887400448032),(1451,8486511180284925698087),(1452,1094500067468443802),(1453,6973707030560253272199),(1454,9335169526511208620205),(1455,15168282794),(1456,62266542547501257544957978),(1457,79170139185167),(1458,113259361722383),(1459,508960090113040416),(1460,2914864812663677116438),(1461,34156212980569307139530766),(1462,927843788289327131),(1463,1080966175620202523),(1464,132506319282349),(1466,927803650880184367),(1467,113253993013263),(1468,1089970077414260850),(1469,98967590600734),(1470,837768498281513018),(1472,133606769811486),(1475,842264949942206598),(1476,950316152130297935),(1477,102816619511955),(1478,842269899086971035),(1479,100611824230464),(1480,111063292403859),(1481,4058576456583313965070),(1483,102816753819818),(1484,101716571013289),(1486,96218878623886),(1487,508942495779250208),(1488,139103389049005),(1489,139103388950701),(1490,842269349196808334),(1492,1135039062660751530),(1493,139104396050608),(1494,52895891710510119625957409),(1499,7600878270131204579382),(1500,1139513522210095274),(1502,124258371461295),(1503,1040445325188653191),(1504,792729753027223687),(1505,56523923687580200839815198),(1506,788223404620783751),(1508,1085466478122491934),(1510,1035941169831927838),(1511,132506319184045),(1512,13557276811),(1513,1286283),(1514,1085466478122246174),(1519,139104597450940),(1522,1085492869623120084),(1523,9150422813659485626426),(1525,15168037003),(1526,14094393501),(1527,139104596959389),(1528,13960339598),(1529,1026944420635943057),(1531,138550948356126),(1532,83568655515672),(1533,562985691509030944),(1534,391843406298734606),(1535,36574175502955780592230438),(1536,1080981022584717456),(1537,55616380669045303061651592),(1539,15101263953),(1541,15503081502),(1542,128104850071694),(1544,8855364996965891448886),(1545,8412728725739174199456),(1546,544999334170386488),(1547,927841582420713487),(1548,85768417058849),(1549,15235178663),(1550,9298167905236373741599),(1551,102265051635847),(1552,8412728726289198088337),(1553,123708951093393),(1555,16175112368),(1556,8486047271590289784862),(1559,9298276032309361516649),(1560,292759816382890001),(1561,1035945575999725768),(1564,1116991675178483832),(1565,1008919576698273825),(1566,1035945575932084363),(1568,96768768712870),(1569,139104395567261),(1571,76171477310752275358351477),(1572,124806650757288),(1573,8412557571359201657000),(1575,9150404784419448447030),(1576,133056813514957),(1577,616567892894588976283856076968),(1578,103366643810479),(1579,123615100178952994481725446),(1580,13557522589),(1581,74961887142613322904117312),(1583,788223404419457159),(1584,133054464450730),(1585,127001982623774),(1587,1139513522210095258),(1589,37783433413509929845137437),(1590,846779546565165203),(1591,846779546028318867),(1592,1026919682631098536),(1593,927840490828922958),(1595,8486430115490425069607),(1598,963853886832238615),(1600,1008905284121591904),(1601,963872585039691799),(1602,963870386016215063),(1603,1035926881885814886),(1604,614087779435331775747003375647),(1605,5792975772962337333281),(1606,4058639521273291726862),(1607,3800421135787424604191),(1608,355810211233259542),(1609,549472143847866394),(1611,36573806464468972835561497),(1614,8265069139324829949967),(1615,355810761995763743),(1616,544999333096521784),(1618,516143),(1619,4722875425365692899360),(1620,5839020054),(1621,1139514620849135674),(1622,62264992867878327208501290),(1623,1035911484024561697),(1624,9150688561780017922200),(1625,463918595744325646),(1626,74962330049162661013184601),(1631,139100771704989),(1632,14361845782),(1633,123315045737123898500644930),(1634,33247747701406211737231398),(1635,13893066909),(1636,114363102257297),(1637,1040445877024596103),(1638,932341341543014539),(1639,96768768483467),(1640,932341891634380939),(1641,1695891),(1642,932345739992227975),(1643,13960339591),(1646,797205857883873312),(1647,132506252337287),(1648,4612230989720387510304),(1651,460557220002388177728395755551),(1652,562985691509096480),(1653,6530642833789474390030),(1654,76169041809058652980764698),(1655,115462278193299),(1656,96768768655375),(1657,15839371434),(1658,16174915754),(1659,842269348726972551),(1660,1035951623716331725),(1661,1121528813870096557),(1663,3210089283435748392991),(1664,125359426371611),(1665,698092029250625550),(1666,932341341542989959),(1667,1139543212379472041),(1669,126457662529583),(1671,16980517052),(1672,1121528812259319953),(1674,8597218666330316988586),(1675,139104395854000),(1676,72542264228618128427761696),(1677,927843786075037774),(1678,824254950418817166),(1679,6715006691184377847834),(1680,819702965232467994),(1682,1139541007517220880),(1683,7600878261333567856672),(1684,131955220668463),(1685,1085481872895901865),(1687,1139543212379414673),(1688,62263849169744107881709606),(1689,16175112400),(1690,123314123386407213708361757),(1691,74960116007446329566691358),(1693,62264992764290038153609247),(1694,3209999211442194341917),(1695,7651246110),(1696,9297451779564207603742),(1697,436884901741330463),(1698,846779545893945483),(1699,10469777441),(1700,927844337978490958),(1701,20771215915288153484462613428554760226),(1702,14429937811),(1703,9334831712004035788945),(1706,55617266144289887205113992),(1707,3800385093794521276447),(1708,4464580493531110973495),(1709,851283145185796126),(1711,9150512902143969075257),(1712,74960116241692341310070841),(1714,2914864813214439653390),(1715,4722659249833994739744),(1716,1080962878159519856),(1717,8855473083357954695207),(1718,657601420891791393),(1719,102262836715584),(1720,2914864812663677116442),(1721,36573806509518714615291935),(1722,614090803521065507914061922360),(1724,927843781712404495),(1725,133053390217246),(1727,9297996781647895527547),(1728,138554706968699),(1729,68311761788262374055395342),(1730,111611772813446),(1731,10201341985),(1732,450653698544249363225538453530),(1733,126450683093025),(1734,26297051441430848226975769),(1736,9298086840441269624910),(1737,1017927327722881162),(1738,131953677680751),(1741,1720459),(1744,1089988770051088470),(1745,1017924576259162246),(1746,9297969755651815989363),(1747,125359426838743),(1748,1135024762096869462),(1749,10335936651),(1751,698125016478736426),(1752,116004383023174),(1753,1089973374069727248),(1754,837753101829955608),(1755,1089973374606598168),(1757,1080949682677350433),(1759,4169428079254035619857),(1760,2287661995112265916430),(1761,9298240007367478976682),(1763,842273747645841542),(1765,9297843626821280489496),(1766,1035951073422860384),(1767,1135033563760001135),(1768,8486150853280932290575),(1769,1089982169760186482),(1770,4058747614811778531342),(1772,9298167937122211668057),(1773,1135039055748030576),(1774,1135043461780562040),(1775,8707800065326412341423),(1776,16309215434),(1777,680086977596620831),(1779,1080990366889271354),(1780,1080990369439408224),(1781,74961665921321318558793817),(1782,8929061900173704495227),(1783,1035930177131929702),(1784,1089997566144110694),(1785,1089994267609227360),(1786,1695771),(1787,1080966173405634672),(1788,1090003063702249584),(1789,9150666047630171045977),(1790,1116994970424639603),(1791,1117025760978100344),(1792,1117024664419237999),(1794,116004315774998),(1795,4464621008332886638617),(1797,124258707005615),(1800,463918595878543382),(1802,914291202865094670),(1803,945816400256688142),(1804,8855473063568490938479),(1806,463919145969901590),(1807,16241279009),(1808,5903665253400882323595),(1809,38689795484595755224915985),(1810,599206504549843646964813783062),(1811,2914878323462559227926),(1812,2914864803867114258449),(1813,644048833722179606),(1814,644050482989621270),(1815,76171255373299409037426720),(1816,133056410042422),(1817,599210131733288488112186916896),(1818,73146432067095200283426848),(1819,5940428088225068187696),(1820,599225242899971096030614863889),(1821,73147612658715919842476064),(1822,554650336091982184703358763144),(1823,8928872712701510950961),(1824,8412728721890614706329),(1825,355810211166109718),(1826,73148867037286541061120032),(1827,576527830096666686),(1829,941312800562167878),(1830,842273747377438855),(1831,684582329947250705),(1835,4169459600052776476686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0416486e51b41 0x23ac0a581470f72 0x60465587e70246 0x190c46b81b51be6) (w 0x110422f80208297 0x186412d8035178a 0x1df40ec81030772 0x2d9c2558cb508ee)) (q (w 0x15f43ef8ca700e2 0x139427380cf07da 0x6d46f981810296 0xd0c46b8cab008e) (w 0x190c333865b040a 0x16543f5813f0fce 0x8601e863f0082 0x196c3078a831bfd))) (q (q (w 0x11e6db81790cce 0x4fe0bc865b11a9 0x5a432d80770299 0x36cc09f826b00e2) (w 0x5e40238c831c46 0x196c1a188d71956 0x16543f586430cce 0x36dc01e863f0082)) (q (w 0x35ec01f86550042 0xf60ca85168043 0x198c333865b1651 0x9740fd88a8807f) (w 0x17443ea4041844a 0x4fe17a891a808f 0x29608e80a50235 0x14ba08dc12f029d)))) (q (q (q (w 0x9ac33186671a06 0x196c2e989be8297 0x2c605980b0829b 0x388a0dac4af0a1d) (w 0x5a2102c68102fa 0x9fc3cb42c986fa 0xa7c50e825b059f 0xff6442866e87f7)) (q (w 0x361c39286770ec5 0x1cc431d872c8883 0x2b7c0cb83ce88bf 0x1dac135875a879f) (w 0x21b413588068917 0x133e5ba8826899b 0x38821f5c3eb0b0d 0x5b43a1817f0266))) (q (q (w 0x14be04387688a13 0x160a2c3c97f1081 0xcc40b545bb844a 0x170e00387a882d7) (w 0x174603289370f51 0xfe621183f90841 0x174e30e8cb10ca9 0x1c2302c3cd0cdd)) (q (w 0x2c143af4631973e 0x1c8e703882a8d53 0x1b42392c3331719 0x262c55e47378276) (w 0x2541de83f88e83 0x1cde09c873687f3 0x27a3a9c6010ca9 0x11b4272409f80f6))))) (q (q (q (q (w 0x199c32d899c8f1f 0x77418482ea8f53 0x199c56747ad8202 0x8e629a82388f5f) (w 0x2c2a3e4c4af1941 0x5c437d485f86c2 0x225e0c3873d0eb6 0x241438988998bea)) (q (w 0x1ece1d087b2914f 0x329a086c10d0ced 0xde406146778d02 0x22ae1b98ae88187) (w 0x3702457c5b115e1 0x16a472b48c39212 0x23062d388c0918b 0x22fa05dc67b0175))) (q (q (w 0x34cc2bb437186e2 0xdf61be824e8aef 0xc5a33dc67f0a1d 0x16bc4e34317888a) (w 0xb9e0df82e68cff 0x316a170c3a305c1 0x68c0a248bf8092 0x5260c98148828b)) (q (w 0x33a340c68111bd 0x17c2e840cf837e 0x18b633c862c8ba3 0x2da2466cca51a61) (w 0xe5435e48d586f6 0x4961bd81248d7b 0x7a21bdc39d08b1 0x64c02d41e98d06)))) (q (q (q (w 0x1562d6805480b7 0x19ba00ec3730039 0x1241c541938cfa 0x2ee31080ba86e7) (w 0x22721b8c5ab06e1 0xde433f44598cf2 0x19fe0be8a6a8cfb 0x23322e8c0070ba1)) (q (w 0x130c0ac46838b56 0xdee1d0837a82b3 0x16a3d7c17d0f5d 0x58c115405b826a) (w 0xb7611282dc919b 0x20b246bc08700e1 0x15f427048dd99fe 0x238e37287d691bf))) (q (q (w 0x23961af835b1891 0x33c247ac9f50ead 0x1e41be48f984c6 0x10f4597437d84d2) (w 0x220c221841e91f7 0x110e1ee8e4a883f 0x9ee34c86af04f5 0x145c482844b162d)) (q (w 0x1da45e688c08897 0x1a663b0876f0ed6 0x1f8a357c0870ee1 0x1cea441c84b0c7a) (w 0x13ce27984e711d6 0x54a486c1f90f2d 0xc043f7423f847e 0x48c6b849178e36)))))) (q (q (q (q (q (w 0x87610e850c9237 0x26248fc2330fe9 0x3242490c009001a 0xa9c402492381d6) (w 0x249647a876e854f 0x1dba120c2410f81 0x9dc379492795ca 0x224c57d49298ed6)) (q (w 0xf3449286aa9257 0x32743b149338eb6 0x209c3918720927b 0x1dac13589328e47) (w 0x1dac04388269267 0x37607f80dc928f 0x24ec39d83570fe1 0x25262ff8bee9277))) (q (q (w 0x2192167c283059d 0x9824a6c82b0b5a 0x27fc25142e385c6 0x19f24a8c99707da) (w 0x107c038820f00ee 0xe842c08bbd0b16 0x8e42c5495d87c6 0x130428842398b02)) (q (w 0x63428749638aee 0x20042d387fe831b 0x21b42d3886692df 0x1f4407c876892ff) (w 0x12640778db69313 0xd9a077c4ab0f36 0x18fc3ea4991858a 0x1e4c07749978f82)))) (q (q (q (w 0x28541d680ef932e 0x1844307801907da 0x37b24ccc60d1be2 0x26be0e281bf0386) (w 0x183c00c83ad01de 0x3be3068df10c22 0x26bc4cc860f1545 0x26640778a149333)) (q (w 0x36045e9802081df 0x50e0a18d808043 0x18fc39d81890fb5 0x19524ccc0211c3e) (w 0x13424d8cd810c06 0x360450a81b107da 0x6c630681bd01de 0xe2a1c3c569070d))) (q (q (w 0x14f428f86d71612 0xeb433186670cb6 0x13463cc88551006 0x3a424d85d70a79) (w 0x134427a8db7023a 0xe1c6fc857507b2 0x18e42ac81b1075a 0x26c41a182cb058a)) (q (w 0x6f44d786631332 0x18444cb86030562 0x37c44fd80ef1b02 0x6c63078da10c1a) (w 0x37cc2b1867318a5 0x6f4301860d0362 0xd9a0d8c0ef1b02 0xe9c57687530b3a))))) (q (q (q (q (w 0x840a189af1b02 0x231c2c143878362 0x273c6f6859d0c5e 0x36041c385670ade) (w 0x8dc32b43878362 0x36040d88ded0b3a 0x10346038df287b3 0xeb41ee86631572)) (q (w 0x200a268c3ed142a 0x1a3227ac7db0c7e 0x36046f6859d07b2 0x18cc32a43d98362) (w 0x360401081bb1322 0x13443b943d987b2 0x183c3008df11b42 0xe1c1ec86390c1a))) (q (q (w 0x3be0778d811bf2 0x2bb42c98a2d0cad 0x840d880ef0b2a 0x3be6c089af0286) (w 0x1fd20d8c6630a81 0x1c421c3c801085a 0x3ba1ecc6f90c7a 0x2edc4c440ef8c16)) (q (w 0x2f3424b8495117a 0x156c31644d1892a 0x143c2158cc28a7b 0x8b40a2442b8a16) (w 0x142e649869500ae 0x150613e828116f5 0x23422b1c3610e25 0x2e6408b4567826e)))) (q (q (q (w 0x1ec406980cd065e 0x27b40468bc30c6e 0x1d8c0b685410086 0x17d22b4c54118aa) (w 0x15a62b4856f8ece 0x5b438987670acd 0x15bc3a145758882 0x6f42b445938aea)) (q (w 0x37c08d45698aea 0x45c0178cf68237 0x22c45938b970d76 0x1414055831b048e) (w 0x356c62a80e31ab6 0x23401b8a7e8157 0x15045bd8c6f0d76 0x164c6ad85050156))) (q (q (w 0x2ae0b685750ad2 0x111c226845706f5 0xdee56f8c131456 0x213a10bc2170a21) (w 0xb1c08c45418b4e 0x5cc1c642c7823e 0x1cac12686308ad3 0x1f1a2bac0490e3a)) (q (w 0x164e0b280f91b12 0xb9e2ca8abb05cd 0x175e3e1817d0ded 0x30a2300c2831a0d) (w 0x18b63b5876f179a 0x18be3b581730e91 0x1fd2318c7b31455 0x331434546338d52))))))) (q (q (q (q (q (q (w 0x18de17782f312be 0x19861d389c10cc1 0x1442324c6750c91 0x19ce3fc880702b2) (w 0x19d6558892d074d 0x19ba354c5250b15 0x185c3e146d7928a 0x1fdc3ad807717fa)) (q (w 0x230c39e47b38c2a 0x144c2128cb2909f 0x294c5c48aae8a27 0x12ac24c80ed0e3a) (w 0x25443fa83f10a26 0x1ffc3fb875b0ffa 0xe3a458c16d0c26 0x141c65948c7860a))) (q (q (w 0x185c3e180f90932 0x5fc04787f507e2 0x1fdc3d988b10ff2 0x184c3ff875b0c2a) (w 0x23ba283c077005a 0x1ec23d9c05f0262 0x1ecc27248b19172 0x2f4c47747b38a0e)) (q (w 0x1ece28387b308f2 0x23ba496c8c30fb5 0xd962838dab06ca 0x1c4c5578a530a25) (w 0x1fd4496816d0e86 0x1cf43ad87fd00ee 0x23bc23c81391146 0x141c3d9836500be)))) (q (q (q (w 0xd9430987fe86cb 0xd9430a87f686cb 0x73c2d7854286cb 0x58c12386d68a0f) (w 0x14fc31345138092 0x16bc30788050092 0x1f0c30c87ff039e 0x14fe30a88030c3a)) (q (w 0x83c1318b771ac9 0x156c40089e51756 0x18ec403853f0ab2 0x183c402852502c6) (w 0x185440186190ffe 0x2574449453f8fea 0xb541768635014a 0xa3c59e80cd012e))) (q (q (w 0x2af41a08009001a 0x1ff40b1867d041e 0x91c30a860f0a4a 0x1f0c30c87ff039e) (w 0xb6a04bc0770c3a 0x8544f7829501f6 0xa5c33e89e1045a 0x1fcc3fd81630fb6)) (q (w 0x2960e788030efe 0x277c04d80090e81 0x91c2928163012e 0x1dc05281cf0b5e) (w 0x1ffc30e87c30eb6 0x185430788050c32 0x20041078682812f 0x11b426f82110b16))))) (q (q (q (q (w 0xa440384ab0952 0x26c31d853f005a 0x200c30785250a26 0x1ffc0e782470c2a) (w 0x17c30e87c30c32 0x23c44b402d812e 0x17c09c813711de 0x25c091802d02ce)) (q (w 0x18540b18077014a 0x18743e1860f100a 0xb63ad86190ffe 0xb404bc3ed1391) (w 0x103c2128672805b 0x14944f288010dce 0x58c1ee898b100e 0x18ec3fa81cf0b5e))) (q (q (w 0x1ffc5bb85131006 0xb430e87c30c32 0xb45bb8d830c2a 0x73c2d7852502c6) (w 0x18743e186190ffe 0x26e38b858a805b 0x1daa025c20b0095 0x296400870b02fa)) (q (w 0x393a066c5d70ead 0x3ee3fe86fb11d2 0x5f4377870711d1 0x63207dc0fb02f2) (w 0x23c4ea4163885e 0x23c4d3418d91de 0x8460478bf08417 0x167408e8acb118d)))) (q (q (q (w 0x19d427085810912 0x1c743fe83a7015e 0x111c20a87f914fa 0x273c3fb888d0422) (w 0x9c018820b011e 0x6341d483bf076e 0x9e30b875b11de 0x2a6a0c6c4711145)) (q (w 0xc1411a420b895e 0xa3c08087ad05d6 0x1ff4563832d0e3a 0x1bec1e6875b041e) (w 0x77c12f8d050fb6 0x37d452788ef012a 0x8444fe8d928423 0x85604a8e4c8423))) (q (q (w 0x4dc44b80c10eb5 0x1c41f684e70246 0x1bec47783cd042a 0x9e3fb80270422) (w 0x1c34108c0790039 0x84214ac8170eda 0x3cc0e6421184d2 0xd3c1a9837102ca)) (q (w 0x21dc0a5838b00fe 0x1c2431d87111a4a 0x1bf4380870d0de2 0xdf403880490e0a) (w 0x16042c5820f066a 0x15ac0918071139e 0x139c09b8187079a 0x304384414b87da)))))) (q (q (q (q (q (w 0xf34038814b0b5e 0x139c09b81870246 0x2b6453b414b87da 0x168404d8077083e) (w 0x9a42d789310ee2 0x52c379876d0ed2 0x273c3c985810a6a 0xfb42738a910c36)) (q (w 0x9c1e6821500e2 0x2b6432a414b8c2e 0x2bc29a841f0666 0x273c22485810b16) (w 0xfb430d8bf109ce 0x4620c3c08f0c2e 0x241448641cd890a 0x1c0c3814a842b))) (q (q (w 0x12bc24a414b8012 0x21940da8842830f 0x5e43b74335906a 0x12459f437d8e5e) (w 0x1dac0c08844882b 0xc146aa4513882a 0x10f407280b0860b 0x29fc036823b016e)) (q (w 0xabe30b82ae8a7f 0xd407283b709b5 0x2c0ee87b909b2 0x1d0c2c383050a7e) (w 0x5fc04780370c3a 0xede080861102da 0xbaa0e6c4890399 0x6346c042af855e)))) (q (q (q (w 0x16844e0861d0296 0x136e1f68a911122 0x38da1dbc3b70881 0x9dc32a85150686) (w 0x228c6d984871562 0x14fe1e684470946 0xedc3088cb50229 0x13d429f861d1be6)) (q (w 0x12421286171bf2 0x52a26dccd709b6 0x136e26d859d8c3a 0x136c2ce86171b01) (w 0x136c1f6889089b7 0x162c5c581ae89b7 0x275c09c81aa8b3b 0x136c1f688ff0b3a))) (q (q (w 0xfb459081aa8b3b 0xfb463044db89b6 0x125226dc4db0c2e 0x1841d4853f196a) (w 0x168430c89d51bf2 0x11942738a5b00be 0x13d434f89cf09c2 0x3bc0248d81135e)) (q (w 0x185c26d83ef0b3a 0x1c049854689b7 0x86c13f825a89eb 0x5cc3a2453f83be) (w 0x1c4a2a3c7fd0ece 0x225c3a185470bea 0x23bc0b986de8b3b 0x189e0de8a288baf))))) (q (q (q (q (w 0x940ff80bb03d5 0x19ce6e1858283ff 0x27b2196c20f0659 0x24c009468380ee) (w 0xdee0cb837a8daf 0x1b7e0cb8e3f1005 0x2cdc3d88c1b16e1 0x36041128b8d123a)) (q (w 0x19cc5d48c548de3 0x1a7c6c94705844a 0xc040c78e348e0f 0x335c6e947179006) (w 0x1d1622486cf07da 0x1eb638b876790d2 0xd0c3228bdf10e1 0x15ac650858f0be2))) (q (q (w 0x21a43d688290b62 0xf3418084b90e2e 0x163e401872d0f76 0x268c3ea896b10c5) (w 0x1eec1e686110c1a 0x1cb42c7886f1006 0x200c180856c8b1f 0x221c3dd85af10c6)) (q (w 0x200c396818f0092 0x15b63dd858f0e1a 0x15ac26d849d0fa9 0x63c02488290ada) (w 0x200c2c7870d0e5a 0x43c050449d8f76 0x9a40c78163110e 0x1243dd807d085e)))) (q (q (q (w 0x163c24e870d1006 0x124443407d8e5a 0x21ba050c7bb1006 0xbd418087d50c22) (w 0x1c340c580a1021f 0xe32050c8030e5a 0x387c0b1c049079a 0x65c719418f9006)) (q (w 0x1f428b8846893b 0x98c68b8871093a 0x387c1e68457031e 0x284401807d108e) (w 0x200c70f87bb1c8a 0x1f6401872d021e 0x186c3ea85791861 0x16bc43188030eda))) (q (q (w 0x1f43dd85f50e1a 0x13143c940a190ae 0x8443b6410f94a6 0x200c3cc881710aa) (w 0x22540cc870d0092 0x28470f807d10ae 0x17d414a418f8f76 0x387c02488550f32)) (q (w 0x9ac42b807d0142 0x1eec401818f10d2 0x63e01f88288143 0xa563dd8a5f1005) (w 0x23c0e6803113a9 0x1ac4508449d806e 0x13e22b6c7370da2 0x1fb438389cf0af2)))))))) (q (q (q (q (q (q (q (w 0x136c3ea80a1108e 0x350a27cc2951052 0xef42448aff05da 0xe9c39b88a3077e) (w 0x22344ea89d70cea 0x2844238857040e 0x1eec401826b00fa 0x163e27c82951052)) (q (w 0x1dc047808b0ad9 0x136c3ea84f90b1e 0xa5670f82951052 0x1d2c0c78cc70041) (w 0x215440b8799052a 0x1eec401826b1c3e 0x1eec1e685ab0cde 0x1d14414418f8092))) (q (q (w 0x63c43487bb0b62 0x13e60c78766852b 0x387c1e68d0309cd 0x1eec27c8829010e) (w 0xeb44bb88388adb 0x215c26f8c8d0752 0x218c3dd808700fa 0x21a414a89cf0db2)) (q (w 0x1d022c7c3dd031e 0xf344d2861d039e 0x11dc43184910f76 0x1ac445284a88d63) (w 0x163c64788391126 0x215c6c0856d07ba 0x13e4414808700fa 0x273c36c88630f76)))) (q (q (q (w 0x63c43482950ad6 0x8d41ad865680fb 0xf542ca893f13ca 0x188442b807d1a2e) (w 0x378c0c78869139e 0x1eec27c88291c3e 0x20a464887ba80fb 0x26122b6ce1f09f2)) (q (w 0x15b430d87d501f2 0x20e203ec07d0a72 0x211c024846d036a 0x71c21280a11c3e) (w 0x63c434807d10ae 0x6d670a84e88143 0x20a404380a11a06 0xf3403e84250892))) (q (q (w 0x63c4348e1f0f76 0xf34681407d852a 0x184416f89a28143 0x20a4043807d10de) (w 0x30203ec7bb09f2 0x20a41f684e70246 0x205c3cc82110b62 0x1243dd83cd10aa)) (q (w 0x1f438688031c3e 0x844a0407d8eda 0x5c18f86b68183 0x63e2578560802f) (w 0x25b4211857f01b1 0x2efc1df81e30632 0x63c28740d9812a 0x1834437865d1c3e))))) (q (q (q (q (w 0x63e43485a710c6 0x20e423e84af0571 0x10841da83bb074e 0x16dc3868091111e) (w 0x109421b84350866 0x190c42b8817031e 0x21bc2d488290cba 0x21a42d388630c1a)) (q (w 0xaec00b418f80fa 0x44408982d700a2 0xf3440b82df0dca 0x1db43ea80f91c3e) (w 0x5e3ea84b305f6 0x200c4a087371541 0x5c39688f7032a 0x63c423861b130a))) (q (q (w 0x218c306886f01b2 0x215c2d485a71052 0x5e434834300fa 0x3661e68df502c9) (w 0x3892088c0f91c3e 0x20a433888470bea 0xf3442b80f90222 0x38c4306886f1c3e)) (q (w 0x14e44c2876d10d2 0x44e33c86048223 0x200c180824d0181 0x19e4088872d0226) (w 0x1f41e6860d10de 0x44600b8e1f10d2 0x1f540e482f305a9 0x7b43868c4b19ee)))) (q (q (q (w 0xd4c414868b0f5e 0x1d2c14783ed069e 0x2ef432081230e6e 0x8945508a330672) (w 0x21543cc80c10636 0x190c1a183cd10ae 0x1db4401807d1746 0x15aa088c111139e)) (q (w 0x21a200bc111002e 0x38b44014113913a 0x1ec455e81610082 0x88c00680e910ae) (w 0xe2c401416180fa 0xbc01488a8831f 0x2cf406887b083db 0x88e03e81ed0da2))) (q (q (w 0x58611181610ed9 0x27444548553139d 0x1f4111816100be 0x2fec40141619c3e) (w 0x20a214ac2630447 0x26b403e41f183e2 0x1d2c3b68129069a 0xae63f688711b02)) (q (w 0x21c415c816d0529 0x1dc46142958fda 0x1d2c0b6876d052a 0x98c0c742958fda) (w 0xaee0b3876c8573 0x26ca18fc68302cd 0x200c0248343079a 0x5b41e6876d063e)))))) (q (q (q (q (q (w 0xaea18fc07d0246 0x200a15dc3cd00ee 0x592154c63d0552 0xae21a6c3cd0af2) (w 0xd0c68742b9879a 0x9fc5458b78876b 0x10ce03e83bb8506 0xaa443883b50655)) (q (w 0x273c70a8580886f 0x1f4606856500ee 0x8dc3aa44e98cc6 0x13a44ab8b791746) (w 0x343c2d088291516 0x215c5d58d17084a 0x13a6077859500fa 0xc6c03e84370776))) (q (q (w 0xe2a1ddc2a910e2 0x1241dd83cd002e 0x98c15488711006 0x218c2d386048717) (w 0x169c540443790d2 0x13e61dd886910c6 0x21bc3ea81111339 0x200c27c80ef09b6)) (q (w 0xaa4438831b079a 0x27b2088c0490776 0xf340c943bb9c56 0x89415487ec89f3) (w 0x1baa154c07d041e 0xa045bc450f879a 0x1fb22b2c07d04fa 0x1f41e6824d19d2)))) (q (q (q (w 0x15e617b856d9c3e 0x2ea2bfcaa51339 0x10820f0c1df03c2 0x26922a7c25f0a9e) (w 0x12470f8b4f05ee 0x3bc3a5886f0922 0x200c2b587ed0042 0x136c28c8a108b1f)) (q (w 0x6d430e85188b6f 0xafc2db8829085a 0x8945c680770f62 0x15ac2c78c5513da) (w 0x78402341b580fa 0x2e3412d87b10392 0x3602023c07d044a 0x267c437804709d2))) (q (q (w 0x15ac24881b510d2 0x136c71d40479006 0x387c52082f70faa 0x200c06084e910d2) (w 0x3bc65a886f1b02 0x3062b58501008e 0x1f543b680f90775 0x96c01586d10dd2)) (q (w 0x27b4112821f171a 0xf3402388390182 0x63a023c07d1c3e 0x98c0248e1f079a) (w 0x38e2060c343008e 0x15942c4870d0296 0x48c0238e1f079a 0x3043b68aa10e6e))))) (q (q (q (q (w 0x2cd20dac07d044a 0x387c24881b5053e 0x8943b683390246 0x6d603e80c11542) (w 0x2a843b681230a1d 0x47210fc07d0182 0x227c396886f0996 0x33dc0e480250962)) (q (w 0x98c03e870d1006 0x254211416182c2 0x1f521ddc3ed077a 0xa7c5cb82c102c2) (w 0x20a410f870d0aca 0x1db40da88390776 0x2a8419c8737051e 0x12403e82250182))) (q (q (w 0xc8c0c740c1808e 0xf343b681290716 0x11c13180491c3e 0x304010874b0fda) (w 0x10cc71740478ad6 0x5862a785ca8183 0x15f42d485c710d1 0x15344ea84e71052)) (q (w 0x1dc12f825d0aaa 0x26143ea80f902d2 0x387c03e83cd0c36 0x63e29c876d008e) (w 0x218c2d689d71051 0x63e023818f036b 0x2ef40158a011325 0x1fb210fc91d13da)))) (q (q (q (w 0x9744f6820f0222 0x20a415d8e1f00fa 0x48c70f88630b5a 0x1f52088c047031e) (w 0x1db470f861b069a 0x4440c78123053f 0x2a820c7c4330223 0xd5c3f6874b026e)) (q (w 0xd0c0c7887117f6 0x98c0248e1f0572 0x63e088807d1006 0x21a42d3829f10c5) (w 0x37d40c7c047031e 0x8944b38aa0853f 0x387c06042bb8fda 0x16a4434880304c6))) (q (q (w 0xa7c4148111008e 0xa0c13f8b790576 0xa7c41485a910d2 0x11c03e818f0246) (w 0x78c67b40478222 0xa5436f82228183 0x63e2bc886e8223 0x88e2e385490b05)) (q (w 0x3e417b815513c5 0x158470f87d505be 0x1834437861b079a 0x187a0aac8030eda) (w 0xa5628884c109a6 0xa7e023898d108d 0x21c438281110fd9 0x11c4238e1f00fa))))))) (q (q (q (q (q (q (w 0x4464348155139e 0xf3440180170f69 0x1c3408888691c3e 0x11442298049053e) (w 0x2f92088c047108e 0x211a14fc39d059a 0xb440aa8047052a 0x1c146c041118222)) (q (w 0xaee1e68458852b 0xe2216fc2f71005 0x196c70f83cd002e 0x273c03e82951006) (w 0x10643b6401782aa 0x109422b83dd0e1a 0xc5c28884e11052 0xe9c30f84bb08da))) (q (q (w 0xb7c2b580170db2 0x11c42388570c42 0x4441688155139e 0x14441d68e4a802f) (w 0x2d341ee8a2f1052 0x8945de89a316be 0x273c431885701de 0x5c437807d02aa)) (q (w 0x1243378047108e 0x48c0da4017879a 0x44643881550552 0x197470f82b90b91) (w 0x211c2d68829088a 0x5c2d38869008e 0x34520dac15510c6 0x263c2e542958b7e)))) (q (q (q (w 0x111403e82d1052a 0x11c42385ad1052 0x55443185a710d2 0xd2c08881b50cba) (w 0x1fb400b880310e2 0x2c8c0c741119c3e 0xa0c5bc88b7172e 0x16ec5b88295043e)) (q (w 0x215c4388111044a 0x197416889cf00fa 0x169c43485ad1052 0x211c0aa8863002e) (w 0x2de2088c803008e 0x4445d18a8b07aa 0x16b44348829088a 0x211c03e80170b4e))) (q (q (w 0x5544e78863008e 0xa7c3088576802f 0x215c22281118b2a 0x1f54023884702aa) (w 0xf3426d8113002e 0x1f54024815510c6 0x13e4401418f802e 0x218c0c788290b5a)) (q (w 0x1f54308886f02aa 0x841b341b5802e 0x6d43298d0f1516 0x5544e7807d16ba) (w 0x6d600b87d50c22 0x17d439684b300a9 0x1e641d3845d08fa 0x5544318857102e))))) (q (q (q (q (w 0x2694212818f1052 0x1e4c0da861110de 0x1f5430e8047108e 0xf7443c421f802e) (w 0x109410f839d0ee6 0x218c4d283ad0c3a 0x6d4434818f1052 0x63e00b87d502aa)) (q (w 0x12ac3968b0310d1 0x1444529811110de 0x215c0c789690c22 0x273c4318047108e) (w 0x1f54401804902aa 0x170428b418f802e 0xce43d886f1063e 0x166450e8c4b1676))) (q (q (w 0x36042dd82250e0a 0x11c423807d10ae 0x5c3ea8155139e 0x55421b4017831e) (w 0x15aa03ec0170092 0x2ab441441b5802e 0x87e0aa88630b5a 0x215c51784c3036a)) (q (w 0x15b214fc047108e 0x87c529872d0602 0x19bc2d68829062e 0x215c03e829f10de) (w 0x218c0238847079a 0x21c4401804902aa 0x7c20c7c017031e 0xf340c7807d088a)))) (q (q (q (w 0x5544318047108e 0x20a203ec0170092 0x218c0da85ad141e 0x11c423807d02aa) (w 0x1240aa88630226 0x2ad200bc017079a 0x1c9c00b84031b96 0x130425586150e5e)) (q (w 0x11e26187290976 0x1cac3c0859712c5 0x1c9c51584c3008e 0x2f92023c6190976) (w 0x385a03ec0470e4e 0x109438a807b08da 0x1ca450787210b5a 0x1f428884570dde))) (q (q (w 0x17e2023c619008e 0x44e2d3807d8092 0x1bbc13b817d13c5 0x1c5438e872706f6) (w 0x12445fc860f0e5e 0x15d20aac0470e56 0x44c38d81550e26 0x26ec30a8017079a)) (q (w 0x1ca4307849117f2 0x11e023872b0c32 0x31a089c16d0a29 0x185400b40c78092) (w 0x63e309801682ab 0x1a520dac60b002d 0x7c614b89ef0492 0x87e37b807b0f8d)))))) (q (q (q (q (q (w 0x926387807b1055 0x35e06b85e31661 0x6214fc44b0a29 0x3ac02342a98c1e) (w 0x3ac023831c8573 0xb7e222851681d7 0x31f218bccb30031 0xa7447142b98572)) (q (w 0x1dbc09985d11076 0x48c18c80130c32 0x4c0a588e2863f 0xc7c09184910b86) (w 0x185c4e78bbc8647 0x1b921a6c06709ea 0x48c09b876f053a 0xeec191883a8717))) (q (q (w 0xc8e18f834d0026 0xf3403b81690edd 0xd0c1e687b6869b 0xef61a68049100a) (w 0x169c435895b0af5 0x19bc49b886510b6 0x1241de84db079a 0x25463680128807)) (q (w 0x100e1de84030126 0xf341a68b4304c1 0xcdc14784030fae 0xe2c3eb4337877a) (w 0xcdc1dd883b0806 0x100c12b831f1626 0x95e19b81391602 0x95c68286d704c1)))) (q (q (q (w 0x139212bc3370272 0x4e41a0831f81b6 0x33344fb80950026 0x95c07c883a866f) (w 0x1dbc286829d0c32 0x30e43eb823b06ba 0x2c9c1a089f1054a 0x6da12bc3370272)) (q (w 0x8ec4f48cd1012a 0xcdc4f8833d1872 0xa7419142a584ae 0xcdc11d8c3906b2) (w 0xc8a1a6c2571602 0xdf4402438b84ae 0xbc012811706fb 0x5b414e85050026))) (q (q (w 0x30e415e82c10716 0xd3419c82e3066e 0xc8a15ec257054a 0x9f4402870f02fa) (w 0x95c1528b01057a 0x81443542578ede 0x224167870f100a 0xd0c1a0826104b6)) (q (w 0x216c4f8876f067a 0x3e4510883a8113 0x1dbc415817d14d2 0x97403187d70662) (w 0x7ac0fd89530e1e 0x95c0448903000e 0x98c12d4089900a 0xae01589ec840b))))) (q (q (q (q (w 0x1dc44d80f91341 0x240c3eb802b04b2 0xcc43b783431366 0x124481833d0fae) (w 0x1c3c5e28c388057 0xac14e817d06ba 0x1dbc19e89f1100a 0xae1a080891172)) (q (w 0x393404684610e1d 0x2014102876f079a 0xac1a18a6f03be 0x22619e80490012) (w 0x2fac044831f0025 0xae1a0802b139e 0x27c419e835f1871 0xc84723886a8113))) (q (q (w 0x89401582571056 0x306c12d42058092 0xd0419e8c390476 0x1f5a12cc22513e2) (w 0x814402836f0c36 0xac2918ddd04b2 0x2e9461c4205844a 0x96611289f10082)) (q (w 0x22461c820505b9 0x29ba044c22513e2 0xcf41a089210c36 0x2b9c140861304b2) (w 0x89412b80890056 0x1dbc36688048057 0x1c3c015812300ee 0x22404686d48113)))) (q (q (q (w 0xae1e6802b00be 0x1c4c044c5471131 0x8261048120840b 0x14b212bc5370fe9) (w 0x1ec4038425985f2 0x1c240be87fe853b 0xaf60248e46854b 0xb0637981790ddd)) (q (w 0xb040c5817d0e29 0xb061a586a48317 0x142a16ec61b14f5 0xb8e0fa829705de) (w 0x77c05d86111299 0x19ac2d88071080a 0xc8e13f8c40863f 0xcd6384842f0669))) (q (q (w 0x16c40388611050a 0x10146e6887d0cd6 0xcd219bc0490b5a 0x2ec19b825f011a) (w 0x16c4038861110ca 0x16b42028dcd0cd6 0x10146e6831f0092 0xcd60248a80863f)) (q (w 0x5a0d9c0490365 0x185c00b433788ea 0xa8e1518016869b 0x5a1b7c5ff002d) (w 0x173c304438b8bde 0x100e2f48016877b 0x5a20cc5eb002d 0x1241c644338bca))))))))) (q (q (q (q (q (q (q (q (w 0xab62e782ac871b 0x18aa21bc5fd002d 0x124314444b8092 0x11c6238801688c3) (w 0x5a23ac5cf08f5 0x17b400b447988f2 0x12c6024864a88f7 0x5a259c5cf0c3d)) (q (w 0x1241c442ab8556 0x12ee02488e08713 0x273a260c5cf140d 0x173c56d44d38b9e) (w 0x141655d801689d3 0x5a285c5cf0ee5 0x173c57e4523961e 0x131e2e784c68a5b))) (q (q (w 0x5a057c5cf015d 0x2d6400b45378b22 0x15262e78b408a8f 0x181a2a6c0491691) (w 0x173c623454f8b9e 0xe162e783848aab 0x5a2b0c0491369 0x12469b45659702)) (q (w 0x15d60248d668adb 0x35d22bcc5cf0b11 0x173c43a457b8092 0x163e2e78d808b13) (w 0x4222c8c5cf1be5 0x173c49f41098092 0x16fe2e78c508b6f 0x272a2e1c5cf1af5)))) (q (q (q (w 0x173c65a45cb8b9e 0x10e602484388ba3 0x722f1cde1002d 0x240c00b401d8092) (w 0x17a62e7899a8bcb 0x9322f5c5cf1661 0x173c579424d8092 0x33e2e780ce8bdb)) (q (w 0x2af22abc0490aad 0x173c22f45ef8b9e 0x50e2e7814288bf 0x5a173c2e7002d) (w 0x1242b445f99292 0x17f62e789968ad3 0x82215c0490855 0x177400b40218b9e))) (q (q (w 0x84602482108bbb 0xff21b2c365002d 0x173c08743fd8092 0x17fe4588016821f) (w 0x5a28cc5cf0a31 0x173c5394017831a 0x126024857e831b 0xf8c32f8541074d)) (q (w 0x8aa11cc87d0472 0x794115454190fa 0x173e2c684b08aff 0x181645a81e515a5) (w 0x35343bc46078fae 0x1f1c2128ad507f2 0x1f4c2558b67022a 0x224c26284c70f96))))) (q (q (q (q (w 0x5cc30387d90f9e 0xfe63e187390eae 0x1d5c0b988b50499 0x1f0c1fc87750e72) (w 0x60c3e143f98c1e 0x1f4c26387d88c13 0xfe40388e070c0e 0x11c304860f0fae)) (q (w 0x22d43e78a2b098a 0x1f4a023c7c30e72 0x224c38c8e07162e 0x13163e187d70f9e) (w 0x19ec2168a190f8d 0xe6c1d084c70fa6 0x62430387d9098a 0x134c02387cb0f86))) (q (q (w 0xfe4038860f0c32 0x22d439c84ab0f9e 0x1f040f2807c808f 0x1f43e04047808e) (w 0x140402387a68313 0xe6c2e68b168737 0x12ac08a84250fa6 0x17b433a439b8f9e)) (q (w 0x1f3c1cd8b670f8e 0x1ce43d280470956 0x1384242850a8737 0xfe645a857e8743) (w 0x1f2c3e7810f0639 0x1d5a087c0470736 0x1194272812302ca 0x643e18183092e)))) (q (q (q (w 0x14b42df8a530e32 0x22d439c84ab0f9e 0x43c023839b0f96 0x28bc2df8406821f) (w 0x1f3c1cd87cb021e 0x6cc3ec4047808e 0x79445a8047021f 0x48c27187c6808f)) (q (w 0xf3c37b8ac71c52 0x321438c849708ca 0x130c51784d70032 0x1f3c45a86050fae) (w 0x60e3ab80470956 0x1d5c0b485ed043d 0x11c3e783cf145e 0x1bdc0bb83cd0986))) (q (q (w 0x1f3c26183cf190a 0x6ce38c80470eae 0x2be423a80db067d 0x31640ac8bed0afa) (w 0x842968361026e 0xf340c987c28737 0x6cc1cd87d703ca 0x64e02381830fb2)) (q (w 0x64c26b81950709 0x11c3e781830fb2 0x64e33487c28307 0x1f0a0d9c51d0715) (w 0xe2e38c875702f2 0x1c643e585f50ded 0x1d5c0b7817502e2 0x64a0b7c7390f9e)))))) (q (q (q (q (q (w 0x5be0b787cf17e6 0x39020c9c0e51841 0x332056c06f015a 0x2cb43e840cd82de) (w 0xe6e0b6851682df 0x1bc52981930231 0x336066838a8327 0xf84226848517d9)) (q (w 0x289c3ec438b8f9e 0x101e3e087d303ca 0x17741a180c70f85 0x115c226838b080e) (w 0xf3c5f988b5019a 0x145c3e783e10306 0x2bd43ab40c7832e 0x1c643eb88a308ca))) (q (q (w 0x286c4bd438b8032 0x101e5f68c5908da 0x1f0c27c85fd02a9 0xe2c3e784070fae) (w 0x1f4c13b84388717 0x1bdc0668a0f0f86 0xe2c0f283cd018e 0x1d5c1e6894e83cb)) (q (w 0x43a1c5c019019a 0x1f4c2d3810f916a 0x1bd43e344078fa2 0x32fc1ee83ed148a) (w 0x109411585fd18b2 0x169c20383e10a22 0x60c45a87570fa6 0x1b743ec44078fa2)))) (q (q (q (w 0x17f431d8be517da 0x8aa21cc1830f9e 0x283c3e384858b5a 0x10e43e88183116a) (w 0x60c2884407880e 0x2b3c562840e8873 0x1d5c06686f7043e 0x10941f087c7116a)) (q (w 0x79221cc1830872 0x60c28a81950c1a 0x10e621c84c3880e 0x29a2203c619080d) (w 0x1f3c4748407063a 0x31c37b88b5019a 0x10e43e385a90fa6 0x6d4203c4c30eae))) (q (q (w 0x1f3c29d81e48873 0x340456741e58872 0x1f1c45a80cd0f9e 0x1d5c0f280c70dee) (w 0x6541c587188873 0x31c10f84910872 0x552063c75703ca 0x31e0638019080e)) (q (w 0x1f220f2c3e718b1 0xe2e3f787e30482 0x195c11d818f05c9 0x1a9221cc1b50b46) (w 0x134c4f244c38246 0x168c32b8cfb046e 0x2d742db44c58872 0x13142a7835f09a6))))) (q (q (q (q (w 0x15142c144e38872 0x138c2d185c7046e 0x10e4262854f0476 0x12e025811c846f) (w 0x86e0dd821b0a19 0x210a21cc2f708c1 0xd0c25d44c59b16 0xa1c03680be89c7)) (q (w 0x143620a876a850f 0x28a29dc5ab0669 0x1f3c06680c70bea 0x1b2c2fb40a39212) (w 0x82c27b84270d6a 0x1f143e687d7121e 0x14040aa8019019a 0x155c2408734884f))) (q (q (w 0x3343eb890f084e 0x6d428081550032 0x1f2a213c18f0fa2 0xc743e084270146) (w 0xeb40b740a382aa 0x28e0aa80190146 0x1f643e38b171a31 0x12ac1fc863b0cea)) (q (w 0x60c3e587cf019a 0x11c0f285fc82df 0x11e45a857f02de 0x5be49d8a25100d) (w 0x16b411c88cf1045 0x14cc1d2839f0a62 0x6fc0e18c870a6a 0x36941158183838a)))) (q (q (q (w 0x109e6d2822a87f3 0x12060e181bf038a 0x60e0da860d0306 0x60a2a7c3310f9d) (w 0x60e308854f120a 0x14c42d48aef1045 0x12042a7c5b50746 0x60c22c885a8903)) (q (w 0x1c4353882288b3 0x11646bf85bb15de 0x55464380190ab6 0x14c41688481031e) (w 0x60c42d85350746 0x16d40e281c3037e 0x1f3c213834c8747 0x70c0df854f0746))) (q (q (w 0x186c1fc43a3838a 0x70c0df81c5069a 0x16ec2f387e687f3 0xfe41c7828b1ac2) (w 0x6fc3c581830a62 0x171422b81c50386 0x309c13185350a66 0x24141e683a310a6)) (q (w 0x241421381b48307 0xe8e0e181bf038a 0x98c2dd879f0fcd 0x8e42d78c2700e2) (w 0x14d41d2839f0a62 0x24143c581831082 0x7140df81c3190e 0xe8e30683a307f3))))))) (q (q (q (q (q (q (w 0x6fc0e28905084d 0xe8c3fe44278386 0x192415b82588747 0x140c25a8c15122a) (w 0x1e446d28555156a 0x6fc482878b1022 0x10d442d81c50386 0x21042128d3310a6)) (q (w 0x55461942598306 0x6fc1cf8c8704b2 0x208c1d181c50386 0x10946998853085a) (w 0x1a7212cc1831082 0x71430c82b78416 0x60c42081c3037e 0xada22cc3a310b6))) (q (q (w 0x216c0c1884102aa 0x70c0e281bf0746 0x1242ae8460856f 0x1b1430e87cf1ac2) (w 0x13ac2778833096e 0x15545aa820b022a 0x149c22c8c87056e 0x60c42088110f22)) (q (w 0xe8c42d89050f16 0x70c0e281bf071e 0xd3412c87ce8093 0x1260248427031e) (w 0x63c30c80af1045 0x14c442982390b52 0x7140df83a5073e 0x7146f58a9a815f)))) (q (q (q (w 0x171421281bf0386 0x216c29a8533015e 0xe3a057c1831082 0x70c0df81c507f2) (w 0x186405741bf8092 0x24141d18049037e 0x1240c185868093 0x83c0614049879a)) (q (w 0xbdc25781e8815f 0x6fe2d4807c8307 0x23c20e1c0490be9 0x16bc2b541c59ada) (w 0x136c11cc76903d3 0x22c21e841c84b3 0xe7e02488f6856f 0x19e02e806702a1))) (q (q (w 0x21ca15bc049056d 0x24ec3ed43a39bb2 0x73c27d416f82de 0x6ac0d7858a874b) (w 0x5b4033874287f3 0x17436083a680cf 0x10f404582b707ca 0x15b43ad405d8092)) (q (w 0xade024837a8117 0xe9a1bdc0210455 0x12444043a78092 0x1076024889287cb) (w 0x128a213c04911a1 0x12451544598092 0x128e024897c8903 0x294a25ac049145d))))) (q (q (q (q (w 0x12400844eb8092 0x3e024800e8023 0x2bb2005c0490015 0x12458b44ef8092) (w 0x149e024879a8a07 0x151a298c0490f2d 0x12422645338092 0x14d60248be4889b)) (q (w 0xe122a3c0491895 0x1245f943858092 0x15560248c708a9f 0x16a2aec0491b4d) (w 0x1240e3405b8092 0x11560248454838f 0x23a22bfc0491675 0x12411a45878092))) (q (q (w 0x10f6024843c846b 0x120a2d0c0490b41 0x12447d44838092 0xfee02483fa8b47) (w 0x198220fc049083d 0x1242b345bf8092 0x171602486308acf 0xb3a1e7c049079d)) (q (w 0x1244bd42cf8092 0x17b602488948b9b 0x19d20cfc049033d 0x1240c645f58092) (w 0x17de024892e831b 0x2b2088c0490221 0x1240c940ad8092 0x126024892a8327)))) (q (q (q (w 0x11aa302c1550031 0x126c23f80c915c6 0x14404283ad1c3a 0x34fa064c16902ca) (w 0x3e4660446b8b5e 0xe5c518447f9016 0x182640d8607872a 0x202c3ae80f91951)) (q (w 0x184e09881528c17 0x105a303c63b0c0d 0x16e421c4615876a 0x15662ca85c70ab2) (w 0x27e223fc61908fd 0x16e61ca83970c7e 0x61a23fc47f0eb9 0x182a0c3c3950722))) (q (q (w 0x187e2dc861782aa 0x18ec1f684851011 0x1f745de86531036 0x185c26988130c3e) (w 0x16e43ee461f88fe 0x187c28387aa8b73 0x11fc40983970722 0xe5c1c885068c3f)) (q (w 0xcc430f45079026 0x11ee23d84e48663 0x1c7a30fca871031 0x5e437e880d0386) (w 0xde41c6817d0302 0x1d74198881504d6 0x141a1bcc81905ee 0x1eac3f983790c1a)))))) (q (q (q (q (q (w 0xe5c1c88a8686f3 0x18a643d880c8a0f 0xde230fc0ef0c3d 0x185c26985b91c16) (w 0x204c2d383348b73 0x1f7430f8331102a 0x205440983970722 0x109443c46178662)) (q (w 0x1c1413884810a22 0xe4c1c8815509a6 0xde44048331102a 0x20541c983910c52) (w 0x185c2dc88090662 0x177a138c47f0c16 0x1f12198c395072e 0x14d21bcc271069a))) (q (q (w 0x1f12166c39d059a 0x20621c9c2710c3a 0xa0c12f4187830e 0x12060b6838888ff) (w 0x202a198c33106f1 0x1f1430e8611030e 0x1f120c3c80d04e2 0x5a229ac2710c36)) (q (w 0x20621c6c38d11f2 0x14d440986110a0e 0x1bf2283c2710f8a 0x15dc107845711ce) (w 0x20242ca82cd13ca 0x134c0c387f309b6 0x184440c86071036 0x1f143d5853506f2)))) (q (q (q (w 0xb36283881504e2 0x176424a862310fd 0x202c3088819059a 0x14d440985af0726) (w 0xe541cb83910f56 0xb361bc82710f8a 0xa6c1a384810bed 0x125435986971016)) (q (w 0x189431188150d46 0x21fc54381f303a6 0xcc42ec82b50a86 0x1e0c40783970722) (w 0x1fcc1ca80030002 0xb34123818704e2 0x4443e2400186f2 0x16b4404844504e2))) (q (q (w 0x61c40985a7102a 0xe1bc88190c12 0x204c00183cd0001 0x1f1430885351032) (w 0x2a1c40a400184e2 0x20644fe88130ca6 0x1f7440d86110c36 0xb34000863f0c76)) (q (w 0xe5c13887c506f2 0x2e1c3de40018722 0x182001c1df17d6 0x346c30e8dfd17fe) (w 0x198c0e4800301de 0x16420c3c53909a6 0x3bc29c85b50212 0x2e64053828c8393))))) (q (q (q (q (w 0x13a42be826104b6 0x35423980db05d6 0x72427284271642 0x3bc2da863f0efa) (w 0x15f462f41d38b1e 0x130423a865114e2 0x2427284e70c3a 0x2d9c0c085c283e7)) (q (w 0x18fc3ed85910ba2 0x8460f427181de 0x61c2da827103e6 0x7ce2c7861d1a36) (w 0x2d840e188ab0e35 0x23ac39d85c302e6 0x7cc0e981c90246 0x1f6c5d1861d00c2))) (q (q (w 0x2fac31f86670b1e 0x7260c3853909a6 0x10c428b80a70e01 0x104c37a83ad084a) (w 0x1ef2053c0770cc6 0x16220e9cbeb1a92 0x2a7431383730686 0x29c3fa81d319ee)) (q (w 0x16d438286670c22 0x2ef41ee88a90c3a 0x96c131853909a6 0x29e0c381c9044a) (w 0x184451d84af0055 0x20740e98cf70dfe 0x22a430e8c3b103e 0x8942da87051466)))) (q (q (q (w 0xeb464687628057 0xac37a842d105e 0x22a41ee8077014e 0x61c0e48bbd0c3a) (w 0xae29c84d30cc6 0x1722053c1db08fd 0x75c3f54187838e 0x74e12283388393)) (q (w 0x136c31f802b0391 0x232466b41c99bde 0xc3a0edcaef07da 0x137c14184a90322) (w 0x6461128bbd1602 0x7ce0b685f71839 0x18742c78d4d0bdd 0x9c60bc8922848b))) (q (q (w 0xa6e1f6891b1059 0x1c45c682851269 0x149433981f30536 0x91409181370ee2) (w 0xfb4416858f0cce 0x64403842458c76 0x1cc414d841d0206 0x7042d28aab03e6)) (q (w 0x199c29285790b06 0x1dc41f3861d0fb2 0x4dc3a78123048a 0xfcc2c7813911da) (w 0x163c122833d0c76 0x5ec08541918d52 0x73c30c886682f7 0x1c430e87d90383)))))))) (q (q (q (q (q (q (q (w 0x64431d8667044a 0x1abc41641f38b1e 0x7cc12980771302 0x894038820f0cc6) (w 0x18ec50181ab0cce 0x7ce0c8858f0452 0x20b404381c104a5 0x83c30e87d90cc6)) (q (w 0x163c0c8822500e2 0x18ec0f983ed0cce 0x12a20c8c63b0ee2 0x13a4296839d0786) (w 0xa045e0877d08ee 0xfb430c80ef0c7e 0x7060c885250b02 0x1be40e089dd08a9))) (q (q (w 0x16041f68d1b00f6 0x6442928ba300ee 0x139a0e0c63f0eb2 0x97c2be81eb183e) (w 0x15a20f9c02104ba 0x7cc1318d6f0482 0x1cec07787590cce 0x2c820f9c63f0042)) (q (w 0x2f0412e877d0afa 0x1ec37c81f30502 0x18640e080971a36 0x18fc3ac80770c3a) (w 0x139c590813c812f 0x1c1c51184d2827b 0x199c0388d7907da 0x25c0e0c0770c7e)))) (q (q (q (w 0x1aec5a288d6812f 0x17ba0f9c0770f0e 0x13a4254857d09be 0x35340c8839d0772) (w 0x209c63b88c0848b 0x1d8a12ec9cd104a 0x1dac43d8879180e 0x19b42ca825d010e)) (q (w 0xea401988a900e2 0x91425184e50952 0xf9c1ee80770922 0x1864269860f0c3a) (w 0x25c6a681f30322 0x38f2122c66707da 0x97601a81e703f6 0xe41eb8a570015))) (q (q (w 0x199c0388b6504ba 0x8545dc403980ee 0xe40208455042b 0x14b45f6857d00ea) (w 0x157420e84a1093e 0x199c6a681f3048a 0x18741f683e700ee 0x18642698ba10c1e)) (q (w 0x7aa122c191012e 0x31da0f5c8a90082 0x21c493429b8a5e 0x78c26942b58e46) (w 0x78e4548b45177a 0x18742ae841d0071 0x113408e825c8073 0xe4254846d01ce))))) (q (q (q (q (w 0xab442f82430172 0x25d40f381bd03f6 0x25a42c08ba10c3a 0x26045b2819109a6) (w 0x91450181e300e2 0xcc3338077012e 0xe9a01cc619004a 0x271401a803b13b2)) (q (w 0xe430c84d312d2 0x1c44c08b650322 0x25c1228a0303c6 0x280c1fc866700ee) (w 0xfe201cc097048a 0x22a446b403b9406 0x1dc35d81a90f0e 0x199c01d83ed1a9a))) (q (q (w 0x25e25c817a8077 0x1df423b80d109c9 0xee01c803b0c7e 0x15c410682150015) (w 0x114c30783150c32 0x14444de80b308ae 0x2dda05cc1590a2a 0x7e415640e7856a)) (q (w 0x61430780e6823b 0x1dc01889d5127a 0x4dc33381ed00e2 0x39e01c803b0206) (w 0x39c54582890015 0x2d9405c819d016a 0x275433381ed00e2 0xbc08180770062)))) (q (q (q (w 0xec01c81070046 0x26f409b80750322 0x166c67940238322 0x237a011c1910046) (w 0x8c1998657094a 0x1442011c0390322 0x1294272402f889a 0x2aaa011c0390046)) (q (w 0x25a03ac00118ae 0xba04bc0011a6a 0x1d404b87e302b2 0x1ec1d386f9078e) (w 0x346c39d878f147a 0x307c2fe87591b6a 0x37f43bd87e50042 0x40c4ea802301de))) (q (q (w 0xec00a81070062 0x1dc0c8863f0072 0x70411386a88047 0x8c583802307e6) (w 0x2e944f884548047 0x382017c2250082 0x6ec10e403988de 0x1bec0bb875a8077)) (q (w 0x21f203ac18b0e3a 0x1dc203dcd0b061a 0x1a1204bc80702f2 0x15e0008d7100ae) (w 0x6205cc24707f9 0x39e07c80e18c32 0xeaa0bbc3cd0909 0x48c017417b8002)))))) (q (q (q (q (q (w 0x6165fe86e500ee 0x2a3a0cec3cd05ad 0x70c38541c1887a 0x36ec0ba8171108a) (w 0x20da0b8c7490ed6 0x5c430c81758dca 0x1f4c09881230ed6 0xf346fb822a83c7)) (q (w 0x7ec669887c83f7 0x162a10ac139069a 0x21f41f6821d865a 0x1fac14b8df70246) (w 0x134c10a87d30272 0x4e43f58df7066a 0x48c0aa8174844f 0x89c10a87d30ed6))) (q (q (w 0x78a0bac13102e2 0x20020bac1750c36 0x5d427241e38302 0xdda113c479042b) (w 0x852121c74902e2 0x186c43e424581b6 0xad630c887c84bb 0x1caa121c2430ed5)) (q (w 0x251c57542cd82f2 0x34a42b542d78ed6 0xb5e1e682d6861b 0x5d4273857d0ca1) (w 0x376c0ba82450682 0x16c414e430f844e 0x78c3b5429d879a 0xc560ba89d683c7)))) (q (q (q (w 0x25e2196c2f509fd 0x91419d433181b6 0x3634395437982ea 0x20dc4a183a7019e) (w 0x5c41e687b100e2 0xd6c1de8d690ed6 0x376c187836106be 0xc54413822702ea)) (q (w 0x854239847706f2 0x209c0ba829d0456 0x33e12283cd062a 0x186c3f5887d00f9) (w 0x89c06781fa82e3 0xc540b8822683f7 0xf342a04215819e 0x2b605681928457))) (q (q (w 0x54405683ff1655 0x246400680df032a 0x33c3f581750486 0xa5c09f8800815b) (w 0x3e4056872b0fa6 0x33c3f582150fa6 0x2b641b876b044e 0x13944a18473074d)) (q (w 0xc54306887c827f 0x102c08a41759bf6 0xf3407c818102d2 0x1dac41381751002) (w 0x7ec0568845106e 0x5c43e940ad862a 0x89c0678315015a 0x2b415a81fa815b))))) (q (q (q (q (w 0xf3464b40ad862a 0x5d61e6841682e3 0x5920c9c195073d 0xf341284165879a) (w 0x89e1e6824e832b 0xdca121c3cd04a5 0xf340b44245879a 0x59e1e6816682d3)) (q (w 0xe22127c3cd05b1 0xf3416a4251879a 0xad61e682da84a7 0x2b4a16ac3cd1495) (w 0xf3456842d9879a 0x16000800485b7 0x1a42187c0010d1d 0x436243738002))) (q (q (w 0xe26000868886f3 0x23ca038c3cd00e1 0x43df4391879a 0xe560008c568727) (w 0x8621cbc3cd1355 0x43614219879a 0xeae1e68d64873f 0xc9a02ac00100a9)) (q (w 0x434243278002 0xf0e0008d34877b 0x1aaa1e3c0010d6d 0xf3448843d7879a) (w 0x76000801c87cf 0xfa092c0010249 0xf34126403f8002 0xfe61e68592849b)))) (q (q (q (w 0x124a1fec0010855 0xf3431b43ff879a 0x84600082108817 0x105220bc3cd0a25) (w 0xf3404d4415879a 0x109e1e686468137 0x35c215ec3cd0579 0x46a5442b879a)) (q (w 0x11b61e6850c88a7 0xdea0c1c3cd0305 0xf34064437b879a 0xf3430a40018002) (w 0xe361e6838c8193 0x1ea0f9c3cd03e5 0xf3402b407b879a 0x2e61e680b880af))) (q (q (w 0x174a049c0930da5 0x136c2b543cd8c22 0x11ce42787da88df 0x3ee0bf80fb112d) (w 0x59223cc2630489 0x1aa461e447f863a 0x1a8402f806507de 0xa6614c82b480cb)) (q (w 0x19421185510d3d 0x17e1f786a100be 0x6bc02f8cd31b45 0x15aa032cb2100be) (w 0x102424c43ef81de 0xcdc272440982d2 0x12062d8856a866f 0x201a242c181100d))))))) (q (q (q (q (w 0x1dc40e1871102fa 0x124404b87308923 0xf241fb86bc8923 0x112c2ea819c87ef) (w 0x48c16d419d85ee 0x125603b81668927 0x15aa24fc26302c5 0x24e42b544a19a16)) (q (w 0x12e60468b248947 0x186c0e480950455 0x29c423a422b869a 0x13fe0e4856a89b7) (w 0x141e4ac85ad16d9 0x2d6a286c93902ce 0x27cc0ab8369058a 0x139423a84c10912))) (q (q (w 0x3ec28681670246 0xc8c039856b1272 0x187411580071286 0xd34004861b03be) (w 0x1ce03b808d012a 0x27cc54585e104d9 0x8ac039858f0042 0x1ce004834d0c22)) (q (w 0x28741fd81d30015 0x2a0abc1df0a7e 0x55c3138b990a52 0x89412d808d0052) (w 0x16220e9c1df00e6 0x187438284db1552 0x186c175861109a6 0x96c0ab862703a6)))) (w 0x2540398225069a 0x77c0048029011a 0xe7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281462007011051268118667286),(1,1017916332405285031),(2,1787947744971800582),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1116972981198831736),(11,14295883890),(12,14362787926),(14,2231312664056356490545854004060174),(16,102265118482547),(17,118205755318287),(19,7896138809285666750528),(21,62266432006681942666649703),(22,14428930095),(23,102816082509966),(28,64987621918987124745617555),(29,1035927981665935533),(30,123709018054809),(31,2494983993135695768517623094181919),(32,102816082632846),(35,119309226369078),(36,64987289796530653948436616),(37,576945347090337350419834077318),(42,282281462043940595703569047586),(43,7890052946971171092316472484290583),(45,8892118859784725340299),(46,64080706283422559432220811),(47,1695883),(48,14362820694),(50,13893189766),(51,1008917926894460961),(52,9335137993064728445102),(56,1425454),(57,1013410533217525895),(58,10201727009),(61,1035941175872528495),(62,7718420539),(68,123705528360993),(69,1116992767172804638),(73,72543186917134474973069424),(75,138546786869273),(77,8338838108917807308814),(79,1622788381256230504685617648197649),(80,85214298890254),(81,56221765740376878754291735),(82,131951059927073),(83,1085494515534733454),(85,842269347316768798),(86,16107331696),(87,770172164820566063),(88,7711585796857854591121),(92,131956831371311),(93,1035928528602734689),(96,1040434330005020807),(97,463901001410535466),(98,67128488540726146973396103713404551202),(99,123707273224246),(100,9335137935332045414432),(101,1139547611097038878),(102,12214255649),(103,131953945895024),(107,134702389682331),(108,113801601212438),(110,64987511238522682488291475),(112,15503638614),(115,1040431573171953687),(117,8301854571868054609943),(119,16711630971),(125,132500815093791),(132,9150666050926625734753),(133,53332488683552),(134,123147517157401),(135,1135007169373913142),(136,9335137995266167799991),(137,15101263905),(138,53332220182560),(141,56826413324833400894414988),(142,1139510773296545907),(146,123614694350583922761637902),(158,111063157932170),(159,963880281756033139),(161,112712425103475),(162,30225064158939170161885194),(164,534852967607865303783185719431),(165,963884132261617799),(166,37178933583177474428526617),(170,1761394),(172,139103322185943),(176,72845455409661261185933454),(177,35737886392352),(178,17594266632214),(179,17594266632206),(180,17594266599438),(181,247715023680618510),(183,138550948626493),(184,4464575984431777832985),(186,544971293066715168),(187,8188125263),(189,2028456387322359838346022978994186),(191,15033565217),(193,302093943761077187263253110816),(194,6899870461334609199135),(195,1085497266796888209),(196,837769593967460406),(197,83572547919905),(198,1139547061341593715),(199,1892466),(200,138552894513267),(201,123708950945945),(202,495422350444249102),(206,36574249190841887035416598),(207,136905372737696),(211,27381252195),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,553999935684001830),(217,1098993769745629283),(218,2039922),(219,95117554827398),(220,99515601338502),(223,63229502545979),(224,116562125267083),(225,15100747921),(226,1008886590141939745),(227,132505379938449),(228,72544035516921804626026611),(229,132506251927697),(230,7859263322892843270280),(232,11031603344631304355874),(234,10847144907794660253702),(235,1080966727188471920),(237,1135039062660997255),(240,824254950284402785),(241,131948912320545),(242,13758849181),(243,1035927981531660455),(244,8188125231),(245,8486344547104015368326),(246,102816082485383),(248,302092128416821739677337133103),(249,927821796849270799),(252,16980025523),(253,131951261253742),(255,1035919732711039073),(256,9335174016365329604686),(258,15100772385),(259,13893181582),(260,70427898747188300177637512),(261,544988887064903712),(264,272377034186562443665748516881),(266,131953677459568),(267,9187564042676491387087),(268,90069032106221259437998118),(269,8486344547104082747565),(270,8338838115515615297562),(271,7600878292668978028559),(272,4464548963385379913745),(273,8892393620045468876967),(275,495422350444281870),(281,508960090381475872),(282,98967926169768),(283,16980517037),(284,126452024860702),(287,76169189635252962353954964),(288,1116994974383554617),(289,495421800352890894),(290,35738154827808),(292,9150512881256066441231),(294,842269341948248096),(295,30790016876566),(296,35738154893344),(297,30790016974886),(299,927827290380050463),(300,1035941726029996062),(302,131955221258351),(310,115461204443282),(312,2914878327861612371993),(316,2271877479334687806636249575604240),(317,2271877482961575959455378239143952),(323,72845455256526777952116872),(328,15168258187),(330,72846525437937515333279914),(332,517944196267687955),(333,69520835506110756309753871),(334,842270997188829263),(335,139104395993248),(337,102816485367922),(338,1035907085977788447),(339,136354475212833),(340,16711598166),(341,102816350888050),(342,819754100241612915),(343,56221839838157080735432850),(346,30239925518358),(347,123709487816849),(348,1013393482733314071),(349,67078330392679),(350,8188207183),(352,4612203968122623287322),(353,76170813065839330475040839),(355,7969808679346279465096),(356,211686776753012750),(358,8855121764100958593055),(359,1085466478256726191),(362,544971293066723360),(363,72543149739887109530312736),(364,68727597850734),(365,436866758121570326),(366,113261979492416),(367,132506252337312),(368,9335169526510873321641),(369,20273059660432042119401636870020800558),(370,9335169526511208628397),(371,9335137992515979124850),(372,1139543208419590174),(386,55315034689386229911437448),(387,14429692051),(389,16979959965),(390,131955220758575),(391,1823976541990764550),(394,131955288072304),(395,7896026175310087708686),(396,1040445325121503367),(398,117659959230487),(399,69521499733057132445687840),(400,1085494515534741673),(401,132502896615590),(403,14942074387581001416719),(404,1135039057291722886),(405,549472143847800858),(406,4243043903368260214809),(408,12550824083),(410,8188182587),(411,14429667442),(422,1499250),(434,9597501504),(438,562985691509047338),(439,139104664068210),(440,508942495175229478),(441,1841990940500246534),(442,4501298320399321505818),(443,265729972281516054),(444,1837523629186318408),(445,102265118417006),(446,136349643374625),(448,139104396001487),(450,9335169517710417797235),(451,1080977166776803392),(452,1769933346462318598),(453,74961665795221624745287738),(454,52896629219937262216929302),(455,98967590600768),(456,563016478237302816),(457,15089702383366206349318),(458,15089589791726120427526),(459,544983387358937113),(460,1085497267132694729),(461,15101198369),(463,14942425704640249831496),(464,119311374565491),(465,9298276029016866521177),(466,3800421123141765816351),(467,14228750536),(469,355810761995796494),(472,12027736550504451858438),(474,16980516925),(475,1008920128266493985),(477,118211392954503),(478,14351814606019314769930),(481,15052993577442286829597),(482,1049465171377447046),(483,34456525915544701768908806),(486,9335029892379953258648),(487,136904298438801),(490,139104395853993),(491,508942495779258400),(492,1135009370343432208),(495,181424519471114),(496,123709554925713),(498,119311240405195),(499,508933149326360590),(501,129756130787467),(503,16711630958),(504,1035945575864393792),(507,2028471242300673572443619741220870),(508,62266394973562410019053594),(509,72844680538322124993282214),(510,123315045737123898165157920),(511,272373105841875619952715841550),(512,131951059410991),(513,15235440754),(515,1013409982253522998),(516,26599578129825669979562006),(517,64469789108232476598198605441363394594),(518,495439944778072134),(519,495439944778072078),(520,53332488618016),(521,495439394686681102),(522,8188207151),(523,8855446028771687522337),(524,15235178610),(525,544983388365709337),(526,119311441690777),(527,1067469673812541582),(531,37783470306985980824322080),(533,355810211233259546),(537,134705409843314),(539,139104664330354),(540,544999333566095415),(542,116562259992721),(543,941312800562167822),(544,15033630753),(545,941363929933275206),(549,66528238829624),(550,123709286916241),(551,72845344589573134576918664),(553,2535548817784198423395765091368994),(554,810744151738220686),(556,123709286916303),(559,1134990677236408344),(560,66528238960696),(563,1117005969499996217),(565,62679612252190),(566,131949582999582),(567,13893034094),(568,14295916658),(569,6862891392148342824974),(570,963886882650996851),(572,97311141625888),(573,12013748338),(575,7896026202244900970522),(576,8187928623),(577,1139547611097301070),(578,1134975282328117279),(581,131944684052510),(584,138553565610017),(585,698111270704111638),(586,78617229123610),(587,48384350765078),(588,48384350666774),(589,47834259308566),(590,64383085352811203048644743),(591,97311141593120),(592,126457662619695),(593,126457662619678),(595,1085491219147604166),(600,563017031416119356),(601,1117019165787865203),(602,136904298930380),(604,1085463728604979335),(605,292766965087731744),(606,65289410557456870878118033),(608,1103499570611110003),(609,698121168188039223),(610,126458870415393),(611,1139547061341495411),(614,1135039055814598703),(615,1080977165501472815),(616,8486430115491096485970),(617,15436898419),(618,123708548259985),(620,65288746528717261354746001),(622,4501523500381562552346),(625,851216067660742688),(628,1139547061006008435),(629,123709622419609),(631,1139547610761756872),(633,61057616682885269330567226),(634,8486434621845811880075),(635,544988886527975456),(636,67078330368065),(637,391843957598109727),(638,123709487841433),(639,72544035516921804625961070),(641,139104395927756),(642,139104060350578),(643,8486430117694683340827),(644,1008909130801438753),(645,117661972906099),(647,436892596644823057),(652,950359589014364275),(655,23757471843),(656,9335169523761154588851),(657,111063224967282),(659,136903761952921),(661,517946396499173398),(664,98968060395688),(665,112163609067634),(667,10537295986),(669,67077793079343),(670,544997684231733304),(675,842273747646120104),(676,6899902034917157068915),(677,819754099772031030),(678,292766414593564689),(679,123705595469969),(682,98967590625448),(683,544988887400505376),(684,9335137965572373356599),(687,13282160193960348811304),(688,8389509179),(689,1139514622124163105),(690,131949046652958),(691,123707608793245),(693,999534),(694,9150404751430273728542),(695,123705326968862),(697,1117024664621465768),(698,292766964349526048),(699,9150670557827942711496),(700,6936818044912748806259),(701,74962256289192566078259256),(703,842273747042107549),(706,693614821123940366),(707,132506251927705),(711,138550948356211),(718,1277985),(719,123708950970513),(720,139104395862223),(721,968390482009923719),(729,14905473675745324285998),(731,76473708761177622731669619),(733,129757540212911),(735,9187564032779678744752),(737,102262836715550),(738,1085495068646383831),(741,7637789811713487462515),(742,123709555376335),(743,1067421839351775292),(747,5756041752418271371295),(749,1085497268072161425),(750,139102516641906),(753,14430060658),(754,842273747041992818),(755,562985691509096496),(756,6936818046562150465651),(757,1103481976277581939),(758,132506251952281),(759,6899902032168378056819),(762,14564319436),(764,139100368904306),(765,7748127963547710390351),(767,6899870498173819601010),(768,1139543212379463849),(770,12214747222),(777,846764701413179539),(787,131953543487632),(790,74962256289203559986815006),(791,1080949679992610849),(793,113259898847265),(794,136351656902713),(806,4612235521359776063548),(809,1139543212044017839),(812,132506319446221),(818,4243142982560129671193),(824,4464621025927757422624),(827,508942496047685664),(829,508960090113048608),(830,463901001343385614),(831,355820106770726929),(832,4169256924873861881881),(835,8486466158039661658246),(837,14315123789751604543522),(838,16712040618),(841,15089887040847405711394),(842,549472143847866410),(844,74962256289207965280682014),(845,1783493630414962746),(847,15168299147),(850,517946946456313882),(851,3837386685927263756335),(854,932325396946477102),(861,80273610948638),(863,3252579),(871,132505043869835),(873,1080944184179867760),(876,16175087821),(880,1134992874514653248),(881,132506251952273),(882,391843406298734618),(883,508960089509019662),(886,396364600662482975),(890,508950743660183566),(897,1085497266461343889),(898,1135039062660833455),(899,124258706997422),(905,10470228001),(914,851283145722814619),(922,463919145969926223),(929,15033663521),(937,139104932765884),(956,819735405792378934),(958,837749804301860922),(964,65289410679054060817121415),(965,1135006073687965820),(967,14430150810),(977,131955220668446),(980,4538444013425616412704),(983,4538254862239320457233),(984,102816284008602),(988,6752269527285920596103),(996,544999333096513592),(1008,127007485706375),(1071,139100771729565),(1085,508960089509019718),(1086,131956832059503),(1089,1135030263882932320),(1090,131956831797359),(1092,3800470679781707800623),(1093,9150621011627119288416),(1099,10470162465),(1103,544971292731129894),(1104,752161617890566242),(1105,1720527),(1107,139103321686049),(1108,102816082608270),(1110,1040428282691068039),(1111,355825057190502431),(1113,1085463728873414798),(1117,1013423728900579470),(1118,396364601467789343),(1119,9150620989088540139584),(1122,508950193299922958),(1125,4612122903329330626591),(1126,8188182592),(1129,139104396001482),(1130,2914833287466285522966),(1132,1085491219751624864),(1133,1139513522008596634),(1134,623984044054726185638930153503),(1138,1139535512979595432),(1143,80273610948672),(1146,100063678767134),(1150,1013426478417297472),(1152,74960263297668294092652576),(1155,9335065930524431892640),(1157,963870386218524806),(1159,9150593984536427307062),(1161,1117015865104793657),(1162,563016481593065532),(1163,9150422813657874776121),(1166,102816149790886),(1167,7600567518458716618784),(1168,113259563843727),(1169,2914833287466285522969),(1170,136351656124446),(1172,1080943079768596510),(1177,74962256072953258880270366),(1180,126457662529566),(1182,1008919572671488015),(1185,14362976371),(1187,1080977167783157775),(1189,37783396411907901363773471),(1190,1117019165250486383),(1194,4058499894839288782862),(1195,9150670557827942449320),(1199,117269494144196338226946082),(1200,122105197422654854925770786),(1202,1135039061385666699),(1204,16980394189),(1207,131956831281216),(1208,14362001441),(1209,136351858475181),(1212,14094393491),(1215,1135039062928752751),(1216,968387732895285383),(1217,65289669010057027776749704),(1219,1085495068646301872),(1222,15101141152),(1226,1135043453391888414),(1235,132505043869838),(1236,9150404801458388541468),(1244,123159127375905),(1246,16980074669),(1258,13893157006),(1259,1695898),(1261,72846488503903778604712080),(1262,16980476085),(1263,15167774859),(1264,463901001410535438),(1265,544971292731113504),(1266,139104396001450),(1267,3210089283434741751825),(1269,932356185352691847),(1271,517946396499173414),(1272,102816485294234),(1273,16980541681),(1275,96218677321870),(1282,76171477040473068213239840),(1284,1085481323139809415),(1287,132506252411087),(1288,14094557338),(1291,1134992876326101023),(1294,1085468127255675049),(1299,68727060938811),(1302,851282596235452572),(1305,139100771664029),(1309,508960090112655377),(1310,1679514),(1311,1035941176476033082),(1312,553978492321464352),(1313,6715263390866586460175),(1315,553960348433203222),(1320,391843957598208031),(1326,102266863312926),(1328,139103389212877),(1329,72846488431801645016768544),(1330,139104932552885),(1331,8892168412026620747834),(1334,927841586246377526),(1338,1139544856949137563),(1341,126457662529600),(1346,1654811),(1348,4464621029227030503494),(1349,16980517045),(1352,114363102478471),(1358,113259361976353),(1360,103366643802266),(1363,4243142982560129671199),(1366,1035945575999725773),(1367,1720525),(1369,57128423418805974448898184),(1371,4611978784841914384401),(1380,252231819058208790),(1388,16443416783),(1391,123708816728209),(1395,1040428282691272873),(1402,544983389170819097),(1403,698105774689484831),(1408,792729753094414482),(1411,1532043),(1414,139104395796656),(1417,8486322025257252274310),(1420,9150634522432981614804),(1422,1040445326933483655),(1423,896312544523829383),(1424,1654931),(1426,1085463728604979342),(1433,16980541645),(1436,8855274888140710928435),(1443,4169459592354651783182),(1446,15168299178),(1451,8486511180284925698087),(1455,15168282794),(1457,79170139185167),(1458,113259361722383),(1459,508960090113040416),(1461,34156212980569307139530766),(1463,1080966175620202523),(1464,132506319282349),(1467,113253993013263),(1469,98967590600734),(1470,837768498281513018),(1476,950316152130297935),(1478,842269899086971035),(1479,100611824230464),(1480,111063292403859),(1481,4058576456583313965070),(1483,102816753819818),(1484,101716571013289),(1486,96218878623886),(1487,508942495779250208),(1489,139103388950701),(1493,139104396050608),(1494,52895891710510119625957409),(1502,124258371461295),(1504,792729753027223687),(1508,1085466478122491934),(1510,1035941169831927838),(1511,132506319184045),(1512,13557276811),(1513,1286283),(1514,1085466478122246174),(1519,139104597450940),(1523,9150422813659485626426),(1528,13960339598),(1531,138550948356126),(1533,562985691509030944),(1534,391843406298734606),(1536,1080981022584717456),(1537,55616380669045303061651592),(1541,15503081502),(1544,8855364996965891448886),(1547,927841582420713487),(1548,85768417058849),(1551,102265051635847),(1553,123708951093393),(1559,9298276032309361516649),(1561,1035945575999725768),(1569,139104395567261),(1572,124806650757288),(1575,9150404784419448447030),(1580,13557522589),(1585,127001982623774),(1587,1139513522210095258),(1589,37783433413509929845137437),(1591,846779546028318867),(1593,927840490828922958),(1595,8486430115490425069607),(1600,1008905284121591904),(1602,963870386016215063),(1604,614087779435331775747003375647),(1605,5792975772962337333281),(1607,3800421135787424604191),(1608,355810211233259542),(1615,355810761995763743),(1616,544999333096521784),(1622,62264992867878327208501290),(1623,1035911484024561697),(1625,463918595744325646),(1636,114363102257297),(1637,1040445877024596103),(1639,96768768483467),(1641,1695891),(1642,932345739992227975),(1643,13960339591),(1646,797205857883873312),(1647,132506252337287),(1648,4612230989720387510304),(1651,460557220002388177728395755551),(1652,562985691509096480),(1653,6530642833789474390030),(1654,76169041809058652980764698),(1655,115462278193299),(1658,16174915754),(1659,842269348726972551),(1660,1035951623716331725),(1667,1139543212379472041),(1669,126457662529583),(1671,16980517052),(1672,1121528812259319953),(1678,824254950418817166),(1679,6715006691184377847834),(1680,819702965232467994),(1683,7600878261333567856672),(1684,131955220668463),(1685,1085481872895901865),(1687,1139543212379414673),(1693,62264992764290038153609247),(1694,3209999211442194341917),(1696,9297451779564207603742),(1697,436884901741330463),(1698,846779545893945483),(1699,10469777441),(1702,14429937811),(1703,9334831712004035788945),(1707,3800385093794521276447),(1708,4464580493531110973495),(1711,9150512902143969075257),(1717,8855473083357954695207),(1718,657601420891791393),(1719,102262836715584),(1721,36573806509518714615291935),(1724,927843781712404495),(1730,111611772813446),(1731,10201341985),(1733,126450683093025),(1736,9298086840441269624910),(1738,131953677680751),(1741,1720459),(1748,1135024762096869462),(1751,698125016478736426),(1752,116004383023174),(1759,4169428079254035619857),(1763,842273747645841542),(1766,1035951073422860384),(1767,1135033563760001135),(1768,8486150853280932290575),(1770,4058747614811778531342),(1773,1135039055748030576),(1775,8707800065326412341423),(1779,1080990366889271354),(1780,1080990369439408224),(1786,1695771),(1787,1080966173405634672),(1789,9150666047630171045977),(1790,1116994970424639603),(1792,1117024664419237999),(1794,116004315774998),(1795,4464621008332886638617),(1800,463918595878543382),(1804,8855473063568490938479),(1806,463919145969901590),(1811,2914878323462559227926),(1825,355810211166109718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2554812 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97c157820308a9 0x186c27f834c82af 0x55c3138c2304ba 0x97c00488a9173a) (w 0x28fa0e9c1df00e6 0xe642bb422b8976 0x97628883a10afa 0x5bc2b5822b14f5)) (q (w 0xd40268587112e 0x98412e84510782 0x12e40de825f04c6 0x337c30e86110c36) (w 0x2e740ab8a8b0b1e 0x77c03988a90012 0xe32026c1d3069a 0x77c3ac8611122e))) (q (q (w 0x1cc24f825e82af 0xc0443941d383be 0x74c3088bfb0e62 0x134074810102ae) (w 0x1cc454825f04c6 0x9c16e415783be 0x1c2b5815703a7 0x163c02681070012)) (q (w 0x55e0ef80731152 0x1e004800703a5 0x1c3d185a90599 0x2c9445d856b0c66) (w 0xc42c7815700ea 0x22a402681070202 0xf320abc1df00e6 0x34744c6845506c6)))) (q (q (q (w 0x5b403a87130226 0x195426084e483a7 0xd9c54584fe8457 0x307c30d80090456) (w 0x41c0ab8b9d06f6 0x77c03988a9009a 0x1ec54584548457 0x138c32b407b90fa)) (q (w 0x108c222857d1bce 0x8ac003807b0842 0x2e740ab861b03a6 0xc412f826304c2) (w 0x22a402681070202 0x1e1a681df00e6 0x5e4422854f0e55 0x1dac31780a50302))) (q (q (w 0xfb403240319002 0x5fa039ccd7009b 0x332c6b6407b8a02 0x35b2083c6cf0892) (w 0x1ab44ea83bf00be 0x1ec08381e30b56 0x55e0468bac820f 0x78c1428ccf1ad9)) (q (w 0x16c4038807b0b52 0x22b428081071372 0x16a403881e3050a 0x1ec08389b90b62) (w 0x6043ac407b8a02 0x12143b841078fb6 0xc44293812083a7 0x8ae0358d6c83c7))))) (q (q (q (q (w 0x242c06987b1047d 0x484601850301fa 0xb6402a40d381ca 0x16b425786ed0ea2) (w 0x8245d54055875a 0x1544dc40fd8a06 0x34742128449019a 0x78c153847d017a)) (q (w 0x113c07280fd03a6 0x14040bf80431a8e 0x156141816d1b0e 0x6f4309891d06d1) (w 0x34c0fe82830376 0x3f40de808d02ae 0x351c021844f01ca 0x5b46c3817f0506))) (q (q (w 0x1546c540d38a02 0x1564b880d3014e 0x55c081822b0169 0x15425f80490232) (w 0x361c021844f01ca 0x14040bf82831a8e 0x34ac1d3405582da 0x10c2278055038e)) (q (w 0xa0c0bf8d871a8e 0x18202ac50102da 0x18ec2b540a78c32 0x3f62d68dd481a7) (w 0xb52090cb390fa5 0x9ac00e41578696 0x40c01b82c68377 0x7f65fb856a83c7)))) (q (q (q (w 0x2842104c1cf049d 0x26e2115c4770262 0x554010808f0902 0x2dc0468071026e) (w 0x5b43a1841d00de 0xe6c0bf8441006e 0xe6c220841d147a 0x2c1dc8982811f)) (q (w 0x2e037806d074e 0x183c101861d0625 0x47c072800b017e 0xdc04781e30232) (w 0x11043a1817f0206 0x1f8a005c16d0736 0xadc03a408f820e 0x5fa05fc713016f))) (q (q (w 0x41e0b6807509fa 0xdc22082b70e25 0x13f405f4107820e 0x8c1f340bf82da) (w 0xb40e7841704d6 0xc4c1018bc100e2 0x18740aa860f019a 0x1864262811f03c6)) (q (w 0x40c08c80e5038e 0x1d0c220810702da 0xc400580bf02fe 0x40c08c80e5038e) (w 0x1d0c220810702da 0x40e00580bf02fe 0x2c25f83e518b1 0x2fc22081030e86)))))) (q (q (q (q (q (w 0x41c1bd85e2820f 0xf944dc80310b52 0x40c25f81c7087a 0x2fc220874302fe) (w 0x11dc677400b8016 0xc45e881c48063 0x1d0a018c7430016 0x74c42540bf860e)) (q (w 0x80c252811e8207 0xe9c0078045016a 0x38c0728d4f083a 0x4d403183e91b36) (w 0x40c0e2806b00ce 0x1104005816d017e 0x18e018817f0e86 0x3740a982bf047d))) (q (q (w 0xfcc0e280df08ee 0x1d0c220800b02da 0x4c40e240678c86 0xc40318067026a) (w 0x13f2018c00b0e86 0xc405b803102da 0x1dc2018c031040a 0x5cc3ac4063942e)) (q (w 0xa1403840678e76 0x18fc0338d6e816b 0xd640a740678042 0x4cc6a240b781c6) (w 0x1b41ae811b038a 0x1104018800b02da 0xc2036c17f0e86 0xa7416c40bf867a)))) (q (q (q (w 0x187415681c11372 0x55425f84cb054e 0x5fc2208133001a 0x1d0c01883610206) (w 0x17cc2e783ea81bb 0x41c30782a6820f 0x41426c410782aa 0x6440838102820b)) (q (w 0xecc02e410782aa 0x26e414e856a80bb 0x142407283a700ba 0x37408282ad020e) (w 0x2fc1a183610322 0x3c006815502fe 0x11043a18133016e 0x8a4036816d0062))) (q (q (w 0x37c0a8400d8062 0x5b400681c5025e 0x1d0c22080310016 0x441508038801b) (w 0x37c25e8043074e 0x1074024812f01fe 0x34035806f038a 0x11043a1817f00da)) (q (w 0x2e018800b02da 0x225a006c59d056e 0xc4005800d0ace 0x16ac0dd400b82da) (w 0x1436483de801b 0x3e1a18174800b 0x1c2018c27f00e1 0x61403840398082))))) (q (q (q (q (w 0x53417d8a508083 0x12632287c88087 0x1c202ec4090229 0x67424b402f805e) (w 0x1b6213810a80d7 0xfda015c02b00e1 0x42c08a88210f0a 0x5a4028801b00ba)) (q (w 0x6e24c849702ca 0x210a037ce1d103e 0x176037882500ba 0x1262037c24d00e1) (w 0x1c202ec05d179a 0xdfc17140b7977a 0x5aa06ec52b017f 0x1a8c1c48081025a))) (q (q (w 0x14ac15a82f903aa 0x1dc05040e5852e 0x1f1c11086f681ff 0x37606e8bfa820b) (w 0x1be2083ca8b16f5 0x29b43e8410b93ce 0x1ae07c806a822b 0x15aa08cc2150da5)) (q (w 0x379c2b5411b8b86 0x4ce13f821a825f 0x90a09ac2bb0ed5 0x1f420a6c1a30342) (w 0xea0a7c7d30b4e 0x16b43e8403b84fa 0x25340ba811482a3 0xd8c5ef418594f6)))) (q (q (q (w 0x4143eb419d86de 0xd2c2b64105921e 0x68e3ac875b0343 0x28e07c80a30f8d) (w 0x70611985571055 0x212a0d0c1a10ee1 0x74e42487cb19c2 0x20ac3e38ce11059)) (q (w 0x31220eac7f50fbe 0x298a0f1cc430bf2 0x8562f9834b0b9e 0x161c12b421b888a) (w 0x177a110c6331372 0x244c55341a7834e 0x70c3954229819a 0x35e40dd4243814a))) (q (q (w 0x24e04a80928377 0x1392126c41b0e39 0x2c341d389f3090e 0x2adc4164257898e) (w 0x12dc229841084bf 0xe7c36d427d9942 0x9f421c864d0abe 0x328425b816304e6)) (q (w 0x14e42c787f10be6 0x1f043f7877b0fca 0x1f8c3ef842f0482 0x1fbc3e086f90192) (w 0xc3a13ec61b0b6a 0xed4122427f81ea 0x131c2ca89db04c6 0x9fe095827e853b))))))) (q (q (q (q (q (q (w 0xa86465863f017d 0xade42c87d710e6 0x314187812d0a1d 0x9cc56480f101ea) (w 0x1c4414b82f704de 0x14e43ec87a110ba 0x186408240c58c7e 0xadc062894b0c36)) (q (w 0x186c13e829d140a 0x16cc096827e818b 0x20b42b582c10a56 0x3143c287c708ce) (w 0x18fc30d85b50a72 0x1202062c29d04fa 0x97c37f40f58c7e 0xa740e980c501ea))) (q (q (w 0x2df2062c61b04fa 0x8dc5458a671a0e 0x97e2c7856a820b 0x16d413c81f708c1) (w 0xd443bd87e5013a 0xb542d887f106aa 0x1fc42f9890104be 0x1fbc3e08241020a)) (q (w 0x416062861b0fbe 0x2eac2a585451745 0x10ac03882850c02 0x139409186a50f8e) (w 0x2a2c32b84870686 0x16542ed83a713e6 0xa845fd41f7898e 0x9be3eb887310b2)))) (q (q (q (w 0xdb416980570815 0x9bc2d88c9104a2 0x1f5c43982970696 0x15e42c879d1056) (w 0x7d413c82310961 0x17cc1c88bfb19d2 0x1f343bb87d90696 0x7bc4f742318c7e)) (q (w 0x16d41a3834504f2 0x21743d082f7013a 0xbdc46589e302ea 0x7dc02b80f50462) (w 0x186c062809d020a 0x4140fb81d50b6a 0x7dc0e9861b018a 0x15e30d80c5020a))) (q (q (w 0x59a062c1410465 0x31416d83bd0102 0xd4c1a782750d16 0x1cec040c17502c6) (w 0x1f0412082bd0042 0x1fbc3bd87e50c36 0x15c3f587df0fc6 0x3d60df886a818b)) (q (w 0x1b4c00a8393034d 0x2dbc2728bd308ca 0x2b43ca863f0246 0x2b437280a6815b) (w 0x6fc29c81210fa6 0x41606280570c36 0x186c3e38183014d 0x15c08288271056))))) (q (q (q (q (w 0x207a053c0c50c7e 0x3140538845037e 0x1f940dd405780ae 0x63a053c5a90ef6) (w 0x3fc2e5405780ae 0x3fe2d08072818b 0x192082caf709cd 0x139a090c3ed163a)) (q (w 0xfb40908065018a 0x13a202bc18f00ae 0x3e400d40c58b2a 0x1f0c30c8061095e) (w 0x15c3fc88050c36 0x186466980268037 0x48602b801b00be 0x18407c849309cd))) (q (q (w 0x1fe409087c30c32 0x6e00d83ed00ae 0xddc39785870e99 0x1fbc3eb80f9065a) (w 0x5bc0ba405780c2 0x161c5f3806a8243 0x1843e080c90242 0x6c30d861900ae)) (q (w 0x25cc068804a80af 0xd9c1368c1f0b8e 0x13940a38a2d0336 0x1444243848f08ae) (w 0x3144f98a8b0cae 0x12e14f8595031a 0x34639c89a9154d 0x144422b821f02cd)))) (q (q (q (w 0x34409486a5008e 0x18d455340d182de 0x12c0688587080e 0x6c30c806100ae) (w 0x3d43f7404b8c36 0xaf43e940579056 0x1c6c02184f881a3 0x3e433f86f90386)) (q (w 0x1f7c3f587c10b52 0x34631f80d08087 0x15ac37285a90159 0x10c31f80d1052e) (w 0x14e402b861900c2 0x2b600d861b0096 0x2b43e38467154d 0x15c30c80610086))) (q (q (w 0x63c00d861b0096 0x4f456c8a748087 0xfb428a85cd09ce 0x1254211404b80be) (w 0x19427383bf0246 0x1c72021c04307da 0x1b1c1d880ed007a 0x10941e4801f0726)) (q (w 0x139c1ee840f115e 0x16c421584730246 0x6c29c8b771922 0x10c3fa87db0efe) (w 0x4ac04280e48037 0x18407c816502d2 0x6c30d87c30c32 0x20143ed877f0a72)))))) (q (q (q (q (q (w 0x6e0c780430fea 0x18401381050f85 0xfb402f86191642 0x5ea00dc0430036) (w 0x119424d8497095a 0x48c096812b09ca 0x10a42c2401f9c86 0x16a4721801f0246)) (q (w 0x25c430d8228803f 0x6c0c0800b011e 0x10e2248072807b 0x142a02bc0370399) (w 0xfb44518065093a 0xf601e818e810b 0x2b60b686e301f5 0x294068c5a906f5))) (q (q (w 0x34439540ed953a 0x5e4076854f0c66 0xf400d8205015a 0x3b629d807081a3) (w 0x111c58e82430df2 0x3441f6807300ca 0x2b40bc817d00ce 0xf60c7801b007a)) (q (w 0x2a2c6218d2f071d 0x3540228ab281a3 0x139409f823f02a6 0x1f403d813101be) (w 0x1104005816d01a2 0x1f6c2ce87f902fe 0x35b203dc01b007a 0x142c59084e100ae)))) (q (q (q (w 0x7c20780e907ba 0x1fec3bf816d16ee 0x16a43fc817f0882 0x7e00589710fea) (w 0x22f41d7846901c9 0x186c06680f90dda 0x1ec4008387003e 0x1dfc29c87f517a6)) (q (w 0x1fe4257859d0fb6 0xf4402800b12e2 0x2c0b680850036 0x63c00d817f0882) (w 0x1fd42d488cc803f 0x19c01e80ad1002 0x3b202bc01f0036 0x15c1f68065163a))) (q (q (w 0x2b440087db00ce 0x63c01e801b003e 0x155c0e0886a8037 0x55c03587d8803f) (w 0x98c00e403d895e 0x1ae0aa806080af 0x1ee37c821100e1 0x1d2042c12906e9)) (q (w 0x3460b681930b3e 0x2ec0f084b919cd 0x1fbc3f187c1147e 0x36bc27240d58fbe) (w 0x27cc32b84870686 0xf7406a863f018a 0x16dc4f28581041e 0x35600d84d30b2a))))) (q (q (q (q (w 0x354072c0c90fdd 0xa0c2ac894c81db 0x18fc5458555066a 0x134c2db89e501da) (w 0x35606a82370036 0x35400d84d30701 0x3b66fe856a81ab 0x1f7c0e480a700e1)) (q (w 0x90404040a78fd6 0x8439d80a70f82 0x1f9407687df0ad6 0x6c06a87eb0ef6) (w 0x15ac010813c8103 0x206040805f07da 0xea40308dfb1b61 0x1b4c4ea898109c2))) (q (q (w 0xfb402f83150126 0x20603e80808127 0x206040807d0fc5 0x122425d83430161) (w 0x98c60f84e108c6 0x33542738207083e 0x25a405d8cd7012a 0x29e26983ed0b02)) (q (w 0x60c03083bb00c9 0x198c053814f0126 0xfb47008de7110a 0x6c0408de910fa) (w 0x1b94030408181aa 0x29e040825e8127 0x373c1a589151299 0xf443c440b1947e)))) (q (q (q (w 0x854157845b01c6 0xbb418087210202 0x12e418f8d9105aa 0x2ec0f0861d0012) (w 0x342c0388dcd0b1e 0x35651f8dcf0696 0xd2c2d681750fa1 0x2c436c80d503aa)) (q (w 0x29c51f8dcf129a 0x2c6040801b09a6 0x2fec1318cd500c9 0x2fc3eb40d587da) (w 0x1c46748bfb01aa 0x21943f788730b5e 0x38e2c7801b10b2 0x2ec66b85c119a9))) (q (q (w 0x8ac1dd877c81db 0xe2c03040f580be 0x13cc635873a820b 0x3b408283bb01ea) (w 0x16bc03883ed0b02 0x134c3f887e90be6 0x29c071858f0036 0x130a07ac0810162)) (q (w 0x11dc1158a1102de 0xf403083bb0356 0x12c201ec05f05ee 0xf43ec8c4f0696) (w 0x16042c5858d01da 0x38c07a870707da 0x2042c7801b09a6 0x244a01ec0a70162)))))))) (q (q (q (q (q (q (q (w 0x16bc0388ce901aa 0xf43f188431096 0x20400d80b1014e 0x76c02f8e18807b) (w 0x134c2b5887d19a6 0xf4040858f0036 0x92421f882a807b 0x1d341f08a0f0a22)) (q (w 0x283c4a64081810a 0x83c28183dd0102 0x16544f284c70b02 0x6c6fe803d09a6) (w 0x15aa040c8730fde 0x6c6fe80811c02 0x1d1c2c387288103 0x121c0a384e4810b))) (q (q (w 0x27cc54580c506ce 0x2f3c28185151a1e 0x6c26985b7098e 0x9745a640a7807a) (w 0x2c622284d30c3a 0x1f62062c2b90a55 0x161c3f880c50162 0x2c62c387310602)) (q (w 0x17242cb84eb141d 0x1cc412280c584c6 0x5bc12884450602 0x29c2b58dcf0162) (w 0x20601e80810036 0x2984025c5f50095 0x15ac4bf887d09a6 0x20601e801b0102)))) (q (q (q (w 0x343c51682e506cd 0x245c2bd40a79516 0x163c32a85f10c7e 0x9dc04f87ae8163) (w 0x2c40e186f90862 0x1f7c010873b0686 0x18fc2c781430096 0x70c03d409f9bee)) (q (w 0x94412089170392 0x1f943bd80a7013e 0x198c31f80210b1e 0x8601e801b0102) (w 0x1c026407b81a6 0x1c4397832d0fae 0x16bc01e894d0fde 0x20603d801b10ca))) (q (q (w 0x1d3438780c50a99 0x111404085870386 0xf400d87ef129a 0x1114039408180f6) (w 0xf400d8a3f013f 0x86c39040b180f6 0x18ec18087290b5a 0x18ec10a40c582ae)) (q (w 0x8b4410814481ab 0x59c1958dd100a6 0x111422b8d0b0a0e 0xd2c31d8bfb01aa) (w 0xf4010807b0162 0x20417f82fd0036 0x2c4062858702ae 0xf400d807b0102))))) (q (q (q (q (w 0x380451340538042 0x4ba040c7ef10d6 0x334c70c40b18c76 0xbdc0a7800712ca) (w 0x221443e80810c86 0x204058807b02ae 0x6c01e802100a6 0x846b7856a8043)) (q (w 0x14e141838e807b 0x6c01e8df514f5 0x13743e1407b8042 0x162c2c0820f01da) (w 0x1f6c269807b07da 0x29ec4b788051ade 0x1ffc01e85af00e2 0x1fe203dc01b0042))) (q (q (w 0x25bc53d807b013e 0x8600d8021007a 0x145a01ec2e105cd 0x210a03dc197089a) (w 0x57c0004081810a 0x841a6400181fa 0x31607287c08163 0x1f7c38d84d50215)) (q (w 0x28f41f68af50a66 0x1f8c272846509ce 0x3143f5855b1ab2 0x55403080b10f82) (w 0x6c3f787f10fd2 0x14ca062c1230042 0x1a2071ca3d161a 0x16544f986570866)))) (q (q (q (w 0x3b64d48a4081cb 0xfb407c8e111055 0x134207ac8650fae 0x1f2a082c3ed095e) (w 0x3d408287a9018e 0x139c19b846500c2 0xc9405880ed09ca 0x48c2b580c50252)) (q (w 0x15da062c0210036 0x2ec1058a09084a 0x1ca40e18708818f 0x16845f840ed9086) (w 0x3d60aa80610146 0x24a082c0a302c9 0x4863eb810b82aa 0x1ca082c0210209))) (q (q (w 0x12a096c20b084a 0x4b43e5404b99f2 0x4140b280f90096 0x6c090815500c2) (w 0x41601080b1018a 0x2c4082810b0fb1 0x1c2062c021018a 0x3354038408d811a)) (q (w 0xfd402c8004820b 0x3dc002ccb30826 0x4be010815480b3 0x11941f682c30935) (w 0x15ac07c84e509ce 0x190c091812f00c2 0x2c43e0801b018a 0x4c409780928263)))))) (q (q (q (q (q (w 0x3142b080b10f82 0x42c6fa8a3e8127 0x8400d834d0f82 0x3fc4a640c58126) (w 0x119a085c8731c02 0x1c0a097c2f702a2 0xed41284131850a 0x24c085834d025e)) (q (w 0x4f607f80210036 0x184025812d1bd1 0x42c09e887d02aa 0x4f6010801b0126) (w 0x184096809f1095 0x373c2d3886d02aa 0x6c085813d10ce 0x1cfa04fc0930042))) (q (q (w 0x4bc674410b8b5a 0x33840a7412f869a 0xd34090413d869a 0x4864a689d70246) (w 0x24c062809f025e 0x244a097c01b0042 0x37d4372413f825a 0x18409f8ce88283)) (q (w 0x484097834d02aa 0x8404980c5013e 0x33744c341218036 0x337c2538155078a) (w 0x31400d812f07da 0x4860908021013e 0x8404f813d0189 0x24c00d81211c02)))) (q (q (q (w 0x27e53d856a8127 0x13940728c4300a5 0x2332029c19d01c6 0x14c39e40c58126) (w 0x14e3ed81230252 0x14c05880f502c9 0x1f6c062863d100e 0x14e049802106ca)) (q (w 0x14c1c3820b00d5 0x24c3fc88050042 0x1840138d1e80a7 0x275c09185e319a6) (w 0x14a013c05f07da 0x24c010802714f6 0xd3405140278036 0x1841ee800080a7))) (q (q (w 0x1dfc091815509ce 0x55402980608003 0x843fa800102ca 0x6049801b0ffe) (w 0x10145f8801711f9 0x84013800106ca 0x16b404240018126 0x5e40b9887d0442)) (q (w 0xa940e18cae8043 0x146c22184e0804f 0x126424d84ab08ca 0x13842558b8880a7) (w 0x3f421283dd0a36 0xeb4029815d1966 0x14e005897102da 0x16541ea8505038d))))) (q (q (q (q (w 0x56c095800480d7 0x160058971075a 0x47c0d8810116ad 0x524140820300e2) (w 0x126c255846509ca 0x110401b816d0932 0x25c426283ad02fe 0xf741ff40938016)) (q (w 0x2c4b8846509c2 0x28c26c84ab0e6a 0x11040b680e902ba 0x28e005897102fe) (w 0x10341ee8e0509c1 0x140518093084a 0x2c4b8881f075a 0x543f1878d098a))) (q (q (w 0x222c29b8bd3038a 0xc2c640806b108a 0x220c0bf859d0bf2 0x40c0856b00ce) (w 0x11c421e40058036 0x5fc00288a300e6 0x16000856b00ce 0x1ae599843312d1)) (q (w 0x145460083a7120e 0x5b41ec8517131a 0x11c42fd407380ce 0x70c03d84250c66) (w 0x2c4b8816d0a2e 0x2b403980938b3a 0x15ac00280ed00ce 0x40be81790302)))) (q (q (q (w 0x167400280d10036 0x332403840058002 0x37a46e685af0892 0x292039c4c502fe) (w 0x2b42d388851846 0x140398021004e 0x16000801b0302 0x13642468b190419)) (q (w 0x1ee4144830903ba 0xdc1438305071e 0x32cc45f8425070e 0x1bb4074815d019a) (w 0x11043ff816d1c3a 0x20143fc84af02fe 0x2c1f887f512e2 0x4002801b0b3a))) (q (q (w 0x5c21e8bf08043 0x842b5806706ca 0x86002800102fe 0x2aba013c0530ffd) (w 0x9c3fa403780d6 0x8400080050036 0x42ce802101a2 0x2f40ff87f88043)) (q (w 0x2441428b250a2e 0x16bc07d844900e2 0x1ffc010896f14f6 0x40b68005100a) (w 0x161f780018036 0x863c6883f0039 0x58a00ec14d0039 0x9ac00e402784ea))))))) (q (q (q (q (q (q (w 0x9e179802680a7 0x343a035c5270e41 0x21c029406980d2 0x108c58f8b1280a7) (w 0x28e28f88a080e7 0xfb426982970439 0x11240488160814b 0x1f442d7807c8123)) (q (w 0x93c15983c6815b 0x1440e78083056a 0x20e269870680a3 0x1460b2805102d1) (w 0x1dba058c1550639 0x42c3a340bd825a 0x3462d3811a818b 0x79a071c76b0ed2))) (q (q (w 0x89403840e5848e 0x3d60ef807081db 0x1c204ac09500e1 0x96c038410183b2) (w 0x46e14180708217 0x1c208fc2470515 0x91c442412184c2 0x4ae12a80708253)) (q (w 0x1c2097c28100e1 0x1524038413d93ee 0x50e5738070827f 0x1c20a2cbc900e1) (w 0x2e6403841479602 0x53645480708293 0x1c20a8c8b300e1 0x31bc038415b93d6)))) (q (q (q (w 0x57e5c6807082bb 0x1c20b0ccf700e1 0x91c2db41639bbe 0x5be50e807082cb) (w 0x1c2034c24700d1 0x1154038405b80b6 0x60e550807082f7 0x1c20c6c7b100e1)) (q (w 0x16ec038419783ae 0x6c63298070834f 0x1c20ddc32100e1 0x1c9403841bf8632) (w 0x7161fd80708383 0x1c2055c0ab00e1 0x17fc03841c7859e 0x73627a80708393))) (q (q (w 0x1c20e9c70500e1 0xa5403841d583da 0x306060807083af 0x1c20ecc32300e1) (w 0x4cc03841dd83c2 0xe00180708267 0x36520efc1eb00e1 0x1c03841e1848e)) (q (w 0x15602a8070800f 0x20a0f3c60100e1 0x2440384083848e 0x7ae58e80708123) (w 0x1c2039c07300e1 0x4c4038403b8076 0x4c6005897080e3 0x88a0f6c5a703f9))))) (q (q (q (q (w 0x53c0c441ef8b32 0x12bc0aa8760829f 0x1d8c3b580d10a7a 0x449287690ede) (w 0x5fc06440d185a2 0x1c62ca875b00e2 0x594038893900f9 0x43b7875909a6)) (q (w 0x5142ac407181a2 0x2f540c34165833a 0x1d8c60c817f033a 0x141406485950eb6) (w 0x34403885950eb6 0x68a038c0010ede 0x335c64540d18002 0x30640bf844913ae))) (q (q (w 0x1d6c3b1805f01a2 0x43b587710002 0x1c45fb81ed0946 0x1c600082d10ed2) (w 0x1d6c3b480c90269 0x4d6670877081a3 0x43ad875901a2 0x1ec49483d68313)) (q (w 0xd2432a8733086e 0x6763b582510686 0x170c0ce8165014d 0x1d64038818917ee) (w 0xb4400089250eb6 0x62615d876882cb 0x1dac2b582df1271 0x11720c4c16d0312)))) (q (q (q (w 0x12c4c68093006e 0x19c5fb829f0a2e 0x2c0c48663006f 0x1da4038816502da) (w 0x3440d0404b8002 0x29a033c75b05a2 0x674034803d03c6 0x1c40338bf70b86)) (q (w 0xb44492875b0eb2 0x7a2033c0010096 0x19c0b6800b006e 0x43b4804b0b5e) (w 0xfc4126403780e2 0x401b876e8097 0x292033c3ef006f 0xdc07783ed150a))) (q (q (w 0x1c643e8de700d3 0x19c03881b5006d 0x24e17a866480e3 0x12d403a8adf0e25) (w 0x192052c11309ae 0x62032c3ed03b6 0x2bdc00c40a78282 0xf8c0b185c881a3)) (q (w 0xda089c5970876 0xb4405341638c1e 0x1a6034875902c6 0x56e2c085c102b5) (w 0x1a601b80690369 0x20c0bf80b50121 0x6d4168807100d2 0x111410b4069806e)))))) (q (q (q (q (q (w 0x1a60388069006e 0x163ac8a3f0009 0x8d41a1860317bd 0x83c58686950236) (w 0x1b642ca89e509de 0x24641080dc8107 0x16b442680bf17f5 0x6407c852b0122)) (q (w 0xa5c0418dcf0c1e 0x29ec49c82d109a6 0xdc07780050ad6 0x26e2002c07100d2) (w 0x3bc00284c502ee 0xdc0da8069006e 0x3bc03484a0800b 0x27a002c005006e))) (q (q (w 0x20e034803701de 0x16b439f85870e41 0x34f449c4085810a 0x183c00c8093010a) (w 0xb440418067147e 0x140348071006e 0x67a033c037036a 0x1c4002806702da)) (q (w 0x6c3ac4005806e 0x19e002807d006f 0x1a61f681eb0099 0x6c2e1856b0f46) (w 0x3243b84071800a 0xb443b788f502ae 0x6c3ad87590107 0x20c3ad4085800a)))) (q (q (q (w 0x24611b81068107 0x244049c9950895 0x20c0988055095e 0xb443b788f50ec6) (w 0x8dc0f3810680ab 0x62a041c76f026a 0x222048c16d0dc6 0x15404180910b0e)) (q (w 0x1400d87590eb6 0x170c20a405580e2 0x1400d80550ed6 0xd2c0f885e680e3) (w 0x2262fa8a0e8107 0x1c2048c6191286 0x2444154085810a 0x5fc02189b8813f))) (q (q (w 0x1c4047807d0b62 0x12021c08500aa 0x20c3b84037806e 0x131c281851480fb) (w 0x23d403e875a8107 0x5b4041863f05a2 0xdc03385b1013e 0x6c03880850086)) (q (w 0x6c6058055000a 0x16002860d000a 0x18c0be83cf0e21 0x37c23a401b8ee2) (w 0xde27281530912 0x38a021c47109c9 0x159423740558002 0x15400080050eae))))) (q (q (q (q (w 0x1430d875680ab 0x154038c00100cf 0x1844002814e80ab 0x1a402a81b500aa) (w 0x1d5c307800080ab 0x56c3434069800a 0x1a426983ed17e2 0x16f431c406980aa)) (q (w 0xe7456c82ed1866 0x160409585bf19d2 0x1a430783ed169a 0x101408984830fb2) (w 0x1f0402a87570002 0x1402384d30f86 0x143ab8001036a 0x43ab40478c1a))) (q (q (w 0x31a023c005008e 0x1dbc05d80950b2a 0x18408282631a82 0x11c02a861d0176) (w 0x43ac875b0ede 0x1a6222811080c3 0x111403480d50ee1 0x1d6c3ac80610ec6)) (q (w 0x11c02a80010ede 0x11c1a680470c22 0x18430d804680c3 0xedc05d8762808f) (w 0x2ab4275818a80c3 0x18422286e311b2 0x2c0b6876f0eb6 0x1402380cd00aa)))) (q (q (q (w 0x11c066861b0002 0x11c0668611000a 0x1d5c12c8047800a 0x40338001000a) (w 0x6d430680ac80ab 0x15400287c1008e 0x14a023c0550c22 0x23143794053909a)) (q (w 0x1d5a02ac75f16ca 0x24e42b5800514ba 0x60388001008e 0x184402380050229) (w 0x4306800107de 0x492002c31b0003 0x12dc1f883c30046 0x1dfc5b3887b0466))) (q (q (w 0x1d0c39e87f50ff6 0x1d6c40287f90f86 0xf741f6856b1002 0x134c0e9858b1466) (w 0x482023c00101da 0xd9435f855b0146 0x1a6c40088050ffe 0x1400080ed0c86)) (q (w 0x1b844ea891e80c3 0x77c09b80330e86 0x1fe41b2802f0242 0x11c2b580611002) (w 0x28ea019c00101da 0x5840bf86fb171e 0x20143fc810903ba 0xce0008033032e))))))))) (q (q (q (q (q (q (q (q (w 0x4023cd5f00dd 0x6401186e680c3 0x59a033c87b075a 0x48c00c80698046) (w 0x33c3b585ef0082 0x1c600080ed0fa6 0x1d0c033891300dd 0x15ac03880610002)) (q (w 0x1d0c2c583dd07da 0x3b426981d31466 0x1ba030c0010066 0x19e3e8886505ee) (w 0x74c519874300c2 0x401980ed09a6 0x2dc04a81ae80c3 0x7341f680730a46))) (q (q (w 0x11c037c00101da 0xeb430240478002 0x10441b40719512 0x43e981550ed6) (w 0x554020801880e7 0x1cc03887d70ede 0x147c02380670002 0x28cc34d87430d7e)) (q (w 0x18401980ed0c86 0x11e00280010ad6 0x4dc13187430489 0xce41a083430382) (w 0x18402381d30832 0xce000803301da 0xae000802b032d 0xac42186e71049)))) (q (q (q (w 0xf741f680770ad6 0x134c001858b029a 0x4019819701da 0x1ba015c033069a) (w 0xfb405b84d3069a 0x1043ad40338002 0x472020c0010f86 0x702023c0010662)) (q (w 0xce41a0834308f2 0x183c00c8041008e 0x134c0e98a330e86 0xcc43e802b01da) (w 0x21f401581b50002 0x21f401586110066 0x15f4290402b8066 0xd8462c885f09ca))) (q (q (w 0x2020c001026e 0xd6c00040478546 0x19e076800080c3 0x2037c13b0001) (w 0x4dc00040718272 0x1f619c800080e7 0x2041c33d0001 0xcec0004085867e)) (q (w 0x2561b08000811f 0x204fc3410001 0xcbc00040a38556 0x2de1af8000815b) (w 0x205fc3330001 0x148c00040c7960e 0x3564de8000819f 0x206eca650001))))) (q (q (q (q (w 0x4fc00040df92f2 0x3b60a6800081c7 0x2077ca330001 0x151c0004105972e) (w 0x4465c88000820f 0x2089c0050431 0x574000411598ce 0x4760af80008237)) (q (w 0x2090c1610001 0x1794000412598b2 0x4d62f480008257 0x209bc5790001) (w 0x63400041398306 0x4fe2bf80008277 0x20a6c1a70001 0xe4000414f8362))) (q (q (w 0x54e6a680008073 0x20abc8e50001 0x714000415b8382 0x57e2f7800082bb) (w 0x20b0cb710001 0x159c00040ab8156 0x5962b1800082c7 0x20bbc1c90001)) (q (w 0x52c000417d83a6 0x60e0ea80008297 0x2060c0c10001 0x4cc000418993e2) (w 0x62e0f280008267 0x2001c0030001 0xbc000418d9b8e 0x646d8000805f)))) (q (q (q (w 0x5ea002c00500a1 0x12bc29e4051827a 0x1dac3b4876f124a 0x6440c2856a827b) (w 0xcc03e83430966 0x37a0bdc4d3029e 0x61206dc15f01b6 0x373c53d80c506ae)) (q (w 0x1cc25981910ad6 0x134c0a7817b01b6 0x31601980670056 0x348206fc15713c9) (w 0x55400c8157848a 0xd0c091815b04c6 0xa420adc07d013e 0x5dc6c28d9b0806))) (q (q (w 0x14c408581470202 0x56c02380a3038e 0x19c0158133018a 0x14424a81448147) (w 0x4ec06d817680a3 0x1cc02d8151011a 0x19c220874302fe 0x236051805b8056)) (q (w 0x28e03380db0275 0x64062c34302ad 0x149c18e805c81b7 0x1f42f586390956) (w 0x47413180db026a 0x75c051812300e2 0xcc67a868d00b6 0x6d4307801900ce)))))) (q (q (q (q (q (w 0xa02dc08d0056 0x4ec095815d09a6 0x3d4175400380ce 0xdac08281b90306) (w 0xc4083807d01be 0xc0378071023a 0x16c033816f027e 0x278c3ad40038056)) (q (w 0x41408b402b8eae 0x1ffa018c0670306 0x20143e187f51ae6 0x4405b811a80b7) (w 0x19c0a9815e80bb 0x11ec09d408d8966 0xac3b7408d811a 0x361401484a88057))) (q (q (w 0x117414683cb0072 0x56428885150166 0xcc001814f0966 0x53411e8b5f0b16) (w 0x1714288402989a6 0x5f40eb85c10966 0x53408e84df0052 0x1c426980030b16)) (q (w 0x1952014c08d00ce 0x31401cc07d01ae 0xa409181550032 0x234033811d04c6) (w 0x11fc0cc8030816f 0x189c1658121004a 0x14c2012c23b06d6 0x11c1fc803b025e)))) (q (q (q (w 0x64033802500fa 0x55400c862d02aa 0x2dc0be83290a3a 0x1cc0378071023a) (w 0xa404681230006 0x66a012c03300ce 0x1704288851709d6 0x2d467a8073029a)) (q (w 0x1f2018c067023a 0x98c0188419018a 0x19c0468123023a 0xc01281550032) (w 0x1cc2ce40258052 0xee00584b28053 0x9601280290119 0xf4c14681490c71))) (q (q (w 0x145432780b308ba 0x12d411e80390a22 0x2d7c0a6817d028e 0x28c019807100ce) (w 0xc4001802509a6 0x6d426980030146 0xf3c03a4025804a 0x3c47740298e26)) (q (w 0xc60258804801f 0x4ac0c684d313bd 0xc003802f0276 0x59a01cc067004a) (w 0x1bc35d81f30bae 0xc003807300e2 0xe40918033004a 0x600088a68007))))) (q (q (q (q (w 0x1f4c400817510d5 0x4bc5088920800f 0xbc001805d0286 0x19c0af81890a32) (w 0x146450840258276 0x154c08540338312 0x62409c80110476 0x19c012817d02be)) (q (w 0x4bc0a140118006 0x2401980990022 0xc01780e302be 0xc0c780670276) (w 0x71c0f781d88013 0x6ec09d81890a62 0x2603380030012 0x1de40d6800f00f9))) (q (q (w 0x1bc03880670026 0x186406d400f8012 0x98c0918627026e 0x19c0608009023a) (w 0x15aa007c00f0006 0x4e3b8801198c6 0x4740dc81b700a1 0x6fc091807100de)) (q (w 0x19c00780090006 0x641fc802a804b 0x47413180b50c32 0x19c00780090246) (w 0x6a2007c0250006 0x1dc076807100de 0x30405580f902d6 0x48c0018073112e)))) (q (q (q (w 0x3c06681310012 0xc30d8003031e 0x2e4001c0030c1a 0x600087428013) (w 0x12cc0168023168d 0x83c00480030252 0x2b404a8001000e 0x15f432b40018686)) (q (w 0x404782ad0222 0x1e69380188003 0x219c61786a71059 0x36a431d8ddb0fb2) (w 0x30c14d400f8322 0x961358371044e 0x134c032800f0ad5 0x600080030252))) (q (q (w 0x62015c03f0f8d 0xc3e186a7005a 0x27a017c7f50ab6 0x600084e50a32) (w 0x3e2698065001d 0xce11781d10225 0xe616480f90551 0x1d6c00089d716ee)) (q (w 0x92023c0030f86 0x11c094820f13ae 0x255400140258006 0x21c03582008097) (w 0x9ac51e86810096 0x213400e404b8006 0x12c63b81cf010e 0x4a42698025169a))))))) (q (q (q (q (q (q (w 0x24023826b0002 0x305c5c940258006 0x9ac094820f13ae 0x12e0128003008e) (w 0x1f340258b4d0055 0x9ac26980250eee 0x960018009008e 0x1da4023826b015d)) (q (w 0x9600180250eae 0x9ac2ba83430105 0x9602380250006 0x44eb89470071) (w 0x9400187d30ed6 0x219c6ab882c804b 0x1943ec84cd0ee2 0xae26980b90c76))) (q (q (w 0xe614982ef04a5 0x9600180250055 0x1104015c095006d 0x2c0b680a50e86) (w 0x201c00d8102806f 0x2431d80370037 0x342a000c001004a 0x96001856b13ae)) (q (w 0x278c4af83bd049d 0x119c41087850072 0xe603f808716ee 0x1e2c4168d110e21) (w 0x12e5fe82a8808f 0x7d411687fb04f5 0x1464f0867d0706 0x362c0b981790101)))) (q (q (q (w 0x274028405d8ffe 0xb2033c5b501f6 0x95c10784b319d6 0xb6269800313ca) (w 0x1ae0c88bfd1b51 0x12ca037c663005a 0x1be03780718046 0x2c3403ec2630755)) (q (w 0x165424184ef041e 0x1ac040c00313ca 0x120c02340838db2 0x1bc041808700f2) (w 0x58431d86d90006 0x204016404789a6 0xc3ec80ff182e 0x18ec26986d90cc6))) (q (q (w 0xb2037c001004a 0x11c3b880cb00e2 0x58431d866300de 0xb62698001004a) (w 0x40c031858708bd 0x12ca023c63b012e 0xb40058047006e 0xa62000c001004a)) (q (w 0xb6125832701e2 0x2134001801d0ffd 0x21c4eb882480c7 0x18e3b480630006) (w 0x343c430826b0ffd 0xc433806100c6 0x1be4eb882c80c7 0x1c631d8003193e))))) (q (q (q (q (w 0x1c4040c0af13c9 0x1dc2041c003039e 0x18ec00180830102 0x73c33181948103) (w 0x149c10040838006 0x70c40f8d4308ce 0x209c3fa86810e42 0x21c03c89d70dfe)) (q (w 0x73c0388a3d0106 0x37449240718006 0x1dac3b8875b173e 0x18c001808100e2) (w 0x401286630c76 0x21c037407189a6 0x2a2c31d800300d6 0x36a403288dc80d7))) (q (q (w 0xba032c63b0322 0x200406e880513ae 0x1a7c2d181aa805f 0x2a41ed406f969a) (w 0x13c36983b9006a 0xef42648045058e 0x9c446a872b01d2 0x1e3c1d3806f104e)) (q (w 0x12c2b98bfd0032 0x1e5442881fb0d16 0xbc135826704ca 0x18c0de80e50562) (w 0xbe0018401147a 0xbc04389d7099d 0x198c31d806b00ca 0xc2698001004a)))) (q (q (q (w 0x343c245402f80e2 0x1c4017877100c2 0x9431d80010006 0xd63e6801c805f) (w 0x11600189d7182d 0x198c00180350f85 0xd413587c2806b 0x1f6454587d3008a)) (q (w 0x9431d802f0eae 0x882012c0030002 0x1744f0808713ae 0x33400182390006) (w 0xbe0128047004a 0xb7c35c810d0605 0x694033802d16ee 0x13ec15a838303ea))) (q (q (w 0x1740e7803b0c42 0x4c4158800301f2 0x4012816d019a 0x9400180470472) (w 0xb60008a8b005e 0x2431d801b001d 0x26001802d004a 0x7e44ee857d0109)) (q (w 0x400484e700c2 0x1e44d387088003 0x10ac41280a100ee 0x7a400081230006) (w 0x2e400182390006 0x33b43b840098006 0x2431d81911b52 0x195a007c0010246)))))) (q (q (q (q (q (w 0x6e4f28595017e 0x48c03480d10001 0x19da012c0010012 0x9ac01383710066) (w 0x6c3b58b9f05de 0x1da42d781cf0eb6 0xc01287510eca 0x96007800109a6)) (q (w 0x1f2c013c12d0fad 0x111c05f8753005b 0x2fc400c8b4d087a 0x1dc0118c171486) (w 0x943ab800902ce 0x48c2698003001e 0x1b9407040018002 0xe412589e28013))) (q (q (w 0x21c007c7f51056 0x9607381688047 0x1f343bb800d0f85 0xba2017c7d30006) (w 0x24cc3ad82370192 0x430680030eb6 0xd63f0804c8067 0xcc012c0250001)) (q (w 0xee30c80008073 0xc01980230071 0xe630680008047 0x1dc01a40238046) (w 0x8c0008bfd006b 0x8e019803b0032 0xa019c4150fa5 0x1842a5403b9922)))) (q (q (q (w 0x35402b8d071a1e 0x1f1c60b85b1005e 0x1f343bb87570006 0xbe01180010f86) (w 0x1ddc3ab800d0005 0x3601187c30f9a 0xbc00680ff0fa5 0x401780350046)) (q (w 0x8e5b3884a801b 0x16c4000800d0025 0x4e00180250ebe 0x4c0438039001d) (w 0x318c240400f8006 0xc00787710ebe 0xa007c00d0002 0x37d40044013882a))) (q (q (w 0x4a004c001001e 0x4006877118c6 0x4e004876b0012 0x18343b080bd0ec5) (w 0x400786190122 0x1bda004c0130012 0x16c4087400f8422 0x3400480030f8e)) (q (w 0x1f6431d80328027 0x36004800d0006 0x186400c860d004d 0x4c00680910f96) (w 0x3ba000c0010012 0x3cc52340098082 0x10d41bc839506e6 0x7c10584f109da))))) (q (q (q (q (w 0x4e30d8000801b 0x200fc61d0001 0x19c43fb40258c22 0x20043fa88050ff2) (w 0x26c1ee86f4804f 0x21c0108087085a 0x86001826b09a6 0x5400e807f0019)) (q (w 0x20ac40e873f0212 0x844108785103e 0x240018d2904d6 0xd3c128400d804e) (w 0x258401f402185fa 0x3cc093830f0042 0x46400a8c9102ce 0x209c43588370e92))) (q (q (w 0x344288795128e 0xc00480c7004e 0x9400f80130002 0x260018d290ad6) (w 0x376c41683a30045 0x94004856b0c76 0x2600f80031a52 0xf7421283a10a21)) (q (w 0x1fdc006cc8f1966 0xc3ff87f516ee 0x9ac418801c802b 0x3402980028043) (w 0x8600180870042 0x1c840e18b650039 0x84410882b1c0e 0xc694801504d6)))) (q (q (q (w 0x24012801f0026 0x20dc0068860802b 0xc00a8947104e 0x26004801f0026) (w 0x3621580f300b1 0x1d8430886710edd 0x1dac3af80010c3a 0x15bc02a40158012)) (q (w 0x1d847038bcd0e2a 0x4c308876f0c3a 0xc000875b0ed6 0x2600480150ec6) (w 0x18741ee8c8f0fed 0x201c3fa800311a6 0x406987ff09a6 0x4c0018d0b0012))) (q (q (w 0x95c107807c802b 0x7600189e50036 0x20f41d6800d1921 0x7443387a10c3a) (w 0xc68584d3010e 0x860838114801b 0xa24656402398e6 0x95c10782630046)) (q (w 0x3441689e50036 0x94004800102c2 0xc0098d0b09a6 0x4c68580d3002a) (w 0x845ea400d8006 0x7412b8b650512 0x431d87710036 0x94001800d0ebe)))))))) (q (q (q (q (q (q (w 0x2400984d302c2 0xc3af85b10ad6 0x42378009801a 0x340f08000801b) (w 0x22442140158006 0x134c43286590176 0x342d780250026 0x7c0a580150006)) (q (w 0x1d0a000c0090002 0x26052803700e6 0x1c4a006c0730055 0x5b41c2801382c6) (w 0x3422040158002 0x2c0b680150e86 0x1244081400d8002 0x3418680010c76))) (q (q (w 0x3200ac60d0006 0x15aa004c0010012 0x8842d88009008e 0x3600180150002) (w 0x5669480d30205 0x542b5863b0921 0xc69480010012 0x3f41ee84e6802b)) (q (w 0x21c098874300e6 0x6c2f680128037 0x3402e816d0006 0x3600080150442) (w 0x34009c3ed0249 0x814006c0010e86 0x40b681630002 0x254687400d801a)))) (q (q (q (w 0x18ec0048770802b 0x105c3ad4009801a 0xc00680010012 0x249400a80928037) (w 0x1d0c306876f095e 0x1d8c00081310036 0xc11c861b001a 0xa00ac009001a)) (q (w 0x26004800d08da 0x8142c381cb00e9 0x600080150012 0x41a64009836a) (w 0x560008154801b 0x1fd200dc001031d 0x1c743ad87c31246 0x5942ee807a803b))) (q (q (w 0x7e000859d00ea 0x8639082f50f8d 0x8e38a82f50ead 0x2092012c4410039) (w 0x389c3e38027800a 0x1da2015c0030002 0xc01587570412 0x8401d80228057)) (q (w 0x9400a831d0056 0x8600d80030882 0x321200ec01d0005 0x40018c9102aa) (w 0x20940758004804b 0xc00080250f8e 0x93a002c01b0042 0x1d5c3b481cf0162))))) (q (q (q (q (w 0xc0008005004b 0x14011402b8036 0x32ba002c01d0056 0xf3c31a80310412) (w 0x16740668075063a 0x84002800b0262 0x41a680030036 0x1d6c0a087c2800b)) (q (w 0x4002834d0032 0x21ac6b58396803b 0x645cf87d30e56 0xc00e80090c6a) (w 0x5400d8001069a 0x1ffc0b88804803b 0x1dba010c71d0f86 0x72011c7570192))) (q (q (w 0x110200ec00501fe 0x15aa00ec01d003e 0x364002401f88d6 0x41a68015063a) (w 0x400f8002800b 0x6c0028024803f 0xd3400180090c6a 0x6c01040058002)) (q (w 0x41a681310006 0x8600284410052 0xc00d83a5195d 0xa431a80cd0262) (w 0x41a680050882 0x5c465740258042 0x11ac38a87710022 0xa41be8021004a)))) (q (q (q (w 0x140988441019a 0x41a68003003a 0x46488026800b 0x2dac42240118006) (w 0x1d8c3fc8b57127a 0x1c001401d8252 0x9616b80028043 0x350c23382f71911)) (q (w 0xc00e802104d6 0x7409e8762803b 0x6c00a8019004a 0x304418b401d8012) (w 0x5543e387d1182e 0x4001801d0f96 0x54053401d8036 0x96499875a8043))) (q (q (w 0x1de433d84251521 0x843e5890f0fa6 0x17c0678015004a 0x4001801d07da) (w 0x3e4008401d8012 0x4600d80150032 0x1dc42b580490115 0x24943b1876f0046)) (q (w 0xc68580110eb6 0x2400e80150032 0x61c37b40118036 0x8e001826304d2) (w 0x1414011803f0ad5 0x1ddc00080030b2a 0x84c5c940238f9a 0xe7c1b9869312c2)))))) (q (q (q (q (w 0xbf427b855707fa 0x1f642b5806d05fe 0x324407980f70046 0x1f5c48787c7182e) (w 0x1ddc3e687c30f96 0x5400c80110eae 0x2400d80031a16 0x1b400f4011803a)) (q (w 0x1d8c3b78771095e 0x3fc010875b124a 0x7400880150032 0x5400c802d0012) (w 0x41a680090022 0xf408f89568023 0x70c00080030b2a 0x1a00ec01b000a))) (q (q (w 0x1162003c003002a 0xd940038bf1002e 0x34ea003c0110002 0x7e00180050386) (w 0x1ddc3e681c3001d 0x140018d0b003e 0x6ac0d78b4c801f 0x33c00b845919ae)) (q (w 0x6400783ed00be 0x400d8007002a 0x161c39940078022 0x36fc2ba876b06ae) (w 0x1bcc13480050ebe 0x1164548400f8006 0x17c00b80cf0d76 0x1daa00bc00107da)))) (q (q (q (w 0x6406a8dbf003a 0x70c0aa86f30012 0x302c3b480050006 0x7600b875f0002) (w 0x5400c81c3001d 0x1400b801d0ee2 0x302c3b4875b0022 0x41a680070002)) (q (w 0xe1c5bb8cb2800f 0x4c3fc81311372 0x3e00180070b3a 0x46003805b0261) (w 0x1084178807700a1 0x112437683a909f6 0x12bc00785b50022 0x13140e78009054e))) (q (q (w 0xc3bf87f90036 0x4c4066817f013a 0x4c2ce400f800e 0x244c27d4011800e) (w 0x60400d8b570012 0x4c40668003001e 0x11940d9400f800e 0x112c26888890be2)) (q (w 0x227c14780010006 0x73c3ad80111372 0x3340008c0b0ed2 0xa9c25789250006) (w 0x1d8c00381310012 0xf801e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,46),(2,152),(3,32),(4,249),(5,1761313),(6,183),(7,1835190),(33,14295449714),(57,1286299),(102,12214255649),(146,1654941),(152,704545),(197,1679517),(199,1892466),(201,123708950945945),(338,1035907085977788447),(550,123709286916241),(629,123709622419609),(707,132506251927705),(718,1277985),(844,74962256289207965280682014),(1358,113259361976353),(1457,79170139185167),(1541,15503081502),(1625,463918595744325646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2554812 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x2a745b18cb30549 0x146c212844d031e 0x49402184eb07da 0x5b400180730316) (w 0x14006800f0262 0x4600080070b3a 0x1da40e781930d31 0x161c00480111816)) (q (w 0x167400680cd001e 0x400180070016 0xa 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h95 h96 h97 h109 h110 h111 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2554812 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4075 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z3003⟩,⟨Z315,Z1214,(R u34 Z2122 34),(R u63 Z3273 63)⟩,⟨Z546,Z1413,Z2435,Z3907⟩,⟨Z787,Z1619,(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u117 Z1058 117),(R (R Z2009 u111 111) u119 119),Z3071⟩,⟨(R Z378 u136 136),Z1267,(R u123 Z2204 123),Z3496⟩,⟨Z617,Z1454,(R Z2513 u53 53),Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2793,Z4015⟩⟩,⟨⟨⟨Z177,Z4134,Z177,Z177⟩,(R u82 Z1120 82),Z2043,(R (R Z3149 u45 45) u53 53)⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2254,Z3635⟩,⟨Z681,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u59 59) u179 179),Z3950⟩,⟨(R u82 Z910 82),(R Z1793 u97 97),Z2901,Z4034⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),Z2062,(R u63 Z3236 63)⟩,⟨Z489,(R u123 Z1376 123),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3848⟩,⟨Z737,Z1536,Z2678,(R Z3970 u79 79)⟩,⟨Z961,(R u109 Z1880 109),(R u123 Z2941 123),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4079,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),Z1965,Z3015⟩,⟨Z329,Z1227,(R u98 Z2152 98),Z3319⟩,⟨(R Z560 u79 79),Z1428,(R Z2456 u176 176),Z3912⟩,⟨Z793,(R Z1629 u160 160),(R (R u117 Z2751 117) u125 125),Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4111,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1069 117),Z2014,(R (R Z3093 u59 59) u188 188)⟩,⟨Z388,Z1277,(R Z2218 u111 111),Z3521⟩,⟨Z621,(R Z1470 u157 157),(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R u63 Z2814 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4139,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1130,Z2047,(R Z3198 u190 190)⟩,⟨(R u1 Z424 1),(R u82 Z1329 82),Z2258,Z3665⟩,⟨Z702,Z1503,Z2624,Z3957⟩,⟨Z917,(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,Z2080,(R u63 Z3244 63)⟩,⟨Z512,(R u123 Z1387 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3866⟩,⟨(R Z749 u143 143),(R Z1548 u96 96),Z2690,(R Z3975 u79 79)⟩,⟨Z966,(R u109 Z1887 109),(R u123 Z2952 123),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R Z1983 u167 167),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z336,Z1236,Z2170,Z3327⟩,⟨(R Z588 u140 140),Z1440,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3917⟩,⟨Z797,(R u34 (R u1 Z1663 1) 34),Z2768,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z2021,(R u123 Z3100 123)⟩,⟨Z395,Z1288,Z2230,Z3553⟩,⟨(R u109 Z651 109),Z1479,(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨(R u18 Z890 18),Z1770,(R u63 Z2826 63),Z4025⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4145,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1154 u151 151),Z2054,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1341,Z2265,Z3765⟩,⟨(R Z719 u110 110),Z1513,(R u123 Z2634 123),(R Z3961 u79 79)⟩,⟨Z936,(R u98 Z1836 98),Z2917,Z4044⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4166,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1197,(R u109 Z2096 109),(R u63 Z3265 63)⟩,⟨Z524,Z1398,Z2344,Z3896⟩,⟨Z779,(R u63 Z1562 63),Z2694,(R Z3980 u79 79)⟩,⟨(R u18 Z972 18),(R u117 Z1894 117),Z2965,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4099,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1048 u53 53),Z1997,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R Z348 u79 79),Z1251,(R (R Z2195 u59 59) u171 171),Z3489⟩,⟨Z613,(R Z1446 u96 96),(R (R Z2486 u111 111) u128 128),Z3923⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R u117 Z2783 117),Z4011⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,(R u82 Z1109 82),Z2039,(R Z3123 u128 128)⟩,⟨Z402,(R u18 Z1303 18),Z2242,Z3586⟩,⟨(R u109 Z663 109),(R (R Z1495 u95 95) u125 125),Z2594,Z3944⟩,⟨(R u82 Z903 82),Z1781,Z2866,Z4030⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4149,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),Z2058,(R (R Z3228 u110 110) u125 125)⟩,⟨(R u65 Z450 65),(R (R Z1366 u59 59) u155 155),Z2269,Z3794⟩,⟨(R Z723 u110 110),Z1532,Z2647,(R Z3965 u79 79)⟩,⟨Z949,(R u98 Z1841 98),(R (R Z2933 u59 59) u185 185),Z4049⟩⟩,⟨⟨Z308,Z1205,(R u109 Z2109 109),(R u63 Z3269 63)⟩,⟨Z531,Z1403,(R u63 Z2392 63),Z3902⟩,⟨Z783,(R u63 Z1571 63),Z2699,Z3984⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2991,(R Z4070 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4076 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1007 82),(R Z1955 u110 110),Z3004⟩,⟨Z317,Z1215,(R u34 Z2125 34),(R u63 Z3274 63)⟩,⟨Z547,Z1420,Z2446,Z3909⟩,⟨Z789,Z1623,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1063,(R (R Z2010 u111 111) u119 119),Z3085⟩,⟨Z383,Z1268,(R u123 Z2210 123),Z3500⟩,⟨Z618,Z1456,(R u117 Z2525 117),Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2794,Z4016⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u82 Z1121 82),Z2044,Z3177⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2255,Z3639⟩,⟨Z698,Z1500,(R (R Z2620 u59 59) u179 179),Z3952⟩,⟨(R u82 Z912 82),(R Z1795 u97 97),Z2904,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2063,(R u63 Z3238 63)⟩,⟨Z497,(R u123 Z1377 123),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3849⟩,⟨(R Z746 u143 143),Z1545,Z2679,(R Z3972 u79 79)⟩,⟨Z962,(R u117 Z1881 117),(R u123 Z2942 123),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z1968,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z330,(R Z1229 u96 96),(R u98 Z2157 98),Z3321⟩,⟨(R Z564 u79 79),Z1429,(R Z2458 u176 176),Z3914⟩,⟨Z794,(R Z1630 u160 160),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1070,Z2016,(R (R Z3094 u59 59) u188 188)⟩,⟨Z391,Z1280,Z2223,Z3524⟩,⟨Z630,(R Z1471 u157 157),(R u34 (R u18 Z2557 18) 34),Z3936⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,(R u63 Z2815 63),Z4020⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4140,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1135,Z2051,(R Z3199 u190 190)⟩,⟨(R u65 Z434 65),(R u82 Z1331 82),Z2259,Z3697⟩,⟨Z703,Z1504,(R u123 Z2628 123),Z3958⟩,⟨Z922,(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128),Z4041⟩⟩,⟨⟨⟨Z275,Z4163,Z275,Z275⟩,Z1191,(R Z2089 u45 45),(R u63 Z3245 63)⟩,⟨Z518,(R Z1388 u95 95),Z2341,Z3868⟩,⟨(R Z750 u143 143),(R Z1552 u96 96),Z2691,(R Z3977 u79 79)⟩,⟨Z967,(R u117 Z1888 117),(R u123 Z2953 123),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4091,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1026,(R Z1984 u167 167),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z342,Z1239,Z2185,Z3328⟩,⟨(R Z590 u140 140),(R Z1442 u96 96),(R (R Z2483 u110 110) u111 111),Z3918⟩,⟨Z814,(R u34 (R u1 Z1666 1) 34),(R Z2776 u53 53),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),Z2025,(R u123 Z3101 123)⟩,⟨Z399,(R u18 Z1290 18),Z2233,Z3555⟩,⟨Z652,Z1481,(R u98 (R u82 Z2583 82) 98),(R Z3940 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,(R Z2829 u53 53),Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4146,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1155 u151 151),Z2055,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1349,Z2266,Z3769⟩,⟨(R Z720 u110 110),Z1514,(R u123 Z2635 123),(R Z3962 u79 79)⟩,⟨Z938,(R u98 Z1837 98),Z2919,Z4046⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4167,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1199,(R u109 Z2097 109),(R u63 Z3266 63)⟩,⟨Z525,Z1399,Z2345,(R Z3897 u79 79)⟩,⟨Z780,(R u63 Z1563 63),Z2695,Z3981⟩,⟨(R u18 Z974 18),(R u117 (R u109 Z1898 109) 117),Z2966,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4101,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R Z352 u79 79),Z1256,(R (R Z2196 u59 59) u171 171),Z3491⟩,⟨Z614,Z1447,(R (R Z2487 u110 110) u128 128),Z3924⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1735 98),(R u117 Z2787 117),Z4012⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,(R u82 Z1113 82),Z2040,(R u63 Z3125 63)⟩,⟨Z403,(R u18 Z1305 18),Z2250,Z3613⟩,⟨(R u109 Z664 109),(R (R Z1496 u95 95) u125 125),Z2607,Z3945⟩,⟨(R u82 Z906 82),Z1789,Z2869,Z4031⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4150,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1177 u95 95) u119 119),Z2059,(R u63 Z3232 63)⟩,⟨(R u65 Z452 65),(R (R Z1367 u59 59) u155 155),Z2270,Z3799⟩,⟨Z726,Z1533,Z2652,(R (R Z3966 u79 79) u96 96)⟩,⟨Z950,Z1850,(R (R Z2934 u59 59) u185 185),(R Z4050 u96 96)⟩⟩,⟨⟨Z309,Z1208,(R Z2114 u97 97),(R u63 Z3270 63)⟩,⟨Z534,Z1404,(R u63 Z2399 63),(R Z3903 u96 96)⟩,⟨Z784,(R u63 Z1572 63),(R u117 Z2732 117),Z3985⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z2992,(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4077 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1958,Z3010⟩,⟨Z318,Z1218,(R u98 Z2145 98),Z3317⟩,⟨Z548,Z1423,Z2448,Z3910⟩,⟨Z790,(R Z1627 u160 160),(R (R u117 Z2749 117) u119 119),Z3993⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u117 Z1064 117),Z2011,Z3086⟩,⟨Z384,Z1273,(R u123 Z2212 123),Z3505⟩,⟨Z619,Z1457,(R Z2538 u97 97),Z3931⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2805,Z4017⟩⟩,⟨⟨⟨Z185,Z4137,Z185,Z185⟩,Z1126,Z2045,Z3184⟩,⟨(R u1 Z421 1),(R u82 Z1325 82),Z2256,Z3641⟩,⟨Z699,Z1501,(R u123 Z2622 123),Z3954⟩,⟨(R u82 Z914 82),(R Z1796 u97 97),(R (R Z2906 u119 119) u128 128),Z4036⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1184,Z2064,(R u63 Z3239 63)⟩,⟨Z498,Z1381,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3854⟩,⟨(R Z747 u143 143),Z1546,Z2680,(R Z3973 u79 79)⟩,⟨Z964,Z1882,Z2946,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4085,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R Z1979 u167 167),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z332,(R Z1234 u96 96),(R u98 Z2158 98),Z3324⟩,⟨Z565,Z1430,(R Z2459 u176 176),Z3915⟩,⟨Z795,(R Z1631 u160 160),Z2753,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),Z2019,(R (R Z3096 u59 59) u188 188)⟩,⟨Z392,Z1285,Z2226,Z3546⟩,⟨Z632,(R Z1473 u157 157),(R u34 (R u18 Z2560 18) 34),Z3937⟩,⟨(R u82 (R u65 Z864 65) 82),Z1763,(R u63 Z2823 63),Z4022⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4141,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1151 u151 151),Z2052,(R Z3200 u190 190)⟩,⟨(R u65 Z440 65),(R u82 Z1332 82),Z2261,Z3706⟩,⟨Z705,Z1510,(R u123 Z2629 123),Z3959⟩,⟨Z924,(R u98 Z1827 98),(R Z2911 u128 128),Z4042⟩⟩,⟨⟨⟨Z287,Z4164,Z287,Z287⟩,Z1192,(R u109 Z2091 109),(R u63 Z3246 63)⟩,⟨Z519,Z1394,Z2342,Z3869⟩,⟨Z777,(R u63 Z1557 63),Z2692,(R Z3978 u79 79)⟩,⟨Z970,(R u117 (R u109 Z1892 109) 117),(R u123 Z2954 123),Z4062⟩⟩⟩,⟨⟨⟨⟨Z88,Z4095,Z88,Z88⟩,Z1037,Z1985,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z345,Z1247,(R (R Z2191 u59 59) u171 171),Z3422⟩,⟨Z594,(R Z1443 u96 96),(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3919 u79 79)⟩,⟨Z816,(R u34 (R u1 Z1668 1) 34),(R u117 Z2781 117),Z4009⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R u82 Z1103 82),Z2028,(R u123 Z3105 123)⟩,⟨Z400,(R u18 Z1297 18),Z2235,Z3559⟩,⟨(R u109 Z653 109),Z1490,(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨(R u82 Z901 82),Z1778,Z2859,Z4027⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4147,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,Z2056,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R (R Z1363 u59 59) u155 155),Z2267,Z3773⟩,⟨(R Z721 u110 110),Z1515,(R u123 Z2640 123),(R Z3963 u79 79)⟩,⟨Z940,(R u98 Z1839 98),Z2922,Z4047⟩⟩,⟨⟨(R Z298 u66 66),Z1200,(R u109 Z2102 109),(R u63 Z3267 63)⟩,⟨Z529,Z1400,(R u63 Z2388 63),Z3900⟩,⟨Z781,(R u63 Z1568 63),Z2696,Z3982⟩,⟨(R u18 Z981 18),(R u34 Z1906 34),Z2969,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u117 Z1053 117),(R Z2006 u111 111),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z353,Z1260,Z2198,Z3493⟩,⟨Z615,Z1452,Z2488,(R Z3925 u96 96)⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1736 98),(R u117 Z2788 117),Z4013⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R u82 Z1115 82),Z2041,(R u63 Z3128 63)⟩,⟨Z404,(R u82 Z1316 82),Z2252,Z3632⟩,⟨(R Z665 u79 79),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u59 59) u179 179),(R Z3946 u96 96)⟩,⟨(R u82 Z907 82),Z1790,Z2897,Z4032⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4151,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1179 u95 95) u119 119),Z2060,(R u63 Z3234 63)⟩,⟨Z455,Z1369,Z2273,Z3813⟩,⟨Z729,Z1534,Z2656,(R Z3967 u79 79)⟩,⟨Z951,Z1852,(R (R Z2935 u59 59) u185 185),Z4051⟩⟩,⟨⟨Z310,Z1211,Z2117,(R u63 Z3271 63)⟩,⟨Z541,Z1407,(R u63 Z2401 63),Z3904⟩,⟨Z785,(R u63 Z1573 63),(R u117 Z2736 117),Z3986⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2997,(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4078 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1964,Z3013⟩,⟨Z320,Z1224,(R u98 Z2151 98),Z3318⟩,⟨Z558,Z1424,Z2453,Z3911⟩,⟨Z791,(R Z1628 u160 160),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1065 117),Z2013,(R (R Z3092 u59 59) u188 188)⟩,⟨Z387,Z1274,(R u123 Z2216 123),Z3517⟩,⟨Z620,(R Z1469 u157 157),Z2541,Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z2811 63),Z4018⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,Z1129,Z2046,Z3187⟩,⟨(R u1 Z423 1),(R u82 Z1328 82),Z2257,Z3651⟩,⟨Z700,Z1502,Z2623,Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R (R Z2907 u119 119) u128 128),Z4038⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1187,Z2067,(R u63 Z3240 63)⟩,⟨(R Z510 u66 66),(R u123 Z1382 123),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3865⟩,⟨(R Z748 u143 143),(R Z1547 u96 96),Z2681,(R Z3974 u79 79)⟩,⟨Z965,(R u117 (R u109 Z1886 109) 117),Z2948,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4087,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R Z1982 u167 167),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z333,Z1235,(R u98 Z2163 98),Z3325⟩,⟨Z585,Z1436,(R Z2460 u176 176),Z3916⟩,⟨Z796,(R Z1632 u160 160),Z2767,Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2020,(R u123 Z3099 123)⟩,⟨Z393,Z1286,Z2229,Z3547⟩,⟨Z650,Z1478,(R u34 (R u18 Z2561 18) 34),Z3938⟩,⟨(R u82 (R u65 Z866 65) 82),Z1764,(R u63 Z2824 63),Z4023⟩⟩,⟨⟨⟨Z194,Z4142,Z194,Z194⟩,(R Z1153 u151 151),Z2053,Z3221⟩,⟨(R u65 Z441 65),(R u82 Z1334 82),Z2262,Z3756⟩,⟨Z718,Z1512,Z2630,Z3960⟩,⟨Z935,(R u98 Z1828 98),Z2912,Z4043⟩⟩,⟨⟨⟨Z288,Z4165,Z288,Z288⟩,Z1196,Z2094,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z522,Z1395,Z2343,Z3895⟩,⟨Z778,(R u63 Z1560 63),Z2693,(R Z3979 u79 79)⟩,⟨(R u18 Z971 18),(R u109 Z1893 109),(R Z2963 u125 125),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u53 53),Z1988,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R Z347 u79 79),Z1248,(R (R Z2193 u59 59) u171 171),Z3488⟩,⟨Z612,(R Z1445 u96 96),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3922⟩,⟨Z818,(R u34 (R u1 Z1669 1) 34),(R u117 Z2782 117),Z4010⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,(R u82 Z1107 82),Z2031,Z3111⟩,⟨Z401,(R u18 Z1299 18),Z2240,Z3560⟩,⟨(R u109 Z654 109),(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3943⟩,⟨(R u82 Z902 82),Z1779,Z2865,Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4148,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1161,Z2057,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R (R Z1364 u59 59) u155 155),Z2268,Z3774⟩,⟨(R Z722 u110 110),Z1516,(R Z2643 u119 119),(R Z3964 u79 79)⟩,⟨Z948,(R u98 Z1840 98),Z2929,Z4048⟩⟩,⟨⟨Z300,Z1202,(R u109 Z2103 109),(R u63 Z3268 63)⟩,⟨Z530,Z1401,(R u63 Z2390 63),Z3901⟩,⟨Z782,(R u63 Z1569 63),Z2697,Z3983⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),Z2990,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1057,(R (R Z2008 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨(R Z377 u136 136),Z1262,(R u123 Z2199 123),Z3495⟩,⟨Z616,Z1453,(R Z2511 u53 53),Z3926⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1737 98),(R u117 Z2789 117),Z4014⟩⟩,⟨⟨⟨Z176,Z4133,Z176,Z176⟩,(R u82 Z1119 82),Z2042,(R u63 Z3137 63)⟩,⟨Z405,(R u82 Z1319 82),Z2253,Z3633⟩,⟨Z679,(R Z1498 u125 125),(R (R Z2616 u59 59) u179 179),Z3949⟩,⟨(R u82 Z909 82),Z1791,Z2898,Z4033⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4152,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1180 u95 95) u119 119),Z2061,(R u63 Z3235 63)⟩,⟨Z486,(R u123 Z1371 123),(R u109 Z2320 109),Z3824⟩,⟨Z735,Z1535,Z2670,(R Z3969 u79 79)⟩,⟨Z960,(R (R Z1877 u45 45) u53 53),(R (R Z2938 u59 59) u185 185),Z4053⟩⟩,⟨⟨Z314,Z1212,(R u34 Z2119 34),(R u63 Z3272 63)⟩,⟨Z542,Z1412,(R u63 Z2402 63),Z3906⟩,⟨Z786,Z1617,(R u117 Z2745 117),(R Z3987 u96 96)⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z2998,(R Z4073 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
