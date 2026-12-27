import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2577927 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 18144022470681) (lf 95509714816837451367415836) (lf 827491)) (node (node (lf 43431850270731) (lf 10469425180) (lf 43431850270731) (lf 43431850270731)) (lf 30239724216359) (lf 13893165191) (lf 8892402629997261095088)) (node (node (lf 10403094675) (lf 119858445107246) (lf 10403094675) (lf 10403094675)) (lf 1360112928808026126) (lf 62127843434513) (lf 139105067180253)) (node (node (lf 50031738707987) (lf 16913031292) (lf 50031738707987) (lf 50031738707987)) (lf 12416622741) (lf 15101141145) (lf 3211577))) (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 35736342700049) (lf 139100905906333) (lf 130857454583974)) (node (node (lf 96216999387271) (lf 10603642910) (lf 96216999387271) (lf 96216999387271)) (lf 11879653543) (lf 1646729) (lf 1126034063570518226)) (node (node (lf 117108525703317) (lf 827446) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672337) (lf 123709085524113) (lf 3260675)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 53332555817045) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 113259361976336) (lf 40133852274697) (lf 40133852274697)) (lf 123705863938201) (lf 106115489988768) (lf 1630362445917274154)) (node (node (lf 7600842271574581174406) (lf 11678277678) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 58827026554891) (lf 6241787981) (lf 139104933028021)) (node (node (lf 10671546515) (lf 131953878499386) (lf 10671546515) (lf 10671546515)) (lf 106114751733905) (lf 133605361344659) (lf 3490073)) (node (node (lf 85837127663781805736280076) (lf 16644874360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116998273120764072) (lf 139103322218715) (lf 3293523))) (node (node (node (lf 13624270987) (lf 105563317338136) (lf 13624270987) (lf 13624270987)) (lf 1400995) (lf 1745091) (lf 1974511)) (node (node (lf 6493974569610265067656) (lf 868387) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 1504246261309063238) (lf 16712016057)) (node (node (lf 12416393365) (lf 13826023502) (lf 12416393365) (lf 12416393365)) (lf 133603213598867) (lf 1728663) (lf 3326245)) (node (lf 1302559) (lf 1126003273486385306) (lf 9298167940976811344028) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 18144022437905) (lf 139101174472891) (lf 1876195)) (node (node (lf 43432789811215) (lf 113260167282716) (lf 43432789811215) (lf 43432789811215)) (lf 11342766215) (lf 7047028807) (lf 7852679267)) (node (node (lf 12013723795) (lf 11677810734) (lf 12013723795) (lf 12013723795)) (lf 1071953480082866318) (lf 132505178595533) (lf 1139548161054703836)) (node (node (lf 87421711769739) (lf 15369617486) (lf 87421711769739) (lf 87421711769739)) (lf 16443154581) (lf 1558296054712647754) (lf 3506491))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 88521357631641) (lf 1581121) (lf 66528037642281)) (node (node (lf 113811198713999) (lf 13087522846) (lf 113811198713999) (lf 113811198713999)) (lf 12416589993) (lf 50033081278475) (lf 1126033512673722546)) (node (node (lf 1237015) (lf 16241279030) (lf 1237015) (lf 1237015)) (lf 62126769446929) (lf 8855446076609906966672) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 15033253984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 66524816023605) (lf 68725718605909) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 9664544784) (lf 110512261177481) (lf 110512261177481)) (lf 106113677861009) (lf 614467) (lf 68726792478765)) (node (node (lf 82209907356971112272592904) (lf 12483584058) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 102816082665643) (lf 14832738507) (lf 991347)) (node (node (lf 31337759301653) (lf 12885450816) (lf 31337759301653) (lf 31337759301653)) (lf 8855301943827497320616) (lf 5704933397) (lf 3522845)) (node (node (lf 103914386186381) (lf 16241279082) (lf 103914386186381) (lf 103914386186381)) (lf 1414163272303001642) (lf 139103053766861) (lf 3473755))) (node (node (node (lf 7453250302387237781643) (lf 119856968712216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 10773348927599370633250) (lf 1745101) (lf 1958063)) (node (node (lf 7674638256168252850312) (lf 16241279011) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218155) (lf 114912858267791) (lf 16980598971)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 3825639475) (lf 2040021) (lf 3244331)) (node (lf 1288046537603203086) (lf 35738222026797) (lf 1843297) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3211639) (lf 1597579) (lf 1597579)) (lf 53328528793617) (lf 139100906021037) (lf 16040927459)) (node (node (lf 25840603750407) (lf 10469851164) (lf 25840603750407) (lf 25840603750407)) (lf 3288670247) (lf 7047028745) (lf 7718330419)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 114912858284177) (lf 9335178535360133824700)) (node (node (lf 120407060603027) (lf 136353267253326) (lf 120407060603027) (lf 120407060603027)) (lf 3825655831) (lf 121510733439131) (lf 3375425))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 88521357598865) (lf 1441187618913386528) (lf 16175145129)) (node (node (lf 96217938911367) (lf 10604027934) (lf 96217938911367) (lf 96217938911367)) (lf 15637881001) (lf 113813212455051) (lf 68727597867093)) (node (node (lf 30238650327059) (lf 12482797626) (lf 30238650327059) (lf 30238650327059)) (lf 106114751783081) (lf 63228026183699) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 138553498501216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 94300641405253634983526424) (lf 68725718605853) (lf 3162443))) (node (node (node (lf 1812062219) (lf 138548129792016) (lf 1812062219) (lf 1812062219)) (lf 8265006124671624773784) (lf 1663171) (lf 110016824881924623227781164)) (node (node (lf 97316511015053) (lf 13825064995) (lf 97316511015053) (lf 97316511015053)) (lf 783720904639398026) (lf 15906513101) (lf 2039929)) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827363070096) (lf 14832804051) (lf 3473695)) (node (node (lf 103914386137229) (lf 136355548954736) (lf 103914386137229) (lf 103914386137229)) (lf 103916399648939) (lf 123709890928797) (lf 3375457))) (node (node (node (lf 112709673787531) (lf 10201415704) (lf 112709673787531) (lf 112709673787531)) (lf 1417385) (lf 1630279) (lf 1657386792527921200)) (node (node (lf 5570207763) (lf 16912449571) (lf 5570207763) (lf 5570207763)) (lf 12684992653) (lf 1071971074416623758) (lf 1135045111048782010)) (node (node (lf 32437539397643) (lf 1597546) (lf 32437539397643) (lf 32437539397643)) (lf 4094074901) (lf 1843353) (lf 3408175)) (node (lf 87421577519247) (lf 68723570860077) (lf 193520556703776) (lf 3457387)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 53328528777241) (lf 106115557073053) (lf 15235342503)) (node (node (lf 87420906365067) (lf 138548935098396) (lf 87420906365067) (lf 87420906365067)) (lf 3288670217) (lf 1712329) (lf 134706483716275)) (node (node (lf 46731190542357) (lf 1597494) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 132506252353741) (lf 3162371)) (node (node (lf 102815008776339) (lf 15369715802) (lf 102815008776339) (lf 102815008776339)) (lf 11437233557518980268054) (lf 1126020867820241050) (lf 3506497))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (lf 123705863954577) (lf 106115288670369) (lf 59930565173291)) (node (node (lf 6420178585566483398790) (lf 133051511095326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 58827026571307) (lf 927853687049044106) (lf 139104933028083)) (node (node (lf 10268893331) (lf 123157785346106) (lf 10268893331) (lf 10268893331)) (lf 132503030849681) (lf 133605361361107) (lf 3522833)) (node (node (lf 51129237069837) (lf 16108003440) (lf 51129237069837) (lf 51129237069837)) (lf 136902151184553) (lf 68725987057693) (lf 3490127))) (node (node (node (lf 10403029131) (lf 10939990040) (lf 10403029131) (lf 10403029131)) (lf 352291) (lf 696393) (lf 139104127393965)) (node (node (lf 114910844559503) (lf 15033172003) (lf 114910844559503) (lf 114910844559503)) (lf 4094009387) (lf 15906480269) (lf 1693419988130267192)) (node (node (lf 12416393367) (lf 133053792796736) (lf 12416393367) (lf 12416393367)) (lf 63225878470707) (lf 1745045) (lf 3195173)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 138001260044443) (lf 139103053717661) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 138548666662936) (lf 112711552966797) (lf 112711552966797)) (lf 1876141) (lf 1646791) (lf 132507057660081)) (node (node (lf 3422773267) (lf 105564793733166) (lf 3422773267) (lf 3422773267)) (lf 26941189349391) (lf 53331750412361) (lf 1711436585663037532)) (node (node (lf 50029859659795) (lf 16241942642) (lf 50029859659795) (lf 50029859659795)) (lf 12685058227) (lf 16711950549) (lf 3162419)) (node (lf 87971601793166) (lf 35738221912093) (lf 123709823778976) (lf 3260781))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 18144022470673) (lf 106115557187765) (lf 860261)) (node (node (lf 17043571204103) (lf 102265050841116) (lf 17043571204103) (lf 17043571204103)) (lf 30239724199943) (lf 1630343) (lf 1085498367919390896)) (node (node (lf 12013707411) (lf 123156980039726) (lf 12013707411) (lf 12013707411)) (lf 97318524477583) (lf 62128917192777) (lf 139104664527037)) (node (node (lf 50031738707979) (lf 119860592590926) (lf 50031738707979) (lf 50031738707979)) (lf 16443187381) (lf 16711753881) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 53328528744465) (lf 7084401006900703232156) (lf 130857051930790)) (node (node (lf 113809185431687) (lf 102265185058846) (lf 113809185431687) (lf 113809185431687)) (lf 12416524455) (lf 1663051) (lf 1126034063570518194)) (node (node (lf 954848893111279762) (lf 1876022) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416572945) (lf 132505178546321) (lf 3293443)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 53332555817037) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 106113677893777) (lf 106115221553312) (lf 1630361895557480490)) (node (node (lf 1187857) (lf 442403) (lf 1187857) (lf 1187857)) (lf 58827831861259) (lf 7315628109) (lf 9150688575524852891828)) (node (node (lf 10671546503) (lf 133053390143546) (lf 10671546503) (lf 10671546503)) (lf 132504104607913) (lf 8929206032956583854226) (lf 3522841)) (node (node (lf 121506840682651) (lf 16912449637) (lf 121506840682651) (lf 121506840682651)) (lf 1116994424494424216) (lf 123709890977949) (lf 3342675))) (node (node (node (lf 11476885643) (lf 10201096216) (lf 11476885643) (lf 11476885643)) (lf 1466531) (lf 1679561) (lf 16175194319)) (node (node (lf 7674566190327676371080) (lf 1335402) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686315) (lf 1504246261309063182) (lf 136905574121656)) (node (node (lf 12416458905) (lf 14630469699) (lf 12416458905) (lf 12416458905)) (lf 837768498751226002) (lf 1630359) (lf 3162407)) (node (lf 1288047087694594070) (lf 1126002723126591642) (lf 9298167940976811278492) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (lf 35736342749209) (lf 103916399665309) (lf 1908965)) (node (node (lf 43433863553039) (lf 119857237147676) (lf 43433863553039) (lf 43433863553039)) (lf 11745419399) (lf 4899528713) (lf 7852679251)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 1071953480082833550) (lf 114912858316945) (lf 1139548161054703804)) (node (node (lf 102815008792731) (lf 13825294414) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759956) (lf 1558296054712647706) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (lf 88521357631633) (lf 35738221944865) (lf 13282196222757233557544)) (node (node (lf 96217938911371) (lf 113260301500446) (lf 96217938911371) (lf 96217938911371)) (lf 11879653513) (lf 58829979607051) (lf 2007157)) (node (node (lf 17044108140563) (lf 16643981366) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 8855446076609906933904) (lf 3514795)) (node (node (lf 8043618172539944263826) (lf 131956428636256) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953443865) (lf 51133398294557) (lf 3211591))) (node (node (node (lf 900803498022609030) (lf 131951059927056) (lf 900803498022609030) (lf 900803498022609030)) (lf 123705863905425) (lf 680003) (lf 68727060930605)) (node (node (lf 82209907429036952849072140) (lf 12886237248) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218878664843) (lf 15906480331) (lf 991287)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8855234388183685070992) (lf 6241820693) (lf 3359007)) (node (node (lf 121508719730843) (lf 16643981418) (lf 121508719730843) (lf 121508719730843)) (lf 1414163272303001626) (lf 121510733389981) (lf 3490139))) (node (node (node (lf 9887797121271134789642) (lf 123155503644696) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1384611) (lf 1876173) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 16241680498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685025453) (lf 1071971074416656582) (lf 16846315739)) (node (node (lf 32437673631771) (lf 1597541) (lf 32437673631771) (lf 32437673631771)) (lf 4094074931) (lf 1745049) (lf 3309867)) (node (lf 88521357615255) (lf 35738222026781) (lf 193520556802128) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 53330676293663) (lf 139100906021021) (lf 15638225095)) (node (node (lf 43432789794823) (lf 131951865233436) (lf 43432789794823) (lf 43432789794823)) (lf 3825541159) (lf 14027399367) (lf 7718199347)) (node (node (lf 7748434236364146507923) (lf 12482723894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622121) (lf 132506252353743) (lf 1139544861982818492)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 3691405351) (lf 121510733373595) (lf 3408193))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (lf 106113677910169) (lf 1441187618644951072) (lf 16712016041)) (node (node (lf 113810124955783) (lf 15369224222) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123400) (lf 120410282221707) (lf 68727597867061)) (node (node (lf 30238650327047) (lf 13087752250) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 12470512450370236071954) (lf 3293453)) (node (node (lf 1286173) (lf 868453) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 68725987057749) (lf 3359055))) (node (node (node (lf 2885902347) (lf 85772107743256) (lf 2885902347) (lf 2885902347)) (lf 8265006124671624741008) (lf 1728707) (lf 139104396091597)) (node (node (lf 97316511015049) (lf 13825761358) (lf 97316511015049) (lf 97316511015049)) (lf 837764100167843978) (lf 14027432077) (lf 8121131113)) (node (node (lf 10268893333) (lf 15369502784) (lf 10268893333) (lf 10268893333)) (lf 1466419) (lf 16443416787) (lf 3490079)) (node (node (lf 121508719730829) (lf 138554572243056) (lf 121508719730829) (lf 121508719730829)) (lf 103916399648923) (lf 139103322218701) (lf 3408225))) (node (node (node (lf 112710479093899) (lf 131951596797976) (lf 112710479093899) (lf 112710479093899)) (lf 1482921) (lf 43435608825863) (lf 1657386792527724592)) (node (node (lf 1812127763) (lf 16912769148) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 1071970524325265550) (lf 2072701)) (node (node (lf 50029725442059) (lf 16107044931) (lf 50029725442059) (lf 50029725442059)) (lf 7852236853) (lf 2040009) (lf 3457327)) (node (lf 720663361889681550) (lf 68723570860061) (lf 15101305041) (lf 3506539)))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (lf 35736342732817) (lf 139101174472877) (lf 130857454813382)) (node (node (lf 96216999387275) (lf 10603487262) (lf 96216999387275) (lf 96216999387275)) (lf 7046832169) (lf 15638077641) (lf 134706483585203)) (node (node (lf 86321931657363) (lf 13825065014) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 123709085556881) (lf 3187075)) (node (node (lf 120407194820755) (lf 14630600794) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 1126020867820175514) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454623) (lf 869298094524989600) (lf 59930564976683)) (node (node (lf 7600770206283894702214) (lf 136350046027806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 58827831877675) (lf 981896882577490058) (lf 136905641320629)) (node (node (lf 87421443301511) (lf 12483076154) (lf 87421443301511) (lf 87421443301511)) (lf 106114751766673) (lf 16309248211) (lf 3211543)) (node (node (lf 51131384569877) (lf 16241279077) (lf 51131384569877) (lf 51131384569877)) (lf 136902151184537) (lf 68725718556701) (lf 3539279))) (node (node (node (lf 11476770955) (lf 95667712540696) (lf 11476770955) (lf 11476770955)) (lf 417827) (lf 11953940565911115726914) (lf 1135039063399366828)) (node (node (lf 97316510998665) (lf 15033720928) (lf 97316510998665) (lf 97316510998665)) (lf 4094042157) (lf 8707854109071898132620) (lf 16712114409)) (node (node (lf 10805780629) (lf 136352327729216) (lf 10805780629) (lf 10805780629)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3227941)) (node (lf 8117414157133615939724) (lf 846779546229620890) (lf 139103053652125) (lf 3539297))) (node (node (node (lf 774704907479523466) (lf 86871887822876) (lf 774704907479523466) (lf 774704907479523466)) (lf 1876149) (lf 13490512007) (lf 132506789224625)) (node (node (lf 5570256915) (lf 11677491246) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417126) (lf 44535523123217) (lf 1711436585663037500)) (node (node (lf 32437673615371) (lf 16643981379) (lf 32437673615371) (lf 32437673615371)) (lf 12148170901) (lf 15101239449) (lf 3277107)) (node (lf 87971601760398) (lf 68723839311917) (lf 1859683) (lf 3342701))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (lf 35736342749213) (lf 106115557187757) (lf 893029)) (node (node (lf 43431850270727) (lf 105563585773596) (lf 43431850270727) (lf 43431850270727)) (lf 10846928731713944436742) (lf 1646665) (lf 1085498367650955440)) (node (node (lf 14161191059) (lf 11677769774) (lf 14161191059) (lf 14161191059)) (lf 1071953480082866342) (lf 62128917192721) (lf 139104664395965)) (node (node (lf 85231410240267290920763402) (lf 123159127523406) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12685058197) (lf 1117015867118911640) (lf 3391803))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (lf 53330676293657) (lf 9298023808194401697964) (lf 1908841)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 11342766217) (lf 50033081294923) (lf 1126034063570387122)) (node (node (lf 954862087250813074) (lf 868406) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 132506252353681) (lf 3326211)) (node (node (lf 120409073868939) (lf 15033213024) (lf 120409073868939) (lf 120409073868939)) (lf 66524279136281) (lf 68725987057755) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 123154966773776) (lf 92919001391241) (lf 92919001391241)) (lf 123705863938193) (lf 1597507) (lf 1941613)) (node (node (lf 44533509398541) (lf 1335350) (lf 44533509398541) (lf 44533509398541)) (lf 90067113590792198824411146) (lf 7315496973) (lf 9298262528114529304756)) (node (node (lf 711652314142883974) (lf 136351925076026) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030800529) (lf 6241820755) (lf 3244315)) (node (node (lf 86322065875085) (lf 16913309820) (lf 86322065875085) (lf 86322065875085)) (lf 1531963) (lf 139103053766869) (lf 3359067))) (node (node (node (lf 13624369291) (lf 13087473688) (lf 13624369291) (lf 13624369291)) (lf 1859747) (lf 1745097) (lf 16175194287)) (node (node (lf 7674638247921714299016) (lf 16107044899) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992683) (lf 1504246261309030414) (lf 16980599027)) (node (node (lf 12416393353) (lf 14631329882) (lf 12416393353) (lf 12416393353)) (lf 1089970077883973778) (lf 14094483606) (lf 3211559)) (node (lf 1288047087694594062) (lf 1548349) (lf 9298154428528259072156) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3342709) (lf 1204363) (lf 1204363)) (lf 53328528793625) (lf 139100906021045) (lf 1941733)) (node (node (lf 25840603750411) (lf 123155772080156) (lf 25840603750411) (lf 25840603750411)) (lf 783718705347707014) (lf 7047094345) (lf 7852679219)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 1071952929991475342) (lf 123709085573321) (lf 1139548161054572732)) (node (node (lf 120407194837147) (lf 131955220676686) (lf 120407194837147) (lf 120407194837147)) (lf 3825655859) (lf 1558296054712582170) (lf 3277117))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 106113677910173) (lf 1441187618913452080) (lf 16712081641)) (node (node (lf 113810124955787) (lf 119857371365406) (lf 113810124955787) (lf 113810124955787)) (lf 15637815465) (lf 99739700883462732043010058) (lf 68727597867123)) (node (node (lf 17044108140551) (lf 16912449590) (lf 17044108140551) (lf 17044108140551)) (lf 97318524526737) (lf 8855446076609772716176) (lf 3547567)) (node (node (lf 8043618172539944263818) (lf 133055940280416) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524816023593) (lf 68725718605901) (lf 3293511))) (node (node (node (lf 900812294652502150) (lf 133050571571216) (lf 900812294652502150) (lf 900812294652502150)) (lf 123708011454609) (lf 811075) (lf 110016382146554406048989228)) (node (node (lf 82209907429036952849072136) (lf 1335363) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 102815948431499) (lf 13758980237) (lf 942135)) (node (node (lf 10330428900450345598996) (lf 113262583201856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8855301943827497320592) (lf 7852433429) (lf 3408159)) (node (node (lf 103914654638229) (lf 16912449642) (lf 103914654638229) (lf 103914654638229)) (lf 1414163272302936090) (lf 139103053766813) (lf 3539291))) (node (node (node (lf 86321394720907) (lf 10201374744) (lf 86321394720907) (lf 86321394720907)) (lf 1417379) (lf 1876181) (lf 1974385)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 11879686285) (lf 936862535504150670) (lf 16846315707)) (node (node (lf 50029859676187) (lf 1876163) (lf 50029859676187) (lf 50029859676187)) (lf 4094107701) (lf 1843401) (lf 3326251)) (node (lf 88521357615247) (lf 68723839311931) (lf 193520556802080) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3342711) (lf 1597587) (lf 1597587)) (lf 18143888220177) (lf 106115557138589) (lf 15638225063)) (node (node (lf 43433863536647) (lf 133051376877596) (lf 43433863536647) (lf 43433863536647)) (lf 7046766631) (lf 1646791) (lf 138005152948451)) (node (node (lf 1220629) (lf 12885426230) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 123709085573265) (lf 2056431)) (node (node (lf 120407060603019) (lf 123159932829786) (lf 120407060603019) (lf 120407060603019)) (lf 3691405335) (lf 1126020867820241098) (lf 3440961))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (lf 123705863954585) (lf 11806208974138999439392) (lf 136905372803241)) (node (node (lf 113811198697607) (lf 10604068894) (lf 113811198697607) (lf 113811198697607)) (lf 1400875) (lf 120410416439435) (lf 68727329169461)) (node (node (lf 10256632912558071889926) (lf 113262180548666) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 106114751783057) (lf 14698586323) (lf 3457297)) (node (node (lf 33537051025429) (lf 1876074) (lf 33537051025429) (lf 33537051025429)) (lf 136902151184565) (lf 53332555767837) (lf 3408207))) (node (node (node (lf 5033385995) (lf 86871619387416) (lf 5033385995) (lf 5033385995)) (lf 8265006124671490523280) (lf 1859779) (lf 139104396091565)) (node (node (lf 97317584773263) (lf 14630469667) (lf 97317584773263) (lf 97317584773263)) (lf 1417261) (lf 15906611405) (lf 8121131065)) (node (node (lf 101715094462601) (lf 12885770304) (lf 101715094462601) (lf 101715094462601)) (lf 32439284441139) (lf 1810645) (lf 3522847)) (node (node (lf 6936696433977169445004) (lf 136355683172466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 138001394393259) (lf 123709890863261) (lf 3473761))) (node (node (node (lf 95118293082253) (lf 133051108442136) (lf 95118293082253) (lf 95118293082253)) (lf 1876137) (lf 1468213065706651654) (lf 1657386792259289136)) (node (node (lf 3422740499) (lf 11677384750) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 1712209) (lf 68727329366109)) (node (node (lf 50031738724379) (lf 16107724912) (lf 50031738724379) (lf 50031738724379)) (lf 7852171285) (lf 1646745) (lf 3506479)) (node (lf 720663361889681550) (lf 35738221977629) (lf 15101304993) (lf 3539307)))) (node (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 53328528777233) (lf 139101174472861) (lf 130857454813350)) (node (node (lf 113809185431691) (lf 10940039198) (lf 113809185431691) (lf 113809185431691)) (lf 3825541129) (lf 14027399305) (lf 138005018599635)) (node (node (lf 99516339626131) (lf 14630469686) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605713) (lf 132505178579089) (lf 3195139)) (node (node (lf 102815008776331) (lf 131956025983066) (lf 102815008776331) (lf 102815008776331)) (lf 35737953558581) (lf 1126020317460381850) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 9664225296) (lf 13745036271623) (lf 13745036271623)) (lf 88521223381137) (lf 106115490054320) (lf 1630362445917470794)) (node (node (lf 7600842263877932630150) (lf 138549069316126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 32438747488267) (lf 981897982089117834) (lf 139104664576213)) (node (node (lf 10671562903) (lf 15369453626) (lf 10671562903) (lf 10671562903)) (lf 132504104607917) (lf 14698569875) (lf 3375385)) (node (node (lf 51131384569869) (lf 16242221170) (lf 51131384569869) (lf 51131384569869)) (lf 136901614182553) (lf 123709890978005) (lf 3162451))) (node (node (node (lf 10403045515) (lf 10200989720) (lf 10403045515) (lf 10403045515)) (lf 811043) (lf 1646787) (lf 1080994217999302828)) (node (node (lf 114910844559501) (lf 1335397) (lf 114910844559501) (lf 114910844559501)) (lf 7315267629) (lf 1695823) (lf 136905641238713)) (node (node (lf 101715094446217) (lf 138551351017536) (lf 101715094446217) (lf 101715094446217)) (lf 133603213615283) (lf 14832803989) (lf 3260709)) (node (lf 8117414155484147122316) (lf 1126003273486450858) (lf 9298167940976811344076) (lf 3162467))) (node (node (node (lf 918828892453707914) (lf 10940022812) (lf 918828892453707914) (lf 918828892453707914)) (lf 1026919682631073954) (lf 1695943) (lf 1085498367919587536)) (node (node (lf 5570453523) (lf 13087653934) (lf 5570453523) (lf 5570453523)) (lf 1360113478899417102) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 50029859659787) (lf 16644595832) (lf 50029859659787) (lf 50029859659787)) (lf 16443154611) (lf 16711852185) (lf 3309875)) (node (lf 87421510402190) (lf 68723839311901) (lf 13060808269526108487714) (lf 3285391))))) (node (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 53328528793629) (lf 106115557187741) (lf 958565)) (node (node (lf 25840603766799) (lf 13087506460) (lf 25840603766799) (lf 25840603766799)) (lf 11745435815) (lf 5436416071) (lf 1990771)) (node (node (lf 10403111059) (lf 15369355310) (lf 10403111059) (lf 10403111059)) (lf 8781442908838841073806) (lf 123709085573325) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 13825253454) (lf 87421711769747) (lf 87421711769747)) (lf 16443220149) (lf 1794139) (lf 3473723))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 53330676293649) (lf 9298010295745849426076) (lf 66528037642313)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 15637749927) (lf 58829979639883) (lf 1099011914909499570)) (node (node (lf 954862087519273109) (lf 16107044918) (lf 954862087519273109) (lf 954862087519273109)) (lf 62125695639569) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 6862900449933387776138) (lf 15369764960) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 35737953542169) (lf 53332555816989) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 15369109520) (lf 110511187435657) (lf 110511187435657)) (lf 123708011454621) (lf 581699) (lf 68727060930667)) (node (node (lf 44533509398537) (lf 12482723875) (lf 44533509398537) (lf 44533509398537)) (lf 90068884478223274941366282) (lf 14027432139) (lf 9298276040562678857908)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 132504104607889) (lf 7852433491) (lf 3391773)) (node (node (lf 103914386186389) (lf 16107044970) (lf 103914386186389) (lf 103914386186389)) (lf 33539064422427) (lf 121510733455517) (lf 3391835))) (node (node (node (lf 13624500363) (lf 113259898847256) (lf 13624500363) (lf 13624500363)) (lf 368681) (lf 1876169) (lf 1958095)) (node (node (lf 7674638256168252850316) (lf 16107462768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611234445) (lf 1504245711217672206) (lf 16980599003)) (node (node (lf 6789122479188201341064) (lf 15033172035) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1089973376418857106) (lf 1843413) (lf 3326247)) (node (lf 1288047087694561294) (lf 35738222026805) (lf 9298167940976408625308) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3162487) (lf 1335435) (lf 1335435)) (lf 35736342749201) (lf 103916399599773) (lf 2007269)) (node (node (lf 43432789794827) (lf 15369207836) (lf 43432789794827) (lf 43432789794827)) (lf 1384489) (lf 5436416009) (lf 7718330451)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 132505178595529) (lf 1139548160517701820)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 3825655847) (lf 1558295504352788506) (lf 3350935))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 123705863954589) (lf 1441187618913452064) (lf 16175145161)) (node (node (lf 113811198697611) (lf 123155906297886) (lf 113811198697611) (lf 113811198697611)) (lf 12416524425) (lf 120410416455883) (lf 68727329415221)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 1728595) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 136354475212896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 66524816023577) (lf 51133398229021) (lf 3342663))) (node (node (node (lf 1138699) (lf 136349106503696) (lf 1138699) (lf 1138699)) (lf 8264866511433774596240) (lf 1630403) (lf 110016824868412175078228012)) (node (node (lf 79724190736521) (lf 1597603) (lf 79724190736521) (lf 79724190736521)) (lf 102816082649227) (lf 14832771277) (lf 205616728391734)) (node (node (lf 10330428900450345598984) (lf 119859653066816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8855301943827497287824) (lf 1745107) (lf 3440927)) (node (node (lf 121508719763613) (lf 133057014022256) (lf 121508719763613) (lf 121508719763613)) (lf 1414162721943142426) (lf 139103322218709) (lf 3318163))) (node (node (node (lf 95117487743115) (lf 15369175064) (lf 95117487743115) (lf 95117487743115)) (lf 1482915) (lf 1026937276964864194) (lf 1657386792527921232)) (node (node (lf 1812111379) (lf 16644333688) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 1071971074416656526) (lf 16846119099)) (node (node (lf 50029725442067) (lf 868419) (lf 50029725442067) (lf 50029725442067)) (lf 7852204085) (lf 2040033) (lf 3359023)) (node (lf 88521357582479) (lf 68723570860085) (lf 1585320401323032608) (lf 3391851)))) (node (node (node (node (lf 873787397950750854) (lf 3449251) (lf 873787397950750854) (lf 873787397950750854)) (lf 35736342732825) (lf 139101174472885) (lf 16040878279)) (node (node (lf 43433863667727) (lf 136349911810076) (lf 43433863667727) (lf 43433863667727)) (lf 3825606697) (lf 13490512009) (lf 134706483716307)) (node (node (lf 15944596496403) (lf 548918) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622097) (lf 132505178595473) (lf 2048238)) (node (node (lf 120409073885339) (lf 14630559834) (lf 120409073885339) (lf 120409073885339)) (lf 3691307031) (lf 990912328639266970) (lf 3473729))) (node (node (node (lf 13355901063) (lf 9664118800) (lf 13355901063) (lf 13355901063)) (lf 106113677910161) (lf 106115557171361) (lf 9150666052578913616040)) (node (node (lf 113811198828687) (lf 131951999451166) (lf 113811198828687) (lf 113811198828687)) (lf 32438747504683) (lf 981897982156300482) (lf 112434528969722038816768052)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 16309199059) (lf 3490065)) (node (node (lf 33537051025421) (lf 16107044965) (lf 33537051025421) (lf 33537051025421)) (lf 106115288604825) (lf 68725987057741) (lf 3457359))) (node (node (node (lf 9597722763) (lf 10200834072) (lf 9597722763) (lf 9597722763)) (lf 319523) (lf 630857) (lf 132507057627309)) (node (node (lf 114909770817679) (lf 14631067738) (lf 114909770817679) (lf 114909770817679)) (lf 3288703019) (lf 14832738445) (lf 8121032761)) (node (node (lf 10268893321) (lf 131954281152576) (lf 10268893321) (lf 10268893321)) (lf 32439284424723) (lf 2007253) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 138554706460786) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102816351084699) (lf 139103322218653) (lf 3490145))) (node (node (node (lf 112710479126669) (lf 136349643374616) (lf 112710479126669) (lf 112710479126669)) (lf 1482925) (lf 13893181639) (lf 132507057856721)) (node (node (lf 5570224147) (lf 102266258800686) (lf 5570224147) (lf 5570224147)) (lf 1433647) (lf 53331750412365) (lf 68727329366077)) (node (node (lf 32437673615379) (lf 16241279043) (lf 32437673615379) (lf 32437673615379)) (lf 12416622771) (lf 2039961) (lf 3522863)) (node (lf 87971601793174) (lf 68723839311925) (lf 15101206689) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 53330676293661) (lf 139100905971869) (lf 127558517047462)) (node (node (lf 87420906365063) (lf 95668115193886) (lf 87420906365063) (lf 87420906365063)) (lf 7046897705) (lf 1908937) (lf 133605898215603)) (node (node (lf 99516339658901) (lf 15033172022) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 132506252353737) (lf 3227907)) (node (node (lf 120407194820747) (lf 133055537627226) (lf 120407194820747) (lf 120407194820747)) (lf 35737953558569) (lf 1810525) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 13087408144) (lf 22541666230281) (lf 22541666230281)) (lf 106113677893785) (lf 106115490054304) (lf 1630362445917470762)) (node (node (lf 7600842271574581174410) (lf 11677319203) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 58827831894059) (lf 1679437) (lf 139104664576181)) (node (node (lf 10268893319) (lf 12483117114) (lf 10268893319) (lf 10268893319)) (lf 132503030833297) (lf 16309182611) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 16643981413) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 864792845361676440) (lf 123709890977997) (lf 3277139))) (node (node (node (lf 11476787339) (lf 102264782405656) (lf 11476787339) (lf 11476787339)) (lf 1368227) (lf 1679555) (lf 1135037413527748780)) (node (node (lf 114910844690577) (lf 1876131) (lf 114910844690577) (lf 114910844690577)) (lf 7315365933) (lf 44535523139599) (lf 16712114361)) (node (node (lf 10268876937) (lf 13825065027) (lf 10268876937) (lf 10268876937)) (lf 133602810945683) (lf 1728711) (lf 3309861)) (node (lf 8117414157133615890572) (lf 1126003273486450842) (lf 8265136760400524181660) (lf 3195235))) (node (node (node (lf 1171471) (lf 95667980976156) (lf 1171471) (lf 1171471)) (lf 1368103) (lf 13893165191) (lf 1085498367919587504)) (node (node (lf 10134659219) (lf 113261375242286) (lf 10134659219) (lf 10134659219)) (lf 1360113478899384334) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 16912449603) (lf 50031738740763) (lf 50031738740763)) (lf 12685090997) (lf 16711950537) (lf 3359031)) (node (lf 1318945) (lf 68723570810909) (lf 1089996469384528034) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x276e422831b1205 0x277618d832911f1 0x277441a83191075 0x277e27e84e093bb) (w 0x1d2a4f0c49908dd 0x278e3c8874b9056 0x20ac3c849e583c6 0x27a64f1843093cf)) (q (w 0x1e6a4f5c17f03c5 0x1cac3cc479b8e5a 0x24e24f6c7530866 0x12642c249ef82fe) (w 0x27ce2ba846e93e3 0x17c24fac82b0edd 0x1d2c3e849f78426 0x1e0a4fdc1e713f3))) (q (q (w 0x141441847839056 0x89c2f849fd916e 0x1dbe4f3876e93ff 0x1652500c2a70c6d) (w 0x131c4f04a038a76 0x1ffa503c4f1140b 0x14442374a099056 0x12c423745118a16)) (q (w 0x283608686a89417 0x1fda3aac72d0ea9 0x116c32787a31026 0x1cde3ec87368c9f) (w 0x1ffa3d1c2b507c1 0xc6421947f793ea 0x26742d38892941f 0x1dcc40287509423)))) (q (q (q (w 0x7ec08381f89427 0x285e09d81fa942b 0x286628282230be1 0x84c50dc17f03c9) (w 0x281e50384f2943b 0x211250fc2bf05f9 0x5a510c213041e 0x1de2511c26306c2)) (q (w 0xd6c3ab87799036 0xfb42164a2584d2 0x1acc1f786fa944f 0x1a14268867e9453) (w 0x14242374a2b8e2a 0x28be50981e4945b 0x28c6106812f03cd 0x1e42519c37706c5))) (q (q (w 0x8ec0fd4a358f06 0x28e635c86a4946f 0x79a51dc6e70e2d 0x9f251ec43113c6) (w 0x208c3e94a3f8766 0x4f40fb4a419042 0x291609e81fa9487 0x7e2523ca43113d)) (q (w 0x2dc48d4a49816e 0x2ac00b4a4b91ea 0x293647a8919118a 0x1e64527c7d90fad) (w 0x1eda529c5ef14a3 0xd0c22147b7900a 0x1ee63ec87b894ab 0x27e42f74a578eea))))) (q (q (q (q (w 0x2084411879294b3 0x1f1252ec43114b7 0x29863e88a5f9056 0x1e22531c41d03bd) (w 0x208c3c24a658e56 0x1f2a534c74d14cf 0x235c00b4a6594ca 0x297c40f48d792ca)) (q (w 0x23cc4c0801694d7 0x252c465801694db 0x236c4b480169197 0x24cc464801691b7) (w 0x29be0c381891193 0x10fc22182eb084d 0x29ce23e84ea94e3 0x29d62e985cf08dd))) (q (q (w 0x1c3c53bc2ef0881 0xedc51f4a798836 0x1724257859a947f 0x15ac4f94a7b8dce) (w 0x29f6528843093e7 0x1c2a3b9c7290ee5 0x9ec306860f0846 0x8cc5214a7f84f2)) (q (w 0x261405b89029503 0x6b400681aa9507 0x6b6283846e8357 0x2a160088015034d) (w 0x11bc46fc8df002d 0x11442298594950f 0x1dfe415877e9513 0x2a2e306860f0e11)))) (q (q (q (w 0x2a364c886cb1235 0x2a3e48c88c5002d 0xc223bbc72d0eed 0xcac2204a918596) (w 0x1c5a54ac41b1527 0x17242374a978cd2 0x2a6e41188209533 0x26ba395c72b0ea5)) (q (w 0x1d4e48f89510746 0x28fa54ec0ad03f1 0x101420489c511e6 0x23142028a3e953f) (w 0xc22462c9131246 0x1e7c22d4aa1816e 0x98413183dc9547 0x1834307870a954b))) (q (q (w 0x1ba45528a3f154f 0x2714479827c947f 0xecc1db8a3f11e7 0x228436588ba954b) (w 0x9a439387609553 0x1d8637787168e4f 0x7e2555c6e90e2d 0x4dc0fb4aad8156)) (q (w 0x1a8a558c199155f 0x1f42559c6090c1e 0x2ade17f8ab593ea 0x235a55cc0ad1195) (w 0x2aee0d0819d0332 0x67455ec0ab03f9 0x2ae655c894c957f 0x2b0622784530ac9)))))) (q (q (q (q (q (w 0x2b0e48a86cb12b5 0x247c562c6cb135d 0x2b2619b843c958f 0x7da565c6b90d45) (w 0x20ac3d94acd8336 0x1394568c7d1159f 0x2b5641187c695a7 0x13c256bc62d13a5)) (q (w 0xcdc4e94ad988fa 0x1edc3a84adb9222 0x110256fc4e515bb 0x18405c4ae1867a) (w 0x11ba571c4f109d6 0x17e427584510992 0x12d42ca4ae58a0e 0xfb41f5889895cf))) (q (q (w 0x22541f5894295d3 0x2bb64f681e695d7 0x2bbe46088fd002d 0x234e4b088d3002d) (w 0x1a82578c5cb03ad 0xc22579c6090c1e 0x284c0f34af5859e 0x183c3714af785fe)) (q (w 0x127c3424af98c16 0x131c2964afb8932 0x2bf627884f30932 0x265257fc7291005) (w 0x2c0644689b10b62 0x13c2415c82b0fd9 0xafc1e64b038902 0x9dc1e14b0587e6)))) (q (q (q (w 0xc5c2194b0784e2 0x19fc268865e9613 0x2c2e13a82b10d0a 0x4f4586c22903ed) (w 0x2c464f387ec961f 0xf0613882770781 0x2c4e37e8a5b085d 0x7da58ac82b103d)) (q (w 0x50400b4b17830e 0x183432f4b198286 0xddc1bf83de9637 0x2c7e11681f6963b) (w 0x2c862178a350795 0x1d5c591c81b0e31 0xb04592c2690006 0x27c42142b98572))) (q (q (w 0x1a0a593c1a11576 0xafc1804b29861e 0x2cb606981669657 0x2cbe17e876f0861) (w 0x1c6638d87190005 0x200238dc7ed0c81 0x1cbc38d47ed9536 0x2cc601b84f08e37)) (q (w 0xb4a599c19b11b5 0x208c3b84b3585c6 0x21da3c2c785166f 0xf3259cc3a10746) (w 0x2cf62178b3b946a 0x2cfe4a282bf121d 0x16625a0c3a11225 0x143c2374b438342))))) (q (q (q (q (w 0x1cb6396878a968b 0x207a3c5c3f31115 0x2cc0fd4b478f06 0x2d2e2dc86f89693) (w 0x1eca5a6c14311b5 0x1ca43cb47b39412 0xe8c4be47299006 0x171454c48039296)) (q (w 0x7da504c5950b8b 0x544f94a998216 0x2d460d18598969f 0x1e1c5a9c8050fe1) (w 0x1c3c1c3870896ab 0xb94175830896af 0x2d6e1ac83ca96b3 0xf325aec2bf0c81))) (q (q (w 0x1fba5aac64116aa 0x19e432e4b5f9046 0xf94322870e8cf3 0x1fde3fb82fc96c3) (w 0x16723f7cb370fdd 0x1ef259bc45108a6 0x1ec23dec79f1036 0x116c256879f1036)) (q (w 0x1ec611d81f6895b 0x2d8e05980b715dd 0x19ca5b2c4090e19 0xc5c4254b67861e) (w 0xbdc18c8b699216 0x2da64ee8b6896d7 0xf8a5b6c6470dfd 0xe944ad4b6f856a)))) (q (q (q (w 0x1bac29d859c874b 0x2dce323867296e3 0x2dd6333847d09e5 0x11ba539c66714e5) (w 0xfcc4424b778b7e 0xd401c856496f3 0x2df62aa846e96f7 0x13aa5bfc4cf0932)) (q (w 0x2cc55c4b8188ee 0x66c0fe4ab9929a 0x2e1613b83509707 0x11ba5c3c55708dd) (w 0x11ba5c4c5570942 0x15925c5c5670ada 0x8bc2fc4b8d88fe 0x2e462bf846e971f))) (q (q (w 0x2dda594c6451651 0x9c41a64b778b7a 0x14340d6434d869e 0xd3e1798a76835b) (w 0x143633580b709e5 0x29de331851309d5 0x21664328859002d 0x2e4e221837f0881)) (q (w 0x2e5613982770696 0x1cbe397881f0dfd 0x39c1a0804d01c5 0x2c8c3cf4b978132) (w 0xf43cfc45b0006 0x53c08c81170082 0x10fa01ec215029a 0x28ce519836306f2))))))) (q (q (q (q (q (q (w 0xd5e1aa83571649 0x1c1638283870d8d 0xf0a135c26b002d 0x2c8e220843f0552) (w 0x7e228fc51f08dd 0x10640ef4b998132 0x7e40838a369737 0x1c5420283e0973b)) (q (w 0x2e8624c85f8973f 0x1c225d1c3e50e1d 0x8e40fc4ba58aae 0x1242374ba78132) (w 0x29f42f6404984ea 0x178423485e29753 0x178e28285f08bc3 0x1a825d5c7d9100d))) (q (q (w 0x12542b24bad8ab6 0x133c26b80e4975f 0x2ece19a83089763 0x78c5dac9f90bd9) (w 0x16742648598976f 0x2eee411874c9773 0xf2c5deca6903c9 0x17e25dfc3ed041e)) (q (w 0x1e7a5e0c24d0a36 0x12e2252c4a50952 0x2f0e2cc859500ca 0x1b0a5e2c3fd085d) (w 0x197a5e3c37d0d36 0x1cbc3e2465f89aa 0xd0c33f472f8b12 0x138c56885ea9793)))) (q (q (q (w 0x191c31e4bcb89fa 0xb424b804c979b 0x1a125e7c2af092f 0x8fc21f4bd18c5a) (w 0x1f1e5dd87c697a7 0x2eee0bf858d13d6 0x2f562c0857b08dd 0x147a5c8c5791721)) (q (w 0x5b42c6451f8a32 0xbbc32f4bd7894e 0x1f225ecc6850cfa 0x16243f8c7f1100a) (w 0x11ba5edc4a70c86 0x195e57d867f0cae 0x7945eec9f90be1 0x2f8604484ff17bf))) (q (q (w 0x1c5a5f1c16b03c5 0x80c4294be58dda 0x1b943844be7905a 0x39c014804c97d3) (w 0x11f42b2402981d6 0x2fb62d2858c97d7 0x2fbe278803115c5 0x2fc6032805d09dd)) (q (w 0x162c5f9ca610bd9 0x2fde11881fa97eb 0x19c23ebcbab0fad 0x7e2314c629064a) (w 0x8c40f94bab831a 0x2b442704bf98132 0x23d25fec5f117f7 0x2f740f14bff8d96))))) (q (q (q (q (w 0x300e27e866e9803 0x86444f818910fd 0x13f44854c05841a 0x26411b81f2980f) (w 0x302620e843e83e7 0x2f4a605c20d10b5 0x1e9c22d4c0d880e 0x303e52d86fe8f4f)) (q (w 0x30461f68225085e 0x7da609ca410df1 0x27e40f14c1583fe 0x1f6c3cd8bc4982f) (w 0x306e1f983ca9833 0x307633787d70bd5 0x208641188210dfd 0x227a60fc3430879))) (q (q (w 0x792610c835014e 0x5fc6004c2393f2 0x309e27e8672984b 0x227a614ca610bdd) (w 0x17aa615c8350422 0x28043114c2d8fa2 0x1ae45f44a018c36 0x302e605889e985f)) (q (w 0x230400b8b190272 0x5fc1e748c191fa 0x30c611388349633 0x116a619c17f0b19) (w 0x17ec35047a58f4a 0x1aa41be86c6986b 0x89c6104c378d42 0x2b442f74c218426)))) (q (q (q (w 0x8440448c3989c6 0x1ef422d4c3b89fe 0x2b4e56985f08f7b 0x16723e5c7d90f95) (w 0x279c3e24c3d834a 0x17b24f3c42f0f8b 0x173c5f44c199832 0x16943848910987f)) (q (w 0x15542fc4c418b3e 0x311620383de9887 0x1bf2623c2b10879 0x18b433e4c49968e) (w 0x7dc02e81fa9897 0x313e04481e4989b 0x792628c3a10865 0xa3256fc08915be))) (q (q (w 0x183c361428d84be 0x1b1630786c48d87 0xd922ffc2650bfd 0x114c2a1436584c6) (w 0xb4e13082d28a87 0xd9a168c26105a1 0x98c1b1436784c6 0x1b1e30786c686c7)) (q (w 0x197225dc4510975 0x114425c465d8c1a 0x12de22884b68973 0x281225ec4510979) (w 0x182c31b4a0588a2 0x196e306865a8c6f 0x2d8a5b4c42916d1 0x183c5c44b63815a)))))) (q (q (q (q (q (w 0x2cd61308b349713 0x1c125e3c60f178d 0x96416347058ab6 0x11d62238474858f) (w 0x1ada315c6030c55 0x96c1ad46b78c0e 0x1946302865086b7 0x14ca326c6050c99)) (q (w 0x96416245338896 0xa1612b8284858b 0x19e22fec25d0bf9 0x2a7c55246798c1a) (w 0x28ce1318a32953f 0xae2512c25b1449 0x112425242b984b2 0x2a962318ae4894b))) (q (q (w 0xa391c7230005 0x1c7400147258e4a 0x1c7e38f80028e3b 0x9a2001c7210005) (w 0x1d6413447218eae 0x1d663ad82688eaf 0x9a23adc75d04d1 0x1e8422d42698ebe)) (q (w 0x1d7640886ce88b7 0x1b3a3afc8150d9d 0x208c3a346cf901e 0x1cfe40b873e8e8f) (w 0x1d0239ac8050e69 0x1e7439c47418fb2 0x1d0e3ce87428e73 0x1f723a4c79d0e91)))) (q (q (q (w 0x206c3d4479d9036 0x1d8e40d87628f43 0x1f7a367c81b0d9d 0x207439847a9903a) (w 0x1c7640e871c8e63 0x116a3abc81d0ead 0x204c38f445b903a 0x1d6640987588e3f)) (q (w 0xa3ecc7fd0ff1 0x1ff43ad40038ffa 0x1cce3e787328eb7 0x1f023d6c7cf0f59) (w 0x1f3c39147c18f9e 0x1e963e787a48e47 0x1db23b3c78f0ecd 0x1e3c392476d8f1e))) (q (q (w 0x97e12f80168e4b 0x5a137c26f002d 0x98400b426584ca 0x98e131801684c3) (w 0x5a136c26d002d 0x237400b478f919a 0x1f7644e80168f9f 0x5a3efc8eb002d)) (q (w 0x21f400b47f991ce 0x201647780168ffb 0x5a407c8e3002d 0x2413e40179066) (w 0x3e007827c8013 0x9f2009c01304f9 0x11342fe427d919e 0x25b446f45fd8c02))))) (q (q (q (q (w 0x17fe30485fe9023 0x1c12409c553178d 0x115413247058c1e 0x1e3e222878e84cb) (w 0x9f23e7c96b0f9d 0x134433c427d92da 0x1f7645487dc8cf3 0x1fe23efc9790fbd)) (q (w 0x221c3fe47f992ea 0x20164be88048ffb 0x5a407c971101d 0x102451f4017907e) (w 0x205e1088be0902b 0x1ed240dc46b1549 0x5d460d481d95aa 0x20ce37287169047))) (q (q (w 0x21f6007800904c5 0x1df244ec3eb085d 0x1df61ad85330f82 0xb42466c06305a1) (w 0x233e1f183df05ca 0x190246ec00d021e 0x1ca433948df878e 0x239e3e381e491c7)) (q (w 0x1aa2475c5511759 0x7922a9c6a30aa6 0x25ae27388ef95ba 0x28fe03f816903f1) (w 0x198438b4aa58b1a 0x13ac03084ba95cb 0xbbc58d4bad89e2 0x163a5e3c67d0d0a)))) (q (q (q (w 0xbcc32e4be18f8e 0x30fe61f8c1b8e1a 0x1632629c3fb0e4d 0x16c40ba86ff14d6) (w 0x15c0eb4c5587e6 0x110262bc18903f2 0x16c45eb4c598832 0x30d62978c3498b7)) (q (w 0x10c262ecae51215 0x17ec5e64c5f981e 0x318e2fd86a898c3 0x76c07f83850249) (w 0x17e2632c1f703ae 0x9162ea851b048a 0x15bc633cbff121d 0x31865a98c6098d3))) (q (q (w 0x1c5a471c8e30861 0x29cc47f4c6b8cce 0xf32636c4a3094e 0x245774bbd977a) (w 0x1a92637c00f0026 0x79a638c3530a5e 0x9fc3104c738eaa 0x19644664c758c4a)) (q (w 0x1c3c63bc3df07ba 0x23be47784e298f3 0x1c0d74c7b8112 0x31fe03f81fa98fb) (w 0x3206044850111dd 0x318e1a9852f18c5 0x2f62641c1690b1d 0xc3c62f4c858c5a)))))))) (q (q (q (q (q (q (q (w 0x18b433e86850c8a 0x321e3238c5498bf 0x1c3a501c6eb1405 0x120c2b24c898812) (w 0x32361f284409917 0x129c3974c8f861e 0x1914341472f8c8e 0x324e18786ff1923)) (q (w 0x10d264aca5f0b15 0x10ba21ac8290f36 0x2d9a64bc1e313c6 0x297437e4b678c8a) (w 0x297635685b107fa 0x97a64cc4130e19 0x27c0fd4c9b8062 0x327e11a8a44993b))) (q (q (w 0x110c21f82eb0695 0xcf420284409943 0x3296323866e9947 0x1a4c3458c491045) (w 0x306c38446938b62 0x128c0b4859a9837 0x32a62518594994f 0x32ae21987290ce9)) (q (w 0x32b60b685b10b15 0x1102657c3870d85 0x4040924cb1861e 0x1592659c1df03b6) (w 0x32bc3874cb58066 0x30c42184caf8e12 0x19fc33e830f0a3a 0x20d452789fe9863)))) (q (q (q (w 0x19f4618851d0f32 0x30c64838c6e93ff 0x18c433e84f513fd 0x107421088f91862) (w 0x310438786bf07ca 0x21fc2cf86610ca6 0x87c5d449ff8b4e 0x1ef63de85329883)) (q (w 0x1e7a637c02308e9 0x293c2f54cb78126 0x17642ed846e9973 0x32ee3cd87ba8bb3) (w 0x31be2718c6f09c1 0x11c465ec52f0ac9 0x1fee39387fa997f 0x10ba5d2c5551749))) (q (q (w 0x191c37c4cc1844a 0x1984317861a9987 0xd1c2204cc588f2 0xedc1d98c30998f) (w 0x1a0c24d867e9993 0x33361a386849997 0x1eac299845918dd 0x3ec001871d0f7e)) (q (w 0x16240288023199f 0x297c27084e30b1a 0x33462f587d1159e 0x1a82669c13d03e9) (w 0x335e2ab8cd58a6e 0x335637286bd19a9 0x30c266cc4cb0971 0x110c20b8cdb8682))))) (q (q (q (q (w 0x23e441a8a79087e 0x33760ff821f043a 0x110a66fc415001d 0x216a670c243068e) (w 0x86466e88f91992 0x4fc6054cc9843e 0x1faa460c8c10286 0x1bac57247eb8e4e)) (q (w 0x337652085ec9817 0x29442f64ce38dfa 0x78a673c42f19cb 0xf82674c1290eaa) (w 0x65c1ef4ceb8812 0x33be1f58c4099db 0x1592678c3870d8d 0xde41b24cf38252))) (q (q (w 0x1c3a67ac3e307c2 0x29640f14cf787a6 0x33ee0c983e099f3 0x163267ec51f0bf1) (w 0x44446e4cff91be 0xf7c17188cc91bb 0x340e2b38cfc9a03 0x118c330862f178d)) (q (w 0x341656e84e28c5f 0x11ba683c7271019 0x1b8a2e3c5cb0b8e 0x1bf41cd8d098d56) (w 0x1f4c3cd8a9b085e 0x317c27a85ef0fb6 0x1d643b482c698bf 0x1d663168c5e858f)))) (q (q (q (w 0x216c04c82231069 0x7dc52381f91182 0x19ca3b4c1ff113e 0x23d2523c4e30f66) (w 0x1bfa62fc90d0d9a 0xfcc2f78a419482 0xe41464d0b8b72 0x343e32987089a1b)) (q (w 0x186a688c4fd18b9 0x17c2686c61d1a1a 0x344e27187b70faa 0x332410f8a7911f1) (w 0x32163308c849993 0x281268ac39b0865 0x15dc42d4d178a9e 0x15cc2b4846e9a33))) (q (q (w 0x34563cd8d149a37 0x15f62c1857d08dd 0x32da68ec3bb0885 0xeec21f4cb7811e) (w 0x34861f6842e9a3f 0x10c2691c1910b31 0x32a45fe4d2587da 0x1c32654c4710abe)) (q (w 0xd92693c6c1081a 0x34a61ee83e1021a 0x30c2695c6250c35 0x2ea2696c41f0842) (w 0x29842c64d2f87da 0x34ce0b481f69a63 0x301a69ac5410d51 0x22fc47d8cd10c5a)))))) (q (q (q (q (q (w 0x13f43238c1c980f 0x317c3438c069a6f 0x319c48485a5094e 0x1f6c68a86e29a73) (w 0x89461885ed0d76 0x23e4187833f068a 0x20d43308ccd0d0a 0x13d427e84ff1216)) (q (w 0x1a1c45f88fb19a2 0x279a668cc6718be 0x334442d49e787da 0x24242538c670aee) (w 0x1d6268acd390b4a 0x12643174d3987da 0x240c68a89108c5f 0x1c34696887e9a2b))) (q (q (w 0x301c319859f0b4e 0x34b652885f0980f 0x13f447c8225085e 0x21fc48583e5083a) (w 0x167c2d389ff0e1a 0x301c3718cd10736 0x23f468d857710b6 0x24242538687120e)) (q (w 0x317c3728c670d72 0x301e179870c93ff 0x27fe48189ff1a29 0x18aa668c7d70bdd) (w 0x202c3f386b708b2 0xb6c405c75b0eae 0x1bfc14d83731a2b 0x2bfc54d86730df2)))) (q (q (q (w 0x34dc2f587d50fa6 0x34de34384fd0c8e 0x165269dc12f03c5 0x317269ec4d50996) (w 0x1b4445f89051a6e 0x317c3758c671212 0x34de2e48c2e98bb 0x346c69e8c5d1222)) (q (w 0x319c48388fd0a76 0x24044818c5f0dd6 0x33cc6004c5d93fe 0x34442cc81691952) (w 0x216c0c6889f041a 0x1bac29d85770b32 0x317c48885b910fe 0x27fc480890318ce))) (q (q (w 0x346a654cc5d0b3e 0x33ce375853b1a7a 0x31742cf8ca9185e 0x2404633890711fa) (w 0x32924ffcc5f13fe 0xd743524c5d89fa 0x33cc69b4ca98d76 0x101421e4cf39a36)) (q (w 0x34de00281449a23 0x7e24ffcc6913fd 0x35060538d3f8456 0x350e333847d0c35) (w 0x301405388c103f5 0x88c44f8769106a 0x7e23b4c1ff041a 0x21fc41a818d014e))))) (q (q (q (q (w 0x83410c8223113e 0x2745774c0583fe 0x32944854d458146 0x19ca6a3c6250c5a) (w 0x171c2cd4d498fae 0x204e40987109a97 0x13c46a6c0310519 0x353e153847d0cce)) (q (w 0x32f26a8c6ad0df9 0x128c03085891182 0x177a460c4eb09e2 0x5a40f24cbd88ca) (w 0x35561b48a249aa7 0x35326abc4a309dd 0x351c37186210772 0x11f463684f309ea))) (q (q (w 0xc3c3384d478946 0x3566371843d0c4a 0xfb447c8d4719fd 0x1bb437588f71202) (w 0x16226a3c6470e2a 0x345261acbcd186a 0xdcc33786730536 0x30d425789009a2b)) (q (w 0x13d453984a31a36 0x241448388fd1a2a 0x297c4878687117e 0x1f5457f87d11056) (w 0x2a6c37c86ab0dfe 0x243c6a386470fa6 0x2bfc3e8882b14be 0x1be435586ff0faa)))) (q (q (q (w 0x242432387d31536 0x22fe48889ff11fe 0x27fc47f87691a31 0xeec5e94905921e) (w 0x22fc48285ec986b 0x22fe4858c5f1206 0x27fc47f86e518d5 0x2df245fcc5f117e)) (q (w 0x13d463649058992 0x1bfc3698cff183a 0x297c4158a9b0df2 0x33fe32387d10fa6) (w 0x15d43e48c611401 0x13d442d8c6d1182 0x33fc2f685eb0ed2 0x27fc47f890708fa))) (q (q (w 0x240448486d11216 0x1c5437686eb11ee 0x317c45f89110e2e 0x27fc47f86671206) (w 0x23fc3338c5f1066 0xcec54f476993fe 0x22fe204843f0882 0x1672460cd070d6d)) (q (w 0x19f247bc5410346 0x18b45398a9f8996 0x346c630c5090cc6 0x27fc47f890711fa) (w 0x14245a247698ed2 0x143e2878b80968b 0x2eb23b4c769121d 0x2ffc3b44b8188fa))))))) (q (q (q (q (q (q (w 0x2ffe03281f88ed3 0xde41b14c6d89e6 0x2a7e54f8bc699ff 0x2f22683c22d0881) (w 0x1f5c2f84bc98c62 0x353c27a8d158cde 0x11f46a186230c4a 0x243c3168d429a33)) (q (w 0x351e4ff88ff0d92 0x17fc32386671a31 0x27fc47f88fd1212 0x2426488890b1206) (w 0x351a485c48109e5 0x243447e89090bfe 0x12bc68d8c669213 0x241c47e853b0b2a))) (q (q (w 0x1bac4ff88ff0b3e 0x24442d289011212 0x348a484c9030ed2 0x150a633c6eb0a82) (w 0x41c5f54d198a9e 0x127c5004d23821e 0x194c6574d478c36 0xa841464caf88d2)) (q (w 0x24244198c5e9a9f 0x24264ff88ff0cce 0x19d26adc4f51801 0x14142f18d5d8fae) (w 0x1b242bb890e9abf 0x2424602885b121a 0x1da448885a51202 0x243e4ff88ff1206)))) (q (q (q (w 0x35861088bab113d 0x30aa6b1c50b13e5 0x2bba5b1cd4516c6 0x13bc27884b508fe) (w 0x21fc4878c6716c6 0x24442d289010b72 0x240c48487690b3e 0x20d2615c9ff11fe)) (q (w 0x216c48388fd1ac6 0x27fc47f8909180a 0x240c48885a51202 0x7fc6b048fd8ed2) (w 0x241c47e8c2a920f 0x21fc633890916c6 0x2404487859f0b72 0x240c3b489110b4a))) (q (q (w 0x23fc33389ff11fe 0xedc1a548fd93fe 0x29e420e8bd30882 0x88c113885b11f2) (w 0x20cc47e4835906a 0x7fc664490798be 0x1c341c18cda921f 0x107453c843f0882)) (q (w 0x2bbc6108a169223 0x227c6a081870312 0x23e4112821310b6 0x243c43f81ff1222) (w 0x198c487887f106a 0x7fc47e89070e2a 0x240c3b4859f1212 0xf7a3b4c9ff11fe))))) (q (q (q (q (w 0x31a43b448359446 0x216e53283cc8ed3 0x15fe2fc857f14e9 0x1fca43fc6bf0e19) (w 0x15b453a489f8f72 0x11bc26a867c91f3 0x240e316861a91fb 0x194c38486db0cf9)) (q (w 0x2426177870a920f 0x1b12487c05700f5 0x244637186c58aae 0x27fe2828d490bc5) (w 0x17c21c3c3870dc5 0x29c0fd4a179aba 0x2bbe15a863e94cb 0x2d8e24f82ad0c6d))) (q (q (w 0x19d2602c1750b15 0x50c0fe4c218c4a 0x317e2d28d2e9857 0x3062664c187151d) (w 0x16e45d44c198b72 0xebc4954cdb87fa 0x16945298d249a5f 0x35261fe892c9a8b)) (q (w 0x3586279850b0975 0x281a6b1c3f30dfd 0x35965c6847f0a9e 0x33226b3c14303f5) (w 0x303c6924cc98312 0x35a63948b72981f 0xbf26b5c3af19cd 0xfdc217476f8ede)))) (q (q (q (w 0x10bc1b786fc9adb 0xc4c390436f87ee 0x2cec6924d6f8622 0x5f43914d7187da) (w 0x17442374d7382f2 0x1bb45724d758baa 0x33be2d38cee9aef 0x35e61f383a7085d)) (q (w 0x35ee188831304d1 0x2a3a6bec1a10b39 0x35fe4918013001e 0x17542e98d491101) (w 0x36060cb83e09a93 0x353e01883031a9d 0x2fd26c1c53f17d5 0x246bf4d858b4e))) (q (q (w 0x34ae2fd8d2a9aff 0xc2a6c3c41307c1 0xce418440a18142 0x89c18b8d449b13) (w 0x36362b381ac9b17 0x34c60bf8d310bd5 0xc226c7c12917d5 0x2bc2794d91865e)) (q (w 0xc2c59a830c9b27 0x2d463778b50966b 0x7e21afc35f0d4d 0x2dc2784d95845e) (w 0x36662cf85ec9b2f 0x162225dc4c70975 0x36762f68d9b94c2 0x367e0ce8199151d)))))) (q (q (q (q (q (w 0x17e26bfc9231afd 0xedc2214da18a2a 0x10fa6d2c3411b47 0xcec62c4da78766) (w 0x36a61b083de98b3 0x10fa6d5c18f03b1 0xaac24b4dad882a 0x35fa24bc0e301ce)) (q (w 0x36aa6d7c419082a 0x4040ef411d823a 0x2745474dab83b6 0x288c69a4db18146) (w 0x1a8a69ac919151e 0x110a6d9c35d0d76 0xa1c1824db5846e 0x10142018d7e9b6f))) (q (q (w 0xf8408683dc9b73 0x36f63e885ec9b77 0x35fa6dfc1751609 0x7926e0c3b3076e) (w 0x15dc4354dc382da 0x1d4e1d087531b8b 0x28226e3c21d10f5 0x2d1c5b64a098dce)) (q (w 0x16625a3c3f3160a 0x21ea6e4c6e70b8a 0xdf41b24dcb87fa 0x42401782629b9b) (w 0x30f63778c3c9b9f 0x28b26e8c77705f9 0x1fda516c4eb0a1e 0x2e0a3fbcb73057e)))) (q (q (q (w 0x2cec2184b838282 0x375608482629ba7 0x1aa4350837d06c5 0x283629f8a0c9baf) (w 0x143425dc4bb09e1 0x376e21c82549bb3 0x2b3268bcd1709e1 0x14ec3544acd8282)) (q (w 0x1a841be86a89bbb 0xb645924ddf8a76 0x377c1b186a89bc3 0xc841344de38a76) (w 0x33d61678cf49bcb 0x379e2ce8bb90971 0x35a61948d691a49 0x37a6130825f0619))) (q (q (w 0x143622784510a19 0x2b620b1c1631bb5 0x2b46364ddb8cd6 0x50c0a088d698db) (w 0x188c153828c9bd7 0x8944344ded8c36 0x37c63c283cc9bdf 0x2e323a9c753123d)) (q (w 0x67c5994df38a9e 0x2c0e3338b029667 0xf841f1840306c9 0x1e141e44df58dde) (w 0x1fbe3f786408f0b 0x21626fbc14103ed 0x11f43114df98282 0x37f60cf81f89bf7))))) (q (q (q (q (w 0x37b26ffc5cd03b5 0x1bac6f14e0188fa 0x380e68c85649bc7 0x177a668ccd116e5) (w 0x3816386870b09aa 0x2d1a1e9c6a307a6 0xc6c41c4e078b72 0x382e57c89c09c13)) (q (w 0x3836304860b1a85 0x2faa707c31918a1 0x345e23e8b751a2e 0x384622686011649) (w 0x188a709c47d0c41 0xf82019c0310066 0x17342cd4e158dde 0x355a70bc6e7031a))) (q (q (w 0x18b430e4d5789ea 0xd541f783c89c33 0x5bc08b81be86ab 0x22c04b88309c37) (w 0x22ac04388409c3b 0x140433a4e1d9c3a 0x345627e8d149c3f 0x2232710c4fd1a25)) (q (w 0x84441d4e2387fa 0x1a82712c951114a 0x16e42f64e278a76 0x38ae0978aec9c53) (w 0x2292716c4fd09c5 0x1daa717c94d012e 0x25623b5c2c50e46 0x3222718c84d066a)))) (q (q (q (w 0x243ef4c898dd2 0x22719c9bd001e 0x232271ac3310656 0x38de49e800f0012) (w 0x38e60d086ef07c5 0x38ee09d80b103f5 0xc2271ec19b155d 0x20742714e3f8cd2)) (q (w 0x129c643481d8b1a 0x98412f83049c83 0x390e13e800f0012 0xc24182805d1935) (w 0x38de0098e369937 0xf841ed86ed06c9 0x36ee6dd8c9a9c8b 0xf82721c0131c85))) (q (q (w 0x391e1648dbb9b76 0x16462c885510a85 0x22cc004800f0fb9 0x2dcc3d984e29c93) (w 0x4c72447b3894e 0x10d45b64e499166 0x392e1fe821b0b62 0x2400780131195)) (q (w 0x2c44654e4d92a6 0x1a142688b1a9c9f 0xf541824b1b8cfe 0x2ac058826e87ab) (w 0x393e0558e4e9ca3 0x394e0cc819d1195 0x30e272ac1110b39 0xdfc1ee4e57894e))))))))) (q (q (q (q (q (q (q (q (w 0xaa415183049cb3 0x39761188c9c9cb7 0x12e272fc4111a51 0x12e62ce8bb9016e) (w 0x263272cc3771cb1 0x2262730c4ff0a0a 0x236a731c5a50b4e 0x399649c819d0332)) (q (w 0x138a21ac4351aa1 0x1e946f24d51959e 0x1c9c3f185fc9bcb 0x39a625384e09ccf) (w 0x37da735c4a709c5 0x134c0ef4e6d830e 0x37da737c5d50bf2 0x2ac00b4df78332))) (q (q (w 0x7f2738c0b1014a 0x2e0a739c1430162 0x39cc130853d0972 0xb3c0d086ef166e) (w 0xed41dc80088973 0x39de3708d429ceb 0x161270ac1a11c29 0x36a273cc46308d2)) (q (w 0x16e44d14da98dda 0xf82731ce631116 0x39ee0ce81f900be 0xf6a701c6ed1c05) (w 0x373c1ef4e7d86ee 0x1ae43854dcf83f2 0x373e73d8dce9cff 0x20da740c06116e1)))) (q (q (q (w 0x100c21f4e838116 0x1c5c1ec830c9d0b 0x3a1e26a865c87b3 0x379a744c33104f9) (w 0x179254cc00d1532 0x2c02745c46308ca 0x3a2c5d04b019cc6 0x3a361dc84429d17)) (q (w 0x1c32747c6471169 0x27fa743c70b1d0e 0x14842374e918446 0x17142ef4e938a36) (w 0x156c2ec84cf14ea 0x14a4231852a9d2b 0x14ae23485268a53 0xb4a74bc4fd0bdd))) (q (q (w 0x9c472d830b00be 0x360272dc2a90546 0x3a543874d818826 0x198433f4e958e16) (w 0x1a0a74dc62d1d33 0x1940d34e9d8cc2 0x3a7e36688a0834f 0xdfc3714ea19172)) (q (w 0x22b2751c6c10e26 0x129c2c64ea5894e 0x148e291846e9d4f 0x3aa60cb86ef0b31) (w 0x18da20fc41f0e19 0x1b841588eab893e 0xbf402883cc9d5b 0x3abe15f89f50f06))))) (q (q (q (q (w 0x22b2758c2bf0c7d 0x18cc30e4eb38b4a 0x176421087129d6b 0x2b2e3728aca9d6f) (w 0x273224dc49b0c6d 0x12cc2cb4eb9894e 0x106c21e4ebb8b7e 0x17c1824ebd8656)) (q (w 0x106420a8e489d7f 0x376e0578dda9d83 0x392275fcebf0615 0x2aa2761c343067a) (w 0x149470e4ec58c5a 0xed47244ec78a26 0xa9c1854ec98772 0x5046f44ecb855a))) (q (q (w 0x3b3e31a8b1a9d9b 0x203a69dc2011a75 0x26d473a800f0026 0x39fa768c3b9076a) (w 0x2ac57a4e7f8dca 0xeec203843e9da7 0x20c411388ae9dab 0xcf46bf4a219442)) (q (w 0x13f448d4ed78686 0xd046bf4ed9924e 0x36342fc4edb8676 0x3b762df8b8a9b1b) (w 0x246a76fc57110b9 0x13f42f84ee1812e 0x37fe0c68dfe9dc7 0x4de09b813b151d)))) (q (q (q (w 0x19e22ffc4550bfd 0x43c2c8467985de 0x197e306865e8b23 0x312a693c6e91a4d) (w 0x28847124c4b8cc2 0x241622889049443 0x37725e4c6611791 0x8fc76a4ddd8dd6)) (q (w 0x23de37588f69c4b 0x21f208ec40b0239 0x1bb46d9487d8026 0x36de3348db69b67) (w 0x360272ec13b1cb9 0x199c6fd4d818dd2 0x1d4e21487529bf7 0x206a708c25d1c21))) (q (q (w 0x2a245e1481b88d2 0x30de5798c369787 0x1daa3dec44b0f79 0x199c700476b84b2) (w 0x336e10f8cda9c03 0x2a6275bc2791d6d 0x9c47674a998336 0x2e5e0028b969d9f)) (q (w 0x359232bc2790cad 0x1bb469a4d658016 0x30fe3728c3e9a6b 0xf4a76acbeb1bcd) (w 0x19843ac43d38dd2 0x2fc00280c08eb3 0x306331850e817f 0x21f2287c6eb1bbd)))))) (q (q (q (q (q (w 0x1ba4675487d84fa 0x377e3778e0299d7 0x345a5c0c6671701 0x3467a4d178cce) (w 0x2e5e11b8b9699eb 0x35aa349c3f30d25 0x2dc6ec4d6b844a 0x380e1948e4a9bb3)) (q (w 0x3442725c2e90cb9 0x24f471b4ee5960e 0x154c36386a29c6f 0x32d60178cb48aa7) (w 0x3b9e1da8387087d 0x10f263ec00518f9 0x13fc4284ee9960e 0xba41694eeb9326))) (q (q (w 0x19fa776c3051d7e 0x2db2777c60b0c1a 0x18fa778c7d31536 0x8644424ef38c8e) (w 0x326e0318c9a9deb 0x7e277bc9050bf1 0x3bee0558ef98312 0x302277ec6eb0e2d)) (q (w 0x1fac3154c09845a 0x3bfe2ff861a8fd7 0x1b8a6d6c22d1b59 0x14044c24f018c5a) (w 0x3b0421f4f03908a 0x3c0098de89e0b 0xcac198827d1c6a 0x3c00988049c6b)))) (q (q (q (w 0x163a783c9c10012 0x129c3214f09894e 0x19f426c8bc69e17 0x3c3e2d2895c9e1b) (w 0x512555c6651555 0x129c6824f11820e 0x10142018e429a0b 0x3c562e08c889e27)) (q (w 0x354278bc7f10c85 0x17545c54f19894e 0x3c76312861e9e37 0x24007801304c9) (w 0x4c12f4f1f8c12 0x3c8e13e800f1e43 0x263a792c32b1a21 0x2682793c84d0a02))) (q (q (w 0x1e32794c8970b62 0x12bc5c5478d8eb6 0xee4198843c9e57 0x68c72a83de9e5b) (w 0x242e05a890a9cab 0x3a5a797c6471249 0x4b43924f319de2 0x1bbc0cb859a9e67)) (q (w 0x2db43f68b729e6b 0x3cde3328d888fdb 0x1c2a79cc2430881 0x12545be4f3b8dd2) (w 0x188279ec5651582 0x20c279fc6690906 0x18cc4884f418636 0x36de1988db69e87))))) (q (q (q (q (w 0x1b8a7a1c3b91e85 0x1c544814f458772 0x3d141da8f1e9207 0x19c5b84f458dc6) (w 0x37c417e4f4780c6 0x3d260a18df89be3 0x21bc007801310b1 0x1a927a5c86f0012)) (q (w 0x203a7a6c6ed11ba 0x26d4009800f0012 0x4c00482609e9f 0x3c00488d29ea3) (w 0x395a7a9c9890026 0x5ac4454e578116 0x3d5e0f28a1b1eab 0x1fbe15f87ef143d))) (q (q (w 0x3b5a7acc6e907b9 0x1b040098e330d9a 0x307c780860f0d72 0x38ca60fc43d067a) (w 0x3c7c43e8acb0d9a 0x106c3688e0b0026 0x106c6bf8c1f082e 0x2f22719cc1f082e)) (q (w 0x307c31a86e30e06 0x1ae43714bc99c66 0x2d5615f8b54983f 0x20e449a85a71cad) (w 0x24fc4418939126e 0x261425389949c67 0x3d560bf8f549caf 0x243ef86cd1afd)))) (q (q (q (w 0x2b2c7adc00f0026 0x195478f860d10fa 0x3d765e483b9076a 0x34327afc4a71775) (w 0x10247ac4f618cc2 0x3d8e2048f3a9eb3 0xbdc7b2c62d1ec1 0x2f241da83b91e3e)) (q (w 0x19947778e429ecf 0xed47b38c31066e 0x1da2618cbc90772 0x22c4c74f678cca) (w 0x1b7419e8e989ed3 0x30c420d8bc90e16 0xafc492470b9eba 0x18b433f4bc99226))) (q (q (w 0x30c419e870b0e2a 0x1b24402470b9eba 0x236c2d388d69863 0x2446d4e998ffa) (w 0x20b27aec00f0026 0x24aa7b5c21d0432 0x24a27b6c9d50d9a 0x3db67b686c90d96)) (q (w 0x3dbe0ba817f10f5 0x246a7b8c16d1105 0x21127b9c9251cd6 0x286a7bac209041a) (w 0x5a7bbc2fd1426 0x269c7ae4f79801e 0xbf452b84e29ebb 0x3df60438f769ef7))))))) (q (q (q (q (q (q (w 0x17a449a84ff1c65 0x38ce4418839043a 0x16627bfc6610c39 0x3e0629d8bb91e7a) (w 0x16645b8849f1209 0x27ea7c1c53b0dd6 0x34ea7c2ce97012e 0x8dc2204f8782d6)) (q (w 0x3e2e1548f5c9f13 0x10c27c6c02f03ed 0x82c2174f8f8632 0xa543154f918742) (w 0x3e4e04b8af6852b 0x2bb27cac1ff087d 0x255a7cbc317010e 0x25525b5cb6b13ba))) (q (q (w 0xd227ccc9cd144e 0x191c7584f9b8552 0x38c15583489f3b 0xcd4220434981ce) (w 0x114c2308c369f3f 0x2946c44fa188aa 0x3e8e19d84409b13 0x1cf27d2c85b0b19)) (q (w 0x167c0ed473d8e96 0x5fc04381e49f4f 0x3eae11d81f89f53 0x1e927d6c79b1981) (w 0xfdc6294faf8b66 0x373e6e781f698a7 0x1e9e2db85b30f4d 0xbea7d7c5b71f5d)))) (q (q (q (w 0x1f842fe47858f0a 0x1ab43598e669f63 0xbf401082848d5b 0x140c2f8402185f6) (w 0x35060c58d409f67 0x16dc2d984fd0959 0x2db45b98fb30b4a 0x1e6454d8aff149e)) (q (w 0x12b621887930f2e 0x2aba2d9c06d03a9 0x1d8c01045b7830e 0xad41e740218e42) (w 0x3ede2a08b509f6b 0x7e2051c0a31605 0x130c3274fb9814a 0x26e04d8af48987))) (q (q (w 0x11d2327c5a50bdd 0x3d8257ac7250f5e 0x6245cc4fbb8542 0x338c36a8ce69f7b) (w 0xf34653864299cf 0x1c62653c7831056 0xa1c75a417b82f6 0x1bfc59484309d6b)) (q (w 0x1a1430984f09653 0x1f146194fbf8a26 0x9145ea4fc1885e 0x1ade40686b69f87) (w 0x1632406c3291c3d 0x2eca70fc6ff0c76 0x199438b4bb3856a 0x10541d98bd29f8b))))) (q (q (q (q (w 0x193e282864e9f8f 0x10ba7e4c1330e31 0x141c5ea4fcb8722 0x3f3e18784309f9b) (w 0x3f460bf85a519f1 0x313c7e9c7c717ad 0x3f5e2bc8cfc9fab 0x15ee2fc857b1d25)) (q (w 0x3f6637286b90e19 0x3f6e217838d0795 0x3f762fc86790e25 0x313a6d1c2331b45) (w 0x13d46254fdf8eaa 0xbec1c983c89fc3 0x1e127f1c9f50f06 0x1e44513838d071e))) (q (q (w 0x11ba3c2c3ed1fc6 0x2bee3418afb09aa 0x3f220bbc17702f5 0xed421f417b8262) (w 0x3f8e2d286fc9f93 0x3f962fc85d51721 0x18aa7f3c11106c5 0xb7c3398671091a)) (q (w 0x14942fc448d85b6 0x9346d04fe98472 0x2bee2aa8afa9b43 0x187a7f5c5130d09) (w 0x129c6194fed8bfe 0x3abc25686409fdf 0x1e4441582bf0c8e 0x12b61f683190862)))) (q (q (q (w 0xf22291c51d0a45 0x3e46aa4eaf857e 0x138a07cc3cd0792 0x1fec3284d558116) (w 0x1fee5af86428ca3 0x14ca7f8c0971435 0x129c5ae4ff38f86 0x15ee125857a96bb)) (q (w 0x77a6f8c2bf1be1 0x22c17e4ff580ea 0x16944d04ff7862e 0x103c6bf4ff993b2) (w 0xb3c67d4ffb8816 0x3ff6238862099f7 0x3ffe0f38a130601 0x1002800c30b0ed1))) (q (q (w 0xff444444018f1a 0xbcc1758e9a8f1b 0x210427e884aa007 0x5b45db4e619cc2) (w 0x40163198620976f 0x17c42d284ff1305 0xcb418450078bda 0x3b84450432d8592)) (q (w 0x2ce4697885c9dc3 0x2ce41d288609a5f 0x3ff613f8ffc874b 0x3d42804c09703cd) (w 0x3cea7a8c27d001e 0x6a2805c60f0c1a 0x1c3a806c013001e 0x403e2ec846f0ca6)))))) (q (q (q (q (q (w 0x4046208840d1eb9 0xeb41d483f904d1 0xfe618c8a0f0862 0x404e19f834510f9) (w 0x2eda80acd731af5 0x2bcc4de4bb78b4e 0x40663398956a02f 0x1f543cd8aff0862)) (q (w 0x22c597501b8fb6 0xe8c41b4b2f862e 0x10c42178317109e 0x33660338cd88747) (w 0x20ea613c319184d 0x3a5a80ec94d0116 0x4086613901f8fae 0x408e74b87d71805))) (q (q (w 0x3a5a812c3191c5d 0x2fb26aec4fd1aba 0x16944215027894e 0x3acc45e502990a2) (w 0x27d41cb82fe9d67 0x1740d4502b8f22 0x224c0b6899ca05b 0x3a5c5288a0ea05f)) (q (w 0x21f47a883e2a063 0x2684365891ca067 0x2764365892ca06b 0x40e63658990a06f) (w 0x17ba81dc6cb112d 0x1d546e1503d8b3e 0x24b427f8d8aa07f 0x5d44444d8b906e)))) (q (q (q (w 0x40ec44050419306 0x1154227861aa077 0x41162d28a6ca087 0x3de600480131ef1) (w 0x411e44b83fd13b1 0x272a824c17f1225 0xe447c9504b967e 0x40ac5764f93871e)) (q (w 0x413e7c98433209b 0x1154005844f1bd9 0x4d639d8134a0a3 0xc0239dc5a519cd) (w 0x3f6a829c25904ae 0x1d343a58a670f22 0x111c224896a9fb7 0x1c7c3a28184a0ab))) (q (q (w 0x89c41740fb81f6 0x317445b4185843e 0x1dc238fc6251d8a 0x9fc17d85fb0ff6) (w 0x262c323898c8e8b 0x30863ff8c208ff7 0x3c00480130ff9 0xef431986e2a0af)) (q (w 0x2fe60c48bf8877b 0x3c00480130ff1 0x416e10f8888a0b3 0x417633f82f31635) (w 0x417e4e685a51335 0x418621282f103ad 0x1b8a831c4d105e9 0x1a6437150658d76))))) (q (q (q (q (w 0x41a61038884a0cf 0x221258cc2bf1631 0x194c625506b8b4e 0x41be2d38bd6a0db) (w 0x3c5e15f8f171865 0x163a838c2f30cfd 0x1be2255c17d0956 0x64c465507394d6)) (q (w 0x41de1718f50a0eb 0x1f3283cc3411c6d 0x41bc103903fa07e 0x320283ec09720f7) (w 0x210283fc4a702da 0x3c7a7d4c8ab1f52 0x105c78f5081867a 0x1b2c78350838836))) (q (q (w 0x42161d983b71b82 0x20ba841c6332105 0x3c1a843c2070422 0x3a1a844c41b082e) (w 0x22da845c277082e 0x9242204f419e82 0x24d450f898aa11b 0x250415f89c6a11f)) (q (w 0x22d438f88bca123 0x3c0c04587f68e3f 0x316a849c985108a 0x371c418503fa07e) (w 0x25c4514dc7a10e 0x38244a05095926a 0x263418d88409c13 0x42661038be2a12f)))) (q (q (q (w 0x2512842c3bb2109 0x4276489909b8d96 0x427e6e887db0bd9 0xaca850c2491b49) (w 0x80c44642b384fe 0x429640f8b6ca147 0x255a853c4051f45 0x2182854c873044a)) (q (w 0x2152855c213041a 0x2742856c213044a 0x42c649390af8d96 0x4c007800911ad) (w 0x20b419d8f4aa167 0x214a85ac211041a 0x21ea85bc20d040e 0x42de85b88550432))) (q (q (w 0x251282cc9b920b1 0x42ca85cc9a102fe 0xcec7c450b39332 0x42f67a88f58a177) (w 0x20ba85fc8471ef1 0x43067b588530446 0x430e7a5821920ad 0x264a862c41b2175)) (q (w 0x3baa863c8890b72 0x43262f885ed0b4a 0x432e4e985b91125 0x433619d834720b1) (w 0x433e1a082431d19 0x22644c980971b85 0x8441118854a1a3 0x20c4106882ca1a7)))))))) (q (q (q (q (q (q (q (w 0x33444e550d3a1a6 0x22c42150d593a2 0x1fec4c950d79306 0x219c10c8888a1b3) (w 0x21a42d28878a1b7 0x224a86ed0290446 0x223a86fc8730432 0x430e8618f4b0432)) (q (w 0x43864c987fb0dfd 0x7943e3c7c71d4d 0x492872c16921c7 0x15760ea81db0aba) (w 0x16945dacbb513d5 0xcec19e8e60a1cf 0x382e705887ca1d3 0x43ae121833b0875))) (q (q (w 0x42ca876c6671df9 0x331a877c419082a 0x21f456550f18486 0x419e3089066a1e7) (w 0x210a87accd7186d 0x43247759007a00e 0x127c30f50f78be2 0x43ae20c90eaa1f3)) (q (w 0x2ed287dc6190ac9 0x268a5dac5a5041a 0x1a0a87ec94702fe 0xd1c5c08a730996) (w 0x90c62c50ff8a2e 0x27ee03f89fa98b3 0x3002880c6311635 0x106466f510382d2)))) (q (q (q (w 0x11f47068d46a20b 0x13fc42651078cce 0x25c7105109931e 0x251c15f89cca217) (w 0x443e265859aa21b 0x43fa888c129197d 0x129c4e450ff8cc2 0x4456305861aa227)) (q (w 0x3bc62dc8ef10bd9 0x445e3e884ff1aa1 0x3c8288cc6611065 0x3c86007827d0012) (w 0x260a88dc4a72215 0x78c04b909502fe 0x33542c2511d83ce 0x447e2b284950c2e))) (q (q (w 0x1612484c9091d0d 0x10f2890c565092a 0x114450351238542 0x11f43338a0796ea) (w 0x9c41a19100a24b 0x2eb62658baca24f 0x11f43318a731d3a 0x1aac1f28d589d3b)) (q (w 0x2a6c37c8b6d2253 0x17b43ea87d315fe 0x308e61185e2a257 0x421c4238fc71ef1) (w 0x441421d48478422 0x5b449b4f79847e 0x14145b950879106 0x44be18d8d5ea25b))))) (q (q (q (q (w 0x2f8e5f189eb1115 0x415a517ca2f05f9 0x8fc21d488f911e 0x191c7485057880e) (w 0x44c65b6899c9d23 0x2ffa6fec0991bf9 0x2d744444bff8132 0x3e02899c88b1122)) (q (w 0x1bac29d819f15e6 0x44de34f861ea26b 0x41c619e90710881 0x13289cc53b1969) (w 0x127607080e7093a 0x2642570c41915c1 0x213289dc84f0116 0x1bac7134f699ed2))) (q (q (w 0x2dae17b8b6a9c4f 0x3e0a7a4c13d1e91 0xd048664f838c16 0x32a63768ca8a19b) (w 0x3ef26c4c6651b11 0x19ac6ec4fbd8456 0x39563778e549bb3 0x42aa7a1c2731e85)) (q (w 0x173c61f50b5a16a 0x1fae30187ea987f 0x3d32356c25d0d59 0x18142614f4d86c2) (w 0x3e5e1078f968987 0x194283fc20320fd 0x2cdc6a546518c0a 0x3efe3318fbe9a97)))) (q (q (q (w 0xd5a133c2670919 0x8cc522435784b6 0x29161168baa891b 0x2e726cbc66b1b2d) (w 0x1bac7c04b9d8476 0x30fe35e8c3e9f03 0x2bea356c6070d59 0x81c5db4afb9dde)) (q (w 0x306610f8c18976f 0x138a69cc6611a71 0x1194295513d89fe 0x34441718b9e8a57) (w 0x344668c8cb4973f 0x42f2174c2e91ea1 0x5d46c250bd90fa 0x24d4045913c9b0b))) (q (q (w 0xb8c168513f9072 0x450e0ba8890a283 0x22b28a2c6471351 0x1bb437588a31b7e) (w 0x452622986a0a28f 0xafc848831b1091 0x45367de88daa297 0x22628a7c4052175)) (q (w 0x824417515182ea 0x455620c8f06a2a7 0x22625f3cbe710a9 0x224a8abc8bd0402) (w 0x3d728acc8b70402 0x8048a9515b882a 0x3da450f515397ce 0x399e3008e66a2bb)))))) (q (q (q (q (q (w 0x2d1a8afc5010fed 0x428c457516182ea 0x32326e3cdc7108a 0x10645494c8d866a) (w 0x428e8ac88729527 0x26aa8acd15710f1 0x804446516393b6 0x459e104884ea2cb)) (q (w 0x30128b4c5052051 0x1e0c52f83cb18e2 0x31c603f8a1a980b 0x31360fb8c4d035d) (w 0xf2a8afc31b22bd 0x15928b5c3f302d6 0x424c4d4516d8c2e 0x39bc5c550939272))) (q (q (w 0x6e40db87eca2df 0x1d5439c8c4f0196 0xc6c2808b731012 0x225c45d8e1d109e) (w 0x7fc123823b049a 0x15c443b41b79322 0x3b1c56c8e1ca2e3 0x29da56cc66100fe)) (q (w 0x13ec23a4a7788fa 0xd1c57d47af8f5e 0x19847638ad90bf2 0x3b1e4758c3695b3) (w 0x128c2538a771f51 0x16c43c48fa50e56 0xafc1f991471ede 0x21ec45e88b5115a)))) (q (q (q (w 0x41424a779146 0x96c3ab8a250eca 0x18043028eb08003 0xb6c1b582910002) (w 0x287c58c83cd0602 0x1f643bd4001857e 0x13141ba835b0c9a 0x386c37f86fd056e)) (q (w 0x16c41e681c1037e 0x224443883f322d6 0x1dcc000425b939a 0x1d343a88a6716be) (w 0x854418429182fe 0xdae8a98be710f6 0x3a9a1bac3310885 0x169c262ce9714c2))) (q (q (w 0x26423b2c1750c9b 0x225c42789a120fe 0x3a9a3bdc9cb1176 0xa447f847d982ea) (w 0x31647ae4be7812e 0x3e8e20d8fa29f53 0x17e422086790e1d 0x178a33cc5d7083a)) (q (w 0xb9c24e45e38422 0x42b445251478612 0x88c41d5153a156 0xbec8128300a2e7) (w 0x393c1138e70a04b 0x24bc112885e9c9f 0x45de5278ee2a2eb 0x3f8a8bcc0a517ed))))) (q (q (q (q (w 0x1fe28bdc5a519ba 0x13f4734517d9f7a 0x14362868de8a2ff 0x41d22d9c23d0b65) (w 0x22941038885031e 0x19143884de99ca6 0x17c6c382548e23 0x1ba40fe81f70132)) (q (w 0x394e0c58dce9b0f 0x41d60ce819310f5 0x46060cc818b0ff9 0x1f6c36b879b141d) (w 0x460e18c85f1142e 0x21828c2c729141d 0x8f40b35173a2e6 0x41a445251878236))) (q (q (w 0x46262d38e96a0d3 0x1b5e21986d70ce9 0x7528c5c5370d49 0x41ac4a7518d847a) (w 0x87c109887aa0d7 0x84c4555069a0d2 0x17342cc518f929a 0x464e10987dca323)) (q (w 0x46568348de9031e 0x7728c9d1931195 0x1e6c7c7519786f6 0x6640ce8804a333) (w 0x46761f68ce6a337 0x894416519f8b4a 0x3a9c45551a1844e 0x87c8c051a3916a)))) (q (q (q (w 0x46526f4cde9033a 0x1ff28cad0690326 0x1b9c8c851a5843e 0x221410e883aa323) (w 0x8bc0fd4185830a 0x19e61238678a34f 0x2e32657c6e7195d 0x150e0038df30a86)) (q (w 0x2b92688c0071a21 0x2dc2864df38d3a 0x1af48c5450d8cd6 0x46a603084f0a317) (w 0x2a4671a8a91001d 0x22228d5c4b30b29 0x183433e51ad87e6 0x197c34151af8c16))) (q (q (w 0x12cc0d2859aa363 0x351e88a8d46a367 0x2f0a5a8c53d16a1 0x9fc30f5115a356) (w 0x3cae2288f2aa357 0x322a38dc2b50e35 0xafc32151b58252 0x540a28ac0a36f)) (q (w 0x25f423751b98016 0x46ee2b7856d1382 0x2e028dec33d1ea1 0x35a28dfca730992) (w 0x249441b89130a02 0x4706493892d1236 0x1ea8e1c08b22bd 0xfc1ab407b80b2))))))) (q (q (q (q (q (q (w 0x47160d08dce807f 0x32728e3c21b1059 0x4f48bc51c98286 0x11a429c8bc2a397) (w 0x88441745398dd6 0x471c42951cd842e 0x212c1108872a38f 0x474609d8b48a39f)) (q (w 0x1fb28e9d0410799 0xff45b651d58652 0x47661108016a3af 0x9ec13a83bf15f1) (w 0x20dc4068926877f 0x475c4a351db9236 0x4776441893f1282 0x18b47bf82a11d9d))) (q (q (w 0x18f27bfcf651d9f 0x156c35351df9622 0x6743fc455b8aa2 0xca441c51e18332) (w 0x47960cf87dea3c7 0x32aa8f3cc8f16e5 0x11ba8f4c3290742 0x375a8f5c9b912ea)) (q (w 0x47b622a8453002a 0x2dda8f7c3ed0fd9 0x41409251f18932 0x47d60ce8ba6a3e7) (w 0x10fa8fbc56103ed 0x47348e351f99cea 0x47ee3658924a38f 0x47f63b483192161)))) (q (q (q (w 0x40da8ffc30f0612 0x2452900d03b07e6 0x2d1c4935203874a 0x481649689251102) (w 0x27344c98ea71345 0x45468a889a2a40f 0x266a25bc4c9096d 0xafc7bd5131a262)) (q (w 0x162c8985209894e 0x482e54d8ad5240e 0x181c3df82970eb5 0x14cc692836f05ae) (w 0x181e21786fd0a8e 0x1d2c4cd8ff11315 0x10c46b88791057e 0x3f2e3cd8fca8eb7))) (q (q (w 0x25544a68e4112b9 0x48364ab8885129e 0x22d443d8e41116d 0x208a907c8ad1156) (w 0x26cc4cd889106ae 0xa0415b82bd20aa 0x28bc8478a1f0506 0x1d345338f5505fe)) (q (w 0xade7ab87510ee6 0xf2c12c80fd0c0d 0x299c57483cd2416 0x1d343a587911536) (w 0x483c7aa8f57057b 0x482c2c5878a86af 0x2ba4594478b95aa 0x1d2c3c8874d1536))))) (q (q (q (q (w 0xafc12d899a9653 0x262a12dcf550ed2 0x814417505589ca 0x39044345211841e) (w 0x804851887110ce 0x1b2c4e04e41a41e 0x26247af89b4a427 0x1b2c4e552159332)) (q (w 0x248c097886ea42f 0x470459c842ea433 0x5fc2c551c187da 0x297c55284e6a437) (w 0x324c5134aa5959e 0xfb438a8791103e 0x487636588369927 0x46c290bd2171249))) (q (q (w 0x1e128d8cae1068e 0x7fc2f7521f857e 0x257411385eea443 0xafc7bb52239362) (w 0x3b0c7a790b31eef 0x22ba912c343061e 0x3dd6869886b1eea 0x3f1c76188471eb9)) (q (w 0x260a423c3431eea 0x2612761c9851fa2 0x84c56150d3a31e 0x84c4aa518f958e) (w 0x84c4a752279352 0x3b168c78ec4a453 0x21f4267855b150d 0x2478f800f1996)))) (q (q (q (w 0x2c6c15891b10026 0x90c7778b930cbe 0x1c541a38c5919c2 0x89c420455b8dca) (w 0x475232fc985129a 0x26a442283ed1e06 0x2892543c9511356 0xc7c1b4839101ea)) (q (w 0x10bc4f583cb052e 0x1e6c3aa872d1a4a 0x5fc1f690e11052 0x261c4c68983129a) (w 0x29ac5b64ccb9156 0x395c45783ed1866 0x25444d589951352 0x191c1f68a4099c3))) (q (q (w 0x463e91488ac9483 0x1fda8d8d2271169 0x39843b4807f212e 0x6247de8aad1df2) (w 0x26144c5898d11a6 0x1da403f915e8fef 0x3ef45568ef9108a 0x26ac4d488db0312)) (q (w 0x13f48be8e60a2bf 0x475620a8fc8a2fb 0x190403f8bb30ed1 0x2d4c4228a1b1fe2) (w 0x1f343e48c810eaa 0x22bc3238c3302fe 0x26ac4ca89a91cae 0x4f411188729767)))))) (q (q (q (q (q (w 0x6247de81f71096 0x2db2913c1ff0ff2 0x207c3398c8f991e 0x1da2914c6470ffe) (w 0x2d745b68f03191a 0x297c5a9881f2452 0x22bc3238c330f92 0x26ac4ca89a91cae)) (q (w 0x48ae8428442991b 0x212c7e38c59219a 0x22dc106821110e6 0x321484d522d83fe) (w 0x2a6c70f522f927a 0x1e443c9923194be 0xebc8208b3d1a42 0xfb44c888671aea))) (q (q (w 0x25342b785710ada 0x262c4c989891306 0x3a9a59ec59f130a 0x2b3c52f84e3147e) (w 0x297c7535041894e 0x40ec919c79102ea 0x2b0c81b92359a4a 0x46bc57d8d75061e)) (q (w 0x167c2f9856f0ada 0x211291bc6e50e2a 0x39a455284fb0456 0x1ef43df800308e6) (w 0x60c0c085470a66 0x2a6c75385890dfa 0x1e443c98acf14be 0xfb457d830f1a4a)))) (q (q (q (w 0x23644a884bf099e 0x17744d889a512ce 0x167c25392370bc2 0x2cf42aa87150d0e) (w 0x15bc81a40038dca 0x485a001c003132a 0xe00189a90ade 0x313c3b483391075)) (q (w 0x349444288a51b7e 0x10c2239cf6f061e 0x11cc44c895d07d6 0x1f343cd87550e5a) (w 0x11ce1878f6f1d4e 0x313c3b483391085 0x3d541f68b290eb6 0xc3c45689a3129e))) (q (q (w 0x1da419c884889f7 0xfb4594875b189e 0x11cc45a89cd12aa 0x35d418784fb1ede) (w 0x17cc2b691af15f6 0x1e6c69244738b3e 0x30cc57d87cd061e 0x254472b88af099e)) (q (w 0x17744d889951352 0x1c542cf800308e6 0xe3728b3d0aaa 0x2ab40a081430ff9) (w 0x11ce0b4817503ee 0x3a9c3e6879b2381 0x13ee91a8b6908e6 0x13ec07380a523f9))))) (q (q (q (q (w 0x483426b9235061e 0x348227dc59f0bca 0xfb437f875b94b6 0x254c4378647075e) (w 0x17546ba91eb2376 0x17cc2aa859f09f6 0x17d42b685710ade 0x1efe3e28ea689f7)) (q (w 0x2ba41d79151085e 0x25744ec88791aea 0x15bc2cf84fb138a 0x358a27dc56d0ae2) (w 0x191c1d7888b0eb6 0x253c4d088691aea 0x1f164cc89a3133a 0x15c42b7859f09f6))) (q (q (w 0x386c3be44fb8ada 0x1d1c3c583cb0d96 0x1ac43c887930f06 0x2c4c69081750d66) (w 0x35d41f683af1122 0x266c4aa89cb10e2 0x15b427d89b5139a 0x1a1c2cf856f0ae2)) (q (w 0x348227dc6ed0dca 0x2db4414879b0ea6 0x26a44a889ab07da 0x2cf42cf84fb1362) (w 0x48d227dc0030dca 0x3e9403f82b523fe 0x48347b783ed06ae 0x486490a4357894e)))) (q (q (q (w 0xd5c358cd751166 0xebc7e043578b3e 0x21e445e8d7515d2 0xd5c4e2895d13b2) (w 0x167c3e2859f094e 0xaf47c3892486af 0x21c46ba8f551122 0x26d445a89cd12aa)) (q (w 0x15bc2b8856d06ae 0x1b9438a86870b3e 0xd5e67089b0857b 0x2cf400184fb057a) (w 0x2222001c6e50b3e 0x15b46ba8867042e 0x26144c4894d0ae2 0x40d43ec903a857b))) (q (q (w 0x40dc6498a5f075f 0x1ace10b889089f7 0x2b0c69784fb10e2 0x15c42b691af1aea) (w 0x1c542cf85f30ade 0x321456344fb8dca 0x13ec2ee89a7099e 0xc15e85550dca)) (q (w 0x207c5b690b089f7 0xc643f7477d94be 0x224c3b4807f0c8e 0x5a40ba847303f2) (w 0x11cc3be8ea688e7 0x11ce1f681ff094e 0x11cc43482171115 0x46ec365892288e7)))))))))) (q (q (q (q (q (q (q (w 0x11cc2eac5d51aea 0x15b42b885550b3e 0x85c44c44738ade 0x11cc4e288791aea) (w 0x35d2239c56d0ae2 0x1aca3c5d20d12a6 0x11cc4da88711aea 0x11ce2b8856d0f16)) (q (w 0x2d740b48fb90ed1 0x207c52f882b1d4e 0x2a1c1f6864716da 0x26544d489511356) (w 0x167c27d84731362 0xc15e81ff0dca 0x129c7b78fa488e7 0x22b4102888a89f7))) (q (q (w 0x229227dcae909f6 0x1ace44288610402 0x224227dc2bf09f5 0x1acc27d88b5040a) (w 0x35d41b583390ed2 0x15c42b691af15f6 0x1da227dc59f0be6 0x3e9419c87c5857e)) (q (w 0x133c1f6817f15f6 0x254472b88af1442 0x17744d889951352 0xaf42aa859f09f6) (w 0x1fbe105885289f7 0x23668ac8e41241e 0x35d4459820b10dd 0x15c42b6878b11b2)))) (q (q (q (w 0xc23984fb06ae 0xe37287150b3e 0x129c0ba83f31f49 0x11ce81d903506af) (w 0x3a9c0458dd10f99 0x11cc4d1915110a2 0x1da45469217057e 0x35d41878347066e)) (q (w 0x15bc2b691af15f6 0x1b9438a859f0be6 0x3f1c370858488e7 0xd0c7ae84fb9b5a) (w 0x118c2678bd915f6 0x17744d3822d15c2 0x1b9438a84730bc2 0x1df2239c0030aaa))) (q (q (w 0x40dc1d7878ba402 0x15b42ea8a8d242e 0xebe2aa859f0ade 0x1da41f283351f11) (w 0x48a45ae8b6d1e06 0x1f2452f8b53103e 0x457a459c647130a 0x5a40fb81410286)) (q (w 0x26ac11688b31d4e 0x26c44ca89851352 0x167c23983af0bc2 0x96a1d7c0030dca) (w 0x299c54d910d056e 0x3d543a68a2f0e8e 0x1da456c8a771eae 0x35d41878347066e))))) (q (q (q (q (w 0x15b42fa91af15f6 0x1c5434385f30ae2 0xebc00186ed0dca 0x3f7c3e6425b8cda) (w 0x156c619817f108a 0x26144d48e57115e 0x167c12d85e1132a 0x96e1d780030dca)) (q (w 0x3d543c58ea72069 0x4bc49642b7a41e 0x268c43c88bd1ebe 0x1ac45469217056e) (w 0x167c2b785710ada 0x26c45d9898488e7 0x1c542cf825b08e6 0x96e1d780030dca))) (q (q (w 0x2bec6ba834706d5 0x17cc2b8856d235e 0x211c57d436b8e2a 0x17742ad8ae1099e) (w 0x1b9438a836b0bc2 0x22421b5c1ff0aaa 0x2a348ac82b71c82 0x15bc2b8856d0baa)) (q (w 0x261215bc5550b3e 0xdac15b89b1191a 0xc1d7825b03fe 0x2a32001c6e50b3e) (w 0x317c11288670aee 0x1b944c98983129a 0x3214561425b861e 0x17b43ed879b1a4a)))) (q (q (q (w 0x1774267846b0b3e 0x253a15bc5550bd2 0x1dc41f68ad51d4e 0x21221d7ca1f1be2) (w 0x255440782271cba 0x61c7278769075e 0x7dc03f81690312 0xebe0ff813d03f6)) (q (w 0x21c2239cdef129d 0x16122eac955044a 0xadc1d785f3990a 0x11ac23185e10b3e) (w 0x15542f485dd099e 0x1ac62bb8878856f 0x19441d683ab13b2 0x10cc90383c70c82))) (q (q (w 0xf9c3cd8a5f1056 0x2ea43ed87d107d2 0xeb647889cd0bda 0x397409e8b1714d9) (w 0x89442888791f7a 0x129c1d681ff044e 0xadc4e689a312ba 0x19b457d830f04b6)) (q (w 0x12fc2f087150b3e 0x15542f485dd099e 0x1fda12dc6e50006 0x3d2472e81f7030e) (w 0x197c1128fbd10ce 0x209c52785ed03fe 0x264c4a683ed21c2 0x13f466842b78bd2)))))) (q (q (q (q (q (w 0x2302328cc5f12ae 0x23944db85470c92 0x2db47f186ff052e 0x151e1f6836f1a42) (w 0x255c5b6864711bd 0x129c2c486510a8e 0x297c3ed879b1d4e 0x1f4c54d87d11056)) (q (w 0xfb489845478bda 0x467c5614651929e 0x39a32fc5470da2 0x1da442480a50456) (w 0x317c18c8329061e 0x194432f8955138e 0x197e2f687d31536 0x393c4ab8e5d16d1))) (q (q (w 0x1fc0c38bcb244e 0x4f41d781fb03ee 0x41043e843af83fe 0xebc85484fd0bd6) (w 0x209a1d7c1ff094e 0x194427e87479972 0x2c5c4074651933a 0x21c47de8e5d027a)) (q (w 0x255411382251092 0x197c0ff8651075e 0x197e1948c50875f 0x8ac43c8851125a) (w 0x1e6c82081ff0452 0x13f42f587db0fa2 0x27344d189d312ba 0x167c12d82b7075e)))) (q (q (q (w 0x135c26785e10d0e 0xc2aa85e90bba 0x434c62f425b8dca 0x17a44c98983129a) (w 0x25547f788a4856f 0x1e6c52f8d25129e 0xebe2f687db0fa2 0xebc8a985771d89)) (q (w 0x1b9418782b70bd2 0x129c10983ac875f 0x27344d1895d117a 0x2bec18782b7075e) (w 0x1c542cf866d17b2 0x177426784bf08d6 0x1b9400185550bd2 0x434c66542b784b6))) (q (q (w 0x467c45243ad9326 0x297c25385471866 0x181a1d7c5ed0fa2 0x486c1f683cd01ee) (w 0x23844aa817f13d6 0x297c54d83af116a 0x1f4c3cd87550e5a 0xebe2f687db0fa2)) (q (w 0x22dc27e874716d9 0x34c2303c3ed0426 0x255c452874789fa 0xebc8d884a70c0e) (w 0x1d1a1d7c5e90ca2 0x268c4e988bd094e 0xeb41d78607939a 0x1a1c2cf825b056e))))) (q (q (q (q (w 0x96e00185e90dca 0x13fc15bc08b1ef5 0x3c25382bf002e 0x42cc7a780090026) (w 0xcdc3b484fb1ea6 0x2bec57082ad061e 0x118c38a855b17b2 0x15542ee84cf08d6)) (q (w 0x1b942f485e1045a 0x3d4c1da8990875b 0x334433890e90da6 0x10fc22082a9061e) (w 0x2a6c87086f907ca 0x17b43ea87d315fe 0x262c4c689930ff6 0x1b4e1da8dac875f))) (q (q (w 0x316436990cf1ea5 0x15dc43382231082 0x8b42cf83af151a 0x27c0a0917c8e8f) (w 0x5a473081f703f2 0x1e2e52f8ea72082 0x1fde1f28cb119a1 0x1e2c4ce913109fa)) (q (w 0x47ec86a4827845a 0x13947fe82fe908f 0x22ce54987690116 0x1b8c1f286ab22f5) (w 0x106485d48c1887e 0x230476888b31092 0x1c546ae8625108e 0x2b3c3ed8777045a)))) (q (q (q (w 0x271c27e85ed0fa2 0x42147688584908f 0xc3c22184410832 0x2a6c413899b108e) (w 0x17a42f687d10fa6 0x368c82c4827845a 0x211e62c8fc7219a 0x161436990cf20b1)) (q (w 0x13f47308c59108e 0x479c89848478bd2 0x8b43c5899d1167 0x31648678f4e9183) (w 0x21c4111884911b3 0x230490b85770da6 0x1f5457f87d1104e 0x211c2f587d31536))) (q (q (w 0x27343c589a2904f 0x211c2f587d1104e 0x167c11683ad0e8e 0x17a42ee84630bc2) (w 0x96c2aa86e50006 0x48947e385f2875b 0xcf419b87691c3a 0x1c541b5855b15f6)) (q (w 0x133c23584630bc2 0x1b9400185e90bba 0xdae1d6825b0aaa 0x3b0c2adc12f1235) (w 0x90c11f8e6110ce 0x17a42f0859f075e 0xd0407545f39326 0x31647e38f53008a))))))) (w 0x844106884110ce 0x178445585f303fe 0x17a42ee84d7099e 0x5f38aaa)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4036862325767564787850139144829966806031745038),(1,621519350119245265282829910075),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,50180385215554181418736295569766285346),(20,515043509127709532471063355532),(25,130857051480199),(30,381132867843024945416319464148066944294922),(31,136123914096138966376498872388426949271558),(36,7822338328240803946633),(61,774704908217745549),(77,8781492448984833335435),(80,8781442908838572466311),(81,114363102011527),(95,927837191354318991),(96,132505044336841),(124,52174511276858908223245567086349860904),(125,1683603422718953213516427619811334),(142,8117409665079062012051),(154,14462490561363849658374),(155,716156463526002742),(177,8264974608270527529104),(187,117570471193471488694116358),(189,117570471175457090184601610),(194,864776900026572833),(211,7490215850328657715346),(213,981886983952629915),(214,8412728724089973891266),(219,41210631921582846482651093782527565871),(249,7121159369465101688971),(290,123708816728209),(301,621519350119245265282830696507),(303,873790146729820294),(304,873792345753075846),(305,873796743799586950),(306,124804368777350),(307,13578425000094364835885),(308,14905419600110310195234),(309,873791246241448070),(310,873793445264703622),(311,873797843311214726),(318,107214464712872),(322,1324087979945549830),(326,95668787273862),(328,5821333838919109726230351664373774),(330,1621361843598065703),(345,8560118009301033877543),(347,24181431311148993462222865),(348,2170465435547780508135207559380998),(350,66800752466070517507014689),(354,10994520702001000833034),(355,2150183021712667094620374800023562),(360,95669055742090),(361,102266125508746),(372,1067478468093370536),(406,8781492448434943303822),(420,4868293345967603203088656224075916),(422,1080969475564880016),(423,130305081319584),(426,11585118260682304167978),(427,309517351981630540618521722909),(429,11289920813158069854226),(431,9003105606938620502163),(433,102266662445202),(434,133052988022930),(435,133053390676114),(437,621519350857128545627969962043),(439,114859759342597481028821024),(442,869295894897696928),(451,1121523863249158325),(465,96723215802784978410266656),(466,1116998270905163831),(470,621519350119245265282830426171),(471,5111761493605878803361786155876384),(478,136905573605529),(479,136904567160984),(480,136352328261805),(489,42041784876348427154792627861454028955),(490,75868876682280212182196390),(492,8781492448434473623694),(508,67132504457827065467285634022837059613),(512,2515266397298923014271456770277404),(527,9335178535359059763357),(538,2535600816705977672617048215519264),(557,14499591248083033849922),(569,8043645190835213647905),(570,179225227747334),(582,106113543643278),(587,62871485144761566481203340),(589,1117024664621293736),(590,435805674616520401644369838214),(594,2028466290842674116885172300431366),(597,12765628834200420605963),(598,20771479611373918284407259527203119136),(603,121510666289355),(604,986391134476787871),(605,71939129979843309844152458),(606,119860593516682),(609,307042076882487431396084695084),(610,279806791223253364956077490202),(637,576947765975205940630119506077),(646,7637740263871517638790),(647,133605831172277),(648,8412670175645416308881),(655,8892357587952331268290),(657,8892357580805304238225),(660,1080987069898670224),(661,1008923428546789520),(665,1522279351851835410),(668,1094495670428672206),(673,1089990970483851399),(675,2676350781453091663298646080813295471614713888),(681,76171551124784806201032882),(685,927784406272385047),(686,465519862336850895076083253388),(701,8412728728487013326993),(702,1121521665232617625),(703,76473745596118426715701408),(712,133055739748507),(729,56825306493165181198278795),(731,720663362091032723),(738,9335079443522806939842),(739,8412710713539151020189),(746,864774698453180449),(748,9335079443521531822237),(752,1135030266232520860),(753,1585329197751197713),(761,41875550192765117819606588498920456251),(766,23757471843),(767,1982691),(771,5111761497231364827990927426052155),(788,13577348635934797078569),(789,1621361843598065704),(791,16913408201),(795,1117024664621220008),(806,279806791223248854756226211866),(807,106390084321065885076029457),(808,4868318104766580791967571530866747),(811,72846562326912168325677229),(813,138554573168812),(814,131957301805228),(815,96718234826095206831693841),(828,1139548159779283101),(841,4612203982417885093917),(854,4612231018310374096936),(856,138555176222744),(857,7084261378817700397089),(859,15053083660431359901748),(865,1117027414004367540),(866,138554908754100),(867,1135043461982617780),(871,213863065600054),(873,1121502422235340957),(875,911220587444230069240163860512),(898,136355885326525),(901,139104932995265),(904,9335178535359059820653),(908,14351864145614343323654),(909,1860080661596823626),(910,14499438098204019736582),(911,111230473612984614793109534),(912,14315123789751604543522),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(916,3023169),(917,3514655),(918,3547451),(919,309519165923766794971811274812),(920,3219725),(921,3318029),(922,3481873),(923,3514641),(924,3547409),(925,37783396411922195417628704),(926,2351385),(927,3449113),(928,3514649),(929,3547417),(930,68612701957576669935296554),(932,3547421),(933,3383583),(937,123151745294393),(938,3547423),(939,14499591230488700059682),(940,616566981956874076480680198176),(941,14056981969858187427872),(942,215512333041718),(943,224308426063926),(944,15973703867),(945,3186983),(946,279806791223248854758038175773),(947,3350823),(948,1425454),(949,163425616307353245215308726278),(950,3350827),(951,1445681871819456526),(953,3481903),(955,3547439),(956,3186995),(957,614084153543487826521018531953),(958,104883465517562278070419516),(959,3383607),(961,3383611),(962,37781330205429361757511722),(965,562186351171836456343091483969338091462735),(966,7600761188634916823101),(967,80273610948675),(973,3547457),(974,3187043),(975,2028448957264014187361744988487686),(976,3187015),(977,1126003273486254123),(978,14942313105852063088706),(979,123315045737123898500644930),(980,3219811),(982,3318087),(983,15052907999152285294598),(984,1013416029702013078),(985,309519165923762285324668370958),(987,3481935),(988,3514703),(990,34458075586179676921987090),(991,11843291631065303212058),(992,3318099),(994,95664692748331),(995,10588913034053053702170),(997,3514715),(999,80273610948709),(1003,3023201),(1004,104576031414278396255363101),(1006,711649014735487006),(1007,1089951383434608754),(1013,36271648728982117673140258),(1014,37783101309053563100954672),(1015,5756068733877083168796),(1016,2974043),(1019,32070870893366845624861490409038651424),(1020,1080944184179867760),(1021,1080977168656080974),(1022,702641815480746012),(1025,1116999922856960055),(1026,1116972981198831736),(1029,2434178864865653355518960026845218),(1030,13577312602188029632529),(1031,80273610948714),(1032,125903880405126),(1033,626473226892776364454813597875),(1034,9334921798841869369497),(1035,436892596644823057),(1037,8781663602815117344928),(1038,27808651518889292021841934),(1040,1878069771338743868),(1041,11585118278274758623261),(1045,3383659),(1049,16980533486),(1050,619043469044415206315850285190),(1068,684627416971264024),(1069,1562782060006162458),(1086,1026919683100868776),(1087,9335178534809304006837),(1095,810742502202245148),(1102,11806208973589243494429),(1103,2974031),(1113,4237642523246187935044293619628315851512037456),(1119,76471679376098848704438396),(1122,7121294494496553648182),(1124,837749804301860922),(1125,864771402066083904),(1126,95669055742107),(1127,9224214307853307166858),(1129,927821796849270862),(1131,981864992377716826),(1132,9187347842402022989930),(1133,1008886590141939808),(1134,1126015917870137491),(1135,109411771653769707727052827),(1137,34156139261156903793066016),(1139,1562766664964194318),(1141,1126033512673812693),(1143,24181431311140196295327758),(1145,1135006073687965820),(1147,1094495119531794579),(1148,1139536065151606978),(1150,4888650044064862661540323073261762),(1153,1130540411842740422),(1154,125359158288584),(1155,626473226929692380496578347213),(1156,9335178535360401998001),(1157,1071970524325077127),(1159,774704907479539853),(1160,9298280542513306992820),(1205,23879015370781403396653070),(1261,8264925050529462878257),(1262,864786795631353905),(1263,12322934001327489499206),(1264,1026937277300441282),(1265,2629919),(1266,1445673074652561430),(1267,12802603372845937917984),(1268,1292568831210160160),(1269,10551947470165694996502),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,1117015867118985368),(1273,125358017364121),(1274,3383599),(1275,1585320400517603359),(1276,2892063),(1277,1589849285690908694),(1278,8855148803293056737310),(1279,4169450602747650113553),(1280,74962256325244460224544966),(1281,133605428519114),(1282,125358554357963),(1283,8781677116362912743566),(1284,76472970792326687528386754),(1285,68916594069877852527411339),(1286,1126033512673271955),(1287,11806425149669892284448),(1288,8855419025868775497821),(1289,2482463),(1290,87971601735822),(1291,4169432588351288246304),(1292,1585329197751148561),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,11142315338119512449038),(1296,1008911880251637793),(1297,8965991420966902775942),(1298,282280554095039643588122443794),(1299,11806479192865622130736),(1300,14020088512500382261301),(1301,1130536013192077488),(1302,596759038434490537482842063042),(1304,10551974489564368805902),(1305,869296994677686418),(1306,2629947),(1307,1013416029701980302),(1308,9335178538109382574258),(1309,16980492507),(1310,19647258394216945615552526),(1311,87971600752655),(1312,106692315775975039995224123),(1313,87971601793177),(1314,986394431937814670),(1315,34156139261164601313984526),(1316,932341340871843994),(1317,716150961068228654),(1318,5866722219609307922478),(1319,3514721),(1320,2892097),(1321,1445708812874547232),(1322,1085473625417785504),(1323,2744623),(1324,1292586425543950368),(1325,3121473),(1326,309521584070549411513952895005),(1327,3383643),(1328,2892123),(1329,76472675527300427052908684),(1330,932333094467453073),(1331,3416379),(1332,2580767),(1333,3121499),(1334,1134987379708313724),(1335,6862904954082770862138),(1336,76169447916704787734986908),(1337,13960339658),(1338,9335079445721964413122),(1340,9335178522163108225184),(1341,1139531116141191322),(1342,1589806406616612896),(1343,9335178527110843547804),(1344,106113543651481),(1345,8264857495984155508782),(1346,878304192523108507),(1348,137453719216323),(1349,139105000005852),(1350,16644685902),(1351,80273610948662),(1352,589328374592813001318297878667),(1353,869290946961080477),(1354,1139516820342284448),(1355,2048175),(1356,9224358438433606328467),(1357,3416445),(1358,932333094467485835),(1359,9298244511517264969931),(1360,8781582520977380950175),(1361,14315123807345938333762),(1363,139105000005820),(1364,16644292638),(1365,139104395681967),(1366,788217906391629963),(1367,720663361889706131),(1368,842261101920067731),(1369,137455262802098),(1370,2892079),(1371,1589797059895279630),(1372,7084265876919165763648),(1373,842260551895662682),(1374,788217356300238987),(1375,842269348257251467),(1376,1597590),(1377,16644571200),(1378,136354475016247),(1379,16644833376),(1380,1085473625686343855),(1381,1139547611231699122),(1382,120407261962387),(1383,3383631),(1384,2892111),(1385,3579028681705249832974),(1386,3416411),(1387,1135044010932404336),(1389,9298028305192797995054),(1390,2744607),(1391,24181431293125797785845777),(1392,1085473624679514269),(1393,589322330480304826479157575814),(1394,2048241),(1395,9224362949183415115915),(1396,1134992872366907451),(1397,8929061886975671803965),(1398,19647110820264355939139598),(1399,1630397080600928354),(1400,66196252509633430609363084),(1401,137455262802130),(1402,21763284487978060213207046),(1403,14508844000472858901004302),(1404,16711983288),(1405,8892402621749313159344),(1406,72544330835976965502140558),(1407,3481969),(1408,1135030266030686301),(1409,114363101986951),(1410,94905289007684416478355482),(1411,136351858401432),(1412,11806208971939372072977),(1413,76171219038323593962684585),(1414,716158662750707862),(1415,87421711761561),(1416,2974017),(1418,3121515),(1419,720663362091008147),(1420,94904624852840169098043423),(1421,9298244511517264707756),(1422,1126002723596443802),(1423,869282149794267286),(1424,19647258443769736931311642),(1425,9150454358654194024600),(1426,2028404384168011861222355525255174),(1427,6899798441129872670736),(1429,11142315338119445266446),(1430,455615435328185125307208048783),(1431,23878683284360327426474001),(1432,8781587041617827709063),(1433,8265127720761850642528),(1434,8781487944834846146698),(1435,137453651910810),(1436,1116976274834137143),(1437,1445688469694529562),(1439,9150422825756194070571),(1440,837705268711596057),(1441,9224362949183414952095),(1442,8892357580805304344770),(1443,309519165923766777377276010522),(1444,932333094467453063),(1445,14020088509751603503133),(1446,8264857500385557954656),(1447,125358017028243),(1448,120960977428627),(1449,3481963),(1450,32644945066126123295170586),(1451,1139548160517701813),(1452,1071960626908471438),(1453,11585073225236054728730),(1454,109411771653779054783848495),(1455,3416427),(1456,1139548159443050557),(1457,136355549880497),(1458,9335178535359059861691),(1459,1657454966879428688),(1460,1080959577744744497),(1461,1080969473349263407),(1462,14020088508102268911676),(1463,1126002723126460459),(1464,133605361270938),(1465,13577366650333239574576),(1466,13893189774),(1467,8412728729038447247554),(1468,7084252354570109820987),(1469,14094229639),(1470,1026942224767189186),(1471,125359158337730),(1472,119860727767244),(1473,120407194755214),(1474,8855301946026721869968),(1475,1103507266723184834),(1476,134703866200201),(1477,125359426732226),(1478,115462613680263),(1479,1013430876397363357),(1480,1121521666641985730),(1481,106115020226720),(1482,8855306449626147848336),(1483,515043509754858294182025461899),(1484,720663361889640587),(1485,66498041301227763498385548),(1486,1013416029701955726),(1487,8818412964777934823578),(1488,123709823721632),(1489,1139548160517701693),(1490,139105000063189),(1491,1013397337668722827),(1492,3579082717203525926944),(1493,986376289995956366),(1494,71939831005660456091738310),(1495,14094508182),(1496,8154384215269987958920),(1498,37782510941167465126895638),(1499,436899193714614294),(1500,1126020317460406426),(1501,27808651491856696322809878),(1502,18136064199188913963876366),(1503,309504657042854804172140847118),(1504,1013430876196315281),(1505,9224362949183415107788),(1506,11806479192865420607517),(1507,9298244511517264969932),(1508,102258205646891),(1509,4169401060405050687502),(1510,13356005721448725102666),(1511,109413823348873),(1512,1121528814340014256),(1513,869298094524833945),(1514,1026944423790395545),(1515,104576031414278396255133725),(1516,76171219038349435975999696),(1517,32342381650910976496230442),(1518,157786428801056),(1519,3579028655864109285390),(1520,1292583126337929242),(1521,86446239585456102966550550),(1522,16309403835),(1523,2312459641490674747247342876098591),(1524,1139544862452711644),(1525,14094557334),(1526,12765709902292852490266),(1527,589322330480304826479761670288),(1528,1071971074416271499),(1529,190771777732640),(1530,3579082731498653351962),(1531,716156463458951310),(1532,5866771764703841624203),(1533,1589814654229102662),(1534,3579028681705518579744),(1535,914318695957930123),(1536,3579028655864109285398),(1537,13577312604388730871887),(1538,68626466488985379665682959290887020570),(1539,9335178535360200933549),(1540,1139516820946149533),(1541,16309428443),(1542,869297544769020057),(1543,309517654212968340240143351840),(1544,309517654397557380915957006361),(1545,1589839395724034140),(1546,87421510402081),(1547,1589788262728417302),(1548,563003284097794077),(1549,9335178535360402260172),(1550,4169450606599229636688),(1551,1139547611231748280),(1552,1855611147165237296),(1553,34155733216595806089519118),(1554,29319808793396580555415574),(1555,111225344855148633803726895),(1556,1562802403186180128),(1557,87421510336647),(1558,226505905635408),(1559,1139547611231781084),(1560,1116972981198831731),(1561,12765561280205473407007),(1562,1121502422705086617),(1563,76171551124784806201295058),(1564,29319845686895725909377038),(1565,3579082724901046706193),(1566,986403780672577675),(1567,9335147007962980720844),(1568,3579082717203525926941),(1569,123709354016928),(1570,9224241334399142174874),(1571,1049444828667314345),(1572,1418702609883824188),(1573,136905372827856),(1574,65893320078456071998587026),(1575,10551893412126692425745),(1576,11806208971389683367961),(1577,123617277192009961460531234),(1578,4612172457219889520669),(1579,8117288055794293702795),(1580,106114483200145),(1581,104576695564619044209549341),(1582,111225787599529900205940815),(1583,37782510941170765541015584),(1584,136905372590285),(1585,1126033504149856307),(1586,544757696257681158551681302668),(1587,1094495670428213395),(1588,15100919854),(1589,2048207),(1590,8781582533071002132619),(1591,12323893258702270578760),(1592,10552181674940316254239),(1593,1950076232918024206),(1594,130855172120615),(1595,626473226486808365650958237870),(1596,626473225859619067144833482926),(1597,24181431311140196295327761),(1598,981886983818403975),(1599,87971601760271),(1600,34155069322960886986653713),(1601,1558330689328922698),(1602,9298280541963283046608),(1603,37783101309053012942479389),(1604,1139540462862344379),(1605,14094090375),(1607,940892766431206530451080183857),(1608,1085498366040080493),(1610,1860037229746470938),(1611,19647258430245742634549270),(1612,9335178535359059812509),(1613,71938244396500787288752267),(1614,720663361621205127),(1615,123705729687694),(1616,72542670448848202592682128),(1617,1085473625619144864),(1618,13577366650333239771216),(1619,8377254202826782809875593961103402),(1620,1121529911972421813),(1621,34155991687204313848217632),(1622,12765709898993713274909),(1623,76473708765689470978318541),(1625,544757697290793403921059741836),(1626,14094033031),(1627,16617053865335653605904364094353457167),(1628,235851754471504),(1629,2744641),(1630,8265136760399987286172),(1631,10067009607),(1632,11806353092076122865689),(1633,14020088509751939129436),(1634,16175087817),(1635,1085473625686147217),(1636,716158662817660982),(1638,8892402627796627103889),(1639,454636185388951813626647013579161172262918),(1640,309519165923789313519569469472),(1641,720663361889706126),(1642,139104530219221),(1643,137455262777557),(1644,130305953980587),(1645,563003284097728541),(1646,209463475404832),(1647,68915893012521213693763723),(1649,4612208489316651335712),(1650,176478126571552),(1651,37783396411922745173442592),(1652,1950141653927059482),(1653,1139516821147566234),(1654,9224358428539813773469),(1655,3579078213603831447581),(1656,1135043461982617789),(1657,9335174031210213761218),(1658,9224462010780681977995),(1659,76473782525632620965290139),(1660,29319845686869884500394006),(1661,9224218816400803995787),(1662,72846193360509895997669536),(1663,103916332540050),(1664,75564800543957036943392939),(1665,8892357587952868016288),(1666,10588913033502559690766),(1667,869298093987979421),(1668,136904768422005),(1669,37782916796570231252451357),(1670,1071984269831028904),(1671,9335178535360469369037),(1672,133055537864839),(1673,3579028681705518268430),(1674,4169450606599229530144),(1675,125358218330254),(1676,133055538421906),(1677,136904500150466),(1678,1121502421899804825),(1679,1121502422705111193),(1680,11806479192865622130720),(1681,13892804755),(1682,11806479192865622065184),(1683,1139547609687875765),(1684,9224462011331243311274),(1685,130855172120675),(1686,176478126473248),(1687,136349642924089),(1689,87971601760283),(1690,73450582456301171074187318),(1691,711652314142883979),(1692,616566981956874076480680189984),(1693,10551785325185745502233),(1694,1126030213669077197),(1695,716158662750642318),(1696,932347937874485393),(1697,15571108047),(1698,309514329630138468605683433504),(1699,1117024664956977350),(1700,8302030241391251529782),(1701,75566276427611317466275994),(1702,95668787273871),(1703,11879637135),(1704,1860030631871332366),(1705,1288114707726852110),(1706,12322785372643845857297),(1707,1071970520297775179),(1708,911199133549191299056666550380),(1709,7711175889568714145814),(1710,34155991763780352463994912),(1711,4169432588349140631569),(1712,589325352868681384936845983882),(1713,14020088505352482938909),(1714,8781677113610308010119),(1715,87971601694855),(1716,309519165923712737481087778833),(1717,4464548965583463874585),(1718,11806479192865420779552),(1719,117269494144196338226946082),(1720,37781330205425513064038426),(1721,122407096840658888262115334),(1722,8412728729037172129949),(1723,16309428411),(1724,11806208973589042167833),(1725,122105197422654854925770786),(1726,9224358440635448385695),(1727,98967590600758),(1728,1139531114798727325),(1729,133604555538579),(1730,3579078222949680152605),(1731,5132004284896811607564590490239115),(1732,1085463728873529489),(1733,5111523776171343925250159546908719),(1734,8412728728487886078112),(1735,14094557207),(1736,8892402596458196713614),(1737,8781582535272575656075),(1738,1013397337870123150),(1739,936862535235526815),(1740,193528878342176),(1741,1589821252104241226),(1742,3579082731498653696032),(1743,842260551895662646),(1744,1013430876330533009),(1745,869291496448450713),(1746,869287647553724561),(1747,869298094323531929),(1748,1094478076094660755),(1749,8117414157133615882380),(1750,869295895300268189),(1751,869298643206905910),(1752,932325396946477110),(1753,1121529913046163637),(1754,869295894964723857),(1755,106114617524393),(1756,869298644482064438),(1757,619041957887140688030858600618),(1758,226505905635360),(1760,869296444452053046),(1761,10551947455322220896270),(1762,136904230830104),(1763,1008893188419747873),(1764,76472970792326687394119834),(1765,5829873757557927419934),(1766,134706416214162),(1767,75565021909394467746734234),(1769,19647258443765338347929626),(1770,873796744135131270),(1771,9224466535823135162514),(1772,8043712770123626700938),(1773,114363102257291),(1774,133605831172274),(1775,1130512370671730834),(1776,16616688737389691836617105506075492358),(1777,1094498968963334290),(1778,153824246902122092289668271055942659096593),(1779,9224358440635716550794),(1780,58035339139943329654644769),(1781,981872140075745370),(1782,1071980969417097350),(1784,32340979549718945017839630),(1785,133606837870803),(1786,73148092629886893682802834),(1787,102815075917971),(1788,5866749245605387747352),(1789,15168299174),(1790,986376289995858059),(1791,76472638611294281631244428),(1792,124258706899078),(1793,309519165923762277076787503121),(1794,626473226745148367570164220060),(1795,309519165923789295375412863002),(1796,8855274904080005603375),(1797,6789212565475876470904),(1798,1876175),(1799,96718234826095207838384153),(1800,29922832695026112912244742),(1801,130857454657702),(1802,986391685037899935),(1803,1139531115805270173),(1804,1121528814340161702),(1806,927828394320977935),(1807,7708172341677700124820318760296474),(1808,4169401053257889218574),(1809,8264843975289668640829),(1810,1121502422637977753),(1811,134156727894235),(1812,1585335794820972573),(1813,160949132097932079029763121166),(1814,12322934001327489499150),(1815,7600923336362504347663),(1816,8929021365024385925136),(1817,539804123671027389391685763119),(1818,71939498851661743459262606),(1819,837768498281513018),(1820,986391134678106271),(1821,788217906391621767),(1822,986376289995923603),(1823,96768768688270),(1825,71939498793112749145948328),(1826,6936818043812565958802),(1827,619041957887140688030858600621),(1828,810742502202261534),(1829,131957301805227),(1830,864790096045736000),(1832,7158151948349799022735),(1833,75565021909394467746734237),(1834,986399381686542483),(1835,8265123242997524987979),(1836,1126002723596443818),(1837,1071958978312134825),(1838,87421443252359),(1839,76473782552636076317843626),(1840,1080977169931051089),(1841,1135026963334570077),(1842,8264857502583775559738),(1843,4206303533759142887458),(1844,12322906976431257542726),(1845,12322906976431257542670),(1846,87971601817747),(1847,8301958174457740894356),(1848,788217355763310608),(1849,96217939001479),(1850,9187505475537685807239),(1851,136904365957305),(1852,136354475909272),(1853,9224218816399797379211),(1854,6936818046562083356826),(1855,1139547611231781052),(1856,1094495116310208651),(1857,648561780674912271),(1858,869297544769216672),(1859,9335178535360401997996),(1860,7195099482442733838508),(1861,9298172442926029996188),(1862,1121502421899878560),(1863,711637468185468958),(1864,37783101309056309732253713),(1865,8412728724089973784721),(1866,626473226450018471840713294012),(1867,12987016787981905813536),(1868,67707889381477186628796509),(1869,136905372827824),(1870,1085487370924056752),(1871,10604142622),(1872,16241639454),(1873,9335174027362191507637),(1874,8043492043707663343646),(1875,12765628834750780792858),(1876,990912328639144093),(1877,136355549880488),(1878,16108036281),(1879,11585037196439035723823),(1880,13355929156955920621615),(1881,9298140884736309698590),(1882,1121527164266995881),(1883,76473561164692741804105885),(1884,1134975281925840971),(1885,8302021236950171861131),(1886,1139516820946280621),(1887,1071953480082833547),(1888,7121294485151041167390),(1891,76171551124784806201368786),(1892,9187347845151808798750),(1893,1071984816164249742),(1894,589318098059168901528709841030),(1895,9298280541963954176169),(1896,1121502422503882858),(1897,8781492448984833450123),(1898,9224358440632226857098),(1899,1085473625149415478),(1900,1080977166776803382),(1901,869293696008462390),(1902,1026944424931451074),(1903,15099936792),(1904,927828388281180175),(1905,1585329197751590944),(1906,9150454358104169881752),(1907,1121523863517569184),(1908,9150454358653925695640),(1909,9298086833846011830353),(1910,8781717634463827353766),(1911,132507124932784),(1912,37783101309056310537617437),(1913,13356005721448725102634),(1914,7084252339176946802713),(1915,8412728721890547925152),(1916,720663362090942603),(1917,788217906391654539),(1918,16309403867),(1919,133056880771270),(1920,136905574195384),(1921,8265069165717538734161),(1922,58337459954917691727519774),(1923,1116991675178483832),(1924,12765628834200420999194),(1925,13355924648408021327914),(1926,9298244511517264969869),(1927,9298023757610624966720),(1928,711653963477475462),(1929,589328374592853540312551121064),(1930,9335115474518849102011),(1931,264948790484262715057731133471),(1932,15237492540077366697998),(1933,1026944424931246237),(1934,124258102853737),(1935,124806650757288),(1936,1026919682631073959),(1937,8412526040113757872262),(1938,869297544769167533),(1939,8929151952371149840465),(1940,9150566931049000927325),(1941,1026944424797135051),(1942,1121502422705234089),(1943,68727060930614),(1944,309519165923789313519502458912),(1945,1012654900665982928595003260938),(1946,990912328102273181),(1947,1085463728873414798),(1948,869298093987963025),(1949,1139544861982556347),(1950,1026942225169875094),(1951,127555094233223),(1952,8855148803289835233310),(1953,1135044011536949417),(1954,9187577554575019221164),(1955,133605361016971),(1956,87421308977176),(1957,810742502202212376),(1958,1099011912291958931),(1959,98967590600810),(1960,1026919682631098536),(1961,927840490828922958),(1963,86446239585456102966550542),(1964,1139516821147631786),(1965,1089996466230231208),(1966,1008905284121591904),(1967,264946977058585753522872246294),(1968,1085495068713140392),(1969,1139544861982597307),(1970,1121528813534429352),(1971,16175194158),(1972,8929151952371149299727),(1973,684626314707345437),(1974,2031858),(1976,6862891406993494630427),(1977,12323352832794367016974),(1978,1008893188151312417),(1979,264946673646399610962649014286),(1980,564558995374124356240726499467),(1981,24181431311148993462222862),(1982,225322920576877649162462814225),(1983,9298280541963954176174),(1984,1094500068474699926),(1985,133606300934298),(1986,279803768724178316658479456278),(1987,10551803352778528759833),(1988,869298093987979409),(1989,8264974609920868843616),(1990,720663361889624199),(1991,11806425149670160719904),(1992,11806208974138932191257),(1993,23878388113937700028153887),(1994,106115490054177),(1995,2398328957001978265617),(1996,96723363592932890121797680),(1997,8855301948225745174700),(1998,109412398870107956040917039),(1999,869298093920878737),(2000,1135044561695826115),(2001,1139516820207960209),(2002,27808651491857247890653210),(2003,6936696433977169379421),(2004,67706967152371988111171680),(2005,1013416029702013070),(2006,15975317252734481530905),(2007,122408351372412926619615298),(2008,27112915043),(2009,1585329197751541792),(2010,1414224295198343194),(2011,1094495670428459155),(2012,788217906391629969),(2013,8892375602898247467175),(2014,87421711687819),(2015,8892353084352368083086),(2017,8412728714190879137937),(2018,16779190447),(2019,106115020071065),(2020,1121502422705283232),(2021,15975173134797290864663),(2022,8412728722440572125337),(2023,1441249191900184608),(2024,309514329630138465305336471574),(2025,86744375574962615928217629),(2026,2170445636063934371261629612638225),(2027,75264524628598618993475744),(2028,1139547611231649980),(2029,86742825904327642453377050),(2030,76473561115164140616687776),(2032,136905372827729),(2033,14020088509750865256508),(2034,75264044999732556069077149),(2035,116010960453811),(2036,1085491220019667089),(2037,8892402627797768069296),(2038,133056477839526),(2039,104576031414278396255363103),(2040,86441553765684210439553055),(2041,1837531325767770130),(2042,66497856833787026402869393),(2043,11142189240628413808657),(2044,9298276025712023183453),(2045,851283145185796150),(2047,14206428078128464511811598),(2048,1071953479478657070),(2049,136905372442797),(2050,1121527162387898534),(2051,871575681714783856259668590624),(2052,10551893420373096783894),(2053,139103590383803),(2054,564566551012904980684949651611),(2055,5132068672589708609348208655040669),(2056,9335061411529963667552),(2057,8892357563211104788625),(2058,136128068075627420567365118791552516448262),(2059,137454323122290),(2060,111230030706451772110012464),(2061,874058210368691508877979942944),(2062,7600923328665922953231),(2063,13614206086488030568480),(2064,279807093454708262015361998880),(2065,34156139369260889183739936),(2066,747778050492341194612722188326),(2067,104576695564622343550132250),(2068,9298140877039728304144),(2069,11843057419692470886414),(2070,8043492070650799079567),(2071,8855419025868774957083),(2072,279803768724178326555694850080),(2073,75566276283484032883556506),(2074,16644784218),(2075,16913465468),(2076,136353266909239),(2077,16644276252),(2078,1585388571379499040),(2079,309517351944682983435171766286),(2080,1022586835349055243417073352783),(2081,15973810371),(2082,76167713706561583562072155),(2083,9298275991627162460221),(2084,837719562094108699),(2085,1116994973847191595),(2086,6510814431904284138174343830298638),(2087,195614173281016867888986054670),(2088,15973507246),(2089,166029410197518),(2090,12323352841040704356366),(2091,7121285486749087408281),(2092,1080962878159519856),(2093,7600761173241754034209),(2094,9298244511517264814256),(2095,1135026959979126877),(2096,41875144472763757057525538908229812372),(2097,63173938086708093874684044),(2098,1121529913448792245),(2099,9187573054823682474163),(2100,864778000343506977),(2101,8043645193034236928064),(2102,1139547611097333965),(2103,104576031436796394391986205),(2104,8892402627795620307104),(2105,1562817797959811164),(2106,842258351797813276),(2107,1026919682966642856),(2108,58337533795946528882434106),(2109,32342344752912628957028366),(2110,32342344752912630030786589),(2111,34156102417216046910119953),(2112,8892353066758370107560),(2113,9335174025712588300477),(2114,106115288629401),(2115,8043618171433854951451),(2116,9335169500120178032760),(2117,9335178535360402038965),(2118,869298093987930257),(2119,91281500277175285891588110),(2120,1080966172666880043),(2121,4543769838734523589023009973076015),(2122,7600896314764337471503),(2123,8855364976073895190575),(2124,10551974491763392094230),(2125,136351924568119),(2126,16644522042),(2127,29319845542762943499993102),(2128,106114214731921),(2129,8855148809893817745441),(2130,15200680128819680215100),(2131,869297544030847121),(2132,8855301930079440609313),(2133,864774697848676383),(2134,711652310518341665),(2135,136355548889143),(2136,16644964464),(2137,981883686357368922),(2138,54408192786748712834834463),(2139,711654513232846881),(2140,9150566947541339070491),(2141,869298093786652817),(2142,76472970675220451356410024),(2143,810742502202146832),(2144,702645114417979425),(2145,54408008319310178454085665),(2146,1139516820207952017),(2147,9298086840441269624910),(2148,106394770212921211573985312),(2149,9298239962829606887517),(2150,869293696008462448),(2151,1121502421430018193),(2152,5801393130689613225708247631265823),(2153,8265069192108837552161),(2155,8043708236831480209423),(2156,1135039061318017102),(2157,7600761203479598972961),(2158,76170370100764090078830625),(2159,8855139800492855271457),(2160,114857251103380087652335676),(2161,264946977058585738679398121486),(2162,383793754338753357110657146894),(2163,37782510941167465194053654),(2164,7600927850414807457873),(2165,869295894763380881),(2166,16309248207),(2167,8043649714780571410522),(2168,1085473625686122641),(2169,626472924476817994559859818664),(2170,9298285049412207788242),(2171,106394770266998495117058080),(2172,124258304442534),(2173,124808663982230),(2174,9298140900131283918875),(2175,1085487370856833169),(2176,9298244511513506578601),(2177,5718927555996428787734),(2178,8412584596254762442891),(2179,136355549823183),(2180,8929151952371149709393),(2181,34155733428288629485338655),(2182,1135009369000632363),(2183,9224439510927440191642),(2184,5570617367),(2185,1089933788093997131),(2186,9224362949183415107723),(2187,13023838208638473871374),(2188,16980533489),(2189,279806791223248854757232869407),(2190,5801308950768048777592174132060182),(2191,626472622245412629400968691862),(2192,9150593983438795243670),(2193,869298094524932263),(2194,125358554341518),(2195,1135039613222002857),(2196,911199131667582832104218394685),(2197,41376136329458728874856323143808286752),(2198,111225787599529899735777297),(2199,4169432588349073522705),(2200,114856808282398596600119356),(2201,896334482500545495604780195868),(2202,1094495116645810315),(2203,8966162570948157792422),(2204,133605360787591),(2205,9150512881256066572303),(2206,12322861933837510909966),(2207,827006212785181544132687380527),(2208,97318457401482),(2209,702619822093459483),(2210,1008875043591921760),(2211,39548103012022795903290971965470392454),(2212,1126034063570518211),(2213,72542412014223955658661931),(2214,67705712670180088998838368),(2215,869297544030838929),(2216,9298140883638609731611),(2217,864778000075071521),(2218,74960522110598757613805688),(2219,9297870667660967288857),(2221,67706967192906584519057504),(2222,6125886925546811478000937264873519),(2224,309519165923766794970267508765),(2225,8855446057364291846193),(2226,8264843959342521901081),(2227,9150233644879191466009),(2228,76170370064718250629636177),(2229,11585118260681968443421),(2230,131406874951830),(2231,68917073626668724798070932),(2232,136354542321688),(2233,7084234350619175419937),(2234,7084387477404552478753),(2235,1932106369059119136),(2236,788217356233130129),(2239,100949475383920686996774982),(2240,6899798441129537486876),(2241,36574175444396339576037408),(2242,13614206068893428342816),(2243,55616380669045303061651592),(2244,106389641527147222668673053),(2245,1139548160987406514),(2246,56825306493165181198278796),(2247,8043645194133748531233),(2248,1139531116342124698),(2249,58034269170230913495998497),(2250,58035339135439730027274273),(2251,66497856869826268782346380),(2252,15975389310328519385120),(2253,9150427321111833264248),(2254,37783396411922745173434400),(2256,684626314707607585),(2257,104579684166843116713918490),(2258,47153494035810483368894497),(2259,1013397337870090382),(2260,8781587041621317828747),(2261,127558517047335),(2262,7600761188634916790331),(2263,132507124932816),(2265,9224362949183079407755),(2266,14093967383),(2267,13355924648406880313391),(2268,13087522968),(2269,123709286875256),(2270,72846193216372715340259496),(2271,121510666305743),(2273,37783101309046414865981457),(2274,75565944273620302556299423),(2275,702645114417717281),(2276,87971601719431),(2277,96217938993297),(2278,702640711069343769),(2279,8855121781696299016225),(2280,932333094467477639),(2281,777492238729148972721857060906),(2282,1121502422235349149),(2283,114852565058373786924490781),(2284,44131105699797613446176793),(2285,111230030769521959713120310),(2286,940910601038799641240698101818),(2287,1445714861195280458),(2288,8855279415932480438384),(2289,6862837375893064073265),(2290,73148092476746912555384946),(2291,911182205488357403853501104189),(2292,279805883901577738493769228305),(2294,137455262523578),(2295,309519165923766788923356307504),(2296,8412728729038447321282),(2297,954879131560116373),(2298,1013412731167056011),(2299,116009215451290),(2300,75264044855606371400548487),(2304,1135043456008691771),(2305,1116998270905221177),(2306,623994321104807050901956452378),(2307,104581381537576550012780570),(2308,264946674421302480245042307086),(2309,8458388799046139283530547068370970),(2310,623994323392716799523829579835),(2312,702640711069343775),(2313,16644874295),(2315,2031722),(2317,12765561280206010277919),(2318,9664667664),(2319,37782879758955350617096239),(2320,1585355586030764112),(2321,871585958248549539493219794961),(2324,1020120928945470868044624134224),(2325,869291496649785497),(2326,72542670331745262673600545),(2327,76171218961775045351260215),(2328,8458787380978076171463203540525082),(2329,97020245041686963913449501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577927,get4 s2577927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1e5548fef2069 0x209e4ce8fef116d 0x297c25388df1d4d 0x22451848479056) (w 0x1d541218843123a 0x13f48f348c18fb6 0x211c45688691182 0x15dc413864716da)) (q (w 0x2bfc3e88a5f0e8e 0x17b43e98a9b0faa 0x90c07347478b3e 0x1fc4248827866a) (w 0x3fc450d8c4f0ed2 0x1d1c45a899b02fe 0x167c2f687db0eaa 0x28be6478b728e8f))) (q (q (w 0x1f543e98aff1536 0x48b427e85eb14ef 0x15dc90b4a8783fe 0x22d41068871154b) (w 0x181c2cf8747150e 0x96c1d6836b0be6 0x17842ee84cf09ae 0x1b942cf80030bd2)) (q (w 0x15bc84e40038aaa 0x16121b5c6ed04b7 0x50c6ea43ad961e 0x5a464283ac8be7) (w 0x17b43e88a5f0b1a 0x24e425385550b3e 0x2dfc372893f06d6 0x23221d6c6ed127a)))) (q (q (q (w 0x7dc5fc8e5d030e 0x45d4113813d1072 0x478a303c92f03fe 0x1e2c27e8cd10456) (w 0x17b41d687d11282 0x177449c84630c0e 0x15542cf836b0bc2 0x24bc49a893f126e)) (q (w 0x1bb43728003128e 0x2dfc9178912875b 0x1bb400186e5127a 0x47745358c5a8c0f) (w 0x1d1e4a3893f1106 0x1f44187871b0611 0x3a5c668876900fe 0x84c27e90211796))) (q (q (w 0x191c3a38f1b1272 0xeb445186071282 0x24f438a859f125e 0x24dc25386e5128e) (w 0x1bb40018935127e 0xdac27d85e0875b 0x127c156833d1c6e 0x1b9438a8bd915f6)) (q (w 0x1bb449e8b7f0aaa 0x13f4820922886d7 0x96c2f08939045a 0x24dc2cf836b1282) (w 0x1bb449f86e5128e 0x44f456885ec86d7 0x1da4413883889f7 0x2f2c03f90950112))))) (q (q (q (q (w 0x17842ee893909ae 0x228c303894104b6 0x2dfc25383ad06d6 0x24f449b8935127e) (w 0x1b942cf85550006 0x82c4a540038dda 0xdae3658a8e84b7 0x5422f85dd2376)) (q (w 0xc00584610022 0xeb657280038dca 0xd5a303cf670e2d 0x4bc4f2471b857e) (w 0x11942ee47479f22 0x318c2c4478b88c6 0x129c15f8eaf0c86 0x209e4158a5f0f06))) (q (q (w 0x13fc04591170bdd 0x21ac110884493cb 0xd0c7464a87a342 0x3bac911885095b3) (w 0x35544284b139362 0x3482594c9931dd6 0x313a51ac3cb146a 0x486a59ec4ff14b2)) (q (w 0x3b1a42dc17f10b6 0xa043934bb38bf6 0xfc43f183010002 0x1ddc3968b5307de) (w 0x3e9412e86010bfa 0xafc78b87cd0f92 0x1da42538ea7012e 0x2a340bf8fc5242e)))) (q (q (q (w 0x600186870b3e 0x3d72300cb931eb9 0x2fe656c8ae123aa 0x318e4a683ed21c1) (w 0x39a2646ca970ed1 0x1df47f74c8f88e2 0x154a649caa9242e 0xd5a2a9c27b0c12)) (q (w 0xf144e388932122 0x2db4413881e9963 0x211c27e8c2c9997 0x25544a888478c8e) (w 0x30b61f6894d12ae 0x18f462e84711a55 0x2b3c4158aff1cd2 0x191c27e881f104a))) (q (q (w 0x3a9a412c4a716da 0x3a9a670c64720e6 0x2ed2535cb6d14d6 0xe5458c4bb5825e) (w 0x8340978f849a63 0x36fe74788b69aab 0x37461098c291865 0x485a3f7c2050fdd)) (q (w 0x2b94658903b22c2 0x2a3481a8a970ed2 0x32c6001856f0b3e 0x154c6f7c53f06c5) (w 0x32c22a9c27b15e6 0xc2b785531e36 0xc648f74553878a 0x2b1c561921709fa)))))) (q (q (q (q (q (w 0xeb454b87692162 0x154c001859f151a 0x318c1128cdc9963 0x318e4c2894d10ce) (w 0x26a266ed1451355 0x42a2665c9ab1996 0x1a1c2a38827214a 0xc641128d448a8f)) (q (w 0x271c43884fd12aa 0x151e6168ccb0a8e 0x3232328c6511329 0x321463186510a8e) (w 0x167c65886d10aee 0x1774267846b0006 0x424a2a3c5530aaa 0x10fc18783b91f52))) (q (q (w 0xf1466583e50882 0x19465fc89ab130a 0x2a4c7ae83311d19 0x2b1c36986510ed2) (w 0x33745ae4651845a 0x26a454b8c850ed2 0x30cc3e48b53158e 0x129c2cf8651115e)) (q (w 0x2fe2328c9851352 0x19444ca4bf9845a 0x133c23585e10006 0x32d2328c5550bba) (w 0x3a9c2c5880f0a5e 0x13f457290b0985b 0x30b452f87d10bd6 0x6240c39035151a)))) (q (q (q (w 0x123409e81f702d2 0x45544c2d847e 0x1e2c2aa8585185a 0x154c2f085470ca2) (w 0x324a000c59f0006 0x48589217108e 0x15542c28c2d151a 0x17842a386510f16)) (q (w 0x40d42cf80030aa6 0x2b645708f528003 0x3d4a423c6d3045a 0x88c42090cf18b2) (w 0x8b44338847075e 0x22c00b43af8da6 0x133c2358c84908f 0x43348678028985b))) (q (q (w 0x43341f28f888053 0x27943e8884b104e 0x212a631c4a70bda 0x1da463182230052) (w 0x8b443989c7152e 0x191c5ae40298da6 0x1ac39887e696bb 0x12a4020864b052a)) (q (w 0x33433982ff0196 0xc6c4f2912f0116 0x2bfc3ed87390eee 0x10627e85eb0faa) (w 0x102066c6d311b1 0x21c406688490446 0x20ac36881b316ba 0x10627e85eb0fa2))))) (q (q (q (q (w 0x104066c6690ed1 0xebc61687170052 0x135c26784bf0b3e 0x1d542ad81e28053) (w 0x8340bf85ed0fb6 0x1062cf88671156 0x21cc45b8bb5124d 0x24946aa88b4852b)) (q (w 0x1f444158b5d10e2 0x1da414a84fd0bd6 0xa40208c2d152e 0x17743c585e10b3e) (w 0x15dc00186510aaa 0x2bfc54d88b28053 0x13f42f587d50fa6 0x167c1168c2d133a))) (q (q (w 0x23043fb40419336 0x32144ce913109fa 0x8342f687d31536 0x21a44cd8041115a) (w 0x42bb80291306 0x11ac2f0859f0ca2 0x15542a985dd099e 0x13f44ce40018a8e)) (q (w 0x83445b40299306 0xa561db83748083 0x40da1bac4a71799 0x30ca1d7c0010ade) (w 0x40da254c21317e6 0x271464245478002 0x5342a485328aa7 0x24b409487c30742)))) (q (q (q (w 0x11c401185650e4a 0x154c4e98bcb13be 0x60c0c085890a5e 0x1a1c4e69207094e) (w 0x268c4c9897f11e2 0x297c56787db0e86 0x21e411285ed0fa2 0x25742a3859f0aee)) (q (w 0xebc4e28b7f1362 0x5a490345498002 0x1fc3e881f914be 0x274c27e8bcb0bd6) (w 0x129c2cf822d185a 0x154e4c989a3139a 0x22f4619820d17e5 0x2734253859f0aa6))) (q (q (w 0x15dc43c89931346 0x26c42ee85490a8e 0x155400083af0bc2 0xebe1f58b2e8003) (w 0x40d481d87d9242d 0x87c81d454794be 0x34322a4cac71586 0x154e30482750c16)) (q (w 0x2b1a2adc5d51351 0x42c481d92170eca 0x5d41f58fa48bab 0x194636588768c97) (w 0x25444468205115d 0x118c65e4731a0d2 0x22ac27e88b68fb3 0x2a1c8b989508fcf))))))) (q (q (q (q (q (q (w 0x2bcc6f786a28fef 0x29d413d86091167 0x236615f8bda9183 0x11ba478c5d52069) (w 0x173c2e988c10c1e 0x2a3483e8aa88b9f 0x230656392172076 0x3c643e84b2fa06a)) (q (w 0x2f6e1218f9e976b 0x2532616ccef1111 0x151c3e84c63a0b6 0x151e2a48a8d0bda) (w 0x331418787450c41 0x176457d849f092a 0xafc253855316fe 0x1da490b8a8d0cc2))) (q (q (w 0x29fe53f88f88e8b 0xc1e28001158e 0x271c18c8cee9927 0x324a658c9551122) (w 0x453f859f0a8e 0x2b1a2a3c003078a 0x29fe00085470bae 0x1c742fe82590c85)) (q (w 0x1eac0c181810f52 0x31bc75384470046 0x2b3c52f882b13be 0x13f45e585eb0fa2) (w 0x485c54690b1094e 0x167c2c284850303 0x22ca0c1c5550d0e 0x27cc13d86090c1e)))) (q (q (q (w 0xeb41e280030306 0x42a385db0bae 0x10ca0c1d03514fe 0x15b42e745479a5e) (w 0xc1e28001158e 0x14fc8b68a0c8b9f 0x4f44198c4d03ee 0x2a5c3b488c10466)) (q (w 0x1f642c285e9078a 0x60c2aa80010006 0x1d123d4c5cf0bd2 0xc00087a91f8a) (w 0x1d1434381808e8b 0x107455385d9090a 0x60c001859f0f52 0x60681a85cf0002))) (q (q (w 0x5d47d282bf1919 0x15bc4d4888d1cae 0x13542678c4a8307 0x6042b785550bbe) (w 0x1cb441391d28b9f 0x1d1615f87db0fa2 0x17ac63184fd2151 0x1d1465847a98bda)) (q (w 0x15dc2e787a9191a 0x155470283e50306 0x40c0856f0d72 0x17b22e7c59f0006) (w 0x1ea64c590db0e8a 0x1d1444881751809 0x13f486f47458fa2 0x1d143d485ed0bd6))))) (q (q (q (q (w 0x60c2e7870b191a 0x38141f285770b3e 0x15bc00086b90aaa 0x24720c1c0030302) (w 0x1f6c3cd8cc10742 0xf942cf894f0bda 0x435c85551c0a 0x21a444582190006)) (q (w 0x15bc0c189950aee 0x18cc60f45cf8302 0x422c20d90b30772 0x38140c185cf0e16) (w 0x1ae42b785550006 0x1f320c1c0010302 0x10742c489531f5a 0x14bc1cd84a707ca))) (q (q (w 0x2be44da886f154e 0x269c4cc898915e6 0xc2cf81830bb2 0x15cc2bb856f0002) (w 0xd0474640018302 0x3e842b785dc8303 0x20c1c45f08c2 0x600183c523da)) (q (w 0xdd22e7c16d1fa9 0x14bc4158c370bf6 0xff48ee872f103e 0x251c441892f1282) (w 0x40ea3a2c935127e 0x40dc90b90b123ae 0x34bc21787931536 0x1b2c82347a99586)))) (q (q (q (w 0x167c3d48ac31a92 0x22f47e990d08f53 0x209e4c98899139a 0x17841d687a90bc9) (w 0x21648fa882c8f53 0x4732437c2170436 0x214c3fe9075174e 0x21c2437c1e110de)) (q (w 0x47348e788790e5e 0x15940fd852f013e 0x37dc43784830286 0x215410b887a9167) (w 0x2b0c3f788b31183 0x7ec04f91c69167 0x21be6fb886f0286 0x372c45e4a7f9586))) (q (q (w 0x22cc53f8ac30fde 0x1acc3f788c09167 0x1ea445982bc8d67 0x1d142f085e90bea) (w 0x167c0018001075a 0x1d163c68992857b 0x159c15e85710bc1 0x2a5c63442bd8bc2)) (q (w 0x17840ff878d9f1e 0x253c4d1888b07fa 0x1e6c3c685e08f53 0x222c1fe91311052) (w 0x26742cf894f1346 0x4f459381f68f1b 0x86c4568869193e 0x1ea43c68205042e)))))) (q (q (q (q (q (w 0x267489888290f36 0x1784001859f075a 0x222c1fe8001126e 0xaf615e894f1346) (w 0x48723c6c0012139 0x2a3455481b720fe 0x209c90b90b12076 0x167c0ff823b049a)) (q (w 0x17840018a9718d2 0x2db41f28e7a836f 0x20ac0a1881f04ca 0x17ec30b8bcd0aca) (w 0x39623d4cdf7186e 0x2c8c21f8641056a 0x1f243f7c3e516a6 0x1ea429785890e5e))) (q (q (w 0x42c45468647094e 0x15c42cf9037242e 0xc38b81b70ace 0x1fbc3be47a98bc2) (w 0x191c2538bd70f92 0x42c481d8a8d1552 0x15c43d49037242e 0xc2f0859f036e)) (q (w 0x40d415e878d075a 0xaf60b68d3a836f 0x21dc44b88bb1256 0x1ea628082b68efb) (w 0x25544ab883b094e 0x35443c847ef96d6 0x296c7c748278116 0x23063fd86f89167)))) (q (q (q (w 0x6de2f0856f036d 0x21f253fc4a713c9 0x4402579c35d0592 0x20d2593c66104e2) (w 0x17b4563483599f6 0x14404280fa974f 0x297c27185891d4e 0x13fc2f787d1159e)) (q (w 0x226c41880fb894e 0xf7a5ebc8b5114e 0x282579c3e115e6 0x1f1c42440a18516) (w 0x20ea3e3cb3d03ca 0x2cf64a6895514fe 0x11d2602ca23119d 0x84c55447a18f42))) (q (q (w 0x31a62978d9c98c7 0x394a646c18b161d 0x1ab2649c407045a 0x207c1ba86f90c52) (w 0x1f2452f8aff16a6 0x129c397858907f6 0x32e43f943fb8c8e 0x2ecc1ba462989fa)) (q (w 0x14bc78d89390c52 0x24bc4a0894507f6 0x24f449a893f128e 0xfec4e046ad8b3e) (w 0xfee4da89531372 0x3c6a397c6091e35 0x167c546903707f6 0x17443978c370a5e))))) (q (q (q (q (w 0x1cbe2538e2087f7 0x25c5d9d2172162 0x2b1c5618c631552 0x15542c28c8d151a) (w 0xfec3c58a970ed2 0x40db83ad0d5a 0x13f44e343fb8006 0x3a5c2158b728d5b)) (q (w 0x1fcc4158a4f0ffe 0x2c545b6442b89fa 0x26c44d489ab06ea 0x262c3fd863e98c7) (w 0x1f1c5eb4cb19326 0x19a414390048f8f 0x120c14586229973 0x9841ee4cbd8cd2))) (q (q (w 0x20d4665ca23031e 0x19a475a483599f6 0x34360018a9699f7 0xc6427e842b0fd9) (w 0x250449c876906ea 0x24d449f8947125e 0x8946728e0e8857 0x25344c6891b10ce)) (q (w 0x2c445074ce5930a 0x25444d5875306ea 0x21c2588c9b11352 0x255449289c71c1e) (w 0x1f443cd882b1e16 0x7fc58885ed0fb6 0x64c1f0855d056a 0x36a26a4c5fb04ca)))) (q (q (q (w 0x1ab26a4cd49031e 0x1ab627384e5094e 0x295e3568a5705f9 0x167c3b48d4919c9) (w 0x135c2bb8ca90ade 0x2c426a4c6091a36 0x38c5108e1d0f8e 0x6cc2cf81690386)) (q (w 0x22d41ba88b68f8f 0x1d544159009117a 0x2c442f687db0fa2 0x33943e3855d03fe) (w 0x4a40a1802b0ed2 0x1c2418cb50aca 0x346c5bf84d71a92 0x10ac3048ca90aee))) (q (q (w 0xfec2b78d0d0bf6 0x41d68003036e 0x355443847c78b3e 0x17b2588c925138e) (w 0x26c26a4c9a90ab6 0x454c2f64dcb99ba 0x3524253863d1b96 0x1f2452f8b530fa2)) (q (w 0xf7c0b4818b0b16 0x1a7c3b4857719ca 0x17ec21587c70a5e 0x6dc1fd856f1a1a) (w 0x167c00083ad0006 0x3a9c58891a28f8f 0x7dc7de8f489623 0x39847c790d3044a)))))))) (q (q (q (q (q (q (q (w 0xc6441487ed0f36 0x262c4c688ff21c2 0x23fe4c28993129a 0x129c1c7842d12a9) (w 0x2b3c17f84e31ee6 0x1f6c3e8879b0eee 0x3ef45b58e610bd6 0x37dc0fc826500fe)) (q (w 0x3c2c67189cc885b 0xf8c35282b50d56 0xf8e2f687d11056 0x159403f84710d59) (w 0x288c1e8814500d2 0x2b3c1f283e306c2 0x271a1e8c5ed0fa2 0x367425389551f1e))) (q (q (w 0x1f6c3cd83d10a5e 0x17ec21691530bda 0x3e3c4e943d187ca 0xf4463143e392ba) (w 0xf9425b857719ca 0x1da40e781d30396 0x15bc2fd842b0f8e 0x41d68003036e)) (q (w 0xf4668683fb0b3e 0x38745eb8a3d1679 0x7e40948b6b1442 0x32d42b28b7f0692) (w 0x23fc4678c630d3e 0x1da41e880050906 0x72c0e9840f039e 0x182421587c707ca)))) (q (q (q (w 0x6cc000859f0bf6 0x6dc1fd856f075a 0x45d21a4cd0d0006 0x1da432390210aee) (w 0x251c49789411272 0x2db21e8c935127e 0x3c0c15b442b9166 0x26a44d58845094e)) (q (w 0xbec1cd82b2885b 0x1f6c3cd87770866 0x18cc2168e612442 0xad416687ef1ea2) (w 0xd345b5804b1446 0x8ac1ef83e103fe 0x1da40c58c8d1b9e 0xace0c98cca8097))) (q (q (w 0x12de2f78a7d1679 0x38aa3e3c2b31809 0x22bc4358319012e 0x254448f89ab0ea6) (w 0x1fbe09790088ea7 0x22ce49388b710e6 0xdb416f838f0041 0x40c48108f8f0c06)) (q (w 0x8612b83191aba 0x8430f8c8f12a9 0x22cc27e902504fe 0x1e6c3bb8755159e) (w 0x1d4c2f687db0fa2 0x7fc7a8828f0c66 0xf842ae82b5059a 0x36cc3e382b3001a))))) (q (q (q (q (w 0x12c2bb876919ca 0x15dc6d9876919ca 0x21ac10587528043 0x2c42025c951115e) (w 0x12c8a985ed14c2 0x1d4e67281690316 0xad403f909f0859 0x50c1f08b6b03fa)) (q (w 0x3dca510c1ff0456 0x25c7c28a3d872e 0x13f413f861f0e3e 0x1c7c3d190248e3f) (w 0x1d545678aff1166 0x1f6c3e887d50eee 0x7fc510804b0bda 0x1da467287530aba))) (q (q (w 0x167c01080070906 0x36cc26b846b0ade 0x1bf458940218aee 0x1dc43ba8a9b149e) (w 0x1aac30f827f05fe 0x3c3508b6b0c66 0x1fc2b185611f7a 0x36cc0fc81f7180a)) (q (w 0x2db44aa471f8ed2 0x2a6c1f188b31f1e 0x1f6c3e9879b0eaa 0x1c7c02591530bda) (w 0x12e47f85770ed2 0x2431982890c3d 0x103c0e7804b0906 0x36cc01083e50396)))) (q (q (q (w 0x23ac2ee846b07a2 0x15bc3c58d0d0692 0x4001859f07f6 0x407a004c3ad036e) (w 0x18940c58c03231e 0xa2c65c862115e6 0x19a44cc88350906 0xc142fd8aee8043)) (q (w 0xc3c1438cfb1056 0x44c43f690b3103e 0x841f2840b081e 0x13f44cd86470cd2) (w 0x32342394021933a 0x844809021231e 0x191c81a856f132a 0x24dc4a7899b133a))) (q (q (w 0x167c00489831346 0xeb40db80010006 0xb348428b228013 0xacc60283e1163a) (w 0x248a010c407087e 0xb12025cf1b2426 0x14fc3b688c9009e 0x23ac61b8cbd0fc6)) (q (w 0x19042fd85fd05b2 0x191c4128629179a 0x251c4a08939094e 0x1a1c2cf8935127e) (w 0x311a0e5c66905ee 0xa2c31086370662 0x72c20388350906 0x295a0e5c04b0cd2)))))) (q (q (q (q (q (w 0xd042b28e1d08e2 0x75482b8153061e 0x15542c2823f076e 0xf7c34f8a8d158e) (w 0x1da420383e1056a 0x8411f8584858b 0xf8402d82c511d6 0x101c64982b30f8e)) (q (w 0x3c1c3658d7e8043 0x1f1c1f082cd0042 0x101c15983df06ba 0x12c3c581cb213a) (w 0x240018001075a 0x4fc2c24021836e 0xb362b28555058b 0x11042f590e92109))) (q (q (w 0x297c2c287d1181a 0x101c0b481c30b16 0x1544297859f158e 0xb663c58483059a) (w 0x11045cf823f0785 0x1a7c13882e31402 0xf841ef82d106ba 0x4274002840705b2)) (q (w 0x120c16680030002 0x15442ee846b0f16 0x12c3c581cb059a 0x41d68009036e) (w 0x40d401084830006 0x3164567913e8043 0xaa45b98e370ffe 0x1b4c683843f061e)))) (q (q (q (w 0x12e49a84fd045a 0x72e49a90951795 0x1fb471b90cf1c11 0x1b4c02583e50832) (w 0x13f454b87690396 0x251c4a08939094e 0x27fa025c935127e 0x1fec4c68841212e)) (q (w 0x10b20e5c9851326 0x4022166c9ab13b6 0x1d545678301147a 0x17bc3ed87d10eee) (w 0x398416cce1d17ae 0x7fc12181cb059a 0xad402d835d0aba 0x1f1c1f08da907be))) (q (q (w 0x389420381b30566 0x429c8fc42b38ed2 0x219c10681cb0486 0x101c4c289891156) (w 0xad416641cb9c4a 0x101c0e1824307c2 0xf847ba90e4859b 0x10fc73a82e318b2)) (q (w 0x22bc04b82cd0882 0x101c2cf89a71352 0xad416c42cd9c4a 0x70c12183e11cc2) (w 0x101c0d9859f03fe 0x3dd40f28bd685b3 0x2dcc47943059c3a 0x433485384fd1da2))))) (q (q (q (q (w 0x1f243aa8aff060a 0xaa41878b110f9a 0x45041f04305876a 0x110421f830502d2) (w 0x140e582cd05b2 0x101c0d9859f0566 0x2a5c64987691c4a 0x12e2b7859f0096)) (q (w 0x24746aa8c931159 0x389454b88691202 0x260c49b899d132a 0x24010856f0096) (w 0x6dc00080030b3e 0xb3c1304009875a 0x8941d090308043 0x2449e88f88097))) (q (q (w 0x425483d41b78002 0x3eb20e5c9351146 0x217c3ed83e50742 0x15542bb85ed1c0a) (w 0x24e4441821f0b3e 0xace35c892f1226 0xacc166c5db1a35 0x24f40048003213a)) (q (w 0x39a159c001036e 0x1fc11b8fa320f2 0x2dfc5e58e3309ae 0x2a5c3b481cb1a36) (w 0x24fc253893d0b3e 0x1ae48458935126e 0x2438589410006 0x1e3416680011106)))) (q (q (q (w 0x24e449e80090566 0x438a000c001036e 0x484c47c41b7812e 0x248c47c41cb8012) (w 0x2bb20e5c0090396 0xb3604482b38652 0x32fa16ccd770001 0x16145fe8d9d027a)) (q (w 0x152425384fd0aaa 0x40d456392172162 0x72c3ec859f151a 0x1b2c4d0430585b2) (w 0x3a5c530906e8693 0x485c858903b1552 0x1cc45468349158e 0x72c2cf82d9060a))) (q (q (w 0xd2654b88f4860b 0x1e6c57f86d70632 0x13f474b87db0faa 0x245410f8d77124e) (w 0x246c4958881123e 0x4001859f060a 0x86c41841cb8396 0x4f45fb430590f6)) (q (w 0x127c8d582fa875b 0x151c34c879113ea 0xad47258b691e76 0x373c1f083df0456) (w 0x11e4209818b191a 0x40c21e8ca970ed2 0x274445d83191f26 0x35dc1e88ac50d96))))))) (q (q (q (q (q (q (w 0x175c2ed859f2072 0x72c2098aa70bb2 0x454b87690012 0x442c45043e38006) (w 0x129c57283d1124e 0x247448d891f124a 0x176c54b876907c6 0x104c55385d90bae)) (q (w 0x240e580030002 0x26bc10988ba87a3 0x247c10988a087c7 0x394c1f186cb07f7) (w 0x104c00183d103fe 0x240e585d70002 0x1d543fa41cb9586 0x3a1c4848ee487a3))) (q (q (w 0x1af42c2440f8812 0x10b60018ae5081e 0x120c65a91371eb1 0xedc13682e30c6e) (w 0x10fc73d8d4f102a 0x8cc2468ab10882 0x2a9c53a8ae5085a 0x2400081cb0812)) (q (w 0x34343b48b2f0006 0x72c2048aa714ea 0x10b600180090002 0x2e2a2a4cb951645) (w 0x1f642048aa708c6 0x72c0008003085a 0x2dec30f442d8012 0x1a6c88f8145093e)))) (q (q (q (w 0x70c6d483df0d32 0x102420786bf1646 0x2b9423c85d71066 0x2a9c2ec8c930aea) (w 0xc0e5842d0812 0x22d20e1c0010012 0xd0c8de41cb9d4a 0x11e62538c3a885b)) (q (w 0x26ac422907f115d 0x15464ca888d1352 0x2642eec09f04d5 0x307c7cd82af01ca) (w 0x1772314c6111e3e 0x21f42b081fd1b0e 0x18a456586a107a6 0x104420683bf04aa))) (q (q (w 0x253a2eec6b91c0a 0x43047308ba9096e 0x209c58444b796d6 0x21147818e57150e) (w 0x12dc4d489511356 0x18a460f839b19ca 0x47da314c7690c22 0x177431486a107a6)) (q (w 0x167c4198f4d05b2 0x104420683e51a1a 0x135c26786b91c0a 0x15bc00085550bbe) (w 0xb6600180090386 0x339407584b70aa1 0x18cc60f8f9b055e 0x3d2a1e9c2510ed2))))) (q (q (q (q (w 0x35fc82c8f530096 0x10442068e4d2022 0x135c16c8c4b07a6 0xf943838411099e) (w 0x167c2aa8e050bbe 0x70c2b786b90002 0x34343b480030012 0xf4e78f90f285b3)) (q (w 0xb660e1857705b1 0x3d8c55384d51a35 0x400182d90812 0xb6600481c30d72) (w 0x176c2098aa71a35 0xc00081c305b2 0x541b540018012 0x1ae44be800b0022))) (q (q (w 0x115422981830d42 0xc12000c0030002 0x1b344ea4003a422 0x1b2449540098d96) (w 0x3c0432a86c48307 0xc243b441c39d36 0x18d41dc891085b3 0x4522182c70b04e6)) (q (w 0x194c237836b88aa 0x1b945458c2f0d72 0x382c2028362896f 0x251a2a8c43d06f2) (w 0x2cda2eed20722a2 0xed472145df950a 0x129c49246298772 0x78c4f58f708cab)))) (q (q (q (w 0x1b5e80690328d8b 0x1c1e21e8af91e25 0x457238fc08903cd 0x273c48689c90636) (w 0x30c33086690cce 0x1db62578a728ea7 0x346c5db850b133e 0x4bc0048979137a)) (q (w 0x267a3c5c8751d42 0x5ac0b689430ec2 0x13f43b48cf90cd2 0x4bc3c5898f1aaa) (w 0x26b4750889510ea 0x93411b82430492 0xfcc5b6476183fe 0x1bbc4eb89431392))) (q (q (w 0x1e2e3348a971476 0xbf4339863b1391 0x22543c5890d0636 0x18b477f478d845a) (w 0x11c43c689cf0cc2 0x1e3600484e309ca 0xcdc58d85690cad 0x1e2c51d89cf0c5a)) (q (w 0x1e347b487690cd2 0x263c061800912f2 0x26b232bc22d112a 0x1e8e0ff823b0c9e) (w 0x199c2a1802f0975 0x346a2a1c00508fa 0x1f1e4bc89bd095e 0xaca2a1c0090a86)))))) (q (q (q (q (q (w 0x2a4750884d025e 0x273c2ff8ded1b2e 0x318403f82250742 0x26b48928a0510ea) (w 0x15bc2b485771a36 0x199c0048979137a 0x1bc23ecc54308fa 0x1c5c383824f083a)) (q (w 0x2a41818443087a 0x37ec67d8e771b2e 0x449450285ff1bda 0x26f42b785690aee) (w 0x25643e3847d0cce 0x150e00485430fb2 0xc6c50b8c7505fd 0x28c445c80b7121a))) (q (q (w 0x28643ed87770eaa 0x142c4e7884d0446 0x346c4d68a2d10ea 0x26f42b785690aee) (w 0x11f4333800912f2 0x2dd403f8a7309ea 0x413450745438a86 0x25c18c8f930632)) (q (w 0x1f1e2bb80088e0f 0x16e44cf8a3b13ad 0xe4459047d98b4e 0x1ba472f47fb872a) (w 0x20d68158432904f 0x2245cc6e9152d 0x134468d48ff8ade 0xc3c480ce9b0d0a)))) (q (q (q (w 0x273c57686610c5a 0x25e44de8707012e 0x4bc2a1898f0012 0x1f1c43a820b0742) (w 0x18b419c89009223 0x19a40048979137a 0x240675089110ed2 0x4540da81dd1129)) (q (w 0x1d0c7c8814d07ca 0x134c0b487db0f36 0x346c5bf8c010be2 0x4bc0048979137a) (w 0x1f1c43a820b0742 0x1e6452789f6822b 0x2c924eac4fd036b 0x23c049837101de))) (q (q (w 0x1d543a18a31029a 0x4bc60085f10fb6 0xc7c19289d51f22 0xe8447489771376) (w 0x13f43e388750416 0x150c4c788ff135a 0x26ec0da84329377 0x1f1c43a820b0742)) (q (w 0x263c47f89ad09fa 0x3a8448089cf0a86 0x18b408a86849203 0xb3457689cf061e) (w 0x240442691090112 0x26b448887690cd2 0x241d0820b11fe 0x3a840978543131e))))) (q (q (q (q (w 0x17c208ac7c710ea 0x24062a1898f09fe 0x2404488c56f1359 0x8240f3874b0fa2) (w 0x150c4c780090112 0x24063e38875025e 0x2134666851d1a35 0x26f4330862d1202)) (q (w 0x18a228ec00912f2 0x38c422180a1228e 0x1fc04b87690cd2 0x24064268959137a) (w 0x90c3b087d91129 0x38c418582871202 0x402403f87690cd2 0x17c43ed87551462))) (q (q (w 0x15bc4d6820d09fa 0x150c4c78009109a 0x273c3e38875025e 0x3a8408a89590a3a) (w 0x14042f889ac850f 0x1d2c3e880090ade 0x21d4097820903ce 0x273c14380890f8e)) (q (w 0x3a8408a89590a3a 0x17c208ac543131e 0x150c4c784fd0fb6 0x62c69f884c850f) (w 0x10cc4a188950652 0x21d41d08d21178a 0x1f7a185c1150f8e 0x3be40fd81430282)))) (q (q (q (w 0x15347f9451d845a 0x3f437e81bf0e4a 0x250c2c583f31046 0x13c0cf819d133e) (w 0x50c0a081690fbe 0x23a44bb81fb03f2 0x5bc708454d822a 0x18f4190832707fe)) (q (w 0x2dcc5b68ea7094e 0x195c4cf89c90c8e 0x15343b0884d0102 0x297c4158aff1536) (w 0x17bc3e887d50fa6 0x256428e88950b72 0x1ddc3a4872d0616 0x1fc08a82870f36))) (q (q (w 0x2062a1898f09fa 0x22544cf822b1755 0x3d6a143c5b90b4a 0x3d0c11b8b93228e) (w 0x1e6c18589591c62 0x19a414385ef0fb6 0x21404a884d0ed2 0x26f437980810032)) (q (w 0x1fc08a87c70012 0x2062a1898f09fa 0x8ac7de8a1504bd 0x1d9423888950c46) (w 0x1b9c65e899f1cd2 0x2a5c4a185ff1392 0x13f44bc86691172 0x22543b289428caf))))))))) (q (q (q (q (q (q (q (q (w 0x67c7de819d133e 0x7e40a181410fbe 0x34b4707476183f6 0x1f1c43a823712b2) (w 0x150c4c784fd022a 0x1d863b089c89203 0x45432b890d1202 0x256232bc543131e)) (q (w 0x186c28e862523d2 0x39a43b28471112a 0x17fc4e486e7133e 0x19a445c8a971286) (w 0x195c4268f690ed2 0x263c27e808113ae 0x4543e388750a86 0x206004891100fe))) (q (q (w 0x1f6232bc7611221 0x225474b8901019a 0x195c11c822b135a 0x4542a1898f0012) (w 0x20456787d100fe 0x1d944884657909a 0x28ec4e48943133e 0x1532480c6691172)) (q (w 0x1cb43a487a30b62 0x21456787d11536 0x147444a890113ae 0x1da432f895900fe) (w 0x1eec3cd86570116 0x1ed456a87c710ea 0x150c4c781150102 0x16e4488454d8012)))) (q (q (q (w 0x275c2a6899f0f16 0x256428e88951202 0x195c04587690cbe 0x1eec3da879b1536) (w 0x263c004807f0102 0x4543e388750a86 0x7e40a191e48103 0x165a28ecacd03f6)) (q (w 0x67c03081f70ac2 0x1474566859f0fbe 0x195e78e912e8a9b 0x24342b789ad0bfe) (w 0x153424180b10062 0x153608a851d0012 0x21346fe809f0fbd 0x454566851d0a9a))) (q (q (w 0x267c2d389108a9b 0x138a2a6c0090a9a 0x3a5c3e88acf2226 0x23fc4d684fd0f47) (w 0x2042a1898f133e 0x1b7430f47df8a9a 0x110421f89091a9e 0x287c1878e8c8dbb)) (q (w 0x102420d89431eb6 0x240600489bd082e 0x275c48086e70db9 0x1e2c238890d145e) (w 0x2b3c57f8a9b09ca 0x1f443ea87d30eee 0x263c27e8e970fb6 0x1534040866d0a86))))) (q (q (q (q (w 0x1f7c4e485ff0a3a 0x244888009022a 0x634566855c8a9b 0x169488989e48dbb) (w 0x1b744cf88ff135a 0x24344268d0705da 0x3d6c5498c590832 0x263c4de89d71e86)) (q (w 0x225436987c70a86 0x1b7600481150a9a 0x209c4cf92091285 0xb8c4868f271bfe) (w 0x3d6c54a8fa305da 0x272468383b9061e 0x1b4c36e841d1812 0x263c4de854d112a))) (q (q (w 0x2404081150a86 0x263c2d387a28a9b 0x3c9c11688950102 0x8ec4d68543046e) (w 0x1e3236ec1150a9a 0x1ddc5678aff1536 0x1f6c3e887d50fa6 0x2134040898f1d2e)) (q (w 0x26b42a182371e4e 0x17c23c5c1150476 0x6844a18a1f156a 0x263c27184a30b36) (w 0x32222cdc1150a86 0x1d4c33989430c8a 0x1eec56787770ffe 0x19a4486831b0b36)))) (q (q (q (w 0x16e43ec89d70e2a 0x267c4e4878b0b3e 0x213479389ad0dba 0x8b411b823b112a) (w 0x20408a85430a9a 0x166e1158aea8a9b 0x294184851d0972 0x1da4426830f0cd2)) (q (w 0x383c217865f0866 0x15344ac83a1022a 0x244469687c710ea 0x13f4488451d8012) (w 0x168426146dd931e 0x3a5c24484a705c2 0x138c33980cb0c9e 0x2bfc39a8a4f09ca))) (q (q (w 0x1e5c3cc8cab159e 0xe8432f83290f22 0x150c36e8d2c8987 0x1d4e47f89ad0012) (w 0x275c3b088b90b35 0x10bc3b480a50616 0x130c42683a11c1e 0x14744cf88ff135a)) (q (w 0x1b74040854d12b2 0x1f1c43a8009022a 0x1d4c4bb8543131e 0xc2e11289108103) (w 0x1b4c8678c591eb5 0x88c10c884d112a 0xc2c4ac88ff135a 0x21d400489bd0102)))))) (q (q (q (q (q (w 0x42ea040c1150f8e 0x28ac58d85272006 0x3d9466283370d0a 0x1c2c31686610bfe) (w 0x273c08a8543060a 0xc162f480090102 0xce4052832d1635 0x27247b280fb109a)) (q (w 0x34e41fe89430bfe 0x23a44bb85a50eb2 0x4540f08543131e 0x2044e7862d0cc2) (w 0xc144ac82250012 0xc2e4eb87c710ea 0x17c2143c0a5050d 0x1e6452782872212))) (q (q (w 0x250c7b28d391a42 0xc2c4cf86ef0bfe 0x8941d0854313ae 0x198438b830512b2) (w 0x4540048081139e 0x3f8208ac7c710ea 0x11c468d8bfd0ca6 0x27244cf8903094e)) (q (w 0x454143c6e70bfe 0x150c4c78979137a 0x1c5c1828959044a 0x2404089cf0cc2) (w 0xa1a08ac7c710ea 0x150c4c78979137a 0x1c5c1828959044a 0x2404089cf0cc2)))) (q (q (q (w 0x3b3a143c7c710ea 0x2408a82870bfe 0x244404089cf0cc2 0x278c69040098012) (w 0x188a08aca1b0103 0x12d45ba42878bfe 0xc2e04e84f0860b 0x357a196c09709c9)) (q (w 0x2b7471644c38c4a 0x150e3328d908a3b 0x153680484fd17b9 0x152e2a580ef0f3d) (w 0x14c01282931bc1 0x79417f82fd01e6 0xdb43aa877703ce 0x166e3308bd08527))) (q (q (w 0x3cc01280530e49 0x40240f282ff05fa 0x9604b874b13ea 0xbf662582ef0b35) (w 0x62c36ec22b03ed 0x1d8636787208ea7 0x345a3c5c29f0fd5 0x1ba4387478d80fe)) (q (w 0x10cc14984308f3f 0x3bc0f142938f36 0x24a2077c12b029a 0x2dfc0eb40098012) (w 0x1f1e5bf80ea8f47 0x326a06ec0dd03bd 0x57c07547d9801a 0x75a0afc07703ae))))) (q (q (q (q (w 0x2b4a3efc06d0312 0xf94388482789fa 0x1e6c57f8431184e 0xc642f887db0faa) (w 0xff47c7471189fa 0x21d611981f6909b 0x379a44ac5a50b11 0x42e37781a30216)) (q (w 0x232a1ecc3d903f9 0x1c32474c1430282 0xbc407548ff86fe 0x20cc14342f185d6) (w 0x396469442878606 0x243637286a09203 0x2f0a488ceaf2285 0x198482149298dce))) (q (q (w 0x34bc90149438c5a 0x16c03384da92b3 0x8e474985f892ef 0x263e2cf8ea692f3) (w 0x5a4cfc2f90ed1 0x25aa4d6c011002a 0x16546e484a302d2 0x286a4ddc6e71512)) (q (w 0xf324e4c17f17c2 0x1b1449b49cf94d2 0xcbc72346c597c6 0x82c3a349d58cca) (w 0x275e19486728e8f 0x285612c825d0c85 0x471250cc4711fd9 0x101c7224a218dde)))) (q (q (q (w 0x295e2d285ec947b 0x18c4530c6610d09 0x2a2e08d81d694fb 0x22dc45687651169) (w 0x21ec45588a3115e 0x2b1620383e0956b 0xbea1c3c37f070d 0x1e6c3bb8433071e)) (q (w 0x20d61c8883495a7 0x36ea56ec097209d 0x2bae16484050656 0x2752577c3b520c9) (w 0x25c3b749d5a006 0x3a5a3b7c319141e 0x14142f74af98b4a 0x15ec2c08a749623))) (q (q (w 0xbbc73f890094eb 0x1632177c6e905c6 0x2e842374b138b4e 0x36841268bc10a72) (w 0xf5638a83d4963b 0x2c8613b86c11d0d 0x13c2597c3292259 0x23341ee4b3d9a9e)) (q (w 0x476c48a48cd87be 0x2e560f388a096d3 0xbfc180914b1c11 0x78c39e814c97a3) (w 0x3c629980f701e2 0x110421f82a920ed 0x1cf60ba8b1281ef 0x2c92589ccc903ed))))))) (q (q (q (q (q (q (w 0xa6400d82db06e2 0x53c21980ef029a 0x1cd43ea40ef83ce 0x241214cc0cb0be2) (w 0xdc627784f1092a 0x69e2ca81a70b31 0x2a6c39ace1f0799 0x2f5e102889c964b)) (q (w 0x63e0c781930ff1 0x2502077c0ef085d 0x25425eec99d02fe 0x19c71f4be3a156) (w 0x376c6a18b750cf6 0x29a48b54bf78156 0x14b21acc3591f0e 0x191c895452d8932))) (q (q (w 0x1ca63948c2694d3 0x3a4075805700f9 0x3a63348a3a80fb 0x340d188dd1bcd) (w 0x1ca63948f8e91bb 0x38aa51dc22f1741 0x62c1f04c0d8742 0x4348164c3b8826)) (q (w 0x59c2508b7c988f 0x148c5a280be8943 0x2df627a8b02817f 0x139a06ec0df01b9) (w 0x92407540df812e 0x26c4716899298c7 0xca44f48c4e98eb 0x2bee5bf8afa991f)))) (q (q (q (w 0x21ac457820b17c5 0x296c7f14be3a2a6 0xc645b94a5b8862 0x39417382d09937) (w 0x32ae3308e1885cf 0x32fe27885f715f9 0x296a665ceb3115d 0x26144a689830632)) (q (w 0x254252dc98d1326 0x3c0c4d54ccd9c46 0x1bc24e4d0d9cc2 0x169423c406f800a) (w 0x34fe1f28f949a5b 0x26c44c2871b1119 0x2c0449c89951352 0x5fc14881e48e37))) (q (q (w 0x352628084e48523 0x20ac6afc4a31799 0x121c244866e9b0f 0xb24314843c9b23) (w 0x33426cbc3091e26 0x13ca6ddc993218e 0x13c26e4c44f08a2 0x2422279c4f3098e)) (q (w 0x2db2484c6e50d72 0xa846504dcf9602 0x8dc5324de18886 0x156407f812294cb) (w 0x3fe36084170716 0x48e1a0833b1e45 0x1a121c5c33d1ea5 0xce434246c18cca))))) (q (q (q (q (w 0x18d631a86c09bdf 0xba2360c6631459 0x14ec87d42e98c1a 0xc2c5714a2d9bba) (w 0x2b8e75889c68617 0x33b26ffd1910e61 0x80c41d4ced8826 0xe0018885114a)) (q (w 0x4602704c5672375 0x1ba45b24e0b833a 0x2d0e3778b4296cb 0x2a82486c6b91219) (w 0x1ba461d4aa18cd6 0x30fe2348c3e9877 0x462a708c661224d 0x19ac6c94e198dca))) (q (q (w 0x32be2e48cae9b27 0x28270dc6ef2365 0x443ec40a18cd2 0x387e3318fea8fb3) (w 0x16da3efc22b0fbd 0x2b9c88a45b78452 0x2bce3768af295cf 0x42a1abc5b106ad)) (q (w 0x82c606410b801a 0x27564a189d4981b 0x1ba57dceef15f5 0x46bc5ec406f84e2) (w 0x2a9e5538e9497b3 0x21ba711c1e12239 0x964163486f83fe 0x237637788dc858f)))) (q (q (q (w 0xc2a177c2eb05dd 0x1ba4207430b800a 0x30163768c04881f 0x3fa0afc23d02bd) (w 0x158c0fd40ff876a 0x145405384ed0472 0x35f63778d7c89db 0x70a166c20f0599)) (q (w 0x19847bf41c384ee 0xa1e33482869c57 0x3ea412c5a51049 0x27a40f240fb88f2) (w 0x1da24f4c087062e 0x6345864e31812e 0x2a865508768961b 0x99228ec51d03cd))) (q (q (w 0x3e042b2819b0906 0x1592719c53b226a 0x120c6a34e418286 0x380401991249c8f) (w 0x39360ba888c9c97 0x225c4d08c5b1395 0x173c4e54c5b93b2 0x225c42789a11e52)) (q (w 0x16ac3d245cf93b2 0x45f445ab8b5e 0x16be307860d137a 0x42f23d2c41710fd) (w 0x263a43fc4092016 0x13d43b885f915aa 0x15724c7d209143e 0x5a47d349bd80ae)))))) (q (q (q (q (q (w 0x212a5f4c58f0b12 0x1bac54b4e4f8116 0x39661958e889ca7 0x13f472fc6471a15) (w 0x395c0bf8c7a9cef 0x39ee42284dd132a 0x21aa743d1751271 0x6fa744d0b722ca)) (q (w 0x239c2c541498292 0x21a4097891c837f 0x6ac02c81de91cf 0x41840ec41ab8362) (w 0x268c5f389469d1f 0x3a4e4c988bd139a 0x210a74ac6cb10b9 0x20e441d88511a8a))) (q (q (w 0x22f46a288a49d4b 0x24d275ac8ad1146 0x3b0e455898302fe 0x1c22762c17f1e11) (w 0x421c0f24c07980e 0xd843544ecf9eae 0x39ec49c4ed18a7e 0x39ee45789851352)) (q (w 0x2ea772c0610979 0x247205dc007001a 0x43a42204eff9ee6 0x3ae675c89a29e13) (w 0x31d64c989d318ea 0x10f21f1c3e312b5 0x31c25b3c70f16ce 0x124c2934c718eaa)))) (q (q (q (w 0x26143b789aa8927 0x3c0c63d476f915e 0x22bc4c289ab108a 0x485c2d281b69e2f) (w 0x6de81a9037151a 0x26144d484a71e2d 0xbcc6174f17932a 0xe446904f1d9fb2)) (q (w 0x485c253863c9e47 0x2612793d035151a 0x3cee2d289a906ea 0x3d362718e2d1e05) (w 0x138a7aacc0d10d5 0x20244fc63d113e 0x21a44a781e70742 0x20648e893711ce))) (q (q (w 0x219c7abc3ed0e8d 0x246c7618935129a 0x3d8e8258f0a9d87 0xa4a7b4cbe70ed1) (w 0x25c09681e5202a 0x22ea7b7c7551c46 0x20946b588b71a72 0x229442a88b507da)) (q (w 0x22bc45e8ccb1146 0x3dc65f188ab115a 0x339c3ed83f71edd 0x24ec42f85a514ae) (w 0x24dc49a88c71262 0x22dc194883087ef 0x461a75aceb5114a 0x303443c4f6f8272))))) (q (q (q (q (w 0x3d5448f4f7f925a 0x3e1656987f49eab 0x2ece5638bb32069 0x26327c9c5a51325) (w 0x2b0a7cac8b7012e 0x3e8e3ed879b0866 0x1c327d3cf5712a1 0x44a7d4c9d92112)) (q (w 0x20ac7934fad8272 0x251a7e0c5ef0fa2 0x3f4e574888307fa 0x76220fc6bf083d) (w 0x3e4c4c141ab8356 0x3c3e787894e9f27 0x8f611e807703b5 0x19d433884fd21b1))) (q (q (w 0x3dd47e38dc69fab 0x303e1f68c0e9b8f 0x3a2c28a8ef709d9 0x67c0cd88ca8a2b) (w 0x15545bf88fc9d17 0x254410d884491fb 0x25320c2c185111a 0x250277bc95709fa)) (q (w 0xccc31a4fdf89fa 0x43c0868a388c6b 0x3fae8cc87da9fc3 0x17b42f884f90f4d) (w 0xdbc16e87208f4f 0x10c421782970dfe 0x2d148d480c085bb 0x752060c66308ee)))) (q (q (q (w 0x2e1a23bc3db06f6 0x2e2a2ebc5d71742 0x4241b34fef848a 0x3fce36d86a686cf) (w 0x1c5433e870117b1 0x2f6600086f08e03 0x23f27fec56f1551 0x2492802c62d0cc2)) (q (w 0x249c440883720fe 0x40460008f6ca01b 0x311e1f08c4707b9 0x1261a0804900f9) (w 0x2c8a03ec34314f9 0x3e4443b5015883a 0xe844a7501f92b6 0x83c647502590d2))) (q (q (w 0x24541078836991f 0x40b608181d6a057 0x2472819d0491239 0x14044eb50399b86) (w 0x23fe1c188fe93af 0x21dc4278a75135d 0x25f410b821b043e 0x2dc400050419382)) (q (w 0x225c115884ea08f 0xb5c17c876aa093 0x2dcc011817302de 0x2bfc7348ea70c82) (w 0x1f545678a5f1056 0x34343238e970fa2 0x16e426e883d1096 0x1f4478c84a7108a)))))))) (q (q (q (q (q (q (w 0x212c6868e970eca 0x5be42285b909ba 0xf7c1f0835d01ed 0x15dc7b540f78dda) (w 0x1bb44278ae502de 0x211436680090d96 0x15bc427416f906e 0x5be0b788370d96)) (q (w 0x31520b9c3b51d09 0x39ac27a86830c8a 0xcdc3db830900fe 0x1da442587c90cca) (w 0xad415f8a6b1d4e 0x20e41ab83f302ea 0x5be2d884a702de 0x166a3b5c6ed152d))) (q (q (w 0x32a742ce9b09a2 0x1cdc5278b110372 0x2cec5eb41b98a0a 0x83c4f44b3b87d6) (w 0x256c1d28cc09e33 0x25c7bf43a590ee 0x330645e899312ba 0x264c1128f851e15)) (q (w 0x21e4886892d139a 0x3dfe70890809ed7 0x3a1a7b5cf6b1345 0x21827c2c433144e) (w 0x4136429886b043e 0x3d72827c2171119 0x152a179c37f05e6 0x31241e6437f891e)))) (q (q (q (w 0x152e6ba8b8e891f 0x3e025c7c6c912b5 0x3a2c740895311d2 0x2dda624c53b196a) (w 0xa847b24e818b02 0x220282bccab1d36 0x2bd261ac85d186a 0x162401180510a62)) (q (w 0x297c73584e11d4e 0x2282011c4a7159e 0x129c7d24531a056 0x1bac3728f0ea057) (w 0x27c09d81f49e1f 0x4941c281da8277 0x2eaa82dc00d00da 0x2dca5d5c18d1f1a))) (q (q (w 0xa4a7c6c95716d6 0xb9a830c317010e 0x278c4f542e7a282 0xbc59850659a42) (w 0xbd426a81da9663 0xc6450b42f580f2 0x1c346038422a0d3 0x301e2b886b28847)) (q (w 0x81646582050ff9 0x333e5f68ccf0b11 0x3b8a5c2c2731709 0x225a837ca0f14a2) (w 0x3f342fc50738d92 0x41d68418f449f9b 0x1e04364812d0761 0x9a43ab8a250e46))))) (q (q (q (q (w 0x246a1d8c0f506d2 0x2efc03f80891a2e 0x248c49082c30762 0xc8c09489171186) (w 0x1e3448d4723863a 0x1e243958c4f03ca 0x248c1f68723079a 0xeac09a47238252)) (q (w 0x20c07a83b10e3a 0x1d2c3c181e50796 0x35c43c882c30576 0x24841f687230862) (w 0x345a041c9171186 0x79448d807f1246 0x4a43c8874b189e 0x4d4041842e826b))) (q (q (w 0x70c58d408387da 0x4d63438f6d0c5a 0x199409a86d10eb9 0xc1a0e1c6f30736) (w 0x2b9c547828b196a 0x163c48e86eb0a76 0x1bec37e863b0b3e 0x3f40e1892b0daa)) (q (w 0x4d4004835b01da 0x1d5c49387790cca 0xc8c194839b0e42 0xad415d8369061e) (w 0xf341e58d25085e 0x299c56a8a9b0f22 0x20c0f1874d0e96 0x1da437989211186)))) (q (q (q (w 0x78a041c3ed13d2 0xfb40418fdb0ff6 0x50c0a088048107 0x66c0d08de281fb) (w 0xf8209acf811c66 0x16646eb8e270e0a 0x2b0a0e1c53b0dd6 0x2b1c2f3804b19d6)) (q (w 0x1da44e88e090aaa 0x7e40e78a971aee 0x2ee409e887707c2 0x264403085990b3e) (w 0x14ec375859d096a 0x4d407e819f1e8e 0x1b3400486cb1382 0xa2e54b8b3e839f))) (q (q (w 0x128c3e8882b0c86 0x3d1c0e185fb1396 0x67c2ce81cf0282 0x4d407e853b0dd6) (w 0x1b2c36680091382 0xaee77e8008839f 0x73c2f68e09158d 0x167c5dc81f903fe)) (q (w 0x1bac2ce80610b32 0x4d407e819f0a76 0x1b3400486cb1382 0x62404c81f4839f) (w 0x272c825902a860f 0x28340fe4323928a 0x35dc004435b8282 0x161236ac6cd0763)))))) (q (q (q (q (w 0x1b540d7822f0452 0x391c2b28cc50a6e 0x2400280070906 0x201237ec1cf0d9a) (w 0xe92382c189030e 0x8dc118895b07d6 0x1f442f784ff109e 0x1cf43e68a5f0f36)) (q (w 0x272c25381ff0b4e 0x8c60e790350d96 0x256479487bf1139 0x8ec64f903712b6) (w 0x40ec1188ac71066 0x1bf48cd89450e0a 0x7f40b481fb03fe 0x345c4c886cd0012))) (q (q (w 0x40d436589cb1382 0x2b4c3e646fd839e 0x8e42c7895b16d6 0x375c2ea852f0476) (w 0x1b3400489452096 0x1b2c4e584a703fe 0x17563b481cf206a 0x8e44ad8b6b0a8d)) (q (w 0x3b8c563823b193e 0x1f3452f879b0fa2 0x120c2b2852f0b1e 0x7f40b481fb03fe) (w 0x270468b8991094e 0x27440e790351396 0x1c142ea471d8d96 0xd6c3b4871d2336)))) (q (q (q (w 0x1bf438a86690cc2 0x345c0fe899102d2 0x2704366800903f6 0x1edc89e435b8d96) (w 0x1f248248ac72276 0x163c0d9822f0456 0x272c25384dd0baa 0x19840e790350d96)) (q (w 0x375c29786690ed2 0x175636680090e2a 0x5d4824831b0f51 0x1da482589d10baa) (w 0x129c4a286690cc2 0x73c81a86cb1396 0x1bf65288d208bab 0x2b1c41990372192))) (q (w 0x8bc115895b12b2 0x1b340048897045a 0x7fc09e81cf206a 0x175426e86cb128a) (w 0x71d8282 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619790),(1,864778000343892001),(4,1982578),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,7158178969948368552070),(17,68623728024447678939348061541171216418),(18,8377647825138995449960361045000223),(20,8855419053355559501905),(25,130857051480199),(30,381132867843024945416319464148066944294922),(31,136123914096138966376498872388426949271558),(32,8855148785700870299673),(36,35228761134636006231303454306778448017),(37,279803768724178326555627741209),(55,53199119357152700186869899),(61,774704908217745549),(62,132505111371945),(64,4422040718791808723724159963881486),(65,309517350985362219609727647761),(77,8781492448984833335435),(80,96768768483463),(81,114363102011527),(93,927828394523099279),(95,596756015529632172603612577935),(96,72846193301955953278075019),(102,1957934),(110,66498631664601462463430801),(111,12322780866295170981919),(116,16980336815),(119,29233222134314315883381309761762851770956257607690),(120,6855736721753726293639469788774425),(123,73450656126184428645122202),(124,52174511276858908223245567086349860904),(125,145656971797817566969107077688709546737681),(126,1116980128896860280),(127,626472922631931891616528400535),(133,986401580642394259),(138,309512515282083774287235506190),(142,8117409665079062012051),(145,68915892971991565759291526),(154,1094500068474740886),(155,716156463526002742),(157,5903674260600472608903),(164,5760432126540293277546574053056535),(175,544756488992145071750031548561),(177,8264974608270527529104),(183,477888381105830866381948821520),(185,1121502422638174368),(187,117570471193471488694116358),(189,117570471175457090184601610),(192,1121502421430042769),(193,16643940406),(194,1008911880117420065),(199,8855279414832968810608),(211,619036518643388704525888225426),(213,4462669911486872350414054800654482),(214,8412728724089973891266),(218,1445708812069117983),(219,5111781304273764159881720172371994),(220,8701433523733667265032464413892622),(223,27808651527870649867649038),(225,74962366951660755392610450),(229,981871585487577118),(231,136354139988023),(249,7121159369465101688971),(258,58034195383254618657267743),(280,614066924616289613212409061405),(286,66498484090637877469454481),(290,123708816728209),(301,878307482668359705),(303,873790146729820294),(304,873792345753075846),(305,873796743799586950),(306,124804368777350),(307,13578425000094364835885),(308,14905419600110310195234),(309,873791246241448070),(310,873793445264703622),(311,873797843311214726),(318,107214464712872),(322,1324087979945549830),(323,1139519569255587983),(325,9224489031824999014443),(326,95668787273862),(328,2312459641489936854962547059843086),(329,71946493676246668789299004826024402958),(330,869290946692645017),(332,29319402820896926455676940),(345,279794095989244148338743451662),(347,24181431311148993462222865),(348,2170465435547780508135207559380998),(349,15973703794),(350,10551947467966604615705),(354,9150593983438124146823),(355,262473513392659557448776220682),(358,34155069282441684479819793),(360,95669055742090),(361,102266125508746),(364,1071953479747092526),(366,64475265903537215234865257122017591328),(371,62870562857093628412641416),(372,130304208887976),(375,9335174000421002158253),(376,7674696810111240904840),(377,8744765601171123798112),(378,507612242114560930430376452250),(382,136905372598445),(386,120410415939723),(387,5903674262249538723979),(389,71938761044959085263569035),(401,5030498147992929212796438984491034),(406,12322785372643577421855),(420,16777658414),(422,1080969475564880016),(423,130305081319584),(426,11585118260682304167978),(427,37782879876059936313393181),(428,37783174879836731571675161),(429,9150602961496965234743),(431,9003105606938620502163),(433,102266662445202),(434,133052988022930),(435,133053390676119),(437,137455330025667),(439,114859759342597481028821024),(440,8781677121310782251150),(442,109412398870107956041179215),(447,136128400686889749762659555718424179056646),(451,136904768463029),(453,72845381559633472119963726),(465,96723215802784978410266656),(466,792356585627693820369307140151),(470,87421443252366),(471,195614173428586314130256011281),(472,16174768242),(478,136905573605529),(479,136904567160984),(480,136352328261805),(488,2973983),(489,76473745663674068514472104),(490,9261116808147917725862),(492,71937986137575208193802382),(497,9150593972440189042721),(507,2431061650217814913501919617662676736611188767),(508,67132504457827065467285634022837059613),(509,1008893182312103969),(512,2515266397298923014271456770277404),(519,76473708774696118665044120),(527,9335178534809303949469),(529,626473226745130338876258680988),(533,309519165923766780676683456544),(534,8892357570357997478059),(538,2535600816705977672617048215519264),(557,14499591248083033849922),(569,8043645190835213647905),(570,179225227747334),(571,465521978731857021866966466700),(572,32342344757422828875407377),(582,106113543643278),(583,37783211921946417352228890),(585,8265082710607389057168),(587,62871485144761566481203340),(589,1117024664621293736),(590,435805674616520401644369838214),(592,4624936620792319960538468557439124),(594,2028466290842674116885172300431366),(596,29319845736432572427624479),(597,12765628834200420605963),(598,20771479611373918284407259527203119136),(603,76473745663681218024734920),(604,986391134476787871),(605,71939129979843309844152458),(606,119860593516682),(609,8596691698436079353873),(610,279806791223253364956077490202),(630,1013423729169129617),(633,1071970524526592142),(637,29319845682389374684241934),(646,7637740263871517638790),(647,133605831172277),(648,8412670175645416308881),(650,5111731788788256146312184233951377),(654,279803768244540444497489870862),(655,8892357587952331268290),(657,8892357580805304238225),(660,1080987069898670224),(661,1008923428546789520),(662,1080987069898653840),(664,864777999537848353),(665,1522279351851835410),(668,1094495670428672206),(673,1085463729074946190),(675,11807033183448947097632),(676,614090802156015478950530842768),(677,68917073689725718932742301),(678,34155733428273785071722518),(680,58337460004466084392616056),(681,15973785774),(685,1008911879848673313),(686,465519862336850895076083253388),(701,8412728728487013326993),(702,1121521665232617625),(703,76473745596118426715701408),(712,133055739748507),(717,136905372598448),(725,122407429003680743806222365),(727,1139536614437535858),(729,56825306493165181198278795),(731,87421711753363),(738,9335079443522806939842),(739,8412710713539151020189),(743,5111781304271919697183667032162335),(746,5030629385355564399099249404010551),(747,626471714997582534826827972765),(748,9335079443521531822237),(750,856730677555827131793854660700),(751,9224358432388037197980),(752,1135030266232520860),(753,1585329197751197713),(761,873796744672108682),(766,23757471843),(767,1982691),(768,67706967134359789363265632),(771,16779190318),(788,616566079062971041391935086764),(789,1621361843598065704),(791,16913408201),(794,1121528812326477993),(795,1117024664621220008),(805,27808651491859996669722653),(806,279806791223248854756226211866),(807,106390084321065885076029457),(808,136349642842136),(810,50033081278518),(811,559608745709890800957484433425),(813,138554573168812),(814,131957301805228),(815,96718234826095206831693841),(828,1139548159779283101),(841,4612203982417885093917),(854,100954160811876113608917006),(856,138555176222744),(857,864778000343957537),(859,15053083660431359901748),(864,72846193301955953345216706),(865,1117027414004367540),(866,86446239720617418101612566),(867,1135043461982617780),(871,213863065600054),(873,1121502422235340957),(874,16174768183),(875,5071166967464188801415526418202780),(878,716158662750683281),(894,13023964301730452537376),(896,1130536013192208592),(898,9150301219222755262584),(899,34155069282441135797829663),(901,139104932995265),(904,42041906573280111658934317106854223904),(908,14351864145614343323654),(909,623989487689438337708596133935),(910,5030597186824362436850523004395548),(911,10551893412126692392977),(912,14315123789751604543522),(914,15089733908562725388294),(915,15089887040847405711394),(916,279807093454649707523289243680),(917,3514655),(918,3547451),(919,34156102444244244965359630),(920,1008911880251736097),(921,3318029),(922,63145348290970494991996903881989120026),(923,3514641),(924,3547409),(925,37783396411922195417628704),(926,12765583798203610259485),(927,3449113),(928,3514649),(929,3547417),(930,9298086840439994327101),(931,2398346975798534291481),(932,3547421),(933,3383583),(937,842260552030011537),(938,3547423),(940,616566981956874076480680198176),(941,14056981969858187427872),(943,224308426063926),(944,297140067503942320619312709666),(945,3186983),(946,279806791223248854758038175773),(947,3350823),(948,1425454),(949,16308986031),(950,120410483581133),(951,39881383643377746458808254021031510048),(953,3481903),(955,3547439),(957,614084153543487826521018531953),(958,86447346399161059162128475),(959,3383607),(961,3383611),(962,37781330205429361757511722),(965,36271648728984866989113378),(967,80273610948675),(973,3547457),(974,3187043),(975,1139540462862303419),(976,213859844022278),(977,564563831446265632590063108236),(978,9335178534809304047797),(979,1010265462141132823406800551968),(982,3318087),(983,15052907999152285294598),(984,1013416029702013078),(985,309519165923762285324668370958),(987,3481935),(988,3514703),(990,34458075586179676921987090),(991,11843291631065303212058),(992,3318099),(994,95664692748331),(995,564567458223796535720288551048),(997,3514715),(999,80273610948709),(1003,3023201),(1004,1071953480082743435),(1006,711649014735487006),(1007,8117283551094550700171),(1011,8855364983771751915550),(1013,36271648728982117673140258),(1014,37783101309053563100954672),(1015,86441110935733452277014553),(1016,2974043),(1019,1008911879848984609),(1020,1080944184179867760),(1022,702641815480746012),(1025,1116999922856960055),(1026,1116972981198831736),(1029,2434178864865653355518960026845218),(1030,13577312602188029632529),(1031,80273610948714),(1032,125903880405126),(1033,626473226892776364454813597875),(1034,9334921798841869369497),(1035,436892596644823057),(1037,8781663602815117344928),(1038,27808651518889292021841934),(1040,1878069771338743868),(1041,11585118278274758623261),(1042,589297241801150067164601507900),(1043,4169401053257620783118),(1045,3383659),(1049,16980533486),(1050,19647073926784454924361742),(1059,44131105699797614385815567),(1062,96718677764131256539545629),(1068,684627416971264024),(1069,27808651527886044909617183),(1079,68008977151764571309482017),(1082,869282149592932502),(1086,1026919683100868776),(1087,9334921798841533825192),(1095,810742502202245148),(1098,12765709902292852555850),(1103,32644945174223510810738702),(1113,708174243850270131006313193504),(1116,16980074671),(1119,76471679376098848704438396),(1120,114856808228355402682302542),(1122,7121294494496553648182),(1124,837749804301860922),(1125,864771402066083904),(1126,9224218816401005461676),(1127,9224214307853307166858),(1129,927821796849270862),(1131,981864992377716826),(1132,264948790484262719457119920175),(1133,1008886590141939808),(1134,986401580642582675),(1135,109411771653769707727052827),(1137,34156139261156903793066016),(1139,981868287690530839),(1140,864778549764112448),(1141,1126033512673812693),(1143,24181431311140196295327758),(1144,614090803299848709608302927904),(1145,1135006073687965820),(1147,1094495119531794579),(1148,1139536065151606978),(1150,72846562326920966230835394),(1151,1139548159443673269),(1152,9224462011331243352234),(1153,1130540411842740422),(1154,125359158288584),(1155,626473226929692380496578347213),(1156,9335174031211018813617),(1157,1071970524325077127),(1158,1139547611231699154),(1159,774704907479539853),(1160,777473496135761453006193025051),(1172,9335043413625672417484),(1185,16712081603),(1196,136352327991353),(1205,23879015370781403396653070),(1211,8707854109071897878667),(1212,68917073743775511530954897),(1223,37387782831934017577006319188285014030),(1231,95660800303119),(1238,107212048482320),(1245,344403642784541989143871934271339628847118),(1246,3813538712263482532463274011779211),(1252,27506087995559712257204238),(1255,1292566082363932698),(1258,9224493565665692999853),(1259,13577312604387052888081),(1261,8264925050529462878257),(1262,864786795631353905),(1263,12322934001327489499206),(1264,1026937277300441282),(1265,2629919),(1266,29319845682389375690997777),(1267,12802603372845937917984),(1269,10551947470165694996502),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,1117015867118985368),(1273,125358017364121),(1274,3383599),(1275,1585320400517603359),(1276,2892063),(1277,1589849285690908694),(1278,8855148803293056737310),(1279,4169450602747650113553),(1280,74962256325244460224544966),(1281,133605428519114),(1282,125358554357963),(1283,8781677116362912743566),(1284,76472970792326687528386754),(1285,68916594069877852527411339),(1286,1126033512673271955),(1287,11806425149669892284448),(1288,8855419025868775497821),(1289,2482463),(1290,199018785882147),(1291,4169432588351288246304),(1292,133056477577287),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,11142315338119512449038),(1296,8080547705979137163423),(1297,8965991420966902775942),(1299,11806479192865622130736),(1300,14020088512500382261301),(1301,1130536013192077488),(1302,1094495117921018006),(1303,7708226831593123118503808989888592),(1304,10551974489564368805902),(1305,869296994677686418),(1306,309504657079788838461712367642),(1307,1013416029701980302),(1308,9335178538109382574258),(1309,1013430875927601309),(1310,58337570689430827004280978),(1311,87971600752655),(1312,106692315775975039995224123),(1313,87971601793177),(1314,986394431937814670),(1315,34156139261164601313984526),(1316,932341340871843994),(1317,716150961068228654),(1318,5866722219609307922478),(1319,3514721),(1321,1445708812874547232),(1322,1085473625417785504),(1323,1585335794821455904),(1324,1292586425543950368),(1325,343044507239979073989135101605219794280480),(1326,309521584070549411513952895005),(1327,3383643),(1328,132506722107568),(1329,76472675527300427052908684),(1330,932351236409311377),(1331,3416379),(1332,5050797891779629989605934331822112),(1333,309519165923766794971609792538),(1334,1134987379708313724),(1335,6862904954082770862138),(1336,76169447916704787734986908),(1337,13960339658),(1338,9335079445720152088721),(1339,874044004309795995606527475792),(1340,9335178522163108225184),(1341,1139531116141191322),(1342,132505111232681),(1343,264948488252807814148411097105),(1344,106113543651481),(1345,8264857495984155508782),(1346,878304192523108507),(1347,1008889889078911009),(1348,137453719216323),(1349,66496823744058005826723980),(1350,16644685902),(1351,80273610948662),(1352,589328374592813001318297878667),(1353,869290946961080477),(1354,1139516820342284448),(1355,2048175),(1356,9224358438433606328467),(1357,3416445),(1358,932333094467485835),(1359,9298244511517264969931),(1360,932341891298746414),(1361,14315123807345938333762),(1362,1253482),(1363,76473782525626574523875516),(1364,16644292638),(1365,139104395681967),(1366,788217906391629963),(1367,720663361889706131),(1368,842261101920067731),(1369,137455262802098),(1370,4868332967908058817422556051800094),(1371,1589797059895279630),(1372,7084265876919165763648),(1373,842260551895662682),(1374,788217356300238987),(1375,842269348257251467),(1376,1597590),(1377,16644571200),(1378,9224241334398605303962),(1379,16644833376),(1380,1085473625686343855),(1381,1139547611231699122),(1382,120407261962387),(1383,3383631),(1384,2892111),(1385,130868618297737561342558240),(1386,3416411),(1387,1135044010932404336),(1388,1121528811319795872),(1389,9298028305192797995054),(1390,23878683261842879380979743),(1391,24181431293125797785845777),(1392,1085473624679514269),(1393,109416641616741859366232111),(1394,2048241),(1395,1126020867820241035),(1396,1134992872366907451),(1397,75566645249897852298453165),(1398,19647110820264355939139598),(1399,1121529913448865973),(1400,66196252509633430609363084),(1401,73450656103665879947215002),(1402,21763284487978060213207046),(1403,14508844000472858901004302),(1404,106390084321065885076414496),(1405,1085498366912643248),(1406,72544330835976965502140558),(1407,3481969),(1408,1135030266030686301),(1409,114363101986951),(1410,94905289007684416478355482),(1411,136351858401432),(1412,11806208971939372072977),(1413,76171219038323593962684585),(1414,986375740105891990),(1415,87421711761561),(1416,12987016787981905428497),(1417,5903674262249538633782),(1418,3121515),(1419,720663362091008147),(1420,94904624852840169098043423),(1421,9298244511517264707756),(1422,601707776166438592960796303505),(1423,869282149794267286),(1424,9335178538109181067445),(1425,9150454358654194024600),(1426,69293027771475730904177011535785713690),(1427,138554639777961),(1428,827020116169976890161529176111),(1429,11142315338119445266446),(1430,455615435328185125307208048783),(1431,111225787599529899735916561),(1432,1071971074416238727),(1433,8265127720761850642528),(1434,8781487944834846146698),(1435,137453651910810),(1436,1116976274834137143),(1437,19647221536763092773609498),(1438,8781587041620982112423),(1439,9150422825756194070571),(1440,837705268711596057),(1441,990912328639144095),(1442,8892357580805304344770),(1443,309519165923766777377276010522),(1444,932333094467453063),(1445,14020088509751603503133),(1446,8264857500385557954656),(1447,125358017028243),(1448,120960977428627),(1449,3481963),(1450,32644945066126123295170586),(1451,1139548160517701813),(1452,1071960626908471438),(1453,11585073225236054728730),(1454,896306371543924372040243961903),(1455,3416427),(1456,1139548159443050557),(1457,136355549880497),(1458,1139544860908855483),(1459,7464553207369674281036537576431696),(1460,111230030769548350676860982),(1461,1080969473349263407),(1462,14020088508102268911676),(1463,1126002723126460459),(1464,133605361270938),(1465,13577366650333239574576),(1466,13893189774),(1467,8412728729038447247554),(1468,7084252354570109820987),(1469,14094229639),(1470,113808984039505),(1471,125359158337730),(1472,119860727767244),(1473,120407194755214),(1474,1080969475833340048),(1475,1103507266723184834),(1476,134703866200201),(1477,125359426732226),(1478,115462613680263),(1479,136352327688256),(1480,1121521666641985730),(1481,106115020226720),(1482,10552249208591949676558),(1483,515043509754858294182025461899),(1484,720663361889640587),(1485,66498041301227763498385548),(1486,1013416029701955726),(1487,8818412964777934823578),(1488,123709823721632),(1489,1139548160517701693),(1490,139105000063189),(1491,1585403423309398048),(1492,3579082717203525926944),(1493,986376289995956359),(1494,71939831005660456091738310),(1495,14094508182),(1496,8154384215269987958920),(1497,74962256262188558016839694),(1498,13023883251232220504078),(1499,436899193714614294),(1500,1126020317460406426),(1501,27808651491856696322809878),(1502,18136064199188913963876366),(1504,1013430876196315281),(1505,9224362949183415107788),(1506,11806479192865420607517),(1507,9298244511517264969932),(1508,102258205646891),(1509,4169401060405050687502),(1510,13356005721448725102666),(1511,109413823348873),(1512,91282754655808581957632014),(1513,869298094524833945),(1514,1026944423790395545),(1515,11806208973589243486237),(1516,9298289538166750298298),(1517,869298093920854161),(1518,8855419042361449373723),(1519,3579028655864109285390),(1520,1292583126337929242),(1521,1008911880251703329),(1522,16309403835),(1523,2312459641490674747247342876098591),(1524,856711332602670283501880361034),(1525,14094557334),(1526,12765709902292852490266),(1527,589322330480304826479761670288),(1528,1071971074416271499),(1529,190771777732640),(1530,3579082731498653351962),(1531,8892348570854988439691),(1532,75264524610566624204005472),(1533,1589814654229102662),(1534,3579028681705518579744),(1535,914318695957930123),(1536,3579028655864109285398),(1537,13577312604388730871887),(1538,73449401720558119835222150),(1539,1013415479879106593),(1540,1139516820946149533),(1541,16309428443),(1542,2398324453952106733582),(1543,37782916774043986778521632),(1544,309517654397557380915957006361),(1545,1589839395724034140),(1546,87421510402081),(1547,1589788262728417302),(1548,563003284097794077),(1549,9335178535360402260172),(1550,4169450606599229636688),(1551,1139547611231748280),(1552,1855611147165237296),(1553,34155733216595806089519118),(1554,29319808793396580555415574),(1555,111225344855148633803726895),(1556,1562802403186180128),(1557,87421510336647),(1558,510078447871619864547312492592),(1559,1139547611231781084),(1560,1116972981198831731),(1561,12765561280205473407007),(1562,9187347846793156329496),(1563,76171551124784806201295058),(1564,29319845686895725909377038),(1565,1139513521471742109),(1566,986403780672577675),(1567,1139544312495481045),(1568,3579082717203525926941),(1569,123709354016928),(1570,9224241334399142174874),(1571,619035913036677173053786128527),(1572,8966104013705023971392),(1573,136905372827856),(1574,65893320078456071998587026),(1575,10551893412126692425745),(1576,11806208971389683367961),(1577,123617277192009961460531234),(1578,4612172457219889520669),(1579,8117288055794293702795),(1580,106114483200145),(1581,856730678662685802916865499167),(1582,111225787599529900205940815),(1583,37782510941170765541015584),(1584,136905372590285),(1585,62871263855890825760309384),(1586,544757696257681158551681302668),(1587,1094495670428213395),(1588,7784962898852928110624),(1589,2048207),(1590,8781582533071002132619),(1591,12323893258702270578760),(1592,15975524432610924429343),(1593,1950076232918024206),(1594,827020117424715826828330106894),(1595,626473226486808365650958237870),(1596,626473225859619067144833482926),(1597,24181431311140196295327761),(1598,981886983818403975),(1599,87971601760271),(1600,34155069322960886986653713),(1601,1558330689328922698),(1602,9298280541963283046608),(1603,37783101309053012942479389),(1604,1139540462862344379),(1605,14094090375),(1606,102815008792729),(1607,34155069282443883503108113),(1608,1085498366040080493),(1609,9224245841297908424861),(1610,1860037229746470938),(1611,19647258430245742634549270),(1612,9335178535359059812509),(1613,111225787599529898595065903),(1614,720663361621205127),(1615,123705729687694),(1616,72542670448848202592682128),(1617,1085473625619144864),(1618,13577366650333239771216),(1619,8377254202826782809875593961103402),(1620,1121529911972421813),(1621,136905372745894),(1622,12765709898993713274909),(1623,9335169527061702992077),(1624,109417084915114256768811050),(1625,544757697290793403921059741836),(1626,14094033031),(1627,16617053865335653605904364094353457167),(1628,136902486646953),(1629,2744641),(1630,15168036999),(1631,72544330759410821551489166),(1632,623984046563803188568453939247),(1633,14020088509751939129436),(1634,16175087817),(1635,1085473625686147217),(1636,716158662817660982),(1637,9298167939323516395550),(1638,8265006121920630620221),(1639,258938448297075156150272227596469106655667232725614598),(1640,309519165923789313519569469472),(1641,720663361889706126),(1642,139104530219221),(1643,137455262777557),(1644,130305953980587),(1645,563003284097728541),(1646,1080987064260730976),(1647,68915893012521213693763723),(1648,309520072839559989372977274906),(1649,4612208489316651335712),(1650,594278926303804284251211939887),(1651,37783396411922745173442592),(1652,1950141653927059482),(1653,1139516821147566234),(1654,9335178521612949799069),(1655,3579078213603831447581),(1656,1135043461982617789),(1657,9335174031210213761218),(1658,9224462010780681977995),(1659,76473782525632620965290139),(1660,29319845686869884500394006),(1661,136904365695145),(1662,72846193360509895997669536),(1663,103916332540050),(1664,75564800543957036943392939),(1665,8892357587952868016288),(1666,10588913033502559690766),(1667,869298093987979421),(1668,136904768422005),(1669,37782916796570231252451357),(1670,1080987069696835665),(1671,9335178535360469369037),(1672,133055537864839),(1673,3579028681705518268430),(1674,4169450606599229530144),(1675,125358218330254),(1676,133055538421906),(1677,136904500150466),(1678,1121502421899804825),(1679,1121502422705111193),(1680,11806479192865622130720),(1681,13892804755),(1682,11806479192865622065184),(1683,1139547609687875765),(1684,9224462011331243311274),(1685,130855172120675),(1686,37782879903088132489469969),(1687,136349642924089),(1688,777458686794466667999950790679),(1689,87971601760283),(1690,73450582456301171074187318),(1691,711652314142883979),(1692,616566981956874076480680189984),(1693,10551785325185745502233),(1694,1126030213669077197),(1695,106115220611105),(1696,932347937874485393),(1697,15571108047),(1698,309514329630138468605683433504),(1699,1117024664956977350),(1700,12322933991431280402446),(1701,75566276427611317466275994),(1702,95668787273871),(1703,11879637135),(1704,1860030631871332366),(1705,1288114707726852110),(1706,279803768724178321057532600345),(1707,1071970520297775179),(1708,911199133549191299056666550380),(1709,7711175889568714145814),(1710,34155991763780352463994912),(1711,13356357008817132494946),(1712,589325352868681384936845983882),(1713,14020088505352482938909),(1714,8781677113610308010119),(1715,87971601694855),(1716,309519165923712737481087778833),(1717,4464548965583463874585),(1718,11806479192865420779552),(1719,117269494144196338226946082),(1721,122407096840658888262115334),(1722,8412728729037172129949),(1723,16309428411),(1724,11806208973589042167833),(1725,122105197422654854925770786),(1726,986403780672577695),(1727,98967590600758),(1728,1139531114798727325),(1729,133604555538579),(1730,3579078222949680152605),(1731,15237924904335506759778),(1732,1085463728873529489),(1733,5111523776171343925250159546908719),(1734,8412728728487886078112),(1735,14094557207),(1736,1657386792527667271),(1737,932356186829086859),(1738,1013397337870123150),(1739,5050909319683858780089931485479054),(1740,193528878342176),(1741,1589821252104241226),(1742,3579082731498653696032),(1743,842260551895662646),(1744,1013430876330533009),(1745,869291496448450713),(1746,869287647553724561),(1747,869298094323531929),(1748,1094478076094660755),(1749,8117414157133615882380),(1750,869295895300268189),(1751,869298643206905910),(1752,932325396946477110),(1753,1121529913046163637),(1754,869295894964723857),(1755,106114617524393),(1756,869298644482064438),(1757,41874860429874650600060139498706960416),(1758,226505905635360),(1759,1080950780377014302),(1760,869296444452053046),(1761,10551947455322220896270),(1762,136904230830104),(1763,8265010639266368323617),(1764,130855776837774),(1765,1135039062525976672),(1766,134706416214162),(1767,7707939638875323974224144726057020),(1768,240188176272882659873069162527),(1769,19647258443765338347929626),(1770,873796744135131270),(1771,9224466535823135162514),(1772,8043712770123626700938),(1773,114363102257291),(1774,133605831172274),(1775,1130512370671730834),(1776,72542670448848202525573264),(1777,1094498968963334290),(1778,153824246902122092289668271055942659096593),(1779,9224358440635716550794),(1780,58035339139943329654644769),(1781,981872140075745370),(1782,1071980969417097350),(1783,8892402627796626956433),(1784,32340979549718945017839630),(1785,133606837870803),(1786,73148092629886893682802834),(1787,102815075917971),(1788,5866749245605387747352),(1789,15168299174),(1790,986376289995858059),(1791,626465367804920604102992543777),(1792,124258706899078),(1793,309519165923762277076787503121),(1794,626473226745148367570164220060),(1795,309519165923789295375412863002),(1796,15101165688),(1797,842260551895662620),(1798,1876175),(1799,96718234826095207838384153),(1800,138554639917225),(1801,130857454657702),(1802,986391685037899935),(1803,1139531115805270173),(1804,139104530112690),(1805,990912328303599755),(1806,927828394320977935),(1807,1085495068646301872),(1808,4169401053257889218574),(1809,708167596529302768272017711126),(1810,1121502422637977753),(1811,134156727894235),(1812,1585335794820972573),(1813,1135044011470110894),(1814,12322934001327489499150),(1815,7600923336362504347663),(1816,95662813470735),(1817,8966144565347150454934),(1818,71939498851661743459262606),(1819,837768498281513018),(1820,986391134678106271),(1821,788217906391621767),(1822,986376289995923603),(1823,96768768688270),(1824,115462009774215),(1825,71939498793112749145948328),(1826,6936818043812565958802),(1828,810742502202261534),(1829,8781677124059829756078),(1830,8264843959346414444571),(1831,8855085735304879267855),(1832,7158151948349799022735),(1833,16309248175),(1834,986399381686542483),(1835,8265123242997524987979),(1836,878308042290372783),(1837,1071958978312134825),(1838,87421443252359),(1839,309519165923789306921090285597),(1840,1080977169931051089),(1841,1135026963334570077),(1842,8264857502583775559738),(1843,4206303533759142887458),(1844,12322906976431257542726),(1845,12322906976431257542670),(1846,87971601817747),(1847,8301958174457740894356),(1848,788217355763310608),(1849,96217939001479),(1850,9187505475537685807239),(1851,309519165923789306371334471709),(1852,136354475909272),(1853,4543799555341645211360775161643040),(1854,6936818046562083356826),(1855,1139547611231781052),(1856,8412728729038447198361),(1857,648561780674912271),(1858,136905372573872),(1859,8265006138415116664865),(1860,8264852999535111446559),(1861,8080538682834816122944),(1862,1121502421899878560),(1863,5111711971772808855189187672096916),(1864,37783101309056309732253713),(1865,41875103942605963126540732736473522208),(1866,10201538584),(1867,12987016787981905813536),(1868,67707889381477186628796509),(1869,136905372827824),(1870,1085487370924056752),(1871,10604142622),(1872,16241639454),(1873,9335174027362191507637),(1874,41875103907943641509919635093391147024),(1875,12765628834750780792858),(1876,990912328639144093),(1877,136355549880488),(1878,16108036281),(1879,11585037196439035723823),(1880,13355929156955920621615),(1881,9298140884736309698590),(1882,343044507118220237439298888728319677956126),(1883,76473561164692741804105885),(1884,1135026961186938955),(1885,8302021236950171861131),(1886,1139516820946280621),(1887,1071953480082833547),(1888,7121294485151041167390),(1889,4422075382927551971043691956125727),(1890,104576031409769848825667615),(1891,76171551124784806201368786),(1892,9187347845151808798750),(1893,1071984816164249742),(1894,589318098059168901528709841030),(1895,86446239720617418101612558),(1896,1126033512673534099),(1897,8781492448984833450123),(1898,9224358440632226857098),(1899,1085473625149415478),(1900,1080977166776803382),(1901,869293696008462390),(1902,1026944424931451074),(1903,15099936792),(1904,927828388281180175),(1905,1585329197751590944),(1906,119860593516687),(1907,1121523863517569184),(1908,9150454358653925695640),(1909,9298086833846011830353),(1910,8781717634463827353766),(1911,132507124932784),(1912,37783101309056310537617437),(1913,13356005721448725102634),(1914,7084252339176946802713),(1915,8855365002463449587776),(1916,720663362090942603),(1917,788217906391654539),(1918,16309403867),(1919,12323406939211814060046),(1920,136905574195384),(1921,8265069165717538734161),(1922,58337459954917691727519774),(1923,1116991675178483832),(1924,62266801000137702823960657),(1925,13355924648408021327914),(1926,9298244511517264969869),(1927,9261360005271272529984),(1928,711653963477475462),(1929,589328374592853540312551121064),(1930,9335115474518849102011),(1931,4868332967908058691314065877499930),(1932,2398346971400487780369),(1933,1026944424931246237),(1934,1139547611231649965),(1935,124806650757288),(1936,1026919682631073959),(1937,96718677547955176427749399),(1938,869297544769167533),(1939,13356559721933895991394),(1940,9150566931049000927325),(1941,1026944424797135051),(1942,1121502422705234089),(1943,68727060930614),(1944,309519165923789313519502458912),(1945,1012654900665982928595003260938),(1946,990912328102273181),(1947,1085463728873414798),(1948,869298093987963025),(1949,896336295889135308711490461787),(1950,1026942225169875094),(1951,127555094233223),(1952,8855148803289835233310),(1953,1135044011536949417),(1954,9187577554575019221164),(1955,133605361016971),(1956,87421308977176),(1957,810742502202212376),(1958,827011653689239581708784320526),(1959,98967590600810),(1960,1026919682631098536),(1961,927840490828922958),(1962,67705454140998943064186894),(1963,37781330205429360616488985),(1964,1139516821147631786),(1965,1089996466230231208),(1966,1008905284121591904),(1967,264946977058585753522872246294),(1968,1085495068713140392),(1969,7342846351002860861593948212912207),(1970,1121528813534429352),(1971,16175194158),(1972,3529421553706471058399054065303583),(1973,343040851497828048119232881121294002028591),(1974,2031858),(1975,6789108968389117878408),(1976,41875509635373550751973534051442294814),(1977,12323352832794367016974),(1978,1008893188151312417),(1979,264946673646399610962649014286),(1980,564558995374124356240726499467),(1981,24181431311148993462222862),(1982,225322920576877649162462814225),(1983,9298244505467333542065),(1984,1094500068474699926),(1985,133606300934298),(1986,6490925728341436600939762757861424),(1987,10551803352778528759833),(1988,869298093987979409),(1989,8264974609920868843616),(1990,7464521003396424265348751452274735),(1991,11806425149670160719904),(1992,11806208974138932191257),(1993,9298140911124588765262),(1994,8855364983772758269967),(1995,2398328957001978265617),(1996,96723363592932890121797680),(1997,8855301948225745174700),(1998,109412398870107956040917039),(1999,869298093920878737),(2000,1135044561695826115),(2001,13024518314303406080032),(2002,27808651491857247890653210),(2003,4543735157975533664551676160458777),(2004,619044982046508250460823978104),(2005,1013416029702013070),(2006,7748434236364347834515),(2007,122408351372412926619615298),(2008,27112915043),(2009,1585329197751541792),(2010,1414224295198343194),(2011,1094495670428459155),(2012,788217906391629969),(2013,8892375602898247467175),(2014,87421711687819),(2015,8892353084352368083086),(2016,5030577385826407339218194068537376),(2017,8412728714190879137937),(2018,16779190447),(2019,106115020071065),(2020,1121502422705283232),(2021,15975173134797290864663),(2022,68917073743772762751893657),(2023,1441249191900184608),(2024,309514329630138465305336471574),(2025,1135009371148263485),(2026,911200040096040562996972101680),(2027,75264524628598618993475744),(2028,1139547611231649980),(2029,86742825904327642453377050),(2030,76473561115164140616687776),(2031,8855274878243026100282),(2032,9335178538109382123667),(2033,14020088509750865256508),(2034,75264044999732556069077149),(2035,116010960453811),(2036,1085491220019667089),(2037,13023910258534991126560),(2038,133056477839526),(2039,1026944423119003793),(2040,86441553765684210439553055),(2041,9187573051525080694962),(2042,66497856833787026402869393),(2043,11142189240628413808657),(2044,9298276025712023183453),(2045,851283145185796150),(2046,15100788766),(2047,14206428078128464511811598),(2048,1071953479478657070),(2049,136905372442797),(2050,9187564041576711258306),(2051,871575681714783856259668590624),(2052,10551893420373096783894),(2053,139103590383803),(2054,72541305209597127284932639),(2055,5132068672589708609348208655040669),(2056,136354274689230),(2057,8892357563211104788625),(2058,76473708544979550105477272),(2059,137454323122290),(2060,111230030706451772110012464),(2061,874058210368691508877979942944),(2062,7600923328665922953231),(2063,792356585627693820366824071199),(2064,279807093454708262015361998880),(2065,34156139369260889183739936),(2066,8043645190834743615543),(2067,104576695564622343550132250),(2068,9298140877039728304144),(2070,66497524733845255006347404),(2071,8855419025868774957083),(2072,279803768724178326555694850080),(2073,981886976972283931),(2074,16644784218),(2075,16913465468),(2076,86446239126074097500659726),(2077,16644276252),(2078,1585388571379499040),(2079,309517351944682983435171766286),(2080,9335169459979681013789),(2081,15973810371),(2082,76167713706561583562072155),(2083,1094496219311980698),(2084,9150310227519171952656),(2085,1116994973847191595),(2086,8265006121922442043416),(2087,8264843959344669401113),(2088,15973507246),(2089,166029410197518),(2090,12323352841040704356366),(2091,1121528814205943982),(2092,1080962878159519856),(2093,4462655047742850250367179798225035),(2094,9298244511517264814256),(2095,1135026959979126877),(2096,8782530966338704681682979587874833),(2097,63173938086708093874684044),(2098,309512515282083774287235506198),(2099,9187573054823682474163),(2100,34155991763773754454695968),(2101,8043645193034236928064),(2102,1139547611097333965),(2103,34155733428283682287116320),(2104,8892402627795620307104),(2105,136349911769116),(2106,76473745668177119258583212),(2108,58337533795946528882434106),(2109,32342344752912628957028366),(2114,106115288629401),(2116,9335169500120178032760),(2117,9335178535360402038965),(2118,869298093987930257),(2119,91281500277175285891588110),(2120,1080966172666880043),(2122,7600896314764337471503),(2123,8855364976073895190575),(2124,10551974491763392094230),(2125,136351924568119),(2126,16644522042),(2128,106114214731921),(2129,8855148809893817745441),(2131,869297544030847121),(2132,8855301930079440609313),(2134,711652310518341665),(2135,136355548889143),(2136,16644964464),(2137,981883686357368922),(2138,54408192786748712834834463),(2139,711654513232846881),(2140,9150566947541339070491),(2141,869298093786652817),(2143,810742502202146832),(2144,702645114417979425),(2145,54408008319310178454085665),(2146,1139516820207952017),(2147,9298086840441269624910),(2149,9298239962829606887517),(2150,869293696008462448),(2151,1121502421430018193),(2155,8043708236831480209423),(2157,7600761203479598972961),(2158,76170370100764090078830625),(2159,8855139800492855271457),(2160,114857251103380087652335676),(2161,264946977058585738679398121486),(2163,37782510941167465194053654),(2165,869295894763380881),(2166,16309248207),(2167,8043649714780571410522),(2168,1085473625686122641),(2170,9298285049412207788242),(2171,106394770266998495117058080),(2172,124258304442534),(2174,9298140900131283918875),(2175,1085487370856833169),(2177,5718927555996428787734),(2178,8412584596254762442891),(2179,136355549823183),(2181,34155733428288629485338655),(2182,1135009369000632363),(2183,9224439510927440191642),(2184,5570617367),(2188,16980533489),(2189,279806791223248854757232869407),(2191,626472622245412629400968691862),(2192,9150593983438795243670),(2193,869298094524932263),(2194,125358554341518),(2196,911199131667582832104218394685),(2199,4169432588349073522705),(2200,114856808282398596600119356),(2201,896334482500545495604780195868),(2204,133605360787591),(2205,9150512881256066572303),(2208,97318457401482),(2214,67705712670180088998838368),(2215,869297544030838929),(2218,74960522110598757613805688),(2219,9297870667660967288857),(2221,67706967192906584519057504),(2225,8855446057364291846193),(2227,9150233644879191466009),(2228,76170370064718250629636177),(2231,68917073626668724798070932),(2232,136354542321688),(2235,1932106369059119136),(2236,788217356233130129),(2239,100949475383920686996774982),(2241,36574175444396339576037408),(2242,13614206068893428342816),(2244,106389641527147222668673053),(2246,56825306493165181198278796),(2248,1139531116342124698),(2249,58034269170230913495998497),(2250,58035339135439730027274273),(2251,66497856869826268782346380),(2253,9150427321111833264248),(2254,37783396411922745173434400),(2258,47153494035810483368894497),(2259,1013397337870090382),(2262,7600761188634916790331),(2266,14093967383),(2267,13355924648406880313391),(2268,13087522968),(2271,121510666305743),(2273,37783101309046414865981457),(2275,702645114417717281),(2276,87971601719431),(2277,96217938993297),(2280,932333094467477639),(2282,1121502422235349149),(2283,114852565058373786924490781),(2284,44131105699797613446176793),(2287,1445714861195280458),(2288,8855279415932480438384),(2289,6862837375893064073265),(2294,137455262523578),(2296,8412728729038447321282),(2297,954879131560116373),(2304,1135043456008691771),(2306,623994321104807050901956452378),(2307,104581381537576550012780570),(2308,264946674421302480245042307086),(2309,8458388799046139283530547068370970),(2310,623994323392716799523829579835),(2315,2031722),(2317,12765561280206010277919),(2319,37782879758955350617096239),(2324,1020120928945470868044624134224),(2325,869291496649785497),(2328,8458787380978076171463203540525082),(2329,97020245041686963913449501)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256479487bf1789 0x20cc7d5903712b6 0x6cc0ba8231158e 0x1b3400485d50e3a) (w 0x4f44e581cf206a 0xd6c0f581ff0282 0x126a2eac6cb128a 0x38046ed8ecb17ee)) (q (w 0x126e0a186671a86 0x126c4c88be50ba9 0x24365835b01fa 0x169c025471d8d9a) (w 0x213c8248239158e 0x1c8e0e790350d96 0x1d5e280808b1cd5 0x383c3c88acf0e46))) (q (q (w 0x1b2c4e581cf206a 0x169c4f2472383fe 0x324c563884f2076 0x1c8c561823b046e) (w 0x19a4330876913a2 0x7fc2ea86ed0e3a 0x21dc4be86cd0012 0x126c4c884a7027a)) (q (w 0x1b2c4e5835b01fa 0x351a2eac1cf206a 0x15842b18dd70e2a 0x2b1c10c88f08e3b) (w 0x1c74004475da076 0x2fcc39e471d8d9a 0x20cc5638b010432 0x251438e86611a06)))) (q (q (q (w 0x3be40fc903b2336 0x264400084a70baa 0x50407e88770936 0x241ad8143027a) (w 0x40d44e0897d0d9a 0xd6e36589cb039e 0x2b1c19b81851b79 0x340c3ec8d8914be)) (q (w 0x264400083231d4e 0x25147948b752402 0x466c382806500c6 0x7ec0b4814301fa) (w 0x40d44e0897d03f2 0x40dc36589cb039e 0x1b3400486611066 0x256437e85ec8937))) (q (q (w 0x225c116822912b6 0x7fc36589910462 0x225c11683a48463 0x163439e8643078e) (w 0x1f443cd8a5f1056 0x128c27a85ef0fb6 0x345c5ba84f1027a 0x40d44e0823108fa)) (q (w 0x40dc1ad85fb1396 0x20cc7fc849b03fe 0x73c36680090cc2 0x1b544a242318d96) (w 0x2c92118c6cb0462 0x1e4c0ba878314be 0x2f141fe89450f22 0x256481d8f291aee))))) (q (q (q (q (w 0x8ec64f822f12b6 0x126c0ff8231158e 0x243308833206e 0x272c0e790350d9a) (w 0x1c8c3b442318d96 0xe966358a971322 0x213c70190370dca 0x256c43b89592076)) (q (w 0x8ec64f822f0472 0x73c81a86cd0012 0x1b2c11889d11396 0x21dc36583a4878f) (w 0x1b2c4ad823113a2 0x26440b4864c874b 0x8a468b81fd2076 0x73c81a89c1027a))) (q (q (w 0x1b2c11889d11396 0x126e1e38ac703fe 0x199c3b48a7f1321 0x40ec38b8a970b4e) (w 0xe9411b822d109e 0x40d436680090dca 0x7fc36589cb039e 0x175624d83c7158e)) (q (w 0x3f043e88d8716e9 0x191c81a85050c9e 0x2512326c6cb1396 0xe944ac8c110dda) (w 0x1934427823712b6 0x175481b8ff90c8e 0xf1c563849b10ee 0x73c366800903fe)))) (q (q (q (w 0x27441ad85fb1396 0x20ca1d2c6cb0462 0x40dc59f83c78cd2 0x243658bcd1e16) (w 0x263a24dc4a70d9a 0x1da4427913b0636 0x1b9461f8a9712f2 0x1f2c7538f29206e)) (q (w 0x43ae849b0fe6 0x1944a28b751322 0x3f4382919b10ee 0x7ec0b48143027a) (w 0x8c44e883a503f2 0x1b34004835b0bf6 0x73c81a89c112fa 0xe8a118c6cb1396))) (q (q (w 0xf944ad903b2082 0x1c3c3cd8c891876 0x19143dd8945056a 0x227c73592091ef6) (w 0x25e442785010636 0x26440008769094e 0x25f461f8c6b152e 0x272c0e790351382)) (q (w 0x1b94118807f0d96 0xd6e33686cd0012 0x30ec81d821f2311 0x3224785895b056a) (w 0x2b3c3228b5f0fa2 0x13f4716889f0f6a 0x244c88001094e 0x272c0e790350d9a)))))) (q (q (q (q (q (w 0x2b1c118807f0d96 0x466c60243a386b6 0xe8c05b80b3015a 0x1b2c4be86cd0012) (w 0x360c40243a38462 0xe9605980ad01fa 0x1ed45af828b1e15 0xd6c56383a31c5a)) (q (w 0xe944c884a700fe 0x40d436589cb0462 0x1b3400486e5039e 0x25e454b80bc8517) (w 0x28340fb81ff1766 0x27044be80fd100a 0xe94000899100fe 0x1b940e786cb0462))) (q (q (w 0xa2c2fd8cd50cda 0x3dea1adc6cd0012 0x140418d8a470c72 0x2ac1d1c84f0ed2) (w 0xe8a24dc07f0132 0x126c1ad8cbd013e 0x129c03f828b0bf6 0x2411883a51322)) (q (w 0x40d436589cb0d9a 0x4464858428b839e 0xa2e36680090516 0x8c40198df31969) (w 0xd6e33086cd0012 0x34821d1cff909f5 0x40ec79489452466 0x8bc6bb895b12b2)))) (q (q (q (w 0x2b1c681823b046a 0x1fc4e0897d0746 0xe944c884a70002 0x272c36680090462) (w 0x40dc0e790350d96 0x5a454043a38516 0x89c40e88771586 0x2b1c7fc84ff0446)) (q (w 0x25f41d181ff1a06 0x129c000807f1382 0x2411883a51322 0x40d436589cb0d9a) (w 0x30521d1c28b039e 0x1f445f685ed02d2 0x139c3da8acf15aa 0x3fe429f856508e2))) (q (q (w 0x26456380fd100a 0xd6c1d1884f1fd2 0x2644253800100fe 0x1b340048231074a) (w 0x73c81a86cb1396 0x3b421adc28b206e 0x2d742fd89450dda 0x139c3da8b5f179a)) (q (w 0x201429f856508e2 0x27c04c876901fa 0x2644253807f014a 0x1b340048231074a) (w 0x40dc0e790351396 0x1b2c1ad89d10516 0x3ca40b48b1e8747 0x3b429985890b1e))))) (q (q (q (q (w 0x2c4315880508b2 0x1da43e087e5194a 0x3f456a87ff1586 0xca418d87e10f3a) (w 0x126c3da8acf064e 0x227c7358a470bfa 0x191c1d1884f0a02 0xa2c81b835b13a2)) (q (w 0x1fc1d28991094e 0x73c81a89cb0462 0x1b3400486cb1176 0x7dc0ff80c881fb) (w 0x5a4029884500d6 0x16242c785a50b62 0x115c22c84910a66 0x1ccc3e087e50c56))) (q (q (w 0xa6c16b87e10f3a 0x32945b986410bfa 0x1b343658647179a 0x26a482f8bca80a7) (w 0x2b545af87ff00a6 0x1eec3da8acf0e72 0x3b42b78d0d1e9a 0x1bcc33684dd0b0e)) (q (w 0x2b3c1878c2080a7 0x19a42718e430c3a 0x97c136826b0a02 0x204473882651ca2) (w 0x2b0426e80bd00a6 0x2dcc2b789a880a7 0x1f440ff831b0c9e 0x8b4417406b8ffe)))) (q (q (q (w 0x212464d8f8d02de 0x1ae3ff866d00d6 0x14a064c56f1a19 0xad465e83090156) (w 0x2dcc32085fb061e 0x26a46e58669179a 0x1bcc3ff87b516be 0x138c567806b0ed2)) (q (w 0x15bc26e866d0192 0x2b3c3e881ff15f2 0x137433680c909c6 0x1ae2d28bca80a7) (w 0x1ed456a8d330b19 0x137433680c909c6 0x2a4c7ae41cf80a6 0x254467d8aef0537))) (q (q (w 0x275c2fd862513b6 0x2c0479d8ca516e6 0x32442289a91b96 0x1b3400485870cda) (w 0x73c2b786f309ba 0x1ffc3da8b5f00a6 0x19b406484e3159e 0x14e07e806b09ba)) (q (w 0x73e32289db148d 0x26c43728c2f152e 0x433680c90ade 0x137436680090b0e) (w 0x291c54b89dc874b 0x30bc7ec8645083a 0x2f2c86090dd0dca 0x19b406485771c42))))))) (q (q (q (q (q (q (w 0x137436680090002 0x161c02983a508af 0x161c22b405381fa 0x115e2b789b0874b) (w 0xf1e3668009078e 0x24617856f039d 0x137433680c90d9a 0x41d283c708ae)) (q (w 0x137436680090b0e 0x276c5b989a8839f 0x137433680c90ade 0x2f346958ca4874b) (w 0x15bc2b186691352 0x1ffc3da8b5f074a 0x19b406484e3159e 0x88c00b43a589ba))) (q (q (w 0xf1e0a081431e92 0x14c0e7806b0749 0x297c667405381fa 0x77a035c085159e) (w 0x1aec1158f010702 0x3c341ab8885070e 0x148c15f921f1e3e 0xce41df87691c56)) (q (w 0x250c1a28347067e 0x15a42bb86610c5a 0x13742c38001061e 0x3dfa0e7c6cd0012) (w 0x295c80e90c10da6 0x1fcc3bb8a4f143e 0xafc90f8f0b0fea 0x73c187857709ba)))) (q (q (q (w 0x13fc2f543a58bf6 0x3e144a88f0f1076 0x1fd43f9879b149e 0x1f4403584fa88af) (w 0x252443085eb0446 0x244a88f0f1076 0xfc0a7406b8d9a 0x159413f81290732)) (q (w 0x1fc0428471061a 0x21ac4b384e31cd2 0x1dfc567873f108a 0x2a1c3c8879518be) (w 0x312c27a806b144e 0x181432482b50586 0x18f43218a150c8a 0x1a74780839b08ae))) (q (q (w 0x19847e283370d2a 0x15bc36680091aee 0x17ec253830f0aee 0x1c6c5fc8950807f) (w 0xfc3b4921f074a 0x137436680091aee 0x73c2c3830f0ade 0x6240c3825e807f)) (q (w 0xcdc0fe81fb04aa 0x38ac6a780390ac6 0x73c01f861d0c36 0x15bc330862d1286) (w 0x31444ae403f8aee 0x1e6c5678b2915b6 0x88c2f887db0fa2 0x1ae18788511dd6))))) (q (q (q (q (w 0x1da471585fb1ed5 0x1ac1a3833912ba 0x129c01f88791362 0x15dc2b7866d078a) (w 0x161c00084b7061e 0x15a4366800909ba 0x255201fc35b0ae6 0x1ae4d4855b18be)) (q (w 0x3844577833d1e9d 0x12dc01f89cd00d6 0x15cc2b785870002 0x18b418785690aee) (w 0x1374366800906b6 0x1ae605899a807f 0x1e6419c8a4f200d 0x11cc90f8d250ed2))) (q (q (w 0x42ca042c30f129e 0x2147088aef067a 0x44ca84b71346 0x137401f806b1816) (w 0x15a42bb85730ade 0x1b34004835b0c5a 0x3844577838a807f 0x89462f406b8c5a)) (q (w 0x12dc4c9806b129a 0x219c60588fd1306 0x250c3308989130a 0x15a42bb85730ade) (w 0x346a035c62d061e 0x2164a18c611c1a 0x26240e7ce851a35 0x73a035c94300d6)))) (q (q (q (w 0x1ac01f81cf9dde 0x19843668009010a 0x73a01fc35b1286 0x32aa035c9430cc2) (w 0x25520e7cf211e3e 0x25c56e80811eee 0x330477e8f711d86 0xf14366800917c6)) (q (w 0x2bbc7bf40818ed2 0x15dc2b7830f0102 0x154c47e84b7010a 0x15a431686611286) (w 0x2401f806b0ae6 0x3eec30e40818d9a 0x1ac31686610102 0x186c2af86a68103))) (q (q (w 0x20ec23c894c84ab 0x10cc7cc894f1e1e 0x293c87b435b8dd6 0xd6e375835b0f32) (w 0x25441c5c17f0105 0x26544d889a9108a 0x1a943758f7106b6 0xe6c1bb82551be6)) (q (w 0x73c25b86bb1e02 0xcdc7ba83bf11fa 0x20419c8333065e 0x15cc2bb8569010a) (w 0x18b4035830f0ade 0xf1436680091286 0x40d2040c03f0cc2 0x1b9437590370716)))))) (q (q (q (q (q (w 0x95610786cd0012 0x16645c5859f174d 0x5fc52790351772 0x3494041879902d2) (w 0x83c36589c112fa 0x446481b425584aa 0xcdc427895b04aa 0x22ec36680090672)) (q (w 0xc3c01f86cb0102 0x480478d8d0284ab 0x3df46f881ff1b8e 0xd1c7bf884f010e) (w 0x40d490f817f1586 0x2b9437286eb206e 0x22ec1e287692096 0xc3c4e0897d007e))) (q (q (w 0x20436680091396 0x37cc12a435b8d96 0x1b3400489cb06b6 0x2212ac6cb0102) (w 0x340c563435ba232 0x27044be81ff0422 0x143c81a438b8d96 0x213c783838b1efa)) (q (w 0x2b0c1a38343067a 0x446481b904b0f0a 0x22ec1e286cd0012 0xc3c01f86cb0102) (w 0x3b1a1ccc76904aa 0xe96375853b0b8a 0xe9400085551c95 0x198436680090732)))) (q (q (q (w 0x1b2c04089c112fa 0x2cf21ccc255198a 0x11f46a18dfb0cf6 0xfb481b43a58cc2) (w 0x264462791191fb6 0x83c81a817f074a 0x213c783895b0a1e 0xce4199832f066e)) (q (w 0x1b3400482550732 0xfc36580811176 0xcce1f68fda84ab 0x34b456382471a05) (w 0xccc56189cb0b9e 0x27044be884f189e 0x1b2c45d903502fe 0xe660409037007e))) (q (q (w 0x316c5f68fef158d 0x129c81b89c112fa 0xe9681a86cb1396 0x1fc1ca8fb50611) (w 0x1d543968a1b13d6 0x95433083a50f9a 0x20445d903502fe 0x28d21d2c03f0d96)) (q (w 0xccc4f583950722 0xe941cc439587da 0x225c14a91548733 0x81c5c9844110ee) (w 0x340c56383e3041a 0x27044be88bb03fe 0x20cc1cc42958d96 0x19843668009052a))))) (q (q (q (q (w 0xe9601f808104aa 0x7fc12381b7158d 0x2e4c5708f06836f 0x412c1ab8897036e) (w 0x9541e289cb164e 0x22ec3b4903502fe 0x40dc3658991007e 0xccc50e41b78102)) (q (w 0x22ec0bf8ac707c6 0x340a22bc6cb12b6 0x213c43b84570496 0x256c1f68f190e8e) (w 0x25c88c9037036e 0x244c883a50ed2 0x5fc4e0897d0d9a 0x1b2c04088bb206a))) (q (q (w 0xd46b241b7807e 0x92e6fd8e011a9a 0x144c0948fd1158d 0x19842788d1709ea) (w 0x2044e0803f1176 0x340a1d2c47d0d96 0x295c5638e9d0bee 0x1fc50d874b0fa2)) (q (w 0x40d44e0897d074a 0x95414a86cb1176 0x11ba1d2c03f0102 0x20cc81b445789e6) (w 0x350c318824b074a 0x19843668009036e 0x6de36580811382 0x14ec6f18a0d0b31)))) (q (q (q (w 0x1b3400481b70dd6 0x34f434041b7878a 0x14e45e18613140a 0x19840838d230aca) (w 0x1bac29d85950b32 0x281469e8682874b 0x1bac2ca85391786 0x2b1c7ba8c0088e7)) (q (w 0x2cc47df84f50a2e 0x1594094813f08e6 0xe944028cb50906 0x14ec2cc8ae702d2) (w 0x270445d86610dd6 0xe9636680090d96 0x3dd45d28ff919f1 0x145c33b89f3158e))) (q (q (w 0x13d42848b450a26 0x1b2c4e0897d1176 0xe9481a817f1d3a 0x20445d8255036e) (w 0x1a02239c03f0d96 0x3dd223cc4eb175a 0x142428b8c0113e6 0x387c563847909ea)) (q (w 0x11f45f5812908e6 0x5fc4e0897d0cc2 0x9540db83a5206a 0xfc36580811176) (w 0x11e61c58c7a88e7 0x834248c12f1801 0x2b1c365856b10ee 0x11e442785230a4a)))))))) (q (q (q (q (q (q (q (w 0x5fc4e0897d09ea 0x11cc4c884a71176 0xe9481a86cb1396 0x20401f8255036e) (w 0x126e12a8a6088f3 0x27ac0f482951c61 0x6dc1d2903502fe 0x1b2c04088bb04aa)) (q (w 0x324479341e9807e 0x4a40f4874d16be 0x11e424d86130aca 0x17ec33084731322) (w 0x9540db83a50d96 0x3d8a0f4c081007e 0x272c2fd83c50732 0x6dc1d290350d96))) (q (q (w 0xe66040803f04aa 0x3a742898a57158d 0x2d7c3e883991322 0x40d4365874d0e96) (w 0xfc12a81b7074a 0x240f486e5206e 0x27ca1ccc0810d9a 0x159443b86131456)) (q (w 0x27044be8129025e 0x5fc1cc81e288e7 0x7a423983a5206a 0xfc45d8255036e) (w 0xc8a1ccc6cb0102 0x331c7fc899107ca 0x213c56383e321fe 0x7fc1c582951a06)))) (q (q (q (w 0xf140f486e50732 0x1b3400489c112fa 0x6dc1d2903502fe 0x1b2c04088bb04aa) (w 0x169446c41e9807e 0x148c03e89911f52 0x1da456383e321fe 0xe2c14a8d03109e)) (q (w 0x27044be88bb03fe 0x40d436589cb0bf6 0x20401f8255074a 0x1a7434b85370a5e) (w 0x6dc366800903d2 0x3c9c2918c9080fb 0x1f240448b53109e 0x13742538ec51392))) (q (q (w 0x27044be88bb0cc2 0x40d436589cb0bf6 0xfc12a81b7074a 0x7a429b852f0102) (w 0xa5603e86cd0012 0x13c4251807f1391 0x264423e8b450d82 0x14bc29b807d052a)) (q (w 0x6dc1d2903503d2 0x22ec33086cd0012 0x2044e0897d007e 0x201fc2550d96) (w 0x6de5bf807da37e 0xfc12a866115f5 0xfe365808112fa 0x33fa0f4c53f06bd))))) (q (q (q (q (w 0x1b9448686a30a7e 0x4bc4f542558d72 0xc8e0a08bea852b 0x2dc725869d04ca) (w 0x281c38b80b3015a 0xd7e23e8e0d0cce 0x1fe4407872f1bd5 0xe2e0a0814311a6)) (q (w 0x14a426d834f0cb5 0x4404c80571a36 0x1bac5ec8ee50716 0x7bc03f856f0dca) (w 0x29c40008c56869f 0x1b7c1328bb9024a 0x375c51c8d1b0d76 0x28cc1a791ed0d4a))) (q (q (w 0x15a42bb81ef03e2 0xd3e0a081430ac2 0x222a1c5cef914e1 0xfcc2718891094e) (w 0x2b3c63a8ce31182 0x17b43e98a9b0fa2 0x3c2c65843999602 0x22c42443a5857e)) (q (w 0x11ce86b83a51316 0x17b43e8882b0732 0x2ee423ccd0d1602 0xe2c116823703d6) (w 0x1a9451c86ab0dbe 0x18441328aef06c6 0x375c68d87690bf6 0x15bc8f68a970e2e)))) (q (q (q (w 0xd3c0a081430ac2 0x78407e856906be 0x1b3400483c5007e 0x271c89788488717) (w 0x29a41d2899c8937 0xe9637186250936 0x32841d2822d1cc5 0x9fc31086330dc2)) (q (w 0x1da42398bd118ea 0x1f6c3bb8715078a 0x17c43e8882b159e 0x25dc18643a59a1a) (w 0x9dc577865b0c2a 0x346c1d28cb91522 0x11542fd869504ca 0xd3c0a081430ac6))) (q (q (w 0xf143758bd90e2a 0xfc294838b0dca 0x3f42b4835f0ade 0xe96366800903c2) (w 0xf3224dcff30c35 0xf943b486752122 0x127421f830d061e 0x189431986e10c2a)) (q (w 0x48c037430d878a 0xc3457786211e8a 0x1f6c3ea872d15fe 0x5a403185ed09ea) (w 0x1c40fc8b01172e 0xe9468d82371f7a 0x15bc22a869504ca 0x50c2b185770ae6)))))) (q (q (q (q (q (w 0x15a41af834f0282 0xf1401f81e101fa 0xe2c37586e50e2a 0x224a031c6cd0012) (w 0x3f544e9899d1046 0x1f6c3ea872d15fe 0xcd43698d0d0be2 0xd4c2a88363061e)) (q (w 0x126c31286330dc2 0x1bac031861b1bda 0x1b2c1c587150dca 0xd7c2b7803f078a) (w 0x240f080fd0ad2 0x50c2b185610d9a 0xd8c35340638282 0x18c13d86090c1e))) (q (q (w 0x1b3400485610282 0x16945174063878a 0x271457f8a9b045a 0x16bc3ea87d3111e) (w 0x42cc77184fd0eca 0x26244da89b91c4e 0x9ec13a860f04f2 0x188c019825e80df)) (q (w 0x1a9c351855f0e2a 0x7ec0c4818706c6 0x48e560822d03ee 0x6bc29f810d0d4d) (w 0xc360fb81fb00ba 0x31d427291ad21c1 0x4340fe807f069f 0x1594353847106c6)))) (q (q (q (w 0xfc1e286cd0012 0x2af4136438b9602 0xe960f680331a9a 0x31f40d78a911bd9) (w 0x18cc79083a503fa 0x1a8c38a861b0c46 0x2b0429f855f06c6 0xe9609a8123061a)) (q (w 0x1f4c5678a9b0715 0x4d42b785f10fa2 0x1bc1d2890d0246 0x18c01f856906be) (w 0x240f080fd078a 0xc3411b8d0d0d9a 0x4d42b783c50246 0x3f42b4835f00de))) (q (q (w 0x24031803f03c2 0x191c44841238d9a 0x1be467183f31126 0x1fc0fe8169240e) (w 0x343452f8a9b0732 0x17b411b87d10fa6 0xe2e1e28b0114e2 0x196c26d80d90a51)) (q (w 0x110c77284190392 0x8b40fb81fb087e 0x1aac35c86df0716 0x2b0468d856f0246) (w 0xfc03781350002 0x3f42b4835f00c6 0x48e366800903c2 0xe2e772890f09b5))))) (q (q (q (q (w 0x1ec0d7806509b5 0x1e9203dc38b03fa 0x14a403d865b0dca 0x1b4c0f4830d046e) (w 0x409182770d76 0xf1403781351a36 0x15a41af856f007e 0x18c56081e101fa)) (q (w 0x1c5a037c6cd0012 0x184c30885650d3a 0x11cc758905480f7 0xf143228eed0ed2) (w 0xd3a091c82b159e 0x11cc80041e99602 0x58c68681e900fe 0xbc47844163846e))) (q (q (w 0x1fc0f484f51cc2 0x20ac54d816303f6 0x17b43e887d3159e 0x62405e41639602) (w 0x2a4c62c81f703f6 0x18645e78163045a 0x1b8c7a284710906 0x1b9434e86950aca)) (q (w 0x15dc2b7803f0e2a 0x38cc2fd856906be 0x18c037807b0c12 0x1b3400481e101fa) (w 0x8b403c8b9a817b 0x7a6685913282c7 0x1bdc90589112261 0x31d45e8839303d2)))) (q (q (q (w 0x2b3c4158a9b08e6 0x343423c87770e5a 0x8dc3ed87d10fa6 0x58c5808c4d0bda) (w 0x1a5c0928f451e3a 0x185c2b2852f0a7e 0x2f454b87170ed2 0x346c000807b15de)) (q (w 0x1bc2fd86091c66 0x241af80631582 0x15bc01f83c50d9a 0x78407e85690aee) (w 0xf2c0ba885280c7 0x10bc1c690250742 0x2ba43ed879b0e5a 0xfc580920d0bda))) (q (q (w 0x408c4158ae280df 0x1ee2f68ce50fa2 0x345418c8c2d1305 0x189403d8a1120d6) (w 0x2a5c32283870ed2 0x1ae46178fd90846 0xf14000806f0dca 0x3f42bb856f007e)) (q (w 0x242fd806303c2 0x14fc191407b8d9a 0x449405980ad04ca 0x67c13240bd8c12) (w 0x4d45dc81430282 0x7a630486eb0a76 0xc361b18cff232d 0x1f4404584a31aa1))))))) (q (q (q (q (q (q (w 0x17c47528a5b00d2 0x2dac1f2842505ca 0x7743b481ef1a1a 0x49454b8e8f0fbe) (w 0x28e435286ab0d76 0x18c2bb856f007e 0x1cc0c4830d0ac2 0x40a0814304ca)) (q (w 0x182468d81e900f6 0x3f42b480bd08aa 0xf14366800903c2 0x11cc271908e861b) (w 0xc8e3b484a316d6 0x10941728b5900d2 0x1a61e2812503ba 0x25dc26d83090645))) (q (q (w 0x9cc13b865b06a2 0x1ddc567882b00d2 0x7bc2f887db0fa2 0x3ef463285291a1a) (w 0x62418687150dca 0x50c0a0826500e6 0x15dc2b7803f078a 0x403d85fb00c6)) (q (w 0x11543048d1b03d2 0x78407e8569017a 0x1f42034c6cd0012 0x3b942f884db0246) (w 0x7f41a685291a1a 0x1cc0c48abd1f7a 0x11c4241861904ca 0x1c54372869d0aca)))) (q (q (q (w 0x17ec031856f007e 0x346c0f4800100f6 0x15a405e84550c12 0x1b3400481e101fa) (w 0xe3c7cc412380d2 0x20ac2398bd1143e 0x1f6c3e8879b0eee 0xf146868b6b0be2)) (q (w 0x8ac18341ef807e 0x3ac433989c6860f 0x1f54322882b15fe 0x7bc2f88c2f0fa2) (w 0x1da41838d0d16d6 0x15bc01f8189157a 0x403d85fb00c6 0x11543048d1b03d2))) (q (q (w 0x78407e8569017a 0xc3603486cd0012 0x34345b5901b0be1 0x1b8c157803b013e) (w 0xf943b486330512 0x107c54b86451e3e 0xfc6178f1d1fb2 0x403d80630ade)) (q (w 0x11543048d1b03d2 0x78407e8569017a 0x120c2b286970246 0x24034830d04ca) (w 0x8ac64e403b8d9a 0xec54b876903de 0x18c2b7812304ca 0xc34034807b0bf6))))) (q (q (q (q (w 0x346c0f48569017a 0x78407e84550c12 0x7ba01dc6cd0012 0x17ec031856f0dba) (w 0x346c0f4807b030e 0x15a405e84550c12 0x1a401d81e101fa 0x4062091c6cd0012)) (q (w 0x1f543cd8aff085e 0x34345b585f10fb6 0x40c1cd81d70456 0x307c32284d907ca) (w 0x1b946178fd91472 0x18c2b7803f0246 0x7a403d81870002 0x2f422a86091a36))) (q (q (w 0x184c0f080fd0ad2 0x1a401d853f0aca 0x210203dc6cd0012 0x2634433894d0cbe) (w 0x1f443cd8acf09ca 0x29468685f10fb6 0x1ec3b48b3500fe 0x159423886190c2e)) (q (w 0x1a4186803b0a7e 0xf143668009017a 0x15a42bb856f007e 0xee03181e101fa) (w 0x10cc4e9832910a1 0x35a441640699a42 0xe84439887910e2 0x253a034c03f00d2)))) (q (q (q (w 0x25544a681351cd2 0x61c037407b92a6 0x15dc2b781fd1706 0x3f401d890d00c6) (w 0x14fc0a08beb03c2 0x1ea081c6cd0012 0x1f443cd8acf00d2 0x29468685f10fb6)) (q (w 0x24345f584710206 0x2429f81410aca 0x15dc2b7803f0d9a 0xec03181e101fa) (w 0x2fb446f882480f7 0x25344a78647094e 0x1a44ab895d12aa 0x1f443cd8a5f1056))) (q (q (w 0xfc68685f10fb6 0x383405b91248207 0x4d612a8fd88247 0x232c53683ed1049) (w 0x234c3fc880f11ae 0x4d403781031f7a 0x1ec6f181230002 0x1b340048669197a)) (q (w 0x15dc2b7803f078a 0x18c0f080fd0ad2 0x12b4465407b8076 0x1fe43e7878f101e) (w 0x158c58b810394da 0x8ac7de91c91bda 0x61c81686a883df 0x346c08180770a7e)))))) (q (q (q (q (q (w 0x47b47de91c9077e 0x1bc11581ef0e2a 0xf1436680090002 0x3f42bb856f007e) (w 0x1da401d806303c2 0x50476a406f80f6 0x14ec6f1819b001a 0x199c72541038dd6)) (q (w 0x4d403741ef9c1a 0x15a403d81ef0002 0x78407e803b0206 0x1be3668009078a) (w 0x1a44ae8f8d12a9 0x1f6c3ea879b15fe 0x4d40378d0d0be2 0x1da408181ef0002))) (q (q (w 0x24031803b00f6 0x15bc01f83c50d9a 0x78407e85690aee 0x31648678f5c8077) (w 0x2544034c6d300c7 0x21143fa879b1c1e 0x26c438d91c316ba 0x7bc4c28001026a)) (q (w 0xfc4d585690ed2 0x26544d4857710d6 0x1b3400483c50206 0x78407e856f0076) (w 0x3ef476681fa80df 0xa6a03dc0a50456 0x35a44a886d3045a 0x223403d8d0d108a)))) (q (q (q (w 0x4d44d88dcb18aa 0x33ec09180011cae 0x26540378669197a 0xf1436680090206) (w 0x25a401f89ab0ad2 0x78407e856f1352 0x20cc4d8406f8076 0xc3c5ac8d0684ab)) (q (w 0x19bc34a86251e8a 0x35a44a88a9716e6 0x3434422805300fe 0x2f3441587ff130a) (w 0x191c62a888d0bf6 0x395c4ca803f1356 0x7a44d48569017a 0x25a44d38d1b00de))) (q (q (w 0x1b34004866904aa 0xec0f080fd0ade 0x8ac8e4807a8537 0x191c62a888d0536) (w 0xfc4d5866904aa 0x26a42b480bd1cae 0x346c03781e9132a 0x1b340048969134e)) (q (w 0x78407e856f0076 0x1c6c034884480f7 0xf1412a88332386 0x2112034c9851352) (w 0x1bcc8e1871b00c6 0x18e4c289a9078a 0x26c435c8f1d1e89 0x1a43088aef00c6))))) (q (q (q (q (w 0x1fd43cd8e0f12a2 0x1ec3b482bf0c86 0x2f40f480011cae 0x244d4806f0bf6) (w 0xfc4d585690d9a 0x269c68d857710d6 0x3f42b7803b12d2 0x383422b403b83c2)) (q (w 0x129c029406388fa 0x1be1168ef880d3 0x3bcc1aa825d1ccd 0x202439686cd057e) (w 0x4a03dc7ff1056 0x10d2009c4150832 0x247a14dc92b1a5e 0x8e47dc430d8ade))) (q (q (w 0xf6401c8dde8647 0xc0c50c84e48073 0x2a4c71b430380fe 0x7f41168c7c869b) (w 0x39b21a7c14303f6 0x4a40fe4351845a 0x240c274852686bf 0x275437685ff0932)) (q (w 0x124a1c5c2c90a86 0x1bb42ff861b09d2 0x2c1c119823f188e 0x10142a180d70716) (w 0x13441648ca31e4a 0x199433f86851636 0xe2e3b58f6c81af 0x1bcc2c380d70c5a)))) (q (q (q (w 0x328c1588e4281af 0x199477784431726 0x96412e863e871b 0xe663138de484bb) (w 0x2c421d2c23703f1 0x7521ecc31b156e 0x101c878441f8702 0x10d6059834e8847)) (q (w 0x3cd222bc18d161d 0x167c61c44738b9a 0x11e62ce85990946 0x128c3e8903d0b29) (w 0x5a40f288ef0e96 0xcdc06b449388f2 0x12de3738c6a81af 0x1c7a274c56f1d55))) (q (q (w 0x199c70944eb8412 0x109680184248a53 0x21da2a1c9bd03f1 0x156e2b785519d2a) (w 0x1f34341879b1f9d 0x31540ba858d0c8a 0x2c6a2d7c3ed0b62 0x199419b905d1dd2)) (q (w 0x30623280c08b9f 0x1bb4232c6cd0011 0x2dc423245d5952e 0x18568f880008c27) (w 0x168e2d085a31545 0x216230ccbfb0bd5 0x18767de91c91cda 0x4132313d05b0fbd))))))))) (q (q (q (q (q (q (q (q (w 0x21ac85684290c3a 0x346a214c1ff150e 0x377400446318b96 0x19268678f4a8c73) (w 0x21840ff8fc90aa1 0x42d422045518852 0x154459181ff219e 0x21840ff861d10aa)) (q (w 0x19422a8c86b0852 0x106420a8f4b219e 0x10a4430885d0aa2 0x216403086128aa3) (w 0x2eac5668a45031a 0x218442e85511eea 0x21622a8c1ff0852 0x43046fe91c9159a))) (q (q (w 0x21ac0ff8551216e 0x21cc27e85ea8aa3 0x3a9c52f87d1007e 0x21745ba886710e2) (w 0x2ffc43588690b4e 0x7e40ce885f02d2 0x184e8e488590132 0x2172326c4a710e1)) (q (w 0x193440e465f807e 0x219c32f887309fa 0x7ec0ba807f014e 0x184c6fb814110be) (w 0x7fc42990b70b4e 0x184e2a8886910d6 0x246a326c55b10d5 0x264232fc8370112)))) (q (q (q (w 0x23d2336c84f0112 0x246c48f891d14fe 0x26ba337c925106e 0x19d645d884f0422) (w 0x17462e8851f1fc9 0x156a33bc6ed0011 0x348a0467b825e 0x1b762e085988d03)) (q (w 0x18b47158aef0bfd 0x198c28984ee8dc3 0x1aa6354800889df 0x233237bc8330011) (w 0x92a37cc6e90812 0x24f2125c2f70aa6 0x34047ac4553a016 0x1c7648480088e0b))) (q (q (w 0x422a382c6e90e09 0x2e2a391c6e50d7e 0x4617472f9782 0x11041c6905c8e67) (w 0x1a8e3518008871b 0x1ce648d8edb1d05 0x3684235846d0bc9 0x44471c45158a2a)) (q (w 0x43823aec6ef1bce 0x10a443047458e8a 0x1de611188588ed7 0x1dfe27580891a09) (w 0x1e06418820b1059 0x1e04110820f10a9 0x1e0603f8114841f 0x1e0e27f8a590e3d))))) (q (q (q (q (w 0x1e16859833b21ad 0xbec3c6c393079d 0x2d743fa87770e5a 0x3be453688d302d2) (w 0x8b4736834f03f2 0xafc1e2807f148a 0x22c1a088388f1f 0x102420d89351c6e)) (q (w 0x1fc2468b228f2b 0x1a041b2479d8f2a 0x242407e46819a52 0x1ce40ce8ceb085a) (w 0x10b60f087950aa6 0x2d947ec869b223d 0x38541f0800103d6 0x8cc11d842d2282))) (q (q (w 0x1ba438286811066 0x21fa0f5c2f70f2a 0x7ac70e833b0682 0x22c11b883883d7) (w 0x7ae0f58935212a 0x22c41c90bb20f1 0xf863ca8935212a 0x429c177879d1c39)) (q (w 0xf8421f82a910fe 0x234a0f5c79503d6 0x6746b382ef908e 0x119403f80f70332) (w 0x23343768f5a87c3 0xbdc1f090bb10fa 0x17e44d343e18e72 0x2bfc5b984f509fa)))) (q (q (q (w 0x17942d8858d0f92 0x9e40b4818b111e 0x129c4e2846d08d6 0x1e1485f90cd03f2) (w 0x26244da8a210116 0xc3c1f0827912da 0x3eac7ae43e180fe 0x29ac3f6816909fa)) (q (w 0xf94203888f0b62 0x8dc03f830f07c2 0x23cc7a78f53219a 0x10b61a087850676) (w 0x38dc62a878f111d 0xc3c3c284a7085a 0x3d3c3238f530e72 0xcec1a088f3219a))) (q (q (w 0x2bfc26f8b72885b 0x2c141f9878716aa 0x7e40b481a11c6e 0x191c2168a45111e) (w 0x8dc03f830f1e9e 0xd044798f53219a 0x42fc724842d8676 0x7ac7a9808b012e)) (q (w 0x393c4c641eb878a 0x3246dd898488cb 0xf8464981ff0476 0x1194138830f0dda) (w 0x8c436680091212 0x387403f82770e72 0x258419e82eb0676 0xa0417d43e19316)))))) (q (q (q (q (q (w 0xafc404807b0eee 0x1ec0648b7280f7 0x262c4c983e1126a 0x242423282d5061e) (w 0x1ce411886cd0012 0xcec70e807f04ee 0x20ba17dc33d05d6 0x1bb43c28c9302de)) (q (w 0x2dcc03d88391c2a 0x20fc42488510192 0x2448482fb0116 0x1fc18782310d9a) (w 0xbac17182d504e2 0x119470e82770e72 0x264a03dc33b067a 0x2614433898b1d22))) (q (q (w 0x15dc60f84651082 0xaa41a183410ade 0x1a920b7c30f055a 0x1dc20a81df06f6) (w 0x167c375853b0486 0x38a42f689831112 0x1b4c455423194ae 0xb5643390db041a)) (q (w 0x264c4038a4f0461 0x261416a87231faa 0x13a468d834b131a 0x2bbc2bb8f010c4a) (w 0x5bc7a983b50d76 0xbdc4b08989151a 0x332a0b7c07b061e 0x22d2118c88b0da6)))) (q (q (q (w 0x2f0a16ad0951f3a 0x17ec37582d503d2 0x8c429d850f1952 0x167c2f485b90b4a) (w 0x86436988988463 0x15dc1188879117a 0x201c4158a4f0bd6 0x13f47ea8a170ffe)) (q (w 0x8c65778625012e 0x250416ad0df0075 0x8dc21f84030aee 0x8c445b89270da6) (w 0x1ec18782f70696 0xed4139816f012e 0x8c6577862d0e46 0x40dc4408e071225))) (q (q (w 0x485c8588cc91b3e 0xd1c8e481690e46 0x2aa441b823703f2 0x22c03f823101fa) (w 0x40d2118c16f012e 0x37f481b8b470b62 0x485c85888811226 0x3fbc6cf8a8f0e46)) (q (w 0x20dc0b48143068e 0x8ec5ce8a371232 0x2b1c07e8aa91f56 0x2ccc38d42e384f6) (w 0x7e421f91c90806 0x13a445786d3046e 0x2bbc1398723076a 0xb8c577862d0696))))) (q (q (q (q (w 0x1fc17b82730462 0x5bc04b808b00f6 0xd042b78f5c8463 0x15bc42242eb80f6) (w 0x25c07e808b05d6 0xbae118873902de 0x2a6c2f88d3f0df5 0x191c4038801149e)) (q (w 0x2124355885116e6 0x1b8c60f8e6108ca 0x42fc15682a90686 0x3f4045807b061e) (w 0x8c439c816f012e 0x4d421642ad85d6 0x7ac72481030002 0x3f415683411e3e))) (q (q (w 0x5bc04b82310e72 0x86450b407b80f6 0x2e5c27484f5123e 0xe1c02c8625093e) (w 0x10fc42e8107151e 0x249c0fc91c903f6 0xd1c11b848d1102 0xed441b8ea11b5a)) (q (w 0x1ce4045809704e6 0x247b686cd1236 0x1ee03f830f00f6 0x220b7c53b0011) (w 0xd7400441eb8dd6 0xab635d80088463 0x22175c6bf0011 0x1a9400442fb8d42)))) (q (q (q (w 0xd7635380088697 0x221f0c6870d85 0x1a1c2ff442d9446 0x11b634c800888cb) (w 0x22274c69f0011 0x1a54004453b8d3a 0x163634b80088aa7 0x221b2c68706c9)) (q (w 0x1ae400445ff8dca 0x1a5635e80088d03 0x2229bc5370011 0x14fc00445418a82) (w 0x1a5e34386f08a7f 0x221b0c3610011 0x30dc004469996e2 0x1a765f280088d37))) (q (q (w 0x2234fcc2f0011 0x23ac00446a1987e 0x1a9e67980088d4b 0x2235cc8f70011) (w 0x319c00446bb99ae 0x1afe6f180088d7b 0x22287c50f0011 0x1a1c6fa46c39b66)) (q (w 0x1bae3438cf48dcb 0x1642376cd350011 0x36a400445918d0e 0x1c1656580088de3) (w 0x2239cce270011 0x3e8400447859cfe 0x1e3e3438f428f0f 0x223cacc1f0011))))))) (q (q (q (q (q (q (w 0x375c004479d9952 0x1ea67a380088f4b 0x223dfcf830011 0x3f6400447c19f02) (w 0x1f2e7db80088f93 0x223e7d11f0011 0x386400447d9a0ce 0x1fb63438cae8fc3)) (q (w 0x223fdc6871a21 0x1a1c7b64807941a 0x600080089023 0x2229cc5390011) (w 0x2bcc004481d9406 0x20be8f680089047 0x3fb2419cc050011 0x1a1c48048478d0e))) (q (q (w 0x21663438d2890a7 0x22447c90d0011 0x1a1c6e6436b86d6 0x227658e80089133) (w 0x2244fcaef0011 0x1a1c68c48c19ca6 0x237e516800891b3 0x22475cab30011)) (q (w 0x3f8400448f19e3a 0xd9e343836691ef 0x221e9c3d30011 0x3dc00448fda08e) (w 0x6de0db800881ef 0x2209ac1350011 0x40c004407d80fa 0x126e24d80088207)))) (q (q (q (w 0x2205ec0bd0011 0x95400449019816 0xc0e343830284ab 0x22343d0f50011) (w 0x70c00441e983d2 0x242662480088387 0x22486d1390011 0x1854004490fa1da)) (q (w 0x1c8e39180088c2b 0x22399c7330011 0x3a042bd400985c6 0x244600a8d1a85c7) (w 0x252604083b11271 0x31540ff8e6d1119 0x19dc6e589390076 0x19a454b86f704aa))) (q (q (w 0x2c41a749539292 0x25b61168efa92b7 0x50c00380390e2d 0xe3201cc6690162) (w 0x3f121c6c665066e 0x3c4c82e82a707aa 0xf5633283371dde 0x149a4bbc2711615)) (q (w 0x13446cb8499016e 0x3bbc342867f0b9e 0xe3411982370476 0x19941ea8ac912ee) (w 0x18b44084499866e 0x2b244bb88230932 0x199419b8eef07aa 0x1bac3ae43d59556))))) (q (q (q (q (w 0x126625c86ef0dca 0x2a3a25cc677152d 0xe45568df70baa 0x19fe2448e688b9f) (w 0x1f448118acf0046 0x249449685ef0c8e 0x247c48d891d124e 0x1a1636689171186)) (q (w 0x8b40ff84991602 0x15bc2e782371a1a 0x12e41ea88b90716 0x8dc23e8afc8717) (w 0x2dc3358a491f56 0x367a1c5c3d50716 0xf561c580390d9a 0x1c8c361878704dd))) (q (q (w 0x38fa24cc67704ca 0x2b0435481f107ae 0x126413284531cb2 0x6741ea86771f8a) (w 0xf5e01c838b0332 0x29b435585b119c1 0x841318f590d46 0x19dc7e291e107ae)) (q (w 0x203c28688d307aa 0x6747058abb04ca 0xe41c581690332 0xe42ea8d9e8043) (w 0xf560b78de68717 0x15640e68385024d 0x1bc429f811302b6 0x44e0a08df706c2)))) (q (q (q (w 0x2202093c4fb0619 0x16942d8891f045e 0x249448e84a7024e 0x2a5c45c86ef125a) (w 0x292c03f81ff1022 0x7f4052883705ee 0x5041c581130716 0xe42ea8a8f1bee)) (q (w 0x1d645b689268073 0x16943c9829b1536 0x2474496891f0862 0x4f42ea8915124a) (w 0x19dc55681ff157e 0x1bbc1c580210dd2 0x2a5c38a8ed3061e 0x15bc49541278072))) (q (q (w 0x2474496888114ba 0x49c6ca86cd122a 0x1ba433b8aad03fe 0x3b4c18786ef0042) (w 0x2ac54b87150716 0x3c0440840ab8072 0x3b4c0108323170a 0x2a5c33b88990e2a)) (q (w 0xf6c0068e4506ee 0xe416780ab07ca 0x3ec48d41278716 0x3ef45c2883717ee) (w 0x247c1fe85a51102 0x2454492891d125a 0x841e289171186 0x1ba43778aad03fe)))))) (q (q (q (q (q (w 0x19dc23287151da6 0x2ac1f28e45152e 0xe4167800d0716 0x2a5c33b86cd024e) (w 0x16c41f987348043 0x1b2c704403982ea 0x17fc3d240ab88be 0x49e715881081f7)) (q (w 0x76a0adc52f1d89 0x17fa0d8cdab0362 0x736373891d0d9a 0x10a214dc6591d6d) (w 0xa6c44042cf844a 0x47248a6429b9afe 0xdde27e8bfc8647 0x13f45fe86cd0ca9))) (q (q (w 0x246a1c2c9271236 0xe2e492892722fe 0x184c10c86cd1101 0xf5e2f485ff2182) (w 0x17fc1edc5771021 0x472454743d787ae 0x228441b8e6d1f7a 0x7fc214c20d0446)) (q (w 0x17fc61a88108933 0xf5c24c841d0366 0x397409b8b1287af 0x20dc44084999f7a) (w 0x89c167821f07f6 0x17a40ff83d7122a 0x10747fa8dc087af 0x66c6458a8e8ab3)))) (q (q (q (w 0xe122e7c591033e 0x159410c84711896 0x2dfc2c8857710ba 0x2464491846f09aa) (w 0x20442e7891d0aaa 0x60a1c2c881123e 0x322c66445cf8ade 0xe162c885cf070a)) (q (w 0xe142c8c5731021 0x3bcc15a8852870b 0x173e35586891ab2 0x475c66183e5122a) (w 0x249c492864716da 0x178449686ef1896 0x246468d84d516fe 0x2bfc3e8882b1246))) (q (q (w 0x17b43e98a9b0faa 0x22042bb885d0432 0x19662b7891f0b3e 0x2a5c6ae899f1e15) (w 0x8c6ce84890d1e 0x24941c58f73094e 0x20ac56789171186 0x246c27e85ed0fa2)) (q (w 0x312c011ca73124e 0x19642e486e9123a 0x1354264891f0432 0x15dc68d856f10ba) (w 0x248c48c8b7f0b3e 0x247232cc8111102 0x2846568a8f16a2 0x20dc3458a5f0136))))) (q (q (q (q (w 0xc3c1948ce30fa2 0xff466d85b91c52 0x220433488b9125a 0x22842bb8e890cb2) (w 0x20442b7891f0042 0xff42dc87588143 0x1a2c45c892c8d17 0x3a2444080a1124e)) (q (w 0x247c01088a10aee 0x2162050c8110ade 0x32246938f2d05d2 0x10f2174c6e90812) (w 0x5cc1da824f066a 0x1bbc03f90388dcb 0xb241958aeb0612 0x1d546dc86e51afe))) (q (q (w 0x38a43ed86690f1e 0x28448a82e9125a 0x3a2432c88811232 0x247c01088a10aee) (w 0x3222050c8110ade 0x1b96374840918ee 0x2d441b286e918f1 0x248c48c8d1b1a4e)) (q (w 0x1c44539891a8dd7 0x13442658703124e 0xa2442346f18ca6 0x1bc438486db0906) (w 0x245437584111afe 0x386c1b28a8f0dca 0x15bc48f876916a2 0x246468d8d270dd2)))) (q (q (q (w 0x3a1449342899246 0x24545d48f8f061e 0x1f6c3cd83e50812 0x132c01143658bda) (w 0xd943cf865309a2 0x1ba4144891d0b4e 0x346c05087690cb2 0x247c10c89231232)) (q (w 0x22042bb885d0ade 0x1a241ba891a8047 0x24942328cc303de 0x191c2e78cc28513) (w 0xa2448e86ef124a 0xa263b4884d122a 0x3a1448a86e11dad 0x346c05089270d16))) (q (q (w 0x8c49689231232 0x21742b7891f0432 0x36e21b2c8810aee 0x213414489150f1e) (w 0x20ac57f8a9b06ca 0x1f443ea87d30f36 0x24b42dc8e290fb6 0x217448f82190046)) (q (w 0x22042bb85690ade 0x2452011c0a10ed2 0x85410b88371782 0x8e01188108143) (w 0x1194144c65320ad 0x246a1b2c92d1022 0x5a45278a7b1dc6 0x33bc6e98799123a)))))))) (q (q (q (w 0xd9449383191f1e 0x244c44083eb043e 0x1da40118bc9125a 0xdd62b7881086cb) (w 0xd961b285cf923e 0x22042d380e91239 0x5ac0a490988cb3 0x246c3b281cc8293)) (q (w 0x5244508123152e 0x1d24742842f124e 0x1f6c187879b0eaa 0x217432c85ed1882) (w 0xfac10f88110aee 0x11a401189131102 0x24b41b285cf124a 0x248c68d88108293))) (q (q (w 0x5c416341cd9232 0xf2c18c831f16da 0x249c3968a9b0792 0x1f6c3e986af0d1a) (w 0x38a467182970d16 0x16e460c8cdb1022 0x22041f58921043e 0x7340a480231226)) (w 0x1498b9e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666289266),(1,864778000343892001),(4,41209982822573691260624227613397991440),(7,1026919682631073931),(9,8412584596254762442899),(11,657604719695413264),(16,12550791327),(17,102814807121974),(18,8377647825138995449960361045000223),(20,8855419053355559501905),(25,130857051480199),(28,940939013525403961419945697309),(29,87415134281760),(30,381132867843024945416319464148066944294922),(31,16173719607),(32,8855148785700870299673),(36,35228761134636006231303454306778448017),(37,279803768724178326555627741209),(41,3225259687867441854286529409826830),(49,8781605056019625951374),(52,3225259687868032204142832422993934),(53,16712081584),(55,869282149794168971),(61,927847637989056527),(62,121510666305650),(64,136905371377719),(65,309517350985362219609727647761),(66,16712081615),(77,8781492448984833335435),(80,68010194843982935919665177),(81,114363102011527),(85,15101091895),(93,927828394523099279),(94,1022433677538484338),(95,596756015529632172603612577935),(96,8892357578055988297867),(100,1121528262436192337),(102,1957934),(107,72846045642423973819949147),(110,66498631664601462463430801),(111,12322780866295170981919),(116,16980336815),(119,29233222134314315883381309761762851770956257607690),(120,6855736721753726293639469788774425),(123,68915893008025859866706034),(124,52174511276858908223245567086349860904),(125,9335070430274023211122),(126,16643448862),(127,626472922631931891616528400535),(129,1017933924792524914),(133,986401580642394259),(137,842260551828660338),(138,309512515282083774287235506190),(142,8117409665079062012051),(145,116562125512863),(147,1135039612416540787),(154,9335174021863827783794),(155,716156463526002742),(157,5903674260600472608903),(164,85769625018422),(173,104579868404599722252656671),(175,544756488992145071750031548561),(177,66498484113164672034906260),(183,14698569842),(185,1121502422638174368),(187,117570471193471488694116358),(189,117570471175457090184601610),(192,1121502421430042769),(193,16643940406),(194,1008911880117420065),(199,8855279414832968810608),(211,619036518643388704525888225426),(213,4462669911486872350414054800654482),(214,8412728724089973891266),(216,4462669911486872350414054800588938),(218,1445708812069117983),(219,1026942225706664050),(220,8701433523733667265032464413892622),(223,27808651527870649867649038),(225,74961739730810112767574130),(229,981871585487577118),(230,13691150390),(231,9187564041573959565480),(244,1022437525694963826),(245,16846119026),(247,124259042713774),(249,7121159369465101688971),(258,58034195383254618657267743),(263,711652313672458273),(280,102816485367922),(286,66498484090637877469454481),(290,123708816728209),(293,1071980970021027887),(298,1071979864938922080),(301,878307482668359705),(302,199018853261347),(303,873790146729820294),(304,873792345753075846),(305,873796743799586950),(306,124804368777350),(307,13578425000094364835885),(308,14905419600110310195234),(309,873791246241448070),(310,873793445264703622),(311,873797843311214726),(318,107214464712872),(322,1324087979945549830),(323,1139519569255587983),(324,9335174030110567801006),(325,139104865214519),(326,95668787273862),(328,2312459641489936854962547059843086),(329,71946493676246668789299004826024402958),(330,86441553675610017862246425),(332,29319402820896926455676940),(333,5132053806427871709509329403428892),(342,136905640812658),(345,279794095989244148338743451662),(347,24181431311148993462222865),(348,2170465435547780508135207559380998),(349,15973703794),(350,10551947467966604615705),(354,9150593983438124146823),(358,34155069282441684479819793),(359,1008889885924794401),(360,95669055742090),(361,102266125508746),(362,594259279414380973181175816247),(364,1071953479747092526),(366,64475265903537215234865257122017591328),(369,8412728727937257513105),(371,62870562857093628412641416),(372,76473745560072036101251187),(373,139104664068210),(375,62265066808017147323080719),(376,7674696810111240904840),(377,8744765601171123798112),(378,507612242114560930430376452250),(381,1126034062429536370),(382,136905372598445),(385,827014070471107282775518609487),(386,120410415939723),(387,716158662482206859),(389,71938761044959085263569035),(390,16710893622),(401,67705749572681483053834336),(406,12322785372643577421855),(409,86745039536134485736423450),(420,16777658414),(421,1126034061355532402),(422,477901076856384955207629643834),(423,8043649713130699866247),(424,106113543676051),(426,11585118260682304167978),(427,37782879876059936313393181),(428,37783174879836731571675161),(429,16980516978),(430,1099002567986659442),(431,87421510336535),(432,102816350888050),(433,102266662445202),(435,102266595106931),(437,137455329632370),(439,114859759342597481028821024),(440,8781677121310782251150),(442,1843315),(443,4169401053257889529888),(447,136128400686889749762659555718424179056646),(450,66800752308424193208115254),(451,136904768463029),(453,100954161302771772332490806),(454,9298244486775233175712),(458,309512515282083773737479692314),(460,1349348909589096857882681025443643410027397137),(465,136350113341495),(466,869282149592866958),(470,87421443252366),(471,195614173428586314130256011281),(472,16174768242),(478,136905573605529),(479,136904567160984),(480,136352328261805),(483,5866744738157469376545),(488,2973983),(489,76473745596093685287944306),(490,9224358438433203503218),(491,1139548700944023585),(492,279803768724034196522601160718),(493,1253491),(496,1117027411990839411),(497,9150593972440189042721),(507,2431061650217814913501919617662676736611188767),(508,67132504457827065467285634022837059613),(509,1008893182312103969),(512,2515266397298923014271456770277404),(519,76473708774696118665044120),(527,56826339632434347766923404),(529,1085473625619013777),(530,76171514199743421360849076),(532,5903665222058491781145),(533,309519165923766780676683456544),(534,7158178972145177116786),(538,8043712767375585828999),(555,120407194837145),(557,14499591248083033849922),(562,1859699),(566,134705409581170),(569,1139531115805499549),(570,179225227747334),(571,465521978731857021866966466700),(572,5071144682124412166383102473797646),(582,106113543643278),(583,37783211921946417352228890),(584,29319402852422124786892825),(585,5071144682122309160996953009676302),(587,62871485144761566481203340),(588,5903674262249740050486),(589,75264413939118729667690610),(590,435805674616520401644369838214),(592,4624936620792319960538468557439124),(594,2028466290842674116885172300431366),(596,29319845736432572427624479),(597,12765628834200420605963),(598,20771479611373918284407259527203119136),(603,16980336847),(604,12550791282),(605,71939129979843309844152458),(606,119860593516682),(609,8596691698436079353873),(610,279806791223253364956077490202),(628,124808731189362),(629,10551893411576533925905),(630,1013423729169129617),(631,1085491219147604110),(633,1071970524526592142),(637,29319845682389374684241934),(646,7637740263871517638790),(647,124259512262770),(648,8412670175645416308881),(650,5111724359031994358284917390147729),(654,279803768244540444497489870862),(655,8892357587952331268290),(657,8892357580805304238225),(660,15570952358),(661,1008923428546789520),(662,1080987069898653840),(664,864777999537848353),(665,1522279351851835410),(667,14295916658),(668,990912328840626290),(669,138003944726642),(671,14161174642),(672,120410684416114),(673,3813538712263556332951467646402699),(675,11807033183448947097632),(676,614090802156015478950530842768),(677,68917073689725718932742301),(678,34155733428273785071722518),(680,1008926723255050264),(681,138005152817266),(684,42041297974711541735055382238167441462),(685,15100739608),(686,465519862336850895076083253388),(701,8412728728487013326993),(702,1121521665232617625),(703,76473745596118426715701408),(710,134705409843314),(712,1646707),(717,136905372598448),(721,117269494288334069109948482),(725,122407429003680743806222365),(727,40047821101527098401009962182148096029),(729,56825306493165181198278795),(731,87421711753363),(738,9335079443522806939842),(739,8412710713539151020189),(744,616566985757479887344309108893),(746,12550791223),(747,626471714997582534826827972765),(748,9335079443521531822237),(750,856730677555827131793854660700),(751,9224358432388037197980),(752,1135030266232520860),(753,1585329197751197713),(761,873796744672108682),(766,23757471843),(767,16980598898),(768,67706967134359789363265632),(771,16779190318),(777,8264843990136363687960),(778,68917073748277462696476786),(780,3579082725451138416710),(782,5903674262249672941592),(787,4462655047742924050855373231497355),(788,616566079062971041391935086764),(789,1621361843598065704),(791,16913408201),(792,9187505490933130477725),(794,1121528812326477993),(795,1117024664621220008),(796,124259512238194),(804,616552476876518354750654259224),(805,27808651491859996669722653),(806,10201333784),(807,106390084321065885076029457),(808,136349642842136),(810,50033081278518),(811,559608745709890800957484433425),(813,138554573168812),(814,131957301805228),(815,927820691699654671),(822,9150512881256066441231),(823,554663031657861624319338528800),(826,9150593953747551846433),(827,16845856882),(828,1139548159779283101),(829,1013393482733314071),(831,100949254013981303954333769),(832,139104933027954),(834,5111761499046967536006781383344160),(835,9298285049411066806386),(841,4612203982417885093917),(842,139104664330354),(843,1135045109437907059),(844,120410080493682),(845,76171551124775459412918386),(846,15973441650),(847,1139547610761887858),(848,1139542662221308018),(849,1126034062429274226),(850,1126024166489366642),(851,9335174022963272368242),(852,1126024165750882418),(854,100954160811876113608917006),(856,138555176222744),(857,864778000343957537),(859,15053083660431359901748),(860,986399381619105906),(861,137454121820274),(862,990912325082046578),(863,1017933924792418418),(864,72846193301955953345216706),(865,1121520564580032626),(866,86446239720617418101612566),(867,1135043461982617780),(871,213863065600054),(873,1121502422235340957),(874,16174768183),(875,5071166967464188801415526418202780),(878,9335178524913632428186),(880,9298280541960933908654),(886,68312389324379838768627766),(891,16980492402),(892,9334921798841399623852),(894,13023964301730452537376),(896,1130536013192208592),(898,1139547610090455154),(899,34155069282441135797829663),(901,139104932995265),(908,14351864145614343323654),(909,623989487689438337708596133935),(910,9335174029558261620850),(911,10551893412126692392977),(912,14315123789751604543522),(913,1139542660073562226),(914,15089733908562725388294),(915,15089887040847405711394),(916,279807093454649707523289243680),(917,3514655),(918,3547451),(919,8412728728487013654673),(920,1008911880251736097),(921,9335174027361251868786),(923,3514641),(924,134155586986098),(925,37783396411922195417628704),(926,12765583798203610259485),(927,3449113),(928,3514649),(929,3547417),(930,940910601038889713233245618241),(931,2398346975798534291481),(932,3547421),(933,3383583),(937,842260552030011537),(938,3547423),(939,100949475383917387656323089),(940,616566981956874076480680198176),(941,14056981969858187427872),(943,224308426063926),(944,297140067503942320619312709666),(945,3186983),(946,279806791223248854758038175773),(947,3350823),(948,1425454),(949,1008911879848075288),(950,120410483581133),(951,39881383643377746458808254021031510048),(953,3481903),(955,3547439),(956,45944568216195854193926161),(957,614084153543487826521018531953),(958,86447346399161059162128475),(959,264946674421302464850335809553),(960,354088633525081903613127950367),(961,29319845682366284872990737),(962,1139547610761625714),(963,1135044561695432818),(965,36271648728984866989113378),(966,11584821020907001929754),(967,1135044008248418419),(970,1139547610493157490),(973,3547457),(974,1121511768487010418),(975,1139540462862303419),(976,213859844022278),(977,564563831446265632590063108236),(979,1010265462141132823406800551968),(980,120407999996018),(982,3318087),(983,15052907999152285294598),(984,1013416029702013078),(985,309519165923762285324668370958),(987,3481935),(988,3514703),(990,34458075586179676921987090),(991,128107802738802),(992,1026941121899708530),(994,95664692748331),(995,564567458223796535720288551048),(996,1139547609687883890),(997,990912327095312498),(999,626472622097771115116407996530),(1003,3023201),(1004,9187555033825217503346),(1006,711649014735487006),(1007,8117283551094550700171),(1008,139102516559986),(1011,8855364983771751915550),(1013,36271648728982117673140258),(1014,9335169526510470668403),(1015,86441110935733452277014553),(1016,2974043),(1019,1008911879848984609),(1020,1080944184179867760),(1021,119856365101171),(1022,702641815480746012),(1025,1116999922856960055),(1026,1116972981198831736),(1027,1126024162059640946),(1029,2434178864865653355518960026845218),(1030,13577312602188029632529),(1031,80273610948714),(1032,2031731),(1033,626473226892776364454813597875),(1034,9334921798841869369497),(1035,436892596644823057),(1037,8781663602815117344928),(1038,120960977551474),(1040,1878069771338743868),(1042,589297241801150067164601507900),(1043,4169401053257620783118),(1045,3383659),(1047,137452041224306),(1049,58639802117304089165480050),(1050,19647073926784454924361742),(1069,27808651527886044909617183),(1079,68008977151764571309482017),(1082,869282149592932502),(1086,1026919683100868776),(1087,9334921798841533825192),(1095,1139547610090717298),(1098,12765709902292852555850),(1102,564568668109040515661255811186),(1103,1121523863517569138),(1113,708174243850270131006313193504),(1116,16980074671),(1119,76471679376098848704438396),(1120,14698274930),(1122,7121294494496553648182),(1124,837749804301860922),(1125,864771402066083904),(1126,9224218816401005461676),(1127,9224214307853307166858),(1129,927821796849270862),(1131,981864992377716826),(1132,119860928594035),(1133,1008886590141939808),(1134,986401580642582675),(1135,986386186137419890),(1137,34156139261156903793066016),(1139,981868287690530839),(1140,864778549764112448),(1141,137454322860146),(1143,24181431311140196295327758),(1144,1139547609687761010),(1145,1135006073687965820),(1147,9335178538103476478066),(1148,1139536065151606978),(1150,995408780903792754),(1151,1139548159443673269),(1152,16175030386),(1153,1130540411842740422),(1154,125359158288584),(1155,626473226929692380496578347213),(1156,8080538682834010652736),(1157,1071970524325077127),(1158,120406120915058),(1159,14698537074),(1160,136904500150419),(1172,9335043413625672417484),(1185,16712081603),(1188,9187564039370506502199),(1193,41376765061883798493374957470695899191),(1196,136352327991353),(1197,8043649713131773747335),(1205,23879015370781403396653070),(1206,869290946021531787),(1212,68917073743775511530954897),(1223,37387782831934017577006319188285014030),(1238,107212048482320),(1245,344403642784541989143871934271339628847118),(1252,27506087995559712257204238),(1255,1292566082363932698),(1259,13577312604387052888081),(1263,12322934001327489499206),(1264,1026937277300441282),(1265,2629919),(1266,29319845682389375690997777),(1267,12802603372845937917984),(1269,10551947470165694996502),(1270,1292568830941724704),(1271,8264979067335235330075),(1272,1117015867118985368),(1273,125358017364121),(1274,3383599),(1275,1585320400517603359),(1276,2892063),(1277,1589849285690908694),(1278,8855148803293056737310),(1279,4169450602747650113553),(1280,74962256325244460224544966),(1282,125358554357963),(1283,8781677116362912743566),(1284,76472970792326687528386754),(1285,68916594069877852527411339),(1287,11806425149669892284448),(1288,8855419025868775497821),(1289,2482463),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,11142315338119512449038),(1296,8080547705979137163423),(1300,14020088512500382261301),(1303,7708226831593123118503808989888592),(1304,10551974489564368805902),(1305,869296994677686418),(1309,1013430875927601309),(1310,58337570689430827004280978),(1311,87971600752655),(1312,106692315775975039995224123),(1313,87971601793177),(1314,986394431937814670),(1318,5866722219609307922478),(1319,3514721),(1321,1445708812874547232),(1322,1085473625417785504),(1323,1585335794821455904),(1324,1292586425543950368),(1327,3383643),(1329,76472675527300427052908684),(1330,932351236409311377),(1331,3416379),(1333,309519165923766794971609792538),(1334,1134987379708313724),(1335,6862904954082770862138),(1336,76169447916704787734986908),(1337,13960339658),(1338,9335079445720152088721),(1339,874044004309795995606527475792),(1340,9335178522163108225184),(1342,132505111232681),(1345,8264857495984155508782),(1346,878304192523108507),(1348,137453719216323),(1349,66496823744058005826723980),(1350,16644685902),(1351,80273610948662),(1353,869290946961080477),(1354,1139516820342284448),(1355,2048175),(1356,9224358438433606328467),(1357,3416445),(1358,932333094467485835),(1359,9298244511517264969931),(1360,932341891298746414),(1362,1253482),(1363,76473782525626574523875516),(1364,16644292638),(1365,139104395681967),(1367,720663361889706131),(1368,842261101920067731),(1370,4868332967908058817422556051800094),(1372,7084265876919165763648),(1376,1597590),(1377,16644571200),(1378,9224241334398605303962),(1379,16644833376),(1382,120407261962387),(1383,3383631),(1384,2892111),(1385,130868618297737561342558240),(1386,3416411),(1387,1135044010932404336),(1388,1121528811319795872),(1390,23878683261842879380979743),(1391,24181431293125797785845777),(1392,1085473624679514269),(1394,2048241),(1395,1126020867820241035),(1398,19647110820264355939139598),(1400,66196252509633430609363084),(1402,21763284487978060213207046),(1403,14508844000472858901004302),(1404,106390084321065885076414496),(1406,72544330835976965502140558),(1407,3481969),(1408,1135030266030686301),(1409,114363101986951),(1411,136351858401432),(1412,11806208971939372072977),(1414,986375740105891990),(1415,87421711761561),(1417,5903674262249538633782),(1418,3121515),(1420,94904624852840169098043423),(1424,9335178538109181067445),(1425,9150454358654194024600),(1428,827020116169976890161529176111),(1429,11142315338119445266446),(1430,455615435328185125307208048783),(1431,111225787599529899735916561),(1432,1071971074416238727),(1433,8265127720761850642528),(1434,8781487944834846146698),(1435,137453651910810),(1436,1116976274834137143),(1437,19647221536763092773609498),(1440,837705268711596057),(1441,990912328639144095),(1442,8892357580805304344770),(1443,309519165923766777377276010522),(1444,932333094467453063),(1445,14020088509751603503133),(1446,8264857500385557954656),(1447,125358017028243),(1451,1139548160517701813),(1453,11585073225236054728730),(1454,896306371543924372040243961903),(1455,3416427),(1456,1139548159443050557),(1457,136355549880497),(1458,1139544860908855483),(1459,7464553207369674281036537576431696),(1460,111230030769548350676860982),(1461,1080969473349263407),(1462,14020088508102268911676),(1463,1126002723126460459),(1465,13577366650333239574576),(1466,13893189774),(1467,8412728729038447247554),(1468,7084252354570109820987),(1469,14094229639),(1470,113808984039505),(1471,125359158337730),(1472,119860727767244),(1475,1103507266723184834),(1476,134703866200201),(1477,125359426732226),(1478,115462613680263),(1479,136352327688256),(1480,1121521666641985730),(1481,106115020226720),(1482,10552249208591949676558),(1484,720663361889640587),(1487,8818412964777934823578),(1488,123709823721632),(1489,1139548160517701693),(1492,3579082717203525926944),(1493,986376289995956359),(1495,14094508182),(1496,8154384215269987958920),(1498,13023883251232220504078),(1499,436899193714614294),(1500,1126020317460406426),(1501,27808651491856696322809878),(1502,18136064199188913963876366),(1504,1013430876196315281),(1505,9224362949183415107788),(1507,9298244511517264969932),(1508,102258205646891),(1509,4169401060405050687502),(1510,13356005721448725102666),(1513,869298094524833945),(1514,1026944423790395545),(1515,11806208973589243486237),(1517,869298093920854161),(1518,8855419042361449373723),(1519,3579028655864109285390),(1520,1292583126337929242),(1521,1008911880251703329),(1523,2312459641490674747247342876098591),(1524,856711332602670283501880361034),(1525,14094557334),(1526,12765709902292852490266),(1527,589322330480304826479761670288),(1528,1071971074416271499),(1530,3579082731498653351962),(1534,3579028681705518579744),(1536,3579028655864109285398),(1537,13577312604388730871887),(1539,1013415479879106593),(1540,1139516820946149533),(1542,2398324453952106733582),(1543,37782916774043986778521632),(1545,1589839395724034140),(1547,1589788262728417302),(1548,563003284097794077),(1549,9335178535360402260172),(1550,4169450606599229636688),(1553,34155733216595806089519118),(1554,29319808793396580555415574),(1555,111225344855148633803726895),(1556,1562802403186180128),(1557,87421510336647),(1560,1116972981198831731),(1561,12765561280205473407007),(1562,9187347846793156329496),(1565,1139513521471742109),(1566,986403780672577675),(1569,123709354016928),(1570,9224241334399142174874),(1573,136905372827856),(1575,10551893412126692425745),(1577,123617277192009961460531234),(1578,4612172457219889520669),(1579,8117288055794293702795),(1580,106114483200145),(1582,111225787599529900205940815),(1583,37782510941170765541015584),(1584,136905372590285),(1585,62871263855890825760309384),(1586,544757696257681158551681302668),(1588,7784962898852928110624),(1589,2048207),(1590,8781582533071002132619),(1591,12323893258702270578760),(1592,15975524432610924429343),(1593,1950076232918024206),(1594,827020117424715826828330106894),(1599,87971601760271),(1600,34155069322960886986653713),(1601,1558330689328922698),(1602,9298280541963283046608),(1603,37783101309053012942479389),(1604,1139540462862344379),(1605,14094090375),(1606,102815008792729),(1607,34155069282443883503108113),(1609,9224245841297908424861),(1610,1860037229746470938),(1611,19647258430245742634549270),(1612,9335178535359059812509),(1613,111225787599529898595065903),(1618,13577366650333239771216),(1619,8377254202826782809875593961103402),(1621,136905372745894),(1624,109417084915114256768811050),(1625,544757697290793403921059741836),(1626,14094033031),(1627,16617053865335653605904364094353457167),(1628,136902486646953),(1629,2744641),(1630,15168036999),(1631,72544330759410821551489166),(1633,14020088509751939129436),(1635,1085473625686147217),(1636,716158662817660982),(1637,9298167939323516395550),(1638,8265006121920630620221),(1640,309519165923789313519569469472),(1641,720663361889706126),(1644,130305953980587),(1645,563003284097728541),(1646,1080987064260730976),(1647,68915893012521213693763723),(1649,4612208489316651335712),(1651,37783396411922745173442592),(1652,1950141653927059482),(1653,1139516821147566234),(1654,9335178521612949799069),(1656,1135043461982617789),(1659,76473782525632620965290139),(1660,29319845686869884500394006),(1661,136904365695145),(1662,72846193360509895997669536),(1663,103916332540050),(1665,8892357587952868016288),(1667,869298093987979421),(1668,136904768422005),(1670,1080987069696835665),(1671,9335178535360469369037),(1673,3579028681705518268430),(1674,4169450606599229530144),(1675,125358218330254),(1677,136904500150466),(1678,1121502421899804825),(1679,1121502422705111193),(1680,11806479192865622130720),(1681,13892804755),(1682,11806479192865622065184),(1683,1139547609687875765),(1686,37782879903088132489469969),(1687,136349642924089),(1688,777458686794466667999950790679),(1689,87971601760283),(1691,711652314142883979),(1692,616566981956874076480680189984),(1693,10551785325185745502233),(1694,1126030213669077197),(1696,932347937874485393),(1697,15571108047),(1698,309514329630138468605683433504),(1699,1117024664956977350),(1700,12322933991431280402446),(1701,75566276427611317466275994),(1705,1288114707726852110),(1706,279803768724178321057532600345),(1707,1071970520297775179),(1708,911199133549191299056666550380),(1709,7711175889568714145814),(1711,13356357008817132494946),(1712,589325352868681384936845983882),(1713,14020088505352482938909),(1716,309519165923712737481087778833),(1717,4464548965583463874585),(1718,11806479192865420779552),(1719,117269494144196338226946082),(1721,122407096840658888262115334),(1722,8412728729037172129949),(1724,11806208973589042167833),(1725,122105197422654854925770786),(1726,986403780672577695),(1727,98967590600758),(1728,1139531114798727325),(1730,3579078222949680152605),(1732,1085463728873529489),(1733,5111523776171343925250159546908719),(1734,8412728728487886078112),(1735,14094557207),(1736,1657386792527667271),(1737,932356186829086859),(1738,1013397337870123150),(1740,193528878342176),(1741,1589821252104241226),(1742,3579082731498653696032),(1745,869291496448450713),(1746,869287647553724561),(1747,869298094323531929),(1750,869295895300268189),(1751,869298643206905910),(1752,932325396946477110),(1754,869295894964723857),(1755,106114617524393),(1759,1080950780377014302),(1760,869296444452053046),(1761,10551947455322220896270),(1762,136904230830104),(1764,130855776837774),(1765,1135039062525976672),(1767,7707939638875323974224144726057020),(1768,240188176272882659873069162527),(1769,19647258443765338347929626),(1770,873796744135131270),(1772,8043712770123626700938),(1776,72542670448848202525573264),(1780,58035339139943329654644769),(1782,1071980969417097350),(1783,8892402627796626956433),(1787,102815075917971),(1788,5866749245605387747352),(1789,15168299174),(1790,986376289995858059),(1791,626465367804920604102992543777),(1792,124258706899078),(1794,626473226745148367570164220060),(1796,15101165688),(1798,1876175),(1799,96718234826095207838384153),(1800,138554639917225),(1802,986391685037899935),(1803,1139531115805270173),(1806,927828394320977935),(1808,4169401053257889218574),(1809,708167596529302768272017711126),(1810,1121502422637977753),(1812,1585335794820972573),(1813,1135044011470110894),(1814,12322934001327489499150),(1815,7600923336362504347663),(1818,71939498851661743459262606),(1819,837768498281513018),(1820,986391134678106271),(1821,788217906391621767),(1822,986376289995923603),(1824,115462009774215),(1825,71939498793112749145948328),(1826,6936818043812565958802),(1829,8781677124059829756078),(1830,8264843959346414444571),(1834,986399381686542483),(1835,8265123242997524987979),(1837,1071958978312134825),(1838,87421443252359),(1839,309519165923789306921090285597),(1840,1080977169931051089),(1841,1135026963334570077),(1842,8264857502583775559738),(1845,12322906976431257542670),(1846,87971601817747),(1847,8301958174457740894356),(1849,96217939001479),(1850,9187505475537685807239),(1851,309519165923789306371334471709),(1852,136354475909272),(1853,4543799555341645211360775161643040),(1854,6936818046562083356826),(1858,136905372573872),(1859,8265006138415116664865),(1860,8264852999535111446559),(1861,8080538682834816122944),(1862,1121502421899878560),(1863,5111711971772808855189187672096916),(1865,41875103942605963126540732736473522208),(1867,12987016787981905813536),(1868,67707889381477186628796509),(1869,136905372827824),(1870,1085487370924056752),(1871,10604142622),(1873,9335174027362191507637),(1875,12765628834750780792858),(1876,990912328639144093),(1878,16108036281),(1879,11585037196439035723823),(1880,13355929156955920621615),(1881,9298140884736309698590),(1882,343044507118220237439298888728319677956126),(1884,1135026961186938955),(1885,8302021236950171861131),(1886,1139516820946280621),(1887,1071953480082833547),(1888,7121294485151041167390),(1890,104576031409769848825667615),(1892,9187347845151808798750),(1895,86446239720617418101612558),(1899,1085473625149415478),(1900,1080977166776803382),(1901,869293696008462390),(1902,1026944424931451074),(1903,15099936792),(1904,927828388281180175),(1905,1585329197751590944),(1907,1121523863517569184),(1909,9298086833846011830353),(1911,132507124932784),(1912,37783101309056310537617437),(1914,7084252339176946802713),(1915,8855365002463449587776),(1916,720663362090942603),(1917,788217906391654539),(1919,12323406939211814060046),(1920,136905574195384),(1921,8265069165717538734161),(1922,58337459954917691727519774),(1925,13355924648408021327914),(1926,9298244511517264969869),(1928,711653963477475462),(1930,9335115474518849102011),(1931,4868332967908058691314065877499930),(1933,1026944424931246237),(1935,124806650757288),(1936,1026919682631073959),(1937,96718677547955176427749399),(1941,1026944424797135051),(1943,68727060930614),(1944,309519165923789313519502458912),(1945,1012654900665982928595003260938),(1946,990912328102273181),(1947,1085463728873414798),(1948,869298093987963025),(1950,1026942225169875094),(1951,127555094233223),(1952,8855148803289835233310),(1954,9187577554575019221164),(1956,87421308977176),(1958,827011653689239581708784320526),(1959,98967590600810),(1960,1026919682631098536),(1961,927840490828922958),(1962,67705454140998943064186894),(1963,37781330205429360616488985),(1964,1139516821147631786),(1966,1008905284121591904),(1967,264946977058585753522872246294),(1968,1085495068713140392),(1970,1121528813534429352),(1971,16175194158),(1972,3529421553706471058399054065303583),(1975,6789108968389117878408),(1977,12323352832794367016974),(1978,1008893188151312417),(1980,564558995374124356240726499467),(1983,9298244505467333542065),(1986,6490925728341436600939762757861424),(1987,10551803352778528759833),(1988,869298093987979409),(1989,8264974609920868843616),(1991,11806425149670160719904),(1992,11806208974138932191257),(1993,9298140911124588765262),(1994,8855364983772758269967),(1995,2398328957001978265617),(1997,8855301948225745174700),(1999,869298093920878737),(2001,13024518314303406080032),(2002,27808651491857247890653210),(2003,4543735157975533664551676160458777),(2006,7748434236364347834515),(2007,122408351372412926619615298),(2008,27112915043),(2009,1585329197751541792),(2012,788217906391629969),(2014,87421711687819),(2017,8412728714190879137937),(2018,16779190447),(2019,106115020071065),(2021,15975173134797290864663),(2022,68917073743772762751893657),(2024,309514329630138465305336471574),(2025,1135009371148263485),(2027,75264524628598618993475744),(2030,76473561115164140616687776),(2031,8855274878243026100282),(2033,14020088509750865256508),(2035,116010960453811),(2036,1085491220019667089),(2037,13023910258534991126560),(2039,1026944423119003793),(2040,86441553765684210439553055),(2043,11142189240628413808657),(2044,9298276025712023183453),(2045,851283145185796150),(2046,15100788766),(2047,14206428078128464511811598),(2049,136905372442797),(2050,9187564041576711258306),(2052,10551893420373096783894),(2054,72541305209597127284932639),(2055,5132068672589708609348208655040669),(2056,136354274689230),(2057,8892357563211104788625),(2058,76473708544979550105477272),(2059,137454323122290),(2063,792356585627693820366824071199),(2064,279807093454708262015361998880),(2067,104576695564622343550132250),(2068,9298140877039728304144),(2071,8855419025868774957083),(2072,279803768724178326555694850080),(2073,981886976972283931),(2074,16644784218),(2075,16913465468),(2077,16644276252),(2079,309517351944682983435171766286),(2081,15973810371),(2082,76167713706561583562072155),(2085,1116994973847191595),(2087,8264843959344669401113),(2088,15973507246),(2089,166029410197518),(2091,1121528814205943982),(2092,1080962878159519856),(2095,1135026959979126877),(2096,8782530966338704681682979587874833),(2097,63173938086708093874684044),(2098,309512515282083774287235506198),(2100,34155991763773754454695968),(2102,1139547611097333965),(2103,34155733428283682287116320),(2104,8892402627795620307104),(2105,136349911769116),(2106,76473745668177119258583212),(2109,32342344752912628957028366),(2114,106115288629401),(2116,9335169500120178032760),(2117,9335178535360402038965),(2118,869298093987930257),(2120,1080966172666880043),(2122,7600896314764337471503),(2123,8855364976073895190575),(2125,136351924568119),(2126,16644522042),(2128,106114214731921),(2129,8855148809893817745441),(2131,869297544030847121),(2132,8855301930079440609313),(2135,136355548889143),(2136,16644964464),(2137,981883686357368922),(2139,711654513232846881),(2140,9150566947541339070491),(2141,869298093786652817),(2144,702645114417979425),(2145,54408008319310178454085665),(2146,1139516820207952017),(2147,9298086840441269624910),(2149,9298239962829606887517),(2151,1121502421430018193),(2157,7600761203479598972961),(2158,76170370100764090078830625),(2159,8855139800492855271457),(2160,114857251103380087652335676),(2161,264946977058585738679398121486),(2163,37782510941167465194053654),(2165,869295894763380881),(2167,8043649714780571410522),(2172,124258304442534),(2174,9298140900131283918875),(2177,5718927555996428787734),(2178,8412584596254762442891),(2179,136355549823183),(2181,34155733428288629485338655),(2182,1135009369000632363),(2183,9224439510927440191642),(2184,5570617367),(2189,279806791223248854757232869407),(2192,9150593983438795243670),(2193,869298094524932263),(2194,125358554341518),(2196,911199131667582832104218394685),(2215,869297544030838929),(2219,9297870667660967288857),(2221,67706967192906584519057504),(2225,8855446057364291846193),(2227,9150233644879191466009),(2228,76170370064718250629636177),(2231,68917073626668724798070932),(2232,136354542321688),(2235,1932106369059119136),(2236,788217356233130129),(2241,36574175444396339576037408),(2242,13614206068893428342816),(2246,56825306493165181198278796),(2248,1139531116342124698),(2249,58034269170230913495998497),(2250,58035339135439730027274273),(2254,37783396411922745173434400),(2258,47153494035810483368894497),(2259,1013397337870090382),(2266,14093967383),(2267,13355924648406880313391),(2268,13087522968),(2271,121510666305743),(2273,37783101309046414865981457),(2275,702645114417717281),(2276,87971601719431),(2277,96217938993297),(2280,932333094467477639),(2282,1121502422235349149),(2284,44131105699797613446176793),(2287,1445714861195280458),(2288,8855279415932480438384),(2289,6862837375893064073265),(2297,954879131560116373),(2306,623994321104807050901956452378),(2307,104581381537576550012780570),(2308,264946674421302480245042307086),(2315,2031722),(2317,12765561280206010277919),(2319,37782879758955350617096239),(2324,1020120928945470868044624134224),(2325,869291496649785497),(2328,8458787380978076171463203540525082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9c6538b611d61 0x443c38741719056 0xf241e783e502d2 0x1f4439681710d22) (w 0x2f2448d8ee30fb6 0x3a4373876903de 0x244c48c89230b8a 0x3bc20b8c465124a)) (q (w 0x5c449682c787e6 0x247c10c80231226 0x246468d888106ea 0x20442b985691246) (w 0xcdc7154171924a 0x390a1b2c70b1d0a 0x18cc14380ff1d7a 0x199c0f783671d5a))) (q (q (w 0x24b423e8d43224a 0x14bc349891b17d6 0x5c448e8d850eca 0x24942328365124e) (w 0x8640a380231226 0x346c4408375123e 0x20442b489231232 0x2172011c149122a)) (q (w 0x2a3a011c02307b6 0x397407fce3d1bfa 0x51e450885d106e 0x25620a4ca75106d) (w 0x31920b8c23b046a 0x159c11ac46f09a6 0x6342e18a3b0bf2 0xdec1ef4287845e)))) (q (q (q (w 0x65c0ec8105024a 0x4162a786ef0046 0x75c0c184cd1a35 0x153c082840b23e6) (w 0x24644918f351d52 0x171a082c023032e 0x246449181050b22 0x32ca082c3db0046)) (q (w 0x176c3cf8d2709b2 0x20442098d1b0ad2 0x60e01189191246 0x11940398cbd151d) (w 0xd9608e838903be 0x5a45398c4f1235 0x77c0ec84cd09a6 0x249c597892486cf))) (q (q (w 0xd941b383811e02 0x248441b90610ed2 0x1d5449689171186 0x2a3a1b2c173122a) (w 0x5a40c981e3236a 0x23641b2807703b6 0x1f6c3aa8023023a 0x346c52b87d515fe)) (q (w 0x41448e892d1022 0x248c48c8375123e 0x29cc0648684823b 0x136426980771896) (w 0x8c08e8cb3099a 0x248c48c8d1b0b4a 0x60c49688110ad2 0x41448e885d041a))))) (q (q (q (q (w 0x249a08ec375123e 0x1bfc48a87591e5e 0x20442d283e5080e 0x76e52b87d31536) (w 0x249c48d84fd0d09 0x2dfc264900514e6 0x346c2b981db023a 0x60c49685a51022)) (q (w 0x24741ed885d041a 0x8c48c8923020a 0x4164508375123e 0x4a429784970ac9) (w 0x27ac90d807f0cbe 0x135c48e8a731436 0x15dc68d85cb0992 0x1f6c3e8875514be))) (q (q (w 0xdd448f80230bda 0x167c08289131142 0x476491891916fe 0x84c42e8d1f1229) (w 0x1146314183841a 0x74c20a8daf1db6 0x60c42e8915106e 0x47410682130422)) (q (w 0x22841ba891f0046 0x2044491891916fe 0x74e0ff8d1c823b 0x156c28d8209106d) (w 0x24644918b8b0ae2 0x1c3c26889e083b7 0x246449185ff0ad6 0x10740c18811083a)))) (q (q (q (w 0x83448a888110ba 0x76c48f83fb040e 0x2a3a0c1c1ff1142 0x76e8e483511f7a) (w 0x228448a88371102 0x83411282230432 0x23e448f435183fe 0x248c42e835106cb)) (q (w 0x105c76d43519232 0x43146e08db5087e 0x5260a4891e86cf 0x2464491821f0436) (w 0x81c10181488437 0xd920a4c9191246 0x22841b38837043a 0x248c10d89150292))) (q (q (w 0xd961a881ff1232 0x24642ec857506a1 0xd461b288811246 0x57403a818318c5) (w 0xecc2ac8dc11db6 0xfec48a841d087e 0x248c53a835103fe 0x397466441839232)) (q (w 0x7fc24c818286cb 0x24541b388a08307 0x60c440821b0292 0x1cbc48f414983fe) (w 0x220410b8219122a 0x21741a889191246 0x136432e41838292 0xe0c1c0871303be)))))) (q (q (q (q (q (w 0x30247c48cc71db6 0x1a8210dc41d218a 0x247c4bc8fe906ea 0x248c10d8915044a) (w 0x21741a881ff1232 0x110210dc1830292 0x91420e85d71fba 0x834105891f122a)) (q (w 0x21740c1821b1142 0x7fc48c89230292 0x584737414986a2 0x217448f843f17aa) (w 0x14c41048211083a 0x7fc48c89231142 0x40520c1c149106e 0x39bc36f838302c2))) (q (q (w 0x17fa10dc41d1fba 0x370414d8a7907c2 0x246442e8c351f8e 0x118c154841d0366) (w 0x86c48f429b88d2 0xd440ff829b0446 0x341c6048149106e 0x3f7210dc183083a)) (q (w 0xa6e20e8ba1170e 0x21746e083d714f1 0x86c14d891f0446 0x248c20e8c091a0e) (w 0x20dc1a881ff1232 0x247a0c1c1830292 0x89c110821b9dbe 0x52441b8183122a)))) (q (q (q (w 0xa6e2b8891e8307 0x220410a821d0435 0x5260a488370306 0x3b7a050c0a11dbd) (w 0x28444041838402 0xbc40b28a708143 0x5240ff82772176 0x87441b821910ba)) (q (w 0x86e44082071142 0x86c6e08b2d1b69 0x21d40fd8ab10202 0x7fc72e8137151e) (w 0x87441b821910ba 0x220448f82071142 0x40404c848c8203 0x87441b82071142))) (q (q (w 0x28448f821910ba 0x36424641019102 0x5d490288f48437 0x110c7c488c52396) (w 0x52449685b90436 0x228472e80ff123a 0x217410e8837040e 0x148c0ff88810432)) (q (w 0x247c10e88370202 0x246449184690142 0x248c4f940a19102 0x40605080ff9232) (w 0x86448f856712f1 0x2464491810110ba 0x2f5448f41019102 0x85410e885d0437))))) (q (q (q (q (w 0x24644918101106e 0x20da050c0a11102 0x80c42e891f0af6 0x2844508201040e) (w 0x28644089191246 0x86410e8207028d 0x5240ff891f0bc2 0x15c4080c8810142)) (q (w 0x14541ba8000828f 0x2840a481ff0b7e 0x248c5c842f18202 0xd4617881011232) (w 0x179462186c90c29 0x2840a489191246 0xd4449582f10202 0x1484024436783fe))) (q (q (w 0xd9a024cb770b7a 0x2c1c1e180490a2a 0x248c2218b9306a2 0x2840a481ff1232) (w 0x12617881470202 0x310c06c88110011 0x2840a481ff0bca 0x30c08081e10bd2)) (q (w 0xcd447a8edb05e2 0x24644918edd0092 0x4042b781010142 0x20dc10a8ede8013) (w 0x2644081010012 0x228444081830201 0x85c76f40098012 0x2448a821f123e)))) (q (q (q (w 0x1dc07f40099102 0x12600481ff01c6 0x2a3c48a813b07f5 0x7440e2811b0876) (w 0x286004806d03fe 0x3b6a07fc4d301fd 0x1f7c09b4101882a 0x374080891507f6)) (q (w 0x2464491816716fe 0x334a06ec00903fe 0x24541fd836503fe 0x3f0c06e811f1db6) (w 0x248c02480ff01c2 0x12600481ff1232 0x37604c809f151d 0x3741fd84431229))) (q (q (w 0x3f0c02480d90236 0x248c48c81ff0012 0x41c0178a8e81b3 0x3643d1816700ba) (w 0x7fc48c892301fe 0x2a3a06cc0490012 0x59c01780091ede 0x23f207fc04903fe)) (q (w 0x18402e81d7023a 0x3fc04c806d013a 0x1b6024800903fe 0x3b6c48a857107f5) (w 0x1dc5ea80a081ff 0x7fc48c892301d6 0x3fc03680d90012 0x1b408f811b01ba))))))) (q (q (q (q (q (q (w 0x77a024c0090092 0xedc76d8daf0f8e 0x7fc48c89230766 0x3e6a036c1610012) (w 0x28607080e30a46 0x45e40508e6d01b9 0x1b448a83c107f6 0x15ac2bb89f300ee)) (q (w 0x7fc48c89230ae2 0x12602481590012 0x1f0408d800103ad 0x24541fd813d01ba) (w 0x7fc4918daf0d92 0x17c17a406d8012 0x48408d846f151e 0x7fc48c892303aa))) (q (q (w 0x29c03640a18012 0x36bc036c91507f6 0x28649580090142 0x47c8c6841500d9) (w 0x24ac00480a11afe 0x36bc0b2843a80db 0x1b466483fb122a 0x10c023800903fe)) (q (w 0x12406780d3008a 0x3746648aae80db 0x1b40e9891507f6 0x34c021800903fe) (w 0x24644918fc30092 0x24647e1406d8012 0x334a050c9230012 0x36bc48a83fb1992)))) (q (q (q (w 0x114021800903fe 0x116050806d0092 0x7d40a885b3026d 0x10c00481ff1992) (w 0x10e022806d0092 0xfec48a8155087d 0x1140ff80a10086 0x10c08e40cf8092)) (q (w 0x3f1c76d40d383fe 0x42b5851101ce 0x24540ff806d01a6 0x171c050804307f6) (w 0x12402389230012 0x370425040479232 0x248c023807700ea 0x245400481ff1232))) (q (q (w 0x33c050804307f6 0x57476d843a808f 0x1b600481ff023e 0x1d406d8dc10875) (w 0x2454036804703be 0x284022804307f6 0x10e00481ff0092 0x315c155813702cd)) (q (w 0x84414d40459b46 0x36bc02280479142 0x20dc00481ff087e 0x84410d40458086) (w 0xbb403c8d071142 0x1146e0841903be 0x240ff89191246 0xa6a022c043106e))))) (q (q (q (q (w 0x114024c915044e 0x35d2022c043106e 0x2a74547406d8b02 0x16dc0ff91d11992) (w 0x1b448f82111142 0x20dc4918919008a 0x290a03ac0090086 0x22840ff80a18312)) (q (w 0x114036891f0422 0x20dc49189190012 0xe1400040cf8086 0x33c09b81f7161a) (w 0x247c10888a100ea 0x2464491804500da 0x10c41b800903fe 0x71c0b0843e808b))) (q (q (w 0x4dc0ff81f7008a 0x10c41b80490012 0x11c00481ff0142 0x17e2021c043106e) (w 0x248c2a5404583fe 0xd4c1a540479232 0x24644918fee8093 0x3c6a067c00900eb)) (q (w 0x34e00489191246 0x24b40ff8a2f1249 0x36640f87ff0292 0x248c06c8d03124d) (w 0x7fc2fc84f51232 0x24640698d0281b3 0xe6206dc1ff1246 0x191c6528b731452)))) (q (q (q (w 0x3642d685a9124a 0x230c49087ff103e 0x24741108915122e 0x248c48c8009050e) (w 0x24ac1478149125a 0x22840ff85f909ea 0x366021885d0412 0x3dcc664807f069d)) (q (w 0x2b3c2b38529046a 0x13d406d892701b2 0x244c0698a3b0bf2 0x101c15182b11d1a) (w 0x7fc68384431b5e 0xa1c48e8221122a 0x217441b82091142 0x248c48c80090086))) (q (q (w 0x470c294891a81a7 0x23d44928149125a 0x101c15083311226 0x7fc5918b631b5e) (w 0x34c76b89270012 0x33c41b8221122a 0x33e2b7804310ba 0x33c069c429123d)) (q (w 0x10c42e800903fe 0x240ff80d2819f 0x45ba069c04310ba 0x248c20a8dad0702) (w 0x33c00481ff1232 0x3fbc41b40cf81a6 0x248c06789150442 0x10c42e80091232)))))) (q (q (q (q (q (w 0x1d406940cf81a6 0x33c4508209106e 0x26004804310ba 0x10e78d82471b19) (w 0x162431e86f50db1 0x1f343fa8819125a 0x163483086251932 0x19dc47a86210bf6)) (q (w 0x244c05a80310066 0x14bc29f89c9151e 0x2448b88c31242 0x249a019c07f0cce) (w 0x2bb418783291d3a 0x247401985650252 0x22842518f2b0962 0x1fc2a58a73124a))) (q (q (w 0x15b42b391250a0e 0x24544ac8b8b1e36 0x248c408847d0086 0x1d441b80091232) (w 0x2ec0a240339256 0x11c0f882348177 0x248c65a80bb045e 0x33246ca40bb9232)) (q (w 0x207477f40cf8286 0x1a0c0a784cb018e 0x1cfc3db86690a32 0x1d443b48927061e) (w 0x3e5c1668aed0e9e 0x33c450865f0e3e 0x20dc004891512b2 0xcc48d885d00ea)))) (q (q (q (w 0x246478d8b8b06ea 0x2282063c1291246 0x249448e877f019e 0x17e427a8a05103a) (w 0x4a405d80c7048e 0x217403a88370aca 0x3c6c1ba80331236 0x159c2b689231232)) (q (w 0x75c20581248177 0x2b540b4891317d2 0x129c3da88ef1392 0x17dc26989251ee6) (w 0x2e2c48d800909ea 0x159c49189191e36 0x3dcc65d8546818f 0x2449385010652))) (q (q (w 0x1ebc27340cf9236 0x4b43dd80251ee6 0x2c247cb90610f22 0x19dc54b88f5062e) (w 0x249425389c91226 0x2448b88c31242 0x91c48a89591236 0x20dc32f80c70bf2)) (q (w 0x3c6c019885d00ea 0x14fc29789231232 0xdd405d816f123a 0x1ec456a8c82804b) (w 0x249448a87b5094e 0x13d403f80cf1ee6 0x8bc02391a71a06 0x158448e80251142))))) (q (q (q (q (w 0x20dc05d852f02de 0xdd4019891b00ea 0x15b449189191e36 0x25641f2842e804b) (w 0x8bc5894047922a 0x245415a8ac48177 0x23d42fe90610c86 0x1c9433b8a970fc6)) (q (w 0x3cc0be812d1226 0x25ac38f8a1b02d2 0x1d545af80bb1142 0x248427387bb0f6a) (w 0x20dc00489171186 0x11c41ba885d00ea 0x129c01285630906 0x7d205dc0331236))) (q (q (w 0x224450822f1992 0x2b9c54740c780fe 0x2ec48e81eb0d7a 0x246478d8375124a) (w 0x158c063855f1246 0xcc48d80250906 0x15bc2b88075106e 0x18943168b68804b)) (q (w 0x9040368fcc80eb 0xce48c89230066 0x1b6121840701ed 0x219205dc03f2139) (w 0x31e4a58887042e 0x25a2067ce4d1329 0x34e00580112326 0x3e1d983b7001d)))) (q (q (q (w 0x52206cc13f11b5 0xed47ae40db8d9a 0x3ef48e488ca81ff 0xf1c46d41019cda) (w 0x4760ff834f03f6 0x2208fc1411699 0x89482741218d9a 0x4dc77a8950826f)) (q (w 0x42dc45741378ed6 0x472456687fc8277 0xabc6da41479bfa 0x2b3446d414981c2) (w 0x22fa0a8d1c91bfa 0x105c7ae41558de6 0x1a6034894e82bb 0x1fc0f08955121a))) (q (q (w 0x1b3448a8ab9013e 0x1a44aa4161922a 0x24540f086cd1212 0x2ae40b088cb0132) (w 0x1b746ff406980fe 0x201c08487c082c3 0x4260f586bf0c72 0x249c41b901301c9)) (q (w 0x59649184fd09fe 0x16fc69e8cf71771 0x5bc2b78b8b0d36 0x59e0f586bb0c72) (w 0x1aec44790f90b09 0x4fc01a891902ce 0x7ac2cc81a50dda 0x5bc2b289230212)))))))) (q (q (q (q (q (q (q (w 0x24b460b8e28806b 0x22040b488a1006a 0x2475485991686 0x5bc2b2812903d6) (w 0x248c0848167123e 0x2ee468d40359232 0x248c0b781eb1232 0x39476d82508307)) (q (w 0x2e34016865f01c6 0x794094807f0aca 0x1d2c450800903c6 0x15dc2f687d10342) (w 0x179c37684cf09ae 0x60c0b48197034a 0x143c0b780090d36 0x167c2f489230212))) (q (q (w 0x3cf20e2c1eb0d4a 0x17b42e487db19d2 0x22840b3891f038a 0x5bc48c80090342) (w 0x7162cf89230212 0x1efc5bd80370c3d 0xde0b789230f82 0xdc54787a90385)) (q (w 0x42431c83610306 0x5a40e240379246 0x5945fe4037806e 0x11bc48d891f099a) (w 0xb435d8167140a 0x1bb4486847b08fe 0xd425181a508e2 0x42401b881d0b32)))) (q (q (q (w 0x246400486390a1e 0xb60b781eb1246 0x249c2dc84fd19f1 0x161434f8c4b125a) (w 0xd645080090bd2 0xde5e683b1124d 0x24b464480470e1d 0x1d2c5af8791006e)) (q (w 0x15bc00481e30e9a 0x4a409f8035123e 0x246c49284830aca 0x11a469e84af098e) (w 0x128c01685fb08c6 0x7ac2cc8169103a 0x2d0c4508ea91102 0x356c581403582de))) (q (q (w 0x7ac2cc81691786 0x24340048129006f 0x247c0b78b431142 0x246449180351716) (w 0x11c5c68bc2808f 0xd60b781eb006a 0x249a023c16f1915 0x39e448d8c4b1dc6)) (q (w 0x13d401b8b031a7a 0x1d2c48f87d11802 0x22840d381e3004a 0x11c094813f0286) (w 0x24003890d006a 0x5bc0f5859902d2 0x3b8459a88f4806b 0x237c4b5861700fe))))) (q (q (q (q (w 0x155c23784af1236 0x15941a58471092a 0x66c083810d1142 0x19401a8a8f0f96) (w 0x20742cc84a302d2 0x7ac49189190012 0x12201ac02d02de 0xfcc67183cb0d56)) (q (w 0xde49680091226 0x99445091b519f1 0xdc35c81a50342 0x241444088fd02d2) (w 0x5bc0f585c70b8a 0x1cb427e859f005a 0x3b7448f8ee30fb6 0x246c48c8923006a))) (q (q (w 0x153447a40378012 0x9944508b7b1e7e 0x12600481a50342 0x2a5c48a83f911e9) (w 0x1ea46378ceb0f5a 0x12434c83d50946 0x24840d985e70216 0x155401681eb1186)) (q (w 0x2b3c3ed879b09fa 0x3b7448f8ee30fa2 0x1214004891b1232 0x4a42b9892b093e) (w 0xd401b84631e7a 0x2492024c92302de 0x24b434c84a3179a 0x12444085cd032e)))) (q (q (q (w 0x1f44415802d0bf6 0x246476e891f1dc6 0x248c01a80091236 0x190c15f83488093) (w 0xb42fd81eb124a 0x247c77187d11056 0x2448d89191dba 0x1244898923006a)) (q (w 0x67c5474049924e 0x41c67c88a10286 0x12425188fd02d2 0xdc2318f3d0252) (w 0x5bc004892709fa 0xd476e891f0b3e 0x240448d89191246 0x4a40a08b94806f))) (q (q (w 0x164c25a87c104ca 0x17b43ed8755005a 0x24644918edd123e 0xdc01a859f0012) (w 0x2282024c90d00fe 0x2fc40f282650336 0x2434024869902d2 0x2dfc016837100fe)) (q (w 0x247c2f687db0eaa 0x2448c89231dba 0x199c01b80350b3e 0x1bcc093402d806e) (w 0x1fb201ac465124e 0x100201bc6e7120e 0x41a416f829f06da 0x13f46138a0f1f1e)))))) (q (q (q (q (q (w 0x1f5457f87db0f36 0x12dc49640499dc6 0x3b840b48bde80cb 0x2470b8d4b1142) (w 0x2452086c6e71246 0xf9420e8ee31fd6 0x132c625870f124e 0x49e2ed8009098e)) (q (w 0x43427e8289124d 0x19448d8465024e 0x118c1ba891f0046 0x24b437388f5039a) (w 0x2b447b940659022 0x246c27f808b0be2 0x23d4004846503de 0x41b4493410d88d2))) (q (q (w 0x7341ba891f09fa 0x11940f7412789ea 0x7340b3c46902cb 0x2044093891b0307) (w 0xf945f44127925a 0x3c2c348868f1d5e 0x8ac4928bc9094e 0x59c48d8ff11d3e)) (q (w 0x1d543968a5f1056 0x49c2f887db0fa2 0x2474086883700ee 0x247c004891300ca) (w 0x73401188f506ea 0x245457f8b6680cb 0x13f477180490faa 0xf1400488c31242)))) (q (q (q (w 0x246a024c92d0dd2 0x326436f804902ca 0x2464234900f124e 0x247c47a892308c6) (w 0x104c37481b306ea 0x24b401185db00ca 0xd4024c811039a 0x1e3c6d78f38806b)) (q (w 0xc3c18d8915106e 0x249457f8b731936 0x246c27e8ee30faa 0x8c00480350306) (w 0x1bcc47a8375123e 0xba201ac8110092 0x189465240498bb6 0x2bfc6a1850500cb))) (q (q (w 0x35c3ea891b124e 0x1bbc48e8a571a5a 0x244928465152e 0x20dc024892d123e) (w 0xce474240498486 0x128c7fd8e5481af 0xe2c5fe8a8f123a 0x186c18784710136)) (q (w 0x191c68a862516e6 0x24942328cbd19f6 0x1f4456784fd0cd2 0x249c77187d515fe) (w 0x24b406b80091236 0x2a4892409b9172 0x124129809b021b 0x247c01189231cf2))))) (q (q (q (q (w 0xd40e6846906ea 0x20da024c3db1142 0x13f427f892701ae 0x124082409b9236) (w 0x6440ca8a8e8093 0x163c8888376820b 0x195477187d114be 0x249c27e8c010012)) (q (w 0x449448d865f01ae 0x11a4491800900fe 0x2284024891302fe 0xd41ba891f039a) (w 0x246c086883681af 0x41b449384fd0a0a 0x13d43e88a57125a 0x35c50d8bdf0e96))) (q (q (w 0x247c491800902fe 0xd40e6846906ea 0x35e02489131142 0x26e27a876d0135) (w 0xc3c19b8d251229 0x2401b8e85125a 0x19a40e680230b96 0x2dcc4924037806a)) (q (w 0x186c2388d48821b 0x119441b865f1d5a 0x1e3c6d78bdb087a 0x246c01a86690046) (w 0x342437d4127924e 0x2bfc62e86470c4a 0x24943e98a9b0faa 0x24541f68d210736)))) (q (q (q (w 0x24b4086830f024e 0x2bfc3e88acf1142 0x249c3b6891b0faa 0x17c43ed879b006e) (w 0x240e680350136 0x35c48e8375123e 0xd407480491226 0x35fa01bc0d7123a)) (q (w 0x2a9c2af84211972 0x24643738b571412 0x19449340499246 0x165c2af89030c36) (w 0x24942328cbd020a 0x2bfc33480230b96 0xd404d85f10faa 0xdd448f8009039a))) (q (q (w 0x131c024892d152e 0xd4231803709a2 0x24740e680230b96 0x332201bc81101ae) (w 0x39e458782291c76 0x63446c8c8a8093 0xdc00381431ce6 0x186a032c023006a)) (q (w 0x26e0fe856308ca 0x10cc14c82e10f15 0x2da419489d70912 0xc0c2728e85124e) (w 0x35e403a809b00fe 0x1f543cd8acf15fe 0x13fc2f887db0fa2 0x230c09186691236))))))) (q (q (q (q (q (q (w 0x1b44234891f0012 0x15dc42e80211226 0xdd40e680350092 0x8ac41b80651992) (w 0xdc011822d122a 0x3bec7368a8e8093 0xdc01180650092 0x37bc4e94035806a)) (q (w 0x12627a8eeb15ae 0x232a032d1a51195 0x1d600b88db044e 0x257204dcff9135d) (w 0xe206bcfd316f2 0x405a082ca5f1536 0x17fc13d88eb1fce 0x49e2bb83be821b))) (q (q (w 0x27020b3c59f1d2d 0x49e49186cb024e 0x60e2d286472041 0x9ec43f86cd0219) (w 0x49c491827904ea 0x11c427e8618821b 0x26242d284a71372 0x26644da80810c36)) (q (w 0x7ac4e08e0d127a 0x182436686cb0cee 0x43447989230c16 0x1c5413d827904ea) (w 0x129c6cd85ea8103 0x26644da84fd0b4a 0x383429787391312 0x183c30486cd202e)))) (q (q (q (w 0x9d408688f31246 0x26e4040827b04f2 0x3bbc1a385268103 0x182c23584670cfa) (w 0x49c04085e90c1a 0x43604084dd0cc2 0x198c77783371ec1 0x1824040810d1312)) (q (w 0x206093860b04ea 0x2702086cc6d1bb1 0x269c49186cb0ade 0x170c54440818102) (w 0x464c46d4127950a 0x30450586c0834f 0x5fc5f040c18102 0x3f4c49741b393d6))) (q (q (w 0x40a42f740d781ae 0xe8457641c3908a 0x21444ae8087062e 0x75a043c879125a) (w 0x397c4ae41c5847e 0x25444aa8957125e 0x460c49541c7910a 0x2dcc3eb864e839b)) (q (w 0x2b403741d18a0a 0x3841528f7880df 0x16c11f83351d7e 0x16e04082cb001e) (w 0x2042b1856b140d 0x8fc3d18a72815b 0x20403984b10022 0x75602e8b7483a7))))) (q (q (q (q (w 0x54c4f984b103a6 0x20400281450022 0x33fc678834a83a7 0x75e00081ab083a) (w 0x133c1a08cdf0355 0x1cc87580e301c2 0x2040c9819500ba 0x65440881d681c3)) (q (w 0x378431041938326 0x110c7e38b631c6a 0x17407081930e2a 0x27cc2b58577047e) (w 0x404202ec0810022 0x8fc57881c50aee 0x20400889f300e6 0x54c0ac815700ba))) (q (q (w 0x140a285630ac2 0x204882405d83a6 0x2047f740e197a6 0x8fc1db8a5482a7) (w 0x384570800e82af 0x51411f805d02ae 0x346a007c081000a 0x204237405d8102)) (q (w 0x55e04089f281c3 0x6b20acc081169d 0x2045c541938102 0x6b60408a008357) (w 0x281a0e2c0810a3d 0x20464241d38102 0x7c60408d0283af 0x33f210dc0810d4d)))) (q (q (q (w 0x2045bf421f8102 0x8d604085c6844f 0x15f2120c0810afd 0x20468b42478102) (w 0x9d6040887c84a3 0x241213cc0811689 0x20473a427b8102 0xa660408e428513)) (q (w 0x3d4214dc0810f81 0x204892429f8102 0xa9604086c08547 0x23e2158c0811e55) (w 0x20478d42cb8102 0xb7e0408522859b 0x1b5a170c0811375 0x20431442e98102))) (q (q (w 0xbc6040897885db 0x29d217ac0811139 0x20479043038102 0x2fe04080be862f) (w 0xf4a1a4c0811c95 0x20407b434b8102 0x6de04081b681ef 0x4a0e7c081039d)) (q (w 0x2047eb40138102 0xb8e04082e2869f 0x17421a8c0810c61 0x20448843538102) (w 0xa1e040828686c3 0x1b2021c0810085 0x204084406d8102 0x2060408edc8213)))))) (q (q (q (q (q (w 0xd9649c803f123d 0x2e4c2218e5b0531 0x236c4b6888c8533 0x265412a895318aa) (w 0x1b3456382bb12b6 0x247c01089390cd2 0x395c5418b7486cf 0x372c1b384a3094e)) (q (w 0xaec37b89951292 0x26a456386cd0cd2 0x5721b3c91f05ee 0x3af4221843f0662) (w 0x10fc198915a82bb 0x3fa1b6ca930886 0x2234549836d1cb6 0x265433b89390072))) (q (q (w 0x1b3433482bb0e2e 0x20043968a5f1536 0x247c4d488090ffe 0xaec4ca40ff9362) (w 0x2b5454d86690072 0xd647c3874d14ce 0x110444684051272 0x21ac7ae832b1526)) (q (w 0x247c1da83bb0772 0x1894366889e86b3 0xcc419586711eba 0x3fc1ac8443061e) (w 0x22bc48f89b11b96 0x3fe4d489ab06ce 0x2a541da83b91eb9 0x3fe56380ff02ba)))) (q (q (q (w 0xcdc22084090719 0xbcc74d8ac682bb 0x1104221815d1cb6 0x3fe07f8665066e) (w 0x576563833700d5 0x3d32179c6cd0ded 0xcae4c288450112 0x2dd21acc5d5123d)) (q (w 0x358c251882918e2 0x26544468b0118aa 0x29cc03c906286db 0xad4251843905da) (w 0x154c31f8bcd1ab2 0x15946ea849b0bf6 0x236c02e80130a7e 0x1c5c4b480af016a))) (q (q (w 0x2bfc65f847d1972 0xa543a6875116be 0xdb411f824310d6 0x1bdc15d8cdd132a) (w 0x2b1c366825508fa 0x7fc457891f1352 0x5741ac89391356 0x223203cc36701fe)) (q (w 0x5fc62a8f170486 0xaec66e89951cae 0x26a40ff88af04aa 0xd6449c80790d9a) (w 0x57407f8367123e 0x25a402e40798cd2 0x3fe3e4878509aa 0x13040a6837f029d))))) (q (q (q (q (w 0x956629842e82bb 0x4bc4bd857710c5 0x1fd43aa81e70d96 0x3a6c3708f7e85db) (w 0x2a4c14c43599c56 0xdb601f893086cf 0xdb41b8c6cd0d39 0x112444a436d8cc2)) (q (w 0x4a414d43758896 0x20f411c824086f7 0x229c045896709ea 0x37c27389df09c2) (w 0x37e2228449088e 0x18f4322821b0e65 0x112406f87b516be 0x37e4af844d088a))) (q (q (w 0x9064ef856f12cd 0x25fc5e687f30f72 0x199c4af896f01be 0xdc436686cb12f6) (w 0x23ec2268449088e 0x25ba1b8c36d12e6 0x11243da8b5f179a 0xdfe1b68973089a)) (q (w 0x9021c1d1b712dd 0x25bc06f897f06fe 0x25ec26e8449088e 0xdb44b986cd0d96) (w 0x2f40f740df91f6 0x78436680fd0ad2 0xe0a0f7c0df12be 0x13cc106807f05da)))) (q (q (q (w 0x15dc02e896710c6 0x199c4bd847d0ade 0x113422284490d96 0x257c1b8893111f6) (w 0x37e0f788a701be 0x37a0f7c5ff152d 0x3c445dc40df952e 0x2f343f883748483)) (q (w 0x7ac4b7897f12c6 0x113422480df0bfe 0x37e366836d12e6 0x259c365856f12f5) (w 0x15ac16740df81be 0x17fc687805c85db 0x37c48b436d8d02 0x89e1138a7281bf))) (q (q (w 0x199c23e856703a5 0xdd62f38bc286e3 0xdfe047817d03c9 0xe0e06f812b1e65) (w 0xdb21c2c9f914ad 0x15457a436d8002 0x2f7c07980270912 0x25c885854d104e)) (q (w 0x792013c0df09fa 0x278c7c8405593da 0x30aa1c4c20b0fde 0x27c0fe438b8342) (w 0xe664e781e2871b 0x218441d82091149 0x96c432420f841e 0x27f475a425b9152))))))))) (q (q (q (q (q (q (q (q (w 0x10cc5a0885e8767 0x295c3ed879b18be 0x16946098a56876b 0xefe5e081aa8777) (w 0x8244d8815310a1 0x260445e9157041a 0xf062bb88728413 0x104c4ab902f0e8d)) (q (w 0x42c21e1c3e50812 0xf4e00083c98f92 0xf5e5ba86670975 0x21cc49383c30791) (w 0x40a188b7027e 0x14241802f07ae 0x26ac10688b28787 0x25d433481530ed2))) (q (q (w 0x224c34e88b710e6 0x249c27582bd1096 0xaf64c688b710e6 0x15bc4d5820d14ad) (w 0xaf43a587d12162 0x22dc1eb83c313a6 0xbc09f814310e6 0x120c002899d0252)) (q (w 0x21cc6498040805f 0x36742bb90a921be 0x19dc4ba85a52162 0x42a45088d9c8083) (w 0x1a042bb8b651932 0x42c415ec677133a 0x1594297804113a6 0x26742538483005e)))) (q (q (q (w 0xbe26e8001138e 0x26ac020c56f2161 0x2632017c02f0787 0xbe33b802f18d6) (w 0x1f441e98a5713a5 0x22cc1c4874b07ca 0x249c439899d116e 0xf268548957131a)) (q (w 0x27944498fbd1095 0x477a1e9c5a51832 0x191417d842f0bf6 0x1ccc340852f07ca) (w 0xf4c4e982bd0f92 0xf241d091e11066 0x19dc4ba89572152 0x1da4493857710e6))) (q (q (w 0x26744e384a70002 0x2641d242bd931a 0x437c50889e51096 0x25d48f08c931066) (w 0x271c25387690cee 0x63c03643a5933a 0x41ec68988930192 0xe9445b8f95041a)) (q (w 0x26744e384a7057a 0x1da42bb8873005e 0x6943fc406d931a 0x4bc493418f8346) (w 0xb820d1c19b116e 0x167c86585b5196e 0x13e427b87d10bda 0x68c0f18c010e96))))) (q (q (q (q (w 0x2ebc2388d23131a 0x26dc47280ed0aca 0x81c087810702d2 0x66c45b81911126) (w 0x66e1e083c301be 0x80c4d582e31095 0x224c45b90a3040e 0x66e0cd90b08347)) (q (w 0x7ac2a08bb906c1 0x66c49386cd2162 0x10bc14b80f88337 0x80e3cd872d0862) (w 0x78415ec57701f9 0x23da1b0c92705c3 0x8ac7dc43c98bfe 0x16945298d2087a7))) (q (q (w 0xf7e0ff8e6c87b7 0xea1f0c53f17d5 0x26aa1fcc92707be 0xfe4493804105aa) (w 0x1b3408942d586c2 0xb544a081138332 0x2f747ab42d5924e 0x174c2fc43619282)) (q (w 0x176c53143f98356 0x10743a3895687f7 0x167c4e987c907ca 0x224c3e885ed14ae) (w 0x4bc0f18bb70e96 0x42c41e0c3c1041a 0x22dc0cd899d124e 0xb5602089ab05aa)))) (q (q (q (w 0xf215cc0df0571 0x37c392403d81be 0x101606f845a8803 0x35ca205c0df0e31) (w 0x37c7d7442181be 0x10ee06f84ac8853 0x5da0bdc0df02f5 0x37c149417781be)) (q (w 0x3be06f80ee8527 0x1e9a21ec0df0b55 0x37c830444581be 0x112606f85a2888f) (w 0x1b206fc0df02b9 0x161c33b87170cce 0x30f2036c677152e 0x26ac5db899d0966))) (q (q (w 0x25d42b881570ac2 0x3114817415d8252 0x10b4083819b05aa 0x41e33b89750ff2) (w 0x514007815d1125 0x3e45b8107001a 0x1744d58bb90749 0x199c4c685610ade)) (q (w 0x844ba90b10e2e 0x3c33b91e1027a 0x41e0c7829a801f 0x2674858806d0785) (w 0x3e007810702bb 0x86c8574047808e 0x1044d58e2913a6 0x4a40f1874b0fa2)))))) (q (q (q (q (q (w 0x224c0d481a3008e 0x1c002892712ea 0x11e0f08169001e 0x3c0238197005d) (w 0x22dc0d0802e808f 0x42c2007c00f008e 0x5740b78bb900ba 0x3e33b8975001e)) (q (w 0x3bc518805103c5 0x1f6c3cd87550e86 0x249c43985ed1672 0x4a409f859f00ba) (w 0x26dc14d85991772 0x84c0b7897511ca 0x5340dd85ec805f 0x1d3c3a5873f0fa2))) (q (q (w 0xe8409787471a76 0x4fc64540478426 0x224c023887300a3 0x19dc0178169032e) (w 0x249c4d5800f12ae 0xe2c45b402f82de 0x2742017c90d005e 0x21cc1f28d6b00ba)) (q (w 0x255c4ba813d1c2a 0x41c5dc89ab001e 0x19dc0b785990b3e 0x63c0cd87f90f52) (w 0x55c0a2400f805e 0x63c0838bb9001e 0x5bc33b8975005e 0x42c2007c0410336)))) (q (q (q (w 0x26ac007899d00da 0x784744400f8082 0x17a4167402f8276 0x1b63738cec8083) (w 0x1e0a077cde92329 0xd4c1a741078422 0x57610e81b88277 0x14a0b0c6e702c1)) (q (w 0x199c031405383c2 0x63e006854280c7 0x20da057c0af0609 0x2454489892d1ad2) (w 0x109a0cdc927124a 0xcd47cf8b9306ce 0x2bc29a81648347 0x165a057c4b50d32))) (q (q (w 0x12d400880af044e 0x1662057c4b503aa 0x40da0b2c1eb02de 0x6a610488790aee) (w 0x37a0dcc1ff03f5 0x17b42f8801b02fa 0x293c0a781e31462 0x4bc10687410e56)) (q (w 0x37e3bc80168037 0x6b20bec40b0e41 0x1b1a0d6c45d089e 0x9dc1b1835d0db6) (w 0x3ec38a904305a6 0x11842298265105e 0x1b3448c40fb84c2 0x2c8207dc0fb04c2))))) (q (q (q (q (w 0x6ee20686e91286 0x6ec0eac6cb12f9 0x6ee07d8a8f04c2 0x9c414686370c3d) (w 0x826334866105a2 0x188c16482a7062d 0x8462278ded2086 0x6ec13080fb04ca)) (q (w 0x113c22e82650412 0x1b3444741bb84c2 0x98422982650376 0x13f424941bb951e) (w 0x19dc11886a88427 0x114c13282110d9a 0x3ee54780fb04c2 0x2b04108c5710289))) (q (q (w 0x89e3668a8e843b 0x187c11386db05f5 0x8241688271051a 0x99407d87150cd2) (w 0x984227845308ba 0x169452c8a1a81f7 0x49e0938b368413 0x89e54485cd0bbd)) (q (w 0x1122130c7d11dc5 0xd1453e417b82f6 0x253c0bf892e84e3 0x36609c80d8851b) (w 0xb262bb86c907c5 0x472453685a511ad 0xb3e73690291f7a 0x1674084806104c9)))) (q (q (q (w 0x6345228bab1926 0xb46566816f03d6 0xb56004820d01f9 0x5e00b83c71691) (w 0xc167ba8c591d91 0xc141a7d0cf1e09 0x7fc182cf75216e 0xd4e16a820d0bd2)) (q (w 0xe2e05385690545 0x4304736806f002d 0x88c1a9838b03fe 0x5cc861401785aa) (w 0x7fc0c08883229e 0x38dc0c58a3c86a7 0x1b4c7368c59053e 0xb540c0821906a6))) (q (q (w 0x3442ae429f83fe 0x2c545ae40d19a0e 0xfc82c880f16da 0x1b3416888d7059e) (w 0x3441f2841d14da 0x9f40fc83d30ed2 0x3ef4369818118b2 0x48a213ed1c91cda)) (q (w 0x203c27e8ea714be 0xd2c82c8a6d059e 0x235c36986cd007e 0x5a40c683539cda) (w 0x31647de8f5304fa 0x5c11180090da6 0xa7c0ff81812392 0x2c045e5438b85aa))))))) (q (q (q (q (q (q (w 0x7ec0fb807f0792 0x48221d2c5e90282 0xc3c19a876900f6 0x2640fc8059093a) (w 0x13f425383a50ffa 0x1b3401f88931122 0xe2c86d81471116 0x7fc8e48181053e)) (q (w 0x5c16a82190012 0x7ec77c83c680f7 0xd0c0e7414783fe 0x14c425806b15c2) (w 0xb444218849094e 0x1fc369883f0d9a 0x1ec8608841028e 0xb54111800903fe))) (q (q (w 0x3b241a74017802e 0x5c182405398b2 0x17a40ff820d05aa 0x42dc0ff91d4802f) (w 0x5c85b8f750c92 0x17a47ba8c590bd2 0x5c0048651216e 0x17a430990c080f7)) (q (w 0x1bc05980de841b 0x17ac64a87d08433 0x7241fd886921ba 0x7dc297843f02d2) (w 0x37c1e38cb50512 0x1740928c5702c6 0x443286d30ad2 0x13fc2f485510242)))) (q (q (q (w 0x39b40a3821910ce 0x7fc106861d105a 0x405200bc01700f6 0x37e60485ff11fe) (w 0x1ec0f0801701f9 0x39b419140178012 0x47c5a488da80f7 0x63a037ce6d00de)) (q (w 0x7e408f8057083e 0x49620e8c0903ee 0xd9438e800101bd 0x1bc20e84410ff6) (w 0xd948e189aa828f 0x26c40b1c9391352 0x4740588769028e 0x62c0c6818911b6))) (q (q (w 0x261403d88451cda 0x47600b81ff00de 0x26c403d81631089 0x47c77d8769024a) (w 0x1bc4c2811d03ee 0x3912037c01703fe 0x15c037840708ee 0x7dc0fc811f00be)) (q (w 0x5c0ff8e6d023a 0x39945cc88da80af 0x17e8e483c51bee 0x22342d88b471351) (w 0x1be49c80cf132a 0x1f842ff82eb1c09 0x26ac03789b101b6 0x85442281ff198e))))) (q (q (q (q (w 0x1da400b864d111a 0x9cc24e83351466 0x223410a884503fe 0x10fa067c0170c9a) (w 0x26c48628f891f16 0x331c4d580cf00de 0x3402f81512392 0x7fc04c81f900b2)) (q (w 0x85442280790ed2 0x5c3268057111a 0x1bc20b89b0819f 0xd0419d89ab1eba) (w 0x52424e406f868e 0x1e43b480cf00de 0x472404c81f900b2 0x854422805f02a2))) (q (q (w 0x5c3268057111a 0xf243e7405983fe 0x1b34087871b0dee 0x7dc53280a50ed2) (w 0x16408f88db03f6 0x21148e4815100be 0x7fc02b888d042a 0x15e00b864d0012)) (q (w 0x3f202cc2cb077d 0x422037c1e10ade 0x1bc00440a58d9a 0x17ca02bc057019f) (w 0x1b3400040db966e 0x47628d81aa821f 0x47e2b382cd18c9 0x49642582151125)))) (q (q (q (w 0x18020a3c6cb0011 0x52600b81ff18b2 0x7fc22183b9158d 0x8720a4c149002e) (w 0x5240a9800b002a 0x46e40a9414980ae 0x3d748ea8ac6831f 0x5241a0833b031e)) (q (w 0x52602b801703fe 0xbc7fe82012075 0x52400b864d00ae 0x15c0a4802f0ade) (w 0x1b2c8b388ba805f 0x15c0178f750ade 0x5e00480170c9a 0x369400b402f8ae2))) (q (q (w 0x1064479405783fe 0x423400b4149882a 0x68c3e28f4e831f 0x3f8c35586a30e2a) (w 0x297c396881f16b6 0x3c7c90d885b0f9a 0x48aa0d1ce3702fe 0x5c0ff818f0832)) (q (w 0x3c7c0528008831f 0x5c8428bd2814b 0x123a0e4c18f0676 0xd743558f4f057e) (w 0x169409081a30a5e 0x3d7405290b302fe 0x33fc0a48e371e3e 0x107420a8ec10026)))))) (q (q (q (q (q (w 0x1da40e483e5080e 0x15c0c783350676 0x4e017800903fe 0x81c00b85772075) (w 0x15dc56340138026 0x4e0178013002e 0x5c02bc2bd0011 0x2b412840138026)) (q (w 0x2b63658674814b 0x220a4c577002d 0xbc0098149015a 0x23241a981ae8027) (w 0x3f48e480c302d2 0xb84009402f83c2 0x15a009c009002e 0x1a4092401783c2))) (q (q (w 0x62c2ad81f110de 0x7ec0fb87f70002 0x4c0ff91c91692 0x5c0a1800b000e) (w 0x2554280920880af 0x24bc41d8957129e 0x1a65b5807f1572 0x2104421898f1091)) (q (w 0x2dac03482211072 0x2c42ad81f10ed2 0x7ec3fb800100fe 0x4c0ff91c91692) (w 0x5c0a1800b000e 0x15940b7816900ae 0x7dc09081430906 0x2212003c14303fe)))) (q (q (q (w 0x15e8e3883b042a 0x1a60d58245041d 0x51c1f140ad8ae2 0x15c400980b18aee) (w 0x1aca0a4c007024b 0x5245f1818f80d2 0x1e003800b0026 0x2c600980b117c5)) (q (w 0x4c5f182c91039 0x1b242c183e28293 0x8d4057819511fa 0x2f8c00380d3034e) (w 0x5640a480130e62 0x1cc45f181490b96 0x5840d440d38026 0x4c398853d0322))) (q (q (w 0x58625981568293 0x2f8c0038149034e 0x52606984510026 0x1144009816117c5) (w 0x5662e5815882c3 0x5640ec83791d1d 0x69c08d853d1f5a 0x2f8c00381ff02c2)) (q (w 0x46e37980130e62 0x46c0ca8191034d 0x4c39880d30292 0x15c42ad40d3800e) (w 0x232c3ee820b0237 0x34a0a4c0070026 0x52400880690ae2 0xb8a034c0d30026))))) (q (q (q (q (w 0x4c35980030022 0xc10287dc8007 0x34c003801300d2 0x2b40098c068007) (w 0x4c0698003002a 0x165c22882868007 0x471c46540698b86 0x6ac04082f11d76)) (q (w 0x31c56680070ace 0x7fc0fb813d00d2 0x85c08d40698026 0x67c0c68e8b0ffa) (w 0x2b34003801300d2 0x4840b7406983fe 0x3d24586406980d2 0x236c46582250ed6))) (q (q (w 0x7fc56680070026 0x1fda056c00300d2 0x2b422b81ff1bfa 0x2b600180690026) (w 0x7d404c806511b5 0x2b409b8185027a 0x7fc56680070026 0x2cca056c00300d2)) (q (w 0x2b40cf818d00ca 0x7fc0018acd00d2 0x4da001c0070026 0x1ea00bc013002e) (w 0x402032c01703fe 0x5c00981ff05da 0x104474406580ca 0x402034c013027a)))) (q (q (q (w 0x3ef403440ad8082 0x31c05381b8818f 0x39c155804c818f 0x624313404d81c6) (w 0x34c090800081a7 0x1a60ff813d00d2 0x5c00981ff0159 0x34e0c38a8a815b)) (q (w 0x203a073c3a30011 0x16941f6848f057e 0x232c073870514da 0x1da400382650026) (w 0xfc32d40e7a2f2 0x1a8c2ff84bd09b6 0x235c00480e70d56 0x117c136826304ca))) (q (q (w 0xc1c0ff807701a6 0x2400186cd000e 0x7fc03b80d31192 0x34cc0638007060e) (w 0x24056810f03fe 0xc03280c700d2 0x34c74340ad802e 0x4822069c1ff1192)) (q (w 0x45e43b4831918fe 0x9ac3fc80411e9e 0x232c469826f04da 0x1c00981ff11ae) (w 0x34c73683070006 0x2b427a84cf05be 0x4c0ff845f00ee 0x31c0348307000e)))))))) (q (q (q (q (q (w 0x2b600b800300ca 0x232c0208ac102ad 0xc1c003801307be 0xc03280c700d2) (w 0x7fc03d80ad002e 0xf7c03a4041802e 0x7fc0508013000e 0x5c02080130fee)) (q (w 0x15c41108df8802f 0x444a5883f1582 0x156a020c0070026 0x1cc08f405780ae) (w 0x232a032c5710312 0x15c42ad806523b2 0x1c00981ff1cda 0x15c4009805680cb))) (q (q (w 0x15c03281aa80af 0x1da2020c0170082 0x42fc40579b12 0x85c839406583fe) (w 0x5402282cd171e 0x194618856f0026 0x15c42ad80070ade 0x6ac266804c808b)) (q (w 0x114400381ff0ada 0x15c402280a709da 0x146c0a38e08808b 0x10400b8003008a) (w 0x11618c921e8007 0x10400180110239 0x1c40264065802e 0x1c2b8856d0356)))) (q (q (q (w 0x1940ff80990022 0xe00b80410006 0x63a00bc0a90ed1 0x1365f1804184b6) (w 0xc02680030249 0x49402040038026 0x33c020c0b10026 0x17c07781f6809b)) (q (w 0x7fc09b8185027a 0xc02080070026 0x8940804007809a 0x32343b587f700f6) (w 0xc020804d000e 0x1fe2001c1ff0026 0xc16790310daa 0x3ec61d80210ed2))) (q (q (w 0x38e2003c3a11bee 0x1872009c6ef01b6 0x234c5478c8d000e 0x62c00980c31a82) (w 0x50c1158df701f6 0x10fa003cfbd0ea6 0x40420380d11cfa 0x3ef40fc80fb000e)) (q (w 0x32340c5805f0286 0x1e11587531bee 0x4e1d190cf005d 0x106132850d1c01) (w 0x433c13e8103005d 0x99406183a30d9a 0x1044698a8f027a 0x8ac8e48e6d1192))))) (q (q (q (w 0x234a017cc591f7a 0x7dc532818d0026 0x3ef45478c59005e 0x4e11591c91cda) (w 0x232454780030075 0x8ac8e48e6d1f7a 0xec48d4007800e 0x12046b0402f926a)) (q (w 0x124a002c0050146 0x4e41324041812e 0x249436688c0809b 0x128c539898a80cb) (w 0x3f445dd84f509fa 0xfc45a89c7025e 0x24fc4e6905f0076 0x1b34334869d0dee))) (q (q (w 0x249400180651336 0x1a7a032caa510e2 0x1db4539905f0996 0x17b42f8859f09ea) (w 0x4bc0f3874b0fa2 0x1fc23280bd116a 0x1742b484f30692 0x2494001897108fa)) (w 0x199c0328aa510e2 0x1d2c3e88e2880d3 0xe3 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,33),(2,8781632077613698760839),(3,123155973906577),(4,442401),(7,131953945624688),(9,7121280969404289523809),(11,113809185431598),(13,8701401337294232373236341236031513),(16,12550791327),(17,10469924918),(18,15100780598),(19,279806186760284986654058610719),(20,8855419053355559501905),(22,14697775158),(23,927843788490653728),(25,1117016416538828854),(26,942134),(27,10604142646),(28,940939013525403961419945697309),(29,87415134281760),(30,46525008281616232906037263574868566026),(31,16173719607),(32,5071144682122309160996954016317471),(33,1013423728632537245),(34,37783101309038718284652591),(35,29318849450099363610312729),(36,5111783786198472180038523345969233),(37,279803768724178326555627741209),(38,1022401238187196550),(40,14094114951),(41,75262753434885930347536414),(42,19647110820264355939172366),(43,1085460979356147758),(44,1139534413803561105),(45,4827691383421075819448055796711563),(46,16711778498),(47,8264983606123799126112),(49,954876933879382158),(50,11744919649),(52,136903090061409),(53,16712081584),(54,1139531114798792861),(55,15100796983),(56,1292601819041890333),(60,123158255755360),(61,8264862008383970091104),(62,121510666305650),(64,123709890977986),(65,309517350985362219609727647761),(66,16712081615),(67,5111642635039800898981600042410006),(77,9298276029017134923869),(82,130855776493710),(85,15101091895),(87,14698537099),(93,136355616604215),(94,1022433677538484338),(95,72845602992627647052497039),(96,8892285520461749043339),(100,1121528262436192337),(102,1957934),(107,1135012671697158205),(108,1008890439305085024),(110,716152614832693302),(111,5132063714481399408555423127765106),(112,116561924391106),(116,16980336815),(120,6855736721753726293639469788774425),(123,7121289991996908454002),(124,52174511276858908223245567086349860904),(125,94018043199622),(126,16643448862),(127,9335174020762168082528),(130,1032566825940000646801157218333),(131,3579082724898160951313),(132,124259512303730),(133,986401580642394259),(134,71939129979840559521726623),(137,102815008710711),(138,309512515282083774287235506190),(142,123709085466769),(145,116562125512863),(147,9224385467180545163422),(154,9335174021863827783794),(157,9187564039925631549597),(168,8265127721311874981984),(169,123708078530705),(170,9334921798840191492241),(171,13691797657),(173,104579868404599722252656671),(174,1062186709440144928164131512334),(175,544756488992145071750031548561),(177,67706708650217389018177553),(178,120960977158258),(179,12987503185538090393632),(183,14698569842),(184,1117016413451837497),(185,1121502422638174368),(187,14351832620417824284678),(189,16617317571327355649384538369299767306),(190,247603725516224686323537100806),(192,1121502421430042769),(193,2535581007247682051848164851703840),(201,1013426478418354370),(205,623994322433396009305006063648),(213,15101165762),(214,1117024664956977347),(216,4462669911486872350414054800588938),(217,27506087995559712257204246),(218,1445708812069117983),(219,121510666190962),(221,1139504723767935110),(223,27808651527870649867649038),(225,871585958248666644077842006032),(226,1085491219483205826),(227,5111761499046008215265495122182176),(229,981871585487577118),(230,614052415218981403631745884192),(231,1121528810447405224),(232,309519165923789312967666040849),(233,1071973273439879310),(234,16644595767),(235,1135044011470069968),(237,7121163875813977890870),(244,1022437525694963826),(245,16846119026),(247,16979976306),(248,1085491220019953824),(249,7121159369465101688971),(257,71946777714161043026866710741162213408),(260,309514329630138465305336471566),(264,1013396787711590534),(265,5071144682122899533368505380626446),(269,1139547609620824178),(271,8892344074404669964448),(275,9335178521613486735518),(280,102816485367922),(282,995415927595483293),(286,66498484090637877469454481),(288,619036216079869874150120284294),(291,136902889455769),(293,1071980970021027887),(296,13892763790),(298,8296297847301297351307029624668192),(302,199018853261347),(303,873790146729820294),(304,1855545175393820704),(305,873796743799586950),(306,124804368777350),(307,13578425000094364835885),(308,14905419600110310195234),(312,132505111175313),(314,98968060395688),(316,1085484072456282306),(317,14832722120),(322,1324087979945549830),(325,139104865214519),(326,8043645209524696244251),(328,2312459641489936854962547059843086),(329,8782530966035846037480816169443342),(330,86441553675610017862246425),(332,71938207548049187241558176),(333,120406859235442),(337,14228775054),(338,8892285520462017511618),(342,136905640812658),(344,123709756661963),(345,279794095989244148338743451662),(347,24181431311148993462222865),(348,264949393471234821048244518918),(349,15973703794),(354,9150593983438124146823),(355,37783101309056310470508573),(360,66195846829884246305513586),(361,102266125508746),(364,1071953479747092526),(366,64475265903537215234865257122017591328),(367,1085484072456175761),(371,62870562857093628412641416),(372,619035912999752160809158164636),(375,62265066808017147323080719),(377,16980492343),(378,68010194907110307255165042),(381,1126034062429536370),(382,136905372598445),(385,1139534413803233425),(389,71938761044959085263569035),(390,16710893622),(395,98967590600871),(405,827011653689239581709925171231),(406,12322785372643577421855),(409,86745039536134485736423450),(420,1071980970356891822),(421,9335173996571838972018),(422,477901076856384955207629643834),(424,1121517817948553373),(426,11585118260682304167978),(427,37782879876059936313393181),(428,9298280541963819688110),(429,16980516978),(431,87421510336535),(432,4868318102953192130084776423186457),(433,102266662445202),(435,71938207548049187241459869),(437,137455329632370),(438,76473745654661373446602866),(439,114859759342597481028821024),(440,15101190286),(442,5111786257847790164174259002900636),(443,4169401053257889529888),(445,120406858940439),(447,10551947481160811274251),(449,15089589791725851959306),(450,1292601819042373664),(451,136904768463029),(452,23878683284364725808521241),(454,716157013214765191),(458,309512515282083773737479692314),(460,18136064199188913963876374),(470,87421443252366),(471,195614173428586314130256011281),(472,16174768242),(473,41875550185329618828039415127968317470),(474,460559638407429735794497421344),(477,4612208495364301086752),(478,136905573605529),(479,1013430875458117777),(480,5050914236986641284683454893776922),(488,2973983),(490,9224358438433203503218),(491,981898531508961418),(492,279803768724034196522601160718),(493,309514329630138468605683499040),(496,113809521008754),(497,9150593972440189042721),(507,2431061650217814913501919617662676736611188767),(508,1139534414743093408),(512,1841990940500246534),(514,1769969634775760968),(517,1751918947952836614),(519,76473708774696118665044120),(528,14942272545964605792262),(529,1085473625619013777),(530,76171514199743421360849076),(532,14942425704640249831496),(533,309519165923766780676683456544),(534,7158178972145177116786),(538,8043712767375585828999),(541,2535581007247792759326507889188896),(542,14942313110800872046621),(546,123323420671525002857275424),(547,1072086299564918101250582765585),(548,14315123814493904920648),(562,1859699),(566,134705409581170),(569,1139531115805499549),(570,179225227747334),(572,5071144682124412166383102473797646),(584,29319402852422124786892825),(594,2028466290842674116885172300431366),(596,29319845736432572427624479),(597,12765628834200420605963),(604,12550791282),(609,8596691698436079353873),(610,279806791223253364956077490202),(628,124808731189362),(631,1085491219147604110),(633,1071970524526592142),(637,29319845682389374684241934),(654,279803768244540444497489870862),(661,1008923428546789520),(662,1080987069898653840),(665,1522279351851835410),(667,14295916658),(668,990912328840626290),(669,138003944726642),(671,14161174642),(675,11807033183448947097632),(676,614090802156015478950530842768),(678,34155733428273785071722518),(685,15100739608),(717,136905372598448),(727,40047821101527098401009962182148096029),(750,856730677555827131793854660700),(753,1585329197751197713),(767,16980598898),(771,16779190318),(789,1621361843598065704),(791,16913408201),(794,1121528812326477993),(805,27808651491859996669722653),(806,10201333784),(811,559608745709890800957484433425),(815,927820691699654671),(822,9150512881256066441231),(823,554663031657861624319338528800),(827,16845856882),(828,1139548159779283101),(829,1013393482733314071),(831,100949254013981303954333769),(832,139104933027954),(835,9298285049411066806386),(842,139104664330354),(843,1135045109437907059),(844,120410080493682),(846,15973441650),(847,1139547610761887858),(849,1126034062429274226),(854,100954160811876113608917006),(856,138555176222744),(859,15053083660431359901748),(862,990912325082046578),(865,1121520564580032626),(866,86446239720617418101612566),(871,213863065600054),(873,1121502422235340957),(891,16980492402),(892,9334921798841399623852),(894,13023964301730452537376),(896,1130536013192208592),(898,1139547610090455154),(899,34155069282441135797829663),(901,139104932995265),(909,623989487689438337708596133935),(910,9335174029558261620850),(912,14315123789751604543522),(913,1139542660073562226),(915,15089887040847405711394),(916,279807093454649707523289243680),(918,3547451),(920,1008911880251736097),(921,9335174027361251868786),(923,3514641),(925,37783396411922195417628704),(926,12765583798203610259485),(927,3449113),(929,3547417),(930,940910601038889713233245618241),(931,2398346975798534291481),(932,3547421),(933,3383583),(938,3547423),(939,100949475383917387656323089),(941,14056981969858187427872),(943,224308426063926),(944,297140067503942320619312709666),(945,3186983),(946,279806791223248854758038175773),(947,3350823),(948,1425454),(950,120410483581133),(951,39881383643377746458808254021031510048),(953,3481903),(955,3547439),(957,614084153543487826521018531953),(958,86447346399161059162128475),(960,354088633525081903613127950367),(962,1139547610761625714),(963,1135044561695432818),(965,36271648728984866989113378),(966,11584821020907001929754),(970,1139547610493157490),(973,3547457),(974,1121511768487010418),(976,213859844022278),(980,120407999996018),(982,3318087),(985,309519165923762285324668370958),(987,3481935),(990,34458075586179676921987090),(996,1139547609687883890),(1004,9187555033825217503346),(1011,8855364983771751915550),(1013,36271648728982117673140258),(1015,86441110935733452277014553),(1020,1080944184179867760),(1025,1116999922856960055),(1026,1116972981198831736),(1029,2434178864865653355518960026845218),(1030,13577312602188029632529),(1031,80273610948714),(1032,2031731),(1033,626473226892776364454813597875),(1034,9334921798841869369497),(1035,436892596644823057),(1037,8781663602815117344928),(1038,120960977551474),(1040,1878069771338743868),(1042,589297241801150067164601507900),(1043,4169401053257620783118),(1045,3383659),(1047,137452041224306),(1049,58639802117304089165480050),(1050,19647073926784454924361742),(1095,1139547610090717298),(1103,1121523863517569138),(1120,14698274930),(1126,9224218816401005461676),(1127,9224214307853307166858),(1129,927821796849270862),(1131,981864992377716826),(1133,1008886590141939808),(1134,986401580642582675),(1137,34156139261156903793066016),(1139,981868287690530839),(1143,24181431311140196295327758),(1144,1139547609687761010),(1152,16175030386),(1157,1071970524325077127),(1158,120406120915058),(1159,14698537074),(1172,9335043413625672417484),(1185,16712081603),(1196,136352327991353),(1205,23879015370781403396653070),(1238,107212048482320),(1252,27506087995559712257204238),(1259,13577312604387052888081),(1266,29319845682389375690997777),(1267,12802603372845937917984),(1269,10551947470165694996502),(1271,8264979067335235330075),(1272,1117015867118985368),(1274,3383599),(1275,1585320400517603359),(1276,2892063),(1277,1589849285690908694),(1278,8855148803293056737310),(1279,4169450602747650113553),(1287,11806425149669892284448),(1289,2482463),(1293,10551947470165694996494),(1294,86441775180659589822799886),(1295,11142315338119512449038),(1296,8080547705979137163423),(1303,7708226831593123118503808989888592),(1304,10551974489564368805902),(1305,869296994677686418),(1311,87971600752655),(1312,106692315775975039995224123),(1314,986394431937814670),(1318,5866722219609307922478),(1319,3514721),(1323,1585335794821455904),(1327,3383643),(1331,3416379),(1333,309519165923766794971609792538),(1334,1134987379708313724),(1335,6862904954082770862138),(1337,13960339658),(1339,874044004309795995606527475792),(1340,9335178522163108225184),(1348,137453719216323),(1350,16644685902),(1351,80273610948662),(1355,2048175),(1356,9224358438433606328467),(1357,3416445),(1359,9298244511517264969931),(1360,932341891298746414),(1362,1253482),(1364,16644292638),(1365,139104395681967),(1370,4868332967908058817422556051800094),(1376,1597590),(1377,16644571200),(1379,16644833376),(1383,3383631),(1385,130868618297737561342558240),(1386,3416411),(1388,1121528811319795872),(1390,23878683261842879380979743),(1391,24181431293125797785845777),(1392,1085473624679514269),(1394,2048241),(1395,1126020867820241035),(1398,19647110820264355939139598),(1403,14508844000472858901004302),(1404,106390084321065885076414496),(1406,72544330835976965502140558),(1407,3481969),(1408,1135030266030686301),(1415,87421711761561),(1420,94904624852840169098043423),(1424,9335178538109181067445),(1425,9150454358654194024600),(1428,827020116169976890161529176111),(1429,11142315338119445266446),(1432,1071971074416238727),(1437,19647221536763092773609498),(1445,14020088509751603503133),(1455,3416427),(1462,14020088508102268911676),(1463,1126002723126460459),(1465,13577366650333239574576),(1466,13893189774),(1469,14094229639),(1470,113808984039505),(1472,119860727767244),(1476,134703866200201),(1487,8818412964777934823578),(1489,1139548160517701693),(1492,3579082717203525926944),(1493,986376289995956359),(1496,8154384215269987958920),(1498,13023883251232220504078),(1499,436899193714614294),(1500,1126020317460406426),(1501,27808651491856696322809878),(1502,18136064199188913963876366),(1505,9224362949183415107788),(1507,9298244511517264969932),(1508,102258205646891),(1509,4169401060405050687502),(1510,13356005721448725102666),(1515,11806208973589243486237),(1517,869298093920854161),(1519,3579028655864109285390),(1521,1008911880251703329),(1523,2312459641490674747247342876098591),(1525,14094557334),(1526,12765709902292852490266),(1527,589322330480304826479761670288),(1530,3579082731498653351962),(1534,3579028681705518579744),(1536,3579028655864109285398),(1537,13577312604388730871887),(1540,1139516820946149533),(1542,2398324453952106733582),(1543,37782916774043986778521632),(1549,9335178535360402260172),(1550,4169450606599229636688),(1553,34155733216595806089519118),(1554,29319808793396580555415574),(1555,111225344855148633803726895),(1556,1562802403186180128),(1561,12765561280205473407007),(1573,136905372827856),(1577,123617277192009961460531234),(1580,106114483200145),(1582,111225787599529900205940815),(1584,136905372590285),(1588,7784962898852928110624),(1589,2048207),(1590,8781582533071002132619),(1593,1950076232918024206),(1594,827020117424715826828330106894),(1600,34155069322960886986653713),(1603,37783101309053012942479389),(1604,1139540462862344379),(1607,34155069282443883503108113),(1609,9224245841297908424861),(1611,19647258430245742634549270),(1618,13577366650333239771216),(1621,136905372745894),(1624,109417084915114256768811050),(1625,544757697290793403921059741836),(1626,14094033031),(1633,14020088509751939129436),(1637,9298167939323516395550),(1638,8265006121920630620221),(1640,309519165923789313519569469472),(1644,130305953980587),(1645,563003284097728541),(1646,1080987064260730976),(1651,37783396411922745173442592),(1653,1139516821147566234),(1660,29319845686869884500394006),(1670,1080987069696835665),(1674,4169450606599229530144),(1680,11806479192865622130720),(1681,13892804755),(1682,11806479192865622065184),(1686,37782879903088132489469969),(1687,136349642924089),(1688,777458686794466667999950790679),(1691,711652314142883979),(1692,616566981956874076480680189984),(1694,1126030213669077197),(1697,15571108047),(1698,309514329630138468605683433504),(1699,1117024664956977350),(1705,1288114707726852110),(1706,279803768724178321057532600345),(1707,1071970520297775179),(1711,13356357008817132494946),(1718,11806479192865420779552),(1719,117269494144196338226946082),(1725,122105197422654854925770786),(1726,986403780672577695),(1727,98967590600758),(1728,1139531114798727325),(1733,5111523776171343925250159546908719),(1735,14094557207),(1736,1657386792527667271),(1737,932356186829086859),(1740,193528878342176),(1747,869298094323531929),(1752,932325396946477110),(1755,106114617524393),(1759,1080950780377014302),(1761,10551947455322220896270),(1762,136904230830104),(1764,130855776837774),(1765,1135039062525976672),(1767,7707939638875323974224144726057020),(1768,240188176272882659873069162527),(1769,19647258443765338347929626),(1789,15168299174),(1792,124258706899078),(1799,96718234826095207838384153),(1800,138554639917225),(1802,986391685037899935),(1806,927828394320977935),(1808,4169401053257889218574),(1809,708167596529302768272017711126),(1810,1121502422637977753),(1812,1585335794820972573),(1813,1135044011470110894),(1814,12322934001327489499150),(1815,7600923336362504347663),(1821,788217906391621767),(1824,115462009774215),(1835,8265123242997524987979),(1839,309519165923789306921090285597),(1840,1080977169931051089),(1841,1135026963334570077),(1845,12322906976431257542670),(1851,309519165923789306371334471709),(1852,136354475909272),(1853,4543799555341645211360775161643040),(1858,136905372573872),(1862,1121502421899878560),(1865,41875103942605963126540732736473522208),(1867,12987016787981905813536),(1868,67707889381477186628796509),(1870,1085487370924056752),(1873,9335174027362191507637),(1875,12765628834750780792858),(1879,11585037196439035723823),(1880,13355929156955920621615),(1881,9298140884736309698590),(1884,1135026961186938955),(1890,104576031409769848825667615),(1895,86446239720617418101612558),(1900,1080977166776803382),(1904,927828388281180175),(1905,1585329197751590944),(1907,1121523863517569184),(1915,8855365002463449587776),(1921,8265069165717538734161),(1926,9298244511517264969869),(1930,9335115474518849102011),(1935,124806650757288),(1937,96718677547955176427749399),(1944,309519165923789313519502458912),(1947,1085463728873414798),(1952,8855148803289835233310),(1954,9187577554575019221164),(1959,98967590600810),(1961,927840490828922958),(1962,67705454140998943064186894),(1964,1139516821147631786),(1967,264946977058585753522872246294),(1970,1121528813534429352),(1971,16175194158),(1972,3529421553706471058399054065303583),(1977,12323352832794367016974),(1986,6490925728341436600939762757861424),(1991,11806425149670160719904),(1992,11806208974138932191257),(1993,9298140911124588765262),(1995,2398328957001978265617),(2001,13024518314303406080032),(2002,27808651491857247890653210),(2003,4543735157975533664551676160458777),(2008,27112915043),(2009,1585329197751541792),(2018,16779190447),(2021,15975173134797290864663),(2024,309514329630138465305336471574),(2031,8855274878243026100282),(2033,14020088509750865256508),(2036,1085491220019667089),(2043,11142189240628413808657),(2046,15100788766),(2047,14206428078128464511811598),(2049,136905372442797),(2052,10551893420373096783894),(2054,72541305209597127284932639),(2056,136354274689230),(2063,792356585627693820366824071199),(2064,279807093454708262015361998880),(2067,104576695564622343550132250),(2072,279803768724178326555694850080),(2073,981886976972283931),(2074,16644784218),(2075,16913465468),(2077,16644276252),(2079,309517351944682983435171766286),(2082,76167713706561583562072155),(2085,1116994973847191595),(2088,15973507246),(2089,166029410197518),(2091,1121528814205943982),(2095,1135026959979126877),(2098,309512515282083774287235506198),(2102,1139547611097333965),(2103,34155733428283682287116320),(2104,8892402627795620307104),(2106,76473745668177119258583212),(2109,32342344752912628957028366),(2116,9335169500120178032760),(2117,9335178535360402038965),(2118,869298093987930257),(2120,1080966172666880043),(2122,7600896314764337471503),(2123,8855364976073895190575),(2125,136351924568119),(2126,16644522042),(2128,106114214731921),(2131,869297544030847121),(2136,16644964464),(2140,9150566947541339070491),(2147,9298086840441269624910),(2151,1121502421430018193),(2160,114857251103380087652335676),(2161,264946977058585738679398121486),(2163,37782510941167465194053654),(2167,8043649714780571410522),(2174,9298140900131283918875),(2177,5718927555996428787734),(2179,136355549823183),(2182,1135009369000632363),(2189,279806791223248854757232869407),(2192,9150593983438795243670),(2193,869298094524932263),(2196,911199131667582832104218394685),(2225,8855446057364291846193),(2228,76170370064718250629636177),(2232,136354542321688),(2235,1932106369059119136),(2241,36574175444396339576037408),(2242,13614206068893428342816),(2248,1139531116342124698),(2254,37783396411922745173434400),(2271,121510666305743),(2273,37783101309046414865981457),(2276,87971601719431),(2289,6862837375893064073265),(2307,104581381537576550012780570),(2315,2031722),(2319,37782879758955350617096239),(2328,8458787380978076171463203540525082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577927 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d40d08bb900b9 0x3b8c3ed87550fde 0x1b34572816f138e 0x21c4492800312e2) (w 0x262c0328769154a 0x22d2039c6ef00d2 0x271c27e803b0082 0x1b3401f81eb02de)) (q (w 0x24940018073127e 0x1943b480691316 0x1da4001854c8083 0x4bc034898b00ca) (w 0x1ce5528871124a 0x1b3401f83b1127d 0x2dbc1804075924a 0x19dc1cd838f0fb2))) (q (q (w 0x7425240a18d9a 0x53c08c81170916 0x1ab45e580a1029a 0x2a9443889b311c2) (w 0x1ddc34e80650ed2 0x1f4456787db0e86 0x324c44885a70bde 0x1b3403988b50cee)) (q (w 0xc4cd8971124a 0x10403a89c709fa 0x212200ec0691316 0x1fc04581f9046e) (w 0x262c0328769003a 0x271c03988b500d2 0x14bc720401d80ea 0x5a40ce858b101e)))) (q (q (q (w 0x44c34e8617003a 0x169c2f787d114be 0x22d433b8c931122 0x25c449286cd00e6) (w 0x271c27e80031336 0x1a44c5804100ea 0x21240188656803b 0x2fd40b4838d03fa)) (q (w 0x50c24185650a5e 0xe3c01e40318006 0x7f4424807f07b2 0x21c44d988e103e6) (w 0x22d40328769154a 0x1f6c3a1892500e6 0xc4cd85a70bde 0x262c03a89c709fa))) (q (q (w 0x25c402e84bf00d2 0x3d3a01ec04f0082 0x2e7c30f83e52246 0x1aac36f86db1fc6) (w 0x158c44782fb139a 0x203c0ce803d0ac2 0x1da400e86c30062 0x2a6c089869d00ca)) (q (w 0x22442d385ef0fa6 0x1cc45a86771926 0x266c4b889250d9a 0x1d44e384fd0006) (w 0x76034898b0082 0xd7c424807f07b1 0x1da4001819d03e6 0x233a01ec12900ca))))) (q (q (q (q (w 0x14bc2748bf502d2 0x203c24180310aca 0x740948397007a 0x44c03287690006) (w 0x19dc64988910b4e 0x1d44e38073116a 0x266c4b889250d9a 0xec49f401d8082)) (q (w 0x271c03988b5003a 0x76492800300ea 0x1bf452b4031a42e 0x7600e89a8807b) (w 0x10620d871d0881 0x249a027c9ef1329 0x244c44089251cee 0x339c49540659236))) (q (q (w 0x35c5638ac3125a 0x2ec0f087311602 0x3f12034c81106b6 0x1cec56340738bfe) (w 0x2b0c495903707da 0x2044039909d00eb 0x20441ad40738176 0x28e11e81568143)) (q (w 0xf9449f8d2d1072 0x169467383f70002 0x5fc87e8933128a 0x13740b4804f051a) (w 0x24e4813893e814f 0x272c82f919c815b 0x2b45f389a912aa 0x7943a68ad51d26)))) (q (q (q (w 0x1da404b80a1014e 0x13740f080bb00e6 0x40d4001881100d2 0x40ec29285ae80d3) (w 0x20c01284a7106e 0xd6c5619037242e 0x2ec84e817f0cc2 0x40d400180691022)) (q (w 0x3a7406a8bee80d3 0x19841b88dfb08fa 0x46fc10f40738a26 0x1ce289856700e6) (w 0x30040ab812f10ed 0x37ea041c9af12fa 0x1a454640a784be 0x3648228c3280d3))) (q (q (w 0x1d345f58ad50272 0x2d44e48a1b0a5e 0x39e425884a300fe 0x11f45c08a7309e2) (w 0x300483289b08163 0x14dc4ac8beb0252 0x13d4284827902ae 0x2c60bf86610162)) (q (w 0x1fc4ac830f00a9 0x144c1b885711d3a 0x4274561817f0162 0x2c603480a11022) (w 0x14bc5f58cb50099 0x128c03f83491392 0xc2c27884691cf2 0x11f40f08b8114e6)))))) (q (q (q (q (q (w 0x41947e88950809b 0x25645f58129010e 0x142413c81570a6e 0x198402684f50a2e) (w 0x32d405c40878ed2 0x3a74185853b01aa 0xdc40398c6b03e2 0x6dc84e80870a26)) (q (w 0x284408866108fa 0x1ce0f080b100d2 0x24644c088030f01 0x1cc4a589331b92) (w 0x40d433080a100d2 0x12243c540698006 0xfa41f38aff101a 0x2b7c647875100aa))) (q (q (w 0x213c50d83290a02 0x1ce476817f0cda 0x2bf4282807f17bd 0x441a043c9af109e) (w 0x1fc05240a188ca 0x2d603490b08163 0x42740bf8c01158d 0x3b1452f82608173)) (q (w 0x23c20087c30a66 0x129c6e888ef0b42 0x2e409981311396 0x2b1c27e88ed1256) (w 0x23e84e817f151a 0x11c452f815b0ac9 0x129c77183770fa2 0x1b2c6128129124a)))) (q (q (q (w 0x2a3484e84fd011e 0x2d44089035158e 0x25645eb8896811f 0x1e4481b830302a6) (w 0x24ac4be874b0666 0x2e414a91708173 0x5fc546892b00e6 0x34bc181903680e7)) (q (w 0x5fc7af8c970b62 0x151407840c387d6 0x297c3e18ec51866 0x4b43c882c30802) (w 0x21745eb8b3b0256 0x5fc253830312b2 0x9444088c31232 0x31c643892c818f))) (q (q (w 0x9441b88810186 0x320403986cb1232 0x2a3484e84a702fe 0x2d40479217206a) (w 0x340a240739022 0x1412880a507ae 0x20da002c6670152 0x2bf4365807f1846)) (q (w 0x2b1c23e90b1010e 0x460c041892a801b 0x1da402684f50a16 0x784563800d000a) (w 0x5fc23e90b10cce 0x2e8c217400da06a 0x40dc26587910bfe 0x45453991bf0e96))))) (q (q (q (q (w 0x1fc4ac81931436 0xdc42b885670356 0x11f46a38455001a 0x20440349035213a) (w 0xc56180730cce 0xe9c3938444801b 0x180c3028c0280d3 0x55c27a876c80e7)) (q (w 0x23e05d892a8107 0x3b8c6008fcb0fb5 0x251444b816b07d6 0x159205ac4fd1256) (w 0x20142318483058a 0x14e435e8bc315ce 0x2762061c16f03d6 0x167c2e68e971482))) (q (q (w 0x26bc4a280b50186 0x23c4e889911396 0x7841f18811001a 0x30040418876811f) (w 0x11e4be816b008e 0x15d43ed879b203d 0x25f42cf82350bda 0x5bc6c780468107)) (q (w 0x24345be40479256 0x1af40b488051802 0x4a405785cd2322 0x78a05ac16f17d6) (w 0x5940b480c38666 0x2d44ec83ed0106 0x24ac0b78beb0252 0x26bc0478047112e)))) (q (q (q (w 0x20440f083e3128a 0x23043b44047801a 0x23e365802c8107 0x1e1a05ac13303cd) (w 0xb2063c1eb044e 0x13d459840cf8176 0x5a46918c0104ca 0x11a068c1290cce)) (q (w 0x2b0c0068811011e 0x344088900808f 0x78c2b8867a81a7 0x5a4640884f0172) (w 0x20440e81650946 0x427404790b1005a 0x20440638047151a 0x2b0c06981e1001a))) (q (q (w 0x204158881c8173 0x78440880c701a7 0xc05c8047001a 0x11e2d3864a801b) (w 0x5fc0bb89970e41 0x274410989ae8173 0x3663e88a5681ab 0x16947e88d571775)) (q (w 0x214487e881681b7 0xb7a073c9b11326 0x250c02e40ef8ad2 0xbfc5098ece81e3) (w 0x1da41298e1d1966 0xc5c801832f0aee 0x134c18782a11d46 0x3a148368653099e))))))) (q (q (q (q (q (q (w 0x18b40f080f108d2 0x3c60068cab04fe 0x198407886970e2d 0xce47b240f188ca) (w 0x250c077859b04e2 0x35c5d4871a8203 0x40407841039602 0x2082078c00d08ca)) (q (w 0x77c3c98b0101ae 0x1b8c1cd83811f0a 0x1da2080c2ad070e 0x73c65986350206) (w 0xbf41298101084a 0x166c1878f0d03ae 0x2f1c2348c4b0c8a 0x15dc316835b0cc2))) (q (q (w 0x341ad81e101ce 0x24d4696893e8203 0xc3c6928839126e 0x3843ed8e850f36) (w 0x39ec31780e713ee 0xd6c08084f50a56 0x34078894303c2 0x425401f8ee081c3)) (q (w 0x40c0ee816900aa 0xe6c1c087011e1a 0xe1c3718ae50dee 0xce40e78769055a) (w 0xbf42cd8271061e 0x3c4316866103c2 0x38407780e1001a 0xd202ac00d1286)))) (q (q (q (w 0x414c14940e18d9a 0x11242f640e78eee 0x3c6192843281df 0x24d2080c39d0171) (w 0x1d1c43341039fbe 0x43e4857707ca 0x40c0bf83c109fa 0x3712087ced90052)) (q (w 0x247c07f83e50e8e 0x6c3f940ff809e 0x217c2fd863d0742 0x1ccc2bb81350c8a) (w 0x244c463893b0002 0x24fc49b8935094e 0xda449087608227 0xa5c1c8825905ae))) (q (q (w 0x10c421783cd0796 0x30043ed879b0e5a 0x43e483e513ee 0x44e089817f0da2) (w 0x21a41f281b51f21 0x247400085770f92 0x3fe07f810f0226 0x137c1c889e717d9)) (q (w 0x274c1998a1d13d6 0x4382087c17f09fa 0xccc4f583910eb6 0x3e4c4c983ed02fe) (w 0x3b640148103021e 0x3c61cf80f0821f 0x1fa4134826705b9 0x5e41b784210816))))) (q (q (q (q (w 0x24e04980b48227 0x3c404981130159 0x297c57f8a9b06fe 0x1f543e9879b0eaa) (w 0x16942f787db0fa2 0x251c49a89411226 0x2492056c93b118e 0x249c1f685a514d6)) (q (w 0x2d60bf892d1236 0x3c61ed83911fa1 0x3c4612812f0d61 0x43c36880ad016a) (w 0x24c08040ad81fe 0x1f6c3cd87551a42 0xc9418f80c313ee 0x23544cd864711c6))) (q (q (w 0x24e49b83ed133a 0x34049857711cd 0x2b44c189a3123a 0x15407080ff021e) (w 0xe5448f4093801a 0x24e44ca804f1362 0x15407080ff0126 0x89c10d4055801a)) (q (w 0x15dc0a2409383d6 0x2b600580151582 0x440a05ac0e90ed1 0x217c061cbb9025e) (w 0x20bc081857700ba 0x3a6016816f03d6 0x3c65dc81690e8d 0xfb42bb805d10e6)))) (q (q (q (w 0x24c0b781eb13a6 0x30c43c40ff83c2 0x5bc0f5857700ba 0x3002061c1e10126) (w 0x1f6c0b4879b1e46 0x30c02e8ee31772 0x5bc0f580ff09fa 0x17407888668187)) (q (w 0x30c4c983ed0aee 0xb4049890101d2 0x7ac41781e102de 0x30e00680e100aa) (w 0x42e464083bf109d 0x42c481a84a712fa 0x2ec90b86cb151a 0xefa078c8110002))) (q (q (w 0x24b481f865f2022 0x2f9c3b48a970bfe 0x244c01289251102 0x3c448c891d1236) (w 0x320442740f19022 0x16540b484a305ea 0x42c40b780810b32 0x49c05d808f151a)) (q (w 0x784078881103d6 0x15bc0788811005a 0xd541f880b881e3 0xa0463a83cf1d5e) (w 0x1edc12b83930506 0x1d343a88fff14ce 0xfc8048097057e 0x17c452b80288173)))))) (q (q (q (q (q (w 0x1edc3e88c750053 0x3fe0f387510e96 0x210c5ed90cf21dd 0x122080c9eb0d8a) (w 0x1f442f88ee30052 0x3fc04481010e96 0x2e43b4866900f2 0x12601f80f1003a)) (q (w 0x260c4c290e71325 0x41d2024c0f10092 0x1a0409a87c911e2 0x5fc2d284c48173) (w 0x239c435887910e6 0x219a07fc01d0aee 0x4bc07f81018aee 0x2e4078803f0092))) (q (q (w 0xcd41b340498002 0x1d5471187690cd2 0x295c44187db0486 0x24d40838839176e) (w 0x2e44a389370b4a 0x3fe07889390002 0x3fc097857710bd 0x39ac90b40498092)) (q (w 0x17fc54b8769012e 0x33e43a8809b0f6e 0x2b1c27e903503c6 0xb4c172908c8137) (w 0x19a419a830900b6 0x213c03f80970ed2 0x1d9464088ef2076 0x4bc4e58877094e)))) (q (q (q (w 0x42c485c84fd0136 0x1b2c546909d206a 0x1240788ac70176 0x247c52b892c8093) (w 0x3da4492405b923a 0x246c02d85ff152e 0x24744f5874b0fa2 0x1bdc81b405b9226)) (q (w 0x100407a83ce8137 0x1f441848445056a 0x1fc00f83350e5a 0xdfc41b87cd14be) (w 0xe146968bed21c6 0x19a437b892d0b4a 0x24945f384a70ed2 0x2474078891f00b6))) (q (q (w 0x244c49090331236 0x1b3400fc0491186 0x230400fc01f006a 0xfc0b780d48093) (w 0x1da404b808f213a 0x1b340f580f10092 0x21ca024ca8d003e 0x11c41ac886b104e)) (q (w 0x1742b28d3d0aee 0x4a4097816f0126 0x25c41780f103c2 0x7c0f58a970ed2) (w 0x3ac202dc6cd0092 0x35649c89b119ba 0x3a4848878d1655 0x5a41ac80d50426))))) (q (q (q (q (w 0x17ec5dc8d3d003a 0x5bc084809300ba 0x1d445338b5f0ee6 0x25c02d81e70e9a) (w 0x1da441780f103c2 0x12400f81eb152e 0x4bc080405b8d9a 0x78c1e88cb081ab)) (q (w 0x740b48359057e 0x1742fd8bb91a7a 0x7840b781090126 0x7ac54b8769105e) (w 0x1b3402d80d5126a 0x12600f80f10092 0x7c024802d006a 0x12613280a6803f))) (q (q (w 0x1fc4738a1b10bd 0x4a409782510aee 0x37242b4806280b7 0x364c02440638cce) (w 0xa4425187691216 0x1fc297853f1392 0x9445f5891d124a 0x199c094847d005a)) (q (w 0x244c48c80e1003e 0x17fc54b804c814f 0x17b42d284f5206e 0x13633385e90be2) (w 0x220449280390135 0x1f440268ac70066 0x1d2c5338ad51536 0xb448e89eb0e9a)))) (q (q (q (w 0x38400f8667014e 0x1f4407740339226 0x3004367874b0a06 0x318448f89eb124e) (w 0x1742b7891d2066 0xcc36880a7005a 0x7c48c89211226 0x27ec151403381c2)) (q (w 0x5942cf85550bda 0x2fac09480af01a2 0x4240698ac702de 0x38400f81e1018e) (w 0x1da469889ea8137 0x1f6c00287550e5a 0x7842f4804d010e 0x274481a847d0cce))) (q (q (w 0x4222026d2170d96 0x412c2ff870f1b6e 0xe43219037056a 0x2d7c54d84a30996) (w 0x1d345398a6715aa 0x40ec3be85070bea 0x10c2b881ab1036 0x17ec90b804d158e)) (q (w 0x2ec4be90b9220e 0x199c0f086cb206a 0x38404d847d0066 0x902021d09d003e) (w 0x15dc0318beb196a 0x20bc2b9805d02de 0x38400f81e103d6 0x140c0bd404d8086)))))))) (q (q (q (q (q (q (q (w 0x2b545ef81bf0956 0x21cc3a6817f0a5e 0x2fac00e886d10ae 0x4a4097805b11ce) (w 0x15dc2b7804d0066 0x174279807f18c2 0x199c0f08043015a 0x3ec202dc01f08fa)) (q (w 0x268c2818bcd0852 0x122043c997133a 0x140c65a87bd01da 0x6cc4e189d30a5e) (w 0x740438a570b42 0x29cc05c84a300c2 0x17c42f684f50b3e 0x1d343a58b5f0fa2))) (q (q (w 0x134070805b03ce 0x1fc63084bf0ade 0x10c056805d09e6 0x7c23e866703c2) (w 0x2c641c98b2a80b7 0x1dcc00e80790ed2 0x286c3a6875114ce 0x1fc2b7805b132a)) (q (w 0x784056805d09e6 0xcc026847d0cce 0x251a00ec01f0086 0x17b452b859f0172) (w 0x217c518874b0fa2 0x1fc00e89371272 0x1742b7857709e6 0x10c026847d015a)))) (q (q (q (w 0x7c33380e10066 0x4fc024401d83c2 0x2a4296401f8272 0x6b2019cb7514e6) (w 0x239c639404388aa 0x2f7c2f8817f0fb6 0x76001801c809b 0xd8a018c0311351)) (q (w 0x16e44787050a7e 0x21e48e900d1235 0x22f432283591b7d 0x29e33386f68137) (w 0x1c1444781111465 0x15940a080488153 0x380405e854f18da 0x126333847d086a))) (q (q (w 0x2e410d84cf00f9 0x12bc267881c80fb 0x46fc0d840af8eda 0x13cc2858077013a) (w 0x28ba03bc66708fa 0x21ec1f2807713fa 0x2bfc54d80390dfe 0x1f543e9872d14be)) (q (w 0x295c6df87db0fa2 0x22b445e8ccb116e 0xc400e88a3115e 0xe409180488073) (w 0x214234807d015e 0x7407e86cd00ba 0x1de01a890e8073 0x434024407d8072))))) (q (q (q (q (w 0x742024c66708fa 0xc6c0e8409d861e 0x12401c80348173 0x7401c88a100fa) (w 0x41c477381ce8073 0xa6203ecad90c5a 0xedc06f40bb866e 0x1047a240c79812)) (q (w 0x1c5c05486810c22 0x7407e80418bfe 0x7407e40a98d9a 0x20c48e180cc81a3) (w 0x22f472f887b00a6 0x228c45588b70fce 0x34e0f58717003a 0x4240b781e906e9))) (q (q (w 0x34c0f5856905a2 0xc4366803901a2 0x27422040d38152 0x3cc402983e51062) (w 0x22b47598ab5117a 0xc400e88ab116e 0x27601d894680a7 0x35649b80b91071)) (q (w 0xec1a640df8076 0x27604e80df0ed2 0xec3b480d5128d 0x1b4c04e8e8d0662) (w 0xec4a040138026 0x1772009c013013b 0x297c57f8a9b145e 0x3a5c3e887d50fa6)))) (q (q (q (w 0x4c04e8e6309fa 0x34c0688053005e 0x4e05480310072 0x21140a8807b0e35) (w 0x26144d8876902c6 0x2a400988af00f2 0x3f2009c039003a 0x1f2017c01d0e16)) (q (w 0x4e00980d10cc2 0xd2029d1770fe5 0x31c6bf40798026 0x247453c87652076) (w 0x1c8c020802d0002 0x228448d89130bfe 0x247c4938031003a 0x3748e188368083))) (q (q (w 0x2a645228bab149a 0x3a5a03dc91b03d6 0x1ec48e85a514ee 0x3b64020892d00ca) (w 0x246c48f8913124e 0x106018801d1142 0x2ec337407b86b6 0x744508ae103b6)) (q (w 0x1cf452f80d880fb 0x244c330807d1102 0x1694018891b094e 0x24b4480891f123a) (w 0x4c03c804100f6 0xec49940138072 0xe600e80131152 0x23c43c284d500b9)))))) (q (q (q (q (q (w 0x18443ca8f45086e 0x1a04417805b0dee 0x34401c85ff0e46 0xb1c45b40418d9a) (w 0x1ee22c86b680f3 0xeec5b683ef1015 0x329446088ad1d66 0xc8457f8a9b0ed2)) (q (w 0x1f543e98f41064e 0x20c44fe85f113fe 0x36fc03c887b0486 0x226c45188b7117a) (w 0x1e6368801d1162 0x202a03ec03b1105 0x2db4193832107fe 0x2a6c6528b731696))) (q (q (w 0x17bc3ea87d315fe 0x20e432385b90a0a 0xec49d88c7128e 0x8dc11686d100fa) (w 0x344020803900f2 0x1e404e86cd0062 0xc436680390082 0xec49c403981a2)) (q (w 0xe600e8039115e 0xcf40e7402f805e 0x18b4366889f00d6 0xbc708801d01fa) (w 0x2dc3b4402f8072 0x10633587688073 0x1da203cc2f71c01 0x3cdc3b4407d9c76)))) (q (q (q (w 0x2a617b8e2a813b 0x233205bc2f71065 0xbdc46e40bb85ee 0x34e25c8768818f) (w 0xd2205fc2f7017d 0xbdc82b40d585ee 0x37617b82e681b3 0x1da206fc2f70a91)) (q (w 0xbdc37c40e99556 0x86010876881db 0x458a077c1ef0ed1 0xbdc82840f185ee) (w 0x26e17b809a81eb 0x1da2002c0050ed1 0xc01740338066 0x1da07fc925005f))) (q (q (w 0x8c0534077805e 0x2448c8013045a 0x406017801d1142 0x1f443e9872d0209) (w 0x1dc48e8e290fb6 0x247c4898101125a 0x2464009822d1102 0xbc00e88a10012)) (q (w 0x6f41e6407781fe 0x293c0ae80cb1d2e 0x1dc43ba8a670e6e 0x22c493831b143e) (w 0x1c5c05a86611792 0x244c11688810dce 0x1dc48d84ff01fe 0x24640098237106e))))) (q (q (q (q (w 0x247c00e88a10012 0x8c48040b5805e 0x8b405a892d00ca 0x2448c801300ee) (w 0xbc48f801d1142 0x2d66148ea68047 0x8c48e81750b4e 0x3fc03b891b09fe)) (q (w 0x8b411b8881106e 0x24450891f0026 0x7401789131232 0x8e36680a68027) (w 0xbe009856f01a1 0x3ba03bc00103e1 0x16c453540cb8d9a 0x3fe48e80d182ea))) (q (q (w 0x20dc27a831b056d 0x2474253805907f2 0x29c5e4891b005a 0x249411d891901de) (w 0x228449586c9124e 0x166009802f003a 0x8ec48c890f0091 0x74450892b0d92)) (q (w 0x24aa024c02f0026 0x12448d80ff011e 0x1b2402c892d07e6 0x944408913124e) (w 0xbc492892b0026 0xaec024807680b3 0x24ac02c86610d92 0xbc450823b1232)))) (q (q (q (w 0x4c2b78013003a 0x1e245278a568027 0xbe003883a803b 0x8a4587807d14dd) (w 0x17422880328093 0x4c1d988ae8067 0x1de2d28d3880b3 0x36c28280171075)) (q (w 0x25744ab894f1fa2 0x30c49c407d92a2 0xfe206dc013125e 0x2c8207fc239023a) (w 0x17fc382805b06f2 0x15bc84d405b8d9a 0x5c8f18c0c8203 0x15a40e9885f00fe))) (q (q (w 0x24bc06d847d0aee 0x33484e89410026 0x11f427980328207 0x592082c0cd0072) (w 0x24dc4418107831a 0x3cc4412859f0b72 0x20243cd8f84821b 0x217c19489d70742)) (q (w 0x35c00380491072 0x228c0828935021a 0x24bc36689390206 0x32c4a386470026) (w 0x33484e893f1282 0x36a024d09d0ade 0x40e45186f70cce 0x191452781670d3d))))))) (q (q (q (q (q (q (w 0x4167c787290f32 0x1e142cf86452041 0x41608283e50f92 0x15a408180bd126a) (w 0x24bc366909b00b6 0x24e402489410026 0x15dc1da89368207 0x1b3406d805d015e)) (q (w 0x251c49c83191266 0x12408186cb128a 0x36e009892f1282 0x17423480bd01a9) (w 0x41c49b40d58cce 0x408406b859f0b4a 0x228c06a89350e52 0x1b2c323894501b6))) (q (q (w 0x1b3449c8103128e 0x4c497893f1266 0x12608080491282 0x22c280863b09c5) (w 0x12206bcff713ae 0x3407e40498006 0x293c2f140db8026 0x30a080c4330f32)) (q (w 0x24c14641038026 0x40c77b8e2f17be 0x32c0f086f70cce 0x24e36680db0026) (w 0x25444d482bf0edd 0x18443ca839b0126 0x4c0f086f70cce 0x36c02d80490d9a)))) (q (q (q (w 0x414455405b8196 0x24e45288af116e 0x8c049803b0091 0x1b3406d80cb00b6) (w 0x1f2011c0030026 0x15dc0578861025e 0x2182019c0cd0066 0x5942bb81690922)) (q (w 0x16e009894b06a2 0x253c14685a50169 0x253477b81c700b6 0x1b3401d88a50066) (w 0x25744aa80db0092 0xc00989510046 0x295c4fc82948067 0x15dc0578861129e))) (q (q (w 0x253a03ec94b00ba 0x38bc0e3805b0412 0xcc0f0807d1dee 0x8c06d895d12a2) (w 0x16e00986cd0092 0x3bdc8e1802f038d 0x16c45280d5129a 0x252c06d80490d9a)) (q (w 0x8c4ae895512ae 0xc019801312a2 0x1fc1598850805f 0x13cc00283a1025e) (w 0x17423e8879015e 0x4c45e80c30aee 0x12a2019c0ad019a 0x45a453988430946))))) (q (q (q (q (w 0x1fc02684f50a0a 0x11f405784f3000a 0x4c061857700ba 0x33401780230d9a) (w 0x12401d80db015a 0x2bc0028058809b 0x8c366805d08fa 0x12401d80db015a)) (q (w 0x128c0298bcc800b 0x332c084881d0bf6 0x144558f310b3e 0xcc1f6804d116a) (w 0xbc06d80230d9a 0xd82002c0490076 0x1744398033815e 0x274c45b80c30aee))) (q (q (w 0x4c01d80ad000a 0x36c01180490d9a 0x13c7d34005805e 0x15dc02e886b015e) (w 0x36c02486cd0026 0x13601189b112d2 0x21ac5dc81691f4d 0x7ac0b7857700ba)) (q (w 0xec457804d00aa 0x4c00289691362 0x36c01180490d9a 0x1fc6064005805e) (w 0x11f443c88bd09e6 0x199c2bb80d500ba 0x3b8c4c9404d9302 0x443456987db009a)))) (q (q (q (w 0xc6406d80230d9a 0x266a026c005005e 0x21c445a80af052a 0x25c42bb80d500ba) (w 0x13c771898a809f 0x1e443cc874b149e 0xc640268d25243e 0xbc06d80490d9a)) (q (w 0xcc45b404d800a 0x15dc06a805d10e6 0x25d401780db0d9a 0x22da019c02313a6) (w 0x13401981030076 0xce002802f0092 0x26ac4d480451361 0x8c02480050066))) (q (q (w 0x2b0a002c003005e 0xe41b840238ade 0xce2b780da805f 0x3d9c1794005800a) (w 0x194c02e403b800a 0x86c1b6404581b2 0x11423280850093 0x36c00289330076)) (q (w 0x4ea01dc005007e 0xfc4974045845e 0x24da026c0050026 0xc3c2bb83b50576) (w 0xfc4a3893900d6 0x1406d86610076 0xcc00186cd009a 0x2282019c035000b)))))) (q (q (q (q (q (w 0xee0028013001a 0x1bdc04180751239 0x10400980a11226 0xad407c403f800a) (w 0x1742318062809b 0x14e0028919009f 0x4041cd84c30f29 0x14c00b88370652)) (q (w 0x247c4938013122a 0x14e002803f0066 0x4c41b85050335 0x13a02cc005124e) (w 0x247c0298059002e 0x5e002803f1232 0xc7c55082b50405 0x2db46078829061e))) (q (q (w 0x24741f686470b4a 0x228437b82bb125a 0x249c48f8925002e 0x4c48a89131242) (w 0xc0198041000a 0x22842b7800c802f 0xbc0028013002e 0x2140064017802e)) (q (w 0x5c00980051142 0xf40528958801b 0x244c0098915123e 0x16ba017c005125a) (w 0x9427788810946 0x1dc017403d8a26 0x2474496803d123e 0x3401c82bb0dee)))) (q (q (q (w 0x4c48a89130066 0xc00b8041000a 0x247437b8074801b 0x24ac019808f002f) (w 0x199c00280131226 0x2cc05e8078805f 0x3436483710ace 0x14495802f0076)) (q (w 0xd437b402f8006 0x249421d892d0cce 0x244908913122a 0x3400289270026) (w 0x5ac5e48dd28073 0x247c012888107d6 0x245449383190072 0x1445080091226))) (q (q (w 0x247201cc013001a 0x1bdc0f5892d00ee 0x4c48a8717006a 0x198c00280091226) (w 0xe9c0be403d805e 0xc4c048808d0256 0x2ef41cc8b3b0622 0x15c442e8bc91ba6)) (q (w 0x9444083eb02d6 0x228401c803d123e 0x244c46189210012 0x340028013122a) (w 0x99413186a28073 0xd406a403d86d6 0xe401780051232 0xb402a400d801a))))) (q (q (q (q (w 0x1400989151142 0x9c68a402f801a 0xbe070802e804f 0xd600280131229) (w 0x24b402c800700c9 0xbe017800d000a 0x73201cc03301de 0x34002803f9db2)) (q (w 0xba020c039006a 0x34002891b020a 0xcc01c80350082 0xbc0028926805f) (w 0x24b2017c005123e 0xfac492891d01a2 0x2044440808301de 0x245448980251236))) (q (q (w 0xbc00680050026 0x374a01cc005124e 0xfac48e8bc902ea 0x204418c8881005a) (w 0x4c48a8913004a 0x249c01c802f000a 0xbe017856f000a 0x20dc4408bc9075d)) (q (w 0x245448980251236 0xe600680050026 0x247a017c003005d 0x3400280130186) (w 0x228401d856f006a 0xb201ac003000a 0x5a01dc0050066 0x140098913019e)))) (q (q (q (w 0x5e01786610066 0x1e4c2d8923106ad 0x3bc217892d0f22 0x3fa40f8803902e2) (w 0x247449281752022 0x9444083eb0076 0x4c48a89131236 0xd4017800d000a)) (q (w 0x5e00180170066 0xa5c18e804d05b1 0xf6c6a2807f061e 0x1c41b84ff09f6) (w 0x24b42d283ed003a 0x181c49285ff094e 0xcc01780351ece 0x24844898013122a))) (q (q (w 0x247c006891b0012 0x76002803b123a 0xbc02480071b15 0x245400b8033006a) (w 0x3448d89130026 0x1401d891d123e 0x31441b401d803a 0x15c21881c10bde)) (q (w 0x2f243cd87490fa2 0x11c3e68a5f056a 0x5d449284a71d4e 0xfac01d891d0b4e) (w 0xbc48f801d1102 0x244c0098915006a 0x14006891b0012 0x1062bc81c4803b))))))))) (q (q (q (q (q (q (q (q (w 0x3d9c37b85af1259 0x244898013122a 0x129c01a80451102 0x246c01d891d124a) (w 0x740208005001a 0xce0178033002e 0x2f247f4859f1f49 0x249425380330072)) (q (w 0xfac01d891d02ea 0x246c00e80451102 0x4c48a89130012 0xd4017800d000a) (w 0x160028919002e 0x33644094009801e 0x11cc03685cd2322 0x1437781970826))) (q (q (w 0x3e1188004801b 0x12009c4030009 0x10b40024017881a 0xbe0d28004803b) (w 0x12019c1970009 0x67400240358342 0xee0cc80048073 0x12020c4070009)) (q (w 0x1ba4002404587ba 0x1363778004808f 0x12027c6770009 0x104400240538812) (w 0x15e40a800480ab 0x1202cc3b10009 0x1b0c002405b9912 0x196675800480c7)))) (q (q (q (w 0x12036ce150009 0x389400240759b02 0x1e63ce800480ef 0x1203ecf590009) (w 0x103c0024083a14e 0x2366498004810b 0x12047c0b70009 0x42c002409185d2)) (q (w 0x2ce51080048143 0x1205ac0bb0009 0x35f400240b7818e 0x30e06980048177) (w 0x12062c0f70009 0x3c5400240c78846 0x33e0b980048197 0x12068c0e90009))) (q (q (w 0x55400240d381da 0x86010800481ab 0x1a1a002c05f0009 0x261a02fc04d02de) (w 0x169c753407380e6 0x30c366803681b3 0x373c01840378042 0x433c62c82748187)) (q (w 0x34c1be908a81b7 0x3d4a023c277008e 0x352069c1810106 0x3ff445740d58492) (w 0x1fa4133826881d3 0x34e06780d281db 0x3a2077c2b90601 0x92a074c1cb1c5a))))) (q (q (q (q (w 0x199c6fd8d43054e 0x36006807481ef 0x1d61d483f5085d 0x95200bc0171641) (w 0x1114188831300d2 0xc02034c7910fa2 0x1d9c1c182850582 0xa1407740f9825a)) (q (w 0x3be1898d6f0ec6 0x1e6c07783a71ad9 0xc4c07c84450fb6 0x79480480f3025a) (w 0x27d404b80690e96 0xff421540ef80d2 0x1fe457c88da81e7 0x3e646b8a6d11a6))) (q (q (w 0x220448e80d91249 0x8dc8e440d99236 0x3ce2d880f28203 0x27d45678aff01ad) (w 0x219c1d0891a8207 0x12477b85f0820f 0x1d2c3e880e11586 0x253448a88a50fde)) (q (w 0x2f8c4a8803710c2 0x295c40e894e8213 0x198431681d7153e 0x2b0c2f884f51dee) (w 0x2544070810912ba 0x22943f7874b0fa2 0xdc430894d122a 0x4147aa410997c6)))) (q (q (q (w 0x38402480090632 0x2b1a082c037012e 0x414383803f807e 0x4160708009006e) (w 0x260a085c0e10435 0x383c3cc810b0036 0x219c48d8a8d020e 0x4144c388d1130a)) (q (w 0xd6c07080370012 0x6e0848be301c2 0xb476c87b31239 0x1c1c492892d123e) (w 0x25c07080090632 0x1f6c52b4105806e 0x247c01680e7123a 0xc3c56e8921125a))) (q (q (w 0xdc04b80e100d6 0x1a43a58a3081cf 0x2b744df887711da 0x295a034c0970d96) (w 0xb4077891d1f46 0x1a4461892110ba 0x25645639217206e 0xdc070810501ce)) (q (w 0xf540508d3680d3 0xa4050c04f0536 0x1d2c52781e302d2 0x2470787910f32) (w 0x4245f180e1006e 0x219c0978993130a 0x3e4c2f640299236 0x1e6403c8a4f02de)))))) (q (q (q (q (q (w 0xd1419f84331e3e 0xa403580a9061e 0x41c0978f971082 0x2614433891b151a) (w 0x4245f1803700d2 0xd6a00dc01b01c2 0x124049402981c2 0x309a024c0e1006e)) (q (w 0xdc6df8009230a 0x336c43d406981c2 0x22b203cc0a10066 0x1e64527807914ae) (w 0x1a4035830f0866 0x3845548049117a 0xe8445788ab17c6 0x6c42a81091142))) (q (q (w 0x22024c0230037 0x38401b870706b6 0x151c03a8d7a80d3 0x15bc3c8843d1256) (w 0x25ac871874b090e 0x129c0b68dc311de 0xb4012891d1102 0x1a44618921124a)) (q (w 0x1a601b80e1012e 0x1a403ac56f1519 0x40ea024c01b0092 0x40dc42783fd02a6) (w 0x3e5c004830f00d6 0x1b2c3838add0712 0x38401b867b0742 0x247481f888080d3)))) (q (q (q (w 0x24b4035c02d004a 0xdc04b8069124a 0x124011807501c2 0x3ff4001801b0ab6) (w 0x38402c401b8036 0x2543d087e48047 0x388468a84890c56 0x19141a58bfd051e)) (q (w 0x253c39988f1094e 0x13c00b810b0002 0x1b440018037129a 0x3bdc070800912aa) (w 0x1b41f28f308093 0x5941ea80670b3e 0xc02780350d32 0x190417c8b7280cf))) (q (q (w 0x20ac57f8e2d00d3 0x2be43e887d5159e 0x191c033894f094e 0x2477b804912ba) (w 0xc01b894d01c2 0x2b0c070805912aa 0x2b0c2b789510036 0x26404f808e8093)) (q (w 0xaa407580e503da 0x18cc0648795055e 0xd2c26c84d111c6 0x1c344788c1b07ca) (w 0x42c39980010c8a 0xc0278681002e 0xdc07080090632 0x15cc13d816480cf))))) (q (q (q (q (w 0x1b607080350d32 0x293c00380d70385 0x398c4fa8acf15fe 0x1e443cb879920be) (w 0x13f40018a0f2062 0x191c629872880eb 0x2484492892d0ebe 0xdc1d083ab1186)) (q (w 0x1e607080090006 0x21e4438818310d1 0xdc036807500f2 0x38400480030da2) (w 0xd40b2407580ce 0x3334215859f1602 0x2bfc06b8845000e 0x1e443cb89f5159e))) (q (q (w 0x247c4d489b11c1e 0xc01b807510d6 0x12403380e10012 0x431c3a240358036) (w 0x2bfc5b98e61000e 0x383c3c987971536 0x219c48d89931316 0x6c0338035130a)) (q (w 0x38400483190006 0x41ba01ac0370092 0x1245638a8d0006 0x2401a8959006e) (w 0x15bc01ac02301c2 0x38407e802c80cf 0x1d6033801b03c2 0x1e443cb8103106d)))) (q (q (q (w 0x283c1459217151a 0xdc070800901fe 0x256401a80490036 0x3cc440407980ce) (w 0x485c81a9037004a 0x1e400481e101fa 0x12400d80e1006e 0xc0338075006a)) (q (w 0xe140f3401b8046 0xd60278c6a804b 0x200dc0e10036 0x12607087c90216) (w 0x37430f846d00f9 0x127c0a2890d16f6 0x16144f885631712 0xbc12791211cf2))) (q (q (w 0x28405b800d02de 0x1a5401b80471646 0x19840298049010a 0x36070801b0dee) (w 0x129c43b812f0a39 0x2a343659035012e 0x19e0188ac71552 0x230c48d8027123d)) (q (w 0x16c32280671142 0x24024800d0002 0x1bdc02980370cc2 0x24a2006c01b01c2) (w 0x32c0b785c11a7a 0x21c450405b809e 0x934033c77b0d96 0x12402380091646))))))) (q (q (q (q (q (q (w 0x1bdc02980370cc2 0x6c02d804f0cf2 0x44a2006c00d01c2 0x330c5b680e30872) (w 0x20742cf84d71762 0x25ac19684a309ea 0x11e01b809701c2 0x53435a829d01d9)) (q (w 0x4646618b6d0296 0x1eac3d684050b76 0x3c0a02dcd9108ea 0xac02d832d008e) (w 0x642418cb50aca 0x12fc4d289b11b96 0x174109888d11b6 0x5bc0b48033005e))) (q (q (w 0x2a6c36880a1016e 0x2bfc3a7873f0e9a 0x1d443b990530f6e 0x198400480312012) (w 0xdc04b804f0e2e 0x66070801b001a 0x19cc3f483150c55 0x13f462e8fb30852)) (q (w 0x1d4457f8d5500e6 0x4bc804874b0fa2 0x36c022402b8c8e 0xad444680630082) (w 0x2f34320903f0bf6 0xac72b89950656 0x2400c8c750c8e 0x1c5c33086d1001a)))) (q (q (q (w 0x2d7c04b80e1009e 0x40243a887b70e9a 0x6c018812f006e 0x1c444440198ade) (w 0x2840b4803303c6 0x106006899301c2 0x34c1218bb71111 0xdc4c180b91082)) (q (w 0x26140208993025e 0x344c5812f0036 0x198400c898d0ade 0x66070804f0e2e) (w 0x10601b8857004d 0x21c443986470c9a 0x3400c886710f2 0x38402787170cc2))) (q (q (w 0x1c9c03d8cc28033 0xffc18a8a9b0fd6 0x3cc466887d305b6 0x21ec2dc8ee3183a) (w 0x1b4401b80a10066 0x22d4458889b01c2 0x22ac27e800d117a 0x2bfc03480e8808f)) (q (w 0x1f443ea8acf1056 0x11c45681cb15f2 0x3445e88b5006e 0x22ba023c8ab09fa) (w 0x26c45b80470ade 0x1c5c330800d006e 0x11e070804f0036 0x9e4618027006d))))) (q (q (q (q (w 0x24944938647061a 0x11c00c891b125a 0x13c38b800d0cc2 0x1b2c015401981c2) (w 0x102015cac7206e 0xac43c886b0c8e 0xc407080590012 0x6400680370036)) (q (w 0x1652015c019151a 0x2040b785fb1abe 0x106070804f00be 0x1d5c81d8153109d) (w 0x1b2c02089a1207e 0x1640049217206e 0x1d345af809701c2 0xdc80487510f6e))) (q (q (w 0x340158a8d0cf6 0x1ac48f402b8032 0x24944938647004e 0xac770891b125a) (w 0x38402c8037001a 0xd2006c0191552 0x36006801981c2 0x122002c2370009)) (q (w 0x13c38b866700a6 0x30c63a402781c2 0x7e4062807f07ca 0x264c75c8b288057) (w 0x1fac33f8842806b 0xb6c18a90970636 0x2dcc652825d06e6 0xd43238b6d1986)))) (q (q (q (w 0x2a6c01582371a1a 0x1f4c567882b15fe 0xc42f687d10faa 0x1c5c33386d1006e) (w 0x1b458080590012 0x9c070804f011a 0x3e40808e608057 0x162c42140358bde)) (q (w 0x15945b9852f0636 0x4040a184831a1a 0x481c66186ab007a 0x1f4c52f8aff1536) (w 0xec01a87d10faa 0xdc01581690072 0x2438b86670062 0x2340368b0100b2))) (q (q (w 0xae01380e1009e 0x3c4422808b0f65 0x26144ca80051a1a 0x9c036802b1362) (w 0x16401880370012 0x38402787170cce 0x78407e801b001a 0x16006806f001a)) (q (w 0x3dcc06c8237147d 0x27945678a5f106e 0x246c2f784a70fa2 0x1643338ed90062) (w 0x24742d38717006e 0x234440891f005a 0x34013c0e1009e 0x24b2015c0050036)))))) (q (q (q (q (q (w 0xc6c04580530f66 0x17e441b80df09ea 0x15bc48e8001077e 0x249c11d8037005a) (w 0x31ac48d892500b2 0x34070802b009e 0x2d2002c0050036 0x12006c00f0026)) (q (w 0x111c41b40058006 0x2bdc1c78aec801f 0xae2bb80048037 0x1543c284d5048d) (w 0x1a041de834b11e2 0x384002804f002e 0x6e41a801a802f 0x2c2016c02b1585))) (q (q (w 0xc64546801b0cce 0x1401690b10e0e 0xf8200dc0370056 0x2940308db1003e) (w 0x199c00280e114e6 0x3b642828837006b 0x24ac493918309ea 0xac00d8915123e)) (q (w 0xa6014801b806e 0x59201ccd5306f5 0xee3a587d11b32 0xec0198e292075) (w 0xee81b874b0fa2 0x25c01d80392011 0xa401b8ac7151a 0x55a01cc0e10056)))) (q (q (q (w 0x140708039015e 0xb7c0af81568073 0x225c42781690ad6 0x41ec69690e3061e) (w 0x1401b809715ba 0x2faa01dc5a50d96 0xa9400f84a318d2 0x2a3423e856b0182)) (q (w 0x40d481b85a50076 0x6dc5618ac7242e 0x6c070802b000a 0x28a00fc0290072) (w 0x34b4871883702d2 0x1401b8ee11236 0x3c3ed403b8b4a 0x15ac05f8a57006a))) (q (q (w 0x3840db803b014a 0x24844618661000a 0xff44408037123a 0x24742d28ce707ca) (w 0x247c492892b125a 0xa401c801f122a 0xac554802b0036 0x15c4002400f8006)) (q (w 0x3da007c00f0037 0x3f401f401f817a 0xdc004856b003e 0x3c0f0800501c2) (w 0x38402c802d0056 0x112007c01b0006 0x38402781bb003a 0xbc3d480648037))))) (q (q (q (q (w 0x6a00ec00f01c2 0x2dc0b7801d00a2 0x3840298005006e 0x29e402b401b801e) (w 0x14070804f087e 0x19a00ec00f00a6 0x6c000801d047e 0x35402c80170012)) (q (w 0x5e00780e1000a 0x8cc05980010039 0x14c00280e1002e 0x607080a7001e) (w 0x4284041800d1e3d 0x924070804f006e 0xac02f8005001e 0x2a32006c0e10002))) (q (q (w 0x9940178ac708f2 0xc0b7805f00a2 0x2dc0008005009e 0x3468680371c3a) (w 0x3601580e100b2 0x242009c0131b4d 0x1dc0c080cf0106 0x3c12480e1009e)) (q (w 0x4c0484017800a 0x38402790a10106 0x31c002800f0492 0x2a3488d90348027) (w 0xc407080370012 0x3c00680171552 0x5e0068017158e 0x5a009c013001d)))) (q (q (q (w 0x4e00680130006 0x2a3481a8bb515f1 0x3840048ac7206e 0x3c018800d0002) (w 0x4c68680371c3a 0xc07080590056 0x78407e80268003 0x4002800f0aee)) (q (w 0x142b880190006 0x2002c4550003 0x117400040098016 0x3622980008017) (w 0x2007c44f0001 0x44000401388c2 0x5600a80008023 0x200bc4510001))) (q (q (w 0x5407d401988be 0x10a00dc0110012 0x7600080cd015a 0x246400080ad03a9) (w 0x8442b2401f8002 0x3c0068009002a 0x38842538970801f 0x2013c0010006)) (q (w 0x9c4b480298156 0x2ec4b289610ff2 0x40048015003e 0x2a3c0088017001a) (w 0x9e00880150012 0x223c11b8a2f1301 0x1b344a58aff1536 0x3b8c02587d50fa6)))))))) (q (q (q (w 0x1c43285851d32 0x25c405d8003075a 0x43fc896909fa 0x24008800d000a) (w 0x5c009800b002a 0xbbc03f801f12c2 0x540048011004e 0x2454780290002)) (q (w 0x7c0108011002a 0x433080f4800f 0x4604e89ac8017 0x179a005c00b000d) (w 0x1674544803301a2 0x4003800b009a 0x3400b80190026 0x26040948024801b))) (q (q (w 0x22a400380d11582 0x2594001800b12d2 0x42001c001001a 0x1c4b0807f0112) (w 0xc00d80090002 0x3c00088a90016 0x400580208003 0x84000c00501ee)) (w 0x118001003a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  intro h55 h59 h61 h91 h95 h107 h108 h111 h115 h117 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577927 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,Z778,Z1525,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z304,(R Z3944 u91 91),Z304,Z304⟩,Z922,(R u115 Z1791 115),Z2908⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1155 u31 31) u55 55),Z2021,Z3211⟩,⟨⟨Z637,Z4102,Z637,Z637⟩,(R u82 Z1328 82),(R u108 Z2267 108),Z3582⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,Z794,Z1546,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z332,(R Z3964 u91 91),Z332,Z332⟩,(R u82 Z997 82),(R u108 (R u98 Z1840 98) 108),(R Z2959 u123 123)⟩,⟨⟨Z498,(R Z4042 u91 91),Z498,Z498⟩,Z1198,Z2055,Z3323⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,Z1400,Z2330,Z3633⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,Z816,(R (R Z1656 u95 95) u128 128),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z351,Z3982,Z351,Z351⟩,Z1039,(R u34 Z1916 34),Z3004⟩,⟨⟨(R u107 Z551 107),Z4061,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1225,Z2109,Z3437⟩,⟨⟨Z695,Z4150,Z695,Z695⟩,(R Z1442 u91 91),Z2358,Z3704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3925,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1732 98),(R u127 (R u115 Z2837 115) 127)⟩,⟨⟨Z400,(R Z4007 u117 117),Z400,Z400⟩,(R u18 Z1095 18),(R (R Z1979 u47 47) u55 55),(R u108 Z3117 108)⟩,⟨⟨(R u108 Z607 108),Z4080,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1280,(R u108 (R u107 Z2200 107) 108),Z3496⟩,⟨Z724,(R Z1497 u95 95),Z2378,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z782,Z1530,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z309,Z3949,Z309,Z309⟩,(R u115 Z953 115),(R u34 Z1802 34),(R u59 Z2914 59)⟩,⟨⟨(R u65 Z446 65),(R Z4029 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1179 u95 95),Z2040,(R Z3224 u128 128)⟩,⟨⟨Z646,Z4107,Z646,Z646⟩,(R u82 Z1334 82),(R (R Z2297 u47 47) u61 61),Z3595⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,Z804,Z1606,Z2665⟩,⟨⟨Z336,Z3968,Z336,Z336⟩,(R u82 Z1007 82),Z1867,(R Z2964 u123 123)⟩,⟨⟨Z512,(R Z4047 u91 91),Z512,Z512⟩,Z1202,Z2061,Z3335⟩,⟨⟨Z666,(R Z4136 u117 117),Z666,Z666⟩,Z1407,Z2335,Z3642⟩⟩,⟨⟨⟨Z186,(R Z3913 u117 117),Z186,Z186⟩,Z820,(R u34 (R u1 Z1666 1) 34),Z2762⟩,⟨⟨Z375,Z3986,Z375,Z375⟩,Z1051,(R u98 Z1936 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z568,Z4065,Z568,Z568⟩,Z1230,(R u34 Z2126 34),Z3458⟩,⟨⟨Z705,(R Z4159 u117 117),Z705,Z705⟩,(R (R Z1469 u31 31) u61 61),Z2363,Z3738⟩⟩,⟨⟨⟨Z244,Z3930,Z244,Z244⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u127 (R u115 Z2850 115) 127)⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,(R u82 Z1109 82),Z1991,(R u127 Z3154 127)⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R u18 Z1290 18),(R u108 (R u107 Z2252 107) 108),Z3521⟩,⟨(R (R Z750 u31 31) u47 47),Z1502,Z2435,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3852,(R u65 Z30 65),(R u65 Z30 65)⟩,Z786,Z1535,(R u115 Z2621 115)⟩,⟨⟨Z317,(R Z3956 u117 117),Z317,Z317⟩,(R u18 Z971 18),(R u34 Z1815 34),(R u59 Z2927 59)⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,Z2044,Z3228⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,(R u59 Z1351 59),Z2309,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z808,(R (R Z1630 u31 31) u64 64),(R u115 Z2680 115)⟩,⟨⟨Z343,Z3973,Z343,Z343⟩,(R u82 Z1011 82),Z1882,Z2977⟩,⟨⟨Z524,Z4051,Z524,Z524⟩,Z1213,Z2083,Z3373⟩,⟨⟨Z670,Z4140,Z670,Z670⟩,Z1418,Z2339,Z3661⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3917,(R u1 Z205 1),(R u1 Z205 1)⟩,Z826,(R u98 (R u65 Z1692 65) 98),Z2779⟩,⟨⟨Z382,Z3993,Z382,Z382⟩,(R Z1072 u117 117),(R u98 Z1943 98),Z3071⟩,⟨⟨Z593,Z4070,Z593,Z593⟩,Z1234,(R u98 Z2148 98),Z3464⟩,⟨⟨Z714,Z4163,Z714,Z714⟩,Z1478,Z2368,Z3758⟩⟩,⟨⟨⟨Z277,(R Z3935 u117 117),Z277,Z277⟩,(R u82 Z906 82),Z1746,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z415 1),Z4015,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1119 82),(R Z2009 u111 111),(R Z3175 u117 117)⟩,⟨⟨Z626,(R Z4094 u117 117),Z626,Z626⟩,(R u18 Z1305 18),(R u108 (R u107 Z2256 107) 108),Z3538⟩,⟨Z761,Z1509,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3806⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z790,Z1540,(R u115 Z2636 115)⟩,⟨⟨Z328,Z3960,Z328,Z328⟩,(R u18 Z982 18),(R u108 (R u98 Z1836 98) 108),Z2947⟩,⟨⟨Z472,(R Z4037 u91 91),Z472,Z472⟩,Z1191,Z2051,Z3317⟩,⟨⟨Z656,Z4126,Z656,Z656⟩,(R Z1362 u31 31),(R Z2325 u111 111),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,Z812,Z1649,Z2707⟩,⟨⟨Z347,Z3978,Z347,Z347⟩,Z1027,(R Z1901 u117 117),Z2992⟩,⟨⟨(R u107 Z542 107),Z4056,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1218,Z2096,Z3399⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,Z1438,Z2345,Z3686⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3921,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1720 34),Z2799⟩,⟨⟨Z389,Z3999,Z389,Z389⟩,(R u18 Z1081 18),(R u98 Z1950 98),(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u108 Z601 108),Z4076,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1248,(R u108 (R u98 Z2158 98) 108),Z3489⟩,⟨⟨Z720,Z4167,Z720,Z720⟩,Z1493,Z2374,Z3763⟩⟩,⟨⟨⟨Z293,Z3939,Z293,Z293⟩,(R u82 Z912 82),(R u115 (R u107 Z1780 107) 115),Z2901⟩,⟨⟨(R u1 Z423 1),Z4019,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1132,Z2016,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z631,Z4098,Z631,Z631⟩,(R u82 Z1319 82),(R u108 Z2261 108),Z3553⟩,⟨(R (R Z774 u95 95) u111 111),Z1514,(R (R Z2485 u111 111) u128 128),Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z779,Z1527,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z305,Z3945,Z305,Z305⟩,Z934,(R u115 (R u107 Z1792 107) 115),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1161,Z2028,Z3221⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,(R u82 Z1329 82),(R u108 Z2269 108),Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z795,Z1547,(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R u82 Z998 82),Z1852,(R Z2960 u123 123)⟩,⟨⟨(R Z507 u66 66),(R Z4043 u91 91),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1199,Z2056,Z3325⟩,⟨⟨Z663,Z4132,Z663,Z663⟩,Z1401,Z2331,Z3635⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,Z817,(R (R Z1657 u95 95) u128 128),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z353,(R Z3983 u91 91),Z353,Z353⟩,Z1043,(R u34 Z1922 34),Z3015⟩,⟨⟨(R u107 Z556 107),Z4062,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1226,Z2115,Z3439⟩,⟨⟨Z701,Z4151,Z701,Z701⟩,(R Z1444 u91 91),Z2359,Z3706⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3926,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R u127 Z2840 127)⟩,⟨⟨Z401,(R Z4008 u117 117),Z401,Z401⟩,(R u82 Z1103 82),(R (R Z1982 u47 47) u55 55),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u108 Z610 108),Z4083,(R u108 Z610 108),(R u108 Z610 108)⟩,(R Z1282 u91 91),(R u108 (R u107 Z2205 107) 108),Z3498⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1499 u95 95),Z2379,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,Z783,Z1532,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z310,Z3951,Z310,Z310⟩,(R u115 Z962 115),(R u34 Z1803 34),(R u59 Z2915 59)⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1180 u95 95),Z2041,(R Z3225 u128 128)⟩,⟨⟨Z647,(R Z4109 u117 117),Z647,Z647⟩,Z1337,(R (R Z2299 u47 47) u61 61),Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,Z805,Z1620,(R Z2671 u51 51)⟩,⟨⟨Z340,Z3969,Z340,Z340⟩,(R u82 Z1008 82),Z1872,Z2965⟩,⟨⟨Z513,(R Z4048 u91 91),Z513,Z513⟩,Z1210,Z2062,Z3337⟩,⟨⟨Z667,Z4137,Z667,Z667⟩,Z1411,Z2336,Z3644⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3914,(R Z189 u66 66),(R Z189 u66 66)⟩,Z821,(R u34 (R u1 Z1668 1) 34),Z2768⟩,⟨⟨Z377,Z3988,Z377,Z377⟩,Z1052,(R u98 Z1937 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z587 u44 44),Z4066,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1231,(R u34 Z2135 34),Z3460⟩,⟨⟨Z707,(R Z4160 u117 117),Z707,Z707⟩,(R (R Z1470 u31 31) u61 61),Z2364,Z3739⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3931,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z901 82),(R u98 Z1740 98),(R u127 Z2852 127)⟩,⟨⟨Z405,Z4012,Z405,Z405⟩,(R u82 Z1113 82),(R Z2005 u111 111),(R u127 Z3162 127)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,(R u18 Z1293 18),(R u108 (R u107 Z2253 107) 108),Z3524⟩,⟨Z751,Z1503,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,Z1536,(R u115 Z2623 115)⟩,⟨⟨Z318,Z3957,Z318,Z318⟩,(R u18 Z972 18),(R u98 Z1826 98),(R u59 Z2928 59)⟩,⟨⟨Z455,(R Z4034 u91 91),Z455,Z455⟩,Z1187,Z2045,(R Z3229 u128 128)⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,(R u59 Z1356 59),Z2311,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3899,(R u65 Z127 65),(R u65 Z127 65)⟩,Z809,(R (R Z1631 u31 31) u64 64),(R u115 Z2682 115)⟩,⟨⟨Z344,Z3974,Z344,Z344⟩,Z1021,Z1887,Z2978⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,Z1215,(R Z2088 u43 43),Z3378⟩,⟨⟨Z671,(R Z4143 u117 117),Z671,Z671⟩,Z1432,Z2341,Z3680⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3918,(R u1 Z211 1),(R u1 Z211 1)⟩,Z828,(R u98 (R u65 Z1694 65) 98),Z2793⟩,⟨⟨Z385,Z3994,Z385,Z385⟩,(R Z1074 u117 117),(R u98 Z1944 98),(R u59 Z3073 59)⟩,⟨⟨(R u108 Z595 108),Z4072,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1235,(R u98 Z2151 98),Z3465⟩,⟨⟨Z717,Z4164,Z717,Z717⟩,Z1479,Z2369,Z3759⟩⟩,⟨⟨⟨Z282,Z3936,Z282,Z282⟩,(R u82 Z907 82),Z1753,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4016,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1120 82),(R Z2010 u111 111),Z3177⟩,⟨⟨Z627,Z4095,Z627,Z627⟩,(R u18 Z1306 18),(R u108 (R u107 Z2257 107) 108),Z3540⟩,⟨(R Z771 u95 95),Z1510,(R u108 Z2472 108),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,Z791,Z1541,(R (R u115 Z2641 115) u123 123)⟩,⟨⟨Z329,Z3961,Z329,Z329⟩,(R u18 Z983 18),(R u98 Z1837 98),Z2948⟩,⟨⟨Z486,(R Z4038 u91 91),Z486,Z486⟩,Z1192,Z2052,Z3318⟩,⟨⟨Z657,(R Z4128 u117 117),Z657,Z657⟩,Z1394,(R Z2326 u111 111),Z3619⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,Z813,(R Z1653 u95 95),Z2710⟩,⟨⟨Z348,Z3979,Z348,Z348⟩,Z1032,(R Z1903 u117 117),Z2995⟩,⟨⟨Z543,Z4057,Z543,Z543⟩,Z1222,(R u107 Z2102 107),Z3424⟩,⟨⟨Z690,Z4147,Z690,Z690⟩,Z1439,Z2348,Z3688⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3922,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),(R Z2801 u117 117)⟩,⟨⟨Z391,Z4000,Z391,Z391⟩,(R u18 Z1087 18),Z1955,(R u108 Z3111 108)⟩,⟨⟨(R u108 Z604 108),Z4077,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1259,(R u98 Z2160 98),Z3491⟩,⟨Z721,(R Z1494 u95 95),Z2375,Z3764⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3940,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z914 82),(R u107 Z1781 107),Z2904⟩,⟨⟨(R u1 Z424 1),Z4020,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1151 u31 31) u55 55),Z2018,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z632,Z4099,Z632,Z632⟩,(R u82 Z1322 82),(R u108 Z2262 108),Z3559⟩,⟨(R (R Z775 u95 95) u111 111),Z1515,Z2488,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,Z780,Z1528,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z307,Z3946,Z307,Z307⟩,(R Z941 u51 51),Z1799,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z441 65),Z4026,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1177 u95 95),Z2031,Z3222⟩,⟨⟨Z639,Z4105,Z639,Z639⟩,(R u82 Z1331 82),(R u108 Z2275 108),Z3591⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,Z796,Z1548,Z2647⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,(R u82 Z999 82),Z1854,(R Z2961 u123 123)⟩,⟨⟨(R Z509 u66 66),(R (R Z4045 u91 91) u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,Z2057,Z3327⟩,⟨⟨Z664,Z4133,Z664,Z664⟩,Z1404,Z2332,Z3639⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,Z818,Z1659,Z2753⟩,⟨⟨Z369,(R Z3984 u91 91),Z369,Z369⟩,Z1044,(R u34 Z1924 34),Z3016⟩,⟨⟨(R Z559 u91 91),Z4063,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1227,(R u34 Z2122 34),Z3445⟩,⟨⟨Z702,Z4152,Z702,Z702⟩,Z1447,Z2361,Z3733⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3927,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R u127 Z2841 127)⟩,⟨⟨Z402,Z4009,Z402,Z402⟩,(R u82 Z1107 82),(R (R Z1983 u47 47) u55 55),(R u127 Z3151 127)⟩,⟨⟨(R u108 Z611 108),Z4084,(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1285 u91 91),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3500⟩,⟨(R (R Z748 u31 31) u47 47),Z1500,Z2380,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3849,(R u65 Z28 65),(R u65 Z28 65)⟩,Z784,Z1533,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z314,Z3952,Z314,Z314⟩,(R Z964 u91 91),(R u34 Z1811 34),(R u59 Z2916 59)⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1181 u95 95),Z2042,(R Z3226 u128 128)⟩,⟨⟨Z648,Z4110,Z648,Z648⟩,(R u59 Z1345 59),(R (R Z2300 u47 47) u61 61),Z3602⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,Z806,(R (R Z1628 u31 31) u64 64),(R u115 Z2678 115)⟩,⟨⟨Z341,Z3971,Z341,Z341⟩,(R u82 Z1009 82),Z1874,Z2966⟩,⟨⟨Z517,(R Z4049 u91 91),Z517,Z517⟩,Z1211,Z2063,Z3339⟩,⟨⟨Z668,Z4138,Z668,Z668⟩,Z1412,Z2337,Z3649⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3915,(R Z191 u66 66),(R Z191 u66 66)⟩,Z823,(R u34 (R u1 Z1669 1) 34),Z2776⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,Z1057,(R u98 Z1938 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z588 u44 44),Z4067,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1232,(R u34 Z2137 34),Z3462⟩,⟨⟨Z709,(R Z4161 u117 117),Z709,Z709⟩,(R (R Z1471 u31 31) u61 61),Z2365,Z3741⟩⟩,⟨⟨⟨Z275,Z3932,Z275,Z275⟩,(R u82 Z902 82),(R u98 Z1742 98),Z2859⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,(R u82 Z1114 82),(R Z2006 u111 111),(R u127 Z3163 127)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,(R u18 Z1299 18),(R u108 (R u107 Z2254 107) 108),Z3525⟩,⟨Z752,Z1504,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3857,(R u65 Z32 65),(R u65 Z32 65)⟩,Z788,Z1538,(R u115 Z2624 115)⟩,⟨⟨Z319,Z3958,Z319,Z319⟩,(R u18 Z974 18),(R u108 (R u98 Z1827 98) 108),Z2943⟩,⟨⟨Z459,(R Z4035 u91 91),Z459,Z459⟩,Z1189,Z2046,(R u127 Z3254 127)⟩,⟨⟨Z653,Z4124,Z653,Z653⟩,(R u59 Z1357 59),(R Z2323 u111 111),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,Z810,(R Z1632 u64 64),Z2691⟩,⟨⟨Z345,(R Z3976 u117 117),Z345,Z345⟩,Z1023,Z1893,Z2984⟩,⟨⟨(R Z536 u43 43),Z4053,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1216,(R u107 Z2091 107),Z3395⟩,⟨⟨Z677,(R Z4144 u117 117),Z677,Z677⟩,Z1433,Z2342,Z3682⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3919,(R u1 Z212 1),(R u1 Z212 1)⟩,Z829,(R u98 (R u65 Z1695 65) 98),Z2794⟩,⟨⟨Z387,Z3997,Z387,Z387⟩,Z1076,(R u98 Z1948 98),(R u59 Z3075 59)⟩,⟨⟨Z599,(R Z4074 u117 117),Z599,Z599⟩,Z1236,(R u108 (R u98 Z2154 98) 108),Z3467⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,Z1482,Z2370,Z3761⟩⟩,⟨⟨⟨Z287,Z3937,Z287,Z287⟩,(R u82 Z909 82),(R (R Z1770 u43 43) u51 51),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4017 u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,Z2011,Z3194⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,(R u18 Z1308 18),(R u108 (R u107 Z2258 107) 108),Z3542⟩,⟨(R Z772 u111 111),Z1512,(R u108 Z2474 108),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,Z792,Z1542,(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z330,Z3962,Z330,Z330⟩,(R u18 Z984 18),(R u98 Z1838 98),Z2955⟩,⟨⟨Z491,(R Z4040 u91 91),Z491,Z491⟩,Z1196,Z2053,Z3319⟩,⟨⟨Z658,Z4129,Z658,Z658⟩,Z1395,(R Z2328 u111 111),Z3620⟩⟩,⟨⟨⟨Z146,Z3904,Z146,Z146⟩,Z814,(R (R Z1654 u95 95) u128 128),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z349,Z3980,Z349,Z349⟩,Z1037,(R Z1904 u117 117),Z2997⟩,⟨⟨(R u107 Z545 107),Z4058,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1223,(R u107 Z2103 107),Z3432⟩,⟨⟨Z691,Z4148,Z691,Z691⟩,Z1440,Z2356,Z3697⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3923 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1730 98),(R Z2802 u117 117)⟩,⟨⟨Z395,Z4003,Z395,Z395⟩,(R u18 Z1089 18),Z1958,Z3112⟩,⟨⟨Z605,Z4078,Z605,Z605⟩,Z1268,(R u98 Z2161 98),Z3493⟩,⟨Z722,(R Z1495 u95 95),Z2376,Z3765⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3942,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u115 (R u107 Z1789 107) 115),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4021,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1153 u31 31) u55 55),Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,(R u82 Z1323 82),(R u108 Z2265 108),Z3560⟩,⟨(R (R Z776 u95 95) u111 111),Z1516,(R Z2512 u51 51),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z781,Z1529,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z308,Z3948,Z308,Z308⟩,(R u115 Z950 115),(R u34 Z1800 34),Z2912⟩,⟨⟨(R u65 Z443 65),Z4027,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1178,Z2039,Z3223⟩,⟨⟨Z645,Z4106,Z645,Z645⟩,(R u82 Z1332 82),Z2276,Z3594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,Z797,Z1551,Z2664⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,(R u82 Z1000 82),Z1866,(R Z2962 u123 123)⟩,⟨⟨(R Z511 u66 66),(R Z4046 u91 91),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1201,Z2059,Z3328⟩,⟨⟨Z665,Z4134,Z665,Z665⟩,Z1406,Z2333,Z3641⟩⟩,⟨⟨⟨Z185,Z3911,Z185,Z185⟩,Z819,(R u34 (R u1 Z1663 1) 34),Z2755⟩,⟨⟨Z372,Z3985,Z372,Z372⟩,Z1046,(R u98 Z1932 98),Z3017⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,Z1228,(R u34 Z2125 34),Z3452⟩,⟨⟨Z703,(R Z4158 u117 117),Z703,Z703⟩,Z1455,Z2362,Z3735⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3928,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z890 18),(R u98 Z1737 98),(R u127 (R u115 Z2849 115) 127)⟩,⟨⟨Z403,Z4010,Z403,Z403⟩,(R u82 Z1108 82),(R (R Z1984 u47 47) u55 55),(R u127 Z3153 127)⟩,⟨⟨Z612,Z4085,Z612,Z612⟩,(R Z1287 u91 91),(R u108 (R u107 Z2250 107) 108),Z3506⟩,⟨(R (R Z749 u31 31) u47 47),Z1501,Z2381,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3850,(R u65 Z29 65),(R u65 Z29 65)⟩,Z785,Z1534,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z315,Z3954,Z315,Z315⟩,Z970,(R u34 Z1812 34),(R u59 Z2926 59)⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,Z2043,(R Z3227 u128 128)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,(R u59 Z1350 59),(R (R Z2302 u47 47) u61 61),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,Z807,(R (R Z1629 u31 31) u64 64),(R u115 Z2679 115)⟩,⟨⟨Z342,Z3972,Z342,Z342⟩,(R u82 Z1010 82),Z1880,Z2972⟩,⟨⟨Z518,Z4050,Z518,Z518⟩,Z1212,Z2064,Z3341⟩,⟨⟨Z669,Z4139,Z669,Z669⟩,Z1413,Z2338,Z3651⟩⟩,⟨⟨⟨Z194,Z3916,Z194,Z194⟩,Z825,(R u98 (R u65 Z1689 65) 98),Z2778⟩,⟨⟨Z380,Z3992,Z380,Z380⟩,Z1063,(R u98 Z1942 98),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨(R Z590 u44 44),Z4069,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1233,(R u108 (R u98 Z2145 98) 108),Z3463⟩,⟨⟨Z713,Z4162,Z713,Z713⟩,(R (R Z1473 u31 31) u61 61),Z2367,Z3756⟩⟩,⟨⟨⟨Z276,Z3933,Z276,Z276⟩,(R u82 Z903 82),(R u98 (R Z1745 u66 66) 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4014,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1115 82),(R Z2008 u111 111),(R u127 Z3166 127)⟩,⟨⟨Z625,(R Z4093 u117 117),Z625,Z625⟩,(R u18 Z1303 18),(R u108 (R u107 Z2255 107) 108),Z3536⟩,⟨Z755,Z1507,(R (R Z2459 u47 47) u64 64),Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3861,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z789,Z1539,(R u115 Z2632 115)⟩,⟨⟨Z320,Z3959,Z320,Z320⟩,(R u18 Z981 18),(R u98 Z1829 98),Z2946⟩,⟨⟨Z460,(R Z4036 u91 91),Z460,Z460⟩,Z1190,Z2047,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z654,Z4125,Z654,Z654⟩,(R u59 Z1361 59),(R Z2324 u111 111),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3901 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,Z811,Z1644,Z2699⟩,⟨⟨Z346,Z3977,Z346,Z346⟩,Z1025,(R Z1899 u117 117),Z2989⟩,⟨⟨Z539,Z4055,Z539,Z539⟩,Z1217,(R u107 Z2093 107),Z3397⟩,⟨⟨Z679,Z4145,Z679,Z679⟩,Z1437,Z2343,Z3684⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3920,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2795⟩,⟨⟨Z388,Z3998,Z388,Z388⟩,(R u18 Z1077 18),(R u98 Z1949 98),(R u59 Z3080 59)⟩,⟨⟨(R u108 Z600 108),Z4075,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1247,(R u108 (R u98 Z2157 98) 108),Z3488⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,Z1490,Z2371,Z3762⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,(R u82 Z910 82),(R u107 Z1777 107),Z2897⟩,⟨⟨(R u1 Z421 1),Z4018,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1129,Z2013,Z3195⟩,⟨⟨Z630,Z4097,Z630,Z630⟩,(R u82 Z1316 82),(R u108 (R u107 Z2259 107) 108),Z3543⟩,⟨(R (R Z773 u95 95) u111 111),Z1513,(R u108 Z2479 108),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,Z793,Z1545,(R (R u115 Z2644 115) u123 123)⟩,⟨⟨Z331,Z3963,Z331,Z331⟩,(R u18 Z985 18),(R u108 (R u98 Z1839 98) 108),Z2958⟩,⟨⟨Z497,(R Z4041 u91 91),Z497,Z497⟩,Z1197,Z2054,Z3321⟩,⟨⟨Z659,Z4130,Z659,Z659⟩,Z1399,Z2329,Z3632⟩⟩,⟨⟨⟨Z158,Z3905,Z158,Z158⟩,Z815,(R (R Z1655 u95 95) u128 128),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z350,Z3981,Z350,Z350⟩,Z1038,Z1905,Z2998⟩,⟨⟨(R u107 Z547 107),(R Z4060 u117 117),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1224,(R u107 Z2106 107),Z3434⟩,⟨⟨Z694,Z4149,Z694,Z694⟩,(R Z1441 u91 91),Z2357,Z3703⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3924,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1731 98),(R Z2804 u117 117)⟩,⟨⟨Z399,Z4004,Z399,Z399⟩,(R u18 Z1094 18),Z1962,(R u108 Z3113 108)⟩,⟨⟨(R u108 Z606 108),Z4079,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1271,(R u108 (R u107 Z2198 107) 108),Z3495⟩,⟨Z723,(R Z1496 u95 95),Z2377,Z3767⟩⟩,⟨⟨⟨Z300,Z3943,Z300,Z300⟩,Z917,(R u107 Z1790 107),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4022,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1154 u31 31) u55 55),Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z634,Z4101,Z634,Z634⟩,(R u82 Z1325 82),(R u108 Z2266 108),Z3572⟩,⟨Z777,Z1519,(R Z2539 u117 117),Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
