import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126456051843126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550774955) (lf 12470512451469814947906) (lf 136905574121688)) (node (node (lf 25840603750407) (lf 133057014022256) (lf 25840603750407) (lf 25840603750407)) (lf 8855301943827497320616) (lf 136903762043033) (lf 3309875)) (node (lf 963853893275631750) (lf 102816351084699) (lf 13060808269526108487714) (lf 3506545)) (node (lf 4362313753) (lf 1035937878814244998) (lf 15906480301) (lf 126454307012636))) (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 15906218155) (lf 14564368595) (lf 14020088509751603462204)) (node (lf 114910844559501) (lf 3825639475) (lf 14832787611) (lf 3227973)) (node (lf 7969822186296669536392) (lf 139101174472861) (lf 131407277777063) (lf 3416479)) (node (lf 1859747) (lf 1679563) (lf 1657386792259289136) (lf 1875998))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 96218744414351) (lf 1540278906820018198) (lf 3326211)) (node (lf 10403094675) (lf 101167352135830) (lf 15101305045) (lf 3359063)) (node (lf 1286173) (lf 1597507) (lf 136904835915945) (lf 131951059927056)) (node (lf 127005338443943) (lf 14027432077) (lf 134706483716307) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 106114751783085) (lf 53332287348809) (lf 3178789)) (node (lf 47830836387863) (lf 136902151184537) (lf 9298167940976408625308) (lf 3309923)) (node (lf 2080595991) (lf 1876169) (lf 16040681643) (lf 126454038577176)) (node (lf 15637749927) (lf 62128917192777) (lf 139104664576213) (lf 123156980039726)))) (node (node (node (node (lf 1597575) (lf 105565599039546) (lf 1597575) (lf 1597575)) (lf 11745452171) (lf 118211795902611) (lf 136904768684216)) (node (node (lf 96216999387275) (lf 138554706460786) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827363070096) (lf 136904298930377) (lf 3473719)) (node (lf 3825410071) (lf 846779546229620890) (lf 860261) (lf 3309941)) (node (lf 6510092317) (lf 14564270279) (lf 139104127393965) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 12885729344) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14832836821) (lf 139104127525053)) (node (lf 936845489248256140) (lf 7852171285) (lf 14966939803) (lf 3162443)) (node (lf 32437673631771) (lf 1135011022429847708) (lf 1044962122311188646) (lf 9663922192)) (node (lf 1417379) (lf 1679437) (lf 1085498367919587536) (lf 16643981342))) (node (node (node (lf 2885804043) (lf 16241942642) (lf 2885804043) (lf 2885804043)) (lf 1071953480082866318) (lf 122610110881943) (lf 3514795)) (node (lf 12013723795) (lf 66524279136309) (lf 16980353237) (lf 3539287)) (node (lf 103914386186381) (lf 811075) (lf 136904835670185) (lf 85772107743256)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 134156727894226) (lf 15436374118))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 97318524493969) (lf 66526426882073) (lf 3162411)) (node (lf 30238650327047) (lf 1116994424628641944) (lf 1843297) (lf 3457383)) (node (lf 1288046537603203086) (lf 1026937276964864194) (lf 130857723052202) (lf 138548666662936)) (node (lf 12416524425) (lf 132505178579089) (lf 1135041812513980628) (lf 131953073193006)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 133605092909203) (lf 942139)) (node (lf 95667176464522) (lf 92487031319405306755432466) (lf 9150593986187843240136) (lf 3522875)) (node (lf 119309428007063) (lf 106115557187757) (lf 1908965) (lf 3424633)) (node (lf 6510092305) (lf 15638077641) (lf 16175194287) (lf 12214255646))) (node (node (node (lf 13356032135) (lf 133053792796736) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14832803989) (lf 139104060407996)) (node (lf 1812127763) (lf 1396146674501828646) (lf 122060556288154) (lf 3359055)) (node (lf 102814874558611) (lf 4362543153) (lf 66528037642343) (lf 102264245534736)) (node (lf 125355869667490) (lf 6241787981) (lf 1085497268139327664) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 16913031292) (lf 9597722763) (lf 9597722763)) (lf 26941189365777) (lf 8191327264458147414166) (lf 3391763)) (node (lf 14161436819) (lf 106115288719529) (lf 16980353181) (lf 3440993)) (node (lf 121508719730837) (lf 1859779) (lf 16040960227) (lf 100065759117336)) (node (lf 8486322024707362447522) (lf 183623811121166) (lf 133605831098546) (lf 16912449571))) (node (node (node (lf 112711552966797) (lf 16108003440) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 123709622509781) (lf 3359023)) (node (lf 100615582834835) (lf 4094124059) (lf 123710025179345) (lf 3244397)) (node (lf 6509813789) (lf 6912925767) (lf 68727060930637) (lf 100066027552796)) (node (lf 1400875) (lf 132506252353681) (lf 1693419988130267224) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 131953878499386) (lf 1543626759) (lf 1543626759)) (lf 90673421238059478307651596) (lf 5973385299) (lf 8389566525)) (node (lf 97316511015053) (lf 133603213598867) (lf 14967087315) (lf 3473729)) (node (lf 119309428007049) (lf 139100906021037) (lf 1612345848116297798) (lf 3539321)) (node (lf 811043) (lf 15638012041) (lf 1974385) (lf 1597470))) (node (node (node (lf 110510650499207) (lf 14362894422) (lf 110510650499207) (lf 110510650499207)) (lf 1360113478899384334) (lf 47834326425623) (lf 3187075)) (node (lf 5570256915) (lf 101717107957927) (lf 68725987057749) (lf 3539279)) (node (lf 12550643867) (lf 106115490054320) (lf 136905372803303) (lf 117657408552976)) (node (lf 56628540203047) (lf 15906480331) (lf 7852679219) (lf 12885426211))) (node (node (node (lf 11476787339) (lf 126458199326806) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 999917328870719638) (lf 3440927)) (node (lf 116558702747794) (lf 136901614297257) (lf 123709890863261) (lf 3539297)) (node (lf 990895282651873428) (lf 1679555) (lf 15906660523) (lf 13087473688)) (node (lf 3825606697) (lf 7583965261) (lf 68727597867061) (lf 105564793733166))) (node (node (node (lf 2080514063) (lf 16913309820) (lf 2080514063) (lf 2080514063)) (lf 106114751733905) (lf 136904298930391) (lf 3506479)) (node (lf 118209782161559) (lf 11584825526706189451290) (lf 123709958095056) (lf 3408241)) (node (lf 4362330129) (lf 127007083520135) (lf 16175177933) (lf 13087506460)) (node (lf 102816082665643) (lf 1080987069898653840) (lf 136905641238745) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 131953610063926) (lf 1138823) (lf 1138823)) (lf 11611234443) (lf 12470512450370236071954) (lf 136905574121656)) (node (node (lf 3154239495) (lf 136355548954736) (lf 3154239495) (lf 3154239495)) (lf 8855234388183685070992) (lf 136904298930389) (lf 3359031)) (node (lf 963870386017198226) (lf 103366643826858) (lf 16309346531) (lf 3539313)) (node (lf 6509797401) (lf 1035945575395639430) (lf 139104396091597) (lf 131951865233436))) (node (node (node (lf 11208302727) (lf 13087801408) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 14832804051) (lf 139104664527069)) (node (lf 792713258540826760) (lf 7852171315) (lf 14832722075) (lf 3260741)) (node (lf 972878684850667656) (lf 139100905906333) (lf 128108608413863) (lf 3383707)) (node (lf 827437) (lf 13758980235) (lf 132507057856721) (lf 15435874334))) (node (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 792729753094504590) (lf 122610110882003) (lf 3350935)) (node (lf 12013707411) (lf 101167352037526) (lf 15101305037) (lf 3424599)) (node (lf 86322065875085) (lf 581699) (lf 136905372803273) (lf 133050571571216)) (node (lf 100616656707719) (lf 15906611405) (lf 134706483716275) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 15369764960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524526737) (lf 66526963769431) (lf 3260709)) (node (lf 47832447000599) (lf 136901614182553) (lf 1843423) (lf 3342691)) (node (lf 2080595983) (lf 1745101) (lf 15235375275) (lf 131951596797976)) (node (lf 12416589993) (lf 62128917192721) (lf 139104933028053) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 12550758539) (lf 16309199059) (lf 1121530463204868280)) (node (node (lf 96216999387271) (lf 138555109113976) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 123709622395033) (lf 3506487)) (node (lf 101715094462613) (lf 102816283967642) (lf 893029) (lf 3342709)) (node (lf 4362280977) (lf 15638012103) (lf 9298240007367613317292) (lf 286750))) (node (node (node (lf 13355835527) (lf 15369502784) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 16443449557) (lf 139104597410012)) (node (lf 936845489248256136) (lf 1499191) (lf 14161633435) (lf 3244363)) (node (lf 32437673615379) (lf 1135012671898615964) (lf 1071984270166769830) (lf 10939924496)) (node (lf 1417385) (lf 5436448843) (lf 1085498367919587504) (lf 16912449566))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 1071953480082833550) (lf 119311441649815) (lf 3547567)) (node (lf 14161207443) (lf 66524816023607) (lf 14832803997) (lf 3244381)) (node (lf 121506572230797) (lf 1630403) (lf 8855486620552901755048) (lf 10200793112)) (node (lf 127005338427527) (lf 5436432455) (lf 134156727894194) (lf 16107462768))) (node (node (node (lf 112710479093899) (lf 136354475212896) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849705) (lf 66526963769429) (lf 3309867)) (node (lf 47832447049751) (lf 1531963) (lf 6510321753) (lf 3506535)) (node (lf 2080612377) (lf 1630279) (lf 129757540335786) (lf 10469228572)) (node (lf 15637881001) (lf 132506252353737) (lf 1135043461982748884) (lf 133052584837166)))) (node (node (node (node (lf 1597587) (lf 12483076154) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 16309182611) (lf 2072701)) (node (lf 95667176464518) (lf 102816619585683) (lf 8265118743802991411352) (lf 3350935)) (node (lf 101715094446217) (lf 106115557187741) (lf 1941733) (lf 3449251)) (node (lf 319523) (lf 14027399305) (lf 1958119) (lf 12482723870))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189316623) (lf 16443416725) (lf 1958111)) (node (lf 3422740499) (lf 1396146674501828630) (lf 120960373571738) (lf 3440975)) (node (lf 10537361555) (lf 1441187618913452080) (lf 62129454243913) (lf 105562780467216)) (node (lf 1368103) (lf 7315628109) (lf 1990771) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 62125695688749) (lf 999917878962176150) (lf 3293463)) (node (lf 7748434236364146507923) (lf 106115288719513) (lf 139103322218709) (lf 3473761)) (node (lf 121508719730829) (lf 696397) (lf 16040960203) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 183623408467982) (lf 2007157) (lf 16912769148))) (node (node (node (lf 918828892453707914) (lf 16242221170) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751766673) (lf 136903762043093) (lf 3408175)) (node (lf 118207768879251) (lf 3959840811) (lf 123709890961617) (lf 3342701)) (node (lf 2080579601) (lf 6912794631) (lf 68727060930605) (lf 102265050841116)) (node (lf 32438747504683) (lf 1080987069898653896) (lf 1693419988130267192) (lf 105565330604086)))) (node (node (node (node (lf 2617368583) (lf 133053390143546) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 6241820755) (lf 8389501021)) (node (lf 114908697059469) (lf 837769598262853778) (lf 14967087307) (lf 3522881)) (node (lf 828746454143238280) (lf 139100906021021) (lf 1612345848116297766) (lf 3187075)) (node (lf 1368227) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 14362001438))) (node (node (node (lf 92919001325703) (lf 15033172035) (lf 92919001325703) (lf 92919001325703)) (lf 1360112928808026126) (lf 1540279456911474758) (lf 3227907)) (node (lf 5570453523) (lf 101717107957911) (lf 68725987057741) (lf 3277139)) (node (lf 12550627475) (lf 12953551032) (lf 132506789404873) (lf 123154966773776)) (node (lf 56628540137479) (lf 13758980237) (lf 7718330419) (lf 12886237248))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 1777753) (lf 3473695)) (node (lf 1237015) (lf 136901614297241) (lf 139103322218653) (lf 3162467)) (node (lf 990895282651873420) (lf 1745091) (lf 15906463915) (lf 117657945423896)) (node (lf 11879653543) (lf 7584096337) (lf 112434676543674628493180980) (lf 11677491246))) (node (node (node (lf 3154255887) (lf 131956831289446) (lf 3154255887) (lf 3154255887)) (lf 132504104607913) (lf 123709622509721) (lf 3522863)) (node (lf 118209782145171) (lf 103916399648939) (lf 123709958062288) (lf 3441009)) (node (lf 6509813777) (lf 127008023044231) (lf 16175177901) (lf 117658213859356)) (node (lf 96218878664843) (lf 1080987069898621072) (lf 136905641238713) (lf 123157516910646))))) (node (node (node (node (node (lf 1204359) (lf 133053121708086) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 14430150867) (lf 136905573990584)) (node (node (lf 3154370575) (lf 138554572243056) (lf 3154370575) (lf 3154370575)) (lf 8855301943827497320592) (lf 123709622493337) (lf 3408183)) (node (lf 963870385950048390) (lf 103366643826842) (lf 8929260084949279064226) (lf 3391859)) (node (lf 4362313745) (lf 1646665) (lf 139104396091565) (lf 133051376877596))) (node (node (node (lf 13355786375) (lf 117660629778496) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 16443416787) (lf 139104664527037)) (node (lf 936828446616682632) (lf 7852204085) (lf 14967005387) (lf 3293509)) (node (lf 972878684850651272) (lf 864795044787617948) (lf 1071984270166999238) (lf 83572547584016)) (node (lf 10773348927599370633250) (lf 13758980235) (lf 132507057856689) (lf 16107044894))) (node (node (node (lf 900812294115631238) (lf 16107044931) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866342) (lf 119311441748167) (lf 3449251)) (node (lf 14161191059) (lf 100617260679318) (lf 16980386013) (lf 3473751)) (node (lf 103914386186389) (lf 614467) (lf 136905372803241) (lf 136349106503696)) (node (lf 127005875314855) (lf 14832738445) (lf 134706483585203) (lf 15033172003))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 132503030849709) (lf 53332287348761) (lf 3309861)) (node (lf 30238650327059) (lf 864792845495894168) (lf 15101321431) (lf 3359079)) (node (lf 2080563215) (lf 1876173) (lf 130857723248842) (lf 133051108442136)) (node (lf 11879653513) (lf 132506252353741) (lf 1135043461982863588) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 13087752250) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 16309215443) (lf 1024115)) (node (lf 783705509597364358) (lf 32439284441139) (lf 136904298930329) (lf 3522871)) (node (lf 119307280507029) (lf 1548349) (lf 958565) (lf 3252619)) (node (lf 6509764625) (lf 13490512009) (lf 1974511) (lf 1335326))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 14564368533) (lf 139104597409980)) (node (lf 936845489248239752) (lf 31339772796951) (lf 122060556353738) (lf 3293515)) (node (lf 32437673615371) (lf 1581121) (lf 1071983720075411622) (lf 95667175669776)) (node (lf 1876137) (lf 6241755211) (lf 1085498367919390896) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 16644595832) (lf 5033385995) (lf 5033385995)) (lf 1071952929991475342) (lf 122609976631495) (lf 3383707)) (node (lf 12013756563) (lf 66524279136297) (lf 16980353229) (lf 3318163)) (node (lf 103914386137229) (lf 1663171) (lf 9150634525732254580904) (lf 10939990040)) (node (lf 127005875298439) (lf 183623811153990) (lf 134156727763122) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 66526963769417) (lf 3326251)) (node (lf 47832446984199) (lf 4094124083) (lf 6510288977) (lf 3539303)) (node (lf 2080612369) (lf 5839069255) (lf 130857051963562) (lf 10940022812)) (node (lf 15637749897) (lf 123709085524113) (lf 2039929) (lf 136351119769646)))) (node (node (node (node (lf 873787397950750854) (lf 15369453626) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315267629) (lf 8929188018558074372242) (lf 8389566573)) (node (lf 95667109314694) (lf 133603213631667) (lf 9150562459341049888920) (lf 3375425)) (node (lf 119307280490633) (lf 139101174472891) (lf 2007269) (lf 3473785)) (node (lf 352291) (lf 15638143177) (lf 1958063) (lf 12885426206))) (node (node (node (lf 84122371432583) (lf 138551351017536) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417126) (lf 9003002018649834406036) (lf 1949918)) (node (lf 5570224147) (lf 1396146674501730326) (lf 122059885199514) (lf 3457359)) (node (lf 102814874558603) (lf 106115557171377) (lf 66527500754985) (lf 9664225296)) (node (lf 30239724216359) (lf 14027432139) (lf 7852679267) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 14362124374) (lf 13624254603) (lf 13624254603)) (lf 62125695688745) (lf 972895731106496662) (lf 3326235)) (node (lf 86321931657363) (lf 136902151184567) (lf 123709890928797) (lf 3490145)) (node (lf 846763051944411276) (lf 11953940565911115726914) (lf 16040960171) (lf 105563317338136)) (node (lf 8486322021408760414342) (lf 1712209) (lf 68727597867123) (lf 100067235512366))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 132504104607917) (lf 119311441764505) (lf 3440943)) (node (lf 100615582834823) (lf 3959840795) (lf 1013431976714764496) (lf 3285391)) (node (lf 4362330137) (lf 127008023060679) (lf 13429788191944442740780) (lf 105563585773596)) (node (lf 32438747488267) (lf 1008921229187940496) (lf 1693419988130136120) (lf 12214362166)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 7852433491) (lf 68727329366109)) (node (lf 114910844559503) (lf 1089971177395601554) (lf 14967087259) (lf 3547567)) (node (lf 972861642219094152) (lf 106115557073053) (lf 1612345848116068390) (lf 3375485)) (node (lf 1400995) (lf 1663051) (lf 1657386792527921200) (lf 15033171998))) (node (node (node (lf 110511187370119) (lf 15033983072) (lf 110511187370119) (lf 110511187370119)) (lf 97318524477583) (lf 1540279456911474710) (lf 3285391)) (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 68725987057693) (lf 3293523)) (node (lf 12550627467) (lf 12953551024) (lf 132506789404841) (lf 15369109520)) (node (lf 100617059377319) (lf 14832771277) (lf 63228563054643) (lf 1335363))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 62126769446929) (lf 53332287348821) (lf 3490079)) (node (lf 47830433718291) (lf 106115288604825) (lf 139103053717661) (lf 3228003)) (node (lf 8117414155484147122316) (lf 1679561) (lf 16040878283) (lf 123155503644696)) (node (lf 12416524455) (lf 6510223377) (lf 139104933028083) (lf 13087653934))) (node (node (node (lf 25840603750411) (lf 133056342933606) (lf 25840603750411) (lf 25840603750411)) (lf 132503030800529) (lf 136903762043081) (lf 3309873)) (node (lf 118209782145159) (lf 103916399648923) (lf 123709823844560) (lf 3457393)) (node (lf 6510092319) (lf 1035945575462789314) (lf 16980484301) (lf 123155772080156)) (node (lf 11745468587) (lf 1728595) (lf 136905641107641) (lf 12214640694))))) (node (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 12550791339) (lf 133605092925651) (lf 1121530463204868280)) (node (node (lf 81604190059559036492267526) (lf 136355683172466) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8855301943827497287824) (lf 136903762026649) (lf 3424567)) (node (lf 1253401) (lf 103366643761306) (lf 827491) (lf 3277173)) (node (lf 6509797393) (lf 14027399367) (lf 132507057627309) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 123158187999296) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 14295916693) (lf 139104664395965)) (node (lf 7674638247921714299016) (lf 7852236853) (lf 14967005339) (lf 3342661)) (node (lf 1269787) (lf 1135012671898730668) (lf 1071984270166999206) (lf 85771570872336)) (node (lf 1384611) (lf 1663115) (lf 132507057660081) (lf 16241279006))) (node (node (node (lf 900812294652502150) (lf 16107724912) (lf 900812294652502150) (lf 900812294652502150)) (lf 8781442908838841073806) (lf 119311441748119) (lf 3482023)) (node (lf 10403111059) (lf 1515577) (lf 15101304989) (lf 3490135)) (node (lf 121506572230805) (lf 680003) (lf 132506789159081) (lf 138548129792016)) (node (lf 127004935774343) (lf 15906480269) (lf 133605898215603) (lf 15033720928))) (node (node (node (lf 86321394720907) (lf 131956428636256) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783081) (lf 66526426882121) (lf 3326245)) (node (lf 47832446984211) (lf 1116998273120780456) (lf 1827031) (lf 3424615)) (node (lf 17044242358287) (lf 1876181) (lf 130857723248810) (lf 136349643374616)) (node (lf 15637815465) (lf 123709085556881) (lf 1117027414004498644) (lf 126455514972206)))) (node (node (node (node (lf 1597579) (lf 117660227125306) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 14430134419) (lf 1024059)) (node (lf 79174434898054) (lf 32439284424723) (lf 136903761928345) (lf 3391803)) (node (lf 101715094462601) (lf 33539064438813) (lf 1876195) (lf 3375481)) (node (lf 6510092313) (lf 14564335817) (lf 16175194343) (lf 11677319198))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 16443482325) (lf 139104597278908)) (node (lf 1204243) (lf 30239992635415) (lf 122060556353690) (lf 3342667)) (node (lf 10404224881745549475850) (lf 4362575921) (lf 1908841) (lf 100065222246416)) (node (lf 1876141) (lf 7315497035) (lf 1085498367650955440) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 16912449603) (lf 5033517067) (lf 5033517067)) (lf 1450033) (lf 999917878962176198) (lf 3293455)) (node (lf 14161240211) (lf 66524279136281) (lf 14832738461) (lf 3375457)) (node (lf 121506572181645) (lf 1728707) (lf 9150666052578913616040) (lf 95667712540696)) (node (lf 6715398561535624495238) (lf 183623811153934) (lf 1099011914909499570) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 15436914790) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 66526963769369) (lf 3375405)) (node (lf 84023517438318590189256710) (lf 4094124075) (lf 1585320401323098192) (lf 3342697)) (node (lf 4362330141) (lf 6912811079) (lf 1941613) (lf 95667980976156)) (node (lf 8560118009301034123400) (lf 132505178546321) (lf 66528306077753) (lf 138550143057966)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 1744981) (lf 8389566557)) (node (lf 3288473615) (lf 133602945163411) (lf 9150593986187708924056) (lf 3440961)) (node (lf 119309428007061) (lf 103916399599773) (lf 1892455) (lf 3506553)) (node (lf 417827) (lf 14564270217) (lf 16040911023) (lf 548894))) (node (node (node (lf 92918464454791) (lf 14362001475) (lf 92918464454791) (lf 92918464454791)) (lf 1360113478899417102) (lf 1761367) (lf 3162371)) (node (lf 3422773267) (lf 1396146124410372118) (lf 1810525) (lf 3490127)) (node (lf 10537361547) (lf 106115490054320) (lf 108807456308923179341512744) (lf 13087408144)) (node (lf 56628540153895) (lf 14832738507) (lf 7852679251) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 15369683030) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 999917878962077846) (lf 3359007)) (node (lf 117108525703317) (lf 101717107875993) (lf 139103322218701) (lf 3514795)) (node (lf 990878240020267148) (lf 1646787) (lf 15906660555) (lf 10201096216)) (node (lf 1384489) (lf 6510223437) (lf 68727597867093) (lf 102266258800686))) (node (node (node (lf 25840603766799) (lf 16912449637) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 123709622509769) (lf 3457327)) (node (lf 118207768879239) (lf 3959775259) (lf 123709958095064) (lf 3375473)) (node (lf 6509813785) (lf 118210990497927) (lf 16980517101) (lf 10469531676)) (node (lf 10994520700901422022666) (lf 1080978823225868432) (lf 1693419987324829752) (lf 13087719478)))) (node (node (node (node (lf 4764917767) (lf 138550948364346) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 6241853525) (lf 68727329366077)) (node (lf 97316510998665) (lf 1089973376418857106) (lf 14832787659) (lf 3178821)) (node (lf 972878684850667668) (lf 139101174472877) (lf 1612345298024710182) (lf 3391869)) (node (lf 1466531) (lf 1486229663507824650) (lf 1657386792527724592) (lf 827422))) (node (node (node (lf 92919001391241) (lf 1876163) (lf 92919001391241) (lf 92919001391241)) (lf 131403519221927) (lf 1540279456911376406) (lf 3293443)) (node (lf 10134659219) (lf 101167352135846) (lf 12839492372788570325020) (lf 3342675)) (node (lf 837755303000948874) (lf 12953518256) (lf 136904835915977) (lf 126453501706256)) (node (lf 96218610196615) (lf 15906513101) (lf 13651113095330339110962) (lf 1597603))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 91880723694654925561987088) (lf 66526426882133) (lf 3522847)) (node (lf 30238650343447) (lf 136902151184553) (lf 139103053652125) (lf 3260771)) (node (lf 990895282651824268) (lf 1745097) (lf 16040878251) (lf 15369175064)) (node (lf 11342766217) (lf 7583965201) (lf 136905641320661) (lf 117659421818926))) (node (node (node (lf 3154239499) (lf 138553901154406) (lf 3154239499) (lf 3154239499)) (lf 132504104607889) (lf 119311441666201) (lf 3277107)) (node (lf 819738705199775878) (lf 103916399583387) (lf 1859683) (lf 3482023)) (node (lf 1946361873) (lf 963880284776317062) (lf 16980484269) (lf 15369207836)) (node (lf 102815948431499) (lf 47834460741651) (lf 136904835801273) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f82446c40d089d 0x15d2447c73b04b6 0x9743ec48918a16 0x964399425d84b6) (w 0xf3212ec25d0e5a 0xd2428c489387b6 0x66428d48958686 0xe3c1b441938326)) (q (w 0x226639186e4912f 0x19d232bc7230cad 0x2276373889b8e26 0x227e432853110d5) (w 0x232450c7230d29 0x192c34d48a380b2 0x229638987108d37 0x1c4c37d48a78d2e))) (q (q (w 0x22ae2d088a98e22 0xda2456c5030a49 0x1c8c33848af88fe 0x1c4438986d09163) (w 0x22d629885f09167 0x17d245bc7230e1d 0x1c3a45cc6450e22 0x22d428c88bb9132)) (q (w 0xf8c39448bd8a62 0x191c37448bf8f4a 0x19c2461c51f1183 0x22dc34146719142) (w 0x23160f0854e9143 0x1bda463c3b5112d 0x22cc2fa48c98e46 0x197e325865e9167)))) (q (q (q (w 0x15d4350870d0de1 0x81c126457586aa 0x232e0dc82348de3 0x1bda466c5c10ac9) (w 0x1bfc32d48cf9162 0x81c3c948d18cee 0x3c416048d38f1e 0xd341a8856491ab)) (q (w 0x236607b845691af 0x236e0be81790e75 0x23760cf82990029 0x1b9246fc2cb0561) (w 0x88431648e19192 0x131441a48e3843a 0x15dc2d448e5904e 0x23a6190815a91cf))) (q (q (w 0x13dc27c8421118d 0x23ae27184b1095e 0x1732476c4810c11 0x15dc2b248ef8bba) (w 0x20d4189881e91e3 0xc8418d880891e7 0xc6c18248f391e6 0x20e43e1801491eb)) (q (w 0x23e616b811a91ef 0x1ad247dc6d70da9 0x123430548fd8dfe 0x144428a887505c2) (w 0x23fe13d833e8c17 0x1ada480c3eb09f5 0x240e33c86b78dae 0x52482c6450d0d))))) (q (q (q (q (w 0x57a483c133026e 0x1a3a484c4db0642 0xc6c436468f8e42 0x1edc483490b9022) (w 0x52486c139101a 0x52487c7d310a2 0x523ddc8230f76 0x52488c7c7107a)) (q (w 0xca23dbc80d0f6e 0x244e19d833f0446 0x199c1aa86430d4d 0x135c26983688d4f) (w 0x2456113833c89af 0x6c248bc31f0c62 0x11d4457491985ba 0x19de3238676915f))) (q (q (w 0x4fa34cc6990472 0x12b248dc00f0026 0x1a0a48ec34d069e 0x228415a491f8e46) (w 0x248e324868a9243 0x249628985150c55 0x131427c84ad118e 0x1c4c361492789c6)) (q (w 0x1b02495c6591253 0x24be387892d8e46 0x1c0a498c9050cb1 0xada499c5a10c96) (w 0x1b2249ac65d1246 0x1ecc00a49378c96 0x192c33d47b38fee 0x24ee49486b29273)))) (q (q (q (w 0x24fe1e8893d887e 0xcf20fdc1fb0491 0x250e18f894184c2 0x20943fc82cb10bd) (w 0x251e2668368928b 0x1c7a4a4c92d0d9d 0x192432e471f8e42 0x19760f081b08c93)) (q (w 0x1fec41382cb10d5 0x21e43e989189297 0x6c24a6c311062a 0x18f433f494f84c2) (w 0x6c231ec6630522 0xd52331c8570f86 0x67c181467f8d3e 0x145431647c3833a))) (q (q (w 0x1f0c48c89518a26 0x21e43e981b08f87 0x254e16e87c30fa7 0x199a4aac31f0679) (w 0x1812321c1a50c86 0x139431a46678bba 0x256609e830692af 0xc0a4a7c267129d)) (q (w 0x256e18883390436 0x181430485150cb9 0x14542e5465d8336 0xc54182495d8a1e) (w 0x2586207845292bf 0x11624b1c2070489 0x172a4b2c34b069e 0x140c2b349678bba)))))) (q (q (q (q (q (w 0x25ae39186b092d3 0x18024b6c6e70a39 0x19144b6496f8bba 0x25b62c185ac8c8b) (w 0x24de3468937087d 0x1f840d8894f12a9 0x1f1e3e3886310da 0x1a1a4a7c8c10d89)) (q (w 0x79c0d846879136 0xcf244dc2230c12 0x67c15f495584ea 0x1234305889b0336) (w 0xb4c19d833f0bda 0x10c40a880d88c17 0x1c4c359489b817e 0x25ce0e4824c92e3))) (q (q (w 0x183c3d382950f25 0x14724bac7ab0c1a 0x1f7400a49778a62 0x51c06c49798f5e) (w 0x20920a3c0c10862 0x133c0ab493f927e 0x143c28a85c892f7 0x25fe102824892fb)) (q (w 0x102623a840908a5 0x15320e9c19b03a5 0x26062d685ab0722 0x205c3d181290f01) (w 0x144428a86029307 0x3c414982c0930b 0xe3c1ca85ae930f 0x1bf632386fc9313)))) (q (q (q (w 0x262e3ef84630fd9 0x263610e822b0ad1 0x263e28983bf0b15 0xba24c8c8a90bed) (w 0x233c2ce49938356 0x265e2028450932b 0x742173c1ab05cd 0x7ac1cd41d183ba)) (q (w 0x2666343823a8737 0x4330871b0c6d 0x14bc2f9499b834a 0x267e23785f4933b) (w 0x1c124d0c5d50f51 0x10b406c47058e42 0x26864d087aa9347 0x18de31c86370001))) (q (q (w 0x18e632686830565 0x1f62326c42309c1 0x1a42341c7d50596 0xb3c2fa464b8c96) (w 0x267e167899e8d23 0x14124d2c1b90a3d 0x1a22282c1a10a1e 0x17c2b646478c8e)) (q (w 0x16c2b649a780ba 0x233c11c49a980b2 0x26ae2bb8566919f 0x1684464c8c90d61) (w 0x26be2e9862a935b 0x1e524d8c5770c55 0x13244a349b38596 0x8da4dac4ad128f))))) (q (q (q (q (w 0x103c25a49b7932a 0x10ac2f349b98276 0x26f62b789ae9377 0x12ba4dfc4a1060d) (w 0x191c37449c18276 0x270e21284148c8f 0x29a4e2c2790145 0x6e415849c784d2)) (q (w 0x272e21786309393 0x27361a6834f0969 0x1aa24e7c52f0a31 0xe5c05646a98e36) (w 0x274e18a862e93a3 0x9643f482570e81 0x24b437b49d58462 0x276620684b493af))) (q (q (w 0x8e24edc7130dcd 0x130c1b44995932a 0x248649085f293bb 0x1ac24efc42906d1) (w 0x79c2a648b7916e 0xda24f0c5a90b5a 0x11dc1b449e38856 0x279e22989e588e2)) (q (w 0xda24f4c6870469 0x17a430049eb8912 0x27be26089dc93db 0xa1614381ab0509) (w 0xa1e28e86470569 0x180430281eb0a95 0x27c60f386088c8f 0x19ea4f9c3a70969)))) (q (q (q (w 0x7740e9467b9266 0x27d616282c11267 0x1d363ac874d0029 0x27de146828f1335) (w 0x5524fcc6270bd5 0x13da034c069063a 0x524fdc4530846 0x78c17441a7834e)) (q (w 0xda2174c33d0676 0xa5416249fd87d6 0x13ec1de84f693ff 0xd741b184951403) (w 0x281629786029407 0x281e27c88c709ed 0xcea504c2950615 0xc441834a0b85a2))) (q (q (w 0x1a9e35381a4941b 0x283e19f82230675 0x284627c838f09ed 0x1802509c42b0c55) (w 0x10c1b44a158a92 0xe241bf4043835a 0x286636b8700942f 0x286e26683a10961)) (q (w 0x172246cc8af11b1 0x287620584af085e 0x181250fc4c50c5d 0x692510c60103d6) (w 0xf14053463d8c7a 0x164c4b44a23877a 0x18ac2ab85c892d3 0x12d41db84ae944b))))))) (q (q (q (q (q (q (w 0x33417e813e944f 0x28ae14a85d09453 0x1722516c3e709f1 0x17142f34a2f8a06) (w 0x28ce2b1830a9463 0x281a51ac27b0b55 0x12141b44a078c66 0x120c4f54a378916)) (q (w 0x27f61f289fc93d7 0x26242d5858706d1 0x1c940b687489473 0x2a401080469477) (w 0x15f42b24047815a 0x286650c86d4947b 0x166a51fc2950b95 0x167a1f0c53307c2))) (q (q (w 0x10343f54a4187b6 0x15ec2a74a438c1a 0x15b2522c5df0362 0x140c3198a47874e) (w 0xacc49186c69493 0x24644c689149247 0x5c43b749158c66 0x1e3c526c4cb1497)) (q (w 0x293e27184b30fc2 0x1e3a528c3db0b35 0x241c3b74a5382ee 0x1e3c3ee87af02e2) (w 0x295627187e0920f 0x2822483ca4f120e 0x14f42934a4f8416 0x296613c833e94af)))) (q (q (q (w 0x132452dc60f0fdd 0x74a52ec7d70966 0xc8419d4a5f83b6 0x294e529874e94c3) (w 0x241a531c1770e9d 0x15641854907874e 0x1f7452e88dd0ba2 0x299630787d694bb)) (q (w 0x17342f087ef0276 0x241c00a8a5d019a 0x299252ec7af0fba 0x17843f785d111ba) (w 0x29743ee85570b92 0xb5c1614907920e 0xc4c19d4a5d8386 0x29a608f874e94cf))) (q (q (w 0xcfa535c5e114b5 0x4e45254a6d83d2 0x1fbc48a8a6094df 0x5f4307874f0fb2) (w 0x29bc3eb813f02ee 0x1ebc3c78a4d0966 0x295400280030fca 0x29ac3eb4915920e)) (q (w 0x1dba526c5c91456 0x188434184bd0626 0x1c8c387871d0bea 0xc1c21f830d0d82) (w 0x29343ea829b01d6 0x1f843c783711316 0x139c27184a90fbe 0x177c2f087ed0fde))))) (q (q (q (q (w 0x156c2e485d10ba6 0x1ebc3f389150aae 0x1c7648380050ade 0x6c42c581c714ad) (w 0x29360188526922b 0x24540d58a450a4a 0xd8c28185c90bc2 0x1ebc31989070e3a)) (q (w 0x13fc2b6471d8fca 0x146445d85f6920f 0x29163f387e90a62 0x17242a8c5510c69) (w 0x166c470851894af 0x29c629883db14d7 0x2372363c6d70d8d 0x246419f4a738416))) (q (q (w 0x29d61c0844e9233 0x166a53bc5530c69 0x1fa429888b51152 0x1a743464a798fce) (w 0x113c01784528d1b 0x12b42178a568d3b 0xf6c53c4a578e3a 0x29dc52b4a798fd2)) (q (w 0x1bfc362471d8e3a 0x28642774a57887e 0x29ee1ed8a198b36 0x83253ec1eb067d) (w 0x23242cd4a7f8602 0xce2540c3db1126 0x1a7453a4a8384f6 0x93c054872c94eb)))) (q (q (q (w 0xb0a04bc075012e 0x1822542c031005e 0xb40e94a8785b2 0x1ba2544c2bf0582) (w 0x36c28f845b14ae 0xafc16081b30cba 0x29fa52bc1b105b2 0x4e43b74a7f80ba)) (q (w 0x183c0b887d71517 0x2a3e3c787e1151b 0x1e3a548c52f14d5 0x138c5474a8d951a) (w 0xf0c1dc84ad0966 0x1c741b4857d0fde 0x191a38ec7e50fba 0x275c21d4a8f884a))) (q (q (w 0x275e1ed83710b36 0x275a084c10914d1 0x29a63f6898b0a62 0xf42549c3710875) (w 0x1bdc359859f012e 0x1b0436187230e26 0x2a4204bc3db0876 0xb8c37086090a02)) (q (w 0xd5435281b10d9a 0x1184232845d0e9e 0xdc404b845b0d87 0x1ebc3d687db07b6) (w 0x15bc2d987e50fc6 0x1fa43f3871d07fa 0xf1c2bc83a90b02 0x1f742058369077e)))))) (q (q (q (q (q (w 0x1c7420687df0fca 0x15e43f48a690fc2 0x103420587df06d2 0x15bc3ee87e50fc2) (w 0x2a563f3871d07fa 0x2a5e1e183bf09e9 0x2a661e183bf09f1 0x2a3e1b489eb151d)) (q (w 0x1a7a54dca430fdd 0x1a7e1aa86db0e36 0xda236dca991529 0x1f9436d8a958816) (w 0x18d236dc71d0fba 0x15f454d4a998b1a 0x1f743f2840706d2 0x1b0c4c54a9b8e3a))) (q (q (w 0xf6c1b8809708b6 0xea41df8581078e 0x1f8c3d787ad0fb6 0xff42b785b30fca) (w 0x1f7c3f487e70e3a 0xcf43ec46c39536 0x191c5344a9d82fa 0x1b0c1b48421084a)) (q (w 0x1f743f28a9b0fbe 0x1f9c38e83fd0ade 0x14c428c46c38fd2 0x295254dc4ff14d3) (w 0x2462361c6db0d86 0x1f64396874f04fe 0x1ebc0be817b02ee 0xb4415f46db8fca)))) (q (q (q (w 0x29562bc8a949233 0x1c743f287dd0d86 0x2a7e06582c08d87 0x150429381dd0c11) (w 0x15040e285269543 0x2a961ed84ee9547 0x16042b68a7f0961 0x102c1b483b90786)) (q (w 0x18d253fc5930a06 0x2aa63618aa78b26 0x1174350c6a106a9 0x6c2555c70d08c2) (w 0x25c1b585250a82 0x164c28183fd0ade 0x1ebc3f2871d0d86 0x116c55081b0812f))) (q (q (w 0xefc2c083c7012e 0x138c3ef83690fc2 0x1ebc554840d0816 0x140c38e87dd0fca) (w 0x25e3f486c30b26 0x1494293803106fd 0x1494462852c955b 0xf6c297859a918b)) (q (w 0x1b0439186f7155a 0x11343ef898b0876 0xff42b787dd1552 0x23141b587e90e3a) (w 0x1b0c2818593012e 0x17ac2e5444d8fca 0x138c1b48a7f0afa 0x25c22687e10816))))) (q (q (q (q (w 0x1c743ee87e50f5e 0x180204bc6c30a06 0x295404b444d8a72 0x25e38e87dd0fca) (w 0x294a361c5dd0c55 0x1f743d7801501e6 0x29561ce85688e3b 0x120453fc1830e9d)) (q (w 0x133c3b787dd14ea 0x1f741b483a1095a 0x11e453a4aa98fca 0x139c3ee8aa90fc2) (w 0x2abe537878e9553 0x1f741b48a8d144d 0x130c2564a8d8fca 0x2a343f08ab18742))) (q (q (w 0x2a363f287dd06d2 0x1fbc559c9470d85 0x1f943ee8a8d156b 0x7842a54a8d812e) (w 0x1e3a55cc609156f 0x13ba55dc76f02e2 0x97a4a4c43f1292 0x1bdc2d0817d02f6)) (q (w 0x29ac37285730e46 0x19f4304852f0a32 0x6c436681d705c6 0x11741aa874f0d4a) (w 0x252422d846108ca 0x1f943f187af0fb6 0x12ca12fc7e70fd2 0x97c25b84bd1516)))) (q (q (q (w 0x3ac30787d70402 0x1f9c1b887e907b6 0xa541008a5684bf 0xdc412f87d514ca) (w 0x15942b4878f09fe 0x1ebc27183a10fc2 0x1f943ee83690752 0x1f9c04b8aa90fbe)) (q (w 0x25c55a8a8d0c66 0xd5212fc7e50fba 0x1464366836f0d4a 0x17240d284ff0cca) (w 0x174c2eb85d903b2 0x1c0445a85f70b42 0x1b5436b87170dd6 0x14c450c84ef0ae6))) (q (q (w 0xe84256436f87b6 0x29d422d836f096e 0x1f8c3d687db0fc2 0x1f741b483a90fce) (w 0x97c3f687e90fca 0x174c27f85c88cfb 0x1b562f585c88d4b 0x1f741b48ab10cf9)) (q (w 0x262c1b7467d8fca 0x12b425b84c30fc2 0x1eb43ed867d0742 0xda41d487e70fc6) (w 0x1fb43f487e50fba 0x12dc315467d84be 0x174c39186cf09de 0x14c428c88bd0dca)))))))) (q (q (q (q (q (q (q (w 0x1b5e3f483db0fce 0x13bc45a84b7135d 0x26d24d7c6cf0e1e 0xda433e87ef0742) (w 0x15d233ec7e50fba 0x1684236846b042a 0x1f6c37b89af0b36 0x11b63f785310fc6)) (q (w 0x1b3c236861d09dd 0x29c445e86e50e46 0x13fc1b883db0a32 0xe843f085651316) (w 0x18cc27387df09c6 0x97c3f685310cfa 0xea43f380970fd2 0x97e3f287dd06d2))) (q (q (w 0x97a236c3e90b59 0x3cc3a745759532 0x19f622d846f08a6 0x6c24d7c17d0f1d) (w 0x16a42d685450436 0x1cb252bc7e50f5e 0x295c532c3e902f6 0x18d427187e10f1e)) (q (w 0x295e2c683a10ad2 0x27843f08a650f1d 0x163452b857509c6 0x1f743f2836904be) (w 0x9fc396425f812e 0x15d60be817b0fb2 0x157432384290959 0x4f425a4a578b1a)))) (q (q (q (w 0x2a2e26486c294cb 0x17243f28a570c69 0x298a52bc25f0bbe 0x3ac1594a8d890e) (w 0x1f5c14a87d51553 0x1bfc344828b0c1e 0x14bc16385190dd2 0xdc454686010c0a)) (q (w 0x1fbc3ef87e10f1e 0x295c54584e709c6 0x177c2e485cd09fe 0x295e12f87e7012e) (w 0x2a2e44988b71169 0x10fc16380db0211 0x1bfc38786c50bea 0xf3435886b50e46))) (q (q (w 0x1fa42c689e107aa 0x1f7c4c583711516 0x1f94256839d14ea 0x295c3f680970fba) (w 0x10cc21585d30fce 0x1f82084c25f085e 0x10bc215810909ee 0x15c450c410984be)) (q (w 0x2a362ae84ac8d6b 0x97c31a84290b92 0x262c5524ab58212 0x12b425b84c10fc2) (w 0x146437287230d9e 0x1fa43ef853106e2 0x1f742c6855d14ea 0x295c3f6825f0fce))))) (q (q (q (q (w 0x2ad408485c909fe 0x1b9606b84348213 0x18d2552c4c90c55 0x29a43f441098212) (w 0xf6c35a4ab58fce 0x22f21b7c53106de 0xdc41b78a710c3a 0x224c4b886e686df)) (q (w 0x18aa35ac7e9156a 0x1fba373c5e109a6 0x1f6c3f4836f0dae 0x172427f87e30f5a) (w 0x1fba36bc7e706e2 0x6ac36d48bd8c56 0x6c24b8c7e51302 0x1e3c4b8827d04ee))) (q (q (w 0x1b5c4b8c9e107ea 0x1ebc27187e11316 0x18cc3f683630fca 0x97c52b81090fbe) (w 0xe742b246d7812e 0xdc41b78a8b09fe 0xdbc4b887e886df 0x1f8c3d787ad0fb6)) (q (w 0x262c31987e70fca 0x17843f784e30fc2 0x4243ef86d70ba6 0x25c12f83630fda) (w 0x6ac4c0425f94ae 0xdbe3f286db0aea 0x42608484e704bd 0x97e27c842909f5)))) (q (q (q (w 0x13ba36bc3130609 0x135c3154971896e 0x29c61b8889294af 0x1c4638887130d66) (w 0x1c4e17d821d0419 0xda255ec4e30c69 0x164c55e4abf8742 0x17c2561c1091583)) (q (w 0x1f74556898b0a5e 0x32400a4ac58fda 0x2b1427384530d3a 0x224c35887230e1e) (w 0x1fa41ce87dd0f5e 0x1843f288c506d6 0x6c410d8a9c8d63 0x139c556878f0a7a))) (q (q (w 0x1c4c3ee87e50c6a 0x177c35887af00c2 0x17242e987e10856 0x140c2b289690ba2) (w 0x2b0c0848593012e 0x15943f287dd157e 0x4242c980970a06 0x1ac629c85a88213)) (q (w 0x1f744ee840b0211 0x116c27b47af8fca 0x1ba437f86c50876 0x10343ef8371156a) (w 0x18cc3f383fd0f5e 0x1ba62c6810909fe 0x4e43c7816b0edd 0x12c437fc60f0fae)))))) (q (q (q (q (q (w 0x2a3c246874f0986 0x1fbc37487ed0c8e 0x1f942e0855d14ae 0x18cc08480970fba) (w 0x24bc21d46e98b1a 0x295c52d87d68f5f 0x1f743f285c50602 0xb0401682be94b7)) (q (w 0x1fbc37f874e951f 0x22d43f685dd091a 0x10ec36087230e1e 0x172c2e98a0108b6) (w 0x130c2b584b114b6 0x1f7c1b483710742 0x1f743f2840d0816 0x1f9c08483fd012e))) (q (q (w 0x1ba42c687e90c66 0x14161a885048d83 0xa7a374c0c301b1 0x66c0e7429f833e) (w 0x179e28a85e6839f 0xe0a2f4c5150bd1 0xd2c1be43838696 0xdfe1a5837e86fb)) (q (w 0x83214ec19f0539 0xd3c20a420d833a 0x7560cd81d4882b 0x17921c0c34b0701) (w 0x67c14d45e58a2a 0x17ae28a85ea8537 0x152a37fc34d118d 0x14442a7454b8a22)))) (q (q (q (w 0x162e289858a8a9f 0x27622a6c5110a99 0x66c0e8472389ce 0x231e1a789c283a3) (w 0x285a4ddc5151375 0x145451849c38696 0x27e621789f893b3 0x14da389c19f0e25)) (q (w 0x14342ed45098a12 0xe7e1a2839e8a1b 0xa420fbc19503ed 0xd1c2014291832e) (w 0x10061a384008807 0x1022280c1990a01 0x3d452e440981e6 0x176e4a689528a6f))) (q (q (w 0x13da4a9c34d140d 0x1c48a4a0789aa 0x18fe31f8000922b 0x2320c6410001) (w 0x194405e40018c76 0x18ee33081a4817b 0x8620d2c6650349 0x1a8c1aa42198cde)) (q (w 0x2f639080bc86ab 0x1b72328c71b0cd1 0x1c3400046618e1a 0x199638686a08003) (w 0xd52334c6f50dbd 0x1b3432743558dea 0x194e36686528c9f 0x1af2337c6cd0d59))))) (q (q (q (q (w 0x1b3431f46a18d9a 0x195634986548c7f 0x1902336c6930cd9 0x66c00a46418d26) (w 0x6860d080148337 0x520cec19d0029 0x6a400a419f833e 0x1a4e3de80148353)) (q (w 0x52351c78d0029 0x1f3400a46ad8f92 0x1b363e580148d7b 0x5236ec76d0029) (w 0x1cac00a46df8f9e 0x1e00381b0802b 0x6c2006c00d0361 0x1efc0d840118022))) (q (q (w 0x141c1a485008363 0x141e21289d88a03 0x68237ac51513f1 0xd0434941a186a2) (w 0x6c641f81b08d27 0x1ab2351c7990d45 0x212435e46ad9086 0x1b3642386cc8d7b)) (q (w 0x1b7a36ec7790db9 0x1cdc00a46df909a 0x1c3618a87c2802b 0x146238dc5131229) (w 0x2a540844721929e 0x22d2395c7e50fba 0x1b84280476d8f5e 0x1b063608abc8f1b)))) (q (q (q (w 0xa6a3d7c3a10ac9 0x2a9c36047bd839a 0x1c0cf46c189c6 0xf0c2d647bf801a) (w 0x1406589f48f87 0x1f2631f86808197 0x17423e5c58313c1 0xcf23e6c5cb084a)) (q (w 0x17ac2e647cf863a 0x24560e682c2907f 0x28b24ecc6410dc5 0x1c4bc49f589b2) (w 0x14aa4fcc00d0022 0x7344bc4a178366 0x296e18a86309463 0xafa52ec1750f1d))) (q (q (w 0x13041b44a9583b6 0x27e2561c7dd0fca 0xf32562c7e505be 0xcf2563c59b1192) (w 0x2b26189815b0142 0x18ba565c56f0ac9 0x8842c54acd884a 0x10f2568c56d159f)) (q (w 0xa40cd4ad381c6 0x1a74063897895ab 0x12bc02f8ad788a6 0x2b6e2028ad9895a) (w 0x2b0c56ec4e309ed 0x2af62c68abc9587 0x1f5a56fc60d0fd5 0x1fbc50f83150c22))))))) (q (q (q (q (q (q (w 0x1d3c52e87d90c1a 0xda456184850856 0x1b043f587dd0fca 0x2b0e35b83cc94bb) (w 0x2b863b7832102b1 0x1a9e2b985710d4d 0x17bc19f824f0b41 0x88c1414ae3858e)) (q (w 0x17da572c33f0676 0x17c437b870f15c6 0xc3419d4ae38e1e 0x9d4188833c95cf) (w 0xe7409384b095d3 0x2bb62f1862a95d7 0x2bbe1fe839d0959 0x22f2578c57b0b55))) (q (q (w 0x32a2eac5d30baa 0xb4c19d40cb81a2 0xcf2579c313117b 0xac22c4af5849e) (w 0x2be629785a895ef 0x22f257dc5e70c55 0x5dc3ec874f0642 0x1f944fc4afd82fa)) (q (w 0xda257fc22313f3 0x18c426ec4dd09be 0x5f43b787d90642 0x2c063f287dd02e2) (w 0x48a581c2dd13f1 0x10a45094b0583da 0x2c1e13b89f89427 0x284c57d4b0984fa)))) (q (q (q (w 0x2c36190833c9617 0x1e3a587c53b0a49 0x2bf43b746db8db6 0xe1c2d44afd82e2) (w 0xe442d54b118716 0x1a843704b138b5a 0x22b62c988ac962b 0x159258bc5030da9)) (q (w 0x2c6e2c98b198a06 0x2c762fb82a50a19 0x101e2f084070b91 0xf3258ecb1d0be1) (w 0xfd21d8c3b1075a 0x16342d485ab1612 0x14bc57d835f06c6 0x1fb431585d30be2))) (q (q (w 0x12c00c86409613 0x100a58fc3d1079a 0x2c8621d843f016a 0x2d42018b1f0d7d) (w 0x22b205ac43b087e 0x22b2591c0970a76 0x27e41b4853d1622 0x2c6410e85e10742)) (q (w 0x15dc318862b12d2 0x2c962c787e50fba 0x1aec084838506a9 0x1f8c21d8b2107fa) (w 0x25e2590c7eb0fb6 0x2c043c74b2786f2 0x1fbc2bb8afb06be 0x155c2594b01896e))))) (q (q (q (q (w 0x166c30e85f09653 0xcfc13c89f88c3b 0x61c3ec872d122e 0x1b2c25f4b2b8312) (w 0x15e43d744bf8cca 0x1ebe27386348d97 0x26c457d842b15b5 0xcfa56dc4e70aee)) (q (w 0x12c1cf4b2d84fe 0x292597c3d1079a 0x2c0c3a743bb8776 0x6240c18b2b0fb2) (w 0x239e2c688e69607 0x1c7638e80f714a5 0x2b66273840d15b1 0x2c64595c3a10e55))) (q (q (w 0x2cc64568b230a76 0x14c02c80a50e59 0xde4277897907ba 0x25c368838d070e) (w 0x10ec58c856d1252 0x140c1fe8413093e 0x4dc2704b3386d6 0xd7c0844b358e46)) (q (w 0x113a59bc7e5162e 0x4241ba88ad072a 0xd741af8b349673 0x2cd62068109074e) (w 0x1dba59dc21d0419 0x4dc3914b039606 0x2cfe55784ae967b 0x261c5184b41896e)))) (q (q (q (w 0x27ce09e89f29463 0xb1c2978a310a55 0x237a5a1c5f50be2 0x17dc2dc852f142e) (w 0x285e3ea86830bea 0x4f45a2c3a70961 0x1f642c98a16968f 0x10ec2db88b4942f)) (q (w 0x1b3c368892d114a 0x16d44608ab49693 0xff421d876d0d8a 0xf6c5a484ef1682) (w 0x1f9c1b88a990fd2 0x262c3ef87ed154e 0x2d063f586110fae 0x16b4396853d160d))) (q (q (w 0x18cc1ea83dd11ce 0x18345804b078aee 0x8044fc4b018fd6 0x15a429581db1697) (w 0x126c29d8b131622 0x1b444528b09128e 0x15dc5838b0109de 0x262c27487e50fba)) (q (w 0x18443eb860d0fde 0x2c065a086330fd6 0xc54583c70d0675 0x2c260be87d9122e) (w 0xb5c0e2803f03dd 0x27e4297824f04ba 0x15fc18a859b0b3e 0x174c2ea862f0ade)))))) (q (q (q (q (q (w 0x18443eb860d0fde 0x4f41d384b28bab 0x1f5c2ea8b42969b 0x156c18345d58c22) (w 0xc5453786310966 0x18343f785d5142e 0x175630887d7169a 0x2c225a7cb1f0d5d)) (q (w 0x18343f78b51896e 0xb0a5a9c6110fae 0x1f542fa82c71462 0x10ec06d80eb0b6e) (w 0x2d342ea836b1292 0x1b6434686110fae 0x1b4c37e86cf125a 0x175627786d1114a))) (q (q (w 0xc1c29785590a49 0x28c62b786290b36 0x36c4fc82d70581 0x16dc316843d0e26) (w 0x18343f78b430ba6 0x18443eb82010416 0xc542f3862c8e27 0x28c42b48713142e)) (q (w 0x1f5c30687ef0fda 0x482389c7eb0c22 0x17d416382c10dd2 0x36c07585b70faa) (w 0xe241c689490876 0x126c24e871306d6 0x1754264894709a2 0x1a3449686fd114a)))) (q (q (q (w 0x1b6436786d30da2 0x1f943ee8b5309de 0x1fbc4c587df0fda 0x1e3c31987eb0c1a) (w 0x2c043f483db1682 0x127424c8b08893b 0x18343f781770e9e 0x1e3c3f586110fae)) (q (w 0x126c57d449d9682 0x15dc4f0856506be 0x1f941ea83db0fd2 0xdba2dbc5050c66) (w 0x2d4427745d58aee 0x1fa40bb8b490e9e 0x1f9c1b885b70baa 0x2d04319878f093a))) (q (q (w 0x1fbc4c587df0fda 0x1fac30887d70c1a 0x16de075878e893b 0x16dc21e83fd167d) (w 0x2c9a2dbc6cf125a 0x2c642b680970416 0x1caa2eac5930a06 0x17541d083a7164e)) (q (w 0x2cdc30784130fae 0x164c5988b250fde 0x8841ae858a8bab 0x140c58c856d012e) (w 0x24bc2f847138b26 0x13bc0758617087a 0x7343ea85b70f1e 0xde4456852d0a5e))))) (q (q (q (q (w 0xe841d3872b12f2 0x104c3eb8713094a 0x1fbc59b860f07fa 0x140c4c587df0fda) (w 0x17543f483db0b26 0xde429645b7893a 0x140c14b8979039a 0x2b843ec45d58b26)) (q (w 0x334061817d02e2 0x12ca4f0c5030ba2 0x175452483a700ba 0x4242e889e10536) (w 0x1dba2eac78f0a06 0x5f40b887d911d2 0x15b42bf820d00a6 0x175425284a71632))) (q (q (w 0x164c2818aa70f1e 0x1e3c5848a628bab 0x16de24e85b70baa 0x2ccc58c8b230e25) (w 0x262c3ef8b37093e 0x149a2eac4b70b26 0x18d2474c52d0716 0x17243118b190936)) (q (w 0x1fa24f0c5030b26 0x2cc42b7852f14f6 0x127c5998b19115a 0x16dc25b85d513c2) (w 0x12744c587df0b26 0x17560be87d88b6f 0x13ba4f0c315060d 0x174c54548b39166)))) (q (q (q (w 0x18d42c687e9144a 0x285e3f384ad073a 0x18c4589854715fd 0xf6c3f4857711ce) (w 0x14c45714a2587aa 0x10fc36d892d0fd2 0x1f543ec80eb122e 0x1e3c5128afd02fa)) (q (w 0x1fbc0848a170c66 0x1f9c1b887d70c1e 0x12742db8b3f142f 0x28c63f687df1316) (w 0x4241af8afd0bd5 0x16dc50b82950b9a 0x1fb43ef898b093a 0x2be428c4a498f1e))) (q (q (w 0xd7c36a84ff0aae 0x18c2531c7e50212 0x175418a8a7b8aee 0xf343f483d514c6) (w 0x29bc259839d14e2 0x10fc36288fd1182 0x1e3c52487d501d6 0x1fb450b8a310c66)) (q (w 0x1f9c1b8849d1316 0x22d22eac7df0b6e 0x229405a843b083a 0x1b3c368896b125a) (w 0x285e1b883db09de 0x138437a81390609 0xa541ae835f0b9a 0x1fbc30787d70212))))))))) (q (q (q (q (q (q (q (q (w 0x285c54c87e89463 0x16dc3f384b71493 0x1fb43ef898b0b66 0x175424e87db0f5a) (w 0x273e4e788e694c7 0x146429785750b5d 0xf5436a88c109fe 0x10fc4a4835f0d8a)) (q (w 0x28c43ea80eb0212 0x262c3ef84e90fca 0x13445254a31896e 0x18cc3c78a311497) (w 0x12dc50b87e914c6 0x1fb43d687db0baa 0xdc424e85b31316 0x17563ef85b70fce))) (q (q (w 0xc2c2b185eb0b95 0x2aa518c2950962 0x17d430c8333049e 0x1b2434d87d90d06) (w 0x2aa30cc92d0e1e 0x1cb401c861904fe 0x1fa403a83d507ba 0x29c41e983cd0e56)) (q (w 0x12c4518839d0742 0x102c3f68b4712f2 0x1b1447e849d0826 0x1fbc30787d7155e) (w 0xdc42ea83fd0876 0x262c3ef85b70fce 0x1b6c2bd836e8c33 0x285a1b7c78f0c66)))) (q (q (q (w 0x1fa41ed85310c3a 0x1f6c3f7861906de 0x12742d987ed0f5a 0x24b438786c50dfa) (w 0x262c2ea83fd0876 0x1f7c2db87e706e2 0x1fa42c68a2486df 0xe743958a71079a)) (q (w 0x18661b884b11436 0x16342bb88cd1361 0x1b843378b2e8c3b 0xf6c50b85010762) (w 0x12ac30e87e9156a 0x16cc3d687db0c32 0x10ec36288c111fa 0xec63f3837107fa))) (q (q (w 0x14c427f8acb0b35 0x18743f48ab507b6 0xec431984a50fce 0x230424e87ed06de) (w 0xff421d86c50dfa 0x1f9c1b8898b0baa 0x29221b7c7df0b6e 0x17541b784b70932)) (q (w 0x12742d985b70fce 0x1f7c3f687ad0fb6 0x139c59f436f9316 0x18bc18d8b028763) (w 0x15bc2bf8a790ba6 0x101455387ed15f6 0x18443eb8adb0762 0x1fac30687ef09ce))))) (q (q (q (q (w 0xdec22b449d86de 0x175614e830a8b6f 0xda430cc37708ad 0x1fbc3f287dd0afa) (w 0x2d1c4bc845b0c1a 0x1fac27386110fae 0x10144bc80f715f6 0x11bc3a783b1081e)) (q (w 0x1fbc3eb8b47093a 0x1fb43f5860d0c22 0x11621d8c36f09ce 0x4241c4849d8e3a) (w 0x2b6425784ad00be 0xdbc27383b1081a 0x1a0e588844e8763 0x1c2c44883531639))) (q (q (w 0x76415286430de6 0x168445a85f7042a 0x1b4c36886fd114a 0xa9629884ef1432) (w 0x1b4e3f784d11575 0xe54473470b8c1e 0x1834369471d871e 0xc2a369c3b10fd6)) (q (w 0x16a2466c37711ba 0x2334227838f072a 0x4e439185630aae 0xd741af86d509c2) (w 0x1f74084858d166a 0x103427384e90fca 0x15dc38e86829317 0x1f744c589470b1a)))) (q (q (q (w 0x1a0e20684e70fca 0xe7435a836b0939 0x138427f81390e46 0x2cd41ae835f0daa) (w 0x1fb43f281091672 0x127620684e709d2 0x1ad6227847f14fd 0xf6c3d687e30549)) (q (w 0x1c8a152c7e90fce 0x19f44bc813d074e 0x1ad41bb8375054a 0x184c4a384d10ede) (w 0x16cc2068683093a 0x12dc38587d70da6 0x1f943ee84e70762 0xc1a152c36f0fda))) (q (q (w 0x34a1b7c20b026a 0x33c20a40d381aa 0xe8455883b18962 0x127627183630986) (w 0x10ea33ec9fd09f1 0x6043b7468387fa 0x1dbc0c287d88d6b 0x22b43f346d38e5a)) (q (w 0x25e6100858a8e17 0x262e1528abd0fc1 0x1f94389849f162d 0x122c35a874e942f) (w 0x1b4e1f686d28d6b 0x131c36986b509f5 0x1f6436084e31422 0x1b5449686828d6b)))))) (q (q (q (q (q (w 0x29142fb84ff0e1e 0x1fa43f385310fca 0x25e42b246838fda 0x1ad43f546d38ada) (w 0xa943f087ef0c1a 0x48c44d81248d6b 0x5b43c7489b8676 0x2896100830692f3)) (q (w 0x25e43964a318622 0x131c3b784fb07da 0x1f84271872d9422 0x2a544fc4979854a) (w 0xcfc50787d5052a 0x1fb434182c7059e 0x25e422d848b0e9e 0x284450b87e706e2))) (q (q (w 0x183c3eb87df0d6a 0x1fac360835f09c6 0xa943f087ef0c1a 0x15c42cd46839316) (w 0x2b7c3f746b587b2 0xe1c521844e8fdb 0x13ec360847709ca 0x1fb427286c108ee)) (q (w 0x1fbc15287e10d06 0xefc1b18afa8d07 0x131450884f914ba 0x1fb615287e10d06) (w 0x1fb24bcc57d15f5 0x1fb615287e109c6 0x1fb436084c51421 0x1a0e34182a50fc2)))) (q (q (q (w 0x1a0a3f6c295057d 0xa9615287e109c6 0x132e26784cb06d1 0x15942b683c3159d) (w 0x19fe354867e8d07 0xdc41d686a9965e 0x107c1ed8a7108c2 0x1fa42a188e6883f)) (q (w 0x167a4c5c3d507b6 0xb5419c4a179192 0x149401881ce9487 0x150c1b44a458a4e) (w 0x11f423983689493 0x298e02e820c94bb 0x29be2b2856d0b02 0x29e625c845d09dd))) (q (q (w 0x29fe29283891559 0x2a2e247848706d1 0x225a54ac2e1067d 0x16a244bc429077a) (w 0x78c4fc4aaf8af2 0xec61d884ac956b 0x2aee2bf898d0c61 0xda2567c4e7154d)) (q (w 0x2b7e3188adb8afa 0x12ba570c2e10c11 0xc843184ae38266 0x28f61d08a3c95f3) (w 0x2bee2bf83190c61 0x2b143a7818f0fb1 0x23cc19d4ac585c6 0x5c40be876f0fb2))))) (q (q (q (q (w 0x2bec4fc87e1158a 0x2bf615287ef0fae 0x15f431882ff0ad5 0xa7217fc3a11436) (w 0xc0c57fc307019a 0x18343088afc9603 0x2b144fc4afd8fd6 0x1f845258afc958b)) (q (w 0x1fac30687ef0f1e 0x28f431982fe9497 0x2bf62c9850485ff 0x27b2581c2ff0c6a) (w 0x1aba4f6c35f0722 0x131427b4b098c82 0x138c3f5860d0fde 0x11e424e4b1d9496))) (q (q (w 0x1f745258b1d13d6 0xb12525c2a50fca 0x148c22a4b1d8526 0x182430282c3084a) (w 0x18c2591c2db01f2 0x2a1a592c57f0646 0x78c3044b278a82 0x15dc2c685450b56)) (q (w 0x2cce01f81229663 0x38c3ea4b3785c6 0x1f5616c82e30e9e 0x27e259cc9fd11cd) (w 0x27f45574b3f8646 0x29fc2228108955f 0x22b428185930712 0xe2c22744458fba)))) (q (q (q (w 0x29125a1c1091683 0x139c5a14b499542 0x2cac3894b43881a 0x104c2e84b2b8a7e) (w 0x1f7404b8ab2969b 0x8ac3174b518fca 0xc7c0c487d896a7 0x2cfe59f89f90ede)) (q (w 0xda248ac0f51229 0xa541824b55877a 0x139c5a0894696af 0x1f943ee8ad9081a) (w 0x103423e81089683 0x2cba5acca4b054a 0x163433787e907b6 0x13fc28085650dc2))) (q (q (w 0x1b1447e88c10a32 0x2c6c3f383710876 0x1cac1fe83a90742 0xe542d98109012e) (w 0x292c22d87e10a5e 0x294a337cb590fbe 0x19fa529c109091e 0xeb430d8b2f07c2)) (q (w 0x1b4453884ef14f2 0x1b1449488fd0dfa 0xf6c52983fd0876 0x116c3f087db0fc6) (w 0x19bc22287e706e2 0x2d643ef8a4b054a 0x16a42bd86da8cff 0x16345258109071e))))))) (q (q (q (q (q (q (w 0x1e3c2ba8a3894a7 0x10843f287dd0db6 0x19fc3f4858d14a6 0x2a72337c66f0fc2) (w 0x5f42ba87d9063a 0x2d22bac6db0f1e 0x19bc3f7467f94f2 0xa9423e8b508cdf)) (q (w 0x2cba36dca4b0cde 0x2c7c05a86af06a6 0x1b3c06e896b125a 0x2b1206ec4ef1292) (w 0x37425b86c30afe 0x180c22287e706e2 0x123c1ca898b0e9e 0x1f6c36d87df16a2))) (q (q (w 0x116c3f085b30f5a 0x292c33782a50bba 0xdac1b8870a81bb 0x10ec1ff8b4e888b) (w 0x25ac4968b21165e 0x252450c86cf0ae2 0xf6c3d687db09de 0x6440be80868cdf)) (q (w 0x1b8428e864f0036 0x29ac37b85011132 0x12c35485710d6a 0x1f6c3f18a7107a2) (w 0x19bc22e846107b6 0x1a7c280401b86e2 0x276c37b85190d6a 0x1882043c6b312d6)))) (q (q (q (w 0x1c7c30285d315ce 0x1ad43ec86f905c2 0x21c354801b0ae2 0x118422e84650e9e) (w 0x2cac3f383710cde 0x1f6c3f1859907b6 0x1f7c29787ef0b66 0x2d2c2b4401b9686)) (q (w 0x163439580970742 0x19fa043c5450a86 0x25ac49688fb083e 0xdc42cd86f70e02) (w 0xf6c00d87e70c36 0x1f7c04387e91656 0x1f6c3f1852f1686 0x183c3eb85b30f5a))) (q (q (w 0x158c466401b8fde 0x2b5c46e87230ba2 0x2cd434e8109089e 0x1f7456c840d09ce) (w 0xffc584839e810f 0x10ec025801906a6 0x24b444983d1016a 0x13bc4a486cf12d6)) (q (w 0x1b4051404b87b6 0x2b844d787d88213 0x111402584650e9e 0x1f7c3ed87ad0b66) (w 0x1fbc30787d7010e 0x292c06e87e10036 0x80452a4353854a 0x25ac4fc83cd0af6))))) (q (q (q (q (w 0x13bc4a486cf0faa 0x15ec55a43ff8b1a 0x107e2c685a90b5e 0x16ac2e182230605) (w 0x27e42bd82010ace 0xffc232874f05c6 0x1804304841f07aa 0x11141a987e90b1a)) (q (w 0x183c3eb80870fbe 0x1f8406e801b0fde 0x1f9a043c2a51496 0x1aa41ce83e10e26) (w 0x1f8c47e86fd1126 0xd4e1ed85990fb6 0xd4c36284eb1641 0x12ec25c861b0b66))) (q (q (w 0x12dc56c87df088a 0x37400d87ef010e 0x6e52582a50fc2 0x1dbc00d85750fd1) (w 0x1f843f78087097a 0x15bc59f862c8037 0x6243b740879432 0x1f6459f862f09a2)) (q (w 0x21c232874f05c2 0x1f841ed8b410fbe 0x180429786051442 0x6c52580dd0bba) (w 0x16143164087854a 0x18042a18b5086a7 0x6c52580dd0bba 0x21e04387e9054a)))) (q (q (q (w 0x1b0c317822b13f1 0x17745108087096e 0xa9452580dd0036 0x21e18883388037) (w 0x13ea06ec2951511 0x13da1f0c88d070e 0x122439643ff898e 0x138c1528a4b0d82)) (q (w 0x131427a401b8036 0x107e0f3854a854b 0x832222c57906d1 0x178c32344bd8442) (w 0x10941b444eb86be 0x18862f183688aeb 0x16b2327c57f0c59 0x2b4a337c57b04ee))) (q (q (w 0xb6c5a4467f88ca 0x2bb41b4469f8c12 0x132c25846b5928e 0x1be64bc83688db7) (w 0x15dc38e8a130921 0x14d40db851a8e17 0x1c4e16a833a8a6b 0x176a38fc3b713bd)) (q (w 0xc5419d833d04e6 0x1cb609e8a4e8e57 0x17223b7c5df0b91 0x284c1b447ad8816) (w 0x12423eac5770e3a 0x28d2248c35d06c6 0xa6418547d78a7a 0x1f862098ae28fbb)))))) (q (q (q (q (q (w 0x1f8e2a082e30c11 0x1682153c2a70be5 0x130c1d847e58a62 0x1be23f3c9eb08f2) (w 0x225c30046f989ae 0x122426b47e98c56 0x16a23f7c4fb09f2 0x16a2466c3690786)) (q (w 0x25e62c1862b0bf2 0x180c4c5c42b0bd1 0x284e1ce8a70935f 0x57a51ac5030b95) (w 0xf6c2d04a39822e 0x17642eb86a69497 0x294e28188c48d4f 0xc1a52ac94b0be5))) (q (q (w 0x11ec22b4a6b840a 0x2ad6103830a953b 0x672562c96b07a1 0x140c2b64ad380ba) (w 0x2b6630787f095af 0x2b8e095812d0c81 0x2b9e26c84d506d1 0x1eca4b6c3e912d9)) (q (w 0x2bb63ff8011001a 0xc1a269c4d30c61 0x1c5764b098272 0x10ac21085c895db) (w 0x2c8618d8630963f 0xc1a595c08b0495 0x140c58f4b35840e 0x277621489dc967f)))) (q (q (q (w 0x2d0625880cf0959 0x2bb25a1c1c10a4d 0xb7419f4aed8ffe 0x1f3a5a7c2791697) (w 0xa641824b5184e6 0x2d6e18e8aec96b3 0x22ee2fb88bb0a39 0x229445a4b5d8a62)) (q (w 0x2864368861516bf 0x2b42368c53109de 0xda250ccb190a06 0x164c59f8a7f072a) (w 0x23745a64ad18a06 0x91258cc7f70f66 0x3341814b618382 0xb745764b63860e))) (q (q (w 0xa44307850c96cb 0xa8e15186810e12 0xf641e683af0b35 0x226437b86eb0d6e) (w 0x204414a8868875f 0x1daa1ecc60f0c1a 0x251c2574709830e 0x2da62f4864696cf)) (q (w 0x2dae0d582651301 0xfd233dc67b0471 0x10a42574b6d876a 0xaf41854b6f86d2) (w 0x2dce064819e96e3 0x12d4258842316a9 0x2dd614d85d096ab 0x114c5bbc3890701))))) (q (q (q (q (w 0x2dee2078b7988b2 0x2dd25bec40d0ba1 0x289c5b74b7f881a 0x2e060e482c296df) (w 0x2e0e0ce819b0499 0x149429681e1039d 0x15b425e85648a4b 0x2e1612d8730897b)) (q (w 0x18ea5c3c98510e9 0x19c411a46518ca2 0xe541c584569713 0x1a5448f82b09717) (w 0x2e3e2c684bc971b 0x2dda5c8c6270bd1 0x2dde22c84530056 0xe8425883c30ad5))) (q (q (w 0x2e56115858a9727 0x2e5e014802b0a59 0x1164229837516dd 0x108c2584b9992ca) (w 0x266a5cdca65082a 0x10524cdc1f303ea 0x6e44324b9d8846 0x13245668b66973f)) (q (w 0x18c25d0c9cd06be 0x26242224ba38b12 0x148e29181d2888b 0x15aa5d2c5430b51) (w 0x18ac316849f05f6 0x18a631489be974f 0x26fe2b686330961 0x2ea62a984a50c69)))) (q (q (q (w 0x18a431782fd137d 0x18d424c862e8c53 0x2ea4314855505f6 0x1724068829b174e) (w 0x15b22aac5dd0b96 0x26da314c5670772 0x275c41649b784b2 0x26fe4db8825104e)) (q (w 0x219c3c181710f49 0x1ec0428728974f 0x5545d389bf1757 0x2b40488033021a) (w 0x25c271849306fa 0x1594221856f078e 0x14bc22d83fd0c6a 0x17241a78b1f06d2))) (q (q (w 0x79c0f68511156e 0x12c204bc3950a96 0x26fe03a8bab1446 0x2b25d6c37107a1) (w 0x7b40f384b1078a 0x2c7c1ca83690a96 0xf1628885c9069e 0x11e4081837d0065)) (q (w 0xf7c2d0437d891a 0x292c1be873b175f 0x97411b88b10dee 0x172c06883c50122) (w 0x6c4df8ab70a5e 0xda42a581ed03ce 0x17241a78b1f072a 0x1c8c42d437d8a22)))))))) (q (q (q (q (q (q (q (w 0x19d448282b701d6 0x1e9443d81b90476 0x6c4df837d1006 0x2c7c1b485cb0516) (w 0x7b428885c9069e 0x18cc1ca854b03ce 0xbec19c83a1012e 0x81c105830114e6)) (q (w 0x2c7c1b485ff03e2 0xa6c0f38511069e 0x172406883950a96 0x2e7c3fd40978b96) (w 0xf161ef873a86fb 0xda431486331725 0x17241a78b1f072a 0x5ec39949bf8a22))) (q (q (w 0x1e72525c8270f2a 0x236c3cd87a313ae 0xf1c0568ba71496 0x4e42b584f90ade) (w 0xff41d0840d0942 0x18cc0f6852f08b6 0xa6c4df82fd0672 0x152c0f385cb01a2)) (q (w 0xda404b86290bfe 0x17241a78b1f072a 0x130c25840978a22 0xada4dfc4e30742) (w 0x6e41b880e3126e 0x1ffc437875f10ae 0x24dc4ee84f8926f 0x123431a85950d82)))) (q (q (q (w 0xd3c145848909c6 0x172420685cb08b6 0x1604100856a93af 0xe8424982e30f7e) (w 0x1e825cfc35d06ca 0x2e9e431882b02fa 0x2e7c249836905c2 0x2ec61a780d10536)) (q (w 0xf4c03a81030065 0xdc421d86c511fa 0x2143cd403388b6 0xac434488fd079e) (w 0x216c42981b907b6 0xb1c01987f90fbe 0x38c491867e8067 0x216443288010ec2))) (q (q (w 0x16540e880330207 0x12941d38635033e 0xff41a7828b073a 0x6a019c0d1058e) (w 0x12ec35441d19392 0x201c1ed804b14f2 0x1fd43fe88030ff6 0x23f436781d10f62)) (q (w 0x1b24362892d0d1a 0x19fe22d83710876 0x1d6c42981770f35 0x1b4c2ca81030cfe) (w 0xe2424783970066 0x275c5cf8bb1070a 0xa2c2aa85b3081a 0xb1c58f83fd069e))))) (q (q (q (q (w 0x34404b86030536 0x1efa019c5cb0b92 0x21b204bca3105be 0x19fe40881038c1e) (w 0x144c2c085410f7d 0x129458d8a1914fe 0x155455385930886 0x172c2e480d1069e)) (q (w 0x15941df83f28887 0x172431984f1094a 0xc0414d44f1871e 0xefc5aa87b18ad6) (w 0x2ec41f989850742 0x1ff61c780d1069e 0x1bfc1df87b10961 0x13cc360893713d6))) (q (q (w 0xa2c20687fd091a 0x172c2e480d1069e 0x16541c78b1f08b6 0x110c01984f10c6a) (w 0x26240f186028067 0x144c3df83690a92 0xa6c2b2856d0402 0x2a642c686cb094a)) (q (w 0x3441a78b1f0066 0x159a019c5cb0b92 0x292a221c58d0af6 0x1722278c0ad11b6) (w 0x8042b685671752 0x144451087bf0536 0xd3c06880330c02 0x1722360c5cb0b92)))) (q (q (q (w 0x12ac18347b1881a 0x80411682290ad6 0xf6c12e89ac8ffb 0x1e943d1879d14e2) (w 0x9c05384f10f36 0x24de1ed83ce9247 0x88c37489230239 0x13d40cf82e5062e)) (q (w 0x127c1d38097060e 0x804297839d0956 0xa6c1a785110f7e 0x6243b5409781a2) (w 0x26b627887951247 0xcf44d684f10f39 0xc1c250813909ea 0x25c2b5822b044e))) (q (q (w 0xe641c887b10ffa 0x16542c9864706be 0x80422186c10c66 0x180414d85110f7e) (w 0xd3c01986051442 0xce2e585c901a2 0x159c04bcb95060d 0x191435947fd8c52)) (q (w 0x26b61b88a710c8b 0x224a4e4c0850f29 0x159c1ce856f142e 0x20c24ebc3db0ada) (w 0x1af250bc74304da 0x2d56439800d000e 0x2e7e1338261000d 0x205400680070f6d)))))) (q (q (q (q (q (w 0x6740cd82449753 0x2ec60d8800d000e 0x924122805715a9 0x2ea60088ba895ab) (w 0x2ec25b1cb6315a9 0x2d8c1834bb18022 0x1e845d881f916c7 0xdc43d14bb38f32)) (q (w 0x1c00686a2976b 0x2ede3d080110f42 0x2ee6316842f0bcd 0x1c00680110f75) (w 0x16445b54bbb9056 0x172c3e685ea96d7 0x2efe2c88244977b 0x2f06185821d0609))) (q (q (w 0xdfa5e1c0d10969 0x140c2964bc591d2 0x20b41b88824978f 0x2f2e28185269793) (w 0x2f360f181dd0489 0xc642bf8bb915f5 0x2ee61b5852c95f7 0x4724e5c9cb0bcd)) (q (w 0x2d4c3154bcf807a 0x2f460fe824c96a7 0x159a5b5c58516d5 0x16540fe8bd38afe) (w 0x17964e585e497ab 0x7524e5c5770b55 0xf040af4bd783ba 0x149a5ecc4d909f2)))) (q (q (q (w 0x164c2954bdb83d6 0x2f7e2ee862c97bb 0x28c05583c100e5 0x2f8e01f80aa97c3) (w 0x1bc25f2c1dd0495 0x81c2b646f18b2a 0x2fa6232894897cf 0x2caa5f5c2df067d)) (q (w 0x6745db8b2b837e 0x2fb63cc81f9040a 0x91404580890335 0x2fb63cc8bed0492) (w 0x2fbe04580890d45 0xda25c6cb8d0665 0xfca5f8c3e707da 0x168e1df83910b46))) (q (q (w 0x2fce013802d0495 0x8845db4bf58c66 0xafc5fa8b7297ef 0x9945db4bf58586) (w 0x251c3184bf984d6 0x183c100879297f7 0x16540d58bb297fb 0x110a5d9c22b044e)) (q (w 0xe5455b4bff83fa 0x2ae255bc6030c0a 0x2adc2f4842b06be 0xe9c09b84b09573) (w 0xfe41ae83fa9803 0x1e843cc89ee87f3 0x964298859c87f7 0x9dc13e8bb69807))))) (q (q (q (q (w 0x301e2e18504980b 0x24ee21d893b0799 0xce2584c31b1611 0x139454e4c09862a) (w 0x14e42c785aa953b 0x30362c68b129817 0x161431884d10e11 0xfbc39483eb0f3a)) (q (w 0xfac1118c0c87d7 0x163455d43eb8b0a 0xfac1fa8b6d077a 0x303e30887a6981b) (w 0x135c4fe862b0bc2 0x2fec18c8793181a 0x1e643d0858507d6 0x4fe02f813e981b))) (q (q (w 0x30341f881890f39 0xc8c18f876b0f2a 0x1e843cc83eb17f6 0x163c2a643eb8b0a) (w 0x239a2a6c5ad0b62 0x1e645988c0d912e 0x3022608c5450f42 0x63c3a54c1385be)) (q (w 0x305e18d8922982b 0x306660885770c62 0x30643ca827b1811 0x306660889b10bfa) (w 0xf944bc86330fdd 0x1e6460c879d13d6 0x2edc5988c110f42 0x1e4c2ee8c0e8fdf)))) (q (q (q (w 0x18ba4bcca210fde 0x25e45db4b31928e 0x251c2fc89b092f3 0x25e43d087990a86) (w 0x1e843cc8c0c9823 0x303a606cc1112f2 0x239c3c985a70d86 0x1e5416f86028b4f)) (q (w 0x1d2c3ce85e3031e 0x160c54589eb06d2 0x1e843cc85a70b56 0x2edc2c688e7071e) (w 0x303460889790fde 0x1fbe49c86c88b4f 0x12ba4bcc3ef06d1 0xe244564c0d8272))) (q (q (w 0x2c25e4c11872a 0x2edc0e281c10536 0x164c3cc85d114e6 0x15042934c198a06) (w 0xa6c0058b8e9837 0x14f429381c50382 0x28641108a73176e 0x164c3cc8b1b0ada)) (q (w 0x139c5cc4c1d8a06 0x7044748b9986fe 0x164c3d08bb7041a 0x2e6260fc0610a06) (w 0x6ac0fe8a450716 0xa5c06680c9183e 0x164c3d0800501a2 0x25d414d4c1f8a06))))))) (q (q (q (q (q (w 0xda420585c90bc2 0x307c35183790742 0x18428187a10f32 0x308660a8794983f) (w 0x10cc19c879d0242 0x102c50e85c909c6 0x1e641d0836915a2 0x7ac0f385030f42)) (q (w 0x940178bb7155a 0xc04100837b06f2 0x1e6460f82fb11ba 0x287603085030b26) (w 0x10461bd84110d45 0x2afc1bc84130d45 0x18450e85d10f9a 0x287628187a10f32))) (q (q (w 0x104c60fc3a70d45 0x309648182389847 0x2c02f83070535 0x1e5412c89d680bf) (w 0x12bc27183390f3a 0x1e3c02f86a3019a 0x7740ed81c50382 0x189431187a5176e)) (q (w 0x174436a85770afe 0xde44748c230b92 0x159c1b587a106be 0x17e2818593143a) (w 0x1406680c91731 0x6ac221854e93af 0x1a8c1bd871b155a 0x102c2e485e113ae)))) (q (q (q (w 0xda43e68567074e 0x164c50e862900be 0x17e28187990f42 0xd8c3e684071839) (w 0x2b6c36a44078a06 0x1e641bd8411080e 0x17c58d85030f42 0x275e125820c880f)) (q (w 0x102c2e485e10e35 0x119c3324a1d86c6 0x2cbc21d86ab08be 0x166c37b896b125a) (w 0xff4053872907be 0x1e942a786d503ce 0x1b2c1e383bf0afa 0x9450e83690752))) (q (q (w 0x2ab41bf852f172e 0x1e5c3d087990f36 0x15bc3d4836b0f3e 0x17c2b68b1b0442) (w 0x101a22fc5030b26 0x15b422f872300ba 0x101e281859300be 0x8d45d5824f014d)) (q (w 0x16bc3d2445f8476 0x1ca45d583d107be 0x183c3d54467814e 0x119c0ed8bb6943b) (w 0x1e3c22f86790d6e 0xdac4d4820900a6 0x15b40f88b1b0442 0xe341c5838700be))))) (q (q (q (q (w 0x164c20388e90366 0x188c2594adb8a06 0x17242e886d5019a 0xde456d86a30826) (w 0x17c58d840706be 0x2eda02fc5030f42 0x2c6c2b682211542 0x164c1c483791846)) (q (w 0x2fda203c05f0a06 0x2ab43148b1b0a82 0x10442038369157e 0x140c2c987a10f32) (w 0x3062203c05f0bbe 0x2edc2a085270062 0x140c2c98b1b0442 0xda431483a100be))) (q (q (w 0x177c2c987a10f32 0x1e4a311c50300be 0x188c1bc88dd0c1e 0x140c3cc84070ba2) (w 0x129425e44078f56 0x17242c98bd1154e 0xa5401946238a06 0x2ab42a08bb70c46)) (q (w 0x1a8c1bc8b970062 0x17242e5841101a2 0x140c2c98799080e 0x238c4b4437980be) (w 0x15545518bb70afe 0x101e28185930bba 0xde41018593148d 0x2edc281805f080e)))) (q (q (q (w 0x140c2c9805f1546 0x2d245d98bb68823 0xda41c4853f1542 0xa6c53985670c52) (w 0x164c3d087990bbe 0xde400580030a06 0x1b04208805f080e 0x17c28185930822)) (q (w 0x119c481845e8823 0x263c3c781db03be 0x8841048053176e 0x15b2029c1b303e2) (w 0xde400185931846 0x10442e8805f080e 0xdac029445f8a06 0x149c0308b1b1352))) (q (q (w 0x117c1018bb70a82 0x140c02f840706f2 0x262455040538b26 0x76c029857906d2) (w 0x2c6c5db85410a4e 0x1f3422f80610406 0x17c20383790822 0x140c2c987a10f32)) (w 0x7841018bb680a7 0x22b428185930a5a 0x5f80a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(13,1425454),(25,1121530463943147702),(33,7822338328240803946633),(35,62871522110316104501043340),(37,2312474498585014647201034555375650),(41,133606166552606),(47,1094501714520793118),(52,7121222421509420777611),(67,869297544769175725),(75,76171182140342293014855834),(90,56831271426889701759769389907082493986),(94,126033542186047456325828627),(101,1035943925054292115),(105,63475173277808086433841299),(110,73450729886136926427529384),(129,138553498271803),(132,6494033123002691993736),(159,914332989407846546),(163,14832328853),(201,196819561537571),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(210,14905419600110310195234),(211,873791246241448070),(212,873793445264703622),(216,13087637672),(231,819750800968704134),(232,11437765008663691845682),(233,1035923583082487942),(234,1035927981128999046),(251,1342104577746755594),(253,8781442908839042203787),(262,837765199746654346),(268,124523344187269095199424524),(302,864786795631353905),(303,123709958037712),(322,1080969475564880016),(323,31435871654542306642804758),(328,11289920815357093109778),(333,102266796662930),(334,133053122240658),(335,133053390676114),(337,14905496195391520399378),(338,1139534415682797776),(339,13872496536163193389109),(371,1116998273120780461),(372,1116998823077920920),(383,1139534965304303803),(425,1139544862318100653),(426,14794739153262386675778),(439,103366643654795),(446,8486511180284925698087),(447,117661167575174),(448,126457260597382),(449,126458200121478),(461,65289669010057027776749704),(463,181424519471114),(471,1616854395612930118),(472,8929224051753341321418),(477,7674768884196946591880),(482,1008885488952279121),(492,1008906933858443360),(496,8966131051799288406217),(501,1139543210903052318),(508,131956429430928),(509,123709890822174),(511,123709958062237),(512,1522279351986061395),(513,1522279351851835410),(516,999917329071677587),(522,1089988771796639890),(527,1080992019110232241),(545,132506319167658),(546,596759038766603993901881114800),(550,1121530463808970968),(566,8892402629995448893585),(584,1117015867454570701),(590,133056008208589),(606,8781668103664690380938),(607,307039356319737415769300418588),(613,1026942224498704541),(617,1139540463198052540),(619,9335079445721964413122),(622,9335079443521531822237),(629,76473745650164372365574357),(632,67707520608741791831752735),(640,23757471843),(642,16242229475),(643,136355885244595),(644,13282160193960348811304),(646,13724936101522781667380),(657,8597079050343285055622),(658,71939609680754869359984774),(666,13208413748962376736809),(667,100616656593031),(677,1080992019110232232),(678,74962293209714411527602344),(679,1117024664621220008),(680,15906660574),(682,1139547611231699126),(698,9039931532844889342146),(709,1135039063399170220),(721,130307766091985),(723,1139547611097038878),(731,8523395679932774531207),(746,8929066404872709161106),(749,7121285487298574753916),(754,1117027414004564156),(755,136355885498580),(756,138554908754132),(757,138555110105300),(773,1121520015226888345),(780,8191327264457543041159),(782,9335147008512400974026),(784,76473745672681269380055234),(788,130857051988138),(795,14351864145614343323654),(796,1860017436120989718),(797,14315123789751604543522),(798,2312442300355490579888528234397714),(799,14942159955973048975366),(800,15089733908562725388294),(801,15089887040847405711394),(802,1508763056686546982),(803,75264635363109006095352008),(804,3514655),(805,3547451),(806,9298167940976341516444),(807,139104597016749),(808,11031603344631304355874),(809,3318039),(810,3350811),(811,3383583),(814,1121515066820493479),(815,3547423),(816,3252579),(817,117659288272982),(818,14647165200672710262850),(819,1139547611231617208),(820,3285347),(822,3350827),(823,1085498366040055953),(824,2629935),(827,3481903),(829,34155991687194967395319822),(830,72846193360510996046315714),(831,138553499009120),(833,9298240007917235052746),(835,2548015),(838,3547447),(839,3416379),(840,13872496542762075086873),(841,80273610948675),(844,1445681871819423758),(845,3547457),(846,999917878962176135),(847,616566079210716153310124294297),(848,3318099),(849,80273610948638),(850,133604756594787),(851,20771641895413477735266988153133924386),(852,826974172487537723501651214402),(854,1035908187906162790),(856,9187564047075276284112),(858,76473745632148872733720770),(859,3514703),(862,1089951383434608754),(865,1139547611231781084),(867,3514711),(869,132507124908237),(870,1080944184179867760),(872,309521583996816496009782427728),(873,76171182144857988411244731),(874,76171477315282266889027794),(875,869297544366366874),(877,68916962982239678911193242),(878,702641815480746012),(879,1116972981198831736),(882,73752592536779443454320793),(883,1139544312227045589),(884,116560246309013),(888,102816082608270),(890,136355885326525),(892,626472622208469602207538938050),(894,3481969),(895,1026940026280878283),(898,3416435),(900,85768416772113),(901,9335169526510806311126),(902,9334921798841869369497),(904,13909353994966253887562),(905,136902151209143),(909,623993719630895875695809233031),(910,139104395927753),(911,8412710712439840768194),(912,1544791853705740358),(913,133605092835482),(917,9334921798839721664636),(918,133603213631627),(934,684627416971264024),(950,299616552525258930575983132742),(951,1121529913046376658),(966,27112915043),(982,134156727894229),(983,1949911),(984,134156727894231),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(990,8523233530002002821255),(991,8412589094357100200082),(993,8892402621749313249456),(995,8265010632117260648494),(996,11326598117525976858630),(997,5132063720829920483788770644697288),(998,133605831123122),(999,106114684657821),(1001,138550009200764),(1002,9335137994166119268546),(1003,8892402629997193863337),(1006,1094477525197996179),(1008,1094496770006950035),(1009,1121523315305160857),(1010,13577348635934461657136),(1011,5050919223205353812401377519419586),(1012,626472924513747514806054297794),(1014,1094477526137757862),(1015,2810159),(1022,76171182144857987270131866),(1055,9298276039462093471922),(1094,1094496769738989766),(1095,8264925050529462878257),(1096,1639378441399271468),(1097,1504264404458881094),(1098,196819561537603),(1099,1026942225639678146),(1100,3383655),(1101,8154433764214355206280),(1102,2941231),(1103,9150621011627119288416),(1104,3088695),(1105,783720353071489158),(1106,3449209),(1107,3088705),(1108,3088753),(1109,1697919188905623600),(1110,133606233923782),(1111,8412692696941886718105),(1112,3383599),(1113,36574286124867380446887992),(1114,13872496542763753201752),(1115,3088719),(1116,1896081971361808440),(1117,36573843430029008950460454),(1118,106115490046105),(1119,1080943081916342302),(1120,3481959),(1121,1914086473058533414),(1122,614090803816416130059610947782),(1123,1103514963975757970),(1124,3023183),(1125,11142297321521979711530),(1126,4888650044064862661540323073261762),(1127,1661854653933207566),(1128,2482463),(1129,94012136865822),(1130,828762948696744083),(1131,15973843139),(1132,564567761230140812156959137927),(1133,123154966519839),(1134,8965991420966902775942),(1135,11437526296992653131814),(1136,3023207),(1137,139104596893867),(1138,995401079087431744),(1139,139104396050640),(1140,1071983720075436198),(1141,1026944424864137370),(1142,1121523864993988761),(1143,1139547611231568050),(1144,1139543212849643722),(1145,851266649557827642),(1146,1139513522008596634),(1147,963850593868234838),(1148,6752269523437428572296),(1149,3514721),(1150,3481935),(1151,132504104665257),(1152,1085491220154351817),(1154,3449143),(1155,130855441088611),(1156,9335065917326600863884),(1157,8264992611671437213754),(1158,86322065752122),(1159,1134987379708313724),(1160,1008886590141939808),(1161,1135013221453201564),(1162,1040432681274515591),(1163,139102986444973),(1164,869295345343209638),(1165,107214867234971),(1166,14899970243),(1167,3383607),(1168,36574286156372784414244886),(1169,85768417058846),(1170,16980418780),(1171,9335065930524431892674),(1172,3449175),(1173,2810143),(1174,3383639),(1175,3088727),(1176,2547999),(1177,1035929630799093894),(1178,1292563332980850710),(1179,1504264404458881038),(1180,3547439),(1181,3247018815225808371782),(1182,1508754259519782934),(1183,529896368500471543287483908110),(1184,106115489980589),(1185,139101174358189),(1186,9150548936445525671993),(1187,1139536064882999490),(1188,29319845722928921377816598),(1189,9150593972441799458873),(1190,7121294495598213537916),(1191,2941271),(1192,16980418748),(1193,8818570611658029957323),(1194,132504104698029),(1195,15973753047),(1196,103366643761291),(1197,869297544769192109),(1198,16309330098),(1199,1139516821147631770),(1200,999917878961684627),(1201,1071959527463968934),(1202,122060220686486),(1203,1139547611231699122),(1204,133606502359210),(1205,3383631),(1206,9335137999662871871633),(1207,1139547611231748312),(1208,1585388571379564624),(1209,8781690611216728539278),(1210,138550747488286),(1211,13208413754460270542886),(1212,72846193301957052991029393),(1213,923324245609709708),(1214,16309330130),(1215,8781492448984833310859),(1216,614091106047893552814687125672),(1217,1035930179346415643),(1218,16711983288),(1219,842274297670213779),(1220,1085498366644265136),(1221,138554908754137),(1222,130855441244333),(1223,1135039063399211180),(1224,1661894789933236280),(1225,1116994424628682904),(1226,34156139369233948128624654),(1227,8191327264458348740758),(1228,1400645325454360590),(1229,16616688732437931827063051094646210566),(1230,1693481561117065272),(1231,13872496542762679066649),(1232,1135043453391888414),(1233,119307481817234),(1234,13208332681418425950255),(1235,130857051578507),(1236,130857051480203),(1237,1139543212849643690),(1238,34155991790804699544371238),(1239,9298280542513307263160),(1240,139104597450972),(1241,864757652734271518),(1242,76472970805837486410498242),(1243,34156139369243293977493518),(1244,999917328333758611),(1245,136355885498585),(1246,139102985822317),(1247,15101173914),(1248,999920077649698963),(1249,119311374540934),(1250,7121204400513036157064),(1251,62870599741574576577020040),(1252,105557411618831),(1253,1139543212849692848),(1254,14899765402),(1255,108208195993492474487914566),(1256,8006823787225169404044),(1257,1139544860908855483),(1258,1080943079768596527),(1259,589315680244481718209662271626),(1260,13097485548602093813766),(1261,3449191),(1262,8412728729038313029826),(1263,8412710712439907877058),(1264,1139516821147566234),(1265,9039931536143424225474),(1266,8412728726839155589314),(1267,564568668182809486354416156822),(1268,1400645875545751590),(1269,9187505493132019597506),(1270,76171514204266814009647305),(1271,1026944424931295426),(1272,1121515066820534441),(1273,122059885076619),(1274,1013431975707648145),(1275,16616688732438838669006218255830958086),(1276,95669055717422),(1277,8302034751048260427926),(1278,8892357587952331268290),(1279,1094477526070509718),(1280,123709958062285),(1281,9150598492536249622680),(1282,136905573728361),(1283,1013431976446304413),(1284,1094477526070542490),(1285,106115490046121),(1286,869297544030929050),(1287,12953518253),(1288,123709958095049),(1289,12323339334091656667223),(1290,1121530462131003561),(1291,8929021365024385925136),(1292,76171292834336228805017802),(1293,139103120760986),(1294,16911917086),(1295,139104597319868),(1296,136905573990569),(1297,8154384215269987958920),(1298,103366643785882),(1299,122059885224090),(1300,851278746333962378),(1301,1094498968359362743),(1302,1013431976714674321),(1303,134156727935186),(1304,106115422855322),(1305,1022428728394137754),(1306,134156727935154),(1307,8412728726838417309849),(1308,66498926812511039862808716),(1309,702645114417438744),(1310,139104194674893),(1311,1099011914909311159),(1312,1657386792527863856),(1313,1121502422705299632),(1314,71939646596776408078729384),(1315,130857051701387),(1316,75264524651118265860980930),(1317,123158188392512),(1318,8781695141208057766023),(1319,1094477526070411403),(1320,1657386792527921249),(1321,614091710584599344173123436742),(1322,7626800096939443895885715120914528),(1323,76473561164708137047490754),(1324,106115221495953),(1325,1139540462862344379),(1326,9187505488733838868674),(1327,1035925232752582790),(1328,139101174431901),(1329,837765199746654363),(1330,999914579554689163),(1331,106115422945437),(1332,13208413754460270772294),(1333,846779546028163211),(1334,106114684625033),(1335,71939425118740739381379227),(1336,12322934004627232448586),(1338,69521425955105635693035714),(1339,15906619595),(1340,12987070831177098764368),(1341,139104395952316),(1342,128106058088617),(1343,71939646596776410427867330),(1344,4169450606599229489222),(1345,1085473625686343849),(1346,109413756493959),(1347,1121523865061089449),(1348,8486331036855090659496),(1349,9187505488733100589209),(1350,1076485120411271378),(1351,101167352135815),(1352,70424098443158198967468102),(1353,1540287703315832914),(1354,136902151110809),(1355,1067476821644869837),(1356,1974494),(1357,13208891140419489685574),(1358,1013428126947156118),(1359,950360688727310483),(1360,9187550532427432263849),(1362,139104597410005),(1363,1892574),(1364,11437373169657520209951),(1365,119989577382464785461379138),(1366,71939646596776410226426050),(1367,596759038582136557562832199874),(1368,123709958013133),(1369,76473745663678469782438082),(1370,102816284008602),(1371,75264635363109006095089831),(1372,623997044361407791260415492263),(1373,1139541562374045869),(1374,1974497),(1376,1892577),(1377,235850613473350),(1378,227054520418318),(1379,4169450606598088638534),(1380,66498631687124958158471313),(1381,130857051963501),(1382,1139531666299707580),(1383,1892567),(1384,73450766964290802591301826),(1385,873792346357121158),(1386,71938244396500788295458962),(1387,1094505566838538410),(1388,102266796220470),(1390,15101296856),(1391,76472970796831386533118140),(1392,1121523865061171353),(1393,123615100291544634567647238),(1394,8855306451275415355536),(1395,8412728729037172129949),(1396,132504104689837),(1397,122060555247643),(1398,100067102228534),(1399,122060555313227),(1400,1085498367650693293),(1401,869297544701911193),(1402,12953550897),(1403,8191322758105713991815),(1404,1139540462862344349),(1405,1139547061408456877),(1406,16242303203),(1407,8929070911221921112234),(1408,1089974476467519658),(1409,9335142494467413090491),(1410,8597155617034575487126),(1411,9334921799391759401113),(1412,139100771664029),(1413,9335169527061367455961),(1414,139101174366365),(1415,8892402627248079315142),(1416,1085498367919333575),(1417,1085498367919333552),(1418,2908499),(1419,76171477315283916290687186),(1420,73450582312183234219262006),(1421,133606502359242),(1422,842273746773524627),(1423,133605831155925),(1424,1139540462862295197),(1425,75264155639668451246006425),(1426,139102986281117),(1427,1121523315305275561),(1428,1067477921022230682),(1429,8781442908838773792903),(1430,132504104665233),(1431,1504383700329660486),(1432,9335151504963860447420),(1433,7969822195092963901585),(1434,103366643802266),(1435,9187451419145870164113),(1436,76473450466229296280797378),(1437,851282595832750218),(1438,1094492920508293259),(1439,133606166700245),(1440,122060556288147),(1441,8781695141208057569449),(1442,122060555894923),(1443,122060556165259),(1445,106114684625049),(1446,133605830836371),(1447,106114214731921),(1448,106114483200145),(1449,139104597278893),(1450,1089965679099134066),(1451,1094478076094898330),(1452,1094478076094660755),(1453,7121294492848293650486),(1454,36574175471422335722389542),(1455,15532703509397612847192),(1456,8781690607368437842089),(1457,71938244450550581296488618),(1458,7121276478450052571190),(1459,76472970805837486276231322),(1460,5111783787408652626005325860470984),(1461,76473708761179824573505709),(1462,1008921229120831632),(1463,68916963049799171282845850),(1464,6899906535768877908119),(1465,873796744135131270),(1466,8966135548799832473746),(1467,8486502191235264069775),(1468,8486502191235264069766),(1469,8486502191231237513350),(1470,133605831139506),(1471,8966135551548611543186),(1472,1040432681274695830),(1473,71938244391981243870298246),(1474,6862837375892594237487),(1475,15369437304),(1476,1445681871819456550),(1477,1049460773398061206),(1478,19647258430258388293517350),(1479,8892348568106947690634),(1480,1103514964445528253),(1481,1017935575335125146),(1482,1135039063399170237),(1483,1071983720074961031),(1485,599230082293228958457462407307),(1486,1089992620221554834),(1487,1026926829792256135),(1488,9335079444072160002202),(1489,1139531665762648237),(1490,9187564047075276095689),(1491,15369765056),(1492,1026922981165957178),(1493,9664061455),(1494,1504258906229702670),(1495,1657386792259026961),(1496,8781677096569555746984),(1497,1067455927769473054),(1498,126449676247070),(1499,11544100894),(1500,1071983720075149383),(1501,105564660367424),(1502,1135043461848514738),(1503,1085464278964977830),(1504,102816283992218),(1505,999910179964403859),(1506,71939609680763666593792134),(1507,1094505566838505638),(1508,1035945574924869696),(1509,1094505566905884838),(1510,1071958427885191337),(1511,7969898747490334834823),(1512,1071952930192801934),(1513,1139541562776461482),(1514,139103388950701),(1515,1035929631335964806),(1516,8302034744999134077076),(1517,8781690634856899616934),(1518,127558852591782),(1519,1139547611231781052),(1520,53199082445646305766228104),(1521,7674638261116592070798),(1522,8781483441785578791054),(1523,1071980969685639343),(1524,29319845718421472788291606),(1525,136902151110825),(1526,71937986142083754751041566),(1527,788210208870621214),(1528,8412728724089973784721),(1529,1071953480082710663),(1530,552179897212756986745675104394),(1531,130303604883486),(1532,132503030849566),(1533,9335115476166841483452),(1534,95119232442398),(1535,132506319184045),(1536,122060555919499),(1537,111225640025577860217970735),(1538,132503030603806),(1539,134705611301043),(1540,1139516821147680944),(1541,1121528814205984944),(1542,999920077649698973),(1543,16240828446),(1544,133606166700233),(1545,9335174003719671251113),(1546,83569393803294),(1547,9334903784437453430814),(1549,9187550532427431878822),(1551,111610229211166),(1552,105563317608478),(1554,1508732266602610702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c29681e117ed 0xde602988ad0a06 0x2eda203c7bd0d45 0x164c29681e117fa) (w 0x104602988ad0a06 0x101c00282970a49 0x7f45a684078a5a 0x7845db820100be)) (q (w 0x22b428185930a5a 0xfac2d6445f80a6 0x22c437b8bae87d7 0x29c394825b046a) (w 0xe441cc86a3172e 0xfac3d2854f08be 0x172c20887ab0bba 0x7f4100878f080e))) (q (q (w 0xde45db821b043e 0x6cc29781f100be 0x140c2c9852d03c2 0x2eda02fc053115a) (w 0x22b429681e10afe 0x140c02f856700a6 0x2ecc14d43798b26 0x96c4ca44118392)) (q (w 0x26a405387291756 0x6cc456852f080e 0x159c2b780530a5a 0x1e3c2c9850300be) (w 0xb241668650880f 0x8e4158804903ee 0x1c0c49c868d046a 0x29c394825b0b3a)))) (q (q (q (w 0xa543c88525172e 0x10443c7840705d6 0xe642f585cb0516 0x1ea42a7835f0722) (w 0x6cc297879f0f16 0x14c456852d03c2 0x89c10787a50ade 0xde4314858b045a)) (q (w 0x164c281805f0ace 0xda42ef87ac86f3 0x1e843cc83790a7e 0x17c3148053115a) (w 0x2eda1bcc5030b26 0x7841bc84078886 0x17c02988ad0a5a 0x101a1bcc5930a06))) (q (q (w 0x14c456852d03c2 0x101e2c9850300be 0x164c1af85df14a5 0x1b5429f83688823) (w 0x17245db857f0822 0x7843d0879901a2 0x159c02988ad0a5a 0x140c2c9805f0c52)) (q (w 0x17aa1bcc40706f2 0xda429f8bb70afe 0x18a41bc85cb0f9a 0x14b40f0805f0ace) (w 0x164c2818053115a 0x1e4a029c7a10f32 0x18243d4405f943a 0x21a1bcc45b08c6))))) (q (q (q (q (w 0xb5415f440785aa 0x207423487528823 0x119e1c8854e88bf 0xcfa311c2d50c11) (w 0x1b06133865185a2 0x1e3e2e280d1053d 0xfda3dec3710a39 0x25ca481c35f06c6)) (q (w 0xe2c53a49738b2e 0xc7c19c4995889e 0x1641224a7384c2 0xafc064829e80b3) (w 0x165431a4aa38586 0x2b6e1c98044957f 0x92a5a4c31d176d 0x28dc480405980b2))) (q (q (w 0xb7c5db4b9986ba 0x2fde02987a69767 0x10ac2224c198f46 0x92a222c6090c06) (w 0x180260ec1e703c2 0x14541b385110926 0x8145b94c2386c2 0x18d2613c305060e)) (q (w 0x186c2cf4c298b2e 0x25ac36786f709de 0x186e30d84ee9857 0xe7c0fb866d0d5d) (w 0x24e411b860f009e 0x15c42b9861b0db2 0x68c0fb45718b3e 0x1aac35786650cda)))) (q (q (q (w 0x13bc02784bb073e 0x23ec11b860f14f2 0x15c438187011272 0xf3c1e8834506da) (w 0x299a027c3db1856 0x6443ce41a385c2 0x5a225dc8db0e52 0x9e45764571810a)) (q (w 0x131c475457384e6 0x19964f284fa8c37 0x19b64fe8bf10505 0x2e4236cc47713b9) (w 0x139c4464701885e 0x1b2e2c686ca8e07 0x2d92358c58f0d61 0x12ec525488d85a6))) (q (q (w 0x1c7e1a6871e91b7 0x2a923ebc58f0fad 0x443df4a4b8bc2 0xa8e2dc82a28f7f) (w 0x2daa552c59716c1 0x16344e54b61835e 0x236600488d89397 0x13aa36ac97d0da9)) (q (w 0xd9c5d044eb86ce 0x2ade4c28ab696cb 0x2aba239c4731645 0x142c3534aaf8b1a) (w 0x1a9e24187e68a17 0x24a3f3c9cd16dd 0x2ac2048c0910006 0x6c43df409389c6)))))) (q (q (q (q (q (w 0xbfe26682fe8f7f 0x294a50cc5931431 0x13345814a538b26 0x1a9e27186a69563) (w 0x2c0e43681710f11 0x2bda591c8151751 0x29341bf4af7804e 0x1402526c8ad0a06)) (q (w 0x183c4304b6b8dc6 0xa7c00281d296df 0x144428985aa9723 0x2ea61b8887e9743) (w 0x30ae29388e90a9d 0x30b61b883db07a1 0x30be43f85311115 0x159c2b280610419))) (q (q (w 0x18410d820c9863 0x18b2619c9691636 0x76c5514c35866a 0x1e8c29887a8986f) (w 0x30ee5a4833a9873 0x30f62b386290b15 0x30fe43e8531110d 0x345c1c0111705)) (q (w 0x98413381b1173e 0x3400886de973f 0x14b236fc875000e 0x16141f54bc5978a) (w 0x310627184b087d7 0xb02621c275080d 0x15642d54c4581f2 0x312614a8bbc988f)))) (q (q (q (w 0xd4a625c5850c61 0xc0a1a9c5850bca 0x13143184c4d8442 0x314626c89e4989f) (w 0xe9c4df858b0ad5 0x3740ed87ec98a7 0x3400881a081bb 0x66a62ac50f000e)) (q (w 0x6c40068c578022 0x316e130808698b3 0x1d0a62ec4250bd1 0x99c19c4c5f87be) (w 0x2da2631c2df18c3 0x2f0c1824c65885e 0x16545b14bc38276 0xd643694c67840e))) (q (q (w 0x1a72634c351069a 0x4e42584c6b881a 0x31be13c8bb698db 0x31c619d833f0622) (w 0x1ca2639c6c70881 0x6243ca818718e2 0x15a457e856a98eb 0x31de13c87be95fb)) (q (w 0xa541814c7984e6 0x1fb401682c098f7 0x1efc1604c7d852a 0x18b263fc02d0386) (w 0xe244ef4c818bca 0xe26229845912ca 0xc441008c7b15f5 0xe441c786089907))))) (q (q (q (q (w 0x321e2468100990b 0xa542f44c8988f2 0x322e2ca856c8bd3 0x323637885951351) (w 0x323e61e82270acd 0x1efa648c0fb0581 0x324e16082c3038a 0xcfa64ac1c51789)) (q (w 0x18343d34c9783b6 0x26be4d786229933 0xb743a54c9b8a8a 0xc4c3b5818318ea) (w 0x2b5263ac311176e 0xdc405a4c9d8276 0x31d663a879c816b 0x182264fc60d17ed))) (q (q (w 0x226a650c6031316 0x226e19f84f703ca 0x18602e80610e45 0x1d3234cc6990665) (w 0x1c3af800d0022 0x6f4161474d8ebe 0x19c41994ca385ae 0x1c0ce4671846e)) (q (w 0x31545de4ca58022 0x32a616a82d1194f 0x180a44ec89d0471 0x169619c862d0b4a) (w 0x34003819d1355 0x145462a81b10022 0xce413a8a830b4a 0x184459145a58b1a)))) (q (q (q (w 0x259c5aa83151507 0x2e1c0088c550f7e 0x16962d2831f0bda 0x272a655c5dd0c05) (w 0x16942a28cad84f6 0x32be1f483688b4b 0xc0a658c58f1489 0x16344d54cb3862a)) (q (w 0x6c462a819d196b 0x32d265bc5a505be 0xb7c62a82eb041a 0x18b265cc2310b4a) (w 0x32e440a8cbb862a 0xb7c65b80070a2a 0x272a65bc5770b4a 0x3428a8511186a))) (q (q (w 0x169416f8577196e 0x144419a89ca986b 0x169416f8c350022 0x30d400885150c5a) (w 0x30d62d282df0aee 0x9bc2c88ba11761 0x169416f8c3513f2 0x18b42fd89ca93f3)) (q (w 0x27e418f82750b4a 0x184443e45a58aee 0x184440249f9902e 0x37c3ad4c358fe2) (w 0x6e414340df81d6 0x440038910850f 0x60c3924cb7801a 0x3843fc4cb9830e))))))) (q (q (q (q (q (q (w 0x1cea06fc0df0ea2 0x5265ec17302ee 0x218c65b4cbf801a 0x330648286b2996f) (w 0x3400880070d59 0x445aa486f90de 0x289c1c484ae9987 0x1c0a662c4e7081a)) (q (w 0x1c0a663c38b072a 0xf4a664c387071e 0x33361b88ccb810a 0xcca667c0eb0569) (w 0x16d428d4b899712 0x2f4e1008bd28b6b 0x1e72668c20118f5 0xe744834cd3810a))) (q (q (w 0x33561b88ccd0a3e 0x1a3411c83310569 0x21466686b91272 0xada66bc1b901d6) (w 0x162a058c0b1051e 0x3dc0ce4cd9878e 0x18344344cdb81e6 0x1a346674cdd90da)) (q (w 0x3386268862e99bf 0x338e28a85110c01 0x9764ea825d105d 0x28da4eac1e30501) (w 0x215c3bd84d91072 0x7941404ce588f6 0xcf2673c0a9014a 0xae41224ce984da)))) (q (q (q (w 0xd6c36a42b98606 0x298a675c351069e 0x15942b582ff0b2a 0x33be215849499db) (w 0xcca678c2730679 0x33ce2fb88a7914e 0x7da67ac2071611 0x7de11a82390092)) (q (w 0x33de2938c1d1855 0x33e616682c90c85 0x187e2f9861f0b39 0x27024acc20b12b1) (w 0x8241244cfb8826 0x14b45cb837e99fb 0x2244bf4cff91d2 0x34061ce889292ff))) (q (q (w 0x1732658c1db1961 0x4b431b4d038826 0x341e29c86029a0b 0x306a684c48d0c09) (w 0x16542818c1b8382 0x15e41d085689a17 0x13dc26a8bf09a1b 0x28dc688c4fb1a1f)) (q (w 0x1ce43bd8d1393ea 0x5f40bc816f10a6 0x5d43ad883910ae 0x345e18e86629a2b) (w 0xcfc18e82dd0cc5 0x186c3bd4d19867a 0x20e442b81270252 0x99c13086629a37))))) (q (q (q (q (w 0x5dc3bd875b1a32 0x2fc427d4d1982e2 0x18de07486369a3b 0x5524cec5d31339) (w 0x28dc27b4d1f844a 0x14c451a88589a43 0x348e2be8a8a946b 0x34962be84e31a41)) (q (w 0x295a693c0d50209 0x215c6924d298afa 0xefc51b4d259072 0x34b6308885c9a57) (w 0x138c2574d2f901e 0x345427188529a63 0x34ce412879b02fa 0x57a69ac0d502b1))) (q (q (w 0x12145f84d37885a 0x18ba69cc4f709f2 0x2c4c5fd4d3b8bba 0x214c68c8d329a7b) (w 0x346655f84e30f36 0x251a69fc31f0cc5 0x35063338cab072a 0x184442e857f17bd)) (q (w 0xf0c1b44d438cc6 0xac24c4c5ad1312 0x5a20dac2cd036a 0x3412157c23b055e) (w 0x39431b4d058256 0x3516280851a8c6f 0x14d2285c2550a15 0xa3c4fb864116d6)))) (q (q (q (w 0x13ec26c89ea8a6b 0x2dbc4074b6b89f2 0x214c0be879a96df 0x216a6a4c8251a8f) (w 0x15f45594d4b9396 0x1eb26a6c48f1516 0x6cc47483690bc2 0x353e28185548f5b)) (q (w 0x149a6a8c07f13ed 0x164c28185cb133a 0x27a64f488de933b 0x93c29785311a95) (w 0x6400f82390a3a 0x59e0b3879a9a97 0x32ba2cec59d10b5 0x16342d68b131496))) (q (q (w 0x94442d87390aee 0x93c41c885704a6 0x1f603e879a84a3 0x216c2bb858d1301) (w 0x1f44fb81d704aa 0x8d400c824f04a2 0x215c42a88370476 0x94e0dc85170f82)) (q (w 0x14bc2988cad10b5 0x140400f89d8995b 0x198a4ecc51b0a3a 0x1c1c2864cad995a) (w 0x17dc280846b0cd2 0x272a286c51b0be6 0x14c4656885b04ea 0x276c28646698a5e)))))) (q (q (q (q (q (w 0x94c15a4707914a 0x1c3c28642538372 0x94c344891f1182 0x217c30987070cea) (w 0x94e14681b910ba 0x9444fb80810f35 0x20dc11d823500fa 0x217c16687c110aa)) (q (w 0x1f40b4879a8103 0x140437083730c7e 0x276c324851b0a3a 0x20dc04086750cf2) (w 0xbd414781b90f82 0x19a41798253055a 0x214c6a4861110ba 0x203c68c87df16de))) (q (q (w 0x1e6a040c7f910be 0xbe411d801d15c6 0x172a00ec7c1106e 0x20dc4ec80af0536) (w 0x146c27f885d0f82 0x34643ef87f90372 0xdcc05e863e815f 0x740fa82f7015e)) (q (w 0x1b8437186a10802 0x14042e9846b0552 0x14742f985f70a1a 0x2304347870f0a36) (w 0x1a24342891f0cee 0x184c3e088370562 0x1f7c3fc81b910a6 0x203c30886691a32)))) (q (q (q (w 0x2045b78d4910be 0xadc0b382f8803b 0x146c376868d0c96 0x94467c86e30a02) (w 0x1f0442a823b046a 0x3ba057c1b910ba 0x2764370812d0ca6 0x1474058801f0a02)) (q (w 0x276c17c82b70a36 0x19cc33a868f120a 0x6e43e08837015e 0x93c11c401f859e) (w 0xadc31b879a815f 0x140428d86ed0d1a 0x7cc67c863b0dc6 0xb24166801f03ea))) (q (q (w 0x6e43348081003a 0x1fe43e08855106e 0x35245b78d190fbe 0x76407861110be) (w 0x954522853b10b5 0x27da00fc7df03ae 0x20dc15a807d0032 0x1ce2040c7c110aa)) (q (w 0x96c1c683870156 0x17cc2978509115a 0x1bbc040891f0e1e 0x93c128801f0c86) (w 0x215411d823500ea 0x140c2c987df0f82 0xe143fc828d10b2 0xe3416e8122803f))))) (q (q (q (q (w 0x1d6c06d88ad148a 0x17cc4cf82b50a5e 0x7c33a88a5120a 0x28f41b48c110ff2) (w 0x20e442b85030b26 0x20c3ef401f90b2 0x8ec11a82511aa2 0x203c3e08855106e)) (q (w 0x2dbc68c87df0ff2 0x19e432485708103 0x7c16682ad0102 0xbcc2e587cd0ba6) (w 0x1f7c3fc828b05ea 0x140c4298b6f1a32 0x184442e88590f36 0x1f7a00fcd49101e))) (q (q (w 0xb2431d4081810a 0x1a340b482b10c6e 0x95449b86b90cbe 0x2b5c4d5839d10b6) (w 0x9440f881f505ee 0x215441b82390476 0x140c2c988530f82 0x862058c61110ba)) (q (w 0x18c40ad856f00ca 0x18ec19084d104a2 0x49c0948d050ef6 0x1f0442a883705f2) (w 0xb2407480e51336 0x24140da82b1056e 0x19cc33a88b10d1e 0x215441b801f0162)))) (q (q (q (w 0x2dbc3ef87f90f82 0x35243cd808110be 0x184442e801d10b2 0x28f43d68d19101e) (w 0x7442c85930a06 0x20e442b861110ba 0x350a00ecb6f101e 0x294200fc2df1a7e)) (q (w 0x2acc44c856f0dee 0x32ac29783950a36 0x21640dc801f0cce 0x21742aa8d4f09fe) (w 0x742d2885b0c22 0x1fe4407883910ae 0x214c5b78d190fbe 0x7cc11a401d9a92))) (q (q (w 0x19a46a240658426 0x34414d40bd8b66 0xda42f0862e81d3 0x3943cd40ef928e) (w 0x1bdc53d859c81cb 0x1943bd88b109a2 0xc341098217061e 0x1c3c153850c80cb)) (q (w 0xac4344891f1182 0x39400c863e8253 0x1a3411d82b700fa 0x1b8c05e86ed1272) (w 0xb241668cf9034a 0x6e433480650252 0x1fe43e08855106e 0x198a00cc85d0c26)))))))) (q (q (q (q (q (q (q (w 0xb1c592833704f2 0x1ce43bd82b109a2 0x19d40bd8171120a 0xbb418688530162) (w 0x6cc47480ee80cb 0x28f43cd808100ca 0x6442c85930a06 0x1f7c3fc883910ae)) (q (w 0x35244298b6f1a32 0x7417782ed061a 0x66407861110ba 0x217c00f8d411a75) (w 0xc34308885d0032 0x20e442b8d49003a 0x16b200ccb6f101e 0x1962bb801d8b1a))) (q (q (w 0x95c42d873907e2 0xad203ec24f04b2 0x247c44c85351a96 0x1a540fa81f31162) (w 0x20dc03e83331712 0x2c60dc87c110aa 0x2f603e88a71339 0x27f2072c0df0f35)) (q (w 0x3be2bb80650dce 0x3bc13a827b0cc5 0x2622077c83910ae 0x34ac58541298852) (w 0x4b626284f909ee 0x34220b3c4d709ed 0x6cc05e41a585c2 0xbcc0588b8910b2)))) (q (q (q (w 0x1f4308885d0516 0x6e455388588163 0x138c68c87df0ff2 0x2c45c640bd8032) (w 0xbbc4f440b180fa 0x251405e80b105da 0x209403e87f910be 0x1f7c5b78019101e)) (q (w 0x1544361407d9a32 0x184442e807d0aaa 0x203c2718b6f098a 0x234411b407d8032) (w 0x17dc2e98a348163 0xaba05ec85d0bea 0x1c6449c865f0102 0xbcc27b845b017a))) (q (q (w 0x34643ef87f90516 0x3bc42d84e3098a 0x346c42f861110ba 0x203c5b7801900fa) (w 0x2f4066829a8103 0x217403e80ef10b6 0x2dbc00c880f0c22 0x140c2c98a3c817b)) (q (w 0x74406f8859146e 0x2f438c868d0566 0x20447584f708b6 0x34643fc883910ae) (w 0x138c262861110ba 0x203c5b7801910be 0xc7c2e08cec8103 0x18c451b86ff124e))))) (q (q (q (q (w 0x284427c86e714ae 0x215c69288eb09ee 0x1314308885d1072 0x2043cd40bd89c6) (w 0x1d6c3fc885f059e 0x2dbc00c807d017a 0x15f44f54081901e 0x20400f86c30cce)) (q (w 0x184442e84c500fa 0x20e442b8b6f0032 0x140c5e2401f901e 0x86c113856880fb) (w 0x16bc2c38a488103 0xfa44bc40bd8b5a 0x2dca05ec0bd01df 0x2e0415f805917e6))) (q (q (w 0x1645fa41b58392 0x32ac1ca841e83a3 0xe5426e41d78cce 0x7ce3338cab1a76) (w 0x14720fac21d06a5 0xfbc2d742138366 0x123c30442178a76 0x13e210cc2db0a7e)) (q (w 0x151c1b44251898e 0x95614b8b4c84a7 0x13da146c1bd1545 0x4540af428f93d6) (w 0x45667380a50446 0x198a153c4450b55 0x34cc1688d1719e2 0x9e468b42a9803e)))) (q (q (q (w 0x34cc154833b067e 0x198c69f8cf08553 0xab600f8d3305a2 0xcec19f82791a7d) (w 0xa42156cd33055a 0x8c09042af8f92 0xbb630688308593 0x1c006819b0589)) (q (w 0xb163df81b10022 0xc1a17cc8d10475 0x1afa187c22b0442 0x2e4201812f0caa) (w 0xd0c1a38440825f 0x8cc125801a868f 0xdce12780750366 0x65e0cb80b7055d))) (q (q (w 0x2692157c5810ad1 0x171c01943e986e2 0x152430444018b8a 0x9a4595441f86d2) (w 0xe8410082ae888b 0x11ae5cf824a855f 0x1d02284c3990089 0x1af2286c3dd07b6)) (q (w 0x172228dc90f0c1a 0xff40908b170866 0x9421f844108b6 0x2f14296836b005e) (w 0x32da29ac4370a06 0x151e28185270a82 0x147c1ce81f1120d 0x6e41b88ccd0476)))))) (q (q (q (q (q (w 0x19742fc8a7e8b0f 0x20f428185470066 0x16ae1ec886c8b3b 0x1eaa2fcc5410a55) (w 0x18ee3d386378c1a 0x180c21483950925 0x31a41b446438c0a 0x16ba325c5450a92)) (q (w 0x98c124465384fa 0x2cd2334c1f90cab 0x38c3a546858272 0x110a347c43701be) (w 0x18343b446e18402 0x1da430687648ddf 0x9a40de824a8e0f 0x1f0630687d28f5b))) (q (q (w 0x1f260d8800d1949 0x1a3efca2118a9 0xb5c16247f98a6e 0x215618c8c4c858b) (w 0x21ca162c2c50581 0x88457f485992fa 0x217e18c8a2490bb 0x159a453c8731985)) (q (w 0x23463198c550f92 0x12ca483c3191895 0x18c428389458ab6 0xc6c09c862f060a) (w 0x2512283cb0909a2 0x18bc69d8631118e 0x2c24268831b0272 0x25e612c8a40928b)))) (q (q (q (w 0x262631983a70ad1 0x344cdc19b057d 0xf6c417499d800e 0x1ba621986e893b3) (w 0x15dc4fbc6331a79 0x8ec34388de944b 0x35c16481d28d0f 0xb0c0f0848108e6)) (q (w 0xb2616d88ed01f2 0x2eb244ec89d0a39 0x169a51ac1b9184a 0x93c12c87a507d6) (w 0x183c3a34a418c66 0x29ee1918c4a9493 0xda257fc1c51545 0x35343334b099496))) (q (q (w 0x1945898b6c962f 0x2cd631985770ad2 0x1f225a6c5390c11 0x1efa42ac30310aa) (w 0x21564a8885510ba 0x215446882011601 0x1bc54548559a9e 0x67401a80a290bb)) (q (w 0xc1c5ac81ff0436 0x2aa468c31700da 0xf043254b6f83ce 0x79c2ef80ab0146) (w 0x192e31986090c0a 0x2e062688d351289 0xf1c2c183bf19cd 0x123c5458ab30b12))))) (q (q (q (q (w 0x7fc18345898cce 0x2fce3df8a889567 0x159a5fac06d02b5 0xc3e319830f0402) (w 0x3096182836f11b9 0x32fa5aac60d16a9 0x16b2625c0070022 0x243a5b6cb1316da)) (q (w 0x2062626c60d11e2 0x2bc2652c8850c1e 0x55a578c63304ee 0x178c3024cad80de) (w 0x2fd61918bf4995f 0x235265fc5450c11 0x15245f948d5819a 0x2fce16d89850432))) (q (q (w 0xe6454482bd0245 0x18142f183690432 0xb6c4c28a8b0c12 0xc8c26f8ba29987) (w 0x18145f986209747 0xb6c4c28a8b0c12 0x199c0f08aa28c43 0x1c0cd4bf38c12)) (q (w 0x199c5f98aa3001a 0x1efc4ce4ccd930a 0xa7c0f08caa933b 0x55c08682c10586) (w 0x267429b81a700d6 0x137c16d8985199a 0xb0c0ef811a853f 0xa7c06a80f10022)))) (q (q (q (w 0x330c0f98aa2853f 0x26140d583231746 0x292439841f385b6 0x1edc307890e9493) (w 0x3336004800f0026 0x4dc099819f1335 0xb6c4c2829e9337 0x7cc31087f91336)) (q (w 0x206a0f9c2db130a 0xb5c599429f8c1a 0x8c29184548ff3 0xb0c091878f03c2) (w 0xb6c4768c450c0a 0x15fc1918bde88ab 0x3e424084548a47 0x206e319896c88ab))) (q (q (w 0x141a337c6330cdd 0xf64149886d128a 0x25b62bb8c80928b 0x151a4ccc999056d) (w 0x18cc30688690402 0x151c5c0886c8a8f 0x1efa2a3c139060e 0x804281853517b6)) (q (w 0x183434588690d8e 0x141c4a5886d0566 0x6cc0dc88650a8e 0xc1c14581f11332) (w 0x218c00d8633060a 0xace3fd813910a6 0x15b434484ff1185 0x18cc14582fb056e))))))) (q (q (q (q (q (q (w 0x1064026812e8a6b 0x1924220843f02d2 0x8ec33a86791252 0xe7429a830b03e2) (w 0xbac0dc837119ae 0x1672097c0eb010a 0x237229ac63305c6 0x25a431483a70e36)) (q (w 0x14d45de82fb15ae 0x21a409788650a06 0xc5c18d860d196e 0x1fec07582b31216) (w 0xbac429883d0c66 0x5bc3be80850272 0x2442097c01b02fa 0x21a407a80f1149e))) (q (q (w 0x242c18b860d058a 0x4e40978945060a 0x218c175816f0efa 0x19c052412f82fa) (w 0x14d63198cd48567 0xbbc19780b102d1 0xbcc31c40b185e2 0xbbe19986710d2a)) (q (w 0x252c3338d230d85 0xbc641e8863058e 0x206c2bb8b131611 0x93c12c8867065f) (w 0x134405882f105de 0x3ac0b784bb0efa 0x20f443186330ff6 0x183c436861110d2)))) (q (q (q (w 0xcbc39d40b1810a 0x93c12c825710ce 0xbbe41e88630c66 0xbc631985031929) (w 0x15bc4ed8a9b1861 0x18cc11b89b70cea 0x15b42e384b28a8f 0xb0c15f8b73074e)) (q (w 0x6cc44e459d8c66 0x227c2a381f10b3a 0x151e432886b107a 0x2c4c525881b06d1) (w 0x151c433857704fa 0x266c178886506e2 0x2c9465b82d70a6e 0x12ec3be81f309a2))) (q (q (w 0x21405882ef02de 0x1844307886910da 0x18cc429812f1022 0x5f441e88630036) (w 0x8042bd822e8163 0x17a4302412f80da 0x18142f48c44845f 0xb2624082db0592)) (q (w 0x46a058c4e70161 0x29e405a42ef807e 0x116c49486b711f6 0xb8c32586750cf2) (w 0xd40f88bb7046a 0x4e4612830711a2 0x1e641ed81890ed6 0x1e9c3d087970f16))))) (q (q (q (q (w 0x1eac64f87a30c1a 0xa9e17182a6846b 0x23446028bb70a8a 0x1e843cc86330272) (w 0x6e411a87a51246 0x183464f87a70f46 0x1e4c3c887ab1756 0x27a211ac0750f36)) (q (w 0x7c464f87a30372 0x4e418283070516 0x1eac3d481890ed6 0x8d611a87930f22) (w 0x14742978c050b5d 0x19d439487a513b6 0x8e41ea83dd07b6 0x1e8c0dc8371146a))) (q (q (w 0x1e6c3c887ab193e 0x2c400d82350c66 0x12ee3198cfe846b 0x248a2a3c1391245) (w 0x32408d459d8a0e 0xfc2c4829d0186 0xc1442f8bb705c6 0x1e645d5859d0a8e)) (q (w 0x2c403a89510036 0xde44b886308bd3 0x16844bc852f0ade 0x22c41ed88fb0dee) (w 0x8dc3d282e30cf2 0x217c0f885a70f92 0x1e6c2ce8547060e 0x2c400d85e912a2)))) (q (q (q (w 0x6240c887268a8f 0x15f454587de8b3b 0x17745ef85550afe 0x8d42a387928b4f) (w 0x14dc3df42358162 0xc1c1498201033a 0x1dac1b78139060a 0x151e3cc87a10312)) (q (w 0xb1407a80f10d45 0x31ec66882950416 0x1e4c0588546858b 0x311211ac0b1046a) (w 0xb24302811f0dd2 0xb2607c848105b6 0x2eda11ac4e70469 0x14742978af1054e))) (q (q (w 0x14c3d181b906e2 0xa9e3d087990c66 0x15ec18384a90ad1 0x32fa2a3c63317fa) (w 0x18a65db85e985c6 0x11b6319857908d9 0x1e6454585470c51 0x2c43d5846d0f42)) (q (w 0x25ac49680b48a8f 0x13bc30b85f48c73 0x105c31c86cf0e1e 0x16bc1ea83ef06d2) (w 0xdc40dc88bb0a5e 0x118c3068c9f0f46 0x151c338c7a90596 0x1e2c3cc86330f56)))))) (q (q (q (q (q (w 0x1e443cd87a10f2e 0x1e9412b872908da 0x93c058801b04b2 0x15dc1f78bfa8a8f) (w 0x1e94394854700ca 0x93c3c987990f42 0x6c11a825704b2 0x6e43de45478162)) (q (w 0x10a4218811c8e37 0x1eac1628c988f7b 0x151c05887930f42 0x2904162896c8fbf) (w 0x9643c987a10f4a 0x2c400d85470fbe 0x192a11ac4e7046a 0xb8c01f80a310ba))) (q (q (w 0x28d45db80751756 0x1dac3d387a3062e 0xf6c0c4860d193e 0xb163d587a10f32) (w 0x33cc30685311831 0x15922a3c2cb08c6 0x12cc08a85c1131e 0x132c1d0806f00ea)) (q (w 0x2a2c4c58139009e 0x18241958379091e 0xa044ea81e70c06 0x1ea416282850446) (w 0x6c31987a50a8e 0x1eac3d08799061a 0x2eac1ee8a34822b 0xc5c49142818e52)))) (q (q (q (w 0xa042368a8b0c52 0x1e843cc8c9f0f46 0xa02142c79b0f56 0xa1464f87a3180a) (w 0x1e4408a87ab0036 0x18fa08ac0b10f36 0x2cc15180ed0092 0x237c15a8b890d32)) (q (w 0x1e9c02987a30372 0x22942fa89a10bae 0xccc34a8697123e 0x4543d482cb08c6) (w 0x1e5c3c5830d0036 0x2c43cd87910f56 0x45618b8bb68093 0x1bac1ce83d51585))) (q (q (w 0xa9c1b8898d0cde 0x327c3d387a30c52 0x1e643198a8b0c1a 0x1e6c3c887ab0f42) (w 0x1e9412b872908da 0x93c058801b04b2 0x1ca423686710092 0x93c12c82570f4a)) (q (w 0x1e843c887ab0092 0x1e4c3cc878b0f2e 0x2c400d86330f36 0xb2c36f4049846a) (w 0x35c092428595da 0xa9e0588c168547 0x3400380110db9 0xcae1b88816858b))))) (q (q (q (q (w 0x8d405882a70f25 0x3262024c4e70092 0x4e435187ab149e 0x45416b8537130e) (w 0x8d405881890ed6 0x8d40588c170092 0x8d61918b228093 0x12605880490f25)) (q (w 0x1e9a153c2e3176d 0x1e843cc86110b4e 0x17d4454897886f3 0x18bc31885d30ade) (w 0x11b623182cb09a2 0x15dc2a3c4d10c61 0x34cc3c8846d0f4a 0x28741bc89230f52))) (q (q (w 0xde602480b10036 0x3400380110d99 0x2c450e804888db 0x248c3cc81f28b4f) (w 0x106c21d41f385d6 0x168437b892d0c72 0x118c1ed85310096 0x1344491404b86e2)) (q (w 0x12c3d285770c62 0x14c3d187970f16 0x28943d245d78f4e 0x18442eb824f04b2) (w 0x1e643d081f30f52 0x12469980b10036 0x16220f9c5a706f2 0xccc11c82c700ea)))) (q (q (q (w 0xfa4376869b1272 0x1e8c27f81b90502 0x18443d380530aaa 0x1e843cc830d0f22) (w 0x29040248d3303e6 0xa06058801b0b4e 0xb6c3088b170f4d 0x169c3d087990502)) (q (w 0x2e32140c0b10092 0x272c1278b8905e6 0x22ec29785310f4a 0x14c3d181b906e2) (w 0x1e4416586110f4e 0x307a1bcc7a908c6 0x266c16084b301e2 0xb5c29b8c070b82))) (q (q (w 0x13446188bb71362 0x14c3cc86330646 0x88c1f545898aee 0x12c3d28589064a) (w 0x1e5c3c582eb0c66 0x12e3d380530f46 0x95c3d2832f0e51 0x1e9c025824f04b2)) (q (w 0xa043d483790c22 0x6c31987990f42 0xc340248d330162 0x30c2024c5a703e6) (w 0x12e3198567043a 0x7ce2e480e90b95 0x2e3a024c4e70091 0xa061a8800f069a))))))))) (q (q (q (q (q (q (q (q (w 0x12602480b10f39 0x2152058c22b0acd 0x31cc345432f8632 0x18cc4e4858686f3) (w 0x18cc5e943eb8f2a 0xe7449b882e8b0f 0x1626319856d1356 0x17a417184eb083d)) (q (w 0x184440485871776 0x20ac2aa8a8b1062 0x23041f5441f9046 0x1b24362893911fa) (w 0x18cc51e841e87d7 0x1bb41638cde883f 0x13fc28283e90cce 0x116c2318833083e))) (q (q (w 0x209c5e483eb087e 0x3ac21b882d0372 0x209220fc7f30f2a 0x107e20f85a789ce) (w 0x7c447e88c10a69 0x6e415b89990d12 0x1adc5d6453581d6 0xfa41aa86eb07ae)) (q (w 0x174420184ff0d76 0xff429a828b0176 0x10fc220846108ba 0x27241f580eb1792) (w 0x183441884e7104a 0x2084414841f106a 0x20b43ec8795104e 0x1cca05dc0490fe6)))) (q (q (q (w 0xf541ee85ad04ee 0x2bc05543558c66 0x14b45cb80230366 0xf7439986330a4a) (w 0xf4c1e7836b07aa 0x12dc25940238fb2 0x2be1e784ef073a 0xf5e3198a7f0d3d)) (q (w 0x202441a85871775 0x20221eec6110c1a 0x183c1b48bbb055e 0x353c01988350bbe) (w 0x150429f83dd1062 0x20ac31984e707ae 0xce02480bb1046 0xabe415832f1775))) (q (q (w 0x23cc197c1710ee9 0x2a2c4a3857d0c62 0x20d415787e3091e 0x20c4308860d1012) (w 0x209c41580330a06 0x12405d87951046 0xabe283832e8067 0xfae30883d79012)) (q (w 0x15dc0258c3313ed 0x7b45b7441f8a06 0x12ec6158c310b46 0x13440d98b250a4e) (w 0xbdc17a87751332 0x18cc0b4817111b6 0x3ac3ec89c9104e 0xbac3ca84e7104a))))) (q (q (q (q (w 0x106c1d684be88bb 0x8c277836d02e2 0x23f4367843d087e 0x196c32b89290cee) (w 0x20bc1ed845d0cb2 0x20a441582eb083e 0x140c30988231042 0x139c412846301d6)) (q (w 0x1f644e483eb1062 0x209c41987f30f2a 0xdb63ca882707ae 0x14ec4748cb1042d) (w 0x14f45dd42178c66 0x49c1878217149a 0x2724319816911b6 0x209407585030fb2))) (q (q (w 0x2ba10bc7f30f2a 0xf2c2e8856d0602 0x10fc01183fd073a 0x19dc47e86cf087a) (w 0x196432d86571252 0x139c41285030c66 0x2be27382168047 0xdac369835d14a5)) (q (w 0x140c49b83d1073a 0x6cc5dc421787b6 0x24e4494823b087e 0x7c410b86b90d66) (w 0x49c057882f0ffa 0x3ac231802302d2 0x202428184e7104a 0x20d4306860f1062)))) (q (q (q (w 0x2724019883306da 0x1f64413882b0c66 0x2ec02487950fe6 0x20d417f86208047) (w 0x184430681ab1012 0x124011882307ba 0xce28280491062 0x261c3dd820b148d)) (q (w 0x2bec5dd82d70a6e 0x18443068809106a 0xcc28288310c66 0x1eea019c0490046) (w 0x202463e89870e5a 0x2c5c057c8350c1e 0x12416d88231056 0x23c441740bb8046))) (q (q (w 0x24fc3dd83db074e 0x18cc06d80f501e2 0x8ec0f88588842f 0x48a17fc67711fa) (w 0x14bc38e88e70726 0x22d42f88369105e 0xff42e485d30bc2 0xbfc38a86c50876)) (q (w 0x28f410b82c30366 0x10dc411882b0c66 0x85e231882d06e2 0xf6c46089cf105d) (w 0x10fc49f86c507aa 0xbfe4168371086e 0xf541ed8065105d 0x1adc11c8bad049e)))))) (q (q (q (q (q (w 0x147c37686eb1272 0xbfc06d82c30366 0x20b41b8821709fe 0x18c2057c0af08c6) (w 0x159402582178936 0xd5441742ff8c66 0x23f44608bad14d2 0x126c2b4435586e2)) (q (w 0x17d42e988e30c56 0xbfc27f83550e2a 0xbac30788350afe 0xd56231882d0c66) (w 0x8044c684a90615 0xd54404829519a2 0x2bc16382d71776 0x272441988270c66))) (q (q (w 0x1f6401180330176 0xce02485a70092 0x324c4c38ba301b1 0x3e422a8369023e) (w 0x86416d84730902 0x2ee5658a50815f 0x2be22a80af0591 0xe9c164cabb1775)) (q (w 0xb0c15f854116e6 0xb6c48a86330a56 0x208c4158219128e 0x330c1d082c886ab) (w 0x18cc4a38355038a 0x20ac41180af06fe 0xb2616d89150432 0xc3a176c2ed1069)))) (q (q (q (w 0x2022187ca2b094e 0x2eec18783558c1e 0x20d4176850305e2 0x20ac41180af0592) (w 0xcc16d89150092 0xabc41a40af8046 0x20c4308860d1012 0x1243ca8827015e)) (q (w 0xb263088808855f 0x2eec2c3857f05fd 0x343dd42ed8a06 0x183c4048987061e) (w 0x245464a82ed106a 0x8c024882b0c66 0xbc601982af0a06 0xbb441a8c4906a9))) (q (q (w 0x2bc01182f105ae 0xcc15785030092 0x4d43dd402389ce 0x12610d87c88067) (w 0xd4a057c1710ee5 0xc443e442af863e 0x3152176c3050616 0xcfc13d82f1863e)) (q (w 0x255462a430f8676 0xc3e18782dd05e2 0x18cc6158007039d 0x5c40bd8726839f) (w 0x2c8c30787d286db 0xf2e58187aa875b 0x26721ebc7bf194d 0x1ca21eec1b10022))))) (q (q (q (q (w 0x1e4a1f5c36d0e12 0x2e1440c441f810a 0x1176289804a88ab 0xc3e2bb830f05fd) (w 0xcfc13d82230759 0x1186011833b061e 0x340f986110d79 0x144c31280070022)) (q (w 0x11ce1788b230096 0xcec19f8223169e 0x29841f544a78046 0x1e72253c023094e) (w 0x1df45a7873b02da 0x88c53084a7196e 0x129e011833f0676 0x12c61e85130f91))) (q (q (w 0x221225fc63318aa 0x5ec3d545078c1e 0x5ec3c945358e8e 0x2d3c29a860f0e62) (w 0xcfc19d8223097e 0x19fc25384610046 0x2db44c64461894e 0x2222253c6330af6)) (q (w 0x207a29dc6110c1e 0x140c14fc53b053e 0x15ec10e84431302 0x9fc5d0833d075a) (w 0x14ee16e82e10c66 0xb7419e84a70759 0x8c230830f0a76 0x14ec13a83ac8a77)))) (q (q (q (w 0x8c230830f05ba 0xed402083f2861f 0x11ca054c0a90146 0xd7c41f4473863e) (w 0x2f741f98505094a 0xa6c0568467076a 0x1401480210056 0x12c054805b012a)) (q (w 0x12fc1158229131a 0xb74319833d08e6 0x8c23082e1061e 0xb74239833c8153) (w 0x19fa233c02308c2 0x12fc18e847387d6 0xb740548467067a 0x2a60118461061e))) (q (q (w 0x14c427389ad0031 0x1ab4366839d0372 0x4400681cf0ada 0x30c428987c9000e) (w 0x15cc62a86df196e 0x56a00cc63304e6 0x89419a849b0952 0xb8400c82830102)) (q (w 0x118416e830f0036 0x73e31980a90046 0x73c239849b122d 0x2a400c82830102) (w 0x118417082dd061e 0x66011801b0c66 0x1efc2b684a905d9 0x2ba45d08c550f92))))))) (q (q (q (q (q (q (w 0x2a6319827f169e 0x2cd20e7c3130679 0x2a4604870d0402 0xf5c0088b54844b) (w 0xb741708311129a 0x2e84112833f067a 0xdb465b42258c66 0x9d453380a918ea)) (q (w 0x64112833b04f6 0x5ec39e42ed8046 0x4e418287bf061f 0xcd465b8bb707d6) (w 0x89413d827505da 0x2a600c80230152 0x1f24112c1710efd 0x31d462a8cb7187a))) (q (q (w 0xbb631983150622 0x640118a670676 0xc4c17643d78152 0x21c4231804e85db) (w 0x21427387c90cc6 0x315465b8bb7187a 0x18cc38685db0dbe 0x13e1768af505c2)) (q (w 0x28c425480810679 0x18cc1eb82ed009e 0x2a400c80230036 0x2a653383ea809f) (w 0x1cea176cb4f05ba 0xbb41ebc77d02da 0x6416e8a6718ea 0xcec011804f169e)))) (q (q (q (w 0x66011804f05ba 0x18cc5d084a707b9 0x315422e87be809f 0x2672027c04f0446) (w 0xb4c1f58b49061e 0x18cc4c682d3165a 0x66c1d3898d196e 0xb0415f8a8f01e2)) (q (w 0x18cc1408b2d009e 0x13e011801905a6 0xbc417f851307b9 0x8c00c82d3097e) (w 0xb4c19f8223009e 0x1efa027c0230032 0x13c19d4281930a 0x13e011801905a6))) (q (q (w 0x2ab42b382fb1511 0xd8428885130f5e 0xc441ee8c550362 0xb4c027833b0c66) (w 0x2922027c0230032 0x19fc4ba82ed82f6 0xc8419f81db057e 0x69a17fcb4f05a6)) (q (w 0x1e72187c34d074e 0xbfc1ebc3eb07ae 0x8c00c804f169e 0x8c00c82d30676) (w 0x117616988fe85ff 0x82c4c48cd900c5 0x117463481a7027a 0xc3c0d58633062a))))) (q (q (q (q (w 0xcec29b82d3130e 0x13c5a7809105fe 0x66011801905a6 0x482011c31119e1) (w 0x9d419c404f820a 0x1d8c0c7882e80c7 0x5f40bb87548243 0x11760be8c1485ff)) (q (w 0x5dc39282730e99 0x32ac551446182f6 0x1d22233c1c50a82 0x1daa239c17702e2) (w 0x129e239874b0306 0x11b225fc5770fad 0x1844440446d90e2 0xdc443d453b9032))) (q (q (w 0x2edc16a8c828af7 0x303c3c9458785a2 0x1efc3e48cb28b13 0x1cf462545a392a2) (w 0x1d240c687268b4f 0x88458d45d79972 0x11bc44545db95ae 0x18443b2446f8ed2)) (q (w 0x2ff463d46218ea6 0x229a314c60d0f4e 0x3154624864b8c1a 0x2faa32bc3110fa6) (w 0x1fb44d7465984f2 0x196e16881db03ce 0x19be0bd818d0e95 0x19bc39481770e49)))) (q (q (q (w 0x19de16888fe8ce3 0x1efa34bc3551069 0x9cc19b4699970e 0x1aee3df89668d3f) (w 0x199c58f85490925 0x15dc61847099956 0xc44668470d8b1a 0x1f5e01389fe8e3b)) (q (w 0x14123ecc0c70969 0x10bc25647df95fe 0x2ef42e6855d0bd6 0x1ff630788508fc7) (w 0x32a240dc31d1a3d 0xc7434f481f8f7e 0x125e1b184969053 0x3241fc64b0fa5))) (q (q (w 0xb544d74855863a 0x217e307888a90bb 0xb4464d4889903a 0x230e30688609153) (w 0x315a031c31f00c5 0x234600681b1000e 0x2ada327c31f0c9d 0x1794327490b8bba)) (q (w 0x229a2f2c31f0afe 0x184444349159506 0xb4463e819c910f 0x28ac3e4834f0196) (w 0x1744a8871d0abe 0xc5463d8295060a 0x157e0bb805e8197 0x1ca2491ca61094d)))))) (q (q (q (q (q (w 0x19be253866f16a2 0x248a49bc3db0f49 0x2eda491c55f020e 0x41c49182d10cde) (w 0x31c569410782ee 0x31d418283030582 0x18ec3cc829518fa 0x18ee0bb810709d2)) (q (w 0xb445db83110c51 0x41c0bb87ab0c76 0x18a418a833a8c53 0x41c3148587020e) (w 0x183c3b4410782ee 0x66c20845878ea6 0x112c4e146298022 0x5ec2d3444b805e))) (q (q (w 0x19be11382828c77 0x14c41f1825b0b41 0xcfc13c83ac87c7 0xbb617689131052) (w 0x248e5448b911545 0x161a176c2ed00bd 0xbb608382ed05a6 0x1344592494594c2)) (q (w 0x2514168874d129b 0xbb40838321117a 0x41c239874a917b 0x283c63b4945917a) (w 0x9e41624967867e 0xcfc507877f12db 0x20721b6c17106da 0x22f41b64887910e)))) (q (q (q (w 0x31ba1b6c94505a6 0x25c619d833f063e 0xfaa1f1c3e30f51 0x2514169836d12e2) (w 0x1d32176c2ed117a 0x22f6168836d96a2 0x1c9445e8a6705d9 0x11ce083817b08e6)) (q (w 0x1a7a162c77f0589 0xb4c054469f8622 0x25b245ec2ed08e6 0x1dfc19d833f0622) (w 0xb4c45e817115e6 0x2bf2239c2ed08e6 0xb4c63848bd8946 0x11cc3a582d30152))) (q (q (w 0x2552054c10705da 0x9cc41f4107863a 0x11ce2738c6a85db 0x2b5a12ec23104b9) (w 0xaac34749458b26 0x176e2c985da8d1f 0xaba11ac31b0469 0xd9455742af8b4a)) (q (w 0x25b62c98a4c92ab 0x226a4b8c3571731 0x165c0da489b85ba 0x74631981d0836b) (w 0xbfa097c277025d 0x1694454446188c2 0x26065d089809153 0x2fca4c4c36113d9))))) (q (q (q (q (w 0xb64233498f85b2 0x1b6e4e686da88cf 0x2ae205ec1af0179 0x138c096499b930a) (w 0x25561ac8954825b 0x4ba4b8c36112e1 0xe3c4c4412f862e 0x4a65d081289313)) (q (w 0x33b205ec2770179 0x16c5cd499d8afa 0x26ae11087c89343 0x2bda328c2790ca1) (w 0x184440849af881a 0x26de4648bac9363 0x227c4e1c07b0b42 0x223c55383c510ca))) (q (q (w 0x33724e7c73b0462 0x4e436b49d58152 0x27b6308879293d3 0x1cc24dbc9b7175d) (w 0x1d4a4fbc7430c22 0x2a9c4324a1d8c22 0x12b414b813e944b 0x1722520c5d1095e)) (q (w 0xf544554a4d869e 0x97c24a48ab8bee 0x280c1fb8a5389f6 0x29fe22f880e94f3) (w 0x2a3e26a8d3709ed 0x1d2a54dc1730e4d 0x5ac3c44a3b9476 0x28ec3068aad8f56)))) (q (q (q (w 0x86c5068139155f 0xcec19e82d10506 0x5ac3c14ab98462 0x284453c4ac38f4a) (w 0x2ae41898aae94f3 0x1944176833c955f 0xbb4188883e85db 0x1d0a557caaf0ca2)) (q (w 0x2ae63d3876502e6 0x19441768311114d 0xec2176caaf1572 0x2142557c4f90dfe) (w 0x121455789dd0c1a 0x20fc0d6889b0916 0x2ae6169833b0622 0x122c24289dd155d))) (q (q (w 0x21cc42488a71136 0xb4c19d83111572 0xbb614f89d505da 0x2fc44eeca3709f5) (w 0x34e455cc4c10986 0x19dc574883e9597 0x5ac54d42ed85da 0xbb414f46779476)) (q (w 0x13dc242867c85db 0x1c00686289537 0x17b432d81b10d32 0x18a611182d5130a) (w 0x21a232dc1e710b9 0x131453c4ad39362 0xc5461b833e94f3 0x13da56bc2ed0676)))))))) (q (q (q (q (q (q (q (w 0x2452578c4c51616 0xcec18a831f15ae 0x1efc6594ad785da 0x2544640857f1356) (w 0x13dc4dd862e95e7 0x2bcc56984c515eb 0xbb40548ad705a2 0xc5418f891495ef)) (q (w 0xbb456b82d115ee 0x2a8c0ed88d095af 0x1c4c19f8315063e 0xbb456b82d5130a) (w 0x31ec10d8ca885db 0x26445d74ad7852a 0x1cc440b85311323 0x203c40e881908be))) (q (q (w 0x2c261ef8bac95ef 0x1d1c61784691321 0x183c430888b0ed2 0x2a9c57b85071323) (w 0x2b5c12783ad04e6 0xcf419d82c705a6 0x2b5e54c82ed1416 0x26da06ecaa701b9)) (q (w 0x14c44dbc07b07be 0x207440c8731102e 0xd1c41b4af7901e 0x30bc4db887e868f) (w 0x2bdc30788610e8e 0xcd406e8aa70ca2 0x93c11882ed15ae 0x93c3288af70a0e)))) (q (q (q (w 0x8c456b833501ba 0x3741d682ed154e 0xbb411883350446 0xc4465440dd95ae) (w 0x2c7c27d4507852a 0xff427f83d50daa 0x1bf421d8a690b42 0x1c3c38a892d1132)) (q (w 0x205c29883710bee 0x203c408881d08be 0x13ec4e880468e2b 0x11c23488aa808f) (w 0x21b44308769185e 0x1c544c8885f0c1e 0xb1c05483ad0452 0xcfc28382d305a2))) (q (q (w 0xbb45538ad701ba 0x1c3c1198ac48e2b 0x11c2fb88bb07aa 0x1154114853106e2) (w 0x2074591845f102e 0x18e2119c80f1022 0xf545f8870f082e 0x8a423480470bee)) (q (w 0x1d1c3b48c2f10fe 0x21b43e888610fa6 0x16cc307884f10f2 0xcfc16982d1058e) (w 0x96c119885f19d6 0xb4416380a90e2a 0x37419f850705a6 0x32941768aa715ae))))) (q (q (q (q (w 0xbb406e833f0a0e 0x8ac61e404795ae 0x11e54c804681bb 0x219c65b8273139d) (w 0x131448b423390a6 0xf144e1873a88ab 0x214c4338a25113e 0xfdc2e3899c88bf)) (q (w 0x310427c891d136a 0x14dc24584c5061e 0xa5c22f8a791136 0xcfc12781db1232) (w 0x6ac0d682d10ca2 0x11c1768aa70152 0x8c422a8282861f 0x141e26284f888bf))) (q (q (w 0x287c28a85e10cda 0x8cc22f82730362 0x11c17680a9067a 0x2492119c30f0462) (w 0x254c2b5445f898a 0x1f342e586250dea 0x32dc22f87c90f7e 0xc3c119831f05e2)) (q (w 0x11c17686350152 0x258a023c6350b1a 0x2042119c1bd0b2a 0x2d8a176c80f08c6) (w 0xbc62ca820718d2 0x11c187cabf0035 0x1c562318b5e8cdb 0x1f363c0816b0f45)))) (q (q (q (w 0x250242fc5950acd 0x2b0c3b148ab863a 0x250630688849233 0x1df24a9c60d1115) (w 0x5cc00a496382d6 0x25d407e8a3b18a6 0xb0c17d82fd0526 0x20fc32881db057e)) (q (w 0xcec507831313aa 0x25d619f866d0a0a 0x128c1d089e509ed 0x89c518856b069a) (w 0x337441f81af0436 0xb44054866d0a0a 0x195c19e44a392ea 0x128e4ba82d10946))) (q (q (w 0x1fb4648872d0335 0x33ac38e8ca918fa 0x128e33684a3052a 0x74c0188a9d13a9) (w 0xb4c07c82c303b6 0x311414a8abf067e 0x128e33684a305a6 0x195e55181db1245)) (q (w 0x244a38ec4a3053d 0x142c2cd47ed8946 0x22540c985f30b42 0x7f412441938a62) (w 0x24c15d89e68a17 0x2054408840d0fc6 0x11dc1f047e399d6 0x24c4f28a7487c3)))))) (q (q (q (q (q (w 0x183c3f1483f881a 0x19b43f687e38c6a 0x1fb6251871d0152 0x21e443683e1107d) (w 0x1c7467580a90fda 0x5cc39843e18cda 0x1d4c591879304f2 0x2a723f6c33f0c1e)) (q (w 0x76c0e98cb70062 0x1fb444ac0f90586 0x1fb6054833f141e 0x1fb433680a90fc5) (w 0x128c38e8abf0cda 0x1da40b987468947 0x1f4c44a82790fc7 0x2a419f8a0f0f56))) (q (q (w 0x1d1c0b987aa8fdb 0xb4440f876916a2 0x128c43c87ed05a6 0x19b41f0871d157e) (w 0xb4457f43e1954e 0x19b620684ac8947 0x1c763b2816b0f09 0x25945f889e513f5)) (q (w 0x2a641f043e787ce 0xcec1688af287c3 0x18d23f6c3e1062a 0x2afc1f087ed0196) (w 0x1fb616889148197 0x17943f68657067d 0x29022f2c0cb07c2 0x172a32bc40d098a)))) (q (q (q (w 0x18b462a85130f7e 0x2a3432b464f8c9e 0x32f232bc40d098a 0x1e7465b875d04f2) (w 0x225419d83210cae 0xcfc31a8a0f0152 0x6c02383e10bca 0x5fc39447ed8196)) (q (w 0x19de33b8a3b0ed6 0x32dc3ae82731979 0x195c023481f8f3a 0x6c45f848958036) (w 0x18c427c8b250cde 0x5ac5db497589b6 0x19dc139874d058a 0x207c4ba88949323))) (q (q (w 0xcf432785150bc2 0xb4416986350152 0xf8406585e50fda 0xc7c32b8cb68c9f) (w 0x1fb4168864f0642 0x2a402385e50c6a 0x11e06583e10036 0x198c36f8463196d)) (q (w 0x179630888188197 0x220c42d846310cd 0x118c69682ec8c9f 0xcfa176cad3110e) (w 0x2afc023465784ce 0xc8457a40479532 0xc7c67846df89b6 0x11e55380468fdb))))) (q (q (q (q (w 0x258240fc08919f9 0xbfc610488781f6 0x20240c78752912b 0x25d6023889492c3) (w 0x82c57e8b93012d 0x25e282813d074e 0x24ce4c389331639 0x24ca04bc0970a35)) (q (w 0x25d404b851b81e2 0x24ce0be87a4812f 0x312204bcabf012d 0x165428d872d0342) (w 0x25e4ba80970c6a 0x1a5c28dc17d00bd 0x3204bc047012e 0x324bac3070632))) (q (q (w 0x67a4bac97503fe 0xc6c182829306de 0x1e540b8877506df 0x4c401949879046) (w 0xce3ca81710eea 0x261e04b8047130e 0xc1c18282930339 0x1dac3cc836e936f)) (q (w 0x261c0be8189012e 0x270e09a876a86df 0x270c3b581310d45 0x261c0c4817d06de) (w 0x24ce499882e86df 0x2d124c3c6111061 0x5c43ba89c389a2 0x270c3b549cf8f2a)))) (q (q (q (w 0x11c4e7818902fa 0x2fd45dd49c3812e 0x20ac01f804109ba 0xc8c0aa44dd9046) (w 0x46c16b801100da 0x5c43ba80d509ba 0x225446d879501e2 0x13a4023882b0f76)) (q (w 0x46a26ec9c3012e 0x13443f049cf81aa 0x5f4351876b0b12 0x25c4e184dd0312) (w 0x4dc3ba409786de 0x1e521b7c79502e2 0x1eec099832f865e 0x4dc3b5436f86de))) (q (q (w 0x1a8c099876a89bb 0xdbc0c4817d09ba 0x18d204bc047012e 0x155c318436f8aba) (w 0x141415e8c8c89bb 0x274601f800c9387 0x279e2ca8209148d 0x1daa07dc0fb16f5)) (q (w 0xcbe197818902fa 0x1e8a4fdc4d1095d 0x1a8a512c82d02fa 0xcc0988a3b82fa) (w 0x28ec3dd4033865e 0x207e2ca881e9477 0xda2520c17d0f51 0x7d465a47cb8f96))))))) (q (q (q (q (w 0x29ac4db41f58e1a 0x291e0688a9e936f 0xcae5d4860f0655 0x33e06680cf0ba1) (w 0x17a535ca99012d 0x10a453a4a79810a 0x6440c78724951b 0x2a7e0be8bba953b)) (q (w 0xce19781350065 0x1cca4c3c9871011 0x2b0e2ce8775030e 0x2b16100858115f9) (w 0xcca56bc35d1a51 0x1a6c37b870f0c3e 0x3230fc6ed1132 0x2e6a0fdcb9f03f6))) (q (q (w 0x113a579c00b027a 0xec257ac34f0696 0xfda1dcc3630772 0x4f425849899312) (w 0x103c4e043a38746 0x2bfe1d384ac95ef 0x11e44f283bf1615 0x39634780e4962f)) (q (w 0x24a323cc650c8d 0x249437c89e5081a 0xb944c2468f88e2 0x4c5ba4b1d835a) (w 0x47258fc351069e 0x87457e4b2381b2 0x6043b94b2d933a 0x9c22b4b338ea6)))) (q (w 0x183c41a4b358056 0x5e40b78726968b 0x1d7465e879c8e4f 0x18ec65b46718ce2) (w 0x1d540b5879496ab 0xb5f8eea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(12,123160269013145),(13,1425454),(14,132506990543024),(15,117660227911766),(17,106115422855313),(25,864793943195304033),(33,7822338328240803946633),(35,136354341593271),(36,125356205236392),(37,8707881138914925691054),(39,4381530368342877960578152063369350),(41,16309346334),(44,1071953480082833547),(47,16912957470),(48,133605092581515),(49,1139543209829400749),(50,139104395854000),(52,7121222421509420777611),(62,8966189603542111928454),(64,130855441146029),(67,869297544769175725),(72,11678122127),(73,15101214925),(75,74962256289212361784475745),(84,12953509985),(87,837755299107913759),(88,1071980968813109418),(90,56831271426894235268499945912483201058),(93,111229957072649543863828577),(94,75264524673627466696597649),(101,9150593984535756865625),(103,133605830647955),(105,63475173277808086433841299),(110,76171182144864037201485994),(111,963870386016215063),(114,963870386016411671),(116,116010960470195),(119,8892357580805304238225),(125,8486502191233452105862),(129,138553498271803),(131,132504104575133),(132,6494033123002691993736),(138,851283145185796126),(144,1080969473886650465),(148,72846562277375322143342768),(150,76473708765682324488077465),(151,1085470326144606353),(159,914332989407846546),(163,14832328853),(179,76472970819354883301900482),(201,511845831598309714870363812961930837426223),(203,282270278373146871828672757766),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,1121502422637977753),(210,1121530462734917785),(211,873791246241448070),(212,873793445264703622),(216,13087637672),(218,8523269561548874842287),(231,106115422879901),(232,67404772608979124358602918),(233,1035923583082487942),(234,1035927981128999046),(235,76473745663680668939780273),(249,1099011914909302966),(250,76473708765689471380701358),(251,91284893901607603404111910),(253,71939498851658994075943051),(262,837765199746654346),(265,1612380482799722566),(267,1139540463063752892),(268,1121523314298642585),(274,125904551157791),(279,623997043402050974995499638963),(281,842273747444818089),(282,1139514620849135674),(296,123709957996701),(297,72846377841457033391915177),(298,133605830877331),(302,1080969473349263407),(303,123709958037712),(320,1121497474298904744),(322,9150404810261393842233),(323,31435871654542306642878486),(326,8929061902373466005673),(327,75264044999740254395662530),(328,11289920815357093109778),(333,102266796662930),(334,133053122240658),(335,16913416378),(337,7969952807728763314312),(338,1139534415682797776),(339,1121498023584800798),(340,963872585375948886),(342,1139528365952344150),(343,1139543762806513837),(345,7674552679528794251400),(348,589316285113278448538756702378),(354,94569275555868),(356,105565599457344),(371,1116998273120780461),(372,1116998823077920920),(374,9150675054829426393177),(375,6789163011584847675537),(376,9298239980426826743983),(380,1292558934397468686),(383,105563317608479),(391,1818670),(405,1135033562417520711),(407,12886179937),(419,188030850195478),(425,9335169527061702738093),(426,105565599539264),(438,7121199903511149682712),(439,15235530955),(441,130845172359183),(444,1400667318371532822),(446,8486511180284925698087),(447,117661167575174),(448,126457260597382),(449,126458200121478),(452,68916963067816319242567830),(461,65289669010057027776749704),(463,181424519471114),(465,999920077314154635),(470,138550948757672),(471,1616854395612930118),(472,8929224051753341321418),(476,8929291606847666176205),(477,7674768884196946591880),(482,1008885488952279121),(485,138553498763388),(491,15033663632),(492,1008906933858443360),(494,1026921882392559784),(496,1135043460438958263),(497,911198826484284074084033347601),(499,68917073752784361059696785),(500,13208332681419566800943),(501,10470162529),(508,131956429430928),(509,123709890822174),(511,123709958062237),(512,1121529912039489715),(513,1522279351851835410),(515,9187347846252058771629),(516,999917329071677587),(520,1121502422369714342),(522,1089988771796639890),(527,102258474082319),(545,132506319167658),(546,1071952929924194439),(549,14564253847),(550,1121530463808970968),(554,139103321989293),(558,10201342017),(559,16980418785),(560,797229503222652959),(563,9335174024610325127337),(565,8781677105915404533902),(566,131952939434096),(567,9298275989428407902297),(569,133605160050823),(584,1117015867454570701),(587,9150593986187239162008),(590,133056008208589),(593,8929264569304701395113),(595,10470228065),(605,8523413698179507732623),(606,8781668103664690380938),(607,1139543212379611305),(613,1026942224498704541),(617,1139540463198052540),(619,9335079445721964413122),(622,1139535515060101308),(629,9335174029561080512725),(632,67707520608741791831752735),(640,23757471843),(642,16242229475),(643,139103322226896),(644,1049431081818857606),(645,1071953480082890894),(646,131951059804241),(653,138550948143169),(657,1139547611231264925),(658,71939609680754869359984774),(666,138548129792097),(667,100616656593031),(669,133057014612080),(675,139104060145821),(677,1080992019110232232),(678,74962293209714411527602344),(679,1117024664621220008),(680,15906660574),(682,1139547611231699126),(687,138550948143129),(696,1288055334031802390),(697,869294795520090166),(698,9039931532844889342146),(701,1080990361923018823),(707,138550948593688),(708,16241868830),(709,1135039063399170220),(718,85771571437633),(721,9334921799391759401128),(722,139104932995265),(723,94569275457552),(725,1135030263682064480),(730,13208395741161340067878),(731,8523395679932774531207),(746,8929066404872709161106),(747,85772108693601),(749,133606166577325),(754,131953878524016),(755,136355885498580),(756,1121528812863299737),(757,138555110105300),(764,9187550532425552830630),(773,1121520015226888345),(780,8191327264457543041159),(781,1026944423119003802),(782,9335147008512400974026),(783,888878731603387024313852297264),(784,133053390454808),(785,1121523865061171383),(788,76171513983568989845381297),(795,16912375838),(796,8376917447770183825685918350065698),(797,774711504548929567),(798,2312442300355490579888528234397714),(799,14942159955973048975366),(800,15089733908562725388294),(801,75264635291046463315312792),(802,1508763056686546982),(803,5111783787408652626005326196048072),(804,3514655),(805,133052451061885),(806,9298167940976341516444),(807,9150666047630171045977),(808,106115154387089),(809,8892402627796626907281),(810,8781438404139701903502),(811,106115221545129),(812,136902151053457),(813,76171514204247570341306537),(814,1121515066820493479),(815,3547423),(816,3252579),(817,117659288272982),(818,68917073752784360993030338),(819,1139547611231617208),(820,8781492448434943303822),(822,1094496770007425226),(823,8855504605810728960144),(824,15033630864),(827,10470228112),(829,34155991687194967395319822),(830,72846193360510996046315714),(831,138553499009120),(833,9298240007917235052746),(834,103366643802269),(835,299601136580997818180438376462),(838,3547447),(839,626472621581244270506550034626),(840,13872496542762075086873),(841,80273610948675),(843,138551351525440),(844,828760749270958200),(845,3547457),(846,999917878962176135),(847,869297544769151121),(848,3318099),(849,80273610948638),(850,133604756594787),(851,75264561522086766211317954),(852,826974172487537723501651214402),(854,1035908187906162790),(856,1121528814205984976),(858,76473745632148872733720770),(859,3514703),(861,76473745663674071601479848),(862,1089951383434608754),(864,106115154436265),(865,1139547611231781084),(867,3514711),(869,16175087821),(870,1080944184179867760),(872,309521583996816496009782427728),(873,76171182144857988411244731),(874,9298276039463033012434),(875,869297544366366874),(876,8412728729038313152706),(877,8412715207792929251482),(878,702641815480746012),(879,76473708765680675019301021),(880,132506319282349),(882,73752592536779443454320793),(883,1139544312227045589),(884,134702188167317),(887,138548666589208),(888,102816082608270),(890,136355885326525),(892,626472622208469602207538938050),(894,3481969),(895,1026940026280878283),(896,134706416558269),(897,133605160050886),(898,3416435),(899,138554706690072),(900,5132066197314019215469570044534936),(901,9335169526510806311126),(902,9335137993064527020204),(904,13909353994966253887562),(905,136902151209143),(906,127243907148985244444270679),(909,13208337187767973240879),(910,1089956881932107807),(911,1026942225639629000),(912,1544791853705740358),(913,133605092835482),(915,85771571175455),(917,9334921798839721664636),(918,133603213631627),(934,94569275523096),(950,299616552525258930575983132742),(951,1121529913046376658),(966,27112915043),(967,134704335896755),(982,8781474434036165386382),(983,1949911),(984,134156727894231),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(990,995412625906122888),(991,125356339462312),(992,138550009200755),(993,8892402621749313249456),(995,8265010632117260648494),(996,125355869692072),(997,42041866001038708603197611320584765634),(998,126454307012633),(999,106114684657821),(1001,138550009200764),(1002,9335137994166119268546),(1003,8965959893569615552647),(1004,999914579554394259),(1006,1094477525197996179),(1007,8929246551057766998185),(1008,1094496770006950035),(1009,1134990678645768223),(1010,13577348635934461657136),(1011,8412715216039937900698),(1012,626472924513747514806054297794),(1014,139101174341777),(1015,2810159),(1020,7969817691493336531089),(1022,16913031227),(1037,7121240444704224657556),(1039,96768768483467),(1044,869295894763380881),(1055,601708380740051384366454603970),(1066,8412584596254762442891),(1068,15369650290),(1070,9298280542513307066551),(1071,129757540114602),(1079,126455381295206),(1091,999917878961954963),(1092,138555109621880),(1094,869296444452053046),(1095,8264925050529462878257),(1096,1639378441399271468),(1097,1504264404458881094),(1098,12886147169),(1099,1026942225639678146),(1100,3383655),(1101,8302034751046783672473),(1102,31435871654537908059422734),(1103,9150621011627119288416),(1104,3088695),(1105,783720353071489158),(1106,3449209),(1107,133052451061874),(1108,9187568552321285021865),(1109,106114617548957),(1110,133606233923782),(1111,8412692696941886718105),(1112,3383599),(1113,36574286124867380446887992),(1114,13872496542763753201752),(1115,3088719),(1116,1896081971361808440),(1117,36573843430029008950460454),(1118,1090000867028189339),(1119,1080943081916342302),(1120,3481959),(1121,138552827338838),(1122,614090803816416130059610947782),(1123,1103514963975757970),(1124,3023183),(1125,11142297321521979711530),(1126,4888650044064862661540323073261762),(1127,1661854653933207566),(1128,125355869667495),(1129,94012136865822),(1130,828762947153240211),(1131,15973843139),(1132,68916963040788673358667911),(1133,15033958544),(1134,8965991420966902775942),(1135,11437526296992653131814),(1136,3023207),(1137,139104596893867),(1138,995401079087431744),(1139,139104396050640),(1140,1071983720075436198),(1141,1026944424864137370),(1142,1121523864993988761),(1143,1139547611231568050),(1144,1139543212849643722),(1145,851266649557827642),(1146,1139513522008596634),(1147,963850593868234838),(1148,6752269523437428572296),(1149,3514721),(1150,3481935),(1151,132504104665257),(1152,1085491220154351817),(1153,131955691233424),(1154,3449143),(1155,1139543211641364653),(1156,9335065917326600863884),(1157,76473745663680668939780263),(1158,86322065752122),(1159,1134987379708313724),(1160,1008886590141939808),(1161,1135013221453201564),(1162,133053390618792),(1163,139102986444973),(1164,131951865561200),(1165,107214867234971),(1166,14899970243),(1167,3383607),(1168,36574286156372784414244886),(1169,73148498426729669506482344),(1170,16980418780),(1171,9335065930524431892674),(1172,3449175),(1173,2810143),(1174,3383639),(1175,3088727),(1176,2547999),(1177,131954281152609),(1178,1292563332980850710),(1179,131947905556510),(1180,3547439),(1181,3247018815225808371782),(1182,1508754259519782934),(1183,529896368500471543287483908110),(1184,138554572169328),(1185,139101174358189),(1186,133606166577322),(1187,1139536064882999490),(1188,29319845722928921377816598),(1189,9150593972441799458873),(1190,16979959965),(1191,2941271),(1192,16980418748),(1193,138555109081203),(1194,1085495068646342861),(1195,15973753047),(1196,12617998475),(1197,869297544769192109),(1198,16309330098),(1199,1139516821147631770),(1200,864793393237860410),(1201,1008892084880662553),(1202,122060220686486),(1203,1026926830262050961),(1204,133606502359210),(1205,3383631),(1206,1094502268303753416),(1207,1139547611231748312),(1208,1085491220154228889),(1209,1040432130981970062),(1210,9335079424827686338699),(1211,13208413754460270542886),(1212,13577312604388260847663),(1213,923324245609709708),(1214,16309330130),(1215,8781492448984833335435),(1216,74962293218737005958398120),(1217,1035930179346415643),(1218,16711983288),(1219,133053793386560),(1220,76171514204273410609610896),(1221,138554908754137),(1222,130855441244333),(1223,9335174016363987919017),(1224,869292046137131160),(1225,1116994424628682904),(1226,70428415494743934782554306),(1227,8191327264458348740758),(1228,16624574905800796888285198),(1229,76171514204273412018733223),(1230,9335070427526318096539),(1231,13872496542762679066649),(1232,599230082293161386320573096075),(1233,119307481817234),(1234,13208332681418425950255),(1235,130857051578507),(1236,130857051480203),(1237,130307430113448),(1238,34155991790804699544371238),(1239,1094496769671291015),(1240,123157785501792),(1241,864757652734271518),(1242,76472970805837486410498242),(1243,58639839069354977142194310),(1244,999917328333758611),(1245,136355885498585),(1246,139102985822317),(1247,15101173914),(1248,999920077649698963),(1249,599232499148658434945938808971),(1250,7121204400513036157064),(1251,62870599741574576577020040),(1252,105557411618831),(1253,139104396050608),(1254,14899765402),(1255,6789108968389319221384),(1256,8412490000869834711177),(1257,1139544860908855483),(1258,1135040162038292663),(1259,589315680244481718209662271626),(1260,1080969470195408960),(1261,3449191),(1262,68917073752780512433815705),(1263,8412710712439907877058),(1264,1139516821147566234),(1265,9039931536143424225474),(1266,8412728726839155589314),(1267,15168037003),(1268,106115422896285),(1269,9187505493132019597506),(1270,12483190814),(1271,1026944424931295426),(1272,1121515066820534441),(1273,122059885076619),(1274,1013431975707648145),(1275,133053390389264),(1276,133056343523430),(1277,1139532765609566362),(1278,8892357587952331268290),(1279,1094477526070509718),(1280,123709958062285),(1281,9150598492536249622680),(1282,136905573728361),(1283,1013431976446304413),(1284,1094477526070542490),(1285,106115490046121),(1286,869297544030929050),(1287,12953518253),(1288,123709958095049),(1289,12323339334091656667223),(1290,1121530462131003561),(1291,8929021365024385925136),(1292,9298253519815964197066),(1293,139103120760986),(1294,102264782872600),(1295,139104597319868),(1296,136905573990569),(1297,8154384215269987958920),(1298,126456722931809),(1299,122059885224090),(1300,851278746333962378),(1301,1094498968359362743),(1302,1013431976714674321),(1303,134156727935186),(1304,106115422855322),(1305,1022428728394137754),(1306,31133049948863736691679246),(1307,8412728726838417309849),(1308,66498926812511039862808716),(1309,864771402066083937),(1310,139104194674893),(1311,1099011914909311159),(1312,136347495702593),(1313,1121502422705299632),(1314,71939646596776408078729384),(1315,116010826260627),(1316,138550948528144),(1317,139104530301141),(1318,134156727894211),(1319,1094477526070411403),(1320,1657386792527921249),(1321,74961702850856957110714520),(1322,7626800096939443895885715120914528),(1323,76473561164708137047490754),(1324,106115221495953),(1325,1139540462862344379),(1326,9187505488733838868674),(1327,1035925232752582790),(1328,139101174431901),(1329,837765199746654363),(1330,999914579554689163),(1331,106115422945437),(1332,13208413754460270772294),(1333,9150621010532305518689),(1334,106114684625033),(1335,71939425118740739381379227),(1336,12322934004627232448586),(1337,1139516820946280621),(1338,69521425955105635693035714),(1339,15906619595),(1340,138550947733519),(1341,1139543211641249949),(1342,128106058088617),(1343,9150548933144977547322),(1344,4169450606599229489222),(1345,102266125484147),(1346,109413756493959),(1347,1121523865061089449),(1348,8486331036855090659496),(1349,9187505488733100589209),(1350,569519521608692809984382664898),(1351,8302034749397180588172),(1352,70424098443158198967468102),(1353,1540287703315832914),(1354,136902151110809),(1355,1067476821644869837),(1356,1974494),(1357,72846193360510996046168217),(1358,83572548182081),(1359,864785697730207775),(1360,9187550532427432263849),(1361,1089973376754573478),(1362,1040428282691272873),(1363,1892574),(1364,11437373169657520209951),(1365,119989577382464785461379138),(1366,138548935098393),(1367,599231896087876840161552285908),(1368,1139543761531543739),(1369,846779545893945483),(1370,102816284008602),(1371,9187577558973266985127),(1372,68917073752787658587971729),(1373,1139541562374045869),(1374,1974497),(1375,1818799),(1376,1892577),(1377,105563586429025),(1378,1089983823323029677),(1379,4169450606598088638534),(1380,66498631687124958158471313),(1381,8412728729586524954769),(1382,1139531666299707580),(1383,1892567),(1384,73450766964290802591301826),(1385,133055940870240),(1386,71938244396500788295458962),(1387,9335151504965538259138),(1388,102266796220470),(1389,941344690761965702),(1390,15101296856),(1391,76472970796831386533118140),(1392,1121523865061171353),(1393,123615100291544634567647238),(1394,8855306451275415355536),(1395,8412728729037172129949),(1396,132504104689837),(1397,122060555247643),(1398,100067102228534),(1399,122060555313227),(1400,9335169527061367496926),(1401,8929224048454000926859),(1402,122060287959235),(1403,999920077985243283),(1404,1139540462862344349),(1405,1139547061408456877),(1406,133056746307754),(1407,122060556353675),(1408,1089974476467519658),(1409,1135030261869674527),(1410,8597155617034575487126),(1411,9334921799391759401113),(1412,12322934004626560786446),(1413,9335169527061367455961),(1414,139101174366365),(1415,8892402627248079315142),(1416,1085498367919333575),(1417,1085498367919333552),(1418,2908499),(1419,5132048861619960485089967471206594),(1420,73450582312183234219262006),(1421,133606502359242),(1422,1121522214183026840),(1423,133603750527158),(1424,1139540462862295197),(1425,65289816381322892860866696),(1426,139102986281117),(1427,1121523315305275561),(1428,1067477921022230682),(1429,8781442908838773792903),(1430,626470808598370233184220061851),(1431,1504383700329660486),(1432,9335151504963860447420),(1433,837755302798958650),(1434,999917878961627271),(1435,9187451419145870164113),(1436,76473450466229296280797378),(1437,851282595832750218),(1438,1094492920508293259),(1439,133606166700245),(1440,122060556288147),(1441,8781695141208057569449),(1442,138551350526011),(1443,122060556165259),(1444,869298643206905886),(1445,106114684625049),(1446,1121528813870317752),(1447,106114214731921),(1448,106114483200145),(1449,139104597278893),(1450,1008900885806448671),(1451,1094478076094898330),(1452,1094478076094660755),(1453,7121294492848293650486),(1454,36574175471422335722389542),(1455,105563586494528),(1456,9335169526511208620205),(1458,1139532765811146906),(1459,76472970805837486276231322),(1460,5111783787408652626005325860470984),(1461,75264044999740253590274205),(1464,6899906535768877908119),(1465,873796744135131270),(1466,8966135548799832473746),(1467,8486502191235264069775),(1468,8486502191235264069766),(1470,133605831139506),(1471,8966135551548611543186),(1473,4827778044966371080751617538080902),(1475,15369437304),(1477,1049460773398061206),(1479,8892348568106947690634),(1481,1017935575335125146),(1482,1135039063399170237),(1483,1071983720074961031),(1486,1089992620221554834),(1487,8781677105915538825358),(1488,132507124932784),(1490,9187564047075276095689),(1491,15369765056),(1492,1135033558256771143),(1493,9664061455),(1494,1504258906229702670),(1495,1657386792259026961),(1496,8781677096569555746984),(1497,1121502422503882782),(1498,126449676247070),(1499,11544100894),(1501,105564660367424),(1502,1135043461848514738),(1503,1085464278964977830),(1504,102816283992218),(1505,999910180568653971),(1506,8781690634858845749382),(1507,1094505566838505638),(1508,1035945574924869696),(1509,1094505566905884838),(1510,1071958427885191337),(1511,7969898747490334834823),(1512,1071952930192801934),(1513,1139541562776576173),(1514,139103388950701),(1515,1035929631335964806),(1516,8302034744999134077076),(1518,127558852591782),(1519,1139547611231781052),(1520,53199082445646305766228104),(1521,7674638261116592070798),(1522,8781483441785578791054),(1523,1071980969685639343),(1524,29319845718421472788291606),(1525,136902151110825),(1526,71937986142083754751041566),(1527,788210208870621214),(1528,8412728724089973784721),(1530,9335043388333347782801),(1531,15503081502),(1532,132503030849566),(1535,132506319184045),(1536,122060555919499),(1537,111225640025577860217970735),(1538,132503030603806),(1540,1139516821147680944),(1541,1121528814205984944),(1542,999920077649698973),(1544,133606166700233),(1545,9335174003719671251113),(1549,9187550532427431927977),(1550,1071984816164249742),(1553,1121522216330772632),(1555,58639839069350577686372486),(1556,15503966383),(1557,74962256325246109491724454),(1558,12322934004627232448526),(1559,9298276032309361516649),(1562,133053390700598),(1564,1117019159009239070),(1565,869295894427836446),(1567,9150675058121249792105),(1568,123709823729818),(1569,9187564022332975931565),(1571,8892402627797902033067),(1574,596759038360658491652330012787),(1575,139104060448956),(1576,68917073748281861346967709),(1578,15235121320),(1580,1026915284316119174),(1581,869297544769167533),(1582,138554908754131),(1583,1089950282312196177),(1584,869298094524981417),(1585,1121502422705234089),(1587,873801694353686703),(1588,1135039063466205371),(1590,999920077112828061),(1596,1026926829926490257),(1597,1094478076094898346),(1599,8412544060559849742471),(1600,1139547061408858300),(1602,136903225057464),(1603,75263934283242612441890950),(1604,9187491977930661314694),(1605,124258371362986),(1607,9298240007917234692266),(1611,106115221495975),(1614,71938244446040934288015515),(1616,1135044011537268920),(1617,824254950418882710),(1618,138554572750960),(1621,1139547611231748280),(1622,8117490716677812420753),(1623,1139547609419653304),(1626,139104396001450),(1627,123156846411872),(1629,1139544861982597307),(1632,2744631),(1634,1094500068206264470),(1635,133606300901577),(1636,133605092892873),(1637,1504242962169978911),(1638,16913031354),(1639,11437373169657520111647),(1641,123151745146895),(1645,7932973744041330139274),(1648,139104597016733),(1649,16711983320),(1650,8302030247994227081244),(1652,106115489980561),(1653,138555110088899),(1655,9150688561780017922200),(1656,106115489964177),(1658,139100771704989),(1659,614090803816416128956676489358),(1660,123617129618052973334986786),(1661,1094496770007195795),(1663,8781690634858845749391),(1664,1504313883556061254),(1665,134156727500947),(1667,1121530463808970936),(1668,1121530462734844057),(1669,1121529913381609641),(1670,132507124736170),(1671,564568668182813989403616321681),(1672,68917073752784909808935057),(1673,68917073752772812697968785),(1674,999916770792316959),(1678,68917073752784911017197713),(1680,68917073752787109503582361),(1683,64684246671374755394920582),(1687,133055269781590),(1688,123709823795354),(1692,68917073752787108832157841),(1693,1139547611231649980),(1699,123159664312385),(1703,1139547611231740086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208a3a4c1750e91 0x62c39d4b6382ea 0x18d254eca9d0eba 0xef43e14b6d8032) (w 0x2a1a3e1c3b70102 0xfb427d4b6f8a8a 0xb340db82b496f7 0xb7c4f88bea836f)) (q (w 0x27c65a787d2859b 0x5bc3a44b8196a2 0x195e16e86568e93 0x23625c2c8ab18aa) (w 0xef42d448d986ee 0x1df40b7879c9713 0x4725c6c32f104e 0x1f2a5c8c0d501e6))) (q (q (w 0x3f430c47cb8b1a 0x2e6612c83328c33 0x1e8a5cdc16d0029 0x33a43384ba394d2) (w 0x2f6e23b84d69773 0x48627783db0241 0x1d243a581810ed5 0x5bc41a474996be)) (q (w 0x29f42d84b5f8f12 0x6e4397454d8a9a 0x7042fc4a7d8e7e 0x165c60d45f98b2e) (w 0x2fee0bc87a297e7 0x1f0a546c4231519 0x233c5d747c38b1a 0xf7c03d867a919f)))) (q (q (q (w 0x2ff6417873304ba 0x301e3b581850e51 0x1e42520ca4110d5 0x75a607c7fb02fa) (w 0x315435d4c1583c6 0x16342a285a88d77 0x2d5c02e8c7a982f 0x301e3938c0696af)) (q (w 0x6f454381e700b1 0x293260cc633001a 0x3943c84a4d86a2 0x1c8421d40df81be) (w 0x1c860dc899881cb 0x2732495c92b0881 0xa40ea491b9236 0x31fc00881009837))) (q (q (w 0x26143df82c10822 0x307e16a8c431152 0x18a2226cc5d0899 0x150c2ba4c21862a) (w 0xf422bac6090c0a 0xed41f94c25810a 0x4f45b882429863 0x2e2c2a54b71840a)) (q (w 0x576116815c9717 0x40207dc4e701f5 0x1e9a116c0030016 0x27144534c3382fa) (w 0xa7a4e2c31d0292 0x9e44534c378642 0x310e16e88a6987b 0x312661e8c45867e))))) (q (q (q (q (w 0x3122625ca59114d 0xfc4534c4996a2 0x31243c24c538236 0x1e9c0bd81710e86) (w 0x2b2619cc331062 0x1e9a624c11d112e 0x30ce619876502ee 0x29262bc313053d)) (q (w 0x57a0a5c4f30296 0x52a279c4f90142 0xcf20a5cae7072e 0x13e45f8842d09e6) (w 0x212461988691a22 0x7a445344f390e6 0x34440a584f3138a 0x21cc4248c3310d2))) (q (q (w 0x10b461b81588297 0x344427c8bf11592 0x30cc43488731092 0x11c4c9814b098e) (w 0x21a44fa8d1113d6 0x52e43988491866 0x54e05681530679 0x13ce619825110d1)) (q (w 0x10b44848c57151d 0x52c2798bf10136 0x21a443988491a22 0x303414f414b9866) (w 0x2fc444b842114c2 0x212461988691a22 0x30f40a9442d90e6 0x10b452984f9072e)))) (q (q (q (w 0x27944f5814b1052 0x212443989f51a22 0x1e9a0a5cc3310d2 0x1d940a5874302e6) (w 0x52c38e87a68297 0x54e4f784f88297 0xa7a216c31f053d 0x5b43c28a670dbe)) (q (w 0x9e444d8743091a 0x21a419f87a70296 0xcec11188a71866 0x5b43c244f3867e) (w 0xcd41398bd90e86 0x21244398a371886 0x52c08b8c3310d2 0x1d0c6248d388dbf))) (q (q (w 0x8a418e878502da 0x45c08c86df067a 0x30cc434884910e6 0x52c2798c430f4e) (w 0x10b6188842c8233 0x1d0c0b684c70f09 0x10b419e86df84e6 0x13cc621811909ee)) (q (w 0x1e9c0a58c3310d2 0x310c36f87a68233 0x21a408c811109ee 0xcf208cc14b1866) (w 0x52c6218119085a 0xefc57e411989e6 0x5bc68987848297 0x21a442488730f4e)))))) (q (q (q (q (q (w 0x10b608c88311866 0x10b43a181790f4d 0x1e9a216c1191062 0x20c4216876502ea) (w 0xe8452e41198232 0x15f45968630885b 0x12b4258840506d2 0x21cc424894709ce)) (q (w 0x63c00c876489e7 0xf8630583e08dbf 0x5f43c28b0d1061 0x88c10b460b82e2) (w 0x85e319857f0102 0x19a236fc6df10d1 0x5cc3aa489b8112 0x271646483ce9213))) (q (q (w 0x5a2547c1c90a59 0x14f43e5492b9256 0xd741b183e512aa 0x94e1298b388f97) (w 0x255611182290159 0x2e0a3f7c7ef0881 0x1f22564c00d000e 0x2141874b0d85c6)) (q (w 0x2e0e26d84f6965b 0x20e249fcbc9127d 0x24040b34c3395ea 0x24062c688d682cf) (w 0x349a5f2cbe51761 0x7bc0928123005a 0x9f4171803f11da 0x209a016c54516de)))) (q (q (q (w 0x74213ec5d7153a 0x149a2ebc2d9037a 0x18cc61584bb183a 0x19560fe86548977) (w 0xf4a235c63308d5 0x10e635b81690872 0x2c631981fd0161 0x33a2476c2d118c1)) (q (w 0xd40554a9d8626 0x138c1f04b6f8116 0x5c40b588530eb6 0xab43cd877b003e) (w 0x5ac3cd42a98552 0xc4c16e877b0eb6 0x198c13c833d067e 0x32b2154c2a90046))) (q (q (w 0x138c68a42ad89b2 0x351c15488250f36 0xc1a154c2a9104a 0x5ec3cd43e18626) (w 0x214e154873910a6 0x7c1898a3914cd 0x339427c83c1008e 0x215c41c848d146e)) (q (w 0x20941ff814110a6 0xaa439c879b02f2 0x7e42984e310a6 0x7c3bd816d0f35) (w 0x1e6a00fc2a90e72 0x1ce400f875b02e6 0x2b9c54d401f8552 0x3d447c414192e2))))) (q (q (q (q (w 0xb7453342a98076 0x50c013811c8e73 0x50e01a80ad0156 0x124a3adc43101b1) (w 0xb94304477b8032 0x214e271801885cb 0x9261248c1b0489 0xa7242bca8b0ccd)) (q (w 0x122c5bd48f981a2 0x135e69c84d71473 0x2c02467c25b119d 0x306e10d822717be) (w 0x2d3226bc4e309ad 0x173261bcd071316 0x31b261ec9d30942 0x27bc27b4c578742))) (q (q (w 0x103c206829c98c3 0xcec0f1804898cb 0x18443f84c6b867a 0x1a3e23b868e98df) (w 0x4fe256813f095d 0x62638c0e11255 0x1e0c3b1882f153a 0x5c40bb817d0e82)) (q (w 0xa2254ec86702f6 0x81402c824d0112 0x2c9c22585f880b3 0xbfe17f88268513) (w 0x31ce0d585851301 0xb543898629067d 0x7e418882b88c53 0xae63198c5b04c2)))) (q (q (q (w 0x10fc22084190805 0x31d6262829e8833 0x1ca63bc0eb0881 0x2ac0568c7d80a2) (w 0x167e4e2859e98ff 0x31b21ddc3b50775 0x281c1f949c589a2 0x1940f388e69907)) (q (w 0xf6c596859e91cf 0x134448e89b5073a 0x20642b7824f102a 0x1624566859f8aee) (w 0x18c408c861109a2 0x320c27a49b589a2 0x287c269842b0aee 0x13441b189b515a6))) (q (q (w 0x134448e8ade89a7 0x50c31049b5902a 0x16240bd89f702ee 0x320c503890d15a6) (w 0x1344212842b095e 0x151c317857706c6 0x184426889b509a6 0x231440b44258232)) (q (w 0xf6c49d836b06e2 0x288469782ed15a6 0x281c1ce85570aa6 0x12c41fe8421080a) (w 0x206440a84d113f6 0xdc05642ed8aee 0x167c0bd83f313ee 0x134e2bb836309d2))))))) (q (q (q (q (q (q (w 0x2b4c51b81750c41 0x2474255843509a6 0x24341b1881509a2 0x2b4a269c2ed0b12) (w 0x108427b859f82fa 0x5242c484d3095a 0x134431282ed028a 0xbb611a861311e6)) (q (w 0x16240be8af115a5 0xbb435a861311e6 0xd8c40a84d1123a 0xbb608c8611084a) (w 0x7b40f580f70235 0x5d41bd8bdd0c42 0x16540df8a3d0a0a 0xec457e8589041a))) (q (q (w 0x286c1d0890d028a 0x8d417683690afa 0x184c212832311e6 0x184440a84d1123a) (w 0x28442cf42358232 0x134411a858905db 0x464308861311e6 0x179a212c4d10c62)) (q (w 0x2842269c23506be 0x5dc310459f89a2 0x8d42cf8ad30bcf 0x5f4404490d8b12) (w 0xb8c2c4833b136b 0x24542cf8ad3121a 0x8d4592862509a6 0x464308842509a2)))) (q (q (q (w 0xd7446c442599c2 0x109417688f289a7 0x184411a84d10c26 0x13e211ac5890232) (w 0xe5c4ef42ed89b6 0x552212c11b023e 0x193425a459f8262 0x225c094464d8962)) (q (w 0x11e468481008253 0x32840f3823291b3 0x162c02d8afc8467 0xbec1ad836316e6) (w 0x1524604833916d2 0x6ac4548b2703ce 0xaec4c28027052a 0x31e404846238c46))) (q (q (w 0x188c3df808718b6 0x2832048c2bb130a 0x86c63c808d00ae 0x9c3df808718b6) (w 0x278210dc2bb130a 0x31e4451808d00ae 0x2a42d5408d9826 0x2344c588d90b57)) (q (w 0x24410d82bb130a 0x23614a8293004e 0x2341338c090465 0x23615d82950436) (w 0x24614482951385 0x30dc02c8223184d 0x3c0138597036a 0xe54117405980ae))))) (q (q (q (q (w 0xa54650854b06be 0xa0210dc2bb036b 0x16410d8bbf04ca 0xaf415d82950122) (w 0x2f9a02cc08d040a 0x321c3bd408d8b2a 0x139c08040918892 0xa4c271821b8032)) (q (w 0x67c1a681a1011a 0x2a4019422f8526 0x12d442884c51222 0xd3c35e860d123a) (w 0x67c14a822f069a 0x169457240338526 0x21940bb8760845f 0x5d417f42338f46))) (q (q (w 0x2254140c75d0f3a 0xbfe33889670513 0x3d415d898509c6 0x108430246238066) (w 0xbfa35ecc5d082a 0xaec01980f5130a 0x18c42a984ac85ff 0x15244f784ae8aa7)) (q (w 0x1a6442e86bd05fa 0x17b42038c090672 0xaec004898501fa 0xcc31182ff0526) (w 0x2a9c0da46bd852a 0x3d407e8c1f0cb6 0x1af415d82950066 0x231c2a948a38c46)))) (q (q (q (w 0x18d44518a1f098a 0xa5417f86230526 0x1af4610803301fa 0x2b9c4fa828e8aa7) (w 0xda464282a4851f 0x261400489eb09d6 0xed40a546bd893a 0xcc07e849c8297)) (q (w 0x1d22451c2ff052a 0x228c4f58369140e 0x1af465081b50a92 0x3d40048295154e) (w 0xbfc4c2862301fa 0x2a6401985530576 0x1f545a640338c46 0x15dc57e8505074a))) (q (q (w 0x3c14a820b196a 0xbfe15d89850066 0x154e52e8a8b0201 0x14143df81ff0885) (w 0xbfc6508c370a8a 0xcc15d8985052a 0x189c2238a1485ff 0x12c45328975128e)) (q (w 0x26dc273805b00b2 0xcc09e8003001e 0x154c38083a28887 0x1efc0f386090c06) (w 0x26dc2218b710446 0xa4c14a813d09ce 0x2614019800f0006 0xcc00181010576)))))) (q (q (q (q (q (w 0x26da080c01b0526 0xcc0078003027a 0x79c0da43a38036 0x328402c89730486) (w 0xbfc15e82bb052a 0x289a02cc033040a 0xbf4102824d0c66 0xf220dac2bd0066)) (q (w 0x18940da805b00a2 0xfe42a988c70e02 0x79c13486090c06 0x3c0018293052a) (w 0x25d408080f905fe 0xcc15d898505fa 0x6d600d80590746 0x6d42eb89a10485))) (q (q (w 0xa541d182fd12ea 0x261400782bd0526 0x81408080f90576 0x6d600d80590066) (w 0x25d460c854916cd 0xcc00782fd0632 0x231c00d8059130a 0xa5414980f91a12)) (q (w 0x4040da848d0c12 0x299202cc3a30576 0x25640194101888e 0x8164c588d8836b) (w 0x90e44282591069 0x2bca126c4e31a71 0xe541db80910202 0x181430185530852)))) (q (q (q (w 0x261400780030e02 0xc10d8b468123 0x16411881b50122 0xaec14a82930066) (w 0x86e1d28afc8203 0x8143028c5d1a61 0x8c404881010006 0xa4c15d803300b2)) (q (w 0x1660da82fd052a 0x1812048c483195d 0x86c1b4420591b2 0x189464486090a92) (w 0x1644ba8091040a 0x6d417d82fd0202 0xaec1498295130a 0xce019800f0006))) (q (q (w 0x219a02cc0850f45 0x30c2048c50d078a 0x28c46d41018722 0x81614a89d4836b) (w 0x86e14a82d515f5 0x89c63c822f1901 0x6ac14a821b010e 0x81415c8311035e)) (q (w 0x254450587be810f 0x32da043c087062a 0x21c2d542058152 0x86e103885e810f) (w 0xafc4ad8c9707b9 0x28fc325422f810e 0x21e40d6895b0a1e 0x8bc28a85131976))))) (q (q (q (q (w 0xb44102422f810e 0xc441008302840b 0x21e1178087040a 0x2ee2102ca7307b9) (w 0x2544476820505a6 0x8be24c85c8840b 0x99c0de82d103a1 0x189c526822f18aa)) (q (w 0x235c0e84293863e 0x18cc13381bd05a2 0x2ec419a83dc8573 0xa4c48a42bb8c66) (w 0xae418f82bb124a 0x742102c087040a 0x6f4168828d149a 0xc7c31282bb04ce))) (q (q (w 0x6343a641d18a26 0xf7413682d30b4e 0x21220c6c6331762 0x632146c80d0c22) (w 0x8140e888ed0a26 0x636102857f010e 0xb4c19f826d07d5 0x1f1a102c8ab094e)) (q (w 0x81440881ab0c1e 0x24da102c231010e 0xa4e31983d50b5a 0x204415dc31f0205) (w 0x183c4a6886c857b 0x8144768cb685a3 0x74415c8cb685a7 0x814307886d05a6)))) (q (q (q (w 0x21fa0e8c0871022 0xeb215cc8170c1e 0x8143608087031a 0x2a433f418d83a2) (w 0x2a8a102c08703a3 0x119c169c1db182a 0x171c59486c285ff 0x8b438486431452)) (q (w 0xb0c55184490bba 0x263c0c680190822 0x169417f83390642 0x21c2f68b8707ba) (w 0x12a116c20505aa 0x2adc48586250fbe 0x119c17f8339045a 0x6341ee82050b4a))) (q (q (w 0xb542f68b87010e 0x816139833e8097 0x6340d582d515c9 0x9cc15d8338845b) (w 0x21c40882d5045a 0x18c081422d8096 0xb540438811045a 0x1e72025c0a90096)) (q (w 0x258c3ae40638152 0x6440882d10207 0x32dc3288670845b 0x18c00c80a9045a) (w 0x3472031c087031a 0xf7c1e8422d99c6 0x2f145cb8bd08577 0xcfa0e4c1c90b2e)))))))) (q (q (q (q (q (q (q (w 0x38c21f42d184da 0x1c4c18a862885ff 0xcfc1118c58866b 0x88c34c43a38ca2) (w 0x17b43288713067e 0x1a621d2c41105aa 0x1c4a1dbc6510fda 0xe8e16a89850746)) (q (w 0xf1618f82731485 0x1044019c0330585 0x148442e43c985aa 0x27fa1eec2d51336) (w 0x1f5a018c031005e 0xd3c51544438052 0x22d2223c19d0342 0x16442d7444988c6))) (q (q (w 0xd7c2f18b3088cf 0xce01982be8907 0x1862233c54508cd 0xca286c36914ba) (w 0x16d2290c1c305b2 0x48a2a9c8b50a62 0x2c5c55745af9346 0x16d627b85070856)) (q (w 0x10141b480390145 0x26aa01ccb350d3a 0x27ec5c645d78a26 0x189e57583d28c47) (w 0xcda314c32119d1 0x1cca325c27905ba 0x301c3ba879502da 0x1dd627388868d7b)))) (q (q (q (w 0x1722336c4e70cd9 0x164c5e547d78bba 0x21762738af68fbf 0x46207dc00501f5) (w 0x138c28346df8dbe 0x221e2c68d0c8a0f 0x2d0a1b3c3670905 0xd9456b44838b2e)) (q (w 0xee61e183b89147 0x4a2454c9910e91 0x2bd453a41299742 0x236657a8994918f) (w 0x2a32476c3a11339 0x6b412948f386be 0x1f2e1b287ca84a7 0x15d2486c1b11591))) (q (q (w 0x13943324575869e 0x25361118c1a8ccb 0x191a1f3c4e507cd 0x139441f464799c6) (w 0x14a42258a86907f 0x15040e282d90586 0xd9e1ad83668897 0x134a294c3591145)) (q (w 0xd6c47944d386c2 0x1f2e1ac87ca9147 0x1a3a1d2c3a30749 0xb74003468f88f2) (w 0x2fe05f810491e7 0x256618a8c3d0609 0x11a4adc9b30f21 0xf943ea496380c6))))) (q (q (q (q (w 0x141c271891d124a 0x258c271804687cb 0x214285801a808f 0x2ed44bb450b80ea) (w 0x1e6c3d487a50f46 0x8c3f6805e92c7 0x168e18a85a292cf 0xb4e02382d505a5)) (q (w 0xb542a08cab0945 0x234415f44a3808e 0xb542f68b870d32 0x128c1694699808e) (w 0xb5419f869905a7 0x19bc5ef4973808e 0x29cc1e28aa30672 0xf2416a81ab063e))) (q (q (w 0xf244b98339808e 0x24f458443c5808e 0xcfc11186988793 0x1c4e023871305aa) (w 0x183c049885113d5 0x180c3c785ed170e 0xcfc0ed841103ce 0xcd438982cd05aa)) (q (w 0xdc41e4478f808e 0x1cc440b880f00f6 0x112c652878f0793 0xb0c30180db0b86) (w 0x6c22d84790822 0xb340ed865b03ce 0xcfc38986510d82 0x112e02382d5066a)))) (q (q (q (w 0x101e02384070d31 0x194602382d5067d 0xb4c34c8a731245 0x75e02382d503ae) (w 0x76c34c8227189d 0x19440eb8033062a 0x1946023844b05aa 0x2b9219ac335008d)) (q (w 0x11c16a81cd074a 0x112c19a82d30ca2 0xce41db8282874b 0xb542f683a50822) (w 0x112c19a82d3008e 0xa0c53986988507 0x11c16a833505a6 0x128c34c42838896))) (q (q (w 0xa0c5218c09063e 0x11c16a844b0ca2 0x2a44858ad28507 0x1a642518283078a) (w 0xb546048a43063e 0x63455f42d3808e 0x75c0258aa6831b 0x12e1698283008e)) (q (w 0x31ec11388bd14b5 0x76c024869913c2 0xb4c0258033062a 0x11c16a85ed170e) (w 0xb042ae87d88067 0xa5c52382550c6a 0x18c0e1899b1222 0xa0c02382d50066)))))) (q (q (q (q (q (w 0x12c1ec8a888097 0x2a4436804705aa 0x1042025c2830066 0x11c02581c387b2) (w 0xcc14180a910da 0x21b40e180468097 0x70e01982830152 0x75e01982830b55)) (q (w 0x3c433883a3008d 0x73448881d70582 0xb54054804b0386 0xa0c0c68283008e) (w 0xcc14181d08097 0x8f40ed81fa8153 0x17b45c38a5f047e 0x16ac208418d8006))) (q (q (w 0x11c16a833f031a 0x63602580330506 0xcc04383dd0c69 0x101c6108b570506) (w 0x11c0c681c3038a 0x1eaa019c0a90096 0x2a640194047810a 0x19145d6404b80c6)) (q (w 0x2af4025406386e2 0xcac28c40338066 0x2584408404b9132 0x2a62538102810f) (w 0x222c3b4899f100d 0xc4c174410390da 0x120c0f38aa4831b 0x7465f588948387)))) (q (q (q (w 0x7460e88beb0501 0x65a0ebc1fd0491 0x2a743d241978542 0x7ee00c867083b7) (w 0x219c435889f14a9 0x8fe5208832847b 0x220a140c95b0f51 0xa0e401882f0596)) (q (w 0x7ea169c42b0bd5 0x1b0a0fdcb511156 0x207a16acd3b0456 0x18cc595433584c6) (w 0x3cc4e7433984d2 0xe964578b908747 0x340a1dbc895007e 0x2e7425a43c58532))) (q (q (w 0x175c2b643d98962 0xde415b43dd8aca 0x200407587a286f3 0x245416f8324880f) (w 0x6b40d789148823 0x18840bb85888857 0x27ac5458ad30897 0x20c2251c8490856)) (q (w 0x642c4817d0cae 0x18c41d8821d122a 0x13342498ad315fa 0xd8c24e83a10afa) (w 0x128e14f84a306ba 0x1dec55d85f91229 0xd741b183a1099a 0x15762718593053e))))) (q (q (q (q (w 0x13ca2d5ca8b0bcd 0x297423e85050742 0x128c42484e7154e 0x8d2251c42b053e) (w 0x8d614f84d11802 0xec457e857d14b9 0x12b4258842100ba 0x2cec57e44f3874e)) (q (w 0x175e1d0857d0c62 0x10ac54581830c41 0x184411a8773101a 0x13cc2eb45f98946) (w 0x17e456944f3899a 0xa7c55f84f313d6 0x128c308880d0856 0x203421585aa89e7))) (q (q (w 0x2b4c25186110f26 0x27da2d5c4f309c6 0x15741bf833902f6 0x1dec55d8505122a) (w 0xd8c1d084cd147a 0x1e4c56985ab06ba 0x13cc31984e709c6 0x128e14f84a30c22)) (q (w 0x286c02e8abf0bad 0xa7c2be8afd099a 0xac4eb44f38742 0x78c5ee837f0006) (w 0x14142a0860903ba 0x13cc31984e7147a 0x18c457e821d122a 0xd741d0857d099a)))) (q (q (q (w 0xa221bfc4a3053e 0x642f344f385be 0x15062718ad30b12 0x5ec0be8a170c15) (w 0x1dcc1708a608abb 0x18842ae86111012 0xa7c0be817702e2 0x15042718ad30b12)) (q (w 0x128c63a84f68a83 0x1044302455d8a82 0x1ad42f183670afe 0x128c215829f06d2) (w 0x150411a828d06fe 0xb6c232862086cf 0x6e43678c3509de 0x34bc53889ad12d6))) (q (q (w 0x12dc1ce849f089e 0x238c5a9860515fa 0xa7c2bf85410946 0x1c9c2c4441187b6) (w 0xc7c114803917fa 0x103c31881a90446 0x26b400f88d9093e 0xe9c4918c350372)) (q (w 0xa342158afd073a 0x2b4c297853b046a 0x2f5400d857f13f2 0xe6282829f122a) (w 0xa345c58cdb0895 0x29c4fb42038406 0x2e32053c07500f6 0x18c0dc8c350066))))))) (q (q (q (q (q (q (w 0x87c1018d2f014e 0x10442fd80390092 0x24545ea83db0036 0xe642a4850513f2) (w 0xd9c29f83910716 0xa7c297855d15a6 0x8d41bf84a30856 0x2fa201cc53b0a82)) (q (w 0x62440440a781c6 0x8d408c86110ee6 0x38e14f84c515a6 0x128c0718ae10895) (w 0x131456980390a82 0x15fc10e8631053e 0x2a9a101c29f122a 0x38c09f421f8a82))) (q (q (w 0x1420a8541046a 0x1ad41af821f0706 0xdfc14f89150afe 0x29a09fc42b051a) (w 0x12dc2628ad307b6 0xc7c57086310c42 0x14ec2518d2f027e 0xa7c48a857f0072)) (q (w 0x332a09fc36b186a 0xad42c4868911fa 0x6a4207845301b6 0x128c1b5813f06ee) (w 0xa341bf86b50a82 0x2bf41d3839d0856 0x6c0dc857f0406 0x245414f850517aa)))) (q (q (q (w 0x4fe10f89f9186a 0x6a418f80f705c9 0x113c24f840f0c62 0x31d427a422988ae) (w 0x29c41e68ad307aa 0x4621b3c371073a 0x276c15883e90b76 0xd9c35c86b30d1a)) (q (w 0x6e409f82291a5e 0x14144fc8bd50036 0xa342518c35043e 0xe9c01c853b0a82) (w 0x24542bf820315fa 0x2e6209fc2c7053e 0xa7c0718631061a 0x18640d440e3930e))) (q (q (w 0x27e41b38d2f0eea 0x38c34a896b154e 0x4fc0198abf0036 0x1ad429d85410946) (w 0xe9c215828d06fe 0x24542bf820315fa 0x128c30482c7053e 0x184459940e38072)) (q (w 0xb7c4c382350232 0x18242a080e305c6 0x2b4a01cc4a30072 0x2e9459c80ef0b3a) (w 0x261c35a835f0a86 0xe42d2858d0aee 0xdfc1468541046a 0x25ba01cc29f0856))))) (q (q (q (q (w 0xd741ab80390faa 0x201a071c54306c2 0x1ec187413f95b2 0xfbc32983ac8407) (w 0x150c1af8357017a 0x2a2c57040bd8b1a 0x6bc38f8080843f 0x180c09481e3075a)) (q (w 0x4a601c858d149a 0x145421488971199 0x2e22094c58d0252 0x132c2ef84e10786) (w 0x4a4671860113de 0xeb2094c58d0072 0xe42ef83690f86 0x4a609485450a22))) (q (q (w 0x39615c832b01c9 0x8a64a3850f0f61 0x25445c382e10649 0x251c11481af1846) (w 0x29342f684c509a2 0xd9e01c82298bba 0x11021bfcc550fad 0x288435d4383929e)) (q (w 0xd8401c838b8bba 0xb642a8855487df 0x123c23e86430d76 0xe42ee857f07de) (w 0x2f7c262836706c2 0xb8c35d42d98072 0x134419243ef86c2 0xc9601c86bb05be)))) (q (q (q (w 0xc8c18f895504f9 0xe3c2448397064a 0xb641b38361091e 0x209c0c2873a84fb) (w 0x2554192cac30efa 0x25bc1cc8391098a 0x288435d831f0646 0xd9c1b085dd04fa)) (q (w 0x199a13ec2d90072 0xd9c13e8cab072a 0x20a4090427d8072 0x119427484ef0122) (w 0xd9e070805e85b3 0xe3e367892d087e 0x13a423284e105b2 0xd7c1ae8a99096e))) (q (q (w 0x14fc663801f0656 0x161c2a48039075a 0x13ec33f42d984fa 0x9f41c8839505b2) (w 0xe441ca84fa85b3 0x6a41d3856a8823 0x2b407a82270092 0x95446d806d0246)) (q (w 0xd841ab851909fe 0x13b45d6442b8066 0x1b1c09180db087e 0x29e421586eb0d6e) (w 0x138433f83ad003e 0xd7455f801b0822 0xe641ca852f06be 0xe4419582b90a92)))))) (q (q (q (q (q (w 0x14fc13e8cc7003e 0x18f216cc2d90072 0xbdc05c82a11026 0x5a415b8441032a) (w 0x197c34686c70476 0x1bb437581d91272 0x29e4143851d113a 0x2e602f80eb0372)) (q (w 0x65643b860f1025 0xb6409f80b9061d 0x7c19583ad041e 0x14fc2a48cc70572) (w 0x9f401c85b30a5e 0x140c28c82b88173 0x63c5a241d989fe 0x1c0a043c587010e))) (q (q (w 0x22b4195801f08fa 0x2cf20c7c03906d6 0x2e430442d9874e 0x10461ed8ca4861f) (w 0x161c33f801f014e 0xc3c247848908fa 0x2e40c78a99096e 0xe3c00f40a784fa)) (q (w 0x123c23e81210b0e 0x19fc304803308b6 0x2e40c78a99096e 0x29e13e80a7027e) (w 0x2e405389eb0c11 0x29e1ab835d06c2 0x1e2448981891069 0x214443c84cb0c1e)))) (q (q (q (w 0x9f433f80a70c1e 0x1dcc0b8805e8173 0x2e440688150996 0x2e6053827d0cfe) (w 0x20d4090c2e10b0d 0x19fc05c81890306 0x333426589ef0f12 0xc3e13e860f10f2)) (q (w 0xb841c7c55f0b0d 0x10ac28d88348857 0xc3c053860f0cfe 0x8b43a3442b84fa) (w 0x1c0c00f444b82da 0x17a23ec36b0656 0x1e241af8ccd0896 0x10ac244860f098e))) (q (q (w 0x2022187c27d061e 0x5f40bb81218242 0x19fc05c805f0857 0x48205cc27d061e) (w 0x8b4398818502fe 0x27bc4f58773014e 0x2e426384c30982 0x9f4666830f102a)) (q (w 0x2d4432c83ac814f 0x13840bd8731136a 0x138c33f835d06be 0x161a05cc0a700be) (w 0x132c057412182ee 0x19fc40a880d0172 0x2e6053805f09c6 0x9220bfc5c307b9))))) (q (q (q (q (w 0xb6c1d681fd0102 0x138c319801905c6 0x15fc4c68bde830b 0x9f61ed8818845b) (w 0x1d4c42b822d07dd 0x8a4408879302ee 0x29c31984c5099a 0xe405c8815101a)) (q (w 0xdfa05cc0a70936 0x742187c5dd1442 0xc3c545837f182a 0x29343198503045a) (w 0x13142ee822f0a1e 0x8a4071849b099a 0x38e01c80a70932 0x138c0e8c38f0cfd))) (q (q (w 0x8b605380e30453 0x8be54584cf0795 0x183c43c8ccd045a 0x38c05384e30172) (w 0x18140c28120861f 0x126401c8a2f061e 0x138c33f805f0936 0xf72187c0e3014e)) (q (w 0x4a21afc5031542 0xc3c0718ccd0a86 0x13bc55586aa8253 0xebc36786b7165e) (w 0x13fc0ec804b0dd6 0x4a4652868307b6 0xcac0c286090a5e 0x18cc25b835f0572)))) (q (q (q (w 0x213c0ca84e7003e 0x19fc24d80b90c1e 0xe407180a709c6 0x138c116822f045a) (w 0x183c0718ccd10f2 0x180a025c0a70172 0xb04651839d02fe 0x25ac09f889305b6)) (q (w 0x252436780db01d6 0x161c00c863309de 0x139c00f83db02ee 0x138c02f867f0072) (w 0xb04651817e814f 0x18cc06d80eb027e 0x6402f84e7003e 0x20d205cc03909c6))) (q (q (w 0x6cc354846b0972 0x140428c851f0a66 0x1d41a286ab0cc2 0x23045d68893165e) (w 0x10fc0be86c511fa 0x2a2c1d483a10172 0x6542d985150bfa 0x161c00c845b199a)) (q (w 0x139c00f83db02ee 0x138c02f867f0072 0x12944be8a8a8173 0x2e430181850742) (w 0x19fc0bb8587014e 0x138c00f832b00be 0x116c666803909ce 0x6bc1d640a78572))))))))) (q (q (q (q (q (q (q (q (w 0x5f45a240b9835a 0x1d1a071c2e10856 0x4a641a83cb1052 0x20243b988290e61) (w 0x5f40bd81290c1e 0x19fc071867f02e2 0x236a071c48d00be 0x5fe19c81298cae)) (q (w 0x8b61948c63065d 0x12c20984b30266 0x2a42117c3ad0072 0x15bc65280a707b6) (w 0x82427f8569110e 0x5fc11781a713ce 0x1dec68582b90656 0x121c24780390c66))) (q (q (w 0x123433f8481003e 0x2e46668a8b0742 0x8b2053c0e3075a 0x5fe1d6804b1802) (w 0x7bc5cf826911b5 0x198428080e50a5e 0x2eb459780750d56 0xcac54986c511fa)) (q (w 0x6fc15c85950172 0xb8c1d485b30076 0x12c1d084ad07fa 0x119a0dfc0391a16) (w 0xf541ed8ca504d6 0x33340bf81a7037e 0x2d041d6867f003e 0x305a0bfc04b0742)))) (q (q (q (w 0x29e45d641bf8af2 0x2a4c1ed86c511fa 0x8340f7c9450572 0x6c1d0801f0006) (w 0x69c02e81ee8413 0xe40df8ca50412 0x12c45a0801f199a 0x12c1d084ad07fa)) (q (w 0x281407241bf8036 0xff42b584ff0b82 0xefc53180391636 0x12b4258817f037e) (w 0x38c1d682e3014e 0x120400f845b0096 0x2a2c1d0848d0cfe 0x2a4a053c0b9199a))) (q (q (w 0x31c2071ca7115de 0x2afc00d805f14f2 0x138c05385870656 0x24c1fe89bf024e) (w 0x39666680b913d6 0x140c5378bf307b9 0x26fc1d080e50b26 0x2e4666803913d6)) (q (w 0x19b2053c0a703a2 0xe4053801f085a 0x29e05c8ccd0096 0x2dcc06381a10ba1) (w 0x1a741d38453095e 0x396273866d081a 0x10420bfc03d0245 0x13d4524867f017a))))) (q (q (q (q (w 0xf341e983d50406 0x2f61ce80a70096 0x5fa043c0870cfd 0x21a0bfc0f505b6) (w 0xcc02580a709ee 0xcac29f818e837f 0x333405380e5003e 0x6fa0c7c0390096)) (q (w 0x2dd41b4819f02fe 0x2e41b7876f0ba2 0xe8401c8ccd014e 0xdbc06741bf874e) (w 0xe402584af037e 0x24a41b38440837f 0x39400f80bd0d66 0x63c1fe804b014e))) (q (q (w 0xe40df840b06d2 0x161c05c83a1199a 0xae4297821283df 0xb6c10c86090586) (w 0x3ac02f4203814e 0x36c101813f0413 0x1acc49489db0882 0xda40c781ef017a)) (q (w 0x2e40df83fd0816 0x333405380e5003e 0x2f61d080390096 0x19fc02f80190241) (w 0x8a405e412189c6 0x7be13188da837f 0xf4c101ccc1199d 0x7bc122850b0366)))) (q (q (q (w 0x87c17183ad03fa 0x7c05c8121037e 0xe740258ccd01ca 0x17c27186330742) (w 0xe430482c7031e 0x21a090c0bd014e 0x48409f803305b6 0x2f427180a70c12)) (q (w 0x217c0fe83ac810f 0x276c2c381d90032 0x2a0435981770ade 0x150c2a48ca51126) (w 0xe40c780870a5e 0x138c33f805f073a 0x119421f4087817a 0x1bac2c386c701c2))) (q (q (w 0x14bc14d851905b6 0x180406182b908fa 0x13fc28185cd0c0a 0xda43b785df086a) (w 0x129402f867f010e 0x2e41d080bd09c6 0x333405380e5003e 0x1e22043c0390096)) (q (w 0x74205ec7730c1e 0x48602580a715ba 0x29bc29681cb0339 0x14e44a28a19134e) (w 0x11f42c98503115a 0xcaa0c7c4b11682 0x39400f863306be 0xe40258ccd014e)))))) (q (q (q (q (q (w 0x29c1b5818f010e 0x21c01c804b199a 0x12f45f983ac831f 0x164c28185db134e) (w 0x12c04384b10072 0x2c342ba858a837f 0x3ac49541d18442 0x4fc0f7c05f14f2)) (q (w 0x7c0bfc17f0427 0x48466680a701ca 0xff42588127031e 0xe40258087095a) (w 0xb6c10942198036 0x6ac10c854b0c12 0x16342ca801b041a 0x333405380e5003e))) (q (q (w 0x12c4093818f0242 0x12c04384ad07fa 0x2922109c1bf0072 0x86603a8079138e) (w 0x86449580db0245 0xf1c1d6803b00be 0x8840e88b0d077e 0x2e41098565097a)) (q (w 0x333405380e5003e 0x49c0c781210072 0x21c25683fd0962 0x29c30241d18096) (w 0x12c04384ad0b82 0x7bc00d42138072 0xb6c586813f03fa 0x7c05c81d10426)))) (q (q (q (w 0xe466680a701ca 0x12c4093818f0242 0x12c04384ad07fa 0x1b1c104844083a3) (w 0x333405380e5003e 0x21c25683fd031e 0xb6c09f80390096 0x20456a42098242)) (q (w 0x1bac1f4801b0b2a 0xb6c1d6813f0412 0x29c072801f0426 0x2d042588121199a) (w 0x21c27f81bf0572 0x170451080390096 0x21c25680a70072 0x238452842098096))) (q (q (w 0x2a5c297867f0e36 0x14dc2c58609027e 0x39400f81ab05c6 0xe40258ccd014e) (w 0x15bc0df82b90242 0x5fc1b44219994a 0x6c10c83ad0b02 0x15b4645856b0b1a)) (q (w 0x7c05c81d10412 0x48466680a701ca 0xff42588127031e 0x12c04384ad0816) (w 0x6a41d6417f8072 0x2d04666817f034e 0xb0a0bfc04b010e 0x24ac09f80db05b6))))) (q (q (q (q (w 0x6c0e98a7903de 0x29c072801f1916 0x63c0908039199a 0x6fc25683fd024e) (w 0x5fc02f805d0006 0x746043804b0962 0x6c2ca8081048d 0xb6c09f81d503de)) (q (w 0x2e400681d10426 0x333405380e5003e 0x49c0c781210072 0xc0df84ad07fa) (w 0x12c40bf805700ba 0x13a0dfc0870096 0x181c0f081ed057e 0x13e17185c10b8e))) (q (q (w 0x7bc2e282bf027d 0x322c00d8a210cba 0x6ac17180d9009e 0xc600805d037e) (w 0x49c1fe840b02fe 0x7c25884ad1682 0x12c66680a701ca 0x63c09080870072)) (q (w 0x1bdc0ec80ba809f 0xf44359896b13b6 0x14bc60e83db00ea 0xb8c2f48609194a) (w 0x63c04380a70072 0x19fc09080190c66 0x92202ec04f09c6 0x7f40408ad511aa)))) (q (q (q (w 0x18142e083ad0966 0x1741ee8503030a 0x13c31984e30032 0x333405380870242) (w 0x12ca027c04b0072 0xa2202ec29b019a 0x155c477805d0066 0x17fc24987090842)) (q (w 0x27ac54584e7072a 0x1aec51086c30afa 0x2934025892505aa 0x17601c804f0bba) (w 0x27ac02e84f31955 0x2934361857d1516 0x249416a86bb1442 0xe402785dd0096))) (q (q (w 0x27ac54584f280bb 0x2934361857d1442 0x12c49280390bba 0x15443844081809e) (w 0x2a2c52e89eb0102 0x177452689251442 0x13c361857d00ba 0x249435d804b0072)) (q (w 0xe4025804f05aa 0x10ec1b884068073 0x31542e8404b887a 0x13e2bf85130f7e) (w 0x162401c80531871 0x118c239801e80bb 0x2fe44e5408188b6 0x17c297805d0f4a))))))) (q (q (q (q (q (q (w 0x21e094867080bb 0x1944c080ef13fa 0x1e643d08bf90aee 0x2f9419f40658b2a) (w 0x332400f40a78fda 0xf0419c836901c6 0x134459280a3176e 0x2254197803516de)) (q (w 0x1e944b5892d014e 0x22c2f880650e1e 0x16543cc87a10102 0x14c3d180390f52) (w 0x17c02e85e10ba6 0x284c25940658b12 0x4cc1db896b003e 0x1e94351870f0826))) (q (q (w 0x3bc03383c10be6 0x1eb405580a30502 0x1ea42ca87990f42 0x174c02987a30072) (w 0x13442c4805d0bc2 0x225401f805f065e 0xf3c45b85f080a7 0x18941ce84630526)) (q (w 0x139c0ac84b30f36 0x104c3f080d50266 0x14c03a80890d46 0xcbc2688b25176e) (w 0x174c01c87a9112a 0x1942c4805f00ba 0xc8416e84a680a7 0x1fb4674833f176e)))) (q (q (q (w 0x2eda029c05f00a6 0x14c02ec26304d2 0x273c06485cd00a7 0x1722032c5890826) (w 0x12cc5e680530ac6 0x1a8c209813300ca 0x16542c4881f1656 0x2e3402f84d1007e)) (q (w 0x14e3ce805d0512 0x33a432b8321094d 0x14e02f879d00a6 0x14c032c4e3157d) (w 0xc5418d874880a7 0x2fb464e87dc8103 0x183446985950f4e 0x1743cc82310f56))) (q (q (w 0x135c5c640a785d6 0x1e8463383150636 0x14c053805d0f32 0x19467482888177) (w 0x14c05380bb0102 0x2ee09c861a80a7 0xa3a040c081014d 0x1a12053cb6b07da)) (q (w 0x33a43a440e38102 0x2eda040c08101c6 0x9b432b833d0622 0x34e451c83fa81c7) (w 0x2e3427187990f42 0x54a040c08101c6 0x319a071c4e31472 0x167a090c79900ba))))) (q (q (q (q (w 0x454090412981aa 0x422029c0530102 0x343a040c08b006a 0x4264fa866513ca) (w 0x136c5c18a1113c5 0x1e645cd86dc822b 0x486004800f0026 0x54e1b880eb050d)) (q (w 0x5fe3978a350e7d 0x1ee03d825b1469 0x20bc41687e51065 0x63e63e80aa830b) (w 0x10e13c804318fd 0x10e20dfc5dd1441 0x5bc41141d18c92 0xc8417441d38ef2))) (q (q (w 0x1b9c12941d98066 0x5e439741e18aee 0x2ed45d141ef8fe6 0x1e0a104c7a50f52) (w 0x5a2109c7a502de 0x31ac18342199262 0x6fc67186ba843f 0x88628180ce837f)) (q (w 0x20d4472868f09e9 0x8a641384e71046 0x8b607980f70f75 0x13c2117c593178d) (w 0x139c4d74247849e 0x1d242458b2284a7 0x20ac26084c713de 0x189c0b442879046)))) (q (q (q (w 0x1b24362865f11fa 0x14a45a2428f887e 0x20bc1fe876d0ba6 0x19f404988331012) (w 0x121451b848d13fe 0x38407587550fe6 0xa1c27b845b051e 0x208c41584e31792)) (q (w 0x8bc41688250f2a 0x2764385883481c3 0x23f45d6860f0072 0x202441388250d8a) (w 0x11243528a68850f 0x20cc41a87d5105e 0x2a2c30787170dd6 0x12b41ce83a103a2))) (q (q (w 0x20241438a9307fa 0x3ac0b087f313fe 0x208c415845b051e 0x2f24413882d104a) (w 0x5140278630850f 0xff43f984af0ff2 0x118c1478a9301d6 0x20cc29181be809f)) (q (w 0xff463b404f809e 0x20942218c0d0fe6 0x13c41a835504a6 0x2e34413882d104a) (w 0x64143811d1792 0xa243ca88db0116 0xac117825301c2 0x1401380290042)))))) (q (q (q (q (q (w 0x31b434b404f80ea 0x27641ce84ad0c3a 0x1b1447e8bad07a6 0x209c4168825009e) (w 0x22c00c8bc9171a 0x94c070828911b6 0xa4010802b045e 0x13e03a8005004e)) (q (w 0x333c1bc804d032d 0x3ac0dc83fd02d2 0x110c09c87f3096a 0xf4c307839d1012) (w 0x1b1432f868d11fa 0x20842d980750d92 0x65e1298825002e 0x134441a89ff06a9))) (q (q (w 0x2eb41638202837f 0x10fc22d84ed0246 0x6fc3f980eb0372 0x13c2688835032e) (w 0x22c5e4801b0032 0x209c46d8b8d0512 0x1e54129882501c2 0x84015822f105a)) (q (w 0x1d400280270052 0x15c09987ba8043 0xae46e8ab48053 0x84411809506aa) (w 0x16c4fd8835009f 0x3860108029096a 0x6e41ea82470471 0x24e447e801b175a)))) (q (q (q (w 0x1b2436280890082 0x3ac22088db0512 0xe2028c05100ea 0x1443f98a6b149e) (w 0x10dc3ca80211792 0x1b6c26388270a2e 0x104c3dd805b1802 0x20ac01480e107fa)) (q (w 0x1044f740518042 0x2e3455c874881c3 0x20ac02d84b10d7a 0x23920cbc0511046) (w 0x104c257804f065e 0x14401081970f76 0x13dc070811c809f 0x2e343a48093146e))) (q (q (w 0x31c411882b011e 0x15c3dd84130182 0x13e0108051009e 0x14602784e31719) (w 0x36c0758ca30fe5 0x26c47389d9127e 0x134459281571776 0x183c419883508c6)) (q (w 0xac06a88090072 0xa2400c80890f76 0x209c028802911b6 0x1d428b804f09c6) (w 0x10dc3ca80211046 0x2eec2bf8b448053 0x9040e0880912d2 0x17445e280950532))))) (q (q (q (q (w 0x140c4d487bb0826 0x10dc014882d0b26 0x88466240298042 0x26a45be87bb0192) (w 0x8441585930a06 0x2dda027c029104a 0x8402b87bb018e 0xa4412840d09ce)) (q (w 0x22541144051809e 0x332401588090c1e 0x228c1b48095045a 0x1c8c2578a2700b6) (w 0x10340278051198a 0x20ac014882509ce 0x304a010c0211046 0x17744ac87bf182a))) (q (q (w 0x13e0f685088053 0x20bc3a081790f49 0x2260f7879080a3 0x208c39981411211) (w 0x1cf40a0408f9056 0x5d40bc87250e6e 0x30441b4408f811e 0x5d43d4409b967e)) (q (w 0x5bc3bf40c18ece 0xf9c1fd882b01c3 0x1af451c84fb09ee 0x2e343a4847b09ca) (w 0x20ac07087a0832f 0x1d2407c819681c3 0x5bc36e40f98066 0x28e463041978f76)))) (q (q (q (w 0x72c67b41bf89c6 0x7b42a741cb972e 0x3742b341ed8732 0x7be18e801081bb) (w 0x2eba101c597151d 0x323c17842219192 0x376103859501ba 0x8a61898c6b07c1)) (q (w 0x8b6439816d0f0a 0x1140f2c1e5067d 0x11608d811f072e 0x3343d3822d0e85) (w 0x8b60118c42819b 0x8b6116869f18a5 0x1c72120c69f1895 0xcc45382df031a))) (q (q (w 0x33411682410046 0xa743d380c90186 0x310c12040c38066 0x6e433d40cd8046) (w 0x317c43e8c3f04b6 0x20142c68aa71102 0x1dc31a87430066 0x1fac06688530e86)) (q (w 0x5b43d3418d8f4e 0x68c06687850e86 0x28b44f540cd831a 0x27a438e418d89ee) (w 0x30e06680c30f4e 0x5dc3b280190231 0x2a6a066c4e90f4e 0x8b6271897113de)))))))) (q (q (q (q (q (q (w 0x18ac2108a770959 0x16d450886f909ee 0x138c14f803918ea 0x334434884910e6) (w 0x138c08c40c38186 0x30e06188310dbe 0x10fa066c14f0249 0xbfa08cc37108c6)) (q (w 0x139c5bc414f88d2 0x1e144558c448483 0x5ec3b28831142e 0x30c0bb817d02e2) (w 0x91e3d384e310d2 0x2afa0aec43302b9 0xaea061c0c3048e 0x164c03e42218442))) (q (q (w 0x1d6423b883e80fb 0x1be438342478ebe 0x11dc12387590ebe 0x2a9a123c47908e2) (w 0x255a123c24709ca 0x108c2e642878b1a 0x33244f7428f885e 0xaee5c187488527)) (q (w 0xafe2f983310b41 0x1d642c384c501c9 0x1d22161c621048e 0x139415d42db898e) (w 0x39438342bb848e 0xb6c15d82e38eb2 0x1e446742bb848e 0x1d843a781b90a62)))) (q (q (q (w 0x1d442728aa7157e 0xa1c3b182bb0066 0x2dec63042db8ece 0x91c27287590ebe) (w 0x1c9416d874a85e3 0x11542d142db85e2 0xb6c15d8247059a 0x2624011874c85e3)) (q (w 0x13ec50082cd0526 0x91c27287590ebe 0xbc416d82bb050e 0xa1c17882e2850f) (w 0x30a123c2c3048e 0x13b421f422f845e 0xaee22e875c850f 0x1182161cb7d0185))) (q (q (w 0xc84166c33d04f2 0x1d54166874a85b7 0x161a166c75d0576 0x1d2c16d82cd0626) (w 0x19c43ae82bb0eaa 0xdb2166c75d094e 0xc5419e42db8cb2 0x99c13085a285c7)) (q (w 0xd3404642e385c6 0x2534174408d86a2 0xbc618a8033067a 0x1ea43a2817b10d5) (w 0x17d44508aa885ff 0x5ec231872f061f 0x3ac03b82188653 0xca43fd873b1552))))) (q (q (q (q (w 0x22fc23188b28433 0x174c17f82190f3a 0x12dc181862d0516 0xb1c1708227024e) (w 0x87c011891718d6 0x7c19d833d15d2 0x6c22a831512a2 0x86617882e30066)) (q (w 0x25440198d4f0051 0xa62d28219062a 0xa40198c6b1601 0xba2014c31512a2) (w 0xc54014821f8066 0xa618a8219160e 0x131427183e502cd 0x8662628d3082cf))) (q (q (w 0x1fba113c5d10185 0x131448e42f187fa 0x16f4113431589c6 0x231a194c3fd09fe) (w 0xd3c1ab84e508f2 0xdc41c1871a865f 0x1ee1ef807a8663 0x6fa1aac47b037d)) (q (w 0x138c565435f891a 0xd9e3a486bd01c2 0x135c5a2436d971a 0x1d2435e80e11046) (w 0x30cc1aa436f971a 0x384411835e86ab 0xdfe5c686bd0e92 0xdfc0b7877906bd)))) (q (q (q (w 0x2e3435e874901c2 0x3843cc835e86ff 0xdfc5c686bd0e92 0x10dc272835486bf) (w 0x153c0f5812486ab 0x74c0df41eb83da 0x38435e8749171a 0xdfc3cc81be86ff)) (q (w 0x2e343a486bd01c2 0xe0e5f880e286ff 0x121435e80e10f32 0xe3e3a48b8d06fe) (w 0x12141c781d30705 0x1d2435e80e106fe 0x2ecc61d40e1971a 0x7ec32c82db02ee))) (q (q (w 0xb6e27484a70ce2 0x2a521bfc63b176d 0x2a7c02e438384da 0x20b202ec26304d2) (w 0x20221c7c73f02f2 0x5d4392436f86de 0x5e43a543958e52 0x30a0c5c3950316)) (q (w 0x2143cc439592d2 0xede20680c28733 0x30a1e3c5cb0185 0x173406143cf8b92) (w 0xf962e780c287bf 0x30a1f6c5030185 0x170c06143ef91ba 0x10362e080c2880f)))))) (q (q (q (q (q (w 0x30a14ec5b30539 0x178406144118bba 0x102e20580c28847 0x30a20ac5b30829) (w 0xa5406144138826 0x10ae2ef80c2852b 0x30a14cc2990185 0x1c8c0614297852e)) (q (w 0x10be2d98504885b 0x30a21ac5b31375 0x1b5406144399456 0x110e36180c2887b) (w 0x30a225c9ff0185 0x22b406144558dce 0x119652580c288bb 0x2ac21d8c5b30761))) (q (q (w 0x16cc24e44678b66 0x11f62d986f888d7 0x1a9a242c5b31615 0x1f84061448b8b66) (w 0x124e5bf80c2891f 0x30a24cc5b30ba9 0x16cc380449d9632 0x128e56880c2893f)) (q (w 0x30a25ccb590185 0x25b406144c3977a 0x11ce23980c289c3 0xd4a276c7b10185) (w 0x28fc06143538b66 0x13ce5ef80c289e3 0x3202281cceb0185 0x18406145058b66)))) (q (q (q (w 0x142666480c280c3 0x2bf2285ccc50185 0x16cc096451b8b66 0x14766a780c2825b) (w 0x2c02299ccfb0185 0x7cc06145398b66 0x14ee2ed80c283e7 0xa7a29fca2f0185)) (q (w 0x16cc157429f8b66 0x95612a80c2855f 0xee20fac5b303e9 0x16cc56243b98b66) (w 0x33e06780c28a83 0x30a2a2c66d0185 0x2c7c06145238a46 0x153e2d986468a97))) (q (q (w 0x1132200c4010185 0x2824061444d8b66 0x15563eb80c28aa3 0x30a2aeca4d0185) (w 0x111c061455f8fbe 0x52e2d9814a888f 0x30a2b1c95d0185 0x16cc1ec40318062)) (q (w 0xb5616a80c287b3 0x30a1c5c38b0185 0x78406140e581ca 0x8d62d9823483c3) (w 0x30a16cc2d90185 0x16cc14643c5878a 0x26e04d80c2851b 0x30a010c0210185))))) (q (q (q (q (w 0x1cb4061402b8056 0x15b62d988f88ad3 0x30a129c2530185 0xa3c061407d80fa) (w 0x30e14980c2851f 0x13d2149c46f10d9 0x24d40b4446f88f6 0x15d6306880689eb)) (q (w 0x1d443f9872b0e5d 0x1fec0c18189030e 0x1fdc3ff861317b6 0x274a0c3c7710aea) (w 0x119a21ac575086a 0x1ffc3fb8a5d09ce 0x11f42ba45798aea 0x1fdc3ff847708e2))) (q (q (w 0x6243f944718af2 0x11c43fd843508fb 0x61e3b881870af2 0x31ba21ac35d092d) (w 0x5c43c84187830e 0x61c0148c6e88e3 0xe8426683b0892f 0x125c23e43b186c6)) (q (w 0x135c397447d8ee2 0xa40c087f2892f 0xee451b875118de 0x1dc43fb87ff090a) (w 0x11f43fd84e3098a 0xec44f54181830e 0x11f43fd84e30302 0x15d40c387f70ffe)))) (w 0x8d41dc8b208303 0x1fdc3ff847913d6 0x201c271818109b6 0x1878c1a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,125355869667463),(6,125355869667467),(8,125355869667475),(10,657604719695413264),(12,123160269013145),(13,1425454),(14,132506990543024),(15,1753174),(16,105562713768000),(17,106115422855313),(20,139102583791803),(21,58639802121807688792850546),(22,75264524574524632911257745),(24,896319142465953906),(25,1581239),(28,2039994),(33,4300385880692871854407159949525137),(34,58337459887358199087628422),(35,138546786983951),(36,125356205236392),(37,12618608874393092939858),(39,128102769434758),(40,131954281414768),(41,102816082436126),(44,126450682683407),(46,864788446979432545),(47,16912957470),(48,118208976740466),(49,3837386685927330725902),(50,1843375),(52,7121222421509420777611),(61,4169428079252425007121),(62,1040449172807925874),(64,53199193202678539496857735),(67,123157047746704),(68,105565331259446),(70,13087760559),(71,72846082666519258004062239),(72,131956428898385),(73,15101214925),(75,74962256289212361784475745),(77,8523422702079556730994),(83,75264044999740252650446993),(84,123155772538911),(87,837755299107913759),(88,1017936124017238189),(90,56831271426894235268499945912483201058),(92,16913309882),(93,1026944423119249565),(94,138550948626460),(95,963870385950072966),(96,136349643374657),(97,68917073748280761432686706),(101,9150593984535756865625),(102,66801121355896757796577416),(103,124255217016946),(105,63475173277808086433841299),(110,1135039062660833455),(111,117659959230487),(112,1573020),(113,8412728721889943560337),(114,990910679707304050),(116,116010960470195),(119,8892357580805304238225),(124,14429905052),(125,126458267099283),(128,1080992018707652811),(129,931007081019835655304376189044),(131,132504104575133),(132,68917073752784360053121169),(138,626471714997582544723103989917),(140,12618117938603604238358),(144,13087506576),(148,6936818031167041331340),(150,76473708702630278356738163),(151,1085470326144606353),(159,138550948839478),(160,72846193360510994301034649),(161,534852967607865303783185719431),(163,14832328853),(165,114912723812467),(167,12618117929805699014681),(169,31435871731103500308176927),(174,606662256222175263997708968090),(179,1139543212178546882),(191,4665404862538723675837768451358734),(192,977381185167450166),(194,911198831170329078187952701488),(195,9187491977932741435446),(197,10201727041),(198,75264044999740254395580561),(199,515044718053547159299254493320),(201,511845831598309714870363812961930837426223),(202,16912957541),(203,7084252366119948566559),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,1121502422637977753),(210,1121530462734917785),(211,873791246241448070),(212,873793445264703622),(216,13087637672),(218,8265006132916888109192),(219,11437526317883373985814),(223,8412728726287990071441),(225,1040455770481967273),(228,8523413693229625106605),(229,74962256325246109491781767),(231,106115422879901),(232,129660504260977257531785230),(233,107215269888031),(234,1035927981128999046),(235,71939572589096243238903976),(236,1139547058119876760),(237,1080987070838038640),(240,76473450434690902668943474),(242,106115221495945),(245,74962256302719863272710292),(246,136355549880457),(247,8412584596254762442899),(249,1099002566376079474),(250,76473708761177622731669619),(251,91284893901607603404111910),(253,1008928925030916253),(257,1040455772025577647),(258,106115221528721),(260,108208011521560232057298974),(262,837765199746654346),(265,131951865233473),(267,139103187640493),(268,139103322128538),(269,129757540212911),(271,136352395395224),(272,4169432573505733533710),(274,125904551157791),(275,124258908258418),(276,1026926830463197338),(278,1085492869622939801),(279,127006881923186),(281,126458870825062),(282,122058274218099),(286,7626800101776549316084055187292256),(287,136354475802744),(288,1035946125889290374),(289,9298239982621621100591),(291,123709487775768),(292,71939572589096243238879400),(294,8412728728487013326993),(296,123709957996701),(297,118207097659506),(298,124257096065138),(302,1080969473349263407),(303,123709958037712),(318,1080966171660525626),(320,1116998272918429726),(321,9150666030035837517881),(322,9150404810261393842233),(323,12618009843415380443158),(324,15033958552),(326,13087752307),(327,121510330515570),(328,11289920815357093109778),(329,9298276029012705771609),(330,102816619585650),(331,100617327632498),(332,102816350888050),(333,102266796662930),(334,100067571810419),(335,16912957555),(337,7969952807728763314312),(338,1139534415682797776),(339,1121498023584800798),(340,824251650810216583),(342,8301958157414907936913),(343,1139543209829310579),(345,7674552679528794251400),(348,138553901662310),(349,123155503390744),(350,8265010643666294120544),(351,931042135182645058132087799873),(353,124259243802738),(354,94569275555868),(356,105565599457344),(358,15033630744),(360,106115221545105),(361,138555110105305),(362,1139547609687761010),(364,118208037216370),(365,1121518915715006561),(369,139101174456495),(370,75264192533143952200892568),(371,1116998273120780461),(372,1116998823077920920),(374,1139534415682732189),(375,6789163011584847675537),(376,1364706691409035286),(380,1292558934397468686),(383,136354475409528),(391,299616551602849651702133833759),(394,16980385987),(402,123158188490896),(404,97863179329587),(405,1135033562417520711),(407,1121522766153703619),(408,31435871731117793959338006),(410,96218878451851),(412,1004398935513636999),(419,188030850195478),(425,9335169526508390031475),(426,8412728726289399357585),(431,16711680156),(435,123708078817436),(438,13020692636),(439,105565599793216),(441,130845172359183),(444,26297162157928486757777430),(446,8486511180284925698087),(447,94569275457633),(448,126457260597382),(449,1121502421832638609),(452,68916963067816319242567830),(453,9335174022963070861426),(455,1035933477075992607),(458,129757875617906),(460,13086613519),(461,65289669010057027776749704),(463,181424519471114),(465,7932928700348475007112),(466,564565645204083058395279679624),(470,138550948757672),(471,1616854395612930118),(475,14430134386),(477,923349533773119624),(482,134152969150578),(483,134155586650226),(484,4665484103397062123594149892841494),(485,138553498763388),(487,134155586912370),(491,15033663632),(492,8191318250108308570227),(494,130857051963560),(495,134154512908402),(496,869297543829495962),(497,911198826484284074084033347601),(498,1099002567986659442),(499,8412728725739240865937),(500,13208332681419566800943),(501,10470162529),(502,15504007282),(503,7158178972145177116786),(508,131956429430928),(509,123709890822174),(511,123709958062237),(512,1121512317907263602),(513,1522279351851835410),(515,134705409581170),(516,999917329071677587),(517,14295916658),(518,134705409843314),(520,139104933027954),(521,14161174642),(522,963886882650996851),(524,103375628089502813068115986),(527,102258474082319),(529,139104664330354),(530,564567458592812495182448738452),(533,136905641074802),(534,118211057238130),(535,15436898419),(538,1117015867454496920),(540,1017928977057505394),(542,9298276030116244635762),(545,1139547610761887858),(546,1071952929924194439),(547,56524034345510701504708722),(548,113643491678320666228826199),(549,842273746773524594),(550,76171514199764863649734771),(554,1139540463198052466),(558,127558852591730),(559,16980418785),(560,797229503222652959),(562,139104060350578),(563,1139532765274267763),(565,123709421101171),(566,131952939434096),(567,8302034753247283642521),(568,100062068129821),(569,118761685311602),(577,1044962122311000233),(578,9335169523761758806131),(581,75264044999737504408551539),(583,999920074092601458),(584,1117015867454570701),(585,8338896697503398379634),(587,626466576952029084524749438992),(588,6899902032168378056819),(590,68311208710241123220471862),(591,134705007009907),(593,69823878775441226970185842),(595,10470228065),(604,846779544618819698),(605,614090803558139192279955792038),(606,8781668103664690380938),(607,1139543212379611305),(609,1135043460707270770),(613,1026942224498704541),(617,999917328266371207),(619,9335079445720152088721),(622,1139535515060101308),(624,1044962121505898610),(629,9335174029561080512725),(630,134155586953330),(632,1099002566443196530),(633,1139547610761625714),(634,16624574865262352122691598),(640,23757471843),(641,138555109695602),(642,1139547061005811827),(643,16980386000),(644,118211527385202),(645,1026938922876452978),(646,5050884559070496112407118083448967),(653,129755929460851),(654,1139547610426032242),(656,1121499123834757255),(657,1139547606533513330),(658,71939609680754869359984774),(660,139104597319885),(665,999920076105867378),(666,138548129792097),(667,100616656593031),(668,846779546498056307),(669,127007150415986),(671,134155922456690),(672,923348986836131955),(674,120960709116018),(675,139104060145821),(677,107214867447922),(678,74962293209714411527741616),(679,623997044287575774020696080499),(680,842273747041992818),(681,931039112868091517959456620582),(682,1139547610090717298),(686,16376160370),(687,127558852329586),(689,15369388146),(692,102816619257970),(694,116010692010099),(696,1288055334031802390),(697,869294795520090166),(701,1080990361923018823),(707,138550948593688),(709,1135039063399170220),(721,1139516821147582632),(722,139104932995265),(723,94569275457552),(727,55616343775557155776774280),(731,8523395679932774531207),(754,131953878524016),(757,138555110105300),(780,8191327264457543311495),(781,1026944423119003802),(783,888878731603387024313852297264),(785,9335061429673449226394),(788,1139516820342153361),(795,16912375838),(796,8376917447770183825685918350065698),(797,774711504548929567),(798,2312442300355490579888528234397714),(799,14942159955973048975366),(800,15089733908562725388294),(804,3514655),(805,869298093518168209),(806,76170591776977940905164954),(807,9150666047630171045977),(810,1071952930192629902),(811,106114617516185),(812,136902151053457),(815,3547423),(817,117659288272982),(820,8781492448434943303822),(823,8855504605810728960144),(824,15033630864),(827,10470228112),(831,138553499009120),(835,299601136580997818180438376462),(838,3547447),(839,9335065932174034919618),(840,13872496542762075086873),(841,80273610948675),(845,3547457),(846,999917878962176135),(848,3318099),(849,80273610948638),(854,1035908187906162790),(856,1121528814205984976),(858,76473745632148872733720770),(859,3514703),(862,12886179984),(867,3514711),(869,16175087821),(870,1080944184179867760),(872,309521583996816496009782427728),(873,76171182144857988411244731),(875,869297544366366874),(876,8412728729038313152706),(877,8412715207792929251482),(878,702641815480746012),(880,132506319282349),(882,73752592536779443454320793),(884,134702188167317),(887,138548666589208),(888,102816082608270),(890,136355885326525),(894,3481969),(895,1026940026280878283),(898,3416435),(902,9335137993064527020204),(904,13909353994966253887562),(906,127243907148985244444270679),(909,13208337187767973240879),(912,31131869222130632009891854),(917,9334921798839721664636),(924,869297543762387097),(932,12886179992),(941,121506505072786),(950,299616552525258930575983132742),(954,118761685704851),(966,27112915043),(982,8781474434036165386382),(983,1949911),(985,819735405792378934),(987,837749804301860922),(989,864771402066083904),(990,995412625906122888),(991,125356339462312),(992,138550009200755),(995,8265010632117260648494),(996,125355869692072),(997,9335169526510873321641),(998,126454307012633),(999,106114684657821),(1001,138550009200764),(1009,1134990678645768223),(1011,8412715216039937900698),(1012,626472924513747514806054297794),(1014,139101174341777),(1020,7969817691493336531089),(1022,16913031227),(1037,7121240444704224657556),(1039,96768768483467),(1065,14966702233),(1066,8412584596254762442891),(1068,15369650290),(1070,120960708993171),(1079,126455381295206),(1092,138555109621880),(1094,869296444452053046),(1095,8264925050529462878257),(1096,1639378441399271468),(1097,1504264404458881094),(1099,1026942225639678146),(1100,3383655),(1101,8781492448434943303819),(1102,31435871654537908059422734),(1103,9150621011627119288416),(1106,3449209),(1108,97318054625432),(1109,106114617548957),(1111,8412692696941886718105),(1112,3383599),(1114,13872496542763753201752),(1116,1896081971361808440),(1117,36573843430029008950460454),(1120,3481959),(1121,138552827338838),(1122,614090803816416130059610947782),(1125,11142297321521979711530),(1128,125355869667495),(1131,15973843139),(1133,15033958544),(1135,11437526296992653131814),(1139,139104395853993),(1140,1071983720075436198),(1141,1026944424864137370),(1142,1139534964297400475),(1144,1139543212849643722),(1145,8412584594056007590023),(1146,1139513522008596634),(1147,963850593868234838),(1149,3514721),(1150,3481935),(1151,132504104665257),(1152,16175169731),(1153,131955691233424),(1154,3449143),(1155,1139543211641364653),(1158,8781677096019598573710),(1159,1134987379708313724),(1160,1008886590141939808),(1163,139102986444973),(1164,131951865561200),(1165,122058878435484),(1166,14899970243),(1167,3383607),(1168,36574286156372784414244886),(1171,9335065930524431892674),(1172,3449175),(1174,3383639),(1175,3088727),(1177,131954281152609),(1179,131947905556510),(1180,3547439),(1181,3247018815225808371782),(1184,138554572169328),(1185,139101174358189),(1187,1139536064882999490),(1188,29319845722928921377816598),(1189,9150593972441799458873),(1191,2941271),(1193,138555109081203),(1195,15973753047),(1199,1139516821147631770),(1201,108208011521560239841525790),(1202,122060220686486),(1203,106114483101726),(1205,3383631),(1212,13577312604388260847663),(1213,923324245609709708),(1215,8781492448984833335435),(1217,1035930179346415643),(1218,16711983288),(1225,1116994424628682904),(1227,8191327264458348740758),(1228,16624574905800796888285198),(1234,13208332681418425950255),(1235,130857051578507),(1240,123157785501792),(1244,999917328333758611),(1246,139102985822317),(1247,15101173914),(1248,999920077649698963),(1250,1139532765072941213),(1252,105557411618831),(1254,14899765402),(1256,8412490000869834711177),(1260,1080969470195408960),(1261,3449191),(1262,68917073752780512433815705),(1264,1139516821147566234),(1266,8412728726839155589314),(1267,15168037003),(1268,106115422896285),(1269,9187505493132019597506),(1270,12483190814),(1271,1026944424931295426),(1272,9298028302445965353084),(1273,122059885076619),(1274,1013431975707648145),(1277,1139532765609566362),(1280,123709958062285),(1281,9150598492536249622680),(1286,869297544030929050),(1287,12953518253),(1288,123709958095049),(1293,139103120760986),(1294,102264782872600),(1295,139104597319868),(1296,136905573990569),(1297,8154384215269987958920),(1298,126456722931809),(1299,122059885224090),(1300,851278746333962378),(1302,1013431976714674321),(1304,106115422855322),(1305,1022428728394137754),(1306,31133049948863736691679246),(1307,8412728726838417309849),(1309,864771402066083937),(1310,139104194674893),(1314,71939646596776408078729384),(1316,138550948528144),(1320,1657386792527921249),(1321,74961702850856957110714520),(1323,76473561164708137047490754),(1324,106115221495953),(1328,139101174431901),(1331,106115422945437),(1332,13208413754460270772294),(1334,106114684625033),(1340,138550947733519),(1341,1139543211641249949),(1342,8486322008206566809616),(1343,9150548933144977547322),(1345,102266125484147),(1346,109413756493959),(1349,9187505488733100589209),(1353,1540287703315832914),(1356,1974494),(1362,1040428282691272873),(1363,1892574),(1364,11437373169657520209951),(1366,138548935098393),(1369,846779545893945483),(1375,1818799),(1376,1892577),(1379,4169450606598088638534),(1381,8412728729586524954769),(1383,1892567),(1389,941344690761965702),(1390,15101296856),(1392,1121523865061171353),(1393,123615100291544634567647238),(1395,8412728729037172129949),(1398,100067102228534),(1402,122060287959235),(1404,1139540462862344349),(1407,122060556353675),(1409,1135030261869674527),(1410,8597155617034575487126),(1415,8892402627248079315142),(1416,1085498367919333575),(1417,1085498367919333552),(1418,2908499),(1422,1121522214183026840),(1425,65289816381322892860866696),(1426,139102986281117),(1431,1504383700329660486),(1434,999917878961627271),(1435,9187451419145870164113),(1443,122060556165259),(1444,869298643206905886),(1445,106114684625049),(1447,106114214731921),(1448,106114483200145),(1450,1008900885806448671),(1453,7121294492848293650486),(1454,36574175471422335722389542),(1455,1135012669683630111),(1456,9335169526511208620205),(1457,107215268864025),(1458,1139532765811146906),(1461,75264044999740253590274205),(1462,130856917516441),(1469,1013431976446206097),(1472,9298028294199628144764),(1473,1139534415682797725),(1474,1022423230030520473),(1478,15033958556),(1479,8892348568106947690634),(1480,7969961800084342595720),(1481,1017935575335125146),(1482,1135039063399170237),(1488,132507124932784),(1491,15369765056),(1492,1135033558256771143),(1493,9664061455),(1494,1504258906229702670),(1496,8781677096569555746984),(1497,1121502422503882782),(1498,126449676247070),(1499,11544100894),(1501,105564660367424),(1504,102816283992218),(1505,999910180568653971),(1506,8781690634858845749382),(1508,1035945574924869696),(1511,7969898747490334834823),(1513,1139541562776576173),(1514,139103388950701),(1515,1035929631335964806),(1516,8302034744999134077076),(1520,53199082445646305766228104),(1521,7674638261116592070798),(1527,788210208870621214),(1528,8412728724089973784721),(1530,9335043388333347782801),(1531,15503081502),(1533,126450682830865),(1535,132506319184045),(1536,122060555919499),(1537,111225640025577860217970735),(1538,132503030603806),(1541,1121528814205984944),(1542,999920077649698973),(1543,123157516656694),(1554,1504246260704862239),(1556,15503966383),(1557,74962256325246109491724454),(1558,12322934004627232448526),(1559,9298276032309361516649),(1561,122060287795286),(1565,869295894427836446),(1568,123709823729818),(1571,8892402627797902033067),(1572,37887480772766443021092091777892057224),(1574,596759038360658491652330012787),(1576,68917073748281861346967709),(1578,15235121320),(1579,999920077314154653),(1586,118211661447347),(1588,1135039063466205371),(1589,125357279117483),(1590,999920077112828061),(1593,76473708761184222754242733),(1602,136903225057464),(1614,71938244446040934288015515),(1617,824254950418882710),(1618,138554572750960),(1627,123156846411872),(1637,1504242962169978911),(1638,16913031354),(1641,123151745146895),(1645,7932973744041330139274),(1649,16711983320),(1652,106115489980561),(1655,9150688561780017922200),(1656,106115489964177),(1658,139100771704989),(1660,123617129618052973334986786),(1663,8781690634858845749391),(1664,1504313883556061254),(1672,68917073752784909808935057),(1673,68917073752772812697968785),(1680,68917073752787109503582361),(1688,123709823795354),(1692,68917073752787108832157841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d9420a80d10611 0x31b43478c0d0ab6 0x8d4242831b0272 0x201c0c384e309b6) (w 0x61e3fb81810c1a 0x10540bb88af0ea1 0x1e442108159018a 0x286c4fd831b09a2)) (q (w 0x8d43068139100e 0x1fec0c087f70ffe 0x5dc3c84181830e 0xec65a8888c830f) (w 0x1dc21dcc3210676 0x11f60c1842189a2 0x1d4423e84c50ff5 0x5b424b87fa88fb))) (q (q (w 0x1e443fb87ff02e2 0x1086210847d090b 0x135c60783b90fe5 0x1dc21dcc7f70ffe) (w 0xf921dcc3b9090a 0x5ac3c8447d89fe 0x12161dc87510ee2 0x27d419081150c5d)) (q (w 0x5d43fd87f309c6 0x1d44242879102ee 0x10843fb87ff0772 0x28dc08b8bd8822b) (w 0x1fec56e833b09c6 0x5cc0bd83210ea2 0x1fdc3ff87910112 0xee608a872f0842)))) (q (q (q (w 0xee43b8816d0f21 0x1cba08ac1150e5e 0x5b43a887fb049a 0x1ffc3c8816b02e2) (w 0x1fea126c7710fee 0x2b2a1dcc77108e2 0x6fa210c7f70ffe 0x1cbc3fb87ff112e)) (q (w 0x38c0b5875102da 0x5b439787ff049a 0xee43fb816b0ea2 0x13f2071c7910ee2) (w 0x1fca066ca37019a 0x9362b981bf981e 0x294055806f019a 0xee607187f70ffe))) (q (q (w 0x38c0a68337037d 0x303c19f87f2829b 0xa8c5f840a18142 0x1ffc1e080a1146e) (w 0x932050c0e30fee 0x284051824d9a26 0x38c3fb87ff0772 0xcdc5a78b5a8143)) (q (w 0x28404e8c0f0fe6 0x1ffc3fb80e31a26 0xa8e01387b2813b 0x28da1dcc057018e) (w 0x15cc05642ad855a 0xcdc5a781ee88e3 0x303c3f984710132 0x1ffc3d980c7055a))))) (q (q (q (q (w 0x49404e80e30fee 0x266050811b004e 0x15c08281810859 0x9c04c800b00b6) (w 0x15e05081250236 0x2663f98d13181d 0x38c3fb87ff0499 0x1bc066814c8143)) (q (w 0x38c3fb87ff015a 0x15e0508057013a 0x15cc5ad8c4902bd 0x38c3fb87ff05ba) (w 0x2bb204ec1170222 0x2fc417380ad03c6 0x1fdc3ff80a1814e 0x15c607836301c6))) (q (q (w 0x28dc60740cd8fe6 0x1fdc3ff80cd0223 0x1bc08840cd8fe6 0x1fdc3ff87f3019a) (w 0x1b404e40cd81c6 0x15c07180cd111a 0x1b44468098813b 0x15c07187f70ffe)) (q (w 0x4d415180a28133 0x31c576832703c6 0x1354173815702be 0x4543fb87ff014e) (w 0x2641968c0f01c6 0x552063c0570216 0x15cc5ad80a30772 0x33608580e305ba)))) (q (q (q (w 0x1ffc050c0a1181d 0x1fcc06380e30fee 0x31e02b8099019a 0x1fdc3ff832d0141) (w 0x47406b809900ae 0x266071809d018e 0x2643f983b100ad 0x2d6c0df405781c6)) (q (w 0x108402b803f01c6 0x1ffc26580e28133 0x2763fb80570082 0x2860898573066d) (w 0x1b404f888d066d 0x1fcc050809d02be 0x15c2108099181e 0x299c09f405781c6))) (q (q (w 0x27607181150133 0x1e440bd8d210ff5 0x223418e815f00e2 0x38c3fb87ff013a) (w 0x15c04480570e5e 0x64426387fa813b 0x15c39780e30fe6 0x131c1fc409f813a)) (q (w 0x28604e805701c6 0xe4c09281071119 0x38c050814107ea 0x1fdc44b809f00ae) (w 0x27e04e83bd0ffe 0x1e42050c4d913b9 0x27c05087fb02f6 0x38c3fb87ff013a)))))) (q (q (q (q (q (w 0x2b7204ec0570e5e 0x1e440bd87fb098e 0x27e02b872f01c6 0x45404f81170131) (w 0x38c02b8089013a 0x22ac32b8aec80af 0x15c00c81bf01c6 0x4fa02bc05709c6)) (q (w 0x4543fb87ff0176 0x138c27c408981c6 0x2240c387fa8133 0x151202bc0570ea2) (w 0x15f451b40898742 0xc8427b82e90c62 0x18c204ec4db09c6 0x138c18d82ed077e))) (q (q (w 0x2861f680dc813f 0x2c4c13b82750649 0x131426885850b1a 0x161448081af128e) (w 0x88c2c68c72818f 0xe542c280c70c62 0x16140638631043a 0x150c3f485b0818f)) (q (w 0x13342ae82230d6a 0x31c16a841109e6 0xe2063c585035e 0x336063842f0dc2) (w 0x225c1328b6d05c9 0x3342c786b11816 0x251c2a181ab0556 0x13142c281af1202)))) (q (q (q (w 0xe2066c0c7055e 0x7d2066c0cd120e 0xd4c18c842f16c2 0x2e3206ec0c7019a) (w 0x139c22740e382ce 0x163c46b80e28223 0x3341a9832301ba 0x16140d780c7055e)) (q (w 0x3365888b0e818f 0x240078a3b1079 0x38e00983a481bb 0x44e43182250f41) (w 0x3bc1b480410159 0x536264813f84fe 0x606005801300e6 0xd742c183bd0a99))) (q (q (w 0x2a20c3c27f0b4a 0xf5c0c381130302 0x2e340198115018e 0x534253418189a2) (w 0x61c03981810f3a 0xcc08a80c70226 0x2c2688b8d07ae 0xd4092414d8026)) (q (w 0xb74006418191e6 0x6444e881248323 0x10a421881810d46 0x4fc020818e8303) (w 0x129c0c080ef06d2 0x44c0a687990f3a 0x31c1eb818704fe 0x6065c68033022a))))) (q (q (q (q (w 0x1b720c7c191067d 0x2f820dfc91102e2 0xd409f87bd004e 0x63c03981bf0012) (w 0x45406381810152 0x44c019827f030e 0x9e0a68b8d07ae 0x44e488817b0029)) (q (w 0x2eda013c4d1004d 0x131405441158cae 0x129c3ce413f89a2 0x6063088772829b) (w 0x4fc26884c50299 0x61e26283d6827f 0x3c00981bf0f31 0x184c395418f8012))) (q (q (w 0x7bc0b889b083df 0x4520c0c1ef0302 0x6044f641f59286 0x4fc2628b8d03de) (w 0x864311413f830e 0x36406282268303 0x2a4a062c4330dd2 0x24b41ed8639083a)) (q (w 0x33c064850a81b3 0xda2067c4930586 0x1b2c2bb8465019a 0x106c54940cd87da) (w 0xee01d811a830f 0x16a45d0827f07e9 0x144c288836506c2 0x16c41f885a68237)))) (q (q (q (w 0x6bc0d6824f04ae 0x96443885130a22 0xb1c4c2828483df 0x338a10cc1af035a) (w 0x303210ecb1d091a 0x1c6a111c4e3098e 0x138443785310c3e 0x6c0f78a9910e2)) (q (w 0x86410e821b10ea 0x13b427886630ffe 0x117c3e987c10172 0x14541b0850f09c6) (w 0x6b45dd85130a22 0xdc45ae40b9835e 0x164c52241ef8372 0x86628881ad0a1e))) (q (q (w 0x216205cc0b9174d 0x168c541856301d2 0x6b40d780b90066 0x1db430b86d081d3) (w 0x864437837107b6 0x86c43a86630196 0x21641fe840118ca 0x144c28787c10ac6)) (q (w 0x1f4c27480b90066 0x21c40d781ad01d2 0x3a40d781ad075a 0x32c274811a8197) (w 0x32e065858d0172 0x21c443785310661 0x2a6410c887501d6 0x13b41fe84010cc6))))))) (q (q (q (q (q (q (w 0x117c3e083c710b2 0x1ffc28a850f09c6 0xcc06588630036 0x6bc0d68bb70172) (w 0x32c03288628173 0xc5426b40b98172 0x138c12840cb8172 0x46e51d891081d3)) (q (w 0x20ba0d6c92f0bed 0x44c35141af82fa 0x1e4c0bb87528433 0x87605c82288437) (w 0x10c42f5829b07bd 0x25ea0aac15b02aa 0x2e400788af00d6 0x3fc082810d026e))) (q (q (w 0x792035c0330006 0xcc00180ff021e 0x56e05c8854821b 0x3fc087810d0676) (w 0x642086c0330006 0x3fc086812500d2 0x2e403580330006 0x436272801880d3)) (q (w 0x27ec02a8ae102a9 0xedc216806107c2 0x27a411a40558066 0x4340f38055053a) (w 0x42c19b800d04ce 0x41450780b90066 0x3fc034810b00d6 0x300202ac0330006)))) (q (q (q (w 0x3fc0828657021a 0x5440ad80330006 0xe09b806900aa 0x23fa02ac0b90211) (w 0x22ac5d8406185ba 0x6a2034c0b90b22 0xda2035c0f715ea 0x2e437f41098172)) (q (w 0x43605c88ae8217 0x2792087c0b911d5 0x2e446241558172 0x6a605c89ea82b7) (w 0x420f2c0b9146d 0x2e400640118172 0x1e05c8006801b 0x225a112c0b914ad))) (q (q (w 0x2e426542298172 0x94605c8a8a849b 0x1efa132c0b90915 0x2e43f342778172) (w 0xa1605c84a284ff 0x2ec214dc0b917e1 0x2e41c442a38172 0x4b605c812c855b)) (q (w 0x2daa157c0b91a71 0x2e468942c38172 0xb9605c87c885ab 0x1b6a174c0b907cd) (w 0x2e44f742ed8172 0xc8e05c8c508633 0x3ba192c0b915cd 0x2e462440ef8172))))) (q (q (q (q (w 0xcb605c890c864f 0x31aa0a0c0b90281 0x2e426b43318172 0x12605c8048866f) (w 0x23421a9c0b90849 0x2e430d43618172 0xda605c88f286cb 0xe2a1c4c0b90a19)) (q (w 0x2e405d438b8172 0x29e05c80a68177 0x8b204dc0b90135 0x2e40c6422d8172) (w 0xe9605c8aca831b 0x59a1aac0b906a9 0x2e406141678172 0xec605c89dc8187))) (q (q (w 0x2721dcc0b91a21 0x2e4071409d8172 0x64605c819081c7 0x1b62067c0b9019d) (w 0x2e406643bd8172 0x33645581148173 0xd1e41b80eb068d 0x1a21dfc6f507bd)) (q (w 0x1d5c034c26f0cae 0x9be0be81771042 0x14f45528c470905 0x9bc41d43c78b1e) (w 0x9bc0b8877684df 0x5dc3ab426f9076 0x138c41d826f0032 0xf86307880a84df)))) (q (q (q (w 0x9be3cb826f1531 0x1e5a1f3c60f109d 0xd0c4d243f59996 0xcdc3ab43f98692) (w 0x5f40ba87351076 0x29c41d440182f2 0xd7c0bc817d0e6a 0xd7e41083410f2e)) (q (w 0xfd2200c3410801 0xfe41fac6eb0d6e 0xd141a185931082 0x1d5c0bb883a87f3) (w 0x104642984e30f2e 0x1f6c20883f90c69 0xd1e1a3879687f3 0xe44258a69129e))) (q (q (w 0x9bc42283490686 0x13140aa80e48823 0x1adc449883b0126 0x29a420886eb076e) (w 0xe4307884b109e 0xd141a1880b0c22 0x211442083490682 0x2afc1fc441184de)) (q (w 0x6243bb441b89ce 0x62626284d11076 0x108620d86c7068d 0xf4c3598929068d) (w 0xfe41a286f100ea 0x147c0d9841b0822 0xd0c1a484210dd6 0x10043cb44119082)))))) (q (q (q (q (q (w 0x213c1fc82e31042 0xb8e308880b0c1a 0x2f4c0e183611855 0x165c05082070a3a) (w 0x138c15240a187da 0x224c1e6883b07aa 0x1b1447e83450686 0x33c51e83470136)) (q (w 0x284405860f109e 0x2114155834107da 0xb8c1fc859704de 0x108c1f340a18822) (w 0x1a4c0e688e90212 0x24c21c8aff1016 0x164c27183410a7e 0x2843fa83ed04aa))) (q (q (w 0x4241d084bc8387 0x73411788e90062 0x9542c983410d26 0xc605087f507da) (w 0xc41d389a71881 0xfb42c981c30816 0xc42b483e08387 0x70c26284c1109e)) (q (w 0x138c61480a10fea 0xd0c1fa8a688063 0x1f6c4208349068a 0x138c019835e8387) (w 0xc403281c31096 0x2112018c0a10fea 0x138c01881cd9532 0xcc0be88208063)))) (q (q (q (w 0xc441d80a10fea 0x5f43cb40318f2e 0x1fd401988211076 0x956560822f8142) (w 0x1a3c27583890d25 0x70c0c4884b168e 0xcc41083410b32 0x1394233825501f6)) (q (w 0x1fd4306884f045e 0xc4308880b0142 0x3ee11784e5039a 0x62442581a909ed) (w 0x213c27181c308d6 0x8bc01883410c1a 0x9bc42280fb04aa 0x2843fa80331042))) (q (q (w 0xfda018c22f00ca 0xcdc04f84f90282 0x27e26d84e31422 0xcf2050c5930a49) (w 0x7f412483950456 0x6ac4c9801904c2 0x16b207dc03309c6 0x139402a418981de)) (q (w 0x1a0e6c3590387 0x131c27e422b8a42 0x4f41058498845f 0xbe01783808493) (w 0x21b43d581770ddd 0x243c4df80f704ab 0x2144202840f0212 0xbc088826f8c1a))))) (q (q (q (q (w 0x21b2017cacf08b6 0x1f8c5bd811182ee 0x243c07b87ab0dde 0x2ab2152c60d09ce) (w 0x1eac0bb886d0446 0xa9420780f30dde 0x183414f845b005e 0x116c2738452805f)) (q (w 0x26fc17683ca85c7 0x115c1bb81090742 0x101422d885109ce 0x103c487860d05c6) (w 0xbe306802f05c6 0x1da43a380351645 0xb8e3c4816b02da 0xd06306845b06c6))) (q (q (w 0x115c20283770211 0x2144273834108a6 0x4ec09c860d08b6 0xd06306829f0f56) (w 0xd0e07b8aad0ddd 0x4e409d890f0682 0xbe306829f005e 0x9221a0c13d0931)) (q (w 0xbe14f802f0016 0x2e4c1838b950ad5 0x92610583a71532 0x1c11582d70525) (w 0x4241d089bf0a82 0x1a7422b8405150a 0x92448780fd0c32 0x10bc306885109ce)))) (q (q (q (w 0xbc3ba829f159e 0x5bc3d540fd88b6 0x20d407e81390f12 0x183414f802f0066) (w 0x101414d84fc805f 0x21b423d8223098e 0x5e40be87690e8e 0x214414f80f902ea)) (q (w 0x1eac3068033106a 0xab442e40f98c1a 0xc2c24c80c90ada 0xe8407c829f09ce) (w 0x1a740aa83ca81fb 0x18341d0885109ce 0x4e409d84ab121e 0x18341d3829f01fa))) (q (q (w 0x26e407c834081fb 0x4ee273829f01fa 0x2a642c583110a71 0x1bbc3d58175106a) (w 0x1a74202810909a6 0x3e4428813b121e 0x3f44dc851b0c1a 0x2ab209dc4e7053e)) (q (w 0x8ae14f860d0272 0x4ec08686ef0932 0x26e430680f910a2 0x4ee273829f01fa) (w 0xf2c115846f0ed1 0x52c1e18c570962 0xa7c07e851b0c1a 0x115a07ec13b09ce)))))))) (q (q (q (q (q (q (q (w 0x10140848377054a 0x21440ce84e70d3a 0x3f414f820b0c1a 0x55408682548277) (w 0x139c4dc88510276 0x67209dc60d053e 0x214427389b90686 0x183407e829f0416)) (q (w 0x139c4dc819d05c6 0x3f414f820b10a2 0x18343d5813b06c6 0x139c258829f0272) (w 0x9bc2db854e8457 0x67434e84a106ba 0x82c30688511372 0x8ac27380fd053e))) (q (q (w 0x1134217422b8276 0x67434e822b0d96 0x183442884e71372 0x4ec07e829f0416) (w 0x926023823a8457 0x315c3c442558372 0x23ec2778183096e 0x164c43f82550cf2)) (q (w 0x2a644a083db0f5e 0x994240886d0dde 0x3e4403802f0456 0x139c103801b03e2) (w 0x3f414f860d10a2 0x154c4a0422b8276 0x229428b842f0d96 0x33e4379425593b6)))) (q (q (q (w 0x168410a82659122 0x17bc137c3db14a2 0x21dc3e885b90562 0x24141d480f9100e) (w 0x254c33a88b10dee 0x1834436813b0456 0xa2c4f48b028527 0x11641fe85bf0f56)) (q (w 0x13fc149810301ee 0x2a644ab894102b6 0x95443f859306f6 0x26e40ce80f9005e) (w 0x82c306885109ce 0x254c09d835d01fa 0x19cc382829f0456 0x17da081c675114a))) (q (q (w 0x14bc4a0886d04de 0xdec2958a9912ae 0x6cc0dc887f0b26 0x22c445286f70206) (w 0xbc43b87d10cea 0x81c00d80f9100e 0x214427389b9033a 0xea407e820b0c1a)) (q (w 0xa7c11589530276 0xa744f483ca8207 0x6e443f859312ae 0x81c00d80f9100e) (w 0x3f430684e71372 0x7c40818249053e 0xa7c30682070036 0x16e445c410381fa))))) (q (q (q (q (w 0xb2c11d86870cea 0x3e4403802f008e 0x3f4103801b03e2 0x20d41158953053e) (w 0x720adc60d0206 0x90c12b874701de 0x24e40238237049e 0x14bc2ac85f70e32)) (q (w 0x164c1bd852b0a5a 0x56c0d981b910fe 0x81c00d81f1005e 0x214427389b9033a) (w 0xd8c07e829f0416 0x40c41a82cb0276 0x254c30680f9100e 0x15844ab401d8456))) (q (q (w 0x21b2017c0fd003a 0x18343a3802f02f6 0x4e414e86d6805f 0x13a40be8b03106a) (w 0x1407c860d053e 0x214405d8aac808f 0x21b41d286ef01f3 0x2144273802f008e)) (q (w 0x21b2017c60d053e 0xab2023c17701f2 0x103c023876919b6 0x139c017890f10ba) (w 0xe8414f820b10a2 0x1eac306801d01fa 0x6ac0eb401d8c1a 0x1ccc0b98794805f)))) (q (q (q (w 0x1d62023c18b0eaa 0x37207ec79916c6 0x28b40aa41038026 0x1c3c61785f68277) (w 0x105c43f8639110a 0xa141ea83f1059e 0x13e4445810908b6 0x28b414f8a1109ee)) (q (w 0x1d1c07c84c7014e 0x1eac0bb817310da 0xc443088510fa2 0x4443d540f9955a) (w 0x1543a3411189c6 0x2ab40bb817310da 0x3e402ac8510f56 0x24c0aa40f98222))) (q (q (w 0x1162088c3b701ca 0x138c1eb415b876e 0x2e440f4811e8317 0xe920d9c0d508f6) (w 0x219c3a081d789c6 0x1e9448c817102da 0x4cc00981e98f06 0x8ac4fd8ca48457)) (q (w 0x90e00981e90826 0x141f78a33044d 0x104c25a82430026 0x76a121c00b0456) (w 0x92612181db89c6 0x2f540c58b4f08d9 0xb3c3b1885314c2 0x200c44182c70506)))))) (q (q (q (q (q (w 0xa5c2038803061e 0x220c3d2885b0516 0x138c27380390c9e 0x92465285d30486) (w 0x1d8c5c2828284ab 0x1a442fa87830036 0x2304387817107d2 0x3ac08c86c5125a)) (q (w 0x95e27f88830556 0x95c4018033035d 0x95411383ed10f6 0x219c42d84130ba6) (w 0x92401c864f0f4a 0x6be12184e309ce 0x230455485ef0a31 0x46436486c50d1a))) (q (q (w 0x15ec40180eb04ae 0xa2c14b84ff10f6 0x6bc1ef83cf0a7e 0x92401c88830c9e) (w 0x138c42d88670f4a 0x6be209824309ce 0xab2121c5610c69 0x90c25a424981e6)) (q (w 0xc1c0ed80d10456 0x34611583050456 0x4c4a0831b03d1 0x6bc2f280d1035e) (w 0x30e06184f681a3 0x3214215829b07ed 0xb840d284fb1402 0xc400041a5891a)))) (q (q (q (w 0x6be018863e8003 0x2b8a0edc0310c81 0xc405a422b8062 0x90e0188638816b) (w 0x1542018c03101b1 0x30c27d40d98272 0x138c50840c388f6 0x59e18a816684ab)) (q (w 0x532001c00b0005 0x165432a400b8152 0x53618a89268153 0xba096c3150259) (w 0x165c0e5402f8b2a 0x10e0d580428397 0x23e46d808f0d79 0x1e9439483e30f45))) (q (q (w 0x17c0bd867e8357 0x5f441a42579492 0x20d40fd89f084df 0x5f41e587470ed2) (w 0x21b43d5817b02ee 0x12ba142c4e30507 0xd41dd4293876e 0xab623d8a00854b)) (q (w 0x1da40be8b811069 0xf2c0bd874702ee 0x1da2158c7ab10da 0xac42728055055a) (w 0xac65c083ca855b 0xac427282e90761 0xa0a158c2ad10a2 0xee4436428389ca))))) (q (q (q (q (w 0xac441a8b5f02fa 0x1543b4810d0f56 0xac642882ad0506 0x5ec3c483ff10d9) (w 0x434158874702da 0xab414180550ed2 0x1d8a02ac7ab10a2 0x5f40ba886705aa)) (q (w 0x1e94423821300a2 0x1841bf4051905e 0x1862748671020e 0x41e3a0817b0f49) (w 0x84e45586570b4d 0xa0e404817d0f25 0xf72137c26f0f55 0x81c05042ad98aa))) (q (q (w 0x81e2a5819c8143 0x832158c28d0339 0xac410382030a76 0x6741a6834b0342) (w 0x6c2103c2010407 0xd2c2c9852d038a 0x6c6103819d0342 0x6740d0834b0141)) (q (w 0x3fa050c2030362 0x3fe4b28af508f6 0x68411383011399 0x6c6319819d069e) (w 0x247409c813f10a1 0x674319860d139a 0xc5441e41b18362 0x183c4288555012e)))) (q (q (q (w 0x1edc1a781a10a96 0x6c42ca8b8f051a 0x6741a681a10c66 0xe6400d41b18142) (w 0xd340d08c4c838b 0x208c3d780288407 0xc5437b891112f2 0x6e40e2823b1162)) (q (w 0x1b342b2856f0036 0xd640d082030da6 0x1ab40f887b3069a 0xd340d884bd0142) (w 0x3720e2c1a1033a 0x6740e2803309c6 0x10620e2c1b10c6a 0x3ac3908169016e))) (q (q (w 0x192435083990d46 0x8ea101c3710d8e 0x1bb449c82078732 0x139c07f420d8372) (w 0xfa4101878c81ff 0x1ecc10680ff11ee 0x6841a684bd088e 0x1ab40d8801b038a)) (q (w 0x80e0f8819d0142 0x7c41018679040d 0x1ab422387b30372 0x71425e801b0142) (w 0x6741a681a10362 0x2eb407582868407 0xa2c390420786e2 0x23dc4b2822701b6))))))) (q (q (q (q (q (q (w 0x5dc3ac8019040e 0x19d433c89290d6e 0x68435183990476 0x6c3d981b9069e) (w 0x111c0f882031222 0x6741a681b1097a 0x28435681c50342 0x7541f98be28407)) (q (w 0x9b43ac824b00d2 0x63c06e81770066 0x1a8c1ac83571222 0xb445eb824a80d3) (w 0x333206ec03304da 0x756034818f862a 0x1a411180dd03a5 0x1a8c03a834f03aa))) (q (q (w 0x67435180790e6e 0x1a605082030362 0x1e648e84d11235 0x2eb41ed88f1108d) (w 0x68403c84e711ee 0x6c405086ad069a 0x6740c7891100d2 0x37637b859a80d3)) (q (w 0x1b344b583db0a62 0x23c4034884d0ade 0x2444666803911ae 0x6741a681a1031e) (w 0x23405086ad0362 0x236a034c203033a 0x21a046c26304c2 0x18ec06640a184d2)))) (q (q (q (w 0xcf4136808d07d6 0x35c084408d8cae 0x2be0578792819b 0x8720cec1d9094d) (w 0x74e02f81b18272 0x6760bb84a7033a 0x8d20eac6591875 0x2ecc0ea420385d6)) (q (w 0x19c425381d596a2 0xb342748177033a 0x91c3ae419d89d2 0x1e640b98736840f) (w 0x151426e80ce841b 0x80c33f832109a2 0x80e01984e705d6 0x67410181cf1021))) (q (q (w 0x2400980fe8407 0xcc10180ff8386 0x32dc01980fe8407 0x674101827304f2) (w 0x5541fd8a2c81ff 0x80e3cc84e708ee 0x80c27b8b7b07f5 0x11dc5bd420389ce)) (q (w 0x4ec27b422389ce 0x5ac3bc831909ce 0x3fc00582230406 0x19da07fc19d040e) (w 0x4ee07f8671098e 0x11e404ec0330139 0x80c00e85448407 0x13dc27c8155076a))))) (q (q (q (q (w 0x19dc338820d0276 0x139c0ce820701fe 0x139c23d83fe81ff 0x67630687888277) (w 0x72061c4e70185 0x4ec09080c3098a 0x139c07f847b09ee 0x48607f847b06aa)) (q (w 0x80e07b8003034d 0x1f4a103cb4f01fd 0x1834067420d863a 0xc8418e820d18aa) (w 0x73c19e82070066 0x12413b8302841b 0x88e106820704e6 0xcc2738235019d))) (q (q (w 0x9cc103822318aa 0xc841d640cf841a 0x83413980cf0626 0x5c465b40cf840e) (w 0x33c4103c2c5176e 0x33c09080ff0c96 0xb744b38206841b 0x88e067812101fe)) (q (w 0x29645db4205840a 0x10ba102c223040a 0x832111c70d097e 0x81a123c121057a) (w 0x3fc123824b969e 0x2f2123c0cf0242 0x91c1258171063e 0x83409080cf01fe)))) (q (q (q (w 0xc441254205840a 0x48406780ff040a 0x44c3cc40cf841a 0x44e004800f0026) (w 0x3dc1b4803b000d 0x3cc00182188077 0x48406783d701fe 0xb745aa8b48840b)) (q (w 0x862106c3d7063a 0x4de1eb81370266 0xec102820d0089 0x33c1eb80ff063a) (w 0x265c08440458242 0x43408e803d004a 0x4dc07b803b00e2 0x139c022815902be))) (q (q (w 0x33c08983d701fe 0x3dc5e7403b8242 0x206c0c8403d88fe 0x1144207833d0432) (w 0xd4c08e820d071a 0x11fc01e8205026e 0x3fc273824d099e 0x484067811307ae)) (q (w 0x18465b403b8076 0xf613d83d704ea 0x116003800d0431 0xec06a803d1696) (w 0x48406783d701fe 0x33c1eb803d0f9e 0x14d4436403d8242 0xb841018b0480c3)))))) (q (q (q (q (q (w 0x13a038c48115c2 0x139c0918457004a 0x94001806a804b 0xb845708071008a) (w 0x35408984e70902 0x33c1eb80ff0076 0x3dc10240038242 0x184c12b402581fe)) (q (w 0x48406783d714ce 0x1cfc0bd81aa809f 0x74126808880d7 0x44c1eb81090c26) (w 0x1bdc0c9806a80e3 0x1acc4b588a513b6 0xdd40488bab07a2 0x115c1b58071070a))) (q (q (w 0xc17f80d709ce 0x41c08b82c7004a 0x114455801b007a 0xec06a804f05ba) (w 0x48406783d701fe 0x227c1be889c80d7 0x1dc2738aa710ca 0xc455801b111e)) (q (w 0x219c39d879d0066 0x114035845706d6 0xf5c01e80d505ba 0x13c08b8121019e) (w 0x9427380ff0076 0x8740a38916809f 0x56a035c7390b46 0x6e4308889d06d6)))) (q (q (q (w 0x94273807704b6 0x227c43288110e76 0x184035879d159e 0x3fc1eb803b009e) (w 0x219c067803300ae 0xe0018121007a 0xc00d80870f8d 0xe09080cf009e)) (q (w 0xcf416e866f0a8d 0xc046803d0676 0x13c03083d70642 0xe07f8121019e) (w 0x130a012c6571505 0x28a01dc1a1033e 0x11a01ec0ab0782 0x2423d8155039a))) (q (q (w 0x13e00180e108e6 0xa2446d82a50219 0x240018545009e 0xa22027c25308e6) (w 0x13c191824d08fe 0x2400180e108e6 0x2e34269824c809f 0x2400184e70512)) (q (w 0x1841de84fa80c3 0x13e2030c00909ce 0x315a035c06109ce 0x8d40018b8d09ce) (w 0x13c00484e7021a 0x1ac1448b8d00c2 0xddc1cd404f8006 0x1bc0368109000e))))) (q (q (q (q (w 0x2cd405240618012 0x47409180d700c2 0x236c07b8035009e 0x139c0358289171a) (w 0x2894432404f8006 0x1ae141881080c3 0x1af423d832509ed 0xc273804711b6)) (q (w 0x1c602783930012 0xd414481c30e91 0x1c6004800300e2 0x1de3a481c3008d) (w 0x4ec043c0090006 0x2243ad84f68113 0x21c07b847b023a 0x21e038800509ce))) (q (q (w 0x78c024814b08e5 0x134c084803d0246 0x3dc08e80d7166a 0x245c6828900e2) (w 0xc46d84e7009e 0x42c6364049810e 0x24114847509ce 0xa240248b8d009e)) (q (w 0x1512038c003010e 0x11d40858071046a 0xa245c680490452 0x139c004804f010e) (w 0x60402a40498006 0x139c079840f0266 0x13e0018b8d0512 0x70a02ac26f10d9)))) (q (q (q (w 0x2d7c3d54071801e 0x1dcc0b78792810f 0x2e440d98ada8113 0x23623d804901e6) (w 0x1a8c00a81790f75 0x2464998866802b 0x1da051c0c11065 0xc144807781fa)) (q (w 0x29446018826814b 0x131c07240c18a62 0x139c21b80e11866 0x296052847b0006) (w 0x8d430880890591 0x13c16c811a8113 0x384052806b0c1e 0x12400184e70112))) (q (q (w 0x142402d82b2809f 0x924126811b0082 0xedc149842d144e 0xa2402484e70272) (w 0xc08188db171a 0x4d4559405b809e 0x1b418b81290236 0x2e34144804f0092)) (q (w 0x13a036c00311b6 0xc6c00e40a5860e 0x2e3409a805b014a 0x13c105804f0006) (w 0xe8c0f1832680b7 0x3540ab8011007e 0x16c08d813101e6 0x2e34144804f0092))))))))) (q (q (q (q (q (q (q (q (w 0x1b4001810311b6 0x38c01f801080b7 0x16c033806f0236 0xa245c688db00da) (w 0x13ea02dc0490006 0x10dc61984090536 0x65a033c47b09ce 0x30cc03386a30772)) (q (w 0x12400184e7086e 0x13ea033c05b08f6 0x19c35e8015011a 0x12400184e708f6) (w 0x16c001807700b6 0x38402d8071002b 0x2ec35e40498006 0x54007805b0092))) (q (q (w 0xf2001c003009e 0x15f4221401583ce 0x4355839e807b 0xadc14583288003) (w 0x1df2024c1b907d2 0x7640e9404f89a2 0x60c0bb876b0512 0x7640d8867e80b7)) (q (w 0x138c02d82890016 0x1d5427182ba80b7 0x764005406780b6 0x161a036c06709c6) (w 0x19c271800b0362 0xa2202dc05b00da 0xa4142406789c6 0x984017406d8c1a)))) (q (q (q (w 0x7ec32c8cb680df 0x16c16d800b0ce2 0x1ba02dc4e300ce 0x33d403540678066) (w 0x2e343068611050a 0x1c613583c680df 0x34423684450d99 0x1bc00c40778c66)) (q (w 0xa7a037c4e300b6 0x9b45a782a30fda 0x1bc02d86330316 0x1c1b08bc4811b) (w 0x460088044814b 0x11627386330149 0x1bc04688ab0049 0x1bc036805b0032))) (q (q (w 0x1e8a012c4e309ce 0x622036c72900f6 0x47a037c63304e2 0xb4c0cd82270192) (w 0x12941738bd5018a 0x279c25d81cb069a 0x1140e48bff03e6 0x139c31983ed07ba)) (q (w 0x23602d8019004a 0x112037c46500dd 0xce403e404598aa 0x6401284e70382) (w 0xe40c5808d00b6 0x126c0ae85ea80fb 0x2c45ea85670952 0xf740fe81c903e6))))) (q (q (q (q (w 0x94273863307da 0x1f4022805b0032 0x134431540458072 0xfb403884ba80fb) (w 0x640e0802509ce 0x11601c804500b6 0x9dc15684a5044d 0x1c6012863318aa)) (q (w 0x23607084d1164a 0x9a440f80690489 0x236c02d80190c66 0x328c29b81bd01e2) (w 0x16c00c808d00d3 0x3c409980d2811b 0x20401d8413052e 0x236c0388263066a))) (q (q (w 0x140c02d801901c2 0x640348025011a 0x3ac02b406980b6 0x942bb806e8103) (w 0xba037c05b0032 0xbe02d8019042e 0x236022806900e2 0x94312855703e5)) (q (w 0x1843888448814b 0x1dc273801f047e 0xe740378045005e 0x12cc052807d0ba6) (w 0x4cc06a81590826 0x152c134881f034e 0x6446d8339004a 0x1a404684d100b6)))) (q (q (q (w 0xdcc1e940b181c2 0x248434d896b0666 0x1c64387808106e2 0x21ac3fd894b113e) (w 0x8f4413879d10ca 0x29403e85d30162 0x564259830d073a 0x384268813301aa)) (q (w 0x207c03b81a70826 0xbc04682690672 0x6431988db00de 0x114273801f00b6) (w 0xbe01280690a96 0xbc142860f00d5 0xfbc5e0402f8072 0x19a4131808b193a))) (q (q (w 0x9431981f91136 0xaa022c05b0032 0x2eec015c97f0672 0x14c319817d00ba) (w 0x4e408188db008a 0x64017802501c2 0x9a4015405380b6 0x4e40228053196e)) (q (w 0xbc07088db0206 0x16c00c80250c66 0xcfc07d82a28057 0x18cc0c5826d169e) (w 0xac02d8019004a 0x22ac32b8070804b 0xac02d8019005f 0xbc0c54025804a)))))) (q (q (q (q (q (w 0x16c00c80250706 0x76c37140198056 0x138c00c40258a02 0x2a62015cabf0033) (w 0x64553402f8032 0x23a406681ea808b 0x14e04d83ed0abe 0x18d202dc02b0035)) (q (w 0xfc404c405d8032 0x782034c019011e 0x954529406b8f96 0x136c19b81c30536) (w 0x1314027406f8032 0x1d8419b873e809f 0x1314088407190ca 0xeac026800080ef))) (q (q (w 0x142000cbad07a6 0xd941b3404d8032 0x3ba028c01900f2 0x1e62bb88e708ca) (w 0x1afc35989290831 0x58c095822b0002 0xc00f837102c2 0x227407a837c8003)) (q (w 0x78c00d8123010a 0x6040a1824f04d2 0x10fc220845b07fa 0xdc446d8289006a) (w 0x64001801f00c2 0x6c05080aa80fb 0x197c0b4857100ea 0xa2401a807d0d92)))) (q (q (q (w 0x1c5c45a407d91b6 0xe7431781d10ba6 0xff40c084ad028a 0x22e00c8003003e) (w 0x1bf4315856f0181 0x2a4c3b686c50ba6 0x1fe400d845b0116 0x59404082a9157e)) (q (w 0x46c46d828901b6 0xdc4070848f1802 0x20600c8003003e 0x1bdc31585d3057d) (w 0x1acc4b5856f114a 0xafa045c3cd158e 0x1bf4387859b137a 0xff422086c5125a))) (q (q (w 0xf54045839d095a 0xdc4000808100fa 0x8fc0308003003e 0x46c00b88110f8a) (w 0x219c44f848f1802 0x13c5928cb700f2 0x40c46d80e102de 0x1140be80890cfe)) (q (w 0x1c415c40178032 0x14a420688ec809f 0x240c084814d00e3 0x9540288b83164a) (w 0x131c0c78a490a0e 0x1f600c808901c2 0xdc4256839d0115 0xf54051840b0a62))))) (q (q (q (q (w 0x141c065806f009a 0x3842638003003e 0xb542c3406f8032 0x131c034807d00de) (w 0x63c027808901c2 0x5e40ba817d002e 0x2eea00bc019008a 0x13444118a7b00f2)) (q (w 0x1bec0188714809f 0x602018c4630dee 0x174c0a4876d07fa 0xc00f862b0c62) (w 0x15bc0da801909a2 0xc40c2859b049e 0x13c41789d90a62 0x123c60087bb006a))) (q (q (w 0x183c010805509a2 0x20243dc8bc90112 0xa24022882d06de 0x20cc413846311b6) (w 0x64001801f002e 0x1c603880928043 0x1154121856f01b9 0x116c0388109082e)) (q (w 0x1445c18b2507aa 0x183c41a850704aa 0x1a441785310112 0x208c001801f098e) (w 0x20b441988090f72 0x8400b836f008a 0x1eb419640178032 0xe400b40218152)))) (q (q (q (w 0x862ca802080a3 0x6427b8b7b0631 0x1f6109872480d3 0x42040c4910135) (w 0xcfc133826d04c2 0x4413682a28117 0x2aa008c8ab0cae 0xbb401a81e70202)) (q (w 0x2f1467f85271856 0x287201ac01911d2 0xa7c3b9812d02d6 0x122418c408d846a) (w 0x23e00c8069031a 0x1cc43b983f101d1 0x8b43a9817302d6 0xbdc4cc4093901a))) (q (q (w 0x7c075816305ea 0xbcc17c40998006 0x21404dc4f502d2 0x2862688af8810b) (w 0x260c455865710dd 0x66401240a38466 0x28e02280a2804b 0x1e1a03ec07d07ad)) (q (w 0x29601c88890c52 0x41ed81bb00c5 0x1844001801f0fa2 0x2a000c1630c1e) (w 0x22c19082a305ba 0x2031c26d19d2 0x1f40318ca5185e 0x15c2ca80670146))))))) (q (q (q (q (q (q (w 0x183c01c80450066 0x21ba000c17702f6 0xc845fa808b8c96 0x8cc4c182b909a2) (w 0x6c04c872114fa 0x3ac022817b0002 0xcc02b8003003e 0xbdc17a8163024e)) (q (w 0xac390801a8003 0xbd417b800110ca 0x7c075804502c6 0x601980570006) (w 0x2cbc2fb8cf90d5d 0xecc47e870f042a 0x1b1449685a11292 0x10fc01883db14a2))) (q (q (w 0x65415c84630656 0x18c65287d1185e 0x5c40bb807d014a 0xc00f80eb02f6) (w 0x165401c803300ae 0xf5a015c04500ce 0x19fc03186710022 0x1142ca80670056)) (q (w 0x29f45d5809a8057 0xc00f80eb008a 0x6c000803300ae 0x5ec308860f0056) (w 0xc84592808a80c7 0x8cc15c878109a2 0x6e4042407d808a 0x3ac0b8806300fa)))) (q (q (q (w 0xcc02b8003003e 0x183c015801b0002 0x334c04d40638c22 0xac00d806306fa) (w 0x3ac308860f0002 0xcc001801f00ae 0x6e404d4001808a 0x2031c2b914f2)) (q (w 0xac00d4001805e 0x294461284490c2a 0x24b437e88fd0e1e 0x9f408c83710d8a) (w 0x11440b88190a62 0x7c0758039103a 0x8d401987f10006 0x640008811015e))) (q (q (w 0x2dc150863c8057 0x6dc15b82b50422 0x1a3411d82390ae2 0x46436489390cbe) (w 0x8d400d81b9083e 0x2bc10d801101d6 0x204c2c68003003e 0x1fc402288170f6a)) (q (w 0xe440e88110066 0x600c802b0002 0x29fc16781ad029d 0x4600f881d0ea6) (w 0x12b4514855707c9 0x287c112840b15fe 0x13dc5088cef092a 0xae00c84c5021e))))) (q (q (q (q (w 0x232032c0650001 0x6401c80010c22 0x18c298801080fb 0xae465288890656) (w 0x3ac1b2809d024e 0xe40198057003e 0x4602280010006 0xac05e816b0b0d)) (q (w 0xe400180010022 0x18c1e4401180fa 0x13dc0938ca508b6 0x3ac2638365013a) (w 0xe40198057003e 0x440eb80450006 0x1cc2031c0190002 0x260a03ec81700f6))) (q (q (w 0x21617a82f70e42 0x6e4045c16d0f01 0x1f4042809b14fa 0x75c5d5806303d2) (w 0x4032801b0022 0xc00f80eb008a 0x161a008c03300ae 0x24c0b3860f01f2)) (q (w 0xcc02b8001045a 0x6000818f0022 0x19c08a401193da 0x196000879080c7) (w 0x12c2033c9ed17ed 0x6425a407d8032 0x23600c8a02810b 0x2702049c01913e9)))) (q (q (q (w 0x6413f40998032 0x28e00c8c0c8137 0x2f0a052c01913e5 0x6412f40a98032) (w 0x2be00c85328157 0xb0a058c019055d 0x6404b40b78032 0x2f600c89fa812f)) (q (w 0x3002060c0191669 0x640a040c58032 0x33600c864c8197 0x29a067c01907b1) (w 0x640c040a78032 0x34e00c8c5681a3 0x69206bc0191389 0x6404440dd8032))) (q (q (w 0x6600c8b828113 0x7c03d80630035 0x1e6419b87290186 0xaa031c0010f46) (w 0x4404e806300ee 0xae00087a50f32 0x31c5db861100d5 0x252031c0010f26)) (q (w 0x8c4522406b8462 0x2565f7801a80ef 0x88a04ec1f50035 0x8c40e240e38462) (w 0x6e010801a81cb 0x992010c003003d 0x6e438d88bb075e 0x854050800b013a)))))) (q (q (q (q (q (w 0xc452885a10ade 0x1e2c3098bb5126e 0x14c401084630f3e 0x443d187a90f4a) (w 0x402f80010f3a 0x27407180788023 0x28400583eb040e 0x1e743cc80c70aee)) (q (w 0x4008805f0002 0xcc03280450072 0x44031802a8023 0x402f800100ce) (w 0xc54008402b8072 0x1e44015880d0ffa 0x2d2000c0330002 0x23ec2778021030e))) (q (q (w 0x1c3c38b896b125a 0x82008c5310bee 0x27b449b801108c6 0x1ea43ce878b0f4a) (w 0x400b82810f46 0x5c4f640118556 0x30140c4402b8002 0x15dc2c6879911b6)) (q (w 0x44015857708ca 0x5c02f8001002e 0x2c5420140118002 0x17d428080e7083a) (w 0x1c3c1f4843f0876 0x1a2c48f88c10d8e 0x64070402b8d12 0x1bc03883f68033)))) (q (q (q (w 0x141c1b28b2504aa 0x17c07084c502ce 0x1e643d187950112 0x460088001002e) (w 0xdc40a784690359 0x196291838a80c7 0xf2038cb37176d 0xf6032825109be)) (q (w 0x6a402380930e91 0x3f2023c019091a 0x660238019091a 0x1b92008c0390021) (w 0x10ac2058487051e 0x460228010808f 0x7b42af81df00ed 0xd82032c3ed0b26))) (q (q (w 0x48c173807783ba 0x5e4053874680f3 0x21e42887ab010e 0x56421380d50829) (w 0x1ca2049c4d1017a 0x25400d409d8442 0x6e0088057000a 0x9642d080890061)) (q (w 0x236c49b80970036 0x4402b80210f3a 0x1e8c29887950f16 0x4600080170f52) (w 0x1e5200dc0010111 0x400b87a300de 0x5c02f801b0022 0x2eac04e40118002))))) (q (q (q (q (w 0x14c402d82590022 0x1ea40108bb50f46 0x4600080170f2a 0x44000801700cd) (w 0x400b87a48023 0x1e62008c0390022 0xbc008800100a2 0x2008c2eb0003)) (q (w 0x82c00040178402 0xc609e80008037 0x201cc1390001 0xc4c000405185fa) (w 0x19e184800080bf 0x2037c3050001 0xc2c00040898636 0x25e0088290812b))) (q (q (w 0x204ec2950001 0xbec00040a18532 0x2f60ff8000816b 0x2063c3170001) (w 0x283400040d58872 0x3a6225800081c7 0x2077ca310001 0x278400040998132)) (q (w 0x3de24e800081e7 0x207cc4b90001 0x29400040a38146 0x3ee0d18000814b) (w 0x2054c0a90001 0x440fb40fd98d2 0x2be05780008023 0x207fc12f0001)))) (q (q (q (w 0x299c00040238046 0x40e29c80008203 0x2083c6d70001 0x111c000410b97a6) (w 0x43e24c8000821b 0x205dc0bb0001 0x257c0004111878a 0xa601480008227)) (q (w 0x2069c0d30001 0x27c0004115839e 0x36606c8000813f 0x206bc0d70001) (w 0x6c4000411791ea 0x13042058d308003 0x46e298861e8233 0x38404780dd0ced))) (q (q (w 0x2ec1b3408f8176 0x1d2405886bc823b 0x2ba058c117027e 0x90208bc413077e) (w 0xa742b680c9000a 0x1d1a089c1130052 0x2504403887f00f6 0x47e00e88c30c1a)) (q (w 0x2f82090c05f0661 0x304511412394da 0x33c066807d086a 0x26fc0aa80ce80fb) (w 0x41c01b807d00d2 0x158400d829d01ca 0x44c08f8b4f04f2 0x17400b82e500b6)))))))) (q (q (q (q (q (q (w 0x484035812280bb 0x47c13c805d000a 0x16c00d801705ca 0x196408f405d8226) (w 0x44c02d801705ca 0xb3c031405d80ba 0x1bbc403887f185e 0x2d3c4a9860d1282)) (q (w 0x2540648241003e 0x18e079810f000a 0x30bc5d4825b0441 0x2eac30689410e8e) (w 0x324120801f00c6 0x25413b80050ada 0x3cc02d80ef021e 0xb74177400580ba))) (q (q (w 0x28842a4809a80c7 0xb7c04c849f0c06 0x43c04a82770ada 0x17400280ef0206) (w 0x2240588b8c800b 0x156c282405d816a 0x174037829d0152 0xb2c0a9405d800a)) (q (w 0x1eac43f8835185e 0x230c3068941100e 0x16200ec01d12a6 0x16612c82371196) (w 0x174002801d00b5 0x3442b6809480bb 0x16c00e805d000a 0x7c404a401d800a)))) (q (q (q (w 0x1ae044809280bb 0xc00c8b8d0512 0x20d4043805480fb 0x1400e860d00fa) (w 0x1242204005805e 0x1f401c8b8c803b 0xe403540198032 0x1ae05d87488093)) (q (w 0x1f60018029025a 0x21e3b481d70e8d 0x1f45c680490511 0x8c10340498006) (w 0x118465b407d87ae 0x3ec08a867104e6 0x64024409380fa 0xa43068b028033))) (q (q (w 0x183404340498006 0x1240ce816b02da 0xa402280050072 0xe41b640498006) (w 0x160248045000a 0x474019860d00a9 0x1600280330032 0x19a024c6590125)) (q (w 0xf5a033c017018e 0x24c02482df0202 0x183400c87aa8093 0x196403e4019800a) (w 0x3ec338408787ae 0x18da043c08703aa 0xc00280190052 0x1ccc03d882e800b))))) (q (q (q (q (w 0x2e200cc7f3105a 0xa22049c58d000a 0x2f4071406b80d6 0x12602480868133) (w 0x2e03580010015 0x14005802f011d 0x22a403980ac810f 0x4240218397001a)) (q (w 0xc043808d0536 0x433b802300d2 0x822021c06b0016 0x1a2c460864902d2) (w 0x1f343b040738d12 0xb1c03982b4811b 0x9e45f0833f00ea 0x13fc0d08c55006e))) (q (q (w 0x294093805107ca 0x10c088840b0232 0x37c010821f05a6 0x1a40018029010e) (w 0x2340dc86770046 0x2c00280450002 0x16c035803300ae 0x8c1f880aa8047)) (q (w 0x2c00086770086 0x133c069400b80d6 0x258c12c811a8047 0x2c002803c806f) (w 0x2bc0e38a3a807b 0xe426880c5006a 0xf446d80030016 0x164c00283ed01c2)))) (q (q (q (w 0x164c0858bbb0126 0xd6413800507da 0xe744ec8bc91275 0x28c06b804f07fa) (w 0x118c46d800309a2 0xf411f8021104e 0x18c2021c00501c2 0x10a013c577004e)) (q (w 0x540294035806a 0xfb4005855f19fe 0x49200ac593000a 0x71c0ee8079017e) (w 0x1940858cb7002a 0x16c1f685930102 0xf446d80030016 0x140708089004e))) (q (q (w 0x18444f8152802b 0xd40be82cb002a 0xf411f802100ae 0x38404480270122) (w 0x118c0f7401580b6 0x2fdc3ce87a30502 0x8fc0138091002a 0x38402d8089007a)) (q (w 0x560108057000a 0x7649489db0039 0x30b435c86b30d1a 0xc02d89c91792) (w 0x3ac03088270042 0x9e02b80450042 0x9c01ac02f0121 0x19d4482801c804f)))))) (q (q (q (q (w 0x8466983710472 0x84075825900b6 0x9c0be837d00ae 0xd402d804500c2) (w 0x28c1788058803b 0x1bc04a815103e2 0x11c0848041024a 0x8c128803900b6)) (q (w 0x145fb8bb50016 0x23f46808084804f 0xadc1bc868907fa 0x19c1538026806b) (w 0x6e400580350516 0x2ed401c805b0f46 0x42013c00517ee 0xfa433586ed1272))) (q (q (w 0x1c401281af041e 0x20c01380db01ce 0x24dc12c8a3500fe 0x1e543c58021009a) (w 0x15c5fb87a30372 0x384011825100b6 0x2eda008c00b000a 0x94400880ff005a)) (q (w 0x236c070800b0046 0x8ea008c01d0f3a 0xa2c02d81b900ba 0x174c1fe847c804f) (w 0x276c2fa804b07d2 0x1402d88a51252 0x1c3c2ec85f4805b 0xfa43408899012e)))) (q (q (q (w 0x1402d8025035e 0x9403f8026804b 0x2cc076802d0cea 0xac46f82b50516) (w 0x1540708039176a 0x6e43ca878b002a 0x15c0028bf70f46 0x8fc231828100b6)) (q (w 0x743ce80210022 0x3c407a810c8023 0xb0200ac00b000a 0x5c00a80e900ee) (w 0x1404e80d90036 0x5fc51a8bfa802b 0x2eac12e801907aa 0x16c02280a7016e))) (w 0x4406580570042 0x5e070800b002a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581213),(1,215),(2,1589363),(3,11544100999),(5,1589400),(6,11544101003),(8,123158323003574),(10,13020618909),(11,16711696576),(15,1753174),(16,86),(17,1679517),(20,16980295873),(23,241),(24,1269899),(25,1581239),(27,22655951781148155858685548181120511461292536807454),(28,1286299),(29,76171477094560799264915570),(34,231),(36,16711942337),(43,1490998),(45,46),(47,12953559197),(49,7121204404911619604625),(54,69518547799088996236517406),(61,4169428079252425007121),(62,123158255698076),(66,14094516378),(69,1035913683047538705),(76,106114483175563),(79,1139534413803266201),(80,12013690994),(97,1013428126678720626),(101,1085491218274820249),(106,124258908299378),(110,75264487721582628449755250),(112,1573020),(119,12953428122),(123,8338748052324194598966),(124,103364428980338),(126,138554573177027),(132,116561924391106),(139,1116996623383289970),(140,123709353574514),(169,31435871731103500308176927),(200,869296444452053131),(223,8264843986837359869983),(235,123708078497937),(242,1013429226861772953),(244,131954415730800),(275,124258908258418),(278,132506252230809),(279,123709555343517),(302,1080969473349263407),(320,1116998272918429726),(333,1013426478418247825),(394,16980385987),(407,1121522766153703619),(436,869296444452053127),(455,1035933477075992607),(460,13086613519),(491,15033663632),(542,9298276030116244635762),(558,127558852591730),(634,16624574865262352122691598),(727,55616343775557155776774280),(805,869298093518168209),(1102,31435871654537908059422734),(1306,31133049948863736691679246),(1324,106115221495953),(1447,106114214731921),(1493,9664061455),(1531,15503081502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x2eac12e8a35071d 0xe1c1ea829b08ba 0x794084822f0722 0x16c01c80230232) (w 0x4406580570042 0x14070800b002a 0x1ea40dc80368033 0x1e8c3d582810f4a)) (q (w 0x5c00c879517ee 0x15c00880cb013e 0x16c00180e1002a 0xa2008c00b000a) (w 0x16ba00ac0110006 0x192c01f806300be 0xc404c800d0322 0xcc00281050076))) (q (q (w 0x42006c00b0022 0x45c07c40178092 0x1a00cc0050142 0x2c008836914b2) (w 0x1c00c800c800f 0x1f2003c01101de 0xe40058011169e 0xc00b8015000e)) (q (w 0x600080108007 0x1cfa001c00307ae 0x93c19f40078116 0xdc40a9889d058e) (w 0x8b406e87450a62 0xc0eb80c3003e 0x6e4008800b000a 0x16c5d5807b00b6)))) (q (q (q (w 0x15c00280c3003e 0x1c11681e90066 0x400581d7008a 0x11403680110006) (w 0x8b402d805703d2 0x75c061801f0002 0xcc00580050006 0xe1a880018022)) (q (w 0x2002c0090001 0xd6c0004007869e 0x2e00780008013 0x2006c0130001) (w 0xe40df400f869a 0x340028007010a 0x3f2006c00f0016 0x3418a80010b26))) (q (q (w 0x13d2008c0010f32 0xcbc145883901d6 0x2144306843d044e 0x440428315024e) (w 0x2400180070002 0x35407b81b9001e 0x210c18a88510c1a 0x1e641cc800d0022)) (w 0x1c00580050006 0x17805b0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h55 h59 h61 h79 h90 h95 h109 h117 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4044,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1058 117),(R Z2085 u45 45),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z317,Z4162,Z317,Z317⟩,Z1230,Z2259,Z3560⟩,⟨(R Z560 u79 79),Z1490,(R Z2513 u53 53),Z3831⟩,⟨(R u16 Z789 16),(R Z1795 u103 103),(R u117 Z2789 117),Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1109 82),(R u98 Z2145 98),(R Z3203 u64 64)⟩,⟨Z395,(R u18 Z1290 18),(R u109 Z2309 109),Z3635⟩,⟨Z615,Z1542,Z2627,Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u117 (R u109 Z1886 109) 117),(R (R Z2884 u55 55) u64 64),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,Z1167,(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨(R u65 Z437 65),(R (R Z1390 u95 95) u123 123),(R u109 Z2356 109),Z3716⟩,⟨Z671,Z1659,Z2682,Z3914⟩,⟨Z950,(R u98 Z1944 98),Z2946,Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1210,Z2228,Z3488⟩,⟨Z519,Z1439,Z2381,Z3773⟩,⟨(R u16 Z725 16),(R u98 Z1737 98),(R u117 Z2742 117),Z3934⟩,⟨(R u82 Z1000 82),Z2028,Z2997,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u117 Z1065 117),Z2094,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z329,Z4166,Z329,Z329⟩,Z1234,Z2266,Z3577⟩,⟨(R u16 Z571 16),(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u16 Z793 16),(R u98 Z1827 98),Z2799,Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),(R u98 Z2154 98),Z3223⟩,⟨(R Z403 u80 80),(R u18 Z1308 18),(R u109 Z2317 109),Z3661⟩,⟨Z621,(R Z1551 u90 90),(R Z2644 u123 123),(R Z3897 u79 79)⟩,⟨(R u82 Z902 82),Z1905,(R Z2906 u128 128),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1179 u95 95),Z2203,Z3337⟩,⟨(R u65 Z446 65),Z1398,(R u109 Z2361 109),Z3724⟩,⟨Z705,(R u34 (R u1 Z1669 1) 34),Z2693,Z3918⟩,⟨Z961,Z1955,(R (R Z2959 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,Z1214,Z2233,Z3517⟩,⟨Z529,(R Z1444 u90 90),Z2435,Z3789⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),(R (R u117 Z2750 117) u125 125),Z3939⟩,⟨(R u82 Z1010 82),Z2053,(R Z3016 u90 90),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),Z2106,(R u63 (R u61 Z3137 61) 63)⟩,⟨(R (R Z350 u79 79) u103 103),Z1260,Z2270,Z3596⟩,⟨Z601,Z1528,(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨(R u16 Z797 16),(R u98 Z1837 98),(R u127 Z2841 127),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4076,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R (R Z1363 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3680⟩,⟨Z650,(R u16 Z1623 16),Z2652,Z3902⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u34 Z1916 34),(R Z2911 u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1185,Z2218,Z3403⟩,⟨(R u65 Z452 65),Z1425,(R u109 Z2365 109),Z3760⟩,⟨Z716,(R u98 (R u65 Z1695 65) 98),(R u117 Z2727 117),Z3923⟩,⟨Z965,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨Z293,Z4146,Z293,Z293⟩,Z1218,Z2250,Z3536⟩,⟨Z541,(R u61 Z1457 61),Z2466,Z3813⟩,⟨(R u16 Z781 16),(R u39 Z1763 39),Z2767,Z3944⟩,⟨Z1023,Z2057,(R (R Z3092 u59 59) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4061,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1100,(R u34 Z2119 34),(R u61 Z3184 61)⟩,⟨Z382,Z1280,(R u109 Z2303 109),Z3617⟩,⟨Z611,Z1535,(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2859,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z174,Z4082,Z174,Z174⟩,(R (R Z1154 u31 31) u55 55),Z2185,Z3318⟩,⟨(R u1 Z424 1),Z1369,Z2341,Z3688⟩,⟨(R u109 Z654 109),(R (R Z1654 u95 95) u128 128),Z2678,Z3907⟩,⟨Z935,(R u98 Z1937 98),(R u61 Z2919 61),Z3987⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,(R Z2222 u123 123),Z3463⟩,⟨(R (R Z510 u66 66) u90 90),Z1429,Z2370,Z3764⟩,⟨(R Z720 u80 80),(R u98 Z1731 98),(R u117 Z2733 117),Z3927⟩,⟨(R u18 Z981 18),(R u39 Z2014 39),Z2978,Z4019⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4152,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1225,Z2255,Z3542⟩,⟨Z548,(R Z1468 u31 31),(R (R Z2485 u80 80) u128 128),Z3827⟩,⟨(R u16 Z785 16),Z1782,(R u117 Z2782 117),Z3948⟩,⟨Z1051,(R Z2061 u103 103),Z3111,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u117 Z1059 117),(R Z2089 u45 45),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u39 Z319 39),Z4163,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1231,Z2261,Z3572⟩,⟨(R Z561 u79 79),(R (R Z1495 u95 95) u125 125),(R u117 Z2525 117),Z3832⟩,⟨(R u16 Z790 16),(R Z1798 u103 103),Z2793,Z3957⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3220⟩,⟨(R Z400 u80 80),(R u18 Z1297 18),(R u109 Z2311 109),Z3637⟩,⟨(R Z616 u80 80),Z1546,Z2630,Z3881⟩,⟨(R u18 Z896 18),(R u109 Z1887 109),Z2897,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z186,Z4092,Z186,Z186⟩,(R Z1176 u95 95),Z2197,Z3328⟩,⟨(R u65 Z440 65),(R (R Z1392 u95 95) u123 123),(R u109 Z2357 109),Z3719⟩,⟨Z702,(R u34 (R u1 Z1663 1) 34),Z2690,Z3915⟩,⟨Z951,(R u98 Z1948 98),Z2947,Z3996⟩⟩,⟨⟨⟨Z244,Z4134,Z244,Z244⟩,Z1211,Z2229,Z3493⟩,⟨Z522,Z1440,(R u127 (R u109 Z2411 109) 127),Z3774⟩,⟨(R u16 Z726 16),(R u98 Z1739 98),(R u117 Z2745 117),Z3936⟩,⟨(R u82 Z1007 82),Z2031,Z3003,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1069 117),(R u109 Z2096 109),(R Z3123 u128 128)⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,Z1235,Z2267,Z3578⟩,⟨Z594,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u16 Z794 16),(R u98 Z1828 98),Z2805,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R u98 Z2157 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z404 u80 80),Z1341,(R u109 Z2320 109),Z3665⟩,⟨Z630,(R Z1552 u90 90),(R Z2645 u123 123),Z3899⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2907 u128 128),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1180 u95 95),Z2205,Z3339⟩,⟨(R u65 Z447 65),Z1401,(R u109 Z2362 109),Z3745⟩,⟨Z706,(R u98 (R u65 Z1689 65) 98),Z2696,(R Z3919 u79 79)⟩,⟨Z962,(R u39 Z1959 39),(R (R Z2960 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨Z282,Z4139,Z282,Z282⟩,Z1215,Z2235,Z3524⟩,⟨Z531,Z1447,(R u16 Z2448 16),Z3791⟩,⟨(R u16 Z778 16),Z1746,(R (R u117 Z2751 117) u125 125),(R Z3940 u79 79)⟩,⟨(R u82 Z1011 82),Z2054,(R Z3017 u90 90),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1087 18),(R u109 Z2109 109),Z3177⟩,⟨(R (R Z351 u79 79) u103 103),Z1273,Z2271,Z3613⟩,⟨Z605,Z1529,(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R u127 (R u117 Z2843 117) 127),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z139,Z4077,Z139,Z139⟩,Z1135,(R u98 Z2163 98),(R u127 Z3260 127)⟩,⟨(R u1 Z420 1),(R (R Z1364 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3683⟩,⟨(R u109 Z651 109),(R (R Z1628 u31 31) u64 64),Z2653,Z3903⟩,⟨Z917,(R u34 Z1922 34),Z2912,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1186,(R Z2219 u123 123),Z3428⟩,⟨Z455,Z1426,Z2367,Z3761⟩,⟨Z717,(R u34 Z1723 34),(R u117 Z2729 117),Z3924⟩,⟨Z966,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,Z4016⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4148,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1222,Z2252,Z3538⟩,⟨Z542,(R u61 Z1465 61),Z2472,Z3817⟩,⟨(R u16 Z782 16),(R u39 Z1765 39),Z2768,Z3945⟩,⟨Z1025,(R Z2058 u103 103),(R (R Z3093 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4062,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u34 Z2122 34),(R u61 Z3185 61)⟩,⟨Z383,(R Z1282 u90 90),(R u109 Z2304 109),Z3619⟩,⟨(R Z612 u80 80),Z1536,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R (R Z2880 u55 55) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z175,Z4085,Z175,Z175⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨(R u1 Z426 1),Z1370,Z2343,Z3703⟩,⟨(R u109 Z663 109),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2679,Z3909⟩,⟨Z937,(R u98 Z1938 98),(R u61 Z2930 61),Z3988⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2223,Z3464⟩,⟨Z512,Z1430,Z2371,Z3765⟩,⟨(R Z721 u80 80),(R u98 Z1732 98),(R u117 Z2736 117),Z3929⟩,⟨(R u82 Z997 82),(R u39 Z2019 39),Z2990,Z4020⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4154,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1226,Z2256,Z3543⟩,⟨Z554,Z1478,(R (R Z2486 u80 80) u128 128),Z3828⟩,⟨(R u16 Z786 16),Z1792,(R u117 Z2783 117),Z3950⟩,⟨Z1052,(R Z2062 u103 103),Z3112,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,(R u109 Z2091 109),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u39 Z320 39),Z4164,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1232,Z2262,Z3574⟩,⟨(R Z564 u79 79),(R (R Z1496 u95 95) u125 125),Z2538,Z3835⟩,⟨(R u16 Z791 16),Z1799,Z2794,Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4068,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3221⟩,⟨(R Z401 u80 80),(R u18 Z1303 18),(R u109 Z2313 109),Z3639⟩,⟨(R Z617 u80 80),(R Z1547 u90 90),(R Z2641 u123 123),Z3895⟩,⟨(R u18 (R Z900 u2 2) 18),(R u117 Z1888 117),Z2898,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4095,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1177 u95 95),Z2198,Z3333⟩,⟨(R u65 Z441 65),(R (R Z1393 u95 95) u123 123),(R u109 Z2358 109),Z3721⟩,⟨Z703,(R u34 (R u1 Z1666 1) 34),Z2691,Z3916⟩,⟨Z952,(R u98 Z1949 98),Z2948,Z3999⟩⟩,⟨⟨⟨Z247,Z4135,Z247,Z247⟩,Z1212,Z2230,Z3495⟩,⟨Z524,(R Z1441 u90 90),(R u127 Z2414 127),Z3784⟩,⟨(R u16 Z729 16),(R u98 Z1740 98),(R (R u117 Z2747 117) u125 125),Z3937⟩,⟨(R u82 Z1008 82),Z2051,(R Z3013 u90 90),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4052,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u109 Z2102 109),(R u63 (R u61 Z3125 61) 63)⟩,⟨(R Z347 u79 79),Z1236,Z2268,Z3579⟩,⟨Z595,Z1500,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u16 Z795 16),(R u98 Z1829 98),(R u127 (R u117 Z2834 117) 127),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R u98 Z2158 98),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z405 u80 80),Z1344,(R (R u109 Z2323 109) u125 125),Z3668⟩,⟨Z632,Z1606,(R Z2646 u123 123),Z3900⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R Z2909 u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4100,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1181 u95 95),Z2207,Z3341⟩,⟨(R u65 Z449 65),Z1403,(R u109 Z2363 109),Z3756⟩,⟨Z714,(R u98 (R u65 Z1692 65) 98),Z2697,Z3921⟩,⟨Z963,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),Z4012⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1216,Z2240,Z3525⟩,⟨Z532,(R u61 Z1454 61),(R u16 Z2453 16),Z3792⟩,⟨(R u16 Z779 16),(R u39 Z1751 39),(R (R u117 Z2752 117) u125 125),Z3942⟩,⟨(R u82 Z1012 82),Z2055,Z3071,Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4058,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1089 18),Z2114,(R u61 Z3182 61)⟩,⟨(R (R Z352 u79 79) u103 103),Z1274,Z2273,Z3614⟩,⟨Z606,Z1530,(R u98 (R u82 Z2587 82) 98),Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u127 (R u117 Z2847 117) 127),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z172,Z4078,Z172,Z172⟩,(R (R Z1151 u31 31) u55 55),Z2166,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3684⟩,⟨Z652,Z1643,Z2656,Z3904⟩,⟨Z922,(R u98 Z1932 98),(R u61 Z2917 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4116,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1189,(R Z2220 u123 123),Z3449⟩,⟨Z486,Z1427,Z2368,Z3762⟩,⟨(R Z718 u80 80),(R u34 (R Z1729 u2 2) 34),(R u117 Z2730 117),Z3925⟩,⟨Z967,Z2011,Z2966,Z4017⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,Z1223,Z2253,Z3539⟩,⟨Z546,(R u61 Z1466 61),(R Z2482 u128 128),Z3823⟩,⟨(R u16 Z783 16),Z1780,(R Z2778 u53 53),Z3946⟩,⟨Z1037,(R Z2059 u103 103),(R (R Z3094 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),(R u34 Z2125 34),Z3194⟩,⟨Z389,(R Z1285 u90 90),(R u109 Z2306 109),Z3620⟩,⟨(R Z613 u80 80),Z1540,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R (R Z2881 u55 55) u64 64),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z176,Z4086,Z176,Z176⟩,Z1161,(R (R Z2193 u47 47) u59 59),Z3324⟩,⟨Z429,Z1381,Z2345,Z3704⟩,⟨(R u109 Z664 109),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2680,Z3911⟩,⟨Z948,(R u98 Z1942 98),Z2932,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1202,Z2224,Z3465⟩,⟨Z516,Z1437,Z2374,Z3769⟩,⟨Z722,(R u98 Z1735 98),(R u117 Z2738 117),Z3931⟩,⟨(R u82 Z998 82),(R u39 Z2020 39),Z2992,Z4021⟩⟩,⟨⟨⟨Z314,Z4155,Z314,Z314⟩,Z1227,Z2257,Z3550⟩,⟨Z558,Z1479,(R (R Z2487 u80 80) u128 128),Z3829⟩,⟨(R u16 Z787 16),(R Z1793 u103 103),(R u117 Z2787 117),Z3952⟩,⟨(R u117 Z1053 117),Z2064,Z3113,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1064 117),Z2093,(R Z3121 u123 123)⟩,⟨⟨Z321,Z4165,Z321,Z321⟩,Z1233,Z2265,Z3575⟩,⟨Z565,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨(R u16 Z792 16),(R u98 Z1826 98),Z2795,Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4070,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3222⟩,⟨Z402,(R u18 Z1306 18),(R u109 Z2315 109),Z3641⟩,⟨Z618,(R Z1548 u90 90),(R Z2642 u123 123),Z3896⟩,⟨(R u82 Z901 82),(R u117 (R u109 Z1898 109) 117),Z2901,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4096,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1178,Z2200,Z3335⟩,⟨(R u65 Z443 65),Z1394,(R u109 Z2359 109),Z3722⟩,⟨Z704,(R u34 (R u1 Z1668 1) 34),Z2692,Z3917⟩,⟨Z953,(R u98 Z1950 98),Z2958,Z4000⟩⟩,⟨⟨⟨Z275,Z4137,Z275,Z275⟩,Z1213,Z2231,Z3496⟩,⟨Z528,(R Z1442 u90 90),(R u127 (R u109 Z2420 109) 127),Z3787⟩,⟨Z735,(R u98 Z1742 98),(R (R u117 Z2748 117) u125 125),Z3938⟩,⟨(R u82 Z1009 82),Z2052,(R Z3015 u90 90),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4054,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,(R u109 Z2103 109),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R (R Z348 u79 79) u103 103),Z1247,Z2269,Z3591⟩,⟨Z599,Z1508,(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u16 Z796 16),(R u98 Z1836 98),(R u127 Z2837 127),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z406,Z1355,(R (R u109 Z2325 109) u125 125),Z3670⟩,⟨(R Z643 u45 45),(R u16 Z1620 16),Z2647,Z3901⟩,⟨(R u82 Z912 82),(R u34 Z1911 34),(R Z2910 u128 128),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4101,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1182,(R Z2217 u123 123),Z3388⟩,⟨(R u65 Z450 65),Z1404,(R u109 Z2364 109),Z3758⟩,⟨Z715,(R u98 (R u65 Z1694 65) 98),Z2699,Z3922⟩,⟨Z964,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2963 u125 125),Z4014⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1217,Z2242,Z3527⟩,⟨Z534,(R u61 Z1456 61),(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨(R u16 Z780 16),(R u39 Z1752 39),Z2753,Z3943⟩,⟨Z1021,Z2056,Z3086,Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R u18 Z1094 18),Z2117,(R u61 Z3183 61)⟩,⟨(R u16 Z361 16),Z1277,Z2275,Z3616⟩,⟨Z607,Z1534,Z2594,Z3863⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u127 Z2850 127),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z173,Z4081,Z173,Z173⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3317⟩,⟨(R u1 Z423 1),(R (R Z1367 u31 31) u59 59),Z2329,Z3686⟩,⟨(R u109 Z653 109),(R (R Z1653 u80 80) u95 95),Z2670,Z3905⟩,⟨Z926,(R u98 Z1936 98),(R u61 Z2918 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4117,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,(R Z2221 u123 123),Z3460⟩,⟨Z498,Z1428,Z2369,Z3763⟩,⟨(R Z719 u80 80),(R u98 Z1730 98),(R u117 Z2732 117),Z3926⟩,⟨Z970,(R u39 Z2013 39),Z2977,Z4018⟩⟩,⟨⟨⟨Z308,Z4151,Z308,Z308⟩,Z1224,Z2254,Z3540⟩,⟨Z547,(R u61 Z1467 61),(R (R Z2484 u80 80) u128 128),Z3826⟩,⟨(R u16 Z784 16),Z1781,(R u117 Z2781 117),Z3947⟩,⟨(R Z1048 u53 53),(R Z2060 u103 103),(R (R Z3096 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R u34 Z2128 34),Z3195⟩,⟨Z391,(R Z1286 u90 90),(R u109 Z2307 109),Z3632⟩,⟨(R Z614 u80 80),Z1541,(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1877 u45 45) u53 53),(R (R Z2883 u55 55) u64 64),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,Z1162,(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨(R u65 Z434 65),(R (R Z1389 u95 95) u123 123),(R Z2354 u45 45),Z3706⟩,⟨(R Z665 u79 79),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2681,Z3912⟩,⟨Z949,(R u98 Z1943 98),(R Z2936 u59 59),Z3992⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1203,Z2226,Z3467⟩,⟨Z518,Z1438,Z2375,Z3771⟩,⟨(R Z723 u80 80),(R u98 Z1736 98),(R u117 Z2739 117),Z3933⟩,⟨(R u82 Z999 82),(R u39 Z2021 39),Z2994,Z4023⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4157,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1228,Z2258,Z3559⟩,⟨(R Z559 u79 79),Z1481,Z2488,Z3830⟩,⟨(R u16 Z788 16),(R Z1794 u103 103),(R u117 Z2788 117),Z3954⟩,⟨Z1057,Z2068,Z3117,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
