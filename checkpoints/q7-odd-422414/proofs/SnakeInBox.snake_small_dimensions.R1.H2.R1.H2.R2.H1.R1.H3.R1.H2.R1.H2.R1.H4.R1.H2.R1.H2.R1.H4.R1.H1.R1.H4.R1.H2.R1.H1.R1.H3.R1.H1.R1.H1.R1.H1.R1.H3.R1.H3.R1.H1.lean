import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12349530290) (lf 16711885015) (lf 3260675)) (node (lf 14161436819) (lf 516157) (lf 140752254075088) (lf 3342675)) (node (lf 2214830105) (lf 58829979639883) (lf 131407411962059) (lf 3408255)) (node (lf 1053944578930204834) (lf 63228026183699) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 13355835527) (lf 16242221170) (lf 13355835527) (lf 13355835527)) (lf 136901614297241) (lf 12765570287955625001034) (lf 3260709)) (node (lf 1253401) (lf 1745101) (lf 827491) (lf 3318163)) (node (lf 811043) (lf 6241755211) (lf 139104127393965) (lf 1179749)) (node (lf 130853629116558) (lf 1089990970819895442) (lf 66528306077785) (lf 13825851470))) (node (node (lf 112710479126669) (lf 103916399648923) (lf 68725718605901) (lf 3424567)) (node (lf 10537361555) (lf 113812943986823) (lf 128108608643271) (lf 3506539)) (node (lf 1368103) (lf 43435743043599) (lf 16040714415) (lf 10201374744)) (node (lf 102816619585683) (lf 16443416725) (lf 1153058410180837560) (lf 126456051843126))) (node (node (lf 720655664502898824) (lf 8389107741) (lf 139103053717661) (lf 3227973)) (node (lf 121506572230805) (lf 5973352521) (lf 136904835915945) (lf 3408249)) (node (lf 12416524455) (lf 1071970524325265550) (lf 134706483716307) (lf 10469810204)) (node (lf 16443154611) (lf 14497276114) (lf 1153060609204256956) (lf 1876035)))) (node (node (node (node (lf 10872832134) (lf 14630559834) (lf 10872832134) (lf 10872832134)) (lf 1515577) (lf 136903762043033) (lf 3350935)) (node (lf 86321931657363) (lf 499745) (lf 140751985574048) (lf 3473751)) (node (lf 1319069) (lf 99739700883462732043010058) (lf 1071986469458690250) (lf 3539327)) (node (lf 12684992653) (lf 133605092925651) (lf 136905641320661) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 16913309820) (lf 110511187435657) (lf 110511187435657)) (lf 1116994424628740264) (lf 121510733439179) (lf 3211559)) (node (lf 828750302635262088) (lf 1630279) (lf 1876195) (lf 3309923)) (node (lf 1859747) (lf 14832738507) (lf 1957999) (lf 16241524850)) (node (lf 63225610018867) (lf 6241853525) (lf 1693419988130136120) (lf 1876142))) (node (node (lf 9731956871) (lf 103366643826858) (lf 12839352759550854397980) (lf 3391803)) (node (lf 120407060603027) (lf 127008023109831) (lf 127008828350631) (lf 3408241)) (node (lf 100617059377319) (lf 100949364644899552838074382) (lf 893009) (lf 133051108442136)) (node (lf 6863008549520194945170) (lf 48934106587159) (lf 68727329366109) (lf 113262180548666))) (node (node (lf 1204243) (lf 139100906021037) (lf 6376054863) (lf 3293511)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1117020815994978472) (lf 3506553)) (node (lf 15637749897) (lf 14027448525) (lf 134156727894194) (lf 133051376877596)) (node (lf 12685058197) (lf 66526426882133) (lf 9445872510601273245884) (lf 117661569302606)))) (node (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 8120639543) (lf 14564270233) (lf 3514795)) (node (lf 954862087519273109) (lf 614467) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 88521223381137) (lf 129207314784459) (lf 1071985919098699946) (lf 1335440)) (node (lf 96218744414351) (lf 133604958691475) (lf 139104933028053) (lf 16241680498))) (node (node (node (lf 900812294652559497) (lf 138553901154406) (lf 900812294652559497) (lf 900812294652559497)) (lf 1531963) (lf 120960977617098) (lf 3162411)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 1892455) (lf 3424615)) (node (lf 1482915) (lf 15906513101) (lf 7449960551) (lf 10200834072)) (node (lf 92484965266054652776169490) (lf 14832804051) (lf 136905641238713) (lf 16644423800))) (node (node (lf 13892722831) (lf 1548349) (lf 14832853149) (lf 3350935)) (node (lf 14698373275) (lf 1035945575865450695) (lf 1071984270166769830) (lf 3359091)) (node (lf 127005875314855) (lf 131405666967751) (lf 64329148555347) (lf 10940022812)) (node (lf 7852171315) (lf 52232641470487) (lf 1711436585662906428) (lf 15369453626))) (node (node (lf 3422773267) (lf 1135011022429913260) (lf 14832836769) (lf 3342667)) (node (lf 10805797007) (lf 15638077641) (lf 13355938164705535475754) (lf 3375485)) (node (lf 1342104577679573002) (lf 14027432081) (lf 2007157) (lf 1425571)) (node (lf 34638441930791) (lf 66526426882073) (lf 210014103650366) (lf 126457662455886)))) (node (node (node (node (lf 9597689991) (lf 15436914790) (lf 9597689991) (lf 9597689991)) (lf 101717107974297) (lf 52233044189267) (lf 3293473)) (node (lf 47830433718279) (lf 11953940565911115726914) (lf 1053968771944571042) (lf 3490139)) (node (lf 1335331) (lf 128657491853515) (lf 8389501005) (lf 1179715)) (node (lf 96218677297294) (lf 133605361344659) (lf 9150688575524852891828) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 11584834534455804051482) (lf 120410617757850) (lf 3277107)) (node (lf 50029725442059) (lf 98530627489893313900199942) (lf 13208364209916567371814) (lf 3359083)) (node (lf 1482925) (lf 15906480269) (lf 16040943823) (lf 102264782405656)) (node (lf 133602945179827) (lf 16443449557) (lf 141303956054201) (lf 117659958689846))) (node (node (lf 13892968591) (lf 68723570860085) (lf 14832803997) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 7047274569) (lf 3277173)) (node (lf 127005875298439) (lf 1071971074416656582) (lf 1666395641519816786) (lf 10469531676)) (node (lf 93091568025198314593337364) (lf 12617996332616565440534) (lf 141304224719037) (lf 136351925076026))) (node (node (lf 12013707411) (lf 516155) (lf 17248755921) (lf 3457359)) (node (lf 10738679950) (lf 8560262142083443769480) (lf 131407546245323) (lf 3473789)) (node (lf 129205167038635) (lf 50033618231379) (lf 68727329415253) (lf 12483584058)) (node (lf 11437260579666835947542) (lf 14564384981) (lf 2105597) (lf 138552290541646))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 101167352135846) (lf 14564384921) (lf 3285391)) (node (lf 945853788618653843) (lf 516153) (lf 120960776274080) (lf 3359063)) (node (lf 158331889221656) (lf 50033081278475) (lf 131407411962027) (lf 3441023)) (node (lf 12684992683) (lf 102157552558725185994768402) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 136901614280857) (lf 12765570287955625000986) (lf 3309861)) (node (lf 48929945346069) (lf 1876173) (lf 860261) (lf 3514795)) (node (lf 1368227) (lf 6241787981) (lf 1135037413930598572) (lf 1876112)) (node (lf 1071952929991475342) (lf 1744981) (lf 66528306077753) (lf 14362722390))) (node (node (lf 94568470151309) (lf 103916399583387) (lf 68725718605853) (lf 3506487)) (node (lf 12550643867) (lf 127008023060679) (lf 131407277777095) (lf 3539307)) (node (lf 56628540137479) (lf 100949364644900102929465414) (lf 1076488969238724782) (lf 15369175064)) (node (lf 133603213631667) (lf 1761367) (lf 1153058409375531192) (lf 128655075131446))) (node (node (lf 936836693155233932) (lf 103916399665309) (lf 9298154428528259072156) (lf 3293509)) (node (lf 121508719730843) (lf 7047094345) (lf 136904835670185) (lf 3424633)) (node (lf 15637749927) (lf 1712209) (lf 134706483585203) (lf 15369207836)) (node (lf 12685090997) (lf 14497276102) (lf 1153060609204125884) (lf 15435874371)))) (node (node (node (node (lf 1105927) (lf 15369715802) (lf 1105927) (lf 1105927)) (lf 3825655861) (lf 16711885013) (lf 3416479)) (node (lf 117108525670547) (lf 466977) (lf 1153042465383121056) (lf 3490135)) (node (lf 10805780625) (lf 99740291233316286277107722) (lf 1071986469458690218) (lf 10201727000)) (node (lf 15906349229) (lf 118211795902611) (lf 136905641320629) (lf 15436374118))) (node (node (node (lf 110512261243017) (lf 128658296356966) (lf 110512261243017) (lf 110512261243017)) (lf 1116994424628740248) (lf 121510733439131) (lf 3227943)) (node (lf 972865490711117960) (lf 47834058006599) (lf 1908965) (lf 3342691)) (node (lf 160535408967714) (lf 15906480331) (lf 909419) (lf 16644178040)) (node (lf 63225878454323) (lf 7852466261) (lf 1693419987324829752) (lf 15436464230))) (node (node (lf 96216999387271) (lf 103366643826842) (lf 14832853205) (lf 3440955)) (node (lf 120409073885339) (lf 118211393151111) (lf 1071984270166999238) (lf 3441009)) (node (lf 96218610196615) (lf 114912858300615) (lf 860241) (lf 136349643374616)) (node (lf 8929043885775664726162) (lf 52232775721031) (lf 68727329235005) (lf 117660227125306))) (node (node (lf 1812127763) (lf 139100906021021) (lf 1576312102422495310) (lf 3162443)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 1925227) (lf 3539321)) (node (lf 1044936279962468488) (lf 114912858316945) (lf 134156727763122) (lf 136349911810076)) (node (lf 16443220149) (lf 48934106603545) (lf 909407) (lf 119860592590926)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 66524279136281) (lf 16711884953) (lf 3547567)) (node (lf 30238247673875) (lf 680003) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 10805813401) (lf 129207314800843) (lf 1941613) (lf 1425552)) (node (lf 131403384971431) (lf 133605361377491) (lf 139104933028021) (lf 16643981347))) (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 33539064487963) (lf 990912328639266970) (lf 3244331)) (node (lf 1269787) (lf 47834057990151) (lf 57731273482279) (lf 3457383)) (node (lf 1417385) (lf 14027432077) (lf 7449960527) (lf 10939990040)) (node (lf 92487031319405306755432466) (lf 16443416787) (lf 136905641107641) (lf 16912859260))) (node (node (lf 11745222791) (lf 4094124085) (lf 139103053766869) (lf 3375425)) (node (lf 120409073868947) (lf 963883583378350214) (lf 1071983720075411622) (lf 3391859)) (node (lf 100617059360903) (lf 114912858267791) (lf 64329148555315) (lf 11678220316)) (node (lf 4094107701) (lf 12617996333166656897094) (lf 1711436585126035516) (lf 126456320278586))) (node (node (lf 5570256915) (lf 1135011022429913244) (lf 17248788689) (lf 3359055)) (node (lf 10738679950) (lf 14027399305) (lf 13355938164705535279146) (lf 3391869)) (node (lf 1342130965958639626) (lf 14027399313) (lf 68727597867123) (lf 12214255651)) (node (lf 34638441930775) (lf 66526426865689) (lf 2105583) (lf 128656685744206)))) (node (node (node (node (lf 11208302727) (lf 15704342629) (lf 11208302727) (lf 11208302727)) (lf 136901614297269) (lf 52233044189259) (lf 3178789)) (node (lf 47832447000599) (lf 1679561) (lf 1089997568963535010) (lf 3539291)) (node (lf 319523) (lf 128657491869899) (lf 139104127639757) (lf 13825605710)) (node (lf 130853629149350) (lf 1089990970954121427) (lf 9298262528114529304756) (lf 12215238710))) (node (node (node (lf 5033385995) (lf 138554706460786) (lf 5033385995) (lf 5033385995)) (lf 11584834534455803985946) (lf 1810525) (lf 3391797)) (node (lf 50031738724379) (lf 98531217821732469624815622) (lf 13208364209916567142438) (lf 3391851)) (node (lf 1876141) (lf 8707854109071898132620) (lf 16040943791) (lf 113259898847256)) (node (lf 102816485367955) (lf 14564368533) (lf 136904835801273) (lf 119858981978166))) (node (node (lf 927837190414786694) (lf 68723570860061) (lf 16980353229) (lf 3522881)) (node (lf 88521223397517) (lf 5436416071) (lf 8121032777) (lf 3342709)) (node (lf 6715398561535624495238) (lf 936862535504150670) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 12416622771) (lf 119311441748167) (lf 139104664395965) (lf 138550948364346))) (node (node (lf 14161191059) (lf 516151) (lf 14564335777) (lf 3490127)) (node (lf 1310862) (lf 1663051) (lf 131407546245291) (lf 3539325)) (node (lf 129205167055019) (lf 63228026200147) (lf 68727329415221) (lf 13825064995)) (node (lf 11437260579666835849238) (lf 136903762043093) (lf 2105593) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 12349530278) (lf 136903762043081) (lf 3293443)) (node (lf 15944596496403) (lf 499769) (lf 140752254075040) (lf 3408215)) (node (lf 10805813401) (lf 58829174300683) (lf 131407411765419) (lf 3473791)) (node (lf 11611234445) (lf 102158438002440724053245970) (lf 112434676557187076642734132) (lf 1876003))) (node (node (node (lf 891803995215036551) (lf 16644874360) (lf 891803995215036551) (lf 891803995215036551)) (lf 136901614182553) (lf 12765570287955624935450) (lf 3326245)) (node (lf 101715631349897) (lf 1876181) (lf 893029) (lf 3162467)) (node (lf 1400995) (lf 7315628109) (lf 1067481769849749676) (lf 15436218470)) (node (lf 1466419) (lf 6241820755) (lf 1693419988130267224) (lf 14631157850))) (node (node (lf 112160656195725) (lf 102816351084699) (lf 68725718556701) (lf 3522871)) (node (lf 14698127515) (lf 118210990497927) (lf 131407143526599) (lf 3285391)) (node (lf 1324087979878400006) (lf 100949364644900102929465358) (lf 7315726417) (lf 126454038577176)) (node (lf 133602945163411) (lf 52232775721043) (lf 9445854496202495295672) (lf 136351656640566))) (node (node (lf 936836693155233928) (lf 139100906021045) (lf 6376087639) (lf 3342661)) (node (lf 103914654638229) (lf 7047159881) (lf 1117020816129425608) (lf 3449251)) (node (lf 12416524425) (lf 5436465229) (lf 133605898215603) (lf 126454307012636)) (node (lf 12416622741) (lf 14430126278) (lf 1153060608667254972) (lf 15704342595)))) (node (node (node (node (lf 1543626759) (lf 126458467762266) (lf 1543626759) (lf 1543626759)) (lf 31339772813337) (lf 14564368537) (lf 3449251)) (node (lf 954862087250813074) (lf 1441185969646010400) (lf 1859683) (lf 3539287)) (node (lf 1319065) (lf 120410416455883) (lf 1071986469458493610) (lf 10470162460)) (node (lf 15906218125) (lf 133605361361107) (lf 139104664576213) (lf 15704342563))) (node (node (node (lf 900812294115631238) (lf 133056342933606) (lf 900812294115631238) (lf 900812294115631238)) (lf 1116994424628641944) (lf 121510733373595) (lf 3309863)) (node (lf 972878685320454292) (lf 56630151028807) (lf 1941733) (lf 3359079)) (node (lf 1384611) (lf 13758980237) (lf 909415) (lf 16912613500)) (node (lf 63225878470707) (lf 7852499029) (lf 141303956283577) (lf 15704899690))) (node (node (lf 113809185431687) (lf 103366643761306) (lf 14832853197) (lf 3506491)) (node (lf 12550627475) (lf 127007486173319) (lf 1071984270166999206) (lf 3457393)) (node (lf 127005338443943) (lf 131405666967755) (lf 1657385143260479568) (lf 138548666662936)) (node (lf 8929061900174174208146) (lf 52232775720983) (lf 1711436585663037532) (lf 119859250413626))) (node (node (lf 3422740499) (lf 139100905906333) (lf 14832836817) (lf 3244363)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 58830516477995) (lf 3187075)) (node (lf 1400875) (lf 14027448521) (lf 1099011914909499570) (lf 138548935098396)) (node (lf 1499191) (lf 66526426882121) (lf 909375) (lf 13825253454)))) (node (node (node (node (lf 4764917767) (lf 138553095848026) (lf 4764917767) (lf 4764917767)) (lf 8120639541) (lf 9150562459341049888920) (lf 3383707)) (node (lf 47830433718291) (lf 811075) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 10805813393) (lf 119860593524939) (lf 8389501035) (lf 12214992950)) (node (lf 131403384971407) (lf 120410953375891) (lf 9298276040563618513108) (lf 16644333688))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 33539064422427) (lf 120960977617050) (lf 3309867)) (node (lf 50029725442067) (lf 56630151012359) (lf 56631493189671) (lf 3506535)) (node (lf 1482921) (lf 15906611405) (lf 7449927759) (lf 11678187544)) (node (lf 102816619602099) (lf 14295916693) (lf 141303956185305) (lf 102266795671606))) (node (node (lf 13892706439) (lf 4094124061) (lf 139103053766861) (lf 3408193)) (node (lf 981886983818403986) (lf 1035941177416278150) (lf 1908841) (lf 3424627)) (node (lf 127005875364007) (lf 113813078204559) (lf 64329148424243) (lf 100066027552796)) (node (lf 7852204085) (lf 12617996333166656897046) (lf 141304224719085) (lf 128655343566906))) (node (node (lf 5570453523) (lf 1135011022429847708) (lf 14832771233) (lf 3408207)) (node (lf 10738679950) (lf 15638143177) (lf 13355938164155175485482) (lf 3416479)) (node (lf 102816082665643) (lf 941365585509941392) (lf 66528306159701) (lf 12215148598)) (node (lf 30239992635415) (lf 66526426767385) (lf 2097390) (lf 133054732320846)))) (node (node (node (node (lf 13355786375) (lf 15705350250) (lf 13355786375) (lf 13355786375)) (lf 101717107875993) (lf 51133398278219) (lf 3195173)) (node (lf 47832446984211) (lf 1745097) (lf 1089999767986790562) (lf 3244381)) (node (lf 352291) (lf 1679437) (lf 139104127639725) (lf 14362476630)) (node (lf 1071952929991475342) (lf 981902380739747986) (lf 9298276040562678857908) (lf 12483674170))) (node (node (node (lf 5033517067) (lf 138555109113976) (lf 5033517067) (lf 5033517067)) (lf 11584834533905444192282) (lf 68725718605909) (lf 3359031)) (node (lf 50031738707987) (lf 118211393167559) (lf 13208364209366475784230) (lf 3441003)) (node (lf 1876149) (lf 1695823) (lf 16040911055) (lf 117657945423896)) (node (lf 133603213615283) (lf 16443482325) (lf 1153058410180968664) (lf 12214640694))) (node (node (lf 114908697059465) (lf 4094074909) (lf 14832738461) (lf 3547567)) (node (lf 103914654638235) (lf 5973286983) (lf 13282196222757368004680) (lf 3252619)) (node (lf 8486285992611741450374) (lf 1071971074416656526) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 12685058227) (lf 118761685926086) (lf 139104127525053) (lf 13825065027))) (node (node (lf 12013756563) (lf 4228341815) (lf 17248755873) (lf 3162451)) (node (lf 1261710) (lf 50033081294923) (lf 130307900334283) (lf 3359103)) (node (lf 837765199746654370) (lf 63228026216531) (lf 68727597867093) (lf 13825761358)) (node (lf 101717107957927) (lf 119311441764505) (lf 3162371) (lf 14362124374))))) (node (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 12282380454) (lf 119311441666201) (lf 3326211)) (node (lf 29139004497941) (lf 4094107681) (lf 140752254009504) (lf 3424599)) (node (lf 10805813393) (lf 58829979607051) (lf 129207851638955) (lf 3506559)) (node (lf 15906218155) (lf 120410953392339) (lf 139104933028083) (lf 1876131))) (node (node (node (lf 84122371432583) (lf 16912449637) (lf 84122371432583) (lf 84122371432583)) (lf 833265998702641304) (lf 12765570287405265141786) (lf 3162407)) (node (lf 119309428072601) (lf 125358554317000) (lf 958565) (lf 3228003)) (node (lf 1466531) (lf 14027432139) (lf 1135037413527748780) (lf 15704653930)) (node (lf 32439284441139) (lf 7852433491) (lf 1693419988130267192) (lf 1425509))) (node (node (lf 1171471) (lf 846779546229620890) (lf 68725718491165) (lf 3359035)) (node (lf 102814874558611) (lf 127007083520135) (lf 131407143526567) (lf 3375473)) (node (lf 1324114368157466630) (lf 100949364644900102929432590) (lf 893033) (lf 128653061865496)) (node (lf 133603213598867) (lf 48934106587207) (lf 2072701) (lf 138550679928886))) (node (node (lf 936836693155217544) (lf 103916399599773) (lf 6376087631) (lf 3162439)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 1049465172316979368) (lf 3473785)) (node (lf 15637881001) (lf 5436465225) (lf 134156727894226) (lf 128653330300956)) (node (lf 16443187381) (lf 1777753) (lf 1139544861982818492) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 128657491050586) (lf 2617368583) (lf 2617368583)) (lf 3825655833) (lf 16711885001) (lf 3482023)) (node (lf 954862087519248530) (lf 581699) (lf 63229100089443) (lf 3178841)) (node (lf 1319057) (lf 129206509478091) (lf 1062978719843958954) (lf 1179683)) (node (lf 1062952877763674252) (lf 120410819158163) (lf 139104664576181) (lf 15704809578))) (node (node (node (lf 900812294652502150) (lf 136354877866086) (lf 900812294652502150) (lf 900812294652502150)) (lf 1116994424494424216) (lf 120410684874907) (lf 3326247)) (node (lf 972878685320454280) (lf 56630687899719) (lf 2007269) (lf 3408231)) (node (lf 1417379) (lf 14832771277) (lf 909391) (lf 85772107743256)) (node (lf 63225610002451) (lf 14564368595) (lf 136905641238745) (lf 16241770610))) (node (node (lf 11745239183) (lf 102816283967642) (lf 16980353243) (lf 3522875)) (node (lf 14698111123) (lf 127008023044231) (lf 1044962122311188646) (lf 3482023)) (node (lf 100616656707719) (lf 114912858300559) (lf 1990771) (lf 10469269532)) (node (lf 4094074931) (lf 48934106488855) (lf 1711436585663037500) (lf 12483076154))) (node (node (lf 5570224147) (lf 851282596235411612) (lf 17248788697) (lf 3293515)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 13355938164705535475786) (lf 3219847)) (node (lf 58827831861259) (lf 14027448465) (lf 133605831098546) (lf 1425443)) (node (lf 31339772796951) (lf 48934106505241) (lf 778303) (lf 15369617486)))) (node (node (node (node (lf 4765048839) (lf 15435874405) (lf 4765048839) (lf 4765048839)) (lf 8120639513) (lf 1794139) (lf 3522845)) (node (lf 30238247673863) (lf 630857) (lf 133606435250403) (lf 3473755)) (node (lf 10805780625) (lf 128656686547147) (lf 7315742797) (lf 12483428410)) (node (lf 131403384938639) (lf 133605092909203) (lf 9298276040563618513076) (lf 16912449571))) (node (node (node (lf 5033287691) (lf 138554169589866) (lf 5033287691) (lf 5033287691)) (lf 11584834534455804051498) (lf 120960977551514) (lf 3162419)) (node (lf 32437539397643) (lf 56630687883271) (lf 13208364209916567371846) (lf 3342697)) (node (lf 1876137) (lf 14832738445) (lf 16040943847) (lf 100065759117336)) (node (lf 100617462112403) (lf 14832836821) (lf 141303956185273) (lf 113261912113206))) (node (node (lf 113811198697607) (lf 8389107771) (lf 16980353237) (lf 3440961)) (node (lf 1286173) (lf 1035945575462789254) (lf 8121032807) (lf 3506547)) (node (lf 127005338427527) (lf 131405532684431) (lf 63228563054643) (lf 102265050841116)) (node (lf 7852236853) (lf 12617996333166656798742) (lf 141304224719069) (lf 133053390143546))) (node (node (lf 10403094675) (lf 1135011022027194524) (lf 17248788641) (lf 3440975)) (node (lf 1310874) (lf 14564270217) (lf 131407546245347) (lf 3441021)) (node (lf 129204361732267) (lf 1728595) (lf 66528306159669) (lf 12482723875)) (node (lf 11437260579666835947558) (lf 12691900403601361141784) (lf 17249050873) (lf 136353267253326)))) (node (node (node (node (lf 11208351879) (lf 16241279077) (lf 11208351879) (lf 11208351879)) (lf 136901614297257) (lf 51133398278171) (lf 3227941)) (node (lf 47832446984199) (lf 1876169) (lf 1876069) (lf 3211615)) (node (lf 417827) (lf 5436448843) (lf 130307900154029) (lf 14630912090)) (node (lf 130853629149326) (lf 1089988771796639890) (lf 2039929) (lf 1425475))) (node (node (lf 95118293082253) (lf 103916399648939) (lf 51133398294557) (lf 3408183)) (node (lf 50031738707979) (lf 127007486189767) (lf 131407277777123) (lf 3457387)) (node (lf 1026919682631073954) (lf 52232238784587) (lf 16040911023) (lf 119856968712216)) (node (lf 133602810945683) (lf 14832803989) (lf 1153058410180968632) (lf 15369420854))) (node (node (lf 114909770817673) (lf 8389107765) (lf 16980353181) (lf 3178821)) (node (lf 121506840682651) (lf 7047028807) (lf 136904835915977) (lf 3375481)) (node (lf 8486322021408760414342) (lf 1071971074416623758) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 12148170901) (lf 118761685926086) (lf 1153060609204256988) (lf 14630469699))) (node (node (lf 14161240211) (lf 4228358201) (lf 17248690337) (lf 3195219)) (node (lf 1318945) (lf 58829979623499) (lf 130307900137643) (lf 3383707)) (node (lf 1053937981860438178) (lf 50033618214931) (lf 68727597867061) (lf 14362632278)) (node (lf 101167352135846) (lf 14564384969) (lf 3187075) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc241fc39307b9 0x12da420c52d0a5e 0xf82421c28f052a 0x12e2422c2010ac6) (w 0xa9a423c11b0242 0xb9c1ae484985de 0x14b43d5484b86c2 0x213e37f86ac909b)) (q (w 0x196a1b5c36b06b9 0x2cc125465b8c26 0x214e37286e290a3 0x1b9436548558cae) (w 0x125c26546cb8dc6 0x101e20382a690af 0x1c4a42cc27b0f35 0x217602b885b809a))) (q (q (w 0x17c242fc4d70b49 0x1b7c430c6150dfa 0x219637f86de90c7 0x1bf2433c2170b51) (w 0x213c36f48698dfe 0x135c42f84b710d7 0x1bfc323486d8a5a 0x21be30786b28c8f)) (q (w 0x7140044871897a 0x21a643486de90e7 0x10c2432c8650c79 0x82410048758626) (w 0x21e60b184e890ef 0x212243dc3930861 0x21f61af8849864e 0x1bf443fc6ff0d8d)))) (q (q (q (w 0x220e0e282009103 0x15bc442c4c9040d 0x33c21a4887838a 0xd3c17980249113) (w 0x22360bd81a29117 0x217a447c1c30491 0x1c1c2f8489190c6 0x17c430987089127)) (q (w 0x225e02c87b0912b 0xf4a44cc2550ed5 0x504103489b8552 0x9e413d87b4913b) (w 0x21f643e8360913f 0x22450c2790f39 0xd7a451c127038e 0x3ea452c5f306de))) (q (q (w 0x1bb431b48a7821e 0x22a610881f68c6f 0xe241f083b90acd 0x22b60f3859c9157) (w 0x22be2bf82590b9d 0x22c617382ef07c5 0x22ce2a6887f0d59 0x722428c25110a1)) (q (w 0x61c2f048b583b6 0x191c32948b78306 0x22ee1d788489173 0x10dc21a8485090e) (w 0x1a7436e8660917b 0x1332224c4490532 0x1044244469d82aa 0x230602c80f8917f))))) (q (q (q (q (w 0x2aa461c77f0011 0x1dd400448c58806 0x231e36786788eeb 0x19ea464c4130b89) (w 0x1834320467b8d46 0x1bcc37a86548c83 0x233637f86909197 0x1922308c6110c99)) (q (w 0x184434c464d8dea 0x1e0e3c180088c23 0x22467c8cd0de1 0x1de400447998f32) (w 0xa6430486648ef3 0xdb415348d18c4a 0x122422d845711a7 0xd6246ac5f9090a))) (q (q (w 0x113446948d78592 0x236638185f091a7 0xda424348db8c1a 0x104420682a708b6) (w 0x191246ec5f911aa 0x115c1534895912a 0xc3421b48df88b6 0xff420348e188aa)) (q (w 0x1e9402c87ea87fb 0x119c23487fa880f 0x231608688c491c7 0x12b4257826f0bc1) (w 0xa9a472c13b027a 0x119440548e786d2 0x1e1c00448e98ffe 0x22475c2a70f0f)))) (q (q (q (w 0x1bfc31e48ed819e 0x23be42a85a88c7b 0x177a478c63d0ca5 0x2124479c4ad095e) (w 0x23d622784870862 0x1a0a47bc6e50d0d 0x23ee36f88f98dfe 0x81a47ec8f70ced)) (q (w 0x115415348ff82aa 0x240637a86f288ab 0x18840d986030c71 0x1ffc3bf813e8367) (w 0x1dfe32f82988c07 0x240e25684af0bc1 0x182609586090c49 0x3da312c5f90be9))) (q (q (w 0x161c2e04905819a 0x24262578568920f 0xf82485c0d101f9 0x49c103490d872a) (w 0x3343c1490f8246 0x5ec0cd491181a2 0x245613d87749227 0x143248bc0cd0011)) (q (w 0x16407e491982f6 0x24762a085f49237 0x15a248fc07d0011 0x125c28549218b0e) (w 0x249606780f69247 0x1a14493c6f50d25 0xd7a495c4231253 0xca4243492d8592)))))) (q (q (q (q (q (w 0xd6419482a6925f 0x5540d14931890e 0x24d61be880c9267 0x9543b64937905a) (w 0x9543b2493984ae 0x9843d9493b8fa6 0x98441b493d8ea6 0x135c25d493f8ece)) (q (w 0x250e3b880089283 0x23a487c90f0011 0x251603b83bf01c2 0x23a3bec77d0011) (w 0x12bc2b3408f83be 0xe2c1f049478952 0x252e091815c9293 0x16fa4a6c6a30e0d))) (q (q (w 0x8024a7c4ab095e 0x183c36649518382 0x254e29587ac8c1f 0x1b7c35cc6ff0d71) (w 0x153436585aa92ab 0x2566166835e92af 0x8ae11681350455 0x192c116c6e50da9)) (q (w 0x1b5637f86d08c97 0x174a4adc1c10495 0x182c379895d8a2a 0xa324afc28d0caa) (w 0x25862e888cb9196 0x1ae4378496384c2 0x259e36a86c692cb 0x1bda4b4c6df0b55)))) (q (q (q (w 0x183637185d10c1a 0x17ac28a84d712ad 0x76c0f1824a92af 0x25b648086e092d7) (w 0x8e24b7c5a70b9a 0x5fa4b8c28d1172 0x25ce125824f0306 0x186c4bac6ed0bf9)) (q (w 0x16a24bbc12b0002 0x1bd436945758aea 0x16a41e681f892f3 0x185430586df0c7e) (w 0x18fe2f786d10da6 0xf140fc88650b51 0x17bc31f855d07a2 0x182c35784bc87a3))) (q (q (w 0x1b4c37a86ae8c17 0x1b462af84bd0c7f 0x2369c2111069 0xb5a2fec5ff0bfa) (w 0x240436445ff85ce 0x21962b885ce8d93 0xd724bdc5730ab9 0x173a2ffc3610bfe)) (q (w 0x25724bec2570a2a 0x944146497f8de2 0x83c108874a9303 0xa3445c823a9307) (w 0x1e6a4c2c5ef04ae 0x14542e649878422 0x262e28a84ee9313 0x26362f781ad0479))))) (q (q (q (q (w 0x2634309c6130c9d 0x263e2b985d0931b 0x126a4c8c2110fed 0x1bc224dc1290952) (w 0x95c11c49938c8e 0x265e02a80fa932b 0xf424ccc31306c1 0x1c6a1e8c1ad0ae6)) (q (w 0x135c2d5499b809e 0x21fe43f8672933b 0x25c62f7825512e1 0x267e2b882510bc5) (w 0x5f24d0c1ad12e1 0x114c22a49a38496 0x16624d2c43108ab 0x23c40fc49a78772))) (q (q (w 0x1bb430d49a9851a 0x9324d5c12b0cfa 0x14942ef49ad8856 0x26c636786be935f) (w 0x16624d9c183033d 0x26d62f285df03d6 0x177a4dbc1ad0471 0x1bd435d49b98a26)) (q (w 0x26ee30982368d77 0x19f24dec3bd0bc9 0xe0c32f867d8dda 0x14438949bf8532) (w 0x19aa4e1c0591383 0xa64184865f0dda 0x27162b987f88cd7 0x1224469c44b11a5)))) (q (q (q (w 0x1644a149c7890a 0xbdc03349c980aa 0x273623f835e9397 0x2424e7c2770495) (w 0x274604181e50776 0xf8415e83f9054d 0xaf41f149d387ca 0x11c41f049d587fe)) (q (w 0x276637286b093af 0x276e29e82c906c1 0xa9a46bc53d11ad 0x8c1f249dd889a) (w 0x27861db82a693bf 0x278e02c854106b9 0x279600f802306b5 0x279e2fa847f01f5))) (q (q (w 0xa9a4ebc9d70869 0xffc15349e98772 0xb2c1f249eb87f2 0x27be084848693db) (w 0xa9a4f8c07f01a9 0x12041f1832705ce 0x27d620782a693e7 0x8ba4fbc47d01ed)) (q (w 0x27ac1f149f98266 0x27f61ad836913f7 0x166a4ffc3b1054d 0x28062de85c303ce) (w 0x16a2501c44b13b9 0x11fc2fa4a0587e2 0x282623b80f8940f 0x89a505c34b07b9))))))) (q (q (q (q (q (q (w 0x59c2734a0d83b6 0x1332507c5bd0b82 0xdb44734a1182b6 0x150402c836091cf) (w 0x8040b0894a9427 0x2250bc207142b 0x119c40547338e66 0x1bc42e94a198fde)) (q (w 0x25d432f46158c2a 0x12624bac2990002 0x167250dc53f0a76 0x204a50ec5db03d6) (w 0x2250fc7f708ce 0x119c3be412d825a 0x288603f87838f06 0x17cc2de84af1401))) (q (q (w 0x1eec23387b69447 0x1cec233873e944b 0x28a62468568944f 0x1212515c1c3040d) (w 0x1054516c489065e 0x1fa2517c29b0542 0x28c647187eb08ca 0x17cc15383b9135d)) (q (w 0xc641a6892e935f 0x1fba497c5390be6 0x12123ffc7ff08d2 0x230a519c4871092) (w 0x93a51ac77d08d2 0x23440954a378386 0x28e62bf857d11a3 0x28ee24382ef0909)))) (q (q (q (w 0x200251ec3b90bbd 0x1c6a51fc7f308d2 0x1e8a520c71d08d2 0x1e92521c7a108d2) (w 0x1cfa522c7a308ca 0x1cd2523c73d08ca 0x25ca524c79b041e 0x9da4b9c5390a82)) (q (w 0x1262525c5db03d6 0x58409f44998952 0x80410381e302f2 0x29360e1824b049e) (w 0x1c4a527c39307c1 0xc4421b4a51821e 0x29561de856694a7 0x241252bc38d086a))) (q (q (w 0xc4c1ac4a59821a 0x1e844738a5b8a72 0x1ea424b87ab0562 0x113c2f14a5d8552) (w 0x138c20285bc94bf 0x16f40b385c094c3 0x6ce0d9812a94c7 0x1c4a491c5371245)) (q (w 0x10d2532c5f3033e 0x15ba533c4390652 0x132424d4a698386 0x6de0db820094d7) (w 0x29b62f888690b51 0x25cc18d4a6f8ae6 0x1c024b9c24f0a0a 0x17c42108a71924e))))) (q (q (q (q (w 0xbf4181897494e7 0x29de20083e094eb 0x10c253cc18b0bbd 0x9841464a7b862e) (w 0x23be477828c94fb 0x1204242811506e9 0x92a53fc2a1053a 0x21642f84a8181a2)) (q (w 0x108430a86909507 0x1a46295898a8c2b 0x28ca4c5c5f31369 0xde44ba49b58be6) (w 0x10341534a3386fe 0x102c4fa4a858822 0x1c1c14085f093eb 0x108430a86990d46))) (q (q (w 0x1afc3678696950f 0x7840f582488d7f 0xa9c1c383149513 0x18c00c802e9517) (w 0xb241f2402f80ce 0x2a362a0819e80cf 0x16aa547c5f904ed 0x2a4e39a8a91842e)) (q (w 0xdaa54ac10b01f5 0x4aa1b5c5f3061a 0x75c46846238c46 0x1bc42e685d30756) (w 0x2a660e18568952f 0x1ebc54dc8591142 0x15c40ea857b051a 0x2a7612f85cf04be)))) (q (q (q (w 0x7e254fc58909d1 0x92c3ce4895912a 0x2a8e08b87129543 0x12da552c6df1339) (w 0x9ec0fc4aa789ae 0x2aae45085f09553 0x51430286a10c59 0x1ac45534aad8002)) (q (w 0x2abe2f887030dca 0x2ac62f8894d0d15 0x217a559c7010be1 0x2ad637986f50dc2) (w 0x2ade0a7821d0409 0x2ae637986f50e01 0x2af62e68abb8be2 0x173a332c6650531))) (q (q (w 0x133255fc6ff0de2 0x2a7c2658ac18046 0x159c2c685270266 0x1442561c2a1092e) (w 0x21345574ac5891a 0xa843d489d2955f 0x2b262fd8a0e958f 0x2b12565c58907f6)) (q (w 0x1ea4293886d030e 0x12dc43585aa958b 0x2b363d5884d09ae 0x283a459c8b3096d) (w 0x1e72567c5fb0816 0x9fc2f84ad184ae 0x16342d387b30b9e 0xdbc389427f8ae2)))))) (q (q (q (q (q (w 0x2b1c16b835915a7 0x27ac1ee4ac78a72 0x3da56ac2a10f52 0x16245674ad781fe) (w 0x1a8c3454acf8f52 0x17c455c85d295b3 0x2b76087837495b7 0x17cc56fc4850902)) (q (w 0x2b8e221875295c3 0x16341de8ae11589 0x2b1615085710772 0x17c437e8257157d) (w 0x2b9614185f0957f 0x12dc35986cf0e0a 0x2b9e3d58acd09ae 0x14d45628567091a))) (q (q (w 0x2b3c3d882b108ce 0x1e8416a8ad50f46 0x2b163d587a5158e 0x1204242811706e9) (w 0x1c1413f4ae98be6 0x1bfc36786df0de2 0x123425b86ad0d66 0x149c26b81870a22)) (q (w 0x163415085130f52 0xa841de8ae904ff 0x2ba63d084670a6a 0x10ec22b8a970f65) (w 0xd9438981170906 0x1bfc363854d06c6 0x1e7c26b84b70d5a 0xf9c29a87a70ede)))) (q (q (q (w 0x2ba42b3848d15d7 0xf9c1f683f10e6a 0x1ec41588513158a 0xb5456a87a3159e) (w 0x1eac3d28ac70f42 0x2b1e1b18342958b 0x1c2256acaa30909 0x2bb62f8823d0c26)) (q (w 0x10e4476c77111d9 0x1bc42e64ac5958a 0x1d4c37e84430dfe 0x1e6c13e80ed0be2) (w 0x1f43ce818b031a 0x228c4268527038a 0x144c3d487710012 0xa843d28a450f66))) (q (q (w 0xef41e085710ade 0x63627e85670b1a 0xf840c6891f0869 0x159c2b783b9077a) (w 0x63656284fd0ee2 0xf0642f86cb0a99 0x1b2e3d5884d09ae 0x191248fc65b14f9)) (q (w 0x84c44a4ac58cba 0x96c3a94aef8136 0x2bce1b1854c95e3 0xf8256acad50e69) (w 0xa843d48af593d6 0xaa41b1835895ef 0x144c29c827f0d96 0x16243d885710f56))))) (q (q (q (q (w 0x162413f87b08d97 0xef41dc82a115c2 0x1eac36587a10562 0xaa442d836084ff) (w 0x1b2e2fd87b115ce 0x2b9c42dc2b10f41 0x17d42fd86cb0f62 0x9fc2b3848d09ee)) (q (w 0x63457b87a3148a 0x841ac427f8f56 0x12438946cb86ba 0x2be656986ca95cf) (w 0xac45744afb8a72 0xfc439a8afb0f42 0x2ba61f385890f62 0xfc41f68aeb0e69))) (q (q (w 0x1e841588ac90f62 0x159c24684f715f2 0x1e8c28987a915d2 0xf9c3d5818d15ee) (w 0x63642687a504fe 0x173a13fc5f70be9 0x1c0c37b85f10502 0x213442f86e30dca)) (q (w 0x16243d885710f56 0x169a564c58d0f66 0x21a64c38a8310d2 0x2ae62f88ab90b9d) (w 0x70c3ce88a1157d 0x213455fc4d710d2 0xf843d887b3148a 0x15c41dc85890b1a)))) (q (q (q (w 0x63427e85670ade 0x8e20c6c7ab0a26 0x112c2184ae984b6 0x290c55f4af7831a) (w 0x14d41f087b10f66 0x15c41dc85890b1a 0xc4c2b3856f0f42 0x144c0c68af709fa)) (q (w 0x1c142f8418d8f56 0x1cd257bc6cf157f 0x9140be4af9821a 0x2bf6124879c95f7) (w 0x2b5257fc25104b6 0x56a56ac3e707e2 0x4cc54f84cd10e6 0xa842938537092e))) (q (q (w 0x1dc43d485371586 0x125c2b3858d0ade 0x70c555418d831a 0x1bcc37a87011506) (w 0x2a7e4e0835c90e7 0xb5a555c3e707b9 0x22561c3590d96 0x2a0a580c7710d96)) (q (w 0x283a581c6a30e0e 0x1202582c5fb0802 0x2a7a583c5fb0802 0x2c0c3454b098a72) (w 0x2c0e3cd809b07ae 0x110c585c1090ea5 0x1bfc37885cd161b 0x70c45085f10dfa)))))))) (q (q (q (q (q (q (q (w 0x104c15887351606 0x120424387a307ce 0x7842ce85fb160e 0x119c3d987a90ae2) (w 0x2c462fd85f4961f 0xac4589c3e10f45 0x1ac42d584b707ce 0x1c0c37f86e50dbe)) (q (w 0x135c4c38a830dfa 0x1d4c08380ea962b 0x8e438984430166 0x1974378864f0ba6) (w 0x17c437e87090dfe 0x1e74138827904ae 0x1ec458a81b90386 0x159c24684f71622))) (q (q (w 0x1eac19c81a5161e 0x1e8423387b3109a 0xcd4198851f1612 0x1ea4153832b0a36) (w 0x21a2075c513031a 0x22b410084d70ae2 0x15bc27b8b110f62 0x1e8423380eb0ad6)) (q (w 0x1eac198832b1612 0x634153851b109a 0x10c43d240eb8f52 0xa9c19a832b01d6) (w 0x5f2075c7a9031a 0x132c26680231146 0x78409f859d09c2 0x14dc2b3856f0a22)))) (q (q (q (w 0x146c28f80eb092e 0x1dc40c682a70656 0x95c57e40eb8f52 0x8c16a418d84a2) (w 0x21a60e188a08673 0x2b0a57ec0c50ea5 0xcc42404b098a72 0x10041538b0f866a)) (q (w 0x228258ac5fb0712 0x2c0c2f8807f146e 0x1a8c3838417073a 0xddc3d183d30d16) (w 0x15a457f8864962f 0x228406581c30ea6 0x1e72432cb030be2 0x219421b4b1981a2))) (q (q (w 0x1bc43838b170f4a 0x1a0c34586ff0d46 0xf9c20983d30e6a 0xcd419887b30902) (w 0xddc28982a10a36 0x13e427b87a30bf6 0x219629c8a4309f6 0xa9c4fa83b3141d)) (q (w 0x216c4324b1b8bf6 0x2c6c2fa87a30a72 0x3ac58a85fb109a 0x236a42dc7ab0f52) (w 0x217c54486e31142 0x1ec43d485710b3a 0x1b943818a8290cb 0x1e6c10985ab0dc6))))) (q (q (q (q (w 0x1bfc36f8a9091b7 0x2284548c5f10dfa 0x15a458ac8db0386 0x1e9439a846710ca) (w 0x1ec426b83930806 0x105258ec3e70542 0x1e8458e8b1f9546 0x14e427d84870902)) (q (w 0xa8407585f309ee 0x2c8619883350a36 0x245a440c8810be1 0x3ec4fb8b238092) (w 0x1c0c2f888a10e26 0x85c2d586e30dca 0x100c39a85f508fa 0x1cd2592c77107ce))) (q (q (w 0x1c4c10b8b27822e 0x2cae36f85ab1653 0x70c103833907c5 0x21342f88a831142) (w 0x2a5c08a8ae28673 0x2cac2a682e10e26 0xce437e86ff0d8e 0x1e842338b250906)) (q (w 0xe5c1c987a51602 0x21343d3876f0f3e 0x2a5e18e87ab09ae 0xa6435286ed0cbd) (w 0xd9c2be849515c7 0x1ad42a6885f096e 0x1bfc35186c70dbe 0x135c1e986830d16)))) (q (q (q (w 0x2be42414b258562 0x2c941f383f1165b 0x1e8c56187a11486 0xcc43d98b21152e) (w 0xc74195851b066a 0x153c3d3876f0f3e 0x3ac1bb851309d6 0x1eac42d87b1109a)) (q (w 0x2c8629c8ae0952f 0x2b0c17d8b0d150d 0x21341c48a451642 0x1ecc241851306ee) (w 0x12042fc838d0f4a 0x3ac15383af0762 0x2caa543c7a9152e 0x1852586c3d311f2))) (q (q (w 0x14442218b2585f6 0x44c2468753127a 0xfb41f8873515d6 0x2a1c3d082b1161a) (w 0x17e43d98527030e 0x2c8426b84810906 0x1e941c48a450f46 0xa9c1d783b1071a)) (q (w 0x216c3d88a970f52 0x144c07583770f56 0x12541f68ae2950f 0xd0c45983d305fa) (w 0x19cc56987a10562 0x1b1c36786ff0d12 0x2a1c1b1854d0d9a 0xe243d28a450f46)))))) (q (q (q (q (q (w 0x2a5c15383a3071a 0x1dbc3cf884d09ae 0x13ac2a787a90f4e 0x1ec407583770a26) (w 0x1442366c7ab10b6 0x5842e1485b85f6 0x1442459c4e1099a 0xa9c195851f02fa)) (q (w 0x2a5e0a884cc950f 0x147c2888afb086d 0xe34153832b066a 0xa6228fc537092e) (w 0x14dc58846618cc2 0x173257dc6cd15d7 0x22364c54d0d92 0x13a426584cd0046))) (q (q (w 0xb4a586c5370266 0x132c597c4cd0046 0x134a599c4d51663 0x21e42694b35859a) (w 0x13542a648798996 0x192437a8ab2966f 0xe5c16780088c93 0x92a59cc0eb0ee2)) (q (w 0x2042b4859d03d6 0xe74543851b00fe 0x105c0758771054e 0x125c29b88791672) (w 0x2a1e57d86cd0f52 0x2ce62978ad30f41 0xe4458686250a4d 0x3ac3b88a870542)))) (q (q (q (w 0x1b343d484970a6e 0x13a45604a8795f6 0x15a42ce81350012 0xe64153851f0a36) (w 0x21e454387a5071a 0x3ac3d4877115f6 0x3ae3668537092e 0x177a28fc3f115f1)) (q (w 0x2c62366c5f70b0e 0x28ac4504a8784fa 0x2bee29c85f49583 0x2b0a586c5b30401) (w 0xa9c29c88e7061e 0x3dc05984249633 0xde404f810f14ea 0x1e7c1e983d706fe))) (q (q (w 0x1bd434987a70ede 0x1c0c37286870e02 0x2cf649e85d09677 0x1204507845d0ae2) (w 0x171c3d48b3b07ce 0x1bc43d582b10bf6 0xd9c1b186fd0dfe 0x1043a94b3b8e26)) (q (w 0x2cec21d84430676 0x3ea59fc3630e26 0x2d061eb809b15f2 0x2d0e240845d1279) (w 0xcbc24281091279 0x2c2c2424b439686 0x2d0c2e8843b0886 0x2d041f38a0f0ae2))))) (q (q (q (q (w 0x171c3d48347008e 0x1bfc37882b10bf6 0x1c0c37286870dfa 0x17c438286cf0cf2) (w 0x1d4a5a0c84d0f56 0x10ec22189b5022a 0x2d0459d8b3f0e26 0x21343d482a70be2)) (q (w 0x3dc59180fa9677 0x2cea591c7710e26 0x1e6c3d185f510b2 0x2c6452187a10bf6) (w 0x2cfe0758a770f52 0x2d06188844d0861 0xa9c59f8b458f4a 0x116c3664b3f8f52))) (q (q (w 0xa9c59f8b478f66 0x139a59fc0eb0f52 0x3444504b4982c6 0x2ec53a84249697) (w 0x1d4c1bf83790132 0x11741e983d70e6a 0x121c3ce83e70826 0x1c4c0878b230912)) (q (w 0x1dbc3cf836306ce 0x1bd434985fb0f4e 0x1c0c37286870e02 0x11c52880fa86ff) (w 0x1c143678679068e 0x15c42e84b238562 0xac41bf8b22969b 0xdfe42687ab0be2)))) (q (q (q (w 0x121c591c1150e25 0xdc43894b4f86c6 0xf9c5a9c48116a3 0x10745abc3d316ab) (w 0x110c3a98b4f0686 0x1a1c33c837f0876 0x1c0c38286e50d9e 0xac42fd884d0be2)) (q (w 0x2c342b5437f8f56 0x121445086878386 0x1bcc0a0860a969f 0x2d0c2b885d11456) (w 0x70c343848d0ad6 0x17ec2e388a114d2 0x2d3a305c7ab109a 0x10ec22187530212))) (q (q (w 0x2cfc153837f0c16 0x1e841588a430bf6 0x29dc3d187a91632 0x1ea41538b450f56) (w 0x3ac3d482a7168e 0xd8c591848a86ff 0x182e33182988917 0x159a343c2170e69)) (q (w 0x12dc2b886f3891a 0x1b9436f86b110be 0x135c37e87030dfe 0x15bc0f0859c967f) (w 0x85c5664b478ace 0x171c5a3848d0f62 0xaa41f24b4f8f52 0xf9c2018735169e))))))) (q (q (q (q (q (q (w 0x8025a7c37f07c2 0x22840e1856b115a 0x1b3c38285f110b2 0x1e8415884b70d66) (w 0x135c42684651632 0x2d1c24687ab0f62 0x1e8c3d4837f0b8e 0x1ea41538b45169e)) (q (w 0xb540118ac0968b 0x2d3e2f88a8307ca 0x2d6610b81010519 0x1b8c3728703169d) (w 0xf8423383e70b4a 0x177c2b88afb0f42 0x1ea407588df0bf2 0xdfc3d884d7109a))) (q (q (w 0x2d3e5a287b30f56 0x22824d2c3111349 0x17c4541848d14d2 0x2d543d88b3f10da) (w 0x177c15885710bf2 0x2c6446f85f90f42 0x1e945a787a3148a 0x3ac5a287b3134a)) (q (w 0x21343d482a70f56 0x261c146437f86fe 0x2a0e3518698934b 0xdfa5a2c86910b1) (w 0x2bdc33c4acf959e 0x2d3e3d48a0e95ef 0x1eaa448c84d1121 0x22443d54aaf955e)))) (q (q (q (w 0x85c49e88ee9123 0xdd408b873507e2 0x3fc24082a114fe 0x2c842fa4b55890a) (w 0xdfc1de83b90542 0x2d6e1fc837e9643 0x84c434c8690f35 0x2cfc20685f10e6a)) (q (w 0x14e43d082b1159a 0x12342b587ab0a52 0x1e8c2fa83e70ace 0x2b3c3d8837f16b6) (w 0x7cc4344b3f9642 0x1b3c3448acd07ae 0x1eac26b84b70d66 0x11c07d41f38a52))) (q (q (w 0x4342448363068e 0x17c40f983f10e6a 0x19dc35986cf0e0a 0x135c25b86b10dca) (w 0x1ec43d587a30562 0x115c2ef41f38a52 0x12340f9856a8cef 0xf8429c87a10ace)) (q (w 0x7ce59f8b21159e 0x17d2434c2b1155d 0xfe41f041f383e6 0x25c2590ca43159b) (w 0x2bec5904b3f8202 0x2aba0f9c37f03e6 0xf3c2d54b5b968a 0xf3e3cd898703f2))))) (q (q (q (q (w 0x1d4c5aec10901ed 0x95c11c80b30176 0x193c1e781c30f3a 0x1bfc32e86df0c8a) (w 0x2d142f886fd0e12 0x1eac5ad884d09ae 0x159c24683cf834a 0x2b3c3d887a30ad6)) (q (w 0x19142fc87b28c8b 0xc5428441f383e6 0x146422085cc8c8b 0x1bc432f82990c9f) (w 0x1bf435286ff0dda 0x22442f8849507da 0x1dbc3cf8b45079e 0x2134275854f0f4e))) (q (q (w 0x3ec00f8916879f 0x216408680f7040e 0x5040ff465f9142 0x169c25c8209130e) (w 0x1bfc37286df0d62 0x51248bc6fd0e06 0x1a8425c862d8c5a 0xa6437f86630d5a)) (q (w 0x146436f82af056e 0xfc456485a510da 0x17c413d865f0e6a 0xf3c2b7848d122e) (w 0x1dbc3cf884d09ae 0x1ec41d187a70ee2 0x1ecc2b887ab159e 0x1e8c0f9837f0b1a)))) (q (q (q (w 0xade324823883e7 0x159c2b5848d16b5 0x1926566837e879f 0x245e3d5884d154d) (w 0xf3a0f9c64903e5 0x112c43a87a10562 0x1e943d183cf8f56 0x2b3c1bf87b103e6)) (q (w 0xd8c55184828c93 0x1c1457285a69593 0x19e437f86cf0dbe 0x135c29a83430ce6) (w 0x294424146738f56 0xac433983630cf3 0x21d417d87a10f56 0x19242b883bd0862))) (q (q (w 0x1e9456787b106fe 0xf3a324c7a303e6 0xdfc3d186490772 0x7cc3d28acf0f62) (w 0x21d20f9c37f159a 0x192652283cf8896 0x1ea40f98b2113a6 0x108a0f9c37f0542)) (q (w 0x29c4211437f8166 0x1c1605d86738be2 0x29c624383b70911 0x1ba42d581f10971) (w 0xd820f8c5ed0d6a 0x2abc3d846b58a0e 0x2b3e46f85de8dd3 0x2cc2572c2b10685)))))) (q (q (q (q (q (w 0x5f41f0813309d2 0x2d6e18a8435048a 0x71409984e91421 0xb34451800902fa) (w 0xef42c4887916b6 0x15bc2b382a10772 0x8fc0c1817c9423 0x1ea43b88a1096b7)) (q (w 0x2d7e2fc85e49423 0x2c1c24085af1661 0xc9c5af8b470bf6 0x28441538329061e) (w 0x14245ad85670f52 0x248c24b856f0a6e 0x7ce3b880eb03e6 0x2b82508c2c907b9))) (q (q (w 0x14e415083af0762 0x93c4504ae183e6 0xe74158807f155e 0x1e9423387ab0f46) (w 0xce25b0c5390f42 0x2cc2118699129a 0xce63d087a508ce 0x93c3ce88a10e09)) (q (w 0x1e9423387530672 0x7c43cd494d8f42 0x1a6400f86a3040e 0x1e94059842301f6) (w 0x135c07b87710012 0x14e43d087a508ce 0x1a6605980f683e3 0x1bd43498b638846)))) (q (q (q (w 0x7c45b2c5f10e02 0xddc4a683e708e2 0x117421d87ab0a52 0xe5c29c87a108ce) (w 0xa9c22687a516c2 0x159428187a915c2 0xce20f8c1f3091a 0x93c06e87530886)) (q (w 0xf8a4a6c7a50492 0x22845b3caaf0552 0x1e842338485129a 0x81c42c494d8f4a) (w 0x1dc400480fb003e 0x9240c4804296d3 0x228408781090676 0x14042b28b6908f6))) (q (q (w 0x7cc1cb80eb0a06 0x1a84109862c8313 0x1ac433185ab0972 0x1bfc37282990dbe) (w 0xab437e87030afa 0x62455785f11122 0x25341f384030e6a 0x1dbc3cf80090016)) (q (w 0x14a41bb87a70ee2 0xa9c18e87ab09ae 0x14e43d0846703e2 0x2b843d28b61072e) (w 0x17cc2b08acf0f66 0x159428187a901d6 0x2d4a0c4c1f3091a 0x8043cd42998be6))))) (q (q (q (q (w 0x1b3c3448b568c5b 0x290c15889170d66 0x7c40c483930f46 0x1eac1bb8ae1054e) (w 0x7cc24685390f42 0x1e920c4c7a90be6 0x14e45218529162e 0x10dc5a585f083e3)) (q (w 0x1a8c38381f1089a 0x1cd415883d30d16 0xebc20987a31486 0x283c5828b1b07ce) (w 0x140428181890f62 0x7cc1bb87a90ac2 0x1e842f985290f56 0x2bdc1a141898a72))) (q (q (w 0x2c5c209873483e3 0x12042b483e710ca 0xe7419483270102 0x1ea42e38ae1054e) (w 0x119c2f9852903e6 0x1e843d182b10f4a 0x198e075850f0a72 0x25cc1f388a11121)) (q (w 0xe74193807f0902 0xecc2b187b1054e 0x237c56786cd0ae2 0x1dc428786630f66) (w 0x1eac0f980eb0f52 0x1e9423381890be6 0x268a331c5390f42 0x1a2e2ce8a1d0272)))) (q (q (q (w 0x22840bc8a4b0495 0x5840ae46a388ba 0x2cea0aec201040e 0x3ac3b8868b0d46) (w 0x171c29c87a108ce 0x15a43d48ae1054e 0x296439a468b8312 0xf9c0c28b0302fa)) (q (w 0x1a2c5a884810676 0x1fc040815d0f36 0x2b84153839d0006 0x7cc07587a90ee2) (w 0x1e9423385f30a52 0x14e43d087a30562 0x198e33185050f56 0x16ac345c8fb07a5))) (q (q (w 0xc0ae898715aa 0x158c3d8839d09ae 0x237c56786cd0766 0x1e8c15886630f66) (w 0xddc07587a90ee2 0x119c2f987ab03e6 0x57629c87a10f4a 0x198e3d585c71639)) (q (w 0x228421380b3049d 0x1b3e10b88ee8d67 0x1b8c37286950d66 0x15c42b1825110be) (w 0x198c3d98acf16be 0x1ec41f384030e6a 0x26d4583848101fe 0x143c17d8329064e))))))))) (q (q (q (q (q (q (q (q (w 0x14a43d5837701d6 0x1e9423381890be6 0xe2415385390f42 0x198e3d481f302ba) (w 0x1e745a181c31349 0x194c34984230176 0x1bf438086ff0dea 0x122407f8b450be2)) (q (w 0xcbc21d85f30a52 0x1ace22d845d0ea6 0x11c407b824501a9 0x158c58287b10d66) (w 0xa9c22e839706ee 0x1ace3d287a90712 0x10ec1bb83390d45 0x119c33186b30ad2))) (q (q (w 0x62429c87a10f4a 0x7cc0ae8389054e 0x2d0c2e843398f52 0x1bf437f86a38de2) (w 0x2cf2371c7b30be6 0x1b8c2f847078de2 0x116c21d85290672 0x15c43d48389054e)) (q (w 0x57433186b30ad2 0x14e43d087a508ce 0x216219cc18903e6 0x1ec445688910402) (w 0x15c419c83e70802 0x62422d86b30ad2 0x14e43d087a508ce 0x7cc0ae8389054e)))) (q (q (q (w 0x1cd219cc6630f52 0x2d4c1f38403162a 0x158c58287b109ae 0x119c2f985290f56) (w 0x1ea41c482a70f4a 0x1b8e5a884868d67 0x43c02148658be6 0xcec0bc8a4d01b6)) (q (w 0x219423d88a111b6 0x119c29487a90ee2 0x141429c87a10f4a 0x1ec426b84030e6a) (w 0xa641f387ab0802 0xf9c20087b11122 0x1acc2b485710532 0xe2415386630672))) (q (q (w 0x1ea43d2846702ba 0x14e43d081f301d6 0x2d1457640db8312 0x14a40d282450f3a) (w 0x2d4a0aec0b302da 0x2c343d84299889a 0x1a0c37f86df10be 0x1e6c14c83e707a6)) (q (w 0xce62b882b1150e 0xf9c331cab107a5 0x5742b483390532 0xc44226850f086e) (w 0x1e8c52182a70562 0x1ea406d8393071a 0x1eac0f9837701d6 0x14e43d085f30a52))))) (q (q (q (q (w 0x227425c40db8312 0x16ac36f86ff0d5a 0x197c39a83f1042e 0x17ec3d884d710b2) (w 0x5762f687710bea 0x1eac5a28569091a 0x1ea415383b301b6 0x2c8c074418983e6)) (q (w 0x109c22180b30ea6 0x1c0437a86930842 0x21342f387b30be2 0x142c28482fb16b6) (w 0xddc07587710aca 0xecc1da87a501b6 0x7cc3d482a70762 0x17e456743398312))) (q (q (w 0x17d42fd86e88bcf 0x1a0e3d582b10cbf 0x2692349cad30901 0x141c07f818d040e) (w 0x5045698b090906 0x1b9432986b10972 0x1bf438184d70dfe 0x213458d85f10f62)) (q (w 0x1eac3d186830f42 0xa9c1d883af148a 0x179c3d9848d0f52 0xecc0c483390ad2) (w 0x7cc07587a9054e 0x62652287a301b6 0x1262047c079011d 0x49c0e643398252)))) (q (q (q (w 0x56e091815a839b 0x166224cc4af0b29 0x12bc2cd4507895e 0x1276094849c8b2b) (w 0x5f20e5c1270395 0x4940c0417d824a 0x5fe092817e8303 0x165a0afc12302bd)) (q (w 0x49c0e44597895e 0x166625788ac8393 0x14922cdc4af0b39 0x12ac2724525895a) (w 0x139e25584e689cb 0x149a274c4ab09d1 0x12b42914527895a 0x167609388b48a47))) (q (q (w 0x286a341c4af134d 0xef450e46ad8252 0x1ace0938b5a8d63 0x160a0b9c11d02e5) (w 0xa3c15d4583894e 0xc2e148830a8577 0x1372184c2910611 0x129c2c244dd8946)) (q (w 0x160625385808b0b 0x5120d8c11f0361 0xa4c1c141458236 0xe1614983848707) (w 0x51a0b8c11d02e1 0xa3c15c41478236 0xae60908492851f 0x1252248c1210921)))))) (q (q (q (q (q (w 0xb0444544938242 0x1b9613d88a8892b 0x29fa374c5f911e9 0xa4453a46fd88b2) (w 0x1c061498a328dff 0x2302c6050001 0x180400046078c0e 0x180630d812a8003)) (q (w 0x4aa30dc61d0255 0x1884095461d8c3e 0x76631d81d88257 0x17c2235c69f08d5) (w 0x1bd40ec45f18e12 0x185e32e861683b3 0x199a30fc6ed0d49 0x1bb431346218dda))) (q (q (w 0x18c637686308c4f 0x186a31dc6ef0cfd 0x1b74353461b8dde 0x18ae36e862a8cbb) (w 0x198230ec6dd0c39 0x1b1400046618dba 0x4ae362812a8003 0x19a230cc6a10c31)) (q (w 0x1a8433746678d42 0x181635086048cd3 0x18ba305c6a10c15 0x1944303462f8ca2) (w 0x48e09180088c0f 0x22098c1310011 0x46400441298252 0x49609280088233)))) (q (q (q (w 0x22093c1270011 0x1e2c004412f825e 0x19be3c880088ca3 0x2233fc7510011) (w 0x1e3c004469f8f2a 0x2638880088d43 0x4fa002c005027d 0xa5415c4007800e)) (q (w 0xae614a8490827f 0x4fa248c2950925 0x128415c413f8942 0x124625084908573) (w 0x1ab2249c4a90939 0x12bc358449d8952 0x1a9e2fc8a5e8d4b 0xa9c1c4838d0311))) (q (q (w 0x15a20c4c7a903e6 0x57424682010b32 0x2d142fd85f90f46 0x3ea0aec5f510b2) (w 0x7c1f186ad88fa 0x81c0b0894b0046 0x2d1442c815d0402 0xa840aec7ab0bea)) (q (w 0x1b1606d85f48d63 0x1b761f683e90c15 0x23dc35486ed87a6 0x1ec455788d90922) (w 0x1e7c3d386c50bf6 0xc741bb84eb0a9e 0x7cc0c480db0d62 0x2c643d085350562))))) (q (q (q (q (w 0x1eac3d48a450f46 0x1e6a377c1890542 0x27241ae42038406 0x119c3d08369061e) (w 0x3b40ef808c8deb 0x110c05987530226 0x108421386b30906 0x142c17d832d0652)) (q (w 0xa841bb85650a12 0x12345b340ed8dea 0x2acc49380ed0ad2 0x1bd4358884d16a2) (w 0x100c54940ed872e 0xaa41ac432d87ce 0x214c19680ec8d67 0x21343d584d711b2))) (q (q (w 0x3b61cb86f50d62 0x16642d38845130d 0x214c19680ed0ae2 0x1ecc3d884d711b2) (w 0x1eac36285f90bf6 0x3ac42686b10542 0x36c0f983970dea 0x3b63d286ef0312)) (q (w 0x197a196c68b10bd 0x290c1888509091a 0x1e8c58c850914ba 0x1ac407683930622) (w 0x7cc07587a901b6 0x21e206dc1890542 0xc5409282cd1622 0x3b6153838d0722)))) (q (q (q (w 0x36c0c4c5370be9 0x49c167839c8cbf 0x8c091468b8102 0x92c266807f0d63) (w 0x4e40f584e902fa 0x1a2c2b4859b026a 0x197c2fc85fb10f2 0x1ea407682a10622)) (q (w 0x125c284892303e6 0x36e06d853701d6 0x2b92076cad30a85 0x3b4240465f8602) (w 0xce42b383b9077a 0x1eca076c5f301b6 0x153428985150bce 0x1eb429887a909ae))) (q (q (w 0x14c432f46c581b6 0x2c6c36287b08cbf 0x1eb42988abf0c1e 0x1ea415383b301b6) (w 0xd8c5a286ef8f56 0xecc52284810ad2 0x3b41d88389075e 0xa9c06d83390be6)) (q (w 0x249c33a40ed8f52 0x1c0e32f87a08deb 0x159a384c0bb15d1 0x17d2388c0db0672) (w 0xa142d340ed81da 0x218448086df0b9e 0x22ac52247519566 0x2d1426b85150ea2))))))) (q (q (q (q (q (q (w 0x159c3d987b10ae2 0x3b42fc85fb0ade 0xa9c3d585310672 0x1dc606d87ad0f52) (w 0x2caa377c3630ddd 0x1bbc43084830a3e 0x15a43d88b4509ae 0x1e8c52280ed0bf6)) (q (w 0xec41c483af0766 0x1eac29883390ee2 0x1ea415380db0f5a 0x8e44c985ce81db) (w 0x344062879d1272 0x16343d98515168a 0x159c05981a50ae2 0x3b41c68a570ade))) (q (q (w 0x1eb419c87a9054e 0xce454d40ed81b6 0x1409346ef81b6 0x121c1b186c48ee3) (w 0x1934384875308ba 0x14c455f8ab30c1e 0x2a92362c0db0f5a 0x28b41f3878b90c2)) (q (w 0x24bc4fe478f8426 0x1e841b489311392 0x1e9415087a908ce 0x70c3c7879a8f23) (w 0x2b3c19884868f1f 0x1e7436287b308b6 0x100c39a87910f1e 0x14c43d48a2d07b6)))) (q (q (q (w 0x69406d87ad0f4a 0x1b161508081073a 0x1b123c7c2550519 0x36c19c856914a2) (w 0x1c443d586ef01da 0x1bbe10b8a7c8d8b 0x1c0a362c6c50f61 0x424243836306d2)) (q (w 0x1934384875308ba 0x14c455f8ab3118e 0xe7404085688e07 0x1c445a784010f2b) (w 0x3b415083390d8a 0x116c5a946c581b6 0x1c4615087a9168e 0x1c42422c2e111a1))) (q (q (w 0x1c4606d80ed0672 0x1e82432c3690a85 0x222e1b4889108ce 0x222c44eca51090d) (w 0x15bc5a3845b168a 0x3b415083390f52 0xf9c3d8857101b6 0x1c463d286c50e22)) (q (w 0x2184454c3e11489 0x1eb43d585310de2 0x36c19c856f168a 0x15c43d6843b1312) (w 0x1b1438885870f66 0x2bdc32f48ab81b6 0x1e841f084670f46 0x22ac240836306d2))))) (q (q (q (q (w 0x1eb43d287ab0a62 0x3b419c856f168a 0xabc46848ab81b6 0x22541eb8379041a) (w 0x70c3cd809b07aa 0x1c0c449879d15b2 0x104c3d18a450e6a 0x2d1445583e70802)) (q (w 0x1e7c3d3856f034a 0x1eac29883390ede 0x1eb43d280ed063a 0x1c442c387b301b6) (w 0x2bc42e8420d8d8a 0x5fa1bcc43b08ba 0x1a942cd82490272 0xc50b470391be))) (q (q (w 0x22ae0c182768e23 0x22b60598a370496 0x22b421188cd0d45 0x237c38187b30b16) (w 0x2164240843b08ba 0x15c43d287a91142 0x21942f7856306ee 0x1b1410682a102ba)) (q (w 0x2282351c0db01da 0x8ba456c7a90e06 0x80410381e702c2 0x22b42438859021a) (w 0x92c0c1817e915b 0x236e03f88b5849e 0x22b4200839d1142 0x36c0ae88650d46)))) (q (q (q (w 0x8342b180ed0542 0x218432946a38d8a 0x23d63d48702915b 0x245e2e888510845) (w 0x218455986f1124e 0x24c65288a2c925f 0x3b24a6c23509e5 0x36c47a49739262)) (q (w 0x261a47ac5630542 0x23d444e49a38402 0x1a8c3d8888b041a 0x1b142b8897307ce) (w 0x1e4247ac0ed0f4a 0x2184522839707b6 0x237c3d983790de2 0x1e7444e87a908e2))) (q (q (w 0x14c43d8888b11ea 0x1eb43d280ed0f56 0x1b14106857101b6 0xde64b983e70d46) (w 0xf5404d87110f35 0xe7439a889315b2 0x100420987a3148a 0x1a8c4b983e706f2)) (q (w 0x14c410683770ac6 0x1eb407682a10f56 0x812106c6c501b6 0x12ec10489870282) (w 0x199417082db0b56 0x15fc2be854d0c12 0x1d4436386df10de 0x1e7c3d38861157e)))))) (q (q (q (q (q (w 0x250a170c4d70ede 0xda44e4835f0596 0x119c52287a1072e 0x2d1c28a815d05c2) (w 0x17e42fd87b30f62 0x1ea43d2820d0be6 0x1eb43d585310672 0x3b418e82a101b6)) (q (w 0x434367873482bb 0x1ec45a385e504a2 0x3fc2b385710f52 0x3444ca879c841b) (w 0x1ecc5218ab30c9a 0xf9c1068587160e 0xcac19384870902 0x2cc0d28b45061a))) (q (q (w 0x299c2b3856f0862 0x1eb43d585310672 0x1052106c44d0542 0x120442c810d161a) (w 0x17d42b48865090e 0xa8406d8339168a 0x5741c980ed089a 0xde6086841485c3)) (q (w 0x1a8e2d488fb07a9 0xda43d082b10cc5 0x27241ad46638a62 0xac43d0830d0d8b) (w 0x198c55883d30552 0xda444e46638a62 0xa641f386631486 0xe4c1cc87a305c2)))) (q (q (q (w 0x1eac3d6820d06ee 0x3b40ae844d01b6 0x2d1445a88a0841b 0x1b7431142999696) (w 0x21843a88b2b0afe 0xb863b7879f0f4e 0xf4a331c30d1585 0xb8456c848307ce)) (q (w 0x1e8452182b11126 0x1e8c5a882990cc6 0x14541bb839309ae 0x17ec3d98b470f62) (w 0x113410685f30bf2 0x3b4150831d02ba 0x1eac29883390f52 0x29f2076c0db0f5a))) (q (q (w 0x23f41a4415d930e 0x1b3e1d88a54841b 0x1e462b483b30add 0x3e2432c929084d) (w 0xd1421280470166 0x2afc44988c71506 0x1a42445c3010a66 0xc0447acabf1362)) (q (w 0xc641ac48fb8a66 0x265629e85f492e7 0x1ecc47d89a58f42 0x2d143d687a5091a) (w 0x28443d048fb8ad6 0x23ec4d3c467148a 0xec41de86cf0f4a 0x23ee1db844b08ae))))) (q (q (q (q (w 0x2d142b583b915bd 0x1ea415388fb067a 0x1eca4dac0db01da 0x13bc28986770d22) (w 0x14cc2468abf1362 0xcf45aa49fd8602 0x19d435d86909437 0x1e8c1ee82a90686)) (q (w 0x1ecc3d883631436 0xee42c685890902 0xc044da89fd0ae2 0xcf42998a7b0f4a) (w 0x1ea415388fb0f5a 0x26d624680db01da 0x178c4fec18b0a49 0x23d233bc677143b))) (q (q (w 0x269247ac7ad12a6 0x7c24dac0ed136a 0x286c3d183dd0552 0x29ec29987a50602) (w 0x16243d885710f42 0xee45a2848106c6 0x159c2c6879111f6 0x1ea415380ed136a)) (q (w 0x120456980db0f5a 0x23ec4da85670772 0x36c07687a9054e 0x7c41d78ade83e3) (w 0x3b43d482a711f6 0xebc2408ad301b6 0x1ea415388fb03e2 0x1e920f8c0db01da)))) (q (q (q (w 0x290c233838914f6 0xe2452249b58f42 0x26544da4a1b871a 0x3b406d88fb03e2) (w 0x1a420f8c7a9054e 0x123418085d312ca 0x116436787a5127a 0x1ecc28a843b0896)) (q (w 0x24f4061824a91f7 0x15ac2b885cf04a2 0x26c45a288a10df2 0x1ecc28a869111ea) (w 0x13543a846f98f5a 0x159c5988b450ae2 0x254c37c848d0f22 0x1eb43d985150f62))) (q (q (w 0x1e9418083e112cb 0x23ec2fd85f314f6 0xa9c0f885f90f42 0x36c3d680ed0f52) (w 0x1d4c133817e9467 0x2cc221824b049e 0x228454184270842 0x159434888f50d82)) (q (w 0x1b061bb87ad091a 0x4cc0bf88a714c9 0x2cc4169802109d2 0x1e9418086c110f2) (w 0x17cc3d4838d0712 0x17e43d087b30bf6 0x292e06d87ad01da 0x1e941fc830112c9)))))))) (q (q (q (q (q (q (q (w 0x23ec5258a7b1466 0x3b406d87ad0f42 0x17e42f987a9054e 0x174a4b2c1f10bf6) (w 0xef449e856b10e6 0x21ce3d9843b08b2 0xbec569888506b1 0x21642b7848d0df2)) (q (w 0x221c0ae4885968a 0xd7408489c90ea6 0x1ec42f982fb06b2 0x218456986530bf6) (w 0x57607f85f90f66 0x2a74443c6090d55 0x1dbc3d3848d027e 0x218437886530a9e))) (q (q (w 0x28cc0ae86f89467 0x2214569848301fe 0x145443985f30962 0x17e44a987ad0f66) (w 0xd740e289c882bb 0x1be457782fb0f36 0x15ac24681a5168a 0xee43d187350ace)) (q (w 0x5741fc8479081a 0x17ec3d889530be6 0xb34094415d8bf2 0x272436082fb06c2) (w 0x1ecc2f98b450f22 0xe343d283910bf2 0x168c146439182ba 0x5b4170818d0b9e)))) (q (q (q (w 0x159436084f105fe 0x1bc43298515091a 0x1eb455f89b110c2 0xf4a170c0ff12a6) (w 0xb8443c82a90a3e 0x236447b8ad30906 0xebc3d287a30722 0xddc1c683b10712)) (q (w 0xa9c076896502ba 0x1ec44a985f30f52 0x36c2fc87b30bf6 0x23ec4da415d83e2) (w 0x2912170c7ad0f42 0xe461db844b1422 0x250c1668ad306bd 0x3b452288891392))) (q (q (w 0xfe450846c18be6 0x286c17083910d82 0x36c0f885f902ba 0x5763d482a701da) (w 0x10920f8c8cd12fd 0x110c05d85d3119e 0x56409142e184b6 0x1b0656984868723)) (q (w 0x1bca439c8810a99 0xddc30a46f386ee 0x1174381893d0ad6 0xa8406d87a90876) (w 0x19e2381c5c702ba 0x2d14180870316a2 0x24c428a88a10bf6 0x1c0e06d87ad02ba))))) (q (q (q (q (w 0x236c1ce89c91259 0x1c0c3d08369110a 0x2d1449885f31142 0x57415080ed01b6) (w 0x174a381c5c7082e 0x220646686f104c2 0x2d1c35c848d09dd 0x18542e983770de2)) (q (w 0x1ea421d845d127a 0x19e4442c5c70542 0x24c42fd851516a2 0x1eb40ae85330602) (w 0x24f456d467981b6 0x23ee2e3843b08ba 0x1d4c49e844315b5 0x23ec2418b230b8e))) (q (q (w 0x1e841b489530a2a 0x1eb40ae87030cf2 0x122c3a9467981b6 0x23ee2468b328e07) (w 0xe72442c5151109 0x15c457f85670102 0x174c2e6848d02da 0x26c4378869109e6)) (q (w 0x15ba496c697119a 0x2d141bb86f9091a 0x1eb418085c70842 0x105c150892d0886) (w 0xc04221815d12a6 0x3b42fa853d0f42 0x1be606d87ad0a2a 0x15ac496c5990401)))) (q (q (q (w 0x108442c8b4506ee 0x220422185c70542 0x19e422186f90802 0x14f43d083010a2a) (w 0x1eb40ae80ed0bea 0x30c45046f981b6 0x2596084888181ee 0x81a37cc6f90ea6)) (q (w 0x216445088db0722 0x4e40bf8a888723 0x2d141c8856b0b36 0x36c37c85fb1142) (w 0x171c0ae82a101da 0x1be630386aa8723 0x11741b88115090d 0x26d63a9871312ff))) (q (q (w 0x2924059816d146d 0x1ae453e842509e6 0x1bec378865b119a 0x1cd413081010ba6) (w 0x1e7422188850826 0x1b8c3d6851505c2 0xe444a9867902ba 0x1eb41808a5101b6)) (q (w 0x26940ae89b501b6 0x98456d42e181da 0x228c2b548858886 0x173412b85710f3a) (w 0xf4c1bb841d0ba6 0x1e841ac86cb0552 0x226a4d2c2fb0602 0x12345a3887906ee)))))) (q (q (q (q (q (w 0x2b644d286911137 0x2acc44986bb1202 0x14542e387a90f46 0xc0446b87a0934b) (w 0x1afc21349b585f6 0xf9424683770d22 0x3044a182cf10f2 0x17cc3d489f70166)) (q (w 0x3b423c89b50bf6 0x1d4c4d280db0f5a 0x17cc2fd8479110a 0x57415080ed05c2) (w 0x14544a9867907ce 0xb861c880db0f5a 0xe4600380051285 0x134233cc3770ad5))) (q (q (w 0x221615484d50282 0x5724d2c00301a9 0x116c44e89b596a2 0xb843d985f902ba) (w 0x28460d28a2885c3 0x1eb44a9851515b5 0x21de0d288769437 0x2c7a14cc0db0531)) (q (w 0x113424084870542 0x57417087a5136a 0x1b0c48f87529453 0x123407f86911646) (w 0x1eb43d487b3168e 0x15c412888ee8d87 0xcac36185e70bca 0x1cd4218821705f6)))) (q (q (q (w 0xf9c51484030726 0x1ea4243848101fe 0xa6422682a101b6 0x1ec40ae82e10f4a) (w 0xf418445e7936a 0x4fc1b384ef09e2 0x182435586710cca 0x85422285a30a9a)) (q (w 0x24f453e85d30b9e 0x1dbc3cf87a70ea6 0x173a2d1c7b30a2a 0x13c40b6818d1472) (w 0x1e8424685650556 0xf4c154835910f2 0x1e9c3d4843106ee 0x14543d8876f0f3e))) (q (q (w 0xbec44d88f48d87 0x1aec3d187a90d86 0x224c56c8ab31202 0x1b0e4a987ad0f66) (w 0x1cd407f81130b45 0x1b0c1f383f10906 0x1aec48086530d8e 0x153c3d18ab310c2)) (q (w 0xc7415080ed0962 0xb843d28299089a 0x17cc4da87b102ba 0x1eb42f385f912a6) (w 0x32c3ce45a381b6 0x29f4146875304ae 0x226e0808afc8d87 0x23d2361c2170d86))))) (q (q (q (q (w 0x2d1c17d891f891a 0x1ecc2d183930862 0x36c3d485e70bf2 0x1e9414c844d0542) (w 0x10d206dc15d05c2 0x113444e429986ee 0x10c22d1c5fb16a2 0x168c06d45e7864e)) (q (w 0x36e0ae82e10f4a 0x2724170c39707c9 0x14f41b482c906be 0x1e9452284670f42) (w 0x10c41c98a428b47 0x26d6226832706d2 0xd7421883991391 0x28a6521853d061a))) (q (q (w 0x250c519c2cf07c9 0x28a41c98a67019e 0x36c2d1844d136a 0x218206dc0ed02ba) (w 0x2b4c2d38b210506 0x174437886f710a6 0xec422c843b127a 0x1ecc06d87af0ae6)) (q (w 0x21343d482a708ae 0x1bfa076c7ab09ae 0x1bd4210415d8702 0x3b607687b08507) (w 0x214c08686870b4d 0x122449e85d10dee 0x15cc22c83b70876 0x115c3d980db0f5e)))) (q (q (q (w 0x1eac26b87a9054e 0x85c05687348b47 0x1bdc42985a70412 0x10ec23b893d0ba2) (w 0xefc1db85a30f66 0x1ecc3d7857308b2 0x36c3d482a708ae 0xa321dfc7ab09ae)) (q (w 0x233c21145a38cb6 0x1ec407683be8deb 0x1734467842081db 0x1eb43d085150602) (w 0x17421dfc5370a7a 0xefc2fa48cf8de2 0x28a62978860936b 0x15cc4da837d1625))) (q (q (w 0xdf45b149b58f66 0x1bc44668b131473 0x26d423b893d0ba2 0x1ebc3d885730876) (w 0xec41db87b301b6 0x115c22587a508b2 0x26d607687a9054e 0x19124d3c9a70f49)) (q (w 0x15642e6848d0a26 0x1a54466822d0de2 0x26c3514a498846 0x3b44d389b48d47) (w 0xa9c22583b1076e 0xedc50740ed8f52 0x17ec3d482a7077a 0xc0430a49b581da))))))) (q (q (w 0x1eb43d086158a2a 0x24f42fa85370a7a 0x130c2fa4a4b86fa 0x29363d183dd0987) (w 0x29342fd8a4b0f65 0x10ec4da85bd0bf6 0xef41d88457076e 0xa9c22587a508b2)) (w 0x17ec06d87af0f52 0x9b581da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,1026919682631073927),(3,1026919682631073939),(4,9799073926),(23,62871522074282909435568268),(51,127008023134415),(71,116560246309013),(109,16309092526),(117,1094505017351143598),(118,1117014217314599086),(140,9798991907),(145,11208376454),(146,11476811910),(147,12013682822),(148,15234908294),(149,220458792681506),(150,11342594182),(151,11611029638),(152,12147900550),(159,194621209362531),(162,161631833481222),(163,161635054706694),(173,819750800968704134),(174,19109680905699008494701080303833989126),(175,1035927981128999046),(184,163831125205002),(185,163834346430474),(190,102266259734699),(191,128654538801323),(192,128655344107691),(196,17181794535),(198,801736402593095741),(216,11289668611578937106450),(217,34458075469069042502090770),(219,101167352160403),(228,837769598330101906),(229,1089971177462849682),(230,1089973376486105234),(236,126034796609696959604080660),(248,1562817797355700284),(249,1094503916161794222),(257,828760199649345590),(262,103669447739032468481163278),(277,136351858475160),(278,3449203),(319,16980582638),(321,12359741918334014865482),(327,12027664488512367419398),(332,120960977158227),(347,33248928306544325905760282),(348,194620672491619),(349,12027736550504451858438),(368,133605092802707),(388,12175256455500821782538),(389,12175328519691929477130),(406,299616552156283516705145765958),(412,15705358563),(437,9482612856018315649166),(444,9150562459341049888929),(447,12765845008632473411666),(449,12470404365078758055954),(450,12470512451469814947858),(456,1026919682765324456),(479,4848067876163784438734432936616018),(480,299616552414600992929029488720),(487,1058466323251216591),(488,309521584070567438007828676663),(510,1026940026482163865),(515,119856364732494),(548,247616118703174372530829410332),(554,1139536064883155144),(565,1765463286772056142),(581,9445723876416245964881),(584,194621209395299),(585,16242262243),(586,7711671379547378729095),(588,1135043461982863572),(589,16242229475),(590,16040878255),(609,140753126613191),(622,1621361843598311496),(626,136355080093896),(627,128108541313192),(628,136355079848104),(643,1117027414004367540),(655,783714853969403991),(657,138554371817644),(658,130307833036972),(659,138554371571884),(698,13872496542212319518776),(704,13724918087124272185396),(705,13724936101522781667380),(706,13724936103172250435636),(714,1135041812513849524),(715,1135043461982863540),(716,1135043461982617785),(717,1135043461982617780),(718,837771247731761298),(721,1950092727538876448),(755,990912328639324365),(760,237501894344766),(766,14351864145614343323654),(767,71939572733228475556675718),(768,213311967100962),(769,963869287847886934),(770,14942159955973048975366),(771,15089733908562725388294),(772,224856839192610),(773,14942313105852063088706),(774,1697925786780794940),(775,3481969),(776,2842939),(777,3547451),(778,309517352055422027111600873532),(779,3547421),(780,3318049),(781,216060746170402),(782,218259769425954),(783,3187043),(784,3187015),(785,222108060123170),(786,2072814),(787,3186983),(789,3252519),(790,101167016558646),(791,3350823),(792,3186987),(795,3186995),(797,3219795),(798,3383607),(799,3039591),(800,3449143),(802,71939794188743398680805580),(803,3383611),(804,71032288068205194945871967),(805,3039547),(806,3416379),(807,1711436585662898253),(808,126453636186214),(813,3547457),(814,3252579),(815,826976288808761382545797021775),(816,14647165200672710262850),(817,589328980015106640997672132808),(818,15052993570294320398402),(819,3318087),(820,3318091),(821,2028463814962558657141726528421898),(823,133050705952882),(825,33248928441669358700707866),(827,77380587606844530918858956),(828,134156727500883),(829,3514703),(830,3187027),(831,85771705958428),(833,1117027414004408500),(835,95667713155129),(837,8523377663334973759667),(840,1630371791766306890),(841,1153042465383112878),(844,1310747),(846,8781695141208057634991),(847,136349240836216),(848,128652659441770),(849,2454458792543970109280403805626393),(850,136355885326525),(851,139104597270716),(854,17248755854),(856,13356032146),(857,1071971074416656455),(858,71939757259216007539810446),(860,3383659),(861,3416427),(863,2974043),(864,1153042464778862752),(865,792347820251432341203518472217),(866,936862535504150674),(868,37783212003037601944272976),(869,1071971074416656519),(870,1139547611231781084),(871,133605831188693),(872,284759458296147542561427701798),(873,1117021357562339383),(874,3383667),(878,122408203798455938494070850),(881,1153042464644645024),(882,1396182408629731366),(884,9335038908926667669664),(886,67299104170307531057972358751642501186),(887,96718677800158403284410393),(889,134156726853715),(890,14056842373115293614106),(892,13097485548602093813766),(894,1153040266158522525),(895,2028466290842674116885172300431366),(896,2028466291749516060052333485178886),(897,9445723876416245342236),(898,272375221794155386476199108637),(899,124528657363032060067741788),(900,94905288935628472513347613),(904,1035928531555958931),(921,83572682702872),(936,309521584107528491697550639166),(952,8412526043962317013138),(954,100065357119542),(956,102264380375098),(958,113259496652878),(959,14315123807345938333762),(961,981897978263421023),(963,15369126022),(965,36574064790961193207971896),(967,11806195462790361382941),(968,133605831123122),(970,73753441132045579415355603),(972,138548264091772),(1023,125908444364895),(1055,1094495120471548102),(1056,15436726383),(1057,1612349146718330947),(1058,247614909555980318217855205410),(1059,1612349146718330915),(1060,1026940026280878283),(1061,1071970524325290126),(1062,15436464239),(1063,3383655),(1064,102816283074587),(1065,3449209),(1066,3088705),(1067,8966189605742343676102),(1068,12215238719),(1069,1071985919098437707),(1070,13892706439),(1071,1693419988130259032),(1072,227056533880894),(1073,207265324580926),(1074,12654889822963007832090),(1075,1693419988130136089),(1076,4665385048547362023869695761440830),(1077,3088743),(1078,4464634540025912688710),(1079,3481959),(1080,15680227915243555700774),(1081,4058770142156770902078),(1082,1058466873409683663),(1083,12281389107),(1084,74962182506742967994745030),(1085,1094495670428688586),(1086,71939498959765728715653262),(1087,3023183),(1088,95668250320959),(1089,133603012305043),(1090,1071983711954198567),(1091,195170025242658),(1092,120960977617043),(1093,396173154805398646354405351486),(1094,8781708627814261244046),(1095,1094478076094898346),(1096,69519654639778161364762686),(1097,235302871089214),(1098,33248928306542126614069270),(1099,136353334550648),(1100,1116978477548412987),(1101,986383986307899417),(1102,140752254009518),(1103,12483739711),(1104,12483674175),(1105,133603213598854),(1106,1157538916976435342),(1107,1187982),(1108,981903480116854879),(1109,1135011022027186332),(1110,176478999003198),(1111,14020088512500382261301),(1112,14430118089),(1113,77380440005868694613459113),(1114,1053945129088696474),(1115,1153060609203740843),(1116,2629947),(1117,1026940026213769419),(1118,9445759907415308107930),(1119,1153035867306328217),(1120,113811198836890),(1121,117657543163990),(1122,118207768854664),(1123,3481935),(1124,9445854496202495033497),(1125,1715905546915610656),(1126,3383643),(1127,1855551773738762300),(1128,30226244885683271100694562),(1129,1026942225773895887),(1130,1139536064547512480),(1131,1040449725382910154),(1132,230904824578110),(1133,8634026588833729331347),(1134,1139536063943147673),(1135,139103523545288),(1136,1139531116141191322),(1137,119861129502799),(1138,1153060608197214364),(1139,125358554357967),(1140,125908712865887),(1141,954875284611547270),(1142,120408201453702),(1143,36574286084318489246892064),(1144,2629943),(1145,140754468774108),(1146,70728580477397293444186174),(1147,3449175),(1148,3383639),(1149,71939609626716073085444195),(1150,2810191),(1151,127005875388591),(1152,3416445),(1153,140754468774076),(1154,12550668435),(1155,9445872513350522044600),(1156,133606032556210),(1157,14698373262),(1158,120411020517523),(1159,12282118278),(1160,102814740168794),(1161,1071985916481233062),(1162,100065357119551),(1163,63145347976549743944811082590192361554),(1164,8781713157803979792559),(1165,13892968602),(1166,17181565103),(1167,70730536052960331804786750),(1168,1139547611231699122),(1169,1094504467595583658),(1170,14698152083),(1171,3416411),(1172,2842967),(1173,12654889823513367691290),(1174,9298276040561604878514),(1175,31074314979901931255282930780346138686),(1176,140751985549486),(1177,8781690611216728539278),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,138548934582331),(1181,1035930179346415677),(1182,138550143320125),(1183,1135035759427665981),(1184,13208413752811003101222),(1185,11678138502),(1186,121508115734677),(1187,16309330130),(1188,118761685950611),(1189,1035923583082487942),(1190,896301837887633367096686501915),(1191,140754200338616),(1192,102816686727315),(1193,15704899695),(1194,3088747),(1195,309521583775455566025487679544),(1196,8781690624962771140743),(1197,846779546565034131),(1198,1711436585058926652),(1199,37782879880554190159151136),(1200,37783211921947516931080224),(1201,37783211921947516662448157),(1202,11678228543),(1203,3039601),(1204,1855549573910167608),(1205,102816753819802),(1206,3121529),(1207,37783396497499936804012088),(1208,28714165183877209697525786),(1209,71939720325196013834436806),(1210,2028448957264014187361744988487686),(1211,30225580694789332557447174),(1212,3416435),(1213,13651153631026661179442),(1214,1711436585663029307),(1215,140751246958737),(1216,1441255788768591904),(1217,136349642858551),(1218,37782437010074333683646490),(1219,100067236061241),(1220,1711436585663029340),(1221,626472622208519147851827871956),(1222,130870463152294965243363354),(1223,14020088512500852293692),(1224,1117005962520502327),(1225,3121467),(1226,17181761743),(1227,13892845703),(1228,8781708645408595034254),(1229,113261442883662),(1230,1693419987257720888),(1231,1153060607592669245),(1232,284754923200821343185275166746),(1233,828760199648976953),(1234,981886983818403975),(1235,8523377665533929701471),(1236,18740564065547416412356630),(1237,186373932220450),(1238,8154447284909110681770),(1239,5132041435793224182694703357558956),(1240,3481963),(1241,1071960626908471438),(1242,995407681258111070),(1243,94904919870141509616984090),(1244,1153060609204125805),(1245,15975159623998677336106),(1246,9445872511151029002428),(1247,2028463815567242959403672777801746),(1248,13892960399),(1249,1695887),(1250,9298086821201158496334),(1251,9445759906865351352480),(1252,13892731023),(1253,8006823787224095662220),(1254,9482698424410766057614),(1255,76169226528751006384357530),(1256,537329452481481841116341010579),(1257,1026938926635016396),(1258,14430101705),(1259,986406529988305050),(1260,3449191),(1261,1040449725315760270),(1262,1026942225773920456),(1263,118211594215559),(1264,1026942225639637192),(1265,114363102478511),(1266,936862535503896711),(1267,15973621902),(1268,1103507267595632840),(1269,125358889951436),(1270,118211594543239),(1271,140752254009501),(1272,981900729727025307),(1273,77379665161544558444183755),(1274,136904500256972),(1275,17248755866),(1276,1116994424494465176),(1277,125358755643590),(1278,130307833036989),(1279,1026942225236984008),(1280,633901471628318969762189869268),(1281,125359158419656),(1282,13872496542762007986201),(1283,15973621921),(1284,141302076489870),(1285,7969961829225159319755),(1286,833265998635532440),(1287,77380440032889742756085960),(1288,134156726853683),(1289,113813011087535),(1290,8486326530506415726726),(1291,1035928531555958918),(1292,125908712800351),(1293,70728580477395094286614588),(1294,77380587606846181125882060),(1295,1117012568180719711),(1296,8043730788918840311903),(1297,76171514204272862397399252),(1298,981897980679020598),(1299,981897978665754648),(1300,227055460016190),(1301,133603213631654),(1302,140751985549472),(1303,9445849976108381110424),(1304,119861130412127),(1305,127008023134343),(1306,963883579753939039),(1307,1094477526070542490),(1308,104577986872734651037474903),(1309,140752253952160),(1310,9445872506202152968405),(1311,1053959974374162527),(1312,117661569777759),(1313,117661570023519),(1314,119861130149983),(1315,981902376712265752),(1316,21742457489618463970369823275195731716274970574874),(1319,133605361385687),(1320,1425569),(1321,1058466873409642650),(1323,1094498968963555482),(1324,12550611091),(1325,1058466322915647686),(1326,601709891860405387407429132359),(1328,9445854496201354322089),(1329,1153058410180837545),(1331,120410617782426),(1332,1094498968359362743),(1333,133056142303399),(1334,36574286183415275114184760),(1335,309521584070634995852476137528),(1336,140751784247456),(1337,33248928441669358700806206),(1339,16711868626),(1340,9445872510600199250093),(1341,8634067138824709456076),(1342,11806479191216153165853),(1344,120409141239986),(1345,3514715),(1346,125358889861273),(1348,134702725243050),(1349,68916704768358342830153928),(1350,113811198918798),(1351,1157529020164047004),(1352,36574064795464792835342361),(1354,10268844174),(1355,8781695141208057634985),(1356,1099011914909311159),(1359,1071971074416656558),(1360,846774598158729274),(1361,11678261401),(1363,13208413752811003330630),(1364,1396146674501828630),(1365,118211594469465),(1366,19949268447660420387389446),(1367,69519654639768265759965246),(1368,188573626908734),(1369,228705801322558),(1370,1715937986267111512),(1371,100616656593031),(1372,37783212003037601272938556),(1373,209464347836478),(1374,37783212003037601273184318),(1375,233103847833662),(1376,1094475326443274303),(1377,71939572733229025648525512),(1378,3547447),(1379,100953017172291988040007750),(1380,990910676955504721),(1381,75264598424583762018476232),(1382,14430150866),(1384,102266259349565),(1385,14027448494),(1387,1261601),(1388,3514711),(1390,941365585509941409),(1393,13097638698481107927106),(1395,11678113927),(1397,16712032487),(1398,33248928306543775545901082),(1401,1657439569220305000),(1402,125358755692748),(1404,11678261272),(1405,17181794511),(1408,8781587041621250523282),(1410,9187577553475574882504),(1411,136903963369680),(1413,11678261276),(1414,1121531011953778866),(1415,140753394925773),(1416,2040046),(1420,71032878431571747421151432),(1425,11678261405),(1426,502641438866647457640632434748),(1427,95668317331480),(1428,95668317134905),(1429,15200900831590640058456),(1430,990910679237378072),(1431,589329584920792352575284904135),(1432,71939646596776410226475208),(1434,8781690634858375987335),(1435,1657452763359838288),(1436,14027178095),(1438,114857250806115026670092380),(1439,28714165183877209496174617),(1440,129207314825421),(1442,133602676686911),(1443,76171477315282266889027794),(1444,1049465172316979367),(1445,120408201453631),(1446,1711502556964552764),(1448,14027432110),(1449,1153042465383096494),(1452,11806461176817912094745),(1454,1286298),(1455,139104060407996),(1458,48361091491670331704885310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26d452289a71609 0xef41d8844b076e 0x3b607687a9054e 0x17424d3c8ad0519) (w 0x1bd612d80bb0dea 0x26d637888cd1471 0x174438485550845 0x153443f83429473)) (q (w 0x6942ae487f8a5e 0x24be559892f12f2 0x149c0c3885b10fd 0x135c15886450a26) (w 0x216e3d087ab0936 0x21e435482a90dd9 0x2b642ac848d0572 0x12c4559889312f2))) (q (q (w 0x12145698adc8ddb 0x174243fc0ed0902 0x15cc2218261136a 0x30c07b49b58f62) (w 0x1bb4378864e9497 0x26d43a9888110c2 0x1ea43d0885b0a5e 0x13ac20b879f0f4e)) (q (w 0x1ecc2b985f306fa 0x1ec406d87af0bf2 0x3b42418ad306c6 0x2922327ca5110fe) (w 0xf8407b83770166 0x173a376c4170886 0x144c2938187031a 0x15640d2848d0c8a)))) (q (q (q (w 0x6363d984170aba 0x25e40c6837707c1 0x22044308ab30de2 0x1e8429786ed0ea6) (w 0x17e43d985730be6 0x3ea376c0db0f5e 0x149a42dc3e306a6 0x29362888a49830e)) (q (w 0x2b4c3764a558a12 0x193c3d180ed0906 0x2c2a327c7b110fe 0x1bbc39a46ed94fa) (w 0x1c4c37d81170cb6 0x15cc22182610ba2 0x297e58586ef81fe 0x1eaa327ca510c9d))) (q (q (w 0x3b42424a6590f2 0x22044da875294eb 0x17e43d980db0f5e 0x26d659887aa9103) (w 0x1d4426a84d715a6 0x15cc2f987a31102 0x36c3d785f90f66 0x1244a148818f62)) (q (w 0x3ec1ba838b14ff 0x1ea4153885b07c2 0x124c07684831102 0x1ecc28a80db12a6) (w 0x193c3d6887f0bf2 0x144c2a6464f94a2 0x1a243d9860f0bbe 0xac419683d30ae6))))) (q (q (q (q (w 0x7c091488189ae 0x3dc10380cd150f 0x1b542ae81a501f6 0x1e82549c5a90dbe) (w 0x14dc29c87ab1102 0x178c2ef818b135e 0x228454985730f66 0x17d41b1821710b2)) (q (w 0xf9c07685ed090e 0xdf420687350772 0x1ea415383f90f46 0x29ba440c0db0f5e) (w 0x109a4d7c2171672 0x1bfc2fe83450066 0x1e8404a80990c02 0x153456983d509b6))) (q (q (w 0x249c33d8ad90aee 0x2acc4498a6d0d8e 0x1dbc3cf87a710c2 0x2ce410b836306fa) (w 0x26bc3d985df0a26 0xf9c07683a3090e 0x1e8c20687350772 0x1ebc3d482a707f2)) (q (w 0x252a1d1c88101b6 0x21e407d8161003e 0x12343cd8201040e 0x156404d82a9034a) (w 0x1b541ea83d30aba 0x15cc2d486df11f2 0x17cc2fc87b3042e 0x1cd41f387b10746)))) (q (q (q (w 0xfe43d1837d081a 0x1ebc3d482a70c9e 0x84c35143a381b6 0x183630685a88c9f) (w 0x1a8e2b9844304c2 0xe8a440c5290be9 0x15c42ac43a394a2 0x156447d85a4935f)) (q (w 0x1a8e351875291f7 0x1b7c146899f0b51 0x1a3634688f90cb6 0x3da37cc6f90571) (w 0x3ea549ca511696 0x25543484a9b8092 0x25562b9848f10be 0x2a4e1d18a930f49))) (q (q (w 0xf82456c8ad0d85 0x8244d14a9d870e 0x156c1e381a514de 0x1eac43c848d0ab2) (w 0xbec1a182a90562 0x8b42b987a90862 0x14bc449867b11b2 0x9c0554aa58f62)) (q (w 0xac453240279286 0x1cd2532c7a90552 0x29941e983f1004e 0xed41c78559091a) (w 0x23dc1168aa506ee 0x1e841ba852f11b2 0x1ecc2b987a9054e 0x279a013c3630f62)))))) (q (q (q (q (q (w 0xed61c785f31392 0x17e42f98ad3004d 0x36c3d78a9310fe 0xe8c3d280ed0906) (w 0x1d4c5948a7c804f 0x14bc43086531646 0x2be24f3c0ff0f62 0x10d443a8953115a)) (q (w 0x2a962178b0094cb 0x1eb44a985151571 0x2a9421b83131573 0x29941c78b23127a) (w 0x9c23f89e70f42 0x1ecc2b98a9d0f46 0xa9c43f85f30bf2 0x1ebc3d880ed0f52))) (q (q (w 0x2a4c1d187a501b6 0x94444d89a6804f 0x85c45687b30d4e 0x226e1b1848690ff) (w 0x10d43d0852f10fd 0x21d44a9887e93cf 0x1cd443fc43513ce 0x9c1d7840d0772)) (q (w 0xa9c1d187a51526 0x9e3d880ed0f52 0x1e9423386930f41 0x1a4e08680fa8747) (w 0x1ecc52f89c901f5 0x22a41c583a30bf2 0x1e9452284670f42 0x2a7452143a38bde)))) (q (q (q (w 0x12043d783a315a6 0x1b0c5698b2c9153 0x14542e786fb0cb6 0x192406287ad127a) (w 0x290c3d985ef086a 0xed61da848293cf 0xed423f8aa501f9 0x15cc4f3838f1392)) (q (w 0x17e454e87b31486 0x1ebc1d188a90be6 0xed63608a428747 0x1ae43d989b909dd) (w 0x23bc2a986530ae6 0x85c12a8971051a 0x1ebc3d883b501fe 0xbec2f585ef01b6))) (q (q (w 0x1e744e487530d5a 0x34406780c50f5a 0x10d432487350166 0xee45228a430862) (w 0xf9c1fc83af081a 0xa9c06d80270746 0x9e3d880ed0f52 0x2342076c4430de9)) (q (w 0x95c47743a38a32 0x17ec53a43b5842e 0x1ea415380270816 0x1ab61ba84808c93) (w 0x1922360c37d0f45 0x28742ef464994a2 0x2952454c5910deb 0x2ec51c49b98626))))) (q (q (q (q (w 0x20438849e78886 0x24c649886488e23 0x141a50ecb510c91 0xac41964a3983d6) (w 0x15cc1be83bf0f56 0x1b844808b3c865b 0x171c29b87ab10be 0x17d421d845d0ae6)) (q (w 0x219a1dfc7af0f62 0x14542e686f710a6 0x100c39a83bf0f5a 0xf9c3d0832d0f46) (w 0x17d43d887af0ae6 0x19243d286e30876 0x262a196c93101b6 0x116c2fa84870662))) (q (q (w 0x36c3d4832d0f66 0xf92196c6490542 0x85c53743bf8042 0x8b442988fa8dc7) (w 0x1e84448852f11b2 0x177c51c85e490cf 0xe463d4839091f7 0x28e6299830114e5)) (q (w 0x188a008c0110575 0x10742ac42bb8aee 0x29561bb84208aef 0xddc28482fb0841) (w 0x29960f984970a6e 0x2a8251ec3b71479 0x23ea539c0b30176 0xddc2114a75947a)))) (q (q (q (w 0x2a7616184ca9527 0xd0a567c29b0c89 0x215a008c3450022 0x2b3c5324ad38a6e) (w 0x299620b8537092e 0xd22567c497168d 0xace15983d7001a 0x14dc56ac4970a11)) (q (w 0x6e42c7856895b7 0xc8c190834295bb 0xdc006860695bf 0x18b2570c3470686) (w 0x8242ae81a503de 0x156403a83828c5b 0x2ba636a8ae58ab6 0xd1c1a180370615))) (q (q (w 0xc9419084ee8617 0x18b631683d495df 0xf7235bc6090d6d 0xa740f94af18586) (w 0x26220f9c7a9159e 0x56410349898ae6 0x34407b4af79286 0x61c14d852695f3)) (q (w 0x125c56a851101d6 0xbac26640eb8a6e 0x158c1254afd89a6 0xca43224aff8bc6) (w 0xf8a580c49715aa 0xb141534b03859e 0x163c0de85689613 0x10dc03f839e8b1f))))))) (q (q (q (q (q (q (w 0x11341888b411617 0xdcc3894b138542 0x80258bc481162b 0x5644a18b1b80fa) (w 0x82426a84d1130e 0x224453685a50a6e 0x236442984350ae6 0x221a58ec7b10a5e)) (q (w 0x15642ae82b90356 0x2b241a182b1078e 0x1e9c1f383f10e6a 0x6ae29785730ede) (w 0x8244a1807d1345 0x22445368b1d058e 0x224c116867b0356 0x10c417d852f11b2))) (q (q (w 0x1ec42b987a3086a 0x1bc21e3c02709d6 0x96c4d1c5d11452 0x15cc21d84510ea6) (w 0x18b45364a298f62 0x23dc116867b0356 0xbec29788d91126 0xddc1cf807f086e)) (q (w 0x9c14e8a29078e 0x1ebc2b987a31626 0x6ae27587b10f66 0x219c1f38b510905) (w 0x1924591832d0be6 0xdf43d88573067a 0x6321e3c7a30f4a 0x8b44808a3b0be6)))) (q (q (q (w 0xa6c29788d91566 0x1ecc2b9833d078e 0x1e8c3d2837d1646 0x3b40c6c7530f62) (w 0x1e941be87b30ae6 0x17421e3c7b10f46 0x24042ae84230466 0x2364559822d124e)) (q (w 0xdf41e3843b0a5e 0x15cc3d181ab0f4a 0x6ae3d887b30f5e 0x1ec43d7857312f9) (w 0x1eb42998ab31202 0x6ae3ce87b30356 0x3fc12b8b290519 0xaa426543c78f62))) (q (q (w 0x16941e9849709aa 0x11241f483a51122 0x1e9c2e785d10a32 0x219e06d82d90f3e) (w 0xac426a84cb0f55 0x15341548a5d12fb 0x1724224836515be 0xb6414e879f0f4e)) (q (w 0x1126297841701b6 0x854514c5470b4d 0x146422286650c12 0x1e9c2e785d110ce) (w 0x36c16c876f0f3e 0x112422388d090cf 0x15fc2be83a30ba6 0x28ec2f9825710ce))))) (q (q (q (q (w 0x240433d860f078e 0x2afc32d88f710a6 0x17c446c8ab31126 0x1dbc3cf87a70a5e) (w 0x36c16c87a30f62 0xaa44be4449882e 0x2bbc56f854d091a 0xeb4468853306ca)) (q (w 0x17cc12b8a1b0b9e 0xf1c28a8a3b115e 0x1aec480867b0c1e 0x2acc4498abf0cb6) (w 0x11243d685330be2 0x1ec43b7879f0f4e 0xf1e06d82d90f46 0xe8a224c8690f55))) (q (q (w 0x174c2e8857f0afa 0x14bc559890110cf 0x10ec228875304b6 0x1dbc3cf87a7078e) (w 0xb643ce87b30f62 0x2d1a1e3c1ab01b6 0xbec52a486986ee 0x7ce07581f312fb)) (q (w 0xf4c21082fd0db9 0x12443548b4706ee 0x1eac22482b1091a 0x1e9c3d484eb03e6) (w 0x153c3d187b10f3e 0x1e940d580db053a 0x249c46c88f7078e 0x109217ec52f1566)))) (q (q (q (w 0x286c1808515129a 0x1e743d982fd0f5a 0x1aec49383c70f4a 0x3aa17ec52f1566) (w 0x13ac2488449062a 0x153c3d187b1067a 0x10f430586a90536 0xbf4220879f0f4e)) (q (w 0xb641e387a50f66 0x188a4a6c1ab01b6 0x25343d68515115e 0x24043ce87b10ede) (w 0x10f4305852f1566 0xbf4220879f0f4e 0xb641e387a50f66 0x21a20d5c1ab01b6))) (q (q (w 0xac41e942fd891a 0x1054089893c878f 0xe7a089c4870902 0xc9c218843701a6) (w 0x1eb428a85cf0226 0x1ebc2b9844d1626 0x192415087b10f66 0xcb41bc89308227)) (q (w 0xcf432482a10226 0x14bc55989010356 0x10ec2288b3c8227 0x18b41bb887e865b) (w 0xf9c2088a6f0e6a 0x236411688f70902 0x2acc480832d0ae6 0x236a316c7b30ae6)))))) (q (q (q (q (q (w 0x2c5431648698102 0x1ec2316c7af0f46 0x10ec48b487f94be 0x15740d2887f1476) (w 0x126431687a506fa 0x6ac3d18113053a 0x240449388d9045a 0x1ebc2b9852f1566)) (q (w 0x26d2089c7b10f66 0x14543a884d509ae 0x1ebc2b987ad0926 0x10ec221818c8933) (w 0x2c4c3d2837d125e 0x1e8c19e86490932 0x1ebc2b9852f0356 0x44c2f987b10f66))) (q (q (w 0x6363438a6e8227 0x1b8a24cc3e70822 0x2c54241462d87e2 0x1cd455184990d0f) (w 0x14bc3d887a30c5a 0x14bc5598901065a 0x1ec43d987af0ae6 0x10ec343432d8226)) (q (w 0xcb43d2837d125e 0x126431687351546 0x1ec43d785730226 0x14bc0d587a30f66) (w 0x1ec410b86ec8227 0x3fc29785f10cb6 0x28ec58b84110e6a 0xcb608980db0f66)))) (q (q (q (w 0x12663a9893d16b1 0x1ec424484110e6a 0x36c29785f10cb6 0x2c5419684510226) (w 0x2c9a316c11301b6 0x18b4371c7130932 0x17c432d87b108a2 0x4fa316c32d0a5e)) (q (w 0xc0430088f50c3e 0x15fc3d581f30f5a 0x85c2d58a6d09ae 0x1e9c1f384110e6a) (w 0x214c3d987b10ede 0x14bc559892711b2 0x1222376c0db0a9e 0x36c376887f962a))) (q (q (w 0x236e56987aa915f 0x44c196843b115d 0x118c591862d0f4a 0xa7414d832d0c5a) (w 0x132a196c11301b6 0xbec3d58ad3123e 0x1b0c2d5843709ae 0xba417a8735042e)) (q (w 0x18b606d83e70822 0x2342361cb1501b5 0x29b4220843d0afe 0x1cd43d282170dda) (w 0x120c1f384110c5a 0x1ec43b7879f0f4e 0x214c2f8865b0f66 0x36c16c852f11b2))))) (q (q (q (q (w 0x28e417e86908c5b 0x14bc55986bb0602 0x19140bc852685fb 0x112418a848d0a22) (w 0x1e9417e87ad03e6 0x10ec433893d08a2 0x1dbc3cf87a70f52 0x1e8c3d987b1067a)) (q (w 0x14bc5598901124e 0xb6414e829b0356 0xcb42f9811301b6 0xbf659186e28357) (w 0x17cc36181ab0c5a 0x196c3d88113065a 0x2b3a089c52f0be2 0x6ae3d480eb0852))) (q (q (w 0xcb61b285190a99 0x22f420188ad0e69 0x120a316c7a9090a 0x123420185090662) (w 0xddc45685590e6a 0x15cc1888b41086e 0x18b42f988d9045a 0x1b0e24685588c5b)) (q (w 0x18b401389eb0d0d 0x14bc2f8865b05fa 0x1ecc3d781130f52 0x100c0c6462d8f62) (w 0xbec008418d87ce 0x188c0658667086e 0x135c26d83630f3a 0x120c12b893d04be)))) (q (q (q (w 0x145417e85cf0ea2 0x196c480867b031a 0x14cc2f88ab31126 0x1dbc3d3862d0f5a) (w 0x1ebc2b981130786 0x268a008c7b10f66 0x4421d8451127a 0x1ec43d987af0ae6)) (q (w 0x32e17383e28023 0x196c17e8483143a 0x44c29785f1031a 0x18b63d887b30f5e) (w 0x1222333c2c307c5 0x19142f986878196 0x117401386670936 0x17343d6893d0a26))) (q (q (w 0x240417e89890ba2 0x17c4559818d0cb6 0x44316843b0a5e 0x1ec419e87af0ae6) (w 0x250a008c1130f66 0xf841f18397058a 0x44c00880db07fe 0x9e59184628023)) (q (w 0x23ea089c3770ab9 0x121c32483310542 0x2d92316c5f91476 0x1a1a371c37d0a5e) (w 0x1e9437187a307fe 0x18b421d88df089e 0x1ebc00885f90f52 0x29b430582ba8c5b)))))))) (q (q (q (q (q (q (q (w 0x2cac10b84db0aea 0x21843b7879f0f4e 0x1cd41f388d910a6 0xc5c21b42bb8806) (w 0x29ec1cf807f0aeb 0x18b6528862c8d0f 0x18b406d85f910fd 0x18bc0a246e38022)) (q (w 0xf5c35582130132 0xac424885ab0976 0x2b4c3d5844909ae 0x18b42a787b109d6) (w 0x236442989d911ee 0x2e438044498a5e 0x222c159842506ca 0x11243d683011472))) (q (q (w 0xba417a87a30e6a 0x1b8c1f383ff0822 0x2afc47b8927118e 0x1dbc3d388d91566) (w 0x117c3a9843b05b2 0x17e451d844f0f4a 0x14bc008862d01b6 0x11260e181fe8023)) (q (w 0xa32316c2690721 0x42317ca6d133e 0x182436d401194a2 0x144419a8a488dc7) (w 0x18cc0b946ed8a12 0xb141f141738c3a 0x222e1758a0090ff 0x56a456c93d0ba5)))) (q (q (q (w 0x22be26684cb0046 0x81c10281db0399 0xa9a48fc159122f 0x2a721fdc40507f6) (w 0xba4598440589be 0xef4500492f8996 0x267e5858430929b 0x10d24d1c2570519)) (q (w 0x86c2df40c98192 0x17924dac5f70b26 0x72a524c51d04d2 0x2956124824d00fa) (w 0x126a52fc96b0721 0xbc45004a9d8a6e 0x1ea450e8ac9853a 0x287600885fb0902))) (q (q (w 0x2b24585ca510911 0x113432485fb0f52 0x287600887a5143a 0x18c6300863102e1) (w 0x2c7600885fb16a5 0x2c7e3d28a1d089e 0x120458f8b150c91 0x287422780110bf6)) (q (w 0x8b42ac4a1d8f4a 0x17ec44e4b1591b2 0x102c4cf88490022 0x1e943d489f5089a) (w 0x28760088a1d0802 0x179258fc1c1040d 0x22ca136c51d04da 0x164c2ac8391091a))))) (q (q (q (q (w 0x1922459c5f70ae2 0x2b82590c29d0542 0x182c15583d900da 0x2ab2570c6a90d56) (w 0x1b400981f50606 0xac41ec84bb0686 0x15642ae8ae10572 0x1d4c245854d0b92)) (q (w 0x1e9c21d843d0886 0xcb41be876f0f3e 0x2bac008448b8a5e 0x2a8c1f587348b93) (w 0xd8c1b384890cca 0x3f2556c79f0f4e 0x2ab41a38ae1808e 0x4c30380b30a5e))) (q (q (w 0xf4c1ec84bb00d6 0xec2e487ab0562 0xcb424584230842 0x2b6454189d9045a) (w 0x224c46c86c70cf6 0x280426a852f10c2 0x13ac3b7879f0f52 0x1ecc59080110bf6)) (q (w 0x1ae50e87af06fa 0x28041f182eb1261 0x1ac3d18b210f52 0x1652035c0110bf6) (w 0x142a245c4e7026a 0x22cc2ac8183091a 0x146c2f285df0ae2 0x17ec3d4864911be)))) (q (q (q (w 0x123432245c98a6e 0x15c445985590a3a 0x172414d84df0b7a 0x14dc29788d9045a) (w 0x442fd8417067a 0x28743d7837d00d6 0x1cd404d879a8b93 0x1704111821b1167)) (q (w 0x138c1c842238b26 0x138e28d851d0c92 0x15740d281f50405 0x80e0a085710b62) (w 0x108445b82fb0a1d 0x177c531843b0722 0x17ec11184e30406 0x80e26a84bb06fa))) (q (q (w 0x138e10f82251165 0x143c05d82fb084d 0x29240c187530f3a 0x9b628e85e504da) (w 0x176c2118a730ea5 0xe44136843b08be 0x15c42ae81a509c6 0x17ec11185bd0b86)) (q (w 0x8b41ec820306fa 0x236456c8a8313b2 0x126c29a82b11126 0x28741be85c90f56) (w 0x80e03580110f5e 0x192446f8b51160d 0xf8c03587a905d6 0x88e00882030f46)))))) (q (q (q (q (q (w 0x28b42f280ff1301 0x1ea432488df0a36 0x32c585426d8412 0x170c430865304da) (w 0x4410187a30bf6 0x1ae03582230a5e 0x1c0a065c6b90d21 0x1732101c43b0886)) (q (w 0x15341018a390aa2 0x218447a86c70de2 0x287418085330f5e 0x1eb428a80110bf6) (w 0x1ea450084d500d6 0x1ecc59080110bf6 0xac41f187a28407 0x2c7432442238552))) (q (q (w 0x137c3d4820311be 0x8cc550426d8022 0x121407f828d04a2 0x157421d80b3034a) (w 0x15c41be8a39084e 0x194c2e182090b7a 0x23641168a8310c2 0x17ec13687af1126)) (q (w 0x1eb42998a1d0602 0x2c1a119c01100d6 0xf8c46f82a9158e 0x19ec11987a30cce) (w 0xc0429987a91126 0x80c50e806b0f5a 0x151427742038022 0x276435d8343096e)))) (q (q (q (w 0x224c46c8ab30cf6 0x80c3d5848f0446 0x1ac3d685330602 0x572035c7af143a) (w 0x1c437f415d86f6 0x5742ac855f0af2 0x5760e0894280e3 0x2b8a101c37d078d)) (q (w 0x157c2ae82b90af2 0xaac3cd8201034a 0x80c1ea83d30136 0x224c46c8ad9045a) (w 0x1e7c3d385bb0a5e 0x1ea44fa831d07ce 0x1e8c1be84130e6a 0x1ebc03580110802))) (q (q (w 0xaac0384223943a 0xf4c21084230132 0x2b64541822d07aa 0x1c61be889311b2) (w 0x1bfc21381090d31 0x1d4c04a80990556 0x10f422183d507a6 0x224c0388ad91506)) (q (w 0x14dc497848d0a5e 0xf9c19e876f0f4e 0x1e8c1be84130e6a 0x1ebc03580110802) (w 0x1c62758223143a 0x26629a8ab10405 0x24bc246852f1629 0x237c2ef85710b5e))))) (q (q (q (q (w 0x14dc03887b30a36 0x27d420785fb067a 0x2643d5837d0f52 0x1ac1f384010f46) (w 0x1c600887af143a 0x1d4c05c843f12e9 0xaac05980f70212 0xf541e98427012a)) (q (w 0x19ec56c8a830566 0x14cc1808a391126 0x1cd41be80710f5a 0x1004209831d0f46) (w 0x287403583e713ea 0x1e7c3d387a90f5e 0x15a2035c0110ede 0x5e41244071961a))) (q (q (w 0xe642b742238386 0x9b60c585e28467 0xaae19a832b0861 0x932159c1c30495) (w 0xac446d437b81a2 0xfc03043c78552 0xe4449e80290222 0x18b2014c2250e26)) (q (w 0x9c240406183c6 0x9c24441118912 0x159a013c5fb160e 0x12dc24682258f2a) (w 0x276401387a30562 0xa6c590841711b2 0x1eac17884d50a5e 0x1ac06d840f09be)))) (q (q (q (w 0x194c53e44e38022 0x3fc228875310c2 0x138c3d284890902 0x824178852f0f66) (w 0x36c20785fb0b82 0x442271c01100d6 0xa6c59085fb082e 0x1ac06d82f1081e)) (q (w 0x218438345458022 0x15143d2848108a2 0x103c2fd84e30ae2 0x36c178852f0f66) (w 0x1012271c01100d6 0x9a202c4970a6e 0x92c568402785ce 0xddc2b184230166))) (q (q (w 0x4406d840f07ba 0x9444498a830f4a 0x15c443086f10ba2 0xa6c590802700d6) (w 0x103c27185bd0a5e 0x442fd806b01b6 0x25430240278f66 0x1cd438086a907b2)) (q (w 0x12dc014800f0922 0x1dbc3cf87a70976 0xc0c2a3804705b2 0x1e8c1e38343068e) (w 0x1eb453287ab004e 0x174428985190a2a 0x2b6454189d90b9a 0x224c46c86f10cf6))))))) (q (q (q (q (q (q (w 0x153c19e87a510c2 0x162c2b8852f0f66 0x103c27185c30b7a 0x4403585fb01b6) (w 0x73c04e8894804f 0x3c30e81450c0e 0x18ac3d58491097a 0x19b433880eb0cba)) (q (w 0xd1c18582fb006e 0x293c3d183c70686 0x174428c85150f5a 0x1bc433d89d90b9a) (w 0x105c430889311b2 0x1dbc3cf87a7004e 0x15c429787b30a9e 0x138c2e182090b7a))) (q (q (w 0x1ac2fd80db081e 0x15242e6400f8022 0x14bc3d988610de2 0x103c27185bd0ae2) (w 0x4403585fb01b6 0x17ec58b400f801e 0x36c207800f0876 0xf8a007c01100d6)) (q (w 0x161c2de802785d6 0x1ac06d840f0bf6 0x1242014c00f0022 0xa3425b825d110e) (w 0x218446c865313b2 0x1e9c01487a30562 0x14bc26a854f0ede 0x137c3d585c10412)))) (q (q (q (w 0x117c3a9848901fe 0x161c2de82f10902 0x1ac06d840f0bf6 0xa6275800f0022) (w 0xce42b383771471 0x113c3d280290f5a 0x16f426f82f10902 0x17ec207800f0b0e)) (q (w 0x10ec008806b01b6 0x161c2de82f10902 0x17ec06d840f001e 0x1aca007c01100d6) (w 0x96c4f3401185f6 0xf4c00884208053 0x2a7a01bc8f9119a 0xa844cf406b861e))) (q (q (w 0x267a075c9b90dda 0x132a12ec875075e 0x19aa1e3c53d0592 0x17342788579007a) (w 0xd641748ac289c7 0x16c61d788748a8b 0x27f22e4c30d133d 0xebc51e85e310ea)) (q (w 0x5f22edc2a10772 0x15ec468461d830e 0x18b616583e28c57 0x197614e8591141d) (w 0xa9a026c04d1285 0x1454271466b9152 0x3c3cf87a711ea 0x2acc35d88610de2))))) (q (q (q (q (w 0xc7c59b44e38f5a 0x3ae18980ea863f 0x23ea336c2c907c5 0x16c234cc2a70a36) (w 0xafc1ac45b1876e 0x10dc03f8aa48d67 0x1c06189853910ea 0xda381c2f510f1)) (q (w 0xca44f0403786fa 0x1e562b882248e0f 0xf8243ac6e30b01 0x34c21c4887872e) (w 0xc3c1ac48a98732 0x236e18c88d69167 0x27fa497c1c7049d 0x218c2d549318652))) (q (q (w 0x18e631c81b090c7 0x233443081f31099 0x26060d2856883e7 0x10ce1f283550865) (w 0xd82171c2e3096d 0xe3c21a49e7859a 0x27fe0d689a8871f 0x32250ec16f09e9)) (q (w 0xebc1d040c98732 0x299603f8066947b 0x2722381c7030995 0xcc41534a73819e) (w 0x177c19889fc953f 0x22443d849fd8bc6 0x1492550c5710b0e 0xb041af4aa58542)))) (q (q (q (w 0x90415b879c955b 0x69429288e10166 0x178c2b482510316 0x2a8400787a10bbe) (w 0x2b1e1be83d49563 0xbec16486c1084d 0x1e8a360c35d06be 0xaa4164841f07a6)) (q (w 0x2a0c56c835f0d82 0xff61fe83e2883f 0x2242360c37d07a5 0x26243d64ad18ae6) (w 0x192401b830f0de2 0xd7416482e90f46 0x1ea459088e7114a 0x2b8e2fd87b107ce))) (q (q (w 0x254c448841f1125 0x19243d7830f0ae6 0x22941ae82e901b6 0x3c3d08b2111ce) (w 0xf9c2fd87b10f52 0x10403e80e6883f 0x1cd454280890402 0x1ea41048217130e)) (q (w 0x15cc4774041822a 0xdac1748648930f 0x2b8c448436b914a 0xba406d87af0ae6) (w 0x3c3d088a5083e 0x1441f385fb0f62 0x1ea459088e70906 0x107e00787a1022a)))))) (q (q (q (q (q (w 0x3240208a6f0f5d 0x1c041b58953009a 0x120c1f3841f0f4a 0x3c3d08b2111ce) (w 0x1ec408a87b30f52 0x192020c5f50bf6 0x2c8447388a505da 0x1363d4800f0f42)) (q (w 0x32615e839707b9 0x132176c6f110cd 0x10422e864900a2 0x3c3d081150bea) (w 0x108449483d88083 0x235c1878952809b 0x2c8447389eb031a 0x1ec43d4800f0f42))) (q (q (w 0x104389418d8bf6 0xdae56887b08083 0xf9c0c680370f45 0x3c3d08b2111ce) (w 0xde430884d0f52 0xca41be86c30dd9 0x120c33684630f46 0x1b54430884d006e)) (q (w 0x1bbc2e88a1b0de2 0x2c8447387a50886 0x1d4c3d4800f0f42 0x1ec42b98041127a) (w 0xde3d985f50bf6 0x1bb432482bf0935 0x1c04189844d06b2 0x24f42b980371572)))) (q (q (q (w 0x153c2fa85fb0f62 0x3c3d08b2111ce 0xde02087b30f52 0x26e42468a5d155d) (w 0x215c4a9418d8356 0x12643298861109a 0xbd420882e90e6a 0xdc3d780db0082)) (q (w 0x6ae2fa85fb0f62 0x174c28a81f30f59 0xbf432986551202 0x1e9423184430906) (w 0x3c3d08b2111ce 0xa6c3a987b30f52 0x1ec401b87af01b6 0x1042fa893d0bf6))) (q (q (w 0xaf441f41f38356 0x239c0c68700883f 0x1ec414d87a91642 0x7cc20f87a30bf6) (w 0x1ebc06d85f50356 0xde00787a1006e 0x10ec32d82fd0905 0xdc4a98a1b0be2)) (q (w 0x1e8459088e70356 0x1ec43d987a9001e 0x1042fa893d0bf6 0x15e404a8974806f) (w 0x15641ea8015055e 0x1e8c39a837d0d82 0x1e9c1f384010826 0x234200ac76f0f3e))))) (q (q (q (q (w 0x12dc0eb857905b6 0x135450d85cd0a9a 0x542408a230876 0x2404307830705fe) (w 0x23d456c89d9045a 0x224c46c8ab3157e 0x1e7c3d387af091e 0x1ea459088e70ede)) (q (w 0x14f43d585f30a52 0xdc29c87ad0a2a 0x563d9800f0f42 0x36c14d840f0221) (w 0x1ea459088e7002a 0x3c3d080370be6 0x15dc47a40158f4a 0x1e9424785731312))) (q (q (w 0x2acc48088d9045a 0x14f43d580150f62 0x3c3d085390f5a 0x10601b85290f66) (w 0xf9c1ff87951121 0x14e429e83391642 0x1ec400787a1006e 0x1043d780db002a)) (q (w 0x1ebc06d829b0222 0x1ea459088e70082 0x3c3d080370be6 0x1004226899e802b) (w 0x1ea41f3836b13ea 0x23d417d80151642 0x14f43d587af091e 0xdc3d985390f5a)))) (q (q (q (w 0x138a020c00f0f42 0x1ec416c8a23063e 0x10ec22689890c92 0x240430780410902) (w 0x123c5598abf11ea 0x1ea459088e70f5e 0x14f43d585f30a52 0xdc29c87ad0a2a)) (q (w 0x105c3d9800f0f42 0x135c5484041802a 0x103c20887b10e6a 0x14f43d5852907ce) (w 0x36c00787a1006e 0x24f450d40418082 0x104240843b08a2 0xdc2f98539002a))) (q (q (w 0x1e8459088e70f66 0x227200ac7a9001e 0x239c00a85f911be 0x3c3d087a91642) (w 0x237c34c4037881e 0x189400a40418bf2 0x43415d84148223 0x121c324831d0f62)) (q (w 0x239c00a85f911be 0x3c3d087a91642 0x7fa0c6c7af0a52 0x84c2af879b034a) (w 0x10443d1873506fa 0x504104818d07fe 0x123c26b84b90b56 0x1eac4ec822d10a6))))))))) (q (q (q (q (q (q (q (q (w 0x14e429e88d90f5a 0xdc3d881110a52 0x1e943d7800f0f42 0x2c844738b0b07ce) (w 0x17e400787a10f52 0x85c3d84037802a 0x36c2088735081e 0x1eac42684d710c6)) (q (w 0x2c84473897315a6 0xa6c3d4800f0f42 0x1ec417482f507ce 0x63601b80db081e) (w 0x14f419c8aa10449 0xf9c1ff818d0a72 0x54590800f0f42 0x2bea0c6c03701b6))) (q (q (w 0x275411241ab8bf2 0x36c00a8b210b0e 0x14e429e8339006e 0x75e00787a10222) (w 0xddc21082fb0d89 0x32615e80c907ba 0x1e8c112851f1541 0x1ec44498a830192)) (q (w 0x14e429e833903ae 0x120421d81110a52 0x2c84473818d0912 0x17e43d4800f0f42) (w 0xdc06d80150f4a 0x62c28386a6806f 0x27d447d85250272 0xd6a064c44f0bf2)))) (q (q (q (w 0x267c21883db14e6 0x1204064830d11c2 0xdc22787010bf2 0x1ea459088e7002a) (w 0x254a064c00f0f42 0xce4558418d8e02 0x3240c681110a7a 0x113c240870107ce)) (q (w 0x239c00a85f9006e 0x1ea400787a11642 0x562c985c0801f 0x27d201bc3bd054d) (w 0xee42ca40c986d2 0x6362b9860c8223 0x149a0ebc0bb0845 0x7ce2ea859b0272))) (q (q (w 0x5ec0d081570671 0xaee20183e2855f 0xb6e21b847701ed 0x1e6c17ec04f0e29) (w 0xf941aa8438860f 0x85c3e2431d872a 0x844fb83e2863f 0x107e0bd824e86d7)) (q (w 0x1f1a24cc4970a21 0x96c2e944e384c2 0x1c5418388a68a3f 0x15de26d83a2860f) (w 0x1c522bcc10f0e29 0x7542e845d58216 0xa9a306c25f051a 0x93a34cc45d08b2))))) (q (q (q (q (w 0x1dd2361c24d03ba 0x1d52362c7bf000e 0x138e22e845b09c6 0x1b12377c07d0ad5) (w 0xebc2b346c5800a 0x5ec12647958772 0x215e24b8794909b 0x24aa448c1dd0bc5)) (q (w 0x97244ec6c106fa 0xedc4ee425d8626 0x10dc03f8430914b 0x23860a684cc91af) (w 0x23d6061810901f1 0x3f2494c05906bd 0x23e44b442fd85fa 0x254e19383189257))) (q (q (w 0x836158820d0405 0x21961be88650405 0xc524b4c0cd0ee9 0x2776288850b0656) (w 0x1b1250dc0591519 0x71c12546c58f7e 0x21ae43584ba9447 0x14b410b84d70b56)) (q (w 0x2b5424b8a4c94bb 0x6f42c58568949b 0x2a4601083e294e7 0x1bcc3484aa181f6) (w 0x2abe0a6819a8de7 0x2ac6126807d0491 0x67255cc1650061 0x115421a4ad18282)))) (q (q (q (w 0x25364a685bc95ab 0x122e500848b141d 0x15624b3c9670a99 0xedc21a463f8c7e) (w 0x33c07e4ae3854e 0x17bc10789a8961b 0x2c5e0ee82769353 0xf8a58ec2551351)) (q (w 0x4cc0c04b23947a 0x57e0d08a8d02be 0x15bc2b381e10391 0x284c4a9835e964f) (w 0xd7c45d83e292a7 0x284e17482d49177 0xe54594c3e507c2 0x2cb61c9856e9657))) (q (q (w 0xe4c2b381e10add 0x2ccc0e4856e9667 0x54c0cc4b378726 0x2b8e5338ae29673) (w 0x81259dc1530341 0x15040d04b3d82aa 0x49409181a29687 0x134c0b1815a9697)) (q (w 0xebc1f1415b8996 0x25625a7c2cb13da 0x187428449598a7a 0xddc2af461d8a22) (w 0x5840e6820096a3 0x2d4e48b894b026a 0x15725aac48f0ab1 0x6b42ae464b8c96)))))) (q (q (q (q (q (w 0x2d664a7882496af 0x7da5adc9790ab9 0xf1c40c4b61835a 0x19a5b1c4a90956) (w 0x22ee16489db1176 0x25de14a84a112ed 0xc2013c2f5004d 0x131419c403180be)) (q (w 0x298c0f1822680bf 0x8450944c58b82 0x143a4edc3e507c2 0x284e1888437066a) (w 0x2d4e5a9801f122d 0x2d9e00f802109a5 0x2b8a5b4c5730b4d 0x2dae1f283e10586))) (q (q (w 0x173a272c02709c9 0x96411b4b6d92da 0x229a12cc27d034e 0x1544ac427d80a2) (w 0x281e503835e92b3 0x20525b7c52116bd 0x121a5b8c8110ae6 0x2c725b9c4850192)) (q (w 0x101c07d4b75835a 0x1c7a203c8e308ca 0x119420388e3821e 0x2d404280d8880f) (w 0x2dde247855a810b 0x7225bcc5871531 0xca40ee850f047e 0x146e28d85df0bc2)))) (q (q (q (w 0x1784214823f0a1d 0x17744d6423f8bbe 0x13e627c85f48bbb 0x17742f18241086d) (w 0x177427d85f48bbb 0x16fc2ce823f09f2 0xa9c1fd82f5044a 0x15a42b380810a36)) (q (w 0xfee3ca85f70b0e 0x8fc1128403044d 0x4dc2568b590392 0x167c3ca83fb027a) (w 0x161c2b485670102 0x9a42f0423f8bee 0x76c25587710a3a 0x170453185bd0b3a))) (q (q (w 0x159c040823f0bee 0x144211fc5870ad2 0x36a1fdc50b0656 0x4d40e4817b05ea) (w 0x159c04082f509ce 0x2b9c01244fb8ad2 0x284c11283db024e 0x20427381691692)) (q (w 0xa9c1fd853b0ad2 0x12ac2b3879505ea 0x146e42c800e82d3 0x34411245dd8a76) (w 0x72427d81690802 0x20417a84e7026a 0x5a63ca85690ace 0x3444528a5313e9))))) (q (q (q (q (w 0x103c20082250ffe 0x10da27dc79515f6 0x17d24d6c311089a 0x16fc2ce84fb0bba) (w 0x15a42b3808102d2 0x13e428541698312 0x1dc42ce81790a22 0x12ac53185c103b6)) (q (w 0x159c04081690b7a 0x37c23144f98ad2 0x283a27dc4810912 0x16f42558537004e) (w 0x12022dfc4f902d2 0x62c1bd45dd8852 0x16fc11285dd0a1e 0x14dc507829d05e2))) (q (q (w 0x12ac3b8817909f2 0x298c2de859d03b6 0x159c04081690b82 0x26ec2f841698ad2) (w 0x181431a44f984ae 0x14337459d82e2 0x143bc45bf9042 0x34412745dd8fa2)) (q (w 0x26ee02980fa8c6b 0x1409281230335 0x67c543819a9427 0x177600385dc94a7) (w 0x284a543cab114a5 0xec41d04a13800e 0x2db42d34ae78856 0x15a43c885989693)))) (q (q (q (w 0x2db606680fc96b3 0x265c4a5c0591295 0x7c4a54b7b81f6 0x93c0c1824a9297) (w 0x2dfe57e82d296fb 0x9225c0c49709a5 0x5840cd4b8383c6 0x2e1e0858a9a970b)) (q (w 0x29525c4c8710d2d 0x26f42834b8b84d2 0x178419a8524937b 0x9b42ef4b8d8bc6) (w 0x2e3e03e820684db 0x3dc5c8c10b0e2d 0x13c38b4b9384f2 0x81c0e08b92972b))) (q (q (w 0x93c0bc88689727 0x22845be8390972f 0x2e4c0fe821d0432 0x93c0c88b6c96fb) (w 0x2e6e28e850a9733 0x2e5413c8b9101e5 0x2e4c0fe8b7d1732 0x14c07e4b7d84f2)) (q (w 0x14c02780089723 0x2e665be80fd1727 0x2df453fca7f0e25 0x2a8c0794b7d9732) (w 0x3da5becb9916fa 0x175613d8b7d0baa 0x6625bec1db1705 0x2e1c38a4b8382c2))))))) (q (q (q (q (q (q (w 0x9ec13c87b512d2 0x26f42cb49698baa 0x26f659c89688b2f 0x2459cc0cd0e2d) (w 0x9e44de80fb0216 0x13c59c410b8baa 0x2413c85d50216 0x42e0858053009e)) (q (w 0x1c4a4deca3313b5 0x3344a18b39970e 0x42e2ea810b1142 0x2e6606687d1000d) (w 0x4941c880530d25 0x2ce25ccc2791732 0x8740858b9902ea 0x2ce62ea89690432))) (q (q (w 0x9e459c8b870e2d 0x22845ca86929673 0x5d44a14b9d84f2 0x2e6459c8b9d019a) (w 0x42c4b4821d0432 0xe4c06a410b8baa 0x876200822e8433 0x175609c820702c2)) (q (w 0x1f4c10d8a5d0fb1 0x1ce40aa85d5000e 0x42c13c88a10fa2 0x1f410381610282) (w 0xf9415483e107ce 0x16a2eac90f00fe 0x2ce64ed896982aa 0x15a2033c0671295)))) (q (q (q (w 0x2e5407e494b893a 0x175645082790baa 0x8bc0a981db040d 0x6025ccc10b1142) (w 0x14c0cc81a10a76 0x2e6409981611142 0x16cc2b34b998baa 0x42406a4b9d87c2)) (q (w 0x68424e8b9d0726 0x14c48b80fd01f6 0xc5cc88a102a6 0x14fc59445d58baa) (w 0x1824355813e9733 0x2e761808342827f 0x2ca25cfc0c101ed 0x175444f4ba1872e))) (q (q (w 0x24145c980fa8bab 0x8c5914ba38baa 0x9ec2bc4ba593be 0x6625d1cba30af3) (w 0x2e9e0a98207048a 0x2e4c07e8ba3121e 0x6441274ba38baa 0xf825d4c1c1040e)) (q (w 0x299c18b49d193a2 0x9ec38a4bab8872 0x3f40278ba9175b 0x2e8e2ea8ba3019a) (w 0x81a5d7c27b0f85 0x14c48a4bb182a6 0x277248ac90501f6 0xe2c15349dd8a76))))) (q (q (q (q (w 0x8c20083e29767 0x93c11780cd121e 0x17540b081fd16fa 0x2df65d188590216) (w 0x1c4c5dac049121d 0x9045dcc0fd176f 0x21642ea8b1f040e 0xec43564bbb9746)) (q (w 0x1ab614e82a1075e 0x1540108b231379 0x932591c90f137b 0x17545be8bbb01e2) (w 0x3dc0688b22977b 0x2df458f8a2b177a 0x2c8e2ea8ba310b2 0x2c7c0688b210741))) (q (q (w 0x1eba5dec8591456 0x1ec43d987a50d46 0x11f423886830bc6 0x2ef41f08a7707ce) (w 0x3ec07e88f501a2 0x175451582091646 0x2e8c42c820703b6 0x243a351cb7d1776)) (q (w 0x277c1034b238042 0x2c8c07e8245121e 0x41c59c4b7d87ca 0x274407e816100ce) (w 0x33448281c1163e 0x297a033cb7d0006 0x58442c81c1172e 0x1a8c03380cd163e)))) (q (q (q (w 0x42c2ea8ba310b2 0x297e085821c93a3 0x15725bec53709a1 0x26b44f54b978daa) (w 0x297c099813702fe 0x28ac10383a103b6 0x243c1f1801f075e 0x1a8c03380fd1646)) (q (w 0x42c2ea8ba310b2 0x11f42fa4a5f93a2 0x5fc2b485031647 0x42c117813903ce) (w 0xe440bc83388a07 0xe84281821b00e2 0x7c1f180fb075e 0x81c0ac81610046))) (q (q (w 0x297c0688245121e 0x2164351806713a2 0x19e5d185d50216 0x17bc2f682830691) (w 0xa0e4e287f480e3 0x1cb4281c5730e51 0x121451684628bab 0x27462c385e08d47)) (q (w 0x277252fc48f0f81 0x9ec36249dd82f6 0x223629d888c9747 0x19e25ddc17b0a21) (w 0x9ec3dd46798ae2 0x2efe13d87c6977b 0x2f0614d829d08c5 0xa9a48ac91510b1)))))) (q (q (q (q (q (w 0x21125e1c37106e6 0x17342a681d30646 0x6045c241d38b9e 0x237c2f243238266) (w 0x2f161808424908b 0x21ca31fc63f096d 0xbd427448738a2a 0x2b4a2ddc5bb02ce)) (q (w 0x29325e3c2f505d2 0x13a44574a4d8a6e 0x14dc09981771793 0xb4c001839c9797) (w 0x193e1f8864e85a7 0xa9a31bc6370c01 0x4e413a4bcd89be 0x21c455f427384e6))) (q (q (w 0xdf40264275891e 0x21c608580ac809b 0x2f3e3ec83f10e71 0x2f463e283f10e6d) (w 0x1a7a5e9c2f109d1 0x925eac73307e2 0x3da5ebc05302a6 0xbc401b4b8f971e)) (q (w 0xde2448a2d090a 0x28b614e82a106e9 0x15ba5ecc0cf0245 0x14942f44bdb8672) (w 0x17d22f4c2a108ae 0xbcc0164bdd8a76 0x2f860b181a097bf 0x2f8e07e80cd121d)))) (q (q (q (w 0x2f9614d83191095 0x109a5f3c27b0f6d 0x17b4180848f1712 0x3340914b898bde) (w 0x2f9a5f5c0fd17d3 0x14fc2fa4be78a82 0x2fbe22888bc97db 0x22925f8c9eb0911)) (q (w 0x28943dc8bf387fe 0x2fd63df833d08d2 0x2b9a203c3c3080d 0x14ec48c4ae780fe) (w 0x27462fb89d09233 0x22ca16dc0cf05b5 0x1c3b848b38a72 0x2b1e2328ac68ee3))) (q (q (w 0x197a557c53f155d 0x14bc196465f88ce 0x80e2338202865b 0x2d1a4bbc12112ed) (w 0xa9432e4b47928e 0x247e001891e8cbb 0x167204cc4670131 0x4045ba459d823a)) (q (w 0x2c760808b1c96eb 0x17a201bc4ab006d 0xa6c33145e98bf2 0xe8e25283a28cc7) (w 0xaba432c46710c9 0x14d410642af893a 0x15de2518576841b 0x13e2075c53901d5))))) (q (q (q (q (w 0x14ac43944f984f2 0x9d6298827490e7 0x19aa053c0a70439 0x15040af421d8bee) (w 0x19ae00f8b3882bf 0x2e62360c4650d81 0x14e44dc4b398a82 0x19762fb865c9373)) (q (w 0x28e245dc53d1175 0x14dc5804a3988ce 0x2276232889c9603 0x254a106c4690419) (w 0x11940264b9980b2 0x19de2fc8676809b 0x177218cc42d0631 0x166c2b445dd8fa2))) (q (q (w 0x54c48b4bf78f22 0x24ce29f893297f3 0x2cba5fdc9630fb5 0x284a597cad3092e) (w 0x123c25c4bfd97c2 0x26964d280fc97ff 0x732106c3010419 0xac44184c0180fa)) (q (w 0x7741004c038ff2 0x301e16a83e2980b 0x3002604c1c5040d 0x300607e820103c2) (w 0x2e6416bcbe505ad 0x133457e84e89733 0x302e21d889a97cb 0x20f20dbc1b7000d)))) (q (q (q (w 0x3da606c83109ae 0x5f42854c0f9636 0x51631481449823 0x48a26ec6b709b9) (w 0x1ade102862982a6 0x263a609c04f114d 0xfec2934c1584b6 0x135c41c4c178a16)) (q (w 0x135c41a4c19905a 0x1c34f4c1b9056 0x134a60ec825000a 0x2c6c48d4b7f96fe) (w 0xc0427a4b1b8d6e 0x30860338200983f 0x15625acc1c316b1 0x11744f54c2386fa))) (q (q (w 0x5760ae8200984b 0x20a2613c5390a15 0x30a641288210ae6 0x1a7c3cc85730b7d) (w 0x30ae6148005000e 0x30b60cc81fd0491 0x12a400280070251 0x30c60da8770985f)) (q (w 0x1202619c0070245 0x1ee261ac30d13ea 0xef42454bd197a2 0x30e626b85a6986f) (w 0x2a1a4f3c05713cd 0x159a61dc17b0a76 0x9844ae4c3d8726 0x31065a685c0987f)))))))) (q (q (q (q (q (q (q (w 0x143e2868a9d0a1d 0x80254ec1c30401 0x1782621c14f1862 0xba44f045978b2e) (w 0x2b1a4f0c3e107ca 0x2a942834c4587e2 0x8122cbcb8d0b2e 0xbbc2e14aa5803e)) (q (w 0xbec21c4c4785e2 0x8140a88c308873 0x2aec4c74c498402 0x108c33c85d09897) (w 0x218454186f10cf3 0x34c5294c4d9126 0x31461898ac2989f 0x7e2467c861119d))) (q (q (w 0x87c6174c53835a 0xecc1f04c558436 0xd22088c1110b2a 0x1cd22cac8930cf6) (w 0x150439a4c5793c6 0x3164494873498b3 0x1cf4234873b18b7 0x317e02c873498bb)) (q (w 0x2824244810f0e15 0x317e62b842d18be 0xa9c62f82e918b9 0x317622687430896) (w 0x27ac1ee842906b1 0x112c1538c5d057a 0x316662c844d0e86 0x1d0c194893113c1)))) (q (q (q (w 0x31645238c5713aa 0x291c1b7870a948f 0xa9c1628732948f 0xe543a1844d0896) (w 0x1cec234873d144e 0x11344f583e3148e 0x11a439e8743144e 0x27ac1f08a470e76)) (q (w 0x289c234844d0e7a 0x291e3a18a470e76 0x143a180070e65 0x17dc2f14c578e86) (w 0x29e62fb8a7918b3 0x2cc1bb864b0479 0x8f613c84370862 0x207400380050d41))) (q (q (w 0x31760ba8ab08c97 0x317e00380050249 0x81c10081e302c2 0x318e450800e98c3) (w 0x1f4c3e6820d0f95 0x22106c7d50fae 0x2d82632c007000a 0x14cc5ce4b6184f2)) (q (w 0x1c0028650973b 0x1c2df4c679032 0x299c4f084348b7f 0xbbc41f49e18726) (w 0x9e455f483f85ce 0xade13c82b698d3 0x1b9425c85711421 0x214c32089d90b4e))))) (q (q (q (q (w 0x28460bc8b9a8973 0x16b65ac85ad1531 0x2d5a5cdc3b90b31 0xdc2e14b5786fa) (w 0x31ae20985c1006f 0x176179805d0059 0x31b625784ab0b79 0xd1415883011055)) (q (w 0x70c2b54c6f868e 0x31ce04083e098e3 0x31d61588535068d 0x27e245fc10d117d) (w 0x304c38e49f98272 0x62c5434c778f46 0x21d2543c50b182e 0x15c44c041d583aa))) (q (q (w 0x15cc2bf813e90eb 0x26060ab8b34827f 0x2f920a3c013028d 0x2cf259ac4cd17c2) (w 0x1a740aa8be502ce 0x26fa63cc5f317c3 0x6c24dfc419074a 0x5dc62a41b18c6e)) (q (w 0x31ee02780f88c6f 0x13c2514ca290b9d 0xc4c46b4c7d9362 0x32065b38b7e98ff) (w 0x28aa641c3130d95 0x42c1004c8582aa 0x32260c88bea990f 0x139a645c0cd14a5)))) (q (q (q (w 0x170217ac5c105ea 0x31f46344c8d8826 0x1222647c52b0a2a 0x1e441ce4c9186de) (w 0x123c5a84c938ade 0x249c33c4b519756 0xda433146799202 0xa8422685c88cc7)) (q (w 0x32560a086e48b93 0x2182549c9271525 0xcc45424c9784f2 0x16161d385849933) (w 0x44a313c6270c01 0x55c0ce41138ae2 0x3be1dd80ee833b 0x2f0a4dbc279136d))) (q (q (w 0x326e2428487081a 0x178a64ec10f0e39 0x191c4db4c9f8b0e 0xdc6464ca18ca6) (w 0x122422e89f4806f 0x16142af4c8d890e 0x125c11f45858ab6 0x72604081c8847f)) (q (w 0x29d2651c58d0bc5 0x113c24384851932 0x329646f84849933 0x329e5be8493099d) (w 0xbd2654c48f0abd 0x2a5a17ac9b50b26 0xeac2c149b582ce 0x8ca2c1c5a70b56)))))) (q (q (q (q (q (w 0x5dc0cd4233838a 0x2a5e0a4820482ef 0x121237ec6fd1785 0xdc44fa4cab93ea) (w 0x326e08b8c9a995b 0x32be295852d1055 0x1d52658c2110519 0x22ac1274cb38422)) (q (w 0x32d64b588ab8496 0x93a65bc2610eb5 0x2c5e0bd824d162e 0x1cda65cc0570345) (w 0x89218fc983063e 0x5fc1244cbb8b0e 0x16fe41085be997b 0x32fe39582110e29))) (q (q (w 0x1f920ffc12303fd 0x330614987df1472 0x142a661c1a5056d 0xeec0474cc582f2) (w 0x81400d80af0152 0x49c0ff401b8402 0x2a612a870c811f 0x250a0ffc1ad056d)) (q (w 0x6e4a880c30036 0x6c0798aa51285 0x6e085885912a2 0x1fca1ddc2b10979) (w 0x32cc3b54cc78a2a 0x26464c887b69967 0x1b1636282111839 0x30760d6837d0abd)))) (q (q (q (w 0x1b42664c3290bc9 0x1b22368c2b1091e 0x1c64946c98a2a 0x30e43ec4ccb8ee2) (w 0x1dc46494ccd8fa6 0x52003c007185e 0x1c8c63240158436 0x1fe466385d298cb)) (q (w 0x1876189861c999f 0x8141f280231651 0x334e3ca8b4699a3 0xb245b1870307c5) (w 0x12ac2654cd58962 0x30ce0028c3299af 0x141c29083b314f5 0x2af2290c5e30bca))) (q (q (w 0x4942884cd98a2a 0x23c0ac82048a23 0x2ed65da80fa99b7 0x243a66ec565099d) (w 0x3dc07d805b14ca 0xc66194831899bf 0x216200cc01900b9 0x17dc64f405d97ce)) (q (w 0x241e2fb890697cf 0x8e224cc5370931 0x9e411d423984f2 0x8de13c82368477) (w 0x1a72384c2790e11 0x11a463a469d8a7e 0x2e762338b9c98eb 0x2cba64fc5411971))))) (q (q (q (q (w 0x14e46284b2f8a6e 0x19de22b867698a3 0x3012564c29f1591 0x128c26e4c0583c6) (w 0x18c608e863089bb 0x318209fc121027d 0xa4c4df4c618306 0x26fe2fd8c8c8527)) (q (w 0x31ba576c27915d9 0x9e4014446588ca 0x165623385948053 0x24a24ccc5391331) (w 0x14b455349298a82 0x314e13c8c52954f 0x19da5e2c4671789 0xbbc564458d8b1a))) (q (q (w 0x4fe253813e85df 0x326233bc5350da1 0x15045cc46d18bf2 0xec415085749593) (w 0x2f8a5cccbab073e 0x2e9607880d1174a 0x26964ed89a51651 0x3ec6078aa5121d)) (q (w 0x31be2278480981f 0x32362448a710829 0xc5264cca2f06ea 0x32e6287850b0a72) (w 0x1d5a3e5cbcf0f95 0x30325e7c7cd0886 0x1212670c86314de 0x267a077c45901de)))) (q (q (q (w 0x2032671c4871092 0x272c0174ce58562 0x62c60b402f8912 0x20041f887469397) (w 0x33a6227848699cf 0x18e2675c1c1024d 0x338460c40018002 0x74c2d3463990c6)) (q (w 0x12245ef80b083a7 0x2f7e29d850a8163 0x1ada3c5c52d0f15 0x306661080670382) (w 0x30ac2d384d718cd 0x2bbc1d6862a99c3 0x18ae12d851f0b9e 0x2bd2676c3930869))) (q (q (w 0x33be1c98af59682 0x3352678c0d501ed 0x8641df4cd58a7a 0x2e6c2b642198006) (w 0x221c0e283e50992 0x8644878397171e 0x81a2b6c0f701f6 0xb3c66ec5bb19ba)) (q (w 0x243c1df8b0302b2 0x33ce6078b9f01f6 0x15b2578caf1054d 0x30522b6cc0f19e6) (w 0x14cc3f84c158886 0x33d60a98bd899e7 0x76267bc52d0e49 0x19c6074087810e))))))) (q (q (q (q (q (w 0x33e60928c1683b3 0x2fdc22481931511 0x70c24e894b16b2 0x70c50a8a2a8327) (w 0x33ee5ee8c628893 0x18fa67ec2170f15 0x15cc24782a906ee 0x2d640474cff89ae)) (q (w 0x13c54a408f8252 0x285650a8b1e952b 0x93412581c10249 0x334061867e9a03) (w 0x3416067890e9a07 0x93a2c1c6e30b05 0x1caa371c17b0382 0x14e42ff4d07809e))) (q (q (w 0x14ec0cf45ff8626 0x342e066869e9a13 0xe8414e83af180d 0x47c090855e980f) (w 0x28560e08a149a1b 0x2ca2654c37d1951 0x194c3174c07980e 0x14d43e4462f90c2)) (q (w 0x2041004d0f8fa6 0x7860f088909a23 0x220c2b583bd0b31 0x33cc4154891838a) (w 0x14c429a87f299e7 0x1fc2b7453199e6 0x10045814cf380fa 0x17ec4ca8a309a27)))) (q (q (q (w 0x17ec4ca4d159a26 0x1f2459f873a9a2f 0x31dc0d284690eb6 0x3141048221040e) (w 0x34540688d1719b6 0x2cc00181591a26 0x344e48e8712967f 0x265c68ac10f0bf6)) (q (w 0x29e41378c589a2f 0x2a6a53cc587089e 0x34665208c59821e 0x2c3c4224d1b9a2e) (w 0x34762fd82a70916 0x81a68fc003122d 0x31b468e8d1f0482 0xf8c1c38023058a))) (q (q (w 0x346c20083e1149e 0x28c2690cb3f0bf6 0x3ea68bcd211a2e 0xc06a8d238212) (w 0xe841d98b049a4b 0x841628d251456 0xf841f18c6d0046 0x2cfc6908d170802)) (q (w 0x27d2582c5fb0006 0x30d421b4b3f861a 0x8407e4c358bf6 0x2c1468d840107c6) (w 0x345e356839e960b 0x2d0a68dcc590e25 0x346c690c05502a6 0x2d0a68ccd191a4f))))) (q (q (w 0xf2c31f4b4380ae 0x9ba1e2c5eb078a 0x1ba406e820513f2 0x166c5d582ab16be) (w 0xfe41ff89eb114a 0x29a44a389df0806 0x293c5998c3d13da 0x37668c8b050726)) (q (w 0xf841f183871611 0x10bc1ad43cb93d6 0x265c1f180fd08f6 0x346416589ed00aa) (w 0x14c48589168c7f 0x3ea374c00302a6 0x1ba40018b531646 0x1647)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,1026919682631073927),(3,73450656238788712510881960),(4,9799073926),(7,11677712446),(8,1071971074415616071),(10,9445872513348709834933),(12,114910240563337),(13,842268798568570943),(19,15638126793),(20,7708172398800109287982643586490397),(23,77378927057563638884868236),(24,7711639835105849180297),(27,9445854480806110822553),(32,76473708765686172980248776),(38,34760011924705551143452694),(46,131403853971519),(47,131407344853191),(48,9334903784443359903912),(51,14429921343),(53,8781708639361281138862),(56,227808473316528056540720521230),(66,703177750965524787600633831443),(67,1032477053826637493076628840473),(71,76171477315259724014436486),(76,34760417753075723381891134),(83,8006855303626736599201),(84,85771571142715),(88,5192831704248585441751024148807814),(100,1121521666105155791),(101,1860055372762202186),(109,16309092526),(110,73450877635749143024558175),(117,76171255918323485374070991),(118,37783211930970660580843549),(119,9445692335824752058508),(133,12416393279),(136,1135041812513874100),(137,1666466566462398514),(140,9798991907),(145,11208376454),(146,11476811910),(147,12013682822),(148,15234908294),(149,220458792681506),(150,11342594182),(151,11611029638),(152,12147900550),(159,563016481727365219),(162,215507903242246),(163,161635054706711),(173,71939609680754869359984774),(174,842274297670385798),(175,579425459257975625944084365446),(180,77380440032896890051510454),(184,163831125205002),(185,3911160132179350274058),(187,1071985915675910310),(190,102266259734699),(191,128654538801323),(192,128655344107691),(196,17181794535),(198,37783396492987540009615416),(201,76171477315288311585497263),(206,8781690606818346254471),(213,16980467919),(216,30225285555901250278801426),(217,34458075469069042502090770),(219,8412544060559849750675),(228,950361788171845811),(229,1089971177462849682),(230,1089973376486105234),(233,284384107951085025804308303061482355151925912824987682),(234,36272091640017462015500322),(235,104575551798932480008347677),(236,118209782218815),(240,1153060607593193651),(248,1562817797355700284),(249,9482743481300378353868),(255,34760676020988159155691546),(257,103367400792108542938767439),(262,40213893525859272070707472436092682254),(268,73450176479295720471519367),(270,76473745623141674552754376),(273,8966176069101918019757),(274,9003105606939157643476),(277,136351858475160),(278,3449203),(281,1094498968963309715),(283,1414163272303001642),(284,1414163272303001626),(285,1414163272302936090),(286,544759813427198308464242081834),(287,9335174031210683621558),(300,11585118260682304167978),(302,73148683047312037668110543),(310,1153060609204125869),(313,138551150198940),(314,34760565381074805980643366),(318,1695889),(319,16980582638),(321,9298248997517256466510),(327,12027664488512367419398),(329,247616723276773655335487995922),(332,120960977158227),(341,130306826453197),(343,8375664078813198925959),(345,1094478076094898330),(347,4058707067570382848026),(348,194620672491619),(349,14430027929),(361,65894353330339971014918343),(363,4827792911128761491009546572906630),(365,141301942665363),(368,133605092802707),(369,108202919603130170362896454),(374,8356662278288005366263019322441762),(375,9445868009750827507913),(378,633901773859719803832655847592),(382,100067303440438),(387,1490998),(388,12175256455500821782538),(389,55501962291568291390370549320192196678),(396,128657693171867),(398,8080642292014457708687),(399,136351656902713),(401,8781704123665549222057),(406,1657393389329047629),(412,15705358563),(437,1157543312070140039),(444,9150562459341049888929),(445,120409141239978),(447,12765845008632473411666),(449,12470404365078758055954),(450,12470512451469814947858),(455,990912328840200339),(456,98967724851368),(465,37782953631507185939152930),(474,309521584107429387213960642585),(477,108202919603130170765598758),(479,118211594018951),(480,299616552414600992929029488720),(482,287236849568908836341021352023),(483,1044962122311327951),(485,1026941125993791623),(487,1058466323251216591),(488,309521584070567438007828676663),(509,1071985919098724522),(510,1026938926232289433),(514,9187573052624927908041),(515,14630510679),(527,1058448728716075162),(537,66499000721098271890817167),(540,120410617364555),(548,8966153550553756844166),(554,1139536064883155144),(562,6774904233075336800979828582506510),(565,1765463286772056142),(581,5192920855579188991284660154302664),(584,194621209395299),(585,16242262243),(586,7711671379547378729095),(588,1094503917571096746),(589,16242229475),(590,16040878255),(604,8539496118570510738765132255911974),(609,140753126613191),(610,77380440032882043557167256),(622,4427691511731091570722),(625,995408229805039670),(626,136355080093911),(627,128108541313192),(628,136355079848104),(636,4612181466067404996650),(637,633901470484503732605427482779),(641,1089950283050459253),(643,1117027414004367540),(647,1090000867967975594),(648,8781708649256549761158),(653,12215238750),(655,14020088505352482938909),(656,348491185593044499965882571350201142247597),(657,138554371817644),(658,130307833036972),(659,138554371571884),(664,128658297176175),(674,71939572746743123132670154),(694,623996742166805835104738795680),(698,8634067138824441004186),(699,309521583849251543470790049826),(700,12215132223),(704,13724918087124272185396),(705,7626493056676983223133020365422626),(706,921139219441970303187357696050),(710,1139544312092729548),(711,1139544311555645621),(714,33248817702648774633439246),(715,633901773822880386368891420844),(716,1135043461982617785),(717,1135043461982617780),(718,2435231450148756340742),(721,1950092727538876448),(726,77682782163752040904728759),(728,1058466323519676623),(733,15638143161),(735,1089970077414260850),(740,1089991520709894349),(746,1135040156668993653),(749,77380587498749893323432143),(750,837768498281513018),(755,990912328639324365),(756,9335151508263267696812),(760,237501894344766),(766,14351864145614343323654),(767,71032878391039350438740102),(768,213311967100962),(769,963869287847886934),(770,14942159955973048975366),(771,15089733908562725388294),(772,224856839192610),(773,14942313105852063088706),(774,114859759342597480827494432),(775,3481969),(776,2842939),(777,3547451),(778,309517352055422027111600873532),(779,3547421),(780,3318049),(781,216060746170402),(782,71939757254719005586309294),(783,3187043),(784,3187015),(785,222108060123170),(786,2072814),(787,162184676409378),(788,100617059360914),(789,284382826427598206520256564690978575848531006396317725),(790,118761685901447),(791,42540427859477223155856831035442921504),(792,450391852064268298),(794,120409074057386),(795,75264303263144142135746731),(796,41875712504039052324094469025546354744),(797,3219795),(798,3383607),(799,986402130129641567),(800,3449143),(802,71939794188743398680805580),(803,3383611),(804,13691846830),(805,1053941280395296874),(806,3416379),(807,36574286111353832382849049),(808,126453636186214),(813,3547457),(814,1139547610359202005),(815,100949254004974105169363023),(816,14647165200672710262850),(817,8781686127410928017613),(818,15052993570294320398402),(819,127008090284233),(820,3318091),(821,64987511364639415912759439),(822,127008090284239),(823,133050705952882),(825,33248928441669358700707866),(827,284758551601733291994249576486),(828,8458366497383650343857979038072858),(829,3514703),(830,3187027),(831,85771705958428),(833,1117027414004408500),(835,599233709292125307270466224332),(837,8523377663334973759667),(838,6957500395825312273116320630243360),(840,1630371791766306890),(841,1253518),(844,125359158263965),(846,1044962122311065775),(847,136349240836216),(848,128652659441770),(849,77380550596252897046167708),(850,136355885326525),(851,139104597270716),(854,1153038616756863120),(856,13356032146),(857,8781690624962771632329),(858,71939757259216007539810446),(859,101167352111250),(860,3383659),(861,3416427),(863,2974043),(864,12618090910408166268998),(865,102816485294234),(866,9150404814659709632569),(868,37783212003037052188459088),(869,1071971074416656519),(870,1139547611231781084),(871,133605831188693),(872,76473708765682324085145753),(873,1117021357562339383),(874,3383667),(878,122408203798455938494070850),(881,8670811988390866796691),(882,1396182408629731366),(884,1089991518629257351),(886,9298230999068712870090),(887,1099011913835307155),(889,109416789780675346681192522),(890,9445872510601139028172),(892,262474119589653374185372729350),(894,77379665143526311039574161),(895,2028466290842674116885172300431366),(896,8670960626971994349742),(897,74962182506742967994884294),(898,272375221794155386476199108637),(899,1026942225639629000),(900,11585118278274758623261),(904,1035943925054292115),(921,83572682702872),(936,309521584107528491697550639166),(952,1026919683100868776),(954,100065357119542),(956,102264380375098),(958,113259496652878),(959,14315123807345938333762),(961,981897978263421023),(963,15369126022),(965,4464575988282283245624),(967,11806195462790361382941),(968,133605831123122),(970,133605831155925),(972,138548264091772),(997,9150548933144977547322),(1023,125908444364895),(1055,1094495120404390089),(1056,15436726383),(1057,1612349146718330947),(1058,9445872506202689700028),(1059,1612349146718330915),(1060,1026940026280878283),(1061,1071970524325290126),(1062,1058449279075868826),(1063,3383655),(1064,102816283074587),(1065,3449209),(1066,3088705),(1067,1094503917571219669),(1068,12215238719),(1069,972895731039461536),(1070,13892706439),(1071,1693419988130259032),(1072,227056533880894),(1073,36574064795464792835342392),(1074,284757342233196325944452268058),(1075,7707625170971151912696707281289250),(1076,1053958323832209555),(1077,13909340484717530103846),(1078,4464634540025912688710),(1079,3481959),(1080,972865490711117887),(1081,4612167960768430080062),(1082,133605830336563),(1083,12281389107),(1084,74962182506742967994745030),(1085,1094495670428688586),(1086,71939498959765728715653262),(1087,118761685852295),(1088,2097263),(1089,133603012305043),(1090,1071983711954198567),(1091,133605160050835),(1092,120960977617043),(1093,5192920855579188982270863561269447),(1094,1058448728514674830),(1095,1094478076094898346),(1096,76171477315278417524351123),(1097,235302871089214),(1098,33248928306542126614069270),(1099,136353334550648),(1100,1116978477548412987),(1101,140752253616209),(1102,34760011924706101771681818),(1103,12483739711),(1104,12483674175),(1105,133603213598854),(1106,1026942225773961416),(1107,1187982),(1108,1094495119531794579),(1109,9298001285247925452954),(1110,114857250806115026670026844),(1111,71939646596776408078729384),(1112,14430118089),(1113,1058460275534569670),(1114,1053945129088696474),(1115,1153060609203740843),(1116,2629947),(1117,1040456872678252686),(1118,9445759907415308107930),(1119,140751448645785),(1120,113811198836890),(1121,117657543163990),(1122,118207768854664),(1123,3481935),(1124,9445854496202495033497),(1125,1715905546915610656),(1126,3383643),(1127,37783212003029904557326396),(1128,30226244885683271100694562),(1129,1026942225773895887),(1130,1139536064547512480),(1131,120960977551507),(1132,230904824578110),(1133,70730683825120790760251596),(1134,1139536063943147673),(1135,139103523545288),(1136,8781695141208057569449),(1137,14631051354),(1138,1153060608197214364),(1139,125358554357967),(1140,125908712865887),(1141,954875284611547270),(1142,120408201453702),(1143,36574286084318489246892064),(1144,2629943),(1145,140754468774108),(1146,12550643854),(1147,3449175),(1148,3383639),(1149,77380587624863328548651220),(1150,2810191),(1151,127005875388591),(1152,3416445),(1153,140754468774076),(1154,12550668435),(1155,1139547611231617208),(1156,133606032556210),(1157,14698373262),(1158,120411020517523),(1159,12282118278),(1160,102814740168794),(1161,1071985916481233062),(1162,102816552321087),(1163,1089973376687325330),(1164,1062978718233223343),(1165,13892968602),(1166,17181565103),(1167,1089998115900416135),(1168,1139547611231699122),(1169,1094504467595583658),(1170,14698152083),(1171,3416411),(1172,114363102445743),(1173,1544801199621603384),(1174,9298276040561604878514),(1175,1094477525197996179),(1176,1026942225236975816),(1177,1040432130981970062),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,138548934582331),(1181,1035930179346415677),(1182,138550143320125),(1183,1135035759427665981),(1184,13208413752811003101222),(1185,11678138502),(1186,121508115734677),(1187,16309330130),(1188,118761685950611),(1189,1099011915781652655),(1190,633901471628318969762189910232),(1191,140754200338616),(1192,102816686727315),(1193,71939720325195463474405518),(1194,37783396492995787353686090),(1195,309521583775455566025487679544),(1196,127007553347719),(1197,846779546565034131),(1198,1711436585058926652),(1199,37782879880554190159151136),(1200,37783211921947516931080224),(1201,37783211921947516662448157),(1202,11678228543),(1203,1670895942142591056),(1204,69823066965553753869115526),(1205,102816753819802),(1206,3121529),(1207,37783396497499936804012088),(1208,28714165183877209697525786),(1209,71939720325196013834436806),(1210,2028448957264014187361744988487686),(1211,445884951620042758),(1212,3416435),(1213,13651153631026661179442),(1214,12766097270135124099163),(1215,140751246958737),(1216,8781690634858376061063),(1217,136349642858551),(1218,37782437010074333683646490),(1219,309521584070535899066608844832),(1220,14020088512500852416604),(1221,626472622208519147851827871956),(1222,130870463152294965243363354),(1223,14020088512500852293692),(1224,1117005969499996217),(1225,3121467),(1226,17181761743),(1227,13892845703),(1228,1058466322848465038),(1229,113261442883662),(1230,1693419987257720888),(1231,8929215044004330766538),(1232,284754923200821343185275166746),(1233,11806479191216354689056),(1234,69521278376646697341632668),(1235,4058707068669961633824),(1236,28714202072861757489225750),(1237,186373932220450),(1238,129207314784410),(1239,1666466560019808338),(1240,3481963),(1241,1071960626908471438),(1242,8781690634856899731625),(1243,11585073225236054728730),(1244,9298217483321558556876),(1245,11745362055),(1246,8929206034601488801927),(1247,1121521665500774557),(1248,13892960399),(1249,1695887),(1250,9298086821201158496334),(1251,9445759906865351352480),(1252,13892731023),(1253,76171108353383043224281258),(1254,9482698424410766057614),(1255,76169226528751006384357530),(1256,1139547611231781052),(1257,1026938926635016396),(1258,14430101705),(1259,986406529988305050),(1260,3449191),(1261,1035946125889749135),(1262,8670987648019868377263),(1263,118211594215559),(1264,1094500068475199642),(1265,114363102478511),(1266,936862535503896711),(1267,8781690624412680052871),(1268,1103507267595632840),(1269,125358889951436),(1270,118211594543239),(1271,140752254009501),(1272,981900729727025307),(1273,77379665161544558444183755),(1274,136904500256972),(1275,17248755866),(1276,136351858401432),(1277,125358755643590),(1278,9445872510601139028177),(1279,284744949599716521992184397846),(1280,633901471628318969762189869268),(1281,125359158419656),(1282,13872496542762007986201),(1283,1071970524056526990),(1284,141302076489870),(1285,7969961829225159319755),(1286,833265998635532440),(1287,77380440032889742756085960),(1288,9335124487216131694765),(1289,8781677098768579002536),(1290,8486344547653704114310),(1291,1035928531555958918),(1292,125908712800351),(1293,13892968618),(1294,109411845440759197577207819),(1295,1117012568180719711),(1296,8043730788918840311903),(1297,1094478076094660755),(1298,981897980679020598),(1299,981897978665754648),(1300,114861825377949682839814200),(1301,133603213631654),(1302,117112015798416),(1303,9445849976108381110424),(1304,119861130412127),(1305,127008023134343),(1306,963883579753939039),(1307,1094477526070542490),(1308,3948017612972844769342),(1309,140752253952160),(1310,1089990971155439762),(1311,1053959974374162527),(1312,117661569777759),(1313,117661570023519),(1314,119861130149983),(1315,121506236194840),(1316,9445872505652396908717),(1317,12550668445),(1318,9298253517067185127626),(1319,133605361385687),(1320,1425569),(1321,130853629149330),(1322,8929070911221921120426),(1323,1094498968963555482),(1324,12550611091),(1325,1058466322915647686),(1326,4464575984982540206105),(1327,8486321992267675230262),(1328,9445854496201354322089),(1329,1153058410180837545),(1330,1040449725315375251),(1331,120410617782426),(1332,1094498968359362743),(1333,133056142303399),(1334,36574286183415275114184760),(1335,309521584070634995852476137528),(1336,140751784247456),(1337,1121529913046163637),(1338,77380587624863328548651225),(1339,16711868626),(1340,76473745663669121114865820),(1341,8634067138824709456076),(1342,11806479191216153165853),(1343,11678138511),(1344,120409141239986),(1345,3514715),(1346,125358889861273),(1347,76171108344370893549854890),(1348,134702725243050),(1349,68916704768358342830153928),(1350,113811198918798),(1351,1157529020164047004),(1352,118761685377159),(1353,15385534868678362488858),(1354,11745304721),(1355,101167352111273),(1356,1099011914909311159),(1357,10738606215),(1358,133603213639863),(1359,1067478470241165512),(1360,118761685516423),(1361,11678261401),(1362,101167351849095),(1363,1612355193965133894),(1364,1396146674501828630),(1365,118211594469465),(1366,8781587041621183152263),(1367,127005338452137),(1368,103366643761299),(1369,228705801322558),(1370,1715937986267111512),(1371,100616656593031),(1372,900821640501395593),(1373,209464347836478),(1374,37783212003037601273184318),(1375,233103847833662),(1376,1094475326443274303),(1377,71939572733229025648525512),(1378,3547447),(1379,12618090910408166268950),(1380,579425459663930110099156222086),(1381,75264598424583762018476232),(1382,14430150866),(1383,623996742166823858302160109778),(1384,1071952929991278631),(1385,1094503917638443206),(1386,9335079442422691332250),(1387,1261601),(1388,3514711),(1389,1094504467595583690),(1390,1139544311555612853),(1391,100949364644907249755070534),(1392,1261583),(1393,8412701705241055789210),(1394,916177787583101432530488442964),(1395,133055739748507),(1396,1022640630961644136171813126228),(1397,16712032487),(1398,4058707067020022988826),(1399,13355938164155175641165),(1400,69823878770938177635631308),(1401,1657439569220305000),(1402,1058471271456235730),(1403,1040432131183329426),(1404,14698373280),(1405,17181794511),(1406,1071983720075436198),(1407,633901773638313853795610091674),(1408,73450951463264434129682638),(1409,127008090284167),(1410,136901479686239),(1411,136903963369680),(1412,8412683688093364576391),(1413,140751985574062),(1414,14698045582),(1415,140753394925773),(1416,2040046),(1417,1090000317138518221),(1418,35063092015411040652771390),(1419,76170997447705630625464474),(1420,71032878431571747421151432),(1421,113811803005103),(1422,28714165179373609868795926),(1423,102816619479187),(1424,1745070),(1425,599234918586879805021354385543),(1426,502641438866647457640632434748),(1427,8966135548799832473746),(1428,1035946125889749126),(1429,8486488680436113498246),(1430,1094498968963571890),(1431,73450914556265487358607560),(1432,71939646596776410226475208),(1434,74962182506741865060286606),(1435,73450582456316567458594962),(1436,1076478522535829638),(1437,1071957328373334151),(1438,127005942538415),(1439,9187505489833484738763),(1440,129207314825421),(1441,113811198886023),(1442,133602676686911),(1443,9298276039463033012434),(1444,37783396497499936803749944),(1445,1071952928380665990),(1446,1711502556964552764),(1447,118211795869831),(1448,7505070975485792990906023131537458),(1450,13651113095330943262802),(1451,111829918476942290041921591),(1452,76171477315281164759933111),(1453,1878064824006098994),(1454,1286298),(1455,139104060407996),(1456,11437499272096421175334),(1457,125908511481958),(1458,48361091491670331704885310),(1459,1071983720074961031),(1460,13872514559911175979064),(1461,8523422703179806687386),(1462,12550561934),(1463,1139531665762648237),(1464,9298249004114326233178),(1465,9445854487405596893344),(1466,34760122461037210118594582),(1467,13651113095330943262770),(1468,9335174031210079281335),(1469,1035941725024346272),(1470,1058473471284658342),(1471,71939609680763667063554182),(1472,8966189605742276296870),(1473,833262149740863630),(1474,1071958427885191337),(1475,10268844167),(1476,19109822912278910582534009236425588762),(1477,76473487157030168680571050),(1478,9445872510601138765996),(1479,100616455323795),(1480,11745312903),(1481,11745247375),(1482,102266326605882),(1483,1860050425496617010),(1484,73148646149317541103878290),(1485,1135043461982658745),(1486,12322906976431257542726),(1487,10738704531),(1488,8966153565948462915718),(1489,819754099772031039),(1490,599227965676834873488524402834),(1491,6899906538516851572871),(1492,6899906538516784504975),(1493,1053962723422486682),(1494,12214992959),(1495,128655075131455),(1496,100617260753031),(1497,8412683687543608770707),(1498,100616052555921),(1499,100616992080015),(1500,100616992145554),(1501,8781708649256550097071),(1502,119858981978175),(1503,138550679928895),(1504,1135028616763613340),(1505,125358554357905),(1506,12765628834750780792858),(1507,1094503917571219657),(1508,614090199095229372318837227688),(1509,614089292400864661346956189867),(1510,9187528014429429596364),(1511,8043618171438351753274),(1512,9150548930945954291766),(1513,136355079921832),(1514,9150269687976640061527),(1515,891813343278465159),(1516,120407731691654),(1517,1094503367748239538),(1518,17181794479),(1519,1062978719843737770),(1520,9150657044280012890287),(1521,102816619282566),(1522,9150657044280012767398),(1523,1139547611231649980),(1524,102815545647238),(1525,102815545540742),(1526,17181761711),(1527,9445759906861592846490),(1528,9445759904665791201440),(1529,1026942225773961431),(1530,8154438261760695328822),(1531,9298276039463032750258),(1532,8929061901823173083271),(1533,5111627768877078357285844914798621),(1534,71939683476728467378503822),(1535,108203104102101054196080678),(1536,9039994569494434865294),(1537,9298194954321929101383),(1538,12685074613),(1539,73148498570861901555843206),(1540,133602945056915),(1541,140748226535505),(1542,1135043460975263849),(1543,12349530272),(1544,71939794188743396533059756),(1545,1433745),(1546,114852565094406981922807837),(1547,9298230999068712468650),(1548,968376736504209471),(1549,1117021365884239977),(1550,111829881506892948957519927),(1551,109411845440759198718222378),(1552,118209782366271),(1553,13651113095330339184727),(1554,1026942225639727261),(1555,1062978719843999914),(1556,1135043461781430389),(1557,76171477310752275358351477),(1558,56826413437437686706421902),(1559,124806650757288),(1560,8412557571359201657000),(1561,1026919682631073959),(1562,75264044977220606186086554),(1563,42540407648905623353699518521886310600),(1564,1693419988130259000),(1565,129205234262191),(1566,1099011914909573335),(1567,1711436585058926621),(1568,940911810296795772580843454524),(1569,68915671629080378624761991),(1570,103367622207080622914215958),(1571,1153058407831904440),(1572,8523422685585540047020),(1573,309521584070634995852744572988),(1574,40378910950394528386575340148883947546),(1575,8781636570220223348891),(1576,71032878391039350506381512),(1577,11437499272096421175318),(1578,1121521114201645228),(1579,810742502202212376),(1580,1187975),(1581,936862535235338264),(1582,846779546028318867),(1583,1026919682631098536),(1584,1026924631171678379),(1585,12483674206),(1586,98967590600848),(1587,1035926881885814886),(1588,233103847833659),(1589,1153058406153846937),(1590,140754200338648),(1591,1153060607526371536),(1592,1099011913835569335),(1593,118761685672083),(1594,12322888959833724805134),(1595,1753174),(1596,9482743473603058524335),(1597,96218006110353),(1598,15680227917992938979370),(1599,1058466873409659027),(1600,71939609680763667063554191),(1601,8781708645408662216839),(1602,1094501715594895535),(1603,100617260572735),(1604,842269349062697094),(1605,1071959527396819099),(1606,77380403004281510008455320),(1607,4612167957469895024682),(1608,1153040265755492497),(1609,8966135553199758000274),(1610,1396207701826396210),(1611,227056533880891),(1612,633900261411065122790011240592),(1613,1153046863697617041),(1614,14362615894),(1615,932341341542989959),(1616,11843327642267988451354),(1617,9445872510050443632828),(1618,9445872501803837882528),(1619,1089998668676251814),(1620,111829881547431942942285874),(1621,9445854487405596868768),(1622,1121521666105155729),(1623,15705358447),(1624,11806461176817912307744),(1625,1116992773615460380),(1626,9298001287996704522394),(1627,927827293534535741),(1628,73148720008358027855495338),(1629,76473745663672971553325268),(1630,8633923006042299809964),(1631,136351656837177),(1632,8634058061797673951294),(1633,6604429826028103753754),(1634,8781713157805590405293),(1635,1053955570891857998),(1636,9445872506201146220732),(1637,601707776203323071159241900200),(1638,113648177664765879021682744),(1639,114857251076358489888112700),(1640,8486470663288825249975),(1641,9298276039463033053394),(1642,1117019716349255887),(1643,1071983720276967622),(1644,37783212003037051517370430),(1645,127005942538386),(1646,601708682565614854811202019494),(1647,69823399006950930005491846),(1648,62478827583202574231374084364131311672),(1649,5192896090430731024417472435093664),(1650,8486484108109022879815),(1651,8634040080387332194393),(1652,1153060607526305952),(1653,102816619585670),(1654,1094495670428688538),(1655,1094503917369909463),(1656,981886984086847634),(1657,133605830647955),(1658,986388935453499547),(1659,15436218479),(1660,76171108344370892542984326),(1661,140753260462174),(1662,4464575988282283245593),(1663,522470845250187321020473237607),(1664,846779546565034118),(1665,102814740168732),(1666,120408805433478),(1667,136351187067000),(1668,129204361707662),(1669,1116995522328051832),(1670,203417369329699),(1671,1035941176476033082),(1672,116010826260627),(1673,17181565072),(1674,16711803041),(1675,77380181643354275163816080),(1676,117660026200159),(1677,1425543),(1678,616567288062735275347752321212),(1679,1089973376687325319),(1680,113811735830663),(1681,1286286),(1682,981886983751188615),(1683,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34407e836b0be9 0x2c8c01183e29667 0x1ba42a18b33122e 0x37468c80030c7e) (w 0x9844c340dd8672 0x1ecc49e89868c7f 0x16ec1024b238f5e 0xb3c1c98493099e)) (q (w 0x3740ac8a331606 0x251c1e540dd9a32 0x1c4a267c3931682 0x3742678c590dd2) (w 0xe2458440dd9a32 0x133e4f583e107c6 0x3742ddcd2501f9 0x203423387f08dd3))) (q (q (w 0x14c51585ba9613 0x133c14d80db02a6 0x27b22ddcd1901ba 0x27b60018b4f0742) (w 0x124dec0031379 0x27e40da82451706 0x1ba468d86b71762 0x16ec4de80fd0d26)) (q (w 0x346406e8b050006 0x27b454c86e8960b 0x2c142578a1900aa 0x2c1668c80dd0672) (w 0x14e460880530dd1 0x4ec2568a191532 0x3742dd84a9095e 0x277438945bb960a)))) (q (q (q (w 0x27b44de8c590dd2 0x37458285bb0936 0x119c38f45bb9a32 0xa0c2338b708dd3) (w 0x56466e8cda937b 0x2c0c1fc83a1059e 0x16ec519800301ba 0x2fec3ab40dd9a32)) (q (w 0x1645a545bb8bde 0x250a582c5411467 0x8cc06e8b0501ba 0xce41198a350672) (w 0x71450b4b4f81ba 0x14e4224861d0252 0x3742ff805901ba 0x11dc5ee45ff969e))) (q (q (w 0x33c07b8a17086a 0x28d406e81c50732 0x17fe06e8b4f0bfe 0x15bc11980dd024d) (w 0x24e44b0461d8726 0x2bd419c45bb8b76 0x17fc1c989470c3a 0x18762038c768bff)) (q (w 0x2bd62fc88df0901 0xda4473838913a5 0x16661fc8598969f 0x2d4e0e283970add) (w 0x17fc30e80dd121e 0x220c2cc856a96e3 0x16660e28397110e 0x6ac57d85fb0252))))) (q (q (q (q (w 0x187406e8b710672 0x2a438b4b718bfe 0xe5c48740a9851a 0x2dc406e861d1652) (w 0x1bc40e945ff8bfe 0x1af435c88530d8e 0x17ac4aa869107e6 0x74e247851509ae)) (q (w 0x1af64ea8bb313a5 0x169415483771555 0x1b544298aa716aa 0x123c37886f7109e) (w 0x282c21845a589ae 0x1c42427c3870def 0x62c29049d3923a 0xe1c47d85250272))) (q (q (w 0x148622785f914f6 0xdbc505c72311cd 0x2dc62d289889557 0x30a441285a50b99) (w 0x169641485151042 0x16ea5b8c57316e1 0x169a2ddc5ef042e 0x2ece26b82170baa)) (q (w 0x2fee1ee83510be9 0x1b9c2a2860f15e5 0xf9c4aa885f05f6 0x151626b85150bd6) (w 0x123c4aa801110d9 0x46410881d1852 0x20a461485150781 0xf0626b85eb103a)))) (q (q (q (w 0x2d52373c2570e2d 0x21b62f5851512ce 0x4e40c586830d4d 0x1a9e22785f914ea) (w 0x29d4353825d0a49 0x9762e4844f0bf2 0x9744e3810f1a25 0x113c2fc88f30bfe)) (q (w 0xe3e067838e8d4f 0x341407e831d121d 0x1a9e353831d81ba 0x1974240834d133d) (w 0x172435389f50bea 0x113c47985ff063a 0x235c51a431d8bf2 0x1a9e0878a408cbb))) (q (q (w 0x2bce51a8967924a 0x1fda5aac0dd063a 0x243a608c80508d2 0x2d5466ecb29072a) (w 0x151218ec0dd063a 0x1a84328866f0ae6 0x29422a2c7990d3e 0x33c4928b559236)) (q (w 0x246c38884349a27 0x346606e890f019e 0x135c24783c51569 0x19bc2b985150b9a) (w 0x230c34f86a10ca2 0x3746898ab58f32 0x17fc24d831d01d6 0x10ca075cd190876)))))) (q (q (q (q (q (w 0x3dc388890d08e2 0x341448d80fd121e 0x28d2075c0dd01d6 0x259a219c0eb01ba) (w 0x3ac66e843301d6 0x24744a140eb81ba 0x344c07585fb01ba 0x2436486890e8867)) (q (w 0x259e21980dd15e5 0xf8c1c3888b05a9 0x259c2008b2918da 0xc7407585fb0866) (w 0x1874075c5ff01ba 0xd5c03e80fc863b 0x17d448e83e5142e 0x285a1abc0dd13a6))) (q (q (w 0x10ce48d89f718e6 0x81c23e814916f5 0x1fc03e83e1142e 0x261a219c0dd0866) (w 0x222e418882d1276 0x374487843306ad 0xecc245431d863a 0xaa443585a686af)) (q (w 0x287c1f189bd09ae 0x17ac2fc85fb08fa 0x17bc05444339462 0x65c21985f48153) (w 0x82407e80f70282 0x1c44688807f040e 0x2c245948c070102 0x17fc075831d1462)))) (q (q (q (w 0xf6c21840eb81ba 0x10ce13088ee863b 0x17fe3e484670f99 0x1c4640a84670ff1) (w 0x1d6c3e484430a3d 0x335c381451f8fd6 0x374689890e8e07 0x14fc521486b8c3a)) (q (w 0x28d24b3c5f501d6 0x28c406e89d3924a 0x21ae43586a7142f 0x21e424982e10251) (w 0x10041ff89eb1166 0x14f45b182c90cda 0x21ac07584b101ba 0x17d429f805a90f3))) (q (q (w 0x341407e80f7021e 0x16e06e80eb10f2 0x341402d89f71219 0x1e9202dc86b01ba) (w 0x2dee3d08af388ce 0x147a374c6e90e35 0x43c374451f998e 0x16c66ec48719af)) (q (w 0x16c66b4d1990f2 0x25a41034d1b90f2 0xfec579851e92d3 0xf940aa8a6b02fa) (w 0x3045c789051202 0x27e448786e100fe 0xf9c20189eb0b52 0x303c24180f70412))))) (q (q (q (q (w 0x286406e89bd1a36 0x21ac5838a1f01d6 0x16c2fc87110be6 0x1e0a28fcd1910f2) (w 0x34642fc851f0b32 0x16c43580dd160e 0x2044b4451f90f2 0x2b9c1d883a101fa)) (q (w 0x374087847107c2 0x21ac43c805b01d6 0xbc33545998a3e 0xcdc4878b8f02a2) (w 0x3ec20189eb15ce 0x3742cc848901ee 0x21ac43c805b1432 0x15b2017c51f01d6))) (q (q (w 0xffc46f890f120a 0xbc68d84890802 0x21e402d8a1901ba 0xbe28f80eb10d6) (w 0xf842b6ca2101ed 0x147c017846f08ee 0x21e443580dd00b6 0x1d6c233875e805f)) (q (w 0x147e53e870c80b7 0x29d21dac5ef0769 0x166620089eb0662 0x11ec486466b890a) (w 0xbc06e8d0501ee 0x5545c7878290d7 0xfe423d8bc319be 0x2864075802f01ba)))) (q (q (q (w 0x335c06e856c90f3 0x15b6435887907c2 0xda45b182c913f5 0xbc07584b10ada) (w 0x17d429b86868adb 0xc9c087847f145a 0x3ac06e865d142e 0x19762b68a31005e)) (q (w 0x28c432e847513a5 0x19762b6802f01ba 0x265423f8925121d 0x197401780dd10d7) (w 0x101c38e490d81d6 0x15b432e836f121a 0x3414676456d805e 0x285c23f89668cbb))) (q (q (w 0x15b401780dd0cba 0x24365da8cde8cbb 0x1ffc4b3cbc31481 0x24945f6890d12d3) (w 0x197423a84730896 0x21ac075802f01ba 0x37601780eb01ba 0x2d3a32eccd70909)) (q (w 0x2f0c374486b96c6 0x27ee1f0838913a7 0xbc50c8a3110f2 0x31da43cc0dd0ada) (w 0xbc258887910d6 0x3ac06e84070ada 0x3762f789fe805f 0x3ae2f788cb0b9d))))))) (q (q (q (q (q (q (w 0x2d0436f8377172d 0x15b61f389eb0b52 0xf8436a837712f5 0x120c07f828d0ca6) (w 0x17bc0d682570ada 0x29ea435c2110ae6 0x2c3c29045e78bce 0x2cc4db452191f6)) (q (w 0x8f40b6850e90f3 0xa9a11ec327161e 0x15cc0d6823d1162 0x232e18689ea847b) (w 0x1a821e0c3c11031 0x1a7c328866f19fe 0x235c21883590f32 0xc3c4f548fb8bd6))) (q (q (w 0x283c1d98bfa93ff 0x28862498cd4942f 0xd4437a83b307b9 0x2c1c37b85e686a3) (w 0xa9a37bc3930802 0x2bce20083ff104a 0x2074670896d1311 0x4ec4148821104a)) (q (w 0x1b224b6c13d026e 0x30a440c881d09ae 0x1b262f58829104a 0x79c0528165044d) (w 0x137c17c85c30b7a 0x17ec244802f057e 0xbe661b8a0e814b 0x1c52445c88b105d)))) (q (q (q (w 0x20c24c4c10f005e 0x18fe41687650c7e 0x19bc3cc89550ca1 0x2e5e17d869f0d42) (w 0x3fc4ce88550151 0x1f6242ac10f0212 0x20e43b58bfb9342 0x260c4458855186f)) (q (w 0x17bc05980d10e2a 0x43c08480ff005e 0xe540298b9699bf 0x337c53380fd086e) (w 0x100c1f38a510a7e 0x1d944d087d2972f 0x337e08480ff105a 0x214c66f899d186d))) (q (q (w 0x26244c180a90cae 0x2cc0688a510a7e 0x2e5c4c5832b086e 0x100c1f389eb0bea) (w 0x43c08480ff07f2 0x2e5e243810f0e46 0x17d41f2805f164d 0x251c57180d1019e)) (q (w 0x17e0178b970726 0x17bc38889bd0865 0x43c02f86e88867 0x2be43ed405f890e) (w 0x23ba5cbc93904c2 0x33b62f78cdf8baa 0x2e5c67681010e15 0x346616784ca99ff))))) (q (q (q (q (w 0xf9c67fccff0e19 0x31407b4d1b8806 0x1c8c4f54d1b9a36 0x133416781229a4b) (w 0x16ac31f84d50996 0xa3432b8853133a 0x2a6c3994d298bde 0x2e5c0808d289a57)) (q (w 0xcfc4aa4d2987ce 0x4c45f28c6712ae 0x4b409186a1025e 0x2a6c3cc877d0cde) (w 0x124c49283e71a36 0x1a7c54d872a867f 0x86407d4957924a 0x2b8c09480d1018a))) (q (q (w 0xcfc1c98947168e 0x8661fc892512ae 0x1e0a19fc1010865 0x2b8e02d8957973e) (w 0xf9c3748a9b067e 0x27da68dc403144e 0x15c43c183970dde 0x17bc130810111de)) (q (w 0x1c442018a2707ce 0x1ba454d85f91a36 0x1ba454d8ae308fa 0x11f44c18219143e) (w 0x17c2f985f9060e 0x18fa02fc403005e 0x26b467780d110aa 0x42407f85ef0546)))) (q (q (q (w 0x17d429b853b0c92 0xe4c5a0421987ce 0xfe4479804113d6 0x86610c84868ddf) (w 0x2cc0688bfb1071 0x1dac5a089ad0726 0x1bbc10c8af30f8a 0xfe424380ff0212)) (q (w 0xbc201805f063e 0xcec0c280428433 0x31467f41858a1a 0x34a433f450d935a) (w 0x143454d8d2b0252 0x2d044d68393018a 0x1436492840307ce 0x1bac059898d0fa1))) (q (q (w 0x4942d480f71666 0x305c61585bf02da 0x4dc257813b187a 0x14344f5813d0952) (w 0x17cc201831f07ce 0x249401783070bf2 0x4044d0450d88fa 0x31441c87d90ed6)) (q (w 0x26b41c980b301a2 0x1434579874b1682 0xbc18f8219060e 0x86602f83f90806) (w 0x10cc56783db15a5 0x84c50c83f907ce 0xbc5128403144e 0x86466e450d943e)))))) (q (q (q (q (q (w 0x13542868b088b7f 0x195c42985ab133a 0xf9c2f7810114fa 0x28942018a270426) (w 0x14363888a1f005e 0x16c3748a9b12ad 0x16fc2fc847d0a1a 0x1eda02fc05f0432)) (q (w 0x23ba10cc02f17ea 0x30a43b182610202 0x22942dfc5ef1052 0x1bae228844f07ce) (w 0x1bac1c989471149 0x2bcc2018a470426 0x203a375c3f9089a 0x331c28a86ef88ce))) (q (q (w 0x17bc66087dc92af 0x15dc4ae878c931b 0x23bc2bf857d131a 0x10ec32a89010ba6) (w 0x195c42985ab04c2 0x16c2f7810114fa 0x237c38889eb08ba 0x287c10983e71432)) (q (w 0x8642018a470dd6 0x16c46f850d00be 0x1bac50c89eb08ba 0x1fca02fc05f0432) (w 0x84418342198dde 0x9846764577805e 0x1cb4377c10f01fe 0x2b94419498d821e)))) (q (q (q (w 0x187c33e85150572 0x168426b877f01d6 0x140c2d344a38946 0x128e3f284a28a07) (w 0x168407585150a32 0x195c36a88530a06 0x17bc53e82610ca6 0xfd439684170786)) (q (w 0x43c07f898d07e6 0x9842b980ea8b43 0x1d343a4861f8a2a 0x43407f85a10e8e) (w 0x424087870d149e 0x168602f85770906 0xf8433ec42b01ed 0x30a44b080ff1067))) (q (q (w 0x20a43b18c3d04c2 0x114415384a9095e 0x168421d844d0896 0x168602f85770bde) (w 0x17e422788f315e9 0x1caa2d0c05f0b42 0x280c241898d821e 0x17c2d08ae3904a)) (q (w 0x3fc2ea80ea8b43 0xc440c24ae5821e 0x338468c8786830b 0x12a409b813b0956) (w 0x144c0c282a7027a 0x29f432b885315ca 0x17cc2bb85ef04c2 0xe54087810901fe))))) (q (q (q (q (w 0x120424183e1070e 0x1d5a0c2c05f0b42 0xa9c43589ad01a2 0xc1c0c287630ed2) (w 0xf841c38109005e 0x61602f85a10906 0x2cc06889a10fb5 0x20ec3b682a7135a)) (q (w 0xc1c2bb81851052 0xe1c08480ff005e 0x17c2d0848307c2 0x61602f83e10726) (w 0x2e1c2d0c9250f0d 0x3fc08087430e46 0x1d8c614826112c2 0x293c15385ef1052))) (q (q (w 0x10ec226844b08a2 0x61602f8577030a 0x2b8a435c5f918dd 0x61602f886b030a) (w 0x20441d181a9010d 0xfd422187df0f02 0x26f421985d107e6 0x29f432a890104c2)) (q (w 0xbc51282110bde 0x335c24140878e22 0x36a219c18500be 0x40451386e9152a) (w 0x257437d865b14fa 0x2dea37dc5ef04c2 0x289c571c6e9152a 0x1bec4de89610202)))) (q (q (q (w 0x289410885ef0432 0x98421d8a1f005e 0x1c44219869900b6 0x61450c805f15ea) (w 0x1bee66b84888433 0x33c2599c18500be 0xa9c06d83351232 0xf841cb83891262)) (q (w 0x1a6402f8b3308ee 0x8640c28a190866 0xf8457380f68433 0x8644de896101fe) (w 0x10ec34c805b04c2 0x84457a87110866 0x6145128a19143e 0x17e01785ef00be))) (q (q (w 0x616150838d14f5 0x290a10cc379090d 0x24941bcca351376 0x17c1c4ca310d4e) (w 0x10ce23487f880bf 0x1c3251ac3f10e75 0x4c45fb4a438202 0x43c3964a7b824e)) (q (w 0x43418f8a7c95cf 0x2cce01785ef01fe 0x2d0602f891d01b5 0x1d9428a84d712dd) (w 0x17544b082610ece 0x33543968bf58bde 0x42407f84930876 0xbc086831f021e)))))))) (q (q (q (q (q (q (q (w 0x1cb44aa872897f7 0x2c8c4f182fb0e4e 0x12041f38a210c7e 0x434087831f17f6) (w 0xbc2f780ff0212 0x18a31fcb4100be 0x290c5fa406380a2 0x10ec231833700c6)) (q (w 0xbc18f87b3148e 0x2884383869913c6 0x122453884870806 0x18fe5a0805f0c7e) (w 0x278c3d8498d931a 0x263424484870e0e 0x1c8a31fc05f0c7e 0x84c4b64707821e))) (q (q (w 0x121c201843b148e 0x1efc46d87070912 0xbc31f82a3104a 0x57a31fcb4100be) (w 0xb2c5a5891b019a 0xbc2a080591252 0x43c510871302bf 0x2d0402f88df090e)) (q (w 0x57c3d4463f8c7e 0x17c31f82a311b6 0x17cc51980da8c7f 0x17c23e862d110e) (w 0x110c5fa48db8c7e 0x2886130870c931b 0x1cb428a85d51692 0x28ce2fc872509ae)))) (q (q (q (w 0x1d9c41b898d101d 0x236c39585f91466 0x43c23e89830cda 0x17c07f8109021a) (w 0x236e31f802f060e 0x2636443812914f5 0x29c62fc8a338c5a 0x1c0c0948a6513ed)) (q (w 0x29962f982c912b2 0x29c4532815f01b5 0xd7231fc63f00be 0x3ea532c0f90632) (w 0x124c66a815f1382 0x57e46d805f0c7e 0x175439689630e19 0x3fc21d863f8bde))) (q (q (w 0xbc18f810f0212 0x1204244810d11b7 0x43c3958af51682 0x122408787230912) (w 0x29ee57d805e94e3 0x57a13ec27d0e45 0xc3c35e4a7b94f6 0x14e402c89e31696)) (q (w 0x2c8e0978cf895eb 0x2c8c57a806b0d79 0x18b4336898d0936 0x3da035c5390bf2) (w 0xf8403f86bd96aa 0x18b44c6849b1646 0x2bd62fc85390cda 0x27fc07d89e31381))))) (q (q (q (q (w 0x17c0af8af508fa 0x57e02f827d14f6 0x10dc1ed80f106b5 0x232c45284870862) (w 0x9f6538815f00be 0x1efc3758707090d 0x57c0178a7104fa 0x23ec18688ea84fb)) (q (w 0x19b44c68395070e 0x57c0358a0307c2 0x17cc02f862d0bf2 0x123c57446eb84fa) (w 0x208461486df0752 0xf1c67085a50022 0x26e43628c3d0c96 0x12ac4128b631052))) (q (q (w 0x4dc257813b0546 0x18ec017813d0952 0xf0c19e841708d6 0x232c18e83588753) (w 0x17e41d48a030dd6 0x17c0af827d0be6 0x86213ec61d02bf 0x29c40af87951406)) (q (w 0x14e429e833904fa 0x1caa10cc05f0bea 0x10d4068888b10aa 0x11c420a831f075e) (w 0x3fc084810d021e 0xc761f3802f0bde 0x172418e8a851919 0x17c2fa853d0432)))) (q (q (q (w 0x86613e8a7102be 0x121c08685db0829 0x57c02f8219089e 0x1e1a10cc27d14e2) (w 0x10540868925132e 0x29c413e8219054a 0xd7210cc15f00be 0x4a213ec43701e2)) (q (w 0x2c9a18ec33912b2 0xbc1c68a5701a2 0xf1e0968be48753 0x16964ac846b8246) (w 0x1a7c35089550cdd 0x176e3288bd50f32 0xd7c01181a10e25 0xea42d285db00aa))) (q (q (w 0xc34153838f063a 0x43c13e82fb0626 0x17cc50185f9021a 0x57c10c8c77080e) (w 0x4a42d2430d80be 0xe6444445a592b2 0xce41d482a68bb7 0x176c2d28c510cc6)) (q (w 0x31dc20385f31406 0x18ee02f815f0432 0xe3c2d289970a89 0x18ec2e482a70b62) (w 0x17e4501830d0906 0x31dc203805f0be6 0x246a186c15f0432 0x25645f288af17b2)))))) (q (q (q (q (q (w 0x101c02f85f3005e 0x12a40af821918ee 0x16c618684ab026e 0x10ec214894712d9) (w 0x1e1c02a80fc8853 0x10be4a385db085e 0x30a4008848f0789 0x135c214842f1042)) (q (w 0x20742d888191586 0x209441489b90d8a 0x12a409b813b0546 0x31dc203830d027a) (w 0x57c10c85f30bf2 0x2042008c02f00be 0x1bea02fc7f508ce 0x57e0088a3107fe))) (q (q (w 0x4451883ff0ccd 0xa7c14d84ce8433 0x255a186c3ff131a 0x26f424d896f0dda) (w 0x120c21d8315061a 0x86458484d719ae 0xa6c0af85f90e22 0x28c41ff8a1f0aee)) (q (w 0x17cc37d415f8022 0x4451883ff02be 0x12244948a5082bf 0x440af83ff057a) (w 0xf162038c9d0433 0x122417489291489 0x57c0088219078a 0xaf403589728433)))) (q (q (q (w 0xa6c10c8c7707fe 0x57c2038011053e 0x15041ff8b0a80d7 0x4403585f302be) (w 0x57c0358541148a 0x57e31f872a80d7 0x15d40788b4b11d9 0xe5414f829b0796)) (q (w 0x8661ff847707c2 0xf2c15ec1291645 0x17d41f083950432 0x1ac435829f0536) (w 0x120a10cc01107fe 0x441ff82191066 0x10cc403421980d6 0x1d74234875a878b))) (q (q (w 0x10a610c86a68797 0x1ac492821906f1 0x11a43fa42198852 0xc3446d43799006) (w 0x22fc1ff886b0902 0x4403582190be6 0x43c520810f0e56 0x174c2a385aa861b)) (q (w 0x195432b890110a6 0xf140808b9714fa 0x11445238c110796 0xf9c1ff843b089e) (w 0xc7c18684891476 0x17bc10c85f3117e 0x8660358011005e 0x862186c01113aa))))) (q (q (q (q (w 0x10a60878713123a 0x10be08781091441 0x23ba219c9290e25 0xfc421789a910ea) (w 0x31dc07f85ef0136 0x316a233c02f060e 0xc3423387330582 0xc74017810d063e)) (q (w 0x11dc2ed827d0626 0x864214801100d6 0x17e40878ae70e56 0x24a40ad44678852) (w 0x4401782bf12b2 0x10bc66f44cf8432 0x43c07f85ef07e2 0x15d613080ea885f))) (q (q (w 0x1d1c3a4861f0e5d 0x43408480ff085e 0x123c0658652885f 0x1dac41788351666) (w 0x133c573842f1072 0xbec18984670926 0x17e463b847704fa 0xc3410c806b0852)) (q (w 0xbc086831f0212 0x97612e886a8197 0x43c06585410e25 0x14421940cb8432) (w 0x4415f835f04fb 0x1aa214c2190a7a 0x21f2217c0cb124a 0xa7c14e82e904fa)))) (q (q (q (w 0x2d1a13ec2190022 0xa7419c84338cfa 0x10a403580cb0022 0xb6c365812888cf) (w 0x122423383131372 0x1ac008829b04fa 0x21f213ec0cb0432 0x120c2ed82e91392)) (q (w 0x864008829f053a 0x9f216dc06b0196 0x9f603582db089e 0x28ec19c844f0865) (w 0x4414e85f30a72 0x10a403580cb0432 0x296c249427d84fa 0x1ac00882bf099e))) (q (q (w 0x18fa16dc27d0432 0x26e453280511486 0x4414d82db0936 0x10ec13e80cb0432) (w 0x3e2028c06b08a2 0x2dd43ec80d1112e 0x1f1441c876b0136 0xbc18f8051100a)) (q (w 0x9f4065830d0432 0x146523806b08a2 0x296c02a89250a89 0x120c174887d05b6) (w 0x4414f829d00a2 0x32c186821900d6 0x10b41ad405184fa 0x28ec10c806b01f2))))))) (q (q (q (q (q (q (w 0x32c2f9848905d2 0x1442a089c10022 0x97403540518432 0x97613e830d0432) (w 0x26e453280551569 0x17cc2d2843b0936 0x2a1445f842f0906 0x32c13e825d00a2)) (q (w 0xa7c0358219061a 0x255a008c0110536 0x174c50785131602 0x19544b089010ae2) (w 0x2c1c146843b1782 0x28c4130820f0802 0x16c5138711144a 0x17ec01785ef1432))) (q (q (w 0x44086810901fe 0x1ae5838a4080a3 0x2904065c39314ed 0x11a43db4219821e) (w 0x1cf212ec02f0f72 0x14213ec73b08d2 0x42028c0110432 0x14602882db9a2a)) (q (w 0x17045318a0d0ad1 0x4dc113894e85d3 0x13dc292430d827a 0x89c2f081390bea) (w 0x241c53184c505d2 0x17ec086847108b6 0x43c0358587005e 0xd62035c0510022)))) (q (q (q (w 0xbac19c853909fa 0xba42f088df014a 0xc3423885bd098a 0x161c01785fb021a) (w 0x29603580510022 0x89457d89950671 0x29e40ee892085d3 0x30d446b80d1063a)) (q (w 0x102c1748afb167e 0x294583848117ce 0xc34028858700d6 0x42400885fb005e) (w 0x9c5014051821a 0x335c227830d129a 0xbc2fd810d08e2 0x984107895e80d7))) (q (q (w 0xf2c1e2825d147e 0x42407f85ef00d6 0x335c2278a470876 0x83c38a406b821a) (w 0x17d429d8712814b 0x1ac2fd82e9821e 0x1f22035c0510022 0x31dc234809b16ea)) (q (w 0x6542fa42eb84ba 0x2045868869049e 0xbac0688435073e 0xde420589f51626) (w 0x1ffc51883cb04fa 0x17ec0358b070902 0x14408681090022 0x30fc3ed405185b6))))) (q (q (q (q (w 0x1c72035c7570faa 0x23a44fa833700c6 0x121c20084071462 0x442fd80510912) (w 0xbc1868a0280c7 0x1224209840f090e 0x18c00885fb00a2 0x1462f789628023)) (q (w 0xa9c031c3b107c1 0xcbc2368a191462 0xdcc37442db8022 0xb6e00882db063b) (w 0x231405681650031 0x4423684750d26 0x2b654d87828033 0x1e0a0b2c1010ae9))) (q (q (w 0x1ba45e18a9b1292 0xcde50c8a310022 0xcdc1acc3f913a5 0x335c50c8a310022) (w 0x335c1ac8484866f 0xb6c50c8a310022 0x102e0868484873f 0x13145f3440f8806)) (q (w 0x100432e44298b0e 0x1c8c5a7442d8bf6 0x10be19b801106de 0xc7c0afca4302bd) (w 0xcdc1b7802f0867 0x1b2434c80a10022 0xd8c217849319aa 0xcdc008843b06da)))) (q (q (q (w 0x38411480b0885f 0x118c07a813d026e 0xaec1d8835311ce 0xbc2178a4707c2) (w 0x11cc23a836f06d2 0xcdc008846d0c5a 0x2c439188d48163 0x441b7847508da)) (q (w 0x27ac51940b1866e 0x1c8c19b801106d2 0x386008833706de 0x1c945b8841b03a5) (w 0x1c8439687290baa 0x1c3c38c87270e3e 0x124c66a836f0e56 0x3d6008833701c2))) (q (q (w 0xfe44f583c115e5 0x33541b4836307ce 0x1c2a0e9c0110926 0x4419b836f021a) (w 0x2dc420c886c8783 0x1d1c3a484d70ae6 0x1d2c3a687450e7e 0x442498cd506c6)) (q (w 0x106619b80e101ea 0x10641fe83530d25 0x106619b801106d2 0x1d0c114802d015d) (w 0xf0420c813d026e 0x3840e9862d01ea 0x441b6836f005e 0x23cc473402d866e)))))) (q (q (q (q (q (w 0x17e400883690b1a 0xda41a8862481c3 0x2c401685f9066e 0xdbc505801108f6) (w 0x121207ac3370022 0xdbc1b480f51a4a 0xb42fc83370022 0xcda016c61d0162)) (q (w 0x285c01684010cda 0x17ec63688e706da 0x4419b802d0802 0x280c2f3402d8c3a) (w 0xb4008883f0726 0x145422284a28163 0x2b944c784db0a32 0xb420b85030dde))) (q (q (w 0x424386826101fe 0x1b54394872b021e 0x214c32a89010ca6 0xc7c3868b330cae) (w 0x43c0868109005e 0x1b9c2e740f58786 0x15cc2d486e11202 0x10cc52341d38a2a)) (q (w 0x280c5e182e707fa 0x10ec197844b08a2 0x2c40168011005e 0x3dc062870c8453) (w 0x14542b9870b02ca 0x2f641e382d486a3 0x1a4c45880f70042 0x12142f983510576)))) (q (q (q (w 0x1c9c00881d307ce 0xc5a0e9c577005a 0x4418bc437064e 0x74c3954351805a) (w 0x2f0c394835101a2 0x8a42f38387072a 0x3d4249802d0022 0x2f0c39640b18162)) (q (w 0xb4008844b01eb 0x179c1c380f483a7 0x2c40e9802d0022 0x43c54d85a08163) (w 0x2c414f82a306ea 0x1482058c02d0022 0x179c1c983870b32 0x2c42fc844f11e6))) (q (q (w 0x42058c02d0022 0x27ac42740f591a6 0x441b68369054e 0x2c401680f581ea) (w 0x44058836f0e46 0x280c41f82ee8163 0x17ec6368011089e 0x95c06e41d38802)) (q (w 0x8a63858717041e 0x122c50084c307c5 0xbbc53b838718da 0x74c37b80110bf6) (w 0xf060588401005a 0x89c58184e70b85 0x7ac1378133025e 0xcc406888450bbe))))) (q (q (q (q (w 0x22c44f9821d086e 0xf042f38a2d072a 0x103c2428109021e 0x100463680f503a6) (w 0x4401780b10bf6 0x444b480b1805a 0x7ae01680f58896 0xf061b7872311a5)) (q (w 0x7ae008802d03d6 0x259a1e3c3d10f91 0x8441e88379030a 0x1ffc12e802d0022) (w 0x31dc23487c90162 0x7ac016835101a2 0x1a9a1e8c0b11822 0xebc4b343fd8162))) (q (q (w 0x17e42f383fd090a 0x443ff83d1078a 0xf460f580b1005a 0x1c4c26b8bed0e49) (w 0xd8c2f585150a9a 0x196430787270022 0x3fc084847f0152 0x84400883d106de)) (q (w 0xe3c4cb800887fb 0xa9a20cc01106de 0xdbc1b484190e46 0xf441fe801106da) (w 0xbc38a81eb005a 0x1cac00883d106de 0xff600883d106de 0xf44008836f0e59)))) (q (q (q (w 0x281c07c43fd87fa 0x10dc1a7834d0696 0xb41fe80d1069b 0xd3e00883d103d6) (w 0x1d2439c83cd18a5 0xbc50285a90e6e 0xf3461b87c4879b 0x194c32b863d10a6)) (q (w 0x34418f80a918ee 0x3fc084810d0166 0xee41d9848515aa 0x1bd447380e10ae2) (w 0xdb41a785f911e6 0x7ac1e8836906de 0x2c40168011005e 0x12146568a408153))) (q (q (w 0x1c2c04d822881c3 0x1c5407f80b118ee 0x2dd20f5c02f0e52 0x1f6c41d876d0136) (w 0x4240f587c70e9a 0x7ae01780b118ee 0x29045e1844b0309 0x2c43ff802d0022)) (q (w 0x3142288350830b 0x6141bc82eb0eb6 0x31dc234802d04fa 0x12fc2fa40b18162) (w 0x16241d485bd141e 0x11d423d88e7071e 0x441b685fb005a 0x234c5b941858152))))))))) (q (q (q (q (q (q (q (q (w 0x44017830d030a 0x61605485fb005a 0x614008836f03d5 0x89c2e241858162) (w 0x4f409b84af0956 0xbc236844b11ce 0x4405485fb005a 0x1c8c5b941eb8162)) (q (w 0x2c41b7818503d6 0x61605485fb0022 0xc5a0f5caf90059 0x34400881eb08ea) (w 0x31b446941eb805a 0x2a42fd801108da 0xd340084227805a 0x61406881eb044e))) (q (q (w 0xdb410e4185805a 0x17ec479801106d2 0x89e016844f0152 0x61411381eb0161) (w 0x104c07a84848163 0x2c408680a90bf6 0x1c8c4e340f5805a 0x43420980f506de)) (q (w 0xb405485fb0162 0x18c231402d8022 0x28c4008832f08da 0x18c18e869880c7) (w 0x2902031ca190022 0x445018bc3107e 0x30f43ff40a98896 0x2a605484a9095e)))) (q (q (q (w 0x2c61e582eb06f1 0x10ec0088bc302bd 0x1144017831f148e 0x4042dd40f58896) (w 0x20944148c290ec6 0x114421d80a901ea 0xf1a031ca4700c6 0x30441bc84690426)) (q (w 0x2a612e83c518ee 0x16f4104857100a1 0x14600882f1188e 0xb6c22581d312d1) (w 0x1212031c01100c6 0x28c40168cd70a1a 0x11e44fd40f580b6 0x28c450c801101ea))) (q (q (w 0x28641ac801081eb 0x2a6c4c6415f9462 0x4240af81858dd2 0x25ea07aca3101ea) (w 0x129422386d50526 0x16ec329809307ea 0x29f45ba833f02ca 0x101c2f7805b0202)) (q (w 0x6b44de82130e22 0x17fc0178a2500be 0x31cc045808280bf 0x2a6c15e838b0182) (w 0x12142f986e91786 0x4402f810902be 0x287c50c8a31005a 0x10b40318a2701ea))))) (q (q (q (q (w 0x293a02fc0631462 0xe4c188894713d6 0x1fc2045c02d10f6 0x214c2b48497133a) (w 0xed432b81a50ae2 0x17bc0808a7d163a 0x84c04d8469005a 0x3d660883f104ba)) (q (w 0xf2a0e9c0c516b9 0x1f241e281d301ea 0x17c0458c7708d2 0x18c045827d00c6) (w 0x62401640f580be 0x2ecc11e882c83d7 0xa3432b8853021e 0xe1c07f85ef04ae))) (q (q (w 0x4423d83e103d6 0x17c4c4872b005a 0x43c07a80a900c6 0x43c38b802f063e) (w 0x261a113c10f0e5a 0x1f643ab87d7172e 0x20ea114c5ef130a 0x1f1c3b687db1342)) (q (w 0x143c521816d0452 0x27ac4248bc30662 0x2cc06283e707f2 0x4411388bd090a) (w 0x2a4031805f005a 0x89e017831f01ea 0x11fc4928aa10579 0xb400885f308f2)))) (q (q (q (w 0x199405b86068453 0xc94049809712e2 0x3743b183f307ea 0x4241da896101d6) (w 0x1e1424f85ef01fe 0x1efc0d682570fc2 0x1ec0464093805e 0x16fc06280e9086a)) (q (w 0x9c4049848507ce 0x20a461487d11042 0x4f409d82a5104a 0x8a4017831f044e) (w 0x18c02f80f50152 0x2cc14c897a80f7 0x1cbc32989710daa 0x121407f8109051a))) (q (q (w 0x17bc18f82570ada 0x1d2c2b98743005a 0x8a40178737035a 0x9f43a687390e92) (w 0x18c02f80f500f6 0x4410c80e080f7 0xbc18680cb0bf6 0x1ec2fd805f00c6)) (q (w 0x9cc1c38d1c811b 0xbbc08483e103d6 0x17ec0088401090a 0x121408480b08127) (w 0xb40498b1313ea 0x2bcc2de40978bf6 0xa8c15284ab0ffe 0x2a62fd859f095e)))))) (q (q (q (q (q (w 0x2a4049809704f9 0x18c02f807b011a 0x17d429d8b7a80bf 0x11e423f818480c7) (w 0x1ee0088a31073e 0x236008847515f1 0x10d43ff838d12cd 0x1ec068808d0116)) (q (w 0x59203dc05f0022 0x3fc084805b010e 0x28941098711090a 0xf8202dc9bd005e) (w 0x28b2043ca310742 0x11fc4828087015a 0x287c16d815f00b6 0x1ec02f8011144e))) (q (q (w 0x21e092824e80b7 0x26b415388b10021 0x22e1c3802d01a2 0x4f409d81cb139d) (w 0x34401781090116 0x34421a80f7072a 0x22c3538af88117 0x17c03d805b011a)) (q (w 0x16c2fd806280b7 0x290c0284063805a 0x11445018bc30796 0x17ec008843b0896) (w 0x158c0b440518152 0x10dc2828501049e 0x9f41e28051086a 0x3444d689f5149e)))) (q (q (q (w 0x2a401785f500c6 0xb402f805b0bf6 0x283c1ab8a76805f 0x44518840105de) (w 0xb42fd81890152 0x29041778a8a80a3 0x10dc21a88bd021e 0x144068808d135a)) (q (w 0x16c2fd80a9005e 0xbe016801100be 0xaf2028cafb0059 0x14423c88870c5a) (w 0xbc01680110a72 0x2c641c683ce80b7 0xc4c4dc8a4d0952 0xb402d8c77080e))) (q (q (w 0x44017836d06d2 0x146028802e80b7 0x216a02fc35307c5 0x144008847908fe) (w 0x146017840718ee 0xaf402a82cd1331 0x12a424d8a0311ae 0x16c02883131372)) (q (w 0xdb41b4802d0a72 0xaf2017c011005e 0x2b8c0174051932e 0x434114848480b7) (w 0x4c2031c02f0806 0x641ef89450042 0x249434980f70856 0xbc0318403021a))))) (q (q (q (q (w 0x2e1c4dd87128033 0x1df4017810d00c7 0x249400c8c7708d2 0x6602d802f021a) (w 0x44201805f0d25 0x16e63b8019005e 0x12a446988d700a1 0x16c20383131372)) (q (w 0x43400c853906d2 0x660168011005e 0x42017c2950df1 0x14600c85f90cd6) (w 0xcdc22788f319dd 0xe2400c85f9005a 0x23cc174805080b7 0x17e40168337089e))) (q (q (w 0x93a028c05b0032 0x141468b805f8102 0x28b4068899f086a 0x44084810f0162) (w 0xcdc312844f0bf2 0x2c2008c02d0032 0x4445e80d1018a 0x17e419b844f11e6)) (q (w 0x16c028827d0032 0x121458989f48023 0x44086840f0da2 0xcdc22788f300b6) (w 0x4601680190bf2 0xb429c86250031 0x290c38540118022 0x1ce408087568033)))) (q (q (q (w 0x1fe45e28814805b 0x25744074051906e 0x249c028842300b7 0x26aa028c0111202) (w 0xe9c1c2860d094e 0x8e408e80750ba2 0x193449c823b00a2 0x2a4416a40519202)) (q (w 0x268a03ac0fd07c6 0x7c45e2407b84f2 0x2f1411a895c8117 0x26c454186f109e6) (w 0x9e4634889310c2 0x16a046c0110a2a 0x330c626409384ae 0x118a04bc01104f2))) (q (q (w 0x2c0424b83350d9e 0x2b61bb8a388153 0x333a058c2091881 0x2cf465940b784ae) (w 0x1ec38980bb0412 0x196c55983c300a2 0x14600882790be2 0x232065c257012d)) (q (w 0x2d74028408d8602 0x2c0c16188ea80a3 0x32cc22c845d0576 0x1440878bb5063e) (w 0x17c432d854f00f6 0x9e406580bb0166 0x14600888870876 0x142046c08d0ecd))))))) (q (q (q (q (q (q (w 0x10ec06580b315ae 0x3764a38af080a3 0x219a070c0110c29 0x95c074c69905b2) (w 0x20743c6881b106a 0x2dc04682910602 0x249c48080bb0842 0x9e421d8ab30196)) (q (w 0x35403a40cb8022 0x2a4448740759782 0x1d603a810901f6 0x1b3c5a383770195) (w 0x24a028c0510672 0x9e421d80511576 0x14bc3f940518022 0x14602880938a56))) (q (q (w 0x32e12d80bb012d 0x32c48080e90eb5 0x1fb413c843b1566 0x95c3f7877b0fba) (w 0xddc59240e98022 0x144c3678b470dda 0x14a44208b01092e 0x95c07480110876)) (q (w 0x50c4bb40e98fee 0x1d425b84bb0eaa 0x2fc05e857f055a 0x1744433839709ae) (w 0x95c1f08765012e 0x2a43b0874f0eb2 0x10ec065805101d2 0x23644ec8ab31202)))) (q (q (q (w 0x1d600882790462 0x1e2434c82d90745 0x2a9a05ec8190fc6 0x182415686ab0922) (w 0x135c423884310ce 0x2c04252843b017a 0x1744289857f0afa 0x13ac2a7843b0ba6)) (q (w 0x23644ec8ab31202 0x293205ec01104f2 0x2fe0088acf12fa 0x14407482570179) (w 0xdac15e407580ea 0xdcc24485f31412 0x2cc443872b0212 0x1dac34c8257012e))) (q (q (w 0x10ec0658075104a 0x144074852f00a2 0x4f42548bf680eb 0x19a4156830a812f) (w 0x15fc5808623101a 0x174414b83670a26 0x240433d88670ba6 0x9e421d8ab31126)) (q (w 0x1e0440487df09d6 0x4412b87eb0a5e 0x14602880751026 0x11746368bcd0b79) (w 0x17442b885fb08b2 0x240405b808d04ae 0x10ec0498ab30196 0x1d6008805104f2))))) (q (q (q (q (w 0x101405484ad0d31 0x1d602880751602 0x2f0450782571699 0x26fa046cc6d0876) (w 0x824178807b01fe 0x17442b885c10b7a 0x2acc48085f10cb6 0x442fd8c6d04f2)) (q (w 0x31b4046869904ae 0x2acc480843b0bf6 0x1d4420801104f2 0x2fb4631407580a2) (w 0x283a05bc231011b 0x13042b340bd98da 0x4405b40e98b7a 0xef407483dc816f))) (q (q (w 0x2da074c5fb0762 0x233a05bc0510bf6 0x10ec5e080bd0ae2 0x95c3f5852f04f2) (w 0x1442fd8075016e 0x45438f40b78022 0x12245e1871e81d7 0x17ec05b845901d6)) (q (w 0x14603a880b00a2 0x28e449380bf106d 0x4429788291566 0x2de333869880eb) (w 0x1db41f083770e09 0x14bc40a82790876 0x2fe00880510ff2 0x1a64443887f0f31)))) (q (q (q (w 0x1460288829017e 0x8c4028846f0119 0xe5c678408d8022 0x8c419c8b47017f) (w 0x8c467d40eb8802 0x11c41db80eb0022 0x3ae046805108de 0x209440c8cfd0e85)) (q (w 0x9e404680eb184a 0x144201840107ce 0x159410340518022 0x3f406f80fa811b) (w 0x2acc54983be81bf 0xefa075c0110efa 0x2f1421186a106ee 0xc0434840f58022))) (q (q (w 0x28e40eb876682bf 0x2acc493801104f2 0x59638f801104f2 0x43c38d83e106ee) (w 0x59438d41698126 0x2f0c17383dd06ee 0x17e447281690912 0x115c21d80930462)) (q (w 0x17e422f88e511be 0x12220b2c0510462 0x31e208bc373022e 0xf845f68155011a) (w 0x2365818887121a 0x8c40b4c5f919f5 0x596008805102ca 0x16f4636802711bd)))))) (q (q (q (q (q (w 0x237a0c2c5f70b0e 0x2b440e41eb87fe 0x7aa056c7ef128e 0x8c40f8c46f11ca) (w 0x14422f816500a2 0x2a640e1892c80a3 0x2d1c246815e82cb 0x1bc41bb82198d72)) (q (w 0x1d5c130806b01c2 0x1ae3e487d50fb6 0x89e008831f134d 0x8a65e08bed01b5) (w 0x8d633f81010e65 0x8d407d80490031 0x3845df4049920a 0x176113805d175e))) (q (q (w 0x17c432d851f0e59 0xc7c02e84e304f6 0x150c0c980110876 0x176049810f0bea) (w 0x249c05980f501d5 0x245455980f701f6 0x3ae0088b47072e 0x59407580ff00b9)) (q (w 0x8a419c8b4706ee 0x14403584630126 0x9843cc405d8876 0x245411380f71a06) (w 0x236482808d1606 0x232075ccb70ff1 0x10ec028806b0126 0x23602e846f08ee)))) (q (q (q (w 0x3d6008891516c9 0xce407a8b59181d 0x24c04683e106ee 0x11dc21d805100d6) (w 0x11dc024805d08de 0x10ec028806b00ba 0x1df4130808a8093 0x2cc68187990d42)) (q (w 0x296434980f71522 0x333a02ec403021a 0x23600880931576 0x28e435d85710de5) (w 0x3d61808ab319b2 0x10ec035805d0091 0xec4566404980a2 0x33ea024c04900bb))) (q (q (w 0x2692035c4770022 0x124054806b017e 0x2fe48c80da80d7 0x118c19a832900d6) (w 0x1265e0804900ba 0x17d40c98bbd1565 0x445e0847701b6 0x2acc60c891480d7)) (q (w 0x16c480806b01b6 0x2f0421d880f0a66 0x98402887cd0fd6 0x4402488150ebe) (w 0xcd419480be80d7 0x1f34035805d08c6 0x1265e080510092 0x8a2035c01101e9))))) (q (q (q (q (w 0x2aca05fc0490bf6 0x2eb404980f58022 0xf8c49382d51762 0x1c5c45580b30846) (w 0xddc2008011021e 0x158c2c580db14ee 0x29dc2fd8401017a 0x14421d80bf11c6)) (q (w 0x2b2a05fc0491782 0x17ec2008c6d01d2 0x3a405f86a281d3 0x12420085fb1782) (w 0x142429d80da817f 0x118c19a80bd0ac2 0x2a453b805d1262 0x17ec2008c6d017e))) (q (q (w 0x1dc2024cbc10092 0x93412581bd02ea 0x2a645188b480bb 0x49205fc1591455) (w 0x31e44782b3018e 0x1bc40af813f0b99 0x108434b88cd1362 0x36e00885150602)) (q (w 0x116422e8c2501b9 0x1f6c3ec80db06ee 0x10ec3e887c90faa 0x249c1bf40e98962) (w 0x2341288ab30496 0x57a046c0110126 0xc0421086971362 0x2144433413f8022)))) (q (q (q (w 0x2acc49389010846 0x1f943c6881b106a 0xb640468075027e 0x123425485650d32) (w 0x117422c80930876 0x325209fc01106ee 0x23640d28afd0c82 0x1fdc3db808d0d32)) (q (w 0x44049843b0fde 0x2fb423780b6811b 0x207406d882482cb 0x4fc046807502ca) (w 0x11bc48a80dd06ee 0x14fc5f68c8508ee 0x117422c84b10876 0x236008851a80eb))) (q (q (w 0x36e2548c25016d 0x1d600880750a35 0x2fc54c86a5018d 0x12407480db00ea) (w 0x31b405b407580a2 0x318a05bc5fb0802 0x4400740db8022 0x12405b807481bb)) (q (w 0x1e94405816480eb 0x28e203ac04900ea 0x1f543ed80e10502 0x292a05bc43b0f92) (w 0xddc05b80e98212 0x1d419c86cf168e 0x2e4205bc04900a2 0x3a43e6413f8186)))))))) (q (q (q (q (q (w 0x2de0248051016e 0x37a035c89f00d5 0x36c0358b531726 0x1f243ea80930876) (w 0x93a035c3390fb6 0x14c0ca80df9146 0x3d20b2c0c311ea 0x5942fa4193924e)) (q (w 0x144035851b0bf6 0x440248075016e 0x38c0928a3682cb 0x21fc5a980c7818e) (w 0x1a640b280e38672 0x1ac2fd840118da 0x12403a8051016e 0x17417884fa80d7))) (q (q (w 0x16c53085bd04a2 0x2acc66c89010ae2 0x100434c80e3177a 0x24c21d845d0bf6) (w 0x202c40a880f0d9e 0x1ac3e680750672 0x4402480b700a2 0xaf202dc06b0f4a)) (q (w 0x309434c887f110e 0x16c29d87d10092 0x1ae0088c6300a2 0x124061813f01bd) (w 0x16e035805b02f6 0x146a03ac2110971 0x23a02dc01100b6 0x309434c888710fe)))) (q (q (q (w 0x12402d81c3012e 0x31c035408f80d6 0x1a6402d888710fe 0x1242fd840118da) (w 0x227c51c4049811e 0xddc3ea87cd0876 0x16e3e881eb07c2 0x1f2402d801102d1)) (q (w 0x3a02dc0510092 0x1ae008827b17da 0x2e405a82ff12e9 0x159c1bb84230842) (w 0x169c0a185710756 0x1fc43c584d700ea 0x214c493806b0672 0xb6404988d91566))) (q (q (w 0x26443db88df04f6 0x1fac3fb875b0fe6 0x1fb43ee877b0fde 0x4402485f90876) (w 0x1d6056880a80d7 0x23e1b9810f0911 0x23c3938a390e3d 0x237c2fc83e106ee)) (q (w 0x12421d807503d6 0x15e448a406b80d6 0x16e02d806b00eb 0x16c2fc8bdd001d) (w 0x2f7442c80110092 0x117c02d80490bf2 0x44339400f8092 0x3c200818480b7))))) (q (q (q (q (w 0x23c38b400f8092 0x1f440f888df0bf2 0x12422f80510092 0x223c43f812480a3) (w 0x12bc35288df03d6 0x243a035cb531532 0xce40f580bf110e 0x3c024806b0952)) (q (w 0x17e40088cfb00a2 0x21fc48740978092 0x12a446f81eb110e 0x3c04b804900d6) (w 0x25e134822280d7 0xe5c5bc80bf0251 0x802056c58718e2 0x2b419c809718aa))) (q (q (w 0x1ac0288b790386 0x1fda007c049001e 0x264c38440498506 0x441e94051982a) (w 0x2b6008842480d7 0x108205ac0110845 0x441eb40b78022 0x2fe00883d88173)) (q (w 0x109a063c01107a9 0x441a240df8022 0x596008834681c7 0xd220b4c0110685) (w 0x4453741858022 0x7ae0088894837b 0x3b20f8c01110c1 0x4453640ed8022)))) (q (q (q (w 0x89e00887508447 0x2362114c0110be1 0x4444942358022 0x8f60088abe8477) (w 0x2bb212dc0110c9d 0x44014425d8022 0x9c60088ade8053 0x13e2139c011192d)) (q (w 0x440eb427d8022 0xa06008887283af 0x2c5213ac01104e9 0x4455e42838022) (w 0xa4e0088c4a8523 0x31a214ac011056d 0x4464742998022 0xade0088678855b))) (q (q (w 0x18e20ffc01103fd 0x443c542bb8022 0xb5600888628587 0x372008c0110c5d) (w 0x2b6405c42db8342 0xbae011820485d3 0xbc6112858b1995 0x20020ebc61103ad)) (w 0x17fc30108ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,1026919682631073927),(3,73450656238788712510881960),(4,9799073926),(7,1094496220117393614),(8,5192923322690090717264379289993248),(10,9445872513348709834933),(12,85772108693537),(13,842268798568570943),(19,15638126793),(20,940939013525403965817992208413),(22,837755302798901281),(23,32040297801453765893636102),(24,7711639835105849180297),(27,9445854480806110822553),(32,76473708765686172980248776),(36,9298276038911934242894),(38,34760011924705551143452694),(40,37783396492986988307562525),(45,4058698077415101939738),(46,73450656103665879947215002),(47,950362337122140307),(48,9334903784443359903912),(49,10738671751),(51,14429921343),(53,1540279456911474758),(56,227808473316528056540720521230),(58,12550848575),(61,1441220604195176480),(66,703177750965524787600633831443),(67,842270997189116038),(69,37782879880570134352855066),(70,1491118),(71,140751985516689),(73,15705161839),(75,9335147005211651268781),(76,34760417753075723381891134),(82,100065222271001),(83,8006855303626736599201),(84,8966171564951662182534),(86,1558296054712582170),(88,940911810296795740143035580473),(90,1558296054712647706),(91,1558296054712647754),(92,1540279456911376406),(94,9445854496202361077960),(95,1540278906820018198),(99,1540279456911474710),(100,1121521666105155791),(101,73446855723053692404326429),(109,1523886),(110,1425470),(111,1558295504352788506),(112,37782879880570134554337340),(113,12322920481182758551566),(116,1532061),(117,1135020366264647741),(118,4612208486017445355549),(119,9445692335824752058508),(122,27918188606),(133,12416393279),(136,1135041812513874100),(137,1666466566462398514),(139,1153040265352781969),(140,9798991907),(145,11208376454),(146,11476811910),(147,12013682822),(148,15234908294),(149,220458792681506),(150,11342594182),(151,11611029638),(152,12147900550),(159,102816082534535),(162,215507903242246),(163,161635054706711),(173,71939609680754869359984774),(174,842274297670385798),(175,13356005718149586182223),(178,12322920481182758518798),(180,12322920481182758551622),(184,163831125205002),(185,3911160132179350274058),(187,1071985915675910310),(190,102266259734699),(191,128654538801323),(192,128655344107691),(194,12322920480632667160590),(196,17181794535),(198,37783396492987540009615416),(201,23287676990),(206,8781690606818346254471),(213,16980467919),(216,30225285555901250278801426),(217,34458075469069042502090770),(219,8412544060559849750675),(222,37783396492997435614281784),(228,950361788171845811),(229,1089971177462849682),(230,1089973376486105234),(233,1794205),(234,36272091640017462015500322),(235,11621863147636018077725),(236,118209782218815),(240,1153060607593193651),(245,4058562950183015301142),(248,27716862014),(249,9482743481300378353868),(255,4243246565901516333082),(257,103367400792108542938767439),(262,40213893525859272070707472436092682254),(268,68626507063708111711061391167881699407),(270,76473745623141674552754376),(273,4464634543873532084280),(274,9003105606939157643476),(275,37783396497501036584173630),(276,28991930430),(277,136351858475160),(278,3449203),(281,1094498968963309715),(282,28186624062),(283,1414163272303001642),(284,1414163272303001626),(285,28723494974),(286,28455059518),(287,9335174031210683621558),(300,11585118260682304167978),(301,4464634531228745654297),(302,495428397959561242),(310,1153060609204125869),(312,12322920488329584156742),(313,27716862011),(314,4243233078742872473638),(318,563010430520672298),(319,16980582638),(320,563008784273375294),(321,4280162599537480450110),(327,12027664488512367419398),(328,4612208496464550920254),(329,37783396492997435882717244),(330,495428948319420442),(332,28455059515),(341,130306826453197),(342,563008783870550058),(343,8375664078813198925959),(345,1094478076094898330),(347,1032515441575152628765896966170),(348,194620672491619),(349,5111781311528204629406062710603832),(350,1135037963752849542),(353,544992185666748472),(361,65894353330339971014918343),(362,4464607518977232977976),(363,4827792911128761491009546572906630),(365,130853024940094),(368,133605092802707),(369,108202919603130170362896454),(372,1932092624492609558),(373,109413756493959),(374,8356662278288005366263019322441762),(375,9445868009750827507913),(376,5050921699085469258634026959601832),(378,633901773859719803832655847592),(380,5192920855579188991284660489879752),(382,100067303440438),(383,55500015477384591845931025305908633614),(387,1490998),(388,12175256455500821782538),(396,128657693171867),(399,136351656902713),(401,8781704123665549222057),(406,1657393389329047629),(412,15705358563),(445,120409141239978),(449,12470404365078758055954),(455,120960977641619),(456,98967724851368),(477,108202919603130170765598758),(480,121510733422799),(509,1071985919098724522),(517,140752254075033),(527,1058448728716075162),(532,633901773859778370421235564696),(540,120410617364555),(548,8966153550553756844166),(554,1139536064883155144),(565,9150657044280012587142),(585,16242262243),(586,7711671379547378729095),(588,1094503917571096746),(589,16242229475),(590,16040878255),(622,4427691511731091570722),(626,136355080093911),(627,128108541313192),(628,136355079848104),(643,1117027414004367540),(647,1090000867967975594),(648,8781708649256549761158),(657,138554371817644),(658,130307833036972),(659,138554371571884),(664,128658297176175),(704,13724918087124272185396),(705,7626493056676983223133020365422626),(706,921139219441970303187357696050),(710,1139544312092729548),(711,1139544311555645621),(714,33248817702648774633439246),(715,633901773822880386368891420844),(716,633901773601456399394958663889),(717,1135043461982617780),(718,2435231450148756340742),(721,1950092727538876448),(726,77682782163752040904728759),(749,133605428519059),(750,837768498281513018),(756,9335151508263267696812),(766,14351864145614343323654),(768,213311967100962),(769,963869287847886934),(770,14942159955973048975366),(772,224856839192610),(773,14942313105852063088706),(777,3547451),(779,3547421),(780,3318049),(781,216060746170402),(784,3187015),(785,222108060123170),(786,2072814),(787,162184676409378),(788,100617059360914),(789,284382826427598206520256564690978575848531006396317725),(792,450391852064268298),(794,120409074057386),(795,75264303263144142135746731),(798,3383607),(800,3449143),(802,71939794188743398680805580),(803,3383611),(804,13691846830),(806,3416379),(808,126453636186214),(813,3547457),(815,100949254004974105169363023),(816,14647165200672710262850),(817,8781686127410928017613),(818,15052993570294320398402),(819,127008090284233),(822,127008090284239),(823,133050705952882),(827,284758551601733291994249576486),(829,3514703),(831,85771705958428),(833,1117027414004408500),(835,599233709292125307270466224332),(837,8523377663334973759667),(838,6957500395825312273116320630243360),(840,1630371791766306890),(841,1253518),(844,125359158263965),(846,1044962122311065775),(847,136349240836216),(848,128652659441770),(854,1153038616756863120),(856,13356032146),(857,8781690624962771632329),(858,71939757259216007539810446),(859,101167352111250),(861,3416427),(862,1695898),(863,2974043),(864,12618090910408166268998),(865,102816485294234),(870,1139547611231781084),(871,133605831188693),(873,1117021357562339383),(874,3383667),(878,122408203798455938494070850),(881,8670811988390866796691),(882,1396182408629731366),(890,9445872510601139028172),(894,77379665143526311039574161),(895,2028466290842674116885172300431366),(896,8670960626971994349742),(897,9150657044280013168838),(900,11585118278274758623261),(921,83572682702872),(954,100065357119542),(956,102264380375098),(958,113259496652878),(959,14315123807345938333762),(967,11806195462790361382941),(968,133605831123122),(970,133605831155925),(972,138548264091772),(997,9150548933144977547322),(1056,15436726383),(1059,1612349146718330915),(1061,1071970524325290126),(1062,1058449279075868826),(1065,3449209),(1067,1094503917571219669),(1068,12215238719),(1070,13892706439),(1071,1693419988130259032),(1074,284757342233196325944452268058),(1075,7707625170971151912696707281289250),(1076,1053958323832209555),(1079,3481959),(1080,972865490711117887),(1083,12281389107),(1084,11585253399457786454071),(1086,71939498959765728715653262),(1087,118761685852295),(1088,2097263),(1089,133603012305043),(1090,1071983711954198567),(1091,133605160050835),(1094,1058448728514674830),(1095,1094478076094898346),(1096,76171477315278417524351123),(1100,1116978477548412987),(1101,140752253616209),(1102,34760011924706101771681818),(1103,12483739711),(1104,12483674175),(1105,133603213598854),(1107,1187982),(1108,1094495119531794579),(1109,9298001285247925452954),(1110,114857250806115026670026844),(1113,1058460275534569670),(1114,1053945129088696474),(1115,1153060609203740843),(1116,2629947),(1117,1040456872678252686),(1119,140751448645785),(1120,113811198836890),(1121,117657543163990),(1123,3481935),(1124,9445854496202495033497),(1126,3383643),(1128,30226244885683271100694562),(1131,120960977551507),(1134,1139536063943147673),(1135,139103523545288),(1136,8781695141208057569449),(1139,125358554357967),(1144,2629943),(1145,140754468774108),(1147,3449175),(1148,3383639),(1150,2810191),(1151,127005875388591),(1152,3416445),(1153,140754468774076),(1154,12550668435),(1156,133606032556210),(1157,14698373262),(1159,12282118278),(1160,102814740168794),(1161,1071985916481233062),(1162,102816552321087),(1163,1089973376687325330),(1165,13892968602),(1166,17181565103),(1167,1089998115900416135),(1168,1139547611231699122),(1169,1094504467595583658),(1170,14698152083),(1171,3416411),(1172,114363102445743),(1173,1544801199621603384),(1175,1094477525197996179),(1177,1040432130981970062),(1178,8486484121853924925523),(1179,8929260079443331440723),(1180,138548934582331),(1181,1035930179346415677),(1182,138550143320125),(1183,1135035759427665981),(1184,13208413752811003101222),(1185,11678138502),(1186,121508115734677),(1189,1099011915781652655),(1192,102816686727315),(1193,71939720325195463474405518),(1196,127007553347719),(1197,846779546565034131),(1198,1711436585058926652),(1202,11678228543),(1205,102816753819802),(1210,2028448957264014187361744988487686),(1212,3416435),(1213,13651153631026661179442),(1215,140751246958737),(1216,8781690634858376061063),(1217,136349642858551),(1219,309521584070535899066608844832),(1221,626472622208519147851827871956),(1226,17181761743),(1229,113261442883662),(1230,1693419987257720888),(1231,8929215044004330766538),(1239,1666466560019808338),(1240,3481963),(1241,1071960626908471438),(1242,8781690634856899731625),(1243,11585073225236054728730),(1245,11745362055),(1247,1121521665500774557),(1249,1695887),(1250,9298086821201158496334),(1252,13892731023),(1253,76171108353383043224281258),(1254,9482698424410766057614),(1256,1139547611231781052),(1259,986406529988305050),(1260,3449191),(1261,1035946125889749135),(1262,8670987648019868377263),(1263,118211594215559),(1264,1094500068475199642),(1265,114363102478511),(1266,936862535503896711),(1267,8781690624412680052871),(1268,1103507267595632840),(1269,125358889951436),(1270,1089990971021189255),(1271,140752254009501),(1272,981900729727025307),(1274,136904500256972),(1275,17248755866),(1276,136351858401432),(1278,9445872510601139028177),(1281,125359158419656),(1282,13872496542762007986201),(1288,9335124487216131694765),(1289,8781677098768579002536),(1290,8486344547653704114310),(1293,13892968618),(1294,109411845440759197577207819),(1297,1094478076094660755),(1300,114861825377949682839814200),(1301,133603213631654),(1302,117112015798416),(1303,9445849976108381110424),(1306,7600743172038122463310),(1307,1094477526070542490),(1308,3948017612972844769342),(1309,140752253952160),(1310,1089990971155439762),(1316,9445872505652396908717),(1318,9298253517067185127626),(1319,133605361385687),(1320,1425569),(1321,130853629149330),(1322,8929070911221921120426),(1323,1094498968963555482),(1324,12550611091),(1326,4464575984982540206105),(1327,8486321992267675230262),(1331,120410617782426),(1332,1094498968359362743),(1333,133056142303399),(1337,1121529913046163637),(1338,77380587624863328548651225),(1339,16711868626),(1342,11806479191216153165853),(1343,11678138511),(1344,120409141239986),(1345,3514715),(1346,125358889861273),(1347,76171108344370893549854890),(1348,134702725243050),(1350,113811198918798),(1351,1157529020164047004),(1354,11745304721),(1355,101167352111273),(1356,1099011914909311159),(1357,10738606215),(1358,133603213639863),(1359,1067478470241165512),(1361,11678261401),(1362,101167351849095),(1363,1612355193965133894),(1364,1396146674501828630),(1365,14228791503),(1366,8781587041621183152263),(1367,127005338452137),(1368,103366643761299),(1371,100616656593031),(1372,900821640501395593),(1376,1094475326443274303),(1378,3547447),(1379,12618090910408166268950),(1380,579425459663930110099156222086),(1383,623996742166823858302160109778),(1384,1071952929991278631),(1385,1094503917638443206),(1387,1261601),(1388,3514711),(1389,1094504467595583690),(1390,1139544311555612853),(1392,1261583),(1397,16712032487),(1399,13355938164155175641165),(1401,977399330868134008),(1403,1040432131183329426),(1405,17181794511),(1407,633901773638313853795610091674),(1408,73450951463264434129682638),(1410,113811198722182),(1411,136903963369680),(1414,14698045582),(1415,140753394925773),(1416,2040046),(1417,1090000317138518221),(1419,76170997447705630625464474),(1420,71032878431571747421151432),(1421,113811803005103),(1423,102816619479187),(1424,1745070),(1428,1035946125889749126),(1429,8486488680436113498246),(1430,1094498968963571890),(1431,73450914556265487358607560),(1432,71939646596776410226475208),(1434,74962182506741865060286606),(1435,73450582456316567458594962),(1436,1076478522535829638),(1437,1071957328373334151),(1438,127005942538415),(1441,113811198886023),(1442,133602676686911),(1443,9298276039463033012434),(1445,1071952928380665990),(1448,7505070975485792990906023131537458),(1451,111829918476942290041921591),(1453,1878064824006098994),(1455,139104060407996),(1456,11437499272096421175334),(1459,1071983720074961031),(1460,13872514559911175979064),(1461,8523422703179806687386),(1462,12550561934),(1463,1139531665762648237),(1467,13651113095330943262770),(1468,9335174031210079281335),(1470,1058473471284658342),(1471,71939609680763667063554182),(1472,8966189605742276296870),(1473,833262149740863630),(1474,1071958427885191337),(1476,19109822912278910582534009236425588762),(1477,76473487157030168680571050),(1478,9445872510601138765996),(1479,100616455323795),(1480,11745312903),(1481,11745247375),(1482,102266326605882),(1484,73148646149317541103878290),(1485,1135043461982658745),(1486,12322906976431257542726),(1487,10738704531),(1488,8966153565948462915718),(1489,819754099772031039),(1490,599227965676834873488524402834),(1491,6899906538516851572871),(1492,6899906538516784504975),(1493,1053962723422486682),(1494,12214992959),(1495,128655075131455),(1496,100617260753031),(1499,100616992080015),(1500,100616992145554),(1501,8781708649256550097071),(1502,119858981978175),(1503,138550679928895),(1505,125358554357905),(1506,12765628834750780792858),(1507,1094503917571219657),(1508,614090199095229372318837227688),(1509,614089292400864661346956189867),(1511,8043618171438351753274),(1512,9150548930945954291766),(1513,136355079921832),(1514,9150269687976640061527),(1515,891813343278465159),(1517,1094503367748239538),(1518,17181794479),(1519,1062978719843737770),(1520,9150657044280012890287),(1521,102816619282566),(1522,9150657044280012767398),(1523,1139547611231649980),(1524,102815545647238),(1525,102815545540742),(1526,17181761711),(1527,9445759906861592846490),(1528,9445759904665791201440),(1529,1026942225773961431),(1531,9298276039463032750258),(1532,8929061901823173083271),(1534,71939683476728467378503822),(1535,108203104102101054196080678),(1536,9039994569494434865294),(1537,9298194954321929101383),(1538,12685074613),(1539,73148498570861901555843206),(1540,133602945056915),(1541,140748226535505),(1542,1135043460975263849),(1543,12349530272),(1545,1433745),(1548,968376736504209471),(1549,1117021365884239977),(1550,111829881506892948957519927),(1551,109411845440759198718222378),(1552,118209782366271),(1553,13651113095330339184727),(1555,1062978719843999914),(1558,56826413437437686706421902),(1559,124806650757288),(1560,8412557571359201657000),(1561,1026919682631073959),(1564,1693419988130259000),(1565,129205234262191),(1567,1711436585058926621),(1569,68915671629080378624761991),(1570,103367622207080622914215958),(1571,1153058407831904440),(1572,8523422685585540047020),(1575,8781636570220223348891),(1577,11437499272096421175318),(1578,1121521114201645228),(1579,810742502202212376),(1580,1187975),(1582,846779546028318867),(1583,1026919682631098536),(1584,1026924631171678379),(1586,98967590600848),(1587,1035926881885814886),(1589,1153058406153846937),(1590,140754200338648),(1592,1099011913835569335),(1594,12322888959833724805134),(1595,1753174),(1596,9482743473603058524335),(1597,96218006110353),(1598,15680227917992938979370),(1599,1058466873409659027),(1600,71939609680763667063554191),(1601,8781708645408662216839),(1603,100617260572735),(1604,842269349062697094),(1605,1071959527396819099),(1606,77380403004281510008455320),(1608,1153040265755492497),(1609,8966135553199758000274),(1612,633900261411065122790011240592),(1613,1153046863697617041),(1615,932341341542989959),(1616,11843327642267988451354),(1617,9445872510050443632828),(1618,9445872501803837882528),(1619,1089998668676251814),(1620,111829881547431942942285874),(1621,9445854487405596868768),(1623,15705358447),(1624,11806461176817912307744),(1625,1116992773615460380),(1626,9298001287996704522394),(1628,73148720008358027855495338),(1629,76473745663672971553325268),(1630,8633923006042299809964),(1631,136351656837177),(1634,8781713157805590405293),(1635,1053955570891857998),(1636,9445872506201146220732),(1638,113648177664765879021682744),(1640,8486470663288825249975),(1641,9298276039463033053394),(1642,1117019716349255887),(1645,127005942538386),(1649,5192896090430731024417472435093664),(1650,8486484108109022879815),(1651,8634040080387332194393),(1652,1153060607526305952),(1653,102816619585670),(1655,1094503917369909463),(1656,981886984086847634),(1657,133605830647955),(1658,986388935453499547),(1659,15436218479),(1664,846779546565034118),(1665,102814740168732),(1666,120408805433478),(1667,136351187067000),(1668,129204361707662),(1669,1116995522328051832),(1670,203417369329699),(1671,1035941176476033082),(1672,116010826260627),(1673,14698537107),(1679,1089973376687325319),(1680,113811735830663),(1681,1286286),(1683,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa341048b3d01b9 0x1ca460987ae8617 0xc462c98b8c861b 0x2aa013c02709cd) (w 0xbb218bc485128a 0xbb613c825703e2 0x27ba18ec90101e9 0x1e40e643258bf2)) (q (w 0x254435b407983be 0x2e920efc10b039b 0x14e44e64329953a 0x114413b432f95f6) (w 0xcfe20a8b0e866f 0xd0e3428927016d 0x157c2ac81d10361 0x23f410141b184f2))) (q (q (w 0x554269420398ea 0xd1e0ab8bea868b 0x2461cd80910105 0x28121a4c15317d5) (w 0x14e418c434d8ae6 0x81218cc35f06b6 0x24a442c83298652 0xb2e16580cd00ce)) (q (w 0x16a194c0cd0651 0xdf406f405b86fa 0xd462278686869f 0xd4e0878bc3090d) (w 0xd5e22f81150909 0x23e087808f1949 0xd6622f81090909 0x2fa1adc0330bf9)))) (q (q (q (w 0x11541c7436b86fa 0xc9c322436d854e 0x17dc00a43798a12 0x32e22180ca802b) (w 0xada1bfc1ad03d5 0x2b6411d42b78886 0xe1e18e85ce870b 0x3d217fc2ff01c5)) (q (w 0xe2e1be838996b6 0x39a1c7c5a30451 0x26c411e40898112 0xe1e28a838681cf) (w 0x72a1cdc10d11b9 0x104408b41cb8102 0xe7e64d88df022f 0x7ec0e7806d0365))) (q (q (w 0x196c562828d03ee 0x5ec68441b38452 0x178c2c888e6839f 0x55c64f43a38902) (w 0xc4609c83108753 0xe721dac67b0475 0xe761d8842b00fe 0x98e13382631425)) (q (w 0x1f0c1be830101bd 0x174a133c7bb0f6e 0x280c24243b1863a 0x1f144ce87c0876f) (w 0xefe1da865e877b 0xd961b383650cc9 0x8ea1b3c5330325 0xba629a82b105d2))))) (q (q (q (q (w 0xa421d8c2570761 0xdf41a143c58ae6 0x14ac11d43438d82 0x20dc2218766878f) (w 0x39e07384f48797 0x9721e6c2110fb1 0xeb42c0425d835a 0x1bc412b83b10b9e)) (q (w 0x21a45d543cf83e2 0x17e451d40d381a6 0xf4e0848a3a87a3 0x1021cfc5f9073d) (w 0x2eea020c40d0822 0x32a43f443d58a76 0x1fac3fa87f30fe2 0x25fc08a8caa87af))) (q (q (w 0xdaa1ecc5fb0d32 0x9a45b7436b8562 0x1446f821d07bb 0xf7e65384e109be) (w 0x143a1eec45b07b9 0x2ddc40743f382f2 0xfd62ae837d1022 0x3721d9c3b30741)) (q (w 0x5ec5ef43fd8a82 0x5844b58c5e87ff 0x101e04d80b8880b 0x81a206c05901f5) (w 0x9a41208391029e 0x103e13c879d04ca 0x239c29c8aad1631 0x19241608318882b)))) (q (q (q (w 0x32f40c383dd0bca 0x17e413c879d0492 0xb063d48b2111ce 0x141c2d989e50409) (w 0x10ec17d85e30902 0x1b5c54180b501be 0xb040d281b50abe 0x103c20a87ad091e)) (q (w 0x3ec16587a306fa 0x3343d289c91286 0x239c3d780b301a2 0x26543d587a91642) (w 0x6d613c879d0bf2 0xb060e089c901f9 0x6d413c879d0496 0x9e4160879c8597))) (q (q (w 0x24422787008583 0x93c07e89c902fe 0x9ac13482c11842 0x239c0da82cb04ca) (w 0x1ea43d0839b1642 0x22d2048c2790f3a 0x1e740e185f915f6 0x5fe04887a104f2)) (q (w 0x18429c86b5111d 0x564011814f0672 0x250c4e48a2b0402 0x5fc06880cd1926) (w 0x1e7404881c31842 0xce2048c7a104f2 0x324c0ac8023065e 0x3ec0e18a2b1842)))))) (q (q (q (q (q (w 0x6d629c8cc482ff 0x6d43d6848f0361 0x24f42e980850a26 0xd343d8821b0722) (w 0x82408581610e6a 0x1e743b78201040e 0x110c3d3879b04f2 0x2161be87530f66)) (q (w 0x14e428585131159 0x9142af848f0f5a 0x8b43788085034a 0x1a54466861710a6) (w 0x1e8c1be80b50d36 0x3fc3d9844313da 0x126c3d587af01f6 0x2724061875302fe))) (q (q (w 0x34406687a51286 0x9e43ce879b0166 0x12540b38030810b 0x134401283610216) (w 0x25641668cdb02b2 0x272404280fb0a7a 0x9e43ce80cd1286 0x42445540318f36)) (q (w 0x272468081c1180a 0x1e7407b80fd00aa 0x244018879b04f2 0xc613d879b0f42) (w 0x30fa02ac27b060d 0x2cc05688cd0de2 0x2164f182fb1236 0x246c02c8b3b1221)))) (q (q (q (w 0x33d43e640918a82 0x9e448d80910342 0x214048c54100b2 0x2b61a4888c810b) (w 0x9e404287270e2e 0x11fc5ee408580b2 0x2b220bfc05901f6 0x2d2c067807d1842)) (q (w 0x6c602c85411236 0x2d2c0d8807d11fd 0x150402c891b1a42 0x154042817f0363) (w 0x110c04840858062 0x2160188055010a 0x1d5c048c0ad0361 0x9e404280fb0212))) (q (q (w 0x216018805500b2 0x1f6a048c0590121 0x150413c80910c4a 0x304c0188055010a) (w 0x2cec5a540858062 0x15413c87c9019a 0x24607e80850062 0x244042899b0061)) (q (w 0x65c58f877c8123 0x904616417f80a6 0x1df40a98207048a 0x7340bf80fd019a) (w 0xc413c87c90122 0xb82018c08500aa 0x101410340858592 0x28dc0c181c31106))))) (q (q (q (q (w 0x246638807f0566 0x70c103815301b9 0x7e00f8a2a82ff 0x24220bfc03102fd) (w 0x28dc0c18405185e 0x65e0f181610386 0x70c2b485d90b59 0x4a406681968363)) (q (w 0x6d60e182070402 0x30bc0da8c5d01b9 0x12a4094809103ce 0x70c103820102c2) (w 0xacc67981228123 0x81c10080910362 0x246018817f0386 0x80410381970565))) (q (q (w 0x131c224417f8386 0x81c0bf8cf3093a 0x3720cbc1c30006 0x81c31481b18062) (w 0x2442fa81970386 0x27d41d183508123 0x2e2a0dac5f3089e 0x13c39341e38272)) (q (w 0xace0688b9084d7 0x53c160c21f0409 0xee42cc8ce2829f 0x1212165c48519d2) (w 0xb862fc810d089e 0x159a18cc3f915e5 0xa842c6432f8b0e 0x18603080da8693)))) (q (q (q (w 0xd6206dc0031655 0x17e41ab43598bf2 0xc9622f832486af 0xc21b0c53f11c1) (w 0x14b44a0407180e2 0x103e0018a148773 0xc4220ac2790f1d 0x15044a943118bee)) (q (w 0x5ce08e81728833 0x1021d8c2790761 0x17dc17a40418826 0x106e5c4803085eb) (w 0xefa210c0591591 0x31b417c43bf8a66 0x108e2fc8ce885f3 0x23a212c533183d))) (q (q (w 0xca4607408f8bf2 0xe1e29583868653 0x2e9217ac21b05e9 0x17dc2144427819a) (w 0xe8e2fb83a28853 0xb6a15dc59f0575 0x840d042db8be6 0x14c0a58198885b)) (q (w 0x10ce50d80dc885f 0x23ca222c68d018d 0x23c437244498bf2 0x212c54f835c88a3) (w 0x37c2ab842486bb 0x208400785de88ab 0x1fea22ec4af095a 0xbfe17f816519ca))))))) (q (q (q (q (q (q (w 0xe244bc83f5126d 0x1ce410b87d887eb 0x1196109822288c7 0x1ed2233c19301bd) (w 0x62c36643cd879a 0x84403d418b97ce 0x1d5c13087da88d3 0xac4035446d9272)) (q (w 0x11ce0838a9a88df 0x126c2af81a511fd 0x4ba23ac54f091a 0x26c3a2447790fe) (w 0x11e623780c70f82 0x5ca23fc5fb0815 0x5ce11c82370072 0x8e64df837307b1))) (q (q (w 0x27a218ec31d12b9 0xd5e22f835707a2 0x2fc44f5836f0df9 0x2145ed437392fe) (w 0x142042c1c5072e 0xdf412d4051835a 0xef65e883bc84b7 0x2f121ecc52b0fa9)) (q (w 0x123c55341938326 0x79405544838562 0x1d8c46f40ab815e 0x14bc3f540af88be) (w 0x122e297873a83cb 0x1f22248c2550eb5 0x83c39f44958a5e 0x128e2418650893f)))) (q (q (q (w 0xa6c14e85070de9 0x1fac1c587f48973 0x27d41d144bb8fd2 0x921d1c0310976) (w 0xb9c179812f03fa 0x43c0788375188e 0xcf44fa8481090a 0x4ec1d98a770746)) (q (w 0x2ac4136857107ba 0x61c124824d034a 0x962fc82690bca 0x6d410e89f508ed) (w 0x4ec2c885f5004a 0x2ac4524826d07ba 0x9a42fc85e5030e 0x6640258a2c804b))) (q (q (w 0x17e43248153123a 0x61c55883dd025e 0x9a42f28a490972 0x9434184810a0e) (w 0x962fc813904da 0x940498995195d 0x372012c5f91492 0xcf401885f9123a)) (q (w 0x247419e81b081e3 0x5e424d8cb8836b 0xf742fc81890a3a 0x63a173c025089e) (w 0x150c0ba8c13008a 0x9a41ee85f90bea 0x3c4173802508be 0x1adc5c98c2c808b))))) (q (q (q (q (w 0x63e55885f50a86 0x203c3fd84831019 0x61c0c743a39026 0xb9c13485f9008a) (w 0x27ac333404581e2 0x14fc0478712831f 0x1141ee89f50bea 0x115c09c85070276)) (q (w 0x27e21d9c5f9004a 0x7f408582c707be 0x1e8c02d8cdb024e 0x924558824d0166) (w 0x9a409c83b3116e 0x17e42fa853f0876 0x3c41738093008a 0x1ebc012813b11be))) (q (q (w 0x1142fc85f50a7e 0x17d429f844f0f4a 0x3c601280450bf2 0x114078818f11bd) (w 0x9601283dd0276 0x2a7400f869313f1 0x65c0c3812513a2 0x9a401285f5111e)) (q (w 0x341c079401f8bf2 0xc5d0402581fe 0x3c610b872e808b 0x23fa0c7ca8505c1) (w 0x11846514197838a 0x2f9c5bc826e858f 0x1f4a170cadd0316 0x1f0a173c7d5091e)))) (q (q (q (w 0x19ec0c243b394be 0x118629b8b8087bf 0x1c9223bc8a3083d 0x1c0a25cc7ab1826) (w 0xa9a25dc4cb0b6a 0xff225fc857178e 0x1d921fec33d0062 0x1ff2260c83104c2)) (q (w 0x1284404881f1846 0x1b400044c3894e 0x3d2262c1d100db 0x32a439343f587ea) (w 0x59c61844c78e4a 0x27e42558205040e 0x2b6406344cb840a 0x13460018bf8899f))) (q (q (w 0x9ba26fc5391905 0x5fa136c5e304da 0x70c5348c9300fe 0x45e08b83b684df) (w 0xede44185b9110d 0x2fa11bc647046d 0x14b41c74385870a 0x10d42eb8b4689c7)) (q (w 0x33cc1cc8a570ace 0x13d666983e089cf 0x13de5b381571669 0x2b5a0afc6bb02bd) (w 0x13c3a944f98166 0x1c3227ec70d09f7 0x68a27ec4fd114e 0x54c07e8207048a)))))) (q (q (q (q (q (w 0x14062f981a380a6 0x1cba281c10d01ed 0x142a078c0f1069a 0x30434f45059396) (w 0x14261b18b068a0f 0x1222204c40907c1 0x14fc1a2450b8802 0x2dfc0d1891e868b)) (q (w 0x8ba0d1c53f02aa 0x42c19181b91622 0x124c59e88ff1456 0x1f5a191c1550a7e) (w 0x55419184971226 0xc8e02a82790a7e 0x5644a180cd0151 0x22843d784971582))) (q (q (w 0x9ba054c0550646 0x22843d781c31842 0x14360338b3c8647 0xd14286842d16fd) (w 0x2a4191853f02aa 0xc419e841700aa 0xcf428681a28153 0x16dc2fa43458062)) (q (w 0xd1445084cd0996 0x10b608580a90a9e 0x132e29b80e10f59 0x7f44a180cd1969) (w 0x2284216851b82b2 0x110c3d1837d0996 0x153c1a2893d0ea6 0x10b601885c70152)))) (q (q (q (w 0x2dfa0aec15902b9 0xc419e84d305d6 0xdf4265842d02ba 0x228449e80310f46) (w 0x153c1a287530886 0x2f8a0aec5c70152 0x25441028159176e 0x22840ae806705d7)) (q (w 0x576054854f068a 0x29ac1f18a3d07c9 0x10b60338951040a 0x3152265c51b1141) (w 0xbec3d8851307e6 0x1bc405b834d0ba6 0x1b5c36a8a830dbe 0x132c10381a50abe))) (q (q (w 0xbac104810b0e6a 0x1d4c221893d091a 0x10b43d1837d0926 0x171c2a7815d1142) (w 0x66a175c0a9082e 0x1b7c1a687d90c6e 0x1ce41be84750daa 0x42c104827918ee)) (q (w 0x4a21a6c54f0926 0xd344468b1f00a6 0xbac0aa850d040a 0x153c0ae84930a6e) (w 0x2eb2054c0550152 0x2a444f8915020e 0x5762498344820f 0x1b8c4468053024d))))) (q (q (q (q (w 0x28ac0ae42eb883e 0x5760aa80c305d6 0x4245c789bb0ef1 0x41c4b2815502ba) (w 0x1c5a054c2790152 0x30413c877908e6 0x4245cf410781fa 0x9e45ca810682bb)) (q (w 0x3224127410781d2 0x1c6570807085d7 0x19d21a2c10f18f5 0x3f4023818502be) (w 0xc04158848f0bda 0x54c5f4415f8062 0xac4026434d840e 0x1b5c54180b6809b))) (q (q (w 0x1a84654837d0602 0x70432888c30cde 0x4f463043f3834a 0xfcc12788ab0496) (w 0x105c0bf849b13ba 0x10b660c8031067a 0x28ac4ee83f30699 0x10b40668be90252)) (q (w 0x2a4018833d082e 0x110c2e38c19020e 0x10b60298ba687e7 0xfcc02980fd07e6) (w 0x27740af876687e7 0x105c0bf849b0ed2 0x1d9460c875d067a 0x15ec036415f8062)))) (q (q (q (w 0x2fc2ac855f006a 0x23dc1168185084a 0x1a5c34a88c71362 0xdf4180848f01be) (w 0x28ac05687690ece 0x340c005815300a6 0x1d74158815f0166 0xfcc3b2874f0eb2)) (q (w 0xc42f682791832 0x1d408380a904f6 0x1d6087871680db 0x57e03680ad84f2) (w 0x50407b8c0901a9 0x118c0c687d714ba 0x105c5e787d90f96 0x31dc158810708da))) (q (q (w 0x1f4c44f815f03b2 0x9e439c80310152 0x1f5206ac5c700da 0x17ec018808b17ba) (w 0x22e13c80f70166 0x23dc06c80a3017d 0x2d434d86950c2e 0x352051c37d113a)) (q (w 0x11b420b8bcf0116 0x1b42e3815f020e 0x220c678408b84f2 0x321a06ac89f0216) (w 0x22741f3887100f2 0x9e43eb81d918ee 0x2cc5ca80f280f3 0xac404580d500f2)))))))) (q (q (q (q (q (q (q (w 0x2f3c0af81d918ee 0x41c03687d3113e 0x2a40188279082e 0x1b400d88a080db) (w 0x3f200dc06d1546 0x2a4046840f14fe 0xeea03cc06d1142 0xadc0a087a30d5e)) (q (w 0x2d14515848d1842 0x17b420b87af0646 0x1d4c05487ab0062 0x228403c80b3127a) (w 0x22e036808d0b8e 0x35601882b10145 0x3543d180670651 0x40403c80b30116))) (q (q (w 0x24f4221801b0e6a 0x1eac04685c70ea6 0x6e03688a10152 0x6e00d806d12c9) (w 0x154c036c6db079d 0x964278827d0c12 0x184c14c89b10a2a 0x95c1c3852b0452)) (q (w 0x1824036407984f2 0x335463b406d84f2 0x15440b4806b0fee 0x1ae56c867b09da) (w 0x18140b2800d0171 0x107403983090706 0x20bc035855f0d22 0x199416f82e509b2)))) (q (q (q (w 0x19ec41187e70f26 0xa644d883c715b2 0xe1c1d680f512f2 0x14541d8827904ae) (w 0x19c43ec816f0a56 0x123c26e406b8d02 0x152c035829715de 0x18241d882991362)) (q (w 0x14ac3ec851500da 0x1ae41187930c46 0xa041b28a1b0fed 0x6b44db849300d6) (w 0x1b406e816d0a9e 0x1f9c3c980790c12 0xeb411486131046 0xec413c8257070e))) (q (q (w 0x1f6441a852b0a2a 0xa54059802480d7 0x82c0d387b100f6 0x9e4114865b00d6) (w 0x1f6412b88350a56 0x2cc1a2872a804b 0x4541b9406b8f62 0x3bc01f85e880e7)) (q (w 0x121c4bf8bc306ae 0x2a1a01fc45f0bf2 0xe3a03cc17b0a76 0x84c0fd408b841e) (w 0x3561f884068153 0x3660ba801f03c5 0x30c42cb81490581 0x3be5c682491512))))) (q (q (q (q (w 0x22ca079c1db11fd 0xed45ce410786d2 0x57e2fc8bec8293 0x59610b83f10021) (w 0x1bc41bb82190619 0x98461f80e1078a 0x38628a85330886 0x2d7a0b4c573070d)) (q (w 0x14cc0a4416f8482 0x1c2c60987348293 0x95c058807a82ff 0x636230830c8163) (w 0xc3210cc0c10e65 0xa6c19f4259965a 0x113c21a42618a4a 0xa5e2b7830c8503))) (q (q (w 0x20d214ccb010619 0xb8c0a442b78a56 0x167431982b50cc2 0x276418080e702e2) (w 0x24bc1864149846a 0x116022830c82e3 0x45e2fd8413022d 0xad626d828b05a9)) (q (w 0xa0a160c01b0fb5 0xa4216fc37d0ae6 0x5ca148c4410a32 0xc320b9c1ad0416) (w 0xe4c18642e39246 0x6e60dc830c85cb 0xc320dfc1bf0619 0x15ac18643098ace)))) (q (q (q (w 0xca624b830c8647 0x124a19fc8a30619 0x153c1d043578a9e 0xdce2c3830c86d3) (w 0xc321c1c38d0619 0xe5c186438d8732 0x70e0e1830c8727 0xc320e3c1c70619)) (q (w 0x153c24d41c5838a 0xe665a3830c872f 0xc321d0cb450619 0x153c4c543b19456) (w 0xd261a4830c876b 0xc321e2cacf0619 0x220c18643c795a6 0xfce367830c879f))) (q (q (w 0xc32203c7910619 0x153c343441795b6 0x11862a7899e883b 0xc32177c54f05dd) (w 0x22a41864225844a 0x11ce57f830c88c7 0x29d223ac54f1625 0x1e54186448d8a9e)) (q (w 0x125e59b830c8927 0xc3224dc54f122d 0x29cc18644cb949a 0x136e511830c89a7) (w 0xc3226ec9210619 0x2fdc18644f19296 0x1466597830c8a1b 0xc3228dca4f0619)))))) (q (q (q (q (q (w 0x2a64186451f953a 0x14962a78c008a43 0x832088c54f0221 0x2784186420d8a9e) (w 0x14f62c7830c8a73 0xc32287c54f0a1d 0x324c186454397ce 0x8fe11f830c8a8b)) (q (w 0x295224cc4990619 0x153c15d454b8a9e 0x15362a78cb88577 0x109a2a8ccef0619) (w 0x224418644278a9e 0x8ce119830c8aa7 0xc322abc54f180d 0x3c186455d99e6))) (q (q (w 0x17602e830c801f 0xc3204bc0970619 0x221c18644298852 0x32e065830c8ac3) (w 0x12217cc54f05f1 0x176c18640498a9e 0x15962a78d1e8ac7 0x2e622b3c54f194d)) (q (w 0x153c1a845698a9e 0x1e003830c86a3 0xc322b5ccbb0619 0xcbc18642f185e2) (w 0x246048830c865f 0x28f21ebc54f07ad 0x153c165456d8a9e 0x1062a780408597)))) (q (q (q (w 0xc320f1c54f03c5 0x214186418b8316 0xb1e163830c810b 0xfd225fc4bf0619) (w 0x153c26143f58a9e 0x13462a784d08987 0xc320d1c54f0345 0x65c186447788ee)) (q (w 0x72e2a781ca832f 0xc321dbc3b70619 0xb8418644f589ea 0x9be137830c85c3) (w 0xc32273c4e70619 0x153c06c430d9812 0x3be2a780ee81b3 0x153e5de801b177d))) (q (q (w 0x1eec3c088090365 0xf2c18080ea8367 0x6cc05a80df071e 0x2d62a7823b1506) (w 0x117461983dd13d5 0x100418f80b50a7a 0x277c1bb856d0d26 0x54c011814b07c6)) (q (w 0x4fc00182310282 0x14c07d80ff0166 0x150424e85f30a52 0x2d65c880d10a76) (w 0xc0406f86bf09e5 0x52e0188baf177a 0x15c40a582230e55 0x144c0b6824509e2))))) (q (q (q (q (w 0xf74021833b0332 0x100423d89eb063e 0xc6c29480b307ce 0x117400783770a76) (w 0x120a5c5f30a82 0x13941ba83dd02d6 0x1204162801d0456 0x11740a583e30852)) (q (w 0x1ab41b4800f0a7a 0x12742f9813f0006 0x2e4406885410a7e 0x3ec0878693016a) (w 0x44395401d80a6 0xf9c238831f175a 0x3fc00e83e114ee 0x43c34985f30a52))) (q (q (w 0x3ba00ec05301f6 0x7c12082451206 0x2e4400e83b11762 0x7605a853b0be6) (w 0x9c05385bd045d 0x76c12281111706 0x2e4410283b11762 0x1a4c05a853f0be6)) (q (w 0x9e00e805301f6 0xc62053c6ad06d1 0x11ec18f82bb0676 0xf8453b83e708e2) (w 0x5d40218523014e 0x14a409f80030332 0x150418d853f0be6 0x43c34980b50a76)))) (q (q (q (w 0x14c07d80270a9e 0x10e5c880d1003a 0x1cb438f80e10e19 0xe3c49f80eb0e56) (w 0x153c18f84f50d5a 0x3ac5ce871e814f 0x8ec33d838f127e 0x14241f182a9014a)) (q (w 0x10c00780a70802 0x5fc00e80270a9e 0x3fc09f8693021e 0x17cc294805301f6) (w 0x34429d8541093a 0x11f41f1400f9722 0x3c2fa80fb0046 0x3c02981a100a6))) (q (q (w 0x762478424801f 0x932013c30108a9 0x20da021c4db024a 0x64a052c80f0036) (w 0x29e299801b0886 0xa5c5d1837708cd 0xc0429980b3121e 0x277435089110efa)) (q (w 0x49c09480d1160a 0x3c097812d0262 0x2c142ab40b5819a 0x3c06680b501a2) (w 0x2fb42fb8be4816b 0x30c13b80b50a7e 0x48c09681310252 0x924066800f025e))))))) (q (q (q (q (q (q (w 0x3c0668125024e 0x2d40938086816b 0x13240cd4087801e 0x275c4ee839707ca) (w 0x72c59c89051236 0x2d436181ed049e 0x24a070c087001e 0x1d1a077c0b51236)) (q (w 0x84410788350812 0x72c07080ef071e 0x2ac4361824f04a2 0x3fc05a827b03da) (w 0x3f2070c087120a 0x3840bd80b504d6 0x7a40728a8e81c3 0xe4c0ba808317da))) (q (q (w 0x5c40e3804509b6 0x21c48d890501c2 0x17c59c4045816a 0x17ec683405f832a) (w 0x14c41c782110107 0x92c0c88251099a 0xe4c0408357049e 0xf82070c4eb04f6)) (q (w 0x246c2fa80e113ee 0x11402f890501fe 0x3c05a808701fa 0x844049838e81c3) (w 0x17d404184eb04f6 0x246c040824b04a2 0x3f402f890501fe 0xb52040c00f016a)))) (q (q (q (w 0x16d468382110126 0x3f413d83e107ce 0x2d426a84eb1236 0x17c07080810bea) (w 0x3c04380fd008a 0x243c3ba4045816a 0x2ea405a82fc80bf 0x3c022805f01fa)) (q (w 0xe545b5400f816a 0x75c3844045819e 0x2065c8812280bf 0x20e329863d18a5) (w 0x21e11e848f18f9 0x1ecc06e801b0f49 0x9e416087cc816b 0x1d9c13a876481c3))) (q (q (w 0x1f5413a87d281cb 0x44626b8bfe81df 0x118209fc13505e9 0xc7a0a5c431075e) (w 0x3145f7416b821a 0x1f419141938212 0xddc18441b380fe 0x60e8800083af)) (q (w 0xa9a03cc32900f1 0x95465041d188b6 0x1d9c3ea80bb082a 0x51c0fb41e9901e) (w 0x4043b1414783f2 0x40439a41f98e86 0x3fc032804f09f6 0x7e404782f71786))))) (q (q (q (q (w 0x115c0fc88df0032 0xc5c07b406588be 0x744208802b03f3 0x19407f8c65026e) (w 0x2aa015c4570bf2 0x74420888bf05e6 0x17e40158457027a 0x7e2015c0ff00ca)) (q (w 0x104445f82f30272 0x3fc015813b03a2 0xae22b85f900ca 0x2ae24b855d0a71) (w 0x1134155816f14cd 0xb9420089eb0732 0x2ac28d849304b2 0x154419c40ab8f7e))) (q (q (w 0xb943df83e5059e 0x33c3ba40ab8156 0x2fcc17284350156 0x7da055c51b0f7e) (w 0x974143816d15a2 0x193411a8641136e 0x2cc20b7c1ad01ea 0xd5a0e8c29f0956)) (q (w 0x91449941f782f6 0x4a45bf41f991fe 0x74625481d08447 0xd0a0cec0530339) (w 0x10ec22787a50602 0x17d43d68261076a 0xaa42fc8b210312 0x59c3d8856707e2)))) (q (q (q (w 0x6c43d4821f02a2 0x42c39a808d0f46 0x33457b422b81ba 0x8ac1c88c3112d6) (w 0x1ea4624808d0f52 0x1df20afc15f011a 0x24441a786a10602 0x1df2115c0b3019a)) (q (w 0x33411586a106ce 0x92629f89808463 0x2db212cc53f0341 0x7dc124405980b2) (w 0x16602c8b050752 0x66c0bd835716fd 0x7de02980590a7e 0x8c412381bb1725))) (q (q (w 0x14c1bd854f1876 0x6ee0aa8c770322 0x153c63b82310d85 0x2c5a118c1dd0c6a) (w 0x6ec13182311916 0x5540c881d11866 0x14fc02981f7029a 0x68202cc15f00b2)) (q (w 0x16602c853f068e 0x6c419e80d30ad1 0x57c02c80b501a2 0x2c7c010812881a7) (w 0x5444da816716fa 0x312407e896b0722 0x34c04685370f52 0x57c02c80b501a2)))))) (q (q (q (q (q (w 0x33e0678778811b 0x7fc02d85cb0711 0xc72069c1ad06fa 0x113c224414d8a56) (w 0x107419b8d0082a3 0x1454043415f8566 0x544068815e810f 0xc419e82a50546)) (q (w 0xffc60c84af0a42 0x9e43e884ad0952 0x4f409b8ba30722 0x2cc05141518276) (w 0x178421d825100e2 0x17e422480af00ca 0x6c1be83011052 0x77c3a181511016))) (q (q (w 0x319c301881d0562 0x148434e8c1907fe 0xc45d183910fa2 0x12bc14f84a904f2) (w 0x4f409b84ad0956 0x304c391401b8276 0xf8200dc01b01ba 0x6c1cf40658806)) (q (w 0x28e54180de80e3 0x1f4a057c5f90579 0x2c1406e413789c6 0x10ca09dc33d0062) (w 0x37209ec33d0062 0x54619e8031151a 0xa9a0afc1ad12f5 0x6c46e41678036)))) (q (q (q (w 0x6ee00d88de8363 0x21f20e8c01b13d5 0x6c54241df8036 0x8c600d83c483ef) (w 0x872002c01b0009 0x6c064421d8036 0x91e00d88ba8193 0x6da124c01b1785)) (q (w 0x6c62141b78036 0x9ae00d89be84c3 0x154213ac01b18bd 0x6c02e42778036) (w 0xa7e00d8a0280bb 0x23a003c01b000d 0x6c1a9408f8036 0xa9600d82f08547))) (q (q (w 0x98a153c01b06d9 0x6c5f842638036 0xb1600d839a8583 0x101216ac01b1865) (w 0x6c16542f18036 0x10600d80408597 0x63a179c01b06b9 0x6c11c418f8036)) (q (w 0x1ce00d80728473 0xfa17ac01b097d 0x6c08b403f8036 0x11600d8044822f) (w 0x2ff20c9c01b0325 0x26c054401b8036 0xe3c1d681d48153 0x7562958387029a))))) (q (q (q (q (w 0x4e410d82610409 0x1c64609879e85ef 0x2abc16a8be485fb 0x5ec11f853d1422) (w 0x1e6194853f00f2 0x872083c10703a1 0xfe40ef421d88a6 0x8fe0aa825883bf)) (q (w 0x96617b814f04e9 0xc5e0c681570169 0xc5c18cc5f90311 0xca45f6815a862f) (w 0xf8a18dc3170a6e 0x14dc194831b0976 0x309c0c8835e863b 0x132c112831503e6))) (q (q (w 0x13a45e9829b053a 0xf1c0b185fb0bf2 0x14dc194815b031a 0x56e18d831d062e) (w 0x14320b1c29b0995 0x5f40e281390632 0x1c0c1f1826f0246 0x55418b83290a6e)) (q (w 0xc6e575818d02b6 0xc7620381c50245 0x19b411281f30be9 0x12641fd831505ea) (w 0xc74575831b05c6 0x14dc0c6831702b6 0xafc18a415b8652 0x14dc1fd849902ce)))) (q (q (q (w 0x2f920f9c15b0652 0x14dc29381330d62 0x14dc1fd82e30652 0xbd6575832902b6) (w 0x149c0cf81331791 0xbd40e2831506aa 0x14dc1fd849905c6 0x7cc203829d02b6)) (q (w 0x7ce18c8aeb0652 0xb4a171caab06f1 0xc3c0b342f587b6 0x16bc28c42bf857e) (w 0xbd41848231160e 0xbd618c815b0652 0xbd617a85fb0901 0x143416783930261))) (q (q (w 0xbd4118868b05a6 0xafc32282990536 0x56c194853705c6 0xd8214cc4170632) (w 0x2f2c0be82750036 0x2bc2fd81c5037e 0xb341a58481067e 0x101c1f9864506aa)) (q (w 0xa6414e82a10926 0x56c1948537082e 0xa84265401b83e6 0x7cc00d84ff0632) (w 0xb3c1c98124815f 0xcc417a823105a6 0xc640ad8167066a 0x5f605781f30036))))))))) (q (q (q (q (q (q (q (q (w 0x6c27f831902c5 0x64405a416383e6 0x58c0be82f30632 0x7cc00d84ff0a6e) (w 0x13842cd4191815e 0xa945f241bf826a 0x64411284cd037e 0x2bc0b1817d0592)) (q (w 0x7cc18c801b030e 0x6e29b832902b6 0x1052057c14f0009 0xe74197414f8202) (w 0x15943bc415b8316 0x123c25e8141171e 0x2f743ea833902b6 0x17dc45085ed01ee))) (q (q (w 0x76463b82b10962 0xc413d82790f6a 0xac405c868910de 0x9e43da81d918ee) (w 0x13205cc03104f6 0xce419787cd0602 0x10ec1ce844f0faa 0xf9c24280f717ba)) (q (w 0x31dc45080310172 0x9ec13c87b503b2 0x106a026c4b10bee 0x1f345c783c90282) (w 0x56c0678779041a 0x1f5419c804700a6 0x3dc5ee80fb0166 0xac425885f71142)))) (q (q (q (w 0x9e43da81d918ee 0x136026803104f6 0x2e6450853f04fd 0x177405c804d0fa5) (w 0x6dc35b404d84f2 0x228402681390436 0x13613d82790f6a 0x9e407b89bb019d)) (q (w 0x21c43e540b99142 0x1de403b81d907ce 0x1ed407b80fb00a6 0x1de13c88a104f6) (w 0xac444e8c0b0405 0x17d424e855c82b7 0x1f4c2fc807702b6 0x14c3bc807d11fe))) (q (q (w 0x3dc05980fb008e 0x76463b88a10062 0x3843e6827b0f6a 0x13403bc2790172) (w 0x13605680b901c2 0x228413d87b5152e 0x2b403b407d84f2 0x13413d87b5043e)) (q (w 0x336a026c07d04f2 0x1de100804d0382 0x8141d084271771 0x764610800f12a2) (w 0x242c026407d809a 0x1534664850e815b 0x5e4508851d0be6 0x9a41be86770f5a))))) (q (q (q (q (w 0x69405680b50f4a 0x250c1008aa504c2 0x1e8c02680310282 0x1dc1cb87ab00fa) (w 0x147c026407d840a 0x1dc026840f00fa 0x203bc04d039a 0x15640068035012a)) (q (w 0x61421280bf1952 0x231c4d888f7045a 0xc0424786970d2a 0x1ccc350822b06fa) (w 0x17b413c89110232 0x134066827b067a 0x617e80310562 0x6142ac80350989))) (q (q (w 0xc0424784251952 0xac413d85ed04f2 0x3617e837d0062 0x7c41a8015015d) (w 0x19c02680a519ce 0x561f380770216 0x231c4d8822d0019 0xd3c08d86970d2a)) (q (w 0xc415883010836 0x2ae45eb400d86fa 0x1bfc16c8c1305a2 0x25444e8865087e) (w 0x1e343a38767002a 0x2cc033800d1036 0x400582b10186 0x344258839713ba)))) (q (q (q (w 0x42c018833d009a 0x304c393400180ee 0x1a1449380df0602 0x2cc1be800106d6) (w 0x344258839713ba 0x6018833d009a 0x3440008c130e3d 0x70c1a64001809a)) (q (w 0x2972000c04d0002 0x25c62a87b107e2 0xec413781410672 0xc415884b100ce) (w 0x2d403b810b0e6a 0xbdc057400d809a 0x17e41518712802b 0xac444e843b1642))) (q (q (w 0x543d8407d8062 0x1cd402683f1003e 0x3403e80770216 0x44a180b50f4a) (w 0x13406680d10166 0x2d400f808c8003 0x34403b80670f56 0x12e2006c001009a)) (q (w 0x56026805303f2 0xcf409481a30ca1 0x33403b80670062 0x40068015009a) (w 0xd340ac87aa801b 0x70c13781290762 0x1dc0338001001a 0x602680cd01a2)))))) (q (q (q (q (q (w 0x43d1842d1185 0x1dc033804d019a 0x492006cb910003 0x56026800d163e) (w 0x7e0008a5101ed 0x93c0264015802a 0x54675824e8063 0x7c0068001009a)) (q (w 0x7f400682ea802b 0x40268077002a 0x134030824a801b 0x540fe81610002) (w 0xbc200fc00d00ee 0x7c05a8a810306 0x540fe800d0062 0x15402680770002))) (q (q (w 0xcc13889748003 0x1bfc2ca80b701be 0xbf41be83ed07d2 0xd6c347400d8002) (w 0x1bfc1fb818501be 0xeec3c4401585fa 0x22a00fc11b0242 0x20c20a40318002)) (q (w 0x2e6a026c20f0067 0x2bec19183b70bf2 0x15841e781c5010a 0x83c0a740558726) (w 0x121422c8aaa80c3 0x116c24340678912 0x7ea03bc5f90582 0x4146407d8002)))) (q (q (q (w 0x2160008a7c8107 0x7aa045c0010379 0x40f840958002 0x2960008226812f) (w 0x8d2056c0010451 0x407a40af8002 0x2de000823a816b 0x28e205cc0010479)) (q (w 0xbf436e40bf8002 0x3d617e860a81c3 0x17f2085c2fd0efd 0xbf4433411985fa) (w 0x266000809882b3 0x261a06ec00101b9 0x4141415b8002 0x5e6000829282c7))) (q (q (w 0xb0a0bec0010575 0xbf431541838002 0x460008010830b 0xc2a02dc00100b5) (w 0xbf417641878002 0x64600082e88317 0xd920d1c001070d 0x407341b785fa)) (q (w 0x6f600083be81cf 0xe3a0dfc0010889 0x423241c18002 0x73600084e2838b) (w 0xb6a0ecc00107e9 0x40b241eb8002 0x7c6000829082cb 0x52617e80010291))))) (q (q (q (q (w 0xb7a0f9c2fd11a1 0x40b441f98002 0x7ee00082b482d3 0x32c2072c00101c9) (w 0x404341fd8002 0x8060008384810f 0x5ba101c00106fd 0x40a6416f8002)) (q (w 0x3be00080ee829b 0x4da0a3c001028d 0x406941378002 0x2a600080a881a7) (w 0xe2a0eac00103a9 0x1e404940018002 0x14b404340799082 0x4462958110810f))) (q (q (w 0x162102c53f09ed 0x24cc06e4059801e 0x86e65f8082841b 0x144210fc0ad0cb6) (w 0x89646b812918fe 0x42a113c52f0ff1 0x5ec06e410b8232 0x73e0e780dc82f7)) (q (w 0x702114c15301b9 0x1554267422b84a2 0x26c0e28095016e 0x14ac41b41c58426) (w 0x8d65ee80dc8463 0x37211dc3010ff1 0x9f4396423d8342 0x8bc5c2816d0e2e)))) (q (q (q (w 0x5de29d817684c3 0x5dc0028ab704c1 0x69442081530a76 0x2a9410385f90372) (w 0x14ec2fa818d1622 0x15c025802102a6 0x140a9849a800b 0x54c29d89130006)) (q (w 0x37429d81530342 0x11bc2b881d68007 0xc1450e400590be 0x1fdc109873a8043) (w 0x15e08c86008097 0x46626f83130449 0x3720a9c52f0ef9 0x14fc06e4177881a))) (q (q (w 0xac41ef80b6831b 0x14bc02441a18a6a 0x75e259855a8373 0x7f2079c0f31679) (w 0xc8a109c9b71172 0x13f20edc1e703b6 0x14320bcc1790886 0x3ea0f3c129024e)) (q (w 0x14c06e426181fe 0x3ea134c26100a7 0x2a5406e426f80a6 0x404004817f04e3) (w 0x9a456b80c50cfe 0x7fa13ac0ff124a 0x2e4c06e427988da 0x226060808884f7))))))) (q (q (q (q (q (q (w 0x9a400480ff173d 0x1944f880f684d3 0x9d407f82690032 0x9fe60980dc84fb) (w 0x9f2027c04f01b9 0x9441e427d84fe 0x7fc1438202804b 0x6660cc80dc8407)) (q (w 0x142a141c53b01b9 0x107c06e42878bf6 0x3e00780dc851b 0x4c40f3427d84fa) (w 0x28e18080a283cf 0x39a0efc1df07c5 0x37201cc0390076 0x17406e403b82ea))) (q (q (w 0x5d629787f680bb 0x372148c2570061 0x95c0ad4293909a 0x5560aa80dc82b7) (w 0x372102c20501b9 0x194c0c3419f833e 0x3ce07980dc8533 0x2ba0c8c09b0321)) (q (w 0xf5406e42a391ee 0x5ce1428172854b 0xa162b881a503b1 0x25c329817300f5) (w 0x40a15ac0b50c9a 0x95c0ea41038c32 0x1dcc3da87c303ab 0x189c0a342bb8f7a)))) (q (q (q (w 0xafe12a8212828f 0x41a160c217029d 0x622083c66d0592 0x8fc06e418998f2) (w 0x3741948188847f 0x14bc15a41898126 0xb0e41187c5107a 0x372164c253028d)) (q (w 0xb240fe42cd97c2 0xb3e2fc82348593 0xa7e14f83c10d65 0x8941b789e70e25) (w 0x466189829f0232 0x17e4112cbed01b9 0xb2c4fe8422853f 0xa62165c44f0bf2))) (q (q (w 0x5a43e34299812e 0x1f6a169c1fd05a3 0xb6e3ec87d502d2 0xb2216fc2110049) (w 0x1e243e081ad0422 0x190404b8653102e 0x5c0a242c9815e 0xfe08a803e802f)) (q (w 0x44430d8017154d 0x1d043988745091e 0xf4464640178e8e 0x1c403981150492) (w 0x1bd2039c45f0bf2 0xf9c00841158656 0x516038831e8023 0xb8e25384a50b9d))))) (q (q (q (q (w 0x7ea16ac1db05a9 0x7ee13e8c7707da 0xba610a857f1451 0xbae40d82b5106d) (w 0x2f4176c377135d 0xaac2ef40bd87c2 0x157c2b883770dea 0xab43cb42ab8ab6)) (q (w 0xab608e81210f1a 0x204a178ca350fed 0xbce2ad88150ae6 0x1ce202fc44300bd) (w 0x28ec1ba41c5838a 0xbc44ce42f5890e 0x12e3f887f70096 0x1f4c3e6836b0f91))) (q (q (w 0xa8e68782a305ef 0xbe04f802f1839 0xbce0d68c1d05e5 0x1fc43fb89c516ed) (w 0x13740e4832e85fb 0x3c6078876a8393 0x157c1bb843901cd 0x169a073c0af045a)) (q (w 0x6b42b98b6103ae 0x20d406a874683af 0x24944dd82bc860b 0xa440943098a76) (w 0x32014c7d9107a 0x264158809d013e 0x19ec3e687c905ee 0xbde05b8a8315b2)))) (q (q (q (w 0x20bc49a815f1061 0x7143ec415f8fa6 0xc2e63b81c58f96 0x2b1a187c12908d5) (w 0x1aa4070808b03de 0x7e40f880010572 0x1f6c3ec87cd0ae6 0x372000c0b715b2)) (q (w 0x66c06e408b82ae 0x55e0ca80dc81c3 0x3720cac49d01b9 0xabc06e419b9366) (w 0x7c65a580dc83df 0x3720fcca5301b9 0x277406e42af970a 0xc565c180dc8573))) (q (q (w 0x37218bc6b701b9 0x108406e431b9636 0xc8e62780dc863b 0x372195cc7b01b9) (w 0x98c06e43318832 0xcd646080dc84c7 0x37219bc8ff01b9 0xacc06e433b885e)) (q (w 0xd0e23b80dc8567 0x3721a3c50101b9 0xd1406e434b9686 0x36606c80dc868b) (w 0x3721a6cd0701b9 0x5bc06e40818102 0x6760ce80dc82df 0x37202cc05901b9)))))) (q (q (q (q (q (w 0x1e406e4197832e 0xd4e59e80dc80f3 0x3721aac4d101b9 0x9f463b40dd8612) (w 0x2a644280a88613 0x8f21adc9c30479 0x2b45628b610282 0xd7e082817686bb)) (q (w 0x160a1b0c0b30d79 0x25c0e086df04a6 0x15fc0f943658422 0x24e41b0821286cf) (w 0xd6422f801086d3 0x43406e40118bf2 0xdbe13f871686db 0x1cb41b2804f06b9))) (q (q (w 0x1ec3cb8827181a 0x194c167821106de 0x348a1aec283012e 0x43c67b43759386) (w 0xd761ae884102ee 0xac406a83f11255 0xd7407f80dc81ab 0x3fc0bb40dd859e)) (q (w 0xbda1bdc35d06f3 0x3440a42f78eee 0x12d404e809f0ff2 0x314c5b081d70242) (w 0x25c36f82f705e6 0x2a0c33d80ad158a 0x57c057822d016e 0x2bc0be822d0986)))) (q (q (q (w 0x9f406e837b1082 0x844167835d0612 0x1d3419683668243 0x30e406a83e9094e) (w 0x1b1c10884d70306 0x276400f80970dbe 0x6ca06ac841015e 0xaf461c80f70ae2)) (q (w 0x3520afc28300c6 0x3fc0af804b03f6 0x844167835d0612 0x210404b86df0242) (w 0x110407a40d586f6 0x7ec0ac8623087a 0x20c4406825705d2 0x3543e98789102e))) (q (q (w 0x210404b86df0de2 0xb3c1ae80dd06f6 0x1f6c2b98ccc81ab 0xb1c124872a81bb) (w 0x7343b58251064a 0x17e404b8653082a 0x48613f872a81eb 0x44c1f040d581aa)) (q (w 0x9c439c41138b82 0x1c5c0a0807d0136 0x5660568ac5047a 0x57e25384a10ab5) (w 0x5660ac804f0e2d 0x1af20bec4010225 0x1ec329864710f2 0x2cc0b741b384ae))))) (q (q (q (q (w 0xbe20b7c9c3066a 0x17ec143848505de 0xc40bf41cd8802 0x734084810d08da) (w 0x75e2fd8234839b 0x42403380c904d5 0x324438b40678bf6 0x17ec07f802d0826)) (q (w 0x3560eb80d48193 0x8b40af82b50ff1 0xc2124c1ad015e 0x4243a6826b88da) (w 0x14c11e4271821a 0x114045c30f0116 0x2e7c18740458a6e 0xb0a11ec10904de))) (q (q (w 0x7b412481c10422 0x5d402882268493 0x11b427e824903ca 0x11418c836f047a) (w 0x35429b84eb020e 0x14629b8118808b 0x1254083c07502ed 0x31dc06a853702b2)) (q (w 0x4660f683cd008a 0x2d84129811b028d 0x57c0568ac50382 0x51e0d680af045a) (w 0x184c116815f02e6 0x5660d680ad015e 0x26c07b810d0e75 0x1d6c10980330166)))) (q (q (q (w 0x5d429782110922 0x31dc02881d302e7 0x18c5cf815280a3 0x17e422f81be8427) (w 0x1cec0ad809b044e 0x84c297817505e2 0x4240bb81e506fa 0x56e27584b102b2)) (q (w 0x1cfc3af809b0099 0x1cbc05982be809b 0x31120dfc09b0d7a 0xcc321872f15b2) (w 0xb1402681bf18a6 0x26c3a5404d86d2 0x20f43b582c50066 0x56c0b981b3009a))) (q (q (w 0xce27584b102b2 0xb14659805f1079 0x204c0ba837d06be 0x14401989830422) (w 0x13ac08c81ad02b2 0x11463b80d50962 0x3fc0b7403383da 0x40208358808b)) (q (w 0x12c427581d30616 0x12543e7830904fa 0x35401980ff02ee 0x1c40678000809b) (w 0xb40318717068a 0x13ac3e78495009a 0x3fc0bb83090962 0xc3a000c0d50066)))))))) (q (q (q (q (q (q (q (w 0x14dc56b826f0182 0x95427e404d81fe 0x6b456b80b3052a 0x17e059834480a3) (w 0xcc06a804d00a1 0x9fc64c404d8002 0x1462fc845f07a2 0x1440dc825b0915)) (q (w 0x5d410981d303ca 0x54c27f819c80a3 0x1214153848d0296 0x14dc2fc844f07a2) (w 0x122a060c47502ee 0x30427e836d0202 0x30607f817704fa 0x104038802b0815))) (q (q (w 0x9fc00c40418bf2 0x89c07684fc8203 0xdf408080410372 0x13402880c103ca) (w 0x3fc06a81770002 0x6019830904fa 0x4140318b9f0f31 0x18c28380f68067)) (q (w 0x9bc10c404d820a 0x6a028c09b01ee 0x8d4102830f09ce 0x406a83290a6e) (w 0x6e1a287168003 0xa5a033c0670191 0x17ec11240c1871a 0x606a80010193)))) (q (q (q (w 0x18c206ac29d0439 0xd8412e40ed8416 0x4657813d02da 0x466164882e820b) (w 0x50c037825300ad 0x2d8462981c10236 0x6b40af80ad158a 0x8402bc0af045a)) (q (w 0x2cc062827880df 0x403a82ca818b 0x46e12f863080eb 0xf408d80ed026d) (w 0x1d43ed80870d22 0x1f3c3e982e70faa 0x465780b50d76 0x1d1c030876680eb))) (q (q (w 0x51c107874480c3 0x4340848061091e 0xb2c22785f90556 0x2bc11680970ca6) (w 0x1d40d68001195e 0x32bc06286bc80c3 0x3b603080750002 0x1aec17e82df00dd)) (q (w 0x8b4247855f016a 0x6b40008caf015e 0xbac5a8872480df 0x6b407680c5068a) (w 0x32bc03080af045a 0x38a030c0750002 0xe040a480350a92 0x19ec2af855b074e))))) (q (q (q (q (w 0x74057822d016e 0x1aec18084ef0a2e 0xe940db4075816a 0xd45e280df01c6) (w 0x6a431886090072 0x1f2400e830100ea 0x2dc541867b020e 0x1f3c3bb80b50d76)) (q (w 0x1f343ea82e70fa6 0xd60008caf00c2 0x94401f4039820a 0x1b4c0e081e90e4e) (w 0x8240f4403f8002 0x4200811306b2 0xb640dd40758bf2 0xeac3a3801508fe))) (q (q (w 0x26c04e809f07ce 0xdac1be8b570132 0x167c03a8c770562 0x1fcc415880f007e) (w 0x2a0c56c867b0f1a 0x8b40d6815f016e 0x560008caf015e 0x23c03b837103a1)) (q (w 0x84147403f821e 0x60c02b814305ba 0x16141088111154e 0x180409586210db2) (w 0x57c05a86bb13b2 0x2bc116848f0abe 0x1dea03ac253035a 0x1de08e8781003a)))) (q (q (q (w 0x194c0fe806b03fd 0xe8c1eb406b812e 0x1ac03a83c31952 0x27640f6811900ee) (w 0x2d435d80af045a 0x1d60d68001195e 0x82424f84d51191 0x841588057096e)) (q (w 0x29dc63b83d71952 0x157c2ad83770ae2 0x2bc11689d9091e 0x860d680b50d76) (w 0x11fc49a843b017d 0x5f43a28c770826 0x1fc44068209041e 0x5403a8021028e))) (q (q (w 0x6b465780af045a 0xd401c85f90b8e 0x46200ac00100c2 0x465781ed00de) (w 0x1c9402f80d280af 0x8463b8831101a 0xbac02b85fb039a 0x32bc00a80610072)) (q (w 0x71200ac0350002 0x9f407f80670362 0x861fe80450612 0xac465481f501dd) (w 0x1f543e682a30f92 0x1c7a01ac0010fa6 0x9840278039898e 0x8401a81ad008b)))))) (q (q (q (q (q (w 0x32bc057822d0596 0x5418480ff0002 0x1f641e680dc8043 0x45c11c802c80af) (w 0x15c03380350e2e 0x8b404b86df03da 0x3fc0008caf015e 0xb601080150612)) (q (w 0xb401ac0c515ad 0x465780150042 0xc2401681ad008a 0x32bc057822d002a) (w 0x1343b540158002 0x844035898304aa 0xba010c4b1028e 0xd3c01e809d09da))) (q (q (w 0x2dc541825d0406 0xc241be8d0d183a 0x1c7c27c80af045a 0xbe14f8014805b) (w 0x541b780c90041 0x6cc06482de8043 0x84049823107b2 0x8601780150002)) (q (w 0xb6a01ec2390e59 0xbc00080210512 0xb2022c0150192 0x13c00a84b1006a) (w 0xbc022802104c2 0xb60bb8092802b 0x401080ff002a 0x7240ee8310802b)))) (q (q (q (w 0x5400081ed09ba 0x840ca85f48043 0x135c1b2402f8bee 0x1c94390870f006b) (w 0x209c6068364808b 0x5416f802500f6 0x32bc04b8653055a 0x22026c36f0002)) (q (w 0x4340318071124a 0xccc044869e809f 0x171c03881f7008a 0xd64192845f021a) (w 0x4340318225195e 0x41b780150bf2 0x11444c821e80af 0x171c02b807103da))) (q (q (w 0x17e41b78225195e 0x20ba022c001002a 0x1d3c01a405781ea 0x15c008893b0ec2) (w 0x11418f81c1082a 0x89465780970ca6 0x17e400a85c706de 0xce2008c1ed0002)) (q (w 0x40088021053e 0x70411e846c8023 0x4416f804d031a 0x270c34940218002) (w 0xc1405485aa806b 0x14ac63b8ce70e8e 0x18f447c8853006a 0x11a412386530cae))))) (q (q (q (q (w 0x24c11882b71386 0x1340c682df0042 0x86000801106de 0xb8c3a3873103a9) (w 0xda01ac2570522 0xcc23681c10412 0x43423f843b0162 0x1bc432985fb0826)) (q (w 0x1bc401a4037812e 0xf41354035812e 0xdc01a82710e9a 0x167c000801106de) (w 0x2c42008c0150042 0x4601080110a52 0x8603880730201 0xc2439281bd0e35))) (q (q (w 0x22fc0dd8486806b 0x1c7c393803506c6 0x17e411280ff009e 0x326422f83d2806f) (w 0x17e413e80ff0032 0xd240108037007b 0x400a8177005e 0x1c9a010c01101fe)) (q (w 0x40c311402f84fe 0xcc12b82e305d2 0x28437886df01ae 0x7ec22381f28067) (w 0xba417183ad0e1a 0x11b4396814d0346 0xab4017827f0066 0x1bc436f802506de)))) (q (q (q (w 0x40108011012e 0xb6421d818a805f 0xce5178c9905ea 0xcc0f58b9f04f5) (w 0x504396825705c6 0x641ba805100fa 0x9f407f802f04fe 0x941b782ad05be)) (q (w 0x2b456280970de2 0x401080110612 0x4407f8001005a 0x95c0a68726804b) (w 0x104c242843b0e5a 0x1b2016c5fb01fe 0x1c9c04a8515034e 0x1bc412b82e3055a))) (q (q (w 0x1cb4028828b012e 0xdbc13f802d0032 0x54012859f01fe 0x401080110612) (w 0x601285fb1102 0x722008c5fb18d5 0xd438f401583c2 0x9600083068043)) (q (w 0x270c1fe8d1303e1 0xbe15080d4805b 0xcc2019c15506b5 0xff4588403585ae) (w 0x13f41608028806f 0x2a0c378817f0356 0x2dc04b865b0c26 0x348c001802d015a))))))) (q (q (q (q (q (w 0x270c349827f0e2e 0xdc13f8cf7004a 0x27e40b082d4808b 0x79c18d830d00fe) (w 0x1a4c02281ab1622 0x9400189c30d7a 0xb04395404587fa 0x1c5c0a082a901ca)) (q (w 0xfc0bf835b03be 0x2b432d837507fa 0x11465789c3006e 0x349c016831d058a) (w 0x5a01fc045004a 0xa410a82170d26 0xfc23684fd0382 0x184c54186f113b2))) (q (q (w 0x2b405b8097015e 0x270c1ba802d006e 0x946938caf0002 0xff401a4017808a) (w 0xc7402a813a8053 0x946938017005a 0xb3200bc379008a 0xcc012402d86ae)) (q (w 0x158a00bc01707fa 0x42019c38d0aa6 0x341404040118442 0x126c0aa855701b6) (w 0xc5201ac01706aa 0xfe4fc822f0302 0x8fc19b8053024d 0x5c06d8034808b)))) (q (q (q (w 0x1360b2870a806b 0x13e2fc844f031e 0xdb427e82c10e15 0x48402782730ca6) (w 0x1c5c63b847503a6 0x5c4208025006a 0x434026872a809f 0x21042fc844f0596)) (q (w 0x1fe466380a4809b 0x21bc26b84830092 0x1c94393872b0172 0x5c420804f009a) (w 0x9fc012803518ee 0x1c5c0a7870c8093 0x574104850302fe 0x9fc2ab8d1100fe))) (q (q (w 0x196c01283551652 0x5c4208049015a 0x340348008809b 0xdac04c83b90026) (w 0xc38d871f0562 0x2dc5418ad9118e 0x2e443784d7108e 0x4e00b871a801b)) (q (w 0x3400984830e4d 0x1cac05c886f002e 0x130c13f872504fe 0x2bc116804d18ee) (w 0x9400b88410092 0xf8417686f4801b 0x2f414d848105de 0x2bc11685fb0802))))) (q (q (w 0x2c43e340499082 0x194c378843b089e 0x1ed41d982730092 0x42008035046a) (w 0x342fd80171082 0x1594067801a806b 0xac411a80ef0282 0x5c00087b50f92)) (q (w 0x16cc292401b8bf6 0xc9c0d08481008e 0xbc230835105f6 0x8d409f844f04da) (w 0x5c2fd81d318ee 0x5f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,15772082311),(2,7627032830268672713271571842261071),(3,8043744285425212391538),(4,9799073926),(6,1117019163908268064),(7,1761467),(8,136901479891097),(9,12483428430),(10,5192923331458677221175762947039346),(11,1695930),(12,85772108693537),(13,616563660879258855121615511610),(14,109412029908202684592807978),(15,13208904645169312817187),(16,69521278336078010166935585),(18,1523894),(19,7343088965789655503642497999257626),(20,70730646931632093517693062),(21,139103053152289),(22,9150657045929615876211),(23,42041886256207888402461522239259729999),(24,495428948050837529),(25,9298276026266007265394),(26,8486488680434771058720),(27,2040015),(28,916146359718112997029788180530),(29,12550774955),(30,9335169507264520388641),(31,74962034730104752499261582),(32,1139539908609597473),(33,846779544618713202),(34,15503646866),(37,931005871429852172731328086071),(41,1171591),(44,127006143774835),(45,4243246583495850123290),(46,846779545558401138),(49,10738671751),(50,14430126233),(60,927844339790266479),(65,175925887434784),(66,1441220603993653277),(67,563013182521401386),(69,136355415646354),(70,1040449174217523315),(72,102816619053134),(73,15705161839),(75,3383406),(81,15827788350436206567450),(83,4612167953620597448730),(85,986406528108871734),(86,3539054),(87,3440750),(91,3506286),(92,3473518),(96,1017933924255555698),(99,1540279456911474710),(100,2040039),(101,4612199489264155058205),(108,139100771688563),(112,15973302438),(115,542264285094298315371699388458),(116,1532061),(117,1135020366264647741),(120,931005868699490840600908587036),(121,15503646901),(128,10470228001),(133,247613398103517339262421909510),(138,77380587606846181125882059),(144,2031736),(145,11208376454),(146,11476811910),(147,12013682822),(148,15234908294),(150,11342594182),(151,11611029638),(152,12147900550),(157,13892731014),(158,1695914),(162,1139547057381580857),(168,13892927630),(170,15503646887),(171,16040419471),(174,1286291),(177,522480786076352594),(179,14228750536),(180,563016481593188412),(181,136351656976441),(184,842266599142613106),(187,1695904),(188,47152719195987749414592572),(189,15772115115),(194,34714700491650171694367256432004220684634662649885),(195,1441278886632980512),(196,9150625505335839703151),(198,1958119),(200,3800425643785434095641),(201,17181663389),(202,1958115),(203,127005875134578),(204,11409866894),(205,130854568697998),(206,130857387245703),(207,15973302414),(218,2097359),(224,60477166518304),(225,102816619585650),(227,102816350888050),(229,950359589014364275),(231,15772115086),(233,1794205),(235,2040043),(236,579425459663488706753776508978),(237,115461137539186),(241,9334894774494520754291),(243,1135043455338201202),(247,1022419931227078791),(252,15973302418),(254,1441218405239021600),(256,495443793270063126),(258,136354945843335),(262,127005875323022),(269,11807033199946923212832),(271,9150404794864338698272),(273,71939609626716070804078726),(274,2097383),(276,12282290311),(277,103911231258656),(278,3449203),(281,1017933924591100018),(282,2097387),(283,1860019635412680746),(285,9298086822849754652747),(300,9187320822454533054599),(305,1071960627713736861),(307,7018293144695921571928420030791706),(308,10537271329),(311,1310855),(314,1794081),(315,129207314866290),(317,1196175),(319,145),(320,139102919475354),(321,1958123),(322,606661349896767947546460799063),(326,129205167079578),(329,129205234262170),(330,495428948319420442),(332,1040432126618992672),(335,2072807),(338,129207784521915),(343,130854300237993),(345,14698373255),(348,1058470171877425339),(349,579412160151347907671460593696),(350,1135037963752849542),(357,1139539363283337331),(360,76169041795563252294844470),(361,792357794184438939187734347808),(368,76473745587108477003858034),(370,120410953375858),(376,9150512885652033036366),(383,6774904233079321851655148395945998),(386,846825948905777046959218540599),(387,1490998),(391,1117023564974932102),(395,12349530258),(398,8634112174271495790726),(399,136351656902713),(401,1071977120388169883),(405,10738679953),(407,1139547610090717298),(408,1053962173465280654),(411,15503646898),(412,15705358563),(413,11409891463),(415,102816350781554),(417,1058448727105126514),(418,1261713),(419,141299795026055),(420,139103926132850),(421,13892894855),(422,16644169848),(423,12765664862997775466522),(425,15503655095),(426,102266863411315),(427,15705333875),(438,138554237477017),(441,139104933027954),(449,120410819158130),(459,15436898419),(460,9298276030116244635762),(465,7261716727097430492021553269260367),(478,931005871429888218025383362614),(485,9298212941231439978587),(510,1958095),(517,140752254075033),(522,1441184320109936669),(552,1445722004530806822),(561,986399381619105906),(566,138550948626493),(569,633901772789723081363873284210),(572,846820506821127387566534443087),(575,136903963377817),(586,113262180819002),(591,981868287690743863),(593,7261672134656105975044072605933647),(604,1884262),(608,1135033560404377661),(609,1666451723256750181),(617,1121520564580032626),(622,1139547610090455154),(627,9482743470853809397874),(634,9298276030116445962354),(638,1277980),(641,1261721),(642,9298230999068712607914),(664,128658297176175),(673,1139547609687883890),(674,8338910223695174844530),(677,6936818044912748806259),(686,124255217016946),(690,837770147146031219),(692,70730241085243671794827379),(693,76473745587107379573063794),(786,2072814),(808,126453636186214),(813,3547457),(817,8781686127410928017613),(829,3514703),(841,1253518),(848,128652659441770),(862,1695898),(865,102816485294234),(873,1117021357562339383),(921,83572682702872),(958,113259496652878),(1056,15436726383),(1070,13892706439),(1079,3481959),(1083,12281389107),(1101,140752253616209),(1109,9298001285247925452954),(1121,117657543163990),(1157,14698373262),(1159,12282118278),(1160,102814740168794),(1170,14698152083),(1183,1135035759427665981),(1192,102816686727315),(1197,846779546565034131),(1213,13651153631026661179442),(1240,3481963),(1249,1695887),(1261,1035946125889749135),(1324,12550611091),(1345,3514715),(1348,134702725243050),(1351,1157529020164047004),(1364,1396146674501828630),(1365,14228791503),(1366,8781587041621183152263),(1378,3547447),(1387,1261601),(1388,3514711),(1414,14698045582),(1416,2040046),(1460,13872514559911175979064),(1478,9445872510601138765996),(1479,100616455323795),(1493,1053962723422486682),(1514,9150269687976640061527),(1537,9298194954321929101383),(1549,1117021365884239977),(1579,810742502202212376),(1580,1187975),(1595,1753174),(1600,71939609680763667063554191),(1623,15705358447),(1640,8486470663288825249975),(1653,102816619585670),(1669,1116995522328051832),(1681,1286286),(1683,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1cb426c85470309 0x123c25b87210e1a 0xac40e9802f0e4e 0x8d413f8013003e) (w 0x31dc2fd801b004a 0x1bc405c89b110de 0x21040068035012e 0x22006c4b9002e)) (q (w 0x21dc14a400982ba 0x1c3412a80bb082a 0x1c5c04b86530e3e 0x9fc1aa80090037) (w 0x3400b8841004a 0x3622782e08013 0xfa00fc3490ad5 0x33444ed827703b6))) (q (q (w 0x405582e500ca 0xcc0f3402f802e 0xce14180030c4a 0xfc413d86930e15) (w 0x1b7c56c872b000a 0xce404b80b70026 0x9fc63b80171082 0x9401983390466)) (q (w 0x9fc3928009005e 0x13742278014800b 0x167c00082bb0f8e 0x82418b40138bf6) (w 0x64c006846d0382 0x2c440ca82330bf6 0x2c4411a81950026 0x5c42080050bf6)))) (q (q (q (w 0x9bc48740058012 0x1512004c10902ba 0x1400d400d834a 0x9fc01280171082) (w 0x1252002c0250012 0x61c0e08653046e 0x5b411a85f908da 0x4340d2822f055e)) (q (w 0x2e3c104833701e6 0x1594016830f06a6 0x240aa818d002e 0xa62009c025000a) (w 0x4c14f818908da 0x940028009002e 0x4c06480048027 0x4e020803c800b))) (q (q (w 0x2438f81790e55 0x4c396825706da 0x640ae82bc802b 0x210438b8013002a) (w 0x3fc137827f002e 0xa0c0008005060e 0x1c7c06587168027 0x189400484fd0e5a)) (q (w 0xc1c14180130066 0x9fc00b88410002 0x84015889a8027 0x3fc2fc82cb0e4e) (w 0x1c9c0b4872a802b 0x1c5c00a872d04ae 0x243a00ac005002e 0x2400c85030aba))))) (q (q (q (q (w 0x9bc0098339002a 0x14000830701fe 0x2e3c022400984fe 0xc1c00480ff02aa) (w 0x9a2004c001000a 0x4400c800504fe 0xc1c07f800904fe 0x4a2000c001000a)) (q (w 0x54423182a510ba 0xe5c000817b0626 0x160008313054a 0x2641780871079) (w 0x20dc60d86d316d1 0x25c36f87c3106a 0x72c5d54011995e 0x4e00086c3049e))) (q (q (w 0x200ac48f1061 0x5ec000401784ca 0x8619f80008037 0x2012c0d10001) (w 0x904000402b848a 0xbe0618000805b 0x2019c0cd0001 0x92c0004035849a)) (q (w 0xfe1278000807b 0x2020c1c30001 0x71c000403b8076 0x11e1218000808b) (w 0x2024c9110001 0x2a24000404d94b2 0x1462398000809f 0x202ac1ef0001)))) (q (q (q (w 0x134c000405782e2 0x1864ad800080bf 0x2032c2b90001 0x254400040678646) (w 0x1ae685800080d3 0x202ec05d0001 0x152c000406d9156 0x1c6149800080df)) (q (w 0x2039c28d0001 0x73c000407584c6 0x1ee048800080ef 0x203ec2b30001) (w 0xd0c000407f83c6 0x21e1a380008103 0x2044c0d90001 0x3c00040438086))) (q (q (w 0x16602c8000801f 0x2046c08d0001 0x33ac000408f81d2 0x25612c80008123) (w 0x204cc90b0001 0x84060400180f2 0x21740a84079824a 0x27e17284f4813b)) (q (w 0xb6016842b0a85 0x21741a580230661 0xfc04e81268047 0x743db409d80ae) (w 0x1faa00ec7c10f76 0x8c01440a18746 0xa61cb80648047 0x25601d80950249)))))) (q (q (q (q (q (w 0xa600d813d0051 0x206040805300ed 0x29607c892504f5 0x6c040803303f1) (w 0x270c01140a98506 0x3f2055c00f0047 0x14c04840b180a6 0x1da05ac07700e6)) (q (w 0xc7203bc0ab1386 0x5205dc00f1a4e 0xf40d280e712f6 0x4400482d304a2) (w 0x2bc11680970ca6 0x56312809e8013 0x27e5558aad02cd 0x2f622583830869))) (q (q (w 0x1e4331885d013d 0x1404e8339002a 0x10da002c0bd07fa 0x17e422785df022a) (w 0x87c0a28082802b 0x1e612880970ca6 0x19a00ec01d0f85 0xb443e140678506)) (q (w 0x13c5c6409d8f8a 0x17e4282404f80de 0xe5c033823500e2 0xcba00dc01b0506) (w 0x2e32016c4dd005a 0x19e657803d050a 0xa0c1b9802d0029 0x2c3200acb11032a)))) (q (q (q (w 0x6d4009856902ae 0xb6012800f0bea 0x22038c0250d79 0x2eac0b68377195e) (w 0xb42fc80710026 0x19a004c0250036 0x32bc63b808900f2 0x4e004800f0052)) (q (w 0x4c396808509f9 0xd1407b810902d6 0xa465780ad0cb6 0xc0418240138012) (w 0x12c1b182ff0682 0xd3c21d840b0902 0x4c059826700b6 0x2a0c56c867b18ee))) (q (q (w 0x28404b86df016e 0x32bc05c886f036a 0x4e00780090052 0x1df200dc4790095) (w 0xd34033c6a10946 0x434349804d00c6 0x4c1f383070036 0x1b7c43780a106fa)) (q (w 0x2dc04b80b915b2 0xa40da8c77195e 0x8a009c00f0012 0x8ea00dc00f0052) (w 0x16c1a784fd0886 0x3c2011c0b3005e 0x434084816b010a 0x8c1a280f70e5a))))) (q (q (q (q (w 0x2a0c437801b0142 0x2dc05c86530dbe 0x17e40088caf012e 0x31dc00480290026) (w 0x940524009801e 0xa0403c80508023 0x26c3854013889e 0x1b7c63b83bd0037)) (q (w 0xac42604023812e 0x80406382f10382 0x4c1cc83770046 0x2f41a280b715b2) (w 0x4340c983390a62 0x14040801102d6 0x3c63b8009004a 0x26402987328027))) (q (q (w 0x21460140298136 0x13f405682010cb6 0x4240b583770052 0x139c0088399021a) (w 0xce400983070bf2 0x1404080bd0a62 0x240078c77004a 0x2a2009c077000b)) (q (w 0x94404140298012 0xef455481a5007a 0x1b7c281831f0046 0x2b404b865b158a) (w 0xa42988345001e 0x4b400340238026 0x434031812f0262 0x1942003c033001e)))) (q (q (q (w 0x1463998bd50322 0x31dc00d800d1551 0xc7c1de80ad158a 0x14462c80970dbe) (w 0x1c18f83bd0096 0x3c63b80970dbe 0x14c419c80050012 0x8c01980130052)) (q (w 0x26028877c800b 0x4a2006cad70009 0x28a009c06504de 0x1a843be80b706fa) (w 0x31dc00380630092 0x4c29880b3001e 0x3401281770066 0x22009c00501fe))) (q (q (w 0x5dc019830704de 0x4c006800501fe 0x75c002c00f18ee 0x3601b80048013) (w 0x82009c0310e15 0x17c00a806d00fa 0x17ec008802d0212 0x460048339000a)) (q (w 0x5b412880130039 0x2e44d8803f007a 0x69401c40138a62 0x2bc11683450026) (w 0x2400885030a62 0x4e0078c77001a 0x4c2a280b10041 0x3c00480110672))))))) (q (q (q (q (q (w 0x1b40ab8d22802b 0x7c00a804500ae 0x3c0098b1100be 0x1400483390022) (w 0x3ac018873a8023 0x2401280aa8027 0x16c02440158022 0x43423f80630876)) (q (w 0x58a00dc0b30826 0x1fac3f9848f06fa 0x42a00ec5310fe2 0xc0c3a383ef07d6) (w 0xd3c01384790642 0x7438f837d00b6 0x47c0d780fb021e 0x2e34005857103b2))) (q (q (w 0x17ec0b68047024a 0x2e44d88ad90066 0x2cc05b8a8304ce 0x94057822d0986) (w 0x2400a85310036 0x3c63b80050022 0xcec399400b8112 0x94400b803118ae)) (q (w 0x14c0054017809e 0x17ec0448017024a 0x2dc54182670066 0x14c400d80250166) (w 0x140088009002a 0xf2a005c00f18ee 0x5e02d834f0602 0x20543af849f0109)))) (q (q (q (w 0x2a0c0098017003b 0x2c056865b016e 0x2cc63b82670036 0x14c405b8a83005e) (w 0x240088025002a 0xc2005c00f000a 0x1c3200bc747127e 0x9fc00b872d014e)) (q (w 0x2b432d8013003a 0x2c00f80070a62 0xbc0028339002a 0x2400880b3004a) (w 0x29c3e34007801e 0x1eec3e187550f6e 0x54005801f000e 0x440598025005e))) (q (q (w 0x2419c8005001e 0x1a005c275000f 0x6c080401195ae 0x4e017800f18ee) (w 0x4c2a2826f0041 0x1c07f80110066 0x14c400283390016 0x160078009001a)) (q (w 0x182003c2290245 0x1a400c82090456 0xd142818125011e 0x1405a8caf0162) (w 0x140588091007e 0x1c01582068013 0x2e00280090066 0x94001813b00c9))))) (q (q (q (q (w 0x9405d40038066 0x1ac03388c2801b 0x14c0cc40118066 0x21bc00680110027) (w 0xe5c0018caf0172 0x1041034003801e 0xcc003800b0006 0x242001c0050012)) (q (w 0x25400382070026 0x1400180090066 0xd340fe809c8007 0x1601a819f04a2) (w 0x812003c45103f9 0x2a3a004c05300aa 0x8940048043011e 0x26001803b00b2))) (q (q (w 0x2e09980750069 0x364e1819b0069 0x6940708141000d 0x1bc039830704a2) (w 0xc004818d0242 0x25c3298004800f 0x3403f80070126 0x634004800f011a)) (q (w 0x13400c40058006 0x1407f832b025e 0x674007808d0016 0x16001818d0012) (w 0x6740028057061d 0x16001818d0012 0x25c3298ad70435 0x9441a286bd0002)))) (q (q (w 0x4d409c805900ba 0x4ba000c003000a 0xc0c6803b033a 0xcc04540058066) (w 0x324001818d0002 0xd5c64040018006 0x1410680b51386 0x3c0c6808d0076)) (q (w 0x16001800102aa 0x65c19e80870445 0x554002807b044a 0xc0c6800f0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h69 h75 h79 h95 h97 h111 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),(R u112 Z2255 112),Z3323⟩,⟨(R u65 Z452 65),(R u32 (R u24 Z1608 24) 32),(R u112 (R Z2482 u111 111) 112),Z3706⟩,⟨(R u32 Z789 32),Z1866,Z2738,Z3882⟩,⟨(R Z1074 u69 69),Z2083,Z2989,Z3997⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1430,(R Z2297 u61 61),Z3493⟩,⟨Z565,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2799,(R Z3910 u8 8)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z2115 u97 97),Z3085,(R Z4022 u23 23)⟩⟩,⟨⟨Z288,Z1479,Z2337,Z3575⟩,⟨(R u79 Z645 79),Z1779,Z2623,Z3808⟩,⟨Z917,Z1971,(R u127 Z2852 127),Z3932⟩,⟨Z1273,(R u98 Z2163 98),(R Z3120 u123 123),Z4044⟩⟩,⟨⟨(R Z400 u88 88),(R u32 Z1516 32),Z2374,Z3635⟩,⟨Z704,(R u34 Z1810 34),Z2682,Z3859⟩,⟨(R u82 Z998 82),(R Z2010 u111 111),Z2946,Z3953⟩,⟨(R u82 Z1323 82),(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3225 u125 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4125,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1394,Z2259,Z3328⟩,⟨Z486,(R u32 (R u24 Z1620 24) 32),(R u112 (R Z2486 u111 111) 112),Z3721⟩,⟨(R u112 (R u79 Z807 79) 112),Z1874,(R Z2747 u125 125),Z3886⟩,⟨(R u82 Z1119 82),Z2093,Z2994,Z4005⟩⟩,⟨⟨⟨Z185,Z4152,Z185,Z185⟩,(R Z1442 u96 96),Z2307,Z3500⟩,⟨(R Z612 u75 75),Z1746,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z2806,(R Z3915 u8 8)⟩,⟨Z1239,(R u34 Z2128 34),(R (R Z3094 u59 59) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1495 u95 95) u125 125),(R Z2351 u48 48),Z3591⟩,⟨Z651,Z1789,Z2636,Z3827⟩,⟨Z948,Z1984,(R u56 (R u24 Z2875 24) 56),Z3937⟩,⟨Z1282,Z2174,Z3194,Z4053⟩⟩,⟨⟨Z406,Z1535,(R u63 Z2399 63),Z3649⟩,⟨Z720,(R u98 Z1827 98),(R Z2699 u120 120),Z3863⟩,⟨(R u82 Z1012 82),(R u112 Z2039 112),(R (R Z2960 u123 123) u125 125),Z3958⟩,⟨(R u82 Z1331 82),Z2226,Z3229,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1401 32),(R u112 Z2267 112),Z3337⟩,⟨(R Z511 u66 66),(R u34 (R u1 Z1666 1) 34),Z2511,Z3733⟩,⟨Z814,Z1886,(R Z2752 u125 125),(R Z3899 u8 8)⟩,⟨Z1167,Z2100,Z3003,Z4012⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4157,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨Z617,Z1763,Z2594,Z3787⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),(R u63 Z2817 63),Z3920⟩,⟨Z1256,(R u98 Z2148 98),Z3112,(R Z4032 u23 23)⟩⟩,⟨⟨(R u79 Z335 79),Z1500,(R u112 Z2359 112),Z3613⟩,⟨(R u79 Z660 79),(R Z1793 u97 97),(R Z2645 u123 123),Z3833⟩,⟨Z952,Z1990,Z2920,Z3942⟩,⟨(R u18 Z1297 18),Z2183,(R (R Z3200 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u1 Z423 1),(R Z1548 u96 96),(R u112 Z2474 112),Z3670⟩,⟨(R u79 Z752 79),(R u98 Z1837 98),(R Z2722 u61 61),Z3873⟩,⟨(R (R Z1044 u22 22) u23 23),(R u112 Z2052 112),Z2965,(R Z3982 u23 23)⟩,⟨Z1346,Z2233,(R (R u63 (R (R Z3247 u59 59) u61 61) 63) u64 64),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1423,Z2277,Z3473⟩,⟨Z521,(R u34 (R Z1729 u2 2) 34),(R Z2537 u97 97),Z3739⟩,⟨Z830,(R (R Z1903 u69 69) u97 97),(R u56 Z2767 56),(R Z3904 u8 8)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2109,Z3015,Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1470 u61 61),(R (R Z2328 u111 111) u125 125),Z3559⟩,⟨Z627,Z1768,(R Z2616 u59 59),Z3801⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R u127 Z2846 127),Z3924⟩,⟨Z1265,(R u98 Z2157 98),Z3116,Z4039⟩⟩,⟨⟨(R u79 Z346 79),Z1507,(R u112 Z2368 112),Z3617⟩,⟨Z694,Z1799,(R u56 Z2653 56),Z3847⟩,⟨Z963,(R Z2005 u111 111),(R (R Z2933 u59 59) u61 61),Z3947⟩,⟨Z1311,(R Z2196 u59 59),Z3216,Z4063⟩⟩,⟨⟨(R u65 Z440 65),(R u63 (R u32 Z1557 32) 63),(R u112 Z2478 112),Z3684⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1850,Z2729,Z3877⟩,⟨Z1058,Z2065,Z2971,Z3986⟩,⟨(R Z1364 u59 59),(R u112 Z2250 112),(R u127 (R u112 Z3293 112) 127),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1391 u75 75) u123 123),(R u112 Z2256 112),Z3324⟩,⟨(R Z455 u75 75),(R u32 (R u24 Z1611 24) 32),(R u112 (R Z2483 u111 111) 112),Z3716⟩,⟨(R (R (R Z799 u8 8) u15 15) u48 48),Z1867,Z2739,Z3883⟩,⟨(R u82 Z1107 82),Z2086,Z2990,Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1436,(R Z2299 u61 61),Z3495⟩,⟨Z569,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R Z2801 u120 120),(R Z3911 u8 8)⟩,⟨(R Z1181 u95 95),Z2117,Z3086,(R Z4023 u23 23)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1481,Z2339,Z3578⟩,⟨(R u79 Z647 79),Z1780,Z2626,Z3809⟩,⟨Z937,Z1979,(R Z2855 u120 120),Z3933⟩,⟨Z1274,Z2170,(R Z3122 u123 123),Z4045⟩⟩,⟨⟨(R Z403 u88 88),Z1532,Z2380,Z3639⟩,⟨Z707,(R u34 Z1811 34),Z2693,Z3860⟩,⟨(R u82 Z1000 82),Z2011,Z2948,Z3954⟩,⟨(R u82 Z1325 82),(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3226 u125 125),Z4091⟩⟩⟩,⟨⟨⟨⟨Z88,Z4126,Z88,Z88⟩,(R u32 Z1395 32),(R u112 Z2261 112),Z3331⟩,⟨Z492,(R u32 (R u24 Z1623 24) 32),(R u112 Z2487 112),Z3722⟩,⟨(R u79 Z808 79),Z1877,(R Z2748 u125 125),(R Z3895 u8 8)⟩,⟨(R u82 Z1120 82),Z2094,Z2995,Z4006⟩⟩,⟨⟨⟨Z187,Z4153,Z187,Z187⟩,(R Z1443 u96 96),Z2309,Z3501⟩,⟨(R Z613 u75 75),Z1751,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1937 98),(R u63 (R u56 Z2808 56) 63),(R Z3916 u8 8)⟩,⟨Z1242,(R u34 Z2131 34),(R (R Z3096 u59 59) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨Z332,(R (R Z1496 u95 95) u125 125),(R u112 Z2356 112),Z3593⟩,⟨Z654,Z1790,(R Z2641 u123 123),Z3828⟩,⟨Z949,Z1985,(R u56 (R u24 Z2878 24) 56),Z3938⟩,⟨Z1285,Z2175,Z3196,Z4054⟩⟩,⟨⟨(R u1 Z417 1),Z1536,(R (R Z2404 u15 15) u48 48),Z3661⟩,⟨Z721,(R u98 Z1828 98),Z2700,Z3864⟩,⟨(R Z1021 u88 88),Z2041,(R (R Z2961 u123 123) u125 125),Z3959⟩,⟨(R u82 Z1332 82),Z2227,(R u63 Z3244 63),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1404,(R u112 Z2268 112),Z3339⟩,⟨Z515,(R u34 (R u1 Z1668 1) 34),Z2512,Z3735⟩,⟨(R u112 Z816 112),Z1892,Z2753,(R (R Z3900 u8 8) u23 23)⟩,⟨Z1168,Z2102,Z3004,Z4013⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1453,(R Z2324 u111 111),Z3521⟩,⟨Z618,Z1764,Z2598,Z3789⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),(R u63 Z2820 63),Z3921⟩,⟨Z1260,(R u98 Z2151 98),Z3113,(R Z4033 u23 23)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1501 32),Z2361,Z3614⟩,⟨Z663,(R Z1794 u97 97),(R Z2646 u123 123),Z3835⟩,⟨Z960,Z1991,Z2921,(R Z3943 u23 23)⟩,⟨(R u18 Z1299 18),(R Z2191 u59 59),(R (R Z3201 u61 61) u64 64),Z4059⟩⟩,⟨⟨(R u1 Z424 1),(R Z1549 u96 96),(R u112 Z2475 112),Z3680⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u98 Z1838 98),(R Z2724 u61 61),Z3874⟩,⟨(R (R Z1046 u22 22) u23 23),(R u112 Z2055 112),Z2966,Z3983⟩,⟨Z1347,Z2239,(R u127 Z3250 127),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1424,Z2278,Z3488⟩,⟨Z522,(R u98 Z1735 98),(R Z2538 u97 97),Z3741⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u69 69) u97 97),Z2787,(R Z3906 u8 8)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z2111 u97 97),Z3016,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4166,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1471 u61 61),Z2329,Z3564⟩,⟨Z628,Z1770,(R Z2619 u59 59),Z3803⟩,⟨(R u82 Z912 82),Z1955,(R u127 Z2847 127),Z3928⟩,⟨Z1267,(R u98 Z2158 98),Z3117,Z4040⟩⟩,⟨⟨(R Z349 u69 69),Z1510,(R u112 Z2369 112),Z3619⟩,⟨Z699,(R u34 Z1800 34),(R u56 Z2664 56),Z3849⟩,⟨Z964,(R Z2006 u111 111),(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1316 82),Z2198,Z3222,Z4064⟩⟩,⟨⟨(R u65 Z441 65),(R u63 (R u32 Z1560 32) 63),(R u112 Z2479 112),Z3686⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z1852,Z2730,Z3879⟩,⟨Z1064,Z2070,Z2972,Z3993⟩,⟨(R Z1366 u59 59),Z2252,(R u127 (R u112 Z3296 112) 127),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2257,Z3325⟩,⟨Z460,(R u32 (R u24 Z1617 24) 32),(R u112 (R Z2484 u111 111) 112),Z3718⟩,⟨(R u79 Z804 79),Z1868,Z2742,Z3884⟩,⟨(R u82 Z1108 82),Z2088,Z2991,Z4002⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4150,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1440,(R Z2300 u61 61),Z3496⟩,⟨Z608,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),(R Z2802 u120 120),(R Z3912 u8 8)⟩,⟨Z1235,(R u34 Z2122 34),(R (R Z3092 u59 59) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1490,Z2348,Z3579⟩,⟨(R u79 Z648 79),Z1781,Z2632,Z3823⟩,⟨(R (R Z938 u20 20) u23 23),Z1982,(R u56 Z2871 56),Z3934⟩,⟨Z1277,Z2171,Z3123,Z4048⟩⟩,⟨⟨(R Z404 u88 88),Z1533,(R u63 Z2394 63),Z3641⟩,⟨Z709,(R u34 Z1813 34),(R Z2694 u120 120),Z3861⟩,⟨(R u82 Z1010 82),(R u56 Z2014 56),Z2958,Z3955⟩,⟨(R u82 Z1328 82),(R (R (R Z2222 u75 75) u111 111) u123 123),(R Z3227 u125 125),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1397,(R u112 Z2262 112),Z3333⟩,⟨(R Z509 u66 66),(R (R u32 Z1629 32) u64 64),Z2488,Z3724⟩,⟨(R u112 (R u79 Z810 79) 112),Z1880,(R Z2750 u125 125),(R Z3896 u8 8)⟩,⟨(R u82 Z1121 82),Z2096,Z2997,Z4007⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4155,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1445 u96 96),Z2311,Z3505⟩,⟨(R Z614 u75 75),Z1752,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u82 Z901 82),(R u98 Z1938 98),(R u63 (R u56 Z2811 56) 63),(R Z3917 u8 8)⟩,⟨Z1248,(R u34 Z2134 34),Z3110,(R Z4029 u23 23)⟩⟩,⟨⟨Z333,(R (R Z1497 u95 95) u125 125),(R u112 Z2357 112),Z3595⟩,⟨(R u79 Z656 79),Z1791,(R Z2642 u123 123),Z3829⟩,⟨Z950,Z1987,(R (R u56 Z2880 56) u64 64),Z3939⟩,⟨Z1286,Z2177,(R (R Z3198 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u1 Z420 1),Z1546,(R u112 Z2472 112),Z3665⟩,⟨Z722,(R u98 Z1829 98),Z2719,Z3866⟩,⟨Z1023,(R u112 Z2042 112),(R Z2962 u123 123),Z3960⟩,⟨Z1341,Z2231,(R u63 Z3245 63),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4132,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1407 32),Z2273,Z3341⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),Z2513,Z3737⟩,⟨(R u112 Z818 112),(R (R Z1900 u69 69) u97 97),(R u56 Z2755 56),(R Z3901 u8 8)⟩,⟨Z1171,Z2103,Z3012,Z4014⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1455,(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨Z625,Z1765,Z2610,Z3791⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u63 Z2823 63),(R Z3922 u23 23)⟩,⟨Z1262,(R u98 Z2152 98),Z3114,Z4034⟩⟩,⟨⟨(R u79 Z344 79),(R u32 Z1503 32),Z2363,Z3615⟩,⟨(R Z669 u69 69),(R Z1795 u97 97),Z2647,Z3837⟩,⟨Z961,Z1997,Z2922,Z3944⟩,⟨(R u18 Z1303 18),(R Z2193 u59 59),Z3214,Z4060⟩⟩,⟨⟨(R u1 Z426 1),(R Z1550 u96 96),(R u112 Z2476 112),Z3682⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u98 Z1839 98),(R Z2726 u61 61),Z3875⟩,⟨Z1051,(R Z2060 u120 120),Z2968,Z3984⟩,⟨Z1355,Z2243,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1428,Z2281,Z3489⟩,⟨Z528,(R u98 Z1736 98),(R Z2539 u97 97),Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z2788,(R Z3907 u8 8)⟩,⟨(R Z1178 u88 88),(R Z2112 u97 97),Z3017,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4167,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1473 u61 61),Z2335,Z3572⟩,⟨Z637,Z1777,(R Z2620 u59 59),Z3805⟩,⟨(R u82 Z914 82),Z1958,(R u127 Z2849 127),Z3929⟩,⟨Z1268,(R u98 Z2160 98),(R Z3118 u123 123),Z4042⟩⟩,⟨⟨Z386,(R u32 Z1512 32),(R u112 Z2370 112),Z3620⟩,⟨Z700,(R u34 Z1801 34),(R Z2671 u20 20),Z3854⟩,⟨Z966,(R Z2008 u111 111),(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3223,Z4079⟩⟩,⟨⟨(R u65 Z449 65),(R u63 Z1566 63),(R u112 Z2480 112),Z3697⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),Z1854,Z2732,Z3880⟩,⟨(R Z1070 u69 69),Z2076,Z2977,Z3994⟩,⟨Z1369,Z2253,Z3317,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2258,Z3327⟩,⟨Z471,(R u32 Z1618 32),(R u112 (R Z2485 u111 111) 112),Z3719⟩,⟨(R u79 Z805 79),Z1872,Z2745,Z3885⟩,⟨(R u82 Z1109 82),Z2091,Z2992,Z4004⟩⟩,⟨⟨⟨Z172,Z4151,Z172,Z172⟩,(R Z1441 u96 96),(R Z2302 u61 61),Z3498⟩,⟨Z610,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2561 18) 34),Z3769⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),(R Z2805 u120 120),(R Z3913 u8 8)⟩,⟨Z1236,(R u34 Z2125 34),(R (R Z3093 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨Z300,(R Z1494 u95 95),Z2349,Z3589⟩,⟨Z650,Z1782,Z2633,Z3826⟩,⟨(R (R Z940 u20 20) u23 23),Z1983,(R u56 (R u24 Z2872 24) 56),Z3935⟩,⟨Z1280,Z2172,Z3177,Z4049⟩⟩,⟨⟨(R Z405 u88 88),Z1534,(R u63 Z2396 63),Z3642⟩,⟨Z719,(R u98 Z1826 98),(R Z2696 u120 120),Z3862⟩,⟨(R u82 Z1011 82),(R u56 Z2017 56),(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨(R u82 Z1329 82),Z2223,(R Z3228 u125 125),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1400 32),(R u112 Z2266 112),Z3335⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),Z2499,Z3725⟩,⟨(R u112 (R u79 Z812 79) 112),Z1881,(R Z2751 u125 125),(R Z3898 u8 8)⟩,⟨(R Z1126 u88 88),Z2097,Z2998,Z4008⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4156,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1446 u96 96),Z2320,Z3506⟩,⟨(R Z616 u75 75),Z1754,(R u98 (R u82 Z2587 82) 98),Z3786⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),(R u63 (R u56 Z2814 56) 63),Z3918⟩,⟨Z1251,(R u98 Z2145 98),Z3111,(R Z4031 u23 23)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1499 u95 95) u125 125),(R u112 Z2358 112),Z3596⟩,⟨(R u79 Z657 79),Z1792,(R Z2644 u123 123),Z3830⟩,⟨Z951,Z1988,Z2912,Z3941⟩,⟨(R u18 Z1293 18),Z2179,(R (R Z3199 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u1 Z421 1),(R Z1547 u96 96),(R u112 Z2473 112),Z3668⟩,⟨Z723,(R u98 Z1836 98),(R Z2721 u61 61),Z3868⟩,⟨Z1043,(R u112 Z2046 112),(R (R Z2964 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨Z1344,Z2232,(R u63 Z3246 63),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1413 32),Z2276,Z3458⟩,⟨Z520,(R u34 Z1719 34),Z2525,Z3738⟩,⟨(R u112 Z821 112),(R (R Z1901 u69 69) u97 97),(R u56 Z2756 56),(R Z3902 u8 8)⟩,⟨Z1174,Z2106,Z3013,Z4015⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4161,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1469 u61 61),(R (R Z2326 u111 111) u125 125),Z3553⟩,⟨Z626,Z1766,(R Z2615 u59 59),Z3800⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R u127 Z2843 127),Z3923⟩,⟨Z1264,(R u98 Z2154 98),Z3115,Z4038⟩⟩,⟨⟨Z345,(R u32 Z1504 32),(R u112 Z2367 112),Z3616⟩,⟨Z671,(R Z1796 u97 97),(R u56 Z2652 56),Z3840⟩,⟨Z962,Z2003,Z2932,Z3945⟩,⟨(R u18 Z1306 18),(R Z2195 u59 59),Z3215,Z4062⟩⟩,⟨⟨(R u65 Z437 65),(R Z1552 u96 96),(R u112 Z2477 112),Z3683⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u98 Z1840 98),Z2727,Z3876⟩,⟨Z1053,Z2064,Z2969,Z3985⟩,⟨(R Z1363 u59 59),(R Z2249 u48 48),(R u127 Z3291 127),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1429,Z2283,Z3491⟩,⟨Z532,(R u98 Z1737 98),Z2541,Z3752⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),Z2789,(R Z3908 u8 8)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z2114 u97 97),Z3071,(R Z4020 u23 23)⟩⟩,⟨⟨Z287,Z1478,Z2336,Z3574⟩,⟨Z638,Z1778,Z2621,Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),Z1960,(R u127 Z2850 127),Z3930⟩,⟨Z1271,(R u98 Z2161 98),(R Z3119 u123 123),Z4043⟩⟩,⟨⟨Z397,(R u32 Z1513 32),(R u112 Z2371 112),Z3632⟩,⟨Z701,(R u34 Z1802 34),Z2681,Z3858⟩,⟨Z967,(R Z2009 u111 111),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u82 Z1322 82),(R (R Z2218 u75 75) u111 111),(R Z3224 u125 125),Z4083⟩⟩,⟨⟨(R u65 Z450 65),(R u32 Z1607 32),(R u112 Z2481 112),Z3699⟩,⟨Z777,Z1860,Z2736,Z3881⟩,⟨(R Z1072 u69 69),Z2077,Z2978,Z3996⟩,⟨(R (R Z1389 u95 95) u123 123),(R u112 Z2254 112),Z3318,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
