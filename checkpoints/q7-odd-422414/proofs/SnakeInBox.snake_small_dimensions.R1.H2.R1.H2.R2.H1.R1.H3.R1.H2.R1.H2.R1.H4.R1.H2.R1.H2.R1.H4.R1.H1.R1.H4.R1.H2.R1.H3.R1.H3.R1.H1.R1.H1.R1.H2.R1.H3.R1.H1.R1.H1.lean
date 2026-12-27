import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953073193006) (lf 90119) (lf 90119)) (lf 15637749897) (lf 58829174317131) (lf 1657386792259289136)) (node (lf 113809185431691) (lf 3288719405) (lf 114912858316945) (lf 139104597278908)) (node (lf 84023517546404981246148614) (lf 31339772796967) (lf 14564384979) (lf 3375425)) (node (lf 87971601760398) (lf 103916399599773) (lf 15638257863) (lf 3228021))) (node (node (node (lf 11208351879) (lf 117661569302606) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 129206509461643) (lf 1666395090623021106)) (node (lf 7600842263877932630150) (lf 97318524493969) (lf 50033618214931) (lf 3482023)) (node (lf 7896026202252887867526) (lf 3825655861) (lf 51133398278219) (lf 3342667)) (node (lf 88521357631633) (lf 630857) (lf 132506789404841) (lf 3441023))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 15906480331) (lf 139104664576181)) (node (lf 3422724115) (lf 63225878470707) (lf 1089990970819895442) (lf 3178789)) (node (lf 50029859676187) (lf 101716906541208) (lf 12839492372788570325020) (lf 3391835)) (node (lf 56628540203047) (lf 12027736546106405347334) (lf 129758144512202) (lf 133050571571216))) (node (node (node (lf 918828892453707914) (lf 133057014022256) (lf 918828892453707914) (lf 918828892453707914)) (lf 25841409253391) (lf 114912858300615) (lf 206715971502168)) (node (lf 99516071190675) (lf 4094074931) (lf 14564368533) (lf 3211569)) (node (lf 846764701413179532) (lf 1548349) (lf 1859683) (lf 3359083)) (node (lf 1035923583082487942) (lf 7047094345) (lf 139104396091627) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 1490998) (lf 1204363) (lf 1204363)) (lf 58827026571307) (lf 58829174300683) (lf 132506789224625)) (node (lf 96217938927759) (lf 62125695688745) (lf 132505178579089) (lf 3129438)) (node (lf 87421443301511) (lf 1396146674501828646) (lf 14430036119) (lf 3522881)) (node (lf 10671538318) (lf 139100905906333) (lf 15504007335) (lf 3375481))) (node (node (node (lf 13356032135) (lf 128656685744206) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 1053962173263995018) (lf 16309313747)) (node (lf 97316511015053) (lf 132503030800529) (lf 12470512451469814947858) (lf 3211529)) (node (lf 84628054252200188107210772) (lf 3825655849) (lf 12765570287405265141786) (lf 3490127)) (node (lf 88521290514576) (lf 1745097) (lf 128108541313192) (lf 83572547584016))) (node (node (node (lf 5033517067) (lf 1884262) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 14027432077) (lf 138554908508340)) (node (lf 3422773267) (lf 11289920815357093109778) (lf 6241820755) (lf 3309861)) (node (lf 50029859659795) (lf 33539064422427) (lf 121510733389981) (lf 3244381)) (node (lf 10847144907794660253702) (lf 127008023060679) (lf 129207784521898) (lf 102264782405656))) (node (node (lf 43432789811215) (lf 1360112928808026126) (lf 114363102478534) (lf 2072701)) (node (lf 954862087519248530) (lf 7852236853) (lf 52232775721043) (lf 3359031)) (node (lf 990895282651824268) (lf 8389107771) (lf 194621209395299) (lf 3178861)) (node (lf 3825541159) (lf 14564270279) (lf 139104127639725) (lf 100066161770526)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 12175328519691929477130) (lf 132506990543024)) (node (lf 113810124955787) (lf 3288702993) (lf 1080978823360118928) (lf 3227907)) (node (lf 118207768879239) (lf 12416639143) (lf 5973401673) (lf 3227973)) (node (lf 2214846493) (lf 4094107681) (lf 7584161895) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 1753174) (lf 92919001325703) (lf 92919001325703)) (lf 1053944578930204810) (lf 6241755211) (lf 2007157)) (node (lf 114910844690577) (lf 1080961229026295952) (lf 133605361361107) (lf 3522841)) (node (lf 6789122479188201341064) (lf 466985) (lf 14765744330) (lf 3293523)) (node (lf 1482921) (lf 47834058006599) (lf 59930564976683) (lf 102264245534736))) (node (node (node (lf 13624270987) (lf 2064508) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 1695823) (lf 1892567)) (node (lf 14161191059) (lf 133602810945683) (lf 7852499029) (lf 3244331)) (node (lf 50031738707987) (lf 1414163272302936090) (lf 995415378645057692) (lf 3260771)) (node (lf 127005338443943) (lf 127007486173319) (lf 62129722712109) (lf 131951596797976))) (node (node (lf 43433863536651) (lf 96218744414351) (lf 113813011087502) (lf 1711436585663037500)) (node (lf 47832447000599) (lf 16443154611) (lf 48934106488855) (lf 3359035)) (node (lf 18144022454287) (lf 4094074909) (lf 1892455) (lf 3285391)) (node (lf 11879653543) (lf 15638077641) (lf 1080994218401956012) (lf 119857371365406)))) (node (node (node (node (lf 4765048839) (lf 126456320278586) (lf 4765048839) (lf 4765048839)) (lf 10994736881380184383498) (lf 120410282221707) (lf 64329148424243)) (node (lf 113811198697607) (lf 7583703057) (lf 63227757764691) (lf 3326211)) (node (lf 100615985488007) (lf 12282290327) (lf 119311441666201) (lf 3162439)) (node (lf 2214830105) (lf 175925887434784) (lf 7584161865) (lf 3416479))) (node (node (node (lf 110512261177481) (lf 133055269191766) (lf 110512261177481) (lf 110512261177481)) (lf 4094009387) (lf 7315628109) (lf 8389566549)) (node (lf 7674638256168252850316) (lf 63225610018867) (lf 133605361344659) (lf 3440927)) (node (lf 7969822190145161576584) (lf 101717040857256) (lf 68725718605901) (lf 3490135)) (node (lf 30239724216359) (lf 47834057990151) (lf 1630362445917274154) (lf 1179664))) (node (node (node (lf 86321394720907) (lf 138553901154406) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 12322785372643846045710) (lf 7852597337)) (node (lf 945853788350218387) (lf 837769598330101906) (lf 16443416787) (lf 3440943)) (node (lf 51131384569877) (lf 103366643826858) (lf 6376087583) (lf 3408231)) (node (lf 127005875364007) (lf 1646665) (lf 68727060930605) (lf 102265050841116))) (node (node (lf 43433863667727) (lf 96768768688270) (lf 62127843434513) (lf 139104664395965)) (node (lf 30238650327047) (lf 12685058197) (lf 12617996333166656897094) (lf 3506491)) (node (lf 10551960966121102983190) (lf 8389107741) (lf 1612345848116297766) (lf 3482023)) (node (lf 12416589993) (lf 15638012041) (lf 62129722695729) (lf 131951999451166))))) (node (node (node (node (node (lf 141838208024582) (lf 102266795671606) (lf 141838208024582) (lf 141838208024582)) (lf 8560118009301034123400) (lf 58829979623499) (lf 132507057856721)) (node (lf 87420906365063) (lf 62125695688749) (lf 132505178595529) (lf 139104060407996)) (node (lf 87421443301523) (lf 31339772796951) (lf 14430134471) (lf 3408193)) (node (lf 10738720918) (lf 139100906021037) (lf 15638257831) (lf 3277173))) (node (node (node (lf 13355835527) (lf 119860592590926) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 129207314768011) (lf 16443662547)) (node (lf 7600842271574514024582) (lf 132503030849705) (lf 63227757748243) (lf 3514795)) (node (lf 7896026205551489900678) (lf 3825655849) (lf 12765570287955625001034) (lf 3375437)) (node (lf 88521357598865) (lf 696397) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 11879686315) (lf 13758980237) (lf 139104664330421)) (node (lf 1812127763) (lf 63225610002451) (lf 1089990970954113170) (lf 3195173)) (node (lf 32437539397643) (lf 1531963) (lf 139103053766869) (lf 3490139)) (node (lf 56628003266567) (lf 118211393167559) (lf 129758144512170) (lf 138548129792016))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 1360113478899417126) (lf 114912858300559) (lf 206715971502136)) (node (lf 117108257235091) (lf 7852171315) (lf 16443482325) (lf 3162419)) (node (lf 990879889489035404) (lf 4094124085) (lf 63229100089443) (lf 3391851)) (node (lf 1035927981128999046) (lf 7047159881) (lf 132507057873101) (lf 128653330300956)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 58827831877675) (lf 58829979607051) (lf 132506990739664)) (node (lf 113810124972175) (lf 3288719377) (lf 132505178546321) (lf 3162371)) (node (lf 100615985504407) (lf 1396146674501828630) (lf 972895731106496662) (lf 3547567)) (node (lf 1318945) (lf 1135011022429913260) (lf 15503777959) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 131955220676686) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 1053962173398212746) (lf 16309313715)) (node (lf 97317584773263) (lf 797232803100295312) (lf 12470512453668838203410) (lf 3244303)) (node (lf 84628054252200188107210760) (lf 3825655833) (lf 121510733439179) (lf 3211601)) (node (lf 88521156264080) (lf 1745101) (lf 131957033337000) (lf 85771570872336))) (node (node (node (lf 11476770955) (lf 1917034) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 15906611405) (lf 1990887)) (node (lf 5570256915) (lf 102816619602099) (lf 7852433491) (lf 3326245)) (node (lf 32437673615371) (lf 32439015923739) (lf 139103053766813) (lf 3318163)) (node (lf 10847144912192706764806) (lf 118210990497927) (lf 1941613) (lf 119856968712216))) (node (node (lf 43433863553039) (lf 97318524510375) (lf 936862535504150670) (lf 68727329366109)) (node (lf 1237015) (lf 12416622771) (lf 48934106587207) (lf 3408183)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 15705358563) (lf 3244397)) (node (lf 3825606697) (lf 15638012103) (lf 139104396091597) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 120410416455883) (lf 132506722107568)) (node (lf 113811198697611) (lf 7583703085) (lf 1080978823225868432) (lf 3260675)) (node (lf 118209782161559) (lf 12416639127) (lf 5973401625) (lf 3260741)) (node (lf 18144022437905) (lf 4094042145) (lf 62129454243881) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 126458199326806) (lf 110511187370119) (lf 110511187370119)) (lf 1053944579064422538) (lf 7315497035) (lf 8389566579)) (node (lf 6493974569610265067656) (lf 1080961228892078224) (lf 120410819158163) (lf 3244315)) (node (lf 7969714099905612644488) (lf 466969) (lf 14698561738) (lf 3342675)) (node (lf 1482925) (lf 56630151028807) (lf 58830516477995) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 44535523106831) (lf 1892535)) (node (lf 12013723795) (lf 102816619585683) (lf 7852433429) (lf 3309867)) (node (lf 50031738707979) (lf 1414162721943142426) (lf 1135028616360984732) (lf 3309923)) (node (lf 100616656707719) (lf 963883583378350214) (lf 68726792478797) (lf 138548666662936))) (node (node (lf 25840603750407) (lf 792729753094504590) (lf 1712209) (lf 1711436585662906428)) (node (lf 30238650327059) (lf 12685090997) (lf 52232641470535) (lf 3391803)) (node (lf 18144022421519) (lf 8389107765) (lf 57731273482279) (lf 3375473)) (node (lf 12416524455) (lf 14027399305) (lf 1135037413930401964) (lf 1294366)))) (node (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 102816082665643) (lf 129206375243915) (lf 1666395641519816786)) (node (lf 113811198828687) (lf 91882494582086001678942224) (lf 63228026200147) (lf 3350935)) (node (lf 118208171532423) (lf 828762948696850582) (lf 119311374647496) (lf 3211591)) (node (lf 2214830097) (lf 175925887369248) (lf 7584161833) (lf 3359103))) (node (node (node (lf 900812294115631238) (lf 138552827412566) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315234859) (lf 100344827939109294114947084) (lf 8389566517)) (node (lf 7674638256168252850312) (lf 63225878454323) (lf 1089990970954121427) (lf 3473695)) (node (lf 7969822190145161560200) (lf 101717040857240) (lf 68725718605853) (lf 3539287)) (node (lf 56628003282983) (lf 56630151012359) (lf 1630361895557480490) (lf 126453501706256))) (node (node (node (lf 95118293082253) (lf 131957099724906) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349415) (lf 12322848423588720623630) (lf 7852597305)) (node (lf 1220629) (lf 1089971177462849682) (lf 14295916693) (lf 3457327)) (node (lf 121508719763613) (lf 12617998514) (lf 6376054863) (lf 3424615)) (node (lf 127005338427527) (lf 5973286983) (lf 13429734148749316948012) (lf 113260167282716))) (node (node (lf 81605370723237347941498886) (lf 96768768655502) (lf 12396576851988690042896) (lf 139104127525053)) (node (lf 47830836371463) (lf 16443220149) (lf 12617996333166656897046) (lf 3522875)) (node (lf 10551960966121102983182) (lf 95509714816837451367415836) (lf 1612345848116068390) (lf 3359091)) (node (lf 11879653513) (lf 8560262142083443769480) (lf 1657386792527921232) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 113261912113206) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 58829979639883) (lf 132507057856689)) (node (lf 96216999387271) (lf 3288719401) (lf 114912858284177) (lf 1139544861982818492)) (node (lf 100615582834835) (lf 31339772698647) (lf 118211661586583) (lf 3440961)) (node (lf 10738720910) (lf 139100906021021) (lf 128108608413863) (lf 3342709))) (node (node (node (lf 11208417415) (lf 1687630) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 981897982156300426) (lf 16443662515)) (node (lf 1187857) (lf 132503030849681) (lf 63228026183699) (lf 3547567)) (node (lf 7896026205551422750854) (lf 3825655833) (lf 12765570287955625000986) (lf 3359055)) (node (lf 88521223381137) (lf 178126521466952) (lf 131957033582792) (lf 3506559))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 12684992683) (lf 14832771277) (lf 138554908754100)) (node (lf 3422740499) (lf 63225878437907) (lf 1744981) (lf 3227941)) (node (lf 50031738724379) (lf 33539064487979) (lf 121510733455517) (lf 3539291)) (node (lf 56628540137479) (lf 127007486189767) (lf 1062978719843958954) (lf 85772107743256))) (node (node (node (lf 17043571204107) (lf 138554706460786) (lf 17043571204107) (lf 17043571204107)) (lf 1360113478899417102) (lf 114912858267791) (lf 206715971371064)) (node (lf 99516339658901) (lf 4094107701) (lf 9003002018649834406036) (lf 3277107)) (node (lf 990895282853224596) (lf 4094124077) (lf 194620672491619) (lf 3441003)) (node (lf 1384489) (lf 7047028745) (lf 132507057873069) (lf 131951865233436)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 32438747488267) (lf 12175256455500821782538) (lf 132506990739632)) (node (lf 113811198713999) (lf 7583703087) (lf 1080978823360118984) (lf 3187075)) (node (lf 118208171548823) (lf 1396146674501730326) (lf 1777753) (lf 3178821)) (node (lf 18144022470681) (lf 1135011022027194524) (lf 1044962122311188646) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 138552290541646) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 837765199746654346) (lf 1679437) (lf 16309182643)) (node (lf 114909770817679) (lf 1080961229026328744) (lf 120410953392339) (lf 3277077)) (node (lf 84122774184073) (lf 3825639449) (lf 120960977617098) (lf 3244369)) (node (lf 160532187676712) (lf 14228750536) (lf 1925227) (lf 86871082516496))) (node (node (node (lf 13624254603) (lf 1966192) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 15906480269) (lf 1990871)) (node (lf 5570453523) (lf 102816485367955) (lf 6241853525) (lf 3162407)) (node (lf 50029859659787) (lf 1414163272303001642) (lf 139103053717661) (lf 3514795)) (node (lf 100617059377319) (lf 127007083520135) (lf 68727060930667) (lf 1245208))) (node (node (lf 25840603750411) (lf 97318524510351) (lf 114363102478478) (lf 68727329366077)) (node (lf 30238650343447) (lf 12685058227) (lf 48934106587159) (lf 3424567)) (node (lf 1302559) (lf 68723570860077) (lf 16242229475) (lf 3309933)) (node (lf 7046832169) (lf 13490512009) (lf 139104396091565) (lf 113260301500446)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 10994520702001000833034) (lf 129206509478091) (lf 1085497268139327664)) (node (lf 96217938911367) (lf 3288670225) (lf 1728595) (lf 3285391)) (node (lf 100615985488019) (lf 12282388647) (lf 12691760790363645214744) (lf 3293509)) (node (lf 2214846489) (lf 3825606689) (lf 7047274569) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 128657222615126) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 6241787981) (lf 7852679253)) (node (lf 7674566190327676371080) (lf 1466419) (lf 133605361377491) (lf 3359007)) (node (lf 7969822190145161576596) (lf 101717107974297) (lf 1810525) (lf 3359063)) (node (lf 12081004712) (lf 56630687899719) (lf 1630362445917470794) (lf 117657408552976))) (node (node (node (lf 909820592747806859) (lf 131956831289446) (lf 909820592747806859) (lf 909820592747806859)) (lf 15906218125) (lf 43435743043599) (lf 1761463)) (node (lf 14161207443) (lf 133603213631667) (lf 14564368595) (lf 3359023)) (node (lf 85232590957988797898440714) (lf 103916399648939) (lf 6376087639) (lf 3342691)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 68726792478765) (lf 86871887822876))) (node (node (lf 43432789794823) (lf 96768768688294) (lf 62127843434573) (lf 1711436585126035516)) (node (lf 47830836371475) (lf 12416622741) (lf 52232641470487) (lf 3440955)) (node (lf 17044242358287) (lf 4094009373) (lf 56631493189671) (lf 3441009)) (node (lf 11342766217) (lf 15638143177) (lf 1135039063399170220) (lf 126454441230366)))) (node (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 96218878664843) (lf 129207314800843) (lf 1666395641519816754)) (node (lf 6420178585566483398790) (lf 97318524526737) (lf 63227623530515) (lf 3416479)) (node (lf 118209782210711) (lf 1515577) (lf 1794139) (lf 3162443)) (node (lf 2214797329) (lf 175925618933792) (lf 13282160193960348811304) (lf 3383707))) (node (node (node (lf 1138699) (lf 1785946) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 14027432139) (lf 13724936101522781667380)) (node (lf 7674638256168252833928) (lf 63225475784723) (lf 981902380739747986) (lf 3490079)) (node (lf 17044376608779) (lf 833265998702641304) (lf 68725718491165) (lf 3211609)) (node (lf 56628540153895) (lf 56630687883271) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 112710479126669) (lf 133056611369066) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349391) (lf 12322848423588720590862) (lf 7852466233)) (node (lf 10182981059645553156114) (lf 1482805) (lf 14832836821) (lf 3506479)) (node (lf 121506572181645) (lf 12617998506) (lf 6376054815) (lf 3457383)) (node (lf 819750800968704134) (lf 7047028807) (lf 13429788191944845393964) (lf 119857237147676))) (node (node (lf 87420906365067) (lf 96218677297294) (lf 12396716465226405969936) (lf 139104597410012)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 12617996333166656798742) (lf 3277117)) (node (lf 10551960966121102950414) (lf 103916399665309) (lf 1612345298024710182) (lf 3391859)) (node (lf 15637815465) (lf 1663051) (lf 1657386792527921200) (lf 138549069316126))))) (node (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 50033081278475) (lf 132507057660081)) (node (lf 113809185431687) (lf 26941189333009) (lf 132505178595473) (lf 1139544861982818492)) (node (lf 118207768879251) (lf 30239992635415) (lf 14430134423) (lf 3473729)) (node (lf 87971601760398) (lf 139100905971869) (lf 15504007367) (lf 3252619))) (node (node (node (lf 13355901063) (lf 126457662455886) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 1053955576194228362) (lf 134706483585203)) (node (lf 44533509398537) (lf 132503030833297) (lf 12470404365078758055954) (lf 3383707)) (node (lf 1253401) (lf 466999) (lf 12765570287955624935450) (lf 3457359)) (node (lf 88521290514584) (lf 1679561) (lf 131957033582760) (lf 3539327))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 11611234445) (lf 15906513101) (lf 134706416484532)) (node (lf 5570224147) (lf 11289668611578937106450) (lf 5973385299) (lf 3260709)) (node (lf 32437673615379) (lf 33539064487963) (lf 139103053766861) (lf 3178845)) (node (lf 10846928735012546469894) (lf 113812943986823) (lf 129758144315562) (lf 100065759117336))) (node (node (lf 25840603766799) (lf 1360113478899384334) (lf 113813078204559) (lf 206715166064696)) (node (lf 117108525703317) (lf 7852204085) (lf 1761367) (lf 3309875)) (node (lf 990895282853224588) (lf 4094124061) (lf 194621209362531) (lf 3457387)) (node (lf 3288670247) (lf 14027399367) (lf 139104127639757) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 131953610063926) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 12175328513094859710474) (lf 1085497268139327664)) (node (lf 96217938911371) (lf 62125695688721) (lf 941365585509941392) (lf 3195139)) (node (lf 100615582834823) (lf 1396146124410372118) (lf 5973401685) (lf 3195205)) (node (lf 18144022470673) (lf 4094107697) (lf 1908841) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 119861129461846) (lf 84122371432583) (lf 84122371432583)) (lf 1053937981860438154) (lf 5436448843) (lf 1099011914909499570)) (node (lf 114910844559501) (lf 1080961229026328720) (lf 118211795902611) (lf 3211543)) (node (lf 101715631349911) (lf 466997) (lf 14765744338) (lf 3342673)) (node (lf 1417385) (lf 1630279) (lf 59930565173291) (lf 100065222246416))) (node (node (node (lf 11476787339) (lf 1982578) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 8707854109071898132620) (lf 1990839)) (node (lf 12013707411) (lf 133603213615283) (lf 7852466261) (lf 3162411)) (node (lf 50031738740763) (lf 1414163272303001626) (lf 139103053652125) (lf 3162467)) (node (lf 96218610196615) (lf 118211393151111) (lf 62129722712141) (lf 126454038577176))) (node (node (lf 43432789794827) (lf 97318524477583) (lf 114363102445710) (lf 1711436585663037532)) (node (lf 47830836387863) (lf 12148170901) (lf 52232775720983) (lf 3522871)) (node (lf 18144022454295) (lf 68723570860061) (lf 16242262243) (lf 3342701)) (node (lf 7046897705) (lf 14564335817) (lf 1135039063399416012) (lf 117658348077086)))) (node (node (node (node (lf 4764917767) (lf 1523770) (lf 4764917767) (lf 4764917767)) (lf 10994736874783114616842) (lf 129207314784459) (lf 1990771)) (node (lf 113810124955783) (lf 7583703081) (lf 50033618231379) (lf 3293443)) (node (lf 118208171532435) (lf 12282388631) (lf 119311441764505) (lf 3342661)) (node (lf 2214846481) (lf 175925887434800) (lf 7047274537) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 7315529805) (lf 7852679221)) (node (lf 7674638247921714299016) (lf 32439284441139) (lf 120410953375891) (lf 3408159)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 68725718605909) (lf 3424599)) (node (lf 1368103) (lf 56630687948871) (lf 1630362445917470762) (lf 119856431841296))) (node (node (node (lf 42333143965709) (lf 133056342933606) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 12322848423588720623686) (lf 133056343752886)) (node (lf 14161436819) (lf 133603213598867) (lf 14832804051) (lf 3408175)) (node (lf 1286173) (lf 103366643826858) (lf 6376087631) (lf 3359079)) (node (lf 100617059360903) (lf 1035945575462789254) (lf 68727060930637) (lf 100066027552796))) (node (node (lf 43433863536647) (lf 792729753094504590) (lf 62127843434569) (lf 139104664527069)) (node (lf 47832446984211) (lf 16443187381) (lf 47834326425623) (lf 3473723)) (node (lf 10551681742394114621454) (lf 8389107757) (lf 1612345848116297798) (lf 3457393)) (node (lf 15637749927) (lf 14564270217) (lf 1974385) (lf 128653464518686)))) (node (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 129204361732267) (lf 120410416439435) (lf 1666395641519685682)) (node (lf 7600770206283894702214) (lf 132503030849709) (lf 63228026216531) (lf 3449251)) (node (lf 7896026205551489900690) (lf 3825655861) (lf 52233044189211) (lf 3244363)) (node (lf 88521357631641) (lf 1441184869865881632) (lf 132506789404873) (lf 3408255))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 14832738507) (lf 139104664576213)) (node (lf 1204243) (lf 32439284424723) (lf 1089988771796639890) (lf 3522847)) (node (lf 32437673631771) (lf 101717040758936) (lf 12839352759550854397980) (lf 3342681)) (node (lf 30239724199943) (lf 12027664488512367419398) (lf 129207851638955) (lf 131951059927056))) (node (node (node (lf 918828891648401546) (lf 138554169589866) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 12322848423038629232654) (lf 7047159865)) (node (lf 86321931657363) (lf 3825639475) (lf 16443449557) (lf 3522863)) (node (lf 121508719730829) (lf 12550815914) (lf 6375989279) (lf 3342697)) (node (lf 1035927981531660455) (lf 5973352521) (lf 13429788193594314162220) (lf 1277980))) (node (node (lf 96216999387275) (lf 1450033) (lf 132505178595533) (lf 139104597409980)) (node (lf 47832446984199) (lf 1499191) (lf 12617996332616565440534) (lf 3350935)) (node (lf 10551960965571011592206) (lf 139100906021045) (lf 15638257891) (lf 3424627)) (node (lf 15637881001) (lf 50033081294923) (lf 1657386792527724592) (lf 1425454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e3dc828f0ffd 0x11b2434c3ef0759 0xf9c236486b88e6 0xebc2bb486d88e2) (w 0x21c6433860090df 0x1ad6380879d0d69 0x1e3c36c487382f2 0x21de2c8884890eb)) (q (w 0x5e243cc79d0e01 0x1204236487b829e 0x1c2243fc08d10fb 0x1e3c3c647098d4a) (w 0x198c441c7051103 0x1e3c3ba4885873a 0x53c40b48878f1a 0x222e28c83ac9113))) (q (q (w 0x1802446c79d0da9 0x1644330488f8532 0x224e3d286889123 0x225e35e88958d46) (w 0x1e6c344489982fa 0x22763c4889b8d4e 0x1bc244fc79d0f11 0x1d2c36446f18f3a)) (q (w 0x22861d281ad0e2a 0x1c12451c89d0cc9 0x1a843ae48a58f1e 0x2242453c57d0ebb) (w 0x1e2433148a9913a 0x22b643c86d49157 0xa3413488af873a 0x227e44f86e89163)))) (q (q (q (w 0x21a2459c41d0a59 0x1e743b948b5887a 0x180445cc79b116f 0xeb245dc5910d12) (w 0xaa45ec481090a 0x1afa45fc46307e6 0x1e1c3b546bf8d4a 0x6b42ee86c51183)) (q (w 0x177446087109187 0x89c13e48c1874a 0x231e0e08262918b 0x1dca464c20506b9) (w 0xa341ce488d911a 0x1a2435287a69197 0x1b6c3bc86ba919b 0x233e1b387e48d77))) (q (q (w 0x234641885551079 0x21c2469c14f02f5 0x15643f948718b22 0x83c13248d5907a) (w 0x23660cb87b891af 0x2a46dc65f0c01 0x1e4437148dd85ae 0x237e08e81888dc7)) (q (w 0xe5a470c3270611 0xdac33848e386d2 0x221c2fe48e58c76 0x221e2e685910cce) (w 0xf9c1ea847f0759 0x914124867e91cf 0x23ae378870091d3 0x1c42476c5e10c15))))) (q (q (q (q (w 0xe943a488ef8f0e 0x170229fc53f11e3 0xe141ad48f38bc2 0x23de04d818491eb) (w 0x4c247cc6a70f29 0x1de439348fb866e 0x1ca63a6872891fb 0x1a7c37646dd8dba)) (q (w 0x1e5c3cc870291ff 0x240e35186f89203 0x1adc482c7990de5 0x240e4818742920f) (w 0x242640b838510a1 0x2a485c54b10a1 0x1e84344490d896e 0x233646686ee8f43))) (q (q (w 0x243e2a384130a61 0x1b6a445c5171115 0x1c1c13389118d42 0x2c04888249227) (w 0x245e2ad8830922b 0x26c3ff4919922a 0x14ca48ec8251237 0x107c02a490d921a)) (q (w 0x1ba248fc8250016 0x227c18649218f3a 0x1992491c8090cca 0x248438049259106) (w 0x1c3a494c30d124f 0x14541d2873d0f26 0x1cde3c787368e7b 0x1e7439a492b8d72)))) (q (q (q (w 0x1ae2496c7890e6b 0x1de43d146b991fe 0x99c36dc6890db6 0x1b7e35286de925f) (w 0x1e5a498c5470759 0x1a8c35e49338f32 0x1af619388088d47 0x61249ac09b0311)) (q (w 0x26c13c49378122 0xb2434a86e49273 0x1c341d246958d8e 0x6b434d86ca9277) (w 0x1b2e06a852e8d37 0x60a49ec08f0309 0x15743f9493f8206 0x250e11382749283))) (q (q (w 0x171a4a2c08f0311 0x24a41cf4947844e 0x1e74392439f9012 0x25263cc87409253) (w 0x11ba0bbc6b902ed 0x1d6c2bd494b8786 0x21d4376494d8d3e 0x2724a7c26710eb)) (q (w 0x2546237846900a2 0x9f24a9c41f0a59 0x127c41f495583b2 0xd9c3f3495790ae) (w 0x21e43cd47e786d2 0xde43cdc6890736 0x256e2c8857a92b3 0x1fda4aec9411061)))))) (q (q (q (q (q (w 0x25863fd895f8ac6 0x213c4b1c5631095 0x1f7c0a0883c92cb 0x25a6112827892cf) (w 0x16a2473c8e70c25 0x25ae308860d07e2 0x20643fa813f0fc1 0x1e963a687a492db)) (q (w 0x25be1f783f50c25 0x20f24b8c6a10eed 0x14ee3ef88510a76 0x25ce241859f07f5) (w 0x213c3c686330cc9 0x21243ba864b0d3e 0x1dd62e688870bfe 0x192c4bac8770bf5))) (q (q (w 0x18cc353884f0ee6 0x3c418689230dd2 0x9ec0db83111012 0xc74289877504fe) (w 0x156c412809b0b9a 0x1e743b047759282 0x11ba4bcc78912ef 0x17f423988770b16)) (q (w 0x1ba435387730bfe 0x6dc1888809061a 0x25ee2ad8825063a 0x9f40fc82430565) (w 0x1ee414c897b04f6 0x13bc3e681850346 0x156c412809b0a26 0x11ba4bdc5f71282)))) (q (q (q (w 0x4bc0c4497d87a2 0xcfa4bfc185025f 0x194c2c5827b03f2 0xc4401481e29303) (w 0x221c13f827b03e6 0x11bc4c0831d1092 0x25fc3e6877508e6 0x209404d85cd12f6)) (q (w 0x6223bac9410ab6 0x221e0fc833f0626 0x163c2f9847f0c25 0x1e24325866712d6) (w 0x1ba431986a7109e 0x3c418681b31246 0x7cc1888809067a 0x144c443827b036e))) (q (q (w 0x1dd4426831d0f9a 0x209404d88511096 0x61409789410ab6 0x156c41289410136) (w 0xd6c179833a867b 0x192c42782c1102e 0xc2c0e082b51092 0x3ac1898809061a)) (q (w 0x1dd618e86e90312 0xcee19f81b10675 0x1994319884f0c9e 0x144c3ba86a70f12) (w 0x250418e812f0f9a 0x61419e87ff10a2 0x18c4491412f9282 0x21242b581c10c5e))))) (q (q (q (q (w 0x205a19fc8090c96 0x19cc160836106b6 0x1a7437487970616 0x19943c4878b0d4e) (w 0x14d419f884f0c66 0x20243e6852f0a26 0xc4c08180d501a6 0x139c468831d01d6)) (q (w 0xa2c1ce43139282 0x1e3434f87050eeb 0x19c2443c18b063a 0x1e5c132861b0b5e) (w 0x1a9c34e86d50ef6 0xde41ce87010e06 0x1f340cf87df0516 0x221c332851309d2))) (q (q (w 0x62c4a0831d0c66 0xa2c489839c910f 0x192c42489138382 0xc744048887109e) (w 0xc4c0c1818b1096 0x13a433248879282 0x1a7c3bd878d0c36 0xe7438087050d4e)) (q (w 0x212431985630516 0x221c3278653109e 0x1ee418981830316 0x18c04b89190116) (w 0x212c19e87ff025e 0x156c4a0882510a2 0x182a097c31d09ce 0x22342fe431388c2)))) (q (q (q (w 0x221e3c7877e867b 0x223622382490be5 0x1ffc309860d04ea 0x21dc0db81c1109a) (w 0x1bac33183090b1e 0x1df4353869d0f12 0x21242b1861d0ef6 0x25ee42886331096)) (q (w 0x11bc238843d0851 0x12c02780b292ff 0x1734306884c8097 0x25e433149818b96) (w 0x260e2e688770b6e 0x1c043cec79d0ef5 0x205c16088e30c3a 0xce417582f306b6))) (q (q (w 0x202418e827f03f2 0x212c32888490ac6 0x1954326884f0c66 0x7fc4b549859062) (w 0x16dc42685cb1302 0x18324c0c31d1306 0x198c2c78613111a 0x21343b086a70f12)) (q (w 0xd7c10289831302 0x25ec15a82c1102e 0x213c2b18633130a 0x194432688091092) (w 0x20c4428884b0caa 0x17ca097c12f063a 0x111e309860d088e 0x67c0c1488d83fe))))))) (q (q (q (q (q (q (w 0x1d824c2c10d1303 0xce243cc39910f2 0x109a4c3c1af0366 0x26262978533087e) (w 0xe624c5c1f90555 0x20fa480c6731202 0x142a4c6c8070382 0x14cc20984671116)) (q (w 0x1e524c7c4b7020e 0x1e743b9499192ee 0x1df43cc86ea9327 0xb0430e8309132b) (w 0x23e647c877a932f 0x199a4ccc1ff07f5 0x45c005499b8f12 0x62420f899d8236))) (q (q (w 0xbcc1ad499f8a66 0x141c4cf49a185d6 0x9ec3ff499f8312 0x26960db81c11347) (w 0xe744d3c18b0309 0x26ae12181b49353 0x6224d6c7010731 0x6244ae49af81d6)) (q (w 0x9a443a83089363 0x8ba43ac2c1041e 0xd6c1af89b3848a 0x20944dbc091136b) (w 0x26ca4a0c55b1282 0x26ce1ad835f009e 0x26e641285571079 0x1b044ddc7910d15)))) (q (q (q (w 0x8444dec1ad0006 0x26cc40b49bf8412 0x964031884f10ea 0xc324e0c84b056a) (w 0x1e24376866509de 0x1b6431886a70d3e 0x12e4134862f0daa 0x25c40b800b041e)) (q (w 0x20944d9856b0122 0x23444ae884b1062 0xad44e0864d122e 0x270612c857100c6) (w 0x24524bdc57112f5 0x20944d982d7012e 0x25744e1c64d122e 0x205c4bd884f0c9a))) (q (q (w 0x9a412c884b041e 0x1a7c36c826704fe 0x18c4e083090dda 0x19cc1b0835a92f7) (w 0x1a9c285879501a6 0xc3449186e90a1a 0x1f3429a846701da 0xbfc4c7852f0a66)) (q (w 0x2094326884f0c66 0x1df24e0c4b70abe 0x265c40b49c58f32 0x264049800b1382) (w 0x213c2af8633104a 0x259442887ff0fe6 0x25ec4ae88d50c9a 0x2c25b8988932f))))) (q (q (q (q (w 0x245c0478095107a 0x24743ff84510aae 0x25ee4bd89971383 0x265e30e89950615) (w 0x260c2f986111099 0xd7c102826d048a 0xad4160881706b6 0x104c23180ed132e)) (q (w 0x15c44c785330f9a 0x213c42886331096 0x24c04c800b096e 0x1ffc3f9855f104a) (w 0x257446a864d12ca 0x25ee4bd81c11382 0x1bac33284ef0615 0x1df4353869d0f12))) (q (q (w 0x227c33249838ef6 0x187c27a84e90616 0x250440b44e99306 0x26c27482b50582) (w 0x257441888250c66 0x192c328884f122e 0x13d64bd88511092 0x9a244fc27f0739)) (q (w 0x6dc2be497b841e 0x186c15a84f30636 0x1d5e3ab877b0c3a 0x1a9c4c1c7010ee9) (w 0x4540c1818b0eae 0x22c04b87b90016 0x18cc2b188250122 0x245c4ae8831123a)))) (q (q (q (w 0x194c32a884f1092 0x214442588090c9e 0x1f7a27ac12f09ea 0x1f341bc89c7833e) (w 0x62c14583330736 0x26de16989b69393 0x1d5c35387011391 0x158c32b81150306)) (q (w 0x2474418884b0c2e 0x25c005808b0f72 0x257448b88250122 0xcac3e647578ae2) (w 0x272e32786bc9393 0x18cc3ab89cd909e 0x1af23abc9cb109e 0x1d5e3ab88490ca6))) (q (q (w 0x1d5c4e5c6550d79 0x4be27a812f10a2 0x1ff227ac3f70075 0x22b41cd47578c66) (w 0xad418d48ad84ca 0x1a343458002939f 0x1a361f383d68d17 0x484238846d0ca6)) (q (w 0x27460028009083e 0x274e08c81150015 0x11ba4e8c9d10311 0x1b2c0c449d5804e) (w 0x275e319861e8d97 0x1ee4012828b1345 0x1f7c06981a10016 0xe641b0837906b6)))))) (q (q (q (q (q (w 0x1ba435387011352 0x49c19289d1061a 0x6240758917104a 0x257446881850316) (w 0x11c4346846c93b3 0x424005841f0d1b 0x27643e689db8206 0x20944ae88d10312)) (q (w 0x276c0c449d9922e 0x245c412895d11a2 0x269c1cc49dd8ae2 0xc3437486a70e02) (w 0x27743e6832501e2 0x26944ec881706d2 0x15c4404883112ba 0x27661218230934b))) (q (q (w 0x1ffa4eec7990dad 0x277e0db81c104fa 0x274419289d9073e 0x3ac4ed818b0f9a) (w 0xd0c1b48189030a 0x245c412895d11a2 0x278613f85711012 0xdf442682a30369)) (q (w 0x2c42dc81ab0b9a 0x278e238846f07fa 0xea4365815b0aa5 0x9c1eb800b074e) (w 0xd6c10d820513c6 0x70415a87ff06be 0x1ba43b0830d0616 0xc944d487010d4e)))) (q (q (q (w 0x3ac4ed87cd13a2 0x278440b8189030a 0x4bc2b889a504fe 0x212c428895d11a2) (w 0x1d864048917104a 0x2134189c3130b19 0x172c2e6858f0a62 0x19c433181b70a6a)) (q (w 0x1e5c3c6830d0ce6 0x1a9c34e869f0dd2 0xe6438087030e0a 0xd6c0c283610316) (w 0x3ac15a82c1102e 0x1af431989b109d2 0x2124325884f0ade 0x234409788090ec2))) (q (q (w 0x20c4425885112ba 0x274a3b0c917104a 0x6243c6c10b13a2 0x4bc4128761134b) (w 0x1d864ae88d1122e 0x26a613e89d904f5 0xd424d8c3610731 0x4bc4cf49d191d6)) (q (w 0x14d429749e18ec2 0x1e5c30d8673092a 0x1c0c353869d0ef6 0xde40c583990e02) (w 0x21243ef81850ac6 0x1954328884b0d7a 0x278e326884f0c66 0x205c2b182c1132d))))) (q (q (q (q (w 0xd7442586bd1092 0x56c2a4842700a6 0x3ac283852f0a66 0x19444f18189030a) (w 0x213c31986551012 0x4bc4f088510c9a 0x147c1a749e18ec2 0x1e5437a83690ce6)) (q (w 0x1dec3bf86a70d3e 0xb6a28fc2c10c3a 0xc9c4cb46f585da 0x1954404818901d6) (w 0x158c319864d109e 0x213c32888491096 0x4bc3b088510c9a 0x11c4029800a93c7))) (q (q (w 0xd7c284811b022e 0x205c4f182b50312 0x20f42b186330a3e 0x212c4048849109e) (w 0x4bc4f088511372 0x1d8432686510caa 0x19cc4c885ba8a3f 0xd6c1af8361040a)) (q (w 0x16ec1b088c893c3 0x1a7c3ca87650ce6 0x18743bd877f0d4e 0x14d41fe89e1056a) (w 0x2132464c52f0a66 0x1d9424185b50b9a 0xff4209869f075a 0x186c238846f0efe)))) (q (q (q (w 0x18cc24a8503095a 0x19923bfc64d109e 0x2726286888b1392 0x193442786331191) (w 0x23262af88250efe 0x14bc29a83690ce5 0x18743bd86a70f2a 0x1dfc46488170582)) (q (w 0x1fcc319855f104a 0x21444258809109e 0x259446a8655025e 0x194428f88490c9a) (w 0x120c1d6412f8ec2 0x112c23485f50a3f 0x14cc2988503095a 0x1dfe0e082688ec3))) (q (q (w 0x19ca352c6a50df5 0x25c48646fb8c66 0x25c48c48c9883a 0x17d41d6848308da) (w 0x18a42e082490896 0x14cc29884b90962 0x15f24f0c12f083a 0xa2c13349e38382)) (q (w 0x279e1b4867093cb 0xad4160835f102d 0x1ee4193891293d3 0x18c045891d0316) (w 0x23544f5c1890306 0x195440489b908a2 0x27b646886511092 0x267448a842108e1)))))))) (q (q (q (q (q (q (q (w 0x1144284811b022e 0x23544dc89ed13df 0x27c609789ed91a2 0x213a4f9c41d08e1) (w 0x1d824fac64d0c66 0x10742e485c10492 0x1d86328864d0ada 0x2543dc89130ffd)) (q (w 0x14cc25b800b0106 0x62c328884900c6 0x20244ce8183064e 0x20942af87f30caa) (w 0x27de09789f10ec2 0x1164239889f0c25 0x21dc285884d075e 0x1e2c33189c90b1e))) (q (q (w 0x1a9c34e87250e06 0x14ac33787950f2e 0x27d432880630a6a 0x60c193818b10a2) (w 0x1fcc32a8809133a 0xff43b088250abe 0x27c409789f7082e 0x19544f488088f17)) (q (w 0x187a44fc64d109e 0x70444f8309132a 0x12dc00580950ffe 0x16f43c5852f092a) (w 0x212442889f50b96 0xc9c326884f0ca2 0x157c3f986551012 0x4bc4f88761104a)))) (q (q (q (w 0x9b4306478b93ee 0x163c43b87ff109a 0x1e2436c866304d2 0x1ba437686a70d3e) (w 0x26b24cac20500c6 0xd8413486d50d4e 0x205c113835b0ffe 0x265418482b50582)) (q (w 0x213c42889f500c6 0x26740c183270316 0x157c3f986551012 0x8144f88761104a) (w 0x15b4097878b0b86 0x123a4cac6510c9a 0x26b6306861107e2 0x1dec22c85750c39))) (q (q (w 0x198c3c486a70e4a 0x26b4426847910ee 0x9b43dc88170582 0x7043ff8089044e) (w 0x105c3c585c3132a 0x18c19389f707fa 0x1954404885113ea 0x19342b6884f1092)) (q (w 0x20942af87f30ca2 0x1dee09789f10ec2 0x1e2e02780510b91 0x1944326856d0ef6) (w 0x18cc274477b825e 0x194c40483270582 0x17241af856d102e 0x213c06b883110a2))))) (q (q (q (q (w 0x4bc20e85330972 0x245c41280971232 0x26564f8877b12ba 0x11142e0858708d1) (w 0xd6c0ad85530896 0x18cc27482c1102e 0x21443298809064e 0x12cc06b85311062)) (q (w 0x3540c184b9109e 0x27c4097841d0a66 0x245c41280971232 0xd6a4e4c77b12ba) (w 0x112c116855302b6 0x27242b685c10492 0x35c2598183132a 0x14cc29884b901aa))) (q (q (w 0x25c20e80911232 0x245c4ae88250136 0x1dee4f8812f0ef6 0x245c25f89e11049) (w 0x1dec0c4850701aa 0x27c4299853109ae 0x1d842af8824932b 0x27c4097895d0fe6)) (q (w 0x172431484be8ec3 0x135c4ca850701aa 0x27c409785330a62 0x26563bd87610312) (w 0x26744e4c9171049 0x6244ca8423083a 0x4bc4f8877b0ec2 0x234420e8824825f)))) (q (q (q (w 0xc9c1ce4761922e 0x26562c8899a8ef7 0x21344cdc5e10b85 0x99c1348867040a) (w 0xc24376869f0db2 0x278609787ff0382 0x1784426847912e9 0x1c9422c49758b96)) (q (w 0x21343b984790d4e 0x1c924bac5e112ea 0xa6422c8601116e 0x182c426847910ee) (w 0xebc1f583e712ea 0xeb40d585190a16 0x12dc29785430a96 0x244c3ff80950016))) (q (q (w 0x105c1fe812f0f72 0x18c3288849104a 0x60c193818b0312 0x10744048423133a) (w 0x213222cc7610caa 0x170c30882051162 0xc24146894e8e4b 0x16f42f0889f109a)) (q (w 0x2b43ff81c10e4a 0xc9c22c80890156 0x6240c180630316 0x108c4048849133a) (w 0x19342b68655025e 0x27aa22cc7610ca2 0x1954404884913de 0x26e422887610ca2)))))) (q (q (q (q (q (w 0x157c3f9445988b2 0x235420e8725904a 0x89c13c445988b2 0x22c61bf81b48ec3) (w 0x1a0245bc2c1102d 0x19f2489c63106c2 0x244464494f8bc2 0xbfc35e48c9933e)) (q (w 0x1ffc031826492eb 0xd9c40b82270312 0x1a8436a87070736 0x17f43b987770d4e) (w 0x1f7c42688770532 0x8142e585e10f72 0x170408581a3033e 0xccc2b687cd0b92))) (q (q (w 0x4bc404864f0ca6 0x1c1e193818b08b2 0x25743bbc6551011 0x2a383c3270e0e) (w 0x26740c1499f812a 0x15b42e48185009e 0x60a4f4c64d0ca2 0xccc3e689eb8216)) (q (w 0x24524f7c95d1012 0x1f340c28097127e 0x257438389ef064a 0x15b2383c917104a) (w 0x1c1a4f7c64f0ca6 0x264c31047079396 0x213443382c10bfe 0x11a42398809109e)))) (q (q (q (w 0x172c2f088170b0e 0xd7c2b089ef0ada 0x125409785c90b8e 0x264e4f684590a66) (w 0x213443388af04c9 0xeb42c384690906 0x150c48787070ada 0x27b409784590a62)) (q (w 0x19ec1ad822c915f 0x81445785c10bd2 0x246425c80d71326 0x14cc29888c9123a) (w 0x24404b809b0116 0x27b422c812f00c6 0x14c2457c4510316 0x17042f383ad0a86))) (q (q (w 0x2326238846d07ce 0x14b4498c5431261 0x161c32b86291327 0x11b41f388c913de) (w 0x140c4c9458788e2 0x11c423683e70b0e 0x27b422c812f115e 0x116429989ec8b0f)) (q (w 0x18a428381888c53 0x169c0d882da8c53 0x124411683fb06b6 0xeb404180950036) (w 0x12dc256867b0016 0x17842f385030a02 0x14cc298804f0bd2 0x18a42b685c90b82))))) (q (q (q (q (w 0x272432a86510c9a 0x27b422c812f0b0e 0x219c19e82648923 0x264486433d8ffe) (w 0x172c10289ed067a 0x172402780630e4a 0x17042f0884d10ee 0x4bc22c864d0ada)) (q (w 0xcf6248895d0ca2 0xcf42c3c0871219 0x1724027872513da 0x2574328864d0ada) (w 0x161a19ec4590922 0x150c1d64587809e 0x140c1e186298a5a 0x179c392833d08e2))) (q (q (w 0x1944326856d0b82 0x1164097849112ba 0x179c314433d93da 0x11c42e085030786) (w 0x1c94328864d0ada 0x27b422c812f12ba 0x18a6013800a8923 0x1242457c9e91391)) (q (w 0x22ba248c33d030a 0x60a457c33d08b2 0x246429988c981aa 0x1164457809713d2) (w 0xcf6248833d13da 0xd6c15a89e11011 0x161c0058099045a 0x14cc29884b70cf6)))) (q (q (q (w 0x1c9403189ed0e0e 0x172402788490caa 0x15b42e085e90922 0xcf44ae86510c9a) (w 0x142a19ec12f08b2 0x191c474445987de 0x17c433f44918366 0x3644b783550b0f)) (q (w 0x236443c47078a16 0x212c35e87f30b76 0x21244b2865506c2 0x2574326833d0ca2) (w 0xb34323870690f3 0x21e41ad80d3019e 0x8c4117808d04da 0x14bc2a183ad0922))) (q (q (w 0x14cc1fe841308ce 0x1c9419e812f040a 0x257446a84b70c9a 0x6340e0839e8e0f) (w 0x1fcc3ef87ff01da 0x2f413f88090d7a 0x19444248655013a 0x142c1fb836108c6)) (q (w 0xeb4233835f01a6 0x104c1c180610a86 0x1f34097854b034e 0x1c1c1ae8725131e) (w 0x257400584b70a5e 0x249c185439f91aa 0x1fcc46c80ed0732 0xe7c04688090d7a))))))) (q (q (q (q (q (q (w 0xd743e682b506c2 0x257432a898f06be 0x1c9446a800b0e0e 0xfde2a5852e873f) (w 0xcac07681770615 0x222c083850a82ef 0xb0409f81768e0f 0x1fcc40b87df031a)) (q (w 0x21d20bbc809109e 0x5dc3e6418d8382 0x104c233839f0e0e 0x18c32686550e4a) (w 0x2c4ae84b707ee 0x12dc299812f11aa 0xe7e46a895d0016 0x11a42a1854710d1))) (q (q (w 0x8bc1ae48af8a5a 0x26d416d81b305da 0xcf4097854b02ee 0x2574326865511aa) (w 0x64e0c987b882ef 0x222c3e681770a5d 0x4bc28088af0826 0xf3c003806311aa)) (q (w 0x1c941cf809912ba 0x1dfc4ee877c82ef 0x1ffc160820f0c42 0x212c404884f102e) (w 0xc844df450192ca 0xc3c184828701e6 0x1b5c375877f04ce 0x704310877d0d3a)))) (q (q (q (w 0xdfc1c181b4850f 0xa1c15a89b2915f 0x202442787ff0f72 0x21c00689651096) (w 0x5dc28584950a02 0xe7c04c801f079e 0x194442480630e4a 0xcf44ae86550c9a)) (q (w 0xa1e248822e82ef 0xb6a0bbc1770fe5 0x24361ae839f86fe 0x125428089199366) (w 0x13c04980510a66 0x4bc03181770012 0x195439288d5067a 0x257432888490c9a))) (q (q (w 0x26d4143890c82ef 0x12dc2568471083e 0x140632686550a06 0xeb41e1845908dd) (w 0x14bc16d854301a6 0x193432a890f06be 0x19f424185f088b3 0x1ee2486c647075a)) (q (w 0x8bc22c498f80ce 0x5dc280837f0706 0xcf44ae88d50e4a 0x4440054459825e) (w 0xd742a182869327 0x193422c82878a5e 0x235439281770a02 0x1166097833d12ba))))) (q (q (q (q (w 0x140422c841f0a65 0x23544ae833d025e 0x254a22cc1770e4a 0x11c428183c31262) (w 0xf0c4984501883e 0x205a296c4710a5a 0x1a743b185bb041e 0x25944ba830d0dd6)) (q (w 0x70419e884b0c9a 0x21243ff86551012 0x25741fe84590ca2 0x11bc45a850b01d6) (w 0x104c2a183ad0786 0x4bc4ae81770a5a 0x1d9a22cc72511aa 0x116429749538ef2))) (q (q (w 0x6c4486445991aa 0xeb445f81df035e 0x11bc00584130a56 0x140c25b84ad08e2) (w 0x195419e84590a0e 0x5dc280864d0ca2 0x4bc4ae88d50e4a 0x1a0c17d867c83bf)) (q (w 0xeb4241890d0be2 0x9e4127867c88b3 0x11640d984910c8e 0x140c256852b08de) (w 0x9e222cc4130c9a 0x9e245fc249049e 0x1a0c486c2450496 0x116429748bf917e)))) (q (q (q (w 0xcf44ae872511aa 0x2596097817703be 0x78a4bac1f104f1 0x9e413e81f1004a) (w 0x19fc178864693c3 0x17c4118887906b6 0x142c4f082050922 0x11bc45a8483090a)) (q (w 0x25942a183ad0786 0xcf41fe841308b2 0x140432686510caa 0x257446a872502ee) (w 0x14b20efc1df025e 0x5dc0ef84710a06 0x4bc4ae88d50e4a 0x19f417d864682ef))) (q (q (w 0x14240c441df8d06 0xb041a743c382ee 0x205c1cf835e88b3 0x16ec2e5820f0cfe) (w 0x18c434e87630b6a 0x158c18589970dd6 0x213c44f83270ffe 0x14c4f0884b1092)) (q (w 0x195419e812f0016 0x3ac1fe864d0ca2 0x5dc0c4811b022e 0x1e643b1439f8eee) (w 0x62428385328a03 0x14b6318867e8a13 0xe7c23885091371 0x14c21cfc3c302ee)))))) (q (q (q (q (q (w 0x11c423683e71262 0xe7c4e488d1025e 0x1b2c31481888787 0x23444e4841f02ee) (w 0x16e2284c3c3073e 0x19f434e85cb0ec6 0x248c18686310dd6 0x276c3e685130656)) (q (w 0x83c0e0818901d6 0x5dc09789a90ffe 0x23444e4841f07fa 0xcf432788091096) (w 0x205c32588490786 0x940c446eb873e 0x5dc365800b0dd6 0xe7c4e488d1083e))) (q (q (w 0x22fc2f846eb8786 0xeb44da867d0906 0x14bc258862d0c46 0x104c19e812f0dd6) (w 0x11bc46883c3083e 0x1bae1cf89c90a12 0xe0c2f884870355 0x1364340867d1212)) (q (w 0x6242978109097e 0x1b2c3348343030a 0xb044d288088e4b 0x1d9c35086f7069a) (w 0x9e43ff820f0b72 0x94c11885f10c0e 0x1a0433e83610b96 0x104c1fe8177025e)))) (q (q (q (w 0x212c46883c3083e 0x2724284846f067a 0x12fa350c39f102e 0xb0427446f789b2) (w 0x21e637b852e8ecf 0x1bac42787250d42 0x1b2c005850908de 0x107c2098177025e)) (q (w 0xe7c46889c90786 0x26a43ff4509867a 0x248c19f81b70d43 0x276c31287cd0a26) (w 0x14ac20f833d0cae 0x2024193863101d6 0x14244e481890f1a 0x5dc1cf88d10786))) (q (q (w 0x192c3b3884e867f 0x1e344048327067e 0x272446881770312 0xcfe318839f102e) (w 0x6cc17684830b0d 0x34c31482d908de 0x24c420f8413067a 0x14240c4878d025e)) (q (w 0x272446881770786 0x18ba16cc33f073e 0x6aa2c3c64b0ad6 0x1634012800b0206) (w 0x61420f856f07e2 0x195c1e2846f090a 0x14ac19f82d90b0e 0x5dc0c4878d067a))))) (q (q (q (q (w 0x152c1e189311392 0xe7c468812f0a12 0xcfe241846e85b3 0x34c12486290be2) (w 0xcf433d835b06ba 0x24c44e4841f0826 0xf0c2848189025e 0xb640bb839f11a2)) (q (w 0x11bc24281aa8d97 0x34c48f86290212 0x614498891706aa 0xe0c03081770312) (w 0xf0c20f841305b2 0x4bc284854b1392 0x1632375c39f11a2 0x12140d589db03a2))) (q (q (w 0x2da392c46107e2 0xfb408181ab0542 0x15bc392846f0c52 0x6d437589b50b0e) (w 0x19fc1c1837f00c2 0x272420f8413067a 0x4bc498854b0a56 0xf0c2848189030a)) (q (w 0xb640bb839f11a2 0xbc416d43c38d96 0x19e41ad862501a6 0x6243c682d90786) (w 0x23440bb812f0a12 0xe7c418839f1392 0xe7e081800a85b3 0x1a941a643c38212)))) (q (q (q (w 0x14262cf860a87db 0x1d8a314c1bf137d 0x1b2e2dd826513ba 0xe62375c6511091) (w 0x62c18486ed114a 0x227c0c1832706c2 0x45c0e0881706ba 0x202441886eb02ee)) (q (w 0x2462392c8310caa 0x4bc40b864d0caa 0x1c943b3c2d9067a 0x632392c83104b2) (w 0x21240c6c84f064e 0xb64031818c8f1b 0x2124404884b0c9a 0x20c43288655067a))) (q (q (w 0x138c341418d8e4a 0x23a412484910e4b 0x240c6822f048a 0x20c4326833d025e) (w 0x6cc16d418d84b2 0x13c119822f1366 0x212a119c64d0caa 0x193432880630f1a)) (q (w 0x8cc3b386551012 0x63412c833d05b2 0x5dc19e89c11062 0x18c4332418d85b2) (w 0xc3415a84ef0b0e 0x1a7c3c486ed0612 0x1dfc36a86d90d4e 0x270c25c8817041e))))))))) (q (q (q (q (q (q (q (q (w 0x212c0318657064e 0x25c0058259067a 0x15c446889c90122 0x139c48e81c105fe) (w 0x5dc0c6855b05b2 0x12462c785768467 0x213434e86130eb2 0x16ec13f828f0ec6)) (q (w 0x14cc1fe84630d96 0x1ee4031849509e6 0x213c2b188d10116 0x26dc40b820f0c9e) (w 0x2c12c82331012 0x212c4e48091012e 0xb64273891d067a 0x13ce0bb818d0ab6))) (q (q (w 0x1b5c2c3c28b04c9 0x18c2c346cb8d3a 0x205c107808b0f72 0x9641198809136e) (w 0x272404880970016 0x139c48e833d1096 0x5dc0c6855b05b2 0x1c763c8871c8eb3)) (q (w 0x50c1d2840d0e1a 0xd843ef83d906a2 0x14c433f854b1262 0x172c21986310c6a) (w 0x16ec2db861b07fa 0x1a7437987630efa 0x83c27987590dae 0x26dc42788170ac6)))) (q (q (q (w 0x4bc11988090c9e 0x96419e884b0aaa 0x25c005855b123a 0x234416c89c90122) (w 0x50e0bb818d09ce 0x60c143818b1361 0x4bc4a080d301ae 0x156c48e8259067a)) (q (w 0x25c00583270c96 0x234416c89c90122 0x2124329880909ce 0x8ce0c681770286) (w 0x24c42c783c50b19 0xd8427786810cce 0xd3418581b70c62 0x205c160887509d2))) (q (q (w 0x1c043c486ed0466 0x1b5436c86a70d3e 0x156c48e8063025e 0x192c2b7884f1096) (w 0xb644e48327067a 0x194c40484e711a2 0x6340bb81431092 0x156c48e80630b0e)) (q (w 0xb644e4808b0f72 0x1bcc0c6817709ce 0x23840f28628850f 0x1a9c0da86370dd2) (w 0xb34380838309d2 0x2504119835d056a 0x4bc102820f102e 0x247412c833d1096))))) (q (q (q (q (w 0x192c42780bf0ab6 0x24404b800b064e 0x202427382d91392 0x5dc0a188490ca6) (w 0x1b2c143412f831a 0x272404587b9025e 0x634273855b123a 0x4be0bb82d900c6)) (q (w 0x14ca0a1c6331059 0xa2c3df4177883a 0x964146818d9002 0x636433818c8467) (w 0x11c2143c5cd0ce9 0x12d429942d9812e 0x12d63c7875a867b 0x16a2274c4dd0759))) (q (q (w 0x13be305861103fa 0xaba279c3e90759 0xd7a157c2b1035e 0x24843b942b1856a) (w 0x18a64a985b88b0f 0x11c234ec4630309 0x26ec386469f8136 0x26f2353c3a50006)) (q (w 0x1922365c2b7057e 0x612324c67905f6 0xb541af467980fa 0x137e26f867c8dab) (w 0x11a201cc0390759 0x19c3d746d7883a 0x1a5634a81ac8db3 0x1ba6299843f0a5d)))) (q (q (q (w 0x1bb62ae80ef02f1 0x228a35bc7990d6d 0x25243cf470d8c66 0x1d6e34485230eb3) (w 0x101e1ff84070d4d 0xe623b1c2530cf9 0x189c323476786f2 0x24941cc477d85e2)) (q (w 0x1e3622585f28eff 0x1e3e2dd834b0c41 0x1d02400c5cd0b69 0x23bc39646b78d6e) (w 0x1a9a23dc47b074a 0x184a396c4a1092e 0xe74333827f0b1e 0xbec1ac47418666))) (q (q (w 0x25d413e486785e2 0x11bc010895090eb 0x1e7e3cf8688913f 0x1c8244ac8950e85) (w 0xc20786990dfe 0x22d62f385c0914b 0xc2a45fc1a3030d 0x1f445f48cd919a)) (q (w 0x1e8e3d1868891a3 0x117c393c7270ef2 0x235644b81788ef3 0xc2a477c36106b9) (w 0x16402a46b98d72 0x1a243d2873880ab 0x21ea484c4fd0f4b 0x1e643cf4897912e)))))) (q (q (q (q (q (w 0x19bc3cbc7970f33 0x1c5e38b83a4922f 0x11c248cc0910311 0x62c0c1491d8122) (w 0x1ce63a68738923f 0x1e9a484c0fd1211 0x248e34483530d4a 0x11a2377c70b0ddd)) (q (w 0xf5c492c46d0046 0x3f40bc494188d2 0x22e645c868892a3 0xe924aec5910aed) (w 0x1e6437947118e22 0x11ba3ccc3510de7 0x53c1a949658042 0x265e008857c92eb))) (q (q (w 0xe924d2c14f0a4d 0x8fc46047158e2a 0x1d0e3a687429183 0x13923a6c0fd0615) (w 0x1bcc1a744e581ce 0x170402984248de7 0x1d6429249b18b86 0xedc22b47598d12)) (q (w 0xd54122822c9367 0x26e6199877e936f 0x19224ddc06902f5 0xf144b9464989c6) (w 0x21ee2ac887a92e7 0xa34bc6970005 0x1a3c00146998d32 0x1a4634880028d1f)))) (q (q (q (w 0x6b2001c6930005 0x1b0c0d646938d82 0x1b0e36281ac8d83 0x6b2362c6c70359) (w 0x1c3c1d241ad8d92 0xe9638983a48d8f 0x1a2221dc7230875 0x1c2c35846898f4e)) (q (w 0x1b263c8874e8d63 0x1b32385c7910e31 0x1e4436746cd8f22 0x1a3e3c9868e8d9f) (w 0x1b1a360c7930d81 0x1e1c3c046c78f26 0x1a463c386908e1f 0x1c42361c7870d85))) (q (q (w 0x1dc43a847118f0e 0xe3b880028e27 0xe92362c7710d89 0x1d2c39843a58ee2) (w 0x1a5e3a586968e33 0x1a6238ac74b0e29 0x13643be46998dfe 0x1c8e2ae89508dff)) (q (w 0x1c52398c55d1211 0x11a23a5c5110a1e 0x5d422f474f875e 0x1cdc47e852909fe) (w 0x1e7c3d087a31292 0x1dc620289b28ea3 0x93c0d785a90c25 0x1e06277877d8be6))))) (q (q (q (q (w 0x19c43c3c38f0cc5 0x25c449987890bfa 0x1e463d1879f1136 0x22823c9c3670731) (w 0x165c45043df87be 0x9141c647a78b2a 0x254600489b49213 0x17fa4d9c89b0e01)) (q (w 0x1a5c37349c19172 0x199449684fa8dcf 0x272620989409387 0x10a24edc5eb09dd) (w 0x2776237846900a2 0x182c309824f0be5 0x1a0412985f093d3 0x27c61bb869a93db))) (q (q (w 0x27d61dc83b10d4d 0xe7245cc8b90bf5 0x1c9c22d49f79366 0x27e6027822e8e4f) (w 0x27ee1ce88830ccd 0x61a4fec6990e65 0x17344e049ff80c6 0x280624a852e9383)) (q (w 0x270a501c0eb09fd 0x26cc1cc49c381e2 0x141eb846e9367 0x28164a0842900a2) (w 0x17d2503c4d90d01 0x17042e48a098492 0x270e19589c29417 0xee4506c3b1080d)))) (q (q (q (w 0x28462f089b0941f 0x2002509c083030d 0x18cc2b1889112f2 0x285608c818692f3) (w 0x228250bc0eb030d 0x19f250cc5d90bae 0xda43cd49ed93da 0xbee17d86829437)) (q (w 0x17023adc4050eb5 0x153c1d64a1d887e 0x1a6c3b74a1f8a9a 0x137e26e84de9443) (w 0x176a511c5cd0cdd 0xe9c4d845db8ed6 0xfac1f3860a944b 0x18441f8860c944f))) (q (q (w 0x199c173863c9453 0x10c422b4a2b8cc2 0x11042134457886a 0x28be18182c6945b) (w 0x17ec30084391181 0x10c42da48c18b22 0x18cc5114a318872 0xd7c1c1822e9447)) (q (w 0x1a04313835a9467 0x28de13f80ba946b 0xd7c51cc6f506b9 0xfbc1fa88ec9477) (w 0x28fe115835c947b 0x101a520c0df01b1 0xedc27c4a4381f6 0x254606b8950948b))))))) (q (q (q (q (q (q (w 0x28641988297072d 0x19d4339863b0c72 0x11d42eb85fa8c77 0xe9c2cf89e8948f) (w 0x292e21385309493 0x293629784bf0012 0xe62447c479111d 0x1e12489c8a31226)) (q (w 0x12545014a4f8d36 0xeb2501c52f0306 0x2822528c5490a8a 0x28262e085c90896) (w 0x85e36186d1042d 0x294e25180f509fd 0x21a252ac5e30b81 0xe62434c4dd088a))) (q (q (w 0xda41cd4a5786d2 0x22d620b88b494b3 0x296e2f483830d05 0x29763d088870c35) (w 0x4e252fc3890d05 0x90c1554a61806a 0x29961b2869294c7 0x1e963d2849f1489)) (q (w 0xd6a522c4450759 0x16c0594a6785aa 0x29ae2f6867e94d3 0x22ca504ca090a61) (w 0x92411648b389aa 0x29be2b1857694db 0xa6e14d86c10dc1 0x1b8649d871d081d)))) (q (q (q (w 0x4da38ec41d1411 0x28261eb8027003a 0x11b2538ca510a61 0x137c28d4a73809e) (w 0x22ca53ac5e1147a 0x1bfc34248b389ba 0x295620a8a5494ef 0x154253cc0e301b1)) (q (w 0xa5c34d4a7b8752 0x6f42bc4a7d8526 0x18641854a7f8b2e 0x2a0e07e817c9503) (w 0x11b2274c43f09d1 0x12e42994a858842 0x21f620a887c950f 0x11a2544c4410c15))) (q (q (w 0x11fc28f4a8b882a 0x28f426f83ac8a3f 0xeac28d44df8bc2 0x11043be4a8d874e) (w 0x27a654489e88efb 0xd7a3bec77d09dd 0x22743334a8985ae 0x2a3e37282c6913b)) (q (w 0x16ea548c2b50c41 0x12e42974a938426 0xeac2f581de952b 0x7760f881dc952f) (w 0x13ea54cc3ab0be1 0x127c27c4a9b893e 0x1dfe319877e953b 0x60a54fc8dd06b5))))) (q (q (q (q (w 0x226c4ca4aa1822a 0x2a8e4818350932b 0xe9c1f48a3d13b9 0x2a9e320867e954b) (w 0x61a554c0d7097d 0x110c02f4aab8216 0x2abe35e8662955b 0xd7a558c22506b9)) (q (w 0x166c50c4ab3844e 0x8ac1af459b8b32 0x51c0a58698956b 0xcbc1b98398956f) (w 0xe6417386729573 0xa143494abb86e6 0x274452c4abd8502 0x53434b49d186d2))) (q (q (w 0xa140d64abf8292 0x105443f4ac18502 0xd74176835e882b 0x8413781dc9587) (w 0x9be2c1827483bb 0xd72562c08504f5 0x182413d4ac7844e 0x2b2e14f82789593)) (q (w 0x12f2564c5831591 0x78c13e4acd89aa 0x10c4524acf90ea 0x2b46014827c914b) (w 0x195a569c09b08dd 0x109256ac56b0c5e 0x2b5e2e485c30882 0x152c1c28a350a5d)))) (q (q (q (w 0x11bc21f84f2946b 0x23413d44f388da 0xa342c889fa95b3 0x2b6e0fb81e293f7) (w 0x184256ec1d104e9 0x94402f4adf8496 0x5ea570c16302ca 0xeb2571c1410ab2)) (q (w 0x14ba572c90f078a 0x120c2344ae79262 0x2bae361871e95d3 0x34c576c01f0015) (w 0x6bc14f896a95df 0x2bce400885095e3 0x2a57ac2ed0719 0x135c5224af781a6))) (q (q (w 0x19c2522c5330a62 0x45c0c14af98baa 0x2bf611c89bc95f7 0x6aa57fc2251475) (w 0x37c09a4b01826e 0x213424387b89607 0x2852582c28d0516 0x25c4be4a15812e)) (q (w 0x172453685c0960f 0x11b41f38a4494db 0x21dc3314a4588e2 0x70c0dd89bc9613) (w 0x2c3614787b09617 0x2c3e1fe85cb0b8d 0x187a588c6cf0d25 0x1b7c1314b13938a)))))) (q (q (q (q (q (w 0x2c5e1608308962b 0xd6a58cc54b0a61 0x135c2984a339466 0x48258dc533097e) (w 0x212258ec0050012 0xf1c19f4b1f8382 0x150c5038ae6867f 0xdac1a645438752)) (q (w 0x4240054a07856e 0x2c8e1f583d69643 0x18722c5c58b04f9 0x11042e44b258ac6) (w 0x1e43d64b278b86 0x19c3d947ad80d6 0x11723d6c7ad0fda 0x1b6c1344b29876e))) (q (q (w 0x2cae03c88988db7 0x13ea596cb1f1011 0xde43ef4b2f81fa 0x1fe409f87e49663) (w 0x17942e14b33903a 0x62c05e88d8966b 0x2ce614685fc966f 0xda41f6c3ed0d11)) (q (w 0x2cf634b86d29677 0x2540c34215842a 0x191a5a0c109167f 0x1a0c5a1c67f09c6) (w 0x2d1e0818188968b 0x267a5a4c08f133d 0xa7c13a827b043a 0x2d2e06b8532933f)))) (q (q (q (w 0x296a5a6c2f306b1 0x296e1c185e91686 0xd725a1c1a31425 0x135c25e4b4f8706) (w 0x1c96392864696a3 0x170a5a9c5ed15e1 0x6222f4c21f0bd2 0x24341ae4b55812a)) (q (w 0xbac5a6490d8436 0x19163928644969b 0x2d52392c5e10c19 0x2840c44b578236) (w 0x2d6e319885c96b3 0x2d760c2804f06b9 0x2bbe0c28aef06b5 0x2bba5afc5631015))) (q (q (w 0x14419e4aef96ba 0x2d8622585f096bb 0x172256bc22715ad 0x192c56a4b63844e) (w 0x24464898895ab 0x19fc5b086809193 0x2d960ed827a96c3 0x9ea5b3c1cf1589)) (q (w 0x6d25b4c01f004a 0x2db61518b6b853e 0x287c22289310aa1 0x87c59a4b6f89c6) (w 0xb9421a83de96e3 0x19bc2fd823d03d6 0x123a1efc5fd0ce2 0x16442fe4b738756))))) (q (q (q (q (w 0x6d25bbc28d16eb 0x4ca5bcc2a70552 0xe141ae4b7b806e 0xb7c0628a2e96fb) (w 0x178417d894e945f 0x19fc5b7868285f7 0x155c202872696df 0x2dfe2f0867e8e4f)) (q (w 0x149a4b0c9610fe9 0x122c1d64b81880a 0x22e62e688b89707 0x16da5c2c3870d01) (w 0x144c4e14b87841e 0x2e2620e846c9387 0x2e2e50f83890d0d 0x229e2b188a70f45))) (q (q (w 0x1f325c6c3f10b55 0x2e464188b8f8a26 0x9d247cc8f90ce1 0x9ea5c9c27b009e) (w 0x21b25cac1fd03ee 0x25a2436c3a70852 0x89457b4969811e 0x14ea5cbc35b06ba)) (q (w 0x1fca5ccc5350a5e 0x13403048d991b2 0x2e7607581389737 0x20125cfc0e50275) (w 0x190c1d64ba180f2 0xfd41fc813a8c87 0x13455643f58b52 0x26962ac89a4955b)))) (q (q (q (w 0x2a6a597c55d165d 0x4245a14a9b8aaa 0x1dc62ab87709687 0x234a4ddc55f1375) (w 0x157452948d38ab2 0x2a961f78aa494a7 0x296a2aec55d1505 0x155c3d24a5b8366)) (q (w 0x13ce26e84f28f4b 0x1d424e4c3a71391 0x1c09147518abe 0x155454e411f823e) (w 0x2a0e0048afe8247 0x17c23adc5570eb5 0x1aac03d4a9d8492 0x158c2bc407b8d22))) (q (q (w 0x2bfe20e8a448d57 0x1616014858515b5 0x14c5d1c2490461 0x2e4c5d14ba58b7a) (w 0xe9c2f94ba384ea 0xc6618c8188974f 0x21625d4c3b70af5 0x7825d5c82d076e)) (q (w 0x25aa5d6c1b10ca6 0x16a20ecc1d9039a 0x21b41eb4ba7974e 0x2ebe029868c87af) (w 0x8b25d8c59110b1 0x8b62e185c100a6 0x20925d9c097067d 0x27525dac7b908f2)))))))) (q (q (q (q (q (q (q (w 0x2c9c2fa4bb78132 0x164442b45f58b86 0x2eee2c888529773 0x2ef600284210d19) (w 0x2efe41e8a9b1061 0x10142dd4bc1909e 0x36426a81369787 0x87c13a40e381c6)) (q (w 0x11362268060843f 0x18445e2c4630b81 0x17b43228a6a978f 0x2f2616581b494d7) (w 0x2f2e431863310c1 0x198a37ec6c50df9 0x2d2c1ad4bcd8b22 0x2f3e15282789697))) (q (q (w 0xd7c1ae83811791 0x2f4e042827c97a3 0x2d845a28a990c8d 0x2a6600f831a8c8f) (w 0x2f56323824f1689 0x14ca5d3cba7088d 0x1e5c37d4bd787fa 0x2f661db87ec8f2f)) (q (w 0x28642cd85110cc1 0x2f76160830a97b7 0xd6a47cc8f90c39 0x14c19e4bdf86fe) (w 0x1d8e3b1868097c3 0x20125f1c21b06b9 0x1f725f2c8270382 0x101441e4be7827e)))) (q (q (q (w 0x12241d64be9904a 0x2f9e0a78be697d7 0x14010823104f1 0x5140a787d497db) (w 0x99435d88d297df 0x99436e845a8d77 0x1aee03386ba8dbb 0x184a58acb150d11)) (q (w 0x3f41864bf1890e 0x2fd6146839a97e7 0x2fde19281950731 0x6b25fcc2bf061d) (w 0x264a5fdc1e905ce 0x1e44124bfd820e 0x2d40fd82ac97ff 0x6543fa4c018172))) (q (q (w 0xc9c4fb4c038f9e 0x2a8e551852693ef 0x9ea602c53502cd 0x83c35d4c07839e) (w 0x302603387ee8d77 0x27c2605c12f1135 0x89c5be49f186e6 0x2bbe5778182981b)) (q (w 0x1722607c0410431 0x303c1334c118846 0x440e54c0f84c6 0xd6a609c26304ca) (w 0x540e44c15859a 0xca4190869a982f 0x198c33685fc9833 0x1a4c3668c129837))))) (q (q (q (q (w 0x307604481849827 0x14c260fc9530b6d 0x306438b4c21883a 0x309604c89a89847) (w 0x1a2a613c1d704f5 0x4bc59d4c298296 0x176e36185da9677 0x2cea361c9910ce1)) (q (w 0x302c3804991840a 0xda4616c3991857 0x30c609786f2985f 0x9d2619c06304f5) (w 0x6dc1394c35836e 0x30e61f38612986f 0x1a2a61dc1b711c1 0x81413b4c3d81f2))) (q (q (w 0x30fe514893084ef 0x30d2620c02115b5 0x1b343494c43840a 0x311e097879e988b) (w 0xe72344c12f0d11 0x312e13f8c499856 0x1bca626c631129d 0xa3450d46f38582)) (q (w 0x25bc22583ac989f 0x6e41844c518c22 0x51c6144c538652 0x30f262ac6931853) (w 0x6e43654c3d81e6 0x315e103820d037e 0x23821f6c20f07d9 0x161e0e08b770b0e)))) (q (q (q (w 0x3166039806d0d2d 0x184262dc63f0d01 0x13746284c5d8bc2 0x317e3c58a4498a3) (w 0xd325c1c4891705 0xbcc33f4c61841e 0x158c31042f785ee 0x2e4c118827498c7)) (q (w 0x2dba632c1cd1727 0x2a633c6111452 0x122c2844c69820a 0x199c267863c98d7) (w 0x28842ef463d8cc6 0x11ae1fe846a9443 0x27fe36f89ff11ad 0x158c3cf85010b75))) (q (q (w 0x31b603c88d28f3f 0x1e1e2c8878716e9 0x4ca637c335173d 0xc9c3eb43f387e6) (w 0x31ce24f89d698e3 0x1dea63ac6e70591 0x24241af4c778516 0x1acc0aa490986b6)) (q (w 0x26413d41558d22 0x6dc12f89a28d67 0x31d263cc27f00c6 0x2645b24c758192) (w 0x31ee14a839c96cb 0x1ae607e86b90e45 0x278a1bdc6fd06f5 0xd409b46fd876e)))))) (q (q (q (q (q (w 0x31fe18f869298fb 0x9f25e9c22717a5 0x26443a4c818132 0xee1fc803a9907) (w 0x9e24c1c89b1305 0x1fa2642c21b053a 0xccc3e34ba19742 0x73413d4c87864e)) (q (w 0xa343cd4c898542 0x24be0e0892e9917 0x1eba646c71b0781 0xe641458c8f864e) (w 0xc9c4d94c918736 0x32562d186129927 0x28b602985bd1459 0x218a64bc4230b8d))) (q (q (w 0x1da264cc7e506f2 0x324c3f44c9b8d16 0x20bc07e88069927 0x32760a486a6905f) (w 0x59a571c6a315c5 0x232c64c4c9f80b6 0x2f245ef4ca18732 0xbc40da4ca3836a)) (q (w 0x327e1c48c9e994b 0x329e2a280e702c5 0x1aea654c0e50261 0xe1c0b246bb8516) (w 0xcdc5304cab81ca 0x406357810094c3 0x27da357c3670f55 0x168c5f84cad851a)))) (q (q (q (w 0x18cc4284caf8552 0x166e2cd86009963 0x95a659c0590169 0x95e02d82230bca) (w 0x6d22f2c1c11751 0x20125d4c38106fa 0xe1c0da4cb5864e 0x32e62a58682996f)) (q (w 0x2e265dc20f1785 0x111a65ec27f00c6 0x58a65fc60d04a6 0x1a5a1c5c38b04a2) (w 0x1a9a0a8c15102a6 0x83c4ba41538932 0x2a6c0b7852492eb 0x102c2944525893e))) (q (q (w 0x7f44d54cc1829a 0x33160e086aa9987 0x331e40e820f10b5 0x1f7a586cb0d1039) (w 0xedc42a418f831e 0x332e2f0822c9993 0x2aa2666c78b1779 0x152c297835b0a86)) (q (w 0x333e11585c89553 0x17fa668c5a1088d 0xa40f0459b8b36 0x216c5e58b2499a7) (w 0x17345ad4bcb90c2 0x335608c8a1296b7 0x2ca212ac2550899 0x1564660444d8ab6))))) (q (q (q (q (w 0x156e0d086788ab3 0x95a594c0d306b5 0x6cc5354257854e 0x157e2af8b2a94d7) (w 0x1de2554c3851551 0x155429247798aae 0x95e1c082568a4b 0x2c6a2aac5571701)) (q (w 0xea45b9455780a2 0x2dce5e588549657 0x12fc26b83ab1495 0x9240da44d79312) (w 0x2e060db831a9497 0x212a5e5c243045d 0x242ab4cc18b9a 0x335e0758bc08aaf))) (q (q (w 0x1ea25eccbd90fe9 0xa3c3de4cd98a26 0x2a66dc20f198e 0x2eb418d455b8ab6) (w 0x14ec3cb4bad85da 0x2dd229dc84f10a2 0xb4c0054cdd8b9a 0x2a3e0018a8e99bf)) (q (w 0x1fca5d3cba712d5 0x2ef20c7c7b9031e 0x158c47c4ce18126 0x28641ef48f98c66) (w 0xdbc09f834e87bf 0x338e10d81b49433 0x2d765f08b5d04f1 0x98a4fdc33313f5)))) (q (q (q (w 0x2a6c5dc4be1851a 0x33960d08aa09773 0x20c2673c1a3127d 0x22445f4ce98caa) (w 0x33ae0408bbc917f 0x33b61ae83831945 0x328a63ec33718f9 0x2bba651cced0442)) (q (w 0x337c1ad4ced870a 0x2a160408a8499df 0x33c606f81a50261 0x287c64f8cb702c9) (w 0x32de06f8035006e 0xd7a608c2291821 0x33ba679c22705a6 0x13d40984cf5870a))) (q (q (w 0x23c46f44f5826a 0x33e60cf89ea99ef 0x2f3a539c05314e5 0x26845d64cfb80fe) (w 0x318e24f8c62975b 0x31ea679ccf30015 0x276c1d64c7b8662 0x266c1228a6a99fb)) (q (w 0x11042774cff9996 0x34064ee8469074e 0x11fe1d5847f19f9 0x33f615181cd04e9) (w 0x226e44d87011225 0x244e4cd82451995 0x14c681c0091635 0x33ba682c35d19de))))))) (q (q (q (q (q (q (w 0x19ec61f4d079562 0x168c01c83fa987f 0x168e28f84688073 0x2f0a212c4630849) (w 0x2345e74d098ac6 0x2e401b8bea9a17 0x16403f804b194e 0x11ba5f5c2a519f6)) (q (w 0xc745c04d0d890e 0xd7402788de9703 0x128c0a948df9a0a 0x341615d8b0a82a7) (w 0x3092687c1f90565 0x7e46714c2583ae 0xaaa688c27b04fa 0xc5c1af4d13844e))) (q (q (w 0x345e1f583d49a2b 0x1ea268cc1c111c1 0x46c50947a98336 0x346e15c88e09427) (w 0x1eae0cc819d0f55 0x1f423d4c7a90f89 0x6223e8c7bf033a 0x18b41af4d1d963a)) (q (w 0x2ec12680609a3f 0x90c6894d21816a 0x18442e1860b03fa 0x348e1128ace9a27) (w 0x622692c78b0309 0x1eac3d44d27812e 0x1eae0978c928f53 0x64e3e681930fe5)))) (q (q (q (w 0x286a649c1950f99 0x4bc44a4a1b825e 0x6543e248958aaa 0x2fdc0768872832b) (w 0x6743dc40ed825e 0x70436d48738f9a 0x6f418646db825e 0x6440ca43298652)) (q (w 0x2fde660884c832b 0x31b641e8c6d0fe5 0x83c0a283671545 0x4bc42587df17d2) (w 0x1f7c0c887f2828b 0x3306152827a9547 0x34a606f81070265 0x29ea695c5e11451))) (q (q (w 0xcbc3494a7b874e 0x34be14683969a5b 0xe72698c95d0fe9 0x4bc3cd4d33990e) (w 0x4bc64389b28f37 0x34d603c86da9367 0x34de3dd81c10f5d 0x3342671c2cf19c5)) (q (w 0x2ac454f4cd1835e 0xd74671835a953f 0x2b160ed8ac49563 0x2a671cbf710a1) (w 0x15845364d39844a 0x34f647783989a77 0x34fe42a81c1101d 0x21544078d350ff1))))) (q (q (q (q (w 0x1e8609787a09a6b 0x1d624fbc12f13ed 0x2dbc2774759825e 0x4bc0bc4d418bc2) (w 0x5f6097817c82f3 0x5ea27cc12f09f1 0x4bc0bf417b825e 0x149e097852682ff)) (q (w 0x13f2291c12f0a45 0x4bc27f44fd825e 0x13ee09784fa89ff 0x116a294c12f0a51) (w 0x4bc22e445b825e 0x117e097845e88bb 0x256244cc12f1131 0x4bc3864959825e))) (q (q (w 0x233609788cc8e1b 0x1e42451c12f1145 0x4bc4494791825e 0x1e8e09787a29127) (w 0x248a4e1c12f1385 0x4bc46a4923825e 0x115e097845691ab 0x22e2501c12f1405)) (q (w 0x4bc45348b9825e 0x29760978a5c914f 0x1b72454c12f1151 0x4bc48b46dd825e) (w 0x1e5e0978796922f 0x27021f6c12f07d9 0x4bc62749c1825e 0x1e7e097879e989f)))) (q (q (q (w 0x24ba58ac12f1629 0x4bc3cc492f825e 0x32b60978cac8f33 0x1bca645c12f1915) (w 0x4bc4ca46f3825e 0x14ee097853a932b 0x260a44ec12f1139 0x4bc45d4983825e)) (q (w 0x225e09788969177 0x224a097c12f1135 0x9e43ff489b95c6 0x350e39c84fc95c7) (w 0x78a495c92b09fd 0x9e26a2c2790042 0x1ed2620c2751882 0x19c0be4c099812))) (q (q (w 0x352602c81629a8f 0x5a26a5c07908b9 0x4fc0bd416981a2 0x132406586a69a9b) (w 0x35460f482629a9f 0x11400a81e915f9 0x5ec13382650186 0xb9435f86df02fa)) (q (w 0x354e2f68ade95fb 0x17726aac1a10305 0x304a6abc20f14b2 0x2bf41cd4d519aa2) (w 0xe5a57ec709073a 0x1a5c0d6831f06c6 0x6e40df8207041a 0x1c2436f826704ca)))))) (q (q (q (q (q (w 0x356e4b781329ab3 0x35760b188690275 0x357e09988690179 0x1a22057c0af02d5) (w 0x358e0bf8d618d7e 0x18ea565c08f1595 0x1a2460587090f2a 0x2046594d6586d2)) (q (w 0x359e61583969967 0x248a6b4c933188d 0x19441ea4d6b841e 0x10926b7c50b1adb) (w 0xfa436b4425887a 0xc5c55a43e987de 0xc5e4f78ad7128a 0x32026b8c1d71189))) (q (q (w 0x3544c44d7383ae 0x35de48681b49aeb 0x1d621a0c9a10681 0x4fc35c4d79893e) (w 0x35f624f85289af7 0x14a26bfc2a30ffd 0x326c2ef46b78d6e 0x2dc02682549937)) (q (w 0xbdc0da4d8188da 0x361615a835a9b07 0x8bc4fc8005175d 0x2ebe6a2827493f3) (w 0x14ba6a2c563109d 0x82c64d416982d2 0x27bc56a4d878426 0x2db43ff4ad58c5e)))) (q (q (q (w 0x3240238d0496db 0x362601f868a9a0b 0x1fca52fc5ed14bd 0x1adc4694c939926) (w 0x127c27f4d8b829e 0x363e03188989b1b 0x364640b87930fbd 0x20243e6896701d9)) (q (w 0x2dbe2f08b6e81db 0x364e2e0843d1361 0x1dca6cac2b50e99 0x34f26cbc6011816) (w 0xa344154d99844e 0x36761da85769b37 0x18c4336867f1059 0x169a6cfc3610b96))) (q (q (w 0x3bc27d4da183fa 0xa642ff40ef8a26 0x31244b888da9b47 0xb0446648db8f46) (w 0x369e39c84fe9b4b 0x224a6d4cd690ce1 0xa346244dab8e72 0x2c4e5898c469b5b)) (q (w 0x14dc29485591939 0xee41d889490a72 0x10143a88c470eb6 0x1e40bf43b1893e) (w 0x5fc22a84fe8ea3 0x23f43d149498a52 0x36be243861091fb 0x23ea314c6290f45))))) (q (q (q (q (w 0x1a22018c031021e 0x36c614588fb95fa 0x2f26d9c5a10c25 0x5926dac05d0912) (w 0x58a6dbc3610a6a 0x9c1fd4db981be 0x36f613f89f69b77 0x36fe0d881b30559)) (q (w 0x1e8a1e9c02307a5 0x17346d44dc192a6 0x37161298ac69b87 0x371e1b0863116c1) (w 0x37262bc875d0f45 0x1a526e5c0d705b5 0xc2418682e1018a 0xa4c38486ef0732))) (q (q (w 0x37366248689052e 0x1e6a34ac2e10d29 0x11942c64dcf86c2 0x19fa232c27b0c26) (w 0x266a433c37f10ce 0xf9c1e94dd1844e 0x7446d9827b0b1a 0x302c45543d38b42)) (q (w 0x9fc2c788849157 0x11ba442c6110c16 0x11ba0eec58d03ba 0x10143144db38116) (w 0x37566b0817a9ba7 0x19d26ebc4050a51 0x336c5864dd99ad2 0x1dc2586c26704d2)))) (q (q (q (w 0x1e243a0477191fa 0x11d438b47418e02 0x192c4f04cdb88ee 0x16326edc2251506) (w 0x2e326eec64b0ade 0x377e2c68609172a 0x162e04d858b159d 0x224a6f0c3670f35)) (q (w 0x378e1db8d439a86 0x245a6ecc3691bb1 0x17844a34de58c66 0xa4414a8d2c928f) (w 0x1e4a696c39b0732 0xc541af4de78322 0x37066e085ba9bd3 0x48c27e882f0fe1))) (q (q (w 0x37ae21c85da905f 0x37b640486bd0615 0x28e655a822b1471 0x294251aca351551) (w 0x14bc2e58bf71452 0xd6c102862d0b72 0xe6413f836106ba 0x1c2435e880913ee)) (q (w 0x193c3d189530d12 0x1a7446c4aa99096 0x172c5fb8daf0c22 0x347c297469d8316) (w 0x19d42dc8535040a 0x1e5413f83930d3a 0x212c3d189531816 0x1fca34ec3fd1552)))))))))) (q (q (q (w 0xd6c57782b50e9a 0x62c34e839706c2 0x1a2438486ef1552 0x193c40483fd0d7a) (w 0x1fca34ec64d1062 0x14ac50184ff02e6 0x1d32501c18b092a 0x26243f980530562)) (q (w 0x117c0318a03030a 0x1ca439c86ef076e 0x224c344818b104a 0xff435e8aa90d3a) (w 0x1934418864f1012 0x2382158c64b1092 0xd8415a839718f2 0x14c22f835d06be))) (w 0xff4412842b076e 0xd3b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(24,6752269527285920596103),(28,4888595568657767060404891605606545),(29,1049431081818857606),(37,6494024117452704669832),(42,7453250304036706566283),(61,23575750664013640577925126),(87,544756790596415182150296567953),(113,64382089098022985047105672),(118,65893172486485229078577183),(119,1540278906819698713),(128,118477903405421912725274630),(143,963870386419859607),(145,12618090910408166268998),(151,1139531657909829664),(161,1135020363647705166),(162,579421832443488136436658954287),(168,1824007880823758854),(169,34759827421229969580310534),(170,27202970889757340920266758),(180,8117553784115227156620),(187,129207314825423),(188,1288047087694594070),(189,1288047087694594062),(190,1288047087694561294),(191,1288046537603203086),(198,131953073455153),(199,86871888756769),(201,86871620321313),(202,85772107784223),(214,222104838832168),(236,8892393593657189851303),(238,574474002033364376239985836209),(239,1139543762471190740),(266,17531121683048928624328710),(267,32038452888361113923944458),(271,1058442681200779430),(278,8707921672960638042284),(281,131951059410991),(298,130302598029450),(299,8892389092256384262289),(311,1049465718582927530),(315,792729752825872427),(323,14020088508102268911676),(333,33851841631294956146851856),(343,131953275027600),(344,73450877604215149808558205),(364,932356186828955783),(379,139104060121269),(381,1139543212648267957),(393,596758434119240261596547211430),(395,71032435610619941236367519),(396,100616522424462),(404,1396172513025007638),(413,12416630936),(414,133605361377482),(415,1085481323139809415),(416,102816753713304),(445,37478951172067865624117276),(453,623988277693617491513454076052),(463,716156463526002822),(466,220457719136328),(472,37783175096029308653264927),(481,87421443301514),(489,596756922740528242234702028969),(491,4746653365566915461945481910894726),(495,4237642504136466491769222900821201007961079848),(500,1058466323519627465),(502,481918149437308975),(505,65289705903524282327285908),(506,70428415323580756971954324),(507,139102919475357),(515,27506161805062804009533446),(522,1058459725644292241),(530,981899631356141706),(541,124523344331401877609070604),(547,9298244509318241452204),(550,12322888959833724805134),(555,1504253408134668358),(556,11585073225236054728730),(557,1504246261309063182),(558,1504246261309030414),(559,1504245711217672206),(562,596757225156504630374375481510),(565,936862535235256395),(573,3099417838839076028432),(575,9335137995264959815880),(584,1612416766616289350),(602,3449191),(619,73148646149317541103812746),(623,1139543212648243404),(626,73752592536779443454320793),(628,121510599155912),(631,1085497268005109960),(633,995414828620832910),(634,455612715245090992391564951686),(636,1540279456911474758),(637,1540279456911474710),(638,1540279456911376406),(639,1540278906820018198),(640,3416427),(644,1085497268072218825),(655,132505379938511),(657,1558296054712647754),(658,7018560508610361091499881717309471),(659,1558296054712582170),(660,1558295504352788506),(662,139104060145781),(669,1135040161635336252),(671,3431499767861029175324),(673,139102919499964),(682,12765628834750780792858),(683,1089991520709369995),(684,12765628834200420605963),(685,716158662213771398),(686,10551929453568162258958),(687,355810211233259542),(706,128106460790951),(707,4169450606046654906415),(709,62569253788949747051257990),(717,111225787599517254211239984),(721,1085484072322023622),(749,33853944816841031007174696),(754,108202698242195238399959087),(756,1139539913509036205),(762,9298240006267967209642),(788,59380809154602),(797,114859759342609027713007676),(798,113652751979875015265288244),(801,1139545409590984885),(802,1103514965451964596),(803,76473487395749536770457772),(804,16443482301),(828,87971601719435),(836,432),(837,213856219643910),(838,8486466158039661658246),(839,216055242899462),(840,218254266155014),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,3724660061096604326186566935287793223073202231),(847,932356186829086879),(848,8633913987295756763182),(849,3514655),(850,3547451),(851,3099395317538511470598),(853,13208386729564038815782),(855,702640710801121296),(856,3547417),(857,932341891634348167),(858,2629919),(859,1292583126337929242),(860,26296202859679909463449626),(861,32342123247850964247633937),(862,1491001),(863,3547423),(864,216057524879400),(865,1634875391997739068),(866,220455571390504),(867,216059672625224),(868,3187043),(869,17833685210871661313736710),(870,3186983),(871,3186987),(874,133603213631658),(875,1058466322915647686),(876,6715263390866586460175),(877,463901001343385614),(878,24181431311148993462222862),(879,3547439),(880,32039633624114613744893962),(881,3186995),(883,168776242905094),(884,14698561741),(885,1761382),(886,10551929440923711389721),(887,3547447),(888,3383611),(889,517946946456313882),(890,1089975025887764626),(891,1103514963975757970),(893,1711436585595797564),(894,108202661326189092844003375),(895,16443400371),(899,7933045819780329840787),(900,3547457),(901,3187015),(902,68727194976312),(903,3252597),(904,218258695880776),(905,3285347),(906,222656742391880),(907,224306009833544),(908,3318099),(910,9298240006267967594703),(913,10551929453568162258970),(914,1139543212648366256),(915,481935193277063182),(916,3514703),(918,27506272503542194532073478),(920,396364600662482975),(922,3383639),(923,3449175),(924,3514711),(926,3283907800872843280408),(928,15201202598601981952025),(929,3514715),(933,222657078026316),(934,11437373169657520209951),(935,114363102478407),(936,10551893420373029634070),(939,1134993975368638494),(940,50583642456090),(941,481935743771099215),(942,3481959),(944,1058448728581857422),(945,139104597278893),(947,1441220603993653277),(952,3948067152569081397327),(954,1441182670238515217),(955,1761334),(956,409871001766641678),(957,175925551824928),(958,76171219020333936612565192),(959,4612203980767074123808),(960,76171219020333936612573384),(963,113652604369893079082917949),(965,129207784038539),(966,1135037413930541228),(967,7505387856700126030729720984199195),(968,563013732679909480),(969,1441184320109936669),(971,68727195009084),(972,32989308600346),(973,4026925088),(974,3383667),(975,517972787932512298),(976,420),(977,424),(978,4243215057748501389391),(979,3874280172425214066732),(980,85772108693537),(981,819741997626818590),(982,927828394320977935),(1000,1080947483117223969),(1011,138548934582331),(1024,13356005721448725102666),(1047,6937123890990246386647276030976070),(1075,1139540460647653546),(1076,14832836817),(1077,113813010628689),(1078,8634058125027780444298),(1079,1612398074985767010),(1080,13577587343757813801040),(1081,10201727009),(1082,96218677321870),(1083,15435964521),(1084,9039994588188481601682),(1085,10551947470165694996502),(1086,1058459725644046478),(1087,932357836364963985),(1088,3449209),(1089,3088705),(1090,8892393607397057691680),(1091,3449203),(1092,102260688543771),(1093,119311441690777),(1094,76171219020309195453202601),(1095,1657386792259280913),(1096,1693417239149863000),(1097,428),(1098,481935743771074586),(1099,409860003831472150),(1100,17594266599438),(1101,409845160357371918),(1102,6980042808),(1103,62871780463815627778539664),(1104,3099395317540793450536),(1105,7785349176),(1106,32039412254177976394047494),(1107,517972787932479526),(1108,63779258556504),(1109,7785480248),(1110,2213825487468602064910),(1111,139100906021032),(1112,1139514622124327080),(1113,1058466323519676623),(1114,1139539913509396685),(1115,102262299353139),(1116,563012083009781840),(1117,62129319837744),(1118,116562259992721),(1119,788217356233130129),(1120,7464233777429623068099558614106184),(1121,37480722275684918531293224),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,8634062628074900676755),(1125,1441214006924009504),(1126,30790016974870),(1127,1080949679992578107),(1128,716156463458951307),(1129,10551947470165694996494),(1130,17594266632214),(1131,11142315338119512449038),(1132,10604380193),(1133,508955691529404448),(1134,1094477525801844870),(1135,599229174639565999459586367622),(1136,170427993702438),(1137,1441220604195176496),(1138,1711436585125765173),(1139,72846340956976084891861126),(1140,139104596893867),(1141,2629947),(1142,1139543212648366288),(1143,12550750269),(1144,191870416814152),(1145,1139543212648317130),(1146,139100771729565),(1147,113811198836895),(1148,37783175100541705447243826),(1149,216198622784774158),(1150,335),(1151,3449143),(1152,4612208486565724749856),(1153,2842939),(1154,3416379),(1155,2580767),(1156,1135009922515615900),(1157,121510732996732),(1158,102816082665614),(1159,139102919450829),(1160,3481903),(1161,76473450479738993235148974),(1162,716152614698401870),(1163,68727262249052),(1164,113810125013131),(1165,113810124955694),(1166,932356186828955787),(1167,10671538209),(1168,3383607),(1169,32438948806682),(1170,114363102478471),(1171,2629943),(1172,3383631),(1173,1292580927314640918),(1174,3088727),(1175,463901001410535438),(1176,139103053766856),(1177,3416445),(1178,113811198828694),(1179,113810192195723),(1180,932341891634380959),(1181,213310893555784),(1182,96218006151307),(1183,87971601784979),(1184,8486466158589753508040),(1185,1058448728581857446),(1186,96217938968715),(1187,9335137998013403193519),(1188,57496048109911269118111202800784588822),(1189,968388282987126926),(1190,1896072624640409638),(1191,1139544862318485724),(1192,1053958323832209555),(1193,3481963),(1194,1040432130981970062),(1195,8929260079443331440723),(1196,68722698223645),(1197,1612350795918393382),(1198,1612350795918622790),(1199,8633787858466026315806),(1200,8929278100442668883998),(1201,128650578813027),(1202,936862535235461255),(1203,119857236664347),(1204,842269899086880907),(1205,1085497268004847784),(1206,8486340030308973068315),(1207,132505715417264),(1208,3481969),(1209,8892371093803075444872),(1210,94904624852840169098043423),(1211,3383659),(1212,37783175123059703584325706),(1213,11142315338119445266446),(1214,1040445877024571527),(1215,8634058125027579117706),(1216,87421711753366),(1217,30789479956497),(1218,118208171581593),(1219,12416630957),(1220,1053962723422486666),(1221,833263249520951440),(1222,8486484158686758821927),(1223,79167991570447),(1224,94016633266226),(1225,968358042658816138),(1226,62129319903288),(1227,13208332681418425622535),(1228,65289669010057027776749704),(1229,1139543212648317098),(1230,118208171532426),(1231,8892118868581690892434),(1232,12550873269),(1233,96768164479022),(1234,12765561280205473407007),(1235,10671472673),(1236,8633913992245169733770),(1237,98967926169768),(1238,8892393606303452627088),(1239,10671472663),(1240,8707921672962785788108),(1241,100065759166496),(1242,1053945129088696458),(1243,851278747542053002),(1244,522465939313393689),(1245,10551893412126692425745),(1246,1918659564040838266886),(1247,32340684347767820887670790),(1248,563012083009585200),(1249,522465391034163225),(1250,3416435),(1251,88521357598748),(1252,8486488679886492393677),(1253,1761337),(1254,933945),(1255,828762947891413043),(1256,4611951757196500664346),(1257,100615985488010),(1258,936862532081139847),(1259,1666400589322010674),(1260,1053944579265749130),(1261,9335137995265026924744),(1262,8634058125577939419334),(1263,765690008891220007),(1264,8486322025257252348046),(1265,13208332681418425950255),(1266,1360112928539418638),(1267,1711436585663037499),(1268,9298244509318241714379),(1269,100616052662425),(1270,9335151511563212128460),(1271,1859767),(1272,224858516987944),(1273,1058466322848465038),(1274,26297235985448724523532298),(1275,3691380768),(1276,70730646913613844503167147),(1277,4169428079801643827225),(1278,186368428949510),(1279,1072104436920664117441204715567),(1280,14765744211),(1282,579425459663930110651060027592),(1283,11585118260682304167978),(1284,569517707961641409315949715604),(1285,9298240006267967471818),(1286,225331384385924658206408327174),(1287,27506272508047443628711954),(1288,76473450479738995181469900),(1289,968361891486376071),(1290,932345738918355079),(1291,87971601694743),(1292,11585118260681968443421),(1293,68723436552224),(1294,1062978719844114637),(1295,139103053611165),(1296,37480832969660159670714408),(1297,14020088509202183315548),(1298,8707921672962785788105),(1299,132506990485703),(1300,132506990485680),(1301,113652751979875015265550420),(1302,130305953980587),(1303,1378133375638200343),(1304,1630361895557636173),(1305,9335106446426121814154),(1306,1139531116610805917),(1307,7674566190327676338225),(1308,8929282580404407255179),(1309,1089973926376063122),(1310,1139543212648243401),(1311,129205234262155),(1312,7748434238013615292563),(1313,1845914700889494800027447644577810),(1314,120410416431246),(1315,13577366650333038239821),(1316,9298244509318174605513),(1317,130304208887976),(1318,599233709292125307270466224332),(1319,205062408601640),(1320,121510733349021),(1321,12618090908207934595091),(1322,1085496717980852429),(1323,1441220604195176480),(1324,1441220604195110944),(1325,1139543762403811501),(1326,63779392733266),(1327,1139543211641249949),(1328,65288746528717261354746001),(1329,797232803033186448),(1330,1747430194484248616),(1331,133603280773303),(1332,53199119357155448965939336),(1333,1139543762806472877),(1334,8670987639222433071242),(1335,13208386729564038815814),(1336,120410080870557),(1337,114363102224523),(1338,1139543212648243414),(1339,9335115471769533120691),(1340,7859258829188820549779),(1341,121510666248348),(1342,224857711607857),(1343,1612345298024587305),(1344,93696068076206599713513494),(1345,1089973926376104075),(1346,1058460275534078091),(1347,133605361270931),(1348,133603213525139),(1349,1058460275534569670),(1350,14564376781),(1351,17531416866987303042629638),(1352,1666430276136091730),(1353,13355924648406880313355),(1354,133605428519059),(1355,1139543762806735053),(1356,6789226075724599910535),(1357,12618090910408166268950),(1358,1080994218401956011),(1359,1094478076094832774),(1360,100616052662419),(1361,10604478497),(1362,9335137988668561154249),(1363,1139544312226742453),(1365,824246703410585742),(1366,111611974123661),(1367,206720400785512),(1368,1094478076094832808),(1369,129205167079599),(1371,1842004685268148230),(1372,175930249486368),(1373,14020966716625668972576),(1374,213308745850927),(1375,1824007878944710662),(1376,222104838873135),(1377,12550840490),(1378,1040428282691068039),(1379,129205234262191),(1380,8892380109248801398926),(1381,8892118868581959327883),(1382,981904030141407378),(1383,8486322025257252274310),(1384,896312544523829383),(1385,936862535235526815),(1386,9003105611336935686322),(1387,71032730812578761746538634),(1388,932341891634348177),(1389,1049465169229701254),(1390,1040428282691272873),(1391,1085497266528559277),(1392,66498447071048940081250442),(1393,96768432914478),(1394,9335092953221707718855),(1395,139102919475400),(1396,1085481323207401670),(1397,181972664418344),(1398,83022926962826),(1399,103366643679391),(1400,1085497268004839597),(1401,13356577678601401155658),(1402,1135011021960085660),(1403,98416425255046),(1404,14020088509751536091181),(1405,118208238706835),(1406,15975096566455256473614),(1407,129207314800782),(1408,534845713499540787448108941448),(1409,65288783381671362860073107),(1410,114912857038895),(1411,1040445877024710791),(1412,1693479911514054712),(1413,31131758528153741401669642),(1414,747788327911460538984306098190),(1415,129204025663563),(1416,164380478373928),(1417,63779392602162),(1418,26391433527334),(1419,11437499272096421175334),(1420,139102919409821),(1421,1089991520709853330),(1422,963870386017198219),(1423,126447528566823),(1424,716156463526068362),(1425,1049465171377447046),(1426,13651113095330943262770),(1427,129207784546474),(1428,103366643605651),(1429,117112015798416),(1430,126456051392551),(1431,12617969311018801094687),(1432,10470006845),(1433,8855274911783164182555),(1434,1085496717980573866),(1435,7674638245172531699743),(1436,1657386792527921199),(1437,68723436568618),(1438,164378196393990),(1439,788217906391597191),(1440,788217906391621767),(1441,87421443252359),(1442,1139543762470928564),(1443,87421443268750),(1444,96217938935951),(1445,986399381686542483),(1446,102816753819818),(1447,139100771688618),(1448,995415378779332754),(1449,1139543212312354989),(1450,96217938968711),(1451,118209245339783),(1452,62266099893245867210129542),(1453,8929278042715557077101),(1454,8966104026350548803723),(1455,8486321992267675230262),(1456,9335151511563211866284),(1457,1058470170803527855),(1458,1040445325188653191),(1459,792729753027223687),(1460,96768768532615),(1461,1085466478122492072),(1462,132503232192558),(1463,9335137998013873062076),(1464,1085496717980590253),(1465,916151800327122249307646722098),(1466,1657386792527913008),(1467,1657386792527913007),(1468,132503232192657),(1469,65289410570967669760229521),(1470,139100771664029),(1471,1139544862318485692),(1472,824256598410469415),(1473,132505379938449),(1474,1139544860908757149),(1475,13355929156955920621615),(1476,1058466322915647630),(1477,9335151509361906786461),(1478,131957033410728),(1479,10201276503),(1480,14362542169),(1481,8633913992795529773222),(1482,128104850071694),(1483,846779546028138630),(1484,138552559239261),(1485,918845935957803149),(1486,7969822190145161461783),(1487,65288783476248604570755208),(1488,7600878300365559554063),(1489,8744810635517526139046),(1490,130305752514731),(1491,76171219020333934464827560),(1492,103916399558813),(1493,9298194954321929101383),(1494,57128644883333045166456966),(1495,8486322025807343861928),(1496,1135033558256984169),(1497,1085481323139948679),(1498,113259362263121),(1499,936862533691826311),(1500,6937183316945289473972841579470870),(1501,1053968764226060393),(1502,8671005660219421343883),(1503,12618554848791562485782),(1504,12618662937388286410774),(1505,13355924648408021327914),(1506,8707921672962181816463),(1507,72846488553454369823391887),(1508,842273747646120104),(1509,1053939631262097546),(1510,1693417239149862968),(1511,1085463728873414798),(1512,842273747042107549),(1513,8670811983992216232071),(1514,76473487395749536770457777),(1515,14698561611),(1516,8486430102296889712670),(1517,7626495531045867648397989466505256),(1518,11437499272096421175318),(1519,139100771754162),(1520,1360149213027319846),(1521,103366643802285),(1522,8486430115490425069607),(1523,981870484633411611),(1524,119860592730187),(1525,596753294081258281509347008651),(1526,70729023428980979902242951),(1527,711654509138894875),(1528,1085495067438088337),(1529,11437373169657520111647),(1530,1441214007192444960),(1531,131957099831405),(1532,11437247068317056942099),(1533,1819518574713471015),(1534,118207768879242),(1535,113252852031503),(1536,594274089419844137426158207116),(1537,1035914785915191329),(1538,846764701413113949),(1539,792729753027199111),(1540,7895918111459421577231),(1541,413),(1542,1139539910891790493),(1543,747805852612901954708832616486),(1544,1058470171944280203),(1545,6125540256393235927987932551790632),(1546,103366643851411),(1547,10847144907794660253719),(1548,224853953536044),(1549,931042135330205494972193898544),(1550,96218006151313),(1551,1914089222441812010),(1552,129207382008015),(1553,3099395317541129084972),(1554,70729798237272470224715911),(1555,824255500577259655),(1556,1751932692720738310),(1557,321),(1558,4026990624),(1559,68723436617760),(1560,32989308665882),(1561,96768768655375),(1562,96768768688167),(1563,792729753094307879),(1564,1085495067035623600),(1565,170435509936178),(1566,1751930493697449994),(1567,9335137990317962666160),(1568,8597218666330316988586),(1569,96768767647783),(1570,162181455118376),(1571,416),(1572,3758489632),(1573,11878727712),(1574,1139543212648267893),(1575,563012079788089376),(1576,1085489020795486384),(1577,1396146124410445865),(1578,17833574498879822037737478),(1579,2176963526717933445159),(1580,1823983689688825871),(1581,1139544311153205436),(1582,1139543212648169648),(1583,8670987648569691422859),(1584,11585037196439035723823),(1585,111829881547431942942285874),(1586,70729023460506727251017897),(1587,1139543212715114672),(1588,824242854582894726),(1589,1085497268072161425),(1590,86446239594474299149639712),(1591,65288746582760457151651976),(1592,100066027577372),(1593,13651153627726515724338),(1594,34456525915544701768908806),(1595,1441182120482701329),(1596,3288653839),(1597,175924612169745),(1598,65288746528713412862705809),(1599,1747427995192492072),(1600,932341341542989959),(1601,932341341543014535),(1602,842269349196734606),(1603,12215058489),(1604,824254950418817166),(1605,62126433886240),(1606,14462706763836066160646),(1607,100065222270992),(1608,11806735941475158581280),(1609,10604445729),(1610,1085481872895901865),(1611,1062978719373934731),(1612,1135039057962598461),(1613,307042983687456023622700843014),(1614,225330477396380492665574211590),(1615,9335043388333549133969),(1616,96723363809133159824875552),(1617,1139513522344231051),(1618,134702188298408),(1619,8080633258976881090700),(1620,55617266144289887205113992),(1621,9335043392731595645081),(1622,62126098341920),(1623,1085481323140030609),(1624,16912392307),(1625,62871780292669494613074056),(1626,113261912113209),(1627,76470461755878146359566473),(1628,1139540462795194525),(1629,109411734719758510718410799),(1630,7674566190327541407759),(1631,9298244509318241558704),(1632,1085463728604979342),(1633,128105185681579),(1634,108203104088588605979025455),(1635,8855491099955487432747),(1636,8855473044873370263623),(1637,76473450479738993033724076),(1638,8671005666816961405067),(1639,1058470170803527819),(1640,9298244509318174343337),(1641,1035937327380496551),(1642,824246703410520199),(1643,12618662937388286926936),(1644,684626314170916880),(1645,1837530776011939919),(1646,13577366650333239762992),(1647,842273747645841542),(1648,8671005660219421614219),(1649,138554573144173),(1650,824246153520504977),(1651,87421443268753),(1652,1499222),(1653,8671005660219421368459),(1654,1139513520800653469),(1655,846779546564903046),(1656,55616380669045303061651592),(1657,8670811988390866665606),(1658,9334894775043202564230),(1659,968374536943952011),(1660,100615985537177),(1661,1085463728873414795),(1662,1085468127255675049),(1663,76473487400253688703828142),(1664,72846414743955678869184710),(1665,1089991520709853323),(1666,2332732142737570950374980342571035),(1667,846779546565206150),(1668,109412029908202684592807978),(1669,1085481321395208337),(1670,1085481322938507406),(1671,1080965627274166416),(1672,6899915548466227757198),(1673,72846488553454369890590864),(1674,102816619511959),(1675,1049465170840576134),(1676,1396172513025081391),(1677,1396179110094872614),(1678,7896026206101245640843),(1680,515044717463179285298995609736),(1681,69520134529876093897367686),(1682,1058470167984726155),(1683,113810125013127),(1684,65289927079803932852248712),(1685,1139543212648112304),(1686,1747572581306990609),(1687,1441214007192518703),(1688,108207347069414087638695966),(1689,1441251946517626912),(1690,594280738806936846278479700010),(1691,8486322008206566809616),(1692,842269349062525062),(1693,8670879544034477555811),(1694,1441254696504721440),(1695,8855473083357954695207),(1696,9335137998015282348220),(1697,48384350666774),(1698,133048088453219),(1699,10551749296938616537105),(1700,8117288054694178070667),(1701,12322785372643577421855),(1702,10551803340134145040398),(1703,28110587807869520008265734),(1704,6125540257300004097690147737665578),(1705,1139543210836074669),(1706,87421711728785),(1707,60486364449180741083376461566812971040),(1708,130868396936808676827742222),(1709,596747853951963501626255376520),(1710,517514552912656480700996878472),(1711,4482848325663525781442146834940040),(1712,287),(1713,17044175241230),(1714,563012082002886715),(1715,4026990640),(1716,381),(1717,481917599077490714),(1718,968387183005720710),(1719,65289927305010855409795206),(1720,8670811988390866698375),(1721,932345739925078151),(1722,8634062628074296598666),(1723,842272098110210190),(1724,517964540790104090),(1725,215419400557778545337688121373),(1726,12765664862997775466522),(1727,132503030800430),(1728,586846450401634976841080094856),(1729,1139540460513362088),(1730,12617998387),(1731,2515296122368783587787465577086982),(1732,1751915099662180358),(1733,27506087995559712257204238),(1734,12618090910408099020822),(1735,78617229123606),(1736,1441254145809383456),(1737,8707921672962785812686),(1738,11437787517865735675935),(1739,62129386946608),(1740,11806974655902626807840),(1741,1080977165501472815),(1742,13208337187768711700553),(1743,927805851984052285),(1744,131957033582769),(1745,1657386792527724561),(1746,517946396499173398),(1747,1932092074401251350),(1748,68727262249020),(1749,343),(1750,62126165450784),(1751,1085497266461343889),(1752,211686776752971790),(1753,936862535235395729),(1754,72845344589573134576918664),(1755,720662261974933565),(1756,8117288054694513631372),(1757,70125667467947568205463687),(1758,11878719520),(1759,131953543487662),(1760,58830449360938),(1761,563013732679901244),(1762,1067482316853862573),(1763,9335133493862006169661),(1764,57181517660198),(1765,1089987120515678387),(1766,34458555084417158242156576),(1767,12683968544),(1768,9335137998015013806255),(1769,486447589735653418),(1770,17594266632206),(1771,12765628834200420999194),(1772,68726725247035),(1773,6899902034916955766923),(1774,1053969871657287846),(1775,571996610170284746407102693518),(1776,32438814507037),(1777,463919145969901590),(1778,68727195140188),(1779,1441184320109928477),(1780,102816619511975),(1781,33853944816850376856010792),(1782,170436516528150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3c15a8d190ffd 0x14029805106be 0x193c404864b1092 0x144414c847a9407) (w 0x26545ba85fb0a1e 0x1df44268bf710ee 0x10a41d3842d087a 0x19a434e84511406)) (q (w 0x1af432688311012 0x1bbc38488930e52 0x193c60587730d12 0xac4216c64b1092) (w 0x21343188b088563 0x10fc220847f0cfa 0x21445018429074e 0x20c4404842d0d3a))) (q (q (w 0x224c39486bd0c9a 0x1e2434486ef0e12 0x192c424864f1816 0xd6c324852e885b) (w 0x1e3221fc6250c46 0x2bd2220c2530cf6 0x2a158c8510562 0x21d223fc4271906)) (q (w 0x213223fc47f00a2 0xe5c13f828d187e 0x70447089210e02 0x6d4158847f0ffe) (w 0x1af4404864b1092 0xb3c16b82b50c9e 0x10b431686e90a5e 0x161a158c35506c2)))) (q (q (q (w 0x25ac3ff884d19c6 0x6bc1258383175e 0x21241aa84410562 0xad432788090c96) (w 0xac6216862d0a5e 0x23a44b58ce30c51 0x6bc10282430492 0x18941ae884b0c96)) (q (w 0x308a23fc35b07fa 0x22a4331850f0a22 0x338c2e7867f0c62 0x1e8c3c489530b72) (w 0x25ac42688771816 0x81412282430492 0x193c4048235035e 0x192c424864d1062))) (q (q (w 0x14b467145879096 0x213443b8b750cc6 0x2c52296c64b1092 0x1ffc10786238382) (w 0x9fc127852d15e2 0x1dcc32786bd1012 0x192c4248c0b0f12 0x26bc3f9452d9096)) (q (w 0x1b6c5f9830d00c6 0x2ebc3ff820f0382 0x6bc34486ef0a5a 0x1af41fe85871012) (w 0x212c3258849102e 0x1896327864d1062 0xef4144803f0d95 0xfb44ad8b150f32))))) (q (q (q (q (w 0x213410781c10db6 0x94c5d7896b0ffe 0x189425a83610496 0x6bc40b85870f42) (w 0x193c40483fd046a 0x192c424864d1062 0xe0c48442899096 0xa2423f82b10702)) (q (w 0x338c47c42898366 0x2124428884b12d6 0x35c5cc87968563 0xad415886530dea) (w 0x21441b0884f06be 0x338c36188008563 0x21444b58633109a 0x11fe42588490ac6))) (q (q (w 0x6bc1c083830561 0x914129824b0512 0x15e461a87fe8c4b 0x1e846e084b5041e) (w 0x158c4b5884d10ee 0x30ec13a46299092 0x1a241f686ef0ffe 0x194c404862d8582)) (q (w 0x189440b86290c93 0xd841258253048a 0x213c1fe884b035e 0x18b442546258512) (w 0x2024312835d102e 0x1a76144884f0ca6 0x83c2dc85cb1689 0x2c5c0db82750ffe)))) (q (q (q (w 0x1a243d186ef12a6 0x1a741b488510d7a 0xff40d9835d102e 0x2024312884b109e) (w 0x2aba34ec2890ca6 0x16e45fb860d0b1e 0x302c3d1878912a6 0x214431982051096)) (q (w 0x1a74124864511d2 0x213c1fe81b30ca6 0x1e1a34ec6250512 0x214423f8ce30c66) (w 0x25ac322884d11d2 0x92431281af0366 0x25dc3b987651102 0x21242b182050b76))) (q (q (w 0xa2442783fd0d3a 0x19fc671447f9096 0x9d42e581d90c8a 0x14043ff85b5175e) (w 0x6cc6e08c47041e 0x11fc4248563035e 0xff442786250d3a 0x2142361c2891096)) (q (w 0x18742e58633168a 0x311c28089c50b6a 0x1b0c40b8359056a 0x1a74424856308fe) (w 0xa2442783fd0366 0x1ffa23fc6251096 0x83c671869d853e 0x14044258dc10b6a)))))) (q (q (q (q (q (w 0x13b44eb46c3988e 0xb04374c70d119a 0x194c41888090d7a 0x1b0c2b188490ca2) (w 0x205c1fe8c47138a 0x191433f885106ba 0x11fc121884f049e 0x6cc42582890c4a)) (q (w 0x11fe319861c8513 0xaec5858d5111c5 0x297430e80cd0582 0x214446b86330086) (w 0x19fc38089c51222 0x302c62387a3162a 0x370411a81b30c8a 0x90c1ae8817041e))) (q (q (w 0x9fc30b824b049e 0x11c441246259096 0x18c2be86fd075e 0x1e8c49781c10eba) (w 0x193442488091062 0x1894427864b0c9e 0x2122312c27f0512 0x1b0e329864f1a8a)) (q (w 0x19fc35e86e910a1 0x194416086451062 0x158c1ae8849102e 0x1b0c40481b30c2e) (w 0xc22374cc47138a 0x7041ac82b50d7a 0x192c2968849102e 0x1a2437786e9109e)))) (q (q (q (w 0x2024121824f0496 0x212c3ff86250d86 0x62c57788d88c4b 0x14b4404881713ee) (w 0x189414e827f0c9e 0x90c1ae452d8496 0x370a3b2c24b0deb 0x19fc428863306d2)) (q (w 0x205c3c3c84f0c8a 0xa7c426852d0eca 0x6cc125824f0c4a 0x2e1c3ff424f9096) (w 0x19fc13a85cb0a5b 0x18c4319885111d2 0x18964e285010c3a 0x26f42dc80471245))) (q (q (w 0x1ffc1b1820f18a6 0x172c1248ba30c5a 0x14041a1824f046a 0xb0447081b7188e) (w 0x18b642586890dde 0x19fc374899110a1 0x20c407b862d0c8a 0x18942b188490ca2)) (q (w 0x23846f681b7002a 0x311c0d982ff0582 0x212c12786890dde 0x1644426462d8c2e) (w 0x6dc428857914d6 0x271430e86250c66 0x185c3d1875d188e 0x172c10985b68c4b))))) (q (q (q (q (w 0x2134349896b0d16 0x15e41de85910b2e 0x140411a81af114e 0x21243d1875d188e) (w 0x191631989e6877b 0x29ac4b588510b96 0x14b2374c617035e 0x21343c385cb1746)) (q (w 0xb141de81b70dd2 0x20c442486250576 0x202432a86530d86 0x1e541a181b30c5a) (w 0x93c62385011816 0x212a1dec6171096 0x34141a8452d8c92 0x9d43ff820f07da))) (q (q (w 0x24143ae8579036e 0x213462387a310ee 0x21244b586290ac6 0x212c11a81af0a5a) (w 0x9141298361049e 0xe041584351877a 0x6bc1ae8b4f04a6 0xd4440b8617049e)) (q (w 0x127c6c289d68563 0xef64e28851107a 0xef45a582db06b5 0x311c32886531062) (w 0x16da1dec617168a 0x21244b5856319c6 0x2d146238501077a 0xac410282450492)))) (q (q (q (w 0x6cc30b8351102e 0x93c144884b035e 0x7041468b148563 0x13c44ad43518ffe) (w 0x281c0d681bd0652 0x265448286ef0e96 0x1a2445c842f0eba 0x161c3d186bd188e)) (q (w 0x8141a8821b102e 0x20c43278809046a 0x21dc42588490c9a 0xd46158884f0c96) (w 0x17944ad874f1049 0x1e8c45c875d08e6 0xd445d787ff0382 0x20241278289035e))) (q (q (w 0x212432688310c9e 0x213c32588771096 0x16bc13443518562 0x11c423980630bf6) (w 0x256c41283af08d2 0x24443ae85e50af2 0x1ffc0e087a312e2 0x18c435e88aa877b)) (q (w 0x21441de8baf11d2 0xa240d7887706a2 0x20c43278809049e 0x213c32588490c9a) (w 0x1ee21a8c84b0562 0x11c4243806313ca 0x15ec41283af08d2 0x23821dec1c10bca))))))) (q (q (q (q (q (q (w 0x1a2a296c359056a 0x1a4c06280ff0086 0xc3418486db0b72 0x205c35e820f11ca) (w 0x1bbc1de85970a5a 0x1e5428089110eba 0x302c62387a30d12 0x21445d787ff0382)) (q (w 0x17b42e582530492 0x20c41a8884d12d6 0x193c32688491012 0x6bc158884f0c96) (w 0x93c144884b046a 0x6bc2f6896a849f 0xac616089228513 0x2b721a8c3cd0b19))) (q (q (w 0x249c52b43bd8546 0x131c25543cd97ba 0x234a296c4fd09fe 0x31540bd457b9ac2) (w 0x3e418f832306ca 0x2264624879b0d7e 0xd8c34945878d12 0x16be0ba8c3d069e)) (q (w 0x23544668c2918fd 0x1a2435286cb0b5e 0x108411485c88b5f 0x189611f8dea8bcb) (w 0xc8c03780750b5d 0xe6c1ce858706ca 0xe622c3cc0b0e02 0x79c0f58309068a)))) (q (q (q (w 0x18b620e8c5e8c53 0x192600489511311 0x23b2361c1a516f5 0x32e2374cc5d03fa) (w 0x7c4462474f870a 0x31a213cc22704f2 0x1442124765821e 0x2be05880ae884b)) (q (w 0x351a058c07908bd 0x36bc4d84787832e 0x1e362f08c5d0912 0x200607e892b0ab9) (w 0x9d2434c86918a1 0x22ae1658cfd16d6 0x3632469c9631091 0x110c5cd48e5876e))) (q (q (w 0x2dc123822e91d3 0x2114592884091f3 0x21346718b389083 0x187c24f8840908b) (w 0x24160c6879a9083 0x32641cd47d18fa2 0x171e20d85c69247 0x62c5518d4911b1)) (q (w 0x24ae03c87f4924f 0x23624b1cbb51099 0x170a4b5c18b0166 0x11e422e4977844e) (w 0x13f607884fc9323 0x25524d7c02912fd 0x4744e98ce10452 0x31940da49558136))))) (q (q (q (q (w 0x11c421e846e93cb 0x7846698964887b 0x19c66c8c0883c3 0x279e4c187b892cb) (w 0x17c654e8b4f0be1 0x280e04a81190311 0x43c0e983370635 0x2dc01781a69553)) (q (w 0x21c19f41a78172 0x2b765948188956b 0x2cd2577c3f71545 0x151c54b4af18446) (w 0x87610e8aca8a8f 0x25da565c0091ae9 0x5b44b24b099b8a 0x17be2f885ee92cb))) (q (q (w 0x35ba01cc3a90071 0x139c41745f1821a 0xf4e15183d2905f 0x28e2246c3a90919) (w 0x6945f54a398012 0x5160a2883c964b 0xe259ac23b1aad 0xeac24640398916)) (q (w 0x2dae1e383ac891b 0x18ba129c2530be5 0x1a4400443f887e 0x26460345f3876e) (w 0x20060848b548c5f 0x31d25aac3270fd1 0x1d341b8803f0022 0xe642ae872317e6)))) (q (q (q (w 0x2dee38486bf0dde 0x2be25ccc27f1865 0x31cc3f8436d86da 0x2e6e602852295f3) (w 0x1e6c5d1c28b0f71 0x234c6e44bb590e6 0x255a5f5c849109e 0x210658989c51082)) (q (w 0x2fde56b878b04f1 0x364c3088cc30c15 0x5922f1cb270bc6 0xcac451438b8716) (w 0x301e1c28a9e980b 0x1fb4411814f1025 0x30ce0a78dd69847 0x27a215c0510855))) (q (q (w 0x374a04fc0070012 0x20f4412884b19c6 0xb7e16f8c74986b 0x30ee0c581671545) (w 0x2aba46dc29911b5 0x200a557c84d10ee 0xc9c4074803864e 0x31565e687f498a3)) (q (w 0x295a2f1c5e31421 0x41c6784c5f864e 0x31a64458d2898cb 0x31225ffcbff0fe5) (w 0x1e44154c7f8666 0x41c06c4c838ff2 0x1f641bc881e9933 0x19045c247e78fce)))))) (q (q (q (q (q (w 0x2e161db84f8903f 0x292e2e08a4b0b91 0xb04294890306a5 0x2e943064903893e) (w 0x1d8604d87611272 0x24e62df826b1bbd 0x24e413e85890b85 0x2b2434f87610c0e)) (q (w 0x20aa303c09b15a6 0x3f43fa469f9992 0x66c3dc47619016 0x2b4e01789398fbe) (w 0x1a4a65cc29d11b1 0x7ac33a8abb047e 0x1a0a55dc39b0732 0x330e50f83ad0bd6))) (q (q (w 0xa74664c2a10369 0x334e21c853e853b 0x58266cc1db04f9 0x36ac54d4ce181be) (w 0x1abe03486ae9537 0x25723bdc77b1019 0x34161db8cfd8ac6 0xbd609c82f50265)) (q (w 0x20540a08bef0fb1 0xd9c3ed414197ce 0x205610787988fb3 0x2bf25f3c1970f6d) (w 0x2fbe11987bf032e 0x2fd61cc8bf518a1 0x34663fc8bd91a61 0x17fa68fc4791b45)))) (q (q (q (w 0x2d41574d31851a 0x81458a424d849a 0x2fe607b8bf89a8b 0x7a60f781e90af1) (w 0x238a0f7c54d18b5 0xfb458a87010602 0xc061b4820f1816 0x316e3e681990fbd)) (q (w 0x231a5afcb5f1019 0x151c26f4d47841e 0x22cc1f483ac9a93 0x355e394845e9167) (w 0x358662e86e90555 0x2aca369c6d30431 0x28745084d6f91ba 0x13c41864a1d8bc2))) (q (q (w 0x15a43aa8c19113a 0x1bbc3d1875d0af2 0x2f146b044f18d12 0x80401d4bc58bc2) (w 0x1efc0cb87f88077 0x35d60ec827a9833 0x36360c58a151925 0x14a2437c58f10dd)) (q (w 0x349a6c9c49f029e 0x2646b84da38232 0x26864d08d109ae3 0xff4424879f1095) (w 0xc6c01384711a23 0x26464082050596 0x37160eb8d710ca6 0x21626ebc64f1635))))) (q (q (q (q (w 0x377e2dc879f0b9a 0x65c5ad8ab917b5 0x1ef43fb885f16ea 0xeb42628ddf10a6) (w 0xac1aa83c717aa 0x194c13f82050636 0x1f3c6018c7e96b7 0x11cc3008bbb0f3e)) (q (w 0x254c5ad810f176e 0x1e8c38487730f12 0x7ec42686891816 0x37140da81e50546) (w 0x9fc640821b040a 0x35c4329809904f6 0x104c42781d70c9e 0x280c4d08dd707fa))) (q (q (w 0x20c4327809903ae 0x904575840c8f9f 0x19c57e440d8866 0x1fee3fd87c11343) (w 0x26fc1ac84a31521 0x158c3cf81e9040a 0x311c4e287a30eba 0x8d46048d510ff6)) (q (w 0xd74102822f04ca 0x31243cd82e506c2 0x1a2436f87ff05fe 0x2c6c6d183fd11b2) (w 0x2e8c32787cf001a 0x26820f4c7cf0ffe 0x1fdc0cb82358516 0x368c34481e90f7a)))) (q (q (q (w 0x2c6a0f4c7cf0ffe 0x193c0f484a3883a 0x128e32784a283d3 0x21e4243848113d9) (w 0x121425189310c9e 0x1ffc1028d728903 0x212c4698d310b6e 0x194c671884f109a)) (q (w 0x21e626a81328f9f 0x1dcc4a984810f9d 0x11cc2438c0b0f46 0x2bca240c64f0946) (w 0x1f3e426884b11a6 0x8144a98bd10552 0xbc3cf80bb0f46 0xff46c6884b1092))) (q (q (w 0x128c32980871636 0x2a8c327884f0316 0x280e0f484811b46 0x2f2a47ccbcb11f1) (w 0xc6c1ae82cb1992 0x31243cd831d06c2 0x2ec05a827f00b6 0x11bc014801d004e)) (q (w 0x23bc6454a91810e 0x3322575c7ff11f2 0x2dcc575827b190a 0x271404382b50596) (w 0xd02579c653188e 0x26d418d827b0542 0xa400e802715e6 0x21c54881a508de)))))))) (q (q (q (q (q (q (q (w 0x2ad43be43418c9e 0x128c3298b1b0682 0x280c0f484810c9e 0x2ad43be846c8683) (w 0x1f823bec653010e 0x1f3a548c85906f2 0x1e0442787a312a6 0x104c4be864f0946)) (q (w 0x21c2408925078e 0x1e06002800703d2 0x1e7c198832f137d 0x215441b885b14a6) (w 0x36023e7c8610ff2 0x1f3a430c4ef16f2 0x224c39c825915d6 0x9ec1aa8bd48f9f))) (q (q (w 0x21843e787ff1902 0x1e0451a8d210316 0x74013831b0596 0x341d783c70052) (w 0x25f4251864f1b46 0x120418e89250826 0x1400381e9010e 0x120449283fd08de)) (q (w 0x1400381e9010e 0x328461387fe8f03 0x1a24624870904fe 0x21c50183410efa) (w 0x1425184810f02 0x91c1ae4341800e 0xd840d38061048f 0x2a8c6248c2d04fe)))) (q (q (q (w 0x12043c080871b46 0x1c1a0890f000a 0x2df454e874e80c3 0x243c00384a300c2) (w 0x312c0d340618682 0x13bc51a82551546 0x21c6d18061156a 0x1432984810f02)) (q (w 0x140f48341000e 0x16f45a64061800e 0x10a45788d13036a 0xe9c1e3848315d2) (w 0x15b403085a9000a 0x169c32981ff0c9e 0x1fe20d3c65303fe 0x170c2e585fd17de))) (q (q (w 0x1b7c3b98265040a 0x1a246058063012e 0x1ffc0c6846f13ba 0x18bc1d383c707e2) (w 0x15b42d385a51b42 0x1ee20f4c58f0c9e 0x1a2446c87f3046a 0x215c4ab862084ab)) (q (w 0x234c42743418aee 0x29bc41a43418682 0xad41a088331072 0x464015831b075e) (w 0x311c3ae89c504aa 0x8045ca87ff0f46 0x193c43685a903ee 0x69c00286530b1e))))) (q (q (q (q (w 0x9543ff434180c2 0x9561a080970132 0xd063da8db10fdd 0x12063db8c730f85) (w 0x2be43fe44838f82 0xa2c11a87fb0947 0x1a2462389c50906 0x26dc5548bb48b4b)) (q (w 0xcfc5b785a906c2 0x144cd8bc51ac2 0x2e4466b433f8ffe 0x7dc1008aa90056) (w 0xfc43048bc70b52 0x169e2b680610c06 0x169c237889f1531 0x1ce419f85a5056a))) (q (q (w 0x69c0f48af11126 0x193c329856d00c2 0x236412a8d710ffe 0xd066048340867f) (w 0x35c43ff88d9067e 0x804015433f84aa 0x4645d985a903ee 0x194c0f4833f012e)) (q (w 0x26dc6a041f780c2 0xd0219fc0051336 0x368c19f896b0b4a 0x16a418d81fd056a) (w 0x8c014801d004e 0x1ffc02f81f7078e 0x9546b88a5515e2 0x15b4030800503d2)))) (q (q (q (w 0x8e0d3864f0ca6 0xa60c58a1511b1 0x31520d3cbe70fe1 0x164460d41e98eae) (w 0x7a40cb87bb0f86 0x8cc0148c4883d3 0x86c68741f7863a 0x2640eb8c8104f6)) (q (w 0x213a0fbc1f70ffe 0x1c24624839703d2 0x302c3c487730d12 0x9564208c4683d3) (w 0x215c4328cdd10b9 0x211c32e8122867f 0x224c39c82550c66 0x20cc67e88348247))) (q (q (w 0x2f540f4833f0246 0xc6c15a83551b46 0x9c0d887730eba 0xacc60587a3075e) (w 0x9ec10d897f04fe 0x75c6408d71109a 0x18432780050132 0x1ef2091c1f70ca6)) (q (w 0x25820f4c7bb18c6 0x127c31081e9032e 0x318c3fb4255834e 0x7a2159c7f50fe2) (w 0x8d43db41e99342 0x368c12a82b303d2 0x1a240c687ff1062 0x194c0918c47138a)))))) (q (q (q (q (q (w 0x193c427864f00c2 0x6dc6a2835883d3 0x9c4bf42558636 0x26ba159c005003e) (w 0xad4159831b0042 0x7dc030800503d2 0x172c6988c1883d3 0x8140c585c3142a)) (q (w 0xd8458a84730f36 0x9540db81d303c2 0x1ffc327856d0636 0x7866058773031a) (w 0x6341b080290f35 0xff45568b9a84ab 0x11c400e82028567 0x18c15982039496))) (q (q (w 0xd74102822304ca 0x213c0c781a7093e 0x7dc011818b1062 0x1d0c157818d0ffe) (w 0xb2c34486df1126 0x48c0f48255062a 0x18432786530ada 0x120c03384a2834f)) (q (w 0x1fec10185bd168a 0x81413280631812 0x311c4e286890dbe 0x7dc01181a706ba) (w 0xad4157818d0ffe 0x7a412a83150596 0x193c329856d0246 0x1f42011cda300c2)))) (q (q (q (w 0x16f42ff835906c2 0x19c3fc41a78b96 0x21c43fa40678f7e 0x25945dc87b68407) (w 0x19c6cb82030f0e 0x170c10282651812 0x11bc2388473034e 0x7c08c810f004e)) (q (w 0x7a401181e101d6 0x1a8c39c86df0ee6 0x63444986891816 0x1840fb81230ffe) (w 0x8e32786530ada 0x1ee411a8da30fe5 0x19e3ff80290d12 0x312418e8bc90635))) (q (q (w 0x9fc640821b0247 0x9c0eb827b0546 0x264030800512fe 0x8c0338d710052) (w 0x19e0c68c488047 0x213442489fb0f99 0x121c0c6cd8d1722 0x1ffa0d3c7ff0046)) (q (w 0x302c3a0418d831a 0x6343e68d8d1722 0x69451b418d834e 0x5d44b3816f15fa) (w 0x1fcc24f8d7d09fe 0x1a2439c8743109e 0x11bc1d783fd1126 0x121c492802f090e))))) (q (q (q (q (w 0x1840118b43010e 0x1ffc4188061107a 0x2daa0d3c18d0c9e 0x29840158a8d09c2) (w 0x93415681f10062 0x21c017810f0176 0x1dbc59885dc83c3 0x2ddc21b82410d36)) (q (w 0x2d144918a911176 0xd7447c85ad0b7a 0x1dcc3ff82ad03ca 0xd846df81a51816) (w 0xe74492879b05ca 0x1a24384800504fe 0x69c0f0818b0c9e 0x6340118087005e))) (q (q (w 0x9fc3cd83610dea 0x8c0d381e10316 0x23a449241e9831a 0x7c4128824683e3) (w 0x7840d281e9016e 0x8c043802f034e 0x21dc6cb418d831a 0x11cc0f0c84d051a)) (q (w 0x194c3ff81a7031a 0x32146c68122831b 0x9c644827b04fe 0x2f4c030800512fe) (w 0x8c043818d03ae 0x2f2419a831a80c3 0x18408781239356 0x3204644827b190a)))) (q (q (q (w 0x8c043818d03ae 0x18611a86888047 0x27520c6c73909f5 0xcd465441a7803e) (w 0x4cc26e80ae83d3 0x92c05a88bd01ce 0x146a057ca6900b6 0x298401580e7078e)) (q (w 0x2bc0da81d30062 0x195450a8aa303d2 0x62c0148087005e 0x147c6804029821e) (w 0xc626d88788057 0xfea057c0051849 0x3632019c3c70066 0x6c407440298052))) (q (q (w 0x2e444dc40e9826e 0x4de06a8176821f 0x74e00280931a45 0x7a6222844b0c29) (w 0x7c65598af5158d 0x16aa0fbc2991891 0x69a100c3f90402 0x197c1ef4203890e)) (q (w 0x17d2123c32f0662 0x22e43fc424d9612 0xa643de42518ffa 0x212c44a882484ab) (w 0xabe3288830855b 0x7da159c0eb123d 0x1dcc46041f7832e 0x936113824c862b))))))) (q (q (q (q (q (q (w 0x52446a80c70a51 0x29aa19ac8930e86 0x230a19fcd611aa6 0xa8c2324341886e) (w 0x23121e3c5a103a2 0xc321efc025003e 0x16245b843f98656 0x28644838d4c87f7)) (q (w 0x119628984fc8897 0x2dba241cc3f129d 0x3d44a444a39a56 0x14c4bf44dd8942) (w 0x161423744e188e2 0x128c62e44fd84f6 0x13f627e86128947 0x235461683471199))) (q (q (w 0x14b6399852c8a37 0x350a2c2c3a713b5 0xff43c745a58a26 0xfdc2a584950a62) (w 0xaf424e86208b4f 0x1da43b5868b0e22 0x7b42fc85df1442 0xf740218013047e)) (q (w 0x1b7c3558269162a 0x27143d1875d0d12 0x158c6e08433188e 0xdbe1b78796857b) (w 0x213a24ec6331b85 0xe5430045f58c9a 0x310c1a645f98cc6 0xb0437786a5162e)))) (q (q (q (w 0x192e325884e8bfb 0xb0458b825b0699 0xb045008b128c9b 0x1f340788bc08deb) (w 0xb0c15c89be8e67 0x1d3e1d7846a8e83 0x16a41d483eb0055 0x16a6365834c8057)) (q (w 0xc3c3b5c6ef0d11 0x19ac52e477d856a 0x1e8c4a985b50eb6 0x9e46bb4781880a) (w 0x135a13cc2271586 0x2a2442747878aae 0x16ac0ff813a8f6b 0xe5444e413b8402))) (q (q (w 0x1dcc2cc84770c02 0x1e46ea42019816 0x16ae07887cc8b33 0x29723ddcbbb10b5) (w 0x1f0e24f87c18c66 0x1f3e29c85d7122d 0x116a26ec14909b9 0xa7c10f47d1941e)) (q (w 0x15603f8054843f 0x213a327c64f109d 0xb4442742cf859e 0x1906320884e85a3) (w 0x15ba3f8c8dd109d 0x18ac427456f8c2e 0xb6e30b82da8c57 0x213a260c6170981))))) (q (q (q (q (w 0x12c4427463f8c7e 0x12ee30b84ba8963 0x130a25fc617097d 0x12e442744c38c2e) (w 0x189e313884e8973 0x213a32bc6170cad 0xb5c42742d585aa 0xcf619e884e85af)) (q (w 0x15b237bc6170ded 0x185c0ef456d8c2e 0x1fee30b8a4c83bf 0x2a5a419ca87109d) (w 0x2a5442748358c2e 0x210630b8a829073 0x29aa42bc61714b5 0x185c5a2485d8c2e))) (q (q (w 0x191e30b864690c3 0x155a29dc6170a75 0x185c67f45578c2e 0x151e30b854690cb) (w 0x237a438cb5d109d 0x185c68148798c2e 0x227e54f884e912b 0x213a461ca67109d)) (q (w 0x1b5442748dd9562 0x135e30b84d68dab 0x213a46fcad5109d 0x185c51c442d885a) (w 0x23e630b8a3a91d3 0x213a483c61717d5 0x185c58d443f887e 0x248e603884e922f)))) (q (q (q (w 0x213a40fc81f109d 0x185c19f41ef83de 0x24966b7884e867f 0x35224a4c6171b95) (w 0x185c39949578c2e 0x213e553884e8e67 0x207230bc6170f0d 0x21dc4474787919e)) (q (w 0x16dc2008a20911f 0x158c14c82950b76 0x20fc41187b706f2 0x2232467c23d0fba) (w 0x2d5c005488d835e 0x25961938c2c92c3 0xd741b08afb0316 0x4bc42f496b92c2))) (q (q (w 0x4be28688690e1a 0x142c1ea8d171871 0xc9c12a885b025e 0x302c38086510ef6) (w 0x62c49a82ff16ae 0x624136808915f6 0x25ac1138961022e 0x9561b08964825f)) (q (w 0x4bc434c0d706b6 0x17d44b08afb0316 0x25ae3198662825f 0x158c5e18d9f0b6d) (w 0x55c36688cf0392 0x1c3431b837b0d26 0x8f43d189531146 0x191c61a41c983ce)))))) (q (q (q (q (q (w 0x142c1ea83a911ce 0x238400a81c90a1a 0x81415a82cd0616 0x34f413f835b17c6) (w 0x259419389f706c2 0x62c1a182591312 0x17d45ab808915f6 0x23fc60587010312)) (q (w 0x45c49a86510f42 0x21a409785ad12c2 0x4be4b08afb0316 0x72657d818b10d1) (w 0x142c193850d1139 0x24d45ab86511a2e 0x45c09781c90b1e 0x376a097c77712c2))) (q (q (w 0x4bc67b8945011e 0x23c1148ace825f 0x321c62441c9800a 0x1a042f5864287ab) (w 0x374c40245b78d06 0x1e8c2b18c1e8c87 0x233e36f868890d3 0x2c4a321c6431019)) (q (w 0x1a9415d8c6105d2 0x164435548e78d12 0x25f6509855a92c3 0x5fa4d0c2c11ad5) (w 0x36643ff49b780ea 0x1bec66986709373 0xbcc19c49d58c66 0x1c0c499867085e7)))) (q (q (q (w 0xa9c49c89f693b7 0x17b4514854b04fe 0x192c14449dd9262 0x1a0c501c24b13f7) (w 0x24ba4eec5ed13ba 0x9fc14f87ff00d6 0xc9c3268396941f 0x1a9437787090ffe)) (q (w 0xd8412585fc9427 0xc9c4ee868910ba 0x21741b086891426 0x21741c1881713ba) (w 0x15fc2e145fd93ba 0x22de45b88cc8aff 0x21740ef838914f5 0x2c4a4eec3a90bda))) (q (q (w 0x22dc40b84ed0582 0x205a451c8311146 0x30743ff4145828a 0x1d8c29a8145116f) (w 0x24e455182a71b5e 0x62c2fe85ed1716 0x17f44ee88a30c62 0x1d8e1c4885c828b)) (q (w 0xe0e0d9838310c1 0x914392857f0511 0xe0c0a2885d0496 0x192c42441458bda) (w 0x24ba144c7b9141e 0x289c237884900c6 0x20941d6851f0a12 0x17b433f863f0512))))) (q (q (q (q (w 0xa7c3ff827f028a 0x27ec2f686830a9e 0x27ea144c939028a 0x280c0a28289054e) (w 0x2b4c2f84145828a 0x222c09a813909b6 0x316c5c1810d0316 0x36bc56f84890916)) (q (w 0xe242f689391546 0x6bc0d983390496 0x21742fa428985fe 0x51619381450512) (w 0x28a2144c5f51061 0x7bc0a28cc31b7a 0xe0e2f683890ec6 0x12260d7821b175d))) (q (q (w 0x5160a2825510b9 0xe62284c6bd1b21 0x15fe19386631106 0x13ba2f8c14513f5) (w 0x51453d84450c96 0x17f433f84e30aa2 0x17b42f8824b0d06 0x1d0447041458706)) (q (w 0xeec0e0856314fe 0x158c0e08bc30afa 0x1e8425a86890dde 0xc221c1c7a312a6) (w 0x2a6a271c30b182e 0x33c4418850d01d6 0xbdc4278c65173e 0x15461c380370316)))) (q (q (q (w 0x17b6412875b1095 0x125424f82d111bd 0x15442f086770bda 0x20c42a5883d0a6a) (w 0x236450f803718d2 0xb462a78c930316 0x1a3401580a90c25 0x10a4552897302c2)) (q (w 0x2400385e10cf6 0x37c2a68b830a96 0x32bc2a7803718d2 0x360c1fa402b943e) (w 0x31ac6d7860b054e 0x287c0c58caf0056 0x37c2a688d91706 0x2f2015c2d11926))) (q (q (w 0x3252054c2a700b6 0xac05481b50552 0x324c50f8b83006e 0x2a8c2a6818b11b2) (w 0x1644c981328057 0x3940b042d182ba 0x2cdc15481b5070e 0x324c01b80a905a2)) (q (w 0xeb446c8b830316 0x2a8c2a6854f0056 0x4943028dba85a3 0x31bc17a8b9f05ee) (w 0x2a401582a9036a 0xbde0c58aa3006e 0x57402c8aed0265 0xb4417b8b370176))))))))) (q (q (q (q (q (q (q (q (w 0x2e0c64980370316 0x153c01583ad11b2 0x237a0aecaa30a9a 0x53c3208817059e) (w 0x1ce43a182ad0a4a 0xaa40da8893154a 0x1464566883112de 0x2a40ae850d147a)) (q (w 0x20f41d68b83006e 0x14d40c588d91926 0x153c2a5854d0056 0x14ba015c7f31546) (w 0x134452e40a98cf6 0xf846ce415d8932 0xbbc06782da85a3 0x12ea17bc35b02ca))) (q (q (w 0xcac38643e189aa 0xfd60788a9b108e 0x18cc38683031625 0x1f2c3e9849f1536) (w 0x76c4cf44998f8e 0x336225dc007036a 0x2a6c41e4525812a 0x1f34418880901e2)) (q (w 0xd741388adc8a9b 0x210400588b10a9f 0x154632981d103b6 0x2a65fb80a912ed) (w 0x208c42189910f6d 0xc2c310849f09ee 0x1c0449089290f3a 0x18c2998327072e)))) (q (q (q (w 0x24a422d8824872f 0xff44b1839b0e02 0xa8c0548561072e 0x35c0c1818b115e) (w 0x2acc1b082b515ee 0x89c13f884106ba 0x2c044809b00c6 0x250c11388c50a4a)) (q (w 0x154432988091082 0x60c0c589f68153 0x9fc136835f15ee 0xd6a1cbc0951082) (w 0xd845b0864705e2 0xb3400542f1985a 0x34e22f6c37f06b6 0x18444b145f1812a))) (q (q (w 0x374c39385cb08e6 0x66c1c287dc8bfb 0x1edc1e982f10c8e 0x26c044856f036a) (w 0xe1449f87c48c0b 0x191c0c5819b033a 0x66e0da83d305e2 0x26c044856f0f7a)) (q (w 0x17f40cd87b285e3 0x17b42f8860505e2 0xe5c13a8205064e 0x26c04480630ade) (w 0x66e3298841012a 0x952178c3270731 0x35c464835b0316 0x26c0cd89890c2e))))) (q (q (q (q (w 0x2a0cdc6531082 0x269c1ea8b471002 0x66c13d827f1082 0x20c42a888090152) (w 0x7f45c640a98ca6 0x2c1c1e8858d0c12 0x2a605487fe8337 0x66e5b281db0335)) (q (w 0x162c2c486070499 0x26c11388c50a4a 0xd844d941fd8ca6 0x2c5cb8b4704ab) (w 0x21040c2818b0312 0x15bc0cd809b0ca6 0x369c449409b83fa 0x25244c48c348337))) (q (q (w 0x194c04781b107a6 0x2c16681b50ade 0x9d4102822706b6 0x23c04a80a90136) (w 0x23c136835c811f 0x2e44297854c811f 0x34c0c1819f02b6 0xd7c47c838d1292)) (q (w 0x23c05486531586 0x2a649f88728137 0x17c41938c2d0316 0xd8404d86531012) (w 0x6d2047c089011e 0x23c13881d11586 0x321c5a3800a811f 0x76c0c2818b185a)))) (q (q (q (w 0x26e1b0827b12d2 0x26c13f89a70f35 0x9fc3cd409b86c2 0x76c2a7800a81a7) (w 0x23fc187880883a3 0xd5c07582b50f42 0x6dc0e88225128a 0x7f65a38b2083a3)) (q (w 0x321c4048d851199 0x3ac13e822503fa 0x23c04d81d10312 0x26e3ff8653011f) (w 0x21a20e8cd69050d 0x20400541fd8b9a 0x24b4333427191b2 0x1ada1cbc4fb06af))) (q (q (w 0x13ea292c87b029e 0x20c43d087371722 0x1d94283849501d6 0x153e261864e8a9b) (w 0x1420f827108e1 0x13602681628aa3 0x2d4425e84db124d 0x141c2a745518aa2)) (q (w 0x363c238458b81aa 0x3543f9855101d6 0x15342c5841f0a0e 0x154624a819a8a9b) (w 0x14140758831075e 0xb6a2a6c54d0a0b 0x23e44da822f0366 0x213446d87b88b17)))))) (q (q (q (q (q (w 0x20c4449873909f6 0x3ac258851f11b2 0x4940d38473092a 0x153432b854d01aa) (w 0xb0447c88168b9b 0x1e7c2b182050c42 0x221c404884b1092 0x173445e84b10f42)) (q (w 0xff40d389f3092a 0x49400f802708e2 0x2cca2e6c54d01aa 0x162c46a87e71916) (w 0x2e5412881a50ffe 0x121c5c689ed0276 0x6961f8858f08e6 0x16e437a866d0699))) (q (q (w 0x214440b820f0582 0x311c35285011012 0x1ffc2c5867d0d12 0x6942498ac90c06) (w 0x69632583f11096 0x4ec2438ae1031d 0x135426d81a50316 0x192c1f884bf0dee)) (q (w 0xff429585cd1bba 0x3ac0d38471087a 0x27cc0128005023e 0x354092801f004e) (w 0x124c0d3411f8a9a 0xeac1d4854d024a 0x4ee06a811f097a 0x214440b814f13a1)))) (q (q (q (w 0x9fc10288d9107a 0xf7c0128b691902 0x23644c78898804b 0x253c07580250ffe) (w 0x2d4425e84d90276 0x153406a8125023e 0x142148470804b 0x1fca09dc01f004e)) (q (w 0x1534092813b004a 0x35408f84bd0756 0x302c18a8522804b 0xe5c28888930e86) (w 0x1af4424884d10ee 0x13140758669107a 0xeac214864b0b5a 0x11c41fe8005097a))) (q (q (w 0x69c239801f004e 0x47c26180250406 0x153406a81251062 0x53464e4025892a) (w 0x148c29485110a72 0x224c39c874309f6 0x20c4075883d10a2 0x11c41fe87f3004a)) (q (w 0x7c013800d092a 0x49408f84bd098a 0x96283854d01aa 0x1360c5804d1545) (w 0x36b208fc4e104f9 0x20c209dc7f916aa 0x153a0c7c025023a 0x3ac0cd41a5883e))))) (q (q (q (q (w 0x63e1d7818f092a 0x2c0c781a508e1 0x114408c811d122a 0x21820c7c02501aa) (w 0x10ec16488510b96 0xd9c3b38159014e 0x1c5c06e802d00ae 0xbf435686e50d52)) (q (w 0x30436286c10d36 0xf9406d84d3056a 0x7b41b0823d05d2 0xbc409581290616) (w 0x1c2435886ef1a66 0xe5c39d87350c62 0x2e3c19d84fb1386 0x1f34192849501d6))) (q (q (w 0x139c090800d1012 0xb60c783fd01aa 0xb601685071061 0x15e1d584130979) (w 0x9401684210785 0x30635e89e6814f 0x63c32589e10ffe 0x10a402980910986)) (q (w 0x29c06a810d00ae 0x614012802d0346 0x43402b84290122 0x29c06a8025005a) (w 0x15c20f800a80af 0x9401680d50212 0x21341478d46805b 0x212c3dc8849102e)))) (q (q (q (w 0x15e34486df1012 0x2472053c0d50015 0x36e012802d0a0a 0x9406d82d9014d) (w 0x612016c505005a 0x62c01280a7012e 0x62c49b40a7805a 0x960168025014e)) (q (w 0x2022016ccb10cc5 0x14c2053c49907ea 0x3c41fc40db882e 0x4a64468ba681bb) (w 0x131c06589fd0955 0x1d41db8de30336 0x4ae44c88d5007e 0xd841c88d9506b5))) (q (q (w 0x69635e874c82b3 0x31220d3c7d108b9 0x3f40cd41ed860a 0x9fc1b084a28407) (w 0x946193839d05e2 0xd8450f8c4d0afd 0x18342518d2b0b1e 0x63c0bb428f8bc2)) (q (w 0xb2651f8cee831f 0x1afc1ce8b9902f9 0x304467942d98e12 0x5340bd41d783ae) (w 0xdf460a42fd80de 0x5e435a8398860b 0xcee0418188862b 0x24ac5f243978236))))))) (q (q (q (q (q (q (w 0xf7e2578a788787 0x28821f2c361113d 0x8fe11f828d050a 0x240038ce516b1) (w 0x6643c943f1822a 0x6760ce87748333 0x218c4078c5f1039 0x302c3808bf487eb)) (q (w 0x20ac65a8dac87f3 0x1a2403c8afc8853 0x10f635e8dac8877 0x1c603b80710d15) (w 0x8141a283591039 0xb8455e807104d2 0xc244fb82b5018a 0x203c69f8c51061a))) (q (q (w 0x1e8447f8429087a 0xfe41b087a31222 0x15dc1ed866080ef 0x287417d44298b2a) (w 0xfc22b86a688bb 0x101c3bc85230a52 0x101e24f85110a1e 0x184a22ec45d0bc5)) (q (w 0xe1c0b444938546 0x18c13c41698a96 0x23f46a544998aba 0x12f63c38c2c8957) (w 0x1a5a261c75f0b39 0x1d341878bfb038a 0x3f444c44c781fa 0x135646788d689a7)))) (q (q (q (w 0xeb2270c56310b5 0x294429780db0966 0x14162908b8481b7 0x15720cec3250339) (w 0x33d2192c2f10d6a 0xc32295c009000e 0x1ffc69f86890dde 0x5b40a0454d901e)) (q (w 0x153e43c88c28283 0x3b22c5cbed1725 0xfec10f40ed832a 0x87e3998830832b) (w 0xe72047c12f011d 0xd2413243fb863a 0x245a2cec39b0693 0x193c20f800909ce))) (q (q (w 0x4fc3cc45cd99d2 0x17b620f8a448bc7 0x1e6c1cc8299191d 0x24e04985ec8be3) (w 0x244004800504e1 0x23e402b45fd8bda 0x13c04080090b46 0x19442b6862d095a)) (q (w 0x1ffc2f6841f067a 0x14cc28185cd0126 0x134c4044057883e 0x20c42fe85ed00c6) (w 0x2443f985cd00ae 0xb0c18740578bda 0x16d411d82148103 0x992049c4051786))))) (q (q (q (q (w 0x63211dc28b00d6 0x301446688930c32 0x19920c6c32b01e2 0x1a4a195c3271502) (w 0x1e6c62483770662 0xcf660587011572 0x2f641db896d02f5 0x35343ed441f88be)) (q (w 0x107e20f88130fda 0xe641a7831d139d 0x10262048a92895b 0xc0e618830311a9) (w 0x362269c041042d 0xe240b540d987c2 0x356c1d6416b80b6 0xd321c4c10301be))) (q (q (w 0x23fc3528bdd0722 0xf8616087a10d12 0x11f215ec2bd10d1 0x224a281c6c70e56) (w 0x325a2d1c3b71aae 0x10403d42298452 0x116447582f08b9b 0xe1c50f85b688b3)) (q (w 0xcb417083988b6f 0x1a3c080432d858e 0xd940f3829a8203 0xbc44fb88e106c6) (w 0x44401782f48537 0x17f657d897c8bdb 0x1b2a301c6790015 0xd3c3cc8207041a)))) (q (q (q (w 0xc321a7c6890d4a 0x1a3c38d4605965a 0x182e61e8d628c0f 0x5ae06f816b0369) (w 0x182a308cb2d1629 0x6e40df86931852 0x994133820d040e 0x205a106c6890dbe)) (q (w 0x1baa26ac84b09aa 0x182e32a8809125e 0x1ffc03187b90516 0x61c0c580831682) (w 0x21ca30cc11b0316 0x62c0c386190106 0xf2c4cc40838236 0x17402d83ad036a))) (q (q (w 0x7e432a83388797 0xbc2f68139017a 0x20c46c81110316 0x324a30cc0831926) (w 0x39c1e5462d8106 0xbc2f681390266 0x1864316811111b2 0x20c55180830316)) (q (w 0x9fc30587fe8797 0x2d405e8063010a 0x2a8c46c802f00ba 0xf2c041818b1116) (w 0x23621e5c0831926 0xbc649460b8106 0x1ffa305c0830c16 0xce40fc8b6703c2)))))) (q (q (q (q (q (w 0x4e42f684730caa 0x4cc0738b830ca2 0x324c305818b0222 0xf2c04188d91546) (w 0x26541ca8d968223 0x143423986eb0b22 0x236428b8b83109a 0x324c08883cb0bdb)) (q (w 0x8343ff40838106 0x369402a82e7072a 0x5c40b782050ce6 0x302c6188b3b0f2a) (w 0x2a8c3f983690582 0x20c00588d9102e 0x14c42fa85350eee 0x294444586c280ab))) (q (q (w 0x152402a810701be 0x23645518c930a62 0x12dc577885080ab 0x15458c88508223) (w 0x141c09c40559546 0x6d401b80b303f2 0x39c64f888b075a 0x14420c852f01ca)) (q (w 0x2c2a58059009a 0x20c0c5811110a2 0x15446c8aa31926 0x9fc4e0884c809b) (w 0x2d405984731706 0x329c42583ad006e 0x16421180510832 0x23645518c930316)))) (q (q (q (w 0x294401b8c688167 0xbb41c541118a92 0x12dc64c811102ca 0x62c059800b01be) (w 0x23645518c930106 0x13602a804d0cd2 0x62c57d80830015 0x19e44394055809a)) (q (w 0x13402a89850316 0x60403e800a80ab 0x15462d8939021a 0x1340c58afb0106) (w 0x156086891e809b 0x22f423640b398b6 0x2cc0c585fc821b 0x44402a88728223))) (q (q (w 0x1bcc1c88da480ab 0x11246dc84c08223 0x34a2106c3ab088a 0x20c6b642e7996e) (w 0x17b464942ed87ce 0x1fc660438b80aa 0x23840db81c10ffe 0x1a2437786511092)) (q (w 0x195440485f50582 0x3ac6d2407f91b2 0x123426083270a16 0x1954404804d0bea) (w 0xe2c041800b00fe 0x1fe02a881705da 0x17d4257820d0759 0x41c694850b006e))))) (q (q (q (q (w 0x62c176838b00fe 0x23645518c93009a 0xf6c4ad407f80aa 0x9cc39f81b70a2a) (w 0x2274171820514fa 0xe4c1ca8c310f32 0x18042fc808d04fe 0x12d40f088770ffe)) (q (w 0x302c3d087730f12 0x21243f9884d029e 0x121c45e84c50ca2 0x236440b883d024e) (w 0x15402684e71926 0x1ffa03fc07f08e6 0x2343ff420d9a16 0x13bc5d28bce84e7))) (q (q (w 0xbac64c42e3811a 0x3941d68135095e 0x27644d5800b082a 0x9f41508a7317fa) (w 0x2a8c041818b04f6 0x1fc02a88d9011a 0xb8c426895b036e 0x234236846f075e)) (q (w 0x1fc46c87a1096a 0x17d213dc0551092 0x195440481c1162e 0x41c06f8135063a) (w 0x20c0c58271026b 0x212434486ef1546 0x62c09a427d8ffe 0x351c3bb41358ffe)))) (q (q (q (w 0x2a1405c884b04fe 0x9f409a800b00b2 0x1b7c377827b0ffe 0x2364041818b0d12) (w 0x212440b8aa300fe 0x31a4005413580aa 0x4d41d380371966 0x2364041818b1546)) (q (w 0x2c9a09ac05500fe 0x1b6c2be82050ac2 0x21f45458063075e 0x9ee0e087a1096a) (w 0x212c6a38cbd12f5 0x195440481c104f6 0x62c3ff86890dbe 0xeb402e8849102e))) (q (q (w 0x1fc46c85190a2e 0x9ee02a81351546 0x17d442889791099 0x32e40b381b5070e) (w 0x212c1fe8035054a 0x21fc05a80b909e6 0x62c13d808d082a 0xeb402e88490a1a)) (q (w 0x1fc46c85190a2e 0x324c02a81351546 0x154649413580aa 0x9f6319879084f7) (w 0x106c0058bfd1605 0x9f42e585c11362 0x62c2c88bcd063a 0x2a8c2b6827b0106)))))))) (q (q (q (q (q (q (w 0x21240268c0b0f12 0x9f602a8633026a 0x9f44268a2509dd 0x19142e5856d00fe) (w 0x4d4605879510a2 0x198a13ec817009a 0x126c15d87a71396 0x174c2ea87810c3a)) (q (w 0x311c4e2884b0ac6 0xa9c11642e38c66 0x163c4268615054a 0x9f428686611152) (w 0x18cc46c856d00fe 0x1e5432282e30b96 0x2124605878910a2 0x13441e8135104a))) (q (q (w 0x2282116c055102e 0x29fc30e86370c6a 0xecc32a88090582 0x158c2e785d112ba) (w 0x2a13ec7a1096a 0x17044d8841b05ce 0x236455180830316 0x101413e85b4854f)) (q (w 0x133c39e427d8ac6 0x11d423b89950cc6 0x172c5ba85fb072a 0x164413e884b054e) (w 0x20f42b6812709ce 0x140460587890ee6 0x20944248c47138a 0x4d413d8817045a)))) (q (q (q (w 0x49e426804d00aa 0x172c0ef83a909dd 0x212c2b184050b6a 0x15b401588351422) (w 0x21246238501107a 0xa7405c427d904a 0x59c22783870856 0x16d410785cb0ffe)) (q (w 0x212c2b184051a12 0x209441e88170316 0x2e655188d900ba 0x287c05c85e703bd) (w 0x49c28b85191116 0x311c280822d04fa 0x1540268aa31092 0x13613d813500fe))) (q (q (w 0xa74031892f0ffd 0x4b405e80b504fe 0x17d202ac05901ca 0x33ec3ff404d809a) (w 0x2e615287fe80ff 0xd405e81f90271 0x136328804c824f 0x396072837d02c1)) (q (w 0x3384005822106b9 0x20c0c5805b0702 0x23645518c93009a 0x4b61ae804c80b7) (w 0x1c3209ac2a91b69 0x17d432a850d0d7a 0x2a8c026838510a2 0x171c2e58da882c3))))) (q (q (q (q (w 0x17d4319849d1096 0x324c01a8135109a 0x2a8c46c805b036a 0x44c53041358316) (w 0x4d609a88508227 0x59e49385350f2d 0xf2409380551091 0x39c1d6880907ce)) (q (w 0x4d4428811302ce 0x4b41b0838502c2 0x23642fa805b036a 0x1346498aa301ca) (w 0x194455740558316 0x302c3c485f50c66 0x39c1d680550072 0x584089813502ce))) (q (q (w 0x4b41b0838510a2 0x3940da85f511b2 0x62c0268c931546 0x704375403980b6) (w 0xfbc0898809162a 0x15646c8c930316 0x30ec1c289c110a1 0x39c02a83ad088a)) (q (w 0x7e42398d5d109a 0x212c05a827f0552 0x8ac027804b0ffe 0xd401c8205044a) (w 0x1340c580e5036a 0x16c46c8aa31926 0x31940fc8d5e8073 0x3940b181b5006a)))) (q (q (q (w 0xe4005810701be 0x324c02680830316 0xe602d88d91546 0xeb40da82cd07bd) (w 0x41c06f86c3006a 0x174005888b18d2 0x236402d803900b2 0x20c0c58c931546)) (q (w 0x12e0598039809a 0x12c4c285fd10e5 0x17f201cc18b0072 0xa3447d404b8342) (w 0x13c44a687a0809b 0x1a4438f841080ab 0x24ec38583c080b7 0x4400988a680bb))) (q (q (w 0x1140238dc08107 0x39610d87fe8167 0x1242073c90d0ffd 0x152c3ef41078ac2) (w 0x366435a84988227 0x9e43ff41278ffe 0x1cdc19584fa825b 0x5ea09ac88111fe)) (q (w 0x2d8c3ff41618166 0x59e444883c82c7 0x201a10dc29f0911 0x3232110c80d0762) (w 0x59c391422b8d1e 0x20c444986a31012 0x19041c38b7e845b 0x6a60d484f484f3)))))) (q (q (q (q (q (w 0x205213dcc4509c5 0xe545f9427d86d2 0x6661998198853b 0x116214fcc5f10a1) (w 0x194411642a786d2 0x84c2d7422d8ca6 0x2c5c07c836503ce 0x15ec22c89f70562)) (q (w 0x20a44028cb5112e 0x1bbc0b688131846 0x9f442542e38d12 0x44213ec7ff10a2) (w 0x202407e881702ce 0x8b401c88310ca6 0x103c19a41118c96 0xb9e61e8692845b))) (q (q (w 0xf6c009850f00b9 0x1d440cd8a9b02fe 0x14a421886890d7e 0x35e424f88930e86) (w 0x9de13f827680bb 0xeb424184d915cd 0xbae2a384a31a56 0x3122176c93105f5)) (q (w 0x9fc32982fb8d7a 0x4442a385e1135a 0xf8c49989d48657 0x15fc1c3c703099a) (w 0x317c225877f1202 0x1a41b486330582 0x1ee442888090d7a 0x147440b832b104a)))) (q (q (q (w 0x14ba034c6530222 0x24c41d6894f09b2 0xcae2a385e118d6 0x15fc480813f070d) (w 0x18cc1538c5f0efe 0x214440486bd06d2 0x194c03488170656 0x9ea034c1110a3a)) (q (w 0xa9e1b28363052e 0xb0465682f10b0e 0x1bbc32988090d7a 0x209460586890e02) (w 0x15c40348817109a 0x72c022826880d3 0x1a6034864a8657 0x21aa1c3c0790099))) (q (q (w 0x3f409a438b80c6 0xf3448587de8723 0x194441880fd1af6 0x202435e82c11842) (w 0x4440348653102e 0x17840ef40698c96 0x21441b486fa8223 0x21420efc5350056)) (q (w 0x29442a583d91aca 0x36921d3caa30a6a 0xeae40486bd01fa 0xe440b88310ca6) (w 0x1214234406980d2 0xbc01843b1878a 0x1a6034864a805f 0x1321e0c7010a11))))) (w 0xa9c17843c997fe 0xeae1d58830854f 0xeaa1e5c039102e 0xeae32988170ca2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(17,963884132261617799),(18,14161666199),(20,113811735502881),(21,1139543211708235809),(22,1693492006074777656),(23,64383085141138172070207623),(24,7859263322892843270280),(25,70125667467950870095929479),(28,1761313),(29,128102769434758),(37,118208171581585),(38,508932598563856398),(42,282282369328673176275783090214),(43,14698537099),(45,32039854976035745423245318),(46,284757040001736896694077046806),(48,25840670990353),(51,1080959577744670752),(52,129208119935007),(56,1751943688910684175),(59,8855473096556791848992),(61,23575750664013640577925126),(63,1085460978416574510),(64,11437499269896189689875),(65,517972787932028935),(71,571984822147315738251050770478),(73,60149737269758787654810196241998233606),(77,69823362131476081516896302),(79,927828394523099279),(83,76170370235876478154375255),(84,720663361419870241),(87,8634008573885799587975),(88,12322780866295170981919),(89,58830448975883),(92,132503030603822),(96,100065222189088),(105,11878760480),(108,539807449250148080243411411059),(109,1058466322378367123),(110,1396163716931960857),(113,64382089098022985047105672),(114,102815948431406),(115,102815948193838),(116,4381525416582241217224683948228744),(118,8043600157041653940255),(119,1540278906819698713),(128,25993897478173524536410118),(131,1612416774937829446),(134,954876934013198478),(135,7895891074466749612057),(136,9335137998014611357811),(137,139103053766684),(143,70730204160225930347069582),(145,3793263735438554786575352534868118),(147,581888338956181413760757661727),(148,76171219020333935068840108),(149,282281462117727569246406565910),(150,129205166784558),(151,118210050777247),(154,15532676472404940611606),(155,1058466322848080019),(157,8855256897377339179038),(160,981886983817388059),(161,1135020363647705166),(162,139104395567159),(168,1824007880823758854),(169,34759827421229969580310534),(170,27202970889757340920266758),(172,93698650494264034789171231),(174,517967839459205205),(176,86442144147048117584379915),(177,1058470170803527726),(179,119859249930267),(180,9335038889131766866060),(181,5131994377749018893908951772061841),(187,129207314825423),(188,1288047087694594070),(189,1288047087694594062),(190,1288047087694561294),(191,1288046537603203086),(198,517962341498150937),(199,1058466322848342167),(201,86871620321313),(202,1085496718316134573),(204,175925820104729),(205,47834259308566),(206,1441182120482643985),(210,11437801028664550637599),(211,826971452515142071626267508750),(212,3732379362683433193840726416425094),(214,222104838832168),(228,8671005642625087955083),(232,563012083009683516),(233,8486434621845811880075),(235,71032730817071915745009831),(236,8892393593657189851303),(238,574474002033364376239985836209),(239,114856845189415686386442273),(240,131956831027247),(244,1085495068377850032),(246,247724370401951767),(247,1139527816330846322),(248,9298217461878128738460),(251,62126165319697),(254,4612203994514123972650),(256,508955141706686497),(257,391858252256043039),(262,1085481321059459118),(266,17531121683048928624328710),(267,32038452888361113923944458),(269,8892366574258851537069),(270,1085463729074856075),(271,103371201321320822661120055),(272,4746623644122356301449358861582367),(276,1062978719373975691),(277,30830486416546749686562822),(278,6693457639999320171120349900070922),(281,131951059410991),(282,1950084479322415121),(285,1360130521329647633),(287,4575283464424284102703),(291,7708226811039760817520235367694393),(294,9298240006267967332527),(295,1917101),(296,11807055750386759950368),(297,1135037413930401981),(298,103916063883296),(299,8892389092256384262289),(311,1049465718582927530),(312,7637663695530825400353),(313,113809185431598),(315,788221203784802347),(316,9335137998011993661554),(317,6287799533827022899667315317899304),(318,1135035760635240474),(323,14020088508102268911676),(324,933974),(327,76473450479711503295897632),(333,6491138629844991384169342870749200),(334,93694961001327506592374815),(335,1441290423183532064),(339,435612939535802741537569617895874372157472),(342,1053955568677117978),(343,1892438),(344,517946396431958042),(345,10670579735),(350,307043890308155370335036063782),(356,1058449279075934342),(359,102816485367922),(360,13208332681419567013961),(362,102816619585650),(363,102816350888050),(364,130872677081337733121826838),(365,819754100241612915),(367,34456525938062699905761286),(369,38884340952089903297910337349481660447),(371,16624648679265192862998538),(373,9335137998014543954035),(374,9335137998014544150709),(376,175925887426592),(377,103916265455784),(378,7969808679346279465096),(379,66497856896849516015362163),(381,12214206496),(382,10551947481160811274251),(384,4612167936026800947247),(385,18136064266755552825303066),(386,102816485187731),(393,596758434119240261596547211430),(394,2213861508018545573910),(395,71032435610619941236367519),(396,100616522424462),(402,3210003715041821712398),(404,1396172513025007638),(405,50184320121860138040179832348880232454),(406,792374110107909430037184716818),(410,409868250168680467),(413,87421241925767),(414,213313644789792),(415,76473450479729096623521907),(416,37480722275687667310362664),(420,91276150149420264703877134),(423,18136064257743956060880902),(424,8560329705973458714759),(427,188573224206392),(438,14020088509751536082989),(439,563013181514407965),(445,37478951172067865624117276),(449,34760565381073157317124143),(451,508950191756541983),(452,40047293748989299493529522600487837832),(453,113813010128911),(456,15532676472404940611615),(459,118208171483271),(463,716156463526002822),(466,220457719136328),(467,8154447255767018332193),(469,127006076198943),(472,1040445326933696657),(478,1085494515534741673),(480,1855585313273118752),(481,569514684466311547505743290383),(483,8892371099300633370793),(484,7600770189235021152287),(485,837769593966829599),(489,72846304045474638944657577),(490,100065759068192),(491,4746653365566915461945481910894726),(496,4243016879570600337430),(498,842269346579234877),(500,1058466323519627465),(502,481918149437308975),(504,7600882812768327278739),(505,65289705903524282327285908),(506,96723363809149660955541536),(507,139102919475357),(508,1080963970153963552),(509,175934275977248),(515,57495885427258946542957251502866055174),(516,13355924648407215857675),(518,269898132273184108093777444874),(527,454664766772687394286475046629298021859342),(530,119860794843279),(532,13873563895874768879689),(534,1053962173196755058),(541,355810761995714591),(542,100063141814304),(543,8338914725096383201394),(544,130307833176253),(547,9298244509318241452204),(550,12322888959833724805134),(555,1504253408134668358),(557,1504246261309063182),(558,9335137998015014060238),(559,1504245711217672206),(562,1540278906014588953),(565,936862535235256395),(573,3099417838839076028432),(575,1666400589322141746),(576,916151799441246122774821748752),(585,1085495067505189033),(590,563013182924087356),(593,1139543212648005808),(597,360331405596942367),(598,6491148554827686996450446789574682),(600,120410819158130),(602,3449191),(604,120410684416114),(605,72846303838287613058605191),(606,8855274910680699306016),(607,963886882650996851),(609,15053047625036465766440),(611,51509958133631061579194132508788801546),(617,32038452888361113923944463),(618,1053944570607689742),(619,70730241085243671257890931),(622,856757880895007686586643243027),(623,1139543212648243404),(624,8855491060922825105507),(626,73752592536779443454320793),(628,121510599155912),(631,1085497268005109960),(636,1540279456911474758),(637,1540279456911474710),(638,72845455409661261185933454),(639,1540278906820018198),(640,3416427),(641,4132449019414960472080),(642,846782120142559458392667709515),(644,1441254147555033120),(653,2176968032515577339926),(655,132505379938511),(657,1558296054712647754),(658,27506087995559712257204246),(659,1558296054712582170),(660,1558295504352788506),(661,1139513522344140947),(662,1010262439420710375717817466898),(669,1135026963334717500),(671,3431499767861029175324),(673,139102919499964),(675,1139543211574403187),(678,72544035498902454085812246),(679,66195625441946408410243206),(680,116004315774998),(682,12765628834750780792858),(683,986405975736017011),(684,12765628834200420605963),(685,716158662213771398),(686,10551929453568162258958),(687,355810211233259542),(694,15436898419),(695,15705333875),(701,409860003831472142),(703,522474735406604320),(706,1139543212312625357),(709,8633913992795529773191),(716,355810211233259546),(717,111225787599517254211239984),(718,792372901218956279758641651726),(721,463918595677175822),(722,47833453633558),(723,61484137663792735386316477421599547419),(724,6368825186185023938097789209231366),(725,83568722632727),(727,1196798353319429846262175928238086),(731,1139543210299138205),(742,23575750776604730840965126),(749,33853944816841031007174696),(753,270248416054075421),(754,1058470171138973835),(756,1139539913509036205),(759,1080994218401956027),(760,11806735941478715457568),(761,255041945254986797511415685137),(762,1761394),(769,720663361352769670),(770,93700237342093589631852566),(771,179771359182854),(776,1035927973074952234),(779,70730241085243671257931891),(785,463901001410535466),(786,33853944816850376856051752),(787,134704335839346),(788,792375319070627035314632597536),(789,15235178610),(791,932341891634372743),(797,114859759342609027713007676),(798,113652751979875015265288244),(799,139104664330354),(801,70729761325728686972256298),(802,1711436585595928635),(803,76473413581726354863652979),(804,8634062628076712738963),(805,1892466),(806,6369444173129812637842476311650351),(807,1499250),(811,126458199982195),(836,432),(837,213856219643910),(838,8486466158039661658246),(840,218254266155014),(841,213308745809960),(842,34456636623030742931537938),(843,222652312666118),(844,224851335921670),(845,224853617901608),(846,132503030833198),(847,8855473096552094556231),(848,8633913987295756763182),(849,3514655),(850,3547451),(853,13208386729564038815782),(855,47153419983081675790999567),(857,932341891634348167),(860,26296202859679909463449626),(861,32342123247850964247633937),(862,1491001),(863,3547423),(865,65289410557456870878118033),(868,3187043),(870,3186983),(871,3186987),(873,14905446625006609326090),(874,102816619511922),(875,1058466322915647686),(876,6715263390866586460175),(877,463901001343385614),(878,24181431311148993462222862),(879,3547439),(880,32039633624114613744893962),(881,3186995),(883,168776242905094),(884,1139543212648169641),(886,10551929440923711389721),(887,3547447),(888,3383611),(894,108202661326189092844003375),(895,16443400371),(899,7933045819780329840787),(900,3547457),(902,68727194976312),(903,3252597),(904,218258695880776),(905,3285347),(906,222656742391880),(907,224306009833544),(908,3318099),(910,9298240006267967594703),(913,10551929453568162258970),(914,1139543212648366256),(916,3514703),(918,27506272503542194532073478),(920,396364600662482975),(923,3449175),(924,3514711),(928,284758549830683712087677796358),(929,3514715),(933,222657078026316),(934,11437373169657520209951),(935,936862531476611143),(939,1134993975368638494),(940,50583642456090),(942,3481959),(944,8486322015906839584791),(947,1441220603993653277),(949,311),(952,3948067152569081397327),(955,1761334),(956,409871001766641678),(957,11806970149549589790752),(958,98409981984790),(965,129207784038539),(966,76473450479738995181224081),(967,7505387856700126030729720984199195),(968,563013732679909480),(971,68727195009084),(972,32989308600346),(973,4026925088),(975,517972787932512298),(976,420),(977,424),(978,4243215057748501389391),(979,3874280172425214066732),(980,85772108693537),(981,819741997626818590),(982,927828394320977935),(986,102815746908274),(989,1080992568865276009),(992,68727195058258),(993,563013181917323351),(999,563013732679770189),(1004,927827290380279867),(1011,138550948626493),(1016,842271545871089778),(1021,579422437386274564424498511987),(1024,96217938993287),(1025,102266795671609),(1034,481918149437284378),(1039,1139531664151781490),(1047,846816880043695580120248672326),(1049,120410080436338),(1052,120960977100914),(1056,842273197621600371),(1058,13577938677313427013679),(1067,1139539910891774067),(1070,1139543209493766259),(1072,1139540460714754163),(1074,76473450479738993033724019),(1075,1139540460647653546),(1076,517973337956999210),(1078,8634058125027780444298),(1079,1612416773058781282),(1080,8080642274973436698738),(1081,10201727009),(1082,96218677321870),(1083,15435964521),(1086,1058459725644046478),(1088,3449209),(1090,8892393607397057691680),(1091,3449203),(1095,1657451114293485585),(1096,1693417239149863000),(1097,428),(1098,986405979695439987),(1099,409860003831472150),(1100,17594266599438),(1101,409845160357371918),(1103,846779546027999346),(1104,3099395317540793450536),(1106,32039412254177976394047494),(1107,517972787932479526),(1108,63779258556504),(1109,72844680538322124993282214),(1110,2213825487468602064910),(1113,1058466323519627468),(1114,1139539913509396685),(1115,87971601719342),(1116,563012083009781840),(1117,62129319837744),(1118,116562259992721),(1119,788217356233130129),(1120,7464233777429623068099558614106184),(1123,11142297321521979711530),(1124,8634062628074900676755),(1125,1441214006924009504),(1126,30790016974870),(1128,716156463458951307),(1129,128658296430691),(1130,17594266632214),(1131,11142315338119512449038),(1132,10604380193),(1134,846779546028277874),(1135,9003065067944904376434),(1136,170427993702438),(1137,1441220604195176496),(1138,103367400792108542871592982),(1139,4243233067197262110767),(1140,1058448728984215667),(1142,1139543212648366288),(1143,12550750269),(1144,191870416814152),(1145,1139543212648317130),(1146,139100771729565),(1147,113811198836895),(1148,842273197286113395),(1151,3449143),(1153,284753715308100463677694885914),(1154,1080959577744703520),(1155,1053968764360261670),(1156,1135009922515615900),(1159,139102919450829),(1160,3481903),(1161,76473450479738993235148974),(1163,986405979695497331),(1164,113810125013131),(1165,113810124955694),(1167,10671538209),(1168,3383607),(1169,9334894770645156020338),(1170,8670811983990337093746),(1175,463901001410535438),(1177,3416445),(1178,113811198828694),(1179,113810192195723),(1180,10470162465),(1181,213310893555784),(1182,96218006151307),(1183,87971601784979),(1184,8486466158589753508040),(1186,96217938968715),(1187,9335137998013403193519),(1188,950359589014364275),(1189,968388282987126926),(1191,1139544862318485724),(1192,1053958323832209555),(1193,3481963),(1194,8670902060383414247575),(1195,9335137998014544289907),(1196,68722698223645),(1197,1612350795918393382),(1198,1612350795918622790),(1199,8633787858466026315806),(1200,13208386732862775025702),(1201,131955220938833),(1202,4026982432),(1203,119857236664347),(1205,1693422187086413880),(1208,3481969),(1210,94904624852840169098043423),(1211,1062978719843836079),(1213,11142315338119445266446),(1215,8634058125027579117706),(1216,87421711753366),(1217,30789479956497),(1219,12416630957),(1220,1053962723422486666),(1221,833263249520951440),(1222,8486484158686758821927),(1226,62129319903288),(1227,13208332681418425622535),(1229,1139543212648317098),(1230,118208171532426),(1232,4243233054552609906714),(1233,96768164479022),(1234,12765561280205473407007),(1235,10671472673),(1236,8633913992245169733770),(1238,8892393606303452627088),(1239,70730204160208885702017159),(1242,1053945129088696458),(1243,10551893411576601034759),(1244,11806974655894640771104),(1245,10551893412126692425745),(1246,1918659564040838266886),(1247,32340684347767820887670790),(1251,88521357598748),(1252,8486488679886492393677),(1254,933945),(1257,100615985488010),(1258,940872213031908473189024890908),(1259,1666400589322010674),(1261,1445724207648178236),(1263,765690008891220007),(1265,13208332681418425950255),(1266,70729023460508926341406892),(1268,9298244509318241714379),(1269,100616052662425),(1271,1859767),(1272,224858516987944),(1274,26297235985448724523532298),(1275,3691380768),(1276,70730646913613844503167147),(1278,186368428949510),(1279,1072104436920664117441204715567),(1280,14765744211),(1282,579425459663930110651060027592),(1283,11585118260682304167978),(1284,569517707961641409315949715604),(1285,9298240006267967471818),(1286,225331384385924658206408327174),(1290,932345738918355079),(1291,87971601694743),(1293,68723436552224),(1295,139103053611165),(1296,37480832969660159670714408),(1297,14020088509202183315548),(1301,113652751979875015265550420),(1302,130305953980587),(1303,1378133375638200343),(1304,1630361895557636173),(1305,9335106446426121814154),(1311,129205234262155),(1312,7748434238013615292563),(1313,1845914700889494800027447644577810),(1314,120410416431246),(1315,13577366650333038239821),(1316,9298244509318174605513),(1319,205062408601640),(1320,121510733349021),(1321,12618090908207934595091),(1322,1085496717980852429),(1323,1441220604195176480),(1324,1441220604195110944),(1326,63779392733266),(1327,1139543211641249949),(1329,797232803033186448),(1330,1747430194484248616),(1334,8670987639222433071242),(1336,120410080870557),(1337,114363102224523),(1338,1139543212648243414),(1339,9335115471769533120691),(1342,224857711607857),(1343,1612345298024587305),(1351,17531416866987303042629638),(1357,517963990832963606),(1358,1080994218401956011),(1360,100616052662419),(1361,10604478497),(1365,824246703410585742),(1367,1693485416723169396),(1369,129205167079599),(1370,1085481323139833991),(1371,1842004685268148230),(1372,175930249486368),(1373,117279825469335655615528992),(1374,213308745850927),(1375,1824007878944710662),(1376,222104838873135),(1377,12550840490),(1378,1040428282691068039),(1379,129205234262191),(1380,8892380109248801398926),(1381,1053962723153600659),(1383,8486322025257252274310),(1384,896312544523829383),(1387,71032730812578761746538634),(1388,932341891634348177),(1389,1049465169229701254),(1390,846779544954364046),(1393,96768432914478),(1394,9335092953221707718855),(1399,1139531116342132769),(1400,1085496717980688557),(1403,98416425255046),(1405,118208238706835),(1406,15975096566455256473614),(1407,129207314800782),(1408,534845713499540787448108941448),(1410,114912857038895),(1413,31131758528153741401669642),(1414,747788327911460538984306098190),(1415,129204025663563),(1416,164380478373928),(1417,63779392602162),(1418,26391433527334),(1419,11437499272096421175334),(1420,139102919409821),(1422,963870386017198219),(1423,126447528566823),(1425,1049465171377447046),(1426,72845861093901949281116299),(1427,129207784546474),(1428,103366643605651),(1429,117112015798416),(1430,126456051392551),(1431,12617969311018801094687),(1432,10470006845),(1434,7383589410300383433029353218596896),(1436,1657386792527921199),(1437,68723436568618),(1438,164378196393990),(1439,788217906391597191),(1440,788217906391621767),(1441,87421443252359),(1443,87421443268750),(1444,96217938935951),(1445,986399381686542483),(1447,139100771688618),(1449,1139543212312354989),(1450,100066161795102),(1455,8634112154473641828406),(1459,792729753027223687),(1460,96768768532615),(1462,132503232192558),(1464,1085496717980590253),(1466,1657386792527913008),(1467,1657386792527913007),(1469,8782565635006407011434389515264029),(1470,139100771664029),(1471,1139544862318485692),(1472,824256598410469415),(1473,132505379938449),(1474,12618036865563303231567),(1475,13355929156955920621615),(1476,1058466322915647630),(1479,10201276503),(1480,14362542169),(1481,8633913992795529773222),(1482,128104850071694),(1486,7969822190145161461783),(1488,7600878300365559554063),(1489,9664077871),(1491,76171219020333934464827560),(1492,103916399558813),(1493,9298194954321929101383),(1494,57128644883333045166456966),(1496,1135033558256984169),(1502,8671005660219421343883),(1503,12618554848791562485782),(1508,842273747646120104),(1511,1085463728873414798),(1515,14698561611),(1517,7626495531045867648397989466505256),(1518,11437499272096421175318),(1519,139100771754162),(1520,1360149213027319846),(1524,119860592730187),(1528,1085495067438088337),(1529,11437373169657520111647),(1532,11437373171306787553299),(1534,118207768879242),(1535,113260301246479),(1536,594274089419844137426158207116),(1541,413),(1542,1139539910891790493),(1543,747805852612901954708832616486),(1545,6125540256393235927987932551790632),(1552,129207382008015),(1556,1751932692720738310),(1557,321),(1558,4026990624),(1559,68723436617760),(1560,32989308665882),(1561,104576031409769848825667615),(1562,9298240005717674803242),(1563,792729753094307879),(1566,1751930493697449994),(1567,9335137990317962666160),(1568,8597218666330316988586),(1571,416),(1572,3758489632),(1575,563012079788089376),(1576,131953610063929),(1577,1396146124410445865),(1579,2176963526717933445159),(1580,1823983689688825871),(1581,10470228001),(1582,1139543212648169648),(1585,111829881547431942942285874),(1587,1139543212715114672),(1589,1085497268072161425),(1590,86446239594474299149639712),(1592,100066027577372),(1594,34456525915544701768908806),(1595,1441182120482701329),(1596,3288653839),(1597,175924612169745),(1598,65288746528713412862705809),(1601,8855364983772758269967),(1602,842269349196734606),(1603,12215058489),(1604,824254950418817166),(1605,62126433886240),(1608,11806735941475158581280),(1609,10604445729),(1613,307042983687456023622700843014),(1615,9335043388333549133969),(1617,1139513522344231051),(1618,134702188298408),(1621,9335043392731595645081),(1622,62126098341920),(1623,1085481323140030609),(1624,16912392307),(1626,113261912113209),(1627,76470461755878146359566473),(1629,109411734719758510718410799),(1631,9298244509318241558704),(1632,1085463728604979342),(1634,108203104088588605979025455),(1635,8855491099955487432747),(1637,76473450479738993033724076),(1638,8671005666816961405067),(1639,1058470170803527819),(1640,9298244509318174343337),(1642,824246703410520199),(1645,1837530776011939919),(1647,842273747645841542),(1649,138554573144173),(1651,87421443268753),(1652,1499222),(1653,8671005660219421368459),(1654,1139513520800653469),(1655,846779546564903046),(1657,8670811988390866665606),(1660,100615985537177),(1666,108203104115611853010952271),(1667,846779546565206150),(1668,109412029908202684592807978),(1669,1085481321395208337),(1670,1085481322938507406),(1672,1053968770265931818),(1674,102816619511959),(1676,886437612163939256875883356190),(1677,1396179110094872614),(1678,7896026206101245640843),(1679,1657386792527716369),(1682,1058470167984726155),(1683,113810125013127),(1686,1747572581306990609),(1687,1441214007192518703),(1688,1657386792527724591),(1690,594280738806936846278479700010),(1691,8486322008206566809616),(1692,842269349062525062),(1693,8670879544034477555811),(1694,1441254696504721440),(1695,8855473083357954695207),(1696,9335137998015282348220),(1699,91277847448039477437923375),(1702,10551803340134145040398),(1703,28110587807869520008265734),(1706,87421711728785),(1708,130868396936808676827742222),(1713,17044175241230),(1714,563012082002886715),(1715,4026990640),(1722,8892393593657189851278),(1724,517964540790104090),(1726,12765664862997775466522),(1727,132503030800430),(1731,2515296122368783587787465577086982),(1732,1751915099662180358),(1733,27506087995559712257204238),(1736,1441254145809383456),(1737,104576326557677776622018591),(1739,62129386946608),(1741,1080977165501472815),(1745,113811735699591),(1749,343),(1750,62126165450784),(1753,936862535235395729),(1755,720662261974933565),(1760,58830449360938),(1763,9335133493862006169661),(1764,57181517660198),(1766,34458555084417158242156576),(1767,12683968544),(1768,9335137998015013806255),(1769,486447589735653418),(1772,68726725247035),(1776,32438814507037),(1777,463919145969901590),(1778,68727195140188),(1779,1441184320109928477),(1780,102816619511975),(1781,33853944816850376856010792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b942cf81dd0c25 0xfdc259851f075a 0xc0c6f341dd8a8e 0x302c380813f06ce) (w 0xf260b683c88607 0x192a1e6c0f902f9 0x30a455e43ab8756 0x20421efc17b0b3a)) (q (w 0x20f21f3c2f1093a 0x2fa46be42ad855a 0x20c40b3884b107a 0x117444987430caa) (w 0x103e40483ab0ada 0xa943cd86af0fb1 0x107c0318d7504fe 0x5b444986a30e52))) (q (q (w 0x17842e083fd0756 0x15b443286551062 0x13641fb42a58756 0x10562a58111129e) (w 0xd9c2f142a5854a 0x106420a87d68833 0x266c1028817054a 0xa9620783ab0ada)) (q (w 0x37846a68c790af9 0x212441287df076e 0x1a8c32a883111a6 0x205c3d084b51126) (w 0x34a20ac3ab054a 0x16dc34089e506c2 0x19543fd83a909b2 0x34e2a5852f14be)))) (q (q (q (w 0x239c4bd81c307bd 0x1ffc425884917fe 0x152c297849501a6 0x302c380816d082a) (w 0x1a2436f88930d46 0x103c2a382a5102e 0x942152c8090756 0x9fc17d43df9856)) (q (w 0xa9417f82eb05f7 0x103e1d5856d08ba 0x302c38082ff0a11 0xb8e1718822882b) (w 0x59c63689bb0535 0xbfc40b82c105c6 0x224c3518c0b0e02 0xa6e0b687a111fe))) (q (q (w 0x71420480f31379 0x146c1b18365037a 0x31c417888e10ac6 0x1c0417f87e10fc6) (w 0xb043d088ff1816 0xd8417842e38606 0x125430f86310d02 0x221c60587010a5e)) (q (w 0xb8c3ed441b8f42 0xb04181841b0a96 0x311c280829b102e 0x17dc1d582a5081e) (w 0x9ac1fd831a8537 0xd4c6ba82b504fe 0x1c24352806301d6 0x127c3a28d8b0a4a))))) (q (q (q (q (w 0x20f4102814f1b26 0x21944cd86551062 0x23cc20e83fd0bc2 0xb8e40482a58ada) (w 0x5041a986f10781 0xea423084ee8283 0x14d424a81110a16 0x5e44d2852901d6)) (q (w 0x20c437c86a30e86 0x8140a7890306a6 0x178426f83fd1336 0xb042b688f314aa) (w 0x7146148a648223 0xd4c1a682dd037a 0x248437881b511c2 0x94414787010546))) (q (q (w 0xb040a08111107e 0x107440b82a505c6 0x266c5b888f3040a 0xa6c1d5856d10ca) (w 0x16d419a8d868223 0x225c2bd800f1b82 0x5062da89a50872 0x16540e386cd1275)) (q (w 0x229c2bb86bb18f6 0x147c1d787b9098a 0x100c2368471090e 0x12d4280814107fa) (w 0x1d0c3848063001e 0x15ec44b87a1188e 0x212c42488930d12 0xeac2fb88d3107a)))) (q (q (q (w 0x205c088829b0cd2 0x16bc63d807a8283 0x3cc10582130e02 0xac44d08c0b0106) (w 0x212c424857b112e 0xeac0a0883d02ce 0x205c088829b08a2 0x4fc2d387de8283)) (q (w 0x3840b481a88417 0x2f3c0da831100be 0x8c400589a910ea 0x17e02b8b53015e) (w 0xd94219876d0bbd 0x20545c38c591b82 0x1f3402f87ff041e 0x195441886ed01ea))) (q (q (w 0x140442585f70cd2 0x2354075816d188e 0x224c351817b00c6 0x30dc3ff405f8756) (w 0x268458b823104fe 0x202435e814513ee 0x82c0bd806300be 0x1a8c47f88870a02)) (q (w 0x212c44987a1188e 0x5042a3805711a6 0xeac14d8111102e 0x2e141db840680bf) (w 0x85a070c0f5093e 0x27dc31b82370c52 0x19544048aaf0562 0xbf403a80e11062)))))) (q (q (q (q (q (w 0x2094636857b112e 0x5b441e81671092 0x302c3c4870100be 0x1d0c39c87290d46) (w 0xeac3d088ff1126 0x3d421888a481c3 0x4460078d791b26 0x18dc149829709a5)) (q (w 0x2abc4fb82b1195a 0x44441886551012 0x59c426857b112e 0x1d0c0708451107a) (w 0xeac60588930f12 0x38640b85ad00be 0xff40cd81750b45 0x152c1fb8531092a))) (q (q (w 0x4461db813f0fbe 0xd943b484750bb9 0x12b43458d9716ea 0x3ac07d806f18f2) (w 0x6dc08888d502f6 0x20c41db8a5312b6 0x16442d686690caa 0x302c3b987011092)) (q (w 0x224c39c86a3102e 0x1a2435287a1096a 0x336c2fd4141904a 0xd843428a7d0b96) (w 0x152c31886370c6a 0x142455789f705e2 0x164441281411012 0x17c42680e11092)))) (q (q (q (w 0x302c3c487730e02 0x152c61041418756 0x172410284190fbe 0x15b440b8141083a) (w 0x24ea070c0e10756 0x28c419a868b0936 0x2fa42048c330766 0x224c3a18825055a)) (q (w 0x2c2a0a0c84b107a 0x1b42e88363058a 0x5a65bb8c8b12ea 0x5040b4811f0ffd) (w 0xebc00c8063036e 0x21344ae857b12c2 0x59c42588171092 0x302c3b988d3107a))) (q (q (w 0x1a2435287a1096a 0x17c0708c470a02 0x32b415340198756 0x202c16089f7064e) (w 0x23fc605870110aa 0x1b4206411f8f42 0x5060dd8dc106c6 0x1ffc30082770b75)) (q (w 0x20941e4845308aa 0x5a60318c0b0ee6 0x2ddc10781411915 0x15c3508c0b0ee6) (w 0x6dc031816908a2 0x25744b0887702f6 0x205c424884d0416 0x6428e88d31096))))) (q (q (q (q (w 0x1a8c25a88870a02 0x38444987a1188e 0x189200cc3ab00be 0x2ae433986710662) (w 0x18cc1b48a571436 0x1c043ca881710a2 0x17dc2d680191816 0xcbc5ed8ce880bf)) (q (w 0x20243c48297099a 0x302c50d8797185a 0x16441b487910afe 0x213442886331152) (w 0xeac02f88171092 0x1324450405f8032 0x10a41b681eb1462 0x140461687971572))) (q (q (w 0x1c043c48795096a 0x311c1b48a1b14ba 0x21443198c0b0f42 0x234c42588171092) (w 0xeac00c805f01c3 0x197c00a8de28033 0xedc4538577038e 0x9041a0405f8ac6)) (q (w 0xcc41c78b750c02 0xe620a0c591065e 0xff4238416993b6 0x1e5c26489d48377) (w 0x4fe0a7813f068e 0x36b20a7c1bd11c1 0x146a0decc8b0282 0x71e35e880901fa)))) (q (q (q (w 0x4aa0f5c0190c9d 0xeb2105c5a302ea 0x18f2109c8bd1296 0x13ba10bc69b0f0a) (w 0x9062f088ed07d6 0x7ac2fa81c71061 0x12a200cc8170032 0x41c47641c793fa)) (q (w 0x2bc3ff410788ba 0x7ae2868994815f 0x71a042c0850ffd 0x155419a85290a6e) (w 0x3c3a1806f080a 0x235444986a302f6 0xca434a830a838f 0x31d40a7869284ef))) (q (q (w 0x52413b80f9187a 0xde455d414f829a 0x14c434581550a6a 0xff402380c301f6) (w 0x1c0428e820b0256 0xcf2095cc0b0f2a 0x1b462c868b1582 0x55660587011572)) (q (w 0x117c217804700b5 0x82e07d805b889a 0xddc06483290d29 0x1e8461688cd11fe) (w 0x239407d8406851f 0x1a8c3d283b709ba 0x224c3a187390e52 0x1a340468a6c8537))))))) (q (q (q (q (q (q (w 0xa446c803919d6 0x20c07d817e8547 0xb142a087470d16 0x318c2ac87c302ba) (w 0x2094151884b11a6 0x35f41fe84310536 0x35e43518743110e 0x6441e588930f42)) (q (w 0x205c1d588490ada 0xe4418849f02da 0x57641e81670032 0x91e288850f048d) (w 0x212c03184050b45 0x1e8425a81070176 0x212a083c825076e 0x2e0c3b8863f129e))) (q (q (w 0xaa401a810708e6 0xac52f881f036a 0x2a8c01c88310316 0x209446c8c93107a) (w 0x149c5878674820f 0x378c288872c8547 0x168c0b9807500de 0xa9601c88310a52)) (q (w 0x2e140cd85111485 0x14e429b82a50a42 0x1d0c351873909ba 0xe441883b71126) (w 0xa9c15182ac854f 0x21441b48799040a 0x1e540b6883d020e 0x209444987431816)))) (q (q (q (w 0xffc3a58a2a820f 0x1e243ac8527092e 0x1d4c44987431816 0x1412156c7130f06) (w 0xab422b82a50e96 0x1d0c39c87290ea6 0xe441883b71126 0x101422b82a4855b)) (q (w 0xe441883b70aaa 0x18ec3a58200854b 0xab41b482a7148e 0x257415285690ea6) (w 0xedc083884d0b22 0x20f401c8831104a 0x302c3ca87730e02 0x12d444987430e52))) (q (q (w 0x1ba450241078f42 0x161440f81b5195e 0x121c01c802b14be 0x1a2c2b489968057) (w 0x5fc49d87530082 0x13b4288874b09d6 0x11bc031817e854f 0x2022156c3af09ee)) (q (w 0xab439882c58c9e 0xe441884a1054e 0x16b43d084b50d46 0x81415185370a72) (w 0x1e5444987430f32 0xf6437042e39816 0x14a41fe80491282 0xa8c29c853705c6))))) (q (q (q (q (w 0x302c3ca80390b5a 0x81422888930e86 0x342c13e42e38f32 0xda43cc820505c6) (w 0x2a8c243802b10a2 0x212408388d9107a 0x10d4460402b82da 0x144451542e38742)) (q (w 0x15043a4870f0e22 0x149c26482e30607 0x34ea171c5910a52 0x11b4188c95d011a) (w 0x7ac27242ad855a 0x180450f863f072a 0xab42398485117a 0x164401c8831092a))) (q (q (w 0x11b41d7831083d7 0x14444ca42ad88d2 0x180426283951182 0x1d641568473117a) (w 0x33ac17183fd03d6 0x64401c88310b5a 0x1a8c60587890ee6 0x1e8425a88930e86)) (q (w 0x23c42a041eb8b22 0x173c21a85fa855b 0x149c264830305c7 0x302c3c487730a52) (w 0x256a181c8930e86 0x13ac0bf872d0022 0x2652008c4ed0a22 0xab2008c011139a)))) (q (q (q (w 0xab2188c5110a1e 0x224427c84d1076a 0x102c00887590622 0x7ac42583030806) (w 0x2a8c0c8883110a2 0x302c3c488d91926 0x12d444987390d46 0x21242c880390f42)) (q (w 0x460b680190756 0x2654335839516e9 0x11ec45c41eb9122 0x14e40f58511054e) (w 0x14a429384c90942 0x1dcc0cb80391062 0x1d0c3518c0b0f12 0x16443d084b51126))) (q (q (w 0x744151884a854f 0x11ec45c86e083a3 0x14e429b81eb0a22 0x814153804903a2) (w 0x164400883690f32 0x41c228802b109a 0x1dcc3c487950e86 0xe44188c0b1126)) (q (w 0x212441e815d032e 0x640b388170756 0x20c428882008023 0x13340f5402b8072) (w 0xac5238d650a7e 0x164460587890ee6 0xeb4019800a8057 0xc406f81ff117a)))))) (q (q (q (q (q (w 0x9428681330272 0x104c27d803500ae 0x14c424a81b5104a 0x2bbc6558c9f0222) (w 0xe4418818b0226 0x2a8c64988930e72 0xc60b7816d11b2 0x1444287842f0a05)) (q (w 0xac6f1844d0b46 0x224c39480391062 0x1874214813e8067 0x77c61088d314ba) (w 0x302c3ca87890c66 0x20943d08887096a 0x5c401888510066 0x64428e884902de))) (q (q (w 0xeb2083c16d032e 0x12e4258800b156a 0x2022088c05711b2 0xad432785d5098e) (w 0x3764339863111be 0x1e8447f8c0b0f2a 0x14d40bb884b06d2 0x272408381110a5e)) (q (w 0x52c46c8831090e 0x21440198825028e 0x21240b781710062 0xe40cb81910a3a) (w 0x1c74425410782da 0x4ce428856d093a 0x143c14382e30e2d 0x13ec4258ab70a22)))) (q (q (q (w 0x2c24a841d001a 0x4cc41c852f0a62 0x41c42683a70b22 0xda4019882500ae) (w 0x5bc0b8803110a2 0x14740c881971062 0x1ce460587950ee6 0x5b442480391126)) (q (w 0x1ce450084fe8063 0x168c1fe85308067 0x44c449803302e6 0x20941db80110322) (w 0xe441883ab1092 0xbc00540338032 0x4c419b816a805f 0x37c65b81051956))) (q (q (w 0x324c0c580290016 0x41e02b88d91546 0x297c610823113bd 0x20e400580871092) (w 0x4c646c80571546 0x1e6431e8365149d 0x1ec42680410b22 0x71415b82bf0262)) (q (w 0x2fcc185817f165a 0x202435e80fd0652 0xcc22881070796 0x65c41888510226) (w 0x1a8c60587890322 0xe43d088ff1126 0x205c018816d1092 0xce1d580190022))))) (q (q (q (q (w 0x13fc037851102a5 0xedc0bf8de3136e 0x16c42e2884a80f7 0x1ec0b985a307fa) (w 0x1e5c33884390b96 0xe4418856d0c66 0x1ce43518c0b0f2a 0x1ee10288491126)) (q (w 0x1bc06686990a59 0x1a8c0bf89b709fe 0x16cc168406f8e72 0x1c84397841108fa) (w 0x168c21780490d32 0x5cc07d80f5089a 0xedc015807b00de 0x6440cb80391062))) (q (q (w 0x1e8425a88930e52 0xda43cc8c311092 0x9f46858ce28057 0x1e5c33885351842) (w 0x236460587950c66 0xda43cc82050cd2 0xc4019802b104a 0x641d5851d102e)) (q (w 0x9f2024c01102da 0x23642438b89179e 0x2c0758a4080df 0x1bc031808702fe) (w 0xe424389c90222 0x5b446c8aa31926 0x17340bf406f80ae 0x3f45f982bf18ae)))) (q (q (q (w 0x3401488090d7a 0x21341d388390016 0x209402b804900de 0x1e6415a82050056) (w 0xcc33483691862 0x20c40b688170062 0x1a8c008851d032e 0xe43d088ff1126)) (q (w 0xe72006c3ab0032 0xf32008c323052e 0x1ca402d401980ea 0x332c12184a28057) (w 0x26b2018c9131336 0xfca019c5e1116a 0x5dc36b819301a2 0x29441e283e90762))) (q (q (w 0x12609b841d0316 0x2b3a02dc1710691 0x129a037c47115a2 0x1ee310861d0996) (w 0x71444c801312b5 0x4e3d084b501f2 0x21e243808d09f9 0x23615d836b07d9)) (q (w 0x3e40798607077d 0x1cc3a040d181fa 0x1e8447f8899061e 0xc3c16f830c820f) (w 0x44601f81c100e6 0x11411b86970da5 0x3e40ba86db125e 0x4440be411381e6)))))))) (q (q (q (q (q (q (q (w 0x44635f86ef02f2 0x245a098c35708c9 0x2a099c0090846 0x2f5c6e04137927e) (w 0x1e844438621092a 0x51e289818c827f 0x1ffa0a5c1cd0ffd 0x2643ff4153844e)) (q (w 0x5760ed87fe8133 0x1ffa0b3c1cf0ffd 0x9640504095812a 0x27612c809c8143) (w 0x8ba0b5c2750ffd 0x964155416d84b2 0x5ce11287fe82df 0x28a044c0890ffd))) (q (q (w 0x9b43ff40a384b2 0x5fe15087fe82fb 0x262a0c6c26b0ffd 0x21d43ff419384b2) (w 0x71612c8950832f 0x1ffa0e6c26f0ffd 0x2b643ff41cf9592 0x76e42087fe83a3)) (q (w 0x1ffa0efc2591465 0x2d4c3ff41eb9682 0x80656b87fe83ff 0x1ffa112cb490ffd) (w 0x7643ff4227926a 0x8be5e787fe83b3 0x1ffa118cb690ffd 0x162c3ff4237972a)))) (q (q (q (w 0x9ae60687fe8487 0x1ffa136c2591801 0x32143ff426f9912 0x9f612c886484eb) (w 0x1ffa143c93d0ffd 0x341c3ff42a190e2 0xc612c80308547 0x1ffa153c2591759)) (q (w 0x2c943ff42ab99e6 0xade46e87fe855b 0x1ffa15dc2591369 0x96453142d1958a) (w 0xb8e62087fe85bf 0x27e2181c3170ffd 0x2b1c3ff430b84b2 0xc5e55987fe8623))) (q (q (w 0x1ffa10ec21d0ffd 0x25dc3ff433791ee 0xd062f487fe867b 0x1ffa1a3cdd10ffd) (w 0x17943ff434987a6 0xd4e4a387fe869b 0x1ffa1abc2590c91 0x22ac3ff436b877a)) (q (w 0xe3e45f87fe86db 0x1ffa1d0c8010ffd 0x18bc3ff43a792aa 0xece12c89048753) (w 0x1ffa1dacb670ffd 0x6543ff43bd878e 0x19e12c8066832b 0x1ffa19fc259067d))))) (q (q (q (q (w 0x24943ff43bf9982 0x74e0e987fe8783 0x1ffa126c24d0ffd 0x1acc3ff41f183e2) (w 0xf1e49187fe878b 0x1ffa1e5cd390ffd 0x227c3ff421b8436 0x7260e487fe879b)) (q (w 0x1ffa1e9c4bb0ffd 0x23c3ff412f825e 0xf664a287fe811f 0x1ffa1f4cb930ffd) (w 0x75c3ff42d985b2 0xf961f287fe83af 0x1ffa1f5c25907e1 0x9642a643f18926))) (q (q (w 0x8a611487fe84b3 0x1ffa1f9cb3f0ffd 0x34c3ff4087810e 0x1be03787fe81a7) (w 0x2c8a1fdc0391061 0x2ef200ec0bb003a 0x343f940bb8122 0x70448d89a287ff)) (q (w 0x1bbc13f88e1036e 0xbfc34489f7023e 0x47e1ff88170582 0xc9c201c2b31199) (w 0x102640b84078582 0x268a08fc3ff023e 0x31240db840b84fe 0x103634486ef162e)))) (q (q (q (w 0x22442682990f71 0xbfc03b89f7081a 0xfcc09b440d864e 0x101c20643f38316) (w 0x47e08f83ff102e 0x205c5ee80eb044d 0xc9c12887011242 0x9f417f86570072)) (q (w 0x101e1ff811f0ada 0x2674175817d0311 0x72432b840708ba 0x15b408f827d1336) (w 0x98a203c3ff05fe 0x15436f82070506 0x1560e085910d12 0xa5c1498363042d))) (q (q (w 0x302c4fb8c2d0f12 0x85e43b8207864e 0x205c2038669109a 0xa4e0c583368507) (w 0x285a14bc3ff0506 0x12f412c808b0342 0xc9c17f8cad00ce 0x213212cc29707fe)) (q (w 0xfec02ac84900aa 0x101c2d6829704b2 0x2e440984259902e 0x4da098c8310f9a) (w 0xedc098813783d6 0x2124426882510ee 0x62c01c83fb064e 0xbfc0e482590506)))))) (q (q (q (q (q (w 0x15440b413187fe 0x101c2d6828307f6 0x4c61ef80558262 0x378c07583f30b55) (w 0x96409b8b8e84b3 0xa4c42488250316 0x17d441881c90262 0x96617f840707fe)) (q (w 0xa0e42486fd1049 0x121c045824108dd 0x7ec5ce830c8483 0x163c377872503f2) (w 0x9e40da8dc90d12 0x212443989390382 0x51420383ff0482 0x62c12c80310ac2))) (q (q (w 0x154098803914ea 0x1e8425a828283f3 0xc42b0832703f2 0x4c41fd805504b2) (w 0x205c617885080ab 0x7e602a8131864e 0xd2c0c080630db5 0xc3407580ff069e)) (q (w 0x1a2437781c111c2 0xc9c0c0cd67050a 0x4de0c5813683f7 0x72409b88b710e5) (w 0xda40fd818b05fe 0xfec40b884910a2 0x1541ff81f90316 0x3c41c787c880ab)))) (q (q (q (w 0x1ec40db830d01d6 0x312413f82991346 0x2602078c6890dde 0x31459e4137873e) (w 0x10400782390432 0x231c58b8309061a 0xa3469781c1125e 0xa6404487b08083)) (q (w 0x892078cc4901e2 0x60c0c288730206 0x9cc1df41f9916e 0x21e05c80868483) (w 0x9ea12cc1a3116d 0x2c5c1b2836303ce 0x1a243778c2d1892 0x30820f3c3270582))) (q (q (w 0x1a43f940498092 0x9ee204827980aa 0x1542b881e7102d 0x7e60c581f88507) (w 0x96649c825918b5 0x9e613c81f90505 0x98434b803f0561 0x2c5c6298d59035a)) (q (w 0x3fc07b836506c6 0x23341fd8d670dde 0x36b414682c10d12 0xbfc5aa87f90fd6) (w 0xa4e656884c8507 0xb04201429784f2 0x9e414188170533 0xc9c14b805500d2))))) (q (q (q (q (w 0x9e620e891680d3 0x1bbc352864d11c5 0xa7a141c3690e12 0x205c605870104a2) (w 0x121c6d9406980d2 0x3fc0df830e84a3 0x1a613d8068852f 0x1a2414c82830ff9)) (q (w 0xa0e0d18b1c84f7 0xbd44c381f30369 0x1a432541398272 0x138442a405580aa) (w 0x1fac07882ae80d3 0x47c17f83ab1006 0x15c40f340f1903a 0x1fca078c11f01e2))) (q (q (w 0x89208fc11f0756 0x2a6044818b0152 0x3c607881f9023d 0x47e42d828d0ef5) (w 0x3c20f3c4bf07ed 0x37c25f41f38526 0x152c1fb816509b6 0x3dc0dc89bc82cb)) (q (w 0xf845f0836306ca 0x83c4d083ed007e 0xa5c36f884b09aa 0x15434486ef0582) (w 0x1fe201fc28d07f6 0xf841c9805b0566 0x216c66389a107da 0x1b7c40b82c1007e)))) (q (q (q (w 0x7cc02a80f10d12 0x11e42d8845a807f 0x16e11d8d1f00d6 0xfc3348217102d) (w 0x7e43f9406b909a 0x1ac07bc00d01e3 0xbfc146861083e7 0x212c40b81f3041e)) (q (w 0xe4c6a3421780aa 0x1fcc10b885503f6 0x62c1fd884b03e6 0x205c34486df00d6) (w 0xfc3258055001a 0x295c5d8820680d7 0x1c041fa803f064e 0x1ac40b82ff1816))) (q (q (w 0x34078803f0c96 0x213443b884483e7 0x1ac0f98c0b0ee6 0xfe01f864b00aa) (w 0x1ae07f81bf0619 0x2fc4243801d1b65 0x6dc13f83e8803b 0x51402a88e113ee)) (q (w 0x205c16086890dde 0x3fe1ff81f9007e 0x2c3e6819f0711 0x183407585eb07b2) (w 0x2b6c06e830d03ea 0xfa412181b703c6 0x1bbc1b0827f03de 0x1543448c2d13ee))))))) (q (q (q (q (q (q (w 0x17d4418864b028a 0xbfc01f80ff07fe 0x340788415064e 0xdec0e08d1a81bb) (w 0x355469b40ff9032 0x3fc5ee8b1701d6 0x260c1ff866905fe 0x1a243778327185a)) (q (w 0x3744fb82850502 0x150c0f340ff82ae 0xbfc328883d03ba 0x151c2138b1883bb) (w 0x1a2c01e81dd107a 0x6b415880c302a2 0x2c5c0df825b157a 0x3fc40b836317ba))) (q (q (w 0xa1414086890dde 0x30b41b080dd13ee 0x1542b78327007e 0x302c38083271b22) (w 0x684045801c807b 0x260c1ff87b90096 0x9fc01f80dd064e 0x2fe4038401d93ee)) (q (w 0x2cb44128abd12f6 0x742fa88311096 0x1b7c4fb805505fe 0x205c1b186890dde) (w 0xc9c61680dd007a 0x1c046c8803d0c96 0x212200ec3271816 0xf61fd818b03f6)))) (q (q (q (w 0xbfc01e83930c21 0x212c1ff8817041e 0xf606e8055003a 0xf440b82990c95) (w 0x7600e83ff064e 0x1940b0403d8262 0x214201fc6890d7e 0x3c401e4065803a)) (q (w 0x3c6c44071801a 0x205415f8abd061a 0x2cec50381c10db6 0x21245aa83690602) (w 0x1a9437782ff10a2 0x602007c20f0d12 0xe5442483fb0316 0x3c03283690602))) (q (q (w 0x74006881700e2 0x3e01e80551096 0x16a2032c9f10985 0x1d542b380b300d6) (w 0xa0414288150d36 0x21441808369140e 0xc9c40b820f04f6 0x1bbc006800f0ae2)) (q (w 0xfec00e86890d4a 0xf402a884b00e2 0xb1200ec809001f 0x194c00e403d801e) (w 0x1d0c3c78d7c80ab 0x14043d088871126 0x89a035c49f188e 0x25fa038c05713a6))))) (q (q (q (q (w 0x1ac42540dd87ae 0xff440b88d3107a 0x195405788310d1a 0xffc1d3822680d7) (w 0x1c403540af803a 0xffc48d801d015e 0x74329801d0c9e 0x302c3b9814080d7)) (q (w 0x6f2057c3f91b5a 0x213442480f1989e 0x16b46058773102e 0x2fc58540ff80d6) (w 0x5464e9891e8263 0xe41ff80bb003a 0x11cc3a740ff81fe 0x22ec4ae820f0f3e))) (q (q (w 0x2124469884b051a 0x12d407f8817109a 0x214a0b0c06b0f42 0x1dcc40d885b01e2) (w 0x4c400540f19816 0x8e446b82111032 0x19c1d980f105ca 0x244586823304ca)) (q (w 0x3fc0b080630116 0x1ac34486df07fe 0x36b45c08be080cf 0x19c04b816081e3) (w 0x19e00e864f07fe 0x19c00689a70fe5 0x244550800a812f 0x19c3f9818b012e)))) (q (q (q (w 0x1fcc50a800d003a 0x3400e80670316 0xff43cf864e801b 0xcc41408dea80cf) (w 0x296455c86450f2e 0x25e428836914ae 0x16b42fb856d04fa 0x1c04035864f01ff)) (q (w 0x205c0068c0b0f2a 0x19c346400d803a 0x212c424820f0caa 0x1ac00e800d102e) (w 0x22c5d184d480cf 0x341ff806700c6 0x368c1ff400d80d6 0x542006c00d003a))) (q (q (w 0x62c40483ff126e 0x2cd2006c00f001a 0x196c59c8d97086e 0x1d543b785650c3a) (w 0x221c609869b068a 0xcc438087730dbe 0x1a243d0836306ca 0xa346458dad1816)) (q (w 0x74329800c80cf 0x1ae1b088ac801b 0xe3a098c9e908d9 0x3c3bb41518216) (w 0x1f34199866682c3 0x21dc3dc8151171e 0x20243298151911e 0x1e243b98825001e)))))) (q (q (q (q (q (w 0x21340b088311816 0x19a0b0c00d07fe 0x42c0cf89ff0282 0xa3440483330f9a) (w 0x1dcc6d68689189e 0x322c1b387df1816 0x3c0b08817109a 0x544674406787fe)) (q (w 0x1e8c60589710f12 0x2094007880902a3 0x19c01e4161801a 0x34944e98182807b) (w 0x3c404818b0ada 0xf440483ff0c9e 0x16943e64067801e 0xa344ff80eb0216))) (q (q (w 0x21240b08689076e 0x19c40b884b104a 0x3c40483fb0316 0x194c01e800d07fe) (w 0xf6426800f1012 0x268a033c9d30311 0xf404480b90632 0x19a0b0c01d07fe)) (q (w 0x266c114803302fa 0xffc00685e108ba 0x176c3384033807a 0x18cc55c83310522) (w 0x1ee41cd836f0a7a 0x205c3ef88511b22 0x17dc60587010f2a 0x7467c87e7007a)))) (q (q (q (w 0xda4319810e80cf 0x195440b88510f9a 0x16b40198067003a 0xffc0b0801d0ada) (w 0x34b4366805e8067 0x212c3dc83670662 0x20943ef88491b22 0x3c32a8831102e)) (q (w 0x1e8c3ae8c0b0e02 0x17e00e8cf9001a 0x1f3406981990fbd 0x7401e8547102e) (w 0x17c0068c0b0e02 0x19e1ff81610066 0x9fc0b585cb03b1 0x101462482050b6a))) (q (q (w 0x20f442583331a12 0x209442488d30f9a 0x7401e805f00ce 0x1e8c4a983ff02c2) (w 0xcc0708033001a 0x17e197823e8067 0xf42fb8097102d 0xc460587950e02)) (q (w 0xcc2b6803d0b5a 0x364402f8de08063 0x205c3348b190fbe 0x2b04264871480cf) (w 0xda4339861b0852 0x214404686331436 0x16ec1fe840100ce 0x234c4258b87041e))))) (q (q (q (q (w 0x1c0440b88251092 0x1d7460587950f12 0x1e8444387a312a6 0x195426b4067801a) (w 0xcc0188066811b 0x234c65d884a8063 0x205c412883d01fe 0x302c3ca8701007a)) (q (w 0xc400687a312a6 0x2a018c0550066 0x3dc0184033850e 0x3c67c8808807b) (w 0x21cc66a855a80ab 0xfac02a80678316 0x202401e83ff001a 0x316a006c00f0062))) (q (q (w 0x3c404818b13d6 0x36006803107fe 0x216442f8bab114d 0x74006864e801f) (w 0x26e200ec343001b 0x302c38080318d7a 0x9345be8aa3001a 0xf600681530ada)) (q (w 0x54c5be8aa30061 0xc60068c0b0e02 0x93202ac3170019 0xf402a80310c56) (w 0x2640054031801a 0x74c20e806f1066 0x258a01ec00d02a6 0x1dcc5e485ff02fe)))) (q (q (q (w 0x9fc4268c0b00aa 0x172c0b5841d001a 0x75c12685c90682 0xc40a9856d067a) (w 0xc6018864f001a 0x58c2b6864f0079 0x3201ec00d083a 0xdc4510406f91f2)) (q (w 0xbc41ba8dc10866 0x216c0348a7f10d2 0x1c0440788550fca 0x1a63d1875d1816) (w 0x243c37f85ef0d0d 0xe1447a854b07ee 0x9fc1ea4097801a 0x2abc6e382f081a7))) (q (q (w 0x302c3c487011012 0xfdc5168a7681c3 0xe1458c88f50a96 0xc407040f7801a) (w 0x3da07fc00d01ca 0xc407f8aa3012e 0x2a8c5a780e0812f 0x25c070c00d16fa)) (q (w 0xc9c4b540978062 0x1e24406885f0f76 0xe432b410f9816 0x2124671886882c3) (w 0xf9a0b1c205021e 0x43c605870111de 0x195c01c803102c6 0x34f20c0c00d012e))))))))) (q (q (q (q (q (q (q (q (w 0x195c01c818118a2 0xc40b18c0b0e02 0x262204bc00d012e 0x2b0c1af81db1292) (w 0x7f43fe4163801a 0x666165800c8303 0x320cfc2cd0019 0xdfc00641a1859e)) (q (w 0x7661be800c837b 0x320eec2230019 0x1fc4006415382a6 0x79e1ac800c83c7) (w 0x320f7c35d0019 0xe1400641f386b6 0x7ee1af800c83f3 0xb1a103c01d0431))) (q (q (w 0xb54006420f803a 0x396072800c842f 0x320b9c1730019 0xb4c006421985ae) (w 0x8a61aa800c8447 0x3211fc3810019 0x1ed400641c5838a 0x76e0ed800c8487)) (q (w 0x8520efc1df0019 0x8040064215803a 0x9ee42b800c8403 0x3213ec01d145d) (w 0x2df400640e781ce 0xa465e4800c850f 0x303a14bcb4b0019 0x9ac0064299803a)))) (q (q (q (w 0xa7e5ef800c84d7 0x32158c01d06f5 0x95c006427584ea 0xace651800c84af) (w 0x32151c2a30019 0xaac00642a7854e 0xafe677800c8557 0x32160cd3d0019)) (q (w 0x242400642b7856e 0xaee15d800c858b 0x32163c3030019 0x1b5400642cb999e) (w 0xb3e188800c859b 0x32169cd150019 0x2ea400642d590ce 0xb9600e8dcc85af))) (q (q (w 0x3217ac3470019 0x10b4006430186a6 0xc461ab800c8607 0x3218bcb290019) (w 0x37a400643199372 0xd06474800c867b 0x321a1ca3f0019 0x745bd434591ea)) (q (w 0xd2e1b6800c868f 0x321a7cadd0019 0x10fc006435395e2 0xd5e5a7800c86ab) (w 0x321acc3c10019 0x7454741d383a6 0x936126800c86b7 0x32091c1230019))))) (q (q (q (q (w 0x8c00641f183e2 0xd76561800c8047 0x321afcced0019 0xf1c00643638a9e) (w 0xd9e1e5800c86cb 0x3217bc2f70019 0xf34006421b8436 0x4be097800c86d3)) (q (w 0x32047c08f0019 0x564006409b8136 0x75e0eb800c82b3 0x321b6ccdf0019) (w 0x4b40064305860a 0xdbe1f2800c825b 0x32164c2c90019 0x7404943758a56))) (q (q (w 0xcb600e832c8127 0x4aa006c1270019 0x741474127803a 0x9de00e82768257) (w 0x53a089c01d0225 0x7434a414f803a 0x7600e8110851f 0x1882088c1970369)) (q (w 0x3cc06280c716be 0x39e0738110832f 0xdee2ae806306ba 0xfdc54e86270d0d) (w 0x7e41a2854b121e 0x1f7c1a3828886fb 0x1a241be88090d7a 0xd1e01880970fe6)))) (q (q (q (w 0x214439180fd0255 0x1afc40488490d7a 0x17d441887f30d12 0xed2095c347012e) (w 0x49c391417f82fe 0x1fcc424882510a2 0x20c434488090d7e 0x25c09580ff0bea)) (q (w 0x20241bd87f281ff 0x1a2435f85f51062 0xa1a07fc0ff012e 0x11ea093caa306fa) (w 0x16e431c8511085e 0x2abc0fb89951172 0x1af4428887719c6 0x254c42687f31092))) (q (q (w 0xfec60587a30f12 0x3fc09384511096 0x25e1028031012e 0x23645f9827313bd) (w 0x1bbc3f988490d7a 0x3fc40483fb0d12 0x3f42a84097812e 0x20943f983b71312)) (q (w 0x20241fd81731092 0x25e04b80ff0062 0xad4093c3271199 0x25c3f981fb01fa) (w 0x25e07f880907f6 0xc6a07fc6550045 0x30b4299831d004a 0x37040db836107fa)))))) (q (q (q (q (q (w 0x21dc469890703e6 0x193c07f836d1096 0x4ae0b98205109a 0x21241a3cd0519d1) (w 0x193c3d1875d1096 0x2134018812b104a 0xdb40fd412b812e 0x1fba1bdc05701fe)) (q (w 0xd1c425437d8caa 0x1e8c3ae8849104a 0x4ac1bd864f109a 0x193a095c031012e) (w 0x7cc4288361093a 0xd1e551884d068a 0x4fc412820506f5 0xad410b85631a0a))) (q (q (w 0x1d74425884d068e 0x4ac42483fb0f46 0xea2018c031012e 0x1af461640979afe) (w 0x35fc61f85308257 0x6f42a381b5084e 0x186a10bc17302a6 0xd1e5af88110c66)) (q (w 0x7cc1bfc3610255 0x212c469813e8703 0xad40a98205027f 0x17cc3dc43858702) (w 0x20243f98849104a 0x26242fa84951062 0x78c15b817f012e 0x5cc1c08229070a)))) (q (q (q (w 0x2f204bc03102a6 0x2f61c6815f02b6 0x2f45c1854503e1 0x6d4297816b03ea) (w 0xd7404f80d716da 0x27e09682cf00de 0x86c2b682f503f6 0x2f601e80970062)) (q (w 0x20243f986bd0019 0x2f605e85f51062 0x14cc171846307e1 0x35c5b681b50222) (w 0x1bc0b1835d03f6 0x2f404b80310436 0xfbc09c87cc81af 0x36ac307815b01de))) (q (q (w 0x11041d685530fe6 0x12542588c3f03d2 0x20c409285330a62 0x7d400582a100a2) (w 0x7bc57182e302ce 0x8645b681b502d6 0x2f406b81fb0342 0x146018821b012e)) (q (w 0x21402a809f06b1 0x236413582ad045e 0x54c01e8c931546 0x154201ec0310436) (w 0x21c4128989076e 0x212415687f301fa 0xf46498aa311b2 0xc402883fb1012))))) (q (q (q (q (w 0xd2c2b681d6807b 0x1460a98055059a 0x35fc61f8d110a61 0x193c028829f036a) (w 0x39410282a306da 0x25e02b80ff06f6 0x9f401f80fb0dcd 0x1ee44188899185a)) (q (w 0x1fcc42588d3027e 0x193c12089a300c6 0xfc0a58ba6807f 0x2fc1518361040a) (w 0x15c0058655012e 0x14407f837b01ca 0x9ba01fc03d0062 0x2a8c46c82d704e6))) (q (q (w 0xf407f82a3007e 0x2e446c879a807f 0xa8c1b0803f04fe 0xfe018803d01fe) (w 0x85c213829709ad 0x5aa04bc54702e6 0x7fc32a8097067a 0x52c18d409f80a2)) (q (w 0x88c5658ba70252 0x3940b9865509ae 0x214205ec09f00a2 0x7ec15a88d308fe) (w 0x1e84443809f017a 0x373c0f940bd80a2 0x9fc34e8d7f0522 0x214205ec64f017a)))) (q (q (q (w 0x262404f84950f82 0x212415680b90ac6 0x212c6498aa311b2 0x14401f864f017a) (w 0x1fca018c03d0062 0x252432b870701da 0x1bc1b081f908ce 0xb3c02a85c906ba)) (q (w 0x15b40a98b27025a 0x22f422180b6807b 0xd4071810d0426 0xc74643827317fa) (w 0x1a40da83990be2 0x7cc1a2829f06c2 0x1a2438481db0cd2 0x191a01ac0e5040a))) (q (q (w 0xd4114803f833e 0xd9c018803d01ca 0x26bc1e240358cae 0x9cc06e40518132) (w 0x14401a803911b2 0xd6018803d03b6 0xfe072803f06cd 0xbbc417850d1411)) (q (w 0x1c1e782db1062 0xc741b081f3007e 0x1c241ea839d0f36 0x9fc34488930e72) (w 0x5f44bf83af10da 0x76c018803d006a 0x7e450f82f6807f 0x21b401f818b1546))))))) (q (q (q (q (q (q (w 0xf40ed803502fa 0xc401e80e10062 0x2124684883c806b 0x254c102884b104a) (w 0x15b401a82010f46 0xdfa01ac03103b6 0xf60f781f91546 0x7f44084035806a)) (q (w 0x32c4557403f9016 0x7ba034cc0b0f12 0xd4034409f86c2 0x7e40bf82b6806b) (w 0x1a655188d906ca 0x1ee40db827f03a1 0x1af40fb82e51892 0x1a4404884d0fe6))) (q (q (w 0xba44de40b7806a 0x4c17e83350022 0x1c2442488090256 0x2abc03486890d7e) (w 0x374c60585d10f12 0x2094425883d17d2 0x8140a9884d0fe6 0xf405b80350062)) (q (w 0x2c04c80e68027 0x11b201ec24306ba 0x1ee4239830304e6 0x21dc42881f71172) (w 0x212c42687f30d7a 0xc40e9803d02a6 0x30d201ac013006a 0x202201ec20502a6)))) (q (q (q (w 0x1a60f7836105e2 0x19742878bdb0ce1 0x1d341948de30642 0xad403483fb01fa) (w 0xf40f781fb06c2 0x1c2437787890f2a 0x209442886891816 0x202442687f31092)) (q (w 0x4e0188013006a 0xd1201ac1db0401 0x1094374403d856a 0xc0416a81b50222) (w 0xa22034c1530bc2 0x14dc3d3400d801a 0x220433786630a72 0x1c141bb83731266))) (q (q (w 0x1af418c81690e06 0x15b42e186330b96 0x86c03488511092 0x32034c153107a) (w 0x1fcc40480690d7a 0x2362006c0310026 0x54c009800d041a 0xd62b6803480d3)) (q (w 0x1fc117808506b1 0x1a401a800d11b2 0x36009803102a6 0xa3c2fa874d1061) (w 0x2c2e580bf10d2 0xb040288c67040a 0x1c24377827f052a 0x1a244fb8361047a))))) (q (q (q (q (w 0x1af442587b90256 0xc440487f31092 0x4c006808703a6 0xba444d82b0806b) (w 0x79433180630c66 0x111c5d3858f046e 0x1fe15a81f280d3 0x9fc028806906dd)) (q (w 0x4ac35e89f706ee 0x20f440481d30436 0x1fcc605878910a2 0x4c0068031006a) (w 0xd6009808711b2 0x21441b9814f038d 0x9dc2e580fd18ce 0x8f410a8d091ba6))) (q (q (w 0x27dc00c82fd04fe 0xcd435f86ef12a6 0x1a243d186bd06c2 0x2094425812b17d2) (w 0x20243f98849107a 0x3401a80130062 0x1d0c0b882a48027 0x101444985a30e52)) (q (w 0x212441e88250fe6 0xd400983fb1096 0xaaa006c031001a 0x15b400680ff069a) (w 0x8043c5812c8027 0x193c018856d0026 0x226c3ef4013801a 0x2c06e837500c6)))) (q (q (q (w 0x7ea00cc83d01fe 0x318c15a801902e6 0x1e8444386551062 0x66425883d1092) (w 0xe9429c85d31bc9 0x126c252820f0dca 0x2ae452e861d0852 0xbfc00c88510c66)) (q (w 0x302c3c486890e12 0x1e8444387a30eba 0x234c425883d1092 0x318c01e88508033) (w 0xfec55180358f86 0x20f442588d30032 0x1e8444387f31092 0x6600680310026))) (q (q (w 0x24c03a83bb0ef1 0xa6c1fd833505fa 0x212c4698be9104a 0x254c3f98849107a) (w 0x6434487a30d7e 0x3432780310026 0x4c4437846e801b 0x4bc32b40138ac6)) (q (w 0x2540964019801a 0x34a018c1c906b2 0xd540f182310742 0x15ac02b8227004a) (w 0xf600680190062 0x11941b483a10f99 0x1e84095873706c2 0x3400c812f1062)))))) (q (q (q (q (q (w 0x212441283b71012 0x4bc418803d00d3 0x2324112403d801a 0xf40c58337030a) (w 0xf600c800d0062 0x6600c80310019 0x74c06e82fb00a1 0xf4006812f1236)) (q (w 0x1a441840198032 0x6600c800d025e 0x1f3449f81eb0065 0x224c1db873908ca) (w 0x20244248337104a 0x4bc41880190316 0x5444124019801a 0x3403880bd109a))) (q (q (w 0x2e4454d40318032 0x20c411380eb0216 0xce097864f107a 0x1e942bb865914b9) (w 0x193c2b1875d093e 0xedc41e884b0f46 0xb1c01ec8311092 0x4bc0188033104a)) (q (w 0x316a018c019001a 0x2aac08a803380ce 0xc40c580a9030e 0xa1a006c00d0032) (w 0x6043fb401981ee 0xd740da40318fea 0x203401f880e80a3 0xc601887f8807f)))) (q (q (q (w 0x2034408849d101d 0x1ff43b387d480cf 0x56424e406996aa 0xc61fd884d0062) (w 0x3941b3817f0369 0x1d610281ee80e3 0x1d2042cdcf03cd 0x127c101409386c2)) (q (w 0x256418883d1012 0x15743cd80630815 0x2a644986a30fe6 0x2a8c46c81d900e1) (w 0x20c40ae88090152 0xd9c0f983610ca2 0x36dc5114071801a 0xd14428884d093a))) (q (q (w 0x212c6498aa301be 0x1c41c0818b00aa 0x343258c0b0f2a 0x694404405583f6) (w 0x1fcc34486ef00e3 0x15415a86511062 0x14d45114055801a 0x2a8c428884d05ee)) (q (w 0x302c3ca818b1096 0x92c2c4816a8153 0x1461ab8050816f 0x7bc1b082f100cd) (w 0x16340e7846e80cf 0x2660ae83d10132 0x18c19287570afd 0x32fc2c785831346))))) (q (q (q (q (w 0x34e0a980bd86c2 0xc4c304858108dd 0x634522841304a6 0x35e0a9800d02fa) (w 0x35c41880d31011 0x1540a9856f0ca2 0x259c18a40d3801a 0x20243f980fd064e)) (q (w 0x3941de81b5060a 0x15bc328883106c2 0xd9c0f980d302a6 0xef40da829f0132) (w 0x1540a9856f001a 0x2641b3819f01ca 0x15400683bd036a 0x2660a9856f01ca))) (q (q (w 0x135a069cd7f19a1 0x54c0b9800d0ca2 0x2cbc16c873a81af 0x2e40d48c871722) (w 0x202407e80bd031a 0x76417983610f56 0x54c06981b505f2 0x2b2c25b883101ca)) (q (w 0x85c24a80d7000e 0x39402a800d1312 0x2f60a9809902e6 0xa7c32883490369) (w 0x88440240dd81ca 0x20c44b280e19022 0xd843d580bd0ca2 0x15bc04c80dd03e6)))) (q (q (q (w 0x2f6006805502a6 0x1ae206ec59f06a1 0x201a071c32712ce 0x38c3f940e78c86) (w 0x57406e85b701ce 0x67c33f83670b96 0xd2404b81b5194a 0x15400686511062)) (q (w 0x54c2b780e5040a 0x2f411482b50132 0x38407e8126812f 0x194441882b50fe6) (w 0x34c0da819f01ae 0x2f4072800d00aa 0x25e0a98099012e 0xd241b383050369))) (q (q (w 0x236405c808705a2 0x15bc04b80391546 0x154006815301ca 0xd740ca81b4810f) (w 0x21c006805506d6 0x2db40e68cbe812f 0xdac02881ef06ba 0x25c043800d00aa)) (q (w 0x34329800d0c96 0x394047864a80a3 0x7ba02ac051001a 0x7ba043c1af05ae) (w 0x26c1ab824d016e 0x2cc429d408f825e 0x154047409790a2 0x19a047c00d00a2)))))))) (q (q (q (q (q (q (w 0xd5c0478c0b0e02 0x14402a812f0136 0x26c0438259001a 0x1440068055025e) (w 0x9d202ac00d0c96 0xdfc0f740678112 0x21e097809b01ca 0x24fc0f7823f0f51)) (q (w 0xf4c00580870316 0x6bc072821d00ce 0x4bc006809b0366 0x34325805500a2) (w 0x3312006c00d0ca6 0x204442c885f1762 0x2a8c1fc800c80a3 0x2bf202ac36103f2))) (q (q (w 0xa3403b8d310716 0x1a2443085cb0b7a 0x3409d8c0b0ee6 0xc9c057880a80cf) (w 0x15403340879b5a 0x231c4244067909a 0x1e8c4888205051a 0x2fca044c809001a)) (q (w 0x23e3fc8d3f18a2 0x19c1fd88090112 0x19e00687a111fe 0x15443082490c8d) (w 0x231c1e1405580ce 0x19e1468be104ca 0x20240338d351055 0x15b438e87a31222)))) (q (q (q (w 0x1f3c1164089801a 0x1b4319872118b2 0x9944c6869b035a 0xa345f0837706e6) (w 0x1e8c48883f9010e 0x4ec03b8451109a 0x1d840b8805c8133 0x994463898d0fea)) (q (w 0x1e8c488828d17c2 0x23c006880907f6 0x23fc04c83fb1012 0x6d40f280890f42) (w 0x81400685ad03ba 0x226149803e80bb 0xfc426803100a1 0x23fc3d1875d021e))) (q (q (w 0x17400680890f42 0x5ea018c055040a 0x21c426403f8226 0xfe01f889880a3) (w 0xc4006809f07f1 0x212435e80408063 0x244447f8809001a 0x302c3d187a10e02)) (q (w 0x212443b8cc48083 0x23fc0478041001a 0x20243d187a10eba 0xc6006803107f6) (w 0xa62020c2b503cd 0x6b202ac2391622 0xddc02ec83f157e 0x7b442c871d11aa))))) (q (q (q (q (w 0x322c58a88c700ce 0x36b418f87010022 0x302c146804d00e6 0xa62008c7a31222) (w 0x1b44560879b06ee 0xff419a869118b2 0x1c7443e88431416 0x18c641807300da)) (q (w 0x1efc43185ad007e 0x1e8c48887f900c2 0x324c0fc816480cf 0x21e01c818b1546) (w 0x9fc64882eb0f19 0x34605879b0e02 0x178443083610ada 0x2c7c00640898062))) (q (q (w 0x23841618c58811f 0x229a04dcac10133 0x26c463409f857a 0x346c3d189110db6) (w 0x26fa04dc7a111fe 0xfc0cb80f9050a 0x224c3518899125e 0x1e8447f8d1b110e)) (q (w 0x2de12e89f6815f 0x9a204dc09b015e 0x2b0407c89bf18b2 0x27dc0f2830d0586) (w 0x214c0da832711c2 0x5140478d1b0136 0x1e8447f87a31222 0x17c1cc408f801a)))) (q (q (q (w 0x10cc43083610f36 0x19a44348dc10b96 0x2bf202fcc0b0e02 0x1872057c26104b6) (w 0x40431b86e5065a 0xedc001c9bf0006 0x22644028197002e 0x1c0413f825d17e2)) (q (w 0x1ebc3d088871816 0x15f44068211046a 0x2bc2bc85970b1e 0x1e8c3ae8b5f0d12) (w 0x18c68640b99016 0x2e421d8afd100a 0x17c057857d075e 0x2d7c40682350f5e))) (q (q (w 0x1d74344808f1016 0x102047c00d0f46 0x17c1848361040a 0x2d543d5895f0382) (w 0x23c3fa87e90fee 0xc404487a111fe 0x10cc64d4041801a 0x9a44348dc10386)) (q (w 0x2af2044c7a31222 0x346c186806d187a 0x1a8c19389f7007e 0x7043d088ff1126) (w 0x224c351803e811f 0x16b4047800c807f 0x2e61f18064811f 0xbc40f2870d0cc6)))))) (w 0x21640da8633064e 0x302c3808789011e 0xc41a980410bee 0xbd8ada))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2268332863415512047093436334161570205229580409074457067526),(6,46),(7,623992510446709197962950139942),(8,23021327197289189431321220744708771696280512757791),(9,59488064575352934304170806822050816103),(12,139102919442589),(14,1072090532207275337998464704534),(17,117661637206151),(18,14161666199),(20,113811735502881),(21,583942155996585598118711701361160880242694),(22,1693492006074777656),(23,527426233476203905599208038538),(24,8855473083362519007347),(25,824246153184952353),(26,916123083652834356365210902615),(28,1761313),(29,128102769434758),(30,8634112174271495594063),(31,32040334496790677473714190),(32,76473044412653300525981728),(36,581901642010817710317032857633),(37,118208171581585),(38,508932598563856398),(40,72544035498874965892390944),(42,6125550162029170395355732733394982),(43,14698537099),(45,911224825362320089969479507985),(46,4665493981526539683044809479774214),(47,5131895322898580735234621720313888),(48,25840670990353),(50,37783064406563713448386600),(51,26127151987895027422099600045327007331110701285408),(52,96723363547925487659778078),(53,6973085458485666381838),(55,100066967830643),(56,1396215945881862175),(58,1540139),(59,8855473096556791848992),(61,916177787546131378791088799762),(63,1540147),(64,11437499269896189689875),(65,517972787932028935),(66,97867943772192),(67,1139531112852119585),(68,1382802750809044680330089144173297673814786058),(70,70730241049202229855207539),(71,8670487685229176946719),(73,499755),(74,8043744286520898011167),(75,138553096110195),(76,1002825127815177017203106242575),(77,38884584281562563884103208037796544543),(78,5829819724262903169071),(79,37480943641132245744697382),(80,7600707155339020124207),(81,7600770205733803311151),(83,76170370235876478154375255),(84,623994323982931539591819059233),(87,15975092060657075617823),(88,12322780866295170981919),(89,58830448975883),(91,247723820914573327),(92,37783064406563714589237288),(93,8671005660219421483147),(94,4766935764288980156518187271454751),(96,100065222189088),(104,23576710133417695275835402),(108,539807449250148080243411411059),(109,1058466322378367123),(116,4381525416582241217224683948228744),(120,747771098652333547634081218592),(127,13893034119),(131,19109822793423367188100046196108943382),(143,96722921060268090038018080),(145,453139555692417297216544383126),(147,3691397142),(153,1058466323317743731),(154,15532676472404940611606),(155,716158662683476102),(160,111225750706041202963619897),(161,1135020363647705166),(163,63227757518873),(170,37780666001032322121588742),(172,11437373172406299140127),(176,126456051949601),(182,1053936882281431087),(183,797231703320035375),(187,129207314825423),(188,1288047087694594070),(189,1288047087694594062),(199,1058466322848342167),(201,833263249386504239),(203,916146359717950851494646571027),(204,12282405043),(205,47834259308566),(206,1441182120482643985),(207,12148170899),(211,826971452515142071626267508750),(214,222104838832168),(221,113812742193227),(222,16980091061),(226,128657021624367),(236,12685058205),(238,15772000427),(239,1139539360531693615),(240,131956831027247),(243,12617924778),(246,247724370401951767),(247,1540266),(249,1540274),(252,16980091037),(253,1458346),(259,1342130966025822218),(261,3724368744993824620565539639617852106329964558),(263,1378131176279400466),(271,103371201321320822661120055),(277,30830486416546749686562822),(281,131951059410991),(285,1360130521329647633),(291,940945655644502052919950630969),(295,1917101),(296,1085481322938622097),(298,103916063883296),(299,1085496714423672977),(310,594274089346003109689253003311),(312,7637663695530825400353),(316,8670956120623520301171),(317,139103992914035),(321,64684246689392452439253131),(328,100617327837352),(329,131945086705696),(331,120410080772243),(333,4243215057748434214943),(334,93694961001327506592374815),(335,16980025522),(339,6973693518109889052719),(343,1892438),(344,4575067278447493840924),(345,139100503212171),(349,128654806958127),(350,307043890308155370335036063782),(351,103366375063686),(354,138550546153628),(356,129205234229382),(357,129207784521867),(361,12282314903),(365,819754100241612915),(367,797231153564221487),(371,16624648679265192862998538),(373,9335137998014543954035),(374,9335137998014544150709),(376,175925887426592),(382,10551947481160811274251),(386,12147990675),(389,70730646913613844368941103),(392,1053962723153567791),(395,12617703571),(405,50184320121860138040179832348880232454),(410,409868250168680467),(413,87421241925767),(415,76473450479729094610018351),(416,129204831215731),(417,15772123275),(419,916151800031929279537000103990),(423,103364764524686),(424,8560329705973458714759),(425,132506923581613),(429,1992482575180009390086),(430,1482922),(431,139098959634589),(433,8080520681630714650758),(438,100617327558790),(442,139100503122067),(446,100615917846558),(449,34760565381073157317124143),(451,508950191756541983),(456,15532676472404940611615),(459,118208171483271),(472,1040445326933696657),(473,1080943079433035808),(484,927803648799670303),(495,1139543212646916128),(501,7600882804521855770671),(509,704545),(532,13873563895874768879689),(541,355810761995714591),(542,100063141814304),(558,9335137998015014060238),(565,936862535235256395),(573,3099417838839076028432),(576,916151799441246122774821748752),(590,563013182924087356),(593,1139543212648005808),(597,360331405596942367),(602,3449191),(628,121510599155912),(640,3416427),(657,1558296054712647754),(660,1558295504352788506),(683,986405975736017011),(686,10551929453568162258958),(687,355810211233259542),(694,15436898419),(716,355810211233259546),(717,111225787599517254211239984),(721,463918595677175822),(725,83568722632727),(749,33853944816841031007174696),(762,1761394),(769,720663361352769670),(770,93700237342093589631852566),(779,70730241085243671257931891),(785,463901001410535466),(805,1892466),(807,1499250),(811,126458199982195),(836,432),(838,8486466158039661658246),(843,222652312666118),(847,8855473096552094556231),(849,3514655),(853,13208386729564038815782),(862,1491001),(863,3547423),(865,65289410557456870878118033),(868,3187043),(870,3186983),(871,3186987),(876,6715263390866586460175),(877,463901001343385614),(878,24181431311148993462222862),(879,3547439),(881,3186995),(884,1139543212648169641),(887,3547447),(900,3547457),(902,68727194976312),(908,3318099),(910,9298240006267967594703),(913,10551929453568162258970),(916,3514703),(924,3514711),(929,3514715),(933,222657078026316),(939,1134993975368638494),(942,3481959),(949,311),(957,11806970149549589790752),(958,98409981984790),(971,68727195009084),(973,4026925088),(976,420),(977,424),(982,927828394320977935),(993,563013181917323351),(999,563013732679770189),(1070,1139543209493766259),(1072,1139540460714754163),(1076,517973337956999210),(1081,10201727009),(1090,8892393607397057691680),(1091,3449203),(1096,1693417239149863000),(1097,428),(1098,986405979695439987),(1100,17594266599438),(1107,517972787932479526),(1108,63779258556504),(1110,2213825487468602064910),(1113,1058466323519627468),(1117,62129319837744),(1125,1441214006924009504),(1128,716156463458951307),(1129,128658296430691),(1130,17594266632214),(1132,10604380193),(1136,170427993702438),(1145,1139543212648317130),(1151,3449143),(1160,3481903),(1163,986405979695497331),(1164,113810125013131),(1175,463901001410535438),(1179,113810192195723),(1180,10470162465),(1184,8486466158589753508040),(1193,3481963),(1195,9335137998014544289907),(1196,68722698223645),(1198,1612350795918622790),(1199,8633787858466026315806),(1200,13208386732862775025702),(1203,119857236664347),(1217,30789479956497),(1229,1139543212648317098),(1246,1918659564040838266886),(1247,32340684347767820887670790),(1251,88521357598748),(1252,8486488679886492393677),(1257,100615985488010),(1258,940872213031908473189024890908),(1259,1666400589322010674),(1265,13208332681418425950255),(1268,9298244509318241714379),(1269,100616052662425),(1271,1859767),(1274,26297235985448724523532298),(1275,3691380768),(1286,225331384385924658206408327174),(1316,9298244509318174605513),(1320,121510733349021),(1326,63779392733266),(1336,120410080870557),(1337,114363102224523),(1343,1612345298024587305),(1357,517963990832963606),(1360,100616052662419),(1361,10604478497),(1372,175930249486368),(1374,213308745850927),(1375,1824007878944710662),(1376,222104838873135),(1403,98416425255046),(1405,118208238706835),(1406,15975096566455256473614),(1407,129207314800782),(1408,534845713499540787448108941448),(1410,114912857038895),(1413,31131758528153741401669642),(1417,63779392602162),(1418,26391433527334),(1429,117112015798416),(1430,126456051392551),(1432,10470006845),(1441,87421443252359),(1443,87421443268750),(1450,100066161795102),(1455,8634112154473641828406),(1467,1657386792527913007),(1471,1139544862318485692),(1480,14362542169),(1488,7600878300365559554063),(1489,9664077871),(1503,12618554848791562485782),(1520,1360149213027319846),(1529,11437373169657520111647),(1541,413),(1558,4026990624),(1566,1751930493697449994),(1571,416),(1572,3758489632),(1580,1823983689688825871),(1581,10470228001),(1582,1139543212648169648),(1585,111829881547431942942285874),(1589,1085497268072161425),(1595,1441182120482701329),(1598,65288746528713412862705809),(1601,8855364983772758269967),(1603,12215058489),(1605,62126433886240),(1608,11806735941475158581280),(1609,10604445729),(1623,1085481323140030609),(1626,113261912113209),(1634,108203104088588605979025455),(1638,8671005666816961405067),(1651,87421443268753),(1660,100615985537177),(1668,109412029908202684592807978),(1676,886437612163939256875883356190),(1677,1396179110094872614),(1678,7896026206101245640843),(1682,1058470167984726155),(1683,113810125013127),(1687,1441214007192518703),(1691,8486322008206566809616),(1696,9335137998015282348220),(1703,28110587807869520008265734),(1713,17044175241230),(1715,4026990640),(1726,12765664862997775466522),(1741,1080977165501472815),(1745,113811735699591),(1750,62126165450784),(1760,58830449360938),(1767,12683968544),(1778,68727195140188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbc433180b90cc9 0x2e619387010f12 0xd8447f807f11c1 0x2d540e08c2d0f42) (w 0x2f600680bd0fea 0x201c05881771969 0x15d455f80470cc6 0x11e0e18b0b0ae6)) (q (w 0x11c1348045040d 0x83c589861d092a 0x2b0455e86cf0dc6 0x5ec57e80c30502) (w 0x1a8c34485ad1132 0x302c3c488930e52 0x1e8444387a31222 0x11b41fe8334808f))) (q (q (w 0x55457f8487100e 0x11c03180731742 0x18438087af1572 0x1fa440886331816) (w 0xc400680bd1016 0xb9c08340478082 0x29fc15e82110412 0x1d7442f8563114e)) (q (w 0x23fc0e08d1b0f46 0x29fc0d640618f42 0x84410485630d2e 0x1b6c01f819701f2) (w 0x221c3d1875d1132 0x1e8447f81c11a36 0x221c0cb8154807f 0xc3401f80730f42)))) (q (q (q (w 0x1e8447f8061064e 0xa1405c403f8382 0xfc42c863313ee 0xfe0068c0b0bee) (w 0x20c2ea80431379 0x10e36d88691b82 0x26fc00b8b550619 0x187468d82c30086)) (q (w 0x257c0e08a7f13c6 0x1fd43ab87f70ffa 0x23fc3d1875d007e 0xfe00687a1110e) (w 0x1e5c33884391a9d 0x10e066835b05c2 0x10c0e18017114d 0x1a8c44c817b0166))) (q (q (w 0x221c30e87951126 0x1e8c3ae84290f42 0x2022021cc0b0f12 0x1040188047007e) (w 0x1b6424380128063 0xc2009c0631742 0x144006403182c2 0xd72020c6690b5a)) (q (w 0x15b40084047840a 0x1a8c0e080668023 0x81400888551126 0xb742b6804106ba) (w 0x2f82008c00d0062 0x322c465832300aa 0x1fd43fc81c1051a 0x1c0401882dd0022))))) (q (q (q (q (w 0x343d189111816 0x342008c8090b5a 0x3314453821107ba 0x47c5f08451020e) (w 0x1dc42688cb0646 0x1d744888c0b0e02 0x232a020c1c10f46 0x1c040208855064e)) (q (w 0x31c31040419816 0x20c4df82c3061e 0x164c1468be1125e 0x1fdc4af81c1198a) (w 0xb7402087f50ff2 0x23fc3d1875d1222 0x3702020c7a1110e 0x9841d7847308d6))) (q (q (w 0x1d744b0895d1176 0x2e84028c0630f46 0x2d7c406804d051a 0x10440587e9101e) (w 0x46018800d0022 0x1063d1891104c9 0x209c0bc8aff00b9 0x6e40f6806306ee)) (q (w 0x1e6c21d86a3037e 0x344498b150082 0x21643fa803105ba 0xc1c55f807a80ab) (w 0x22642ae817b01e6 0x1a8c38c81bf04be 0x1763d088871126 0x1b462c8c3d0101)))) (q (q (q (w 0x244447f805d04d2 0x1b242b287a30f42 0x3402a8ac1157a 0x1fd42d6803105ba) (w 0x221202ac031008e 0x350416f86310916 0x266c2f084a316fe 0x341938055037a)) (q (w 0x4401881b10ada 0x188a02ec08f00ab 0x76403f4047808e 0xc402e806911c2) (w 0x23fc60587010382 0x17600680550f42 0x128c102827f0c45 0x15402e81bd1336))) (q (q (w 0x44018856d001a 0x97c04c40559012 0x15401f801080bb 0x4f415882f0807f) (w 0x17444c817b187a 0x2b0455e82850502 0x1fd401f866913ee 0x224c351803105ba)) (q (w 0x1e8447f8c0b0e02 0x26c3f9403f801a 0x3402a803f0382 0x8240cb8b0a807f) (w 0x10413388990422 0x1e8444387a31222 0x1e8c3ae801280bb 0x10a009c80d0fd2)))))) (q (q (q (q (q (w 0x204400983470c66 0x1fa440587a1110e 0x229a009c80d16be 0xff41d785bb015e) (w 0x1b64243846d08de 0xb7402e80631742 0x202c3d189530d12 0x1764068b5f0fd2)) (q (w 0x1a5c58580170af9 0x22640bd81970166 0x1e8c3ae88930d46 0x15f2030c7a1110e) (w 0x18412f825d057a 0x19a402e82811582 0x1fa45af880d0026 0x1e8c3ae803f1016))) (q (q (w 0xb74006801100aa 0x11c42440118062 0x4e0188809001a 0x7043d088ff0539) (w 0x20241fd800d1092 0x4600987f30022 0x27a009c0630081 0x1a5a018c1c1016e)) (q (w 0x238418682c3002e 0xc41338ac1064e 0x1a2437786df1a36 0x704453809f0422) (w 0x1afc39182ae8063 0x2b04131403f8d12 0xc3468d8323137e 0x11c12f89f6808f)))) (q (q (q (w 0x1bbc36f807318b2 0x11e0ba800d0d12 0x5d402380c9024d 0x97c1864047807e) (w 0x11c0ba877b064e 0x1a2438086ef007e 0xfe008800d1816 0xfc44c80fd055d)) (q (w 0xfe40487f30022 0xfc1ef82930019 0x26fc134403f9012 0x1c41618154808f) (w 0x226403986890dde 0x34328883101fa 0x1fcc008803f10a2 0x156329803f9012))) (q (q (w 0xfa02ec141104d 0xdc41cc40618caa 0xe1c02e4067865e 0x302c3b98dad1916) (w 0x1a7c07a820a80bb 0x215444c817b0536 0x174641882b106e 0x19a444986a30e52)) (q (w 0x15403085ad001a 0xa6c34f820a80bb 0x30c1c3883710aa 0x1ca403c855f0b32) (w 0x1d2c0d640699126 0x22442eb85d90662 0x50c5bb8ab91892 0x20b46cd882b1042))))) (q (q (q (q (w 0x1dcc3c48069104e 0x1743448c0b0e12 0x1542d6800d00c2 0xf24006405d8fe6) (w 0x10c52e4069909a 0x12d468c837c8087 0x1543fa85630f42 0xfc02e80690fee)) (q (w 0x1b340e5804680bb 0xcaa023c285157a 0x2b0455e86970d9a 0x16cc30e4069850a) (w 0x5410780b104d2 0x2af402386e3002e 0x1b61038268808f 0x1a43678001002a))) (q (q (w 0x614080c3157a 0x221c4498729008d 0x1e434486df0f42 0x32c06489d6802b) (w 0x235444c807302aa 0x2c4a023c7a1110e 0x552034c0c5018e 0xa440f9407380e6)) (q (w 0x22b423983610dd2 0xff4102827f0dba 0x34479899b05d6 0xaa03bc45d06a6) (w 0x224c14d80fb01ea 0x20ec1db855f0b32 0x1e403b88590caa 0xae2d6800d0ada)))) (q (q (q (w 0x1de0da8291053d 0xaa443087ad00d5 0x81413f80770362 0x266c2f0845d05d6) (w 0xfc1a9802b105a 0x3402a856d00ba 0x1de002808c8057 0x2c2c4df83bb114d)) (q (w 0x19c14082850112 0x234c3ef8afd0166 0x1c2400c884b1092 0x1664061868900f2) (w 0x1d468440678abe 0x21244b3883d03f2 0x311c28080671096 0x19e00685f70b32))) (q (q (w 0x229c00783bb0005 0xa14059808904b6 0x217c57e85630502 0x1664061806710b2) (w 0x17dc17f80790abe 0x1e8444386890e12 0x18dc4df4003801a 0x229c15a80170c3a)) (q (w 0x224102825b03f6 0x30c0598281050a 0x1a2444c817b15fa 0x1e8444388930d46) (w 0x97c04f400f8ac6 0x2bc355401784ba 0x66430e805f0cb6 0x31241b081f3056a))))))) (q (q (q (q (q (q (w 0x158c00780170f36 0xc413882d1052 0x1a243d084b5110e 0x1742fb803f0056) (w 0x2001c055001a 0x1b7c3848afd1572 0x30c1db820a8003 0x13242ed8de48057)) (q (w 0x83c4eb84a70746 0x2b0455e87190dc6 0x2ae457e8281050a 0xbfc015805f8e12) (w 0x1e8444388930e52 0x1664061868900f2 0x1b3c036402b8abe 0x2bf41408abd1616))) (q (q (w 0xac17e80678dbe 0x166406180011572 0x17dc17f80790abe 0x1a2438488930d46) (w 0x1982000c5ad001a 0x275c30e84ed0ae6 0x1b8c02f8269041e 0x19c55e814d008a)) (q (w 0x224c351817b15fa 0x221c60587890dbe 0x1a243848ab90f42 0x1cc015c04700d2) (w 0x209c0a1804700d2 0x17dc17f85ad0002 0x2bf2000c669001a 0x1a2403c8853002a)))) (q (q (q (w 0x562af85990186 0x18cc01585630085 0x18cc55c80150057 0x56344870900f2) (w 0xac023806900e5 0x400a88270286 0x3402a80030cd2 0x1742fb803f05fe)) (q (w 0xdb415d40018fe6 0x5600680570007 0x3c2021c4210595 0x79c102800b062e) (w 0xdb40068c8b06c2 0x10c34486df109a 0x142022c0ff0ada 0x212c469804d051a))) (q (q (w 0x1140068849109a 0x11601f800100aa 0xa9c4a08caf0369 0x2c04e8297090e) (w 0x3420e818f0d1a 0x136021802306a6 0x20f441889671af9 0x23cc1fe800b06ea)) (q (w 0x15b432a80230086 0x3ec0aa802a80a3 0x2fc02388491062 0x14417f800b10a2) (w 0x10c32a8023009a 0x15b402285f7001a 0x402a88930e86 0xad4042402b807e))))) (q (q (q (q (w 0x3c631830b002e 0x212c41e8831049e 0x221c2fb86691092 0x1f0c418400f8f42) (w 0x3c42888d3107a 0xac0308023002a 0xfc006804500aa 0x21c000c7f30002)) (q (w 0xa340ac8d66801f 0x1bbc404884d0d7a 0x400683fb0d12 0x10411c82b0802f) (w 0x2752011c2b90372 0x143c28881b900ca 0x1af41c8802d17e6 0x6442fb857110a2))) (q (q (w 0x1e243ca83fb1012 0x1a2460587a10dde 0x5c000851d001e 0x10d4291402b801a) (w 0xee44fa8a0d034e 0x5240a6819b0a1e 0x127c54d87290e86 0xac41e88931ac6)) (q (w 0x3f4006882500f2 0x4400083fb1012 0xa6c41e402b8ca6 0xfe1fd8849104a) (w 0xdc051815f0169 0x22545388007052e 0x11cc1fe8531122e 0x2a8c64984ab0b46)))) (q (q (q (w 0xfec1db80390316 0xac424800d00f2 0xfc000882511b2 0x29c2015c0010056) (w 0x9401740378762 0x29441d6852f0966 0x2a8c46c80570316 0x194c05440259926)) (q (w 0x212c426849d06c2 0x23640158037083a 0x4551800f10a2 0x1c740148014805f) (w 0x4017856d0022 0x9e2017c00f0056 0xfe00080390092 0x358c29480630375))) (q (q (w 0x8a021c8930e86 0x1c45f98d2f02e2 0x213414683270086 0x25438486ef075e) (w 0x2a8c0ab80390d12 0x202407e883d093e 0x11ec2cd402387f6 0x275c14687cf0572)) (q (w 0x8c1ed850f0c66 0x202407e80951536 0x127c46c80a508a2 0x221c6058773107a) (w 0xe41fd884d0f42 0xbc000800d0ca6 0x6bc13640238056 0x9c423980590566)))))) (q (q (q (q (q (w 0xa41ba81e10016 0xac0c5800d002e 0x455188d90046 0x18cc12388a8802f) (w 0x164400b8851005a 0x1e243b98849109a 0xfec0118c0b0f2a 0x292401240178002)) (q (w 0x3c01b803f0826 0x5c01588d9090e 0x8aa007c0011546 0x2fcc0a68149037e) (w 0xebc1ed83270086 0x1a2404a8a9b0dde 0x3f424f84510072 0x1852011c3fb1012))) (q (q (w 0x8c006402d8552 0x3c41e802b0ae2 0x44007c6530002 0x41406f86c28023) (w 0x5413c80251166 0x324c24380391392 0x2a8c007801711b2 0x401580110052)) (q (w 0x6d406c8c7c8047 0xdb40ec810501be 0x333412b82c90016 0x234c01a40258ada) (w 0x8c41e80251096 0x4401487a1110e 0x2a8c649800f1092 0x236401583fb0072)))) (q (q (q (w 0x63f98001002e 0x6140c1801f0141 0x68c03e8d1c801f 0x1aa008c6030016) (w 0x5e0fd81f3040a 0x7bc1a782050025 0x62414181848027 0x6cc0b6402380fa)) (q (w 0x9615d806f05b6 0x2a00bc063002d 0x24e462d802319ce 0x61400f803906be) (w 0xa6000818b0306 0xa34020820500dd 0x3421e884c8057 0x339c0508b46805f))) (q (q (w 0x42c46840358012 0xccc02d87cd0f72 0xafc1a188251096 0x1ca436f877306c2) (w 0x1a246058dad1916 0xbc000800d1126 0xa3400b4037909a 0x54426836d15fe)) (q (w 0xafa00ac00d00ae 0x5e0068c8b06c2 0x3ac0858b91177d 0x1ce432a80171232) (w 0xbc01b80151126 0x10200ac84d0002 0x8cc03183b30126 0x5408c81890676))))) (q (q (q (q (w 0x560178001001a 0x4d45c881030055 0xe41fd800d0f42 0x614031818301d6) (w 0x5400088090316 0x27ac0194017909a 0x400b818b1542 0xd040054015802a)) (q (w 0x1ee40258b30802f 0x212c63b82f10062 0x3432888091092 0xae34487090002) (w 0x8ec3dc402f802e 0x2c1028023104a 0x1b7c000800d00de 0x30b2017c02f0d12))) (q (q (w 0x20f2018c8511662 0x3174188884b0706 0x209440488490062 0x12c05680ab0ca2) (w 0x45c57d81890142 0xc601a8c870012 0x20c440481470f99 0x3401780350062)) (q (w 0x34da017c0150002 0xbb40da40318516 0xd42019c2a918d6 0x5bc304848f03aa) (w 0xbac32b8033067e 0x105c0ee8015001a 0x1bc48b85bd0b7e 0xc41344033800e)))) (q (q (q (w 0x62403186510082 0x1bc102811b072e 0xc634486df000e 0xde4188b91014d) (w 0xe5c3dc828b13ed 0xfe0008809001a 0x260c5c88b430f71 0x1af401988510e1a)) (q (w 0x4017800d007e 0x2d0c5c8821e8067 0x1ce436f823b0f72 0xcc01888930d12) (w 0x4006806f040a 0x2024412802f000e 0xbc0028007004a 0x2b4374402f801a))) (q (q (w 0x6240d581b5058a 0xd40fd82a7048a 0xafc550811507d6 0xc6006800b06da) (w 0x48c0c98b2b01d1 0xcfc0d589ef0b86 0x17844ab827b05d6 0x60c00a800d0032)) (q (w 0x27bc22e40198002 0xc432a81328067 0x1f32018c0150002 0x260c3ef833319f2) (w 0xa2c00c885112b2 0x6243dc801b0042 0xc400381190676 0x660178001001a)))))))) (q (q (q (q (q (w 0x1ee45c883970591 0x30b44c1870d06c2 0x25c67c87cd0666 0x3400c803310a2) (w 0x6601780150002 0x42c3e683331859 0xd8432a85570312 0x34188800b06c6)) (q (w 0xc4401780770002 0x209200dc00d0032 0x6c3298655007a 0xc5a00cc02f0032) (w 0x4a00dc10304aa 0x22c5d180139b9e 0x3400b801b0312 0x1f3200dc0190002))) (q (q (w 0x1c243dc8809033a 0x42401382510d12 0x4006801b1a4e 0xac00dc0150032) (w 0x9e57b81de8043 0x3404580230312 0x9e013800c8057 0x29cc4048b0513ed)) (q (w 0x34013800900de 0x7ba004c01b0032 0x32441b0885d02da 0x3401580091232) (w 0x1c2400a80190002 0x2600d80210d12 0x340118af70575 0x271c49b40238002)))) (q (q (q (w 0x3464883790016 0x214401186890e12 0x2400080190036 0x1c32011c0210242) (w 0x8c0818b91190e 0x24010800110a2 0x294419c8b008047 0x29242d0803b09d2)) (q (w 0x14bc231865713d2 0x7140cf80cf0a66 0x5400680250576 0x246400480210036) (w 0x8c0c4808b0306 0x1202013c0010032 0xaec00982b50516 0x22c48c87a1110e))) (q (q (w 0x2464013800b0312 0x8441880090046 0x6c00c8001001a 0x1400380248013) (w 0x16006801b0012 0x45400586530175 0x102003c001023a 0x22c0fd82051746)) (q (w 0x24640c4836d00c6 0x1e000800d000e 0xb4a004c9d30001 0x244329868d00a6) (w 0x64000811d0012 0x24640014009800a 0x400680070012 0x146d18019000a))))) (q (q (q (q (w 0x6d2001c0010032 0xc14245859f005a 0x14cc0ee85bd01b6 0xd406a81fb18b6) (w 0x4cc00b800f15ee 0xe400a800d0062 0x62c0c18185003e 0xda002c0010006)) (q (w 0x340148017006a 0x60c0c2801f0072 0x1400080030316 0x1e03e8872800b) (w 0x2122002c6530009 0x8144e988090db6 0x15b46928af703f6 0x7c031800d000a))) (q (q (w 0xc0c58183030a 0xc4430b40058002 0x2c027806e8013 0x7c01480370206) (w 0x61400280090306 0x400180390316 0x1c0054005801a 0x7c0028aa113d6)) (q (w 0xc0c58183030a 0x4dc43940058002 0x61400f808b1272 0x1e0c589370306) (w 0x60008003000a 0x42fa40038c9e 0x26000864a800b 0x1812005c01d0d11)))) (q (q (q (w 0x1bbc4188c870b56 0x3400280090d12 0x2fca009c0031012 0x2c00640158ed6) (w 0x202407e88490002 0x2e00480051062 0x2459686bd0029 0x561fd8809001a)) (q (w 0x54001800b0fe5 0xe000864f0fe6 0x339c5a180050021 0x304002c0030026) (w 0x1df40fd400b801a 0x3c0c280eb009e 0x202400381c10306 0x1400588490316))) (w 0x193c001800d0012 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h77 h95 h96 h97 h112 h123 h124
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4030,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1012 82),Z1855,(R (R Z2884 u55 55) u64 64)⟩,⟨Z330,(R u32 Z1184 32),Z2041,(R (R Z3226 u125 125) u128 128)⟩,⟨Z536,Z1343,(R u123 Z2199 123),Z3614⟩,⟨(R (R Z772 u77 77) u111 111),Z1534,(R u123 Z2628 123),Z3845⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,Z1894,(R (R Z2938 u59 59) u61 61)⟩,⟨Z349,Z1214,Z2077,Z3335⟩,⟨Z562,(R u60 Z1398 60),Z2281,Z3670⟩,⟨Z805,(R u34 Z1719 34),Z2680,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R u98 Z1937 98),Z2998⟩,⟨(R u1 Z414 1),Z1248,(R Z2115 u97 97),Z3488⟩,⟨Z622,(R (R Z1446 u96 96) u124 124),(R Z2355 u48 48),Z3735⟩,⟨Z935,(R Z1769 u33 33),(R (R Z2747 u119 119) u125 125),Z3915⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4162,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1141,Z1985,(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨Z488,(R u18 Z1293 18),(R u98 Z2158 98),Z3546⟩,⟨(R Z718 u77 77),Z1500,Z2488,Z3801⟩,⟨(R Z966 u81 81),(R u34 Z1811 34),Z2781,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4041 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1027,Z1868,Z2904⟩,⟨Z334,Z1189,Z2053,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z543,(R (R Z1363 u31 31) u59 59),(R u123 Z2216 123),Z3619⟩,⟨(R (R (R Z776 u77 77) u95 95) u111 111),Z1546,(R u123 Z2635 123),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,(R Z1903 u97 97),(R u123 Z2952 123)⟩,⟨Z382,Z1227,(R Z2088 u33 33),Z3352⟩,⟨Z588,(R u60 Z1403 60),(R Z2302 u61 61),Z3686⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1736 98),(R (R Z2697 u114 114) u124 124),Z3895⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4135 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u98 Z1944 98),(R (R Z3017 u114 114) u124 124)⟩,⟨(R u1 Z423 1),(R Z1260 u17 17),(R u34 Z2122 34),Z3495⟩,⟨Z631,Z1455,Z2364,Z3745⟩,⟨(R Z940 u17 17),Z1780,(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨Z309,(R (R Z1155 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z3177⟩,⟨(R Z510 u66 66),(R u18 Z1306 18),Z2171,Z3572⟩,⟨(R Z722 u77 77),(R u32 Z1504 32),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3810⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2788,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,(R Z1877 u33 33),(R (R Z2909 u119 119) u128 128)⟩,⟨Z341,(R u32 Z1196 32),(R Z2061 u112 112),Z3321⟩,⟨Z547,(R u123 Z1376 123),(R u60 Z2231 60),Z3635⟩,⟨(R u32 Z780 32),(R u32 Z1618 32),(R u60 Z2652 60),Z3866⟩⟩,⟨⟨⟨Z175,(R (R Z4115 u48 48) u112 112),Z175,Z175⟩,(R Z1074 u81 81),(R u34 Z1910 34),Z2965⟩,⟨Z399,(R Z1233 u96 96),Z2096,Z3439⟩,⟨Z612,(R u60 (R u32 Z1412 32) 60),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3704⟩,⟨(R u82 Z907 82),Z1751,Z2710,Z3902⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4140 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),Z1958,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u65 Z441 65),Z1271,(R u34 Z2134 34),Z3521⟩,⟨Z637,(R (R Z1471 u31 31) u61 61),(R Z2377 u112 112),Z3771⟩,⟨Z950,Z1791,Z2757,Z3936⟩⟩,⟨⟨Z316,Z1167,(R (R Z2010 u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨Z522,(R u82 Z1323 82),Z2179,Z3589⟩,⟨Z726,(R u32 Z1512 32),Z2594,Z3823⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),(R Z2802 u114 114),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1048 u17 17),Z1887,Z2922⟩,⟨Z345,(R u32 Z1202 32),Z2067,Z3327⟩,⟨Z555,(R u123 Z1387 123),Z2258,Z3642⟩,⟨(R u32 Z789 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u60 Z2664 60),Z3875⟩⟩,⟨⟨⟨Z186,Z4121,Z186,Z186⟩,(R u18 Z1081 18),(R u34 Z1922 34),(R u60 Z2977 60)⟩,⟨Z403,Z1239,Z2109,Z3463⟩,⟨Z616,(R (R Z1442 u96 96) u124 124),Z2337,Z3722⟩,⟨Z922,Z1764,(R (R Z2724 u55 55) u61 61),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨⟨Z275,Z4157,Z275,Z275⟩,Z1129,(R Z1981 u55 55),(R u60 Z3085 60)⟩,⟨(R Z455 u77 77),(R Z1282 u81 81),(R u98 Z2151 98),Z3539⟩,⟨Z690,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3786⟩,⟨Z961,Z1799,Z2768,Z3945⟩⟩,⟨⟨Z320,(R (R Z1179 u95 95) u119 119),Z2021,Z3222⟩,⟨Z529,(R u82 Z1331 82),(R Z2191 u59 59),Z3595⟩,⟨(R Z747 u31 31),(R u32 Z1516 32),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1007 82),(R u98 Z1841 98),Z2872,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1021,Z1860,Z2897⟩,⟨Z331,Z1186,Z2043,(R (R Z3227 u125 125) u128 128)⟩,⟨Z539,Z1344,(R u123 Z2210 123),Z3615⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1535,(R u123 Z2629 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,Z1898,(R u123 Z2941 123)⟩,⟨Z352,Z1215,Z2080,Z3337⟩,⟨Z563,(R u32 Z1399 32),(R Z2297 u61 61),Z3671⟩,⟨Z808,(R u34 Z1723 34),Z2692,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z3010⟩,⟨(R u1 Z417 1),Z1251,(R Z2116 u97 97),Z3489⟩,⟨Z626,Z1447,Z2361,Z3739⟩,⟨Z936,Z1777,(R (R Z2748 u119 119) u125 125),Z3917⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,(R (R Z1151 u31 31) u55 55),Z1988,(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨Z489,(R u18 Z1297 18),(R u98 Z2160 98),Z3553⟩,⟨(R Z719 u77 77),(R u32 Z1501 32),Z2499,Z3803⟩,⟨(R Z967 u81 81),(R u34 Z1813 34),Z2782,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1032,Z1872,(R (R Z2906 u119 119) u128 128)⟩,⟨Z335,(R u32 Z1190 32),Z2056,Z3317⟩,⟨Z544,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3620⟩,⟨Z777,(R Z1548 u96 96),(R u123 Z2640 123),Z3859⟩⟩,⟨⟨⟨Z139,Z4110,Z139,Z139⟩,Z1069,(R Z1904 u97 97),(R u123 Z2953 123)⟩,⟨Z387,(R Z1229 u96 96),(R Z2089 u33 33),Z3385⟩,⟨Z590,(R u60 Z1404 60),Z2307,Z3690⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1739 98),(R (R Z2699 u114 114) u124 124),Z3896⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4136 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),(R u98 Z1948 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u1 Z424 1),Z1262,(R u34 Z2125 34),Z3496⟩,⟨Z632,Z1464,Z2365,Z3756⟩,⟨(R Z941 u17 17),Z1781,Z2753,Z3930⟩⟩,⟨⟨Z310,Z1156,(R Z2006 u111 111),Z3194⟩,⟨Z512,(R u82 Z1316 82),Z2172,Z3574⟩,⟨Z723,Z1507,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3813⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z2793,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,Z1880,(R (R Z2910 u119 119) u128 128)⟩,⟨Z342,(R u32 Z1197 32),(R Z2063 u112 112),Z3323⟩,⟨Z548,(R u123 Z1377 123),(R u60 Z2233 60),Z3637⟩,⟨Z782,(R u32 Z1620 32),Z2654,Z3868⟩⟩,⟨⟨⟨Z176,Z4118,Z176,Z176⟩,(R Z1075 u81 81),(R u34 Z1911 34),(R u60 Z2966 60)⟩,⟨Z400,(R Z1234 u96 96),Z2097,Z3445⟩,⟨Z613,(R u60 (R u32 Z1413 32) 60),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3706⟩,⟨(R u82 Z910 82),Z1752,Z2719,Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z1965,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z446 65),Z1273,(R u34 Z2137 34),Z3524⟩,⟨Z638,(R (R Z1473 u31 31) u61 61),(R Z2381 u112 112),Z3773⟩,⟨Z951,(R Z1794 u97 97),Z2761,Z3939⟩⟩,⟨⟨Z317,(R Z1176 u95 95),Z2011,(R (R Z3200 u61 61) u64 64)⟩,⟨Z524,(R u82 Z1325 82),Z2181,Z3591⟩,⟨Z729,(R u32 Z1513 32),Z2598,Z3826⟩,⟨(R u82 Z998 82),(R u98 Z1838 98),(R Z2804 u114 114),(R (R Z3972 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1051,Z1888,(R (R Z2933 u59 59) u61 61)⟩,⟨Z346,Z1205,Z2070,Z3328⟩,⟨Z556,(R Z1388 u95 95),(R (R Z2270 u112 112) u124 124),Z3644⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u60 Z2665 60),Z3880⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4123,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1083 18),Z1929,(R u60 Z2978 60)⟩,⟨Z404,Z1242,(R Z2111 u97 97),Z3464⟩,⟨Z617,(R (R Z1443 u96 96) u124 124),Z2339,Z3724⟩,⟨Z924,Z1765,(R (R Z2726 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,Z1130,(R Z1982 u55 55),(R u60 Z3086 60)⟩,⟨Z459,(R Z1285 u81 81),(R u98 Z2152 98),Z3540⟩,⟨Z713,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u63 Z2399 63),Z3787⟩,⟨Z962,(R u34 Z1801 34),(R Z2776 u50 50),Z3949⟩⟩,⟨⟨Z323,(R (R Z1180 u95 95) u119 119),(R Z2033 u48 48),Z3223⟩,⟨Z530,(R u82 Z1332 82),(R Z2193 u59 59),Z3596⟩,⟨(R Z748 u31 31),Z1525,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u82 Z1008 82),Z1850,(R (R Z2880 u55 55) u64 64),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4038,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,Z1866,Z2898⟩,⟨Z332,(R u32 Z1187 32),Z2044,(R Z3228 u125 125)⟩,⟨Z541,Z1349,Z2211,Z3616⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1536,Z2630,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4105 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,(R Z1900 u97 97),(R u123 Z2942 123)⟩,⟨Z353,Z1218,Z2083,Z3339⟩,⟨Z564,(R u32 Z1400 32),(R Z2299 u61 61),Z3680⟩,⟨Z814,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2694 u114 114) u124 124),Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1107 82),(R u98 Z1942 98),(R (R Z3013 u114 114) u124 124)⟩,⟨(R u1 Z420 1),Z1254,Z2117,Z3491⟩,⟨Z628,Z1452,Z2362,Z3741⟩,⟨Z937,Z1778,(R Z2749 u119 119),Z3918⟩⟩,⟨⟨⟨Z302,Z4166,Z302,Z302⟩,(R (R Z1153 u31 31) u55 55),Z1991,(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨Z497,(R u18 Z1299 18),Z2166,Z3559⟩,⟨(R Z720 u77 77),(R u32 Z1502 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3805⟩,⟨Z970,(R u34 Z1815 34),Z2783,Z3957⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1037,(R Z1874 u33 33),(R (R Z2907 u119 119) u128 128)⟩,⟨Z336,(R u32 Z1191 32),(R Z2058 u112 112),Z3318⟩,⟨Z545,(R (R Z1366 u31 31) u59 59),Z2223,Z3632⟩,⟨Z778,(R Z1552 u96 96),(R Z2643 u119 119),Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4113,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1070 u81 81),Z1905,(R u123 Z2954 123)⟩,⟨Z388,(R Z1230 u96 96),Z2091,Z3417⟩,⟨Z593,(R u32 Z1406 32),(R (R Z2323 u111 111) u125 125),Z3691⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3897⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4137 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),(R u98 Z1950 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u1 Z426 1),Z1267,(R u34 Z2128 34),Z3498⟩,⟨Z633,(R (R Z1469 u31 31) u61 61),Z2374,Z3763⟩,⟨Z948,Z1782,Z2755,(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨Z314,Z1158,(R (R Z2008 u111 111) u119 119),Z3195⟩,⟨Z518,(R u82 Z1319 82),Z2174,Z3575⟩,⟨Z724,Z1509,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3816⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),Z2794,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1044 u17 17),Z1881,(R Z2911 u128 128)⟩,⟨Z343,(R u32 Z1199 32),Z2064,Z3324⟩,⟨Z550,(R u123 Z1382 123),(R Z2245 u48 48),Z3639⟩,⟨(R u32 Z783 32),(R u32 Z1623 32),(R u60 Z2655 60),Z3873⟩⟩,⟨⟨⟨Z184,Z4119,Z184,Z184⟩,Z1076,(R u34 Z1916 34),(R u60 Z2968 60)⟩,⟨Z401,Z1235,Z2102,Z3460⟩,⟨Z614,Z1423,Z2329,Z3716⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1754,(R (R Z2721 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4154,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u82 Z1121 82),Z1971,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u65 Z447 65),Z1274,(R u98 Z2145 98),Z3536⟩,⟨Z643,Z1478,(R u63 Z2394 63),Z3774⟩,⟨Z953,(R Z1795 u97 97),Z2762,Z3940⟩⟩,⟨⟨Z318,(R (R Z1177 u95 95) u119 119),Z2014,(R (R Z3201 u61 61) u64 64)⟩,⟨Z525,(R u82 Z1328 82),Z2183,Z3593⟩,⟨Z735,(R u32 Z1514 32),Z2610,Z3828⟩,⟨(R u82 Z999 82),(R u98 Z1839 98),(R Z2805 u114 114),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1052,Z1892,(R (R Z2934 u59 59) u61 61)⟩,⟨Z347,Z1211,Z2074,Z3331⟩,⟨Z557,Z1394,Z2276,Z3661⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2670 u50 50),Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u48 48) u112 112),Z194,Z194⟩,(R u18 Z1087 18),(R u98 Z1932 98),(R Z2990 u50 50)⟩,⟨Z405,Z1245,(R Z2112 u97 97),Z3465⟩,⟨Z620,(R Z1444 u124 124),Z2349,Z3726⟩,⟨Z926,Z1766,Z2736,Z3913⟩⟩,⟨⟨⟨Z288,Z4159,Z288,Z288⟩,Z1132,(R Z1983 u55 55),(R u60 Z3087 60)⟩,⟨(R Z484 u2 2),Z1288,(R u98 Z2154 98),Z3542⟩,⟨Z715,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u63 Z2401 63),Z3789⟩,⟨(R Z964 u81 81),(R u34 Z1802 34),(R Z2778 u50 50),Z3951⟩⟩,⟨⟨Z328,(R (R Z1181 u95 95) u119 119),(R Z2037 u48 48),(R (R Z3224 u125 125) u128 128)⟩,⟨Z531,Z1337,(R Z2195 u59 59),Z3602⟩,⟨(R Z749 u31 31),Z1532,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u82 Z1009 82),Z1852,(R (R Z2881 u55 55) u64 64),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1867,Z2901⟩,⟨Z333,Z1188,Z2047,(R Z3229 u128 128)⟩,⟨Z542,Z1355,(R u123 Z2212 123),Z3617⟩,⟨(R (R Z775 u95 95) u111 111),Z1545,(R u123 Z2634 123),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R Z1901 u97 97),Z2948⟩,⟨Z372,Z1224,(R Z2086 u33 33),Z3341⟩,⟨Z565,(R u60 (R u32 Z1401 32) 60),(R Z2300 u61 61),Z3684⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1735 98),(R (R Z2695 u114 114) u124 124),Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1108 82),(R u98 Z1943 98),(R (R Z3015 u114 114) u124 124)⟩,⟨(R u1 Z421 1),(R Z1256 u17 17),(R u34 Z2119 34),Z3493⟩,⟨Z630,Z1453,Z2363,Z3742⟩,⟨(R Z938 u17 17),Z1779,(R (R Z2750 u119 119) u125 125),Z3923⟩⟩,⟨⟨Z308,(R (R Z1154 u31 31) u55 55),Z1997,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨Z498,(R u18 Z1303 18),Z2170,Z3560⟩,⟨(R Z721 u77 77),(R u32 Z1503 32),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),Z2787,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4046,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R Z1875 u33 33),(R Z2908 u119 119)⟩,⟨Z340,Z1192,(R Z2059 u112 112),Z3319⟩,⟨Z546,(R (R Z1367 u31 31) u59 59),(R u60 Z2226 60),Z3633⟩,⟨Z779,(R u32 Z1617 32),Z2647,Z3861⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R Z1072 u81 81),(R u34 Z1906 34),(R Z2963 u125 125)⟩,⟨Z395,(R Z1232 u96 96),Z2094,Z3424⟩,⟨Z597,(R u60 (R u32 Z1407 32) 60),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3696⟩,⟨(R u82 Z906 82),Z1746,Z2707,Z3901⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4138 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z1955,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u65 Z440 65),Z1268,(R u34 Z2131 34),Z3517⟩,⟨Z634,(R (R Z1470 u31 31) u61 61),Z2375,Z3765⟩,⟨Z949,Z1790,Z2756,Z3934⟩⟩,⟨⟨Z315,Z1161,(R (R Z2009 u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨Z519,(R u82 Z1322 82),Z2177,Z3579⟩,⟨Z725,Z1510,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u18 Z985 18),(R u98 Z1836 98),(R Z2800 u114 114),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4056 u48 48) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1046 u17 17),Z1886,Z2912⟩,⟨Z344,(R u32 Z1200 32),Z2065,Z3325⟩,⟨Z551,(R u123 Z1383 123),Z2253,Z3641⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u60 Z2656 60),Z3874⟩⟩,⟨⟨⟨Z185,Z4120,Z185,Z185⟩,(R u18 Z1077 18),(R u34 Z1917 34),(R u60 Z2969 60)⟩,⟨Z402,Z1236,Z2103,Z3462⟩,⟨Z615,Z1428,Z2335,Z3719⟩,⟨Z917,Z1763,(R (R Z2722 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨Z262,Z4155,Z262,Z262⟩,Z1126,(R Z1979 u55 55),(R (R u123 Z3068 123) u124 124)⟩,⟨(R u65 Z452 65),Z1280,(R u98 Z2148 98),Z3538⟩,⟨Z671,(R (R Z1494 u77 77) u95 95),(R u63 Z2396 63),Z3784⟩,⟨Z960,(R Z1796 u97 97),Z2767,Z3944⟩⟩,⟨⟨Z319,(R Z1178 u119 119),Z2017,Z3220⟩,⟨Z528,(R u82 Z1329 82),Z2185,Z3594⟩,⟨(R Z745 u31 31),(R u32 Z1515 32),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1000 82),(R u98 Z1840 98),Z2859,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1053,Z1893,(R (R Z2935 u59 59) u61 61)⟩,⟨Z348,Z1212,Z2076,Z3333⟩,⟨Z561,(R u32 Z1395 32),Z2280,Z3665⟩,⟨Z804,(R (R u32 Z1632 32) u64 64),Z2679,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),(R u98 Z1936 98),Z2997⟩,⟨Z406,Z1247,(R Z2114 u97 97),Z3467⟩,⟨Z621,(R (R Z1445 u96 96) u124 124),(R Z2351 u48 48),Z3732⟩,⟨Z934,(R Z1768 u33 33),Z2745,Z3914⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4161,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,(R Z1984 u55 55),(R u60 Z3091 60)⟩,⟨Z486,(R u18 Z1290 18),(R u98 Z2157 98),Z3543⟩,⟨Z717,(R (R (R Z1499 u77 77) u95 95) u125 125),(R u63 Z2402 63),Z3800⟩,⟨(R Z965 u81 81),(R u34 Z1810 34),(R Z2779 u50 50),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z329,Z1182,Z2040,(R (R Z3225 u125 125) u128 128)⟩,⟨Z532,Z1341,(R Z2196 u59 59),Z3613⟩,⟨(R Z750 u31 31),Z1533,(R u123 Z2622 123),Z3837⟩,⟨(R u82 Z1011 82),Z1854,(R (R Z2883 u55 55) u64 64),(R (R Z4025 u48 48) u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
