import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2518804 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 126458870415456) (lf 548875) (lf 548875)) (lf 132503030849705) (lf 12617996333166656897094) (lf 3162407)) (node (lf 12147990677) (lf 1116994424628740248) (lf 139103053766813) (lf 3318163)) (node (lf 2214830105) (lf 47834057990151) (lf 66528037642313) (lf 126453501706256)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 66528305913909) (lf 12214362166))) (node (node (node (lf 5033271307) (lf 131956831289446) (lf 5033271307) (lf 5033271307)) (lf 7852171315) (lf 66526426882121) (lf 3359031)) (node (lf 1761431) (lf 103366643826842) (lf 53332287299617) (lf 3342697)) (node (lf 1008894837687255184) (lf 7047028807) (lf 1630362445917470762) (lf 15369175064)) (node (lf 102266259734699) (lf 62127843434513) (lf 1121530463204868280) (lf 123157785346106))) (node (node (lf 43431850270727) (lf 11437260579666835947558) (lf 119311441666201) (lf 3522881)) (node (lf 50031738707979) (lf 139100906021021) (lf 15436906723) (lf 3424627)) (node (lf 56628003282983) (lf 50033081294923) (lf 13429734148748914294828) (lf 15369207836)) (node (lf 11611234445) (lf 123709085524113) (lf 3187075) (lf 16107044931))) (node (node (lf 7674638247921714299016) (lf 66524279136297) (lf 120410617757850) (lf 3490127)) (node (lf 103914654638229) (lf 614467) (lf 1612345848116068390) (lf 3408255)) (node (lf 126456052433063) (lf 6241755211) (lf 1657386792527724592) (lf 2064419)) (node (lf 96218677297294) (lf 6241853525) (lf 3244303) (lf 15369683030)))) (node (node (node (node (lf 1543626759) (lf 16913268832) (lf 1543626759) (lf 1543626759)) (lf 32439284441139) (lf 119311441649815) (lf 3162411)) (node (lf 1237015) (lf 33539064487979) (lf 8265136760400524181660) (lf 3490145)) (node (lf 6509830173) (lf 98531217785703672605851654) (lf 108807751488355205353373736) (lf 16912613392)) (node (lf 58827831877675) (lf 114912858267791) (lf 2039929) (lf 123157516910646))) (node (node (node (lf 2885902347) (lf 136355146301546) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 66526963769417) (lf 3326265)) (node (lf 48932092846101) (lf 4094124085) (lf 12986944728738332016672) (lf 3178861)) (node (lf 811043) (lf 5973286921) (lf 130307900334251) (lf 136349643374616)) (node (lf 1417261) (lf 53331750363153) (lf 139104127525053) (lf 128655343566906))) (node (node (lf 9961448974183116652550) (lf 101717107957927) (lf 1794139) (lf 3227973)) (node (lf 12550643867) (lf 516151) (lf 860261) (lf 3309941)) (node (lf 56628003266567) (lf 58829979607051) (lf 139104127639725) (lf 136349911810076)) (node (lf 15906349229) (lf 50033618231379) (lf 3293443) (lf 119860592590926))) (node (node (lf 1466517) (lf 3825541145) (lf 53332555816989) (lf 3408215)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 127008828350631) (lf 3539327)) (node (lf 3825606697) (lf 5436448781) (lf 16175145169) (lf 113261375242286)) (node (lf 3288719377) (lf 14564368595) (lf 3162391) (lf 136353804124246)))) (node (node (node (node (lf 4764917767) (lf 15705350250) (lf 4764917767) (lf 4764917767)) (lf 11289668611578937106466) (lf 118761685827734) (lf 3326251)) (node (lf 1252047977019793414) (lf 11584834534455804051498) (lf 6510338127) (lf 3309923)) (node (lf 6509830161) (lf 127008023060679) (lf 136904835915945) (lf 100065759117336)) (node (lf 58827831861259) (lf 114363102478478) (lf 66527500640313) (lf 128655075131446))) (node (node (node (lf 95118293082253) (lf 16913465464) (lf 95118293082253) (lf 95118293082253)) (lf 12416622741) (lf 103972048137830297449857048) (lf 3506491)) (node (lf 119309428007049) (lf 33539064438813) (lf 15101272273) (lf 3375473)) (node (lf 1482921) (lf 15638012103) (lf 129758144512170) (lf 100066027552796)) (node (lf 7315234859) (lf 114912858316945) (lf 2072825) (lf 13825065027))) (node (node (lf 113811198713999) (lf 101167352135830) (lf 12765570287955624935450) (lf 3211591)) (node (lf 120409073885339) (lf 4094107681) (lf 1908965) (lf 3424633)) (node (lf 88859811120682653817520134) (lf 129206509478091) (lf 9298240007367613317292) (lf 12482723875)) (node (lf 11142112670088899674126) (lf 12470404365078758056002) (lf 3449251) (lf 126457662455886))) (node (node (lf 1728663) (lf 101717107974297) (lf 123709890978005) (lf 3539287)) (node (lf 10805764239) (lf 1745101) (lf 127558852591782) (lf 100065222246416)) (node (lf 11879653543) (lf 14832738507) (lf 7852417075) (lf 11677769774)) (node (lf 7583703085) (lf 16443449557) (lf 3490077) (lf 15369715802)))) (node (node (node (node (lf 92919001391241) (lf 16644874360) (lf 92919001391241) (lf 92919001391241)) (lf 12550856883) (lf 66526426882133) (lf 3506479)) (node (lf 12282175639) (lf 103916399648939) (lf 1843297) (lf 3457383)) (node (lf 10805780625) (lf 126458200129735) (lf 1925227) (lf 117657945423896)) (node (lf 102816082665643) (lf 53331750412365) (lf 1693419987324829752) (lf 12482797626))) (node (node (lf 1171471) (lf 1499191) (lf 123709622509769) (lf 3375425)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 1013430876934635680) (lf 3506545)) (node (lf 1876149) (lf 15638143177) (lf 1941613) (lf 117658213859356)) (node (lf 7315365933) (lf 132506252353743) (lf 2040033) (lf 827459))) (node (node (lf 82209907429036952849072140) (lf 3825655861) (lf 120960977617098) (lf 3342667)) (node (lf 14698373275) (lf 1441185969646010400) (lf 57731273482279) (lf 3219847)) (node (lf 127005875364007) (lf 128656686547147) (lf 62129722499121) (lf 1876003)) (node (lf 96218744414351) (lf 14698602707) (lf 3383707) (lf 16913121358))) (node (node (lf 945853788618670228) (lf 136901614297241) (lf 139103053766869) (lf 3391835)) (node (lf 10738679950) (lf 1630279) (lf 62129454243913) (lf 117657408552976)) (node (lf 12416589993) (lf 15906611405) (lf 203416228479026) (lf 131953073193006)) (node (lf 91882494582086001678942224) (lf 1761367) (lf 3227941) (lf 136354072559706))))) (node (node (node (node (node (lf 1161964990027087878) (lf 128657893703776) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 132503030849681) (lf 12617996333166656897046) (lf 3211559)) (node (lf 14295474325) (lf 1116994424628641944) (lf 123709890928797) (lf 3375457)) (node (lf 53328528777241) (lf 56630151012359) (lf 66528037642281) (lf 128652524994576)) (node (lf 1400875) (lf 12322848423038629232654) (lf 13724918087123332661300) (lf 113261912113206))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 4094107701) (lf 66526426882073) (lf 3424567)) (node (lf 14429905047) (lf 103366643761306) (lf 12986944728738600517712) (lf 3359083)) (node (lf 319523) (lf 5973352521) (lf 1630362445917274154) (lf 126454038577176)) (node (lf 128654538801323) (lf 62128917192781) (lf 16980484317) (lf 12483076154))) (node (node (lf 43433863553039) (lf 11437260579666835947542) (lf 136903762043033) (lf 3547567)) (node (lf 1270046982634954762) (lf 139100905971869) (lf 15705342179) (lf 3473779)) (node (lf 56628540153895) (lf 58829979639883) (lf 132507057873101) (lf 126454307012636)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 3195139) (lf 16643981379))) (node (node (lf 7674638256168252850316) (lf 66524279136281) (lf 1810525) (lf 3539279)) (node (lf 121508719763613) (lf 680003) (lf 1612345298024710182) (lf 3441023)) (node (lf 1384489) (lf 7315497035) (lf 1657386792259289136) (lf 100067235512366)) (node (lf 1450033) (lf 7852466261) (lf 3490065) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 3691421747) (lf 118211661586583) (lf 3195179)) (node (lf 47832447000599) (lf 33539064487963) (lf 9298167940976408625308) (lf 3514795)) (node (lf 2214797329) (lf 98531217821732469624815622) (lf 136905372803303) (lf 85772107743256)) (node (lf 32438747488267) (lf 113813078204559) (lf 66528306077785) (lf 12214640694))) (node (node (node (lf 5033385995) (lf 16913350762) (lf 5033385995) (lf 5033385995)) (lf 12685058227) (lf 53332287234073) (lf 3359035)) (node (lf 119307817394327) (lf 4094124077) (lf 12986944727638820388896) (lf 3244397)) (node (lf 368681) (lf 7047028745) (lf 130307900137643) (lf 16912678936)) (node (lf 3288703019) (lf 62128917192721) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 9961593089371192508422) (lf 101717107859607) (lf 51133398278219) (lf 3293509)) (node (lf 14698127515) (lf 516143) (lf 893029) (lf 3342709)) (node (lf 56628540137479) (lf 99740291179273090748661770) (lf 9298240007368016167116) (lf 16912711708)) (node (lf 1433647) (lf 5839167571) (lf 3326211) (lf 123159127523406))) (node (node (lf 1728661) (lf 8120639529) (lf 53332555767837) (lf 3424599)) (node (lf 8117414155484147122316) (lf 1679561) (lf 127558852821190) (lf 83572547584016)) (node (lf 7046832169) (lf 7315628109) (lf 16175145137) (lf 117659421818926)) (node (lf 7583703087) (lf 14832804051) (lf 3277079) (lf 16913186902)))) (node (node (node (node (lf 4765048839) (lf 16107044965) (lf 4765048839) (lf 4765048839)) (lf 102816619602099) (lf 118211594469526) (lf 3359023)) (node (lf 1253527) (lf 11584834534455804051482) (lf 6376087639) (lf 3342691)) (node (lf 10805813401) (lf 127008023109831) (lf 8855486620552901755048) (lf 102264782405656)) (node (lf 90067113590792198824411146) (lf 114363102445710) (lf 1693419988130267224) (lf 131953610063926))) (node (node (lf 112711552868493) (lf 12685058197) (lf 123709622509781) (lf 3522875)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 123709622460577) (lf 3441009)) (node (lf 1876137) (lf 13490512009) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 4094042157) (lf 123709085573321) (lf 2072817) (lf 14362001475))) (node (node (lf 13892968591) (lf 101167352037526) (lf 12765570287405265141786) (lf 3293511)) (node (lf 1532059) (lf 4094042145) (lf 1941733) (lf 3449251)) (node (lf 100617059377319) (lf 129207314784459) (lf 1974385) (lf 13825064995)) (node (lf 11142112670088899641358) (lf 120410953392339) (lf 3482023) (lf 128656685744206))) (node (node (lf 1466523) (lf 136901614297269) (lf 123709890977997) (lf 3178841)) (node (lf 10403111055) (lf 1876173) (lf 127008761233574) (lf 102264245534736)) (node (lf 12416524455) (lf 15906480331) (lf 203417436569682) (lf 15369355310)) (node (lf 3288670225) (lf 14564368533) (lf 3522845) (lf 126458467762266)))) (node (node (node (node (lf 109962438246537) (lf 2064485) (lf 109962438246537) (lf 109962438246537)) (lf 102266796671155) (lf 53332287348809) (lf 3522863)) (node (lf 14429659287) (lf 103916399583387) (lf 53332555800657) (lf 3539303)) (node (lf 15100813465) (lf 1646665) (lf 59930565173323) (lf 119856968712216)) (node (lf 129204361732267) (lf 53331750412361) (lf 16712016089) (lf 113262180548666))) (node (node (lf 25839664226315) (lf 31339772796967) (lf 136904298930391) (lf 3440961)) (node (lf 1269787) (lf 139100906021045) (lf 1859683) (lf 3539313)) (node (lf 125356406571176) (lf 14564270217) (lf 62129722712141) (lf 119857237147676)) (node (lf 7315234829) (lf 123709085573265) (lf 1974497) (lf 1876035))) (node (node (lf 82209907429036952849072136) (lf 3825655849) (lf 990912328639266970) (lf 3359055)) (node (lf 1286173) (lf 1441185969645944864) (lf 56631493189671) (lf 3416479)) (node (lf 100067236446375) (lf 128657491853515) (lf 62129454063665) (lf 15435874339)) (node (lf 96768768688294) (lf 5973385299) (lf 3293449) (lf 119861129461846))) (node (node (lf 1243039680132481045) (lf 136901614280857) (lf 121510733455517) (lf 3490139)) (node (lf 10738647182) (lf 47834058006599) (lf 62129454243881) (lf 119856431841296)) (node (lf 11879653513) (lf 1695823) (lf 2007157) (lf 136351119769646)) (node (lf 97318524526737) (lf 48934106587207) (lf 3260709) (lf 16913219674))))) (node (node (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3309863)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 123709890863261) (lf 3440993)) (node (lf 2214830097) (lf 56630687883271) (lf 108807456308923179341512744) (lf 131951059927056)) (node (lf 32438747504683) (lf 114912858300615) (lf 1117027413064843444) (lf 117659958689846))) (node (node (node (lf 2885804043) (lf 16913317990) (lf 2885804043) (lf 2885804043)) (lf 3825639445) (lf 66526963769429) (lf 3506487)) (node (lf 14429905047) (lf 102816283967642) (lf 12986944728738600517664) (lf 3391851)) (node (lf 352291) (lf 7047094345) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 128655344107691) (lf 53331750395921) (lf 16980484285) (lf 15369453626))) (node (node (lf 43433863536651) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 3178821)) (node (lf 1270064574820999178) (lf 1135011022027194524) (lf 1876069) (lf 3539315)) (node (lf 30239724199943) (lf 50033081278475) (lf 132507057873069) (lf 128653330300956)) (node (lf 12685025453) (lf 8855446076609772716176) (lf 3227907) (lf 2064451))) (node (node (lf 7674638256168252833928) (lf 3825639449) (lf 53332555817045) (lf 3162451)) (node (lf 121508719730837) (lf 811075) (lf 128108608643271) (lf 3473791)) (node (lf 3288670247) (lf 6241787981) (lf 16175177937) (lf 102266258800686)) (node (lf 3288719405) (lf 5973385237) (lf 3522833) (lf 128657222615126)))) (node (node (node (node (lf 4764852231) (lf 15436914790) (lf 4764852231) (lf 4764852231)) (lf 3959857203) (lf 118761685926086) (lf 3244331)) (node (lf 47832446984199) (lf 33539064422427) (lf 6510338139) (lf 3539297)) (node (lf 53328528744465) (lf 118211393167559) (lf 132506789404841) (lf 10200834072)) (node (lf 58827831894059) (lf 114363102478534) (lf 66528306077753) (lf 15369420854))) (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 16443154611) (lf 66526963769369) (lf 3391803)) (node (lf 119307817394325) (lf 4094124061) (lf 15101305041) (lf 3342701)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 129207851638955) (lf 10469269532)) (node (lf 4094009387) (lf 123709085573325) (lf 778303) (lf 136351925076026))) (node (node (lf 11745239183) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3342661)) (node (lf 12550643867) (lf 4228309039) (lf 958565) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 99740291233316286277107722) (lf 8855504637150434525356) (lf 11677319203)) (node (lf 25841409253391) (lf 6107603027) (lf 3350935) (lf 13825253454))) (node (node (lf 1269911) (lf 8120639513) (lf 53332555702301) (lf 3473751)) (node (lf 10805797015) (lf 1745097) (lf 127558852821158) (lf 85771570872336)) (node (lf 7046897705) (lf 7315496973) (lf 1085497268139327664) (lf 119858445107246)) (node (lf 62125695688721) (lf 16443416787) (lf 3277083) (lf 123159932829786)))) (node (node (node (node (lf 1122313) (lf 16108003440) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 1777753) (lf 3408175)) (node (lf 12282175639) (lf 11584834534455803985946) (lf 6376087631) (lf 3359079)) (node (lf 10805813393) (lf 117661570236615) (lf 9150634525732254580904) (lf 10201096216)) (node (lf 90068884478223274941366282) (lf 113813011087502) (lf 1693419988130267192) (lf 136351656640566))) (node (node (lf 112161729937549) (lf 16443220149) (lf 136903762043093) (lf 3277117)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 15101272225) (lf 3457393)) (node (lf 1482925) (lf 14564335817) (lf 129758144315562) (lf 10469531676)) (node (lf 3288702989) (lf 132505178595529) (lf 2072801) (lf 14630469699))) (node (node (lf 113261375783055) (lf 100617260679318) (lf 121510733439179) (lf 3342663)) (node (lf 1794203) (lf 3825606689) (lf 2007269) (lf 3539321)) (node (lf 127005338443943) (lf 129207314800843) (lf 62129722695761) (lf 14362001443)) (node (lf 11142112669538808283150) (lf 14430150867) (lf 3514795) (lf 131955220676686))) (node (node (lf 1728667) (lf 101717107875993) (lf 139103322218715) (lf 3211609)) (node (lf 87971266216078) (lf 1876181) (lf 1908841) (lf 9664225296)) (node (lf 11342766217) (lf 14832771277) (lf 203417436569650) (lf 126455514972206)) (node (lf 7583703081) (lf 14832803989) (lf 3178789) (lf 128657491050586)))) (node (node (node (node (lf 109962438312073) (lf 2064613) (lf 109962438312073) (lf 109962438312073)) (lf 3825639475) (lf 66526963769431) (lf 3211569)) (node (lf 118209782161559) (lf 846779546229620890) (lf 53332555800609) (lf 3211625)) (node (lf 15100813457) (lf 5436416071) (lf 58830516477995) (lf 123155503644696)) (node (lf 129205167038635) (lf 62128917192783) (lf 16712016057) (lf 117660227125306))) (node (node (lf 43431850270731) (lf 31339772796951) (lf 123709622509721) (lf 3473729)) (node (lf 32437539397643) (lf 103916399599773) (lf 7181492323) (lf 3359091)) (node (lf 1368103) (lf 8560262142083443769480) (lf 62129722712109) (lf 123155772080156)) (node (lf 11879686315) (lf 132505178595473) (lf 138555110064352) (lf 15435874371))) (node (node (lf 114910844690577) (lf 3825655833) (lf 120960977617050) (lf 3440975)) (node (lf 85837127663781805736280084) (lf 1441185969377509408) (lf 1612345848116297798) (lf 3359103)) (node (lf 126455515512999) (lf 1679437) (lf 1657386792527921232) (lf 16107044899)) (node (lf 96768768688270) (lf 6241820755) (lf 3162383) (lf 123159664394326))) (node (node (lf 10537345173) (lf 136901614182553) (lf 139103053766861) (lf 3244381)) (node (lf 10335993998) (lf 56630151028807) (lf 66527500755017) (lf 123154966773776)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 8121131093) (lf 16912859182)) (node (lf 132503030849709) (lf 52232775720983) (lf 3309861) (lf 15033213024))))) (node (node (node (node (node (lf 4764803079) (lf 136354475212896) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 12617996332616565440534) (lf 3326247)) (node (lf 954862087519273109) (lf 1531963) (lf 9298167940976811344076) (lf 3473761)) (node (lf 53328528777233) (lf 98530627489893313900199942) (lf 108807751456828358694338600) (lf 136349106503696)) (node (lf 58827026571307) (lf 114912858300559) (lf 1135041811574325428) (lf 119858981978166))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 53332287332377) (lf 3522871)) (node (lf 1253401) (lf 1548349) (lf 12986944728738600452128) (lf 3457387)) (node (lf 417827) (lf 7047159881) (lf 130307900334283) (lf 131951596797976)) (node (lf 128655344124075) (lf 62128917192777) (lf 16980353213) (lf 126456320278586))) (node (node (lf 43433863536647) (lf 11437260579116744491030) (lf 9150593986187708924056) (lf 3195205)) (node (lf 1286299) (lf 516155) (lf 827491) (lf 3277173)) (node (lf 56628540203047) (lf 58829174300683) (lf 139104127639757) (lf 131951865233436)) (node (lf 15906250925) (lf 1728595) (lf 3260675) (lf 117661569302606))) (node (node (lf 1269909) (lf 8120639541) (lf 53332555817037) (lf 3359063)) (node (lf 6936696433977169445004) (lf 630857) (lf 128108608413863) (lf 3506559)) (node (lf 3825541159) (lf 7315529805) (lf 16175177905) (lf 11677491246)) (node (lf 3288719401) (lf 7852499029) (lf 3277077) (lf 131955757547606)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 118761685926038) (lf 3309867)) (node (lf 1252030384833748998) (lf 32439015923739) (lf 6510338135) (lf 3162467)) (node (lf 6509830169) (lf 127007486189767) (lf 136904835915977) (lf 95667712540696)) (node (lf 58827026554891) (lf 936862535504150670) (lf 66528305946681) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 16913399920) (lf 1155085) (lf 1155085)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3473723)) (node (lf 119309428072601) (lf 33539064504349) (lf 15101304993) (lf 3285391)) (node (lf 1417385) (lf 14564270279) (lf 129758144512202) (lf 95667980976156)) (node (lf 3020251149) (lf 132505178595533) (lf 25636356158) (lf 16912957498))) (node (node (lf 13892722831) (lf 101167352135846) (lf 12765570287955625000986) (lf 3162439)) (node (lf 14698127515) (lf 4094107697) (lf 1876195) (lf 3375481)) (node (lf 88859811084653856798556166) (lf 120410416455883) (lf 9298226494919463764140) (lf 12214255651)) (node (lf 11142112670088899674150) (lf 6107619411) (lf 3416479) (lf 15369617486))) (node (node (lf 1466519) (lf 94300641405253634983526424) (lf 12839352759550854397980) (lf 3490135)) (node (lf 10805797007) (lf 1876169) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 7046766601) (lf 14027432139) (lf 7852548147) (lf 123156980039726)) (node (lf 3288702993) (lf 14832836821) (lf 3375389) (lf 14630559834)))) (node (node (node (node (lf 9740205152083657170950) (lf 16643981413) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550840499) (lf 53332287348821) (lf 3457327)) (node (lf 14429659287) (lf 11584834533905444192282) (lf 6376054863) (lf 3424615)) (node (lf 15100813469) (lf 126457663258823) (lf 9150666052578913616040) (lf 113259898847256)) (node (lf 90068884532266470469812234) (lf 1712209) (lf 1693419988130136120) (lf 16912924726))) (node (node (lf 112161730035853) (lf 9002857885867424759956) (lf 119311441764505) (lf 3350935)) (node (lf 7969822186296669536392) (lf 11658617006051033448476) (lf 15101206689) (lf 3482023)) (node (lf 1876141) (lf 15638077641) (lf 129207784521898) (lf 113260167282716)) (node (lf 7315267629) (lf 114912858284177) (lf 2040049) (lf 15033172035))) (node (node (lf 1187857) (lf 1515577) (lf 121510733373595) (lf 3162443)) (node (lf 14698373275) (lf 1441185969646010416) (lf 1892455) (lf 3187075)) (node (lf 127005875314855) (lf 119860593524939) (lf 62129722695729) (lf 15033172003)) (node (lf 97318524510375) (lf 14698586323) (lf 3547567) (lf 136353267253326))) (node (node (lf 1728691) (lf 136901614297257) (lf 123709890977949) (lf 3359067)) (node (lf 10738679958) (lf 125358554317000) (lf 66528037642343) (lf 113259361976336)) (node (lf 15637749927) (lf 15906513101) (lf 203417436438578) (lf 128654538260526)) (node (lf 7583703057) (lf 9003002018649834406036) (lf 3195173) (lf 131956025983066)))) (node (node (node (node (lf 2885787659) (lf 128658296356966) (lf 2885787659) (lf 2885787659)) (lf 4094074931) (lf 53332287348761) (lf 3326259)) (node (lf 1499287) (lf 103366643826858) (lf 53332555735073) (lf 3309929)) (node (lf 88521223381137) (lf 5973286983) (lf 1630362445917470794) (lf 10201374744)) (node (lf 129205167055019) (lf 53331750412305) (lf 16711884985) (lf 119859250413626))) (node (node (lf 25839664226311) (lf 30239992635415) (lf 136903762043081) (lf 3506497)) (node (lf 50031738724379) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 30239724216359) (lf 1663051) (lf 13429720636300764741676) (lf 10469810204)) (node (lf 12684992683) (lf 123709085556881) (lf 3162371) (lf 15704342595))) (node (node (lf 7674566190327676371080) (lf 8120639543) (lf 120960977551514) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 581699) (lf 1612345848116297766) (lf 3383707)) (node (lf 126456052383911) (lf 5436448843) (lf 1657386792527921200) (lf 16643981347)) (node (lf 96768768655502) (lf 7852433491) (lf 3211535) (lf 14362124374))) (node (node (lf 14295441557) (lf 1116994424628740264) (lf 121510733389981) (lf 3342685)) (node (lf 1318945) (lf 56630687948871) (lf 66527500754985) (lf 15369109520)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 8121131061) (lf 102266795671606)) (node (lf 97318524493969) (lf 47834326425623) (lf 3326245) (lf 15369764960))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba419c4cb0a7d 0xdf241ac1f703d6 0x137241bc39d0922 0x137a41cc2df05ca) (w 0xbda41dc1230252 0xcb41c8483d866a 0x1b7c34a483f872a 0x200427b88069083)) (q (w 0x211621687229087 0x1c9a423c6df0c71 0x21264168805085a 0x212e02883b10721) (w 0x2002320c5d70c81 0x1b42422c823108a 0x213e31d884d8da6 0x1ace36886d30d65))) (q (q (w 0xbda428c1f705b9 0x1b7c30948538882 0xb2c164876290ab 0x1b44369868490af) (w 0x164a42cc4a90da3 0x1b742d7485b89ee 0x1b7c367485d8bb2 0x218636f868290bf)) (q (w 0x1a0c431c6df0db9 0x219e25488658b5e 0x18aa434c8410d9d 0xeac380486b8dbe) (w 0x174c34c486d9042 0x1b3a438c4e310df 0x21ce2d7886390c6 0x1882309c8470c25)))) (q (q (q (w 0xd5422c485f90be 0x21de12b825090eb 0x20f243cc1770a2d 0x21ee1c9883d86de) (w 0x1b7443ec6df0d61 0xec41db82f690ff 0x220e36686aa9103 0x1922442c53f0bf2)) (q (w 0x14fe174853f1106 0x7822f1c68b0bc5 0x51c0e74883833e 0x22260f582dc910f) (w 0x222e3fb84690e8d 0x1d1a446c6e70b5d 0x1b407c488f855a 0x14c0ef489181f6))) (q (q (w 0xb1c164877e9127 0x123424787da912b 0x226606a845c912f 0x225c3ee84930fd9) (w 0xb1c0298764912f 0x21ec1ca489b8596 0x22760c681d090f7 0xb2c44fc2c70ec9)) (q (w 0x228e2c885629143 0x1a0c35882dd0952 0xc4c3f948a58c72 0x47407d48a78fb6) (w 0x22ae05280fc9153 0x1452456c25f0481 0x104228ac33109ce 0x1a52457c32d066a))))) (q (q (q (q (w 0xebc17b469590fa 0x18e243ec32d062e 0x185c0e948b190d6 0xfa441e48b38ba6) (w 0x22d60ac84ec907b 0x201445bc5b31011 0x22ee2da872a9173 0x1dac45ec09b01ed)) (q (w 0x230602980f8917f 0x230e3b180530f05 0x1a22462c2c705b5 0x232631f88c78d16) (w 0x198232fc6b70cbd 0x232e30c86618d16 0x19da2e8c5d10c45 0x19de34186238dbe))) (q (q (w 0x18b22eac5d50c61 0x175433d462d8db6 0x1e8416088088bab 0x22f645e8896919b) (w 0x233e3fd84930fd5 0x4b42f386af0bf5 0x1734326407b80f6 0xe322f3c5ff05d2)) (q (w 0x1b8c2d748d18626 0x11f41a7845e8dc7 0x214e21b885291a7 0x23563b680530f91) (w 0x18f246bc5d30c2d 0x125c3ee48b39166 0x14c3b748d98922 0x14c3b548db8f96)))) (q (q (q (w 0x237646d848f0f8e 0x237e3b5848f0edd 0x1fc2470c3ad05ed 0x1fea471c7ff091a) (w 0x1882472c809091a 0x239e31c86218dbe 0x1b4c33548e9848a 0x199e36f86668cd7)) (q (w 0x1aee2b185d70d75 0x185c475c6b70dc9 0x23b60e986178b5e 0x1972477c5d70c35) (w 0x97c3f448f18cd6 0x56412a48f38f0a 0x23de23e82f691eb 0x1e243c2841d0f29))) (q (q (w 0x23ee333868291f3 0x18e42ec862b0525 0x23f612f88068c57 0x16d43cb48ff8f12) (w 0x240e02981dc9203 0xba2482c7e10275 0x207409d49078c8a 0x4b42e685fe9213)) (q (w 0xba4112864d0b9b 0x173c35f85768bff 0xa8c039829e8b9f 0x2436038845c9217) (w 0x3da487c5b51061 0x244e06989118126 0xb6a48ac865094d 0x35c07e49179192)))))) (q (q (q (q (q (w 0x1e84247879c9233 0x24761ec840e9237 0x247e16582c91185 0x1a0c2ec865b0701) (w 0x1e22490c4a70bb3 0x14c07e49238592 0x2216442812c924b 0x3da493c20f0525)) (q (w 0x24ae04f892981aa 0x1a0c32dc6df0cb5 0x19e636d8678925b 0x143427846698cd2) (w 0x564278492f82aa 0x24ce0ac81e09263 0x1d2a49ac3cf0fe5 0x211c36e4937855a))) (q (q (w 0x1d0a423c5af05b6 0x138249cc7a7055a 0x12f4401493b89ee 0x24fe1ea840e927b) (w 0x1a2c3734941886e 0x250e10c82508dcf 0x174c35a4945812a 0x1dac20e877a928f)) (q (w 0x6fc0e485349293 0xbb417883c49297 0x1a8e36f86a2929b 0xa0614181310501) (w 0xb72141c1e905b9 0x22ce2d681e91166 0xcfc4a7c3c708c1 0x1b0636986c092a3)))) (q (q (q (w 0x1af24a9c36f06b5 0x44c07b46bd8dbe 0xd624aac09b0dbf 0x255e22e846106e2) (w 0x864150495980a6 0x51c45986fa92b7 0x12343e488d5009e 0x22ca46ac0390922)) (q (w 0x31c07b495d828e 0x2586367859892bf 0x153a4b1c86b0d9d 0x8bc150454f89a6) (w 0x18ac16c49658452 0x259e152879c8c57 0x25a63e584950fd9 0x17d44b5c6d70b7d))) (q (q (w 0x63c4b6c12d0006 0x1b6c35f4187830e 0x25be0c681d48d7f 0xb6a19dc33b0035) (w 0xa4b8c1d10c26 0xc622dfc5c10b7e 0x83c14845c1865a 0x91442f859892e7)) (q (w 0xe542e0839090bf 0x25d625e85248b83 0x122a4bbc1bd0349 0x83c121497987d6) (w 0x97412f872892f7 0x25fe458829492fb 0x26063d6818d0ef5 0x260e3c484910f05))))) (q (q (q (q (w 0x26163ec84911011 0x1f224c3c0d708b9 0x25a64b4848d0922 0xa5a4c4c3b505ed) (w 0x7524c5c5ad041e 0x175c319498d828e 0x18ce12e87188baf 0x3f24c7c07101ed)) (q (w 0x51c27149918112 0x130626784c09327 0x26563e5848f0f8d 0x265e46c889706aa) (w 0x158a4ccc25f05b9 0x16624cdc3ab03da 0x174c31e499d89ee 0x16b4156862a8ba7))) (q (q (w 0x267e0cf81dc8c57 0x18aa2e9c5d30d69 0x83c2bc462b841e 0x23de23c88f68d6b) (w 0x11824cac8d91329 0x26324d0c0d907b2 0xfc42c2498d8b5a 0xb64473824287e3)) (q (w 0x1a9e35b86a69347 0x7160df81c503b9 0x161235bc17103b9 0x1b6c3524585845a) (w 0x1b6e2eb82908d4b 0x4824d2c8f708bd 0x12343d049a7809e 0x35406989a98f3e)))) (q (q (q (w 0x200424687f29357 0x200c24687f4935b 0x199636b8664935f 0x1fe232bc6d70cad) (w 0xd5423049b181aa 0x21462d688509367 0x26d63bc81e90e09 0x26d24dbc4230b31)) (q (w 0x26d24dcc1cb03d6 0xfcc04349b5906a 0xbda118c0790462 0x104c207830d0866) (w 0x103c19783169377 0xc3420849bd8826 0x1a5a4e0c439137f 0x12d407b46978da6))) (q (q (w 0x5740b982508da7 0x271618983949387 0xbda4e3c47305ed 0x14c1c849c987de) (w 0x27361b8845c9397 0x8124e7c0d501f9 0x20f420849d1826a 0x10cc21c82f6907b)) (q (w 0x2756097828493a7 0x271a4ebc9d30821 0xe2407d49c788e2 0x276610382a48713) (w 0x13824edc4af01f1 0x238234ac5630d2a 0x14c1ca48e18766 0x186e35d861a93bb))))))) (q (q (q (q (q (q (w 0x95235dc17302b9 0x278603989df9386 0x279604f89e381ee 0x279e3e784950fe1) (w 0xba4001896b0c89 0x25ae104896c8c8b 0x26722f3c5e70259 0x125c37b496392c6)) (q (w 0x125c3ea49e98df2 0xcbc18a49eb8fce 0x245e48b84a493db 0x1ae24f7c3ab0951) (w 0x46c48946b98d16 0x27ce1aa838c93e3 0x239e12188e705b9 0x11824fac1bb0bcd))) (q (q (w 0x13a426049cd939a 0x85610a825093ef 0x218e2d788630b2d 0x1b82432c8650949) (w 0x16bc22689f98cf2 0xd041a2864493f7 0xcdc19684f093fb 0x28061ac845893ff)) (q (w 0x15e2501c0d70541 0xfda502c525051e 0x1e12503c40b0812 0x14b41524a09879e) (w 0x72505c0d708c2 0x5fe0bf8a0d8666 0x283e20288fb0951 0x16621e4c3c90c89)))) (q (q (q (w 0x216627b842d10b2 0x2024508c5b1100d 0x285608a88909427 0x104a50bc01d00c9) (w 0x1adc0f04a198626 0x286e2da82c48d6f 0x1292370c6e10b5d 0x196250ec44f0cee)) (q (w 0xc1a585cb0c6e 0x19662a3852e8697 0x46407d4a1f86a2 0x1a22511c04f1443) (w 0x27c07e46898d72 0x289605080fc8d73 0x32407c4a2781aa 0x3e2514c04f022a))) (q (q (w 0x24b41be4a2b8196 0xe742ae4a2d8952 0x55c28684ec945f 0x28ce1cd84a89463) (w 0x1b9e2d786e70cdd 0x1a62326c64d05d1 0x13dc26e85af11d6 0x3fc07b46998ef2)) (q (w 0x1b7443084a291d7 0x19be345866e8dbb 0xa5c430c5d70dd1 0x190c31342978b5e) (w 0x16bc12186e90c4f 0x28de0458263146b 0x91a51cc11b01ed 0x13c3774a3b8c4e))))) (q (q (q (q (w 0x28fe1ce8560947b 0x129a439c87310b5 0x21fc2d74a418cee 0x290e27b84dc90ff) (w 0xba2522c15709d9 0xc5427546498c92 0x13ac43c84f2948f 0x29260bb851290f3)) (q (w 0x1034209809d088d 0x192e32582e89497 0x14fa526c0a7011d 0x44451e4a4f836e) (w 0x294604b870e947b 0x294e20a842d081e 0x1cba36ec6dd0b5d 0x3fc08488bf018e))) (q (q (w 0x17642544a5587f2 0x19ee345867a8bb3 0x1de2430c8610b5d 0x1a643ba4a5790e6) (w 0x295e52b87748d33 0xa4a52cc3570a5d 0x27e4227486190c2 0xbfc1be49f98b5e)) (q (w 0x297617f883694b7 0x12a252fc4f50b25 0xbe41c04a61872e 0x299612e82dc94c7) (w 0x161a00ec1750039 0x134428a417589aa 0x1536269854c8a2b 0x145a289c4d10a25)))) (q (q (q (w 0x134c2a8451789a2 0x152e269854a8aa3 0x16121f8c4d507e1 0x4940ca458589aa) (w 0x14162648504832b 0xd32185c2df0615 0x4940cb434d85c2 0x141e2648506832f)) (q (w 0x160a284c4c90a11 0x49c1084583899a 0x536091814c8423 0xf422a0c4cb0a81) (w 0x4940c943d185c6 0x54609181508327 0xc220a7c123029d 0xb7c183430985be))) (q (q (w 0x12fe09484be860f 0x22b22c3c0971281 0xb841a548ad8592 0x61e09281868697) (w 0x27f24a0c48f141d 0x124451649fd85c2 0xf2617183c8941f 0xa50ec48d1439)) (q (w 0x172c00145c98b92 0x170e2e180028b97 0xa2e2c5c50005 0x17d409640038b8e) (w 0x17d62fb812c8b8f 0x4b22fbc5f90259 0x17f409645f98bf6 0xba632382e8825b)))))) (q (q (q (q (q (w 0x16ba2fdc6e90b5d 0x1a2c2f845af8dca 0x179632185e48be3 0x1a3a2f9c6430be5) (w 0x1b5c32745fd8dae 0x177636b85dc8c87 0x18022f4c6d70bd1 0x1b5c30446018dae)) (q (w 0x182e36c860a8c13 0x17d22e1c6d90b85 0x1b6417445f58db2 0x171636685c485d3) (w 0x19222fbc6cd0bed 0x1abc00146478d9a 0x17e635785f88007 0x194a2edc6810bb5))) (q (q (w 0x1a042e446498d02 0x192e340864a8b93 0x1842303c6370c0d 0x18dc30f46118c6e) (w 0x18a631b86288c3f 0x12fa2e5c6370b95 0x130a25fc4c705ca 0x5dc28a44c3899e)) (q (w 0x18de1f685848a2b 0x296a327c8d911b9 0xab416c46538686 0x13f427f85e68d03) (w 0x1a2e03889de89fb 0xa84347c1bf0345 0x1b3603a86af854a 0xe3236bc85d0c71)))) (q (q (q (w 0x32415046d986b6 0x1ba636b82dc8dcb 0x166246ec5cb0d25 0x13c2427c2dd109e) (w 0x21da516c4f5027a 0xc0c1c04877840e 0xbe41be40418082 0x299e32082d894b7)) (q (w 0x3da534c089080d 0x296c2064a6b813e 0x104252dc3c70896 0x70c2a843898712) (w 0x29be297853714db 0x1412538c08b0805 0x12fa282c5f50d3a 0xf5c22e469d91ba))) (q (q (w 0x29ce036840e91bb 0x21e253ac0a1081d 0xd545374a778986 0xb742e9856294df) (w 0x1a2e03b868a8ba7 0x245a53cc7730275 0xd0c4fd4a7b8212 0xc2e006830a93f7)) (q (w 0x103a53ec39d0db9 0x12ec2bc4a7f8136 0x2a0e2e686ac9503 0xdfc1be86510615) (w 0x2a16214849b05d2 0x1c3a543c10f05b1 0x25242168a8994aa 0xe743bd8a7d094e))))) (q (q (q (q (w 0x100c044895e9517 0x1c3c52a876b079e 0xb6252ac4a9021e 0x15fc1338577043e) (w 0x22940f881f5025a 0x10a424e8a5b0c96 0x1cbc52a84151292 0x2a2c233846508d2)) (q (w 0x19bc330885d073a 0x17ec320888d118e 0x1d343bd86e30d82 0x229252ac7710ece) (w 0x1cbc387811f106a 0x129c2548469085a 0xf1c2064a5b81fe 0x231c52d8a549517))) (q (q (w 0x1dec1ce885d111a 0x296e0b2812c94ab 0x1044546c0710819 0x2a462d9877c951f) (w 0x295652a8a938ef2 0x2a221e6c3cd0899 0x130c2754a89821e 0x2a5e18884ea952b)) (q (w 0xc2e1bf830b06f9 0xdf254cc09d0821 0x172a54dc36506c2 0xe041be80270012) (w 0x2a7e135812c953b 0x191c17d8a9d0809 0x19fe237867d0cfe 0x3fc01c80cb01e9)))) (q (q (q (w 0x263c22e4aa18112 0x1dc4084867e9547 0x117233fc74d0ece 0x2a8420183c7019e) (w 0x11b41b0872f06fe 0x19ac3b6867f08c6 0x231c25486610dc6 0x2a443bc839d111a)) (q (w 0x19fe52a876b1292 0x11be323867d08dd 0x81c11e82510ec5 0x218c12b80890aee) (w 0x19fc1ee83e70806 0x2524371866b0d82 0x15ca11ec77b0ed6 0x214c53943d187a2))) (q (q (w 0x1dcc22c845d06a6 0x150c1a9852e8cfb 0x19fe54484a88a87 0xd32539c3d908b1) (w 0xd361c0837d004e 0x2a443bc839d0cfd 0x19fe44688c7047a 0x1dc4542833f14e5)) (q (w 0x118c21283f90ece 0x19f61ec867c94e7 0x1c3a542c5b30ef1 0x118c3b6842d0cfa) (w 0x22343308a728cfb 0x4b4106819294e7 0x940d585770c16 0x162c28186510c92)))))))) (q (q (q (q (q (q (q (w 0xdfc1858523078e 0xd84500855d0ac2 0x1ddc539835d06d6 0x1dc42d987790cfa) (w 0x10a41fc837b0e9a 0x1a9437186c10936 0x251c44686610dc2 0x1dec33f877d0b5e)) (q (w 0x29543b68463047a 0x158c1b58a4e8617 0x2a141aec4f70aba 0x1dec3b387710a32) (w 0xbe4208460b8efa 0xdac1b0851e8cfb 0x158c29e8a5a9403 0x137c2d987790aba))) (q (q (w 0x19941e8857f0b16 0x12f4500864b120e 0x251c185860b0eee 0x16bc34b86c10d4a) (w 0x1dc43be86e30dc2 0x8f41fc874d0ece 0x126c212842914aa 0x2a4a11ec77b0cfe)) (q (w 0x1a8211ec23d14fa 0x2324252430b8b9a 0xf6452943d185b2 0x8f452a89490eda) (w 0xcc4276423d8ef6 0xafc0d1460b89e6 0x3441504665854a 0x293e1568a7a8cff)))) (q (q (q (w 0x117a529c63905b9 0x1cc1284a5580ea 0x29ce17f840094b7 0x2a3a366c0770d99) (w 0x16d43be4a7b8622 0x8f611e876f150b 0x29a2549c2bf14f1 0x29a622e80f7078e)) (q (w 0x11ee23f847b05ed 0x14bc29b837914d9 0x17dc306819488ff 0x18361ec845c8bef) (w 0xd361a68657120d 0x8f432bc5b10ef9 0x104401c8a62847b 0x10d417b4a6381fa))) (q (q (w 0x143c2754a6d887e 0x143e2878a969543 0x196222cca5508b1 0xdc030465986a6) (w 0x171c3048192952f 0x1b8c36085728327 0x2a9e10c8254954b 0x8d40ba4aa98146)) (q (w 0x129433b84509557 0x29ce1e78a728cef 0x1a2425346e78dce 0x2abe1ba82f6955b) (w 0x3e2549c22f1525 0x1162558c04f022a 0x2ec07b4ab388fe 0x19ec201844f0112))))) (q (q (q (q (w 0x13aa55ac0ff0cde 0x28407d4ab78626 0x434377804f1573 0x13c07c4abb81fe) (w 0x223455a8864957b 0x2afe1a78458956b 0xc2255ac3cf1569 0x172c1a5865505ce)) (q (w 0x113422780110056 0x24fa015c4030802 0x70c0d042e78142 0x172e2c382f68697) (w 0x7e60fc85f50c39 0x15cc2bc82210b05 0x47c01880e68beb 0x39e20f8a708063))) (q (q (w 0x1dac26e82f9151d 0x18761898a8e823f 0x1bba32ac06f0541 0x424088872f142a) (w 0xd54559493f947a 0x28f63448560942b 0x11341e380a10825 0x2aec25286830c46)) (q (w 0xcfc1a888530e1e 0x1da43b9831311a2 0xc22538c415047a 0xc2620184010022) (w 0x2a3a015c3cf0055 0x29c430e4abb861a 0x1b72538c23d0ed2 0x8f43b4861d082a)))) (q (q (q (w 0x1dbc3b68a71072e 0x10b4528841094e3 0x2b0636e8a51882a 0x10b455d85cb0e1d) (w 0x287c54484a5082a 0x8f43b487730efa 0x29c444688c70982 0x172e32b877b0ede)) (q (w 0x195c3bd8ac10edd 0xd5446883970626 0x29c611e87690b96 0x14dc0e189a10341) (w 0x29c426083550a5e 0x172e11e87690b96 0x26861aa8a5510e9 0xc3c4d088f70ef9))) (q (q (w 0x2ad43b68355071a 0x1dac11e87690ee6 0x29541cb86dc94ab 0x168c5488a148dbb) (w 0x1db41aa852f1342 0x252436e84c1156a 0x8f43b485cb0ed6 0x21e22e5c6570ede)) (q (w 0x1dcc30e83391522 0x219236ec313156e 0x295611e8769127e 0x2952368c6d10949) (w 0x8f43b486dd1292 0x172c26186570ede 0x4c32883068dbb 0xe8c2be84df05d2)))))) (q (q (q (q (q (w 0x1a6452b84f7074e 0x8f43b387710ef2 0x295637186970eea 0x14f42af81ab0a41) (w 0x137c3258167025a 0xe8c2be857f0b32 0x1de452b84f7074e 0x12f43a687670ee2)) (q (w 0x1a5c42e86cf0d62 0x1dd437086a50dc6 0x128c5488a548e9b 0x194252ac85d0d06) (w 0x13dc08f465185d2 0x1b8c34b87750ef2 0xfe452a8a91082a 0x128c548874c823f))) (q (q (w 0x2174341811f1292 0x1ddc36e8775097a 0x195c3bd876f0b96 0x7c40fa85cc823f) (w 0x13fc0a184de8b97 0x295617c84dc8dbb 0xe32516ca2d0b31 0xebc4c44a7186a2)) (q (w 0x98c5168244875f 0x286404480a50ec6 0x188c01549898626 0xae25286830cce) (w 0x2ada516c41d0951 0xe2c22d450b8a16 0xc4c528445b8826 0x2a4623189a09513)))) (q (q (q (w 0x2ad611e8769023e 0x142e2858a890ef5 0x2622544c1910a49 0x189c3b9887b07d2) (w 0x1dec342884d0d1a 0xa9c46249898626 0xa942d588350eca 0x149c29685730af6)) (q (w 0xbdc19c8ab70976 0x28641e383e900ee 0xe4c1a8804f0142 0x118c3b988d10c3a) (w 0x1da4189877d023e 0x214c3874527847a 0xe541a887731312 0x44c45f49898626))) (q (q (w 0x2624027894d088e 0x149c2d8861d066a 0x1a3434186410d7a 0x47c234872f0ef2) (w 0x1db411e87690ed6 0xe4a19ac76f0efa 0xe5c3778527809e 0x1de419a84a913de)) (q (w 0x8f43b4876b0626 0x16c443c43358ede 0x13ac30e8339117f 0x1df43b983350986) (w 0x1dac11e87690626 0x286219ac77d0b66 0xcd44a6c07500da 0xcd611e87690ed6))))) (q (q (q (q (w 0x1c3c13182530ec5 0x281c09e825710a6 0x15ec270859907ee 0x16c43bd8a5709ee) (w 0xc3417b83d50106 0xe441c9835105f2 0x1df42318773009e 0x1da408f84690e5e)) (q (w 0x1a5c3678775047a 0x1bbc25483970dc6 0x1de442e868313de 0x16c43bd40838ede) (w 0x26263b7874d07ef 0x12a44c480830eed 0x1dbc3be885d0d06 0x1db419a85b30ed6))) (q (q (w 0x105430e40838efa 0x126c214835c866b 0x1de442e86b107ee 0x146419a87750b66) (w 0x1db423287670ee2 0x8f43b4811f0ede 0x29ec28588be866b 0x142e20a87730626)) (q (w 0x12f43be869907ed 0x2a2c2fa43f78eea 0xc1c00984df09ee 0x241c32586430d92) (w 0x1de41fb82f9063e 0x119423387670ee2 0x8f43b5876f023e 0x1b8435f84bd082a)))) (q (q (q (w 0x16cc3ba86e30d2e 0xcd43bb84c30a16 0x8f43b4876b0106 0x20e3b7876d0efa) (w 0xc7e275833910f1 0xcd648386430611 0xe5c37782f90a4d 0x19bc25489ef0802)) (q (w 0x1de442e888d0d06 0x1df411e87690b66 0x1db404183cf0ede 0x12a41d3833487ef) (w 0x217444686830cde 0x8f43b387710ef2 0xfdc32b8948866b 0x20e3b7808307f2))) (q (q (w 0xf6450c80a502b5 0x130c55b84f302ee 0x1da40418313156a 0x16c44a443f7847a) (w 0x17d655a80828a17 0x226232bc30f1541 0x20c08f8463078e 0x13ac2be8a5e8d93)) (q (w 0x10041b282f9066a 0x1a0c367866f0952 0x16cc3bd885d111a 0x47c3b786c90b62) (w 0xfdc3b584d70efa 0xfdc28585f50986 0x219a19ac77d0ede 0x1dec4d087770e9a))))))) (q (q (q (q (q (q (w 0x8f43b485b10b66 0x20c08f84630ede 0xbda1fbc3350efa 0x2a443b4450b86ee) (w 0xbe452845f5847a 0x17d43bb84bd0d32 0x16c42d9877b1292 0xcd43ba877d0106)) (q (w 0x20e08f83f70ede 0xb7208fc2670b99 0x18e425485990ab6 0x1b8c42e88c7109a) (w 0x1a242b14335911a 0x20a1fbc3ab13de 0x8f43b4876f127e 0x8f61e784028107))) (q (q (w 0x10022fac0c701e9 0x19a42034689879e 0x130a34cc3cf089a 0xbac43c838d06a2) (w 0x84430f864c8d93 0x20e54280828423 0x27ba30fc5d70529 0x3ea3a6c3ab147a)) (q (w 0x13c07d47718132 0xe9c28085628eef 0x24fe05f844e917f 0x18262e38609032d) (w 0x43c4a4c0930e21 0xd141e484029313 0xcfc23087870682 0xe041bf82fb0602)))) (q (q (q (w 0x12a4341865b0cce 0x1e5a503c78b0e9e 0x29463c98a3d8b66 0x1c4420f8a07073a) (w 0x1c405080930f0a 0x3cc02787831306 0x262404484990072 0x295e151877e940f)) (q (w 0x2a41f2822500f5 0x37c06e8169036a 0x19042f982d9118a 0x282203dc2ad0d1a) (w 0x188c22783c714fe 0xf942ff40a9882a 0x3740b481b506d2 0xb6446280dd81be))) (q (q (w 0x2fc05486390bde 0xc8c3c5874f0f02 0x1cc44c4895e8153 0x244206fc0ff0212) (w 0x89608981b5818e 0x3da1b4c18303a1 0xf9607f810b1292 0xeac2f9c85d1149)) (q (w 0x16c42d987950f26 0x123c0f482cb0f2e 0x17fe480878901be 0x252615686d71189) (w 0x4244afc9010f11 0xb2c2fd864105b6 0x29424c4c2ad092e 0x1cc43bf898903d6))))) (q (q (q (q (w 0x295a4c4c0c701a6 0x74415382ad0306 0x1a3432088ef05b6 0x1c44398841f0952) (w 0xe7407b8119022a 0x7ac24b80df140e 0x1e0c4c48a3d0f26 0x17fc3788039009e)) (q (w 0x25b22ffc95f0596 0x99c13581b90042 0xb7416d80590602 0x19042f2838106fe) (w 0x1d34452868d0cb6 0xeac0fb80df0952 0x16d43ca87930f12 0x1e043cb85b10b66))) (q (q (w 0x262624b878b0e9e 0x281e2d885b511f1 0xfe401c89890f2e 0x1d8c02686f11186) (w 0x99c2cb49898bfe 0x16fc09689070b02 0xdb4003816f0b92 0x22fc2b180210376)) (q (w 0x16402d838106fe 0x179432d8947109a 0x1a3434186870d0a 0xeac0fb89ef0e9a) (w 0x281c3ca87930f12 0x1e5c2d885b30b6a 0x262444a80d307ca 0x230c02684970de2)))) (q (q (q (w 0x1d3c3c085ff0ec6 0x1e1fc80390f16 0x41c07b80c70e61 0xe2c230402181fe) (w 0x1e520ddc3d90826 0x88c096436d84da 0x15842e481b904d6 0xb400982db05ba)) (q (w 0xe041bf8641128e 0x1a3434381d103a6 0x229425488550cb6 0x1e043c18983073a) (w 0x7ac24c878b0e9e 0x144b643e58596 0x16c1358223003e 0x6c416d82dd00b2))) (q (q (w 0x7440e986410bca 0x1d344f788550d1a 0xeac16581eb114a 0x104c19788f6803f) (w 0x3541ec845b081e 0x1bc400f848d0f0e 0x1e4c06f83e5009e 0x1e5c2d885b30f2a)) (q (w 0x1e2c3a787810f1a 0x1c3c280a10072 0x287c0c38790803f 0x1e5c11181670292) (w 0xb6c16e81d103a6 0x21742fd863911de 0x1e3c26082f7123e 0x7a41bd861d061a)))))) (q (q (q (q (q (w 0x1e043c686f100aa 0x10440e580390f16 0x1e1c24680ff07aa 0x103c03a80f707b2) (w 0x1c3c280a1082a 0x16c43cb40df803e 0x116e216879507cb 0x3dc06f81190e22)) (q (w 0x7c20a840f00ea 0x257c00387850142 0x37e04d8710803f 0x104c23482f91241) (w 0x35403a87310f0e 0xe7c2488039018e 0x1e1405080211186 0x1d8c02686f1000e))) (q (q (w 0xbe42ec4581803e 0x12442078413082a 0x17fe0cf82a48bcb 0xd0c05f87910efe) (w 0x196c311837f089e 0x124423484a70d06 0x17fc44a888c8d0f 0x196c1bf83430f22)) (q (w 0x1e1c2488683118e 0x842f2807707b2 0x230c02686f1073e 0x1d8c05085810072) (w 0x1d360038785003e 0x1c443a6845b0951 0x1e1c3438731044a 0x17941e3807707b2)))) (q (q (q (w 0x12441cf80210b02 0x13437888c30072 0x1e1400f87630142 0x37a003c95f000e) (w 0x12643ca88f9085a 0x86234895e803f 0x1d8c14a818303b9 0x16dc3c981eb01bf)) (q (w 0x175c16c826d0f2a 0x1c4407f80bb0c82 0xab444a81e30232 0x3ec08a87310efe) (w 0x1606378800700da 0x1604346845b0949 0x1e1c246802101a6 0x22a43c480ff01aa))) (q (q (w 0x45439881190e22 0x1bc4003806d01f6 0x107c207878488b7 0x12340108a4f082a) (w 0x1d43c3877f112a 0x22a43c480d501a6 0x45439881190e22 0x1bc4003806d01f6)) (q (w 0x3543c3445b88b6 0x175c06f4581891a 0x293c34681e303d2 0x129a06fc2ad094a) (w 0xab406f80a900f6 0x1e1c3bf88950042 0x35406987310242 0x1c3c5874f018e))))) (q (q (q (q (w 0x126422d80570176 0x257c00388910b02 0x31c08287308043 0x1e12010c45b0042) (w 0x1e1a03dc48f0142 0x1cc423184691132 0x1bc43418115094a 0x250420283ab0cce)) (q (w 0x107c3cb85b30f26 0x2843888785091e 0x3f4044809300e2 0x1e2401080f901fe) (w 0x1c1c982f91202 0x1c4420f87848153 0x3f206fc0930142 0x1e24003802100f6))) (q (q (w 0xd543c3407b9202 0xe5427584c3079e 0x216417c84f50f1e 0x9b44a084030b32) (w 0x1c443c28667109a 0x24c05086830d0a 0x1e5400f87930952 0xe5c3cb85b10b66)) (q (w 0x3fc07e80890152 0x1e24003802101f2 0x225200fc07b1202 0xf3c44687871416) (w 0x166427a84eb0986 0xbe4333884d0806 0x1e3c3418685118e 0xe7442c84a91282)))) (q (q (q (w 0x16cc3ca879304da 0x3e407f80890b62 0x1c400f878300f6 0x24043c480df00de) (w 0x2843c280930e22 0x1e5c003802101fa 0x10b413683d0803f 0x7940f385c68043)) (q (w 0x121424182f680f7 0xaa413282d88153 0x7940f3812c81bf 0x116e1a8884a87a3) (w 0x120e151822b0549 0x772242c78d0275 0x67c15145818406 0x1a1e0fe81dc8bcb))) (q (q (w 0x1d3606a809301f9 0x212e35b815f03c1 0x78245fc26d0b2d 0x77a461c1df12ee) (w 0x55427648f98406 0x257e08b80f89243 0x10024bbc0530725 0xd5a334c4530cd2)) (q (w 0x260e29b853106e6 0x17c031817b1419 0x18e02881de80bf 0x7ac0bdc4f7109d) (w 0x166443484e0909f 0x57a434c26d09ee 0x5540ed498982ee 0xe2c1c3833c940f))))))))) (q (q (q (q (q (q (q (q (w 0x23dc23e846106b2 0xc3c17b433d88ba 0x15e2504c8d308fb 0x110c38e46bd8d7a) (w 0x782505c25d11fe 0x130c2794a0d827a 0x293e47b845c947b 0x294617b83ef08b9)) (q (w 0x16821dac3b50719 0x4f442f4a578af6 0x217e27584f309ea 0x297e367899d1171) (w 0x297a542c5a71011 0x95c09e84e31082 0x297e403825104aa 0x74a545c8ef03a1))) (q (q (w 0x354230461b8c36 0x193c029896907b2 0xdc444c4a918396 0x103c209832f14a2) (w 0x193c1ec80d50142 0x1ffc02989690396 0x25fc4624a919522 0x7840f18183055a)) (q (w 0x25fe07f85ad03be 0x268e2d6825d1345 0x268a55ac22b0589 0x289c4ca4ac1855a) (w 0x1172561ca9112d2 0xa840388a85950a 0x22407f89a3040e 0x35c07e80930e3a)))) (q (q (q (w 0x7a4d1ca910f42 0x35c07e89a3013e 0x3f24d1c7a11522 0x225c562c0a11356) (w 0x2b124d1ca911346 0x9744734ac59522 0x2b1e32a80fc91cf 0xa9c562889701ae)) (q (w 0x268e3d08a911346 0x3e2474c8e905b9 0x268e54889a31356 0x118422f83eb155d) (w 0x2022196c32d155f 0x1ffc1768ac5949e 0x692564c06d00e2 0x212c0af8acb825e))) (q (q (w 0xcdc54a4acd9186 0x1ffc1c98ac905ee 0x2844cb8acd069e 0x2b0c4d18287013e) (w 0xc3c5624a959522 0x1ffc4cb8acd152a 0x1b404f80710142 0x2a4456189a3050e)) (q (w 0x273c036807108c2 0x9e41284a959522 0xbe420a8a5e958b 0x944209840f0b3e) (w 0x2b3425e807300ea 0x268c143894d135a 0x2a5444b880301fa 0xe4a52fca911586))))) (q (q (q (q (w 0x2b264ee895392a6 0x20145368869100d 0x1c74090820308b6 0x103c17c8415015e) (w 0x26b442582510826 0x2534063807300ea 0x2a5444b8ac30ffe 0x4f452f80fb01fa)) (q (w 0xe4a567ca9103ba 0x21a4402483d907a 0x1c744038121077a 0xbe409e8587086a) (w 0x210c34a4ad1882a 0x1bf409081f70886 0x21f417b880508b6 0x297c07d839715a2))) (q (q (w 0x25344d680c7027a 0x104c18682f9081e 0x2a4407e87ff00ea 0x2b4654a88971586) (w 0xdc00e80610241 0x2b441c8835110a6 0x66c209840f061a 0x2b3c063807503ae)) (q (w 0x225c52f80fb01fa 0x1ffc5488ac3152a 0x31c4bf873c803b 0x3f407d80bb003a) (w 0x225c05089a31522 0x289c4b4401d952a 0x24a605089289347 0x26f252fc99512d2)))) (q (q (q (w 0x6b44b64a9187b2 0x239e2d688e6952b 0x123c2488a270f8d 0x2612561c969003a) (w 0x12443e78969149e 0xf64209840f065e 0x1f1c56180ef01e2 0x25a400e848f0922)) (q (w 0x2734528498594be 0x2b0e0ac825294a3 0x2614567c0530d71 0x2b4e10788e695a3) (w 0x2b34216830f10bd 0xd5415087e90986 0x118422e85a70b62 0x16b431987eb149e))) (q (q (w 0x1f8456887850112 0x24c38c807100de 0x123c4c2805301fa 0x26140298a27003a) (w 0x80c3fb463381aa 0x26c438d812110d2 0x774128859f015e 0x25344d680731096)) (q (w 0x103c20a841305f2 0x3ec4bf813d00ea 0x31c39d80d30f3e 0x1234319848f0fb6) (w 0x14c07e80bb003a 0x4d454b485f930a 0x111c142812105e2 0x54c2cf80af02fe)))))) (q (q (q (q (q (w 0x258c4c54a9784a2 0x1c6c4d887f704c6 0x14ac4298a6d0ada 0x1e1c566898906a2) (w 0x217c0c181d7152e 0x1e7c05d80fb12fe 0x25344d6807301a6 0xc341c280c70e76)) (q (w 0x1d420784150826 0x261402980fd0fe2 0x123c24686330fb6 0xef43fb452b803a) (w 0x272c07d812110d2 0x14ac4ee88a705f2 0x1d42078415018e 0x1f6c4c2805301fa))) (q (q (w 0x74246871b091e 0x13dc4d849638c66 0x251c53687f70aba 0x18bc29c83770aca) (w 0x1fc4260898b0a5e 0xe5c069879f0176 0x34c0298787159a 0x15964ee83131396)) (q (w 0x167c05789631361 0x4f40c1856504a2 0x1cec207897f10be 0x3ec063807300ea) (w 0x3f4069879f0176 0x277445387db00a6 0x1234319848f0a56 0x482295c985003a)))) (q (q (q (w 0x2842954565815e 0x123c24686330fb6 0x253407b401d803a 0x14ae44b89690142) (w 0x13ac279817702b5 0x18be107824082b7 0x16b416e86390c42 0x1d407a4633828e)) (q (w 0x1c6c027809b14fe 0x217e088810f0df6 0x22f42218075081d 0x97c38d87f90136) (w 0x2ae2453c89704ba 0x10243bb48bd91aa 0x22f4088885f0df6 0x22f4087871a90bf))) (q (q (w 0x1d420948bd8136 0x229c42f88bd01ee 0x26b43f6889712d2 0x2944f1485f8a56) (w 0x229e2958897003a 0x217e453885f0f0d 0x1e22453c18d1005 0x74c09e814704aa)) (q (w 0xab4462863910aa 0x1bf439e81e9020a 0x13c4d580c700e6 0x28407d80f70072) (w 0x25a42d6852b135a 0x217c246876f112e 0x414462452b803a 0x282c3c4485f855a))))) (q (q (q (q (w 0x21460858850917b 0x9740f4810b0c65 0x235606a80f88c67 0x1e824b1c92b0a55) (w 0x11841528355114e 0x18e442a81d10306 0x1c7412e810b05ba 0x3dc049806f00e2)) (q (w 0x258c3c4852b0b5a 0x13c37e81e90072 0x1492453c01d0ede 0x229c07c49638976) (w 0x14aa453c52b01aa 0x28407b497f81aa 0x229e4538a5e930b 0x14ba4c5c15b1001))) (q (q (w 0x3da1a5c5370696 0x28438c497f92fe 0x278e0798a6a9363 0x7440c1818d12cd) (w 0xb743f2863910aa 0x1be423081e906aa 0x97405080710c9e 0x229c24785ad021e)) (q (w 0x3cc037804f0072 0x297c4f1801f0a56 0x3cc04989b081e7 0x1ce2079c8a7091e) (w 0x25c43f582ad0902 0x11741aa87e5031a 0x193e0f485ad08c2 0xe42079c0f312fd)))) (q (q (q (w 0x2352196c395065a 0x56a079c52b01e6 0x7ac3b7452b8626 0x5044b648a7803a) (w 0x23fc31541418292 0x1cf43c488090b62 0x744ef80bb01fe 0x18aa0a4c0f301da)) (q (w 0x23942d887f904be 0x123407980bb01fe 0x524246873b0f0e 0x26ac063807313be) (w 0x3b400e80d5129a 0x9b4427414981e6 0x23560f686f28c57 0x27624b3c5390a69))) (q (q (w 0x1944183497f8306 0x36c090465185be 0x26c61ba83c49357 0x1bea4ecc8ef039d) (w 0x1c6a4f1c6fd091a 0x1db2505c71d091a 0x289252fc76f091a 0x2adc40641498292)) (q (w 0x299254bc4cf09a2 0x12343c34a6583d6 0x7452f4ab98f12 0x271441e8a1894bf) (w 0x12343fb483d8626 0x184c0e749c5900a 0x23f424687f88c27 0x131c4b64ad184be))))))) (q (q (q (q (q (q (w 0x1234403496d85ca 0xcfc2924ad58ff2 0x1f3c24887fe95af 0xce4198841095b3) (w 0x5260a489a28673 0x1afc29289510af1 0x12f44c686150d4a 0x26360e4855092a3)) (q (w 0x52407980f11521 0x105433e49a392d2 0x2b6e0c689508cfb 0x2942315c5ad0c55) (w 0xc46209840f0622 0x2b644d18a5187b2 0x52407880ef12d2 0xa9c4b8496981e6))) (q (q (w 0x14d42d589a38306 0xd442a383f106ea 0xbdc0988a5f0d92 0xfa419c851707b2) (w 0x286454b841109e2 0x3fc2d684d70626 0x26d42d880f10072 0x25a42d9801d009e)) (q (w 0x238a1bac0f30292 0x13c17b83c513e6 0x104420983e912d2 0xf16079814901e2) (w 0xfc64b484c1143d 0x271456a862b1359 0x11044f98a0b14be 0x10541f883c5115e)))) (q (q (q (w 0x16cc07880ff0822 0x16c4079814912d2 0x282c20a862a878b 0x3fc1ea8587081e) (w 0x52452f80f301e2 0x60c545869a87e3 0x151c25d853509ba 0x13dc1f882f7143e)) (q (w 0x297c4e28ad5135a 0x16c401c85ad11c6 0x16cc00e804f136a 0xf141c5830d05f2) (w 0x6ec0a4896906ea 0x25a407980f101de 0xc4c53b43758292 0x3fc568895c878b))) (q (q (w 0x278c52f80f30072 0xfc60a48969009e 0x95c2078415109d 0x1c4ef825300ee) (w 0x2b541e289ad07e2 0x6ec4718a5f138a 0x742d685b30b62 0x3cc07880ef01fe)) (q (w 0x1e1ba814912d2 0x22bc18681bb0db1 0x3bc1ba800705d6 0x25a4079814901e2) (w 0xdd61078ada800f 0x3cc07880ef0375 0x297a1e2c14912d2 0xf1447243f183d2))))) (q (q (q (q (w 0xfc44f14007800e 0xf164b48149009e 0x151e15289a30541 0x12ec2bc820f1352) (w 0x3fc00e823902b6 0x1dc1e3831301de 0x3cc07889691432 0xf140e986150d7e)) (q (w 0x16b452f8007027a 0x22ca1e2c1490072 0xf1455c825104ae 0xe407f8a1900ee) (w 0x3cc0788007027a 0x25a402789e314be 0xd2c4d743c58292 0x26b409e84e3097a))) (q (q (w 0xe2c17c84c10432 0x5844ef80770826 0x3c4003801d078a 0x5860a4896901e6) (w 0x1a6c47783f103a5 0x16b452f89e302c2 0x1c09e804f0072 0x25a40dd814912d2)) (q (w 0x3cc0a480ef01e2 0x1c00e88de800f 0x5864b385608293 0x3f20ddc21f0bcd) (w 0x3aa1e2c0d500e2 0x1204017864f00d6 0x178c39c80590196 0x25c430c82a7055a)))) (q (q (q (w 0xd543f2818d03a2 0x117a017c0ff0b5a 0x1f921f8c0cb0902 0x60c0c6894702c2) (w 0xab442f89710c7a 0x1fac01783f10e72 0x3cc07f85ad1236 0x123c0038897132a)) (q (w 0x5861d5814903da 0x18840e8897f0485 0x23cc16e863910aa 0x16b404f87850b62) (w 0x5240f680f301fe 0x225c06b80fd0112 0x1bc1524587800e 0x161c00387ea8c2b))) (q (q (w 0x22ca0b0c48f02c2 0x94412a8257027a 0x161e07f846100ee 0x63412a82190f39) (w 0x18ae0e981d1027a 0x1e7434dc2a712b5 0x18e43f5802f05b6 0xd543f2862b10aa)) (q (w 0x7b407f85ad0b0e 0xa82017c0f101de 0x1054255462b8cca 0x1dc22e833d08c6) (w 0x5427a87eb0c56 0x231c358805b1336 0x1f8430c88550bc6 0x5624783ab03da)))))) (q (q (q (q (q (w 0x130c230838b09e5 0x60c3f182a500ee 0x74c0e8813d028e 0x7b424785ad002a) (w 0x118403b8546802b 0x3fc2d68015132e 0x7b4017878501de 0x225c0a483ab02c2)) (q (w 0x123c00e80f3132a 0x60c4b34015800e 0x23bc4a381d10ac2 0x83c2bc86c50d86) (w 0xd2c23084bb078e 0x225c00e85ad132e 0xcf6003891b0292 0xdd43f18a0902b5))) (q (q (w 0x1e143f083d70986 0xcf43f5864f0fca 0xbc3c280151236 0x7b41d5816101de) (w 0x265407980ff003a 0x123c0a48007112e 0x14e41cb8560802b 0x1f944cb85350722)) (q (w 0x18f40c1818d128e 0x16b415688c512e2 0x1c4ca80f301fe 0xcb2017c14903d6) (w 0x1f840b0c995132e 0xcf6003889701ae 0x81c42a83690549 0x16b453288e70c72)))) (q (q (q (w 0x27c3c2436983d6 0x35c07e808906d2 0x1c6439c802f0f3a 0x1be40278119022a) (w 0x265407980ff002a 0x123c0a48007112e 0x3f43478654802b 0x35c07e861501ae)) (q (w 0xe4247833d003a 0xbe0038897002a 0xcf600380d5112d 0x5860038161112d) (w 0x136427a84ef0fc5 0x14942b1813d0976 0x21543518947039e 0x1fa21bac6390c7a))) (q (q (w 0x44c38c826d0b62 0xb7415687eb0e72 0xe5c1c2837505b6 0x1f940c680ff0b5a) (w 0x5401c833d02c2 0x7ac017891b0fc2 0xcfc0798149091e 0x28221bac007132a)) (q (w 0x117431987e307ae 0x45424087190df2 0xab439c87eb0226 0xe1635c87850fc2) (w 0x8c104853d12d9 0x148c292800b027e 0x1a8c0e782950522 0x231431c885510d6))))) (q (q (q (q (w 0xe4c35c8785070a 0x16b4196833f06ea 0x1d5444b899501fe 0xcf40b087e5031a) (w 0x246c3f080150072 0x52424781eb005e 0x26aa00ac00701e6 0x17b402580c500ae)) (q (w 0x170c00180990bbe 0xb741368a12805f 0x229c07980ff0b5a 0x108c45f40c5802a) (w 0x14e42d58a130af6 0x18ec351884d0a46 0x200c0c680c50c72 0xfc438e833f06aa))) (q (q (w 0x1cf440481130902 0x225c4ca80f3055a 0x1c00a87dd0292 0x22c56940c5854e) (w 0x3fc45380070fba 0x25aa19ec01501e6 0x9040c2818b007e 0xdd62d681cf1166)) (q (w 0x200c2de89971349 0x5240038897031a 0x25cc00a87ff0aa6 0x4f4278830f01aa) (w 0x200427a850306ea 0x26542d6884f0b32 0x1ff43db8149112e 0x188442a80070eae)))) (q (q (q (w 0x18ec426863910d6 0x31407f88a7118a 0x46437e88fd100e 0x54079833d0e3a) (w 0xcf41fe897a867b 0x1c3ee85ad11fa 0x1e2446286390c42 0x3cc07f8015114e)) (q (w 0x54509433d818a 0x3f219ec33d0b12 0x8c00580bb005e 0x7440e782950072) (w 0x225c22488d90b5a 0x1d5c3db8149000e 0x18e44358855067a 0x3fc00a88a7118a))) (q (q (w 0x1bf2017c0c501e6 0x3bc078804f0b0e 0x15841cb83910072 0x200c4cb85350a72) (w 0x251c0178183031a 0x3cc07f88c50c7a 0x5240038897132a 0xcf40628015114e)) (q (w 0x316037824e805f 0x1dc128424f84a6 0x68a1bac071067b 0x6fc4b8803902c2) (w 0xa8415282a70306 0x3fc00e85ad0432 0x229c3ff814901e6 0xbc48d80d7002a)))))))) (q (q (q (q (q (q (q (w 0x262a0d1c007112e 0xe2c40184c312a2 0x1dc0c1846106aa 0x7415082a3040e) (w 0xbc48d80d70292 0xe40d18789112e 0x68e00a8007132a 0x246c06b80771509)) (q (w 0x540038897005e 0x60c4b843858346 0x68c1538385054a 0x3cc07f85ad0072) (w 0x35c00a88a70292 0x1c44b802f1236 0x35c34782a481e7 0x1ffc0b0801d00de))) (q (q (w 0x35c07980fd002a 0x1c44b802f1236 0x35c07980fd0caa 0x1c44b802f1236) (w 0x1f9c2478804802b 0x202200ac015000e 0x1fac00a85b3091e 0x1e00380150b66)) (q (w 0x3ea00ac13d039d 0x16d43fd401d8072 0x3ea017c493000e 0x16d400340f380da) (w 0x5861078ac08293 0x68e00385b5119d 0x5ea1c2c5bb000d 0x5ee2d6826d0846)))) (q (q (q (w 0xff629883730a6d 0x1bda255c2ff0701 0xe842b144d9873a 0x151e06480f689df) (w 0xa8a2c3c39d06fd 0x18561fe8531131a 0x1142315c6db0bf5 0x18ce2d684691482)) (q (w 0x2442327c0d70549 0x107450e466581aa 0x1a8e06980fc8d1f 0x2bc07d46c58126) (w 0x14c0ae46c994fe 0xa8236dc0fb02bb 0xc52427c2a5037e 0x1cc53548978c16))) (q (q (w 0x8bc14f48a784aa 0x5e40b981da915f 0x22fe17c84f29167 0x242a347c3cf0d1d) (w 0x24c43d348cf857e 0x166417c82ff09ea 0x1a1432d884d0702 0x1e7420e84a90d06)) (q (w 0x1e8453f879b073e 0x2bc01c80530de6 0x3f407f81190236 0x1eb412b85ad01ee) (w 0x1dc45082c704f2 0x1b3246cc2550432 0x29e246fc2a5033a 0x9c416588a1109e))))) (q (q (q (q (w 0x213e46c824904ea 0x238e15281d90d89 0x23960cd85490a61 0x210426f84bd0f52) (w 0x13dc0fb85630d62 0x1ebc26085b30f56 0xb1c3d387ad073e 0x226e44d80fc91cf)) (q (w 0x3dc08d88e70f41 0x1e6c07e804d0de6 0x238c3d2813b1136 0x4f4124884f02b2) (w 0x9e413882c711b2 0x714151484f84ea 0xb2400f489b8332 0x213e049884f11b3))) (q (q (w 0x1f52457c229115d 0x1d2a471c39f0756 0x34c3d048e788d2 0x246e08d80fa91fb) (w 0x4442348aad0ac5 0x1ccc3cf84f70756 0x1eb43d587a70de6 0x16b406980c701aa)) (q (w 0x56448d88fd058e 0x7840f181fd03f6 0x9e442782c703ba 0x1e72498c8d90132) (w 0x26f418182fd0792 0x5641c0844f0f4e 0x1a0c12a865b0c46 0x18cc2538341068a)))) (q (q (q (w 0x1e7c088839f08d2 0x1d44379879b0e66 0x1cc06a80750f46 0xb1c2d680d3018e) (w 0x14c02680390176 0x7dc1d086948c67 0xbfc2dd87ab09ee 0x5643d389bd0f3a)) (q (w 0x1e6c3d68255027a 0x1cc03a86f3058e 0x14c026827901a6 0x236404c863311fa) (w 0x18ce163884f1262 0x228234ac0990d91 0x18ce427863301a6 0x34c364c7a50275))) (q (q (w 0x11a4084868e9263 0xb1c31989308d1f 0x236413a8271109e 0x246c34788fc8c67) (w 0x1e743d680990176 0x31c39988d904f2 0xb1c42780d50f3e 0x1a3c0ec82548d1f)) (q (w 0x236404c88a100e6 0x213c0698633109e 0x9540ec86948d1f 0x34c450807300ea) (w 0x236404c86330d1e 0xdbc1a54633909e 0x13a402a8a1714b2 0x7040de81c3129a)))))) (q (q (q (q (q (w 0x7640d081a713be 0x1cc12a80d501de 0x1d4209840f065e 0x10ec14241a7814a) (w 0x3ec0b9868f8242 0x1a5609a80a504aa 0x18414283b114d9 0x4d409b81c10d2a)) (q (w 0xc5c0eb817f02e6 0xcbc052825502b2 0x7062d987ae82ff 0x9cc3d688690f56) (w 0x5640bf813b0f4e 0xb1c45087a50e26 0x4f40638633034e 0x1054039825502e6))) (q (q (w 0x1d420982f9081e 0x12d42b2417f814a 0x1eb443487ab0406 0x1c4c3d3893104e6) (w 0x4f40638633058e 0x3ec17c841502e6 0x103c039825502b2 0x69e05280750826)) (q (w 0x69c09a81fb0d1d 0x5cc063863303ba 0x1d4207807304aa 0x5fe05280fb02fe) (w 0x16b44f784d90951 0x5fe0bf88a0834f 0x75e4de815900a9 0x22820aeca1902b9)))) (q (q (q (w 0x5fc0ae89bd02b2 0x1cc03a825502e6 0x10b4385417f814a 0x10b438d42038e92) (w 0x16d43d743b18ff2 0x3dc319812109b3 0x5fc455804d014a 0x69c26c87a08acb)) (q (w 0xe841c0865b0d06 0x1054379879b0b5a 0x16b41cf85d8834f 0x16ec0d387aa8bb3) (w 0x105417c85d90f42 0x95403b840f0826 0x3dc07f803902b2 0x1bcc029879b014a))) (q (q (w 0x28720d3c8ab009a 0xc23285ed0186 0x196c1bf834513fa 0x1764341830305fa) (w 0x30e1cf85ad0952 0x1ea43d785490a65 0x4ec1ab84e3097a 0x197413982eb0d2e)) (q (w 0x298c3d682f9062e 0x30c20a842d0822 0x4f40b981d9073e 0x1e7c26082550f42) (w 0xf6403b80db022e 0x26f43d38565078e 0x1c4c3cd86f3034e 0x1e643d287a30ea2))))) (q (q (q (q (w 0x3fc01c86330b5a 0x22ac029804d01ee 0x30e16380a502fe 0x228206dc3ab10b1) (w 0x43406d40c38186 0x1dd43b7877901b7 0x5fe3bd870f0dde 0x69e3d084690e65)) (q (w 0x104c20a82f90bb1 0xd0c1be4303881e 0xd5e0638984862f 0x2612061c0c31129) (w 0x764152453381a6 0x159610c82550a93 0x1bc2118c231081d 0x3f402685650592))) (q (q (w 0x159606180d30142 0x35c1ec8959144d 0x167c14045ed833e 0x18cc1188219081e) (w 0x4822cfc0c30142 0x18cc4b282a11436 0x1dc0cc856500ae 0x30c06980c30b3e)) (q (w 0x76455388d88b3f 0x167c0648a2501e2 0x3c606185330186 0x248a2cfc5330185) (w 0xc0e01c891f0606 0xc0a32dc1d7154d 0x103c32d82810876 0x167c07f856500ae)))) (q (q (q (w 0x30c06980fd00a6 0xa92140c6330142 0x3c4069828100ee 0xf5417b40f18186) (w 0xc0e1658a788503 0xa8a2b2c0d30549 0x4540eb459f81ae 0x8c407e817302ba)) (q (w 0x34c2998219154e 0x2594181415d814a 0x5cc42b821911be 0x57405280d3154e) (w 0x18cc06180f110ae 0x3c602a80fc8187 0x239c3fd415d80de 0x1d8427e88248463))) (q (q (w 0xa7232dc4c90afe 0xd041e4465d80de 0xbfc2ec4345868a 0x1a3e0cf89828793) (w 0x1cc234ac2c90909 0x67c29b484f8592 0xbbc2688a46912b 0xb243cb48df899e)) (q (w 0x247e4c7895691cf 0xa82498c2311011 0x254606c846100ee 0xefe1df83c105ed) (w 0x161948005002d 0x6bc00285db0259 0xf0a002c05900b6 0xe74253401785e2))))))) (q (q (q (q (q (q (w 0xca627b855e835f 0x23c41be43c183d6 0x19841bf43c38802 0x176e24a8343111a) (w 0x13b2478c0d108b9 0xd541c845118a22 0x43c12e86e892b3 0x12f443885ae92cf)) (q (w 0x1eb4211871290e3 0x1e54211871092d3 0x1074211871c92db 0x1ca420f880692e7) (w 0x10b438c497f92e6 0x27c45349838fba 0x25fc4c187e8914f 0x262e1a1882a930b))) (q (q (w 0x263638b841f0f8d 0x2656401841f0e49 0xcf6052833d081d 0x5de0be817703bd) (w 0x265e175835b107d 0x25024cdc09f1285 0xbfc49a49a385fe 0x1e124d2c403080a)) (q (w 0x117449849a98592 0xbc422249ab88c6 0x1344524444585d6 0x25ce4b98982935b) (w 0x194a11ec4930479 0x12545394653892a 0x37e16380de9307 0x1b9a3bbc1150eed)))) (q (q (q (w 0xb2453246e7892a 0x5860808160935f 0x19a248fc0d5123d 0xb2c4b846698926) (w 0x506091814092e3 0x5fa27ec4c909f9 0x125c1e1417f800e 0x259e16489668787)) (q (w 0xaa32dc57d0cb5 0x123c073402b891a 0x1a26249868881cf 0x161a21fc43f1575) (w 0x12440d745878922 0x27162488a7c835f 0x824f1c49513f5 0x14c5644021821e))) (q (q (w 0x1a66249869893f7 0xd6a0e1c1c30a99 0xe44c8435b88ae 0x2646231845c88af) (w 0x137a505c1b90bcd 0xd541964a17897a 0x287e009814c943b 0x28963ec839f0e11)) (q (w 0x289e376839f0e6d 0x28f418a84c30c15 0x94403b89bc947b 0xbfc4124a418186) (w 0x8ac1284a478fb2 0x29260638a6a8457 0x27ec18cc9970631 0x13b43058516932f))))) (q (q (q (q (w 0xf261e487068a2f 0x20c24fdc39d1345 0x29aa52fc82509ee 0x3da532c09f14b6) (w 0x55c1274a738132 0x29f60d0853094ef 0x19da185c30b0a0d 0xe843e5467788d2)) (q (w 0x1344544a858dfa 0x14c41fe85509153 0x2a2e40c813a87fb 0x296a44bc89709e5) (w 0x27c4928a5b813e 0x2ae61a18524955b 0x19da4d1c39f1345 0x30c12846778b5a))) (q (q (w 0x1e41f480b69577 0x1b442cc407f80fe 0x2b060cd81da8da3 0xe4a030c05100c1) (w 0x932564c1df0a2a 0x1b41504ad182a6 0x2b5604e825095a7 0x4ea2b9c3cf0ae5)) (q (w 0x84c09d4ad9899e 0xfb61f6817495b7 0x1e1231ac5f90c69 0x13dc2ca496d92da) (w 0x2b7e066829c95bb 0x2722570c5cb0c99 0x27262078413065e 0x14c2571c4230479)))) (q (q (q (w 0x1182572c3fd038e 0x28c1284ae7867e 0x2bae1e3899095d3 0x944129815715b5) (w 0x2bb60528ac295b7 0x22be45788b315b1 0x13b40c080c515b5 0xaec1504aef82ae)) (q (w 0x2234330838295e3 0x23a62d688e895e7 0x1a57ac8bb000d 0x14c56444ad895a) (w 0x227e44f80829593 0x1baa57bc089081d 0x18ba083c1070206 0x1ffc09d462f858e))) (q (q (w 0x2bee406813a95f3 0x17ea57ec33f0a45 0x9454a49d993b2 0x218254ac1d3039e) (w 0x251438e4861858e 0x2c060f582da95ff 0x159e298856715c9 0xa4414980290329)) (q (w 0xd0c40f4195858e 0x2b961c0837f05fe 0x103a374c25f0dd1 0x1602581c07700de) (w 0x4d44ea4581809a 0x146c29787e4826b 0x146e19f84bb0a72 0x3ea4eac5b30fd5)))))) (q (w 0x1f9a582c09900a6 0x9b454349d593aa 0x1c6458287c6960f 0x2c1c1ce88f301fe) (w 0x19042b182d705b6 0x1fa42d785fb128e 0x1c3f489d509ee 0x2c163f585b50fba))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(2,203543699398976242476939802418115188018589915515330574),(3,1835103),(10,11142585555746422120490),(11,8265100726655300206736),(14,10738647055),(15,1490998),(16,36573585135081778856820761),(21,144296673199045706213600313230392679481376),(23,14630510679),(24,56825896802486888877424785),(32,100949106390483070995275783),(47,62871485144761566481203340),(48,62871780364736984255660168),(49,932341891634348177),(61,14315123789751940145186),(63,64382089098023535004270728),(65,95663820357678),(84,1026944424931295389),(97,14429921343),(98,101167352037527),(109,299615645461932319828600889361),(110,212523165492200682788326650029407069528578917757329434),(111,1441184319908610073),(115,12618009843415447429145),(120,927837191085932688),(121,10738688142),(131,684626314707345437),(143,123617129618052972596756514),(150,14905419600110310195234),(154,136351858401432),(160,255045873673483133110347685898),(164,2072671),(166,10846928735012546469894),(167,10847144907794660253702),(168,10847144912192706764806),(173,1040455772025569454),(174,927839941207212176),(176,3505147116621345792022),(186,138554908508340),(187,128104850071694),(189,299615645461923308780518637593),(191,5030631862445970800566977033601070),(195,264949393987766175309473579014),(201,2028384577127457100133599765872650),(202,777516413555760094553181634604),(203,10994736881380184383498),(209,14631485535),(211,8264979100320718872634),(215,12987016787981905813536),(218,10738704537),(221,16617053857906804222989030279853965346),(224,16174759994),(225,1080994218401956011),(226,103915594293390),(235,532377693099126095157727985807),(252,2271877479334687806636249575604240),(257,9150287705671201398812),(264,2028448957264014187374941544284211),(266,101167352160406),(274,1286297),(277,851281496925184150),(280,1135026963334570077),(286,1540281106246066198),(295,12349530278),(320,1026938926702100680),(321,11806195461140489961489),(331,3468267141473241481242),(371,14497276117),(372,14499591248083033849922),(385,810743601982406719),(387,12027664488512367419398),(388,6937391252185562137352696987500616),(389,2434149150677748454006948261855266),(392,69823878784448976383066262),(395,100949253964441708053258310),(396,70730646931632093518160014),(399,74962256293719262833090758),(404,13577348635934797389872),(406,8412701699742960402574),(410,299615645240557876847072182304),(412,128107534688406),(413,119308287082633),(414,118761685713079),(418,2028466291749516073564784185065478),(421,1058470170803519662),(422,3724368744495445259213762556098501381221564482),(427,14429716637),(429,1053963822531436699),(430,500915750973232424705161973518060919259202),(436,31073828172354533782437102365253484558),(438,1116992766971658265),(442,14161477815),(450,1974367),(452,7969961828675268903062),(471,1085492868750647503),(472,9150566928848098377817),(474,1085481323207401670),(479,1026944424327389329),(480,13577348635934797389871),(481,26599578134329822517215302),(482,14698569870),(484,337584036523639281647371262778031372238862),(486,12765570287955625025610),(488,14905419600110645796898),(498,16711598134),(502,138554908500148),(504,139102919409821),(507,279805884528897659532103385105),(510,9298240006267967209642),(543,136903627759817),(546,1008925627905581208),(555,10334953487),(556,14765744330),(557,1058459725644292241),(567,247616118703174372530829410332),(573,1026942225773822109),(574,8523422699330979070151),(575,9298240006267967611082),(577,102816485294234),(578,819754099772031030),(597,100949106390486919353589774),(598,14832771167),(607,194620672491619),(608,1884387),(609,1917155),(620,15101018170),(631,13577312602188029493265),(638,2454431560583041301546289728946210),(642,2271889873848535090615370251567138),(643,13282196222757367775272),(644,13282196226605859799080),(645,1067478470241165512),(647,1121523315976626377),(648,1121523315976249510),(649,1080992019110232232),(650,136355079839911),(651,9150666051479267508390),(653,963830250285482059),(659,114363102445713),(661,8523413693780991590574),(665,14429937824),(671,269902968788159846498022473772),(672,1639371844329504812),(673,1085496717980950733),(675,102815075901590),(676,6899884020519520125071),(677,1135039063399416012),(678,1080994218401956012),(679,1135037413930401964),(680,1135039063399170220),(690,12550815914),(691,1135036313881682090),(697,1666395640378908759),(704,132502896590993),(705,1675405039931916340),(706,136355885252787),(707,12322934001327489499150),(719,120409141239978),(727,28454928446),(735,1751936541212622854),(736,1035945575932575886),(737,1769950939722104838),(738,1787965338231586822),(739,14315123789751604543522),(740,1823994135250550790),(741,15089945614031377539106),(742,15089887040847405711394),(743,229255959691314),(744,3449143),(745,34155991687202664580775968),(746,2842939),(747,3547451),(748,240186966904296145429062623246),(749,3948013103325701980174),(750,3186959),(753,3514641),(754,1058449279075868826),(755,2028448957264014187371642338213922),(756,3186967),(758,986406528444915883),(760,3514653),(761,299615645240557872449025605664),(762,87971467542670),(763,2150183021712667094620374800023562),(764,14794739135668052885538),(765,28991799358),(766,3187043),(767,1058448728716075162),(768,3186983),(771,3350823),(772,2150183023526277184971203076702218),(773,127008761258150),(774,120960977658010),(776,3350827),(777,11843088944889862635558),(778,76171182131347188388020378),(779,20334755902),(781,279805883901564223847603159054),(782,127008090284239),(783,15975159623998677270554),(784,3383607),(785,3383643),(787,3547447),(788,3350841),(789,3468267142023601340458),(790,3416379),(791,1396148323836420134),(793,12416393279),(794,11695686131284848214050),(795,136355885244595),(800,3547457),(801,3187015),(802,247613398103517356855681695750),(803,14647165200672710262850),(804,3318087),(805,14942313105852063088706),(806,15052993570294320398402),(807,120409074057386),(808,247614002861602096447494873094),(809,100949254004974105169363023),(810,103366643630231),(811,1121523315976560841),(812,1139539913509396685),(813,623991297499098544450279325740),(814,846779545692618903),(815,3481935),(816,3514703),(818,14698152089),(819,3383639),(820,27506309415048039130251290),(821,3449175),(823,3514711),(827,240187873930720264126225162266),(828,3416411),(829,3514715),(830,118207567044679),(831,986391685037965469),(832,11806195462790361382941),(835,1085463729074946190),(836,1540281106246066246),(837,126457998663854),(839,8670987648019868377263),(842,819754099772031039),(843,3449191),(844,3394610784962370650134),(845,102816619380797),(846,32040297801471359153422342),(849,12550586510),(850,3416427),(851,3481963),(855,1053945129088696474),(857,3088753),(858,1666385743700254775),(859,96218677321870),(860,12282183822),(861,126456253759655),(862,227055728476210),(863,3416435),(864,3449203),(866,12550611086),(868,837768498281513018),(870,128657021952174),(872,299612925157463746132197179424),(873,123709622010006),(875,21542715454),(876,8634058125577939419334),(877,8486434611399444660374),(878,13208413748962376736809),(879,86321998798998),(880,27918057534),(881,28186492990),(882,103366643826845),(883,3800439155134609088574),(884,4464535438291236159520),(934,14698094734),(952,100616052613262),(955,113809990795409),(1049,1639370194860736556),(1050,95667176218673),(1051,12322934001327489499206),(1052,196819561537603),(1053,196819561537571),(1054,8523422700980246069390),(1055,113813011112078),(1056,3383655),(1057,9150621011627119288416),(1058,9150621011629736509529),(1059,423372453860212768),(1060,9150666047626010296409),(1061,1035927981598785678),(1062,3449209),(1063,100066027626524),(1064,11806425166162566520849),(1065,1026940026482163865),(1066,3383599),(1067,12215238719),(1068,2454451367624149564049094705676313),(1069,13872496542763753201752),(1070,27716730942),(1071,1441184319573041169),(1072,423371354281492506),(1073,4464634535077439062072),(1074,3579091739248066805792),(1075,3579091737048506679328),(1076,36574175471422335722242073),(1077,3383611),(1078,8855473062466563088465),(1079,3481959),(1080,3948067154217207840806),(1081,36574286196931022201487422),(1082,1058466873409683663),(1083,100615380738099),(1084,74962256293719262832951494),(1085,8412692695292820635790),(1086,8892366596800853450951),(1087,24763940926),(1088,1026937277300465809),(1089,1058448728514674830),(1090,269902968788123804504984715298),(1091,91277699689437103546294314),(1092,11806425148020624842784),(1093,8855419025868775497821),(1094,28723363902),(1095,1080949679992578107),(1096,1310862),(1097,113811266068646),(1098,1058470170803527855),(1099,1040455773099507878),(1100,14765744338),(1101,842269349196808334),(1102,91277847263391892245962766),(1103,102266259095598),(1104,12483674175),(1105,111225640025567413313937456),(1106,8356652372349728772538716555444256),(1107,12282282144),(1108,123706803404945),(1109,118209782169742),(1110,1396182408629731366),(1111,8375664084311025746090),(1112,2629947),(1113,101716571013289),(1114,1044962122311065775),(1115,16175071328),(1116,15033303136),(1117,15100739608),(1118,8265118744350733107257),(1119,127008760971335),(1120,113811198836890),(1121,1053944579131490446),(1122,1441184870067208224),(1123,3514721),(1124,2892097),(1125,2744623),(1126,1008910230916694074),(1127,139100771688618),(1128,1040449725382910154),(1129,1139531116141191322),(1130,6862837375892594237487),(1131,3481903),(1132,1491007),(1133,1008884938055467054),(1134,120960977641626),(1135,127008962691278),(1136,1026944424327389391),(1137,1080977166776803345),(1138,1139539913509036205),(1139,16912924735),(1140,28714054498908068703895574),(1141,10335993889),(1142,3468267135425726169102),(1143,3547439),(1144,990912328639144093),(1145,1117010367546572857),(1146,1040432131183337622),(1147,1139536064883155144),(1148,1085463728604979342),(1149,2892119),(1150,123155704971322),(1151,1117015865104793657),(1152,15100985398),(1153,113811266068650),(1154,963869287847886934),(1155,14315123807345938333762),(1156,138550546104488),(1157,12617998506),(1158,120960977158295),(1159,16644841592),(1160,10738679961),(1161,12550668441),(1162,3579091739247529934880),(1163,240188780772721977534689181728),(1164,120409073827982),(1165,123705327009934),(1166,120411020517526),(1167,128657558978720),(1168,1044962122311000233),(1169,123157516910655),(1170,113811198787734),(1171,11584834534455804092442),(1172,14698602656),(1173,14698340512),(1174,2892111),(1175,1085494517078286505),(1176,1135030266030686301),(1177,1040432130981970062),(1178,1035947767908458579),(1179,138548934582331),(1180,1035930179346415677),(1181,13208413754460270542886),(1182,1053965465020031072),(1183,104575551798932480008347677),(1184,29319698144468883111936022),(1185,102816686727318),(1186,102816686727321),(1187,3481969),(1188,3468267141473107181597),(1189,129206173802669),(1190,127008023109787),(1191,120410080493651),(1192,120410080772283),(1193,8634058125027915120782),(1194,118208037339289),(1195,1053962723422486682),(1196,1058466322915647630),(1197,103366643867802),(1198,255044362147287244147764895758),(1199,123705595478158),(1200,1855549573910167608),(1201,1630427866859126826),(1202,102816753819802),(1203,436900844592824345),(1204,9150422813659485626426),(1205,16616688732438838669006218255830958086),(1206,9150548930945954291766),(1207,91277847263391892178780174),(1208,2213825487468602064910),(1209,1008923974476701785),(1210,1630361895893024810),(1211,114363102445743),(1212,9298167940976341516444),(1213,11437260581316170539030),(1214,136349642858551),(1215,1117015863091470423),(1216,9150422825756194070571),(1217,12618036867212637823055),(1218,1117015867252736089),(1219,120960977617083),(1220,128108541165735),(1221,1135035755065368651),(1222,7896134288640320413774),(1223,14161281178),(1224,120410617364573),(1225,13208332681418425950255),(1226,8634085116382599127127),(1227,70730646931632093517963406),(1228,11806461176817576706080),(1229,12550865079),(1230,13872496541113814548536),(1231,1058448728581857422),(1232,129207382008015),(1233,255044967790932804960025493521),(1234,846820508149031752095234646038),(1235,8265073678665901080719),(1236,117659958689855),(1237,9298167934925336166493),(1238,1080992019110232231),(1239,11806425144171730042905),(1240,8855446083207178027152),(1241,1058466323049865370),(1242,131953073455153),(1243,13872496536164938219545),(1244,131951059410991),(1245,68917073721256414755258518),(1246,1035946125889749142),(1247,972895730905194646),(1248,1013428127551529110),(1249,8486326530506415726742),(1250,4169401060405654708286),(1251,1026944424931451080),(1252,8412710711340798935190),(1253,114363102478511),(1254,120410617782426),(1255,14698070158),(1256,1080963428250878096),(1257,1026944424662982860),(1258,14362214486),(1259,8412728725738905714838),(1260,3468267135425726201894),(1261,123709890445454),(1262,113813011087535),(1263,1035928531555958934),(1264,1035928531287367830),(1265,3948017612972844769342),(1266,126456119541920),(1267,125908712800351),(1268,963883579619401744),(1269,1080981572138434655),(1270,119311374598343),(1271,106389641527148872540094481),(1272,15101026457),(1273,1058466322915647686),(1274,18112759891526742782501742838389424141),(1275,15235342503),(1276,3468402267056396288026),(1277,279805582297415733729370046486),(1278,247615514018881117783834509318),(1279,127007620407462),(1280,1630361895557636173),(1281,120409141239986),(1282,916185040805901156987932467227),(1283,1040428282691272873),(1284,626467483757186866425871523994),(1285,18112759891526742782501747786997104674),(1286,96218677100583),(1287,29319698112943136233275424),(1288,139103254282336),(1289,15033368672),(1290,9298240006267967594703),(1291,1612347497450889254),(1292,1040449725517127830),(1293,1013413832088191132),(1294,8670996655768945770638),(1295,10847005300604660940839),(1296,84122707042446),(1297,113809722359953),(1298,1135020365459497041),(1299,7600761199081552486428),(1300,113812004118673),(1301,120407261945998),(1302,106389936675054051826204704),(1303,13577312604388730871887),(1304,1085494518957400233),(1305,106389051217824415813804064),(1306,3468267139824309649430),(1307,36573474423075646063656985),(1308,123705394143382),(1309,15975159621249294188566),(1310,1053969320760688806),(1311,13577312604388260962352),(1312,8486470661088258211903),(1313,13208413754460270772294),(1314,1044962122311065769),(1315,1135033563759697991),(1316,12282232989),(1317,614085967264501865862003212471),(1318,1252084812672589830),(1319,9335079442422691332250),(1320,8523422703179806228630),(1321,1855517135095595040),(1322,1612398074985767010),(1323,1121523865061097589),(1324,8707921672962785788108),(1325,12349530267),(1326,100949475365906288218857546),(1327,1135043460975173737),(1328,12987449133546267672608),(1329,827009236169686802115452338255),(1330,12349530272),(1331,1950092727538876448),(1332,846817485871673477529476980806),(1333,12282232986),(1334,1121521666105204940),(1335,76171182131347190535807180),(1336,1058460275534569670),(1337,100616052621465),(1338,14497276114),(1339,127005942538409),(1340,810743601982406702),(1341,127008090284233),(1342,8707921672960638042284),(1343,118761685926041),(1344,203424885522482),(1345,13466573562360965169186),(1346,8265069165717538734161),(1347,11806353090426855424025),(1348,13355924648406880313355),(1349,1116991675178483832),(1350,118761685827735),(1351,14497276102),(1352,1035948325248549014),(1353,76471531802160004332847150),(1354,3367548648892281095422663763606074239930875910),(1355,125908511481958),(1356,972895730301067417),(1357,12322848430735546228806),(1358,8296332500252484433236495423520791),(1359,122105972343534686665277474),(1360,1121523315976511686),(1361,120960977207450),(1362,522471439153643582),(1363,102816619479190),(1364,118210050842790),(1365,138554908508349),(1366,113811803005103),(1367,8412701700842472407194),(1368,113809990828177),(1369,9298240006267967594698),(1370,1135011021960085660),(1371,1044962122311327951),(1372,13355924648408021327914),(1373,968374537145204799),(1374,113810192154769),(1375,120960977592525),(1376,1058442681200779430),(1377,1040432681274695830),(1378,1121496924475826326),(1379,103366643630222),(1380,9150634513636217192623),(1381,128655344099497),(1382,8634112156677162000526),(1383,113811735830682),(1384,6789226075725204103318),(1385,103366643826839),(1386,968375087236792473),(1387,1630414672719790122),(1388,124806650757288),(1389,69823878640316744065187990),(1390,13872496542763753201720),(1391,846779546229620893),(1392,2292159898610742275262896285294626),(1393,12618117932005862875158),(1394,6774904233074746505169469876854798),(1395,120410617364555),(1396,118209849516210),(1397,120406858768467),(1398,1040449723772100783),(1399,69823878815958778800079017),(1400,1139513522210095258),(1401,3468343710914586329102),(1402,10201325592),(1403,118761685925911),(1404,1008905284121591904),(1405,1035926881885814886),(1406,1630414672786972714),(1407,8264983619319548870680),(1408,11806425148020893278240),(1409,14497276083),(1410,614082943473722342853935857712),(1411,11806461196059500052505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518804,get4 s2518804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c32384650799 0x14bc41983550d56 0x14e428d81b90f8e 0x157c1d383a3073a) (w 0x22344a3867b0ac6 0x12ec3ef87b30b5e 0x16d43ee80070fca 0x13444843cd8fd6)) (q (w 0x3fc08886f90a37 0x157c1d18a0a8c8f 0xf3458246ab8ac6 0x2c163f489d509ee) (w 0x217400385b50fd5 0x2792585c6391613 0xb6c4798b0d81fe 0x2c1426b8b0b05ae))) (q (q (w 0x9b44a28718960b 0x3da585c25711e6 0x2c12587c0c90caa 0x1fa44ea84f7079a) (w 0x17ec3238a66960b 0x1fac2da80070fba 0xe8c1ae84a69623 0x2c4e21284290c9a)) (q (w 0x15f41d383a30c99 0x2134589885b10ce 0x22343718947118e 0x16d400387dd0b5e) (w 0x99c16a85cb0fd6 0x1d543ef87b31622 0x2c140f5876b0fd2 0x89c2e642d593aa)))) (q (q (q (w 0x21342cc85951626 0x22343718947118e 0x16d400387dd0b5e 0xb5416982cf0fd6) (w 0x13dc3aa87df0f66 0x2c140fa81f10fd2 0x169448542d593aa 0x192a42dc19f0a62)) (q (w 0x242a582c4250852 0x67c29883fd0392 0x2c44165876a9623 0x2c4e163879d0aa6) (w 0xb2c42dc85b0ed5 0xb54163879d1626 0xb5625d87e513aa 0x7741c8818315f9))) (q (q (w 0x12842cc4afd80a2 0x14ec5824b1385ba 0x16bc4a3855d10ce 0x42458787388a77) (w 0xb5c16e82a701fe 0x1c6407f8912960b 0xb5258acb0705b2 0x16c43f542d5897a)) (q (w 0x2bf216ac2d5162f 0x2b0a57ec7c7072e 0x2c660ac80c5818a 0x1e12519c4291465) (w 0x244c38c4b1b9492 0x1ce258ec0ff021e 0x2b2c0ed4b1b9636 0x42458d4acb8a2e))))) (q (q (q (q (w 0x2c7e12f8b1b81fe 0x56428b812f15dd 0x6bc57e84a695df 0x744005815095fb) (w 0x14344904151839e 0x145c0c080c49643 0x12ec062c8b502b2 0x16c42d982d50fc6)) (q (w 0x654095814e9647 0x25ec107862f001e 0x1e140e5886b0c42 0x1fac2d88b2311e6) (w 0x12fc34986110c0e 0x23cc16e863905aa 0x1f7432385b11646 0x18ba095c7eb0b6a))) (q (q (w 0x58c28b8195827a 0x4ac15582a90b9a 0x1f7c16e86390c42 0x16cc3f184bb0eaa) (w 0x1e142da87dd0c8e 0x1fac2d88b2311e6 0x4ae16a84bf0d26 0x90c308c00f029d)) (q (w 0xb6431c8621115a 0x7d42e582a90412 0x12fc34986070256 0x1f9c16a87550fbe) (w 0x191c0e587e90b66 0x23cc3c285b50fba 0x4ae3f585b11646 0x17440f181951595)))) (q (q (q (w 0x4ac28c86e30dd2 0x191c591878511e6 0x1c16a87e30976 0x1fa42d985b50fba) (w 0x4ae3ce87eb0b62 0x18e416d8b1f05ad 0x1fa42da87dd1612 0x4ac3b581eb0b62)) (q (w 0x6563f585b30fce 0xaa42e685030799 0x12fc34981950556 0x1fa416a87550fbe) (w 0x1dac0f5879d0b62 0x1fac2d987e70256 0x2c4c12788f2832b 0x145c27a81810ac6))) (q (q (w 0x23bc0e7813d09da 0x17ec31c86b10d9e 0x7ac0ca818d10ba 0x12ec3ce812b0ed6) (w 0x1f7400382d50fc6 0x1fa42d987e70b6a 0x2c12095c7eb0b62 0x2c2431c81959616)) (q (w 0x1f7409585b10fd2 0x216a104c7eb0b6a 0x12ec3f2820903d6 0x4ac3f585b30fce) (w 0x10942be8592879b 0x180430846078d56 0x15bc2e388ad0486 0x7ac0f88595044e)))))) (q (q (q (q (q (w 0x6ec456456f83ea 0x219c09e8361084a 0x156c2768afd0a46 0x15bc27a85010aae) (w 0x17ec2d786270d4e 0x1c3aa87df0f66 0x7d40f883cd163a 0x60c36786830f0a)) (q (w 0x18e458a82a71216 0x2bbc47987e91612 0x1f8425d82d50fc6 0x1f740fb86f90b62) (w 0x1dac09581e30b6a 0x16cc3f3820903d6 0x5dc28b412b8fd6 0x167412741bb89da))) (q (q (w 0xb2c3b588b502b2 0xb543f184bb1352 0x2bbc3b542098256 0x12ec3f089a90596) (w 0xb1c3ce82d50fc6 0xf362a982090256 0x15ac2b48ac9112d 0xb2c3b588b502b2)) (q (w 0x8241e687e71352 0x12ec16a87e30256 0x82612b824e8257 0x5462e3860102a1) (w 0x144499852d0721 0xb561cb83ab0df2 0x1f1a1e6c0950e31 0x2b5a16ac39d05aa)))) (q (q (q (w 0x17a42e345018306 0xaac007813f0122 0x25ec3178575044e 0x1dac12f820f05ae) (w 0x1f7c323810f1636 0x2192048c12b0eaa 0x16443258aa507ba 0x9ac303812d0b1a)) (q (w 0xe8c1d382230556 0x24445282db05ba 0x17ec37086270d7e 0x4ac3aa87df0f66) (w 0x2c2436786b10c72 0x1fa42da87dd000e 0x1e72048c7eb0b62 0x1f743f48091032a))) (q (q (w 0x18e43f585b50b62 0x13407c40919612 0x290c50f84de832b 0x18c3e343dd89ee) (w 0x290c26f82fd027a 0x53a031c4f70256 0xaa400785c70c02 0x190431382d90c5e)) (q (w 0x53e10785fb146a 0x2c5c062878511e6 0x1f7432384d70aa6 0x1fac2da80070ed6) (w 0x2440f881eb03ea 0x14fa2adc7df0eaa 0x15a6212853f86d6 0xe7451781af10ce))))) (q (q (q (q (w 0x4f40ef80510f8e 0x1ac443784df00c6 0x1ecc42e85af0d06 0x7c40f1812b0fbe) (w 0x191c00381f70df2 0x1dac3f585b50fba 0x1fa427b809103d6 0x15a4253456f962e)) (q (w 0x231c03185990aba 0x18fc420884d128e 0x1ecc31c863b0c7a 0x1f8a2aec4f70fbe) (w 0x156e2ad85698ade 0x1f1c32683610b0d 0xe402884250852 0x172c0ef8867122a))) (q (q (w 0x1e14154815905aa 0x1f7c3d9814f05b2 0x7d40f881e30eaa 0x1dac32381f70df2) (w 0x190426b809103d6 0xb562d7865f0bf6 0x23cc13683cd1585 0x7ac3b582d504ae)) (q (w 0xc1a16ac7e90122 0xb542b44307873a 0x1c58b87e50ab6 0xb563f585b50fba) (w 0x1f8c479855d1629 0x1f1c0aa8153073a 0xafc15d8051120a 0x242c0ed81dd054e)))) (q (q (q (w 0x191c16a879d033e 0x1fac2da80070fba 0x7c40f18b170fd2 0x7dc37c81eb0ed6) (w 0xc5216ac7e50122 0x77c30584f300a2 0x1924183853a879b 0xf7426f80130c0a)) (q (w 0x191c4378a4300c6 0x16d400387dd0b5e 0x4ac3ef87b30fd6 0x7dc37c81f503c6) (w 0x1f8c27b823905aa 0x2440f5876b018a 0xc1e58b87e90aa6 0x1c3ee8647029d))) (q (q (w 0x1d543ef87eb0b6a 0x7ac3b581f503e2 0xc1c47987850122 0xe8c29d414f962e) (w 0x15f42e5812d0c9a 0x18c2ca82a907bb 0x1904437884d05b2 0x17ec2d786e30c8e)) (q (w 0x1fac2da80070fba 0x1f7c3d9814f09ee 0x7d40f881e30eaa 0x7dc37c81eb0ed6) (w 0x23cc3f482d50122 0x24520a7cb17060e 0x1f6c2ac853b88d2 0x33406c85210e72))))))) (q (q (q (q (q (q (w 0x81c48582a10306 0x1a9c58a88ad054e 0x17ec2d786410c4e 0x1e143f482d50256) (w 0x1e7458b830711e6 0x1be41e6813d029e 0x191c00381e303ee 0x1dac3f585b50fba)) (q (w 0xf72066c09103d6 0x213403185950afe 0x1ecc2d786e310de 0x7c40f187550fbe) (w 0xb540fb86f903ea 0x1f8c27b830711e6 0x1c58b87e9019a 0x1fac2da87dd0c8e))) (q (q (w 0x130c04881eb0ed6 0x1482031c2d50a32 0x18c4ea40918d4e 0xa94280845e80c7) (w 0x4ae04f8aa6819b 0x864152414f82b2 0x9540ec86a285ab 0xb1c3ce8565013e)) (q (w 0x18c165876b1352 0xb1c3ce89a90432 0x554288406380c6 0xf3630f85fa860f) (w 0x17d21eec1f709dd 0x11cc55f44ef8126 0x14461d18ae08a03 0x160a2acc469127d)))) (q (q (q (w 0x18042e3455b87be 0x159616389268abb 0xe42158c2b10b8d 0x21822b4c83f1362) (w 0xb1c29d456f841e 0x138c19085088a77 0x4fc120432189be 0x634315426184c2)) (q (w 0x18e416b4509858e 0x15d42ad85788b07 0x17f436584bf0ab7 0x15d22c8c5c70b9a) (w 0x1a4409684bf0afe 0x16760c281ce8b2b 0xba61748675085d 0x71e0de81c70a69))) (q (q (w 0x15e2217c18d0521 0x60452245e9897a 0x17f654185408beb 0x22721c7c33f071d) (w 0x7647782c7003a 0x12f437086a50a49 0x18160a9824e8c03 0x246a303c2c710b9)) (q (w 0x97c398461f8132 0x18f60f489988c57 0xa8415281bf0589 0xb7c1718406858b) (w 0x105c1d2864c8c8f 0x7cc16e46498836 0xada33ac25b03e7 0xbfc4c942b78c6a))))) (q (q (q (q (w 0x106c1cd89408c6b 0x289451642fb85f6 0xe7438246ab9062 0x1f22365c8e30dee) (w 0x7ec0ee46f9873e 0x1c423c2c1990eab 0x1c3a1b6c97d06da 0x54c0ef485b8596)) (q (w 0x7ac42348e383fe 0x21fe43f856291e7 0x249e15f82bb15f1 0x1d1a476c14711d9) (w 0x11b42f3493f83d6 0x1bc24d4c41b082e 0x28fa4d8c70704be 0xb2c3b749d583d6))) (q (q (w 0x11b4235864c943f 0x13342648592945b 0x28b408f82d88b27 0x4f412b8252823f) (w 0x192251fc1d305ba 0xd7c22846498b9a 0x119c37089150cf2 0x114623385e686bf)) (q (w 0x7524c0c9811051 0x7ac37446178c2e 0x2a0e0c281d0948b 0x2afe08481110dd9) (w 0x2b2612f841d0b31 0x1f5a315c62b0e91 0x2a2a565c78304be 0x219a242c48504be)))) (q (q (q (w 0x1cda56bc41b0736 0xf3c2bc4aef8212 0x4244a44afd841e 0x204c3e085e6960b) (w 0x3042e445e78eba 0x6f60de813a8183 0x1eb2584c147142d 0x2c2e3d387ab15ba)) (q (w 0x2c4e3d6818d1051 0x2c563d5818d104d 0x1c9a46ac8d50f55 0x205409d4b17821e) (w 0x2c7617f88209637 0x2c7e38b842d0fad 0x1eb2591c39d10cd 0x10b43754b25885a))) (q (q (w 0x2ca637f813a964f 0x41c385810d0dd9 0x1cac2168830820f 0x2c9659287129657) (w 0x1faa596ca250951 0x2cb2597c72b083e 0xe744244b2d9656 0x126425284a7163e)) (q (w 0x2cce20f87229663 0x1cda59ac93110c9 0x1d1a59bc7170206 0x2cdc4e287270206) (w 0x2cde06482a28207 0x21e259ac4991669 0xc4c54b831f14f6 0xc4c208431f89ae)))))) (q (q (q (q (q (w 0x258642e896094f7 0x103c209832f088d 0x2ce627b8960888f 0x1e9c3d580db0de5) (w 0x69c3cf40db8f5a 0x85604a8214834f 0x21fa59dc3550695 0x1d0409d487f89ee)) (q (w 0x2ace1a98ab2967b 0x2cfe393841f0fcd 0x2d0637683ab0e8d 0x1e724cac9950fc9) (w 0x21925a1c713083e 0x36c38941038206 0x3ec4a6805481b7 0x1f5a5a2c0a501ee))) (q (q (w 0xd6a5a3c7070086 0x29455d435b86e2 0xa4e163829286e3 0xa4214ac2c70529) (w 0xb1c44e4291858e 0x12ae24b84aa913b 0x156218bc495062d 0x44c277448d891a)) (q (w 0x15660378ad289df 0xa0a248c4911465 0xb2433a42838596 0x28ce0528a408ceb) (w 0xc2a115c22f0455 0x4940c9422f8992 0xc2e265853e8327 0x23b229fc2cb0c79)))) (q (q (q (w 0xb34522463d859a 0x17f626585fc91db 0x2b9214bc2c7052d 0xb2437444938926) (w 0x25ae093896a8dd3 0x25221e6c2c70799 0x12545794949858e 0x123e24786aa9483)) (q (w 0x25ea002c1250009 0xb2c44446ab858e 0x98616682609113 0x2aca217c2c7085d) (w 0xe7c255497b8a86 0x5e1768016948b 0x2ace16f86890f65 0x1bb255dc3290fed))) (q (q (w 0xfda569c6fb08d2 0x175c1494ae589ee 0x2c540f6870295e7 0x25a43ce4b49831a) (w 0x2d2e05f874a92d3 0x1fca5a6ca5f12c1 0xe842554b4f85fe 0x208c5a387d716a3)) (q (w 0x191c3d94b478e0e 0x2d4e0e483fc8c8f 0x2d563f284230e49 0x1e825a6cb4d105d) (w 0x1eac3d386f315ca 0x10743d04ae5858e 0x108c391479d8f3a 0x10743f54b578fc6))))) (q (q (q (q (w 0x1b443d04b599012 0x4c32846d18f5a 0x8641b844df89be 0x2d6e101873c8ca3) (w 0x2d760ee81830529 0x1fe25afc8ef1139 0x2be255dc7f31576 0x2d864828a8b083a)) (q (w 0x20b43f3841d1009 0x2d963ce87ac96c7 0x2d9e17c813d1275 0x24725b4c21915d1) (w 0x9b40bf4b6b8146 0x5fe42d84990596 0x1c4a5b6c1eb039d 0x4545354b6f821e))) (q (q (w 0x2dce24c85bc96e3 0x1de25bac6331335 0x1aec5534b778596 0x244a35dc095128a) (w 0x1345104b798232 0x2dee03b82549443 0x2b9637981f715c9 0x270e10c89c3154d)) (q (w 0x1da4027809f0d45 0x9b40bf8859073a 0xb2c3ba885b021e 0x20d41fb86ee82ff) (w 0x5fc5bc86ef0222 0x5fe165877509ee 0x5fc21686bb10b5 0xfde4208a5482ff)))) (q (q (q (w 0xb04377c04d0241 0x34c15080fd01ee 0x12643bac219013e 0x2dd44c2483596ea) (w 0x5fa52ac6510932 0x69a0bfcb73106a 0x6944928959018e 0x77c0f081fb013e)) (q (w 0x25dc17c8869027a 0x1341cb839d0f36 0x9b406d86d110b2 0x1e9c27b84990e26) (w 0x288457240db858e 0x228424c80db0132 0xcf206dc2c702fe 0x10545928b650c66))) (q (q (w 0x1cca0fdc2c70932 0x2dbc0848a73018e 0x5fc0fd80db01fe 0x2dd43ba40db858e) (w 0x36c3d582cb0ef2 0x36e5b98499058e 0xa9c4b880390d71 0x86415282a10306)) (q (w 0x34c06d808303d6 0xc3446982f682ff 0xcf61608b0e83f7 0x3fc084810f0e16) (w 0x25c20bfcb7302fe 0xa941508183054e 0x5fe35d817e8da3 0x11723bac2c112b5)))))))) (q (q (q (q (q (q (q (w 0x118c44588358d16 0x184c16d40218042 0x8435d87268c27 0x36c4ad82a70582) (w 0x86069817f16e6 0x282a0bfc93911e5 0x20ec13582670996 0x22241e083a31072)) (q (w 0x18e435888a50d2e 0x7ac42e86e311e6 0x15f443943c189ee 0x21fc1d383c1084a) (w 0x15f604183c183d6 0x7ac5b8886d0be5 0x20c010857d02fe 0x3fc535457d81b6))) (q (q (w 0x18a2bec57d0be7 0x1aee20a841d081e 0xe9c3258a9f1111 0x18e415582a908ca) (w 0x23cc432886706be 0x202c3de875b10ba 0x21a604183c10f4e 0x21a43f980cf02fd)) (q (w 0xf0403680750d76 0x20c010857d0176 0xa0a0bfcb0d01b6 0x44c382872704da) (w 0x1c9a1e0ca6b16e2 0x2c1458389b90232 0x29ac1e08747055a 0xf063d5885d0c72)))) (q (q (q (w 0x219406a80c71115 0x15f603680750d76 0x8406d80830782 0x29243a3402182fe) (w 0x841e0c0ff0212 0x6e4194402182fe 0x19342e585cd108e 0x21cc135826707ce)) (q (w 0x13dc41c883b1672 0x164c37186970d62 0xe8c1d3885d0d9e 0x2b420bfc86710ca) (w 0xafc16c813b04ae 0x256c04a8af1054e 0x25638c87e10432 0xa9c16c825716d1))) (q (q (w 0x1074216809512b6 0x25642e863902fe 0x18e40f883a7023d 0x2174423886710ca) (w 0x1f8c13a8ad4823f 0x58c08f841d108a 0xb0415f813b0e86 0x8644ad8af1054e)) (q (w 0x1d6c3de880b101a 0x2dea04ac499012a 0x28c35d841116ce 0x5fc20a841d00c6) (w 0x24920b1c6e30d2e 0xe4c17c84050112 0xe5c43687d100a2 0x22344338b230cde))))) (q (q (q (q (w 0x24943e8417f80c6 0x5fe0bf80a31646 0x7dc15380310e01 0xb7416c8afb0e86) (w 0x19ec12b8271091a 0x54c57487f30c72 0x1dc1ec885d111a 0x1aec5bd83c700d6)) (q (w 0x10744228063013a 0x2540b187a702fe 0x8406d8b730932 0x2560cf82d48063) (w 0x188c1c9868314c1 0xcfc334845305f2 0x34c018417f8b82 0x14449a817e85ab))) (q (q (w 0x219c591886d0fa2 0x1b435d80bb0fe6 0x58c3f1803100ea 0x47a0bfc0db0042) (w 0x1d0c49c8b0503ea 0x1b435d817f019e 0x1ef43ad803100ea 0x36c0b187a71016)) (q (w 0x95c19a40cf85aa 0x1d435d80cf15d2 0xc406d807300da 0x33e240845c8063) (w 0xc208fcb7b0d75 0xcec05941638be6 0x13408380b3816a 0x292412680fb02a6)))) (q (q (q (w 0x95c039806d00ce 0x58c07f841d1672 0x19e06d80210062 0x3ec03a80531379) (w 0x1d0a05ac063013e 0x2d403381091492 0x84018816301fe 0x10545318b6280cf)) (q (w 0x1b2c44688670cc2 0x3f4492804d0faa 0x8406d8499013e 0x175c5ae402180ce) (w 0x36c2be8020816b 0xaac27e402180ce 0x9b458380df12c2 0x8206dc85d0c72))) (q (q (w 0x23ca010c0670782 0x20b43bd82cb0d36 0x13ec27c845080cf 0x27bc2b1891507c2) (w 0x217435886830756 0x41c5b88706820f 0xaac40b87c30ebe 0x2c143a488f30552)) (q (w 0x1dec0f582cb0f5a 0x20a44c08600820f 0x1fa452e87d706aa 0x116422e833f07b2) (w 0x20c408387f90902 0x223458286610e92 0x1eb43bd81eb0596 0x84411882d00ce)))))) (q (q (q (q (q (w 0xe402683c880cf 0x249407e89850fae 0x266c04f87e90c66 0x266a083c4990ca2) (w 0x256c15382d904ae 0x208c083885d0c72 0x2b82083c0670042 0x21841d383db043a)) (q (w 0x123416c886506be 0x11a458280bf0a76 0x19ec42e8639055a 0x19a0b1c2c7111a) (w 0x24203417f959e 0x6bc20b844b13fa 0x2b5c17f84ab14ba 0x5fc3eb839d1646))) (q (q (w 0x1fa440b875f0ff2 0x19bc330885d0d06 0x41c3d682c7111a 0x876010882d1046) (w 0x12ac4c280390e99 0x5fc3eb839d1646 0x1fa44468661043a 0xb1c41688230932)) (q (w 0x5fe01081070f5a 0xe74591841514c5 0x22343308acf0fae 0x1eb4163817f0146) (w 0x844168067020e 0x1d22083c0d300cf 0x1f0c3af8163018e 0x20b43fc87ad102e)))) (q (q (q (w 0x354010810700ce 0x29243a4406780ce 0x8403380ff0212 0x19e0898a728043) (w 0x41e16586d70505 0x49e09381290af1 0x270a0bfc5b30ff5 0x15fc108421d813e)) (q (w 0x10045528579063a 0x1fac41284bd079e 0x164c23284671056 0x19bc43288671566) (w 0x1b8c360884d111a 0xf3c2f4421196b2 0x1345ba812085ab 0x126404f80f701fa))) (q (q (w 0x291c01c85d88677 0x2b3c07e87090fb2 0xcec3f5809f16e2 0x1dd419d43c194aa) (w 0xcee328821d0782 0xa1c2d984990421 0x8404a833b0472 0x6cc16c4211843a)) (q (w 0x119c3e2865b05ba 0x21944b088630c72 0x1a6c16c421d90ba 0x8445b482570dae) (w 0x5fc01042118676 0x7ca108c21102ff 0x1a2c35d41f384d6 0xe4541433b814a))))) (q (q (q (q (w 0x193432583d10b9a 0x291c133826b0726 0x1a2410e82f9063a 0x206c3d787610f8a) (w 0x23bc2328467072e 0x17ec43288670cde 0x24c210ec41d111a 0x36c395849900ce)) (q (w 0x119423387af0ec2 0x36e41287c510ca 0xcec03143c19142 0x227c45085b3043a) (w 0x8410885b30782 0xcee16387ae843b 0x1a240448925148d 0xcec446866f047a))) (q (q (w 0x8742d98063083a 0x36a1e0c2110042 0x2b3c51940db8676 0x36c2d980208793) (w 0x15142b640db8422 0x9c43d486c903fa 0x2c941e4887d10e2 0xf2617c87a50f4e)) (q (w 0x6cc145835f09f9 0x15dc10682dd05b2 0x138c2c5812905ca 0x217431c842509c2) (w 0xb1c37186c10d2e 0x105420882f9104a 0xf242d982570146 0x2ba409e81530a2a)))) (q (q (q (w 0xf1c1ea807716f6 0x36c20a86bb0822 0x87410883c10146 0x54c0ed40db8042) (w 0x36c0bf41b38402 0x18cc0b9828481b7 0x8644cd825512ca 0x291c200417f813e)) (q (w 0x332108c7eb041b 0x86425e84630d4a 0x209441588650dc2 0x1df2066c0db02fe) (w 0xd54106417f8596 0x19bc22e845f078e 0x1fac432888d08c6 0x36c066809502fe))) (q (q (w 0x18320bfc651019b 0x36c0bf886508c6 0x2dac5ac40cd819a 0x33420a80db0932) (w 0x18a066c0210b66 0x5fe20a841d16d6 0x62416c826b0bf9 0x149428f857f0512)) (q (w 0xf1c19f8aa50af2 0x118c1b2845d08be 0x12f431c86c10d4a 0x1b8c370886510ce) (w 0x1d843d7882b10ba 0x8362a9833b104a 0xf1c1aa83d90421 0x19bc231845d08be))))))) (q (q (q (q (q (q (w 0x83419d888d10ca 0x5fc01080db019a 0x33601085b301b6 0x36e1978333016d) (w 0x2cd20bfc0d30199 0x3340bf833b018e 0x83612b8ae882ff 0x5fc03680750d75)) (q (w 0x33606680d5019a 0x3320bfc6f90df5 0x1baa066c0210b66 0x332108c111021e) (w 0x27c4f0421d8be6 0x13455f432f843a 0x3fc03680c701f6 0x33619780cd043a))) (q (q (w 0x8410ec5b31061 0x21dc1494333819a 0xd7e31f863105b2 0x10ba1b2c11701f5) (w 0x18e412a886b040e 0x16b430982db027a 0x2abc4f943c1831a 0xab41e043c986aa)) (q (w 0xf4645882948783 0xf6e418817b0e55 0x11463ec84950ff5 0x1d22217c937085d) (w 0xf063d688290782 0xa064e082811375 0x237224ac4bd1485 0xdcc22c44fd81aa)))) (q (q (q (w 0x5ee0bd871686e7 0x20d228ac0a51521 0x24aa29dc0d5159e 0x1c29d8577895e) (w 0x1f440bd87d68a77 0x27a40fb87eb092e 0x24ac07f811b023a 0x14ec4f58149000e)) (q (w 0x1c2dc853b0a2a 0x277a29dc1a302f7 0x29456786d31606 0x12d40a986da8afb) (w 0x1cc20789df04aa 0x294003857d00ea 0xf061e0877a8afb 0x114229dc57d0a75))) (q (q (w 0x17a6003857d8b6a 0x13dc270867d1339 0x18ec42686391082 0x5ec29d85e88bfb) (w 0x1c3a0bdc0070b76 0x215442681d3136e 0xb7427a86390c76 0x95c27583c1027a)) (q (w 0xe2c36684c304aa 0xd5403b83750072 0x46c08b811d136a 0x116444c80fd01fe) (w 0x27c06a892b159e 0x1c2d685b900c6 0xf0600385bb02f6 0x68c1e08577000d))))) (q (q (q (q (w 0x18c24b87d88347 0x125e00385b50783 0x16ec43c41a38346 0x10e44e98a710986) (w 0x2a5c189861d0876 0x68c0bd84d7000e 0x14ee1ec89868877 0x157a2bbc35308b1)) (q (w 0x1b4c5b5460d83d6 0x184e06a80a5000e 0x1c21d857d0346 0x188e03a80f68877) (w 0x12dc0034631881e 0x2d140ac88a68c77 0x1c21984b3077e 0xefe4f3817b0876))) (q (q (w 0x103c31184b70875 0x1c0528613077e 0x2a5c18989d6877f 0x1c05283bf075a) (w 0x5ee21d817b09ae 0x68a1dfc5f514ed 0x51c474417b82f6 0x20744e941a384be)) (q (w 0x12ce1a889d28877 0x1baa309c81d05ed 0x12d4494465b820a 0x15f6003857d000e) (w 0x184a076c0ed08b9 0x103a239c47308e2 0x12e4076c3d901da 0x1c239857d000e)))) (q (q (q (w 0x26c51044738292 0x26c3118a7e8afb 0xf0423985e88c27 0x1c5a239c0070b6a) (w 0x13f417b46238846 0x40408586ec8cd3 0x68c04485fc8d37 0x24940698acc8347)) (q (w 0x5ec02989770812 0x26e40d188888bfb 0x5ec00f85bb028e 0xfdc31c41a3800e) (w 0x1df425e885112ee 0x13dc0d1872b0e12 0x16d42dd882f104a 0x1c2da882b000e))) (q (q (w 0x25f430e88310347 0x3fc08d811d096a 0x5ec00f85b508e6 0x253436943f7800e) (w 0x68a364c0070142 0x5ec00f825f0d36 0x3e41ad83908347 0x13c0d1883086b7)) (q (w 0x2a43098af506b6 0xc7c1fb85b50972 0x130c00385bb08e6 0x68e32d870a8153) (w 0x16d42cc8a5f105d 0x1c9a32dc0070b76 0x1c2236bc7050216 0x1b5c39586db90a2)))))) (q (q (q (q (q (w 0x16d42d689b505ba 0x21ea37cc0070b76 0x1c21980fb0812 0x1b5432086f88867) (w 0x130c2dd831f0cb6 0x1c0bd801f12fa 0x1dec085895c8df3 0x1be439487071046)) (q (w 0x25f42198039009e 0x2a420a843d0bfa 0x16ec23984c3063e 0xfdc003817b003e) (w 0x2a600385b5103a 0x102402f8777006d 0x10f408e804f0726 0x284140405f800e))) (q (q (w 0x1c4e583510503 0x3fc368877c87ef 0x12e458180d3136a 0xd2c23f8039009e) (w 0x16ec2da83510722 0x102630e84c1000e 0x1024140c281000d 0x16d440e83f787ee)) (q (w 0x14cc1a54409800e 0x12d425989cb0982 0x11cc05484090d92 0x1904428434b800e) (w 0x17c4ce86ff0daa 0x20643908a97102a 0x25f41a5813705e6 0x7c2048415087a)))) (q (q (q (w 0x5ec00380a90b76 0x3bc1c8405f88e6 0x140433440a988be 0xbc2398007138e) (w 0x243202fc05f00c6 0x207402f40ef93b6 0x1b6202fc0070b6a 0x18c21c830d07ee)) (q (w 0x17c17782eb000e 0x3b2177c5e9005e 0x17c21c82ef095e 0x3b61778929000e) (w 0xd2e00385b50782 0x209441781f707b5 0x47408d80ff0e12 0x25dc0ad43db800e))) (q (q (w 0xd2c02f817b061e 0xd5426183db07ef 0x16ec03184af0152 0x3b41a582ef0b6a) (w 0x199417740a9800e 0x27cc26143db8152 0xbbc02f830f07ee 0x1b6c41743f78696)) (q (w 0x1b541ad8641009e 0xfdc260865b14de 0x17c17580630846 0xe1405480ed0696) (w 0xda43bd405f85de 0x35c07c803900a6 0x22c0b081010f5a 0x1fa43ca882d0e92))))) (q (q (q (q (w 0xd2c0bd836d00be 0x11dc1c280a901da 0x17e57a82ef000e 0xbbc02f80d51545) (w 0x17e0a483db0152 0x17a054c3dd0e05 0x12b402fc0070b72 0x52621e861281db)) (q (w 0x16b40fb8a5f0ba5 0x29c1b6805f072e 0xeec384810b02f6 0x17a41dc84c3063e) (w 0xa020b0c05f000e 0xee41d68161102a 0x58602f80070bd2 0x17c00383ad0875))) (q (q (w 0x1c08d872a85df 0x17c1d682808697 0x2e2140c0070bd2 0x1c8413f801b0136) (w 0xd2c14081390266 0xeec0bd82ef02c2 0x17a402f80070766 0xbc03180070b6a)) (q (w 0x17a05cc0070b72 0x24a405c41618c76 0x23820b0c49702c2 0x1c02f881d09fa) (w 0x16d407680b902c2 0x12dc49440b9800e 0x11441e0805f000e 0x12dc050838881db)))) (q (q (q (w 0x18c02f80070962 0x1162017c0ed005e 0xd5453784cf138e 0xee41d680b9005e) (w 0x17c00380ed0766 0x17e08d8664805f 0xba05cc2e50d39 0x68a003c0070b6a)) (q (w 0x1c42e402f8d36 0x5865a587fa81db 0x1bf20bdc10f0e49 0x68e108871d0216) (w 0x84600381470c2d 0x200a13fc4f707b9 0x41437d417b82f6 0xbbe084873a8503))) (q (q (w 0x1d1a1a5c1eb05ad 0x219457789c50212 0xdb416e435b800e 0xe161ce8b1686d3) (w 0x25521c4c2cb1601 0xe7441343ad8192 0x1c1c183810686 0xb64153890a8773)) (q (w 0x20840a387928777 0xf6e57787ca8783 0x3f21fbc00713f1 0x1002204c0f70dde) (w 0x1c2544401800e 0x10e600384a48867 0x113221dc007089d 0x1c253444d800e))))))))) (q (q (q (q (q (q (q (q (w 0x114600384a2889f 0x101a202c0070809 0x1c2014407800e 0x114e00384528807) (w 0xdfa239c0071149 0x1c1c0437f800e 0xdf6003837c8703 0x21921c1c0070705)) (q (w 0x1c48b447f800e 0x128e00389ee892f 0x28d2252c00710b1 0x1c51b44a7800e) (w 0x12b600388628953 0x1b8a257c0070bf5 0x1c37044b1800e 0x12de003888c8967))) (q (q (w 0x2a7225cc0070b5d 0x1c14b4501800e 0x1060038040852f 0x298a2d6c0071535) (w 0x1c53445af800e 0xd36003834c8ba7 0x20a2f4c0070c0d 0x1c1844083800e)) (q (w 0x17ee00388668613 0x2a922fec00710e1 0x1c4b34607800e 0x185e00389488c27) (w 0x227a31dc0071229 0x1c430465b800e 0x1a6e00386e88cd3 0x211a284c0070a11)))) (q (q (q (w 0x1c300469d800e 0x1b2600389d88c03 0xf3231ec0070c79 0x1c59843cd800e) (w 0x1b560038b048da3 0x23ca36cc00711d9 0x1c2b746db800e 0x1b860038b4c8adf)) (q (w 0x2692371c0071671 0x1c59646e9800e 0x1be600389608ddf 0x191a081c0070205) (w 0x1c1974647800e 0x33600380cc865f 0x82083c007020d 0x1c0184021800e))) (q (q (w 0x1dd60038b228063 0x21fa19ac0070669 0x1c0b14777800e 0x1e003833282c7) (w 0xe402181dd0105 0x20d633784048667 0x1f9241cc98903b5 0x1932249c3430926)) (q (w 0x10ca3f2c4270856 0x2c6404148419192 0x211e1c482d904ae 0x1ac4227836b0ac1) (w 0x113a1d1c3a30d06 0x16a428c39908ce 0x8b41f6405b8756 0x8b62d88251081e))))) (q (q (q (q (w 0x2b7a19cc3390a25 0x59c0e743ed8432 0x73e1ec8a1882cf 0x26f2289c92d089d) (w 0x210414148598d16 0x217608a80f69083 0x63441948618192 0x5b60b6822e9067)) (q (w 0x28fa0b3c16702a1 0x1682117c64111de 0x26b4129422d845a 0x9e4208822d0662) (w 0xaa416b43318886 0x62c2e4812d04b2 0x74409f8145030a 0xb2432088ef03a6))) (q (q (w 0x12dc463845085af 0xddc29a4863883a 0x160e076858286ef 0x1612432c1830539) (w 0x1b6a2c2c5ab0b62 0x63414b46db8596 0x10cc496838090cf 0x269c07b4869873a)) (q (w 0x45c2a3486b81fa 0x21b64a983948a8f 0x21c606c807112ad 0x1a0a1f6c2bd07d9) (w 0x67c42546bd8d7a 0x21ee13b825090e7 0x145a43ec15909e5 0x21fe27681770ad6)))) (q (q (q (w 0x151629885450c29 0x114a1fbc3cf07ed 0x9ec09d4615879e 0x83c3d5427b84fa) (w 0x22361e7840684fb 0x173244fc0230b7d 0x3b452948a583de 0x10ee1e7843a9163)) (q (w 0x13f617b88f709f9 0x23763d086810e79 0x12c242bc8570105 0x3b435848e98d82) (w 0xf3c18448ed8ac6 0x24360fb856091e7 0x12e445889471145 0x21416182369147))) (q (q (w 0x8de0fb869a810b 0x22c2161c19b0ea9 0x124c1bf475583d6 0x173e2e784b28927) (w 0x299c2574915879e 0x24b635384b8922f 0x27d249ac15f03b5 0x1640b7832b07c2)) (q (w 0x128c30d8561089e 0x178c1d583a300b6 0x21543588619118e 0x11f202cc1ed03a6) (w 0x22041c88393069e 0x5be1ce843280b7 0x14120f6c04d03bd 0x8ec190416b82d6)))))) (q (q (q (q (q (w 0xc8633084b68477 0xcae15e82b90275 0x1e441e7834308a5 0x1a721a7c7870f06) (w 0x2d2446a447d81fe 0x1932282c1d303aa 0x194a30cc4170836 0x1bc2ff461b8642)) (q (w 0x414156869c8ca7 0x20d641a84b690ab 0xe961d283a9120d 0x201246ac4bd1041) (w 0x5642d885b50042 0x252604f8aa7105e 0x20ba4a6c5b1105d 0x19bc25b49538b6a))) (q (q (w 0x14924aec40112b3 0x97c3d6492d925a 0x259e47784ae92c3 0x1c724b8c07308c1) (w 0x162450949898126 0x9b457f88fe933b 0x248a4d2c80704ae 0x26945334923813e)) (q (w 0xa84153899d095e 0x248e491806f00da 0x233439e81011311 0x1b43d082a11246) (w 0x28ec25748cd80de 0x237415683d09247 0xa5e107829687a3 0xb84172851f0f7d)))) (q (q (q (w 0x7740b888828a3f 0xb0459b4989833e 0x1b9616086e4933b 0x942252c39d0949) (w 0x1f62109c2710426 0x11824d2c8090b0e 0x4ea4bcc45f12f2 0xb543e349a783fa)) (q (w 0x1f1e3e487d30fa2 0x100a49ec93d1001 0x12c4335847f15d6 0x223617f888c935b) (w 0x12da1bbc36f06ed 0x2cfc40249b78596 0x64e29e81929377 0x18ea4e0c9bb0479))) (q (q (w 0x7ac41749c388d2 0x1b2c5428804938f 0x274e0cf85308d97 0x26364dd839d1319) (w 0x4ea4ebc3a10701 0x23024ecc17312ca 0x1d92079c05301e6 0x256c4edc2c701a6)) (q (w 0x21aa4f0c2c70eca 0xcbc3bd486b813e 0x26456d821910f6 0x12643b9886b0c66) (w 0xaec15f8a790582 0x27844ed82c70eca 0x16d43b7432f8ed2 0x1d8a197c32f0ed3))))) (q (q (q (q (w 0x55c553476f813e 0x21ec3bd80cd10d7 0x6fc08b813b143e 0x86411582a5058a) (w 0x1d943b780f712b6 0x276c3b18773058e 0xcbe1648763065e 0x34c49247638596)) (q (w 0x1dbe04f88d88ecb 0x27c163876509b1 0x24923b2c76311b2 0x18cc556487b818e) (w 0x14c07d887b0242 0x1d943b188d90ede 0x19dc1b88b428ecb 0x23f4399879f00e6))) (q (q (w 0x2ec16386a301aa 0x3ec07f833f0cef 0x1744e58053124a 0x3ec08a8a211152) (w 0x17023b7c09f00a6 0x19dc039833f06e2 0x4543b781df02b2 0x22a451080fb01fe)) (q (w 0x14c3b2809f124a 0x1e6a33bc8d90ec6 0x3f433b82c701a6 0x1e6c2a487628ecb) (w 0x86412a8677058e 0x19dc3cd876501a6 0x236404f88d9058e 0xe541b783928cef)))) (q (q (q (w 0x70c467854c86df 0xe5620e84388387 0xf4e17683d3149d 0x2c522a6c11901ed) (w 0xb0433f476383d6 0xcbe19780828cff 0x8523b2ca930cb5 0x31c5b8421584e2)) (q (w 0x1dbe166888684e3 0xdca2ecc5d90ced 0xb1c340437386f2 0x1a061658b6c86f3) (w 0x1b521e9c2f507a5 0x19644bd46d5858e 0x221e4fd867690f7 0x21522fbc1250bed))) (q (q (w 0x13240b54855858e 0x70e0e1854a82d7 0x20ca2a5c053132d 0xb1c1af48338362) (w 0x8be165822e86bf 0x3320b1c10902c5 0xb3410840cd8b12 0x216605188588423)) (q (w 0xcc2018c5890061 0x67c2a24331813a 0x1b862c486e08a8b 0x2b6236fc0cb0dbd) (w 0xe524bdc2bf0576 0x142c1c849979192 0x2d3c3ed4391907e 0x17ea285c4930702))))))) (q (q (q (q (q (q (w 0xc845a8483f965e 0x27860f486fc93b7 0x17ea4f3c0ed0d05 0x2cbc21949e9944a) (w 0x2dbc3d043f987f2 0x27be2a88a5893d7 0x27d6389826d0f59 0x26944c5c98b0ff5)) (q (w 0x228a4d2c7d9105e 0x25843bf49f983ee 0x1e4c12f882c92c3 0x282e3ba882c93f7) (w 0x1eba368c9e70da1 0x8044d34937926e 0x279e17f8400934f 0x23d2509c0390421))) (q (q (w 0x12ec2608579040e 0x249405588c0943f 0x28d658e87d48157 0xe1621c838508a1) (w 0x2afc39e81050df9 0x28ee1ce87aa946f 0x23ee0b788fb13cd 0x17da51fc9b50d39)) (q (w 0xa4c14880290356 0x37619180dc8357 0x20a22fbc5d50ac9 0x12523c8c7911332) (w 0x7a442a449585fe 0x294e0c683cc9333 0x208252ac25d0e35 0x1f9c3fb882705aa)))) (q (q (q (w 0x297e0f5856094b3 0x1fd43ed84950fe5 0x137c26e47db8ff2 0x1f5c505880689bf) (w 0x4242da88068fe7 0x201c08887069417 0x4f417f85fc94c3 0x95c106824d0fd2)) (q (w 0x11a40bf420d813e 0x5fe23f85fb144e 0x171a126c26d0e15 0x96412d807b0b3a) (w 0x62c02282108b3b 0x1cfc39680588423 0x1c7202cc7470e6a 0x1cf2385c70b0212))) (q (q (w 0x289e385810f0202 0x298e3d484bd0f4d 0x212a533c41d0bf5 0x6343b74a6980a6) (w 0x29de0498a2094df 0x2a0e152819d13b1 0x28da0cbc60f032d 0x125a307c0ff1456)) (q (w 0x31c4c74a858212 0xe7c08685fa931f 0x2a464748578821b 0x16c45b04a93840e) (w 0x2a761e787fa9537 0x131c3f785730fbd 0x18543fd4573899a 0x1fbe0ba85a08fbf))))) (q (q (q (q (w 0x2a7e38082d50e05 0x2152551c9b51161 0x21ac2604aa583ee 0x1c403689b290d7) (w 0x2ace2d8874a955f 0x12ba48ec4431239 0x244c3854acd85ae 0x1792568c0ff021e)) (q (w 0x101a55ac5ff156a 0x34c4b24ad592b2 0x2b7e49b891695af 0x17ea4e8c13113a1) (w 0x228e0f582cb1146 0x2acc12b83750c55 0x95c129862a95c3 0x27e419a4ae59566))) (q (q (w 0x1d243768a371682 0x2ba639e85531566 0x213a448c0ff1121 0x16cc3a5437186e2) (w 0x1cbc2be8ae895d7 0x1d1c57083710eaa 0x1aec24c8b0315d6 0x10741018063012e)) (q (w 0x80e20a8ab30e92 0x1cf41b8c5b50e95 0x23aa101c20315d3 0x105404b840f00ea) (w 0x107457440978406 0x2acc3a480970e72 0x25c1b88b5a812f 0x276455340979566)))) (q (q (q (w 0x80e4a1813501a6 0x2acc3a0884f013e 0x213a39cc2c70e66 0x1ccc39c8633128a) (w 0x6641524739858e 0x9d40698b3d0432 0x84e04f82131286 0x25145538a830d5d)) (q (w 0x22c2427c0d30432 0x84c427494381fe 0x1d04101809f0e82 0x2b7a101c09f1566) (w 0x102407b85b501fe 0x934101809f0e72 0x1d1a109cab30e92 0x334371873d0b76))) (q (q (w 0x1cc47a884f8e86 0x2acc3a4824d0426 0x84e04f8739012e 0x296c47a8257109d) (w 0x25c559874900e6 0x1d1a427c09f0e72 0x1cf43ba894595d6 0x3dc39b80ff0236)) (q (w 0x25c109884f124a 0x2512109c09f0e72 0x125a427c7390eaa 0x7a42d989ab126e) (w 0x1bb439e805915c2 0x2b9408c811b027a 0x3fc427824d04ce 0x1d2407e80f70072)))))) (q (q (q (q (q (w 0x27c39c80971566 0x276612b8a5a80b3 0x80c109872f00b2 0x16cc49f81d280b3) (w 0x4f4257874b11de 0x3ec01c8739114e 0x1cbc02c884f01fe 0x1cca02cc09f0426)) (q (w 0x224401c8ad1159a 0x16cc3a381eb0eaa 0x1cfc1b8873d0e96 0x1cc439c87350e5a) (w 0x80e55980590c56 0x1cbc07f851b146d 0xcd44a242038406 0x25c3a4873d0406))) (q (q (w 0x2acc02c862b0e72 0x8bc257405986e2 0x80e5a98530812f 0x1c0a109c04f1079) (w 0xdbc17b437183ee 0x1cbe2218a7e8a37 0x146a39cc1f70e11 0x200228dc313152e)) (q (w 0x56444b484f9666 0x22440618aec9123 0x24fe261867706f6 0x6524a2c1171491) (w 0x46c5394a83823a 0x2b3608d89689567 0x18a568c04d03b9 0x1dc0eb85fd05fe)))) (q (q (q (w 0x208c04f8917041a 0x76c0ee813d02b2 0xa3441482c715a2 0x78c48187d70f5a) (w 0x201a106c9810306 0x441c0839f1472 0xdb412c812d0b92 0x1e5440b87c30ebe)) (q (w 0x90412381690112 0x2ec0ed8333027a 0x1e540f189030fae 0x12e432f84af0c4e) (w 0x2b42008c7ad058e 0xb1c23e43338306 0x1c1c19981e3032a 0x26043d6828d0176))) (q (q (w 0x42c04987288667 0xb1c23ec69d11d6 0x442f9820c9473 0x6440c183331472) (w 0x2ec41481891302 0x463d6828d051e 0x17ec232839b0c99 0x231c42887e508fe)) (q (w 0x9a44584191896e 0x10b4420420d83ce 0xdfa134c10f04da 0x117419f84630a26) (w 0xd9c442428d88c2 0x112e225837c8667 0x2b0a289c22911e9 0x4244e145f38132))))) (q (q (q (q (w 0x1f9612f89168c9b 0xed2420c1590199 0x5c427843b5861e 0x27dc0ed417182fa) (w 0x2272428cb11033e 0x16fc35448859372 0x340db85570a82 0x285c0ea86c9004e)) (q (w 0x12e443784af11de 0xd8e25e892d06c6 0x1baa190c321062d 0xb4c364454183ee) (w 0xc041c04557879a 0x127422689fd008e 0xc0620d84a1082e 0x241a24ec59d0c5d))) (q (q (w 0x1142250c46508ce 0xd5c38c444b8896 0x114607f870b079e 0x19bc33d83010805) (w 0x1c6404484b70cc2 0x1c7c386835701ee 0x6543878a4911b2 0x1c2c22880c701fe)) (q (w 0x2ac2180c1a30e3a 0x1c2c1808717018e 0x33c39543018346 0x1c6c06580f700e2) (w 0x114638580ff0602 0x572331c6630701 0x22c3c9415d9366 0x108c3fc46a98e4e)))) (q (q (q (w 0x101420383cf0e36 0xe3e17c838e8e17 0x164223ac47508b9 0x1bc492470f8d82) (w 0x1fe238cc0d3054a 0x26f22edc8290bb6 0x1bc16a87e90e32 0x12c4360882300ee)) (q (w 0x255c3fc4907840e 0x1c6403b8829120e 0x14ec2d48830920f 0xe41c182ff0fd2) (w 0xcfc0e48a8b1312 0x241c44a868f13a6 0x208c3eb84b70cc2 0x242c10b84c10e32))) (q (q (w 0xa9410c87950592 0xa8c15f8a8a8393 0x13407e42bf8906 0x67c15f88308e33) (w 0x23ac164869c8fd3 0xa9404a806f0f2a 0x281c0f182a3054e 0x34c0cf87e90392)) (q (w 0x7240ec8aa68fd3 0x1e5410c809f11ea 0x208a483c0d30592 0xe8425e882d1642) (w 0x255c3fc85db1572 0xa8403b82170276 0x206426184b90d4e 0x6640c187d71052)))))))) (q (q (q (q (q (q (q (w 0x7dc10e882c9303 0xe44c082a708fa 0x1fa402980d3120e 0x193a23ec04d0e0e) (w 0x201a4c0c95700ee 0xe841cf882d0b76 0xe423e89810bb6 0x14c3eb80d3120e)) (q (w 0x11f602687070fd2 0x242a2edc08b08a1 0x9640d54907833a 0x2b020b4c169041e) (w 0x6c43b741ab83fa 0x192c34f812d0a0e 0x297c2b1836b064e 0x1f0c3af894711ae))) (q (q (w 0x1fb20d8c1eb102e 0x223c3d5436b879e 0x1fd40c686808a0f 0xf72325c79f0fee) (w 0x16dc402469f9086 0x75c163806313b6 0x94c1ba88010f42 0xe437e8ac31336)) (q (w 0x27c0e588db00a6 0xb1c35187a083af 0x250c07d4253813e 0x296c12b8253013e) (w 0x1cf2447c09f01fa 0x31c0c1825707a2 0x2ec0698a5b11fa 0x3ec07e81dd01fe)))) (q (q (q (w 0x94c04f888f03c6 0x6641f6840884a7 0xf4604f87a111fa 0x1bf445881f71171) (w 0x4ec1e882c704ae 0x9e413b82730346 0x1ffc129804d03ae 0x94e0638a3683af)) (q (w 0x3fc07d80f7009e 0xfb6029883c87a3 0x2142447cb2b1011 0x1fa42db84130b62) (w 0x245c16d825f03c6 0x3fc16480ed0c72 0x242c15380a10a66 0x1fa606982a500ee))) (q (q (w 0x974414872f0e49 0x1dc3f4891704be 0xb2448582a5054e 0x1cbe29980ff01a6) (w 0x2c8417c83b91005 0x26f4209840f096a 0x12dc33087d30072 0x3f429989250592)) (q (w 0x1fd426180d30142 0x66410b813b0bda 0xee6397819f1022 0x286c20780ad0241) (w 0xa8403c823301c2 0x66402685330772 0x1cbc06980a101fa 0x20a42db88268773))))) (q (q (q (q (w 0x245c34e825f06e2 0x1dc15082a70592 0x3fc397819f0772 0x28407e804d0a66) (w 0x8cc043437181a6 0x1e405683f301c2 0x14644d240ad881e 0xee612e891681c3)) (q (w 0x2aac2fd84150b41 0x16c42dc86cb1012 0x95c12f847d0b6e 0x1dc15082a7122e) (w 0xa821eac2c907aa 0x1ffc19540ad815a 0x110c36581210bf6 0xfce20a80ff0b6e))) (q (q (w 0x97c31086390775 0x242c1f9847d115a 0x13b4490813d03b2 0x1b4c05682070986) (w 0xb241ea89bd081e 0x13429980ff124a 0x28407e83710a32 0xb243f240ad81a6)) (q (w 0x12dc33080e08777 0x11f42db85b10b72 0x1dc15082a70776 0x3fc49282c907b2) (w 0x28407e80390a66 0x97c37c40e181a6 0x103c20a859b08fa 0x34c27a80fd0592)))) (q (q (q (w 0x2841b880ad01c2 0xa741538916815b 0x864553825703b2 0x3fc00f8b690ca2) (w 0x2b4050853301fa 0x35452840ad81a6 0xa7607f835681c3 0x10e40f180b50d19)) (q (w 0x16dc3d640b5892e 0xf561b688b086e3 0x129a1f9c5b106d9 0x12f40484497841e) (w 0x20407540918972 0x1ea42fe87a68103 0x12d627b8a1681d7 0x4f40ac864b0cb5))) (q (q (w 0x1e9c584877e8b37 0xe9c28845ed8f52 0xc0608783008a23 0x69c23f464b95f2) (w 0xe7450741a78f42 0x1e843ba879a8cb7 0x97424b46d38f56 0x219a397c7270f26)) (q (w 0x256411e47e5841e 0x5540ff81ec8fd3 0x46008829083db 0x1e820ffca0b0e91) (w 0x69a3fac7330212 0x156a3cec7ad0f3a 0x173436386a10476 0x8ee12c825b0bf2)))))) (q (q (q (q (q (w 0x156e09781991269 0x9022fcc8ff11b9 0x1b8a308c2430c22 0x5140c346a1883a) (w 0x200408487428d8f 0xf2c1f386068e87 0xf9e06389548797 0x9020bbc1770275)) (q (w 0xa5c1688183141a 0x18b425885d10aca 0x2022316c20f0966 0x1b2c4738a370c76) (w 0xb343cb48519262 0x18ec4c6847e90cf 0x22c3f487fa91b7 0x248604586aa91bb))) (q (q (w 0x164249ac8830985 0x17dc24649438556 0x1e845a186d2891b 0x25662db86ca8bef) (w 0x20222fbc9eb0bed 0x39a46dc93111b6 0x35c3b6498d879e 0x22433380fd0d12)) (q (w 0x21a44a086830072 0xcbc087839d02de 0x13c421182f90ed2 0x9dc0ab81810ef6) (w 0x215c2d987790ed6 0xcbe041863310b6 0xcbe1978ad714f1 0x1dcc197809f15b5)))) (q (q (q (w 0x34c04a432f90ae 0x16cc2d880c50986 0x6ec02988968847 0xc5445780da8377) (w 0x1a44bd81710812 0x76c4ce805300de 0x67c44185ff0bca 0x16cc06981bb0986)) (q (w 0x36e19785b10b6a 0x121458d81090669 0xafc02c892716c2 0x16d44ce890b0906) (w 0x34c00f82c90b62 0x2c6c19a8a8a857f 0xdb415d892701fe 0x1b1456380f9130a))) (q (q (w 0x16d406982bf03b2 0x55400f82c90b62 0xcbc21185b301b6 0x242c0ec8ac681b7) (w 0x97c16c42bf81a6 0x1a6452a8796865f 0xa9c50189311162 0x1744e5833f0d3a)) (q (w 0x19dc102811d1562 0x15ac07f81e306f6 0x3cc10b80fd0112 0x5f417c80d30d8a) (w 0x13b427984d102ee 0x176261805303be 0x1c2c16c82a71405 0x1894310866f0c72))))) (q (q (q (q (w 0x22407f836d048a 0x3f407c82170d8a 0x14c3ca80d31516 0x20d20bbc37b0cee) (w 0x259411a85a1082a 0x7dc58d4217858a 0x45415c832b0dfe 0x3fc153869d042e)) (q (w 0x34c0aa85b7057e 0x3cc07e808900de 0xdec33b805301a6 0xbe40bb84e705f2) (w 0x17602e8155027a 0x3f407f883f1199 0x3cc1e2898708e2 0xbdc43680d30d8a))) (q (q (w 0xdbc2688337072e 0x130c02e84eb12ee 0xdec33b8053050e 0x5de069848280bb) (w 0x267c4c4856715b2 0x176029805d033e 0x130c029887f03bd 0x188431c832e842f)) (q (w 0x7c5638245054e 0xdec33b8217027a 0x3fc2c486c506da 0x3f4329808901e6) (w 0x18c02e805301a6 0x67c51e405d829e 0x16f417687ee829f 0x5c408b89ed062a)))) (q (q (q (w 0x2b644d380f702fa 0x17fc2418ab500de 0x225c26180d3115e 0x36c0ed805d11be) (w 0x53e06d805d029e 0x237c0b8c1770275 0x1740a7815503b2 0x1b141b6414f81b6)) (q (w 0x3fc473891702ab 0xa9c0ee829b01f2 0x78c0aa858282ef 0x55646c82a702ee) (w 0x20d20bbc2bf1105 0x1b144c2817d917e 0x5dc26188d900c6 0x280c45f870a83b7))) (q (q (w 0x5f44b684a7040e 0x18c258866b06da 0x46c06980f882fb 0x130c46c81db02fa) (w 0xd0c3fc417d82ee 0x1e4434d87df0fb2 0x2ec06b80ff069e 0x12cc33c80fd01f6)) (q (w 0x5f206bc4af0c82 0x236403180d70112 0xafc0ef81e302ee 0x36c0a7805d02aa) (w 0x130c02e889681af 0x214408c88da82ab 0x236415f85b90572 0x3e44ab85b701fe))))))) (q (q (q (q (q (w 0x55435180d300e2 0x237c26183070276 0x26240b8415580ba 0x35c46f8155033e) (w 0x5560a780db00ba 0x5540ac89351121 0x1df406d805d029e 0x265c197405d81b6)) (q (w 0x20642d8890881b7 0x134445a87ff019a 0x4e40998137099e 0x5c62da881c82ab) (w 0x4cc34a830302aa 0x29920aac1370272 0x4cc484417784ae 0x29220bec1370272))) (q (q (w 0x22447541db81fe 0x85e0aa891683bb 0x1c8211ac47711e1 0x2ec087878d00ce) (w 0x294c34e8741041e 0x5c43ff86d50a12 0x5f214dc1550106 0x824350417d8b66)) (q (w 0x2bec2d888191082 0x4cc2678139116a 0x1ffc0aa84d1026e 0xae60be881502e2) (w 0xafe12f841d0669 0x1d0459480cb0329 0x4cc07f81090222 0x5c43ff81370272)))) (q (q (q (w 0x133c45a80208607 0x5f40b887ff09a2 0x16ac2408740860f 0x121410b82a7055a) (w 0x13542d88303060e 0x4dc09c813309a6 0x144431d43038f4a 0x16ac231869b066f)) (q (w 0x85c21282a70552 0x134c26284d5066a 0x1ffc0aa87bb0eb2 0x20640be881502e2) (w 0x8e40998139090a 0x15f45944217826e 0x4e409981110c96 0xd3e0b887ff026e))) (q (q (w 0xc1a10bc5b1042d 0xd3c10b878d0b62 0xc0c3f887a50fc2 0xafc2d88818842f) (w 0x20540b887ff02aa 0x134277430782fa 0x44432587411652 0xae43c683070212)) (q (w 0x1ffc09b81390266 0x85c18187f102e2 0xb5414583f6842f 0x118c2408afb0fe2) (w 0x1b0409e85ab09da 0x12c43648741054e 0x135426786d50536 0x5c43ff84d309a2))))) (q (w 0x4dc09c813303d6 0x20c0c6817d102a 0x16c4010428b82aa 0x135c36481470f1a) (w 0x20540f581710ffe 0x554041818d02fa 0x573 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741068806),(2,24846642993039092099235815724867576661325478240270),(3,136354878382177),(8,6369290704535133238451958136061979),(10,11142585555746422120490),(11,1008923428546789520),(14,130872123606985967155937327),(15,1490998),(16,1117024664419754081),(21,144296673199045706213600313230392679481376),(23,85772108693537),(24,72544035503376916722491424),(32,12322888955985366491143),(44,1277980),(45,69823878784447326914224270),(46,1040449174217523246),(47,15101288601),(48,62871780364736984255660168),(49,1753174),(51,100615851294873),(61,14315123789751940145186),(63,64382089098023535004270728),(64,8117414168678488031372),(65,11677450286),(66,76473560930495114746503321),(72,486447590540820522),(74,1058448729051619482),(75,55313890549840965938708494),(84,111229809129352856005836879),(85,977394930338185369),(86,14429937839),(89,55616786528941771532173456),(90,29079742750146929419092102893850066970),(92,3911169165216524091398),(96,122407096840672632358789126),(97,14429921343),(98,9150666051479267631279),(102,126456119107681),(103,1139531116342124698),(107,614088082847680097930114859054),(109,299610809352780438102100860960),(110,25942769225122153660669548427196984680334556897306),(111,1441184319908610073),(112,1040456872946753686),(115,12618009843415447429145),(117,70730646787437730873163814),(118,3383358),(119,1013430323017605262),(120,927837191085932688),(121,13892968608),(129,594273484292761436827306098750),(131,30789479956497),(134,3579064710501731868689),(143,6752256010987332444249),(147,24830951459),(149,12550856870),(150,14905419600110310195234),(154,136351858401432),(160,255045873673483133110347685898),(164,123709487841433),(166,10846928735012546469894),(167,69823362131477731656982574),(168,3367551376800435427685103380448792050972033058),(170,1876031),(173,1040455772025569454),(174,71032472522118088514289808),(176,1135026963334258715),(177,279804675603064522010156875805),(179,3367551376800435435113348226649338853659590690),(180,6368939089060312379136007819632686),(181,277330306866150144393750085666),(182,297137347494716231541116469282),(183,12987016787981637378080),(184,1876193),(186,138554908508340),(187,12282232889),(189,1053965468308422689),(190,1974501),(191,539804122564168675934457020448),(195,264949393987766175309473579014),(200,8275470735617547397922289581555737),(201,18777556488058128429460754557214982154),(202,96218006110353),(203,14905446625006609326090),(209,123155504037921),(211,554663030919910765789324984352),(213,1085496714558021798),(215,12987016787981905813536),(216,4739245934736455067874795538843840301515530280),(217,1085468127255675049),(218,10738704537),(221,74962256293718162515812518),(222,1026919682966642856),(224,16174759994),(225,1080994218401956027),(226,103915594293390),(227,129206173704365),(228,74961887160650264221007992),(231,1040451924875927702),(235,1121519464799920224),(237,12282208289),(238,10335035415),(246,127005338443921),(249,11806461176816637050897),(252,2271877479334687806636249575604240),(253,626466576730762747728709083290),(255,1139547055636545569),(257,9298240006267967348906),(260,12282282041),(262,279249018171949081),(264,3800385095994014294027),(265,8523422700980246069393),(266,12282405017),(267,139103590367407),(270,16644972664),(274,1286297),(277,103916131229846),(278,75264192533156596718952598),(279,130872972157180921396854798),(280,1135026963334570077),(282,1013430326775996573),(283,544997681010049041),(285,503677388429966783051636885695758470578210),(286,1540281106246066198),(294,702645112874147868),(295,12349530278),(297,123155705364513),(304,11437526291494759424041),(308,4464548958985185861649),(312,12282208401),(317,1121521663957368985),(318,1080966172666945587),(319,13577348635934461648913),(320,981863889644036125),(321,1441182670238515217),(325,9335083921276393939003),(326,542281211494560396289652293646),(328,1414163272303001642),(329,1414163272303001626),(330,1414163272302936090),(331,32439284351002),(333,8449392470922036207664),(334,14429691937),(344,960671695881713977011655163933),(347,247606446115881701997610811420),(348,9335083921276394070075),(351,36574175444400187665473568),(353,1058442131310518414),(354,9298001285247925452954),(362,13651072556336153288754),(363,8782530966338483356790589680271374),(371,14497276117),(372,2434136767347830231678982132613144),(375,981870487184031777),(381,3579060206902842753046),(384,1008889885925007393),(388,846849518089030855946956030024),(389,32947139713123221101887532),(392,69823878784448976383066262),(395,12322906976431257542726),(396,70730646931632093518160014),(399,9150666051479267893455),(400,3948013103325702045758),(404,13577348635934797389872),(405,1026924631440031901),(406,8412701699742960402574),(407,11806461176817912307744),(408,9187559539076192723097),(409,269902968788146322503121567778),(410,36574175444400737421295648),(411,153824247165833034845174622617587367034912),(412,8855486620552029077654),(413,16912957503),(414,139100771582109),(418,2028466291749516073564784185065478),(421,11806425148020893351983),(422,454634856505781752285016908601761049657410),(427,14429716637),(429,72543149938050993176117310),(430,500915750973232424705161973518060919259202),(431,129361814882669232803545114),(433,18112901915434178458385696597177843746),(434,123705595445390),(436,96723215973969593140379680),(437,1008926169741582419),(438,136351656902713),(440,132503634378810),(441,15906595021),(442,14161477815),(443,129206643695786),(444,1441184320109936669),(446,1504246261309063238),(447,1504246261309063182),(448,1504246261309030414),(449,1504245711217672206),(450,106394327247843223807918159),(452,1441214007192444960),(455,936862531476611143),(456,8744783628215493673102),(458,12987052816778924843040),(465,15200626076826045120544),(466,117269494288329120636485649),(470,118210050629785),(471,1085492868750647503),(472,9150566928848098377817),(474,1085494517682487497),(476,279256165937053721),(477,66524480462880),(479,127008761110697),(480,8855473083357954695207),(481,26599578134329822517215302),(482,14698569870),(484,71032804604059206840533146),(485,441403896612167742),(486,32989308600346),(488,123159195074593),(489,1139531116678127770),(490,9150404799259163885600),(493,1008919576698273825),(494,1657386792259280913),(498,16711598134),(499,14429692057),(502,8523422700980246274198),(504,139102919409821),(505,139100435972153),(507,414381199336128538),(508,106394769969700992501547040),(510,9298240006267967209642),(512,1540279456911474758),(513,1540279456911474710),(514,1540279456911376406),(515,1540278906820018198),(535,94909974701381909530165295),(537,1585320401054597152),(540,1585320401323098144),(541,1558296054712688666),(543,136903627759817),(546,1008925627905581208),(547,74961665925842512922214550),(549,7140235153751439452691640003190854),(550,1558296054712647754),(551,1585320401323032608),(552,123155503128600),(553,1558295504352788506),(555,10334953487),(556,14765744330),(557,1058459725644292241),(567,247616118703174372530829410332),(569,1020099166546597742856253079584),(570,1139534415481421978),(573,1026942225773822109),(574,1116995523670302840),(575,436899747295903776),(577,102816485294234),(578,9150404814659709632569),(582,240187873709296282649447604250),(583,871585959134056316421513338912),(584,12987052816778052313120),(585,827014676889547573699134742542),(586,108203325476540737525571663),(587,279255616248537110),(590,64473846090291561015188125597657514018),(592,117269494288334069109948482),(593,12987016787981636993041),(594,299615645461932311582263738393),(595,279253966913945622),(596,4464503913093844582425),(597,12322888959833724805134),(598,544999332492329016),(599,3539006),(600,3440702),(601,3407934),(602,13208413754460539248678),(603,3506238),(604,3473470),(607,194620672491619),(608,1884387),(609,1917155),(620,15101018170),(623,59485062437019639940397353020015870024),(638,1139536064748814536),(640,1012735900393213761054998544407),(642,6125881982250684735367682497757198),(643,1080966175620202557),(644,481918149437308975),(645,827014676889565655717609332750),(647,1121523315976626377),(649,8523229028602338467990),(650,1035948325248549047),(651,9150666051479267508390),(653,69823399137573463825432678),(655,199027308986435),(659,114363102445713),(661,8523413693780991590574),(665,14429937824),(669,120960977658043),(671,11806461172968749006865),(672,684626315781218328),(673,1085496717980950733),(674,76170997623352613364146330),(675,123707608768662),(676,6899884020519520125071),(677,8634112174271495790767),(678,84672664223889),(679,1135037413930401964),(680,1135039063399170220),(683,18740527131519724716040218),(684,12617998487),(685,8486344547104082747565),(686,10884029392041627942946),(690,1414163272303042586),(692,72543814313632103021019278),(695,32989308706842),(697,203424282624101),(699,129207382008013),(702,118209245290641),(704,132502896590993),(705,34088887451696),(706,9335115471769600229555),(707,12322934001327489499150),(712,61479228956678916948735770943967002658),(713,206716307021912),(714,67133518578305132504567109716080394274),(717,6125881982252345275668867631603802),(718,64473683330875471024555292341729280034),(719,120409141239978),(726,1504253408134668358),(727,100953275899619970961244239),(735,1751936541212622854),(736,1035945575932575886),(737,1769950939722104838),(738,1787965338231586822),(739,14315123789751604543522),(740,1823994135250550790),(741,15089945614031377539106),(742,15089887040847405711394),(743,63777177845810),(744,3449143),(745,103371275130819516299927622),(746,2842939),(747,3547451),(748,29319698067898341047541774),(749,8264825939997686505495),(750,3186959),(753,3514641),(754,1058449279075868826),(755,594245071879327059109264850984),(756,3383355),(758,886435798775119776134115835951),(760,3514653),(761,1040432681274695833),(762,1040455771153162409),(763,594278926599015258521072025658),(764,6490985159134728991235024645242912),(765,436897547735777312),(766,481941789675601958),(767,1058448728716075162),(768,481941789944037418),(770,101167352111273),(771,63778251751486),(772,2150183023526277184971203076702218),(773,127008761258150),(774,1657386792527921199),(775,1008926722719072289),(776,6288274916705013683695291581448232),(777,53330005327897),(778,1558295504688332826),(779,32438814507037),(780,123314123386405015691821122),(781,32342566113845914806902846),(782,127008090284239),(783,123707340300430),(785,7600743172038122463310),(787,3547447),(788,3350841),(789,1116992773615460380),(790,52895743762712576087302170),(791,1396148323836420134),(792,118761685516438),(793,12416393279),(794,108202661326189092844003375),(795,136355885244595),(797,436899746759032864),(798,463901001410535438),(800,3547457),(801,3187015),(802,247613398103517356855681695750),(803,188030850195478),(804,136129065463174158265326177157794008154129),(806,436899197003218973),(807,120409074057386),(808,118210050842687),(810,103366643630231),(811,1121523315976560841),(812,1139539913509396685),(813,34155733468823776722993184),(814,846779545692618903),(815,3481935),(816,3514703),(817,1945599024791339022),(818,14698152089),(819,3383639),(820,32989308665882),(821,3449175),(823,3514711),(826,1441182120080048145),(827,639039),(829,3514715),(830,118207567044679),(831,1139531114798792861),(832,1360149213027319846),(835,1085463729074946190),(836,1540281106246066246),(837,126457998663854),(839,8670987648019868377263),(843,3449191),(845,66524144861216),(846,34088887386144),(847,911198830801367131686362013713),(848,36574175471427284665614392),(849,12550586510),(850,3416427),(851,3481963),(852,8855256894083166822423),(853,1396148323836420118),(855,1053945129088696474),(857,3088753),(858,1666385743700254775),(859,96218677321870),(860,12282183822),(861,945838393240854617),(862,194070379642930),(863,3416435),(864,3449203),(866,12550611086),(867,2170465435547891211119847178305575),(869,1080987069696835665),(870,128657021952174),(872,614090802635468652944632037408),(873,594278926303777227467062198304),(874,53330273763357),(875,1080947483117223969),(876,544997681010171936),(877,62126433886240),(878,13208413748962376736809),(879,120407060586646),(880,76171182108771459246047288),(881,4464621029226359275576),(882,139100771729565),(883,3800439155134609088574),(884,103371644061157803948630038),(887,871585959134056320822714048544),(892,544992735422562360),(901,103372308143979641864503318),(903,69953057429807755638497540953254199330),(908,96217603424401),(919,72542264476329300931862550),(924,138548129701937),(929,1035951070067343393),(934,14698094734),(938,508940846511808544),(945,8855491099951259574315),(946,9334903783343110029358),(951,11142297321521979711530),(952,100616052613262),(954,4169401058206027333664),(955,4464621029225822404656),(962,842269349196734606),(968,792356587177355422850800287776),(974,5030592244737567328718207595266080),(995,916146359718113035518801985586),(1005,7261716727097430492021553135042639),(1010,481917599413035034),(1012,409875950441316374),(1017,614090803299794646622169186336),(1018,1008908581581832225),(1049,13429720619805338624043),(1051,12322934001327489499206),(1052,8597218666330316988586),(1053,196819561537571),(1054,8523422700980246069390),(1056,824254950284402785),(1057,9150621011627119288416),(1058,9150621011629736509529),(1059,96722588789153246166351904),(1060,9150666047626010296409),(1061,1035927981598785678),(1062,3449209),(1063,8486511163792654278743),(1065,1026940026482163865),(1066,32438814482449),(1068,1035946125621125294),(1070,86321998774417),(1071,1441184319573041169),(1072,102814874517649),(1073,4464548965584940433470),(1074,846779546229489707),(1075,138550679429167),(1076,34155733468823776454246414),(1077,1022419932032606358),(1078,1053962173465280654),(1079,3481959),(1080,1053962723153895575),(1081,8671005645374336917646),(1082,1058466873409683663),(1083,100615380738099),(1084,74962256293719262832951494),(1085,129207784661197),(1086,1040455772025577647),(1088,1026937277300465809),(1089,1058448728514674830),(1090,91282754466637057448337422),(1091,279805582297415733728296304662),(1092,1441214006924009504),(1093,8855419025868775497821),(1094,12618036867212570648598),(1095,1135043460572840025),(1096,8523413693231168676015),(1097,113811266068646),(1098,1058470170803527855),(1100,14765744338),(1101,842269349196808334),(1102,11142315338119512449038),(1103,14351864145614947344390),(1104,12483674175),(1105,4464621025927287398432),(1106,123616354638624696366809105),(1107,12282282144),(1108,123706803404945),(1109,118209782169742),(1110,1396182408629731366),(1112,34088618950688),(1113,101716571013289),(1114,1044962122311065775),(1115,16175071328),(1116,15033303136),(1117,15100739608),(1118,8265118744350733107257),(1120,113811198836890),(1121,1053944579131490446),(1122,1441184870067208224),(1123,3514721),(1124,2892097),(1125,2744623),(1126,123155436535866),(1127,139100771688618),(1128,1040449725382910154),(1129,1139531116141191322),(1130,1080990361923182691),(1131,3481903),(1134,76170369812502375496605721),(1136,1026944424327389391),(1137,824254950418817166),(1138,1139539913509036205),(1140,3039294),(1141,10335993889),(1142,508963937866727472),(1143,3547439),(1145,846849518089044367295929499720),(1146,1040432131183337622),(1147,1139536064883155144),(1148,1085463728604979342),(1149,279805582297415733729571758112),(1150,123155704971322),(1151,1117015865104793657),(1152,15100985398),(1153,113811266068650),(1154,963869287847886934),(1155,129205234262189),(1156,138550546104488),(1157,12617998506),(1158,1657386792527724561),(1159,16644841592),(1160,10738679961),(1161,12550668441),(1162,522467590393020466),(1163,34088887451680),(1164,120409073827982),(1165,123705327009934),(1166,1121516718168154262),(1167,128657558978720),(1168,11437373171306854801433),(1169,279253416822489110),(1170,113811198787734),(1172,14698602656),(1173,14698340512),(1174,481939041164967978),(1175,1085494517078286505),(1176,1135030266030686301),(1177,1040432130981970062),(1179,138550948626493),(1180,1035930179346415677),(1181,13208413754460270542886),(1182,1053968771675086944),(1183,1053969318680059967),(1185,503637843613113687644375517503099821686818),(1186,15100993693),(1187,3481969),(1188,1080966727188471920),(1189,129206173802669),(1190,16712073328),(1191,120410080493651),(1192,120410080772283),(1193,16107970672),(1194,118208037339289),(1195,1053962723422486682),(1196,1121519466343170129),(1197,103366643867802),(1198,396364601467912254),(1199,123705595478158),(1200,1116994974383554617),(1201,1630427866859126826),(1203,2482238),(1204,9150548933144977547322),(1205,2028404386284037923462673126735878),(1207,91277847263391892178780174),(1208,120410617757875),(1209,1008923974476701785),(1210,1630361895893024810),(1212,76170591763467142023053466),(1214,136349642858551),(1215,1117015863091470423),(1216,8634062628076712706202),(1217,12618036867212637823055),(1218,1117015867252736089),(1219,120960977617083),(1220,1058448728514699406),(1221,1135035763588194379),(1222,12618009845614806229017),(1223,14161281181),(1224,120410617364573),(1225,13208332681418425950255),(1226,8634085150470546735193),(1228,32438747373585),(1229,12550865079),(1232,129207382008015),(1233,255044967790932804960025493521),(1235,1085492866602901679),(1236,136129065544308750253478729796626371854365),(1237,9298167934925336166493),(1238,542264284430116438528821035030),(1239,11806425144171730042905),(1240,1116992772810154000),(1241,1058466323049865370),(1242,131953073455153),(1243,3506223),(1244,131951059410991),(1245,8855446079355061403737),(1246,1035946125889749142),(1247,972895730905194646),(1248,6937178363375470057013415110172694),(1250,4169401060405654708286),(1251,138554571628591),(1252,8412710711340798935190),(1253,114363102478511),(1254,120410617782426),(1255,14698070158),(1256,131953543487632),(1257,1062978719843836079),(1258,13577312604388260962351),(1259,12322933991431280402446),(1260,12282191929),(1261,34155954825249060804501518),(1262,113813011087535),(1263,1035928531555958934),(1264,1008885487811043375),(1265,3948017612972844769342),(1266,126456119541920),(1267,12618036865563303231567),(1268,76169927342851684903141408),(1269,1008908581313396769),(1271,623994324019996184319509495980),(1272,15101026457),(1273,1058466322915647686),(1274,1116994972370288697),(1276,36574175408367542355623953),(1277,1117024661197946937),(1278,247615514018881117783834509318),(1279,127007620407462),(1280,1630361895557636173),(1281,120409141239986),(1282,916185040805901156987932467227),(1284,626467483757186866425871523994),(1287,29319698112943136233275424),(1288,139103254282336),(1289,644071375254183978),(1290,9298240006267967594703),(1292,1040449725517127830),(1294,8670996655768945770638),(1295,13651613032277540520018),(1296,96217536315537),(1297,113809722359953),(1298,1135020365459497041),(1299,123155772538913),(1300,113812004118673),(1301,120407261945998),(1302,123314123386407213708361757),(1303,13577312604388730871887),(1304,1085494518957400233),(1305,1035946125621125183),(1306,8855473096552094556231),(1307,123155772473377),(1309,8855274878243026100282),(1310,1053969320760688806),(1311,8855220860884745682976),(1312,3357663246472329019406),(1313,13208413754460270772294),(1314,100949106403997718168084494),(1315,1135033563759697991),(1316,12282232989),(1317,614085967264501865862003212471),(1318,1252084812672589830),(1319,9335079442422691332250),(1323,1121523865061097589),(1324,916148173254470455447329308722),(1325,12349530267),(1326,100949475365906288218857546),(1327,1657386792527724591),(1328,1117015862554853409),(1329,1053968769124950074),(1330,12349530272),(1331,4464548962835691454496),(1332,1035941725963935914),(1333,12282232986),(1334,1121521666105204940),(1335,91277847448039477437923375),(1336,1058460275534569670),(1337,100616052621465),(1338,14497276114),(1339,11745304721),(1341,1040450275608486038),(1342,8707921672960638042284),(1343,118761685926041),(1344,203424885522482),(1345,123706803437713),(1346,29319845722915176140111901),(1347,11806353090426855424025),(1348,13355924648406880313355),(1350,118761685827735),(1351,14497276102),(1352,53881573195826),(1353,98412868026430),(1354,3367548648892281095422663763606074239930875910),(1355,125908511481958),(1356,972895730301067417),(1357,76472823195839605027176537),(1358,138553095544915),(1359,916146359717779701518425276432),(1360,1121523315976511686),(1361,8855220860884745650208),(1362,62126366629905),(1363,102816619479190),(1364,118210050842790),(1366,113811803005103),(1367,129207314800791),(1368,113809990828177),(1369,123707340308633),(1370,76170997447705630625464474),(1371,1044962122311327951),(1373,911198831170329092483483123760),(1374,113810192154769),(1375,85771571437601),(1377,1040432681274695830),(1378,1121496924475826326),(1379,103366643630222),(1380,13872496536165609562167),(1381,1117005969499996217),(1382,74961702814812763773935674),(1383,113811735830682),(1385,8043483056850581823504),(1386,391858252256100374),(1388,124806650757288),(1390,13872496542763753201720),(1393,12618117932005862875158),(1395,120410617364555),(1398,1040449723772100783),(1399,927827291655487521),(1401,1950091627960090650),(1403,118761685925911),(1406,13651032017342168522807),(1413,931005871798895159290219675704),(1416,9298240006267967332527),(1417,9150639005135377129515),(1418,8855491099955487432747),(1419,1080947480969617441),(1420,127005942538415),(1423,9150512885652569923662),(1426,9150422813660022513722),(1427,5608458783281008812048),(1429,1135043455740551257),(1431,1135024764042879065),(1437,8670987648569691291822),(1443,6774938895399978805198602399047727),(1450,8634040080387332194393),(1451,8486466127797655748697),(1452,1135030265761964121),(1453,9150593952648576835612),(1455,15975362285431414972430),(1457,9150666047630171045977),(1458,9150593984536695742522),(1460,118210050850999),(1466,102816619372607),(1467,131953073193023),(1468,12550611089),(1469,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7434088cb062d 0x13ac3e7813d05f2 0xae44068a9709da 0x1ffc26884cf0fe2) (w 0x6340be881502e2 0xa2c3f081550106 0xa9c24085aa8517 0xa2c36a829b0e82)) (q (w 0x20c53e81eb1022 0x134c26a84cf042e 0x5c43ff8155026e 0x24243d2817d102a) (w 0x85e09b81390266 0x42439083ad0e81 0x85c0b887ff021e 0xa6e05682168517))) (q (q (w 0x121215cc8b50061 0x168455b88190062 0x11fc0d784150f9e 0x1ffc26884d5099e) (w 0x4cc3aa825702e2 0x1a0c14581370272 0x205414d808301da 0x2072018c15502fa)) (q (w 0xa9c01884630b56 0xa2c14d80830db6 0x20540aa84d309aa 0xae4041403182fa) (w 0x42415f86db0f1a 0xb042d887411032 0x135426785ab054e 0x1ffc0aa84d309a2)))) (q (q (q (w 0x85c0be881502e2 0x4e409b8031120a 0x1994390428b8266 0x243214dc0ff021e) (w 0xa2c48442b98756 0x4e409b84630517 0x4e454d43038266 0xc40b881370266)) (q (w 0x55440e847f0063 0xa6c18181710ffe 0x242214dc1710ffe 0x5543e789c50062) (w 0x5f440a81710ffe 0xc0c0998139026e 0xbcc244828a8063 0x4dc09c813305ea))) (q (q (w 0x18ea099c29b02e2 0x28a437f81110756 0x85c18180310266 0x5c43ff817d102a) (w 0xd644bc403182aa 0x9b42dc882c8267 0x4e63aa87aa826f 0x20c20aac9b505b5)) (q (w 0x5f62cc817196b2 0x219c39588dd0f2d 0xa2e01882f6842f 0x23da14dc03110a5) (w 0xc447042f38062 0xbde018887885eb 0x29b209dc0310275 0xc423d43038062))))) (q (q (q (q (w 0xc5e018883c860f 0x293a196c0310659 0xc4188434f8062 0xd660188a088623) (w 0x27221b7c031075d 0xc41e443ad8062 0x7ee01881fa875f 0x13f213dc03104f5)) (q (w 0xc419543c98062 0x6f601881bc8657 0xe42204c0311101 0xc44d343918062) (w 0x16e018805a8847 0x84a238c0311439 0xc41f642138062 0xc601880e087db))) (q (q (w 0x14242df82af0561 0x5143f2820f017a 0x16cc3e240bd827e 0xb8c17286b481c3) (w 0xac62d887c4855f 0x15e410380d30541 0xb8c17284b10d82 0xa9c2c1447b859a)) (q (w 0xb343e1825f08f6 0xac407087c103d6 0x6b430442b18ece 0xabe47482ae88f7) (w 0xac43cc8767059a 0xb362d88b108563 0x1efc28f81931259 0x1f0c27d820b059a)))) (q (q (q (w 0x1a9c52184dd0af2 0x12c425c86970d82 0xb9417082df050e 0x72c17180010f72) (w 0x19dc07087c10562 0xabc3cc400186f6 0xdec33b84c10002 0xb1c15740018f7a)) (q (w 0x220c28f41938f32 0xdf409e80390aaa 0x1a9c26e84e30706 0x12c425c86970cbe) (w 0xac417282e105be 0x1ec407087c10f7a 0x616481930002 0x1ed20c9c2c9096d))) (q (q (w 0x249405d80d508a6 0xb8c17086470112 0x64c33d866f0562 0xabc0508316855f) (w 0x615880530002 0x1edc157c5b50f89 0x1ec40c98661106e 0xb7c07087c10002)) (q (w 0x16c43e1400185c2 0x10b450741938f8a 0xb8416f8193073e 0x1bd407f89550e2a) (w 0x29406380f7022a 0x25a0c9c0010f02 0x1ec4029876703d2 0x22ac01c81930cee)))))) (q (q (q (q (q (w 0x3dc08a86f501fe 0x43c080a5018e 0x45248780812f 0x19bc20f84008327) (w 0x19dc08984b70e2a 0xb8c16f837b0326 0x25720c9c0970f66 0x1ecc158c2e305be)) (q (w 0x2a4c56242cd812e 0x107c3e187150132 0xb8c17282cd083a 0x25c3d980010f02) (w 0x107c5ba8714859b 0x43c082c70f32 0x121608a8194862f 0xc5c1e1839f0dea))) (q (q (w 0xb2c3cc87670192 0x64c3d882cd058e 0xb8416f80970f66 0x1efa04bc7b705c6) (w 0x16040c1819f0a4a 0x19b43e086f50d4e 0xf0c200865b073e 0x1d9c32887b3062e)) (q (w 0xb1c33b82cb0f32 0xb8c17282e105be 0xac40c9c0010f02 0xb9454842b18212) (w 0x2b14166c20705c6 0x107c3e187150132 0x4240c982b1083a 0xb32158c0010f02)))) (q (q (q (w 0x25c39a81090326 0x21bc25c42cd8f6e 0xb7e17282df09c6 0x1d9c3aa80e10f81) (w 0x4f416f87bd11ea 0xb34128825504ae 0x64c15887b3014a 0x1e0404b87350212)) (q (w 0x615787b70002 0x1eaa04bc0d90129 0x15fc0b540e19292 0x1e820c9c5990b2e) (w 0x120c09d42af8b6a 0xac60cf89891136 0xb3624383eb0759 0xb7e00082d3066d))) (q (q (w 0x7c40fa82b708d2 0x14ac05181ce85c3 0x31c13880f0839f 0x4041bc40f1813e) (w 0xb96085828285c7 0x18e41c489fb122d 0x1d5218bc2cb01da 0x6c219bc7d51596)) (q (w 0x1fcc1ce81af07c2 0x1b6412d890f11fe 0x12e43aa8223003e 0xcdc18b84b7118e) (w 0x11c02285be8363 0xa7c3d540458002 0x1140ea81830512 0x1a6c103821f00f6))))) (q (q (q (q (w 0xf0441689fb0482 0x6c4409875d0f26 0x235c25885d1066e 0x11618b82a70972) (w 0x2dda023c11501f5 0x1dfa03dc2c701c2 0x6c616482c71256 0xaba10fc09f01f5)) (q (w 0x1b403988f5019a 0xb243bf88a114d6 0x90616387ad0676 0xa7e31982290509) (w 0x90619d85b10481 0x1bca157c5b30675 0xf7419bc7a1023a 0xabc03d84f711f6))) (q (q (w 0x90407f82c90efe 0x260c3368947079e 0xe2616387a70cee 0x1eb419dc5b10675) (w 0xdc21c4c2c70712 0x1bcc02688f91082 0x199c3418433073e 0xb1c164877f0cee)) (q (w 0x35438c43719142 0x293409043c39142 0x3f400180cb0bd6 0x176401e80390012) (w 0x101404483c30de6 0x1d4416487a106e2 0xb1c3d382ff01fe 0x1e7c2dd80010cee)))) (q (q (q (w 0x1acc1ee403d858e 0x1eb44fa84f70b32 0x16e41b8c677058e 0x1e9c08e811b0de6) (w 0x9041c4803d00f6 0xf0e16482c70efe 0x23c02b80a70241 0x17842f580cb0092)) (q (w 0x9c2e2800301fa 0x196c01c80890012 0xf0c3d08869110e 0xe243cf803d00f6) (w 0x1dfc165867705fe 0x90407f87510592 0xe00082c70f4e 0x1dfc33b837b1465))) (q (q (w 0x2d92024c2c9058e 0xc19d82c7159a 0xe120804900c6 0x27c127829f11e9) (w 0xb1c3bf800302b2 0xe19d88a10592 0x2284164893f0efd 0x25c43cf4049858e)) (q (w 0x18c29683cf11ea 0x17d406188b3013e 0xc0a98049049e 0xb24163877f1142) (w 0x15e13b86048093 0xb243bf86050005 0xcda047c2c71142 0xf403d84a506e2))))))) (q (q (q (q (q (q (w 0xf3c3cf81b101fe 0x95c3d687a70cee 0x1dfc13a89690e26 0x18c16380030592) (w 0x12419d808f0186 0x1b0c32f89d6807b 0x6ec2788a1f05f2 0x27c37983710f4e)) (q (w 0x25a40ef8039009a 0x9d406181790302 0xc0a9867704ee 0xb1c3bf807b1142) (w 0xf4001c08f0592 0xabc001403d855e 0x266c001c03d078e 0x1260698002807b))) (q (q (w 0x1a8a03dc12b0005 0x1ec12582490a92 0x23e0248003007a 0xc16587650541) (w 0x1ec12481730092 0x23c3be808f007a 0xe164801f0596 0x114c01185ad0c89)) (q (w 0x10644fe8a41089a 0xc00083cf0842 0x114c44f8672807b 0x44fe84310706) (w 0x1ee42787e28093 0x23e0018a670fad 0x12ba053c003096d 0x107c21940c38006)))) (q (q (q (w 0x54e00185fa8257 0x8042b685b30a9d 0x46c3654173825e 0x6063ea84ab0d52) (w 0x6c630e8443063d 0x245a0ddc2bd120d 0x1aba100c0030a0e 0x33c41742419292)) (q (w 0x36c06785068493 0xc4168793105e 0x2014365828c81b7 0x2acc07f81190072) (w 0x1bc06a892b01fa 0x36a125c7d500ee 0x20bc22e84630b62 0x2cc07f811b100a))) (q (q (w 0x1bc0348a2101aa 0x86c114813100ee 0x1bc06a854c81b7 0x26e442f8746849f) (w 0x93c38280b30226 0x36c04180ed0c72 0x92c10d81310452 0x1f9c3d5806f00d2)) (q (w 0x26ec1c240698006 0x11d441740b3900a 0x1a0c22e84630166 0x1f5403b80d501da) (w 0x1452034c00300d2 0xc444de40db8622 0x1dc03780d500d2 0x27341d6845c80d3))))) (q (q (q (q (w 0x86e03b80d500de 0x141a114c9250105 0x209c3d585090492 0x26cc03782070452) (w 0xc03b80d500d2 0x8a606a892480d3 0x964363424f80de 0x41c33a81d103a6)) (q (w 0xe402787051372 0x3b431c88131232 0xc00084b911ae 0x209c127808311d6) (w 0x8643c9806f1366 0xc06a807700d2 0x3dc08c89ba849f 0x118c037835b02ba))) (q (q (w 0x35403b8957130e 0x17920aec003100a 0x33c23a815d0b4e 0x93c4ab8987105e) (w 0x86c03480d500ee 0x17f411f840680d3 0xd3c417415d8006 0xbd422788048437)) (q (w 0x27cc4758277872e 0x20ba146c0d5061e 0x1c4231828d05e6 0x1204417428d87ae) (w 0x235c4b780bd0e8e 0xe414688270972 0x204c3ae8455065a 0x404187ab01aa)))) (q (q (q (w 0x130c0ad429f8006 0x354230838b1366 0x90610c8240855f 0x13cc09e896f0f56) (w 0x20c01c838b055e 0x235c261882708c2 0xc06a89b30972 0xb1e23c882e855f)) (q (w 0x16c30589b50029 0x12e446b82c70516 0x273404182af162a 0x26cc12084c308ba) (w 0x20a00ac00301aa 0x12f44968b15159e 0x3544d988271042 0xe2c46142c78006))) (q (q (w 0xb1c00a887d02b2 0x130c230833f0482 0x201200ac0d51366 0x20b41cb82f510c6) (w 0xbb418786570726 0x117423182af0436 0xc0e787e701aa 0x14e42d5882e839f)) (q (w 0x117c2bd833f0a46 0x73c1e3829f0b9e 0x12e415386830d4e 0x130c58a850901da) (w 0x1eac10780d5104e 0x1af20e7c0030106 0x2cec1e3828d0976 0x3540e789a11366)))))) (q (q (q (q (q (w 0x8a20e7c7ab041e 0xa9c51f821b80e2 0x8a600180771406 0x906038804f1231) (w 0x35412088eb0451 0x354475422980e2 0x73c31e88208483 0xc114821b0106)) (q (w 0xa7e01c83c4851b 0x20c41389671139 0x232413b42af8006 0x13a412b89f30506) (w 0x1e4c120825504a2 0x268414684c108c6 0x1c44dc82af1676 0x86c041807707ae))) (q (q (w 0xa7c38282290f56 0xe44b742418006 0x954345813d00b6 0x20c03b83d700e2) (w 0x1eac41382410006 0x8a410d84b911ae 0x23542bc405b8006 0x16c3c9820f039e)) (q (w 0xf1c41384b30d7e 0xc11487ab0436 0x13041ac882e80b7 0x102402d8b3b13e6) (w 0xf5c10d82290482 0x73e00a805b81aa 0x86e06a805b0491 0x2f44b78457048d)))) (q (q (q (w 0x1e4c107821b0e8e 0x12c446b85d1039e 0x204c3ae80830972 0x35402d89b3104e) (w 0x2f600080030f56 0x224461813d1245 0x16c4d9892500a6 0x1eac10780bd01aa)) (q (w 0xc25940bd8006 0x2f400a8792839f 0x169c417401580b6 0x35402d89870542) (w 0xa8200ac24f002a 0x21a02dc0d500d2 0xfd4072805516f2 0x261c03c89190466))) (q (q (w 0xe5c0f1806480f3 0x21e00183b880cb 0x27c04987930e4e 0x5402d82a700f2) (w 0x1d1a03cc1cb01aa 0x2c5c0808805046a 0x1e407f89130e4e 0x20c2ff895680f3)) (q (w 0xc06a801500f2 0x20144dd810c80f3 0x151c38280bd8e4e 0x39600188610dbe) (w 0x208451a818115a9 0x1540e58949029e 0x19841ec87e7078e 0x35407b8015096e))))) (q (q (q (q (w 0x1e41e2803900e2 0xc02d864f037e 0xc7410685e6829f 0x100423581e504ca) (w 0x744543812b0732 0x1c9c40289bb0166 0x1c645bc811d0106 0x3fc0728747029e)) (q (w 0x193c07b80390306 0x1a0c33788d7078a 0x3b425b84b90c72 0xf1c03883d90fce) (w 0x543ea80d500f2 0x1a4001805b054e 0x15dc1eb828a80b7 0x82034c30708ba))) (q (q (w 0x36a03cc8f5158a 0xf6400a80d50146 0x20bc24080e88147 0x804153807d0226) (w 0xc06a805b122e 0x17ec4d4844e80fb 0x201436586d503de 0x438288130eba)) (q (w 0x4643a3811b0006 0x96412d80f70226 0x36c48e87e681b7 0x8e4475807d13f6) (w 0x1eac2f48683002a 0x1f606a809300b6 0x201402a824b00f1 0x24ac55981190e9a)))) (q (q (q (w 0x354049807d0f26 0xe6c2f3407d802a 0x4ac235846d03ca 0x1d1c40280b30daa) (w 0x154078820d023a 0x1a0c00a87d50106 0x37c04f80d501fa 0x17a431c892b01fe)) (q (w 0x1f4393805b0f56 0x2ce00180a30fce 0x16c10081370241 0x24ac07f807d0e4e) (w 0x27c06a80b30e32 0x2014365812a81b7 0x2cc38c80db022e 0x24ac07f80a30fce))) (q (q (w 0x1a0c00a80d5013e 0x1c9c02d87ab0bd2 0x10542d740a380fa 0x1aa408687e70167) (w 0x1c1440286cb0112 0x1f5408a81170e5e 0xc39384b70cc2 0x26e412e88b081b7)) (q (w 0x36c49440e58006 0x1aa417187e70e8e 0x28c3c9872f04ba 0x17a431c807d0e4e) (w 0x16c3d5801501aa 0xc07640158006 0x46402780f480b7 0x96415a864880fb)))))))) (q (q (q (q (q (q (q (w 0x55433a8439089e 0x1d7431c86830506 0x438280831026 0x2014445805b0006) (w 0x3fc089811b0e8e 0x24c00a807d1222 0x141a051c7e70f26 0x44c0aa80550d8a)) (q (w 0x3dc00180ff0232 0x28c06dc05b0c72 0x222c31d40a38126 0x3a608d88050d96) (w 0x288407b80ff0226 0x24c00a80a3124a 0x3fc07440a38006 0x249451080f712aa))) (q (q (w 0xc0518093002a 0x3a404980da81d3 0x16fc24e87aa81b7 0xe401d803f0d8a) (w 0x12c431e88d70ba2 0x29ec41083c10972 0x20c04988130eba 0xee00080030f26)) (q (w 0x231c21c89551115 0x27ec08882830c7e 0x105421e8443100a 0x1f438289b50076) (w 0x28c074808301b6 0xee0018093002a 0x2bc5428b690a0d 0x544458747082a)))) (q (q (q (w 0xcc4010403f8006 0xfe402803f14f6 0x2a14153895b0a0d 0x2014445874716c6) (w 0xfc4a68003002a 0x4640498925136a 0xec559806714d6 0x2fc1038af2807f)) (q (w 0x38403c868d0a0e 0x1b2c02a844f1292 0x20143a3888b007e 0x19c07f811901fa) (w 0x1fdc01d8a6b1566 0xd7a01dc093002a 0x42435d8439118e 0x141c3a387ab1116))) (q (q (w 0x254c402403f905a 0x2ec0498ac5007e 0x54069807500e6 0x11fa01fc03b018e) (w 0x141c2b740798006 0x28e00183f680fb 0x1eac01f807d0f25 0xec05d80d3018e)) (q (w 0xfe12e82e48077 0x2a0203ec22b0101 0x21dc3344081878e 0x141c05f82e301b7) (w 0x3b431c82870e8e 0xe411740e18006 0x3f407f89b50106 0x31c5248271124a))))) (q (q (q (q (w 0xec39384af01c2 0x3a600180150fee 0x1d1c086c25d05c5 0x3a43c980ed0c72) (w 0x4de001803b0e4e 0x2ac407b80ff01c9 0x4dc06389250106 0xec39380e90f26)) (q (w 0x78c44940e98006 0x1b5c01f82dd0106 0x1d1c09e8ab10e0a 0x1c9c12e810d048a) (w 0x1b4044803b0006 0x12bc31380ed0c72 0xc074809f0f26 0x12dc33789c0807f))) (q (q (w 0xc11c87e70d52 0x16e4571882c81d3 0x12dc337872701d2 0x1f9c35480150fee) (w 0xc11c803b06ae 0x2f600180bc81d3 0x19d406f88a50321 0x45c38288050c26)) (q (w 0x18e407480ff022a 0x1c9c409875d01da 0x1f5400a87f70076 0x3a60018001007e) (w 0x9c408b80bd0e09 0xfc3ea803b01ee 0x3a43c9809f018e 0x201405985fa817b)))) (q (q (q (w 0xd5c13881170d96 0x12dc33081db017a 0x31c0748793013e 0xfe001803f0faa) (w 0xec393809f01c1 0x2ce00a87f7007e 0x1c9c07686390219 0x1e4c01f87470076)) (q (w 0x179a01fc0030166 0x10ac1cc82b3056a 0x18ec1068087084e 0x21843a3888b0206) (w 0xec39387d500aa 0x28406980fd002a 0x14cc07f80ad0106 0x2ce001803f0f56))) (q (q (w 0x1c9c059804f01c9 0x34c07e88050076 0x3fc05680830142 0xc01f87ab0a66) (w 0xa9c43281d48167 0xc257891711de 0x2da45548257027a 0xe405987930432)) (q (w 0x14cc07e808301fe 0x1eac06980a1015a 0x222a059c003007e 0x2c5c23f882f0dca) (w 0xfc3d580150432 0xec05989bb100a 0x1aa43f4403f8006 0x2cc3f389bb007e)))))) (q (q (q (q (q (w 0xc01d80150fee 0xc0e9403b92a6 0x2ce00181d0807f 0xb7205ec00303a9) (w 0xc16d40e18006 0x3a6001824281cb 0xb62076c0030489 0xc23941038006)) (q (w 0x4de0018246821b 0x129a0a7c001030d 0xc25441558006 0x61e00184ac8303) (w 0x12e20dfc0030961 0xc4f141d18006 0x75600085c883a7 0x11ba0edc00106b9))) (q (q (w 0x42df41ef8002 0x86e00085c28403 0xd32114c0010a01 0xc37342338002) (w 0x20e0018082846b 0x502015c0010055 0xc2fe41418002 0x90e00186068483)) (q (w 0x2a52122c0030c75 0x1a72123c0030002 0x44b542498006 0x93e00186008497) (w 0x28b2128c0010615 0x406042558002 0x99600186e08183 0x54213bc0030dc5)))) (q (q (q (w 0xc37c41518006 0xa3600187748507 0x1dda14fc0030669 0x40b142af8006) (w 0xace001836882c7 0x211a0b3c00302cd 0xc45842b58006 0xb2600082d6858f)) (q (w 0x7ca165c0030a09 0x417441f38006 0xb66000861885af 0x24b216dc0010749) (w 0xc30d42dd8006 0xba600189ac85cb 0x173a176c00313d1 0xc4ed42f38006))) (q (q (w 0x5fe001817e85eb 0x1b42185c0030fe5 0xc51f43118006 0xcd600189168663) (w 0x37219bc00313f1 0xc3c840dd8002 0xd36001859c8677 0x1d52106c0030419)) (q (w 0xc551434f8006 0x4001819086b3 0xd6e00188ec8323 0x155a1aec0030c99) (w 0xc1b1435f8006 0x425043638002 0xc8600183208003 0xd2a1b4c00314cd))))) (q (q (q (q (w 0xc1ea434b8006 0xafe00182be86e3 0x1a82197c003065d 0xc2fb43838006) (w 0xe260018ad4870b 0x1fa21c5c003092d 0xc316439b8006 0x69e00181a6874b)) (q (w 0x2421d6c0030da5 0xc4b740918006 0x3ae00180ea8773 0x160a05ac0030169) (w 0xc30843c18006 0xf56001879c8787 0xf2a1ebc00311b9 0xc09c43cb8006))) (q (q (w 0xf7600185f88273 0xb8216fc00305bd 0xc02242e18006 0xe0018914808b) (w 0x1512180c4990601 0x2b406b43eb91ca 0x57e097815e81af 0x92408181f71361)) (q (w 0x29a1fac0c30c82 0x19f449d43f78cc2 0x10c059440184ee 0xa9c19a440783d2) (w 0x54c3a68b2e8833 0x8a416c44219316 0x1fec1a081530453 0x12ac1be8039139e)))) (q (q (q (w 0x1d8440d808907ee 0x109e3f582ff073e 0xe411985190841 0x1041be85ad068a) (w 0xfdc12283890956 0x109c17d89a3082e 0x1fac3b0881b05fe 0x15c40744041873e)) (q (w 0x1f62119c25f0b2e 0xd1c54442fb8686 0x53410d86028687 0xd1610085c6829b) (w 0xa414943478552 0x1b0411d40298522 0xb1c25e82ab10de 0x1a6c12481d1037e))) (q (q (w 0x8ee3ae8813104e 0x11a1fbc49908a1 0xb4414840478126 0x30c2e885d70d56) (w 0x10ea210c20f037e 0x24214ac2950baa 0x57c461409186c6 0x189c061415f834a)) (q (w 0xc60508030834b 0x5b213ec27d0f25 0x3840b78223064e 0x5b631c868301ca) (w 0x912193c5131585 0x19841cc837f06c2 0x6e40b64361814e 0x20a1b1c5630ac2))))))) (q (q (q (q (q (q (w 0xb0c04143999632 0xaac0b281f8884f 0xcbc34d88ad0552 0x6960d2862e83f3) (w 0x15d410084cd0b8d 0x49410781850316 0x10c613182768857 0xf340c2818b0495)) (q (w 0xa4e06185d70526 0x30a219c13d026d 0x10ee40187a116be 0x10f638481111011) (w 0x6f2226c8c30105 0x7860ef81e102f2 0x22b2227c10100b1 0x135c2ca81d5028a))) (q (q (w 0x7fc2c989bd04c2 0x16c36784150886 0x6fc36080c30c4e 0x6140c589370106) (w 0x83c3f2856f024a 0x1d405d809b052e 0x19401f418b8106 0x30c33088ef0702)) (q (w 0xbe409d8033014e 0x292c09e81570162 0x8544538a6513ca 0x1fd407f818b003e) (w 0xe404d8a210106 0xa6c21b844307b6 0x1d40278a7f0882 0x15ba019ca27146e)))) (q (q (q (w 0xcc07d4065926e 0x3dc513809b01fe 0xa74513809b01fe 0x2c607f81488067) (w 0x22ec07f8357089d 0xe2a019c0330162 0x224058c56f05a2 0x14602880828293)) (q (w 0xce07f85330065 0x1d120c5c11506ad 0x12640bd8109036a 0x3cc041417b81fe) (w 0x8561ec8a7481e7 0x20aa074c62701d1 0x3412042618b66 0x664041400b8016))) (q (q (w 0x66612b8334801b 0x1e3a120c89b0105 0xa763c18787046a 0x23120b3c2ab02cd) (w 0xac404143818556 0x19ac11984028563 0x552119c84d0ba2 0x4f4076438b86da)) (q (w 0x23cc321800087b3 0x54c3378689063a 0x1f22000c0a700f2 0x22c335839b0dd2) (w 0x20a14ec29d037e 0x2254041431d8d0e 0x5a6167816887b7 0x392201c2bf0fed))))) (q (q (q (q (w 0x7f42ad40e59286 0x1f44146882083fb 0x1afc13e8a58886f 0xe9c0a9427d839e) (w 0x11065b283ac874f 0x208a0f0c1e11585 0xe74172444f857e 0x1fe441688231052)) (q (w 0xbfc22542e58fae 0x20b4411839d13ce 0x17ca225c7d70ff2 0xe543eb445384f2) (w 0x15741e14455835e 0x2f43b1803e8787 0x115e2c98816817b 0x7860ac832703c1))) (q (q (w 0x7e222fc26d05c5 0x27408f41f9841e 0x1bf204ec7d7163e 0xe41dc411f95a6) (w 0xee62798393027a 0x1f620c9c3250325 0xeac086446b8b6a 0x18745b2410d83ee)) (q (w 0x1874031446d882a 0x1e82237c415083a 0x11ce3d68961053e 0x5b42b1447988da) (w 0x132c2af416d873a 0x1ac40b6447f8992 0x107404e8062890f 0x82414f409d8fae)))) (q (q (q (w 0x1f5c3ea8159013a 0x3160628082813b 0xaac15481f50785 0x18e41c084868413) (w 0xe0649b8334853f 0xc3e18783b70719 0xe361ca84551059 0x2dea1dbc1af1011)) (q (w 0xcbc3cb440b8816 0x1d8440d81f8890f 0x132c51741f98f2e 0x82419744898992) (w 0x11e623c87aa8413 0x1d720b5c16b0505 0xfa24bc1230d02 0x97c418449983d6))) (q (q (w 0x10942bf82e0893b 0x11cc34d832f1616 0x1002170c77f12c2 0x2dec1ba813d04ae) (w 0x10a40ed4401937a 0x76a250c6b1084a 0xa340d78491084a 0x1e7a212c489073a)) (q (w 0x1d443d687ab05c2 0x16c36786390f46 0x97c36c820885c3 0x1d6c3c7820f0d36) (w 0x16c31c88211016 0x20c2104c1bf0ba2 0x6dc29040cd819a 0x6e419941898312)))))) (q (q (q (q (q (w 0x9ac16783290ac6 0x1c8c0dbc4f704ce 0x9b4393871f0e1a 0x1cb439f81b68653) (w 0x6dc1a743338a0e 0x33c39e44898db6 0x26fc145447588ea 0x128412244a58536)) (q (w 0x1fe2250c05b051a 0x382253c823111a 0xe743ec41f583ea 0x12ae51d879a8953) (w 0x1f620fac25b03e9 0x238c09d44ad8b62 0xd8c12442c38586 0x146a1b1c05b0d62))) (q (q (w 0x10d626b861d086a 0x10ea257c6230fad 0x200a21dc89d02f6 0x10a41d3417b82f6) (w 0x244182814e874f 0x4dc07584fb0416 0x1d443d181470bda 0x17443d4877f0f4e)) (q (w 0x65a048c1bf0d2e 0x2a3425240eb83aa 0x65e145830d0536 0x1e9c3cf888d0f35) (w 0x1c4c21887ac8417 0x177a145c7a70f56 0x86e004804b0436 0x2e604680b915f9)))) (q (q (q (w 0x1b2a14dc0230435 0xc3618882450afa 0x1fea188cb250759 0xe9c26f43ad95fa) (w 0x12f427b846708ca 0x1f343e487d50fae 0xe9e0df86970fa2 0x231c11881af105d)) (q (w 0x2c940d34429814e 0x14c2b484588863 0x98c490446786aa 0x2112131c7f90e36) (w 0x10d2252c4150c3a 0x272c041443f887e 0x1cac4c687fa8963 0xf1c57382dc8967))) (q (q (w 0xb760df86c10af2 0x261225bcb2b05d9 0x25a414544a5894a 0xbfc046803c8517) (w 0x1e7c3cd820b046a 0x29c33d866f0cc2 0x1fec1d083208417 0x20bc38487d9148e)) (q (w 0x66e0cd80828973 0x1520cfc19f0105 0x77c04140558396 0x6860e581a083bf) (w 0x20a0acc1590105 0x764041404d809a 0x14e029808283b3 0x20a262c9dd0105))))) (q (q (q (q (w 0x1adc04141c5838a 0x132e0e586cc8993 0x20a267c92f0105 0x212c041445b88b6) (w 0x134e0e589de89a3 0x20a0adc1cb02b5 0x249404144d58d1e 0x138e556808289bf)) (q (w 0x20a030c0610105 0x22a404144e79266 0x13b62a5808289d7 0x29f2277caed0105) (w 0x1e1404144f18396 0x14060e589e489fb 0x20a282c1cb1675 0x25404141b38366))) (q (q (w 0x14460e586ae812b 0x20a289c8390105 0x72c42c4195832a 0x147e2f280828a37) (w 0x20a290c5ff0105 0x240c04143eb87d6 0x14ae46080828a4b 0x20a299c9d30105)) (q (w 0x288404145458afa 0x2ae05580828a93 0x20a198c1cb0661 0x108c041454b943e) (w 0xd660e583588847 0x20a2a6ca690105 0x29dc041454f9122 0x155e47c80828aab)))) (q (q (q (w 0x20a2adcab50105 0x724041455d9506 0x11f623e80828393 0x20a2afc7190105) (w 0xe9404141ab8356 0x2d605a8082874b 0x20a1f6c3ed0105 0x7f404141ed83da)) (q (w 0x75e0eb808283fb 0x20a056c0ad0105 0x25c04140d781ae 0x158e4398082812f) (w 0x20a078c1cb01e1 0x1214041417382e6 0x114e22980828397 0x20a0afc15f0105))) (q (q (w 0x119c0414327864e 0xc36186808288cf 0x20a161c2c30105 0x784041405780ae) (w 0x20e04e808283c3 0x21d204ec03300c5 0xc1a040c5050102 0x2060408355061e)) (q (w 0x86a183c41f07ad 0x10ac1484027804e 0xe0c04e84a0861f 0x14bc2d1845887af) (w 0x1e82215c4c106aa 0x14c0ef42e185c2 0x78c456813d028e 0x30c34d82090c4e))))))))) (q (q (q (q (q (q (q (q (w 0xb8422cc20f0472 0xe0c3d542e18472 0x2aea1c1c7a10f4e 0x14dc29c833f0c2a) (w 0x15940c182d30a62 0x22447580bb052e 0x554358867b0bae 0x13042f480a70186)) (q (w 0x1216107809d04be 0x97c170809d0706 0x78c0ef42e18856 0x189c31782c7027a) (w 0x44c07945378186 0x14c29b897d0acb 0x12c29c82b88acf 0x940c185dd0a62))) (q (q (w 0x1dbc09b834d0012 0x7ac44481470c7a 0x18e4107837b0ace 0x189c47785e90d62) (w 0x9410d404b8186 0x51c31e876f026e 0x444180856503d6 0x1d2447786270096)) (q (w 0x208c10781630186 0x1d7c40b87f9105a 0x10ac17087ad100e 0x1e6a025c4c106f6) (w 0x1e9c3d584ab07ae 0x86e12f87a30f42 0x133437e81db05bd 0x2b740fb831b07c6)))) (q (q (q (w 0x1b2c00a83c904ee 0xaa432c8537009a 0x11434d832f0412 0x97c26085190472) (w 0x17a436786b10c72 0x30c31388ad0246 0x3fc33241db841e 0x5540ed809d0bb6)) (q (w 0x1bda0edc20f04be 0x7dc26686fd0942 0x134365803b15ba 0x11434d82090a6e) (w 0x1b3c12f85190472 0x86c0ed84850bd2 0x1c1a0edc04b0a32 0xb1c29b81f7009a))) (q (q (w 0xaac27c82508437 0x5a4124835b0ac2 0x9141f0821b05bf 0x146411c80450616) (w 0x1f5c1ce8823102e 0x17a4358882d100e 0x8a2022c0c30bae 0x1fe422584a70682)) (q (w 0x297417f833f07e2 0x19bc022809d03fe 0xe7405386830cc2 0x1f5c41688230bd2) (w 0x1eb4403875f102e 0x1162d9804b03b6 0x1b64025c5450de5 0x274031810d164a))))) (q (q (q (q (w 0x1e841c1805b04ee 0x25843d687ab0f4e 0xab402c410d8472 0x8a60dc825083b7) (w 0x11442aa81b5157d 0x1492128c0ff021e 0x43213bc18303c6 0x109441242e188b2)) (q (w 0x1ac441788090fb2 0x1464170805b0d06 0x3fc07942e1808a 0x27420e82648637) (w 0x202402282e104be 0x46433242e1808a 0xd3601c80468683 0xb8602282e11061))) (q (q (w 0x2241c1c0c709bd 0x24dc0ef813d01da 0x30c19a81e30c4e 0x14c12f80450d36) (w 0x20940a381a48793 0xf240d2c25f0f5e 0x44c44743c9808a 0xe7c020835702a6)) (q (w 0x16c31c823903f2 0x24dc0fcc0c30c4e 0x154c3ec8825066a 0xf243d7825f05c2) (w 0x23412542e1808a 0x62c07688ad00c6 0x20943848211028e 0x189c49b87d91036)))) (q (q (q (w 0x30c19a81e503ce 0x1ebc17081070d36 0x20241e4825f008a 0x284c07a41e7808a) (w 0xa4a108c0bb051e 0x234108835f0512 0x13fc45680ed0112 0x51c06182830c4e)) (q (w 0x3fc3d7881b104a 0x1074022825f013a 0x79e0f38251013a 0x1554108c1b5146d) (w 0x31c0ca424b81fe 0x92c0d18251944e 0x79c404424b81fe 0xd3431e41e7808a))) (q (q (w 0x1140f38830851f 0x15720f3c5b5008b 0x14da149c6f3018e 0x24dc1498709009a) (w 0x97c34d833503ee 0x16ec0f38045105e 0x112149c6d9008a 0x79c149882f0b76)) (q (w 0x83c0c0872a8527 0xcc07f86650516 0xa2e0f38293013a 0x82a170c31b0525) (w 0xf43fd420b8ea2 0x4a426d808d0fb2 0x82c1d686ab0c5e 0x19ec33080c30c4e)))))) (q (q (q (q (q (w 0x20940df86c1014e 0x6fc13286c10ae6 0x274019828b05c2 0x16ec12f81e70526) (w 0x1160f381a5008a 0x1c1c275806d0ab9 0x79c418406d83ee 0x4a62d88045808a)) (q (w 0x22404585490e25 0x77c379813d01da 0x189c16381e303ee 0x5a414f41a58186) (w 0x494046824683cf 0x82e0a3876f026e 0x18f43b7802508f5 0x1642132c7510f4e))) (q (q (w 0x83c155820b0eb6 0x7d41a7822304ca 0x16c31c81eb0db6 0x1b04061862711de) (w 0x131c2ba420b837e 0x6b4075428b899a 0x3b40128009024a 0x51c31e876f0c5e)) (q (w 0xaa409f8590804b 0x1d6c10782ab0c5e 0x7ac1a580250f4e 0x7ac012834a81d7) (w 0x7dc02686f2804b 0x992076c2c7034a 0x7ac36d81f504b2 0x18e43d187ab0272)))) (q (q (q (w 0x69606188ef00b6 0x18f409b80090401 0x6142c885c7028e 0x9640148291024a) (w 0x7ac07582d104b6 0x295a004c20f0516 0xf1c27082f309ea 0x224208840f05f2)) (q (w 0x1a5c0618627026e 0x4a43d74201837e 0x9242b2893684cb 0x14dc0b4825d0e56) (w 0x4a428c829380a6 0x1b0414580c30bae 0xb86132820f037e 0x14dc0fb804d0e11))) (q (q (w 0x6bc1f082df058e 0x20bc3ec839d051a 0xa2c1708809104a 0x1a0c35885d70d82) (w 0x146402d80c3037e 0x996132820f0252 0x80603184430401 0x2094105872b028e)) (q (w 0x16241a789af04ae 0x1b04145805b0c72 0x694417820f037e 0x4a4022851904ca) (w 0x99606381ca834b 0x1e843fa81110de6 0xb8605d83a485bf 0x10f43a5804d008d))))) (q (q (q (q (w 0x4240878451008f 0xbce0d281291012 0x4440f5828f0de5 0x1e9c4f587f50f56) (w 0xa3e17981a50f42 0x16c31c8009105d 0x30c2eb862711de 0xbcc14781bf0d82)) (q (w 0x1142c48519034a 0x4a602285b90252 0x68c513804d1455 0xc020d2c0ff0cca) (w 0x20bc3fd8163008e 0x11e3b0881b1012 0xa2c06185d70525 0x58e0df86c1041e))) (q (q (w 0x19c412e808b01d1 0x1232074c4b30e56 0x159449b874b02c2 0x20243fd83cf01d2) (w 0x112074c7af041e 0x1732022c1290b6e 0x37c31782ab0286 0x18e40c8825d010e)) (q (w 0xa2c061862700b6 0x37e10781bf0d82 0x1e6a094c6130e55 0x21a0a1c7a70c6a) (w 0x46c08b872b126e 0x14c06a84708323 0xa4e05083ec851f 0xf740b486d50c55)))) (q (q (q (w 0x1b042b985670a6e 0x30c0df86390bae 0x14c11c851900b6 0xc0620187f885e7) (w 0xa3c179434d8fda 0xa4c11c804508f2 0xcdc025428f808a 0x1eb423983110882)) (q (w 0x12e3d084ab0f56 0x212410d81f7164d 0x54c1f3836d06e2 0xb1a149c18b0472) (w 0xc4637e82f383ee 0xa4c19bc8ff100a 0xa4e11c818b0d96 0x222c08f8aa500b1))) (q (q (w 0x14da08fc6cb048a 0x47c026854506da 0x17a431c829307ba 0xa3c11c804b0062) (w 0x79c10d411f808a 0x23c1b4875f105a 0x175c2f484d70a32 0x6fc360828b0186)) (q (w 0x8e4147804b041e 0x8e419b808f808a 0x72c0f3c28f0d96 0x97c185421b8196) (w 0xe3429b808f0936 0x18e4341804d07ba 0x8e402585e903ce 0x18c10d808f851e))))))) (q (q (q (q (q (q (w 0x1bc04288308437 0x4ec12b897d04be 0x15ec213853701f6 0xc0f6804d022a) (w 0x86c1a6820f03ce 0x114147804b00c6 0x47c031808f0472 0x21608b83568007)) (q (w 0x21449b849d0669 0x18a001c0030b6a 0x8e44b0800301da 0x263c22e40038f56) (w 0x21608b84770196 0xaa40b281230785 0xcd4163862f0556 0x1b0414580c30c4e))) (q (q (w 0x392047c20f037e 0x96c12c81690ebe 0x1b04145808f04be 0x30c0df86390bae) (w 0xc072c20f0bd2 0xe02284d70a32 0x2240ee854904a5 0x97c0c0815508a2)) (q (w 0x65208ac20f013a 0x454530804d05c2 0x45600182df01fe 0x31c0ee411f89b2) (w 0x83c12f815502cb 0xe2400980c08303 0x1a440b280b1026e 0x1fe41e78afd097e)))) (q (q (q (w 0x146404281810ebe 0x30c313809d09ae 0x4e10781bf0d82 0x77405d81db0cd1) (w 0x306107825f02aa 0x4c06081ff1061 0x47c08a8003008a 0x146407281c10007)) (q (w 0x289a009c04509ae 0x4a060ca370aaa 0x16ec00140138496 0x41438440038026) (w 0xa0439d40138e96 0x1eb436c87aa81cb 0x1b6401d41158006 0xaac387411f8006))) (q (q (w 0x1b6c0df825b04b2 0x1d7c40b882d069e 0x11426b8519023e 0x45608a820f0006) (w 0xa6c04080a30f3d 0x297c059879b093e 0x6e40d6823f13aa 0x140c04682b7048e)) (q (w 0x23bc3608233044e 0x1bcc0c382830d62 0x16c06181bf0782 0x1fd40f581110212) (w 0x1e8c3d58b650f42 0xcc00180450ea2 0x20612f8115013a 0xa5c16981cd0591))))) (q (q (q (q (w 0x48c47580bb0cd2 0x1b04044862f0516 0x30c0df81550c4e 0xc040811f841e) (w 0x47c26c825f022a 0x20608a800304be 0x4b409b814503a9 0xa405d818503ba)) (q (w 0x189c2eb86690522 0x30c168825b04b2 0x1d7c40b820f023e 0xc08a80810f5a) (w 0xda208ac5bb0103 0x18c0b8817d0326 0x20243b087090316 0xcbc29f81e5126e))) (q (q (w 0x135c12f869b0b66 0x1b3c31c85530006 0x87402281c10bd2 0x16cc040412d8102) (w 0x45608a812c82ab 0x4da096c3bd0a4d 0x47a0a2c08d028a 0x6141a2416584be)) (q (w 0x5540b2883082e3 0x45404080030382 0x101417c815a8007 0xaa40b540818112) (w 0xcd43ae8b6303ca 0x45612f834f0d36 0x2d8c1b483250505 0x18c1a78115100a)))) (q (q (q (w 0x16c4001411584be 0xbe4550806882ab 0x24dc0e586cb06fa 0xa5c3ec82910176) (w 0x60c50a87af041e 0x55402285b707fa 0x29c33080c30bae 0x13c4297833f0006)) (q (w 0xc0aa85b70aa2 0x2ec4a7406990f6 0x1b0410782970af2 0x1394206415b837e) (w 0x95c2bd83c70b42 0x83c35585750af2 0x1b0406186270976 0xc40224165837e))) (q (q (w 0x5f60f5836282d7 0x2abc06a855f08cd 0x60c296815a8303 0x5543d7415b8976) (w 0x5423183b6830b 0x1f642bc83c71132 0x6040d28185041e 0x16c34184bb02aa)) (q (w 0x14d20c0c1bf0d82 0x183a0c3c3550342 0x161c1a083630072 0xe143cd84ab03d6) (w 0x19843a887ab0f42 0xfec0b74193814e 0x20243ec882f106e 0x29c330805b0d06)))))) (q (q (q (q (q (w 0x6fc360820f0af2 0x96412d830e8373 0x30c2eb811f05a2 0x6e410781bf0d82) (w 0xcfc0c9820f028a 0x6040c381a10a6a 0x162426b80c30c4e 0xc03484bb02aa)) (q (w 0x137a0c0c063008a 0x5ac0c0418781aa 0xc2db81550aa2 0x5540ad87ae82d7) (w 0x5ac1a980690a6a 0x58a034c16b06e6 0x1ebc18d81550a32 0x2bdc0b2415b82aa))) (q (q (w 0x12ec2bc83c70606 0x58e0df86c1041e 0x15e40b18a9d00c5 0x1b040aa80450976) (w 0x27bc001820f037e 0x55403487af02aa 0xa543fd415b82b6 0x159405d89371262)) (q (w 0x5d42d084450156 0x77c10289d102f2 0x14bc0c184e509d2 0x12c4262845b06ee) (w 0xbc40298391087e 0x14c21f806306a2 0x1a40aa80030f5e 0x20ba055c04502b6)))) (q (q (q (w 0x5a43b08809053e 0x23c2eb86c10516 0x16c06181bf0fb2 0x14643d7815b841e) (w 0xc2c4804509ae 0x11c16f416382aa 0x5540558163008f 0x9644a1406980d2)) (q (w 0x20bc1a786db03ea 0x1b04107828b0ec2 0x146402d81bf0c72 0x1140c2858909ae) (w 0x5c2055c1550006 0x96c1488029024a 0xa2c08f82d104b2 0x189c2eb86c1028a))) (q (q (w 0x83c04e80c3037e 0x2ae05581638f5e 0x2ac034416582aa 0x1a600185b702aa) (w 0x66c1aa81c70a49 0x14c21f40ab80d2 0x18a0b4c003008a 0x554055816901d2)) (q (w 0x2ae00185b702ca 0x1f641ce817d02b5 0x1ebc28c8761105e 0x55405584d70b12) (w 0x55440480450006 0x1bca022c0030b6e 0x1e844f581110682 0xa4409283448157))))) (q (q (q (q (w 0x96c0a280290516 0x175c36082d104b2 0x30c0df811f0c4e 0x2ac107809d034a) (w 0xa602280690352 0xa40228155008d 0x16dc022815502c6 0xe00185b90006)) (q (w 0xa63d785b10219 0x2ec06581db0add 0x4dc04484df008b 0x30c313844d027a) (w 0x11e029820f0006 0x1aac18c809b07e5 0xa5c05d84df0112 0x11c2a6818310da))) (q (q (w 0x30c313823900a6 0x109440f40478006 0x200c41388290fa6 0x1a602d86b10d06) (w 0x18a022c04508b9 0x11204dc30d071a 0x6fc3608579078e 0x8244114045841e)) (q (w 0x120404d83dc8157 0x2ac25e804508c6 0x1a0c31c823900d2 0xc014804700b6) (w 0x7c41a340458b62 0xb1c19a81230296 0xa2c06186270c5e 0x7d40df86c1041e)))) (q (q (q (w 0xc82086c05b0c72 0x9743fc82d705fa 0xe741a1810d0b1e 0x16c34183a702de) (w 0x15d42bc83df0516 0x280410781bf0d82 0x2ac25e81cf0d4a 0xafc17241238472)) (q (w 0x6242f341238246 0x1f5436e857f0922 0x2804091882d0476 0x1a5c02d86830136) (w 0x15e41ef81cf0d4a 0x8e405584bd0aea 0x26e10781bf0d82 0x1f2c086c3430219))) (q (q (w 0x12f404d88ff100a 0x1a9411c80690156 0x11c02285b1039e 0x192022c0290006) (w 0x10ca023c0bb0196 0x14c26f844d0112 0x26440d740658006 0x15e41e3805b0d06)) (q (w 0x83c0df86c1097a 0x20bc41588250fb2 0x11c061862700ca 0xa40018045041e) (w 0x1532034c0451012 0xc11c805302be 0x37c112872a8137 0x20943ec87fb0852)))))))) (q (q (q (q (q (q (w 0x114034809b0ec2 0xa602288090052 0x247a022c0bb0291 0x11407c406981fe) (w 0x142a022c0ff01f6 0x11401c804d0d96 0x1b0405386610f8e 0x1a41078033037e)) (q (w 0xa407f82df01e6 0x1a62da80298006 0x11c032409b8f5e 0x1f6424e810c80cb) (w 0x37e25e81cf0d4a 0xa4034819101e5 0xcbc008856e81e7 0x30c2eb805b0c72))) (q (q (w 0x2aa008c20f0006 0xa42dc823901be 0xc03480f31056 0x37e034882f0136) (w 0x13424983a1153d 0x19843ed80450072 0xcc04e8697014e 0x83c00181bf0d82)) (q (w 0x1aac02381dc81e7 0x30c313849d008f 0x16e406f80690136 0x16e407940698052) (w 0xa418d820f0f8e 0x9f404d81bf0d82 0x37c03480330472 0x2c0a740298006)))) (q (q (q (w 0x13ec12c80bd0d02 0x1ea43d58139028e 0x8e43d187a70bda 0x6fc34b80c311de) (w 0x802005c0290006 0x1c94105814704ae 0x18e4413881f01d6 0x83c145862700b6)) (q (w 0x6fc014800b0d82 0x162400180c311de 0x209c36c89af1052 0xc014805b0c72) (w 0x29bc167862e80d3 0x26e1078509028e 0x1a404d85b10155 0x189c47782390016))) (q (q (w 0x90a005c0290186 0xffc0a785790442 0x264c27d808d0d02 0x1ea43d58091028e) (w 0x1e8c3d38a630bda 0x1a5c06188ef0472 0xa400181bf0d82 0x2412f802480d3)) (q (w 0x16c31c8827103e 0x30c2eb862711de 0xa400181bf0d82 0x26005809d00d2) (w 0x1f9421080bb03b9 0x24048c18d004b 0xa4005809d00d2 0x2092005c7af0013))))) (q (q (q (q (w 0x2c41580698136 0x23bc31380290012 0x12a004c0030186 0x3b4031831f0b6a) (w 0xc261823912c2 0x2e2d887ab0012 0x25f415682250e91 0x135c047825f0022)) (q (w 0x14425186ea8053 0x10d420a88bd0e4e 0x12e287861d0362 0x2400585b10051) (w 0x1462da82de8017 0x13407f82110345 0x98c0da80e48137 0x2442055c09d01fe))) (q (q (w 0x147405c40df81fe 0xa5c0588615005a 0x49c57e80a70cf6 0x6fc360809d079e) (w 0x77406f838a805b 0x8e4055802d0176 0xb610780c30c4e 0x14402285b50135)) (q (w 0x1463d7800b8016 0x1cac14f85450e71 0x16c3b088090fb2 0xec047825d04be) (w 0x16c34182390096 0x130c26b808f04ba 0x30c31380648097 0x1d2a032c0e9041e)))) (q (q (q (w 0x89420d85cb04aa 0x1cac0b781af053e 0x19434188090fb2 0x83c145805b0ec2) (w 0x96412f81bf0d82 0x18c01d808f04ba 0x2426b80290096 0x12e02880030016)) (q (w 0x14402585b90051 0x26c022404b8012 0x11c016406585be 0x189c00484d7093a) (w 0x12c022804d0186 0x1942dc800b00a2 0x49424b400b8096 0x22242d88960805b))) (q (q (w 0x1ebc02d86390f56 0xcea022c00b0472 0x202023c82703d6 0x44c07c404b85b2) (w 0x2274159862b0072 0x16c31c81eb1112 0xc5c15680c311de 0x62c4dc40518472)) (q (w 0x1d1c416869b022a 0x11c3f280bb00a2 0x135c11c8317055a 0x16c4023c05b0c72) (w 0xc00580090b6a 0x12c0314051808a 0x1f6408981b101ea 0x16240b683a30252)))))) (q (q (q (q (q (w 0x130c11c8809008e 0x19bc358800909ae 0x2ec2eb842f014e 0x20bc0fa85cd0fca) (w 0x1b04145805b0c72 0x142415582a9037e 0x271c44e8039005a 0x114028882b041e)) (q (w 0x2c00180c311de 0x242dc849c8013 0x18e4028882f1112 0x9a004c00b00b6) (w 0x14f4059852313aa 0x15fc04682b7029e 0xd2c2cb82330a06 0x1eb44b08b651592))) (q (q (w 0x1ac431c81bf0472 0x30c477805b0d9e 0x1ea43d181cf0d4a 0x16c43d081eb0006) (w 0xcc3d081090222 0x243d585b5013a 0x2c06188ef005a 0xaac09f8344804f)) (q (w 0x142401186810552 0x5ec21d818d0fca 0x6fc360828b11de 0x30c313820f028a) (w 0x16d40f5809d0006 0x209c58a80248047 0x23bc01680270046 0x24001800b0186)))) (q (q (q (w 0x20aa012c7af0047 0x2404880230006 0x1132004c00b004a 0x26c07d808907b2) (w 0x1d12005c0ff0006 0x1caa011c703020a 0x4a012c7090216 0x16cc0044013844a)) (q (w 0x1bcc17c812c804f 0x298c08889930286 0x9c3d740338f4e 0x7e42b387d8808b) (w 0x24dc40488251062 0x242a980450022 0x1a40224047804e 0x189c477882b008e))) (q (q (w 0x16dc00180270186 0xcc16f40478012 0x11c04e80090f42 0xce00181bf0d2e) (w 0xcc0348065008d 0x9c06188ef0c4e 0xce001804702f6 0x92023c5bb0011)) (q (w 0x16ec01940138026 0x155453040258012 0x2e005825f12fa 0x9601280290089) (w 0x1aac384808910b9 0x2ec418825f0a7e 0x189c00887e5126e 0x16c31c882b0186))))) (w 0x1140128003004e 0x189c2dd800a8023 0x2e00480110186 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,252569994738786168058883457056),(1,15772106807),(2,24846642993039092099235815724867576661325478240270),(3,136354878382177),(4,16107651127),(5,136351924543534),(6,102815948431406),(8,136351924543520),(9,16912613409),(10,16107921520),(11,1008923428546789520),(14,130872123606985967155937327),(15,1490998),(16,1117024664419754081),(17,1053928084376207393),(21,17614339990117884059277381986131656736),(22,166042362306595),(23,85772108693537),(24,15503941847),(29,1966192),(30,471006293541822031227059696517468152676358),(31,1360113478899384334),(32,76170222306109278929551377),(34,12482723895),(35,15101018167),(36,2121223767992764310939437550431490913023668970109857366022),(38,9731956782),(41,13892706350),(42,113259362508847),(43,136901479964718),(44,1277980),(45,413),(46,1040449174217523246),(47,15101288601),(48,62871780364720491245666350),(49,1753174),(51,100615851294873),(54,9150598436454377332782),(60,53332488683552),(61,8486511197880870289497),(62,66497672402373436857565324),(63,64382089098023535004270728),(65,5030631862747538213186136430723104),(66,15101288605),(67,32989040082969),(72,481917599413035041),(74,1058448729051447342),(75,1058466321506164782),(77,123154899255329),(78,704545),(81,50583642497050),(83,428),(84,111229809129352856005836879),(86,14429937710),(89,1360113478899417102),(90,2880342351894699312315700334559258),(94,91282754872004453815599118),(96,123155771670561),(97,432),(98,9150666051479267631150),(102,1135043460975747169),(103,1139531116342124698),(107,9150625494890412605486),(109,6752183903911110189082),(110,3166841946426044148029137236295895989476368410),(112,175925618933792),(115,12618009843415447429145),(119,1013430323017605262),(120,113261979869231),(129,175925887434784),(131,30789479956497),(143,265743168031809569),(147,24830951459),(149,12986944724889504055321),(153,623992510225406860959541330074),(154,136351858401432),(157,12081004712),(160,31133529438104465258635274),(166,16322195845417702990626822),(168,411078048925814595148352666896638757109794),(169,53332220182560),(172,127005875298350),(174,846783329437295936797848035379),(176,1135026963334258715),(179,3367551376800415157656411500290138221190660130),(185,72846414752957380297039918),(187,12282232889),(189,128657893703713),(191,65894057930196371574030368),(195,120410416005166),(197,14429692049),(202,87971266175022),(203,968390482010407065),(204,12415631392),(207,129205167022126),(211,67707889516590669651984416),(213,1085496714423746606),(217,1085468126920122414),(219,7464226349789387355821755966365730),(221,129205167038621),(222,98967926169768),(223,420),(225,1080994218401956027),(226,103915459821614),(228,74961887160647514367918126),(229,86321998733358),(231,416),(232,424),(233,481935743771099215),(235,1121519464799273006),(236,94019452526638),(237,10469482555),(239,96768164479022),(240,1040432129304018990),(247,30226576990133590396829724),(249,1441218403963764753),(253,76472638732920062094139546),(254,8892366574258851520558),(257,9298240006267967348906),(262,25841274978329),(265,1040449725315334289),(266,14698610903),(267,76170370235876476342427695),(271,12282232974),(274,1286297),(276,4021867640762111950909),(277,103916131229846),(278,75264192533156596718952598),(279,130872972157180921396854798),(280,1135026963334570077),(281,15532703494002704834582),(282,463920795304517711),(283,544997681010049041),(286,1540281106246066198),(288,842268248410013742),(289,7785431122),(290,53332488618016),(292,4026925088),(293,15032762401),(294,702645112874147868),(295,58830784905258),(296,8264862004534873276449),(304,16175153258),(306,10537279534),(308,4464548958985185861649),(312,12282208401),(315,113802742186027),(317,136901614207129),(319,13577348635934461648913),(326,508960090113040416),(334,69521278336098899612852249),(343,544997684231667760),(344,1058448727105191982),(346,11806956639300933353504),(348,1657386792527863825),(351,4464621025927757226016),(353,8670793972341076508718),(354,9298001285247925452954),(355,3758489632),(357,747788327911460538984306098190),(358,76170591772482038731997334),(362,13651072556336153288754),(364,15052993577442018517068),(365,14315123814493300858897),(366,8080367517457847828522),(369,1441184320109912089),(370,5030631863655118179298559530901591),(371,14497276117),(372,66194370657973198062354454),(374,9298086833844199817248),(375,981870487184031777),(377,62126165327889),(378,4169428079254035374094),(379,9150666051479267770566),(381,1135020362976419915),(384,614090803077942808885529600032),(387,9298140851200533651481),(388,846849518089030855946956030024),(392,8264789925497070354464),(396,70730646931632093518160014),(398,1085462629361762350),(399,9150666051479267893455),(400,481935193277063238),(403,1040432131384459310),(404,911196412949403647653559377977),(405,103916399558813),(406,986402131404865678),(408,1080943079433035808),(409,61149356044971853740192808940647948316),(410,4026990624),(412,8855486620552029077654),(414,139100771582109),(421,1441214007192518703),(423,62126165450784),(428,1080943079164600352),(429,62129386946608),(430,53332421509149),(432,436892599731879950),(433,2434168957718266375670545084858400),(434,123705595445390),(436,544988887064903712),(437,1008926169741582419),(438,136351656902713),(439,132505379938511),(442,14161477815),(444,1441184320109936669),(447,1504246261309063182),(448,1135009371148189728),(449,113809990795310),(452,47834259308566),(455,936862531476611143),(458,12987052816778924843040),(460,127005942538286),(461,50033685356566),(465,15200626076826045120544),(471,8670956116774760267930),(472,9150566928848098377817),(474,1085494517682487497),(476,6125859696912937899834266526113839),(477,66524480462880),(479,127008761110697),(480,4026990640),(482,14698569870),(485,53882311598165),(486,32989308600346),(488,123159195074593),(489,1139531116678127770),(490,614085967375191324306421792800),(493,1058470170803527726),(498,16711598134),(501,8670987630975223283758),(506,9150404794864540024864),(507,83569393541144),(508,106394769969700992501547040),(510,9298240006267967209642),(512,7261672155512732973785459335241831),(515,1360130521329647633),(516,116562259992721),(517,968389931717550246),(524,12684034080),(529,132503232192558),(536,5030592244736534175939894364815392),(539,72544035606949261717733408),(540,1585320401323098144),(547,74961665925842512922214550),(551,614087776889600038680014544928),(552,123155503128600),(553,1121523313090437166),(554,871584748658291338996532043808),(555,206724829847640),(559,1441218405171699737),(565,15101182030),(566,74961924220789191112073274),(567,1040445321497026649),(570,9335038905074483724316),(574,1116995521522630702),(575,202317723639856),(577,102816485294234),(579,11807051214343889190944),(580,7464226349789387355821755026653216),(583,871585959134056316421513338912),(584,12987052816778052313120),(586,108203325476540737525571663),(588,1360149213027287054),(594,9150593980686123450457),(595,846825948758500339641530048534),(596,1135020363379122257),(598,16711794766),(599,9150512885652033036366),(601,103372455717932232212144183),(602,13208413754460539248678),(603,76171477148607293730594848),(604,623994323835492708184163704919),(607,194620672491619),(608,1884387),(609,1917155),(612,93469830922286),(613,128657021952047),(615,1085494517078237230),(616,1035927981263011886),(617,1035928531555762223),(618,8670987648019868377134),(620,15101018170),(623,113809789468718),(625,113811803004974),(627,1040432130646196270),(629,123705125642286),(630,8634112174271495790638),(631,1040449723772100654),(638,842268247806033966),(640,126456119427119),(642,8670987648569691291695),(643,1080966175620202557),(648,1053945129088532527),(649,8597218666330316947502),(650,1035948325248549047),(651,9150666051479267508390),(653,1035946125621125167),(655,1058449279075696686),(656,1058448728715903022),(661,113810192154670),(665,1062978719843835950),(669,120960977658043),(672,684626315781218328),(673,1085496717980950733),(674,118207768829998),(675,123707608768662),(676,84122707042350),(677,13651613032275862241326),(679,8523413693231168675886),(682,10268844078),(683,1085458779393343534),(684,12617998487),(685,76170997447703980284264494),(686,123705394077742),(687,84672462856238),(689,8671005645374336647214),(697,203424282624101),(706,9335115471769600229555),(712,61479228956678916948735770943967002658),(717,6125881982252345275668867631603802),(719,120409141239978),(727,100953275899619970961244239),(736,1035945575932575886),(742,15089887040847405711394),(745,103371275130819516299927622),(753,3514641),(756,3383355),(760,3514653),(774,1657386792527921199),(778,1558295504688332826),(779,32438814507037),(782,127008090284239),(783,123707340300430),(788,3350841),(792,118761685516438),(795,136355885244595),(800,3547457),(801,3187015),(810,103366643630231),(814,846779545692618903),(815,3481935),(816,3514703),(817,1945599024791339022),(819,3383639),(821,3449175),(823,3514711),(829,3514715),(831,1139531114798792861),(836,1540281106246066246),(843,3449191),(847,911198830801367131686362013713),(850,3416427),(851,3481963),(852,8855256894083166822423),(860,12282183822),(864,3449203),(866,12550611086),(869,1080987069696835665),(874,53330273763357),(877,62126433886240),(879,120407060586646),(884,103371644061157803948630038),(887,871585959134056320822714048544),(901,103372308143979641864503318),(929,1035951070067343393),(934,14698094734),(952,100616052613262),(1005,7261716727097430492021553135042639),(1049,13429720619805338624043),(1053,196819561537571),(1057,9150621011627119288416),(1066,32438814482449),(1071,1441184319573041169),(1076,34155733468823776454246414),(1077,1022419932032606358),(1078,1053962173465280654),(1079,3481959),(1080,1053962723153895575),(1090,91282754466637057448337422),(1094,12618036867212570648598),(1095,1135043460572840025),(1100,14765744338),(1102,11142315338119512449038),(1105,4464621025927287398432),(1107,12282282144),(1109,118209782169742),(1115,16175071328),(1116,15033303136),(1117,15100739608),(1123,3514721),(1126,123155436535866),(1127,139100771688618),(1128,1040449725382910154),(1129,1139531116141191322),(1131,3481903),(1143,3547439),(1150,123155704971322),(1151,1117015865104793657),(1152,15100985398),(1157,12617998506),(1159,16644841592),(1161,12550668441),(1165,123705327009934),(1167,128657558978720),(1173,14698340512),(1176,1135030266030686301),(1179,138550948626493),(1180,1035930179346415677),(1181,13208413754460270542886),(1182,1053968771675086944),(1186,15100993693),(1187,3481969),(1189,129206173802669),(1192,120410080772283),(1193,16107970672),(1195,1053962723422486682),(1196,1121519466343170129),(1197,103366643867802),(1199,123705595478158),(1201,1630427866859126826),(1209,1008923974476701785),(1210,1630361895893024810),(1215,1117015863091470423),(1216,8634062628076712706202),(1218,1117015867252736089),(1219,120960977617083),(1226,8634085150470546735193),(1228,32438747373585),(1229,12550865079),(1237,9298167934925336166493),(1241,1058466323049865370),(1243,3506223),(1244,131951059410991),(1246,1035946125889749142),(1254,120410617782426),(1260,12282191929),(1264,1008885487811043375),(1272,15101026457),(1274,1116994972370288697),(1279,127007620407462),(1281,120409141239986),(1282,916185040805901156987932467227),(1288,139103254282336),(1292,1040449725517127830),(1297,113809722359953),(1298,1135020365459497041),(1299,123155772538913),(1304,1085494518957400233),(1306,8855473096552094556231),(1307,123155772473377),(1310,1053969320760688806),(1313,13208413754460270772294),(1314,100949106403997718168084494),(1316,12282232989),(1325,12349530267),(1330,12349530272),(1333,12282232986),(1336,1058460275534569670),(1337,100616052621465),(1351,14497276102),(1356,972895730301067417),(1363,102816619479190),(1368,113809990828177),(1369,123707340308633),(1374,113810192154769),(1379,103366643630222),(1388,124806650757288),(1399,927827291655487521),(1417,9150639005135377129515),(1431,1135024764042879065),(1443,6774938895399978805198602399047727),(1450,8634040080387332194393),(1451,8486466127797655748697),(1453,9150593952648576835612),(1457,9150666047630171045977),(1468,12550611089),(1469,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c12f811f0089 0x2443d640258022 0x44001817b004a 0x242db80470016) (w 0x31c0ed83348007 0x138c01082570f42 0xc00f809f09be 0x2e00187968013)) (q (w 0x782008c003003d 0x960298011013e 0x16c400540098012 0xb0c090400b8012) (w 0xe0c271827904e6 0x14c005809f01f6 0x281430a40278012 0x6fc36080a70cf6))) (q (q (w 0xa61e781cf0d4a 0x24dc12482770799 0x29445583830176 0x27c0c3403380a6) (w 0x1ebc01984ec808b 0x2402280270b62 0x9cc1cc40278016 0x15c27381df037a)) (q (w 0x14c005803382b2 0x87a004c009004e 0x7c005c0ff0136 0x2404004c0030012) (w 0x27d417940278006 0x20c2023c7ab0de6 0x22ec2da805908be 0x11c1b280c30c82)))) (q (q (q (w 0x2404f891b09d6 0x242dc802700a6 0x7c029821e8013 0x26001800901fe) (w 0x21b2013c0031201 0x16cc004404b8632 0x196066880880a3 0x242dd801100a2)) (q (w 0x2601280090b6e 0x20143fe84891001 0x23bc016805b0d62 0x4428c80210186) (w 0x8440340258012 0x134a012c011004a 0x14605288ab00e6 0x246c36d8329069d))) (q (q (w 0x16c358809f12a6 0x2ec35c40698012 0xcfc03487f90c2a 0x141402880630b82) (w 0x94053867b0982 0x9600485190022 0x13c4dc809f045d 0x4406180250072)) (q (w 0x3fc28040258012 0x94008800900a3 0x93c1cb838e804b 0x7ac1578a43031a) (w 0x201c400893d1006 0x1a5c01287a1100a 0x207a034c009037e 0x1ac440788270912))))) (q (q (q (q (w 0x30c477802d00b6 0xd6430b824c80e7 0x246c08e80471372 0x1a404f80fb06ca) (w 0x20600480110042 0x185c3a480c712bd 0x2043d6882d03d6 0x44010800900d2)) (q (w 0x1e8c0a087a680d3 0x88c0d6889d031e 0x2c4c1ac833100e6 0x13c16589b90166) (w 0x23bc01280690072 0x2212034c0090186 0x87a039c039009e 0x2924011408181fe))) (q (q (w 0x8e07f8081009e 0x206008808100d1 0x1bcc0828a490e65 0x8c040804f00e6) (w 0x1a406188ef01fe 0x8e00480250022 0x2fc1ae80dd0871 0xab436a837908d2)) (q (w 0x18e405388c70be2 0x1a63a4802580b6 0x440118007116d 0x2ca011c0230b76) (w 0x1ce589870703d2 0x20ca040c09f07a1 0x1634306835b06ce 0x1a4c35684bf0aea)))) (q (q (q (w 0x1b040a885cd0512 0xaac13586b111de 0x16c06181bf0552 0x23e0f586db069e) (w 0xd3c47782a902cd 0x2460f580c30db6 0x23441dc833f12c5 0x1dfa055c18d0626)) (q (w 0xc3c5874f011e 0x1e54004851909ae 0x2c601180030f26 0xeac04c8a230de5) (w 0x1e841a7815313ea 0x8c00487ab08da 0xb4047803a8173 0x30c36788ef08ae))) (q (q (w 0xc237851900b6 0x33601184d70012 0x20143fe8757011d 0x135c0048003019a) (w 0x2c405c85190046 0x37e1068728819b 0xa24063859100ce 0xaa415587490d82)) (q (w 0x1b6c36a81bf0122 0x20b43af880703d6 0xc05c80cd102e 0x8c28c84d70012) (w 0x13a45bd40b18162 0xed406a83af1366 0x242828355013e 0xd403e40b98046)))))) (q (q (q (q (q (w 0xb340908135050a 0x55c07b8a71015e 0x2dec1ba807506de 0x29450c83e90426) (w 0x8c2d983130c3a 0x199c18440358172 0xea416d86390c86 0x7a4136826901c2)) (q (w 0x9c403387090e56 0xf3c2328931018e 0x1d8440d87fb0056 0x146426b800906f6) (w 0xd403180b90b66 0x2c4008802308de 0xd60898a488057 0x2c42d9802b1011))) (q (q (w 0xae05885b31062 0x23bc01c804f0595 0x30c09e80d50d72 0x130c1df80090a2e) (w 0x7a438440678046 0x1ae401c804f045e 0x16cc061809f01aa 0x44015800900ce)) (q (w 0x166c22b800080fb 0x16c03188ef0d9e 0xdec18f85170186 0xac26183bf09ae) (w 0x8c237807d0022 0x2e601582610163 0x1fea058c5b30161 0x1ebc05580630002)))) (q (q (q (w 0x1a941cb84570162 0x73c0a988ef0d9e 0x11bc05c80c300b6 0x8c26b800906f6) (w 0x22ac03140ab80fa 0x129403980010072 0x23bc06380351562 0x1fe401280c30e92)) (q (w 0x2ac3d688170ebe 0x135c004837b00fa 0x600880230056 0x200c0c680911171) (w 0x43d087fd0eae 0xac26b80090006 0xae01380018046 0x254c3b0881b011d))) (q (q (w 0x135c00480030f5e 0x8c00085b50a32 0x27d201ac0010b76 0x2f41a780390c3e) (w 0x1ce06188ef0f56 0x2d540c6809112a5 0xbdc1d9839280fb 0x1a2430f807c8157)) (q (w 0x2f401c80ab05f2 0x15cc1e7812700e6 0x19bc47786c10b36 0x30c0df8063027a) (w 0x19c18f8517014e 0x426b80090006 0x8c01a84c3077e 0x8e00085bb0056))))) (q (q (q (q (w 0x6011890f0001 0x7ac55989d90781 0x2408089530e56 0x3fc524893700b2) (w 0x400f80810b6a 0x7c04085bb0006 0xf94000c0010006 0x296c35c40238006)) (q (w 0xd3c11782570072 0x27c01d80c303d6 0x42db80230012 0x7c2dc80808013) (w 0x600080090006 0x20a004c3e103dd 0xec20a82f910d2 0x2dec01c840f0826))) (q (q (w 0x84052815903c2 0x20c01040238002 0x922015c0110002 0x1c1c0fb82b90452) (w 0x105c20d80990a92 0xe741468369130a 0x1a0c35884550056 0x8c031800100b6)) (q (w 0x82015c5190022 0xd600084c30a9e 0x8c01a802b0075 0x9c438440238022) (w 0xcd4163893703ee 0x54c20a822d04ae 0x16c402b8339014a 0xae00880a50046)))) (q (q (q (w 0x105417c88690fb1 0x2dec01c840f0826 0x401581590066 0x4405280230b62) (w 0x8c2d880010952 0x2642a487088057 0x1f64412872b0082 0xce02d86830256)) (q (w 0x2cba01ac0010951 0xd40a9803308a6 0x16c401580630002 0x12b2011c0110046) (w 0x2642a4402b8002 0x8e011803a8067 0x1e2400084011001 0x13418840358006))) (q (q (w 0xd427781e104ae 0x75c40381bf0d2e 0xd60018789014a 0x25fc38e826d0b31) (w 0x1a7c42186fd0066 0x11d41b54041900e 0x27c0638b7b0a96 0xad415688090e7a)) (q (w 0x1e2402080c502b2 0x18e43e587a10006 0x1b0402d86cf0d62 0x201401a8063037e) (w 0x1e240eb80230002 0x22aa011c0030046 0x95c117803914b6 0x44052834f0186))))))) (q (q (q (q (q (q (w 0x198a01ac02303d6 0x840084057845e 0x2440c6808e80cf 0x1e6c3eb87530f9a) (w 0xd8a039c0010006 0xe740f588a30ebe 0x8c03384d700e6 0x13ec314826e80cf)) (q (w 0xd6c095836305b2 0x88c1d1839d051a 0x1ac423f834f0db6 0xb401581eb00b6) (w 0x26dc06188c711de 0xd403180670b12 0xae01d80230006 0x44c00e81b7011d))) (q (q (w 0x1e24136871d0132 0x30c0f587570ffa 0x1cf42f486b1069e 0x202450886db055a) (w 0x8c01587a1100a 0x117c38e401d8006 0x18c13885450e7a 0x1b3c34f80410dfa)) (q (w 0x30c02d89470c82 0xc3c4880703a2 0x8e00087cb0f42 0xae12481b7058d) (w 0x7201ac0010a29 0x21543a4404189b2 0x1502033c06d0e0e 0x24dc02c824908be)))) (q (q (q (w 0x17a431c801d00be 0x7404280670b6a 0x27c275405f8082 0x4400e805f00cf) (w 0xb8c0fb86ec80bf 0x2acc45d8047058e 0xdd403a894504ae 0x7405289bd09d6)) (q (w 0x406186410022 0x1e9c13f86f2808f 0x1b600087ad0f36 0x13dc41d89470055) (w 0xf2015c1d110de 0x223411a893b001e 0x7dc37b86fb05fe 0x19bc32f85190056))) (q (q (w 0x13dc41d80a70cf6 0x532007c1d110de 0xa45218349060a 0x1f240f984bd096a) (w 0x400186f70fa6 0x13dc41d80c30c82 0x2a2014c1d110de 0x13dc0078029092a)) (q (w 0x74443789470002 0xe41b28748801f 0x1c1c0fb82f510aa 0x13ac000800f0fae) (w 0x24e41128722801f 0x7dc163824904da 0x1b400788230e02 0x3e0e8894709d6))))) (q (q (q (q (w 0xa63e484af0479 0xbfc2538b570dd1 0x22404c870b0052 0x11c0318573001e) (w 0x29c0df866f0d82 0x44000801d00be 0x4235400f8076 0x2fc06d83788057)) (q (w 0xf637d86ed055a 0x3e00e85b9001d 0x72013c0270039 0x47449540478b72) (w 0x9a02fc01d004e 0xac00e4035806a 0x11dc06585d28057 0x1254199406d822e))) (q (q (w 0x1ce17f806d0e92 0xac03985b51049 0x21bc2f486b1003a 0x18c053866f03a2) (w 0xb1c19882ad006a 0xae020800f1372 0xac51a806d0a0d 0xcc4337803500c6)) (q (w 0x3c000805f014e 0xae00e85b9003a 0x3c0138177069d 0xd601d801d023a) (w 0x6da020c0010a35 0x7444a388250972 0x251c23f834f0b6a 0x74446b802d1372)))) (q (q (q (w 0x10403186db0002 0x2d1c00e800f004e 0x74432f804100c6 0x254c013800f0002) (w 0x11c015801d006a 0x95c2da8380801f 0x4400789450732 0x46c532402b803a)) (q (w 0x23c06f8590806b 0x6fc360834f0446 0x244144818d0556 0x7ac0e8894708fe) (w 0xb401a89f50db6 0xd3c0e8825711ae 0x3c26b801d0006 0x11c01d802b004e))) (q (q (w 0x76028801e801f 0x7c01080230006 0x7a010c003001e 0x8e010800300ce) (w 0x8c001801d001d 0x4e2da8012803b 0x82011c945005d 0x4e007801d0026)) (q (w 0x3fc00080550ee1 0x3fc0198250803b 0x229c09e84988043 0x7c07f87710072) (w 0x3c0e888d70006 0x7c1388021144e 0xd2010c003001e 0x4041a5872b04ae)))))) (q (q (q (q (q (w 0x18e42da8059126e 0x84033827100b6 0x86001800f003e 0x3fc013ca49146d) (w 0x84001800f003e 0x3fc0ac88a68057 0xc00f8013003a 0xaa009c021001e)) (q (w 0x3c001801f0046 0x4e01d80130042 0x289a00ec27914c9 0x9c07f801d04e2) (w 0xc00f801d81fe 0x3e00780130b72 0x16ec00740138b66 0x4400980648043))) (q (q (w 0x54c13380048027 0x41c0f98407007e 0x1bcc02181e9073e 0x178c00087a30f36) (w 0x23bc02d8639136e 0x266439b40058186 0x14b40d940238dee 0x2dec2a78ad908c2)) (q (w 0x27c01880d5064e 0x56400780010356 0xae0578284804f 0x13bc19388a7042a) (w 0x130c518854f014a 0x40088159004e 0x2d2013c00f0026 0x10b41568469017e)))) (q (q (q (w 0x1e543c387110e62 0x155c0ac877f0f12 0xc026855504ca 0x111c18a402d801e) (w 0x14a42b6801713fe 0x133c28682751462 0x2dec09d84230366 0x6ac1cc809f064e)) (q (w 0x5e0ac800f0002 0x103c193802b114d 0x153c05284ef0816 0x5c2618a3109e6) (w 0x9c016801102b2 0x4e00780130002 0x9b4395811914c9 0x9c449b833504ae))) (q (q (w 0x5e00780110b66 0x20c2013c1191255 0x5e00785b3002e 0x54c12284910011) (w 0x18e4341836110be 0x17a402181e9073e 0x1e243c187950de2 0x4001877f0f16)) (q (w 0x35451285ae8013 0xbb40118063082a 0x404c86df091e 0x197c3d785e90d06) (w 0x2400084b703a2 0x5c00785b30892 0x3c2d988090026 0x46420a86308013))))) (q (q (q (q (w 0xf5421881a7014a 0x1c3438f8024802f 0x9621683b116b6 0x206c3b0816101b9) (w 0x1b541bc8079048a 0x16cc02c8231126e 0x16c2f78639001e 0x240088271002e)) (q (w 0x1d7c03487f8802f 0x5c45b402b902e 0x40784017801e 0xce0088013005b) (w 0x163d6842d0009 0x10c0f4839f00ad 0x26454c803d05f2 0x18e420e802500c6))) (q (q (w 0x14011841500b6 0x14015800102fe 0x4c000803302fe 0x22dc00b80110012) (w 0x600785bb001e 0x3fc0018a49003d 0x400785bb0182 0x16001801f005a)) (q (w 0x1c2c37482ff16ad 0x28c17740098052 0x9c2d989311012 0x2ec51b809d001e) (w 0x7c07f8a2714e6 0x8400280010006 0x1bac52287228003 0x223439140038e2e)))) (q (q (q (w 0x2002c7170e36 0xa1c000c00f0b6e 0xd5426083da801f 0x70c2d540118002) (w 0x120406788d30c6e 0x406882c10cfe 0x1e420a8a8e8027 0xa9c150858508c6)) (q (w 0x7ec0cb836d066a 0x5e00088d307a6 0x1c403f840900c1 0x78c12b836d0032) (w 0xcd41fa813b08ba 0xaec14c85a70492 0x66000800d054e 0x118c12783951051))) (q (q (w 0x254403b8987067e 0x415080630002 0x84227878e8043 0xdc00b80630032) (w 0x16c34188d30386 0x4009800d0306 0x5e4c080008027 0x200cc4bd1049)) (q (w 0x67c0004021833a 0x9606c80008047 0x2013c0c90001 0xa8c000402981a6) (w 0xb615080008057 0x2019c2a50001 0x864000400d801a 0xde15e8000806b)))))))) (q (q (q (q (q (q (q (w 0x201ec9130001 0x132c000403f93e2 0x10e48580008083 0x2023c59f0001) (w 0x3c47e4051954e 0x166362800080af 0x202fc65d0001 0x904000406189aa)) (q (w 0x19e32a800080cb 0x2034c5590001 0x13f4000406d92a2 0x1d64ad800080e7) (w 0x203ec0950001 0x266c000407f96f2 0x20e16280008103 0x2042c5110001))) (q (q (w 0x1484000408f8a3e 0x2561f580008123 0x204ec8710001 0x3c46640a58656) (w 0x2a62998000801f 0x2055c53b0001 0x280c00040af958e 0x2d646780008163)) (q (w 0x205cc86b0001 0x72400040bd8ab6 0x3062418000817f 0x2062c47d0001) (w 0x7f400040c7867a 0x2b605680008193 0x2065c0d70001 0x151c000405d80ba)))) (q (q (q (w 0x25e04b8000819b 0x2067c5630001 0x6ec00040d18562 0x34e264813a8003) (w 0xcd2032c0c100ca 0x93c41440d591fe 0x144c1c3817281af 0x4ec0698461139a)) (q (w 0x30401980770846 0xdd2060c0c9002e 0x255c03a82a70332 0x1f6c3fb4097812e) (w 0x130403040c98f92 0x3dc07180bc80c3 0x1dc03785a51132 0x25404880a9011e))) (q (q (w 0x4c05f40bd804a 0x2241748b63083a 0x16cc012806309be 0x4e26080ad017a) (w 0x541e282bf0189 0x16cc0098957003e 0x2b405e802500c6 0x35c41140138982)) (q (w 0xe541198684802b 0x3040c18015083a 0xcfc22e84630b7a 0xcb40448071003e) (w 0x94031805309be 0x4c26080ad017a 0x1a0c2af848e802b 0x544ab805b00e2))))) (q (q (q (q (w 0x2f401280630026 0x93a009c4c1015a 0x1b4023833f0306 0x200440180d5054e) (w 0x4e26080bd0026 0x4c07f852b123d 0x4e2608025017a 0x560308053019d)) (q (w 0x2b4009804789da 0x10dc11a87d480db 0x7c20e82bf0602 0x5403185b305ca) (w 0x8942594071815a 0x1e5c41581d31262 0x1c43ec87fb079e 0x540df866b00c6))) (q (q (w 0xf3c0ae4071815a 0x2f63e582ff05aa 0x1e2440087ed1006 0x6fc33586c100e2) (w 0x4c00a806300da 0x2b4276406d815a 0xbbc20e823480e3 0x31c172874315de)) (q (w 0xfda05fc0ff0b66 0x18c00f8307007a 0x18c05f80ad01fe 0x2b400a806d00e2) (w 0x2f43f640bf8026 0x19ac36080bf1002 0x5ec00f8071037e 0x18c009801500da)))) (q (q (q (w 0x11404b4013815a 0xe6a022c013004a 0x137c0448099130a 0x1c3f687dd00ae) (w 0x162c121406d815a 0x21bc1e7823509ba 0x1fb440181d1097a 0x1c63ee880105fe)) (q (w 0x1f2c038805700f9 0x1140368007100e 0x4c0058013015a 0x26544ba807a8017) (w 0x18c0e882e90d4e 0x2b426881830e9a 0xcb419f80890022 0x4601284df00a6))) (q (q (w 0x11742d485b707f9 0x130403b80950152 0x2c0118091011e 0x16c40054013804a) (w 0x6c1758132808b 0xbb40988415016e 0x1b7c13d80450106 0xe400f80e70006)) (q (w 0x1dc03583c50abe 0x344ab809d078e 0x94031800b002e 0x2b4053866f0cc2) (w 0x1c72008c0110026 0x19c04982a7010e 0x57200dc02509be 0x60c16e8957078e)))))) (q (q (q (q (q (w 0x1e240128017127a 0x18c3e582ff1006 0x2b4053866f1002 0x443c4801b0026) (w 0x14c068804a8023 0x107c14e4013815a 0x24c44ac82448037 0xe402680030226)) (q (w 0x198400580f701fa 0x44009801b014e 0xe02280ad00c6 0xc04480930009) (w 0x29c33780630036 0xa40088013015a 0x11449880a28007 0xc3f680ad00c6))) (q (q (w 0x4400980270176 0xc8c1e58048800b 0x198433d808d0116 0x24f41c4832103a6) (w 0xf3c11a8803014e 0x1d5c3fe878900c2 0x20043e582ff0fda 0x16240088003000a)) (q (w 0x92c05680630016 0xcd412b80808007 0x141538074800b 0xc00e80290006) (w 0x6416e40038016 0x121c153802d040e 0x16c31c882b1062 0x16ec2da8202800b)))) (q (q (q (w 0xc2608025011e 0x3bc26f400b8046 0x12008c02500a6 0x16d400880170306) (w 0x1600180250016 0x12e2005c0ad008d 0x5441580630aba 0xc2da85bb015a)) (q (w 0x2ec17d86148023 0x21bc00580c90022 0x20ac05381d10cf6 0x1400a85bb0b6a) (w 0x1605680630006 0x22c39482370dd5 0xfc001400b8d52 0x4404e80088023))) (q (q (w 0x1bc04880a70cde 0x3dc07c8089018a 0x3fc05680630a56 0xc2dc8029000a) (w 0x3f40ec80508007 0xd40198003013e 0x312001c0290006 0xac03282a7090e)) (q (w 0x261dd8796800b 0x46001800d0195 0x6fc00589730465 0x7c04d80c50226) (w 0x17c06680fd01ee 0x2b403181cb014a 0x71402f400b825e 0x12009c05309be))))) (q (q (q (q (w 0x17405a805b0c72 0x160018011015a 0x28dc00ac03f005d 0x2c00280ff032a) (w 0xc00880ad00ba 0xdfc3e540058052 0x26ac05382450cc2 0xcfc01c804d0d96)) (q (w 0x252c06885b900ee 0x16c402180910002 0x2b402e800d0026 0x44c1fc88088003) (w 0x294365805f01ee 0x18c05388c70396 0x134039400b815a 0x24c412288088023))) (q (q (w 0x16e400b800b0d96 0x4bc00285b10002 0x4400680290026 0x600180ad00ba) (w 0x17c04d80370029 0x407f80f701f2 0x17400680290022 0x22000c0ad0006)) (q (w 0x31405a802b054e 0x2b402e800d063a 0x17c01b802e800b 0x1407f80f7007a) (w 0x3401480110b6e 0x4056800300ba 0x1f40298a3c8003 0x174006802909ce)))) (q (q (q (w 0xc0008159015a 0x74446b80b28003 0x1601a80848007 0xa004c1eb0005) (w 0xac05781830072 0x7ac36d800b854e 0x922006c0010076 0xa4006400b8016)) (q (w 0x1144087800e801b 0x3e07f80f7007a 0x162006c029001a 0x3a008c07f00aa) (w 0x16dc006400f8052 0x24c444780788027 0x29c46386ef0316 0x202401885b3002b))) (q (q (w 0xfbc17340178b66 0x5405585430916 0x1044de40158b66 0x5c26080a1002a) (w 0x22dc00880550316 0x3200ac0a101fa 0x1dc05840178b66 0x118c0818899054e)) (q (w 0xdb406180790c82 0x4c0068015130a 0x85a00cc0010022 0x261403180190b66) (w 0x44009800d002a 0x4600688b70002 0x3c411585b30105 0x401a8075013e))))))) (q (q (q (w 0x1062008c011001a 0x56049806906da 0x3f40f4804f0e11 0x5c00980150016) (w 0x2782009c0110002 0x2e45188003000e 0xcc0c180210276 0xd401c804f0456)) (q (w 0x16dc04f80fd00ea 0x4002800d0002 0x3c01480110026 0x162dc80148007) (w 0x1e001811d01ee 0x15407e80050005 0x29aa002c001000e 0x3f2003c003023a))) (q (q (w 0x14003809f00aa 0x47455e40058002 0x2c2dd89b8800f 0x1400180070002) (w 0x16ec0048952800b 0xe400080330306 0x3dc07c800300de 0x14800501fe)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518804 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4135,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1215,(R Z2191 u59 59),Z3498⟩,⟨(R u73 Z491 73),(R Z1443 u96 96),Z2365,Z3756⟩,⟨(R u32 Z789 32),Z1764,Z2664,Z3912⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),Z2981,Z4036⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4154,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1297 18),Z2231,Z3572⟩,⟨(R u79 (R u73 Z551 73) 79),(R (R Z1496 u95 95) u125 125),Z2453,Z3800⟩,⟨(R Z829 u96 96),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3933⟩,⟨(R (R Z1070 u69 69) u81 81),Z2021,(R Z3121 u123 123),Z4056⟩⟩,⟨⟨Z307,(R Z1363 u59 59),Z2258,Z3619⟩,⟨Z638,Z1536,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3837⟩,⟨Z924,Z1854,(R Z2779 u62 62),Z3954⟩,⟨(R u82 Z1108 82),Z2055,Z3318,Z4095⟩⟩,⟨⟨Z402,Z1403,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z709,(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3882⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64),(R Z4015 u62 62)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3385,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4140 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1236,Z2205,Z3517⟩,⟨Z512,Z1452,Z2377,Z3762⟩,⟨(R u32 Z793 32),Z1769,Z2673,(R Z3917 u62 62)⟩,⟨Z1032,Z1991,Z3071,Z4041⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),Z2240,Z3587⟩,⟨Z581,(R u32 Z1501 32),(R Z2460 u64 64),Z3810⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1814 34),Z2733,Z3938⟩,⟨Z1076,Z2029,Z3223,Z4060⟩⟩,⟨⟨(R Z321 u15 15),Z1369,Z2276,Z3635⟩,⟨(R u79 Z647 79),(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z936,Z1872,Z2788,Z3959⟩,⟨(R u82 Z1120 82),Z2065,Z3325,Z4104⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u32 Z1411 32),Z2333,Z3718⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),Z2636,Z3886⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),(R u128 Z2902 128),Z4022⟩,⟨(R u32 Z1190 32),(R u98 Z2145 98),Z3422,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4144,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1256 u9 9),(R (R Z2221 u111 111) u123 123),Z3525⟩,⟨(R (R Z534 u9 9) u15 15),(R Z1469 u61 61),(R u63 Z2390 63),Z3773⟩,⟨(R u32 Z797 32),Z1780,Z2682,Z3923⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z3091,Z4045⟩⟩,⟨⟨⟨Z287,(R Z4167 u62 62),Z287,Z287⟩,(R u82 Z1328 82),Z2249,Z3595⟩,⟨Z611,Z1508,(R u128 Z2478 128),Z3826⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3944⟩,⟨(R u18 Z1083 18),Z2041,(R u128 (R u127 Z3291 127) 128),Z4079⟩⟩,⟨⟨Z336,(R (R Z1390 u95 95) u123 123),(R Z2300 u61 61),Z3644⟩,⟨Z654,(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z941,Z1881,Z2805,Z3985⟩,⟨(R Z1153 u55 55),(R Z2086 u9 9),Z3333,Z4108⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1423,Z2356,Z3724⟩,⟨(R u79 Z755 79),(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R u57 Z2922 57),Z4026⟩,⟨(R u32 Z1197 32),(R u98 Z2157 98),Z3456,Z4126⟩⟩⟩,⟨⟨⟨⟨Z184,Z4150,Z184,Z184⟩,(R u73 Z1273 73),Z2226,Z3542⟩,⟨(R u79 Z544 79),Z1478,Z2435,Z3789⟩,⟨(R u79 Z808 79),(R (R Z1796 u67 67) u97 97),Z2700,Z3929⟩,⟨Z1051,Z2013,(R (R Z3096 u59 59) u64 64),Z4051⟩⟩,⟨⟨Z300,Z1341,Z2254,Z3614⟩,⟨Z616,Z1532,(R Z2483 u111 111),Z3831⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),Z2753,Z3950⟩,⟨(R u18 Z1094 18),Z2045,(R u128 (R u127 Z3296 127) 128),Z4087⟩⟩,⟨⟨Z377,(R u32 Z1395 32),(R (R Z2323 u111 111) u125 125),Z3670⟩,⟨(R u73 Z663 73),(R (R u32 Z1629 32) u64 64),Z2598,Z3868⟩,⟨Z961,(R (R Z1901 u69 69) u97 97),Z2875,Z4002⟩,⟨Z1167,(R u73 Z2103 73),Z3341,(R Z4113 u62 62)⟩⟩,⟨⟨(R u73 Z455 73),Z1430,Z2361,Z3735⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1746,Z2653,Z3907⟩,⟨(R u82 Z1007 82),(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4030⟩,⟨Z1205,Z2170,Z3491,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z4136,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,Z1218,(R Z2193 u59 59),Z3500⟩,⟨(R u73 Z492 73),(R Z1445 u96 96),Z2368,Z3758⟩,⟨Z790,Z1765,Z2665,Z3913⟩,⟨Z1023,(R Z1984 u55 55),(R Z2991 u62 62),Z4038⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1299 18),Z2233,Z3575⟩,⟨(R u73 Z554 73),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),Z3934⟩,⟨(R (R Z1072 u69 69) u81 81),Z2025,(R u128 Z3217 128),Z4057⟩⟩,⟨⟨Z310,(R Z1364 u59 59),Z2259,Z3620⟩,⟨(R (R Z639 u9 9) u15 15),Z1545,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3839⟩,⟨Z926,Z1866,Z2782,Z3955⟩,⟨(R u82 Z1109 82),Z2059,Z3319,Z4099⟩⟩,⟨⟨Z403,Z1404,Z2329,Z3688⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3883⟩,⟨Z970,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64),Z4017⟩,⟨Z1182,(R u34 Z2131 34),Z3397,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 Z1239 57),Z2211,Z3519⟩,⟨Z522,Z1453,Z2381,Z3763⟩,⟨(R u32 Z794 32),Z1770,Z2678,Z3918⟩,⟨Z1037,Z1997,Z3085,Z4042⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4161 u62 62),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1319 82),Z2241,Z3589⟩,⟨Z598,(R u32 Z1502 32),(R Z2461 u64 64),Z3813⟩,⟨(R u18 Z890 18),(R u34 Z1815 34),Z2736,(R Z3939 u62 62)⟩,⟨(R u18 Z1077 18),Z2031,(R Z3228 u125 125),Z4061⟩⟩,⟨⟨(R Z322 u15 15),Z1375,Z2281,Z3639⟩,⟨(R u79 Z648 79),(R u63 (R u32 Z1562 32) 63),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z937,Z1875,Z2800,(R Z3960 u62 62)⟩,⟨Z1129,(R u57 Z2067 57),Z3327,Z4105⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u32 Z1412 32),Z2342,Z3719⟩,⟨Z722,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3895⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),(R u128 Z2903 128),Z4023⟩,⟨(R u32 Z1191 32),(R u98 Z2148 98),Z3427,(R Z4123 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨(R u79 (R u73 Z539 73) 79),(R Z1470 u61 61),(R u63 Z2394 63),Z3774⟩,⟨(R u79 Z804 79),Z1789,Z2696,Z3924⟩,⟨Z1044,(R (R Z2009 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4046⟩⟩,⟨⟨Z289,(R u82 Z1331 82),Z2250,Z3596⟩,⟨Z612,(R u32 Z1512 32),Z2479,Z3828⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),(R Z2749 u119 119),Z3945⟩,⟨(R u18 Z1087 18),Z2042,(R u128 (R u127 Z3292 127) 128),Z4081⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1392 u95 95) u123 123),(R Z2302 u61 61),Z3649⟩,⟨(R u79 (R u73 Z656 73) 79),(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z948,Z1886,Z2859,Z3993⟩,⟨(R Z1154 u55 55),Z2091,Z3335,Z4109⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1424,Z2357,Z3725⟩,⟨(R u79 Z761 79),(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4027⟩,⟨(R u32 Z1199 32),(R u98 Z2158 98),Z3458,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4151 u62 62),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1283 u81 81) u121 121),Z2228,Z3543⟩,⟨(R u79 Z545 79),Z1481,Z2446,Z3792⟩,⟨(R u79 Z810 79),Z1799,Z2706,Z3930⟩,⟨Z1053,Z2016,(R u128 Z3114 128),Z4053⟩⟩,⟨⟨Z303,Z1343,Z2255,Z3616⟩,⟨Z618,Z1533,Z2488,Z3832⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1840 98),Z2756,Z3951⟩,⟨(R u18 Z1095 18),Z2046,(R u128 (R u127 Z3298 127) 128),Z4088⟩⟩,⟨⟨Z378,(R u32 Z1399 32),(R Z2324 u111 111),Z3680⟩,⟨Z671,(R (R u32 Z1630 32) u64 64),Z2610,Z3875⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1903 u69 69) u97 97),Z2878,Z4005⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3357,Z4114⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1436,Z2362,Z3739⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1751,Z2654,Z3908⟩,⟨(R u82 Z1008 82),Z1958,Z2965,Z4032⟩,⟨Z1211,Z2172,Z3493,(R Z4132 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1234 u96 96),(R Z2195 u59 59),Z3505⟩,⟨Z497,(R Z1446 u96 96),Z2370,Z3760⟩,⟨(R u32 Z791 32),Z1766,Z2670,Z3914⟩,⟨Z1025,Z1985,(R Z3015 u121 121),Z4039⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4157 u62 62),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1302 18),Z2235,Z3578⟩,⟨(R u79 Z557 79),(R (R Z1499 u95 95) u125 125),(R Z2458 u64 64),Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨(R (R Z1074 u69 69) u81 81),Z2026,(R u128 Z3218 128),Z4058⟩⟩,⟨⟨Z316,(R Z1366 u59 59),Z2271,Z3632⟩,⟨(R (R Z640 u9 9) u15 15),(R Z1552 u96 96),Z2541,Z3841⟩,⟨Z934,Z1867,Z2783,Z3956⟩,⟨(R u82 Z1113 82),Z2063,Z3321,(R Z4101 u62 62)⟩⟩,⟨⟨Z405,(R u32 Z1406 32),Z2330,Z3697⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),Z2623,Z3884⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),(R u128 Z2899 128),Z4018⟩,⟨(R u32 Z1184 32),(R u34 Z2132 34),Z3399,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1242 57),(R (R Z2217 u111 111) u123 123),Z3521⟩,⟨Z532,Z1455,(R u63 Z2385 63),Z3764⟩,⟨Z795,Z1777,Z2680,Z3920⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z3086,Z4043⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1323 82),Z2242,Z3591⟩,⟨Z604,(R u32 Z1503 32),(R u128 Z2475 128),Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2745,Z3941⟩,⟨(R u18 Z1081 18),Z2039,(R u63 Z3246 63),Z4063⟩⟩,⟨⟨(R u79 Z334 79),(R Z1388 u95 95),(R Z2297 u61 61),Z3641⟩,⟨(R u73 Z650 73),(R u63 Z1571 63),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z938,Z1877,Z2802,Z3981⟩,⟨Z1141,(R u57 Z2070 57),Z3328,Z4106⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1413 32),Z2344,Z3721⟩,⟨(R u79 Z751 79),(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3896⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),(R Z2908 u119 119),Z4024⟩,⟨Z1192,(R u98 Z2151 98),Z3446,Z4124⟩⟩⟩,⟨⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u73 Z1264 73),Z2223,Z3538⟩,⟨(R u73 Z541 73),(R Z1471 u61 61),(R u63 Z2396 63),Z3784⟩,⟨(R u79 Z805 79),(R (R Z1794 u67 67) u97 97),Z2697,Z3926⟩,⟨Z1046,(R (R Z2010 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4048⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1332 82),Z2252,Z3602⟩,⟨Z614,(R u32 Z1514 32),(R u128 Z2480 128),Z3829⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125),Z3947⟩,⟨(R u18 Z1088 18),Z2043,(R u128 (R u127 Z3293 127) 128),Z4083⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),Z2307,Z3651⟩,⟨(R u79 (R u73 Z657 73) 79),(R u32 Z1623 32),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨Z950,Z1892,Z2871,Z3995⟩,⟨(R Z1155 u55 55),(R u73 Z2094 73),Z3337,Z4110⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1428,Z2358,Z3726⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1742 98),Z2647,Z3904⟩,⟨(R u82 Z999 82),(R u98 Z1942 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4028⟩,⟨(R u32 Z1200 32),(R u98 Z2161 98),Z3488,Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4152 u62 62),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1290 18),Z2229,Z3546⟩,⟨Z548,(R Z1494 u95 95),Z2448,Z3794⟩,⟨(R u79 Z812 79),(R u34 Z1800 34),Z2719,Z3931⟩,⟨Z1058,Z2019,(R u128 Z3115 128),Z4054⟩⟩,⟨⟨Z304,Z1344,Z2256,Z3617⟩,⟨Z626,Z1534,(R u57 Z2499 57),Z3833⟩,⟨Z917,Z1850,Z2757,Z3952⟩,⟨(R u82 Z1103 82),Z2047,(R u128 (R Z3316 u96 96) 128),Z4091⟩⟩,⟨⟨Z399,(R u32 Z1400 32),(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨Z694,(R (R u32 Z1631 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3880⟩,⟨(R (R Z966 u67 67) u81 81),Z1905,(R (R Z2880 u55 55) u64 64),Z4009⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3382,Z4115⟩⟩,⟨⟨(R u73 Z486 73),Z1440,Z2363,Z3745⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1752,Z2655,Z3909⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),(R u57 Z2968 57),(R Z4033 u62 62)⟩,⟨Z1212,Z2177,Z3495,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4139,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R Z2196 u59 59),Z3506⟩,⟨(R Z511 u66 66),Z1447,Z2376,Z3761⟩,⟨Z792,Z1768,Z2671,Z3916⟩,⟨Z1027,Z1988,(R Z3016 u121 121),Z4040⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),Z2236,Z3579⟩,⟨Z565,Z1500,(R Z2459 u64 64),Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1813 34),Z2732,Z3936⟩,⟨(R (R Z1075 u69 69) u81 81),Z2028,(R u128 Z3219 128),Z4059⟩⟩,⟨⟨Z319,(R Z1367 u59 59),Z2275,Z3633⟩,⟨(R u79 (R u73 Z645 73) 79),(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z935,Z1868,Z2787,Z3957⟩,⟨(R u82 Z1115 82),Z2064,Z3323,Z4103⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u32 Z1407 32),Z2331,Z3716⟩,⟨Z718,(R u34 Z1719 34),Z2630,Z3885⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),(R u128 Z2900 128),Z4020⟩,⟨(R u32 Z1187 32),(R u34 Z2134 34),Z3417,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨(R (R Z533 u9 9) u15 15),Z1464,(R u63 Z2388 63),Z3765⟩,⟨(R u32 Z796 32),Z1778,Z2681,Z3922⟩,⟨Z1039,(R Z2006 u111 111),Z3087,Z4044⟩⟩,⟨⟨⟨Z247,(R Z4164 u62 62),Z247,Z247⟩,(R u82 Z1325 82),Z2247,Z3594⟩,⟨Z610,Z1506,(R u128 Z2477 128),Z3823⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3943⟩,⟨(R u18 Z1082 18),Z2040,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4064 u62 62)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),Z3642⟩,⟨(R u73 Z651 73),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z940,Z1880,Z2804,Z3983⟩,⟨(R Z1151 u55 55),(R u57 Z2076 57),Z3331,Z4107⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1418,(R Z2354 u62 62),Z3722⟩,⟨(R u79 Z752 79),(R u98 Z1737 98),(R Z2644 u123 123),Z3900⟩,⟨(R u18 Z986 18),(R u98 Z1932 98),(R u57 Z2921 57),Z4025⟩,⟨(R u32 Z1196 32),(R u98 Z2154 98),Z3451,Z4125⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4149,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u73 Z1267 73),Z2224,Z3540⟩,⟨(R u73 Z542 73),(R Z1473 u61 61),(R u63 Z2399 63),Z3787⟩,⟨(R u79 Z807 79),(R (R Z1795 u67 67) u97 97),Z2699,Z3928⟩,⟨Z1048,Z2011,(R (R Z3094 u59 59) u64 64),(R Z4049 u62 62)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1337,Z2253,Z3613⟩,⟨Z615,(R Z1525 u62 62),(R u128 Z2481 128),Z3830⟩,⟨(R u82 Z912 82),(R u98 Z1837 98),(R (R Z2752 u119 119) u125 125),Z3949⟩,⟨(R u18 Z1089 18),Z2044,(R u128 (R u127 Z3295 127) 128),Z4085⟩⟩,⟨⟨Z353,Z1394,Z2311,Z3661⟩,⟨(R u79 Z660 79),(R (R u32 Z1628 32) u64 64),Z2594,Z3866⟩,⟨Z952,(R (R Z1900 u69 69) u97 97),Z2872,Z3999⟩,⟨Z1156,(R u73 Z2097 73),Z3339,Z4112⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1429,Z2359,Z3733⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z3906⟩,⟨(R u82 Z1000 82),(R u98 Z1943 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4029⟩,⟨(R u32 Z1202 32),Z2166,Z3489,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z4153,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1293 18),Z2230,Z3561⟩,⟨(R u79 (R u73 Z550 73) 79),(R (R Z1495 u95 95) u125 125),Z2450,Z3799⟩,⟨Z814,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3932⟩,⟨Z1064,Z2020,(R u128 Z3116 128),Z4055⟩⟩,⟨⟨Z306,Z1355,Z2257,Z3618⟩,⟨Z628,Z1535,Z2511,Z3835⟩,⟨Z922,Z1852,(R Z2778 u62 62),Z3953⟩,⟨(R u82 Z1107 82),Z2052,Z3317,Z4093⟩⟩,⟨⟨Z401,(R u32 Z1401 32),(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨Z695,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3881⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64),Z4013⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3384,Z4116⟩⟩,⟨⟨(R u73 Z489 73),(R Z1442 u96 96),Z2364,Z3749⟩,⟨Z777,Z1763,Z2656,Z3911⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),(R u57 Z2969 57),Z4034⟩,⟨Z1214,Z2185,Z3496,Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
